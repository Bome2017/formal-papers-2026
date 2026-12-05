module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Levin, "The Levin Method for the
   Summation of One-dimensional and Multidimensional Infinite Series", arXiv:2609.06152,
   https://arxiv.org/abs/2609.06152. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Levin Collocation for Finite, Infinite, and Multidimensional Oscillatory Integrals

Oscillatory-integral foundations of David Levin's collocation method (`arXiv:2609.06152`).

## Main declarations
`levinODE_hasDerivAt_mul_cexp`, `levin_integral_eq`, `levinCollocationApprox`,
`levinCollocationSystem`, `levinCollocationSystem_iff_ode`, `levinCollocationQuad`,
`levinCollocationQuad_error_le`, `integrableOn_infiniteOscillatory`,
`integrableOn_transformedOscillatory`, `infiniteOscillatory_eq_transformed`,
`regularizedInfiniteODE_iff`, `regularizedInfiniteODE_at_one`,
`tendsto_infiniteOscillatory_boundary`, `infiniteOscillatory_eq_neg_at_zero`,
`infiniteCollocationPoly`, `infiniteCollocationSystem`, `infiniteCollocationQuad`, `unitCube`,
`coordDeriv`, `coordDerivR`, `coordDerivList`, `levinOpList`, `levinOp`, `levinFactor`,
`levinOp_eq_foldr_levinFactorOn`, `levinOp_eq_foldr_levinFactor`, `levinOp_two_eq`,
`setIntegral_unitCube_foldr_coordDeriv_eq_vertex_sumOn`,
`setIntegral_unitCube_foldr_coordDeriv_eq_vertex_sum`, `levin_multi_integral_eq_vertex_sumOn`,
`levin_multi_integral_eq_vertex_sum`, `dCollocationApprox`, `dCollocationSystem`,
`dCollocationSystem_iff_pde`, `dCollocationQuad`, `dCollocationQuad_error_le`,
`tensorProductPoly`, `tensorProductPoly_card_indices`, `equidistantCollocationGrid`.

## Source correspondence
David Levin, `arXiv:2609.06152`: `\label{eq:LevinODE}`,
`\label{ddxp}`, `\label{eq:LevinIntegral}`, `\label{eq:LevinCollocation}`,
`\label{eq:LevinApproximation}`, `\label{eq:InfiniteExample}`, `\label{xtot}`,
`\label{eq:TransformedInfiniteIntegral}`, `\label{eq:InfiniteODE}`,
`\label{eq:RegularizedInfiniteODE}`, `\label{eq:InfiniteCollocation}`,
`\label{sec:multidimensional-Levin}`, `\label{Ld-def}`, `\label{Ld-product}`,
`\label{d-dimensional-PDE}`, `\label{vertex-formula}`, `\label{pd-approximation}`,
`\label{d-collocation}`, `\label{d-collocation-expanded}`, `\label{d-Levin-quadrature}`,
`\label{tensor-polynomial}`.
-/

public section

namespace Papers.arxiv_2609_06152

open MeasureTheory Filter Set
open Complex (I)
open scoped Topology Interval

private theorem norm_sub_mul_cexp (z₁ z₂ : ℂ) (r : ℝ) :
    ‖z₁ * Complex.exp (I * (r : ℂ)) - z₂ * Complex.exp (I * (r : ℂ))‖ = ‖z₁ - z₂‖ := by
  rw [← sub_mul, norm_mul, mul_comm I (r : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]

/-! ### 1. One-Dimensional Finite Oscillatory Integrals -/

/-- If `p' + I * q' * p x = f x`, `t ↦ p t * exp (I * q t)` has derivative
`f x * exp (I * q x)` at `x`. -/
theorem levinODE_hasDerivAt_mul_cexp {p : ℝ → ℂ} {q : ℝ → ℝ} {f : ℝ → ℂ} {p' : ℂ} {q' x : ℝ}
    (hp : HasDerivAt p p' x) (hq : HasDerivAt q q' x) (hode : p' + I * (q' : ℂ) * p x = f x) :
    HasDerivAt (fun t ↦ p t * Complex.exp (I * (q t : ℂ)))
      (f x * Complex.exp (I * (q x : ℂ))) x := by
  convert hp.mul (hq.ofReal_comp.const_mul I).cexp using 1; rw [← hode]; ring

/-- Fundamental Levin integral identity reducing an oscillatory integral to endpoint values. -/
theorem levin_integral_eq {p : ℝ → ℂ} {q : ℝ → ℝ} {p' f : ℝ → ℂ} {q' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hode : ∀ x ∈ Ioo a b, HasDerivAt p (p' x) x ∧ HasDerivAt q (q' x) x ∧
      p' x + I * (q' x : ℂ) * p x = f x)
    (hint : IntervalIntegrable (fun x ↦ f x * Complex.exp (I * (q x : ℂ))) volume a b) :
    ∫ x in a..b, f x * Complex.exp (I * (q x : ℂ)) =
      p b * Complex.exp (I * (q b : ℂ)) - p a * Complex.exp (I * (q a : ℂ)) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (hp.mul (Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hq))))
    (fun x hx ↦ let ⟨hp', hq', hlin⟩ := hode x hx; levinODE_hasDerivAt_mul_cexp hp' hq' hlin)
    hint

/-- Linear combination of basis functions for the 1D Levin collocation approximation. -/
def levinCollocationApprox {n : ℕ} (a : Fin n → ℂ) (u : Fin n → ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ k : Fin n, a k * u k x
theorem levinCollocationApprox_def {n : ℕ} (a : Fin n → ℂ) (u : Fin n → ℝ → ℂ) :
    levinCollocationApprox a u = fun x ↦ ∑ k : Fin n, a k * u k x := by rfl
@[simp, grind =]
theorem levinCollocationApprox_apply {n : ℕ} (a : Fin n → ℂ) (u : Fin n → ℝ → ℂ) (x : ℝ) :
    levinCollocationApprox a u x = ∑ k : Fin n, a k * u k x := by rfl

/-- Termwise differentiation of `levinCollocationApprox`. -/
theorem hasDerivAt_levinCollocationApprox {n : ℕ} {a : Fin n → ℂ} {u : Fin n → ℝ → ℂ}
    {u' : Fin n → ℂ} {x : ℝ} (hu : ∀ k, HasDerivAt (u k) (u' k) x) :
    HasDerivAt (levinCollocationApprox a u) (∑ k : Fin n, a k * u' k) x := by
  simpa [levinCollocationApprox_def] using HasDerivAt.fun_sum fun k _ ↦ (hu k).const_mul (a k)

/-- Expanded linear collocation system for 1D Levin approximation at nodes `x`. -/
def levinCollocationSystem {n : ℕ} (a : Fin n → ℂ) (u u' : Fin n → ℝ → ℂ) (q' : ℝ → ℝ)
    (f : ℝ → ℂ) (x : Fin n → ℝ) : Prop :=
  ∀ j : Fin n, ∑ k : Fin n, a k * (u' k (x j) + I * (q' (x j) : ℂ) * u k (x j)) = f (x j)
@[simp, grind =]
theorem levinCollocationSystem_iff {n : ℕ} (a : Fin n → ℂ) (u u' : Fin n → ℝ → ℂ) (q' : ℝ → ℝ)
    (f : ℝ → ℂ) (x : Fin n → ℝ) :
    levinCollocationSystem a u u' q' f x ↔
      ∀ j : Fin n, ∑ k : Fin n, a k * (u' k (x j) + I * (q' (x j) : ℂ) * u k (x j)) = f (x j) := by
  exact Iff.rfl

/-- Equivalence between enforcing the Levin ODE on `levinCollocationApprox` at `x` and
solving `levinCollocationSystem`. -/
theorem levinCollocationSystem_iff_ode {n : ℕ} (a : Fin n → ℂ) (u u' : Fin n → ℝ → ℂ)
    (q' : ℝ → ℝ) (f : ℝ → ℂ) (x : Fin n → ℝ) :
    (∀ j : Fin n, (∑ k : Fin n, a k * u' k (x j)) +
        I * (q' (x j) : ℂ) * levinCollocationApprox a u (x j) = f (x j)) ↔
      levinCollocationSystem a u u' q' f x := by
  refine forall_congr' fun j ↦ ?_
  rw [show (∑ k : Fin n, a k * u' k (x j)) +
      I * (q' (x j) : ℂ) * levinCollocationApprox a u (x j) =
      ∑ k : Fin n, a k * (u' k (x j) + I * (q' (x j) : ℂ) * u k (x j)) from by
    simp only [levinCollocationApprox_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring]

/-- Collocation quadrature approximation to the 1D oscillatory integral over `[a₀, b]`. -/
noncomputable def levinCollocationQuad {n : ℕ} (a : Fin n → ℂ) (u : Fin n → ℝ → ℂ)
    (q : ℝ → ℝ) (a₀ b : ℝ) : ℂ :=
  levinCollocationApprox a u b * Complex.exp (I * (q b : ℂ)) -
    levinCollocationApprox a u a₀ * Complex.exp (I * (q a₀ : ℂ))
theorem levinCollocationQuad_def {n : ℕ} (a : Fin n → ℂ) (u : Fin n → ℝ → ℂ) (q : ℝ → ℝ) :
    levinCollocationQuad a u q = fun a₀ b ↦ levinCollocationApprox a u b *
      Complex.exp (I * (q b : ℂ)) - levinCollocationApprox a u a₀ * Complex.exp (I * (q a₀ : ℂ)) :=
  by rfl
@[simp, grind =]
theorem levinCollocationQuad_apply {n : ℕ} (a : Fin n → ℂ) (u : Fin n → ℝ → ℂ)
    (q : ℝ → ℝ) (a₀ b : ℝ) :
    levinCollocationQuad a u q a₀ b = levinCollocationApprox a u b * Complex.exp (I * (q b : ℂ)) -
      levinCollocationApprox a u a₀ * Complex.exp (I * (q a₀ : ℂ)) := by rfl

/-- Residual error bound for the 1D Levin collocation quadrature over `[a₀, b]`. -/
theorem levinCollocationQuad_error_le {n : ℕ} {a : Fin n → ℂ} {u u' : Fin n → ℝ → ℂ}
    {q q' : ℝ → ℝ} {f : ℝ → ℂ} {a₀ b : ℝ} (hab : a₀ ≤ b)
    (hu : ∀ k, ContinuousOn (u k) (Icc a₀ b)) (hq : ContinuousOn q (Icc a₀ b))
    (hdu : ∀ x ∈ Ioo a₀ b, ∀ k, HasDerivAt (u k) (u' k x) x)
    (hdq : ∀ x ∈ Ioo a₀ b, HasDerivAt q (q' x) x)
    (hf_int : IntervalIntegrable (fun x ↦ f x * Complex.exp (I * (q x : ℂ))) volume a₀ b)
    (hp_int : IntervalIntegrable (fun x ↦ (∑ k : Fin n, a k * (u' k x + I * (q' x : ℂ) * u k x))
      * Complex.exp (I * (q x : ℂ))) volume a₀ b) :
    ‖(∫ x in a₀..b, f x * Complex.exp (I * (q x : ℂ))) - levinCollocationQuad a u q a₀ b‖ ≤
      ∫ x in a₀..b, ‖f x - ∑ k : Fin n, a k * (u' k x + I * (q' x : ℂ) * u k x)‖ := by
  have hp_cont : ContinuousOn (levinCollocationApprox a u) (Icc a₀ b) := by
    classical
    simp only [levinCollocationApprox_def]
    exact Finset.univ.induction_on (by simp [continuousOn_const]) fun k s hk ih ↦ by
      simpa [Finset.sum_insert hk] using (continuousOn_const.fun_mul (hu k)).fun_add ih
  have hquad : levinCollocationQuad a u q a₀ b = ∫ x in a₀..b,
      (∑ k : Fin n, a k * (u' k x + I * (q' x : ℂ) * u k x)) * Complex.exp (I * (q x : ℂ)) := by
    refine (levin_integral_eq (p' := fun x ↦ ∑ k : Fin n, a k * u' k x) (q' := q') hab hp_cont hq
      (fun x hx ↦ ⟨hasDerivAt_levinCollocationApprox (hdu x hx), hdq x hx, ?_⟩) hp_int).symm
    simp only [levinCollocationApprox_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hquad, ← intervalIntegral.integral_sub hf_int hp_int]
  exact (intervalIntegral.norm_integral_le_integral_norm hab).trans_eq
    (intervalIntegral.integral_congr fun x _ ↦ norm_sub_mul_cexp _ _ _)

/-! ### 2. Application to an Infinite Oscillatory Integral -/

private theorem hasDerivAt_div_one_sub {t : ℝ} (ht : t ≠ 1) :
    HasDerivAt (fun s : ℝ ↦ s / (1 - s)) (1 / (1 - t) ^ 2) t := by
  convert (hasDerivAt_id' t).fun_div ((hasDerivAt_const t 1).fun_sub (hasDerivAt_id' t))
    (sub_ne_zero.mpr ht.symm) using 1; ring

/-- Integrability of `x ↦ Complex.exp (I * x) / (x + 1)^2` on `(0, ∞)`. -/
theorem integrableOn_infiniteOscillatory :
    IntegrableOn (fun x : ℝ ↦ Complex.exp (I * (x : ℂ)) / ((x : ℂ) + 1) ^ 2) (Ioi 0) := by
  have hcont : ∀ s ⊆ Ioi (0 : ℝ),
      ContinuousOn (fun x : ℝ ↦ Complex.exp (I * (x : ℂ)) / ((x : ℂ) + 1) ^ 2) s := by
    intro s hs
    refine (Complex.continuous_exp.comp (continuous_const.mul
      Complex.continuous_ofReal)).continuousOn.div
      ((Complex.continuous_ofReal.add continuous_const).pow 2).continuousOn fun x hx h0 ↦ ?_
    have hre := congrArg Complex.re (sq_eq_zero_iff.mp h0)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.zero_re] at hre
    linarith [show (0 : ℝ) < x from hs hx]
  have hnorm : ∀ {x : ℝ}, 0 < x →
      ‖Complex.exp (I * (x : ℂ)) / ((x : ℂ) + 1) ^ 2‖ = 1 / (x + 1) ^ 2 := fun {x} hx ↦ by
    rw [norm_div, mul_comm I, Complex.norm_exp_ofReal_mul_I, norm_pow,
      show (x : ℂ) + 1 = ((x + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  have h1 : IntegrableOn (fun x : ℝ ↦ Complex.exp (I * (x : ℂ)) / ((x : ℂ) + 1) ^ 2)
      (Ioc 0 1) := by
    refine (integrableOn_const (by simp) : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioc 0 1)).mono'
      ((hcont _ Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [hnorm hx.1, one_div, inv_le_one_iff₀]; exact Or.inr (by nlinarith [hx.1])
  have h2 : IntegrableOn (fun x : ℝ ↦ Complex.exp (I * (x : ℂ)) / ((x : ℂ) + 1) ^ 2)
      (Ioi 1) := by
    refine (integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) zero_lt_one).mono'
      ((hcont _ (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := by linarith [show (1 : ℝ) < x from hx]
    rw [hnorm hx0, one_div, Real.rpow_neg hx0.le, Real.rpow_two]; gcongr; linarith
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]; exact h1.union h2

/-- Integrability of `t ↦ Complex.exp (I * (t / (1 - t)))` on `[0, 1)`. -/
theorem integrableOn_transformedOscillatory :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (I * ((t / (1 - t) : ℝ) : ℂ))) (Ico 0 1) := by
  have hcont : ContinuousOn
      (fun t : ℝ ↦ Complex.exp (I * ((t / (1 - t) : ℝ) : ℂ))) (Ico 0 1) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn.comp
      (continuousOn_id.div (continuousOn_const.sub continuousOn_id) fun _ ht ↦
        sub_ne_zero.mpr (ne_of_gt ht.2)) (mapsTo_univ _ _)
  refine (integrableOn_const (by simp) : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ico 0 1)).mono'
    (hcont.aestronglyMeasurable measurableSet_Ico) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with t _
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private theorem tendsto_transformedOscillatory_primitive :
    Tendsto (fun b : ℝ ↦ ∫ t in (0 : ℝ)..b, Complex.exp (I * ((t / (1 - t) : ℝ) : ℂ)))
      (𝓝[<] 1) (𝓝 (∫ t in (0 : ℝ)..1, Complex.exp (I * ((t / (1 - t) : ℝ) : ℂ)))) := by
  have hcon := intervalIntegral.continuousOn_primitive_interval
    (integrableOn_transformedOscillatory.congr_set_ae
      (by rw [uIcc_of_le zero_le_one]; exact Ico_ae_eq_Icc.symm))
  rw [uIcc_of_le zero_le_one] at hcon
  refine (hcon 1 ⟨zero_le_one, le_rfl⟩).tendsto.mono_left (nhdsWithin_le_iff.mpr ?_)
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht; exact ⟨ht.1.le, ht.2.le⟩

/-- Equivalence between the infinite oscillatory integral on `(0, ∞)` and the transformed
integral on `[0, 1]` under `x = t / (1 - t)`. -/
theorem infiniteOscillatory_eq_transformed :
    ∫ x in Ioi (0 : ℝ), Complex.exp (I * (x : ℂ)) / ((x : ℂ) + 1) ^ 2 =
      ∫ t in (0 : ℝ)..1, Complex.exp (I * ((t / (1 - t) : ℝ) : ℂ)) := by
  let φ : ℝ → ℝ := fun t ↦ t / (1 - t)
  let g : ℝ → ℂ := fun x ↦ Complex.exp (I * (x : ℂ)) / ((x : ℂ) + 1) ^ 2
  have h_eq : ∀ b ∈ Ico (0 : ℝ) 1,
      ∫ t in (0 : ℝ)..b, Complex.exp (I * (φ t : ℂ)) = ∫ x in (0 : ℝ)..(φ b), g x := by
    intro b hb
    have h0b : uIcc (0 : ℝ) b = Icc 0 b := uIcc_of_le hb.1
    have hφ' : ContinuousOn (fun t : ℝ ↦ 1 / (1 - t) ^ 2) (uIcc 0 b) := by
      rw [h0b]; exact continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 2)
        fun t ht ↦ pow_ne_zero 2 (sub_ne_zero.mpr (ne_of_gt (lt_of_le_of_lt ht.2 hb.2)))
    have hg_cont : ContinuousOn g (φ '' uIcc 0 b) := by
      refine ContinuousOn.mono (s := Ici (0 : ℝ)) ?_ ?_
      · refine (Complex.continuous_exp.comp (continuous_const.mul
          Complex.continuous_ofReal)).continuousOn.div
          ((Complex.continuous_ofReal.add continuous_const).pow 2).continuousOn fun y hy h0 ↦ ?_
        have hre := congrArg Complex.re (sq_eq_zero_iff.mp h0)
        simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.zero_re] at hre
        linarith [show (0 : ℝ) ≤ y from hy]
      · rintro _ ⟨t, ht, rfl⟩; rw [h0b] at ht
        exact div_nonneg ht.1 (sub_nonneg.mpr (le_of_lt (lt_of_le_of_lt ht.2 hb.2)))
    have hsub := intervalIntegral.integral_deriv_smul_comp' (fun t ht ↦ by
      rw [h0b] at ht; exact hasDerivAt_div_one_sub (lt_of_le_of_lt ht.2 hb.2).ne) hφ' hg_cont
    have hφ0 : φ 0 = 0 := by simp [φ]
    rw [hφ0] at hsub; rw [← hsub]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [h0b] at ht
    have ht1C : (1 - (t : ℂ)) ≠ 0 := by
      exact_mod_cast sub_ne_zero.mpr (ne_of_gt (lt_of_le_of_lt ht.2 hb.2))
    simp only [g, Function.comp_apply, Complex.real_smul]
    rw [show (φ t : ℂ) + 1 = 1 / (1 - (t : ℂ)) from by
      simp only [φ]; push_cast; field_simp [ht1C]; ring]
    push_cast; field_simp [ht1C]
  have htend_rhs : Tendsto (fun b ↦ ∫ x in (0 : ℝ)..(φ b), g x) (𝓝[<] 1)
      (𝓝 (∫ x in Ioi (0 : ℝ), g x)) := by
    have hden : Tendsto (fun t : ℝ ↦ (1 - t)⁻¹) (𝓝[<] 1) atTop :=
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
        ⟨(continuous_const.sub continuous_id :
          Continuous (fun t : ℝ ↦ 1 - t)).continuousWithinAt.tendsto.mono_right (by simp),
          Filter.Eventually.mono self_mem_nhdsWithin fun _ ht ↦ sub_pos.mpr ht⟩)
    exact (intervalIntegral_tendsto_integral_Ioi 0 integrableOn_infiniteOscillatory
      tendsto_id).comp (by simpa [φ, div_eq_mul_inv] using
        continuousWithinAt_id.tendsto.pos_mul_atTop zero_lt_one hden)
  exact tendsto_nhds_unique_of_eventuallyEq htend_rhs tendsto_transformedOscillatory_primitive
    (Filter.Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) fun b hb ↦ (h_eq b ⟨hb.1.le, hb.2⟩).symm)

/-- Equivalence between the regularized and unregularized infinite-integral ODEs on `[0, 1)`. -/
theorem regularizedInfiniteODE_iff {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (p p' : ℂ) :
    (1 - (t : ℂ)) ^ 2 * p' + I * p = (1 - (t : ℂ)) ^ 2 ↔
      p' + I / (1 - (t : ℂ)) ^ 2 * p = 1 := by
  have hsq : (1 - (t : ℂ)) ^ 2 ≠ 0 := pow_ne_zero 2 fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith [ht.2]
  constructor <;> intro h
  · calc p' + I / (1 - (t : ℂ)) ^ 2 * p
        = ((1 - (t : ℂ)) ^ 2 * p' + I * p) / (1 - (t : ℂ)) ^ 2 := by
            rw [add_div, mul_div_cancel_left₀ _ hsq, div_mul_eq_mul_div, mul_comm I]
      _ = 1 := by rw [h, div_self hsq]
  · calc (1 - (t : ℂ)) ^ 2 * p' + I * p
        = (1 - (t : ℂ)) ^ 2 * (p' + I / (1 - (t : ℂ)) ^ 2 * p) := by
            rw [mul_add, mul_left_comm, ← mul_assoc, div_mul_cancel₀ _ hsq]
      _ = (1 - (t : ℂ)) ^ 2 := by rw [h, mul_one]

/-- Evaluating the regularized infinite-integral ODE at `t = 1` forces `p(1) = 0`. -/
theorem regularizedInfiniteODE_at_one {p' p1 : ℂ}
    (h : (1 - (1 : ℂ)) ^ 2 * p' + I * p1 = (1 - (1 : ℂ)) ^ 2) : p1 = 0 := by
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
    zero_add] at h
  exact (mul_eq_zero.mp h).resolve_left Complex.I_ne_zero

/-- Vanishing of the upper boundary term as `t → 1⁻` when `p` is left-continuous at `1` with
`p 1 = 0`. -/
theorem tendsto_infiniteOscillatory_boundary {p : ℝ → ℂ}
    (hp_cont : ContinuousWithinAt p (Iic 1) 1) (hp1 : p 1 = 0) :
    Tendsto (fun t : ℝ ↦ p t * Complex.exp (I * ((t / (1 - t) : ℝ) : ℂ)))
      (𝓝[<] 1) (𝓝 0) := by
  have hp0 : Tendsto p (𝓝[<] 1) (𝓝 0) :=
    hp1 ▸ hp_cont.tendsto.mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have hnorm_eq : ∀ t : ℝ, ‖p t * Complex.exp (I * ((t / (1 - t) : ℝ) : ℂ))‖ = ‖p t‖ := fun t ↦ by
    rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]
  simp_rw [hnorm_eq]; simpa using hp0.norm

/-- Exact reduction of the infinite oscillatory integral to `-p(0)` for any solution `p` of the
regularized ODE on `[0, 1]`. -/
theorem infiniteOscillatory_eq_neg_at_zero {p p' : ℝ → ℂ}
    (hp_cont : ContinuousOn p (Icc 0 1)) (hp1 : p 1 = 0)
    (hode : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt p (p' t) t ∧
      (1 - (t : ℂ)) ^ 2 * p' t + I * p t = (1 - (t : ℂ)) ^ 2) :
    ∫ x in Ioi (0 : ℝ), Complex.exp (I * (x : ℂ)) / ((x : ℂ) + 1) ^ 2 = -p 0 := by
  let q : ℝ → ℝ := fun t ↦ t / (1 - t)
  let h : ℝ → ℂ := fun t ↦ Complex.exp (I * (q t : ℂ))
  have h_eq : ∀ b ∈ Ioo (0 : ℝ) 1, ∫ t in (0 : ℝ)..b, h t = p b * h b - p 0 := fun b hb ↦ by
    have hint : IntervalIntegrable (fun t ↦ (1 : ℂ) * h t) volume 0 b := by
      simp only [one_mul]; refine intervalIntegrable_iff.mpr ?_
      rw [uIoc_of_le hb.1.le]
      exact integrableOn_transformedOscillatory.mono_set fun _ ht ↦ ⟨ht.1.le, ht.2.trans_lt hb.2⟩
    have hlev := levin_integral_eq (p' := p') (f := fun _ ↦ (1 : ℂ)) (q := q)
      (q' := fun t ↦ 1 / (1 - t) ^ 2) hb.1.le (hp_cont.mono (Icc_subset_Icc_right hb.2.le))
      (continuousOn_id.div (continuousOn_const.sub continuousOn_id) fun t ht ↦
        sub_ne_zero.mpr (ne_of_gt (lt_of_le_of_lt ht.2 hb.2))) (fun t ht ↦ ?_) hint
    · simp only [one_mul, show q 0 = 0 from by simp [q], Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, mul_one] at hlev
      exact hlev
    · have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hb.2⟩
      rcases hode t ht01 with ⟨hp', hreg⟩
      exact ⟨hp', hasDerivAt_div_one_sub ht01.2.ne, by
        push_cast; simpa [div_eq_mul_inv] using
          (regularizedInfiniteODE_iff ⟨ht01.1.le, ht01.2⟩ (p t) (p' t)).mp hreg⟩
  have htend_rhs : Tendsto (fun b ↦ p b * h b - p 0) (𝓝[<] 1) (𝓝 (0 - p 0)) :=
    (tendsto_infiniteOscillatory_boundary ((hp_cont 1 ⟨zero_le_one, le_rfl⟩).mono_of_mem_nhdsWithin
      (Filter.Eventually.mono (Ioc_mem_nhdsLE zero_lt_one) fun _ ht ↦ ⟨ht.1.le, ht.2⟩))
      hp1).sub tendsto_const_nhds
  have hev : (fun b ↦ ∫ t in (0 : ℝ)..b, h t) =ᶠ[𝓝[<] 1] fun b ↦ p b * h b - p 0 :=
    Filter.Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) fun b hb ↦ h_eq b hb
  exact infiniteOscillatory_eq_transformed.trans (by
    simpa [h, q, zero_sub] using
      tendsto_nhds_unique_of_eventuallyEq tendsto_transformedOscillatory_primitive htend_rhs hev)

/-- Polynomial collocation ansatz `∑ k, a k * t ^ k` for the transformed infinite integral. -/
def infiniteCollocationPoly {n : ℕ} (a : Fin n → ℂ) (t : ℝ) : ℂ :=
  ∑ k : Fin n, a k * (t : ℂ) ^ (k : ℕ)
theorem infiniteCollocationPoly_def {n : ℕ} (a : Fin n → ℂ) :
    infiniteCollocationPoly a = fun t : ℝ ↦ ∑ k : Fin n, a k * (t : ℂ) ^ (k : ℕ) := by rfl
@[simp, grind =]
theorem infiniteCollocationPoly_apply {n : ℕ} (a : Fin n → ℂ) (t : ℝ) :
    infiniteCollocationPoly a t = ∑ k : Fin n, a k * (t : ℂ) ^ (k : ℕ) := by rfl

/-- Derivative of `infiniteCollocationPoly`. -/
theorem hasDerivAt_infiniteCollocationPoly {n : ℕ} (a : Fin n → ℂ) (t : ℝ) :
    HasDerivAt (infiniteCollocationPoly a)
      (∑ k : Fin n, a k * ((k : ℕ) : ℂ) * (t : ℂ) ^ ((k : ℕ) - 1)) t := by
  rw [infiniteCollocationPoly_def]; refine HasDerivAt.fun_sum fun k _ ↦ ?_
  convert ((hasDerivAt_pow (k : ℕ) (t : ℂ)).comp_ofReal).const_mul (a k) using 1; ring

/-- Regularized collocation system at nodes `t` for the transformed infinite integral. -/
def infiniteCollocationSystem {n : ℕ} (a : Fin n → ℂ) (t : Fin n → ℝ) : Prop :=
  ∀ j : Fin n, (1 - (t j : ℂ)) ^ 2 *
      (∑ k : Fin n, a k * ((k : ℕ) : ℂ) * (t j : ℂ) ^ ((k : ℕ) - 1)) +
    I * infiniteCollocationPoly a (t j) = (1 - (t j : ℂ)) ^ 2
@[simp, grind =]
theorem infiniteCollocationSystem_iff {n : ℕ} (a : Fin n → ℂ) (t : Fin n → ℝ) :
    infiniteCollocationSystem a t ↔ ∀ j : Fin n, (1 - (t j : ℂ)) ^ 2 *
        (∑ k : Fin n, a k * ((k : ℕ) : ℂ) * (t j : ℂ) ^ ((k : ℕ) - 1)) +
      I * infiniteCollocationPoly a (t j) = (1 - (t j : ℂ)) ^ 2 := by exact Iff.rfl

/-- Collocation quadrature `-p_n(0)` for the transformed infinite oscillatory integral. -/
def infiniteCollocationQuad {n : ℕ} (a : Fin n → ℂ) : ℂ := -infiniteCollocationPoly a 0
theorem infiniteCollocationQuad_def {n : ℕ} (a : Fin n → ℂ) :
    infiniteCollocationQuad a = -infiniteCollocationPoly a 0 := by rfl
@[simp, grind =]
theorem infiniteCollocationQuad_eq {n : ℕ} (a : Fin n → ℂ) (hn : 0 < n) :
    infiniteCollocationQuad a = -a ⟨0, hn⟩ := by
  rw [infiniteCollocationQuad_def, infiniteCollocationPoly_apply,
    Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
  · simp
  · intro k _ hk; simp [zero_pow (fun h ↦ hk (Fin.ext h))]
  · simp

/-! ### 3. Multidimensional Oscillatory Integrals on `[0, 1]^d` -/

/-- The closed unit cube `[0, 1]^d ⊂ ℝ^d`. -/
def unitCube (d : ℕ) : Set (Fin d → ℝ) := Set.pi Set.univ fun _ ↦ Icc (0 : ℝ) 1
theorem unitCube_def (d : ℕ) : unitCube d = Set.pi Set.univ fun _ ↦ Icc (0 : ℝ) 1 := by rfl
@[simp, grind =]
theorem mem_unitCube {d : ℕ} {x : Fin d → ℝ} :
    x ∈ unitCube d ↔ ∀ i : Fin d, 0 ≤ x i ∧ x i ≤ 1 := by
  simp [unitCube_def, Pi.le_def, forall_and]

/-- Measurability of `unitCube`. -/
theorem measurableSet_unitCube (d : ℕ) : MeasurableSet (unitCube d) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

/-- Compactness of `unitCube`. -/
theorem isCompact_unitCube (d : ℕ) : IsCompact (unitCube d) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Partial derivative with respect to coordinate `j` for a complex-valued function on `ℝ^d`. -/
noncomputable def coordDeriv {d : ℕ} (j : Fin d) (p : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  deriv (fun s : ℝ ↦ p (Function.update x j s)) (x j)
theorem coordDeriv_def {d : ℕ} (j : Fin d) (p : (Fin d → ℝ) → ℂ) :
    coordDeriv j p = fun x ↦ deriv (fun s : ℝ ↦ p (Function.update x j s)) (x j) := by rfl
@[simp, grind =]
theorem coordDeriv_apply {d : ℕ} (j : Fin d) (p : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    coordDeriv j p x = deriv (fun s : ℝ ↦ p (Function.update x j s)) (x j) := by rfl

/-- Partial derivative with respect to coordinate `j` for a real-valued function on `ℝ^d`. -/
noncomputable def coordDerivR {d : ℕ} (j : Fin d) (q : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  deriv (fun s : ℝ ↦ q (Function.update x j s)) (x j)
theorem coordDerivR_def {d : ℕ} (j : Fin d) (q : (Fin d → ℝ) → ℝ) :
    coordDerivR j q = fun x ↦ deriv (fun s : ℝ ↦ q (Function.update x j s)) (x j) := by rfl
@[simp, grind =]
theorem coordDerivR_apply {d : ℕ} (j : Fin d) (q : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    coordDerivR j q x = deriv (fun s : ℝ ↦ q (Function.update x j s)) (x j) := by rfl

/-- Updating coordinate `j` of `x` has derivative `Pi.single j 1`. -/
theorem hasDerivAt_update_single {d : ℕ} (x : Fin d → ℝ) (j : Fin d) (a : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Function.update x j s) (Pi.single j (1 : ℝ)) a := by
  have heq : (fun s : ℝ ↦ Function.update x j s) =
      fun s ↦ Function.update x j 0 + s • Pi.single j (1 : ℝ) := by
    ext s i; by_cases h : i = j <;> simp [h]
  rw [heq]
  simpa using ((hasDerivAt_id a).smul_const (Pi.single j (1 : ℝ))).const_add
    (Function.update x j 0)

private theorem hasDerivAt_coord_update {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : (Fin d → ℝ) → E} {x : Fin d → ℝ} (hf : DifferentiableAt ℝ f x)
    (j : Fin d) :
    HasDerivAt (fun s : ℝ ↦ f (Function.update x j s)) (fderiv ℝ f x (Pi.single j 1)) (x j) := by
  have hfa : HasFDerivAt f (fderiv ℝ f x) (Function.update x j (x j)) := by
    rw [Function.update_eq_self]; exact hf.hasFDerivAt
  exact hfa.comp_hasDerivAt (x j) (hasDerivAt_update_single x j (x j))

/-- Identification of `coordDeriv j p x` with `fderiv ℝ p x (Pi.single j 1)`. -/
theorem coordDeriv_eq_fderiv {d : ℕ} {j : Fin d} {p : (Fin d → ℝ) → ℂ} {x : Fin d → ℝ}
    (hp : DifferentiableAt ℝ p x) : coordDeriv j p x = fderiv ℝ p x (Pi.single j 1) := by
  rw [coordDeriv_apply, (hasDerivAt_coord_update hp j).deriv]

/-- Identification of `coordDerivR j q x` with `fderiv ℝ q x (Pi.single j 1)`. -/
theorem coordDerivR_eq_fderiv {d : ℕ} {j : Fin d} {q : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hq : DifferentiableAt ℝ q x) : coordDerivR j q x = fderiv ℝ q x (Pi.single j 1) := by
  rw [coordDerivR_apply, (hasDerivAt_coord_update hq j).deriv]

/-- Locality of `coordDeriv` on open sets. -/
theorem coordDeriv_congr_of_isOpen {d : ℕ} {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    {p₁ p₂ : (Fin d → ℝ) → ℂ} (hp : ∀ y ∈ U, p₁ y = p₂ y) (j : Fin d) {x : Fin d → ℝ}
    (hx : x ∈ U) : coordDeriv j p₁ x = coordDeriv j p₂ x := by
  have hmem : ∀ᶠ s in 𝓝 (x j), Function.update x j s ∈ U :=
    (hasDerivAt_update_single x j (x j)).continuousAt.preimage_mem_nhds
      (by simpa [Function.update_eq_self] using hU.mem_nhds hx)
  simpa [coordDeriv_apply] using
    Filter.EventuallyEq.deriv_eq (Filter.Eventually.mono hmem fun s hs ↦ hp _ hs)

private theorem contDiffOn_coord_fderiv {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set (Fin d → ℝ)} (hU : IsOpen U) {m n : ℕ} (hmn : m + 1 ≤ n)
    {f : (Fin d → ℝ) → E} (hf : ContDiffOn ℝ n f U) (j : Fin d) :
    ContDiffOn ℝ m (fun x ↦ deriv (fun s : ℝ ↦ f (Function.update x j s)) (x j)) U := by
  have hn0 : (n : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  let ev : ((Fin d → ℝ) →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E (Pi.single j (1 : ℝ))
  refine (ev.contDiff.comp_contDiffOn
    (hf.fderivWithin hU.uniqueDiffOn (by exact_mod_cast hmn))).congr fun x hx ↦ ?_
  dsimp only [Function.comp_apply, ev, ContinuousLinearMap.apply_apply]
  rw [(hasDerivAt_coord_update ((hf.differentiableOn hn0).differentiableAt (hU.mem_nhds hx))
    j).deriv, fderivWithin_of_isOpen hU hx]

/-- Regularity preservation for `coordDeriv` on an open set. -/
theorem contDiffOn_coordDeriv {d : ℕ} {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    {m n : ℕ} (hmn : m + 1 ≤ n) {p : (Fin d → ℝ) → ℂ} (hp : ContDiffOn ℝ n p U)
    (j : Fin d) : ContDiffOn ℝ m (coordDeriv j p) U := contDiffOn_coord_fderiv hU hmn hp j

/-- Regularity preservation for `coordDerivR` on an open set. -/
theorem contDiffOn_coordDerivR {d : ℕ} {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    {m n : ℕ} (hmn : m + 1 ≤ n) {q : (Fin d → ℝ) → ℝ} (hq : ContDiffOn ℝ n q U)
    (j : Fin d) : ContDiffOn ℝ m (coordDerivR j q) U := contDiffOn_coord_fderiv hU hmn hq j

/-- Iterated partial derivative along a list of coordinate indices. -/
noncomputable def coordDerivList {d : ℕ} :
    List (Fin d) → ((Fin d → ℝ) → ℂ) → (Fin d → ℝ) → ℂ
  | [], u => u | j :: js, u => coordDeriv j (coordDerivList js u)
theorem coordDerivList_nil {d : ℕ} (u : (Fin d → ℝ) → ℂ) : coordDerivList [] u = u := by rfl
theorem coordDerivList_cons {d : ℕ} (j : Fin d) (js : List (Fin d)) (u : (Fin d → ℝ) → ℂ) :
    coordDerivList (j :: js) u = coordDeriv j (coordDerivList js u) := by rfl

/-- Equivalence of `coordDerivList` with `List.foldr coordDeriv`. -/
theorem coordDerivList_eq_foldr {d : ℕ} (l : List (Fin d)) (u : (Fin d → ℝ) → ℂ) :
    coordDerivList l u = l.foldr coordDeriv u := by
  induction l with | nil => rfl | cons j js ih => simp [coordDerivList_cons, ih]

/-- Regularity preservation for iterated coordinate derivatives along `l`. -/
theorem contDiffOn_coordDerivList {d : ℕ} {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    (l : List (Fin d)) {m n : ℕ} (hmn : m + l.length ≤ n) {u : (Fin d → ℝ) → ℂ}
    (hu : ContDiffOn ℝ n u U) : ContDiffOn ℝ m (coordDerivList l u) U := by
  induction l generalizing m with
  | nil => exact hu.of_le (by exact_mod_cast hmn)
  | cons j js ih =>
      simp only [List.length_cons] at hmn; rw [coordDerivList_cons]
      exact contDiffOn_coordDeriv hU (le_refl (m + 1)) (ih (by omega)) j

/-- Generalized Levin differential operator along a coordinate list `l`. -/
noncomputable def levinOpList {d : ℕ} (l : List (Fin d)) (q : (Fin d → ℝ) → ℝ)
    (p : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  Complex.exp (-I * (q x : ℂ)) * coordDerivList l (fun y ↦ p y * Complex.exp (I * (q y : ℂ))) x
theorem levinOpList_def {d : ℕ} (l : List (Fin d)) (q : (Fin d → ℝ) → ℝ)
    (p : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : levinOpList l q p x =
      Complex.exp (-I * (q x : ℂ)) *
        coordDerivList l (fun y ↦ p y * Complex.exp (I * (q y : ℂ))) x := by rfl
@[simp, grind =]
theorem levinOpList_nil {d : ℕ} (q : (Fin d → ℝ) → ℝ) (p : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    levinOpList ([] : List (Fin d)) q p x = p x := by
  simp [levinOpList_def, coordDerivList_nil, mul_left_comm, ← Complex.exp_add]

/-- The $d$-dimensional Levin differential operator `L^(d)`. -/
noncomputable def levinOp (d : ℕ) (q : (Fin d → ℝ) → ℝ) (p : (Fin d → ℝ) → ℂ)
    (x : Fin d → ℝ) : ℂ := levinOpList (List.finRange d) q p x
theorem levinOp_def (d : ℕ) (q : (Fin d → ℝ) → ℝ) (p : (Fin d → ℝ) → ℂ) :
    levinOp d q p = levinOpList (List.finRange d) q p := by rfl
@[simp, grind =]
theorem levinOp_apply (d : ℕ) (q : (Fin d → ℝ) → ℝ) (p : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    levinOp d q p x = levinOpList (List.finRange d) q p x := by rfl

/-- Single-coordinate Levin factor `(D_j + i q_j)`. -/
noncomputable def levinFactor {d : ℕ} (j : Fin d) (q : (Fin d → ℝ) → ℝ)
    (p : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  coordDeriv j p x + I * (coordDerivR j q x : ℂ) * p x
theorem levinFactor_def {d : ℕ} (j : Fin d) (q : (Fin d → ℝ) → ℝ) (p : (Fin d → ℝ) → ℂ) :
    levinFactor j q p = fun x ↦ coordDeriv j p x + I * (coordDerivR j q x : ℂ) * p x := by rfl
@[simp, grind =]
theorem levinFactor_apply {d : ℕ} (j : Fin d) (q : (Fin d → ℝ) → ℝ) (p : (Fin d → ℝ) → ℂ)
    (x : Fin d → ℝ) :
    levinFactor j q p x = coordDeriv j p x + I * (coordDerivR j q x : ℂ) * p x := by rfl

private theorem contDiffOn_cexp_phase {d : ℕ} {U : Set (Fin d → ℝ)} {n : ℕ}
    {q : (Fin d → ℝ) → ℝ} (hq : ContDiffOn ℝ n q U) (c : ℂ) :
    ContDiffOn ℝ n (fun y ↦ Complex.exp (c * (q y : ℂ))) U :=
  (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn hq)).cexp

private theorem levinOp_mul_cexp_eq {d : ℕ} (q : (Fin d → ℝ) → ℝ) (p : (Fin d → ℝ) → ℂ)
    (x : Fin d → ℝ) : levinOp d q p x * Complex.exp (I * (q x : ℂ)) =
      coordDerivList (List.finRange d) (fun y ↦ p y * Complex.exp (I * (q y : ℂ))) x := by
  rw [levinOp_apply, levinOpList_def, mul_right_comm, ← Complex.exp_add, neg_mul,
    neg_add_cancel, Complex.exp_zero, one_mul]

/-- Product factorization of `levinOpList` on an open set `U`. -/
theorem levinOpList_eq_foldr_levinFactorOn {d : ℕ} {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    (l : List (Fin d)) {q : (Fin d → ℝ) → ℝ} {p : (Fin d → ℝ) → ℂ}
    (hp : ContDiffOn ℝ l.length p U) (hq : ContDiffOn ℝ l.length q U)
    {x : Fin d → ℝ} (hx : x ∈ U) :
    levinOpList l q p x = l.foldr (fun j acc ↦ levinFactor j q acc) p x := by
  induction l generalizing x with
  | nil => simp [levinOpList_nil]
  | cons j js ih =>
      simp only [List.length_cons] at hp hq
      let u := coordDerivList js (fun y ↦ p y * Complex.exp (I * (q y : ℂ)))
      let w := fun y ↦ Complex.exp (-I * (q y : ℂ)) * u y
      have hu : ContDiffOn ℝ 1 u U := contDiffOn_coordDerivList hU js
        (m := 1) (n := js.length + 1) (by omega) (hp.mul (contDiffOn_cexp_phase hq I))
      have hq1 : ContDiffOn ℝ 1 q U := hq.of_le (by exact_mod_cast (by omega : 1 ≤ js.length + 1))
      have hw_diff : DifferentiableAt ℝ w x :=
        (((contDiffOn_cexp_phase hq1 (-I)).mul hu).differentiableOn one_ne_zero).differentiableAt
          (hU.mem_nhds hx)
      have hq_diff : DifferentiableAt ℝ q x :=
        (hq1.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)
      have hdw : HasDerivAt (fun s : ℝ ↦ w (Function.update x j s)) (coordDeriv j w x) (x j) := by
        rw [coordDeriv_eq_fderiv hw_diff]; exact hasDerivAt_coord_update hw_diff j
      have hdq : HasDerivAt (fun s : ℝ ↦ q (Function.update x j s)) (coordDerivR j q x) (x j) := by
        rw [coordDerivR_eq_fderiv hq_diff]; exact hasDerivAt_coord_update hq_diff j
      have hprod := levinODE_hasDerivAt_mul_cexp (f := fun _ ↦ levinFactor j q w x) hdw hdq
        (by simp [levinFactor_apply])
      rw [show (fun s : ℝ ↦ w (Function.update x j s) *
          Complex.exp (I * (q (Function.update x j s) : ℂ))) =
          fun s : ℝ ↦ u (Function.update x j s) from by
        ext s; dsimp only [w]
        rw [mul_right_comm, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero,
          one_mul] ] at hprod
      have hstep : levinOpList (j :: js) q p x = levinFactor j q w x := by
        rw [levinOpList_def, coordDerivList_cons, coordDeriv_apply, hprod.deriv, levinFactor_apply,
          Function.update_eq_self, ← mul_assoc, mul_right_comm, ← Complex.exp_add, neg_mul,
          neg_add_cancel, Complex.exp_zero, one_mul]
      have hcongr : ∀ y ∈ U, w y = js.foldr (fun k acc ↦ levinFactor k q acc) p y := fun y hy ↦
        ih (hp.of_le (by exact_mod_cast Nat.le_succ js.length))
          (hq.of_le (by exact_mod_cast Nat.le_succ js.length)) hy
      rw [hstep, List.foldr_cons, levinFactor_apply, levinFactor_apply,
        coordDeriv_congr_of_isOpen hU hcongr j hx, hcongr x hx]

/-- Product factorization of `levinOp` on an open set `U`. -/
theorem levinOp_eq_foldr_levinFactorOn {d : ℕ} {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    {q : (Fin d → ℝ) → ℝ} {p : (Fin d → ℝ) → ℂ}
    (hp : ContDiffOn ℝ d p U) (hq : ContDiffOn ℝ d q U) {x : Fin d → ℝ} (hx : x ∈ U) :
    levinOp d q p x = (List.finRange d).foldr (fun j acc ↦ levinFactor j q acc) p x :=
  levinOpList_eq_foldr_levinFactorOn hU (List.finRange d)
    (by simpa [List.length_finRange] using hp) (by simpa [List.length_finRange] using hq) hx

/-- Global product factorization of `levinOp` for $C^d$ functions on `ℝ^d`. -/
theorem levinOp_eq_foldr_levinFactor {d : ℕ} {q : (Fin d → ℝ) → ℝ} {p : (Fin d → ℝ) → ℂ}
    (hp : ContDiff ℝ d p) (hq : ContDiff ℝ d q) (x : Fin d → ℝ) :
    levinOp d q p x = (List.finRange d).foldr (fun j acc ↦ levinFactor j q acc) p x :=
  levinOp_eq_foldr_levinFactorOn isOpen_univ hp.contDiffOn hq.contDiffOn (mem_univ x)

/-- Explicit expansion of `L^(2) p` in two dimensions. -/
theorem levinOp_two_eq {U : Set (Fin 2 → ℝ)} (hU : IsOpen U)
    {q : (Fin 2 → ℝ) → ℝ} {p : (Fin 2 → ℝ) → ℂ}
    (hp : ContDiffOn ℝ 2 p U) (hq : ContDiffOn ℝ 2 q U) {x : Fin 2 → ℝ} (hx : x ∈ U) :
    levinOp 2 q p x =
      coordDeriv 0 (coordDeriv 1 p) x + I * (coordDerivR 1 q x : ℂ) * coordDeriv 0 p x +
        I * (coordDerivR 0 q x : ℂ) * coordDeriv 1 p x +
        (I * (coordDerivR 0 (coordDerivR 1 q) x : ℂ) -
          (coordDerivR 0 q x : ℂ) * (coordDerivR 1 q x : ℂ)) * p x := by
  rw [levinOp_eq_foldr_levinFactorOn hU hp hq hx, List.finRange_succ, List.finRange_succ,
    List.finRange_zero]
  simp only [List.map_cons, List.map_nil, Fin.succ_zero_eq_one, List.foldr_cons, List.foldr_nil,
    levinFactor_apply]
  have hd_fun : ∀ (f : (Fin 2 → ℝ) → ℂ), ContDiffOn ℝ 1 f U →
      HasDerivAt (fun s : ℝ ↦ f (Function.update x 0 s)) (coordDeriv 0 f x) (x 0) :=
    fun f hf ↦ by
      have hdf := (hf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)
      rw [coordDeriv_eq_fderiv hdf]; exact hasDerivAt_coord_update hdf 0
  have hd_q1 : HasDerivAt (fun s : ℝ ↦ (coordDerivR 1 q (Function.update x 0 s) : ℂ))
      (coordDerivR 0 (coordDerivR 1 q) x : ℂ) (x 0) := by
    have hq_df := ((contDiffOn_coordDerivR hU (le_refl 2) hq 1).differentiableOn
      one_ne_zero).differentiableAt (hU.mem_nhds hx)
    exact HasDerivAt.ofReal_comp
      (by rw [coordDerivR_eq_fderiv hq_df]; exact hasDerivAt_coord_update hq_df 0)
  have hderiv_all := (hd_fun _ (contDiffOn_coordDeriv hU (le_refl 2) hp 1)).fun_add
    ((hd_q1.const_mul I).fun_mul (hd_fun _ (hp.of_le (by exact_mod_cast (by omega : 1 ≤ 2)))))
  rw [coordDeriv_apply]; simp only [levinFactor_apply]; rw [hderiv_all.deriv]
  simp only [Function.update_eq_self]
  ring_nf; rw [Complex.I_sq]; ring

private theorem foldr_coordDeriv_map_succ_cons {d : ℕ} (l : List (Fin d))
    (H : (Fin (d + 1) → ℝ) → ℂ) (b : ℝ) (y : Fin d → ℝ) :
    (l.map Fin.succ).foldr coordDeriv H (Fin.cons (α := fun _ ↦ ℝ) b y) =
      l.foldr coordDeriv (fun z ↦ H (Fin.cons (α := fun _ ↦ ℝ) b z)) y := by
  induction l generalizing y with
  | nil => rfl
  | cons j js ih =>
      simp only [List.map_cons, List.foldr_cons]
      have hupdate : ∀ s : ℝ, Function.update (Fin.cons (α := fun _ ↦ ℝ) b y) j.succ s =
          Fin.cons (α := fun _ ↦ ℝ) b (Function.update y j s) := fun s ↦ by
        ext i; refine Fin.cases (by simp [(Fin.succ_ne_zero j).symm])
          (fun k ↦ by by_cases hk : k = j <;> simp [hk]) i
      rw [coordDeriv_apply, coordDeriv_apply, Fin.cons_succ]; simp only [hupdate, ih]

private theorem hasDerivAt_cons_zero {d : ℕ} (y : Fin d → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Fin.cons (α := fun _ ↦ ℝ) s y)
      (Pi.single (M := fun _ ↦ ℝ) 0 1) t := by
  have heq : (fun s : ℝ ↦ Fin.cons (α := fun _ ↦ ℝ) s y) =
      fun s ↦ Function.update (Fin.cons (α := fun _ ↦ ℝ) 0 y) 0 s := by
    ext s i; refine Fin.cases (by simp) (fun k ↦ by simp) i
  rw [heq]; exact hasDerivAt_update_single (Fin.cons (α := fun _ ↦ ℝ) 0 y) 0 t

private theorem continuous_cons_zero {d : ℕ} (b : ℝ) :
    Continuous (fun z : Fin d → ℝ ↦ Fin.cons (α := fun _ ↦ ℝ) b z) :=
  continuous_pi fun i ↦ Fin.cases continuous_const (fun k ↦ continuous_apply k) i

/-- Vertex formula for iterated coordinate derivatives integrated over `[0, 1]^d`. -/
theorem setIntegral_unitCube_foldr_coordDeriv_eq_vertex_sumOn {d : ℕ}
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hsub : unitCube d ⊆ U)
    {F : (Fin d → ℝ) → ℂ} (hF : ContDiffOn ℝ d F U) :
    ∫ x in unitCube d, (List.finRange d).foldr coordDeriv F x =
      ∑ ε : Fin d → Bool,
        (-1 : ℂ) ^ (d - (Finset.univ.filter fun j ↦ ε j).card) *
          F (fun j ↦ if ε j then 1 else 0) := by
  induction d with
  | zero =>
      have hF0 : ∀ x : Fin 0 → ℝ, F x = F 0 := fun x ↦ congrArg F (Subsingleton.elim x 0)
      simp only [List.finRange_zero, List.foldr_nil, Fintype.sum_unique]
      rw [setIntegral_congr_fun (measurableSet_unitCube 0) (fun x _ ↦ hF0 x), setIntegral_const,
        measureReal_def, show volume (unitCube 0) = 1 from by
          rw [unitCube_def, MeasureTheory.volume_pi_pi]; simp, ENNReal.toReal_one, one_smul]
      simp [hF0]
  | succ d ih =>
      let G : (Fin (d + 1) → ℝ) → ℂ := ((List.finRange d).map Fin.succ).foldr coordDeriv F
      have hG_cd : ContDiffOn ℝ 1 G U := by
        rw [show G = coordDerivList ((List.finRange d).map Fin.succ) F from
          (coordDerivList_eq_foldr _ F).symm]
        exact contDiffOn_coordDerivList hU ((List.finRange d).map Fin.succ)
          (m := 1) (n := d + 1) (by simp; omega) hF
      have hD0G_cd : ContDiffOn ℝ 0 (coordDeriv 0 G) U :=
        contDiffOn_coordDeriv hU (le_refl 1) hG_cd 0
      have hcons_mem : ∀ {b : ℝ} {y : Fin d → ℝ}, b ∈ Icc (0 : ℝ) 1 → y ∈ unitCube d →
          Fin.cons (α := fun _ ↦ ℝ) b y ∈ unitCube (d + 1) := fun hb hy ↦
        mem_unitCube.mpr (Fin.forall_fin_succ.mpr ⟨hb, fun k ↦ mem_unitCube.mp hy k⟩)
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
      have he_mp : MeasurePreserving e.symm (volume.prod volume) volume :=
        (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ ↦ ℝ) 0).symm
      have he_symm_eq : ∀ p : ℝ × (Fin d → ℝ),
          e.symm p = Fin.cons (α := fun _ ↦ ℝ) p.1 p.2 := fun p ↦ by
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      have hpre : e.symm ⁻¹' unitCube (d + 1) = Icc (0 : ℝ) 1 ×ˢ unitCube d := by
        ext p; rw [mem_preimage, he_symm_eq, mem_prod, mem_unitCube, mem_unitCube]
        exact Fin.forall_fin_succ.trans (by simp)
      have hsplit : ∫ x in unitCube (d + 1), (List.finRange (d + 1)).foldr coordDeriv F x =
          ∫ y in unitCube d, (G (Fin.cons (α := fun _ ↦ ℝ) 1 y) -
            G (Fin.cons (α := fun _ ↦ ℝ) 0 y)) := by
        rw [List.finRange_succ, List.foldr_cons]
        change ∫ x in unitCube (d + 1), coordDeriv 0 G x = _
        have h1 := he_mp.setIntegral_preimage_emb e.symm.measurableEmbedding
          (coordDeriv 0 G) (unitCube (d + 1))
        rw [hpre] at h1; simp_rw [he_symm_eq] at h1
        have hswap : ∫ x : ℝ × (Fin d → ℝ) in Icc (0 : ℝ) 1 ×ˢ unitCube d,
            coordDeriv 0 G (Fin.cons (α := fun _ ↦ ℝ) x.1 x.2) ∂volume.prod volume =
          ∫ p : (Fin d → ℝ) × ℝ in unitCube d ×ˢ Icc (0 : ℝ) 1,
            coordDeriv 0 G (Fin.cons (α := fun _ ↦ ℝ) p.2 p.1) ∂volume.prod volume := by
          simpa [Prod.swap] using MeasureTheory.setIntegral_prod_swap (unitCube d) (Icc (0 : ℝ) 1)
            (fun p : (Fin d → ℝ) × ℝ ↦ coordDeriv 0 G (Fin.cons (α := fun _ ↦ ℝ) p.2 p.1))
        have h_int_swap : IntegrableOn (fun p : (Fin d → ℝ) × ℝ ↦
            coordDeriv 0 G (Fin.cons (α := fun _ ↦ ℝ) p.2 p.1))
            (unitCube d ×ˢ Icc (0 : ℝ) 1) := by
          refine ((hD0G_cd.continuousOn.comp ?_ ?_).integrableOn_compact
            ((isCompact_unitCube d).prod isCompact_Icc))
          · exact (continuous_pi fun i ↦ Fin.cases continuous_snd
              (fun k ↦ (continuous_apply k).comp continuous_fst) i).continuousOn
          · intro p hp; exact hsub (hcons_mem hp.2 hp.1)
        rw [← h1, hswap, MeasureTheory.setIntegral_prod _ h_int_swap]
        refine setIntegral_congr_fun (measurableSet_unitCube d) fun y hy ↦ ?_; dsimp only
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le zero_le_one]
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s : ℝ ↦ G (Fin.cons (α := fun _ ↦ ℝ) s y)) (fun t ht ↦ ?_) ?_
        · rw [uIcc_of_le zero_le_one] at ht
          have hdG := (hG_cd.differentiableOn one_ne_zero).differentiableAt
            (hU.mem_nhds (hsub (hcons_mem ht hy)))
          rw [coordDeriv_eq_fderiv hdG]
          exact hdG.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_cons_zero y t)
        · refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le zero_le_one]
          exact hD0G_cd.continuousOn.comp (continuous_pi fun i ↦ Fin.cases continuous_id
            (fun _ ↦ continuous_const) i).continuousOn fun t ht ↦ hsub (hcons_mem ht hy)
      have hG_int_bd : ∀ b ∈ Icc (0 : ℝ) 1,
          IntegrableOn (fun y : Fin d → ℝ ↦ G (Fin.cons (α := fun _ ↦ ℝ) b y)) (unitCube d) :=
        fun b hb ↦ (hG_cd.continuousOn.comp (continuous_cons_zero b).continuousOn fun y hy ↦
          hsub (hcons_mem hb hy)).integrableOn_compact (isCompact_unitCube d)
      have h_face : ∀ b ∈ Icc (0 : ℝ) 1,
          (∫ y in unitCube d, G (Fin.cons (α := fun _ ↦ ℝ) b y)) = ∑ ε : Fin d → Bool,
            (-1 : ℂ) ^ (d - (Finset.univ.filter fun j ↦ ε j).card) *
              F (Fin.cons (α := fun _ ↦ ℝ) b (fun j ↦ if ε j then 1 else 0)) := fun b hb ↦ by
        dsimp only [G]; simp_rw [foldr_coordDeriv_map_succ_cons]
        exact ih (hU.preimage (continuous_cons_zero b)) (fun z hz ↦ hsub (hcons_mem hb hz))
          ((hF.of_le (by exact_mod_cast Nat.le_succ d)).comp (contDiff_pi.mpr fun i ↦
            Fin.cases contDiff_const (fun k ↦ contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) k)
              i).contDiffOn (mapsTo_preimage _ _))
      rw [hsplit, integral_sub (hG_int_bd 1 ⟨zero_le_one, le_rfl⟩)
        (hG_int_bd 0 ⟨le_rfl, zero_le_one⟩), h_face 1 ⟨zero_le_one, le_rfl⟩,
        h_face 0 ⟨le_rfl, zero_le_one⟩,
        ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (d + 1) ↦ Bool)),
        Fintype.sum_prod_type, Fintype.sum_bool]
      have hterm : ∀ (b : Bool) (ε : Fin d → Bool),
          (Finset.univ.filter fun j : Fin (d + 1) ↦
            Fin.consEquiv (fun _ : Fin (d + 1) ↦ Bool) (b, ε) j).card =
            (if b then 1 else 0) + (Finset.univ.filter fun j : Fin d ↦ ε j).card := fun b ε ↦ by
        have hset : (Finset.univ.filter fun j : Fin (d + 1) ↦
            Fin.consEquiv (fun _ : Fin (d + 1) ↦ Bool) (b, ε) j) = (if b then {0} else ∅) ∪
              (Finset.univ.filter fun j : Fin d ↦ ε j).map ⟨Fin.succ, Fin.succ_injective d⟩ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_map, Function.Embedding.coeFn_mk]
          refine Fin.cases (by cases b <;> simp) (fun k ↦ by cases b <;> simp) j
        rw [hset, Finset.card_union_of_disjoint, Finset.card_map]
        · cases b <;> simp
        · cases b <;> simp [Finset.disjoint_left]
      have hvert : ∀ (b : Bool) (ε : Fin d → Bool),
          (fun j : Fin (d + 1) ↦
            if Fin.consEquiv (fun _ : Fin (d + 1) ↦ Bool) (b, ε) j then (1 : ℝ) else 0) =
            Fin.cons (α := fun _ ↦ ℝ) (if b then (1 : ℝ) else 0)
              (fun j ↦ if ε j then 1 else 0) := fun b ε ↦ by
        ext j; refine Fin.cases (by simp) (fun k ↦ by simp) j
      simp_rw [hterm, hvert]; simp only [↓reduceIte, Bool.false_eq_true, zero_add]
      rw [sub_eq_add_neg]; congr 1
      · refine Finset.sum_congr rfl fun ε _ ↦ ?_
        rw [show d + 1 - (1 + (Finset.univ.filter fun j ↦ ε j).card) =
          d - (Finset.univ.filter fun j ↦ ε j).card by omega]
      · rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun ε _ ↦ ?_
        have hle : (Finset.univ.filter fun j : Fin d ↦ ε j).card ≤ d :=
          (Finset.card_filter_le _ _).trans (by simp)
        rw [show d + 1 - (Finset.univ.filter fun j ↦ ε j).card =
          (d - (Finset.univ.filter fun j ↦ ε j).card) + 1 by omega, pow_succ]
        ring

/-- Global vertex formula for iterated coordinate derivatives of $C^d$ functions on `[0, 1]^d`. -/
theorem setIntegral_unitCube_foldr_coordDeriv_eq_vertex_sum {d : ℕ} {F : (Fin d → ℝ) → ℂ}
    (hF : ContDiff ℝ d F) :
    ∫ x in unitCube d, (List.finRange d).foldr coordDeriv F x =
      ∑ ε : Fin d → Bool,
        (-1 : ℂ) ^ (d - (Finset.univ.filter fun j ↦ ε j).card) *
          F (fun j ↦ if ε j then 1 else 0) :=
  setIntegral_unitCube_foldr_coordDeriv_eq_vertex_sumOn isOpen_univ (subset_univ _) hF.contDiffOn

/-- Multidimensional Levin integration formula on `[0, 1]^d` over an open neighborhood `U`. -/
theorem levin_multi_integral_eq_vertex_sumOn {d : ℕ} {U : Set (Fin d → ℝ)}
    (hU : IsOpen U) (hsub : unitCube d ⊆ U) {q : (Fin d → ℝ) → ℝ} {p f : (Fin d → ℝ) → ℂ}
    (hp : ContDiffOn ℝ d p U) (hq : ContDiffOn ℝ d q U)
    (hpde : ∀ x ∈ unitCube d, levinOp d q p x = f x) :
    ∫ x in unitCube d, f x * Complex.exp (I * (q x : ℂ)) =
      ∑ ε : Fin d → Bool,
        (-1 : ℂ) ^ (d - (Finset.univ.filter fun j ↦ ε j).card) *
          (p (fun j ↦ if ε j then 1 else 0) *
            Complex.exp (I * (q (fun j ↦ if ε j then 1 else 0) : ℂ))) := by
  have hcongr : EqOn (fun x ↦ f x * Complex.exp (I * (q x : ℂ)))
      (fun x ↦ (List.finRange d).foldr coordDeriv (fun y ↦ p y * Complex.exp (I * (q y : ℂ))) x)
      (unitCube d) := fun x hx ↦ by
    dsimp only; rw [← hpde x hx, levinOp_mul_cexp_eq, coordDerivList_eq_foldr]
  rw [setIntegral_congr_fun (measurableSet_unitCube d) hcongr]
  exact setIntegral_unitCube_foldr_coordDeriv_eq_vertex_sumOn hU hsub
    (hp.mul (contDiffOn_cexp_phase hq I))

/-- Global multidimensional Levin vertex integration formula for $C^d$ functions on `[0, 1]^d`. -/
theorem levin_multi_integral_eq_vertex_sum {d : ℕ} {q : (Fin d → ℝ) → ℝ} {p f : (Fin d → ℝ) → ℂ}
    (hp : ContDiff ℝ d p) (hq : ContDiff ℝ d q)
    (hpde : ∀ x ∈ unitCube d, levinOp d q p x = f x) :
    ∫ x in unitCube d, f x * Complex.exp (I * (q x : ℂ)) =
      ∑ ε : Fin d → Bool,
        (-1 : ℂ) ^ (d - (Finset.univ.filter fun j ↦ ε j).card) *
          (p (fun j ↦ if ε j then 1 else 0) *
            Complex.exp (I * (q (fun j ↦ if ε j then 1 else 0) : ℂ))) :=
  levin_multi_integral_eq_vertex_sumOn isOpen_univ (subset_univ _) hp.contDiffOn hq.contDiffOn hpde

/-- Linear combination of basis functions for the $d$-dimensional collocation ansatz. -/
def dCollocationApprox {d N : ℕ} (a : Fin N → ℂ) (u : Fin N → (Fin d → ℝ) → ℂ)
    (x : Fin d → ℝ) : ℂ := ∑ k : Fin N, a k * u k x
theorem dCollocationApprox_def {d N : ℕ} (a : Fin N → ℂ) (u : Fin N → (Fin d → ℝ) → ℂ) :
    dCollocationApprox a u = fun x ↦ ∑ k : Fin N, a k * u k x := by rfl
@[simp, grind =]
theorem dCollocationApprox_apply {d N : ℕ} (a : Fin N → ℂ) (u : Fin N → (Fin d → ℝ) → ℂ)
    (x : Fin d → ℝ) : dCollocationApprox a u x = ∑ k : Fin N, a k * u k x := by rfl

private theorem coordDerivList_finset_sum {d N : ℕ} {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    (l : List (Fin d)) (a : Fin N → ℂ) (g : Fin N → (Fin d → ℝ) → ℂ)
    (hg : ∀ k, ContDiffOn ℝ l.length (g k) U) {x : Fin d → ℝ} (hx : x ∈ U) :
    coordDerivList l (fun y ↦ ∑ k : Fin N, a k * g k y) x =
      ∑ k : Fin N, a k * coordDerivList l (g k) x := by
  induction l generalizing x with
  | nil => simp [coordDerivList_nil]
  | cons j js ih =>
      simp only [List.length_cons] at hg
      have hcongr : ∀ y ∈ U, coordDerivList js (fun z ↦ ∑ k : Fin N, a k * g k z) y =
          ∑ k : Fin N, a k * coordDerivList js (g k) y := fun y hy ↦
        ih (fun k ↦ (hg k).of_le (by exact_mod_cast Nat.le_succ js.length)) hy
      rw [coordDerivList_cons, coordDeriv_congr_of_isOpen hU hcongr j hx]
      have hterm : ∀ k : Fin N, HasDerivAt
          (fun s : ℝ ↦ a k * coordDerivList js (g k) (Function.update x j s))
          (a k * coordDeriv j (coordDerivList js (g k)) x) (x j) := fun k ↦ by
        have hdf := ((contDiffOn_coordDerivList hU js (m := 1) (n := js.length + 1) (by omega)
          (hg k)).differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)
        exact HasDerivAt.const_mul (a k)
          (by rw [coordDeriv_eq_fderiv hdf]; exact hasDerivAt_coord_update hdf j)
      rw [coordDeriv_apply, (HasDerivAt.fun_sum fun k _ ↦ hterm k).deriv]
      simp_rw [coordDerivList_cons]

/-- Expanded linear collocation system for the $d$-dimensional Levin method. -/
noncomputable def dCollocationSystem {d N : ℕ} (a : Fin N → ℂ)
    (u : Fin N → (Fin d → ℝ) → ℂ) (q : (Fin d → ℝ) → ℝ)
    (f : (Fin d → ℝ) → ℂ) (x : Fin N → Fin d → ℝ) : Prop :=
  ∀ j : Fin N, ∑ k : Fin N, a k * levinOp d q (u k) (x j) = f (x j)
@[simp, grind =]
theorem dCollocationSystem_iff {d N : ℕ} (a : Fin N → ℂ) (u : Fin N → (Fin d → ℝ) → ℂ)
    (q : (Fin d → ℝ) → ℝ) (f : (Fin d → ℝ) → ℂ) (x : Fin N → Fin d → ℝ) :
    dCollocationSystem a u q f x ↔
      ∀ j : Fin N, ∑ k : Fin N, a k * levinOp d q (u k) (x j) = f (x j) := by exact Iff.rfl

/-- Equivalence between enforcing `levinOp d q (dCollocationApprox a u) = f` at nodes `x`
and solving `dCollocationSystem`. -/
theorem dCollocationSystem_iff_pde {d N : ℕ} {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    (a : Fin N → ℂ) (u : Fin N → (Fin d → ℝ) → ℂ) (q : (Fin d → ℝ) → ℝ)
    (f : (Fin d → ℝ) → ℂ) (x : Fin N → Fin d → ℝ) (hx : ∀ j, x j ∈ U)
    (hu : ∀ k, ContDiffOn ℝ d (u k) U) (hq : ContDiffOn ℝ d q U) :
    (∀ j : Fin N, levinOp d q (dCollocationApprox a u) (x j) = f (x j)) ↔
      dCollocationSystem a u q f x := by
  refine forall_congr' fun j ↦ ?_
  rw [show levinOp d q (dCollocationApprox a u) (x j) =
      ∑ k : Fin N, a k * levinOp d q (u k) (x j) from by
    rw [levinOp_apply, levinOpList_def, show (fun y ↦ dCollocationApprox a u y *
        Complex.exp (I * (q y : ℂ))) =
        fun y ↦ ∑ k : Fin N, a k * (u k y * Complex.exp (I * (q y : ℂ))) from by
      ext y; simp only [dCollocationApprox_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring]
    rw [coordDerivList_finset_sum hU (List.finRange d) a
      (fun k y ↦ u k y * Complex.exp (I * (q y : ℂ))) (fun k ↦ by
        simpa [List.length_finRange] using (hu k).mul (contDiffOn_cexp_phase hq I)) (hx j)]
    simp only [levinOp_apply, levinOpList_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring]

/-- Multidimensional Levin collocation quadrature formula on the vertices of `[0, 1]^d`. -/
noncomputable def dCollocationQuad {d N : ℕ} (a : Fin N → ℂ)
    (u : Fin N → (Fin d → ℝ) → ℂ) (q : (Fin d → ℝ) → ℝ) : ℂ :=
  ∑ ε : Fin d → Bool,
    (-1 : ℂ) ^ (d - (Finset.univ.filter fun j ↦ ε j).card) *
      (dCollocationApprox a u (fun j ↦ if ε j then 1 else 0) *
        Complex.exp (I * (q (fun j ↦ if ε j then 1 else 0) : ℂ)))
theorem dCollocationQuad_def {d N : ℕ} (a : Fin N → ℂ) (u : Fin N → (Fin d → ℝ) → ℂ)
    (q : (Fin d → ℝ) → ℝ) : dCollocationQuad a u q = ∑ ε : Fin d → Bool,
      (-1 : ℂ) ^ (d - (Finset.univ.filter fun j ↦ ε j).card) * (dCollocationApprox a u
        (fun j ↦ if ε j then 1 else 0) * Complex.exp (I * (q (fun j ↦ if ε j then 1 else 0) : ℂ)))
    := by rfl
@[simp, grind =]
theorem dCollocationQuad_apply {d N : ℕ} (a : Fin N → ℂ) (u : Fin N → (Fin d → ℝ) → ℂ)
    (q : (Fin d → ℝ) → ℝ) : dCollocationQuad a u q = ∑ ε : Fin d → Bool,
      (-1 : ℂ) ^ (d - (Finset.univ.filter fun j ↦ ε j).card) * (dCollocationApprox a u
        (fun j ↦ if ε j then 1 else 0) * Complex.exp (I * (q (fun j ↦ if ε j then 1 else 0) : ℂ)))
    := by rfl

/-- Residual error bound for `dCollocationQuad` over `[0, 1]^d`. -/
theorem dCollocationQuad_error_le {d N : ℕ} {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    (hsub : unitCube d ⊆ U) (a : Fin N → ℂ) (u : Fin N → (Fin d → ℝ) → ℂ)
    (q : (Fin d → ℝ) → ℝ) (f : (Fin d → ℝ) → ℂ)
    (hu : ∀ k, ContDiffOn ℝ d (u k) U) (hq : ContDiffOn ℝ d q U)
    (hf_int : IntegrableOn (fun x ↦ f x * Complex.exp (I * (q x : ℂ))) (unitCube d)) :
    ‖(∫ x in unitCube d, f x * Complex.exp (I * (q x : ℂ))) - dCollocationQuad a u q‖ ≤
      ∫ x in unitCube d, ‖f x - levinOp d q (dCollocationApprox a u) x‖ := by
  have hp_cd : ContDiffOn ℝ d (dCollocationApprox a u) U := by
    rw [dCollocationApprox_def]; exact ContDiffOn.sum fun k _ ↦ contDiffOn_const.mul (hu k)
  have hp_int : IntegrableOn
      (fun x ↦ levinOp d q (dCollocationApprox a u) x * Complex.exp (I * (q x : ℂ)))
      (unitCube d) :=
    (((contDiffOn_coordDerivList hU (List.finRange d) (m := 0) (n := d) (by simp)
      (hp_cd.mul (contDiffOn_cexp_phase hq I))).continuousOn.mono hsub).integrableOn_compact
      (isCompact_unitCube d)).congr_fun (fun x _ ↦ (levinOp_mul_cexp_eq q _ x).symm)
      (measurableSet_unitCube d)
  have hquad : dCollocationQuad a u q =
      ∫ x in unitCube d, levinOp d q (dCollocationApprox a u) x * Complex.exp (I * (q x : ℂ)) :=
    (levin_multi_integral_eq_vertex_sumOn hU hsub hp_cd hq fun _ _ ↦ rfl).symm
  rw [hquad, ← integral_sub hf_int hp_int]
  exact (norm_integral_le_integral_norm _).trans_eq
    (setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ norm_sub_mul_cexp _ _ _)

/-- Tensor-product polynomial approximation of degree at most `n` in each variable on `ℝ^d`. -/
def tensorProductPoly (d n : ℕ) (a : (Fin d → Fin (n + 1)) → ℂ) (x : Fin d → ℝ) : ℂ :=
  ∑ α : Fin d → Fin (n + 1), a α * ∏ j : Fin d, (x j : ℂ) ^ (α j : ℕ)
theorem tensorProductPoly_def (d n : ℕ) (a : (Fin d → Fin (n + 1)) → ℂ) :
    tensorProductPoly d n a = fun x ↦
      ∑ α : Fin d → Fin (n + 1), a α * ∏ j : Fin d, (x j : ℂ) ^ (α j : ℕ) := by rfl
@[simp, grind =]
theorem tensorProductPoly_apply (d n : ℕ) (a : (Fin d → Fin (n + 1)) → ℂ) (x : Fin d → ℝ) :
    tensorProductPoly d n a x =
      ∑ α : Fin d → Fin (n + 1), a α * ∏ j : Fin d, (x j : ℂ) ^ (α j : ℕ) := by rfl

/-- Cardinality `(n + 1)^d` of the tensor-product polynomial multi-index set. -/
theorem tensorProductPoly_card_indices (d n : ℕ) :
    Fintype.card (Fin d → Fin (n + 1)) = (n + 1) ^ d := by simp

/-- Smoothness of every tensor-product polynomial on `ℝ^d`. -/
theorem contDiff_tensorProductPoly (d n : ℕ) (a : (Fin d → Fin (n + 1)) → ℂ) :
    ContDiff ℝ ⊤ (tensorProductPoly d n a) := by
  classical
  rw [tensorProductPoly_def]
  refine ContDiff.sum fun α _ ↦ contDiff_const.mul ?_
  refine Finset.univ.induction_on contDiff_const fun j t hj iht ↦ ?_
  simpa [Finset.prod_insert hj] using ((Complex.ofRealCLM.contDiff.comp
    (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) j)).pow (α j : ℕ)).mul iht

/-- Equidistant tensor-product collocation grid `(j_1 / n, ..., j_d / n)` in `[0, 1]^d`. -/
noncomputable def equidistantCollocationGrid (d n : ℕ) (j : Fin d → Fin (n + 1))
    (i : Fin d) : ℝ := ((j i : ℕ) : ℝ) / n
theorem equidistantCollocationGrid_def (d n : ℕ) (j : Fin d → Fin (n + 1)) :
    equidistantCollocationGrid d n j = fun i ↦ ((j i : ℕ) : ℝ) / n := by rfl
@[simp, grind =]
theorem equidistantCollocationGrid_apply (d n : ℕ) (j : Fin d → Fin (n + 1)) (i : Fin d) :
    equidistantCollocationGrid d n j i = ((j i : ℕ) : ℝ) / n := by rfl

/-- Every equidistant tensor-product collocation node lies in `[0, 1]^d`. -/
theorem equidistantCollocationGrid_mem_unitCube {d n : ℕ} (hn : 0 < n)
    (j : Fin d → Fin (n + 1)) : equidistantCollocationGrid d n j ∈ unitCube d := by
  refine mem_unitCube.mpr fun i ↦ ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  rw [equidistantCollocationGrid_apply, div_le_one (Nat.cast_pos.mpr hn)]
  exact_mod_cast Nat.lt_succ_iff.mp (j i).isLt

end Papers.arxiv_2609_06152
