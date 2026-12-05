module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavinia Bîrdac, Alexandru Fikl, Eva
   Kaslik, Raluca Mureșan, "Macroscopic Multistability and Bifurcations in Theta-Neuron
   Networks with Distributed Delays", arXiv:2607.17645, https://arxiv.org/abs/2607.17645.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2607_17645.Kernels

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Admissible and Phase-Regular Delay Kernels

This module formalizes the three concrete delay kernel families analyzed in the paper:

* **Dirac (discrete) delay kernel**: reference measure `δ₁`, rescaled family `l_τ = δ_τ` (`τ ≥ 0`),
  Laplace–Stieltjes transform `L(ξ) = exp (-ξ)`, modulus `r(ν) = 1`, and phase `a(ν) = ν`.
* **Weak Gamma (exponential) kernel**: reference density `h(u) = exp (-u)` on `(0, ∞)`,
  Laplace–Stieltjes transform `L(ξ) = (1 + ξ)⁻¹` for `Re ξ > -1`, modulus
  `r(ν) = (√(1 + ν²))⁻¹`, and phase `a(ν) = arctan ν`.
* **Strong Gamma (Erlang-2) kernel**: reference density `h(u) = 4 u exp (-2 u)` on `(0, ∞)`,
  Laplace–Stieltjes transform `L(ξ) = 4 / (2 + ξ)²` for `Re ξ > -2`, modulus
  `r(ν) = 4 / (4 + ν²)`, and phase `a(ν) = 2 arctan (ν / 2)`.

Each family is proved to satisfy `IsAdmissibleDelayKernel` and `IsPhaseRegularKernel` under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2607_17645.diracRefMeasure`,
  `Papers.arxiv_2607_17645.diracDelayFamily`,
  `Papers.arxiv_2607_17645.isAdmissibleDelayKernel_dirac`,
  `Papers.arxiv_2607_17645.laplaceStieltjes_diracRef`,
  `Papers.arxiv_2607_17645.isPhaseRegularKernel_dirac`.
* `Papers.arxiv_2607_17645.weakGammaDensity`,
  `Papers.arxiv_2607_17645.weakGammaRefMeasure`,
  `Papers.arxiv_2607_17645.weakGammaDelayFamily`,
  `Papers.arxiv_2607_17645.isAdmissibleDelayKernel_weakGamma`,
  `Papers.arxiv_2607_17645.laplaceStieltjes_weakGamma`,
  `Papers.arxiv_2607_17645.weakGammaRadius`,
  `Papers.arxiv_2607_17645.weakGammaPhase`,
  `Papers.arxiv_2607_17645.isPhaseRegularKernel_weakGamma`.
* `Papers.arxiv_2607_17645.strongGammaDensity`,
  `Papers.arxiv_2607_17645.strongGammaRefMeasure`,
  `Papers.arxiv_2607_17645.strongGammaDelayFamily`,
  `Papers.arxiv_2607_17645.isAdmissibleDelayKernel_strongGamma`,
  `Papers.arxiv_2607_17645.laplaceStieltjes_strongGamma`,
  `Papers.arxiv_2607_17645.strongGammaRadius`,
  `Papers.arxiv_2607_17645.strongGammaPhase`,
  `Papers.arxiv_2607_17645.isPhaseRegularKernel_strongGamma`.

## Source correspondence

* `article_theta.tex` (`arXiv:2607.17645`):
  Section 2.2,
  Section 4.2.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Complex

namespace Papers.arxiv_2607_17645

/-! ### Private improper integral helpers for exponential-polynomial densities -/

private lemma laplaceStieltjes_densityRefMeasure {h : ℝ → ℝ}
    (hh_meas : Measurable h) (hh_nonneg : ∀ u : ℝ, 0 < u → 0 ≤ h u) (ξ : ℂ) :
    laplaceStieltjes (densityRefMeasure h) ξ =
      ∫ u in Ioi (0 : ℝ), (h u : ℂ) * Complex.exp (-ξ * (u : ℂ)) := by
  rw [laplaceStieltjes_apply, densityRefMeasure_def]
  have hfin : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))), ENNReal.ofReal (h u) < ⊤ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) hfin]
  refine integral_congr_ae ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_
  change (ENNReal.ofReal (h u)).toReal • Complex.exp (-ξ * (u : ℂ)) =
    (h u : ℂ) * Complex.exp (-ξ * (u : ℂ))
  rw [ENNReal.toReal_ofReal (hh_nonneg u hu), Complex.real_smul]

private lemma tendsto_exp_neg_mul_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun u : ℝ ↦ Real.exp (-a * u)) atTop (𝓝 0) := by
  refine Real.tendsto_exp_atBot.comp ?_
  exact Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha) tendsto_id

private lemma tendsto_mul_exp_neg_mul_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun u : ℝ ↦ u * Real.exp (-a * u)) atTop (𝓝 0) := by
  have ha2 : 0 < a / 2 := half_pos ha
  refine squeeze_zero_norm' (a := fun u : ℝ ↦ (2 / a) * Real.exp (-(a / 2) * u)) ?_ ?_
  · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with u hu
    have hu0 : 0 ≤ u := le_of_lt hu
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hu0 (Real.exp_nonneg _))]
    have hlin : (a / 2) * u ≤ Real.exp ((a / 2) * u) := by
      have := Real.add_one_le_exp ((a / 2) * u)
      linarith
    have hu_le : u ≤ (2 / a) * Real.exp ((a / 2) * u) := by
      have : u * (a / 2) ≤ Real.exp ((a / 2) * u) := by linarith
      calc
        u = u * (a / 2) * (2 / a) := by field_simp [ha.ne']
        _ ≤ Real.exp ((a / 2) * u) * (2 / a) := mul_le_mul_of_nonneg_right this (by positivity)
        _ = (2 / a) * Real.exp ((a / 2) * u) := mul_comm _ _
    have hexp : Real.exp ((a / 2) * u) * Real.exp (-a * u) = Real.exp (-(a / 2) * u) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      u * Real.exp (-a * u) ≤ ((2 / a) * Real.exp ((a / 2) * u)) * Real.exp (-a * u) :=
        mul_le_mul_of_nonneg_right hu_le (Real.exp_nonneg _)
      _ = (2 / a) * Real.exp (-(a / 2) * u) := by rw [mul_assoc, hexp]
  · simpa using (tendsto_exp_neg_mul_atTop ha2).const_mul (2 / a)

private lemma tendsto_sq_mul_exp_neg_mul_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun u : ℝ ↦ u ^ 2 * Real.exp (-a * u)) atTop (𝓝 0) := by
  have hhalf := tendsto_mul_exp_neg_mul_atTop (half_pos ha)
  have hprod : Tendsto (fun u : ℝ ↦ (u * Real.exp (-(a / 2) * u)) * (u * Real.exp (-(a / 2) * u)))
      atTop (𝓝 (0 * 0)) := hhalf.mul hhalf
  rw [mul_zero] at hprod
  refine hprod.congr fun u ↦ ?_
  have hexp : Real.exp (-(a / 2) * u) * Real.exp (-(a / 2) * u) = Real.exp (-a * u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    (u * Real.exp (-(a / 2) * u)) * (u * Real.exp (-(a / 2) * u)) =
        u ^ 2 * (Real.exp (-(a / 2) * u) * Real.exp (-(a / 2) * u)) := by ring
    _ = u ^ 2 * Real.exp (-a * u) := by rw [hexp]

private lemma integrableOn_mul_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun u : ℝ ↦ u * Real.exp (-a * u)) (Ioi 0) volume := by
  have ha2 : 0 < a / 2 := half_pos ha
  have hdom : IntegrableOn (fun u : ℝ ↦ (2 / a) * Real.exp (-(a / 2) * u)) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (a := -(a / 2)) (by linarith) 0).const_mul (2 / a)
  refine hdom.mono' (by fun_prop) ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Eventually.of_forall fun u hu ↦ ?_
  have hu0 : 0 ≤ u := le_of_lt hu
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hu0 (Real.exp_nonneg _))]
  have hlin : (a / 2) * u ≤ Real.exp ((a / 2) * u) := by
    have := Real.add_one_le_exp ((a / 2) * u)
    linarith
  have hu_le : u ≤ (2 / a) * Real.exp ((a / 2) * u) := by
    calc
      u = ((a / 2) * u) * (2 / a) := by field_simp [ha.ne']
      _ ≤ Real.exp ((a / 2) * u) * (2 / a) := mul_le_mul_of_nonneg_right hlin (by positivity)
      _ = (2 / a) * Real.exp ((a / 2) * u) := mul_comm _ _
  have hexp : Real.exp ((a / 2) * u) * Real.exp (-a * u) = Real.exp (-(a / 2) * u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    u * Real.exp (-a * u) ≤ ((2 / a) * Real.exp ((a / 2) * u)) * Real.exp (-a * u) :=
      mul_le_mul_of_nonneg_right hu_le (Real.exp_nonneg _)
    _ = (2 / a) * Real.exp (-(a / 2) * u) := by rw [mul_assoc, hexp]

private lemma integrableOn_sq_mul_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun u : ℝ ↦ u ^ 2 * Real.exp (-a * u)) (Ioi 0) volume := by
  have ha3 : 0 < a / 3 := by positivity
  have hdom : IntegrableOn (fun u : ℝ ↦ (3 / a) ^ 2 * Real.exp (-(a / 3) * u)) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (a := -(a / 3)) (by linarith) 0).const_mul ((3 / a) ^ 2)
  refine hdom.mono' (by fun_prop) ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Eventually.of_forall fun u hu ↦ ?_
  have hu0 : 0 ≤ u := le_of_lt hu
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg u) (Real.exp_nonneg _))]
  have hlin : (a / 3) * u ≤ Real.exp ((a / 3) * u) := by
    have := Real.add_one_le_exp ((a / 3) * u)
    linarith
  have hu_le : u ≤ (3 / a) * Real.exp ((a / 3) * u) := by
    calc
      u = ((a / 3) * u) * (3 / a) := by field_simp [ha.ne']
      _ ≤ Real.exp ((a / 3) * u) * (3 / a) := mul_le_mul_of_nonneg_right hlin (by positivity)
      _ = (3 / a) * Real.exp ((a / 3) * u) := mul_comm _ _
  have hsq : u ^ 2 ≤ ((3 / a) * Real.exp ((a / 3) * u)) ^ 2 :=
    pow_le_pow_left₀ hu0 hu_le 2
  have hexp : (Real.exp ((a / 3) * u)) ^ 2 * Real.exp (-a * u) = Real.exp (-(a / 3) * u) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc
    u ^ 2 * Real.exp (-a * u) ≤ ((3 / a) * Real.exp ((a / 3) * u)) ^ 2 * Real.exp (-a * u) :=
      mul_le_mul_of_nonneg_right hsq (Real.exp_nonneg _)
    _ = (3 / a) ^ 2 * ((Real.exp ((a / 3) * u)) ^ 2 * Real.exp (-a * u)) := by ring
    _ = (3 / a) ^ 2 * Real.exp (-(a / 3) * u) := by rw [hexp]

private lemma integral_mul_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    ∫ u in Ioi (0 : ℝ), u * Real.exp (-a * u) = (a ^ 2)⁻¹ := by
  let F : ℝ → ℝ := fun u ↦ -(u / a + 1 / a ^ 2) * Real.exp (-a * u)
  have hderiv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt F (u * Real.exp (-a * u)) u := by
    intro u _
    have h1 : HasDerivAt (fun t : ℝ ↦ -(t / a + 1 / a ^ 2)) (-(1 / a)) u := by
      have h0 : HasDerivAt (-fun t : ℝ ↦ t / a + 1 / a ^ 2) (-(1 / a)) u :=
        (((hasDerivAt_id' u).div_const a).add_const (1 / a ^ 2)).neg
      exact h0.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-a * t)) (Real.exp (-a * u) * (-a)) u := by
      simpa using ((hasDerivAt_id u).const_mul (-a)).exp
    convert h1.mul h2 using 1
    field_simp [ha.ne']
    ring
  have htend : Tendsto F atTop (𝓝 0) := by
    have hA : Tendsto (fun u : ℝ ↦ -(1 / a) * (u * Real.exp (-a * u))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_mul_exp_neg_mul_atTop ha).const_mul (-(1 / a))
    have hB : Tendsto (fun u : ℝ ↦ -(1 / a ^ 2) * Real.exp (-a * u)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_exp_neg_mul_atTop ha).const_mul (-(1 / a ^ 2))
    have hsum := hA.add hB
    rw [add_zero] at hsum
    refine hsum.congr fun u ↦ ?_
    dsimp only [F]
    ring
  have hres := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_mul_exp_neg_mul_Ioi ha) htend
  rw [hres]
  simp [F]

private lemma integral_sq_mul_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    ∫ u in Ioi (0 : ℝ), u ^ 2 * Real.exp (-a * u) = 2 / a ^ 3 := by
  let F : ℝ → ℝ := fun u ↦ -(u ^ 2 / a + 2 * u / a ^ 2 + 2 / a ^ 3) * Real.exp (-a * u)
  have hderiv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt F (u ^ 2 * Real.exp (-a * u)) u := by
    intro u _
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 / a) (2 * u / a) u := by
      simpa [mul_comm, mul_div_assoc] using ((hasDerivAt_pow 2 u).div_const a)
    have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t / a ^ 2) (2 / a ^ 2) u := by
      simpa using (((hasDerivAt_id u).const_mul 2).div_const (a ^ 2))
    have h1 : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 / a + 2 * t / a ^ 2 + 2 / a ^ 3))
        (-(2 * u / a + 2 / a ^ 2)) u := by
      have h0 := ((hsq.add hlin).add_const (2 / a ^ 3)).neg
      convert h0 using 1
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-a * t)) (Real.exp (-a * u) * (-a)) u := by
      simpa using ((hasDerivAt_id u).const_mul (-a)).exp
    convert h1.mul h2 using 1
    field_simp [ha.ne']
    ring
  have htend : Tendsto F atTop (𝓝 0) := by
    have hA : Tendsto (fun u : ℝ ↦ -(1 / a) * (u ^ 2 * Real.exp (-a * u))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_sq_mul_exp_neg_mul_atTop ha).const_mul (-(1 / a))
    have hB : Tendsto (fun u : ℝ ↦ -(2 / a ^ 2) * (u * Real.exp (-a * u))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_mul_exp_neg_mul_atTop ha).const_mul (-(2 / a ^ 2))
    have hC : Tendsto (fun u : ℝ ↦ -(2 / a ^ 3) * Real.exp (-a * u)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_exp_neg_mul_atTop ha).const_mul (-(2 / a ^ 3))
    have hsum := (hA.add hB).add hC
    rw [add_zero, add_zero] at hsum
    refine hsum.congr fun u ↦ ?_
    dsimp only [F]
    ring
  have hres := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_sq_mul_exp_neg_mul_Ioi ha) htend
  rw [hres]
  simp [F]

private lemma integral_mul_cexp_neg_mul_Ioi {c : ℂ} (hc : 0 < c.re) :
    ∫ u in Ioi (0 : ℝ), (u : ℂ) * Complex.exp (-c * (u : ℂ)) = (c ^ 2)⁻¹ := by
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hc
    exact lt_irrefl 0 hc
  let F : ℝ → ℂ := fun u ↦ -((u : ℂ) / c + 1 / c ^ 2) * Complex.exp (-c * (u : ℂ))
  have hderiv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt F ((u : ℂ) * Complex.exp (-c * (u : ℂ))) u := by
    intro u _
    have h1 : HasDerivAt (fun t : ℝ ↦ -((t : ℂ) / c + 1 / c ^ 2)) (-(1 / c)) u := by
      have h0 : HasDerivAt (-fun t : ℝ ↦ (t : ℂ) / c + 1 / c ^ 2) (-((1 : ℂ) / c)) u :=
        ((((hasDerivAt_id' u).ofReal_comp).div_const c).add_const (1 / c ^ 2)).neg
      exact h0.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have h2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (-c * (t : ℂ)))
        (Complex.exp (-c * (u : ℂ)) * (-c)) u := by
      have hlin : HasDerivAt (fun t : ℝ ↦ -c * (t : ℂ)) (-c) u := by
        simpa using ((hasDerivAt_id u).ofReal_comp).const_mul (-c)
      exact hlin.cexp
    convert h1.mul h2 using 1
    field_simp [hc0]
    ring
  have hint : IntegrableOn (fun u : ℝ ↦ (u : ℂ) * Complex.exp (-c * (u : ℂ))) (Ioi 0) volume := by
    refine (integrableOn_mul_exp_neg_mul_Ioi hc).mono' (by fun_prop) ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun u hu ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_of_lt hu),
      Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re]
  have htend : Tendsto F atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hdom : Tendsto (fun u : ℝ ↦
        ‖c⁻¹‖ * (u * Real.exp (-c.re * u)) + ‖(c ^ 2)⁻¹‖ * Real.exp (-c.re * u)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ ↦ ‖c⁻¹‖ * (u * Real.exp (-c.re * u))) atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_mul_exp_neg_mul_atTop hc).const_mul ‖c⁻¹‖
      have h2 : Tendsto (fun u : ℝ ↦ ‖(c ^ 2)⁻¹‖ * Real.exp (-c.re * u)) atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_exp_neg_mul_atTop hc).const_mul ‖(c ^ 2)⁻¹‖
      simpa only [add_zero] using h1.add h2
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdom
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with u hu
    have hu0 : 0 ≤ u := le_of_lt hu
    have hexp_norm : ‖Complex.exp (-c * (u : ℂ))‖ = Real.exp (-c.re * u) := by
      rw [Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re]
    dsimp only [F]
    rw [norm_mul, norm_neg, hexp_norm]
    have htri : ‖(u : ℂ) / c + 1 / c ^ 2‖ ≤ ‖c⁻¹‖ * u + ‖(c ^ 2)⁻¹‖ := by
      calc
        ‖(u : ℂ) / c + 1 / c ^ 2‖ ≤ ‖(u : ℂ) / c‖ + ‖1 / c ^ 2‖ := norm_add_le _ _
        _ = ‖c⁻¹‖ * u + ‖(c ^ 2)⁻¹‖ := by
          rw [div_eq_mul_inv, one_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg hu0, mul_comm]
    calc
      ‖(u : ℂ) / c + 1 / c ^ 2‖ * Real.exp (-c.re * u) ≤
          (‖c⁻¹‖ * u + ‖(c ^ 2)⁻¹‖) * Real.exp (-c.re * u) :=
        mul_le_mul_of_nonneg_right htri (Real.exp_nonneg _)
      _ = ‖c⁻¹‖ * (u * Real.exp (-c.re * u)) + ‖(c ^ 2)⁻¹‖ * Real.exp (-c.re * u) := by ring
  have hres := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  rw [hres]
  simp [F]

/-! ### Dirac (discrete) delay kernel -/

/-- Reference Borel probability measure `μ = δ₁` generating the discrete Dirac delay kernel. -/
noncomputable def diracRefMeasure : Measure ℝ :=
  Measure.dirac 1

lemma diracRefMeasure_def : diracRefMeasure = Measure.dirac 1 := by
  rfl

/-- Discrete Dirac delay kernel family `l_τ = δ_{max 0 τ}` (`l_τ = δ_τ` for all `τ ≥ 0`). -/
noncomputable def diracDelayFamily (τ : ℝ) : Measure ℝ :=
  Measure.dirac (max 0 τ)

lemma diracDelayFamily_def :
    diracDelayFamily = fun τ : ℝ ↦ Measure.dirac (max 0 τ) := by
  rfl

@[simp]
lemma diracDelayFamily_apply (τ : ℝ) :
    diracDelayFamily τ = Measure.dirac (max 0 τ) := by
  rfl

/-- At `τ = 0`, the Dirac delay kernel equals `δ₀`. -/
lemma diracDelayFamily_zero : diracDelayFamily 0 = Measure.dirac 0 := by
  simp [diracDelayFamily_apply]

/-- For every `τ ≥ 0`, the Dirac delay kernel equals `δ_τ`. -/
lemma diracDelayFamily_of_nonneg {τ : ℝ} (hτ : 0 ≤ τ) :
    diracDelayFamily τ = Measure.dirac τ := by
  rw [diracDelayFamily_apply, max_eq_right hτ]

/-- Convolution with the Dirac delay family evaluates the signal at `t - τ` for `τ ≥ 0`. -/
theorem delayConvolution_diracDelayFamily {τ : ℝ} (hτ : 0 ≤ τ) (f : ℝ → ℝ) (t : ℝ) :
    delayConvolution (diracDelayFamily τ) f t = f (t - τ) := by
  rw [diracDelayFamily_of_nonneg hτ, delayConvolution_dirac]

/-- The Dirac delay kernel family is admissible for every exponential moment rate `σ > 0`. -/
theorem isAdmissibleDelayKernel_dirac {σ : ℝ} (hσ : 0 < σ) :
    IsAdmissibleDelayKernel diracDelayFamily diracRefMeasure σ := by
  rw [isAdmissibleDelayKernel_iff]
  refine ⟨?_, ?_, hσ, ?_, ?_, ?_, diracDelayFamily_zero, ?_⟩
  · rw [diracRefMeasure_def]
    infer_instance
  · rw [diracRefMeasure_def, Measure.dirac_apply' _ measurableSet_Iio]
    simp
  · rw [diracRefMeasure_def]
    exact integrable_dirac (by simp)
  · rw [diracRefMeasure_def]
    simp
  · rw [diracRefMeasure_def]
    exact integrable_dirac (by simp)
  · intro τ hτ
    rw [diracDelayFamily_of_nonneg hτ.le, diracRefMeasure_def]
    ext s hs
    rw [Measure.map_apply (by fun_prop) hs, Measure.dirac_apply' _ hs,
      Measure.dirac_apply' _ ((measurable_const_mul τ) hs)]
    by_cases hτs : τ ∈ s <;> simp [Set.indicator, Set.mem_preimage, hτs]

/-- The Laplace–Stieltjes transform of the Dirac reference measure is `L(ξ) = exp (-ξ)`. -/
theorem laplaceStieltjes_diracRef (ξ : ℂ) :
    laplaceStieltjes diracRefMeasure ξ = Complex.exp (-ξ) := by
  rw [diracRefMeasure_def, laplaceStieltjes_dirac]
  simp

/-- The Dirac delay kernel is phase-regular with `r(ν) = 1` and `a(ν) = ν`. -/
theorem isPhaseRegularKernel_dirac :
    IsPhaseRegularKernel diracDelayFamily diracRefMeasure 1 (fun _ ↦ 1) id := by
  rw [isPhaseRegularKernel_iff]
  refine ⟨isAdmissibleDelayKernel_dirac zero_lt_one, ?_, continuousOn_const,
    fun _ _ ↦ zero_lt_one, rfl, continuousOn_id, fun _ hν ↦ hν, rfl, strictMonoOn_id, ?_⟩
  · intro ν _
    rw [laplaceStieltjes_diracRef]
    exact Complex.exp_ne_zero _
  · intro ν _
    rw [laplaceStieltjes_diracRef]
    simp [neg_mul]

/-! ### Weak Gamma (exponential) delay kernel -/

/-- Reference density `h(u) = exp (-u)` on `(0, ∞)` for the weak Gamma delay kernel. -/
noncomputable def weakGammaDensity (u : ℝ) : ℝ :=
  Real.exp (-u)

lemma weakGammaDensity_def :
    weakGammaDensity = fun u : ℝ ↦ Real.exp (-u) := by
  rfl

@[simp]
lemma weakGammaDensity_apply (u : ℝ) :
    weakGammaDensity u = Real.exp (-u) := by
  rfl

/-- Reference Borel probability measure `dμ(u) = exp (-u) du` on `(0, ∞)` for the weak Gamma
kernel. -/
noncomputable def weakGammaRefMeasure : Measure ℝ :=
  densityRefMeasure weakGammaDensity

lemma weakGammaRefMeasure_def :
    weakGammaRefMeasure = densityRefMeasure weakGammaDensity := by
  rfl

/-- Rescaled weak Gamma delay kernel family `l_τ(s) = τ⁻¹ exp (-s / τ)` for `τ > 0` and
`l_0 = δ₀`. -/
noncomputable def weakGammaDelayFamily : ℝ → Measure ℝ :=
  densityDelayFamily weakGammaDensity

lemma weakGammaDelayFamily_def :
    weakGammaDelayFamily = densityDelayFamily weakGammaDensity := by
  rfl

@[simp]
lemma weakGammaDelayFamily_apply (τ : ℝ) :
    weakGammaDelayFamily τ = densityDelayFamily weakGammaDensity τ := by
  rfl

/-- The weak Gamma delay kernel family is admissible for every `σ ∈ (0, 1)`. -/
theorem isAdmissibleDelayKernel_weakGamma {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    IsAdmissibleDelayKernel weakGammaDelayFamily weakGammaRefMeasure σ := by
  rw [weakGammaDelayFamily_def, weakGammaRefMeasure_def]
  refine isAdmissibleDelayKernel_of_density hσ0 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [weakGammaDensity_def]
    fun_prop
  · intro u _
    exact (Real.exp_pos (-u)).le
  · have h : (fun u : ℝ ↦ Real.exp ((-1 : ℝ) * u)) = weakGammaDensity := by
      ext u
      simp [weakGammaDensity_apply]
    rw [← h]
    exact integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0
  · have h : (fun u : ℝ ↦ Real.exp ((-1 : ℝ) * u)) = weakGammaDensity := by
      ext u
      simp [weakGammaDensity_apply]
    rw [← h, integral_exp_mul_Ioi (a := -1) (by norm_num) 0]
    norm_num
  · have h : (fun u : ℝ ↦ u * Real.exp (-(1 : ℝ) * u)) = fun u ↦ u * weakGammaDensity u := by
      ext u
      simp [weakGammaDensity_apply]
    rw [← h]
    exact integrableOn_mul_exp_neg_mul_Ioi zero_lt_one
  · have h : (fun u : ℝ ↦ u * Real.exp (-(1 : ℝ) * u)) = fun u ↦ u * weakGammaDensity u := by
      ext u
      simp [weakGammaDensity_apply]
    rw [← h, integral_mul_exp_neg_mul_Ioi zero_lt_one]
    norm_num
  · have h : (fun u : ℝ ↦ Real.exp ((σ - 1) * u)) =
        fun u ↦ Real.exp (σ * u) * weakGammaDensity u := by
      ext u
      rw [weakGammaDensity_apply, ← Real.exp_add]
      congr 1
      ring
    rw [← h]
    exact integrableOn_exp_mul_Ioi (a := σ - 1) (by linarith) 0

/-- The Laplace–Stieltjes transform of the weak Gamma kernel is `L(ξ) = (1 + ξ)⁻¹` for
`Re ξ > -1`. -/
theorem laplaceStieltjes_weakGamma {ξ : ℂ} (hξ : -1 < ξ.re) :
    laplaceStieltjes weakGammaRefMeasure ξ = (1 + ξ)⁻¹ := by
  rw [weakGammaRefMeasure_def, laplaceStieltjes_densityRefMeasure]
  · have hfun : (fun u : ℝ ↦ (weakGammaDensity u : ℂ) * Complex.exp (-ξ * (u : ℂ))) =
        fun u : ℝ ↦ Complex.exp (-(1 + ξ) * (u : ℂ)) := by
      ext u
      rw [weakGammaDensity_apply, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hfun, integral_exp_mul_complex_Ioi (a := -(1 + ξ)) (by simp; linarith) 0]
    have h1ξ : 1 + ξ ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
      linarith
    have hneg : -(1 + ξ) ≠ 0 := neg_ne_zero.mpr h1ξ
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    field_simp [h1ξ, hneg]
  · rw [weakGammaDensity_def]
    fun_prop
  · intro u _
    exact (Real.exp_pos (-u)).le

/-- Modulus function `r(ν) = (√(1 + ν²))⁻¹` of the weak Gamma kernel along the imaginary axis. -/
noncomputable def weakGammaRadius (ν : ℝ) : ℝ :=
  (Real.sqrt (1 + ν ^ 2))⁻¹

lemma weakGammaRadius_def :
    weakGammaRadius = fun ν : ℝ ↦ (Real.sqrt (1 + ν ^ 2))⁻¹ := by
  rfl

@[simp]
lemma weakGammaRadius_apply (ν : ℝ) :
    weakGammaRadius ν = (Real.sqrt (1 + ν ^ 2))⁻¹ := by
  rfl

/-- Phase function `a(ν) = arctan ν` of the weak Gamma kernel along the imaginary axis. -/
noncomputable def weakGammaPhase (ν : ℝ) : ℝ :=
  Real.arctan ν

lemma weakGammaPhase_def :
    weakGammaPhase = Real.arctan := by
  rfl

@[simp]
lemma weakGammaPhase_apply (ν : ℝ) :
    weakGammaPhase ν = Real.arctan ν := by
  rfl

/-- For every `ν > 0`, the weak Gamma phase satisfies `0 < a(ν) < π / 2`. -/
theorem weakGammaPhase_mem_Ioo {ν : ℝ} (hν : 0 < ν) :
    weakGammaPhase ν ∈ Ioo 0 (Real.pi / 2) := by
  rw [weakGammaPhase_apply]
  exact ⟨Real.arctan_pos.mpr hν, Real.arctan_lt_pi_div_two ν⟩

private lemma weakGamma_polar_identity (ν : ℝ) :
    (1 + Complex.I * (ν : ℂ))⁻¹ =
      (weakGammaRadius ν : ℂ) * Complex.exp (-Complex.I * (weakGammaPhase ν : ℂ)) := by
  have h1ν : 1 + Complex.I * (ν : ℂ) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
  have hpos : 0 < 1 + ν ^ 2 := by positivity
  have hsq : Real.sqrt (1 + ν ^ 2) * Real.sqrt (1 + ν ^ 2) = 1 + ν ^ 2 :=
    Real.mul_self_sqrt hpos.le
  have hsqrt_ne : (Real.sqrt (1 + ν ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
  have h1ν2_ne : ((1 + ν ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  refine (eq_inv_of_mul_eq_one_right ?_).symm
  have he : -Complex.I * (Real.arctan ν : ℂ) = ((-(Real.arctan ν) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [weakGammaRadius_apply, weakGammaPhase_apply, he, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
    Real.cos_arctan, Real.sin_arctan]
  push_cast
  have hcsq : (Real.sqrt (1 + ν ^ 2) : ℂ) * (Real.sqrt (1 + ν ^ 2) : ℂ) =
      (1 : ℂ) + (ν : ℂ) ^ 2 := by
    exact_mod_cast hsq
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hdenom : (1 : ℂ) + (ν : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hpos.ne'
  calc
    (1 + Complex.I * (ν : ℂ)) *
        ((Real.sqrt (1 + ν ^ 2) : ℂ)⁻¹ *
          (1 / (Real.sqrt (1 + ν ^ 2) : ℂ) + -((ν : ℂ) / (Real.sqrt (1 + ν ^ 2) : ℂ)) *
            Complex.I))
      = (1 + Complex.I * (ν : ℂ)) * (1 - Complex.I * (ν : ℂ)) /
          ((Real.sqrt (1 + ν ^ 2) : ℂ) * (Real.sqrt (1 + ν ^ 2) : ℂ)) := by
        field_simp [hsqrt_ne]
        ring
    _ = (1 - Complex.I ^ 2 * (ν : ℂ) ^ 2) / ((1 : ℂ) + (ν : ℂ) ^ 2) := by
        rw [hcsq]
        ring
    _ = ((1 : ℂ) + (ν : ℂ) ^ 2) / ((1 : ℂ) + (ν : ℂ) ^ 2) := by
        rw [hI2]
        ring
    _ = 1 := div_self hdenom

/-- The weak Gamma delay kernel is phase-regular with `σ = 1 / 2`,
`r(ν) = (√(1 + ν²))⁻¹`, and `a(ν) = arctan ν`. -/
theorem isPhaseRegularKernel_weakGamma :
    IsPhaseRegularKernel weakGammaDelayFamily weakGammaRefMeasure (1 / 2)
      weakGammaRadius weakGammaPhase := by
  rw [isPhaseRegularKernel_iff]
  refine ⟨isAdmissibleDelayKernel_weakGamma (by norm_num) (by norm_num), ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro ν _
    rw [laplaceStieltjes_weakGamma (by simp)]
    refine inv_ne_zero fun h0 ↦ ?_
    have hre := congrArg Complex.re h0
    simp at hre
  · rw [weakGammaRadius_def]
    refine Continuous.continuousOn ?_
    refine Continuous.inv₀ (by fun_prop) fun x ↦ ?_
    exact (Real.sqrt_pos.mpr (by positivity)).ne'
  · intro ν _
    rw [weakGammaRadius_apply]
    exact inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  · simp [weakGammaRadius_apply]
  · rw [weakGammaPhase_def]
    exact Real.continuous_arctan.continuousOn
  · intro ν hν
    rw [weakGammaPhase_apply]
    exact Real.arctan_nonneg.mpr hν
  · simp [weakGammaPhase_apply]
  · rw [weakGammaPhase_def]
    exact Real.arctan_strictMono.strictMonoOn _
  · intro ν _
    rw [laplaceStieltjes_weakGamma (by simp)]
    exact weakGamma_polar_identity ν

/-! ### Strong Gamma (Erlang-2) delay kernel -/

/-- Reference density `h(u) = 4 u exp (-2 u)` on `(0, ∞)` for the strong Gamma delay kernel. -/
noncomputable def strongGammaDensity (u : ℝ) : ℝ :=
  4 * u * Real.exp (-2 * u)

lemma strongGammaDensity_def :
    strongGammaDensity = fun u : ℝ ↦ 4 * u * Real.exp (-2 * u) := by
  rfl

@[simp]
lemma strongGammaDensity_apply (u : ℝ) :
    strongGammaDensity u = 4 * u * Real.exp (-2 * u) := by
  rfl

/-- Reference Borel probability measure `dμ(u) = 4 u exp (-2 u) du` on `(0, ∞)` for the strong
Gamma kernel. -/
noncomputable def strongGammaRefMeasure : Measure ℝ :=
  densityRefMeasure strongGammaDensity

lemma strongGammaRefMeasure_def :
    strongGammaRefMeasure = densityRefMeasure strongGammaDensity := by
  rfl

/-- Rescaled strong Gamma delay kernel family `l_τ(s) = 4 τ⁻² s exp (-2 s / τ)` for `τ > 0` and
`l_0 = δ₀`. -/
noncomputable def strongGammaDelayFamily : ℝ → Measure ℝ :=
  densityDelayFamily strongGammaDensity

lemma strongGammaDelayFamily_def :
    strongGammaDelayFamily = densityDelayFamily strongGammaDensity := by
  rfl

@[simp]
lemma strongGammaDelayFamily_apply (τ : ℝ) :
    strongGammaDelayFamily τ = densityDelayFamily strongGammaDensity τ := by
  rfl

/-- The strong Gamma delay kernel family is admissible for every `σ ∈ (0, 2)`. -/
theorem isAdmissibleDelayKernel_strongGamma {σ : ℝ} (hσ0 : 0 < σ) (hσ2 : σ < 2) :
    IsAdmissibleDelayKernel strongGammaDelayFamily strongGammaRefMeasure σ := by
  rw [strongGammaDelayFamily_def, strongGammaRefMeasure_def]
  refine isAdmissibleDelayKernel_of_density hσ0 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [strongGammaDensity_def]
    fun_prop
  · intro u hu
    rw [strongGammaDensity_apply]
    positivity
  · have h : (fun u : ℝ ↦ 4 * (u * Real.exp (-(2 : ℝ) * u))) = strongGammaDensity := by
      ext u
      rw [strongGammaDensity_apply]
      ring
    rw [← h]
    exact (integrableOn_mul_exp_neg_mul_Ioi (a := 2) (by norm_num)).const_mul 4
  · have h : (fun u : ℝ ↦ 4 * (u * Real.exp (-(2 : ℝ) * u))) = strongGammaDensity := by
      ext u
      rw [strongGammaDensity_apply]
      ring
    rw [← h, integral_const_mul, integral_mul_exp_neg_mul_Ioi (a := 2) (by norm_num)]
    norm_num
  · have h : (fun u : ℝ ↦ 4 * (u ^ 2 * Real.exp (-(2 : ℝ) * u))) =
        fun u ↦ u * strongGammaDensity u := by
      ext u
      rw [strongGammaDensity_apply]
      ring
    rw [← h]
    exact (integrableOn_sq_mul_exp_neg_mul_Ioi (a := 2) (by norm_num)).const_mul 4
  · have h : (fun u : ℝ ↦ 4 * (u ^ 2 * Real.exp (-(2 : ℝ) * u))) =
        fun u ↦ u * strongGammaDensity u := by
      ext u
      rw [strongGammaDensity_apply]
      ring
    rw [← h, integral_const_mul, integral_sq_mul_exp_neg_mul_Ioi (a := 2) (by norm_num)]
    norm_num
  · have h : (fun u : ℝ ↦ 4 * (u * Real.exp (-(2 - σ) * u))) =
        fun u ↦ Real.exp (σ * u) * strongGammaDensity u := by
      ext u
      rw [strongGammaDensity_apply]
      have hexp : Real.exp (σ * u) * Real.exp (-2 * u) = Real.exp (-(2 - σ) * u) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc
        4 * (u * Real.exp (-(2 - σ) * u)) = 4 * (u * (Real.exp (σ * u) * Real.exp (-2 * u))) := by
          rw [hexp]
        _ = Real.exp (σ * u) * (4 * u * Real.exp (-2 * u)) := by ring
    rw [← h]
    exact (integrableOn_mul_exp_neg_mul_Ioi (a := 2 - σ) (by linarith)).const_mul 4

/-- The Laplace–Stieltjes transform of the strong Gamma kernel is `L(ξ) = 4 / (2 + ξ)²` for
`Re ξ > -2`. -/
theorem laplaceStieltjes_strongGamma {ξ : ℂ} (hξ : -2 < ξ.re) :
    laplaceStieltjes strongGammaRefMeasure ξ = 4 / (2 + ξ) ^ 2 := by
  rw [strongGammaRefMeasure_def, laplaceStieltjes_densityRefMeasure]
  · have hfun : (fun u : ℝ ↦ (strongGammaDensity u : ℂ) * Complex.exp (-ξ * (u : ℂ))) =
        fun u : ℝ ↦ (4 : ℂ) * ((u : ℂ) * Complex.exp (-(2 + ξ) * (u : ℂ))) := by
      ext u
      rw [strongGammaDensity_apply, Complex.ofReal_mul, Complex.ofReal_exp]
      push_cast
      have hexp : Complex.exp (-(2 : ℂ) * (u : ℂ)) * Complex.exp (-ξ * (u : ℂ)) =
          Complex.exp (-(2 + ξ) * (u : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        ring
      calc
        4 * (u : ℂ) * Complex.exp (-(2 : ℂ) * (u : ℂ)) * Complex.exp (-ξ * (u : ℂ)) =
            4 * ((u : ℂ) * (Complex.exp (-(2 : ℂ) * (u : ℂ)) * Complex.exp (-ξ * (u : ℂ)))) := by
          ring
        _ = 4 * ((u : ℂ) * Complex.exp (-(2 + ξ) * (u : ℂ))) := by rw [hexp]
    rw [hfun, integral_const_mul,
      integral_mul_cexp_neg_mul_Ioi (c := 2 + ξ) (by simp; linarith), div_eq_mul_inv]
  · rw [strongGammaDensity_def]
    fun_prop
  · intro u hu
    rw [strongGammaDensity_apply]
    positivity

/-- Modulus function `r(ν) = 4 / (4 + ν²)` of the strong Gamma kernel along the imaginary axis. -/
noncomputable def strongGammaRadius (ν : ℝ) : ℝ :=
  4 / (4 + ν ^ 2)

lemma strongGammaRadius_def :
    strongGammaRadius = fun ν : ℝ ↦ 4 / (4 + ν ^ 2) := by
  rfl

@[simp]
lemma strongGammaRadius_apply (ν : ℝ) :
    strongGammaRadius ν = 4 / (4 + ν ^ 2) := by
  rfl

/-- Phase function `a(ν) = 2 arctan (ν / 2)` of the strong Gamma kernel along the imaginary
axis. -/
noncomputable def strongGammaPhase (ν : ℝ) : ℝ :=
  2 * Real.arctan (ν / 2)

lemma strongGammaPhase_def :
    strongGammaPhase = fun ν : ℝ ↦ 2 * Real.arctan (ν / 2) := by
  rfl

@[simp]
lemma strongGammaPhase_apply (ν : ℝ) :
    strongGammaPhase ν = 2 * Real.arctan (ν / 2) := by
  rfl

/-- At `ν = 2`, the strong Gamma phase equals `π / 2`. -/
theorem strongGammaPhase_two : strongGammaPhase 2 = Real.pi / 2 := by
  rw [strongGammaPhase_apply, div_self (by norm_num : (2 : ℝ) ≠ 0), Real.arctan_one]
  ring

/-- The strong Gamma phase is strictly bounded above by `π`. -/
theorem strongGammaPhase_lt_pi (ν : ℝ) : strongGammaPhase ν < Real.pi := by
  rw [strongGammaPhase_apply]
  linarith [Real.arctan_lt_pi_div_two (ν / 2)]

/-- For every `ν > 2`, the strong Gamma phase lies in `(π / 2, π)`. -/
theorem strongGammaPhase_mem_Ioo {ν : ℝ} (hν : 2 < ν) :
    strongGammaPhase ν ∈ Ioo (Real.pi / 2) Real.pi := by
  refine ⟨?_, strongGammaPhase_lt_pi ν⟩
  rw [← strongGammaPhase_two, strongGammaPhase_apply, strongGammaPhase_apply]
  have hmono : Real.arctan (2 / 2) < Real.arctan (ν / 2) :=
    Real.arctan_strictMono (by linarith)
  linarith

/-- The strong Gamma delay kernel is phase-regular with `σ = 1`, `r(ν) = 4 / (4 + ν²)`, and
`a(ν) = 2 arctan (ν / 2)`. -/
theorem isPhaseRegularKernel_strongGamma :
    IsPhaseRegularKernel strongGammaDelayFamily strongGammaRefMeasure 1
      strongGammaRadius strongGammaPhase := by
  rw [isPhaseRegularKernel_iff]
  refine ⟨isAdmissibleDelayKernel_strongGamma zero_lt_one one_lt_two, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro ν _
    rw [laplaceStieltjes_strongGamma (by simp)]
    refine div_ne_zero (by norm_num) (pow_ne_zero 2 fun h0 ↦ ?_)
    have hre := congrArg Complex.re h0
    simp at hre
  · rw [strongGammaRadius_def]
    refine Continuous.continuousOn ?_
    refine continuous_const.div (by fun_prop) fun x ↦ ?_
    positivity
  · intro ν _
    rw [strongGammaRadius_apply]
    positivity
  · norm_num [strongGammaRadius_apply]
  · rw [strongGammaPhase_def]
    exact (Real.continuous_arctan.comp (continuous_id.div_const 2)).const_mul 2 |>.continuousOn
  · intro ν hν
    rw [strongGammaPhase_apply]
    exact mul_nonneg (by norm_num) (Real.arctan_nonneg.mpr (by positivity))
  · simp [strongGammaPhase_apply]
  · intro x _ y _ hxy
    rw [strongGammaPhase_apply, strongGammaPhase_apply]
    have hmono : Real.arctan (x / 2) < Real.arctan (y / 2) :=
      Real.arctan_strictMono (by linarith)
    linarith
  · intro ν _
    rw [laplaceStieltjes_strongGamma (by simp)]
    have hw := weakGamma_polar_identity (ν / 2)
    have hsq_lhs :
        4 / (2 + Complex.I * (ν : ℂ)) ^ 2 =
          ((1 + Complex.I * ((ν / 2 : ℝ) : ℂ))⁻¹) ^ 2 := by
      have h2ne : (2 : ℂ) ≠ 0 := by norm_num
      have h2ν : 2 + Complex.I * (ν : ℂ) ≠ 0 := by
        intro h0
        have hre := congrArg Complex.re h0
        simp at hre
      have h1ν : 1 + Complex.I * ((ν / 2 : ℝ) : ℂ) ≠ 0 := by
        intro h0
        have hre := congrArg Complex.re h0
        simp at hre
      push_cast
      field_simp [h2ν, h1ν]
      ring
    have hrad : (strongGammaRadius ν : ℂ) = (weakGammaRadius (ν / 2) : ℂ) ^ 2 := by
      rw [strongGammaRadius_apply, weakGammaRadius_apply]
      have hpos : 0 ≤ 1 + (ν / 2) ^ 2 := by positivity
      have hreal : 4 / (4 + ν ^ 2) = ((Real.sqrt (1 + (ν / 2) ^ 2))⁻¹) ^ 2 := by
        rw [inv_pow, Real.sq_sqrt hpos]
        have hden1 : 4 + ν ^ 2 ≠ 0 := by positivity
        have hden2 : 1 + (ν / 2) ^ 2 ≠ 0 := by positivity
        field_simp [hden1, hden2]
        ring
      exact_mod_cast hreal
    have hexp : Complex.exp (-Complex.I * (strongGammaPhase ν : ℂ)) =
        (Complex.exp (-Complex.I * (weakGammaPhase (ν / 2) : ℂ))) ^ 2 := by
      rw [sq, ← Complex.exp_add, strongGammaPhase_apply, weakGammaPhase_apply]
      congr 1
      push_cast
      ring
    rw [hsq_lhs, hw, mul_pow, ← hrad, ← hexp]

end Papers.arxiv_2607_17645
