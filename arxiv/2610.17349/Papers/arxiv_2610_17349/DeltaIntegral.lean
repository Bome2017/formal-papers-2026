module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Dundulis, Ramūnas Garunkštis,
   Antanas Laurinčikas, Raivydas Šimėnas, "Higher derivatives of the Gram function",
   arXiv:2610.17349, https://arxiv.org/abs/2610.17349. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LFunctions.RiemannSiegel

import PaperLib.Analysis.SpecialFunctions.GammaBinet
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Remainder Function $\delta(t)$ and Binet-Formula Identity

This module defines the periodic sawtooth function $\rho(u) = 1/2 - \{u\}$, its periodic
antiderivative $\sigma(u) = \int_0^u \rho(z)\,dz$, the improper integral $j(t)$ and remainder
$\delta(t)$ (`eq:deltadefinition`), and the logarithmic main term $\varphi(t)$ (`eq:Sfull`).
It proves:

1. Uniform bounds $0 \le \sigma(u) \le 1/8$ (`sigma_bounds`).
2. The exact Binet identity `riemannSiegelTheta_eq_delta_sub` relating `RiemannSiegel.theta t`,
   $\delta(t)$, and $\varphi(t)$ for $t > 0$ via `Complex.stirlingRemainder₂`.

## Main declarations

- `Papers.arxiv_2610_17349.rho`, `Papers.arxiv_2610_17349.sigma`,
  `Papers.arxiv_2610_17349.sigma_bounds`.
- `Papers.arxiv_2610_17349.deltaIntegral`, `Papers.arxiv_2610_17349.delta`,
  `Papers.arxiv_2610_17349.phi`.
- `Papers.arxiv_2610_17349.riemannSiegelTheta_eq_delta_sub`.

## Source correspondence

Compiled source `gramderivatives.tex` (`arXiv:2610.17349`):
- `eq:thetasrelation` (line 130) & `eq:Sfull` (line 144): `phi`, `riemannSiegelTheta_eq_delta_sub`.
- `eq:deltadefinition` (line 148): `rho`, `deltaIntegral`, `delta`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_17349

open Complex Filter MeasureTheory Real Set Topology

/-! ### Periodic sawtooth function $\rho(u) = 1/2 - \{u\}$ and its antiderivative $\sigma(u)$ -/

/-- The periodic sawtooth function $\rho(u) = 1/2 - \{u\}$. -/
noncomputable def rho (u : ℝ) : ℝ := 1 / 2 - Int.fract u

/-- Definitional formula for `rho`. -/
theorem rho_def (u : ℝ) : rho u = 1 / 2 - Int.fract u := rfl

/-- Uniform bound $|\rho(u)| \le 1/2$. -/
theorem abs_rho_le (u : ℝ) : |rho u| ≤ 1 / 2 := by
  rw [rho_def, abs_le]
  have h0 := Int.fract_nonneg u
  have h1 := Int.fract_lt_one u
  constructor <;> linarith

/-- Periodicity $\rho(u + 1) = \rho(u)$. -/
theorem rho_add_one (u : ℝ) : rho (u + 1) = rho u := by
  simp [rho_def, Int.fract_add_one]

/-- Measurability of `rho`. -/
theorem measurable_rho : Measurable rho :=
  measurable_const.sub measurable_fract

private lemma intervalIntegrable_rho (a b : ℝ) : IntervalIntegrable rho volume a b := by
  suffices h : ∀ x y : ℝ, x ≤ y → IntervalIntegrable rho volume x y by
    rcases le_total a b with hab | hba
    · exact h a b hab
    · exact (h b a hba).symm
  intro x y hxy
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxy]
  refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 / 2 : ℝ))).mono'
    measurable_rho.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with z _
  rw [Real.norm_eq_abs]; exact abs_rho_le z

/-- The periodic antiderivative $\sigma(u) = \int_0^u \rho(z)\,dz$. -/
noncomputable def sigma (u : ℝ) : ℝ := ∫ z in (0 : ℝ)..u, rho z

/-- Definitional formula for `sigma`. -/
theorem sigma_def (u : ℝ) : sigma u = ∫ z in (0 : ℝ)..u, rho z := rfl

private lemma sigma_eq_half_mul_fract (u : ℝ) :
    sigma u = Int.fract u * (1 - Int.fract u) / 2 := by
  have hint_unit (k : ℤ) : ∫ z in (k : ℝ)..((k : ℝ) + 1), rho z = 0 := by
    have hshift :=
      intervalIntegral.integral_comp_add_right (f := rho) (a := (0 : ℝ)) (b := 1) (k : ℝ)
    simp only [zero_add] at hshift
    rw [add_comm (k : ℝ) 1, ← hshift]
    have hcongr : ∫ x in (0 : ℝ)..1, rho (x + (k : ℝ)) = ∫ x in (0 : ℝ)..1, (1 / 2 - x) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne1 : ∀ᵐ z : ℝ ∂volume, z ≠ 1 := by rw [ae_iff]; simp
      filter_upwards [hne1] with z hz1 hmem
      rw [uIoc_of_le zero_le_one] at hmem
      rw [rho_def, Int.fract_add_intCast,
        Int.fract_eq_self.mpr ⟨hmem.1.le, lt_of_le_of_ne hmem.2 hz1⟩]
    rw [hcongr]
    have h1 : (∫ z in (0 : ℝ)..1, (1 / 2 - z)) =
        (∫ _ in (0 : ℝ)..1, (1 / 2 : ℝ)) - ∫ z in (0 : ℝ)..1, z :=
      intervalIntegral.integral_sub intervalIntegrable_const
        (continuous_id.intervalIntegrable 0 1)
    rw [h1, intervalIntegral.integral_const, integral_id]
    norm_num
  have hint_int (k : ℤ) : ∫ z in (0 : ℝ)..(k : ℝ), rho z = 0 := by
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_rho 0 (n : ℝ))
        (intervalIntegrable_rho (n : ℝ) ((n : ℝ) + 1))
      have hstep := hint_unit (n : ℤ)
      push_cast at h1 ih hstep ⊢
      linarith
    | pred n ih =>
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_rho 0 ((- (n : ℤ) - 1 : ℤ) : ℝ))
        (intervalIntegrable_rho ((- (n : ℤ) - 1 : ℤ) : ℝ) ((- (n : ℤ) : ℤ) : ℝ))
      have hstep := hint_unit (- (n : ℤ) - 1)
      push_cast at h1 ih hstep ⊢
      have hsum : - (n : ℝ) - 1 + 1 = - (n : ℝ) := by ring
      rw [hsum] at hstep
      linarith
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_rho 0 (⌊u⌋ : ℝ)) (intervalIntegrable_rho (⌊u⌋ : ℝ) u)
  rw [sigma_def, ← hsplit, hint_int, zero_add]
  have hshift := intervalIntegral.integral_comp_add_right (f := rho)
    (a := (0 : ℝ)) (b := Int.fract u) (⌊u⌋ : ℝ)
  simp only [zero_add, Int.fract_add_floor] at hshift
  rw [← hshift]
  have hf0 : 0 ≤ Int.fract u := Int.fract_nonneg u
  have hf1 : Int.fract u < 1 := Int.fract_lt_one u
  have hcongr2 : ∫ x in (0 : ℝ)..Int.fract u, rho (x + (⌊u⌋ : ℝ)) =
      ∫ x in (0 : ℝ)..Int.fract u, (1 / 2 - x) := by
    refine intervalIntegral.integral_congr fun z hmem ↦ ?_
    rw [uIcc_of_le hf0] at hmem
    rw [rho_def, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨hmem.1, hmem.2.trans_lt hf1⟩]
  rw [hcongr2]
  have hsub : (∫ z in (0 : ℝ)..Int.fract u, (1 / 2 - z)) =
      (∫ _ in (0 : ℝ)..Int.fract u, (1 / 2 : ℝ)) - ∫ z in (0 : ℝ)..Int.fract u, z :=
    intervalIntegral.integral_sub intervalIntegrable_const
      (continuous_id.intervalIntegrable 0 (Int.fract u))
  rw [hsub, intervalIntegral.integral_const, integral_id]
  simp only [sub_zero, smul_eq_mul]
  ring

/-- Uniform bounds $0 \le \sigma(u) \le 1/8$ for all $u \in \mathbb{R}$. -/
theorem sigma_bounds (u : ℝ) : 0 ≤ sigma u ∧ sigma u ≤ 1 / 8 := by
  rw [sigma_eq_half_mul_fract]
  have h0 : 0 ≤ Int.fract u := Int.fract_nonneg u
  have h1 : Int.fract u < 1 := Int.fract_lt_one u
  constructor
  · exact div_nonneg (mul_nonneg h0 (by linarith)) zero_le_two
  · nlinarith [sq_nonneg (Int.fract u - 1 / 2)]

/-- Vanishing of $\sigma$ at integer points. -/
theorem sigma_intCast (k : ℤ) : sigma k = 0 := by
  rw [sigma_eq_half_mul_fract, Int.fract_intCast]
  ring

/-- Continuity of $\sigma$ on $\mathbb{R}$. -/
theorem continuous_sigma : Continuous sigma :=
  intervalIntegral.continuous_primitive intervalIntegrable_rho 0

/-- Derivative of $\sigma$ at every non-integer point $u \notin \mathbb{Z}$. -/
theorem hasDerivAt_sigma_of_not_int {u : ℝ} (hu : ∀ k : ℤ, (k : ℝ) ≠ u) :
    HasDerivAt sigma (rho u) u := by
  set k : ℤ := ⌊u⌋
  have hlo : (k : ℝ) < u := lt_of_le_of_ne (Int.floor_le u) (hu k)
  have hhi : u < (k : ℝ) + 1 := Int.lt_floor_add_one u
  have hnhds : Ioo (k : ℝ) ((k : ℝ) + 1) ∈ 𝓝 u := Ioo_mem_nhds hlo hhi
  have heq : sigma =ᶠ[𝓝 u] fun x : ℝ ↦ (x - (k : ℝ)) * (1 - (x - (k : ℝ))) / 2 := by
    filter_upwards [hnhds] with x hx
    have hfl : ⌊x⌋ = k := Int.floor_eq_iff.mpr ⟨hx.1.le, hx.2⟩
    rw [sigma_eq_half_mul_fract, Int.fract, hfl]
  have hlin : HasDerivAt (fun x : ℝ ↦ x - (k : ℝ)) 1 u := (hasDerivAt_id u).sub_const (k : ℝ)
  have hquad : HasDerivAt (fun x : ℝ ↦ (x - (k : ℝ)) * (1 - (x - (k : ℝ))) / 2)
      (1 / 2 - (u - (k : ℝ))) u := by
    have h1 := hlin.fun_mul ((hasDerivAt_const u 1).fun_sub hlin)
    exact (h1.div_const 2).congr_deriv (by ring)
  have hrho_u : 1 / 2 - (u - (k : ℝ)) = rho u := by rw [rho_def, Int.fract]
  rw [hrho_u] at hquad
  exact hquad.congr_of_eventuallyEq heq

/-! ### Remainder function $\delta(t)$ and main term $\varphi(t)$ -/

/-- The improper integral $j(t) = \int_0^\infty \frac{\rho(u)}{(u + 1/4)^2 + (t/2)^2}\,du$. -/
noncomputable def deltaIntegral (t : ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), rho u / ((u + 1 / 4) ^ 2 + (t / 2) ^ 2)

/-- Definitional formula for `deltaIntegral`. -/
theorem deltaIntegral_def (t : ℝ) :
    deltaIntegral t = ∫ u in Ioi (0 : ℝ), rho u / ((u + 1 / 4) ^ 2 + (t / 2) ^ 2) := rfl

/-- The Riemann–von Mangoldt remainder function
$\delta(t) = \frac{t}{4}\log(1 + \frac{1}{4t^2}) + \frac{1}{4}\arctan\frac{1}{2t} -
\frac{t}{2}\int_0^\infty \frac{\rho(u)\,du}{(u + 1/4)^2 + (t/2)^2}$. -/
noncomputable def delta (t : ℝ) : ℝ :=
  t / 4 * Real.log (1 + 1 / (4 * t ^ 2)) + 1 / 4 * Real.arctan (1 / (2 * t)) -
    t / 2 * deltaIntegral t

/-- Definitional formula for `delta`. -/
theorem delta_def (t : ℝ) :
    delta t = t / 4 * Real.log (1 + 1 / (4 * t ^ 2)) + 1 / 4 * Real.arctan (1 / (2 * t)) -
      t / 2 * deltaIntegral t := rfl

/-- The logarithmic main term $\varphi(t) = -\frac{t}{2\pi}\log\frac{t}{2\pi} +
\frac{t}{2\pi} - \frac{7}{8}$. -/
noncomputable def phi (t : ℝ) : ℝ :=
  -(t / (2 * Real.pi)) * Real.log (t / (2 * Real.pi)) + t / (2 * Real.pi) - 7 / 8

/-- Definitional formula for `phi`. -/
theorem phi_def (t : ℝ) :
    phi t = -(t / (2 * Real.pi)) * Real.log (t / (2 * Real.pi)) + t / (2 * Real.pi) - 7 / 8 := rfl

/-! ### Exact Binet-formula identity between `RiemannSiegel.theta`, `delta`, and `phi` -/

private lemma integrableOn_inv_add_quarter_sq :
    IntegrableOn (fun u : ℝ ↦ ((u + 1 / 4) ^ 2)⁻¹) (Ioi 0) := by
  have hcont : ContinuousWithinAt (fun u : ℝ ↦ -((u + 1 / 4)⁻¹)) (Ici 0) 0 :=
    (((continuousAt_id.add continuousAt_const).inv₀ (by norm_num)).neg).continuousWithinAt
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt (fun x : ℝ ↦ -((x + 1 / 4)⁻¹))
      (((u + 1 / 4) ^ 2)⁻¹) u := fun u hu ↦ by
    have hu0 : (0 : ℝ) < u := hu
    have h1 : HasDerivAt (fun x : ℝ ↦ x + 1 / 4) 1 u := by
      simpa using (hasDerivAt_id u).add_const (1 / 4 : ℝ)
    exact (h1.inv (by linarith)).neg.congr_deriv (by ring)
  have hlim : Tendsto (fun u : ℝ ↦ -((u + 1 / 4)⁻¹)) atTop (𝓝 0) := by
    simpa using
      (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1 / 4 : ℝ) tendsto_id)).neg
  exact integrableOn_Ioi_deriv_of_nonneg hcont hderiv (fun _ _ ↦ by positivity) hlim

/-- Integrability of the kernel $\rho(u)/((u + 1/4)^2 + (t/2)^2)$ on $(0, \infty)$. -/
theorem integrableOn_rho_kernel (t : ℝ) :
    IntegrableOn (fun u : ℝ ↦ rho u / ((u + 1 / 4) ^ 2 + (t / 2) ^ 2)) (Ioi 0) := by
  refine (integrableOn_inv_add_quarter_sq.const_mul (1 / 2)).mono' ?_ ?_
  · have hden_meas : Measurable (fun u : ℝ ↦ (u + 1 / 4) ^ 2 + (t / 2) ^ 2) :=
      (((continuous_id.add continuous_const).pow 2).add continuous_const).measurable
    exact (measurable_rho.div hden_meas).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := hu
    rw [Real.norm_eq_abs, abs_div,
      abs_of_pos (by positivity : 0 < (u + 1 / 4) ^ 2 + (t / 2) ^ 2)]
    have hden : (u + 1 / 4) ^ 2 ≤ (u + 1 / 4) ^ 2 + (t / 2) ^ 2 :=
      le_add_of_nonneg_right (sq_nonneg _)
    rw [div_eq_mul_inv]
    exact mul_le_mul (abs_rho_le u) (inv_anti₀ (by positivity) hden) (by positivity) (by positivity)

private lemma integral_stirling_unit_step {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
    ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ),
      (((Int.fract u * (1 - Int.fract u)) ^ 2 : ℝ) : ℂ) / (s + (u : ℂ)) ^ 4 =
    (1 / (3 : ℂ)) * ((s + (k : ℂ))⁻¹ - (s + ((k + 1 : ℕ) : ℂ))⁻¹) -
      4 * ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), (rho u : ℂ) / (s + (u : ℂ)) := by
  have hshift1 := intervalIntegral.integral_comp_add_right
    (f := fun u : ℝ ↦ (((Int.fract u * (1 - Int.fract u)) ^ 2 : ℝ) : ℂ) / (s + (u : ℂ)) ^ 4)
    (a := (0 : ℝ)) (b := 1) (k : ℝ)
  have hshift2 := intervalIntegral.integral_comp_add_right
    (f := fun u : ℝ ↦ (rho u : ℂ) / (s + (u : ℂ))) (a := (0 : ℝ)) (b := 1) (k : ℝ)
  simp only [zero_add,
    show (1 : ℝ) + (k : ℝ) = ((k + 1 : ℕ) : ℝ) by push_cast; ring] at hshift1 hshift2
  rw [← hshift1, ← hshift2]
  set sk : ℂ := s + (k : ℂ)
  have hsk_re : 0 < sk.re := by simp [sk]; linarith
  have hsk_ne (u : ℝ) (hu : 0 ≤ u) : sk + (u : ℂ) ≠ 0 := by
    intro h0
    have hre : 0 < (sk + (u : ℂ)).re := by simp [sk]; linarith
    rw [h0, zero_re] at hre; exact lt_irrefl 0 hre
  have hcongr1 :
      ∫ u in (0 : ℝ)..1,
        (((Int.fract (u + (k : ℝ)) * (1 - Int.fract (u + (k : ℝ)))) ^ 2 : ℝ) : ℂ) /
          (s + ((u + (k : ℝ) : ℝ) : ℂ)) ^ 4 =
      ∫ u in (0 : ℝ)..1, (((u * (1 - u)) ^ 2 : ℝ) : ℂ) / (sk + (u : ℂ)) ^ 4 := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne1 : ∀ᵐ u : ℝ ∂volume, u ≠ 1 := by rw [ae_iff]; simp
    filter_upwards [hne1] with u hu hmem
    rw [uIoc_of_le zero_le_one] at hmem
    have hfr : Int.fract (u + (k : ℝ)) = u := by
      rw [show (k : ℝ) = ((k : ℤ) : ℝ) by norm_cast, Int.fract_add_intCast,
        Int.fract_eq_self.mpr ⟨hmem.1.le, lt_of_le_of_ne hmem.2 hu⟩]
    simp only [hfr, sk, ofReal_add, ofReal_natCast]; ring_nf
  have hcongr2 :
      ∫ u in (0 : ℝ)..1, (rho (u + (k : ℝ)) : ℂ) / (s + ((u + (k : ℝ) : ℝ) : ℂ)) =
      ∫ u in (0 : ℝ)..1, (((1 / 2 - u : ℝ) : ℂ) / (sk + (u : ℂ))) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne1 : ∀ᵐ u : ℝ ∂volume, u ≠ 1 := by rw [ae_iff]; simp
    filter_upwards [hne1] with u hu hmem
    rw [uIoc_of_le zero_le_one] at hmem
    have hfr : Int.fract (u + (k : ℝ)) = u := by
      rw [show (k : ℝ) = ((k : ℤ) : ℝ) by norm_cast, Int.fract_add_intCast,
        Int.fract_eq_self.mpr ⟨hmem.1.le, lt_of_le_of_ne hmem.2 hu⟩]
    simp only [rho_def, hfr, sk, ofReal_add, ofReal_natCast]; ring_nf
  rw [hcongr1, hcongr2]
  let G : ℝ → ℂ := fun u ↦
    -(((u * (1 - u)) ^ 2 : ℝ) : ℂ) / (3 * (sk + (u : ℂ)) ^ 3) -
    (((u * (1 - u) * (1 - 2 * u) : ℝ) : ℂ)) / (3 * (sk + (u : ℂ)) ^ 2) -
    (((6 * u ^ 2 - 6 * u + 1 : ℝ) : ℂ)) / (3 * (sk + (u : ℂ)))
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt G
        ((((u * (1 - u)) ^ 2 : ℝ) : ℂ) / (sk + (u : ℂ)) ^ 4 +
          4 * (((1 / 2 - u : ℝ) : ℂ) / (sk + (u : ℂ)))) u := by
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    have hne := hsk_ne u hu.1
    have h_den : HasDerivAt (fun x : ℝ ↦ sk + (x : ℂ)) 1 u := by
      simpa using ((hasDerivAt_id (u : ℂ)).const_add sk).comp_ofReal
    have h_d1 : HasDerivAt (fun x : ℝ ↦ (sk + (x : ℂ))⁻¹) (-1 / (sk + (u : ℂ)) ^ 2) u := by
      refine (h_den.inv hne).congr_deriv ?_; simp [neg_div]
    have h_d2 : HasDerivAt (fun x : ℝ ↦ ((sk + (x : ℂ)) ^ 2)⁻¹) (-2 / (sk + (u : ℂ)) ^ 3) u := by
      have hp : HasDerivAt (fun x : ℝ ↦ (sk + (x : ℂ)) ^ 2) (2 * (sk + (u : ℂ))) u := by
        simpa using h_den.fun_pow 2
      refine (hp.inv (pow_ne_zero 2 hne)).congr_deriv ?_; field_simp [hne]
    have h_d3 : HasDerivAt (fun x : ℝ ↦ ((sk + (x : ℂ)) ^ 3)⁻¹) (-3 / (sk + (u : ℂ)) ^ 4) u := by
      have hp : HasDerivAt (fun x : ℝ ↦ (sk + (x : ℂ)) ^ 3) (3 * (sk + (u : ℂ)) ^ 2) u := by
        simpa using h_den.fun_pow 3
      refine (hp.inv (pow_ne_zero 3 hne)).congr_deriv ?_; field_simp [hne]
    have h0 : HasDerivAt (fun x : ℝ ↦ x * (1 - x)) (1 - 2 * u) u := by
      have h := (hasDerivAt_id u).fun_mul ((hasDerivAt_const u 1).fun_sub (hasDerivAt_id u))
      simp only [id_eq] at h
      exact h.congr_deriv (by ring)
    have h_p1 : HasDerivAt (fun x : ℝ ↦ (((x * (1 - x)) ^ 2 : ℝ) : ℂ))
        (((2 * (u * (1 - u)) * (1 - 2 * u) : ℝ) : ℂ)) u := by
      have hr : HasDerivAt (fun x : ℝ ↦ (x * (1 - x)) ^ 2)
          (2 * (u * (1 - u)) * (1 - 2 * u)) u := by
        simpa using (h0.fun_pow 2).congr_deriv (by ring)
      exact hr.ofReal_comp
    have h_p2 : HasDerivAt (fun x : ℝ ↦ (((x * (1 - x) * (1 - 2 * x) : ℝ) : ℂ)))
        (((6 * u ^ 2 - 6 * u + 1 : ℝ) : ℂ)) u := by
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 - 2 * x) (-2) u := by
        have h := (hasDerivAt_const u 1).fun_sub ((hasDerivAt_id u).const_mul 2)
        simp only [id_eq] at h
        exact h.congr_deriv (by ring)
      have hr : HasDerivAt (fun x : ℝ ↦ x * (1 - x) * (1 - 2 * x))
          (6 * u ^ 2 - 6 * u + 1) u :=
        (h0.fun_mul h1).congr_deriv (by ring)
      exact hr.ofReal_comp
    have h_p3 : HasDerivAt (fun x : ℝ ↦ (((6 * x ^ 2 - 6 * x + 1 : ℝ) : ℂ)))
        (((12 * u - 6 : ℝ) : ℂ)) u := by
      have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u := by
        simpa using (hasDerivAt_id u).fun_pow 2
      have hr : HasDerivAt (fun x : ℝ ↦ 6 * x ^ 2 - 6 * x + 1) (12 * u - 6) u :=
        (((hsq.const_mul 6).fun_sub ((hasDerivAt_id u).const_mul 6)).add_const 1).congr_deriv
          (by ring)
      exact hr.ofReal_comp
    have hGeq : G = fun x : ℝ ↦
        (-1 / 3 : ℂ) * (((x * (1 - x)) ^ 2 : ℝ) : ℂ) * ((sk + (x : ℂ)) ^ 3)⁻¹ +
        (-1 / 3 : ℂ) * (((x * (1 - x) * (1 - 2 * x) : ℝ) : ℂ)) * ((sk + (x : ℂ)) ^ 2)⁻¹ +
        (-1 / 3 : ℂ) * (((6 * x ^ 2 - 6 * x + 1 : ℝ) : ℂ)) * (sk + (x : ℂ))⁻¹ := by
      ext x; simp only [G, div_eq_mul_inv, mul_inv_rev]; ring
    rw [hGeq]
    have hterm1 := (h_p1.const_mul (-1 / 3 : ℂ)).fun_mul h_d3
    have hterm2 := (h_p2.const_mul (-1 / 3 : ℂ)).fun_mul h_d2
    have hterm3 := (h_p3.const_mul (-1 / 3 : ℂ)).fun_mul h_d1
    refine ((hterm1.fun_add hterm2).fun_add hterm3).congr_deriv ?_
    push_cast
    field_simp [hne]
    ring
  have hc1 : ContinuousOn (fun u : ℝ ↦
      (((u * (1 - u)) ^ 2 : ℝ) : ℂ) / (sk + (u : ℂ)) ^ 4) (Icc 0 1) :=
    (continuous_ofReal.comp ((continuous_id.mul (continuous_const.sub continuous_id)).pow 2))
      |>.continuousOn.div ((continuousOn_const.add continuous_ofReal.continuousOn).pow 4)
      (fun u hu ↦ pow_ne_zero 4 (hsk_ne u hu.1))
  have hc2 : ContinuousOn (fun u : ℝ ↦
      4 * (((1 / 2 - u : ℝ) : ℂ) / (sk + (u : ℂ)))) (Icc 0 1) :=
    continuousOn_const.mul
      ((continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousOn.div
        (continuousOn_const.add continuous_ofReal.continuousOn)
        (fun u hu ↦ hsk_ne u hu.1))
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hc1.add hc2).intervalIntegrable_of_Icc zero_le_one)
  have hadd_int := intervalIntegral.integral_add (μ := volume)
    (hc1.intervalIntegrable_of_Icc zero_le_one)
    (hc2.intervalIntegrable_of_Icc zero_le_one)
  rw [hadd_int, intervalIntegral.integral_const_mul] at hint
  have hne0 : (s + (k : ℂ)) ≠ 0 := by simpa [sk] using hsk_ne 0 le_rfl
  have hne1 : (1 + s + (k : ℂ)) ≠ 0 := by
    have h := hsk_ne 1 zero_le_one
    simp only [sk, ofReal_one] at h
    convert h using 1; ring
  have hG10 : G 1 - G 0 =
      (1 / (3 : ℂ)) * ((s + (k : ℂ))⁻¹ - (s + ((k + 1 : ℕ) : ℂ))⁻¹) := by
    dsimp only [G, sk]
    norm_num
    field_simp [hne0, hne1]
    ring
  have hint' : (∫ u in (0 : ℝ)..1, (((u * (1 - u)) ^ 2 : ℝ) : ℂ) / (sk + (u : ℂ)) ^ 4) +
      4 * ∫ u in (0 : ℝ)..1, (((1 / 2 - u : ℝ) : ℂ) / (sk + (u : ℂ))) = G 1 - G 0 := hint
  rw [hG10] at hint'
  linear_combination hint'

private lemma norm_stirling_integrand_le {t u : ℝ} (hu : 0 ≤ u) :
    ‖(((Int.fract u * (1 - Int.fract u)) ^ 2 : ℝ) : ℂ) /
        ((1 / 4 + (t / 2 : ℝ) * I) + (u : ℂ)) ^ 4‖ ≤
      ((u + 1 / 4) ^ 2)⁻¹ := by
  set s : ℂ := 1 / 4 + (t / 2 : ℝ) * I
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have h0 := Int.fract_nonneg u; have h1 := Int.fract_lt_one u
  have hq : 0 ≤ (Int.fract u * (1 - Int.fract u)) ^ 2 ∧
      (Int.fract u * (1 - Int.fract u)) ^ 2 ≤ 1 / 16 := by
    have hp : 0 ≤ Int.fract u * (1 - Int.fract u) ∧
        Int.fract u * (1 - Int.fract u) ≤ 1 / 4 :=
      ⟨mul_nonneg h0 (by linarith), by nlinarith [sq_nonneg (Int.fract u - 1 / 2)]⟩
    exact ⟨sq_nonneg _, by nlinarith⟩
  rw [abs_of_nonneg hq.1]
  have hre : u + 1 / 4 ≤ ‖s + (u : ℂ)‖ := by
    have hr : (s + (u : ℂ)).re = u + 1 / 4 := by simp [s]; ring
    rw [← hr]; exact Complex.re_le_norm _
  have hsq : (u + 1 / 4) ^ 2 ≤ ‖s + (u : ℂ)‖ ^ 2 :=
    pow_le_pow_left₀ (by linarith) hre 2
  have h16 : 1 ≤ 16 * ‖s + (u : ℂ)‖ ^ 2 := by
    have hq4 : 1 / 16 ≤ (u + 1 / 4) ^ 2 := by nlinarith
    linarith
  have h4 : (u + 1 / 4) ^ 2 ≤ 16 * ‖s + (u : ℂ)‖ ^ 4 := by
    calc (u + 1 / 4) ^ 2 ≤ ‖s + (u : ℂ)‖ ^ 2 := hsq
      _ ≤ (16 * ‖s + (u : ℂ)‖ ^ 2) * ‖s + (u : ℂ)‖ ^ 2 :=
          le_mul_of_one_le_left (sq_nonneg _) h16
      _ = 16 * ‖s + (u : ℂ)‖ ^ 4 := by ring
  rw [div_eq_mul_inv]
  calc (Int.fract u * (1 - Int.fract u)) ^ 2 * (‖s + (u : ℂ)‖ ^ 4)⁻¹
    _ ≤ (1 / 16) * (16 * ((u + 1 / 4) ^ 2)⁻¹) := by
        refine mul_le_mul hq.2 ?_ (by positivity) (by norm_num)
        have hinv := inv_anti₀ (by positivity) h4
        rw [mul_inv] at hinv
        linarith
    _ = ((u + 1 / 4) ^ 2)⁻¹ := by ring

private lemma im_stirlingRemainder₂_add_inv_quarter_eq {t : ℝ} :
    (Complex.stirlingRemainder₂ (1 / 4 + (t / 2 : ℝ) * I) +
      (12 * (1 / 4 + (t / 2 : ℝ) * I))⁻¹).im = -(t / 2) * deltaIntegral t := by
  set s : ℂ := 1 / 4 + (t / 2 : ℝ) * I
  have hs_re : 0 < s.re := by simp [s]
  have hint_stirling :
      IntegrableOn
        (fun u : ℝ ↦ (((Int.fract u * (1 - Int.fract u)) ^ 2 : ℝ) : ℂ) / (s + (u : ℂ)) ^ 4)
        (Ioi 0) := by
    refine integrableOn_inv_add_quarter_sq.mono' ?_ ?_
    · exact ((continuous_ofReal.measurable.comp
        ((measurable_fract.mul (measurable_const.sub measurable_fract)).pow_const 2)).div
        ((continuous_const.add continuous_ofReal).pow 4).measurable).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact norm_stirling_integrand_le hu.le
  have hj_int (N : ℕ) :
      IntervalIntegrable (fun u : ℝ ↦ (rho u : ℂ) / (s + (u : ℂ))) volume 0 N := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg N)).2 ?_
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (2 : ℝ))).mono' ?_ ?_
    · exact ((Complex.continuous_ofReal.measurable.comp measurable_rho).div
        (continuous_const.add continuous_ofReal).measurable).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
      have hre : 1 / 4 ≤ ‖s + (u : ℂ)‖ := by
        have hr : (s + (u : ℂ)).re = u + 1 / 4 := by simp [s]; ring
        have h1 := Complex.re_le_norm (s + (u : ℂ)); linarith [hu.1]
      rw [div_le_iff₀ (by linarith)]
      linarith [abs_rho_le u]
  have htele (N : ℕ) :
      (∫ u in (0 : ℝ)..(N : ℝ),
        (((Int.fract u * (1 - Int.fract u)) ^ 2 : ℝ) : ℂ) / (s + (u : ℂ)) ^ 4) =
      (1 / (3 : ℂ)) * (s⁻¹ - (s + (N : ℂ))⁻¹) -
        4 * ∫ u in (0 : ℝ)..(N : ℝ), (rho u : ℂ) / (s + (u : ℂ)) := by
    induction N with
    | zero => simp
    | succ N ih =>
      have hi1 : IntervalIntegrable
          (fun u : ℝ ↦ (((Int.fract u * (1 - Int.fract u)) ^ 2 : ℝ) : ℂ) / (s + (u : ℂ)) ^ 4)
          volume 0 N :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg N)).2
          (hint_stirling.mono_set Ioc_subset_Ioi_self)
      have hi2 : IntervalIntegrable
          (fun u : ℝ ↦ (((Int.fract u * (1 - Int.fract u)) ^ 2 : ℝ) : ℂ) / (s + (u : ℂ)) ^ 4)
          volume N ((N + 1 : ℕ) : ℝ) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (by push_cast; linarith)).2
          (hint_stirling.mono_set fun u hu ↦ lt_of_le_of_lt (Nat.cast_nonneg N) hu.1)
      have hj2 : IntervalIntegrable (fun u : ℝ ↦ (rho u : ℂ) / (s + (u : ℂ)))
          volume N ((N + 1 : ℕ) : ℝ) := by
        refine (intervalIntegrable_iff_integrableOn_Ioc_of_le (by push_cast; linarith)).2 ?_
        refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (2 : ℝ))).mono' ?_ ?_
        · exact ((Complex.continuous_ofReal.measurable.comp measurable_rho).div
            (continuous_const.add continuous_ofReal).measurable).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          have hu0 : 0 < u := lt_of_le_of_lt (Nat.cast_nonneg N) hu.1
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
          have hre : 1 / 4 ≤ ‖s + (u : ℂ)‖ := by
            have hr : (s + (u : ℂ)).re = u + 1 / 4 := by simp [s]; ring
            have h1 := Complex.re_le_norm (s + (u : ℂ)); linarith
          rw [div_le_iff₀ (by linarith)]
          linarith [abs_rho_le u]
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
        ← intervalIntegral.integral_add_adjacent_intervals (hj_int N) hj2, ih,
        integral_stirling_unit_step hs_re N]
      ring
  have him_step (N : ℕ) :
      (∫ u in (0 : ℝ)..(N : ℝ), (rho u : ℂ) / (s + (u : ℂ))).im =
        -(t / 2) * ∫ u in (0 : ℝ)..(N : ℝ), rho u / ((u + 1 / 4) ^ 2 + (t / 2) ^ 2) := by
    rw [← Complex.imCLM_apply,
      (ContinuousLinearMap.intervalIntegral_comp_comm Complex.imCLM (hj_int N)).symm,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hre_s : (s + (u : ℂ)).re = u + 1 / 4 := by simp [s]; ring
    have him_s : (s + (u : ℂ)).im = t / 2 := by simp [s]
    have hnsq : Complex.normSq (s + (u : ℂ)) = (u + 1 / 4) ^ 2 + (t / 2) ^ 2 := by
      rw [Complex.normSq_apply, hre_s, him_s, ← sq, ← sq]
    simp only [Complex.imCLM_apply, div_im, ofReal_re, ofReal_im, hnsq, him_s]
    ring
  have hlim_rhs : Tendsto (fun N : ℕ ↦ -(t / 2) *
      ∫ u in (0 : ℝ)..(N : ℝ), rho u / ((u + 1 / 4) ^ 2 + (t / 2) ^ 2))
      atTop (𝓝 (-(t / 2) * deltaIntegral t)) :=
    ((intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_rho_kernel t) tendsto_id).comp
      tendsto_natCast_atTop_atTop).const_mul (-(t / 2))
  have hlim_lhs : Tendsto (fun N : ℕ ↦
      (((-1 / (4 : ℂ)) *
        ∫ u in (0 : ℝ)..(N : ℝ),
          (((Int.fract u * (1 - Int.fract u)) ^ 2 : ℝ) : ℂ) / (s + (u : ℂ)) ^ 4) +
        (12 * s)⁻¹).im)
      atTop (𝓝 (Complex.stirlingRemainder₂ s + (12 * s)⁻¹).im) := by
    have hmain := (((intervalIntegral_tendsto_integral_Ioi 0 hint_stirling tendsto_id).comp
      tendsto_natCast_atTop_atTop).const_mul (-1 / (4 : ℂ))).add
      (tendsto_const_nhds (x := (12 * s)⁻¹))
    have him := Complex.continuous_im.continuousAt.tendsto.comp hmain
    rw [Complex.stirlingRemainder₂_eq_integral hs_re]
    convert him using 2
    · simp only [Function.comp_apply, id_eq]
    · congr 2
      ring
  have hlim_diff : Tendsto (fun N : ℕ ↦ ((1 / (12 : ℂ)) * (s + (N : ℂ))⁻¹).im) atTop (𝓝 0) := by
    have hnorm_top : Tendsto (fun N : ℕ ↦ ‖s + (N : ℂ)‖) atTop atTop :=
      tendsto_atTop_mono (fun N : ℕ ↦ by
        have hr : (s + (N : ℂ)).re = (N : ℝ) + 1 / 4 := by simp [s]; ring
        rw [← hr]; exact Complex.re_le_norm _)
        (tendsto_atTop_add_const_right atTop (1 / 4 : ℝ) tendsto_natCast_atTop_atTop)
    have hinvN : Tendsto (fun N : ℕ ↦ (s + (N : ℂ))⁻¹) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      convert tendsto_inv_atTop_zero.comp hnorm_top using 1
      ext N; simp
    have him := Complex.continuous_im.continuousAt.tendsto.comp
      (hinvN.const_mul (1 / (12 : ℂ)))
    have hzero : ((1 / (12 : ℂ)) * 0).im = 0 := by simp
    rwa [hzero] at him
  have heq_seq : (fun N : ℕ ↦
      (((-1 / (4 : ℂ)) *
        ∫ u in (0 : ℝ)..(N : ℝ),
          (((Int.fract u * (1 - Int.fract u)) ^ 2 : ℝ) : ℂ) / (s + (u : ℂ)) ^ 4) +
        (12 * s)⁻¹).im) =
      (fun N : ℕ ↦ ((1 / (12 : ℂ)) * (s + (N : ℂ))⁻¹).im +
        -(t / 2) * ∫ u in (0 : ℝ)..(N : ℝ), rho u / ((u + 1 / 4) ^ 2 + (t / 2) ^ 2)) := by
    ext N
    have hinv12 : (12 * s)⁻¹ = (1 / (12 : ℂ)) * s⁻¹ := by
      rw [mul_inv]; ring
    have hrew :
        ((-1 / (4 : ℂ)) * ((1 / (3 : ℂ)) * (s⁻¹ - (s + (N : ℂ))⁻¹) -
          4 * ∫ u in (0 : ℝ)..(N : ℝ), (rho u : ℂ) / (s + (u : ℂ)))) + (12 * s)⁻¹ =
        (1 / (12 : ℂ)) * (s + (N : ℂ))⁻¹ +
          ∫ u in (0 : ℝ)..(N : ℝ), (rho u : ℂ) / (s + (u : ℂ)) := by
      rw [hinv12]; ring
    have hcplx :
        ((-1 / (4 : ℂ)) *
          ∫ u in (0 : ℝ)..(N : ℝ),
            (((Int.fract u * (1 - Int.fract u)) ^ 2 : ℝ) : ℂ) / (s + (u : ℂ)) ^ 4) +
          (12 * s)⁻¹ =
        (1 / (12 : ℂ)) * (s + (N : ℂ))⁻¹ +
          ∫ u in (0 : ℝ)..(N : ℝ), (rho u : ℂ) / (s + (u : ℂ)) :=
      (congrArg (fun x : ℂ ↦ ((-1 / (4 : ℂ)) * x) + (12 * s)⁻¹) (htele N)).trans hrew
    rw [hcplx, add_im, ← him_step N]
  rw [heq_seq] at hlim_lhs
  have hlim_rhs2 : Tendsto (fun N : ℕ ↦ ((1 / (12 : ℂ)) * (s + (N : ℂ))⁻¹).im +
      -(t / 2) * ∫ u in (0 : ℝ)..(N : ℝ), rho u / ((u + 1 / 4) ^ 2 + (t / 2) ^ 2))
      atTop (𝓝 (0 + -(t / 2) * deltaIntegral t)) :=
    hlim_diff.add hlim_rhs
  rw [zero_add] at hlim_rhs2
  exact tendsto_nhds_unique hlim_lhs hlim_rhs2

private lemma log_norm_quarter_add_half_mul_I {t : ℝ} (ht : 0 < t) :
    Real.log ‖(1 / 4 : ℂ) + (t / 2 : ℝ) * I‖ =
      Real.log (t / 2) + (1 / 2) * Real.log (1 + 1 / (4 * t ^ 2)) := by
  set z : ℂ := 1 / 4 + (t / 2 : ℝ) * I
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr (fun h0 ↦ by
    have hr := congrArg Complex.re h0; simp [z] at hr)
  have hnorm_sq : ‖z‖ ^ 2 = (t / 2) ^ 2 * (1 + 1 / (4 * t ^ 2)) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [z, add_re, add_im, mul_re, mul_im, I_re, I_im, one_re, one_im, div_ofNat_re,
      div_ofNat_im, ofReal_re, ofReal_im]
    field_simp
    ring
  have hlog2 : ((2 : ℕ) : ℝ) * Real.log ‖z‖ =
      ((2 : ℕ) : ℝ) * Real.log (t / 2) + Real.log (1 + 1 / (4 * t ^ 2)) := by
    rw [← Real.log_pow, hnorm_sq, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  push_cast at hlog2
  linarith

private lemma arg_quarter_add_half_mul_I {t : ℝ} (ht : 0 < t) :
    Complex.arg ((1 / 4 : ℂ) + (t / 2 : ℝ) * I) = Real.pi / 2 - Real.arctan (1 / (2 * t)) := by
  set z : ℂ := 1 / 4 + (t / 2 : ℝ) * I
  set θ : ℝ := Real.arctan (1 / (2 * t))
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr (fun h0 ↦ by
    have hr := congrArg Complex.re h0; simp [z] at hr)
  have hnorm_sq : ‖z‖ ^ 2 = (1 / 4) ^ 2 + (t / 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [z, add_re, add_im, mul_re, mul_im, I_re, I_im, one_re, one_im, div_ofNat_re,
      div_ofNat_im, ofReal_re, ofReal_im]
    ring
  have hsqrt : Real.sqrt (1 + (1 / (2 * t)) ^ 2) = ‖z‖ / (t / 2) := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), div_pow, div_pow, hnorm_sq]
    field_simp
    ring
  have hcos_θ : Real.cos θ = (t / 2) / ‖z‖ := by
    rw [Real.cos_arctan, hsqrt]; field_simp [hz_pos.ne']
  have hsin_θ : Real.sin θ = (1 / 4) / ‖z‖ := by
    rw [Real.sin_arctan, hsqrt]; field_simp [hz_pos.ne']; ring
  have hθ_lo : -Real.pi < Real.pi / 2 - θ := by
    linarith [Real.neg_pi_div_two_lt_arctan (1 / (2 * t)), Real.arctan_lt_pi_div_two (1 / (2 * t)),
      Real.pi_pos]
  have hθ_hi : Real.pi / 2 - θ ≤ Real.pi := by
    linarith [Real.neg_pi_div_two_lt_arctan (1 / (2 * t)), Real.pi_pos]
  have hpolar : z = (‖z‖ : ℂ) *
      (Complex.cos ((Real.pi / 2 - θ : ℝ) : ℂ) +
        Complex.sin ((Real.pi / 2 - θ : ℝ) : ℂ) * I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, hsin_θ, hcos_θ]
    have hz_re : z.re = 1 / 4 := by simp [z]
    have hz_im : z.im = t / 2 := by simp [z]
    apply Complex.ext
    · rw [hz_re]; simp only [mul_re, ofReal_re, ofReal_im, add_re, I_re, I_im, mul_zero,
        sub_zero, add_zero, zero_mul]; field_simp [hz_pos.ne']
    · rw [hz_im]; simp only [mul_im, ofReal_re, ofReal_im, add_im, I_re, I_im, mul_one,
        mul_zero, add_zero, zero_mul, zero_add]; field_simp [hz_pos.ne']
  rw [hpolar]
  exact Complex.arg_mul_cos_add_sin_mul_I hz_pos ⟨hθ_lo, hθ_hi⟩

/-- Exact identity $\vartheta(t) = \delta(t) - \pi\varphi(t) - \pi$ for all $t > 0$. -/
theorem riemannSiegelTheta_eq_delta_sub {t : ℝ} (ht : 0 < t) :
    RiemannSiegel.theta t = delta t - Real.pi * phi t - Real.pi := by
  set z : ℂ := 1 / 4 + (t / 2 : ℝ) * I
  have hlg : TauCeti.logGamma z =
      ((z - 1 / 2) * Complex.log z - z + (Real.log (2 * Real.pi) / 2 : ℝ)) +
        (Complex.stirlingRemainder₂ z + (12 * z)⁻¹) := by
    rw [Complex.stirlingRemainder₂_def z]; ring
  have hdiv : ((t / 2 : ℝ) : ℂ) = (t : ℂ) / 2 := by push_cast; ring
  rw [RiemannSiegel.theta_def, ← hdiv]
  change (TauCeti.logGamma z).im - t / 2 * Real.log Real.pi = _
  rw [hlg, add_im, im_stirlingRemainder₂_add_inv_quarter_eq]
  have hmain_im : ((z - 1 / 2) * Complex.log z - z + (Real.log (2 * Real.pi) / 2 : ℝ)).im =
      (t / 2) * (Complex.log z).re - (1 / 4) * (Complex.log z).im - t / 2 := by
    simp only [sub_im, add_im, mul_im, ofReal_im, Complex.log_re, Complex.log_im, z]
    simp only [sub_re, add_re, mul_re, div_ofNat_re, one_re, ofReal_re, I_re, I_im, mul_zero,
      sub_zero, add_zero, div_ofNat_im, one_im, zero_div, mul_one, ofReal_im]
    ring
  rw [hmain_im, Complex.log_re, Complex.log_im, log_norm_quarter_add_half_mul_I ht,
    arg_quarter_add_half_mul_I ht, delta_def, phi_def]
  have hlog_div : Real.log (t / (2 * Real.pi)) = Real.log (t / 2) - Real.log Real.pi := by
    rw [show t / (2 * Real.pi) = (t / 2) / Real.pi by ring,
      Real.log_div (by positivity) Real.pi_pos.ne']
  rw [hlog_div]
  field_simp [Real.pi_pos.ne']
  ring

end Papers.arxiv_2610_17349
