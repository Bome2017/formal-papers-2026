module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan A. Cañas, Daniel A. Bonilla, J.
   Bernal, A. Martín-Ruiz, "Exact classical emergence from high-energy quantum superpositions",
   arXiv:2605.16518 (v1), https://arxiv.org/abs/2605.16518, DOI:
   https://doi.org/10.1016/j.physleta.2026.131810. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16518.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fourier Formalism and Diagonal ISW Eigenstates (`arxiv-2605.16518`, Sections 2 and 3)

Formalization of the classical probability density and local-averaging sinc filter from
Section 2 (`Sec_formalism`), together with the infinite square well (ISW) diagonal eigenstate
orthonormality, spatial local averaging, exact Fourier transform (including the disproof of the
literal prefactor in Eq. (433)), geometric-series expansion, truncated inverse Fourier
integral, and pointwise classical limit of $\rho_n^{\mathrm{a}}(x)$ from Section 3 (`Sec:ISW`).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2605_16518

open Real Complex Filter Topology MeasureTheory intervalIntegral

/-! ### Section 2: Classical Density and Local-Averaging Filter -/

/-- For a particle bouncing in a box of width `L > 0` at constant speed `v > 0`, the classical
probability density `2 / (τ * |v|)` equals `1 / L` (Eq. (323) and Eq. (414)). -/
theorem periodicCPD_eq {L v : ℝ} (hL : 0 < L) (hv : 0 < v) :
    periodicCPD L v = 1 / L := by
  rw [periodicCPD_def, classicalPeriod_def, abs_of_pos hv]
  have hL0 : L ≠ 0 := hL.ne'
  have hv0 : v ≠ 0 := hv.ne'
  field_simp [hL0, hv0]

/-- On the open well `(0, L)`, `periodicCPD L v` coincides with `classicalDensity L x`. -/
theorem periodicCPD_eq_classicalDensity {L v x : ℝ} (hL : 0 < L) (hv : 0 < v)
    (hx : x ∈ Set.Ioo 0 L) :
    periodicCPD L v = classicalDensity L x := by
  rw [periodicCPD_eq hL hv, classicalDensity_of_mem_Ioo hx.1 hx.2]

private lemma intervalIntegral_eq_of_mem_Ioo {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} (hab : a ≤ b) {f g : ℝ → E}
    (hfg : ∀ x ∈ Set.Ioo a b, f x = g x) :
    ∫ x in a..b, f x = ∫ x in a..b, g x := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton b)] with x hxb hmem
  rw [Set.uIoc_of_le hab] at hmem
  exact hfg x ⟨hmem.1, lt_of_le_of_ne hmem.2 (by simpa using hxb)⟩

/-- The classical probability density `classicalDensity L` integrates to `1` on `[0, L]`. -/
theorem classicalDensity_integral_eq_one {L : ℝ} (hL : 0 < L) :
    ∫ x in (0 : ℝ)..L, classicalDensity L x = 1 := by
  have hcongr :
      ∫ x in (0 : ℝ)..L, classicalDensity L x = ∫ _ in (0 : ℝ)..L, (1 / L : ℝ) :=
    intervalIntegral_eq_of_mem_Ioo hL.le fun x hx ↦ classicalDensity_of_mem_Ioo hx.1 hx.2
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one_div_cancel hL.ne']

/-- Local spatial averaging over `[x - eps, x + eps]` weights each plane wave `exp(i p y / ℏ)` by
`sinc (p * eps / ℏ)` (Eq. (376)-(384)). -/
theorem localAverage_exp_filter_sinc {eps hbar : ℝ} (heps : eps ≠ 0) (hhbar : hbar ≠ 0)
    (p x : ℝ) :
    (1 / (2 * eps : ℂ)) *
        ∫ y in (x - eps)..(x + eps), Complex.exp (Complex.I * ((p * y / hbar : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((p * x / hbar : ℝ) : ℂ)) *
        ((Real.sinc (p * eps / hbar) : ℝ) : ℂ) := by
  have hshift := intervalIntegral.integral_comp_add_left
    (fun y : ℝ ↦ Complex.exp (Complex.I * ((p * y / hbar : ℝ) : ℂ))) x
    (a := -eps) (b := eps)
  have hshift' :
      ∫ y in (x - eps)..(x + eps), Complex.exp (Complex.I * ((p * y / hbar : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((p * x / hbar : ℝ) : ℂ)) *
          ∫ u in (-eps)..eps, Complex.exp (Complex.I * ((p * u / hbar : ℝ) : ℂ)) := by
    rw [show x - eps = x + -eps by ring, ← hshift, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hshift']
  have hsymm :
      ∫ u in (-eps)..eps, Complex.exp (Complex.I * ((p * u / hbar : ℝ) : ℂ)) =
        (2 * eps : ℂ) * ((Real.sinc (p * eps / hbar) : ℝ) : ℂ) := by
    by_cases hp : p = 0
    · subst hp
      simp [Real.sinc_zero]
      ring
    · have hc : p / hbar ≠ 0 := div_ne_zero hp hhbar
      have hcomp := intervalIntegral.integral_comp_mul_left
        (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I)) (a := -eps) (b := eps) hc
      have hmul :
          ∫ u in (-eps)..eps, Complex.exp (Complex.I * ((p * u / hbar : ℝ) : ℂ)) =
            ∫ u in (-eps)..eps, Complex.exp (((p / hbar * u : ℝ) : ℂ) * Complex.I) := by
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        congr 1
        push_cast
        ring
      rw [hmul, hcomp, Complex.real_smul, mul_neg, integral_exp_mul_I_eq_sinc (p / hbar * eps)]
      have harg : p / hbar * eps = p * eps / hbar := by ring
      rw [harg]
      push_cast
      have hp0C : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp
      have hh0C : (hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hhbar
      field_simp [hp0C, hh0C]
  rw [hsymm]
  have heps0C : (eps : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr heps
  field_simp [heps0C]

/-- Explicit `sin / arg` form of the local-averaging filter for nonzero momentum `p ≠ 0`
(Eq. (376)-(383)). -/
theorem localAverage_exp_filter {eps hbar p : ℝ} (heps : 0 < eps) (hhbar : 0 < hbar)
    (hp : p ≠ 0) (x : ℝ) :
    (1 / (2 * eps : ℂ)) *
        ∫ y in (x - eps)..(x + eps), Complex.exp (Complex.I * ((p * y / hbar : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((p * x / hbar : ℝ) : ℂ)) *
        ((Real.sin (p * eps / hbar) / (p * eps / hbar) : ℝ) : ℂ) := by
  have harg : p * eps / hbar ≠ 0 := div_ne_zero (mul_ne_zero hp heps.ne') hhbar.ne'
  rw [localAverage_exp_filter_sinc heps.ne' hhbar.ne' p x, Real.sinc_of_ne_zero harg]

/-! ### Section 3: ISW Eigenstates, Orthonormality, and Local Averaging -/

/-- Exact cosine identity for the diagonal quantum probability density on `(0, L)`. -/
theorem iswDiagonalQPD_eq_half_sub_cos {L x : ℝ} (hL : 0 < L)
    (hx : x ∈ Set.Ioo 0 L) (n : ℕ) :
    iswDiagonalQPD L n x = (1 / L) * (1 - Real.cos (2 * (n : ℝ) * Real.pi * x / L)) := by
  rw [iswDiagonalQPD_def, iswEigenfn_of_mem_Ioo hx.1 hx.2 n, mul_pow,
    Real.sq_sqrt (by positivity : 0 ≤ 2 / L)]
  have hsin : Real.sin ((n : ℝ) * Real.pi * x / L) ^ 2 =
      (1 - Real.cos (2 * ((n : ℝ) * Real.pi * x / L))) / 2 := by
    have hcos := Real.cos_two_mul ((n : ℝ) * Real.pi * x / L)
    have hsq := Real.sin_sq_add_cos_sq ((n : ℝ) * Real.pi * x / L)
    linarith
  rw [hsin, show 2 * ((n : ℝ) * Real.pi * x / L) = 2 * (n : ℝ) * Real.pi * x / L by ring]
  ring

private lemma integral_cos_mul_pi_div_eq_zero {L : ℝ} (hL : 0 < L) {k : ℤ} (hk : k ≠ 0) :
    ∫ x in (0 : ℝ)..L, Real.cos ((k : ℝ) * Real.pi * x / L) = 0 := by
  have hc : (k : ℝ) * Real.pi / L ≠ 0 :=
    div_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hk) Real.pi_ne_zero) hL.ne'
  have hcomp := intervalIntegral.integral_comp_mul_left Real.cos (a := (0 : ℝ)) (b := L) hc
  have hrew :
      ∫ x in (0 : ℝ)..L, Real.cos ((k : ℝ) * Real.pi * x / L) =
        ∫ x in (0 : ℝ)..L, Real.cos (((k : ℝ) * Real.pi / L) * x) :=
    intervalIntegral.integral_congr fun x _ ↦ by ring_nf
  rw [hrew, hcomp, smul_eq_mul, mul_zero,
    show (k : ℝ) * Real.pi / L * L = (k : ℝ) * Real.pi by field_simp [hL.ne'],
    integral_cos, Real.sin_zero, Real.sin_int_mul_pi, sub_zero, mul_zero]

/-- Distinct ISW energy eigenfunctions are orthogonal on `[0, L]`. -/
theorem iswEigenfn_orthogonal {L : ℝ} (hL : 0 < L) {n m : ℕ} (hnm : n ≠ m) :
    ∫ x in (0 : ℝ)..L, iswEigenfn L n x * iswEigenfn L m x = 0 := by
  have hcongr :
      ∫ x in (0 : ℝ)..L, iswEigenfn L n x * iswEigenfn L m x =
        ∫ x in (0 : ℝ)..L,
          ((1 / L) * Real.cos ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * Real.pi * x / L) -
            (1 / L) * Real.cos ((((n : ℤ) + (m : ℤ) : ℤ) : ℝ) * Real.pi * x / L)) := by
    refine intervalIntegral_eq_of_mem_Ioo hL.le fun x hx ↦ ?_
    rw [iswEigenfn_of_mem_Ioo hx.1 hx.2 n, iswEigenfn_of_mem_Ioo hx.1 hx.2 m]
    have hsq : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L :=
      Real.mul_self_sqrt (by positivity)
    have hprod := Real.two_mul_sin_mul_sin ((n : ℝ) * Real.pi * x / L)
      ((m : ℝ) * Real.pi * x / L)
    have hsub : ((n : ℝ) * Real.pi * x / L) - ((m : ℝ) * Real.pi * x / L) =
        (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * Real.pi * x / L := by push_cast; ring
    have hadd : ((n : ℝ) * Real.pi * x / L) + ((m : ℝ) * Real.pi * x / L) =
        (((n : ℤ) + (m : ℤ) : ℤ) : ℝ) * Real.pi * x / L := by push_cast; ring
    rw [hsub, hadd] at hprod
    calc Real.sqrt (2 / L) * Real.sin ((n : ℝ) * Real.pi * x / L) *
          (Real.sqrt (2 / L) * Real.sin ((m : ℝ) * Real.pi * x / L))
        = (1 / L) * (2 * Real.sin ((n : ℝ) * Real.pi * x / L) *
            Real.sin ((m : ℝ) * Real.pi * x / L)) := by
          rw [mul_mul_mul_comm, hsq]; ring
      _ = (1 / L) * Real.cos ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * Real.pi * x / L) -
            (1 / L) * Real.cos ((((n : ℤ) + (m : ℤ) : ℤ) : ℝ) * Real.pi * x / L) := by
          rw [hprod]; ring
  rw [hcongr]
  have hint1 : IntervalIntegrable
      (fun x : ℝ ↦ (1 / L) * Real.cos ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * Real.pi * x / L))
      volume 0 L :=
    (Continuous.const_mul (Real.continuous_cos.comp (by fun_prop)) _).intervalIntegrable 0 L
  have hint2 : IntervalIntegrable
      (fun x : ℝ ↦ (1 / L) * Real.cos ((((n : ℤ) + (m : ℤ) : ℤ) : ℝ) * Real.pi * x / L))
      volume 0 L :=
    (Continuous.const_mul (Real.continuous_cos.comp (by fun_prop)) _).intervalIntegrable 0 L
  rw [intervalIntegral.integral_sub hint1 hint2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hdiff_ne : ((n : ℤ) - (m : ℤ) : ℤ) ≠ 0 := sub_ne_zero.mpr (Int.ofNat_inj.ne.mpr hnm)
  have hsum_ne : ((n : ℤ) + (m : ℤ) : ℤ) ≠ 0 := by omega
  rw [integral_cos_mul_pi_div_eq_zero hL hdiff_ne,
    integral_cos_mul_pi_div_eq_zero hL hsum_ne, mul_zero, sub_zero]

/-- Each diagonal quantum probability density `ρ_n^qm` (`n ≥ 1`) integrates to `1` on `[0, L]`. -/
theorem iswDiagonalQPD_integral_eq_one {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in (0 : ℝ)..L, iswDiagonalQPD L n x = 1 := by
  have hcongr :
      ∫ x in (0 : ℝ)..L, iswDiagonalQPD L n x =
        ∫ x in (0 : ℝ)..L,
          ((1 / L : ℝ) - (1 / L) * Real.cos ((((2 * n : ℕ) : ℤ) : ℝ) * Real.pi * x / L)) := by
    refine intervalIntegral_eq_of_mem_Ioo hL.le fun x hx ↦ ?_
    rw [iswDiagonalQPD_eq_half_sub_cos hL hx n]
    push_cast
    ring
  rw [hcongr]
  have hint1 : IntervalIntegrable (fun _ : ℝ ↦ (1 / L : ℝ)) volume 0 L := intervalIntegrable_const
  have hint2 : IntervalIntegrable
      (fun x : ℝ ↦ (1 / L) * Real.cos ((((2 * n : ℕ) : ℤ) : ℝ) * Real.pi * x / L))
      volume 0 L :=
    (Continuous.const_mul (Real.continuous_cos.comp (by fun_prop)) _).intervalIntegrable 0 L
  rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const, smul_eq_mul,
    sub_zero, mul_one_div_cancel hL.ne', intervalIntegral.integral_const_mul,
    integral_cos_mul_pi_div_eq_zero hL (by omega), mul_zero, sub_zero]

/-- Orthonormality of the ISW energy eigenfunctions on `[0, L]` (Eq. (421)). -/
theorem iswEigenfn_orthonormal {L : ℝ} (hL : 0 < L) {n m : ℕ} (hn : 1 ≤ n) (_hm : 1 ≤ m) :
    ∫ x in (0 : ℝ)..L, iswEigenfn L n x * iswEigenfn L m x = if n = m then 1 else 0 := by
  split_ifs with h
  · subst h
    have hsq :
        (fun x : ℝ ↦ iswEigenfn L n x * iswEigenfn L n x) = fun x ↦ iswDiagonalQPD L n x := by
      funext x
      rw [iswDiagonalQPD_def, sq]
    rw [hsq, iswDiagonalQPD_integral_eq_one hL hn]
  · exact iswEigenfn_orthogonal hL h

/-- Exact evaluation of the local spatial average of `ρ_n^qm` over `[x - eps, x + eps] ⊆ [0, L]`. -/
theorem iswDiagonalQPD_localAverage_eq {L eps x : ℝ} (hL : 0 < L) (heps : 0 < eps)
    (hx0 : 0 ≤ x - eps) (hxL : x + eps ≤ L) {n : ℕ} (hn : 1 ≤ n) :
    (1 / (2 * eps)) * (∫ y in (x - eps)..(x + eps), iswDiagonalQPD L n y) =
      1 / L - (Real.sin (2 * (n : ℝ) * Real.pi * (x + eps) / L) -
        Real.sin (2 * (n : ℝ) * Real.pi * (x - eps) / L)) /
        (4 * eps * (n : ℝ) * Real.pi) := by
  have hle : x - eps ≤ x + eps := by linarith
  have hcongr :
      ∫ y in (x - eps)..(x + eps), iswDiagonalQPD L n y =
        ∫ y in (x - eps)..(x + eps),
          ((1 / L : ℝ) - (1 / L) * Real.cos ((2 * (n : ℝ) * Real.pi / L) * y)) := by
    refine intervalIntegral_eq_of_mem_Ioo hle fun y hy ↦ ?_
    rw [iswDiagonalQPD_eq_half_sub_cos hL ⟨hx0.trans_lt hy.1, hy.2.trans_le hxL⟩ n,
      show 2 * (n : ℝ) * Real.pi * y / L = (2 * (n : ℝ) * Real.pi / L) * y by ring]
    ring
  rw [hcongr]
  have hint1 : IntervalIntegrable (fun _ : ℝ ↦ (1 / L : ℝ)) volume (x - eps) (x + eps) :=
    intervalIntegrable_const
  have hint2 : IntervalIntegrable
      (fun y : ℝ ↦ (1 / L) * Real.cos ((2 * (n : ℝ) * Real.pi / L) * y))
      volume (x - eps) (x + eps) :=
    (Continuous.const_mul (Real.continuous_cos.comp (by fun_prop)) _).intervalIntegrable _ _
  have hc : 2 * (n : ℝ) * Real.pi / L ≠ 0 := by positivity
  have hcomp := intervalIntegral.integral_comp_mul_left Real.cos
    (a := x - eps) (b := x + eps) hc
  rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul, hcomp, smul_eq_mul, integral_cos]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hL0 : L ≠ 0 := hL.ne'
  have heps0 : eps ≠ 0 := heps.ne'
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  have ha1 : 2 * (n : ℝ) * Real.pi / L * (x + eps) = 2 * (n : ℝ) * Real.pi * (x + eps) / L := by
    ring
  have ha2 : 2 * (n : ℝ) * Real.pi / L * (x - eps) = 2 * (n : ℝ) * Real.pi * (x - eps) / L := by
    ring
  rw [ha1, ha2]
  field_simp [hn0, hL0, heps0, hpi0]
  ring

/-- Explicit `O(1 / (eps * n))` bound for the local spatial average of `ρ_n^qm` around `1 / L`. -/
theorem iswDiagonalQPD_localAverage_sub_classical_le {L eps x : ℝ} (hL : 0 < L)
    (heps : 0 < eps) (hx0 : 0 ≤ x - eps) (hxL : x + eps ≤ L) {n : ℕ} (hn : 1 ≤ n) :
    |(1 / (2 * eps)) * (∫ y in (x - eps)..(x + eps), iswDiagonalQPD L n y) - 1 / L| ≤
      1 / (2 * eps * (n : ℝ) * Real.pi) := by
  rw [iswDiagonalQPD_localAverage_eq hL heps hx0 hxL hn]
  have hden : 0 < 4 * eps * (n : ℝ) * Real.pi := by positivity
  have hsin :
      |Real.sin (2 * (n : ℝ) * Real.pi * (x + eps) / L) -
          Real.sin (2 * (n : ℝ) * Real.pi * (x - eps) / L)| ≤ 2 := by
    calc |Real.sin (2 * (n : ℝ) * Real.pi * (x + eps) / L) -
            Real.sin (2 * (n : ℝ) * Real.pi * (x - eps) / L)|
        ≤ |Real.sin (2 * (n : ℝ) * Real.pi * (x + eps) / L)| +
            |Real.sin (2 * (n : ℝ) * Real.pi * (x - eps) / L)| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
      _ = 2 := by norm_num
  have hdiff :
      1 / L - (Real.sin (2 * (n : ℝ) * Real.pi * (x + eps) / L) -
          Real.sin (2 * (n : ℝ) * Real.pi * (x - eps) / L)) /
          (4 * eps * (n : ℝ) * Real.pi) - 1 / L =
        -((Real.sin (2 * (n : ℝ) * Real.pi * (x + eps) / L) -
            Real.sin (2 * (n : ℝ) * Real.pi * (x - eps) / L)) /
          (4 * eps * (n : ℝ) * Real.pi)) := by ring
  rw [hdiff, abs_neg, abs_div, abs_of_pos hden]
  calc |Real.sin (2 * (n : ℝ) * Real.pi * (x + eps) / L) -
          Real.sin (2 * (n : ℝ) * Real.pi * (x - eps) / L)| / (4 * eps * (n : ℝ) * Real.pi)
      ≤ 2 / (4 * eps * (n : ℝ) * Real.pi) := div_le_div_of_nonneg_right hsin hden.le
    _ = 1 / (2 * eps * (n : ℝ) * Real.pi) := by ring

/-- As `n → ∞`, the local spatial average of `ρ_n^qm` over any fixed interval `[x - eps, x + eps]`
contained in `[0, L]` converges to `1 / L`. -/
theorem iswDiagonalQPD_localAverage_tendsto {L eps x : ℝ} (hL : 0 < L) (heps : 0 < eps)
    (hx0 : 0 ≤ x - eps) (hxL : x + eps ≤ L) :
    Tendsto
      (fun n : ℕ ↦ (1 / (2 * eps)) * (∫ y in (x - eps)..(x + eps), iswDiagonalQPD L n y))
      atTop (𝓝 (1 / L)) := by
  have hbound :
      Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 * eps * (n : ℝ) * Real.pi)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun n : ℕ ↦ (2 * eps * Real.pi) * (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
    have heq : ∀ n : ℕ, 1 / ((2 * eps * Real.pi) * (n : ℝ)) =
        (1 : ℝ) / (2 * eps * (n : ℝ) * Real.pi) := fun n ↦ by ring
    exact (tendsto_const_nhds.div_atTop hmul).congr heq
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' ?_ ?_ hbound)
  · exact Eventually.of_forall fun _ ↦ norm_nonneg _
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.norm_eq_abs]
    exact iswDiagonalQPD_localAverage_sub_classical_le hL heps hx0 hxL hn

/-- Variable-scale local averaging (Eq. (346)-(347)): if `eps n > 0`, `[x - eps n, x + eps n]`
eventually lies in `[0, L]`, and `n * eps n → ∞`, then the local average converges to `1 / L`. -/
theorem iswDiagonalQPD_localAverage_tendsto_of_scale {L x : ℝ} (hL : 0 < L) (eps : ℕ → ℝ)
    (heps_pos : ∀ᶠ n in atTop, 0 < eps n) (hx0 : ∀ᶠ n in atTop, 0 ≤ x - eps n)
    (hxL : ∀ᶠ n in atTop, x + eps n ≤ L)
    (hscale : Tendsto (fun n : ℕ ↦ (n : ℝ) * eps n) atTop atTop) :
    Tendsto
      (fun n : ℕ ↦ (1 / (2 * eps n)) * (∫ y in (x - eps n)..(x + eps n), iswDiagonalQPD L n y))
      atTop (𝓝 (1 / L)) := by
  have hbound :
      Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 * eps n * (n : ℝ) * Real.pi)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun n : ℕ ↦ (2 * Real.pi) * ((n : ℝ) * eps n)) atTop atTop :=
      hscale.const_mul_atTop (by positivity)
    have heq : ∀ n : ℕ, 1 / ((2 * Real.pi) * ((n : ℝ) * eps n)) =
        (1 : ℝ) / (2 * eps n * (n : ℝ) * Real.pi) := fun n ↦ by ring
    exact (tendsto_const_nhds.div_atTop hmul).congr heq
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' ?_ ?_ hbound)
  · exact Eventually.of_forall fun _ ↦ norm_nonneg _
  · filter_upwards [eventually_ge_atTop 1, heps_pos, hx0, hxL] with n hn h1 h2 h3
    rw [Real.norm_eq_abs]
    exact iswDiagonalQPD_localAverage_sub_classical_le hL h1 h2 h3 hn

/-! ### Section 3: Eigenenergies, Exact Fourier Coefficients, and Geometric Series -/

/-- Energy-momentum relation `E_n = p_n² / (2 m)` in Eq. (424). -/
theorem iswEnergy_eq_momentum_sq {m hbar L : ℝ} (hL : L ≠ 0) (n : ℕ) :
    iswEnergy m hbar L n = (iswMomentum hbar L n) ^ 2 / (2 * m) := by
  rw [iswEnergy_def, iswMomentum_def]
  field_simp [hL]

private lemma integral_exp_neg_I_mul_div {L : ℝ} (hL : 0 < L) {a : ℝ} (ha : a ≠ 0) :
    ∫ x in (0 : ℝ)..L,
        (1 / (L : ℂ)) * Complex.exp (-Complex.I * (((a : ℝ) * x / L : ℝ) : ℂ)) =
      (-Complex.I / (a : ℂ)) * (1 - Complex.exp (-Complex.I * (a : ℂ))) := by
  have hc : -Complex.I * ((a : ℂ) / (L : ℂ)) ≠ 0 := by
    refine mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) ?_
    exact div_ne_zero (Complex.ofReal_ne_zero.mpr ha) (Complex.ofReal_ne_zero.mpr hL.ne')
  have hrew :
      ∫ x in (0 : ℝ)..L,
          (1 / (L : ℂ)) * Complex.exp (-Complex.I * (((a : ℝ) * x / L : ℝ) : ℂ)) =
        (1 / (L : ℂ)) *
          ∫ x in (0 : ℝ)..L, Complex.exp ((-Complex.I * ((a : ℂ) / (L : ℂ))) * (x : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    congr 2
    push_cast
    ring
  rw [hrew, integral_exp_mul_complex hc]
  have hL0 : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hexp0 : Complex.exp ((-Complex.I * ((a : ℂ) / (L : ℂ))) * ((0 : ℝ) : ℂ)) = 1 := by simp
  have hexpL :
      Complex.exp ((-Complex.I * ((a : ℂ) / (L : ℂ))) * (L : ℂ)) =
        Complex.exp (-Complex.I * (a : ℂ)) := by
    congr 1
    field_simp [hL0]
  rw [hexp0, hexpL]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  field_simp [hL0, ha0, Complex.I_ne_zero]
  rw [hI]
  ring

/-- Corrected exact Fourier transform of the diagonal density `ρ_n^qm` (corresponding to Eq. (433)
under the unit-normalized sign convention in Eq. (357)). -/
theorem iswDiagonalQPD_fourierIntegral_eq {L hbar p : ℝ} (hL : 0 < L) (hhbar : 0 < hbar)
    {n : ℕ} (hn : 1 ≤ n) (hp : p ≠ 0)
    (hq_pos : dimlessQ L hbar p ≠ 2 * (n : ℝ) * Real.pi)
    (hq_neg : dimlessQ L hbar p ≠ -(2 * (n : ℝ) * Real.pi)) :
    ∫ x in (0 : ℝ)..L,
        (iswDiagonalQPD L n x : ℂ) * Complex.exp (-Complex.I * ((p * x / hbar : ℝ) : ℂ)) =
      iswDiagonalFourierTrue L hbar n p := by
  let Q : ℝ := dimlessQ L hbar p
  let A : ℝ := 2 * (n : ℝ) * Real.pi
  have hQ0 : Q ≠ 0 := by
    dsimp [Q]
    rw [dimlessQ_def]
    exact div_ne_zero (mul_ne_zero hp hL.ne') hhbar.ne'
  have hQm : Q - A ≠ 0 := sub_ne_zero.mpr hq_pos
  have hQp : Q + A ≠ 0 := fun h ↦ hq_neg (eq_neg_iff_add_eq_zero.mpr h)
  have hcongr :
      ∫ x in (0 : ℝ)..L,
          (iswDiagonalQPD L n x : ℂ) * Complex.exp (-Complex.I * ((p * x / hbar : ℝ) : ℂ)) =
        ∫ x in (0 : ℝ)..L,
          ((1 / (L : ℂ)) * Complex.exp (-Complex.I * ((Q * x / L : ℝ) : ℂ)) -
            (1 / 2 : ℂ) * ((1 / (L : ℂ)) *
              Complex.exp (-Complex.I * (((Q - A) * x / L : ℝ) : ℂ))) -
            (1 / 2 : ℂ) * ((1 / (L : ℂ)) *
              Complex.exp (-Complex.I * (((Q + A) * x / L : ℝ) : ℂ)))) := by
    refine intervalIntegral_eq_of_mem_Ioo hL.le fun x hx ↦ ?_
    rw [iswDiagonalQPD_eq_half_sub_cos hL hx n]
    have hcos :
        (Real.cos (A * x / L) : ℂ) =
          (Complex.exp (Complex.I * ((A * x / L : ℝ) : ℂ)) +
            Complex.exp (-Complex.I * ((A * x / L : ℝ) : ℂ))) / 2 := by
      rw [Complex.ofReal_cos, Complex.cos]
      push_cast
      ring_nf
    have hpx : ((p * x / hbar : ℝ) : ℂ) = ((Q * x / L : ℝ) : ℂ) := by
      dsimp [Q]
      rw [dimlessQ_def]
      push_cast
      field_simp [hL.ne', hhbar.ne']
    have hA_eq : 2 * (n : ℝ) * Real.pi * x / L = A * x / L := rfl
    have hexp_m :
        Complex.exp (-Complex.I * (((Q - A) * x / L : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((A * x / L : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * ((Q * x / L : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hexp_p :
        Complex.exp (-Complex.I * (((Q + A) * x / L : ℝ) : ℂ)) =
          Complex.exp (-Complex.I * ((A * x / L : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * ((Q * x / L : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hpx, hA_eq, hexp_m, hexp_p]
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div]
    rw [hcos]
    simp only [Complex.ofReal_mul, Complex.ofReal_div]
    ring
  have hf1 : IntervalIntegrable
      (fun x : ℝ ↦ (1 / (L : ℂ)) * Complex.exp (-Complex.I * ((Q * x / L : ℝ) : ℂ)))
      volume 0 L :=
    (Continuous.const_mul (Complex.continuous_exp.comp (by fun_prop)) _).intervalIntegrable 0 L
  have hf2 : IntervalIntegrable
      (fun x : ℝ ↦ (1 / 2 : ℂ) *
        ((1 / (L : ℂ)) * Complex.exp (-Complex.I * (((Q - A) * x / L : ℝ) : ℂ))))
      volume 0 L :=
    (Continuous.const_mul (Continuous.const_mul
      (Complex.continuous_exp.comp (by fun_prop)) _) _).intervalIntegrable 0 L
  have hf3 : IntervalIntegrable
      (fun x : ℝ ↦ (1 / 2 : ℂ) *
        ((1 / (L : ℂ)) * Complex.exp (-Complex.I * (((Q + A) * x / L : ℝ) : ℂ))))
      volume 0 L :=
    (Continuous.const_mul (Continuous.const_mul
      (Complex.continuous_exp.comp (by fun_prop)) _) _).intervalIntegrable 0 L
  have h1 := integral_exp_neg_I_mul_div hL hQ0
  have h2 :
      ∫ x in (0 : ℝ)..L,
          (1 / 2 : ℂ) * ((1 / (L : ℂ)) *
            Complex.exp (-Complex.I * (((Q - A) * x / L : ℝ) : ℂ))) =
        (1 / 2 : ℂ) * ((-Complex.I / ((Q - A : ℝ) : ℂ)) *
          (1 - Complex.exp (-Complex.I * ((Q - A : ℝ) : ℂ)))) := by
    rw [intervalIntegral.integral_const_mul, integral_exp_neg_I_mul_div hL hQm]
  have h3 :
      ∫ x in (0 : ℝ)..L,
          (1 / 2 : ℂ) * ((1 / (L : ℂ)) *
            Complex.exp (-Complex.I * (((Q + A) * x / L : ℝ) : ℂ))) =
        (1 / 2 : ℂ) * ((-Complex.I / ((Q + A : ℝ) : ℂ)) *
          (1 - Complex.exp (-Complex.I * ((Q + A : ℝ) : ℂ)))) := by
    rw [intervalIntegral.integral_const_mul, integral_exp_neg_I_mul_div hL hQp]
  rw [hcongr, intervalIntegral.integral_sub (hf1.sub hf2) hf3,
    intervalIntegral.integral_sub hf1 hf2, h1, h2, h3]
  have hexp_A : Complex.exp (-Complex.I * (A : ℂ)) = 1 := by
    dsimp [A]
    rw [show -Complex.I * ((2 * (n : ℝ) * Real.pi : ℝ) : ℂ) =
        (((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I (-n)
  have hexp_negA : Complex.exp (Complex.I * (A : ℂ)) = 1 := by
    dsimp [A]
    rw [show Complex.I * ((2 * (n : ℝ) * Real.pi : ℝ) : ℂ) =
        (((n : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I n
  have hexp_m : Complex.exp (-Complex.I * ((Q - A : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (Q : ℂ)) := by
    rw [show -Complex.I * ((Q - A : ℝ) : ℂ) = -Complex.I * (Q : ℂ) + Complex.I * (A : ℂ) by
      push_cast; ring, Complex.exp_add, hexp_negA, mul_one]
  have hexp_p : Complex.exp (-Complex.I * ((Q + A : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (Q : ℂ)) := by
    rw [show -Complex.I * ((Q + A : ℝ) : ℂ) = -Complex.I * (Q : ℂ) + -Complex.I * (A : ℂ) by
      push_cast; ring, Complex.exp_add, hexp_A, mul_one]
  rw [hexp_m, hexp_p, iswDiagonalFourierTrue_def]
  dsimp only [Q, A]
  have hQ0C : ((dimlessQ L hbar p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hQ0
  have hQmC : ((dimlessQ L hbar p - 2 * (n : ℝ) * Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hQm
  have hQpC : ((dimlessQ L hbar p + 2 * (n : ℝ) * Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hQp
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hden : 1 - (((dimlessQ L hbar p : ℝ) : ℂ) / (2 * Real.pi * (n : ℂ))) ^ 2 ≠ 0 := by
    intro hzero
    have hsq : (((dimlessQ L hbar p : ℝ) : ℂ) / (2 * Real.pi * (n : ℂ))) ^ 2 = 1 :=
      (sub_eq_zero.mp hzero).symm
    rcases sq_eq_one_iff.mp hsq with h1 | h2
    · rw [div_eq_iff (mul_ne_zero (mul_ne_zero two_ne_zero hpiC) hnC)] at h1
      exact hQmC (by push_cast; linear_combination h1)
    · rw [div_eq_iff (mul_ne_zero (mul_ne_zero two_ne_zero hpiC) hnC)] at h2
      exact hQpC (by push_cast; linear_combination h2)
  push_cast at hQmC hQpC ⊢
  rw [show 1 - (((dimlessQ L hbar p : ℝ) : ℂ) / (2 * Real.pi * (n : ℂ))) ^ 2 =
      -(((dimlessQ L hbar p : ℝ) : ℂ) - 2 * (n : ℂ) * Real.pi) *
          (((dimlessQ L hbar p : ℝ) : ℂ) + 2 * (n : ℂ) * Real.pi) /
        (4 * (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2) by
    field_simp [hnC, hpiC]
    ring]
  field_simp [hQ0C, hQmC, hQpC, hnC, hpiC]
  ring

/-- Limit of `iswDiagonalFourierTrue` as `p → 0` (`p ≠ 0`) equals `∫_0^L ρ_n^qm(x) dx = 1`. -/
theorem iswDiagonalFourierTrue_tendsto_zero {L hbar : ℝ} (hL : 0 < L) (hhbar : 0 < hbar)
    {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (iswDiagonalFourierTrue L hbar n) (𝓝[≠] (0 : ℝ)) (𝓝 (1 : ℂ)) := by
  have hQ_tend :
      Tendsto (fun p : ℝ ↦ ((dimlessQ L hbar p : ℝ) : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun p : ℝ ↦ ((dimlessQ L hbar p : ℝ) : ℂ)) := by
        simp only [dimlessQ_def]
        fun_prop
      simpa [dimlessQ_def] using
        (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with p hp
      have hp0 : p ≠ 0 := Set.mem_compl_singleton_iff.mp hp
      rw [dimlessQ_def]
      exact Complex.ofReal_ne_zero.mpr (div_ne_zero (mul_ne_zero hp0 hL.ne') hhbar.ne')
  have hd : HasDerivAt (fun z : ℂ ↦ Complex.exp (-Complex.I * z)) (-Complex.I) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (-Complex.I)).cexp
  have hslope : Tendsto (fun z : ℂ ↦ (Complex.exp (-Complex.I * z) - 1) / z)
      (𝓝[≠] (0 : ℂ)) (𝓝 (-Complex.I)) := by
    simpa [slope_def_field, div_eq_inv_mul] using hd.tendsto_slope_zero
  have hnum :
      Tendsto (fun p : ℝ ↦
        (-Complex.I / ((dimlessQ L hbar p : ℝ) : ℂ)) *
          (1 - Complex.exp (-Complex.I * ((dimlessQ L hbar p : ℝ) : ℂ))))
        (𝓝[≠] (0 : ℝ)) (𝓝 (1 : ℂ)) := by
    have hcomp := (hslope.comp hQ_tend).const_mul Complex.I
    have hI : Complex.I * (-Complex.I) = 1 := by simp [Complex.I_mul_I]
    rw [hI] at hcomp
    refine hcomp.congr fun p ↦ ?_
    dsimp only [Function.comp_def]
    ring
  have hden :
      Tendsto (fun p : ℝ ↦ 1 - (((dimlessQ L hbar p : ℝ) : ℂ) / (2 * Real.pi * (n : ℂ))) ^ 2)
        (𝓝[≠] (0 : ℝ)) (𝓝 (1 : ℂ)) := by
    have hc : Continuous
        (fun p : ℝ ↦ 1 - (((dimlessQ L hbar p : ℝ) : ℂ) / (2 * Real.pi * (n : ℂ))) ^ 2) := by
      simp only [dimlessQ_def]
      fun_prop
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simpa [dimlessQ_def, hn0] using
      (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hlim := hnum.div hden one_ne_zero
  rw [div_one] at hlim
  refine hlim.congr fun p ↦ ?_
  rw [iswDiagonalFourierTrue_def]
  dsimp only [Pi.div_apply]
  ring

/-- Literal Eq. (433) differs from the unit-normalized Fourier transform by the constant factor
`-1 / (2 π ℏ)`. -/
theorem iswDiagonalFourierPaper_eq_mul_true (L hbar : ℝ) (n : ℕ) (p : ℝ) :
    iswDiagonalFourierPaper L hbar n p =
      -(1 / (2 * Real.pi * (hbar : ℂ))) * iswDiagonalFourierTrue L hbar n p := by
  rw [iswDiagonalFourierPaper_def, iswDiagonalFourierTrue_def]
  ring

/-- As `p → 0` (`p ≠ 0`), literal Eq. (433) converges to `-1 / (2 π ℏ)` rather than `1`. -/
theorem iswDiagonalFourierPaper_tendsto_zero {L hbar : ℝ} (hL : 0 < L) (hhbar : 0 < hbar)
    {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (iswDiagonalFourierPaper L hbar n) (𝓝[≠] (0 : ℝ))
      (𝓝 (-(1 / (2 * Real.pi * (hbar : ℂ))))) := by
  have h := (iswDiagonalFourierTrue_tendsto_zero hL hhbar hn).const_mul
    (-(1 / (2 * Real.pi * (hbar : ℂ))))
  rw [mul_one] at h
  exact h.congr fun p ↦ (iswDiagonalFourierPaper_eq_mul_true L hbar n p).symm

/-- Disproof of the literal normalization in Eq. (433): its `p → 0` limit is strictly negative and
cannot equal `∫₀^L ρ_n^qm(x) dx = 1`. -/
theorem iswDiagonalFourierPaper_tendsto_zero_ne_one {L hbar : ℝ} (hL : 0 < L) (hhbar : 0 < hbar)
    {n : ℕ} (hn : 1 ≤ n) :
    ¬ Tendsto (iswDiagonalFourierPaper L hbar n) (𝓝[≠] (0 : ℝ)) (𝓝 (1 : ℂ)) := by
  intro h1
  have h0 := iswDiagonalFourierPaper_tendsto_zero hL hhbar hn
  have heq : -(1 / (2 * Real.pi * (hbar : ℂ))) = (1 : ℂ) :=
    tendsto_nhds_unique h0 h1
  have hre := congrArg Complex.re heq
  have hneg : (-(1 / (2 * Real.pi * (hbar : ℂ)))).re < 0 := by
    have hreal : (-(1 / (2 * Real.pi * (hbar : ℂ)))) =
        ((-(1 / (2 * Real.pi * hbar)) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hreal, Complex.ofReal_re]
    exact neg_lt_zero.mpr (by positivity)
  rw [hre, Complex.one_re] at hneg
  linarith

/-- Pointwise disproof of Eq. (433) at `p = π ℏ / L` against the exact Fourier integral. -/
theorem iswDiagonalFourierPaper_ne_fourierIntegral {L hbar : ℝ} (hL : 0 < L) (hhbar : 0 < hbar)
    {n : ℕ} (hn : 1 ≤ n) :
    let p : ℝ := Real.pi * hbar / L
    iswDiagonalFourierPaper L hbar n p ≠
      ∫ x in (0 : ℝ)..L,
        (iswDiagonalQPD L n x : ℂ) * Complex.exp (-Complex.I * ((p * x / hbar : ℝ) : ℂ)) := by
  intro p
  have hp : p ≠ 0 := by dsimp [p]; positivity
  have hQ : dimlessQ L hbar p = Real.pi := by
    dsimp [p]
    rw [dimlessQ_def]
    field_simp [hL.ne', hhbar.ne']
  have hq_pos : dimlessQ L hbar p ≠ 2 * (n : ℝ) * Real.pi := by
    rw [hQ]
    have h2n : (2 : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast Nat.mul_le_mul_left 2 hn
    nlinarith [Real.pi_pos]
  have hq_neg : dimlessQ L hbar p ≠ -(2 * (n : ℝ) * Real.pi) := by
    rw [hQ]
    have : 0 < Real.pi + 2 * (n : ℝ) * Real.pi := by positivity
    linarith
  rw [iswDiagonalQPD_fourierIntegral_eq hL hhbar hn hp hq_pos hq_neg,
    iswDiagonalFourierPaper_eq_mul_true]
  have htrue_ne : iswDiagonalFourierTrue L hbar n p ≠ 0 := by
    rw [iswDiagonalFourierTrue_def]
    simp only [hQ]
    have hQ0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hexp : Complex.exp (-Complex.I * (Real.pi : ℂ)) = -1 := by
      rw [mul_comm, mul_neg, Complex.exp_neg_pi_mul_I]
    have h1m : (1 : ℂ) - Complex.exp (-Complex.I * (Real.pi : ℂ)) ≠ 0 := by
      rw [hexp]
      norm_num
    have hden : 1 - ((Real.pi : ℂ) / (2 * Real.pi * (n : ℂ))) ^ 2 ≠ 0 := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hreal : 1 - ((Real.pi : ℂ) / (2 * Real.pi * (n : ℂ))) ^ 2 =
          ((1 - (1 / (2 * (n : ℝ))) ^ 2 : ℝ) : ℂ) := by
        push_cast
        have hpiC : (Real.pi : ℂ) ≠ 0 := hQ0
        field_simp [hpiC]
      rw [hreal]
      refine Complex.ofReal_ne_zero.mpr ?_
      have hhalf : (1 / (2 * (n : ℝ))) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        gcongr
        linarith
      nlinarith
    exact mul_ne_zero (div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hQ0)
      (div_ne_zero h1m hden)
  intro heq
  have hfac : -(1 / (2 * Real.pi * (hbar : ℂ))) = 1 := by
    apply mul_right_cancel₀ htrue_ne
    simpa [one_mul] using heq
  have hre := congrArg Complex.re hfac
  have hneg : (-(1 / (2 * Real.pi * (hbar : ℂ)))).re < 0 := by
    have hreal : (-(1 / (2 * Real.pi * (hbar : ℂ)))) =
        ((-(1 / (2 * Real.pi * hbar)) : ℝ) : ℂ) := by push_cast; ring
    rw [hreal, Complex.ofReal_re]
    exact neg_lt_zero.mpr (by positivity)
  rw [hre, Complex.one_re] at hneg
  linarith

/-- Geometric-series expansion of `iswDiagonalFourierTrue` inside the classically accessible
momentum window `|p| < 2 * iswMomentum hbar L n` (Section 3, line 436). -/
theorem iswDiagonalFourierTrue_hasSum_geom {L hbar p : ℝ} (hL : 0 < L) (hhbar : 0 < hbar)
    {n : ℕ} (hn : 1 ≤ n) (hp : |p| < 2 * iswMomentum hbar L n) :
    HasSum
      (fun k : ℕ ↦
        (-Complex.I / ((dimlessQ L hbar p : ℝ) : ℂ)) *
          (1 - Complex.exp (-Complex.I * ((dimlessQ L hbar p : ℝ) : ℂ))) *
          (((dimlessQ L hbar p : ℝ) : ℂ) / (2 * Real.pi * (n : ℂ))) ^ (2 * k))
      (iswDiagonalFourierTrue L hbar n p) := by
  let Q : ℝ := dimlessQ L hbar p
  let r : ℂ := ((Q : ℂ) / (2 * Real.pi * (n : ℂ))) ^ 2
  have hnorm : ‖r‖ < 1 := by
    have hr_real : r = (((Q / (2 * Real.pi * (n : ℝ))) ^ 2 : ℝ) : ℂ) := by
      dsimp [r]
      push_cast
      ring
    rw [hr_real, Complex.norm_real, Real.norm_eq_abs, abs_sq]
    have hQ_lt : |Q| < 2 * (n : ℝ) * Real.pi := by
      rw [iswMomentum_def] at hp
      dsimp [Q]
      rw [dimlessQ_def]
      rw [abs_div, abs_mul, abs_of_pos hL, abs_of_pos hhbar]
      rw [div_lt_iff₀ hhbar]
      calc |p| * L < (2 * ((n : ℝ) * Real.pi * hbar / L)) * L := by gcongr
        _ = 2 * (n : ℝ) * Real.pi * hbar := by field_simp [hL.ne']
    have hden_pos : 0 < 2 * Real.pi * (n : ℝ) := by positivity
    have hlt1 : |Q / (2 * Real.pi * (n : ℝ))| < 1 := by
      rw [abs_div, abs_of_pos hden_pos, div_lt_one hden_pos]
      linarith
    have hnn : 0 ≤ |Q / (2 * Real.pi * (n : ℝ))| := abs_nonneg _
    rw [← sq_abs (Q / (2 * Real.pi * (n : ℝ)))]
    nlinarith
  have hgeom := (hasSum_geometric_of_norm_lt_one hnorm).mul_left
    ((-Complex.I / (Q : ℂ)) * (1 - Complex.exp (-Complex.I * (Q : ℂ))))
  have hsum :
      ((-Complex.I / (Q : ℂ)) * (1 - Complex.exp (-Complex.I * (Q : ℂ)))) * (1 - r)⁻¹ =
        iswDiagonalFourierTrue L hbar n p := by
    rw [iswDiagonalFourierTrue_def]
    dsimp [Q, r]
    ring
  rw [hsum] at hgeom
  refine hgeom.congr_fun fun k ↦ ?_
  dsimp [Q, r]
  rw [← pow_mul]

/-! ### Section 3: Truncated Inverse Fourier Transform and Classical Limit of `ρ_n^a(x)` -/

private lemma integral_symm_mul_sinc {a A : ℝ} :
    ∫ Q in (-A)..A, a * Real.sinc (Q * a) = 2 * Real.sineIntegral (A * a) := by
  by_cases ha : a = 0
  · subst ha
    simp [Real.sineIntegral_zero]
  · have hcomp := intervalIntegral.integral_comp_mul_left Real.sinc (a := -A) (b := A) ha
    have hrew :
        ∫ Q in (-A)..A, a * Real.sinc (Q * a) =
          a * ∫ Q in (-A)..A, Real.sinc (a * Q) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun Q _ ↦ by rw [mul_comm Q a]
    rw [hrew, hcomp, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ha, one_mul, mul_neg]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (Real.continuous_sinc.intervalIntegrable (μ := volume) (-(a * A)) 0)
      (Real.continuous_sinc.intervalIntegrable (μ := volume) 0 (a * A))
    rw [← hsplit, intervalIntegral.integral_symm 0 (-(a * A)), ← Real.sineIntegral_def,
      ← Real.sineIntegral_def, Real.sineIntegral_neg, mul_comm A a]
    ring

private lemma odd_intervalIntegral_eq_zero {f : ℝ → ℝ} (A : ℝ) (hodd : ∀ Q : ℝ, f (-Q) = -f Q) :
    ∫ Q in (-A)..A, f Q = 0 := by
  have hcomp := intervalIntegral.integral_comp_neg f (a := -A) (b := A)
  simp only [neg_neg] at hcomp
  have hneg : ∫ Q in (-A)..A, f (-Q) = - ∫ Q in (-A)..A, f Q := by
    have heq : (fun Q : ℝ ↦ f (-Q)) = fun Q ↦ -f Q := funext hodd
    rw [heq, intervalIntegral.integral_neg]
  rw [hneg] at hcomp
  linarith

/-- Real `Q`-space integral representation of the asymptotic diagonal density `ρ_n^a(x)` (Eq.
(440)). -/
theorem iswDiagonalAsymp_eq_realFourierIntegral (L : ℝ) (n : ℕ) (x : ℝ) :
    iswDiagonalAsymp L n x =
      (1 / (2 * Real.pi * L)) *
        ∫ Q in (-(2 * (n : ℝ) * Real.pi))..(2 * (n : ℝ) * Real.pi),
          (Real.sin (Q * (x / L)) + Real.sin (Q * (1 - x / L))) / Q := by
  let A : ℝ := 2 * (n : ℝ) * Real.pi
  let u : ℝ := x / L
  let v : ℝ := 1 - x / L
  have hcongr :
      ∫ Q in (-A)..A, (Real.sin (Q * u) + Real.sin (Q * v)) / Q =
        ∫ Q in (-A)..A, (u * Real.sinc (Q * u) + v * Real.sinc (Q * v)) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with Q hQ _
    have hQ0 : Q ≠ 0 := by simpa using hQ
    have h1 : u * Real.sinc (Q * u) = Real.sin (Q * u) / Q := by
      by_cases hu : u = 0
      · rw [hu]; simp
      · rw [Real.sinc_of_ne_zero (mul_ne_zero hQ0 hu)]
        field_simp [hQ0, hu]
    have h2 : v * Real.sinc (Q * v) = Real.sin (Q * v) / Q := by
      by_cases hv : v = 0
      · rw [hv]; simp
      · rw [Real.sinc_of_ne_zero (mul_ne_zero hQ0 hv)]
        field_simp [hQ0, hv]
    rw [h1, h2, add_div]
  have hint_u : IntervalIntegrable (fun Q : ℝ ↦ u * Real.sinc (Q * u)) volume (-A) A :=
    (Continuous.const_mul (Real.continuous_sinc.comp (by fun_prop)) _).intervalIntegrable _ _
  have hint_v : IntervalIntegrable (fun Q : ℝ ↦ v * Real.sinc (Q * v)) volume (-A) A :=
    (Continuous.const_mul (Real.continuous_sinc.comp (by fun_prop)) _).intervalIntegrable _ _
  rw [hcongr, intervalIntegral.integral_add hint_u hint_v, integral_symm_mul_sinc,
    integral_symm_mul_sinc, iswDiagonalAsymp_def]
  dsimp [A, u, v]
  rw [show 2 * (n : ℝ) * Real.pi * (x / L) = 2 * (n : ℝ) * Real.pi * (x / L) by rfl]
  ring

/-- Complex truncated inverse Fourier transform of the `k = 0` leading geometric-series term over
`[-2 p_n, 2 p_n]` equals the asymptotic density `ρ_n^a(x)` (Eq. (438)-(440)). -/
theorem iswDiagonalAsymp_eq_truncatedInverseFourier {L hbar : ℝ} (hL : 0 < L)
    (hhbar : 0 < hbar) (n : ℕ) (x : ℝ) :
    (iswDiagonalAsymp L n x : ℂ) =
      (1 / (2 * Real.pi * (hbar : ℂ))) *
        ∫ p in (-2 * iswMomentum hbar L n)..(2 * iswMomentum hbar L n),
          ((-Complex.I / ((dimlessQ L hbar p : ℝ) : ℂ)) *
            (1 - Complex.exp (-Complex.I * ((dimlessQ L hbar p : ℝ) : ℂ)))) *
            Complex.exp (Complex.I * ((p * x / hbar : ℝ) : ℂ)) := by
  let A : ℝ := 2 * (n : ℝ) * Real.pi
  let u : ℝ := x / L
  let v : ℝ := 1 - x / L
  let c : ℝ := L / hbar
  have hc : c ≠ 0 := by dsimp [c]; positivity
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun Q : ℝ ↦
      ((-Complex.I / (Q : ℂ)) * (1 - Complex.exp (-Complex.I * (Q : ℂ)))) *
        Complex.exp (Complex.I * ((Q * u : ℝ) : ℂ)))
    (a := -2 * iswMomentum hbar L n) (b := 2 * iswMomentum hbar L n) hc
  have hrew :
      ∫ p in (-2 * iswMomentum hbar L n)..(2 * iswMomentum hbar L n),
          ((-Complex.I / ((dimlessQ L hbar p : ℝ) : ℂ)) *
            (1 - Complex.exp (-Complex.I * ((dimlessQ L hbar p : ℝ) : ℂ)))) *
            Complex.exp (Complex.I * ((p * x / hbar : ℝ) : ℂ)) =
        ∫ p in (-2 * iswMomentum hbar L n)..(2 * iswMomentum hbar L n),
          ((-Complex.I / ((c * p : ℝ) : ℂ)) *
            (1 - Complex.exp (-Complex.I * ((c * p : ℝ) : ℂ)))) *
            Complex.exp (Complex.I * ((c * p * u : ℝ) : ℂ)) := by
    refine intervalIntegral.integral_congr fun p _ ↦ ?_
    have hQ : dimlessQ L hbar p = c * p := by
      dsimp [c]
      rw [dimlessQ_def]
      ring
    have hpx : p * x / hbar = c * p * u := by
      dsimp [c, u]
      field_simp [hL.ne', hhbar.ne']
    rw [hQ, hpx]
  have hb1 : c * (-2 * iswMomentum hbar L n) = -A := by
    dsimp [c, A]
    rw [iswMomentum_def]
    field_simp [hL.ne', hhbar.ne']
  have hb2 : c * (2 * iswMomentum hbar L n) = A := by
    dsimp [c, A]
    rw [iswMomentum_def]
    field_simp [hL.ne', hhbar.ne']
  rw [hrew, hcomp, hb1, hb2, Complex.real_smul]
  let reF : ℝ → ℝ := fun Q ↦ (Real.sin (Q * u) + Real.sin (Q * v)) / Q
  let imF : ℝ → ℝ := fun Q ↦ -(Real.cos (Q * u) - Real.cos (Q * v)) / Q
  have hcongr_Q :
      ∫ Q in (-A)..A,
          ((-Complex.I / (Q : ℂ)) * (1 - Complex.exp (-Complex.I * (Q : ℂ)))) *
            Complex.exp (Complex.I * ((Q * u : ℝ) : ℂ)) =
        ∫ Q in (-A)..A, ((reF Q : ℂ) + Complex.I * (imF Q : ℂ)) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with Q hQ _
    have hQ0 : Q ≠ 0 := by simpa using hQ
    have hQ0C : (Q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hQ0
    have he1 : Complex.exp (Complex.I * ((Q * u : ℝ) : ℂ)) =
        (Real.cos (Q * u) : ℂ) + Complex.I * (Real.sin (Q * u) : ℂ) := by
      simpa [mul_comm] using Complex.exp_mul_I (Q * u)
    have he2 : Complex.exp (-Complex.I * (Q : ℂ)) *
        Complex.exp (Complex.I * ((Q * u : ℝ) : ℂ)) =
        (Real.cos (Q * v) : ℂ) - Complex.I * (Real.sin (Q * v) : ℂ) := by
      rw [← Complex.exp_add]
      have harg : -Complex.I * (Q : ℂ) + Complex.I * ((Q * u : ℝ) : ℂ) =
          (((-(Q * v) : ℝ) : ℂ) * Complex.I) := by
        dsimp [u, v]
        push_cast
        ring
      rw [harg, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
      push_cast
      ring
    dsimp [reF, imF]
    have hmul : ((-Complex.I / (Q : ℂ)) * (1 - Complex.exp (-Complex.I * (Q : ℂ)))) *
        Complex.exp (Complex.I * ((Q * u : ℝ) : ℂ)) =
        (-Complex.I / (Q : ℂ)) * (Complex.exp (Complex.I * ((Q * u : ℝ) : ℂ)) -
          Complex.exp (-Complex.I * (Q : ℂ)) * Complex.exp (Complex.I * ((Q * u : ℝ) : ℂ))) := by
      ring
    rw [hmul, he2, he1]
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_neg,
      Complex.ofReal_div]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    field_simp [hQ0C]
    ring_nf
    rw [hI]
    ring
  have hint_re : IntervalIntegrable reF volume (-A) A := by
    have hcont : Continuous (fun Q : ℝ ↦ u * Real.sinc (Q * u) + v * Real.sinc (Q * v)) :=
      (continuous_const.mul (Real.continuous_sinc.comp (by fun_prop))).add
        (continuous_const.mul (Real.continuous_sinc.comp (by fun_prop)))
    refine (hcont.intervalIntegrable (-A) A).congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with Q hQ
    have hQ0 : Q ≠ 0 := by simpa using hQ
    dsimp [reF]
    have h1 : u * Real.sinc (Q * u) = Real.sin (Q * u) / Q := by
      by_cases hu : u = 0
      · rw [hu]; simp
      · rw [Real.sinc_of_ne_zero (mul_ne_zero hQ0 hu)]
        field_simp [hQ0, hu]
    have h2 : v * Real.sinc (Q * v) = Real.sin (Q * v) / Q := by
      by_cases hv : v = 0
      · rw [hv]; simp
      · rw [Real.sinc_of_ne_zero (mul_ne_zero hQ0 hv)]
        field_simp [hQ0, hv]
    rw [h1, h2, add_div]
  have hint_im : IntervalIntegrable imF volume (-A) A := by
    have hbase := (Real.intervalIntegrable_cos_mul_sub_cos_mul_div u v (-A) A).neg
    have heq : (-fun t : ℝ ↦ (Real.cos (u * t) - Real.cos (v * t)) / t) = imF := by
      funext Q
      dsimp [imF]
      rw [mul_comm u Q, mul_comm v Q]
      ring
    rwa [← heq]
  have hodd : ∀ Q : ℝ, imF (-Q) = -imF Q := fun Q ↦ by
    dsimp [imF]
    simp only [neg_mul, Real.cos_neg]
    ring
  have hint_reC : IntervalIntegrable (fun Q : ℝ ↦ (reF Q : ℂ)) volume (-A) A :=
    intervalIntegrable_iff.2 <| Complex.ofRealCLM.integrable_comp hint_re.def'
  have hint_imC : IntervalIntegrable (fun Q : ℝ ↦ (imF Q : ℂ)) volume (-A) A :=
    intervalIntegrable_iff.2 <| Complex.ofRealCLM.integrable_comp hint_im.def'
  rw [hcongr_Q, intervalIntegral.integral_add hint_reC (hint_imC.const_mul Complex.I),
    intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, odd_intervalIntegral_eq_zero A hodd,
    Complex.ofReal_zero, mul_zero, add_zero, iswDiagonalAsymp_eq_realFourierIntegral L n x]
  have hJ :
      (∫ Q in (-(2 * (n : ℝ) * Real.pi))..(2 * (n : ℝ) * Real.pi),
          (Real.sin (Q * (x / L)) + Real.sin (Q * (1 - x / L))) / Q) =
        ∫ Q in (-A)..A, reF Q := by
    dsimp [A, u, v, reF]
  rw [hJ]
  set J : ℝ := ∫ Q in (-A)..A, reF Q
  dsimp [c]
  push_cast
  have hL0C : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hbarC : (hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hhbar.ne'
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hL0C, hbarC, hpiC]

/-- Explicit `O(1 / n)` convergence rate of `ρ_n^a(x)` toward `1 / L` on `(0, L)`. -/
theorem abs_iswDiagonalAsymp_sub_classical_le {L x : ℝ} (hL : 0 < L)
    (hx : x ∈ Set.Ioo 0 L) {n : ℕ} (hn : 1 ≤ n) :
    |iswDiagonalAsymp L n x - 1 / L| ≤ L / ((n : ℝ) * Real.pi ^ 2 * x * (L - x)) := by
  have hx0 : 0 < x := hx.1
  have hxL : 0 < L - x := sub_pos.mpr hx.2
  have hn_pos : 0 < (n : ℝ) := by positivity
  have hy1 : 0 < 2 * (n : ℝ) * Real.pi * (1 - x / L) := by
    have : 0 < 1 - x / L := by rw [sub_pos, div_lt_one hL]; exact hx.2
    positivity
  have hy2 : 0 < 2 * (n : ℝ) * Real.pi * (x / L) := by positivity
  have hb1 : |Real.sineIntegral (2 * (n : ℝ) * Real.pi * (1 - x / L)) - Real.pi / 2| ≤
      2 / (2 * (n : ℝ) * Real.pi * (1 - x / L)) :=
    Real.abs_sineIntegral_sub_pi_div_two_le hy1
  have hb2 : |Real.sineIntegral (2 * (n : ℝ) * Real.pi * (x / L)) - Real.pi / 2| ≤
      2 / (2 * (n : ℝ) * Real.pi * (x / L)) :=
    Real.abs_sineIntegral_sub_pi_div_two_le hy2
  rw [iswDiagonalAsymp_def]
  have hdiff :
      (1 / (L * Real.pi)) *
          (Real.sineIntegral (2 * (n : ℝ) * Real.pi * (1 - x / L)) +
            Real.sineIntegral (2 * (n : ℝ) * Real.pi * (x / L))) - 1 / L =
        (1 / (L * Real.pi)) *
          ((Real.sineIntegral (2 * (n : ℝ) * Real.pi * (1 - x / L)) - Real.pi / 2) +
            (Real.sineIntegral (2 * (n : ℝ) * Real.pi * (x / L)) - Real.pi / 2)) := by
    field_simp [hL.ne', Real.pi_ne_zero]
    ring
  rw [hdiff, abs_mul, abs_of_pos (by positivity : 0 < 1 / (L * Real.pi))]
  calc (1 / (L * Real.pi)) *
        |(Real.sineIntegral (2 * (n : ℝ) * Real.pi * (1 - x / L)) - Real.pi / 2) +
          (Real.sineIntegral (2 * (n : ℝ) * Real.pi * (x / L)) - Real.pi / 2)|
      ≤ (1 / (L * Real.pi)) *
          (|Real.sineIntegral (2 * (n : ℝ) * Real.pi * (1 - x / L)) - Real.pi / 2| +
            |Real.sineIntegral (2 * (n : ℝ) * Real.pi * (x / L)) - Real.pi / 2|) := by
        gcongr
        exact abs_add_le _ _
    _ ≤ (1 / (L * Real.pi)) *
          (2 / (2 * (n : ℝ) * Real.pi * (1 - x / L)) +
            2 / (2 * (n : ℝ) * Real.pi * (x / L))) := by
        gcongr
    _ = L / ((n : ℝ) * Real.pi ^ 2 * x * (L - x)) := by
        have h1x : 1 - x / L = (L - x) / L := by field_simp [hL.ne']
        rw [h1x]
        field_simp [hL.ne', Real.pi_ne_zero, hn_pos.ne', hx0.ne', hxL.ne']
        ring

/-- For `x ∈ (0, L)`, `iswDiagonalAsymp L n x` converges to `1 / L` as `n → ∞` (Eq. (449)). -/
theorem tendsto_iswDiagonalAsymp {L x : ℝ} (hL : 0 < L) (hx : x ∈ Set.Ioo 0 L) :
    Tendsto (fun n : ℕ ↦ iswDiagonalAsymp L n x) atTop (𝓝 (1 / L)) := by
  have h1 : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) * Real.pi * (1 - x / L)) atTop atTop := by
    have hpos : 0 < 2 * Real.pi * (1 - x / L) := by
      have : 0 < 1 - x / L := by rw [sub_pos, div_lt_one hL]; exact hx.2
      positivity
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      tendsto_natCast_atTop_atTop.const_mul_atTop hpos
  have h2 : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) * Real.pi * (x / L)) atTop atTop := by
    have hpos : 0 < 2 * Real.pi * (x / L) := by have := hx.1; positivity
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      tendsto_natCast_atTop_atTop.const_mul_atTop hpos
  have hlim := ((Real.tendsto_sineIntegral_atTop.comp h1).add
    (Real.tendsto_sineIntegral_atTop.comp h2)).const_mul (1 / (L * Real.pi))
  have hval : (1 / (L * Real.pi)) * (Real.pi / 2 + Real.pi / 2) = 1 / L := by
    field_simp [hL.ne', Real.pi_ne_zero]
    ring
  rw [hval] at hlim
  exact hlim.congr fun n ↦ (iswDiagonalAsymp_def L n x).symm

/-- Outside the closed well `[0, L]`, `iswDiagonalAsymp L n x` converges to `0` as `n → ∞`. -/
theorem tendsto_iswDiagonalAsymp_of_not_mem_Icc {L x : ℝ} (hL : 0 < L)
    (hx : x < 0 ∨ L < x) :
    Tendsto (fun n : ℕ ↦ iswDiagonalAsymp L n x) atTop (𝓝 0) := by
  rcases hx with hx0 | hxL
  · have h1 : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) * Real.pi * (1 - x / L)) atTop atTop := by
      have hpos : 0 < 2 * Real.pi * (1 - x / L) := by
        have : 1 < 1 - x / L := by linarith [div_neg_of_neg_of_pos hx0 hL]
        positivity
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        tendsto_natCast_atTop_atTop.const_mul_atTop hpos
    have h2 : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) * Real.pi * (x / L)) atTop atBot := by
      have hneg : 2 * Real.pi * (x / L) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) (div_neg_of_neg_of_pos hx0 hL)
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg hneg
    have hlim := ((Real.tendsto_sineIntegral_atTop.comp h1).add
      (Real.tendsto_sineIntegral_atBot.comp h2)).const_mul (1 / (L * Real.pi))
    have hval : (1 / (L * Real.pi)) * (Real.pi / 2 + -(Real.pi / 2)) = 0 := by ring
    rw [hval] at hlim
    exact hlim.congr fun n ↦ (iswDiagonalAsymp_def L n x).symm
  · have h1 : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) * Real.pi * (1 - x / L)) atTop atBot := by
      have hneg : 2 * Real.pi * (1 - x / L) < 0 := by
        have : 1 - x / L < 0 := by rw [sub_neg, one_lt_div hL]; exact hxL
        exact mul_neg_of_pos_of_neg (by positivity) this
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg hneg
    have h2 : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) * Real.pi * (x / L)) atTop atTop := by
      have hx0 : 0 < x := hL.trans hxL
      have hpos : 0 < 2 * Real.pi * (x / L) := by positivity
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        tendsto_natCast_atTop_atTop.const_mul_atTop hpos
    have hlim := ((Real.tendsto_sineIntegral_atBot.comp h1).add
      (Real.tendsto_sineIntegral_atTop.comp h2)).const_mul (1 / (L * Real.pi))
    have hval : (1 / (L * Real.pi)) * (-(Real.pi / 2) + Real.pi / 2) = 0 := by ring
    rw [hval] at hlim
    exact hlim.congr fun n ↦ (iswDiagonalAsymp_def L n x).symm

/-- At the well boundaries `x = 0` and `x = L`, `iswDiagonalAsymp L n x` converges to the Gibbs
half-height `1 / (2 * L)`. -/
theorem tendsto_iswDiagonalAsymp_boundary {L x : ℝ} (hL : 0 < L) (hx : x = 0 ∨ x = L) :
    Tendsto (fun n : ℕ ↦ iswDiagonalAsymp L n x) atTop (𝓝 (1 / (2 * L))) := by
  have h2pi : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) * Real.pi) atTop atTop := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < 2 * Real.pi)
  have hlim := (Real.tendsto_sineIntegral_atTop.comp h2pi).const_mul (1 / (L * Real.pi))
  have hval : (1 / (L * Real.pi)) * (Real.pi / 2) = 1 / (2 * L) := by
    field_simp [hL.ne', Real.pi_ne_zero]
  rw [hval] at hlim
  refine hlim.congr fun n ↦ ?_
  rw [iswDiagonalAsymp_def]
  rcases hx with rfl | rfl
  · simp [Real.sineIntegral_zero]
  · simp [div_self hL.ne', Real.sineIntegral_zero]

/-- Everywhere away from the well walls `{0, L}`, `iswDiagonalAsymp L n x` converges pointwise to
`classicalDensity L x` (Eq. (449)). -/
theorem tendsto_iswDiagonalAsymp_classicalDensity {L x : ℝ} (hL : 0 < L)
    (hx0 : x ≠ 0) (hxL : x ≠ L) :
    Tendsto (fun n : ℕ ↦ iswDiagonalAsymp L n x) atTop (𝓝 (classicalDensity L x)) := by
  rcases lt_or_gt_of_ne hx0 with hx_neg | hx_pos
  · rw [classicalDensity_def, mul_assoc, heaviside_box_eq_zero_of_le (Or.inl hx_neg.le), mul_zero]
    exact tendsto_iswDiagonalAsymp_of_not_mem_Icc hL (Or.inl hx_neg)
  · rcases lt_or_gt_of_ne hxL with hx_in | hx_out
    · rw [classicalDensity_of_mem_Ioo hx_pos hx_in]
      exact tendsto_iswDiagonalAsymp hL ⟨hx_pos, hx_in⟩
    · rw [classicalDensity_def, mul_assoc, heaviside_box_eq_zero_of_le (Or.inr hx_out.le),
        mul_zero]
      exact tendsto_iswDiagonalAsymp_of_not_mem_Icc hL (Or.inr hx_out)

end Papers.arxiv_2605_16518
