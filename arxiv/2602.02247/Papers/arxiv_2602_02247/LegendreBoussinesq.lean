module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Koellermeier, "A new Energy Equation
   Derivation for the Shallow Water Linearized Moment Equations", arXiv:2602.02247,
   https://arxiv.org/abs/2602.02247. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_02247.Defs
public import Mathlib.RingTheory.Polynomial.ShiftedLegendre

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Shallow Water Energy Conservation, Shifted Legendre Basis, and Boussinesq Formula

Energy conservation for the 1D Shallow Water Equations (SWE), unit-interval `[0, 1]` shifted
Legendre orthogonality and bridge to `Polynomial.shiftedLegendre`, depth-averaging and the
Boussinesq momentum correction coefficient formula for polynomial velocity expansions,
counterexamples to the literal unreduced displays in the source preprint, and the `N = 0` reduction
of SWLME and `swmeCoeffA` to SWE, formalized under standard Lean axioms.

## Main declarations

* SWE energy conservation: `swe_energy_conservation`.
* Unit-interval shifted Legendre basis and orthogonality: `shiftedLegendreUnit_zero`,
  `shiftedLegendreUnit_one`, `shiftedLegendreUnit_eval_one`,
  `shiftedLegendreUnit_eq_shiftedLegendre`, `shiftedJacobiNormSq_one_one`,
  `integral_shiftedLegendreUnit_mul_eq_zero`, `integral_shiftedLegendreUnit_sq`,
  `integral_shiftedLegendreUnit_eq_zero`.
* Depth-averaging and Boussinesq coefficient formula: `integral_momentVelocityProfile_eq`,
  `boussinesqCoeff_momentVelocityProfile`, `boussinesqCoeff_momentVelocityProfile_eq_relative`.
* Source discrepancy counterexamples: `boussinesq_upper_limit_counterexample`,
  `moment_expansion_zero_index_counterexample`.
* SWE reduction at `N = 0`: `isSWESolution_iff_swlme_zero`, `sweEnergy_eq_swlmeTotalEnergy_zero`,
  `sweEnergyFlux_eq_swlmeEnergyFlux_zero`, `swmeCoeffA_zero_left`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_02247

/-! ### 1D Shallow Water Equations Energy Conservation -/

section SWEEnergyConservation

/-- Classical solutions of the 1D Shallow Water Equations satisfy space-time partial
differentiability of total mechanical energy and energy flux together with the local energy
conservation law `∂_t e + ∂_x f = 0`. -/
theorem swe_energy_conservation {g : ℝ} {b : ℝ → ℝ} {I Ω : Set ℝ} {h u_m : ℝ × ℝ → ℝ}
    (hSol : IsSWESolution g b I Ω h u_m) {t x : ℝ} (ht : t ∈ I) (hx : x ∈ Ω) :
    DiffTAt (sweEnergy g b h u_m) (t, x) ∧ DiffXAt (sweEnergyFlux g b h u_m) (t, x) ∧
      dt (sweEnergy g b h u_m) (t, x) + dx (sweEnergyFlux g b h u_m) (t, x) = 0 := by
  obtain ⟨hReg, hPDE⟩ := (isSWESolution_def g b I Ω h u_m).mp hSol
  obtain ⟨ht_h, hx_h, ht_u, hx_u, hx_b⟩ := (isSWERegular_def b I Ω h u_m).mp hReg t ht x hx
  obtain ⟨hCont, hMom⟩ := hPDE t ht x hx
  set q : ℝ × ℝ := (t, x)
  have hDiffE : DiffTAt (sweEnergy g b h u_m) q := by
    rw [diffTAt_congr (sweEnergy_def g b h u_m)]
    exact diffTAt_add
      (diffTAt_add (diffTAt_div_const (diffTAt_mul ht_h (diffTAt_sq ht_u)) 2)
        (diffTAt_div_const (diffTAt_const_mul g (diffTAt_sq ht_h)) 2))
      (diffTAt_mul (diffTAt_const_mul g ht_h) (diffTAt_snd b q))
  have hDiffF : DiffXAt (sweEnergyFlux g b h u_m) q := by
    rw [diffXAt_congr (sweEnergyFlux_def g b h u_m)]
    exact diffXAt_add (diffXAt_div_const (diffXAt_mul hx_h (diffXAt_cube hx_u)) 2)
      (diffXAt_mul (diffXAt_mul (diffXAt_const_mul g hx_h) hx_u)
        (diffXAt_add hx_h (diffXAt_snd hx_b)))
  refine ⟨hDiffE, hDiffF, ?_⟩
  have hCont' : dt h q + (dx h q * u_m q + h q * dx u_m q) = 0 := by
    rwa [dx_mul hx_h hx_u] at hCont
  have hMom' : (dt h q * u_m q + h q * dt u_m q) +
      ((dx h q * u_m q ^ 2 + h q * (2 * u_m q * dx u_m q)) +
        g * (2 * h q * dx h q) / 2) = -g * h q * deriv b x := by
    rwa [dt_mul ht_h ht_u, dx_add (diffXAt_mul hx_h (diffXAt_sq hx_u))
      (diffXAt_div_const (diffXAt_const_mul g (diffXAt_sq hx_h)) 2),
      dx_mul hx_h (diffXAt_sq hx_u), dx_sq hx_u,
      dx_div_const _ 2, dx_const_mul g _, dx_sq hx_h] at hMom
  have hdtE : dt (sweEnergy g b h u_m) q =
      (dt h q * u_m q ^ 2 + h q * (2 * u_m q * dt u_m q)) / 2 +
        g * (2 * h q * dt h q) / 2 +
        (g * dt h q * b x + g * h q * 0) := by
    rw [dt_congr (sweEnergy_def g b h u_m),
      dt_add (diffTAt_add (diffTAt_div_const (diffTAt_mul ht_h (diffTAt_sq ht_u)) 2)
        (diffTAt_div_const (diffTAt_const_mul g (diffTAt_sq ht_h)) 2))
        (diffTAt_mul (diffTAt_const_mul g ht_h) (diffTAt_snd b q)),
      dt_add (diffTAt_div_const (diffTAt_mul ht_h (diffTAt_sq ht_u)) 2)
        (diffTAt_div_const (diffTAt_const_mul g (diffTAt_sq ht_h)) 2),
      dt_div_const _ 2, dt_mul ht_h (diffTAt_sq ht_u), dt_sq ht_u,
      dt_div_const _ 2, dt_const_mul g _, dt_sq ht_h,
      dt_mul (diffTAt_const_mul g ht_h) (diffTAt_snd b q), dt_const_mul g h q, dt_snd b q]
  have hdxF : dx (sweEnergyFlux g b h u_m) q =
      (dx h q * u_m q ^ 3 + h q * (3 * u_m q ^ 2 * dx u_m q)) / 2 +
        ((g * dx h q * u_m q + g * h q * dx u_m q) * (h q + b x) +
          g * h q * u_m q * (dx h q + deriv b x)) := by
    rw [dx_congr (sweEnergyFlux_def g b h u_m),
      dx_add (diffXAt_div_const (diffXAt_mul hx_h (diffXAt_cube hx_u)) 2)
        (diffXAt_mul (diffXAt_mul (diffXAt_const_mul g hx_h) hx_u)
          (diffXAt_add hx_h (diffXAt_snd hx_b))),
      dx_div_const _ 2, dx_mul hx_h (diffXAt_cube hx_u), dx_cube hx_u,
      dx_mul (diffXAt_mul (diffXAt_const_mul g hx_h) hx_u)
        (diffXAt_add hx_h (diffXAt_snd hx_b)),
      dx_mul (diffXAt_const_mul g hx_h) hx_u, dx_const_mul g h q,
      dx_add hx_h (diffXAt_snd hx_b), dx_snd b q]
  rw [hdtE, hdxF]
  linear_combination u_m q * hMom' + (g * (h q + b x) - u_m q ^ 2 / 2) * hCont'

end SWEEnergyConservation

/-! ### Shifted Legendre Polynomials on `[0, 1]` and Orthogonality -/

section ShiftedLegendreBasis

/-- Zeroth shifted Legendre polynomial on `[0, 1]`: `φ_0(ζ) = 1`. -/
theorem shiftedLegendreUnit_zero (ζ : ℝ) : shiftedLegendreUnit 0 ζ = 1 := by
  rw [shiftedLegendreUnit_def, Polynomial.shiftedJacobiPoly_zero, Polynomial.eval_one]

/-- First shifted Legendre polynomial on `[0, 1]`: `φ_1(ζ) = 2ζ - 1`. -/
theorem shiftedLegendreUnit_one (ζ : ℝ) : shiftedLegendreUnit 1 ζ = 2 * ζ - 1 := by
  rw [shiftedLegendreUnit_def, Polynomial.shiftedJacobiPoly_def, Polynomial.jacobiPoly_one]
  simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one]
  ring

/-- Right-endpoint normalization of the unit-interval shifted Legendre polynomials:
`φ_i(1) = 1`. -/
theorem shiftedLegendreUnit_eval_one (i : ℕ) : shiftedLegendreUnit i 1 = 1 := by
  rw [shiftedLegendreUnit_def, Polynomial.shiftedJacobiPoly_def, Polynomial.eval_comp]
  have h1 : (Polynomial.C (2 : ℝ) * Polynomial.X - 1).eval 1 = 1 := by simp; norm_num
  rw [h1, Polynomial.eval_one_jacobiPoly, show (1 : ℝ) - 1 + i = (i : ℝ) by ring,
    Ring.choose_natCast, Nat.choose_self, Nat.cast_one]

/-- Bridge between `shiftedLegendreUnit` (defined via `Polynomial.shiftedJacobiPoly ℝ 1 1`) and
Mathlib's `Polynomial.shiftedLegendre`, which differ by `(-1)^i` due to endpoint orientation. -/
theorem shiftedLegendreUnit_eq_shiftedLegendre (i : ℕ) (ζ : ℝ) :
    shiftedLegendreUnit i ζ = (-1 : ℝ) ^ i * Polynomial.aeval ζ (Polynomial.shiftedLegendre i) := by
  rw [shiftedLegendreUnit_def, Polynomial.shiftedJacobiPoly_eq_sum_pow_X,
    Polynomial.eval_finsetSum, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range,
    Polynomial.natDegree_shiftedLegendre, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.coeff_shiftedLegendre, eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_natCast]
  rw [show (1 : ℝ) + i - 1 = (i : ℝ) by ring,
    show (1 : ℝ) + 1 + i + j - 2 = ((i + j : ℕ) : ℝ) by push_cast; ring,
    Ring.choose_natCast, Ring.choose_natCast, Nat.choose_symm hji,
    ← Nat.choose_symm (Nat.le_add_right i j), Nat.add_sub_cancel_left]
  have hsign : (-1 : ℝ) ^ (i - j) = (-1 : ℝ) ^ i * (-1 : ℝ) ^ j := by
    rw [← pow_add, show i + j = (i - j) + 2 * j by omega, pow_add, pow_mul, neg_one_sq,
      one_pow, mul_one]
  rw [hsign]
  ring

/-- Exact squared `L^2([0, 1])` norm of the `i`-th shifted Legendre polynomial:
`‖φ_i‖^2 = 1 / (2i + 1)`. -/
theorem shiftedJacobiNormSq_one_one (i : ℕ) :
    Polynomial.shiftedJacobiNormSq 1 1 i = 1 / (2 * (i : ℝ) + 1) := by
  rw [Polynomial.shiftedJacobiNormSq_def,
    show (1 : ℝ) + 1 + 2 * i - 2 = ((2 * i : ℕ) : ℝ) by push_cast; ring,
    show (i : ℝ) + 1 = ((i : ℕ) : ℝ) + 1 by rfl,
    show (1 : ℝ) + 1 + 2 * i = ((2 * i + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
    Ring.choose_natCast, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
  have hcomb : (((2 * i).choose i : ℕ) : ℝ) *
      ((Nat.factorial i : ℝ) * (Nat.factorial i : ℝ)) = (Nat.factorial (2 * i) : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show i ≤ 2 * i by omega)
    rw [show 2 * i - i = i by omega, mul_assoc] at h
    exact_mod_cast h
  have hfac : (Nat.factorial (2 * i + 1) : ℝ) =
      (2 * (i : ℝ) + 1) * (Nat.factorial (2 * i) : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hne : (Nat.factorial (2 * i) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * i))
  rw [mul_div_assoc', hcomb, hfac]
  field_simp [hne]

/-- `L^2([0, 1])`-orthogonality of distinct shifted Legendre polynomials:
`∫_0^1 φ_i(ζ) φ_j(ζ) dζ = 0` for `i ≠ j`. -/
theorem integral_shiftedLegendreUnit_mul_eq_zero {i j : ℕ} (hij : i ≠ j) :
    ∫ ζ in (0 : ℝ)..1, shiftedLegendreUnit i ζ * shiftedLegendreUnit j ζ = 0 := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  simpa [shiftedLegendreUnit_apply, mul_assoc] using
    Polynomial.integral_Icc_shiftedJacobiPoly_mul_eq_zero zero_lt_one zero_lt_one hij

/-- `L^2([0, 1])` squared norm identity for shifted Legendre polynomials:
`∫_0^1 φ_i(ζ)^2 dζ = 1 / (2i + 1)`. -/
theorem integral_shiftedLegendreUnit_sq (i : ℕ) :
    ∫ ζ in (0 : ℝ)..1, shiftedLegendreUnit i ζ ^ 2 = 1 / (2 * (i : ℝ) + 1) := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  have h := Polynomial.integral_Icc_shiftedJacobiPoly_sq zero_lt_one zero_lt_one i
  simp only [sub_self, Real.rpow_zero, one_mul, ← shiftedLegendreUnit_apply] at h
  exact h.trans (shiftedJacobiNormSq_one_one i)

/-- Zero-mean property of higher-order shifted Legendre polynomials on `[0, 1]`:
`∫_0^1 φ_i(ζ) dζ = 0` for `i ≥ 1`. -/
theorem integral_shiftedLegendreUnit_eq_zero {i : ℕ} (hi : 1 ≤ i) :
    ∫ ζ in (0 : ℝ)..1, shiftedLegendreUnit i ζ = 0 := by
  have h := integral_shiftedLegendreUnit_mul_eq_zero (show 0 ≠ i by omega)
  simpa [shiftedLegendreUnit_zero] using h

end ShiftedLegendreBasis

/-! ### Depth-Averaging and Boussinesq Coefficient Formula -/

section DepthAveragingAndBoussinesq

private lemma continuous_shiftedLegendreUnit (i : ℕ) : Continuous (shiftedLegendreUnit i) := by
  rw [show shiftedLegendreUnit i = fun ζ ↦ (Polynomial.shiftedJacobiPoly ℝ 1 1 i).eval ζ from
    funext (shiftedLegendreUnit_apply i)]
  exact (Polynomial.shiftedJacobiPoly ℝ 1 1 i).continuous

private lemma inv_mul_integral_shift_scale {b h : ℝ} (hh : h ≠ 0) (F : ℝ → ℝ) :
    (1 / h) * ∫ z in b..(b + h), F ((z - b) / h) = ∫ ζ in (0 : ℝ)..1, F ζ := by
  have hsub := intervalIntegral.integral_comp_sub_right (a := b) (b := b + h)
    (fun y ↦ F (y / h)) b
  simp only [sub_self, add_sub_cancel_left] at hsub
  rw [hsub, intervalIntegral.integral_comp_div F hh, zero_div, div_self hh, smul_eq_mul]
  field_simp [hh]

private lemma sum_range_succ_eq_zero_add_Icc (N : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range (N + 1), f i = f 0 + ∑ i ∈ Finset.Icc 1 N, f i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1), add_assoc]

private lemma intervalIntegrable_finsetSum_unit {ι : Type*} (s : Finset ι)
    {F : ι → ℝ → ℝ} (hF : ∀ i ∈ s, Continuous (F i)) :
    IntervalIntegrable (fun ζ ↦ ∑ i ∈ s, F i ζ) MeasureTheory.volume 0 1 := by
  rw [show (fun ζ ↦ ∑ i ∈ s, F i ζ) = ∑ i ∈ s, F i from
    funext fun ζ ↦ (Finset.sum_apply ζ s F).symm]
  exact IntervalIntegrable.sum s fun i hi ↦ (hF i hi).intervalIntegrable 0 1

/-- Depth-averaging consistency of the polynomial moment velocity profile:
`(1 / h) ∫_b^{b+h} u(z) dz = u_m` for any `h ≠ 0`. -/
theorem integral_momentVelocityProfile_eq (N : ℕ) {b h : ℝ} (hh : h ≠ 0) (u_m : ℝ) (u : ℕ → ℝ) :
    (1 / h) * ∫ z in b..(b + h), momentVelocityProfile N b h u_m u z = u_m := by
  simp_rw [momentVelocityProfile_apply]
  rw [inv_mul_integral_shift_scale hh
    (fun ζ ↦ u_m + ∑ i ∈ Finset.Icc 1 N, u i * shiftedLegendreUnit i ζ)]
  have hint : IntervalIntegrable
      (fun ζ ↦ ∑ i ∈ Finset.Icc 1 N, u i * shiftedLegendreUnit i ζ)
      MeasureTheory.volume 0 1 :=
    intervalIntegrable_finsetSum_unit (Finset.Icc 1 N)
      fun i _ ↦ Continuous.const_mul (continuous_shiftedLegendreUnit i) (u i)
  rw [intervalIntegral.integral_add
      (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) 0 1) hint,
    intervalIntegral.integral_const, sub_zero, one_smul,
    intervalIntegral.integral_finsetSum (f := fun i ζ ↦ u i * shiftedLegendreUnit i ζ)
      fun i _ ↦ (Continuous.const_mul (continuous_shiftedLegendreUnit i)
        (u i)).intervalIntegrable (μ := MeasureTheory.volume) 0 1]
  have hzero : ∑ i ∈ Finset.Icc 1 N, ∫ ζ in (0 : ℝ)..1, u i * shiftedLegendreUnit i ζ = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [intervalIntegral.integral_const_mul,
      integral_shiftedLegendreUnit_eq_zero (Finset.mem_Icc.mp hi).1, mul_zero]
  rw [hzero, add_zero]

/-- Exact evaluation of the Boussinesq momentum correction coefficient `β` for an `N`-moment
polynomial velocity expansion: `β = 1 + ∑_{i=1}^N (1 / (2i + 1)) * (u_i^2 / u_m^2)`. -/
theorem boussinesqCoeff_momentVelocityProfile (N : ℕ) {b h u_m : ℝ} (hh : h ≠ 0) (hum : u_m ≠ 0)
    (u : ℕ → ℝ) :
    boussinesqCoeff h u_m b (momentVelocityProfile N b h u_m u) =
      1 + ∑ i ∈ Finset.Icc 1 N, (1 / (2 * (i : ℝ) + 1)) * (u i ^ 2 / u_m ^ 2) := by
  rw [boussinesqCoeff_apply]
  simp_rw [momentVelocityProfile_apply]
  rw [show (1 / (h * u_m ^ 2)) * ∫ z in b..(b + h),
      (u_m + ∑ i ∈ Finset.Icc 1 N, u i * shiftedLegendreUnit i ((z - b) / h)) ^ 2 =
      (1 / u_m ^ 2) * ((1 / h) * ∫ z in b..(b + h),
        (u_m + ∑ i ∈ Finset.Icc 1 N, u i * shiftedLegendreUnit i ((z - b) / h)) ^ 2) by ring,
    inv_mul_integral_shift_scale hh
      (fun ζ ↦ (u_m + ∑ i ∈ Finset.Icc 1 N, u i * shiftedLegendreUnit i ζ) ^ 2)]
  let c : ℕ → ℝ := fun i ↦ if i = 0 then u_m else u i
  have hexp : ∀ ζ : ℝ,
      (u_m + ∑ i ∈ Finset.Icc 1 N, u i * shiftedLegendreUnit i ζ) ^ 2 =
        ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
          (c i * c j) * (shiftedLegendreUnit i ζ * shiftedLegendreUnit j ζ) := by
    intro ζ
    have hlin : u_m + ∑ i ∈ Finset.Icc 1 N, u i * shiftedLegendreUnit i ζ =
        ∑ i ∈ Finset.range (N + 1), c i * shiftedLegendreUnit i ζ := by
      rw [sum_range_succ_eq_zero_add_Icc]
      simp only [c, ↓reduceIte, shiftedLegendreUnit_zero, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi0 : i ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; omega
      simp [hi0]
    rw [hlin, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hexp]
  have hint : ∀ i ∈ Finset.range (N + 1), IntervalIntegrable
      (fun ζ ↦ ∑ j ∈ Finset.range (N + 1),
        (c i * c j) * (shiftedLegendreUnit i ζ * shiftedLegendreUnit j ζ))
      MeasureTheory.volume 0 1 := fun i _ ↦
    intervalIntegrable_finsetSum_unit (Finset.range (N + 1)) fun j _ ↦
      Continuous.const_mul
        (Continuous.mul (continuous_shiftedLegendreUnit i) (continuous_shiftedLegendreUnit j))
        (c i * c j)
  rw [intervalIntegral.integral_finsetSum hint]
  have hdiag : ∑ i ∈ Finset.range (N + 1),
      ∫ ζ in (0 : ℝ)..1, ∑ j ∈ Finset.range (N + 1),
        (c i * c j) * (shiftedLegendreUnit i ζ * shiftedLegendreUnit j ζ) =
      ∑ i ∈ Finset.range (N + 1), c i ^ 2 * (1 / (2 * (i : ℝ) + 1)) := by
    refine Finset.sum_congr rfl fun i hi_mem ↦ ?_
    rw [intervalIntegral.integral_finsetSum
      (f := fun j ζ ↦ (c i * c j) * (shiftedLegendreUnit i ζ * shiftedLegendreUnit j ζ))
      fun j _ ↦ (Continuous.const_mul
        (Continuous.mul (continuous_shiftedLegendreUnit i) (continuous_shiftedLegendreUnit j))
        (c i * c j)).intervalIntegrable (μ := MeasureTheory.volume) 0 1,
      Finset.sum_eq_single i]
    · rw [intervalIntegral.integral_const_mul,
        show (fun ζ ↦ shiftedLegendreUnit i ζ * shiftedLegendreUnit i ζ) =
          fun ζ ↦ shiftedLegendreUnit i ζ ^ 2 from funext fun ζ ↦ (sq _).symm,
        integral_shiftedLegendreUnit_sq i, sq]
    · intro j _ hji
      rw [intervalIntegral.integral_const_mul,
        integral_shiftedLegendreUnit_mul_eq_zero hji.symm, mul_zero]
    · intro hi
      exact absurd hi_mem hi
  rw [hdiag, sum_range_succ_eq_zero_add_Icc]
  simp only [c, ↓reduceIte, Nat.cast_zero, mul_zero, zero_add, div_one, mul_one]
  rw [mul_add, one_div_mul_cancel (pow_ne_zero 2 hum), Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi0 : i ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; omega
  simp only [hi0, ↓reduceIte]
  ring

/-- Expression of the Boussinesq momentum correction coefficient `β` in terms of the relative
moment ratios `(Mu)_i = u_i / u_m`: `β = 1 + ∑_{i=1}^N (1 / (2i + 1)) * (Mu)_i^2`. -/
theorem boussinesqCoeff_momentVelocityProfile_eq_relative (N : ℕ) {b h u_m : ℝ} (hh : h ≠ 0)
    (hum : u_m ≠ 0) (u : ℕ → ℝ) :
    boussinesqCoeff h u_m b (momentVelocityProfile N b h u_m u) =
      1 + ∑ i ∈ Finset.Icc 1 N, (1 / (2 * (i : ℝ) + 1)) * relativeMomentRatio u_m u i ^ 2 := by
  rw [boussinesqCoeff_momentVelocityProfile N hh hum u]
  simp [div_pow]

end DepthAveragingAndBoussinesq

/-! ### Source Discrepancy Counterexamples -/

section SourceErrataCounterexamples

/-- Counterexample showing that integrating the Boussinesq coefficient over `[b, h]` rather than
`[b, b + h]` yields `β_raw = 1 / 2 ≠ 1` on a physical uniform-velocity state
`(b, h, u_m) = (1, 2, 1)` with `u_i = 0`. -/
theorem boussinesq_upper_limit_counterexample :
    let b : ℝ := 1
    let h : ℝ := 2
    let u_m : ℝ := 1
    let u : ℕ → ℝ := fun _ ↦ 0
    let N : ℕ := 1
    0 < h ∧ u_m ≠ 0 ∧
      boussinesqCoeffRaw h u_m b (momentVelocityProfile N b h u_m u) = 1 / 2 ∧
      boussinesqCoeffRaw h u_m b (momentVelocityProfile N b h u_m u) ≠
        1 + ∑ i ∈ Finset.Icc 1 N, (1 / (2 * (i : ℝ) + 1)) * (u i ^ 2 / u_m ^ 2) := by
  intro b h u_m u N
  have hval : boussinesqCoeffRaw h u_m b (momentVelocityProfile N b h u_m u) = 1 / 2 := by
    simp only [b, h, u_m, u, N, boussinesqCoeffRaw_apply, momentVelocityProfile_apply, zero_mul,
      Finset.sum_const_zero, add_zero, one_pow, mul_one, intervalIntegral.integral_const,
      smul_eq_mul]
    norm_num
  refine ⟨by norm_num [h], by norm_num [u_m], hval, ?_⟩
  rw [hval]
  simp [u, u_m, N]

/-- Counterexample showing that keeping an independent `i = 0` term alongside `u_m` in the
vertical velocity expansion yields `β = 4 ≠ 1` on `(b, h, u_m) = (0, 1, 1)` with `u_0 = 1` and
`u_1 = 0`. -/
theorem moment_expansion_zero_index_counterexample :
    let b : ℝ := 0
    let h : ℝ := 1
    let u_m : ℝ := 1
    let u : ℕ → ℝ := fun i ↦ if i = 0 then 1 else 0
    let N : ℕ := 1
    0 < h ∧ u_m ≠ 0 ∧
      boussinesqCoeff h u_m b (momentVelocityProfileRaw N b h u_m u) = 4 ∧
      boussinesqCoeff h u_m b (momentVelocityProfileRaw N b h u_m u) ≠
        1 + ∑ i ∈ Finset.Icc 1 N, (1 / (2 * (i : ℝ) + 1)) * (u i ^ 2 / u_m ^ 2) := by
  intro b h u_m u N
  have hval : boussinesqCoeff h u_m b (momentVelocityProfileRaw N b h u_m u) = 4 := by
    simp only [b, h, u_m, u, N, boussinesqCoeff_apply, momentVelocityProfileRaw_apply,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, ↓reduceIte, one_ne_zero,
      zero_mul, add_zero, shiftedLegendreUnit_zero, one_pow, mul_one,
      intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  refine ⟨by norm_num [h], by norm_num [u_m], hval, ?_⟩
  rw [hval]
  simp [u, u_m, N]

end SourceErrataCounterexamples

/-! ### `N = 0` Reduction of SWLME and Coupling Tensor `A_{0jk}` -/

section ZeroMomentReduction

/-- Equivalence between classical 1D SWE solutions and `N = 0` SWLME solutions with identically
vanishing higher-order moments. -/
theorem isSWESolution_iff_swlme_zero (g : ℝ) (b : ℝ → ℝ) (I Ω : Set ℝ) (h u_m : ℝ × ℝ → ℝ) :
    IsSWESolution g b I Ω h u_m ↔ IsSWLMESolution 0 g b I Ω h u_m (fun _ _ ↦ 0) := by
  simp [isSWESolution_def, isSWLMESolution_def, isSWERegular_def, isSWLMERegular_def]

/-- Coincidence of 1D SWE total mechanical energy and `N = 0` SWLME total mechanical energy. -/
theorem sweEnergy_eq_swlmeTotalEnergy_zero (g : ℝ) (b : ℝ → ℝ) (h u_m : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    sweEnergy g b h u_m q = swlmeTotalEnergy 0 g b h u_m (fun _ _ ↦ 0) q := by
  simp

/-- Coincidence of 1D SWE energy flux and `N = 0` SWLME energy flux. -/
theorem sweEnergyFlux_eq_swlmeEnergyFlux_zero (g : ℝ) (b : ℝ → ℝ) (h u_m : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    sweEnergyFlux g b h u_m q = swlmeEnergyFlux 0 g b h u_m (fun _ _ ↦ 0) q := by
  simp

/-- Evaluation of the conservative SWME coupling tensor at first index `0`:
`A_{0jk} = δ_{jk} / (2j + 1)`. -/
theorem swmeCoeffA_zero_left (j k : ℕ) :
    swmeCoeffA 0 j k = if j = k then 1 / (2 * (j : ℝ) + 1) else 0 := by
  rw [swmeCoeffA_def]
  simp only [Nat.cast_zero, mul_zero, zero_add, shiftedLegendreUnit_zero, one_mul]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, show (fun ζ ↦ shiftedLegendreUnit j ζ * shiftedLegendreUnit j ζ) =
      fun ζ ↦ shiftedLegendreUnit j ζ ^ 2 from funext fun ζ ↦ (sq _).symm,
      integral_shiftedLegendreUnit_sq]
  · simp only [hjk, ↓reduceIte]
    exact integral_shiftedLegendreUnit_mul_eq_zero hjk

end ZeroMomentReduction

end Papers.arxiv_2602_02247

end

end
