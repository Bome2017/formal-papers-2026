module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanchita Sharma, "Second-Jet Equivariant
   $\eta$ Separations on Lens Spaces", arXiv:2606.06403, https://arxiv.org/abs/2606.06403.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Cyclotomic Trace and Cubic Convolution (`arXiv:2606.06403`, Section 5.6)

This module formalizes the cyclotomic trace evaluation of the square-family second-derivative
coefficient `S_P(a)` from Section 5.6 of the paper:

* `Papers.arxiv_2606_06403.trigTraceSum`: the trigonometric trace sum `S_P(a)`.
* `Papers.arxiv_2606_06403.SP_cyclotomic_trace_form`: exact root-of-unity expression for
  `S_P(a)` over `Finset.Ico 1 P` and over `(Polynomial.nthRootsFinset P 1).erase 1`.
* `Papers.arxiv_2606_06403.CyclotomicQuot`, `Papers.arxiv_2606_06403.cyclotomicTrace`,
  `Papers.arxiv_2606_06403.inverse_formula_cyclotomic`: the rational cyclotomic quotient ring
  `A_P = ℚ[z] / (1 + z + ... + z^{P-1})`, its rational trace functional `τ_P`, and the explicit
  inverse formula `(z^a - 1)⁻¹ = P⁻¹ ∑_{r=1}^{P-1} r z^{ar}`.
* `Papers.arxiv_2606_06403.D1_cancellation`: vanishing of the lower-order trace `D_1(ℓ) = 0`
  for every odd `ℓ ≥ 5`.
* `Papers.arxiv_2606_06403.cubicConv`, `Papers.arxiv_2606_06403.D3_trace_to_convolution`,
  `Papers.arxiv_2606_06403.HP_polynomial_form`: reduction of `D_3(ℓ)` to the cubic
  convolution `H_P(m)` and its closed-form cubic polynomial formula in `m`.

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2606_06403

open Finset Polynomial

private theorem sum_Ico_one_eq_range {M : Type*} [AddCommMonoid M] {P : ℕ} (hP : 0 < P)
    (f : ℕ → M) (hf0 : f 0 = 0) :
    ∑ r ∈ Finset.Ico 1 P, f r = ∑ r ∈ Finset.range P, f r := by
  have h0 : ∑ r ∈ Finset.range P, f r = f 0 + ∑ r ∈ Finset.Ico 1 P, f r := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hP]
  rw [h0, hf0, zero_add]

private theorem eq_of_dvd_sub_lt {P a b : ℕ} (ha : a < P) (hb : b < P)
    (hd : (P : ℤ) ∣ (a : ℤ) - (b : ℤ)) : a = b := by
  rcases hd with ⟨t, ht⟩
  have ht0 : t = 0 := by nlinarith
  rw [ht0, mul_zero] at ht
  omega

private theorem emod_eq_of_dvd_sub_lt {M a b : ℤ} (h0 : 0 ≤ b) (hlt : b < M)
    (hd : M ∣ b - a) : a % M = b := by
  have hmod : a % M = b % M := Int.modEq_iff_dvd.mpr hd
  rw [hmod, Int.emod_eq_of_lt h0 hlt]

/-! ### Trigonometric trace sum `S_P(a)` and cyclotomic trace form -/

/-- The trigonometric trace sum
`S_P(a) = ∑_{j=1}^{P-1} csc(a x_j) (2 csc^3(x_j) - csc(x_j))` where `x_j = π j / P`. -/
def trigTraceSum (P : ℕ) (a : ℤ) : ℝ :=
  ∑ j ∈ Finset.Ico 1 P,
    (Real.sin (a * (Real.pi * j / P)))⁻¹ *
      (2 * (Real.sin (Real.pi * j / P))⁻¹ ^ 3 - (Real.sin (Real.pi * j / P))⁻¹)

theorem trigTraceSum_def (P : ℕ) (a : ℤ) :
    trigTraceSum P a =
      ∑ j ∈ Finset.Ico 1 P,
        (Real.sin (a * (Real.pi * j / P)))⁻¹ *
          (2 * (Real.sin (Real.pi * j / P))⁻¹ ^ 3 - (Real.sin (Real.pi * j / P))⁻¹) :=
  (rfl)

/-- Trigonometric identity `csc(x) cot^2(x) + csc^3(x) = 2 csc^3(x) - csc(x)`. -/
theorem csc_mul_cot_sq_add_csc_cubed {x : ℝ} (hx : Real.sin x ≠ 0) :
    (Real.sin x)⁻¹ * (Real.cos x / Real.sin x) ^ 2 + (Real.sin x)⁻¹ ^ 3 =
      2 * (Real.sin x)⁻¹ ^ 3 - (Real.sin x)⁻¹ := by
  have hsc : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
  field_simp [hx]
  linarith

private theorem sin_coprime_pi_mul_div_ne_zero {P j : ℕ} {k : ℤ}
    (hj1 : 1 ≤ j) (hjP : j < P) (hcop : IsCoprime k (P : ℤ)) :
    Real.sin ((k : ℝ) * (Real.pi * (j : ℝ) / (P : ℝ))) ≠ 0 := by
  intro hsin
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin
  have hP0 : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm' := congrArg (· * (P : ℝ)) hm
  field_simp [hP0] at hm'
  have hR : (k : ℝ) * (j : ℝ) = (m : ℝ) * (P : ℝ) := by exact_mod_cast hm'.symm
  have hZ : k * (j : ℤ) = m * (P : ℤ) := by exact_mod_cast hR
  have hdvd_j : (P : ℤ) ∣ (j : ℤ) := hcop.symm.dvd_of_dvd_mul_left ⟨m, by linarith⟩
  have hle : (P : ℤ) ≤ (j : ℤ) := Int.le_of_dvd (by positivity) hdvd_j
  omega

private theorem sin_inv_complex_eq {x : ℝ} (hx : Real.sin x ≠ 0) :
    ((Real.sin x)⁻¹ : ℂ) =
      (2 * Complex.I * Complex.exp ((x : ℂ) * Complex.I)) /
        (Complex.exp (2 * (x : ℂ) * Complex.I) - 1) := by
  set w : ℂ := Complex.exp ((x : ℂ) * Complex.I)
  have hw0 : w ≠ 0 := Complex.exp_ne_zero _
  have hw_inv : Complex.exp (-(x : ℂ) * Complex.I) = w⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; ring
  have hw_sq : Complex.exp (2 * (x : ℂ) * Complex.I) = w ^ 2 := by
    rw [show 2 * (x : ℂ) * Complex.I = (2 : ℕ) * ((x : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_nat_mul]
  have hsinC : (Real.sin x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  have htwo : 2 * (Real.sin x : ℂ) = (w⁻¹ - w) * Complex.I := by
    rw [Complex.ofReal_sin, Complex.two_sin]; congr 1; rw [hw_inv]
  have hmul : (Real.sin x : ℂ) * (2 * Complex.I * w) = w ^ 2 - 1 := by
    calc (Real.sin x : ℂ) * (2 * Complex.I * w)
        = (2 * (Real.sin x : ℂ)) * Complex.I * w := by ring
      _ = ((w⁻¹ - w) * Complex.I) * Complex.I * w := by rw [htwo]
      _ = (w⁻¹ * w - w ^ 2) * (Complex.I * Complex.I) := by ring
      _ = w ^ 2 - 1 := by rw [inv_mul_cancel₀ hw0, Complex.I_mul_I]; ring
  have hden : w ^ 2 - 1 ≠ 0 := by
    rw [← hmul]
    exact mul_ne_zero hsinC (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hw0)
  rw [hw_sq, ← hmul]
  field_simp [hsinC, hden]

private theorem exp_z_pow_P {P j : ℕ} (hP : 0 < P) :
    Complex.exp (2 * Real.pi * Complex.I * j / P) ^ P = 1 := by
  have hP0 : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
  rw [← Complex.exp_nat_mul,
    show (P : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) / (P : ℂ)) =
      (j : ℕ) * (2 * (Real.pi : ℂ) * Complex.I) by field_simp [hP0],
    Complex.exp_nat_mul_two_pi_mul_I]

private theorem exp_z_ne_one {P j : ℕ} (hj1 : 1 ≤ j) (hjP : j < P) :
    Complex.exp (2 * Real.pi * Complex.I * j / P) ≠ 1 := by
  have hx : Real.sin (Real.pi * (j : ℝ) / (P : ℝ)) ≠ 0 := by
    simpa using sin_coprime_pi_mul_div_ne_zero hj1 hjP isCoprime_one_left
  have h := sin_inv_complex_eq hx
  intro h1
  have h0 : Complex.exp (2 * ((Real.pi * (j : ℝ) / (P : ℝ) : ℝ) : ℂ) * Complex.I) - 1 = 0 := by
    rw [show 2 * ((Real.pi * (j : ℝ) / (P : ℝ) : ℝ) : ℂ) * Complex.I =
      2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) / (P : ℂ) by push_cast; ring, h1, sub_self]
  rw [h0, div_zero] at h
  exact inv_ne_zero (Complex.ofReal_ne_zero.mpr hx) (by simpa using h)

/-- **Lemma (`lem:SP-cyclotomic-trace`).** For odd `P` and odd `a` coprime to `P`,
`S_P(a)` equals the root-of-unity sum over `1 ≤ j ≤ P - 1` (`z_j = exp(2πi j / P)`). -/
theorem SP_cyclotomic_trace_form {P : ℕ} (hP_odd : Odd P)
    {a : ℤ} (ha_odd : Odd a) (hcop : IsCoprime a (P : ℤ)) :
    (trigTraceSum P a : ℂ) =
      ∑ j ∈ Finset.Ico 1 P,
        let z := Complex.exp (2 * Real.pi * Complex.I * j / P)
        32 * z ^ ((a + 3) / 2) / ((z ^ a - 1) * (z - 1) ^ 3) +
          4 * z ^ ((a + 1) / 2) / ((z ^ a - 1) * (z - 1)) := by
  have hP0 : 0 < P := Nat.pos_of_ne_zero fun h ↦ by subst h; exact Nat.not_odd_zero hP_odd
  rw [trigTraceSum_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rcases Finset.mem_Ico.mp hj with ⟨hj1, hjP⟩
  set x : ℝ := Real.pi * (j : ℝ) / (P : ℝ)
  set w : ℂ := Complex.exp ((x : ℂ) * Complex.I)
  set z : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) / (P : ℂ))
  have hw0 : w ≠ 0 := Complex.exp_ne_zero _
  have hz_eq : z = w ^ 2 := by
    dsimp [z, w, x]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hax_eq : Complex.exp ((((a : ℝ) * x : ℝ) : ℂ) * Complex.I) = w ^ a := by
    dsimp [w]; rw [← Complex.exp_int_mul]; congr 1; push_cast; ring
  have h2ax_eq : Complex.exp (2 * (((a : ℝ) * x : ℝ) : ℂ) * Complex.I) = z ^ a := by
    dsimp [z, x]; rw [← Complex.exp_int_mul]; congr 1; push_cast; ring
  have hc1 : ((Real.sin x)⁻¹ : ℂ) = (2 * Complex.I * w) / (z - 1) := by
    have hx0 : Real.sin x ≠ 0 := by
      simpa [x] using sin_coprime_pi_mul_div_ne_zero hj1 hjP isCoprime_one_left
    have h2x : Complex.exp (2 * (x : ℂ) * Complex.I) = z := by
      dsimp [z, x]; congr 1; push_cast; ring
    rw [sin_inv_complex_eq hx0, h2x]
  have hca : ((Real.sin ((a : ℝ) * x))⁻¹ : ℂ) = (2 * Complex.I * w ^ a) / (z ^ a - 1) := by
    have hax0 : Real.sin ((a : ℝ) * x) ≠ 0 := by
      simpa [x] using sin_coprime_pi_mul_div_ne_zero hj1 hjP hcop
    rw [sin_inv_complex_eq hax0, hax_eq, h2ax_eq]
  obtain ⟨k, hk⟩ := ha_odd
  have hz_zpow : w ^ (2 : ℤ) = z := by rw [hz_eq, zpow_ofNat]
  have hpow1 : w ^ (a + 1) = z ^ ((a + 1) / 2) := by
    conv_lhs => rw [show a + 1 = (2 : ℤ) * ((a + 1) / 2) by omega]
    rw [zpow_mul, hz_zpow]
  have hpow3 : w ^ (a + 3) = z ^ ((a + 3) / 2) := by
    conv_lhs => rw [show a + 3 = (2 : ℤ) * ((a + 3) / 2) by omega]
    rw [zpow_mul, hz_zpow]
  have hw3 : w ^ 3 = w ^ (3 : ℤ) := (zpow_natCast w 3).symm
  have hI4 : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 + 2 by decide, pow_add, Complex.I_sq]; norm_num
  have hprod1 : ((Real.sin ((a : ℝ) * x))⁻¹ : ℂ) * ((Real.sin x)⁻¹ : ℂ) =
      -(4 * z ^ ((a + 1) / 2) / ((z ^ a - 1) * (z - 1))) := by
    rw [hca, hc1, div_mul_div_comm,
      show 2 * Complex.I * w ^ a * (2 * Complex.I * w) =
        4 * Complex.I ^ 2 * (w ^ a * w) by ring,
      ← zpow_add_one₀ hw0, Complex.I_sq, hpow1]
    ring
  have hprod3 : ((Real.sin ((a : ℝ) * x))⁻¹ : ℂ) * ((Real.sin x)⁻¹ : ℂ) ^ 3 =
      16 * z ^ ((a + 3) / 2) / ((z ^ a - 1) * (z - 1) ^ 3) := by
    rw [hca, hc1, div_pow, div_mul_div_comm,
      show 2 * Complex.I * w ^ a * (2 * Complex.I * w) ^ 3 =
        16 * Complex.I ^ 4 * (w ^ a * w ^ 3) by ring,
      hw3, ← zpow_add₀ hw0, hI4, hpow3]
    ring
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_ofNat, Complex.ofReal_pow,
    Complex.ofReal_inv]
  rw [mul_sub, ← mul_assoc _ 2, mul_comm _ 2, mul_assoc 2, hprod3, hprod1]
  ring

private theorem sum_Ico_exp_eq_sum_nthRoots {P : ℕ} (hP : 0 < P) (f : ℂ → ℂ) :
    ∑ j ∈ Finset.Ico 1 P, f (Complex.exp (2 * Real.pi * Complex.I * j / P)) =
      ∑ z ∈ (Polynomial.nthRootsFinset P (1 : ℂ)).erase 1, f z := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (P : ℂ))
  have hζ : IsPrimitiveRoot ζ P := Complex.isPrimitiveRoot_exp P hP.ne'
  have hpow : ∀ j : ℕ, Complex.exp (2 * Real.pi * Complex.I * j / P) = ζ ^ j := fun j ↦ by
    dsimp [ζ]; rw [← Complex.exp_nat_mul]; congr 1; ring
  have hinj : Set.InjOn (fun j : ℕ ↦ Complex.exp (2 * Real.pi * Complex.I * j / P))
      (Finset.Ico 1 P) := by
    intro i hi j hj hij
    change Complex.exp (2 * Real.pi * Complex.I * i / P) =
        Complex.exp (2 * Real.pi * Complex.I * j / P) at hij
    rw [hpow i, hpow j] at hij
    exact hζ.injOn_pow (Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2)
      (Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2) hij
  have himg_sub :
      (Finset.Ico 1 P).image (fun j : ℕ ↦ Complex.exp (2 * Real.pi * Complex.I * j / P)) ⊆
        (Polynomial.nthRootsFinset P (1 : ℂ)).erase 1 := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨j, hj, rfl⟩
    rcases Finset.mem_Ico.mp hj with ⟨hj1, hjP⟩
    rw [Finset.mem_erase, Polynomial.mem_nthRootsFinset hP]
    exact ⟨exp_z_ne_one hj1 hjP, exp_z_pow_P hP⟩
  have hcard : #((Polynomial.nthRootsFinset P (1 : ℂ)).erase 1) ≤
      #((Finset.Ico 1 P).image
        (fun j : ℕ ↦ Complex.exp (2 * Real.pi * Complex.I * j / P))) := by
    rw [Finset.card_image_of_injOn hinj, Nat.card_Ico,
      Finset.card_erase_of_mem (Polynomial.one_mem_nthRootsFinset hP),
      hζ.card_nthRootsFinset]
  rw [← Finset.eq_of_subset_of_card_le himg_sub hcard, Finset.sum_image hinj]

/-- Root-of-unity set form of `SP_cyclotomic_trace_form` over
`(Polynomial.nthRootsFinset P 1).erase 1 = {z : ℂ | z ^ P = 1 ∧ z ≠ 1}`. -/
theorem SP_cyclotomic_trace_form_nthRoots {P : ℕ} (hP_odd : Odd P)
    {a : ℤ} (ha_odd : Odd a) (hcop : IsCoprime a (P : ℤ)) :
    (trigTraceSum P a : ℂ) =
      ∑ z ∈ (Polynomial.nthRootsFinset P (1 : ℂ)).erase 1,
        (32 * z ^ ((a + 3) / 2) / ((z ^ a - 1) * (z - 1) ^ 3) +
          4 * z ^ ((a + 1) / 2) / ((z ^ a - 1) * (z - 1))) := by
  have hP0 : 0 < P := Nat.pos_of_ne_zero fun h ↦ by subst h; exact Nat.not_odd_zero hP_odd
  let f : ℂ → ℂ := fun z ↦
    32 * z ^ ((a + 3) / 2) / ((z ^ a - 1) * (z - 1) ^ 3) +
      4 * z ^ ((a + 1) / 2) / ((z ^ a - 1) * (z - 1))
  have h1 := SP_cyclotomic_trace_form hP_odd ha_odd hcop
  change (trigTraceSum P a : ℂ) = ∑ j ∈ Finset.Ico 1 P, f _ at h1
  rw [h1, sum_Ico_exp_eq_sum_nthRoots hP0 f]

/-! ### Cyclotomic quotient `A_P`, trace `τ_P`, and inverse formula -/

/-- The cyclotomic quotient polynomial `1 + X + ... + X^{P-1}` over `ℚ`. -/
def cyclotomicSumPoly (P : ℕ) : ℚ[X] :=
  ∑ i ∈ Finset.range P, (Polynomial.X : ℚ[X]) ^ i

theorem cyclotomicSumPoly_def (P : ℕ) :
    cyclotomicSumPoly P = ∑ i ∈ Finset.range P, (Polynomial.X : ℚ[X]) ^ i :=
  (rfl)

/-- The rational cyclotomic quotient ring `A_P = ℚ[z] / ⟨1 + z + ... + z^{P-1}⟩`. -/
abbrev CyclotomicQuot (P : ℕ) : Type :=
  ℚ[X] ⧸ Ideal.span {cyclotomicSumPoly P}

/-- The canonical generator `z = [X]` of `CyclotomicQuot P`. -/
def cyclotomicZ (P : ℕ) : CyclotomicQuot P :=
  Ideal.Quotient.mk (Ideal.span {cyclotomicSumPoly P}) Polynomial.X

theorem cyclotomicZ_def (P : ℕ) :
    cyclotomicZ P = Ideal.Quotient.mk (Ideal.span {cyclotomicSumPoly P}) Polynomial.X :=
  (rfl)

theorem cyclotomicZ_geom_sum (P : ℕ) :
    ∑ i ∈ Finset.range P, (cyclotomicZ P) ^ i = 0 := by
  have hmk : Ideal.Quotient.mk (Ideal.span {cyclotomicSumPoly P}) (cyclotomicSumPoly P) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  conv at hmk => lhs; arg 2; rw [cyclotomicSumPoly_def]
  rw [map_sum] at hmk
  simpa only [map_pow, cyclotomicZ_def] using hmk

theorem cyclotomicZ_pow_eq_one (P : ℕ) :
    (cyclotomicZ P) ^ P = 1 :=
  sub_eq_zero.mp (by rw [← mul_geom_sum, cyclotomicZ_geom_sum, mul_zero])

/-- Complex evaluation `A_P →ₐ[ℚ] ℂ` at a nontrivial `P`-th root of unity `z`. -/
def cyclotomicEval (P : ℕ) (z : ℂ) (hz : z ^ P = 1) (hz1 : z ≠ 1) :
    CyclotomicQuot P →ₐ[ℚ] ℂ :=
  Ideal.Quotient.liftₐ (Ideal.span {cyclotomicSumPoly P}) (Polynomial.aeval z) (fun p hp ↦ by
    rcases Ideal.mem_span_singleton.mp hp with ⟨q, rfl⟩
    have hsum : Polynomial.aeval z (cyclotomicSumPoly P) = 0 := by
      rw [cyclotomicSumPoly_def, map_sum]
      simp only [map_pow, Polynomial.aeval_X]
      exact (mul_eq_zero.mp (by rw [mul_geom_sum, hz, sub_self])).resolve_left
        (sub_ne_zero.mpr hz1)
    rw [map_mul, hsum, zero_mul])

private theorem cyclotomicEval_mk_aux (P : ℕ) (z : ℂ) (hz : z ^ P = 1) (hz1 : z ≠ 1)
    (p : ℚ[X]) :
    cyclotomicEval P z hz hz1 (Ideal.Quotient.mk _ p) = Polynomial.aeval z p :=
  rfl

@[simp]
theorem cyclotomicEval_mk (P : ℕ) (z : ℂ) (hz : z ^ P = 1) (hz1 : z ≠ 1) (p : ℚ[X]) :
    cyclotomicEval P z hz hz1 (Ideal.Quotient.mk _ p) = Polynomial.aeval z p :=
  cyclotomicEval_mk_aux P z hz hz1 p

@[simp]
theorem cyclotomicEval_cyclotomicZ (P : ℕ) (z : ℂ) (hz : z ^ P = 1) (hz1 : z ≠ 1) :
    cyclotomicEval P z hz hz1 (cyclotomicZ P) = z := by
  rw [cyclotomicZ_def, cyclotomicEval_mk, Polynomial.aeval_X]

private def cyclotomicTracePolyFun (P : ℕ) (p : ℚ[X]) : ℚ :=
  ∑ m ∈ p.support, p.coeff m * (if P ∣ m then (P : ℚ) - 1 else -1)

private theorem cyclotomicTracePolyFun_eq_sum_subset (P : ℕ) {p : ℚ[X]} {s : Finset ℕ}
    (hs : p.support ⊆ s) :
    cyclotomicTracePolyFun P p =
      ∑ m ∈ s, p.coeff m * (if P ∣ m then (P : ℚ) - 1 else -1) := by
  rw [cyclotomicTracePolyFun]
  refine Finset.sum_subset hs fun m _ hm ↦ ?_
  rw [Polynomial.notMem_support_iff.mp hm, zero_mul]

private def cyclotomicTracePoly (P : ℕ) : ℚ[X] →ₗ[ℚ] ℚ where
  toFun := cyclotomicTracePolyFun P
  map_add' p q := by
    have hp := cyclotomicTracePolyFun_eq_sum_subset P
      (Finset.subset_union_left (s₁ := p.support) (s₂ := q.support))
    have hq := cyclotomicTracePolyFun_eq_sum_subset P
      (Finset.subset_union_right (s₁ := p.support) (s₂ := q.support))
    have hpq := cyclotomicTracePolyFun_eq_sum_subset P
      (Polynomial.support_add : (p + q).support ⊆ p.support ∪ q.support)
    rw [hpq, hp, hq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Polynomial.coeff_add, add_mul]
  map_smul' c p := by
    have hcp := cyclotomicTracePolyFun_eq_sum_subset P (Polynomial.support_smul c p)
    rw [hcp, cyclotomicTracePolyFun, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, mul_assoc]

private theorem cyclotomicTracePoly_C_mul_X_pow (P : ℕ) (c : ℚ) (m : ℕ) :
    cyclotomicTracePoly P (Polynomial.C c * Polynomial.X ^ m) =
      c * (if P ∣ m then (P : ℚ) - 1 else -1) := by
  change cyclotomicTracePolyFun P (Polynomial.C c * Polynomial.X ^ m) = _
  rw [cyclotomicTracePolyFun]
  by_cases hc : c = 0
  · subst hc; simp
  · rw [Polynomial.support_C_mul_X_pow m hc, Finset.sum_singleton,
      Polynomial.coeff_C_mul_X_pow, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

private theorem cyclotomicTracePoly_X_pow_mul_sumPoly (P k : ℕ) :
    cyclotomicTracePoly P (Polynomial.X ^ k * cyclotomicSumPoly P) = 0 := by
  by_cases hP0 : P = 0
  · subst hP0; simp [cyclotomicSumPoly]
  · have hP : 0 < P := Nat.pos_of_ne_zero hP0
    rw [cyclotomicSumPoly_def, Finset.mul_sum, map_sum]
    have hterm : ∀ i ∈ Finset.range P,
        cyclotomicTracePoly P (Polynomial.X ^ k * (Polynomial.X : ℚ[X]) ^ i) =
          if P ∣ k + i then (P : ℚ) - 1 else -1 := fun i _ ↦ by
      rw [← pow_add, ← one_mul (Polynomial.X ^ (k + i)), ← Polynomial.C_1,
        cyclotomicTracePoly_C_mul_X_pow, one_mul]
    rw [Finset.sum_congr rfl hterm]
    let i₀ : ℕ := (P - k % P) % P
    have hi₀_mem : i₀ ∈ Finset.range P := Finset.mem_range.mpr (Nat.mod_lt _ hP)
    have hmod_lt : k % P < P := Nat.mod_lt k hP
    have hdvd₀ : P ∣ k + i₀ := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
      by_cases hr : k % P = 0
      · simp [i₀, hr]
      · have h1 : P - k % P < P := by omega
        have hsum : k % P + (P - k % P) = P := by omega
        simp [i₀, Nat.mod_eq_of_lt h1, hsum]
    have huniq : ∀ i ∈ Finset.range P, P ∣ k + i → i = i₀ := fun i hi hdvd ↦ by
      refine eq_of_dvd_sub_lt (Finset.mem_range.mp hi) (Finset.mem_range.mp hi₀_mem) ?_
      simpa using Int.dvd_sub (Int.natCast_dvd_natCast.mpr hdvd)
        (Int.natCast_dvd_natCast.mpr hdvd₀)
    rw [← Finset.add_sum_erase _ _ hi₀_mem, ite_eq_left_iff.mpr (fun h ↦ absurd hdvd₀ h)]
    have herase : ∀ i ∈ (Finset.range P).erase i₀,
        (if P ∣ k + i then (P : ℚ) - 1 else -1) = -1 := fun i hi ↦ by
      rcases Finset.mem_erase.mp hi with ⟨hne, hmem⟩
      exact ite_eq_right_iff.mpr (fun hd ↦ absurd (huniq i hmem hd) hne)
    rw [Finset.sum_congr rfl herase, Finset.sum_const, Finset.card_erase_of_mem hi₀_mem,
      Finset.card_range, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
    ring

private theorem cyclotomicTracePoly_sumPoly_mul (P : ℕ) (q : ℚ[X]) :
    cyclotomicTracePoly P (cyclotomicSumPoly P * q) = 0 := by
  conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow q, Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [show cyclotomicSumPoly P * (Polynomial.C (q.coeff k) * Polynomial.X ^ k) =
      q.coeff k • (Polynomial.X ^ k * cyclotomicSumPoly P) by
    rw [Algebra.smul_def, Polynomial.algebraMap_eq]; ring,
    map_smul, cyclotomicTracePoly_X_pow_mul_sumPoly, smul_zero]

/-- The rational trace functional `τ_P : A_P →ₗ[ℚ] ℚ` sending `z^m` to `P - 1` if `P ∣ m`
and `-1` otherwise. -/
def cyclotomicTrace (P : ℕ) : CyclotomicQuot P →ₗ[ℚ] ℚ where
  toFun x := Quotient.liftOn x (cyclotomicTracePoly P) fun p q hpq ↦ by
    have hmem : p - q ∈ Ideal.span {cyclotomicSumPoly P} :=
      (Submodule.quotientRel_def (Ideal.span {cyclotomicSumPoly P})).mp hpq
    rcases Ideal.mem_span_singleton.mp hmem with ⟨g, hg⟩
    exact sub_eq_zero.mp (by rw [← map_sub, hg, cyclotomicTracePoly_sumPoly_mul])
  map_add' x y := by
    induction x using Submodule.Quotient.induction_on with | _ p =>
    induction y using Submodule.Quotient.induction_on with | _ q =>
    exact map_add (cyclotomicTracePoly P) p q
  map_smul' c x := by
    induction x using Submodule.Quotient.induction_on with | _ p =>
    exact map_smul (cyclotomicTracePoly P) c p

private theorem cyclotomicTrace_mk_aux (P : ℕ) (p : ℚ[X]) :
    cyclotomicTrace P (Ideal.Quotient.mk _ p) = cyclotomicTracePoly P p :=
  rfl

theorem cyclotomicTrace_mk (P : ℕ) (p : ℚ[X]) :
    cyclotomicTrace P (Ideal.Quotient.mk _ p) =
      ∑ m ∈ p.support, p.coeff m * (if P ∣ m then (P : ℚ) - 1 else -1) :=
  cyclotomicTrace_mk_aux P p

@[simp]
theorem cyclotomicTrace_zpow (P m : ℕ) :
    cyclotomicTrace P ((cyclotomicZ P) ^ m) = if P ∣ m then (P : ℚ) - 1 else -1 := by
  change cyclotomicTracePoly P (Polynomial.X ^ m) = _
  rw [← one_mul (Polynomial.X ^ m), ← Polynomial.C_1, cyclotomicTracePoly_C_mul_X_pow, one_mul]

private theorem cyclotomicTrace_eq_sum_roots_zpow {P m : ℕ} (hP : 0 < P) :
    ((cyclotomicTrace P ((cyclotomicZ P) ^ m) : ℚ) : ℂ) =
      ∑ j ∈ Finset.Ico 1 P, (Complex.exp (2 * Real.pi * Complex.I * j / P)) ^ m := by
  rw [cyclotomicTrace_zpow]
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (P : ℂ))
  have hζ : IsPrimitiveRoot ζ P := Complex.isPrimitiveRoot_exp P hP.ne'
  have hterm : ∀ j : ℕ, (Complex.exp (2 * Real.pi * Complex.I * j / P)) ^ m = (ζ ^ m) ^ j := by
    intro j; dsimp [ζ]; rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 1; ring
  simp_rw [hterm]
  have hsplit : ∑ j ∈ Finset.Ico 1 P, (ζ ^ m) ^ j =
      (∑ j ∈ Finset.range P, (ζ ^ m) ^ j) - 1 := by
    have h0 : ∑ j ∈ Finset.range P, (ζ ^ m) ^ j =
        (ζ ^ m) ^ 0 + ∑ j ∈ Finset.Ico 1 P, (ζ ^ m) ^ j := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hP]
    rw [h0, pow_zero]; ring
  rw [hsplit]
  by_cases hdvd : P ∣ m
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdvd h), (hζ.pow_eq_one_iff_dvd m).mpr hdvd]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      Rat.cast_sub, Rat.cast_natCast, Rat.cast_one]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdvd)]
    have hzm_ne : ζ ^ m ≠ 1 := mt (hζ.pow_eq_one_iff_dvd m).mp hdvd
    have hzm_pow : (ζ ^ m) ^ P = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    rw [geom_sum_eq hzm_ne, hzm_pow, sub_self, zero_div, zero_sub]
    norm_num

/-- Summation bridge: for any `F : CyclotomicQuot P` and `g : ℂ → ℂ` agreeing with `F` at
every nontrivial `P`-th root of unity, `∑_{j=1}^{P-1} g(exp(2πi j / P)) = τ_P(F)`. -/
theorem sum_Ico_eq_cyclotomicTrace {P : ℕ} (hP : 0 < P) (F : CyclotomicQuot P) (g : ℂ → ℂ)
    (hg : ∀ z : ℂ, (hz : z ^ P = 1) → (hz1 : z ≠ 1) →
      cyclotomicEval P z hz hz1 F = g z) :
    ∑ j ∈ Finset.Ico 1 P, g (Complex.exp (2 * Real.pi * Complex.I * j / P)) =
      ((cyclotomicTrace P F : ℚ) : ℂ) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective F
  have hp : Ideal.Quotient.mk (Ideal.span {cyclotomicSumPoly P}) p =
      ∑ m ∈ p.support, (p.coeff m : ℚ) • (cyclotomicZ P) ^ m := by
    conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow p]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_mul, map_pow, ← cyclotomicZ_def, Algebra.smul_def]
    rfl
  rw [hp, map_sum, Rat.cast_sum]
  have hLHS : ∑ j ∈ Finset.Ico 1 P, g (Complex.exp (2 * Real.pi * Complex.I * j / P)) =
      ∑ j ∈ Finset.Ico 1 P, ∑ m ∈ p.support,
        ((p.coeff m : ℚ) : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * j / P)) ^ m := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rcases Finset.mem_Ico.mp hj with ⟨hj1, hjP⟩
    rw [← hg _ (exp_z_pow_P hP) (exp_z_ne_one hj1 hjP), cyclotomicEval_mk]
    conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow p, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      eq_ratCast (algebraMap ℚ ℂ)]
  rw [hLHS, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.mul_sum, ← cyclotomicTrace_eq_sum_roots_zpow hP, map_smul, smul_eq_mul,
    Rat.cast_mul]

/-- The rational trace `τ_P(F)` equals the sum of `F(z)` over all nontrivial `P`-th roots of
unity `z ∈ (Polynomial.nthRootsFinset P 1).erase 1`. -/
theorem cyclotomicTrace_eq_sum_nthRoots {P : ℕ} (hP : 0 < P) (F : CyclotomicQuot P) :
    ((cyclotomicTrace P F : ℚ) : ℂ) =
      ∑ z ∈ ((Polynomial.nthRootsFinset P (1 : ℂ)).erase 1).attach,
        cyclotomicEval P z.1
          ((Polynomial.mem_nthRootsFinset hP 1).mp (Finset.mem_erase.mp z.2).2)
          (Finset.mem_erase.mp z.2).1 F := by
  classical
  let g : ℂ → ℂ := fun z ↦
    if hz : z ^ P = 1 ∧ z ≠ 1 then cyclotomicEval P z hz.1 hz.2 F else 0
  have hg : ∀ z : ℂ, (hz : z ^ P = 1) → (hz1 : z ≠ 1) →
      cyclotomicEval P z hz hz1 F = g z := fun z hz hz1 ↦ by
    dsimp [g]; split_ifs with h
    · rfl
    · exact absurd ⟨hz, hz1⟩ h
  rw [← sum_Ico_eq_cyclotomicTrace hP F g hg, sum_Ico_exp_eq_sum_nthRoots hP g,
    ← Finset.sum_attach ((Polynomial.nthRootsFinset P (1 : ℂ)).erase 1) g]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  exact (hg z.1 ((Polynomial.mem_nthRootsFinset hP 1).mp (Finset.mem_erase.mp z.2).2)
    (Finset.mem_erase.mp z.2).1).symm

/-- Explicit cyclotomic inverse approximation `I_a(z) = P⁻¹ ∑_{r=1}^{P-1} r z^{ar}` in `A_P`. -/
def invApprox (P a : ℕ) : CyclotomicQuot P :=
  (P : ℚ)⁻¹ • ∑ r ∈ Finset.Ico 1 P, (r : ℚ) • (cyclotomicZ P) ^ (a * r)

theorem invApprox_def (P a : ℕ) :
    invApprox P a = (P : ℚ)⁻¹ • ∑ r ∈ Finset.Ico 1 P, (r : ℚ) • (cyclotomicZ P) ^ (a * r) :=
  (rfl)

/-- **Lemma (`lem:inverse-formula-cyclotomic`).** If `1 ≤ P` and `Nat.Coprime a P`,
then `(z^a - 1) * I_a(z) = 1` in `A_P`. -/
theorem inverse_formula_cyclotomic {P a : ℕ} (hP : 1 ≤ P) (hcop : Nat.Coprime a P) :
    ((cyclotomicZ P) ^ a - 1) * invApprox P a = 1 := by
  have hP0 : 0 < P := by omega
  have hPQ : (P : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hP0.ne'
  set z : CyclotomicQuot P := cyclotomicZ P
  set u : CyclotomicQuot P := z ^ a
  have hzP : z ^ P = 1 := cyclotomicZ_pow_eq_one P
  have huP : u ^ P = 1 := by dsimp [u]; rw [← pow_mul, mul_comm, pow_mul, hzP, one_pow]
  have hzp_mod : ∀ k : ℕ, z ^ k = z ^ (k % P) := fun k ↦ by
    conv_lhs => rw [← Nat.div_add_mod k P, pow_add, pow_mul, hzP, one_pow, one_mul]
  have hsum_u : ∑ i ∈ Finset.range P, u ^ i = 0 := by
    have hinj : Set.InjOn (fun i : ℕ ↦ (a * i) % P) (Finset.range P) := by
      intro i hi j hj hij
      refine eq_of_dvd_sub_lt (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) ?_
      have hdvd : (P : ℤ) ∣ (a : ℤ) * ((i : ℤ) - (j : ℤ)) := by
        have hmod : ((a * i : ℕ) : ℤ) % (P : ℤ) = ((a * j : ℕ) : ℤ) % (P : ℤ) := by
          exact_mod_cast hij
        simpa [mul_sub] using Int.modEq_iff_dvd.mp hmod.symm
      exact (Nat.isCoprime_iff_coprime.mpr hcop).symm.dvd_of_dvd_mul_left hdvd
    have himg_sub : (Finset.range P).image (fun i : ℕ ↦ (a * i) % P) ⊆ Finset.range P := by
      intro k hk; rcases Finset.mem_image.mp hk with ⟨i, _, rfl⟩
      exact Finset.mem_range.mpr (Nat.mod_lt _ hP0)
    have hcard : #(Finset.range P) ≤ #((Finset.range P).image (fun i : ℕ ↦ (a * i) % P)) := by
      rw [Finset.card_image_of_injOn hinj]
    calc ∑ i ∈ Finset.range P, u ^ i
        = ∑ i ∈ Finset.range P, z ^ ((a * i) % P) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp [u]; rw [← pow_mul, hzp_mod]
      _ = ∑ j ∈ (Finset.range P).image (fun i : ℕ ↦ (a * i) % P), z ^ j := by
          rw [Finset.sum_image hinj]
      _ = ∑ j ∈ Finset.range P, z ^ j := by rw [Finset.eq_of_subset_of_card_le himg_sub hcard]
      _ = 0 := cyclotomicZ_geom_sum P
  have hzr : ∀ r : ℕ, (cyclotomicZ P) ^ (a * r) = u ^ r := fun r ↦ by
    dsimp [u]; rw [pow_mul]
  have htel : (u - 1) * ∑ r ∈ Finset.Ico 1 P, (r : ℚ) • u ^ r =
      (P : ℚ) • (1 : CyclotomicQuot P) := by
    rw [sum_Ico_one_eq_range hP0 _ (by simp), sub_mul, one_mul, Finset.mul_sum]
    have hmul_term : ∀ r ∈ Finset.range P, u * ((r : ℚ) • u ^ r) = (r : ℚ) • u ^ (r + 1) :=
      fun r _ ↦ by rw [Algebra.mul_smul_comm, pow_succ']
    rw [Finset.sum_congr rfl hmul_term]
    have hPm : (P - 1) + 1 = P := Nat.sub_add_cancel hP
    have hrange : Finset.range P = Finset.range ((P - 1) + 1) := by rw [hPm]
    rw [hrange, Finset.sum_range_succ, Finset.sum_range_succ', Nat.cast_zero, zero_smul,
      add_zero]
    have hsplit : ∑ r ∈ Finset.range (P - 1), ((r + 1 : ℕ) : ℚ) • u ^ (r + 1) =
        ∑ r ∈ Finset.range (P - 1), (r : ℚ) • u ^ (r + 1) +
          ∑ r ∈ Finset.range (P - 1), u ^ (r + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
    have hu_tail : ∑ r ∈ Finset.range (P - 1), u ^ (r + 1) = -1 := by
      have h1 := hsum_u
      rw [hrange, Finset.sum_range_succ', pow_zero] at h1
      exact eq_neg_of_add_eq_zero_left h1
    rw [hsplit, hPm, hu_tail]
    have hdiff :
        (∑ r ∈ Finset.range (P - 1), (r : ℚ) • u ^ (r + 1) + ((P - 1 : ℕ) : ℚ) • u ^ P) -
          (∑ r ∈ Finset.range (P - 1), (r : ℚ) • u ^ (r + 1) + (-1)) =
        ((P - 1 : ℕ) : ℚ) • u ^ P + 1 := by abel
    rw [hdiff, huP, Nat.cast_sub hP, Nat.cast_one, sub_smul, one_smul, sub_add_cancel]
  rw [invApprox_def]
  simp_rw [hzr]
  rw [mul_smul_comm, htel, smul_smul, inv_mul_cancel₀ hPQ, one_smul]

/-- Complex root-of-unity specialization of `inverse_formula_cyclotomic`: for `1 ≤ P`,
`Nat.Coprime a P`, and `z ^ P = 1` with `z ≠ 1`,
`(z^a - 1)⁻¹ = P⁻¹ ∑_{r=1}^{P-1} r z^{ar}`. -/
theorem complex_inv_pow_sub_one {P a : ℕ} (hP : 1 ≤ P) (hcop : Nat.Coprime a P)
    {z : ℂ} (hz : z ^ P = 1) (hz1 : z ≠ 1) :
    (z ^ a - 1)⁻¹ = (P : ℂ)⁻¹ * ∑ r ∈ Finset.Ico 1 P, (r : ℂ) * z ^ (a * r) := by
  have heq := congrArg (cyclotomicEval P z hz hz1) (inverse_formula_cyclotomic hP hcop)
  rw [map_mul, map_sub, map_pow, map_one, cyclotomicEval_cyclotomicZ] at heq
  have hval : cyclotomicEval P z hz hz1 (invApprox P a) =
      (P : ℂ)⁻¹ * ∑ r ∈ Finset.Ico 1 P, (r : ℂ) * z ^ (a * r) := by
    rw [invApprox_def, map_smul, map_sum, Rat.smul_def, Rat.cast_inv, Rat.cast_natCast]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_smul, map_pow, cyclotomicEval_cyclotomicZ, Rat.smul_def, Rat.cast_natCast]
  rw [hval] at heq
  exact inv_eq_of_mul_eq_one_right heq

/-! ### Square-family parameters, trace splitting, and `D_1` cancellation -/

/-- First square-family frequency `α₁ = ℓ^2 + ℓ - 1`. -/
def sqAlpha1 (l : ℕ) : ℕ := l ^ 2 + l - 1

theorem sqAlpha1_def (l : ℕ) : sqAlpha1 l = l ^ 2 + l - 1 := (rfl)

/-- Second square-family frequency `α₂ = 2ℓ - 1`. -/
def sqAlpha2 (l : ℕ) : ℕ := 2 * l - 1

theorem sqAlpha2_def (l : ℕ) : sqAlpha2 l = 2 * l - 1 := (rfl)

/-- Exponent `e(a) = (a + 1) / 2` for odd `a`. -/
def halfAddOne (a : ℕ) : ℕ := (a + 1) / 2

theorem halfAddOne_def (a : ℕ) : halfAddOne a = (a + 1) / 2 := (rfl)

/-- Exponent `f(a) = (a + 3) / 2` for odd `a`. -/
def halfAddThree (a : ℕ) : ℕ := (a + 3) / 2

theorem halfAddThree_def (a : ℕ) : halfAddThree a = (a + 3) / 2 := (rfl)

/-- Cubic trace term `D_3(ℓ) = τ_P(z^{f(α₁)} I_{α₁} I₁^3 - z^{f(α₂)} I_{α₂} I₁^3)` with
`P = ℓ^2`. -/
def D3Trace (l : ℕ) : ℚ :=
  let P := l ^ 2
  let z := cyclotomicZ P
  cyclotomicTrace P
    (z ^ halfAddThree (sqAlpha1 l) * invApprox P (sqAlpha1 l) * invApprox P 1 ^ 3 -
      z ^ halfAddThree (sqAlpha2 l) * invApprox P (sqAlpha2 l) * invApprox P 1 ^ 3)

theorem D3Trace_def (l : ℕ) :
    D3Trace l =
      let P := l ^ 2
      let z := cyclotomicZ P
      cyclotomicTrace P
        (z ^ halfAddThree (sqAlpha1 l) * invApprox P (sqAlpha1 l) * invApprox P 1 ^ 3 -
          z ^ halfAddThree (sqAlpha2 l) * invApprox P (sqAlpha2 l) * invApprox P 1 ^ 3) :=
  (rfl)

/-- Linear trace term `D_1(ℓ) = τ_P(z^{e(α₁)} I_{α₁} I₁ - z^{e(α₂)} I_{α₂} I₁)` with
`P = ℓ^2`. -/
def D1Trace (l : ℕ) : ℚ :=
  let P := l ^ 2
  let z := cyclotomicZ P
  cyclotomicTrace P
    (z ^ halfAddOne (sqAlpha1 l) * invApprox P (sqAlpha1 l) * invApprox P 1 -
      z ^ halfAddOne (sqAlpha2 l) * invApprox P (sqAlpha2 l) * invApprox P 1)

theorem D1Trace_def (l : ℕ) :
    D1Trace l =
      let P := l ^ 2
      let z := cyclotomicZ P
      cyclotomicTrace P
        (z ^ halfAddOne (sqAlpha1 l) * invApprox P (sqAlpha1 l) * invApprox P 1 -
          z ^ halfAddOne (sqAlpha2 l) * invApprox P (sqAlpha2 l) * invApprox P 1) :=
  (rfl)

private theorem sqAlpha1_odd {l : ℕ} (hl_odd : Odd l) : Odd (sqAlpha1 l) := by
  rcases hl_odd with ⟨k, rfl⟩
  rw [sqAlpha1_def]
  refine ⟨2 * k ^ 2 + 3 * k, ?_⟩
  have hsq : (2 * k + 1) ^ 2 = 4 * k ^ 2 + 4 * k + 1 := by ring
  rw [hsq]; omega

private theorem sqAlpha2_odd {l : ℕ} (hl : 1 ≤ l) : Odd (sqAlpha2 l) := by
  rw [sqAlpha2_def]; exact ⟨l - 1, by omega⟩

private theorem sqAlpha1_coprime {l : ℕ} (hl : 1 ≤ l) :
    Nat.Coprime (sqAlpha1 l) (l ^ 2) := by
  rw [sqAlpha1_def, Nat.coprime_pow_right_iff (by decide)]
  refine Nat.Coprime.symm (Nat.coprime_of_dvd fun p hp hpl hpa ↦ ?_)
  have hle : 1 ≤ l ^ 2 + l := Nat.le_add_left_of_le hl
  have hd : p ∣ l ^ 2 + l := dvd_add (dvd_pow hpl (by decide)) hpl
  rw [← Nat.sub_add_cancel hle] at hd
  exact hp.not_dvd_one ((Nat.dvd_add_iff_right hpa).mpr hd)

private theorem sqAlpha2_coprime {l : ℕ} (hl : 1 ≤ l) :
    Nat.Coprime (sqAlpha2 l) (l ^ 2) := by
  rw [sqAlpha2_def, Nat.coprime_pow_right_iff (by decide)]
  refine Nat.Coprime.symm (Nat.coprime_of_dvd fun p hp hpl hpa ↦ ?_)
  have hd : p ∣ 2 * l := dvd_mul_of_dvd_right hpl 2
  rw [← Nat.sub_add_cancel (by omega : 1 ≤ 2 * l)] at hd
  exact hp.not_dvd_one ((Nat.dvd_add_iff_right hpa).mpr hd)

private theorem cyclotomicEval_invApprox {P a : ℕ} (hP : 1 ≤ P)
    (hcop : Nat.Coprime a P) {z : ℂ} (hz : z ^ P = 1) (hz1 : z ≠ 1) :
    cyclotomicEval P z hz hz1 (invApprox P a) = (z ^ a - 1)⁻¹ := by
  rw [complex_inv_pow_sub_one hP hcop hz hz1, invApprox_def, map_smul, map_sum,
    Rat.smul_def, Rat.cast_inv, Rat.cast_natCast]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_smul, map_pow, cyclotomicEval_cyclotomicZ, Rat.smul_def, Rat.cast_natCast]

private theorem cyclotomicEval_traceDiff {P e₁ e₂ a₁ a₂ k : ℕ} (hP : 1 ≤ P)
    (hcop₁ : Nat.Coprime a₁ P) (hcop₂ : Nat.Coprime a₂ P)
    {z : ℂ} (hz : z ^ P = 1) (hz1 : z ≠ 1) :
    cyclotomicEval P z hz hz1
      ((cyclotomicZ P) ^ e₁ * invApprox P a₁ * invApprox P 1 ^ k -
        (cyclotomicZ P) ^ e₂ * invApprox P a₂ * invApprox P 1 ^ k) =
      z ^ e₁ * ((z ^ a₁ - 1)⁻¹ * (z - 1)⁻¹ ^ k) -
        z ^ e₂ * ((z ^ a₂ - 1)⁻¹ * (z - 1)⁻¹ ^ k) := by
  have hI1 := cyclotomicEval_invApprox hP (Nat.coprime_one_left P) hz hz1
  rw [pow_one] at hI1
  simp only [map_sub, map_mul, map_pow, cyclotomicEval_cyclotomicZ, hI1,
    cyclotomicEval_invApprox hP hcop₁ hz hz1,
    cyclotomicEval_invApprox hP hcop₂ hz hz1]
  ring

/-- Decomposition `S_P(α₁) - S_P(α₂) = 32 D_3(ℓ) + 4 D_1(ℓ)` for odd `ℓ ≥ 5` (`P = ℓ^2`). -/
theorem trigTraceSum_sub_eq_D3_D1 {l : ℕ} (hl_odd : Odd l) (hl : 5 ≤ l) :
    trigTraceSum (l ^ 2) (sqAlpha1 l) - trigTraceSum (l ^ 2) (sqAlpha2 l) =
      32 * (D3Trace l : ℝ) + 4 * (D1Trace l : ℝ) := by
  apply Complex.ofReal_injective
  let P : ℕ := l ^ 2
  have hP1 : 1 ≤ P := by dsimp [P]; nlinarith
  have ha1_cop : Nat.Coprime (sqAlpha1 l) P := sqAlpha1_coprime (by omega)
  have ha2_cop : Nat.Coprime (sqAlpha2 l) P := sqAlpha2_coprime (by omega)
  have ha1_oddZ : Odd (sqAlpha1 l : ℤ) := by
    rcases sqAlpha1_odd hl_odd with ⟨k, hk⟩
    have h : (sqAlpha1 l : ℤ) = ((2 * k + 1 : ℕ) : ℤ) := congrArg Nat.cast hk
    push_cast at h; exact ⟨k, h⟩
  have ha2_oddZ : Odd (sqAlpha2 l : ℤ) := by
    rcases sqAlpha2_odd (show 1 ≤ l by omega) with ⟨k, hk⟩
    have h : (sqAlpha2 l : ℤ) = ((2 * k + 1 : ℕ) : ℤ) := congrArg Nat.cast hk
    push_cast at h; exact ⟨k, h⟩
  have hS1 := SP_cyclotomic_trace_form hl_odd.pow ha1_oddZ (Nat.isCoprime_iff_coprime.mpr ha1_cop)
  have hS2 := SP_cyclotomic_trace_form hl_odd.pow ha2_oddZ (Nat.isCoprime_iff_coprime.mpr ha2_cop)
  dsimp only at hS1 hS2
  rw [Complex.ofReal_sub, hS1, hS2, ← Finset.sum_sub_distrib]
  simp only [show ((sqAlpha1 l : ℤ) + 1) / 2 = (halfAddOne (sqAlpha1 l) : ℤ) by
      rw [halfAddOne_def]; omega,
    show ((sqAlpha1 l : ℤ) + 3) / 2 = (halfAddThree (sqAlpha1 l) : ℤ) by
      rw [halfAddThree_def]; omega,
    show ((sqAlpha2 l : ℤ) + 1) / 2 = (halfAddOne (sqAlpha2 l) : ℤ) by
      rw [halfAddOne_def]; omega,
    show ((sqAlpha2 l : ℤ) + 3) / 2 = (halfAddThree (sqAlpha2 l) : ℤ) by
      rw [halfAddThree_def]; omega,
    zpow_natCast]
  let g3 : ℂ → ℂ := fun z ↦
    z ^ halfAddThree (sqAlpha1 l) * ((z ^ sqAlpha1 l - 1)⁻¹ * (z - 1)⁻¹ ^ 3) -
      z ^ halfAddThree (sqAlpha2 l) * ((z ^ sqAlpha2 l - 1)⁻¹ * (z - 1)⁻¹ ^ 3)
  let g1 : ℂ → ℂ := fun z ↦
    z ^ halfAddOne (sqAlpha1 l) * ((z ^ sqAlpha1 l - 1)⁻¹ * (z - 1)⁻¹) -
      z ^ halfAddOne (sqAlpha2 l) * ((z ^ sqAlpha2 l - 1)⁻¹ * (z - 1)⁻¹)
  have hg3 : ∀ z : ℂ, (hz : z ^ P = 1) → (hz1 : z ≠ 1) →
      cyclotomicEval P z hz hz1
        ((cyclotomicZ P) ^ halfAddThree (sqAlpha1 l) * invApprox P (sqAlpha1 l) *
            invApprox P 1 ^ 3 -
          (cyclotomicZ P) ^ halfAddThree (sqAlpha2 l) * invApprox P (sqAlpha2 l) *
            invApprox P 1 ^ 3) = g3 z := fun z hz hz1 ↦
    cyclotomicEval_traceDiff hP1 ha1_cop ha2_cop hz hz1
  have hg1 : ∀ z : ℂ, (hz : z ^ P = 1) → (hz1 : z ≠ 1) →
      cyclotomicEval P z hz hz1
        ((cyclotomicZ P) ^ halfAddOne (sqAlpha1 l) * invApprox P (sqAlpha1 l) * invApprox P 1 -
          (cyclotomicZ P) ^ halfAddOne (sqAlpha2 l) * invApprox P (sqAlpha2 l) *
            invApprox P 1) = g1 z := fun z hz hz1 ↦ by
    simpa [pow_one] using
      cyclotomicEval_traceDiff (k := 1) hP1 ha1_cop ha2_cop hz hz1
  trans (32 * ∑ j ∈ Finset.Ico 1 P, g3 (Complex.exp (2 * Real.pi * Complex.I * j / P)) +
      4 * ∑ j ∈ Finset.Ico 1 P, g1 (Complex.exp (2 * Real.pi * Complex.I * j / P)))
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [g3, g1]; simp only [div_eq_mul_inv, mul_inv, inv_pow]; ring
  · rw [sum_Ico_eq_cyclotomicTrace (by omega) _ g3 hg3,
      sum_Ico_eq_cyclotomicTrace (by omega) _ g1 hg1]
    simp only [D3Trace_def, D1Trace_def, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_ratCast]
    rfl

private theorem sum_Ico_ite_dvd_eq {P M : ℕ} (hP : 0 < P) :
    (∑ s ∈ Finset.Ico 1 P, if P ∣ M + s then (s : ℚ) else 0) =
      (((-(M : ℤ) % (P : ℤ)).toNat : ℚ)) := by
  let m : ℕ := (-(M : ℤ) % (P : ℤ)).toNat
  have hm_nonneg : 0 ≤ -(M : ℤ) % (P : ℤ) := Int.emod_nonneg _ (Nat.cast_ne_zero.mpr hP.ne')
  have hm_ltZ : -(M : ℤ) % (P : ℤ) < (P : ℤ) := Int.emod_lt_of_pos _ (Nat.cast_pos.mpr hP)
  have hm_lt : m < P := by dsimp [m]; omega
  have hm_Z : (m : ℤ) = -(M : ℤ) % (P : ℤ) := Int.toNat_of_nonneg hm_nonneg
  have hdvd_m : P ∣ M + m := by
    rw [← Int.natCast_dvd_natCast, Int.dvd_iff_emod_eq_zero, Nat.cast_add, hm_Z,
      Int.add_emod, Int.emod_emod, ← Int.add_emod, add_neg_cancel, Int.zero_emod]
  by_cases hm0 : m = 0
  · change _ = (m : ℚ)
    rw [hm0, Nat.cast_zero]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    rcases Finset.mem_Ico.mp hs with ⟨hs1, hsP⟩
    rw [hm0, add_zero] at hdvd_m
    refine ite_eq_right_iff.mpr fun hdvd_s ↦ ?_
    have hle : P ≤ s := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right hdvd_m).mp hdvd_s)
    omega
  · have hm_mem : m ∈ Finset.Ico 1 P := Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hm0, hm_lt⟩
    change _ = (m : ℚ)
    rw [Finset.sum_eq_single m]
    · exact ite_eq_left_iff.mpr (fun h ↦ absurd hdvd_m h)
    · intro s hs hne
      refine ite_eq_right_iff.mpr fun hdvd_s ↦ ?_
      refine absurd (eq_of_dvd_sub_lt (Finset.mem_Ico.mp hs).2 hm_lt ?_) hne
      simpa using Int.dvd_sub (Int.natCast_dvd_natCast.mpr hdvd_s)
        (Int.natCast_dvd_natCast.mpr hdvd_m)
    · intro hna; exact absurd hm_mem hna

private theorem trace_zpow_mul_invApprox_mul_invApprox_one {P : ℕ} (hP : 0 < P) (e a : ℕ) :
    cyclotomicTrace P ((cyclotomicZ P) ^ e * invApprox P a * invApprox P 1) =
      (P : ℚ)⁻¹ *
        ∑ r ∈ Finset.Ico 1 P,
          (r : ℚ) * ((((-(e : ℤ) - (a : ℤ) * (r : ℤ)) % (P : ℤ)).toNat : ℚ)) -
        (P : ℚ)⁻¹ ^ 2 * ∑ r ∈ Finset.Ico 1 P, ∑ s ∈ Finset.Ico 1 P, (r * s : ℚ) := by
  have hPQ : (P : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
  rw [invApprox_def, invApprox_def]
  have hexp : (cyclotomicZ P) ^ e *
      ((P : ℚ)⁻¹ • ∑ r ∈ Finset.Ico 1 P, (r : ℚ) • (cyclotomicZ P) ^ (a * r)) *
      ((P : ℚ)⁻¹ • ∑ s ∈ Finset.Ico 1 P, (s : ℚ) • (cyclotomicZ P) ^ (1 * s)) =
      ((P : ℚ)⁻¹ ^ 2) • ∑ r ∈ Finset.Ico 1 P, ∑ s ∈ Finset.Ico 1 P,
        ((r * s : ℕ) : ℚ) • (cyclotomicZ P) ^ (e + a * r + s) := by
    have hsmul : (cyclotomicZ P) ^ e *
        ((P : ℚ)⁻¹ • ∑ r ∈ Finset.Ico 1 P, (r : ℚ) • (cyclotomicZ P) ^ (a * r)) *
        ((P : ℚ)⁻¹ • ∑ s ∈ Finset.Ico 1 P, (s : ℚ) • (cyclotomicZ P) ^ (1 * s)) =
        ((P : ℚ)⁻¹ ^ 2) • ((cyclotomicZ P) ^ e *
          (∑ r ∈ Finset.Ico 1 P, (r : ℚ) • (cyclotomicZ P) ^ (a * r)) *
          (∑ s ∈ Finset.Ico 1 P, (s : ℚ) • (cyclotomicZ P) ^ (1 * s))) := by
      simp only [Algebra.mul_smul_comm, smul_mul_assoc, smul_smul, sq]
    rw [hsmul]
    congr 1
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [one_mul, Algebra.mul_smul_comm, smul_mul_assoc, smul_smul, ← pow_add,
      Nat.cast_mul]
    congr 1; ring
  rw [hexp, map_smul, map_sum, smul_eq_mul]
  have hinner : ∀ r ∈ Finset.Ico 1 P,
      cyclotomicTrace P
        (∑ s ∈ Finset.Ico 1 P, ((r * s : ℕ) : ℚ) • (cyclotomicZ P) ^ (e + a * r + s)) =
      (P : ℚ) * ((r : ℚ) * ((((-(e : ℤ) - (a : ℤ) * (r : ℤ)) % (P : ℤ)).toNat : ℚ))) -
        ∑ s ∈ Finset.Ico 1 P, (r * s : ℚ) := by
    intro r _
    rw [map_sum]
    have hterm : ∀ s ∈ Finset.Ico 1 P,
        cyclotomicTrace P (((r * s : ℕ) : ℚ) • (cyclotomicZ P) ^ (e + a * r + s)) =
          (P : ℚ) * (r : ℚ) * (if P ∣ e + a * r + s then (s : ℚ) else 0) - (r * s : ℚ) := by
      intro s _
      rw [map_smul, smul_eq_mul, cyclotomicTrace_zpow, Nat.cast_mul]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_Ico_ite_dvd_eq hP]
    simp only [Nat.cast_add, Nat.cast_mul, neg_add_rev, add_comm (-(a * r : ℤ)), ← sub_eq_add_neg]
    ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_sub,
    show (P : ℚ)⁻¹ ^ 2 * ((P : ℚ) * ∑ r ∈ Finset.Ico 1 P, (r : ℚ) *
      ((((-(e : ℤ) - (a : ℤ) * (r : ℤ)) % (P : ℤ)).toNat : ℚ))) =
    (P : ℚ)⁻¹ * ∑ r ∈ Finset.Ico 1 P, (r : ℚ) *
      ((((-(e : ℤ) - (a : ℤ) * (r : ℤ)) % (P : ℤ)).toNat : ℚ)) by field_simp [hPQ]]

private theorem add_mul_lt_sq {N n y : ℕ} (hn : n < N) (hy : y < N) : n + N * y < N ^ 2 := by
  calc n + N * y < N + N * y := Nat.add_lt_add_right hn _
    _ = N * (y + 1) := by ring
    _ ≤ N * N := Nat.mul_le_mul_left N hy
    _ = N ^ 2 := (sq N).symm

private theorem D1_mod_alpha1 {N t n : ℕ} (hN_odd : Odd N) (hN : 1 ≤ N) (hn : n < N) :
    (((-(halfAddOne (sqAlpha1 N) : ℤ) - (sqAlpha1 N : ℤ) * ((N * t + n : ℕ) : ℤ)) %
        ((N ^ 2 : ℕ) : ℤ)).toNat) =
      n + N * ((((t : ℤ) - (n : ℤ) - (halfAddOne N : ℤ)) % (N : ℤ)).toNat) := by
  let h : ℕ := halfAddOne N
  let y : ℕ := (((t : ℤ) - (n : ℤ) - (h : ℤ)) % (N : ℤ)).toNat
  have hN0Z : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hy_Z : (y : ℤ) = ((t : ℤ) - (n : ℤ) - (h : ℤ)) % (N : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hN0Z)
  have hy_lt : y < N := Int.ofNat_lt.mp (by
    rw [hy_Z]; exact Int.emod_lt_of_pos _ (Nat.cast_pos.mpr (by omega)))
  have h2h : 2 * h = N + 1 := by
    rcases hN_odd with ⟨k, rfl⟩
    rw [show h = halfAddOne (2 * k + 1) from rfl, halfAddOne_def]; omega
  have hle1 : 1 ≤ N ^ 2 + N := Nat.le_add_left_of_le hN
  have he1 : halfAddOne (sqAlpha1 N) = N * h := by
    have h1 : sqAlpha1 N + 1 = N * (N + 1) := by
      rw [sqAlpha1_def, Nat.sub_add_cancel hle1]; ring
    rw [halfAddOne_def, h1, ← h2h, show N * (2 * h) = 2 * (N * h) by ring,
      Nat.mul_div_right _ (by decide)]
  have ha1Z : (sqAlpha1 N : ℤ) = (N : ℤ) ^ 2 + (N : ℤ) - 1 := by
    rw [sqAlpha1_def, Nat.cast_sub hle1]; push_cast; ring
  have hdvd : ((N ^ 2 : ℕ) : ℤ) ∣
      ((n + N * y : ℤ) - (-(halfAddOne (sqAlpha1 N) : ℤ) -
        (sqAlpha1 N : ℤ) * ((N * t + n : ℕ) : ℤ))) := by
    rcases Int.modEq_iff_dvd.mp (by rw [hy_Z, Int.emod_emod] :
        ((t : ℤ) - (n : ℤ) - (h : ℤ)) % (N : ℤ) = (y : ℤ) % (N : ℤ)) with ⟨q, hq⟩
    have hy_eq : (y : ℤ) = (t : ℤ) - (n : ℤ) - (h : ℤ) + (N : ℤ) * q := by linarith
    refine ⟨(t : ℤ) + (N : ℤ) * (t : ℤ) + (n : ℤ) + q, ?_⟩
    rw [he1, ha1Z]; push_cast; rw [hy_eq]; ring
  have heq := emod_eq_of_dvd_sub_lt (by positivity)
    (by exact_mod_cast add_mul_lt_sq hn hy_lt) hdvd
  have hy_def : y = (((t : ℤ) - (n : ℤ) - (h : ℤ)) % (N : ℤ)).toNat := rfl
  rw [heq, ← hy_def]
  exact Nat.cast_injective (R := ℤ) (Int.toNat_of_nonneg (by positivity))

private theorem D1_mod_alpha2 {N t n : ℕ} (hN : 1 ≤ N) (hn : n < N) :
    (((-(halfAddOne (sqAlpha2 N) : ℤ) - (sqAlpha2 N : ℤ) * ((N * t + n : ℕ) : ℤ)) %
        ((N ^ 2 : ℕ) : ℤ)).toNat) =
      n + N * ((((t : ℤ) - 2 * (n : ℤ) - 1) % (N : ℤ)).toNat) := by
  let y : ℕ := (((t : ℤ) - 2 * (n : ℤ) - 1) % (N : ℤ)).toNat
  have hN0Z : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hy_Z : (y : ℤ) = ((t : ℤ) - 2 * (n : ℤ) - 1) % (N : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hN0Z)
  have hy_lt : y < N := Int.ofNat_lt.mp (by
    rw [hy_Z]; exact Int.emod_lt_of_pos _ (Nat.cast_pos.mpr (by omega)))
  have he2 : halfAddOne (sqAlpha2 N) = N := by rw [halfAddOne_def, sqAlpha2_def]; omega
  have ha2Z : (sqAlpha2 N : ℤ) = 2 * (N : ℤ) - 1 := by rw [sqAlpha2_def]; omega
  have hdvd : ((N ^ 2 : ℕ) : ℤ) ∣
      ((n + N * y : ℤ) - (-(halfAddOne (sqAlpha2 N) : ℤ) -
        (sqAlpha2 N : ℤ) * ((N * t + n : ℕ) : ℤ))) := by
    rcases Int.modEq_iff_dvd.mp (by rw [hy_Z, Int.emod_emod] :
        ((t : ℤ) - 2 * (n : ℤ) - 1) % (N : ℤ) = (y : ℤ) % (N : ℤ)) with ⟨q, hq⟩
    have hy_eq : (y : ℤ) = (t : ℤ) - 2 * (n : ℤ) - 1 + (N : ℤ) * q := by linarith
    refine ⟨2 * (t : ℤ) + q, ?_⟩
    rw [he2, ha2Z]; push_cast; rw [hy_eq]; ring
  have heq := emod_eq_of_dvd_sub_lt (by positivity)
    (by exact_mod_cast add_mul_lt_sq hn hy_lt) hdvd
  have hy_def : y = (((t : ℤ) - 2 * (n : ℤ) - 1) % (N : ℤ)).toNat := rfl
  rw [heq, ← hy_def]
  exact Nat.cast_injective (R := ℤ) (Int.toNat_of_nonneg (by positivity))

private theorem sum_range_sq_eq_double_sum (N : ℕ) (f : ℕ → ℚ) :
    ∑ r ∈ Finset.range (N ^ 2), f r =
      ∑ t ∈ Finset.range N, ∑ n ∈ Finset.range N, f (N * t + n) := by
  by_cases hN0 : N = 0
  · subst hN0; simp
  · have hN : 0 < N := Nat.pos_of_ne_zero hN0
    rw [← Finset.sum_product']
    refine Finset.sum_nbij' (fun r ↦ (r / N, r % N)) (fun p ↦ N * p.1 + p.2) ?_ ?_ ?_ ?_ ?_
    · intro r hr
      rw [Finset.mem_range] at hr
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨Nat.div_lt_of_lt_mul (by rwa [← sq]), Nat.mod_lt r hN⟩
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      rw [Finset.mem_range] at hp1 hp2 ⊢
      nlinarith
    · intro r _; exact Nat.div_add_mod r N
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨_, hp2⟩
      rw [Finset.mem_range] at hp2
      ext
      · dsimp; rw [Nat.mul_add_div hN, Nat.div_eq_of_lt hp2, add_zero]
      · dsimp; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hp2]
    · intro r _; rw [Nat.div_add_mod]

private theorem sum_range_zmod_val {N : ℕ} [NeZero N] (f : ℕ → ℚ) :
    ∑ k ∈ Finset.range N, f k = ∑ x : ZMod N, f x.val := by
  refine Finset.sum_nbij' (fun k ↦ (k : ZMod N)) (fun x : ZMod N ↦ x.val) ?_ ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro x _; exact Finset.mem_range.mpr (ZMod.val_lt x)
  · intro k hk; exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)
  · intro x _; exact ZMod.natCast_zmod_val x
  · intro k hk; rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)]

private theorem zmod_val_intCast_rat {N : ℕ} [NeZero N] (hN : 0 < N) (x : ℤ) :
    ((x % (N : ℤ)).toNat : ℚ) = ((x : ZMod N).val : ℚ) := by
  congr 1
  exact Nat.cast_injective (R := ℤ) (by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (Nat.cast_ne_zero.mpr hN.ne')), ZMod.val_intCast])

/-- **Proposition (`prop:D1-cancellation`).** For every odd integer `ℓ ≥ 5`, `D_1(ℓ) = 0`. -/
theorem D1_cancellation {l : ℕ} (hl_odd : Odd l) (hl : 5 ≤ l) : D1Trace l = 0 := by
  let P : ℕ := l ^ 2
  have hP : 0 < P := by dsimp [P]; nlinarith
  have hl1 : 1 ≤ l := by omega
  have : NeZero l := ⟨by omega⟩
  rw [D1Trace_def, map_sub,
    trace_zpow_mul_invApprox_mul_invApprox_one hP,
    trace_zpow_mul_invApprox_mul_invApprox_one hP]
  have hsub : ∀ a b c : ℚ, (a - c) - (b - c) = a - b := fun _ _ _ ↦ by ring
  rw [hsub, ← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  rw [sum_Ico_one_eq_range hP _ (by simp), show P = l ^ 2 from rfl,
    sum_range_sq_eq_double_sum]
  have hmod1 : ∀ n t : ℕ,
      ((((t : ℤ) - (n : ℤ) - (halfAddOne l : ℤ)) % (l : ℤ)).toNat : ℚ) =
        (((t : ZMod l) - ((n : ZMod l) + (halfAddOne l : ZMod l))).val : ℚ) := fun n t ↦ by
    rw [zmod_val_intCast_rat (by omega : 0 < l)]; congr 2; push_cast; ring
  have hmod2 : ∀ n t : ℕ,
      ((((t : ℤ) - 2 * (n : ℤ) - 1) % (l : ℤ)).toNat : ℚ) =
        (((t : ZMod l) - (2 * (n : ZMod l) + 1)).val : ℚ) := fun n t ↦ by
    rw [zmod_val_intCast_rat (by omega : 0 < l)]; congr 2; push_cast; ring
  have hswap :
      ∑ t ∈ Finset.range l, ∑ n ∈ Finset.range l,
        ((l * t + n : ℕ) : ℚ) *
          (((((-(halfAddOne (sqAlpha1 l) : ℤ) - (sqAlpha1 l : ℤ) * ((l * t + n : ℕ) : ℤ)) %
              ((l ^ 2 : ℕ) : ℤ)).toNat : ℚ)) -
           ((((-(halfAddOne (sqAlpha2 l) : ℤ) - (sqAlpha2 l : ℤ) * ((l * t + n : ℕ) : ℤ)) %
              ((l ^ 2 : ℕ) : ℤ)).toNat : ℚ))) =
      (l : ℚ) * ∑ n ∈ Finset.range l, ∑ t ∈ Finset.range l,
        ((l : ℚ) * (t : ℚ) + (n : ℚ)) *
          ((((t : ZMod l) - ((n : ZMod l) + (halfAddOne l : ZMod l))).val : ℚ) -
           (((t : ZMod l) - (2 * (n : ZMod l) + 1)).val : ℚ)) := by
    rw [Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [D1_mod_alpha1 hl_odd hl1 (Finset.mem_range.mp hn),
      D1_mod_alpha2 hl1 (Finset.mem_range.mp hn)]
    push_cast
    rw [hmod1, hmod2]
    ring
  rw [hswap]
  suffices hzero :
      ∑ n ∈ Finset.range l, ∑ t ∈ Finset.range l,
        ((l : ℚ) * (t : ℚ) + (n : ℚ)) *
          ((((t : ZMod l) - ((n : ZMod l) + (halfAddOne l : ZMod l))).val : ℚ) -
           (((t : ZMod l) - (2 * (n : ZMod l) + 1)).val : ℚ)) = 0 by
    rw [hzero, mul_zero, mul_zero]
  have hz_sum :
      (∑ n ∈ Finset.range l, ∑ t ∈ Finset.range l,
        ((l : ℚ) * (t : ℚ) + (n : ℚ)) *
          ((((t : ZMod l) - ((n : ZMod l) + (halfAddOne l : ZMod l))).val : ℚ) -
           (((t : ZMod l) - (2 * (n : ZMod l) + 1)).val : ℚ))) =
      ∑ n : ZMod l, ∑ t : ZMod l,
        ((l : ℚ) * (t.val : ℚ) + (n.val : ℚ)) *
          (((t - (n + (halfAddOne l : ZMod l))).val : ℚ) -
           ((t - (2 * n + 1)).val : ℚ)) := by
    rw [sum_range_zmod_val]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [sum_range_zmod_val]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [hz_sum]
  let G : ZMod l → ℚ := fun c ↦ ∑ t : ZMod l, (t.val : ℚ) * ((t - c).val : ℚ)
  have hZmod_const : ∀ c : ZMod l, ∑ t : ZMod l, ((t - c).val : ℚ) = ∑ u : ZMod l, (u.val : ℚ) :=
    fun c ↦ Equiv.sum_comp (Equiv.subRight c) (fun u : ZMod l ↦ (u.val : ℚ))
  have hsplit_n : ∀ n : ZMod l,
      (∑ t : ZMod l, ((l : ℚ) * (t.val : ℚ) + (n.val : ℚ)) *
        (((t - (n + (halfAddOne l : ZMod l))).val : ℚ) - ((t - (2 * n + 1)).val : ℚ))) =
      (l : ℚ) * (G (n + (halfAddOne l : ZMod l)) - G (2 * n + 1)) := fun n ↦ by
    have hexp : ∀ t : ZMod l,
        ((l : ℚ) * (t.val : ℚ) + (n.val : ℚ)) *
          (((t - (n + (halfAddOne l : ZMod l))).val : ℚ) - ((t - (2 * n + 1)).val : ℚ)) =
        (l : ℚ) * ((t.val : ℚ) * ((t - (n + (halfAddOne l : ZMod l))).val : ℚ) -
            (t.val : ℚ) * ((t - (2 * n + 1)).val : ℚ)) +
          (n.val : ℚ) * (((t - (n + (halfAddOne l : ZMod l))).val : ℚ) -
            ((t - (2 * n + 1)).val : ℚ)) := fun _ ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      hZmod_const, sub_self, mul_zero, add_zero]
    rfl
  rw [Finset.sum_congr rfl (fun n _ ↦ hsplit_n n), ← Finset.mul_sum, Finset.sum_sub_distrib]
  let u : (ZMod l)ˣ := ((ZMod.isUnit_iff_coprime 2 l).mpr (Nat.coprime_two_left.mpr hl_odd)).unit
  let e₂ : ZMod l ≃ ZMod l :=
    { toFun := fun n ↦ (2 : ZMod l) * n + 1
      invFun := fun y ↦ (u⁻¹ : (ZMod l)ˣ) * (y - 1)
      left_inv := fun n ↦ by
        have hu : (u : ZMod l) = 2 := rfl
        calc (u⁻¹ : (ZMod l)ˣ) * ((2 : ZMod l) * n + 1 - 1)
            = ((u⁻¹ * u : (ZMod l)ˣ) : ZMod l) * n := by rw [← hu]; push_cast; ring
          _ = n := by simp
      right_inv := fun y ↦ by
        have hu : (u : ZMod l) = 2 := rfl
        calc (2 : ZMod l) * ((u⁻¹ : (ZMod l)ˣ) * (y - 1)) + 1
            = ((u * u⁻¹ : (ZMod l)ˣ) : ZMod l) * (y - 1) + 1 := by rw [← hu]; push_cast; ring
          _ = y := by simp }
  have hs1 : ∑ n : ZMod l, G (n + (halfAddOne l : ZMod l)) = ∑ x : ZMod l, G x :=
    Equiv.sum_comp (Equiv.addRight _) G
  have hs2 : ∑ n : ZMod l, G (2 * n + 1) = ∑ x : ZMod l, G x :=
    Equiv.sum_comp e₂ G
  rw [hs1, hs2, sub_self, mul_zero]

/-! ### Cubic convolution `H_P(m)`, trace reduction, and polynomial form -/

/-- The cubic convolution
`H_P(m) = ∑_{r₁, r₂, r₃ = 1}^{P-1} 1_{r₁+r₂+r₃ ≡ m (mod P)} r₁ r₂ r₃`. -/
def cubicConv (P m : ℕ) : ℕ :=
  ∑ r₁ ∈ Finset.Ico 1 P, ∑ r₂ ∈ Finset.Ico 1 P, ∑ r₃ ∈ Finset.Ico 1 P,
    if (r₁ + r₂ + r₃) % P = m % P then r₁ * r₂ * r₃ else 0

theorem cubicConv_def (P m : ℕ) :
    cubicConv P m =
      ∑ r₁ ∈ Finset.Ico 1 P, ∑ r₂ ∈ Finset.Ico 1 P, ∑ r₃ ∈ Finset.Ico 1 P,
        if (r₁ + r₂ + r₃) % P = m % P then r₁ * r₂ * r₃ else 0 :=
  (rfl)

private theorem sum_Ico_cube_ite_dvd_eq {P M : ℕ} (hP : 0 < P) :
    (∑ s₁ ∈ Finset.Ico 1 P, ∑ s₂ ∈ Finset.Ico 1 P, ∑ s₃ ∈ Finset.Ico 1 P,
      if P ∣ M + (s₁ + s₂ + s₃) then (s₁ * s₂ * s₃ : ℚ) else 0) =
      (cubicConv P (((-(M : ℤ) % (P : ℤ)).toNat)) : ℚ) := by
  rw [cubicConv_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun s₃ _ ↦ ?_
  let m : ℕ := (-(M : ℤ) % (P : ℤ)).toNat
  have hm_nonneg : 0 ≤ -(M : ℤ) % (P : ℤ) := Int.emod_nonneg _ (Nat.cast_ne_zero.mpr hP.ne')
  have hm_ltZ : -(M : ℤ) % (P : ℤ) < (P : ℤ) := Int.emod_lt_of_pos _ (Nat.cast_pos.mpr hP)
  have hm_lt : m < P := by dsimp [m]; omega
  have hm_Z : (m : ℤ) = -(M : ℤ) % (P : ℤ) := Int.toNat_of_nonneg hm_nonneg
  have hiff : P ∣ M + (s₁ + s₂ + s₃) ↔ (s₁ + s₂ + s₃) % P = m % P := by
    rw [Nat.mod_eq_of_lt hm_lt, ← Int.natCast_dvd_natCast, Nat.cast_add,
      show (M : ℤ) + ((s₁ + s₂ + s₃ : ℕ) : ℤ) =
        ((s₁ + s₂ + s₃ : ℕ) : ℤ) - (-(M : ℤ)) by ring,
      ← Int.modEq_iff_dvd]
    change (-(M : ℤ)) % (P : ℤ) = ((s₁ + s₂ + s₃ : ℕ) : ℤ) % (P : ℤ) ↔ _
    rw [← hm_Z, ← Int.natCast_emod]
    exact ⟨fun h ↦ Int.ofNat.inj h.symm, fun h ↦ by rw [h]⟩
  by_cases h1 : P ∣ M + (s₁ + s₂ + s₃)
  · have h2 := hiff.mp h1
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn),
      ite_eq_left_iff.mpr (fun hn ↦ absurd h2 hn)]
    push_cast; rfl
  · have h2 : ¬ ((s₁ + s₂ + s₃) % P = m % P) := fun hm ↦ h1 (hiff.mpr hm)
    rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h1),
      ite_eq_right_iff.mpr (fun hp ↦ absurd hp h2), Nat.cast_zero]

private theorem trace_zpow_mul_invApprox_mul_invApprox_one_cube {P : ℕ} (hP : 0 < P) (f a : ℕ) :
    cyclotomicTrace P ((cyclotomicZ P) ^ f * invApprox P a * invApprox P 1 ^ 3) =
      (P : ℚ)⁻¹ ^ 3 *
        ∑ r ∈ Finset.Ico 1 P,
          (r : ℚ) * (cubicConv P (((-(f : ℤ) - (a : ℤ) * (r : ℤ)) % (P : ℤ)).toNat) : ℚ) -
        (P : ℚ)⁻¹ ^ 4 * ∑ r ∈ Finset.Ico 1 P, ∑ s₁ ∈ Finset.Ico 1 P,
          ∑ s₂ ∈ Finset.Ico 1 P, ∑ s₃ ∈ Finset.Ico 1 P, (r * s₁ * s₂ * s₃ : ℚ) := by
  have hPQ : (P : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
  rw [invApprox_def, invApprox_def]
  have hI1_cube :
      ((P : ℚ)⁻¹ • ∑ s ∈ Finset.Ico 1 P, (s : ℚ) • (cyclotomicZ P) ^ (1 * s)) ^ 3 =
      ((P : ℚ)⁻¹ ^ 3) • ∑ s₁ ∈ Finset.Ico 1 P, ∑ s₂ ∈ Finset.Ico 1 P, ∑ s₃ ∈ Finset.Ico 1 P,
        ((s₁ * s₂ * s₃ : ℕ) : ℚ) • (cyclotomicZ P) ^ (s₁ + s₂ + s₃) := by
    rw [smul_pow]
    congr 1
    have hsq :
        (∑ s ∈ Finset.Ico 1 P, (s : ℚ) • (cyclotomicZ P) ^ (1 * s)) ^ 2 =
        ∑ s₂ ∈ Finset.Ico 1 P, ∑ s₃ ∈ Finset.Ico 1 P,
          ((s₂ * s₃ : ℕ) : ℚ) • (cyclotomicZ P) ^ (s₂ + s₃) := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s₃ _ ↦ ?_
      simp only [one_mul, Algebra.mul_smul_comm, smul_mul_assoc, smul_smul, ← pow_add,
        Nat.cast_mul]
      congr 1; ring
    rw [pow_succ', hsq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s₃ _ ↦ ?_
    simp only [one_mul, Algebra.mul_smul_comm, smul_mul_assoc, smul_smul, ← pow_add,
      Nat.cast_mul]
    congr 1 <;> ring
  have hexp :
      (cyclotomicZ P) ^ f *
        ((P : ℚ)⁻¹ • ∑ r ∈ Finset.Ico 1 P, (r : ℚ) • (cyclotomicZ P) ^ (a * r)) *
        ((P : ℚ)⁻¹ • ∑ s ∈ Finset.Ico 1 P, (s : ℚ) • (cyclotomicZ P) ^ (1 * s)) ^ 3 =
      ((P : ℚ)⁻¹ ^ 4) • ∑ r ∈ Finset.Ico 1 P, ∑ s₁ ∈ Finset.Ico 1 P,
        ∑ s₂ ∈ Finset.Ico 1 P, ∑ s₃ ∈ Finset.Ico 1 P,
          ((r * s₁ * s₂ * s₃ : ℕ) : ℚ) • (cyclotomicZ P) ^ (f + a * r + (s₁ + s₂ + s₃)) := by
    rw [hI1_cube]
    have hsmul : (cyclotomicZ P) ^ f *
        ((P : ℚ)⁻¹ • ∑ r ∈ Finset.Ico 1 P, (r : ℚ) • (cyclotomicZ P) ^ (a * r)) *
        ((P : ℚ)⁻¹ ^ 3 • ∑ s₁ ∈ Finset.Ico 1 P, ∑ s₂ ∈ Finset.Ico 1 P,
          ∑ s₃ ∈ Finset.Ico 1 P,
            ((s₁ * s₂ * s₃ : ℕ) : ℚ) • (cyclotomicZ P) ^ (s₁ + s₂ + s₃)) =
        ((P : ℚ)⁻¹ ^ 4) • ((cyclotomicZ P) ^ f *
          (∑ r ∈ Finset.Ico 1 P, (r : ℚ) • (cyclotomicZ P) ^ (a * r)) *
          (∑ s₁ ∈ Finset.Ico 1 P, ∑ s₂ ∈ Finset.Ico 1 P, ∑ s₃ ∈ Finset.Ico 1 P,
            ((s₁ * s₂ * s₃ : ℕ) : ℚ) • (cyclotomicZ P) ^ (s₁ + s₂ + s₃))) := by
      simp only [Algebra.mul_smul_comm, smul_mul_assoc, smul_smul]
      rw [show (P : ℚ)⁻¹ ^ 3 * (P : ℚ)⁻¹ = (P : ℚ)⁻¹ ^ 4 by ring]
    rw [hsmul]
    congr 1
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s₃ _ ↦ ?_
    simp only [Algebra.mul_smul_comm, smul_mul_assoc, smul_smul, ← pow_add, Nat.cast_mul]
    congr 1; ring
  rw [hexp, map_smul, map_sum, smul_eq_mul]
  have hinner : ∀ r ∈ Finset.Ico 1 P,
      cyclotomicTrace P (∑ s₁ ∈ Finset.Ico 1 P, ∑ s₂ ∈ Finset.Ico 1 P, ∑ s₃ ∈ Finset.Ico 1 P,
        ((r * s₁ * s₂ * s₃ : ℕ) : ℚ) • (cyclotomicZ P) ^ (f + a * r + (s₁ + s₂ + s₃))) =
      (P : ℚ) * ((r : ℚ) *
        (cubicConv P (((-(f : ℤ) - (a : ℤ) * (r : ℤ)) % (P : ℤ)).toNat) : ℚ)) -
        ∑ s₁ ∈ Finset.Ico 1 P, ∑ s₂ ∈ Finset.Ico 1 P, ∑ s₃ ∈ Finset.Ico 1 P,
          (r * s₁ * s₂ * s₃ : ℚ) := by
    intro r _
    have h1 :
        cyclotomicTrace P (∑ s₁ ∈ Finset.Ico 1 P, ∑ s₂ ∈ Finset.Ico 1 P, ∑ s₃ ∈ Finset.Ico 1 P,
          ((r * s₁ * s₂ * s₃ : ℕ) : ℚ) • (cyclotomicZ P) ^ (f + a * r + (s₁ + s₂ + s₃))) =
        ∑ s₁ ∈ Finset.Ico 1 P, ∑ s₂ ∈ Finset.Ico 1 P, ∑ s₃ ∈ Finset.Ico 1 P,
          ((P : ℚ) * (r : ℚ) *
            (if P ∣ f + a * r + (s₁ + s₂ + s₃) then (s₁ * s₂ * s₃ : ℚ) else 0) -
            (r * s₁ * s₂ * s₃ : ℚ)) := by
      simp only [map_sum, map_smul, smul_eq_mul, cyclotomicTrace_zpow]
      refine Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_congr rfl fun s₂ _ ↦
        Finset.sum_congr rfl fun s₃ _ ↦ ?_
      push_cast; split_ifs <;> ring
    rw [h1]
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [sum_Ico_cube_ite_dvd_eq hP, mul_assoc]
    simp only [Nat.cast_add, Nat.cast_mul, neg_add_rev, add_comm (-(a * r : ℤ)), ← sub_eq_add_neg]
  rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_sub,
    show (P : ℚ)⁻¹ ^ 4 * ((P : ℚ) * ∑ r ∈ Finset.Ico 1 P, (r : ℚ) *
      (cubicConv P (((-(f : ℤ) - (a : ℤ) * (r : ℤ)) % (P : ℤ)).toNat) : ℚ)) =
    (P : ℚ)⁻¹ ^ 3 * ∑ r ∈ Finset.Ico 1 P, (r : ℚ) *
      (cubicConv P (((-(f : ℤ) - (a : ℤ) * (r : ℤ)) % (P : ℤ)).toNat) : ℚ) by field_simp [hPQ]]

/-- **Lemma (`lem:D3-trace-to-convolution`).** For `ℓ ≥ 5` (`P = ℓ^2`),
`D_3(ℓ) = P⁻³ ∑_{r=1}^{P-1} r (H_P([-f(α₁) - α₁ r]_P) - H_P([-f(α₂) - α₂ r]_P))`. -/
theorem D3_trace_to_convolution {l : ℕ} (hl : 5 ≤ l) :
    let P := l ^ 2
    D3Trace l = (P : ℚ)⁻¹ ^ 3 * ∑ r ∈ Finset.Ico 1 P, (r : ℚ) *
      ((cubicConv P ((-(halfAddThree (sqAlpha1 l) : ℤ) -
          (sqAlpha1 l : ℤ) * (r : ℤ)).emod P).toNat : ℚ) -
       (cubicConv P ((-(halfAddThree (sqAlpha2 l) : ℤ) -
          (sqAlpha2 l : ℤ) * (r : ℤ)).emod P).toNat : ℚ)) := by
  have hP : 0 < l ^ 2 := by nlinarith
  rw [D3Trace_def, map_sub,
    trace_zpow_mul_invApprox_mul_invApprox_one_cube hP,
    trace_zpow_mul_invApprox_mul_invApprox_one_cube hP]
  have hsub : ∀ a b c : ℚ, (a - c) - (b - c) = a - b := fun _ _ _ ↦ by ring
  rw [hsub, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← mul_sub]; rfl

private theorem sum_range_pow_one (n : ℕ) :
    ∑ k ∈ Finset.range n, (k : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
  induction n with | zero => simp | succ n ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring

private theorem sum_range_pow_two (n : ℕ) :
    ∑ k ∈ Finset.range n, (k : ℚ) ^ 2 = (n : ℚ) * ((n : ℚ) - 1) * (2 * (n : ℚ) - 1) / 6 := by
  induction n with | zero => simp | succ n ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring

private theorem sum_range_pow_three (n : ℕ) :
    ∑ k ∈ Finset.range n, (k : ℚ) ^ 3 = (n : ℚ) ^ 2 * ((n : ℚ) - 1) ^ 2 / 4 := by
  induction n with | zero => simp | succ n ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring

private theorem sum_range_triangle_sub (A : ℚ) (K : ℕ) :
    ∑ r₁ ∈ Finset.range K, (A - (r₁ : ℚ)) *
        ∑ r₂ ∈ Finset.range (K - r₁), (A - (r₂ : ℚ)) =
      (K : ℚ) * ((K : ℚ) + 1) *
        (12 * A ^ 2 + 8 * A - 8 * A * (K : ℚ) + (K : ℚ) ^ 2 - 3 * (K : ℚ) + 2) / 24 := by
  have hinner : ∀ r₁ ∈ Finset.range K,
      (A - (r₁ : ℚ)) * ∑ r₂ ∈ Finset.range (K - r₁), (A - (r₂ : ℚ)) =
        (A * (K : ℚ) * (2 * A - (K : ℚ) + 1) / 2) * (1 : ℚ) -
          ((2 * A ^ 2 + A - (K : ℚ) ^ 2 + (K : ℚ)) / 2) * (r₁ : ℚ) +
          ((A - 2 * (K : ℚ) + 1) / 2) * (r₁ : ℚ) ^ 2 + (1 / 2 : ℚ) * (r₁ : ℚ) ^ 3 := by
    intro r₁ hr₁
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      sum_range_pow_one, Nat.cast_sub (le_of_lt (Finset.mem_range.mp hr₁))]
    ring
  rw [Finset.sum_congr rfl hinner]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, sum_range_pow_one,
    sum_range_pow_two, sum_range_pow_three]
  ring

/-- **Lemma (`lem:HP-polynomial-form`).** For `1 ≤ P` and `0 ≤ m < P`, `H_P(m)` is given by
the cubic polynomial
`P^2 / 6 * m^3 - P^2 (P - 3) / 4 * m^2 + P^2 (P^2 - 9P + 12) / 12 * m`
`+ P^2 (P - 2)(P - 1)(P + 1) / 8`. -/
theorem HP_polynomial_form {P m : ℕ} (hP : 1 ≤ P) (hm : m < P) :
    (cubicConv P m : ℚ) =
      (P : ℚ) ^ 2 / 6 * (m : ℚ) ^ 3 -
        (P : ℚ) ^ 2 * ((P : ℚ) - 3) / 4 * (m : ℚ) ^ 2 +
        (P : ℚ) ^ 2 * ((P : ℚ) ^ 2 - 9 * (P : ℚ) + 12) / 12 * (m : ℚ) +
        (P : ℚ) ^ 2 * ((P : ℚ) - 2) * ((P : ℚ) - 1) * ((P : ℚ) + 1) / 8 := by
  have hP0 : 0 < P := by omega
  have hdrop0 : (cubicConv P m : ℚ) =
      ∑ r₁ ∈ Finset.range P, ∑ r₂ ∈ Finset.range P, ∑ r₃ ∈ Finset.range P,
        if (r₁ + r₂ + r₃) % P = m % P then (r₁ * r₂ * r₃ : ℚ) else 0 := by
    rw [cubicConv_def]
    push_cast
    rw [sum_Ico_one_eq_range hP0 _ (by simp)]
    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    rw [sum_Ico_one_eq_range hP0 _ (by simp)]
    refine Finset.sum_congr rfl fun r₂ _ ↦ sum_Ico_one_eq_range hP0 _ (by simp)
  have hinner_r3 : ∀ r₁ ∈ Finset.range P, ∀ r₂ ∈ Finset.range P,
      (∑ r₃ ∈ Finset.range P,
        if (r₁ + r₂ + r₃) % P = m % P then (r₁ * r₂ * r₃ : ℚ) else 0) =
      (r₁ * r₂ : ℚ) * ((m : ℚ) - (r₁ : ℚ) - (r₂ : ℚ) +
        (if m < r₁ + r₂ then (P : ℚ) else 0) +
        (if m + P < r₁ + r₂ then (P : ℚ) else 0)) := by
    intro r₁ hr₁ r₂ hr₂
    have hr₁_lt : r₁ < P := Finset.mem_range.mp hr₁
    have hr₂_lt : r₂ < P := Finset.mem_range.mp hr₂
    let r₃₀ : ℕ := ((-(r₁ + r₂ : ℤ) + (m : ℤ)) % (P : ℤ)).toNat
    have hr₃_nonneg : 0 ≤ (-(r₁ + r₂ : ℤ) + (m : ℤ)) % (P : ℤ) :=
      Int.emod_nonneg _ (Nat.cast_ne_zero.mpr hP0.ne')
    have hr₃_ltZ : (-(r₁ + r₂ : ℤ) + (m : ℤ)) % (P : ℤ) < (P : ℤ) :=
      Int.emod_lt_of_pos _ (Nat.cast_pos.mpr hP0)
    have hr₃_lt : r₃₀ < P := by dsimp [r₃₀]; omega
    have hr₃_mem : r₃₀ ∈ Finset.range P := Finset.mem_range.mpr hr₃_lt
    have hr₃_mod : (r₁ + r₂ + r₃₀) % P = m % P := by
      have hZ : (((r₁ + r₂ + r₃₀ : ℕ) : ℤ) % (P : ℤ)) = ((m : ℕ) : ℤ) % (P : ℤ) := by
        have h1 : (r₃₀ : ℤ) = (-(r₁ + r₂ : ℤ) + (m : ℤ)) % (P : ℤ) :=
          Int.toNat_of_nonneg hr₃_nonneg
        push_cast; rw [h1, Int.add_emod, Int.emod_emod, ← Int.add_emod]; ring_nf
      omega
    have hsum_single :
        (∑ r₃ ∈ Finset.range P,
          if (r₁ + r₂ + r₃) % P = m % P then (r₁ * r₂ * r₃ : ℚ) else 0) =
        (r₁ * r₂ : ℚ) * (r₃₀ : ℚ) := by
      rw [Finset.sum_eq_single r₃₀]
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hr₃_mod h), mul_assoc]
      · intro r₃ hr₃ hne
        refine ite_eq_right_iff.mpr fun hmod ↦ ?_
        refine absurd (eq_of_dvd_sub_lt (Finset.mem_range.mp hr₃) hr₃_lt ?_) hne
        simpa using Int.modEq_iff_dvd.mp (by exact_mod_cast hr₃_mod.trans hmod.symm :
          ((r₁ + r₂ + r₃₀ : ℕ) : ℤ) % (P : ℤ) = ((r₁ + r₂ + r₃ : ℕ) : ℤ) % (P : ℤ))
      · intro hna; exact absurd hr₃_mem hna
    rw [hsum_single]
    congr 1
    have hr3_k : ∀ k : ℤ, 0 ≤ (m : ℤ) + k * (P : ℤ) - ((r₁ : ℤ) + (r₂ : ℤ)) →
        (m : ℤ) + k * (P : ℤ) - ((r₁ : ℤ) + (r₂ : ℤ)) < (P : ℤ) →
        (r₃₀ : ℤ) = (m : ℤ) - (r₁ : ℤ) - (r₂ : ℤ) + k * (P : ℤ) := fun k h0 hlt ↦ by
      have heq := emod_eq_of_dvd_sub_lt (M := (P : ℤ)) (a := -(r₁ + r₂ : ℤ) + (m : ℤ))
        (b := (m : ℤ) + k * (P : ℤ) - ((r₁ : ℤ) + (r₂ : ℤ))) h0 hlt ⟨k, by ring⟩
      have hZ : (r₃₀ : ℤ) = (m : ℤ) + k * (P : ℤ) - ((r₁ : ℤ) + (r₂ : ℤ)) := by
        dsimp [r₃₀]; rw [heq, Int.toNat_of_nonneg h0]
      rw [hZ]; ring
    by_cases h1 : m < r₁ + r₂
    · by_cases h2 : m + P < r₁ + r₂
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
          ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]
        have hk : (r₃₀ : ℤ) = (m : ℤ) - r₁ - r₂ + 2 * P := hr3_k 2 (by omega) (by omega)
        have hkQ : (r₃₀ : ℚ) = (m : ℚ) - r₁ - r₂ + 2 * P := by exact_mod_cast hk
        linarith
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
        have hk : (r₃₀ : ℤ) = (m : ℤ) - r₁ - r₂ + 1 * P := hr3_k 1 (by omega) (by omega)
        have hkQ : (r₃₀ : ℚ) = (m : ℚ) - r₁ - r₂ + P := by exact_mod_cast (by linarith :
          (r₃₀ : ℤ) = (m : ℤ) - r₁ - r₂ + P)
        linarith
    · have h2 : ¬ m + P < r₁ + r₂ := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
      have hk : (r₃₀ : ℤ) = (m : ℤ) - r₁ - r₂ := by simpa using hr3_k 0 (by omega) (by omega)
      have hkQ : (r₃₀ : ℚ) = (m : ℚ) - r₁ - r₂ := by exact_mod_cast hk
      linarith
  have htrunc : ∀ (K : ℕ), K ≤ P → ∀ (f : ℕ → ℚ),
      (∑ r₁ ∈ Finset.range P, ∑ r₂ ∈ Finset.range P,
        if r₁ + r₂ < K then f r₁ * f r₂ else 0) =
      ∑ r₁ ∈ Finset.range K, f r₁ * ∑ r₂ ∈ Finset.range (K - r₁), f r₂ := by
    intro K hK f
    rw [← Finset.sum_subset (Finset.range_mono hK) (fun r₁ _ hr₁ ↦ by
      have hge : K ≤ r₁ := by simpa [Finset.mem_range] using hr₁
      refine Finset.sum_eq_zero fun r₂ _ ↦ ite_eq_right_iff.mpr fun hlt ↦ by omega)]
    refine Finset.sum_congr rfl fun r₁ hr₁ ↦ ?_
    have hr₁_lt : r₁ < K := Finset.mem_range.mp hr₁
    rw [Finset.mul_sum, ← Finset.sum_subset (Finset.range_mono (by omega : K - r₁ ≤ P))
      (fun r₂ _ hr₂ ↦ by
        have hge : K - r₁ ≤ r₂ := by simpa [Finset.mem_range] using hr₂
        exact ite_eq_right_iff.mpr fun hlt ↦ by omega)]
    refine Finset.sum_congr rfl fun r₂ hr₂ ↦ ?_
    have hr₂_lt : r₂ < K - r₁ := Finset.mem_range.mp hr₂
    exact ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : r₁ + r₂ < K) h)
  have hmain_sum :
      (∑ r₁ ∈ Finset.range P, ∑ r₂ ∈ Finset.range P,
        (r₁ * r₂ : ℚ) * ((m : ℚ) - (r₁ : ℚ) - (r₂ : ℚ))) =
      ((m : ℚ) * (P : ℚ) ^ 2 * ((P : ℚ) - 1) ^ 2 / 4 -
        (P : ℚ) ^ 2 * ((P : ℚ) - 1) ^ 2 * (2 * (P : ℚ) - 1) / 6) := by
    have hexp : ∀ r₁ r₂ : ℕ,
        (r₁ * r₂ : ℚ) * ((m : ℚ) - (r₁ : ℚ) - (r₂ : ℚ)) =
          (m : ℚ) * ((r₁ : ℚ) * (r₂ : ℚ)) - (r₁ : ℚ) ^ 2 * (r₂ : ℚ) -
            (r₁ : ℚ) * (r₂ : ℚ) ^ 2 := fun _ _ ↦ by ring
    simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      sum_range_pow_one, sum_range_pow_two]
    ring
  have hmid_gt :
      (∑ r₁ ∈ Finset.range P, ∑ r₂ ∈ Finset.range P,
        if m < r₁ + r₂ then (r₁ * r₂ : ℚ) else 0) =
      (P : ℚ) ^ 2 * ((P : ℚ) - 1) ^ 2 / 4 -
        ((m : ℚ) - 1) * (m : ℚ) * ((m : ℚ) + 1) * ((m : ℚ) + 2) / 24 := by
    have hle_sum :
        (∑ r₁ ∈ Finset.range P, ∑ r₂ ∈ Finset.range P,
          if r₁ + r₂ ≤ m then (r₁ * r₂ : ℚ) else 0) =
        ((m : ℚ) - 1) * (m : ℚ) * ((m : ℚ) + 1) * ((m : ℚ) + 2) / 24 := by
      have hle_lt : ∀ r₁ r₂ : ℕ,
          (if r₁ + r₂ ≤ m then (r₁ * r₂ : ℚ) else 0) =
            if r₁ + r₂ < m + 1 then (r₁ : ℚ) * (r₂ : ℚ) else 0 := fun _ _ ↦ by simp
      simp_rw [hle_lt]
      rw [htrunc (m + 1) hm (fun r ↦ (r : ℚ))]
      have hneg :
          ∑ r₁ ∈ Finset.range (m + 1), ((0 : ℚ) - (r₁ : ℚ)) *
            ∑ r₂ ∈ Finset.range (m + 1 - r₁), ((0 : ℚ) - (r₂ : ℚ)) =
          ∑ r₁ ∈ Finset.range (m + 1), (r₁ : ℚ) *
            ∑ r₂ ∈ Finset.range (m + 1 - r₁), (r₂ : ℚ) := by
        refine Finset.sum_congr rfl fun r₁ _ ↦ ?_; simp [Finset.sum_neg_distrib]
      rw [← hneg, sum_range_triangle_sub, Nat.cast_add, Nat.cast_one]
      ring
    have hpart : ∀ r₁ r₂ : ℕ,
        (if m < r₁ + r₂ then (r₁ * r₂ : ℚ) else 0) =
          (r₁ * r₂ : ℚ) - if r₁ + r₂ ≤ m then (r₁ * r₂ : ℚ) else 0 := fun r₁ r₂ ↦ by
      split_ifs with h1 h2
      · exfalso; omega
      · ring
      · ring
      · exfalso; omega
    simp_rw [hpart, Finset.sum_sub_distrib, hle_sum]
    congr 1; simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sum_range_pow_one]; ring
  have htop_gt :
      (∑ r₁ ∈ Finset.range P, ∑ r₂ ∈ Finset.range P,
        if m + P < r₁ + r₂ then (r₁ * r₂ : ℚ) else 0) =
      ((P : ℚ) - 2 - (m : ℚ)) * ((P : ℚ) - 1 - (m : ℚ)) *
        (12 * ((P : ℚ) - 1) ^ 2 + 8 * ((P : ℚ) - 1) -
          8 * ((P : ℚ) - 1) * ((P : ℚ) - 2 - (m : ℚ)) +
          ((P : ℚ) - 2 - (m : ℚ)) ^ 2 - 3 * ((P : ℚ) - 2 - (m : ℚ)) + 2) / 24 := by
    have hsub_bij : ∀ g : ℕ → ℚ,
        ∑ r ∈ Finset.range P, g r = ∑ r ∈ Finset.range P, g ((P - 1) - r) := fun g ↦ by
      refine Finset.sum_nbij' (fun r ↦ (P - 1) - r) (fun r ↦ (P - 1) - r) ?_ ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_range] at hr ⊢; omega
      · intro r hr; rw [Finset.mem_range] at hr ⊢; omega
      · intro r hr; rw [Finset.mem_range] at hr; omega
      · intro r hr; rw [Finset.mem_range] at hr; omega
      · intro r hr; rw [Finset.mem_range] at hr; congr 1; omega
    have hrev :
        (∑ r₁ ∈ Finset.range P, ∑ r₂ ∈ Finset.range P,
          if m + P < r₁ + r₂ then (r₁ * r₂ : ℚ) else 0) =
        ∑ r₁ ∈ Finset.range P, ∑ r₂ ∈ Finset.range P,
          if r₁ + r₂ < P - 2 - m then
            (((P - 1 : ℕ) : ℚ) - (r₁ : ℚ)) * (((P - 1 : ℕ) : ℚ) - (r₂ : ℚ)) else 0 := by
      rw [hsub_bij]
      refine Finset.sum_congr rfl fun r₁ hr₁ ↦ ?_
      rw [hsub_bij]
      refine Finset.sum_congr rfl fun r₂ hr₂ ↦ ?_
      have hr₁_lt : r₁ < P := Finset.mem_range.mp hr₁
      have hr₂_lt : r₂ < P := Finset.mem_range.mp hr₂
      split_ifs with ha hb
      · rw [← Nat.cast_sub (by omega : r₁ ≤ P - 1), ← Nat.cast_sub (by omega : r₂ ≤ P - 1)]
      · exfalso; omega
      · exfalso; omega
      · rfl
    rw [hrev]
    by_cases hmP : m + 2 ≤ P
    · let K : ℕ := P - 2 - m
      rw [htrunc K (by dsimp [K]; omega) (fun r ↦ ((P - 1 : ℕ) : ℚ) - (r : ℚ)),
        sum_range_triangle_sub, Nat.cast_sub hP, Nat.cast_one]
      have hK_cast : (K : ℚ) = (P : ℚ) - 2 - (m : ℚ) := by
        dsimp [K]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num
      rw [hK_cast]; ring
    · have hm_eq : m = P - 1 := by omega
      rw [show P - 2 - m = 0 by omega]
      simp only [Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero]
      rw [show (m : ℚ) = (P : ℚ) - 1 by rw [hm_eq, Nat.cast_sub hP, Nat.cast_one]]
      ring
  rw [hdrop0, Finset.sum_congr rfl (fun r₁ hr₁ ↦ Finset.sum_congr rfl (fun r₂ hr₂ ↦
    hinner_r3 r₁ hr₁ r₂ hr₂))]
  have hpt : ∀ r₁ r₂ : ℕ,
      (r₁ * r₂ : ℚ) * ((m : ℚ) - (r₁ : ℚ) - (r₂ : ℚ) +
        (if m < r₁ + r₂ then (P : ℚ) else 0) +
        (if m + P < r₁ + r₂ then (P : ℚ) else 0)) =
      (r₁ * r₂ : ℚ) * ((m : ℚ) - (r₁ : ℚ) - (r₂ : ℚ)) +
        (P : ℚ) * (if m < r₁ + r₂ then (r₁ * r₂ : ℚ) else 0) +
        (P : ℚ) * (if m + P < r₁ + r₂ then (r₁ * r₂ : ℚ) else 0) := fun _ _ ↦ by
    split_ifs <;> ring
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hmain_sum, hmid_gt, htop_gt]
  ring

end Papers.arxiv_2606_06403
