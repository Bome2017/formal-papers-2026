module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerardo Barrera, Waldemar Barrera, Juan
   Pablo Navarrete, "Unimodular Zeros of Selmer's Harmonic Trinomials", arXiv:2610.22132,
   https://arxiv.org/abs/2610.22132. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_22132.Defs

import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Algebraic Reduction and Preimage Parameterization for Unimodular Zeros

This module establishes the gcd reduction of unimodular zeros for Selmer's harmonic trinomials
$H_{\varepsilon,\delta}(z) = z^n + \varepsilon \overline{z}^k + \delta$ to the coprime-exponent
equation $w^{n_0} + \varepsilon w^{-k_0} + \delta = 0$ on the unit circle, together with the
explicit $g$-th root preimage parameterization on the unit circle.

## Main declarations

- **Reduced zero set and algebraic reduction**: `HarmonicTrinomial.reducedZeros`,
  `HarmonicTrinomial.reducedZeros_def`, `HarmonicTrinomial.mem_reducedZeros`,
  `HarmonicTrinomial.harmonicTrinomial_eq_reduced`,
  `HarmonicTrinomial.harmonicTrinomial_eq_zero_iff_reduced`,
  `HarmonicTrinomial.mem_unimodularZeros_iff_pow_gcd_mem_reducedZeros`.
- **Explicit $g$-th root preimage parameterization**: `HarmonicTrinomial.anglePreimage`,
  `HarmonicTrinomial.anglePreimage_def`, `HarmonicTrinomial.norm_anglePreimage`,
  `HarmonicTrinomial.explicitZeroPos_eq_anglePreimage`,
  `HarmonicTrinomial.explicitZeroNeg_eq_anglePreimage`, `HarmonicTrinomial.anglePreimage_pow`,
  `HarmonicTrinomial.anglePreimage_injOn`, `HarmonicTrinomial.explicitZeroPos_injOn`,
  `HarmonicTrinomial.explicitZeroNeg_injOn`,
  `HarmonicTrinomial.exists_exp_mul_I_eq_of_norm_eq_one`,
  `HarmonicTrinomial.unitCircle_pow_preimage_eq_image`,
  `HarmonicTrinomial.unitCircle_pow_preimage_finite`,
  `HarmonicTrinomial.unitCircle_pow_preimage_ncard`,
  `HarmonicTrinomial.unitCircle_pow_preimage_union_eq`,
  `HarmonicTrinomial.unitCircle_pow_preimage_union_finite`,
  `HarmonicTrinomial.unitCircle_pow_preimage_union_ncard`.
- **Reduction lemma**: `HarmonicTrinomial.reduction_lemma`.

## Source correspondence

Corresponds to `Unimodular_harmonic_trinomials.tex`:
- `lem:reduction` and `eq:reduced`: `HarmonicTrinomial.reducedZeros`,
  `HarmonicTrinomial.harmonicTrinomial_eq_reduced`,
  `HarmonicTrinomial.harmonicTrinomial_eq_zero_iff_reduced`,
  `HarmonicTrinomial.mem_unimodularZeros_iff_pow_gcd_mem_reducedZeros`,
  `HarmonicTrinomial.unitCircle_pow_preimage_eq_image`,
  `HarmonicTrinomial.unitCircle_pow_preimage_finite`,
  `HarmonicTrinomial.unitCircle_pow_preimage_ncard`, `HarmonicTrinomial.reduction_lemma`.
- `cor:explicit`, `eq:explicit-roots`, and `eq:roots`: `HarmonicTrinomial.anglePreimage`,
  `HarmonicTrinomial.explicitZeroPos_eq_anglePreimage`,
  `HarmonicTrinomial.explicitZeroNeg_eq_anglePreimage`, `HarmonicTrinomial.anglePreimage_pow`,
  `HarmonicTrinomial.anglePreimage_injOn`, `HarmonicTrinomial.explicitZeroPos_injOn`,
  `HarmonicTrinomial.explicitZeroNeg_injOn`,
  `HarmonicTrinomial.unitCircle_pow_preimage_union_eq`,
  `HarmonicTrinomial.unitCircle_pow_preimage_union_finite`,
  `HarmonicTrinomial.unitCircle_pow_preimage_union_ncard`.

## Formalization Notes

None.
-/

@[expose] public section

namespace HarmonicTrinomial

/-! ### Reduced Zero Set and Algebraic Reduction -/

/-- The reduced unimodular zero set consisting of unit-modulus complex numbers `w` solving
$w^{n_0} + \varepsilon w^{-k_0} + \delta = 0$. -/
def reducedZeros (n₀ k₀ : ℕ) (ε δ : ℤ) : Set ℂ :=
  {w : ℂ | ‖w‖ = 1 ∧ w ^ n₀ + (ε : ℂ) * w ^ (-(k₀ : ℤ)) + (δ : ℂ) = 0}

/-- Definitional unfolding of `HarmonicTrinomial.reducedZeros`. -/
theorem reducedZeros_def (n₀ k₀ : ℕ) (ε δ : ℤ) :
    reducedZeros n₀ k₀ ε δ =
      {w : ℂ | ‖w‖ = 1 ∧ w ^ n₀ + (ε : ℂ) * w ^ (-(k₀ : ℤ)) + (δ : ℂ) = 0} := rfl

/-- Membership characterization for `HarmonicTrinomial.reducedZeros`. -/
@[simp, grind =]
theorem mem_reducedZeros {n₀ k₀ : ℕ} {ε δ : ℤ} {w : ℂ} :
    w ∈ reducedZeros n₀ k₀ ε δ ↔
      ‖w‖ = 1 ∧ w ^ n₀ + (ε : ℂ) * w ^ (-(k₀ : ℤ)) + (δ : ℂ) = 0 := Iff.rfl

/-- On the unit circle `‖z‖ = 1`, `HarmonicTrinomial.harmonicTrinomial n k ε δ z` reduces in terms
of `w = z ^ Nat.gcd n k` to `w ^ (n / Nat.gcd n k) + ε * w ^ (-(k / Nat.gcd n k : ℤ)) + δ`. -/
theorem harmonicTrinomial_eq_reduced (n k : ℕ) (ε δ : ℤ) {z : ℂ} (hz : ‖z‖ = 1) :
    harmonicTrinomial n k ε δ z =
      (z ^ Nat.gcd n k) ^ (n / Nat.gcd n k) +
        (ε : ℂ) * (z ^ Nat.gcd n k) ^ (-((k / Nat.gcd n k : ℕ) : ℤ)) + (δ : ℂ) := by
  let g := Nat.gcd n k
  have hn : g * (n / g) = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n k)
  have hk : g * (k / g) = k := Nat.mul_div_cancel' (Nat.gcd_dvd_right n k)
  have hpow_n : z ^ n = (z ^ g) ^ (n / g) := by
    conv_lhs => rw [← hn, pow_mul]
  have hk_exp : -(k : ℤ) = (g : ℤ) * (-((k / g : ℕ) : ℤ)) := by
    have hkZ : (k : ℤ) = (g : ℤ) * ((k / g : ℕ) : ℤ) := by exact_mod_cast hk.symm
    rw [hkZ, mul_neg]
  have hpow_k : z ^ (-(k : ℤ)) = (z ^ g) ^ (-((k / g : ℕ) : ℤ)) := by
    rw [hk_exp, zpow_mul, zpow_natCast]
  rw [harmonicTrinomial_def, starRingEnd_pow_eq_zpow hz k, hpow_n, hpow_k]

/-- On the unit circle `‖z‖ = 1`, `HarmonicTrinomial.harmonicTrinomial n k ε δ z = 0` holds if and
only if `w = z ^ Nat.gcd n k` solves the reduced equation
`w ^ (n / Nat.gcd n k) + ε * w ^ (-(k / Nat.gcd n k : ℤ)) + δ = 0`. -/
theorem harmonicTrinomial_eq_zero_iff_reduced (n k : ℕ) (ε δ : ℤ) {z : ℂ} (hz : ‖z‖ = 1) :
    harmonicTrinomial n k ε δ z = 0 ↔
      (z ^ Nat.gcd n k) ^ (n / Nat.gcd n k) +
        (ε : ℂ) * (z ^ Nat.gcd n k) ^ (-((k / Nat.gcd n k : ℕ) : ℤ)) + (δ : ℂ) = 0 := by
  rw [harmonicTrinomial_eq_reduced n k ε δ hz]

/-- A complex number `z` belongs to `HarmonicTrinomial.unimodularZeros n k ε δ` if and only if
`‖z‖ = 1` and `z ^ Nat.gcd n k` belongs to
`HarmonicTrinomial.reducedZeros (n / Nat.gcd n k) (k / Nat.gcd n k) ε δ`. -/
theorem mem_unimodularZeros_iff_pow_gcd_mem_reducedZeros {n k : ℕ} {ε δ : ℤ} {z : ℂ} :
    z ∈ unimodularZeros n k ε δ ↔
      ‖z‖ = 1 ∧ z ^ Nat.gcd n k ∈ reducedZeros (n / Nat.gcd n k) (k / Nat.gcd n k) ε δ := by
  rw [mem_unimodularZeros, mem_reducedZeros]
  refine ⟨fun ⟨hz, h0⟩ ↦ ?_, fun ⟨hz, _, h0⟩ ↦ ?_⟩
  · refine ⟨hz, ?_, (harmonicTrinomial_eq_zero_iff_reduced n k ε δ hz).mp h0⟩
    rw [norm_pow, hz, one_pow]
  · exact ⟨hz, (harmonicTrinomial_eq_zero_iff_reduced n k ε δ hz).mpr h0⟩

/-! ### Explicit $g$-th Root Preimage Parameterization -/

/-- The `j`-th explicit $g$-th root preimage $\exp(\mathrm{i}(t + 2\pi j)/g)$ of a unit-modulus
complex number written as $\exp(\mathrm{i}t)$. -/
noncomputable def anglePreimage (g : ℕ) (t : ℝ) (j : ℕ) : ℂ :=
  Complex.exp (Complex.I * (((t : ℂ) + 2 * Real.pi * j) / g))

/-- Definitional unfolding of `HarmonicTrinomial.anglePreimage`. -/
theorem anglePreimage_def (g : ℕ) (t : ℝ) (j : ℕ) :
    anglePreimage g t j = Complex.exp (Complex.I * (((t : ℂ) + 2 * Real.pi * j) / g)) := rfl

/-- Every point `HarmonicTrinomial.anglePreimage g t j` has unit modulus. -/
@[simp, grind =]
theorem norm_anglePreimage (g : ℕ) (t : ℝ) (j : ℕ) :
    ‖anglePreimage g t j‖ = 1 := by
  rw [anglePreimage_def]
  have hcast :
      (((t : ℂ) + 2 * Real.pi * j) / g) =
        (((t + 2 * Real.pi * j) / (g : ℝ) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast]
  exact Complex.norm_exp_I_mul_ofReal _

/-- Expresses `HarmonicTrinomial.explicitZeroPos` in terms of `HarmonicTrinomial.anglePreimage`. -/
theorem explicitZeroPos_eq_anglePreimage (n k : ℕ) (ε δ : ℤ) (j : ℕ) :
    explicitZeroPos n k ε δ j = anglePreimage (Nat.gcd n k) (unimodularTheta ε δ) j := by
  rw [explicitZeroPos_def, anglePreimage_def]

/-- Expresses `HarmonicTrinomial.explicitZeroNeg` in terms of `HarmonicTrinomial.anglePreimage`. -/
theorem explicitZeroNeg_eq_anglePreimage (n k : ℕ) (ε δ : ℤ) (j : ℕ) :
    explicitZeroNeg n k ε δ j = anglePreimage (Nat.gcd n k) (-unimodularTheta ε δ) j := by
  rw [explicitZeroNeg_def, anglePreimage_def]
  push_cast
  rfl

/-- Raising `HarmonicTrinomial.anglePreimage g t j` to the `g`-th power recovers `w` when
`0 < g` and `Complex.exp ((t : ℂ) * Complex.I) = w`. -/
theorem anglePreimage_pow {g : ℕ} (hg : 0 < g) {t : ℝ} {w : ℂ}
    (ht : Complex.exp ((t : ℂ) * Complex.I) = w) (j : ℕ) :
    anglePreimage g t j ^ g = w := by
  have hgC : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hg.ne'
  rw [anglePreimage_def, ← Complex.exp_nat_mul]
  have harg :
      (g : ℂ) * (Complex.I * (((t : ℂ) + 2 * Real.pi * j) / g)) =
        (t : ℂ) * Complex.I + j * (2 * Real.pi * Complex.I) := by
    field_simp [hgC]
  rw [harg, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one, ht]

/-- For `0 < g` and any real angle `t`, the map `j ↦ HarmonicTrinomial.anglePreimage g t j` is
injective on `Finset.range g`. -/
theorem anglePreimage_injOn {g : ℕ} (hg : 0 < g) (t : ℝ) :
    Set.InjOn (anglePreimage g t) (Finset.range g : Set ℕ) := by
  intro j₁ hj₁ j₂ hj₂ h
  simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
  rw [anglePreimage_def, anglePreimage_def, Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨m, hm⟩ := h
  have hdiv :
      (((t : ℂ) + 2 * Real.pi * j₁) / g) =
        (((t : ℂ) + 2 * Real.pi * j₂) / g) + m * (2 * Real.pi) := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    calc
      Complex.I * (((t : ℂ) + 2 * Real.pi * j₁) / g) =
          Complex.I * (((t : ℂ) + 2 * Real.pi * j₂) / g) + m * (2 * Real.pi * Complex.I) := hm
      _ = Complex.I * (((t : ℂ) + 2 * Real.pi * j₂) / g + m * (2 * Real.pi)) := by ring
  have hdivR :
      (t + 2 * Real.pi * j₁) / (g : ℝ) =
        (t + 2 * Real.pi * j₂) / (g : ℝ) + m * (2 * Real.pi) := by
    exact_mod_cast hdiv
  have hgR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg.ne'
  have hmulR :
      t + 2 * Real.pi * j₁ =
        t + 2 * Real.pi * j₂ + m * (2 * Real.pi) * (g : ℝ) := by
    calc
      t + 2 * Real.pi * j₁ = ((t + 2 * Real.pi * j₁) / (g : ℝ)) * (g : ℝ) := by
        field_simp [hgR]
      _ = ((t + 2 * Real.pi * j₂) / (g : ℝ) + m * (2 * Real.pi)) * (g : ℝ) := by
        rw [hdivR]
      _ = t + 2 * Real.pi * j₂ + m * (2 * Real.pi) * (g : ℝ) := by
        field_simp [hgR]
  have hjR : (j₁ : ℝ) = (j₂ : ℝ) + (m : ℝ) * (g : ℝ) := by
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_pos.ne')
    linarith
  have hjZ : (j₁ : ℤ) = (j₂ : ℤ) + m * (g : ℤ) := by exact_mod_cast hjR
  have hm0 : m = 0 := by
    rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
    · have hmg : m * (g : ℤ) ≤ -(g : ℤ) := by nlinarith
      omega
    · rfl
    · have hmg : (g : ℤ) ≤ m * (g : ℤ) := by nlinarith
      omega
  subst hm0
  omega

/-- For `1 ≤ k`, the positive-angle explicit zero family
`HarmonicTrinomial.explicitZeroPos n k ε δ` is injective on `Finset.range (Nat.gcd n k)`. -/
theorem explicitZeroPos_injOn {n k : ℕ} (hk : 1 ≤ k) (ε δ : ℤ) :
    Set.InjOn (explicitZeroPos n k ε δ) (Finset.range (Nat.gcd n k) : Set ℕ) := by
  intro j₁ hj₁ j₂ hj₂ h
  rw [explicitZeroPos_eq_anglePreimage, explicitZeroPos_eq_anglePreimage] at h
  exact anglePreimage_injOn (Nat.gcd_pos_of_pos_right n hk) (unimodularTheta ε δ) hj₁ hj₂ h

/-- For `1 ≤ k`, the negative-angle explicit zero family
`HarmonicTrinomial.explicitZeroNeg n k ε δ` is injective on `Finset.range (Nat.gcd n k)`. -/
theorem explicitZeroNeg_injOn {n k : ℕ} (hk : 1 ≤ k) (ε δ : ℤ) :
    Set.InjOn (explicitZeroNeg n k ε δ) (Finset.range (Nat.gcd n k) : Set ℕ) := by
  intro j₁ hj₁ j₂ hj₂ h
  rw [explicitZeroNeg_eq_anglePreimage, explicitZeroNeg_eq_anglePreimage] at h
  exact anglePreimage_injOn (Nat.gcd_pos_of_pos_right n hk) (-unimodularTheta ε δ) hj₁ hj₂ h

/-- Every complex number `w` on the unit circle `‖w‖ = 1` admits a real angle `t` such that
`Complex.exp ((t : ℂ) * Complex.I) = w`. -/
theorem exists_exp_mul_I_eq_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) :
    ∃ t : ℝ, Complex.exp ((t : ℂ) * Complex.I) = w :=
  ⟨w.arg, by simpa [hw] using Complex.norm_mul_exp_arg_mul_I w⟩

/-- For `0 < g` and `w = Complex.exp ((t : ℂ) * Complex.I)`, the unit-circle `g`-th root
preimage of `w` is the image of `Finset.range g` under `HarmonicTrinomial.anglePreimage g t`. -/
theorem unitCircle_pow_preimage_eq_image {g : ℕ} (hg : 0 < g) {t : ℝ} {w : ℂ}
    (ht : Complex.exp ((t : ℂ) * Complex.I) = w) :
    {z : ℂ | ‖z‖ = 1 ∧ z ^ g = w} = anglePreimage g t '' (Finset.range g : Set ℕ) := by
  ext z
  constructor
  · rintro ⟨hz, hzg⟩
    obtain ⟨s, hs⟩ := exists_exp_mul_I_eq_of_norm_eq_one hz
    have hexp :
        Complex.exp ((g : ℂ) * ((s : ℂ) * Complex.I)) =
          Complex.exp ((t : ℂ) * Complex.I) := by
      rw [Complex.exp_nat_mul, hs, hzg, ht]
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    obtain ⟨m, hm⟩ := hexp
    have hmulC : (g : ℂ) * (s : ℂ) = (t : ℂ) + m * (2 * Real.pi) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      simpa [add_mul, mul_assoc] using hm
    have hmulR : (g : ℝ) * s = t + m * (2 * Real.pi) := by exact_mod_cast hmulC
    have hgZ : (0 : ℤ) < g := by exact_mod_cast hg
    have hr_nonneg : 0 ≤ m % (g : ℤ) := Int.emod_nonneg m hgZ.ne'
    have hr_lt : m % (g : ℤ) < g := Int.emod_lt_of_pos m hgZ
    let j : ℕ := (m % (g : ℤ)).natAbs
    have hj_eq : (j : ℤ) = m % (g : ℤ) := Int.natAbs_of_nonneg hr_nonneg
    have hj_lt : j < g := by omega
    let q : ℤ := m / (g : ℤ)
    have hm_eq : m = (g : ℤ) * q + (j : ℤ) := by
      rw [hj_eq]
      exact (Int.mul_ediv_add_emod m g).symm
    have hmR : (m : ℝ) = (g : ℝ) * (q : ℝ) + (j : ℝ) := by exact_mod_cast hm_eq
    have hgR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg.ne'
    have hsR : s = (t + 2 * Real.pi * j) / (g : ℝ) + (q : ℝ) * (2 * Real.pi) := by
      calc
        s = ((g : ℝ) * s) / (g : ℝ) := by field_simp [hgR]
        _ = (t + m * (2 * Real.pi)) / (g : ℝ) := by rw [hmulR]
        _ = (t + ((g : ℝ) * (q : ℝ) + (j : ℝ)) * (2 * Real.pi)) / (g : ℝ) := by rw [hmR]
        _ = (t + 2 * Real.pi * j) / (g : ℝ) + (q : ℝ) * (2 * Real.pi) := by
          field_simp [hgR]
          ring
    refine ⟨j, Finset.mem_coe.mpr (Finset.mem_range.mpr hj_lt), ?_⟩
    rw [anglePreimage_def, ← hs]
    have hs_arg :
        (s : ℂ) * Complex.I =
          Complex.I * (((t : ℂ) + 2 * Real.pi * j) / g) +
            (q : ℤ) * (2 * Real.pi * Complex.I) := by
      have hsC :
          (s : ℂ) = ((t : ℂ) + 2 * Real.pi * j) / g + (q : ℂ) * (2 * Real.pi) := by
        exact_mod_cast hsR
      rw [hsC]
      ring
    rw [hs_arg, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow,
      mul_one]
  · rintro ⟨j, _, rfl⟩
    exact ⟨norm_anglePreimage g t j, anglePreimage_pow hg ht j⟩

/-- For `0 < g` and `‖w‖ = 1`, the unit-circle `g`-th root preimage of `w` is finite. -/
theorem unitCircle_pow_preimage_finite {g : ℕ} (hg : 0 < g) {w : ℂ} (hw : ‖w‖ = 1) :
    ({z : ℂ | ‖z‖ = 1 ∧ z ^ g = w}).Finite := by
  obtain ⟨t, ht⟩ := exists_exp_mul_I_eq_of_norm_eq_one hw
  rw [unitCircle_pow_preimage_eq_image hg ht]
  exact (Finset.range g).finite_toSet.image (anglePreimage g t)

/-- For `0 < g` and `‖w‖ = 1`, the unit-circle `g`-th root preimage of `w` has cardinality `g`. -/
theorem unitCircle_pow_preimage_ncard {g : ℕ} (hg : 0 < g) {w : ℂ} (hw : ‖w‖ = 1) :
    ({z : ℂ | ‖z‖ = 1 ∧ z ^ g = w}).ncard = g := by
  obtain ⟨t, ht⟩ := exists_exp_mul_I_eq_of_norm_eq_one hw
  rw [unitCircle_pow_preimage_eq_image hg ht,
    (anglePreimage_injOn hg t).ncard_image, Set.ncard_coe_finset, Finset.card_range]

private lemma unitCircle_pow_preimage_union_split (g : ℕ) (w₁ w₂ : ℂ) :
    {z : ℂ | ‖z‖ = 1 ∧ (z ^ g = w₁ ∨ z ^ g = w₂)} =
      {z : ℂ | ‖z‖ = 1 ∧ z ^ g = w₁} ∪ {z : ℂ | ‖z‖ = 1 ∧ z ^ g = w₂} := by
  ext z
  simp [and_or_left]

/-- For `0 < g`, `w₁ = Complex.exp ((t₁ : ℂ) * Complex.I)`, and
`w₂ = Complex.exp ((t₂ : ℂ) * Complex.I)`, the unit-circle preimage of `{w₁, w₂}` under
`z ↦ z ^ g` equals the union of the images of `Finset.range g` under
`HarmonicTrinomial.anglePreimage g t₁` and `HarmonicTrinomial.anglePreimage g t₂`. -/
theorem unitCircle_pow_preimage_union_eq {g : ℕ} (hg : 0 < g) {t₁ t₂ : ℝ} {w₁ w₂ : ℂ}
    (ht₁ : Complex.exp ((t₁ : ℂ) * Complex.I) = w₁)
    (ht₂ : Complex.exp ((t₂ : ℂ) * Complex.I) = w₂) :
    {z : ℂ | ‖z‖ = 1 ∧ (z ^ g = w₁ ∨ z ^ g = w₂)} =
      anglePreimage g t₁ '' (Finset.range g : Set ℕ) ∪
        anglePreimage g t₂ '' (Finset.range g : Set ℕ) := by
  rw [unitCircle_pow_preimage_union_split,
    unitCircle_pow_preimage_eq_image hg ht₁, unitCircle_pow_preimage_eq_image hg ht₂]

/-- For `0 < g` and `‖w₁‖ = 1`, `‖w₂‖ = 1`, the unit-circle preimage of `{w₁, w₂}` under
`z ↦ z ^ g` is finite. -/
theorem unitCircle_pow_preimage_union_finite {g : ℕ} (hg : 0 < g) {w₁ w₂ : ℂ}
    (hw₁ : ‖w₁‖ = 1) (hw₂ : ‖w₂‖ = 1) :
    ({z : ℂ | ‖z‖ = 1 ∧ (z ^ g = w₁ ∨ z ^ g = w₂)}).Finite := by
  rw [unitCircle_pow_preimage_union_split]
  exact (unitCircle_pow_preimage_finite hg hw₁).union (unitCircle_pow_preimage_finite hg hw₂)

/-- For `0 < g` and distinct unit-modulus numbers `w₁ ≠ w₂`, the unit-circle preimage of
`{w₁, w₂}` under `z ↦ z ^ g` has cardinality `2 * g`. -/
theorem unitCircle_pow_preimage_union_ncard {g : ℕ} (hg : 0 < g) {w₁ w₂ : ℂ}
    (hw₁ : ‖w₁‖ = 1) (hw₂ : ‖w₂‖ = 1) (hne : w₁ ≠ w₂) :
    ({z : ℂ | ‖z‖ = 1 ∧ (z ^ g = w₁ ∨ z ^ g = w₂)}).ncard = 2 * g := by
  have hdisj :
      Disjoint {z : ℂ | ‖z‖ = 1 ∧ z ^ g = w₁} {z : ℂ | ‖z‖ = 1 ∧ z ^ g = w₂} := by
    rw [Set.disjoint_left]
    rintro z ⟨_, hz₁⟩ ⟨_, hz₂⟩
    exact hne (hz₁.symm.trans hz₂)
  rw [unitCircle_pow_preimage_union_split,
    Set.ncard_union_eq hdisj (unitCircle_pow_preimage_finite hg hw₁)
      (unitCircle_pow_preimage_finite hg hw₂),
    unitCircle_pow_preimage_ncard hg hw₁, unitCircle_pow_preimage_ncard hg hw₂, two_mul]

/-! ### Reduction Lemma -/

/-- For `1 ≤ k` and integers `ε`, `δ`, a unit-modulus `z` satisfies
`HarmonicTrinomial.harmonicTrinomial n k ε δ z = 0` if and only if `w = z ^ Nat.gcd n k` solves
the reduced equation `w ^ (n / Nat.gcd n k) + ε * w ^ (-(k / Nat.gcd n k : ℤ)) + δ = 0`, and
every unit-modulus solution `w` of the reduced equation has finitely many, specifically
`Nat.gcd n k`, unit-modulus preimages under `z ↦ z ^ Nat.gcd n k`. -/
theorem reduction_lemma {n k : ℕ} (hk : 1 ≤ k) (ε δ : ℤ) :
    (∀ z : ℂ, ‖z‖ = 1 →
      (harmonicTrinomial n k ε δ z = 0 ↔
        (z ^ Nat.gcd n k) ^ (n / Nat.gcd n k) +
          (ε : ℂ) * (z ^ Nat.gcd n k) ^ (-((k / Nat.gcd n k : ℕ) : ℤ)) + (δ : ℂ) = 0)) ∧
      (∀ w : ℂ, ‖w‖ = 1 →
        w ^ (n / Nat.gcd n k) + (ε : ℂ) * w ^ (-((k / Nat.gcd n k : ℕ) : ℤ)) + (δ : ℂ) = 0 →
        ({z : ℂ | ‖z‖ = 1 ∧ z ^ Nat.gcd n k = w}).Finite ∧
          ({z : ℂ | ‖z‖ = 1 ∧ z ^ Nat.gcd n k = w}).ncard = Nat.gcd n k) := by
  refine ⟨fun z hz ↦ harmonicTrinomial_eq_zero_iff_reduced n k ε δ hz, fun w hw _ ↦ ?_⟩
  have hg : 0 < Nat.gcd n k := Nat.gcd_pos_of_pos_right n hk
  exact ⟨unitCircle_pow_preimage_finite hg hw, unitCircle_pow_preimage_ncard hg hw⟩

end HarmonicTrinomial
