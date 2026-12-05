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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Definitions for Unimodular Zeros of Selmer's Harmonic Trinomials

Core definitions and foundational properties for the classification of unimodular zeros of
Selmer's harmonic trinomials $H_{\varepsilon,\delta}(z) = z^n + \varepsilon \overline{z}^k +
\delta$: the trinomial `HarmonicTrinomial.harmonicTrinomial`, the unit-circle polynomial reduction
`HarmonicTrinomial.selmerReductionPoly`, the unimodular zero set
`HarmonicTrinomial.unimodularZeros`, the unit-circle algebraic reduction bridge, the angle
parameter `HarmonicTrinomial.unimodularTheta`, the arithmetic congruence conditions
`HarmonicTrinomial.unimodularCongruence`, and the explicit root families
`HarmonicTrinomial.explicitZeroPos` and `HarmonicTrinomial.explicitZeroNeg`.

## Main declarations

- **Harmonic trinomials**: `HarmonicTrinomial.harmonicTrinomial`,
  `HarmonicTrinomial.harmonicTrinomial_def`, `HarmonicTrinomial.harmonicTrinomial_starRingEnd`.
- **Selmer reduction polynomial**: `HarmonicTrinomial.selmerReductionPoly`,
  `HarmonicTrinomial.selmerReductionPoly_def`, `HarmonicTrinomial.selmerReductionPoly_eval`,
  `HarmonicTrinomial.selmerReductionPoly_ne_zero`.
- **Unimodular zero set and unit-circle reduction**: `HarmonicTrinomial.unimodularZeros`,
  `HarmonicTrinomial.unimodularZeros_def`, `HarmonicTrinomial.mem_unimodularZeros`,
  `HarmonicTrinomial.unimodularZeros_subset_sphere`, `HarmonicTrinomial.conj_mem_unimodularZeros`,
  `HarmonicTrinomial.starRingEnd_pow_eq_inv_pow`, `HarmonicTrinomial.starRingEnd_pow_eq_zpow`,
  `HarmonicTrinomial.harmonicTrinomial_eq_mul_selmerReductionPoly`,
  `HarmonicTrinomial.harmonicTrinomial_eq_zero_iff_selmerReductionPoly_isRoot`,
  `HarmonicTrinomial.mem_unimodularZeros_iff_isRoot`, `HarmonicTrinomial.unimodularZeros_finite`.
- **Angle parameter**: `HarmonicTrinomial.unimodularTheta`,
  `HarmonicTrinomial.unimodularTheta_def`, `HarmonicTrinomial.unimodularTheta_one_one`,
  `HarmonicTrinomial.unimodularTheta_one_neg_one`, `HarmonicTrinomial.unimodularTheta_neg_one_one`,
  `HarmonicTrinomial.unimodularTheta_neg_one_neg_one`, `HarmonicTrinomial.unimodularTheta_of_ne`,
  `HarmonicTrinomial.exp_unimodularTheta_ne_exp_neg`.
- **Congruence conditions**: `HarmonicTrinomial.unimodularCongruence`,
  `HarmonicTrinomial.unimodularCongruence_def`, `HarmonicTrinomial.unimodularCongruence_one_one`,
  `HarmonicTrinomial.unimodularCongruence_one_neg_one`,
  `HarmonicTrinomial.unimodularCongruence_neg_one_one`,
  `HarmonicTrinomial.unimodularCongruence_neg_one_neg_one`,
  `HarmonicTrinomial.intModEq_four_sub_zero_iff_natModEq`.
- **Explicit zero formulas**: `HarmonicTrinomial.explicitZeroPos`,
  `HarmonicTrinomial.explicitZeroPos_def`, `HarmonicTrinomial.explicitZeroNeg`,
  `HarmonicTrinomial.explicitZeroNeg_def`, `HarmonicTrinomial.norm_explicitZeroPos`,
  `HarmonicTrinomial.norm_explicitZeroNeg`, `HarmonicTrinomial.explicitZeroPos_pow_gcd`,
  `HarmonicTrinomial.explicitZeroNeg_pow_gcd`,
  `HarmonicTrinomial.explicitZeroPos_ne_explicitZeroNeg`.

## Source correspondence

Corresponds to `Unimodular_harmonic_trinomials.tex`:
- `eq:H`: `HarmonicTrinomial.harmonicTrinomial`, `HarmonicTrinomial.harmonicTrinomial_def`,
  `HarmonicTrinomial.harmonicTrinomial_starRingEnd`.
- `eq:polynomial-reduction`: `HarmonicTrinomial.selmerReductionPoly`,
  `HarmonicTrinomial.selmerReductionPoly_def`, `HarmonicTrinomial.selmerReductionPoly_eval`,
  `HarmonicTrinomial.selmerReductionPoly_ne_zero`, `HarmonicTrinomial.starRingEnd_pow_eq_inv_pow`,
  `HarmonicTrinomial.starRingEnd_pow_eq_zpow`,
  `HarmonicTrinomial.harmonicTrinomial_eq_mul_selmerReductionPoly`,
  `HarmonicTrinomial.harmonicTrinomial_eq_zero_iff_selmerReductionPoly_isRoot`,
  `HarmonicTrinomial.mem_unimodularZeros_iff_isRoot`.
- `eq:n0k0` and `thm:main`: `HarmonicTrinomial.unimodularZeros`,
  `HarmonicTrinomial.unimodularCongruence`, `HarmonicTrinomial.unimodularCongruence_def`,
  `HarmonicTrinomial.unimodularCongruence_one_one`,
  `HarmonicTrinomial.unimodularCongruence_one_neg_one`,
  `HarmonicTrinomial.unimodularCongruence_neg_one_one`,
  `HarmonicTrinomial.unimodularCongruence_neg_one_neg_one`.
- `cor:explicit` and `eq:explicit-roots`: `HarmonicTrinomial.unimodularTheta`,
  `HarmonicTrinomial.exp_unimodularTheta_ne_exp_neg`, `HarmonicTrinomial.explicitZeroPos`,
  `HarmonicTrinomial.explicitZeroNeg`, `HarmonicTrinomial.explicitZeroPos_pow_gcd`,
  `HarmonicTrinomial.explicitZeroNeg_pow_gcd`,
  `HarmonicTrinomial.explicitZeroPos_ne_explicitZeroNeg`.

## Formalization Notes

None.
-/

@[expose] public section

namespace HarmonicTrinomial

/-! ### Harmonic Trinomials and Polynomial Reduction -/

/-- The harmonic trinomial $H_{\varepsilon,\delta}(z) = z^n + \varepsilon \overline{z}^k + \delta$
for natural exponents `n`, `k` and integer sign parameters `ε`, `δ`. -/
noncomputable def harmonicTrinomial (n k : ℕ) (ε δ : ℤ) (z : ℂ) : ℂ :=
  z ^ n + (ε : ℂ) * starRingEnd ℂ z ^ k + (δ : ℂ)

/-- Definitional unfolding of `HarmonicTrinomial.harmonicTrinomial`. -/
theorem harmonicTrinomial_def (n k : ℕ) (ε δ : ℤ) (z : ℂ) :
    harmonicTrinomial n k ε δ z = z ^ n + (ε : ℂ) * starRingEnd ℂ z ^ k + (δ : ℂ) := rfl

/-- Complex conjugation commutes with evaluating `HarmonicTrinomial.harmonicTrinomial`, since `ε`
and `δ` are real integers. -/
theorem harmonicTrinomial_starRingEnd (n k : ℕ) (ε δ : ℤ) (z : ℂ) :
    harmonicTrinomial n k ε δ (starRingEnd ℂ z) =
      starRingEnd ℂ (harmonicTrinomial n k ε δ z) := by
  simp only [harmonicTrinomial_def, map_add, map_mul, map_pow, map_intCast,
    starRingEnd_self_apply]

/-- The univariate polynomial $T(X) = X^{n+k} + \delta X^k + \varepsilon \in \mathbb{C}[X]$
obtained by multiplying $H_{\varepsilon,\delta}(z)$ by $z^k$ on the unit circle. -/
noncomputable def selmerReductionPoly (n k : ℕ) (ε δ : ℤ) : Polynomial ℂ :=
  Polynomial.X ^ (n + k) + Polynomial.C (δ : ℂ) * Polynomial.X ^ k + Polynomial.C (ε : ℂ)

/-- Definitional unfolding of `HarmonicTrinomial.selmerReductionPoly`. -/
theorem selmerReductionPoly_def (n k : ℕ) (ε δ : ℤ) :
    selmerReductionPoly n k ε δ =
      Polynomial.X ^ (n + k) + Polynomial.C (δ : ℂ) * Polynomial.X ^ k + Polynomial.C (ε : ℂ) :=
  rfl

/-- Evaluation of `HarmonicTrinomial.selmerReductionPoly` at `z : ℂ`. -/
@[simp, grind =]
theorem selmerReductionPoly_eval (n k : ℕ) (ε δ : ℤ) (z : ℂ) :
    (selmerReductionPoly n k ε δ).eval z = z ^ (n + k) + (δ : ℂ) * z ^ k + (ε : ℂ) := by
  simp [selmerReductionPoly_def]

/-- For `0 < n`, the reduction polynomial `HarmonicTrinomial.selmerReductionPoly n k ε δ` is
nonzero, having coefficient `1` in degree `n + k`. -/
theorem selmerReductionPoly_ne_zero {n k : ℕ} (hn : 0 < n) (ε δ : ℤ) :
    selmerReductionPoly n k ε δ ≠ 0 := by
  intro hzero
  have hcoeff : (selmerReductionPoly n k ε δ).coeff (n + k) = 1 := by
    rw [selmerReductionPoly_def, Polynomial.coeff_add, Polynomial.coeff_add,
      Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C]
    simp [hn.ne']
  rw [hzero, Polynomial.coeff_zero] at hcoeff
  exact zero_ne_one hcoeff

/-! ### Unimodular Zero Set and Unit-Circle Reduction -/

/-- The set of unimodular zeros of `HarmonicTrinomial.harmonicTrinomial n k ε δ`, i.e., complex
numbers `z` with `‖z‖ = 1` satisfying `harmonicTrinomial n k ε δ z = 0`. -/
def unimodularZeros (n k : ℕ) (ε δ : ℤ) : Set ℂ :=
  {z : ℂ | ‖z‖ = 1 ∧ harmonicTrinomial n k ε δ z = 0}

/-- Definitional unfolding of `HarmonicTrinomial.unimodularZeros`. -/
theorem unimodularZeros_def (n k : ℕ) (ε δ : ℤ) :
    unimodularZeros n k ε δ = {z : ℂ | ‖z‖ = 1 ∧ harmonicTrinomial n k ε δ z = 0} := rfl

/-- Membership characterization for `HarmonicTrinomial.unimodularZeros`. -/
@[simp, grind =]
theorem mem_unimodularZeros {n k : ℕ} {ε δ : ℤ} {z : ℂ} :
    z ∈ unimodularZeros n k ε δ ↔ ‖z‖ = 1 ∧ harmonicTrinomial n k ε δ z = 0 := Iff.rfl

/-- Every unimodular zero lies on the unit sphere `Metric.sphere 0 1` in `ℂ`. -/
theorem unimodularZeros_subset_sphere (n k : ℕ) (ε δ : ℤ) :
    unimodularZeros n k ε δ ⊆ Metric.sphere (0 : ℂ) 1 := by
  intro z hz
  rw [mem_sphere_zero_iff_norm]
  exact (mem_unimodularZeros.mp hz).1

/-- The set of unimodular zeros is closed under complex conjugation. -/
theorem conj_mem_unimodularZeros {n k : ℕ} {ε δ : ℤ} {z : ℂ}
    (hz : z ∈ unimodularZeros n k ε δ) :
    starRingEnd ℂ z ∈ unimodularZeros n k ε δ := by
  rw [mem_unimodularZeros] at hz ⊢
  refine ⟨?_, ?_⟩
  · rw [Complex.norm_conj]
    exact hz.1
  · rw [harmonicTrinomial_starRingEnd, hz.2, map_zero]

/-- On the unit circle `‖z‖ = 1`, the `k`-th power of the complex conjugate equals `(z ^ k)⁻¹`. -/
theorem starRingEnd_pow_eq_inv_pow {z : ℂ} (hz : ‖z‖ = 1) (k : ℕ) :
    (starRingEnd ℂ z) ^ k = (z ^ k)⁻¹ := by
  have hnormSq : Complex.normSq z = 1 := by
    rw [Complex.normSq_eq_norm_sq, hz, one_pow]
  have hconj : starRingEnd ℂ z = z⁻¹ := by
    rw [Complex.inv_def, hnormSq, inv_one, Complex.ofReal_one, mul_one]
  rw [hconj, inv_pow]

/-- On the unit circle `‖z‖ = 1`, the `k`-th power of the complex conjugate equals
`z ^ (-(k : ℤ))`. -/
theorem starRingEnd_pow_eq_zpow {z : ℂ} (hz : ‖z‖ = 1) (k : ℕ) :
    (starRingEnd ℂ z) ^ k = z ^ (-(k : ℤ)) := by
  rw [starRingEnd_pow_eq_inv_pow hz k, zpow_neg, zpow_natCast]

/-- On the unit circle `‖z‖ = 1`, `harmonicTrinomial n k ε δ z` factors as `(z ^ k)⁻¹` times the
evaluation of `selmerReductionPoly n k ε δ` at `z`. -/
theorem harmonicTrinomial_eq_mul_selmerReductionPoly {z : ℂ} (hz : ‖z‖ = 1)
    (n k : ℕ) (ε δ : ℤ) :
    harmonicTrinomial n k ε δ z = (z ^ k)⁻¹ * (selmerReductionPoly n k ε δ).eval z := by
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hz
    exact zero_ne_one hz
  have hzk : z ^ k ≠ 0 := pow_ne_zero k hz0
  rw [harmonicTrinomial_def, selmerReductionPoly_eval, starRingEnd_pow_eq_inv_pow hz k, pow_add]
  field_simp [hzk]
  ring

/-- On the unit circle `‖z‖ = 1`, `harmonicTrinomial n k ε δ z = 0` if and only if `z` is a root
of `selmerReductionPoly n k ε δ`. -/
theorem harmonicTrinomial_eq_zero_iff_selmerReductionPoly_isRoot {z : ℂ} (hz : ‖z‖ = 1)
    (n k : ℕ) (ε δ : ℤ) :
    harmonicTrinomial n k ε δ z = 0 ↔ (selmerReductionPoly n k ε δ).IsRoot z := by
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hz
    exact zero_ne_one hz
  have hinv : (z ^ k)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero k hz0)
  rw [harmonicTrinomial_eq_mul_selmerReductionPoly hz, mul_eq_zero, or_iff_right hinv,
    Polynomial.IsRoot]

/-- A complex number `z` belongs to `unimodularZeros n k ε δ` if and only if `‖z‖ = 1` and `z` is
a root of `selmerReductionPoly n k ε δ`. -/
theorem mem_unimodularZeros_iff_isRoot {n k : ℕ} {ε δ : ℤ} {z : ℂ} :
    z ∈ unimodularZeros n k ε δ ↔ ‖z‖ = 1 ∧ (selmerReductionPoly n k ε δ).IsRoot z := by
  rw [mem_unimodularZeros]
  exact and_congr_right fun hz ↦
    harmonicTrinomial_eq_zero_iff_selmerReductionPoly_isRoot hz n k ε δ

/-- For `0 < n`, the set `HarmonicTrinomial.unimodularZeros n k ε δ` is finite. -/
theorem unimodularZeros_finite {n k : ℕ} (hn : 0 < n) (ε δ : ℤ) :
    (unimodularZeros n k ε δ).Finite := by
  refine Set.Finite.subset
    (Polynomial.finite_setOfPred_isRoot (selmerReductionPoly_ne_zero (k := k) hn ε δ)) ?_
  intro z hz
  exact (mem_unimodularZeros_iff_isRoot.mp hz).2

/-! ### Angle Parameter and Congruence Conditions -/

/-- The angle parameter $\theta \in \{2\pi/3, \pi/3\}$ in the explicit parameterization of
unimodular zeros: $2\pi/3$ when $(\varepsilon, \delta) = (1, 1)$ and $\pi/3$ otherwise. -/
noncomputable def unimodularTheta (ε δ : ℤ) : ℝ :=
  if ε = 1 ∧ δ = 1 then 2 * Real.pi / 3 else Real.pi / 3

/-- Definitional unfolding of `HarmonicTrinomial.unimodularTheta`. -/
theorem unimodularTheta_def (ε δ : ℤ) :
    unimodularTheta ε δ = if ε = 1 ∧ δ = 1 then 2 * Real.pi / 3 else Real.pi / 3 := rfl

/-- Value of `HarmonicTrinomial.unimodularTheta` at `(1, 1)`. -/
@[simp, grind =]
theorem unimodularTheta_one_one : unimodularTheta 1 1 = 2 * Real.pi / 3 := by
  simp [unimodularTheta_def]

/-- Value of `HarmonicTrinomial.unimodularTheta` at `(1, -1)`. -/
@[simp, grind =]
theorem unimodularTheta_one_neg_one : unimodularTheta 1 (-1) = Real.pi / 3 := by
  simp [unimodularTheta_def]

/-- Value of `HarmonicTrinomial.unimodularTheta` at `(-1, 1)`. -/
@[simp, grind =]
theorem unimodularTheta_neg_one_one : unimodularTheta (-1) 1 = Real.pi / 3 := by
  simp [unimodularTheta_def]

/-- Value of `HarmonicTrinomial.unimodularTheta` at `(-1, -1)`. -/
@[simp, grind =]
theorem unimodularTheta_neg_one_neg_one : unimodularTheta (-1) (-1) = Real.pi / 3 := by
  simp [unimodularTheta_def]

/-- Value of `HarmonicTrinomial.unimodularTheta` when `(ε, δ) ≠ (1, 1)`. -/
theorem unimodularTheta_of_ne {ε δ : ℤ} (h : (ε, δ) ≠ (1, 1)) :
    unimodularTheta ε δ = Real.pi / 3 := by
  have h' : ¬(ε = 1 ∧ δ = 1) := fun ⟨h1, h2⟩ ↦ h (by simp [h1, h2])
  simp [unimodularTheta_def, h']

/-- For any integers `ε`, `δ`, $\exp(\mathrm{i}\theta) \ne \exp(-\mathrm{i}\theta)$, ensuring
disjointness of the two sign branches of explicit unimodular zeros. -/
theorem exp_unimodularTheta_ne_exp_neg (ε δ : ℤ) :
    Complex.exp ((unimodularTheta ε δ : ℂ) * Complex.I) ≠
      Complex.exp ((-unimodularTheta ε δ : ℂ) * Complex.I) := by
  intro h
  rw [Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨m, hm⟩ := h
  have hre : (unimodularTheta ε δ : ℂ) = (-unimodularTheta ε δ : ℂ) + m * (2 * Real.pi) := by
    apply mul_right_cancel₀ Complex.I_ne_zero
    simpa [add_mul, mul_assoc] using hm
  have hreal : unimodularTheta ε δ = -unimodularTheta ε δ + m * (2 * Real.pi) := by
    exact_mod_cast hre
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  by_cases h11 : ε = 1 ∧ δ = 1
  · simp only [unimodularTheta_def, h11, and_self, ↓reduceIte] at hreal
    have hm_eq : (m : ℝ) * 3 = 2 := by
      apply mul_right_cancel₀ hpi
      linarith
    have hm_int : m * 3 = 2 := by exact_mod_cast hm_eq
    omega
  · simp only [unimodularTheta_def, h11, ↓reduceIte] at hreal
    have hm_eq : (m : ℝ) * 3 = 1 := by
      apply mul_right_cancel₀ hpi
      linarith
    have hm_int : m * 3 = 1 := by exact_mod_cast hm_eq
    omega

/-- The arithmetic congruence condition on $n_0 = n / \gcd(n, k)$ and $k_0 = k / \gcd(n, k)$
characterizing when `harmonicTrinomial n k ε δ` admits unimodular zeros. -/
def unimodularCongruence (n k : ℕ) (ε δ : ℤ) : Prop :=
  let g := Nat.gcd n k
  let n₀ := n / g
  let k₀ := k / g
  (ε = 1 ∧ δ = 1 ∧ n₀ ≡ k₀ [MOD 3]) ∨
  (ε = 1 ∧ δ = -1 ∧ n₀ ≡ k₀ [MOD 6]) ∨
  (ε = -1 ∧ δ = 1 ∧ n₀ + 2 * k₀ ≡ 0 [MOD 6]) ∨
  (ε = -1 ∧ δ = -1 ∧ ((4 * (n₀ : ℤ) - (k₀ : ℤ)) ≡ 0 [ZMOD 6]))

/-- Definitional unfolding of `HarmonicTrinomial.unimodularCongruence`. -/
theorem unimodularCongruence_def (n k : ℕ) (ε δ : ℤ) :
    unimodularCongruence n k ε δ ↔
      let g := Nat.gcd n k
      let n₀ := n / g
      let k₀ := k / g
      (ε = 1 ∧ δ = 1 ∧ n₀ ≡ k₀ [MOD 3]) ∨
      (ε = 1 ∧ δ = -1 ∧ n₀ ≡ k₀ [MOD 6]) ∨
      (ε = -1 ∧ δ = 1 ∧ n₀ + 2 * k₀ ≡ 0 [MOD 6]) ∨
      (ε = -1 ∧ δ = -1 ∧ ((4 * (n₀ : ℤ) - (k₀ : ℤ)) ≡ 0 [ZMOD 6])) := Iff.rfl

/-- Characterization of `HarmonicTrinomial.unimodularCongruence` for `(ε, δ) = (1, 1)`. -/
@[simp, grind =]
theorem unimodularCongruence_one_one (n k : ℕ) :
    unimodularCongruence n k 1 1 ↔ n / Nat.gcd n k ≡ k / Nat.gcd n k [MOD 3] := by
  simp [unimodularCongruence_def]

/-- Characterization of `HarmonicTrinomial.unimodularCongruence` for `(ε, δ) = (1, -1)`. -/
@[simp, grind =]
theorem unimodularCongruence_one_neg_one (n k : ℕ) :
    unimodularCongruence n k 1 (-1) ↔ n / Nat.gcd n k ≡ k / Nat.gcd n k [MOD 6] := by
  simp [unimodularCongruence_def]

/-- Characterization of `HarmonicTrinomial.unimodularCongruence` for `(ε, δ) = (-1, 1)`. -/
@[simp, grind =]
theorem unimodularCongruence_neg_one_one (n k : ℕ) :
    unimodularCongruence n k (-1) 1 ↔
      n / Nat.gcd n k + 2 * (k / Nat.gcd n k) ≡ 0 [MOD 6] := by
  simp [unimodularCongruence_def]

/-- Characterization of `HarmonicTrinomial.unimodularCongruence` for `(ε, δ) = (-1, -1)`. -/
@[simp, grind =]
theorem unimodularCongruence_neg_one_neg_one (n k : ℕ) :
    unimodularCongruence n k (-1) (-1) ↔
      ((4 * ((n / Nat.gcd n k : ℕ) : ℤ) - ((k / Nat.gcd n k : ℕ) : ℤ)) ≡ 0 [ZMOD 6]) := by
  simp [unimodularCongruence_def]

/-- Equivalence between the integer congruence `4 * a - b ≡ 0 [ZMOD 6]` and the natural-number
congruence `4 * a - b ≡ 0 [MOD 6]` when `b ≤ 4 * a`. -/
theorem intModEq_four_sub_zero_iff_natModEq {a b : ℕ} (hab : b ≤ 4 * a) :
    ((4 * (a : ℤ) - (b : ℤ)) ≡ 0 [ZMOD 6]) ↔ 4 * a - b ≡ 0 [MOD 6] := by
  have hcast : (4 * (a : ℤ) - (b : ℤ)) = ((4 * a - b : ℕ) : ℤ) := by
    rw [Int.ofNat_sub hab]
    push_cast
    rfl
  rw [hcast]
  exact Int.natCast_modEq_iff

/-! ### Explicit Unimodular Zeros -/

/-- The positive-angle branch $z_j^+ = \exp(\mathrm{i}(\theta + 2\pi j)/\gcd(n, k))$ of explicit
unimodular zero candidates. -/
noncomputable def explicitZeroPos (n k : ℕ) (ε δ : ℤ) (j : ℕ) : ℂ :=
  Complex.exp (Complex.I * (((unimodularTheta ε δ + 2 * Real.pi * j) / (Nat.gcd n k))))

/-- Definitional unfolding of `HarmonicTrinomial.explicitZeroPos`. -/
theorem explicitZeroPos_def (n k : ℕ) (ε δ : ℤ) (j : ℕ) :
    explicitZeroPos n k ε δ j =
      Complex.exp (Complex.I * (((unimodularTheta ε δ + 2 * Real.pi * j) / (Nat.gcd n k)))) :=
  rfl

/-- The negative-angle branch $z_j^- = \exp(\mathrm{i}(-\theta + 2\pi j)/\gcd(n, k))$ of explicit
unimodular zero candidates. -/
noncomputable def explicitZeroNeg (n k : ℕ) (ε δ : ℤ) (j : ℕ) : ℂ :=
  Complex.exp (Complex.I * (((-unimodularTheta ε δ + 2 * Real.pi * j) / (Nat.gcd n k))))

/-- Definitional unfolding of `HarmonicTrinomial.explicitZeroNeg`. -/
theorem explicitZeroNeg_def (n k : ℕ) (ε δ : ℤ) (j : ℕ) :
    explicitZeroNeg n k ε δ j =
      Complex.exp (Complex.I * (((-unimodularTheta ε δ + 2 * Real.pi * j) / (Nat.gcd n k)))) :=
  rfl

/-- Every point `HarmonicTrinomial.explicitZeroPos n k ε δ j` has unit modulus. -/
@[simp, grind =]
theorem norm_explicitZeroPos (n k : ℕ) (ε δ : ℤ) (j : ℕ) :
    ‖explicitZeroPos n k ε δ j‖ = 1 := by
  rw [explicitZeroPos_def]
  have hcast :
      (((unimodularTheta ε δ : ℂ) + 2 * Real.pi * j) / (Nat.gcd n k)) =
        (((unimodularTheta ε δ + 2 * Real.pi * j) / (Nat.gcd n k : ℝ) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast]
  exact Complex.norm_exp_I_mul_ofReal _

/-- Every point `HarmonicTrinomial.explicitZeroNeg n k ε δ j` has unit modulus. -/
@[simp, grind =]
theorem norm_explicitZeroNeg (n k : ℕ) (ε δ : ℤ) (j : ℕ) :
    ‖explicitZeroNeg n k ε δ j‖ = 1 := by
  rw [explicitZeroNeg_def]
  have hcast :
      ((-(unimodularTheta ε δ : ℂ) + 2 * Real.pi * j) / (Nat.gcd n k)) =
        (((-unimodularTheta ε δ + 2 * Real.pi * j) / (Nat.gcd n k : ℝ) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast]
  exact Complex.norm_exp_I_mul_ofReal _

/-- Raising `HarmonicTrinomial.explicitZeroPos n k ε δ j` to the power `Nat.gcd n k` yields
$\exp(\mathrm{i}\theta)$ whenever `1 ≤ k`. -/
theorem explicitZeroPos_pow_gcd {n k : ℕ} (hk : 1 ≤ k) (ε δ : ℤ) (j : ℕ) :
    explicitZeroPos n k ε δ j ^ Nat.gcd n k =
      Complex.exp ((unimodularTheta ε δ : ℂ) * Complex.I) := by
  have hg : Nat.gcd n k ≠ 0 := (Nat.gcd_pos_of_pos_right n hk).ne'
  have hgC : ((Nat.gcd n k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hg
  rw [explicitZeroPos_def, ← Complex.exp_nat_mul]
  have harg :
      (Nat.gcd n k : ℂ) *
          (Complex.I * (((unimodularTheta ε δ + 2 * Real.pi * j) / (Nat.gcd n k)))) =
        (unimodularTheta ε δ : ℂ) * Complex.I + j * (2 * Real.pi * Complex.I) := by
    field_simp [hgC]
  rw [harg, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]

/-- Raising `HarmonicTrinomial.explicitZeroNeg n k ε δ j` to the power `Nat.gcd n k` yields
$\exp(-\mathrm{i}\theta)$ whenever `1 ≤ k`. -/
theorem explicitZeroNeg_pow_gcd {n k : ℕ} (hk : 1 ≤ k) (ε δ : ℤ) (j : ℕ) :
    explicitZeroNeg n k ε δ j ^ Nat.gcd n k =
      Complex.exp ((-unimodularTheta ε δ : ℂ) * Complex.I) := by
  have hg : Nat.gcd n k ≠ 0 := (Nat.gcd_pos_of_pos_right n hk).ne'
  have hgC : ((Nat.gcd n k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hg
  rw [explicitZeroNeg_def, ← Complex.exp_nat_mul]
  have harg :
      (Nat.gcd n k : ℂ) *
          (Complex.I * (((-unimodularTheta ε δ + 2 * Real.pi * j) / (Nat.gcd n k)))) =
        (-unimodularTheta ε δ : ℂ) * Complex.I + j * (2 * Real.pi * Complex.I) := by
    field_simp [hgC]
  rw [harg, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]

/-- For `1 ≤ k`, the positive-angle and negative-angle explicit zero families are pairwise
disjoint for all indices `j₁`, `j₂`. -/
theorem explicitZeroPos_ne_explicitZeroNeg {n k : ℕ} (hk : 1 ≤ k) (ε δ : ℤ) (j₁ j₂ : ℕ) :
    explicitZeroPos n k ε δ j₁ ≠ explicitZeroNeg n k ε δ j₂ := by
  intro heq
  have hpow := congrArg (fun z : ℂ ↦ z ^ Nat.gcd n k) heq
  rw [explicitZeroPos_pow_gcd hk ε δ j₁, explicitZeroNeg_pow_gcd hk ε δ j₂] at hpow
  exact exp_unimodularTheta_ne_exp_neg ε δ hpow

end HarmonicTrinomial
