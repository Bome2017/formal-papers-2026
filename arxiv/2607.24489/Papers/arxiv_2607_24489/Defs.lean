module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atiratch Laoharenoo and
   Chanatip Sujsuntinukul, "Asymptotic areas between powers of sine and cosine curves",
   arXiv:2607.24489 (v1), https://arxiv.org/abs/2607.24489.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Definitions and Finite-Frequency Identities for Asymptotic Trigonometric Areas

This module introduces the core integrand difference functions, finite-frequency area sequences,
and asymptotic area limits for the powers of sine and cosine curves, together with their basic
continuity, integrability, Lipschitz regularity, uniform convergence, reflection symmetry, and
periodicity identities.

## Main declarations

- `sinPowDiff`, `cosPowDiff`: the $n$-th power difference integrands
  $\sin^n(kx) - \sin^n x$ and $\cos^n(kx) - \cos^n x$.
- `sinHarmDiff`, `cosHarmDiff`: the harmonic difference integrands
  $\sin(jkx) - \sin(jx)$ and $\cos(jkx) - \cos(jx)$.
- `sinAreaSeq`, `sinHalfAreaSeq`, `cosAreaSeq`, `cosHalfAreaSeq`: the
  finite-frequency area integrals over $[0, \rho\pi]$ and $[\pi/2, \rho\pi]$.
- `asympSinArea`, `asympSinHalfArea`, `asympCosArea`, `asympCosHalfArea`:
  the asymptotic area limits as $k \to \infty$.
- `abs_sinAreaSeq_sub_le`, `abs_cosAreaSeq_sub_le`,
  `abs_sinHalfAreaSeq_sub_le`, `abs_cosHalfAreaSeq_sub_le` and their
  `TendstoUniformly` counterparts: uniform $2\pi$-Lipschitz continuity in $\rho$.
- `sinHalfAreaSeq_eq_sub_of_even`, `sinHalfAreaSeq_eq_sub_of_odd_right`,
  `cosHalfAreaSeq_eq_sub_of_even`, `cosHalfAreaSeq_eq_sub_of_odd_right`: reflection
  identities on $[\pi/2, \rho\pi]$.
- `sinAreaSeq_eq_of_even_floor`, `sinAreaSeq_eq_of_odd_floor`,
  `cosAreaSeq_eq_of_even_floor`, `cosAreaSeq_eq_of_odd_floor`: finite-frequency
  periodicity and reflection decompositions for $\rho \ge 0$.

## Source correspondence

Formalized from `arXiv:2607.24489v1`:
- Section 1 (definitions of $s_{n,k}$, $c_{n,k}$, $I_{n,k,\rho}$, $R_{n,k,\rho}$, $J_{n,k,\rho}$,
  $T_{n,k,\rho}$, $I_{n,\rho}$, $R_{n,\rho}$, $J_{n,\rho}$, $T_{n,\rho}$).
- Section 2.2 (definitions of $f_{j,k}$ and $g_{j,k}$).
- Section 5 (reflection identities in the proof of ).
- Section 6 (periodicity/reflection claims and finite-$k$ identities in the proof of
  ).
- Section 7 (uniform $2\pi$-Lipschitz bound and uniform convergence in $\rho$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_24489

open Filter MeasureTheory Topology

/-! ### Integrand difference functions -/

/-- The difference $\sin^n(kx) - \sin^n x$ between the $n$-th powers of scaled and unscaled
sine curves. -/
noncomputable def sinPowDiff (n k : ℕ) (x : ℝ) : ℝ :=
  Real.sin ((k : ℝ) * x) ^ n - Real.sin x ^ n

/-- The difference $\cos^n(kx) - \cos^n x$ between the $n$-th powers of scaled and unscaled
cosine curves. -/
noncomputable def cosPowDiff (n k : ℕ) (x : ℝ) : ℝ :=
  Real.cos ((k : ℝ) * x) ^ n - Real.cos x ^ n

/-- The harmonic sine difference $\sin(jkx) - \sin(jx)$. -/
noncomputable def sinHarmDiff (j k : ℕ) (x : ℝ) : ℝ :=
  Real.sin ((j : ℝ) * (k : ℝ) * x) - Real.sin ((j : ℝ) * x)

/-- The harmonic cosine difference $\cos(jkx) - \cos(jx)$. -/
noncomputable def cosHarmDiff (j k : ℕ) (x : ℝ) : ℝ :=
  Real.cos ((j : ℝ) * (k : ℝ) * x) - Real.cos ((j : ℝ) * x)

lemma sinPowDiff_def (n k : ℕ) (x : ℝ) :
    sinPowDiff n k x = Real.sin ((k : ℝ) * x) ^ n - Real.sin x ^ n := by
  rfl

lemma cosPowDiff_def (n k : ℕ) (x : ℝ) :
    cosPowDiff n k x = Real.cos ((k : ℝ) * x) ^ n - Real.cos x ^ n := by
  rfl

lemma sinHarmDiff_def (j k : ℕ) (x : ℝ) :
    sinHarmDiff j k x = Real.sin ((j : ℝ) * (k : ℝ) * x) - Real.sin ((j : ℝ) * x) := by
  rfl

lemma cosHarmDiff_def (j k : ℕ) (x : ℝ) :
    cosHarmDiff j k x = Real.cos ((j : ℝ) * (k : ℝ) * x) - Real.cos ((j : ℝ) * x) := by
  rfl

@[simp, grind =]
lemma sinPowDiff_zero (k : ℕ) (x : ℝ) : sinPowDiff 0 k x = 0 := by
  simp [sinPowDiff]

@[simp, grind =]
lemma cosPowDiff_zero (k : ℕ) (x : ℝ) : cosPowDiff 0 k x = 0 := by
  simp [cosPowDiff]

@[simp, grind =]
lemma sinHarmDiff_zero_left (k : ℕ) (x : ℝ) : sinHarmDiff 0 k x = 0 := by
  simp [sinHarmDiff]

@[simp, grind =]
lemma cosHarmDiff_zero_left (k : ℕ) (x : ℝ) : cosHarmDiff 0 k x = 0 := by
  simp [cosHarmDiff]

/-! ### Area sequences and asymptotic limits -/

/-- The finite-frequency area integral $\int_0^{\rho\pi} |\sin^n(kx) - \sin^n x| \, dx$. -/
noncomputable def sinAreaSeq (n k : ℕ) (ρ : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..(ρ * Real.pi), |sinPowDiff n k x|

/-- The finite-frequency half-interval area integral
$\int_{\pi/2}^{\rho\pi} |\sin^n(kx) - \sin^n x| \, dx$. -/
noncomputable def sinHalfAreaSeq (n k : ℕ) (ρ : ℝ) : ℝ :=
  ∫ x in (Real.pi / 2)..(ρ * Real.pi), |sinPowDiff n k x|

/-- The finite-frequency area integral $\int_0^{\rho\pi} |\cos^n(kx) - \cos^n x| \, dx$. -/
noncomputable def cosAreaSeq (n k : ℕ) (ρ : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..(ρ * Real.pi), |cosPowDiff n k x|

/-- The finite-frequency half-interval area integral
$\int_{\pi/2}^{\rho\pi} |\cos^n(kx) - \cos^n x| \, dx$. -/
noncomputable def cosHalfAreaSeq (n k : ℕ) (ρ : ℝ) : ℝ :=
  ∫ x in (Real.pi / 2)..(ρ * Real.pi), |cosPowDiff n k x|

/-- The asymptotic area limit $\lim_{k \to \infty} \int_0^{\rho\pi} |\sin^n(kx) - \sin^n x| \, dx$.
-/
noncomputable def asympSinArea (n : ℕ) (ρ : ℝ) : ℝ :=
  limUnder Filter.atTop (fun k : ℕ ↦ sinAreaSeq n k ρ)

/-- The asymptotic half-interval area limit
$\lim_{k \to \infty} \int_{\pi/2}^{\rho\pi} |\sin^n(kx) - \sin^n x| \, dx$. -/
noncomputable def asympSinHalfArea (n : ℕ) (ρ : ℝ) : ℝ :=
  limUnder Filter.atTop (fun k : ℕ ↦ sinHalfAreaSeq n k ρ)

/-- The asymptotic area limit $\lim_{k \to \infty} \int_0^{\rho\pi} |\cos^n(kx) - \cos^n x| \, dx$.
-/
noncomputable def asympCosArea (n : ℕ) (ρ : ℝ) : ℝ :=
  limUnder Filter.atTop (fun k : ℕ ↦ cosAreaSeq n k ρ)

/-- The asymptotic half-interval area limit
$\lim_{k \to \infty} \int_{\pi/2}^{\rho\pi} |\cos^n(kx) - \cos^n x| \, dx$. -/
noncomputable def asympCosHalfArea (n : ℕ) (ρ : ℝ) : ℝ :=
  limUnder Filter.atTop (fun k : ℕ ↦ cosHalfAreaSeq n k ρ)

lemma sinAreaSeq_def (n k : ℕ) (ρ : ℝ) :
    sinAreaSeq n k ρ = ∫ x in (0 : ℝ)..(ρ * Real.pi), |sinPowDiff n k x| := by
  rfl

lemma sinHalfAreaSeq_def (n k : ℕ) (ρ : ℝ) :
    sinHalfAreaSeq n k ρ = ∫ x in (Real.pi / 2)..(ρ * Real.pi), |sinPowDiff n k x| := by
  rfl

lemma cosAreaSeq_def (n k : ℕ) (ρ : ℝ) :
    cosAreaSeq n k ρ = ∫ x in (0 : ℝ)..(ρ * Real.pi), |cosPowDiff n k x| := by
  rfl

lemma cosHalfAreaSeq_def (n k : ℕ) (ρ : ℝ) :
    cosHalfAreaSeq n k ρ = ∫ x in (Real.pi / 2)..(ρ * Real.pi), |cosPowDiff n k x| := by
  rfl

lemma asympSinArea_def (n : ℕ) (ρ : ℝ) :
    asympSinArea n ρ = limUnder Filter.atTop (fun k : ℕ ↦ sinAreaSeq n k ρ) := by
  rfl

lemma asympSinHalfArea_def (n : ℕ) (ρ : ℝ) :
    asympSinHalfArea n ρ = limUnder Filter.atTop (fun k : ℕ ↦ sinHalfAreaSeq n k ρ) := by
  rfl

lemma asympCosArea_def (n : ℕ) (ρ : ℝ) :
    asympCosArea n ρ = limUnder Filter.atTop (fun k : ℕ ↦ cosAreaSeq n k ρ) := by
  rfl

lemma asympCosHalfArea_def (n : ℕ) (ρ : ℝ) :
    asympCosHalfArea n ρ = limUnder Filter.atTop (fun k : ℕ ↦ cosHalfAreaSeq n k ρ) := by
  rfl

/-- If the sine area sequence converges to `L`, then `asympSinArea n ρ = L`. -/
lemma asympSinArea_eq_of_tendsto {n : ℕ} {ρ L : ℝ}
    (h : Filter.Tendsto (fun k : ℕ ↦ sinAreaSeq n k ρ) Filter.atTop (𝓝 L)) :
    asympSinArea n ρ = L :=
  h.limUnder_eq

/-- If the half-interval sine area sequence converges to `L`, then `asympSinHalfArea n ρ = L`. -/
lemma asympSinHalfArea_eq_of_tendsto {n : ℕ} {ρ L : ℝ}
    (h : Filter.Tendsto (fun k : ℕ ↦ sinHalfAreaSeq n k ρ) Filter.atTop (𝓝 L)) :
    asympSinHalfArea n ρ = L :=
  h.limUnder_eq

/-- If the cosine area sequence converges to `L`, then `asympCosArea n ρ = L`. -/
lemma asympCosArea_eq_of_tendsto {n : ℕ} {ρ L : ℝ}
    (h : Filter.Tendsto (fun k : ℕ ↦ cosAreaSeq n k ρ) Filter.atTop (𝓝 L)) :
    asympCosArea n ρ = L :=
  h.limUnder_eq

/-- If the half-interval cosine area sequence converges to `L`, then `asympCosHalfArea n ρ = L`. -/
lemma asympCosHalfArea_eq_of_tendsto {n : ℕ} {ρ L : ℝ}
    (h : Filter.Tendsto (fun k : ℕ ↦ cosHalfAreaSeq n k ρ) Filter.atTop (𝓝 L)) :
    asympCosHalfArea n ρ = L :=
  h.limUnder_eq

@[simp, grind =]
lemma sinAreaSeq_zero_right (n k : ℕ) : sinAreaSeq n k 0 = 0 := by
  simp [sinAreaSeq]

@[simp, grind =]
lemma cosAreaSeq_zero_right (n k : ℕ) : cosAreaSeq n k 0 = 0 := by
  simp [cosAreaSeq]

@[simp, grind =]
lemma sinHalfAreaSeq_one_half (n k : ℕ) : sinHalfAreaSeq n k 2⁻¹ = 0 := by
  rw [sinHalfAreaSeq, inv_mul_eq_div, intervalIntegral.integral_same]

@[simp, grind =]
lemma cosHalfAreaSeq_one_half (n k : ℕ) : cosHalfAreaSeq n k 2⁻¹ = 0 := by
  rw [cosHalfAreaSeq, inv_mul_eq_div, intervalIntegral.integral_same]

@[simp, grind =]
lemma asympSinArea_zero_right (n : ℕ) : asympSinArea n 0 = 0 :=
  asympSinArea_eq_of_tendsto (by simp)

@[simp, grind =]
lemma asympCosArea_zero_right (n : ℕ) : asympCosArea n 0 = 0 :=
  asympCosArea_eq_of_tendsto (by simp)

@[simp, grind =]
lemma asympSinHalfArea_one_half (n : ℕ) : asympSinHalfArea n 2⁻¹ = 0 :=
  asympSinHalfArea_eq_of_tendsto (by simp)

@[simp, grind =]
lemma asympCosHalfArea_one_half (n : ℕ) : asympCosHalfArea n 2⁻¹ = 0 :=
  asympCosHalfArea_eq_of_tendsto (by simp)

/-! ### Continuity, integrability, and uniform bounds -/

/-- The integrand `sinPowDiff n k` is continuous on `ℝ`. -/
lemma continuous_sinPowDiff (n k : ℕ) : Continuous (sinPowDiff n k) := by
  unfold sinPowDiff
  fun_prop

/-- The integrand `cosPowDiff n k` is continuous on `ℝ`. -/
lemma continuous_cosPowDiff (n k : ℕ) : Continuous (cosPowDiff n k) := by
  unfold cosPowDiff
  fun_prop

/-- The harmonic difference `sinHarmDiff j k` is continuous on `ℝ`. -/
lemma continuous_sinHarmDiff (j k : ℕ) : Continuous (sinHarmDiff j k) := by
  unfold sinHarmDiff
  fun_prop

/-- The harmonic difference `cosHarmDiff j k` is continuous on `ℝ`. -/
lemma continuous_cosHarmDiff (j k : ℕ) : Continuous (cosHarmDiff j k) := by
  unfold cosHarmDiff
  fun_prop

/-- The absolute value `|sinPowDiff n k ·|` is continuous on `ℝ`. -/
lemma continuous_abs_sinPowDiff (n k : ℕ) : Continuous (fun x ↦ |sinPowDiff n k x|) :=
  (continuous_sinPowDiff n k).abs

/-- The absolute value `|cosPowDiff n k ·|` is continuous on `ℝ`. -/
lemma continuous_abs_cosPowDiff (n k : ℕ) : Continuous (fun x ↦ |cosPowDiff n k x|) :=
  (continuous_cosPowDiff n k).abs

/-- The integrand `sinPowDiff n k` is interval integrable on every interval `[a, b]`. -/
lemma intervalIntegrable_sinPowDiff (n k : ℕ) (a b : ℝ) :
    IntervalIntegrable (sinPowDiff n k) volume a b :=
  (continuous_sinPowDiff n k).intervalIntegrable a b

/-- The integrand `cosPowDiff n k` is interval integrable on every interval `[a, b]`. -/
lemma intervalIntegrable_cosPowDiff (n k : ℕ) (a b : ℝ) :
    IntervalIntegrable (cosPowDiff n k) volume a b :=
  (continuous_cosPowDiff n k).intervalIntegrable a b

/-- The harmonic difference `sinHarmDiff j k` is interval integrable on every interval `[a, b]`. -/
lemma intervalIntegrable_sinHarmDiff (j k : ℕ) (a b : ℝ) :
    IntervalIntegrable (sinHarmDiff j k) volume a b :=
  (continuous_sinHarmDiff j k).intervalIntegrable a b

/-- The harmonic difference `cosHarmDiff j k` is interval integrable on every interval `[a, b]`. -/
lemma intervalIntegrable_cosHarmDiff (j k : ℕ) (a b : ℝ) :
    IntervalIntegrable (cosHarmDiff j k) volume a b :=
  (continuous_cosHarmDiff j k).intervalIntegrable a b

/-- The absolute value `|sinPowDiff n k ·|` is interval integrable on every interval `[a, b]`. -/
lemma intervalIntegrable_abs_sinPowDiff (n k : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun x ↦ |sinPowDiff n k x|) volume a b :=
  (continuous_abs_sinPowDiff n k).intervalIntegrable a b

/-- The absolute value `|cosPowDiff n k ·|` is interval integrable on every interval `[a, b]`. -/
lemma intervalIntegrable_abs_cosPowDiff (n k : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun x ↦ |cosPowDiff n k x|) volume a b :=
  (continuous_abs_cosPowDiff n k).intervalIntegrable a b

/-- Pointwise bound $|\sin^n(kx) - \sin^n x| \le 2$ for all `n`, `k`, and `x`. -/
lemma abs_sinPowDiff_le_two (n k : ℕ) (x : ℝ) : |sinPowDiff n k x| ≤ 2 := by
  have h1 : |Real.sin ((k : ℝ) * x) ^ n| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
  have h2 : |Real.sin x ^ n| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
  calc
    |sinPowDiff n k x| = |Real.sin ((k : ℝ) * x) ^ n - Real.sin x ^ n| := rfl
    _ ≤ |Real.sin ((k : ℝ) * x) ^ n| + |Real.sin x ^ n| := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add h1 h2
    _ = 2 := by norm_num

/-- Pointwise bound $|\cos^n(kx) - \cos^n x| \le 2$ for all `n`, `k`, and `x`. -/
lemma abs_cosPowDiff_le_two (n k : ℕ) (x : ℝ) : |cosPowDiff n k x| ≤ 2 := by
  have h1 : |Real.cos ((k : ℝ) * x) ^ n| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
  have h2 : |Real.cos x ^ n| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
  calc
    |cosPowDiff n k x| = |Real.cos ((k : ℝ) * x) ^ n - Real.cos x ^ n| := rfl
    _ ≤ |Real.cos ((k : ℝ) * x) ^ n| + |Real.cos x ^ n| := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add h1 h2
    _ = 2 := by norm_num

/-! ### Splitting at `1 / 2` -/

/-- Splitting the sine area integral at $\pi / 2$:
$I_{n,k,\rho} = I_{n,k,1/2} + R_{n,k,\rho}$. -/
theorem sinAreaSeq_eq_add_sinHalfAreaSeq (n k : ℕ) (ρ : ℝ) :
    sinAreaSeq n k ρ = sinAreaSeq n k (1 / 2) + sinHalfAreaSeq n k ρ := by
  rw [sinAreaSeq, sinAreaSeq, sinHalfAreaSeq, one_div_mul_eq_div]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_abs_sinPowDiff n k 0 (Real.pi / 2))
    (intervalIntegrable_abs_sinPowDiff n k (Real.pi / 2) (ρ * Real.pi))).symm

/-- Splitting the cosine area integral at $\pi / 2$:
$J_{n,k,\rho} = J_{n,k,1/2} + T_{n,k,\rho}$. -/
theorem cosAreaSeq_eq_add_cosHalfAreaSeq (n k : ℕ) (ρ : ℝ) :
    cosAreaSeq n k ρ = cosAreaSeq n k (1 / 2) + cosHalfAreaSeq n k ρ := by
  rw [cosAreaSeq, cosAreaSeq, cosHalfAreaSeq, one_div_mul_eq_div]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_abs_cosPowDiff n k 0 (Real.pi / 2))
    (intervalIntegrable_abs_cosPowDiff n k (Real.pi / 2) (ρ * Real.pi))).symm

/-! ### Uniform Lipschitz bounds and uniform convergence in `ρ` -/

private lemma abs_integral_sub_integral_le_two_pi {f : ℝ → ℝ} (hf : Continuous f)
    (hbound : ∀ x, |f x| ≤ 2) (a ρ₁ ρ₂ : ℝ) :
    |(∫ x in a..(ρ₁ * Real.pi), |f x|) - (∫ x in a..(ρ₂ * Real.pi), |f x|)| ≤
      2 * Real.pi * |ρ₁ - ρ₂| := by
  have hsub : (∫ x in a..(ρ₁ * Real.pi), |f x|) - (∫ x in a..(ρ₂ * Real.pi), |f x|) =
      ∫ x in (ρ₂ * Real.pi)..(ρ₁ * Real.pi), |f x| := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hf.abs.intervalIntegrable (μ := volume) a (ρ₂ * Real.pi))
      (hf.abs.intervalIntegrable (μ := volume) (ρ₂ * Real.pi) (ρ₁ * Real.pi))
    linarith
  rw [hsub]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := ρ₂ * Real.pi)
    (b := ρ₁ * Real.pi) (C := 2) (f := fun x ↦ |f x|) (fun x _ ↦ by
      rw [Real.norm_eq_abs, abs_abs]
      exact hbound x)
  rw [Real.norm_eq_abs] at hle
  calc
    |(∫ x in (ρ₂ * Real.pi)..(ρ₁ * Real.pi), |f x|)| ≤ 2 * |ρ₁ * Real.pi - ρ₂ * Real.pi| := hle
    _ = 2 * |(ρ₁ - ρ₂) * Real.pi| := by ring_nf
    _ = 2 * (|ρ₁ - ρ₂| * |Real.pi|) := by rw [abs_mul]
    _ = 2 * Real.pi * |ρ₁ - ρ₂| := by
      rw [abs_of_pos Real.pi_pos]
      ring

/-- Uniform $2\pi$-Lipschitz bound in $\rho$ for `sinAreaSeq`. -/
theorem abs_sinAreaSeq_sub_le (n k : ℕ) (ρ₁ ρ₂ : ℝ) :
    |sinAreaSeq n k ρ₁ - sinAreaSeq n k ρ₂| ≤ 2 * Real.pi * |ρ₁ - ρ₂| :=
  abs_integral_sub_integral_le_two_pi (continuous_sinPowDiff n k)
    (abs_sinPowDiff_le_two n k) 0 ρ₁ ρ₂

/-- Uniform $2\pi$-Lipschitz bound in $\rho$ for `cosAreaSeq`. -/
theorem abs_cosAreaSeq_sub_le (n k : ℕ) (ρ₁ ρ₂ : ℝ) :
    |cosAreaSeq n k ρ₁ - cosAreaSeq n k ρ₂| ≤ 2 * Real.pi * |ρ₁ - ρ₂| :=
  abs_integral_sub_integral_le_two_pi (continuous_cosPowDiff n k)
    (abs_cosPowDiff_le_two n k) 0 ρ₁ ρ₂

/-- Uniform $2\pi$-Lipschitz bound in $\rho$ for `sinHalfAreaSeq`. -/
theorem abs_sinHalfAreaSeq_sub_le (n k : ℕ) (ρ₁ ρ₂ : ℝ) :
    |sinHalfAreaSeq n k ρ₁ - sinHalfAreaSeq n k ρ₂| ≤ 2 * Real.pi * |ρ₁ - ρ₂| :=
  abs_integral_sub_integral_le_two_pi (continuous_sinPowDiff n k)
    (abs_sinPowDiff_le_two n k) (Real.pi / 2) ρ₁ ρ₂

/-- Uniform $2\pi$-Lipschitz bound in $\rho$ for `cosHalfAreaSeq`. -/
theorem abs_cosHalfAreaSeq_sub_le (n k : ℕ) (ρ₁ ρ₂ : ℝ) :
    |cosHalfAreaSeq n k ρ₁ - cosHalfAreaSeq n k ρ₂| ≤ 2 * Real.pi * |ρ₁ - ρ₂| :=
  abs_integral_sub_integral_le_two_pi (continuous_cosPowDiff n k)
    (abs_cosPowDiff_le_two n k) (Real.pi / 2) ρ₁ ρ₂

private lemma tendstoUniformly_of_lipschitz_two_pi {F : ℕ → ℝ → ℝ}
    (hlip : ∀ k ρ₁ ρ₂, |F k ρ₁ - F k ρ₂| ≤ 2 * Real.pi * |ρ₁ - ρ₂|)
    {ρs : ℕ → ℝ} {ρ : ℝ} (hρ : Filter.Tendsto ρs Filter.atTop (𝓝 ρ)) :
    TendstoUniformly (fun j k ↦ F k (ρs j)) (fun k ↦ F k ρ) Filter.atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have h2pi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hε' : 0 < ε / (2 * Real.pi) := div_pos hε h2pi
  filter_upwards [Metric.tendsto_nhds.mp hρ (ε / (2 * Real.pi)) hε'] with j hj k
  rw [Real.dist_eq] at hj ⊢
  calc
    |F k ρ - F k (ρs j)| ≤ 2 * Real.pi * |ρ - ρs j| := hlip k ρ (ρs j)
    _ = 2 * Real.pi * |ρs j - ρ| := by rw [abs_sub_comm]
    _ < 2 * Real.pi * (ε / (2 * Real.pi)) := mul_lt_mul_of_pos_left hj h2pi
    _ = ε := mul_div_cancel₀ ε (ne_of_gt h2pi)

/-- If `ρs j → ρ`, then `sinAreaSeq n k (ρs j) → sinAreaSeq n k ρ` uniformly in `k`. -/
theorem tendstoUniformly_sinAreaSeq_of_tendsto {ρs : ℕ → ℝ} {ρ : ℝ} (n : ℕ)
    (hρ : Filter.Tendsto ρs Filter.atTop (𝓝 ρ)) :
    TendstoUniformly (fun j k ↦ sinAreaSeq n k (ρs j)) (fun k ↦ sinAreaSeq n k ρ) Filter.atTop :=
  tendstoUniformly_of_lipschitz_two_pi (abs_sinAreaSeq_sub_le n) hρ

/-- If `ρs j → ρ`, then `cosAreaSeq n k (ρs j) → cosAreaSeq n k ρ` uniformly in `k`. -/
theorem tendstoUniformly_cosAreaSeq_of_tendsto {ρs : ℕ → ℝ} {ρ : ℝ} (n : ℕ)
    (hρ : Filter.Tendsto ρs Filter.atTop (𝓝 ρ)) :
    TendstoUniformly (fun j k ↦ cosAreaSeq n k (ρs j)) (fun k ↦ cosAreaSeq n k ρ) Filter.atTop :=
  tendstoUniformly_of_lipschitz_two_pi (abs_cosAreaSeq_sub_le n) hρ

/-- If `ρs j → ρ`, then `sinHalfAreaSeq n k (ρs j) → sinHalfAreaSeq n k ρ` uniformly in `k`. -/
theorem tendstoUniformly_sinHalfAreaSeq_of_tendsto {ρs : ℕ → ℝ} {ρ : ℝ} (n : ℕ)
    (hρ : Filter.Tendsto ρs Filter.atTop (𝓝 ρ)) :
    TendstoUniformly (fun j k ↦ sinHalfAreaSeq n k (ρs j))
      (fun k ↦ sinHalfAreaSeq n k ρ) Filter.atTop :=
  tendstoUniformly_of_lipschitz_two_pi (abs_sinHalfAreaSeq_sub_le n) hρ

/-- If `ρs j → ρ`, then `cosHalfAreaSeq n k (ρs j) → cosHalfAreaSeq n k ρ` uniformly in `k`. -/
theorem tendstoUniformly_cosHalfAreaSeq_of_tendsto {ρs : ℕ → ℝ} {ρ : ℝ} (n : ℕ)
    (hρ : Filter.Tendsto ρs Filter.atTop (𝓝 ρ)) :
    TendstoUniformly (fun j k ↦ cosHalfAreaSeq n k (ρs j))
      (fun k ↦ cosHalfAreaSeq n k ρ) Filter.atTop :=
  tendstoUniformly_of_lipschitz_two_pi (abs_cosHalfAreaSeq_sub_le n) hρ

/-! ### Reflection symmetries around `π / 2` -/

/-- Reflection symmetry $|s_{n,k}(\pi - u)| = |s_{n,k}(u)|$ when $n$ is even. -/
theorem abs_sinPowDiff_pi_sub_of_even {n : ℕ} (hn : Even n) (k : ℕ) (u : ℝ) :
    |sinPowDiff n k (Real.pi - u)| = |sinPowDiff n k u| := by
  have h1 : Real.sin ((k : ℝ) * (Real.pi - u)) ^ n = Real.sin ((k : ℝ) * u) ^ n := by
    have hmul : (k : ℝ) * (Real.pi - u) = (k : ℝ) * Real.pi - (k : ℝ) * u := by ring
    rw [hmul, Real.sin_nat_mul_pi_sub, hn.neg_pow, mul_pow, ← pow_mul, mul_comm k n, pow_mul,
      hn.neg_one_pow, one_pow, one_mul]
  rw [sinPowDiff, sinPowDiff, h1, Real.sin_pi_sub]

/-- Reflection symmetry $|s_{n,k}(\pi - u)| = |s_{n,k}(u)|$ when $k$ is odd. -/
theorem abs_sinPowDiff_pi_sub_of_odd_right (n : ℕ) {k : ℕ} (hk : Odd k) (u : ℝ) :
    |sinPowDiff n k (Real.pi - u)| = |sinPowDiff n k u| := by
  have h1 : Real.sin ((k : ℝ) * (Real.pi - u)) = Real.sin ((k : ℝ) * u) := by
    have hmul : (k : ℝ) * (Real.pi - u) = (k : ℝ) * Real.pi - (k : ℝ) * u := by ring
    rw [hmul, Real.sin_nat_mul_pi_sub, hk.neg_one_pow]
    ring
  rw [sinPowDiff, sinPowDiff, h1, Real.sin_pi_sub]

/-- Reflection symmetry $|c_{n,k}(\pi - u)| = |c_{n,k}(u)|$ when $n$ is even. -/
theorem abs_cosPowDiff_pi_sub_of_even {n : ℕ} (hn : Even n) (k : ℕ) (u : ℝ) :
    |cosPowDiff n k (Real.pi - u)| = |cosPowDiff n k u| := by
  have h1 : Real.cos ((k : ℝ) * (Real.pi - u)) ^ n = Real.cos ((k : ℝ) * u) ^ n := by
    have hmul : (k : ℝ) * (Real.pi - u) = (k : ℝ) * Real.pi - (k : ℝ) * u := by ring
    rw [hmul, Real.cos_nat_mul_pi_sub, mul_pow, ← pow_mul, mul_comm k n, pow_mul,
      hn.neg_one_pow, one_pow, one_mul]
  rw [cosPowDiff, cosPowDiff, h1, Real.cos_pi_sub, hn.neg_pow]

/-- Reflection symmetry $|c_{n,k}(\pi - u)| = |c_{n,k}(u)|$ when $k$ is odd. -/
theorem abs_cosPowDiff_pi_sub_of_odd_right (n : ℕ) {k : ℕ} (hk : Odd k) (u : ℝ) :
    |cosPowDiff n k (Real.pi - u)| = |cosPowDiff n k u| := by
  have h1 : Real.cos ((k : ℝ) * (Real.pi - u)) = -Real.cos ((k : ℝ) * u) := by
    have hmul : (k : ℝ) * (Real.pi - u) = (k : ℝ) * Real.pi - (k : ℝ) * u := by ring
    rw [hmul, Real.cos_nat_mul_pi_sub, hk.neg_one_pow]
    ring
  rw [cosPowDiff, cosPowDiff, h1, Real.cos_pi_sub, neg_pow (Real.cos ((k : ℝ) * u)),
    neg_pow (Real.cos u), ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

private lemma halfAreaSeq_eq_sub_of_pi_sub {f : ℝ → ℝ} (hf : Continuous f)
    (hsym : ∀ u, |f (Real.pi - u)| = |f u|) (ρ : ℝ) :
    (∫ x in (Real.pi / 2)..(ρ * Real.pi), |f x|) =
      (∫ x in (0 : ℝ)..((1 / 2 : ℝ) * Real.pi), |f x|) -
        ∫ x in (0 : ℝ)..((1 - ρ) * Real.pi), |f x| := by
  have hrefl : (∫ x in (Real.pi / 2)..(ρ * Real.pi), |f x|) =
      ∫ u in ((1 - ρ) * Real.pi)..(Real.pi / 2), |f u| := by
    have hcomp := intervalIntegral.integral_comp_sub_left (fun u ↦ |f u|) Real.pi
      (a := Real.pi / 2) (b := ρ * Real.pi)
    have heq : (∫ x in (Real.pi / 2)..(ρ * Real.pi), |f (Real.pi - x)|) =
        ∫ x in (Real.pi / 2)..(ρ * Real.pi), |f x| :=
      intervalIntegral.integral_congr (fun x _ ↦ hsym x)
    rw [heq] at hcomp
    convert hcomp using 2 <;> ring
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hf.abs.intervalIntegrable (μ := volume) 0 ((1 - ρ) * Real.pi))
    (hf.abs.intervalIntegrable (μ := volume) ((1 - ρ) * Real.pi) (Real.pi / 2))
  rw [one_div_mul_eq_div, hrefl]
  linarith

/-- Reflection identity $R_{n,k,\rho} = I_{n,k,1/2} - I_{n,k,1-\rho}$ when $n$ is even. -/
theorem sinHalfAreaSeq_eq_sub_of_even {n : ℕ} (hn : Even n) (k : ℕ) (ρ : ℝ) :
    sinHalfAreaSeq n k ρ = sinAreaSeq n k (1 / 2) - sinAreaSeq n k (1 - ρ) :=
  halfAreaSeq_eq_sub_of_pi_sub (continuous_sinPowDiff n k)
    (abs_sinPowDiff_pi_sub_of_even hn k) ρ

/-- Reflection identity $R_{n,k,\rho} = I_{n,k,1/2} - I_{n,k,1-\rho}$ when $k$ is odd. -/
theorem sinHalfAreaSeq_eq_sub_of_odd_right (n : ℕ) {k : ℕ} (hk : Odd k) (ρ : ℝ) :
    sinHalfAreaSeq n k ρ = sinAreaSeq n k (1 / 2) - sinAreaSeq n k (1 - ρ) :=
  halfAreaSeq_eq_sub_of_pi_sub (continuous_sinPowDiff n k)
    (abs_sinPowDiff_pi_sub_of_odd_right n hk) ρ

/-- Reflection identity $T_{n,k,\rho} = J_{n,k,1/2} - J_{n,k,1-\rho}$ when $n$ is even. -/
theorem cosHalfAreaSeq_eq_sub_of_even {n : ℕ} (hn : Even n) (k : ℕ) (ρ : ℝ) :
    cosHalfAreaSeq n k ρ = cosAreaSeq n k (1 / 2) - cosAreaSeq n k (1 - ρ) :=
  halfAreaSeq_eq_sub_of_pi_sub (continuous_cosPowDiff n k)
    (abs_cosPowDiff_pi_sub_of_even hn k) ρ

/-- Reflection identity $T_{n,k,\rho} = J_{n,k,1/2} - J_{n,k,1-\rho}$ when $k$ is odd. -/
theorem cosHalfAreaSeq_eq_sub_of_odd_right (n : ℕ) {k : ℕ} (hk : Odd k) (ρ : ℝ) :
    cosHalfAreaSeq n k ρ = cosAreaSeq n k (1 / 2) - cosAreaSeq n k (1 - ρ) :=
  halfAreaSeq_eq_sub_of_pi_sub (continuous_cosPowDiff n k)
    (abs_cosPowDiff_pi_sub_of_odd_right n hk) ρ

/-! ### Periodicity and reflection decompositions for general `ρ` -/

private lemma abs_sinPowDiff_add_even_mul_pi (n k : ℕ) {m : ℤ} (hm : Even m) (t : ℝ) :
    |sinPowDiff n k (t + (m : ℝ) * Real.pi)| = |sinPowDiff n k t| := by
  rcases hm with ⟨r, rfl⟩
  have h1 : Real.sin ((k : ℝ) * (t + ((r + r : ℤ) : ℝ) * Real.pi)) = Real.sin ((k : ℝ) * t) := by
    have heq : (k : ℝ) * (t + ((r + r : ℤ) : ℝ) * Real.pi) =
        (k : ℝ) * t + (((k : ℤ) * r : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [heq, Real.sin_add_int_mul_two_pi]
  have h2 : Real.sin (t + ((r + r : ℤ) : ℝ) * Real.pi) = Real.sin t := by
    have heq : t + ((r + r : ℤ) : ℝ) * Real.pi = t + (r : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [heq, Real.sin_add_int_mul_two_pi]
  rw [sinPowDiff, sinPowDiff, h1, h2]

private lemma abs_cosPowDiff_add_even_mul_pi (n k : ℕ) {m : ℤ} (hm : Even m) (t : ℝ) :
    |cosPowDiff n k (t + (m : ℝ) * Real.pi)| = |cosPowDiff n k t| := by
  rcases hm with ⟨r, rfl⟩
  have h1 : Real.cos ((k : ℝ) * (t + ((r + r : ℤ) : ℝ) * Real.pi)) = Real.cos ((k : ℝ) * t) := by
    have heq : (k : ℝ) * (t + ((r + r : ℤ) : ℝ) * Real.pi) =
        (k : ℝ) * t + (((k : ℤ) * r : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [heq, Real.cos_add_int_mul_two_pi]
  have h2 : Real.cos (t + ((r + r : ℤ) : ℝ) * Real.pi) = Real.cos t := by
    have heq : t + ((r + r : ℤ) : ℝ) * Real.pi = t + (r : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [heq, Real.cos_add_int_mul_two_pi]
  rw [cosPowDiff, cosPowDiff, h1, h2]

private lemma abs_sinPowDiff_even_mul_pi_sub (n k : ℕ) {m : ℤ} (hm : Odd m) (t : ℝ) :
    |sinPowDiff n k (((m : ℝ) + 1) * Real.pi - t)| = |sinPowDiff n k t| := by
  rcases hm with ⟨r, rfl⟩
  have h1 : Real.sin ((k : ℝ) * ((((2 * r + 1 : ℤ) : ℝ) + 1) * Real.pi - t)) =
      -Real.sin ((k : ℝ) * t) := by
    have heq : (k : ℝ) * ((((2 * r + 1 : ℤ) : ℝ) + 1) * Real.pi - t) =
        -((k : ℝ) * t) + (((k : ℤ) * (r + 1) : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [heq, Real.sin_add_int_mul_two_pi, Real.sin_neg]
  have h2 : Real.sin ((((2 * r + 1 : ℤ) : ℝ) + 1) * Real.pi - t) = -Real.sin t := by
    have heq : (((2 * r + 1 : ℤ) : ℝ) + 1) * Real.pi - t =
        -t + ((r + 1 : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [heq, Real.sin_add_int_mul_two_pi, Real.sin_neg]
  rw [sinPowDiff, sinPowDiff, h1, h2, neg_pow (Real.sin ((k : ℝ) * t)), neg_pow (Real.sin t),
    ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

private lemma abs_cosPowDiff_even_mul_pi_sub (n k : ℕ) {m : ℤ} (hm : Odd m) (t : ℝ) :
    |cosPowDiff n k (((m : ℝ) + 1) * Real.pi - t)| = |cosPowDiff n k t| := by
  rcases hm with ⟨r, rfl⟩
  have h1 : Real.cos ((k : ℝ) * ((((2 * r + 1 : ℤ) : ℝ) + 1) * Real.pi - t)) =
      Real.cos ((k : ℝ) * t) := by
    have heq : (k : ℝ) * ((((2 * r + 1 : ℤ) : ℝ) + 1) * Real.pi - t) =
        -((k : ℝ) * t) + (((k : ℤ) * (r + 1) : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [heq, Real.cos_add_int_mul_two_pi, Real.cos_neg]
  have h2 : Real.cos ((((2 * r + 1 : ℤ) : ℝ) + 1) * Real.pi - t) = Real.cos t := by
    have heq : (((2 * r + 1 : ℤ) : ℝ) + 1) * Real.pi - t =
        -t + ((r + 1 : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [heq, Real.cos_add_int_mul_two_pi, Real.cos_neg]
  rw [cosPowDiff, cosPowDiff, h1, h2]

/-- Periodicity shift on `[mπ, yπ]` for `|sinPowDiff n k|` when `m : ℤ` is even. -/
theorem integral_abs_sinPowDiff_of_even (n k : ℕ) {m : ℤ} (hm : Even m) (y : ℝ) :
    (∫ x in ((m : ℝ) * Real.pi)..(y * Real.pi), |sinPowDiff n k x|) =
      sinAreaSeq n k (y - m) := by
  have hcomp := intervalIntegral.integral_comp_add_right (fun x ↦ |sinPowDiff n k x|)
    ((m : ℝ) * Real.pi) (a := (0 : ℝ)) (b := (y - m) * Real.pi)
  have hcongr : (∫ t in (0 : ℝ)..((y - m) * Real.pi),
      |sinPowDiff n k (t + (m : ℝ) * Real.pi)|) =
      ∫ t in (0 : ℝ)..((y - m) * Real.pi), |sinPowDiff n k t| :=
    intervalIntegral.integral_congr (fun t _ ↦ abs_sinPowDiff_add_even_mul_pi n k hm t)
  rw [sinAreaSeq, ← hcongr, hcomp]
  congr 1 <;> ring

/-- Periodicity shift on `[mπ, yπ]` for `|cosPowDiff n k|` when `m : ℤ` is even. -/
theorem integral_abs_cosPowDiff_of_even (n k : ℕ) {m : ℤ} (hm : Even m) (y : ℝ) :
    (∫ x in ((m : ℝ) * Real.pi)..(y * Real.pi), |cosPowDiff n k x|) =
      cosAreaSeq n k (y - m) := by
  have hcomp := intervalIntegral.integral_comp_add_right (fun x ↦ |cosPowDiff n k x|)
    ((m : ℝ) * Real.pi) (a := (0 : ℝ)) (b := (y - m) * Real.pi)
  have hcongr : (∫ t in (0 : ℝ)..((y - m) * Real.pi),
      |cosPowDiff n k (t + (m : ℝ) * Real.pi)|) =
      ∫ t in (0 : ℝ)..((y - m) * Real.pi), |cosPowDiff n k t| :=
    intervalIntegral.integral_congr (fun t _ ↦ abs_cosPowDiff_add_even_mul_pi n k hm t)
  rw [cosAreaSeq, ← hcongr, hcomp]
  congr 1 <;> ring

/-- Reflection identity on `[mπ, yπ]` for `|sinPowDiff n k|` when `m : ℤ` is odd. -/
theorem integral_abs_sinPowDiff_of_odd (n k : ℕ) {m : ℤ} (hm : Odd m) (y : ℝ) :
    (∫ x in ((m : ℝ) * Real.pi)..(y * Real.pi), |sinPowDiff n k x|) =
      sinAreaSeq n k 1 - sinAreaSeq n k ((m : ℝ) + 1 - y) := by
  have hcomp := intervalIntegral.integral_comp_sub_left (fun t ↦ |sinPowDiff n k t|)
    (((m : ℝ) + 1) * Real.pi) (a := (m : ℝ) * Real.pi) (b := y * Real.pi)
  have hcongr : (∫ x in ((m : ℝ) * Real.pi)..(y * Real.pi),
      |sinPowDiff n k (((m : ℝ) + 1) * Real.pi - x)|) =
      ∫ x in ((m : ℝ) * Real.pi)..(y * Real.pi), |sinPowDiff n k x| :=
    intervalIntegral.integral_congr (fun x _ ↦ abs_sinPowDiff_even_mul_pi_sub n k hm x)
  rw [hcongr] at hcomp
  have hrefl : (∫ x in ((m : ℝ) * Real.pi)..(y * Real.pi), |sinPowDiff n k x|) =
      ∫ t in (((m : ℝ) + 1 - y) * Real.pi)..Real.pi, |sinPowDiff n k t| := by
    convert hcomp using 2 <;> ring
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_abs_sinPowDiff n k 0 (((m : ℝ) + 1 - y) * Real.pi))
    (intervalIntegrable_abs_sinPowDiff n k (((m : ℝ) + 1 - y) * Real.pi) Real.pi)
  rw [hrefl, sinAreaSeq, sinAreaSeq, one_mul]
  linarith

/-- Reflection identity on `[mπ, yπ]` for `|cosPowDiff n k|` when `m : ℤ` is odd. -/
theorem integral_abs_cosPowDiff_of_odd (n k : ℕ) {m : ℤ} (hm : Odd m) (y : ℝ) :
    (∫ x in ((m : ℝ) * Real.pi)..(y * Real.pi), |cosPowDiff n k x|) =
      cosAreaSeq n k 1 - cosAreaSeq n k ((m : ℝ) + 1 - y) := by
  have hcomp := intervalIntegral.integral_comp_sub_left (fun t ↦ |cosPowDiff n k t|)
    (((m : ℝ) + 1) * Real.pi) (a := (m : ℝ) * Real.pi) (b := y * Real.pi)
  have hcongr : (∫ x in ((m : ℝ) * Real.pi)..(y * Real.pi),
      |cosPowDiff n k (((m : ℝ) + 1) * Real.pi - x)|) =
      ∫ x in ((m : ℝ) * Real.pi)..(y * Real.pi), |cosPowDiff n k x| :=
    intervalIntegral.integral_congr (fun x _ ↦ abs_cosPowDiff_even_mul_pi_sub n k hm x)
  rw [hcongr] at hcomp
  have hrefl : (∫ x in ((m : ℝ) * Real.pi)..(y * Real.pi), |cosPowDiff n k x|) =
      ∫ t in (((m : ℝ) + 1 - y) * Real.pi)..Real.pi, |cosPowDiff n k t| := by
    convert hcomp using 2 <;> ring
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_abs_cosPowDiff n k 0 (((m : ℝ) + 1 - y) * Real.pi))
    (intervalIntegrable_abs_cosPowDiff n k (((m : ℝ) + 1 - y) * Real.pi) Real.pi)
  rw [hrefl, cosAreaSeq, cosAreaSeq, one_mul]
  linarith

private lemma integral_abs_sinPowDiff_step (n k m : ℕ) :
    (∫ x in ((m : ℝ) * Real.pi)..(((m + 1 : ℕ) : ℝ) * Real.pi), |sinPowDiff n k x|) =
      sinAreaSeq n k 1 := by
  rcases Int.even_or_odd (m : ℤ) with hm | hm
  · have h := integral_abs_sinPowDiff_of_even n k hm ((m + 1 : ℕ) : ℝ)
    simpa [Nat.cast_add, add_sub_cancel_left] using h
  · have h := integral_abs_sinPowDiff_of_odd n k hm ((m + 1 : ℕ) : ℝ)
    simpa [Nat.cast_add, sub_self, sinAreaSeq_zero_right] using h

private lemma integral_abs_cosPowDiff_step (n k m : ℕ) :
    (∫ x in ((m : ℝ) * Real.pi)..(((m + 1 : ℕ) : ℝ) * Real.pi), |cosPowDiff n k x|) =
      cosAreaSeq n k 1 := by
  rcases Int.even_or_odd (m : ℤ) with hm | hm
  · have h := integral_abs_cosPowDiff_of_even n k hm ((m + 1 : ℕ) : ℝ)
    simpa [Nat.cast_add, add_sub_cancel_left] using h
  · have h := integral_abs_cosPowDiff_of_odd n k hm ((m + 1 : ℕ) : ℝ)
    simpa [Nat.cast_add, sub_self, cosAreaSeq_zero_right] using h

private lemma sinAreaSeq_nat_eq_mul (n k M : ℕ) :
    sinAreaSeq n k (M : ℝ) = (M : ℝ) * sinAreaSeq n k 1 := by
  rw [sinAreaSeq]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (f := fun x ↦ |sinPowDiff n k x|) (a := fun m : ℕ ↦ (m : ℝ) * Real.pi) (n := M)
    (fun m _ ↦ intervalIntegrable_abs_sinPowDiff n k ((m : ℝ) * Real.pi)
      (((m + 1 : ℕ) : ℝ) * Real.pi))
  simp only [Nat.cast_zero, zero_mul] at hsum
  rw [← hsum]
  calc
    ∑ m ∈ Finset.range M,
        ∫ x in ((m : ℝ) * Real.pi)..(((m + 1 : ℕ) : ℝ) * Real.pi), |sinPowDiff n k x|
      = ∑ _m ∈ Finset.range M, sinAreaSeq n k 1 :=
        Finset.sum_congr rfl (fun m _ ↦ integral_abs_sinPowDiff_step n k m)
    _ = (M : ℝ) * sinAreaSeq n k 1 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma cosAreaSeq_nat_eq_mul (n k M : ℕ) :
    cosAreaSeq n k (M : ℝ) = (M : ℝ) * cosAreaSeq n k 1 := by
  rw [cosAreaSeq]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (f := fun x ↦ |cosPowDiff n k x|) (a := fun m : ℕ ↦ (m : ℝ) * Real.pi) (n := M)
    (fun m _ ↦ intervalIntegrable_abs_cosPowDiff n k ((m : ℝ) * Real.pi)
      (((m + 1 : ℕ) : ℝ) * Real.pi))
  simp only [Nat.cast_zero, zero_mul] at hsum
  rw [← hsum]
  calc
    ∑ m ∈ Finset.range M,
        ∫ x in ((m : ℝ) * Real.pi)..(((m + 1 : ℕ) : ℝ) * Real.pi), |cosPowDiff n k x|
      = ∑ _m ∈ Finset.range M, cosAreaSeq n k 1 :=
        Finset.sum_congr rfl (fun m _ ↦ integral_abs_cosPowDiff_step n k m)
    _ = (M : ℝ) * cosAreaSeq n k 1 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Finite-frequency decomposition of `sinAreaSeq n k ρ` for `ρ ≥ 0` with even floor `⌊ρ⌋`. -/
theorem sinAreaSeq_eq_of_even_floor (n k : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (he : Even ⌊ρ⌋) :
    sinAreaSeq n k ρ = (⌊ρ⌋ : ℝ) * sinAreaSeq n k 1 + sinAreaSeq n k (Int.fract ρ) := by
  have hfl_nonneg : 0 ≤ ⌊ρ⌋ := Int.floor_nonneg.mpr hρ
  obtain ⟨M, hM⟩ := Int.eq_ofNat_of_zero_le hfl_nonneg
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_abs_sinPowDiff n k 0 ((⌊ρ⌋ : ℝ) * Real.pi))
    (intervalIntegrable_abs_sinPowDiff n k ((⌊ρ⌋ : ℝ) * Real.pi) (ρ * Real.pi))
  have hhead : (∫ x in (0 : ℝ)..((⌊ρ⌋ : ℝ) * Real.pi), |sinPowDiff n k x|) =
      (⌊ρ⌋ : ℝ) * sinAreaSeq n k 1 := by
    have hMcast : (⌊ρ⌋ : ℝ) = (M : ℝ) := by exact_mod_cast hM
    rw [hMcast, ← sinAreaSeq_def, sinAreaSeq_nat_eq_mul]
  have htail := integral_abs_sinPowDiff_of_even n k he ρ
  rw [sinAreaSeq, ← hsplit, hhead, htail, Int.fract]

/-- Finite-frequency decomposition of `sinAreaSeq n k ρ` for `ρ ≥ 0` with odd floor `⌊ρ⌋`. -/
theorem sinAreaSeq_eq_of_odd_floor (n k : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (ho : Odd ⌊ρ⌋) :
    sinAreaSeq n k ρ =
      ((⌊ρ⌋ : ℝ) + 1) * sinAreaSeq n k 1 - sinAreaSeq n k (1 - Int.fract ρ) := by
  have hfl_nonneg : 0 ≤ ⌊ρ⌋ := Int.floor_nonneg.mpr hρ
  obtain ⟨M, hM⟩ := Int.eq_ofNat_of_zero_le hfl_nonneg
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_abs_sinPowDiff n k 0 ((⌊ρ⌋ : ℝ) * Real.pi))
    (intervalIntegrable_abs_sinPowDiff n k ((⌊ρ⌋ : ℝ) * Real.pi) (ρ * Real.pi))
  have hhead : (∫ x in (0 : ℝ)..((⌊ρ⌋ : ℝ) * Real.pi), |sinPowDiff n k x|) =
      (⌊ρ⌋ : ℝ) * sinAreaSeq n k 1 := by
    have hMcast : (⌊ρ⌋ : ℝ) = (M : ℝ) := by exact_mod_cast hM
    rw [hMcast, ← sinAreaSeq_def, sinAreaSeq_nat_eq_mul]
  have htail := integral_abs_sinPowDiff_of_odd n k ho ρ
  have harg : (⌊ρ⌋ : ℝ) + 1 - ρ = 1 - Int.fract ρ := by
    rw [Int.fract]
    ring
  rw [sinAreaSeq, ← hsplit, hhead, htail, harg]
  ring

/-- Finite-frequency decomposition of `cosAreaSeq n k ρ` for `ρ ≥ 0` with even floor `⌊ρ⌋`. -/
theorem cosAreaSeq_eq_of_even_floor (n k : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (he : Even ⌊ρ⌋) :
    cosAreaSeq n k ρ = (⌊ρ⌋ : ℝ) * cosAreaSeq n k 1 + cosAreaSeq n k (Int.fract ρ) := by
  have hfl_nonneg : 0 ≤ ⌊ρ⌋ := Int.floor_nonneg.mpr hρ
  obtain ⟨M, hM⟩ := Int.eq_ofNat_of_zero_le hfl_nonneg
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_abs_cosPowDiff n k 0 ((⌊ρ⌋ : ℝ) * Real.pi))
    (intervalIntegrable_abs_cosPowDiff n k ((⌊ρ⌋ : ℝ) * Real.pi) (ρ * Real.pi))
  have hhead : (∫ x in (0 : ℝ)..((⌊ρ⌋ : ℝ) * Real.pi), |cosPowDiff n k x|) =
      (⌊ρ⌋ : ℝ) * cosAreaSeq n k 1 := by
    have hMcast : (⌊ρ⌋ : ℝ) = (M : ℝ) := by exact_mod_cast hM
    rw [hMcast, ← cosAreaSeq_def, cosAreaSeq_nat_eq_mul]
  have htail := integral_abs_cosPowDiff_of_even n k he ρ
  rw [cosAreaSeq, ← hsplit, hhead, htail, Int.fract]

/-- Finite-frequency decomposition of `cosAreaSeq n k ρ` for `ρ ≥ 0` with odd floor `⌊ρ⌋`. -/
theorem cosAreaSeq_eq_of_odd_floor (n k : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (ho : Odd ⌊ρ⌋) :
    cosAreaSeq n k ρ =
      ((⌊ρ⌋ : ℝ) + 1) * cosAreaSeq n k 1 - cosAreaSeq n k (1 - Int.fract ρ) := by
  have hfl_nonneg : 0 ≤ ⌊ρ⌋ := Int.floor_nonneg.mpr hρ
  obtain ⟨M, hM⟩ := Int.eq_ofNat_of_zero_le hfl_nonneg
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_abs_cosPowDiff n k 0 ((⌊ρ⌋ : ℝ) * Real.pi))
    (intervalIntegrable_abs_cosPowDiff n k ((⌊ρ⌋ : ℝ) * Real.pi) (ρ * Real.pi))
  have hhead : (∫ x in (0 : ℝ)..((⌊ρ⌋ : ℝ) * Real.pi), |cosPowDiff n k x|) =
      (⌊ρ⌋ : ℝ) * cosAreaSeq n k 1 := by
    have hMcast : (⌊ρ⌋ : ℝ) = (M : ℝ) := by exact_mod_cast hM
    rw [hMcast, ← cosAreaSeq_def, cosAreaSeq_nat_eq_mul]
  have htail := integral_abs_cosPowDiff_of_odd n k ho ρ
  have harg : (⌊ρ⌋ : ℝ) + 1 - ρ = 1 - Int.fract ρ := by
    rw [Int.fract]
    ring
  rw [cosAreaSeq, ← hsplit, hhead, htail, harg]
  ring

end Papers.arxiv_2607_24489

end
