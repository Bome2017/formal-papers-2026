module

/-
Source paper attribution (adapted work):
* Title: "Small sums of roots of unity"
* Author: Alexandros Kalogirou
* Source: arXiv:2607.06098 (v1), https://arxiv.org/abs/2607.06098v1
* Copyright © 2026 Alexandros Kalogirou.
* License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  (legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
* Disclaimer of warranties: Provided without warranties per Section 5 of CC BY 4.0.
* Adaptation notice: This Lean 4 formalization is an AI-generated mathematical adaptation
  derived from the source preprint above.
* Non-endorsement notice: Nothing in this formalization constitutes or implies endorsement
  by the original author or licensor.
-/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import TauCeti.NumberTheory.UnitEquation.Nondegenerate

import PaperLib.NumberTheory.DiophantineApproximation.SUnitEquation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Minimum Modulus of Non-Vanishing Sums of Roots of Unity and Rational Perturbations

This module formalizes the root-of-unity sum functional $f(k, N)$, normalized trigonometric
functions $c(x) = \cos(2\pi x)$ and $s(x) = \sin(2\pi x)$, the Conway–Jones finiteness theorem
for minimal vanishing sums of roots of unity up to rotation, and the perturbation bound
$f(k, N) \ll_k N^{-(2k-2)/(k+1)}$ whenever $N$-th roots of unity admit a $k$-term vanishing sum,
following Alexandros Kalogirou, *Small sums of roots of unity* (`arXiv:2607.06098v1`), proved in
standard Lean axioms.

## Main declarations

- `cosUnit`, `sinUnit`, `abs_cosUnit_add_sub_le`: $1$-periodic normalized cosine
  $c(x) = \cos(2\pi x)$ and sine $s(x) = \sin(2\pi x)$, special-angle evaluations at $1/6$,
  $1/3$, and $1/2$, and uniform quadratic Taylor remainder bound.
- `stdExp_eq_cosUnit_add_sinUnit_mul_I`, `stdExp_add_stdExp_neg`,
  `stdExp_div_natCast_pow`, `exists_int_stdExp_div_natCast_eq_of_pow_eq_one`,
  `stdExp_eq_one_iff_exists_int`, `norm_stdExp_add_sub_le`: Euler
  decomposition, $N$-th root-of-unity parametrization, and quadratic Taylor bound for
  `CircleMethod.stdExp`.
- `nonzeroRootSumNormSet`, `minNonzeroRootSumNorm`,
  `isLeast_minNonzeroRootSumNorm`, `minNonzeroRootSumNorm_pos`,
  `minNonzeroRootSumNorm_le_of_sum_ne_zero`, `minNonzeroRootSumNorm_le_natCast`,
  `minNonzeroRootSumNorm_one`, `minNonzeroRootSumNorm_two_two`: minimum modulus
  $f(k, N)$ of non-vanishing sums of $k$ $N$-th roots of unity, attainment, positivity, and
  concrete evaluations.
- `minimalVanishingRootTupleSet`,
  `finite_minimalVanishingRootTupleSet_normalized`,
  `finite_orbit_circle_minimalVanishingRootTupleSet`: Conway–Jones finiteness of minimal
  vanishing sums of roots of unity normalized at index $0$ and modulo diagonal `Circle` rotations.
- `exists_minNonzeroRootSumNorm_le_of_exists_sum_stdExp_eq_zero`,
  `exists_sum_stdExp_seven_eq_zero_of_six_dvd`: $O_k(N^{-(2k-2)/(k+1)})$ upper bound on
  $f(k, N)$ from a $k$-term vanishing sum of $N$-th roots of unity, together with the explicit
  $7$-term vanishing witness when $6 \mid N$.

## Source correspondence

- Eq. (1) (`main.tex`, lines 51–54):
  `nonzeroRootSumNormSet`, `minNonzeroRootSumNorm`, `isLeast_minNonzeroRootSumNorm`.
- Trigonometric abbreviations $e(x), c(x), s(x)$ (`main.tex`, lines 124–128):
  `CircleMethod.stdExp`, `cosUnit`, `sinUnit`,
  `stdExp_eq_cosUnit_add_sinUnit_mul_I`, `stdExp_add_stdExp_neg`,
  `abs_cosUnit_add_sub_le`, `norm_stdExp_add_sub_le`.
- Conway–Jones unnumbered Theorem (`main.tex`, lines 228–232):
  `minimalVanishingRootTupleSet`,
  `finite_minimalVanishingRootTupleSet_normalized`,
  `finite_orbit_circle_minimalVanishingRootTupleSet`.
- Proposition 2 (`main.tex`, lines 242–260):
  `exists_minNonzeroRootSumNorm_le_of_exists_sum_stdExp_eq_zero`,
  `exists_sum_stdExp_seven_eq_zero_of_six_dvd`.
-/

public section

namespace Papers.arxiv_2607_06098

/-! ### Normalized Cosine and Sine (`cosUnit`, `sinUnit`) -/

private lemma sq_cos_sub_one_add_sq_sin_sub_le (θ : ℝ) :
    (Real.cos θ - 1) ^ 2 + (Real.sin θ - θ) ^ 2 ≤ (θ ^ 2 / 2) ^ 2 := by
  let f : ℝ → ℝ := fun t ↦ t ^ 4 / 4 - ((Real.cos t - 1) ^ 2 + (Real.sin t - t) ^ 2)
  have hf_deriv : ∀ t : ℝ,
      HasDerivAt f (t ^ 3 - 2 * t * (1 - Real.cos t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 4 / 4) (4 * t ^ 3 / 4) t :=
      (hasDerivAt_pow 4 t).div_const 4
    have h2 : HasDerivAt (fun u : ℝ ↦ (Real.cos u - 1) ^ 2)
        (2 * (Real.cos t - 1) ^ (2 - 1) * (-Real.sin t)) t :=
      ((Real.hasDerivAt_cos t).sub_const 1).pow 2
    have h3 : HasDerivAt (fun u : ℝ ↦ (Real.sin u - u) ^ 2)
        (2 * (Real.sin t - t) ^ (2 - 1) * (Real.cos t - 1)) t :=
      ((Real.hasDerivAt_sin t).sub (hasDerivAt_id t)).pow 2
    convert h1.sub (h2.add h3) using 1
    ring
  have hf_mono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hf_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hf_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [(hf_deriv t).deriv]
    have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
    have hcos : 1 - t ^ 2 / 2 ≤ Real.cos t := Real.one_sub_sq_div_two_le_cos
    nlinarith
  have hnonneg : 0 ≤ f |θ| := by
    have h0 : f 0 ≤ f |θ| :=
      hf_mono (Set.mem_Ici.mpr le_rfl) (abs_nonneg θ) (abs_nonneg θ)
    simpa [f] using h0
  have heven : f |θ| = f θ := by
    rcases le_or_gt 0 θ with hθ | hθ
    · rw [abs_of_nonneg hθ]
    · rw [abs_of_neg hθ]
      simp only [f, Real.cos_neg, Real.sin_neg]
      ring
  rw [heven] at hnonneg
  dsimp only [f] at hnonneg
  linarith

/-- Normalized $1$-periodic cosine $c(x) = \cos(2\pi x)$ on $\mathbb{R}$. -/
noncomputable def cosUnit (x : ℝ) : ℝ := Real.cos (2 * Real.pi * x)

/-- Definitional equality for `Real.cosUnit`. -/
theorem cosUnit_def (x : ℝ) : cosUnit x = Real.cos (2 * Real.pi * x) := by rfl

/-- Evaluation $c(0) = 1$ of `Real.cosUnit`. -/
@[simp, grind =]
theorem cosUnit_zero : cosUnit 0 = 1 := by simp [cosUnit]

/-- Evenness $c(-x) = c(x)$ of `Real.cosUnit`. -/
@[simp, grind =]
theorem cosUnit_neg (x : ℝ) : cosUnit (-x) = cosUnit x := by
  simp [cosUnit]

/-- Integer-translation invariance $c(x + m) = c(x)$ of `Real.cosUnit`. -/
@[simp, grind =]
theorem cosUnit_add_intCast (x : ℝ) (m : ℤ) : cosUnit (x + m) = cosUnit x := by
  rw [cosUnit_def, cosUnit_def, show 2 * Real.pi * (x + m) = 2 * Real.pi * x + m * (2 * Real.pi)
    by ring]
  exact Real.cos_add_int_mul_two_pi (2 * Real.pi * x) m

/-- Special-angle evaluation $c(1/6) = 1/2$. -/
theorem cosUnit_one_div_six : cosUnit (1 / 6) = 1 / 2 := by
  rw [cosUnit_def, show 2 * Real.pi * (1 / 6 : ℝ) = Real.pi / 3 by ring, Real.cos_pi_div_three]

/-- Special-angle evaluation $c(1/3) = -1/2$. -/
theorem cosUnit_one_div_three : cosUnit (1 / 3) = -1 / 2 := by
  rw [cosUnit_def, show 2 * Real.pi * (1 / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
    Real.cos_pi_sub, Real.cos_pi_div_three]
  ring

/-- Special-angle evaluation $c(1/2) = -1$. -/
theorem cosUnit_one_div_two : cosUnit (1 / 2) = -1 := by
  rw [cosUnit_def, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]

/-- Normalized $1$-periodic sine $s(x) = \sin(2\pi x)$ on $\mathbb{R}$. -/
noncomputable def sinUnit (x : ℝ) : ℝ := Real.sin (2 * Real.pi * x)

/-- Definitional equality for `Real.sinUnit`. -/
theorem sinUnit_def (x : ℝ) : sinUnit x = Real.sin (2 * Real.pi * x) := by rfl

/-- Evaluation $s(0) = 0$ of `Real.sinUnit`. -/
@[simp, grind =]
theorem sinUnit_zero : sinUnit 0 = 0 := by simp [sinUnit]

/-- Oddness $s(-x) = -s(x)$ of `Real.sinUnit`. -/
@[simp, grind =]
theorem sinUnit_neg (x : ℝ) : sinUnit (-x) = -sinUnit x := by
  simp [sinUnit]

/-- Integer-translation invariance $s(x + m) = s(x)$ of `Real.sinUnit`. -/
@[simp, grind =]
theorem sinUnit_add_intCast (x : ℝ) (m : ℤ) : sinUnit (x + m) = sinUnit x := by
  rw [sinUnit_def, sinUnit_def, show 2 * Real.pi * (x + m) = 2 * Real.pi * x + m * (2 * Real.pi)
    by ring]
  exact Real.sin_add_int_mul_two_pi (2 * Real.pi * x) m

/-- Special-angle evaluation $s(1/6) = \sqrt{3}/2$. -/
theorem sinUnit_one_div_six : sinUnit (1 / 6) = Real.sqrt 3 / 2 := by
  rw [sinUnit_def, show 2 * Real.pi * (1 / 6 : ℝ) = Real.pi / 3 by ring, Real.sin_pi_div_three]

/-- Special-angle evaluation $s(1/3) = \sqrt{3}/2$. -/
theorem sinUnit_one_div_three : sinUnit (1 / 3) = Real.sqrt 3 / 2 := by
  rw [sinUnit_def, show 2 * Real.pi * (1 / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
    Real.sin_pi_sub, Real.sin_pi_div_three]

/-- Special-angle evaluation $s(1/2) = 0$. -/
theorem sinUnit_one_div_two : sinUnit (1 / 2) = 0 := by
  rw [sinUnit_def, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.sin_pi]

/-- Pythagorean identity $c(x)^2 + s(x)^2 = 1$ for `Real.cosUnit` and `Real.sinUnit`. -/
theorem cosUnit_sq_add_sinUnit_sq (x : ℝ) : cosUnit x ^ 2 + sinUnit x ^ 2 = 1 :=
  Real.cos_sq_add_sin_sq (2 * Real.pi * x)

/-- Uniform quadratic Taylor remainder bound
$|c(x + h) - (c(x) - 2\pi s(x) h)| \le 2\pi^2 h^2$ for `Real.cosUnit`. -/
theorem abs_cosUnit_add_sub_le (x h : ℝ) :
    |cosUnit (x + h) - (cosUnit x - 2 * Real.pi * sinUnit x * h)| ≤
      2 * Real.pi ^ 2 * h ^ 2 := by
  let α : ℝ := 2 * Real.pi * x
  let θ : ℝ := 2 * Real.pi * h
  have hexp : cosUnit (x + h) - (cosUnit x - 2 * Real.pi * sinUnit x * h) =
      Real.cos α * (Real.cos θ - 1) - Real.sin α * (Real.sin θ - θ) := by
    rw [cosUnit_def, cosUnit_def, sinUnit_def,
      show 2 * Real.pi * (x + h) = α + θ by dsimp [α, θ]; ring, Real.cos_add]
    dsimp [θ]
    ring
  have hcs : (Real.cos α * (Real.cos θ - 1) - Real.sin α * (Real.sin θ - θ)) ^ 2 ≤
      (Real.cos α ^ 2 + Real.sin α ^ 2) * ((Real.cos θ - 1) ^ 2 + (Real.sin θ - θ) ^ 2) := by
    nlinarith [sq_nonneg (Real.cos α * (Real.sin θ - θ) + Real.sin α * (Real.cos θ - 1))]
  have hpyth : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
  have hrem := sq_cos_sub_one_add_sq_sin_sub_le θ
  have hsq : (cosUnit (x + h) - (cosUnit x - 2 * Real.pi * sinUnit x * h)) ^ 2 ≤
      (2 * Real.pi ^ 2 * h ^ 2) ^ 2 := by
    rw [hexp]
    calc (Real.cos α * (Real.cos θ - 1) - Real.sin α * (Real.sin θ - θ)) ^ 2
        ≤ 1 * ((Real.cos θ - 1) ^ 2 + (Real.sin θ - θ) ^ 2) := by rwa [hpyth] at hcs
      _ ≤ (θ ^ 2 / 2) ^ 2 := by linarith
      _ = (2 * Real.pi ^ 2 * h ^ 2) ^ 2 := by dsimp [θ]; ring
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by positivity))

/-! ### Euler Formula, Roots of Unity, and Taylor Bound for `CircleMethod.stdExp` -/

open CircleMethod

/-- Euler decomposition $e(x) = c(x) + s(x)\,i$ of `CircleMethod.stdExp`. -/
theorem stdExp_eq_cosUnit_add_sinUnit_mul_I (x : ℝ) :
    stdExp x = (cosUnit x : ℂ) + (sinUnit x : ℂ) * Complex.I := by
  rw [stdExp_def, cosUnit_def, sinUnit_def,
    show (2 * Real.pi * Complex.I * x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.exp_ofReal_mul_I]

/-- Conjugate-pair sum identity $e(x) + e(-x) = 2 c(x)$. -/
theorem stdExp_add_stdExp_neg (x : ℝ) :
    stdExp x + stdExp (-x) = 2 * (cosUnit x : ℂ) := by
  rw [stdExp_eq_cosUnit_add_sinUnit_mul_I, stdExp_eq_cosUnit_add_sinUnit_mul_I,
    cosUnit_neg, sinUnit_neg]
  push_cast
  ring

/-- Every rational exponential $e(m / N)$ with $N \ge 1$ is an $N$-th root of unity. -/
theorem stdExp_div_natCast_pow (m : ℤ) {N : ℕ} (hN : 1 ≤ N) :
    stdExp ((m : ℝ) / (N : ℝ)) ^ N = 1 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← stdExp_nat_mul, mul_div_cancel₀ _ hN0, stdExp_intCast]

/-- The character value $e(x)$ equals $1$ if and only if $x \in \mathbb{Z}$. -/
theorem stdExp_eq_one_iff_exists_int (x : ℝ) : stdExp x = 1 ↔ ∃ m : ℤ, x = m := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rw [stdExp_def, Complex.exp_eq_one_iff] at h
    obtain ⟨m, hm⟩ := h
    refine ⟨m, Complex.ofReal_inj.mp ?_⟩
    have hc : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero]
    exact mul_left_cancel₀ hc (by linear_combination hm)
  · rintro ⟨m, rfl⟩
    exact stdExp_intCast m

/-- Every complex $N$-th root of unity ($N \ge 1$) has a canonical representation $e(m / N)$ with
$0 \le m < N$. -/
theorem exists_int_stdExp_div_natCast_eq_of_pow_eq_one {N : ℕ} (hN : 1 ≤ N) {ζ : ℂ}
    (hζ : ζ ^ N = 1) :
    ∃ m : ℤ, 0 ≤ m ∧ m < N ∧ ζ = stdExp ((m : ℝ) / (N : ℝ)) := by
  have hnorm_pow : ‖ζ‖ ^ N = 1 := by rw [← norm_pow, hζ, norm_one]
  have hnorm : ‖ζ‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) (by omega)).mp hnorm_pow
  let u : Circle := ⟨ζ, mem_sphere_zero_iff_norm.mpr hnorm⟩
  let θ : ℝ := Complex.arg u / (2 * Real.pi)
  have hζ_eq : stdExp θ = ζ := by
    have hexp := congr_arg (↑· : Circle → ℂ) (Circle.exp_arg u)
    rw [Circle.coe_exp] at hexp
    rw [stdExp_def, show (2 * (Real.pi : ℂ) * Complex.I * θ) =
      (Complex.arg (u : ℂ) : ℂ) * Complex.I by
        dsimp [θ]; push_cast; field_simp [Real.pi_ne_zero]]
    exact hexp
  have hpow1 : stdExp ((N : ℝ) * θ) = 1 := by
    rw [stdExp_nat_mul, hζ_eq, hζ]
  obtain ⟨k, hk⟩ := (stdExp_eq_one_iff_exists_int ((N : ℝ) * θ)).mp hpow1
  have hN_pos : (0 : ℤ) < N := by omega
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let m : ℤ := k % (N : ℤ)
  refine ⟨m, Int.emod_nonneg k hN_pos.ne', Int.emod_lt_of_pos k hN_pos, ?_⟩
  have hk_div : (k : ℝ) / (N : ℝ) = (m : ℝ) / (N : ℝ) + ((k / (N : ℤ) : ℤ) : ℝ) := by
    have hmod : (m : ℤ) + (N : ℤ) * (k / (N : ℤ)) = k := Int.emod_add_mul_ediv k N
    have hmodR : (m : ℝ) + (N : ℝ) * ((k / (N : ℤ) : ℤ) : ℝ) = (k : ℝ) := by
      exact_mod_cast hmod
    field_simp [hN_ne]
    linarith
  have hθ_eq : θ = (k : ℝ) / (N : ℝ) := by
    field_simp [hN_ne]
    linarith
  rw [← hζ_eq, hθ_eq, hk_div, stdExp_add_intCast]

/-- Uniform quadratic Taylor remainder bound
$\|e(x + h) - (e(x) + 2\pi i h\,e(x))\| \le 2\pi^2 h^2$ for `CircleMethod.stdExp`. -/
theorem norm_stdExp_add_sub_le (x h : ℝ) :
    ‖stdExp (x + h) - (stdExp x + 2 * Real.pi * Complex.I * (h : ℂ) * stdExp x)‖ ≤
      2 * Real.pi ^ 2 * h ^ 2 := by
  have hfac : stdExp (x + h) - (stdExp x + 2 * Real.pi * Complex.I * (h : ℂ) * stdExp x) =
      stdExp x * (stdExp h - 1 - 2 * Real.pi * Complex.I * (h : ℂ)) := by
    rw [stdExp_add]
    ring
  rw [hfac, norm_mul, norm_stdExp, one_mul]
  let z : ℂ := stdExp h - 1 - 2 * Real.pi * Complex.I * (h : ℂ)
  let θ : ℝ := 2 * Real.pi * h
  have hz : z = ((Real.cos θ - 1 : ℝ) : ℂ) + ((Real.sin θ - θ : ℝ) : ℂ) * Complex.I := by
    dsimp [z, θ]
    rw [stdExp_eq_cosUnit_add_sinUnit_mul_I, cosUnit_def, sinUnit_def]
    push_cast
    ring
  have hnorm_sq : ‖z‖ ^ 2 = (Real.cos θ - 1) ^ 2 + (Real.sin θ - θ) ^ 2 := by
    rw [hz, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  have hrem := sq_cos_sub_one_add_sq_sin_sub_le θ
  have hsq : ‖z‖ ^ 2 ≤ (2 * Real.pi ^ 2 * h ^ 2) ^ 2 := by
    calc ‖z‖ ^ 2 = (Real.cos θ - 1) ^ 2 + (Real.sin θ - θ) ^ 2 := hnorm_sq
      _ ≤ (θ ^ 2 / 2) ^ 2 := hrem
      _ = (2 * Real.pi ^ 2 * h ^ 2) ^ 2 := by dsimp [θ]; ring
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

/-! ### Minimum Modulus $f(k, N)$ of Non-Vanishing Root-of-Unity Sums -/

/-- Set of moduli $\left|\sum_{i=1}^k \zeta_i\right|$ of non-vanishing sums of $k$ complex $N$-th
roots of unity. -/
def nonzeroRootSumNormSet (k N : ℕ) : Set ℝ :=
  {r : ℝ | ∃ ζ : Fin k → ℂ, (∀ i, ζ i ^ N = 1) ∧ ∑ i, ζ i ≠ 0 ∧ r = ‖∑ i, ζ i‖}

/-- Definitional equality for `Complex.nonzeroRootSumNormSet`. -/
theorem nonzeroRootSumNormSet_def (k N : ℕ) :
    nonzeroRootSumNormSet k N =
      {r : ℝ | ∃ ζ : Fin k → ℂ, (∀ i, ζ i ^ N = 1) ∧ ∑ i, ζ i ≠ 0 ∧ r = ‖∑ i, ζ i‖} := by
  rfl

/-- Membership characterization for `Complex.nonzeroRootSumNormSet`. -/
@[simp, grind =]
theorem mem_nonzeroRootSumNormSet_iff {k N : ℕ} {r : ℝ} :
    r ∈ nonzeroRootSumNormSet k N ↔
      ∃ ζ : Fin k → ℂ, (∀ i, ζ i ^ N = 1) ∧ ∑ i, ζ i ≠ 0 ∧ r = ‖∑ i, ζ i‖ := by
  rfl

/-- Minimum modulus $f(k, N) = \inf\left\{\left|\sum_{i=1}^k \zeta_i\right| :
\zeta_i^N = 1,\ \sum_{i=1}^k \zeta_i \neq 0\right\}$ of a non-vanishing sum of $k$ $N$-th roots
of unity. -/
noncomputable def minNonzeroRootSumNorm (k N : ℕ) : ℝ :=
  sInf (nonzeroRootSumNormSet k N)

/-- Definitional equality for `Complex.minNonzeroRootSumNorm`. -/
theorem minNonzeroRootSumNorm_def (k N : ℕ) :
    minNonzeroRootSumNorm k N = sInf (nonzeroRootSumNormSet k N) := by
  rfl

/-- `Complex.nonzeroRootSumNormSet k N` is bounded below by $0$. -/
theorem bddBelow_nonzeroRootSumNormSet (k N : ℕ) : BddBelow (nonzeroRootSumNormSet k N) := by
  refine ⟨0, fun r hr ↦ ?_⟩
  rcases hr with ⟨ζ, -, -, rfl⟩
  exact norm_nonneg _

/-- For $N \ge 1$, `Complex.nonzeroRootSumNormSet k N` is a finite set of real numbers. -/
theorem finite_nonzeroRootSumNormSet (k : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    (nonzeroRootSumNormSet k N).Finite := by
  refine (Set.finite_range fun m : Fin k → Fin N ↦
    ‖∑ i : Fin k, CircleMethod.stdExp (((m i : ℕ) : ℝ) / (N : ℝ))‖).subset ?_
  rintro r ⟨ζ, hζ, -, rfl⟩
  choose m hm0 hmN hm_eq using fun i ↦
    exists_int_stdExp_div_natCast_eq_of_pow_eq_one hN (hζ i)
  refine ⟨fun i ↦ ⟨(m i).toNat, ?_⟩, ?_⟩
  · have h1 := hm0 i
    have h2 := hmN i
    omega
  · simp only
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have htoNat : (((m i).toNat : ℕ) : ℝ) = (m i : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (hm0 i)
    rw [htoNat, ← hm_eq i]

/-- For $k \ge 1$, `Complex.nonzeroRootSumNormSet k N` is non-empty (witnessed by $\zeta_i = 1$). -/
theorem nonempty_nonzeroRootSumNormSet {k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    (nonzeroRootSumNormSet k N).Nonempty := by
  refine ⟨(k : ℝ), fun _ ↦ 1, fun _ ↦ one_pow N, ?_, ?_⟩
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact Nat.cast_ne_zero.mpr (by omega)
  · simp

/-- For $k \ge 1$ and $N \ge 1$, `Complex.minNonzeroRootSumNorm k N` is the least element of
`Complex.nonzeroRootSumNormSet k N`. -/
theorem isLeast_minNonzeroRootSumNorm {k N : ℕ} (hk : 1 ≤ k) (hN : 1 ≤ N) :
    IsLeast (nonzeroRootSumNormSet k N) (minNonzeroRootSumNorm k N) :=
  (finite_nonzeroRootSumNormSet k hN).isCompact.isLeast_sInf
    (nonempty_nonzeroRootSumNormSet hk N)

/-- For $k \ge 1$ and $N \ge 1$, the minimum modulus $f(k, N)$ is strictly positive. -/
theorem minNonzeroRootSumNorm_pos {k N : ℕ} (hk : 1 ≤ k) (hN : 1 ≤ N) :
    0 < minNonzeroRootSumNorm k N := by
  obtain ⟨ζ, -, hne, heq⟩ := (isLeast_minNonzeroRootSumNorm hk hN).1
  rw [heq]
  exact norm_pos_iff.mpr hne

/-- Any non-vanishing sum of $k$ complex $N$-th roots of unity has modulus at least $f(k, N)$. -/
theorem minNonzeroRootSumNorm_le_of_sum_ne_zero {k N : ℕ} {ζ : Fin k → ℂ}
    (hζ : ∀ i, ζ i ^ N = 1) (hne : ∑ i, ζ i ≠ 0) :
    minNonzeroRootSumNorm k N ≤ ‖∑ i, ζ i‖ :=
  csInf_le (bddBelow_nonzeroRootSumNormSet k N) ⟨ζ, hζ, hne, rfl⟩

/-- Trivial upper bound $f(k, N) \le k$ for $k \ge 1$ (from $\zeta_i = 1$). -/
theorem minNonzeroRootSumNorm_le_natCast {k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    minNonzeroRootSumNorm k N ≤ k := by
  have hsum : ∑ _ : Fin k, (1 : ℂ) = (k : ℂ) := by simp
  have hne : ∑ _ : Fin k, (1 : ℂ) ≠ 0 := by
    rw [hsum]
    exact Nat.cast_ne_zero.mpr (by omega)
  calc minNonzeroRootSumNorm k N
      ≤ ‖∑ _ : Fin k, (1 : ℂ)‖ :=
        minNonzeroRootSumNorm_le_of_sum_ne_zero (fun _ ↦ one_pow N) hne
    _ = k := by rw [hsum, Complex.norm_natCast]

/-- Benchmark evaluation $f(1, N) = 1$ for every $N \ge 1$. -/
theorem minNonzeroRootSumNorm_one {N : ℕ} (hN : 1 ≤ N) : minNonzeroRootSumNorm 1 N = 1 := by
  refine le_antisymm (by simpa using minNonzeroRootSumNorm_le_natCast (le_refl 1) N) ?_
  obtain ⟨ζ, hζ, -, heq⟩ := (isLeast_minNonzeroRootSumNorm (le_refl 1) hN).1
  have hnorm_pow : ‖ζ 0‖ ^ N = 1 := by rw [← norm_pow, hζ 0, norm_one]
  have hnorm : ‖ζ 0‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg (ζ 0)) (by omega)).mp hnorm_pow
  rw [heq, Fin.sum_univ_one, hnorm]

/-- Benchmark evaluation $f(2, 2) = 2$: the only $2$-term sums of square roots of unity $\pm 1$
are $\pm 2$ and $0$. -/
theorem minNonzeroRootSumNorm_two_two : minNonzeroRootSumNorm 2 2 = 2 := by
  refine le_antisymm (by simpa using minNonzeroRootSumNorm_le_natCast (by omega : 1 ≤ 2) 2) ?_
  obtain ⟨ζ, hζ, hne, heq⟩ :=
    (isLeast_minNonzeroRootSumNorm (by omega : 1 ≤ 2) (by omega : 1 ≤ 2)).1
  rw [heq, Fin.sum_univ_two]
  rw [Fin.sum_univ_two] at hne
  rcases sq_eq_one_iff.mp (hζ 0) with h0 | h0 <;> rcases sq_eq_one_iff.mp (hζ 1) with h1 | h1
  · rw [h0, h1]; norm_num
  · exfalso; apply hne; rw [h0, h1]; ring
  · exfalso; apply hne; rw [h0, h1]; ring
  · rw [h0, h1]; norm_num

/-! ### Conway–Jones Finiteness of Minimal Vanishing Sums of Roots of Unity -/

/-- Set of $k$-tuples of complex roots of unity forming a minimal (nondegenerate) vanishing sum
$\sum_{i=1}^k x_i = 0$ with no proper non-empty vanishing subsum. -/
def minimalVanishingRootTupleSet (k : ℕ) : Set (Fin k → ℂ) :=
  {x : Fin k → ℂ | (∀ i, ∃ n : ℕ, 1 ≤ n ∧ x i ^ n = 1) ∧
    TauCeti.IsNondegenerateHomogeneousSolution (fun _ ↦ 1) x}

/-- Definitional equality for `Complex.minimalVanishingRootTupleSet`. -/
theorem minimalVanishingRootTupleSet_def (k : ℕ) :
    minimalVanishingRootTupleSet k =
      {x : Fin k → ℂ | (∀ i, ∃ n : ℕ, 1 ≤ n ∧ x i ^ n = 1) ∧
        TauCeti.IsNondegenerateHomogeneousSolution (fun _ ↦ 1) x} := by
  rfl

/-- Membership characterization for `Complex.minimalVanishingRootTupleSet`. -/
@[simp, grind =]
theorem mem_minimalVanishingRootTupleSet_iff {k : ℕ} {x : Fin k → ℂ} :
    x ∈ minimalVanishingRootTupleSet k ↔
      (∀ i, ∃ n : ℕ, 1 ≤ n ∧ x i ^ n = 1) ∧
        TauCeti.IsNondegenerateHomogeneousSolution (fun _ ↦ 1) x := by
  rfl

/-- **Conway–Jones finiteness theorem (normalized form)**: for $k \ge 1$, there are only finitely
many $k$-tuples $x$ of complex roots of unity with $x_0 = 1$, $\sum_{i=0}^{k-1} x_i = 0$, and no
proper non-empty vanishing subsum. -/
theorem finite_minimalVanishingRootTupleSet_normalized {k : ℕ} (hk : 1 ≤ k) :
    {x ∈ minimalVanishingRootTupleSet k | x ⟨0, hk⟩ = 1}.Finite := by
  have hrat := TauCeti.hasFiniteNondegenerateHomogeneousRatios_of_hasMulRankLe
    (F := ℂ) (Γ := CommGroup.torsion ℂˣ) Subgroup.HasMulRankLe.torsion k
  rw [TauCeti.hasFiniteNondegenerateHomogeneousRatios_iff] at hrat
  let i₀ : Fin k := ⟨0, hk⟩
  have hfin_coord : ∀ i : Fin k,
      {r : ℂ | ∃ u : Fin k → CommGroup.torsion ℂˣ,
        TauCeti.IsNondegenerateHomogeneousSolution (fun _ ↦ 1) (fun j ↦ ((u j : ℂˣ) : ℂ)) ∧
          r = ((u i : ℂˣ) : ℂ) / ((u i₀ : ℂˣ) : ℂ)}.Finite :=
    fun i ↦ hrat (fun _ ↦ 1) (fun _ ↦ one_ne_zero) i i₀
  refine (Set.Finite.pi' hfin_coord).subset ?_
  rintro x ⟨⟨hroot, hnondeg⟩, hx0⟩ i
  have hx_ne : ∀ j : Fin k, x j ≠ 0 := fun j h0 ↦ by
    obtain ⟨n, hn, hpow⟩ := hroot j
    rw [h0, zero_pow (by omega)] at hpow
    exact zero_ne_one hpow
  let u : Fin k → CommGroup.torsion ℂˣ := fun j ↦
    ⟨Units.mk0 (x j) (hx_ne j), by
      obtain ⟨n, hn, hpow⟩ := hroot j
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, by omega, Units.ext (by simp [hpow])⟩⟩
  refine ⟨u, ?_, ?_⟩
  · simpa [u] using hnondeg
  · simp [u, i₀, hx0]

/-- **Conway–Jones finiteness theorem**: for every $k \in \mathbb{N}$, the equation
$\sum_{i=1}^k x_i = 0$ in complex roots of unity with no proper non-empty vanishing subsum has
only finitely many solutions up to diagonal `Circle` rotations. -/
theorem finite_orbit_circle_minimalVanishingRootTupleSet (k : ℕ) :
    (Quotient.mk (MulAction.orbitRel Circle (Fin k → ℂ)) ''
      minimalVanishingRootTupleSet k).Finite := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Set.toFinite _
  · let i₀ : Fin k := ⟨0, hk⟩
    refine ((finite_minimalVanishingRootTupleSet_normalized hk).image
      (Quotient.mk (MulAction.orbitRel Circle (Fin k → ℂ)))).subset ?_
    rintro _ ⟨x, ⟨hroot, hnondeg⟩, rfl⟩
    obtain ⟨n₀, hn₀, hpow₀⟩ := hroot i₀
    have hnorm_pow₀ : ‖x i₀‖ ^ n₀ = 1 := by rw [← norm_pow, hpow₀, norm_one]
    have hnorm₀ : ‖x i₀‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg (x i₀)) (by omega)).mp hnorm_pow₀
    let c : Circle := ⟨x i₀, mem_sphere_zero_iff_norm.mpr hnorm₀⟩
    let y : Fin k → ℂ := c⁻¹ • x
    refine ⟨y, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro i
      obtain ⟨m, hm, hpowm⟩ := hroot i
      refine ⟨n₀ * m, Nat.mul_pos (by omega) (by omega), ?_⟩
      change (((c⁻¹ : Circle) : ℂ) * x i) ^ (n₀ * m) = 1
      have hc_pow : ((c⁻¹ : Circle) : ℂ) ^ (n₀ * m) = 1 := by
        rw [Circle.coe_inv, inv_pow, pow_mul, show (c : ℂ) = x i₀ from rfl, hpow₀, one_pow,
          inv_one]
      have hx_pow : x i ^ (n₀ * m) = 1 := by
        rw [mul_comm, pow_mul, hpowm, one_pow]
      rw [mul_pow, hc_pow, hx_pow, one_mul]
    · have hy_eq : y = ((c⁻¹ : Circle) : ℂ) • x := rfl
      rw [hy_eq]
      exact hnondeg.smul (Circle.coe_ne_zero c⁻¹)
    · change ((c⁻¹ : Circle) : ℂ) * x i₀ = 1
      rw [Circle.coe_inv]
      exact inv_mul_cancel₀ (Circle.coe_ne_zero c)
    · exact Quotient.sound ⟨c⁻¹, rfl⟩

/-! ### Perturbation Upper Bound on $f(k, N)$ from Vanishing Root-of-Unity Sums -/

private lemma two_le_of_exists_sum_stdExp_eq_zero {k N : ℕ} (hk : 1 ≤ k)
    (hx : ∃ x : Fin k → ℤ, ∑ i : Fin k, CircleMethod.stdExp ((x i : ℝ) / (N : ℝ)) = 0) :
    2 ≤ k ∧ 2 ≤ N := by
  obtain ⟨x, hx0⟩ := hx
  have hk2 : 2 ≤ k := by
    by_contra! hlt
    have hk1 : k = 1 := by omega
    subst hk1
    rw [Fin.sum_univ_one] at hx0
    exact CircleMethod.stdExp_ne_zero _ hx0
  have hN2 : 2 ≤ N := by
    rcases eq_or_ne N 0 with rfl | hN0
    · simp only [Nat.cast_zero, div_zero, CircleMethod.stdExp_zero, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_eq_zero] at hx0
      omega
    rcases eq_or_ne N 1 with rfl | hN1
    · simp only [Nat.cast_one, div_one, CircleMethod.stdExp_intCast, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_eq_zero] at hx0
      omega
    omega
  exact ⟨hk2, hN2⟩

private lemma minNonzeroRootSumNorm_le_of_reducible {k N : ℕ} (hN2 : 2 ≤ N)
    {ζ : Fin k → ℂ} (hζ : ∀ i, ζ i ^ N = 1) (hsum : ∑ i, ζ i = 0)
    (hred : ¬ TauCeti.IsNondegenerateHomogeneousSolution (fun _ ↦ 1) ζ) :
    minNonzeroRootSumNorm k N ≤
      4 * Real.pi ^ 2 / (N : ℝ) ^ ((2 * (k : ℝ) - 2) / ((k : ℝ) + 1)) := by
  classical
  rw [TauCeti.isNondegenerateHomogeneousSolution_iff] at hred
  push Not at hred
  have hsum1 : ∑ i : Fin k, (1 : ℂ) * ζ i = 0 := by simpa using hsum
  obtain ⟨I, ⟨i₀, hi₀⟩, hIu, hI0⟩ := hred hsum1
  have hIsum : ∑ i ∈ I, ζ i = 0 := by simpa using hI0
  obtain ⟨j₀, hj₀_not⟩ : ∃ j₀ : Fin k, j₀ ∉ I := by
    by_contra! hall
    exact hIu (Finset.eq_univ_of_forall hall)
  have hij : i₀ ≠ j₀ := fun h ↦ hj₀_not (h ▸ hi₀)
  have hIc_sum : ∑ i ∈ Iᶜ, ζ i = 0 := by
    have hsplit := Finset.sum_add_sum_compl I ζ
    rw [hIsum, zero_add, hsum] at hsplit
    exact hsplit
  have hζ_ne : ∀ r : Fin k, ζ r ≠ 0 := fun r hr0 ↦ by
    have hp := hζ r
    rw [hr0, zero_pow (by omega)] at hp
    exact zero_ne_one hp
  let c : ℂ := ζ i₀ * (ζ j₀)⁻¹
  have hc_pow : c ^ N = 1 := by
    rw [mul_pow, inv_pow, hζ i₀, hζ j₀, inv_one, one_mul]
  let η : Fin k → ℂ := fun r ↦ if r ∈ I then ζ r else c * ζ r
  have hη_pow : ∀ r, η r ^ N = 1 := fun r ↦ by
    by_cases hr : r ∈ I
    · simp [η, hr, hζ r]
    · simp [η, hr, mul_pow, hc_pow, hζ r]
  have hη_sum : ∑ r : Fin k, η r = 0 := by
    rw [← Finset.sum_add_sum_compl I η]
    have h1 : ∑ r ∈ I, η r = ∑ r ∈ I, ζ r :=
      Finset.sum_congr rfl fun r hr ↦ by simp [η, hr]
    have h2 : ∑ r ∈ Iᶜ, η r = c * ∑ r ∈ Iᶜ, ζ r := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      simp [η, Finset.mem_compl.mp hr]
    rw [h1, hIsum, h2, hIc_sum, mul_zero, add_zero]
  have hη_i₀ : η i₀ = ζ i₀ := by simp [η, hi₀]
  have hη_j₀ : η j₀ = ζ i₀ := by
    simp [η, hj₀_not, c, mul_assoc, inv_mul_cancel₀ (hζ_ne j₀)]
  let ω : ℂ := CircleMethod.stdExp (((1 : ℤ) : ℝ) / (N : ℝ))
  let ω_inv : ℂ := CircleMethod.stdExp (((-1 : ℤ) : ℝ) / (N : ℝ))
  have hω_pow : ω ^ N = 1 := stdExp_div_natCast_pow 1 (by omega)
  have hω_inv_pow : ω_inv ^ N = 1 := stdExp_div_natCast_pow (-1) (by omega)
  let η' : Fin k → ℂ := fun r ↦
    if r = i₀ then η i₀ * ω else if r = j₀ then η j₀ * ω_inv else η r
  have hη'_pow : ∀ r, η' r ^ N = 1 := fun r ↦ by
    dsimp only [η']
    split_ifs with hri hrj
    · rw [mul_pow, hη_pow i₀, hω_pow, mul_one]
    · rw [mul_pow, hη_pow j₀, hω_inv_pow, mul_one]
    · exact hη_pow r
  have hdiff : ∀ r : Fin k,
      η' r - η r =
        (if r = i₀ then ζ i₀ * (ω - 1) else 0) +
          (if r = j₀ then ζ i₀ * (ω_inv - 1) else 0) := fun r ↦ by
    dsimp only [η']
    split_ifs with hri hrj hrj'
    · exact absurd (hri.symm.trans hrj) hij
    · rw [hri, hη_i₀]; ring
    · rw [hrj', hη_j₀]; ring
    · ring
  have hη'_sum : ∑ r : Fin k, η' r =
      ζ i₀ * ((2 * (cosUnit (1 / (N : ℝ)) - 1) : ℝ) : ℂ) := by
    have hsub : ∑ r : Fin k, (η' r - η r) = ζ i₀ * (ω + ω_inv - 2) := by
      simp only [hdiff, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    rw [Finset.sum_sub_distrib, hη_sum, sub_zero] at hsub
    have hω_sum : ω + ω_inv = 2 * (cosUnit (1 / (N : ℝ)) : ℂ) := by
      dsimp [ω, ω_inv]
      rw [show ((-1 : ℤ) : ℝ) / (N : ℝ) = -(1 / (N : ℝ)) by push_cast; ring,
        show ((1 : ℤ) : ℝ) / (N : ℝ) = 1 / (N : ℝ) by push_cast; ring]
      exact stdExp_add_stdExp_neg (1 / (N : ℝ))
    rw [hsub, hω_sum]
    push_cast
    ring
  have hN0 : N ≠ 0 := by omega
  have hnorm_pow_i₀ : ‖ζ i₀‖ ^ N = 1 := by rw [← norm_pow, hζ i₀, norm_one]
  have hnorm_ζi₀ : ‖ζ i₀‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN0).mp hnorm_pow_i₀
  have hcos_eq : 1 - cosUnit (1 / (N : ℝ)) = 2 * Real.sin (Real.pi / (N : ℝ)) ^ 2 := by
    rw [cosUnit_def,
      show 2 * Real.pi * (1 / (N : ℝ)) = 2 * (Real.pi / (N : ℝ)) by ring,
      Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (Real.pi / (N : ℝ))]
  have hsin_pos : 0 < Real.sin (Real.pi / (N : ℝ)) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    have hN2R : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    calc Real.pi / (N : ℝ) ≤ Real.pi / 2 :=
          div_le_div_of_nonneg_left Real.pi_pos.le zero_lt_two hN2R
      _ < Real.pi := half_lt_self Real.pi_pos
  have hη'_norm : ‖∑ r : Fin k, η' r‖ = 4 * Real.sin (Real.pi / (N : ℝ)) ^ 2 := by
    rw [hη'_sum, norm_mul, hnorm_ζi₀, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hneg : 2 * (cosUnit (1 / (N : ℝ)) - 1) = -4 * Real.sin (Real.pi / (N : ℝ)) ^ 2 := by
      linarith [hcos_eq]
    rw [hneg, abs_of_neg (by nlinarith [sq_pos_of_pos hsin_pos])]
    ring
  have hη'_ne : ∑ r : Fin k, η' r ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hη'_norm
    linarith [sq_pos_of_pos hsin_pos]
  have hsin_le : 4 * Real.sin (Real.pi / (N : ℝ)) ^ 2 ≤ 4 * Real.pi ^ 2 / (N : ℝ) ^ 2 := by
    have hs := Real.sin_sq_le_sq (x := Real.pi / (N : ℝ))
    calc 4 * Real.sin (Real.pi / (N : ℝ)) ^ 2
        ≤ 4 * (Real.pi / (N : ℝ)) ^ 2 := by linarith
      _ = 4 * Real.pi ^ 2 / (N : ℝ) ^ 2 := by ring
  have hrpow_le : (N : ℝ) ^ ((2 * (k : ℝ) - 2) / ((k : ℝ) + 1)) ≤ (N : ℝ) ^ 2 := by
    have hexp_le : (2 * (k : ℝ) - 2) / ((k : ℝ) + 1) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    calc (N : ℝ) ^ ((2 * (k : ℝ) - 2) / ((k : ℝ) + 1))
        ≤ (N : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) hexp_le
      _ = (N : ℝ) ^ 2 := Real.rpow_two (N : ℝ)
  have hrpow_pos : 0 < (N : ℝ) ^ ((2 * (k : ℝ) - 2) / ((k : ℝ) + 1)) :=
    Real.rpow_pos_of_pos (by positivity) _
  calc minNonzeroRootSumNorm k N
      ≤ ‖∑ r : Fin k, η' r‖ := minNonzeroRootSumNorm_le_of_sum_ne_zero hη'_pow hη'_ne
    _ = 4 * Real.sin (Real.pi / (N : ℝ)) ^ 2 := hη'_norm
    _ ≤ 4 * Real.pi ^ 2 / (N : ℝ) ^ 2 := hsin_le
    _ ≤ 4 * Real.pi ^ 2 / (N : ℝ) ^ ((2 * (k : ℝ) - 2) / ((k : ℝ) + 1)) :=
        div_le_div_of_nonneg_left (by positivity) hrpow_pos hrpow_le

private lemma minNonzeroRootSumNorm_le_of_le_three {k N : ℕ} (hk2 : 2 ≤ k) (hk3 : k ≤ 3)
    (hN2 : 2 ≤ N) {ζ : Fin k → ℂ} (hζ : ∀ i, ζ i ^ N = 1) (hsum : ∑ i, ζ i = 0) :
    minNonzeroRootSumNorm k N ≤
      2 * Real.pi / (N : ℝ) ^ ((2 * (k : ℝ) - 2) / ((k : ℝ) + 1)) := by
  classical
  let i₀ : Fin k := ⟨0, by omega⟩
  let ω : ℂ := CircleMethod.stdExp (((1 : ℤ) : ℝ) / (N : ℝ))
  have hω_pow : ω ^ N = 1 := stdExp_div_natCast_pow 1 (by omega)
  let ζ' : Fin k → ℂ := fun i ↦ if i = i₀ then ζ i₀ * ω else ζ i
  have hζ'_pow : ∀ i, ζ' i ^ N = 1 := fun i ↦ by
    by_cases hi : i = i₀
    · simp [ζ', hi, mul_pow, hζ i₀, hω_pow]
    · simp [ζ', hi, hζ i]
  have hζ'_sum : ∑ i : Fin k, ζ' i = ζ i₀ * (ω - 1) := by
    have hdiff : ∑ i : Fin k, (ζ' i - ζ i) = ζ i₀ * (ω - 1) := by
      have hterm : ∀ i : Fin k, ζ' i - ζ i = if i = i₀ then ζ i₀ * (ω - 1) else 0 := fun i ↦ by
        by_cases hi : i = i₀
        · subst hi; simp only [ζ', ↓reduceIte]; ring
        · simp [ζ', hi]
      simp [hterm]
    rw [Finset.sum_sub_distrib, hsum, sub_zero] at hdiff
    exact hdiff
  have hω_ne_one : ω ≠ 1 := by
    intro h1
    obtain ⟨m, hm⟩ := (stdExp_eq_one_iff_exists_int _).mp h1
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul : (1 : ℝ) = (m : ℝ) * (N : ℝ) := by
      have hm' : ((1 : ℤ) : ℝ) = (m : ℝ) * (N : ℝ) := by
        rw [div_eq_iff hN_ne] at hm
        exact hm
      simpa using hm'
    have hmulZ : (1 : ℤ) = m * (N : ℤ) := by exact_mod_cast hmul
    rcases le_or_gt m 0 with hm0 | hm0
    · have hle : m * (N : ℤ) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hm0 (by omega)
      omega
    · have hge : 1 * 2 ≤ m * (N : ℤ) := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
      omega
  have hN0 : N ≠ 0 := by omega
  have hnorm_pow_i₀ : ‖ζ i₀‖ ^ N = 1 := by rw [← norm_pow, hζ i₀, norm_one]
  have hnorm_ζi₀ : ‖ζ i₀‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN0).mp hnorm_pow_i₀
  have hζ'_ne : ∑ i : Fin k, ζ' i ≠ 0 := by
    rw [hζ'_sum]
    refine mul_ne_zero ?_ (sub_ne_zero.mpr hω_ne_one)
    intro h0
    rw [h0, norm_zero] at hnorm_ζi₀
    exact zero_ne_one hnorm_ζi₀
  have hnorm_le : ‖∑ i : Fin k, ζ' i‖ ≤ 2 * Real.pi / (N : ℝ) := by
    rw [hζ'_sum, norm_mul, hnorm_ζi₀, one_mul]
    have hlip := CircleMethod.norm_stdExp_sub_stdExp_le (((1 : ℤ) : ℝ) / (N : ℝ)) 0
    rw [CircleMethod.stdExp_zero, sub_zero,
      abs_of_pos (by positivity : (0 : ℝ) < ((1 : ℤ) : ℝ) / (N : ℝ))] at hlip
    calc ‖ω - 1‖ ≤ 2 * Real.pi * (((1 : ℤ) : ℝ) / (N : ℝ)) := hlip
      _ = 2 * Real.pi / (N : ℝ) := by push_cast; ring
  have hrpow_le : (N : ℝ) ^ ((2 * (k : ℝ) - 2) / ((k : ℝ) + 1)) ≤ (N : ℝ) := by
    have hexp_le : (2 * (k : ℝ) - 2) / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      have hk3R : (k : ℝ) ≤ 3 := by exact_mod_cast hk3
      linarith
    calc (N : ℝ) ^ ((2 * (k : ℝ) - 2) / ((k : ℝ) + 1))
        ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) hexp_le
      _ = (N : ℝ) := Real.rpow_one (N : ℝ)
  have hrpow_pos : 0 < (N : ℝ) ^ ((2 * (k : ℝ) - 2) / ((k : ℝ) + 1)) :=
    Real.rpow_pos_of_pos (by positivity) _
  calc minNonzeroRootSumNorm k N
      ≤ ‖∑ i : Fin k, ζ' i‖ := minNonzeroRootSumNorm_le_of_sum_ne_zero hζ'_pow hζ'_ne
    _ ≤ 2 * Real.pi / (N : ℝ) := hnorm_le
    _ ≤ 2 * Real.pi / (N : ℝ) ^ ((2 * (k : ℝ) - 2) / ((k : ℝ) + 1)) :=
        div_le_div_of_nonneg_left (by positivity) hrpow_pos hrpow_le

private lemma exists_separation_minimalVanishingRootTupleSet {k : ℕ} (hk : 1 ≤ k) :
    ∃ ε > (0 : ℝ),
      (∀ w ∈ minimalVanishingRootTupleSet k, w ⟨0, hk⟩ = 1 →
        ∀ I : Finset (Fin k), I.Nonempty → I ≠ Finset.univ → ε ≤ ‖∑ i ∈ I, w i‖) ∧
      (∀ w₁ ∈ minimalVanishingRootTupleSet k, w₁ ⟨0, hk⟩ = 1 →
        ∀ w₂ ∈ minimalVanishingRootTupleSet k, w₂ ⟨0, hk⟩ = 1 →
          w₁ ≠ w₂ → ε ≤ ∑ i : Fin k, ‖w₁ i - w₂ i‖) := by
  classical
  let i₀ : Fin k := ⟨0, hk⟩
  let M : Set (Fin k → ℂ) := {w ∈ minimalVanishingRootTupleSet k | w i₀ = 1}
  let F : Finset (Fin k → ℂ) := (finite_minimalVanishingRootTupleSet_normalized hk).toFinset
  let subSets : Finset (Finset (Fin k)) :=
    Finset.univ.filter fun I : Finset (Fin k) ↦ I.Nonempty ∧ I ≠ Finset.univ
  let P₁ : Finset ℝ := (F ×ˢ subSets).image fun p ↦ ‖∑ i ∈ p.2, p.1 i‖
  let P₂ : Finset ℝ :=
    ((F ×ˢ F).filter fun p ↦ p.1 ≠ p.2).image fun p ↦ ∑ i : Fin k, ‖p.1 i - p.2 i‖
  let P : Finset ℝ := insert 1 (P₁ ∪ P₂)
  have hP_pos : ∀ r ∈ P, 0 < r := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact zero_lt_one
    · rcases Finset.mem_union.mp hr' with hr₁ | hr₂
      · obtain ⟨⟨w, I⟩, hp, rfl⟩ := Finset.mem_image.mp hr₁
        obtain ⟨hwF, hI⟩ := Finset.mem_product.mp hp
        have hwM : w ∈ M := (Set.Finite.mem_toFinset _).mp hwF
        obtain ⟨hIne, hIu⟩ := (Finset.mem_filter.mp hI).2
        have hsub := hwM.1.2.subsum_ne_zero hIne hIu
        exact norm_pos_iff.mpr (by simpa using hsub)
      · obtain ⟨⟨w₁, w₂⟩, hp, rfl⟩ := Finset.mem_image.mp hr₂
        have hne : w₁ ≠ w₂ := (Finset.mem_filter.mp hp).2
        obtain ⟨j, hj⟩ : ∃ j, w₁ j ≠ w₂ j := Function.ne_iff.mp hne
        exact lt_of_lt_of_le (norm_pos_iff.mpr (sub_ne_zero.mpr hj))
          (Finset.single_le_sum (fun i _ ↦ norm_nonneg (w₁ i - w₂ i)) (Finset.mem_univ j))
  let ε : ℝ := P.min' (Finset.insert_nonempty _ _)
  have hε_pos : 0 < ε := (Finset.lt_min'_iff _ _).mpr hP_pos
  refine ⟨ε, hε_pos, ?_, ?_⟩
  · intro w hw hw0 I hIne hIu
    have hwF : w ∈ F := (Set.Finite.mem_toFinset _).mpr ⟨hw, hw0⟩
    have hIs : I ∈ subSets := Finset.mem_filter.mpr ⟨Finset.mem_univ I, hIne, hIu⟩
    have hmem : ‖∑ i ∈ I, w i‖ ∈ P := Finset.mem_insert_of_mem <| Finset.mem_union_left _ <|
      Finset.mem_image.mpr ⟨(w, I), Finset.mem_product.mpr ⟨hwF, hIs⟩, rfl⟩
    exact Finset.min'_le P _ hmem
  · intro w₁ hw₁ hw₁0 w₂ hw₂ hw₂0 hne
    have hw₁F : w₁ ∈ F := (Set.Finite.mem_toFinset _).mpr ⟨hw₁, hw₁0⟩
    have hw₂F : w₂ ∈ F := (Set.Finite.mem_toFinset _).mpr ⟨hw₂, hw₂0⟩
    have hmem : (∑ i : Fin k, ‖w₁ i - w₂ i‖) ∈ P :=
      Finset.mem_insert_of_mem <| Finset.mem_union_right _ <|
        Finset.mem_image.mpr ⟨(w₁, w₂),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hw₁F, hw₂F⟩, hne⟩, rfl⟩
    exact Finset.min'_le P _ hmem

private lemma abs_sub_le_div_of_min_floor_eq {L t₁ t₂ : ℝ} {B : ℕ}
    (hL : 0 < L) (hB : 1 ≤ B) (ht₁0 : 0 ≤ t₁) (ht₁L : t₁ ≤ L)
    (ht₂0 : 0 ≤ t₂) (ht₂L : t₂ ≤ L)
    (heq : min (B - 1) ⌊t₁ / L * (B : ℝ)⌋₊ = min (B - 1) ⌊t₂ / L * (B : ℝ)⌋₊) :
    |t₁ - t₂| ≤ L / (B : ℝ) := by
  let m : ℕ := min (B - 1) ⌊t₁ / L * (B : ℝ)⌋₊
  have hB_pos : (0 : ℝ) < B := by positivity
  have hbound : ∀ t : ℝ, 0 ≤ t → t ≤ L → min (B - 1) ⌊t / L * (B : ℝ)⌋₊ = m →
      (m : ℝ) ≤ t / L * (B : ℝ) ∧ t / L * (B : ℝ) ≤ (m : ℝ) + 1 := by
    intro t ht0 htL hm
    have hs0 : 0 ≤ t / L * (B : ℝ) := by positivity
    have hsB : t / L * (B : ℝ) ≤ (B : ℝ) :=
      mul_le_of_le_one_left hB_pos.le ((div_le_one hL).mpr htL)
    have hlow : (m : ℝ) ≤ t / L * (B : ℝ) := by
      have hm_le : m ≤ ⌊t / L * (B : ℝ)⌋₊ := hm ▸ min_le_right _ _
      exact (Nat.cast_le.mpr hm_le).trans (Nat.floor_le hs0)
    refine ⟨hlow, ?_⟩
    rcases le_or_gt (B - 1) ⌊t / L * (B : ℝ)⌋₊ with hge | hlt
    · have hm_eq : m = B - 1 := by rw [← hm, min_eq_left hge]
      have hB1 : (m : ℝ) + 1 = (B : ℝ) := by
        rw [hm_eq]
        exact_mod_cast Nat.sub_add_cancel hB
      linarith
    · have hm_eq : m = ⌊t / L * (B : ℝ)⌋₊ := by rw [← hm, min_eq_right hlt.le]
      rw [hm_eq]
      exact (Nat.lt_floor_add_one _).le
  obtain ⟨h1l, h1u⟩ := hbound t₁ ht₁0 ht₁L rfl
  obtain ⟨h2l, h2u⟩ := hbound t₂ ht₂0 ht₂L heq.symm
  have habs_s : |(t₁ - t₂) * ((B : ℝ) / L)| ≤ 1 := by
    rw [show (t₁ - t₂) * ((B : ℝ) / L) = t₁ / L * (B : ℝ) - t₂ / L * (B : ℝ) by ring]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_of_pos (div_pos hB_pos hL)] at habs_s
  rw [le_div_iff₀ hB_pos]
  have hmul := mul_le_mul_of_nonneg_right habs_s hL.le
  rwa [mul_assoc, div_mul_cancel₀ _ hL.ne', one_mul] at hmul

private lemma exists_perturbation_tuple {k : ℕ} (hk4 : 4 ≤ k) {Q : ℕ} (hQ : 1 ≤ Q)
    (p q : Fin k → ℝ) (hp : ∀ i, |p i| ≤ 1) (hq : ∀ i, |q i| ≤ 1) :
    ∃ y : Fin k → ℤ,
      y ≠ 0 ∧
      y ⟨k - 1, by omega⟩ = 0 ∧
      (∀ i, |y i| ≤ Q) ∧
      |∑ i : Fin k, p i * (y i : ℝ)| ≤ 4 * (k : ℝ) / (Q : ℝ) ^ (((k : ℝ) - 3) / 2) ∧
      |∑ i : Fin k, q i * (y i : ℝ)| ≤ 4 * (k : ℝ) / (Q : ℝ) ^ (((k : ℝ) - 3) / 2) := by
  let B : ℕ := ⌊(Q : ℝ) ^ (((k : ℝ) - 1) / 2)⌋₊
  have hQ_pos : (0 : ℝ) < Q := by positivity
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hexp_nonneg : 0 ≤ ((k : ℝ) - 1) / 2 := by
    have hk4R : (4 : ℝ) ≤ k := by exact_mod_cast hk4
    linarith
  have hB1 : 1 ≤ B := by
    refine Nat.le_floor ?_
    exact_mod_cast Real.one_le_rpow hQ1 hexp_nonneg
  have hB_pos : 0 < B := by omega
  have hcard_lt : B * B < (Q + 1) ^ (k - 1) := by
    have hBle : (B : ℝ) ≤ (Q : ℝ) ^ (((k : ℝ) - 1) / 2) := Nat.floor_le (by positivity)
    have hBsq : ((B * B : ℕ) : ℝ) ≤ (Q : ℝ) ^ (k - 1) := by
      calc ((B * B : ℕ) : ℝ)
          = (B : ℝ) ^ (2 : ℕ) := by push_cast; ring
        _ ≤ ((Q : ℝ) ^ (((k : ℝ) - 1) / 2)) ^ (2 : ℕ) :=
            pow_le_pow_left₀ (Nat.cast_nonneg B) hBle 2
        _ = (Q : ℝ) ^ ((((k : ℝ) - 1) / 2) * 2) := by
            rw [← Real.rpow_natCast ((Q : ℝ) ^ _), ← Real.rpow_mul hQ_pos.le, Nat.cast_ofNat]
        _ = (Q : ℝ) ^ ((k - 1 : ℕ) : ℝ) := by
            congr 1
            have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
            rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
            ring
        _ = (Q : ℝ) ^ (k - 1) := Real.rpow_natCast (Q : ℝ) (k - 1)
    have hpow_lt : (Q : ℝ) ^ (k - 1) < ((Q + 1 : ℕ) : ℝ) ^ (k - 1) := by
      refine pow_lt_pow_left₀ ?_ hQ_pos.le (by omega)
      push_cast
      linarith
    exact_mod_cast hBsq.trans_lt hpow_lt
  let w : (Fin (k - 1) → Fin (Q + 1)) → Fin k → ℤ := fun u i ↦
    if h : i.val < k - 1 then ((u ⟨i.val, h⟩ : ℕ) : ℤ) else 0
  let L : ℝ := 2 * (k : ℝ) * (Q : ℝ)
  have hL_pos : 0 < L := by positivity
  have hsum_bound : ∀ (f : Fin k → ℝ), (∀ i, |f i| ≤ 1) → ∀ u,
      0 ≤ (∑ i : Fin k, f i * (w u i : ℝ)) + (k : ℝ) * (Q : ℝ) ∧
        (∑ i : Fin k, f i * (w u i : ℝ)) + (k : ℝ) * (Q : ℝ) ≤ L := by
    intro f hf u
    have habs : |∑ i : Fin k, f i * (w u i : ℝ)| ≤ (k : ℝ) * (Q : ℝ) := by
      calc |∑ i : Fin k, f i * (w u i : ℝ)|
          ≤ ∑ i : Fin k, |f i * (w u i : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin k, (Q : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [abs_mul]
            have hw_le : |(w u i : ℝ)| ≤ (Q : ℝ) := by
              dsimp [w]
              split_ifs with hi
              · rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
                exact_mod_cast Nat.le_of_lt_succ (u ⟨i.val, hi⟩).isLt
              · simp [hQ_pos.le]
            calc |f i| * |(w u i : ℝ)| ≤ 1 * (Q : ℝ) :=
                  mul_le_mul (hf i) hw_le (abs_nonneg _) zero_le_one
              _ = (Q : ℝ) := one_mul _
        _ = (k : ℝ) * (Q : ℝ) := by simp
    obtain ⟨h1, h2⟩ := abs_le.mp habs
    exact ⟨by linarith, by dsimp [L]; linarith⟩
  let binOf : (Fin k → ℝ) → (Fin (k - 1) → Fin (Q + 1)) → Fin B := fun f u ↦
    ⟨min (B - 1) ⌊((∑ i : Fin k, f i * (w u i : ℝ)) + (k : ℝ) * (Q : ℝ)) / L * (B : ℝ)⌋₊,
      Nat.lt_of_le_of_lt (min_le_left _ _) (by omega)⟩
  let pairBin : (Fin (k - 1) → Fin (Q + 1)) → Fin B × Fin B :=
    fun u ↦ (binOf p u, binOf q u)
  have hcard_dom : Fintype.card (Fin B × Fin B) < Fintype.card (Fin (k - 1) → Fin (Q + 1)) := by
    simpa [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using hcard_lt
  obtain ⟨u₁, u₂, hu_ne, hbin_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt pairBin hcard_dom
  let y : Fin k → ℤ := fun i ↦ w u₁ i - w u₂ i
  have hy_ne : y ≠ 0 := by
    intro hy0
    apply hu_ne
    ext j
    have hj_lt : j.val < k := by omega
    have hval := congr_fun hy0 ⟨j.val, hj_lt⟩
    dsimp [y, w] at hval
    simp only [j.isLt, ↓reduceIte] at hval
    omega
  have hy_last : y ⟨k - 1, by omega⟩ = 0 := by
    dsimp [y, w]
    simp
  have hy_abs : ∀ i, |y i| ≤ Q := fun i ↦ by
    dsimp [y, w]
    split_ifs with hi
    · have h1 : (u₁ ⟨i.val, hi⟩ : ℕ) ≤ Q := Nat.le_of_lt_succ (u₁ ⟨i.val, hi⟩).isLt
      have h2 : (u₂ ⟨i.val, hi⟩ : ℕ) ≤ Q := Nat.le_of_lt_succ (u₂ ⟨i.val, hi⟩).isLt
      exact abs_le.mpr ⟨by omega, by omega⟩
    · simp
  have hLB_bound : L / (B : ℝ) ≤ 4 * (k : ℝ) / (Q : ℝ) ^ (((k : ℝ) - 3) / 2) := by
    have h2B : (Q : ℝ) ^ (((k : ℝ) - 1) / 2) < 2 * (B : ℝ) := by
      have hlt : (Q : ℝ) ^ (((k : ℝ) - 1) / 2) < (B : ℝ) + 1 := Nat.lt_floor_add_one _
      have hB1R : (1 : ℝ) ≤ B := by exact_mod_cast hB1
      linarith
    have hB_posR : (0 : ℝ) < B := by positivity
    have hrpow_eq : (Q : ℝ) ^ (((k : ℝ) - 3) / 2) * (Q : ℝ) =
        (Q : ℝ) ^ (((k : ℝ) - 1) / 2) := by
      rw [← Real.rpow_add_one hQ_pos.ne']
      congr 1
      ring
    calc L / (B : ℝ)
        = 4 * (k : ℝ) * (Q : ℝ) / (2 * (B : ℝ)) := by dsimp [L]; ring
      _ ≤ 4 * (k : ℝ) * (Q : ℝ) / (Q : ℝ) ^ (((k : ℝ) - 1) / 2) :=
          div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hQ_pos _) h2B.le
      _ = 4 * (k : ℝ) / (Q : ℝ) ^ (((k : ℝ) - 3) / 2) := by
          rw [← hrpow_eq, mul_div_mul_right _ _ hQ_pos.ne']
  have hlin_bound : ∀ (f : Fin k → ℝ), (∀ i, |f i| ≤ 1) →
      binOf f u₁ = binOf f u₂ →
      |∑ i : Fin k, f i * (y i : ℝ)| ≤ 4 * (k : ℝ) / (Q : ℝ) ^ (((k : ℝ) - 3) / 2) := by
    intro f hf hbf
    obtain ⟨h10, h1L⟩ := hsum_bound f hf u₁
    obtain ⟨h20, h2L⟩ := hsum_bound f hf u₂
    have hmin_eq := congr_arg Fin.val hbf
    have hsub := abs_sub_le_div_of_min_floor_eq hL_pos hB1 h10 h1L h20 h2L hmin_eq
    have hdiff_eq :
        ((∑ i : Fin k, f i * (w u₁ i : ℝ)) + (k : ℝ) * (Q : ℝ)) -
          ((∑ i : Fin k, f i * (w u₂ i : ℝ)) + (k : ℝ) * (Q : ℝ)) =
          ∑ i : Fin k, f i * (y i : ℝ) := by
      rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [y]
      push_cast
      ring
    rw [hdiff_eq] at hsub
    exact hsub.trans hLB_bound
  exact ⟨y, hy_ne, hy_last, hy_abs,
    hlin_bound p hp (congr_arg Prod.fst hbin_eq),
    hlin_bound q hq (congr_arg Prod.snd hbin_eq)⟩

private lemma perturbed_sum_ne_zero_of_minimal {k N Q : ℕ} (hk : 1 ≤ k) (hN2 : 2 ≤ N)
    {ε : ℝ}
    (hε_sub : ∀ w ∈ minimalVanishingRootTupleSet k, w ⟨0, hk⟩ = 1 →
      ∀ I : Finset (Fin k), I.Nonempty → I ≠ Finset.univ → ε ≤ ‖∑ i ∈ I, w i‖)
    (hε_sep : ∀ w₁ ∈ minimalVanishingRootTupleSet k, w₁ ⟨0, hk⟩ = 1 →
      ∀ w₂ ∈ minimalVanishingRootTupleSet k, w₂ ⟨0, hk⟩ = 1 →
        w₁ ≠ w₂ → ε ≤ ∑ i : Fin k, ‖w₁ i - w₂ i‖)
    (h2Q : 2 * Q < N)
    (hQN_sep : 4 * Real.pi * (Q : ℝ) / (N : ℝ) < ε / (k : ℝ))
    (x y : Fin k → ℤ)
    (hnondeg : TauCeti.IsNondegenerateHomogeneousSolution (fun _ ↦ 1)
      (fun i ↦ CircleMethod.stdExp ((x i : ℝ) / (N : ℝ))))
    (hy_ne : y ≠ 0) (hy_last : y ⟨k - 1, by omega⟩ = 0) (hy_abs : ∀ i, |y i| ≤ Q) :
    ∑ i : Fin k, CircleMethod.stdExp (((x i + y i : ℤ) : ℝ) / (N : ℝ)) ≠ 0 := by
  intro hsum_zero
  let i₀ : Fin k := ⟨0, hk⟩
  let ζ : Fin k → ℂ := fun i ↦ CircleMethod.stdExp ((x i : ℝ) / (N : ℝ))
  let ζ' : Fin k → ℂ := fun i ↦ CircleMethod.stdExp (((x i + y i : ℤ) : ℝ) / (N : ℝ))
  let w₀ : Fin k → ℂ := fun i ↦ (ζ i₀)⁻¹ * ζ i
  let w' : Fin k → ℂ := fun i ↦ (ζ' i₀)⁻¹ * ζ' i
  have hζ_pow : ∀ i, ζ i ^ N = 1 := fun i ↦ stdExp_div_natCast_pow (x i) (by omega)
  have hζ'_pow : ∀ i, ζ' i ^ N = 1 := fun i ↦
    stdExp_div_natCast_pow (x i + y i) (by omega)
  have hw₀_mem : w₀ ∈ minimalVanishingRootTupleSet k := by
    refine ⟨fun i ↦ ⟨N, by omega, ?_⟩, ?_⟩
    · dsimp [w₀]
      rw [mul_pow, inv_pow, hζ_pow i₀, hζ_pow i, inv_one, one_mul]
    ·exact hnondeg.smul (inv_ne_zero (CircleMethod.stdExp_ne_zero _))
  have hw₀_0 : w₀ i₀ = 1 := inv_mul_cancel₀ (CircleMethod.stdExp_ne_zero _)
  have hw'_0 : w' i₀ = 1 := inv_mul_cancel₀ (CircleMethod.stdExp_ne_zero _)
  have hcoord_dist : ∀ i : Fin k, ‖w' i - w₀ i‖ ≤ 4 * Real.pi * (Q : ℝ) / (N : ℝ) := fun i ↦ by
    have hw₀_eq : w₀ i = CircleMethod.stdExp (((x i : ℝ) - (x i₀ : ℝ)) / (N : ℝ)) := by
      dsimp [w₀, ζ]
      rw [inv_mul_eq_div, ← CircleMethod.stdExp_sub, sub_div]
    have hw'_eq : w' i =
        CircleMethod.stdExp
          (((x i : ℝ) - (x i₀ : ℝ)) / (N : ℝ) + ((y i : ℝ) - (y i₀ : ℝ)) / (N : ℝ)) := by
      dsimp [w', ζ']
      rw [inv_mul_eq_div, ← CircleMethod.stdExp_sub]
      congr 1
      push_cast
      ring
    rw [hw'_eq, hw₀_eq]
    have hlip := CircleMethod.norm_stdExp_sub_stdExp_le
      (((x i : ℝ) - (x i₀ : ℝ)) / (N : ℝ) + ((y i : ℝ) - (y i₀ : ℝ)) / (N : ℝ))
      (((x i : ℝ) - (x i₀ : ℝ)) / (N : ℝ))
    rw [add_sub_cancel_left, abs_div, abs_of_pos (by positivity : (0 : ℝ) < N)] at hlip
    have hy_diff : |(y i : ℝ) - (y i₀ : ℝ)| ≤ 2 * (Q : ℝ) := by
      have h1 : |(y i : ℝ)| ≤ Q := by exact_mod_cast hy_abs i
      have h2 : |(y i₀ : ℝ)| ≤ Q := by exact_mod_cast hy_abs i₀
      calc |(y i : ℝ) - (y i₀ : ℝ)| ≤ |(y i : ℝ)| + |(y i₀ : ℝ)| := abs_sub _ _
        _ ≤ (Q : ℝ) + (Q : ℝ) := add_le_add h1 h2
        _ = 2 * (Q : ℝ) := by ring
    calc ‖CircleMethod.stdExp
            (((x i : ℝ) - (x i₀ : ℝ)) / (N : ℝ) + ((y i : ℝ) - (y i₀ : ℝ)) / (N : ℝ)) -
            CircleMethod.stdExp (((x i : ℝ) - (x i₀ : ℝ)) / (N : ℝ))‖
        ≤ 2 * Real.pi * (|(y i : ℝ) - (y i₀ : ℝ)| / (N : ℝ)) := hlip
      _ ≤ 2 * Real.pi * (2 * (Q : ℝ) / (N : ℝ)) := by gcongr
      _ = 4 * Real.pi * (Q : ℝ) / (N : ℝ) := by ring
  have hsum_dist_lt : ∑ i : Fin k, ‖w' i - w₀ i‖ < ε := by
    have hk_pos : (0 : ℝ) < k := by positivity
    calc ∑ i : Fin k, ‖w' i - w₀ i‖
        ≤ ∑ _ : Fin k, (4 * Real.pi * (Q : ℝ) / (N : ℝ)) :=
          Finset.sum_le_sum fun i _ ↦ hcoord_dist i
      _ = (k : ℝ) * (4 * Real.pi * (Q : ℝ) / (N : ℝ)) := by simp
      _ < (k : ℝ) * (ε / (k : ℝ)) := mul_lt_mul_of_pos_left hQN_sep hk_pos
      _ = ε := mul_div_cancel₀ ε hk_pos.ne'
  have hw'_mem : w' ∈ minimalVanishingRootTupleSet k := by
    refine ⟨fun i ↦ ⟨N, by omega, ?_⟩, ?_⟩
    · dsimp [w']
      rw [mul_pow, inv_pow, hζ'_pow i₀, hζ'_pow i, inv_one, one_mul]
    · rw [TauCeti.isNondegenerateHomogeneousSolution_iff]
      refine ⟨?_, fun I hIne hIu hI0 ↦ ?_⟩
      · simp only [one_mul]
        dsimp [w', ζ']
        rw [← Finset.mul_sum, hsum_zero, mul_zero]
      · simp only [one_mul] at hI0
        have hlow := hε_sub w₀ hw₀_mem hw₀_0 I hIne hIu
        have hup : ‖∑ i ∈ I, w₀ i‖ ≤ ∑ i : Fin k, ‖w' i - w₀ i‖ := by
          calc ‖∑ i ∈ I, w₀ i‖
              = ‖∑ i ∈ I, (w₀ i - w' i)‖ := by rw [Finset.sum_sub_distrib, hI0, sub_zero]
            _ ≤ ∑ i ∈ I, ‖w₀ i - w' i‖ := norm_sum_le I _
            _ = ∑ i ∈ I, ‖w' i - w₀ i‖ :=
                Finset.sum_congr rfl fun i _ ↦ norm_sub_rev (w₀ i) (w' i)
            _ ≤ ∑ i : Fin k, ‖w' i - w₀ i‖ :=
                Finset.sum_le_univ_sum_of_nonneg fun i ↦ norm_nonneg _
        linarith
  have hw_eq : w' = w₀ := by
    by_contra hne
    have hsep := hε_sep w' hw'_mem hw'_0 w₀ hw₀_mem hw₀_0 hne
    linarith
  have hy_const : ∀ i : Fin k, y i = y i₀ := fun i ↦ by
    have hwi : w' i = w₀ i := congr_fun hw_eq i
    have hmul : w' i = w₀ i * CircleMethod.stdExp (((y i - y i₀ : ℤ) : ℝ) / (N : ℝ)) := by
      dsimp [w', w₀, ζ', ζ]
      rw [inv_mul_eq_div, inv_mul_eq_div, ← CircleMethod.stdExp_sub, ← CircleMethod.stdExp_sub,
        ← CircleMethod.stdExp_add]
      congr 1
      push_cast
      ring
    have hw₀_ne : w₀ i ≠ 0 :=
      mul_ne_zero (inv_ne_zero (CircleMethod.stdExp_ne_zero _)) (CircleMethod.stdExp_ne_zero _)
    have hexp1 : CircleMethod.stdExp (((y i - y i₀ : ℤ) : ℝ) / (N : ℝ)) = 1 :=
      mul_left_cancel₀ hw₀_ne (by rw [← hmul, hwi, mul_one])
    obtain ⟨m, hm⟩ := (stdExp_eq_one_iff_exists_int _).mp hexp1
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmulR : ((y i - y i₀ : ℤ) : ℝ) = (m : ℝ) * (N : ℝ) := by
      rw [div_eq_iff hN_ne] at hm
      linarith
    have hmulZ : y i - y i₀ = m * (N : ℤ) := by exact_mod_cast hmulR
    have habs_lt : |y i - y i₀| < (N : ℤ) := by
      have h1 := hy_abs i
      have h2 := hy_abs i₀
      have h3 : |y i - y i₀| ≤ |y i| + |y i₀| := abs_sub _ _
      omega
    rw [hmulZ, abs_mul, abs_of_pos (by omega : (0 : ℤ) < N)] at habs_lt
    have hm_nonneg : 0 ≤ |m| := abs_nonneg m
    have hm0 : |m| = 0 := by
      by_contra! hm1
      have hle : 1 * (N : ℤ) ≤ |m| * (N : ℤ) :=
        Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ |m|) (by omega)
      omega
    rw [abs_eq_zero.mp hm0, zero_mul] at hmulZ
    omega
  have hy0_zero : y i₀ = 0 := by
    have hlast := hy_const ⟨k - 1, by omega⟩
    rw [hy_last] at hlast
    exact hlast.symm
  exact hy_ne (funext fun i ↦ (hy_const i).trans hy0_zero)

private lemma norm_perturbed_sum_stdExp_le {k N Q : ℕ} (hN2 : 2 ≤ N)
    (x y : Fin k → ℤ)
    (hx0 : ∑ i : Fin k, CircleMethod.stdExp ((x i : ℝ) / (N : ℝ)) = 0)
    (hy_abs : ∀ i, |y i| ≤ Q)
    (hp_sum : |∑ i : Fin k, sinUnit ((x i : ℝ) / (N : ℝ)) * (y i : ℝ)| ≤
      4 * (k : ℝ) / (Q : ℝ) ^ (((k : ℝ) - 3) / 2))
    (hq_sum : |∑ i : Fin k, cosUnit ((x i : ℝ) / (N : ℝ)) * (y i : ℝ)| ≤
      4 * (k : ℝ) / (Q : ℝ) ^ (((k : ℝ) - 3) / 2)) :
    ‖∑ i : Fin k, CircleMethod.stdExp (((x i + y i : ℤ) : ℝ) / (N : ℝ))‖ ≤
      2 * (k : ℝ) * Real.pi ^ 2 * ((Q : ℝ) ^ 2 / (N : ℝ) ^ 2) +
        16 * Real.pi * (k : ℝ) / ((Q : ℝ) ^ (((k : ℝ) - 3) / 2) * (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < N := by positivity
  let ζ : Fin k → ℂ := fun i ↦ CircleMethod.stdExp ((x i : ℝ) / (N : ℝ))
  let ζ' : Fin k → ℂ := fun i ↦ CircleMethod.stdExp (((x i + y i : ℤ) : ℝ) / (N : ℝ))
  let p : Fin k → ℝ := fun i ↦ sinUnit ((x i : ℝ) / (N : ℝ))
  let q : Fin k → ℝ := fun i ↦ cosUnit ((x i : ℝ) / (N : ℝ))
  let β : ℝ := ((k : ℝ) - 3) / 2
  let T : Fin k → ℂ := fun i ↦
    ζ i + 2 * Real.pi * Complex.I * (((y i : ℝ) / (N : ℝ) : ℝ) : ℂ) * ζ i
  have hrem_sum : ‖(∑ i : Fin k, ζ' i) - ∑ i : Fin k, T i‖ ≤
      2 * (k : ℝ) * Real.pi ^ 2 * ((Q : ℝ) ^ 2 / (N : ℝ) ^ 2) := by
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ i : Fin k, (ζ' i - T i)‖
        ≤ ∑ i : Fin k, ‖ζ' i - T i‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin k, (2 * Real.pi ^ 2 * ((Q : ℝ) / (N : ℝ)) ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hsplit : ((x i + y i : ℤ) : ℝ) / (N : ℝ) =
              (x i : ℝ) / (N : ℝ) + (y i : ℝ) / (N : ℝ) := by push_cast; ring
          have htaylor := norm_stdExp_add_sub_le
            ((x i : ℝ) / (N : ℝ)) ((y i : ℝ) / (N : ℝ))
          dsimp [ζ', T, ζ]
          rw [hsplit]
          have hyi_sq : ((y i : ℝ) / (N : ℝ)) ^ 2 ≤ ((Q : ℝ) / (N : ℝ)) ^ 2 := by
            rw [div_pow, div_pow]
            refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
            have hyi_abs : |(y i : ℝ)| ≤ Q := by exact_mod_cast hy_abs i
            exact sq_le_sq.mpr (hyi_abs.trans (le_abs_self _))
          exact htaylor.trans (mul_le_mul_of_nonneg_left hyi_sq (by positivity))
      _ = 2 * (k : ℝ) * Real.pi ^ 2 * ((Q : ℝ) ^ 2 / (N : ℝ) ^ 2) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hT_sum : ∑ i : Fin k, T i =
      ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) *
        (((-(∑ i : Fin k, p i * (y i : ℝ)) : ℝ) : ℂ) +
          (((∑ i : Fin k, q i * (y i : ℝ)) : ℝ) : ℂ) * Complex.I) := by
    have hterm : ∀ i : Fin k,
        T i = ζ i + ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) *
          (((-(p i * (y i : ℝ)) : ℝ) : ℂ) +
            (((q i * (y i : ℝ)) : ℝ) : ℂ) * Complex.I) := fun i ↦ by
      dsimp [T, ζ, p, q]
      rw [stdExp_eq_cosUnit_add_sinUnit_mul_I]
      push_cast
      linear_combination
        (2 * (Real.pi : ℂ) / (N : ℂ) * (sinUnit ((x i : ℝ) / (N : ℝ)) : ℂ) *
          (y i : ℂ)) * Complex.I_sq
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib,
      show ∑ i : Fin k, ζ i = 0 from hx0, zero_add, ← Finset.mul_sum]
    congr 1
    simp only [Finset.sum_add_distrib, Complex.ofReal_sum, Complex.ofReal_neg,
      Finset.sum_neg_distrib, ← Finset.sum_mul]
  have hT_norm : ‖∑ i : Fin k, T i‖ ≤
      16 * Real.pi * (k : ℝ) / ((Q : ℝ) ^ β * (N : ℝ)) := by
    rw [hT_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 2 * Real.pi / (N : ℝ))]
    let s_p : ℝ := ∑ i : Fin k, p i * (y i : ℝ)
    let s_q : ℝ := ∑ i : Fin k, q i * (y i : ℝ)
    have hre_im :
        ‖((-s_p : ℝ) : ℂ) + (s_q : ℂ) * Complex.I‖ ≤ |s_p| + |s_q| := by
      calc ‖((-s_p : ℝ) : ℂ) + (s_q : ℂ) * Complex.I‖
          ≤ ‖((-s_p : ℝ) : ℂ)‖ + ‖(s_q : ℂ) * Complex.I‖ :=
            norm_add_le ((-s_p : ℝ) : ℂ) ((s_q : ℂ) * Complex.I)
        _ = |s_p| + |s_q| := by
            rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
              Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
    calc 2 * Real.pi / (N : ℝ) * ‖((-s_p : ℝ) : ℂ) + (s_q : ℂ) * Complex.I‖
        ≤ 2 * Real.pi / (N : ℝ) * (|s_p| + |s_q|) :=
          mul_le_mul_of_nonneg_left hre_im (by positivity)
      _ ≤ 2 * Real.pi / (N : ℝ) *
            (4 * (k : ℝ) / (Q : ℝ) ^ β + 4 * (k : ℝ) / (Q : ℝ) ^ β) :=
          mul_le_mul_of_nonneg_left (add_le_add hp_sum hq_sum) (by positivity)
      _ = 16 * Real.pi * (k : ℝ) / ((Q : ℝ) ^ β * (N : ℝ)) := by ring
  calc ‖∑ i : Fin k, ζ' i‖
      = ‖((∑ i : Fin k, ζ' i) - ∑ i : Fin k, T i) + ∑ i : Fin k, T i‖ := by rw [sub_add_cancel]
    _ ≤ ‖(∑ i : Fin k, ζ' i) - ∑ i : Fin k, T i‖ + ‖∑ i : Fin k, T i‖ := norm_add_le _ _
    _ ≤ 2 * (k : ℝ) * Real.pi ^ 2 * ((Q : ℝ) ^ 2 / (N : ℝ) ^ 2) +
          16 * Real.pi * (k : ℝ) / ((Q : ℝ) ^ β * (N : ℝ)) :=
        add_le_add hrem_sum hT_norm

private lemma minNonzeroRootSumNorm_le_of_minimal_large {k N : ℕ} (hk : 1 ≤ k) (hk4 : 4 ≤ k)
    (hN2 : 2 ≤ N) {ε : ℝ} (hε_pos : 0 < ε)
    (hε_sub : ∀ w ∈ minimalVanishingRootTupleSet k, w ⟨0, hk⟩ = 1 →
      ∀ I : Finset (Fin k), I.Nonempty → I ≠ Finset.univ → ε ≤ ‖∑ i ∈ I, w i‖)
    (hε_sep : ∀ w₁ ∈ minimalVanishingRootTupleSet k, w₁ ⟨0, hk⟩ = 1 →
      ∀ w₂ ∈ minimalVanishingRootTupleSet k, w₂ ⟨0, hk⟩ = 1 →
        w₁ ≠ w₂ → ε ≤ ∑ i : Fin k, ‖w₁ i - w₂ i‖)
    (hN_ge : ⌈max (3 : ℝ) (4 * Real.pi * (k : ℝ) / ε + 1) ^ 2⌉₊ + 1 ≤ N)
    (x : Fin k → ℤ)
    (hx0 : ∑ i : Fin k, CircleMethod.stdExp ((x i : ℝ) / (N : ℝ)) = 0)
    (hnondeg : TauCeti.IsNondegenerateHomogeneousSolution (fun _ ↦ 1)
      (fun i ↦ CircleMethod.stdExp ((x i : ℝ) / (N : ℝ)))) :
    minNonzeroRootSumNorm k N ≤
      (16 * Real.pi * (k : ℝ) * (2 : ℝ) ^ (((k : ℝ) - 3) / 2) + 2 * (k : ℝ) * Real.pi ^ 2) /
        (N : ℝ) ^ ((2 * (k : ℝ) - 2) / ((k : ℝ) + 1)) := by
  let M_bound : ℝ := max 3 (4 * Real.pi * (k : ℝ) / ε + 1)
  have hM_pos : 0 < M_bound := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let β : ℝ := ((k : ℝ) - 3) / 2
  let α_k : ℝ := (2 * (k : ℝ) - 2) / ((k : ℝ) + 1)
  have hN_pos : (0 : ℝ) < N := by positivity
  have hrpow_pos : 0 < (N : ℝ) ^ α_k := Real.rpow_pos_of_pos hN_pos _
  let R_N : ℝ := (N : ℝ) ^ ((2 : ℝ) / ((k : ℝ) + 1))
  have hN1R : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hRN_ge1 : 1 ≤ R_N := Real.one_le_rpow hN1R (by positivity)
  let Q : ℕ := ⌊R_N⌋₊
  have hQ1 : 1 ≤ Q := Nat.le_floor (by exact_mod_cast hRN_ge1)
  have hQ_le : (Q : ℝ) ≤ R_N := Nat.floor_le (by positivity)
  have hRN_lt_2Q : R_N < 2 * (Q : ℝ) := by
    have hlt := Nat.lt_floor_add_one R_N
    have hQ1R : (1 : ℝ) ≤ Q := by exact_mod_cast hQ1
    linarith
  have hRN_le_sqrt : R_N ≤ Real.sqrt N := by
    rw [Real.sqrt_eq_rpow]
    refine Real.rpow_le_rpow_of_exponent_le hN1R ?_
    rw [div_le_div_iff₀ (by positivity) zero_lt_two]
    have hk4R : (4 : ℝ) ≤ k := by exact_mod_cast hk4
    linarith
  have hsqrt_gt : M_bound < Real.sqrt N := by
    have hN_gt_sq : M_bound ^ 2 < (N : ℝ) := by
      have hceil : M_bound ^ 2 ≤ (⌈M_bound ^ 2⌉₊ : ℝ) := Nat.le_ceil _
      have hN0_le : ((⌈M_bound ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hN_ge
      push_cast at hN0_le
      linarith
    exact (Real.lt_sqrt hM_pos.le).mpr hN_gt_sq
  have hQN_lt_invM : (Q : ℝ) / (N : ℝ) < 1 / M_bound := by
    have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
    calc (Q : ℝ) / (N : ℝ)
        ≤ R_N / (N : ℝ) := div_le_div_of_nonneg_right hQ_le hN_pos.le
      _ ≤ Real.sqrt N / (N : ℝ) := div_le_div_of_nonneg_right hRN_le_sqrt hN_pos.le
      _ = 1 / Real.sqrt N := by
          rw [div_eq_div_iff hN_pos.ne' hsqrt_pos.ne', one_mul, Real.mul_self_sqrt hN_pos.le]
      _ < 1 / M_bound := one_div_lt_one_div_of_lt hM_pos hsqrt_gt
  have h2Q_lt_N : 2 * Q < N := by
    have hlt3 : (Q : ℝ) / (N : ℝ) < 1 / 3 :=
      hQN_lt_invM.trans_le (one_div_le_one_div_of_le (by norm_num) (le_max_left _ _))
    rw [div_lt_iff₀ hN_pos] at hlt3
    exact_mod_cast (show (2 : ℝ) * (Q : ℝ) < (N : ℝ) by linarith)
  have hQN_sep : 4 * Real.pi * (Q : ℝ) / (N : ℝ) < ε / (k : ℝ) := by
    have hMsep : 4 * Real.pi * (k : ℝ) / ε < M_bound := by
      have hle : 4 * Real.pi * (k : ℝ) / ε + 1 ≤ M_bound := le_max_right _ _
      linarith
    have hlt := hQN_lt_invM.trans
      (one_div_lt_one_div_of_lt (by positivity : 0 < 4 * Real.pi * (k : ℝ) / ε) hMsep)
    rw [one_div_div] at hlt
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < k)]
    calc 4 * Real.pi * (Q : ℝ) / (N : ℝ) * (k : ℝ)
        = 4 * Real.pi * (k : ℝ) * ((Q : ℝ) / (N : ℝ)) := by ring
      _ < 4 * Real.pi * (k : ℝ) * (ε / (4 * Real.pi * (k : ℝ))) :=
          mul_lt_mul_of_pos_left hlt (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  obtain ⟨y, hy_ne, hy_last, hy_abs, hp_sum, hq_sum⟩ :=
    exists_perturbation_tuple hk4 hQ1
      (fun i ↦ sinUnit ((x i : ℝ) / (N : ℝ)))
      (fun i ↦ cosUnit ((x i : ℝ) / (N : ℝ)))
      (fun _ ↦ Real.abs_sin_le_one _) (fun _ ↦ Real.abs_cos_le_one _)
  let ζ' : Fin k → ℂ := fun i ↦ CircleMethod.stdExp (((x i + y i : ℤ) : ℝ) / (N : ℝ))
  have hζ'_pow : ∀ i, ζ' i ^ N = 1 := fun i ↦
    stdExp_div_natCast_pow (x i + y i) (by omega)
  have hζ'_ne : ∑ i : Fin k, ζ' i ≠ 0 :=
    perturbed_sum_ne_zero_of_minimal hk hN2 hε_sub hε_sep h2Q_lt_N hQN_sep x y hnondeg
      hy_ne hy_last hy_abs
  have hβ_nonneg : 0 ≤ β := by
    dsimp [β]
    have hk4R : (4 : ℝ) ≤ k := by exact_mod_cast hk4
    linarith
  have hterm1 : 16 * Real.pi * (k : ℝ) / ((Q : ℝ) ^ β * (N : ℝ)) ≤
      16 * Real.pi * (k : ℝ) * (2 : ℝ) ^ β / (N : ℝ) ^ α_k := by
    have hRN_beta : R_N ^ β * (N : ℝ) = (N : ℝ) ^ α_k := by
      dsimp [R_N, β, α_k]
      rw [← Real.rpow_mul hN_pos.le, ← Real.rpow_add_one hN_pos.ne']
      congr 1; field_simp; ring
    have hQ_beta_ge : (N : ℝ) ^ α_k / (2 : ℝ) ^ β ≤ (Q : ℝ) ^ β * (N : ℝ) := by
      calc (N : ℝ) ^ α_k / (2 : ℝ) ^ β
          = (R_N ^ β / (2 : ℝ) ^ β) * (N : ℝ) := by rw [← hRN_beta]; ring
        _ = (R_N / 2) ^ β * (N : ℝ) := by rw [Real.div_rpow (by positivity) zero_le_two]
        _ ≤ (Q : ℝ) ^ β * (N : ℝ) :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (by positivity) (by linarith) hβ_nonneg) hN_pos.le
    calc 16 * Real.pi * (k : ℝ) / ((Q : ℝ) ^ β * (N : ℝ))
        ≤ 16 * Real.pi * (k : ℝ) / ((N : ℝ) ^ α_k / (2 : ℝ) ^ β) :=
          div_le_div_of_nonneg_left (by positivity)
            (div_pos hrpow_pos (Real.rpow_pos_of_pos zero_lt_two β)) hQ_beta_ge
      _ = 16 * Real.pi * (k : ℝ) * (2 : ℝ) ^ β / (N : ℝ) ^ α_k := by rw [div_div_eq_mul_div]
  have hterm2 : ((Q : ℝ) ^ 2 / (N : ℝ) ^ 2) ≤ 1 / (N : ℝ) ^ α_k := by
    have hQ2_le : (Q : ℝ) ^ 2 ≤ (N : ℝ) ^ ((4 : ℝ) / ((k : ℝ) + 1)) := by
      calc (Q : ℝ) ^ 2 ≤ R_N ^ (2 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ_le 2
        _ = (N : ℝ) ^ (((2 : ℝ) / ((k : ℝ) + 1)) * 2) := by
            dsimp [R_N]
            rw [← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hN_pos.le, Nat.cast_ofNat]
        _ = (N : ℝ) ^ ((4 : ℝ) / ((k : ℝ) + 1)) := by congr 1; ring
    have hprod_eq :
        (N : ℝ) ^ ((4 : ℝ) / ((k : ℝ) + 1)) * (N : ℝ) ^ α_k = (N : ℝ) ^ 2 := by
      dsimp [α_k]
      rw [← Real.rpow_add hN_pos,
        show (4 : ℝ) / ((k : ℝ) + 1) + (2 * (k : ℝ) - 2) / ((k : ℝ) + 1) = 2 by
          field_simp; ring,
        Real.rpow_two]
    rw [div_le_div_iff₀ (by positivity) hrpow_pos, one_mul]
    exact (mul_le_mul_of_nonneg_right hQ2_le hrpow_pos.le).trans_eq hprod_eq
  calc minNonzeroRootSumNorm k N
      ≤ ‖∑ i : Fin k, ζ' i‖ := minNonzeroRootSumNorm_le_of_sum_ne_zero hζ'_pow hζ'_ne
    _ ≤ 2 * (k : ℝ) * Real.pi ^ 2 * ((Q : ℝ) ^ 2 / (N : ℝ) ^ 2) +
          16 * Real.pi * (k : ℝ) / ((Q : ℝ) ^ β * (N : ℝ)) :=
        norm_perturbed_sum_stdExp_le hN2 x y hx0 hy_abs hp_sum hq_sum
    _ ≤ 2 * (k : ℝ) * Real.pi ^ 2 * (1 / (N : ℝ) ^ α_k) +
          16 * Real.pi * (k : ℝ) * (2 : ℝ) ^ β / (N : ℝ) ^ α_k :=
        add_le_add (mul_le_mul_of_nonneg_left hterm2 (by positivity)) hterm1
    _ = (16 * Real.pi * (k : ℝ) * (2 : ℝ) ^ β + 2 * (k : ℝ) * Real.pi ^ 2) / (N : ℝ) ^ α_k := by
        ring

/-- If $\sum_{i=1}^k e(x_i / N) = 0$ admits an integer solution $x \in \mathbb{Z}^k$ ($k \ge 1$),
then $f(k, N) \le C / N^{(2k - 2)/(k + 1)}$ for a positive constant $C > 0$ depending only on
$k$. -/
theorem exists_minNonzeroRootSumNorm_le_of_exists_sum_stdExp_eq_zero
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ C > (0 : ℝ), ∀ N : ℕ,
      (∃ x : Fin k → ℤ, ∑ i : Fin k, CircleMethod.stdExp ((x i : ℝ) / (N : ℝ)) = 0) →
      minNonzeroRootSumNorm k N ≤
        C / (N : ℝ) ^ ((2 * (k : ℝ) - 2) / ((k : ℝ) + 1)) := by
  rcases eq_or_lt_of_le hk with rfl | hk2_lt
  · refine ⟨1, zero_lt_one, fun N hx ↦ ?_⟩
    exact absurd (two_le_of_exists_sum_stdExp_eq_zero (le_refl 1) hx).1 (by omega)
  rcases le_or_gt k 3 with hk3 | hk4_lt
  · refine ⟨2 * Real.pi, by positivity, fun N hx ↦ ?_⟩
    obtain ⟨hk2, hN2⟩ := two_le_of_exists_sum_stdExp_eq_zero hk hx
    obtain ⟨x, hx0⟩ := hx
    exact minNonzeroRootSumNorm_le_of_le_three hk2 hk3 hN2
      (fun i ↦ stdExp_div_natCast_pow (x i) (by omega)) hx0
  · have hk4 : 4 ≤ k := hk4_lt
    obtain ⟨ε, hε_pos, hε_sub, hε_sep⟩ := exists_separation_minimalVanishingRootTupleSet hk
    let M_bound : ℝ := max 3 (4 * Real.pi * (k : ℝ) / ε + 1)
    let N₀ : ℕ := ⌈M_bound ^ 2⌉₊ + 1
    let C_main : ℝ :=
      16 * Real.pi * (k : ℝ) * (2 : ℝ) ^ (((k : ℝ) - 3) / 2) + 2 * (k : ℝ) * Real.pi ^ 2
    let C : ℝ := max (4 * Real.pi ^ 2) (max ((k : ℝ) * (N₀ : ℝ) ^ 2) C_main)
    have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    refine ⟨C, hC_pos, fun N hx ↦ ?_⟩
    obtain ⟨-, hN2⟩ := two_le_of_exists_sum_stdExp_eq_zero hk hx
    obtain ⟨x, hx0⟩ := hx
    let ζ : Fin k → ℂ := fun i ↦ CircleMethod.stdExp ((x i : ℝ) / (N : ℝ))
    have hζ_pow : ∀ i, ζ i ^ N = 1 := fun i ↦
      stdExp_div_natCast_pow (x i) (by omega)
    let α_k : ℝ := (2 * (k : ℝ) - 2) / ((k : ℝ) + 1)
    have hrpow_pos : 0 < (N : ℝ) ^ α_k := Real.rpow_pos_of_pos (by positivity) _
    by_cases hnondeg : TauCeti.IsNondegenerateHomogeneousSolution (fun _ ↦ 1) ζ
    · rcases lt_or_ge N N₀ with hN_lt | hN_ge
      · have htriv := minNonzeroRootSumNorm_le_natCast hk N
        have hexp_le2 : α_k ≤ 2 := by
          dsimp [α_k]; rw [div_le_iff₀ (by positivity)]; linarith
        have hNrpow_le : (N : ℝ) ^ α_k ≤ (N₀ : ℝ) ^ 2 := by
          calc (N : ℝ) ^ α_k
              ≤ (N : ℝ) ^ (2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) hexp_le2
            _ = (N : ℝ) ^ 2 := Real.rpow_two (N : ℝ)
            _ ≤ (N₀ : ℝ) ^ 2 :=
                pow_le_pow_left₀ (Nat.cast_nonneg N) (by exact_mod_cast hN_lt.le) 2
        have hC_ge : (k : ℝ) * (N₀ : ℝ) ^ 2 ≤ C :=
          (le_max_left _ _).trans (le_max_right _ _)
        calc minNonzeroRootSumNorm k N
            ≤ (k : ℝ) := htriv
          _ = ((k : ℝ) * (N : ℝ) ^ α_k) / (N : ℝ) ^ α_k := by
              rw [mul_div_cancel_right₀ _ hrpow_pos.ne']
          _ ≤ ((k : ℝ) * (N₀ : ℝ) ^ 2) / (N : ℝ) ^ α_k := by gcongr
          _ ≤ C / (N : ℝ) ^ α_k := by gcongr
      · have hmain := minNonzeroRootSumNorm_le_of_minimal_large hk hk4 hN2 hε_pos hε_sub hε_sep
          hN_ge x hx0 hnondeg
        have hC_ge : C_main ≤ C := (le_max_right _ _).trans (le_max_right _ _)
        exact hmain.trans (div_le_div_of_nonneg_right hC_ge hrpow_pos.le)
    · have hred := minNonzeroRootSumNorm_le_of_reducible hN2 hζ_pow hx0 hnondeg
      exact hred.trans (div_le_div_of_nonneg_right (le_max_left _ _) hrpow_pos.le)

/-- Explicit $7$-term vanishing sum witness: whenever $N \ge 1$ and $6 \mid N$, there exist
integers $x_0, \dots, x_6 \in \mathbb{Z}$ with $\sum_{i=0}^6 e(x_i / N) = 0$ (realizing
$1 - 1 + 1 - 1 + 1 + e(1/3) + e(-1/3) = 0$). -/
theorem exists_sum_stdExp_seven_eq_zero_of_six_dvd {N : ℕ} (hN : 1 ≤ N) (h6 : 6 ∣ N) :
    ∃ x : Fin 7 → ℤ, ∑ i : Fin 7, CircleMethod.stdExp ((x i : ℝ) / (N : ℝ)) = 0 := by
  obtain ⟨m, rfl⟩ := h6
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨![0, 3 * (m : ℤ), 0, 3 * (m : ℤ), 0, 2 * (m : ℤ), -(2 * (m : ℤ))], ?_⟩
  rw [Fin.sum_univ_seven]
  let N_R : ℝ := ((6 * m : ℕ) : ℝ)
  change CircleMethod.stdExp (((0 : ℤ) : ℝ) / N_R) +
      CircleMethod.stdExp (((3 * (m : ℤ) : ℤ) : ℝ) / N_R) +
      CircleMethod.stdExp (((0 : ℤ) : ℝ) / N_R) +
      CircleMethod.stdExp (((3 * (m : ℤ) : ℤ) : ℝ) / N_R) +
      CircleMethod.stdExp (((0 : ℤ) : ℝ) / N_R) +
      CircleMethod.stdExp (((2 * (m : ℤ) : ℤ) : ℝ) / N_R) +
      CircleMethod.stdExp (((-(2 * (m : ℤ)) : ℤ) : ℝ) / N_R) = 0
  have h0 : ((0 : ℤ) : ℝ) / N_R = 0 := by simp
  have hhalf : ((3 * (m : ℤ) : ℤ) : ℝ) / N_R = 1 / 2 := by
    dsimp [N_R]; push_cast; field_simp [hm_ne]; ring
  have hthird : ((2 * (m : ℤ) : ℤ) : ℝ) / N_R = 1 / 3 := by
    dsimp [N_R]; push_cast; field_simp [hm_ne]; ring
  have hmthird : ((-(2 * (m : ℤ)) : ℤ) : ℝ) / N_R = -(1 / 3) := by
    dsimp [N_R]; push_cast; field_simp [hm_ne]; ring
  have hexp_half : CircleMethod.stdExp (1 / 2) = -1 := by
    rw [stdExp_eq_cosUnit_add_sinUnit_mul_I, cosUnit_one_div_two,
      sinUnit_one_div_two]
    simp
  have hexp_third :
      CircleMethod.stdExp (1 / 3) + CircleMethod.stdExp (-(1 / 3)) = -1 := by
    rw [stdExp_add_stdExp_neg, cosUnit_one_div_three]
    push_cast
    ring
  rw [h0, hhalf, hthird, hmthird, CircleMethod.stdExp_zero, hexp_half, add_assoc, hexp_third]
  ring

end Papers.arxiv_2607_06098
