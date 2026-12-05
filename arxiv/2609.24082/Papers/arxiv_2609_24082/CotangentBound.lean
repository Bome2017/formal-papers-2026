module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikram Misra, Bidisha Roy, B. Sury, "On
   existence of generalised Lehmer numbers modulo primes", arXiv:2609.24082,
   https://arxiv.org/abs/2609.24082. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_24082/README.md.
-/

public import Papers.arxiv_2609_24082.Defs
public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Cotangent Bounds for Mixed Exponential Sums

Nearest-integer distance bounds (using canonical `Real.distInt`), geometric sine-ratio evaluation
of the mixed exponential sums $S_{q,m}(j)$, pointwise and summed cotangent estimates,
harmonic-logarithmic inequalities, and the resulting upper bounds on
$A_{q,m} = \sum_{j=1}^{p-1} |S_{q,m}(j)|$ for Bikram Misra, Bidisha Roy, and B. Sury, *On
existence of generalised Lehmer numbers modulo primes* (`arXiv:2609.24082`).

All proofs use standard Lean axioms.

## Main declarations

- Geometric sine-ratio identity and pointwise cotangent bound:
  `Papers.arxiv_2609_24082.lehmerMixedGaussSum_eq_exp_mul_sin_div_sin`,
  `Papers.arxiv_2609_24082.norm_lehmerMixedGaussSum_le_cos_add_sin_mul_cot`.
- Cotangent-distance inequalities (via canonical `Real.distInt`):
  `Papers.arxiv_2609_24082.abs_cot_pi_mul_eq_distInt`,
  `Papers.arxiv_2609_24082.abs_cot_pi_mul_le_inv_pi_mul_distInt`.
- Pairing, harmonic-logarithmic bounds, and counterexamples to the unshifted tail sum:
  `Papers.arxiv_2609_24082.inv_add_inv_sub_le_inv_add_inv_succ`,
  `Papers.arxiv_2609_24082.harmonicSum_add_tail_le_two_log`,
  `Papers.arxiv_2609_24082.harmonicSum_two_add_three_gt_two_log_five`,
  `Papers.arxiv_2609_24082.harmonicSum_three_add_four_gt_two_log_seven`.
- Full cotangent sum bound and upper bounds on $A_{q,m}$:
  `Papers.arxiv_2609_24082.sum_abs_cot_le`,
  `Papers.arxiv_2609_24082.lehmerMixedAbsSum_le_refined`,
  `Papers.arxiv_2609_24082.lehmerMixedAbsSum_le`,
  `Papers.arxiv_2609_24082.mul_three_add_two_div_pi_log_lt`,
  `Papers.arxiv_2609_24082.lehmerMixedAbsSum_lt_coarse`,
  `Papers.arxiv_2609_24082.lehmerMixedAbsSum_three_le`.

## Source correspondence

`main.tex`:
- Section 2, Lemma 2.2 (`\label{Aqm-bound}`, lines 375–541):
  - `\label{Sqm-cotangent-identity}`: `lehmerMixedGaussSum_eq_exp_mul_sin_div_sin`.
  - Pointwise bound (lines 424–434): `norm_lehmerMixedGaussSum_le_cos_add_sin_mul_cot`.
  - Nearest-integer distance and cotangent estimate (lines 436–449): `Real.distInt`,
    `abs_cot_pi_mul_eq_distInt`, `abs_cot_pi_mul_le_inv_pi_mul_distInt`.
  - Pairing and harmonic-logarithmic bound (lines 463–504):
    `inv_add_inv_sub_le_inv_add_inv_succ`, `harmonicSum_add_tail_le_two_log`, `sum_abs_cot_le`.
  - Main inequalities (`\label{Aqm-refined-bound}`, lines 381–398):
    `lehmerMixedAbsSum_le_refined`, `lehmerMixedAbsSum_le`, `mul_three_add_two_div_pi_log_lt`,
    `lehmerMixedAbsSum_lt_coarse`.
- Section 2, Remark 2.1 (`\label{A_{3,m}}`, lines 543–564): `lehmerMixedAbsSum_three_le`.

## Formalization Notes

In the proof of Lemma 2.2 (lines 486–487 of `main.tex`), the shifted sum
$\sum_{k=1}^{N} \frac{1}{k+1} = \sum_{k=2}^{N+1} \frac{1}{k}$ is printed as
$\sum_{k=1}^{N+1} \frac{1}{k}$, for which $\sum_{k=1}^{N} \frac{1}{k} +
\sum_{k=1}^{N+1} \frac{1}{k} \le 2 \log(2N+1)$ fails at $N = 2$ ($p = 5$) and $N = 3$ ($p = 7$),
as proved in `harmonicSum_two_add_three_gt_two_log_five` and
`harmonicSum_three_add_four_gt_two_log_seven`. Using the actual shifted tail sum
`Finset.Icc 2 (N + 1)` (`harmonicSum_add_tail_le_two_log`), the inequality holds for every
$N \ge 1$ and the statement of Lemma 2.2 holds verbatim.
-/

public section

namespace Papers.arxiv_2609_24082

open Finset

/-! ### Private arithmetic helpers -/

private lemma distInt_eq_of_abs_le_half {x : ℝ} (hx : |x| ≤ 1 / 2) :
    Real.distInt x = |x| := by
  have hnonneg : ∀ {y : ℝ}, 0 ≤ y → y ≤ 1 / 2 → Real.distInt y = y := by
    intro y hy0 hy1
    rw [Real.distInt_def, abs_sub_round_eq_min]
    have hfl : ⌊y⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hy0, by linarith⟩
    have hfr : Int.fract y = y := by
      rw [Int.fract, hfl, Int.cast_zero, sub_zero]
    rw [hfr]
    exact min_eq_left (by linarith)
  rcases le_total 0 x with hx0 | hx0
  · rw [abs_of_nonneg hx0] at hx ⊢
    exact hnonneg hx0 hx
  · rw [abs_of_nonpos hx0] at hx ⊢
    rw [← Real.distInt_neg]
    exact hnonneg (by linarith) hx

private lemma not_int_sub_div_of_primes {p q m j : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hm1 : 1 ≤ m) (hmq : m ≤ q - 1) (hpq : p ≠ q) :
    ∀ k : ℤ, (m : ℝ) / q - (j : ℝ) / p ≠ (k : ℝ) := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  intro k hk
  have hreal : (m : ℝ) * (p : ℝ) - (j : ℝ) * (q : ℝ) = (k : ℝ) * (p : ℝ) * (q : ℝ) := by
    field_simp [hp0, hq0] at hk
    linarith
  have hint : ((m * p : ℕ) : ℤ) - ((j * q : ℕ) : ℤ) = k * (p : ℤ) * (q : ℤ) := by
    exact_mod_cast hreal
  have hqdvdZ : (q : ℤ) ∣ ((m * p : ℕ) : ℤ) := by
    refine ⟨k * (p : ℤ) + (j : ℤ), ?_⟩
    push_cast at hint ⊢
    linarith
  have hqdvd : q ∣ m * p := Int.natCast_dvd_natCast.mp hqdvdZ
  rcases hq.dvd_mul.mp hqdvd with hqm | hqp
  · exact Nat.not_dvd_of_pos_of_lt hm1 (by have := hq.two_le; omega) hqm
  · exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp).symm

private lemma distInt_sub_div_ne_zero {p q m j : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hm1 : 1 ≤ m) (hmq : m ≤ q - 1) (hpq : p ≠ q) :
    Real.distInt ((m : ℝ) / q - (j : ℝ) / p) ≠ 0 := by
  intro h
  rw [Real.distInt_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  exact not_int_sub_div_of_primes hm1 hmq hpq k hk

private lemma sin_pi_mul_ne_zero_of_not_int {α : ℝ} (hα : ∀ k : ℤ, α ≠ (k : ℝ)) :
    Real.sin (Real.pi * α) ≠ 0 := by
  intro hsin
  rw [Real.sin_eq_zero_iff] at hsin
  obtain ⟨k, hk⟩ := hsin
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  apply hα k
  have : Real.pi * α = Real.pi * (k : ℝ) := by linarith
  exact mul_left_cancel₀ hpi this

private lemma ne_of_modEq_of_bounds {p q h : ℕ} [Fact q.Prime]
    (hh1 : 1 ≤ h) (hhq : h ≤ q - 1) (hph : p ≡ h [MOD q]) : p ≠ q := by
  have hq : q.Prime := Fact.out
  have hq_ge : 2 ≤ q := hq.two_le
  intro hpq
  subst hpq
  rw [Nat.ModEq, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hph
  omega

private lemma pi_mul_div_mem_Ioo {q r : ℕ} [Fact q.Prime] (hr1 : 1 ≤ r) (hrq : r ≤ q - 1) :
    0 < Real.pi * (r : ℝ) / q ∧ Real.pi * (r : ℝ) / q < Real.pi := by
  have hq : q.Prime := Fact.out
  have hq_ge : 2 ≤ q := hq.two_le
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq.pos
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hr_lt : (r : ℝ) < q := Nat.cast_lt.mpr (by omega)
  constructor
  · positivity
  · rw [div_lt_iff₀ hq_pos]
    nlinarith [Real.pi_pos]

/-! ### Geometric sine-ratio identity and pointwise cotangent bound -/

/-- Geometric sine-ratio evaluation of the mixed exponential sum
$S_{q,m}(j) = e^{i p \pi (m/q - j/p)}
\frac{\sin((p - 1)\pi(m/q - j/p))}{\sin(\pi(m/q - j/p))}$. -/
theorem lehmerMixedGaussSum_eq_exp_mul_sin_div_sin {p q m j : ℕ}
    [Fact p.Prime] [Fact q.Prime] (hm1 : 1 ≤ m) (hmq : m ≤ q - 1) (hpq : p ≠ q) :
    lehmerMixedGaussSum p q m (j : ZMod p) =
      Complex.exp (Complex.I * (p : ℂ) * Real.pi * ((m : ℂ) / q - (j : ℂ) / p)) *
        ((Real.sin (((p - 1 : ℕ) : ℝ) * Real.pi * ((m : ℝ) / q - (j : ℝ) / p)) /
          Real.sin (Real.pi * ((m : ℝ) / q - (j : ℝ) / p)) : ℝ) : ℂ) := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hp1 : 1 ≤ p := hp.one_le
  set α : ℝ := (m : ℝ) / q - (j : ℝ) / p
  have hα_not_int : ∀ k : ℤ, α ≠ (k : ℝ) := not_int_sub_div_of_primes hm1 hmq hpq
  have hsin_ne : Real.sin (Real.pi * α) ≠ 0 := sin_pi_mul_ne_zero_of_not_int hα_not_int
  have hsinC_ne : (Real.sin (Real.pi * α) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_ne
  set z : ℂ := Complex.exp (Complex.I * Real.pi * (α : ℂ))
  set w : ℂ := Complex.exp (2 * Real.pi * Complex.I * (α : ℂ))
  have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
  have hw_eq : w = z ^ 2 := by
    dsimp only [w, z]
    rw [sq, ← Complex.exp_add]
    congr 1
    ring
  have hsum_w : lehmerMixedGaussSum p q m (j : ZMod p) = ∑ r ∈ Finset.Ico 1 p, w ^ r := by
    rw [lehmerMixedGaussSum_eq_sum_Ico]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [primRootUnity_pow_eq_exp]
    have hcast : -((j : ZMod p) * (r : ZMod p)) = Int.cast (-((j : ℤ) * (r : ℤ))) := by
      push_cast
      ring
    rw [hcast, ZMod.stdAddChar_coe, ← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1
    simp only [α]
    push_cast
    ring
  have hshift : (∑ r ∈ Finset.Ico 1 p, w ^ r) = w * ∑ k ∈ Finset.range (p - 1), w ^ k := by
    have hIco : Finset.Ico 1 p = Finset.Ico (0 + 1) ((p - 1) + 1) := by
      congr 1
      omega
    rw [hIco, ← Finset.sum_Ico_add' (fun r ↦ w ^ r) 0 (p - 1) 1, Nat.Ico_zero_eq_range,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ']
  have hw_ne : w ≠ 1 := by
    intro hw1
    have hsin0 : Complex.sin ((Real.pi * α : ℝ) : ℂ) = 0 := by
      rw [Complex.sin]
      have harg1 : ((Real.pi * α : ℝ) : ℂ) * Complex.I = Complex.I * Real.pi * (α : ℂ) := by
        push_cast; ring
      have harg2 : -((Real.pi * α : ℝ) : ℂ) * Complex.I =
          -(Complex.I * Real.pi * (α : ℂ)) := by
        push_cast; ring
      rw [harg1, harg2, Complex.exp_neg]
      have hmul : z * (z⁻¹ - z) = 1 - w := by
        rw [mul_sub, mul_inv_cancel₀ hz_ne, ← sq, hw_eq]
      have hdiff : z⁻¹ - z = 0 := by
        have : z * (z⁻¹ - z) = 0 := by rw [hmul, hw1, sub_self]
        exact (mul_eq_zero.mp this).resolve_left hz_ne
      rw [hdiff, zero_mul, zero_div]
    rw [← Complex.ofReal_sin] at hsin0
    exact hsinC_ne hsin0
  have hgeom : (∑ k ∈ Finset.range (p - 1), w ^ k) = (w ^ (p - 1) - 1) / (w - 1) :=
    geom_sum_eq hw_ne (p - 1)
  have hsin_aux : ∀ n : ℕ,
      (Real.sin ((n : ℝ) * Real.pi * α) : ℂ) =
        (z ^ n - (z ^ n)⁻¹) / (2 * Complex.I) := by
    intro n
    rw [Complex.ofReal_sin, Complex.sin]
    have hpos : (((n : ℝ) * Real.pi * α : ℝ) : ℂ) * Complex.I =
        (n : ℂ) * (Complex.I * Real.pi * (α : ℂ)) := by
      push_cast; ring
    have hneg : -(((n : ℝ) * Real.pi * α : ℝ) : ℂ) * Complex.I =
        -((n : ℂ) * (Complex.I * Real.pi * (α : ℂ))) := by
      push_cast; ring
    rw [hpos, hneg, Complex.exp_neg, Complex.exp_nat_mul]
    have h2I : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
    field_simp [h2I]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hsin_one : (Real.sin (Real.pi * α) : ℂ) = (z - z⁻¹) / (2 * Complex.I) := by
    simpa only [Nat.cast_one, one_mul, pow_one] using hsin_aux 1
  have hsin_pred :
      (Real.sin (((p - 1 : ℕ) : ℝ) * Real.pi * α) : ℂ) =
        (z ^ (p - 1) - (z ^ (p - 1))⁻¹) / (2 * Complex.I) :=
    hsin_aux (p - 1)
  have hexp_p : Complex.exp (Complex.I * (p : ℂ) * Real.pi * ((m : ℂ) / q - (j : ℂ) / p)) =
      z ^ p := by
    rw [← Complex.exp_nat_mul]
    congr 1
    simp only [α]
    push_cast
    ring
  rw [hsum_w, hshift, hgeom, hexp_p, Complex.ofReal_div, hsin_pred, hsin_one]
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
  have hzp1_ne : z ^ (p - 1) ≠ 0 := pow_ne_zero _ hz_ne
  have hzw1 : w - 1 = z * (z - z⁻¹) := by
    rw [hw_eq, mul_sub, ← sq, mul_inv_cancel₀ hz_ne]
  have hzwp : w ^ (p - 1) - 1 = z ^ (p - 1) * (z ^ (p - 1) - (z ^ (p - 1))⁻¹) := by
    rw [hw_eq, ← pow_mul, mul_comm 2 (p - 1), pow_mul, sq, mul_sub, mul_inv_cancel₀ hzp1_ne]
  have hsub_ne : z - z⁻¹ ≠ 0 := by
    intro h0
    apply hw_ne
    have : w - 1 = 0 := by rw [hzw1, h0, mul_zero]
    exact sub_eq_zero.mp this
  have hzp_split : z ^ p = z * z ^ (p - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hp1]
  rw [hzw1, hzwp, hw_eq, hzp_split]
  field_simp [hz_ne, hzp1_ne, h2I, hsub_ne]

/-- Pointwise cotangent bound for the mixed exponential sum:
$|S_{q,m}(j)| \le |\cos(\pi r / q)| + \sin(\pi r / q) |\cot(\pi (m / q - j / p))|$. -/
theorem norm_lehmerMixedGaussSum_le_cos_add_sin_mul_cot {p q m h r j : ℕ}
    [Fact p.Prime] [Fact q.Prime] (hm1 : 1 ≤ m) (hmq : m ≤ q - 1)
    (hh1 : 1 ≤ h) (hhq : h ≤ q - 1) (hr1 : 1 ≤ r) (hrq : r ≤ q - 1)
    (hph : p ≡ h [MOD q]) (hrmh : r ≡ m * h [MOD q]) :
    ‖lehmerMixedGaussSum p q m (j : ZMod p)‖ ≤
      |Real.cos (Real.pi * (r : ℝ) / q)| +
        Real.sin (Real.pi * (r : ℝ) / q) *
          |Real.cot (Real.pi * ((m : ℝ) / q - (j : ℝ) / p))| := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hpq : p ≠ q := ne_of_modEq_of_bounds hh1 hhq hph
  have hp1 : 1 ≤ p := hp.one_le
  set α : ℝ := (m : ℝ) / q - (j : ℝ) / p
  have hsin_ne : Real.sin (Real.pi * α) ≠ 0 :=
    sin_pi_mul_ne_zero_of_not_int (not_int_sub_div_of_primes hm1 hmq hpq)
  rw [lehmerMixedGaussSum_eq_exp_mul_sin_div_sin hm1 hmq hpq, norm_mul]
  have hnorm_exp :
      ‖Complex.exp (Complex.I * (p : ℂ) * Real.pi * ((m : ℂ) / q - (j : ℂ) / p))‖ = 1 := by
    have hre : Complex.I * (p : ℂ) * Real.pi * ((m : ℂ) / q - (j : ℂ) / p) =
        (((p : ℝ) * Real.pi * α : ℝ) : ℂ) * Complex.I := by
      simp only [α]
      push_cast
      ring
    rw [hre, Complex.norm_exp_ofReal_mul_I]
  rw [hnorm_exp, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hangle : ((p - 1 : ℕ) : ℝ) * Real.pi * α = (p : ℝ) * Real.pi * α - Real.pi * α := by
    rw [Nat.cast_sub hp1, Nat.cast_one]
    ring
  have hratio :
      Real.sin (((p - 1 : ℕ) : ℝ) * Real.pi * α) / Real.sin (Real.pi * α) =
        Real.sin ((p : ℝ) * Real.pi * α) * Real.cot (Real.pi * α) -
          Real.cos ((p : ℝ) * Real.pi * α) := by
    rw [hangle, Real.sin_sub, Real.cot_eq_cos_div_sin]
    field_simp [hsin_ne]
  have hpm_mod : p * m ≡ r [MOD q] := by
    have h1 : p * m ≡ h * m [MOD q] := hph.mul_right m
    rw [mul_comm h m] at h1
    exact h1.trans hrmh.symm
  have hpm_rem : (p * m) % q = r := by
    have hr_lt : r < q := by have := hq.two_le; omega
    rw [Nat.ModEq, Nat.mod_eq_of_lt hr_lt] at hpm_mod
    exact hpm_mod
  set a : ℕ := (p * m) / q
  have hpm_eq : p * m = a * q + r := by
    have hdiv := Nat.div_add_mod (p * m) q
    rw [hpm_rem] at hdiv
    simpa [a, mul_comm] using hdiv.symm
  have hpα_shift :
      (p : ℝ) * Real.pi * α =
        Real.pi * (r : ℝ) / q + (Int.cast ((a : ℤ) - (j : ℤ)) : ℝ) * Real.pi := by
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
    have hpmR : (p : ℝ) * (m : ℝ) = (a : ℝ) * (q : ℝ) + (r : ℝ) := by
      exact_mod_cast hpm_eq
    simp only [α]
    push_cast
    field_simp [hp0, hq0]
    nlinarith [hpmR]
  have habs_sin : |Real.sin ((p : ℝ) * Real.pi * α)| = Real.sin (Real.pi * (r : ℝ) / q) := by
    rw [hpα_shift, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow,
      one_mul]
    have hmem := pi_mul_div_mem_Ioo hr1 hrq
    exact abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hmem.1 hmem.2)
  have habs_cos : |Real.cos ((p : ℝ) * Real.pi * α)| = |Real.cos (Real.pi * (r : ℝ) / q)| := by
    rw [hpα_shift, Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow,
      one_mul]
  rw [hratio]
  calc
    |Real.sin ((p : ℝ) * Real.pi * α) * Real.cot (Real.pi * α) -
        Real.cos ((p : ℝ) * Real.pi * α)|
        ≤ |Real.sin ((p : ℝ) * Real.pi * α) * Real.cot (Real.pi * α)| +
          |Real.cos ((p : ℝ) * Real.pi * α)| := abs_sub _ _
    _ = |Real.sin ((p : ℝ) * Real.pi * α)| * |Real.cot (Real.pi * α)| +
          |Real.cos ((p : ℝ) * Real.pi * α)| := by rw [abs_mul]
    _ = |Real.cos (Real.pi * (r : ℝ) / q)| +
          Real.sin (Real.pi * (r : ℝ) / q) * |Real.cot (Real.pi * α)| := by
      rw [habs_sin, habs_cos, add_comm]

/-! ### Cotangent-distance inequalities -/

private lemma cot_add_int_mul_pi (y : ℝ) (k : ℤ) :
    Real.cot (y + (k : ℝ) * Real.pi) = Real.cot y := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_add_int_mul_pi,
    Real.sin_add_int_mul_pi]
  have hne : ((-1 : ℝ) ^ k) ≠ 0 := zpow_ne_zero k (by norm_num)
  exact mul_div_mul_left _ _ hne

/-- Symmetry and periodicity reduction $|\cot(\pi x)| = |\cot(\pi \|x\|)|$. -/
theorem abs_cot_pi_mul_eq_distInt (x : ℝ) :
    |Real.cot (Real.pi * x)| = |Real.cot (Real.pi * Real.distInt x)| := by
  set y : ℝ := x - (round x : ℝ)
  have hshift : Real.pi * x = Real.pi * y + (round x : ℝ) * Real.pi := by
    simp only [y]; ring
  rw [hshift, cot_add_int_mul_pi, Real.distInt_def]
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy]
  · rw [abs_of_nonpos hy, mul_neg, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin,
      Real.cos_neg, Real.sin_neg, div_neg, abs_neg]

private lemma mul_cos_le_sin_of_mem_Icc {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ Real.pi / 2) :
    u * Real.cos u ≤ Real.sin u := by
  let f : ℝ → ℝ := fun t ↦ Real.sin t - t * Real.cos t
  have hderiv : ∀ t : ℝ, HasDerivAt f (t * Real.sin t) t := by
    intro t
    have h1 := Real.hasDerivAt_sin t
    have h2 := (hasDerivAt_id t).mul (Real.hasDerivAt_cos t)
    have h3 : HasDerivAt f (Real.cos t - (1 * Real.cos t + t * -Real.sin t)) t := h1.sub h2
    rwa [show Real.cos t - (1 * Real.cos t + t * -Real.sin t) = t * Real.sin t by ring] at h3
  have hmono : MonotoneOn f (Set.Icc 0 (Real.pi / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2)) ?_ ?_ ?_
    · exact (continuous_iff_continuousAt.mpr fun t ↦ (hderiv t).continuousAt).continuousOn
    · exact fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hderiv t).deriv]
      have hsin : 0 ≤ Real.sin t :=
        Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt ht.1) (by linarith [ht.2, Real.pi_pos])
      exact mul_nonneg (le_of_lt ht.1) hsin
  have hle : f 0 ≤ f u := hmono ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hu0, hu1⟩ hu0
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at hle
  linarith [hle]

/-- Elementary upper bound $|\cot(\pi x)| \le \frac{1}{\pi \|x\|}$ whenever $\|x\| \ne 0$. -/
theorem abs_cot_pi_mul_le_inv_pi_mul_distInt {x : ℝ} (hx : Real.distInt x ≠ 0) :
    |Real.cot (Real.pi * x)| ≤ 1 / (Real.pi * Real.distInt x) := by
  rw [abs_cot_pi_mul_eq_distInt]
  set u : ℝ := Real.pi * Real.distInt x
  have hd_pos : 0 < Real.distInt x := lt_of_le_of_ne (Real.distInt_nonneg x) hx.symm
  have hd_le : Real.distInt x ≤ 1 / 2 := Real.distInt_le_half x
  have hu_pos : 0 < u := mul_pos Real.pi_pos hd_pos
  have hu_le : u ≤ Real.pi / 2 := by
    simp only [u]
    nlinarith [Real.pi_pos, hd_le]
  have hsin_pos : 0 < Real.sin u :=
    Real.sin_pos_of_pos_of_lt_pi hu_pos (by linarith [Real.pi_pos])
  have hcos_nonneg : 0 ≤ Real.cos u :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hu_le⟩
  have hcot_nonneg : 0 ≤ Real.cot u := by
    rw [Real.cot_eq_cos_div_sin]
    exact div_nonneg hcos_nonneg (le_of_lt hsin_pos)
  rw [abs_of_nonneg hcot_nonneg, Real.cot_eq_cos_div_sin, div_le_div_iff₀ hsin_pos hu_pos,
    one_mul, mul_comm]
  exact mul_cos_le_sin_of_mem_Icc (le_of_lt hu_pos) hu_le

/-! ### Pairing, harmonic-logarithmic bounds, and counterexamples -/

/-- Pairing inequality $\frac{1}{k+\theta} + \frac{1}{k+1-\theta} \le \frac{1}{k} +
\frac{1}{k+1}$ for $0 < \theta < 1$ and $k \ge 1$. -/
theorem inv_add_inv_sub_le_inv_add_inv_succ {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {k : ℕ} (hk : 1 ≤ k) :
    1 / ((k : ℝ) + θ) + 1 / ((k : ℝ) + 1 - θ) ≤ 1 / (k : ℝ) + 1 / ((k : ℝ) + 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hkt_pos : (0 : ℝ) < (k : ℝ) + θ := by linarith
  have hkt'_pos : (0 : ℝ) < (k : ℝ) + 1 - θ := by linarith
  rw [one_div_add_one_div (ne_of_gt hkt_pos) (ne_of_gt hkt'_pos),
    one_div_add_one_div (ne_of_gt hk_pos) (ne_of_gt hk1_pos)]
  have hnum1 : ((k : ℝ) + θ) + ((k : ℝ) + 1 - θ) = 2 * (k : ℝ) + 1 := by ring
  have hnum2 : (k : ℝ) + ((k : ℝ) + 1) = 2 * (k : ℝ) + 1 := by ring
  rw [hnum1, hnum2]
  refine div_le_div_of_nonneg_left (by linarith) (mul_pos hk_pos hk1_pos) ?_
  nlinarith

/-- Shifted harmonic-sum upper bound
$\sum_{k=1}^{N} \frac{1}{k} + \sum_{k=2}^{N+1} \frac{1}{k} \le 2 \log(2 N + 1)$ for all
$N \ge 1$. -/
theorem harmonicSum_add_tail_le_two_log {N : ℕ} (hN : 1 ≤ N) :
    (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / k) + (∑ k ∈ Finset.Icc 2 (N + 1), (1 : ℝ) / k) ≤
      2 * Real.log (2 * N + 1) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp only [Nat.reduceAdd, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Nat.cast_ofNat]
    have h32 : (1 : ℝ) / 3 ≤ Real.log ((3 : ℝ) / 2) := by
      have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
      linarith
    have h43 : (1 : ℝ) / 4 ≤ Real.log ((4 : ℝ) / 3) := by
      have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)
      linarith
    have hlog3 : Real.log (3 : ℝ) =
        Real.log ((3 : ℝ) / 2) + Real.log ((4 : ℝ) / 3) + Real.log ((3 : ℝ) / 2) := by
      rw [← Real.log_mul (by norm_num) (by norm_num),
        ← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    have h21 : (2 : ℝ) * 1 + 1 = 3 := by norm_num
    rw [h21, hlog3]
    linarith
  | succ n hn ih =>
    have hsum1 :
        (∑ k ∈ Finset.Icc 1 (n + 1), (1 : ℝ) / k) =
          (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k) + (1 : ℝ) / (n + 1 : ℕ) := by
      rw [Finset.sum_Icc_succ_top (by omega)]
    have hsum2 :
        (∑ k ∈ Finset.Icc 2 (n + 1 + 1), (1 : ℝ) / k) =
          (∑ k ∈ Finset.Icc 2 (n + 1), (1 : ℝ) / k) + (1 : ℝ) / (n + 2 : ℕ) := by
      rw [Finset.sum_Icc_succ_top (by omega)]
    rw [hsum1, hsum2]
    have ha_pos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
    have hb_pos : (0 : ℝ) < 2 * (n : ℝ) + 2 := by positivity
    have hc_pos : (0 : ℝ) < 2 * (n : ℝ) + 3 := by positivity
    have hstep1 : 1 / (2 * (n : ℝ) + 2) ≤ Real.log ((2 * (n : ℝ) + 2) / (2 * (n : ℝ) + 1)) := by
      have h := Real.one_sub_inv_le_log_of_pos (div_pos hb_pos ha_pos)
      have heq : 1 - ((2 * (n : ℝ) + 2) / (2 * (n : ℝ) + 1))⁻¹ = 1 / (2 * (n : ℝ) + 2) := by
        field_simp [ne_of_gt ha_pos, ne_of_gt hb_pos]
        ring
      linarith
    have hstep2 : 1 / (2 * (n : ℝ) + 3) ≤ Real.log ((2 * (n : ℝ) + 3) / (2 * (n : ℝ) + 2)) := by
      have h := Real.one_sub_inv_le_log_of_pos (div_pos hc_pos hb_pos)
      have heq : 1 - ((2 * (n : ℝ) + 3) / (2 * (n : ℝ) + 2))⁻¹ = 1 / (2 * (n : ℝ) + 3) := by
        field_simp [ne_of_gt hb_pos, ne_of_gt hc_pos]
        ring
      linarith
    have hlog_split :
        Real.log (2 * ((n + 1 : ℕ) : ℝ) + 1) - Real.log (2 * (n : ℝ) + 1) =
          Real.log ((2 * (n : ℝ) + 2) / (2 * (n : ℝ) + 1)) +
            Real.log ((2 * (n : ℝ) + 3) / (2 * (n : ℝ) + 2)) := by
      rw [Nat.cast_add, Nat.cast_one,
        show 2 * ((n : ℝ) + 1) + 1 = 2 * (n : ℝ) + 3 by ring,
        ← Real.log_div (ne_of_gt hc_pos) (ne_of_gt ha_pos),
        ← Real.log_mul (ne_of_gt (div_pos hb_pos ha_pos)) (ne_of_gt (div_pos hc_pos hb_pos))]
      congr 1
      field_simp [ne_of_gt ha_pos, ne_of_gt hb_pos]
    have hterm1 : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) = 2 * (1 / (2 * (n : ℝ) + 2)) := by
      push_cast
      field_simp [ne_of_gt hb_pos]
    have hterm2 : (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ≤ 2 * (1 / (2 * (n : ℝ) + 3)) := by
      push_cast
      have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      rw [mul_one_div, div_le_div_iff₀ hn2_pos hc_pos]
      linarith
    linarith

/-- Counterexample at $N = 2$ ($p = 5$) to the unshifted tail inequality
$\sum_{k=1}^{N} \frac{1}{k} + \sum_{k=1}^{N+1} \frac{1}{k} \le 2 \log(2N+1)$. -/
theorem harmonicSum_two_add_three_gt_two_log_five :
    2 * Real.log 5 <
      (∑ k ∈ Finset.Icc (1 : ℕ) 2, (1 : ℝ) / (k : ℝ)) +
        (∑ k ∈ Finset.Icc (1 : ℕ) 3, (1 : ℝ) / (k : ℝ)) := by
  have hsum :
      (∑ k ∈ Finset.Icc (1 : ℕ) 2, (1 : ℝ) / (k : ℝ)) +
        (∑ k ∈ Finset.Icc (1 : ℕ) 3, (1 : ℝ) / (k : ℝ)) = 10 / 3 := by
    norm_num [Finset.sum_Icc_succ_top]
  rw [hsum]
  have hlog5 : Real.log 5 < 5 / 3 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he5 : (2.7 : ℝ) ^ 5 < Real.exp 5 := by
      have hpow := pow_lt_pow_left₀ he (by norm_num) (show 5 ≠ 0 by omega)
      rw [← Real.exp_nat_mul] at hpow
      simpa using hpow
    have h125 : (5 : ℝ) ^ 3 < (Real.exp ((5 : ℝ) / 3)) ^ 3 := by
      rw [← Real.exp_nat_mul]
      have harg : (3 : ℕ) * ((5 : ℝ) / 3) = 5 := by norm_num
      rw [harg]
      exact lt_trans (by norm_num) he5
    by_contra hle
    push Not at hle
    have hpow := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hle 3
    linarith
  linarith

/-- Counterexample at $N = 3$ ($p = 7$) to the unshifted tail inequality
$\sum_{k=1}^{N} \frac{1}{k} + \sum_{k=1}^{N+1} \frac{1}{k} \le 2 \log(2N+1)$. -/
theorem harmonicSum_three_add_four_gt_two_log_seven :
    2 * Real.log 7 <
      (∑ k ∈ Finset.Icc (1 : ℕ) 3, (1 : ℝ) / (k : ℝ)) +
        (∑ k ∈ Finset.Icc (1 : ℕ) 4, (1 : ℝ) / (k : ℝ)) := by
  have hsum :
      (∑ k ∈ Finset.Icc (1 : ℕ) 3, (1 : ℝ) / (k : ℝ)) +
        (∑ k ∈ Finset.Icc (1 : ℕ) 4, (1 : ℝ) / (k : ℝ)) = 47 / 12 := by
    norm_num [Finset.sum_Icc_succ_top]
  rw [hsum]
  have hlog7 : Real.log 7 < 47 / 24 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he2 : (2.718 : ℝ) ^ 2 < Real.exp 2 := by
      have hpow := pow_lt_pow_left₀ he (by norm_num) (show 2 ≠ 0 by omega)
      rw [← Real.exp_nat_mul] at hpow
      simpa using hpow
    have hneg : (23 : ℝ) / 24 ≤ Real.exp (-(1 : ℝ) / 24) := by
      have h := Real.add_one_le_exp (-(1 : ℝ) / 24)
      linarith
    have hsplit : Real.exp ((47 : ℝ) / 24) = Real.exp 2 * Real.exp (-(1 : ℝ) / 24) := by
      rw [← Real.exp_add]
      congr 1
      norm_num
    rw [hsplit]
    have hprod : (2.718 : ℝ) ^ 2 * ((23 : ℝ) / 24) < Real.exp 2 * Real.exp (-(1 : ℝ) / 24) :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_right he2 (by norm_num))
        (mul_le_mul_of_nonneg_left hneg (le_of_lt (Real.exp_pos 2)))
    have hnum : (7 : ℝ) < (2.718 : ℝ) ^ 2 * ((23 : ℝ) / 24) := by norm_num
    linarith
  linarith

/-! ### Full cotangent sum bound and upper bounds on `lehmerMixedAbsSum` -/

private lemma sum_Icc_inv_distInt_le {N : ℕ} (hN : 1 ≤ N) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    (∑ t ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        1 / ((2 * N + 1 : ℝ) * Real.distInt (((t : ℝ) + θ) / (2 * N + 1 : ℝ)))) ≤
      1 / θ + 1 / (1 - θ) +
        ∑ k ∈ Finset.Icc 1 N, (1 / ((k : ℝ) + θ) + 1 / ((k : ℝ) + 1 - θ)) := by
  set p : ℝ := 2 * (N : ℝ) + 1
  have hp_pos : 0 < p := by positivity
  have hmid : ∀ t : ℤ, -(N : ℤ) ≤ t → t ≤ (N : ℤ) - 1 →
      p * Real.distInt (((t : ℝ) + θ) / p) = |(t : ℝ) + θ| := by
    intro t ht1 ht2
    have ht1R : -(N : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
    have ht2R : (t : ℝ) ≤ (N : ℝ) - 1 := by exact_mod_cast ht2
    have habs : |((t : ℝ) + θ) / p| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hp_pos, div_le_iff₀ hp_pos, abs_le]
      constructor <;> linarith
    rw [distInt_eq_of_abs_le_half habs, abs_div, abs_of_pos hp_pos,
      mul_div_cancel₀ _ (ne_of_gt hp_pos)]
  have htop :
      1 / (p * Real.distInt (((N : ℝ) + θ) / p)) ≤
        1 / ((N : ℝ) + θ) + 1 / ((N : ℝ) + 1 - θ) := by
    have hNt_pos : 0 < (N : ℝ) + θ := by positivity
    have hNt'_pos : 0 < (N : ℝ) + 1 - θ := by linarith
    rcases le_or_gt θ (1 / 2) with hθle | hθgt
    · have habs : |((N : ℝ) + θ) / p| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos hp_pos, div_le_iff₀ hp_pos, abs_of_pos hNt_pos]
        linarith
      rw [distInt_eq_of_abs_le_half habs, abs_div, abs_of_pos hp_pos,
        abs_of_pos hNt_pos, mul_div_cancel₀ _ (ne_of_gt hp_pos)]
      have : 0 ≤ 1 / ((N : ℝ) + 1 - θ) := le_of_lt (one_div_pos.mpr hNt'_pos)
      linarith
    · have hshift :
          Real.distInt (((N : ℝ) + θ) / p) = Real.distInt (-((N : ℝ) + 1 - θ) / p) := by
        have heq : ((N : ℝ) + θ) / p + (-1 : ℤ) = -((N : ℝ) + 1 - θ) / p := by
          push_cast
          field_simp [ne_of_gt hp_pos]
          simp only [p]
          ring
        rw [← heq, Real.distInt_add_intCast]
      have habs : |-((N : ℝ) + 1 - θ) / p| ≤ 1 / 2 := by
        rw [abs_div, abs_neg, abs_of_pos hp_pos, abs_of_pos hNt'_pos, div_le_iff₀ hp_pos]
        linarith
      rw [hshift, distInt_eq_of_abs_le_half habs, abs_div, abs_neg, abs_of_pos hp_pos,
        abs_of_pos hNt'_pos, mul_div_cancel₀ _ (ne_of_gt hp_pos)]
      have : 0 ≤ 1 / ((N : ℝ) + θ) := le_of_lt (one_div_pos.mpr hNt_pos)
      linarith
  let g : ℤ → ℝ := fun t ↦ 1 / (p * Real.distInt (((t : ℝ) + θ) / p))
  have hsplit_main :
      (∑ t ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g t) =
        (∑ t ∈ Finset.Icc (-(N : ℤ)) (-1 : ℤ), g t) +
          (∑ t ∈ Finset.Icc (0 : ℤ) (N : ℤ), g t) := by
    rw [← Finset.sum_union]
    · congr 1
      ext t
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    · rw [Finset.disjoint_left]
      intro t ht1 ht2
      simp only [Finset.mem_Icc] at ht1 ht2
      omega
  have hpos_split :
      (∑ t ∈ Finset.Icc (0 : ℤ) (N : ℤ), g t) =
        g 0 + (∑ k ∈ Finset.Icc 1 (N - 1), g (k : ℤ)) + g (N : ℤ) := by
    have htop' :
        (∑ t ∈ Finset.Icc (0 : ℤ) (N : ℤ), g t) =
          (∑ t ∈ Finset.Icc (0 : ℤ) ((N : ℤ) - 1), g t) + g (N : ℤ) := by
      rw [← Finset.sum_singleton g (N : ℤ), ← Finset.sum_union]
      · congr 1
        ext t
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
        omega
      · simp only [Finset.disjoint_singleton_right, Finset.mem_Icc]
        omega
    have hbot' :
        (∑ t ∈ Finset.Icc (0 : ℤ) ((N : ℤ) - 1), g t) =
          g 0 + ∑ t ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1), g t := by
      rw [← Finset.sum_singleton g (0 : ℤ), ← Finset.sum_union]
      · congr 1
        ext t
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
        omega
      · simp only [Finset.disjoint_singleton_left, Finset.mem_Icc]
        omega
    have hnat :
        (∑ t ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1), g t) =
          ∑ k ∈ Finset.Icc 1 (N - 1), g (k : ℤ) := by
      refine Finset.sum_bij (fun t _ ↦ t.toNat) ?_ ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_Icc] at ht ⊢
        omega
      · intro t₁ ht₁ t₂ ht₂ heq
        simp only [Finset.mem_Icc] at ht₁ ht₂
        omega
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        exact ⟨(k : ℤ), Finset.mem_Icc.mpr (by omega), Int.toNat_natCast k⟩
      · intro t ht
        simp only [Finset.mem_Icc] at ht
        rw [Int.toNat_of_nonneg (by omega)]
    rw [htop', hbot', hnat]
  have hneg_split :
      (∑ t ∈ Finset.Icc (-(N : ℤ)) (-1 : ℤ), g t) =
        g (-1 : ℤ) + ∑ k ∈ Finset.Icc 1 (N - 1), g (-((k + 1 : ℕ) : ℤ)) := by
    have hbot :
        (∑ t ∈ Finset.Icc (-(N : ℤ)) (-1 : ℤ), g t) =
          g (-1 : ℤ) + ∑ t ∈ Finset.Icc (-(N : ℤ)) (-2 : ℤ), g t := by
      rw [add_comm, ← Finset.sum_singleton g (-1 : ℤ), ← Finset.sum_union]
      · congr 1
        ext t
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
        omega
      · simp only [Finset.disjoint_singleton_right, Finset.mem_Icc]
        omega
    have hnat :
        (∑ t ∈ Finset.Icc (-(N : ℤ)) (-2 : ℤ), g t) =
          ∑ k ∈ Finset.Icc 1 (N - 1), g (-((k + 1 : ℕ) : ℤ)) := by
      refine Finset.sum_bij (fun t _ ↦ (-t - 1).toNat) ?_ ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_Icc] at ht ⊢
        omega
      · intro t₁ ht₁ t₂ ht₂ heq
        simp only [Finset.mem_Icc] at ht₁ ht₂
        omega
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        refine ⟨-((k + 1 : ℕ) : ℤ), Finset.mem_Icc.mpr (by omega), ?_⟩
        omega
      · intro t ht
        simp only [Finset.mem_Icc] at ht
        congr 1
        omega
    rw [hbot, hnat]
  have hg0 : g 0 = 1 / θ := by
    have h0 := hmid 0 (by omega) (by omega)
    simp only [Int.cast_zero, zero_add, abs_of_pos hθ0] at h0
    simp only [g, Int.cast_zero, zero_add, h0]
  have hgm1 : g (-1 : ℤ) = 1 / (1 - θ) := by
    simp only [g]
    rw [hmid (-1) (by omega) (by omega), Int.cast_neg, Int.cast_one,
      abs_of_neg (by linarith)]
    ring_nf
  have hgk : ∀ k ∈ Finset.Icc 1 (N - 1), g (k : ℤ) = 1 / ((k : ℝ) + θ) := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    simp only [g]
    rw [hmid (k : ℤ) (by omega) (by omega), Int.cast_natCast, abs_of_pos (by positivity)]
  have hgk' : ∀ k ∈ Finset.Icc 1 (N - 1), g (-((k + 1 : ℕ) : ℤ)) = 1 / ((k : ℝ) + 1 - θ) := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    simp only [g]
    rw [hmid (-((k + 1 : ℕ) : ℤ)) (by omega) (by omega)]
    push_cast
    rw [abs_of_neg (by linarith)]
    ring_nf
  have hrhs_split :
      (∑ k ∈ Finset.Icc 1 N, (1 / ((k : ℝ) + θ) + 1 / ((k : ℝ) + 1 - θ))) =
        (∑ k ∈ Finset.Icc 1 (N - 1), (1 / ((k : ℝ) + θ) + 1 / ((k : ℝ) + 1 - θ))) +
          (1 / ((N : ℝ) + θ) + 1 / ((N : ℝ) + 1 - θ)) := by
    have hsucc : N - 1 + 1 = N := Nat.sub_add_cancel hN
    conv_lhs => rw [← hsucc]
    rw [Finset.sum_Icc_succ_top (by omega), hsucc]
  change (∑ t ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g t) ≤ _
  rw [hsplit_main, hpos_split, hneg_split, hg0, hgm1,
    Finset.sum_congr rfl hgk, Finset.sum_congr rfl hgk', hrhs_split, Finset.sum_add_distrib]
  have htop_g : g (N : ℤ) ≤ 1 / ((N : ℝ) + θ) + 1 / ((N : ℝ) + 1 - θ) := by
    simpa [g] using htop
  linarith [htop_g]

/-- Full cotangent sum bound over all residues modulo an odd prime $p$:
$\sum_{j=0}^{p-1} |\cot(\pi (m / q - j / p))| \le \frac{p}{\pi}
\left(\frac{q}{r} + \frac{q}{q - r} + 2 \log p\right)$. -/
theorem sum_abs_cot_le {p q m h r : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp_odd : Odd p) (hm1 : 1 ≤ m) (hmq : m ≤ q - 1)
    (hh1 : 1 ≤ h) (hhq : h ≤ q - 1) (hr1 : 1 ≤ r) (hrq : r ≤ q - 1)
    (hph : p ≡ h [MOD q]) (hrmh : r ≡ m * h [MOD q]) :
    ∑ j ∈ Finset.range p, |Real.cot (Real.pi * ((m : ℝ) / q - (j : ℝ) / p))| ≤
      (p : ℝ) / Real.pi * ((q : ℝ) / r + (q : ℝ) / ((q : ℝ) - r) + 2 * Real.log p) := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hpq : p ≠ q := ne_of_modEq_of_bounds hh1 hhq hph
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq.pos
  obtain ⟨N, hN_eq⟩ := hp_odd
  have hN1 : 1 ≤ N := by
    have := hp.two_le
    omega
  have hpm_mod : p * m ≡ r [MOD q] := by
    have h1 : p * m ≡ h * m [MOD q] := hph.mul_right m
    rw [mul_comm h m] at h1
    exact h1.trans hrmh.symm
  have hpm_rem : (p * m) % q = r := by
    have hr_lt : r < q := by have := hq.two_le; omega
    rw [Nat.ModEq, Nat.mod_eq_of_lt hr_lt] at hpm_mod
    exact hpm_mod
  set a : ℕ := (p * m) / q
  have hpm_eq : p * m = a * q + r := by
    have hdiv := Nat.div_add_mod (p * m) q
    rw [hpm_rem] at hdiv
    simpa [a, mul_comm] using hdiv.symm
  set θ : ℝ := (r : ℝ) / q
  have hθ0 : 0 < θ := div_pos (Nat.cast_pos.mpr (by omega)) hq_pos
  have hθ1 : θ < 1 := by
    rw [div_lt_one hq_pos]
    exact Nat.cast_lt.mpr (by have := hq.two_le; omega)
  have hStep1 :
      (∑ j ∈ Finset.range p, |Real.cot (Real.pi * ((m : ℝ) / q - (j : ℝ) / p))|) ≤
        (p : ℝ) / Real.pi *
          ∑ j ∈ Finset.range p,
            1 / ((p : ℝ) * Real.distInt ((m : ℝ) / q - (j : ℝ) / p)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hd_ne : Real.distInt ((m : ℝ) / q - (j : ℝ) / p) ≠ 0 :=
      distInt_sub_div_ne_zero hm1 hmq hpq
    have hcot := abs_cot_pi_mul_le_inv_pi_mul_distInt hd_ne
    have heq :
        (p : ℝ) / Real.pi * (1 / ((p : ℝ) * Real.distInt ((m : ℝ) / q - (j : ℝ) / p))) =
          1 / (Real.pi * Real.distInt ((m : ℝ) / q - (j : ℝ) / p)) := by
      field_simp [ne_of_gt hp_pos, Real.pi_ne_zero, hd_ne]
    rw [heq]
    exact hcot
  have hbij :
      (∑ j ∈ Finset.range p,
          1 / ((p : ℝ) * Real.distInt ((m : ℝ) / q - (j : ℝ) / p))) =
        ∑ t ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          1 / ((p : ℝ) * Real.distInt (((t : ℝ) + θ) / (p : ℝ))) := by
    symm
    let φ : ℤ → ℕ := fun t ↦ (((a : ℤ) - t) % (p : ℤ)).toNat
    have hmaps : Set.MapsTo φ (Finset.Icc (-(N : ℤ)) (N : ℤ)) (Finset.range p) := by
      intro t _
      simp only [Finset.mem_coe, Finset.mem_range, φ]
      have hlt := Int.emod_lt_of_pos ((a : ℤ) - t) (Int.natCast_pos.mpr hp.pos)
      have hnn := Int.emod_nonneg ((a : ℤ) - t) (Int.natCast_ne_zero.mpr hp.ne_zero)
      omega
    have hinj : Set.InjOn φ (Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
      intro t₁ ht₁ t₂ ht₂ heq
      simp only [Finset.mem_coe, Finset.mem_Icc] at ht₁ ht₂
      have hnn1 := Int.emod_nonneg ((a : ℤ) - t₁) (Int.natCast_ne_zero.mpr hp.ne_zero)
      have hnn2 := Int.emod_nonneg ((a : ℤ) - t₂) (Int.natCast_ne_zero.mpr hp.ne_zero)
      have hmod : ((a : ℤ) - t₁) % (p : ℤ) = ((a : ℤ) - t₂) % (p : ℤ) := by
        simp only [φ] at heq
        omega
      have hdvd : (p : ℤ) ∣ t₂ - t₁ := by
        have h1 := Int.mul_ediv_add_emod ((a : ℤ) - t₁) (p : ℤ)
        have h2 := Int.mul_ediv_add_emod ((a : ℤ) - t₂) (p : ℤ)
        refine ⟨((a : ℤ) - t₁) / (p : ℤ) - ((a : ℤ) - t₂) / (p : ℤ), ?_⟩
        linarith
      obtain ⟨c, hc⟩ := hdvd
      have hc0 : c = 0 := by nlinarith
      rw [hc0, mul_zero] at hc
      omega
    have hcard : #(Finset.range p) ≤ #(Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
      rw [Finset.card_range, Int.card_Icc]
      omega
    have hsurj : Set.SurjOn φ (Finset.Icc (-(N : ℤ)) (N : ℤ)) (Finset.range p) :=
      Finset.surjOn_of_injOn_of_card_le φ hmaps hinj hcard
    refine Finset.sum_bij (fun t _ ↦ φ t) (fun t ht ↦ hmaps ht) hinj
      (fun j hj ↦ by obtain ⟨t, ht, hjt⟩ := hsurj hj; exact ⟨t, ht, hjt⟩) ?_
    intro t _
    congr 2
    have hnn := Int.emod_nonneg ((a : ℤ) - t) (Int.natCast_ne_zero.mpr hp.ne_zero)
    have hdiv := Int.mul_ediv_add_emod ((a : ℤ) - t) (p : ℤ)
    set c : ℤ := ((a : ℤ) - t) / (p : ℤ)
    have hφZ : (φ t : ℤ) = ((a : ℤ) - t) % (p : ℤ) := Int.toNat_of_nonneg hnn
    have hrelZ : (a : ℤ) - (φ t : ℤ) = t + (p : ℤ) * c := by linarith
    have hrelR : (a : ℝ) - (φ t : ℝ) = (t : ℝ) + (p : ℝ) * (c : ℝ) := by exact_mod_cast hrelZ
    have hpmR : (p : ℝ) * (m : ℝ) = (a : ℝ) * (q : ℝ) + (r : ℝ) := by exact_mod_cast hpm_eq
    have hshift : ((m : ℝ) / q - (φ t : ℝ) / p) = ((t : ℝ) + θ) / (p : ℝ) + (c : ℝ) := by
      simp only [θ]
      field_simp [ne_of_gt hp_pos, ne_of_gt hq_pos]
      nlinarith [hrelR, hpmR]
    rw [hshift, Real.distInt_add_intCast]
  have hp_cast : (p : ℝ) = 2 * (N : ℝ) + 1 := by exact_mod_cast hN_eq
  have hStep2 :
      (∑ t ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          1 / ((p : ℝ) * Real.distInt (((t : ℝ) + θ) / (p : ℝ)))) ≤
        1 / θ + 1 / (1 - θ) + 2 * Real.log p := by
    rw [hp_cast]
    have h1 := sum_Icc_inv_distInt_le hN1 hθ0 hθ1
    have h2 :
        (∑ k ∈ Finset.Icc 1 N, (1 / ((k : ℝ) + θ) + 1 / ((k : ℝ) + 1 - θ))) ≤
          (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / k) + (∑ k ∈ Finset.Icc 2 (N + 1), (1 : ℝ) / k) := by
      have hpair :
          (∑ k ∈ Finset.Icc 1 N, (1 / ((k : ℝ) + θ) + 1 / ((k : ℝ) + 1 - θ))) ≤
            ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ) + 1 / ((k : ℝ) + 1)) :=
        Finset.sum_le_sum fun k hk ↦
          inv_add_inv_sub_le_inv_add_inv_succ hθ0 hθ1 (Finset.mem_Icc.mp hk).1
      have hshift_tail :
          (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / ((k : ℝ) + 1)) =
            ∑ k ∈ Finset.Icc 2 (N + 1), (1 : ℝ) / k := by
        refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_Icc] at hk ⊢
          omega
        · intro k₁ _ k₂ _ heq
          omega
        · intro k hk
          simp only [Finset.mem_Icc] at hk
          exact ⟨k - 1, Finset.mem_Icc.mpr (by omega), by omega⟩
        · intro k _
          push_cast
          rfl
      conv_rhs at hpair => rw [Finset.sum_add_distrib, hshift_tail]
      exact hpair
    have h3 := harmonicSum_add_tail_le_two_log hN1
    linarith
  have hθ_inv : 1 / θ = (q : ℝ) / r := by
    simp only [θ, one_div_div]
  have hθ_inv' : 1 / (1 - θ) = (q : ℝ) / ((q : ℝ) - r) := by
    have hqr_ne : (q : ℝ) - r ≠ 0 := by
      have : (r : ℝ) < q := Nat.cast_lt.mpr (by have := hq.two_le; omega)
      linarith
    simp only [θ]
    field_simp [ne_of_gt hq_pos, hqr_ne]
  have hfac : 0 ≤ (p : ℝ) / Real.pi := div_nonneg (le_of_lt hp_pos) (le_of_lt Real.pi_pos)
  calc
    ∑ j ∈ Finset.range p, |Real.cot (Real.pi * ((m : ℝ) / q - (j : ℝ) / p))|
        ≤ (p : ℝ) / Real.pi *
            ∑ j ∈ Finset.range p,
              1 / ((p : ℝ) * Real.distInt ((m : ℝ) / q - (j : ℝ) / p)) := hStep1
    _ = (p : ℝ) / Real.pi *
          ∑ t ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            1 / ((p : ℝ) * Real.distInt (((t : ℝ) + θ) / (p : ℝ))) := by rw [hbij]
    _ ≤ (p : ℝ) / Real.pi * (1 / θ + 1 / (1 - θ) + 2 * Real.log p) :=
      mul_le_mul_of_nonneg_left hStep2 hfac
    _ = (p : ℝ) / Real.pi * ((q : ℝ) / r + (q : ℝ) / ((q : ℝ) - r) + 2 * Real.log p) := by
      rw [hθ_inv, hθ_inv']

/-- Refined upper bound for $A_{q,m}$ in terms of $r \equiv m h \pmod q$. -/
theorem lehmerMixedAbsSum_le_refined {p q m h r : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp_odd : Odd p) (hm1 : 1 ≤ m) (hmq : m ≤ q - 1)
    (hh1 : 1 ≤ h) (hhq : h ≤ q - 1) (hr1 : 1 ≤ r) (hrq : r ≤ q - 1)
    (hph : p ≡ h [MOD q]) (hrmh : r ≡ m * h [MOD q]) :
    lehmerMixedAbsSum p q m ≤
      (p : ℝ) *
        (|Real.cos (Real.pi * (r : ℝ) / q)| +
          Real.sin (Real.pi * (r : ℝ) / q) / Real.pi *
            ((q : ℝ) / r + (q : ℝ) / ((q : ℝ) - r) + 2 * Real.log p)) := by
  have hp : p.Prime := Fact.out
  have hmem := pi_mul_div_mem_Ioo hr1 hrq
  have hsin_nonneg : 0 ≤ Real.sin (Real.pi * (r : ℝ) / q) :=
    le_of_lt (Real.sin_pos_of_pos_of_lt_pi hmem.1 hmem.2)
  rw [lehmerMixedAbsSum_def]
  have hpw :
      (∑ j ∈ Finset.Ico 1 p, ‖lehmerMixedGaussSum p q m (j : ZMod p)‖) ≤
        ∑ j ∈ Finset.Ico 1 p,
          (|Real.cos (Real.pi * (r : ℝ) / q)| +
            Real.sin (Real.pi * (r : ℝ) / q) *
              |Real.cot (Real.pi * ((m : ℝ) / q - (j : ℝ) / p))|) :=
    Finset.sum_le_sum fun j _ ↦
      norm_lehmerMixedGaussSum_le_cos_add_sin_mul_cot hm1 hmq hh1 hhq hr1 hrq hph hrmh
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
    ← Finset.mul_sum] at hpw
  have hcard_le : ((p - 1 : ℕ) : ℝ) * |Real.cos (Real.pi * (r : ℝ) / q)| ≤
      (p : ℝ) * |Real.cos (Real.pi * (r : ℝ) / q)| := by
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    exact_mod_cast Nat.sub_le p 1
  have hsub : Finset.Ico 1 p ⊆ Finset.range p := by
    intro j hj
    simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢
    exact hj.2
  have hcot_le :
      (∑ j ∈ Finset.Ico 1 p, |Real.cot (Real.pi * ((m : ℝ) / q - (j : ℝ) / p))|) ≤
        (p : ℝ) / Real.pi * ((q : ℝ) / r + (q : ℝ) / ((q : ℝ) - r) + 2 * Real.log p) := by
    calc
      ∑ j ∈ Finset.Ico 1 p, |Real.cot (Real.pi * ((m : ℝ) / q - (j : ℝ) / p))|
          ≤ ∑ j ∈ Finset.range p, |Real.cot (Real.pi * ((m : ℝ) / q - (j : ℝ) / p))| :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _
      _ ≤ (p : ℝ) / Real.pi * ((q : ℝ) / r + (q : ℝ) / ((q : ℝ) - r) + 2 * Real.log p) :=
        sum_abs_cot_le hp_odd hm1 hmq hh1 hhq hr1 hrq hph hrmh
  have hterm2 := mul_le_mul_of_nonneg_left hcot_le hsin_nonneg
  have hrhs_eq :
      (p : ℝ) * |Real.cos (Real.pi * (r : ℝ) / q)| +
          Real.sin (Real.pi * (r : ℝ) / q) *
            ((p : ℝ) / Real.pi * ((q : ℝ) / r + (q : ℝ) / ((q : ℝ) - r) + 2 * Real.log p)) =
        (p : ℝ) *
          (|Real.cos (Real.pi * (r : ℝ) / q)| +
            Real.sin (Real.pi * (r : ℝ) / q) / Real.pi *
              ((q : ℝ) / r + (q : ℝ) / ((q : ℝ) - r) + 2 * Real.log p)) := by
    ring
  linarith

/-- Uniform upper bound $A_{q,m} \le p (3 + \frac{2}{\pi} \log p)$. -/
theorem lehmerMixedAbsSum_le {p q m h : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp_odd : Odd p) (hm1 : 1 ≤ m) (hmq : m ≤ q - 1)
    (hh1 : 1 ≤ h) (hhq : h ≤ q - 1) (hph : p ≡ h [MOD q]) :
    lehmerMixedAbsSum p q m ≤ (p : ℝ) * (3 + 2 / Real.pi * Real.log p) := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hq_ge : 2 ≤ q := hq.two_le
  set r : ℕ := (m * h) % q
  have hrmh : r ≡ m * h [MOD q] := Nat.mod_modEq (m * h) q
  have hr_ne : r ≠ 0 := by
    intro hr0
    have hdvd : q ∣ m * h := Nat.dvd_of_mod_eq_zero hr0
    rcases hq.dvd_mul.mp hdvd with hqm | hqh
    · exact Nat.not_dvd_of_pos_of_lt hm1 (by omega) hqm
    · exact Nat.not_dvd_of_pos_of_lt hh1 (by omega) hqh
  have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr_ne
  have hrq : r ≤ q - 1 := by
    have := Nat.mod_lt (m * h) hq.pos
    omega
  have href := lehmerMixedAbsSum_le_refined hp_odd hm1 hmq hh1 hhq hr1 hrq hph hrmh
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq.pos
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hqr_pos : (0 : ℝ) < (q : ℝ) - r := by
    have : (r : ℝ) < q := Nat.cast_lt.mpr (by omega)
    linarith
  have hmem := pi_mul_div_mem_Ioo hr1 hrq
  have hsin_le1 : Real.sin (Real.pi * (r : ℝ) / q) ≤ Real.pi * (r : ℝ) / q :=
    Real.sin_le (le_of_lt hmem.1)
  have hsin_le2 : Real.sin (Real.pi * (r : ℝ) / q) ≤ Real.pi * ((q : ℝ) - r) / q := by
    have hcomp : Real.pi - Real.pi * (r : ℝ) / q = Real.pi * ((q : ℝ) - r) / q := by
      field_simp [ne_of_gt hq_pos]
    rw [← Real.sin_pi_sub, hcomp]
    exact Real.sin_le (by positivity)
  have hb1 : Real.sin (Real.pi * (r : ℝ) / q) / Real.pi * ((q : ℝ) / r) ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hsin_le1 (le_of_lt Real.pi_pos))
      (le_of_lt (div_pos hq_pos hr_pos))
    have hsimp : Real.pi * (r : ℝ) / q / Real.pi * ((q : ℝ) / r) = 1 := by
      field_simp [Real.pi_ne_zero, ne_of_gt hq_pos, ne_of_gt hr_pos]
    linarith
  have hb2 : Real.sin (Real.pi * (r : ℝ) / q) / Real.pi * ((q : ℝ) / ((q : ℝ) - r)) ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hsin_le2 (le_of_lt Real.pi_pos))
      (le_of_lt (div_pos hq_pos hqr_pos))
    have hsimp : Real.pi * ((q : ℝ) - r) / q / Real.pi * ((q : ℝ) / ((q : ℝ) - r)) = 1 := by
      field_simp [Real.pi_ne_zero, ne_of_gt hq_pos, ne_of_gt hqr_pos]
    linarith
  have hlog_nonneg : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hp.one_le)
  have hb3 : Real.sin (Real.pi * (r : ℝ) / q) / Real.pi * (2 * Real.log p) ≤
      2 / Real.pi * Real.log p := by
    have h1 := div_le_div_of_nonneg_right (Real.sin_le_one (Real.pi * (r : ℝ) / q))
      (le_of_lt Real.pi_pos)
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 2 * Real.log (p : ℝ) by linarith)
    have heq : 1 / Real.pi * (2 * Real.log (p : ℝ)) = 2 / Real.pi * Real.log (p : ℝ) := by ring
    linarith
  have hcos_le : |Real.cos (Real.pi * (r : ℝ) / q)| ≤ 1 := Real.abs_cos_le_one _
  have hbrack :
      |Real.cos (Real.pi * (r : ℝ) / q)| +
        Real.sin (Real.pi * (r : ℝ) / q) / Real.pi *
          ((q : ℝ) / r + (q : ℝ) / ((q : ℝ) - r) + 2 * Real.log p) ≤
        3 + 2 / Real.pi * Real.log p := by
    have hexp :
        Real.sin (Real.pi * (r : ℝ) / q) / Real.pi *
            ((q : ℝ) / r + (q : ℝ) / ((q : ℝ) - r) + 2 * Real.log p) =
          Real.sin (Real.pi * (r : ℝ) / q) / Real.pi * ((q : ℝ) / r) +
            Real.sin (Real.pi * (r : ℝ) / q) / Real.pi * ((q : ℝ) / ((q : ℝ) - r)) +
            Real.sin (Real.pi * (r : ℝ) / q) / Real.pi * (2 * Real.log p) := by
      ring
    linarith
  have hp_nonneg : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  exact le_trans href (mul_le_mul_of_nonneg_left hbrack hp_nonneg)

/-- Strict comparison $p (3 + \frac{2}{\pi} \log p) < p (3 + \log p)$ for $p \ge 2$. -/
theorem mul_three_add_two_div_pi_log_lt {p : ℕ} (hp : 2 ≤ p) :
    (p : ℝ) * (3 + 2 / Real.pi * Real.log p) < (p : ℝ) * (3 + Real.log p) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < p by omega))
  have h2pi : 2 / Real.pi < 1 := by
    rw [div_lt_one Real.pi_pos]
    linarith [Real.pi_gt_three]
  refine mul_lt_mul_of_pos_left ?_ hp_pos
  nlinarith

/-- Coarse strict upper bound $A_{q,m} < p (3 + \log p)$. -/
theorem lehmerMixedAbsSum_lt_coarse {p q m h : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp_odd : Odd p) (hm1 : 1 ≤ m) (hmq : m ≤ q - 1)
    (hh1 : 1 ≤ h) (hhq : h ≤ q - 1) (hph : p ≡ h [MOD q]) :
    lehmerMixedAbsSum p q m < (p : ℝ) * (3 + Real.log p) :=
  lt_of_le_of_lt (lehmerMixedAbsSum_le hp_odd hm1 hmq hh1 hhq hph)
    (mul_three_add_two_div_pi_log_lt (Fact.out : p.Prime).two_le)

/-! ### Specialization to `q = 3` -/

/-- Explicit upper bound for $A_{3,m}$:
$A_{3,m} \le p \left(\frac{\sqrt{3}}{2 \pi} \left(\frac{9}{2} + 2 \log p\right) +
\frac{1}{2}\right)$. -/
theorem lehmerMixedAbsSum_three_le {p m h : ℕ} [Fact p.Prime]
    (hp_odd : Odd p) (hm1 : 1 ≤ m) (hm2 : m ≤ 2)
    (hh1 : 1 ≤ h) (hh2 : h ≤ 2) (hph : p ≡ h [MOD 3]) :
    lehmerMixedAbsSum p 3 m ≤
      (p : ℝ) * (Real.sqrt 3 / (2 * Real.pi) * ((9 : ℝ) / 2 + 2 * Real.log p) + 1 / 2) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  set r : ℕ := (m * h) % 3
  have hrmh : r ≡ m * h [MOD 3] := Nat.mod_modEq (m * h) 3
  have hr_cases : r = 1 ∨ r = 2 := by
    have hm_cases : m = 1 ∨ m = 2 := by omega
    have hh_cases : h = 1 ∨ h = 2 := by omega
    rcases hm_cases with rfl | rfl <;> rcases hh_cases with rfl | rfl <;> simp [r]
  have hr1 : 1 ≤ r := by omega
  have hr2 : r ≤ 3 - 1 := by omega
  have href := lehmerMixedAbsSum_le_refined (q := 3) hp_odd hm1 hm2 hh1 hh2 hr1 hr2 hph hrmh
  have hcos : |Real.cos (Real.pi * (r : ℝ) / 3)| = 1 / 2 := by
    rcases hr_cases with hr | hr <;> rw [hr]
    · simp only [Nat.cast_one, mul_one, Real.cos_pi_div_three]
      norm_num
    · have harg : Real.pi * ((2 : ℕ) : ℝ) / 3 = Real.pi - Real.pi / 3 := by push_cast; ring
      rw [harg, Real.cos_pi_sub, Real.cos_pi_div_three]
      norm_num
  have hsin : Real.sin (Real.pi * (r : ℝ) / 3) = Real.sqrt 3 / 2 := by
    rcases hr_cases with hr | hr <;> rw [hr]
    · simp only [Nat.cast_one, mul_one, Real.sin_pi_div_three]
    · have harg : Real.pi * ((2 : ℕ) : ℝ) / 3 = Real.pi - Real.pi / 3 := by push_cast; ring
      rw [harg, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hfrac : (3 : ℝ) / (r : ℝ) + (3 : ℝ) / ((3 : ℝ) - (r : ℝ)) = 9 / 2 := by
    rcases hr_cases with hr | hr <;> rw [hr] <;> norm_num
  rw [show ((3 : ℕ) : ℝ) = (3 : ℝ) by norm_num, hcos, hsin, hfrac] at href
  have hrhs :
      (p : ℝ) * (1 / 2 + Real.sqrt 3 / 2 / Real.pi * ((9 : ℝ) / 2 + 2 * Real.log p)) =
        (p : ℝ) * (Real.sqrt 3 / (2 * Real.pi) * ((9 : ℝ) / 2 + 2 * Real.log p) + 1 / 2) := by
    ring
  linarith [href, hrhs]

end Papers.arxiv_2609_24082
