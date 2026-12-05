module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alison Gray, Pransu Patel, and Isaiah Young,
"The cycle C_9 does not admit uniform mixing", arXiv:2607.28345 (v1),
https://arxiv.org/abs/2607.28345. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.IntervalCases

/-!
# Cubic Irrationality of `√3 sin(π/9)`

This module establishes the cubic algebraic relation and irrationality of
$\sqrt{3}\sin(\pi/9)$ under standard Lean axioms, together with the resulting integer
diophantine obstructions used to rule out uniform mixing on the cycle graph $C_9$.

Specifically, applying the triple-angle identity $\sin(3\theta) = 3\sin\theta - 4\sin^3\theta$
at $\theta = \pi/9$ shows that $x = \sqrt{3}\sin(\pi/9)$ is a real root of the integer cubic
polynomial
$$P(X) = 8X^3 - 18X + 9 \in \mathbb{Z}[X].$$
Any rational root $p / q$ of $P$ in lowest terms satisfies $p \mid 9$ and $q \mid 8$; direct
verification rules out all candidate pairs, proving that $P$ has no rational roots and hence
that $\sqrt{3}\sin(\pi/9)$ and $3\sqrt{3}\sin(\pi/9)$ are irrational. Consequently, linear
relations over $\mathbb{Z}$ between integer multiples of $\sqrt{3}\sin(\pi/9)$ and integers not
divisible by $3$ have no solutions.

## Main declarations

- `Real.sqrtThreeSinPiDivNine`, `Real.sqrtThreeSinPiDivNine_def`,
  `Real.sqrtThreeSinPiDivNine_pos`: the positive real constant $\sqrt{3}\sin(\pi/9)$.
- `Real.sin_pi_div_nine_triple_angle`: the triple-angle identity
  $3\sin(\pi/9) - 4\sin^3(\pi/9) = \sqrt{3}/2$.
- `Real.sqrtThreeSinPiDivNine_cubic`: the cubic root relation
  $8x^3 - 18x + 9 = 0$ for $x = \sqrt{3}\sin(\pi/9)$.
- `Polynomial.c9CubicPoly`, `Polynomial.c9CubicPoly_def`,
  `Polynomial.coeff_c9CubicPoly_zero`, `Polynomial.coeff_c9CubicPoly_one`,
  `Polynomial.coeff_c9CubicPoly_two`, `Polynomial.coeff_c9CubicPoly_three`,
  `Polynomial.c9CubicPoly_ne_zero`, `Polynomial.aeval_real_c9CubicPoly`,
  `Polynomial.aeval_rat_c9CubicPoly`, `Polynomial.aeval_sqrtThreeSinPiDivNine_c9CubicPoly`:
  the integer cubic polynomial $8X^3 - 18X + 9 \in \mathbb{Z}[X]$ and its evaluation API.
- `Polynomial.num_dvd_nine_and_den_dvd_eight_of_aeval_c9CubicPoly_eq_zero`,
  `Polynomial.aeval_rat_c9CubicPoly_ne_zero`: Rational Root Theorem divisibility constraints
  and absence of rational roots of `Polynomial.c9CubicPoly`.
- `Real.irrational_sqrtThreeSinPiDivNine`,
  `Real.irrational_sqrt_three_mul_sin_pi_div_nine`,
  `Real.irrational_three_mul_sqrt_three_mul_sin_pi_div_nine`: irrationality of
  $\sqrt{3}\sin(\pi/9)$ and $3\sqrt{3}\sin(\pi/9)$.
- `Real.not_exists_int_mul_three_sqrt_three_sin_pi_div_nine_eq_two_sub_three_mul`,
  `Real.not_exists_int_mul_two_sqrt_three_sin_pi_div_nine_eq_of_not_dvd`: non-existence of
  integer solutions $(n, m) \in \mathbb{Z}^2$ to the phase-matching equations for $C_9$.

## Source correspondence

Corresponds to the irrationality and diophantine contradiction argument at the end of
Section 2 (lines 292–325) of
`The_cycle_C9_does_not_admit_uniform_mixing.tex`
(`arXiv:2607.28345v1`).
-/

public section

namespace Papers.arxiv_2607_28345

namespace Real

/-- The real constant $\sqrt{3}\sin(\pi/9)$ arising in the spectral phase difference
$\cos(2\pi/9) - \cos(4\pi/9)$ of the cycle graph $C_9$. -/
noncomputable def sqrtThreeSinPiDivNine : ℝ :=
  _root_.Real.sqrt 3 * _root_.Real.sin (_root_.Real.pi / 9)

/-- Unfolding equation for `Real.sqrtThreeSinPiDivNine`. -/
theorem sqrtThreeSinPiDivNine_def :
    sqrtThreeSinPiDivNine = _root_.Real.sqrt 3 * _root_.Real.sin (_root_.Real.pi / 9) := by
  rfl

/-- The constant $\sqrt{3}\sin(\pi/9)$ is strictly positive. -/
theorem sqrtThreeSinPiDivNine_pos : 0 < sqrtThreeSinPiDivNine := by
  rw [sqrtThreeSinPiDivNine_def]
  refine mul_pos (by positivity) (_root_.Real.sin_pos_of_pos_of_lt_pi ?_ ?_)
  · positivity
  · linarith [_root_.Real.pi_pos]

/-- Specializing the triple-angle identity $\sin(3\theta) = 3\sin\theta - 4\sin^3\theta$ to
$\theta = \pi/9$ yields $3\sin(\pi/9) - 4\sin^3(\pi/9) = \sqrt{3}/2$. -/
theorem sin_pi_div_nine_triple_angle :
    3 * _root_.Real.sin (_root_.Real.pi / 9) - 4 * _root_.Real.sin (_root_.Real.pi / 9) ^ 3 =
      _root_.Real.sqrt 3 / 2 := by
  have hangle : 3 * (_root_.Real.pi / 9) = _root_.Real.pi / 3 := by ring
  calc
    3 * _root_.Real.sin (_root_.Real.pi / 9) - 4 * _root_.Real.sin (_root_.Real.pi / 9) ^ 3
        = _root_.Real.sin (3 * (_root_.Real.pi / 9)) :=
          (_root_.Real.sin_three_mul (_root_.Real.pi / 9)).symm
    _ = _root_.Real.sin (_root_.Real.pi / 3) := by rw [hangle]
    _ = _root_.Real.sqrt 3 / 2 := _root_.Real.sin_pi_div_three

/-- The real number $x = \sqrt{3}\sin(\pi/9)$ satisfies the cubic equation
$8x^3 - 18x + 9 = 0$. -/
theorem sqrtThreeSinPiDivNine_cubic :
    8 * sqrtThreeSinPiDivNine ^ 3 - 18 * sqrtThreeSinPiDivNine + 9 = 0 := by
  rw [sqrtThreeSinPiDivNine_def]
  have hsq : _root_.Real.sqrt 3 ^ 2 = 3 := _root_.Real.sq_sqrt (by norm_num)
  have hfactor :
      8 * (_root_.Real.sqrt 3 * _root_.Real.sin (_root_.Real.pi / 9)) ^ 3 -
          18 * (_root_.Real.sqrt 3 * _root_.Real.sin (_root_.Real.pi / 9)) + 9 =
        (8 * _root_.Real.sqrt 3 ^ 2 - 24) * _root_.Real.sqrt 3 *
            _root_.Real.sin (_root_.Real.pi / 9) ^ 3 -
          6 * _root_.Real.sqrt 3 *
            (3 * _root_.Real.sin (_root_.Real.pi / 9) -
              4 * _root_.Real.sin (_root_.Real.pi / 9) ^ 3) + 9 := by
    ring
  rw [hfactor, sin_pi_div_nine_triple_angle, hsq]
  have hmul : -6 * _root_.Real.sqrt 3 * (_root_.Real.sqrt 3 / 2) = -3 * _root_.Real.sqrt 3 ^ 2 := by
    ring
  linarith [hmul, hsq]

end Real

namespace Polynomial

open _root_.Papers.arxiv_2607_28345.Real

/-- The integer cubic polynomial $8X^3 - 18X + 9 \in \mathbb{Z}[X]$ having
$\sqrt{3}\sin(\pi/9)$ as a real root. -/
noncomputable def c9CubicPoly : _root_.Polynomial ℤ :=
  8 * _root_.Polynomial.X ^ 3 - 18 * _root_.Polynomial.X + 9

/-- Unfolding equation for `Polynomial.c9CubicPoly`. -/
theorem c9CubicPoly_def :
    c9CubicPoly = 8 * _root_.Polynomial.X ^ 3 - 18 * _root_.Polynomial.X + 9 := by
  rfl

/-- Constant term of `Polynomial.c9CubicPoly`. -/
@[simp, grind =]
theorem coeff_c9CubicPoly_zero : c9CubicPoly.coeff 0 = 9 := by
  simp [c9CubicPoly_def]

/-- Linear coefficient of `Polynomial.c9CubicPoly`. -/
@[simp, grind =]
theorem coeff_c9CubicPoly_one : c9CubicPoly.coeff 1 = -18 := by
  simp [c9CubicPoly_def]

/-- Quadratic coefficient of `Polynomial.c9CubicPoly`. -/
@[simp, grind =]
theorem coeff_c9CubicPoly_two : c9CubicPoly.coeff 2 = 0 := by
  simp [c9CubicPoly_def, _root_.Polynomial.coeff_X]

/-- Cubic coefficient of `Polynomial.c9CubicPoly`. -/
@[simp, grind =]
theorem coeff_c9CubicPoly_three : c9CubicPoly.coeff 3 = 8 := by
  simp [c9CubicPoly_def, _root_.Polynomial.coeff_X]

/-- The polynomial `Polynomial.c9CubicPoly` is nonzero. -/
theorem c9CubicPoly_ne_zero : c9CubicPoly ≠ 0 := by
  intro h
  have h0 : c9CubicPoly.coeff 0 = 0 := by simp [h]
  linarith [coeff_c9CubicPoly_zero]

/-- Evaluating `Polynomial.c9CubicPoly` at a real number $x$ yields $8x^3 - 18x + 9$. -/
@[simp, grind =]
theorem aeval_real_c9CubicPoly (x : ℝ) :
    _root_.Polynomial.aeval x c9CubicPoly = 8 * x ^ 3 - 18 * x + 9 := by
  simp [c9CubicPoly_def, map_ofNat]

/-- Evaluating `Polynomial.c9CubicPoly` at a rational number $q$ yields $8q^3 - 18q + 9$. -/
@[simp, grind =]
theorem aeval_rat_c9CubicPoly (q : ℚ) :
    _root_.Polynomial.aeval q c9CubicPoly = 8 * q ^ 3 - 18 * q + 9 := by
  simp [c9CubicPoly_def, map_ofNat]

/-- The real constant $\sqrt{3}\sin(\pi/9)$ is a root of `Polynomial.c9CubicPoly`. -/
theorem aeval_sqrtThreeSinPiDivNine_c9CubicPoly :
    _root_.Polynomial.aeval sqrtThreeSinPiDivNine c9CubicPoly = 0 := by
  rw [aeval_real_c9CubicPoly]
  exact sqrtThreeSinPiDivNine_cubic

/-- Clearing denominators in `Polynomial.aeval q c9CubicPoly = 0` yields the homogeneous
integer cubic relation $8p^3 - 18pd^2 + 9d^3 = 0$ for $p = q.\mathrm{num}$ and
$d = q.\mathrm{den}$. -/
private lemma hom_cubic_of_aeval_c9CubicPoly_eq_zero {q : ℚ}
    (hq : _root_.Polynomial.aeval q c9CubicPoly = 0) :
    8 * q.num ^ 3 - 18 * q.num * (q.den : ℤ) ^ 2 + 9 * (q.den : ℤ) ^ 3 = 0 := by
  rw [aeval_rat_c9CubicPoly] at hq
  have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hq_eq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  rw [hq_eq] at hq
  have hmul :
      (8 * ((q.num : ℚ) / (q.den : ℚ)) ^ 3 - 18 * ((q.num : ℚ) / (q.den : ℚ)) + 9) *
          (q.den : ℚ) ^ 3 = 0 := by
    rw [hq, zero_mul]
  have hclear :
      (8 * ((q.num : ℚ) / (q.den : ℚ)) ^ 3 - 18 * ((q.num : ℚ) / (q.den : ℚ)) + 9) *
          (q.den : ℚ) ^ 3 =
        8 * (q.num : ℚ) ^ 3 - 18 * (q.num : ℚ) * (q.den : ℚ) ^ 2 + 9 * (q.den : ℚ) ^ 3 := by
    field_simp [hden]
  rw [hclear] at hmul
  exact_mod_cast hmul

/-- Any rational root $q$ of $8X^3 - 18X + 9$ has reduced numerator dividing $9$ and
denominator dividing $8$. -/
theorem num_dvd_nine_and_den_dvd_eight_of_aeval_c9CubicPoly_eq_zero {q : ℚ}
    (hq : _root_.Polynomial.aeval q c9CubicPoly = 0) :
    q.num ∣ 9 ∧ (q.den : ℤ) ∣ 8 := by
  have hhom := hom_cubic_of_aeval_c9CubicPoly_eq_zero hq
  refine ⟨?_, ?_⟩
  · have hdvd_prod : q.num ∣ (q.den : ℤ) ^ 3 * 9 :=
      ⟨-8 * q.num ^ 2 + 18 * (q.den : ℤ) ^ 2, by linarith⟩
    have hnat_prod : q.num.natAbs ∣ q.den ^ 3 * 9 := by
      simpa [Int.natAbs_mul, Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hdvd_prod
    have hnat : q.num.natAbs ∣ (9 : ℤ).natAbs :=
      (q.reduced.pow_right 3).dvd_of_dvd_mul_left hnat_prod
    exact Int.natAbs_dvd_natAbs.mp hnat
  · have hdvd_prod : (q.den : ℤ) ∣ q.num ^ 3 * 8 :=
      ⟨18 * q.num * (q.den : ℤ) - 9 * (q.den : ℤ) ^ 2, by linarith⟩
    have hnat_prod : q.den ∣ q.num.natAbs ^ 3 * 8 := by
      simpa [Int.natAbs_mul, Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hdvd_prod
    have hnat : q.den ∣ 8 :=
      (q.reduced.symm.pow_right 3).dvd_of_dvd_mul_left hnat_prod
    exact Int.ofNat_dvd.mpr hnat

private lemma mem_divisors_nine_of_dvd {p : ℤ} (hp : p ∣ 9) :
    p = -9 ∨ p = -3 ∨ p = -1 ∨ p = 1 ∨ p = 3 ∨ p = 9 := by
  have hnat : p.natAbs ∣ 9 := Int.natAbs_dvd_natAbs.mpr hp
  have hpos : 0 < p.natAbs := by
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    rw [h0] at hnat
    norm_num at hnat
  have hle : p.natAbs ≤ 9 := Nat.le_of_dvd (by omega) hnat
  have hcases : p.natAbs = 1 ∨ p.natAbs = 3 ∨ p.natAbs = 9 := by
    interval_cases hk : p.natAbs <;> norm_num at *
  rcases Int.natAbs_eq p with hp_eq | hp_eq <;> omega

private lemma mem_pos_divisors_eight_of_dvd {d : ℕ} (hd_pos : 0 < d) (hd : (d : ℤ) ∣ 8) :
    d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8 := by
  have hnat : d ∣ 8 := Int.ofNat_dvd.mp hd
  have hle : d ≤ 8 := Nat.le_of_dvd (by omega) hnat
  interval_cases d <;> norm_num at *

/-- The cubic polynomial $8X^3 - 18X + 9$ has no rational roots. -/
theorem aeval_rat_c9CubicPoly_ne_zero (q : ℚ) : _root_.Polynomial.aeval q c9CubicPoly ≠ 0 := by
  intro hq
  have hhom := hom_cubic_of_aeval_c9CubicPoly_eq_zero hq
  obtain ⟨hp, hd⟩ := num_dvd_nine_and_den_dvd_eight_of_aeval_c9CubicPoly_eq_zero hq
  rcases mem_divisors_nine_of_dvd hp with hp_eq | hp_eq | hp_eq | hp_eq | hp_eq | hp_eq <;>
    rcases mem_pos_divisors_eight_of_dvd q.pos hd with hd_eq | hd_eq | hd_eq | hd_eq <;>
    norm_num [hp_eq, hd_eq] at hhom

end Polynomial

namespace Real

/-- The constant `Real.sqrtThreeSinPiDivNine` ($\sqrt{3}\sin(\pi/9)$) is irrational. -/
theorem irrational_sqrtThreeSinPiDivNine : Irrational sqrtThreeSinPiDivNine := by
  rintro ⟨q, hq⟩
  have hroot : _root_.Polynomial.aeval sqrtThreeSinPiDivNine Polynomial.c9CubicPoly = 0 :=
    Polynomial.aeval_sqrtThreeSinPiDivNine_c9CubicPoly
  rw [← hq, Polynomial.aeval_real_c9CubicPoly] at hroot
  have hrat : _root_.Polynomial.aeval q Polynomial.c9CubicPoly = 0 := by
    rw [Polynomial.aeval_rat_c9CubicPoly]
    exact_mod_cast hroot
  exact Polynomial.aeval_rat_c9CubicPoly_ne_zero q hrat

/-- The real number $\sqrt{3}\sin(\pi/9)$ is irrational. -/
theorem irrational_sqrt_three_mul_sin_pi_div_nine :
    Irrational (_root_.Real.sqrt 3 * _root_.Real.sin (_root_.Real.pi / 9)) := by
  rw [← sqrtThreeSinPiDivNine_def]
  exact irrational_sqrtThreeSinPiDivNine

/-- The real number $3\sqrt{3}\sin(\pi/9)$ is irrational. -/
theorem irrational_three_mul_sqrt_three_mul_sin_pi_div_nine :
    Irrational (3 * _root_.Real.sqrt 3 * _root_.Real.sin (_root_.Real.pi / 9)) := by
  have hirr : Irrational ((3 : ℕ) * (_root_.Real.sqrt 3 * _root_.Real.sin (_root_.Real.pi / 9))) :=
    irrational_sqrt_three_mul_sin_pi_div_nine.natCast_mul (by norm_num)
  simpa [mul_assoc] using hirr

/-- No integers $n, m \in \mathbb{Z}$ satisfy $n \cdot (3\sqrt{3}\sin(\pi/9)) = 2 - 3m$. -/
theorem not_exists_int_mul_three_sqrt_three_sin_pi_div_nine_eq_two_sub_three_mul :
    ¬ ∃ n m : ℤ,
      (n : ℝ) * (3 * _root_.Real.sqrt 3 * _root_.Real.sin (_root_.Real.pi / 9)) =
        2 - 3 * (m : ℝ) := by
  rintro ⟨n, m, hnm⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Int.cast_zero, zero_mul] at hnm
    have hmod : (2 - 3 * m : ℤ) = 0 := by exact_mod_cast hnm.symm
    omega
  · have hirr :
        Irrational ((n : ℝ) * (3 * _root_.Real.sqrt 3 * _root_.Real.sin (_root_.Real.pi / 9))) :=
      irrational_three_mul_sqrt_three_mul_sin_pi_div_nine.intCast_mul hn
    have hcast :
        (n : ℝ) * (3 * _root_.Real.sqrt 3 * _root_.Real.sin (_root_.Real.pi / 9)) =
          ((2 - 3 * m : ℤ) : ℝ) := by
      push_cast
      exact hnm
    exact hirr.ne_int (2 - 3 * m) hcast

/-- For any integer $r$ not divisible by $3$, no integers $n, m \in \mathbb{Z}$ satisfy
$n \cdot (2\sqrt{3}\sin(\pi/9)) = r + 3m$. -/
theorem not_exists_int_mul_two_sqrt_three_sin_pi_div_nine_eq_of_not_dvd {r : ℤ}
    (hr : ¬ (3 : ℤ) ∣ r) :
    ¬ ∃ n m : ℤ,
      (n : ℝ) * (2 * _root_.Real.sqrt 3 * _root_.Real.sin (_root_.Real.pi / 9)) =
        (r : ℝ) + 3 * (m : ℝ) := by
  rintro ⟨n, m, hnm⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Int.cast_zero, zero_mul] at hnm
    have hmod : r + 3 * m = 0 := by exact_mod_cast hnm.symm
    exact hr ⟨-m, by omega⟩
  · have h2n : (2 * n : ℤ) ≠ 0 := by omega
    have hirr :
        Irrational
          (((2 * n : ℤ) : ℝ) * (_root_.Real.sqrt 3 * _root_.Real.sin (_root_.Real.pi / 9))) :=
      irrational_sqrt_three_mul_sin_pi_div_nine.intCast_mul h2n
    have hcast :
        ((2 * n : ℤ) : ℝ) * (_root_.Real.sqrt 3 * _root_.Real.sin (_root_.Real.pi / 9)) =
          ((r + 3 * m : ℤ) : ℝ) := by
      calc
        ((2 * n : ℤ) : ℝ) * (_root_.Real.sqrt 3 * _root_.Real.sin (_root_.Real.pi / 9))
            = (n : ℝ) * (2 * _root_.Real.sqrt 3 * _root_.Real.sin (_root_.Real.pi / 9)) := by
              push_cast; ring
        _ = (r : ℝ) + 3 * (m : ℝ) := hnm
        _ = ((r + 3 * m : ℤ) : ℝ) := by push_cast; ring
    exact hirr.ne_int (r + 3 * m) hcast

end Real

end Papers.arxiv_2607_28345
