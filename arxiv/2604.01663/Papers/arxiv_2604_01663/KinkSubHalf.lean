module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Khare, Avadh Saxena, "One-Parameter
   Family of Elliptic Sine-Gordon Equations", arXiv:2604.01663 (v1),
   https://arxiv.org/abs/2604.01663. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2604_01663.Potential
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Kink and Antikink Solutions for `0 < m < 1/2`

Formalizes Section III.A (`\ref{1.9}`–`\ref{1.18e}`) of Khare and Saxena (`arXiv:2604.01663v1`)
under standard Lean axioms: the quadrature integral (`\ref{1.14}`–`\ref{1.16}`), the explicit smooth
kink `φ_K(x)` and antikink `-φ_K(x)` interpolating between `∓2 K(m)` and `±2 K(m)` with
exponential tails, the self-dual Bogomolny equation (`\ref{1.9}`), the static elliptic sine-Gordon
field equation, the kink stability potential (`\ref{1.18c}`), and the nodeless zero mode
(`-\eta_0''(x) + V(x) \eta_0(x) = 0`, `\ref{1.18a}`–`\ref{1.18e}`).

## Main declarations

* `Papers.arxiv_2604_01663.hasDerivAt_quadratureSubHalf`: quadrature primitive derivative
  (`a = 2(1 - 2m) > 0`, `Δ = 4ac - b² = -1 < 0`, `\ref{1.14}`–`\ref{1.16}`).
* `Papers.arxiv_2604_01663.kinkSubHalfAmp`, `Papers.arxiv_2604_01663.kinkSubHalf`, and
  `Papers.arxiv_2604_01663.antikinkSubHalf`: explicit smooth kink and antikink profiles.
* `Papers.arxiv_2604_01663.jacobiCn_kinkSubHalf`: exact `cn(φ_K(x), m)` formula (`\ref{1.18}`).
* `Papers.arxiv_2604_01663.tendsto_kinkSubHalf_atTop`,
  `Papers.arxiv_2604_01663.tendsto_kinkSubHalf_atBot`, and
  `Papers.arxiv_2604_01663.exists_kinkSubHalf_exp_tail`: asymptotic limits `±2 K(m)` and
  exponential tail bound `O(exp(-√(1 - 2m) x))`.
* `Papers.arxiv_2604_01663.hasDerivAt_kinkSubHalf`,
  `Papers.arxiv_2604_01663.deriv_kinkSubHalf_eq_bogomolny`, and
  `Papers.arxiv_2604_01663.deriv_deriv_kinkSubHalf`: exact first derivative, self-dual
  Bogomolny equation (`\ref{1.9}`), and static field equation `φ_K''(x) = V'(φ_K(x), m)`.
* `Papers.arxiv_2604_01663.kinkSubHalfStabPotential`,
  `Papers.arxiv_2604_01663.kinkSubHalfStabPotential_eq`,
  `Papers.arxiv_2604_01663.kinkSubHalfZeroMode`, and
  `Papers.arxiv_2604_01663.kinkSubHalfZeroMode_stab_eq`: stability potential and nodeless zero
  mode (`\ref{1.18a}`–`\ref{1.18e}`).

## Source correspondence

* Section III.A, Equations `(\ref{1.9})`–`(\ref{1.18e})` in
  `sghg4.tex` (`arXiv:2604.01663v1`).

## Formalization Notes

* In Eq. `(\ref{1.16})` (`sghg4.tex:255`), the right-hand side is printed as `√2 x` rather than
  `x`, although Eq. `(\ref{1.17})` uses the scaled variable `t = 2 √(1 - 2m) x` matching
  Eq. `(\ref{1.18})` (`sghg4.tex:264`).
* In Eqs. `(\ref{1.18c})` and `(\ref{1.18e})` (`sghg4.tex:292–299`), the denominator polynomial in
  `s = sech(t)` has `+ 2(1 - 8m + 8m²) s` rather than `- 2(1 - 8m + 8m²) s`, appears squared in
  `V(x)` (`(\ref{1.18c})`) and under a square root in `\eta_0(x)` (`(\ref{1.18e})`), and the
  last polynomial factor of `V(x)` is
  `(5 - 4m)(1 + 2(1 - 8m + 8m²) s + s²) - 6(1 - m)(1 + (1 - 4m) s)²`.
-/

public section

namespace Papers.arxiv_2604_01663

open Filter Real Set TauCeti.Real
open scoped Topology

/-! ### Quadrature Integral for `0 < m < 1/2` (`\ref{1.14}`–`\ref{1.16}`) -/

/-- Discriminant `Δ = 4 a c - b²` of `a + b u + c u²` with `a = 2(1 - 2m)`, `b = 4m - 1`,
`c = -m` (`\ref{1.15}`). -/
@[expose] def quadratureSubHalfDiscriminant (m : ℝ) : ℝ :=
  4 * (2 * (1 - 2 * m)) * (-m) - (4 * m - 1) ^ 2

theorem quadratureSubHalfDiscriminant_def (m : ℝ) :
    quadratureSubHalfDiscriminant m = 4 * (2 * (1 - 2 * m)) * (-m) - (4 * m - 1) ^ 2 :=
  rfl

@[simp]
theorem quadratureSubHalfDiscriminant_eq (m : ℝ) : quadratureSubHalfDiscriminant m = -1 := by
  rw [quadratureSubHalfDiscriminant_def]
  ring

theorem quadratureSubHalfDiscriminant_neg (m : ℝ) : quadratureSubHalfDiscriminant m < 0 := by
  rw [quadratureSubHalfDiscriminant_eq]
  norm_num

private lemma subHalf_quad_factor (m u : ℝ) :
    2 * (1 - 2 * m) + (4 * m - 1) * u - m * u ^ 2 = (2 - u) * (1 - m * (2 - u)) := by
  ring

private lemma subHalf_quad_pos {m u : ℝ} (hm0 : 0 < m) (hmh : m < 1 / 2)
    (hu0 : 0 < u) (hu2 : u < 2) :
    0 < 2 * (1 - 2 * m) + (4 * m - 1) * u - m * u ^ 2 := by
  rw [subHalf_quad_factor]
  have h2u : 0 < 2 - u := by linarith
  have hm2u : m * (2 - u) < 1 := by nlinarith
  exact mul_pos h2u (by linarith)

private lemma subHalf_arcosh_arg_gt_one {m u : ℝ} (hmh : m < 1 / 2)
    (hu0 : 0 < u) (hu2 : u < 2) :
    1 < (4 * (1 - 2 * m) + (4 * m - 1) * u) / u := by
  rw [one_lt_div hu0]
  have h1 : 0 < 2 * (1 - 2 * m) * (2 - u) := mul_pos (by linarith) (by linarith)
  linarith

private lemma subHalf_arcosh_arg_sq_sub_one {m u : ℝ} (hu : u ≠ 0) :
    ((4 * (1 - 2 * m) + (4 * m - 1) * u) / u) ^ 2 - 1 =
      8 * (1 - 2 * m) * (2 * (1 - 2 * m) + (4 * m - 1) * u - m * u ^ 2) / u ^ 2 := by
  field_simp
  ring

/-- Derivative of the quadrature primitive (`\ref{1.14}`–`\ref{1.16}`) for `0 < m < 1/2` and
`0 < u < 2`. -/
theorem hasDerivAt_quadratureSubHalf {m u : ℝ} (hm0 : 0 < m) (hmh : m < 1 / 2)
    (hu0 : 0 < u) (hu2 : u < 2) :
    HasDerivAt
      (fun v ↦ 1 / (2 * √(1 - 2 * m)) *
        Real.arcosh ((4 * (1 - 2 * m) + (4 * m - 1) * v) / v))
      (-1 / (√2 * u * √(2 * (1 - 2 * m) + (4 * m - 1) * u - m * u ^ 2))) u := by
  have h12m : 0 < 1 - 2 * m := by linarith
  have hQ : 0 < 2 * (1 - 2 * m) + (4 * m - 1) * u - m * u ^ 2 :=
    subHalf_quad_pos hm0 hmh hu0 hu2
  have hw_gt : 1 < (4 * (1 - 2 * m) + (4 * m - 1) * u) / u :=
    subHalf_arcosh_arg_gt_one hmh hu0 hu2
  have hw_deriv : HasDerivAt (fun v ↦ (4 * (1 - 2 * m) + (4 * m - 1) * v) / v)
      ((-4 * (1 - 2 * m)) / u ^ 2) u := by
    have hnum : HasDerivAt (fun v ↦ 4 * (1 - 2 * m) + (4 * m - 1) * v) (4 * m - 1) u := by
      simpa using ((hasDerivAt_id' u).const_mul (4 * m - 1)).const_add (4 * (1 - 2 * m))
    refine (hnum.fun_div (hasDerivAt_id' u) hu0.ne').congr_deriv ?_
    field_simp
    ring
  have hcomp : HasDerivAt
      (fun v ↦ Real.arcosh ((4 * (1 - 2 * m) + (4 * m - 1) * v) / v))
      ((√(((4 * (1 - 2 * m) + (4 * m - 1) * u) / u) ^ 2 - 1))⁻¹ *
        ((-4 * (1 - 2 * m)) / u ^ 2)) u :=
    HasDerivAt.comp (h₂ := Real.arcosh)
      (h := fun v ↦ (4 * (1 - 2 * m) + (4 * m - 1) * v) / v) u
      (hasDerivAt_arcosh hw_gt) hw_deriv
  refine (hcomp.const_mul (1 / (2 * √(1 - 2 * m)))).congr_deriv ?_
  have hsqrt_id : √(((4 * (1 - 2 * m) + (4 * m - 1) * u) / u) ^ 2 - 1) =
      2 * √2 * √(1 - 2 * m) * √(2 * (1 - 2 * m) + (4 * m - 1) * u - m * u ^ 2) / u := by
    rw [subHalf_arcosh_arg_sq_sub_one hu0.ne', sqrt_div (by positivity), sqrt_sq hu0.le]
    have h8 : (8 : ℝ) = 2 ^ 2 * 2 := by norm_num
    rw [h8, mul_assoc (2 ^ 2), mul_assoc (2 ^ 2), sqrt_mul (by positivity), sqrt_sq (by norm_num),
      sqrt_mul (by positivity), sqrt_mul (by positivity)]
    ring
  rw [hsqrt_id]
  have hs12m : (√(1 - 2 * m)) ^ 2 = 1 - 2 * m := sq_sqrt h12m.le
  have hsQ : √(2 * (1 - 2 * m) + (4 * m - 1) * u - m * u ^ 2) ≠ 0 := (sqrt_pos.2 hQ).ne'
  have hs12m_ne : √(1 - 2 * m) ≠ 0 := (sqrt_pos.2 h12m).ne'
  have hs2_ne : (√2 : ℝ) ≠ 0 := (sqrt_pos.2 (by norm_num)).ne'
  field_simp
  rw [hs12m]
  ring

/-! ### Kink and Antikink Definitions (`\ref{1.18}`) -/

/-- Smooth kink amplitude `φ_amp(x, m) = 2 arctan(sinh(√(1 - 2m) x) / √(1 - 2m))`
for `0 < m < 1/2`. -/
@[expose] noncomputable def kinkSubHalfAmp (m x : ℝ) : ℝ :=
  2 * Real.arctan (Real.sinh (√(1 - 2 * m) * x) / √(1 - 2 * m))

/-- Explicit static kink profile `φ_K(x) = F(φ_amp(x, m), √m)` for `0 < m < 1/2`
(`\ref{1.18}`). -/
@[expose] noncomputable def kinkSubHalf (m x : ℝ) : ℝ :=
  legendreF (kinkSubHalfAmp m x) (√m)

/-- Explicit static antikink profile `-φ_K(x)` for `0 < m < 1/2`. -/
@[expose] noncomputable def antikinkSubHalf (m x : ℝ) : ℝ :=
  -kinkSubHalf m x

/-- Exact first derivative `φ_K'(x)` of `kinkSubHalf m` for `0 < m < 1/2`. -/
@[expose] noncomputable def kinkSubHalfDeriv (m x : ℝ) : ℝ :=
  4 * (1 - 2 * m) * Real.cosh (√(1 - 2 * m) * x) /
    (Real.cosh (2 * √(1 - 2 * m) * x) *
      √(1 + 2 * (1 - 8 * m + 8 * m ^ 2) * (Real.cosh (2 * √(1 - 2 * m) * x))⁻¹ +
        (Real.cosh (2 * √(1 - 2 * m) * x))⁻¹ ^ 2))

/-- Linear stability potential `V(x) = V''(φ_K(x), m)` (`\ref{1.18b}`). -/
@[expose] noncomputable def kinkSubHalfStabPotential (m x : ℝ) : ℝ :=
  ellipticPotentialSecondDeriv m (kinkSubHalf m x)

/-- Translation zero mode `η_0(x) = dφ_K(x)/dx` (`\ref{1.18e}`). -/
@[expose] noncomputable def kinkSubHalfZeroMode (m x : ℝ) : ℝ :=
  deriv (kinkSubHalf m) x

theorem kinkSubHalfAmp_def (m x : ℝ) :
    kinkSubHalfAmp m x = 2 * Real.arctan (Real.sinh (√(1 - 2 * m) * x) / √(1 - 2 * m)) :=
  rfl

theorem kinkSubHalf_def (m x : ℝ) :
    kinkSubHalf m x = legendreF (kinkSubHalfAmp m x) (√m) :=
  rfl

theorem antikinkSubHalf_def (m x : ℝ) :
    antikinkSubHalf m x = -kinkSubHalf m x :=
  rfl

theorem kinkSubHalfDeriv_def (m x : ℝ) :
    kinkSubHalfDeriv m x =
      4 * (1 - 2 * m) * Real.cosh (√(1 - 2 * m) * x) /
        (Real.cosh (2 * √(1 - 2 * m) * x) *
          √(1 + 2 * (1 - 8 * m + 8 * m ^ 2) * (Real.cosh (2 * √(1 - 2 * m) * x))⁻¹ +
            (Real.cosh (2 * √(1 - 2 * m) * x))⁻¹ ^ 2)) :=
  rfl

theorem kinkSubHalfStabPotential_def (m x : ℝ) :
    kinkSubHalfStabPotential m x = ellipticPotentialSecondDeriv m (kinkSubHalf m x) :=
  rfl

theorem kinkSubHalfZeroMode_def (m x : ℝ) :
    kinkSubHalfZeroMode m x = deriv (kinkSubHalf m) x :=
  rfl

/-! ### Trigonometric, Elliptic, and Hyperbolic Identities -/

private lemma cos_two_mul_arctan (a : ℝ) :
    Real.cos (2 * Real.arctan a) = (1 - a ^ 2) / (1 + a ^ 2) := by
  have hcos2 : Real.cos (2 * Real.arctan a) = 2 * Real.cos (Real.arctan a) ^ 2 - 1 := by
    rw [two_mul, Real.cos_add]
    linear_combination -sin_sq_add_cos_sq (Real.arctan a)
  rw [hcos2, cos_sq_arctan]
  have hpos : 0 < 1 + a ^ 2 := by positivity
  field_simp
  ring

private lemma sin_two_mul_arctan (a : ℝ) :
    Real.sin (2 * Real.arctan a) = 2 * a / (1 + a ^ 2) := by
  have hsin2 : Real.sin (2 * Real.arctan a) =
      2 * Real.sin (Real.arctan a) * Real.cos (Real.arctan a) := by
    rw [two_mul, Real.sin_add]
    ring
  rw [hsin2, sin_arctan, cos_arctan]
  have hpos : 0 < 1 + a ^ 2 := by positivity
  have hsq : √(1 + a ^ 2) ^ 2 = 1 + a ^ 2 := sq_sqrt hpos.le
  have hne : √(1 + a ^ 2) ≠ 0 := (sqrt_pos.2 hpos).ne'
  field_simp
  rw [hsq]

private lemma two_mul_sinh_sq (y : ℝ) : 2 * Real.sinh y ^ 2 = Real.cosh (2 * y) - 1 := by
  have hc : Real.cosh (2 * y) = Real.cosh y ^ 2 + Real.sinh y ^ 2 := by
    rw [two_mul, Real.cosh_add]
    ring
  linarith [cosh_sq_sub_sinh_sq y]

private lemma two_mul_cosh_sq (y : ℝ) : 2 * Real.cosh y ^ 2 = Real.cosh (2 * y) + 1 := by
  have hc : Real.cosh (2 * y) = Real.cosh y ^ 2 + Real.sinh y ^ 2 := by
    rw [two_mul, Real.cosh_add]
    ring
  linarith [cosh_sq_sub_sinh_sq y]

private lemma subHalf_stab_den_pos {m : ℝ} (hm0 : 0 < m) (hmh : m < 1 / 2) (s : ℝ) :
    0 < 1 + 2 * (1 - 8 * m + 8 * m ^ 2) * s + s ^ 2 := by
  have hid : 1 + 2 * (1 - 8 * m + 8 * m ^ 2) * s + s ^ 2 =
      (s + (1 - 8 * m + 8 * m ^ 2)) ^ 2 + 16 * m * (1 - m) * (1 - 2 * m) ^ 2 := by
    ring
  rw [hid]
  have h1m : 0 < 1 - m := by linarith
  have h12m : 0 < 1 - 2 * m := by linarith
  have hrem : 0 < 16 * m * (1 - m) * (1 - 2 * m) ^ 2 := by positivity
  nlinarith [sq_nonneg (s + (1 - 8 * m + 8 * m ^ 2))]

private lemma subHalf_cosh_shift_pos {m : ℝ} (hmh : m < 1 / 2) (t : ℝ) :
    0 < Real.cosh t + (1 - 4 * m) := by
  have hc : 1 ≤ Real.cosh t := one_le_cosh t
  linarith

private lemma subHalf_sech_shift_pos {m : ℝ} (hmh : m < 1 / 2) (t : ℝ) :
    0 < 1 + (1 - 4 * m) * (Real.cosh t)⁻¹ := by
  have hc : 0 < Real.cosh t := cosh_pos t
  have hnum : 0 < Real.cosh t + (1 - 4 * m) := subHalf_cosh_shift_pos hmh t
  have hid : 1 + (1 - 4 * m) * (Real.cosh t)⁻¹ = (Real.cosh t + (1 - 4 * m)) / Real.cosh t := by
    field_simp
  rw [hid]
  exact div_pos hnum hc

/-- Explicit `cn(φ_K(x), m)` identity (`\ref{1.18}`) for `0 < m < 1/2`. -/
theorem jacobiCn_kinkSubHalf {m : ℝ} (hm0 : 0 < m) (hmh : m < 1 / 2) (x : ℝ) :
    let t := 2 * √(1 - 2 * m) * x
    jacobiCn (√m) (kinkSubHalf m x) =
      ((3 - 4 * m) * (Real.cosh t)⁻¹ - 1) / (1 + (1 - 4 * m) * (Real.cosh t)⁻¹) := by
  intro t
  have hk : (√m) ^ 2 < 1 := sqrt_param_sq_lt_one hm0.le (by linarith)
  have h12m : 0 < 1 - 2 * m := by linarith
  rw [kinkSubHalf_def, jacobiCn_def, jacobiAm_legendreF hk, kinkSubHalfAmp_def, cos_two_mul_arctan]
  set y := √(1 - 2 * m) * x
  have ht : t = 2 * y := by simp only [t, y]; ring
  rw [ht]
  have ha2 : (Real.sinh y / √(1 - 2 * m)) ^ 2 = (Real.cosh (2 * y) - 1) / (2 * (1 - 2 * m)) := by
    rw [div_pow, sq_sqrt h12m.le, ← two_mul_sinh_sq y]
    field_simp
  rw [ha2]
  have hc_ne : Real.cosh (2 * y) ≠ 0 := (cosh_pos _).ne'
  have h12m_ne : 2 * (1 - 2 * m) ≠ 0 := by linarith
  have hden1 : 1 + (Real.cosh (2 * y) - 1) / (2 * (1 - 2 * m)) ≠ 0 := by
    have : 0 < 1 + (Real.cosh (2 * y) - 1) / (2 * (1 - 2 * m)) := by
      have : 1 ≤ Real.cosh (2 * y) := one_le_cosh _
      positivity
    exact this.ne'
  have hden2 : 1 + (1 - 4 * m) * (Real.cosh (2 * y))⁻¹ ≠ 0 :=
    (subHalf_sech_shift_pos hmh (2 * y)).ne'
  field_simp
  ring

private lemma sin_kinkSubHalfAmp {m : ℝ} (hmh : m < 1 / 2) (x : ℝ) :
    let t := 2 * √(1 - 2 * m) * x
    Real.sin (kinkSubHalfAmp m x) =
      4 * √(1 - 2 * m) * Real.sinh (√(1 - 2 * m) * x) / (Real.cosh t + (1 - 4 * m)) := by
  intro t
  have h12m : 0 < 1 - 2 * m := by linarith
  rw [kinkSubHalfAmp_def, sin_two_mul_arctan]
  set y := √(1 - 2 * m) * x
  have ht : t = 2 * y := by simp only [t, y]; ring
  rw [ht]
  have ha2 : (Real.sinh y / √(1 - 2 * m)) ^ 2 = (Real.cosh (2 * y) - 1) / (2 * (1 - 2 * m)) := by
    rw [div_pow, sq_sqrt h12m.le, ← two_mul_sinh_sq y]
    field_simp
  rw [ha2]
  have hs12m : (√(1 - 2 * m)) ^ 2 = 1 - 2 * m := sq_sqrt h12m.le
  have hs_ne : √(1 - 2 * m) ≠ 0 := (sqrt_pos.2 h12m).ne'
  have hden : Real.cosh (2 * y) + (1 - 4 * m) ≠ 0 := (subHalf_cosh_shift_pos hmh (2 * y)).ne'
  have h12m_ne : (2 : ℝ) * (1 - 2 * m) ≠ 0 := by linarith
  field_simp
  rw [hs12m]
  ring

private lemma one_sub_m_mul_sin_kinkSubHalfAmp_sq {m : ℝ} (hmh : m < 1 / 2) (x : ℝ) :
    let s := (Real.cosh (2 * √(1 - 2 * m) * x))⁻¹
    1 - m * Real.sin (kinkSubHalfAmp m x) ^ 2 =
      (1 + 2 * (1 - 8 * m + 8 * m ^ 2) * s + s ^ 2) / (1 + (1 - 4 * m) * s) ^ 2 := by
  intro s
  have h12m : 0 < 1 - 2 * m := by linarith
  rw [sin_kinkSubHalfAmp hmh x, div_pow, mul_pow, mul_pow, sq_sqrt h12m.le]
  set y := √(1 - 2 * m) * x
  have ht : 2 * √(1 - 2 * m) * x = 2 * y := by simp only [y]; ring
  have hs_def : s = (Real.cosh (2 * y))⁻¹ := by simp only [s, ht]
  rw [ht, hs_def]
  have hsinh2 : Real.sinh y ^ 2 = (Real.cosh (2 * y) - 1) / 2 := by
    linarith [two_mul_sinh_sq y]
  rw [hsinh2]
  have hc_ne : Real.cosh (2 * y) ≠ 0 := (cosh_pos _).ne'
  have hden1 : Real.cosh (2 * y) + (1 - 4 * m) ≠ 0 := (subHalf_cosh_shift_pos hmh (2 * y)).ne'
  have hshift : 1 + (1 - 4 * m) * (Real.cosh (2 * y))⁻¹ =
      (Real.cosh (2 * y) + (1 - 4 * m)) / Real.cosh (2 * y) := by
    field_simp
  rw [hshift, div_pow, div_div_eq_mul_div, eq_div_iff (pow_ne_zero 2 hden1)]
  set C := Real.cosh (2 * y)
  set D := C + (1 - 4 * m)
  have hC : C ≠ 0 := hc_ne
  have hD : D ≠ 0 := hden1
  field_simp
  dsimp only [D]
  ring

/-- Exact `dn²(φ_K(x), m)` identity in terms of `s = sech(2 √(1 - 2m) x)` for `0 < m < 1/2`. -/
theorem jacobiDn_kinkSubHalf_sq {m : ℝ} (hm0 : 0 < m) (hmh : m < 1 / 2) (x : ℝ) :
    let s := (Real.cosh (2 * √(1 - 2 * m) * x))⁻¹
    jacobiDn (√m) (kinkSubHalf m x) ^ 2 =
      (1 + 2 * (1 - 8 * m + 8 * m ^ 2) * s + s ^ 2) / (1 + (1 - 4 * m) * s) ^ 2 := by
  have hk : (√m) ^ 2 < 1 := sqrt_param_sq_lt_one hm0.le (by linarith)
  rw [jacobiDn_param_sq hm0.le (by linarith) _, kinkSubHalf_def, jacobiSn_def,
    jacobiAm_legendreF hk]
  exact one_sub_m_mul_sin_kinkSubHalfAmp_sq hmh x

/-! ### Boundary Values, Symmetry, Asymptotics, and Exponential Tail -/

@[simp]
theorem kinkSubHalf_zero (m : ℝ) : kinkSubHalf m 0 = 0 := by
  simp [kinkSubHalf_def, kinkSubHalfAmp_def]

@[simp]
theorem kinkSubHalf_neg (m x : ℝ) : kinkSubHalf m (-x) = -kinkSubHalf m x := by
  simp [kinkSubHalf_def, kinkSubHalfAmp_def, neg_div, arctan_neg]

@[simp]
theorem antikinkSubHalf_zero (m : ℝ) : antikinkSubHalf m 0 = 0 := by
  simp [antikinkSubHalf_def]

@[simp]
theorem antikinkSubHalf_neg (m x : ℝ) : antikinkSubHalf m (-x) = -antikinkSubHalf m x := by
  simp [antikinkSubHalf_def]

private lemma kinkSubHalfAmp_mem_Ioo (m x : ℝ) :
    kinkSubHalfAmp m x ∈ Ioo (-π) π := by
  rw [kinkSubHalfAmp_def, mem_Ioo]
  constructor <;> linarith [neg_pi_div_two_lt_arctan (Real.sinh (√(1 - 2 * m) * x) / √(1 - 2 * m)),
    arctan_lt_pi_div_two (Real.sinh (√(1 - 2 * m) * x) / √(1 - 2 * m))]

/-- For `0 < m < 1/2`, the kink profile lies strictly between `-2 K(m)` and `2 K(m)`. -/
theorem neg_two_mul_legendreK_lt_kinkSubHalf {m : ℝ} (hm0 : 0 < m) (hmh : m < 1 / 2) (x : ℝ) :
    -(2 * legendreK (√m)) < kinkSubHalf m x := by
  have hk : (√m) ^ 2 < 1 := sqrt_param_sq_lt_one hm0.le (by linarith)
  have hneg_pi : -(2 * legendreK (√m)) = legendreF (-π) (√m) := by
    have := legendreF_int_mul_pi hk (-1)
    push_cast at this
    rw [neg_one_mul] at this
    linarith
  rw [hneg_pi, kinkSubHalf_def]
  exact strictMono_legendreF hk (kinkSubHalfAmp_mem_Ioo m x).1

/-- For `0 < m < 1/2`, the kink profile lies strictly below `2 K(m)`. -/
theorem kinkSubHalf_lt_two_mul_legendreK {m : ℝ} (hm0 : 0 < m) (hmh : m < 1 / 2) (x : ℝ) :
    kinkSubHalf m x < 2 * legendreK (√m) := by
  have hk : (√m) ^ 2 < 1 := sqrt_param_sq_lt_one hm0.le (by linarith)
  have hpi : 2 * legendreK (√m) = legendreF π (√m) := by
    simpa using (legendreF_int_mul_pi hk 1).symm
  rw [hpi, kinkSubHalf_def]
  exact strictMono_legendreF hk (kinkSubHalfAmp_mem_Ioo m x).2

private lemma tendsto_sinh_atTop : Tendsto Real.sinh atTop atTop := by
  have h : Real.sinh = fun x ↦ (Real.exp x - Real.exp (-x)) / 2 := funext Real.sinh_eq
  rw [h]
  have h1 : Tendsto (fun x : ℝ ↦ Real.exp x - Real.exp (-x)) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_exp_atTop.atTop_add tendsto_exp_neg_atTop_nhds_zero.neg
  exact h1.atTop_div_const two_pos

private lemma tendsto_kinkSubHalfAmp_atTop {m : ℝ} (hmh : m < 1 / 2) :
    Tendsto (kinkSubHalfAmp m) atTop (nhds π) := by
  have h12m : 0 < 1 - 2 * m := by linarith
  have hκ : 0 < √(1 - 2 * m) := sqrt_pos.2 h12m
  have hlin : Tendsto (fun x : ℝ ↦ √(1 - 2 * m) * x) atTop atTop :=
    tendsto_id.const_mul_atTop hκ
  have harg : Tendsto (fun x : ℝ ↦ Real.sinh (√(1 - 2 * m) * x) / √(1 - 2 * m)) atTop atTop :=
    (tendsto_sinh_atTop.comp hlin).atTop_div_const hκ
  have harc0 : Tendsto (fun x : ℝ ↦ Real.arctan (Real.sinh (√(1 - 2 * m) * x) / √(1 - 2 * m)))
      atTop (nhds (π / 2)) :=
    (tendsto_arctan_atTop.comp harg).mono_right nhdsWithin_le_nhds
  have harc : Tendsto (fun x : ℝ ↦ 2 * Real.arctan (Real.sinh (√(1 - 2 * m) * x) / √(1 - 2 * m)))
      atTop (nhds (2 * (π / 2))) :=
    harc0.const_mul 2
  have h2pi : 2 * (π / 2) = π := by ring
  rw [h2pi] at harc
  exact harc

/-- Asymptotic limit `lim_{x → +∞} φ_K(x) = 2 K(m)` for `0 < m < 1/2`. -/
theorem tendsto_kinkSubHalf_atTop {m : ℝ} (hm0 : 0 < m) (hmh : m < 1 / 2) :
    Tendsto (kinkSubHalf m) atTop (nhds (2 * legendreK (√m))) := by
  have hk : (√m) ^ 2 < 1 := sqrt_param_sq_lt_one hm0.le (by linarith)
  have hpi : 2 * legendreK (√m) = legendreF π (√m) := by
    simpa using (legendreF_int_mul_pi hk 1).symm
  rw [hpi]
  exact ((continuous_legendreF hk).tendsto π).comp (tendsto_kinkSubHalfAmp_atTop hmh)

/-- Asymptotic limit `lim_{x → -∞} φ_K(x) = -2 K(m)` for `0 < m < 1/2`. -/
theorem tendsto_kinkSubHalf_atBot {m : ℝ} (hm0 : 0 < m) (hmh : m < 1 / 2) :
    Tendsto (kinkSubHalf m) atBot (nhds (-(2 * legendreK (√m)))) := by
  have hneg : kinkSubHalf m = fun x ↦ -kinkSubHalf m (-x) := funext fun x ↦ by simp
  rw [hneg]
  exact ((tendsto_kinkSubHalf_atTop hm0 hmh).comp tendsto_neg_atBot_atTop).neg

/-- Asymptotic limit `lim_{x → +∞} (-φ_K(x)) = -2 K(m)` for `0 < m < 1/2`. -/
theorem tendsto_antikinkSubHalf_atTop {m : ℝ} (hm0 : 0 < m) (hmh : m < 1 / 2) :
    Tendsto (antikinkSubHalf m) atTop (nhds (-(2 * legendreK (√m)))) :=
  (tendsto_kinkSubHalf_atTop hm0 hmh).neg

/-- Asymptotic limit `lim_{x → -∞} (-φ_K(x)) = 2 K(m)` for `0 < m < 1/2`. -/
theorem tendsto_antikinkSubHalf_atBot {m : ℝ} (hm0 : 0 < m) (hmh : m < 1 / 2) :
    Tendsto (antikinkSubHalf m) atBot (nhds (2 * legendreK (√m))) := by
  have hfun : antikinkSubHalf m = fun x ↦ -kinkSubHalf m x := funext (antikinkSubHalf_def m)
  rw [hfun]
  simpa only [neg_neg] using (tendsto_kinkSubHalf_atBot hm0 hmh).neg

private lemma pi_div_two_sub_arctan_le_inv {a : ℝ} (ha : 0 < a) :
    π / 2 - Real.arctan a ≤ a⁻¹ := by
  have htan_eq : Real.tan (π / 2 - Real.arctan a) = a⁻¹ := by
    rw [Real.tan_pi_div_two_sub, Real.tan_arctan]
  have hpi : 0 < π := pi_pos
  have hmem1 : -(π / 2) < π / 2 - Real.arctan a := by
    have := arctan_lt_pi_div_two a
    linarith
  have hmem2 : π / 2 - Real.arctan a < π / 2 := by
    have : 0 < Real.arctan a := arctan_pos.2 ha
    linarith
  have harc_eq : π / 2 - Real.arctan a = Real.arctan a⁻¹ := by
    rw [← htan_eq, arctan_tan hmem1 hmem2]
  rw [harc_eq]
  have hlip : LipschitzWith 1 Real.arctan :=
    lipschitzWith_of_nnNorm_deriv_le differentiable_arctan fun y ↦ by
      rw [Real.deriv_arctan]
      dsimp only
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact div_le_one_of_le₀ (by linarith [sq_nonneg y]) (by positivity)
  have hdist := hlip.dist_le_mul a⁻¹ 0
  have ha_inv_nonneg : 0 ≤ a⁻¹ := inv_nonneg.2 ha.le
  rw [Real.dist_eq, Real.dist_eq, arctan_zero, sub_zero, sub_zero,
    abs_of_nonneg (arctan_nonneg.2 ha_inv_nonneg), abs_of_nonneg ha_inv_nonneg] at hdist
  simpa using hdist

/-- Exponential tail bound `0 < 2 K(m) - φ_K(x) ≤ C exp(-√(1 - 2m) x)` for `0 ≤ x` when
`0 < m < 1/2`. -/
theorem exists_kinkSubHalf_exp_tail {m : ℝ} (hm0 : 0 < m) (hmh : m < 1 / 2) :
    ∃ C > 0, ∀ x : ℝ, 0 ≤ x →
      0 < 2 * legendreK (√m) - kinkSubHalf m x ∧
        2 * legendreK (√m) - kinkSubHalf m x ≤ C * Real.exp (-√(1 - 2 * m) * x) := by
  have hk : (√m) ^ 2 < 1 := sqrt_param_sq_lt_one hm0.le (by linarith)
  have hm1 : m < 1 := by linarith
  have h12m : 0 < 1 - 2 * m := by linarith
  have hκ : 0 < √(1 - 2 * m) := sqrt_pos.2 h12m
  have h1m : 0 < 1 - m := by linarith
  have hK_pos : 0 < legendreK (√m) := legendreK_pos hk
  refine ⟨max (2 * legendreK (√m) * Real.exp 1) (8 * √(1 - 2 * m) / √(1 - m)), by positivity, ?_⟩
  intro x hx0
  refine ⟨sub_pos.2 (kinkSubHalf_lt_two_mul_legendreK hm0 hmh x), ?_⟩
  rcases le_or_gt (√(1 - 2 * m) * x) 1 with hsmall | hlarge
  · have hφ_nonneg : 0 ≤ kinkSubHalf m x := by
      by_cases hx_eq : x = 0
      · subst hx_eq; simp
      · have hx_pos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx_eq)
        rw [kinkSubHalf_def]
        refine (legendreF_pos hk ?_).le
        rw [kinkSubHalfAmp_def]
        exact mul_pos two_pos (arctan_pos.2 (div_pos (sinh_pos_iff.2 (mul_pos hκ hx_pos)) hκ))
    have hexp : 1 ≤ Real.exp 1 * Real.exp (-√(1 - 2 * m) * x) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    calc 2 * legendreK (√m) - kinkSubHalf m x
        ≤ 2 * legendreK (√m) := by linarith
      _ = 2 * legendreK (√m) * 1 := (mul_one _).symm
      _ ≤ 2 * legendreK (√m) * (Real.exp 1 * Real.exp (-√(1 - 2 * m) * x)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = 2 * legendreK (√m) * Real.exp 1 * Real.exp (-√(1 - 2 * m) * x) := by ring
      _ ≤ max (2 * legendreK (√m) * Real.exp 1) (8 * √(1 - 2 * m) / √(1 - m)) *
            Real.exp (-√(1 - 2 * m) * x) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · have hpi : 2 * legendreK (√m) = legendreF π (√m) := by
      simpa using (legendreF_int_mul_pi hk 1).symm
    have hamp_le : kinkSubHalfAmp m x ≤ π := (kinkSubHalfAmp_mem_Ioo m x).2.le
    have hdiff_int : 2 * legendreK (√m) - kinkSubHalf m x =
        ∫ θ in (kinkSubHalfAmp m x)..π, (1 - (√m) ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ) := by
      rw [hpi, kinkSubHalf_def, legendreF_def, legendreF_def,
        intervalIntegral.integral_interval_sub_left
          (intervalIntegrable_legendreF_integrand hk 0 π)
          (intervalIntegrable_legendreF_integrand hk 0 (kinkSubHalfAmp m x))]
    have hbound1 : 2 * legendreK (√m) - kinkSubHalf m x ≤ (π - kinkSubHalfAmp m x) / √(1 - m) := by
      rw [hdiff_int]
      have h := intervalIntegral.integral_mono_on hamp_le
        (intervalIntegrable_legendreF_integrand hk _ _) intervalIntegrable_const
        (fun θ _ ↦ legendreF_integrand_le hk θ)
      have hr : (1 - (√m) ^ 2) ^ (-1 / 2 : ℝ) = (√(1 - m))⁻¹ := by
        rw [sq_sqrt hm0.le, Real.sqrt_eq_rpow, ← Real.rpow_neg h1m.le]
        norm_num
      rw [hr] at h
      simpa [div_eq_mul_inv] using h
    set a := Real.sinh (√(1 - 2 * m) * x) / √(1 - 2 * m)
    have ha_pos : 0 < a := div_pos (sinh_pos_iff.2 (by linarith)) hκ
    have hpi_sub : π - kinkSubHalfAmp m x ≤ 2 * a⁻¹ := by
      rw [kinkSubHalfAmp_def]
      have := pi_div_two_sub_arctan_le_inv ha_pos
      linarith
    have hsinh_lb : Real.exp (√(1 - 2 * m) * x) / 4 ≤ Real.sinh (√(1 - 2 * m) * x) := by
      have he1 : (2 : ℝ) ≤ Real.exp (√(1 - 2 * m) * x) := by
        have := Real.add_one_le_exp (√(1 - 2 * m) * x)
        linarith
      have he_neg : Real.exp (-(√(1 - 2 * m) * x)) ≤ 1 :=
        Real.exp_le_one_iff.2 (by linarith)
      rw [Real.sinh_eq]
      linarith
    have ha_inv : a⁻¹ ≤ 4 * √(1 - 2 * m) * Real.exp (-√(1 - 2 * m) * x) := by
      have ha_lb : Real.exp (√(1 - 2 * m) * x) / (4 * √(1 - 2 * m)) ≤ a := by
        dsimp [a]
        rw [← div_div]
        exact div_le_div_of_nonneg_right hsinh_lb (by positivity)
      have hpos_lhs : 0 < Real.exp (√(1 - 2 * m) * x) / (4 * √(1 - 2 * m)) := by positivity
      have h1 := inv_anti₀ hpos_lhs ha_lb
      have h2 : (Real.exp (√(1 - 2 * m) * x) / (4 * √(1 - 2 * m)))⁻¹ =
          4 * √(1 - 2 * m) * Real.exp (-√(1 - 2 * m) * x) := by
        rw [inv_div, div_eq_mul_inv, ← Real.exp_neg, neg_mul]
      rwa [h2] at h1
    have hsqrt1m : 0 < √(1 - m) := sqrt_pos.2 h1m
    calc 2 * legendreK (√m) - kinkSubHalf m x
        ≤ (π - kinkSubHalfAmp m x) / √(1 - m) := hbound1
      _ ≤ (2 * a⁻¹) / √(1 - m) := div_le_div_of_nonneg_right hpi_sub hsqrt1m.le
      _ ≤ (2 * (4 * √(1 - 2 * m) * Real.exp (-√(1 - 2 * m) * x))) / √(1 - m) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha_inv two_pos.le) hsqrt1m.le
      _ = (8 * √(1 - 2 * m) / √(1 - m)) * Real.exp (-√(1 - 2 * m) * x) := by ring
      _ ≤ max (2 * legendreK (√m) * Real.exp 1) (8 * √(1 - 2 * m) / √(1 - m)) *
            Real.exp (-√(1 - 2 * m) * x) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-! ### Exact Derivative, Self-Dual Equation (`\ref{1.9}`), and Field Equation -/

theorem kinkSubHalfDeriv_pos {m : ℝ} (hm0 : 0 < m) (hmh : m < 1 / 2) (x : ℝ) :
    0 < kinkSubHalfDeriv m x := by
  rw [kinkSubHalfDeriv_def]
  exact div_pos (mul_pos (mul_pos (by norm_num) (by linarith)) (cosh_pos _))
    (mul_pos (cosh_pos _) (sqrt_pos.2 (subHalf_stab_den_pos hm0 hmh _)))

/-- Equivalent hyperbolic-secant representation of `kinkSubHalfDeriv m x` valid for all
`m, x : ℝ`. -/
theorem kinkSubHalfDeriv_eq_sech (m x : ℝ) :
    let s := (Real.cosh (2 * √(1 - 2 * m) * x))⁻¹
    kinkSubHalfDeriv m x =
      2 * √2 * (1 - 2 * m) * √(s * (1 + s)) /
        √(1 + 2 * (1 - 8 * m + 8 * m ^ 2) * s + s ^ 2) := by
  intro s
  rw [kinkSubHalfDeriv_def]
  set y := √(1 - 2 * m) * x
  have ht : 2 * √(1 - 2 * m) * x = 2 * y := by simp only [y]; ring
  have hs_def : s = (Real.cosh (2 * y))⁻¹ := by simp only [s, ht]
  rw [ht, hs_def]
  have hc1 : 0 < Real.cosh y := cosh_pos y
  have hc2 : 0 < Real.cosh (2 * y) := cosh_pos (2 * y)
  have hsqrt_s : √((Real.cosh (2 * y))⁻¹ * (1 + (Real.cosh (2 * y))⁻¹)) =
      √2 * Real.cosh y / Real.cosh (2 * y) := by
    have harg : (Real.cosh (2 * y))⁻¹ * (1 + (Real.cosh (2 * y))⁻¹) =
        (√2 * Real.cosh y / Real.cosh (2 * y)) ^ 2 := by
      have hc2_ne : Real.cosh (2 * y) ≠ 0 := hc2.ne'
      have hs2 : (√2) ^ 2 = 2 := sq_sqrt (by norm_num)
      field_simp
      nlinarith [two_mul_cosh_sq y, hs2]
    rw [harg, sqrt_sq (by positivity)]
  rw [hsqrt_s]
  have hs2 : (√2) ^ 2 = 2 := sq_sqrt (by norm_num)
  have hmul_s2 : 2 * √2 * (1 - 2 * m) * (√2 * Real.cosh y / Real.cosh (2 * y)) =
      4 * (1 - 2 * m) * Real.cosh y / Real.cosh (2 * y) := by
    calc 2 * √2 * (1 - 2 * m) * (√2 * Real.cosh y / Real.cosh (2 * y))
        = 2 * ((√2) ^ 2) * (1 - 2 * m) * Real.cosh y / Real.cosh (2 * y) := by ring
      _ = 4 * (1 - 2 * m) * Real.cosh y / Real.cosh (2 * y) := by rw [hs2]; ring
  rw [hmul_s2, div_div]

private lemma hasDerivAt_kinkSubHalfAmp {m : ℝ} (hmh : m < 1 / 2) (x : ℝ) :
    let t := 2 * √(1 - 2 * m) * x
    HasDerivAt (kinkSubHalfAmp m)
      (4 * (1 - 2 * m) * Real.cosh (√(1 - 2 * m) * x) / (Real.cosh t + (1 - 4 * m))) x := by
  intro t
  rw [show kinkSubHalfAmp m = fun z ↦
    2 * Real.arctan (Real.sinh (√(1 - 2 * m) * z) / √(1 - 2 * m)) from
    funext (kinkSubHalfAmp_def m)]
  have h12m : 0 < 1 - 2 * m := by linarith
  have hs12m : (√(1 - 2 * m)) ^ 2 = 1 - 2 * m := sq_sqrt h12m.le
  have hs_ne : √(1 - 2 * m) ≠ 0 := (sqrt_pos.2 h12m).ne'
  have hlin : HasDerivAt (fun z ↦ √(1 - 2 * m) * z) (√(1 - 2 * m)) x := by
    simpa using (hasDerivAt_id' x).const_mul (√(1 - 2 * m))
  have hsinh : HasDerivAt (fun z ↦ Real.sinh (√(1 - 2 * m) * z) / √(1 - 2 * m))
      (Real.cosh (√(1 - 2 * m) * x) * √(1 - 2 * m) / √(1 - 2 * m)) x :=
    ((Real.hasDerivAt_sinh _).comp x hlin).div_const _
  have harc : HasDerivAt (fun z ↦ 2 * Real.arctan (Real.sinh (√(1 - 2 * m) * z) / √(1 - 2 * m)))
      (2 * (1 / (1 + (Real.sinh (√(1 - 2 * m) * x) / √(1 - 2 * m)) ^ 2) *
        (Real.cosh (√(1 - 2 * m) * x) * √(1 - 2 * m) / √(1 - 2 * m)))) x :=
    ((hasDerivAt_arctan _).comp x hsinh).const_mul 2
  refine harc.congr_deriv ?_
  set y := √(1 - 2 * m) * x
  have ht : t = 2 * y := by simp only [t, y]; ring
  rw [ht]
  have ha2 : (Real.sinh y / √(1 - 2 * m)) ^ 2 = (Real.cosh (2 * y) - 1) / (2 * (1 - 2 * m)) := by
    rw [div_pow, sq_sqrt h12m.le, ← two_mul_sinh_sq y]
    field_simp
  rw [ha2]
  have hden : Real.cosh (2 * y) + (1 - 4 * m) ≠ 0 := (subHalf_cosh_shift_pos hmh (2 * y)).ne'
  field_simp
  ring

/-- Exact first derivative `HasDerivAt (kinkSubHalf m) (kinkSubHalfDeriv m x) x` for
`0 < m < 1/2`. -/
theorem hasDerivAt_kinkSubHalf {m : ℝ} (hm0 : 0 < m) (hmh : m < 1 / 2) (x : ℝ) :
    HasDerivAt (kinkSubHalf m) (kinkSubHalfDeriv m x) x := by
  have hk : (√m) ^ 2 < 1 := sqrt_param_sq_lt_one hm0.le (by linarith)
  have hF := hasDerivAt_legendreF hk (kinkSubHalfAmp m x)
  rw [legendreF_integrand_eq_inv_sqrt] at hF
  have hcomp := hF.comp x (hasDerivAt_kinkSubHalfAmp hmh x)
  refine hcomp.congr_deriv ?_
  rw [kinkSubHalfDeriv_def, sq_sqrt hm0.le, one_sub_m_mul_sin_kinkSubHalfAmp_sq hmh x]
  set y := √(1 - 2 * m) * x
  have ht : 2 * √(1 - 2 * m) * x = 2 * y := by simp only [y]; ring
  rw [ht]
  set s := (Real.cosh (2 * y))⁻¹
  have hc2_pos : 0 < Real.cosh (2 * y) := cosh_pos (2 * y)
  have hshift_pos : 0 < Real.cosh (2 * y) + (1 - 4 * m) := subHalf_cosh_shift_pos hmh (2 * y)
  have hsech_pos : 0 < 1 + (1 - 4 * m) * s := subHalf_sech_shift_pos hmh (2 * y)
  have hstab_pos : 0 < 1 + 2 * (1 - 8 * m + 8 * m ^ 2) * s + s ^ 2 :=
    subHalf_stab_den_pos hm0 hmh s
  have hsqrt_div : √((1 + 2 * (1 - 8 * m + 8 * m ^ 2) * s + s ^ 2) /
      (1 + (1 - 4 * m) * s) ^ 2) =
      √(1 + 2 * (1 - 8 * m + 8 * m ^ 2) * s + s ^ 2) / (1 + (1 - 4 * m) * s) := by
    rw [sqrt_div hstab_pos.le, sqrt_sq hsech_pos.le]
  rw [hsqrt_div, inv_div]
  have hs_rel : (1 + (1 - 4 * m) * s) * Real.cosh (2 * y) = Real.cosh (2 * y) + (1 - 4 * m) := by
    dsimp [s]
    have hc2_ne : Real.cosh (2 * y) ≠ 0 := hc2_pos.ne'
    field_simp
  calc (1 + (1 - 4 * m) * s) / √(1 + 2 * (1 - 8 * m + 8 * m ^ 2) * s + s ^ 2) *
        (4 * (1 - 2 * m) * Real.cosh y / (Real.cosh (2 * y) + (1 - 4 * m)))
      = ((1 + (1 - 4 * m) * s) * Real.cosh (2 * y)) * (4 * (1 - 2 * m) * Real.cosh y) /
          ((Real.cosh (2 * y) + (1 - 4 * m)) *
            (Real.cosh (2 * y) * √(1 + 2 * (1 - 8 * m + 8 * m ^ 2) * s + s ^ 2))) := by
        have hc2_ne : Real.cosh (2 * y) ≠ 0 := hc2_pos.ne'
        have hshift_ne : Real.cosh (2 * y) + (1 - 4 * m) ≠ 0 := hshift_pos.ne'
        have hstab_ne : √(1 + 2 * (1 - 8 * m + 8 * m ^ 2) * s + s ^ 2) ≠ 0 :=
          (sqrt_pos.2 hstab_pos).ne'
        field_simp
    _ = 4 * (1 - 2 * m) * Real.cosh y /
          (Real.cosh (2 * y) * √(1 + 2 * (1 - 8 * m + 8 * m ^ 2) * s + s ^ 2)) := by
        rw [hs_rel]
        have hshift_ne : Real.cosh (2 * y) + (1 - 4 * m) ≠ 0 := hshift_pos.ne'
        exact mul_div_mul_left _ _ hshift_ne

theorem deriv_kinkSubHalf {m : ℝ} (hm0 : 0 < m) (hmh : m < 1 / 2) (x : ℝ) :
    deriv (kinkSubHalf m) x = kinkSubHalfDeriv m x :=
  (hasDerivAt_kinkSubHalf hm0 hmh x).deriv

theorem deriv_kinkSubHalf_pos {m : ℝ} (hm0 : 0 < m) (hmh : m < 1 / 2) (x : ℝ) :
    0 < deriv (kinkSubHalf m) x := by
  rw [deriv_kinkSubHalf hm0 hmh x]
  exact kinkSubHalfDeriv_pos hm0 hmh x

private lemma deriv_kinkSubHalf_sq {m : ℝ} (hm0 : 0 < m) (hmh : m < 1 / 2) (x : ℝ) :
    let s := (Real.cosh (2 * √(1 - 2 * m) * x))⁻¹
    deriv (kinkSubHalf m) x ^ 2 =
      8 * (1 - 2 * m) ^ 2 * s * (1 + s) /
        (1 + 2 * (1 - 8 * m + 8 * m ^ 2) * s + s ^ 2) := by
  intro s
  rw [deriv_kinkSubHalf hm0 hmh x, kinkSubHalfDeriv_def]
  set y := √(1 - 2 * m) * x
  have ht : 2 * √(1 - 2 * m) * x = 2 * y := by simp only [y]; ring
  have hs_def : s = (Real.cosh (2 * y))⁻¹ := by simp only [s, ht]
  rw [ht, hs_def]
  have hstab_pos : 0 < 1 + 2 * (1 - 8 * m + 8 * m ^ 2) * (Real.cosh (2 * y))⁻¹ +
      (Real.cosh (2 * y))⁻¹ ^ 2 := subHalf_stab_den_pos hm0 hmh _
  rw [div_pow, mul_pow, mul_pow, mul_pow, sq_sqrt hstab_pos.le]
  have hcosh2 : Real.cosh y ^ 2 = (Real.cosh (2 * y) + 1) / 2 := by
    linarith [two_mul_cosh_sq y]
  rw [hcosh2]
  have hc2_ne : Real.cosh (2 * y) ≠ 0 := (cosh_pos _).ne'
  have hstab_ne : 1 + 2 * (1 - 8 * m + 8 * m ^ 2) * (Real.cosh (2 * y))⁻¹ +
      (Real.cosh (2 * y))⁻¹ ^ 2 ≠ 0 := hstab_pos.ne'
  field_simp
  ring

private lemma two_mul_one_add_ellipticPotential_kinkSubHalf {m : ℝ} (hm0 : 0 < m)
    (hmh : m < 1 / 2) (x : ℝ) :
    let s := (Real.cosh (2 * √(1 - 2 * m) * x))⁻¹
    2 * (1 + ellipticPotential m (kinkSubHalf m x)) =
      8 * (1 - 2 * m) ^ 2 * s * (1 + s) /
        (1 + 2 * (1 - 8 * m + 8 * m ^ 2) * s + s ^ 2) := by
  intro s
  have hm1 : m < 1 := by linarith
  rw [ellipticPotential_of_ne_one hm1.ne, jacobiDn_kinkSubHalf_sq hm0 hmh x,
    jacobiCn_kinkSubHalf hm0 hmh x]
  dsimp only [s]
  set r := (Real.cosh (2 * √(1 - 2 * m) * x))⁻¹
  set A := 1 + (1 - 4 * m) * r
  set B := 1 + 2 * (1 - 8 * m + 8 * m ^ 2) * r + r ^ 2
  have hB : B ≠ 0 := (subHalf_stab_den_pos hm0 hmh r).ne'
  have hA : A ≠ 0 := (subHalf_sech_shift_pos hmh _).ne'
  have hV : ((3 - 4 * m) * r - 1) / A / (B / A ^ 2) = (((3 - 4 * m) * r - 1) * A) / B := by
    field_simp
  rw [hV]
  have hsum : 2 * (1 + (((3 - 4 * m) * r - 1) * A) / B) =
      2 * (B + ((3 - 4 * m) * r - 1) * A) / B := by
    field_simp
  rw [hsum]
  congr 1
  simp only [A, B]
  ring

/-- Self-dual Bogomolny equation `φ_K'(x) = √(2 (1 + V(φ_K(x), m)))` (`\ref{1.9}`) for
`0 < m < 1/2`. -/
theorem deriv_kinkSubHalf_eq_bogomolny {m : ℝ} (hm0 : 0 < m) (hmh : m < 1 / 2) (x : ℝ) :
    deriv (kinkSubHalf m) x = √(2 * (1 + ellipticPotential m (kinkSubHalf m x))) := by
  have hpos : 0 ≤ deriv (kinkSubHalf m) x := (deriv_kinkSubHalf_pos hm0 hmh x).le
  rw [← sqrt_sq hpos, deriv_kinkSubHalf_sq hm0 hmh x,
    two_mul_one_add_ellipticPotential_kinkSubHalf hm0 hmh x]

private lemma differentiable_kinkSubHalfDeriv {m : ℝ} (hm0 : 0 < m) (hmh : m < 1 / 2) :
    Differentiable ℝ (kinkSubHalfDeriv m) := by
  intro x
  rw [show kinkSubHalfDeriv m = fun z ↦
    4 * (1 - 2 * m) * Real.cosh (√(1 - 2 * m) * z) /
      (Real.cosh (2 * √(1 - 2 * m) * z) *
        √(1 + 2 * (1 - 8 * m + 8 * m ^ 2) * (Real.cosh (2 * √(1 - 2 * m) * z))⁻¹ +
          (Real.cosh (2 * √(1 - 2 * m) * z))⁻¹ ^ 2)) from funext (kinkSubHalfDeriv_def m)]
  have h1 : DifferentiableAt ℝ (fun z ↦ 4 * (1 - 2 * m) * Real.cosh (√(1 - 2 * m) * z)) x :=
    (Real.differentiable_cosh.differentiableAt.comp x
      (differentiableAt_id.const_mul _)).const_mul _
  have hcosh2 : DifferentiableAt ℝ (fun z ↦ Real.cosh (2 * √(1 - 2 * m) * z)) x :=
    Real.differentiable_cosh.differentiableAt.comp x (differentiableAt_id.const_mul _)
  have hsech : DifferentiableAt ℝ (fun z ↦ (Real.cosh (2 * √(1 - 2 * m) * z))⁻¹) x :=
    hcosh2.inv (cosh_pos _).ne'
  have hrad : DifferentiableAt ℝ (fun z ↦
      1 + 2 * (1 - 8 * m + 8 * m ^ 2) * (Real.cosh (2 * √(1 - 2 * m) * z))⁻¹ +
        (Real.cosh (2 * √(1 - 2 * m) * z))⁻¹ ^ 2) x :=
    ((hsech.const_mul _).const_add 1).add (hsech.pow 2)
  have hsqrt : DifferentiableAt ℝ (fun z ↦
      √(1 + 2 * (1 - 8 * m + 8 * m ^ 2) * (Real.cosh (2 * √(1 - 2 * m) * z))⁻¹ +
        (Real.cosh (2 * √(1 - 2 * m) * z))⁻¹ ^ 2)) x :=
    hrad.sqrt (subHalf_stab_den_pos hm0 hmh _).ne'
  exact h1.div (hcosh2.mul hsqrt)
    (mul_ne_zero (cosh_pos _).ne' (sqrt_pos.2 (subHalf_stab_den_pos hm0 hmh _)).ne')

/-- Differentiability of `kinkSubHalf m` for `0 < m < 1/2`. -/
theorem differentiable_kinkSubHalf {m : ℝ} (hm0 : 0 < m) (hmh : m < 1 / 2) :
    Differentiable ℝ (kinkSubHalf m) :=
  fun x ↦ (hasDerivAt_kinkSubHalf hm0 hmh x).differentiableAt

/-- Differentiability of `deriv (kinkSubHalf m)` for `0 < m < 1/2`. -/
theorem differentiable_deriv_kinkSubHalf {m : ℝ} (hm0 : 0 < m) (hmh : m < 1 / 2) :
    Differentiable ℝ (deriv (kinkSubHalf m)) := by
  have hderiv_eq : deriv (kinkSubHalf m) = kinkSubHalfDeriv m :=
    funext (deriv_kinkSubHalf hm0 hmh)
  rw [hderiv_eq]
  exact differentiable_kinkSubHalfDeriv hm0 hmh

/-- Static elliptic sine-Gordon field equation `φ_K''(x) = V'(φ_K(x), m)` (`\ref{1.1}`) for
`0 < m < 1/2`. -/
theorem deriv_deriv_kinkSubHalf {m : ℝ} (hm0 : 0 < m) (hmh : m < 1 / 2) (x : ℝ) :
    deriv (deriv (kinkSubHalf m)) x = ellipticPotentialDeriv m (kinkSubHalf m x) := by
  have hm1 : m < 1 := by linarith
  have hdiff1 := differentiable_kinkSubHalf hm0 hmh
  have hdiff2 := differentiable_deriv_kinkSubHalf hm0 hmh
  have hsq : (fun z ↦ deriv (kinkSubHalf m) z ^ 2) =
      (fun z ↦ 2 * (1 + ellipticPotential m (kinkSubHalf m z))) := by
    funext z
    rw [deriv_kinkSubHalf_eq_bogomolny hm0 hmh z, sq_sqrt]
    have hV := abs_ellipticPotential_le_one_of_le_half hm0.le hmh.le (kinkSubHalf m z)
    linarith [(abs_le.1 hV).1]
  have hlhs : HasDerivAt (fun z ↦ deriv (kinkSubHalf m) z ^ 2)
      (2 * deriv (kinkSubHalf m) x * deriv (deriv (kinkSubHalf m)) x) x := by
    simpa using (hdiff2 x).hasDerivAt.fun_pow 2
  have hrhs : HasDerivAt (fun z ↦ 2 * (1 + ellipticPotential m (kinkSubHalf m z)))
      (2 * (ellipticPotentialDeriv m (kinkSubHalf m x) * deriv (kinkSubHalf m) x)) x := by
    have hcomp := (hasDerivAt_ellipticPotential hm0.le hm1 (kinkSubHalf m x)).comp x
      (hdiff1 x).hasDerivAt
    simpa using (hcomp.const_add 1).const_mul 2
  rw [hsq] at hlhs
  have heq := hlhs.unique hrhs
  have hpos : deriv (kinkSubHalf m) x ≠ 0 := (deriv_kinkSubHalf_pos hm0 hmh x).ne'
  have hmul : 2 * deriv (kinkSubHalf m) x *
      (deriv (deriv (kinkSubHalf m)) x - ellipticPotentialDeriv m (kinkSubHalf m x)) = 0 := by
    linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero two_ne_zero hpos))

private lemma ellipticPotentialDeriv_neg {m : ℝ} (hm1 : m ≠ 1) (φ : ℝ) :
    ellipticPotentialDeriv m (-φ) = -ellipticPotentialDeriv m φ := by
  rw [ellipticPotentialDeriv_of_ne_one hm1, ellipticPotentialDeriv_of_ne_one hm1]
  simp only [jacobiSn_neg, jacobiDn_neg]
  ring

/-- Differentiability of `antikinkSubHalf m` for `0 < m < 1/2`. -/
theorem differentiable_antikinkSubHalf {m : ℝ} (hm0 : 0 < m) (hmh : m < 1 / 2) :
    Differentiable ℝ (antikinkSubHalf m) := by
  have hfun : antikinkSubHalf m = fun x ↦ -kinkSubHalf m x := funext (antikinkSubHalf_def m)
  rw [hfun]
  exact (differentiable_kinkSubHalf hm0 hmh).neg

/-- Differentiability of `deriv (antikinkSubHalf m)` for `0 < m < 1/2`. -/
theorem differentiable_deriv_antikinkSubHalf {m : ℝ} (hm0 : 0 < m) (hmh : m < 1 / 2) :
    Differentiable ℝ (deriv (antikinkSubHalf m)) := by
  have hdiff1 := differentiable_kinkSubHalf hm0 hmh
  have hdiff2 := differentiable_deriv_kinkSubHalf hm0 hmh
  have hfun : antikinkSubHalf m = fun x ↦ -kinkSubHalf m x := funext (antikinkSubHalf_def m)
  have hd1 : deriv (antikinkSubHalf m) = fun x ↦ -deriv (kinkSubHalf m) x := by
    funext x
    rw [hfun]
    exact ((hdiff1 x).hasDerivAt.neg).deriv
  rw [hd1]
  exact hdiff2.neg

/-- Static elliptic sine-Gordon field equation `(-φ_K)''(x) = V'(-φ_K(x), m)` for
`0 < m < 1/2`. -/
theorem deriv_deriv_antikinkSubHalf {m : ℝ} (hm0 : 0 < m) (hmh : m < 1 / 2) (x : ℝ) :
    deriv (deriv (antikinkSubHalf m)) x = ellipticPotentialDeriv m (antikinkSubHalf m x) := by
  have hm1 : m < 1 := by linarith
  have hdiff1 := differentiable_kinkSubHalf hm0 hmh
  have hdiff2 := differentiable_deriv_kinkSubHalf hm0 hmh
  have hfun : antikinkSubHalf m = fun x ↦ -kinkSubHalf m x := funext (antikinkSubHalf_def m)
  have hd1 : deriv (antikinkSubHalf m) = fun x ↦ -deriv (kinkSubHalf m) x := by
    funext x
    rw [hfun]
    exact ((hdiff1 x).hasDerivAt.neg).deriv
  have hd2 : HasDerivAt (fun z ↦ -deriv (kinkSubHalf m) z)
      (-deriv (deriv (kinkSubHalf m)) x) x :=
    (hdiff2 x).hasDerivAt.neg
  rw [hd1, hd2.deriv, deriv_deriv_kinkSubHalf hm0 hmh x,
    antikinkSubHalf_def, ellipticPotentialDeriv_neg hm1.ne]

/-! ### Kink Stability Potential and Nodeless Zero Mode (`\ref{1.18a}`–`\ref{1.18e}`) -/

/-- Exact rational expression for the kink stability potential `V(x) = V''(φ_K(x), m)` in terms
of `s = sech(2 √(1 - 2m) x)` for `0 < m < 1/2`. -/
theorem kinkSubHalfStabPotential_eq {m : ℝ} (hm0 : 0 < m) (hmh : m < 1 / 2) (x : ℝ) :
    let s := (Real.cosh (2 * √(1 - 2 * m) * x))⁻¹
    kinkSubHalfStabPotential m x =
      ((3 - 4 * m) * s - 1) * (1 + (1 - 4 * m) * s) *
        ((5 - 4 * m) * (1 + 2 * (1 - 8 * m + 8 * m ^ 2) * s + s ^ 2) -
          6 * (1 - m) * (1 + (1 - 4 * m) * s) ^ 2) /
        (1 + 2 * (1 - 8 * m + 8 * m ^ 2) * s + s ^ 2) ^ 2 := by
  intro s
  have hm1 : m < 1 := by linarith
  rw [kinkSubHalfStabPotential_def, ellipticPotentialSecondDeriv_of_ne_one hm1.ne,
    show jacobiDn (√m) (kinkSubHalf m x) ^ 4 = (jacobiDn (√m) (kinkSubHalf m x) ^ 2) ^ 2 by ring,
    jacobiDn_kinkSubHalf_sq hm0 hmh x, jacobiCn_kinkSubHalf hm0 hmh x]
  dsimp only [s]
  set r := (Real.cosh (2 * √(1 - 2 * m) * x))⁻¹
  set A := 1 + (1 - 4 * m) * r
  set B := 1 + 2 * (1 - 8 * m + 8 * m ^ 2) * r + r ^ 2
  have hB : B ≠ 0 := (subHalf_stab_den_pos hm0 hmh r).ne'
  have hA : A ≠ 0 := (subHalf_sech_shift_pos hmh _).ne'
  field_simp

theorem kinkSubHalfZeroMode_eq_kinkSubHalfDeriv {m : ℝ} (hm0 : 0 < m) (hmh : m < 1 / 2)
    (x : ℝ) :
    kinkSubHalfZeroMode m x = kinkSubHalfDeriv m x :=
  deriv_kinkSubHalf hm0 hmh x

/-- Nodelessness of the zero mode `η_0(x) > 0` for all `x ∈ ℝ` (`0 < m < 1/2`). -/
theorem kinkSubHalfZeroMode_pos {m : ℝ} (hm0 : 0 < m) (hmh : m < 1 / 2) (x : ℝ) :
    0 < kinkSubHalfZeroMode m x := by
  rw [kinkSubHalfZeroMode_eq_kinkSubHalfDeriv hm0 hmh x]
  exact kinkSubHalfDeriv_pos hm0 hmh x

private lemma tendsto_cosh_div_cosh_two_mul_atTop :
    Tendsto (fun y : ℝ ↦ Real.cosh y / Real.cosh (2 * y)) atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_inv_atTop_zero.comp tendsto_cosh_atTop)
    (fun y ↦ div_nonneg (cosh_pos y).le (cosh_pos (2 * y)).le)
    (fun y ↦ ?_)
  have hc1 : 1 ≤ Real.cosh y := one_le_cosh y
  have hc_pos : 0 < Real.cosh y := cosh_pos y
  have hc2 : Real.cosh y ^ 2 ≤ Real.cosh (2 * y) := by
    have : 1 ≤ Real.cosh y ^ 2 := one_le_pow₀ hc1
    linarith [two_mul_cosh_sq y]
  calc Real.cosh y / Real.cosh (2 * y)
      ≤ Real.cosh y / Real.cosh y ^ 2 :=
        div_le_div_of_nonneg_left hc_pos.le (sq_pos_of_pos hc_pos) hc2
    _ = (Real.cosh y)⁻¹ := by
        have : Real.cosh y ≠ 0 := hc_pos.ne'
        field_simp

private lemma tendsto_cosh_div_cosh_two_mul_atBot :
    Tendsto (fun y : ℝ ↦ Real.cosh y / Real.cosh (2 * y)) atBot (nhds 0) := by
  have h : (fun y : ℝ ↦ Real.cosh y / Real.cosh (2 * y)) =
      (fun y : ℝ ↦ Real.cosh (-y) / Real.cosh (2 * (-y))) := by
    funext y
    simp
  rw [h]
  exact tendsto_cosh_div_cosh_two_mul_atTop.comp tendsto_neg_atBot_atTop

/-- Vanishing of the zero mode `lim_{x → +∞} η_0(x) = 0` for `0 < m < 1/2`. -/
theorem tendsto_kinkSubHalfZeroMode_atTop {m : ℝ} (hm0 : 0 < m) (hmh : m < 1 / 2) :
    Tendsto (kinkSubHalfZeroMode m) atTop (nhds 0) := by
  have h12m : 0 < 1 - 2 * m := by linarith
  have hκ : 0 < √(1 - 2 * m) := sqrt_pos.2 h12m
  have hfun : kinkSubHalfZeroMode m = fun x ↦
      4 * (1 - 2 * m) * (Real.cosh (√(1 - 2 * m) * x) / Real.cosh (2 * (√(1 - 2 * m) * x))) /
        √(1 + 2 * (1 - 8 * m + 8 * m ^ 2) * (Real.cosh (2 * (√(1 - 2 * m) * x)))⁻¹ +
          (Real.cosh (2 * (√(1 - 2 * m) * x)))⁻¹ ^ 2) := by
    funext x
    rw [kinkSubHalfZeroMode_eq_kinkSubHalfDeriv hm0 hmh x, kinkSubHalfDeriv_def]
    have ht : 2 * √(1 - 2 * m) * x = 2 * (√(1 - 2 * m) * x) := by ring
    rw [ht]
    ring
  rw [hfun]
  have hlin1 : Tendsto (fun x : ℝ ↦ √(1 - 2 * m) * x) atTop atTop :=
    tendsto_id.const_mul_atTop hκ
  have hlin2 : Tendsto (fun x : ℝ ↦ 2 * (√(1 - 2 * m) * x)) atTop atTop :=
    hlin1.const_mul_atTop two_pos
  have hsech : Tendsto (fun x : ℝ ↦ (Real.cosh (2 * (√(1 - 2 * m) * x)))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_cosh_atTop.comp hlin2)
  have hrad : Tendsto (fun x : ℝ ↦
      1 + 2 * (1 - 8 * m + 8 * m ^ 2) * (Real.cosh (2 * (√(1 - 2 * m) * x)))⁻¹ +
        (Real.cosh (2 * (√(1 - 2 * m) * x)))⁻¹ ^ 2) atTop (nhds 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
      (hsech.const_mul (2 * (1 - 8 * m + 8 * m ^ 2)))).add (hsech.pow 2)
  have hden : Tendsto (fun x : ℝ ↦
      √(1 + 2 * (1 - 8 * m + 8 * m ^ 2) * (Real.cosh (2 * (√(1 - 2 * m) * x)))⁻¹ +
        (Real.cosh (2 * (√(1 - 2 * m) * x)))⁻¹ ^ 2)) atTop (nhds 1) := by
    have h := (continuous_sqrt.tendsto 1).comp hrad
    rwa [sqrt_one] at h
  have hnum : Tendsto (fun x : ℝ ↦
      4 * (1 - 2 * m) * (Real.cosh (√(1 - 2 * m) * x) / Real.cosh (2 * (√(1 - 2 * m) * x))))
      atTop (nhds 0) := by
    simpa using (tendsto_cosh_div_cosh_two_mul_atTop.comp hlin1).const_mul (4 * (1 - 2 * m))
  have hquot : Tendsto (fun x : ℝ ↦
      4 * (1 - 2 * m) * (Real.cosh (√(1 - 2 * m) * x) / Real.cosh (2 * (√(1 - 2 * m) * x))) /
        √(1 + 2 * (1 - 8 * m + 8 * m ^ 2) * (Real.cosh (2 * (√(1 - 2 * m) * x)))⁻¹ +
          (Real.cosh (2 * (√(1 - 2 * m) * x)))⁻¹ ^ 2)) atTop (nhds (0 / 1)) :=
    hnum.div hden one_ne_zero
  rwa [zero_div] at hquot

/-- Vanishing of the zero mode `lim_{x → -∞} η_0(x) = 0` for `0 < m < 1/2`. -/
theorem tendsto_kinkSubHalfZeroMode_atBot {m : ℝ} (hm0 : 0 < m) (hmh : m < 1 / 2) :
    Tendsto (kinkSubHalfZeroMode m) atBot (nhds 0) := by
  have heven : kinkSubHalfZeroMode m = fun x ↦ kinkSubHalfZeroMode m (-x) := by
    funext x
    rw [kinkSubHalfZeroMode_eq_kinkSubHalfDeriv hm0 hmh x,
      kinkSubHalfZeroMode_eq_kinkSubHalfDeriv hm0 hmh (-x), kinkSubHalfDeriv_def,
      kinkSubHalfDeriv_def]
    simp
  rw [heven]
  exact (tendsto_kinkSubHalfZeroMode_atTop hm0 hmh).comp tendsto_neg_atBot_atTop

/-- Zero-eigenvalue stability equation `-η_0''(x) + V(x) η_0(x) = 0` (`\ref{1.18a}`) for
`0 < m < 1/2`. -/
theorem kinkSubHalfZeroMode_stab_eq {m : ℝ} (hm0 : 0 < m) (hmh : m < 1 / 2) (x : ℝ) :
    -deriv (deriv (kinkSubHalfZeroMode m)) x +
      kinkSubHalfStabPotential m x * kinkSubHalfZeroMode m x = 0 := by
  have hm1 : m < 1 := by linarith
  have hdiff1 := differentiable_kinkSubHalf hm0 hmh
  have hmode : kinkSubHalfZeroMode m = deriv (kinkSubHalf m) :=
    funext (kinkSubHalfZeroMode_def m)
  have hd1 : deriv (kinkSubHalfZeroMode m) =
      fun z ↦ ellipticPotentialDeriv m (kinkSubHalf m z) := by
    rw [hmode]
    exact funext (deriv_deriv_kinkSubHalf hm0 hmh)
  have hd2 : HasDerivAt (deriv (kinkSubHalfZeroMode m))
      (ellipticPotentialSecondDeriv m (kinkSubHalf m x) * deriv (kinkSubHalf m) x) x := by
    rw [hd1]
    exact (hasDerivAt_ellipticPotentialDeriv hm0.le hm1 (kinkSubHalf m x)).comp x
      (hdiff1 x).hasDerivAt
  rw [hd2.deriv, kinkSubHalfStabPotential_def, kinkSubHalfZeroMode_def]
  ring

end Papers.arxiv_2604_01663
