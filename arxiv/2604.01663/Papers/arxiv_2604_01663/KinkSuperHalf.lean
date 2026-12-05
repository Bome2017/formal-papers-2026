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

public import Papers.arxiv_2604_01663.Potential
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Kink and Antikink Solutions for `1/2 < m < 1`

Formalizes Section III.C (`1/2 < m < 1`) of Khare and Saxena (`arXiv:2604.01663v1`) under
standard Lean axioms:

* the shifted self-dual potential identity `2(V(φ, m) + 1 / (2 √(m(1 - m))))` and the
  quadrature integral identity with discriminant `Δ = 4ac - b^2 = -4 < 0`
  (`(\ref{1.22})`–`(\ref{1.27})`);
* the smooth kink profile `φ_K(x)` and antikink profile `-φ_K(x)` satisfying
  `cn(φ_K(x), m) = (√m sech(t) - √(1 - m)) / (√m - √(1 - m) sech(t))` (`\ref{1.28}`–`\ref{1.29}`);
* odd symmetry `φ_K(-x) = -φ_K(x)`, vanishing at the origin `φ_K(0) = 0`, confinement strictly
  between the symmetric vacua `±φ_c`, asymptotic limits `φ_K(x) → ±φ_c` as `x → ±∞`, and the
  exponential tail bound `φ_c - φ_K(x) ≤ C exp(-κ x)` for `x ≥ 0`;
* the exact derivative `φ_K'(x) > 0`, the self-dual Bogomolny equation (`\ref{1.22}`), and the
  static elliptic sine-Gordon field equation `φ'' = V'(φ, m)` for both kink and antikink;
* the linear stability potential `V(x) = V''(φ_K(x), m)` (`\ref{1.29a}`–`\ref{1.29c}`) and its
  nodeless zero mode `η_0(x) ∝ φ_K'(x)` solving `-η_0''(x) + V(x) η_0(x) = 0` (`\ref{1.29d}`,
  `\ref{1.18a}`).

## Main declarations

* `Papers.arxiv_2604_01663.kinkSuperHalfScale`, `Papers.arxiv_2604_01663.kinkSuperHalfAmp`,
  `Papers.arxiv_2604_01663.kinkSuperHalf`, `Papers.arxiv_2604_01663.antikinkSuperHalf`,
  and `Papers.arxiv_2604_01663.kinkSuperHalfVacuum`: explicit kink/antikink profiles and vacuum.
* `Papers.arxiv_2604_01663.hasDerivAt_quadrature_gt_half`: quadrature primitive derivative
  (`(\ref{1.25})`–`(\ref{1.27})`).
* `Papers.arxiv_2604_01663.jacobiCn_kinkSuperHalf`: exact Jacobi `cn` profile (`(\ref{1.29})`).
* `Papers.arxiv_2604_01663.tendsto_kinkSuperHalf_atTop`,
  `Papers.arxiv_2604_01663.tendsto_kinkSuperHalf_atBot`, and
  `Papers.arxiv_2604_01663.kinkSuperHalf_tail_bound`: vacuum limits and exponential tail.
* `Papers.arxiv_2604_01663.deriv_kinkSuperHalf_eq_sqrt` and
  `Papers.arxiv_2604_01663.deriv_deriv_kinkSuperHalf_eq`: Bogomolny and static ODEs.
* `Papers.arxiv_2604_01663.kinkSuperHalfStabPotential`,
  `Papers.arxiv_2604_01663.kinkSuperHalfStabPotential_eq`,
  `Papers.arxiv_2604_01663.kinkSuperHalfZeroMode`, and
  `Papers.arxiv_2604_01663.kinkSuperHalfZeroMode_schrodinger`: stability potential and zero mode.

## Source correspondence

* Section III.C, Equations `(\ref{1.22})`–`(\ref{1.29d})` in
  `sghg4.tex` (`arXiv:2604.01663v1`).

## Formalization Notes

* In Eq. `(\ref{1.28})` (`sghg4.tex:398`), the spatial scale factor is printed as
  `[(2m - 1) / (m(1 - m))]^(1/4) x`; multiplying Eq. `(\ref{1.27})` by `√(2m - 1) / √m` yields
  `t = [(2m - 1)^2 / (m(1 - m))]^(1/4) x`, which is used here.
-/

public section

namespace Papers.arxiv_2604_01663

open Filter Real Set TauCeti.Real
open scoped Topology

/-! ### Definitions and Basic Symmetries -/

/-- Spatial scale `t = ((2m - 1)^2 / (m(1 - m)))^(1/4) * x` for the `1/2 < m < 1` kink
(repaired Eq. `(\ref{1.28})`). -/
@[expose] noncomputable def kinkSuperHalfScale (m x : ℝ) : ℝ :=
  ((2 * m - 1) ^ 2 / (m * (1 - m))) ^ ((1 : ℝ) / 4) * x

/-- Smooth kink amplitude `Φ(m, x) ∈ (-π, π)` for `1/2 < m < 1`. -/
@[expose] noncomputable def kinkSuperHalfAmp (m x : ℝ) : ℝ :=
  2 * arctan (√(2 * m - 1) * sinh (kinkSuperHalfScale m x) /
    ((√m - √(1 - m)) * (cosh (kinkSuperHalfScale m x) + 1)))

/-- Kink profile `φ_K(x) = F(Φ(m, x), √m)` for `1/2 < m < 1`. -/
@[expose] noncomputable def kinkSuperHalf (m x : ℝ) : ℝ :=
  legendreF (kinkSuperHalfAmp m x) (√m)

/-- Antikink profile `-φ_K(x)` for `1/2 < m < 1`. -/
@[expose] noncomputable def antikinkSuperHalf (m x : ℝ) : ℝ :=
  -kinkSuperHalf m x

/-- Positive vacuum value `φ_c = F(arccos(-√((1 - m) / m)), √m)` for `1/2 < m < 1`. -/
@[expose] noncomputable def kinkSuperHalfVacuum (m : ℝ) : ℝ :=
  legendreF (arccos (-√((1 - m) / m))) (√m)

/-- Linear stability potential `V(x) = V''(φ_K(x), m)` (`\ref{1.18b}`, `\ref{1.29a}`). -/
@[expose] noncomputable def kinkSuperHalfStabPotential (m x : ℝ) : ℝ :=
  ellipticPotentialSecondDeriv m (kinkSuperHalf m x)

/-- Nodeless translational zero mode `η_0(x)` (`\ref{1.29d}`). -/
@[expose] noncomputable def kinkSuperHalfZeroMode (m x : ℝ) : ℝ :=
  let s := (cosh (kinkSuperHalfScale m x))⁻¹
  s / √(2 * m * (1 - m) - 2 * √(m * (1 - m)) * s + (1 - 2 * m + 2 * m ^ 2) * s ^ 2)

theorem kinkSuperHalfScale_def (m x : ℝ) :
    kinkSuperHalfScale m x = ((2 * m - 1) ^ 2 / (m * (1 - m))) ^ ((1 : ℝ) / 4) * x := rfl

theorem kinkSuperHalfAmp_def (m x : ℝ) :
    kinkSuperHalfAmp m x =
      2 * arctan (√(2 * m - 1) * sinh (kinkSuperHalfScale m x) /
        ((√m - √(1 - m)) * (cosh (kinkSuperHalfScale m x) + 1))) := rfl

theorem kinkSuperHalf_def (m x : ℝ) :
    kinkSuperHalf m x = legendreF (kinkSuperHalfAmp m x) (√m) := rfl

theorem antikinkSuperHalf_def (m x : ℝ) :
    antikinkSuperHalf m x = -kinkSuperHalf m x := rfl

theorem kinkSuperHalfVacuum_def (m : ℝ) :
    kinkSuperHalfVacuum m = legendreF (arccos (-√((1 - m) / m))) (√m) := rfl

theorem kinkSuperHalfStabPotential_def (m x : ℝ) :
    kinkSuperHalfStabPotential m x = ellipticPotentialSecondDeriv m (kinkSuperHalf m x) := rfl

theorem kinkSuperHalfZeroMode_def (m x : ℝ) :
    kinkSuperHalfZeroMode m x =
      let s := (cosh (kinkSuperHalfScale m x))⁻¹
      s / √(2 * m * (1 - m) - 2 * √(m * (1 - m)) * s + (1 - 2 * m + 2 * m ^ 2) * s ^ 2) := rfl

@[simp]
theorem kinkSuperHalfScale_zero (m : ℝ) : kinkSuperHalfScale m 0 = 0 := by
  simp [kinkSuperHalfScale_def]

@[simp]
theorem kinkSuperHalfScale_neg (m x : ℝ) :
    kinkSuperHalfScale m (-x) = -kinkSuperHalfScale m x := by
  simp [kinkSuperHalfScale_def]

@[simp]
theorem kinkSuperHalfAmp_zero (m : ℝ) : kinkSuperHalfAmp m 0 = 0 := by
  simp [kinkSuperHalfAmp_def]

@[simp]
theorem kinkSuperHalfAmp_neg (m x : ℝ) :
    kinkSuperHalfAmp m (-x) = -kinkSuperHalfAmp m x := by
  simp only [kinkSuperHalfAmp_def, kinkSuperHalfScale_neg, sinh_neg, cosh_neg, mul_neg, neg_div,
    arctan_neg]

@[simp]
theorem kinkSuperHalf_zero (m : ℝ) : kinkSuperHalf m 0 = 0 := by
  simp [kinkSuperHalf_def]

@[simp]
theorem kinkSuperHalf_neg (m x : ℝ) : kinkSuperHalf m (-x) = -kinkSuperHalf m x := by
  simp [kinkSuperHalf_def, legendreF_neg]

@[simp]
theorem antikinkSuperHalf_zero (m : ℝ) : antikinkSuperHalf m 0 = 0 := by
  simp [antikinkSuperHalf_def]

@[simp]
theorem antikinkSuperHalf_neg (m x : ℝ) :
    antikinkSuperHalf m (-x) = -antikinkSuperHalf m x := by
  simp [antikinkSuperHalf_def]

/-! ### Private Algebraic Helpers for `1/2 < m < 1` -/

private noncomputable def scaleRate (m : ℝ) : ℝ :=
  ((2 * m - 1) ^ 2 / (m * (1 - m))) ^ ((1 : ℝ) / 4)

private noncomputable def stabQuad (m s : ℝ) : ℝ :=
  2 * m * (1 - m) - 2 * √(m * (1 - m)) * s + (1 - 2 * m + 2 * m ^ 2) * s ^ 2

private theorem scaleRate_pos {m : ℝ} (hmh : 1 / 2 < m) (hm1 : m < 1) :
    0 < scaleRate m := by
  have hm0 : 0 < m := by linarith
  have h1m : 0 < 1 - m := by linarith
  have h2m1 : 0 < 2 * m - 1 := by linarith
  exact rpow_pos_of_pos (div_pos (pow_pos h2m1 2) (mul_pos hm0 h1m)) _

private theorem scaleRate_sq {m : ℝ} (hmh : 1 / 2 < m) (hm1 : m < 1) :
    scaleRate m ^ 2 = (2 * m - 1) / √(m * (1 - m)) := by
  have hm0 : 0 < m := by linarith
  have h1m : 0 < 1 - m := by linarith
  have h2m1 : 0 < 2 * m - 1 := by linarith
  have hbase : 0 ≤ (2 * m - 1) ^ 2 / (m * (1 - m)) := by positivity
  rw [scaleRate, ← rpow_natCast, ← rpow_mul hbase]
  norm_num
  rw [← sqrt_eq_rpow, sqrt_div (sq_nonneg _), sqrt_sq h2m1.le]

private theorem sqrt_sub_sqrt_pos {m : ℝ} (hmh : 1 / 2 < m) (hm1 : m < 1) :
    0 < √m - √(1 - m) := by
  have h1m : 0 ≤ 1 - m := by linarith
  exact sub_pos.mpr (sqrt_lt_sqrt h1m (by linarith))

private theorem sqrt_mul_compl_pos {m : ℝ} (hmh : 1 / 2 < m) (hm1 : m < 1) :
    0 < √(m * (1 - m)) := by
  have hm0 : 0 < m := by linarith
  have h1m : 0 < 1 - m := by linarith
  exact sqrt_pos.2 (mul_pos hm0 h1m)

private theorem stabQuad_pos {m : ℝ} (hmh : 1 / 2 < m) (hm1 : m < 1) (s : ℝ) :
    0 < stabQuad m s := by
  have hm0 : 0 < m := by linarith
  have h1m : 0 < 1 - m := by linarith
  have h2m1 : 0 < 2 * m - 1 := by linarith
  have hc : 0 < 1 - 2 * m + 2 * m ^ 2 := by nlinarith
  have hsq_p : (√(m * (1 - m))) ^ 2 = m * (1 - m) := sq_sqrt (mul_pos hm0 h1m).le
  have hid : ((1 - 2 * m + 2 * m ^ 2) * s - √(m * (1 - m))) ^ 2 +
      m * (1 - m) * (2 * m - 1) ^ 2 = (1 - 2 * m + 2 * m ^ 2) * stabQuad m s := by
    dsimp [stabQuad]
    linear_combination hsq_p
  have hlhs : 0 < ((1 - 2 * m + 2 * m ^ 2) * s - √(m * (1 - m))) ^ 2 +
      m * (1 - m) * (2 * m - 1) ^ 2 := by
    positivity
  rw [hid] at hlhs
  exact pos_of_mul_pos_right hlhs hc.le

private theorem amp_ratio_sq {m : ℝ} (hmh : 1 / 2 < m) (hm1 : m < 1) (t : ℝ) :
    (√(2 * m - 1) * sinh t / ((√m - √(1 - m)) * (cosh t + 1))) ^ 2 =
      ((√m + √(1 - m)) * (cosh t - 1)) / ((√m - √(1 - m)) * (cosh t + 1)) := by
  have hm0 : 0 ≤ m := by linarith
  have h1m : 0 ≤ 1 - m := by linarith
  have h2m1 : 0 ≤ 2 * m - 1 := by linarith
  have hsub : √m - √(1 - m) ≠ 0 := (sqrt_sub_sqrt_pos hmh hm1).ne'
  have hc1 : cosh t + 1 ≠ 0 := by linarith [cosh_pos t]
  have hsinh2 : sinh t ^ 2 = (cosh t - 1) * (cosh t + 1) := by
    linear_combination -cosh_sq_sub_sinh_sq t
  have hdiff : 2 * m - 1 = (√m - √(1 - m)) * (√m + √(1 - m)) := by
    have hsm : (√m) ^ 2 = m := sq_sqrt hm0
    have hs1 : (√(1 - m)) ^ 2 = 1 - m := sq_sqrt h1m
    linear_combination -hsm + hs1
  rw [div_pow, mul_pow, sq_sqrt h2m1, hsinh2, hdiff]
  field_simp

private theorem two_mul_arctan_limit_eq_arccos {m : ℝ} (hmh : 1 / 2 < m) (hm1 : m < 1) :
    2 * arctan (√(2 * m - 1) / (√m - √(1 - m))) = arccos (-√((1 - m) / m)) := by
  have hm0 : 0 < m := by linarith
  have h1m : 0 < 1 - m := by linarith
  have h2m1 : 0 < 2 * m - 1 := by linarith
  set c := √(2 * m - 1) / (√m - √(1 - m))
  have hc_pos : 0 < c := div_pos (sqrt_pos.2 h2m1) (sqrt_sub_sqrt_pos hmh hm1)
  have h2atan_mem : 2 * arctan c ∈ Icc 0 π :=
    ⟨by positivity, by linarith [arctan_lt_pi_div_two c]⟩
  have hθc_mem : arccos (-√((1 - m) / m)) ∈ Icc 0 π :=
    ⟨arccos_nonneg _, arccos_le_pi _⟩
  refine injOn_cos h2atan_mem hθc_mem ?_
  rw [two_mul, cos_add, ← sq, ← sq, cos_sq_arctan, sin_sq_arctan]
  have h1c : 1 + c ^ 2 ≠ 0 := by positivity
  have hcos_r : 1 / (1 + c ^ 2) - c ^ 2 / (1 + c ^ 2) = (1 - c ^ 2) / (1 + c ^ 2) := by
    field_simp
  rw [hcos_r, cos_arccos]
  · have hsub_ne : √m - √(1 - m) ≠ 0 := (sqrt_sub_sqrt_pos hmh hm1).ne'
    have hsm_ne : √m ≠ 0 := (sqrt_pos.2 hm0).ne'
    have hsq1 : (√m) ^ 2 = m := sq_sqrt hm0.le
    have hsq2 : (√(1 - m)) ^ 2 = 1 - m := sq_sqrt h1m.le
    have hsq3 : (√(2 * m - 1)) ^ 2 = 2 * m - 1 := sq_sqrt h2m1.le
    have hmul : √m * √(1 - m) = √(m * (1 - m)) := (sqrt_mul hm0.le (1 - m)).symm
    have h1_sub : 1 - c ^ 2 = -2 * √(1 - m) / (√m - √(1 - m)) := by
      dsimp [c]
      rw [div_pow, hsq3]
      field_simp
      linear_combination hsq1 - hsq2
    have h1_add : 1 + c ^ 2 = 2 * √m / (√m - √(1 - m)) := by
      dsimp [c]
      rw [div_pow, hsq3]
      field_simp
      linear_combination -hsq1 + hsq2
    rw [h1_sub, h1_add, div_div_div_cancel_right₀ hsub_ne, sqrt_div h1m.le]
    field_simp
  · rw [neg_le_neg_iff, sqrt_le_one, div_le_one hm0]; linarith
  · have : 0 ≤ √((1 - m) / m) := sqrt_nonneg _; linarith

private theorem sqrt_mul_cosh_sub_sqrt_pos {m : ℝ} (hmh : 1 / 2 < m) (hm1 : m < 1) (t : ℝ) :
    0 < √m * cosh t - √(1 - m) := by
  have h1m : 0 ≤ 1 - m := by linarith
  have hlt : √(1 - m) < √m := sqrt_lt_sqrt h1m (by linarith)
  nlinarith [one_le_cosh t, sqrt_nonneg m]

private theorem den_kinkSuperHalf_pos {m : ℝ} (hmh : 1 / 2 < m) (hm1 : m < 1) (x : ℝ) :
    0 < √m - √(1 - m) * (cosh (kinkSuperHalfScale m x))⁻¹ := by
  have h1m : 0 ≤ 1 - m := by linarith
  have hlt : √(1 - m) < √m := sqrt_lt_sqrt h1m (by linarith)
  have hs_le : (cosh (kinkSuperHalfScale m x))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_cosh _)
  nlinarith [sqrt_nonneg (1 - m)]

private theorem cos_kinkSuperHalfAmp {m : ℝ} (hmh : 1 / 2 < m) (hm1 : m < 1) (x : ℝ) :
    let s := (cosh (kinkSuperHalfScale m x))⁻¹
    cos (kinkSuperHalfAmp m x) = (√m * s - √(1 - m)) / (√m - √(1 - m) * s) := by
  dsimp only
  set t := kinkSuperHalfScale m x
  set r := √(2 * m - 1) * sinh t / ((√m - √(1 - m)) * (cosh t + 1))
  have hm0 : 0 < m := by linarith
  have h1m : 0 < 1 - m := by linarith
  have hsub : 0 < √m - √(1 - m) := sqrt_sub_sqrt_pos hmh hm1
  have hc_pos : 0 < cosh t := cosh_pos t
  have hc1_pos : 0 < cosh t + 1 := by linarith
  have hcos2 : cos (2 * arctan r) = (1 - r ^ 2) / (1 + r ^ 2) := by
    rw [two_mul, cos_add, ← sq, ← sq, cos_sq_arctan, sin_sq_arctan]
    have h1r : 1 + r ^ 2 ≠ 0 := by positivity
    field_simp
  have hsub_ne : √m - √(1 - m) ≠ 0 := hsub.ne'
  have hc1_ne : cosh t + 1 ≠ 0 := hc1_pos.ne'
  have hc_ne : cosh t ≠ 0 := hc_pos.ne'
  have hden_ne : √m * cosh t - √(1 - m) ≠ 0 := (sqrt_mul_cosh_sub_sqrt_pos hmh hm1 t).ne'
  have h1_sub : 1 - r ^ 2 =
      -2 * (√(1 - m) * cosh t - √m) / ((√m - √(1 - m)) * (cosh t + 1)) := by
    rw [amp_ratio_sq hmh hm1 t]
    field_simp
    ring
  have h1_add : 1 + r ^ 2 =
      2 * (√m * cosh t - √(1 - m)) / ((√m - √(1 - m)) * (cosh t + 1)) := by
    rw [amp_ratio_sq hmh hm1 t]
    field_simp
    ring
  rw [kinkSuperHalfAmp_def, show √(2 * m - 1) * sinh t /
    ((√m - √(1 - m)) * (cosh t + 1)) = r from rfl, hcos2, h1_sub, h1_add]
  have hden2 : √m - √(1 - m) * (cosh t)⁻¹ ≠ 0 := (den_kinkSuperHalf_pos hmh hm1 x).ne'
  field_simp
  ring

private theorem sin_kinkSuperHalfAmp {m : ℝ} (hmh : 1 / 2 < m) (hm1 : m < 1) (x : ℝ) :
    let t := kinkSuperHalfScale m x
    let s := (cosh t)⁻¹
    sin (kinkSuperHalfAmp m x) = √(2 * m - 1) * tanh t / (√m - √(1 - m) * s) := by
  dsimp only
  set t := kinkSuperHalfScale m x
  set r := √(2 * m - 1) * sinh t / ((√m - √(1 - m)) * (cosh t + 1))
  have hm0 : 0 < m := by linarith
  have h1m : 0 < 1 - m := by linarith
  have hsub : 0 < √m - √(1 - m) := sqrt_sub_sqrt_pos hmh hm1
  have hc_pos : 0 < cosh t := cosh_pos t
  have hc1_pos : 0 < cosh t + 1 := by linarith
  have hsin2 : sin (2 * arctan r) = 2 * r / (1 + r ^ 2) := by
    rw [two_mul, sin_add, sin_arctan, cos_arctan]
    have hsq : √(1 + r ^ 2) ^ 2 = 1 + r ^ 2 := sq_sqrt (by positivity)
    have hr_ne : √(1 + r ^ 2) ≠ 0 := by positivity
    field_simp
    rw [hsq]
    ring
  have hsub_ne : √m - √(1 - m) ≠ 0 := hsub.ne'
  have hc1_ne : cosh t + 1 ≠ 0 := hc1_pos.ne'
  have hc_ne : cosh t ≠ 0 := hc_pos.ne'
  have hden_ne : √m * cosh t - √(1 - m) ≠ 0 := (sqrt_mul_cosh_sub_sqrt_pos hmh hm1 t).ne'
  have h1_add : 1 + r ^ 2 =
      2 * (√m * cosh t - √(1 - m)) / ((√m - √(1 - m)) * (cosh t + 1)) := by
    rw [amp_ratio_sq hmh hm1 t]
    field_simp
    ring
  rw [kinkSuperHalfAmp_def, show √(2 * m - 1) * sinh t /
    ((√m - √(1 - m)) * (cosh t + 1)) = r from rfl, hsin2, h1_add]
  have hden2 : √m - √(1 - m) * (cosh t)⁻¹ ≠ 0 := (den_kinkSuperHalf_pos hmh hm1 x).ne'
  dsimp [r]
  rw [tanh_eq_sinh_div_cosh]
  field_simp

/-! ### Quadrature Integral Identity (`\ref{1.22}`–`\ref{1.28}`) -/

/-- Discriminant `Δ = 4ac - b^2 = -4 < 0` for the quadratic `a + b u + c u^2` in
Eq. `(\ref{1.26})`. -/
theorem quadrature_discriminant_gt_half {m : ℝ} (hmh : 1 / 2 < m) (hm1 : m < 1) :
    4 * ((2 * m - 1) / m) * (-1) - (2 * √((1 - m) / m)) ^ 2 = -4 := by
  have hm0 : 0 < m := by linarith
  have h1m : 0 < 1 - m := by linarith
  rw [mul_pow, sq_sqrt (div_nonneg h1m.le hm0.le)]
  field_simp
  ring

/-- Shifted potential factorization (`\ref{1.22}`–`\ref{1.23}`): for `1/2 < m < 1`,
`2(V(φ, m) + 1 / (2 √(m(1 - m)))) = m (cn(φ, m) + √((1 - m) / m))^2 / (√(m(1 - m)) dn^2(φ, m))`. -/
theorem selfDual_shift_potential_gt_half {m : ℝ} (hmh : 1 / 2 < m) (hm1 : m < 1) (φ : ℝ) :
    2 * (ellipticPotential m φ + 1 / (2 * √(m * (1 - m)))) =
      m * (jacobiCn (√m) φ + √((1 - m) / m)) ^ 2 /
        (√(m * (1 - m)) * jacobiDn (√m) φ ^ 2) := by
  have hm0 : 0 < m := by linarith
  have hm_ne : m ≠ 0 := hm0.ne'
  have h1m : 0 < 1 - m := by linarith
  have hdn : jacobiDn (√m) φ ≠ 0 := (jacobiDn_param_pos hm0.le hm1 φ).ne'
  have hprod : √(m * (1 - m)) ≠ 0 := (sqrt_mul_compl_pos hmh hm1).ne'
  have hdn2 := jacobiDn_param_sq_eq_cn hm0.le hm1 φ
  have hsq1 : (√((1 - m) / m)) ^ 2 = (1 - m) / m := sq_sqrt (div_nonneg h1m.le hm0.le)
  have hsq_prod : √(m * (1 - m)) ^ 2 = m * (1 - m) := sq_sqrt (mul_pos hm0 h1m).le
  have hprod_rel : √((1 - m) / m) * m = √(m * (1 - m)) := by
    calc √((1 - m) / m) * m = √((1 - m) / m) * (√m * √m) := by rw [mul_self_sqrt hm0.le]
      _ = (√((1 - m) / m) * √m) * √m := by ring
      _ = √(1 - m) * √m := by
            rw [← sqrt_mul (div_nonneg h1m.le hm0.le), div_mul_cancel₀ _ hm0.ne']
      _ = √(m * (1 - m)) := by rw [mul_comm, ← sqrt_mul hm0.le (1 - m)]
  have hexp : (jacobiCn (√m) φ + √((1 - m) / m)) ^ 2 =
      jacobiCn (√m) φ ^ 2 + 2 * jacobiCn (√m) φ * √((1 - m) / m) + (1 - m) / m := by
    linear_combination hsq1
  rw [ellipticPotential_of_ne_one hm1.ne, hdn2, hexp]
  have hdn2_pos : 0 < 1 - m + m * jacobiCn (√m) φ ^ 2 := by
    rw [← hdn2]; exact pow_pos (jacobiDn_param_pos hm0.le hm1 φ) 2
  field_simp
  linear_combination -(2 * jacobiCn (√m) φ) * hprod_rel

/-- Quadrature integral derivative (`\ref{1.25}`–`\ref{1.27}`): for `1/2 < m < 1` and
`0 < u < 1 + √((1 - m) / m)`,
`H(u) = √m / √(2m - 1) * arcosh (((2m - 1) + √(m(1 - m)) u) / (m u))` has derivative
`-1 / (u * √((2m - 1) / m + 2 √((1 - m) / m) u - u ^ 2))`. -/
theorem hasDerivAt_quadrature_gt_half {m : ℝ} (hmh : 1 / 2 < m) (hm1 : m < 1) {u : ℝ}
    (hu : u ∈ Ioo 0 (1 + √((1 - m) / m))) :
    HasDerivAt
      (fun v ↦ √m / √(2 * m - 1) *
        arcosh (((2 * m - 1) + √(m * (1 - m)) * v) / (m * v)))
      (-1 / (u * √((2 * m - 1) / m + 2 * √((1 - m) / m) * u - u ^ 2))) u := by
  have hm0 : 0 < m := by linarith
  have hm_ne : m ≠ 0 := hm0.ne'
  have h1m : 0 < 1 - m := by linarith
  have h2m1 : 0 < 2 * m - 1 := by linarith
  have hu0 : 0 < u := hu.1
  have hu_ne : u ≠ 0 := hu0.ne'
  have hu_hi : u < 1 + √((1 - m) / m) := hu.2
  have hsq_rat : √((1 - m) / m) ^ 2 = (1 - m) / m := sq_sqrt (div_nonneg h1m.le hm0.le)
  have hsq_prod : √(m * (1 - m)) ^ 2 = m * (1 - m) := sq_sqrt (mul_pos hm0 h1m).le
  have hprod_rel : √((1 - m) / m) * m = √(m * (1 - m)) := by
    calc √((1 - m) / m) * m = √((1 - m) / m) * (√m * √m) := by rw [mul_self_sqrt hm0.le]
      _ = (√((1 - m) / m) * √m) * √m := by ring
      _ = √(1 - m) * √m := by
            rw [← sqrt_mul (div_nonneg h1m.le hm0.le), div_mul_cancel₀ _ hm0.ne']
      _ = √(m * (1 - m)) := by rw [mul_comm, ← sqrt_mul hm0.le (1 - m)]
  set Q := (2 * m - 1) / m + 2 * √((1 - m) / m) * u - u ^ 2
  have hQ_eq : Q = 1 - (u - √((1 - m) / m)) ^ 2 := by
    dsimp [Q]
    rw [show (u - √((1 - m) / m)) ^ 2 = u ^ 2 - 2 * u * √((1 - m) / m) + (1 - m) / m by
      linear_combination hsq_rat]
    field_simp
    ring
  have hQ_pos : 0 < Q := by
    rw [hQ_eq, sub_pos, sq_lt_one_iff_abs_lt_one, abs_lt]
    have hlt1 : √((1 - m) / m) < 1 :=
      (sqrt_lt' zero_lt_one).2 (by rw [one_pow, div_lt_one hm0]; linarith)
    constructor <;> linarith
  set w : ℝ → ℝ := fun v ↦ ((2 * m - 1) + √(m * (1 - m)) * v) / (m * v)
  have hw_sq : w u ^ 2 - 1 = (2 * m - 1) / (m * u ^ 2) * Q := by
    dsimp [w, Q]
    field_simp
    linear_combination u ^ 2 * hsq_prod - 2 * (2 * m - 1) * u * hprod_rel
  have hw_gt_one : 1 < w u := by
    have hw_pos : 0 < w u := by
      dsimp [w]
      positivity
    have hsq_gt : 1 < w u ^ 2 := by
      have : 0 < (2 * m - 1) / (m * u ^ 2) * Q := by positivity
      linarith [hw_sq]
    nlinarith
  have hw_deriv : HasDerivAt w (-(2 * m - 1) / (m * u ^ 2)) u := by
    have hnum : HasDerivAt (fun v ↦ (2 * m - 1) + √(m * (1 - m)) * v) (√(m * (1 - m))) u := by
      simpa using ((hasDerivAt_id u).const_mul (√(m * (1 - m)))).const_add (2 * m - 1)
    have hden : HasDerivAt (fun v ↦ m * v) m u := by
      simpa using (hasDerivAt_id u).const_mul m
    refine (hnum.div hden (mul_ne_zero hm_ne hu_ne)).congr_deriv ?_
    field_simp
    ring
  have hcomp := (hasDerivAt_arcosh hw_gt_one).comp u hw_deriv
  refine (hcomp.const_mul (√m / √(2 * m - 1))).congr_deriv ?_
  have hsqrt_w : √(w u ^ 2 - 1) = √(2 * m - 1) / (√m * u) * √Q := by
    rw [hw_sq, sqrt_mul (by positivity), sqrt_div (by positivity),
      sqrt_mul hm0.le, sqrt_sq hu0.le]
  rw [hsqrt_w]
  have hsm : √m ≠ 0 := (sqrt_pos.2 hm0).ne'
  have hs2 : √(2 * m - 1) ≠ 0 := (sqrt_pos.2 h2m1).ne'
  have hQ_ne : √Q ≠ 0 := (sqrt_pos.2 hQ_pos).ne'
  field_simp
  rw [sq_sqrt hm0.le, sq_sqrt h2m1.le]

/-- Inversion of the quadrature relation (`\ref{1.24}`–`\ref{1.28}`): for `1/2 < m < 1`, setting
`u = cn(φ_K(x), m) + √((1 - m) / m)` and `t = kinkSuperHalfScale m x` yields
`((2m - 1) + √(m(1 - m)) u) / (m u) = cosh t`. -/
theorem quadrature_inversion_gt_half {m : ℝ} (hmh : 1 / 2 < m) (hm1 : m < 1) (x : ℝ) :
    let u := jacobiCn (√m) (kinkSuperHalf m x) + √((1 - m) / m)
    ((2 * m - 1) + √(m * (1 - m)) * u) / (m * u) = cosh (kinkSuperHalfScale m x) := by
  have hm0 : 0 < m := by linarith
  have h1m : 0 < 1 - m := by linarith
  have h2m1 : 0 < 2 * m - 1 := by linarith
  have hk := sqrt_param_sq_lt_one hm0.le hm1
  have hcn : jacobiCn (√m) (kinkSuperHalf m x) = cos (kinkSuperHalfAmp m x) := by
    rw [kinkSuperHalf_def, jacobiCn_def, jacobiAm_legendreF hk]
  dsimp only
  rw [hcn, cos_kinkSuperHalfAmp hmh hm1 x]
  set t := kinkSuperHalfScale m x
  have hc_pos : 0 < cosh t := cosh_pos t
  have hden_pos : 0 < √m - √(1 - m) * (cosh t)⁻¹ := den_kinkSuperHalf_pos hmh hm1 x
  have hsq1 : (√m) ^ 2 = m := sq_sqrt hm0.le
  have hsq2 : (√(1 - m)) ^ 2 = 1 - m := sq_sqrt h1m.le
  have hmul : √m * √(1 - m) = √(m * (1 - m)) := (sqrt_mul hm0.le (1 - m)).symm
  have hmul_rat : √((1 - m) / m) * √m = √(1 - m) := by
    rw [← sqrt_mul (div_nonneg h1m.le hm0.le), div_mul_cancel₀ _ hm0.ne']
  have hsm_pos : 0 < √m := sqrt_pos.2 hm0
  have hu_eq : (√m * (cosh t)⁻¹ - √(1 - m)) / (√m - √(1 - m) * (cosh t)⁻¹) +
      √((1 - m) / m) = (2 * m - 1) * (cosh t)⁻¹ / (√m * (√m - √(1 - m) * (cosh t)⁻¹)) := by
    have hsm_ne : √m ≠ 0 := hsm_pos.ne'
    have hden_ne : √m - √(1 - m) * (cosh t)⁻¹ ≠ 0 := hden_pos.ne'
    have hden_ne' : √m - (cosh t)⁻¹ * √(1 - m) ≠ 0 := by linarith
    generalize hs_eq : (cosh t)⁻¹ = s at hden_ne hden_ne' ⊢
    field_simp
    linear_combination (√m - √(1 - m) * s) * hmul_rat + s * (hsq1 - hsq2)
  rw [hu_eq]
  have hm_ne : m ≠ 0 := hm0.ne'
  have hsm_ne : √m ≠ 0 := hsm_pos.ne'
  have h2m1_ne : 2 * m - 1 ≠ 0 := h2m1.ne'
  have hden_ne : √m - √(1 - m) * (cosh t)⁻¹ ≠ 0 := hden_pos.ne'
  have hc_ne : cosh t ≠ 0 := hc_pos.ne'
  have hden_cosh_ne : √m * cosh t - √(1 - m) ≠ 0 := (sqrt_mul_cosh_sub_sqrt_pos hmh hm1 t).ne'
  have hden_cosh_ne' : cosh t * √m - √(1 - m) ≠ 0 := by
    rw [mul_comm]
    exact hden_cosh_ne
  field_simp
  linear_combination cosh t * hsq1 - hmul

/-! ### Exact Jacobi Elliptic Function Profiles (`\ref{1.29}`) -/

theorem jacobiAm_kinkSuperHalf {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) (x : ℝ) :
    jacobiAm (√m) (kinkSuperHalf m x) = kinkSuperHalfAmp m x := by
  rw [kinkSuperHalf_def, jacobiAm_legendreF (sqrt_param_sq_lt_one hm0 hm1)]

/-- Exact Jacobi `cn` profile of the `1/2 < m < 1` kink (`\ref{1.29}`):
`cn(φ_K(x), m) = (√m sech(t) - √(1 - m)) / (√m - √(1 - m) sech(t))`. -/
theorem jacobiCn_kinkSuperHalf {m : ℝ} (hmh : 1 / 2 < m) (hm1 : m < 1) (x : ℝ) :
    let s := (cosh (kinkSuperHalfScale m x))⁻¹
    jacobiCn (√m) (kinkSuperHalf m x) = (√m * s - √(1 - m)) / (√m - √(1 - m) * s) := by
  have hm0 : 0 ≤ m := by linarith
  rw [jacobiCn_def, jacobiAm_kinkSuperHalf hm0 hm1 x]
  exact cos_kinkSuperHalfAmp hmh hm1 x

/-- Exact Jacobi `sn` profile of the `1/2 < m < 1` kink:
`sn(φ_K(x), m) = √(2m - 1) tanh(t) / (√m - √(1 - m) sech(t))`. -/
theorem jacobiSn_kinkSuperHalf {m : ℝ} (hmh : 1 / 2 < m) (hm1 : m < 1) (x : ℝ) :
    let t := kinkSuperHalfScale m x
    let s := (cosh t)⁻¹
    jacobiSn (√m) (kinkSuperHalf m x) = √(2 * m - 1) * tanh t / (√m - √(1 - m) * s) := by
  have hm0 : 0 ≤ m := by linarith
  rw [jacobiSn_def, jacobiAm_kinkSuperHalf hm0 hm1 x]
  exact sin_kinkSuperHalfAmp hmh hm1 x

/-- Exact Jacobi `dn` profile of the `1/2 < m < 1` kink:
`dn(φ_K(x), m) = √(2m(1 - m) - 2 √(m(1 - m)) s + (1 - 2m + 2m^2) s^2) / (√m - √(1 - m) s)`. -/
theorem jacobiDn_kinkSuperHalf {m : ℝ} (hmh : 1 / 2 < m) (hm1 : m < 1) (x : ℝ) :
    let s := (cosh (kinkSuperHalfScale m x))⁻¹
    jacobiDn (√m) (kinkSuperHalf m x) =
      √(2 * m * (1 - m) - 2 * √(m * (1 - m)) * s + (1 - 2 * m + 2 * m ^ 2) * s ^ 2) /
        (√m - √(1 - m) * s) := by
  intro s
  have hm0 : 0 < m := by linarith
  have h1m : 0 < 1 - m := by linarith
  have h2m1 : 0 < 2 * m - 1 := by linarith
  have hdn_pos := jacobiDn_param_pos hm0.le hm1 (kinkSuperHalf m x)
  have hden_pos : 0 < √m - √(1 - m) * s := den_kinkSuperHalf_pos hmh hm1 x
  have hquad_pos : 0 < stabQuad m s := stabQuad_pos hmh hm1 s
  have hdn2 := jacobiDn_param_sq hm0.le hm1 (kinkSuperHalf m x)
  rw [jacobiSn_kinkSuperHalf hmh hm1 x] at hdn2
  set t := kinkSuperHalfScale m x
  have htanh2 : tanh t ^ 2 = 1 - (cosh t)⁻¹ ^ 2 := by
    have h := one_sub_tanh_sq t
    rw [inv_pow, ← one_div]
    linarith
  have hsq1 : (√m) ^ 2 = m := sq_sqrt hm0.le
  have hsq2 : (√(1 - m)) ^ 2 = 1 - m := sq_sqrt h1m.le
  have hsq3 : (√(2 * m - 1)) ^ 2 = 2 * m - 1 := sq_sqrt h2m1.le
  have hmul : √m * √(1 - m) = √(m * (1 - m)) := (sqrt_mul hm0.le (1 - m)).symm
  have hden_ne : √m - √(1 - m) * (cosh t)⁻¹ ≠ 0 := hden_pos.ne'
  have hsq_eq : jacobiDn (√m) (kinkSuperHalf m x) ^ 2 =
      (√(stabQuad m s) / (√m - √(1 - m) * s)) ^ 2 := by
    rw [hdn2, div_pow, div_pow, sq_sqrt hquad_pos.le]
    dsimp [s]
    rw [mul_pow, hsq3, htanh2, ← mul_div_assoc]
    dsimp [stabQuad]
    have h1_eq : 1 - m * ((2 * m - 1) * (1 - (cosh t)⁻¹ ^ 2)) /
        (√m - √(1 - m) * (cosh t)⁻¹) ^ 2 =
        ((√m - √(1 - m) * (cosh t)⁻¹) ^ 2 -
          m * ((2 * m - 1) * (1 - (cosh t)⁻¹ ^ 2))) /
          (√m - √(1 - m) * (cosh t)⁻¹) ^ 2 := by
      rw [sub_div, div_self (pow_ne_zero 2 hden_ne)]
    rw [h1_eq]
    congr 1
    linear_combination hsq1 + (cosh t)⁻¹ ^ 2 * hsq2 - 2 * (cosh t)⁻¹ * hmul
  exact (sq_eq_sq₀ hdn_pos.le (div_nonneg (sqrt_nonneg _) hden_pos.le)).mp hsq_eq

/-! ### Symmetric Vacuum, Confinement Bounds, Asymptotics & Exponential Tail -/

private theorem arccos_neg_sqrt_mem_Ioo {m : ℝ} (hmh : 1 / 2 < m) (hm1 : m < 1) :
    arccos (-√((1 - m) / m)) ∈ Ioo 0 π := by
  have hm0 : 0 < m := by linarith
  have h1m : 0 < 1 - m := by linarith
  set target := -√((1 - m) / m)
  have ht_ge : -1 ≤ target := by
    dsimp [target]
    rw [neg_le_neg_iff, sqrt_le_one, div_le_one hm0]
    linarith
  have ht_le : target ≤ 1 := by
    dsimp [target]
    have : 0 ≤ √((1 - m) / m) := sqrt_nonneg _
    linarith
  have hcos : cos (arccos target) = target := cos_arccos ht_ge ht_le
  refine ⟨?_, ?_⟩
  · refine lt_of_le_of_ne (arccos_nonneg target) fun h ↦ ?_
    rw [← h, cos_zero] at hcos
    dsimp [target] at hcos
    have : 0 ≤ √((1 - m) / m) := sqrt_nonneg _
    linarith
  · refine lt_of_le_of_ne (arccos_le_pi target) fun h ↦ ?_
    rw [h, cos_pi] at hcos
    dsimp [target] at hcos
    have hlt : √((1 - m) / m) < 1 :=
      (sqrt_lt' zero_lt_one).2 (by rw [one_pow, div_lt_one hm0]; linarith)
    linarith

theorem kinkSuperHalfVacuum_pos {m : ℝ} (hmh : 1 / 2 < m) (hm1 : m < 1) :
    0 < kinkSuperHalfVacuum m := by
  have hm0 : 0 ≤ m := by linarith
  have hk := sqrt_param_sq_lt_one hm0 hm1
  rw [kinkSuperHalfVacuum_def]
  simpa [legendreF_zero] using
    (legendreFOrderIso hk).strictMono (arccos_neg_sqrt_mem_Ioo hmh hm1).1

theorem kinkSuperHalfVacuum_lt_two_mul_legendreK {m : ℝ} (hmh : 1 / 2 < m) (hm1 : m < 1) :
    kinkSuperHalfVacuum m < 2 * legendreK (√m) := by
  have hm0 : 0 ≤ m := by linarith
  have hk := sqrt_param_sq_lt_one hm0 hm1
  have h2K : 2 * legendreK (√m) = legendreF π (√m) := by
    have := legendreF_add_int_mul_pi hk 0 1
    simpa [legendreF_zero, legendreK_def] using this.symm
  rw [kinkSuperHalfVacuum_def, h2K]
  simpa using (legendreFOrderIso hk).strictMono (arccos_neg_sqrt_mem_Ioo hmh hm1).2

theorem jacobiCn_kinkSuperHalfVacuum {m : ℝ} (hmh : 1 / 2 < m) (hm1 : m < 1) :
    jacobiCn (√m) (kinkSuperHalfVacuum m) = -√((1 - m) / m) := by
  have hm0 : 0 < m := by linarith
  have h1m : 0 < 1 - m := by linarith
  have hk := sqrt_param_sq_lt_one hm0.le hm1
  rw [kinkSuperHalfVacuum_def, jacobiCn_def, jacobiAm_legendreF hk]
  refine cos_arccos ?_ ?_
  · rw [neg_le_neg_iff, sqrt_le_one, div_le_one hm0]; linarith
  · have : 0 ≤ √((1 - m) / m) := sqrt_nonneg _; linarith

theorem jacobiCn_neg_kinkSuperHalfVacuum {m : ℝ} (hmh : 1 / 2 < m) (hm1 : m < 1) :
    jacobiCn (√m) (-kinkSuperHalfVacuum m) = -√((1 - m) / m) := by
  rw [jacobiCn_neg, jacobiCn_kinkSuperHalfVacuum hmh hm1]

private theorem kinkSuperHalfAmp_mem_Ioo_vacuum {m : ℝ} (hmh : 1 / 2 < m) (hm1 : m < 1) (x : ℝ) :
    kinkSuperHalfAmp m x ∈
      Ioo (-arccos (-√((1 - m) / m))) (arccos (-√((1 - m) / m))) := by
  have hm0 : 0 < m := by linarith
  have h1m : 0 < 1 - m := by linarith
  have h2m1 : 0 < 2 * m - 1 := by linarith
  set θc := arccos (-√((1 - m) / m))
  have hθc : θc ∈ Ioo 0 π := arccos_neg_sqrt_mem_Ioo hmh hm1
  have hcos_θc : cos θc = -√((1 - m) / m) := by
    refine cos_arccos ?_ ?_
    · rw [neg_le_neg_iff, sqrt_le_one, div_le_one hm0]; linarith
    · have : 0 ≤ √((1 - m) / m) := sqrt_nonneg _; linarith
  set Φ := kinkSuperHalfAmp m x
  have hΦ_lo : -π < Φ := by
    simp only [Φ, kinkSuperHalfAmp_def]
    linarith [neg_pi_div_two_lt_arctan (√(2 * m - 1) * sinh (kinkSuperHalfScale m x) /
      ((√m - √(1 - m)) * (cosh (kinkSuperHalfScale m x) + 1)))]
  have hΦ_hi : Φ < π := by
    simp only [Φ, kinkSuperHalfAmp_def]
    linarith [arctan_lt_pi_div_two (√(2 * m - 1) * sinh (kinkSuperHalfScale m x) /
      ((√m - √(1 - m)) * (cosh (kinkSuperHalfScale m x) + 1)))]
  have hden_pos : 0 < √m - √(1 - m) * (cosh (kinkSuperHalfScale m x))⁻¹ :=
    den_kinkSuperHalf_pos hmh hm1 x
  have hcos_gt : cos θc < cos Φ := by
    rw [hcos_θc, show Φ = kinkSuperHalfAmp m x from rfl, cos_kinkSuperHalfAmp hmh hm1 x]
    refine sub_pos.mp ?_
    generalize hs_eq : (cosh (kinkSuperHalfScale m x))⁻¹ = s at hden_pos ⊢
    have hs_pos : 0 < s := by rw [← hs_eq]; exact inv_pos.2 (cosh_pos _)
    have hmul : √((1 - m) / m) * √m = √(1 - m) := by
      rw [← sqrt_mul (div_nonneg h1m.le hm0.le), div_mul_cancel₀ _ hm0.ne']
    have hsm_pos : 0 < √m := sqrt_pos.2 hm0
    have hdiff_eq : (√m * s - √(1 - m)) / (√m - √(1 - m) * s) - -√((1 - m) / m) =
        (2 * m - 1) * s / (√m * (√m - √(1 - m) * s)) := by
      have hsm_ne : √m ≠ 0 := hsm_pos.ne'
      have hden_ne : √m - √(1 - m) * s ≠ 0 := hden_pos.ne'
      have hden_ne' : √m - s * √(1 - m) ≠ 0 := by linarith
      have hsq1 : (√m) ^ 2 = m := sq_sqrt hm0.le
      have hsq2 : (√(1 - m)) ^ 2 = 1 - m := sq_sqrt h1m.le
      field_simp
      linear_combination (√m - √(1 - m) * s) * hmul + s * (hsq1 - hsq2)
    rw [hdiff_eq]
    positivity
  have habs_lt : |Φ| < θc := by
    by_contra hle
    rw [not_lt] at hle
    have habs_mem : |Φ| ∈ Icc 0 π := ⟨abs_nonneg Φ, abs_le.2 ⟨hΦ_lo.le, hΦ_hi.le⟩⟩
    have hθc_mem : θc ∈ Icc 0 π := ⟨hθc.1.le, hθc.2.le⟩
    have hanti : cos |Φ| ≤ cos θc := strictAntiOn_cos.antitoneOn hθc_mem habs_mem hle
    rw [cos_abs] at hanti
    linarith
  exact abs_lt.mp habs_lt

/-- Strict confinement `-φ_c < φ_K(x) < φ_c` between the symmetric vacua for `1/2 < m < 1`. -/
theorem kinkSuperHalf_mem_Ioo_vacuum {m : ℝ} (hmh : 1 / 2 < m) (hm1 : m < 1) (x : ℝ) :
    kinkSuperHalf m x ∈ Ioo (-kinkSuperHalfVacuum m) (kinkSuperHalfVacuum m) := by
  have hm0 : 0 ≤ m := by linarith
  have hk := sqrt_param_sq_lt_one hm0 hm1
  have hamp := kinkSuperHalfAmp_mem_Ioo_vacuum hmh hm1 x
  refine ⟨?_, ?_⟩
  · rw [kinkSuperHalfVacuum_def, ← legendreF_neg, kinkSuperHalf_def]
    simpa using (legendreFOrderIso hk).strictMono hamp.1
  · rw [kinkSuperHalfVacuum_def, kinkSuperHalf_def]
    simpa using (legendreFOrderIso hk).strictMono hamp.2

private theorem tendsto_kinkSuperHalfAmp_atTop {m : ℝ} (hmh : 1 / 2 < m) (hm1 : m < 1) :
    Tendsto (kinkSuperHalfAmp m) atTop (nhds (arccos (-√((1 - m) / m)))) := by
  have hκ : 0 < scaleRate m := scaleRate_pos hmh hm1
  have ht_top : Tendsto (kinkSuperHalfScale m) atTop atTop :=
    tendsto_id.const_mul_atTop hκ
  have hcosh_top : Tendsto (fun x ↦ cosh (kinkSuperHalfScale m x)) atTop atTop :=
    tendsto_cosh_atTop.comp ht_top
  have hinv_zero : Tendsto (fun x ↦ (cosh (kinkSuperHalfScale m x))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hcosh_top
  have htanh_one : Tendsto (fun x ↦ tanh (kinkSuperHalfScale m x)) atTop (nhds 1) :=
    tendsto_tanh_atTop.comp ht_top
  set c := √(2 * m - 1) / (√m - √(1 - m))
  have hr_eq : (fun x ↦ √(2 * m - 1) * sinh (kinkSuperHalfScale m x) /
      ((√m - √(1 - m)) * (cosh (kinkSuperHalfScale m x) + 1))) =
      fun x ↦ c * (tanh (kinkSuperHalfScale m x) / (1 + (cosh (kinkSuperHalfScale m x))⁻¹)) := by
    ext x
    have hc_ne : cosh (kinkSuperHalfScale m x) ≠ 0 := (cosh_pos _).ne'
    have hc1_ne : cosh (kinkSuperHalfScale m x) + 1 ≠ 0 :=
      by linarith [cosh_pos (kinkSuperHalfScale m x)]
    rw [tanh_eq_sinh_div_cosh]
    dsimp [c]
    field_simp
  have hr_lim : Tendsto (fun x ↦ √(2 * m - 1) * sinh (kinkSuperHalfScale m x) /
      ((√m - √(1 - m)) * (cosh (kinkSuperHalfScale m x) + 1))) atTop (nhds c) := by
    rw [hr_eq]
    have hq := (htanh_one.div
      ((tendsto_const_nhds (x := (1 : ℝ))).add hinv_zero) (by norm_num)).const_mul c
    simpa using hq
  have hamp_lim : Tendsto (kinkSuperHalfAmp m) atTop (nhds (2 * arctan c)) := by
    rw [show kinkSuperHalfAmp m = fun x ↦ 2 * arctan (√(2 * m - 1) *
        sinh (kinkSuperHalfScale m x) /
        ((√m - √(1 - m)) * (cosh (kinkSuperHalfScale m x) + 1))) from
      funext (kinkSuperHalfAmp_def m)]
    exact ((continuous_arctan.tendsto c).comp hr_lim).const_mul 2
  rwa [two_mul_arctan_limit_eq_arccos hmh hm1] at hamp_lim

/-- Asymptotic limit `φ_K(x) → +φ_c` as `x → +∞` for `1/2 < m < 1`. -/
theorem tendsto_kinkSuperHalf_atTop {m : ℝ} (hmh : 1 / 2 < m) (hm1 : m < 1) :
    Tendsto (kinkSuperHalf m) atTop (nhds (kinkSuperHalfVacuum m)) := by
  have hm0 : 0 ≤ m := by linarith
  have hk := sqrt_param_sq_lt_one hm0 hm1
  rw [kinkSuperHalfVacuum_def]
  exact ((continuous_legendreF hk).tendsto _).comp (tendsto_kinkSuperHalfAmp_atTop hmh hm1)

/-- Asymptotic limit `φ_K(x) → -φ_c` as `x → -∞` for `1/2 < m < 1`. -/
theorem tendsto_kinkSuperHalf_atBot {m : ℝ} (hmh : 1 / 2 < m) (hm1 : m < 1) :
    Tendsto (kinkSuperHalf m) atBot (nhds (-kinkSuperHalfVacuum m)) := by
  have h1 := ((tendsto_kinkSuperHalf_atTop hmh hm1).comp tendsto_neg_atBot_atTop).neg
  simpa [Function.comp_def, kinkSuperHalf_neg] using h1

/-- Asymptotic limit `-φ_K(x) → -φ_c` as `x → +∞` for `1/2 < m < 1`. -/
theorem tendsto_antikinkSuperHalf_atTop {m : ℝ} (hmh : 1 / 2 < m) (hm1 : m < 1) :
    Tendsto (antikinkSuperHalf m) atTop (nhds (-kinkSuperHalfVacuum m)) :=
  (tendsto_kinkSuperHalf_atTop hmh hm1).neg

/-- Asymptotic limit `-φ_K(x) → +φ_c` as `x → -∞` for `1/2 < m < 1`. -/
theorem tendsto_antikinkSuperHalf_atBot {m : ℝ} (hmh : 1 / 2 < m) (hm1 : m < 1) :
    Tendsto (antikinkSuperHalf m) atBot (nhds (kinkSuperHalfVacuum m)) := by
  rw [show antikinkSuperHalf m = fun x ↦ -kinkSuperHalf m x from
    funext fun x ↦ antikinkSuperHalf_def m x]
  simpa using (tendsto_kinkSuperHalf_atBot hmh hm1).neg

private theorem sub_le_mul_sub_of_hasDerivWithinAt_le {f f' : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hderiv : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (hbound : ∀ x ∈ Icc a b, 0 ≤ f' x ∧ f' x ≤ C) :
    f b - f a ≤ C * (b - a) := by
  have hnorm_bound : ∀ x ∈ Icc a b, ‖f' x‖ ≤ C := by
    intro x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hbound x hx).1]
    exact (hbound x hx).2
  have h1 := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hnorm_bound
    (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hab)] at h1
  exact (le_abs_self _).trans h1

/-- Explicit exponential kink tail bound for `x ≥ 0` and `1/2 < m < 1`:
`φ_c - φ_K(x) ≤ C * exp(-((2m - 1)^2 / (m(1 - m)))^(1/4) * x)` with explicit constant `C > 0`. -/
theorem kinkSuperHalf_sub_le_exp {m : ℝ} (hmh : 1 / 2 < m) (hm1 : m < 1) {x : ℝ} (hx : 0 ≤ x) :
    kinkSuperHalfVacuum m - kinkSuperHalf m x ≤
      (8 * (1 - m) ^ (-1 / 2 : ℝ) * (√(2 * m - 1) / (√m - √(1 - m)))) *
        Real.exp (-((2 * m - 1) ^ 2 / (m * (1 - m))) ^ ((1 : ℝ) / 4) * x) := by
  have hm0 : 0 < m := by linarith
  have h1m : 0 < 1 - m := by linarith
  have h2m1 : 0 < 2 * m - 1 := by linarith
  have hk := sqrt_param_sq_lt_one hm0.le hm1
  set θc := arccos (-√((1 - m) / m))
  set Φ := kinkSuperHalfAmp m x
  have hΦ_lt : Φ < θc := (kinkSuperHalfAmp_mem_Ioo_vacuum hmh hm1 x).2
  have h1m_pow : 0 ≤ (1 - m) ^ (-1 / 2 : ℝ) := rpow_nonneg h1m.le _
  have hF_bound : legendreF θc (√m) - legendreF Φ (√m) ≤
      (1 - m) ^ (-1 / 2 : ℝ) * (θc - Φ) := by
    refine sub_le_mul_sub_of_hasDerivWithinAt_le hΦ_lt.le
      (fun θ _ ↦ (hasDerivAt_legendreF hk θ).hasDerivWithinAt) fun θ _ ↦ ?_
    rw [sq_sqrt hm0.le]
    refine ⟨rpow_nonneg (by nlinarith [sin_sq_le_one θ]) _, ?_⟩
    simpa [sq_sqrt hm0.le] using legendreF_integrand_le hk θ
  set c := √(2 * m - 1) / (√m - √(1 - m))
  set t := kinkSuperHalfScale m x
  set r := c * (sinh t / (cosh t + 1))
  have hr_eq : Φ = 2 * arctan r := by
    simp only [Φ, kinkSuperHalfAmp_def, r, c, t]
    rw [div_mul_div_comm]
  have hθc_eq : θc = 2 * arctan c := (two_mul_arctan_limit_eq_arccos hmh hm1).symm
  have hc_pos : 0 < c := div_pos (sqrt_pos.2 h2m1) (sqrt_sub_sqrt_pos hmh hm1)
  have ht_nonneg : 0 ≤ t := mul_nonneg (scaleRate_pos hmh hm1).le hx
  have hr_le_c : r ≤ c := by
    have hsh : sinh t < cosh t + 1 := by linarith [sinh_lt_cosh t]
    have hc1 : 0 < cosh t + 1 := by linarith [cosh_pos t]
    have hdiv : sinh t / (cosh t + 1) ≤ 1 := (div_le_one hc1).2 hsh.le
    dsimp [r]
    nlinarith
  have hatan_bound : arctan c - arctan r ≤ c - r := by
    simpa using sub_le_mul_sub_of_hasDerivWithinAt_le hr_le_c
      (fun u _ ↦ (hasDerivAt_arctan u).hasDerivWithinAt) fun u _ ↦
        ⟨by positivity, div_le_one_of_le₀ (by linarith [sq_nonneg u]) (by positivity)⟩
  have hcr_bound : c - r ≤ 4 * c * Real.exp (-t) := by
    have hc_pos' : 0 < cosh t := cosh_pos t
    have hc1 : 0 < cosh t + 1 := by linarith
    have hexp_le_one : Real.exp (-t) ≤ 1 := exp_le_one_iff.2 (by linarith)
    have hnum_le : cosh t + 1 - sinh t ≤ 2 := by
      have hre : cosh t + 1 - sinh t = (cosh t - sinh t) + 1 := by ring
      rw [hre, cosh_sub_sinh]
      linarith
    have hden_ge : Real.exp t / 2 ≤ cosh t + 1 := by
      rw [cosh_eq]
      have : 0 < Real.exp (-t) := exp_pos _
      linarith
    have hquot : (cosh t + 1 - sinh t) / (cosh t + 1) ≤ 4 * Real.exp (-t) := by
      rw [div_le_iff₀ hc1]
      have hexp_mul : Real.exp (-t) * Real.exp t = 1 := by
        rw [← exp_add, neg_add_cancel, exp_zero]
      nlinarith [exp_pos (-t)]
    have hcr_eq : c - r = c * ((cosh t + 1 - sinh t) / (cosh t + 1)) := by
      dsimp [r]
      field_simp
    rw [hcr_eq]
    nlinarith
  have hθΦ : θc - Φ ≤ 8 * c * Real.exp (-t) := by
    rw [hθc_eq, hr_eq]
    linarith
  have ht_neg : -t = -((2 * m - 1) ^ 2 / (m * (1 - m))) ^ ((1 : ℝ) / 4) * x := by
    rw [show t = kinkSuperHalfScale m x from rfl, kinkSuperHalfScale_def]
    ring
  rw [kinkSuperHalfVacuum_def, kinkSuperHalf_def]
  calc legendreF θc (√m) - legendreF Φ (√m)
      ≤ (1 - m) ^ (-1 / 2 : ℝ) * (θc - Φ) := hF_bound
    _ ≤ (1 - m) ^ (-1 / 2 : ℝ) * (8 * c * Real.exp (-t)) :=
        mul_le_mul_of_nonneg_left hθΦ h1m_pow
    _ = (8 * (1 - m) ^ (-1 / 2 : ℝ) * c) *
          Real.exp (-((2 * m - 1) ^ 2 / (m * (1 - m))) ^ ((1 : ℝ) / 4) * x) := by
        rw [ht_neg]
        ring

/-- Exponential tail decay of the `1/2 < m < 1` kink as `x → +∞`. -/
theorem kinkSuperHalf_tail_bound {m : ℝ} (hmh : 1 / 2 < m) (hm1 : m < 1) :
    ∃ C, 0 < C ∧ ∀ x, 0 ≤ x →
      kinkSuperHalfVacuum m - kinkSuperHalf m x ≤
        C * Real.exp (-((2 * m - 1) ^ 2 / (m * (1 - m))) ^ ((1 : ℝ) / 4) * x) := by
  have h1m : 0 < 1 - m := by linarith
  have h2m1 : 0 < 2 * m - 1 := by linarith
  refine ⟨8 * (1 - m) ^ (-1 / 2 : ℝ) * (√(2 * m - 1) / (√m - √(1 - m))), ?_, ?_⟩
  · have h1 : 0 < (1 - m) ^ (-1 / 2 : ℝ) := rpow_pos_of_pos h1m _
    have h2 : 0 < √(2 * m - 1) / (√m - √(1 - m)) :=
      div_pos (sqrt_pos.2 h2m1) (sqrt_sub_sqrt_pos hmh hm1)
    positivity
  · intro x hx
    exact kinkSuperHalf_sub_le_exp hmh hm1 hx

/-! ### Exact Derivative, Self-Dual Bogomolny Equation (`\ref{1.22}`) & Static Field Equation -/

private theorem hasDerivAt_kinkSuperHalfScale {m : ℝ} (x : ℝ) :
    HasDerivAt (kinkSuperHalfScale m) (scaleRate m) x := by
  rw [show kinkSuperHalfScale m = fun y ↦ scaleRate m * y from
    funext fun y ↦ kinkSuperHalfScale_def m y]
  simpa using (hasDerivAt_id x).const_mul (scaleRate m)

private theorem hasDerivAt_kinkSuperHalfAmp {m : ℝ} (hmh : 1 / 2 < m) (hm1 : m < 1) (x : ℝ) :
    HasDerivAt (kinkSuperHalfAmp m)
      (√(2 * m - 1) * scaleRate m * (cosh (kinkSuperHalfScale m x))⁻¹ /
        (√m - √(1 - m) * (cosh (kinkSuperHalfScale m x))⁻¹)) x := by
  have hm0 : 0 < m := by linarith
  have h1m : 0 < 1 - m := by linarith
  have h2m1 : 0 < 2 * m - 1 := by linarith
  have hsub : 0 < √m - √(1 - m) := sqrt_sub_sqrt_pos hmh hm1
  have ht_deriv : HasDerivAt (kinkSuperHalfScale m) (scaleRate m) x :=
    hasDerivAt_kinkSuperHalfScale x
  set t := kinkSuperHalfScale m x
  have hc_pos : 0 < cosh t := cosh_pos t
  have hc1_pos : 0 < cosh t + 1 := by linarith
  have hquot_t : HasDerivAt (fun u ↦ sinh u / (cosh u + 1)) ((cosh t + 1)⁻¹) t := by
    have hq := (hasDerivAt_sinh t).div ((hasDerivAt_cosh t).add_const 1) hc1_pos.ne'
    refine hq.congr_deriv ?_
    have hch : cosh t ^ 2 - sinh t ^ 2 = 1 := cosh_sq_sub_sinh_sq t
    have hc1_ne : cosh t + 1 ≠ 0 := hc1_pos.ne'
    field_simp
    linear_combination hch
  set c := √(2 * m - 1) / (√m - √(1 - m))
  have hr_eq : (fun y ↦ √(2 * m - 1) * sinh (kinkSuperHalfScale m y) /
      ((√m - √(1 - m)) * (cosh (kinkSuperHalfScale m y) + 1))) =
      fun y ↦ c * (sinh (kinkSuperHalfScale m y) / (cosh (kinkSuperHalfScale m y) + 1)) := by
    ext y
    dsimp [c]
    rw [div_mul_div_comm]
  have hr_deriv : HasDerivAt (fun y ↦ √(2 * m - 1) * sinh (kinkSuperHalfScale m y) /
      ((√m - √(1 - m)) * (cosh (kinkSuperHalfScale m y) + 1)))
      (c * ((cosh t + 1)⁻¹ * scaleRate m)) x := by
    rw [hr_eq]
    exact ((hquot_t.comp x ht_deriv).const_mul c)
  have hamp_deriv := ((hasDerivAt_arctan _).comp x hr_deriv).const_mul 2
  rw [show (fun y ↦ 2 * (arctan ∘ fun z ↦ √(2 * m - 1) * sinh (kinkSuperHalfScale m z) /
      ((√m - √(1 - m)) * (cosh (kinkSuperHalfScale m z) + 1))) y) =
      kinkSuperHalfAmp m from funext fun y ↦ (kinkSuperHalfAmp_def m y).symm] at hamp_deriv
  refine hamp_deriv.congr_deriv ?_
  set r := √(2 * m - 1) * sinh t / ((√m - √(1 - m)) * (cosh t + 1))
  have hr2 : r ^ 2 = ((√m + √(1 - m)) * (cosh t - 1)) / ((√m - √(1 - m)) * (cosh t + 1)) :=
    amp_ratio_sq hmh hm1 t
  have hden2 : √m - √(1 - m) * (cosh t)⁻¹ ≠ 0 := (den_kinkSuperHalf_pos hmh hm1 x).ne'
  have hden_ne : √m * cosh t - √(1 - m) ≠ 0 := (sqrt_mul_cosh_sub_sqrt_pos hmh hm1 t).ne'
  have h1r : 1 + r ^ 2 ≠ 0 := by positivity
  have hden_id : (√m - √(1 - m)) * (cosh t + 1) + (√m + √(1 - m)) * (cosh t - 1) =
      2 * (√m * cosh t - √(1 - m)) := by ring
  rw [hr2]
  dsimp [c]
  field_simp
  rw [hden_id]
  field_simp

/-- Exact first derivative of the `1/2 < m < 1` kink (`\ref{1.29d}`). -/
theorem hasDerivAt_kinkSuperHalf {m : ℝ} (hmh : 1 / 2 < m) (hm1 : m < 1) (x : ℝ) :
    HasDerivAt (kinkSuperHalf m)
      (√(2 * m - 1) * ((2 * m - 1) ^ 2 / (m * (1 - m))) ^ ((1 : ℝ) / 4) *
        kinkSuperHalfZeroMode m x) x := by
  have hm0 : 0 < m := by linarith
  have hk := sqrt_param_sq_lt_one hm0.le hm1
  have hchain := (hasDerivAt_legendreF hk (kinkSuperHalfAmp m x)).comp x
    (hasDerivAt_kinkSuperHalfAmp hmh hm1 x)
  rw [show ((fun z ↦ legendreF z (√m)) ∘ kinkSuperHalfAmp m) = kinkSuperHalf m from
    funext fun y ↦ (kinkSuperHalf_def m y).symm] at hchain
  refine hchain.congr_deriv ?_
  rw [legendreF_integrand_eq_inv_sqrt, ← jacobiAm_kinkSuperHalf hm0.le hm1 x,
    ← jacobiSn_def, ← jacobiDn_def, jacobiDn_kinkSuperHalf hmh hm1 x]
  simp only [kinkSuperHalfZeroMode_def]
  dsimp only [scaleRate, stabQuad]
  have hden_pos := den_kinkSuperHalf_pos hmh hm1 x
  have hquad_pos := stabQuad_pos hmh hm1 (cosh (kinkSuperHalfScale m x))⁻¹
  generalize hs_eq : (cosh (kinkSuperHalfScale m x))⁻¹ = s at hden_pos hquad_pos ⊢
  have hden_ne : √m - √(1 - m) * s ≠ 0 := hden_pos.ne'
  have hden_ne' : √m - s * √(1 - m) ≠ 0 := by linarith
  have hq_ne : √(2 * m * (1 - m) - 2 * √(m * (1 - m)) * s + (1 - 2 * m + 2 * m ^ 2) * s ^ 2) ≠
      0 := (sqrt_pos.2 hquad_pos).ne'
  field_simp

/-- The derivative of `kinkSuperHalf m` is proportional to `kinkSuperHalfZeroMode m`
(`(\ref{1.29d})`). -/
theorem deriv_kinkSuperHalf_eq_mul_zeroMode {m : ℝ} (hmh : 1 / 2 < m) (hm1 : m < 1) (x : ℝ) :
    deriv (kinkSuperHalf m) x =
      √(2 * m - 1) * ((2 * m - 1) ^ 2 / (m * (1 - m))) ^ ((1 : ℝ) / 4) *
        kinkSuperHalfZeroMode m x :=
  (hasDerivAt_kinkSuperHalf hmh hm1 x).deriv

/-- The `1/2 < m < 1` kink is strictly increasing: `φ_K'(x) > 0`. -/
theorem deriv_kinkSuperHalf_pos {m : ℝ} (hmh : 1 / 2 < m) (hm1 : m < 1) (x : ℝ) :
    0 < deriv (kinkSuperHalf m) x := by
  have h2m1 : 0 < 2 * m - 1 := by linarith
  rw [deriv_kinkSuperHalf_eq_mul_zeroMode hmh hm1 x]
  have h1 : 0 < √(2 * m - 1) := sqrt_pos.2 h2m1
  have h2 : 0 < scaleRate m := scaleRate_pos hmh hm1
  have h3 : 0 < kinkSuperHalfZeroMode m x := by
    simp only [kinkSuperHalfZeroMode_def]
    exact div_pos (inv_pos.2 (cosh_pos _)) (sqrt_pos.2 (stabQuad_pos hmh hm1 _))
  dsimp [scaleRate] at h2
  positivity

/-- Self-dual Bogomolny equation (`\ref{1.22}`) for the `1/2 < m < 1` kink:
`φ_K'(x) = √(2 (V(φ_K(x), m) + 1 / (2 √(m(1 - m)))))`. -/
theorem deriv_kinkSuperHalf_eq_sqrt {m : ℝ} (hmh : 1 / 2 < m) (hm1 : m < 1) (x : ℝ) :
    deriv (kinkSuperHalf m) x =
      √(2 * (ellipticPotential m (kinkSuperHalf m x) + 1 / (2 * √(m * (1 - m))))) := by
  have hm0 : 0 < m := by linarith
  have h1m : 0 < 1 - m := by linarith
  have h2m1 : 0 < 2 * m - 1 := by linarith
  have hd_pos : 0 < deriv (kinkSuperHalf m) x := deriv_kinkSuperHalf_pos hmh hm1 x
  refine (sq_eq_sq₀ hd_pos.le (sqrt_nonneg _)).mp ?_
  have hpot_nonneg : 0 ≤ 2 * (ellipticPotential m (kinkSuperHalf m x) +
      1 / (2 * √(m * (1 - m)))) := by
    rw [selfDual_shift_potential_gt_half hmh hm1]
    positivity
  rw [sq_sqrt hpot_nonneg, selfDual_shift_potential_gt_half hmh hm1,
    deriv_kinkSuperHalf_eq_mul_zeroMode hmh hm1 x, jacobiCn_kinkSuperHalf hmh hm1 x,
    jacobiDn_kinkSuperHalf hmh hm1 x]
  simp only [kinkSuperHalfZeroMode_def]
  have hden_pos := den_kinkSuperHalf_pos hmh hm1 x
  have hquad_pos := stabQuad_pos hmh hm1 (cosh (kinkSuperHalfScale m x))⁻¹
  generalize hs_eq : (cosh (kinkSuperHalfScale m x))⁻¹ = s at hden_pos hquad_pos ⊢
  have hq_pos : 0 < stabQuad m s := hquad_pos
  have hq_ne : stabQuad m s ≠ 0 := hq_pos.ne'
  have hden_ne : √m - √(1 - m) * s ≠ 0 := hden_pos.ne'
  have hprod_ne : √(m * (1 - m)) ≠ 0 := (sqrt_mul_compl_pos hmh hm1).ne'
  have hsm_ne : √m ≠ 0 := (sqrt_pos.2 hm0).ne'
  have hrate2 : scaleRate m ^ 2 = (2 * m - 1) / √(m * (1 - m)) := scaleRate_sq hmh hm1
  have hsq1 : (√m) ^ 2 = m := sq_sqrt hm0.le
  have hsq2 : (√(1 - m)) ^ 2 = 1 - m := sq_sqrt h1m.le
  have hsq3 : (√(2 * m - 1)) ^ 2 = 2 * m - 1 := sq_sqrt h2m1.le
  have hmul1 : √((1 - m) / m) * √m = √(1 - m) := by
    rw [← sqrt_mul (div_nonneg h1m.le hm0.le), div_mul_cancel₀ _ hm0.ne']
  have hN : √m * (√m * s - √(1 - m) + (√m - √(1 - m) * s) * √((1 - m) / m)) =
      (2 * m - 1) * s := by
    linear_combination (√m - √(1 - m) * s) * hmul1 + s * (hsq1 - hsq2)
  have hsum : (√m * s - √(1 - m)) / (√m - √(1 - m) * s) + √((1 - m) / m) =
      (2 * m - 1) * s / (√m * (√m - √(1 - m) * s)) := by
    rw [div_add' _ _ _ hden_ne, div_eq_div_iff hden_ne (mul_ne_zero hsm_ne hden_ne)]
    linear_combination (√m - √(1 - m) * s) * hN
  change (√(2 * m - 1) * scaleRate m * (s / √(stabQuad m s))) ^ 2 =
    m * ((√m * s - √(1 - m)) / (√m - √(1 - m) * s) + √((1 - m) / m)) ^ 2 /
      (√(m * (1 - m)) * (√(stabQuad m s) / (√m - √(1 - m) * s)) ^ 2)
  rw [hsum]
  simp only [mul_pow, div_pow, hsq3, hrate2, sq_sqrt hq_pos.le, hsq1]
  have hm_ne : m ≠ 0 := hm0.ne'
  have hden_ne' : √m - s * √(1 - m) ≠ 0 := by linarith
  have hden2 : (√m - √(1 - m) * s) ^ 2 ≠ 0 := pow_ne_zero 2 hden_ne
  field_simp

/-- Self-dual Bogomolny equation (`\ref{1.22}`, minus sign) for the `1/2 < m < 1` antikink. -/
theorem deriv_antikinkSuperHalf_eq_neg_sqrt {m : ℝ} (hmh : 1 / 2 < m) (hm1 : m < 1) (x : ℝ) :
    deriv (antikinkSuperHalf m) x =
      -√(2 * (ellipticPotential m (antikinkSuperHalf m x) +
        1 / (2 * √(m * (1 - m))))) := by
  have hd : deriv (antikinkSuperHalf m) x = -deriv (kinkSuperHalf m) x := by
    rw [show antikinkSuperHalf m = fun y ↦ -kinkSuperHalf m y from
      funext fun y ↦ antikinkSuperHalf_def m y]
    exact (((hasDerivAt_kinkSuperHalf hmh hm1 x).differentiableAt).hasDerivAt.neg).deriv
  have hpot : ellipticPotential m (antikinkSuperHalf m x) =
      ellipticPotential m (kinkSuperHalf m x) := by
    rw [antikinkSuperHalf_def, ellipticPotential_of_ne_one hm1.ne,
      ellipticPotential_of_ne_one hm1.ne, jacobiCn_neg, jacobiDn_neg]
  rw [hd, hpot, deriv_kinkSuperHalf_eq_sqrt hmh hm1 x]

/-! ### Stability Potential (`\ref{1.29a}`–`\ref{1.29c}`) and Zero Mode (`\ref{1.29d}`) -/

/-- Exact stability potential `V(x) = V''(φ_K(x), m)` for `1/2 < m < 1`
(repaired Eqs. `(\ref{1.29a})`–`(\ref{1.29c})`, correcting the `s^2` coefficient in the second
numerator factor from `+(4m(1 - m) - 1)` to `-(4m(1 - m) + 1)`). -/
theorem kinkSuperHalfStabPotential_eq {m : ℝ} (hmh : 1 / 2 < m) (hm1 : m < 1) (x : ℝ) :
    let s := (cosh (kinkSuperHalfScale m x))⁻¹
    kinkSuperHalfStabPotential m x =
      ((2 * m - 1) * (√(m * (1 - m)) * (1 + s ^ 2) - s) *
        (4 * m * (1 - m) + 2 * √(m * (1 - m)) * s - (4 * m * (1 - m) + 1) * s ^ 2)) /
      (2 * m * (1 - m) - 2 * √(m * (1 - m)) * s + (1 - 2 * m + 2 * m ^ 2) * s ^ 2) ^ 2 := by
  have hm0 : 0 < m := by linarith
  have h1m : 0 < 1 - m := by linarith
  rw [kinkSuperHalfStabPotential_def, ellipticPotentialSecondDeriv_of_ne_one hm1.ne,
    jacobiCn_kinkSuperHalf hmh hm1 x, jacobiDn_kinkSuperHalf hmh hm1 x]
  dsimp only
  have hden_pos := den_kinkSuperHalf_pos hmh hm1 x
  have hquad_pos := stabQuad_pos hmh hm1 (cosh (kinkSuperHalfScale m x))⁻¹
  generalize hs_eq : (cosh (kinkSuperHalfScale m x))⁻¹ = s at hden_pos hquad_pos ⊢
  have hq_pos : 0 < stabQuad m s := hquad_pos
  have hq_ne : stabQuad m s ≠ 0 := hq_pos.ne'
  have hden_ne : √m - √(1 - m) * s ≠ 0 := hden_pos.ne'
  have hsq1 : (√m) ^ 2 = m := sq_sqrt hm0.le
  have hsq2 : (√(1 - m)) ^ 2 = 1 - m := sq_sqrt h1m.le
  have hmul : √m * √(1 - m) = √(m * (1 - m)) := (sqrt_mul hm0.le (1 - m)).symm
  change (5 - 4 * m) * ((√m * s - √(1 - m)) / (√m - √(1 - m) * s)) /
      (√(stabQuad m s) / (√m - √(1 - m) * s)) ^ 2 -
    6 * (1 - m) * ((√m * s - √(1 - m)) / (√m - √(1 - m) * s)) /
      (√(stabQuad m s) / (√m - √(1 - m) * s)) ^ 4 = _
  rw [show (√(stabQuad m s) / (√m - √(1 - m) * s)) ^ 4 =
      ((√(stabQuad m s) / (√m - √(1 - m) * s)) ^ 2) ^ 2 by ring,
    div_pow, sq_sqrt hq_pos.le, div_pow]
  have h1_eq : (5 - 4 * m) * ((√m * s - √(1 - m)) / (√m - √(1 - m) * s)) /
      (stabQuad m s / (√m - √(1 - m) * s) ^ 2) =
      ((5 - 4 * m) * (√m * s - √(1 - m)) * (√m - √(1 - m) * s) * stabQuad m s) /
        stabQuad m s ^ 2 := by
    field_simp
  have h2_eq : 6 * (1 - m) * ((√m * s - √(1 - m)) / (√m - √(1 - m) * s)) /
      (stabQuad m s ^ 2 / ((√m - √(1 - m) * s) ^ 2) ^ 2) =
      (6 * (1 - m) * (√m * s - √(1 - m)) * (√m - √(1 - m) * s) ^ 3) /
        stabQuad m s ^ 2 := by
    field_simp
  rw [h1_eq, h2_eq, ← sub_div]
  dsimp [stabQuad]
  congr 1
  have h3_1 : √m ^ 3 = m * √m := by linear_combination √m * hsq1
  have h4_1 : √m ^ 4 = m ^ 2 := by linear_combination (√m ^ 2 + m) * hsq1
  have h3_2 : √(1 - m) ^ 3 = (1 - m) * √(1 - m) := by linear_combination √(1 - m) * hsq2
  have h4_2 : √(1 - m) ^ 4 = (1 - m) ^ 2 := by
    linear_combination (√(1 - m) ^ 2 + (1 - m)) * hsq2
  rw [← hmul]
  ring_nf
  rw [h4_1, h4_2, h3_1, h3_2, hsq1, hsq2]
  ring

/-- At the kink center `x = 0`, `V(0) = V''(0, m) = 2m - 1` for `m ≠ 1`. -/
theorem kinkSuperHalfStabPotential_zero {m : ℝ} (hm1 : m ≠ 1) :
    kinkSuperHalfStabPotential m 0 = 2 * m - 1 := by
  rw [kinkSuperHalfStabPotential_def, kinkSuperHalf_zero,
    ellipticPotentialSecondDeriv_of_ne_one hm1, jacobiCn_zero, jacobiDn_zero]
  ring

/-- The zero mode `η_0(x)` is strictly positive (nodeless) everywhere on `ℝ`. -/
theorem kinkSuperHalfZeroMode_pos {m : ℝ} (hmh : 1 / 2 < m) (hm1 : m < 1) (x : ℝ) :
    0 < kinkSuperHalfZeroMode m x := by
  simp only [kinkSuperHalfZeroMode_def]
  exact div_pos (inv_pos.2 (cosh_pos _)) (sqrt_pos.2 (stabQuad_pos hmh hm1 _))

/-- Asymptotic decay `η_0(x) → 0` as `x → +∞`. -/
theorem tendsto_kinkSuperHalfZeroMode_atTop {m : ℝ} (hmh : 1 / 2 < m) (hm1 : m < 1) :
    Tendsto (kinkSuperHalfZeroMode m) atTop (nhds 0) := by
  have hm0 : 0 < m := by linarith
  have h1m : 0 < 1 - m := by linarith
  have hκ : 0 < scaleRate m := scaleRate_pos hmh hm1
  have ht_top : Tendsto (kinkSuperHalfScale m) atTop atTop := tendsto_id.const_mul_atTop hκ
  have hs_zero : Tendsto (fun x ↦ (cosh (kinkSuperHalfScale m x))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_cosh_atTop.comp ht_top)
  have hquad_lim : Tendsto (fun x ↦ stabQuad m (cosh (kinkSuperHalfScale m x))⁻¹)
      atTop (nhds (2 * m * (1 - m))) := by
    have hcont : Continuous fun s ↦ stabQuad m s := by
      dsimp [stabQuad]
      fun_prop
    have h2 : stabQuad m 0 = 2 * m * (1 - m) := by simp [stabQuad]
    rw [← h2]
    exact (hcont.tendsto 0).comp hs_zero
  have hden_lim : Tendsto (fun x ↦ √(stabQuad m (cosh (kinkSuperHalfScale m x))⁻¹))
      atTop (nhds (√(2 * m * (1 - m)))) :=
    (continuous_sqrt.tendsto _).comp hquad_lim
  have hden_ne : √(2 * m * (1 - m)) ≠ 0 := by positivity
  rw [show kinkSuperHalfZeroMode m = fun x ↦ (cosh (kinkSuperHalfScale m x))⁻¹ /
      √(stabQuad m (cosh (kinkSuperHalfScale m x))⁻¹) from
    funext fun x ↦ by simp only [kinkSuperHalfZeroMode_def, stabQuad]]
  have hdiv := hs_zero.div hden_lim hden_ne
  rwa [zero_div] at hdiv

/-- Asymptotic decay `η_0(x) → 0` as `x → -∞`. -/
theorem tendsto_kinkSuperHalfZeroMode_atBot {m : ℝ} (hmh : 1 / 2 < m) (hm1 : m < 1) :
    Tendsto (kinkSuperHalfZeroMode m) atBot (nhds 0) := by
  have heven : ∀ x, kinkSuperHalfZeroMode m (-x) = kinkSuperHalfZeroMode m x := by
    intro x
    simp [kinkSuperHalfZeroMode_def]
  have h1 := (tendsto_kinkSuperHalfZeroMode_atTop hmh hm1).comp tendsto_neg_atBot_atTop
  simpa [Function.comp_def, heven] using h1

private theorem hasDerivAt_kinkSuperHalfZeroMode {m : ℝ} (hmh : 1 / 2 < m) (hm1 : m < 1)
    (x : ℝ) :
    HasDerivAt (kinkSuperHalfZeroMode m)
      (kinkSuperHalfZeroMode m x * (-(tanh (kinkSuperHalfScale m x)) * scaleRate m +
        (√(m * (1 - m)) - (1 - 2 * m + 2 * m ^ 2) * (cosh (kinkSuperHalfScale m x))⁻¹) *
          (-(tanh (kinkSuperHalfScale m x)) * (cosh (kinkSuperHalfScale m x))⁻¹ * scaleRate m) /
          stabQuad m (cosh (kinkSuperHalfScale m x))⁻¹)) x := by
  have ht_deriv : HasDerivAt (kinkSuperHalfScale m) (scaleRate m) x :=
    hasDerivAt_kinkSuperHalfScale x
  set t := kinkSuperHalfScale m x
  have hs_deriv : HasDerivAt (fun y ↦ (cosh (kinkSuperHalfScale m y))⁻¹)
      (-tanh t * (cosh t)⁻¹ * scaleRate m) x :=
    (hasDerivAt_inv_cosh t).comp x ht_deriv
  have hq_pos : 0 < stabQuad m (cosh t)⁻¹ := stabQuad_pos hmh hm1 _
  have hpoly : HasDerivAt (fun u ↦ stabQuad m u)
      (-2 * √(m * (1 - m)) + (1 - 2 * m + 2 * m ^ 2) * (2 * (cosh t)⁻¹)) (cosh t)⁻¹ := by
    have h1 : HasDerivAt (fun u ↦ (2 * m * (1 - m) - 2 * √(m * (1 - m)) * u) +
        (1 - 2 * m + 2 * m ^ 2) * u ^ 2)
        (-(2 * √(m * (1 - m)) * 1) +
          (1 - 2 * m + 2 * m ^ 2) * (↑(2 : ℕ) * (cosh t)⁻¹ ^ (2 - 1))) (cosh t)⁻¹ :=
      (((hasDerivAt_id (cosh t)⁻¹).const_mul (2 * √(m * (1 - m)))).const_sub
        (2 * m * (1 - m))).add
        ((hasDerivAt_pow 2 (cosh t)⁻¹).const_mul (1 - 2 * m + 2 * m ^ 2))
    refine h1.congr_deriv ?_
    norm_num
  have hq_deriv := hpoly.comp x hs_deriv
  have hsqrt_deriv := HasDerivAt.sqrt hq_deriv hq_pos.ne'
  have hdiv_deriv := hs_deriv.div hsqrt_deriv (sqrt_pos.2 hq_pos).ne'
  dsimp only [Function.comp_def] at hdiv_deriv
  have hfun_eq : ((fun y ↦ (cosh (kinkSuperHalfScale m y))⁻¹) /
      (fun y ↦ √(stabQuad m (cosh (kinkSuperHalfScale m y))⁻¹))) =
      kinkSuperHalfZeroMode m :=
    funext fun y ↦ by simp only [Pi.div_apply, kinkSuperHalfZeroMode_def, stabQuad]
  rw [hfun_eq] at hdiv_deriv
  refine hdiv_deriv.congr_deriv ?_
  have hmode : kinkSuperHalfZeroMode m x = (cosh t)⁻¹ / √(stabQuad m (cosh t)⁻¹) := by
    simp only [kinkSuperHalfZeroMode_def, stabQuad, t]
  rw [hmode]
  generalize hs_eq : (cosh t)⁻¹ = s at hq_pos ⊢
  have hsq_q : √(stabQuad m s) ^ 2 = stabQuad m s := sq_sqrt hq_pos.le
  have hsqrt_ne : √(stabQuad m s) ≠ 0 := (sqrt_pos.2 hq_pos).ne'
  have hq_ne : stabQuad m s ≠ 0 := hq_pos.ne'
  field_simp
  rw [hsq_q]
  ring

/-- Differentiability of `kinkSuperHalf m` on `ℝ` for `1/2 < m < 1`. -/
theorem differentiable_kinkSuperHalf {m : ℝ} (hmh : 1 / 2 < m) (hm1 : m < 1) :
    Differentiable ℝ (kinkSuperHalf m) :=
  fun x ↦ (hasDerivAt_kinkSuperHalf hmh hm1 x).differentiableAt

/-- Differentiability of `deriv (kinkSuperHalf m)` on `ℝ` for `1/2 < m < 1`. -/
theorem differentiable_deriv_kinkSuperHalf {m : ℝ} (hmh : 1 / 2 < m) (hm1 : m < 1) :
    Differentiable ℝ (deriv (kinkSuperHalf m)) := by
  set c := √(2 * m - 1) * scaleRate m
  have hderiv_eq : deriv (kinkSuperHalf m) = fun x ↦ c * kinkSuperHalfZeroMode m x := by
    ext x
    exact deriv_kinkSuperHalf_eq_mul_zeroMode hmh hm1 x
  have hdiff_zero : Differentiable ℝ (kinkSuperHalfZeroMode m) :=
    fun x ↦ (hasDerivAt_kinkSuperHalfZeroMode hmh hm1 x).differentiableAt
  rw [hderiv_eq]
  exact hdiff_zero.const_mul c

/-- Static elliptic sine-Gordon field equation `φ_K''(x) = V'(φ_K(x), m)` for `1/2 < m < 1`. -/
theorem deriv_deriv_kinkSuperHalf_eq {m : ℝ} (hmh : 1 / 2 < m) (hm1 : m < 1) (x : ℝ) :
    deriv (deriv (kinkSuperHalf m)) x = ellipticPotentialDeriv m (kinkSuperHalf m x) := by
  have hm0 : 0 < m := by linarith
  have hdiff1 := differentiable_kinkSuperHalf hmh hm1
  have hdiff2 := differentiable_deriv_kinkSuperHalf hmh hm1
  have hsq : ∀ y, deriv (kinkSuperHalf m) y ^ 2 =
      2 * (ellipticPotential m (kinkSuperHalf m y) + 1 / (2 * √(m * (1 - m)))) := by
    intro y
    rw [deriv_kinkSuperHalf_eq_sqrt hmh hm1 y, sq_sqrt]
    rw [selfDual_shift_potential_gt_half hmh hm1]
    positivity
  have hlhs : HasDerivAt (fun y ↦ deriv (kinkSuperHalf m) y ^ 2)
      (2 * deriv (kinkSuperHalf m) x * deriv (deriv (kinkSuperHalf m)) x) x := by
    rw [show (fun y ↦ deriv (kinkSuperHalf m) y ^ 2) = deriv (kinkSuperHalf m) ^ 2 from rfl]
    simpa [mul_comm, mul_left_comm, mul_assoc] using (hdiff2 x).hasDerivAt.pow 2
  have hrhs : HasDerivAt
      (fun y ↦ 2 * (ellipticPotential m (kinkSuperHalf m y) + 1 / (2 * √(m * (1 - m)))))
      (2 * (ellipticPotentialDeriv m (kinkSuperHalf m x) * deriv (kinkSuperHalf m) x)) x :=
    (((hasDerivAt_ellipticPotential hm0.le hm1 (kinkSuperHalf m x)).comp x
      (hdiff1 x).hasDerivAt).add_const _).const_mul 2
  rw [funext hsq] at hlhs
  have heq := hlhs.unique hrhs
  have hd_ne : 2 * deriv (kinkSuperHalf m) x ≠ 0 :=
    mul_ne_zero two_ne_zero (deriv_kinkSuperHalf_pos hmh hm1 x).ne'
  have hprod : 2 * deriv (kinkSuperHalf m) x *
      (deriv (deriv (kinkSuperHalf m)) x - ellipticPotentialDeriv m (kinkSuperHalf m x)) = 0 := by
    linear_combination heq
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hd_ne)

/-- Differentiability of `antikinkSuperHalf m` on `ℝ` for `1/2 < m < 1`. -/
theorem differentiable_antikinkSuperHalf {m : ℝ} (hmh : 1 / 2 < m) (hm1 : m < 1) :
    Differentiable ℝ (antikinkSuperHalf m) := by
  rw [show antikinkSuperHalf m = fun x ↦ -kinkSuperHalf m x from
    funext fun x ↦ antikinkSuperHalf_def m x]
  exact (differentiable_kinkSuperHalf hmh hm1).neg

/-- Differentiability of `deriv (antikinkSuperHalf m)` on `ℝ` for `1/2 < m < 1`. -/
theorem differentiable_deriv_antikinkSuperHalf {m : ℝ} (hmh : 1 / 2 < m) (hm1 : m < 1) :
    Differentiable ℝ (deriv (antikinkSuperHalf m)) := by
  have hd1 : deriv (antikinkSuperHalf m) = fun x ↦ -deriv (kinkSuperHalf m) x := by
    ext x
    rw [show antikinkSuperHalf m = fun y ↦ -kinkSuperHalf m y from
      funext fun y ↦ antikinkSuperHalf_def m y]
    exact ((differentiable_kinkSuperHalf hmh hm1 x).hasDerivAt.neg).deriv
  rw [hd1]
  exact (differentiable_deriv_kinkSuperHalf hmh hm1).neg

/-- Static elliptic sine-Gordon field equation `(-φ_K)''(x) = V'(-φ_K(x), m)` for
`1/2 < m < 1`. -/
theorem deriv_deriv_antikinkSuperHalf_eq {m : ℝ} (hmh : 1 / 2 < m) (hm1 : m < 1) (x : ℝ) :
    deriv (deriv (antikinkSuperHalf m)) x = ellipticPotentialDeriv m (antikinkSuperHalf m x) := by
  have hd1 : deriv (antikinkSuperHalf m) = fun y ↦ -deriv (kinkSuperHalf m) y := by
    ext y
    rw [show antikinkSuperHalf m = fun z ↦ -kinkSuperHalf m z from
      funext fun z ↦ antikinkSuperHalf_def m z]
    exact ((differentiable_kinkSuperHalf hmh hm1 y).hasDerivAt.neg).deriv
  have hd2 : deriv (deriv (antikinkSuperHalf m)) x = -deriv (deriv (kinkSuperHalf m)) x := by
    rw [hd1]
    exact ((differentiable_deriv_kinkSuperHalf hmh hm1 x).hasDerivAt.neg).deriv
  rw [hd2, deriv_deriv_kinkSuperHalf_eq hmh hm1 x, antikinkSuperHalf_def,
    ellipticPotentialDeriv_of_ne_one hm1.ne, ellipticPotentialDeriv_of_ne_one hm1.ne,
    jacobiSn_neg, jacobiDn_neg]
  ring

theorem differentiable_kinkSuperHalfZeroMode {m : ℝ} (hmh : 1 / 2 < m) (hm1 : m < 1) :
    Differentiable ℝ (kinkSuperHalfZeroMode m) :=
  fun x ↦ (hasDerivAt_kinkSuperHalfZeroMode hmh hm1 x).differentiableAt

theorem differentiable_deriv_kinkSuperHalfZeroMode {m : ℝ} (hmh : 1 / 2 < m) (hm1 : m < 1) :
    Differentiable ℝ (deriv (kinkSuperHalfZeroMode m)) := by
  have hm0 : 0 < m := by linarith
  have h2m1 : 0 < 2 * m - 1 := by linarith
  set c := √(2 * m - 1) * scaleRate m
  have hc_ne : c ≠ 0 := (mul_pos (sqrt_pos.2 h2m1) (scaleRate_pos hmh hm1)).ne'
  have h1 := differentiable_kinkSuperHalf hmh hm1
  have h2 := differentiable_deriv_kinkSuperHalf hmh hm1
  have hzero : kinkSuperHalfZeroMode m = fun x ↦ c⁻¹ * deriv (kinkSuperHalf m) x := by
    ext x
    rw [deriv_kinkSuperHalf_eq_mul_zeroMode hmh hm1 x]
    dsimp [c, scaleRate]
    field_simp
  have hd : deriv (kinkSuperHalfZeroMode m) =
      fun x ↦ c⁻¹ * ellipticPotentialDeriv m (kinkSuperHalf m x) := by
    ext x
    rw [hzero, ((h2 x).hasDerivAt.const_mul c⁻¹).deriv, deriv_deriv_kinkSuperHalf_eq hmh hm1 x]
  rw [hd]
  intro x
  exact (((hasDerivAt_ellipticPotentialDeriv hm0.le hm1 (kinkSuperHalf m x)).comp x
    (h1 x).hasDerivAt).const_mul c⁻¹).differentiableAt

/-- Zero-mode Schrödinger / Sturm–Liouville equation (`\ref{1.18a}` with `ω_0 = 0`):
`-η_0''(x) + V(x) η_0(x) = 0`. -/
theorem kinkSuperHalfZeroMode_schrodinger {m : ℝ} (hmh : 1 / 2 < m) (hm1 : m < 1) (x : ℝ) :
    -deriv (deriv (kinkSuperHalfZeroMode m)) x +
      kinkSuperHalfStabPotential m x * kinkSuperHalfZeroMode m x = 0 := by
  have hm0 : 0 < m := by linarith
  have h2m1 : 0 < 2 * m - 1 := by linarith
  set c := √(2 * m - 1) * scaleRate m
  have hc_ne : c ≠ 0 := (mul_pos (sqrt_pos.2 h2m1) (scaleRate_pos hmh hm1)).ne'
  have h1 := differentiable_kinkSuperHalf hmh hm1
  have h2 := differentiable_deriv_kinkSuperHalf hmh hm1
  have hzero : kinkSuperHalfZeroMode m = fun y ↦ c⁻¹ * deriv (kinkSuperHalf m) y := by
    ext y
    rw [deriv_kinkSuperHalf_eq_mul_zeroMode hmh hm1 y]
    dsimp [c, scaleRate]
    field_simp
  have hd1 : deriv (kinkSuperHalfZeroMode m) =
      fun y ↦ c⁻¹ * deriv (deriv (kinkSuperHalf m)) y := by
    ext y
    rw [hzero]
    exact ((h2 y).hasDerivAt.const_mul c⁻¹).deriv
  have hd2_eq : deriv (deriv (kinkSuperHalf m)) =
      fun y ↦ ellipticPotentialDeriv m (kinkSuperHalf m y) :=
    funext (deriv_deriv_kinkSuperHalf_eq hmh hm1)
  have hd3 : HasDerivAt (deriv (deriv (kinkSuperHalf m)))
      (ellipticPotentialSecondDeriv m (kinkSuperHalf m x) * deriv (kinkSuperHalf m) x) x := by
    rw [hd2_eq]
    exact (hasDerivAt_ellipticPotentialDeriv hm0.le hm1 (kinkSuperHalf m x)).comp x
      (h1 x).hasDerivAt
  have hd2_zero : deriv (deriv (kinkSuperHalfZeroMode m)) x =
      c⁻¹ * (ellipticPotentialSecondDeriv m (kinkSuperHalf m x) * deriv (kinkSuperHalf m) x) := by
    rw [hd1]
    exact (hd3.const_mul c⁻¹).deriv
  rw [hd2_zero, kinkSuperHalfStabPotential_def, deriv_kinkSuperHalf_eq_mul_zeroMode hmh hm1 x]
  dsimp [c, scaleRate]
  field_simp
  ring

end Papers.arxiv_2604_01663
