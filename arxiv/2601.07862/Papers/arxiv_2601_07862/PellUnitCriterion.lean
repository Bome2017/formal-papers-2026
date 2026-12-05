module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Calderon, Nikita Kalinin, "Weighted
   error-sum identities for periodic continued fractions and their generalizations",
   arXiv:2601.07862 (v2), https://arxiv.org/abs/2601.07862. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_07862.AlgebraicUnits

import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Pell Equation Solutions and Supplementary Unit Criterion

Formalization of the second half of Section 3 (`\label{s3}`, `lines 846–921`) of Kevin Calderon
and Nikita Kalinin, *Weighted error-sum identities for periodic continued fractions and their
generalizations* (`FQtemplate25g.tex`, `arXiv:2601.07862v2`,
updated `2026-08-03`), together with supplementary unit-criterion results for pure periodicity:

1. **Pell equation recovery (`FQtemplate25g.tex` lines 846–920)**:
   - Rational and integral Pell equation solutions (`pell_eq_of_periodUnit`,
     `pell_int_pow_of_periodUnit`, `table_pell_int_pow_solutions`) for `ξ = c₀ + c₁ √d`
     (`c₀, c₁ : ℚ`), and integral-basis power solutions at `u ^ 3` for Table Row 3
     (`ξ = (1 + √5) / 2`, `goldenRatio_pell_cube_int_pow_solutions`).
2. **Supplementary unit criterion for pure periodicity**:
   - `isPurelyPeriodicWith_implies_periodUnit_isUnit`: forward unit property for purely
     `N`-periodic continued fractions (`Real.periodUnit ξ N ∈ (𝓞 ℚ(ξ))ˣ` with norm `(-1)^N`).
   - `isPurelyPeriodic_of_periodCandidate_isUnit_two_le` and
     `isPurelyPeriodic_of_periodCandidate_abs_norm_eq_one`: converse unit criterion for `N ≥ 2`
     (including `N = 2, a₁ = 1` via the integral trace `u + ū ∈ ℤ`).

## Main declarations

- `Papers.arxiv_2601_07862.pell_eq_of_periodUnit`
- `Papers.arxiv_2601_07862.pell_int_pow_of_periodUnit`
- `Papers.arxiv_2601_07862.table_pell_int_pow_solutions`
- `Papers.arxiv_2601_07862.goldenRatio_pell_cube_int_pow_solutions`
- `Papers.arxiv_2601_07862.isPurelyPeriodicWith_implies_periodUnit_isUnit`
- `Papers.arxiv_2601_07862.isPurelyPeriodic_of_periodCandidate_isUnit_two_le`
- `Papers.arxiv_2601_07862.isPurelyPeriodic_of_periodCandidate_abs_norm_eq_one`

## Source correspondence

All references are to `FQtemplate25g.tex` (`arXiv:2601.07862v2`,
updated `2026-08-03`), Section 3 (`\label{s3}`, lines 846–921):
- Pell equation recovery and Table Rows 1, 2, 4, 5 (`lines 846–920`): `pell_eq_of_periodUnit`,
  `pell_int_pow_of_periodUnit`, `table_pell_int_pow_solutions`.
- Table Row 3 integral-basis powers (`lines 864–868, 906–920`):
  `goldenRatio_pell_cube_int_pow_solutions`.
- Supplementary unit-criterion results: `isPurelyPeriodicWith_implies_periodUnit_isUnit`,
  `isPurelyPeriodic_of_periodCandidate_isUnit_two_le`,
  `isPurelyPeriodic_of_periodCandidate_abs_norm_eq_one`.
-/

public section

namespace Papers.arxiv_2601_07862

open scoped NumberField

private lemma not_isSquare_of_irrational_sqrt {d : ℕ} (h : Irrational √(d : ℝ)) : ¬ IsSquare d :=
  _root_.irrational_sqrt_natCast_iff.mp h

private lemma table_unit_and_norm {ξ : ℝ} {N : ℕ} (hper : Real.IsPurelyPeriodicWith ξ N) :
    let K := IntermediateField.adjoin ℚ ({ξ} : Set ℝ)
    ∃ uO : (𝓞 K)ˣ,
      (((uO : 𝓞 K) : K) : ℝ) = Real.periodUnit ξ N ∧
        Algebra.norm ℚ ((uO : 𝓞 K) : K) = (-1 : ℚ) ^ N := by
  intro K
  have hqi : Real.IsQuadraticIrrational ξ :=
    Real.IsPurelyPeriodic.isQuadraticIrrational ⟨N, hper⟩
  let uM := (Real.isUnit_periodUnit_multiplierSubring hper).unit
  let uO : (𝓞 K)ˣ := Real.multiplierUnitsToFieldUnits hqi uM
  exact ⟨uO, Real.coe_multiplierUnitsToFieldUnits hqi uM,
    Real.norm_periodUnit_eq_neg_one_pow hper hqi⟩

/-! ### 1. Pell Equation Solutions (`FQtemplate25g.tex` lines 846–920) -/

section PellEquation

private lemma ratSqrt_conj_eq_of_rat {ξ : ℝ} {d : ℕ} {c₀ c₁ : ℚ}
    (hd : ¬ IsSquare d) (hξ : ξ = (c₀ : ℝ) + (c₁ : ℝ) * √(d : ℝ))
    (hirr : Irrational ξ) (hqi : Real.IsQuadraticIrrational ξ) :
    hqi.conj = (c₀ : ℝ) - (c₁ : ℝ) * √(d : ℝ) := by
  have hx : Real.IsRatSqrt d ξ := Real.isRatSqrt_iff.mpr ⟨c₀, c₁, hξ⟩
  have hsqrt_part : hx.sqrtPart = c₁ := hx.sqrtPart_eq_of_eq hd hξ
  have hne : hx.sqrtPart ≠ 0 := by
    intro h0
    rw [h0] at hsqrt_part
    rw [← hsqrt_part, Rat.cast_zero, zero_mul, add_zero] at hξ
    exact hirr ⟨c₀, hξ.symm⟩
  obtain ⟨hqi', hconj'⟩ := Real.IsQuadraticIrrational.conj_eq_ratSqrt_conj hd hx hne
  rw [Real.IsQuadraticIrrational.conj_eq_of_eq hqi hqi' rfl, hconj',
    hx.conj_eq_of_eq hd (a := c₀) (b := c₁) hξ]

private lemma pell_pow_int_decomp (x y : ℤ) (d n : ℕ) :
    ∃ a b : ℤ,
      ((x : ℝ) + (y : ℝ) * √(d : ℝ)) ^ n = (a : ℝ) + (b : ℝ) * √(d : ℝ) ∧
        ((x : ℝ) - (y : ℝ) * √(d : ℝ)) ^ n = (a : ℝ) - (b : ℝ) * √(d : ℝ) := by
  have hsq : √(d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt d.cast_nonneg
  induction n with
  | zero => exact ⟨1, 0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨a, b, ha, hb⟩ := ih
    refine ⟨x * a + (d : ℤ) * y * b, x * b + y * a, ?_, ?_⟩
    · rw [pow_succ, ha]; push_cast; linear_combination (y : ℝ) * (b : ℝ) * hsq
    · rw [pow_succ, hb]; push_cast; linear_combination (y : ℝ) * (b : ℝ) * hsq

private lemma periodUnit_mul_conj_cfDenZ {ξ : ℝ} {N : ℕ} (hper : Real.IsPurelyPeriodicWith ξ N)
    (hqi : Real.IsQuadraticIrrational ξ) :
    Real.periodUnit ξ N * ((cfDenZ ξ ((N : ℤ) - 1) : ℝ) * hqi.conj +
      (cfDenZ ξ ((N : ℤ) - 2) : ℝ)) = (-1 : ℝ) ^ N := by
  have hmul := Real.periodUnit_mul_conj hper hqi
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hper.period_pos
  have h1 : (cfDenZ ξ ((N : ℤ) - 1) : ℝ) = (Dynamics.convDenPred ξ N : ℝ) := by
    rw [show (N : ℤ) - 1 = (m : ℤ) by omega, cfDenZ_natCast, hm, Dynamics.convDenPred_succ]
    push_cast; rfl
  have h2 : (cfDenZ ξ ((N : ℤ) - 2) : ℝ) = (Dynamics.convDenPred ξ (N - 1) : ℝ) := by
    rw [show (N : ℤ) - 2 = (m : ℤ) - 1 by omega]
    cases m with
    | zero => rw [show N - 1 = 0 by omega, Dynamics.convDenPred_zero]; simp
    | succ k =>
      rw [show N - 1 = k + 1 by omega, Dynamics.convDenPred_succ,
        show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega, cfDenZ_natCast]
      push_cast; rfl
  rwa [← h1, ← h2] at hmul

/-- **Pell equation recovery over `ℚ(√d)`** (`FQtemplate25g.tex` lines 885–920): for any purely
`N`-periodic `ξ = c₀ + c₁ √d` (`c₀, c₁ : ℚ`, `¬ IsSquare d`), `x = k_{N-1} c₀ + k_{N-2} ∈ ℚ` and
`y = k_{N-1} c₁ ∈ ℚ` satisfy `x ^ 2 - d * y ^ 2 = (-1) ^ N`, and `x_n = (u^n + ū^n) / 2` and
`y_n = (u^n - ū^n) / (2 √d)` satisfy `x_n ^ 2 - d * y_n ^ 2 = ((-1)^N)^n` for all `n : ℕ`. -/
theorem pell_eq_of_periodUnit {ξ : ℝ} {d N : ℕ} {c₀ c₁ : ℚ}
    (hd : ¬ IsSquare d) (hξ : ξ = (c₀ : ℝ) + (c₁ : ℝ) * √(d : ℝ))
    (hper : Real.IsPurelyPeriodicWith ξ N) :
    let x : ℚ := (cfDenZ ξ ((N : ℤ) - 1) : ℚ) * c₀ + (cfDenZ ξ ((N : ℤ) - 2) : ℚ)
    let y : ℚ := (cfDenZ ξ ((N : ℤ) - 1) : ℚ) * c₁
    let hqi : Real.IsQuadraticIrrational ξ :=
      Real.IsPurelyPeriodic.isQuadraticIrrational ⟨N, hper⟩
    let u : ℝ := Real.periodUnit ξ N
    let ubar : ℝ := (cfDenZ ξ ((N : ℤ) - 1) : ℝ) * hqi.conj +
      (cfDenZ ξ ((N : ℤ) - 2) : ℝ)
    x ^ 2 - (d : ℚ) * y ^ 2 = (-1 : ℚ) ^ N ∧
      ∀ n : ℕ,
        let xn : ℝ := (u ^ n + ubar ^ n) / 2
        let yn : ℝ := (u ^ n - ubar ^ n) / (2 * √(d : ℝ))
        xn ^ 2 - (d : ℝ) * yn ^ 2 = ((-1 : ℝ) ^ N) ^ n := by
  intro x y hqi u ubar
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ hd (h0 ▸ ⟨0, by simp⟩)
  have hsq_pos : 0 < √(d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd_pos)
  have hsq : √(d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt d.cast_nonneg
  have hconj := ratSqrt_conj_eq_of_rat hd hξ hper.irrational hqi
  have hu_eq : u = (x : ℝ) + (y : ℝ) * √(d : ℝ) := by
    dsimp only [u, x, y]
    rw [periodUnit_eq_cfDenZ ξ hper.period_pos]
    push_cast
    linear_combination (cfDenZ ξ ((N : ℤ) - 1) : ℝ) * hξ
  have hubar_eq : ubar = (x : ℝ) - (y : ℝ) * √(d : ℝ) := by
    dsimp only [ubar, x, y]; rw [hconj]; push_cast; ring
  have hmul_conj : u * ubar = (-1 : ℝ) ^ N := periodUnit_mul_conj_cfDenZ hper hqi
  have hpell_real : ((x ^ 2 - (d : ℚ) * y ^ 2 : ℚ) : ℝ) = (((-1 : ℚ) ^ N : ℚ) : ℝ) := by
    push_cast
    calc (x : ℝ) ^ 2 - (d : ℝ) * (y : ℝ) ^ 2
        = ((x : ℝ) + (y : ℝ) * √(d : ℝ)) * ((x : ℝ) - (y : ℝ) * √(d : ℝ)) := by
          linear_combination (y : ℝ) ^ 2 * hsq
      _ = u * ubar := by rw [hu_eq, hubar_eq]
      _ = ((-1 : ℝ) ^ N) := hmul_conj
  refine ⟨Rat.cast_injective hpell_real, fun n ↦ ?_⟩
  intro xn yn
  have hne : (2 * √(d : ℝ)) ≠ 0 := by positivity
  calc xn ^ 2 - (d : ℝ) * yn ^ 2
      = ((u ^ n + ubar ^ n) / 2) ^ 2 -
          (√(d : ℝ)) ^ 2 * ((u ^ n - ubar ^ n) / (2 * √(d : ℝ))) ^ 2 := by
        dsimp only [xn, yn]; rw [hsq]
    _ = (u * ubar) ^ n := by rw [mul_pow]; field_simp [hne]; ring
    _ = ((-1 : ℝ) ^ N) ^ n := by rw [hmul_conj]

/-- **Integer Pell power solutions** (`FQtemplate25g.tex` lines 885–920): whenever
`ξ = c₀ + c₁ √d` (`c₀, c₁ : ℚ`, `¬ IsSquare d`) is purely `N`-periodic and `u = x + y √d` has
integer coordinates `x, y ∈ ℤ`, all power combinations `(u^n + ū^n) / 2` and
`(u^n - ū^n) / (2 √d)` are integers solving `a ^ 2 - d * b ^ 2 = ((-1) ^ N) ^ n`. -/
theorem pell_int_pow_of_periodUnit {ξ : ℝ} {d N : ℕ} {c₀ c₁ : ℚ}
    (hd : ¬ IsSquare d) (hξ : ξ = (c₀ : ℝ) + (c₁ : ℝ) * √(d : ℝ))
    (hper : Real.IsPurelyPeriodicWith ξ N)
    (hxZ : ∃ xZ : ℤ, (xZ : ℚ) = (cfDenZ ξ ((N : ℤ) - 1) : ℚ) * c₀ + (cfDenZ ξ ((N : ℤ) - 2) : ℚ))
    (hyZ : ∃ yZ : ℤ, (yZ : ℚ) = (cfDenZ ξ ((N : ℤ) - 1) : ℚ) * c₁)
    (n : ℕ) :
    let hqi : Real.IsQuadraticIrrational ξ :=
      Real.IsPurelyPeriodic.isQuadraticIrrational ⟨N, hper⟩
    let u : ℝ := Real.periodUnit ξ N
    let ubar : ℝ := (cfDenZ ξ ((N : ℤ) - 1) : ℝ) * hqi.conj +
      (cfDenZ ξ ((N : ℤ) - 2) : ℝ)
    ∃ a b : ℤ,
      (a : ℝ) = (u ^ n + ubar ^ n) / 2 ∧
        (b : ℝ) = (u ^ n - ubar ^ n) / (2 * √(d : ℝ)) ∧
        a ^ 2 - (d : ℤ) * b ^ 2 = ((-1 : ℤ) ^ N) ^ n := by
  intro hqi u ubar
  obtain ⟨xZ, hxZ_eq⟩ := hxZ
  obtain ⟨yZ, hyZ_eq⟩ := hyZ
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ hd (h0 ▸ ⟨0, by simp⟩)
  have hsq_pos : 0 < √(d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd_pos)
  have hconj := ratSqrt_conj_eq_of_rat hd hξ hper.irrational hqi
  have hu_eq : u = (xZ : ℝ) + (yZ : ℝ) * √(d : ℝ) := by
    have hxR : (xZ : ℝ) = (cfDenZ ξ ((N : ℤ) - 1) : ℝ) * (c₀ : ℝ) +
        (cfDenZ ξ ((N : ℤ) - 2) : ℝ) := by exact_mod_cast hxZ_eq
    have hyR : (yZ : ℝ) = (cfDenZ ξ ((N : ℤ) - 1) : ℝ) * (c₁ : ℝ) := by exact_mod_cast hyZ_eq
    dsimp only [u]
    rw [periodUnit_eq_cfDenZ ξ hper.period_pos, hxR, hyR]
    linear_combination (cfDenZ ξ ((N : ℤ) - 1) : ℝ) * hξ
  have hubar_eq : ubar = (xZ : ℝ) - (yZ : ℝ) * √(d : ℝ) := by
    have hxR : (xZ : ℝ) = (cfDenZ ξ ((N : ℤ) - 1) : ℝ) * (c₀ : ℝ) +
        (cfDenZ ξ ((N : ℤ) - 2) : ℝ) := by exact_mod_cast hxZ_eq
    have hyR : (yZ : ℝ) = (cfDenZ ξ ((N : ℤ) - 1) : ℝ) * (c₁ : ℝ) := by exact_mod_cast hyZ_eq
    dsimp only [ubar]
    rw [hconj, hxR, hyR]; ring
  obtain ⟨a, b, ha, hb⟩ := pell_pow_int_decomp xZ yZ d n
  have ha_eq : (a : ℝ) = (u ^ n + ubar ^ n) / 2 := by rw [hu_eq, hubar_eq, ha, hb]; ring
  have hb_eq : (b : ℝ) = (u ^ n - ubar ^ n) / (2 * √(d : ℝ)) := by
    rw [hu_eq, hubar_eq, ha, hb]
    have hne : (2 * √(d : ℝ)) ≠ 0 := by positivity
    field_simp [hne]; ring
  have hpell := (pell_eq_of_periodUnit hd hξ hper).2 n
  have hpell_Z : ((a ^ 2 - (d : ℤ) * b ^ 2 : ℤ) : ℝ) = ((((-1 : ℤ) ^ N) ^ n : ℤ) : ℝ) := by
    push_cast; simpa [ha_eq, hb_eq] using hpell
  exact ⟨a, b, ha_eq, hb_eq, Int.cast_injective hpell_Z⟩

private lemma periodUnit_rat_coords_eq {ξ : ℝ} {d N : ℕ} {c₀ c₁ : ℚ} (p q : ℚ)
    (hd : ¬ IsSquare d) (hξ : ξ = (c₀ : ℝ) + (c₁ : ℝ) * √(d : ℝ))
    (hper : Real.IsPurelyPeriodicWith ξ N)
    (hu : Real.periodUnit ξ N = (p : ℝ) + (q : ℝ) * √(d : ℝ)) :
    (cfDenZ ξ ((N : ℤ) - 1) : ℚ) * c₀ + (cfDenZ ξ ((N : ℤ) - 2) : ℚ) = p ∧
      (cfDenZ ξ ((N : ℤ) - 1) : ℚ) * c₁ = q := by
  have hirr : Irrational √(d : ℝ) := _root_.irrational_sqrt_natCast_iff.mpr hd
  let x : ℚ := (cfDenZ ξ ((N : ℤ) - 1) : ℚ) * c₀ + (cfDenZ ξ ((N : ℤ) - 2) : ℚ)
  let y : ℚ := (cfDenZ ξ ((N : ℤ) - 1) : ℚ) * c₁
  have hu' : (x : ℝ) + (y : ℝ) * √(d : ℝ) = (p : ℝ) + (q : ℝ) * √(d : ℝ) := by
    rw [← hu, periodUnit_eq_cfDenZ ξ hper.period_pos]
    dsimp only [x, y]
    push_cast
    linear_combination -((cfDenZ ξ ((N : ℤ) - 1) : ℝ) * hξ)
  have hy : y = q := by
    by_contra hne
    have hneR : (y : ℝ) - (q : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hne
    refine hirr ⟨(p - x) / (y - q), ?_⟩
    push_cast
    field_simp [hneR]
    linarith
  have hx : x = p := Rat.cast_injective (show (x : ℝ) = (p : ℝ) by rw [hy] at hu'; linarith)
  exact ⟨hx, hy⟩

/-- **Integer Pell recovery on Table Rows 1, 2, 4, and 5** (`FQtemplate25g.tex` lines 846–920):
all four rows with `u ∈ ℤ[√d]` yield integer solutions `(a, b)` given by `(u^n + ū^n) / 2` and
`(u^n - ū^n) / (2 √d)` solving `a ^ 2 - d * b ^ 2 = ((-1)^N)^n` for every `n : ℕ` via
`pell_int_pow_of_periodUnit` (even though Rows 2, 4, and 5 have `c₀, c₁ ∉ ℤ`). -/
theorem table_pell_int_pow_solutions (n : ℕ) :
    (let ξ : ℝ := 1 + √2
     let hqi := Real.IsPurelyPeriodic.isQuadraticIrrational ⟨1, table_row1_silverRatio.1⟩
     let u : ℝ := Real.periodUnit ξ 1
     let ubar : ℝ := (cfDenZ ξ ((1 : ℤ) - 1) : ℝ) * hqi.conj + (cfDenZ ξ ((1 : ℤ) - 2) : ℝ)
     ∃ a b : ℤ,
       (a : ℝ) = (u ^ n + ubar ^ n) / 2 ∧
       (b : ℝ) = (u ^ n - ubar ^ n) / (2 * √2) ∧
       a ^ 2 - 2 * b ^ 2 = ((-1 : ℤ) ^ 1) ^ n) ∧
    (let ξ : ℝ := (1 + √3) / 2
     let hqi := Real.IsPurelyPeriodic.isQuadraticIrrational ⟨2, table_row2_sqrtThree.1⟩
     let u : ℝ := Real.periodUnit ξ 2
     let ubar : ℝ := (cfDenZ ξ ((2 : ℤ) - 1) : ℝ) * hqi.conj + (cfDenZ ξ ((2 : ℤ) - 2) : ℝ)
     ∃ a b : ℤ,
       (a : ℝ) = (u ^ n + ubar ^ n) / 2 ∧
       (b : ℝ) = (u ^ n - ubar ^ n) / (2 * √3) ∧
       a ^ 2 - 3 * b ^ 2 = ((-1 : ℤ) ^ 2) ^ n) ∧
    (let ξ : ℝ := 1 + √6 / 2
     let hqi := Real.IsPurelyPeriodic.isQuadraticIrrational ⟨2, table_row4_sqrtSix.1⟩
     let u : ℝ := Real.periodUnit ξ 2
     let ubar : ℝ := (cfDenZ ξ ((2 : ℤ) - 1) : ℝ) * hqi.conj + (cfDenZ ξ ((2 : ℤ) - 2) : ℝ)
     ∃ a b : ℤ,
       (a : ℝ) = (u ^ n + ubar ^ n) / 2 ∧
       (b : ℝ) = (u ^ n - ubar ^ n) / (2 * √6) ∧
       a ^ 2 - 6 * b ^ 2 = ((-1 : ℤ) ^ 2) ^ n) ∧
    (let ξ : ℝ := (2 + √7) / 3
     let hqi := Real.IsPurelyPeriodic.isQuadraticIrrational ⟨4, table_row5_sqrtSeven.1⟩
     let u : ℝ := Real.periodUnit ξ 4
     let ubar : ℝ := (cfDenZ ξ ((4 : ℤ) - 1) : ℝ) * hqi.conj + (cfDenZ ξ ((4 : ℤ) - 2) : ℝ)
     ∃ a b : ℤ,
       (a : ℝ) = (u ^ n + ubar ^ n) / 2 ∧
       (b : ℝ) = (u ^ n - ubar ^ n) / (2 * √7) ∧
       a ^ 2 - 7 * b ^ 2 = ((-1 : ℤ) ^ 4) ^ n) := by
  have hd2 : ¬ IsSquare (2 : ℕ) :=
    not_isSquare_of_irrational_sqrt irrational_sqrt_two
  have hd3 : ¬ IsSquare (3 : ℕ) :=
    not_isSquare_of_irrational_sqrt (Nat.Prime.irrational_sqrt (by decide : Nat.Prime 3))
  have hd6 : ¬ IsSquare (6 : ℕ) := by
    rintro ⟨k, hk⟩
    rcases le_or_gt k 2 with hk2 | hk2
    · interval_cases k <;> omega
    · have : 3 * 3 ≤ k * k := Nat.mul_le_mul hk2 hk2
      omega
  have hd7 : ¬ IsSquare (7 : ℕ) :=
    not_isSquare_of_irrational_sqrt (Nat.Prime.irrational_sqrt (by decide : Nat.Prime 7))
  have hr1 := table_row1_silverRatio
  have hc1 := periodUnit_rat_coords_eq 1 1 hd2
    (by push_cast; ring : 1 + √2 = ((1 : ℚ) : ℝ) + ((1 : ℚ) : ℝ) * √2)
    hr1.1 (by rw [hr1.2.2.2.1]; push_cast; ring)
  obtain ⟨a1, b1, ha1, hb1, hp1⟩ := pell_int_pow_of_periodUnit hd2
    (by push_cast; ring : 1 + √2 = ((1 : ℚ) : ℝ) + ((1 : ℚ) : ℝ) * √2) hr1.1
    ⟨1, hc1.1.symm⟩ ⟨1, hc1.2.symm⟩ n
  have hr2 := table_row2_sqrtThree
  have hc2 := periodUnit_rat_coords_eq 2 1 hd3
    (by push_cast; ring : (1 + √3) / 2 = ((1 / 2 : ℚ) : ℝ) + ((1 / 2 : ℚ) : ℝ) * √3)
    hr2.1 (by rw [hr2.2.2.2.2.1]; push_cast; ring)
  obtain ⟨a2, b2, ha2, hb2, hp2⟩ := pell_int_pow_of_periodUnit hd3
    (by push_cast; ring : (1 + √3) / 2 = ((1 / 2 : ℚ) : ℝ) + ((1 / 2 : ℚ) : ℝ) * √3) hr2.1
    ⟨2, hc2.1.symm⟩ ⟨1, hc2.2.symm⟩ n
  have hr4 := table_row4_sqrtSix
  have hc4 := periodUnit_rat_coords_eq 5 2 hd6
    (by push_cast; ring : 1 + √6 / 2 = ((1 : ℚ) : ℝ) + ((1 / 2 : ℚ) : ℝ) * √6)
    hr4.1 (by rw [hr4.2.2.2.2.1]; push_cast; ring)
  obtain ⟨a4, b4, ha4, hb4, hp4⟩ := pell_int_pow_of_periodUnit hd6
    (by push_cast; ring : 1 + √6 / 2 = ((1 : ℚ) : ℝ) + ((1 / 2 : ℚ) : ℝ) * √6) hr4.1
    ⟨5, hc4.1.symm⟩ ⟨2, hc4.2.symm⟩ n
  have hr5 := table_row5_sqrtSeven
  have hc5 := periodUnit_rat_coords_eq 8 3 hd7
    (by push_cast; ring : (2 + √7) / 3 = ((2 / 3 : ℚ) : ℝ) + ((1 / 3 : ℚ) : ℝ) * √7)
    hr5.1 (by rw [hr5.2.2.2.2.2.2.1]; push_cast; ring)
  obtain ⟨a5, b5, ha5, hb5, hp5⟩ := pell_int_pow_of_periodUnit hd7
    (by push_cast; ring : (2 + √7) / 3 = ((2 / 3 : ℚ) : ℝ) + ((1 / 3 : ℚ) : ℝ) * √7) hr5.1
    ⟨8, hc5.1.symm⟩ ⟨3, hc5.2.symm⟩ n
  exact ⟨⟨a1, b1, ha1, by simpa using hb1, by simpa using hp1⟩,
    ⟨a2, b2, ha2, by simpa using hb2, by simpa using hp2⟩,
    ⟨a4, b4, ha4, by simpa using hb4, by simpa using hp4⟩,
    ⟨a5, b5, ha5, by simpa using hb5, by simpa using hp5⟩⟩

/-- **Integral-basis Pell power solutions for Table Row 3** (`FQtemplate25g.tex` lines 864–868,
906–920): for `φ = (1 + √5) / 2 = [\overline{1}]` (`N = 1`, `c₀ = c₁ = 1 / 2`),
`u = k₀ φ + k_{-1} = (1 + √5) / 2` has rational coordinates `x = y = 1 / 2` in the basis `1, √5`,
and rewriting powers in the integral basis (`u ^ 3 = 2 + √5`) yields integer solutions
`a ^ 2 - 5 * b ^ 2 = (-1) ^ k` at `n = 3 * k` for all `k : ℕ`. -/
theorem goldenRatio_pell_cube_int_pow_solutions :
    let φ : ℝ := (1 + √5) / 2
    let hqi : Real.IsQuadraticIrrational φ :=
      Real.IsPurelyPeriodic.isQuadraticIrrational ⟨1, table_row3_goldenRatio.1⟩
    let u : ℝ := Real.periodUnit φ 1
    let ubar : ℝ := (cfDenZ φ 0 : ℝ) * hqi.conj + (cfDenZ φ (-1) : ℝ)
    (cfDenZ φ 0 : ℚ) * (1 / 2 : ℚ) + (cfDenZ φ (-1) : ℚ) = 1 / 2 ∧
      (cfDenZ φ 0 : ℚ) * (1 / 2 : ℚ) = 1 / 2 ∧
      ∀ k : ℕ, ∃ a b : ℤ,
        (a : ℝ) = (u ^ (3 * k) + ubar ^ (3 * k)) / 2 ∧
        (b : ℝ) = (u ^ (3 * k) - ubar ^ (3 * k)) / (2 * √5) ∧
        a ^ 2 - 5 * b ^ 2 = (-1 : ℤ) ^ k := by
  intro φ hqi u ubar
  have hd5 : ¬ IsSquare (5 : ℕ) :=
    not_isSquare_of_irrational_sqrt (Nat.Prime.irrational_sqrt (by decide : Nat.Prime 5))
  have hr3 := table_row3_goldenRatio
  have hφ_eq : φ = ((1 / 2 : ℚ) : ℝ) + ((1 / 2 : ℚ) : ℝ) * √5 := by
    dsimp only [φ]; push_cast; ring
  have hc3 := periodUnit_rat_coords_eq (1 / 2) (1 / 2) hd5 hφ_eq hr3.1
    (by rw [hr3.2.2.2.1]; push_cast; ring)
  have hconj : hqi.conj = (1 - √5) / 2 := by
    have h := ratSqrt_conj_eq_of_rat hd5 hφ_eq hr3.1.irrational hqi
    rw [h]; push_cast; ring
  have hu_val : u = (1 + √5) / 2 := hr3.2.2.2.1
  have hubar_val : ubar = (1 - √5) / 2 := by
    dsimp only [ubar]
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, cfDenZ_natCast, Dynamics.convDen_zero,
      cfDenZ_neg_one, hconj]
    norm_num
  refine ⟨by simpa using hc3.1, by simpa using hc3.2, fun k ↦ ?_⟩
  have hsq5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hu3 : u ^ 3 = 2 + 1 * √5 := by
    rw [hu_val]
    have h1 : ((1 + √5) / 2) ^ 3 = (1 + 3 * √5 + 3 * √5 ^ 2 + √5 ^ 3) / 8 := by ring
    have h3 : √5 ^ 3 = √5 ^ 2 * √5 := by ring
    rw [h1, h3, hsq5]; ring
  have hubar3 : ubar ^ 3 = 2 - 1 * √5 := by
    rw [hubar_val]
    have h1 : ((1 - √5) / 2) ^ 3 = (1 - 3 * √5 + 3 * √5 ^ 2 - √5 ^ 3) / 8 := by ring
    have h3 : √5 ^ 3 = √5 ^ 2 * √5 := by ring
    rw [h1, h3, hsq5]; ring
  obtain ⟨a, b, ha, hb⟩ := pell_pow_int_decomp 2 1 5 k
  have haR : (2 + 1 * √5) ^ k = (a : ℝ) + (b : ℝ) * √5 := by simpa using ha
  have hbR : (2 - 1 * √5) ^ k = (a : ℝ) - (b : ℝ) * √5 := by simpa using hb
  have ha_eq : (a : ℝ) = (u ^ (3 * k) + ubar ^ (3 * k)) / 2 := by
    rw [pow_mul, pow_mul, hu3, hubar3, haR, hbR]; ring
  have hb_eq : (b : ℝ) = (u ^ (3 * k) - ubar ^ (3 * k)) / (2 * √5) := by
    rw [pow_mul, pow_mul, hu3, hubar3, haR, hbR]
    have hne : (2 * √5 : ℝ) ≠ 0 := by positivity
    field_simp [hne]; ring
  have hpell := (pell_eq_of_periodUnit hd5 hφ_eq hr3.1).2 (3 * k)
  change ((u ^ (3 * k) + ubar ^ (3 * k)) / 2) ^ 2 -
      (5 : ℝ) * ((u ^ (3 * k) - ubar ^ (3 * k)) / (2 * √5)) ^ 2 =
    ((-1 : ℝ) ^ (1 : ℕ)) ^ (3 * k) at hpell
  have hpell' : ((a ^ 2 - (5 : ℤ) * b ^ 2 : ℤ) : ℝ) = (((-1 : ℤ) ^ k : ℤ) : ℝ) := by
    have hpow : (((-1 : ℝ) ^ (1 : ℕ)) ^ (3 * k)) = (-1 : ℝ) ^ k := by
      rw [pow_one]
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · rw [show 3 * (m + m) = 2 * (3 * m) by ring, pow_mul, neg_one_sq, one_pow,
          show m + m = 2 * m by ring, pow_mul, neg_one_sq, one_pow]
      · rw [show 3 * (2 * m + 1) = 2 * (3 * m + 1) + 1 by ring, pow_succ, pow_mul,
          neg_one_sq, one_pow, one_mul, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    push_cast
    rw [ha_eq, hb_eq, hpell, hpow]
  exact ⟨a, b, ha_eq, hb_eq, Int.cast_injective hpell'⟩

end PellEquation

/-! ### 2. Supplementary Unit Criterion for Pure Periodicity -/

section UnitsCharacterization

private lemma adjoin_trace_and_norm_linear {ξ : ℝ} (hqi : Real.IsQuadraticIrrational ξ)
    (p q : ℚ) (x : IntermediateField.adjoin ℚ ({ξ} : Set ℝ))
    (hx : (x : ℝ) = (p : ℝ) + (q : ℝ) * ξ) :
    (Algebra.trace ℚ (IntermediateField.adjoin ℚ ({ξ} : Set ℝ)) x : ℝ) =
        ((p : ℝ) + (q : ℝ) * ξ) + ((p : ℝ) + (q : ℝ) * hqi.conj) ∧
      (Algebra.norm ℚ x : ℝ) =
        ((p : ℝ) + (q : ℝ) * ξ) * ((p : ℝ) + (q : ℝ) * hqi.conj) := by
  let K := IntermediateField.adjoin ℚ ({ξ} : Set ℝ)
  have hint := hqi.isIntegral_rat
  let pb := IntermediateField.adjoin.powerBasis hint
  have hdim : pb.dim = 2 := by
    change (IntermediateField.adjoin.powerBasis hint).dim = 2
    rw [IntermediateField.adjoin.powerBasis_dim, ← IntermediateField.adjoin.finrank hint]
    exact Real.finrank_adjoin_of_isQuadraticIrrational hqi
  let b : Module.Basis (Fin 2) ℚ K := pb.basis.reindex (finCongr hdim)
  have hb0 : (b 0 : ℝ) = 1 := by simp [b, pb]
  have hb1 : (b 1 : ℝ) = ξ := by simp [b, pb]
  obtain ⟨A, B, C, hA, heq⟩ := hqi.2
  have hAR : (A : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hA
  have hsum := hqi.add_conj hA heq
  have hmul := hqi.mul_conj hA heq
  have hξ_sq : ξ ^ 2 = ((-(B : ℚ) / (A : ℚ) : ℚ) : ℝ) * ξ +
      ((-(C : ℚ) / (A : ℚ) : ℚ) : ℝ) := by
    push_cast
    field_simp [hAR]
    linear_combination heq
  have hx_mul_0 : (x * b 0 : K) = p • b 0 + q • b 1 := by
    apply Subtype.ext
    simp only [IntermediateField.coe_mul, IntermediateField.coe_add, Rat.smul_def, hb0, hb1,
      mul_one, hx]
    push_cast; rfl
  have hx_mul_1 : (x * b 1 : K) =
      (-q * (C : ℚ) / A) • b 0 + (p - q * (B : ℚ) / A) • b 1 := by
    apply Subtype.ext
    simp only [IntermediateField.coe_mul, IntermediateField.coe_add, Rat.smul_def, hb0, hb1,
      mul_one, hx]
    calc ((p : ℝ) + (q : ℝ) * ξ) * ξ
        = (p : ℝ) * ξ + (q : ℝ) * ξ ^ 2 := by ring
      _ = (p : ℝ) * ξ + (q : ℝ) *
            (((-(B : ℚ) / (A : ℚ) : ℚ) : ℝ) * ξ + ((-(C : ℚ) / (A : ℚ) : ℚ) : ℝ)) := by
          rw [hξ_sq]
      _ = ((-q * (C : ℚ) / (A : ℚ) : ℚ) : ℝ) +
            ((p - q * (B : ℚ) / (A : ℚ) : ℚ) : ℝ) * ξ := by
          push_cast; ring
      _ = ((((-q * (C : ℚ) / A : ℚ) : K) : ℝ)) +
            ((((p - q * (B : ℚ) / A : ℚ) : K) : ℝ)) * ξ := by
          push_cast; rfl
  let M : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => p
    | 0, 1 => -q * (C : ℚ) / A
    | 1, 0 => q
    | 1, 1 => p - q * (B : ℚ) / A
  have hmat : Algebra.leftMulMatrix b x = M := by
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul b x]
    rcases (by fin_cases j <;> [left; right] <;> rfl : j = 0 ∨ j = 1) with rfl | rfl
    · rw [hx_mul_0, map_add, map_smul, map_smul, Module.Basis.repr_self, Module.Basis.repr_self]
      fin_cases i <;> simp [M]
    · rw [hx_mul_1, map_add, map_smul, map_smul, Module.Basis.repr_self, Module.Basis.repr_self]
      fin_cases i <;> simp [M]
  have hB : (B : ℝ) = -(A : ℝ) * (ξ + hqi.conj) := by
    have : (A : ℝ) * (ξ + hqi.conj) = -(B : ℝ) := by
      rw [hsum]; field_simp [hAR]
    linarith
  have hC : (C : ℝ) = (A : ℝ) * (ξ * hqi.conj) := by
    rw [hmul]; field_simp [hAR]
  refine ⟨?_, ?_⟩
  · rw [Algebra.trace_eq_matrix_trace b x, hmat, Matrix.trace_fin_two]
    simp only [M, Matrix.of_apply, Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_mul,
      Rat.cast_intCast]
    rw [hB]
    field_simp [hAR]
    ring
  · rw [Algebra.norm_eq_matrix_det b x, hmat, Matrix.det_fin_two]
    simp only [M, Matrix.of_apply, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_neg,
      Rat.cast_intCast]
    rw [hB, hC]
    field_simp [hAR]
    ring

/-- Supplementary unit property for purely periodic continued fractions: for any purely
`N`-periodic continued fraction `ξ` (`1 ≤ N`), `Real.periodUnit ξ N = k_{N-1} ξ + k_{N-2}` is a
unit of `𝓞 ℚ(ξ)` with field norm `(-1) ^ N`. -/
theorem isPurelyPeriodicWith_implies_periodUnit_isUnit {ξ : ℝ} {N : ℕ}
    (hper : Real.IsPurelyPeriodicWith ξ N) :
    let K := IntermediateField.adjoin ℚ ({ξ} : Set ℝ)
    ∃ uO : (𝓞 K)ˣ,
      (((uO : 𝓞 K) : K) : ℝ) = Real.periodUnit ξ N ∧
        (((uO : 𝓞 K) : K) : ℝ) =
          (cfDenZ ξ ((N : ℤ) - 1) : ℝ) * ξ + (cfDenZ ξ ((N : ℤ) - 2) : ℝ) ∧
        Algebra.norm ℚ ((uO : 𝓞 K) : K) = (-1 : ℚ) ^ N := by
  intro K
  obtain ⟨uO, huO, hnorm⟩ := table_unit_and_norm hper
  exact ⟨uO, huO, huO.trans (periodUnit_eq_cfDenZ ξ hper.period_pos), hnorm⟩

/-- Supplementary converse unit criterion for pure periodicity (`N ≥ 2`): if `ξ > 1` is a real
quadratic irrational and for some `N ≥ 2` the element `u = k_{N-1} ξ + k_{N-2}` belongs to
`(𝓞 ℚ(ξ))ˣ`, then `ξ` is purely periodic. -/
theorem isPurelyPeriodic_of_periodCandidate_isUnit_two_le {ξ : ℝ}
    (hqi : Real.IsQuadraticIrrational ξ) (hξ : 1 < ξ) {N : ℕ} (hN : 2 ≤ N)
    (uO : (𝓞 (IntermediateField.adjoin ℚ ({ξ} : Set ℝ)))ˣ)
    (hu : (((uO : 𝓞 (IntermediateField.adjoin ℚ ({ξ} : Set ℝ))) :
      IntermediateField.adjoin ℚ ({ξ} : Set ℝ)) : ℝ) =
        (cfDenZ ξ ((N : ℤ) - 1) : ℝ) * ξ + (cfDenZ ξ ((N : ℤ) - 2) : ℝ)) :
    Real.IsPurelyPeriodic ξ := by
  let K := IntermediateField.adjoin ℚ ({ξ} : Set ℝ)
  have hnf : NumberField K := Real.numberField_adjoin_of_isQuadraticIrrational hqi
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hN
  have hk1_eq : cfDenZ ξ ((N : ℤ) - 1) = (Dynamics.convDen ξ (m + 1) : ℤ) := by
    rw [show (N : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) by omega, cfDenZ_natCast]
  have hk2_eq : cfDenZ ξ ((N : ℤ) - 2) = (Dynamics.convDen ξ m : ℤ) := by
    rw [show (N : ℤ) - 2 = (m : ℤ) by omega, cfDenZ_natCast]
  let k₁ : ℕ := Dynamics.convDen ξ (m + 1)
  let k₂ : ℕ := Dynamics.convDen ξ m
  have hk1_pos : 1 ≤ k₁ := Dynamics.one_le_convDen hqi.irrational (m + 1)
  have hk2_pos : 1 ≤ k₂ := Dynamics.one_le_convDen hqi.irrational m
  have htn := adjoin_trace_and_norm_linear hqi (k₂ : ℚ) (k₁ : ℚ) ((uO : 𝓞 K) : K)
    (by rw [hu, hk1_eq, hk2_eq]; push_cast; ring)
  let u : ℝ := (k₁ : ℝ) * ξ + (k₂ : ℝ)
  let ubar : ℝ := (k₁ : ℝ) * hqi.conj + (k₂ : ℝ)
  have hu_gt : 1 < u := by
    have hk1R : (1 : ℝ) ≤ k₁ := by exact_mod_cast hk1_pos
    have hk2R : (1 : ℝ) ≤ k₂ := by exact_mod_cast hk2_pos
    dsimp only [u]; nlinarith
  have hnorm_abs : |Algebra.norm ℚ ((uO : 𝓞 K) : K)| = 1 := NumberField.Units.norm K uO
  have hprod_abs : |u * ubar| = 1 := by
    have hne : u * ubar = (Algebra.norm ℚ ((uO : 𝓞 K) : K) : ℝ) := by
      dsimp only [u, ubar]; rw [htn.2]; push_cast; ring
    rw [hne, ← Rat.cast_abs, hnorm_abs, Rat.cast_one]
  have hubar_abs : |ubar| < 1 := by
    rw [abs_mul, abs_of_pos (zero_lt_one.trans hu_gt)] at hprod_abs
    nlinarith [abs_nonneg ubar]
  have hubar_lo : -1 < ubar := (abs_lt.mp hubar_abs).1
  have hubar_hi : ubar < 1 := (abs_lt.mp hubar_abs).2
  have hk1R_pos : (0 : ℝ) < k₁ := by exact_mod_cast hk1_pos
  have hconj_eq : hqi.conj = (ubar - k₂) / k₁ := by
    dsimp only [ubar]; field_simp [hk1R_pos.ne']; ring
  have hconj_lt : hqi.conj < 0 := by
    rw [hconj_eq]
    refine div_neg_of_neg_of_pos ?_ hk1R_pos
    have hk2R : (1 : ℝ) ≤ k₂ := by exact_mod_cast hk2_pos
    linarith
  have hconj_gt : -1 < hqi.conj := by
    by_cases hk_lt : k₂ < k₁
    · have hk_le : (k₂ : ℝ) ≤ (k₁ : ℝ) - 1 := by exact_mod_cast Nat.le_sub_one_of_lt hk_lt
      rw [hconj_eq, lt_div_iff₀ hk1R_pos]
      linarith
    · have hm0 : m = 0 := by
        by_contra hm_ne
        obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.pos_of_ne_zero hm_ne)
        have hrec := Dynamics.convDen_succ_eq ξ (p + 1)
        have ha_pos := Dynamics.one_le_cfPartQuotNat_succ hqi.irrational (p + 1)
        have hp_pos := Dynamics.one_le_convDen hqi.irrational p
        have hpred : Dynamics.convDenPred ξ (p + 1) = Dynamics.convDen ξ p :=
          Dynamics.convDenPred_succ ξ p
        have h1 : k₁ ≥ k₂ + 1 := by
          dsimp only [k₁, k₂]; rw [hrec, hpred]; nlinarith
        omega
      subst hm0
      have ha1 : Dynamics.cfPartQuotNat ξ 1 = 1 := by
        have ha_pos := Dynamics.one_le_cfPartQuotNat_succ hqi.irrational 0
        have hk1_val : k₁ = Dynamics.cfPartQuotNat ξ 1 := by
          dsimp only [k₁]; simp
        have hk2_val : k₂ = 1 := by
          dsimp only [k₂]; simp
        omega
      have hk1_one : k₁ = 1 := by
        dsimp only [k₁]; rw [Dynamics.convDen_one, ha1]
      have hk2_one : k₂ = 1 := by
        dsimp only [k₂]; simp
      have ha1_int : Dynamics.cfPartQuot ξ 1 = 1 := by
        have hpos := Dynamics.one_le_cfPartQuot_succ hqi.irrational 0
        rw [Dynamics.cfPartQuotNat_def] at ha1
        omega
      rw [Dynamics.cfPartQuot_def, Dynamics.cfIter_succ, Dynamics.cfIter_zero] at ha1_int
      have hfr_pos : 0 < Int.fract ξ :=
        lt_of_le_of_ne (Int.fract_nonneg ξ) fun h0 ↦
          hqi.irrational ⟨⌊ξ⌋, by push_cast; linarith [Int.floor_add_fract ξ]⟩
      have hinv_lt : (Int.fract ξ)⁻¹ < 2 := by
        exact_mod_cast (Int.floor_eq_iff.mp ha1_int).2
      have hfr_gt : (1 / 2 : ℝ) < Int.fract ξ := by
        rw [one_div, inv_lt_comm₀ two_pos hfr_pos]
        exact hinv_lt
      have hfr_lt : Int.fract ξ < 1 := Int.fract_lt_one ξ
      have hu_eq' : u = (⌊ξ⌋ : ℝ) + 1 + Int.fract ξ := by
        dsimp only [u]; rw [hk1_one, hk2_one]
        push_cast
        linarith [Int.floor_add_fract ξ]
      have hfl_ge : (1 : ℝ) ≤ ⌊ξ⌋ := by
        exact_mod_cast Int.le_floor.mpr (by exact_mod_cast hξ.le)
      have hu_lo : (⌊ξ⌋ : ℝ) + 3 / 2 < u := by linarith
      have hu_hi : u < (⌊ξ⌋ : ℝ) + 2 := by linarith
      have hu_gt_five_halves : (5 / 2 : ℝ) < u := by linarith
      have hubar_small : |ubar| < 2 / 5 := by
        rw [abs_mul, abs_of_pos (zero_lt_one.trans hu_gt)] at hprod_abs
        nlinarith
      have htr_int : ∃ t : ℤ, (t : ℝ) = u + ubar := by
        refine ⟨Algebra.trace ℤ (𝓞 K) (uO : 𝓞 K), ?_⟩
        have hcoe : (Algebra.trace ℤ (𝓞 K) (uO : 𝓞 K) : ℚ) =
            Algebra.trace ℚ K ((uO : 𝓞 K) : K) := Algebra.coe_trace_int (uO : 𝓞 K)
        have hcoeR : ((Algebra.trace ℤ (𝓞 K) (uO : 𝓞 K) : ℤ) : ℝ) =
            (Algebra.trace ℚ K ((uO : 𝓞 K) : K) : ℝ) := by exact_mod_cast hcoe
        rw [hcoeR]
        dsimp only [u, ubar]
        rw [htn.1]
        push_cast; ring
      obtain ⟨t, ht⟩ := htr_int
      have ht_lo : ((⌊ξ⌋ + 1 : ℤ) : ℝ) < (t : ℝ) := by
        push_cast; linarith [(abs_lt.mp hubar_small).1]
      have ht_hi : (t : ℝ) < ((⌊ξ⌋ + 3 : ℤ) : ℝ) := by
        push_cast; linarith [(abs_lt.mp hubar_small).2]
      have ht_eq : t = ⌊ξ⌋ + 2 := by
        have ht1 : ⌊ξ⌋ + 1 < t := Int.cast_lt.mp ht_lo
        have ht2 : t < ⌊ξ⌋ + 3 := Int.cast_lt.mp ht_hi
        omega
      have hubar_pos : 0 < ubar := by
        have htR : (t : ℝ) = (⌊ξ⌋ : ℝ) + 2 := by exact_mod_cast ht_eq
        linarith
      rw [hconj_eq, hk1_one, hk2_one]
      norm_num
      exact hubar_pos
  exact (galois_isPurelyPeriodic_iff hqi).mpr ⟨hξ, hconj_gt, hconj_lt⟩

/-- Norm-based equivalent form of `isPurelyPeriodic_of_periodCandidate_isUnit_two_le`:
if `x : 𝓞 ℚ(ξ)` equals `k_{N-1} ξ + k_{N-2}` (`N ≥ 2`, `ξ > 1`) and `|Algebra.norm ℚ (x : K)| = 1`,
then `ξ` is purely periodic. -/
theorem isPurelyPeriodic_of_periodCandidate_abs_norm_eq_one {ξ : ℝ}
    (hqi : Real.IsQuadraticIrrational ξ) (hξ : 1 < ξ) {N : ℕ} (hN : 2 ≤ N)
    (x : 𝓞 (IntermediateField.adjoin ℚ ({ξ} : Set ℝ)))
    (hx : ((x : IntermediateField.adjoin ℚ ({ξ} : Set ℝ)) : ℝ) =
      (cfDenZ ξ ((N : ℤ) - 1) : ℝ) * ξ + (cfDenZ ξ ((N : ℤ) - 2) : ℝ))
    (hnorm : |Algebra.norm ℚ (x : IntermediateField.adjoin ℚ ({ξ} : Set ℝ))| = 1) :
    Real.IsPurelyPeriodic ξ := by
  let K := IntermediateField.adjoin ℚ ({ξ} : Set ℝ)
  have hnf : NumberField K := Real.numberField_adjoin_of_isQuadraticIrrational hqi
  have hx_unit : IsUnit x := by
    rw [NumberField.isUnit_iff_norm, NumberField.RingOfIntegers.coe_norm]
    exact hnorm
  exact isPurelyPeriodic_of_periodCandidate_isUnit_two_le hqi hξ hN hx_unit.unit hx

end UnitsCharacterization

end Papers.arxiv_2601_07862
