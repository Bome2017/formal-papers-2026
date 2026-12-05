module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amílcar Branquinho, Juan E. F. Díaz, Ana
   Foulquié-Moreno, Manuel Mañas, "Piñeiro mixed orthogonal polynomials and bidiagonal
   factorization", arXiv:2609.07678, https://arxiv.org/abs/2609.07678. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_07678.PineiroContour
public import Papers.arxiv_2609_07678.StepLineOperator

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Mixed Piñeiro Step-Line Polynomials

Formalization under standard Lean axioms of the first half of Subsection 5.1 (lines 1646–1874)
of Amílcar Branquinho, Juan E. F. Díaz, Ana Foulquié-Moreno, and Manuel Mañas, *Piñeiro mixed
orthogonal polynomials and bidiagonal factorization* (`arXiv:2609.07678`):

1. **Step-line ceiling multi-indices**: integer ceiling representations of `stepLineVec` matching
   the Type-I and Type-II step-line degree vectors.
2. **Normalized step-line Type-I Piñeiro polynomials**: moment normalization constant
   `PineiroParams.stepTypeINormConst`, normalized Type-I tuple `PineiroParams.stepTypeIPoly`,
   identification with `stepLineTypeIPoly`, contour integral representation, `${}_{p+q}F_{p+q-1}$`
   series, scalar coefficients, leading coefficients, and Mellin moments.
3. **Monic step-line Type-II Piñeiro polynomials**: monic normalization constant
   `PineiroParams.stepTypeIINormConst`, normalized Type-II tuple `PineiroParams.stepTypeIIPoly`,
   monicity in component `n mod q`, identification with `stepLineTypeIIPoly`, contour integral
   representation, `${}_{p+q}F_{p+q-1}$` series, scalar coefficients, and Mellin moments.

## Main declarations

* `stepLineVec_coe_eq_ceil`, `stepLineVec_eq_toNat_ceil`, `stepLineVec_succ_coe_eq_ceil`.
* `PineiroParams.stepTypeINormConst`, `PineiroParams.stepTypeIPoly`,
  `PineiroParams.integral_normalization_stepTypeIPoly`,
  `PineiroParams.stepTypeIPoly_eq_stepLineTypeIPoly`,
  `PineiroParams.typeILinearForm_stepTypeIPoly_eq_contourIntegral`,
  `PineiroParams.typeILinearForm_stepTypeIPoly_eq_clockwiseCircleIntegral`,
  `PineiroParams.eval_stepTypeIPoly_eq_generalized`, `PineiroParams.coeff_stepTypeIPoly_of_lt`,
  `PineiroParams.leadingCoeff_stepTypeIPoly`, `PineiroParams.integral_mellin_stepTypeIPoly`.
* `PineiroParams.stepTypeIINormConst`, `PineiroParams.stepTypeIIPoly`,
  `PineiroParams.monic_stepTypeIIPoly_diag`, `PineiroParams.stepTypeIIPoly_eq_stepLineTypeIIPoly`,
  `PineiroParams.typeIILinearForm_stepTypeIIPoly_eq_contourIntegral`,
  `PineiroParams.typeIILinearForm_stepTypeIIPoly_eq_clockwiseCircleIntegral`,
  `PineiroParams.eval_stepTypeIIPoly_eq_generalized`, `PineiroParams.coeff_stepTypeIIPoly_of_lt`,
  `PineiroParams.integral_mellin_stepTypeIIPoly`.

## Source correspondence

* Step-line ceiling multi-indices (`\label{eq:PinheiroA-ni}`, `\label{eq:overlineniB}`,
  lines 1648–1661, 1770–1776): `stepLineVec_coe_eq_ceil`, `stepLineVec_eq_toNat_ceil`,
  `stepLineVec_succ_coe_eq_ceil`.
* Proposition 5.7 (`\label{eq:normalization}`), Corollary 5.8, Corollary 5.9
  (`\label{PinheiroCoefiStepAn}`), Corollary 5.10, Corollary 5.11 (`\label{eq:normAn}`,
  lines 1668–1756): `PineiroParams.stepTypeINormConst`, `PineiroParams.stepTypeIPoly`,
  `PineiroParams.integral_normalization_stepTypeIPoly`,
  `PineiroParams.stepTypeIPoly_eq_stepLineTypeIPoly`,
  `PineiroParams.typeILinearForm_stepTypeIPoly_eq_contourIntegral`,
  `PineiroParams.typeILinearForm_stepTypeIPoly_eq_clockwiseCircleIntegral`,
  `PineiroParams.eval_stepTypeIPoly_eq_generalized`,
  `PineiroParams.stepTypeIPoly_eq_zero_of_stepLineVec_eq_zero`,
  `PineiroParams.coeff_stepTypeIPoly_of_lt`, `PineiroParams.stepTypeIPoly_eq_sum_range`,
  `PineiroParams.leadingCoeff_stepTypeIPoly`, `PineiroParams.integral_mellin_stepTypeIPoly`.
* Proposition 5.12 (`\label{eq:normalizationB}`), Corollary 5.13, Corollary 5.14
  (`\label{PinheiroCoefiStepBn}`), Corollary 5.15 (`\label{eq:normBn}`, lines 1757–1874):
  `PineiroParams.stepTypeIINormConst`, `PineiroParams.stepTypeIIPoly`,
  `PineiroParams.monic_stepTypeIIPoly_diag`, `PineiroParams.stepTypeIIPoly_eq_stepLineTypeIIPoly`,
  `PineiroParams.typeIILinearForm_stepTypeIIPoly_eq_contourIntegral`,
  `PineiroParams.typeIILinearForm_stepTypeIIPoly_eq_clockwiseCircleIntegral`,
  `PineiroParams.eval_stepTypeIIPoly_eq_generalized`,
  `PineiroParams.stepTypeIIPoly_eq_zero_of_stepLineVec_eq_zero`,
  `PineiroParams.coeff_stepTypeIIPoly_of_lt`, `PineiroParams.stepTypeIIPoly_eq_sum_range`,
  `PineiroParams.integral_mellin_stepTypeIIPoly`.

-/

public section

namespace Papers.arxiv_2609_07678

open Finset MeasureTheory Polynomial Set
open scoped BigOperators ENNReal Matrix Nat Real

/-! ### 1. Step-Line Ceiling Multi-Index Formulas -/

section StepLineCeiling

/-- Integer ceiling representation `(stepLineVec r N a : ℤ) = ⌈(N - a) / r⌉` for `0 < r`, `N : ℕ`,
and `a : Fin r` (in 0-based indexing `i = a.1 + 1`, `N + 1 - i = N - a.1`). -/
theorem stepLineVec_coe_eq_ceil {r : ℕ} (hr : 0 < r) (N : ℕ) (a : Fin r) :
    (stepLineVec r N a : ℤ) = ⌈(((N : ℤ) - (a.1 : ℤ) : ℤ) : ℝ) / (r : ℝ)⌉ := by
  rw [stepLineVec_apply hr]
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hdiv_mod : (N : ℝ) = ((N / r : ℕ) : ℝ) * (r : ℝ) + ((N % r : ℕ) : ℝ) := by
    have h := (Nat.div_add_mod N r).symm
    rw [mul_comm] at h
    exact_mod_cast h
  have hrem_lt : ((N % r : ℕ) : ℝ) < (r : ℝ) := Nat.cast_lt.mpr (Nat.mod_lt N hr)
  have ha_lt : (a.1 : ℝ) < (r : ℝ) := Nat.cast_lt.mpr a.2
  have ha_nn : (0 : ℝ) ≤ (a.1 : ℝ) := Nat.cast_nonneg a.1
  have hrem_nn : (0 : ℝ) ≤ ((N % r : ℕ) : ℝ) := Nat.cast_nonneg (N % r)
  have hnum_cast : ((((N : ℤ) - (a.1 : ℤ) : ℤ) : ℝ)) = (N : ℝ) - (a.1 : ℝ) := by push_cast; rfl
  split_ifs with hlt
  · have hlt_r : (a.1 : ℝ) < ((N % r : ℕ) : ℝ) := Nat.cast_lt.mpr hlt
    symm
    rw [Int.ceil_eq_iff, hnum_cast]
    have hcast : (((N / r + 1 : ℕ) : ℤ) : ℝ) = ((N / r : ℕ) : ℝ) + 1 := by
      rw [Int.cast_natCast, Nat.cast_add, Nat.cast_one]
    constructor
    · rw [lt_div_iff₀ hr_pos, hcast]
      linarith
    · rw [div_le_iff₀ hr_pos, hcast]
      linarith
  · have hle_r : ((N % r : ℕ) : ℝ) ≤ (a.1 : ℝ) := Nat.cast_le.mpr (Nat.le_of_not_lt hlt)
    rw [Nat.add_zero]
    symm
    rw [Int.ceil_eq_iff, hnum_cast]
    constructor
    · rw [lt_div_iff₀ hr_pos]
      simp only [Int.cast_natCast]
      linarith
    · rw [div_le_iff₀ hr_pos]
      simp only [Int.cast_natCast]
      linarith

/-- Natural-number ceiling representation `stepLineVec r N a = Int.toNat ⌈(N - a) / r⌉`. -/
theorem stepLineVec_eq_toNat_ceil {r : ℕ} (hr : 0 < r) (N : ℕ) (a : Fin r) :
    stepLineVec r N a = Int.toNat ⌈(((N : ℤ) - (a.1 : ℤ) : ℤ) : ℝ) / (r : ℝ)⌉ := by
  rw [← stepLineVec_coe_eq_ceil hr N a, Int.toNat_natCast]

/-- Successor step-line ceiling formula `(stepLineVec r (n + 1) a : ℤ) = ⌈(n + 1 - a) / r⌉`. -/
theorem stepLineVec_succ_coe_eq_ceil {r : ℕ} (hr : 0 < r) (n : ℕ) (a : Fin r) :
    (stepLineVec r (n + 1) a : ℤ) = ⌈(((n : ℤ) + 1 - (a.1 : ℤ) : ℤ) : ℝ) / (r : ℝ)⌉ := by
  simpa [Nat.cast_add, Nat.cast_one] using stepLineVec_coe_eq_ceil hr (n + 1) a

end StepLineCeiling

/-! ### 2. Normalized Step-Line Type-I Piñeiro Polynomials -/

section StepLineTypeI

private lemma ascPochhammer_pos_of_pos {a : ℝ} (ha : 0 < a) (d : ℕ) :
    0 < (ascPochhammer ℝ d).eval a := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) k])

private lemma ascPochhammer_ne_zero_of_not_int {a : ℝ}
    (ha : ∀ z : ℤ, a ≠ (z : ℝ)) (d : ℕ) : (ascPochhammer ℝ d).eval a ≠ 0 := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_ne_zero ih fun h0 ↦ ha (-(k : ℤ)) (by push_cast; linarith)

namespace PineiroParams

/-- Normalization constant fixing the step-line Type-I Piñeiro moment
`∫_0^1 x^{m_{ρ, n}} x^{β_ρ} A_n(x) dx = 1` at `ρ = n mod q` and `m_{ρ, n} = stepLineVec q n ρ`. -/
noncomputable def stepTypeINormConst {p q : ℕ} (P : PineiroParams p q) (hq : 0 < q) (n : ℕ) : ℝ :=
  let ρ : Fin q := ⟨n % q, Nat.mod_lt n hq⟩
  let m_ρ : ℕ := stepLineVec q n ρ
  (∏ i : Fin p,
      (ascPochhammer ℝ (stepLineVec p (n + 1) i)).eval (P.α i + P.β ρ + (m_ρ : ℝ) + 1)) /
    (∏ j : Fin q,
      (ascPochhammer ℝ (stepLineVec q n j)).eval (P.β j - P.β ρ - (m_ρ : ℝ)))

/-- Unfolding definition of `stepTypeINormConst`. -/
theorem stepTypeINormConst_def {p q : ℕ} (P : PineiroParams p q) (hq : 0 < q) (n : ℕ) :
    P.stepTypeINormConst hq n =
      (∏ i : Fin p,
          (ascPochhammer ℝ (stepLineVec p (n + 1) i)).eval
            (P.α i + P.β ⟨n % q, Nat.mod_lt n hq⟩ +
              (stepLineVec q n ⟨n % q, Nat.mod_lt n hq⟩ : ℝ) + 1)) /
        (∏ j : Fin q,
          (ascPochhammer ℝ (stepLineVec q n j)).eval
            (P.β j - P.β ⟨n % q, Nat.mod_lt n hq⟩ -
              (stepLineVec q n ⟨n % q, Nat.mod_lt n hq⟩ : ℝ))) := by rfl

/-- Nonvanishing of `P.stepTypeINormConst hq n` for all admissible parameters `P`. -/
theorem stepTypeINormConst_ne_zero {p q : ℕ} (P : PineiroParams p q) (hq : 0 < q) (n : ℕ) :
    P.stepTypeINormConst hq n ≠ 0 := by
  let ρ : Fin q := ⟨n % q, Nat.mod_lt n hq⟩
  let m_ρ : ℕ := stepLineVec q n ρ
  rw [stepTypeINormConst_def]
  have hnum : (∏ i : Fin p, (ascPochhammer ℝ (stepLineVec p (n + 1) i)).eval
      (P.α i + P.β ρ + (m_ρ : ℝ) + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ (ascPochhammer_pos_of_pos
      (by linarith [P.neg_one_lt_add i ρ, Nat.cast_nonneg (α := ℝ) m_ρ]) _).ne'
  have hden : (∏ j : Fin q, (ascPochhammer ℝ (stepLineVec q n j)).eval
      (P.β j - P.β ρ - (m_ρ : ℝ))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
    by_cases hj : j = ρ
    · subst hj
      change (ascPochhammer ℝ m_ρ).eval (P.β ρ - P.β ρ - (m_ρ : ℝ)) ≠ 0
      rw [show P.β ρ - P.β ρ - (m_ρ : ℝ) = -(m_ρ : ℝ) by ring,
        ascPochhammer_eval_neg_natCast_of_le (le_rfl : m_ρ ≤ m_ρ), Nat.sub_self,
        Nat.factorial_zero, Nat.cast_one, div_one]
      exact mul_ne_zero (pow_ne_zero m_ρ (by norm_num))
        (Nat.cast_ne_zero.mpr m_ρ.factorial_ne_zero)
    · exact ascPochhammer_ne_zero_of_not_int (fun z hz ↦
        P.β_sub_not_int j ρ hj (z + (m_ρ : ℤ)) (by push_cast; linarith)) _
  exact div_ne_zero hnum hden

/-- When `0 < p`, `P.stepTypeINormConst hq n` equals the reciprocal of the unnormalized step-line
Type-I pivot moment at `ρ = n mod q` and `m_ρ = stepLineVec q n ρ`. -/
theorem stepTypeINormConst_eq_integral_inv {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (n : ℕ) :
    P.stepTypeINormConst hq n =
      (∫ x in Set.Icc 0 1,
        x ^ (stepLineVec q n ⟨n % q, Nat.mod_lt n hq⟩) *
          x ^ P.β ⟨n % q, Nat.mod_lt n hq⟩ *
          typeILinearForm P.weightSystem.u
            (P.rawTypeIPoly (stepLineVec p (n + 1)) (stepLineVec q n)) x)⁻¹ := by
  have hmod : multiIndexModulus (stepLineVec p (n + 1)) =
      multiIndexModulus (stepLineVec q n) + 1 := by
    rw [multiIndexModulus_stepLineVec hp, multiIndexModulus_stepLineVec hq]
  rw [P.integral_mellin_rawTypeIPoly hmod ⟨n % q, Nat.mod_lt n hq⟩
    (stepLineVec q n ⟨n % q, Nat.mod_lt n hq⟩), inv_div, stepTypeINormConst_def]

/-- Moment-normalized step-line Type-I Piñeiro polynomial tuple `A_n : Fin p → ℝ[X]`. -/
noncomputable def stepTypeIPoly {p q : ℕ} (P : PineiroParams p q) (hq : 0 < q) (n : ℕ) :
    Fin p → ℝ[X] :=
  P.stepTypeINormConst hq n • P.rawTypeIPoly (stepLineVec p (n + 1)) (stepLineVec q n)

/-- Unfolding definition of `stepTypeIPoly`. -/
theorem stepTypeIPoly_def {p q : ℕ} (P : PineiroParams p q) (hq : 0 < q) (n : ℕ) :
    P.stepTypeIPoly hq n =
      P.stepTypeINormConst hq n • P.rawTypeIPoly (stepLineVec p (n + 1)) (stepLineVec q n) := by
  rfl

/-- Componentwise evaluation of `stepTypeIPoly`. -/
theorem stepTypeIPoly_apply {p q : ℕ} (P : PineiroParams p q) (hq : 0 < q) (n : ℕ) (i : Fin p) :
    P.stepTypeIPoly hq n i =
      P.stepTypeINormConst hq n • P.rawTypeIPoly (stepLineVec p (n + 1)) (stepLineVec q n) i := by
  rfl

/-- Componentwise degree bound `HasMixedDegreeBound (stepLineVec p (n + 1)) (P.stepTypeIPoly hq n)`.
-/
theorem hasMixedDegreeBound_stepTypeIPoly {p q : ℕ} (P : PineiroParams p q) (hq : 0 < q) (n : ℕ) :
    HasMixedDegreeBound (stepLineVec p (n + 1)) (P.stepTypeIPoly hq n) := fun i ↦
  Submodule.smul_mem _ (P.stepTypeINormConst hq n)
    (P.hasMixedDegreeBound_rawTypeIPoly (stepLineVec p (n + 1)) (stepLineVec q n) i)

/-- Rank-one Type-I mixed orthogonality of `P.stepTypeIPoly hq n` when `0 < p`. -/
theorem isRankOneTypeI_stepTypeIPoly {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (n : ℕ) :
    IsRankOneTypeI P.weightSystem (stepLineVec p (n + 1)) (stepLineVec q n)
      (P.stepTypeIPoly hq n) := by
  have hmod : multiIndexModulus (stepLineVec p (n + 1)) =
      multiIndexModulus (stepLineVec q n) + 1 := by
    rw [multiIndexModulus_stepLineVec hp, multiIndexModulus_stepLineVec hq]
  exact (rankOneTypeISubmodule P.weightSystem _ _).smul_mem (P.stepTypeINormConst hq n)
    (P.isRankOneTypeI_rawTypeIPoly hmod)

/-- Pivot moment normalization `∫_0^1 x^{m_{ρ, n}} x^{β_ρ} A_n(x) dx = 1` of `P.stepTypeIPoly hq n`
when `0 < p`. -/
theorem integral_normalization_stepTypeIPoly {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (n : ℕ) :
    (∫ x in Set.Icc 0 1,
        x ^ (stepLineVec q n ⟨n % q, Nat.mod_lt n hq⟩) *
          x ^ P.β ⟨n % q, Nat.mod_lt n hq⟩ *
          typeILinearForm P.weightSystem.u (P.stepTypeIPoly hq n) x) = 1 := by
  have hfun :
      (fun x : ℝ ↦ x ^ (stepLineVec q n ⟨n % q, Nat.mod_lt n hq⟩) *
          x ^ P.β ⟨n % q, Nat.mod_lt n hq⟩ *
          typeILinearForm P.weightSystem.u (P.stepTypeIPoly hq n) x) =
        fun x : ℝ ↦ P.stepTypeINormConst hq n *
          (x ^ (stepLineVec q n ⟨n % q, Nat.mod_lt n hq⟩) *
            x ^ P.β ⟨n % q, Nat.mod_lt n hq⟩ *
            typeILinearForm P.weightSystem.u
              (P.rawTypeIPoly (stepLineVec p (n + 1)) (stepLineVec q n)) x) := by
    ext x; rw [stepTypeIPoly_def, typeILinearForm_smul]; ring
  have hne : P.stepTypeINormConst hq n ≠ 0 := P.stepTypeINormConst_ne_zero hq n
  have hinv := P.stepTypeINormConst_eq_integral_inv hp hq n
  have hint_eq :
      (∫ x in Set.Icc 0 1,
          x ^ (stepLineVec q n ⟨n % q, Nat.mod_lt n hq⟩) *
            x ^ P.β ⟨n % q, Nat.mod_lt n hq⟩ *
            typeILinearForm P.weightSystem.u
              (P.rawTypeIPoly (stepLineVec p (n + 1)) (stepLineVec q n)) x) =
        (P.stepTypeINormConst hq n)⁻¹ := by
    rw [hinv, inv_inv]
  rw [hfun, integral_const_mul, hint_eq, mul_inv_cancel₀ hne]

/-- Identification of the explicit Piñeiro step-line Type-I tuple `P.stepTypeIPoly hq n` with the
abstract AT-normalized step-line Type-I tuple `stepLineTypeIPoly P.admissibleATMeasure hp hq n`. -/
theorem stepTypeIPoly_eq_stepLineTypeIPoly {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (n : ℕ) :
    P.stepTypeIPoly hq n = stepLineTypeIPoly P.admissibleATMeasure hp hq n := by
  refine stepLineTypeIPoly_eq_of_spec P.admissibleATMeasure hp hq n
    (P.isRankOneTypeI_stepTypeIPoly hp hq n) ?_
  rw [P.weightSystem_Δ, P.weightSystem_w]
  have hnorm := P.integral_normalization_stepTypeIPoly hp hq n
  rw [stepLineVec_diag hq n] at hnorm
  refine (MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_).trans hnorm
  simp only [weightSystem_v]
  ring

/-- General clockwise closed piecewise-`C¹` contour integral representation of the normalized
step-line Type-I Piñeiro linear form on `(0, 1)`. -/
theorem typeILinearForm_stepTypeIPoly_eq_contourIntegral {p q : ℕ} (P : PineiroParams p q)
    (hq : 0 < q) (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo 0 1) {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (hclosed : γ a = γ b)
    (hoff : ∀ (i : Fin p) (k : ℕ),
      k < stepLineVec p (n + 1) i → ∀ t ∈ Set.uIcc a b, γ t ≠ (P.α i : ℂ) + (k : ℂ))
    (hwind : ∀ (i : Fin p) (k : ℕ), k < stepLineVec p (n + 1) i →
      TauCeti.Contour.windingNumber γ a b ((P.α i : ℂ) + (k : ℂ)) = -1) :
    (typeILinearForm P.weightSystem.u (P.stepTypeIPoly hq n) x : ℂ) =
      (P.stepTypeINormConst hq n : ℂ) *
        ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          (∫ t in a..b, deriv γ t •
            P.typeIContourIntegrand (stepLineVec p (n + 1)) (stepLineVec q n) x (γ t))) := by
  rw [stepTypeIPoly_def, typeILinearForm_smul, Complex.ofReal_mul,
    P.contourIntegral_typeIContourIntegrand _ _ hx hγ hclosed hoff hwind]

/-- Clockwise circle contour integral specialization of
`typeILinearForm_stepTypeIPoly_eq_contourIntegral` on `(0, 1)`. -/
theorem typeILinearForm_stepTypeIPoly_eq_clockwiseCircleIntegral {p q : ℕ} (P : PineiroParams p q)
    (hq : 0 < q) (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo 0 1) {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hpoles : ∀ (i : Fin p) (k : ℕ),
      k < stepLineVec p (n + 1) i → (P.α i : ℂ) + (k : ℂ) ∈ Metric.ball c R) :
    (typeILinearForm P.weightSystem.u (P.stepTypeIPoly hq n) x : ℂ) =
      (P.stepTypeINormConst hq n : ℂ) *
        ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          clockwiseCircleIntegral
            (P.typeIContourIntegrand (stepLineVec p (n + 1)) (stepLineVec q n) x) c R) := by
  rw [stepTypeIPoly_def, typeILinearForm_smul, Complex.ofReal_mul,
    P.clockwiseCircleIntegral_typeIContourIntegrand _ _ hx hR hpoles]

/-- Explicit terminating `${}_{p+q}F_{p+q-1}$` generalized hypergeometric representation of the
normalized step-line Type-I component `(P.stepTypeIPoly hq n i).eval x` when
`0 < stepLineVec p (n + 1) i`. -/
theorem eval_stepTypeIPoly_eq_generalized {p q : ℕ} (P : PineiroParams p q) (hq : 0 < q) (n : ℕ)
    {i : Fin p} (hi : 0 < stepLineVec p (n + 1) i) (x : ℝ) :
    (P.stepTypeIPoly hq n i).eval x =
      P.stepTypeINormConst hq n *
        (((∏ j : Fin q, (ascPochhammer ℝ (stepLineVec q n j)).eval (P.α i + P.β j + 1)) /
          (((stepLineVec p (n + 1) i - 1).factorial : ℝ) *
            ∏ j ∈ Finset.univ.erase i,
              (ascPochhammer ℝ (stepLineVec p (n + 1) j)).eval (P.α j - P.α i))) *
          Hypergeometric.generalized
            (P.typeIUpperParams (stepLineVec p (n + 1)) (stepLineVec q n) i)
            (P.typeILowerParams i) x) := by
  rw [stepTypeIPoly_apply, Polynomial.eval_smul, smul_eq_mul,
    P.eval_rawTypeIPoly_eq_generalized _ _ hi x]

/-- Vanishing `P.stepTypeIPoly hq n i = 0` whenever `stepLineVec p (n + 1) i = 0`. -/
theorem stepTypeIPoly_eq_zero_of_stepLineVec_eq_zero {p q : ℕ} (P : PineiroParams p q)
    (hq : 0 < q) (n : ℕ) {i : Fin p} (hi : stepLineVec p (n + 1) i = 0) :
    P.stepTypeIPoly hq n i = 0 :=
  ((hasMixedDegreeBound_iff_natDegree.mp (P.hasMixedDegreeBound_stepTypeIPoly hq n)) i).1 hi

/-- Explicit `k`-th scalar coefficient formula for `P.stepTypeIPoly hq n i` when
`k < stepLineVec p (n + 1) i`. -/
theorem coeff_stepTypeIPoly_of_lt {p q : ℕ} (P : PineiroParams p q) (hq : 0 < q) (n : ℕ)
    (i : Fin p) {k : ℕ} (hk : k < stepLineVec p (n + 1) i) :
    (P.stepTypeIPoly hq n i).coeff k =
      P.stepTypeINormConst hq n *
        ((∏ j : Fin q, (ascPochhammer ℝ (stepLineVec q n j)).eval (P.α i + (k : ℝ) + P.β j + 1)) /
          ((∏ j ∈ Finset.univ.erase i,
              (ascPochhammer ℝ (stepLineVec p (n + 1) j)).eval (P.α j - P.α i - (k : ℝ))) *
            (k.factorial : ℝ) * ((stepLineVec p (n + 1) i - k - 1).factorial : ℝ) *
            (-1 : ℝ) ^ k)) := by
  rw [stepTypeIPoly_apply, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
    P.coeff_rawTypeIPoly_of_lt _ _ i hk]

/-- Vanishing `(P.stepTypeIPoly hq n i).coeff k = 0` for `stepLineVec p (n + 1) i ≤ k`. -/
theorem coeff_stepTypeIPoly_of_le {p q : ℕ} (P : PineiroParams p q) (hq : 0 < q) (n : ℕ)
    (i : Fin p) {k : ℕ} (hk : stepLineVec p (n + 1) i ≤ k) :
    (P.stepTypeIPoly hq n i).coeff k = 0 :=
  (hasMixedDegreeBound_iff_coeff_eq_zero.mp (P.hasMixedDegreeBound_stepTypeIPoly hq n)) i k hk

/-- Nonvanishing `(P.stepTypeIPoly hq n i).coeff k ≠ 0` for every active index
`k < stepLineVec p (n + 1) i`. -/
theorem coeff_stepTypeIPoly_ne_zero {p q : ℕ} (P : PineiroParams p q) (hq : 0 < q) (n : ℕ)
    (i : Fin p) {k : ℕ} (hk : k < stepLineVec p (n + 1) i) :
    (P.stepTypeIPoly hq n i).coeff k ≠ 0 := by
  rw [stepTypeIPoly_apply, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_rawTypeIPoly]
  exact mul_ne_zero (P.stepTypeINormConst_ne_zero hq n) (P.rawTypeICoeff_ne_zero _ _ i hk)

/-- Monomial sum expansion `P.stepTypeIPoly hq n i = ∑_{k < n_{i, n}} C (coeff k) * X ^ k`. -/
theorem stepTypeIPoly_eq_sum_range {p q : ℕ} (P : PineiroParams p q) (hq : 0 < q) (n : ℕ)
    (i : Fin p) :
    P.stepTypeIPoly hq n i =
      ∑ k ∈ Finset.range (stepLineVec p (n + 1) i),
        Polynomial.C ((P.stepTypeIPoly hq n i).coeff k) * Polynomial.X ^ k := by
  ext m
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hm : m < stepLineVec p (n + 1) i
  · rw [Finset.sum_eq_single m
      (fun k _ hkm ↦ by simp [Ne.symm hkm])
      (fun hmem ↦ (hmem (Finset.mem_range.mpr hm)).elim)]
    simp
  · rw [P.coeff_stepTypeIPoly_of_le hq n i (Nat.le_of_not_lt hm)]
    exact (Finset.sum_eq_zero fun k hk ↦ by
      have hne : m ≠ k := fun heq ↦ hm (heq ▸ Finset.mem_range.mp hk)
      simp [hne]).symm

/-- Exact component degree `(P.stepTypeIPoly hq n i).natDegree = stepLineVec p (n + 1) i - 1`
whenever `0 < stepLineVec p (n + 1) i`. -/
theorem natDegree_stepTypeIPoly {p q : ℕ} (P : PineiroParams p q) (hq : 0 < q) (n : ℕ)
    {i : Fin p} (hi : 0 < stepLineVec p (n + 1) i) :
    (P.stepTypeIPoly hq n i).natDegree = stepLineVec p (n + 1) i - 1 := by
  rw [stepTypeIPoly_apply, Polynomial.smul_eq_C_mul,
    Polynomial.natDegree_C_mul (P.stepTypeINormConst_ne_zero hq n),
    P.natDegree_rawTypeIPoly _ _ hi]

/-- Explicit leading coefficient of `P.stepTypeIPoly hq n i` whenever
`0 < stepLineVec p (n + 1) i`. -/
theorem leadingCoeff_stepTypeIPoly {p q : ℕ} (P : PineiroParams p q) (hq : 0 < q) (n : ℕ)
    {i : Fin p} (hi : 0 < stepLineVec p (n + 1) i) :
    (P.stepTypeIPoly hq n i).leadingCoeff =
      (-1 : ℝ) ^ (stepLineVec p (n + 1) i - 1) * P.stepTypeINormConst hq n *
        ((∏ j : Fin q,
            (ascPochhammer ℝ (stepLineVec q n j)).eval
              (P.α i + (stepLineVec p (n + 1) i : ℝ) + P.β j)) /
          ((∏ j ∈ Finset.univ.erase i,
              (ascPochhammer ℝ (stepLineVec p (n + 1) j)).eval
                (P.α j - P.α i - (stepLineVec p (n + 1) i : ℝ) + 1)) *
            ((stepLineVec p (n + 1) i - 1).factorial : ℝ))) := by
  let d := stepLineVec p (n + 1) i - 1
  have hsign_sq : (-1 : ℝ) ^ d * (-1 : ℝ) ^ d = 1 := by
    rw [← mul_pow]; norm_num
  have hsign_ne : (-1 : ℝ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
  rw [stepTypeIPoly_apply, Polynomial.smul_eq_C_mul, Polynomial.leadingCoeff_mul,
    Polynomial.leadingCoeff_C, P.leadingCoeff_rawTypeIPoly _ _ hi]
  change P.stepTypeINormConst hq n * (_ / (_ * (-1 : ℝ) ^ d)) = (-1 : ℝ) ^ d * _ * _
  rw [div_mul_eq_div_div, mul_div_assoc', div_eq_iff hsign_ne]
  calc
    P.stepTypeINormConst hq n *
        ((∏ j : Fin q,
            (ascPochhammer ℝ (stepLineVec q n j)).eval
              (P.α i + (stepLineVec p (n + 1) i : ℝ) + P.β j)) /
          ((∏ j ∈ Finset.univ.erase i,
              (ascPochhammer ℝ (stepLineVec p (n + 1) j)).eval
                (P.α j - P.α i - (stepLineVec p (n + 1) i : ℝ) + 1)) *
            (d.factorial : ℝ)))
      = ((-1 : ℝ) ^ d * (-1 : ℝ) ^ d) * P.stepTypeINormConst hq n *
          ((∏ j : Fin q,
              (ascPochhammer ℝ (stepLineVec q n j)).eval
                (P.α i + (stepLineVec p (n + 1) i : ℝ) + P.β j)) /
            ((∏ j ∈ Finset.univ.erase i,
                (ascPochhammer ℝ (stepLineVec p (n + 1) j)).eval
                  (P.α j - P.α i - (stepLineVec p (n + 1) i : ℝ) + 1)) *
              (d.factorial : ℝ))) := by rw [hsign_sq, one_mul]
    _ = (-1 : ℝ) ^ d * P.stepTypeINormConst hq n *
          ((∏ j : Fin q,
              (ascPochhammer ℝ (stepLineVec q n j)).eval
                (P.α i + (stepLineVec p (n + 1) i : ℝ) + P.β j)) /
            ((∏ j ∈ Finset.univ.erase i,
                (ascPochhammer ℝ (stepLineVec p (n + 1) j)).eval
                  (P.α j - P.α i - (stepLineVec p (n + 1) i : ℝ) + 1)) *
              (d.factorial : ℝ))) *
          (-1 : ℝ) ^ d := by ring

/-- Nonvanishing of `(P.stepTypeIPoly hq n i).leadingCoeff` when `0 < stepLineVec p (n + 1) i`. -/
theorem leadingCoeff_stepTypeIPoly_ne_zero {p q : ℕ} (P : PineiroParams p q) (hq : 0 < q) (n : ℕ)
    {i : Fin p} (hi : 0 < stepLineVec p (n + 1) i) :
    (P.stepTypeIPoly hq n i).leadingCoeff ≠ 0 := by
  rw [Polynomial.leadingCoeff, P.natDegree_stepTypeIPoly hq n hi]
  exact P.coeff_stepTypeIPoly_ne_zero hq n i (Nat.sub_lt hi zero_lt_one)

/-- Unconditional explicit leading coefficient of `P.stepTypeIPoly hq n` at the remainder
component `i = ⟨n % p, Nat.mod_lt n hp⟩` (`0 < p`), where `stepLineVec p (n + 1) i = n / p + 1`. -/
theorem leadingCoeff_stepTypeIPoly_diag {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (n : ℕ) :
    (P.stepTypeIPoly hq n ⟨n % p, Nat.mod_lt n hp⟩).leadingCoeff =
      (-1 : ℝ) ^ (n / p) * P.stepTypeINormConst hq n *
        ((∏ j : Fin q,
            (ascPochhammer ℝ (stepLineVec q n j)).eval
              (P.α ⟨n % p, Nat.mod_lt n hp⟩ + ((n / p + 1 : ℕ) : ℝ) + P.β j)) /
          ((∏ j ∈ Finset.univ.erase ⟨n % p, Nat.mod_lt n hp⟩,
              (ascPochhammer ℝ (stepLineVec p (n + 1) j)).eval
                (P.α j - P.α ⟨n % p, Nat.mod_lt n hp⟩ - ((n / p + 1 : ℕ) : ℝ) + 1)) *
            ((n / p).factorial : ℝ))) := by
  have hi : 0 < stepLineVec p (n + 1) ⟨n % p, Nat.mod_lt n hp⟩ := by
    rw [stepLineVec_diag_succ hp n]; exact Nat.succ_pos _
  simpa [stepLineVec_diag_succ hp n] using P.leadingCoeff_stepTypeIPoly hq n hi

/-- Nonvanishing of `(P.stepTypeIPoly hq n ⟨n % p, Nat.mod_lt n hp⟩).leadingCoeff`. -/
theorem leadingCoeff_stepTypeIPoly_diag_ne_zero {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (n : ℕ) :
    (P.stepTypeIPoly hq n ⟨n % p, Nat.mod_lt n hp⟩).leadingCoeff ≠ 0 :=
  P.leadingCoeff_stepTypeIPoly_ne_zero hq n
    (by rw [stepLineVec_diag_succ hp n]; exact Nat.succ_pos _)

/-- Closed-form Mellin moments `∫_0^1 x^k x^{β_s} A_n(x) dx` of the normalized step-line Type-I
Piñeiro linear form (`0 < p`, `0 < q`). -/
theorem integral_mellin_stepTypeIPoly {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (n : ℕ) (s : Fin q) (k : ℕ) :
    (∫ x in Set.Icc 0 1,
        x ^ k * x ^ P.β s * typeILinearForm P.weightSystem.u (P.stepTypeIPoly hq n) x) =
      P.stepTypeINormConst hq n *
        ((∏ j : Fin q, (ascPochhammer ℝ (stepLineVec q n j)).eval (P.β j - P.β s - (k : ℝ))) /
          (∏ i : Fin p,
            (ascPochhammer ℝ (stepLineVec p (n + 1) i)).eval (P.α i + P.β s + (k : ℝ) + 1))) := by
  have hmod : multiIndexModulus (stepLineVec p (n + 1)) =
      multiIndexModulus (stepLineVec q n) + 1 := by
    rw [multiIndexModulus_stepLineVec hp, multiIndexModulus_stepLineVec hq]
  have hfun :
      (fun x : ℝ ↦ x ^ k * x ^ P.β s * typeILinearForm P.weightSystem.u (P.stepTypeIPoly hq n) x) =
        fun x : ℝ ↦ P.stepTypeINormConst hq n *
          (x ^ k * x ^ P.β s *
            typeILinearForm P.weightSystem.u
              (P.rawTypeIPoly (stepLineVec p (n + 1)) (stepLineVec q n)) x) := by
    ext x; rw [stepTypeIPoly_def, typeILinearForm_smul]; ring
  rw [hfun, integral_const_mul, P.integral_mellin_rawTypeIPoly hmod s k]

end PineiroParams

end StepLineTypeI

/-! ### 3. Monic Step-Line Type-II Piñeiro Polynomials -/

section StepLineTypeII

namespace PineiroParams

/-- Normalization constant `C_n` fixing the monic step-line Type-II condition
`LC(B_n^{(n mod q)}) = 1` at `j₀ = n mod q` and `m_{j₀} = stepLineVec q (n + 1) j₀ = n / q + 1`. -/
noncomputable def stepTypeIINormConst {p q : ℕ} (P : PineiroParams p q) (hq : 0 < q) (n : ℕ) : ℝ :=
  let j₀ : Fin q := ⟨n % q, Nat.mod_lt n hq⟩
  let m₀ : ℕ := stepLineVec q (n + 1) j₀
  ((∏ j ∈ Finset.univ.erase j₀,
      (ascPochhammer ℝ (stepLineVec q (n + 1) j)).eval (P.β j - P.β j₀ - (m₀ : ℝ) + 1)) /
    (∏ i : Fin p,
      (ascPochhammer ℝ (stepLineVec p n i)).eval (P.β j₀ + (m₀ : ℝ) + P.α i))) *
    ((m₀ - 1).factorial : ℝ) * (-1 : ℝ) ^ (m₀ - 1)

/-- Unfolding definition of `stepTypeIINormConst`. -/
theorem stepTypeIINormConst_def {p q : ℕ} (P : PineiroParams p q) (hq : 0 < q) (n : ℕ) :
    P.stepTypeIINormConst hq n =
      ((∏ j ∈ Finset.univ.erase ⟨n % q, Nat.mod_lt n hq⟩,
          (ascPochhammer ℝ (stepLineVec q (n + 1) j)).eval
            (P.β j - P.β ⟨n % q, Nat.mod_lt n hq⟩ -
              (stepLineVec q (n + 1) ⟨n % q, Nat.mod_lt n hq⟩ : ℝ) + 1)) /
        (∏ i : Fin p,
          (ascPochhammer ℝ (stepLineVec p n i)).eval
            (P.β ⟨n % q, Nat.mod_lt n hq⟩ +
              (stepLineVec q (n + 1) ⟨n % q, Nat.mod_lt n hq⟩ : ℝ) + P.α i))) *
        ((stepLineVec q (n + 1) ⟨n % q, Nat.mod_lt n hq⟩ - 1).factorial : ℝ) *
        (-1 : ℝ) ^ (stepLineVec q (n + 1) ⟨n % q, Nat.mod_lt n hq⟩ - 1) := by rfl

/-- Nonvanishing of `P.stepTypeIINormConst hq n` for all admissible parameters `P`. -/
theorem stepTypeIINormConst_ne_zero {p q : ℕ} (P : PineiroParams p q) (hq : 0 < q) (n : ℕ) :
    P.stepTypeIINormConst hq n ≠ 0 := by
  let j₀ : Fin q := ⟨n % q, Nat.mod_lt n hq⟩
  let m₀ : ℕ := stepLineVec q (n + 1) j₀
  have hm₀_ge : (1 : ℝ) ≤ (m₀ : ℝ) := by
    have hdiag : m₀ = n / q + 1 := stepLineVec_diag_succ hq n
    rw [hdiag]
    exact_mod_cast Nat.le_add_left 1 (n / q)
  rw [stepTypeIINormConst_def]
  have hnum : (∏ j ∈ Finset.univ.erase j₀,
      (ascPochhammer ℝ (stepLineVec q (n + 1) j)).eval (P.β j - P.β j₀ - (m₀ : ℝ) + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦ ascPochhammer_ne_zero_of_not_int (fun z hz ↦
      P.β_sub_not_int j j₀ (Finset.ne_of_mem_erase hj) (z + (m₀ : ℤ) - 1)
        (by push_cast; linarith)) _
  have hden : (∏ i : Fin p,
      (ascPochhammer ℝ (stepLineVec p n i)).eval (P.β j₀ + (m₀ : ℝ) + P.α i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ (ascPochhammer_pos_of_pos
      (by linarith [P.neg_one_lt_add i j₀]) _).ne'
  exact mul_ne_zero (mul_ne_zero (div_ne_zero hnum hden)
    (Nat.cast_ne_zero.mpr (m₀ - 1).factorial_ne_zero)) (pow_ne_zero _ (by norm_num))

/-- `P.stepTypeIINormConst hq n` equals the reciprocal of the leading coefficient of the
unnormalized `j₀ = n mod q` component `P.rawTypeIIPoly (stepLineVec p n) (stepLineVec q (n + 1))`.
-/
theorem stepTypeIINormConst_eq_leadingCoeff_inv {p q : ℕ} (P : PineiroParams p q)
    (hq : 0 < q) (n : ℕ) :
    P.stepTypeIINormConst hq n =
      (P.rawTypeIIPoly (stepLineVec p n) (stepLineVec q (n + 1))
        ⟨n % q, Nat.mod_lt n hq⟩).leadingCoeff⁻¹ := by
  let j₀ : Fin q := ⟨n % q, Nat.mod_lt n hq⟩
  have hj₀ : 0 < stepLineVec q (n + 1) j₀ := by
    rw [stepLineVec_diag_succ hq n]; exact Nat.succ_pos _
  rw [P.leadingCoeff_rawTypeIIPoly (stepLineVec p n) (stepLineVec q (n + 1)) hj₀, inv_div,
    stepTypeIINormConst_def]
  ring

/-- Monic step-line Type-II Piñeiro polynomial tuple `B_n : Fin q → ℝ[X]`. -/
noncomputable def stepTypeIIPoly {p q : ℕ} (P : PineiroParams p q) (hq : 0 < q) (n : ℕ) :
    Fin q → ℝ[X] :=
  P.stepTypeIINormConst hq n • P.rawTypeIIPoly (stepLineVec p n) (stepLineVec q (n + 1))

/-- Unfolding definition of `stepTypeIIPoly`. -/
theorem stepTypeIIPoly_def {p q : ℕ} (P : PineiroParams p q) (hq : 0 < q) (n : ℕ) :
    P.stepTypeIIPoly hq n =
      P.stepTypeIINormConst hq n • P.rawTypeIIPoly (stepLineVec p n) (stepLineVec q (n + 1)) := by
  rfl

/-- Componentwise evaluation of `stepTypeIIPoly`. -/
theorem stepTypeIIPoly_apply {p q : ℕ} (P : PineiroParams p q) (hq : 0 < q) (n : ℕ) (j : Fin q) :
    P.stepTypeIIPoly hq n j =
      P.stepTypeIINormConst hq n • P.rawTypeIIPoly (stepLineVec p n) (stepLineVec q (n + 1)) j := by
  rfl

/-- Componentwise degree bound
`HasMixedDegreeBound (stepLineVec q (n + 1)) (P.stepTypeIIPoly hq n)`. -/
theorem hasMixedDegreeBound_stepTypeIIPoly {p q : ℕ} (P : PineiroParams p q) (hq : 0 < q) (n : ℕ) :
    HasMixedDegreeBound (stepLineVec q (n + 1)) (P.stepTypeIIPoly hq n) := fun j ↦
  Submodule.smul_mem _ (P.stepTypeIINormConst hq n)
    (P.hasMixedDegreeBound_rawTypeIIPoly (stepLineVec p n) (stepLineVec q (n + 1)) j)

/-- Rank-one Type-II mixed orthogonality of `P.stepTypeIIPoly hq n` when `0 < p`. -/
theorem isRankOneTypeII_stepTypeIIPoly {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (n : ℕ) :
    IsRankOneTypeII P.weightSystem (stepLineVec p n) (stepLineVec q (n + 1))
      (P.stepTypeIIPoly hq n) := by
  have hmod : multiIndexModulus (stepLineVec q (n + 1)) =
      multiIndexModulus (stepLineVec p n) + 1 := by
    rw [multiIndexModulus_stepLineVec hq, multiIndexModulus_stepLineVec hp]
  exact (rankOneTypeIISubmodule P.weightSystem _ _).smul_mem (P.stepTypeIINormConst hq n)
    (P.isRankOneTypeII_rawTypeIIPoly hmod)

/-- Exact degree `(P.stepTypeIIPoly hq n j).natDegree = stepLineVec q (n + 1) j - 1` whenever
`0 < stepLineVec q (n + 1) j`. -/
theorem natDegree_stepTypeIIPoly {p q : ℕ} (P : PineiroParams p q) (hq : 0 < q) (n : ℕ)
    {j : Fin q} (hj : 0 < stepLineVec q (n + 1) j) :
    (P.stepTypeIIPoly hq n j).natDegree = stepLineVec q (n + 1) j - 1 := by
  rw [stepTypeIIPoly_apply, Polynomial.smul_eq_C_mul,
    Polynomial.natDegree_C_mul (P.stepTypeIINormConst_ne_zero hq n),
    P.natDegree_rawTypeIIPoly _ _ hj]

/-- Exact degree `n / q` of the remainder component
`P.stepTypeIIPoly hq n ⟨n % q, Nat.mod_lt n hq⟩`. -/
theorem natDegree_stepTypeIIPoly_diag {p q : ℕ} (P : PineiroParams p q) (hq : 0 < q) (n : ℕ) :
    (P.stepTypeIIPoly hq n ⟨n % q, Nat.mod_lt n hq⟩).natDegree = n / q := by
  have hj₀ : 0 < stepLineVec q (n + 1) ⟨n % q, Nat.mod_lt n hq⟩ := by
    rw [stepLineVec_diag_succ hq n]; exact Nat.succ_pos _
  simpa [stepLineVec_diag_succ hq n] using P.natDegree_stepTypeIIPoly hq n hj₀

/-- Unit leading coefficient `LC(B_n^{(n mod q)}) = 1` of `P.stepTypeIIPoly hq n`. -/
theorem leadingCoeff_stepTypeIIPoly_diag {p q : ℕ} (P : PineiroParams p q) (hq : 0 < q) (n : ℕ) :
    (P.stepTypeIIPoly hq n ⟨n % q, Nat.mod_lt n hq⟩).leadingCoeff = 1 := by
  have hc_ne : P.stepTypeIINormConst hq n ≠ 0 := P.stepTypeIINormConst_ne_zero hq n
  have hraw_ne :
      (P.rawTypeIIPoly (stepLineVec p n) (stepLineVec q (n + 1))
        ⟨n % q, Nat.mod_lt n hq⟩).leadingCoeff ≠ 0 := by
    intro h0
    rw [P.stepTypeIINormConst_eq_leadingCoeff_inv hq n, h0, inv_zero] at hc_ne
    exact hc_ne rfl
  rw [stepTypeIIPoly_apply, Polynomial.smul_eq_C_mul, Polynomial.leadingCoeff_mul,
    Polynomial.leadingCoeff_C, P.stepTypeIINormConst_eq_leadingCoeff_inv hq n,
    inv_mul_cancel₀ hraw_ne]

/-- Monicity `(P.stepTypeIIPoly hq n ⟨n % q, Nat.mod_lt n hq⟩).Monic`. -/
theorem monic_stepTypeIIPoly_diag {p q : ℕ} (P : PineiroParams p q) (hq : 0 < q) (n : ℕ) :
    (P.stepTypeIIPoly hq n ⟨n % q, Nat.mod_lt n hq⟩).Monic :=
  P.leadingCoeff_stepTypeIIPoly_diag hq n

/-- Unit `(n / q)`-th coefficient
`(P.stepTypeIIPoly hq n ⟨n % q, Nat.mod_lt n hq⟩).coeff (n / q) = 1`. -/
theorem coeff_stepTypeIIPoly_diag {p q : ℕ} (P : PineiroParams p q) (hq : 0 < q) (n : ℕ) :
    (P.stepTypeIIPoly hq n ⟨n % q, Nat.mod_lt n hq⟩).coeff (n / q) = 1 := by
  rw [← P.natDegree_stepTypeIIPoly_diag hq n, ← Polynomial.leadingCoeff,
    P.leadingCoeff_stepTypeIIPoly_diag hq n]

/-- Identification of the explicit monic Piñeiro step-line Type-II tuple `P.stepTypeIIPoly hq n`
with `stepLineTypeIIPoly P.admissibleATMeasure hp hq n` when `0 < p`. -/
theorem stepTypeIIPoly_eq_stepLineTypeIIPoly {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (n : ℕ) :
    P.stepTypeIIPoly hq n = stepLineTypeIIPoly P.admissibleATMeasure hp hq n :=
  stepLineTypeIIPoly_eq_of_spec P.admissibleATMeasure hp hq n
    (P.isRankOneTypeII_stepTypeIIPoly hp hq n) (P.coeff_stepTypeIIPoly_diag hq n)

/-- General clockwise closed piecewise-`C¹` contour integral representation of the monic step-line
Type-II Piñeiro linear form on `(0, 1)`. -/
theorem typeIILinearForm_stepTypeIIPoly_eq_contourIntegral {p q : ℕ} (P : PineiroParams p q)
    (hq : 0 < q) (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo 0 1) {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (hclosed : γ a = γ b)
    (hoff : ∀ (j : Fin q) (k : ℕ),
      k < stepLineVec q (n + 1) j → ∀ t ∈ Set.uIcc a b, γ t ≠ (P.β j : ℂ) + (k : ℂ))
    (hwind : ∀ (j : Fin q) (k : ℕ), k < stepLineVec q (n + 1) j →
      TauCeti.Contour.windingNumber γ a b ((P.β j : ℂ) + (k : ℂ)) = -1) :
    (typeIILinearForm P.weightSystem.v (P.stepTypeIIPoly hq n) x : ℂ) =
      (P.stepTypeIINormConst hq n : ℂ) *
        ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          (∫ t in a..b, deriv γ t •
            P.typeIIContourIntegrand (stepLineVec p n) (stepLineVec q (n + 1)) x (γ t))) := by
  rw [stepTypeIIPoly_def, typeIILinearForm_smul, Complex.ofReal_mul,
    P.contourIntegral_typeIIContourIntegrand _ _ hx hγ hclosed hoff hwind]

/-- Clockwise circle contour integral specialization of
`typeIILinearForm_stepTypeIIPoly_eq_contourIntegral` on `(0, 1)`. -/
theorem typeIILinearForm_stepTypeIIPoly_eq_clockwiseCircleIntegral {p q : ℕ} (P : PineiroParams p q)
    (hq : 0 < q) (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo 0 1) {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hpoles : ∀ (j : Fin q) (k : ℕ),
      k < stepLineVec q (n + 1) j → (P.β j : ℂ) + (k : ℂ) ∈ Metric.ball c R) :
    (typeIILinearForm P.weightSystem.v (P.stepTypeIIPoly hq n) x : ℂ) =
      (P.stepTypeIINormConst hq n : ℂ) *
        ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          clockwiseCircleIntegral
            (P.typeIIContourIntegrand (stepLineVec p n) (stepLineVec q (n + 1)) x) c R) := by
  rw [stepTypeIIPoly_def, typeIILinearForm_smul, Complex.ofReal_mul,
    P.clockwiseCircleIntegral_typeIIContourIntegrand _ _ hx hR hpoles]

/-- Explicit terminating `${}_{p+q}F_{p+q-1}$` generalized hypergeometric representation of the
monic step-line Type-II component `(P.stepTypeIIPoly hq n j).eval x` when
`0 < stepLineVec q (n + 1) j`. -/
theorem eval_stepTypeIIPoly_eq_generalized {p q : ℕ} (P : PineiroParams p q) (hq : 0 < q) (n : ℕ)
    {j : Fin q} (hj : 0 < stepLineVec q (n + 1) j) (x : ℝ) :
    (P.stepTypeIIPoly hq n j).eval x =
      P.stepTypeIINormConst hq n *
        (((∏ i : Fin p, (ascPochhammer ℝ (stepLineVec p n i)).eval (P.α i + P.β j + 1)) /
          (((stepLineVec q (n + 1) j - 1).factorial : ℝ) *
            ∏ h ∈ Finset.univ.erase j,
              (ascPochhammer ℝ (stepLineVec q (n + 1) h)).eval (P.β h - P.β j))) *
          Hypergeometric.generalized
            (P.typeIIUpperParams (stepLineVec p n) (stepLineVec q (n + 1)) j)
            (P.typeIILowerParams j) x) := by
  rw [stepTypeIIPoly_apply, Polynomial.eval_smul, smul_eq_mul,
    P.eval_rawTypeIIPoly_eq_generalized _ _ hj x]

/-- Vanishing `P.stepTypeIIPoly hq n j = 0` whenever `stepLineVec q (n + 1) j = 0`. -/
theorem stepTypeIIPoly_eq_zero_of_stepLineVec_eq_zero {p q : ℕ} (P : PineiroParams p q)
    (hq : 0 < q) (n : ℕ) {j : Fin q} (hj : stepLineVec q (n + 1) j = 0) :
    P.stepTypeIIPoly hq n j = 0 :=
  ((hasMixedDegreeBound_iff_natDegree.mp (P.hasMixedDegreeBound_stepTypeIIPoly hq n)) j).1 hj

/-- Explicit `k`-th scalar coefficient formula for `P.stepTypeIIPoly hq n j` when
`k < stepLineVec q (n + 1) j`. -/
theorem coeff_stepTypeIIPoly_of_lt {p q : ℕ} (P : PineiroParams p q) (hq : 0 < q) (n : ℕ)
    (j : Fin q) {k : ℕ} (hk : k < stepLineVec q (n + 1) j) :
    (P.stepTypeIIPoly hq n j).coeff k =
      P.stepTypeIINormConst hq n *
        ((∏ i : Fin p, (ascPochhammer ℝ (stepLineVec p n i)).eval (P.α i + (k : ℝ) + P.β j + 1)) /
          ((∏ i ∈ Finset.univ.erase j,
              (ascPochhammer ℝ (stepLineVec q (n + 1) i)).eval (P.β i - P.β j - (k : ℝ))) *
            (k.factorial : ℝ) * ((stepLineVec q (n + 1) j - k - 1).factorial : ℝ) *
            (-1 : ℝ) ^ k)) := by
  rw [stepTypeIIPoly_apply, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
    P.coeff_rawTypeIIPoly_of_lt _ _ j hk]

/-- Vanishing `(P.stepTypeIIPoly hq n j).coeff k = 0` for `stepLineVec q (n + 1) j ≤ k`. -/
theorem coeff_stepTypeIIPoly_of_le {p q : ℕ} (P : PineiroParams p q) (hq : 0 < q) (n : ℕ)
    (j : Fin q) {k : ℕ} (hk : stepLineVec q (n + 1) j ≤ k) :
    (P.stepTypeIIPoly hq n j).coeff k = 0 :=
  (hasMixedDegreeBound_iff_coeff_eq_zero.mp (P.hasMixedDegreeBound_stepTypeIIPoly hq n)) j k hk

/-- Nonvanishing `(P.stepTypeIIPoly hq n j).coeff k ≠ 0` for `k < stepLineVec q (n + 1) j`. -/
theorem coeff_stepTypeIIPoly_ne_zero {p q : ℕ} (P : PineiroParams p q) (hq : 0 < q) (n : ℕ)
    (j : Fin q) {k : ℕ} (hk : k < stepLineVec q (n + 1) j) :
    (P.stepTypeIIPoly hq n j).coeff k ≠ 0 := by
  rw [stepTypeIIPoly_apply, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_rawTypeIIPoly]
  exact mul_ne_zero (P.stepTypeIINormConst_ne_zero hq n) (P.rawTypeIICoeff_ne_zero _ _ j hk)

/-- Monomial sum expansion `P.stepTypeIIPoly hq n j = ∑_{k < m_{j, n}} C (coeff k) * X ^ k`. -/
theorem stepTypeIIPoly_eq_sum_range {p q : ℕ} (P : PineiroParams p q) (hq : 0 < q) (n : ℕ)
    (j : Fin q) :
    P.stepTypeIIPoly hq n j =
      ∑ k ∈ Finset.range (stepLineVec q (n + 1) j),
        Polynomial.C ((P.stepTypeIIPoly hq n j).coeff k) * Polynomial.X ^ k := by
  ext m
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hm : m < stepLineVec q (n + 1) j
  · rw [Finset.sum_eq_single m
      (fun k _ hkm ↦ by simp [Ne.symm hkm])
      (fun hmem ↦ (hmem (Finset.mem_range.mpr hm)).elim)]
    simp
  · rw [P.coeff_stepTypeIIPoly_of_le hq n j (Nat.le_of_not_lt hm)]
    exact (Finset.sum_eq_zero fun k hk ↦ by
      have hne : m ≠ k := fun heq ↦ hm (heq ▸ Finset.mem_range.mp hk)
      simp [hne]).symm

/-- Closed-form Mellin moments `∫_0^1 x^k x^{α_s} B_n(x) dx` of the monic step-line Type-II Piñeiro
linear form (`0 < p`, `0 < q`). -/
theorem integral_mellin_stepTypeIIPoly {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (n : ℕ) (s : Fin p) (k : ℕ) :
    (∫ x in Set.Icc 0 1,
        x ^ k * x ^ P.α s * typeIILinearForm P.weightSystem.v (P.stepTypeIIPoly hq n) x) =
      P.stepTypeIINormConst hq n *
        ((∏ i : Fin p, (ascPochhammer ℝ (stepLineVec p n i)).eval (P.α i - P.α s - (k : ℝ))) /
          (∏ j : Fin q,
            (ascPochhammer ℝ (stepLineVec q (n + 1) j)).eval (P.β j + P.α s + (k : ℝ) + 1))) := by
  have hmod : multiIndexModulus (stepLineVec q (n + 1)) =
      multiIndexModulus (stepLineVec p n) + 1 := by
    rw [multiIndexModulus_stepLineVec hq, multiIndexModulus_stepLineVec hp]
  have hfun :
      (fun x : ℝ ↦
          x ^ k * x ^ P.α s * typeIILinearForm P.weightSystem.v (P.stepTypeIIPoly hq n) x) =
        fun x : ℝ ↦ P.stepTypeIINormConst hq n *
          (x ^ k * x ^ P.α s *
            typeIILinearForm P.weightSystem.v
              (P.rawTypeIIPoly (stepLineVec p n) (stepLineVec q (n + 1))) x) := by
    ext x; rw [stepTypeIIPoly_def, typeIILinearForm_smul]; ring
  rw [hfun, integral_const_mul, P.integral_mellin_rawTypeIIPoly hmod s k]

end PineiroParams

end StepLineTypeII

end Papers.arxiv_2609_07678
