module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Johannes Hagel,
"Algebraic Detection of Tube Rupture via a Cubic Discriminant Criterion",
arXiv:2601.10736 (v1), https://arxiv.org/abs/2601.10736.
Original paper copyright (c) 2026 Johannes Hagel, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Algebra.CubicDiscriminant
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.FieldTheory.IsRealClosed.Real
import TauCeti.Algebra.Polynomial.Cubic.RepeatedRoot
import TauCeti.Algebra.Polynomial.RealClosed.Quadratic

/-!
# Real Cubic Discriminant Criterion for Tube Rupture

This module formalizes the real cubic discriminant theory underlying the algebraic characterization
of bridge windows and confinement barriers for quadratic-in-momentum invariants. Over `ℝ`, a
non-degenerate cubic `P : Cubic ℝ` (`P.a ≠ 0`) admits at least one real root `r`, and factoring
out `X - C r` expresses `P.discr` as `(P'(r))² * discrim P.a b' c'`. From this identity we derive
the full real cubic discriminant sign trichotomy (`P.discr < 0`, `0 < P.discr`, and `P.discr = 0`
split by the covariant `P.b ^ 2 - 3 * P.a * P.c`), the sharp unique-real-root criterion, and the
superlevel-set interval decompositions and connected-component topology for `P.a < 0`.

## Main declarations

- `Papers.arxiv_2601_10736.Cubic.discr_eq_remark_formula`,
  `Papers.arxiv_2601_10736.Cubic.toPoly_discr_eq_discr`: explicit polynomial discriminant
  formula and agreement between `Polynomial.discr P.toPoly` and `Cubic.discr P`.
- `Papers.arxiv_2601_10736.Cubic.exists_real_root`,
  `Papers.arxiv_2601_10736.Cubic.toPoly_eq_X_sub_C_mul_quadratic_of_isRoot`,
  `Papers.arxiv_2601_10736.Cubic.eval_derivative_toPoly_of_isRoot`,
  `Papers.arxiv_2601_10736.Cubic.discr_eq_eval_derivative_sq_mul_discrim`:
  real root existence, linear–quadratic factorization, derivative evaluation, and the discriminant
  factorization identity.
- `Papers.arxiv_2601_10736.Cubic.discr_lt_zero_iff_existsUnique_simple_root`,
  `Papers.arxiv_2601_10736.Cubic.discr_lt_zero_iff_existsUnique_root_and_discr_ne_zero`,
  `Papers.arxiv_2601_10736.Cubic.discr_lt_zero_iff_ncard_rootSet_eq_one_and_discr_ne_zero`,
  `Papers.arxiv_2601_10736.Cubic.discr_lt_zero_iff_complex_conjugate_roots`: negative-discriminant
  characterizations of a unique simple real root and of one real plus a complex-conjugate pair of
  non-real roots.
- `Papers.arxiv_2601_10736.Cubic.discr_pos_iff_exists_three_strict_roots`,
  `Papers.arxiv_2601_10736.Cubic.discr_pos_iff_ncard_rootSet_eq_three`:
  positive-discriminant characterizations of three distinct real roots.
- `Papers.arxiv_2601_10736.Cubic.discr_eq_zero_and_covariant_eq_zero_iff_triple_root`,
  `Papers.arxiv_2601_10736.Cubic.discr_eq_zero_and_covariant_ne_zero_iff_double_and_simple_root`:
  zero-discriminant classification into triple roots vs. one double and one distinct simple root.
- `Papers.arxiv_2601_10736.Cubic.existsUnique_real_root_iff_discr_lt_zero_or_triple`,
  `Papers.arxiv_2601_10736.Cubic.ncard_rootSet_eq_one_iff_discr_lt_zero_or_triple`,
  `Papers.arxiv_2601_10736.Cubic.triple_root_unique_real_root_not_discr_lt_zero`: sharp
  characterization of having a unique real root and the explicit triple-root witness.
- `Papers.arxiv_2601_10736.Cubic.superlevel_eq_Iic_of_a_neg_of_existsUnique_root`,
  `Papers.arxiv_2601_10736.Cubic.superlevel_of_a_neg_of_discr_lt_zero`,
  `Papers.arxiv_2601_10736.Cubic.superlevel_of_a_neg_of_double_and_simple_root`,
  `Papers.arxiv_2601_10736.Cubic.superlevel_of_a_neg_of_discr_pos`,
  `Papers.arxiv_2601_10736.Cubic.superlevel_bridge_witness`,
  `Papers.arxiv_2601_10736.Cubic.superlevel_pinched_witness`,
  `Papers.arxiv_2601_10736.Cubic.superlevel_barrier_witness`:
  superlevel-set interval decompositions, topological bridge vs. pinched-oval vs. compact barrier
  structure for `P.a < 0`, and concrete non-vacuity witnesses.

## Source correspondence

Formalizes Section 3.1 (lines 457–526, Eqs. (19)–(21), , and Remark 3.1)
of Johannes Hagel, *Algebraic Detection of Tube Rupture via a Cubic Discriminant Criterion*,
`arXiv:2601.10736v1`:

- Remark 3.1, Eq. (21): `Papers.arxiv_2601_10736.Cubic.discr_eq_remark_formula`,
  `Papers.arxiv_2601_10736.Cubic.toPoly_discr_eq_discr`.
- Algebraic characterization of bridge windows and Eq. (20):
  `Papers.arxiv_2601_10736.Cubic.discr_lt_zero_iff_existsUnique_simple_root`,
  `Papers.arxiv_2601_10736.Cubic.discr_lt_zero_iff_existsUnique_root_and_discr_ne_zero`,
  `Papers.arxiv_2601_10736.Cubic.discr_lt_zero_iff_ncard_rootSet_eq_one_and_discr_ne_zero`,
  `Papers.arxiv_2601_10736.Cubic.discr_lt_zero_iff_complex_conjugate_roots`,
  `Papers.arxiv_2601_10736.Cubic.discr_pos_iff_exists_three_strict_roots`,
  `Papers.arxiv_2601_10736.Cubic.discr_pos_iff_ncard_rootSet_eq_three`,
  `Papers.arxiv_2601_10736.Cubic.discr_eq_zero_and_covariant_eq_zero_iff_triple_root`,
  `Papers.arxiv_2601_10736.Cubic.discr_eq_zero_and_covariant_ne_zero_iff_double_and_simple_root`,
  `Papers.arxiv_2601_10736.Cubic.existsUnique_real_root_iff_discr_lt_zero_or_triple`,
  `Papers.arxiv_2601_10736.Cubic.ncard_rootSet_eq_one_iff_discr_lt_zero_or_triple`.
- Superlevel-set topology of `{z : ℝ | 0 ≤ P.toPoly.eval z}` for `P.a < 0` (Section 3.1,
  lines 460–526):
  `Papers.arxiv_2601_10736.Cubic.superlevel_eq_Iic_of_a_neg_of_existsUnique_root`,
  `Papers.arxiv_2601_10736.Cubic.superlevel_of_a_neg_of_discr_lt_zero`,
  `Papers.arxiv_2601_10736.Cubic.superlevel_of_a_neg_of_double_and_simple_root`,
  `Papers.arxiv_2601_10736.Cubic.superlevel_of_a_neg_of_discr_pos`,
  `Papers.arxiv_2601_10736.Cubic.superlevel_bridge_witness`,
  `Papers.arxiv_2601_10736.Cubic.superlevel_pinched_witness`,
  `Papers.arxiv_2601_10736.Cubic.superlevel_barrier_witness`.

## Source notes

In `arXiv:2601.10736v1`, Section 3.1 defines a bridge window as a time `t` at which the cubic
equation `Disc(z, t) = 0` possesses *exactly one real root*, and in Eq. (20) equates this
condition to `Δ_z[Disc(z, t)] < 0`. However, in the
triple-root boundary case `P.discr = 0 ∧ P.b ^ 2 - 3 * P.a * P.c = 0` (witnessed by
`Papers.arxiv_2601_10736.Cubic.triple_root_unique_real_root_not_discr_lt_zero`), a real cubic with
`P.a ≠ 0` possesses a unique real root (and for `P.a < 0` still yields the unbounded half-line
superlevel set `Set.Iic r` by
`Papers.arxiv_2601_10736.Cubic.superlevel_eq_Iic_of_a_neg_of_existsUnique_root`) while its
discriminant vanishes (`P.discr = 0`, so `¬ P.discr < 0`). The sharp condition for a unique real
root is `P.discr < 0 ∨ (P.discr = 0 ∧ P.b ^ 2 - 3 * P.a * P.c = 0)`
(`Papers.arxiv_2601_10736.Cubic.existsUnique_real_root_iff_discr_lt_zero_or_triple`), while
`P.discr < 0` is equivalent to having a unique *simple* real root
(`Papers.arxiv_2601_10736.Cubic.discr_lt_zero_iff_existsUnique_simple_root`), or equivalently a
unique real root with `P.discr ≠ 0`
(`Papers.arxiv_2601_10736.Cubic.discr_lt_zero_iff_existsUnique_root_and_discr_ne_zero`).
-/

public section

namespace Papers.arxiv_2601_10736.Cubic

open Polynomial _root_.Cubic

section DiscriminantFormula

/-- Explicit expanded polynomial formula for the cubic discriminant `Cubic.discr`. -/
theorem discr_eq_remark_formula {R : Type*} [CommRing R] (P : Cubic R) :
    P.discr = 18 * P.a * P.b * P.c * P.d - 4 * P.b ^ 3 * P.d + P.b ^ 2 * P.c ^ 2 -
      4 * P.a * P.c ^ 3 - 27 * P.a ^ 2 * P.d ^ 2 := by
  rw [_root_.Cubic.discr]
  ring

/-- For any cubic `P : Cubic R` with `P.a ≠ 0`, the polynomial resultant-based discriminant
`P.toPoly.discr` agrees with `P.discr`. -/
theorem toPoly_discr_eq_discr {R : Type*} [CommRing R] {P : Cubic R} (ha : P.a ≠ 0) :
    P.toPoly.discr = P.discr := by
  rw [Polynomial.discr_of_degree_eq_three (degree_of_a_ne_zero ha), coeff_eq_a, coeff_eq_b,
    coeff_eq_c, coeff_eq_d, _root_.Cubic.discr]

end DiscriminantFormula

section RealFactorization

private lemma eval_toPoly {R : Type*} [CommRing R] (P : Cubic R) (x : R) :
    P.toPoly.eval x = P.a * x ^ 3 + P.b * x ^ 2 + P.c * x + P.d := by
  simp [toPoly]

/-- Every non-degenerate real cubic (`P.a ≠ 0`) has at least one real root. -/
theorem exists_real_root {P : Cubic ℝ} (ha : P.a ≠ 0) : ∃ r : ℝ, P.toPoly.IsRoot r :=
  IsRealClosed.exists_isRoot_of_odd_natDegree (by rw [natDegree_of_a_ne_zero ha]; exact by decide)

/-- Linear–quadratic factorization of `P.toPoly` at any real root `r`. -/
theorem toPoly_eq_X_sub_C_mul_quadratic_of_isRoot {P : Cubic ℝ} {r : ℝ}
    (hr : P.toPoly.IsRoot r) :
    P.toPoly = (X - C r) *
      (C P.a * X ^ 2 + C (P.b + P.a * r) * X + C (P.c + P.b * r + P.a * r ^ 2)) := by
  have hd : P.d = -(P.a * r ^ 3 + P.b * r ^ 2 + P.c * r) := by
    rw [IsRoot, eval_toPoly] at hr
    linarith
  rw [toPoly, hd]
  simp only [C_neg, C_add, C_mul, C_pow]
  ring

/-- Derivative of `P.toPoly` evaluated at a root `r`, expressed as the evaluation at `r` of the
quadratic cofactor from `Cubic.toPoly_eq_X_sub_C_mul_quadratic_of_isRoot`. -/
theorem eval_derivative_toPoly_of_isRoot {P : Cubic ℝ} {r : ℝ} (hr : P.toPoly.IsRoot r) :
    P.toPoly.derivative.eval r =
      P.a * r ^ 2 + (P.b + P.a * r) * r + (P.c + P.b * r + P.a * r ^ 2) := by
  rw [toPoly_eq_X_sub_C_mul_quadratic_of_isRoot hr]
  simp [derivative_mul]

/-- Fundamental discriminant factorization identity at a real root `r`:
`P.discr = (P'(r)) ^ 2 * discrim P.a (P.b + P.a * r) (P.c + P.b * r + P.a * r ^ 2)`. -/
theorem discr_eq_eval_derivative_sq_mul_discrim {P : Cubic ℝ} {r : ℝ} (hr : P.toPoly.IsRoot r) :
    P.discr = (P.toPoly.derivative.eval r) ^ 2 *
      discrim P.a (P.b + P.a * r) (P.c + P.b * r + P.a * r ^ 2) := by
  have hd : P.d = -(P.a * r ^ 3 + P.b * r ^ 2 + P.c * r) := by
    rw [IsRoot, eval_toPoly] at hr
    linarith
  rw [eval_derivative_toPoly_of_isRoot hr, _root_.Cubic.discr, discrim, hd]
  ring

end RealFactorization

section DiscriminantTrichotomy

private lemma quadratic_eval_ne_zero_of_discrim_neg {a b c : ℝ} (hd : discrim a b c < 0) (x : ℝ) :
    (C a * X ^ 2 + C b * X + C c).eval x ≠ 0 := by
  have hsq : ∀ s : ℝ, discrim a b c ≠ s ^ 2 := fun s hs ↦
    hd.not_ge (hs ▸ sq_nonneg s)
  simpa only [eval_add, eval_mul, eval_pow, eval_C, eval_X, sq] using
    quadratic_ne_zero_of_discrim_ne_sq hsq x

private lemma discrim_lt_zero_of_quadratic_no_roots {a b c : ℝ} (ha : a ≠ 0)
    (hno : ∀ x : ℝ, a * x ^ 2 + b * x + c ≠ 0) : discrim a b c < 0 := by
  by_contra! hge
  obtain ⟨s, hs⟩ := IsRealClosed.nonneg_iff_isSquare.mp hge
  obtain ⟨x, hx⟩ := exists_quadratic_eq_zero ha ⟨s, hs⟩
  exact hno x (by linear_combination hx)

private lemma ncard_rootSet_eq_one_iff_existsUnique {P : Cubic ℝ} :
    {r : ℝ | P.toPoly.IsRoot r}.ncard = 1 ↔ ∃! r : ℝ, P.toPoly.IsRoot r := by
  rw [Set.ncard_eq_one]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r, ?_, ?_⟩
    · have : r ∈ {x : ℝ | P.toPoly.IsRoot x} := hr ▸ Set.mem_singleton r
      exact this
    · intro z hz
      have : z ∈ ({r} : Set ℝ) := hr ▸ hz
      exact Set.mem_singleton_iff.mp this
  · rintro ⟨r, hr, huniq⟩
    refine ⟨r, ?_⟩
    ext z
    exact ⟨fun hz ↦ Set.mem_singleton_iff.mpr (huniq z hz),
      fun hz ↦ by rw [Set.mem_singleton_iff.mp hz]; exact hr⟩

private lemma roots_C_mul_prod_three {K : Type*} [Field K] {a : K} (ha : a ≠ 0) (x y z : K) :
    (C a * (X - C x) * (X - C y) * (X - C z)).roots = {x, y, z} := by
  have hxy : (X - C x) * (X - C y) ≠ 0 :=
    mul_ne_zero (X_sub_C_ne_zero x) (X_sub_C_ne_zero y)
  have hxyz : (X - C x) * (X - C y) * (X - C z) ≠ 0 :=
    mul_ne_zero hxy (X_sub_C_ne_zero z)
  have hassoc : C a * (X - C x) * (X - C y) * (X - C z) =
      C a * ((X - C x) * (X - C y) * (X - C z)) := by ring
  rw [hassoc, roots_C_mul _ ha, roots_mul hxyz, roots_mul hxy,
    roots_X_sub_C, roots_X_sub_C, roots_X_sub_C]
  rfl

private lemma exists_sorted_three_of_ne (x y z : ℝ) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ r₁ r₂ r₃ : ℝ, r₁ < r₂ ∧ r₂ < r₃ ∧
      (X - C x) * (X - C y) * (X - C z) = (X - C r₁) * (X - C r₂) * (X - C r₃) := by
  rcases lt_or_gt_of_ne hxy with hxy' | hxy' <;>
    rcases lt_or_gt_of_ne hxz with hxz' | hxz' <;>
    rcases lt_or_gt_of_ne hyz with hyz' | hyz'
  · exact ⟨x, y, z, hxy', hyz', rfl⟩
  · exact ⟨x, z, y, hxz', hyz', by ring⟩
  · exfalso; linarith
  · exact ⟨z, x, y, hxz', hxy', by ring⟩
  · exact ⟨y, x, z, hxy', hxz', by ring⟩
  · exfalso; linarith
  · exact ⟨y, z, x, hyz', hxz', by ring⟩
  · exact ⟨z, y, x, hyz', hxy', by ring⟩

private lemma monic_rescaling_discr_eq_zero_iff {P : Cubic ℝ} (ha : P.a ≠ 0) :
    (⟨1, P.b / P.a, P.c / P.a, P.d / P.a⟩ : Cubic ℝ).discr = 0 ↔ P.discr = 0 := by
  have hmul : (⟨1, P.b / P.a, P.c / P.a, P.d / P.a⟩ : Cubic ℝ).discr * P.a ^ 4 = P.discr := by
    rw [_root_.Cubic.discr, _root_.Cubic.discr]
    field_simp [ha]
  rw [← hmul, mul_eq_zero, or_iff_left (pow_ne_zero 4 ha)]

private lemma monic_rescaling_covariant_eq_iff {P : Cubic ℝ} (ha : P.a ≠ 0) :
    (P.b / P.a) ^ 2 = 3 * (P.c / P.a) ↔ P.b ^ 2 - 3 * P.a * P.c = 0 := by
  have hmul : P.a ^ 2 * ((P.b / P.a) ^ 2 - 3 * (P.c / P.a)) = P.b ^ 2 - 3 * P.a * P.c := by
    field_simp [ha]
  rw [← sub_eq_zero, ← hmul, mul_eq_zero, or_iff_right (pow_ne_zero 2 ha)]

private lemma toPoly_eq_C_mul_monic_rescaling {P : Cubic ℝ} (ha : P.a ≠ 0) :
    P.toPoly =
      C P.a * (X ^ 3 + C (P.b / P.a) * X ^ 2 + C (P.c / P.a) * X + C (P.d / P.a)) := by
  rw [toPoly]
  simp only [mul_add, ← mul_assoc, ← C_mul, mul_div_cancel₀ _ ha]

/-- **Bridge Criterion (negative discriminant, simple-root form)**: a non-degenerate real cubic
`P : Cubic ℝ` (`P.a ≠ 0`) has `P.discr < 0` if and only if it has a unique real root and every
real root is simple (`P.toPoly.derivative.eval r ≠ 0`). -/
theorem discr_lt_zero_iff_existsUnique_simple_root {P : Cubic ℝ} (ha : P.a ≠ 0) :
    P.discr < 0 ↔
      (∃! r : ℝ, P.toPoly.IsRoot r) ∧
        ∀ r : ℝ, P.toPoly.IsRoot r → P.toPoly.derivative.eval r ≠ 0 := by
  constructor
  · intro hd
    obtain ⟨r, hr⟩ := exists_real_root ha
    have hmul := discr_eq_eval_derivative_sq_mul_discrim hr
    have hder : P.toPoly.derivative.eval r ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero, zero_mul] at hmul
      linarith
    have hqd : discrim P.a (P.b + P.a * r) (P.c + P.b * r + P.a * r ^ 2) < 0 := by
      nlinarith [sq_pos_of_ne_zero hder]
    have huniq : ∀ z : ℝ, P.toPoly.IsRoot z → z = r := by
      intro z hz
      rw [IsRoot, toPoly_eq_X_sub_C_mul_quadratic_of_isRoot hr, eval_mul, eval_sub, eval_X,
        eval_C, mul_eq_zero] at hz
      rcases hz with hzr | hqz
      · linarith
      · exact absurd hqz (quadratic_eval_ne_zero_of_discrim_neg hqd z)
    refine ⟨⟨r, hr, huniq⟩, fun z hz ↦ ?_⟩
    rwa [huniq z hz]
  · rintro ⟨⟨r, hr, huniq⟩, hsimple⟩
    have hder : P.toPoly.derivative.eval r ≠ 0 := hsimple r hr
    have hno : ∀ x : ℝ,
        P.a * x ^ 2 + (P.b + P.a * r) * x + (P.c + P.b * r + P.a * r ^ 2) ≠ 0 := by
      intro x hx
      have hxroot : P.toPoly.IsRoot x := by
        rw [IsRoot, toPoly_eq_X_sub_C_mul_quadratic_of_isRoot hr, eval_mul]
        simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
        rw [hx, mul_zero]
      have hxr : x = r := huniq x hxroot
      subst hxr
      rw [← eval_derivative_toPoly_of_isRoot hr] at hx
      exact hder hx
    have hqd : discrim P.a (P.b + P.a * r) (P.c + P.b * r + P.a * r ^ 2) < 0 :=
      discrim_lt_zero_of_quadratic_no_roots ha hno
    rw [discr_eq_eval_derivative_sq_mul_discrim hr]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hder) hqd

/-- **Bridge Criterion (nonzero-discriminant form)**: `P.discr < 0` if and only if
`P.toPoly` has a unique real root and `P.discr ≠ 0`. -/
theorem discr_lt_zero_iff_existsUnique_root_and_discr_ne_zero {P : Cubic ℝ} (ha : P.a ≠ 0) :
    P.discr < 0 ↔ (∃! r : ℝ, P.toPoly.IsRoot r) ∧ P.discr ≠ 0 := by
  constructor
  · intro hd
    exact ⟨(discr_lt_zero_iff_existsUnique_simple_root ha).mp hd |>.1, hd.ne⟩
  · rintro ⟨⟨r, hr, huniq⟩, hne⟩
    have hmul := discr_eq_eval_derivative_sq_mul_discrim hr
    have hder : P.toPoly.derivative.eval r ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero, zero_mul] at hmul
      exact hne hmul
    refine (discr_lt_zero_iff_existsUnique_simple_root ha).mpr ⟨⟨r, hr, huniq⟩, fun z hz ↦ ?_⟩
    rwa [huniq z hz]

/-- **Bridge Criterion (`Set.ncard` form)**: `P.discr < 0` if and only if the real root set of
`P.toPoly` has cardinality `1` and `P.discr ≠ 0`. -/
theorem discr_lt_zero_iff_ncard_rootSet_eq_one_and_discr_ne_zero {P : Cubic ℝ} (ha : P.a ≠ 0) :
    P.discr < 0 ↔ {r : ℝ | P.toPoly.IsRoot r}.ncard = 1 ∧ P.discr ≠ 0 := by
  rw [discr_lt_zero_iff_existsUnique_root_and_discr_ne_zero ha,
    ncard_rootSet_eq_one_iff_existsUnique]

/-- **Complex-root characterization of `P.discr < 0`**: `P.discr < 0` if and only if over `ℂ` the
cubic has one real root `r` and a pair of non-real complex conjugate roots `w` and
`starRingEnd ℂ w`. -/
theorem discr_lt_zero_iff_complex_conjugate_roots {P : Cubic ℝ} (ha : P.a ≠ 0) :
    P.discr < 0 ↔ ∃ (r : ℝ) (w : ℂ), w.im ≠ 0 ∧
      (P.map (algebraMap ℝ ℂ)).roots = {↑r, w, starRingEnd ℂ w} := by
  constructor
  · intro hd
    obtain ⟨r, hr⟩ := exists_real_root ha
    set b' : ℝ := P.b + P.a * r
    set c' : ℝ := P.c + P.b * r + P.a * r ^ 2
    have hmul := discr_eq_eval_derivative_sq_mul_discrim hr
    have hqd : discrim P.a b' c' < 0 := by
      nlinarith [sq_nonneg (P.toPoly.derivative.eval r)]
    set s : ℝ := Real.sqrt (-discrim P.a b' c')
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (neg_pos.mpr hqd)
    have hs_sq : s ^ 2 = 4 * P.a * c' - b' ^ 2 := by
      have hsq : s ^ 2 = -discrim P.a b' c' := Real.sq_sqrt (neg_pos.mpr hqd).le
      rw [hsq, discrim]
      ring
    let w : ℂ := ((-b' : ℂ) + (s : ℂ) * Complex.I) / (2 * (P.a : ℂ))
    have hw_im : w.im ≠ 0 := by
      have him : w.im = s / (2 * P.a) := by
        simp [w, Complex.div_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im]
        field_simp [ha]
      rw [him]
      exact div_ne_zero hs_pos.ne' (mul_ne_zero two_ne_zero ha)
    have hconj : starRingEnd ℂ w = ((-b' : ℂ) - (s : ℂ) * Complex.I) / (2 * (P.a : ℂ)) := by
      simp [w, map_div₀, map_add, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      ring
    have haC : (P.a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
    have hsum : w + starRingEnd ℂ w = -(b' : ℂ) / (P.a : ℂ) := by
      dsimp only [w]
      rw [hconj]
      field_simp [haC]
      ring
    have hprod : w * starRingEnd ℂ w = (c' : ℂ) / (P.a : ℂ) := by
      dsimp only [w]
      rw [hconj]
      have hsC : (s : ℂ) ^ 2 = 4 * (P.a : ℂ) * (c' : ℂ) - (b' : ℂ) ^ 2 := by
        exact_mod_cast hs_sq
      field_simp [haC]
      have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
      calc
        (-(b' : ℂ) + (s : ℂ) * Complex.I) * (-(b' : ℂ) - (s : ℂ) * Complex.I)
            = (b' : ℂ) ^ 2 - (s : ℂ) ^ 2 * Complex.I ^ 2 := by ring
        _ = (b' : ℂ) ^ 2 + (s : ℂ) ^ 2 := by rw [hI2]; ring
        _ = 4 * (P.a : ℂ) * (c' : ℂ) := by rw [hsC]; ring
        _ = 2 ^ 2 * (P.a : ℂ) * (c' : ℂ) := by norm_num
    have hquadC : C (P.a : ℂ) * X ^ 2 + C (b' : ℂ) * X + C (c' : ℂ) =
        C (P.a : ℂ) * ((X - C w) * (X - C (starRingEnd ℂ w))) := by
      have h1 : (P.a : ℂ) * (w + starRingEnd ℂ w) = -(b' : ℂ) := by
        rw [hsum]
        field_simp [haC]
      have h2 : (P.a : ℂ) * (w * starRingEnd ℂ w) = (c' : ℂ) := by
        rw [hprod]
        field_simp [haC]
      calc
        C (P.a : ℂ) * X ^ 2 + C (b' : ℂ) * X + C (c' : ℂ)
            = C (P.a : ℂ) * X ^ 2 - C (-(b' : ℂ)) * X + C (c' : ℂ) := by
              rw [C_neg]; ring
        _ = C (P.a : ℂ) * X ^ 2 - C ((P.a : ℂ) * (w + starRingEnd ℂ w)) * X +
              C ((P.a : ℂ) * (w * starRingEnd ℂ w)) := by
              rw [h1, h2]
        _ = C (P.a : ℂ) * ((X - C w) * (X - C (starRingEnd ℂ w))) := by
              simp only [C_add, C_mul]
              ring
    have hmap : (P.map (algebraMap ℝ ℂ)).toPoly =
        C (P.a : ℂ) * (X - C (r : ℂ)) * (X - C w) * (X - C (starRingEnd ℂ w)) := by
      rw [map_toPoly, toPoly_eq_X_sub_C_mul_quadratic_of_isRoot hr]
      simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
        map_X, map_C, Complex.coe_algebraMap]
      rw [hquadC]
      ring
    refine ⟨r, w, hw_im, ?_⟩
    rw [Cubic.roots, hmap, roots_C_mul_prod_three haC]
  · rintro ⟨r, w, hw_im, hroots⟩
    have hdiscr := discr_eq_prod_three_roots (φ := algebraMap ℝ ℂ) ha hroots
    simp only [Complex.coe_algebraMap] at hdiscr
    have him : w.im ≠ 0 := hw_im
    have hreal_factor : ((r : ℂ) - w) * ((r : ℂ) - starRingEnd ℂ w) =
        (((r - w.re) ^ 2 + w.im ^ 2 : ℝ) : ℂ) := by
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.conj_re,
          Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      · simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re,
          Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
    have himag_factor : w - starRingEnd ℂ w = ((2 * w.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext
      · simp [Complex.sub_re, Complex.conj_re]
      · simp [Complex.sub_im, Complex.conj_im]
        ring
    have hcast : ((P.discr : ℝ) : ℂ) =
        ((-(P.a ^ 2 * ((r - w.re) ^ 2 + w.im ^ 2) * (2 * w.im)) ^ 2 : ℝ) : ℂ) := by
      calc
        ((P.discr : ℝ) : ℂ)
            = ((P.a : ℂ) * (P.a : ℂ) * (((r : ℂ) - w) * ((r : ℂ) - starRingEnd ℂ w)) *
                (w - starRingEnd ℂ w)) ^ 2 := by
              rw [hdiscr]; ring
        _ = (((P.a ^ 2 * ((r - w.re) ^ 2 + w.im ^ 2) * (2 * w.im)) : ℝ) : ℂ) ^ 2 *
              Complex.I ^ 2 := by
              rw [hreal_factor, himag_factor]
              push_cast
              ring
        _ = ((-(P.a ^ 2 * ((r - w.re) ^ 2 + w.im ^ 2) * (2 * w.im)) ^ 2 : ℝ) : ℂ) := by
              rw [Complex.I_sq]
              push_cast
              ring
    have hEq : P.discr = -(P.a ^ 2 * ((r - w.re) ^ 2 + w.im ^ 2) * (2 * w.im)) ^ 2 :=
      Complex.ofReal_injective hcast
    have hpos_sum : 0 < (r - w.re) ^ 2 + w.im ^ 2 := by positivity
    have hne : P.a ^ 2 * ((r - w.re) ^ 2 + w.im ^ 2) * (2 * w.im) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha) hpos_sum.ne') (mul_ne_zero two_ne_zero him)
    rw [hEq]
    exact neg_lt_zero.mpr (sq_pos_of_ne_zero hne)

/-- **Closed-barrier characterization (`0 < P.discr`)**: a non-degenerate real cubic has strictly
positive discriminant if and only if it splits over `ℝ` into three strictly ordered real roots
`r₁ < r₂ < r₃`. -/
theorem discr_pos_iff_exists_three_strict_roots {P : Cubic ℝ} (ha : P.a ≠ 0) :
    0 < P.discr ↔ ∃ r₁ r₂ r₃ : ℝ, r₁ < r₂ ∧ r₂ < r₃ ∧
      P.toPoly = C P.a * (X - C r₁) * (X - C r₂) * (X - C r₃) := by
  constructor
  · intro hd
    obtain ⟨r, hr⟩ := exists_real_root ha
    set b' : ℝ := P.b + P.a * r
    set c' : ℝ := P.c + P.b * r + P.a * r ^ 2
    have hmul := discr_eq_eval_derivative_sq_mul_discrim hr
    have hder : P.toPoly.derivative.eval r ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero, zero_mul] at hmul
      linarith
    have hqd : 0 < discrim P.a b' c' := by
      nlinarith [sq_pos_of_ne_zero hder]
    set s : ℝ := Real.sqrt (discrim P.a b' c')
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hqd
    have hs_sq : s ^ 2 = b' ^ 2 - 4 * P.a * c' := by
      rw [Real.sq_sqrt hqd.le, discrim]
    let u : ℝ := (-b' - s) / (2 * P.a)
    let v : ℝ := (-b' + s) / (2 * P.a)
    have huv : u ≠ v := by
      intro h
      have h2a : 2 * P.a ≠ 0 := mul_ne_zero two_ne_zero ha
      have : -b' - s = -b' + s := by
        have := congrArg (· * (2 * P.a)) h
        simpa [u, v, div_mul_cancel₀ _ h2a] using this
      linarith
    have hquad_fac : C P.a * X ^ 2 + C b' * X + C c' = C P.a * ((X - C u) * (X - C v)) := by
      have hsum : P.a * (u + v) = -b' := by
        dsimp only [u, v]
        field_simp [ha]
        ring
      have hprod : P.a * (u * v) = c' := by
        dsimp only [u, v]
        field_simp [ha]
        linear_combination -hs_sq
      calc
        C P.a * X ^ 2 + C b' * X + C c'
            = C P.a * (X * X) - C (-b') * X + C c' := by
              rw [C_neg]; ring
        _ = C P.a * (X * X) - C (P.a * (u + v)) * X + C (P.a * (u * v)) := by
              rw [hsum, hprod]
        _ = C P.a * ((X - C u) * (X - C v)) := by
              simp only [C_add, C_mul]
              ring
    have hru : r ≠ u := by
      intro h
      have hu0 : P.a * u ^ 2 + b' * u + c' = 0 := by
        have := congrArg (eval u) hquad_fac
        simpa [eval_add, eval_mul, eval_pow, eval_sub, eval_C, eval_X, sub_self, zero_mul,
          mul_zero] using this
      rw [← h] at hu0
      have h0 : P.toPoly.derivative.eval r = 0 := by
        rw [eval_derivative_toPoly_of_isRoot hr]
        exact hu0
      exact hder h0
    have hrv : r ≠ v := by
      intro h
      have hv0 : P.a * v ^ 2 + b' * v + c' = 0 := by
        have := congrArg (eval v) hquad_fac
        simpa [eval_add, eval_mul, eval_pow, eval_sub, eval_C, eval_X, sub_self, mul_zero]
          using this
      rw [← h] at hv0
      have h0 : P.toPoly.derivative.eval r = 0 := by
        rw [eval_derivative_toPoly_of_isRoot hr]
        exact hv0
      exact hder h0
    obtain ⟨r₁, r₂, r₃, h12, h23, hperm⟩ := exists_sorted_three_of_ne r u v hru hrv huv
    refine ⟨r₁, r₂, r₃, h12, h23, ?_⟩
    rw [toPoly_eq_X_sub_C_mul_quadratic_of_isRoot hr, hquad_fac]
    calc
      (X - C r) * (C P.a * ((X - C u) * (X - C v)))
          = C P.a * ((X - C r) * (X - C u) * (X - C v)) := by ring
      _ = C P.a * (X - C r₁) * (X - C r₂) * (X - C r₃) := by
          rw [hperm]; ring
  · rintro ⟨r₁, r₂, r₃, h12, h23, hfac⟩
    have hP : P = ⟨P.a, P.a * -(r₁ + r₂ + r₃), P.a * (r₁ * r₂ + r₁ * r₃ + r₂ * r₃),
        P.a * -(r₁ * r₂ * r₃)⟩ :=
      (toPoly_injective P _).mp (hfac.trans C_mul_prod_X_sub_C_eq)
    have hdiscr : P.discr = (P.a * P.a * (r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃)) ^ 2 := by
      rw [hP, _root_.Cubic.discr]
      ring
    have hne : P.a * P.a * (r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha ha) (sub_ne_zero.mpr h12.ne))
        (sub_ne_zero.mpr (h12.trans h23).ne)) (sub_ne_zero.mpr h23.ne)
    rw [hdiscr]
    exact sq_pos_of_ne_zero hne

/-- **Closed-barrier characterization (`Set.ncard` form)**: `0 < P.discr` if and only if the real
root set of `P.toPoly` has cardinality `3`. -/
theorem discr_pos_iff_ncard_rootSet_eq_three {P : Cubic ℝ} (ha : P.a ≠ 0) :
    0 < P.discr ↔ {r : ℝ | P.toPoly.IsRoot r}.ncard = 3 := by
  constructor
  · intro hd
    obtain ⟨r₁, r₂, r₃, h12, h23, hfac⟩ := (discr_pos_iff_exists_three_strict_roots ha).mp hd
    have hset : {r : ℝ | P.toPoly.IsRoot r} = {r₁, r₂, r₃} := by
      ext x
      rw [Set.mem_ofPred_eq, IsRoot, hfac]
      simp [mul_eq_zero, sub_eq_zero, ha, or_assoc]
    rw [hset]
    exact Set.ncard_eq_three.mpr ⟨r₁, r₂, r₃, h12.ne, (h12.trans h23).ne, h23.ne, rfl⟩
  · intro hcard
    obtain ⟨r₁, r₂, r₃, h12, h13, h23, hset⟩ := Set.ncard_eq_three.mp hcard
    have hP0 : P.toPoly ≠ 0 := ne_zero_of_a_ne_zero ha
    have mem_r (x : ℝ) (hx : x ∈ ({r₁, r₂, r₃} : Set ℝ)) : x ∈ P.toPoly.roots := by
      have hx' : x ∈ {r : ℝ | P.toPoly.IsRoot r} := hset ▸ hx
      exact (mem_roots hP0).mpr hx'
    have hnodup : ({r₁, r₂, r₃} : Multiset ℝ).Nodup := by
      simp [h12, h13, h23]
    have hle : ({r₁, r₂, r₃} : Multiset ℝ) ≤ P.toPoly.roots := by
      refine (Multiset.le_iff_subset hnodup).mpr fun x hx ↦ ?_
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with h | h | h
      · rw [h]; exact mem_r r₁ (Set.mem_insert r₁ _)
      · rw [h]; exact mem_r r₂ (Set.mem_insert_of_mem r₁ (Set.mem_insert r₂ _))
      · rw [h]; exact mem_r r₃
          (Set.mem_insert_of_mem r₁ (Set.mem_insert_of_mem r₂ (Set.mem_singleton r₃)))
    have hcard_le : P.toPoly.roots.card ≤ ({r₁, r₂, r₃} : Multiset ℝ).card := by
      calc
        P.toPoly.roots.card ≤ P.toPoly.natDegree := card_roots' P.toPoly
        _ = 3 := natDegree_of_a_ne_zero ha
        _ = ({r₁, r₂, r₃} : Multiset ℝ).card := by simp
    have hroots : (map (RingHom.id ℝ) P).roots = {r₁, r₂, r₃} := by
      have heq := Multiset.eq_of_le_of_card_le hle hcard_le
      rw [Cubic.roots, Cubic.map_toPoly, Polynomial.map_id]
      exact heq.symm
    have hdiscr := discr_eq_prod_three_roots (φ := RingHom.id ℝ) ha hroots
    simp only [RingHom.id_apply] at hdiscr
    have hne : P.a * P.a * (r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha ha) (sub_ne_zero.mpr h12))
        (sub_ne_zero.mpr h13)) (sub_ne_zero.mpr h23)
    rw [hdiscr]
    exact sq_pos_of_ne_zero hne

/-- **Triple-root boundary characterization**: a non-degenerate real cubic has `P.discr = 0` and
vanishing quadratic covariant `P.b ^ 2 - 3 * P.a * P.c = 0` if and only if it is
`C P.a * (X - C r) ^ 3` for some real root `r`. -/
theorem discr_eq_zero_and_covariant_eq_zero_iff_triple_root {P : Cubic ℝ} (ha : P.a ≠ 0) :
    P.discr = 0 ∧ P.b ^ 2 - 3 * P.a * P.c = 0 ↔
      ∃ r : ℝ, P.toPoly = C P.a * (X - C r) ^ 3 := by
  rw [← monic_rescaling_discr_eq_zero_iff ha, ← monic_rescaling_covariant_eq_iff ha,
    ← TauCeti.Polynomial.exists_cubic_eq_X_sub_C_pow_three_iff_discr_eq_zero_and_b_sq_eq_three_c]
  refine exists_congr fun r ↦ ?_
  rw [toPoly_eq_C_mul_monic_rescaling ha]
  exact ⟨fun h ↦ by rw [h], fun h ↦ mul_left_cancel₀ (C_ne_zero.mpr ha) h⟩

/-- **Double-and-simple-root characterization**: a non-degenerate real cubic has `P.discr = 0` and
nonvanishing quadratic covariant `P.b ^ 2 - 3 * P.a * P.c ≠ 0` if and only if it factors as
`C P.a * (X - C ρ) ^ 2 * (X - C σ)` with `ρ ≠ σ`. -/
theorem discr_eq_zero_and_covariant_ne_zero_iff_double_and_simple_root {P : Cubic ℝ}
    (ha : P.a ≠ 0) :
    P.discr = 0 ∧ P.b ^ 2 - 3 * P.a * P.c ≠ 0 ↔
      ∃ ρ σ : ℝ, ρ ≠ σ ∧ P.toPoly = C P.a * (X - C ρ) ^ 2 * (X - C σ) := by
  rw [← monic_rescaling_discr_eq_zero_iff ha, ne_eq, ← monic_rescaling_covariant_eq_iff ha,
    ← ne_eq, ← TauCeti.Polynomial.exists_cubic_eq_X_sub_C_sq_mul_X_sub_C_iff]
  refine exists_congr fun ρ ↦ exists_congr fun σ ↦ and_congr_right fun _ ↦ ?_
  rw [toPoly_eq_C_mul_monic_rescaling ha, mul_assoc (C P.a)]
  exact ⟨fun h ↦ by rw [h], fun h ↦ mul_left_cancel₀ (C_ne_zero.mpr ha) h⟩

/-- **Sharp unique-real-root criterion**: a non-degenerate real cubic (`P.a ≠ 0`) has a unique
real root if and only if either `P.discr < 0` or the cubic has a triple real root
(`P.discr = 0 ∧ P.b ^ 2 - 3 * P.a * P.c = 0`). -/
theorem existsUnique_real_root_iff_discr_lt_zero_or_triple {P : Cubic ℝ} (ha : P.a ≠ 0) :
    (∃! r : ℝ, P.toPoly.IsRoot r) ↔
      P.discr < 0 ∨ (P.discr = 0 ∧ P.b ^ 2 - 3 * P.a * P.c = 0) := by
  rcases lt_trichotomy P.discr 0 with hd | hd | hd
  · exact iff_of_true ((discr_lt_zero_iff_existsUnique_simple_root ha).mp hd).1 (Or.inl hd)
  · by_cases hcov : P.b ^ 2 - 3 * P.a * P.c = 0
    · obtain ⟨r, hr⟩ := (discr_eq_zero_and_covariant_eq_zero_iff_triple_root ha).mp ⟨hd, hcov⟩
      have huniq : ∃! x : ℝ, P.toPoly.IsRoot x := by
        refine ⟨r, ?_, ?_⟩
        · simp [IsRoot, hr]
        · intro z hz
          rw [IsRoot, hr, eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_C,
            mul_eq_zero] at hz
          rcases hz with ha0 | hpow
          · exact absurd ha0 ha
          · exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hpow)
      exact iff_of_true huniq (Or.inr ⟨hd, hcov⟩)
    · obtain ⟨ρ, σ, hne, hfac⟩ :=
        (discr_eq_zero_and_covariant_ne_zero_iff_double_and_simple_root ha).mp ⟨hd, hcov⟩
      have hnot : ¬ ∃! x : ℝ, P.toPoly.IsRoot x := by
        rintro ⟨x, -, hx⟩
        have hρ : P.toPoly.IsRoot ρ := by simp [IsRoot, hfac]
        have hσ : P.toPoly.IsRoot σ := by simp [IsRoot, hfac]
        exact hne ((hx ρ hρ).trans (hx σ hσ).symm)
      exact iff_of_false hnot (by simp [hd, hcov])
  · have hnot : ¬ ∃! x : ℝ, P.toPoly.IsRoot x := by
      rintro ⟨x, -, hx⟩
      obtain ⟨r₁, r₂, r₃, h12, -, hfac⟩ := (discr_pos_iff_exists_three_strict_roots ha).mp hd
      have hr₁ : P.toPoly.IsRoot r₁ := by simp [IsRoot, hfac]
      have hr₂ : P.toPoly.IsRoot r₂ := by simp [IsRoot, hfac]
      exact h12.ne ((hx r₁ hr₁).trans (hx r₂ hr₂).symm)
    exact iff_of_false hnot (by simp [hd.not_gt, hd.ne'])

/-- **`Set.ncard` companion to `Cubic.existsUnique_real_root_iff_discr_lt_zero_or_triple`**:
`{r : ℝ | P.toPoly.IsRoot r}.ncard = 1` if and only if `P.discr < 0` or `P` has a triple root. -/
theorem ncard_rootSet_eq_one_iff_discr_lt_zero_or_triple {P : Cubic ℝ} (ha : P.a ≠ 0) :
    {r : ℝ | P.toPoly.IsRoot r}.ncard = 1 ↔
      P.discr < 0 ∨ (P.discr = 0 ∧ P.b ^ 2 - 3 * P.a * P.c = 0) :=
  ncard_rootSet_eq_one_iff_existsUnique.trans
    (existsUnique_real_root_iff_discr_lt_zero_or_triple ha)

/-- Explicit algebraic witness showing that the triple-root boundary family
`⟨a, -3 * a * r, 3 * a * r ^ 2, -a * r ^ 3⟩` (`a ≠ 0`) has a unique real root `r`, yet
satisfies `P.discr = 0` and therefore `¬ P.discr < 0`. -/
theorem triple_root_unique_real_root_not_discr_lt_zero {a : ℝ} (ha : a ≠ 0) (r : ℝ) :
    (∃! x : ℝ, (⟨a, -3 * a * r, 3 * a * r ^ 2, -a * r ^ 3⟩ : Cubic ℝ).toPoly.IsRoot x) ∧
      (⟨a, -3 * a * r, 3 * a * r ^ 2, -a * r ^ 3⟩ : Cubic ℝ).discr = 0 ∧
      ¬ (⟨a, -3 * a * r, 3 * a * r ^ 2, -a * r ^ 3⟩ : Cubic ℝ).discr < 0 := by
  have hdiscr : (⟨a, -3 * a * r, 3 * a * r ^ 2, -a * r ^ 3⟩ : Cubic ℝ).discr = 0 := by
    rw [_root_.Cubic.discr]
    ring
  have hcov : (-3 * a * r) ^ 2 - 3 * a * (3 * a * r ^ 2) = 0 := by ring
  have huniq : ∃! x : ℝ,
      (⟨a, -3 * a * r, 3 * a * r ^ 2, -a * r ^ 3⟩ : Cubic ℝ).toPoly.IsRoot x :=
    (existsUnique_real_root_iff_discr_lt_zero_or_triple ha).mpr (Or.inr ⟨hdiscr, hcov⟩)
  exact ⟨huniq, hdiscr, by rw [hdiscr]; exact lt_irrefl 0⟩

end DiscriminantTrichotomy

section SuperlevelTopology

/-- For a real cubic with negative leading coefficient (`P.a < 0`) and a unique real root `r`,
the superlevel set `{z | 0 ≤ P(z)}` is the unbounded half-line `Set.Iic r`, the strict
superlevel set `{z | 0 < P(z)}` is `Set.Iio r`, and `{z | P(z) < 0}` is `Set.Ioi r`. -/
theorem superlevel_eq_Iic_of_a_neg_of_existsUnique_root {P : Cubic ℝ} (ha : P.a < 0)
    {r : ℝ} (hr : P.toPoly.IsRoot r) (huniq : ∀ z : ℝ, P.toPoly.IsRoot z → z = r) :
    {z : ℝ | 0 ≤ P.toPoly.eval z} = Set.Iic r ∧
      {z : ℝ | 0 < P.toPoly.eval z} = Set.Iio r ∧
      {z : ℝ | P.toPoly.eval z < 0} = Set.Ioi r := by
  set b' : ℝ := P.b + P.a * r
  set c' : ℝ := P.c + P.b * r + P.a * r ^ 2
  have hquad_neg : ∀ z : ℝ, z ≠ r →
      (C P.a * X ^ 2 + C b' * X + C c').eval z < 0 := by
    have hne : ∀ z : ℝ, z ≠ r → (C P.a * X ^ 2 + C b' * X + C c').eval z ≠ 0 := by
      intro z hzr hz
      have hroot : P.toPoly.IsRoot z := by
        rw [IsRoot, toPoly_eq_X_sub_C_mul_quadratic_of_isRoot hr, eval_mul, hz, mul_zero]
      exact hzr (huniq z hroot)
    by_cases hqr : (C P.a * X ^ 2 + C b' * X + C c').eval r = 0
    · have hquniq : ∃! x : ℝ, P.a * (x * x) + b' * x + c' = 0 := by
        refine ⟨r, ?_, ?_⟩
        · simpa [eval_add, eval_mul, eval_pow, eval_C, eval_X, sq] using hqr
        · intro z hz
          by_contra hzr
          exact hne z hzr (by simpa [eval_add, eval_mul, eval_pow, eval_C, eval_X, sq] using hz)
      have hd0 : discrim P.a b' c' = 0 := discrim_eq_zero_of_existsUnique ha.ne hquniq
      have hr_eq : r = -b' / (2 * P.a) :=
        (quadratic_eq_zero_iff_of_discrim_eq_zero ha.ne hd0 r).mp (by
          simpa [eval_add, eval_mul, eval_pow, eval_C, eval_X, sq] using hqr)
      have hb' : b' = -2 * P.a * r := by
        have := congrArg (· * (2 * P.a)) hr_eq
        rw [div_mul_cancel₀ _ (mul_ne_zero two_ne_zero ha.ne)] at this
        linarith
      have hc' : c' = P.a * r ^ 2 := by
        rw [discrim, hb'] at hd0
        have hmul : 4 * P.a * (c' - P.a * r ^ 2) = 0 := by linear_combination -hd0
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) ha.ne))
      intro z hzr
      have heval : (C P.a * X ^ 2 + C b' * X + C c').eval z = P.a * (z - r) ^ 2 := by
        simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, hb', hc']
        ring
      rw [heval]
      exact mul_neg_of_neg_of_pos ha (sq_pos_of_ne_zero (sub_ne_zero.mpr hzr))
    · have hno : ∀ x : ℝ, P.a * x ^ 2 + b' * x + c' ≠ 0 := by
        intro x hx
        by_cases hxr : x = r
        · subst hxr
          exact hqr (by simpa [eval_add, eval_mul, eval_pow, eval_C, eval_X, sq] using hx)
        · exact hne x hxr (by simpa [eval_add, eval_mul, eval_pow, eval_C, eval_X, sq] using hx)
      have hqd : discrim P.a b' c' < 0 := discrim_lt_zero_of_quadratic_no_roots ha.ne hno
      intro z _
      exact (TauCeti.quadratic_neg_iff_of_discrim_neg hqd z).mpr ha
  have hge : {z : ℝ | 0 ≤ P.toPoly.eval z} = Set.Iic r := by
    ext z
    rw [Set.mem_ofPred_eq, Set.mem_Iic, toPoly_eq_X_sub_C_mul_quadratic_of_isRoot hr,
      eval_mul, eval_sub, eval_X, eval_C]
    rcases lt_trichotomy z r with hlt | rfl | hgt
    · have hq := hquad_neg z hlt.ne
      have hpos : 0 < (z - r) * (C P.a * X ^ 2 + C b' * X + C c').eval z :=
        mul_pos_of_neg_of_neg (sub_neg.mpr hlt) hq
      exact iff_of_true hpos.le hlt.le
    · simp
    · have hq := hquad_neg z hgt.ne'
      have hneg : (z - r) * (C P.a * X ^ 2 + C b' * X + C c').eval z < 0 :=
        mul_neg_of_pos_of_neg (sub_pos.mpr hgt) hq
      exact iff_of_false hneg.not_ge hgt.not_ge
  have hgt : {z : ℝ | 0 < P.toPoly.eval z} = Set.Iio r := by
    ext z
    rw [Set.mem_ofPred_eq, Set.mem_Iio, toPoly_eq_X_sub_C_mul_quadratic_of_isRoot hr,
      eval_mul, eval_sub, eval_X, eval_C]
    rcases lt_trichotomy z r with hlt | rfl | hgt
    · have hq := hquad_neg z hlt.ne
      exact iff_of_true (mul_pos_of_neg_of_neg (sub_neg.mpr hlt) hq) hlt
    · simp
    · have hq := hquad_neg z hgt.ne'
      exact iff_of_false (mul_neg_of_pos_of_neg (sub_pos.mpr hgt) hq).not_gt hgt.not_gt
  have hlt : {z : ℝ | P.toPoly.eval z < 0} = Set.Ioi r := by
    ext z
    rw [Set.mem_ofPred_eq, Set.mem_Ioi, ← not_le]
    have hz : 0 ≤ P.toPoly.eval z ↔ z ≤ r := by
      have := Set.ext_iff.mp hge z
      simpa using this
    rw [hz, not_le]
  exact ⟨hge, hgt, hlt⟩

/-- **Topological bridge theorem (`P.a < 0`, `P.discr < 0`)**: the cubic has a unique real root
`r`, negative derivative `P'(r) < 0`, connected unbounded superlevel set `Set.Iic r`, and open
positive superlevel set `Set.Iio r`. -/
theorem superlevel_of_a_neg_of_discr_lt_zero {P : Cubic ℝ} (ha : P.a < 0) (hd : P.discr < 0) :
    ∃ r : ℝ, (P.toPoly.IsRoot r ∧ ∀ z : ℝ, P.toPoly.IsRoot z → z = r) ∧
      {z : ℝ | 0 ≤ P.toPoly.eval z} = Set.Iic r ∧
      {z : ℝ | 0 < P.toPoly.eval z} = Set.Iio r ∧
      P.toPoly.derivative.eval r < 0 ∧
      IsConnected {z : ℝ | 0 ≤ P.toPoly.eval z} ∧
      ¬ BddBelow {z : ℝ | 0 ≤ P.toPoly.eval z} := by
  obtain ⟨⟨r, hr, huniq⟩, hsimple⟩ := (discr_lt_zero_iff_existsUnique_simple_root ha.ne).mp hd
  obtain ⟨hge, hgt, _⟩ := superlevel_eq_Iic_of_a_neg_of_existsUnique_root ha hr huniq
  have hqd : discrim P.a (P.b + P.a * r) (P.c + P.b * r + P.a * r ^ 2) < 0 := by
    have hmul := discr_eq_eval_derivative_sq_mul_discrim hr
    nlinarith [sq_pos_of_ne_zero (hsimple r hr)]
  have hderiv : P.toPoly.derivative.eval r < 0 := by
    rw [eval_derivative_toPoly_of_isRoot hr]
    simpa [eval_add, eval_mul, eval_pow, eval_C, eval_X, sq] using
      (TauCeti.quadratic_neg_iff_of_discrim_neg hqd r).mpr ha
  refine ⟨r, ⟨hr, huniq⟩, hge, hgt, hderiv, ?_, ?_⟩
  · rw [hge]
    exact isConnected_Iic
  · rw [hge]
    rintro ⟨m, hm⟩
    have hle : m ≤ min (m - 1) r := hm (min_le_right _ _)
    linarith [min_le_left (m - 1) r]

/-- **Pinched-oval boundary theorem (`P.a < 0`, `P.discr = 0`, `P.b ^ 2 - 3 * P.a * P.c ≠ 0`)**:
the cubic factors as `C P.a * (X - C ρ) ^ 2 * (X - C σ)` with `ρ ≠ σ`. When `ρ < σ`, the
double root is absorbed into the unbounded half-line `Set.Iic σ` (connected bridge); when `σ < ρ`,
the superlevel set `{z | 0 ≤ P(z)}` splits into `Set.Iic σ ∪ {ρ}` with isolated pinched oval
`connectedComponentIn {z | 0 ≤ P(z)} ρ = {ρ}`. -/
theorem superlevel_of_a_neg_of_double_and_simple_root {P : Cubic ℝ} (ha : P.a < 0)
    (hd : P.discr = 0) (hcov : P.b ^ 2 - 3 * P.a * P.c ≠ 0) :
    ∃ ρ σ : ℝ, ρ ≠ σ ∧
      P.toPoly = C P.a * (X - C ρ) ^ 2 * (X - C σ) ∧
      (ρ < σ →
        {z : ℝ | 0 ≤ P.toPoly.eval z} = Set.Iic σ ∧
          IsConnected {z : ℝ | 0 ≤ P.toPoly.eval z}) ∧
      (σ < ρ →
        {z : ℝ | 0 ≤ P.toPoly.eval z} = Set.Iic σ ∪ {ρ} ∧
          connectedComponentIn {z : ℝ | 0 ≤ P.toPoly.eval z} ρ = {ρ}) := by
  obtain ⟨ρ, σ, hne, hfac⟩ :=
    (discr_eq_zero_and_covariant_ne_zero_iff_double_and_simple_root ha.ne).mp ⟨hd, hcov⟩
  have heval (z : ℝ) : P.toPoly.eval z = P.a * (z - ρ) ^ 2 * (z - σ) := by
    rw [hfac]
    simp
  have hmem_iff (z : ℝ) : 0 ≤ P.toPoly.eval z ↔ z ≤ σ ∨ z = ρ := by
    rw [heval]
    rcases eq_or_ne z ρ with rfl | hzρ
    · simp
    · have hsq_pos : 0 < (z - ρ) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hzρ)
      have hcoeff_neg : P.a * (z - ρ) ^ 2 < 0 := mul_neg_of_neg_of_pos ha hsq_pos
      constructor
      · intro hle
        left
        by_contra! hgt
        have hneg : P.a * (z - ρ) ^ 2 * (z - σ) < 0 :=
          mul_neg_of_neg_of_pos hcoeff_neg (sub_pos.mpr hgt)
        linarith
      · rintro (hzσ | rfl)
        · exact mul_nonneg_of_nonpos_of_nonpos hcoeff_neg.le (sub_nonpos.mpr hzσ)
        · exact absurd rfl hzρ
  refine ⟨ρ, σ, hne, hfac, ?_, ?_⟩
  · intro hρσ
    have hset : {z : ℝ | 0 ≤ P.toPoly.eval z} = Set.Iic σ := by
      ext z
      rw [Set.mem_ofPred_eq, Set.mem_Iic, hmem_iff]
      exact ⟨fun h ↦ h.elim id fun h' ↦ h' ▸ hρσ.le, Or.inl⟩
    refine ⟨hset, ?_⟩
    rw [hset]
    exact isConnected_Iic
  · intro hσρ
    have hset : {z : ℝ | 0 ≤ P.toPoly.eval z} = Set.Iic σ ∪ {ρ} := by
      ext z
      rw [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iic, Set.mem_singleton_iff, hmem_iff]
    refine ⟨hset, ?_⟩
    apply Set.Subset.antisymm
    · intro x hx
      have hxS : x ∈ {z : ℝ | 0 ≤ P.toPoly.eval z} := connectedComponentIn_subset _ _ hx
      rw [hset] at hxS
      rcases hxS with hxσ | hxρ
      · exfalso
        have hxσ' : x ≤ σ := Set.mem_Iic.mp hxσ
        have hm : (σ + ρ) / 2 ∈ Set.Icc x ρ := ⟨by linarith, by linarith⟩
        have hρ_mem : ρ ∈ connectedComponentIn {z : ℝ | 0 ≤ P.toPoly.eval z} ρ :=
          mem_connectedComponentIn (by rw [hset]; exact Or.inr (Set.mem_singleton ρ))
        have hord : Set.OrdConnected (connectedComponentIn {z : ℝ | 0 ≤ P.toPoly.eval z} ρ) :=
          isPreconnected_connectedComponentIn.ordConnected
        have hm_comp : (σ + ρ) / 2 ∈ connectedComponentIn {z : ℝ | 0 ≤ P.toPoly.eval z} ρ :=
          hord.out hx hρ_mem hm
        have hm_S : (σ + ρ) / 2 ∈ {z : ℝ | 0 ≤ P.toPoly.eval z} :=
          connectedComponentIn_subset _ _ hm_comp
        rw [hset] at hm_S
        rcases hm_S with hmσ | hmρ
        · have : (σ + ρ) / 2 ≤ σ := Set.mem_Iic.mp hmσ
          linarith
        · have : (σ + ρ) / 2 = ρ := Set.mem_singleton_iff.mp hmρ
          linarith
      · exact hxρ
    · exact Set.singleton_subset_iff.mpr
        (mem_connectedComponentIn (by rw [hset]; exact Or.inr (Set.mem_singleton ρ)))

/-- **Topological barrier and compact-component theorem (`P.a < 0`, `0 < P.discr`)**: the cubic
has three ordered real roots `r₁ < r₂ < r₃`, the superlevel set `{z | 0 ≤ P(z)}` splits as the
disjoint union `Set.Iic r₁ ∪ Set.Icc r₂ r₃` separated by the negative gap `(r₁, r₂)`, and the
bounded component `Set.Icc r₂ r₃` is compact and equals `connectedComponentIn {z | 0 ≤ P(z)} r₂`. -/
theorem superlevel_of_a_neg_of_discr_pos {P : Cubic ℝ} (ha : P.a < 0) (hd : 0 < P.discr) :
    ∃ r₁ r₂ r₃ : ℝ, r₁ < r₂ ∧ r₂ < r₃ ∧
      {z : ℝ | 0 ≤ P.toPoly.eval z} = Set.Iic r₁ ∪ Set.Icc r₂ r₃ ∧
      (∀ z ∈ Set.Ioo r₁ r₂, P.toPoly.eval z < 0) ∧
      Disjoint (Set.Iic r₁) (Set.Icc r₂ r₃) ∧
      IsCompact (Set.Icc r₂ r₃) ∧
      connectedComponentIn {z : ℝ | 0 ≤ P.toPoly.eval z} r₂ = Set.Icc r₂ r₃ := by
  obtain ⟨r₁, r₂, r₃, h12, h23, hfac⟩ := (discr_pos_iff_exists_three_strict_roots ha.ne).mp hd
  have heval (z : ℝ) : P.toPoly.eval z = P.a * (z - r₁) * (z - r₂) * (z - r₃) := by
    rw [hfac]
    simp
  have hsuper : {z : ℝ | 0 ≤ P.toPoly.eval z} = Set.Iic r₁ ∪ Set.Icc r₂ r₃ := by
    ext z
    rw [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iic, Set.mem_Icc, heval]
    rcases le_or_gt z r₁ with hz1 | hz1
    · have h1 : z - r₁ ≤ 0 := sub_nonpos.mpr hz1
      have h2 : z - r₂ < 0 := sub_neg.mpr (hz1.trans_lt h12)
      have h3 : z - r₃ < 0 := sub_neg.mpr ((hz1.trans_lt h12).trans h23)
      have hpos : 0 ≤ P.a * (z - r₁) * (z - r₂) * (z - r₃) :=
        mul_nonneg_of_nonpos_of_nonpos
          (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg_of_nonpos_of_nonpos ha.le h1) h2.le) h3.le
      exact iff_of_true hpos (Or.inl hz1)
    · rcases lt_or_ge z r₂ with hz2 | hz2
      · have h1 : 0 < z - r₁ := sub_pos.mpr hz1
        have h2 : z - r₂ < 0 := sub_neg.mpr hz2
        have h3 : z - r₃ < 0 := sub_neg.mpr (hz2.trans h23)
        have hneg : P.a * (z - r₁) * (z - r₂) * (z - r₃) < 0 :=
          mul_neg_of_pos_of_neg
            (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos ha h1) h2) h3
        exact iff_of_false hneg.not_ge (by rintro (h | ⟨h, _⟩) <;> linarith)
      · rcases le_or_gt z r₃ with hz3 | hz3
        · have h1 : 0 < z - r₁ := sub_pos.mpr (h12.trans_le hz2)
          have h2 : 0 ≤ z - r₂ := sub_nonneg.mpr hz2
          have h3 : z - r₃ ≤ 0 := sub_nonpos.mpr hz3
          have hnonneg : 0 ≤ P.a * (z - r₁) * (z - r₂) * (z - r₃) :=
            mul_nonneg_of_nonpos_of_nonpos
              (mul_nonpos_of_nonpos_of_nonneg (mul_neg_of_neg_of_pos ha h1).le h2) h3
          exact iff_of_true hnonneg (Or.inr ⟨hz2, hz3⟩)
        · have h1 : 0 < z - r₁ := sub_pos.mpr ((h12.trans h23).trans hz3)
          have h2 : 0 < z - r₂ := sub_pos.mpr (h23.trans hz3)
          have h3 : 0 < z - r₃ := sub_pos.mpr hz3
          have hneg : P.a * (z - r₁) * (z - r₂) * (z - r₃) < 0 :=
            mul_neg_of_neg_of_pos
              (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ha h1) h2) h3
          exact iff_of_false hneg.not_ge (by rintro (h | ⟨_, h⟩) <;> linarith)
  have hgap : ∀ z ∈ Set.Ioo r₁ r₂, P.toPoly.eval z < 0 := by
    intro z ⟨hz1, hz2⟩
    rw [heval]
    exact mul_neg_of_pos_of_neg
      (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos ha (sub_pos.mpr hz1)) (sub_neg.mpr hz2))
      (sub_neg.mpr (hz2.trans h23))
  have hdisj : Disjoint (Set.Iic r₁) (Set.Icc r₂ r₃) := by
    rw [Set.disjoint_left]
    intro z hz1 ⟨hz2, _⟩
    linarith [Set.mem_Iic.mp hz1]
  have hconn : connectedComponentIn {z : ℝ | 0 ≤ P.toPoly.eval z} r₂ = Set.Icc r₂ r₃ := by
    apply Set.Subset.antisymm
    · intro x hx
      have hxS : x ∈ {z : ℝ | 0 ≤ P.toPoly.eval z} := connectedComponentIn_subset _ _ hx
      rw [hsuper] at hxS
      rcases hxS with hx1 | hx23
      · exfalso
        have hx1' : x ≤ r₁ := Set.mem_Iic.mp hx1
        have hm : (r₁ + r₂) / 2 ∈ Set.Icc x r₂ := ⟨by linarith, by linarith⟩
        have hr2_mem : r₂ ∈ connectedComponentIn {z : ℝ | 0 ≤ P.toPoly.eval z} r₂ :=
          mem_connectedComponentIn (by rw [hsuper]; exact Or.inr ⟨le_rfl, h23.le⟩)
        have hord : Set.OrdConnected (connectedComponentIn {z : ℝ | 0 ≤ P.toPoly.eval z} r₂) :=
          isPreconnected_connectedComponentIn.ordConnected
        have hm_comp : (r₁ + r₂) / 2 ∈ connectedComponentIn {z : ℝ | 0 ≤ P.toPoly.eval z} r₂ :=
          hord.out hx hr2_mem hm
        have hm_neg : P.toPoly.eval ((r₁ + r₂) / 2) < 0 :=
          hgap ((r₁ + r₂) / 2) ⟨by linarith, by linarith⟩
        have hm_nonneg : 0 ≤ P.toPoly.eval ((r₁ + r₂) / 2) :=
          connectedComponentIn_subset _ _ hm_comp
        linarith
      · exact hx23
    · exact (isConnected_Icc h23.le).isPreconnected.subset_connectedComponentIn
        ⟨le_rfl, h23.le⟩ (by rw [hsuper]; exact Set.subset_union_right)
  exact ⟨r₁, r₂, r₃, h12, h23, hsuper, hgap, hdisj, isCompact_Icc, hconn⟩

/-- Concrete bridge-regime witness (`P = -z ^ 3 - z`, `P.a = -1 < 0`, `P.discr = -4 < 0`)
inhabiting `Cubic.superlevel_of_a_neg_of_discr_lt_zero` with superlevel set `Set.Iic 0`. -/
theorem superlevel_bridge_witness :
    let P : Cubic ℝ := ⟨-1, 0, -1, 0⟩
    P.a < 0 ∧ P.discr < 0 ∧ {z : ℝ | 0 ≤ P.toPoly.eval z} = Set.Iic 0 := by
  have ha : (⟨-1, 0, -1, 0⟩ : Cubic ℝ).a < 0 := by norm_num
  have hd : (⟨-1, 0, -1, 0⟩ : Cubic ℝ).discr < 0 := by rw [_root_.Cubic.discr]; norm_num
  obtain ⟨r, ⟨hr, _⟩, hIic, -, -, -, -⟩ := superlevel_of_a_neg_of_discr_lt_zero ha hd
  have hr0 : r = 0 := by
    rw [IsRoot, eval_toPoly] at hr
    have hmul : -r * (r ^ 2 + 1) = 0 := by linear_combination hr
    rcases mul_eq_zero.mp hmul with h1 | h2
    · linarith
    · nlinarith [sq_nonneg r]
  exact ⟨ha, hd, by simpa [hr0] using hIic⟩

/-- Concrete pinched-oval boundary witness (`P = -z ^ 3 + z ^ 2 + z - 1`, `P.a = -1 < 0`,
`P.discr = 0`, `P.b ^ 2 - 3 * P.a * P.c = 4 ≠ 0`) inhabiting
`Cubic.superlevel_of_a_neg_of_double_and_simple_root` with superlevel set
`Set.Iic (-1) ∪ {1}`. -/
theorem superlevel_pinched_witness :
    let P : Cubic ℝ := ⟨-1, 1, 1, -1⟩
    P.a < 0 ∧ P.discr = 0 ∧ P.b ^ 2 - 3 * P.a * P.c ≠ 0 ∧
      {z : ℝ | 0 ≤ P.toPoly.eval z} = Set.Iic (-1) ∪ {1} := by
  have ha : (⟨-1, 1, 1, -1⟩ : Cubic ℝ).a < 0 := by norm_num
  have hd : (⟨-1, 1, 1, -1⟩ : Cubic ℝ).discr = 0 := by rw [_root_.Cubic.discr]; norm_num
  have hcov : (⟨-1, 1, 1, -1⟩ : Cubic ℝ).b ^ 2 -
      3 * (⟨-1, 1, 1, -1⟩ : Cubic ℝ).a * (⟨-1, 1, 1, -1⟩ : Cubic ℝ).c ≠ 0 := by
    norm_num
  have hsuper : {z : ℝ | 0 ≤ (⟨-1, 1, 1, -1⟩ : Cubic ℝ).toPoly.eval z} =
      Set.Iic (-1) ∪ {1} := by
    ext z
    rw [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iic, Set.mem_singleton_iff, eval_toPoly]
    have hfac : (-1 : ℝ) * z ^ 3 + 1 * z ^ 2 + 1 * z + -1 = -(z - 1) ^ 2 * (z + 1) := by
      ring
    rw [hfac]
    rcases eq_or_ne z 1 with rfl | hz1
    · simp
    · have hsq : 0 < (z - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hz1)
      rcases le_or_gt z (-1) with hz | hz
      · have hneg1 : -(z - 1) ^ 2 ≤ 0 := neg_nonpos.mpr hsq.le
        have hneg2 : z + 1 ≤ 0 := by linarith
        exact iff_of_true (mul_nonneg_of_nonpos_of_nonpos hneg1 hneg2) (Or.inl hz)
      · have hneg1 : -(z - 1) ^ 2 < 0 := neg_neg_of_pos hsq
        have hpos2 : 0 < z + 1 := by linarith
        have hprod : -(z - 1) ^ 2 * (z + 1) < 0 := mul_neg_of_neg_of_pos hneg1 hpos2
        refine iff_of_false hprod.not_ge ?_
        rintro (h | h)
        · linarith
        · exact hz1 h
  exact ⟨ha, hd, hcov, hsuper⟩

/-- Concrete barrier-regime witness (`P = -z ^ 3 + z`, `P.a = -1 < 0`, `P.discr = 4 > 0`)
inhabiting `Cubic.superlevel_of_a_neg_of_discr_pos` with superlevel set
`Set.Iic (-1) ∪ Set.Icc 0 1`. -/
theorem superlevel_barrier_witness :
    let P : Cubic ℝ := ⟨-1, 0, 1, 0⟩
    P.a < 0 ∧ 0 < P.discr ∧ {z : ℝ | 0 ≤ P.toPoly.eval z} = Set.Iic (-1) ∪ Set.Icc 0 1 := by
  have ha : (⟨-1, 0, 1, 0⟩ : Cubic ℝ).a < 0 := by norm_num
  have hd : 0 < (⟨-1, 0, 1, 0⟩ : Cubic ℝ).discr := by rw [_root_.Cubic.discr]; norm_num
  have hsuper : {z : ℝ | 0 ≤ (⟨-1, 0, 1, 0⟩ : Cubic ℝ).toPoly.eval z} =
      Set.Iic (-1) ∪ Set.Icc 0 1 := by
    ext z
    rw [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iic, Set.mem_Icc, eval_toPoly]
    have hfac : (-1 : ℝ) * z ^ 3 + 0 * z ^ 2 + 1 * z + 0 = -(z + 1) * z * (z - 1) := by ring
    rw [hfac]
    rcases le_or_gt z (-1) with h1 | h1
    · exact iff_of_true (by nlinarith) (Or.inl h1)
    · rcases lt_or_ge z 0 with h2 | h2
      · exact iff_of_false (by nlinarith) (by rintro (h | ⟨h, _⟩) <;> linarith)
      · rcases le_or_gt z 1 with h3 | h3
        · exact iff_of_true (by nlinarith) (Or.inr ⟨h2, h3⟩)
        · exact iff_of_false (by nlinarith) (by rintro (h | ⟨_, h⟩) <;> linarith)
  exact ⟨ha, hd, hsuper⟩

end SuperlevelTopology

end Papers.arxiv_2601_10736.Cubic
