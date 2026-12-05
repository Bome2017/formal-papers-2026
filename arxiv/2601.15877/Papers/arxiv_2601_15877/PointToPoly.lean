module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chahat Ahuja, "Visibility of Lattice Points
   across Polynomials", arXiv:2601.15877, https://arxiv.org/abs/2601.15877. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Papers.arxiv_2601_15877.Defs
public import TauCeti.NumberTheory.NewtonPolygon.Slopes
public import TauCeti.NumberTheory.Padics.LogGauge

import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Monomial
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import TauCeti.NumberTheory.NewtonPolygon.Roots
import TauCeti.NumberTheory.Padics.PadicValRat

/-!
# Point-to-Polynomial Visibility Constructions

Formalizes Section 2 of `main.tex` (`arXiv:2601.15877v1`),
under standard Lean axioms:
- Theorem 2.1 (`main.tex:97–142`): constructing a rational polynomial `pointToPoly a b l` from the
  base-`a` digits of a prime `l > max a b` such that `(a, b)` is visible on its graph.
- Illustration 1 & Remark (`main.tex:150–175`): explicit computation for `(a, b, l) = (3, 5, 7)`
  and infinitude of primes `l > max a b` realizing Theorem 2.1.
- Lemma 2.2 (`main.tex:180–210`): higher-dimensional curve `curveGamma` in `ℚ^n` joining `0` to
  `(a_1, ..., a_n)` without intermediate integer lattice points.
- Composite-`M` averaged construction (`main.tex:211–236`): `avgPointToPoly` averaging across
  distinct prime divisors `p_i > max a b`.
- Newton polygon at `p = l` & Erratum 1 (`main.tex:238–266`): proof that all finite Newton slopes of
  `pointToPoly a b l` over `ℚ_[l]` equal `0` and every nonzero root has norm `1`, together with a
  concrete counterexample `(a, b, l) = (2, 1, 5)` showing that `0` is a root of norm `0 ≠ 1` and
  `pointToPoly 2 1 5` splits completely over `ℚ_[5]`.

## Main declarations

- `Papers.arxiv_2601_15877.pointToPoly`, `pointToPoly_eval_zero`, `pointToPoly_eval_self`,
  `pointToPoly_eval_not_int`, `isPolyVisible_pointToPoly_base`: Theorem 2.1.
- `Papers.arxiv_2601_15877.exists_infinite_pointToPoly_primes`: infinite prime family remark.
- `Papers.arxiv_2601_15877.curveGamma`, `curveGamma_zero`, `curveGamma_endpoint`,
  `curveGamma_interior_not_int`: Lemma 2.2.
- `Papers.arxiv_2601_15877.avgPointToPoly`, `avgPointToPoly_eval_zero`,
  `avgPointToPoly_eval_self`, `avgPointToPoly_eval_not_int`: composite-`M` averaged curve.
- `Papers.arxiv_2601_15877.pointToPadicPoly`, `pointToPadicPoly_forall_mem_newtonSlopes_eq_zero`,
  `pointToPadicPoly_norm_eq_one_of_eval_eq_zero`: Newton polygon slope and nonzero root norms.
- `Papers.arxiv_2601_15877.pointToPadicPoly_2_1_5_splits`,
  `Papers.arxiv_2601_15877.pointToPadicPoly_2_1_5_not_irreducible`: Erratum 1 counterexample.

## Newton polygon and reducibility note

- `main.tex:264–265` (Erratum 1): states that all roots of `P(x)` in `ℚ_l` have `l`-adic valuation
  `0` (units) and that the single horizontal Newton polygon segment implies `P(x)` does not factor
  non-trivially over `ℚ_l`. In fact `0` is always a root of `P(x)` (with `‖0‖ = 0 ≠ 1`), and for
  `(a, b, l) = (2, 1, 5)` we have `P(x) = (1/10) x (x^2 + 1)`, which splits into three linear
  factors over `ℚ_[5]` via Hensel's lemma (`exists_padic_sqrt_neg_one_five`).
-/

@[expose] public section

namespace Papers.arxiv_2601_15877

open Polynomial

section Theorem2_1

private lemma list_getD_mem {L : List ℕ} {i : ℕ} (hi : i < L.length) : L.getD i 0 ∈ L := by
  have hget : L.getD i 0 = L[i] := by simp [hi]
  rw [hget]
  exact List.getElem_mem hi

private lemma list_getD_eq_zero {L : List ℕ} {i : ℕ} (hi : L.length ≤ i) : L.getD i 0 = 0 := by
  simp [hi]

private lemma eval_finset_sum {R : Type*} [CommSemiring R] {ι : Type*} (s : Finset ι)
    (f : ι → R[X]) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, eval_add, ih]

/-- Base-`a` digit polynomial of `l` evaluated at `t`: `∑_{i < d} a_i t^i`. -/
def digitEval (a l t : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (Nat.digits a l).length, (Nat.digits a l).getD i 0 * t ^ i

theorem digitEval_def (a l t : ℕ) :
    digitEval a l t =
      ∑ i ∈ Finset.range (Nat.digits a l).length, (Nat.digits a l).getD i 0 * t ^ i := rfl

private lemma ofDigits_eq_sum_getD (a : ℕ) :
    ∀ L : List ℕ, Nat.ofDigits a L = ∑ i ∈ Finset.range L.length, L.getD i 0 * a ^ i
  | [] => by simp
  | d :: ds => by
    simp only [Nat.ofDigits_cons, List.length_cons, Finset.sum_range_succ', List.getD_cons_zero,
      pow_zero, mul_one, List.getD_cons_succ, ofDigits_eq_sum_getD a ds]
    have hmul : a * ∑ x ∈ Finset.range ds.length, ds.getD x 0 * a ^ x =
        ∑ x ∈ Finset.range ds.length, ds.getD x 0 * a ^ (x + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      ring
    rw [hmul, add_comm]

theorem digitEval_self (a l : ℕ) : digitEval a l a = l := by
  rw [digitEval_def, ← ofDigits_eq_sum_getD, Nat.ofDigits_digits]

theorem digitEval_pos {a l t : ℕ} (hl : 0 < l) (ht : 0 < t) :
    0 < digitEval a l t := by
  have h1 : 0 < digitEval a l 1 := by
    by_contra h0
    have hall : ∀ i ∈ Finset.range (Nat.digits a l).length, (Nat.digits a l).getD i 0 = 0 := by
      intro i hi
      have hle : (Nat.digits a l).getD i 0 * 1 ^ i ≤ digitEval a l 1 :=
        Finset.single_le_sum (f := fun j ↦ (Nat.digits a l).getD j 0 * 1 ^ j)
          (fun _ _ ↦ Nat.zero_le _) hi
      simp only [one_pow, mul_one] at hle
      omega
    have hl0 : l = 0 := by
      rw [← digitEval_self a l, digitEval_def]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [hall i hi, zero_mul]
    omega
  refine lt_of_lt_of_le h1 (Finset.sum_le_sum fun i _ ↦ ?_)
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht i)

private lemma two_le_digits_length {a l : ℕ} (ha : 2 ≤ a) (hla : a < l) :
    2 ≤ (Nat.digits a l).length := by
  by_contra hlen
  have hle1 : (Nat.digits a l).length ≤ 1 := by omega
  have hl_le : l ≤ a - 1 := by
    rw [← digitEval_self a l, digitEval_def]
    rcases Nat.eq_zero_or_pos (Nat.digits a l).length with h0 | h1
    · simp [h0]
    · have hlen1 : (Nat.digits a l).length = 1 := by omega
      rw [hlen1, Finset.sum_range_one, pow_zero, mul_one]
      have hmem : (Nat.digits a l).getD 0 0 ∈ Nat.digits a l := list_getD_mem (by omega)
      have hlt := Nat.digits_lt_base (by omega) hmem
      omega
  omega

theorem digitEval_lt {a l t : ℕ} (ha : 2 ≤ a) (hla : a < l) (hta : t < a) :
    digitEval a l t < l := by
  have hlen : 2 ≤ (Nat.digits a l).length := two_le_digits_length ha hla
  have hne : Nat.digits a l ≠ [] := by
    intro h
    simp [h] at hlen
  let top := (Nat.digits a l).length - 1
  have htop_lt_len : top < (Nat.digits a l).length := by omega
  have htop_mem : top ∈ Finset.range (Nat.digits a l).length :=
    Finset.mem_range.mpr htop_lt_len
  have htop_pos : 0 < (Nat.digits a l).getD top 0 := by
    have hlast : (Nat.digits a l).getD top 0 = (Nat.digits a l).getLast hne := by
      simp only [top, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htop_lt_len,
        Option.getD_some, List.getLast_eq_getElem]
    rw [hlast]
    exact Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero a (by omega))
  have htop_lt : (Nat.digits a l).getD top 0 * t ^ top <
      (Nat.digits a l).getD top 0 * a ^ top :=
    Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hta (by omega)) htop_pos
  calc digitEval a l t
      < digitEval a l a := by
        refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨top, htop_mem, htop_lt⟩
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hta.le i)
    _ = l := digitEval_self a l

/-- Point-to-polynomial construction `P(x) = (b / (l * a)) x ∑_{i < d} a_i x^i`
from Theorem 2.1 (`main.tex:108`). -/
noncomputable def pointToPoly (a b l : ℕ) : ℚ[X] :=
  C ((b : ℚ) / ((l : ℚ) * (a : ℚ))) * X *
    ∑ i ∈ Finset.range (Nat.digits a l).length,
      monomial i (((Nat.digits a l).getD i 0 : ℕ) : ℚ)

theorem pointToPoly_def (a b l : ℕ) :
    pointToPoly a b l =
      C ((b : ℚ) / ((l : ℚ) * (a : ℚ))) * X *
        ∑ i ∈ Finset.range (Nat.digits a l).length,
          monomial i (((Nat.digits a l).getD i 0 : ℕ) : ℚ) := rfl

theorem pointToPoly_coeff (a b l k : ℕ) :
    (pointToPoly a b l).coeff k =
      if k = 0 then 0
      else ((b : ℚ) / ((l : ℚ) * (a : ℚ))) * (((Nat.digits a l).getD (k - 1) 0 : ℕ) : ℚ) := by
  rw [pointToPoly_def]
  rcases k with _ | j
  · simp [mul_assoc]
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, mul_assoc, coeff_C_mul,
      coeff_X_mul, finsetSum_coeff, coeff_monomial]
    by_cases hj : j < (Nat.digits a l).length
    · rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij])
        (fun hnj ↦ absurd (Finset.mem_range.mpr hj) hnj)]
      simp
    · have hget : (Nat.digits a l).getD j 0 = 0 := list_getD_eq_zero (not_lt.mp hj)
      rw [hget, Nat.cast_zero, mul_zero, mul_eq_zero]
      right
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hij : i ≠ j := by
        have := Finset.mem_range.mp hi
        omega
      simp [hij]

theorem pointToPoly_eval (a b l : ℕ) (x : ℚ) :
    (pointToPoly a b l).eval x =
      ((b : ℚ) / ((l : ℚ) * (a : ℚ))) * x *
        ∑ i ∈ Finset.range (Nat.digits a l).length,
          (((Nat.digits a l).getD i 0 : ℕ) : ℚ) * x ^ i := by
  rw [pointToPoly_def, eval_mul, eval_mul, eval_C, eval_X, eval_finset_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by simp

theorem pointToPoly_eval_nat (a b l t : ℕ) :
    (pointToPoly a b l).eval (t : ℚ) =
      ((b * t * digitEval a l t : ℕ) : ℚ) / ((l * a : ℕ) : ℚ) := by
  rw [pointToPoly_eval, digitEval_def]
  push_cast
  ring

@[simp]
theorem pointToPoly_eval_zero (a b l : ℕ) : (pointToPoly a b l).eval 0 = 0 := by
  simp [pointToPoly_eval]

/-- Endpoint property of Theorem 2.1 (`main.tex:122`): `P(a) = b`. -/
theorem pointToPoly_eval_self {a b l : ℕ} (ha : 2 ≤ a) (hl : 0 < l) :
    (pointToPoly a b l).eval (a : ℚ) = (b : ℚ) := by
  rw [pointToPoly_eval_nat, digitEval_self]
  have hla : ((l * a : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos hl (by omega)).ne'
  rw [div_eq_iff hla]
  push_cast
  ring

/-- Interior non-integrality property of Theorem 2.1 (`main.tex:124–141`): for `0 < t < a`,
`P(t) ∉ ℤ`. -/
theorem pointToPoly_eval_not_int {a b l t : ℕ} (ha : 2 ≤ a) (hb : 0 < b) (hl : l.Prime)
    (hla : a < l) (hlb : b < l) (ht0 : 0 < t) (hta : t < a) :
    ¬ ∃ m : ℤ, (pointToPoly a b l).eval (t : ℚ) = m := by
  rintro ⟨m, hm⟩
  rw [pointToPoly_eval_nat] at hm
  have hla_pos : 0 < l * a := Nat.mul_pos hl.pos (by omega)
  have hla_ne : ((l * a : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hla_pos.ne'
  have hmul_rat : ((b * t * digitEval a l t : ℕ) : ℚ) = (m : ℚ) * ((l * a : ℕ) : ℚ) :=
    (div_eq_iff hla_ne).mp hm
  have hdig_pos : 0 < digitEval a l t := digitEval_pos hl.pos ht0
  have hdig_lt : digitEval a l t < l := digitEval_lt ha hla hta
  have hm_pos : 0 < m := by
    have hm_rat : (0 : ℚ) < (m : ℚ) := by
      have hpos_lhs : (0 : ℚ) < ((b * t * digitEval a l t : ℕ) : ℚ) :=
        Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos hb ht0) hdig_pos)
      have hpos_den : (0 : ℚ) < ((l * a : ℕ) : ℚ) := Nat.cast_pos.mpr hla_pos
      nlinarith
    exact_mod_cast hm_rat
  have hm_cast : ((m.toNat : ℕ) : ℚ) = (m : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg hm_pos.le
  have hmul_nat : b * t * digitEval a l t = m.toNat * (l * a) := by
    have hq : ((b * t * digitEval a l t : ℕ) : ℚ) = ((m.toNat * (l * a) : ℕ) : ℚ) := by
      rw [Nat.cast_mul m.toNat (l * a), hm_cast, hmul_rat]
    exact_mod_cast hq
  have hdvd : l ∣ b * t * digitEval a l t := ⟨m.toNat * a, by linarith⟩
  rcases hl.dvd_mul.mp hdvd with hbt | hdig
  · rcases hl.dvd_mul.mp hbt with hlb' | hlt'
    · exact absurd (Nat.le_of_dvd hb hlb') (by omega)
    · exact absurd (Nat.le_of_dvd ht0 hlt') (by omega)
  · exact absurd (Nat.le_of_dvd hdig_pos hdig) (by omega)

/-- Connection between `pointToPoly` and `IsPolyVisible` from `Defs.lean`. -/
theorem isPolyVisible_pointToPoly_base {a b l : ℕ} (ha : 2 ≤ a) (hb : 0 < b) (hl : l.Prime)
    (hla : a < l) (hlb : b < l) :
    IsPolyVisible
      (polyFromCoeffs (fun i ↦ (Nat.digits a l).getD (i - 1) 0) (Nat.digits a l).length) a b := by
  let P := polyFromCoeffs (fun i ↦ (Nat.digits a l).getD (i - 1) 0) (Nat.digits a l).length
  have hP_eval : ∀ x : ℚ,
      ((b : ℚ) / ((l : ℚ) * (a : ℚ))) * (toRatPoly P).eval x = (pointToPoly a b l).eval x := by
    intro x
    rw [toRatPoly_eval_rat, eval₂_eq_sum_range, pointToPoly_eval]
    have hdeg : P.natDegree ≤ (Nat.digits a l).length := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [polyFromCoeffs_coeff]
      have hnot : k ∉ Finset.Icc 1 (Nat.digits a l).length := by
        simp only [Finset.mem_Icc]
        omega
      simp [hnot]
    have hsum : ∑ i ∈ Finset.range (P.natDegree + 1), (algebraMap ℕ ℚ (P.coeff i)) * x ^ i =
        x * ∑ i ∈ Finset.range (Nat.digits a l).length,
          (((Nat.digits a l).getD i 0 : ℕ) : ℚ) * x ^ i := by
      have hpad : ∑ i ∈ Finset.range (P.natDegree + 1), (algebraMap ℕ ℚ (P.coeff i)) * x ^ i =
          ∑ i ∈ Finset.range ((Nat.digits a l).length + 1),
            (algebraMap ℕ ℚ (P.coeff i)) * x ^ i := by
        refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdeg)) fun k _ hnk ↦ ?_
        have hgt : P.natDegree < k := by
          simp only [Finset.mem_range] at hnk
          omega
        simp [coeff_eq_zero_of_natDegree_lt hgt]
      rw [hpad, Finset.sum_range_succ', polyFromCoeffs_coeff_zero, map_zero, zero_mul, add_zero,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_mem : i + 1 ∈ Finset.Icc 1 (Nat.digits a l).length := by
        simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢
        omega
      simp only [P, polyFromCoeffs_coeff, hi_mem, ↓reduceIte, Nat.add_sub_cancel, eq_natCast]
      ring
    rw [hsum, mul_assoc]
  refine ⟨by omega, hb, fun x ↦ (pointToPoly a b l).eval x,
    ⟨(b : ℚ) / ((l : ℚ) * (a : ℚ)),
      div_pos (Nat.cast_pos.mpr hb) (mul_pos (Nat.cast_pos.mpr hl.pos) (by positivity)),
      funext fun x ↦ (hP_eval x).symm⟩,
    pointToPoly_eval_self ha hl.pos, fun t b' ht hta _ htb' ↦
      pointToPoly_eval_not_int ha hb hl hla hlb ht hta ⟨(b' : ℤ), htb'⟩⟩

end Theorem2_1

section Illustration1

private lemma digits_three_seven : Nat.digits 3 7 = [1, 2] := by decide

/-- Illustration 1 (`main.tex:167`): `P(1) = 5 / 7` for `(a, b, l) = (3, 5, 7)`. -/
theorem pointToPoly_3_5_7_eval_one : (pointToPoly 3 5 7).eval 1 = 5 / 7 := by
  rw [pointToPoly_eval, digits_three_seven]
  simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

/-- Illustration 1 (`main.tex:169`): `P(2) = 50 / 21` for `(a, b, l) = (3, 5, 7)`. -/
theorem pointToPoly_3_5_7_eval_two : (pointToPoly 3 5 7).eval 2 = 50 / 21 := by
  rw [pointToPoly_eval, digits_three_seven]
  simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

/-- Illustration 1 (`main.tex:171`): `P(3) = 5` for `(a, b, l) = (3, 5, 7)`. -/
theorem pointToPoly_3_5_7_eval_self : (pointToPoly 3 5 7).eval 3 = 5 :=
  pointToPoly_eval_self (by decide) (by decide)

/-- Illustration 1 (`main.tex:171`): no interior lattice point for `(a, b, l) = (3, 5, 7)`. -/
theorem pointToPoly_3_5_7_interior_not_int (t : ℕ) (ht0 : 0 < t) (ht3 : t < 3) :
    ¬ ∃ m : ℤ, (pointToPoly 3 5 7).eval (t : ℚ) = m :=
  pointToPoly_eval_not_int (by decide) (by decide) (by decide) (by decide) (by decide) ht0 ht3

/-- Remark (`main.tex:174`): infinitely many primes `l > max a b` realize Theorem 2.1. -/
theorem exists_infinite_pointToPoly_primes {a b : ℕ} (ha : 2 ≤ a) (hb : 0 < b) :
    {l : ℕ | l.Prime ∧ max a b < l ∧
      (pointToPoly a b l).eval (a : ℚ) = (b : ℚ) ∧
      ∀ t : ℕ, 0 < t → t < a → ¬ ∃ m : ℤ, (pointToPoly a b l).eval (t : ℚ) = m}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨l, hlN, hl⟩ := Nat.exists_infinite_primes (max N (max a b) + 1)
  have hmax : max a b < l := by omega
  refine ⟨l, ⟨hl, hmax, pointToPoly_eval_self ha hl.pos, fun t ht0 hta ↦
    pointToPoly_eval_not_int ha hb hl (lt_of_le_of_lt (le_max_left _ _) hmax)
      (lt_of_le_of_lt (le_max_right _ _) hmax) ht0 hta⟩, by omega⟩

end Illustration1

section Lemma2_2

/-- Higher-dimensional polynomial curve `Γ(x) = (x, P_2(x), ..., P_n(x))` from Lemma 2.2
(`main.tex:200–201`). -/
noncomputable def curveGamma {n : ℕ} (a : Fin n → ℕ) (l : ℕ) (x : ℚ) (k : Fin n) : ℚ :=
  if k.val = 0 then x
  else (pointToPoly (a ⟨0, lt_of_le_of_lt (Nat.zero_le _) k.isLt⟩) (a k) l).eval x

theorem curveGamma_def {n : ℕ} (a : Fin n → ℕ) (l : ℕ) (x : ℚ) (k : Fin n) :
    curveGamma a l x k =
      if k.val = 0 then x
      else (pointToPoly (a ⟨0, lt_of_le_of_lt (Nat.zero_le _) k.isLt⟩) (a k) l).eval x := rfl

@[simp]
theorem curveGamma_apply_zero {n : ℕ} (hn : 0 < n) (a : Fin n → ℕ) (l : ℕ) (x : ℚ) :
    curveGamma a l x ⟨0, hn⟩ = x := by
  simp [curveGamma_def]

theorem curveGamma_apply_of_ne_zero {n : ℕ} (a : Fin n → ℕ) (l : ℕ) (x : ℚ)
    {k : Fin n} (hk : k.val ≠ 0) :
    curveGamma a l x k =
      (pointToPoly (a ⟨0, lt_of_le_of_lt (Nat.zero_le _) k.isLt⟩) (a k) l).eval x := by
  simp [curveGamma_def, hk]

/-- Lemma 2.2(a), origin (`main.tex:206`): `Γ(0) = 0`. -/
@[simp]
theorem curveGamma_zero {n : ℕ} (a : Fin n → ℕ) (l : ℕ) :
    curveGamma a l 0 = 0 := by
  ext k
  simp [curveGamma_def, pointToPoly_eval_zero]

/-- Lemma 2.2(a), endpoint (`main.tex:206`): `Γ(a_1) = (a_1, a_2, ..., a_n)`. -/
theorem curveGamma_endpoint {n : ℕ} (hn : 0 < n) {a : Fin n → ℕ} {l : ℕ}
    (ha0 : 2 ≤ a ⟨0, hn⟩) (hl : 0 < l) :
    curveGamma a l (a ⟨0, hn⟩ : ℚ) = fun k ↦ (a k : ℚ) := by
  ext k
  rw [curveGamma_def]
  split_ifs with hk
  · have hk0 : k = ⟨0, hn⟩ := Fin.ext hk
    subst hk0
    rfl
  · exact pointToPoly_eval_self ha0 hl

/-- Lemma 2.2(b) (`main.tex:208`): for `1 ≤ x ≤ a_1 - 1`, none of `P_k(x)` (`k ≥ 2`) is an
integer. -/
theorem curveGamma_interior_not_int {n : ℕ} (hn : 0 < n) {a : Fin n → ℕ} {l : ℕ}
    (ha0 : 2 ≤ a ⟨0, hn⟩) (ha_pos : ∀ k, 0 < a k) (hl : l.Prime) (hl_gt : ∀ k, a k < l)
    {x : ℕ} (hx1 : 1 ≤ x) (hxa : x < a ⟨0, hn⟩) {k : Fin n} (hk : k.val ≠ 0) :
    ¬ ∃ m : ℤ, curveGamma a l (x : ℚ) k = m := by
  rw [curveGamma_apply_of_ne_zero a l _ hk]
  exact pointToPoly_eval_not_int ha0 (ha_pos k) hl (hl_gt ⟨0, hn⟩) (hl_gt k) hx1 hxa

end Lemma2_2

section CompositeAveraged

/-- Averaged point-to-polynomial curve `P̃(x) = r⁻¹ ∑_{i=1}^r P_i(x)` across distinct prime
factors `p_i > max a b` (`main.tex:228–231`). -/
noncomputable def avgPointToPoly (a b : ℕ) (ps : List ℕ) : ℚ[X] :=
  ((ps.length : ℚ)⁻¹) • ∑ p ∈ ps.toFinset, pointToPoly a b p

theorem avgPointToPoly_def (a b : ℕ) (ps : List ℕ) :
    avgPointToPoly a b ps = ((ps.length : ℚ)⁻¹) • ∑ p ∈ ps.toFinset, pointToPoly a b p := rfl

theorem avgPointToPoly_eval (a b : ℕ) (ps : List ℕ) (x : ℚ) :
    (avgPointToPoly a b ps).eval x =
      ((ps.length : ℚ)⁻¹) * ∑ p ∈ ps.toFinset, (pointToPoly a b p).eval x := by
  rw [avgPointToPoly_def, eval_smul, smul_eq_mul, eval_finset_sum]

/-- Composite-`M` construction (`main.tex:234`): `P̃(0) = 0`. -/
@[simp]
theorem avgPointToPoly_eval_zero (a b : ℕ) (ps : List ℕ) :
    (avgPointToPoly a b ps).eval 0 = 0 := by
  simp [avgPointToPoly_eval]

/-- Composite-`M` construction (`main.tex:234`): `P̃(a) = b`. -/
theorem avgPointToPoly_eval_self {a b : ℕ} {ps : List ℕ} (ha : 2 ≤ a) (hps_ne : ps ≠ [])
    (hps_nodup : ps.Nodup) (hps_prime : ∀ p ∈ ps, p.Prime) :
    (avgPointToPoly a b ps).eval (a : ℚ) = (b : ℚ) := by
  rw [avgPointToPoly_eval]
  have hsum : ∑ p ∈ ps.toFinset, (pointToPoly a b p).eval (a : ℚ) =
      (ps.length : ℚ) * (b : ℚ) := by
    have hterm : ∀ p ∈ ps.toFinset, (pointToPoly a b p).eval (a : ℚ) = (b : ℚ) := by
      intro p hp
      exact pointToPoly_eval_self ha (hps_prime p (List.mem_toFinset.mp hp)).pos
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, List.toFinset_card_of_nodup hps_nodup,
      nsmul_eq_mul]
  have hlen : (ps.length : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (List.length_pos_of_ne_nil hps_ne).ne'
  rw [hsum, inv_mul_cancel_left₀ hlen]

/-- Composite-`M` construction (`main.tex:235`): for `1 ≤ t ≤ a - 1`, `P̃(t) ∉ ℤ`. -/
theorem avgPointToPoly_eval_not_int {a b t : ℕ} {ps : List ℕ} (ha : 2 ≤ a) (hb : 0 < b)
    (hps_ne : ps ≠ []) (hps_prime : ∀ p ∈ ps, p.Prime ∧ max a b < p)
    (ht1 : 1 ≤ t) (hta : t < a) :
    ¬ ∃ m : ℤ, (avgPointToPoly a b ps).eval (t : ℚ) = m := by
  rintro ⟨m, hm⟩
  obtain ⟨p₀, hp₀_list⟩ := List.exists_mem_of_ne_nil ps hps_ne
  let S := ps.toFinset
  have hp₀ : p₀ ∈ S := List.mem_toFinset.mpr hp₀_list
  have hS_prime : ∀ p ∈ S, p.Prime ∧ max a b < p := fun p hp ↦
    hps_prime p (List.mem_toFinset.mp hp)
  have hprod_pos : 0 < ∏ p ∈ S, p :=
    Finset.prod_pos fun p hp ↦ (hS_prime p hp).1.pos
  have hlen_pos : 0 < ps.length := List.length_pos_of_ne_nil hps_ne
  let D : ℕ := ps.length * a * ∏ p ∈ S, p
  have hD_pos : 0 < D := Nat.mul_pos (Nat.mul_pos hlen_pos (by omega)) hprod_pos
  have hclear : (∑ p ∈ S, ((b * t * digitEval a p t * ∏ q ∈ S.erase p, q : ℕ) : ℚ)) =
      (m : ℚ) * (D : ℚ) := by
    have hmul := congrArg ((D : ℚ) * ·) hm
    rw [avgPointToPoly_eval] at hmul
    have hlen_ne : (ps.length : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hlen_pos.ne'
    have hD_cast : (D : ℚ) = (ps.length : ℚ) * (a : ℚ) * ((∏ p ∈ S, p : ℕ) : ℚ) := by
      simp [D]
    have hlhs : ((ps.length : ℚ) * (a : ℚ) * ((∏ p ∈ S, p : ℕ) : ℚ)) *
        (((ps.length : ℚ)⁻¹) * ∑ p ∈ S, (pointToPoly a b p).eval (t : ℚ)) =
        ∑ p ∈ S, ((b * t * digitEval a p t * ∏ q ∈ S.erase p, q : ℕ) : ℚ) := by
      have hcancel : (ps.length : ℚ) * (a : ℚ) * ((∏ p ∈ S, p : ℕ) : ℚ) * ((ps.length : ℚ)⁻¹) =
          (a : ℚ) * ((∏ p ∈ S, p : ℕ) : ℚ) := by
        linear_combination (a : ℚ) * ((∏ p ∈ S, p : ℕ) : ℚ) * mul_inv_cancel₀ hlen_ne
      rw [← mul_assoc, hcancel, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [pointToPoly_eval_nat]
      have hfac : (∏ q ∈ S, q) = p * ∏ q ∈ S.erase p, q := (Finset.mul_prod_erase S _ hp).symm
      have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hS_prime p hp).1.ne_zero
      have ha_ne : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hfac]
      push_cast
      field_simp [hp_ne, ha_ne]
    have hmul' : (∑ p ∈ S, ((b * t * digitEval a p t * ∏ q ∈ S.erase p, q : ℕ) : ℚ)) =
        (D : ℚ) * (m : ℚ) := by
      rw [hD_cast]
      exact hlhs.symm.trans (by simpa [hD_cast, S] using hmul)
    linarith
  have hlhs_pos : (0 : ℚ) <
      ∑ p ∈ S, ((b * t * digitEval a p t * ∏ q ∈ S.erase p, q : ℕ) : ℚ) := by
    refine Finset.sum_pos (fun p hp ↦ Nat.cast_pos.mpr ?_) ⟨p₀, hp₀⟩
    refine Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hb ht1)
      (digitEval_pos (hS_prime p hp).1.pos ht1)) ?_
    exact Finset.prod_pos fun q hq ↦ (hS_prime q (Finset.mem_of_mem_erase hq)).1.pos
  have hm_pos : 0 < m := by
    have hm_rat : (0 : ℚ) < (m : ℚ) := by
      have hD_rat : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr hD_pos
      nlinarith
    exact_mod_cast hm_rat
  have hm_cast : ((m.toNat : ℕ) : ℚ) = (m : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg hm_pos.le
  have hnat : (∑ p ∈ S, b * t * digitEval a p t * ∏ q ∈ S.erase p, q) = m.toNat * D := by
    have hq : ((∑ p ∈ S, b * t * digitEval a p t * ∏ q ∈ S.erase p, q : ℕ) : ℚ) =
        ((m.toNat * D : ℕ) : ℚ) := by
      rw [Nat.cast_sum, Nat.cast_mul m.toNat D, hm_cast, hclear]
    exact_mod_cast hq
  have hp₀_dvd_rhs : p₀ ∣ m.toNat * D :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hp₀) _) _
  have hp₀_dvd_rest : p₀ ∣ ∑ p ∈ S.erase p₀, b * t * digitEval a p t * ∏ q ∈ S.erase p, q := by
    refine Finset.dvd_sum fun p hp ↦ ?_
    have hp_ne_p₀ : p ≠ p₀ := (Finset.mem_erase.mp hp).1
    have hp₀_in_erase : p₀ ∈ S.erase p := Finset.mem_erase.mpr ⟨hp_ne_p₀.symm, hp₀⟩
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hp₀_in_erase) _
  have hsplit := Finset.add_sum_erase S
    (fun p ↦ b * t * digitEval a p t * ∏ q ∈ S.erase p, q) hp₀
  have hp₀_dvd_term : p₀ ∣ b * t * digitEval a p₀ t * ∏ q ∈ S.erase p₀, q := by
    have hsum_dvd : p₀ ∣ ∑ p ∈ S, b * t * digitEval a p t * ∏ q ∈ S.erase p, q := by
      rw [hnat]
      exact hp₀_dvd_rhs
    rw [← hsplit] at hsum_dvd
    exact (Nat.dvd_add_left hp₀_dvd_rest).mp hsum_dvd
  obtain ⟨hp₀_prime, hp₀_gt⟩ := hS_prime p₀ hp₀
  have hp₀_a : a < p₀ := lt_of_le_of_lt (le_max_left _ _) hp₀_gt
  have hp₀_b : b < p₀ := lt_of_le_of_lt (le_max_right _ _) hp₀_gt
  rcases hp₀_prime.dvd_mul.mp hp₀_dvd_term with h1 | hprod_dvd
  · rcases hp₀_prime.dvd_mul.mp h1 with h2 | hdig_dvd
    · rcases hp₀_prime.dvd_mul.mp h2 with hb_dvd | ht_dvd
      · exact absurd (Nat.le_of_dvd hb hb_dvd) (by omega)
      · exact absurd (Nat.le_of_dvd ht1 ht_dvd) (by omega)
    · have hdig_pos := digitEval_pos (a := a) hp₀_prime.pos ht1
      have hdig_lt := digitEval_lt ha hp₀_a hta
      exact absurd (Nat.le_of_dvd hdig_pos hdig_dvd) (by omega)
  · obtain ⟨q, hq_erase, hp₀_dvd_q⟩ :=
      (Prime.dvd_finsetProd_iff hp₀_prime.prime _).mp hprod_dvd
    have hq_eq : p₀ = q :=
      (Nat.prime_dvd_prime_iff_eq hp₀_prime (hS_prime q (Finset.mem_of_mem_erase hq_erase)).1).mp
        hp₀_dvd_q
    exact (Finset.mem_erase.mp hq_erase).1 hq_eq.symm

end CompositeAveraged

section NewtonPolygonAndErratum

/-- Image of `pointToPoly a b l` inside `ℚ_[l][X]`. -/
noncomputable def pointToPadicPoly (a b l : ℕ) [Fact l.Prime] : ℚ_[l][X] :=
  (pointToPoly a b l).map (algebraMap ℚ ℚ_[l])

theorem pointToPadicPoly_def (a b l : ℕ) [Fact l.Prime] :
    pointToPadicPoly a b l = (pointToPoly a b l).map (algebraMap ℚ ℚ_[l]) := rfl

theorem pointToPadicPoly_coeff (a b l k : ℕ) [Fact l.Prime] :
    (pointToPadicPoly a b l).coeff k = ((pointToPoly a b l).coeff k : ℚ_[l]) := by
  rw [pointToPadicPoly_def, coeff_map]
  rfl

/-- Coefficient `l`-adic valuation (`main.tex:251–254`): if `a_{i-1} ≠ 0`, then
`padicValRat l (c_i) = -1`. -/
theorem pointToPoly_coeff_padicValRat {a b l i : ℕ} [Fact l.Prime] (ha : 2 ≤ a) (hb : 0 < b)
    (hla : a < l) (hlb : b < l) (hi1 : 1 ≤ i) (hid : i ≤ (Nat.digits a l).length)
    (hai : (Nat.digits a l).getD (i - 1) 0 ≠ 0) :
    padicValRat l ((pointToPoly a b l).coeff i) = -1 := by
  have hl : l.Prime := Fact.out
  rw [pointToPoly_coeff, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  have hai_mem : (Nat.digits a l).getD (i - 1) 0 ∈ Nat.digits a l :=
    list_getD_mem (by omega)
  have hai_lt : (Nat.digits a l).getD (i - 1) 0 < l :=
    lt_trans (Nat.digits_lt_base (by omega) hai_mem) hla
  have hb_ndvd : ¬ l ∣ b := fun h ↦ absurd (Nat.le_of_dvd hb h) (by omega)
  have hai_ndvd : ¬ l ∣ (Nat.digits a l).getD (i - 1) 0 := fun h ↦
    absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hai) h) (by omega)
  have ha_ndvd : ¬ l ∣ a := fun h ↦ absurd (Nat.le_of_dvd (by omega) h) (by omega)
  have hrewrite : ((b : ℚ) / ((l : ℚ) * (a : ℚ))) * (((Nat.digits a l).getD (i - 1) 0 : ℕ) : ℚ) =
      ((b : ℚ) * (((Nat.digits a l).getD (i - 1) 0 : ℕ) : ℚ)) / ((l : ℚ) * (a : ℚ)) := by ring
  rw [hrewrite,
    padicValRat.div (mul_ne_zero (Nat.cast_ne_zero.mpr hb.ne') (Nat.cast_ne_zero.mpr hai))
      (mul_ne_zero (Nat.cast_ne_zero.mpr hl.ne_zero) (Nat.cast_ne_zero.mpr (by omega))),
    padicValRat.mul (Nat.cast_ne_zero.mpr hb.ne') (Nat.cast_ne_zero.mpr hai),
    padicValRat.mul (Nat.cast_ne_zero.mpr hl.ne_zero) (Nat.cast_ne_zero.mpr (by omega)),
    padicValRat.of_nat, padicValRat.of_nat, padicValRat.of_nat, padicValRat.of_nat,
    multiplicity_eq_zero_of_not_dvd hb_ndvd, multiplicity_eq_zero_of_not_dvd hai_ndvd,
    Nat.Prime.multiplicity_self, multiplicity_eq_zero_of_not_dvd ha_ndvd]
  ring

theorem pointToPoly_coeff_ne_zero {a b l i : ℕ} (ha : 2 ≤ a) (hb : 0 < b) (hl : l.Prime)
    (hi1 : 1 ≤ i) (hai : (Nat.digits a l).getD (i - 1) 0 ≠ 0) :
    (pointToPoly a b l).coeff i ≠ 0 := by
  rw [pointToPoly_coeff, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  refine mul_ne_zero (div_ne_zero (Nat.cast_ne_zero.mpr hb.ne')
    (mul_ne_zero (Nat.cast_ne_zero.mpr hl.ne_zero) (Nat.cast_ne_zero.mpr (by omega)))) ?_
  exact Nat.cast_ne_zero.mpr hai

/-- Every nonzero coefficient of `pointToPadicPoly a b l` has `l`-adic additive valuation `-1`
and `l`-adic norm `l` (`main.tex:253`). -/
theorem pointToPadicPoly_coeff_padicRealValuation {a b l i : ℕ} [Fact l.Prime] (ha : 2 ≤ a)
    (hb : 0 < b) (hla : a < l) (hlb : b < l) (hi1 : 1 ≤ i) (hid : i ≤ (Nat.digits a l).length)
    (hai : (Nat.digits a l).getD (i - 1) 0 ≠ 0) :
    TauCeti.padicRealValuation l ((pointToPadicPoly a b l).coeff i) =
      ((-1 : ℝ) : WithTop ℝ) := by
  have hl : l.Prime := Fact.out
  have hq_ne : (pointToPoly a b l).coeff i ≠ 0 :=
    pointToPoly_coeff_ne_zero ha hb hl hi1 hai
  have hc_ne : (pointToPadicPoly a b l).coeff i ≠ 0 := by
    rw [pointToPadicPoly_coeff]
    exact Rat.cast_ne_zero.mpr hq_ne
  rw [TauCeti.padicRealValuation_eq_map, Padic.addValuation.apply hc_ne, WithTop.map_coe,
    WithTop.coe_eq_coe, pointToPadicPoly_coeff, Padic.valuation_ratCast,
    pointToPoly_coeff_padicValRat ha hb hla hlb hi1 hid hai]
  norm_num

theorem pointToPadicPoly_coeff_norm {a b l i : ℕ} [Fact l.Prime] (ha : 2 ≤ a) (hb : 0 < b)
    (hla : a < l) (hlb : b < l) (hi1 : 1 ≤ i) (hid : i ≤ (Nat.digits a l).length)
    (hai : (Nat.digits a l).getD (i - 1) 0 ≠ 0) :
    ‖(pointToPadicPoly a b l).coeff i‖ = (l : ℝ) := by
  have hl : l.Prime := Fact.out
  have hq_ne : (pointToPoly a b l).coeff i ≠ 0 :=
    pointToPoly_coeff_ne_zero ha hb hl hi1 hai
  have hc_ne : (pointToPadicPoly a b l).coeff i ≠ 0 := by
    rw [pointToPadicPoly_coeff]
    exact Rat.cast_ne_zero.mpr hq_ne
  rw [TauCeti.norm_eq_rpow_neg_padicRealValuation hc_ne,
    pointToPadicPoly_coeff_padicRealValuation ha hb hla hlb hi1 hid hai,
    WithTop.untop₀_coe, neg_neg, Real.rpow_one]

theorem pointToPadicPoly_natDegree {a b l : ℕ} [Fact l.Prime] (ha : 2 ≤ a) (hb : 0 < b)
    (hla : a < l) :
    (pointToPadicPoly a b l).natDegree = (Nat.digits a l).length := by
  have hl : l.Prime := Fact.out
  have hlen : 2 ≤ (Nat.digits a l).length := two_le_digits_length ha hla
  have hne : Nat.digits a l ≠ [] := by
    intro h
    simp [h] at hlen
  have htop_lt_len : (Nat.digits a l).length - 1 < (Nat.digits a l).length := by omega
  have htop_ne : (Nat.digits a l).getD ((Nat.digits a l).length - 1) 0 ≠ 0 := by
    have hlast : (Nat.digits a l).getD ((Nat.digits a l).length - 1) 0 =
        (Nat.digits a l).getLast hne := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htop_lt_len,
        Option.getD_some, List.getLast_eq_getElem]
    rw [hlast]
    exact Nat.getLast_digit_ne_zero a (by omega)
  refine le_antisymm ?_ (le_natDegree_of_ne_zero ?_)
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    have hget : (Nat.digits a l).getD (k - 1) 0 = 0 := list_getD_eq_zero (by omega)
    rw [pointToPadicPoly_coeff, pointToPoly_coeff, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
      hget, Nat.cast_zero, mul_zero, Rat.cast_zero]
  · rw [pointToPadicPoly_coeff]
    exact Rat.cast_ne_zero.mpr (pointToPoly_coeff_ne_zero ha hb hl (by omega) htop_ne)

/-- Newton polygon purity (`main.tex:258–262`): every finite slope of `pointToPadicPoly a b l`
with respect to `TauCeti.padicRealValuation l` equals `0`. -/
theorem pointToPadicPoly_forall_mem_newtonSlopes_eq_zero {a b l : ℕ} [Fact l.Prime]
    (ha : 2 ≤ a) (hb : 0 < b) (hla : a < l) (hlb : b < l) :
    ∀ s ∈ (pointToPadicPoly a b l).newtonSlopes (TauCeti.padicRealValuation l), s = 0 := by
  let f := pointToPadicPoly a b l
  let v := TauCeti.padicRealValuation l
  have hl : l.Prime := Fact.out
  have hdeg : f.natDegree = (Nat.digits a l).length := pointToPadicPoly_natDegree ha hb hla
  have hlen : 2 ≤ (Nat.digits a l).length := two_le_digits_length ha hla
  have hne : Nat.digits a l ≠ [] := by
    intro h
    simp [h] at hlen
  have htop_lt_len : (Nat.digits a l).length - 1 < (Nat.digits a l).length := by omega
  have htop_ne : (Nat.digits a l).getD ((Nat.digits a l).length - 1) 0 ≠ 0 := by
    have hlast : (Nat.digits a l).getD ((Nat.digits a l).length - 1) 0 =
        (Nat.digits a l).getLast hne := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htop_lt_len,
        Option.getD_some, List.getLast_eq_getElem]
    rw [hlast]
    exact Nat.getLast_digit_ne_zero a (by omega)
  have hld_val : v f.leadingCoeff = ((-1 : ℝ) : WithTop ℝ) := by
    rw [leadingCoeff, hdeg]
    exact pointToPadicPoly_coeff_padicRealValuation ha hb hla hlb (by omega) le_rfl htop_ne
  have hf_ne : f ≠ 0 := by
    intro hf0
    have htop_eq : (⊤ : WithTop ℝ) = ((-1 : ℝ) : WithTop ℝ) := by
      simpa [f, hf0] using hld_val
    exact WithTop.top_ne_coe htop_eq
  have htr_ne : f.coeff f.natTrailingDegree ≠ 0 := Polynomial.trailingCoeff_ne_zero.mpr hf_ne
  have hc0 : f.coeff 0 = 0 := by
    simp [f, pointToPadicPoly_coeff, pointToPoly_coeff]
  have htr_pos : 1 ≤ f.natTrailingDegree := by
    by_contra h0
    have htr0 : f.natTrailingDegree = 0 := by omega
    rw [htr0, hc0] at htr_ne
    exact htr_ne rfl
  have htr_le : f.natTrailingDegree ≤ (Nat.digits a l).length := by
    rw [← hdeg]
    exact natTrailingDegree_le_natDegree f
  have htr_dig : (Nat.digits a l).getD (f.natTrailingDegree - 1) 0 ≠ 0 := by
    intro h0
    apply htr_ne
    change (pointToPadicPoly a b l).coeff f.natTrailingDegree = 0
    rw [pointToPadicPoly_coeff, pointToPoly_coeff,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), h0, Nat.cast_zero, mul_zero,
      Rat.cast_zero]
  have htr_val : v f.trailingCoeff = ((-1 : ℝ) : WithTop ℝ) :=
    pointToPadicPoly_coeff_padicRealValuation ha hb hla hlb htr_pos htr_le htr_dig
  refine (Polynomial.forall_mem_newtonSlopes_eq_iff
    (by rw [htr_val]; exact WithTop.coe_ne_top)
    (by rw [hld_val]; exact WithTop.coe_ne_top)).mpr ⟨?_, fun n ↦ ?_⟩
  · rw [hld_val, htr_val, WithTop.untop₀_coe, zero_mul, add_zero]
  · rw [htr_val, WithTop.untop₀_coe, zero_mul, add_zero]
    by_cases hcn : f.coeff n = 0
    · change ((-1 : ℝ) : WithTop ℝ) ≤ v (f.coeff n)
      rw [hcn, v.map_zero]
      exact le_top
    · have hn1 : 1 ≤ n := by
        by_contra h0
        have hn0 : n = 0 := by omega
        exact hcn (hn0 ▸ hc0)
      have hnd : n ≤ (Nat.digits a l).length := by
        by_contra hgt
        apply hcn
        have hget : (Nat.digits a l).getD (n - 1) 0 = 0 := list_getD_eq_zero (by omega)
        change (pointToPadicPoly a b l).coeff n = 0
        rw [pointToPadicPoly_coeff, pointToPoly_coeff,
          ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), hget, Nat.cast_zero, mul_zero,
          Rat.cast_zero]
      have hdig : (Nat.digits a l).getD (n - 1) 0 ≠ 0 := by
        intro h0
        apply hcn
        change (pointToPadicPoly a b l).coeff n = 0
        rw [pointToPadicPoly_coeff, pointToPoly_coeff,
          ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), h0, Nat.cast_zero, mul_zero,
          Rat.cast_zero]
      change ((-1 : ℝ) : WithTop ℝ) ≤ v (f.coeff n)
      rw [pointToPadicPoly_coeff_padicRealValuation ha hb hla hlb hn1 hnd hdig]

/-- Consequence for nonzero roots (`main.tex:264`, corrected to nonzero roots): every nonzero
root `α : ℚ_[l]` of `pointToPadicPoly a b l` has `l`-adic norm `1` (is an `l`-adic unit). -/
theorem pointToPadicPoly_norm_eq_one_of_eval_eq_zero {a b l : ℕ} [Fact l.Prime]
    (ha : 2 ≤ a) (hb : 0 < b) (hla : a < l) (hlb : b < l) {α : ℚ_[l]}
    (hα : α ≠ 0) (hroot : (pointToPadicPoly a b l).eval α = 0) :
    ‖α‖ = 1 := by
  have hl : l.Prime := Fact.out
  have hf_ne : pointToPadicPoly a b l ≠ 0 := by
    intro hf0
    have hdeg := pointToPadicPoly_natDegree (l := l) ha hb hla
    have hlen := two_le_digits_length ha hla
    rw [hf0, natDegree_zero] at hdeg
    omega
  have h1 : (1 : ℝ) < (l : ℝ) := by exact_mod_cast hl.one_lt
  have haeval : aeval α (pointToPadicPoly a b l) = 0 := by
    simpa [aeval_def] using hroot
  have hnorm := Polynomial.norm_eq_rpow_of_forall_mem_newtonSlopes_eq
    (TauCeti.padicRealValuation l) h1 (fun _ hx ↦ TauCeti.norm_eq_rpow_neg_padicRealValuation hx)
    hf_ne (pointToPadicPoly_forall_mem_newtonSlopes_eq_zero ha hb hla hlb) hα haeval
  simpa using hnorm

/-- Erratum 1 (`main.tex:264`), part 1: `0` is always a root of `pointToPadicPoly a b l` in
`ℚ_[l]`, with norm `0 ≠ 1`. -/
@[simp]
theorem pointToPadicPoly_eval_zero (a b l : ℕ) [Fact l.Prime] :
    (pointToPadicPoly a b l).eval 0 = 0 := by
  rw [pointToPadicPoly_def, eval_map, eval₂_at_zero, pointToPoly_coeff,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h, map_zero]

private lemma digits_two_five : Nat.digits 2 5 = [1, 0, 1] := by decide

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma pointToPoly_2_1_5_eq :
    pointToPoly 2 1 5 = C (1 / 10 : ℚ) * X * (X ^ 2 + 1) := by
  rw [pointToPoly_def, digits_two_five]
  simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero,
    List.getD_cons_zero, List.getD_cons_succ, monomial_zero_left]
  norm_num
  rw [← C_1, ← C_mul_X_pow_eq_monomial, C_1, one_mul]
  ring

/-- Explicit formula for `(a, b, l) = (2, 1, 5)`: `P(x) = (1/10) x (x^2 + 1)`. -/
theorem pointToPadicPoly_2_1_5_eq :
    pointToPadicPoly 2 1 5 = C ((1 : ℚ_[5]) / 10) * X * (X ^ 2 + 1) := by
  rw [pointToPadicPoly_def, pointToPoly_2_1_5_eq]
  simp [Polynomial.map_mul, Polynomial.map_add]

/-- Hensel lift of `2 mod 5` to a square root of `-1` in `ℚ_[5]`. -/
theorem exists_padic_sqrt_neg_one_five : ∃ i : ℚ_[5], i ^ 2 = -1 := by
  let F : ℤ_[5][X] := X ^ 2 + 1
  have hF_eval : F.aeval (2 : ℤ_[5]) = (5 : ℤ_[5]) := by
    simp [F]
    norm_num
  have hF_deriv : F.derivative = C 2 * X := by
    simp only [F, derivative_add, derivative_X_pow, Nat.cast_ofNat, derivative_one, add_zero]
    ext n
    rcases n with _ | _ <;> simp [coeff_C]
  have hF_deriv_eval : F.derivative.aeval (2 : ℤ_[5]) = (4 : ℤ_[5]) := by
    rw [hF_deriv]
    simp
    norm_num
  have h5 : (5 : ℤ_[5]) = ((5 : ℕ) : ℤ_[5]) := by norm_num
  have hnorm_lhs : ‖F.aeval (2 : ℤ_[5])‖ = (5 : ℝ)⁻¹ := by
    rw [hF_eval, h5, PadicInt.norm_p]
    norm_num
  have hnorm_rhs : ‖F.derivative.aeval (2 : ℤ_[5])‖ = 1 := by
    rw [hF_deriv_eval]
    have h4 : (4 : ℤ_[5]) = ((4 : ℕ) : ℤ_[5]) := by norm_num
    rw [h4, PadicInt.norm_natCast_eq_one_iff]
    decide
  have hcond : ‖F.aeval (2 : ℤ_[5])‖ < ‖F.derivative.aeval (2 : ℤ_[5])‖ ^ 2 := by
    rw [hnorm_lhs, hnorm_rhs]
    norm_num
  obtain ⟨z, hz, _⟩ := hensels_lemma hcond
  refine ⟨(z : ℚ_[5]), ?_⟩
  have hz' : ((z ^ 2 + 1 : ℤ_[5]) : ℚ_[5]) = 0 := by
    have : z ^ 2 + 1 = 0 := by simpa [F] using hz
    simp [this]
  push_cast at hz'
  exact eq_neg_of_add_eq_zero_left hz'

/-- Erratum 1 (`main.tex:265`), part 2: despite having a single horizontal Newton polygon segment
of slope `0`, `pointToPadicPoly 2 1 5` splits completely into three linear factors over `ℚ_[5]`
and is reducible. -/
theorem pointToPadicPoly_2_1_5_splits : (pointToPadicPoly 2 1 5).Splits := by
  obtain ⟨i, hi⟩ := exists_padic_sqrt_neg_one_five
  have hfac : pointToPadicPoly 2 1 5 =
      C ((1 : ℚ_[5]) / 10) * (X - C 0) * (X - C i) * (X - C (-i)) := by
    rw [pointToPadicPoly_2_1_5_eq]
    have hquad : (X ^ 2 + 1 : ℚ_[5][X]) = (X - C i) * (X - C (-i)) := by
      have hci : C i * C i = -1 := by
        rw [← map_mul, ← sq, hi, map_neg, map_one]
      calc (X ^ 2 + 1 : ℚ_[5][X])
          = X ^ 2 - C i * C i := by rw [hci]; ring
        _ = (X - C i) * (X - C (-i)) := by
            rw [map_neg]
            ring
    rw [hquad, map_zero, sub_zero]
    ring
  rw [hfac]
  exact (((Splits.C _).mul (Splits.X_sub_C _)).mul (Splits.X_sub_C _)).mul (Splits.X_sub_C _)

theorem pointToPadicPoly_2_1_5_not_irreducible : ¬ Irreducible (pointToPadicPoly 2 1 5) := by
  rw [pointToPadicPoly_2_1_5_eq]
  intro hirr
  have hunit : IsUnit (C ((1 : ℚ_[5]) / 10) * X) ∨ IsUnit (X ^ 2 + 1 : ℚ_[5][X]) :=
    hirr.isUnit_or_isUnit rfl
  rcases hunit with hu1 | hu2
  · have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu1
    have hdeg1 : (C ((1 : ℚ_[5]) / 10) * X).natDegree = 1 := by
      rw [natDegree_C_mul (by norm_num), natDegree_X]
    omega
  · have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu2
    have hdeg2 : (X ^ 2 + 1 : ℚ_[5][X]).natDegree = 2 := by
      compute_degree!
    omega

end NewtonPolygonAndErratum

end Papers.arxiv_2601_15877
