module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Pedon, "Analytical properties of
   $q$-metallic numbers", arXiv:2604.19898 (v2), https://arxiv.org/abs/2604.19898. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_19898.QMetallic
public import TauCeti.RingTheory.PowerSeries.DFinite.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Recurrences and Differential Equations for `q`-Metallic Numbers

This module formalizes Section 3 of Emmanuel Pedon, *Analytical properties of
`q`-metallic numbers* (`arXiv:2604.19898v2`): the convolution recurrences determining `κ_l(φ_n)`
(Proposition 3.1), the explicit `P`-recurrences of order `2n + 2` (Theorem 3.2) together with the
shift relation to `[√2]_q` (Remarks 3.3(3)), the first-order inhomogeneous differential equations,
uniqueness, and `D`-finiteness of `Φ_n` (Proposition 3.4), the explicit ODE for `Φ_1`
(Example 3.5), and a counterexample witness showing that `Φ_n` is not `D`-finite of homogeneous
order `1` for any `n ≥ 1`. All results are proved under standard Lean axioms.

## Source correspondence

* `q-metallic_AX_2026-09-24.tex` (`arXiv:2604.19898v2`, L642–820):
  - Proposition 3.1 (`\label{rec1}`, L653–679): `qMetallicCoeff_one_rec`, `qMetallicCoeff_two_rec`,
    `qMetallicCoeff_rec`, `qMetallicCoeff_one_unique`, `qMetallicCoeff_two_unique`,
    `qMetallicCoeff_unique`.
  - Theorem 3.2 (`\label{rec2}`, L699–719): `qMetallicCoeff_pRec_general`,
    `qMetallicCoeff_one_pRec`, `qMetallicCoeff_two_pRec`, `qMetallicCoeff_pRec`.
  - Remarks 3.3(3) (L726): `qReal_metallicMean_two_eq`, `qMetallicCoeff_two_eq_qCoeff_sqrt_two`.
  - Proposition 3.4 (L790–810): `qMetallicSeries_ode_P`, `qMetallicSeries_ode_R`,
    `qMetallicSeries_map_ode_P`, `qMetallicSeries_map_ode_R`,
    `qMetallicSeries_unique_ode_P`, `qMetallicSeries_unique_ode_R`,
    `qMetallicSeries_isDFinite`, `qMetallicSeries_not_homog_order_one_ode`.
  - Example 3.5 (L812–816): `qMetallicSeries_one_ode`, `qMetallicSeries_one_map_ode`.

## Formalization notes

* Section 3, Proposition 3.4 (`arXiv:2604.19898v2`, L790): states that `Φ_n` is "D-finite of
  order 1", citing the first-order *inhomogeneous* linear ODE
  `q (R_n^2 + 4 q) Φ_n' + (R_n^2 - q R_n R_n' + 2 q) Φ_n + R_n - 2 q R_n' = 0`. Under the standard
  definition of `D`-finiteness (a *homogeneous* linear ODE with polynomial coefficients, as in
  Stanley EC2 Prop. 6.4.3 cited on L786), eliminating the nonzero inhomogeneous term
  `R_n - 2 q R_n'` yields a homogeneous ODE of order `2` (`qMetallicSeries_isDFinite`), and `Φ_n`
  satisfies no nontrivial homogeneous order-`1` linear ODE over `K[X]` for any integral domain `K`
  of characteristic `0` and any `n ≥ 1` (`qMetallicSeries_not_homog_order_one_ode`).
-/

public section

namespace Papers.arxiv_2604_19898

open scoped Polynomial PowerSeries

/-! ### Private Helpers -/

private theorem coeff_X_mul_sq_qMetallicSeries (n : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    PowerSeries.coeff l (PowerSeries.X * qMetallicSeries n ^ 2) =
      ∑ i ∈ Finset.range l, qMetallicCoeff n i * qMetallicCoeff n (l - 1 - i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  rw [PowerSeries.coeff_succ_X_mul, sq, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ PowerSeries.coeff a (qMetallicSeries n) *
        PowerSeries.coeff b (qMetallicSeries n))]
  simp only [qMetallicCoeff_def, Nat.succ_sub_one]

private theorem coeff_X_pow_mul_ps (k l : ℕ) (f : PowerSeries ℤ) :
    PowerSeries.coeff l (PowerSeries.X ^ k * f) =
      if k ≤ l then PowerSeries.coeff (l - k) f else 0 := by
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    cases l with
    | zero => simp [PowerSeries.coeff_zero_X_mul]
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul, ih m]
      simp only [Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]

private theorem poly_coe_two {R : Type*} [CommRing R] :
    ((2 : R[X]) : PowerSeries R) = 2 := by
  rw [show (2 : R[X]) = Polynomial.C 2 by rfl, Polynomial.coe_C, map_ofNat]

private theorem poly_coe_four {R : Type*} [CommRing R] :
    ((4 : R[X]) : PowerSeries R) = 4 := by
  rw [show (4 : R[X]) = Polynomial.C 4 by rfl, Polynomial.coe_C, map_ofNat]

private theorem derivative_coe_poly {R : Type*} [CommRing R] (p : R[X]) :
    d⁄dX (p : PowerSeries R) = ((Polynomial.derivative p : R[X]) : PowerSeries R) := by
  simpa using PowerSeries.iterate_derivative_coe p 1

private theorem coeff_X_mul_derivative_ps {R : Type*} [CommRing R] (f : PowerSeries R) (l : ℕ) :
    PowerSeries.coeff l (PowerSeries.X * d⁄dX f) = (l : R) * PowerSeries.coeff l f := by
  cases l with
  | zero => simp [PowerSeries.coeff_zero_X_mul]
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]; push_cast; ring

private theorem coeff_X_mul_derivative_poly {R : Type*} [CommRing R] (p : R[X]) (l : ℕ) :
    (Polynomial.X * Polynomial.derivative p).coeff l = (l : R) * p.coeff l := by
  cases l with
  | zero => simp
  | succ m =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]; push_cast; ring

private theorem map_coe_poly {K : Type*} [CommRing K] (p : ℤ[X]) :
    ((p : PowerSeries ℤ).map (Int.castRingHom K)) =
      ((p.map (Int.castRingHom K) : K[X]) : PowerSeries K) := by
  ext k
  rw [PowerSeries.coeff_map, Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.coeff_map]

private theorem poly_eq_of_coe_ps_eq {R : Type*} [CommRing R] {p q : R[X]}
    (h : (p : PowerSeries R) = (q : PowerSeries R)) : p = q := by
  ext k
  simpa [Polynomial.coeff_coe] using congrArg (PowerSeries.coeff k) h

private theorem qMetallicP_coe_ps (n : ℕ) :
    (qMetallicP n : PowerSeries ℤ) =
      (qMetallicR n : PowerSeries ℤ) ^ 2 + 4 * PowerSeries.X := by
  rw [qMetallicP_def, Polynomial.coe_add, Polynomial.coe_pow, Polynomial.coe_mul,
    Polynomial.coe_X, poly_coe_four]

private theorem derivative_qMetallicP_coe_ps (n : ℕ) :
    d⁄dX (qMetallicP n : PowerSeries ℤ) =
      2 * (qMetallicR n : PowerSeries ℤ) * d⁄dX (qMetallicR n : PowerSeries ℤ) + 4 := by
  rw [qMetallicP_coe_ps, map_add, PowerSeries.derivative_pow,
    show (4 : PowerSeries ℤ) * PowerSeries.X = PowerSeries.C 4 * PowerSeries.X by rw [map_ofNat],
    Derivation.leibniz, PowerSeries.derivative_C, PowerSeries.derivative_X]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, smul_eq_mul, mul_zero, mul_one,
    map_ofNat]
  ring

private theorem qMetallicI_ne_zero {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ}
    (hn : 1 ≤ n) :
    let Rp : R[X] := (qMetallicR n).map (Int.castRingHom R)
    Rp - 2 * Polynomial.X * Polynomial.derivative Rp ≠ 0 := by
  intro Rp h0
  have hc := congrArg (fun p : R[X] ↦ p.coeff 0) h0
  have hx0 : (2 * Polynomial.X * Polynomial.derivative Rp).coeff 0 = 0 := by
    rw [mul_assoc, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_mul_zero, mul_zero]
  dsimp only [Rp] at hc
  rw [Polynomial.coeff_sub, hx0, sub_zero, Polynomial.coeff_zero, Polynomial.coeff_map,
    coeff_qMetallicR_zero hn, map_neg, map_one, neg_eq_zero] at hc
  exact one_ne_zero hc

/-! ### Proposition 3.1: Convolution Recurrences -/

/-- Proposition 3.1(i) (`\label{rec1}`, L656–662): initial values and convolution recurrence for
`κ_l(φ_1)`. -/
theorem qMetallicCoeff_one_rec :
    qMetallicCoeff 1 0 = 1 ∧ qMetallicCoeff 1 1 = 0 ∧
    ∀ l : ℕ, 2 ≤ l →
      qMetallicCoeff 1 l =
        qMetallicCoeff 1 (l - 1) + qMetallicCoeff 1 (l - 2) -
          ∑ i ∈ Finset.range l, qMetallicCoeff 1 i * qMetallicCoeff 1 (l - 1 - i) := by
  refine ⟨qMetallicCoeff_lt le_rfl (by omega), qMetallicCoeff_Ico le_rfl le_rfl (by omega),
    fun l hl ↦ ?_⟩
  have hq := congrArg (PowerSeries.coeff l) (qMetallicSeries_quadratic_eq (n := 1) le_rfl)
  rw [coeff_X_mul_sq_qMetallicSeries 1 (by omega), qMetallicR_one] at hq
  simp only [Polynomial.coe_add, Polynomial.coe_neg, Polynomial.coe_one, Polynomial.coe_X,
    Polynomial.coe_pow, add_mul, neg_mul, one_mul, map_add, map_neg, PowerSeries.coeff_one,
    show l ≠ 0 by omega, ↓reduceIte, add_zero] at hq
  rw [show PowerSeries.X * qMetallicSeries 1 = PowerSeries.X ^ 1 * qMetallicSeries 1 by
      rw [pow_one],
    coeff_X_pow_mul_ps 1 l, coeff_X_pow_mul_ps 2 l] at hq
  simp only [show 1 ≤ l by omega, hl, ↓reduceIte, ← qMetallicCoeff_def] at hq
  linarith

/-- Proposition 3.1(ii) (`\label{rec1}`, L663–669): initial values and convolution recurrence for
`κ_l(φ_2)`. -/
theorem qMetallicCoeff_two_rec :
    qMetallicCoeff 2 0 = 1 ∧ qMetallicCoeff 2 1 = 1 ∧ qMetallicCoeff 2 2 = 0 ∧
    ∀ l : ℕ, 3 ≤ l →
      qMetallicCoeff 2 l =
        2 * qMetallicCoeff 2 (l - 1) + qMetallicCoeff 2 (l - 3) -
          ∑ i ∈ Finset.range l, qMetallicCoeff 2 i * qMetallicCoeff 2 (l - 1 - i) := by
  refine ⟨qMetallicCoeff_lt (by omega) (by omega), qMetallicCoeff_lt (by omega) (by omega),
    qMetallicCoeff_Ico (by omega) le_rfl (by omega), fun l hl ↦ ?_⟩
  have hq := congrArg (PowerSeries.coeff l) (qMetallicSeries_quadratic_eq (n := 2) (by omega))
  rw [coeff_X_mul_sq_qMetallicSeries 2 (by omega), qMetallicR_two] at hq
  simp only [Polynomial.coe_add, Polynomial.coe_neg, Polynomial.coe_one, Polynomial.coe_mul,
    Polynomial.coe_X, Polynomial.coe_pow, poly_coe_two, add_mul, neg_mul, one_mul, map_add,
    map_neg, PowerSeries.coeff_one, show l ≠ 0 by omega, ↓reduceIte, add_zero] at hq
  rw [mul_assoc (2 : PowerSeries ℤ),
    show (2 : PowerSeries ℤ) = PowerSeries.C 2 by rw [map_ofNat], PowerSeries.coeff_C_mul,
    show PowerSeries.X * qMetallicSeries 2 = PowerSeries.X ^ 1 * qMetallicSeries 2 by rw [pow_one],
    coeff_X_pow_mul_ps 1 l, coeff_X_pow_mul_ps 3 l] at hq
  simp only [show 1 ≤ l by omega, hl, ↓reduceIte, ← qMetallicCoeff_def] at hq
  linarith

/-- Proposition 3.1(iii) (`\label{rec1}`, L670–677): initial values and convolution recurrence for
`κ_l(φ_n)` when `n ≥ 3`. -/
theorem qMetallicCoeff_rec {n : ℕ} (hn : 3 ≤ n) :
    (∀ j : ℕ, j < n → qMetallicCoeff n j = 1) ∧ qMetallicCoeff n n = 0 ∧
    ∀ l : ℕ, n + 1 ≤ l →
      qMetallicCoeff n l =
        2 * qMetallicCoeff n (l - 1) +
          (∑ j ∈ Finset.Icc 2 (n - 1), qMetallicCoeff n (l - j)) +
          qMetallicCoeff n (l - (n + 1)) -
          ∑ i ∈ Finset.range l, qMetallicCoeff n i * qMetallicCoeff n (l - 1 - i) := by
  have hn1 : 1 ≤ n := by omega
  refine ⟨fun _ hj ↦ qMetallicCoeff_lt hn1 hj, qMetallicCoeff_Ico hn1 le_rfl (by omega),
    fun l hl ↦ ?_⟩
  have hq := congrArg (PowerSeries.coeff l) (qMetallicSeries_quadratic_eq hn1)
  rw [coeff_X_mul_sq_qMetallicSeries n (by omega), qMetallicR_eq_sum (by omega)] at hq
  have hIco : Finset.Ico 2 n = Finset.Icc 2 (n - 1) := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [hIco] at hq
  have hcoe_sum :
      ((∑ j ∈ Finset.Icc 2 (n - 1), (Polynomial.X : ℤ[X]) ^ j : ℤ[X]) : PowerSeries ℤ) =
        ∑ j ∈ Finset.Icc 2 (n - 1), (PowerSeries.X : PowerSeries ℤ) ^ j := by
    have h := map_sum (Polynomial.coeToPowerSeries.ringHom (R := ℤ))
      (fun j ↦ (Polynomial.X : ℤ[X]) ^ j) (Finset.Icc 2 (n - 1))
    simpa only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_pow,
      Polynomial.coe_X] using h
  simp only [Polynomial.coe_add, Polynomial.coe_neg, Polynomial.coe_one, Polynomial.coe_mul,
    Polynomial.coe_X, Polynomial.coe_pow, poly_coe_two, hcoe_sum, add_mul, neg_mul, one_mul,
    Finset.sum_mul, map_add, map_neg, map_sum, PowerSeries.coeff_one, show l ≠ 0 by omega,
    ↓reduceIte, add_zero] at hq
  have h2 : PowerSeries.coeff l (2 * PowerSeries.X * qMetallicSeries n) =
      2 * qMetallicCoeff n (l - 1) := by
    rw [mul_assoc, show (2 : PowerSeries ℤ) = PowerSeries.C 2 by rw [map_ofNat],
      PowerSeries.coeff_C_mul,
      show PowerSeries.X * qMetallicSeries n = PowerSeries.X ^ 1 * qMetallicSeries n by
        rw [pow_one], coeff_X_pow_mul_ps 1 l, ite_eq_left (by omega), qMetallicCoeff_def]
  have hsum : ∑ j ∈ Finset.Icc 2 (n - 1),
        PowerSeries.coeff l (PowerSeries.X ^ j * qMetallicSeries n) =
      ∑ j ∈ Finset.Icc 2 (n - 1), qMetallicCoeff n (l - j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [coeff_X_pow_mul_ps j l, ite_eq_left (by omega), qMetallicCoeff_def]
  rw [h2, hsum, coeff_X_pow_mul_ps (n + 1) l, ite_eq_left hl] at hq
  simp only [← qMetallicCoeff_def] at hq
  linarith

/-- Uniqueness for Proposition 3.1(i): the initial values and convolution recurrence determine
`κ_l(φ_1)` uniquely. -/
theorem qMetallicCoeff_one_unique {c : ℕ → ℤ} (h0 : c 0 = 1) (h1 : c 1 = 0)
    (hrec : ∀ l : ℕ, 2 ≤ l →
      c l = c (l - 1) + c (l - 2) - ∑ i ∈ Finset.range l, c i * c (l - 1 - i)) :
    c = qMetallicCoeff 1 := by
  obtain ⟨hq0, hq1, hqrec⟩ := qMetallicCoeff_one_rec
  funext l
  induction l using Nat.strongRecOn with
  | ind l ih =>
    rcases (show l = 0 ∨ l = 1 ∨ 2 ≤ l by omega) with rfl | rfl | hl
    · rw [h0, hq0]
    · rw [h1, hq1]
    · rw [hrec l hl, hqrec l hl, ih (l - 1) (by omega), ih (l - 2) (by omega)]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi; rw [ih i hi, ih (l - 1 - i) (by omega)]

/-- Uniqueness for Proposition 3.1(ii): the initial values and convolution recurrence determine
`κ_l(φ_2)` uniquely. -/
theorem qMetallicCoeff_two_unique {c : ℕ → ℤ} (h0 : c 0 = 1) (h1 : c 1 = 1) (h2 : c 2 = 0)
    (hrec : ∀ l : ℕ, 3 ≤ l →
      c l = 2 * c (l - 1) + c (l - 3) - ∑ i ∈ Finset.range l, c i * c (l - 1 - i)) :
    c = qMetallicCoeff 2 := by
  obtain ⟨hq0, hq1, hq2, hqrec⟩ := qMetallicCoeff_two_rec
  funext l
  induction l using Nat.strongRecOn with
  | ind l ih =>
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ 3 ≤ l by omega) with rfl | rfl | rfl | hl
    · rw [h0, hq0]
    · rw [h1, hq1]
    · rw [h2, hq2]
    · rw [hrec l hl, hqrec l hl, ih (l - 1) (by omega), ih (l - 3) (by omega)]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi; rw [ih i hi, ih (l - 1 - i) (by omega)]

/-- Uniqueness for Proposition 3.1(iii): for `n ≥ 3`, the initial values and convolution recurrence
determine `κ_l(φ_n)` uniquely. -/
theorem qMetallicCoeff_unique {n : ℕ} (hn : 3 ≤ n) {c : ℕ → ℤ}
    (hlt : ∀ j : ℕ, j < n → c j = 1) (hn0 : c n = 0)
    (hrec : ∀ l : ℕ, n + 1 ≤ l →
      c l = 2 * c (l - 1) + (∑ j ∈ Finset.Icc 2 (n - 1), c (l - j)) + c (l - (n + 1)) -
        ∑ i ∈ Finset.range l, c i * c (l - 1 - i)) :
    c = qMetallicCoeff n := by
  obtain ⟨hqlt, hqn0, hqrec⟩ := qMetallicCoeff_rec hn
  funext l
  induction l using Nat.strongRecOn with
  | ind l ih =>
    rcases (show l < n ∨ l = n ∨ n + 1 ≤ l by omega) with h | rfl | hl
    · rw [hlt l h, hqlt l h]
    · rw [hn0, hqn0]
    · rw [hrec l hl, hqrec l hl, ih (l - 1) (by omega), ih (l - (n + 1)) (by omega)]
      have h1 : ∑ j ∈ Finset.Icc 2 (n - 1), c (l - j) =
          ∑ j ∈ Finset.Icc 2 (n - 1), qMetallicCoeff n (l - j) :=
        Finset.sum_congr rfl fun j hj ↦ ih (l - j) (by rw [Finset.mem_Icc] at hj; omega)
      have h2 : ∑ i ∈ Finset.range l, c i * c (l - 1 - i) =
          ∑ i ∈ Finset.range l, qMetallicCoeff n i * qMetallicCoeff n (l - 1 - i) :=
        Finset.sum_congr rfl fun i hi ↦ by
          rw [Finset.mem_range] at hi; rw [ih i hi, ih (l - 1 - i) (by omega)]
      rw [h1, h2]

/-! ### Proposition 3.4: ODEs, Uniqueness, `D`-Finiteness, and Order-1 Non-Homogeneity -/

private theorem two_mul_X_sub_R_sq {n : ℕ} (hn : 1 ≤ n) :
    (2 * PowerSeries.X * qMetallicSeries n - (qMetallicR n : PowerSeries ℤ)) ^ 2 =
      (qMetallicP n : PowerSeries ℤ) := by
  rw [qMetallicP_coe_ps]
  linear_combination 4 * PowerSeries.X * qMetallicSeries_quadratic_eq hn

/-- Proposition 3.4, first ODE form (L792) in `ℤ⟦X⟧`:
`4 q P_n Φ_n' + (4 P_n - 2 q P_n') Φ_n + R_n P_n' - 2 P_n R_n' = 0`. -/
theorem qMetallicSeries_ode_P {n : ℕ} (hn : 1 ≤ n) :
    4 * PowerSeries.X * (qMetallicP n : PowerSeries ℤ) * d⁄dX (qMetallicSeries n) +
      (4 * (qMetallicP n : PowerSeries ℤ) -
        2 * PowerSeries.X * d⁄dX (qMetallicP n : PowerSeries ℤ)) * qMetallicSeries n +
      (qMetallicR n : PowerSeries ℤ) * d⁄dX (qMetallicP n : PowerSeries ℤ) -
      2 * (qMetallicP n : PowerSeries ℤ) * d⁄dX (qMetallicR n : PowerSeries ℤ) = 0 := by
  have hode := PowerSeries.linearODE_of_sub_sq_eq (two_mul_X_sub_R_sq hn)
  have hd2X : d⁄dX (2 * PowerSeries.X : PowerSeries ℤ) = 2 := by
    rw [show (2 : PowerSeries ℤ) * PowerSeries.X = PowerSeries.C 2 * PowerSeries.X by
      rw [map_ofNat], Derivation.leibniz, PowerSeries.derivative_C, PowerSeries.derivative_X]
    simp
  rw [hd2X] at hode
  linear_combination hode

/-- Proposition 3.4, second ODE form (L796) in `ℤ⟦X⟧`:
`q (R_n^2 + 4 q) Φ_n' + (R_n^2 - q R_n R_n' + 2 q) Φ_n + R_n - 2 q R_n' = 0`. -/
theorem qMetallicSeries_ode_R {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.X * ((qMetallicR n : PowerSeries ℤ) ^ 2 + 4 * PowerSeries.X) *
        d⁄dX (qMetallicSeries n) +
      ((qMetallicR n : PowerSeries ℤ) ^ 2 -
        PowerSeries.X * (qMetallicR n : PowerSeries ℤ) * d⁄dX (qMetallicR n : PowerSeries ℤ) +
        2 * PowerSeries.X) * qMetallicSeries n +
      (qMetallicR n : PowerSeries ℤ) -
      2 * PowerSeries.X * d⁄dX (qMetallicR n : PowerSeries ℤ) = 0 := by
  have hode := qMetallicSeries_ode_P hn
  rw [derivative_qMetallicP_coe_ps n, qMetallicP_coe_ps n] at hode
  have h4 : (4 : PowerSeries ℤ) *
      (PowerSeries.X * ((qMetallicR n : PowerSeries ℤ) ^ 2 + 4 * PowerSeries.X) *
          d⁄dX (qMetallicSeries n) +
        ((qMetallicR n : PowerSeries ℤ) ^ 2 -
          PowerSeries.X * (qMetallicR n : PowerSeries ℤ) * d⁄dX (qMetallicR n : PowerSeries ℤ) +
          2 * PowerSeries.X) * qMetallicSeries n +
        (qMetallicR n : PowerSeries ℤ) -
        2 * PowerSeries.X * d⁄dX (qMetallicR n : PowerSeries ℤ)) = 0 := by
    linear_combination hode
  have h4ne : (4 : PowerSeries ℤ) ≠ 0 := fun h ↦ by
    have hc := congrArg PowerSeries.constantCoeff h
    rw [map_ofNat, map_zero] at hc
    norm_num at hc
  exact (mul_eq_zero.mp h4).resolve_left h4ne

/-- Proposition 3.4, first ODE form (L792) in `K⟦X⟧`. -/
theorem qMetallicSeries_map_ode_P {K : Type*} [CommRing K] {n : ℕ} (hn : 1 ≤ n) :
    let Φ : PowerSeries K := (qMetallicSeries n).map (Int.castRingHom K)
    let P : PowerSeries K := ((qMetallicP n).map (Int.castRingHom K) : PowerSeries K)
    let R : PowerSeries K := ((qMetallicR n).map (Int.castRingHom K) : PowerSeries K)
    4 * PowerSeries.X * P * d⁄dX Φ + (4 * P - 2 * PowerSeries.X * d⁄dX P) * Φ +
      R * d⁄dX P - 2 * P * d⁄dX R = 0 := by
  intro Φ P R
  have hm := congrArg (PowerSeries.map (Int.castRingHom K)) (qMetallicSeries_ode_P hn)
  simpa only [map_sub, map_add, map_mul, map_ofNat, map_zero, PowerSeries.map_X,
    ← PowerSeries.derivative_map, map_coe_poly] using hm

/-- Proposition 3.4, second ODE form (L796) in `K⟦X⟧`. -/
theorem qMetallicSeries_map_ode_R {K : Type*} [CommRing K] {n : ℕ} (hn : 1 ≤ n) :
    let Φ : PowerSeries K := (qMetallicSeries n).map (Int.castRingHom K)
    let R : PowerSeries K := ((qMetallicR n).map (Int.castRingHom K) : PowerSeries K)
    PowerSeries.X * (R ^ 2 + 4 * PowerSeries.X) * d⁄dX Φ +
      (R ^ 2 - PowerSeries.X * R * d⁄dX R + 2 * PowerSeries.X) * Φ +
      R - 2 * PowerSeries.X * d⁄dX R = 0 := by
  intro Φ R
  have hm := congrArg (PowerSeries.map (Int.castRingHom K)) (qMetallicSeries_ode_R hn)
  simpa only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_zero, PowerSeries.map_X,
    ← PowerSeries.derivative_map, map_coe_poly] using hm

/-- Uniqueness characterization in Proposition 3.4 (L792): any `Ψ : PowerSeries K` satisfying the
first-order ODE with `Ψ(0) = 1` equals `Φ_n`. -/
theorem qMetallicSeries_unique_ode_P {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) {Ψ : PowerSeries K} (hΨ0 : PowerSeries.constantCoeff Ψ = 1)
    (hode :
      let P : PowerSeries K := ((qMetallicP n).map (Int.castRingHom K) : PowerSeries K)
      let R : PowerSeries K := ((qMetallicR n).map (Int.castRingHom K) : PowerSeries K)
      4 * PowerSeries.X * P * d⁄dX Ψ + (4 * P - 2 * PowerSeries.X * d⁄dX P) * Ψ +
        R * d⁄dX P - 2 * P * d⁄dX R = 0) :
    Ψ = (qMetallicSeries n).map (Int.castRingHom K) := by
  set Φ : PowerSeries K := (qMetallicSeries n).map (Int.castRingHom K)
  set P : PowerSeries K := ((qMetallicP n).map (Int.castRingHom K) : PowerSeries K)
  set Δ : PowerSeries K := Ψ - Φ
  have hΦode := qMetallicSeries_map_ode_P (K := K) hn
  dsimp only at hode hΦode
  have hΔode : 4 * P * (PowerSeries.X * d⁄dX Δ) + (4 * P - 2 * PowerSeries.X * d⁄dX P) * Δ = 0 := by
    have hd : d⁄dX Δ = d⁄dX Ψ - d⁄dX Φ := map_sub _ Ψ Φ
    linear_combination hode - hΦode + 4 * PowerSeries.X * P * hd
  have hΔ0 : PowerSeries.coeff 0 Δ = 0 := by
    rw [map_sub, PowerSeries.coeff_zero_eq_constantCoeff_apply, hΨ0, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_qMetallicSeries hn]
    simp
  have hP0 : PowerSeries.coeff 0 P = 1 := by
    dsimp only [P]
    rw [Polynomial.coeff_coe, Polynomial.coeff_map, coeff_qMetallicP_zero hn, map_one]
  have hΔ_zero : ∀ l : ℕ, PowerSeries.coeff l Δ = 0 := by
    intro l
    induction l using Nat.strongRecOn with
    | ind l ih =>
      rcases l with _ | m
      · exact hΔ0
      · have hc := congrArg (PowerSeries.coeff (m + 1)) hΔode
        rw [map_add, map_zero] at hc
        have ht1 : PowerSeries.coeff (m + 1) (4 * P * (PowerSeries.X * d⁄dX Δ)) =
            PowerSeries.coeff 0 (4 * P) * ((m + 1 : K) * PowerSeries.coeff (m + 1) Δ) := by
          rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun a b ↦ PowerSeries.coeff a (4 * P) * PowerSeries.coeff b (PowerSeries.X * d⁄dX Δ)),
            Finset.sum_range_succ']
          have hz : ∑ k ∈ Finset.range (m + 1), PowerSeries.coeff (k + 1) (4 * P) *
              PowerSeries.coeff (m + 1 - (k + 1)) (PowerSeries.X * d⁄dX Δ) = 0 :=
            Finset.sum_eq_zero fun k hk ↦ by
              rw [Finset.mem_range] at hk
              rw [coeff_X_mul_derivative_ps, ih (m + 1 - (k + 1)) (by omega), mul_zero, mul_zero]
          rw [hz, zero_add, Nat.sub_zero, coeff_X_mul_derivative_ps]; push_cast; ring
        have ht2 : PowerSeries.coeff (m + 1) ((4 * P - 2 * PowerSeries.X * d⁄dX P) * Δ) =
            PowerSeries.coeff 0 (4 * P - 2 * PowerSeries.X * d⁄dX P) *
              PowerSeries.coeff (m + 1) Δ := by
          rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun a b ↦ PowerSeries.coeff a (4 * P - 2 * PowerSeries.X * d⁄dX P) *
              PowerSeries.coeff b Δ), Finset.sum_range_succ']
          have hz : ∑ k ∈ Finset.range (m + 1),
              PowerSeries.coeff (k + 1) (4 * P - 2 * PowerSeries.X * d⁄dX P) *
                PowerSeries.coeff (m + 1 - (k + 1)) Δ = 0 :=
            Finset.sum_eq_zero fun k hk ↦ by
              rw [Finset.mem_range] at hk; rw [ih (m + 1 - (k + 1)) (by omega), mul_zero]
          rw [hz, zero_add, Nat.sub_zero]
        have hc0 : PowerSeries.coeff 0 (4 * P) = 4 := by
          rw [show (4 : PowerSeries K) = PowerSeries.C 4 by rw [map_ofNat],
            PowerSeries.coeff_C_mul, hP0, mul_one]
        have hd0 : PowerSeries.coeff 0 (4 * P - 2 * PowerSeries.X * d⁄dX P) = 4 := by
          rw [map_sub, hc0, mul_assoc,
            show (2 : PowerSeries K) = PowerSeries.C 2 by rw [map_ofNat],
            PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, mul_zero, sub_zero]
        rw [ht1, ht2, hc0, hd0] at hc
        have hfac : ((4 * (m + 2) : ℕ) : K) * PowerSeries.coeff (m + 1) Δ = 0 := by
          calc ((4 * (m + 2) : ℕ) : K) * PowerSeries.coeff (m + 1) Δ
              = 4 * ((m + 1 : K) * PowerSeries.coeff (m + 1) Δ) +
                  4 * PowerSeries.coeff (m + 1) Δ := by push_cast; ring
            _ = 0 := hc
        exact (mul_eq_zero.mp hfac).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  exact sub_eq_zero.mp (PowerSeries.ext hΔ_zero)

/-- Uniqueness characterization in Proposition 3.4 for the second ODE form (L796) in `K⟦X⟧`. -/
theorem qMetallicSeries_unique_ode_R {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) {Ψ : PowerSeries K} (hΨ0 : PowerSeries.constantCoeff Ψ = 1)
    (hode :
      let R : PowerSeries K := ((qMetallicR n).map (Int.castRingHom K) : PowerSeries K)
      PowerSeries.X * (R ^ 2 + 4 * PowerSeries.X) * d⁄dX Ψ +
        (R ^ 2 - PowerSeries.X * R * d⁄dX R + 2 * PowerSeries.X) * Ψ +
        R - 2 * PowerSeries.X * d⁄dX R = 0) :
    Ψ = (qMetallicSeries n).map (Int.castRingHom K) := by
  refine qMetallicSeries_unique_ode_P hn hΨ0 ?_
  dsimp only at hode ⊢
  set R : PowerSeries K := ((qMetallicR n).map (Int.castRingHom K) : PowerSeries K)
  have hP : ((qMetallicP n).map (Int.castRingHom K) : PowerSeries K) =
      R ^ 2 + 4 * PowerSeries.X := by
    have hm := congrArg (PowerSeries.map (Int.castRingHom K)) (qMetallicP_coe_ps n)
    simpa only [map_add, map_pow, map_mul, map_ofNat, PowerSeries.map_X, map_coe_poly] using hm
  have hdP : d⁄dX ((qMetallicP n).map (Int.castRingHom K) : PowerSeries K) =
      2 * R * d⁄dX R + 4 := by
    have hm := congrArg (PowerSeries.map (Int.castRingHom K)) (derivative_qMetallicP_coe_ps n)
    simpa only [map_add, map_mul, map_ofNat, ← PowerSeries.derivative_map,
      map_coe_poly] using hm
  rw [hdP, hP]
  linear_combination 4 * hode

/-- Proposition 3.4 (`D`-finiteness): for every `n ≥ 1`, the power series `Φ_n` in `K⟦X⟧` is
`D`-finite over `k` (satisfying a homogeneous linear differential equation of order `2` with
polynomial coefficients in `k[X]`). -/
theorem qMetallicSeries_isDFinite {k K : Type*} [Field k] [CommRing K] [Algebra k K]
    {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.IsDFinite k ((qMetallicSeries n).map (Int.castRingHom K)) := by
  set Φ : PowerSeries K := (qMetallicSeries n).map (Int.castRingHom K)
  set Rp : k[X] := (qMetallicR n).map (Int.castRingHom k)
  set A : k[X] := Polynomial.X * (Rp ^ 2 + 4 * Polynomial.X)
  set B : k[X] := Rp ^ 2 - Polynomial.X * Rp * Polynomial.derivative Rp + 2 * Polynomial.X
  set I : k[X] := Rp - 2 * Polynomial.X * Polynomial.derivative Rp
  have hmapR : Rp.map (algebraMap k K) = (qMetallicR n).map (Int.castRingHom K) := by
    rw [Polynomial.map_map]
    congr 1
    exact RingHom.ext_int _ _
  have hsmul : ∀ (p : k[X]) (f : PowerSeries K),
      p • f = ((p.map (algebraMap k K) : K[X]) : PowerSeries K) * f := fun p f ↦ by
    rw [Algebra.smul_def, PowerSeries.algebraMap_apply', ← Polynomial.polynomial_map_coe]
  have halg : ∀ (p : k[X]),
      algebraMap k[X] (PowerSeries K) p =
        ((p.map (algebraMap k K) : K[X]) : PowerSeries K) := fun p ↦ by
    rw [PowerSeries.algebraMap_apply', ← Polynomial.polynomial_map_coe]
  have hode1 : A • d⁄dX Φ + B • Φ + algebraMap k[X] (PowerSeries K) I = 0 := by
    have hR := qMetallicSeries_map_ode_R (K := K) hn
    dsimp only at hR
    rw [hsmul, hsmul, halg]
    simp only [A, B, I, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat, ← Polynomial.derivative_map,
      hmapR, Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_pow,
      Polynomial.coe_X, poly_coe_two, poly_coe_four, ← derivative_coe_poly]
    linear_combination hR
  have hode2 : A • (d⁄dX)^[2] Φ + (Polynomial.derivative A + B) • d⁄dX Φ +
      Polynomial.derivative B • Φ +
      algebraMap k[X] (PowerSeries K) (Polynomial.derivative I) = 0 := by
    have hd := congrArg d⁄dX hode1
    rw [map_zero, map_add, map_add, PowerSeries.derivative_polynomial_smul,
      PowerSeries.derivative_polynomial_smul, PowerSeries.derivative_algebraMap_polynomial] at hd
    rw [Function.iterate_succ_apply', Function.iterate_one, add_smul]
    linear_combination hd
  have hhom : (I * A) • (d⁄dX)^[2] Φ +
      (I * (Polynomial.derivative A + B) - Polynomial.derivative I * A) • d⁄dX Φ +
      (I * Polynomial.derivative B - Polynomial.derivative I * B) • Φ = 0 := by
    have h1 := congrArg (fun f : PowerSeries K ↦ I • f) hode2
    have h2 := congrArg (fun f : PowerSeries K ↦ Polynomial.derivative I • f) hode1
    simp only [smul_add, smul_zero, smul_smul] at h1 h2
    have hcancel : I • algebraMap k[X] (PowerSeries K) (Polynomial.derivative I) =
        Polynomial.derivative I • algebraMap k[X] (PowerSeries K) I := by
      rw [Algebra.smul_def, Algebra.smul_def, mul_comm]
    simp only [sub_smul]
    linear_combination h1 - h2 - hcancel
  have hP_ne : Rp ^ 2 + 4 * Polynomial.X ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun p : k[X] ↦ p.coeff 0) h0
    dsimp only [Rp] at hc
    rw [sq, Polynomial.coeff_add, Polynomial.mul_coeff_zero, Polynomial.coeff_map,
      coeff_qMetallicR_zero hn, map_neg, map_one, neg_mul_neg, mul_one,
      Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_zero, mul_zero, add_zero,
      Polynomial.coeff_zero] at hc
    exact one_ne_zero hc
  have hIA_ne : I * A ≠ 0 :=
    mul_ne_zero (qMetallicI_ne_zero (R := k) hn) (mul_ne_zero Polynomial.X_ne_zero hP_ne)
  rw [PowerSeries.isDFinite_def]
  refine ⟨2, ![I * Polynomial.derivative B - Polynomial.derivative I * B,
    I * (Polynomial.derivative A + B) - Polynomial.derivative I * A, I * A], by simpa using hIA_ne,
    ?_⟩
  rw [Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.val_zero, Fin.val_one, Fin.val_two, Function.iterate_zero_apply, Function.iterate_one]
  linear_combination hhom

private theorem isCoprime_cyclotomic_qMetallicQ_rat {n : ℕ} (hn : 1 ≤ n) :
    IsCoprime (1 - Polynomial.X + Polynomial.X ^ 2 : ℚ[X])
      ((qMetallicQ n).map (Int.castRingHom ℚ)) := by
  refine IsRelPrime.isCoprime fun g hg1 hg2 ↦ ?_
  by_contra hgu
  have hgdeg : g.degree ≠ 0 := Polynomial.isUnit_iff_degree_eq_zero.not.mp hgu
  have hmap_deg : (g.map (algebraMap ℚ ℂ)).degree ≠ 0 := by
    rwa [Polynomial.degree_map_eq_of_injective (RingHom.injective (algebraMap ℚ ℂ))]
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (g.map (algebraMap ℚ ℂ)) hmap_deg
  have hz1 : 1 - z + z ^ 2 = 0 := by
    have hr := dvd_trans (Polynomial.dvd_iff_isRoot.mpr hz)
      (Polynomial.map_dvd (algebraMap ℚ ℂ) hg1)
    have hev := Polynomial.IsRoot.def.mp (Polynomial.dvd_iff_isRoot.mp hr)
    simpa only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X,
      Polynomial.map_pow, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_X, Polynomial.eval_pow] using hev
  have hz2 : evalQ n z = 0 := by
    have hr := dvd_trans (Polynomial.dvd_iff_isRoot.mpr hz)
      (Polynomial.map_dvd (algebraMap ℚ ℂ) hg2)
    have hev := Polynomial.IsRoot.def.mp (Polynomial.dvd_iff_isRoot.mp hr)
    rw [Polynomial.map_map,
      RingHom.ext_int ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℂ),
      Polynomial.eval_map, ← RingHom.ext_int (algebraMap ℤ ℂ) (Int.castRingHom ℂ),
      ← Polynomial.aeval_def, ← evalQ_def] at hev
    exact hev
  exact evalQ_ne_zero_of_cyclotomic hn hz1 hz2

private theorem exists_int_poly_mul_nat_eq (p : ℚ[X]) :
    ∃ (d : ℕ) (q : ℤ[X]), 0 < d ∧ Polynomial.C (d : ℚ) * p = q.map (Int.castRingHom ℚ) := by
  let d : ℕ := ∏ i ∈ p.support, (p.coeff i).den
  have hd : 0 < d := Finset.prod_pos fun i _ ↦ (p.coeff i).den_pos
  refine ⟨d, ∑ i ∈ p.support, Polynomial.monomial i
    (((d / (p.coeff i).den : ℕ) : ℤ) * (p.coeff i).num), hd, ?_⟩
  ext k
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial_apply, Finset.sum_ite_eq']
  split_ifs with hk
  · have hdvd : (p.coeff k).den ∣ d := Finset.dvd_prod_of_mem _ hk
    have hden : ((p.coeff k).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (p.coeff k).den_ne_zero
    rw [eq_intCast]
    calc (d : ℚ) * p.coeff k
        = (((d / (p.coeff k).den : ℕ) * (p.coeff k).den : ℕ) : ℚ) * p.coeff k := by
          rw [Nat.div_mul_cancel hdvd]
      _ = ((d / (p.coeff k).den : ℕ) : ℚ) * ((p.coeff k).den : ℚ) *
            (((p.coeff k).num : ℚ) / ((p.coeff k).den : ℚ)) := by
          push_cast; rw [Rat.num_div_den]
      _ = (((d / (p.coeff k).den : ℕ) : ℤ) * (p.coeff k).num : ℤ) := by
          rw [mul_assoc, mul_div_cancel₀ _ hden]; push_cast; rfl
  · rw [Polynomial.notMem_support_iff.mp hk, mul_zero, map_zero]

private theorem exists_int_bezout_cyclotomic_qMetallicQ {n : ℕ} (hn : 1 ≤ n) :
    ∃ (d : ℕ) (U₀ V₀ : ℤ[X]), 0 < d ∧
      U₀ * (1 - Polynomial.X + Polynomial.X ^ 2) + V₀ * qMetallicQ n =
        Polynomial.C (d : ℤ) := by
  obtain ⟨u, v, huv⟩ := isCoprime_cyclotomic_qMetallicQ_rat hn
  obtain ⟨d₁, U₁, hd₁, hU₁⟩ := exists_int_poly_mul_nat_eq u
  obtain ⟨d₂, V₁, hd₂, hV₁⟩ := exists_int_poly_mul_nat_eq v
  refine ⟨d₁ * d₂, Polynomial.C (d₂ : ℤ) * U₁, Polynomial.C (d₁ : ℤ) * V₁,
    Nat.mul_pos hd₁ hd₂, ?_⟩
  refine Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective ?_
  have hc6 : (1 - Polynomial.X + Polynomial.X ^ 2 : ℤ[X]).map (Int.castRingHom ℚ) =
      (1 - Polynomial.X + Polynomial.X ^ 2 : ℚ[X]) := by
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_one,
      Polynomial.map_X, Polynomial.map_pow]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hc6, ← hU₁, ← hV₁]
  simp only [eq_intCast, Int.cast_natCast]
  calc Polynomial.C (d₂ : ℚ) * (Polynomial.C (d₁ : ℚ) * u) *
        (1 - Polynomial.X + Polynomial.X ^ 2) +
      Polynomial.C (d₁ : ℚ) * (Polynomial.C (d₂ : ℚ) * v) *
        (qMetallicQ n).map (Int.castRingHom ℚ)
      = (Polynomial.C (d₁ : ℚ) * Polynomial.C (d₂ : ℚ)) *
          (u * (1 - Polynomial.X + Polynomial.X ^ 2) +
            v * (qMetallicQ n).map (Int.castRingHom ℚ)) := by ring
    _ = Polynomial.C ((d₁ * d₂ : ℕ) : ℚ) := by
        rw [huv, mul_one, ← Polynomial.C_mul, ← Nat.cast_mul]

private theorem rootMultiplicity_eq_one_of_eval_zero_deriv_ne {F : Type*} [Field F]
    {f : F[X]} {ζ : F} (hf0 : f.eval ζ = 0) (hfd : (Polynomial.derivative f).eval ζ ≠ 0) :
    f.rootMultiplicity ζ = 1 := by
  have hfne : f ≠ 0 := fun h ↦ by simp [h] at hfd
  have hge1 : 1 ≤ f.rootMultiplicity ζ :=
    Nat.succ_le_of_lt ((Polynomial.rootMultiplicity_pos hfne).mpr hf0)
  have hlt2 : ¬ 2 ≤ f.rootMultiplicity ζ := by
    intro h2
    obtain ⟨g, hg⟩ := (Polynomial.le_rootMultiplicity_iff hfne).mp h2
    have hderiv := congrArg (fun p : F[X] ↦ (Polynomial.derivative p).eval ζ) hg
    simp only [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, Nat.cast_ofNat,
      Nat.add_one_sub_one, pow_one, mul_one, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      sub_self, zero_mul, mul_zero, zero_pow two_ne_zero, add_zero] at hderiv
    exact hfd hderiv
  omega

/-- Counterexample witness for Proposition 3.4 (`arXiv:2604.19898v2`, L790): for every `n ≥ 1`,
`Φ_n` is not `D`-finite of homogeneous order `1` over `K[X]` for any integral domain `K` of
characteristic `0`. -/
theorem qMetallicSeries_not_homog_order_one_ode {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∃ (A B : Polynomial K), A ≠ 0 ∧
      (A : PowerSeries K) * d⁄dX ((qMetallicSeries n).map (Int.castRingHom K)) +
        (B : PowerSeries K) * (qMetallicSeries n).map (Int.castRingHom K) = 0 := by
  rintro ⟨A, B, hAne, hAB⟩
  set Φ : PowerSeries K := (qMetallicSeries n).map (Int.castRingHom K)
  set Rp : K[X] := (qMetallicR n).map (Int.castRingHom K)
  set Pp : K[X] := (qMetallicP n).map (Int.castRingHom K)
  set C : K[X] := Polynomial.X * (Rp ^ 2 + 4 * Polynomial.X)
  set D : K[X] := Rp ^ 2 - Polynomial.X * Rp * Polynomial.derivative Rp + 2 * Polynomial.X
  set E : K[X] := Rp - 2 * Polynomial.X * Polynomial.derivative Rp
  have hCDE : (C : PowerSeries K) * d⁄dX Φ + (D : PowerSeries K) * Φ + (E : PowerSeries K) = 0 := by
    have hR := qMetallicSeries_map_ode_R (K := K) hn
    dsimp only at hR
    simp only [C, D, E, Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_sub,
      Polynomial.coe_pow, Polynomial.coe_X, poly_coe_two, poly_coe_four,
      ← derivative_coe_poly Rp]
    linear_combination hR
  set V : K[X] := C * B - A * D
  set U : K[X] := A * E
  have hVΦ : (V : PowerSeries K) * Φ = (U : PowerSeries K) := by
    simp only [V, U, Polynomial.coe_sub, Polynomial.coe_mul]
    linear_combination (C : PowerSeries K) * hAB - (A : PowerSeries K) * hCDE
  have hVne : V ≠ 0 := by
    intro hV0
    rw [hV0, Polynomial.coe_zero, zero_mul] at hVΦ
    have hU0 : U = 0 := poly_eq_of_coe_ps_eq (by simpa using hVΦ.symm)
    exact mul_ne_zero hAne (qMetallicI_ne_zero (R := K) hn) hU0
  have hsq_ps : (2 * PowerSeries.X * Φ - (Rp : PowerSeries K)) ^ 2 = (Pp : PowerSeries K) := by
    have hm := congrArg (PowerSeries.map (Int.castRingHom K)) (two_mul_X_sub_R_sq hn)
    simpa only [map_pow, map_sub, map_mul, map_ofNat, PowerSeries.map_X, map_coe_poly] using hm
  set S : K[X] := 2 * Polynomial.X * U - Rp * V
  have hSV : S ^ 2 = Pp * V ^ 2 := by
    refine poly_eq_of_coe_ps_eq ?_
    have hScoe : (S : PowerSeries K) =
        2 * PowerSeries.X * (U : PowerSeries K) - (Rp : PowerSeries K) * (V : PowerSeries K) := by
      simp only [S, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_X, poly_coe_two]
    rw [Polynomial.coe_pow, Polynomial.coe_mul, Polynomial.coe_pow, hScoe]
    calc (2 * PowerSeries.X * (U : PowerSeries K) - (Rp : PowerSeries K) * (V : PowerSeries K)) ^ 2
        = (V : PowerSeries K) ^ 2 * (2 * PowerSeries.X * Φ - (Rp : PowerSeries K)) ^ 2 := by
          rw [← hVΦ]; ring
      _ = (Pp : PowerSeries K) * (V : PowerSeries K) ^ 2 := by rw [hsq_ps]; ring
  let L := AlgebraicClosure (FractionRing K)
  have hKL_inj : Function.Injective (algebraMap K L) := by
    rw [IsScalarTower.algebraMap_eq K (FractionRing K) L]
    exact (RingHom.injective (algebraMap (FractionRing K) L)).comp
      (IsFractionRing.injective K (FractionRing K))
  set SL : L[X] := S.map (algebraMap K L)
  set VL : L[X] := V.map (algebraMap K L)
  set PL : L[X] := (qMetallicP n).map (Int.castRingHom L)
  set QL : L[X] := (qMetallicQ n).map (Int.castRingHom L)
  have hPL_eq : Pp.map (algebraMap K L) = PL := by
    rw [Polynomial.map_map]
    congr 1
    exact RingHom.ext_int _ _
  have hSVL : SL ^ 2 = PL * VL ^ 2 := by
    have hm := congrArg (Polynomial.map (algebraMap K L)) hSV
    simpa only [Polynomial.map_pow, Polynomial.map_mul, hPL_eq] using hm
  have hVL_ne : VL ≠ 0 := fun h0 ↦
    hVne ((Polynomial.map_eq_zero_iff hKL_inj).mp h0)
  have hc6_deg : (1 - Polynomial.X + Polynomial.X ^ 2 : L[X]).degree ≠ 0 := by
    intro h0
    have hc := Polynomial.degree_le_zero_iff.mp h0.le
    have h2 := congrArg (fun p : L[X] ↦ p.coeff 2) hc
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X,
      Polynomial.coeff_X_pow, Polynomial.coeff_C] at h2
    norm_num at h2
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (1 - Polynomial.X + Polynomial.X ^ 2 : L[X]) hc6_deg
  have hζ_cyc : 1 - ζ + ζ ^ 2 = 0 := by
    have hev := Polynomial.IsRoot.def.mp hζ
    simpa only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_X, Polynomial.eval_pow] using hev
  have hPL_fac : PL = (1 - Polynomial.X + Polynomial.X ^ 2 : L[X]) * QL := by
    have hm := congrArg (Polynomial.map (Int.castRingHom L)) (qMetallicP_eq_mul_qMetallicQ hn)
    simpa only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub,
      Polynomial.map_one, Polynomial.map_X, Polynomial.map_pow] using hm
  obtain ⟨d, U₀, V₀, hd, hbez⟩ := exists_int_bezout_cyclotomic_qMetallicQ hn
  have hQLζ : QL.eval ζ ≠ 0 := by
    intro hQ0
    have hm := congrArg (fun p : ℤ[X] ↦ (p.map (Int.castRingHom L)).eval ζ) hbez
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one,
      Polynomial.map_X, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_C] at hm
    simp only [eq_intCast, Int.cast_natCast] at hm
    have hQL_ev : ((qMetallicQ n).map (Int.castRingHom L)).eval ζ = 0 := hQ0
    rw [hζ_cyc, hQL_ev, mul_zero, mul_zero, add_zero] at hm
    exact Nat.cast_ne_zero.mpr hd.ne' hm.symm
  have hc6d : (-1 + 2 * ζ : L) ≠ 0 := fun h ↦ by
    have h3 : ((3 : ℕ) : L) = 0 := by
      calc ((3 : ℕ) : L) = 4 * (1 - ζ + ζ ^ 2) - (-1 + 2 * ζ) ^ 2 := by push_cast; ring
        _ = 0 := by rw [hζ_cyc, h]; ring
    exact Nat.cast_ne_zero.mpr (by omega) h3
  have hPζ : PL.eval ζ = 0 := by
    rw [hPL_fac, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X, hζ_cyc, zero_mul]
  have hc6_deriv : (Polynomial.derivative (1 - Polynomial.X + Polynomial.X ^ 2 : L[X])).eval ζ =
      -1 + 2 * ζ := by
    rw [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_X, Polynomial.derivative_sq, Polynomial.derivative_X]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_zero,
      Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_one]
    ring
  have hPdζ : (Polynomial.derivative PL).eval ζ ≠ 0 := by
    rw [hPL_fac, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_mul, hc6_deriv,
      show (1 - Polynomial.X + Polynomial.X ^ 2 : L[X]).eval ζ = 0 by
        simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_one,
          Polynomial.eval_X, Polynomial.eval_pow, hζ_cyc], zero_mul, add_zero]
    exact mul_ne_zero hc6d hQLζ
  have hPL_ne : PL ≠ 0 := fun h ↦ by simp [h] at hPdζ
  have hSL_ne : SL ≠ 0 := fun h0 ↦
    (mul_ne_zero hPL_ne (pow_ne_zero 2 hVL_ne)) (by rw [← hSVL, h0, zero_pow two_ne_zero])
  have hmult_eq := congrArg (fun p : L[X] ↦ p.rootMultiplicity ζ) hSVL
  rw [sq, sq, Polynomial.rootMultiplicity_mul (mul_ne_zero hSL_ne hSL_ne),
    Polynomial.rootMultiplicity_mul (mul_ne_zero hPL_ne (mul_ne_zero hVL_ne hVL_ne)),
    Polynomial.rootMultiplicity_mul (mul_ne_zero hVL_ne hVL_ne),
    rootMultiplicity_eq_one_of_eval_zero_deriv_ne hPζ hPdζ] at hmult_eq
  omega

/-! ### Theorem 3.2: Explicit `P`-Recurrences and Remarks 3.3(3) -/

/-- Unified `P`-recurrence of order `2n + 2` for `κ_l(φ_n)` (`n ≥ 1`, `l ≥ 2n + 2`):
`∑_{j=0}^{2n+2} (2l - 3j + 2) p_j κ_{l-j} = 0`. -/
theorem qMetallicCoeff_pRec_general {n : ℕ} (hn : 1 ≤ n) {l : ℕ} (hl : 2 * n + 2 ≤ l) :
    ∑ j ∈ Finset.range (2 * n + 3),
      (2 * (l : ℤ) - 3 * (j : ℤ) + 2) * (qMetallicP n).coeff j * qMetallicCoeff n (l - j) = 0 := by
  have hinhom_eq :
      (qMetallicR n : PowerSeries ℤ) * d⁄dX (qMetallicP n : PowerSeries ℤ) -
        2 * (qMetallicP n : PowerSeries ℤ) * d⁄dX (qMetallicR n : PowerSeries ℤ) =
        4 * ((qMetallicR n - 2 * Polynomial.X * Polynomial.derivative (qMetallicR n) : ℤ[X]) :
          PowerSeries ℤ) := by
    rw [derivative_qMetallicP_coe_ps n, qMetallicP_coe_ps n, Polynomial.coe_sub,
      Polynomial.coe_mul, Polynomial.coe_mul, poly_coe_two, Polynomial.coe_X,
      ← derivative_coe_poly]
    ring
  have hinhom_coeff :
      PowerSeries.coeff l
        ((qMetallicR n : PowerSeries ℤ) * d⁄dX (qMetallicP n : PowerSeries ℤ) -
          2 * (qMetallicP n : PowerSeries ℤ) * d⁄dX (qMetallicR n : PowerSeries ℤ)) = 0 := by
    rw [hinhom_eq, show (4 : PowerSeries ℤ) = PowerSeries.C 4 by rw [map_ofNat],
      PowerSeries.coeff_C_mul, Polynomial.coeff_coe, Polynomial.coeff_sub, mul_assoc,
      Polynomial.coeff_ofNat_mul, coeff_X_mul_derivative_poly,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [natDegree_qMetallicR hn]; omega)]
    ring
  have hode' :
      4 * (qMetallicP n : PowerSeries ℤ) * (PowerSeries.X * d⁄dX (qMetallicSeries n)) +
        ((4 * qMetallicP n - 2 * Polynomial.X * Polynomial.derivative (qMetallicP n) : ℤ[X]) :
          PowerSeries ℤ) * qMetallicSeries n +
        ((qMetallicR n : PowerSeries ℤ) * d⁄dX (qMetallicP n : PowerSeries ℤ) -
          2 * (qMetallicP n : PowerSeries ℤ) * d⁄dX (qMetallicR n : PowerSeries ℤ)) = 0 := by
    rw [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_mul,
      poly_coe_four, poly_coe_two, Polynomial.coe_X, ← derivative_coe_poly]
    linear_combination qMetallicSeries_ode_P hn
  have hc := congrArg (PowerSeries.coeff l) hode'
  rw [map_add, map_add, map_zero, hinhom_coeff, add_zero] at hc
  have h1 : PowerSeries.coeff l
        (4 * (qMetallicP n : PowerSeries ℤ) * (PowerSeries.X * d⁄dX (qMetallicSeries n))) =
      ∑ j ∈ Finset.range (l + 1),
        4 * ((l - j : ℕ) : ℤ) * (qMetallicP n).coeff j * qMetallicCoeff n (l - j) := by
    rw [mul_assoc, show (4 : PowerSeries ℤ) = PowerSeries.C 4 by rw [map_ofNat],
      PowerSeries.coeff_C_mul, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ PowerSeries.coeff a (qMetallicP n : PowerSeries ℤ) *
          PowerSeries.coeff b (PowerSeries.X * d⁄dX (qMetallicSeries n))), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.coeff_coe, coeff_X_mul_derivative_ps, ← qMetallicCoeff_def]; ring
  have h2 : PowerSeries.coeff l
        (((4 * qMetallicP n - 2 * Polynomial.X * Polynomial.derivative (qMetallicP n) : ℤ[X]) :
          PowerSeries ℤ) * qMetallicSeries n) =
      ∑ j ∈ Finset.range (l + 1),
        (4 - 2 * (j : ℤ)) * (qMetallicP n).coeff j * qMetallicCoeff n (l - j) := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ PowerSeries.coeff a
        ((4 * qMetallicP n - 2 * Polynomial.X * Polynomial.derivative (qMetallicP n) : ℤ[X]) :
          PowerSeries ℤ) * PowerSeries.coeff b (qMetallicSeries n))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.coeff_coe, Polynomial.coeff_sub, Polynomial.coeff_ofNat_mul, mul_assoc,
      Polynomial.coeff_ofNat_mul, coeff_X_mul_derivative_poly, ← qMetallicCoeff_def]; ring
  rw [h1, h2, ← Finset.sum_add_distrib] at hc
  have htrunc : ∑ j ∈ Finset.range (l + 1),
        (4 * ((l - j : ℕ) : ℤ) * (qMetallicP n).coeff j * qMetallicCoeff n (l - j) +
          (4 - 2 * (j : ℤ)) * (qMetallicP n).coeff j * qMetallicCoeff n (l - j)) =
      ∑ j ∈ Finset.range (2 * n + 3),
        (4 * ((l - j : ℕ) : ℤ) * (qMetallicP n).coeff j * qMetallicCoeff n (l - j) +
          (4 - 2 * (j : ℤ)) * (qMetallicP n).coeff j * qMetallicCoeff n (l - j)) := by
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hnot ↦ ?_
    rw [Finset.mem_range] at hj hnot
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [natDegree_qMetallicP hn]; omega)]; ring
  have hcomb : ∑ j ∈ Finset.range (2 * n + 3),
        2 * ((2 * (l : ℤ) - 3 * (j : ℤ) + 2) * (qMetallicP n).coeff j *
          qMetallicCoeff n (l - j)) =
      ∑ j ∈ Finset.range (2 * n + 3),
        (4 * ((l - j : ℕ) : ℤ) * (qMetallicP n).coeff j * qMetallicCoeff n (l - j) +
          (4 - 2 * (j : ℤ)) * (qMetallicP n).coeff j * qMetallicCoeff n (l - j)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj; rw [Nat.cast_sub (by omega : j ≤ l)]; ring
  rw [htrunc, ← hcomb, ← Finset.mul_sum] at hc
  linarith

private theorem qMetallicP_one :
    qMetallicP 1 = 1 + 2 * Polynomial.X - Polynomial.X ^ 2 +
      2 * Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
  rw [qMetallicP_def, qMetallicR_one]; ring

private theorem qMetallicP_two :
    qMetallicP 2 = 1 + 4 * Polynomial.X ^ 2 - 2 * Polynomial.X ^ 3 +
      4 * Polynomial.X ^ 4 + Polynomial.X ^ 6 := by
  rw [qMetallicP_def, qMetallicR_two]; ring

/-- Theorem 3.2(i) (`\label{rec2}`, L702–705): explicit `P`-recurrence of order `4` for `κ_l(φ_1)`.
-/
theorem qMetallicCoeff_one_pRec {l : ℕ} (hl : 4 ≤ l) :
    ((l : ℤ) + 1) * qMetallicCoeff 1 l + (2 * (l : ℤ) - 1) * qMetallicCoeff 1 (l - 1) -
      ((l : ℤ) - 2) * qMetallicCoeff 1 (l - 2) +
      (2 * (l : ℤ) - 7) * qMetallicCoeff 1 (l - 3) +
      ((l : ℤ) - 5) * qMetallicCoeff 1 (l - 4) = 0 := by
  have h := qMetallicCoeff_pRec_general (n := 1) le_rfl (by omega : 2 * 1 + 2 ≤ l)
  rw [show Finset.range (2 * 1 + 3) = {0, 1, 2, 3, 4} by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    Nat.sub_zero, qMetallicP_one, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_ofNat_mul, Polynomial.coeff_one, Polynomial.coeff_X,
    Polynomial.coeff_X_pow] at h
  norm_num at h
  simp only [qMetallicCoeff_eq_qCoeff, Nat.cast_one]
  linarith

/-- Theorem 3.2(ii) (`\label{rec2}`, L706–709): explicit `P`-recurrence of order `6` for `κ_l(φ_2)`.
-/
theorem qMetallicCoeff_two_pRec {l : ℕ} (hl : 6 ≤ l) :
    ((l : ℤ) + 1) * qMetallicCoeff 2 l + 4 * ((l : ℤ) - 2) * qMetallicCoeff 2 (l - 2) -
      (2 * (l : ℤ) - 7) * qMetallicCoeff 2 (l - 3) +
      4 * ((l : ℤ) - 5) * qMetallicCoeff 2 (l - 4) +
      ((l : ℤ) - 8) * qMetallicCoeff 2 (l - 6) = 0 := by
  have h := qMetallicCoeff_pRec_general (n := 2) (by omega) (by omega : 2 * 2 + 2 ≤ l)
  rw [show Finset.range (2 * 2 + 3) = {0, 1, 2, 3, 4, 5, 6} by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    Nat.sub_zero, qMetallicP_two, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_ofNat_mul, Polynomial.coeff_one, Polynomial.coeff_X_pow] at h
  norm_num at h
  simp only [qMetallicCoeff_eq_qCoeff, Nat.cast_ofNat]
  linarith

private theorem coeff_qMetallicP_ge_three {n : ℕ} (hn : 3 ≤ n) (j : ℕ) :
    (qMetallicP n).coeff j =
      if j = 0 then 1
      else if j = 2 then 2
      else if 3 ≤ j ∧ j ≤ n - 1 then (j : ℤ) - 1
      else if j = n then (n : ℤ) + 1
      else if j = n + 1 then (n : ℤ) - 4
      else if j = n + 2 then (n : ℤ) + 1
      else if n + 3 ≤ j ∧ j ≤ 2 * n - 1 then 2 * (n : ℤ) - (j : ℤ) + 1
      else if j = 2 * n then 2
      else if j = 2 * n + 2 then 1
      else 0 := by
  have hsum_coeff : ∀ (a b : ℕ) (c : ℕ → ℤ),
      (∑ k ∈ Finset.Icc a b, (Polynomial.C (c k) * Polynomial.X ^ k : ℤ[X])).coeff j =
        if a ≤ j ∧ j ≤ b then c j else 0 := by
    intro a b c
    rw [show (∑ k ∈ Finset.Icc a b, (Polynomial.C (c k) * Polynomial.X ^ k : ℤ[X])).coeff j =
      ∑ k ∈ Finset.Icc a b, (Polynomial.C (c k) * Polynomial.X ^ k : ℤ[X]).coeff j from
      map_sum (Polynomial.lcoeff ℤ j) _ _]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_Icc]
  rw [qMetallicP_eq_sum hn]
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_ofNat_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
    hsum_coeff 3 (n - 1) (fun k ↦ ((k - 1 : ℕ) : ℤ)),
    hsum_coeff (n + 3) (2 * n - 1) (fun k ↦ ((2 * n - k + 1 : ℕ) : ℤ))]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ (3 ≤ j ∧ j ≤ n - 1) ∨ j = n ∨ j = n + 1 ∨ j = n + 2 ∨
      (n + 3 ≤ j ∧ j ≤ 2 * n - 1) ∨ j = 2 * n ∨ j = 2 * n + 1 ∨ j = 2 * n + 2 ∨ 2 * n + 2 < j by
      omega) with rfl | rfl | rfl | ⟨_, _⟩ | rfl | rfl | rfl | ⟨_, _⟩ | rfl | rfl | rfl | hj <;>
    · repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
      omega

/-- Theorem 3.2(iii) (`\label{rec2}`, L710–717): explicit `P`-recurrence of order `2n + 2` for
`κ_l(φ_n)` when `n ≥ 3`. -/
theorem qMetallicCoeff_pRec {n : ℕ} (hn : 3 ≤ n) {l : ℕ} (hl : 2 * n + 2 ≤ l) :
    2 * ((l : ℤ) + 1) * qMetallicCoeff n l +
      4 * ((l : ℤ) - 2) * qMetallicCoeff n (l - 2) +
      (∑ j ∈ Finset.Icc 3 (n - 1),
        ((j : ℤ) - 1) * (2 * (l : ℤ) - 3 * (j : ℤ) + 2) * qMetallicCoeff n (l - j)) +
      ((n : ℤ) + 1) * (2 * (l : ℤ) - 3 * (n : ℤ) + 2) * qMetallicCoeff n (l - n) +
      ((n : ℤ) - 4) * (2 * (l : ℤ) - 3 * (n : ℤ) - 1) * qMetallicCoeff n (l - n - 1) +
      ((n : ℤ) + 1) * (2 * (l : ℤ) - 3 * (n : ℤ) - 4) * qMetallicCoeff n (l - n - 2) +
      (∑ j ∈ Finset.Icc (n + 3) (2 * n - 1),
        (2 * (n : ℤ) - (j : ℤ) + 1) * (2 * (l : ℤ) - 3 * (j : ℤ) + 2) *
          qMetallicCoeff n (l - j)) +
      4 * ((l : ℤ) - 3 * (n : ℤ) + 1) * qMetallicCoeff n (l - 2 * n) +
      2 * ((l : ℤ) - 3 * (n : ℤ) - 2) * qMetallicCoeff n (l - 2 * n - 2) = 0 := by
  have hgen := qMetallicCoeff_pRec_general (by omega : 1 ≤ n) hl
  set f : ℕ → ℤ := fun j ↦
    (2 * (l : ℤ) - 3 * (j : ℤ) + 2) * (qMetallicP n).coeff j * qMetallicCoeff n (l - j)
  have hpart : Finset.range (2 * n + 3) =
      {0, 1, 2} ∪ Finset.Icc 3 (n - 1) ∪ {n, n + 1, n + 2} ∪
        Finset.Icc (n + 3) (2 * n - 1) ∪ {2 * n, 2 * n + 1, 2 * n + 2} := by
    ext j
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_Icc]
    omega
  have hd1 : Disjoint ({0, 1, 2} : Finset ℕ) (Finset.Icc 3 (n - 1)) :=
    Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hj₁ hj₂; omega
  have hd2 : Disjoint ({0, 1, 2} ∪ Finset.Icc 3 (n - 1)) ({n, n + 1, n + 2} : Finset ℕ) :=
    Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ by
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_Icc] at hj₁ hj₂; omega
  have hd3 : Disjoint ({0, 1, 2} ∪ Finset.Icc 3 (n - 1) ∪ {n, n + 1, n + 2})
      (Finset.Icc (n + 3) (2 * n - 1)) :=
    Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ by
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_Icc] at hj₁ hj₂; omega
  have hd4 : Disjoint
      ({0, 1, 2} ∪ Finset.Icc 3 (n - 1) ∪ {n, n + 1, n + 2} ∪ Finset.Icc (n + 3) (2 * n - 1))
      ({2 * n, 2 * n + 1, 2 * n + 2} : Finset ℕ) :=
    Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ by
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_Icc] at hj₁ hj₂; omega
  change ∑ j ∈ Finset.range (2 * n + 3), f j = 0 at hgen
  rw [hpart, Finset.sum_union hd4, Finset.sum_union hd3, Finset.sum_union hd2,
    Finset.sum_union hd1] at hgen
  have hp_eval : ∀ {j : ℕ} {v : ℤ}, (qMetallicP n).coeff j = v →
      f j = (2 * (l : ℤ) - 3 * (j : ℤ) + 2) * v * qMetallicCoeff n (l - j) := fun h ↦ by
    dsimp only [f]; rw [h]
  have hp0 : (qMetallicP n).coeff 0 = 1 := by rw [coeff_qMetallicP_ge_three hn]; rfl
  have hp1 : (qMetallicP n).coeff 1 = 0 := by
    rw [coeff_qMetallicP_ge_three hn]
    repeat rw [ite_eq_right (by omega)]
  have hp2 : (qMetallicP n).coeff 2 = 2 := by
    rw [coeff_qMetallicP_ge_three hn]
    repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
  have hpn : (qMetallicP n).coeff n = (n : ℤ) + 1 := by
    rw [coeff_qMetallicP_ge_three hn]
    repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
  have hpn1 : (qMetallicP n).coeff (n + 1) = (n : ℤ) - 4 := by
    rw [coeff_qMetallicP_ge_three hn]
    repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
  have hpn2 : (qMetallicP n).coeff (n + 2) = (n : ℤ) + 1 := by
    rw [coeff_qMetallicP_ge_three hn]
    repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
  have hp2n : (qMetallicP n).coeff (2 * n) = 2 := by
    rw [coeff_qMetallicP_ge_three hn]
    repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
  have hp2n1 : (qMetallicP n).coeff (2 * n + 1) = 0 := by
    rw [coeff_qMetallicP_ge_three hn]
    repeat rw [ite_eq_right (by omega)]
  have hp2n2 : (qMetallicP n).coeff (2 * n + 2) = 1 := by
    rw [coeff_qMetallicP_ge_three hn]
    repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
  have hs0 : ∑ j ∈ ({0, 1, 2} : Finset ℕ), f j =
      2 * ((l : ℤ) + 1) * qMetallicCoeff n l + 4 * ((l : ℤ) - 2) * qMetallicCoeff n (l - 2) := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      hp_eval hp0, hp_eval hp1, hp_eval hp2]
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Nat.sub_zero]; ring
  have hs1 : ∑ j ∈ Finset.Icc 3 (n - 1), f j =
      ∑ j ∈ Finset.Icc 3 (n - 1),
        ((j : ℤ) - 1) * (2 * (l : ℤ) - 3 * (j : ℤ) + 2) * qMetallicCoeff n (l - j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj; dsimp only [f]; rw [coeff_qMetallicP_ge_three hn]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hj]; ring
  have hs2 : ∑ j ∈ ({n, n + 1, n + 2} : Finset ℕ), f j =
      ((n : ℤ) + 1) * (2 * (l : ℤ) - 3 * (n : ℤ) + 2) * qMetallicCoeff n (l - n) +
      ((n : ℤ) - 4) * (2 * (l : ℤ) - 3 * (n : ℤ) - 1) * qMetallicCoeff n (l - n - 1) +
      ((n : ℤ) + 1) * (2 * (l : ℤ) - 3 * (n : ℤ) - 4) * qMetallicCoeff n (l - n - 2) := by
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton,
      hp_eval hpn, hp_eval hpn1, hp_eval hpn2,
      show l - (n + 1) = l - n - 1 by omega, show l - (n + 2) = l - n - 2 by omega]
    push_cast; ring
  have hs3 : ∑ j ∈ Finset.Icc (n + 3) (2 * n - 1), f j =
      ∑ j ∈ Finset.Icc (n + 3) (2 * n - 1),
        (2 * (n : ℤ) - (j : ℤ) + 1) * (2 * (l : ℤ) - 3 * (j : ℤ) + 2) *
          qMetallicCoeff n (l - j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj; dsimp only [f]; rw [coeff_qMetallicP_ge_three hn]
    repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
    ring
  have hs4 : ∑ j ∈ ({2 * n, 2 * n + 1, 2 * n + 2} : Finset ℕ), f j =
      4 * ((l : ℤ) - 3 * (n : ℤ) + 1) * qMetallicCoeff n (l - 2 * n) +
      2 * ((l : ℤ) - 3 * (n : ℤ) - 2) * qMetallicCoeff n (l - 2 * n - 2) := by
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton,
      hp_eval hp2n, hp_eval hp2n1, hp_eval hp2n2, show l - (2 * n + 2) = l - 2 * n - 2 by omega]
    push_cast; ring
  rw [hs0, hs1, hs2, hs3, hs4] at hgen
  linarith

/-- Remarks 3.3(3) (L726): `[φ_2]_q = q [√2]_q + 1` in `LaurentSeries ℤ`. -/
theorem qReal_metallicMean_two_eq :
    qReal (GenContFract.metallicMean 2) = qVar * qReal (Real.sqrt 2) + 1 := by
  rw [GenContFract.metallicMean_two, add_comm, qReal_add_one]

/-- Remarks 3.3(3) (L726): for every `l ≥ 1`, `κ_l(φ_2) = κ_{l-1}(√2)`. -/
theorem qMetallicCoeff_two_eq_qCoeff_sqrt_two {l : ℕ} (hl : 1 ≤ l) :
    qMetallicCoeff 2 l = qCoeff (Real.sqrt 2) ((l - 1 : ℕ) : ℤ) := by
  rw [qMetallicCoeff_eq_qCoeff, qCoeff_def, qCoeff_def, Nat.cast_ofNat, qReal_metallicMean_two_eq]
  have h1 : ((1 : LaurentSeries ℤ)).coeff (l : ℤ) = 0 := by
    rw [HahnSeries.coeff_one, ite_eq_right (by omega : (l : ℤ) ≠ 0)]
  have hq : (qVar * qReal (Real.sqrt 2)).coeff (l : ℤ) =
      (qReal (Real.sqrt 2)).coeff ((l - 1 : ℕ) : ℤ) := by
    rw [show (l : ℤ) = ((l - 1 : ℕ) : ℤ) + 1 by omega, qVar_def,
      HahnSeries.coeff_single_mul_add, one_mul]
  rw [HahnSeries.coeff_add, h1, add_zero]
  exact hq

/-! ### Example 3.5 (L812–816): Explicit Differential Equation for `Φ_1` -/

/-- Example 3.5 (L814) in `ℤ⟦X⟧`:
`q (1 - q + q^2) (1 + 3 q + q^2) Φ_1' + (1 + q) (1 - q^3) Φ_1 = 1 + q + 3 q^2`. -/
theorem qMetallicSeries_one_ode :
    PowerSeries.X * (1 - PowerSeries.X + PowerSeries.X ^ 2) *
        (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2) * d⁄dX (qMetallicSeries 1) +
      (1 + PowerSeries.X) * (1 - PowerSeries.X ^ 3) * qMetallicSeries 1 =
      1 + PowerSeries.X + 3 * PowerSeries.X ^ 2 := by
  have hode := qMetallicSeries_ode_R (n := 1) le_rfl
  have hR1 : (qMetallicR 1 : PowerSeries ℤ) = -1 + PowerSeries.X + PowerSeries.X ^ 2 := by
    rw [qMetallicR_one]; simp
  have hdR1 : d⁄dX (qMetallicR 1 : PowerSeries ℤ) = 1 + 2 * PowerSeries.X := by
    rw [hR1, map_add, map_add, map_neg, PowerSeries.derivative_one, PowerSeries.derivative_X,
      PowerSeries.derivative_pow]
    simp only [neg_zero, zero_add, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one,
      PowerSeries.derivative_X, mul_one]
  rw [hdR1, hR1] at hode
  linear_combination hode

/-- Example 3.5 (L814) in `K⟦X⟧`. -/
theorem qMetallicSeries_one_map_ode {K : Type*} [CommRing K] :
    let Φ₁ : PowerSeries K := (qMetallicSeries 1).map (Int.castRingHom K)
    PowerSeries.X * (1 - PowerSeries.X + PowerSeries.X ^ 2) *
        (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2) * d⁄dX Φ₁ +
      (1 + PowerSeries.X) * (1 - PowerSeries.X ^ 3) * Φ₁ =
      1 + PowerSeries.X + 3 * PowerSeries.X ^ 2 := by
  intro Φ₁
  have hm := congrArg (PowerSeries.map (Int.castRingHom K)) qMetallicSeries_one_ode
  simpa only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, PowerSeries.map_X,
    ← PowerSeries.derivative_map] using hm

end Papers.arxiv_2604_19898
