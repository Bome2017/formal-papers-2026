module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Xiong, "Sharp Euler-factor positivity
   for the BG-rank-refined five-core crank", arXiv:2610.28186v1, https://arxiv.org/abs/2610.28186v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2610_28186.Defs
public import Papers.arxiv_2610_28186.SeriesTools

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local Rational Certificates for Even and Odd Slices

Exact finite polynomial identities, rational series certificates, explicit residue-class
coefficient formulas, and sharp capacity bounds for the even-slice rational kernel $Q$ and the
five odd-slice kernels $H_1, H_0, I, J_0, H$.

All polynomial verifications use a computable `List ℤ` polynomial bridge proved equivalent to
`SeriesZ` arithmetic and checked by kernel reduction (`decide`) under standard Lean axioms.

## Main declarations

- `evenT1`, `evenT2`, `evenT4`, `evenLStar`, `evenPStar`, `evenQ`, `evenPrefixCoeff`, `evenAlpha`,
  `evenBeta`, `evenPrefixPoly`: even-slice polynomials and certificate table.
- `even_cleared_identity`, `evenQ_eq_certificate`, `coeff_evenQ_prefix`, `coeff_evenQ_tail`,
  `coeff_evenQ_three`, `coeff_evenQ_nonneg`, `coeff_evenQ_ge_two`,
  `isNonnegZ_evenQ_add_X_cube`, `evenQ_bounds`: even-slice certificate and bounds.
- `oddP0`, `oddP2`, `oddP3`, `oddP0Quot`, `oddP2Quot`, `oddP3Quot`, `OddKernelIdx`,
  `oddKernelNum`, `oddKernelQuot`, `oddKernelQ`, `oddKernelFull`, `oddPrefixCoeff`, `oddTailA`,
  `oddTailS`: odd-slice kernels and table.
- `one_sub_X_mul_oddKernelQuot`, `odd_cleared_identity`, `oddKernelQ_eq_certificate`,
  `coeff_oddKernelQ_prefix`, `coeff_oddKernelQ_tail`, `oddKernelFull_eq_mul_tail`,
  `coeff_eulerProd_ge_four_lt_four`, `isNonnegZ_oddKernelQ`, `isNonnegZ_oddKernelFull`,
  `coeff_oddKernelFull_H1_zero`, `coeff_oddKernelFull_H0_two`, `coeff_oddKernelFull_H0_ge_one`,
  `coeff_oddKernelFull_H_ge_one`, `coeff_oddKernelFull_H_four`: odd-slice certificates and
  exact capacities.

## Source correspondence

- `bg_five_core_20261020.tex` (`arXiv:2610.28186`),
  Equations `eq:l1-even-finite-numerator`, `eq:l1-even-rational-bounds`, `eq:l1-odd-bad-blocks`,
  `eq:l1-five-kernels`, `eq:l1-five-capacities`, and Appendix A.2–A.3
  (`eq:l1-even-certificate`, `eq:l1-even-cleared`, `eq:l1-odd-certificate`, `eq:l1-odd-cleared`).
-/

public section

namespace Papers.arxiv_2610_28186

open scoped BigOperators
open PowerSeries

/-! ### Private computable `List ℤ` polynomial engine for `SeriesZ` -/

private noncomputable def listToSeries : List ℤ → SeriesZ
  | [] => 0
  | a :: l => PowerSeries.C a + PowerSeries.X * listToSeries l

private def polyAdd : List ℤ → List ℤ → List ℤ
  | [], l => l
  | l, [] => l
  | a :: l₁, b :: l₂ => (a + b) :: polyAdd l₁ l₂

private def polyScale (c : ℤ) (l : List ℤ) : List ℤ :=
  if c = 0 then [] else if c = 1 then l else l.map (c * ·)

private def polyShift : ℕ → List ℤ → List ℤ
  | 0, l => l
  | k + 1, l => 0 :: polyShift k l

private def polyMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: l₁, l₂ =>
      if a = 0 then 0 :: polyMul l₁ l₂
      else polyAdd (polyScale a l₂) (0 :: polyMul l₁ l₂)

private def polyPow (l : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | k + 1 => polyMul (polyPow l k) l

private def polyTrim : List ℤ → List ℤ
  | [] => []
  | a :: l =>
      match polyTrim l with
      | [] => if a = 0 then [] else [a]
      | l' => a :: l'

private def polyMono (c : ℤ) (k : ℕ) : List ℤ :=
  polyShift k [c]

private def polyFinSum {m : ℕ} (f : Fin m → List ℤ) : List ℤ :=
  (List.finRange m).foldr (fun i acc ↦ polyAdd (f i) acc) []

private lemma listToSeries_polyAdd (l₁ l₂ : List ℤ) :
    listToSeries (polyAdd l₁ l₂) = listToSeries l₁ + listToSeries l₂ := by
  induction l₁ generalizing l₂ with
  | nil => simp [polyAdd, listToSeries]
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp [polyAdd, listToSeries]
    | cons b l₂ => simp only [polyAdd, listToSeries, map_add, ih]; ring

private lemma listToSeries_polyScale (c : ℤ) (l : List ℤ) :
    listToSeries (polyScale c l) = PowerSeries.C c * listToSeries l := by
  unfold polyScale
  split_ifs with hc0 hc1
  · subst hc0; simp [listToSeries]
  · subst hc1; simp
  · induction l with
    | nil => simp [listToSeries]
    | cons a l ih => simp only [List.map_cons, listToSeries, map_mul, ih]; ring

private lemma listToSeries_polyShift (k : ℕ) (l : List ℤ) :
    listToSeries (polyShift k l) = PowerSeries.X ^ k * listToSeries l := by
  induction k with
  | zero => simp [polyShift]
  | succ k ih => simp only [polyShift, listToSeries, map_zero, zero_add, ih, pow_succ']; ring

private lemma listToSeries_polyMono (c : ℤ) (k : ℕ) :
    listToSeries (polyMono c k) = PowerSeries.C c * PowerSeries.X ^ k := by
  rw [polyMono, listToSeries_polyShift, listToSeries, listToSeries, mul_zero, add_zero, mul_comm]

private lemma listToSeries_polyMul (l₁ l₂ : List ℤ) :
    listToSeries (polyMul l₁ l₂) = listToSeries l₁ * listToSeries l₂ := by
  induction l₁ with
  | nil => simp [polyMul, listToSeries]
  | cons a l₁ ih =>
    simp only [polyMul]
    split_ifs with ha
    · subst ha; simp only [listToSeries, map_zero, zero_add, ih]; ring
    · simp only [listToSeries_polyAdd, listToSeries_polyScale, listToSeries, map_zero,
        zero_add, ih]; ring

private lemma listToSeries_polyPow (l : List ℤ) (k : ℕ) :
    listToSeries (polyPow l k) = listToSeries l ^ k := by
  induction k with
  | zero => simp [polyPow, listToSeries]
  | succ k ih => simp only [polyPow, listToSeries_polyMul, ih, pow_succ]

private lemma listToSeries_polyTrim (l : List ℤ) :
    listToSeries (polyTrim l) = listToSeries l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [polyTrim]
    cases h : polyTrim l with
    | nil =>
      rw [h] at ih
      by_cases ha : a = 0
      · subst ha; simp [listToSeries, ← ih]
      · simp [ha, listToSeries, ← ih]
    | cons b t => rw [h] at ih; simp [listToSeries, ← ih]

private lemma listToSeries_polyFinSum {m : ℕ} (f : Fin m → List ℤ) :
    listToSeries (polyFinSum f) = ∑ i : Fin m, listToSeries (f i) := by
  induction m with
  | zero => simp [polyFinSum, listToSeries]
  | succ m ih =>
    rw [Fin.sum_univ_succ, polyFinSum, List.finRange_succ, List.foldr_cons, listToSeries_polyAdd,
      List.foldr_map]
    exact congrArg (listToSeries (f 0) + ·) (ih fun i ↦ f i.succ)

private lemma series_eq_of_polyTrim {l₁ l₂ : List ℤ} (h : polyTrim l₁ = polyTrim l₂) :
    listToSeries l₁ = listToSeries l₂ := by
  rw [← listToSeries_polyTrim l₁, ← listToSeries_polyTrim l₂, h]

/-! ### Private coefficient helpers for powers of `eulerFactorInv 6` and residue shifts -/

private lemma eulerFactorInv_two_eq :
    eulerFactorInv 2 = (1 + PowerSeries.X ^ 2 + PowerSeries.X ^ 4) * eulerFactorInv 6 := by
  have h1 : (1 - PowerSeries.X ^ 6 : SeriesZ) =
      (1 - PowerSeries.X ^ 2) * (1 + PowerSeries.X ^ 2 + PowerSeries.X ^ 4) := by ring
  calc eulerFactorInv 2
      = eulerFactorInv 2 * ((1 - PowerSeries.X ^ 6) * eulerFactorInv 6) := by
          rw [one_sub_X_pow_mul_eulerFactorInv (by omega : 1 ≤ 6), mul_one]
    _ = ((1 - PowerSeries.X ^ 2) * eulerFactorInv 2) *
          (1 + PowerSeries.X ^ 2 + PowerSeries.X ^ 4) * eulerFactorInv 6 := by rw [h1]; ring
    _ = (1 + PowerSeries.X ^ 2 + PowerSeries.X ^ 4) * eulerFactorInv 6 := by
          rw [one_sub_X_pow_mul_eulerFactorInv (by omega : 1 ≤ 2), one_mul]

private lemma eulerFactorInv_three_eq :
    eulerFactorInv 3 = (1 + PowerSeries.X ^ 3) * eulerFactorInv 6 := by
  have h1 : (1 - PowerSeries.X ^ 6 : SeriesZ) =
      (1 - PowerSeries.X ^ 3) * (1 + PowerSeries.X ^ 3) := by ring
  calc eulerFactorInv 3
      = eulerFactorInv 3 * ((1 - PowerSeries.X ^ 6) * eulerFactorInv 6) := by
          rw [one_sub_X_pow_mul_eulerFactorInv (by omega : 1 ≤ 6), mul_one]
    _ = ((1 - PowerSeries.X ^ 3) * eulerFactorInv 3) *
          (1 + PowerSeries.X ^ 3) * eulerFactorInv 6 := by rw [h1]; ring
    _ = (1 + PowerSeries.X ^ 3) * eulerFactorInv 6 := by
          rw [one_sub_X_pow_mul_eulerFactorInv (by omega : 1 ≤ 3), one_mul]

private lemma coeff_six_step {f g : SeriesZ} (h : (1 - PowerSeries.X ^ 6) * f = g) (n : ℕ) :
    f.coeff n = (if 6 ≤ n then f.coeff (n - 6) else 0) + g.coeff n := by
  have hc := congrArg (PowerSeries.coeff n) h
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul'] at hc
  linarith

private lemma six_dvd_sub_six {n : ℕ} (h6 : 6 ≤ n) : 6 ∣ n ↔ 6 ∣ n - 6 :=
  ⟨fun ⟨k, hk⟩ ↦ ⟨k - 1, by omega⟩, fun ⟨k, hk⟩ ↦ ⟨k + 1, by omega⟩⟩

private lemma coeff_eulerFactorInv_six_sq (n : ℕ) :
    (eulerFactorInv 6 ^ 2).coeff n = if 6 ∣ n then ((n / 6 + 1 : ℕ) : ℤ) else 0 := by
  have hrec : (1 - PowerSeries.X ^ 6) * eulerFactorInv 6 ^ 2 = eulerFactorInv 6 := by
    calc (1 - PowerSeries.X ^ 6) * eulerFactorInv 6 ^ 2
        = ((1 - PowerSeries.X ^ 6) * eulerFactorInv 6) * eulerFactorInv 6 := by ring
      _ = eulerFactorInv 6 := by
          rw [one_sub_X_pow_mul_eulerFactorInv (by omega : 1 ≤ 6), one_mul]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [coeff_six_step hrec, coeff_eulerFactorInv (by omega : 1 ≤ 6)]
    by_cases h6 : 6 ≤ n
    · simp only [h6, ↓reduceIte, ih (n - 6) (by omega)]
      by_cases hdn : 6 ∣ n
      · have hdn' : 6 ∣ n - 6 := (six_dvd_sub_six h6).mp hdn
        have hdiv : n / 6 = (n - 6) / 6 + 1 := by omega
        simp only [hdn, hdn', ↓reduceIte, hdiv]; push_cast; ring
      · have hnd' : ¬ 6 ∣ n - 6 := fun h ↦ hdn ((six_dvd_sub_six h6).mpr h)
        simp [hdn, hnd']
    · simp only [h6, ↓reduceIte, zero_add]
      by_cases hn0 : n = 0
      · subst hn0; simp
      · have hnd : ¬ 6 ∣ n := fun ⟨k, hk⟩ ↦ by omega
        simp [hnd]

private lemma coeff_eulerFactorInv_six_cube (n : ℕ) :
    (eulerFactorInv 6 ^ 3).coeff n =
      if 6 ∣ n then (((n / 6 + 2) * (n / 6 + 1) / 2 : ℕ) : ℤ) else 0 := by
  have hrec : (1 - PowerSeries.X ^ 6) * eulerFactorInv 6 ^ 3 = eulerFactorInv 6 ^ 2 := by
    calc (1 - PowerSeries.X ^ 6) * eulerFactorInv 6 ^ 3
        = ((1 - PowerSeries.X ^ 6) * eulerFactorInv 6) * eulerFactorInv 6 ^ 2 := by ring
      _ = eulerFactorInv 6 ^ 2 := by
          rw [one_sub_X_pow_mul_eulerFactorInv (by omega : 1 ≤ 6), one_mul]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [coeff_six_step hrec, coeff_eulerFactorInv_six_sq]
    by_cases h6 : 6 ≤ n
    · simp only [h6, ↓reduceIte, ih (n - 6) (by omega)]
      by_cases hdn : 6 ∣ n
      · have hdn' : 6 ∣ n - 6 := (six_dvd_sub_six h6).mp hdn
        set k := (n - 6) / 6
        have hdiv : n / 6 = k + 1 := by omega
        simp only [hdn, hdn', ↓reduceIte, hdiv]
        have htri : (k + 2) * (k + 1) / 2 + (k + 1 + 1) = (k + 1 + 2) * (k + 1 + 1) / 2 := by
          have heven : 2 ∣ (k + 2) * (k + 1) := by
            rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
            · exact ⟨(t + 1) * (2 * t + 1), by rw [ht]; ring⟩
            · exact ⟨(2 * t + 3) * (t + 1), by rw [ht]; ring⟩
          obtain ⟨q, hq⟩ := heven
          have hq2 : (k + 1 + 2) * (k + 1 + 1) = (k + 2) * (k + 1) + 2 * (k + 2) := by ring
          omega
        exact_mod_cast htri
      · have hnd' : ¬ 6 ∣ n - 6 := fun h ↦ hdn ((six_dvd_sub_six h6).mpr h)
        simp [hdn, hnd']
    · simp only [h6, ↓reduceIte, zero_add]
      by_cases hn0 : n = 0
      · subst hn0; simp
      · have hnd : ¬ 6 ∣ n := fun ⟨k, hk⟩ ↦ by omega
        simp [hnd]

private lemma coeff_X6_mul_eulerFactorInv_six_sq (n : ℕ) :
    (PowerSeries.X ^ 6 * eulerFactorInv 6 ^ 2).coeff n =
      if 6 ∣ n then ((n / 6 : ℕ) : ℤ) else 0 := by
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases h6 : 6 ≤ n
  · simp only [h6, ↓reduceIte, coeff_eulerFactorInv_six_sq]
    by_cases hdn : 6 ∣ n
    · simp only [hdn, (six_dvd_sub_six h6).mp hdn, ↓reduceIte]
      exact_mod_cast (by omega : (n - 6) / 6 + 1 = n / 6)
    · have hnd' : ¬ 6 ∣ n - 6 := fun h ↦ hdn ((six_dvd_sub_six h6).mpr h)
      simp [hdn, hnd']
  · simp only [h6, ↓reduceIte]
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have hnd : ¬ 6 ∣ n := fun ⟨k, hk⟩ ↦ by omega
      simp [hnd]

private lemma coeff_X12_mul_eulerFactorInv_six_cube (n : ℕ) :
    (PowerSeries.X ^ 12 * eulerFactorInv 6 ^ 3).coeff n =
      if 6 ∣ n then ((n / 6 * (n / 6 - 1) / 2 : ℕ) : ℤ) else 0 := by
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases h12 : 12 ≤ n
  · simp only [h12, ↓reduceIte, coeff_eulerFactorInv_six_cube]
    have hdvd : 6 ∣ n ↔ 6 ∣ n - 12 :=
      ⟨fun ⟨k, hk⟩ ↦ ⟨k - 2, by omega⟩, fun ⟨k, hk⟩ ↦ ⟨k + 2, by omega⟩⟩
    by_cases hdn : 6 ∣ n
    · simp only [hdn, hdvd.mp hdn, ↓reduceIte]
      rw [show (n - 12) / 6 + 2 = n / 6 by omega, show (n - 12) / 6 + 1 = n / 6 - 1 by omega]
    · have hnd' : ¬ 6 ∣ n - 12 := fun h ↦ hdn (hdvd.mpr h)
      simp [hdn, hnd']
  · simp only [h12, ↓reduceIte]
    by_cases hdn : 6 ∣ n
    · simp only [hdn, ↓reduceIte]
      have hq : n / 6 ≤ 1 := by omega
      have hz : n / 6 * (n / 6 - 1) / 2 = 0 := by interval_cases (n / 6) <;> rfl
      simp [hz]
    · simp [hdn]

private lemma coeff_sum_shift_of_lt (B : ℕ) (g : Fin 6 → SeriesZ) {n : ℕ} (hn : n < B) :
    (∑ s : Fin 6, PowerSeries.X ^ (B + s.1) * g s).coeff n = 0 := by
  rw [map_sum]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [PowerSeries.coeff_X_pow_mul']
  have hlt : ¬ B + s.1 ≤ n := by omega
  simp [hlt]

private lemma coeff_sum_shift_mod_six (B : ℕ) (g : Fin 6 → SeriesZ)
    (hg : ∀ s n, ¬ 6 ∣ n → (g s).coeff n = 0) (r : Fin 6) (m : ℕ) :
    (∑ s : Fin 6, PowerSeries.X ^ (B + s.1) * g s).coeff (B + r.1 + 6 * m) =
      (g r).coeff (6 * m) := by
  rw [map_sum, Finset.sum_eq_single r]
  · rw [PowerSeries.coeff_X_pow_mul']
    have hle : B + r.1 ≤ B + r.1 + 6 * m := by omega
    simp only [hle, ↓reduceIte, Nat.add_sub_cancel_left]
  · intro s _ hs
    rw [PowerSeries.coeff_X_pow_mul']
    by_cases hle : B + s.1 ≤ B + r.1 + 6 * m
    · simp only [hle, ↓reduceIte]
      exact hg s _ fun ⟨k, hk⟩ ↦ hs (Fin.ext (by have := r.2; have := s.2; omega))
    · simp [hle]
  · intro h; exact False.elim (h (Finset.mem_univ r))

/-! ### Even-slice rational certificate -/

/-- The first telescope polynomial $t_1(x) = (1 - x^2)^2$ in the even-slice numerator. -/
noncomputable def evenT1 : SeriesZ := (1 - PowerSeries.X ^ 2) ^ 2

/-- Definitional formula for `evenT1`. -/
lemma evenT1_def : evenT1 = (1 - PowerSeries.X ^ 2) ^ 2 := by rfl

/-- The second telescope polynomial $t_2(x) = x^4 (1 - x^4)^2$ in the even-slice numerator. -/
noncomputable def evenT2 : SeriesZ := PowerSeries.X ^ 4 * (1 - PowerSeries.X ^ 4) ^ 2

/-- Definitional formula for `evenT2`. -/
lemma evenT2_def : evenT2 = PowerSeries.X ^ 4 * (1 - PowerSeries.X ^ 4) ^ 2 := by rfl

/-- The fourth telescope polynomial $t_4(x) = x^{24} (1 - x^8)^2$ in the even-slice numerator. -/
noncomputable def evenT4 : SeriesZ := PowerSeries.X ^ 24 * (1 - PowerSeries.X ^ 8) ^ 2

/-- Definitional formula for `evenT4`. -/
lemma evenT4_def : evenT4 = PowerSeries.X ^ 24 * (1 - PowerSeries.X ^ 8) ^ 2 := by rfl

/-- The finite telescope sum $L_*(x) = t_1(x) + t_2(x) + t_4(x)$. -/
noncomputable def evenLStar : SeriesZ := evenT1 + evenT2 + evenT4

/-- Definitional formula for `evenLStar`. -/
lemma evenLStar_def : evenLStar = evenT1 + evenT2 + evenT4 := by rfl

/-- The finite even-slice numerator polynomial $P_*(x) = 1 + 8 x^2 + x L_*(x)^2$. -/
noncomputable def evenPStar : SeriesZ := 1 + 8 * PowerSeries.X ^ 2 + PowerSeries.X * evenLStar ^ 2

/-- Definitional formula for `evenPStar`. -/
lemma evenPStar_def : evenPStar = 1 + 8 * PowerSeries.X ^ 2 + PowerSeries.X * evenLStar ^ 2 := by
  rfl

/-- The even-slice rational series $Q(x) = P_*(x) / ((1 - x^2)^2 (1 - x^3))$. -/
noncomputable def evenQ : SeriesZ := evenPStar * eulerFactorInv 2 ^ 2 * eulerFactorInv 3

/-- Definitional formula for `evenQ`. -/
lemma evenQ_def : evenQ = evenPStar * eulerFactorInv 2 ^ 2 * eulerFactorInv 3 := by rfl

/-- Explicit prefix coefficients $c_{r, n}$ ($0 \le r < 6$, $0 \le n < 13$) of the even-slice
rational certificate. -/
def evenPrefixCoeff (r : Fin 6) (n : Fin 13) : ℤ :=
  match r with
  | ⟨0, _⟩ => ![1, 27, 79, 157, 267, 403, 564, 746, 965, 1211, 1483, 1773, 2099] n
  | ⟨1, _⟩ => ![1, 20, 67, 142, 244, 375, 525, 706, 917, 1156, 1413, 1700, 2019] n
  | ⟨2, _⟩ => ![10, 50, 116, 206, 324, 471, 643, 840, 1070, 1326, 1604, 1906, 2244] n
  | ⟨3, _⟩ => ![-1, 24, 75, 158, 267, 401, 556, 748, 967, 1212, 1475, 1774, 2101] n
  | ⟨4, _⟩ => ![20, 66, 140, 242, 371, 529, 706, 914, 1152, 1418, 1702, 2016, 2362] n
  | ⟨5, _⟩ => ![13, 52, 115, 206, 326, 471, 641, 844, 1073, 1324, 1599, 1910, 2245] n

/-- Definitional formula for `evenPrefixCoeff`. -/
lemma evenPrefixCoeff_def (r : Fin 6) (n : Fin 13) :
    evenPrefixCoeff r n =
      match r with
      | ⟨0, _⟩ => ![1, 27, 79, 157, 267, 403, 564, 746, 965, 1211, 1483, 1773, 2099] n
      | ⟨1, _⟩ => ![1, 20, 67, 142, 244, 375, 525, 706, 917, 1156, 1413, 1700, 2019] n
      | ⟨2, _⟩ => ![10, 50, 116, 206, 324, 471, 643, 840, 1070, 1326, 1604, 1906, 2244] n
      | ⟨3, _⟩ => ![-1, 24, 75, 158, 267, 401, 556, 748, 967, 1212, 1475, 1774, 2101] n
      | ⟨4, _⟩ => ![20, 66, 140, 242, 371, 529, 706, 914, 1152, 1418, 1702, 2016, 2362] n
      | ⟨5, _⟩ => ![13, 52, 115, 206, 326, 471, 641, 844, 1073, 1324, 1599, 1910, 2245] n := by
  rfl

/-- Constant tail parameters $\alpha_r$ ($0 \le r < 6$) of the even-slice certificate. -/
def evenAlpha (r : Fin 6) : ℤ := ![2453, 2362, 2606, 2453, 2732, 2606] r

/-- Definitional formula for `evenAlpha`. -/
lemma evenAlpha_def (r : Fin 6) : evenAlpha r = ![2453, 2362, 2606, 2453, 2732, 2606] r := by rfl

/-- Linear tail parameters $\beta_r$ ($0 \le r < 6$) of the even-slice certificate. -/
def evenBeta (r : Fin 6) : ℤ := ![379, 370, 388, 379, 397, 388] r

/-- Definitional formula for `evenBeta`. -/
lemma evenBeta_def (r : Fin 6) : evenBeta r = ![379, 370, 388, 379, 397, 388] r := by rfl

/-- Residue-class prefix polynomial $C_r(x^6) = \sum_{n=0}^{12} c_{r, n} x^{6n}$. -/
noncomputable def evenPrefixPoly (r : Fin 6) : SeriesZ :=
  ∑ n : Fin 13, PowerSeries.C (evenPrefixCoeff r n) * PowerSeries.X ^ (6 * n.1)

/-- Definitional formula for `evenPrefixPoly`. -/
lemma evenPrefixPoly_def (r : Fin 6) :
    evenPrefixPoly r =
      ∑ n : Fin 13, PowerSeries.C (evenPrefixCoeff r n) * PowerSeries.X ^ (6 * n.1) := by rfl

private def oneSubX6List : List ℤ := [1, 0, 0, 0, 0, 0, -1]

private def evenLStarList : List ℤ :=
  polyAdd
    (polyAdd (polyPow [1, 0, -1] 2) (polyShift 4 (polyPow [1, 0, 0, 0, -1] 2)))
    (polyShift 24 (polyPow [1, 0, 0, 0, 0, 0, 0, 0, -1] 2))

private def evenPStarList : List ℤ :=
  polyAdd (polyAdd [1] (polyMono 8 2)) (polyShift 1 (polyPow evenLStarList 2))

private def evenLhsList : List ℤ :=
  polyMul (polyMul evenPStarList (polyPow [1, 0, 1, 0, 1] 2)) [1, 0, 0, 1]

private def evenPrefixPolyList (r : Fin 6) : List ℤ :=
  polyFinSum fun n : Fin 13 ↦ polyMono (evenPrefixCoeff r n) (6 * n.1)

private def evenRhsList : List ℤ :=
  polyAdd
    (polyFinSum fun r : Fin 6 ↦
      polyShift r.1 (polyMul (polyPow oneSubX6List 3) (evenPrefixPolyList r)))
    (polyFinSum fun r : Fin 6 ↦
      polyShift (78 + r.1)
        (polyAdd
          (polyAdd
            (polyScale (evenAlpha r) (polyPow oneSubX6List 2))
            (polyScale (evenBeta r) (polyShift 6 oneSubX6List)))
          (polyMono 27 12)))

private lemma listToSeries_oneSubX6 : listToSeries oneSubX6List = 1 - PowerSeries.X ^ 6 := by
  simp only [oneSubX6List, listToSeries, map_one, map_zero, map_neg]; ring

private lemma listToSeries_evenLStar : listToSeries evenLStarList = evenLStar := by
  rw [evenLStar_def, evenT1_def, evenT2_def, evenT4_def, evenLStarList]
  simp only [listToSeries_polyAdd, listToSeries_polyShift, listToSeries_polyPow,
    listToSeries, map_one, map_zero, map_neg]
  ring

private lemma listToSeries_evenPStar : listToSeries evenPStarList = evenPStar := by
  rw [evenPStar_def, evenPStarList]
  simp only [listToSeries_polyAdd, listToSeries_polyMono, listToSeries_polyShift,
    listToSeries_polyPow, listToSeries_evenLStar, listToSeries, map_one, map_ofNat, mul_zero,
    add_zero, pow_one]

private lemma listToSeries_evenPrefixPoly (r : Fin 6) :
    listToSeries (evenPrefixPolyList r) = evenPrefixPoly r := by
  rw [evenPrefixPoly_def, evenPrefixPolyList, listToSeries_polyFinSum]
  exact Finset.sum_congr rfl fun _ _ ↦ listToSeries_polyMono _ _

private lemma even_cleared_poly_eq : polyTrim evenLhsList = polyTrim evenRhsList := by decide

/-- Finite cleared polynomial identity for the even-slice rational certificate:
$P_*(1 + x^2 + x^4)^2(1 + x^3)$ equals the cleared prefix-plus-tail sum of degree at most $95$. -/
theorem even_cleared_identity :
    evenPStar * (1 + PowerSeries.X ^ 2 + PowerSeries.X ^ 4) ^ 2 * (1 + PowerSeries.X ^ 3) =
      ∑ r : Fin 6, PowerSeries.X ^ r.1 * (1 - PowerSeries.X ^ 6) ^ 3 * evenPrefixPoly r +
      ∑ r : Fin 6, PowerSeries.X ^ (78 + r.1) *
        (PowerSeries.C (evenAlpha r) * (1 - PowerSeries.X ^ 6) ^ 2 +
          PowerSeries.C (evenBeta r) * PowerSeries.X ^ 6 * (1 - PowerSeries.X ^ 6) +
          PowerSeries.C 27 * PowerSeries.X ^ 12) := by
  have h := series_eq_of_polyTrim even_cleared_poly_eq
  have hlhs : listToSeries evenLhsList =
      evenPStar * (1 + PowerSeries.X ^ 2 + PowerSeries.X ^ 4) ^ 2 * (1 + PowerSeries.X ^ 3) := by
    rw [evenLhsList, listToSeries_polyMul, listToSeries_polyMul, listToSeries_evenPStar,
      listToSeries_polyPow]
    have h1 : listToSeries [1, 0, 1, 0, 1] = 1 + PowerSeries.X ^ 2 + PowerSeries.X ^ 4 := by
      simp only [listToSeries, map_one, map_zero]; ring
    have h2 : listToSeries [1, 0, 0, 1] = 1 + PowerSeries.X ^ 3 := by
      simp only [listToSeries, map_one, map_zero]; ring
    rw [h1, h2]
  have hrhs : listToSeries evenRhsList =
      ∑ r : Fin 6, PowerSeries.X ^ r.1 * (1 - PowerSeries.X ^ 6) ^ 3 * evenPrefixPoly r +
      ∑ r : Fin 6, PowerSeries.X ^ (78 + r.1) *
        (PowerSeries.C (evenAlpha r) * (1 - PowerSeries.X ^ 6) ^ 2 +
          PowerSeries.C (evenBeta r) * PowerSeries.X ^ 6 * (1 - PowerSeries.X ^ 6) +
          PowerSeries.C 27 * PowerSeries.X ^ 12) := by
    rw [evenRhsList, listToSeries_polyAdd, listToSeries_polyFinSum, listToSeries_polyFinSum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun r _ ↦ ?_)
      (Finset.sum_congr rfl fun r _ ↦ ?_)
    · rw [listToSeries_polyShift, listToSeries_polyMul, listToSeries_polyPow,
        listToSeries_oneSubX6, listToSeries_evenPrefixPoly, mul_assoc]
    · rw [listToSeries_polyShift, listToSeries_polyAdd, listToSeries_polyAdd,
        listToSeries_polyScale, listToSeries_polyPow, listToSeries_polyScale,
        listToSeries_polyShift, listToSeries_oneSubX6, listToSeries_polyMono]
      ring
  rw [← hlhs, ← hrhs]
  exact h

/-- Rational series decomposition of `evenQ` into a degree-77 prefix and six periodic cubic tails
modulo $6$. -/
theorem evenQ_eq_certificate :
    evenQ =
      ∑ r : Fin 6, PowerSeries.X ^ r.1 * evenPrefixPoly r +
      ∑ r : Fin 6, PowerSeries.X ^ (78 + r.1) *
        (PowerSeries.C (evenAlpha r) * eulerFactorInv 6 +
          PowerSeries.C (evenBeta r) * PowerSeries.X ^ 6 * eulerFactorInv 6 ^ 2 +
          PowerSeries.C 27 * PowerSeries.X ^ 12 * eulerFactorInv 6 ^ 3) := by
  have h6 : (1 - PowerSeries.X ^ 6) * eulerFactorInv 6 = 1 :=
    one_sub_X_pow_mul_eulerFactorInv (by omega : 1 ≤ 6)
  have hQ : evenQ =
      evenPStar * (1 + PowerSeries.X ^ 2 + PowerSeries.X ^ 4) ^ 2 * (1 + PowerSeries.X ^ 3) *
        eulerFactorInv 6 ^ 3 := by
    rw [evenQ_def, eulerFactorInv_two_eq, eulerFactorInv_three_eq]; ring
  rw [hQ, even_cleared_identity, add_mul, Finset.sum_mul, Finset.sum_mul]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun r _ ↦ ?_)
    (Finset.sum_congr rfl fun r _ ↦ ?_)
  · calc PowerSeries.X ^ r.1 * (1 - PowerSeries.X ^ 6) ^ 3 * evenPrefixPoly r *
            eulerFactorInv 6 ^ 3
        = PowerSeries.X ^ r.1 * evenPrefixPoly r *
            ((1 - PowerSeries.X ^ 6) * eulerFactorInv 6) ^ 3 := by ring
      _ = PowerSeries.X ^ r.1 * evenPrefixPoly r := by rw [h6, one_pow, mul_one]
  · calc PowerSeries.X ^ (78 + r.1) *
            (PowerSeries.C (evenAlpha r) * (1 - PowerSeries.X ^ 6) ^ 2 +
              PowerSeries.C (evenBeta r) * PowerSeries.X ^ 6 * (1 - PowerSeries.X ^ 6) +
              PowerSeries.C 27 * PowerSeries.X ^ 12) * eulerFactorInv 6 ^ 3
        = PowerSeries.X ^ (78 + r.1) *
            (PowerSeries.C (evenAlpha r) *
                ((1 - PowerSeries.X ^ 6) * eulerFactorInv 6) ^ 2 * eulerFactorInv 6 +
              PowerSeries.C (evenBeta r) * PowerSeries.X ^ 6 *
                ((1 - PowerSeries.X ^ 6) * eulerFactorInv 6) * eulerFactorInv 6 ^ 2 +
              PowerSeries.C 27 * PowerSeries.X ^ 12 * eulerFactorInv 6 ^ 3) := by ring
      _ = PowerSeries.X ^ (78 + r.1) *
            (PowerSeries.C (evenAlpha r) * eulerFactorInv 6 +
              PowerSeries.C (evenBeta r) * PowerSeries.X ^ 6 * eulerFactorInv 6 ^ 2 +
              PowerSeries.C 27 * PowerSeries.X ^ 12 * eulerFactorInv 6 ^ 3) := by
          rw [h6]; ring

private lemma coeff_evenPrefixTerm (r : Fin 6) (n : ℕ) :
    (PowerSeries.X ^ r.1 * evenPrefixPoly r).coeff n =
      ∑ j : Fin 13, if n = r.1 + 6 * j.1 then evenPrefixCoeff r j else 0 := by
  rw [evenPrefixPoly_def, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmul : PowerSeries.X ^ r.1 * (PowerSeries.C (evenPrefixCoeff r j) *
      PowerSeries.X ^ (6 * j.1)) =
      PowerSeries.C (evenPrefixCoeff r j) * PowerSeries.X ^ (r.1 + 6 * j.1) := by
    rw [pow_add]; ring
  rw [hmul, PowerSeries.coeff_C_mul_X_pow]

/-- Exact prefix coefficients of `evenQ` for all $n < 78$. -/
theorem coeff_evenQ_prefix {n : ℕ} (hn : n < 78) :
    evenQ.coeff n =
      evenPrefixCoeff ⟨n % 6, Nat.mod_lt n (by omega)⟩ ⟨n / 6, by omega⟩ := by
  rw [evenQ_eq_certificate, map_add, coeff_sum_shift_of_lt 78 _ hn, add_zero, map_sum]
  let r₀ : Fin 6 := ⟨n % 6, Nat.mod_lt n (by omega)⟩
  let j₀ : Fin 13 := ⟨n / 6, by omega⟩
  rw [Finset.sum_eq_single r₀]
  · rw [coeff_evenPrefixTerm, Finset.sum_eq_single j₀]
    · have heq : n = r₀.1 + 6 * j₀.1 := by dsimp [r₀, j₀]; omega
      split_ifs; rfl
    · intro j _ hj
      have hne : n ≠ r₀.1 + 6 * j.1 := fun h ↦ hj (Fin.ext (by dsimp [r₀, j₀] at h ⊢; omega))
      simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ j₀))
  · intro r _ hr
    rw [coeff_evenPrefixTerm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : n ≠ r.1 + 6 * j.1 := fun h ↦ hr (Fin.ext (by dsimp [r₀]; have := r.2; omega))
    simp [hne]
  · intro h; exact False.elim (h (Finset.mem_univ r₀))

/-- Exact quadratic tail coefficient formula for `evenQ` at degrees $78 + r + 6m$. -/
theorem coeff_evenQ_tail (r : Fin 6) (m : ℕ) :
    evenQ.coeff (78 + r.1 + 6 * m) =
      evenAlpha r + evenBeta r * (m : ℤ) + 27 * ((m * (m - 1) / 2 : ℕ) : ℤ) := by
  rw [evenQ_eq_certificate, map_add]
  have hpre :
      (∑ s : Fin 6, PowerSeries.X ^ s.1 * evenPrefixPoly s).coeff (78 + r.1 + 6 * m) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [coeff_evenPrefixTerm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : 78 + r.1 + 6 * m ≠ s.1 + 6 * j.1 := by have := s.2; have := j.2; omega
    simp [hne]
  rw [hpre, zero_add, coeff_sum_shift_mod_six 78 _ _ r m]
  · rw [map_add, map_add, PowerSeries.coeff_C_mul, mul_assoc, PowerSeries.coeff_C_mul,
      mul_assoc, PowerSeries.coeff_C_mul, coeff_eulerFactorInv (by omega : 1 ≤ 6),
      coeff_X6_mul_eulerFactorInv_six_sq, coeff_X12_mul_eulerFactorInv_six_cube]
    have hdvd : 6 ∣ 6 * m := dvd_mul_right 6 m
    have hdiv : 6 * m / 6 = m := Nat.mul_div_cancel_left m (by omega)
    simp only [hdvd, ↓reduceIte, hdiv, mul_one]
  · intro s n hnd
    rw [map_add, map_add, PowerSeries.coeff_C_mul, mul_assoc, PowerSeries.coeff_C_mul,
      mul_assoc, PowerSeries.coeff_C_mul, coeff_eulerFactorInv (by omega : 1 ≤ 6),
      coeff_X6_mul_eulerFactorInv_six_sq, coeff_X12_mul_eulerFactorInv_six_cube]
    simp [hnd]

/-- Exact value $[x^3] Q = -1$. -/
theorem coeff_evenQ_three : evenQ.coeff 3 = -1 := by
  rw [coeff_evenQ_prefix (by omega : 3 < 78)]; rfl

private lemma evenPrefixCoeff_nonneg_of_ne_three :
    ∀ (r : Fin 6) (j : Fin 13), r.1 + 6 * j.1 ≠ 3 → 0 ≤ evenPrefixCoeff r j := by decide

private lemma evenPrefixCoeff_ge_two_of_ge_four :
    ∀ (r : Fin 6) (j : Fin 13), 4 ≤ r.1 + 6 * j.1 → 2 ≤ evenPrefixCoeff r j := by decide

private lemma evenAlpha_ge_two_and_beta_nonneg :
    ∀ r : Fin 6, 2 ≤ evenAlpha r ∧ 0 ≤ evenBeta r := by decide

/-- Every coefficient $[x^n] Q$ for $n \ge 4$ satisfies $[x^n] Q \ge 2$. -/
theorem coeff_evenQ_ge_two {n : ℕ} (hn : 4 ≤ n) : 2 ≤ evenQ.coeff n := by
  by_cases h78 : n < 78
  · rw [coeff_evenQ_prefix h78]
    exact evenPrefixCoeff_ge_two_of_ge_four
      ⟨n % 6, Nat.mod_lt n (by omega)⟩ ⟨n / 6, by omega⟩ (by dsimp only; omega)
  · let r : Fin 6 := ⟨(n - 78) % 6, Nat.mod_lt (n - 78) (by omega)⟩
    let m : ℕ := (n - 78) / 6
    rw [show n = 78 + r.1 + 6 * m by dsimp [r, m]; omega, coeff_evenQ_tail]
    have ⟨hα, hβ⟩ := evenAlpha_ge_two_and_beta_nonneg r
    have hm1 : 0 ≤ evenBeta r * (m : ℤ) := mul_nonneg hβ (Nat.cast_nonneg m)
    have hm2 : (0 : ℤ) ≤ 27 * ((m * (m - 1) / 2 : ℕ) : ℤ) := by positivity
    linarith

/-- Every coefficient $[x^n] Q$ with $n \ne 3$ is nonnegative. -/
theorem coeff_evenQ_nonneg {n : ℕ} (hn : n ≠ 3) : 0 ≤ evenQ.coeff n := by
  by_cases h78 : n < 78
  · rw [coeff_evenQ_prefix h78]
    exact evenPrefixCoeff_nonneg_of_ne_three
      ⟨n % 6, Nat.mod_lt n (by omega)⟩ ⟨n / 6, by omega⟩ (by dsimp only; omega)
  · have h2 := coeff_evenQ_ge_two (n := n) (by omega)
    omega

/-- The shifted rational series $Q(x) + x^3$ has nonnegative integer coefficients. -/
theorem isNonnegZ_evenQ_add_X_cube : IsNonnegZ (evenQ + PowerSeries.X ^ 3) := by
  rw [isNonnegZ_iff]
  intro n
  rw [map_add, PowerSeries.coeff_X_pow]
  by_cases hn : n = 3
  · subst hn; simp [coeff_evenQ_three]
  · simp only [hn, ↓reduceIte, add_zero]; exact coeff_evenQ_nonneg hn

/-- Combined rational bounds for `evenQ`: $[x^3] Q = -1$, $[x^n] Q \ge 0$ for $n \ne 3$,
$[x^n] Q \ge 2$ for $n \ge 4$, and $Q + x^3 \ge 0$. -/
theorem evenQ_bounds :
    evenQ.coeff 3 = -1 ∧
      (∀ n : ℕ, n ≠ 3 → 0 ≤ evenQ.coeff n) ∧
      (∀ n : ℕ, 4 ≤ n → 2 ≤ evenQ.coeff n) ∧
      IsNonnegZ (evenQ + PowerSeries.X ^ 3) :=
  ⟨coeff_evenQ_three, fun _ hn ↦ coeff_evenQ_nonneg hn, fun _ hn ↦ coeff_evenQ_ge_two hn,
    isNonnegZ_evenQ_add_X_cube⟩

/-! ### Five odd-slice rational certificates -/

/-- The first odd-slice bad-block polynomial
$P_0(x) = (1 - x^2)^2 ((1 - x^2)^2 + x^4 (1 - x^4)^2)$. -/
noncomputable def oddP0 : SeriesZ :=
  (1 - PowerSeries.X ^ 2) ^ 2 *
    ((1 - PowerSeries.X ^ 2) ^ 2 + PowerSeries.X ^ 4 * (1 - PowerSeries.X ^ 4) ^ 2)

/-- Definitional formula for `oddP0`. -/
lemma oddP0_def :
    oddP0 = (1 - PowerSeries.X ^ 2) ^ 2 *
      ((1 - PowerSeries.X ^ 2) ^ 2 + PowerSeries.X ^ 4 * (1 - PowerSeries.X ^ 4) ^ 2) := by rfl

/-- The second odd-slice bad-block polynomial
$P_2(x) = (1 - x^4)^2 ((1 - x^2)^2 + x^4 (1 - x^4)^2)$. -/
noncomputable def oddP2 : SeriesZ :=
  (1 - PowerSeries.X ^ 4) ^ 2 *
    ((1 - PowerSeries.X ^ 2) ^ 2 + PowerSeries.X ^ 4 * (1 - PowerSeries.X ^ 4) ^ 2)

/-- Definitional formula for `oddP2`. -/
lemma oddP2_def :
    oddP2 = (1 - PowerSeries.X ^ 4) ^ 2 *
      ((1 - PowerSeries.X ^ 2) ^ 2 + PowerSeries.X ^ 4 * (1 - PowerSeries.X ^ 4) ^ 2) := by rfl

/-- The third odd-slice bad-block polynomial
$P_3(x) = (1 - x^2)^2 (x^2 (1 - x^3)^2 + x^8 (1 - x^5)^2)$. -/
noncomputable def oddP3 : SeriesZ :=
  (1 - PowerSeries.X ^ 2) ^ 2 *
    (PowerSeries.X ^ 2 * (1 - PowerSeries.X ^ 3) ^ 2 +
      PowerSeries.X ^ 8 * (1 - PowerSeries.X ^ 5) ^ 2)

/-- Definitional formula for `oddP3`. -/
lemma oddP3_def :
    oddP3 = (1 - PowerSeries.X ^ 2) ^ 2 *
      (PowerSeries.X ^ 2 * (1 - PowerSeries.X ^ 3) ^ 2 +
        PowerSeries.X ^ 8 * (1 - PowerSeries.X ^ 5) ^ 2) := by rfl

/-- Exact quotient of `oddP0` by $1 - x$. -/
noncomputable def oddP0Quot : SeriesZ :=
  (1 + PowerSeries.X) * (1 - PowerSeries.X ^ 2) *
    ((1 - PowerSeries.X ^ 2) ^ 2 + PowerSeries.X ^ 4 * (1 - PowerSeries.X ^ 4) ^ 2)

/-- Definitional formula for `oddP0Quot`. -/
lemma oddP0Quot_def :
    oddP0Quot = (1 + PowerSeries.X) * (1 - PowerSeries.X ^ 2) *
      ((1 - PowerSeries.X ^ 2) ^ 2 + PowerSeries.X ^ 4 * (1 - PowerSeries.X ^ 4) ^ 2) := by rfl

/-- Exact quotient of `oddP2` by $1 - x$. -/
noncomputable def oddP2Quot : SeriesZ :=
  (1 + PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 3) * (1 - PowerSeries.X ^ 4) *
    ((1 - PowerSeries.X ^ 2) ^ 2 + PowerSeries.X ^ 4 * (1 - PowerSeries.X ^ 4) ^ 2)

/-- Definitional formula for `oddP2Quot`. -/
lemma oddP2Quot_def :
    oddP2Quot =
      (1 + PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 3) * (1 - PowerSeries.X ^ 4) *
        ((1 - PowerSeries.X ^ 2) ^ 2 + PowerSeries.X ^ 4 * (1 - PowerSeries.X ^ 4) ^ 2) := by rfl

/-- Exact quotient of `oddP3` by $1 - x$. -/
noncomputable def oddP3Quot : SeriesZ :=
  (1 + PowerSeries.X) * (1 - PowerSeries.X ^ 2) *
    (PowerSeries.X ^ 2 * (1 - PowerSeries.X ^ 3) ^ 2 +
      PowerSeries.X ^ 8 * (1 - PowerSeries.X ^ 5) ^ 2)

/-- Definitional formula for `oddP3Quot`. -/
lemma oddP3Quot_def :
    oddP3Quot = (1 + PowerSeries.X) * (1 - PowerSeries.X ^ 2) *
      (PowerSeries.X ^ 2 * (1 - PowerSeries.X ^ 3) ^ 2 +
        PowerSeries.X ^ 8 * (1 - PowerSeries.X ^ 5) ^ 2) := by rfl

/-- Index type for the five odd-slice kernels $H_1, H_0, I, J_0, H$. -/
inductive OddKernelIdx : Type
  | H1 | H0 | I | J0 | H
  deriving DecidableEq

/-- Finite enumeration instance for `OddKernelIdx`. -/
instance instFintypeOddKernelIdx : Fintype OddKernelIdx where
  elems := {.H1, .H0, .I, .J0, .H}
  complete := by intro i; cases i <;> simp

/-- Numerator polynomial $N_i(x)$ of the $i$-th odd-slice kernel. -/
noncomputable def oddKernelNum : OddKernelIdx → SeriesZ
  | .H1 => oddP0 + (2 * PowerSeries.X + 4 * PowerSeries.X ^ 2) * (1 - PowerSeries.X)
  | .H0 => oddP0 + (4 * PowerSeries.X + 2 * PowerSeries.X ^ 2) * (1 - PowerSeries.X)
  | .I  => oddP2 + (2 + 4 * PowerSeries.X) * (1 - PowerSeries.X)
  | .J0 => oddP3 + (1 + 2 * PowerSeries.X ^ 3) * (1 - PowerSeries.X)
  | .H  => PowerSeries.X * oddP2 + 2 * oddP3 + (2 + 4 * PowerSeries.X ^ 3) * (1 - PowerSeries.X)

/-- Definitional formula for `oddKernelNum`. -/
lemma oddKernelNum_def (i : OddKernelIdx) :
    oddKernelNum i =
      match i with
      | .H1 => oddP0 + (2 * PowerSeries.X + 4 * PowerSeries.X ^ 2) * (1 - PowerSeries.X)
      | .H0 => oddP0 + (4 * PowerSeries.X + 2 * PowerSeries.X ^ 2) * (1 - PowerSeries.X)
      | .I  => oddP2 + (2 + 4 * PowerSeries.X) * (1 - PowerSeries.X)
      | .J0 => oddP3 + (1 + 2 * PowerSeries.X ^ 3) * (1 - PowerSeries.X)
      | .H  =>
          PowerSeries.X * oddP2 + 2 * oddP3 + (2 + 4 * PowerSeries.X ^ 3) * (1 - PowerSeries.X) :=
  by cases i <;> rfl

@[simp] lemma oddKernelNum_H1 :
    oddKernelNum .H1 =
      oddP0 + (2 * PowerSeries.X + 4 * PowerSeries.X ^ 2) * (1 - PowerSeries.X) := by rfl

@[simp] lemma oddKernelNum_H0 :
    oddKernelNum .H0 =
      oddP0 + (4 * PowerSeries.X + 2 * PowerSeries.X ^ 2) * (1 - PowerSeries.X) := by rfl

@[simp] lemma oddKernelNum_I :
    oddKernelNum .I = oddP2 + (2 + 4 * PowerSeries.X) * (1 - PowerSeries.X) := by rfl

@[simp] lemma oddKernelNum_J0 :
    oddKernelNum .J0 = oddP3 + (1 + 2 * PowerSeries.X ^ 3) * (1 - PowerSeries.X) := by rfl

@[simp] lemma oddKernelNum_H :
    oddKernelNum .H =
      PowerSeries.X * oddP2 + 2 * oddP3 + (2 + 4 * PowerSeries.X ^ 3) * (1 - PowerSeries.X) := by
  rfl

/-- Exact polynomial quotient $N_i(x) / (1 - x)$ of the $i$-th odd-slice numerator. -/
noncomputable def oddKernelQuot : OddKernelIdx → SeriesZ
  | .H1 => oddP0Quot + (2 * PowerSeries.X + 4 * PowerSeries.X ^ 2)
  | .H0 => oddP0Quot + (4 * PowerSeries.X + 2 * PowerSeries.X ^ 2)
  | .I  => oddP2Quot + (2 + 4 * PowerSeries.X)
  | .J0 => oddP3Quot + (1 + 2 * PowerSeries.X ^ 3)
  | .H  => PowerSeries.X * oddP2Quot + 2 * oddP3Quot + (2 + 4 * PowerSeries.X ^ 3)

/-- Definitional formula for `oddKernelQuot`. -/
lemma oddKernelQuot_def (i : OddKernelIdx) :
    oddKernelQuot i =
      match i with
      | .H1 => oddP0Quot + (2 * PowerSeries.X + 4 * PowerSeries.X ^ 2)
      | .H0 => oddP0Quot + (4 * PowerSeries.X + 2 * PowerSeries.X ^ 2)
      | .I  => oddP2Quot + (2 + 4 * PowerSeries.X)
      | .J0 => oddP3Quot + (1 + 2 * PowerSeries.X ^ 3)
      | .H  => PowerSeries.X * oddP2Quot + 2 * oddP3Quot + (2 + 4 * PowerSeries.X ^ 3) := by
  cases i <;> rfl

@[simp] lemma oddKernelQuot_H1 :
    oddKernelQuot .H1 = oddP0Quot + (2 * PowerSeries.X + 4 * PowerSeries.X ^ 2) := by rfl

@[simp] lemma oddKernelQuot_H0 :
    oddKernelQuot .H0 = oddP0Quot + (4 * PowerSeries.X + 2 * PowerSeries.X ^ 2) := by rfl

@[simp] lemma oddKernelQuot_I :
    oddKernelQuot .I = oddP2Quot + (2 + 4 * PowerSeries.X) := by rfl

@[simp] lemma oddKernelQuot_J0 :
    oddKernelQuot .J0 = oddP3Quot + (1 + 2 * PowerSeries.X ^ 3) := by rfl

@[simp] lemma oddKernelQuot_H :
    oddKernelQuot .H =
      PowerSeries.X * oddP2Quot + 2 * oddP3Quot + (2 + 4 * PowerSeries.X ^ 3) := by rfl

/-- The rational odd-slice kernel $Q_i(x) = N_i(x) / ((1 - x)(1 - x^2)(1 - x^3))$. -/
noncomputable def oddKernelQ (i : OddKernelIdx) : SeriesZ :=
  oddKernelNum i * eulerFactorInv 1 * eulerFactorInv 2 * eulerFactorInv 3

/-- Definitional formula for `oddKernelQ`. -/
lemma oddKernelQ_def (i : OddKernelIdx) :
    oddKernelQ i = oddKernelNum i * eulerFactorInv 1 * eulerFactorInv 2 * eulerFactorInv 3 := by
  rfl

/-- The full odd-slice kernel $N_i(x) / E(x)$ with denominator $E(x) = (x; x)_\infty$. -/
noncomputable def oddKernelFull (i : OddKernelIdx) : SeriesZ := oddKernelNum i * eulerEInv

/-- Definitional formula for `oddKernelFull`. -/
lemma oddKernelFull_def (i : OddKernelIdx) :
    oddKernelFull i = oddKernelNum i * eulerEInv := by rfl

/-- Explicit prefix coefficients $d_{i, n}$ ($0 \le n < 18$) of the five odd-slice
certificates. -/
def oddPrefixCoeff (i : OddKernelIdx) (n : Fin 18) : ℤ :=
  match i with
  | .H1 => ![1, 3, 2, 1, 9, 6, 5, 11, 8, 5, 15, 10, 10, 18, 14, 12, 22, 16] n
  | .H0 => ![1, 5, 0, 3, 9, 6, 5, 13, 6, 7, 15, 10, 10, 20, 12, 14, 22, 16] n
  | .I  => ![3, 5, 2, 7, 6, 5, 11, 12, 7, 15, 10, 7, 16, 13, 11, 22, 16, 16] n
  | .J0 => ![1, 0, 2, 4, 1, 2, 3, 3, 5, 7, 4, 7, 8, 4, 6, 10, 5, 8] n
  | .H  => ![2, 1, 5, 8, 3, 4, 5, 9, 12, 13, 11, 12, 11, 10, 9, 17, 14, 14] n

/-- Definitional formula for `oddPrefixCoeff`. -/
lemma oddPrefixCoeff_def (i : OddKernelIdx) (n : Fin 18) :
    oddPrefixCoeff i n =
      match i with
      | .H1 => ![1, 3, 2, 1, 9, 6, 5, 11, 8, 5, 15, 10, 10, 18, 14, 12, 22, 16] n
      | .H0 => ![1, 5, 0, 3, 9, 6, 5, 13, 6, 7, 15, 10, 10, 20, 12, 14, 22, 16] n
      | .I  => ![3, 5, 2, 7, 6, 5, 11, 12, 7, 15, 10, 7, 16, 13, 11, 22, 16, 16] n
      | .J0 => ![1, 0, 2, 4, 1, 2, 3, 3, 5, 7, 4, 7, 8, 4, 6, 10, 5, 8] n
      | .H  => ![2, 1, 5, 8, 3, 4, 5, 9, 12, 13, 11, 12, 11, 10, 9, 17, 14, 14] n := by rfl

/-- Constant tail parameters $a_{i, r}$ ($0 \le r < 6$) of the five odd-slice certificates. -/
def oddTailA (i : OddKernelIdx) (r : Fin 6) : ℤ :=
  match i with
  | .H1 => ![16, 24, 20, 18, 28, 22] r
  | .H0 => ![16, 26, 18, 20, 28, 22] r
  | .I  => ![24, 20, 18, 28, 22, 22] r
  | .J0 => ![12, 8, 9, 14, 9, 11] r
  | .H  => ![22, 20, 16, 26, 22, 20] r

/-- Definitional formula for `oddTailA`. -/
lemma oddTailA_def (i : OddKernelIdx) (r : Fin 6) :
    oddTailA i r =
      match i with
      | .H1 => ![16, 24, 20, 18, 28, 22] r
      | .H0 => ![16, 26, 18, 20, 28, 22] r
      | .I  => ![24, 20, 18, 28, 22, 22] r
      | .J0 => ![12, 8, 9, 14, 9, 11] r
      | .H  => ![22, 20, 16, 26, 22, 20] r := by rfl

/-- Linear tail slope $s_i$ of the $i$-th odd-slice certificate. -/
def oddTailS : OddKernelIdx → ℤ
  | .H1 => 6 | .H0 => 6 | .I => 6 | .J0 => 3 | .H => 6

/-- Definitional formula for `oddTailS`. -/
lemma oddTailS_def (i : OddKernelIdx) :
    oddTailS i = match i with | .H1 => 6 | .H0 => 6 | .I => 6 | .J0 => 3 | .H => 6 := by
  cases i <;> rfl

@[simp] lemma oddTailS_H1 : oddTailS .H1 = 6 := by rfl
@[simp] lemma oddTailS_H0 : oddTailS .H0 = 6 := by rfl
@[simp] lemma oddTailS_I : oddTailS .I = 6 := by rfl
@[simp] lemma oddTailS_J0 : oddTailS .J0 = 3 := by rfl
@[simp] lemma oddTailS_H : oddTailS .H = 6 := by rfl

/-- Exact divisibility of each odd-slice numerator $N_i(x)$ by $1 - x$. -/
theorem one_sub_X_mul_oddKernelQuot (i : OddKernelIdx) :
    (1 - PowerSeries.X) * oddKernelQuot i = oddKernelNum i := by
  cases i <;>
    simp only [oddKernelQuot_H1, oddKernelQuot_H0, oddKernelQuot_I, oddKernelQuot_J0,
      oddKernelQuot_H, oddKernelNum_H1, oddKernelNum_H0, oddKernelNum_I, oddKernelNum_J0,
      oddKernelNum_H, oddP0_def, oddP2_def, oddP3_def, oddP0Quot_def, oddP2Quot_def,
      oddP3Quot_def] <;>
    ring

private def oddP0QuotList : List ℤ :=
  polyMul (polyMul [1, 1] [1, 0, -1])
    (polyAdd (polyPow [1, 0, -1] 2) (polyShift 4 (polyPow [1, 0, 0, 0, -1] 2)))

private def oddP2QuotList : List ℤ :=
  polyMul (polyMul [1, 1, 1, 1] [1, 0, 0, 0, -1])
    (polyAdd (polyPow [1, 0, -1] 2) (polyShift 4 (polyPow [1, 0, 0, 0, -1] 2)))

private def oddP3QuotList : List ℤ :=
  polyMul (polyMul [1, 1] [1, 0, -1])
    (polyAdd (polyShift 2 (polyPow [1, 0, 0, -1] 2))
      (polyShift 8 (polyPow [1, 0, 0, 0, 0, -1] 2)))

private def oddKernelQuotList : OddKernelIdx → List ℤ
  | .H1 => polyAdd oddP0QuotList [0, 2, 4]
  | .H0 => polyAdd oddP0QuotList [0, 4, 2]
  | .I  => polyAdd oddP2QuotList [2, 4]
  | .J0 => polyAdd oddP3QuotList [1, 0, 0, 2]
  | .H  => polyAdd (polyAdd (polyShift 1 oddP2QuotList) (polyScale 2 oddP3QuotList)) [2, 0, 0, 4]

private def oddLhsList (i : OddKernelIdx) : List ℤ :=
  polyMul (polyMul (oddKernelQuotList i) [1, 0, 1, 0, 1]) [1, 0, 0, 1]

private def oddRhsList (i : OddKernelIdx) : List ℤ :=
  polyAdd
    (polyMul (polyPow oneSubX6List 2)
      (polyFinSum fun n : Fin 18 ↦ polyMono (oddPrefixCoeff i n) n.1))
    (polyFinSum fun r : Fin 6 ↦
      polyShift (18 + r.1)
        (polyAdd (polyScale (oddTailA i r) oneSubX6List) (polyMono (oddTailS i) 6)))

private lemma listToSeries_oddP0Quot : listToSeries oddP0QuotList = oddP0Quot := by
  rw [oddP0Quot_def, oddP0QuotList]
  simp only [listToSeries_polyMul, listToSeries_polyAdd, listToSeries_polyShift,
    listToSeries_polyPow, listToSeries, map_one, map_zero, map_neg]; ring

private lemma listToSeries_oddP2Quot : listToSeries oddP2QuotList = oddP2Quot := by
  rw [oddP2Quot_def, oddP2QuotList]
  simp only [listToSeries_polyMul, listToSeries_polyAdd, listToSeries_polyShift,
    listToSeries_polyPow, listToSeries, map_one, map_zero, map_neg]; ring

private lemma listToSeries_oddP3Quot : listToSeries oddP3QuotList = oddP3Quot := by
  rw [oddP3Quot_def, oddP3QuotList]
  simp only [listToSeries_polyMul, listToSeries_polyAdd, listToSeries_polyShift,
    listToSeries_polyPow, listToSeries, map_one, map_zero, map_neg]; ring

private lemma listToSeries_oddKernelQuot (i : OddKernelIdx) :
    listToSeries (oddKernelQuotList i) = oddKernelQuot i := by
  cases i
  · rw [oddKernelQuotList, oddKernelQuot_H1, listToSeries_polyAdd, listToSeries_oddP0Quot]
    simp only [listToSeries, map_zero, map_ofNat]; ring
  · rw [oddKernelQuotList, oddKernelQuot_H0, listToSeries_polyAdd, listToSeries_oddP0Quot]
    simp only [listToSeries, map_zero, map_ofNat]; ring
  · rw [oddKernelQuotList, oddKernelQuot_I, listToSeries_polyAdd, listToSeries_oddP2Quot]
    simp only [listToSeries, map_ofNat]; ring
  · rw [oddKernelQuotList, oddKernelQuot_J0, listToSeries_polyAdd, listToSeries_oddP3Quot]
    simp only [listToSeries, map_one, map_zero, map_ofNat]; ring
  · rw [oddKernelQuotList, oddKernelQuot_H, listToSeries_polyAdd, listToSeries_polyAdd,
      listToSeries_polyShift, listToSeries_polyScale, listToSeries_oddP2Quot,
      listToSeries_oddP3Quot]
    simp only [listToSeries, map_zero, map_ofNat]; ring

private lemma odd_cleared_poly_eq (i : OddKernelIdx) :
    polyTrim (oddLhsList i) = polyTrim (oddRhsList i) := by
  cases i <;> decide

/-- Finite cleared polynomial identities for all five odd-slice rational certificates. -/
theorem odd_cleared_identity (i : OddKernelIdx) :
    oddKernelQuot i * (1 + PowerSeries.X ^ 2 + PowerSeries.X ^ 4) * (1 + PowerSeries.X ^ 3) =
      (1 - PowerSeries.X ^ 6) ^ 2 *
        (∑ n : Fin 18, PowerSeries.C (oddPrefixCoeff i n) * PowerSeries.X ^ n.1) +
      ∑ r : Fin 6, PowerSeries.X ^ (18 + r.1) *
        (PowerSeries.C (oddTailA i r) * (1 - PowerSeries.X ^ 6) +
          PowerSeries.C (oddTailS i) * PowerSeries.X ^ 6) := by
  have h := series_eq_of_polyTrim (odd_cleared_poly_eq i)
  have hlhs : listToSeries (oddLhsList i) =
      oddKernelQuot i * (1 + PowerSeries.X ^ 2 + PowerSeries.X ^ 4) *
        (1 + PowerSeries.X ^ 3) := by
    rw [oddLhsList, listToSeries_polyMul, listToSeries_polyMul, listToSeries_oddKernelQuot]
    have h1 : listToSeries [1, 0, 1, 0, 1] = 1 + PowerSeries.X ^ 2 + PowerSeries.X ^ 4 := by
      simp only [listToSeries, map_one, map_zero]; ring
    have h2 : listToSeries [1, 0, 0, 1] = 1 + PowerSeries.X ^ 3 := by
      simp only [listToSeries, map_one, map_zero]; ring
    rw [h1, h2]
  have hrhs : listToSeries (oddRhsList i) =
      (1 - PowerSeries.X ^ 6) ^ 2 *
        (∑ n : Fin 18, PowerSeries.C (oddPrefixCoeff i n) * PowerSeries.X ^ n.1) +
      ∑ r : Fin 6, PowerSeries.X ^ (18 + r.1) *
        (PowerSeries.C (oddTailA i r) * (1 - PowerSeries.X ^ 6) +
          PowerSeries.C (oddTailS i) * PowerSeries.X ^ 6) := by
    rw [oddRhsList, listToSeries_polyAdd, listToSeries_polyMul, listToSeries_polyPow,
      listToSeries_oneSubX6, listToSeries_polyFinSum, listToSeries_polyFinSum]
    refine congrArg₂ (· + ·)
      (congrArg ((1 - PowerSeries.X ^ 6) ^ 2 * ·)
        (Finset.sum_congr rfl fun _ _ ↦ listToSeries_polyMono _ _))
      (Finset.sum_congr rfl fun r _ ↦ ?_)
    rw [listToSeries_polyShift, listToSeries_polyAdd, listToSeries_polyScale,
      listToSeries_oneSubX6, listToSeries_polyMono]
  rw [← hlhs, ← hrhs]
  exact h

/-- Rational series decomposition of each odd-slice kernel $Q_i(x)$ into a degree-17 prefix and
six linear arithmetic-progression tails modulo $6$. -/
theorem oddKernelQ_eq_certificate (i : OddKernelIdx) :
    oddKernelQ i =
      ∑ n : Fin 18, PowerSeries.C (oddPrefixCoeff i n) * PowerSeries.X ^ n.1 +
      ∑ r : Fin 6, PowerSeries.X ^ (18 + r.1) *
        (PowerSeries.C (oddTailA i r) * eulerFactorInv 6 +
          PowerSeries.C (oddTailS i) * PowerSeries.X ^ 6 * eulerFactorInv 6 ^ 2) := by
  have h1 : (1 - PowerSeries.X) * eulerFactorInv 1 = 1 := by
    simpa [pow_one] using one_sub_X_pow_mul_eulerFactorInv (d := 1) le_rfl
  have h6 : (1 - PowerSeries.X ^ 6) * eulerFactorInv 6 = 1 :=
    one_sub_X_pow_mul_eulerFactorInv (by omega : 1 ≤ 6)
  have hQ : oddKernelQ i =
      oddKernelQuot i * (1 + PowerSeries.X ^ 2 + PowerSeries.X ^ 4) * (1 + PowerSeries.X ^ 3) *
        eulerFactorInv 6 ^ 2 := by
    rw [oddKernelQ_def, ← one_sub_X_mul_oddKernelQuot i, eulerFactorInv_two_eq,
      eulerFactorInv_three_eq]
    calc (1 - PowerSeries.X) * oddKernelQuot i * eulerFactorInv 1 *
            ((1 + PowerSeries.X ^ 2 + PowerSeries.X ^ 4) * eulerFactorInv 6) *
            ((1 + PowerSeries.X ^ 3) * eulerFactorInv 6)
        = ((1 - PowerSeries.X) * eulerFactorInv 1) *
            (oddKernelQuot i * (1 + PowerSeries.X ^ 2 + PowerSeries.X ^ 4) *
              (1 + PowerSeries.X ^ 3) * eulerFactorInv 6 ^ 2) := by ring
      _ = oddKernelQuot i * (1 + PowerSeries.X ^ 2 + PowerSeries.X ^ 4) *
            (1 + PowerSeries.X ^ 3) * eulerFactorInv 6 ^ 2 := by rw [h1, one_mul]
  rw [hQ, odd_cleared_identity i, add_mul, Finset.sum_mul]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun r _ ↦ ?_)
  · calc (1 - PowerSeries.X ^ 6) ^ 2 *
            (∑ n : Fin 18, PowerSeries.C (oddPrefixCoeff i n) * PowerSeries.X ^ n.1) *
            eulerFactorInv 6 ^ 2
        = ((1 - PowerSeries.X ^ 6) * eulerFactorInv 6) ^ 2 *
            (∑ n : Fin 18, PowerSeries.C (oddPrefixCoeff i n) * PowerSeries.X ^ n.1) := by ring
      _ = ∑ n : Fin 18, PowerSeries.C (oddPrefixCoeff i n) * PowerSeries.X ^ n.1 := by
          rw [h6, one_pow, one_mul]
  · calc PowerSeries.X ^ (18 + r.1) *
            (PowerSeries.C (oddTailA i r) * (1 - PowerSeries.X ^ 6) +
              PowerSeries.C (oddTailS i) * PowerSeries.X ^ 6) * eulerFactorInv 6 ^ 2
        = PowerSeries.X ^ (18 + r.1) *
            (PowerSeries.C (oddTailA i r) *
                ((1 - PowerSeries.X ^ 6) * eulerFactorInv 6) * eulerFactorInv 6 +
              PowerSeries.C (oddTailS i) * PowerSeries.X ^ 6 * eulerFactorInv 6 ^ 2) := by ring
      _ = PowerSeries.X ^ (18 + r.1) *
            (PowerSeries.C (oddTailA i r) * eulerFactorInv 6 +
              PowerSeries.C (oddTailS i) * PowerSeries.X ^ 6 * eulerFactorInv 6 ^ 2) := by
          rw [h6]; ring

/-- Exact prefix coefficients of $Q_i(x)$ for all $n < 18$. -/
theorem coeff_oddKernelQ_prefix (i : OddKernelIdx) {n : ℕ} (hn : n < 18) :
    (oddKernelQ i).coeff n = oddPrefixCoeff i ⟨n, hn⟩ := by
  rw [oddKernelQ_eq_certificate i, map_add, coeff_sum_shift_of_lt 18 _ hn, add_zero, map_sum,
    Finset.sum_eq_single (⟨n, hn⟩ : Fin 18)]
  · rw [PowerSeries.coeff_C_mul_X_pow]; simp
  · intro j _ hj
    rw [PowerSeries.coeff_C_mul_X_pow]
    have hne : n ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
    simp [hne]
  · intro h; exact False.elim (h (Finset.mem_univ (⟨n, hn⟩ : Fin 18)))

/-- Exact linear tail coefficient formula for $Q_i(x)$ at degrees $18 + r + 6m$. -/
theorem coeff_oddKernelQ_tail (i : OddKernelIdx) (r : Fin 6) (m : ℕ) :
    (oddKernelQ i).coeff (18 + r.1 + 6 * m) = oddTailA i r + oddTailS i * (m : ℤ) := by
  rw [oddKernelQ_eq_certificate i, map_add]
  have hpre :
      (∑ j : Fin 18, PowerSeries.C (oddPrefixCoeff i j) * PowerSeries.X ^ j.1).coeff
        (18 + r.1 + 6 * m) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [PowerSeries.coeff_C_mul_X_pow]
    have hne : 18 + r.1 + 6 * m ≠ j.1 := by have := j.2; omega
    simp [hne]
  rw [hpre, zero_add, coeff_sum_shift_mod_six 18 _ _ r m]
  · rw [map_add, PowerSeries.coeff_C_mul, mul_assoc, PowerSeries.coeff_C_mul,
      coeff_eulerFactorInv (by omega : 1 ≤ 6), coeff_X6_mul_eulerFactorInv_six_sq]
    have hdvd : 6 ∣ 6 * m := dvd_mul_right 6 m
    have hdiv : 6 * m / 6 = m := Nat.mul_div_cancel_left m (by omega)
    simp only [hdvd, ↓reduceIte, hdiv, mul_one]
  · intro s n hnd
    rw [map_add, PowerSeries.coeff_C_mul, mul_assoc, PowerSeries.coeff_C_mul,
      coeff_eulerFactorInv (by omega : 1 ≤ 6), coeff_X6_mul_eulerFactorInv_six_sq]
    simp [hnd]

/-- Factorization of each full odd-slice kernel as its rational certificate times the Euler tail
$\prod_{k \ge 4} (1 - x^k)^{-1}$. -/
theorem oddKernelFull_eq_mul_tail (i : OddKernelIdx) :
    oddKernelFull i = oddKernelQ i * eulerProd (fun k ↦ if 4 ≤ k then 1 else 0) := by
  have hE : eulerEInv =
      eulerFactorInv 1 * eulerFactorInv 2 * eulerFactorInv 3 *
        eulerProd (fun k ↦ if 4 ≤ k then 1 else 0) := by
    rw [← eulerProd_const_one]
    have hcongr :
        eulerProd (fun _ ↦ 1) =
          eulerProd (fun k ↦
            ((if k = 1 then 1 else 0) + (if k = 2 then 1 else 0) + (if k = 3 then 1 else 0)) +
              (if 4 ≤ k then 1 else 0)) := by
      ext n
      rw [eulerProd_def, eulerProd_def, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      congr 1
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hsum : (if k = 1 then 1 else 0) + (if k = 2 then 1 else 0) +
          (if k = 3 then 1 else 0) + (if 4 ≤ k then 1 else 0) = 1 := by
        split_ifs <;> omega
      rw [hsum]
    rw [hcongr, eulerProd_add, eulerProd_add, eulerProd_add,
      eulerProd_single (by omega : 1 ≤ 1) 1, eulerProd_single (by omega : 1 ≤ 2) 1,
      eulerProd_single (by omega : 1 ≤ 3) 1, pow_one, pow_one, pow_one]
  rw [oddKernelFull_def, oddKernelQ_def, hE]; ring

/-- The Euler tail $\prod_{k \ge 4} (1 - x^k)^{-1}$ has constant term $1$ and zero coefficients
in degrees $1, 2, 3$. -/
lemma coeff_eulerProd_ge_four_lt_four {n : ℕ} (hn : n < 4) :
    (eulerProd (fun k ↦ if 4 ≤ k then 1 else 0)).coeff n = if n = 0 then 1 else 0 := by
  rw [eulerProd_def, PowerSeries.coeff_mk]
  have hprod : (∏ k ∈ Finset.Icc 1 n, eulerFactorInv k ^ (if 4 ≤ k then 1 else 0)) = 1 := by
    refine Finset.prod_eq_one fun k hk ↦ ?_
    have h4 : ¬ 4 ≤ k := by have := (Finset.mem_Icc.mp hk).2; omega
    simp [h4]
  rw [hprod, PowerSeries.coeff_one]

private lemma oddPrefixCoeff_nonneg (i : OddKernelIdx) :
    ∀ n : Fin 18, 0 ≤ oddPrefixCoeff i n := by cases i <;> decide

private lemma oddTailA_ge_one_and_S_nonneg (i : OddKernelIdx) :
    ∀ r : Fin 6, 1 ≤ oddTailA i r ∧ 0 ≤ oddTailS i := by cases i <;> decide

private lemma oddPrefixCoeff_H0_ge_one :
    ∀ n : Fin 18, n.1 ≠ 2 → 1 ≤ oddPrefixCoeff .H0 n := by decide

private lemma oddPrefixCoeff_H_ge_one :
    ∀ n : Fin 18, 1 ≤ oddPrefixCoeff .H n := by decide

/-- Every rational odd-slice kernel $Q_i(x)$ is coefficientwise nonnegative. -/
theorem isNonnegZ_oddKernelQ (i : OddKernelIdx) : IsNonnegZ (oddKernelQ i) := by
  rw [isNonnegZ_iff]
  intro n
  by_cases h18 : n < 18
  · rw [coeff_oddKernelQ_prefix i h18]; exact oddPrefixCoeff_nonneg i ⟨n, h18⟩
  · let r : Fin 6 := ⟨(n - 18) % 6, Nat.mod_lt (n - 18) (by omega)⟩
    let m : ℕ := (n - 18) / 6
    rw [show n = 18 + r.1 + 6 * m by dsimp [r, m]; omega, coeff_oddKernelQ_tail]
    have ⟨hA, hS⟩ := oddTailA_ge_one_and_S_nonneg i r
    have hm : 0 ≤ oddTailS i * (m : ℤ) := mul_nonneg hS (Nat.cast_nonneg m)
    linarith

/-- Every full odd-slice kernel $N_i(x) / E(x)$ is coefficientwise nonnegative. -/
theorem isNonnegZ_oddKernelFull (i : OddKernelIdx) : IsNonnegZ (oddKernelFull i) := by
  rw [oddKernelFull_eq_mul_tail i]
  exact isNonnegZ_mul (isNonnegZ_oddKernelQ i) (isNonnegZ_eulerProd _)

private lemma coeff_oddKernelFull_eq_Q_of_lt_four (i : OddKernelIdx) {n : ℕ} (hn : n < 4) :
    (oddKernelFull i).coeff n = (oddKernelQ i).coeff n := by
  rw [oddKernelFull_eq_mul_tail i, PowerSeries.coeff_mul, Finset.sum_eq_single (n, 0)]
  · rw [coeff_zero_eulerProd, mul_one]
  · intro x hx hne
    have hsum : x.1 + x.2 = n := Finset.mem_antidiagonal.mp hx
    have hx2 : x.2 ≠ 0 := fun h0 ↦ hne (Prod.ext (by omega) h0)
    rw [coeff_eulerProd_ge_four_lt_four (by omega : x.2 < 4)]
    simp [hx2]
  · intro h; exact False.elim (h (Finset.mem_antidiagonal.mpr (add_zero n)))

private lemma coeff_oddKernelFull_ge_Q (i : OddKernelIdx) (n : ℕ) :
    (oddKernelQ i).coeff n ≤ (oddKernelFull i).coeff n := by
  rw [oddKernelFull_eq_mul_tail i, PowerSeries.coeff_mul]
  let f : ℕ × ℕ → ℤ := fun x ↦
    (oddKernelQ i).coeff x.1 * (eulerProd (fun k ↦ if 4 ≤ k then 1 else 0)).coeff x.2
  have hmem : (n, 0) ∈ Finset.antidiagonal n := Finset.mem_antidiagonal.mpr (add_zero n)
  have hsingle : (oddKernelQ i).coeff n = f (n, 0) := by simp [f]
  rw [hsingle]
  exact Finset.single_le_sum (f := f) (fun x _ ↦ mul_nonneg
    (isNonnegZ_iff.mp (isNonnegZ_oddKernelQ i) x.1)
    (isNonnegZ_iff.mp (isNonnegZ_eulerProd _) x.2)) hmem

/-- Exact constant coefficient $[x^0] H_1 = 1$. -/
theorem coeff_oddKernelFull_H1_zero : (oddKernelFull .H1).coeff 0 = 1 := by
  rw [coeff_oddKernelFull_eq_Q_of_lt_four .H1 (by omega : 0 < 4),
    coeff_oddKernelQ_prefix .H1 (by omega : 0 < 18)]
  rfl

/-- Exact degree-$2$ vanishing $[x^2] H_0 = 0$. -/
theorem coeff_oddKernelFull_H0_two : (oddKernelFull .H0).coeff 2 = 0 := by
  rw [coeff_oddKernelFull_eq_Q_of_lt_four .H0 (by omega : 2 < 4),
    coeff_oddKernelQ_prefix .H0 (by omega : 2 < 18)]
  rfl

/-- Positive capacity $[x^n] H_0 \ge 1$ for all $n \ne 2$. -/
theorem coeff_oddKernelFull_H0_ge_one {n : ℕ} (hn : n ≠ 2) :
    1 ≤ (oddKernelFull .H0).coeff n := by
  refine le_trans ?_ (coeff_oddKernelFull_ge_Q .H0 n)
  by_cases h18 : n < 18
  · rw [coeff_oddKernelQ_prefix .H0 h18]; exact oddPrefixCoeff_H0_ge_one ⟨n, h18⟩ hn
  · let r : Fin 6 := ⟨(n - 18) % 6, Nat.mod_lt (n - 18) (by omega)⟩
    let m : ℕ := (n - 18) / 6
    rw [show n = 18 + r.1 + 6 * m by dsimp [r, m]; omega, coeff_oddKernelQ_tail]
    have ⟨hA, hS⟩ := oddTailA_ge_one_and_S_nonneg .H0 r
    have hm : 0 ≤ oddTailS .H0 * (m : ℤ) := mul_nonneg hS (Nat.cast_nonneg m)
    linarith

/-- Positive capacity $[x^n] H \ge 1$ for all $n \ge 0$. -/
theorem coeff_oddKernelFull_H_ge_one (n : ℕ) : 1 ≤ (oddKernelFull .H).coeff n := by
  refine le_trans ?_ (coeff_oddKernelFull_ge_Q .H n)
  by_cases h18 : n < 18
  · rw [coeff_oddKernelQ_prefix .H h18]; exact oddPrefixCoeff_H_ge_one ⟨n, h18⟩
  · let r : Fin 6 := ⟨(n - 18) % 6, Nat.mod_lt (n - 18) (by omega)⟩
    let m : ℕ := (n - 18) / 6
    rw [show n = 18 + r.1 + 6 * m by dsimp [r, m]; omega, coeff_oddKernelQ_tail]
    have ⟨hA, hS⟩ := oddTailA_ge_one_and_S_nonneg .H r
    have hm : 0 ≤ oddTailS .H * (m : ℤ) := mul_nonneg hS (Nat.cast_nonneg m)
    linarith

/-- Degree-$4$ capacity $[x^4] H \ge 3$. -/
theorem coeff_oddKernelFull_H_four : 3 ≤ (oddKernelFull .H).coeff 4 := by
  have hQ : (oddKernelQ .H).coeff 4 = 3 := by
    rw [coeff_oddKernelQ_prefix .H (by omega : 4 < 18)]; rfl
  linarith [coeff_oddKernelFull_ge_Q .H 4]

end Papers.arxiv_2610_28186
