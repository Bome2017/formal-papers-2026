module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Bernini, Stefano Bilotta, Elisa
   Pergola, "An Identity for Catalan Numbers via Restricted Dyck Paths", arXiv:2605.03567,
   https://arxiv.org/abs/2605.03567. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Floor
public import Papers.arxiv_2605_03567.GeneratingFunction

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combinatorial Identity Involving Catalan Numbers

This module formalizes Section 5 (`\label{catalan}`, `main.tex:901–1042`) of `arXiv:2605.03567`:
- the generating-function equation for `S^{(h,k)}(x) D^{(h,k)}(x)` (`main.tex:906–915`) in both
  `ℤ⟦X⟧` and rational `ℚ⟦X⟧` form, plus the simplified identity
  `S^{(h,k)}(x) D^{(h,k)}(x) = (-1)^{C(h % 2 + 5, 2)} S^{(h - 1, k)}(x)`;
- the sharp repaired full coefficient identity across all degrees `n ≥ 0` repairing the `O(x^k)`
  binomial/index discrepancies in Eq. (`\label{PIPPO}`, `main.tex:920–927`) and Eq.
  (`\label{PIPPO2}`, `main.tex:994,1000–1008`), paired with concrete counterexamples at
  `h = 4, k = 3`;
- Eq. (`\label{RELAZIONE}`, `main.tex:1013–1017`), Eq. (`\label{RELAZIONE2}`,
  `main.tex:1022–1026`), Eq. (`\label{RELAZIONE3}`, `main.tex:1034–1037`), and the main Catalan
  identity (`main.tex:1040`):
  `C_n = ∑_{j=1}^{⌊(h+1)/2⌋} (-1)^{j+1} C(h + 1 - j, j) C_{n - j}` for `⌈(h + 1) / 2⌉ ≤ n < h`;
- concrete non-degenerate joint non-vacuity witnesses on intended-domain restricted Dyck paths.

## Main results

- `Papers.arxiv_2605_03567.sPoly_mul_dyckSeries_eq_rhs`: `main.tex:914`.
- `Papers.arxiv_2605_03567.dyckSeries_rat_eq`: `main.tex:906–909`.
- `Papers.arxiv_2605_03567.sPoly_mul_dyckSeries_coeff_eq_repaired`: sharp repaired version of
  `\label{PIPPO}` / `\label{PIPPO2}` for all `h ≥ 4, k ≥ 3, n ≥ 0`.
- `Papers.arxiv_2605_03567.pippo_literal_lhs_ne_true_at_4_3`,
  `Papers.arxiv_2605_03567.pippo2_literal_lhs_ne_rhs_at_4_3`: counterexamples to the literal
  `O(x^k)` formulas in `\label{PIPPO}` and `\label{PIPPO2}` under `h = 4 ≥ 4, k = 3 ≥ 3`.
- `Papers.arxiv_2605_03567.relazione_eq`: Eq..
- `Papers.arxiv_2605_03567.relazione2_eq`: Eq..
- `Papers.arxiv_2605_03567.relazione3_eq`: Eq..
- `Papers.arxiv_2605_03567.catalan_identity`: main Catalan recurrence (`main.tex:1040`).
-/

public section

namespace Papers.arxiv_2605_03567

open Finset Polynomial

/-! ### Generating function `S^{(h,k)}(x) D^{(h,k)}(x)` (`main.tex:905–915`) -/

/-- **Section 5 (`main.tex:914`)**:
`S^{(h,k)}(x) D^{(h,k)}(x) = ∑_{ℓ=1}^h (-1)^{C(h % 2 + ℓ + 3, 2)} x^{ℓ - 1} S^{(h + 1 - ℓ, k)}(x)`
`+ x^h (x^{k - 2} - 1) (-1)^{C(h % 2 + h + 3, 2)}` in `ℤ⟦X⟧` for `h ≥ 4, k ≥ 3`. -/
theorem sPoly_mul_dyckSeries_eq_rhs {h k : ℕ} (hh : 4 ≤ h) (hk : 3 ≤ k) :
    (sPoly h k : PowerSeries ℤ) * dyckSeries h k =
      (((∑ ℓ ∈ Icc 1 h,
          Polynomial.C ((-1 : ℤ) ^ Nat.choose (h % 2 + ℓ + 3) 2) * X ^ (ℓ - 1) *
            sPoly (h + 1 - ℓ) k) +
        X ^ h * (X ^ (k - 2) - 1) * Polynomial.C ((-1 : ℤ) ^ Nat.choose (h % 2 + h + 3) 2) :
          ℤ[X]) : PowerSeries ℤ) := by
  have hh2 : 2 ≤ h := by omega
  rw [dyckSeries_eq_sum_fSeries hh hk, mul_add, Finset.mul_sum]
  have hterm1 :
      ∑ r : Fin h, (sPoly h k : PowerSeries ℤ) * fSeries (k := k) hh2 r =
      ((∑ ℓ ∈ Icc 1 h,
          Polynomial.C ((-1 : ℤ) ^ Nat.choose (h % 2 + ℓ + 3) 2) * X ^ (ℓ - 1) *
            sPoly (h + 1 - ℓ) k : ℤ[X]) : PowerSeries ℤ) := by
    simp_rw [sPoly_mul_fSeries_eq_candidateNum hh hk]
    rw [← toPowerSeries_sum]
    congr 1
    refine Finset.sum_nbij (fun r : Fin h ↦ r.val + 1) ?_ ?_ ?_ ?_
    · intro r _
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro r₁ _ r₂ _ heq
      dsimp only at heq
      exact Fin.ext (by omega)
    · intro ℓ hℓ
      rcases mem_Icc.mp hℓ with ⟨hℓ1, hℓh⟩
      exact ⟨⟨ℓ - 1, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), by dsimp only; omega⟩
    · intro r _
      rw [candidateNum_apply]
      have hsub : h + 1 - (r.val + 1) = h - r.val := by omega
      have hsub1 : r.val + 1 - 1 = r.val := by omega
      rw [hsub, hsub1]
  have hterm2 :
      (sPoly h k : PowerSeries ℤ) *
        (PowerSeries.X * (geomPoly k : PowerSeries ℤ) *
          fSeries (k := k) hh2 ⟨h - 1, by omega⟩) =
      ((X ^ h * (X ^ (k - 2) - 1) *
          Polynomial.C ((-1 : ℤ) ^ Nat.choose (h % 2 + h + 3) 2) : ℤ[X]) : PowerSeries ℤ) := by
    have hrearr :
        (sPoly h k : PowerSeries ℤ) *
          (PowerSeries.X * (geomPoly k : PowerSeries ℤ) *
            fSeries (k := k) hh2 ⟨h - 1, by omega⟩) =
        PowerSeries.X * (geomPoly k : PowerSeries ℤ) *
          ((sPoly h k : PowerSeries ℤ) * fSeries (k := k) hh2 ⟨h - 1, by omega⟩) := by ring
    rw [hrearr, sPoly_mul_fSeries_eq_candidateNum hh hk ⟨h - 1, by omega⟩]
    have hpoly :
        (X : ℤ[X]) * geomPoly k * candidateNum h k ⟨h - 1, by omega⟩ =
        X ^ h * (X ^ (k - 2) - 1) * Polynomial.C ((-1 : ℤ) ^ Nat.choose (h % 2 + h + 3) 2) := by
      rw [candidateNum_apply]
      dsimp only
      have hm1 : h - 1 + 1 = h := by omega
      have hm2 : h - (h - 1) = 1 := by omega
      have hgeom : (X - 1) * geomPoly k = X ^ (k - 2) - 1 := by
        have hg := one_sub_X_mul_geomPoly k
        linear_combination -hg
      have hpow : (X : ℤ[X]) * X ^ (h - 1) = X ^ h := by
        rw [← pow_succ', hm1]
      rw [hm1, hm2, sPoly_one]
      calc
        X * geomPoly k *
            (Polynomial.C ((-1 : ℤ) ^ Nat.choose (h % 2 + h + 3) 2) * X ^ (h - 1) * (X - 1))
            = (X * X ^ (h - 1)) * ((X - 1) * geomPoly k) *
                Polynomial.C ((-1 : ℤ) ^ Nat.choose (h % 2 + h + 3) 2) := by ring
        _ = X ^ h * (X ^ (k - 2) - 1) *
              Polynomial.C ((-1 : ℤ) ^ Nat.choose (h % 2 + h + 3) 2) := by rw [hpow, hgeom]
    have hlift := congrArg (Polynomial.toPowerSeries (R := ℤ)) hpoly
    simpa [Polynomial.coe_mul, Polynomial.coe_X] using hlift
  rw [hterm1, hterm2, Polynomial.coe_add]

/-- **Section 5 (`main.tex:906–909`)**: Rational power-series formula for `D^{(h,k)}(x)` in
`ℚ⟦X⟧`. -/
theorem dyckSeries_rat_eq {h k : ℕ} (hh : 4 ≤ h) (hk : 3 ≤ k) :
    PowerSeries.map (Int.castRingHom ℚ) (dyckSeries h k) =
      PowerSeries.map (Int.castRingHom ℚ)
        (((∑ ℓ ∈ Icc 1 h,
            Polynomial.C ((-1 : ℤ) ^ Nat.choose (h % 2 + ℓ + 3) 2) * X ^ (ℓ - 1) *
              sPoly (h + 1 - ℓ) k) +
          X ^ h * (X ^ (k - 2) - 1) * Polynomial.C ((-1 : ℤ) ^ Nat.choose (h % 2 + h + 3) 2) :
            ℤ[X]) : PowerSeries ℤ) *
        (PowerSeries.map (Int.castRingHom ℚ) (sPoly h k : PowerSeries ℤ))⁻¹ := by
  have hne : PowerSeries.constantCoeff
      (PowerSeries.map (Int.castRingHom ℚ) (sPoly h k : PowerSeries ℤ)) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      Polynomial.coeff_coe, coeff_zero_sPoly (by omega) (by omega)]
    simp
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hne, mul_comm]
  have h := congrArg (PowerSeries.map (Int.castRingHom ℚ)) (sPoly_mul_dyckSeries_eq_rhs hh hk)
  rwa [map_mul] at h

/-- Simplified closed form `S^{(h,k)}(x) D^{(h,k)}(x) = (-1)^{C(h % 2 + 5, 2)} S^{(h - 1, k)}(x)`
derived from `F_2(x) = x D^{(h,k)}(x)` and Eq.. -/
theorem sPoly_mul_dyckSeries_eq_prev {h k : ℕ} (hh : 4 ≤ h) (hk : 3 ≤ k) :
    (sPoly h k : PowerSeries ℤ) * dyckSeries h k =
      ((Polynomial.C ((-1 : ℤ) ^ Nat.choose (h % 2 + 5) 2) * sPoly (h - 1) k : ℤ[X]) :
        PowerSeries ℤ) := by
  have h1 := sPoly_mul_fSeries_eq_candidateNum hh hk ⟨1, by omega⟩
  rw [fSeries_one_eq_X_mul_dyckSeries hh hk] at h1
  ext n
  have hcoeff := congrArg (PowerSeries.coeff (n + 1)) h1
  have hmul : (sPoly h k : PowerSeries ℤ) * (PowerSeries.X * dyckSeries h k) =
      PowerSeries.X * ((sPoly h k : PowerSeries ℤ) * dyckSeries h k) := by ring
  rw [hmul, PowerSeries.coeff_succ_X_mul] at hcoeff
  rw [hcoeff, candidateNum_apply]
  dsimp only
  rw [show h % 2 + (1 + 1) + 3 = h % 2 + 5 by omega, pow_one, Polynomial.coe_mul,
    Polynomial.coe_mul, Polynomial.coe_X]
  have hr : (Polynomial.C ((-1 : ℤ) ^ Nat.choose (h % 2 + 5) 2) : PowerSeries ℤ) *
      PowerSeries.X * (sPoly (h - 1) k : PowerSeries ℤ) =
    PowerSeries.X *
      ((Polynomial.C ((-1 : ℤ) ^ Nat.choose (h % 2 + 5) 2) : PowerSeries ℤ) *
        (sPoly (h - 1) k : PowerSeries ℤ)) := by ring
  rw [hr, PowerSeries.coeff_succ_X_mul, Polynomial.coe_mul]

/-! ### Exact LHS coefficient expansion & sharp repaired `PIPPO` / `PIPPO2` -/

private theorem coeff_sPoly_mul_dyckSeries {h k : ℕ} (hh : 4 ≤ h) (n : ℕ) :
    PowerSeries.coeff n ((sPoly h k : PowerSeries ℤ) * dyckSeries h k) =
      (∑ j ∈ range ((h + 1) / 2 + 1),
        (if j ≤ n then (restrictedDyckCount h k (n - j) : ℤ) else 0) *
          ((-1 : ℤ) ^ (Nat.choose (h + 1) 2 - j) * (Nat.choose (h + 1 - j) j : ℤ))) +
      (if k ≤ n then
        ∑ j ∈ Icc 1 (h / 2),
          (if j ≤ n - k then (restrictedDyckCount h k (n - k - j) : ℤ) else 0) *
            ((-1 : ℤ) ^ (Nat.choose (h + 1) 2 - j + 1) * (Nat.choose (h - j - 1) (j - 1) : ℤ))
       else 0) := by
  rw [sPoly_eq_sFormulaPoly (by omega), sFormulaPoly_eq_sum]
  rw [Polynomial.coe_add, add_mul, map_add]
  congr 1
  · rw [toPowerSeries_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j ≤ (h + 1) / 2 := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hsub : h - j + 1 = h + 1 - j := by omega
    rw [hsub, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X,
      mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    by_cases hjn : j ≤ n
    · simp [hjn, mul_comm]
    · simp [hjn]
  · rw [toPowerSeries_sum, Finset.sum_mul, map_sum]
    by_cases hkn : k ≤ n
    · rw [ite_eq_left hkn]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X,
        mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
      by_cases hjn : j ≤ n - k
      · have hkj : k + j ≤ n := by omega
        have hsub : n - (k + j) = n - k - j := by omega
        simp [hjn, hkj, hsub, mul_comm]
      · have hkj : ¬ k + j ≤ n := by omega
        simp [hjn, hkj]
    · rw [ite_eq_right hkn]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X,
        mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
      have hkj : ¬ k + j ≤ n := by omega
      simp [hkj]

/-- **Sharp repaired Eq. (`\label{PIPPO}` / `\label{PIPPO2}`, `main.tex:920–927,1000–1008`)**:
for all `h ≥ 4`, `k ≥ 3`, and every degree `n : ℕ`, equating the coefficient of `x^n` in
`S^{(h,k)}(x) D^{(h,k)}(x)` yields the exact identity with `C(h - j - 1, j - 1)` on the LHS and
`max 1 (m + 3 - h) ≤ t ≤ min m (h - m)` (`1 ≤ m ≤ h - 2`) on the RHS. -/
theorem sPoly_mul_dyckSeries_coeff_eq_repaired {h k : ℕ} (hh : 4 ≤ h) (hk : 3 ≤ k) (n : ℕ) :
    (∑ j ∈ range ((h + 1) / 2 + 1),
      (if j ≤ n then (restrictedDyckCount h k (n - j) : ℤ) else 0) *
        ((-1 : ℤ) ^ (Nat.choose (h + 1) 2 - j) * (Nat.choose (h + 1 - j) j : ℤ))) +
    (if k ≤ n then
      ∑ j ∈ Icc 1 (h / 2),
        (if j ≤ n - k then (restrictedDyckCount h k (n - k - j) : ℤ) else 0) *
          ((-1 : ℤ) ^ (Nat.choose (h + 1) 2 - j + 1) * (Nat.choose (h - j - 1) (j - 1) : ℤ))
     else 0) =
    (if n < h then
      ∑ t ∈ Icc 0 (min n (h - n + 1)),
        (-1 : ℤ) ^ ((h + 1) / 2 - t) * (Nat.choose (h - n + 1) t : ℤ)
     else 0) +
    (if k + 1 ≤ n ∧ n ≤ k + h - 2 then
      ∑ t ∈ Icc (max 1 ((n - k) + 3 - h)) (min (n - k) (h - (n - k))),
        (-1 : ℤ) ^ ((h + 1) / 2 - t + 1) * (Nat.choose (h - (n - k) - 1) (t - 1) : ℤ)
     else 0) := by
  rw [← coeff_sPoly_mul_dyckSeries hh n, sPoly_mul_dyckSeries_eq_rhs hh hk,
    fullRhs_eq_repaired hh hk, Polynomial.coeff_coe, coeff_add]
  congr 1
  · have hsum :
        (∑ m ∈ range h,
          Polynomial.C (∑ t ∈ Icc 0 (min m (h - m + 1)),
            (-1 : ℤ) ^ ((h + 1) / 2 - t) * (Nat.choose (h - m + 1) t : ℤ)) * X ^ m).coeff n =
        ∑ m ∈ range h,
          (Polynomial.C (∑ t ∈ Icc 0 (min m (h - m + 1)),
            (-1 : ℤ) ^ ((h + 1) / 2 - t) * (Nat.choose (h - m + 1) t : ℤ)) * X ^ m).coeff n :=
      map_sum (Polynomial.lcoeff ℤ n) _ _
    rw [hsum]
    simp only [coeff_C_mul_X_pow]
    by_cases hnh : n < h
    · rw [ite_eq_left hnh, Finset.sum_eq_single n]
      · simp
      · intro m _ hm; simp [hm.symm]
      · intro hm; exact absurd (mem_range.mpr hnh) hm
    · rw [ite_eq_right hnh, Finset.sum_eq_zero]
      intro m hm
      have hm' := mem_range.mp hm
      simp [show n ≠ m by omega]
  · rw [secondRhsRepairedPoly_eq_sum, coeff_X_pow_mul']
    by_cases hkn : k ≤ n
    · rw [ite_eq_left hkn]
      have hsum :
          (∑ m ∈ Icc 1 (h - 2),
            Polynomial.C (∑ t ∈ Icc (max 1 (m + 3 - h)) (min m (h - m)),
              (-1 : ℤ) ^ ((h + 1) / 2 - t + 1) * (Nat.choose (h - m - 1) (t - 1) : ℤ)) *
              X ^ m).coeff (n - k) =
          ∑ m ∈ Icc 1 (h - 2),
            (Polynomial.C (∑ t ∈ Icc (max 1 (m + 3 - h)) (min m (h - m)),
              (-1 : ℤ) ^ ((h + 1) / 2 - t + 1) * (Nat.choose (h - m - 1) (t - 1) : ℤ)) *
              X ^ m).coeff (n - k) :=
        map_sum (Polynomial.lcoeff ℤ (n - k)) _ _
      rw [hsum]
      simp only [coeff_C_mul_X_pow]
      by_cases hcond : k + 1 ≤ n ∧ n ≤ k + h - 2
      · rw [ite_eq_left hcond, Finset.sum_eq_single (n - k)]
        · simp
        · intro m _ hm; simp [hm.symm]
        · intro hm; exact absurd (mem_Icc.mpr ⟨by omega, by omega⟩) hm
      · rw [ite_eq_right hcond, Finset.sum_eq_zero]
        intro m hm
        rcases mem_Icc.mp hm with ⟨hm1, hm2⟩
        simp [show n - k ≠ m by omega]
    · rw [ite_eq_right hkn, ite_eq_right (by omega)]

/-! ### Discrepancy witnesses for literal `\label{PIPPO}` and `\label{PIPPO2}` (`h = 4, k = 3`) -/

/-- Literal coefficient of `x^n` on the LHS of Eq. (`\label{PIPPO}`, `main.tex:921`) and
Eq. (`\label{PIPPO2}`, `main.tex:946,1003`), which uses `C(h + 1 - j, j - 1)` instead of
`C(h - j - 1, j - 1)`. -/
def pippoLiteralLhsCoeff (h k n : ℕ) : ℤ :=
  (∑ j ∈ range ((h + 1) / 2 + 1),
    (if j ≤ n then (restrictedDyckCount h k (n - j) : ℤ) else 0) *
      ((-1 : ℤ) ^ (Nat.choose (h + 1) 2 - j) * (Nat.choose (h + 1 - j) j : ℤ))) +
  (if k ≤ n then
    ∑ j ∈ Icc 1 (h / 2),
      (if j ≤ n - k then (restrictedDyckCount h k (n - k - j) : ℤ) else 0) *
        ((-1 : ℤ) ^ (Nat.choose (h + 1) 2 - j + 1) * (Nat.choose (h + 1 - j) (j - 1) : ℤ))
   else 0)

/-- Literal coefficient of `x^n` on the RHS of Eq. (`\label{PIPPO2}`, `main.tex:1005–1007`). -/
def pippo2LiteralRhsCoeff (h k n : ℕ) : ℤ :=
  (if n ≤ h then
    ∑ t ∈ Icc (n / h) (min n (h - n + 1)),
      (-1 : ℤ) ^ ((h + 1) / 2 - t) * (Nat.choose (h - n + 1) t : ℤ)
   else 0) +
  (if k + 1 ≤ n ∧ n ≤ k + h - 1 then
    ∑ t ∈ Icc (n - k) (min (n - k) (h - (n - k))),
      (-1 : ℤ) ^ ((h + 1) / 2 - t + 1) * (Nat.choose (h - (n - k) - 1) (t - 1) : ℤ)
   else 0) +
  (if n = h + k - 2 then (-1 : ℤ) ^ Nat.choose (h % 2 + h + 3) 2 else 0) -
  (if n = h then (-1 : ℤ) ^ Nat.choose (h % 2 + h + 3) 2 else 0)

/-- Counterexample at `h = 4, k = 3` (satisfying all standing hypotheses `h ≥ 4, k ≥ 3`):
at degree `n = 5`, the literal LHS of `\label{PIPPO}` / `\label{PIPPO2}` (`main.tex:921,1003`)
disagrees with the true coefficient of `x^5` in `S^{(4,3)}(x) D^{(4,3)}(x)`. -/
theorem pippo_literal_lhs_ne_true_at_4_3 :
    pippoLiteralLhsCoeff 4 3 5 ≠
      PowerSeries.coeff 5 ((sPoly 4 3 : PowerSeries ℤ) * dyckSeries 4 3) := by
  have htrue := sPoly_mul_dyckSeries_coeff_eq_repaired (h := 4) (k := 3) (by decide) (by decide) 5
  rw [← coeff_sPoly_mul_dyckSeries (by decide) 5] at htrue
  have hdiff :
      pippoLiteralLhsCoeff 4 3 5 -
        PowerSeries.coeff 5 ((sPoly 4 3 : PowerSeries ℤ) * dyckSeries 4 3) =
      -2 * (restrictedDyckCount 4 3 0 : ℤ) := by
    rw [coeff_sPoly_mul_dyckSeries (by decide) 5]
    unfold pippoLiteralLhsCoeff
    have hIcc : Icc 1 (4 / 2) = {1, 2} := by decide
    have hc52 : Nat.choose 5 2 = 10 := by decide
    simp only [show 3 ≤ 5 by decide, ite_true, hIcc]
    rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    norm_num [hc52]
    ring
  rw [restrictedDyckCount_zero 4 3 (by decide)] at hdiff
  omega

/-- Counterexample at `h = 4, k = 3` (satisfying all standing hypotheses `h ≥ 4, k ≥ 3`):
at degree `n = 6`, the literal LHS and literal RHS of Eq. (`\label{PIPPO2}`, `main.tex:1000–1008`)
disagree (`-2 ≠ 0`). -/
theorem pippo2_literal_lhs_ne_rhs_at_4_3 :
    pippoLiteralLhsCoeff 4 3 6 ≠ pippo2LiteralRhsCoeff 4 3 6 := by
  have htrue := sPoly_mul_dyckSeries_coeff_eq_repaired (h := 4) (k := 3) (by decide) (by decide) 6
  rw [← coeff_sPoly_mul_dyckSeries (by decide) 6] at htrue
  have htrue0 : PowerSeries.coeff 6 ((sPoly 4 3 : PowerSeries ℤ) * dyckSeries 4 3) = 0 := by
    rw [htrue]
    norm_num
  have hlhs :
      pippoLiteralLhsCoeff 4 3 6 -
        PowerSeries.coeff 6 ((sPoly 4 3 : PowerSeries ℤ) * dyckSeries 4 3) =
      -2 * (restrictedDyckCount 4 3 1 : ℤ) := by
    rw [coeff_sPoly_mul_dyckSeries (by decide) 6]
    unfold pippoLiteralLhsCoeff
    have hIcc : Icc 1 (4 / 2) = {1, 2} := by decide
    have hc52 : Nat.choose 5 2 = 10 := by decide
    simp only [show 3 ≤ 6 by decide, ite_true, hIcc]
    rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    norm_num [hc52]
    ring
  have hD1 : restrictedDyckCount 4 3 1 = 1 := by
    rw [restrictedDyckCount_eq_catalan (by decide) (by decide), catalan_one]
  have hrhs0 : pippo2LiteralRhsCoeff 4 3 6 = 0 := by
    unfold pippo2LiteralRhsCoeff
    simp
  rw [htrue0, hD1] at hlhs
  omega

/-! ### Equations `RELAZIONE`, `RELAZIONE2`, `RELAZIONE3`, and the Catalan Identity -/

/-- **Eq. (`\label{RELAZIONE}`, `main.tex:1012–1017`)**:
For `h ≥ 4`, `k ≥ 3`, and `n < h < k`, extracting the coefficient of `x^n` gives
`∑_{j=0}^{⌊(h+1)/2⌋} D_{n-j}^{(h,k)} (-1)^{C(h+1, 2) - j} C(h + 1 - j, j) =`
`∑_{t = ⌊n/h⌋}^{min(n, h - n + 1)} (-1)^{⌊(h+1)/2⌋ - t} C(h - n + 1, t)`. -/
theorem relazione_eq {h k n : ℕ} (hh : 4 ≤ h) (hk : 3 ≤ k) (hnh : n < h) (hhk : h < k) :
    ∑ j ∈ range ((h + 1) / 2 + 1),
      (if j ≤ n then (restrictedDyckCount h k (n - j) : ℤ) else 0) *
        (-1 : ℤ) ^ (Nat.choose (h + 1) 2 - j) * (Nat.choose (h + 1 - j) j : ℤ) =
    ∑ t ∈ Icc (n / h) (min n (h - n + 1)),
      (-1 : ℤ) ^ ((h + 1) / 2 - t) * (Nat.choose (h - n + 1) t : ℤ) := by
  have hrep := sPoly_mul_dyckSeries_coeff_eq_repaired hh hk n
  have hnk : ¬ k ≤ n := by omega
  have hnk1 : ¬ (k + 1 ≤ n ∧ n ≤ k + h - 2) := by omega
  rw [ite_eq_right hnk, add_zero, ite_eq_left hnh, ite_eq_right hnk1, add_zero] at hrep
  rw [Nat.div_eq_of_lt hnh]
  simpa [mul_assoc] using hrep

/-- **Eq. (`\label{RELAZIONE2}`, `main.tex:1022–1026`)**:
Substituting `D_{n-j}^{(h,k)} = C_{n-j}` for `n < h` (`h ≥ 4`) gives
`∑_{j=0}^{⌊(h+1)/2⌋} C_{n-j} (-1)^{C(h+1, 2) - j} C(h + 1 - j, j) =`
`∑_{t=0}^{min(n, h - n + 1)} (-1)^{⌊(h+1)/2⌋ - t} C(h - n + 1, t)`. -/
theorem relazione2_eq {h n : ℕ} (hh : 4 ≤ h) (hnh : n < h) :
    ∑ j ∈ range ((h + 1) / 2 + 1),
      (if j ≤ n then (catalan (n - j) : ℤ) else 0) *
        (-1 : ℤ) ^ (Nat.choose (h + 1) 2 - j) * (Nat.choose (h + 1 - j) j : ℤ) =
    ∑ t ∈ Icc 0 (min n (h - n + 1)),
      (-1 : ℤ) ^ ((h + 1) / 2 - t) * (Nat.choose (h - n + 1) t : ℤ) := by
  have hrel := relazione_eq hh (k := h + 1) (by omega) hnh (by omega)
  rw [Nat.div_eq_of_lt hnh] at hrel
  rw [← hrel]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hjn : j ≤ n
  · rw [ite_eq_left hjn, ite_eq_left hjn,
      restrictedDyckCount_eq_catalan (by omega : 2 ≤ h + 1) (by omega : n - j ≤ h)]
  · rw [ite_eq_right hjn, ite_eq_right hjn]

/-- Equivalence between the integer ceiling bound `(h + 2) / 2 ≤ n` and the rational ceiling
`⌈((h + 1 : ℚ) / 2)⌉₊ ≤ n`. -/
theorem natCeil_half_succ_le_iff (h n : ℕ) :
    Nat.ceil (((h : ℚ) + 1) / 2) ≤ n ↔ (h + 2) / 2 ≤ n := by
  rw [Nat.ceil_le]
  constructor
  · intro hq
    have hq2 : (h : ℚ) + 1 ≤ 2 * (n : ℚ) := by linarith
    have hn2 : h + 1 ≤ 2 * n := by exact_mod_cast hq2
    omega
  · intro hn
    have hn2 : h + 1 ≤ 2 * n := by omega
    have hq2 : (h : ℚ) + 1 ≤ 2 * (n : ℚ) := by exact_mod_cast hn2
    linarith

/-- **Eq. (`\label{RELAZIONE3}`, `main.tex:1028–1037`)**:
For all `h, n : ℕ` with `⌈(h + 1) / 2⌉ ≤ n < h` (i.e., `(h + 2) / 2 ≤ n` and `n < h`),
`∑_{j=0}^{⌊(h+1)/2⌋} (-1)^j C(h + 1 - j, j) C_{n - j} = 0`. -/
theorem relazione3_eq {h n : ℕ} (hlo : (h + 2) / 2 ≤ n) (hhi : n < h) :
    ∑ j ∈ range ((h + 1) / 2 + 1),
      (-1 : ℤ) ^ j * (Nat.choose (h + 1 - j) j : ℤ) * (catalan (n - j) : ℤ) = 0 := by
  by_cases hh4 : 4 ≤ h
  · have hrel2 := relazione2_eq hh4 hhi
    -- When `(h + 2) / 2 ≤ n`, `min n (h - n + 1) = h - n + 1`, so the RHS is an alternating row
    -- sum of Pascal's triangle and vanishes by `Int.alternating_sum_range_choose_of_ne`.
    have hmin : min n (h - n + 1) = h - n + 1 := Nat.min_eq_right (by omega)
    have hrhs_zero :
        ∑ t ∈ Icc 0 (min n (h - n + 1)),
          (-1 : ℤ) ^ ((h + 1) / 2 - t) * (Nat.choose (h - n + 1) t : ℤ) = 0 := by
      rw [hmin]
      have hIcc : Icc 0 (h - n + 1) = range ((h - n + 1) + 1) := by
        ext x; simp only [mem_Icc, mem_range]; omega
      rw [hIcc]
      have hpull :
          ∑ t ∈ range ((h - n + 1) + 1),
            (-1 : ℤ) ^ ((h + 1) / 2 - t) * (Nat.choose (h - n + 1) t : ℤ) =
          (-1 : ℤ) ^ ((h + 1) / 2) *
            ∑ t ∈ range ((h - n + 1) + 1), (-1 : ℤ) ^ t * (Nat.choose (h - n + 1) t : ℤ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have ht' : t ≤ (h + 1) / 2 := by
          have := mem_range.mp ht
          omega
        have hsub : (-1 : ℤ) ^ ((h + 1) / 2 - t) = (-1 : ℤ) ^ ((h + 1) / 2) * (-1 : ℤ) ^ t := by
          rw [← pow_add, neg_one_pow_eq_pow_mod_two (n := (h + 1) / 2 - t),
            neg_one_pow_eq_pow_mod_two (n := (h + 1) / 2 + t)]
          congr 1
          omega
        rw [hsub, mul_assoc]
      rw [hpull, Int.alternating_sum_range_choose_of_ne (by omega : h - n + 1 ≠ 0), mul_zero]
    rw [hrhs_zero] at hrel2
    -- Factor out `(-1)^{C(h + 1, 2)}` from the LHS of `hrel2`.
    have hlhs :
        ∑ j ∈ range ((h + 1) / 2 + 1),
          (if j ≤ n then (catalan (n - j) : ℤ) else 0) *
            (-1 : ℤ) ^ (Nat.choose (h + 1) 2 - j) * (Nat.choose (h + 1 - j) j : ℤ) =
        (-1 : ℤ) ^ Nat.choose (h + 1) 2 *
          ∑ j ∈ range ((h + 1) / 2 + 1),
            (-1 : ℤ) ^ j * (Nat.choose (h + 1 - j) j : ℤ) * (catalan (n - j) : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j ≤ (h + 1) / 2 := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hjn : j ≤ n := by omega
      have hcle : j ≤ Nat.choose (h + 1) 2 := by
        rw [Nat.choose_two_right]
        have hmul : h + 1 ≤ (h + 1) * h := Nat.le_mul_of_pos_right (h + 1) (by omega)
        have hdiv : (h + 1) / 2 ≤ (h + 1) * h / 2 := Nat.div_le_div_right hmul
        simpa using hj'.trans hdiv
      have hsub : (-1 : ℤ) ^ (Nat.choose (h + 1) 2 - j) =
          (-1 : ℤ) ^ Nat.choose (h + 1) 2 * (-1 : ℤ) ^ j := by
        rw [← pow_add, neg_one_pow_eq_pow_mod_two (n := Nat.choose (h + 1) 2 - j),
          neg_one_pow_eq_pow_mod_two (n := Nat.choose (h + 1) 2 + j)]
        congr 1
        omega
      rw [ite_eq_left hjn, hsub]
      ring
    rw [hlhs] at hrel2
    have hne : (-1 : ℤ) ^ Nat.choose (h + 1) 2 ≠ 0 := by simp
    exact (mul_eq_zero.mp hrel2).resolve_left hne
  · -- Remaining small cases: `h ≤ 2` is vacuous, and `h = 3, n = 2` holds directly.
    have hh3 : h = 3 ∧ n = 2 := by omega
    rcases hh3 with ⟨rfl, rfl⟩
    rw [show (3 + 1) / 2 + 1 = 3 by decide, sum_range_succ, sum_range_succ, sum_range_one]
    simp [catalan_zero, catalan_one, catalan_two]

/-- **Main Theorem (Catalan Identity, `main.tex:1038–1041`)**:
For all `h, n : ℕ` with `⌈(h + 1) / 2⌉ ≤ n < h` (expressed as `(h + 2) / 2 ≤ n` and `n < h`),
`C_n = ∑_{j=1}^{⌊(h+1)/2⌋} (-1)^{j + 1} C(h + 1 - j, j) C_{n - j}`. -/
theorem catalan_identity {h n : ℕ} (hlo : (h + 2) / 2 ≤ n) (hhi : n < h) :
    (catalan n : ℤ) =
      ∑ j ∈ Icc 1 ((h + 1) / 2),
        (-1 : ℤ) ^ (j + 1) * (Nat.choose (h + 1 - j) j : ℤ) * (catalan (n - j) : ℤ) := by
  have hrel3 := relazione3_eq hlo hhi
  have hsplit : range ((h + 1) / 2 + 1) = insert 0 (Icc 1 ((h + 1) / 2)) := by
    ext x
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  have hnot0 : (0 : ℕ) ∉ Icc 1 ((h + 1) / 2) := by simp
  rw [hsplit, Finset.sum_insert hnot0] at hrel3
  simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul]
    at hrel3
  have hneg :
      (∑ j ∈ Icc 1 ((h + 1) / 2),
        (-1 : ℤ) ^ (j + 1) * (Nat.choose (h + 1 - j) j : ℤ) * (catalan (n - j) : ℤ)) =
      -(∑ j ∈ Icc 1 ((h + 1) / 2),
        (-1 : ℤ) ^ j * (Nat.choose (h + 1 - j) j : ℤ) * (catalan (n - j) : ℤ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ]
    ring
  rw [hneg]
  linarith

/-- Rational-ceiling formulation of `catalan_identity` matching `⌈(h + 1) / 2⌉ ≤ n < h`
verbatim (`main.tex:1040`). -/
theorem catalan_identity_of_ceil {h n : ℕ}
    (hlo : Nat.ceil (((h : ℚ) + 1) / 2) ≤ n) (hhi : n < h) :
    (catalan n : ℤ) =
      ∑ j ∈ Icc 1 ((h + 1) / 2),
        (-1 : ℤ) ^ (j + 1) * (Nat.choose (h + 1 - j) j : ℤ) * (catalan (n - j) : ℤ) :=
  catalan_identity ((natCeil_half_succ_le_iff h n).mp hlo) hhi

/-! ### Concrete non-degenerate joint non-vacuity witnesses -/

/-- Non-degenerate Dyck path `U^4 D U D^4` of semilength `5`, height `4`, with `1` valley at
height `3`: belongs to `𝒟_5^{(4,3)}`. -/
def witnessRestrictedPath43 : DyckWord where
  toList := [.U, .U, .U, .U, .D, .U, .D, .D, .D, .D]
  count_U_eq_count_D := by decide
  count_D_le_count_U i := by
    rcases lt_or_ge i 10 with hi | hi
    · rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try omega
      all_goals decide
    · rw [List.take_of_length_le hi]; decide

/-- Non-degenerate Dyck path `U^4 D U D U D^4` of semilength `6`, height `4`, with `2` consecutive
valleys at height `3`: excluded from `𝒟_6^{(4,3)}`. -/
def witnessExcludedPath43 : DyckWord where
  toList := [.U, .U, .U, .U, .D, .U, .D, .U, .D, .D, .D, .D]
  count_U_eq_count_D := by decide
  count_D_le_count_U i := by
    rcases lt_or_ge i 12 with hi | hi
    · rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try omega
      all_goals decide
    · rw [List.take_of_length_le hi]; decide

/-- Joint non-vacuity witness: `𝒟_5^{(4,3)}` contains a genuine path of height `4` with a valley at
height `3`, while `𝒟_6^{(4,3)}` strictly excludes `U^4 (DU)^2 D^4` of height `4`. -/
theorem restrictedDyck_nonvacuity_witness :
    (∃ p : RestrictedDyck 4 3 5, height p.val = 4 ∧ IsValleyAt p.val 4) ∧
    (height witnessExcludedPath43 = 4 ∧ ¬ IsRestrictedDyck 4 3 witnessExcludedPath43) := by
  have h1 : witnessRestrictedPath43.semilength = 5 := by decide
  have h3_le : height witnessRestrictedPath43 ≤ 4 := by
    rw [height_le_iff]
    intro i hi
    have hi' : i ≤ 10 := hi
    rw [heightAt_eq_count_sub]
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try omega
    all_goals decide
  have h3_ge : 4 ≤ height witnessRestrictedPath43 := by
    have h4 : heightAt witnessRestrictedPath43 4 = 4 := by
      rw [heightAt_eq_count_sub]; decide
    rw [← h4]
    exact heightAt_le_height _ 4
  have h3 : height witnessRestrictedPath43 = 4 := le_antisymm h3_le h3_ge
  have h4 : IsValleyAt witnessRestrictedPath43 4 := by
    rw [isValleyAt_iff]; decide
  have h2 : IsRestrictedDyck 4 3 witnessRestrictedPath43 := by
    rw [isRestrictedDyck_iff]
    refine ⟨h3_le, ?_⟩
    rw [hasConsecValleysAt_iff]
    rintro ⟨i, hi, hall⟩
    have hi' : i ≤ 10 := hi
    have hv0 := (hall 0 (by decide)).1
    have hv1 := (hall 1 (by decide)).1
    rw [isValleyAt_iff] at hv0 hv1
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try omega
    all_goals simp [witnessRestrictedPath43] at hv0 hv1
  have h5_le : height witnessExcludedPath43 ≤ 4 := by
    rw [height_le_iff]
    intro i hi
    have hi' : i ≤ 12 := hi
    rw [heightAt_eq_count_sub]
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try omega
    all_goals decide
  have h5_ge : 4 ≤ height witnessExcludedPath43 := by
    have h4' : heightAt witnessExcludedPath43 4 = 4 := by
      rw [heightAt_eq_count_sub]; decide
    rw [← h4']
    exact heightAt_le_height _ 4
  have h5 : height witnessExcludedPath43 = 4 := le_antisymm h5_le h5_ge
  have h6 : ¬ IsRestrictedDyck 4 3 witnessExcludedPath43 := by
    rw [isRestrictedDyck_iff]
    intro hres
    apply hres.2
    rw [hasConsecValleysAt_iff]
    refine ⟨4, by decide, fun r hr ↦ ?_⟩
    rcases r with _ | _ | _ <;> try omega
    · refine ⟨(isValleyAt_iff _ _).mpr (by decide), ?_⟩
      rw [heightAt_eq_count_sub]; decide
    · refine ⟨(isValleyAt_iff _ _).mpr (by decide), ?_⟩
      rw [heightAt_eq_count_sub]; decide
  exact ⟨⟨⟨witnessRestrictedPath43, h1, h2⟩, h3, h4⟩, h5, h6⟩

/-- Concrete instantiation of the main Catalan identity at `(h, n) = (6, 4)` (`C_4 = 14`). -/
theorem catalan_identity_example_6_4 :
    (catalan 4 : ℤ) =
      (Nat.choose 6 1 : ℤ) * (catalan 3 : ℤ) -
      (Nat.choose 5 2 : ℤ) * (catalan 2 : ℤ) +
      (Nat.choose 4 3 : ℤ) * (catalan 1 : ℤ) := by
  have h := catalan_identity (h := 6) (n := 4) (by decide) (by decide)
  have hIcc : Icc 1 ((6 + 1) / 2) = {1, 2, 3} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at h
  norm_num [catalan_one] at h ⊢
  linarith

end Papers.arxiv_2605_03567
