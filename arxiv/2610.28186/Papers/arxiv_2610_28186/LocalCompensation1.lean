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

public import Papers.arxiv_2610_28186.LocalCompensation1Slices

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The First Local Compensation Inequality

Formalization of Sections 9.3–9.4 of `arXiv:2610.28186`, establishing Lemma `lem:l1-odd-capacity`
for the odd scalar slices $g_+, g_-$ and Proposition `prop:local-L1`:
$$
  \frac{X^3 Y^2 - q u X Y^4 + q^3 (u^{-1} X^5 - q X^3 Y^2)}{D} \in \mathbb{N}[u, u^{-1}][[q]],
$$
equivalently $\mathsf{B} + q^3 \mathsf{A} \ge 0$, via a weight-preserving injection restoring the
fifth theta factor $X = S(u, q)$ on top of the slice reductions and even spectrum from
`LocalCompensation1Slices`.

All results are proved under standard Lean axioms.

## Main declarations

- `one_le_coeff_l1OddPlus`, `one_le_coeff_l1OddMinus`, `three_le_coeff_l1OddMinus_four`:
  Lemma `lem:l1-odd-capacity`.
- `isNonnegUQ_localL1`, `isNonnegUQ_kernelB_add_X_cube_kernelA`: Proposition `prop:local-L1`.

## Source correspondence

- `bg_five_core_20261020.tex` (`arXiv:2610.28186`), Section 9:
  Equations `eq:l1-two-even-squares`–`eq:l1-outer-injection`, Lemma `lem:l1-odd-capacity`, and
  Proposition `prop:local-L1`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_28186

open scoped BigOperators
open PowerSeries LaurentPolynomial Finset

/-! ### Section 9.3: Odd slices and Lemma `lem:l1-odd-capacity` -/

private lemma eulerEInv_extract_sizes {s : Finset ℕ} (hs : ∀ k ∈ s, 1 ≤ k) :
    ∃ r : SeriesZ, IsNonnegZ r ∧ eulerEInv = (∏ k ∈ s, eulerFactorInv k) * r := by
  let c : ℕ → ℕ := fun k ↦ if k ∈ s then 1 else 0
  obtain ⟨r, hr, hfac⟩ := eulerProd_extract_le (c := fun _ ↦ 1) (s := c) fun k _ ↦ by
    dsimp only [c]; split_ifs <;> omega
  refine ⟨r, hr, ?_⟩
  rw [← eulerProd_const_one, hfac]
  congr 1
  have hprod : ∀ t : Finset ℕ, (∀ k ∈ t, 1 ≤ k) →
      eulerProd (fun k ↦ if k ∈ t then 1 else 0) = ∏ k ∈ t, eulerFactorInv k := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => intro _; simpa using eulerProd_zero
    | insert a t hat ih =>
      intro ht
      rw [prod_insert hat, ← ih fun k hk ↦ ht k (mem_insert_of_mem hk),
        ← pow_one (eulerFactorInv a), ← eulerProd_single (ht a (mem_insert_self a t)) 1,
        ← eulerProd_add]
      exact eulerProd_congr fun k _ ↦ by
        by_cases hka : k = a
        · subst hka; simp [hat]
        · by_cases hkt : k ∈ t <;> simp [hka, hkt]
  exact hprod s hs

private lemma isNonnegZ_two_even_squares_ordered {d e : ℕ}
    (hd : Even d) (he : Even e) (he2 : 2 ≤ e) (hed : e ≤ d) (hd6 : 6 ≤ d) :
    IsNonnegZ ((1 - PowerSeries.X ^ d) ^ 2 * (1 - PowerSeries.X ^ e) ^ 2 * eulerEInv) := by
  have he1 : IsNonnegZ ((1 - PowerSeries.X ^ e) * eulerFactorInv 1) :=
    isNonnegZ_one_sub_mul_eulerFactorInv_dvd le_rfl (one_dvd e)
  have hee : (1 - PowerSeries.X ^ e) * eulerFactorInv e = 1 :=
    one_sub_X_pow_mul_eulerFactorInv (by omega)
  have hdiv2 : ∀ {a b : ℕ}, 1 ≤ a → 1 ≤ b → a ≠ b → a ≠ 1 → b ≠ 1 → a ≠ e → b ≠ e →
      a ∣ d → b ∣ d →
      IsNonnegZ ((1 - PowerSeries.X ^ d) ^ 2 * (1 - PowerSeries.X ^ e) ^ 2 * eulerEInv) := by
    intro a b ha hb hab ha1 hb1 hae hbe had hbd
    let S : Finset ℕ := {1, e, a, b}
    obtain ⟨r, hr, hE⟩ := eulerEInv_extract_sizes (s := S) fun k hk ↦ by
      simp only [S, mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl | rfl | rfl <;> omega
    have hprod : ∏ k ∈ S, eulerFactorInv k =
        eulerFactorInv 1 * eulerFactorInv e * eulerFactorInv a * eulerFactorInv b := by
      simp only [S]
      rw [prod_insert (by simp; omega), prod_insert (by simp; omega),
        prod_insert (by simp only [mem_singleton]; exact hab), prod_singleton]; ring
    rw [hE, hprod,
      show (1 - PowerSeries.X ^ d) ^ 2 * (1 - PowerSeries.X ^ e) ^ 2 *
          (eulerFactorInv 1 * eulerFactorInv e * eulerFactorInv a * eulerFactorInv b * r) =
        ((1 - PowerSeries.X ^ d) * eulerFactorInv a) *
          ((1 - PowerSeries.X ^ d) * eulerFactorInv b) *
          ((1 - PowerSeries.X ^ e) * eulerFactorInv 1) *
          ((1 - PowerSeries.X ^ e) * eulerFactorInv e) * r by ring,
      hee, mul_one]
    exact isNonnegZ_mul (isNonnegZ_mul (isNonnegZ_mul
      (isNonnegZ_one_sub_mul_eulerFactorInv_dvd ha had)
      (isNonnegZ_one_sub_mul_eulerFactorInv_dvd hb hbd)) he1) hr
  by_cases hd6eq : d = 6
  · subst hd6eq
    have hecases : e = 2 ∨ e = 4 ∨ e = 6 := by obtain ⟨k, rfl⟩ := he; omega
    rcases hecases with rfl | rfl | rfl
    · exact hdiv2 (a := 3) (b := 6) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by decide) (by decide)
    · exact hdiv2 (a := 2) (b := 3) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by decide) (by decide)
    · exact hdiv2 (a := 2) (b := 3) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by decide) (by decide)
  · by_cases hd8eq : d = 8
    · subst hd8eq
      have hecases : e = 2 ∨ e = 4 ∨ e = 6 ∨ e = 8 := by obtain ⟨k, rfl⟩ := he; omega
      rcases hecases with rfl | rfl | rfl | rfl
      · exact hdiv2 (a := 4) (b := 8) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by decide) (by decide)
      · exact hdiv2 (a := 2) (b := 8) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by decide) (by decide)
      · exact hdiv2 (a := 2) (b := 4) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by decide) (by decide)
      · exact hdiv2 (a := 2) (b := 4) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by decide) (by decide)
    · by_cases hd10eq : d = 10
      · subst hd10eq
        have heeven : e % 2 = 0 := by obtain ⟨k, rfl⟩ := he; omega
        let S : Finset ℕ := {1, e, 3, 5, 7}
        obtain ⟨r, hr, hE⟩ := eulerEInv_extract_sizes (s := S) fun k hk ↦ by
          simp only [S, mem_insert, mem_singleton] at hk
          rcases hk with rfl | rfl | rfl | rfl | rfl <;> omega
        have hprod : ∏ k ∈ S, eulerFactorInv k =
            eulerFactorInv 1 * eulerFactorInv e * eulerFactorInv 3 *
              eulerFactorInv 5 * eulerFactorInv 7 := by
          simp only [S]
          rw [prod_insert (by simp; omega), prod_insert (by simp; omega),
            prod_insert (by simp), prod_insert (by simp), prod_singleton]; ring
        have hp : IsNonnegZ ((1 - PowerSeries.X ^ 10) * eulerFactorInv 3 * eulerFactorInv 7) := by
          simpa using isNonnegZ_pair_absorption (r := 3) (s := 7) (by omega) (by omega)
        have h5 : IsNonnegZ ((1 - PowerSeries.X ^ 10) * eulerFactorInv 5) :=
          isNonnegZ_one_sub_mul_eulerFactorInv_dvd (by omega) (by decide : 5 ∣ 10)
        rw [hE, hprod,
          show (1 - PowerSeries.X ^ 10) ^ 2 * (1 - PowerSeries.X ^ e) ^ 2 *
              (eulerFactorInv 1 * eulerFactorInv e * eulerFactorInv 3 *
                eulerFactorInv 5 * eulerFactorInv 7 * r) =
            ((1 - PowerSeries.X ^ 10) * eulerFactorInv 3 * eulerFactorInv 7) *
              ((1 - PowerSeries.X ^ 10) * eulerFactorInv 5) *
              ((1 - PowerSeries.X ^ e) * eulerFactorInv 1) *
              ((1 - PowerSeries.X ^ e) * eulerFactorInv e) * r by ring,
          hee, mul_one]
        exact isNonnegZ_mul (isNonnegZ_mul (isNonnegZ_mul hp h5) he1) hr
      · have hd12 : 12 ≤ d := by obtain ⟨k, rfl⟩ := hd; omega
        have hdeven : d % 2 = 0 := by obtain ⟨k, rfl⟩ := hd; omega
        have heeven : e % 2 = 0 := by obtain ⟨k, rfl⟩ := he; omega
        let S : Finset ℕ := {1, e, 3, 5, d - 5, d - 3}
        obtain ⟨r, hr, hE⟩ := eulerEInv_extract_sizes (s := S) fun k hk ↦ by
          simp only [S, mem_insert, mem_singleton] at hk
          rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        have hprod : ∏ k ∈ S, eulerFactorInv k =
            eulerFactorInv 1 * eulerFactorInv e * eulerFactorInv 3 * eulerFactorInv 5 *
              eulerFactorInv (d - 5) * eulerFactorInv (d - 3) := by
          simp only [S]
          rw [prod_insert (by simp; omega), prod_insert (by simp; omega),
            prod_insert (by simp; omega), prod_insert (by simp; omega),
            prod_insert (by simp; omega), prod_singleton]; ring
        have hp1 : IsNonnegZ ((1 - PowerSeries.X ^ d) * eulerFactorInv 3 *
            eulerFactorInv (d - 3)) := by
          have h := isNonnegZ_pair_absorption (r := 3) (s := d - 3) (by omega) (by omega)
          rwa [show 3 + (d - 3) = d by omega] at h
        have hp2 : IsNonnegZ ((1 - PowerSeries.X ^ d) * eulerFactorInv 5 *
            eulerFactorInv (d - 5)) := by
          have h := isNonnegZ_pair_absorption (r := 5) (s := d - 5) (by omega) (by omega)
          rwa [show 5 + (d - 5) = d by omega] at h
        rw [hE, hprod,
          show (1 - PowerSeries.X ^ d) ^ 2 * (1 - PowerSeries.X ^ e) ^ 2 *
              (eulerFactorInv 1 * eulerFactorInv e * eulerFactorInv 3 * eulerFactorInv 5 *
                eulerFactorInv (d - 5) * eulerFactorInv (d - 3) * r) =
            ((1 - PowerSeries.X ^ d) * eulerFactorInv 3 * eulerFactorInv (d - 3)) *
              ((1 - PowerSeries.X ^ d) * eulerFactorInv 5 * eulerFactorInv (d - 5)) *
              ((1 - PowerSeries.X ^ e) * eulerFactorInv 1) *
              ((1 - PowerSeries.X ^ e) * eulerFactorInv e) * r by ring,
          hee, mul_one]
        exact isNonnegZ_mul (isNonnegZ_mul (isNonnegZ_mul hp1 hp2) he1) hr

private lemma isNonnegZ_two_even_squares {d e : ℕ}
    (hd : Even d) (he : Even e) (hd2 : 2 ≤ d) (he2 : 2 ≤ e) (hmax : 6 ≤ max d e) :
    IsNonnegZ ((1 - PowerSeries.X ^ d) ^ 2 * (1 - PowerSeries.X ^ e) ^ 2 * eulerEInv) := by
  rcases le_total e d with hed | hde
  · exact isNonnegZ_two_even_squares_ordered hd he he2 hed (by omega)
  · rw [show (1 - PowerSeries.X ^ d) ^ 2 * (1 - PowerSeries.X ^ e) ^ 2 * eulerEInv =
        (1 - PowerSeries.X ^ e) ^ 2 * (1 - PowerSeries.X ^ d) ^ 2 * eulerEInv by ring]
    exact isNonnegZ_two_even_squares_ordered he hd hd2 hde (by omega)

private lemma isNonnegZ_mixed_squares_ge4 {d e : ℕ}
    (hd : Odd d) (he : Even e) (hd3 : 3 ≤ d) (he4 : 4 ≤ e) :
    IsNonnegZ ((1 - PowerSeries.X ^ d) ^ 2 * (1 - PowerSeries.X ^ e) ^ 2 * eulerEInv) := by
  have hdodd : d % 2 = 1 := Nat.odd_iff.mp hd
  have heeven : e % 2 = 0 := by obtain ⟨k, rfl⟩ := he; omega
  let S : Finset ℕ := {1, d, 2, e}
  obtain ⟨r, hr, hE⟩ := eulerEInv_extract_sizes (s := S) fun k hk ↦ by
    simp only [S, mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> omega
  have hprod : ∏ k ∈ S, eulerFactorInv k =
      eulerFactorInv 1 * eulerFactorInv d * eulerFactorInv 2 * eulerFactorInv e := by
    simp only [S]
    rw [prod_insert (by simp; omega), prod_insert (by simp; omega),
      prod_insert (by simp; omega), prod_singleton]; ring
  have h2e : 2 ∣ e := by obtain ⟨k, rfl⟩ := he; exact ⟨k, by ring⟩
  rw [hE, hprod,
    show (1 - PowerSeries.X ^ d) ^ 2 * (1 - PowerSeries.X ^ e) ^ 2 *
        (eulerFactorInv 1 * eulerFactorInv d * eulerFactorInv 2 * eulerFactorInv e * r) =
      ((1 - PowerSeries.X ^ d) * eulerFactorInv 1) *
        ((1 - PowerSeries.X ^ d) * eulerFactorInv d) *
        ((1 - PowerSeries.X ^ e) * eulerFactorInv 2) *
        ((1 - PowerSeries.X ^ e) * eulerFactorInv e) * r by ring,
    one_sub_X_pow_mul_eulerFactorInv (by omega : 1 ≤ d),
    one_sub_X_pow_mul_eulerFactorInv (by omega : 1 ≤ e), mul_one, mul_one]
  exact isNonnegZ_mul (isNonnegZ_mul
    (isNonnegZ_one_sub_mul_eulerFactorInv_dvd le_rfl (one_dvd d))
    (isNonnegZ_one_sub_mul_eulerFactorInv_dvd (by omega) h2e)) hr

private lemma isNonnegZ_mixed_squares_two {d : ℕ} (hd : Odd d) (hd7 : 7 ≤ d) :
    IsNonnegZ ((1 - PowerSeries.X ^ 2) ^ 2 * (1 - PowerSeries.X ^ d) ^ 2 * eulerEInv) := by
  have hdodd : d % 2 = 1 := Nat.odd_iff.mp hd
  let S : Finset ℕ := {1, 2, d, 3, d - 3}
  obtain ⟨r, hr, hE⟩ := eulerEInv_extract_sizes (s := S) fun k hk ↦ by
    simp only [S, mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> omega
  have hprod : ∏ k ∈ S, eulerFactorInv k =
      eulerFactorInv 1 * eulerFactorInv 2 * eulerFactorInv d *
        eulerFactorInv 3 * eulerFactorInv (d - 3) := by
    simp only [S]
    rw [prod_insert (by simp; omega), prod_insert (by simp; omega),
      prod_insert (by simp; omega), prod_insert (by simp; omega), prod_singleton]; ring
  have hp : IsNonnegZ ((1 - PowerSeries.X ^ d) * eulerFactorInv 3 * eulerFactorInv (d - 3)) := by
    have h := isNonnegZ_pair_absorption (r := 3) (s := d - 3) (by omega) (by omega)
    rwa [show 3 + (d - 3) = d by omega] at h
  rw [hE, hprod,
    show (1 - PowerSeries.X ^ 2) ^ 2 * (1 - PowerSeries.X ^ d) ^ 2 *
        (eulerFactorInv 1 * eulerFactorInv 2 * eulerFactorInv d *
          eulerFactorInv 3 * eulerFactorInv (d - 3) * r) =
      ((1 - PowerSeries.X ^ 2) * eulerFactorInv 1) *
        ((1 - PowerSeries.X ^ 2) * eulerFactorInv 2) *
        ((1 - PowerSeries.X ^ d) * eulerFactorInv d) *
        ((1 - PowerSeries.X ^ d) * eulerFactorInv 3 * eulerFactorInv (d - 3)) * r by ring,
    one_sub_X_pow_mul_eulerFactorInv (by omega : 1 ≤ 2),
    one_sub_X_pow_mul_eulerFactorInv (by omega : 1 ≤ d), mul_one, mul_one]
  exact isNonnegZ_mul (isNonnegZ_mul
    (isNonnegZ_one_sub_mul_eulerFactorInv_dvd le_rfl (one_dvd 2)) hp) hr

private lemma expand_expand_Z_local {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0) (f : SeriesZ) :
    expand p hp (expand q hq f) = expand (p * q) (mul_ne_zero hp hq) f := by
  ext n; by_cases h : p * q ∣ n
  · obtain ⟨k, rfl⟩ := h; rw [coeff_expand_mul, mul_assoc, coeff_expand_mul, coeff_expand_mul]
  · rw [coeff_expand_of_not_dvd _ _ _ h]; by_cases hp' : p ∣ n
    · obtain ⟨r, rfl⟩ := hp'; rw [coeff_expand_mul]
      exact coeff_expand_of_not_dvd q hq f fun ⟨k, hk⟩ ↦ h ⟨k, by rw [hk, mul_assoc]⟩
    · exact coeff_expand_of_not_dvd p hp _ hp'

private lemma scalarL2_eq_expand2_scalarL : scalarL2 = expand 2 (NeZero.ne 2) scalarL := by
  rw [scalarL2_def, scalarL_def, map_sub, scalarAlpha_def, scalarBeta_def, scalarA_def,
    scalarB_def, theta0_def, theta1_def, phiSeries_def, psiSeries_def, map_mul, map_ofNat,
    expand_expand_Z_local, expand_expand_Z_local]

private lemma scalarK2_eq_expand2_scalarK : scalarK2 = expand 2 (NeZero.ne 2) scalarK := by
  rw [scalarK2_def, scalarK_def, map_sub, map_mul, expand2_X, scalarAlpha_def, scalarBeta_def,
    scalarA_def, scalarB_def, theta0_def, theta1_def, phiSeries_def, psiSeries_def, map_mul,
    map_ofNat, expand_expand_Z_local, expand_expand_Z_local]

private lemma coeff_scalarL2 {n M : ℕ} (hM : n < 4 * M * (M + 1)) :
    scalarL2.coeff n =
      (∑ m ∈ Icc 1 M,
        (PowerSeries.X : SeriesZ) ^ (4 * m * (m - 1)) *
          (1 - PowerSeries.X ^ (4 * m)) ^ 2).coeff n := by
  have hsum :
      expand 2 (NeZero.ne 2) (∑ m ∈ Icc 1 M,
        (PowerSeries.X : SeriesZ) ^ (2 * m * (m - 1)) * (1 - PowerSeries.X ^ (2 * m)) ^ 2) =
      ∑ m ∈ Icc 1 M,
        (PowerSeries.X : SeriesZ) ^ (4 * m * (m - 1)) * (1 - PowerSeries.X ^ (4 * m)) ^ 2 := by
    rw [map_sum]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [map_mul, map_pow, map_pow, map_sub, map_one, map_pow, expand2_X, ← pow_mul, ← pow_mul]
    congr 1
    · congr 1; ring
    · congr 2; congr 1; ring
  rw [scalarL2_eq_expand2_scalarL, ← hsum]
  by_cases h2 : 2 ∣ n
  · obtain ⟨k, rfl⟩ := h2
    rw [coeff_expand_mul, coeff_expand_mul, scalarL_def, scalarB_def, scalarA_def]
    exact coeff_theta1_sub_theta0 (by linarith)
  · rw [coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ h2,
      coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ h2]

private lemma coeff_scalarK2 {n M : ℕ} (hM : n < 4 * (M + 1) ^ 2) :
    scalarK2.coeff n =
      (∑ m ∈ range (M + 1),
        (PowerSeries.X : SeriesZ) ^ (4 * m ^ 2) *
          (1 - PowerSeries.X ^ (4 * m + 2)) ^ 2).coeff n := by
  have hsum :
      expand 2 (NeZero.ne 2) (∑ m ∈ range (M + 1),
        (PowerSeries.X : SeriesZ) ^ (2 * m ^ 2) * (1 - PowerSeries.X ^ (2 * m + 1)) ^ 2) =
      ∑ m ∈ range (M + 1),
        (PowerSeries.X : SeriesZ) ^ (4 * m ^ 2) * (1 - PowerSeries.X ^ (4 * m + 2)) ^ 2 := by
    rw [map_sum]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [map_mul, map_pow, map_pow, map_sub, map_one, map_pow, expand2_X, ← pow_mul, ← pow_mul]
    congr 1
    · congr 1; ring
    · congr 2; congr 1; ring
  rw [scalarK2_eq_expand2_scalarK, ← hsum]
  by_cases h2 : 2 ∣ n
  · obtain ⟨k, rfl⟩ := h2
    rw [coeff_expand_mul, coeff_expand_mul, scalarK_def, scalarA_def, scalarB_def]
    exact coeff_theta0_sub_X_mul_theta1 (by linarith)
  · rw [coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ h2,
      coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ h2]

private noncomputable def scalarKTail : SeriesZ := scalarK - (1 - PowerSeries.X) ^ 2

private lemma coeff_scalarKTail {n M : ℕ} (hM : n < 2 * (M + 1) ^ 2) :
    scalarKTail.coeff n =
      (∑ m ∈ Icc 1 M,
        (PowerSeries.X : SeriesZ) ^ (2 * m ^ 2) *
          (1 - PowerSeries.X ^ (2 * m + 1)) ^ 2).coeff n := by
  rw [scalarKTail, map_sub, scalarK_def, scalarA_def, scalarB_def,
    coeff_theta0_sub_X_mul_theta1 hM, ← map_sub]
  congr 1
  rw [sum_range_eq_add_Ico _ (Nat.succ_pos M),
    show Ico 1 (M + 1) = Icc 1 M by ext k; simp]
  simp only [mul_zero, zero_add, pow_one]; ring

private lemma isNonnegZ_double_telescope_sub {A B P : SeriesZ} {f g : ℕ → SeriesZ}
    {S₁ S₂ : ℕ → Finset ℕ} {bad : ℕ → ℕ → Prop} [∀ i j, Decidable (bad i j)]
    (hA : ∀ n k, k ≤ n → A.coeff k = (∑ i ∈ S₁ n, f i).coeff k)
    (hB : ∀ n k, k ≤ n → B.coeff k = (∑ j ∈ S₂ n, g j).coeff k)
    (hP : ∀ n, P = ∑ i ∈ S₁ n, ∑ j ∈ S₂ n, if bad i j then f i * g j else 0)
    (hgood : ∀ n, ∀ i ∈ S₁ n, ∀ j ∈ S₂ n, ¬ bad i j → IsNonnegZ (f i * g j * eulerEInv)) :
    IsNonnegZ ((A * B - P) * eulerEInv) := by
  refine isNonnegZ_iff.mpr fun n ↦ ?_
  have hAB : ∀ k ≤ n, (A * B).coeff k = ((∑ i ∈ S₁ n, f i) * (∑ j ∈ S₂ n, g j)).coeff k := by
    intro k hk
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine sum_congr rfl fun x hx ↦ ?_
    have := mem_antidiagonal.mp hx
    rw [hA n x.1 (by omega), hB n x.2 (by omega)]
  have hcongr : ((A * B - P) * eulerEInv).coeff n =
      (((∑ i ∈ S₁ n, f i) * (∑ j ∈ S₂ n, g j) - P) * eulerEInv).coeff n :=
    coeff_mul_congr_left fun k hk ↦ by rw [map_sub, map_sub, hAB k hk]
  have hdiff : ((∑ i ∈ S₁ n, f i) * (∑ j ∈ S₂ n, g j) - P) * eulerEInv =
      ∑ i ∈ S₁ n, ∑ j ∈ S₂ n, if bad i j then 0 else f i * g j * eulerEInv := by
    rw [hP n, sum_mul, ← sum_sub_distrib, sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum, ← sum_sub_distrib, sum_mul]
    refine sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  rw [hcongr, hdiff]
  exact isNonnegZ_iff.mp (isNonnegZ_sum _ fun i hi ↦ isNonnegZ_sum _ fun j hj ↦ by
    split_ifs with h
    · exact isNonnegZ_zero
    · exact hgood n i hi j hj h) n

private lemma isNonnegZ_K2_mul_L_sub_oddP0 :
    IsNonnegZ ((scalarK2 * scalarL - oddP0) * eulerEInv) := by
  let f : ℕ → SeriesZ := fun i ↦ (PowerSeries.X : SeriesZ) ^ (4 * i ^ 2) *
    (1 - PowerSeries.X ^ (4 * i + 2)) ^ 2
  let g : ℕ → SeriesZ := fun j ↦ (PowerSeries.X : SeriesZ) ^ (2 * j * (j - 1)) *
    (1 - PowerSeries.X ^ (2 * j)) ^ 2
  refine isNonnegZ_double_telescope_sub (f := f) (g := g)
    (S₁ := fun n ↦ range (n + 3)) (S₂ := fun n ↦ Icc 1 (n + 3))
    (bad := fun i j ↦ i = 0 ∧ (j = 1 ∨ j = 2))
    (fun n k hk ↦ coeff_scalarK2 (by nlinarith))
    (fun n k hk ↦ by
      rw [scalarL_def, scalarB_def, scalarA_def]
      exact coeff_theta1_sub_theta0 (by nlinarith))
    (fun n ↦ ?_) (fun n i _ j hj hnot ↦ ?_)
  · have h1 : (∑ i ∈ range (n + 3), ∑ j ∈ Icc 1 (n + 3),
        if i = 0 ∧ (j = 1 ∨ j = 2) then f i * g j else 0) =
      ∑ j ∈ Icc 1 (n + 3), if j = 1 ∨ j = 2 then f 0 * g j else 0 := by
      rw [sum_eq_single 0]
      · refine sum_congr rfl fun j _ ↦ by simp
      · intro i _ hi0; exact sum_eq_zero fun j _ ↦ by simp [hi0]
      · intro h; exact False.elim (h (mem_range.mpr (by omega)))
    rw [h1, ← sum_filter, show (Icc 1 (n + 3)).filter (fun j ↦ j = 1 ∨ j = 2) = {1, 2} by
      ext j; simp only [mem_filter, mem_Icc, mem_insert, mem_singleton]; omega,
      sum_insert (by simp), sum_singleton, oddP0_def]
    simp only [f, g, mul_zero, pow_zero, one_mul, zero_add, Nat.sub_self]; norm_num; ring
  · have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
    rw [show f i * g j * eulerEInv =
        PowerSeries.X ^ (4 * i ^ 2 + 2 * j * (j - 1)) *
          ((1 - PowerSeries.X ^ (4 * i + 2)) ^ 2 *
            (1 - PowerSeries.X ^ (2 * j)) ^ 2 * eulerEInv) by
          dsimp only [f, g]; rw [pow_add]; ring]
    exact isNonnegZ_mul (isNonnegZ_X_pow _)
      (isNonnegZ_two_even_squares ⟨2 * i + 1, by ring⟩ ⟨j, by ring⟩
        (by omega) (by omega) (by omega))

private lemma isNonnegZ_L2_mul_L_sub_oddP2 :
    IsNonnegZ ((scalarL2 * scalarL - oddP2) * eulerEInv) := by
  let f : ℕ → SeriesZ := fun i ↦ (PowerSeries.X : SeriesZ) ^ (4 * i * (i - 1)) *
    (1 - PowerSeries.X ^ (4 * i)) ^ 2
  let g : ℕ → SeriesZ := fun j ↦ (PowerSeries.X : SeriesZ) ^ (2 * j * (j - 1)) *
    (1 - PowerSeries.X ^ (2 * j)) ^ 2
  refine isNonnegZ_double_telescope_sub (f := f) (g := g)
    (S₁ := fun n ↦ Icc 1 (n + 3)) (S₂ := fun n ↦ Icc 1 (n + 3))
    (bad := fun i j ↦ i = 1 ∧ (j = 1 ∨ j = 2))
    (fun n k hk ↦ coeff_scalarL2 (by nlinarith))
    (fun n k hk ↦ by
      rw [scalarL_def, scalarB_def, scalarA_def]
      exact coeff_theta1_sub_theta0 (by nlinarith))
    (fun n ↦ ?_) (fun n i hi j hj hnot ↦ ?_)
  · have h1 : (∑ i ∈ Icc 1 (n + 3), ∑ j ∈ Icc 1 (n + 3),
        if i = 1 ∧ (j = 1 ∨ j = 2) then f i * g j else 0) =
      ∑ j ∈ Icc 1 (n + 3), if j = 1 ∨ j = 2 then f 1 * g j else 0 := by
      rw [sum_eq_single 1]
      · refine sum_congr rfl fun j _ ↦ by simp
      · intro i _ hi1; exact sum_eq_zero fun j _ ↦ by simp [hi1]
      · intro h; exact False.elim (h (mem_Icc.mpr ⟨le_rfl, by omega⟩))
    rw [h1, ← sum_filter, show (Icc 1 (n + 3)).filter (fun j ↦ j = 1 ∨ j = 2) = {1, 2} by
      ext j; simp only [mem_filter, mem_Icc, mem_insert, mem_singleton]; omega,
      sum_insert (by simp), sum_singleton, oddP2_def]
    simp only [f, g, Nat.sub_self, mul_zero, pow_zero, one_mul]; norm_num; ring
  · have hi1 : 1 ≤ i := (mem_Icc.mp hi).1
    have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
    rw [show f i * g j * eulerEInv =
        PowerSeries.X ^ (4 * i * (i - 1) + 2 * j * (j - 1)) *
          ((1 - PowerSeries.X ^ (4 * i)) ^ 2 * (1 - PowerSeries.X ^ (2 * j)) ^ 2 * eulerEInv) by
          dsimp only [f, g]; rw [pow_add]; ring]
    exact isNonnegZ_mul (isNonnegZ_X_pow _)
      (isNonnegZ_two_even_squares ⟨2 * i, by ring⟩ ⟨j, by ring⟩ (by omega) (by omega) (by omega))

private lemma isNonnegZ_L2_mul_KTail : IsNonnegZ (scalarL2 * scalarKTail * eulerEInv) := by
  let f : ℕ → SeriesZ := fun i ↦ (PowerSeries.X : SeriesZ) ^ (4 * i * (i - 1)) *
    (1 - PowerSeries.X ^ (4 * i)) ^ 2
  let g : ℕ → SeriesZ := fun j ↦ (PowerSeries.X : SeriesZ) ^ (2 * j ^ 2) *
    (1 - PowerSeries.X ^ (2 * j + 1)) ^ 2
  have h := isNonnegZ_double_telescope_sub (A := scalarL2) (B := scalarKTail) (P := 0)
    (f := f) (g := g) (S₁ := fun n ↦ Icc 1 (n + 3)) (S₂ := fun n ↦ Icc 1 (n + 3))
    (bad := fun _ _ ↦ False)
    (fun n k hk ↦ coeff_scalarL2 (by nlinarith))
    (fun n k hk ↦ coeff_scalarKTail (by nlinarith))
    (fun _ ↦ by simp) (fun n i hi j hj _ ↦ ?_)
  · simpa using h
  · have hi1 : 1 ≤ i := (mem_Icc.mp hi).1
    have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
    rw [show f i * g j * eulerEInv =
        PowerSeries.X ^ (4 * i * (i - 1) + 2 * j ^ 2) *
          ((1 - PowerSeries.X ^ (2 * j + 1)) ^ 2 *
            (1 - PowerSeries.X ^ (4 * i)) ^ 2 * eulerEInv) by
          dsimp only [f, g]; rw [pow_add]; ring]
    exact isNonnegZ_mul (isNonnegZ_X_pow _)
      (isNonnegZ_mixed_squares_ge4 ⟨j, rfl⟩ ⟨2 * i, by ring⟩ (by omega) (by omega))

private lemma isNonnegZ_K2_mul_KTail_sub_oddP3 :
    IsNonnegZ ((scalarK2 * scalarKTail - oddP3) * eulerEInv) := by
  let f : ℕ → SeriesZ := fun i ↦ (PowerSeries.X : SeriesZ) ^ (4 * i ^ 2) *
    (1 - PowerSeries.X ^ (4 * i + 2)) ^ 2
  let g : ℕ → SeriesZ := fun j ↦ (PowerSeries.X : SeriesZ) ^ (2 * j ^ 2) *
    (1 - PowerSeries.X ^ (2 * j + 1)) ^ 2
  refine isNonnegZ_double_telescope_sub (f := f) (g := g)
    (S₁ := fun n ↦ range (n + 3)) (S₂ := fun n ↦ Icc 1 (n + 3))
    (bad := fun i j ↦ i = 0 ∧ (j = 1 ∨ j = 2))
    (fun n k hk ↦ coeff_scalarK2 (by nlinarith))
    (fun n k hk ↦ coeff_scalarKTail (by nlinarith))
    (fun n ↦ ?_) (fun n i _ j hj hnot ↦ ?_)
  · have h1 : (∑ i ∈ range (n + 3), ∑ j ∈ Icc 1 (n + 3),
        if i = 0 ∧ (j = 1 ∨ j = 2) then f i * g j else 0) =
      ∑ j ∈ Icc 1 (n + 3), if j = 1 ∨ j = 2 then f 0 * g j else 0 := by
      rw [sum_eq_single 0]
      · refine sum_congr rfl fun j _ ↦ by simp
      · intro i _ hi0; exact sum_eq_zero fun j _ ↦ by simp [hi0]
      · intro h; exact False.elim (h (mem_range.mpr (by omega)))
    rw [h1, ← sum_filter, show (Icc 1 (n + 3)).filter (fun j ↦ j = 1 ∨ j = 2) = {1, 2} by
      ext j; simp only [mem_filter, mem_Icc, mem_insert, mem_singleton]; omega,
      sum_insert (by simp), sum_singleton, oddP3_def]
    simp only [f, g, mul_zero, zero_add]; norm_num; ring
  · have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
    by_cases hi0 : i = 0
    · subst hi0
      rw [show f 0 * g j * eulerEInv =
          PowerSeries.X ^ (2 * j ^ 2) *
            ((1 - PowerSeries.X ^ 2) ^ 2 *
              (1 - PowerSeries.X ^ (2 * j + 1)) ^ 2 * eulerEInv) by
            dsimp only [f, g]; simp; ring]
      exact isNonnegZ_mul (isNonnegZ_X_pow _)
        (isNonnegZ_mixed_squares_two ⟨j, rfl⟩ (by omega))
    · rw [show f i * g j * eulerEInv =
          PowerSeries.X ^ (4 * i ^ 2 + 2 * j ^ 2) *
            ((1 - PowerSeries.X ^ (2 * j + 1)) ^ 2 *
              (1 - PowerSeries.X ^ (4 * i + 2)) ^ 2 * eulerEInv) by
            dsimp only [f, g]; rw [pow_add]; ring]
      exact isNonnegZ_mul (isNonnegZ_X_pow _)
        (isNonnegZ_mixed_squares_ge4 ⟨j, rfl⟩ ⟨2 * i + 1, by ring⟩ (by omega) (by omega))

private lemma isNonnegZ_scalarA_sub_one : IsNonnegZ (scalarA - 1) := by
  refine isNonnegZ_iff.mpr fun n ↦ ?_
  rw [map_sub, PowerSeries.coeff_one]
  cases n with
  | zero => rw [coeff_scalarA_small.1]; simp
  | succ k => simp [isNonnegZ_iff.mp isNonnegZ_scalarA (k + 1)]

private lemma isNonnegZ_scalarB_sub_two : IsNonnegZ (scalarB - 2) := by
  refine isNonnegZ_iff.mpr fun n ↦ ?_
  rw [map_sub, show (2 : SeriesZ) = PowerSeries.C 2 by simp, coeff_C]
  cases n with
  | zero => rw [coeff_scalarB_small.1]; simp
  | succ k => simp [isNonnegZ_iff.mp isNonnegZ_scalarB (k + 1)]

private lemma isNonnegZ_scalarAlpha_sub_one : IsNonnegZ (scalarAlpha - 1) := by
  refine isNonnegZ_iff.mpr fun n ↦ ?_
  rw [map_sub, PowerSeries.coeff_one]
  cases n with
  | zero =>
    have h0 : scalarAlpha.coeff 0 = 1 := by
      rw [scalarAlpha_def, phiSeries_def]
      change (expand 4 (NeZero.ne 4) (ramanujanPhi ℤ)).coeff (4 * 0) = 1
      rw [coeff_expand_mul, coeff_ramanujanPhi_zero]
    rw [h0]; simp
  | succ k => simp [isNonnegZ_iff.mp isNonnegZ_scalarAlpha (k + 1)]

private lemma isNonnegZ_scalarBeta_sub_two : IsNonnegZ (scalarBeta - 2) := by
  refine isNonnegZ_iff.mpr fun n ↦ ?_
  rw [map_sub, show (2 : SeriesZ) = PowerSeries.C 2 by simp, coeff_C]
  cases n with
  | zero =>
    have h0 : scalarBeta.coeff 0 = 2 := by
      rw [scalarBeta_def, psiSeries_def, show (2 : SeriesZ) = PowerSeries.C 2 by simp,
        PowerSeries.coeff_C_mul]
      change 2 * (expand 8 (NeZero.ne 8) (ramanujanPsi ℤ)).coeff (8 * 0) = 2
      rw [coeff_expand_mul, show (0 : ℕ) = 0 * (0 + 1) / 2 by rfl, coeff_ramanujanPsi_tri]; simp
    rw [h0]; simp
  | succ k => simp [isNonnegZ_iff.mp isNonnegZ_scalarBeta (k + 1)]

private lemma isNonnegZ_scalarB_mul_phi_sub :
    IsNonnegZ (scalarB * phiSeries - (2 + 4 * PowerSeries.X)) := by
  have hphi0 : phiSeries.coeff 0 = 1 := by rw [phiSeries_def, coeff_ramanujanPhi_zero]
  have hphi1 : phiSeries.coeff 1 = 2 := by
    rw [phiSeries_def]; simpa using coeff_ramanujanPhi_sq ℤ (m := 1) one_ne_zero
  have hphi_sub : IsNonnegZ (phiSeries - (1 + 2 * PowerSeries.X)) := by
    refine isNonnegZ_iff.mpr fun n ↦ ?_
    rw [map_sub, map_add, show (2 : SeriesZ) = PowerSeries.C 2 by simp, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_one, coeff_X]
    cases n with
    | zero => rw [hphi0]; simp
    | succ k =>
      cases k with
      | zero => rw [hphi1]; simp
      | succ m => simp [isNonnegZ_iff.mp isNonnegZ_phiSeries (m + 2)]
  rw [show scalarB * phiSeries - (2 + 4 * PowerSeries.X) =
      (scalarB - 2) * phiSeries + 2 * (phiSeries - (1 + 2 * PowerSeries.X)) by ring]
  exact isNonnegZ_add (isNonnegZ_mul isNonnegZ_scalarB_sub_two isNonnegZ_phiSeries)
    (isNonnegZ_mul (isNonnegZ_natCast 2) hphi_sub)

private lemma isNonnegZ_l1OddPlus_sub :
    IsNonnegZ (l1OddPlus - ((scalarA - 1) * oddKernelFull .H1 + oddKernelFull .H0)) := by
  have hK : scalarK = (1 - PowerSeries.X) ^ 2 + scalarKTail := by rw [scalarKTail]; ring
  have hid : (1 - PowerSeries.X) * scalarL2 + phiSeries * scalarA =
      phiSeries * (scalarA - 1) + scalarBeta + PowerSeries.X * scalarAlpha := by
    rw [scalarL2_def, phiSeries_eq_alpha_add]; ring
  have hstep1 : l1OddPlus -
      (scalarA * oddP0 + PowerSeries.X * scalarB * (1 - PowerSeries.X) *
        (phiSeries * (scalarA - 1) + scalarBeta + PowerSeries.X * scalarAlpha)) * eulerEInv =
      scalarA * ((scalarK2 * scalarL - oddP0) * eulerEInv) +
        PowerSeries.X * scalarB * (scalarL2 * scalarKTail * eulerEInv) := by
    rw [l1OddPlus_def, hK, ← hid]; ring
  have hstep2 :
      (scalarA * oddP0 + PowerSeries.X * scalarB * (1 - PowerSeries.X) *
        (phiSeries * (scalarA - 1) + scalarBeta + PowerSeries.X * scalarAlpha)) * eulerEInv -
      ((scalarA - 1) * oddKernelFull .H1 + oddKernelFull .H0) =
      ((1 - PowerSeries.X) * eulerEInv) *
        (PowerSeries.X * (scalarA - 1) * (scalarB * phiSeries - (2 + 4 * PowerSeries.X)) +
          PowerSeries.X * (scalarB * scalarBeta - 4) +
          PowerSeries.X ^ 2 * (scalarB * scalarAlpha - 2)) := by
    rw [oddKernelFull_def, oddKernelFull_def, oddKernelNum_H1, oddKernelNum_H0]; ring
  have hdiff : l1OddPlus - ((scalarA - 1) * oddKernelFull .H1 + oddKernelFull .H0) =
      (scalarA * ((scalarK2 * scalarL - oddP0) * eulerEInv) +
        PowerSeries.X * scalarB * (scalarL2 * scalarKTail * eulerEInv)) +
      ((1 - PowerSeries.X) * eulerEInv) *
        (PowerSeries.X * (scalarA - 1) * (scalarB * phiSeries - (2 + 4 * PowerSeries.X)) +
          PowerSeries.X * (scalarB * scalarBeta - 4) +
          PowerSeries.X ^ 2 * (scalarB * scalarAlpha - 2)) := by
    rw [← hstep1, ← hstep2]; ring
  have hbB : IsNonnegZ (scalarB * scalarBeta - 4) := by
    rw [show scalarB * scalarBeta - 4 =
        (scalarB - 2) * scalarBeta + 2 * (scalarBeta - 2) by ring]
    exact isNonnegZ_add (isNonnegZ_mul isNonnegZ_scalarB_sub_two isNonnegZ_scalarBeta)
      (isNonnegZ_mul (isNonnegZ_natCast 2) isNonnegZ_scalarBeta_sub_two)
  have hbA : IsNonnegZ (scalarB * scalarAlpha - 2) := by
    rw [show scalarB * scalarAlpha - 2 =
        (scalarB - 2) * scalarAlpha + 2 * (scalarAlpha - 1) by ring]
    exact isNonnegZ_add (isNonnegZ_mul isNonnegZ_scalarB_sub_two isNonnegZ_scalarAlpha)
      (isNonnegZ_mul (isNonnegZ_natCast 2) isNonnegZ_scalarAlpha_sub_one)
  rw [hdiff, one_sub_X_mul_eulerEInv]
  exact isNonnegZ_add
    (isNonnegZ_add (isNonnegZ_mul isNonnegZ_scalarA isNonnegZ_K2_mul_L_sub_oddP0)
      (isNonnegZ_mul (isNonnegZ_mul isNonnegZ_X isNonnegZ_scalarB) isNonnegZ_L2_mul_KTail))
    (isNonnegZ_mul isNonnegZ_scalarQ2
      (isNonnegZ_add
        (isNonnegZ_add
          (isNonnegZ_mul (isNonnegZ_mul isNonnegZ_X isNonnegZ_scalarA_sub_one)
            isNonnegZ_scalarB_mul_phi_sub)
          (isNonnegZ_mul isNonnegZ_X hbB))
        (isNonnegZ_mul (isNonnegZ_X_pow 2) hbA)))

private lemma isNonnegZ_l1OddMinus_sub :
    IsNonnegZ (l1OddMinus - (PowerSeries.X * (scalarA - 1) * oddKernelFull .I +
      (scalarB - 2) * oddKernelFull .J0 + oddKernelFull .H)) := by
  have hK : scalarK = (1 - PowerSeries.X) ^ 2 + scalarKTail := by rw [scalarKTail]; ring
  have hid : (1 - PowerSeries.X) * scalarK2 + PowerSeries.X * phiSeries * scalarA =
      scalarAlpha + PowerSeries.X * phiSeries * (scalarA - 1) +
        PowerSeries.X ^ 3 * scalarBeta := by
    rw [scalarK2_def, phiSeries_eq_alpha_add]; ring
  have hstep1 : l1OddMinus -
      (PowerSeries.X * scalarA * oddP2 + scalarB * oddP3 +
        scalarB * (1 - PowerSeries.X) *
          (scalarAlpha + PowerSeries.X * phiSeries * (scalarA - 1) +
            PowerSeries.X ^ 3 * scalarBeta)) * eulerEInv =
      PowerSeries.X * scalarA * ((scalarL2 * scalarL - oddP2) * eulerEInv) +
        scalarB * ((scalarK2 * scalarKTail - oddP3) * eulerEInv) := by
    rw [l1OddMinus_def, hK, ← hid]; ring
  have hstep2 :
      (PowerSeries.X * scalarA * oddP2 + scalarB * oddP3 +
        scalarB * (1 - PowerSeries.X) *
          (scalarAlpha + PowerSeries.X * phiSeries * (scalarA - 1) +
            PowerSeries.X ^ 3 * scalarBeta)) * eulerEInv -
      (PowerSeries.X * (scalarA - 1) * oddKernelFull .I +
        (scalarB - 2) * oddKernelFull .J0 + oddKernelFull .H) =
      ((1 - PowerSeries.X) * eulerEInv) *
        (scalarB * (scalarAlpha - 1) + PowerSeries.X ^ 3 * scalarB * (scalarBeta - 2) +
          PowerSeries.X * (scalarA - 1) * (scalarB * phiSeries - (2 + 4 * PowerSeries.X))) := by
    rw [oddKernelFull_def, oddKernelFull_def, oddKernelFull_def,
      oddKernelNum_I, oddKernelNum_J0, oddKernelNum_H]; ring
  have hdiff : l1OddMinus - (PowerSeries.X * (scalarA - 1) * oddKernelFull .I +
      (scalarB - 2) * oddKernelFull .J0 + oddKernelFull .H) =
      (PowerSeries.X * scalarA * ((scalarL2 * scalarL - oddP2) * eulerEInv) +
        scalarB * ((scalarK2 * scalarKTail - oddP3) * eulerEInv)) +
      ((1 - PowerSeries.X) * eulerEInv) *
        (scalarB * (scalarAlpha - 1) + PowerSeries.X ^ 3 * scalarB * (scalarBeta - 2) +
          PowerSeries.X * (scalarA - 1) * (scalarB * phiSeries - (2 + 4 * PowerSeries.X))) := by
    rw [← hstep1, ← hstep2]; ring
  rw [hdiff, one_sub_X_mul_eulerEInv]
  exact isNonnegZ_add
    (isNonnegZ_add
      (isNonnegZ_mul (isNonnegZ_mul isNonnegZ_X isNonnegZ_scalarA) isNonnegZ_L2_mul_L_sub_oddP2)
      (isNonnegZ_mul isNonnegZ_scalarB isNonnegZ_K2_mul_KTail_sub_oddP3))
    (isNonnegZ_mul isNonnegZ_scalarQ2
      (isNonnegZ_add
        (isNonnegZ_add
          (isNonnegZ_mul isNonnegZ_scalarB isNonnegZ_scalarAlpha_sub_one)
          (isNonnegZ_mul (isNonnegZ_mul (isNonnegZ_X_pow 3) isNonnegZ_scalarB)
            isNonnegZ_scalarBeta_sub_two))
        (isNonnegZ_mul (isNonnegZ_mul isNonnegZ_X isNonnegZ_scalarA_sub_one)
          isNonnegZ_scalarB_mul_phi_sub)))

/-- **Lemma `lem:l1-odd-capacity`** (part 1): $[x^n] g_+ \ge 1$ for all $n \ge 0$. -/
theorem one_le_coeff_l1OddPlus (n : ℕ) : 1 ≤ l1OddPlus.coeff n := by
  have hge := isNonnegZ_iff.mp isNonnegZ_l1OddPlus_sub n
  rw [map_sub, map_add] at hge
  by_cases hn2 : n = 2
  · subst hn2
    have hH0 : 0 ≤ (oddKernelFull .H0).coeff 2 := isNonnegZ_iff.mp (isNonnegZ_oddKernelFull .H0) 2
    have hmul : 2 ≤ ((scalarA - 1) * oddKernelFull .H1).coeff 2 := by
      rw [PowerSeries.coeff_mul]
      have h20 : (2, 0) ∈ antidiagonal 2 := mem_antidiagonal.mpr rfl
      have hterm : (scalarA - 1).coeff (2, 0).1 * (oddKernelFull .H1).coeff (2, 0).2 = 2 := by
        dsimp only
        rw [map_sub, coeff_scalarA_small.2.2.1, PowerSeries.coeff_one, coeff_oddKernelFull_H1_zero]
        norm_num
      have hle := Finset.single_le_sum
        (f := fun x : ℕ × ℕ ↦ (scalarA - 1).coeff x.1 * (oddKernelFull .H1).coeff x.2)
        (fun x _ ↦ mul_nonneg (isNonnegZ_iff.mp isNonnegZ_scalarA_sub_one x.1)
          (isNonnegZ_iff.mp (isNonnegZ_oddKernelFull .H1) x.2))
        h20
      linarith
    linarith
  · have hH0 : 1 ≤ (oddKernelFull .H0).coeff n := coeff_oddKernelFull_H0_ge_one hn2
    have h1 : 0 ≤ ((scalarA - 1) * oddKernelFull .H1).coeff n :=
      isNonnegZ_iff.mp (isNonnegZ_mul isNonnegZ_scalarA_sub_one (isNonnegZ_oddKernelFull .H1)) n
    linarith

/-- **Lemma `lem:l1-odd-capacity`** (part 2): $[x^n] g_- \ge 1$ for all $n \ge 0$. -/
theorem one_le_coeff_l1OddMinus (n : ℕ) : 1 ≤ l1OddMinus.coeff n := by
  have hge := isNonnegZ_iff.mp isNonnegZ_l1OddMinus_sub n
  rw [map_sub, map_add, map_add] at hge
  have hI : 0 ≤ (PowerSeries.X * (scalarA - 1) * oddKernelFull .I).coeff n :=
    isNonnegZ_iff.mp (isNonnegZ_mul (isNonnegZ_mul isNonnegZ_X isNonnegZ_scalarA_sub_one)
      (isNonnegZ_oddKernelFull .I)) n
  have hJ : 0 ≤ ((scalarB - 2) * oddKernelFull .J0).coeff n :=
    isNonnegZ_iff.mp (isNonnegZ_mul isNonnegZ_scalarB_sub_two (isNonnegZ_oddKernelFull .J0)) n
  have hH : 1 ≤ (oddKernelFull .H).coeff n := coeff_oddKernelFull_H_ge_one n
  linarith

/-- **Lemma `lem:l1-odd-capacity`** (part 3): $[x^4] g_- \ge 3$. -/
theorem three_le_coeff_l1OddMinus_four : 3 ≤ l1OddMinus.coeff 4 := by
  have hge := isNonnegZ_iff.mp isNonnegZ_l1OddMinus_sub 4
  rw [map_sub, map_add, map_add] at hge
  have hI : 0 ≤ (PowerSeries.X * (scalarA - 1) * oddKernelFull .I).coeff 4 :=
    isNonnegZ_iff.mp (isNonnegZ_mul (isNonnegZ_mul isNonnegZ_X isNonnegZ_scalarA_sub_one)
      (isNonnegZ_oddKernelFull .I)) 4
  have hJ : 0 ≤ ((scalarB - 2) * oddKernelFull .J0).coeff 4 :=
    isNonnegZ_iff.mp (isNonnegZ_mul isNonnegZ_scalarB_sub_two (isNonnegZ_oddKernelFull .J0)) 4
  have hH : 3 ≤ (oddKernelFull .H).coeff 4 := coeff_oddKernelFull_H_four
  linarith

/-! ### Section 9.4: Restoring the fifth theta factor and Proposition `prop:local-L1` -/

private lemma coeff_expand2_l1EvenSlice_add (m : ℕ) :
    0 ≤ (expand 2 (NeZero.ne 2) l1EvenSlice).coeff m + if m = 6 then 1 else 0 := by
  by_cases h2 : 2 ∣ m
  · obtain ⟨k, rfl⟩ := h2
    rw [coeff_expand_mul]
    have hnn := isNonnegZ_iff.mp isNonnegZ_l1EvenSlice_add_X_cube k
    rw [map_add, coeff_X_pow] at hnn
    simpa [show 2 * k = 6 ↔ k = 3 by omega] using hnn
  · rw [coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ h2]
    have hne : m ≠ 6 := fun h ↦ h2 ⟨3, by omega⟩
    simp [hne]

private lemma coeff_coeffU_localR1_even_ge (h : ℤ) (m : ℕ) :
    (if (2 * h ^ 2 + 6 : ℤ) = (m : ℤ) then (-1 : ℤ) else 0) ≤
      (coeffU (2 * h) localR1).coeff m := by
  rw [coeffU_localR1_even ⟨h, by ring⟩,
    show (2 * h) ^ 2 / 2 = 2 * h ^ 2 by
      rw [show (2 * h) ^ 2 = 2 * (2 * h ^ 2) by ring, Int.mul_ediv_cancel_left _ two_ne_zero],
    coeff_X_pow_mul']
  have hnn : 0 ≤ 2 * h ^ 2 := by nlinarith
  by_cases hle : (2 * h ^ 2).toNat ≤ m
  · simp only [hle, ↓reduceIte]
    split_ifs with hm
    · have hsub : m - (2 * h ^ 2).toNat = 6 := by omega
      rw [hsub]
      have h6 := coeff_expand2_l1EvenSlice_add 6
      simp at h6; linarith
    · have hsub : m - (2 * h ^ 2).toNat ≠ 6 := by omega
      have h0 := coeff_expand2_l1EvenSlice_add (m - (2 * h ^ 2).toNat)
      simp only [hsub, ↓reduceIte, add_zero] at h0; exact h0
  · simp only [hle, ↓reduceIte]
    split_ifs with hm
    · exfalso; omega
    · exact le_rfl

private lemma coeff_coeffU_localR1_odd_ge (t : ℤ) (ht : Odd t) (m : ℕ) :
    (if (t ^ 2 + 1) / 2 ≤ (m : ℤ) ∧ ((m : ℤ) - (t ^ 2 + 1) / 2) % 2 = 0 then
        if t % 4 = 3 ∧ ((t ^ 2 + 1) / 2 + 8) = (m : ℤ) then (3 : ℤ) else 1
      else 0) ≤ (coeffU t localR1).coeff m := by
  have hmod : t % 4 = 1 ∨ t % 4 = 3 := by
    obtain ⟨a, rfl⟩ := ht; omega
  rcases hmod with h1 | h3
  · obtain ⟨h, rfl⟩ : ∃ h : ℤ, t = 1 + 4 * h := ⟨t / 4, by omega⟩
    rw [coeffU_localR1_one_mod_four h, coeff_X_pow_mul']
    have hnn : 0 ≤ ((1 + 4 * h) ^ 2 + 1) / 2 := by
      have : (1 + 4 * h) ^ 2 + 1 = 2 * (8 * h ^ 2 + 4 * h + 1) := by ring
      rw [this, Int.mul_ediv_cancel_left _ two_ne_zero]
      rcases le_or_gt h (-1) with hh | hh <;> nlinarith
    have hne3 : (1 + 4 * h) % 4 ≠ 3 := by omega
    simp only [hne3, false_and, ↓reduceIte]
    by_cases hle : (((1 + 4 * h) ^ 2 + 1) / 2).toNat ≤ m
    · simp only [hle, ↓reduceIte]
      split_ifs with hex
      · have hsub : m - (((1 + 4 * h) ^ 2 + 1) / 2).toNat =
            2 * ((m - (((1 + 4 * h) ^ 2 + 1) / 2).toNat) / 2) := by omega
        rw [hsub, coeff_expand_mul]
        exact one_le_coeff_l1OddPlus _
      · by_cases h2 : 2 ∣ m - (((1 + 4 * h) ^ 2 + 1) / 2).toNat
        · obtain ⟨k, hk⟩ := h2
          exfalso; exact hex ⟨by omega, by omega⟩
        · rw [coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ h2]
    · simp only [hle, ↓reduceIte]
      split_ifs with hex
      · exfalso; omega
      · exact le_rfl
  · obtain ⟨h, rfl⟩ : ∃ h : ℤ, t = -1 + 4 * h := ⟨(t + 1) / 4, by omega⟩
    rw [coeffU_localR1_neg_one_mod_four h, coeff_X_pow_mul']
    have hnn : 0 ≤ ((-1 + 4 * h) ^ 2 + 1) / 2 := by
      have : (-1 + 4 * h) ^ 2 + 1 = 2 * (8 * h ^ 2 - 4 * h + 1) := by ring
      rw [this, Int.mul_ediv_cancel_left _ two_ne_zero]
      rcases le_or_gt h 0 with hh | hh <;> nlinarith
    have heq3 : (-1 + 4 * h) % 4 = 3 := by omega
    simp only [heq3, true_and]
    by_cases hle : (((-1 + 4 * h) ^ 2 + 1) / 2).toNat ≤ m
    · simp only [hle, ↓reduceIte]
      split_ifs with hex h8
      · have hsub : m - (((-1 + 4 * h) ^ 2 + 1) / 2).toNat = 2 * 4 := by omega
        rw [hsub, coeff_expand_mul]
        exact three_le_coeff_l1OddMinus_four
      · have hsub : m - (((-1 + 4 * h) ^ 2 + 1) / 2).toNat =
            2 * ((m - (((-1 + 4 * h) ^ 2 + 1) / 2).toNat) / 2) := by omega
        rw [hsub, coeff_expand_mul]
        exact one_le_coeff_l1OddMinus _
      · by_cases h2 : 2 ∣ m - (((-1 + 4 * h) ^ 2 + 1) / 2).toNat
        · obtain ⟨k, hk⟩ := h2
          exfalso; exact hex ⟨by omega, by omega⟩
        · rw [coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ h2]
    · simp only [hle, ↓reduceIte]
      by_cases hex : ((-1 + 4 * h) ^ 2 + 1) / 2 ≤ (m : ℤ) ∧
          ((m : ℤ) - ((-1 + 4 * h) ^ 2 + 1) / 2) % 2 = 0
      · exfalso; omega
      · simp only [hex, ↓reduceIte]; exact le_rfl

private def l1TargetT (j h : ℤ) : ℤ :=
  if j = -1 ∧ h = 0 then -1 else if h ≤ 0 then 2 * h + 1 else 2 * h - 1

private def l1TargetE (j h : ℤ) : ℤ :=
  if j = -1 ∧ h = 0 then 8 else if h ≤ 0 then 2 + 4 * j - 10 * h else 4 - 4 * j + 10 * h

private def l1TargetSlot (j h : ℤ) : ℕ :=
  if j = -1 ∧ h = 0 then 1 else 0

private lemma l1Target_degree (j h : ℤ) :
    (j - 2 * h) * (2 * (j - 2 * h) - 1) + (2 * h ^ 2 + 6) =
      (j - l1TargetT j h) * (2 * (j - l1TargetT j h) - 1) +
        ((l1TargetT j h) ^ 2 + 1) / 2 + l1TargetE j h := by
  unfold l1TargetT l1TargetE
  split_ifs with h0 hle
  · obtain ⟨rfl, rfl⟩ := h0; decide
  · have hdiv : ((2 * h + 1) ^ 2 + 1) / 2 = 2 * h ^ 2 + 2 * h + 1 := by
      rw [show (2 * h + 1) ^ 2 + 1 = 2 * (2 * h ^ 2 + 2 * h + 1) by ring,
        Int.mul_ediv_cancel_left _ two_ne_zero]
    rw [hdiv]; ring
  · have hdiv : ((2 * h - 1) ^ 2 + 1) / 2 = 2 * h ^ 2 - 2 * h + 1 := by
      rw [show (2 * h - 1) ^ 2 + 1 = 2 * (2 * h ^ 2 - 2 * h + 1) by ring,
        Int.mul_ediv_cancel_left _ two_ne_zero]
    rw [hdiv]; ring

private lemma l1Target_odd (j h : ℤ) : Odd (l1TargetT j h) := by
  unfold l1TargetT
  split_ifs with h0 hle
  · exact ⟨-1, by norm_num⟩
  · exact ⟨h, by ring⟩
  · exact ⟨h - 1, by ring⟩

private lemma l1Target_e_even_pos {j : ℤ} (hj : j = -1 ∨ j = 0 ∨ j = 1) (h : ℤ) :
    ∃ k : ℕ, l1TargetE j h = 2 * (k : ℤ) := by
  unfold l1TargetE
  split_ifs with h0 hle
  · exact ⟨4, by norm_num⟩
  · have hge : 0 ≤ 2 + 4 * j - 10 * h := by rcases hj with rfl | rfl | rfl <;> omega
    refine ⟨((2 + 4 * j - 10 * h) / 2).toNat, ?_⟩; omega
  · have hge : 0 ≤ 4 - 4 * j + 10 * h := by rcases hj with rfl | rfl | rfl <;> omega
    refine ⟨((4 - 4 * j + 10 * h) / 2).toNat, ?_⟩; omega

private lemma l1Target_inj {j : ℤ} (hj : j = -1 ∨ j = 0 ∨ j = 1) {h₁ h₂ : ℤ}
    (ht : l1TargetT j h₁ = l1TargetT j h₂)
    (he : l1TargetE j h₁ = l1TargetE j h₂)
    (hs : l1TargetSlot j h₁ = l1TargetSlot j h₂) : h₁ = h₂ := by
  unfold l1TargetT at ht
  unfold l1TargetE at he
  unfold l1TargetSlot at hs
  split_ifs at ht he hs <;> rcases hj with rfl | rfl | rfl <;> omega

private lemma isNonnegZ_coeffU_localL1_rep {j : ℤ} (hj : j = -1 ∨ j = 0 ∨ j = 1) :
    IsNonnegZ (coeffU j localL1) := by
  classical
  refine isNonnegZ_iff.mpr fun N ↦ ?_
  rw [localL1_eq_thetaS_mul,
    coeff_coeffU_mul_of_support (fun _ hn _ hh ↦ thetaS_support_le hn hh) j]
  let S : Finset ℤ := Icc (-(N : ℤ)) (N : ℤ)
  have hterm : ∀ r : ℤ,
      (coeffU r thetaS * coeffU (j - r) localR1).coeff N =
        if (r * (2 * r - 1)).toNat ≤ N then
          (coeffU (j - r) localR1).coeff (N - (r * (2 * r - 1)).toNat)
        else 0 := fun r ↦ by
    rw [coeffU_thetaS, coeff_X_pow_mul']
  have hsum_eq : ∑ r ∈ S, (coeffU r thetaS * coeffU (j - r) localR1).coeff N =
      ∑ r ∈ S, if (r * (2 * r - 1)).toNat ≤ N then
        (coeffU (j - r) localR1).coeff (N - (r * (2 * r - 1)).toNat) else 0 :=
    sum_congr rfl fun r _ ↦ hterm r
  rw [hsum_eq]
  let negTerm : ℤ → ℤ := fun r ↦
    if Even (j - r) ∧ r * (2 * r - 1) + (2 * ((j - r) / 2) ^ 2 + 6) = (N : ℤ) then 1 else 0
  let posCap : ℤ → ℤ := fun r ↦
    if Odd (j - r) ∧ (∃ k : ℕ, r * (2 * r - 1) + (((j - r) ^ 2 + 1) / 2 + 2 * (k : ℤ)) = (N : ℤ))
    then
      if (j - r) % 4 = 3 ∧ r * (2 * r - 1) + (((j - r) ^ 2 + 1) / 2 + 8) = (N : ℤ) then 3 else 1
    else 0
  have hpoint : ∀ r ∈ S,
      posCap r - negTerm r ≤
        if (r * (2 * r - 1)).toNat ≤ N then
          (coeffU (j - r) localR1).coeff (N - (r * (2 * r - 1)).toNat) else 0 := fun r _ ↦ by
    have hqnn : 0 ≤ r * (2 * r - 1) := quad_nonneg_2h r
    rcases Int.even_or_odd (j - r) with hev | hodd
    · have hnotodd : ¬ Odd (j - r) := Int.not_odd_iff_even.mpr hev
      obtain ⟨h, hh⟩ : ∃ h : ℤ, j - r = 2 * h := by obtain ⟨a, ha⟩ := hev; exact ⟨a, by omega⟩
      have hdiv : (j - r) / 2 = h := by omega
      have hneg_simp : posCap r = 0 := by simp [posCap, hnotodd]
      rw [hneg_simp, zero_sub]
      dsimp only [negTerm]
      rw [hdiv]
      have h2hnn : 0 ≤ 2 * h ^ 2 := by nlinarith
      split_ifs with hcond hle
      · have hsub : (2 * h ^ 2 + 6 : ℤ) = ((N - (r * (2 * r - 1)).toNat : ℕ) : ℤ) := by omega
        have hge := coeff_coeffU_localR1_even_ge h (N - (r * (2 * r - 1)).toNat)
        rw [← hh] at hge
        simpa [hsub] using hge
      · exfalso; exact hle (by omega)
      · have hsub : (2 * h ^ 2 + 6 : ℤ) ≠ ((N - (r * (2 * r - 1)).toNat : ℕ) : ℤ) := by
          intro heq; exact hcond ⟨hev, by omega⟩
        have hge := coeff_coeffU_localR1_even_ge h (N - (r * (2 * r - 1)).toNat)
        rw [← hh] at hge
        simpa [hsub] using hge
      · exact le_rfl
    · have hnoteven : ¬ Even (j - r) := Int.not_even_iff_odd.mpr hodd
      have hneg_simp : negTerm r = 0 := by simp [negTerm, hnoteven]
      rw [hneg_simp, sub_zero]
      dsimp only [posCap]
      have hodd_nn : 0 ≤ ((j - r) ^ 2 + 1) / 2 := by
        obtain ⟨a, ha⟩ := hodd
        rw [ha, show (2 * a + 1) ^ 2 + 1 = 2 * (2 * a ^ 2 + 2 * a + 1) by ring,
          Int.mul_ediv_cancel_left _ two_ne_zero]
        nlinarith
      by_cases hex : ∃ k : ℕ, r * (2 * r - 1) + (((j - r) ^ 2 + 1) / 2 + 2 * (k : ℤ)) = (N : ℤ)
      · obtain ⟨k, hk⟩ := hex
        have hle : (r * (2 * r - 1)).toNat ≤ N := by omega
        have hex_orig : ∃ k : ℕ,
            r * (2 * r - 1) + (((j - r) ^ 2 + 1) / 2 + 2 * (k : ℤ)) = (N : ℤ) := ⟨k, hk⟩
        simp only [hodd, hex_orig, and_self, hle, ↓reduceIte]
        have hcast : ((N - (r * (2 * r - 1)).toNat : ℕ) : ℤ) =
            (N : ℤ) - r * (2 * r - 1) := by
          rw [Nat.cast_sub hle, Int.toNat_of_nonneg hqnn]
        have hex' : ((j - r) ^ 2 + 1) / 2 ≤ ((N - (r * (2 * r - 1)).toNat : ℕ) : ℤ) ∧
            (((N - (r * (2 * r - 1)).toNat : ℕ) : ℤ) - ((j - r) ^ 2 + 1) / 2) % 2 = 0 := by
          rw [hcast]
          refine ⟨by linarith, ?_⟩
          have hd : (N : ℤ) - r * (2 * r - 1) - ((j - r) ^ 2 + 1) / 2 = 2 * (k : ℤ) := by
            linarith
          rw [hd]; omega
        have hge := coeff_coeffU_localR1_odd_ge (j - r) hodd (N - (r * (2 * r - 1)).toNat)
        simp only [hex'] at hge
        have h8iff : (r * (2 * r - 1) + (((j - r) ^ 2 + 1) / 2 + 8) = (N : ℤ)) ↔
            (((j - r) ^ 2 + 1) / 2 + 8 = ((N - (r * (2 * r - 1)).toNat : ℕ) : ℤ)) := by
          rw [hcast]; constructor <;> intro h <;> linarith
        simpa [h8iff] using hge
      · simp only [hodd, hex, and_false, ↓reduceIte]
        split_ifs with hle
        · have hge := coeff_coeffU_localR1_odd_ge (j - r) hodd (N - (r * (2 * r - 1)).toNat)
          refine le_trans ?_ hge
          split_ifs <;> norm_num
        · exact le_rfl
  have hsum_le : ∑ r ∈ S, posCap r - ∑ r ∈ S, negTerm r ≤
      ∑ r ∈ S, if (r * (2 * r - 1)).toNat ≤ N then
        (coeffU (j - r) localR1).coeff (N - (r * (2 * r - 1)).toNat) else 0 := by
    rw [← sum_sub_distrib]
    exact sum_le_sum hpoint
  suffices hcap : ∑ r ∈ S, negTerm r ≤ ∑ r ∈ S, posCap r by linarith
  let Nset : Finset ℤ := S.filter fun r ↦
    Even (j - r) ∧ r * (2 * r - 1) + (2 * ((j - r) / 2) ^ 2 + 6) = (N : ℤ)
  let Pset : Finset (ℤ × ℕ) := (S ×ˢ range 3).filter fun p ↦
    let r := p.1; let slot := p.2
    Odd (j - r) ∧
      (∃ k : ℕ, r * (2 * r - 1) + (((j - r) ^ 2 + 1) / 2 + 2 * (k : ℤ)) = (N : ℤ)) ∧
      (slot = 0 ∨ ((j - r) % 4 = 3 ∧ r * (2 * r - 1) + (((j - r) ^ 2 + 1) / 2 + 8) = (N : ℤ)))
  have hNsum : ∑ r ∈ S, negTerm r = (Nset.card : ℤ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine sum_congr rfl fun r _ ↦ by dsimp only [negTerm]; split_ifs <;> simp
  have hPsum : ∑ r ∈ S, posCap r = (Pset.card : ℤ) := by
    rw [Finset.card_filter, sum_product, Nat.cast_sum]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [Nat.cast_sum, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero, zero_add]
    dsimp only [posCap]
    split_ifs <;> simp_all
  rw [hNsum, hPsum]
  refine Nat.cast_le.mpr (Finset.card_le_card_of_injOn
    (fun r ↦ (j - l1TargetT j ((j - r) / 2), l1TargetSlot j ((j - r) / 2)))
    (fun r hr ↦ ?_) (fun r₁ hr₁ r₂ hr₂ heq ↦ ?_))
  · obtain ⟨_, hev, hdeg⟩ := mem_filter.mp hr
    set h := (j - r) / 2
    have hr_eq : r = j - 2 * h := by obtain ⟨a, ha⟩ := hev; omega
    have hr'_def : j - (j - l1TargetT j h) = l1TargetT j h := by ring
    have hdeg' : (j - l1TargetT j h) * (2 * (j - l1TargetT j h) - 1) +
        (((l1TargetT j h) ^ 2 + 1) / 2 + l1TargetE j h) = (N : ℤ) := by
      have := l1Target_degree j h
      rw [← hr_eq] at this; linarith
    obtain ⟨k, hk⟩ := l1Target_e_even_pos hj h
    have hr'_mem : j - l1TargetT j h ∈ S := by
      have h1 : 0 ≤ (l1TargetT j h ^ 2 + 1) / 2 := by
        obtain ⟨a, ha⟩ := l1Target_odd j h
        rw [ha, show (2 * a + 1) ^ 2 + 1 = 2 * (2 * a ^ 2 + 2 * a + 1) by ring,
          Int.mul_ediv_cancel_left _ two_ne_zero]; nlinarith
      have h2 : 0 ≤ l1TargetE j h := by omega
      have hqle : (j - l1TargetT j h) * (2 * (j - l1TargetT j h) - 1) ≤ (N : ℤ) := by omega
      rw [mem_Icc]; constructor <;> nlinarith
    have hslot_lt : l1TargetSlot j h < 3 := by unfold l1TargetSlot; split_ifs <;> omega
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hr'_mem, mem_range.mpr hslot_lt⟩, ?_, ?_, ?_⟩
    · rw [hr'_def]; exact l1Target_odd j h
    · rw [hr'_def]; exact ⟨k, by rw [← hk]; exact hdeg'⟩
    · dsimp only
      rw [hr'_def]
      unfold l1TargetSlot
      split_ifs with h0
      · right
        obtain ⟨rfl, hh0⟩ := h0
        dsimp only [h] at hdeg' ⊢
        rw [hh0] at hdeg' ⊢
        refine ⟨by decide, ?_⟩
        have he8 : l1TargetE (-1) 0 = 8 := by decide
        rw [← he8]; exact hdeg'
      · left; rfl
  · obtain ⟨_, hev₁, hdeg₁⟩ := mem_filter.mp hr₁
    obtain ⟨_, hev₂, hdeg₂⟩ := mem_filter.mp hr₂
    set h₁ := (j - r₁) / 2
    set h₂ := (j - r₂) / 2
    have hr₁_eq : r₁ = j - 2 * h₁ := by obtain ⟨a, ha⟩ := hev₁; omega
    have hr₂_eq : r₂ = j - 2 * h₂ := by obtain ⟨a, ha⟩ := hev₂; omega
    have ht_eq : l1TargetT j h₁ = l1TargetT j h₂ := by
      have h1 : j - l1TargetT j h₁ = j - l1TargetT j h₂ := congrArg Prod.fst heq
      omega
    have hs_eq : l1TargetSlot j h₁ = l1TargetSlot j h₂ := congrArg Prod.snd heq
    have he_eq : l1TargetE j h₁ = l1TargetE j h₂ := by
      have hd₁ := l1Target_degree j h₁
      have hd₂ := l1Target_degree j h₂
      rw [← hr₁_eq] at hd₁; rw [← hr₂_eq] at hd₂
      rw [ht_eq] at hd₁
      linarith
    have hh : h₁ = h₂ := l1Target_inj hj ht_eq he_eq hs_eq
    omega

/-- **Proposition `prop:local-L1`** (`eq:l1-target`):
$(X^3 Y^2 - q u X Y^4 + q^3 (u^{-1} X^5 - q X^3 Y^2)) / D \in \mathbb{N}[u, u^{-1}][[q]]$. -/
theorem isNonnegUQ_localL1 : IsNonnegUQ localL1 := by
  have hcomb : localL1 =
      liftZToUQ (PowerSeries.X ^ 3 * eulerDInv) * thetaK 0 +
      liftZToUQ ((1 - PowerSeries.X ^ 4) * eulerDInv) * thetaK 2 +
      liftZToUQ (-(PowerSeries.X * eulerDInv)) * thetaK 4 := by
    rw [localL1_eq_kernelB_add, kernelB_def, kernelA_def, eulerDInvUQ_def]
    simp only [map_mul, map_neg, map_sub, map_one, map_pow, liftZToUQ_X]
    ring
  rw [hcomb]
  refine isNonnegUQ_quintic_comb_of_three _ _ _ ?_ ?_ ?_
  · rw [← hcomb]; exact isNonnegZ_coeffU_localL1_rep (Or.inl rfl)
  · rw [← hcomb]; exact isNonnegZ_coeffU_localL1_rep (Or.inr (Or.inl rfl))
  · rw [← hcomb]; exact isNonnegZ_coeffU_localL1_rep (Or.inr (Or.inr rfl))

/-- Kernel form of Proposition `prop:local-L1`: $\mathsf{B} + q^3 \mathsf{A} \ge 0$. -/
theorem isNonnegUQ_kernelB_add_X_cube_kernelA :
    IsNonnegUQ (kernelB + PowerSeries.X ^ 3 * kernelA) := by
  rw [← localL1_eq_kernelB_add]
  exact isNonnegUQ_localL1

end Papers.arxiv_2610_28186
