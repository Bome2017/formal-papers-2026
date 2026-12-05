module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koustav Banerjee, Manosij Ghosh Dastidar,
   "Conguences for Odd Unimodal Sequences and a Problem of Bringmann And Lovejoy",
   arXiv:2610.20135v1, https://arxiv.org/abs/2610.20135v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import Papers.arxiv_2610_20135.Defs

import PaperLib.NumberTheory.QSeries.TwoDissection
import Papers.arxiv_2610_20135.GeneratingFunctions

/-!
# Mixed False Theta Representation for Odd Unimodal Sequences

Shared formal power series summation helpers, false theta series definitions (`s1Series` and
`falSeries`), and the mixed false theta generating-function identity of Section 2 (`\label{lem1}`)
of `UnimodalcongruenceBL.tex` (`arXiv:2610.20135`):
`OU(q) = ∑_{n ≥ 0} (-1)^{n+1} q^{3n^2+2n} (1 + q^{2n+1}) +`
`(q; q^2)_∞^{-2} ∑_{n ≥ 0} (-1)^n q^{n(n+1)}`.

## Main declarations

* `s1Term`, `falTerm`, `s1Series`, `falSeries`: summands and series of the mixed false theta
  decomposition.
* `lem1`: mixed false theta generating function identity for `ouSeries`.

## Source correspondence

Section 2 (`\label{lem1}`) of `UnimodalcongruenceBL.tex`
(`arXiv:2610.20135`).
-/

public section

namespace Papers.arxiv_2610_20135

open PowerSeries QAnalogue
open scoped PowerSeries.WithPiTopology

/-! ### Shared $q$-Series Summation & Series Definitions -/

section SeriesDefs

private lemma sum_range_eq_of_X_pow_dvd {R : Type*} [CommRing R] {f : ℕ → R⟦X⟧}
    {d B N : ℕ} (hB : ∀ n : ℕ, B ≤ n → X ^ (d + 1) ∣ f n) (hBN : B ≤ N) :
    ∑ n ∈ Finset.range B, coeff d (f n) = ∑ n ∈ Finset.range N, coeff d (f n) :=
  Finset.sum_subset (Finset.range_mono hBN) fun n _ hn ↦
    X_pow_dvd_iff.mp (hB n (Nat.le_of_not_lt (Finset.mem_range.not.mp hn))) d (Nat.lt_succ_self d)

/-- `ℕ`-indexed power series convergence under uniform `X ^ (d + 1)` divisibility tails. -/
lemma hasSum_of_X_pow_dvd {R : Type*} [CommRing R] [TopologicalSpace R]
    {f : ℕ → R⟦X⟧} (hf : ∀ d : ℕ, ∃ B : ℕ, ∀ n : ℕ, B ≤ n → X ^ (d + 1) ∣ f n) :
    HasSum f (mk fun d ↦ ∑ n ∈ Finset.range (Classical.choose (hf d)), coeff d (f n)) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]; intro d; rw [coeff_mk]
  refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
  rw [Finset.mem_range, not_lt] at hn
  exact X_pow_dvd_iff.mp (Classical.choose_spec (hf d) n hn) d (Nat.lt_succ_self d)

private lemma hasSum_int_of_X_pow_dvd {R : Type*} [CommRing R] [TopologicalSpace R]
    {f : ℤ → R⟦X⟧} (hf : ∀ d : ℕ, ∃ B : ℕ, ∀ k : ℤ, B ≤ k.natAbs → X ^ (d + 1) ∣ f k) :
    HasSum f (mk fun d ↦
      ∑ k ∈ Finset.Icc (-((Classical.choose (hf d) : ℕ) : ℤ))
        ((Classical.choose (hf d) : ℕ) : ℤ), coeff d (f k)) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]; intro d; rw [coeff_mk]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
  exact X_pow_dvd_iff.mp (Classical.choose_spec (hf d) k (by omega)) d (Nat.lt_succ_self d)

/-- Truncation formula for the `d`-th coefficient of a `ℤ`-indexed `tsum` of power series. -/
lemma coeff_tsum_int_eq_sum_Icc {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {f : ℤ → R⟦X⟧} (hf : ∀ d : ℕ, ∃ B : ℕ, ∀ k : ℤ, B ≤ k.natAbs → X ^ (d + 1) ∣ f k)
    (d N : ℕ) (hN : ∀ k : ℤ, N < k.natAbs → coeff d (f k) = 0) :
    coeff d (∑' k : ℤ, f k) = ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), coeff d (f k) := by
  rw [(hasSum_int_of_X_pow_dvd hf).tsum_eq, coeff_mk]
  let B : ℕ := Classical.choose (hf d)
  have h1 := Finset.sum_subset (f := fun k ↦ coeff d (f k))
    (Finset.Icc_subset_Icc (by omega) (by omega) :
      Finset.Icc (-(B : ℤ)) (B : ℤ) ⊆ Finset.Icc (-(max B N : ℤ)) (max B N : ℤ))
    fun k _ hk ↦ by
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
      exact X_pow_dvd_iff.mp (Classical.choose_spec (hf d) k (by omega)) d (Nat.lt_succ_self d)
  have h2 := Finset.sum_subset (f := fun k ↦ coeff d (f k))
    (Finset.Icc_subset_Icc (by omega) (by omega) :
      Finset.Icc (-(N : ℤ)) (N : ℤ) ⊆ Finset.Icc (-(max B N : ℤ)) (max B N : ℤ))
    fun k _ hk ↦ by rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk; exact hN k (by omega)
  exact h1.trans h2.symm

private lemma tsum_eq_of_coeff {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {f : ℕ → R⟦X⟧} (hf : ∀ d : ℕ, ∃ B : ℕ, ∀ n : ℕ, B ≤ n → X ^ (d + 1) ∣ f n)
    {S : R⟦X⟧} (hS : ∀ d : ℕ, ∃ B : ℕ, ∀ N : ℕ, B ≤ N →
      coeff d S = ∑ n ∈ Finset.range N, coeff d (f n)) :
    (∑' n : ℕ, f n) = S := by
  rw [(hasSum_of_X_pow_dvd hf).tsum_eq]; ext d; rw [coeff_mk]
  obtain ⟨B', hB'⟩ := hS d
  rw [hB' (max (Classical.choose (hf d)) B') (le_max_right _ _)]
  exact sum_range_eq_of_X_pow_dvd (Classical.choose_spec (hf d)) (le_max_left _ _)

private lemma tsum_eq_zero_add_succ {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {f : ℕ → R⟦X⟧} (hf : ∀ d : ℕ, ∃ B : ℕ, ∀ n : ℕ, B ≤ n → X ^ (d + 1) ∣ f n) :
    (∑' n : ℕ, f n) = f 0 + ∑' n : ℕ, f (n + 1) := by
  have hf1 : ∀ d : ℕ, ∃ B : ℕ, ∀ n : ℕ, B ≤ n → X ^ (d + 1) ∣ f (n + 1) := fun d ↦
    ⟨Classical.choose (hf d), fun n hn ↦ Classical.choose_spec (hf d) (n + 1) (by omega)⟩
  refine tsum_eq_of_coeff hf fun d ↦ ?_
  rw [(hasSum_of_X_pow_dvd hf1).tsum_eq]
  refine ⟨Classical.choose (hf1 d) + 1, fun N hN ↦ ?_⟩
  rcases Nat.exists_eq_add_of_le hN with ⟨k, rfl⟩
  rw [map_add, coeff_mk,
    show Classical.choose (hf1 d) + 1 + k = (Classical.choose (hf1 d) + k) + 1 by omega,
    Finset.sum_range_succ',
    sum_range_eq_of_X_pow_dvd (Classical.choose_spec (hf1 d)) (Nat.le_add_right _ _), add_comm]

private lemma const_mul_tsum {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (c : R⟦X⟧) {f : ℕ → R⟦X⟧}
    (hf : ∀ d : ℕ, ∃ B : ℕ, ∀ n : ℕ, B ≤ n → X ^ (d + 1) ∣ f n) :
    c * (∑' n : ℕ, f n) = ∑' n : ℕ, (c * f n) := by
  have hcf : ∀ d : ℕ, ∃ B : ℕ, ∀ n : ℕ, B ≤ n → X ^ (d + 1) ∣ c * f n := fun d ↦
    ⟨Classical.choose (hf d), fun n hn ↦ dvd_mul_of_dvd_right (Classical.choose_spec (hf d) n hn) _⟩
  refine (tsum_eq_of_coeff hcf fun d ↦ ?_).symm
  rw [(hasSum_of_X_pow_dvd hf).tsum_eq]
  refine ⟨Classical.choose (hf d), fun N hN ↦ ?_⟩
  have hswap : coeff d (∑ n ∈ Finset.range N, c * f n) =
      ∑ p ∈ Finset.antidiagonal d, coeff p.1 c * ∑ n ∈ Finset.range N, coeff p.2 (f n) := by
    rw [map_sum]; simp_rw [coeff_mul, Finset.mul_sum]; exact Finset.sum_comm
  rw [← map_sum, hswap, coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp' := Finset.mem_antidiagonal.mp hp
  rw [coeff_mk]; congr 1
  exact (sum_range_eq_of_X_pow_dvd (Classical.choose_spec (hf p.2)) (le_max_left _ N)).trans
    (sum_range_eq_of_X_pow_dvd
      (fun n hn ↦ dvd_trans (pow_dvd_pow (X : R⟦X⟧) (by omega))
        (Classical.choose_spec (hf d) n (le_trans hN hn)))
      (le_max_right _ N)).symm

private lemma tsum_add_of_X_pow_dvd {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {f g : ℕ → R⟦X⟧}
    (hf : ∀ d : ℕ, ∃ B : ℕ, ∀ n : ℕ, B ≤ n → X ^ (d + 1) ∣ f n)
    (hg : ∀ d : ℕ, ∃ B : ℕ, ∀ n : ℕ, B ≤ n → X ^ (d + 1) ∣ g n) :
    (∑' n : ℕ, f n) + (∑' n : ℕ, g n) = ∑' n : ℕ, (f n + g n) := by
  have hfg : ∀ d : ℕ, ∃ B : ℕ, ∀ n : ℕ, B ≤ n → X ^ (d + 1) ∣ f n + g n := fun d ↦
    ⟨max (Classical.choose (hf d)) (Classical.choose (hg d)), fun n hn ↦
      dvd_add (Classical.choose_spec (hf d) n (le_trans (le_max_left _ _) hn))
        (Classical.choose_spec (hg d) n (le_trans (le_max_right _ _) hn))⟩
  refine (tsum_eq_of_coeff hfg fun d ↦ ?_).symm
  rw [(hasSum_of_X_pow_dvd hf).tsum_eq, (hasSum_of_X_pow_dvd hg).tsum_eq]
  refine ⟨max (Classical.choose (hf d)) (Classical.choose (hg d)), fun N hN ↦ ?_⟩
  rw [map_add, coeff_mk, coeff_mk,
    sum_range_eq_of_X_pow_dvd (Classical.choose_spec (hf d)) (le_trans (le_max_left _ _) hN),
    sum_range_eq_of_X_pow_dvd (Classical.choose_spec (hg d)) (le_trans (le_max_right _ _) hN),
    ← Finset.sum_add_distrib]
  simp_rw [map_add]

private lemma map_tsum_int_of_X_pow_dvd (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    {fZ : ℕ → ℤ⟦X⟧} {fR : ℕ → R⟦X⟧}
    (hfZ : ∀ d : ℕ, ∃ B : ℕ, ∀ n : ℕ, B ≤ n → X ^ (d + 1) ∣ fZ n)
    (hfR : ∀ d : ℕ, ∃ B : ℕ, ∀ n : ℕ, B ≤ n → X ^ (d + 1) ∣ fR n)
    (hmap : ∀ n : ℕ, map (Int.castRingHom R) (fZ n) = fR n) :
    map (Int.castRingHom R) (∑' n : ℕ, fZ n) = ∑' n : ℕ, fR n := by
  ext d
  rw [coeff_map, (hasSum_of_X_pow_dvd hfZ).tsum_eq, (hasSum_of_X_pow_dvd hfR).tsum_eq,
    coeff_mk, coeff_mk, map_sum]
  have hterm : ∀ n : ℕ, Int.castRingHom R (coeff d (fZ n)) = coeff d (fR n) := fun n ↦ by
    rw [← coeff_map, hmap n]
  simp_rw [hterm]
  have h1 : ∑ n ∈ Finset.range (Classical.choose (hfZ d)), coeff d (fR n) =
      ∑ n ∈ Finset.range (max (Classical.choose (hfZ d)) (Classical.choose (hfR d))),
        coeff d (fR n) :=
    Finset.sum_subset
      (Finset.range_mono (le_max_left (Classical.choose (hfZ d)) (Classical.choose (hfR d))))
      fun n _ hn ↦ by
        rw [← hterm n, X_pow_dvd_iff.mp (Classical.choose_spec (hfZ d) n
          (Nat.le_of_not_lt (Finset.mem_range.not.mp hn))) d (Nat.lt_succ_self d), map_zero]
  exact h1.trans
    (sum_range_eq_of_X_pow_dvd (Classical.choose_spec (hfR d)) (le_max_right _ _)).symm

/-- Cast of `Int.negOnePow k` into `R⟦X⟧` equals `C (Int.negOnePow k : R)`. -/
lemma units_negOnePow_cast_eq_C (R : Type*) [CommRing R] (k : ℤ) :
    (Int.negOnePow k : R⟦X⟧) = C (Int.negOnePow k : R) := by ext n; cases n <;> simp

private lemma units_negOnePow_succ_cast (R : Type*) [CommRing R] (n : ℤ) :
    (Int.negOnePow (n + 1) : R⟦X⟧) = -(Int.negOnePow n : R⟦X⟧) := by
  rw [Int.negOnePow_succ]; simp

/-- The `n`-th summand `(-1)^{n+1} q^{3n^2 + 2n} (1 + q^{2n+1})` of the false theta part. -/
noncomputable def s1Term (R : Type*) [CommRing R] (n : ℕ) : R⟦X⟧ :=
  (Int.negOnePow (n + 1 : ℤ) : R⟦X⟧) * (X : R⟦X⟧) ^ (3 * n ^ 2 + 2 * n) *
    (1 + (X : R⟦X⟧) ^ (2 * n + 1))

/-- Unfolding lemma for `s1Term`. -/
lemma s1Term_def (R : Type*) [CommRing R] (n : ℕ) :
    s1Term R n =
      (Int.negOnePow (n + 1 : ℤ) : R⟦X⟧) * (X : R⟦X⟧) ^ (3 * n ^ 2 + 2 * n) *
        (1 + (X : R⟦X⟧) ^ (2 * n + 1)) := by
  unfold s1Term; rfl

/-- The `n`-th summand `(-1)^n q^{n(n+1)}` of the triangular false theta series. -/
noncomputable def falTerm (R : Type*) [CommRing R] (n : ℕ) : R⟦X⟧ :=
  (Int.negOnePow n : R⟦X⟧) * (X : R⟦X⟧) ^ (n * (n + 1))

/-- Unfolding lemma for `falTerm`. -/
lemma falTerm_def (R : Type*) [CommRing R] (n : ℕ) :
    falTerm R n = (Int.negOnePow n : R⟦X⟧) * (X : R⟦X⟧) ^ (n * (n + 1)) := by
  unfold falTerm; rfl

/-- Uniform `X ^ (d + 1)` divisibility tail for `s1Term R`. -/
lemma dvd_s1Term (R : Type*) [CommRing R] (d : ℕ) :
    ∃ B : ℕ, ∀ n : ℕ, B ≤ n → X ^ (d + 1) ∣ s1Term R n :=
  ⟨d + 1, fun n hn ↦ by
    rw [s1Term_def, mul_assoc]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow (X : R⟦X⟧) (by nlinarith)) _) _⟩

/-- Uniform `X ^ (d + 1)` divisibility tail for `falTerm R`. -/
lemma dvd_falTerm (R : Type*) [CommRing R] (d : ℕ) :
    ∃ B : ℕ, ∀ n : ℕ, B ≤ n → X ^ (d + 1) ∣ falTerm R n :=
  ⟨d + 1, fun n hn ↦ dvd_mul_of_dvd_right (pow_dvd_pow (X : R⟦X⟧) (by nlinarith)) _⟩

/-- The false theta series `∑_{n ≥ 0} (-1)^{n+1} q^{3n^2 + 2n} (1 + q^{2n+1})`. -/
noncomputable def s1Series (R : Type*) [CommRing R] [TopologicalSpace R] : R⟦X⟧ :=
  ∑' n : ℕ, s1Term R n

/-- Unfolding lemma for `s1Series`. -/
lemma s1Series_def (R : Type*) [CommRing R] [TopologicalSpace R] :
    s1Series R = ∑' n : ℕ, s1Term R n := by
  unfold s1Series; rfl

/-- The triangular false theta series `∑_{n ≥ 0} (-1)^n q^{n(n+1)}`. -/
noncomputable def falSeries (R : Type*) [CommRing R] [TopologicalSpace R] : R⟦X⟧ :=
  ∑' n : ℕ, falTerm R n

/-- Unfolding lemma for `falSeries`. -/
lemma falSeries_def (R : Type*) [CommRing R] [TopologicalSpace R] :
    falSeries R = ∑' n : ℕ, falTerm R n := by
  unfold falSeries; rfl

/-- Base-change compatibility of `s1Series` along `Int.castRingHom R`. -/
lemma map_s1Series (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    map (Int.castRingHom R) (s1Series ℤ) = s1Series R :=
  map_tsum_int_of_X_pow_dvd R (dvd_s1Term ℤ) (dvd_s1Term R) fun n ↦ by
    simp [s1Term_def, map_mul, map_add, map_pow, Int.coe_negOnePow]

/-- Base-change compatibility of `falSeries` along `Int.castRingHom R`. -/
lemma map_falSeries (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    map (Int.castRingHom R) (falSeries ℤ) = falSeries R :=
  map_tsum_int_of_X_pow_dvd R (dvd_falTerm ℤ) (dvd_falTerm R) fun n ↦ by
    simp [falTerm_def, map_mul, map_pow, Int.coe_negOnePow]

end SeriesDefs

/-! ### Mixed False Theta Representation (`\label{lem1}`) -/

section LemmaOne

private lemma tprod_one_sub_odd_eq (R : Type*) [CommRing R] [TopologicalSpace R] :
    (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) =
      ∏' n : ℕ, (1 - (X : R⟦X⟧) * ((X : R⟦X⟧) ^ 2) ^ n) := by
  congr 1; funext n; rw [← pow_mul, ← pow_succ']

/-- Identity `(q; q^2)_∞^{-2} = E(q^2)^2 / E(q)^2` via Euler's odd-distinct product identity. -/
lemma inv_tprod_one_sub_odd_sq_eq (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    Ring.inverse (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1)) ^ 2) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
        Ring.inverse (pentagonalSeries R ^ 2) := by
  have hodd : ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ (1 - (X : R⟦X⟧) ^ (2 * i + 1)) - 1 := fun d ↦
    ⟨d + 1, fun i hi ↦ by
      rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) (by omega))⟩
  have hsq : (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1)) ^ 2) =
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) ^ 2 := by
    simp_rw [sq]; exact (tprod_mul_tprod hodd hodd).symm
  have hu_odd : IsUnit (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) := by
    rw [tprod_one_sub_odd_eq]
    exact isUnit_tprod_one_sub_mul_pow (R := R) (c := X) (q := X ^ 2) (by simp) (by simp)
  have hu_pent : IsUnit (pentagonalSeries R) := isUnit_pentagonalSeries R
  have hrel : (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) ^ 2 *
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 = pentagonalSeries R ^ 2 := by
    rw [← mul_pow, tprod_one_sub_odd_mul_expand_two]
  rw [hsq]; refine (hu_odd.pow 2).mul_left_cancel ?_
  rw [Ring.mul_inverse_cancel _ (hu_odd.pow 2), ← mul_assoc, hrel,
    Ring.mul_inverse_cancel _ (hu_pent.pow 2)]

private noncomputable def rfTerm (r k : ℕ) : ℤ⟦X⟧ :=
  (X : ℤ⟦X⟧) ^ ((2 * r + 1) * k) *
    qPochhammer ((X : ℤ⟦X⟧) ^ (2 * r + 1)) ((X : ℤ⟦X⟧) ^ 2) k

private lemma dvd_rfTerm (r d : ℕ) :
    ∃ B : ℕ, ∀ k : ℕ, B ≤ k → X ^ (d + 1) ∣ rfTerm r k :=
  ⟨d + 1, fun k hk ↦ dvd_mul_of_dvd_left (pow_dvd_pow (X : ℤ⟦X⟧) (by nlinarith)) _⟩

private noncomputable def rfSeries (r : ℕ) : ℤ⟦X⟧ := ∑' k : ℕ, rfTerm r k

private lemma rfSeries_rec (r : ℕ) :
    rfSeries r =
      (1 + (X : ℤ⟦X⟧) ^ (2 * r + 1)) - (X : ℤ⟦X⟧) ^ (6 * r + 5) * rfSeries (r + 1) := by
  have hdvd1 : ∀ d : ℕ, ∃ B : ℕ, ∀ k : ℕ, B ≤ k → X ^ (d + 1) ∣ rfTerm r (k + 1) := fun d ↦
    ⟨d + 1, fun k hk ↦ dvd_mul_of_dvd_left (pow_dvd_pow (X : ℤ⟦X⟧) (by nlinarith)) _⟩
  have hrf_next : rfSeries (r + 1) = 1 + ∑' m : ℕ, rfTerm (r + 1) (m + 1) := by
    rw [rfSeries, tsum_eq_zero_add_succ (dvd_rfTerm (r + 1))]; simp [rfTerm]
  rw [rfSeries, tsum_eq_zero_add_succ (dvd_rfTerm r), tsum_eq_zero_add_succ hdvd1, hrf_next]
  let u : ℤ⟦X⟧ := (X : ℤ⟦X⟧) ^ r
  have hp21 : (X : ℤ⟦X⟧) ^ (2 * r + 1) = X * u ^ 2 := by
    dsimp only [u]; rw [show 2 * r + 1 = 1 + r * 2 by omega, pow_add, pow_one, pow_mul]
  have hp42 : (X : ℤ⟦X⟧) ^ (4 * r + 2) = X ^ 2 * u ^ 4 := by
    dsimp only [u]; rw [show 4 * r + 2 = 2 + r * 4 by omega, pow_add, pow_mul]
  have hp65 : (X : ℤ⟦X⟧) ^ (6 * r + 5) = X ^ 5 * u ^ 6 := by
    dsimp only [u]; rw [show 6 * r + 5 = 5 + r * 6 by omega, pow_add, pow_mul]
  have ht0 : rfTerm r 0 = 1 := by simp [rfTerm]
  have ht1 : rfTerm r 1 = X * u ^ 2 - X ^ 2 * u ^ 4 := by
    simp only [rfTerm, mul_one, qPochhammer_one]
    rw [mul_sub, mul_one, ← pow_add, show 2 * r + 1 + (2 * r + 1) = 4 * r + 2 by omega, hp21, hp42]
  let S_term : ℕ → ℤ⟦X⟧ := fun m ↦
    (X : ℤ⟦X⟧) ^ ((2 * r + 1) * (m + 2)) *
      qPochhammer ((X : ℤ⟦X⟧) ^ (2 * r + 3)) ((X : ℤ⟦X⟧) ^ 2) (m + 1)
  have hdvdS : ∀ d : ℕ, ∃ B : ℕ, ∀ m : ℕ, B ≤ m → X ^ (d + 1) ∣ S_term m := fun d ↦
    ⟨d + 1, fun m hm ↦ dvd_mul_of_dvd_left (pow_dvd_pow (X : ℤ⟦X⟧) (by nlinarith)) _⟩
  have hdvdS1 : ∀ d : ℕ, ∃ B : ℕ, ∀ m : ℕ, B ≤ m → X ^ (d + 1) ∣ S_term (m + 1) := fun d ↦
    ⟨d + 1, fun m hm ↦ dvd_mul_of_dvd_left (pow_dvd_pow (X : ℤ⟦X⟧) (by nlinarith)) _⟩
  have htail : (∑' m : ℕ, rfTerm r (m + 1 + 1)) = (1 - X * u ^ 2) * ∑' m : ℕ, S_term m := by
    rw [← hp21, const_mul_tsum _ hdvdS]; refine tsum_congr fun m ↦ ?_
    dsimp only [rfTerm, S_term]
    rw [qPochhammer_succ_left, ← pow_add, show 2 * r + 1 + 2 = 2 * r + 3 by omega]; ring
  have hS0 : (∑' m : ℕ, S_term m) = S_term 0 + ∑' m : ℕ, S_term (m + 1) :=
    tsum_eq_zero_add_succ hdvdS
  have hS_0 : S_term 0 = X ^ 2 * u ^ 4 - X ^ 5 * u ^ 6 := by
    dsimp only [S_term]; simp only [zero_add, qPochhammer_one]
    rw [mul_sub, mul_one, ← pow_add, show (2 * r + 1) * 2 = 4 * r + 2 by omega,
      show 4 * r + 2 + (2 * r + 3) = 6 * r + 5 by omega, hp42, hp65]
  let B_term : ℕ → ℤ⟦X⟧ := fun m ↦ (X : ℤ⟦X⟧) ^ (6 * r + 5) * rfTerm (r + 1) (m + 1)
  have hdvd_rf1 : ∀ d : ℕ, ∃ B : ℕ, ∀ m : ℕ, B ≤ m → X ^ (d + 1) ∣ rfTerm (r + 1) (m + 1) :=
    fun d ↦ ⟨d + 1, fun m hm ↦ dvd_mul_of_dvd_left (pow_dvd_pow (X : ℤ⟦X⟧) (by nlinarith)) _⟩
  have hdvdB : ∀ d : ℕ, ∃ B : ℕ, ∀ m : ℕ, B ≤ m → X ^ (d + 1) ∣ B_term m := fun d ↦
    ⟨d + 1, fun m hm ↦ dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
      (pow_dvd_pow (X : ℤ⟦X⟧) (by nlinarith)) _) _⟩
  have hS_succ : (∑' m : ℕ, S_term (m + 1)) =
      (X : ℤ⟦X⟧) ^ (2 * r + 1) * (∑' m : ℕ, S_term m) -
        (X : ℤ⟦X⟧) ^ (6 * r + 5) * (∑' m : ℕ, rfTerm (r + 1) (m + 1)) := by
    rw [eq_sub_iff_add_eq, const_mul_tsum ((X : ℤ⟦X⟧) ^ (2 * r + 1)) hdvdS,
      const_mul_tsum ((X : ℤ⟦X⟧) ^ (6 * r + 5)) hdvd_rf1, tsum_add_of_X_pow_dvd hdvdS1 hdvdB]
    refine tsum_congr fun (m : ℕ) ↦ ?_; dsimp only [B_term, S_term, rfTerm]
    rw [qPochhammer_succ_right, mul_sub, mul_one, ← pow_mul,
      ← mul_assoc ((X : ℤ⟦X⟧) ^ (6 * r + 5)), ← mul_assoc ((X : ℤ⟦X⟧) ^ (2 * r + 1)),
      ← pow_add, ← pow_add, ← pow_add, show 2 * (r + 1) + 1 = 2 * r + 3 by omega,
      show 2 * r + 3 + 2 * (m + 1) = 2 * r + 2 * m + 5 by ring,
      show 6 * r + 5 + (2 * r + 3) * (m + 1) =
        (2 * r + 1) * (m + 1 + 2) + (2 * r + 2 * m + 5) by ring,
      show 2 * r + 1 + (2 * r + 1) * (m + 2) = (2 * r + 1) * (m + 1 + 2) by ring,
      pow_add (X : ℤ⟦X⟧) ((2 * r + 1) * (m + 1 + 2)) (2 * r + 2 * m + 5)]; ring
  rw [hp21, hp65] at hS_succ; rw [hS_0] at hS0; rw [ht0, ht1, hp21, hp65]
  linear_combination htail + hS0 + hS_succ

private lemma rfSeries_zero_eq_neg_s1Series : rfSeries 0 = -s1Series ℤ := by
  have hpart : ∀ N : ℕ, rfSeries 0 + ∑ r ∈ Finset.range N, s1Term ℤ r =
      (Int.negOnePow (N : ℤ) : ℤ⟦X⟧) * (X : ℤ⟦X⟧) ^ (3 * N ^ 2 + 2 * N) * rfSeries N := by
    intro N; induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih, rfSeries_rec N]
      have hexp : 3 * (N + 1) ^ 2 + 2 * (N + 1) = (3 * N ^ 2 + 2 * N) + (6 * N + 5) := by ring
      dsimp only [s1Term]; rw [Nat.cast_add, Nat.cast_one, units_negOnePow_succ_cast, hexp, pow_add]
      ring
  have hzero : rfSeries 0 + s1Series ℤ = 0 := by
    ext d; have hZ := hasSum_of_X_pow_dvd (dvd_s1Term ℤ); obtain ⟨B, hB⟩ := dvd_s1Term ℤ d
    let N : ℕ := max B (d + 1)
    have hN_ge : d + 1 ≤ 3 * N ^ 2 + 2 * N := by
      have : d + 1 ≤ N := le_max_right B (d + 1); nlinarith
    have hdvd_rem : X ^ (d + 1) ∣ s1Series ℤ - ∑ r ∈ Finset.range N, s1Term ℤ r := by
      rw [s1Series, hZ.tsum_eq, X_pow_dvd_iff]; intro k hk
      rw [map_sub, coeff_mk, map_sum, sub_eq_zero]
      exact (sum_range_eq_of_X_pow_dvd
          (Classical.choose_spec (dvd_s1Term ℤ k)) (le_max_left _ N)).trans
        (sum_range_eq_of_X_pow_dvd
          (fun r hr ↦ dvd_trans (pow_dvd_pow (X : ℤ⟦X⟧) (by omega))
            (hB r (le_trans (le_max_left B (d + 1)) hr))) (le_max_right _ N)).symm
    have hdvd_part : X ^ (d + 1) ∣ rfSeries 0 + ∑ r ∈ Finset.range N, s1Term ℤ r := by
      rw [hpart N, mul_assoc]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow (X : ℤ⟦X⟧) hN_ge) _) _
    rw [show rfSeries 0 + s1Series ℤ =
      (rfSeries 0 + ∑ r ∈ Finset.range N, s1Term ℤ r) +
        (s1Series ℤ - ∑ r ∈ Finset.range N, s1Term ℤ r) by ring]
    exact X_pow_dvd_iff.mp (dvd_add hdvd_part hdvd_rem) d (Nat.lt_succ_self d)
  exact eq_neg_of_add_eq_zero_left hzero

private lemma isUnit_qPochhammer_X_pow (a m k : ℕ) (ha : 1 ≤ a) :
    IsUnit (qPochhammer ((X : ℤ⟦X⟧) ^ a) ((X : ℤ⟦X⟧) ^ m) k) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]; induction k with
  | zero => simp
  | succ k ih =>
    rw [qPochhammer_succ_right, map_mul]; refine IsUnit.mul ih ?_
    rw [map_sub, map_one, map_mul, map_pow, constantCoeff_X, zero_pow (by omega), zero_mul,
      sub_zero]
    exact isUnit_one

private lemma isUnit_one_sub_X_pow (m : ℕ) (hm : 1 ≤ m) : IsUnit (1 - (X : ℤ⟦X⟧) ^ m) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, map_pow, constantCoeff_X,
    zero_pow (by omega), sub_zero]; exact isUnit_one

private lemma ringInverse_mul_cancel_left_factor {A : Type*} [CommRing A] {a b : A}
    (ha : IsUnit a) (hb : IsUnit b) : a * Ring.inverse (a * b) = Ring.inverse b := by
  refine hb.mul_left_cancel ?_
  rw [Ring.mul_inverse_cancel _ hb, ← mul_assoc, mul_comm b a,
    Ring.mul_inverse_cancel _ (ha.mul hb)]

private lemma ringInverse_sub_ringInverse_of_unit {A : Type*} [CommRing A] {u v : A}
    (hu : IsUnit u) (hv : IsUnit v) :
    Ring.inverse u - Ring.inverse v = Ring.inverse u * Ring.inverse v * (v - u) := by
  refine (hu.mul hv).mul_left_cancel ?_
  calc (u * v) * (Ring.inverse u - Ring.inverse v)
      = v * (u * Ring.inverse u) - u * (v * Ring.inverse v) := by ring
    _ = (u * Ring.inverse u) * (v * Ring.inverse v) * (v - u) := by
      rw [Ring.mul_inverse_cancel _ hu, Ring.mul_inverse_cancel _ hv]; ring
    _ = (u * v) * (Ring.inverse u * Ring.inverse v * (v - u)) := by ring

private noncomputable def f1Term (r n : ℕ) : ℤ⟦X⟧ :=
  (X : ℤ⟦X⟧) ^ (2 * n + 1) *
    Ring.inverse (qPochhammer ((X : ℤ⟦X⟧) ^ (2 * r + 1)) ((X : ℤ⟦X⟧) ^ 2) (n + 1) *
      qPochhammer (X : ℤ⟦X⟧) ((X : ℤ⟦X⟧) ^ 2) (n + 1))

private noncomputable def f2Term (r k : ℕ) : ℤ⟦X⟧ :=
  (X : ℤ⟦X⟧) ^ ((2 * r + 1) * k) * qPochhammer (X : ℤ⟦X⟧) ((X : ℤ⟦X⟧) ^ 2) k

private lemma dvd_f1Term (r d : ℕ) : ∃ B : ℕ, ∀ n : ℕ, B ≤ n → X ^ (d + 1) ∣ f1Term r n :=
  ⟨d + 1, fun n hn ↦ dvd_mul_of_dvd_left (pow_dvd_pow (X : ℤ⟦X⟧) (by omega)) _⟩

private lemma dvd_f2Term (r d : ℕ) : ∃ B : ℕ, ∀ k : ℕ, B ≤ k → X ^ (d + 1) ∣ f2Term r k :=
  ⟨d + 1, fun k hk ↦ dvd_mul_of_dvd_left (pow_dvd_pow (X : ℤ⟦X⟧) (by nlinarith)) _⟩

private noncomputable def f1Series (r : ℕ) : ℤ⟦X⟧ := ∑' n : ℕ, f1Term r n
private noncomputable def f2Series (r : ℕ) : ℤ⟦X⟧ := ∑' k : ℕ, f2Term r k

private noncomputable def pProd (r : ℕ) : ℤ⟦X⟧ :=
  (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * r + 2 * n + 1))) *
    (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * n + 1)))

private noncomputable def rSeries (r : ℕ) : ℤ⟦X⟧ :=
  Ring.inverse (pProd r) *
    ∑' n : ℕ, (Int.negOnePow n : ℤ⟦X⟧) * (X : ℤ⟦X⟧) ^ (n * (n + 1) + 2 * r * n)

private lemma tprod_odd_shift_eq (r : ℕ) :
    (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * r + 2 * n + 1))) =
      ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * r + 1) * ((X : ℤ⟦X⟧) ^ 2) ^ n) := by
  congr 1; funext n; rw [← pow_mul, ← pow_add]; congr 2; omega

private lemma isUnit_tprod_odd_shift (r : ℕ) :
    IsUnit (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * r + 2 * n + 1))) := by
  rw [tprod_odd_shift_eq r]
  exact isUnit_tprod_one_sub_mul_pow (R := ℤ) (c := X ^ (2 * r + 1)) (q := X ^ 2)
    (by simp) (by simp)

private lemma isUnit_pProd (r : ℕ) : IsUnit (pProd r) :=
  (isUnit_tprod_odd_shift r).mul (by simpa using isUnit_tprod_odd_shift 0)

private lemma tprod_odd_shift_sub_one_dvd (r : ℕ) :
    X ^ (2 * r + 1) ∣ (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * r + 2 * n + 1))) - 1 := by
  have hp := hasProd_one_sub_mul_pow (R := ℤ) (c := X ^ (2 * r + 1)) (q := X ^ 2) (by simp)
  have hshift : (fun n : ℕ ↦ 1 - (X : ℤ⟦X⟧) ^ (2 * r + 1) * ((X : ℤ⟦X⟧) ^ 2) ^ n) =
      (fun n : ℕ ↦ 1 - (X : ℤ⟦X⟧) ^ (2 * r + 2 * n + 1)) := by
    funext n; rw [← pow_mul, ← pow_add]; congr 2; omega
  rw [hshift] at hp; rw [hp.tprod_eq, X_pow_dvd_iff]; intro d hd; rw [map_sub, coeff_mk, coeff_one]
  by_cases hd0 : d = 0
  · subst hd0; simp
  · rw [ite_eq_right hd0, sub_zero]
    have hdvd_one : X ^ (2 * r + 1) ∣
        (∏ i ∈ Finset.range (d + 1), (1 - (X : ℤ⟦X⟧) ^ (2 * r + 2 * i + 1))) - 1 := by
      clear hp hshift; induction d + 1 with
      | zero => simp
      | succ m ihm =>
        rw [Finset.prod_range_succ, show
          (∏ i ∈ Finset.range m, (1 - (X : ℤ⟦X⟧) ^ (2 * r + 2 * i + 1))) *
            (1 - (X : ℤ⟦X⟧) ^ (2 * r + 2 * m + 1)) - 1 =
            ((∏ i ∈ Finset.range m, (1 - (X : ℤ⟦X⟧) ^ (2 * r + 2 * i + 1))) - 1) *
              (1 - (X : ℤ⟦X⟧) ^ (2 * r + 2 * m + 1)) - (X : ℤ⟦X⟧) ^ (2 * r + 2 * m + 1) by ring]
        exact dvd_sub (dvd_mul_of_dvd_left ihm _) (pow_dvd_pow (X : ℤ⟦X⟧) (by omega))
    have hd0' := X_pow_dvd_iff.mp hdvd_one d hd
    rw [map_sub, coeff_one, ite_eq_right hd0, sub_zero] at hd0'; exact hd0'

private lemma tprod_odd_shift_rec (r : ℕ) :
    (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * r + 2 * n + 1))) =
      (1 - (X : ℤ⟦X⟧) ^ (2 * r + 1)) *
        ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * (r + 1) + 2 * n + 1)) := by
  ext d
  have hdvd_rem : ∀ s N : ℕ, d + 1 ≤ N →
      X ^ (d + 1) ∣ (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * s + 2 * n + 1))) -
        ∏ i ∈ Finset.range N, (1 - (X : ℤ⟦X⟧) ^ (2 * s + 2 * i + 1)) := by
    intro s N hN
    have hp := hasProd_one_sub_mul_pow (R := ℤ) (c := X ^ (2 * s + 1)) (q := X ^ 2) (by simp)
    have hshift : (fun n : ℕ ↦ 1 - (X : ℤ⟦X⟧) ^ (2 * s + 1) * ((X : ℤ⟦X⟧) ^ 2) ^ n) =
        (fun n : ℕ ↦ 1 - (X : ℤ⟦X⟧) ^ (2 * s + 2 * n + 1)) := by
      funext n; rw [← pow_mul, ← pow_add]; congr 2; omega
    rw [hshift] at hp; rw [hp.tprod_eq, X_pow_dvd_iff]; intro k hk
    rw [map_sub, coeff_mk, sub_eq_zero]
    refine (coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
      (Finset.range_mono (le_max_left (k + 1) N)) fun i hi ↦ ?_).symm.trans
      (coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
        (Finset.range_mono (le_max_right (k + 1) N)) fun i hi ↦ ?_)
    · have hi' : k + 1 ≤ i :=
        Nat.le_of_not_lt (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hi).2)
      rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) (by omega))
    · have hi' : N ≤ i :=
        Nat.le_of_not_lt (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hi).2)
      rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) (by omega))
  have h0 := X_pow_dvd_iff.mp (hdvd_rem r (d + 2) (by omega)) d (Nat.lt_succ_self d)
  rw [map_sub, sub_eq_zero] at h0
  have hprod_split : (∏ i ∈ Finset.range (d + 2), (1 - (X : ℤ⟦X⟧) ^ (2 * r + 2 * i + 1))) =
      (1 - (X : ℤ⟦X⟧) ^ (2 * r + 1)) *
        ∏ i ∈ Finset.range (d + 1), (1 - (X : ℤ⟦X⟧) ^ (2 * (r + 1) + 2 * i + 1)) := by
    rw [Finset.prod_range_succ']; simp only [mul_zero, add_zero]; rw [mul_comm]
    congr 2; funext i; congr 2; omega
  rw [h0, hprod_split, coeff_mul, coeff_mul]; refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp' := Finset.mem_antidiagonal.mp hp; congr 1
  have h1p := X_pow_dvd_iff.mp (hdvd_rem (r + 1) (d + 1) (by omega)) p.2 (by omega)
  rw [map_sub, sub_eq_zero] at h1p; exact h1p.symm

private lemma tprod_odd_shift_partial (r N : ℕ) :
    qPochhammer ((X : ℤ⟦X⟧) ^ (2 * r + 1)) ((X : ℤ⟦X⟧) ^ 2) N *
      (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * (r + N) + 2 * n + 1))) =
      ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * r + 2 * n + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [qPochhammer_succ_right, ← pow_mul, ← pow_add,
      show 2 * r + 1 + 2 * N = 2 * (r + N) + 1 by omega, mul_assoc,
      show r + (N + 1) = r + N + 1 by omega, ← tprod_odd_shift_rec (r + N)]; exact ih

private lemma f2Series_rec (r : ℕ) :
    (1 - (X : ℤ⟦X⟧) ^ (2 * r + 1)) * f2Series r +
      (X : ℤ⟦X⟧) ^ (2 * r + 2) * f2Series (r + 1) = 1 := by
  have hf1 : ∀ d : ℕ, ∃ B : ℕ, ∀ k : ℕ, B ≤ k →
      X ^ (d + 1) ∣ (1 - (X : ℤ⟦X⟧) ^ (2 * r + 1)) * f2Term r k := fun d ↦
    ⟨d + 1, fun k hk ↦ dvd_mul_of_dvd_right (dvd_f2Term r d |> fun _ ↦
      dvd_mul_of_dvd_left (pow_dvd_pow (X : ℤ⟦X⟧) (by nlinarith)) _) _⟩
  have hf2 : ∀ d : ℕ, ∃ B : ℕ, ∀ k : ℕ, B ≤ k →
      X ^ (d + 1) ∣ (X : ℤ⟦X⟧) ^ (2 * r + 2) * f2Term (r + 1) k := fun d ↦
    ⟨d + 1, fun k hk ↦ dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (pow_dvd_pow (X : ℤ⟦X⟧) (by nlinarith)) _) _⟩
  dsimp only [f2Series]
  rw [const_mul_tsum _ (dvd_f2Term r), const_mul_tsum _ (dvd_f2Term (r + 1)),
    tsum_add_of_X_pow_dvd hf1 hf2]
  have hterm : (fun k : ℕ ↦ (1 - (X : ℤ⟦X⟧) ^ (2 * r + 1)) * f2Term r k +
      (X : ℤ⟦X⟧) ^ (2 * r + 2) * f2Term (r + 1) k) =
      (fun k : ℕ ↦ f2Term r k - f2Term r (k + 1)) := by
    funext k; dsimp only [f2Term]; rw [qPochhammer_succ_right, ← pow_mul]
    have h12 : (X : ℤ⟦X⟧) ^ (2 * r + 2) * (X : ℤ⟦X⟧) ^ ((2 * (r + 1) + 1) * k) =
        (X : ℤ⟦X⟧) ^ ((2 * r + 1) * (k + 1)) * (X * (X : ℤ⟦X⟧) ^ (2 * k)) := by
      rw [← pow_add, ← pow_succ', ← pow_add]; congr 1; ring
    have hpow : (X : ℤ⟦X⟧) ^ ((2 * r + 1) * (k + 1)) =
        (X : ℤ⟦X⟧) ^ (2 * r + 1) * (X : ℤ⟦X⟧) ^ ((2 * r + 1) * k) := by
      rw [← pow_add]; congr 1; ring
    rw [← mul_assoc ((X : ℤ⟦X⟧) ^ (2 * r + 2)), h12, hpow]; ring
  rw [hterm]
  have hdvd_sub : ∀ d : ℕ, ∃ B : ℕ, ∀ k : ℕ, B ≤ k →
      X ^ (d + 1) ∣ f2Term r k - f2Term r (k + 1) :=
    fun d ↦ ⟨d + 1, fun k hk ↦ dvd_sub
      (dvd_mul_of_dvd_left (pow_dvd_pow (X : ℤ⟦X⟧) (by nlinarith)) _)
      (dvd_mul_of_dvd_left (pow_dvd_pow (X : ℤ⟦X⟧) (by nlinarith)) _)⟩
  have htel : ∀ M : ℕ, ∑ k ∈ Finset.range M, (f2Term r k - f2Term r (k + 1)) =
      f2Term r 0 - f2Term r M := fun M ↦ by
    induction M with | zero => simp | succ M ih => rw [Finset.sum_range_succ, ih]; ring
  refine tsum_eq_of_coeff hdvd_sub fun d ↦ ⟨d + 1, fun N hN ↦ ?_⟩
  have hdvdN : X ^ (d + 1) ∣ f2Term r N :=
    dvd_mul_of_dvd_left (pow_dvd_pow (X : ℤ⟦X⟧) (by nlinarith)) _
  rw [← map_sum, htel N, map_sub, show coeff d (f2Term r 0) = coeff d 1 by simp [f2Term],
    X_pow_dvd_iff.mp hdvdN d (Nat.lt_succ_self d), sub_zero]

private lemma f1Series_rec (r : ℕ) :
    (1 - (X : ℤ⟦X⟧) ^ (2 * r + 1)) * f1Series r +
      (X : ℤ⟦X⟧) ^ (2 * r + 2) * f1Series (r + 1) =
        Ring.inverse (pProd (r + 1)) - 1 := by
  have hf1 : ∀ d : ℕ, ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
      X ^ (d + 1) ∣ (1 - (X : ℤ⟦X⟧) ^ (2 * r + 1)) * f1Term r n := fun d ↦
    ⟨d + 1, fun n hn ↦ dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (pow_dvd_pow (X : ℤ⟦X⟧) (by omega)) _) _⟩
  have hf2 : ∀ d : ℕ, ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
      X ^ (d + 1) ∣ (X : ℤ⟦X⟧) ^ (2 * r + 2) * f1Term (r + 1) n := fun d ↦
    ⟨d + 1, fun n hn ↦ dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (pow_dvd_pow (X : ℤ⟦X⟧) (by omega)) _) _⟩
  dsimp only [f1Series]
  rw [const_mul_tsum _ (dvd_f1Term r), const_mul_tsum _ (dvd_f1Term (r + 1)),
    tsum_add_of_X_pow_dvd hf1 hf2]
  let Q : ℕ → ℤ⟦X⟧ := fun n ↦
    qPochhammer ((X : ℤ⟦X⟧) ^ (2 * r + 3)) ((X : ℤ⟦X⟧) ^ 2) n *
      qPochhammer (X : ℤ⟦X⟧) ((X : ℤ⟦X⟧) ^ 2) n
  let T : ℕ → ℤ⟦X⟧ := fun n ↦ Ring.inverse (Q n)
  have huQ : ∀ n : ℕ, IsUnit (Q n) := fun n ↦
    (isUnit_qPochhammer_X_pow (2 * r + 3) 2 n (by omega)).mul
      (by simpa using isUnit_qPochhammer_X_pow 1 2 n (by omega))
  have hterm : (fun n : ℕ ↦ (1 - (X : ℤ⟦X⟧) ^ (2 * r + 1)) * f1Term r n +
      (X : ℤ⟦X⟧) ^ (2 * r + 2) * f1Term (r + 1) n) = (fun n : ℕ ↦ T (n + 1) - T n) := by
    funext n; dsimp only [f1Term, T]; rw [show 2 * (r + 1) + 1 = 2 * r + 3 by omega]
    have hleft : qPochhammer ((X : ℤ⟦X⟧) ^ (2 * r + 1)) ((X : ℤ⟦X⟧) ^ 2) (n + 1) =
        (1 - (X : ℤ⟦X⟧) ^ (2 * r + 1)) *
          qPochhammer ((X : ℤ⟦X⟧) ^ (2 * r + 3)) ((X : ℤ⟦X⟧) ^ 2) n := by
      rw [qPochhammer_succ_left, ← pow_add]
    have hright : qPochhammer ((X : ℤ⟦X⟧) ^ (2 * r + 3)) ((X : ℤ⟦X⟧) ^ 2) (n + 1) =
        (1 - (X : ℤ⟦X⟧) ^ (2 * r + 2 * n + 3)) *
          qPochhammer ((X : ℤ⟦X⟧) ^ (2 * r + 3)) ((X : ℤ⟦X⟧) ^ 2) n := by
      rw [qPochhammer_succ_right, ← pow_mul, ← pow_add, mul_comm]; congr 3; omega
    have hu1 := isUnit_one_sub_X_pow (2 * r + 1) (by omega)
    have hu2 := isUnit_one_sub_X_pow (2 * r + 2 * n + 3) (by omega)
    have hu_mid : IsUnit (qPochhammer ((X : ℤ⟦X⟧) ^ (2 * r + 3)) ((X : ℤ⟦X⟧) ^ 2) n *
        qPochhammer (X : ℤ⟦X⟧) ((X : ℤ⟦X⟧) ^ 2) (n + 1)) :=
      (isUnit_qPochhammer_X_pow (2 * r + 3) 2 n (by omega)).mul
        (by simpa using isUnit_qPochhammer_X_pow 1 2 (n + 1) (by omega))
    have hinv_r : (1 - (X : ℤ⟦X⟧) ^ (2 * r + 1)) *
        Ring.inverse (qPochhammer ((X : ℤ⟦X⟧) ^ (2 * r + 1)) ((X : ℤ⟦X⟧) ^ 2) (n + 1) *
          qPochhammer (X : ℤ⟦X⟧) ((X : ℤ⟦X⟧) ^ 2) (n + 1)) =
        Ring.inverse (qPochhammer ((X : ℤ⟦X⟧) ^ (2 * r + 3)) ((X : ℤ⟦X⟧) ^ 2) n *
          qPochhammer (X : ℤ⟦X⟧) ((X : ℤ⟦X⟧) ^ 2) (n + 1)) := by
      rw [hleft, mul_assoc]; exact ringInverse_mul_cancel_left_factor hu1 hu_mid
    have hinv_r1 : (1 - (X : ℤ⟦X⟧) ^ (2 * r + 2 * n + 3)) *
        Ring.inverse (qPochhammer ((X : ℤ⟦X⟧) ^ (2 * r + 3)) ((X : ℤ⟦X⟧) ^ 2) (n + 1) *
          qPochhammer (X : ℤ⟦X⟧) ((X : ℤ⟦X⟧) ^ 2) (n + 1)) =
        Ring.inverse (qPochhammer ((X : ℤ⟦X⟧) ^ (2 * r + 3)) ((X : ℤ⟦X⟧) ^ 2) n *
          qPochhammer (X : ℤ⟦X⟧) ((X : ℤ⟦X⟧) ^ 2) (n + 1)) := by
      rw [hright, mul_assoc]; exact ringInverse_mul_cancel_left_factor hu2 hu_mid
    have hQ_rel : Q (n + 1) =
        (1 - (X : ℤ⟦X⟧) ^ (2 * r + 2 * n + 3)) * (1 - (X : ℤ⟦X⟧) ^ (2 * n + 1)) * Q n := by
      dsimp only [Q]
      rw [hright, qPochhammer_succ_right (X : ℤ⟦X⟧) ((X : ℤ⟦X⟧) ^ 2) n, ← pow_mul, ← pow_succ']
      ring
    have hT_diff : Ring.inverse (Q (n + 1)) - Ring.inverse (Q n) =
        (1 - (1 - (X : ℤ⟦X⟧) ^ (2 * r + 2 * n + 3)) * (1 - (X : ℤ⟦X⟧) ^ (2 * n + 1))) *
          Ring.inverse (Q (n + 1)) := by
      rw [ringInverse_sub_ringInverse_of_unit (huQ (n + 1)) (huQ n), hQ_rel,
        show Q n - (1 - (X : ℤ⟦X⟧) ^ (2 * r + 2 * n + 3)) * (1 - (X : ℤ⟦X⟧) ^ (2 * n + 1)) * Q n =
          Q n * (1 - (1 - (X : ℤ⟦X⟧) ^ (2 * r + 2 * n + 3)) * (1 - (X : ℤ⟦X⟧) ^ (2 * n + 1)))
          by ring,
        ← mul_assoc, mul_assoc _ (Ring.inverse (Q n)) (Q n), Ring.inverse_mul_cancel _ (huQ n),
        mul_one, mul_comm]
    rw [← mul_assoc, mul_comm (1 - (X : ℤ⟦X⟧) ^ (2 * r + 1)) ((X : ℤ⟦X⟧) ^ (2 * n + 1)),
      mul_assoc, hinv_r, ← hinv_r1]
    change (X : ℤ⟦X⟧) ^ (2 * n + 1) * ((1 - (X : ℤ⟦X⟧) ^ (2 * r + 2 * n + 3)) *
        Ring.inverse (Q (n + 1))) + (X : ℤ⟦X⟧) ^ (2 * r + 2) *
        ((X : ℤ⟦X⟧) ^ (2 * n + 1) * Ring.inverse (Q (n + 1))) =
      Ring.inverse (Q (n + 1)) - Ring.inverse (Q n)
    have hexp : (X : ℤ⟦X⟧) ^ (2 * r + 2) * (X : ℤ⟦X⟧) ^ (2 * n + 1) =
        (X : ℤ⟦X⟧) ^ (2 * r + 2 * n + 3) := by rw [← pow_add]; congr 1; omega
    rw [hT_diff, ← mul_assoc ((X : ℤ⟦X⟧) ^ (2 * r + 2)), hexp]; ring
  have hdvd_T : ∀ N : ℕ, X ^ (2 * N + 1) ∣ Ring.inverse (pProd (r + 1)) - T N := by
    intro N
    have hP_rel : pProd (r + 1) = Q N *
        ((∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * (r + 1 + N) + 2 * n + 1))) *
          (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * N + 2 * n + 1)))) := by
      dsimp only [pProd, Q]
      have h1 := tprod_odd_shift_partial (r + 1) N; have h2 := tprod_odd_shift_partial 0 N
      rw [show 2 * (r + 1) + 1 = 2 * r + 3 by omega] at h1
      simp only [mul_zero, zero_add, pow_one] at h2; rw [← h1, ← h2]; ring
    have hdvd_rem : X ^ (2 * N + 1) ∣
        (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * (r + 1 + N) + 2 * n + 1))) *
          (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * N + 2 * n + 1))) - 1 := by
      rw [show (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * (r + 1 + N) + 2 * n + 1))) *
          (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * N + 2 * n + 1))) - 1 =
          ((∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * (r + 1 + N) + 2 * n + 1))) - 1) *
            (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * N + 2 * n + 1))) +
          ((∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * N + 2 * n + 1))) - 1) by ring]
      exact dvd_add
        (dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow (X : ℤ⟦X⟧) (by omega))
          (tprod_odd_shift_sub_one_dvd (r + 1 + N))) _)
        (tprod_odd_shift_sub_one_dvd N)
    dsimp only [T]; rw [ringInverse_sub_ringInverse_of_unit (isUnit_pProd (r + 1)) (huQ N)]
    refine dvd_mul_of_dvd_right ?_ _
    rw [show Q N - pProd (r + 1) = -(Q N *
        ((∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * (r + 1 + N) + 2 * n + 1))) *
          (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * N + 2 * n + 1))) - 1)) by rw [hP_rel]; ring]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right hdvd_rem _)
  rw [hterm]
  have hdvd_subT : ∀ d : ℕ, ∃ B : ℕ, ∀ n : ℕ, B ≤ n → X ^ (d + 1) ∣ T (n + 1) - T n := fun d ↦
    ⟨d + 1, fun n hn ↦ by
      rw [show T (n + 1) - T n =
        (Ring.inverse (pProd (r + 1)) - T n) -
          (Ring.inverse (pProd (r + 1)) - T (n + 1)) by ring]
      exact dvd_sub (dvd_trans (pow_dvd_pow (X : ℤ⟦X⟧) (by omega)) (hdvd_T n))
        (dvd_trans (pow_dvd_pow (X : ℤ⟦X⟧) (by omega)) (hdvd_T (n + 1)))⟩
  have htel : ∀ M : ℕ, ∑ n ∈ Finset.range M, (T (n + 1) - T n) = T M - T 0 := fun M ↦ by
    induction M with | zero => simp | succ M ih => rw [Finset.sum_range_succ, ih]; ring
  refine tsum_eq_of_coeff hdvd_subT fun d ↦ ⟨d + 1, fun N hN ↦ ?_⟩
  rw [← map_sum, htel N, show T 0 = 1 by simp [T, Q], ← sub_eq_zero, ← map_sub,
    show (Ring.inverse (pProd (r + 1)) - 1) - (T N - 1) =
      Ring.inverse (pProd (r + 1)) - T N by ring]
  exact X_pow_dvd_iff.mp (dvd_trans (pow_dvd_pow (X : ℤ⟦X⟧) (by omega)) (hdvd_T N))
    d (Nat.lt_succ_self d)

private lemma rSeries_rec (r : ℕ) :
    (1 - (X : ℤ⟦X⟧) ^ (2 * r + 1)) * rSeries r +
      (X : ℤ⟦X⟧) ^ (2 * r + 2) * rSeries (r + 1) = Ring.inverse (pProd (r + 1)) := by
  let g : ℕ → ℕ → ℤ⟦X⟧ := fun s n ↦
    (Int.negOnePow n : ℤ⟦X⟧) * (X : ℤ⟦X⟧) ^ (n * (n + 1) + 2 * s * n)
  have hdvd_g : ∀ s d : ℕ, ∃ B : ℕ, ∀ n : ℕ, B ≤ n → X ^ (d + 1) ∣ g s n := fun s d ↦
    ⟨d + 1, fun n hn ↦ dvd_mul_of_dvd_right (pow_dvd_pow (X : ℤ⟦X⟧) (by nlinarith)) _⟩
  have hsum_split : (∑' n : ℕ, g r n) =
      1 - (X : ℤ⟦X⟧) ^ (2 * r + 2) * ∑' n : ℕ, g (r + 1) n := by
    rw [tsum_eq_zero_add_succ (hdvd_g r), show g r 0 = 1 by simp [g], sub_eq_add_neg,
      ← neg_mul, const_mul_tsum _ (hdvd_g (r + 1))]
    congr 1; refine tsum_congr (α := ℤ⟦X⟧) (β := ℕ) fun n ↦ ?_; dsimp only [g]
    have hneg : (Int.negOnePow ((n + 1 : ℕ) : ℤ) : ℤ⟦X⟧) = -(Int.negOnePow (n : ℤ) : ℤ⟦X⟧) := by
      push_cast; exact units_negOnePow_succ_cast ℤ n
    rw [hneg, show (n + 1) * (n + 1 + 1) + 2 * r * (n + 1) =
        (2 * r + 2) + (n * (n + 1) + 2 * (r + 1) * n) by ring, pow_add]; ring
  have hp_rel : pProd r = (1 - (X : ℤ⟦X⟧) ^ (2 * r + 1)) * pProd (r + 1) := by
    dsimp only [pProd]; rw [tprod_odd_shift_rec r, mul_assoc]
  have hinv_rel : (1 - (X : ℤ⟦X⟧) ^ (2 * r + 1)) * Ring.inverse (pProd r) =
      Ring.inverse (pProd (r + 1)) := by
    rw [hp_rel]; exact ringInverse_mul_cancel_left_factor
      (isUnit_one_sub_X_pow (2 * r + 1) (by omega)) (isUnit_pProd (r + 1))
  dsimp only [rSeries]
  change (1 - (X : ℤ⟦X⟧) ^ (2 * r + 1)) * (Ring.inverse (pProd r) * ∑' n : ℕ, g r n) +
    (X : ℤ⟦X⟧) ^ (2 * r + 2) * (Ring.inverse (pProd (r + 1)) * ∑' n : ℕ, g (r + 1) n) =
    Ring.inverse (pProd (r + 1))
  rw [← mul_assoc, hinv_rel, hsum_split]; ring

private lemma f1_add_f2_eq_rSeries_zero : f1Series 0 + f2Series 0 = rSeries 0 := by
  let Δ : ℕ → ℤ⟦X⟧ := fun r ↦ f1Series r + f2Series r - rSeries r
  have hrec : ∀ r : ℕ,
      (1 - (X : ℤ⟦X⟧) ^ (2 * r + 1)) * Δ r = -(X : ℤ⟦X⟧) ^ (2 * r + 2) * Δ (r + 1) := by
    intro r; dsimp only [Δ]
    have h1 := f1Series_rec r; have h2 := f2Series_rec r; have h3 := rSeries_rec r
    calc (1 - (X : ℤ⟦X⟧) ^ (2 * r + 1)) * (f1Series r + f2Series r - rSeries r)
        = ((1 - (X : ℤ⟦X⟧) ^ (2 * r + 1)) * f1Series r +
            (X : ℤ⟦X⟧) ^ (2 * r + 2) * f1Series (r + 1)) +
          ((1 - (X : ℤ⟦X⟧) ^ (2 * r + 1)) * f2Series r +
            (X : ℤ⟦X⟧) ^ (2 * r + 2) * f2Series (r + 1)) -
          ((1 - (X : ℤ⟦X⟧) ^ (2 * r + 1)) * rSeries r +
            (X : ℤ⟦X⟧) ^ (2 * r + 2) * rSeries (r + 1)) -
          (X : ℤ⟦X⟧) ^ (2 * r + 2) * (f1Series (r + 1) + f2Series (r + 1) - rSeries (r + 1)) := by
            ring
      _ = -(X : ℤ⟦X⟧) ^ (2 * r + 2) * (f1Series (r + 1) + f2Series (r + 1) - rSeries (r + 1)) := by
        rw [h1, h2, h3]; ring
  have hgen : ∀ k r : ℕ, X ^ (k * (k + 1 + 2 * r)) ∣ Δ r := by
    intro k; induction k with
    | zero => intro r; simp
    | succ k ih =>
      intro r; have hu := isUnit_one_sub_X_pow (2 * r + 1) (by omega)
      have hstep : Δ r = Ring.inverse (1 - (X : ℤ⟦X⟧) ^ (2 * r + 1)) *
          (-(X : ℤ⟦X⟧) ^ (2 * r + 2) * Δ (r + 1)) := by
        refine hu.mul_left_cancel ?_
        rw [← mul_assoc, Ring.mul_inverse_cancel _ hu, one_mul, hrec r]
      rw [hstep]; refine dvd_mul_of_dvd_right ?_ _
      rw [show (k + 1) * (k + 1 + 1 + 2 * r) = (2 * r + 2) + k * (k + 1 + 2 * (r + 1)) by ring,
        pow_add, neg_mul]
      exact dvd_neg.mpr (mul_dvd_mul_left _ (ih (r + 1)))
  have hzero : Δ 0 = 0 := by
    ext d
    exact X_pow_dvd_iff.mp
      (dvd_trans (pow_dvd_pow (X : ℤ⟦X⟧) (by nlinarith : d + 1 ≤ (d + 1) * (d + 1 + 1 + 2 * 0)))
        (hgen (d + 1) 0)) d (Nat.lt_succ_self d)
  exact sub_eq_zero.mp hzero

private lemma lem1_int :
    ouSeries ℤ =
      (∑' n : ℕ, (Int.negOnePow (n + 1 : ℤ) : ℤ⟦X⟧) * (X : ℤ⟦X⟧) ^ (3 * n ^ 2 + 2 * n) *
        (1 + (X : ℤ⟦X⟧) ^ (2 * n + 1))) +
      Ring.inverse (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * n + 1)) ^ 2) *
        (∑' n : ℕ, (Int.negOnePow n : ℤ⟦X⟧) * (X : ℤ⟦X⟧) ^ (n * (n + 1))) := by
  have hf1 : f1Series 0 = ouSeries ℤ := by
    rw [ouSeries_eq_tsum ℤ]; dsimp only [f1Series, f1Term]; congr 1; funext n; simp [sq]
  have hf2 : f2Series 0 = rfSeries 0 := by
    dsimp only [f2Series, f2Term, rfSeries, rfTerm]; congr 1; funext k; simp
  have hr0 : rSeries 0 =
      Ring.inverse (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * n + 1)) ^ 2) * falSeries ℤ := by
    dsimp only [rSeries, pProd, falSeries, falTerm]
    have hodd : ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ (1 - (X : ℤ⟦X⟧) ^ (2 * i + 1)) - 1 := fun d ↦
      ⟨d + 1, fun i hi ↦ by
        rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) (by omega))⟩
    have hp : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * 0 + 2 * n + 1))) *
        (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * n + 1))) =
        ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * n + 1)) ^ 2 := by
      simp_rw [mul_zero, zero_add, sq]; exact tprod_mul_tprod hodd hodd
    rw [hp]; congr 2; funext n; simp
  have hmain := f1_add_f2_eq_rSeries_zero
  rw [hf1, hf2, rfSeries_zero_eq_neg_s1Series, hr0, ← sub_eq_add_neg] at hmain
  exact (sub_eq_iff_eq_add.mp hmain).trans (add_comm _ _)

end LemmaOne

/-- **Lemma 1** (`\label{lem1}`, Bringmann–Lovejoy \cite[(4.1)]{BL}): mixed false theta
representation of the generating function of `ou(n)` over any Hausdorff topological commutative
ring `R`:
$$\sum_{n \ge 0} \mathrm{ou}(n) q^n = \sum_{n \ge 0} (-1)^{n+1} q^{3n^2 + 2n}(1 + q^{2n+1})
  + \frac{1}{(q; q^2)_\infty^2} \sum_{n \ge 0} (-1)^n q^{n(n+1)}.$$ -/
theorem lem1 (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    ouSeries R =
      (∑' n : ℕ, (Int.negOnePow (n + 1 : ℤ) : R⟦X⟧) * (X : R⟦X⟧) ^ (3 * n ^ 2 + 2 * n) *
        (1 + (X : R⟦X⟧) ^ (2 * n + 1))) +
      Ring.inverse (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1)) ^ 2) *
        (∑' n : ℕ, (Int.negOnePow n : R⟦X⟧) * (X : R⟦X⟧) ^ (n * (n + 1))) := by
  have hmap := congrArg (map (Int.castRingHom R)) lem1_int
  change map (Int.castRingHom R) (ouSeries ℤ) =
    map (Int.castRingHom R) (s1Series ℤ +
      Ring.inverse (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * n + 1)) ^ 2) * falSeries ℤ) at hmap
  have hou_map : map (Int.castRingHom R) (ouSeries ℤ) = ouSeries R := by
    ext d; simp [coeff_ouSeries]
  rw [inv_tprod_one_sub_odd_sq_eq ℤ] at hmap
  rw [hou_map, map_add, map_mul, map_mul, map_pow, map_expand, map_pentagonalSeries,
    map_ringInverse_of_isUnit _ ((isUnit_pentagonalSeries ℤ).pow 2),
    map_pow, map_pentagonalSeries, map_s1Series R, map_falSeries R,
    ← inv_tprod_one_sub_odd_sq_eq R] at hmap
  exact hmap

end Papers.arxiv_2610_20135
