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

public import Papers.arxiv_2610_20135.Defs
public import Papers.arxiv_2610_20135.MixedFalseTheta

import PaperLib.NumberTheory.QSeries.TwoDissection
import Papers.arxiv_2610_20135.GeneratingFunctions
import Papers.arxiv_2610_20135.QuadraticPrelims

/-!
# Modulo $2$ and $4$ Congruences for Odd Unimodal Sequences

Formalization of the complete parity and modulo-$4$ congruence classification of Section 3
(`\label{thm1}`) of `UnimodalcongruenceBL.tex` (`arXiv:2610.20135`):

* `thm1_i`: `Odd (ou n) ↔ ∃ m : ℤ, 3 * (n : ℤ) + 1 = 4 * m ^ 2` for `n ≥ 1`.
* `thm1_ii`: `4 ∣ ou n ↔ ¬ IsSquare (3 * n + 1)` for odd `n ≥ 1`.
* `thm1_iii`: `4 ∣ ou n` for even `n ≥ 1` whenever `3 * (n : ℤ) + 1 ≠ m₁ ^ 2 + 3 * m₂ ^ 2` for all
  `m₁, m₂ : ℤ`.
* `thm1`: combined statement of parts (i)–(iii).

## Main declarations

* `thm1_i`, `thm1_ii`, `thm1_iii`, `thm1`: modulo $2$ and modulo $4$ congruences for `ou`.

## Source correspondence

Section 3 (`\label{thm1}`, `\eqref{eqn2}`–`\eqref{eqn9}`) of
`UnimodalcongruenceBL.tex` (`arXiv:2610.20135`).
-/

public section

namespace Papers.arxiv_2610_20135

open PowerSeries QAnalogue
open scoped PowerSeries.WithPiTopology

/-! ### Part 1: Parity Characterization of `ou(n)` (`\label{thm1}` (i)) -/

section TheoremOne

private lemma natAbs_negOnePow (k : ℤ) : ((Int.negOnePow k : ℤ)).natAbs = 1 := by
  rcases Int.even_or_odd k with hk | hk
  · simp only [Int.negOnePow_even _ hk, Units.val_one, Int.natAbs_one]
  · simp only [Int.negOnePow_odd _ hk, Units.val_neg, Units.val_one, Int.natAbs_neg,
      Int.natAbs_one]

private lemma zmod2_negOnePow (k : ℤ) : (Int.negOnePow k : (ZMod 2)⟦X⟧) = 1 := by
  rw [units_negOnePow_cast_eq_C]
  rcases Int.even_or_odd k with hk | hk
  · simp only [Int.negOnePow_even _ hk, Units.val_one, Int.cast_one, map_one]
  · simp only [Int.negOnePow_odd _ hk, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    have hneg : (-1 : ZMod 2) = 1 := by decide
    rw [hneg, map_one]

private lemma negOnePow_zmod4_add_self (k : ℤ) :
    (Int.negOnePow k : ZMod 4) + (Int.negOnePow k : ZMod 4) = 2 := by
  rcases Int.even_or_odd k with hk | hk
  · simp only [Int.negOnePow_even _ hk, Units.val_one, Int.cast_one]; decide
  · simp only [Int.negOnePow_odd _ hk, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    decide

private lemma modEq_sum {ι : Type*} (s : Finset ι) {f g : ι → ℤ} {m : ℤ}
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD m]) : ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [ZMOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma natAbs_le_pentagonal (m : ℤ) : m.natAbs ≤ pentagonal m := by
  have h2 : 2 * (pentagonal m : ℤ) = m * (3 * m - 1) := two_mul_natCast_pentagonal m
  cases m with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast] at h2 ⊢
    rcases n with _ | _ | r
    · simp
    · simp [pentagonal_def]
    · by_contra hlt; push Not at hlt; zify at hlt; push_cast at h2 hlt; nlinarith
  | negSucc n =>
    simp only [Int.natAbs_negSucc]
    rcases n with _ | r
    · simp [pentagonal_def]
    · by_contra hlt; push Not at hlt; zify at hlt
      simp only [Int.negSucc_eq] at h2 hlt; push_cast at h2 hlt; nlinarith

private lemma not_dvd_three_of_sq_mod_three_eq_one {r : ℕ} (hmod : (r * r) % 3 = 1) :
    r % 3 ≠ 0 := by
  intro h0; have hr : r = 3 * (r / 3) := by omega
  have hsq : r * r = 3 * (3 * (r / 3) * (r / 3)) := by
    calc r * r = (3 * (r / 3)) * (3 * (r / 3)) := by rw [← hr]
      _ = 3 * (3 * (r / 3) * (r / 3)) := by ring
  omega

private lemma coprime_six_of_six_mul_sub_one (m : ℤ) : Nat.Coprime (6 * m - 1).natAbs 6 := by
  rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne1
  obtain ⟨p, hp_prime, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
  have hpv : p ∣ (6 * m - 1).natAbs := dvd_trans hpdvd (Nat.gcd_dvd_left _ _)
  have hp6 : p ∣ 6 := dvd_trans hpdvd (Nat.gcd_dvd_right _ _)
  have hp_le : p ≤ 6 := Nat.le_of_dvd (by decide) hp6
  have hpz : (p : ℤ) ∣ 6 * m - 1 := Int.ofNat_dvd_left.mpr hpv
  interval_cases p
  · exact absurd hp_prime (by decide)
  · exact absurd hp_prime (by decide)
  · obtain ⟨t, ht⟩ := hpz; omega
  · obtain ⟨t, ht⟩ := hpz; omega
  · exact absurd hp_prime (by decide)
  · obtain ⟨t, ht⟩ := hpz; omega
  · exact absurd hp_prime (by decide)

private lemma mod_six_of_coprime_six {v : ℕ} (hv : Nat.Coprime v 6) : v % 6 = 1 ∨ v % 6 = 5 := by
  have hv2 : v % 2 ≠ 0 := fun h ↦ by
    have hd : 2 ∣ Nat.gcd v 6 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) (by decide)
    rw [Nat.coprime_iff_gcd_eq_one.mp hv] at hd; omega
  have hv3 : v % 3 ≠ 0 := fun h ↦ by
    have hd : 3 ∣ Nat.gcd v 6 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) (by decide)
    rw [Nat.coprime_iff_gcd_eq_one.mp hv] at hd; omega
  omega

private noncomputable def s1Coeff (N : ℕ) : ℤ := coeff N (s1Series ℤ)

private lemma coeff_s1Term_int (N n : ℕ) :
    coeff N (s1Term ℤ n) = (Int.negOnePow (n + 1 : ℤ) : ℤ) *
      ((if N = 3 * n ^ 2 + 2 * n then 1 else 0) +
       (if N = 3 * n ^ 2 + 4 * n + 1 then 1 else 0)) := by
  rw [s1Term_def]
  have h1 : (X : ℤ⟦X⟧) ^ (3 * n ^ 2 + 2 * n) * (1 + (X : ℤ⟦X⟧) ^ (2 * n + 1)) =
      (X : ℤ⟦X⟧) ^ (3 * n ^ 2 + 2 * n) + (X : ℤ⟦X⟧) ^ (3 * n ^ 2 + 4 * n + 1) := by
    rw [mul_add, mul_one, ← pow_add]; congr 2; omega
  rw [mul_assoc, h1, units_negOnePow_cast_eq_C, coeff_C_mul, map_add, coeff_X_pow, coeff_X_pow]; rfl

private lemma s1Coeff_eq_sum (N : ℕ) :
    s1Coeff N = ∑ n ∈ Finset.range (N + 1), coeff N (s1Term ℤ n) := by
  have hZ := hasSum_of_X_pow_dvd (dvd_s1Term ℤ)
  rw [s1Coeff, s1Series_def, hZ.tsum_eq, coeff_mk]
  have hzero : ∀ n : ℕ, N + 1 ≤ n → coeff N (s1Term ℤ n) = 0 := fun n hn ↦ by
    rw [coeff_s1Term_int]; simp [show N ≠ 3 * n ^ 2 + 2 * n by nlinarith,
      show N ≠ 3 * n ^ 2 + 4 * n + 1 by nlinarith]
  have hsub1 : ∑ n ∈ Finset.range (Classical.choose (dvd_s1Term ℤ N)), coeff N (s1Term ℤ n) =
      ∑ n ∈ Finset.range (max (Classical.choose (dvd_s1Term ℤ N)) (N + 1)),
        coeff N (s1Term ℤ n) :=
    Finset.sum_subset (Finset.range_mono (le_max_left _ (N + 1))) fun n _ hn ↦
      X_pow_dvd_iff.mp (Classical.choose_spec (dvd_s1Term ℤ N) n
        (Nat.le_of_not_lt (Finset.mem_range.not.mp hn))) N (Nat.lt_succ_self N)
  exact hsub1.trans
    (Finset.sum_subset (Finset.range_mono (le_max_right _ (N + 1))) fun n _ hn ↦
      hzero n (Nat.le_of_not_lt (Finset.mem_range.not.mp hn))).symm

private lemma s1Coeff_eq_zero_of_not_isSquare {N : ℕ} (hnsq : ¬ IsSquare (3 * N + 1)) :
    s1Coeff N = 0 := by
  rw [s1Coeff_eq_sum]; refine Finset.sum_eq_zero fun n _ ↦ ?_
  rw [coeff_s1Term_int]
  simp [show N ≠ 3 * n ^ 2 + 2 * n from fun h ↦ hnsq ⟨3 * n + 1, by linarith⟩,
    show N ≠ 3 * n ^ 2 + 4 * n + 1 from fun h ↦ hnsq ⟨3 * n + 2, by linarith⟩]

private lemma odd_s1Coeff_natAbs_iff (N : ℕ) : Odd (s1Coeff N).natAbs ↔ IsSquare (3 * N + 1) := by
  refine ⟨fun hodd ↦ ?_, fun hsq ↦ ?_⟩
  · by_contra hnsq; rw [s1Coeff_eq_zero_of_not_isSquare hnsq] at hodd; simp at hodd
  · obtain ⟨r, hr⟩ := hsq
    have hr3 := not_dvd_three_of_sq_mod_three_eq_one (by rw [← hr]; omega)
    rcases (by omega : r % 3 = 1 ∨ r % 3 = 2) with hmod1 | hmod2
    · set n₀ : ℕ := r / 3
      have hN_eq : N = 3 * n₀ ^ 2 + 2 * n₀ := by
        have : 3 * N + 1 = (3 * n₀ + 1) * (3 * n₀ + 1) := by rw [hr, show r = 3 * n₀ + 1 by omega]
        nlinarith
      rw [s1Coeff_eq_sum, Finset.sum_eq_single n₀]
      · rw [coeff_s1Term_int, ite_eq_left_iff.mpr (fun h ↦ absurd hN_eq h),
          ite_eq_right_iff.mpr (fun h ↦ by
            have : 3 * n₀ + 1 = 3 * n₀ + 2 := Nat.mul_self_inj.mp (by linarith); omega),
          add_zero, mul_one, natAbs_negOnePow]; exact odd_one
      · intro n _ hne; rw [coeff_s1Term_int]
        simp [show N ≠ 3 * n ^ 2 + 2 * n from fun h ↦ hne (by nlinarith [hN_eq.symm.trans h]),
          show N ≠ 3 * n ^ 2 + 4 * n + 1 from fun h ↦ by
            have : 3 * n₀ + 1 = 3 * n + 2 := Nat.mul_self_inj.mp (by linarith); omega]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by nlinarith)) hnot
    · set n₀ : ℕ := r / 3
      have hN_eq : N = 3 * n₀ ^ 2 + 4 * n₀ + 1 := by
        have : 3 * N + 1 = (3 * n₀ + 2) * (3 * n₀ + 2) := by rw [hr, show r = 3 * n₀ + 2 by omega]
        nlinarith
      rw [s1Coeff_eq_sum, Finset.sum_eq_single n₀]
      · rw [coeff_s1Term_int,
          ite_eq_right_iff.mpr (fun h ↦ by
            have : 3 * n₀ + 2 = 3 * n₀ + 1 := Nat.mul_self_inj.mp (by linarith); omega),
          ite_eq_left_iff.mpr (fun h ↦ absurd hN_eq h), zero_add, mul_one, natAbs_negOnePow]
        exact odd_one
      · intro n _ hne; rw [coeff_s1Term_int]
        simp [show N ≠ 3 * n ^ 2 + 2 * n from fun h ↦ by
            have : 3 * n₀ + 2 = 3 * n + 1 := Nat.mul_self_inj.mp (by linarith); omega,
          show N ≠ 3 * n ^ 2 + 4 * n + 1 from fun h ↦ hne (by nlinarith [hN_eq.symm.trans h])]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by nlinarith)) hnot

end TheoremOne

/-- **Theorem 1 (i)** (`\label{thm1}`): for `n ≥ 1`, `ou(n)` is odd if and only if
`3n + 1 = 4m^2` for some `m ∈ ℤ`. -/
theorem thm1_i {n : ℕ} (hn : 1 ≤ n) :
    Odd (ou n) ↔ ∃ m : ℤ, 3 * (n : ℤ) + 1 = 4 * m ^ 2 := by
  let _ : TopologicalSpace (ZMod 2) := ⊥; have : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  have h2 := lem1 (ZMod 2)
  simp_rw [← s1Term_def, ← falTerm_def] at h2; rw [← s1Series_def, ← falSeries_def] at h2
  have hinv2 : Ring.inverse (∏' k : ℕ, (1 - (X : (ZMod 2)⟦X⟧) ^ (2 * k + 1)) ^ 2) =
      expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2)) := by
    have hexp1 : expand 1 (by decide : 1 ≠ 0) (pentagonalSeries (ZMod 2)) =
        pentagonalSeries (ZMod 2) := by rw [expand_one, AlgHom.id_apply]
    have hsq2 : expand 1 (by decide : 1 ≠ 0) (pentagonalSeries (ZMod 2)) ^ 2 =
        expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2)) := by
      simpa using expand_pentagonalSeries_sq_zmod2 (by decide : 1 ≠ 0) 1
    rw [inv_tprod_one_sub_odd_sq_eq (ZMod 2), ← hexp1, hsq2, hexp1, sq, mul_assoc,
      Ring.mul_inverse_cancel _ (isUnit_expand_pentagonalSeries (ZMod 2) (NeZero.ne 2)), mul_one]
  have hfal2 : falSeries (ZMod 2) = expand 2 (NeZero.ne 2) (ramanujanPsi (ZMod 2)) := by
    have hsum2 := hasSum_expand (hasSum_ramanujanPsi (R := ZMod 2)) 2 (NeZero.ne 2)
    have hterm : (fun m : ℕ ↦ expand 2 (NeZero.ne 2) ((X : (ZMod 2)⟦X⟧) ^ (m * (m + 1) / 2))) =
        falTerm (ZMod 2) := by
      funext m; rw [map_pow, expand_X, ← pow_mul,
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self m)),
        falTerm_def, zmod2_negOnePow, one_mul]
    rw [hterm] at hsum2; rw [falSeries_def]; exact hsum2.tsum_eq
  have hprod2 : expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2)) * falSeries (ZMod 2) =
      expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 2)) := by
    have hsq4 : expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 2)) ^ 2 =
        expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 2)) := by
      simpa using expand_pentagonalSeries_sq_zmod2 (NeZero.ne 4) 1
    rw [hfal2, ← map_mul, pentagonalSeries_mul_ramanujanPsi, map_pow,
      ← expand_mul 2 (NeZero.ne 2) 2 (NeZero.ne 2), hsq4]
  have hcoeff8 : coeff n (expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 2))) =
      if IsSquare (3 * n + 1) ∧ Odd (3 * n + 1) then 1 else 0 := by
    have hexp8 : expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 2)) =
        ∑' k : ℤ, (X : (ZMod 2)⟦X⟧) ^ (8 * pentagonal k) := by
      rw [lem2_euler_pentagonal (ZMod 2),
        expand_tsum (WithPiTopology.hasSum_pentagonalSeries (ZMod 2)).summable 8 (NeZero.ne 8)]
      congr 1; funext k; rw [zmod2_negOnePow, one_mul, map_pow, expand_X, ← pow_mul]
    have hdvd : ∀ d : ℕ, ∃ B : ℕ, ∀ k : ℤ, B ≤ k.natAbs →
        X ^ (d + 1) ∣ (X : (ZMod 2)⟦X⟧) ^ (8 * pentagonal k) := fun d ↦
      ⟨d + 1, fun k hk ↦ pow_dvd_pow (X : (ZMod 2)⟦X⟧) (by have := natAbs_le_pentagonal k; omega)⟩
    let M : ℕ := max (Classical.choose (hdvd n)) n
    rw [hexp8, coeff_tsum_int_eq_sum_Icc hdvd n M
      (fun k hk ↦ X_pow_dvd_iff.mp (Classical.choose_spec (hdvd n) k (by omega))
        n (Nat.lt_succ_self n))]
    simp_rw [coeff_X_pow]
    have hrel : ∀ k : ℤ, n = 8 * pentagonal k ↔ 3 * (n : ℤ) + 1 = (6 * k - 1) ^ 2 := fun k ↦ by
      have h2m : 2 * (pentagonal k : ℤ) = k * (3 * k - 1) := two_mul_natCast_pentagonal k
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hNz : (n : ℤ) = 8 * (pentagonal k : ℤ) := by exact_mod_cast h
        calc 3 * (n : ℤ) + 1 = 12 * (2 * (pentagonal k : ℤ)) + 1 := by linarith
          _ = 12 * (k * (3 * k - 1)) + 1 := by rw [h2m]
          _ = (6 * k - 1) ^ 2 := by ring
      · have h12 : 3 * (n : ℤ) + 1 = 12 * (2 * (pentagonal k : ℤ)) + 1 := by
          rw [h, h2m]; ring
        omega
    by_cases hcond : IsSquare (3 * n + 1) ∧ Odd (3 * n + 1)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
      obtain ⟨⟨r, hr⟩, hodd3⟩ := hcond
      have hrodd : Odd r := by
        by_contra hev; rw [Nat.not_odd_iff_even] at hev; obtain ⟨t, rfl⟩ := hev
        have hsqt : (t + t) ^ 2 = 4 * t ^ 2 := by ring
        rw [← sq, hsqt] at hr; obtain ⟨s, hs⟩ := hodd3; omega
      have hr3 := not_dvd_three_of_sq_mod_three_eq_one (by rw [← hr]; omega)
      have hr2 : r % 2 = 1 := Nat.odd_iff.mp hrodd
      obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℤ, 3 * (n : ℤ) + 1 = (6 * k₀ - 1) ^ 2 := by
        have hNz : 3 * (n : ℤ) + 1 = (r : ℤ) * (r : ℤ) := by exact_mod_cast hr
        rcases (by omega : r % 6 = 1 ∨ r % 6 = 5) with h1 | h5
        · refine ⟨-((r / 6 : ℕ) : ℤ), ?_⟩
          have hr_eq : (r : ℤ) = 6 * ((r / 6 : ℕ) : ℤ) + 1 := by omega
          rw [hNz, hr_eq]; ring
        · refine ⟨((r / 6 : ℕ) : ℤ) + 1, ?_⟩
          have hr_eq : (r : ℤ) = 6 * ((r / 6 : ℕ) : ℤ) + 5 := by omega
          rw [hNz, hr_eq]; ring
      have hk₀_mem : k₀ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
        rw [Finset.mem_Icc]; have hN_eq : n = 8 * pentagonal k₀ := (hrel k₀).mpr hk₀
        have hle : k₀.natAbs ≤ M := le_trans (natAbs_le_pentagonal k₀) (by omega)
        rcases Int.natAbs_eq k₀ with h | h <;> constructor <;> omega
      rw [Finset.sum_eq_single k₀]
      · exact ite_eq_left_iff.mpr fun h ↦ absurd ((hrel k₀).mpr hk₀) h
      · intro k _ hne; refine ite_eq_right_iff.mpr fun h ↦ absurd ?_ hne
        have hk_sq : (6 * k - 1) ^ 2 = (6 * k₀ - 1) ^ 2 := ((hrel k).mp h).symm.trans hk₀
        rcases mul_eq_zero.mp (by linarith : ((6 * k - 1) - (6 * k₀ - 1)) *
          ((6 * k - 1) + (6 * k₀ - 1)) = 0) with h1 | h2 <;> omega
      · intro hnot; exact absurd hk₀_mem hnot
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
      refine Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd ?_ hcond
      have hk := (hrel k).mp h
      refine ⟨⟨(6 * k - 1).natAbs, by zify; rw [← sq, sq_abs]; exact hk⟩, ?_⟩
      rw [← Int.odd_natCast]; push_cast; rw [hk]; exact ⟨18 * k ^ 2 - 6 * k, by ring⟩
  rw [hinv2, hprod2] at h2
  have hc := congrArg (coeff n) h2
  rw [coeff_ouSeries, map_add, ← map_s1Series (ZMod 2), coeff_map, Int.coe_castRingHom,
    hcoeff8] at hc
  change (ou n : ZMod 2) = (s1Coeff n : ZMod 2) +
    (if IsSquare (3 * n + 1) ∧ Odd (3 * n + 1) then 1 else 0) at hc
  have hmod2 : (ou n : ZMod 2) = 1 ↔ Odd (ou n) := by
    rcases Nat.even_or_odd (ou n) with ⟨t, ht⟩ | ⟨t, ht⟩
    · rw [ht]; push_cast
      rw [show ((t : ZMod 2) + (t : ZMod 2)) = 0 by
        rw [← two_mul]; exact mul_eq_zero_of_left (by decide) _]
      exact ⟨fun h ↦ absurd h (by decide), fun ⟨s, hs⟩ ↦ by omega⟩
    · rw [ht]; push_cast
      rw [show ((2 : ZMod 2) * (t : ZMod 2)) = 0 from mul_eq_zero_of_left (by decide) _, zero_add]
      exact ⟨fun _ ↦ ⟨t, rfl⟩, fun _ ↦ rfl⟩
  rw [← hmod2, hc]
  by_cases hsq : IsSquare (3 * n + 1)
  · have hs1_odd : Odd (s1Coeff n).natAbs := (odd_s1Coeff_natAbs_iff n).mpr hsq
    have hs1_z2 : (s1Coeff n : ZMod 2) = 1 := by
      rcases Int.even_or_odd (s1Coeff n) with ⟨t, ht⟩ | ⟨t, ht⟩
      · exfalso; rw [ht] at hs1_odd; obtain ⟨s, hs⟩ := hs1_odd; omega
      · rw [ht]; push_cast
        rw [show ((2 : ZMod 2) * (t : ZMod 2)) = 0 from mul_eq_zero_of_left (by decide) _, zero_add]
    rw [hs1_z2]
    by_cases hodd3 : Odd (3 * n + 1)
    · simp only [hsq, hodd3, and_self, ↓reduceIte]; rw [show (1 : ZMod 2) + 1 = 0 by decide]
      refine ⟨fun h ↦ absurd h (by decide), fun ⟨m, hm⟩ ↦ ?_⟩
      obtain ⟨s, hs⟩ := hodd3
      have : 3 * (n : ℤ) + 1 = 2 * (s : ℤ) + 1 := by exact_mod_cast hs
      omega
    · simp only [hsq, hodd3, and_false, ↓reduceIte, add_zero]
      refine ⟨fun _ ↦ ⟨(Nat.sqrt (3 * n + 1) / 2 : ℕ), ?_⟩, fun _ ↦ trivial⟩
      rw [Nat.not_odd_iff_even] at hodd3; obtain ⟨r, hr⟩ := hsq
      have hrev : Even r := by
        by_contra hrodd; rw [Nat.not_even_iff_odd] at hrodd
        obtain ⟨t, rfl⟩ := hrodd; obtain ⟨s, hs⟩ := hodd3
        have hsqt : (2 * t + 1) * (2 * t + 1) = 4 * (t ^ 2 + t) + 1 := by ring
        rw [hsqt] at hr; omega
      obtain ⟨m, rfl⟩ := hrev
      rw [show Nat.sqrt (3 * n + 1) = m + m by rw [hr]; exact Nat.sqrt_eq (m + m),
        show (m + m) / 2 = m by omega]
      have : 3 * (n : ℤ) + 1 = ((m + m : ℕ) : ℤ) * ((m + m : ℕ) : ℤ) := by exact_mod_cast hr
      push_cast at this; linarith
  · have hs1_0 : s1Coeff n = 0 := s1Coeff_eq_zero_of_not_isSquare hsq
    simp only [hs1_0, Int.cast_zero, hsq, false_and, ↓reduceIte, add_zero]
    refine ⟨fun h ↦ absurd h (by decide), fun ⟨m, hm⟩ ↦ absurd ?_ hsq⟩
    exact ⟨(2 * m).natAbs, by zify; rw [← sq, sq_abs]; linarith⟩

/-! ### Part 2: Modulo-$4$ Congruences for `ou(n)` (`\label{thm1}` (ii)–(iii)) -/

section TheoremOneModFour

private noncomputable def s3Series : ℤ⟦X⟧ :=
  expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) * falSeries ℤ

private noncomputable def s3Coeff (k : ℕ) : ℤ := coeff k s3Series

private lemma map_s3Series (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    map (Int.castRingHom R) s3Series =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) * falSeries R := by
  rw [s3Series, map_mul, map_expand, map_pentagonalSeries, map_falSeries R]

private lemma sum_Icc_neg_to_pos {M : Type*} [AddCommMonoid M] (N : ℕ) (g : ℤ → M) :
    (∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g m) =
      g 0 + ∑ j ∈ Finset.Icc 1 N, (g (j : ℤ) + g (-(j : ℤ))) := by
  have hsplit1 : Finset.Icc (-(N : ℤ)) (N : ℤ) =
      insert 0 (Finset.Icc (-(N : ℤ)) (-1) ∪ Finset.Icc 1 (N : ℤ)) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]; omega
  have hdisj1 : (0 : ℤ) ∉ Finset.Icc (-(N : ℤ)) (-1) ∪ Finset.Icc 1 (N : ℤ) := by
    simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj2 : Disjoint (Finset.Icc (-(N : ℤ)) (-1)) (Finset.Icc 1 (N : ℤ)) := by
    rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  have hneg_bij : (∑ m ∈ Finset.Icc (-(N : ℤ)) (-1), g m) =
      ∑ j ∈ Finset.Icc 1 N, g (-(j : ℤ)) := by
    refine Finset.sum_nbij' (fun m ↦ m.natAbs) (fun j ↦ -(j : ℤ))
      (fun m hm ↦ by simp only [Finset.mem_Icc] at hm ⊢; omega)
      (fun j hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega)
      (fun m hm ↦ by simp only [Finset.mem_Icc] at hm ⊢; omega)
      (fun j hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega)
      (fun m hm ↦ by simp only [Finset.mem_Icc] at hm; exact congrArg g (by omega))
  have hpos_bij : (∑ m ∈ Finset.Icc 1 (N : ℤ), g m) = ∑ j ∈ Finset.Icc 1 N, g (j : ℤ) := by
    refine Finset.sum_nbij' (fun m ↦ m.natAbs) (fun j ↦ (j : ℤ))
      (fun m hm ↦ by simp only [Finset.mem_Icc] at hm ⊢; omega)
      (fun j hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega)
      (fun m hm ↦ by simp only [Finset.mem_Icc] at hm ⊢; omega)
      (fun j hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega)
      (fun m hm ↦ by simp only [Finset.mem_Icc] at hm; exact congrArg g (by omega))
  rw [hsplit1, Finset.sum_insert hdisj1, Finset.sum_union hdisj2, hneg_bij, hpos_bij,
    ← Finset.sum_add_distrib]; simp_rw [add_comm (g (-_)) (g _)]

private lemma ou_modEq_four (N : ℕ) :
    (ou N : ℤ) ≡ s1Coeff N + s3Coeff N +
      2 * ∑ j ∈ Finset.Icc 1 N, (if j ^ 2 ≤ N then s3Coeff (N - j ^ 2) else 0) [ZMOD 4] := by
  let _ : TopologicalSpace (ZMod 4) := ⊥; have : DiscreteTopology (ZMod 4) := ⟨rfl⟩
  have h4 := lem1 (ZMod 4)
  simp_rw [← s1Term_def, ← falTerm_def] at h4; rw [← s1Series_def, ← falSeries_def] at h4
  have hinv4 : Ring.inverse (∏' k : ℕ, (1 - (X : (ZMod 4)⟦X⟧) ^ (2 * k + 1)) ^ 2) =
      pentagonalSeries (ZMod 4) ^ 2 := by
    have hpow4 : pentagonalSeries (ZMod 4) ^ 4 =
        expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) ^ 2 := by
      simpa [expand_one] using expand_pentagonalSeries_pow_four_zmod4 (by decide : 1 ≠ 0) 1
    rw [inv_tprod_one_sub_odd_sq_eq (ZMod 4), ← hpow4,
      show pentagonalSeries (ZMod 4) ^ 4 =
        pentagonalSeries (ZMod 4) ^ 2 * pentagonalSeries (ZMod 4) ^ 2 by ring,
      mul_assoc, Ring.mul_inverse_cancel _ ((isUnit_pentagonalSeries (ZMod 4)).pow 2), mul_one]
  have hgauss4 : pentagonalSeries (ZMod 4) ^ 2 =
      (∑' m : ℤ, (Int.negOnePow m : (ZMod 4)⟦X⟧) * (X : (ZMod 4)⟦X⟧) ^ (m.natAbs ^ 2)) *
        expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) := by
    rw [lem2_gauss_phi_neg (ZMod 4), mul_assoc,
      Ring.inverse_mul_cancel _ (isUnit_expand_pentagonalSeries (ZMod 4) (NeZero.ne 2)), mul_one]
  rw [hinv4, hgauss4, mul_assoc, ← map_s3Series (ZMod 4)] at h4
  have hc := congrArg (coeff N) h4
  rw [coeff_ouSeries, map_add, ← map_s1Series (ZMod 4), coeff_map, Int.coe_castRingHom] at hc
  let phiTerm : ℤ → (ZMod 4)⟦X⟧ := fun m ↦
    (Int.negOnePow m : (ZMod 4)⟦X⟧) * (X : (ZMod 4)⟦X⟧) ^ (m.natAbs ^ 2)
  have hdvd_phi : ∀ d : ℕ, ∃ B : ℕ, ∀ m : ℤ, B ≤ m.natAbs → X ^ (d + 1) ∣ phiTerm m := fun d ↦
    ⟨d + 1, fun m hm ↦ dvd_mul_of_dvd_right (pow_dvd_pow (X : (ZMod 4)⟦X⟧) (by nlinarith)) _⟩
  have htrunc : (∑' m : ℤ, phiTerm m) =
      (∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), phiTerm m) +
        ((∑' m : ℤ, phiTerm m) - ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), phiTerm m) := by ring
  have hrem_dvd : X ^ (N + 1) ∣
      (∑' m : ℤ, phiTerm m) - ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), phiTerm m := by
    rw [X_pow_dvd_iff]; intro d hd; rw [map_sub, sub_eq_zero, map_sum]
    exact coeff_tsum_int_eq_sum_Icc hdvd_phi d N fun m hm ↦ by
      dsimp only [phiTerm]; have h2 : m.natAbs ≤ m.natAbs ^ 2 := Nat.le_self_pow (by decide) _
      rw [units_negOnePow_cast_eq_C, coeff_C_mul, coeff_X_pow,
        ite_eq_right_iff.mpr (by omega), mul_zero]
  have hcoeff_phi :
      coeff N ((∑' m : ℤ, phiTerm m) * map (Int.castRingHom (ZMod 4)) s3Series) =
      coeff N ((∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), phiTerm m) *
        map (Int.castRingHom (ZMod 4)) s3Series) := by
    conv_lhs => rw [htrunc, add_mul, map_add]
    rw [X_pow_dvd_iff.mp (dvd_mul_of_dvd_left hrem_dvd _) N (Nat.lt_succ_self N), add_zero]
  rw [hcoeff_phi, Finset.sum_mul, map_sum] at hc
  have hterm_m : ∀ m : ℤ,
      coeff N (phiTerm m * map (Int.castRingHom (ZMod 4)) s3Series) =
        (Int.negOnePow m : ZMod 4) *
          (if m.natAbs ^ 2 ≤ N then (s3Coeff (N - m.natAbs ^ 2) : ZMod 4) else 0) := fun m ↦ by
    dsimp only [phiTerm]; rw [mul_assoc, units_negOnePow_cast_eq_C, coeff_C_mul, coeff_X_pow_mul']
    split_ifs <;> simp [coeff_map, s3Coeff]
  simp_rw [hterm_m, sum_Icc_neg_to_pos] at hc
  simp only [Int.natAbs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_le, ↓reduceIte, tsub_zero, Int.negOnePow_zero, Units.val_one, Int.cast_one, one_mul,
    Int.natAbs_natCast, Int.natAbs_neg, Int.negOnePow_neg] at hc
  have hpair_z4 : ∀ j : ℕ,
      (Int.negOnePow (j : ℤ) : ZMod 4) *
          (if j ^ 2 ≤ N then (s3Coeff (N - j ^ 2) : ZMod 4) else 0) +
        (Int.negOnePow (j : ℤ) : ZMod 4) *
          (if j ^ 2 ≤ N then (s3Coeff (N - j ^ 2) : ZMod 4) else 0) =
      (2 : ZMod 4) * (if j ^ 2 ≤ N then (s3Coeff (N - j ^ 2) : ZMod 4) else 0) := fun j ↦ by
    rw [← add_mul, negOnePow_zmod4_add_self]
  simp_rw [hpair_z4] at hc
  change (ou N : ℤ) ≡ s1Coeff N + s3Coeff N +
    2 * ∑ j ∈ Finset.Icc 1 N, (if j ^ 2 ≤ N then s3Coeff (N - j ^ 2) else 0) [ZMOD ((4 : ℕ) : ℤ)]
  rw [← ZMod.intCast_eq_intCast_iff]; push_cast; rw [hc, add_assoc]
  congr 1; congr 1; rw [Finset.mul_sum]

private lemma s3Coeff_eq_zero_of_odd {k : ℕ} (hk : Odd k) : s3Coeff k = 0 := by
  rw [s3Coeff, s3Series, coeff_mul]; refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hp' := Finset.mem_antidiagonal.mp hp
  rcases Nat.even_or_odd p.1 with hp1 | hp1
  · have hp2 : Odd p.2 := by obtain ⟨a, ha⟩ := hp1; obtain ⟨b, hb⟩ := hk; exact ⟨b - a, by omega⟩
    rw [falSeries_def, (hasSum_of_X_pow_dvd (dvd_falTerm ℤ)).tsum_eq, coeff_mk]
    have h0 : ∑ n ∈ Finset.range (Classical.choose (dvd_falTerm ℤ p.2)),
        coeff p.2 (falTerm ℤ n) = 0 := by
      refine Finset.sum_eq_zero fun n _ ↦ ?_; rw [falTerm_def]
      rw [units_negOnePow_cast_eq_C, coeff_C_mul, coeff_X_pow,
        ite_eq_right_iff.mpr (fun h ↦ by
          have hev := Nat.even_mul_succ_self n
          rw [← h] at hev; obtain ⟨a, ha⟩ := hev; obtain ⟨b, hb⟩ := hp2; omega), mul_zero]
    rw [h0, mul_zero]
  · have hndvd : ¬ 2 ∣ p.1 := fun h2 ↦ by obtain ⟨t, ht⟩ := h2; obtain ⟨s, hs⟩ := hp1; omega
    rw [coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ hndvd, zero_mul]

private def X2Finset (k : ℕ) : Finset (ℕ × ℤ) :=
  (Finset.Icc 0 k ×ˢ Finset.Icc (-(k : ℤ)) (k : ℤ)).filter fun p ↦
    (p.1 : ℤ) * ((p.1 : ℤ) + 1) + p.2 * (3 * p.2 - 1) = (k : ℤ)

private def X3Finset (K : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 K ×ˢ Finset.Icc 1 K).filter fun p ↦
    Odd p.1 ∧ Nat.Coprime p.2 6 ∧ p.2 ^ 2 + 3 * p.1 ^ 2 = K

private lemma s3Coeff_eq_zero_of_X2Finset_empty {k : ℕ} (hempty : X2Finset k = ∅) :
    s3Coeff k = 0 := by
  rw [s3Coeff, s3Series, coeff_mul]; refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hp' := Finset.mem_antidiagonal.mp hp
  by_cases h2p1 : 2 ∣ p.1
  · obtain ⟨q, hq⟩ := h2p1
    by_cases hpent : q ∈ Set.range pentagonal
    · obtain ⟨m, hm⟩ := hpent
      have h2m : 2 * (pentagonal m : ℤ) = m * (3 * m - 1) := two_mul_natCast_pentagonal m
      have hm_bound : -(k : ℤ) ≤ m ∧ m ≤ (k : ℤ) := by
        have hge := natAbs_le_pentagonal m
        rcases Int.natAbs_eq m with h | h <;> constructor <;> omega
      rw [falSeries_def, (hasSum_of_X_pow_dvd (dvd_falTerm ℤ)).tsum_eq, coeff_mk]
      have h0 : ∑ n ∈ Finset.range (Classical.choose (dvd_falTerm ℤ p.2)),
          coeff p.2 (falTerm ℤ n) = 0 := by
        refine Finset.sum_eq_zero fun n _ ↦ ?_; rw [falTerm_def]
        rw [units_negOnePow_cast_eq_C, coeff_C_mul, coeff_X_pow,
          ite_eq_right_iff.mpr (fun hn_eq ↦ absurd ?_
            (Finset.eq_empty_iff_forall_notMem.mp hempty (n, m))), mul_zero]
        simp only [X2Finset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        have hpz : (p.1 : ℤ) + (p.2 : ℤ) = (k : ℤ) := by exact_mod_cast hp'
        have h1z : (p.1 : ℤ) = 2 * (pentagonal m : ℤ) := by
          exact_mod_cast hq.trans (congrArg (2 * ·) hm.symm)
        have h2z : (p.2 : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by exact_mod_cast hn_eq
        exact ⟨⟨⟨Nat.zero_le _, by nlinarith⟩, hm_bound⟩, by linarith⟩
      rw [h0, mul_zero]
    · rw [hq, coeff_expand_mul, coeff_pentagonalSeries_eq_zero ℤ hpent, zero_mul]
  · rw [coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ h2p1, zero_mul]

private lemma s3Coeff_modEq_two_card_X2 (k : ℕ) : s3Coeff k ≡ ((X2Finset k).card : ℤ) [ZMOD 2] := by
  rw [s3Coeff, s3Series, coeff_mul]
  have hsign2 : ∀ z : ℤ, (Int.negOnePow z : ℤ) ≡ 1 [ZMOD 2] := fun z ↦ by
    rcases Int.even_or_odd z with hz | hz
    · simp only [Int.negOnePow_even _ hz, Units.val_one]; rfl
    · simp only [Int.negOnePow_odd _ hz, Units.val_neg, Units.val_one]; decide
  have h1 : ∀ a ≤ k, coeff a (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ)) ≡
      (((Finset.Icc (-(k : ℤ)) (k : ℤ)).filter
        fun m : ℤ ↦ m * (3 * m - 1) = (a : ℤ)).card : ℤ) [ZMOD 2] := by
    intro a ha; by_cases h2a : 2 ∣ a
    · obtain ⟨q, rfl⟩ := h2a; rw [coeff_expand_mul]
      by_cases hq : q ∈ Set.range pentagonal
      · obtain ⟨m₀, hm₀⟩ := hq; rw [← hm₀, coeff_pentagonalSeries_pentagonal]
        have h2m₀ : 2 * (pentagonal m₀ : ℤ) = m₀ * (3 * m₀ - 1) := two_mul_natCast_pentagonal m₀
        have hm₀_mem : m₀ ∈ Finset.Icc (-(k : ℤ)) (k : ℤ) := by
          rw [Finset.mem_Icc]; have hge := natAbs_le_pentagonal m₀
          rcases Int.natAbs_eq m₀ with h | h <;> constructor <;> omega
        have hset : (Finset.Icc (-(k : ℤ)) (k : ℤ)).filter
            (fun m : ℤ ↦ m * (3 * m - 1) = ((2 * pentagonal m₀ : ℕ) : ℤ)) = {m₀} := by
          ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
          refine ⟨fun ⟨_, hm⟩ ↦ ?_, fun h ↦ ?_⟩
          · have h2m : 2 * (pentagonal m : ℤ) = m * (3 * m - 1) := two_mul_natCast_pentagonal m
            exact pentagonal_injective (by omega)
          · subst h; exact ⟨Finset.mem_Icc.mp hm₀_mem, by push_cast; linarith⟩
        rw [hset, Finset.card_singleton, Nat.cast_one]; exact hsign2 m₀
      · rw [coeff_pentagonalSeries_eq_zero ℤ hq]
        have hset : (Finset.Icc (-(k : ℤ)) (k : ℤ)).filter
            (fun m : ℤ ↦ m * (3 * m - 1) = ((2 * q : ℕ) : ℤ)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro m _ hm
          have h2m : 2 * (pentagonal m : ℤ) = m * (3 * m - 1) := two_mul_natCast_pentagonal m
          exact hq ⟨m, by omega⟩
        rw [hset, Finset.card_empty, Nat.cast_zero (R := ℤ)]
    · rw [coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ h2a]
      have hset : (Finset.Icc (-(k : ℤ)) (k : ℤ)).filter
          (fun m : ℤ ↦ m * (3 * m - 1) = (a : ℤ)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro m _ hm
        have h2m : 2 * (pentagonal m : ℤ) = m * (3 * m - 1) := two_mul_natCast_pentagonal m
        exact h2a ⟨pentagonal m, by omega⟩
      rw [hset, Finset.card_empty, Nat.cast_zero (R := ℤ)]
  have h2 : ∀ b ≤ k, coeff b (falSeries ℤ) ≡
      (((Finset.Icc 0 k).filter
        fun n : ℕ ↦ (n : ℤ) * ((n : ℤ) + 1) = (b : ℤ)).card : ℤ) [ZMOD 2] := by
    intro b hb
    rw [falSeries_def, (hasSum_of_X_pow_dvd (dvd_falTerm ℤ)).tsum_eq, coeff_mk]
    by_cases hex : ∃ n : ℕ, n * (n + 1) = b
    · obtain ⟨n₀, hn₀⟩ := hex; have hn₀_le : n₀ ≤ b := by nlinarith
      have hset : (Finset.Icc 0 k).filter
          (fun n : ℕ ↦ (n : ℤ) * ((n : ℤ) + 1) = (b : ℤ)) = {n₀} := by
        ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
        refine ⟨fun ⟨_, hn⟩ ↦ ?_, fun h ↦ ?_⟩
        · have hn' : n * (n + 1) = n₀ * (n₀ + 1) := by
            have : (n : ℤ) * ((n : ℤ) + 1) = (n₀ : ℤ) * ((n₀ : ℤ) + 1) := by
              rw [hn]; exact_mod_cast hn₀.symm
            exact_mod_cast this
          nlinarith
        · subst h; exact ⟨⟨Nat.zero_le _, by omega⟩, by exact_mod_cast hn₀⟩
      rw [hset, Finset.card_singleton, Nat.cast_one]
      have hterm_n : ∀ n : ℕ, coeff b (falTerm ℤ n) =
          if n = n₀ then (Int.negOnePow (n₀ : ℤ) : ℤ) else 0 := fun n ↦ by
        rw [falTerm_def, units_negOnePow_cast_eq_C, coeff_C_mul, coeff_X_pow]
        by_cases h1 : b = n * (n + 1)
        · rw [ite_eq_left h1, mul_one]
          by_cases h2 : n = n₀
          · subst h2; simp [Int.negOnePow_def]
          · exfalso; apply h2; nlinarith [hn₀.trans h1]
        · rw [ite_eq_right h1, mul_zero]
          by_cases h2 : n = n₀
          · subst h2; exact absurd hn₀.symm h1
          · rw [ite_eq_right h2]
      simp_rw [hterm_n]
      have hsum_eq : ∑ n ∈ Finset.range (Classical.choose (dvd_falTerm ℤ b)),
          (if n = n₀ then (Int.negOnePow (n₀ : ℤ) : ℤ) else 0) = (Int.negOnePow (n₀ : ℤ) : ℤ) := by
        by_cases hmem : n₀ ∈ Finset.range (Classical.choose (dvd_falTerm ℤ b))
        · rw [Finset.sum_eq_single n₀]
          · simp
          · intro n _ hne; simp [hne]
          · intro hnot; exact absurd hmem hnot
        · exfalso
          have h0 := X_pow_dvd_iff.mp (Classical.choose_spec (dvd_falTerm ℤ b) n₀
            (Nat.le_of_not_lt (Finset.mem_range.not.mp hmem))) b (Nat.lt_succ_self b)
          rw [hterm_n n₀, ite_eq_left rfl] at h0
          have habs := congrArg Int.natAbs h0; rw [natAbs_negOnePow] at habs; simp at habs
      rw [hsum_eq]; exact hsign2 (n₀ : ℤ)
    · push Not at hex
      have hset : (Finset.Icc 0 k).filter
          (fun n : ℕ ↦ (n : ℤ) * ((n : ℤ) + 1) = (b : ℤ)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro n _ hn; exact hex n (by exact_mod_cast hn)
      rw [hset, Finset.card_empty, Nat.cast_zero (R := ℤ)]
      have hsum0 : ∑ n ∈ Finset.range (Classical.choose (dvd_falTerm ℤ b)),
          coeff b (falTerm ℤ n) = 0 := by
        refine Finset.sum_eq_zero fun n _ ↦ ?_
        rw [falTerm_def, units_negOnePow_cast_eq_C, coeff_C_mul, coeff_X_pow,
          ite_eq_right_iff.mpr (fun h ↦ absurd h.symm (hex n)), mul_zero]
      rw [hsum0]
  have hfib : ((X2Finset k).card : ℤ) =
      ∑ p ∈ Finset.antidiagonal k,
        (((Finset.Icc (-(k : ℤ)) (k : ℤ)).filter
          fun m : ℤ ↦ m * (3 * m - 1) = (p.1 : ℤ)).card : ℤ) *
        (((Finset.Icc 0 k).filter
          fun n : ℕ ↦ (n : ℤ) * ((n : ℤ) + 1) = (p.2 : ℤ)).card : ℤ) := by
    rw [X2Finset, Finset.card_eq_sum_card_fiberwise (t := Finset.antidiagonal k)
      (f := fun q : ℕ × ℤ ↦ ((q.2 * (3 * q.2 - 1)).toNat, q.1 * (q.1 + 1)))]
    · rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp' := Finset.mem_antidiagonal.mp hp
      rw [← Nat.cast_mul, ← Finset.card_product]; congr 1
      refine Finset.card_bij (fun (q : ℕ × ℤ) _ ↦ (q.2, q.1)) ?_ ?_ ?_
      · intro ⟨n, m⟩ hq; rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product] at hq
        rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
        have hm_nn : 0 ≤ m * (3 * m - 1) := by
          have h2 : 2 * (pentagonal m : ℤ) = m * (3 * m - 1) := two_mul_natCast_pentagonal m
          omega
        refine ⟨⟨hq.1.1.2, ?_⟩, ⟨hq.1.1.1, by exact_mod_cast congrArg Prod.snd hq.2⟩⟩
        rw [← Int.toNat_of_nonneg hm_nn]; exact congrArg Nat.cast (congrArg Prod.fst hq.2)
      · intro ⟨n₁, m₁⟩ _ ⟨n₂, m₂⟩ _ h
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro ⟨m, n⟩ hr; rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hr
        refine ⟨(n, m), ?_, rfl⟩; rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product]
        have hm_nn : 0 ≤ m * (3 * m - 1) := by
          have h2 : 2 * (pentagonal m : ℤ) = m * (3 * m - 1) := two_mul_natCast_pentagonal m
          omega
        have hn_nat : n * (n + 1) = p.2 := by exact_mod_cast hr.2.2
        have hm_nat : (m * (3 * m - 1)).toNat = p.1 := by
          zify; rw [Int.toNat_of_nonneg hm_nn]; exact hr.1.2
        exact ⟨⟨⟨hr.2.1, hr.1.1⟩,
          by linarith [show (p.1 : ℤ) + (p.2 : ℤ) = (k : ℤ) by exact_mod_cast hp']⟩,
          Prod.ext hm_nat hn_nat⟩
    · intro ⟨n, m⟩ hq; simp only [Finset.mem_coe, Finset.mem_filter] at hq
      rw [Finset.mem_coe, Finset.mem_antidiagonal]
      have hm_nn : 0 ≤ m * (3 * m - 1) := by
        have h2 : 2 * (pentagonal m : ℤ) = m * (3 * m - 1) := two_mul_natCast_pentagonal m; omega
      zify; rw [Int.toNat_of_nonneg hm_nn]; linarith [hq.2]
  rw [hfib]; refine modEq_sum _ fun p hp ↦ ?_
  have hp' := Finset.mem_antidiagonal.mp hp; exact (h1 p.1 (by omega)).mul (h2 p.2 (by omega))

private lemma card_X2Finset_eq_card_X3Finset (k : ℕ) :
    (X2Finset k).card = (X3Finset (12 * k + 4)).card := by
  refine Finset.card_nbij' (fun p ↦ (2 * p.1 + 1, (6 * p.2 - 1).natAbs))
    (fun q ↦ ((q.1 - 1) / 2,
      if q.2 % 6 = 1 then -(((q.2 + 1) / 6 : ℕ) : ℤ) else (((q.2 + 1) / 6 : ℕ) : ℤ)))
    ?_ ?_ ?_ ?_
  · intro ⟨n, m⟩ hp
    simp only [Finset.mem_coe, X2Finset, X3Finset, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc] at hp ⊢
    obtain ⟨⟨⟨_, hnk⟩, ⟨hmk1, hmk2⟩⟩, heq⟩ := hp
    have hquad : (6 * m - 1).natAbs ^ 2 + 3 * (2 * n + 1) ^ 2 = 12 * k + 4 := by
      zify; rw [sq_abs]
      have : (6 * m - 1) ^ 2 + 3 * (2 * (n : ℤ) + 1) ^ 2 =
          12 * ((n : ℤ) * ((n : ℤ) + 1) + m * (3 * m - 1)) + 4 := by ring
      rw [this, heq]
    refine ⟨⟨⟨by omega, by nlinarith⟩, ⟨by omega, by nlinarith⟩⟩,
      ⟨n, rfl⟩, coprime_six_of_six_mul_sub_one m, hquad⟩
  · intro ⟨u, v⟩ hq
    simp only [Finset.mem_coe, X2Finset, X3Finset, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc] at hq ⊢
    obtain ⟨_, hu_odd, hv_cop, huv⟩ := hq; obtain ⟨n, rfl⟩ := hu_odd
    have hv6 := mod_six_of_coprime_six hv_cop
    set q : ℕ := (v + 1) / 6; set m : ℤ := if v % 6 = 1 then -(q : ℤ) else (q : ℤ)
    have hm_eq : (6 * m - 1) ^ 2 = (v : ℤ) ^ 2 := by
      dsimp only [m]; split_ifs with h1
      · have hq6 : 6 * q = v - 1 := by omega
        have hqz : 6 * (q : ℤ) = (v : ℤ) - 1 := by omega
        rw [show 6 * (-(q : ℤ)) - 1 = -(v : ℤ) by linarith]; ring
      · have h5 : v % 6 = 5 := by omega
        have hq6 : 6 * q = v + 1 := by omega
        have hqz : 6 * (q : ℤ) = (v : ℤ) + 1 := by exact_mod_cast hq6
        rw [show 6 * (q : ℤ) - 1 = (v : ℤ) by linarith]
    rw [show (2 * n + 1 - 1) / 2 = n by omega]
    have huvz : (v : ℤ) ^ 2 + 3 * (2 * (n : ℤ) + 1) ^ 2 = 12 * (k : ℤ) + 4 := by exact_mod_cast huv
    have heq : (n : ℤ) * ((n : ℤ) + 1) + m * (3 * m - 1) = (k : ℤ) := by
      have hid : 12 * ((n : ℤ) * ((n : ℤ) + 1) + m * (3 * m - 1)) + 4 =
          (6 * m - 1) ^ 2 + 3 * (2 * (n : ℤ) + 1) ^ 2 := by ring
      linarith
    have hm_bound : -(k : ℤ) ≤ m ∧ m ≤ (k : ℤ) := by
      have hnn : (0 : ℤ) ≤ (n : ℤ) * ((n : ℤ) + 1) := by positivity
      have hm_le : m * (3 * m - 1) ≤ (k : ℤ) := by linarith
      dsimp only [m] at hm_le ⊢; split_ifs at hm_le ⊢ <;> constructor <;> nlinarith
    exact ⟨⟨⟨Nat.zero_le _, by nlinarith⟩, hm_bound⟩, heq⟩
  · intro ⟨n, m⟩ hp; simp only [Finset.mem_coe, X2Finset, Finset.mem_filter] at hp; dsimp only
    rw [show (2 * n + 1 - 1) / 2 = n by omega]; congr 1
    split_ifs with h1 <;> rcases Int.natAbs_eq (6 * m - 1) with h | h <;> omega
  · intro ⟨u, v⟩ hq; simp only [Finset.mem_coe, X3Finset, Finset.mem_filter] at hq
    obtain ⟨_, hu_odd, hv_cop, _⟩ := hq; obtain ⟨n, rfl⟩ := hu_odd
    have hv6 := mod_six_of_coprime_six hv_cop; dsimp only
    rw [show (2 * n + 1 - 1) / 2 = n by omega]; congr 1
    set q : ℕ := (v + 1) / 6; split_ifs with h1
    · have hq6 : 6 * q = v - 1 := by omega
      have hqz : 6 * (q : ℤ) = (v : ℤ) - 1 := by omega
      rw [show 6 * (-(q : ℤ)) - 1 = -(v : ℤ) by linarith, Int.natAbs_neg]
      exact Int.natAbs_natCast v
    · have h5 : v % 6 = 5 := by omega
      have hq6 : 6 * q = v + 1 := by omega
      have hqz : 6 * (q : ℤ) = (v : ℤ) + 1 := by exact_mod_cast hq6
      rw [show 6 * (q : ℤ) - 1 = (v : ℤ) by linarith]; exact Int.natAbs_natCast v

private lemma odd_s3Coeff_natAbs_iff (k : ℕ) :
    Odd (s3Coeff k).natAbs ↔ ∃ l : ℕ, Nat.Coprime l 6 ∧ 3 * k + 1 = l ^ 2 := by
  have hmod := s3Coeff_modEq_two_card_X2 k
  have hodd_x2 : Odd (s3Coeff k).natAbs ↔ Odd (X2Finset k).card := by
    rw [Int.natAbs_odd, Int.odd_iff, Nat.odd_iff]
    have hmod' : s3Coeff k % 2 = ((X2Finset k).card : ℤ) % 2 := hmod; omega
  rw [hodd_x2, card_X2Finset_eq_card_X3Finset]
  have hcard3 := card_X3_eq (by omega : ¬ 3 ∣ 12 * k + 4)
  change (((X3Finset (12 * k + 4)).card : ℤ)) = _ at hcard3
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hmod8 : (12 * (m + m) + 4) % 8 = 4 := by omega
    have hdiv4 : (12 * (m + m) + 4) / 4 = 3 * (m + m) + 1 := by omega
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmod8 h), hdiv4] at hcard3
    have hcard_eq : (X3Finset (12 * (m + m) + 4)).card = (D3 (3 * (m + m) + 1)).natAbs := by
      zify; rw [abs_of_nonneg (D3_nonneg _)]; exact hcard3
    rw [hcard_eq, odd_D3_iff (by omega) (by omega)]
    refine ⟨fun ⟨l, hl⟩ ↦ ⟨l, ?_, by linarith⟩, fun ⟨l, _, hl⟩ ↦ ⟨l, by linarith⟩⟩
    rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne1
    obtain ⟨p, hp_prime, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
    have hpl : p ∣ l := dvd_trans hpdvd (Nat.gcd_dvd_left _ _)
    have hp6 : p ∣ 6 := dvd_trans hpdvd (Nat.gcd_dvd_right _ _)
    have hp_le : p ≤ 6 := Nat.le_of_dvd (by decide) hp6
    interval_cases p
    · exact absurd hp_prime (by decide)
    · exact absurd hp_prime (by decide)
    · obtain ⟨t, rfl⟩ := hpl; have hsqt : (2 * t) * (2 * t) = 4 * t ^ 2 := by ring
      rw [hsqt] at hl; omega
    · obtain ⟨t, rfl⟩ := hpl; have hsqt : (3 * t) * (3 * t) = 9 * t ^ 2 := by ring
      rw [hsqt] at hl; omega
    · exact absurd hp_prime (by decide)
    · obtain ⟨t, ht⟩ := hp6; omega
    · exact absurd hp_prime (by decide)
  · have hmod8 : (12 * (2 * m + 1) + 4) % 8 ≠ 4 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmod8)] at hcard3
    rw [show (X3Finset (12 * (2 * m + 1) + 4)).card = 0 by omega]
    refine ⟨fun h ↦ absurd h (by decide), fun ⟨l, hl_cop, hl⟩ ↦ ?_⟩
    rcases Nat.even_or_odd l with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · have hd : 2 ∣ Nat.gcd (t + t) 6 := Nat.dvd_gcd ⟨t, by ring⟩ (by decide)
      rw [Nat.coprime_iff_gcd_eq_one.mp hl_cop] at hd; omega
    · have h4t : (2 * t + 1) ^ 2 = 4 * (t ^ 2 + t) + 1 := by ring
      rw [h4t] at hl; omega

private lemma exists_sq_add_three_sq_of_four_mul {u v : ℕ} (hu : Odd u) (hv : Odd v)
    {M : ℤ} (heq : (u : ℤ) ^ 2 + 3 * (v : ℤ) ^ 2 = 4 * M) :
    ∃ m₁ m₂ : ℤ, m₁ ^ 2 + 3 * m₂ ^ 2 = M := by
  obtain ⟨a, rfl⟩ := hu; obtain ⟨b, rfl⟩ := hv; push_cast at heq ⊢
  rcases (by omega : (3 * (2 * (b : ℤ) + 1) + (2 * (a : ℤ) + 1)) % 4 = 0 ∨
      (3 * (2 * (b : ℤ) + 1) - (2 * (a : ℤ) + 1)) % 4 = 0) with h1 | h2
  · refine ⟨(3 * (2 * (b : ℤ) + 1) + (2 * (a : ℤ) + 1)) / 4,
      ((2 * (b : ℤ) + 1) - (2 * (a : ℤ) + 1)) / 4, ?_⟩
    have hx : 4 * ((3 * (2 * (b : ℤ) + 1) + (2 * (a : ℤ) + 1)) / 4) =
        3 * (2 * (b : ℤ) + 1) + (2 * (a : ℤ) + 1) := by omega
    have hy : 4 * (((2 * (b : ℤ) + 1) - (2 * (a : ℤ) + 1)) / 4) =
        (2 * (b : ℤ) + 1) - (2 * (a : ℤ) + 1) := by omega
    nlinarith
  · refine ⟨(3 * (2 * (b : ℤ) + 1) - (2 * (a : ℤ) + 1)) / 4,
      ((2 * (b : ℤ) + 1) + (2 * (a : ℤ) + 1)) / 4, ?_⟩
    have hx : 4 * ((3 * (2 * (b : ℤ) + 1) - (2 * (a : ℤ) + 1)) / 4) =
        3 * (2 * (b : ℤ) + 1) - (2 * (a : ℤ) + 1) := by omega
    have hy : 4 * (((2 * (b : ℤ) + 1) + (2 * (a : ℤ) + 1)) / 4) =
        (2 * (b : ℤ) + 1) + (2 * (a : ℤ) + 1) := by omega
    nlinarith

end TheoremOneModFour

/-- **Theorem 1 (ii)** (`\label{thm1}`): for odd `n ≥ 1`, `ou(n) ≡ 0 (mod 4)` if and only if
`3n + 1` is not a perfect square. -/
theorem thm1_ii {n : ℕ} (hn : 1 ≤ n) (hodd : Odd n) :
    4 ∣ ou n ↔ ¬ IsSquare (3 * n + 1) := by
  refine ⟨fun h4 hsq ↦ ?_, fun hnsq ↦ ?_⟩
  · obtain ⟨r, hr⟩ := hsq
    have hrev : Even r := by
      by_contra hrodd; rw [Nat.not_even_iff_odd] at hrodd
      obtain ⟨t, rfl⟩ := hrodd; obtain ⟨s, rfl⟩ := hodd
      have hsqt : (2 * t + 1) * (2 * t + 1) = 4 * (t ^ 2 + t) + 1 := by ring
      rw [hsqt] at hr; omega
    obtain ⟨m, rfl⟩ := hrev
    have hou_odd : Odd (ou n) := (thm1_i hn).mpr ⟨(m : ℤ), by
      have : 3 * (n : ℤ) + 1 = ((m + m : ℕ) : ℤ) * ((m + m : ℕ) : ℤ) := by exact_mod_cast hr
      push_cast at this; linarith⟩
    obtain ⟨a, ha⟩ := h4; obtain ⟨b, hb⟩ := hou_odd; have : 4 * a = 2 * b + 1 := ha.symm.trans hb
    omega
  · have hmod4 := ou_modEq_four n
    rw [s1Coeff_eq_zero_of_not_isSquare hnsq, s3Coeff_eq_zero_of_odd hodd, zero_add, zero_add]
      at hmod4
    let X1 : Finset ℕ := (Finset.Icc 1 n).filter fun m ↦
      Odd m ∧ m ^ 2 ≤ n ∧ Odd (s3Coeff (n - m ^ 2)).natAbs
    have hsum_mod2 : (∑ m ∈ Finset.Icc 1 n,
        (if m ^ 2 ≤ n then s3Coeff (n - m ^ 2) else 0)) ≡ (X1.card : ℤ) [ZMOD 2] := by
      dsimp only [X1]; rw [Finset.card_filter, Nat.cast_sum]; refine modEq_sum _ fun m _ ↦ ?_
      by_cases hm_odd : Odd m
      · by_cases hm_le : m ^ 2 ≤ n
        · by_cases hs3_odd : Odd (s3Coeff (n - m ^ 2)).natAbs
          · simp only [hm_le, hm_odd, hs3_odd, and_self, ↓reduceIte, Nat.cast_one]
            rw [Int.modEq_iff_dvd]
            rcases Int.even_or_odd (s3Coeff (n - m ^ 2)) with ⟨t, ht⟩ | ⟨t, ht⟩
            · exfalso; rw [ht] at hs3_odd; obtain ⟨s, hs⟩ := hs3_odd; omega
            · exact ⟨-t, by omega⟩
          · simp only [hm_le, hm_odd, hs3_odd, and_false, ↓reduceIte, Nat.cast_zero]
            rw [Int.modEq_iff_dvd]
            rcases Int.even_or_odd (s3Coeff (n - m ^ 2)) with ⟨t, ht⟩ | ⟨t, ht⟩
            · exact ⟨-t, by omega⟩
            · exfalso; apply hs3_odd; rw [Int.natAbs_odd]; exact ⟨t, ht⟩
        · simp [hm_le]
      · have hm_ev : Even m := Nat.not_odd_iff_even.mp hm_odd
        have hnot_mem : ¬ (Odd m ∧ m ^ 2 ≤ n ∧ Odd (s3Coeff (n - m ^ 2)).natAbs) :=
          fun h ↦ hm_odd h.1
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_mem), Nat.cast_zero]
        split_ifs with hm_le
        · have hdiff_odd : Odd (n - m ^ 2) := by
            obtain ⟨a, rfl⟩ := hm_ev; obtain ⟨b, rfl⟩ := hodd
            have hsq : (a + a) ^ 2 = 4 * a ^ 2 := by ring
            exact ⟨b - 2 * a ^ 2, by omega⟩
          rw [s3Coeff_eq_zero_of_odd hdiff_odd]
        · rfl
    have hbij_X1 : X1.card = (X3Finset (3 * n + 1)).card := by
      refine Finset.card_nbij' (fun m ↦ (m, Nat.sqrt (3 * n + 1 - 3 * m ^ 2)))
        (fun p ↦ p.1) ?_ ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_coe, X1, X3Finset, Finset.mem_filter, Finset.mem_product,
          Finset.mem_Icc] at hm ⊢
        obtain ⟨⟨hm1, hmn⟩, hm_odd, hm_le, hs3_odd⟩ := hm
        obtain ⟨l, hl_cop, hl_eq⟩ := (odd_s3Coeff_natAbs_iff (n - m ^ 2)).mp hs3_odd
        have hl2 : 3 * n + 1 - 3 * m ^ 2 = l * l := by
          rw [← show 3 * (n - m ^ 2) + 1 = 3 * n + 1 - 3 * m ^ 2 by omega, hl_eq, sq]
        rw [hl2, Nat.sqrt_eq l]
        have hl_pos : 1 ≤ l := by
          rcases eq_or_ne l 0 with rfl | hl0
          · simp at hl_eq
          · exact Nat.pos_of_ne_zero hl0
        have hl_le : l ≤ 3 * n + 1 := by
          have : l * 1 ≤ l * l := Nat.mul_le_mul_left l hl_pos; omega
        refine ⟨⟨⟨hm1, by omega⟩, ⟨hl_pos, hl_le⟩⟩, hm_odd, hl_cop, by omega⟩
      · intro ⟨m, l⟩ hp
        simp only [Finset.mem_coe, X1, X3Finset, Finset.mem_filter, Finset.mem_product,
          Finset.mem_Icc] at hp ⊢
        obtain ⟨⟨⟨hm1, _⟩, ⟨_, _⟩⟩, hm_odd, hl_cop, heq⟩ := hp
        exact ⟨⟨hm1, by nlinarith⟩, hm_odd, by nlinarith,
          (odd_s3Coeff_natAbs_iff (n - m ^ 2)).mpr ⟨l, hl_cop, by omega⟩⟩
      · intro m _; rfl
      · intro ⟨m, l⟩ hp
        simp only [Finset.mem_coe, X3Finset, Finset.mem_filter] at hp
        obtain ⟨_, _, _, heq⟩ := hp
        refine Prod.ext rfl ?_; dsimp only
        rw [show 3 * n + 1 - 3 * m ^ 2 = l * l by rw [← sq]; omega, Nat.sqrt_eq l]
    have hcard_even : Even (X3Finset (3 * n + 1)).card := by
      have hcard3 := card_X3_eq (by omega : ¬ 3 ∣ 3 * n + 1)
      change (((X3Finset (3 * n + 1)).card : ℤ)) = _ at hcard3
      by_cases hmod8 : (3 * n + 1) % 8 = 4
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmod8 h)] at hcard3
        have hcard_eq : (X3Finset (3 * n + 1)).card = (D3 ((3 * n + 1) / 4)).natAbs := by
          zify; rw [abs_of_nonneg (D3_nonneg _)]; exact hcard3
        rw [hcard_eq, ← Nat.not_odd_iff_even, odd_D3_iff (by omega) (by omega)]
        rintro ⟨a, ha⟩; apply hnsq; refine ⟨2 * a, ?_⟩
        have hsqa : (2 * a) * (2 * a) = 4 * (a * a) := by ring
        rw [hsqa]; omega
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmod8)] at hcard3
        rw [show (X3Finset (3 * n + 1)).card = 0 by omega]; exact Even.zero
    obtain ⟨t, ht⟩ := hbij_X1 ▸ hcard_even
    have hsum_even : 2 ∣ ∑ m ∈ Finset.Icc 1 n,
        (if m ^ 2 ≤ n then s3Coeff (n - m ^ 2) else 0) := by
      have hmod' : (∑ m ∈ Finset.Icc 1 n,
          (if m ^ 2 ≤ n then s3Coeff (n - m ^ 2) else 0)) % 2 = ((X1.card : ℤ)) % 2 := hsum_mod2
      rw [ht] at hmod'; omega
    obtain ⟨c, hc⟩ := hsum_even; rw [Int.modEq_iff_dvd] at hmod4; obtain ⟨d, hd⟩ := hmod4
    have hou_z : (ou n : ℤ) = 4 * (c - d) := by linarith
    exact ⟨(c - d).natAbs, by zify; rw [abs_of_nonneg (by omega)]; exact hou_z⟩

/-- **Theorem 1 (iii)** (`\label{thm1}`): for even `n ≥ 1`, if `3n + 1 ≠ m₁^2 + 3m₂^2` for all
`m₁, m₂ ∈ ℤ`, then `ou(n) ≡ 0 (mod 4)`. -/
theorem thm1_iii {n : ℕ} (hn : 1 ≤ n) (heven : Even n)
    (hrep : ∀ m₁ m₂ : ℤ, 3 * (n : ℤ) + 1 ≠ m₁ ^ 2 + 3 * m₂ ^ 2) :
    4 ∣ ou n := by
  have hnsq : ¬ IsSquare (3 * n + 1) := by
    rintro ⟨r, hr⟩; apply hrep (r : ℤ) 0
    have : 3 * (n : ℤ) + 1 = (r : ℤ) * (r : ℤ) := by exact_mod_cast hr
    linarith [show (r : ℤ) * (r : ℤ) = (r : ℤ) ^ 2 by ring]
  have hX2_empty : X2Finset n = ∅ := by
    dsimp only [X2Finset]; rw [Finset.filter_eq_empty_iff]; intro ⟨a, b⟩ _ heq
    have hu_odd : Odd ((6 * b - 1).natAbs) := Int.natAbs_odd.mpr ⟨3 * b - 1, by ring⟩
    have hv_odd : Odd (2 * a + 1) := ⟨a, rfl⟩
    have hquad : (((6 * b - 1).natAbs : ℤ)) ^ 2 + 3 * ((2 * a + 1 : ℕ) : ℤ) ^ 2 =
        4 * (3 * (n : ℤ) + 1) := by
      rw [Int.natAbs_sq]; push_cast
      have : (6 * b - 1) ^ 2 + 3 * (2 * (a : ℤ) + 1) ^ 2 =
          12 * ((a : ℤ) * ((a : ℤ) + 1) + b * (3 * b - 1)) + 4 := by ring
      rw [this, heq]; ring
    obtain ⟨m₁, m₂, hm⟩ := exists_sq_add_three_sq_of_four_mul hu_odd hv_odd hquad
    exact hrep m₁ m₂ hm.symm
  have hs3_shift_even : ∀ m ∈ Finset.Icc 1 n,
      Even (if m ^ 2 ≤ n then s3Coeff (n - m ^ 2) else 0) := by
    intro m _; split_ifs with hm_le
    · rcases Nat.even_or_odd m with ⟨r, hr⟩ | hm_odd
      · rw [← Int.natAbs_even, ← Nat.not_odd_iff_even, odd_s3Coeff_natAbs_iff]
        rintro ⟨l, _, hl⟩; apply hrep (l : ℤ) ((r + r : ℕ) : ℤ)
        have h1 : 3 * ((n - (r + r) ^ 2 : ℕ) : ℤ) + 1 = (l : ℤ) ^ 2 := by
          rw [← hr]; exact_mod_cast hl
        have h3 : ((n - (r + r) ^ 2 : ℕ) : ℤ) = (n : ℤ) - ((r + r : ℕ) : ℤ) ^ 2 := by
          push_cast; exact Nat.cast_sub (hr ▸ hm_le)
        linarith
      · have hdiff_odd : Odd (n - m ^ 2) := by
          obtain ⟨a, rfl⟩ := heven; obtain ⟨b, rfl⟩ := hm_odd
          have hsq : (2 * b + 1) ^ 2 = 4 * b ^ 2 + 4 * b + 1 := by ring
          exact ⟨a - (2 * b ^ 2 + 2 * b) - 1, by omega⟩
        rw [s3Coeff_eq_zero_of_odd hdiff_odd]; exact Even.zero
    · exact Even.zero
  have hmod4 := ou_modEq_four n
  rw [s1Coeff_eq_zero_of_not_isSquare hnsq, s3Coeff_eq_zero_of_X2Finset_empty hX2_empty,
    zero_add, zero_add] at hmod4
  obtain ⟨b, hb⟩ := Finset.even_sum
    (f := fun m ↦ if m ^ 2 ≤ n then s3Coeff (n - m ^ 2) else 0) hs3_shift_even
  rw [Int.modEq_iff_dvd] at hmod4; obtain ⟨d, hd⟩ := hmod4
  have hou_z : (ou n : ℤ) = 4 * (b - d) := by linarith
  exact ⟨(b - d).natAbs, by zify; rw [abs_of_nonneg (by omega)]; exact hou_z⟩

/-- **Theorem 1** (`\label{thm1}`): complete parity and modulo-$4$ congruence classification for
the number `ou(n)` of odd unimodal sequences of weight `n ≥ 1`. -/
theorem thm1 :
    (∀ {n : ℕ}, 1 ≤ n → (Odd (ou n) ↔ ∃ m : ℤ, 3 * (n : ℤ) + 1 = 4 * m ^ 2)) ∧
    (∀ {n : ℕ}, 1 ≤ n → Odd n → (4 ∣ ou n ↔ ¬ IsSquare (3 * n + 1))) ∧
    (∀ {n : ℕ}, 1 ≤ n → Even n →
      (∀ m₁ m₂ : ℤ, 3 * (n : ℤ) + 1 ≠ m₁ ^ 2 + 3 * m₂ ^ 2) → 4 ∣ ou n) :=
  ⟨fun hn ↦ thm1_i hn, fun hn hodd ↦ thm1_ii hn hodd, fun hn heven hrep ↦ thm1_iii hn heven hrep⟩

end Papers.arxiv_2610_20135
