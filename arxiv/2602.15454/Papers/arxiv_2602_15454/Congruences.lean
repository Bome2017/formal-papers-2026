module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaurab Bardhan, Nipen Saikia, "Relations
   for partitions with distinct even parts except the largest part which is even",
   arXiv:2602.15454, https://arxiv.org/abs/2602.15454. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.Lebesgue
public import Papers.arxiv_2602_15454.PartitionRelations

/-!
# Congruences Modulo 2, 4, and 8 for `DE_e(n)` and `DE_{e1}(n)`

Formal generating-series theta identities and congruences modulo `2`, `4`, and `8` from Section 2
and Section 3 (Theorems 8, 10, Corollary 12, Theorems 14, and 15) of Bardhan--Saikia
(`arXiv:2602.15454`).

## Main declarations

- `triNum`: triangular numbers `T_j = j * (j + 1) / 2`.
- `regSeries_four_mul_signedTriangularSeries`, `deESeries_theta_identity_mod_two`,
  `deE1Series_theta_identity_mod_two`: generating series identities `\eqref{pt89e6}`,
  `\eqref{pt89e7}`, and `\eqref{pt89e8}`.
- `theorem_eight_i_repaired`, `theorem_eight_ii_repaired`: repaired Theorem 8 modulo `2`.
- `regSeries_four_mul_expand_two_phi_neg`, `deESeries_theta_identity_sq`,
  `deE1Series_theta_identity_sq`: generating series identities `\eqref{pt1011e4}`,
  `\eqref{pt1011e5}`, and `\eqref{pt1011e6}`.
- `theorem_ten_i_repaired`, `theorem_ten_ii_repaired`, and concrete special cases for `n = 1..7`.
- `regPartitionCount_four_odd_iff_triNum`, `corollary_twelve_i`, `corollary_twelve_ii_repaired`:
  parity characterization of `reg_4(n)` and Corollary 12.
- `regSeries_mul_cubicSeries_eq_expand_two`, `regSeries_mul_cubicSeries_mod_four`,
  `regSeries_mul_cubicSeries_mod_eight`: functional equation `\eqref{he1}` and mod-`4`/mod-`8`
  expansions `\eqref{pt14e1}` and `\eqref{pt15e1}`.
- `theorem_fourteen_i_repaired`, `theorem_fourteen_ii_repaired`, `theorem_fifteen_i_repaired`,
  `theorem_fifteen_ii_repaired`: repaired Theorems 14 and 15 modulo `4` and `8`.
-/

@[expose] public section

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace Papers.arxiv_2602_15454

/-- The `j`-th triangular number `T_j = j * (j + 1) / 2`. -/
def triNum (j : ℕ) : ℕ :=
  j * (j + 1) / 2

theorem triNum_def (j : ℕ) : triNum j = j * (j + 1) / 2 :=
  rfl

@[simp, grind =]
theorem triNum_zero : triNum 0 = 0 :=
  rfl

@[simp, grind =]
theorem triNum_one : triNum 1 = 1 :=
  rfl

@[simp, grind =]
theorem triNum_two : triNum 2 = 3 :=
  rfl

theorem two_mul_triNum (j : ℕ) : 2 * triNum j = j * (j + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self j))

theorem le_triNum (j : ℕ) : j ≤ triNum j := by
  have := two_mul_triNum j
  rcases j with _ | _ <;> [simp; nlinarith]

theorem triNum_injective : Function.Injective triNum := by
  intro a b h
  have h2 : a * (a + 1) = b * (b + 1) := by
    calc a * (a + 1) = 2 * triNum a := (two_mul_triNum a).symm
      _ = 2 * triNum b := by rw [h]
      _ = b * (b + 1) := two_mul_triNum b
  nlinarith

/-! ### Theta Identities and Theorem 8 (`\eqref{pt89e6}`--`\eqref{pt89e8}`) -/

private lemma expand_two_pentagonalSeries_mul_ramanujanPsi (R : Type*) [CommRing R] :
    expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        expand 2 (NeZero.ne 2) (ramanujanPsi R) =
      expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 := by
  have h := congrArg (expand 2 (NeZero.ne 2)) (pentagonalSeries_mul_ramanujanPsi (R := R))
  rw [map_mul, map_pow] at h
  have hexp : expand 2 (NeZero.ne 2) (expand 2 (NeZero.ne 2) (pentagonalSeries R)) =
      expand 4 (NeZero.ne 4) (pentagonalSeries R) := by
    ext n
    by_cases h4 : 4 ∣ n
    · obtain ⟨k, rfl⟩ := h4
      rw [show 4 * k = 2 * (2 * k) by ring, coeff_expand_mul, coeff_expand_mul,
        show 2 * (2 * k) = 4 * k by ring, coeff_expand_mul]
    · rw [coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ h4]
      by_cases h2 : 2 ∣ n
      · obtain ⟨m, rfl⟩ := h2
        rw [coeff_expand_mul]
        exact coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ fun ⟨k, hk⟩ ↦ h4 ⟨k, by omega⟩
      · exact coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ h2
  rw [hexp] at h
  exact h

/-- **Equation `\eqref{pt89e6}`**:
`regSeries R 4 * signedTriangularSeries R = expand 2 (ramanujanPsi R)` in `R⟦X⟧`. -/
theorem regSeries_four_mul_signedTriangularSeries (R : Type*) [CommRing R] :
    regSeries R 4 * signedTriangularSeries R =
      expand 2 (NeZero.ne 2) (ramanujanPsi R) := by
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  set P := pentagonalSeries R
  set E2 := expand 2 (NeZero.ne 2) P
  set E4 := expand 4 (NeZero.ne 4) P
  have hu : IsUnit (P * E2) :=
    (isUnit_pentagonalSeries R).mul (isUnit_expand_pentagonalSeries R (NeZero.ne 2))
  refine hu.mul_left_cancel ?_
  have h1 : P * regSeries R 4 = E4 :=
    pentagonalSeries_mul_regSeries R (t := 4) (by decide)
  have h2 : P = (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) * E2 :=
    (tprod_one_sub_odd_mul_expand_two (R := R)).symm
  have h3 : signedTriangularSeries R = (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) * E4 :=
    signedTriangularSeries_eq_tprod_odd_mul_expand_four
  have h4 : E2 * expand 2 (NeZero.ne 2) (ramanujanPsi R) = E4 ^ 2 :=
    expand_two_pentagonalSeries_mul_ramanujanPsi R
  calc (P * E2) * (regSeries R 4 * signedTriangularSeries R)
      = (P * regSeries R 4) * (E2 * ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) * E4)) := by
        rw [h3]; ring
    _ = E4 * (((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) * E2) * E4) := by rw [h1]; ring
    _ = P * E4 ^ 2 := by rw [← h2]; ring
    _ = P * (E2 * expand 2 (NeZero.ne 2) (ramanujanPsi R)) := by rw [h4]
    _ = (P * E2) * expand 2 (NeZero.ne 2) (ramanujanPsi R) := by ring

private lemma regSeries_four_eq_deESeries_sum (R : Type*) [CommRing R] :
    regSeries R 4 =
      PowerSeries.mk fun n ↦
        if n < 2 then 1 else ((deECount (n + 1) + deECount (n - 2) : ℕ) : R) := by
  ext n
  rw [coeff_regSeries, coeff_mk]
  by_cases hn : n < 2
  · rw [ite_eq_left hn]
    interval_cases n
    · have : regPartitionCount 4 0 = 1 := by
        have h := congrArg constantCoeff (pentagonalSeries_mul_regSeries ℤ (t := 4) (by decide))
        rw [map_mul, constantCoeff_pentagonalSeries, one_mul, constantCoeff_expand,
          constantCoeff_pentagonalSeries, ← coeff_zero_eq_constantCoeff, coeff_regSeries] at h
        exact Nat.cast_injective (R := ℤ) (by simpa using h)
      rw [this, Nat.cast_one]
    · have : regPartitionCount 4 1 = 1 := by
        have h := congrArg (coeff 1) (pentagonalSeries_mul_regSeries ℤ (t := 4) (by decide))
        rw [coeff_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide,
          Finset.sum_pair (by decide), coeff_regSeries, coeff_regSeries,
          coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ (by decide)] at h
        have hp0 : coeff 0 (pentagonalSeries ℤ) = 1 := by
          rw [coeff_zero_eq_constantCoeff, constantCoeff_pentagonalSeries]
        have hp1 : coeff 1 (pentagonalSeries ℤ) = -1 := by
          have h1 : pentagonal 1 = 1 := by simp [pentagonal_def]
          rw [← h1, coeff_pentagonalSeries_pentagonal]
          decide
        have hr0 : regPartitionCount 4 0 = 1 := by
          have h0 := congrArg constantCoeff (pentagonalSeries_mul_regSeries ℤ (t := 4) (by decide))
          rw [map_mul, constantCoeff_pentagonalSeries, one_mul, constantCoeff_expand,
            constantCoeff_pentagonalSeries, ← coeff_zero_eq_constantCoeff, coeff_regSeries] at h0
          exact Nat.cast_injective (R := ℤ) (by simpa using h0)
        rw [hp0, hp1, hr0] at h
        exact Nat.cast_injective (R := ℤ) (by norm_num at h ⊢; linarith)
      rw [this, Nat.cast_one]
  · have hrec := deECount_add_deECount_sub_three (n := n + 1) (by omega)
    rw [show n + 1 - 1 = n by omega, show n + 1 - 3 = n - 2 by omega] at hrec
    rw [ite_eq_right hn, ← hrec, Nat.cast_add]

private lemma regSeries_four_eq_deE1Series_sum (R : Type*) [CommRing R] :
    regSeries R 4 =
      PowerSeries.mk fun n ↦
        if n = 0 then 1 else ((deEkCount 1 (n + 1) + deEkCount 1 n : ℕ) : R) := by
  ext n
  rw [coeff_regSeries, coeff_mk]
  rcases n with _ | n
  · simp only [↓reduceIte]
    have h0 := congrArg (coeff 0) (regSeries_four_eq_deESeries_sum R)
    simpa using h0
  · simp only [Nat.succ_ne_zero, ↓reduceIte, ← deE1Count_succ_add_deE1Count (n := n + 1) (by omega)]

/-- **Equation `\eqref{pt89e7}`**:
`(1 + X + ∑_{n ≥ 2} (DE_e(n + 1) + DE_e(n - 2)) X^n) * signedTriangularSeries R =
  expand 2 (ramanujanPsi R)` in `R⟦X⟧`. -/
theorem deESeries_theta_identity_mod_two (R : Type*) [CommRing R] :
    (PowerSeries.mk fun n ↦
        if n < 2 then 1 else ((deECount (n + 1) + deECount (n - 2) : ℕ) : R)) *
      signedTriangularSeries R = expand 2 (NeZero.ne 2) (ramanujanPsi R) := by
  rw [← regSeries_four_eq_deESeries_sum R, regSeries_four_mul_signedTriangularSeries R]

/-- **Equation `\eqref{pt89e8}`**:
`(1 + ∑_{n ≥ 1} (DE_{e1}(n + 1) + DE_{e1}(n)) X^n) * signedTriangularSeries R =
  expand 2 (ramanujanPsi R)` in `R⟦X⟧`. -/
theorem deE1Series_theta_identity_mod_two (R : Type*) [CommRing R] :
    (PowerSeries.mk fun n ↦
        if n = 0 then 1 else ((deEkCount 1 (n + 1) + deEkCount 1 n : ℕ) : R)) *
      signedTriangularSeries R = expand 2 (NeZero.ne 2) (ramanujanPsi R) := by
  rw [← regSeries_four_eq_deE1Series_sum R, regSeries_four_mul_signedTriangularSeries R]

private lemma coeff_expand_two_ramanujanPsi_eq_zero {n : ℕ} (hn : ∀ j : ℕ, n ≠ 2 * triNum j) :
    coeff n (expand 2 (NeZero.ne 2) (ramanujanPsi ℤ)) = 0 := by
  by_cases h2 : 2 ∣ n
  · obtain ⟨m, rfl⟩ := h2
    rw [coeff_expand_mul]
    exact coeff_ramanujanPsi_eq_zero ℤ fun j hj ↦ hn j (by rw [← hj]; rfl)
  · exact coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ h2

private lemma sum_regPartitionCount_four_triNum_even {n : ℕ} (hn : ∀ j : ℕ, n ≠ 2 * triNum j) :
    Even (∑ j ∈ Finset.filter (fun j ↦ triNum j ≤ n) (Finset.range (n + 1)),
      regPartitionCount 4 (n - triNum j)) := by
  have hcoeff := congrArg (coeff n) (regSeries_four_mul_signedTriangularSeries ℤ)
  rw [coeff_mul_signedTriangularSeries, coeff_expand_two_ramanujanPsi_eq_zero hn] at hcoeff
  simp only [← triNum_def] at hcoeff
  have hfin : (∑ᶠ j : ℕ, (Int.ceilHalf (j : ℤ)).negOnePow •
      Int.extendZero (fun m ↦ coeff m (regSeries ℤ 4)) ((n : ℤ) - (triNum j : ℕ))) =
      ∑ j ∈ Finset.filter (fun j ↦ triNum j ≤ n) (Finset.range (n + 1)),
        (Int.ceilHalf (j : ℤ)).negOnePow • (regPartitionCount 4 (n - triNum j) : ℤ) := by
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.filter (fun j ↦ triNum j ≤ n)
      (Finset.range (n + 1)))]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_filter] at hj
      have hge : (0 : ℤ) ≤ (n : ℤ) - (triNum j : ℕ) := by omega
      rw [Int.extendZero_of_nonneg _ hge, show ((n : ℤ) - (triNum j : ℕ)).toNat = n - triNum j by
        omega, coeff_regSeries]
    · intro j hj
      rw [Function.mem_support] at hj
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      by_cases hle : triNum j ≤ n
      · exact ⟨by have := le_triNum j; omega, hle⟩
      · exfalso
        apply hj
        rw [Int.extendZero_of_neg _ (by omega), smul_zero]
  rw [hfin] at hcoeff
  have hdvd : (2 : ℤ) ∣
      ((∑ j ∈ Finset.filter (fun j ↦ triNum j ≤ n) (Finset.range (n + 1)),
        regPartitionCount 4 (n - triNum j) : ℕ) : ℤ) -
      (∑ j ∈ Finset.filter (fun j ↦ triNum j ≤ n) (Finset.range (n + 1)),
        (Int.ceilHalf (j : ℤ)).negOnePow • (regPartitionCount 4 (n - triNum j) : ℤ)) := by
    rw [Nat.cast_sum, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun j _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
    rcases Int.units_eq_one_or (Int.ceilHalf (j : ℤ)).negOnePow with h1 | h1 <;> rw [h1]
    · simp
    · exact ⟨(regPartitionCount 4 (n - triNum j) : ℤ), by push_cast; ring⟩
  rw [hcoeff, sub_zero] at hdvd
  exact even_iff_two_dvd.mpr (Int.ofNat_dvd.mp hdvd)

/-- **Repaired Theorem 8 (`\ref{t8}`) `(i)`**: for `n` not of the form `2 T_j`, `T_j`, or
`T_j + 1`,
$$\sum_{T_j + 2 \le n} DE_e(n - T_j + 1) \equiv \sum_{T_j + 2 \le n} DE_e(n - T_j - 2) \pmod 2.$$ -/
theorem theorem_eight_i_repaired {n : ℕ} (h2 : ∀ j : ℕ, n ≠ 2 * triNum j)
    (h0 : ∀ j : ℕ, n ≠ triNum j) (h1 : ∀ j : ℕ, n ≠ triNum j + 1) :
    (∑ j ∈ Finset.filter (fun j ↦ triNum j + 2 ≤ n) (Finset.range (n + 1)),
        deECount (n - triNum j + 1)) ≡
      (∑ j ∈ Finset.filter (fun j ↦ triNum j + 2 ≤ n) (Finset.range (n + 1)),
        deECount (n - triNum j - 2)) [MOD 2] := by
  have hev := sum_regPartitionCount_four_triNum_even h2
  have hfilt : Finset.filter (fun j ↦ triNum j ≤ n) (Finset.range (n + 1)) =
      Finset.filter (fun j ↦ triNum j + 2 ≤ n) (Finset.range (n + 1)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨fun ⟨hj1, hj2⟩ ↦ ⟨hj1, ?_⟩, fun ⟨hj1, hj2⟩ ↦ ⟨hj1, by omega⟩⟩
    have hn0 := h0 j
    have hn1 := h1 j
    omega
  rw [hfilt] at hev
  have hsum_eq :
      (∑ j ∈ Finset.filter (fun j ↦ triNum j + 2 ≤ n) (Finset.range (n + 1)),
        regPartitionCount 4 (n - triNum j)) =
      (∑ j ∈ Finset.filter (fun j ↦ triNum j + 2 ≤ n) (Finset.range (n + 1)),
        deECount (n - triNum j + 1)) +
      (∑ j ∈ Finset.filter (fun j ↦ triNum j + 2 ≤ n) (Finset.range (n + 1)),
        deECount (n - triNum j - 2)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_filter] at hj
    have hrec := deECount_add_deECount_sub_three (n := n - triNum j + 1) (by omega)
    rw [show n - triNum j + 1 - 1 = n - triNum j by omega,
      show n - triNum j + 1 - 3 = n - triNum j - 2 by omega] at hrec
    exact hrec.symm
  rw [hsum_eq] at hev
  obtain ⟨k, hk⟩ := hev
  have hk' : ((∑ j ∈ Finset.filter (fun j ↦ triNum j + 2 ≤ n) (Finset.range (n + 1)),
      deECount (n - triNum j + 1) : ℕ) : ℤ) +
    ((∑ j ∈ Finset.filter (fun j ↦ triNum j + 2 ≤ n) (Finset.range (n + 1)),
      deECount (n - triNum j - 2) : ℕ) : ℤ) = (k : ℤ) + (k : ℤ) := by
    exact_mod_cast hk
  rw [Nat.modEq_iff_dvd]
  exact ⟨((∑ j ∈ Finset.filter (fun j ↦ triNum j + 2 ≤ n) (Finset.range (n + 1)),
    deECount (n - triNum j - 2) : ℕ) : ℤ) - (k : ℤ),
    by norm_num [Nat.cast_sum] at hk' ⊢; linarith⟩

/-- **Repaired Theorem 8 (`\ref{t8}`) `(ii)`**: for `n` not of the form `2 T_j` or `T_j`,
$$\sum_{T_j + 1 \le n} DE_{e1}(n - T_j) \equiv
  \sum_{T_j + 1 \le n} DE_{e1}(n - T_j + 1) \pmod 2.$$ -/
theorem theorem_eight_ii_repaired {n : ℕ} (h2 : ∀ j : ℕ, n ≠ 2 * triNum j)
    (h0 : ∀ j : ℕ, n ≠ triNum j) :
    (∑ j ∈ Finset.filter (fun j ↦ triNum j + 1 ≤ n) (Finset.range (n + 1)),
        deEkCount 1 (n - triNum j)) ≡
      (∑ j ∈ Finset.filter (fun j ↦ triNum j + 1 ≤ n) (Finset.range (n + 1)),
        deEkCount 1 (n - triNum j + 1)) [MOD 2] := by
  have hev := sum_regPartitionCount_four_triNum_even h2
  have hfilt : Finset.filter (fun j ↦ triNum j ≤ n) (Finset.range (n + 1)) =
      Finset.filter (fun j ↦ triNum j + 1 ≤ n) (Finset.range (n + 1)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨fun ⟨hj1, hj2⟩ ↦ ⟨hj1, ?_⟩, fun ⟨hj1, hj2⟩ ↦ ⟨hj1, by omega⟩⟩
    have hn0 := h0 j
    omega
  rw [hfilt] at hev
  have hsum_eq :
      (∑ j ∈ Finset.filter (fun j ↦ triNum j + 1 ≤ n) (Finset.range (n + 1)),
        regPartitionCount 4 (n - triNum j)) =
      (∑ j ∈ Finset.filter (fun j ↦ triNum j + 1 ≤ n) (Finset.range (n + 1)),
        deEkCount 1 (n - triNum j)) +
      (∑ j ∈ Finset.filter (fun j ↦ triNum j + 1 ≤ n) (Finset.range (n + 1)),
        deEkCount 1 (n - triNum j + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_filter] at hj
    have hrec := deE1Count_succ_add_deE1Count (n := n - triNum j) (by omega)
    omega
  rw [hsum_eq] at hev
  obtain ⟨k, hk⟩ := hev
  have hk' : ((∑ j ∈ Finset.filter (fun j ↦ triNum j + 1 ≤ n) (Finset.range (n + 1)),
      deEkCount 1 (n - triNum j) : ℕ) : ℤ) +
    ((∑ j ∈ Finset.filter (fun j ↦ triNum j + 1 ≤ n) (Finset.range (n + 1)),
      deEkCount 1 (n - triNum j + 1) : ℕ) : ℤ) = (k : ℤ) + (k : ℤ) := by
    exact_mod_cast hk
  rw [Nat.modEq_iff_dvd]
  exact ⟨((∑ j ∈ Finset.filter (fun j ↦ triNum j + 1 ≤ n) (Finset.range (n + 1)),
    deEkCount 1 (n - triNum j + 1) : ℕ) : ℤ) - (k : ℤ),
    by norm_num [Nat.cast_sum] at hk' ⊢; linarith⟩

/-! ### Theta Identities and Theorem 10 (`\eqref{pt1011e4}`--`\eqref{pt1011e6}`) -/

/-- **Equation `\eqref{pt1011e4}`**:
`regSeries R 4 * expand 2 (rescale (-1) (ramanujanPhi R)) = ramanujanPsi R` in `R⟦X⟧`. -/
theorem regSeries_four_mul_expand_two_phi_neg (R : Type*) [CommRing R] :
    regSeries R 4 * expand 2 (NeZero.ne 2) (rescale (-1) (ramanujanPhi R)) =
      ramanujanPsi R := by
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  set P := pentagonalSeries R
  set E2 := expand 2 (NeZero.ne 2) P
  set E4 := expand 4 (NeZero.ne 4) P
  refine (isUnit_pentagonalSeries R).mul_left_cancel ?_
  have h1 : P * regSeries R 4 = E4 :=
    pentagonalSeries_mul_regSeries R (t := 4) (by decide)
  have h2 : expand 2 (NeZero.ne 2) (rescale (-1) (ramanujanPhi R)) =
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (4 * n + 2))) ^ 2 * E4 :=
    expand_two_rescale_neg_one_ramanujanPhi_eq_tprod
  have h3 : (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (4 * n + 2))) * E4 = E2 :=
    tprod_one_sub_four_add_two_mul_expand_four
  have h4 : P * ramanujanPsi R = E2 ^ 2 :=
    pentagonalSeries_mul_ramanujanPsi
  calc P * (regSeries R 4 * expand 2 (NeZero.ne 2) (rescale (-1) (ramanujanPhi R)))
      = (P * regSeries R 4) * ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (4 * n + 2))) ^ 2 * E4) := by
        rw [h2]; ring
    _ = ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (4 * n + 2))) * E4) ^ 2 := by rw [h1]; ring
    _ = E2 ^ 2 := by rw [h3]
    _ = P * ramanujanPsi R := h4.symm

/-- **Equation `\eqref{pt1011e5}`**:
`(1 + X + ∑_{n ≥ 2} (DE_e(n + 1) + DE_e(n - 2)) X^n) *
  expand 2 (rescale (-1) (ramanujanPhi R)) = ramanujanPsi R` in `R⟦X⟧`. -/
theorem deESeries_theta_identity_sq (R : Type*) [CommRing R] :
    (PowerSeries.mk fun n ↦
        if n < 2 then 1 else ((deECount (n + 1) + deECount (n - 2) : ℕ) : R)) *
      expand 2 (NeZero.ne 2) (rescale (-1) (ramanujanPhi R)) = ramanujanPsi R := by
  rw [← regSeries_four_eq_deESeries_sum R, regSeries_four_mul_expand_two_phi_neg R]

/-- **Equation `\eqref{pt1011e6}`**:
`(1 + ∑_{n ≥ 1} (DE_{e1}(n + 1) + DE_{e1}(n)) X^n) *
  expand 2 (rescale (-1) (ramanujanPhi R)) = ramanujanPsi R` in `R⟦X⟧`. -/
theorem deE1Series_theta_identity_sq (R : Type*) [CommRing R] :
    (PowerSeries.mk fun n ↦
        if n = 0 then 1 else ((deEkCount 1 (n + 1) + deEkCount 1 n : ℕ) : R)) *
      expand 2 (NeZero.ne 2) (rescale (-1) (ramanujanPhi R)) = ramanujanPsi R := by
  rw [← regSeries_four_eq_deE1Series_sum R, regSeries_four_mul_expand_two_phi_neg R]

private lemma sum_regPartitionCount_four_two_sq_even {n : ℕ} (htri : ∀ m : ℕ, n ≠ triNum m) :
    Even (∑ j ∈ Finset.filter (fun j : ℤ ↦ 2 * j ^ 2 ≤ (n : ℤ)) (Finset.Icc (-(n : ℤ)) n),
      regPartitionCount 4 (n - 2 * j.natAbs ^ 2)) := by
  have hcoeff := congrArg (coeff n) (regSeries_four_mul_expand_two_phi_neg ℤ)
  rw [coeff_mul_expand_two_rescale_neg_one_ramanujanPhi,
    coeff_ramanujanPsi_eq_zero ℤ fun m hm ↦ htri m hm.symm] at hcoeff
  have hfin : (∑ᶠ j : ℤ, j.negOnePow •
      Int.extendZero (fun m ↦ coeff m (regSeries ℤ 4)) ((n : ℤ) - 2 * j ^ 2)) =
      ∑ j ∈ Finset.filter (fun j : ℤ ↦ 2 * j ^ 2 ≤ (n : ℤ)) (Finset.Icc (-(n : ℤ)) n),
        j.negOnePow • (regPartitionCount 4 (n - 2 * j.natAbs ^ 2) : ℤ) := by
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.filter
      (fun j : ℤ ↦ 2 * j ^ 2 ≤ (n : ℤ)) (Finset.Icc (-(n : ℤ)) n))]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_filter] at hj
      have hsq : (2 * j ^ 2 : ℤ) = (2 * j.natAbs ^ 2 : ℕ) := by
        push_cast; rw [sq_abs]
      rw [hsq, Int.extendZero_of_nonneg _ (by omega : (0 : ℤ) ≤ (n : ℤ) - (2 * j.natAbs ^ 2 : ℕ)),
        show ((n : ℤ) - (2 * j.natAbs ^ 2 : ℕ)).toNat = n - 2 * j.natAbs ^ 2 by omega,
        coeff_regSeries]
    · intro j hj
      rw [Function.mem_support] at hj
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      by_cases hle : 2 * j ^ 2 ≤ (n : ℤ)
      · exact ⟨⟨by nlinarith, by nlinarith⟩, hle⟩
      · exfalso
        apply hj
        rw [Int.extendZero_of_neg _ (by omega), smul_zero]
  rw [hfin] at hcoeff
  have hdvd : (2 : ℤ) ∣
      ((∑ j ∈ Finset.filter (fun j : ℤ ↦ 2 * j ^ 2 ≤ (n : ℤ)) (Finset.Icc (-(n : ℤ)) n),
        regPartitionCount 4 (n - 2 * j.natAbs ^ 2) : ℕ) : ℤ) -
      (∑ j ∈ Finset.filter (fun j : ℤ ↦ 2 * j ^ 2 ≤ (n : ℤ)) (Finset.Icc (-(n : ℤ)) n),
        j.negOnePow • (regPartitionCount 4 (n - 2 * j.natAbs ^ 2) : ℤ)) := by
    rw [Nat.cast_sum, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun j _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
    rcases Int.units_eq_one_or j.negOnePow with h1 | h1 <;> rw [h1]
    · simp
    · exact ⟨(regPartitionCount 4 (n - 2 * j.natAbs ^ 2) : ℤ), by push_cast; ring⟩
  rw [hcoeff, sub_zero] at hdvd
  exact even_iff_two_dvd.mpr (Int.ofNat_dvd.mp hdvd)

private lemma even_sum_of_neg_symm {S : Finset ℤ} {f : ℤ → ℕ}
    (hne0 : ∀ j ∈ S, j ≠ 0) (hsym_mem : ∀ j ∈ S, -j ∈ S) (hsym_val : ∀ j : ℤ, f (-j) = f j) :
    Even (∑ j ∈ S, f j) := by
  have hpart : S = S.filter (fun j : ℤ ↦ 0 < j) ∪ S.filter (fun j : ℤ ↦ j < 0) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hj ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    have hj0 := hne0 j hj
    rcases lt_trichotomy 0 j with hlt | rfl | hgt
    · exact Or.inl ⟨hj, hlt⟩
    · exact False.elim (hj0 rfl)
    · exact Or.inr ⟨hj, hgt⟩
  have hdisj : Disjoint (S.filter (fun j : ℤ ↦ 0 < j)) (S.filter (fun j : ℤ ↦ j < 0)) := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h2
    omega
  have hbij : (∑ j ∈ S.filter (fun j : ℤ ↦ j < 0), f j) =
      ∑ j ∈ S.filter (fun j : ℤ ↦ 0 < j), f j := by
    refine Finset.sum_nbij' (fun j ↦ -j) (fun j ↦ -j) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter] at hj ⊢
      exact ⟨hsym_mem j hj.1, by omega⟩
    · intro j hj
      simp only [Finset.mem_filter] at hj ⊢
      exact ⟨hsym_mem j hj.1, by omega⟩
    · intro j _; exact neg_neg j
    · intro j _; exact neg_neg j
    · intro j _; exact (hsym_val j).symm
  rw [hpart, Finset.sum_union hdisj, hbij, ← two_mul]
  exact even_two_mul _

/-- **Repaired Theorem 10 (`\ref{t10}`) `(i)`**: for `n` not of the form `T_m`,
$$\sum_{2 j^2 + 2 \le n} DE_e(n - 2 j^2 - 2) \equiv \sum_{2 j^2 + 2 \le n} DE_e(n - 2 j^2 + 1)
  \pmod 2.$$ -/
theorem theorem_ten_i_repaired {n : ℕ} (htri : ∀ m : ℕ, n ≠ triNum m) :
    (∑ j ∈ Finset.filter (fun j : ℤ ↦ 2 * j ^ 2 + 2 ≤ (n : ℤ)) (Finset.Icc (-(n : ℤ)) n),
        deECount (n - 2 * j.natAbs ^ 2 - 2)) ≡
      (∑ j ∈ Finset.filter (fun j : ℤ ↦ 2 * j ^ 2 + 2 ≤ (n : ℤ)) (Finset.Icc (-(n : ℤ)) n),
        deECount (n - 2 * j.natAbs ^ 2 + 1)) [MOD 2] := by
  have hev0 := sum_regPartitionCount_four_two_sq_even htri
  set S0 := Finset.filter (fun j : ℤ ↦ 2 * j ^ 2 ≤ (n : ℤ)) (Finset.Icc (-(n : ℤ)) n)
  set S2 := Finset.filter (fun j : ℤ ↦ 2 * j ^ 2 + 2 ≤ (n : ℤ)) (Finset.Icc (-(n : ℤ)) n)
  have hsub : S2 ⊆ S0 := by
    intro j hj
    simp only [S0, S2, Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, by omega⟩
  have hev_diff : Even (∑ j ∈ S0 \ S2, regPartitionCount 4 (n - 2 * j.natAbs ^ 2)) := by
    refine even_sum_of_neg_symm (fun j hj ↦ ?_) (fun j hj ↦ ?_) (fun j ↦ ?_)
    · simp only [S0, S2, Finset.mem_sdiff, Finset.mem_filter] at hj
      rintro rfl
      norm_num at hj
      have hn0 : n ≠ 0 := fun h0 ↦ htri 0 (h0.trans triNum_zero.symm)
      have hn1 : n ≠ 1 := fun h1 ↦ htri 1 (h1.trans triNum_one.symm)
      omega
    · simp only [S0, S2, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc] at hj ⊢
      refine ⟨⟨⟨by omega, by omega⟩, ?_⟩, fun hneg ↦ hj.2 ⟨⟨by omega, by omega⟩, ?_⟩⟩
      · have hsq : (-j) ^ 2 = j ^ 2 := neg_sq j
        omega
      · have hsq : (-j) ^ 2 = j ^ 2 := neg_sq j
        omega
    · simp [Int.natAbs_neg]
  have hsplit := Finset.sum_sdiff (f := fun j : ℤ ↦ regPartitionCount 4 (n - 2 * j.natAbs ^ 2)) hsub
  rw [← hsplit, Nat.even_add] at hev0
  have hev : Even (∑ j ∈ S2, regPartitionCount 4 (n - 2 * j.natAbs ^ 2)) := hev0.mp hev_diff
  have hsum_eq :
      (∑ j ∈ S2, regPartitionCount 4 (n - 2 * j.natAbs ^ 2)) =
      (∑ j ∈ S2, deECount (n - 2 * j.natAbs ^ 2 - 2)) +
      (∑ j ∈ S2, deECount (n - 2 * j.natAbs ^ 2 + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [S2, Finset.mem_filter] at hj
    have hsq : (2 * j ^ 2 : ℤ) = (2 * j.natAbs ^ 2 : ℕ) := by
      push_cast; rw [sq_abs]
    have hrec := deECount_add_deECount_sub_three (n := n - 2 * j.natAbs ^ 2 + 1) (by omega)
    rw [show n - 2 * j.natAbs ^ 2 + 1 - 1 = n - 2 * j.natAbs ^ 2 by omega,
      show n - 2 * j.natAbs ^ 2 + 1 - 3 = n - 2 * j.natAbs ^ 2 - 2 by omega, add_comm] at hrec
    exact hrec.symm
  rw [hsum_eq] at hev
  obtain ⟨k, hk⟩ := hev
  have hk' : ((∑ j ∈ S2, deECount (n - 2 * j.natAbs ^ 2 - 2) : ℕ) : ℤ) +
      ((∑ j ∈ S2, deECount (n - 2 * j.natAbs ^ 2 + 1) : ℕ) : ℤ) = (k : ℤ) + (k : ℤ) := by
    exact_mod_cast hk
  rw [Nat.modEq_iff_dvd]
  exact ⟨((∑ j ∈ S2, deECount (n - 2 * j.natAbs ^ 2 + 1) : ℕ) : ℤ) - (k : ℤ),
    by norm_num [Nat.cast_sum] at hk' ⊢; linarith⟩

/-- **Repaired Theorem 10 (`\ref{t10}`) `(ii)`**: for `n` not of the form `T_m`,
$$\sum_{2 j^2 + 1 \le n} DE_{e1}(n - 2 j^2 + 1) \equiv \sum_{2 j^2 + 1 \le n} DE_{e1}(n - 2 j^2)
  \pmod 2.$$ -/
theorem theorem_ten_ii_repaired {n : ℕ} (htri : ∀ m : ℕ, n ≠ triNum m) :
    (∑ j ∈ Finset.filter (fun j : ℤ ↦ 2 * j ^ 2 + 1 ≤ (n : ℤ)) (Finset.Icc (-(n : ℤ)) n),
        deEkCount 1 (n - 2 * j.natAbs ^ 2 + 1)) ≡
      (∑ j ∈ Finset.filter (fun j : ℤ ↦ 2 * j ^ 2 + 1 ≤ (n : ℤ)) (Finset.Icc (-(n : ℤ)) n),
        deEkCount 1 (n - 2 * j.natAbs ^ 2)) [MOD 2] := by
  have hev0 := sum_regPartitionCount_four_two_sq_even htri
  set S0 := Finset.filter (fun j : ℤ ↦ 2 * j ^ 2 ≤ (n : ℤ)) (Finset.Icc (-(n : ℤ)) n)
  set S1 := Finset.filter (fun j : ℤ ↦ 2 * j ^ 2 + 1 ≤ (n : ℤ)) (Finset.Icc (-(n : ℤ)) n)
  have hsub : S1 ⊆ S0 := by
    intro j hj
    simp only [S0, S1, Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, by omega⟩
  have hev_diff : Even (∑ j ∈ S0 \ S1, regPartitionCount 4 (n - 2 * j.natAbs ^ 2)) := by
    refine even_sum_of_neg_symm (fun j hj ↦ ?_) (fun j hj ↦ ?_) (fun j ↦ ?_)
    · simp only [S0, S1, Finset.mem_sdiff, Finset.mem_filter] at hj
      rintro rfl
      norm_num at hj
      have hn0 : n ≠ 0 := fun h0 ↦ htri 0 (h0.trans triNum_zero.symm)
      omega
    · simp only [S0, S1, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc] at hj ⊢
      refine ⟨⟨⟨by omega, by omega⟩, ?_⟩, fun hneg ↦ hj.2 ⟨⟨by omega, by omega⟩, ?_⟩⟩
      · have hsq : (-j) ^ 2 = j ^ 2 := neg_sq j
        omega
      · have hsq : (-j) ^ 2 = j ^ 2 := neg_sq j
        omega
    · simp [Int.natAbs_neg]
  have hsplit := Finset.sum_sdiff (f := fun j : ℤ ↦ regPartitionCount 4 (n - 2 * j.natAbs ^ 2)) hsub
  rw [← hsplit, Nat.even_add] at hev0
  have hev : Even (∑ j ∈ S1, regPartitionCount 4 (n - 2 * j.natAbs ^ 2)) := hev0.mp hev_diff
  have hsum_eq :
      (∑ j ∈ S1, regPartitionCount 4 (n - 2 * j.natAbs ^ 2)) =
      (∑ j ∈ S1, deEkCount 1 (n - 2 * j.natAbs ^ 2 + 1)) +
      (∑ j ∈ S1, deEkCount 1 (n - 2 * j.natAbs ^ 2)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [S1, Finset.mem_filter] at hj
    have hsq : (2 * j ^ 2 : ℤ) = (2 * j.natAbs ^ 2 : ℕ) := by
      push_cast; rw [sq_abs]
    have hrec := deE1Count_succ_add_deE1Count (n := n - 2 * j.natAbs ^ 2) (by omega)
    exact hrec.symm
  rw [hsum_eq] at hev
  obtain ⟨k, hk⟩ := hev
  have hk' : ((∑ j ∈ S1, deEkCount 1 (n - 2 * j.natAbs ^ 2 + 1) : ℕ) : ℤ) +
      ((∑ j ∈ S1, deEkCount 1 (n - 2 * j.natAbs ^ 2) : ℕ) : ℤ) = (k : ℤ) + (k : ℤ) := by
    exact_mod_cast hk
  rw [Nat.modEq_iff_dvd]
  exact ⟨((∑ j ∈ S1, deEkCount 1 (n - 2 * j.natAbs ^ 2) : ℕ) : ℤ) - (k : ℤ),
    by norm_num [Nat.cast_sum] at hk' ⊢; linarith⟩

/-! ### Parity of `reg_4(n)`, Concrete Special Cases, and Corollary 12 (`\ref{c12}`) -/

private lemma expand_two_phi_neg_zmod_two :
    expand 2 (NeZero.ne 2) (rescale (-1 : ZMod 2) (ramanujanPhi (ZMod 2))) = 1 := by
  ext n
  by_cases hn0 : n = 0
  · subst hn0; simp
  · by_cases h2 : 2 ∣ n
    · obtain ⟨m, rfl⟩ := h2
      have hm0 : m ≠ 0 := by omega
      rw [coeff_expand_mul, coeff_rescale, coeff_one, ite_eq_right hn0]
      by_cases hsq : IsSquare m
      · obtain ⟨k, rfl⟩ := hsq
        have hk0 : k ≠ 0 := by rintro rfl; simp at hm0
        rw [← sq, coeff_ramanujanPhi_sq (ZMod 2) hk0]
        have h2z : (2 : ZMod 2) = 0 := rfl
        rw [h2z, mul_zero]
      · rw [coeff_ramanujanPhi_eq_zero (ZMod 2) hsq, mul_zero]
    · rw [coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ h2, coeff_one, ite_eq_right hn0]

/-- In `(ZMod 2)⟦X⟧`, `regSeries (ZMod 2) 4 = ramanujanPsi (ZMod 2)`. -/
theorem regSeries_four_zmod_two :
    regSeries (ZMod 2) 4 = ramanujanPsi (ZMod 2) := by
  have h := regSeries_four_mul_expand_two_phi_neg (ZMod 2)
  rwa [expand_two_phi_neg_zmod_two, mul_one] at h

/-- `reg_4(n)` is odd if and only if `n` is a triangular number `T_j = j(j+1)/2`. -/
theorem regPartitionCount_four_odd_iff_triNum (n : ℕ) :
    Odd (regPartitionCount 4 n) ↔ ∃ j : ℕ, n = triNum j := by
  have hcoeff := congrArg (coeff n) regSeries_four_zmod_two
  rw [coeff_regSeries] at hcoeff
  have hchar : ((regPartitionCount 4 n : ZMod 2) = 1) ↔ Odd (regPartitionCount 4 n) := by
    rw [ZMod.natCast_eq_one_iff_odd]
  rw [← hchar, hcoeff]
  constructor
  · intro h1
    by_contra hno
    rw [coeff_ramanujanPsi_eq_zero (ZMod 2) fun j hj ↦ hno ⟨j, hj.symm⟩] at h1
    exact zero_ne_one h1
  · rintro ⟨j, rfl⟩
    exact coeff_ramanujanPsi_tri (ZMod 2) j

private lemma not_exists_triNum_of_lt_eight {n : ℕ}
    (hn0 : n ≠ 0) (hn1 : n ≠ 1) (hn3 : n ≠ 3) (hn6 : n ≠ 6) (hn8 : n < 10) :
    ¬ ∃ j : ℕ, n = triNum j := by
  rintro ⟨_ | _ | _ | _ | j, hj⟩
  · simp [triNum] at hj; omega
  · simp [triNum] at hj; omega
  · simp [triNum] at hj; omega
  · simp [triNum] at hj; omega
  · simp only [triNum] at hj
    have : 20 ≤ (j + 1 + 1 + 1 + 1) * (j + 1 + 1 + 1 + 1 + 1) := by nlinarith
    omega

/-- Concrete special cases of Theorem 10 `(i)` for `n = 2, 3, 4, 5, 6, 7`. -/
theorem theorem_ten_i_examples :
    deECount 0 + deECount 3 ≡ 0 [MOD 2] ∧
    deECount 1 + deECount 4 ≡ 1 [MOD 2] ∧
    deECount 2 + deECount 5 ≡ 0 [MOD 2] ∧
    deECount 3 + deECount 6 ≡ 0 [MOD 2] ∧
    deECount 4 + deECount 7 ≡ 1 [MOD 2] ∧
    deECount 5 + deECount 8 ≡ 0 [MOD 2] := by
  have h2 : deECount 0 + deECount 3 = regPartitionCount 4 2 := by
    have h := deECount_add_deECount_sub_three (n := 3) (by omega); rwa [add_comm] at h
  have h3 : deECount 1 + deECount 4 = regPartitionCount 4 3 := by
    have h := deECount_add_deECount_sub_three (n := 4) (by omega); rwa [add_comm] at h
  have h4 : deECount 2 + deECount 5 = regPartitionCount 4 4 := by
    have h := deECount_add_deECount_sub_three (n := 5) (by omega); rwa [add_comm] at h
  have h5 : deECount 3 + deECount 6 = regPartitionCount 4 5 := by
    have h := deECount_add_deECount_sub_three (n := 6) (by omega); rwa [add_comm] at h
  have h6 : deECount 4 + deECount 7 = regPartitionCount 4 6 := by
    have h := deECount_add_deECount_sub_three (n := 7) (by omega); rwa [add_comm] at h
  have h7 : deECount 5 + deECount 8 = regPartitionCount 4 7 := by
    have h := deECount_add_deECount_sub_three (n := 8) (by omega); rwa [add_comm] at h
  have heven : ∀ m : ℕ, (¬ ∃ j : ℕ, m = triNum j) → regPartitionCount 4 m ≡ 0 [MOD 2] := by
    intro m hm
    rw [Nat.modEq_zero_iff_dvd, ← even_iff_two_dvd, ← Nat.not_odd_iff_even,
      regPartitionCount_four_odd_iff_triNum]
    exact hm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h2.symm ▸ heven 2
      (not_exists_triNum_of_lt_eight (by omega) (by omega) (by omega) (by omega) (by omega))
  · exact h3.symm ▸ (by
      rw [Nat.ModEq, Nat.odd_iff.mp ((regPartitionCount_four_odd_iff_triNum 3).mpr ⟨2, rfl⟩)])
  · exact h4.symm ▸ heven 4
      (not_exists_triNum_of_lt_eight (by omega) (by omega) (by omega) (by omega) (by omega))
  · exact h5.symm ▸ heven 5
      (not_exists_triNum_of_lt_eight (by omega) (by omega) (by omega) (by omega) (by omega))
  · exact h6.symm ▸ (by
      rw [Nat.ModEq, Nat.odd_iff.mp ((regPartitionCount_four_odd_iff_triNum 6).mpr ⟨3, rfl⟩)])
  · exact h7.symm ▸ heven 7
      (not_exists_triNum_of_lt_eight (by omega) (by omega) (by omega) (by omega) (by omega))

/-- Concrete special cases of Theorem 10 `(ii)` for `n = 1, 2, 3, 4, 5, 6`. -/
theorem theorem_ten_ii_examples :
    deEkCount 1 1 + deEkCount 1 2 ≡ 1 [MOD 2] ∧
    deEkCount 1 2 + deEkCount 1 3 ≡ 0 [MOD 2] ∧
    deEkCount 1 3 + deEkCount 1 4 ≡ 1 [MOD 2] ∧
    deEkCount 1 4 + deEkCount 1 5 ≡ 0 [MOD 2] ∧
    deEkCount 1 5 + deEkCount 1 6 ≡ 0 [MOD 2] ∧
    deEkCount 1 6 + deEkCount 1 7 ≡ 1 [MOD 2] := by
  have hrec : ∀ m : ℕ, 1 ≤ m → deEkCount 1 m + deEkCount 1 (m + 1) = regPartitionCount 4 m := by
    intro m hm; rw [add_comm]; exact deE1Count_succ_add_deE1Count hm
  rw [hrec 1 (by omega), hrec 2 (by omega), hrec 3 (by omega), hrec 4 (by omega),
    hrec 5 (by omega), hrec 6 (by omega)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.ModEq, Nat.odd_iff.mp ((regPartitionCount_four_odd_iff_triNum 1).mpr ⟨1, rfl⟩)]
  · rw [Nat.modEq_zero_iff_dvd, ← even_iff_two_dvd, ← Nat.not_odd_iff_even,
      regPartitionCount_four_odd_iff_triNum]
    exact not_exists_triNum_of_lt_eight (by omega) (by omega) (by omega) (by omega) (by omega)
  · rw [Nat.ModEq, Nat.odd_iff.mp ((regPartitionCount_four_odd_iff_triNum 3).mpr ⟨2, rfl⟩)]
  · rw [Nat.modEq_zero_iff_dvd, ← even_iff_two_dvd, ← Nat.not_odd_iff_even,
      regPartitionCount_four_odd_iff_triNum]
    exact not_exists_triNum_of_lt_eight (by omega) (by omega) (by omega) (by omega) (by omega)
  · rw [Nat.modEq_zero_iff_dvd, ← even_iff_two_dvd, ← Nat.not_odd_iff_even,
      regPartitionCount_four_odd_iff_triNum]
    exact not_exists_triNum_of_lt_eight (by omega) (by omega) (by omega) (by omega) (by omega)
  · rw [Nat.ModEq, Nat.odd_iff.mp ((regPartitionCount_four_odd_iff_triNum 6).mpr ⟨3, rfl⟩)]

private lemma modEq_two_iff_even_add (a b : ℕ) : a ≡ b [MOD 2] ↔ Even (a + b) := by
  rw [Nat.modEq_iff_dvd]
  norm_num
  rw [← even_iff_two_dvd, ← Int.even_natCast, Nat.cast_add]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k + a, by linarith⟩
  · rintro ⟨k, hk⟩; exact ⟨k - a, by linarith⟩

/-- **Corollary 12 (`\ref{c12}`) `(i)`**: for `2 ≤ n`,
`DE_e(n + 1) ≡ DE_e(n - 2) (mod 2)` if and only if `n ≠ T_j` for all `j`. -/
theorem corollary_twelve_i {n : ℕ} (hn : 2 ≤ n) :
    (deECount (n + 1) ≡ deECount (n - 2) [MOD 2]) ↔ ∀ j : ℕ, n ≠ triNum j := by
  have hrec := deECount_add_deECount_sub_three (n := n + 1) (by omega)
  rw [show n + 1 - 1 = n by omega, show n + 1 - 3 = n - 2 by omega] at hrec
  rw [modEq_two_iff_even_add, hrec, ← Nat.not_odd_iff_even,
    regPartitionCount_four_odd_iff_triNum, not_exists]

/-- **Repaired Corollary 12 (`\ref{c12}`) `(ii)`**: for `1 ≤ n` (note `n = 0 = T_0` is excluded),
`DE_{e1}(n) ≡ DE_{e1}(n + 1) (mod 2)` if and only if `n ≠ T_j` for all `j`. -/
theorem corollary_twelve_ii_repaired {n : ℕ} (hn : 1 ≤ n) :
    (deEkCount 1 n ≡ deEkCount 1 (n + 1) [MOD 2]) ↔ ∀ j : ℕ, n ≠ triNum j := by
  have hrec := deE1Count_succ_add_deE1Count hn
  rw [add_comm] at hrec
  rw [modEq_two_iff_even_add, hrec, ← Nat.not_odd_iff_even,
    regPartitionCount_four_odd_iff_triNum, not_exists]

end Papers.arxiv_2602_15454
