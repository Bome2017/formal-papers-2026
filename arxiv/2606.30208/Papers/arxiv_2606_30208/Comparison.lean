module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George E. Andrews, Mohamed El Bachraoui,
   "On a two-color partition series and its companions", arXiv:2606.30208v1,
   https://arxiv.org/abs/2606.30208v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_30208.StrictOddPartitions

/-!
# Section 3 Examples and Comparison Between $T_o(q)$ and OEIS A344650

Concrete values $p_{\mathrm{odd}}(8) = 3$ and $a(4) = 3$, initial expansion
$A(q) = q + q^2 + 2 q^3 + 3 q^4 + O(q^5)$, and the Remark 4 coefficient comparison between
$T_o(q)$ and $q^{-1} A(q)$ through $q^{15}$ ($t_o(n) = a(n + 1)$ for $n \le 12$, with
$t_o(13) = 110 \ne 111 = a(14)$) for George E. Andrews and Mohamed El Bachraoui, *"On a two-color
partition series and its companions"* (`arXiv:2606.30208`), proved under standard Lean axioms.

## Main declarations

* `pdCount_one_eight`, `pdCount_three_eight`, `pOddCount_eight`, `a344650Count_four`,
  `a344650Count_zero`, `a344650Count_one`, `a344650Count_two`, `a344650Count_three`,
  `X_pow_five_dvd_ASeries_sub`: Section 3 small evaluations ($n = 8$) and $O(q^5)$ expansion of
  $A(q)$.
* `ASeriesShift`, `X_mul_ASeriesShift_eq`: formal quotient $q^{-1} A(q)$ in `R⟦X⟧`.
* `X_pow_sixteen_dvd_CSeries_sub`, `X_pow_seventeen_dvd_qPochInf_mul_ASeries_sub`,
  `X_pow_sixteen_dvd_qPochInf_mul_ASeriesShift_sub`: Remark 4 truncations through $q^{15}$.
* `X_pow_thirteen_dvd_qPochInf_mul_ASeriesShift_sub_CSeries`,
  `X_pow_thirteen_dvd_ASeriesShift_sub_ToSeries`, `toCount_eq_a344650Count_succ_of_le`,
  `coeff_thirteen_qPochInf_mul_ASeriesShift_ne_CSeries`, `toCount_thirteen`,
  `a344650Count_fourteen`, `toCount_thirteen_ne_a344650Count_fourteen`: agreement through $q^{12}$
  and first discrepancy at $q^{13}$ ($t_o(13) = 110$ vs. $a(14) = 111$).

## Source correspondence

Corresponds to `arXiv:2606.30208`, Section 3 (lines 384–393 and `rem:A344650-comparison` on
lines 408–423).
-/

public section

namespace Papers.arxiv_2606_30208

open PowerSeries QAnalogue

/-! ### Private Algebraic and Cutoff Helpers -/

section Helpers

private lemma coeff_eq_of_X_pow_dvd_sub {R : Type*} [CommRing R] {f g : R⟦X⟧} {d : ℕ}
    (h : (X : R⟦X⟧) ^ (d + 1) ∣ f - g) : coeff d f = coeff d g := by
  have h0 := X_pow_dvd_iff.mp h d (Nat.lt_succ_self d)
  rwa [map_sub, sub_eq_zero] at h0

private lemma cc_qPochhammer {R : Type*} [CommRing R] {a : R⟦X⟧} (q : R⟦X⟧)
    (ha : constantCoeff a = 0) (n : ℕ) : constantCoeff (qPochhammer a q n) = 1 := by
  rw [qPochhammer_def, map_prod]
  exact Finset.prod_eq_one fun i _ ↦ by rw [map_sub, map_one, map_mul, ha, zero_mul, sub_zero]

private lemma coeff_cutoff_eq_of_dvd {R : Type*} [CommRing R] (f : ℕ → R⟦X⟧) (B : ℕ → ℕ)
    (hB : ∀ d n, B d ≤ n → (X : R⟦X⟧) ^ (d + 1) ∣ f n) {d N : ℕ} (hd : B d ≤ N) :
    coeff d (PowerSeries.mk fun k ↦ coeff k (∑ n ∈ Finset.range (B k), f n)) =
      coeff d (∑ n ∈ Finset.range N, f n) := by
  have hzero : coeff d (∑ n ∈ Finset.range N \ Finset.range (B d), f n) = 0 := by
    rw [map_sum]; refine Finset.sum_eq_zero fun n hn ↦ ?_
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hn
    exact X_pow_dvd_iff.mp (hB d n (by omega)) d (Nat.lt_succ_self d)
  rw [coeff_mk, ← Finset.sum_sdiff (Finset.range_mono hd), map_add, hzero, zero_add]

private lemma coeff_sum_range_eq_of_dvd {R : Type*} [CommRing R] (f : ℕ → R⟦X⟧)
    (hB : ∀ d n, d + 1 ≤ n → (X : R⟦X⟧) ^ (d + 1) ∣ f n) {d N : ℕ} (hd : d + 1 ≤ N) :
    coeff d (∑ n ∈ Finset.range (d + 1), f n) = coeff d (∑ n ∈ Finset.range N, f n) := by
  have hzero : coeff d (∑ n ∈ Finset.range N \ Finset.range (d + 1), f n) = 0 := by
    rw [map_sum]; refine Finset.sum_eq_zero fun n hn ↦ ?_
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hn
    exact X_pow_dvd_iff.mp (hB d n (by omega)) d (Nat.lt_succ_self d)
  rw [← Finset.sum_sdiff (Finset.range_mono hd), map_add, hzero, zero_add]

private lemma two_mul_tri_nat (k : ℕ) : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))

private lemma two_mul_pent_nat (n : ℕ) : 2 * (n * (3 * n + 1) / 2) = n * (3 * n + 1) := by
  refine Nat.mul_div_cancel' ?_
  rcases Nat.even_or_odd n with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · exact ⟨q * (3 * (q + q) + 1), by ring⟩
  · exact ⟨(2 * q + 1) * (3 * q + 2), by ring⟩

private lemma le_pentagonal_half (n : ℕ) : n ≤ n * (3 * n + 1) / 2 := by
  rcases n with _ | m
  · simp
  · have h2 := two_mul_pent_nat (m + 1); nlinarith

private lemma oct_bound {d : ℕ} {m : ℤ} (hm : (d : ℤ) < |m|) :
    d + 1 ≤ (4 * m ^ 2 - m).toNat := by
  have h1 : (d : ℤ) + 1 ≤ |m| := by omega
  have h2 : |m| ≤ 4 * m ^ 2 - m := by
    rcases le_or_gt 0 m with hm0 | hm0
    · rw [abs_of_nonneg hm0]; nlinarith
    · rw [abs_of_neg hm0]; nlinarith
  omega

end Helpers

/-! ### Section 3 Example ($n = 8$) -/

section Section3Examples

/-- Small example $p_d(1, 8) = 1$. -/
theorem pdCount_one_eight : pdCount 1 8 = 1 := by
  have hstep : pdSeries ℤ 1 * (1 - X) = X := by
    have h := qPochhammer_mul_pdSeries ℤ 1
    simpa [qPochhammer_one, mul_comm] using h
  have hinv : (X : ℤ⟦X⟧) ^ 9 ∣ pdSeries ℤ 1 - (X * ∑ i ∈ Finset.range 8, X ^ i) := by
    have hmul : (1 - (X : ℤ⟦X⟧)) * (X * ∑ i ∈ Finset.range 8, X ^ i) = X * (1 - X ^ 8) := by
      have hg : (1 - (X : ℤ⟦X⟧)) * ∑ i ∈ Finset.range 8, X ^ i = 1 - X ^ 8 := by
        rw [← neg_sub (X : ℤ⟦X⟧) 1, neg_mul, mul_comm, geom_sum_mul, neg_sub]
      rw [mul_left_comm, hg]
    have hdiff : (1 - (X : ℤ⟦X⟧)) * (pdSeries ℤ 1 - X * ∑ i ∈ Finset.range 8, X ^ i) =
        X ^ 9 := by
      rw [mul_sub, mul_comm (1 - X), hstep, hmul]; ring
    have hcc : constantCoeff (1 - (X : ℤ⟦X⟧)) = 1 := by simp
    have hres := congrArg (invOfUnit (1 - (X : ℤ⟦X⟧)) 1 * ·) hdiff
    rw [← mul_assoc, invOfUnit_mul _ 1 hcc, one_mul] at hres
    rw [hres]
    exact dvd_mul_of_dvd_right dvd_rfl _
  have h8 := coeff_eq_of_X_pow_dvd_sub hinv
  rw [coeff_pdSeries] at h8
  have hr : coeff 8 ((X : ℤ⟦X⟧) * ∑ i ∈ Finset.range 8, X ^ i) = 1 := by
    rw [coeff_succ_X_mul, map_sum, Finset.sum_eq_single 7]
    · simp
    · intro b _ hb7; simp [coeff_X_pow, hb7.symm]
    · intro h7; exact absurd (Finset.mem_range.mpr (by omega)) h7
  rw [hr] at h8
  exact_mod_cast h8

/-- Small example $p_d(3, 8) = 2$. -/
theorem pdCount_three_eight : pdCount 3 8 = 2 := by
  have h3 := qPochhammer_mul_pdSeries ℤ 3
  have hpoch : qPochhammer (X : ℤ⟦X⟧) X 3 = (1 - X) * (1 - X ^ 2) * (1 - X ^ 3) := by
    rw [qPochhammer_succ_right, qPochhammer_succ_right, qPochhammer_one]; ring
  have hpoly : (X : ℤ⟦X⟧) ^ 3 ∣ (1 - X) * (1 - X ^ 2) * (1 - X ^ 3) * (1 + X + 2 * X ^ 2) - 1 :=
    ⟨X ^ 5 * (-2) + X ^ 4 + X ^ 3 * 2 + X ^ 2 * 2 - X - 3, by ring⟩
  have hpd_sub : (X : ℤ⟦X⟧) ^ 9 ∣ pdSeries ℤ 3 - X ^ 6 * (1 + X + 2 * X ^ 2) := by
    have hmul : qPochhammer (X : ℤ⟦X⟧) X 3 * (pdSeries ℤ 3 - X ^ 6 * (1 + X + 2 * X ^ 2)) =
        -(X ^ 6 * ((1 - X) * (1 - X ^ 2) * (1 - X ^ 3) * (1 + X + 2 * X ^ 2) - 1)) := by
      rw [mul_sub, h3, hpoch]; norm_num; ring
    have hd9 : (X : ℤ⟦X⟧) ^ 9 ∣
        qPochhammer (X : ℤ⟦X⟧) X 3 * (pdSeries ℤ 3 - X ^ 6 * (1 + X + 2 * X ^ 2)) := by
      rw [hmul, dvd_neg, show (9 : ℕ) = 6 + 3 by rfl, pow_add]
      exact mul_dvd_mul_left _ hpoly
    have hinv := dvd_mul_of_dvd_right hd9 (invOfUnit (qPochhammer (X : ℤ⟦X⟧) X 3) 1)
    rwa [← mul_assoc, invOfUnit_mul _ 1 (cc_qPochhammer X constantCoeff_X 3), one_mul] at hinv
  have h8 := coeff_eq_of_X_pow_dvd_sub hpd_sub
  rw [coeff_pdSeries, show (8 : ℕ) = 2 + 6 by rfl, coeff_X_pow_mul] at h8
  have hval : coeff 2 (1 + (X : ℤ⟦X⟧) + 2 * X ^ 2) = 2 := by
    simp [coeff_X_pow, coeff_X]
  rw [hval] at h8
  exact_mod_cast h8

/-- Section 3 example: $p_{\mathrm{odd}}(8) = 3$ (the partitions `(8)`, `(5,2,1)`, `(4,3,1)`). -/
theorem pOddCount_eight : pOddCount 8 = 3 := by
  rw [pOddCount_eq_sum_range, Finset.sum_range_succ', Finset.sum_range_succ']
  have hzero : ∑ r ∈ Finset.range 7, pdCount (2 * (r + 1 + 1) + 1) 8 = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    refine pdCount_eq_zero_of_lt_tri ?_
    have htri := two_mul_tri_nat (2 * (r + 1 + 1) + 1)
    nlinarith
  rw [hzero, zero_add, show 2 * 0 + 1 = 1 by rfl, show 2 * (0 + 1) + 1 = 3 by rfl,
    pdCount_one_eight, pdCount_three_eight]

/-- Section 3 example: $a(4) = p_{\mathrm{odd}}(8) = 3$. -/
theorem a344650Count_four : a344650Count 4 = 3 := by
  rw [a344650Count_eq_pOddCount, pOddCount_eight]

/-- Vanishing at index $0$: $a(0) = 0$. -/
@[simp, grind =] theorem a344650Count_zero : a344650Count 0 = 0 := by
  rw [a344650Count_def, mul_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  have hodd := (Finset.mem_filter.mp hp).2
  rw [Nat.Partition.partition_zero_parts p, Multiset.card_zero] at hodd
  exact Nat.not_odd_zero hodd

end Section3Examples

/-! ### Shifted Series $q^{-1} A(q)$ and Remark 4 Truncations -/

section Remark4Comparison

/-- Formal shifted series $q^{-1} A(q) = \sum_{n \ge 0} a(n + 1) q^n$ over `R⟦X⟧`. -/
noncomputable def ASeriesShift (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ coeff (n + 1) (ASeries R)

theorem ASeriesShift_def (R : Type*) [CommRing R] :
    ASeriesShift R = PowerSeries.mk fun n ↦ coeff (n + 1) (ASeries R) := by rfl

@[simp, grind =] theorem coeff_ASeriesShift (R : Type*) [CommRing R] (n : ℕ) :
    coeff n (ASeriesShift R) = (a344650Count (n + 1) : R) := by
  rw [ASeriesShift_def, coeff_mk, coeff_ASeries]

theorem map_ASeriesShift {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (ASeriesShift R) = ASeriesShift S := by
  ext n; simp

/-- Multiplication by `q` recovers `A(q)`: $q \cdot (q^{-1} A(q)) = A(q)$. -/
theorem X_mul_ASeriesShift_eq (R : Type*) [CommRing R] :
    (X : R⟦X⟧) * ASeriesShift R = ASeries R := by
  ext n
  rcases n with _ | n
  · rw [coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_X, zero_mul,
      coeff_ASeries, a344650Count_zero, Nat.cast_zero]
  · rw [coeff_succ_X_mul, coeff_ASeriesShift, coeff_ASeries]

private lemma X_pow_seventeen_dvd_qPochInf_sub :
    (X : ℤ⟦X⟧) ^ 17 ∣ qPochInf X X - (1 - X - X ^ 2 + X ^ 5 + X ^ 7 - X ^ 12 - X ^ 15) := by
  rw [X_pow_dvd_iff]; intro d hd
  rw [map_sub, qPochInf_X_eq_sum_pentagonal ℤ, sub_eq_zero]
  let fQ : ℕ → ℤ⟦X⟧ :=
    fun n ↦ (-1 : ℤ⟦X⟧) ^ n * X ^ (n * (3 * n + 1) / 2) * (1 - X ^ (2 * n + 1))
  have hfQ : ∀ e n, e + 1 ≤ n → (X : ℤ⟦X⟧) ^ (e + 1) ∣ fQ n := fun e n hn ↦
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (pow_dvd_pow X (hn.trans (le_pentagonal_half n))) _) _
  rw [coeff_cutoff_eq_of_dvd fQ (· + 1) hfQ (N := 17) (by omega)]
  rw [show Finset.range 17 = Finset.range 4 ∪ Finset.Ico 4 17 by
    ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega,
    Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega), map_add]
  have htail : coeff d (∑ n ∈ Finset.Ico 4 17, fQ n) = 0 := by
    refine X_pow_dvd_iff.mp (Finset.dvd_sum fun n hn ↦ ?_) d hd
    rw [Finset.mem_Ico] at hn
    have hge : 17 ≤ n * (3 * n + 1) / 2 := by have h2 := two_mul_pent_nat n; nlinarith
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow X hge) _) _
  rw [htail, add_zero]
  have hsum4 : ∑ n ∈ Finset.range 4, fQ n =
      (1 - X - X ^ 2 + X ^ 5 + X ^ 7 - X ^ 12 - X ^ 15) + X ^ 22 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    dsimp only [fQ]
    norm_num; ring
  have hx22 : coeff d ((X : ℤ⟦X⟧) ^ 22) = 0 := by simp [coeff_X_pow, show d ≠ 22 by omega]
  rw [hsum4, map_add, hx22, add_zero]

/-- Remark 4 truncation of $C(q) = 1 + q^5 - q^6 + q^{11} + q^{14} - q^{15} + O(q^{16})$. -/
theorem X_pow_sixteen_dvd_CSeries_sub (R : Type*) [CommRing R] :
    (X : R⟦X⟧) ^ 16 ∣ CSeries R - (1 + X ^ 5 - X ^ 6 + X ^ 11 + X ^ 14 - X ^ 15) := by
  suffices hZ : (X : ℤ⟦X⟧) ^ 16 ∣
      CSeries ℤ - (1 + X ^ 5 - X ^ 6 + X ^ 11 + X ^ 14 - X ^ 15) by
    obtain ⟨w, hw⟩ := hZ
    refine ⟨PowerSeries.map (Int.castRingHom R) w, ?_⟩
    have hm := congrArg (PowerSeries.map (Int.castRingHom R)) hw
    simpa [map_CSeries] using hm
  have hevenP : (X : ℤ⟦X⟧) ^ 16 ∣ cEvenPentSeries ℤ - (1 - X + X ^ 7 - X ^ 12) := by
    rw [X_pow_dvd_iff]; intro d hd
    rw [map_sub, coeff_cEvenPentSeries, sub_eq_zero]
    let g : ℕ → ℤ⟦X⟧ := fun n ↦ (X : ℤ⟦X⟧) ^ (6 * n ^ 2 + n) * (1 - X ^ (4 * n + 1))
    rw [coeff_sum_range_eq_of_dvd g
      (fun e n hn ↦ dvd_mul_of_dvd_left (pow_dvd_pow X (by nlinarith)) _) (N := 16) (by omega)]
    rw [show Finset.range 16 = Finset.range 2 ∪ Finset.Ico 2 16 by
      ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega), map_add]
    have htail : coeff d (∑ n ∈ Finset.Ico 2 16, g n) = 0 := by
      refine X_pow_dvd_iff.mp (Finset.dvd_sum fun n hn ↦ ?_) d hd
      rw [Finset.mem_Ico] at hn
      exact dvd_mul_of_dvd_left (pow_dvd_pow X (by nlinarith)) _
    rw [htail, add_zero, Finset.sum_range_succ, Finset.sum_range_one]
    dsimp only [g]; ring_nf
  have hoddT : (X : ℤ⟦X⟧) ^ 16 ∣ cOddTriSeries ℤ - (1 + X ^ 5 + X ^ 14) := by
    rw [X_pow_dvd_iff]; intro d hd
    rw [map_sub, coeff_cOddTriSeries, sub_eq_zero]
    let g : ℕ → ℤ⟦X⟧ := fun n ↦ (X : ℤ⟦X⟧) ^ (2 * n ^ 2 + 3 * n)
    rw [coeff_sum_range_eq_of_dvd g
      (fun e n hn ↦ pow_dvd_pow X (by nlinarith)) (N := 16) (by omega)]
    rw [show Finset.range 16 = Finset.range 3 ∪ Finset.Ico 3 16 by
      ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega), map_add]
    have htail : coeff d (∑ n ∈ Finset.Ico 3 16, g n) = 0 := by
      refine X_pow_dvd_iff.mp (Finset.dvd_sum fun n hn ↦ ?_) d hd
      rw [Finset.mem_Ico] at hn; exact pow_dvd_pow X (by nlinarith)
    rw [htail, add_zero, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    dsimp only [g]; ring_nf
  have hoddP : (X : ℤ⟦X⟧) ^ 16 ∣ cOddPentSeries ℤ - (X - X ^ 4 + X ^ 14) := by
    rw [X_pow_dvd_iff]; intro d hd
    rw [map_sub, coeff_cOddPentSeries, sub_eq_zero]
    let g : ℕ → ℤ⟦X⟧ := fun n ↦ (X : ℤ⟦X⟧) ^ (6 * n ^ 2 + 7 * n + 1) * (1 - X ^ (4 * n + 3))
    rw [coeff_sum_range_eq_of_dvd g
      (fun e n hn ↦ dvd_mul_of_dvd_left (pow_dvd_pow X (by nlinarith)) _) (N := 16) (by omega)]
    rw [show Finset.range 16 = Finset.range 2 ∪ Finset.Ico 2 16 by
      ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega), map_add]
    have htail : coeff d (∑ n ∈ Finset.Ico 2 16, g n) = 0 := by
      refine X_pow_dvd_iff.mp (Finset.dvd_sum fun n hn ↦ ?_) d hd
      rw [Finset.mem_Ico] at hn
      exact dvd_mul_of_dvd_left (pow_dvd_pow X (by nlinarith)) _
    rw [htail, add_zero, Finset.sum_range_succ, Finset.sum_range_one]
    dsimp only [g]
    have hexp21 : coeff d ((X : ℤ⟦X⟧) ^ 21) = 0 := by
      simp [coeff_X_pow, show d ≠ 21 by omega]
    rw [show (X : ℤ⟦X⟧) ^ (6 * 0 ^ 2 + 7 * 0 + 1) * (1 - X ^ (4 * 0 + 3)) +
        (X : ℤ⟦X⟧) ^ (6 * 1 ^ 2 + 7 * 1 + 1) * (1 - X ^ (4 * 1 + 3)) =
      (X - X ^ 4 + X ^ 14) - X ^ 21 by ring, map_sub, hexp21, sub_zero]
  have hevenT : (X : ℤ⟦X⟧) ^ 16 ∣ cEvenTriSeries ℤ - (1 + X ^ 3 + X ^ 10) := by
    rw [X_pow_dvd_iff]; intro d hd
    rw [map_sub, coeff_cEvenTriSeries, sub_eq_zero]
    let g : ℕ → ℤ⟦X⟧ := fun n ↦ (X : ℤ⟦X⟧) ^ (2 * n ^ 2 + n)
    rw [coeff_sum_range_eq_of_dvd g
      (fun e n hn ↦ pow_dvd_pow X (by nlinarith)) (N := 16) (by omega)]
    rw [show Finset.range 16 = Finset.range 3 ∪ Finset.Ico 3 16 by
      ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega), map_add]
    have htail : coeff d (∑ n ∈ Finset.Ico 3 16, g n) = 0 := by
      refine X_pow_dvd_iff.mp (Finset.dvd_sum fun n hn ↦ ?_) d hd
      rw [Finset.mem_Ico] at hn; exact pow_dvd_pow X (by nlinarith)
    rw [htail, add_zero, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    dsimp only [g]; ring_nf
  have hp1 : (X : ℤ⟦X⟧) ^ 16 ∣ cEvenPentSeries ℤ * cOddTriSeries ℤ -
      (1 - X + X ^ 7 - X ^ 12) * (1 + X ^ 5 + X ^ 14) := by
    rw [show cEvenPentSeries ℤ * cOddTriSeries ℤ -
        (1 - X + X ^ 7 - X ^ 12) * (1 + X ^ 5 + X ^ 14) =
      (cEvenPentSeries ℤ - (1 - X + X ^ 7 - X ^ 12)) * cOddTriSeries ℤ +
        (1 - X + X ^ 7 - X ^ 12) * (cOddTriSeries ℤ - (1 + X ^ 5 + X ^ 14)) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hevenP _) (dvd_mul_of_dvd_right hoddT _)
  have hp2 : (X : ℤ⟦X⟧) ^ 16 ∣ cOddPentSeries ℤ * cEvenTriSeries ℤ -
      (X - X ^ 4 + X ^ 14) * (1 + X ^ 3 + X ^ 10) := by
    rw [show cOddPentSeries ℤ * cEvenTriSeries ℤ -
        (X - X ^ 4 + X ^ 14) * (1 + X ^ 3 + X ^ 10) =
      (cOddPentSeries ℤ - (X - X ^ 4 + X ^ 14)) * cEvenTriSeries ℤ +
        (X - X ^ 4 + X ^ 14) * (cEvenTriSeries ℤ - (1 + X ^ 3 + X ^ 10)) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hoddP _) (dvd_mul_of_dvd_right hevenT _)
  have hpoly : (X : ℤ⟦X⟧) ^ 16 ∣
      (1 - X + X ^ 7 - X ^ 12) * (1 + X ^ 5 + X ^ 14) +
        (X - X ^ 4 + X ^ 14) * (1 + X ^ 3 + X ^ 10) -
        (1 + X ^ 5 - X ^ 6 + X ^ 11 + X ^ 14 - X ^ 15) :=
    ⟨X ^ 5 + X ^ 8 - X ^ 10, by ring⟩
  rw [CSeries_eq_parity_split ℤ,
    show cEvenPentSeries ℤ * cOddTriSeries ℤ + cOddPentSeries ℤ * cEvenTriSeries ℤ -
        (1 + X ^ 5 - X ^ 6 + X ^ 11 + X ^ 14 - X ^ 15) =
      (cEvenPentSeries ℤ * cOddTriSeries ℤ - (1 - X + X ^ 7 - X ^ 12) * (1 + X ^ 5 + X ^ 14)) +
        (cOddPentSeries ℤ * cEvenTriSeries ℤ - (X - X ^ 4 + X ^ 14) * (1 + X ^ 3 + X ^ 10)) +
        ((1 - X + X ^ 7 - X ^ 12) * (1 + X ^ 5 + X ^ 14) +
          (X - X ^ 4 + X ^ 14) * (1 + X ^ 3 + X ^ 10) -
          (1 + X ^ 5 - X ^ 6 + X ^ 11 + X ^ 14 - X ^ 15)) by ring]
  exact dvd_add (dvd_add hp1 hp2) hpoly

/-- Remark 4 truncation of $(q; q)_\infty A(q)$ modulo $q^{17}$. -/
theorem X_pow_seventeen_dvd_qPochInf_mul_ASeries_sub (R : Type*) [CommRing R] :
    (X : R⟦X⟧) ^ 17 ∣ qPochInf (X : R⟦X⟧) X * ASeries R -
      X * (1 + X ^ 5 - X ^ 6 + X ^ 11 + X ^ 13 + X ^ 14 - X ^ 15) := by
  suffices hZ : (X : ℤ⟦X⟧) ^ 17 ∣ qPochInf (X : ℤ⟦X⟧) X * ASeries ℤ -
      X * (1 + X ^ 5 - X ^ 6 + X ^ 11 + X ^ 13 + X ^ 14 - X ^ 15) by
    obtain ⟨w, hw⟩ := hZ
    refine ⟨PowerSeries.map (Int.castRingHom R) w, ?_⟩
    have hm := congrArg (PowerSeries.map (Int.castRingHom R)) hw
    simpa [map_qPochInf, map_ASeries] using hm
  have hoct : (X : ℤ⟦X⟧) ^ 17 ∣ octagonalTheta ℤ - (1 + X ^ 3 + X ^ 5 + X ^ 14) := by
    rw [X_pow_dvd_iff]; intro d hd
    rw [map_sub, coeff_octagonalTheta, sub_eq_zero]
    let g : ℤ → ℤ⟦X⟧ := fun m ↦ (X : ℤ⟦X⟧) ^ (4 * m ^ 2 - m).toNat
    have hd_all : coeff d (∑ m ∈ Finset.Icc (-(d : ℤ)) d, g m) =
        coeff d (∑ m ∈ Finset.Icc (-1 : ℤ) 2 ∩ Finset.Icc (-(d : ℤ)) d, g m) := by
      rw [← Finset.sum_sdiff (Finset.inter_subset_right (s₁ := Finset.Icc (-1 : ℤ) 2)
          (s₂ := Finset.Icc (-(d : ℤ)) d)), map_add, add_eq_right, map_sum]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_Icc, Finset.mem_Icc, not_and] at hm
      have hm_not : ¬ (-1 ≤ m ∧ m ≤ 2) := fun hc ↦ hm.2 hc hm.1
      have hge17 : 17 ≤ (4 * m ^ 2 - m).toNat := by
        rcases show m ≤ -2 ∨ 3 ≤ m by omega with hm2 | hm3
        · have : 18 ≤ 4 * m ^ 2 - m := by nlinarith
          omega
        · have : 33 ≤ 4 * m ^ 2 - m := by nlinarith
          omega
      exact X_pow_dvd_iff.mp (pow_dvd_pow (X : ℤ⟦X⟧) hge17) d hd
    have hd_main : coeff d (∑ m ∈ Finset.Icc (-1 : ℤ) 2, g m) =
        coeff d (∑ m ∈ Finset.Icc (-1 : ℤ) 2 ∩ Finset.Icc (-(d : ℤ)) d, g m) := by
      rw [← Finset.sum_sdiff (Finset.inter_subset_left (s₁ := Finset.Icc (-1 : ℤ) 2)
          (s₂ := Finset.Icc (-(d : ℤ)) d)), map_add, add_eq_right, map_sum]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [Finset.mem_sdiff, Finset.mem_inter, not_and] at hm
      have hnot_d : m ∉ Finset.Icc (-(d : ℤ)) d := fun hc ↦ hm.2 hm.1 hc
      have hgt : (d : ℤ) < |m| := by
        rw [Finset.mem_Icc] at hnot_d
        rcases le_or_gt 0 m with hm0 | hm0
        · rw [abs_of_nonneg hm0]; omega
        · rw [abs_of_neg hm0]; omega
      exact X_pow_dvd_iff.mp (pow_dvd_pow (X : ℤ⟦X⟧) (oct_bound hgt)) d (Nat.lt_succ_self d)
    rw [hd_all, ← hd_main]
    have hsum_oct : ∑ m ∈ Finset.Icc (-1 : ℤ) 2, g m = 1 + X ^ 3 + X ^ 5 + X ^ 14 := by
      have hlist : Finset.Icc (-1 : ℤ) 2 = ({-1, 0, 1, 2} : Finset ℤ) := by decide
      rw [hlist]
      simp [g]
      ring
    rw [hsum_oct]
  have halt : (X : ℤ⟦X⟧) ^ 17 ∣ altSquareSeries ℤ - (X - X ^ 4 + X ^ 9 - X ^ 16) := by
    rw [X_pow_dvd_iff]; intro d hd
    rw [map_sub, coeff_altSquareSeries, sub_eq_zero]
    let h : ℕ → ℤ⟦X⟧ := fun m ↦ (-1 : ℤ⟦X⟧) ^ (m - 1) * (X : ℤ⟦X⟧) ^ (m ^ 2)
    have hd_all : coeff d (∑ m ∈ Finset.Icc 1 d, h m) =
        coeff d (∑ m ∈ Finset.Icc 1 4 ∩ Finset.Icc 1 d, h m) := by
      rw [← Finset.sum_sdiff (Finset.inter_subset_right (s₁ := Finset.Icc 1 4)
          (s₂ := Finset.Icc 1 d)), map_add, add_eq_right, map_sum]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_Icc, Finset.mem_Icc, not_and] at hm
      have hm5 : 5 ≤ m := by omega
      have h25 : 17 ≤ m ^ 2 := by nlinarith
      exact X_pow_dvd_iff.mp (dvd_mul_of_dvd_right (pow_dvd_pow (X : ℤ⟦X⟧) h25) _) d hd
    have hd_main : coeff d (∑ m ∈ Finset.Icc 1 4, h m) =
        coeff d (∑ m ∈ Finset.Icc 1 4 ∩ Finset.Icc 1 d, h m) := by
      rw [← Finset.sum_sdiff (Finset.inter_subset_left (s₁ := Finset.Icc 1 4)
          (s₂ := Finset.Icc 1 d)), map_add, add_eq_right, map_sum]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_Icc, Finset.mem_Icc, not_and] at hm
      have hdm : d + 1 ≤ m := by omega
      have hsq : d + 1 ≤ m ^ 2 := by nlinarith
      exact X_pow_dvd_iff.mp (dvd_mul_of_dvd_right (pow_dvd_pow (X : ℤ⟦X⟧) hsq) _) d
        (Nat.lt_succ_self d)
    rw [hd_all, ← hd_main]
    have hsum_alt : ∑ m ∈ Finset.Icc 1 4, h m = X - X ^ 4 + X ^ 9 - X ^ 16 := by
      have hlist : Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) := by decide
      rw [hlist]
      simp [h]
      ring
    rw [hsum_alt]
  have hpoly : (X : ℤ⟦X⟧) ^ 17 ∣
      (1 + X ^ 3 + X ^ 5 + X ^ 14) * (X - X ^ 4 + X ^ 9 - X ^ 16) -
        X * (1 + X ^ 5 - X ^ 6 + X ^ 11 + X ^ 13 + X ^ 14 - X ^ 15) :=
    ⟨-(X ^ 13) + X ^ 6 - X ^ 4 - X ^ 2 - X, by ring⟩
  rw [qPochInf_mul_ASeries_eq ℤ,
    show octagonalTheta ℤ * altSquareSeries ℤ -
        X * (1 + X ^ 5 - X ^ 6 + X ^ 11 + X ^ 13 + X ^ 14 - X ^ 15) =
      (octagonalTheta ℤ - (1 + X ^ 3 + X ^ 5 + X ^ 14)) * altSquareSeries ℤ +
        (1 + X ^ 3 + X ^ 5 + X ^ 14) * (altSquareSeries ℤ - (X - X ^ 4 + X ^ 9 - X ^ 16)) +
        ((1 + X ^ 3 + X ^ 5 + X ^ 14) * (X - X ^ 4 + X ^ 9 - X ^ 16) -
          X * (1 + X ^ 5 - X ^ 6 + X ^ 11 + X ^ 13 + X ^ 14 - X ^ 15)) by ring]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left hoct _) (dvd_mul_of_dvd_right halt _)) hpoly

/-- Remark 4 truncation of $\frac{(q; q)_\infty}{q} A(q)$ modulo $q^{16}$. -/
theorem X_pow_sixteen_dvd_qPochInf_mul_ASeriesShift_sub (R : Type*) [CommRing R] :
    (X : R⟦X⟧) ^ 16 ∣ qPochInf (X : R⟦X⟧) X * ASeriesShift R -
      (1 + X ^ 5 - X ^ 6 + X ^ 11 + X ^ 13 + X ^ 14 - X ^ 15) := by
  have h17 := X_pow_seventeen_dvd_qPochInf_mul_ASeries_sub R
  rw [X_pow_dvd_iff] at h17 ⊢
  intro d hd
  have hcoeff := h17 (d + 1) (by omega)
  rw [map_sub, sub_eq_zero] at hcoeff ⊢
  rwa [← X_mul_ASeriesShift_eq R, mul_left_comm, coeff_succ_X_mul, coeff_succ_X_mul] at hcoeff

/-- Remark 4 initial expansion $A(q) = q + q^2 + 2 q^3 + 3 q^4 + O(q^5)$ over `R⟦X⟧`. -/
theorem X_pow_five_dvd_ASeries_sub (R : Type*) [CommRing R] :
    (X : R⟦X⟧) ^ 5 ∣ ASeries R - (X + X ^ 2 + 2 * X ^ 3 + 3 * X ^ 4) := by
  suffices hZ : (X : ℤ⟦X⟧) ^ 5 ∣ ASeries ℤ - (X + X ^ 2 + 2 * X ^ 3 + 3 * X ^ 4) by
    obtain ⟨w, hw⟩ := hZ
    refine ⟨PowerSeries.map (Int.castRingHom R) w, ?_⟩
    have hm := congrArg (PowerSeries.map (Int.castRingHom R)) hw
    simpa [map_ASeries, map_ofNat] using hm
  set Q₀ : ℤ⟦X⟧ := 1 - X - X ^ 2 + X ^ 5 + X ^ 7 - X ^ 12 - X ^ 15
  set A₄ : ℤ⟦X⟧ := X + X ^ 2 + 2 * X ^ 3 + 3 * X ^ 4
  set R₀ : ℤ⟦X⟧ := X * (1 + X ^ 5 - X ^ 6 + X ^ 11 + X ^ 13 + X ^ 14 - X ^ 15)
  have hQ5 : (X : ℤ⟦X⟧) ^ 5 ∣ qPochInf (X : ℤ⟦X⟧) X - Q₀ :=
    dvd_trans (pow_dvd_pow X (by omega : 5 ≤ 17)) X_pow_seventeen_dvd_qPochInf_sub
  have hR5 : (X : ℤ⟦X⟧) ^ 5 ∣ qPochInf (X : ℤ⟦X⟧) X * ASeries ℤ - R₀ :=
    dvd_trans (pow_dvd_pow X (by omega : 5 ≤ 17)) (X_pow_seventeen_dvd_qPochInf_mul_ASeries_sub ℤ)
  have hpoly : (X : ℤ⟦X⟧) ^ 5 ∣ Q₀ * A₄ - R₀ := by
    refine ⟨-3 * X ^ 14 - 2 * X ^ 13 - X ^ 12 - 3 * X ^ 11 - 3 * X ^ 10 - 2 * X ^ 9 - X ^ 8 -
      X ^ 7 + 3 * X ^ 6 + 2 * X ^ 5 + 4 * X ^ 4 + 3 * X ^ 3 + 2 * X ^ 2 - 3 * X - 5, ?_⟩
    dsimp only [Q₀, A₄, R₀]; ring
  have hmul : (X : ℤ⟦X⟧) ^ 5 ∣ qPochInf (X : ℤ⟦X⟧) X * (ASeries ℤ - A₄) := by
    rw [show qPochInf (X : ℤ⟦X⟧) X * (ASeries ℤ - A₄) =
      (qPochInf X X * ASeries ℤ - R₀) - ((qPochInf X X - Q₀) * A₄ + (Q₀ * A₄ - R₀)) by ring]
    exact dvd_sub hR5 (dvd_add (dvd_mul_of_dvd_left hQ5 A₄) hpoly)
  have hinv := dvd_mul_of_dvd_right hmul (invOfUnit (qPochInf (X : ℤ⟦X⟧) X) 1)
  rwa [← mul_assoc, invOfUnit_mul _ 1 (by simp), one_mul] at hinv

/-- Section 3 small value $a(1) = 1$. -/
theorem a344650Count_one : a344650Count 1 = 1 := by
  have h := coeff_eq_of_X_pow_dvd_sub (dvd_trans (pow_dvd_pow X (by omega : 2 ≤ 5))
    (X_pow_five_dvd_ASeries_sub ℤ))
  rw [coeff_ASeries] at h
  have hr : coeff 1 ((X : ℤ⟦X⟧) + X ^ 2 + 2 * X ^ 3 + 3 * X ^ 4) = 1 := by
    simp [coeff_X_pow, coeff_X]
  rw [hr] at h
  exact_mod_cast h

/-- Section 3 small value $a(2) = 1$. -/
theorem a344650Count_two : a344650Count 2 = 1 := by
  have h := coeff_eq_of_X_pow_dvd_sub (dvd_trans (pow_dvd_pow X (by omega : 3 ≤ 5))
    (X_pow_five_dvd_ASeries_sub ℤ))
  rw [coeff_ASeries] at h
  have hr : coeff 2 ((X : ℤ⟦X⟧) + X ^ 2 + 2 * X ^ 3 + 3 * X ^ 4) = 1 := by
    simp [coeff_X_pow, coeff_X]
  rw [hr] at h
  exact_mod_cast h

/-- Section 3 small value $a(3) = 2$. -/
theorem a344650Count_three : a344650Count 3 = 2 := by
  have h := coeff_eq_of_X_pow_dvd_sub (dvd_trans (pow_dvd_pow X (by omega : 4 ≤ 5))
    (X_pow_five_dvd_ASeries_sub ℤ))
  rw [coeff_ASeries] at h
  have hr : coeff 3 ((X : ℤ⟦X⟧) + X ^ 2 + 2 * X ^ 3 + 3 * X ^ 4) = 2 := by
    simp [coeff_X_pow, coeff_X]
  rw [hr] at h
  exact_mod_cast h

/-- Remark 4: $\frac{(q; q)_\infty}{q} A(q)$ and $C(q)$ agree through $q^{12}$ and differ by
$q^{13} + O(q^{16})$. -/
theorem X_pow_sixteen_dvd_qPochInf_mul_ASeriesShift_sub_CSeries_sub (R : Type*) [CommRing R] :
    (X : R⟦X⟧) ^ 16 ∣ (qPochInf (X : R⟦X⟧) X * ASeriesShift R - CSeries R) - X ^ 13 := by
  have hA := X_pow_sixteen_dvd_qPochInf_mul_ASeriesShift_sub R
  have hC := X_pow_sixteen_dvd_CSeries_sub R
  rw [show (qPochInf (X : R⟦X⟧) X * ASeriesShift R - CSeries R) - X ^ 13 =
    (qPochInf X X * ASeriesShift R - (1 + X ^ 5 - X ^ 6 + X ^ 11 + X ^ 13 + X ^ 14 - X ^ 15)) -
      (CSeries R - (1 + X ^ 5 - X ^ 6 + X ^ 11 + X ^ 14 - X ^ 15)) by ring]
  exact dvd_sub hA hC

/-- Remark 4: $(q; q)_\infty \cdot q^{-1} A(q) \equiv C(q) \pmod{q^{13}}$ over any commutative ring
`R`. -/
theorem X_pow_thirteen_dvd_qPochInf_mul_ASeriesShift_sub_CSeries (R : Type*) [CommRing R] :
    (X : R⟦X⟧) ^ 13 ∣ qPochInf (X : R⟦X⟧) X * ASeriesShift R - CSeries R := by
  have h16 := X_pow_sixteen_dvd_qPochInf_mul_ASeriesShift_sub_CSeries_sub R
  have h13 : (X : R⟦X⟧) ^ 13 ∣ (qPochInf X X * ASeriesShift R - CSeries R) - X ^ 13 :=
    dvd_trans (pow_dvd_pow X (by omega : 13 ≤ 16)) h16
  rw [← sub_add_cancel (qPochInf (X : R⟦X⟧) X * ASeriesShift R - CSeries R) ((X : R⟦X⟧) ^ 13)]
  exact dvd_add h13 dvd_rfl

/-- Remark 4: $[q^{13}]\bigl(\frac{(q; q)_\infty}{q} A(q)\bigr) = [q^{13}] C(q) + 1$, so the two
series first differ at $q^{13}$ (over `ℤ`, $1 \ne 0$). -/
theorem coeff_thirteen_qPochInf_mul_ASeriesShift_ne_CSeries :
    coeff 13 (qPochInf (X : ℤ⟦X⟧) X * ASeriesShift ℤ) ≠ coeff 13 (CSeries ℤ) := by
  have h := coeff_eq_of_X_pow_dvd_sub (dvd_trans (pow_dvd_pow X (by omega : 14 ≤ 16))
    (X_pow_sixteen_dvd_qPochInf_mul_ASeriesShift_sub_CSeries_sub ℤ))
  simp only [map_sub, coeff_X_pow_self] at h
  intro heq
  rw [heq, sub_self] at h
  norm_num at h

/-- Remark 4: $q^{-1} A(q) \equiv T_o(q) \pmod{q^{13}}$ over any commutative ring `R`. -/
theorem X_pow_thirteen_dvd_ASeriesShift_sub_ToSeries (R : Type*) [CommRing R] :
    (X : R⟦X⟧) ^ 13 ∣ ASeriesShift R - ToSeries R := by
  have hmul : (X : R⟦X⟧) ^ 13 ∣ qPochInf (X : R⟦X⟧) X * (ASeriesShift R - ToSeries R) := by
    rw [mul_sub, ← CSeries_def]
    exact X_pow_thirteen_dvd_qPochInf_mul_ASeriesShift_sub_CSeries R
  have hinv := dvd_mul_of_dvd_right hmul (invOfUnit (qPochInf (X : R⟦X⟧) X) 1)
  rwa [← mul_assoc, invOfUnit_mul _ 1 (by simp), one_mul] at hinv

/-- Remark 4: $t_o(n) = a(n + 1)$ for every $n \le 12$. -/
theorem toCount_eq_a344650Count_succ_of_le {n : ℕ} (hn : n ≤ 12) :
    toCount n = a344650Count (n + 1) := by
  have h13 := X_pow_dvd_iff.mp (X_pow_thirteen_dvd_ASeriesShift_sub_ToSeries ℤ) n (by omega)
  rw [map_sub, sub_eq_zero, coeff_ASeriesShift, ← natCast_toCount] at h13
  exact_mod_cast h13.symm

/-- Remark 4: $a(14) = t_o(13) + 1$. -/
theorem a344650Count_fourteen_eq_toCount_thirteen_add_one : a344650Count 14 = toCount 13 + 1 := by
  obtain ⟨w, hw⟩ := X_pow_thirteen_dvd_ASeriesShift_sub_ToSeries ℤ
  have h16 := X_pow_sixteen_dvd_qPochInf_mul_ASeriesShift_sub_CSeries_sub ℤ
  rw [CSeries_def ℤ, ← mul_sub, hw,
    show qPochInf (X : ℤ⟦X⟧) X * (X ^ 13 * w) - X ^ 13 =
      X ^ 13 * (qPochInf X X * w - 1) by ring] at h16
  have hd1 : (X : ℤ⟦X⟧) ^ 14 ∣ X ^ 13 * (qPochInf X X * w - 1) :=
    dvd_trans (pow_dvd_pow X (by omega : 14 ≤ 16)) h16
  have hcc : constantCoeff (qPochInf (X : ℤ⟦X⟧) X * w - 1) = 0 := by
    have hcoeff := X_pow_dvd_iff.mp hd1 (0 + 13) (by omega)
    rwa [coeff_X_pow_mul, coeff_zero_eq_constantCoeff_apply] at hcoeff
  rw [map_sub, map_one, sub_eq_zero, map_mul, constantCoeff_qPochInf, constantCoeff_X,
    sub_zero, one_mul] at hcc
  have hdiff : coeff 13 (ASeriesShift ℤ - ToSeries ℤ) = 1 := by
    rw [hw]
    change coeff (0 + 13) ((X : ℤ⟦X⟧) ^ 13 * w) = 1
    rw [coeff_X_pow_mul, coeff_zero_eq_constantCoeff_apply, hcc]
  rw [map_sub, coeff_ASeriesShift, ← natCast_toCount] at hdiff
  change (a344650Count 14 : ℤ) - (toCount 13 : ℤ) = 1 at hdiff
  omega

/-- Remark 4 explicit evaluation: $t_o(13) = 110$. -/
theorem toCount_thirteen : toCount 13 = 110 := by
  set Q₀ : ℤ⟦X⟧ := 1 - X - X ^ 2 + X ^ 5 + X ^ 7 - X ^ 12 - X ^ 15
  set T₁₃ : ℤ⟦X⟧ := 1 + X + 2 * X ^ 2 + 3 * X ^ 3 + 5 * X ^ 4 + 8 * X ^ 5 + 11 * X ^ 6 +
    16 * X ^ 7 + 23 * X ^ 8 + 32 * X ^ 9 + 44 * X ^ 10 + 61 * X ^ 11 + 82 * X ^ 12 +
    110 * X ^ 13
  set C₀ : ℤ⟦X⟧ := 1 + X ^ 5 - X ^ 6 + X ^ 11 + X ^ 14 - X ^ 15
  have hQ14 : (X : ℤ⟦X⟧) ^ 14 ∣ qPochInf (X : ℤ⟦X⟧) X - Q₀ :=
    dvd_trans (pow_dvd_pow X (by omega : 14 ≤ 17)) X_pow_seventeen_dvd_qPochInf_sub
  have hC14 : (X : ℤ⟦X⟧) ^ 14 ∣ CSeries ℤ - C₀ :=
    dvd_trans (pow_dvd_pow X (by omega : 14 ≤ 16)) (X_pow_sixteen_dvd_CSeries_sub ℤ)
  have hpoly : (X : ℤ⟦X⟧) ^ 14 ∣ Q₀ * T₁₃ - C₀ := by
    refine ⟨-147 - 46 * X + 87 * X ^ 2 + 116 * X ^ 3 + 157 * X ^ 4 + 61 * X ^ 5 + 79 * X ^ 6 -
      43 * X ^ 7 - 60 * X ^ 8 - 84 * X ^ 9 - 114 * X ^ 10 - 154 * X ^ 11 - 61 * X ^ 12 -
      82 * X ^ 13 - 110 * X ^ 14, ?_⟩
    dsimp only [Q₀, T₁₃, C₀]; ring
  have hmul : (X : ℤ⟦X⟧) ^ 14 ∣ qPochInf (X : ℤ⟦X⟧) X * (ToSeries ℤ - T₁₃) := by
    rw [show qPochInf (X : ℤ⟦X⟧) X * (ToSeries ℤ - T₁₃) =
      (CSeries ℤ - C₀) - ((qPochInf X X - Q₀) * T₁₃ + (Q₀ * T₁₃ - C₀)) by
        rw [CSeries_def ℤ]; ring]
    exact dvd_sub hC14 (dvd_add (dvd_mul_of_dvd_left hQ14 T₁₃) hpoly)
  have hinv := dvd_mul_of_dvd_right hmul (invOfUnit (qPochInf (X : ℤ⟦X⟧) X) 1)
  rw [← mul_assoc, invOfUnit_mul _ 1 (by simp), one_mul] at hinv
  have h13 := coeff_eq_of_X_pow_dvd_sub hinv
  rw [← natCast_toCount] at h13
  have hr : coeff 13 T₁₃ = 110 := by
    dsimp only [T₁₃]
    simp [coeff_X_pow, coeff_X]
  rw [hr] at h13
  exact_mod_cast h13

/-- Remark 4 explicit evaluation: $a(14) = 111$. -/
theorem a344650Count_fourteen : a344650Count 14 = 111 := by
  rw [a344650Count_fourteen_eq_toCount_thirteen_add_one, toCount_thirteen]

/-- Remark 4 discrepancy at index 13/14: $t_o(13) \ne a(14)$. -/
theorem toCount_thirteen_ne_a344650Count_fourteen : toCount 13 ≠ a344650Count 14 := by
  rw [toCount_thirteen, a344650Count_fourteen]
  decide

end Remark4Comparison

end Papers.arxiv_2606_30208
