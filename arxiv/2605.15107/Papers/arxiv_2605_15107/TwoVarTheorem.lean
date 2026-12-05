module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
George E. Andrews and Mohamed El Bachraoui, "Solutions for Hecke Sum Questions of Banerjee and
Bringmann", arXiv:2605.15107 (source preprint Solution_Bnrj-Brng_conjectture.tex, May 2026),
https://arxiv.org/abs/2605.15107. Original paper copyright (c) 2026 George E. Andrews and
Mohamed El Bachraoui, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2605_15107.Defs
public import Papers.arxiv_2605_15107.ElementaryLemmas

import PaperLib.Analysis.QCalculus.QGauss

/-!
# Proof of the Two-Variable Hecke-Type Identity

Formalization of Theorem 1 (Section 1, Eqs. (2)–(3); proved in Section 3) of George E. Andrews
and Mohamed El Bachraoui, *Solutions for Hecke Sum Questions of Banerjee and Bringmann*
(`arXiv:2605.15107`, `Solution_Bnrj-Brng_conjectture.tex`):

1. **MacMahon's finite Jacobi triple product**
   (`Papers.arxiv_2605_15107.prod_qPochhammer_eq_sum_qBinom_Icc`) and its symmetric
   specializations (`Papers.arxiv_2605_15107.finite_jacobi`,
   `Papers.arxiv_2605_15107.twovar_finite_jacobi`).
2. **Two-variable Bailey pair and conjugate Bailey pair**
   (`Papers.arxiv_2605_15107.twovarBaileyAlpha`, `Papers.arxiv_2605_15107.twovarBaileyBeta`,
   `Papers.arxiv_2605_15107.isBaileyPair_twovar`, `Papers.arxiv_2605_15107.heckeConjDelta`,
   `Papers.arxiv_2605_15107.heckeConjGamma`,
   `Papers.arxiv_2605_15107.isConjugateBaileyPair_hecke`) together with the bilateral master
   identity (`Papers.arxiv_2605_15107.heckePa_eq_tsum_int`).
3. **Parity separation and Theorem 1**: even-part and odd-part Hecke-type identities for
   $P_a(q) \mid \mathcal{S}_{2, 0}$ (`Papers.arxiv_2605_15107.sieveFilter_two_zero_heckePa`) and
   $P_a(q) \mid \mathcal{S}_{2, 1}$ (`Papers.arxiv_2605_15107.sieveFilter_two_one_heckePa`) for
   nonzero $a \in \mathbb{C}$ and $\lVert q \rVert < 1$.

## Main declarations

* `Papers.arxiv_2605_15107.prod_qPochhammer_eq_sum_qBinom_Icc`,
  `Papers.arxiv_2605_15107.finite_jacobi`, `Papers.arxiv_2605_15107.twovar_finite_jacobi`.
* `Papers.arxiv_2605_15107.twovarBaileyAlpha`, `Papers.arxiv_2605_15107.twovarBaileyBeta`,
  `Papers.arxiv_2605_15107.twovarBaileyBeta_zero`, `Papers.arxiv_2605_15107.isBaileyPair_twovar`.
* `Papers.arxiv_2605_15107.heckeConjDelta`, `Papers.arxiv_2605_15107.heckeConjDelta_zero`,
  `Papers.arxiv_2605_15107.heckeConjGamma`, `Papers.arxiv_2605_15107.heckeConjGamma_neg`,
  `Papers.arxiv_2605_15107.heckeConjGamma_eq_tail_sum`,
  `Papers.arxiv_2605_15107.isConjugateBaileyPair_hecke`.
* `Papers.arxiv_2605_15107.summable_twovar_bailey_double`,
  `Papers.arxiv_2605_15107.heckePa_eq_tsum_bailey`, `Papers.arxiv_2605_15107.heckePa_eq_tsum_int`.
* `Papers.arxiv_2605_15107.sieveFilter_two_zero_heckePa_eq_tsum_int`,
  `Papers.arxiv_2605_15107.pow_four_sq_mul_heckeConjGamma_two_mul`,
  `Papers.arxiv_2605_15107.summable_twovar_even`,
  `Papers.arxiv_2605_15107.sieveFilter_two_zero_heckePa`.
* `Papers.arxiv_2605_15107.sieveFilter_two_one_heckePa_eq_tsum_nat`,
  `Papers.arxiv_2605_15107.summable_twovar_odd`,
  `Papers.arxiv_2605_15107.sieveFilter_two_one_heckePa`.

## Source correspondence

* `Solution_Bnrj-Brng_conjectture.tex` (Section 1 & Section 3):
  - Eqs. (18)–(20): `Papers.arxiv_2605_15107.prod_qPochhammer_eq_sum_qBinom_Icc`,
    `Papers.arxiv_2605_15107.finite_jacobi`, `Papers.arxiv_2605_15107.twovar_finite_jacobi`.
  - Eqs. (21)–(22): `Papers.arxiv_2605_15107.twovarBaileyBeta`,
    `Papers.arxiv_2605_15107.twovarBaileyAlpha`, `Papers.arxiv_2605_15107.isBaileyPair_twovar`.
  - Eqs. (23)–(25): `Papers.arxiv_2605_15107.heckeConjDelta`,
    `Papers.arxiv_2605_15107.heckeConjGamma_eq_tail_sum`,
    `Papers.arxiv_2605_15107.heckeConjGamma`,
    `Papers.arxiv_2605_15107.isConjugateBaileyPair_hecke`.
  - Eq. (26): `Papers.arxiv_2605_15107.heckePa_eq_tsum_bailey`,
    `Papers.arxiv_2605_15107.heckePa_eq_tsum_int`.
  - Theorem 1, Eqs. (2), (27)–(28): `sieveFilter_two_zero_heckePa_eq_tsum_int`,
    `Papers.arxiv_2605_15107.pow_four_sq_mul_heckeConjGamma_two_mul`,
    `Papers.arxiv_2605_15107.sieveFilter_two_zero_heckePa`.
  - Theorem 1, Eqs. (3), (29): `Papers.arxiv_2605_15107.sieveFilter_two_one_heckePa_eq_tsum_nat`,
    `Papers.arxiv_2605_15107.sieveFilter_two_one_heckePa`.
-/

@[expose] public section

namespace Papers.arxiv_2605_15107

/-! ### MacMahon's finite Jacobi triple product and specializations -/

section FiniteJacobi

private lemma int_mul_succ_div_two_nonneg (j : ℤ) : 0 ≤ j * (j + 1) / 2 := by
  have : 0 ≤ j * (j + 1) := by
    rcases le_or_gt 0 j with h | h
    · exact mul_nonneg h (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos h.le (by omega)
  exact Int.ediv_nonneg this (by omega)

private lemma int_mul_succ_div_two_eq_choose {k : ℕ} :
    (-(k : ℤ) * (-(k : ℤ) + 1)) / 2 = ((k.choose 2 : ℕ) : ℤ) := by
  rw [Nat.choose_two_right]
  obtain ⟨a, ha⟩ := (Nat.even_mul_pred_self k).two_dvd
  have h1 : k * (k - 1) / 2 = a := by rw [ha, Nat.mul_div_right _ (by omega)]
  have h2 : -(k : ℤ) * (-(k : ℤ) + 1) = 2 * (a : ℤ) := by
    have ha' : (k : ℤ) * ((k : ℤ) - 1) = 2 * (a : ℤ) := by
      cases k with
      | zero => simp at ha; simp [ha]
      | succ m =>
        simp only [Nat.add_sub_cancel] at ha
        have hm : (m + 1) * m = 2 * a := ha
        have hmZ : ((m + 1 : ℕ) : ℤ) * ((m : ℕ) : ℤ) = ((2 * a : ℕ) : ℤ) := by
          exact_mod_cast hm
        simpa [Nat.cast_add] using hmZ
    linarith
  rw [h1, h2, Int.mul_ediv_cancel_left _ (by norm_num)]

private lemma int_mul_succ_div_two_add_sub {M : ℕ} {j : ℤ} :
    ((j - 1) * j / 2) + (M + 1 : ℤ) = j * (j + 1) / 2 + (M + 1 - j) := by
  obtain ⟨a, ha⟩ := (Int.even_mul_pred_self j).two_dvd
  obtain ⟨b, hb⟩ := (Int.even_mul_succ_self j).two_dvd
  have h1 : (j - 1) * j / 2 = a := by
    rw [show (j - 1) * j = 2 * a by linarith, Int.mul_ediv_cancel_left _ (by norm_num)]
  have h2 : j * (j + 1) / 2 = b := by
    rw [hb, Int.mul_ediv_cancel_left _ (by norm_num)]
  have hab : 2 * b - 2 * a = 2 * j := by linarith
  linarith

private lemma neg_one_zpow_neg {K : Type*} [DivisionRing K] (j : ℤ) :
    (-1 : K) ^ (-j) = (-1 : K) ^ j := by
  have hsq : ((-1 : K) ^ j) ^ 2 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm j ((2 : ℕ) : ℤ), zpow_mul, zpow_natCast,
      neg_one_sq, one_zpow]
  rw [zpow_neg]
  exact (eq_inv_of_mul_eq_one_right (by rwa [← sq])).symm

private lemma qBinom_zero_of_le {R : Type*} [CommRing R] {n k : ℕ} (hk : k ≤ n) :
    QAnalogue.qBinom (0 : R) n k = 1 := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [QAnalogue.qBinom_succ_succ, zero_pow (Nat.succ_ne_zero k), zero_mul, zero_add]
      exact ih (by omega)

private lemma prod_qPochhammer_shift_mul {K : Type*} [Field K] (q : K) {z : K} (hz : z ≠ 0)
    (M N : ℕ) :
    (∑ j ∈ Finset.Icc (-(N : ℤ)) (M : ℤ),
        ((-1 : K) ^ j * q ^ (j * (j + 1) / 2) * z ^ j) *
          QAnalogue.qBinom q (M + N) (N + j).toNat * (z * q ^ (M + 1))) =
      -∑ j ∈ Finset.Icc (-(N : ℤ) + 1) ((M + 1 : ℕ) : ℤ),
        ((-1 : K) ^ j * q ^ (j * (j + 1) / 2) * z ^ j) * q ^ (M + 1 - j) *
          QAnalogue.qBinom q (M + N) (N + j - 1).toNat := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_nbij' (fun j ↦ j + 1) (fun j ↦ j - 1) ?_ ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
  · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
  · intro j _; omega
  · intro j _; omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    have he1 : 0 ≤ j * (j + 1) / 2 := int_mul_succ_div_two_nonneg j
    have he2 : 0 ≤ (j + 1) * (j + 1 + 1) / 2 := int_mul_succ_div_two_nonneg (j + 1)
    have he3 : 0 ≤ (M + 1 : ℤ) - (j + 1) := by omega
    have hexp : j * (j + 1) / 2 + (M + 1 : ℤ) =
        (j + 1) * (j + 1 + 1) / 2 + ((M + 1 : ℤ) - (j + 1)) := by
      simpa only [add_sub_cancel_right] using
        int_mul_succ_div_two_add_sub (M := M) (j := j + 1)
    have hqpow : q ^ (j * (j + 1) / 2) * q ^ (M + 1) =
        q ^ ((j + 1) * (j + 1 + 1) / 2) * q ^ ((M + 1 : ℤ) - (j + 1)) := by
      have hl : q ^ (j * (j + 1) / 2) * q ^ (M + 1) =
          q ^ (j * (j + 1) / 2 + (M + 1 : ℤ)) := by
        by_cases hq0 : q = 0
        · subst hq0
          have hm1 : ((M + 1 : ℕ) : ℤ) ≠ 0 := by omega
          have hsum : j * (j + 1) / 2 + ((M : ℤ) + 1) ≠ 0 := by omega
          rw [zero_pow (by omega), mul_zero, zero_zpow _ hsum]
        · rw [← zpow_natCast q (M + 1), ← zpow_add₀ hq0, Nat.cast_add, Nat.cast_one]
      have hr : q ^ ((j + 1) * (j + 1 + 1) / 2) * q ^ ((M + 1 : ℤ) - (j + 1)) =
          q ^ ((j + 1) * (j + 1 + 1) / 2 + ((M + 1 : ℤ) - (j + 1))) := by
        by_cases hq0 : q = 0
        · subst hq0
          rcases eq_or_ne ((M + 1 : ℤ) - (j + 1)) 0 with h0 | hne
          · rw [h0, zpow_zero, mul_one, add_zero]
          · have hsum : (j + 1) * (j + 1 + 1) / 2 + ((M + 1 : ℤ) - (j + 1)) ≠ 0 := by omega
            rw [zero_zpow _ hne, mul_zero, zero_zpow _ hsum]
        · rw [← zpow_add₀ hq0]
      rw [hl, hr, hexp]
    rw [show (N : ℤ) + (j + 1) - 1 = (N : ℤ) + j by ring,
      zpow_add₀ (by norm_num : (-1 : K) ≠ 0), zpow_add₀ hz, zpow_one, zpow_one]
    calc
      (-1 : K) ^ j * q ^ (j * (j + 1) / 2) * z ^ j *
          QAnalogue.qBinom q (M + N) (N + j).toNat * (z * q ^ (M + 1))
          = -((-1 : K) ^ j * (-1 : K)) * (q ^ (j * (j + 1) / 2) * q ^ (M + 1)) *
              (z ^ j * z) * QAnalogue.qBinom q (M + N) (N + j).toNat := by ring
      _ = -((-1 : K) ^ j * (-1 : K) * q ^ ((j + 1) * (j + 1 + 1) / 2) * (z ^ j * z) *
            q ^ ((M + 1 : ℤ) - (j + 1)) * QAnalogue.qBinom q (M + N) (N + j).toNat) := by
            rw [hqpow]; ring

/-- MacMahon's finite form of Jacobi's triple product over any field `K`:
$(z q; q)_M (z^{-1}; q)_N = \sum_{j = -N}^{M} (-1)^j q^{j(j+1)/2} z^j \binom{M+N}{N+j}_q$
for $z \ne 0$. -/
theorem prod_qPochhammer_eq_sum_qBinom_Icc {K : Type*} [Field K] (q : K) {z : K} (hz : z ≠ 0)
    (M N : ℕ) :
    TauCeti.qPochhammer (z * q) q M * TauCeti.qPochhammer z⁻¹ q N =
      ∑ j ∈ Finset.Icc (-(N : ℤ)) (M : ℤ),
        (-1 : K) ^ j * q ^ (j * (j + 1) / 2) * z ^ j *
          QAnalogue.qBinom q (M + N) (N + j).toNat := by
  induction M with
  | zero =>
    rw [TauCeti.qPochhammer_zero, one_mul, QCalculus.qPochhammer_eq_sum_qBinom, zero_add]
    symm
    refine Finset.sum_nbij' (fun j ↦ (-j).toNat) (fun k ↦ -(k : ℤ)) ?_ ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
    · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
    · intro j hj; rw [Finset.mem_Icc] at hj; omega
    · intro k hk; rw [Finset.mem_range] at hk; omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      set k : ℕ := (-j).toNat
      have hjk : j = -(k : ℤ) := by dsimp only [k]; omega
      have hkn : k ≤ N := by dsimp only [k]; omega
      rw [hjk, int_mul_succ_div_two_eq_choose, neg_one_zpow_neg (k : ℤ), zpow_natCast (-1 : K),
        zpow_natCast q, zpow_neg z, zpow_natCast z, ← inv_pow z,
        show (N + -(k : ℤ)).toNat = N - k by omega, QAnalogue.qBinom_sub_self q hkn]
      ring
  | succ M ih =>
    rw [TauCeti.qPochhammer_succ,
      show (1 - z * q * q ^ M) = (1 - z * q ^ (M + 1)) by rw [pow_succ']; ring,
      show TauCeti.qPochhammer (z * q) q M * (1 - z * q ^ (M + 1)) * TauCeti.qPochhammer z⁻¹ q N =
        (TauCeti.qPochhammer (z * q) q M * TauCeti.qPochhammer z⁻¹ q N) * (1 - z * q ^ (M + 1))
        by ring,
      ih, mul_sub, mul_one, Finset.sum_mul]
    set f : ℤ → K := fun j ↦ (-1 : K) ^ j * q ^ (j * (j + 1) / 2) * z ^ j
    rw [prod_qPochhammer_shift_mul q hz M N, sub_eq_add_neg, neg_neg]
    have hsplit1 :
        (∑ j ∈ Finset.Icc (-(N : ℤ)) (M : ℤ),
            f j * QAnalogue.qBinom q (M + N) (N + j).toNat) =
          f (-(N : ℤ)) * QAnalogue.qBinom q (M + N) (N + (-(N : ℤ))).toNat +
            ∑ j ∈ Finset.Icc (-(N : ℤ) + 1) (M : ℤ),
              f j * QAnalogue.qBinom q (M + N) (N + j).toNat := by
      have hmem : -(N : ℤ) ∈ Finset.Icc (-(N : ℤ)) (M : ℤ) := Finset.mem_Icc.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ hmem]
      congr 1
      refine Finset.sum_congr (by ext j; simp only [Finset.mem_erase, Finset.mem_Icc]; omega)
        fun _ _ ↦ rfl
    have hsplit2 :
        (∑ j ∈ Finset.Icc (-(N : ℤ) + 1) ((M + 1 : ℕ) : ℤ),
            f j * q ^ (M + 1 - j) * QAnalogue.qBinom q (M + N) (N + j - 1).toNat) =
          (∑ j ∈ Finset.Icc (-(N : ℤ) + 1) (M : ℤ),
            f j * q ^ (M + 1 - j) * QAnalogue.qBinom q (M + N) (N + j - 1).toNat) +
            f ((M + 1 : ℕ) : ℤ) * q ^ (M + 1 - ((M + 1 : ℕ) : ℤ)) *
              QAnalogue.qBinom q (M + N) (N + ((M + 1 : ℕ) : ℤ) - 1).toNat := by
      have hmem : ((M + 1 : ℕ) : ℤ) ∈ Finset.Icc (-(N : ℤ) + 1) ((M + 1 : ℕ) : ℤ) :=
        Finset.mem_Icc.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ hmem, add_comm]
      congr 1
      refine Finset.sum_congr (by ext j; simp only [Finset.mem_erase, Finset.mem_Icc]; omega)
        fun _ _ ↦ rfl
    have hsplit3 :
        (∑ j ∈ Finset.Icc (-(N : ℤ)) ((M + 1 : ℕ) : ℤ),
            f j * QAnalogue.qBinom q (M + 1 + N) (N + j).toNat) =
          f (-(N : ℤ)) * QAnalogue.qBinom q (M + 1 + N) (N + (-(N : ℤ))).toNat +
            (∑ j ∈ Finset.Icc (-(N : ℤ) + 1) (M : ℤ),
              f j * QAnalogue.qBinom q (M + 1 + N) (N + j).toNat) +
            f ((M + 1 : ℕ) : ℤ) * QAnalogue.qBinom q (M + 1 + N) (N + ((M + 1 : ℕ) : ℤ)).toNat := by
      have hmem1 : -(N : ℤ) ∈ Finset.Icc (-(N : ℤ)) ((M + 1 : ℕ) : ℤ) :=
        Finset.mem_Icc.mpr (by omega)
      have hmem2 : ((M + 1 : ℕ) : ℤ) ∈ (Finset.Icc (-(N : ℤ)) ((M + 1 : ℕ) : ℤ)).erase (-(N : ℤ)) :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr (by omega)⟩
      rw [← Finset.add_sum_erase _ _ hmem1, ← Finset.add_sum_erase _ _ hmem2]
      have hmid_set :
          ((Finset.Icc (-(N : ℤ)) ((M + 1 : ℕ) : ℤ)).erase (-(N : ℤ))).erase ((M + 1 : ℕ) : ℤ) =
            Finset.Icc (-(N : ℤ) + 1) (M : ℤ) := by
        ext j; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
      rw [hmid_set]
      abel
    rw [hsplit1, hsplit2, hsplit3]
    have hlow : f (-(N : ℤ)) * QAnalogue.qBinom q (M + N) (N + (-(N : ℤ))).toNat =
        f (-(N : ℤ)) * QAnalogue.qBinom q (M + 1 + N) (N + (-(N : ℤ))).toNat := by
      simp [add_neg_cancel]
    have hhigh :
        f ((M + 1 : ℕ) : ℤ) * q ^ (M + 1 - ((M + 1 : ℕ) : ℤ)) *
            QAnalogue.qBinom q (M + N) (N + ((M + 1 : ℕ) : ℤ) - 1).toNat =
          f ((M + 1 : ℕ) : ℤ) * QAnalogue.qBinom q (M + 1 + N) (N + ((M + 1 : ℕ) : ℤ)).toNat := by
      rw [show (M : ℤ) + 1 - ((M + 1 : ℕ) : ℤ) = 0 by push_cast; ring, zpow_zero, mul_one,
        show (N : ℤ) + ((M + 1 : ℕ) : ℤ) - 1 = (M + N : ℕ) by omega, Int.toNat_natCast,
        QAnalogue.qBinom_self, show (N : ℤ) + ((M + 1 : ℕ) : ℤ) = (M + 1 + N : ℕ) by omega,
        Int.toNat_natCast, QAnalogue.qBinom_self]
    have hmid :
        (∑ j ∈ Finset.Icc (-(N : ℤ) + 1) (M : ℤ),
            f j * QAnalogue.qBinom q (M + N) (N + j).toNat) +
          (∑ j ∈ Finset.Icc (-(N : ℤ) + 1) (M : ℤ),
            f j * q ^ (M + 1 - j) * QAnalogue.qBinom q (M + N) (N + j - 1).toNat) =
          ∑ j ∈ Finset.Icc (-(N : ℤ) + 1) (M : ℤ),
            f j * QAnalogue.qBinom q (M + 1 + N) (N + j).toNat := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      set k : ℕ := (N + j - 1).toNat
      have hk1 : (N + j).toNat = k + 1 := by dsimp only [k]; omega
      have hsub : M + N - k = (M + 1 - j).toNat := by dsimp only [k]; omega
      have hnonneg : 0 ≤ (M + 1 : ℤ) - j := by omega
      rw [hk1, show M + 1 + N = M + N + 1 by omega, QAnalogue.qBinom_succ_succ', hsub,
        ← zpow_natCast q (M + 1 - j).toNat, Int.toNat_of_nonneg hnonneg]
      ring
    rw [hlow, hhigh, ← hmid]
    ring

/-- Symmetric specialization (`M = N`, `z = a / q`) of MacMahon's finite Jacobi identity over any
field `K` for $a \ne 0$:
$(a; q)_N (q / a; q)_N = \sum_{j = -N}^{N} (-1)^j a^j q^{j(j-1)/2} \binom{2N}{N+j}_q$. -/
theorem finite_jacobi {K : Type*} [Field K] {a : K} (ha : a ≠ 0) (q : K) (N : ℕ) :
    TauCeti.qPochhammer a q N * TauCeti.qPochhammer (q / a) q N =
      ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (-1 : K) ^ j * a ^ j * q ^ (j * (j - 1) / 2) *
          QAnalogue.qBinom q (2 * N) (N + j).toNat := by
  by_cases hq : q = 0
  · subst hq
    rw [TauCeti.qPochhammer_zero_right, zero_div, TauCeti.qPochhammer_zero_left, mul_one]
    cases N with
    | zero => simp
    | succ N =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have hsplit :
          (∑ j ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ),
            (-1 : K) ^ j * a ^ j * (0 : K) ^ (j * (j - 1) / 2) *
              QAnalogue.qBinom (0 : K) (2 * (N + 1)) (↑(N + 1) + j).toNat) =
            ∑ j ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ),
              if j = 0 then 1 else if j = 1 then -a else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs with h0 h1
        · subst h0
          simp [qBinom_zero_of_le (R := K) (by omega : N + 1 ≤ 2 * (N + 1))]
        · subst h1
          have hqb := qBinom_zero_of_le (R := K) (n := 2 * (N + 1)) (k := N + 2) (by omega)
          rw [show (((N + 1 : ℕ) : ℤ) + 1).toNat = N + 2 by omega]
          simp [hqb]
        · have hpos : 0 < j * (j - 1) / 2 := by
            have : 2 ≤ j * (j - 1) := by
              rcases lt_or_gt_of_ne h0 with hlt | hgt
              · nlinarith
              · have : 2 ≤ j := by omega
                nlinarith
            omega
          rw [zero_zpow _ hpos.ne', mul_zero, zero_mul]
      have hite :
          (∑ j ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ),
              if j = 0 then (1 : K) else if j = 1 then -a else 0) =
            (∑ j ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ),
              if j = 0 then (1 : K) else 0) +
              ∑ j ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ),
                if j = 1 then -a else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs with h0 h1 <;> simp_all
      rw [hsplit, hite, Finset.sum_ite_eq', Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_Icc.mpr (by omega)),
        ite_eq_left (Finset.mem_Icc.mpr (by omega))]
      ring
  · have h := prod_qPochhammer_eq_sum_qBinom_Icc q (div_ne_zero ha hq) N N
    rw [div_mul_cancel₀ a hq, inv_div, ← two_mul] at h
    rw [h]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hqpow : q ^ (j * (j + 1) / 2) * (a ^ j / q ^ j) =
        a ^ j * q ^ (j * (j - 1) / 2) := by
      rw [mul_div_assoc', mul_comm (q ^ _), mul_div_assoc, ← zpow_sub₀ hq]
      congr 2
      obtain ⟨m, hm⟩ := (Int.even_mul_pred_self j).two_dvd
      have hm1 : j * (j + 1) = 2 * (m + j) := by linarith
      rw [hm, hm1, Int.mul_ediv_cancel_left _ (by norm_num),
        Int.mul_ediv_cancel_left _ (by norm_num)]
      ring
    rw [div_zpow, mul_assoc ((-1 : K) ^ j), hqpow, ← mul_assoc]

/-- Two-variable finite Jacobi identity (`q ↦ q^2`, `a ↦ a q`) over any field `K` for $a \ne 0$:
$(a q; q^2)_N (q / a; q^2)_N = \sum_{h = -N}^{N} (-1)^h a^h q^{h^2} \binom{2N}{N+h}_{q^2}$. -/
theorem twovar_finite_jacobi {K : Type*} [Field K] {a : K} (ha : a ≠ 0) (q : K) (N : ℕ) :
    TauCeti.qPochhammer (a * q) (q ^ 2) N * TauCeti.qPochhammer (q / a) (q ^ 2) N =
      ∑ h ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (-1 : K) ^ h * a ^ h * q ^ (h ^ 2) *
          QAnalogue.qBinom (q ^ 2) (2 * N) (N + h).toNat := by
  by_cases hq : q = 0
  · subst hq
    simp only [mul_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      TauCeti.qPochhammer_zero_left, mul_one]
    have hsplit :
        (∑ h ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (-1 : K) ^ h * a ^ h * (0 : K) ^ (h ^ 2) *
            QAnalogue.qBinom (0 : K) (2 * N) (↑N + h).toNat) =
          ∑ h ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), if h = 0 then 1 else 0 := by
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      split_ifs with h0
      · subst h0
        simp [qBinom_zero_of_le (R := K) (by omega : N ≤ 2 * N)]
      · rw [zero_zpow _ (pow_ne_zero 2 h0), mul_zero, zero_mul]
    rw [hsplit, Finset.sum_ite_eq', ite_eq_left (Finset.mem_Icc.mpr (by omega))]
  · have haq : a * q ≠ 0 := mul_ne_zero ha hq
    have h := finite_jacobi haq (q ^ 2) N
    rw [show q ^ 2 / (a * q) = q / a by field_simp [ha, hq]] at h
    rw [h]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [mul_zpow, mul_assoc ((-1 : K) ^ h), mul_assoc (a ^ h)]
    obtain ⟨m, hm⟩ := (Int.even_mul_pred_self h).two_dvd
    rw [← zpow_natCast q 2, ← zpow_mul, Nat.cast_ofNat, hm,
      Int.mul_ediv_cancel_left _ (by norm_num), ← zpow_add₀ hq,
      show h + 2 * m = h ^ 2 by linarith]
    ring

end FiniteJacobi

/-! ### Two-variable Bailey pair, conjugate pair, and master sum -/

section BaileyPairAndTransform

private lemma sum_Icc_neg_self_eq_sum_range {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℤ → M) :
    (∑ h ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f h) =
      ∑ r ∈ Finset.range (N + 1), if r = 0 then f 0 else f (r : ℤ) + f (-(r : ℤ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have hmem1 : -((N + 1 : ℕ) : ℤ) ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) :=
      Finset.mem_Icc.mpr (by omega)
    have hmem2 : ((N + 1 : ℕ) : ℤ) ∈
        (Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ)).erase (-((N + 1 : ℕ) : ℤ)) :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr (by omega)⟩
    rw [← Finset.add_sum_erase _ _ hmem1, ← Finset.add_sum_erase _ _ hmem2]
    have hmid :
        ((Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ)).erase
            (-((N + 1 : ℕ) : ℤ))).erase ((N + 1 : ℕ) : ℤ) =
          Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      ext h; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
    rw [hmid]
    abel

/-- The $\alpha$-sequence for the two-variable Bailey pair relative to `1` and base $q^2$:
$\alpha_0(a) = 1$ and $\alpha_R(a) = (-1)^R q^{R^2} (a^R + a^{-R})$ for $R \ge 1$. -/
noncomputable def twovarBaileyAlpha (a q : ℂ) (R : ℕ) : ℂ :=
  if R = 0 then 1 else (-1 : ℂ) ^ R * q ^ (R ^ 2) * (a ^ R + a ^ (-(R : ℤ)))

/-- Explicit piecewise formula for `Papers.arxiv_2605_15107.twovarBaileyAlpha`. -/
theorem twovarBaileyAlpha_def (a q : ℂ) (R : ℕ) :
    twovarBaileyAlpha a q R =
      if R = 0 then 1 else (-1 : ℂ) ^ R * q ^ (R ^ 2) * (a ^ R + a ^ (-(R : ℤ))) :=
  rfl

@[simp, grind =]
theorem twovarBaileyAlpha_zero (a q : ℂ) : twovarBaileyAlpha a q 0 = 1 := by
  simp [twovarBaileyAlpha_def]

@[simp, grind =]
theorem twovarBaileyAlpha_succ (a q : ℂ) (R : ℕ) :
    twovarBaileyAlpha a q (R + 1) =
      (-1 : ℂ) ^ (R + 1) * q ^ ((R + 1) ^ 2) * (a ^ (R + 1) + a ^ (-((R + 1 : ℕ) : ℤ))) := by
  simp [twovarBaileyAlpha_def]

/-- The $\beta$-sequence for the two-variable Bailey pair relative to `1` and base $q^2$:
$\beta_N(a) = \frac{(a q; q^2)_N (q / a; q^2)_N}{(q^2; q^2)_{2N}}$. -/
noncomputable def twovarBaileyBeta (a q : ℂ) (N : ℕ) : ℂ :=
  TauCeti.qPochhammer (a * q) (q ^ 2) N * TauCeti.qPochhammer (q / a) (q ^ 2) N /
    TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * N)

/-- Defining formula for `Papers.arxiv_2605_15107.twovarBaileyBeta`. -/
theorem twovarBaileyBeta_def (a q : ℂ) (N : ℕ) :
    twovarBaileyBeta a q N =
      TauCeti.qPochhammer (a * q) (q ^ 2) N * TauCeti.qPochhammer (q / a) (q ^ 2) N /
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * N) :=
  rfl

@[simp, grind =]
theorem twovarBaileyBeta_zero (a q : ℂ) : twovarBaileyBeta a q 0 = 1 := by
  simp [twovarBaileyBeta_def]

/-- `(twovarBaileyAlpha a q, twovarBaileyBeta a q)` is a Bailey pair relative to `1` and base
$q^2$ for every $a \ne 0$ and $\lVert q \rVert < 1$. -/
theorem isBaileyPair_twovar {a q : ℂ} (ha : a ≠ 0) (hq : ‖q‖ < 1) :
    QCalculus.IsBaileyPair (1 : ℂ) (q ^ 2) (twovarBaileyAlpha a q) (twovarBaileyBeta a q) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  rw [QCalculus.isBaileyPair_iff]
  intro N
  rw [twovarBaileyBeta_def, twovar_finite_jacobi ha q N,
    sum_Icc_neg_self_eq_sum_range, Finset.sum_div]
  refine Finset.sum_congr rfl fun R hR ↦ ?_
  have hRN : R ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hR)
  have hden2N : TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * N) ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq2 (2 * N)
  have hqb :
      QAnalogue.qBinom (q ^ 2) (2 * N) (N + R) / TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * N) =
        1 / (TauCeti.qPochhammer (1 * q ^ 2) (q ^ 2) (N + R) *
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) (N - R)) := by
    rw [QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq2 (by omega : N + R ≤ 2 * N),
      show 2 * N - (N + R) = N - R by omega, one_mul]
    have h1 := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq2 (N + R)
    have h2 := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq2 (N - R)
    field_simp [hden2N, h1, h2]
  rcases eq_or_ne R 0 with rfl | hR0
  · simp only [↓reduceIte, zpow_zero, mul_one, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Int.toNat_natCast,
      twovarBaileyAlpha_zero, Nat.sub_zero]
    rw [add_zero, Nat.sub_zero] at hqb
    rw [one_mul, hqb]
  · simp only [hR0, ↓reduceIte]
    have hp1 : ((N : ℤ) + (R : ℤ)).toNat = N + R := by omega
    have hp2 : ((N : ℤ) + -(R : ℤ)).toNat = N - R := by omega
    rw [hp1, hp2, show N - R = 2 * N - (N + R) by omega,
      QAnalogue.qBinom_sub_self (q ^ 2) (by omega : N + R ≤ 2 * N),
      show 2 * N - (N + R) = N - R by omega, twovarBaileyAlpha_def, ite_eq_right hR0,
      neg_one_zpow_neg, zpow_natCast (-1 : ℂ), zpow_natCast a,
      show ((R : ℤ) ^ 2) = ((R ^ 2 : ℕ) : ℤ) by push_cast; ring,
      show (-(R : ℤ)) ^ 2 = ((R ^ 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast q]
    have hsum :
        (-1 : ℂ) ^ R * a ^ R * q ^ (R ^ 2) * QAnalogue.qBinom (q ^ 2) (2 * N) (N + R) +
          (-1 : ℂ) ^ R * a ^ (-(R : ℤ)) * q ^ (R ^ 2) *
            QAnalogue.qBinom (q ^ 2) (2 * N) (N + R) =
          ((-1 : ℂ) ^ R * q ^ (R ^ 2) * (a ^ R + a ^ (-(R : ℤ)))) *
            QAnalogue.qBinom (q ^ 2) (2 * N) (N + R) := by ring
    rw [hsum, mul_div_assoc, hqb, mul_one_div]

/-- The conjugate sequence $\delta_N$:
$\delta_N = (q^4; q^4)_\infty q^{2 N} \frac{(q^2; q^2)_{2 N}}{(-q^2; q^2)_N}$. -/
noncomputable def heckeConjDelta (q : ℂ) (N : ℕ) : ℂ :=
  TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) * q ^ (2 * N) *
    TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * N) / TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) N

/-- Defining formula for `Papers.arxiv_2605_15107.heckeConjDelta`. -/
theorem heckeConjDelta_def (q : ℂ) (N : ℕ) :
    heckeConjDelta q N =
      TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) * q ^ (2 * N) *
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * N) / TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) N :=
  rfl

@[simp, grind =]
theorem heckeConjDelta_zero (q : ℂ) :
    heckeConjDelta q 0 = TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) := by
  simp [heckeConjDelta_def]

/-- The conjugate sequence $\gamma_R$:
$\gamma_R = q^{2 R} \sum_{s = 0}^\infty (-1)^s q^{6 s^2 + (6 R + 4) s} (1 + q^{2 R + 4 s + 2})$.
-/
noncomputable def heckeConjGamma (q : ℂ) (R : ℕ) : ℂ :=
  q ^ (2 * R) *
    ∑' s : ℕ, (-1 : ℂ) ^ s * q ^ (6 * s ^ 2 + (6 * R + 4) * s) * (1 + q ^ (2 * R + 4 * s + 2))

/-- Defining formula for `Papers.arxiv_2605_15107.heckeConjGamma`. -/
theorem heckeConjGamma_def (q : ℂ) (R : ℕ) :
    heckeConjGamma q R =
      q ^ (2 * R) *
        ∑' s : ℕ,
          (-1 : ℂ) ^ s * q ^ (6 * s ^ 2 + (6 * R + 4) * s) * (1 + q ^ (2 * R + 4 * s + 2)) :=
  rfl

/-- Absolute summability of the series defining `Papers.arxiv_2605_15107.heckeConjGamma` for
$\lVert q \rVert < 1$. -/
theorem summable_norm_heckeConjGamma_term {q : ℂ} (hq : ‖q‖ < 1) (R : ℕ) :
    Summable fun s : ℕ ↦
      ‖(-1 : ℂ) ^ s * q ^ (6 * s ^ 2 + (6 * R + 4) * s) * (1 + q ^ (2 * R + 4 * s + 2))‖ := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  refine (summable_norm_tail_rhs hq2 (q ^ (2 * R))).congr fun s ↦ ?_
  congr 1
  have hq1 : (q ^ (2 * R)) ^ (3 * s) * (q ^ 2) ^ (3 * s ^ 2 + 2 * s) =
      q ^ (6 * s ^ 2 + (6 * R + 4) * s) := by
    rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
  have hq2' : q ^ (2 * R) * (q ^ 2) ^ (2 * s + 1) = q ^ (2 * R + 4 * s + 2) := by
    rw [← pow_mul, ← pow_add]; congr 1; ring
  rw [mul_assoc ((-1 : ℂ) ^ s), hq1, hq2']

/-- Parity invariance $\gamma_R(-q) = \gamma_R(q)$ of `Papers.arxiv_2605_15107.heckeConjGamma`. -/
theorem heckeConjGamma_neg (q : ℂ) (R : ℕ) : heckeConjGamma (-q) R = heckeConjGamma q R := by
  have hpow : ∀ k : ℕ, (-q) ^ (2 * k) = q ^ (2 * k) := fun k ↦ by
    rw [pow_mul, neg_sq, ← pow_mul]
  rw [heckeConjGamma_def, heckeConjGamma_def, hpow R]
  congr 1
  refine tsum_congr fun s ↦ ?_
  have h1 : 6 * s ^ 2 + (6 * R + 4) * s = 2 * (3 * s ^ 2 + (3 * R + 2) * s) := by ring
  have h2 : 2 * R + 4 * s + 2 = 2 * (R + 2 * s + 1) := by ring
  rw [h1, h2, hpow, hpow]

private lemma heckeConjGamma_norm_le {q : ℂ} (hq : ‖q‖ < 1) (R : ℕ) :
    ‖heckeConjGamma q R‖ ≤ 2 * ∑' s : ℕ, ‖q‖ ^ s := by
  have hgeom : Summable fun s : ℕ ↦ 2 * ‖q‖ ^ s :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left 2
  rw [heckeConjGamma_def, norm_mul, norm_pow, ← tsum_mul_left]
  have hq2R : ‖q‖ ^ (2 * R) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
  have hle :
      ‖∑' s : ℕ, (-1 : ℂ) ^ s * q ^ (6 * s ^ 2 + (6 * R + 4) * s) *
          (1 + q ^ (2 * R + 4 * s + 2))‖ ≤ ∑' s : ℕ, 2 * ‖q‖ ^ s := by
    refine (norm_tsum_le_tsum_norm (summable_norm_heckeConjGamma_term hq R)).trans ?_
    refine (summable_norm_heckeConjGamma_term hq R).tsum_le_tsum (fun s ↦ ?_) hgeom
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have hqs : ‖q‖ ^ (6 * s ^ 2 + (6 * R + 4) * s) ≤ ‖q‖ ^ s :=
      pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
    have h12 : ‖1 + q ^ (2 * R + 4 * s + 2)‖ ≤ 2 := by
      refine (norm_add_le 1 _).trans ?_
      rw [norm_one, norm_pow]
      linarith [pow_le_one₀ (norm_nonneg q) hq.le (n := 2 * R + 4 * s + 2)]
    calc
      ‖q‖ ^ (6 * s ^ 2 + (6 * R + 4) * s) * ‖1 + q ^ (2 * R + 4 * s + 2)‖
          ≤ ‖q‖ ^ s * 2 := mul_le_mul hqs h12 (norm_nonneg _) (pow_nonneg (norm_nonneg q) s)
      _ = 2 * ‖q‖ ^ s := by ring
  exact (mul_le_of_le_one_left (norm_nonneg _) hq2R).trans hle

private lemma neg_sq_qPochhammer_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (m : ℕ) :
    TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) m ≠ 0 := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  exact QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq2
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 (by simpa only [norm_neg] using hq2)) m

/-- Tail-sum identity expressing the conjugate Bailey sum for $\lVert q \rVert < 1$ in terms of the
tail series from `Papers.arxiv_2605_15107.tsum_tail_eq`. -/
theorem heckeConjGamma_eq_tail_sum {q : ℂ} (hq : ‖q‖ < 1) (R : ℕ) :
    (∑' k : ℕ, heckeConjDelta q (R + k) /
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) k * TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * R + k))) =
      q ^ (2 * R) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
        ∑' k : ℕ, (q ^ 2) ^ k *
          TauCeti.qPochhammer ((q ^ (2 * R)) ^ 2 * (q ^ 2) ^ (k + 1)) (q ^ 2) k *
          TauCeti.qPochhammerInf (-(q ^ (2 * R)) * (q ^ 2) ^ (k + 1)) (q ^ 2) /
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) k := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hsq : TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf (-(q ^ 2)) (q ^ 2) := by
    rw [show q ^ 4 = (q ^ 2) ^ 2 by ring]
    exact QCalculus.qPochhammerInf_sq_eq_mul_neg (q ^ 2) hq2
  rw [← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hfac1 :
      TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * (R + k)) =
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * R + k) *
          TauCeti.qPochhammer ((q ^ (2 * R)) ^ 2 * (q ^ 2) ^ (k + 1)) (q ^ 2) k := by
    rw [show 2 * (R + k) = (2 * R + k) + k by omega, TauCeti.qPochhammer_add]
    congr 2
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
    ring
  have hfac2 :
      TauCeti.qPochhammerInf (-(q ^ 2)) (q ^ 2) =
        TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) (R + k) *
          TauCeti.qPochhammerInf (-(q ^ (2 * R)) * (q ^ 2) ^ (k + 1)) (q ^ 2) := by
    rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq2 (-(q ^ 2)) (R + k)]
    congr 2
    rw [neg_mul, neg_mul, ← pow_mul, ← pow_mul, ← pow_add]
    congr 2; ring
  have hne1 : TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * R + k) ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq2 (2 * R + k)
  have hne2 : TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) (R + k) ≠ 0 :=
    neg_sq_qPochhammer_ne_zero hq (R + k)
  have hnek : TauCeti.qPochhammer (q ^ 2) (q ^ 2) k ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq2 k
  rw [heckeConjDelta_def, hsq, hfac1, hfac2, show 2 * (R + k) = 2 * R + 2 * k by omega,
    pow_add q (2 * R) (2 * k), pow_mul q 2 k]
  field_simp [hne1, hne2, hnek]

/-- `(heckeConjGamma q, heckeConjDelta q)` is a conjugate Bailey pair with base $q^2$ for every
$\lVert q \rVert < 1$. -/
theorem isConjugateBaileyPair_hecke {q : ℂ} (hq : ‖q‖ < 1) :
    IsConjugateBaileyPair (q ^ 2) (heckeConjGamma q) (heckeConjDelta q) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  rw [isConjugateBaileyPair_iff]
  intro R
  rw [heckeConjGamma_eq_tail_sum hq R, mul_assoc, tsum_tail_eq hq2 (q ^ (2 * R)),
    heckeConjGamma_def]
  congr 1
  refine tsum_congr fun s ↦ ?_
  have hq1 : (q ^ (2 * R)) ^ (3 * s) * (q ^ 2) ^ (3 * s ^ 2 + 2 * s) =
      q ^ (6 * s ^ 2 + (6 * R + 4) * s) := by
    rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
  have hq2' : q ^ (2 * R) * (q ^ 2) ^ (2 * s + 1) = q ^ (2 * R + 4 * s + 2) := by
    rw [← pow_mul, ← pow_add]; congr 1; ring
  rw [← hq1, ← hq2']
  ring

private lemma summable_norm_sq_mul_pow {q : ℂ} (hq : ‖q‖ < 1) (M : ℝ) :
    Summable fun r : ℕ ↦ ‖q‖ ^ (r ^ 2) * M ^ r := by
  by_cases hM : M = 0
  · subst hM
    refine summable_of_ne_finset_zero (s := {0}) fun r hr ↦ by
      rw [Finset.mem_singleton] at hr
      rw [zero_pow hr, mul_zero]
  · have hlim : Filter.Tendsto (fun r : ℕ ↦ ‖q‖ ^ (2 * r + 1) * ‖M‖) Filter.atTop (nhds 0) := by
      have hpow : Filter.Tendsto (fun r : ℕ ↦ ‖q‖ ^ (2 * r + 1)) Filter.atTop (nhds 0) :=
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).comp
          (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun r hr ↦ by omega⟩))
      simpa using hpow.mul_const ‖M‖
    refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
    filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with r hr
    rw [norm_mul, norm_pow, norm_pow, Real.norm_of_nonneg (norm_nonneg q),
      show (r + 1) ^ 2 = r ^ 2 + (2 * r + 1) by ring, pow_add, pow_succ]
    calc
      ‖q‖ ^ (r ^ 2) * ‖q‖ ^ (2 * r + 1) * (‖M‖ ^ r * ‖M‖)
          = (‖q‖ ^ (2 * r + 1) * ‖M‖) * ‖‖q‖ ^ (r ^ 2) * M ^ r‖ := by
            rw [norm_mul, norm_pow, norm_pow, Real.norm_of_nonneg (norm_nonneg q)]; ring
      _ ≤ (1 / 2) * ‖‖q‖ ^ (r ^ 2) * M ^ r‖ :=
            mul_le_mul_of_nonneg_right hr.le (norm_nonneg _)

/-- Double-series summability required to apply Bailey's transform to
`(twovarBaileyAlpha a q, twovarBaileyBeta a q)` and `(heckeConjGamma q, heckeConjDelta q)` for
every $a \in \mathbb{C}$ and $\lVert q \rVert < 1$. -/
theorem summable_twovar_bailey_double (a : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun p : ℕ × ℕ ↦
      twovarBaileyAlpha a q p.1 * heckeConjDelta q (p.1 + p.2) /
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * p.1 + p.2) *
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) p.2) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hns : ‖-(q ^ 2)‖ < 1 := by simpa only [norm_neg] using hq2
  let invC : ℂ → ℝ := fun u ↦
    (1 + ‖u‖) * Real.exp (‖u‖ / (1 - ‖q ^ 2‖)) / ‖TauCeti.qPochhammerInf u (q ^ 2)‖
  let K0 : ℝ := ‖TauCeti.qPochhammerInf (q ^ 4) (q ^ 4)‖ * Real.exp (‖q ^ 2‖ / (1 - ‖q ^ 2‖)) *
    invC (-(q ^ 2)) * invC (q ^ 2) * invC (q ^ 2)
  have hK0 : 0 ≤ K0 := by dsimp only [K0, invC]; positivity
  let M : ℝ := max ‖a‖ ‖a⁻¹‖
  have hM : 0 ≤ M := by positivity
  have hR_sum : Summable fun R : ℕ ↦ 2 * K0 * (‖q‖ ^ (R ^ 2) * M ^ R) :=
    (summable_norm_sq_mul_pow hq M).mul_left (2 * K0)
  have hk_sum : Summable fun k : ℕ ↦ ‖q ^ 2‖ ^ k :=
    summable_geometric_of_lt_one (norm_nonneg (q ^ 2)) hq2
  refine Summable.of_norm_bounded (hR_sum.mul_of_nonneg hk_sum
    (fun R ↦ mul_nonneg (by positivity)
      (mul_nonneg (pow_nonneg (norm_nonneg q) _) (pow_nonneg hM R)))
    (fun k ↦ pow_nonneg (norm_nonneg (q ^ 2)) k)) fun ⟨R, k⟩ ↦ ?_
  have hα : ‖twovarBaileyAlpha a q R‖ ≤ 2 * (‖q‖ ^ (R ^ 2) * M ^ R) := by
    by_cases hR : R = 0
    · subst hR
      simp only [twovarBaileyAlpha_zero, norm_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, pow_zero, mul_one]
      norm_num
    · rw [twovarBaileyAlpha_def, ite_eq_right hR, norm_mul, norm_mul, norm_pow, norm_neg,
        norm_one, one_pow, one_mul, norm_pow, zpow_neg, zpow_natCast, ← inv_pow]
      have hadd : ‖a ^ R + (a⁻¹) ^ R‖ ≤ 2 * M ^ R := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_pow, norm_pow]
        have h1 : ‖a‖ ^ R ≤ M ^ R := pow_le_pow_left₀ (norm_nonneg a) (le_max_left _ _) R
        have h2 : ‖a⁻¹‖ ^ R ≤ M ^ R := pow_le_pow_left₀ (norm_nonneg a⁻¹) (le_max_right _ _) R
        linarith
      calc
        ‖q‖ ^ (R ^ 2) * ‖a ^ R + (a⁻¹) ^ R‖
            ≤ ‖q‖ ^ (R ^ 2) * (2 * M ^ R) :=
              mul_le_mul_of_nonneg_left hadd (pow_nonneg (norm_nonneg q) _)
        _ = 2 * (‖q‖ ^ (R ^ 2) * M ^ R) := by ring
  have hqinf : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
  have hqns_inf : TauCeti.qPochhammerInf (-(q ^ 2)) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hns
  have hb_num := QCalculus.norm_qPochhammer_le_exp (q ^ 2) hq2 (2 * (R + k))
  have hb_d1 := QCalculus.norm_inv_qPochhammer_le hq2 hqns_inf (R + k)
  have hb_d2 := QCalculus.norm_inv_qPochhammer_le hq2 hqinf (2 * R + k)
  have hb_d3 := QCalculus.norm_inv_qPochhammer_le hq2 hqinf k
  rw [heckeConjDelta_def, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc, mul_assoc]
  simp only [norm_mul, norm_pow]
  rw [show 2 * (R + k) = 2 * R + 2 * k by omega, pow_add ‖q‖ (2 * R) (2 * k), pow_mul ‖q‖ 2 k]
  have hq2R : ‖q‖ ^ (2 * R) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
  have hinv1 : ‖(TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) (R + k))⁻¹‖ ≤ invC (-(q ^ 2)) := hb_d1
  have hinv2 : ‖(TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * R + k))⁻¹‖ ≤ invC (q ^ 2) := hb_d2
  have hinv3 : ‖(TauCeti.qPochhammer (q ^ 2) (q ^ 2) k)⁻¹‖ ≤ invC (q ^ 2) := hb_d3
  have hnorm_prod :
      ‖twovarBaileyAlpha a q R‖ *
          (‖TauCeti.qPochhammerInf (q ^ 4) (q ^ 4)‖ * (‖q‖ ^ (2 * R) * (‖q‖ ^ 2) ^ k) *
            ‖TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * R + 2 * k)‖ *
            (‖(TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) (R + k))⁻¹‖ *
              (‖(TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * R + k))⁻¹‖ *
                ‖(TauCeti.qPochhammer (q ^ 2) (q ^ 2) k)⁻¹‖))) ≤
        (2 * (‖q‖ ^ (R ^ 2) * M ^ R)) *
          (‖TauCeti.qPochhammerInf (q ^ 4) (q ^ 4)‖ * (1 * (‖q‖ ^ 2) ^ k) *
            Real.exp (‖q ^ 2‖ / (1 - ‖q ^ 2‖)) *
            (invC (-(q ^ 2)) * (invC (q ^ 2) * invC (q ^ 2)))) := by
    rw [show 2 * R + 2 * k = 2 * (R + k) by omega]
    gcongr
  refine hnorm_prod.trans_eq ?_
  dsimp only [K0]
  ring

/-- Bailey-transform expansion of `Papers.arxiv_2605_15107.heckePa a q` for $a \ne 0$ and
$\lVert q \rVert < 1$. -/
theorem heckePa_eq_tsum_bailey {a q : ℂ} (ha : a ≠ 0) (hq : ‖q‖ < 1) :
    heckePa a q = ∑' R : ℕ, twovarBaileyAlpha a q R * heckeConjGamma q R := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hbt := bailey_transform (isBaileyPair_twovar ha hq) (isConjugateBaileyPair_hecke hq)
    (summable_twovar_bailey_double a hq)
  rw [← hbt.2.2, heckePa_def, heckeSa_def, ← tsum_mul_left]
  refine tsum_congr fun N ↦ ?_
  have hne := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq2 (2 * N)
  rw [twovarBaileyBeta_def, heckeConjDelta_def]
  field_simp [hne]

private def zeroOrPosNegEquiv : Unit ⊕ (ℕ ⊕ ℕ) ≃ ℤ where
  toFun
    | Sum.inl () => 0
    | Sum.inr (Sum.inl n) => ((n + 1 : ℕ) : ℤ)
    | Sum.inr (Sum.inr n) => Int.negSucc n
  invFun
    | Int.ofNat 0 => Sum.inl ()
    | Int.ofNat (n + 1) => Sum.inr (Sum.inl n)
    | Int.negSucc n => Sum.inr (Sum.inr n)
  left_inv
    | Sum.inl () => rfl
    | Sum.inr (Sum.inl _) => rfl
    | Sum.inr (Sum.inr _) => rfl
  right_inv
    | Int.ofNat 0 => rfl
    | Int.ofNat (_ + 1) => rfl
    | Int.negSucc _ => rfl

private lemma summable_heckePa_bailey_branch (b : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun R : ℕ ↦ (-1 : ℂ) ^ R * b ^ R * q ^ (R ^ 2) * heckeConjGamma q R := by
  let S : ℝ := 2 * ∑' s : ℕ, ‖q‖ ^ s
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  refine Summable.of_norm_bounded ((summable_norm_sq_mul_pow hq ‖b‖).mul_left S) fun R ↦ ?_
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hg := heckeConjGamma_norm_le hq R
  calc
    ‖b‖ ^ R * ‖q‖ ^ (R ^ 2) * ‖heckeConjGamma q R‖
        ≤ ‖b‖ ^ R * ‖q‖ ^ (R ^ 2) * S := by gcongr
    _ = S * (‖q‖ ^ (R ^ 2) * ‖b‖ ^ R) := by ring

private lemma tsum_zero_pos_neg {f : ℤ → ℂ} (hpos : Summable fun n : ℕ ↦ f ((n + 1 : ℕ) : ℤ))
    (hneg : Summable fun n : ℕ ↦ f (Int.negSucc n)) :
    (∑' h : ℤ, f h) =
      f 0 + ((∑' n : ℕ, f ((n + 1 : ℕ) : ℤ)) + ∑' n : ℕ, f (Int.negSucc n)) := by
  have hu : Summable fun _ : Unit ↦ f 0 := Summable.of_finite
  have hpn : Summable (Sum.elim (fun n : ℕ ↦ f ((n + 1 : ℕ) : ℤ)) (fun n ↦ f (Int.negSucc n))) :=
    Summable.sum _ hpos hneg
  have heq : ∀ c : Unit ⊕ (ℕ ⊕ ℕ), f (zeroOrPosNegEquiv c) =
      Sum.elim (fun _ : Unit ↦ f 0)
        (Sum.elim (fun n : ℕ ↦ f ((n + 1 : ℕ) : ℤ)) (fun n ↦ f (Int.negSucc n))) c := by
    rintro (⟨⟩ | (n | n)) <;> rfl
  have h1 :
      (∑' c : Unit ⊕ (ℕ ⊕ ℕ),
        Sum.elim (fun _ : Unit ↦ f 0)
          (Sum.elim (fun n : ℕ ↦ f ((n + 1 : ℕ) : ℤ)) (fun n ↦ f (Int.negSucc n))) c) =
        (∑' _ : Unit, f 0) +
          ∑' x : ℕ ⊕ ℕ, Sum.elim (fun n : ℕ ↦ f ((n + 1 : ℕ) : ℤ)) (fun n ↦ f (Int.negSucc n)) x :=
    Summable.tsum_sum hu hpn
  rw [← zeroOrPosNegEquiv.tsum_eq f, tsum_congr heq, h1, tsum_fintype,
    Fintype.sum_unique, Summable.tsum_sum hpos hneg]
  rfl

/-- Bilateral master identity: for $a \ne 0$ and $\lVert q \rVert < 1$,
$P_a(q) = \sum_{h \in \mathbb{Z}} (-1)^h a^h q^{h^2} \gamma_{|h|}$. -/
theorem heckePa_eq_tsum_int {a q : ℂ} (ha : a ≠ 0) (hq : ‖q‖ < 1) :
    heckePa a q = ∑' h : ℤ, (-1 : ℂ) ^ h * a ^ h * q ^ (h ^ 2) * heckeConjGamma q h.natAbs := by
  let f : ℤ → ℂ := fun h ↦ (-1 : ℂ) ^ h * a ^ h * q ^ (h ^ 2) * heckeConjGamma q h.natAbs
  have hf_pos : Summable fun n : ℕ ↦ f ((n + 1 : ℕ) : ℤ) :=
    ((summable_nat_add_iff 1).mpr (summable_heckePa_bailey_branch a hq)).congr fun n ↦ by
      dsimp only [f]
      rw [Int.natAbs_natCast, zpow_natCast (-1 : ℂ), zpow_natCast a,
        show (((n + 1 : ℕ) : ℤ)) ^ 2 = (((n + 1) ^ 2 : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast q]
  have hf_neg : Summable fun n : ℕ ↦ f (Int.negSucc n) :=
    ((summable_nat_add_iff 1).mpr (summable_heckePa_bailey_branch a⁻¹ hq)).congr fun n ↦ by
      dsimp only [f]
      rw [Int.natAbs_negSucc, Int.negSucc_eq, show -((n : ℤ) + 1) = -((n + 1 : ℕ) : ℤ) by
          push_cast; ring,
        neg_one_zpow_neg ((n + 1 : ℕ) : ℤ), zpow_natCast (-1 : ℂ), zpow_neg a,
        zpow_natCast a, ← inv_pow a,
        show (-((n + 1 : ℕ) : ℤ)) ^ 2 = (((n + 1) ^ 2 : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast q]
  have hbailey_sum : Summable fun R : ℕ ↦ twovarBaileyAlpha a q R * heckeConjGamma q R :=
    (bailey_transform (isBaileyPair_twovar ha hq) (isConjugateBaileyPair_hecke hq)
      (summable_twovar_bailey_double a hq)).2.1
  rw [tsum_zero_pos_neg hf_pos hf_neg, heckePa_eq_tsum_bailey ha hq,
    hbailey_sum.tsum_eq_zero_add, twovarBaileyAlpha_zero, one_mul,
    show f 0 = heckeConjGamma q 0 by simp [f]]
  congr 1
  rw [← hf_pos.tsum_add hf_neg]
  refine tsum_congr fun n ↦ ?_
  rw [twovarBaileyAlpha_succ]
  dsimp only [f]
  rw [Int.natAbs_natCast, Int.natAbs_negSucc, Int.negSucc_eq,
    show -((n : ℤ) + 1) = -((n + 1 : ℕ) : ℤ) by push_cast; ring,
    neg_one_zpow_neg ((n + 1 : ℕ) : ℤ), zpow_natCast (-1 : ℂ), zpow_natCast a,
    show (((n + 1 : ℕ) : ℤ)) ^ 2 = (((n + 1) ^ 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast q,
    show (-((n + 1 : ℕ) : ℤ)) ^ 2 = (((n + 1) ^ 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast q]
  ring

end BaileyPairAndTransform

/-! ### Parity separation and proof of the two-variable theorem -/

section TwoVarMainTheorem

private def evenOddEquiv : ℕ ⊕ ℕ ≃ ℕ where
  toFun
    | Sum.inl r => 2 * r
    | Sum.inr r => 2 * r + 1
  invFun n := if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr (n / 2)
  left_inv
    | Sum.inl r => by simp [Nat.mul_mod_right]
    | Sum.inr r => by
      dsimp only
      have hmod : (2 * r + 1) % 2 = 1 := by omega
      simp [hmod, show (2 * r + 1) / 2 = r by omega]
  right_inv n := by
    dsimp only
    rcases Nat.even_or_odd' n with ⟨r, rfl | rfl⟩
    · simp [Nat.mul_mod_right]
    · have hmod : (2 * r + 1) % 2 = 1 := by omega
      simp [hmod, show (2 * r + 1) / 2 = r by omega]

private lemma tsum_even_add_odd {f : ℕ → ℂ} (hf : Summable f) :
    (∑' n : ℕ, f n) = (∑' r : ℕ, f (2 * r)) + ∑' r : ℕ, f (2 * r + 1) := by
  have he : Summable fun r : ℕ ↦ f (2 * r) :=
    hf.comp_injective fun _ _ h ↦ by omega
  have ho : Summable fun r : ℕ ↦ f (2 * r + 1) :=
    hf.comp_injective fun _ _ h ↦ by omega
  rw [← evenOddEquiv.tsum_eq f]
  exact Summable.tsum_sum he ho

private lemma heckePa_split_even_odd {a q : ℂ} (ha : a ≠ 0) (hq : ‖q‖ < 1) :
    heckePa a q =
        (∑' r : ℕ, twovarBaileyAlpha a q (2 * r) * heckeConjGamma q (2 * r)) +
          ∑' r : ℕ, twovarBaileyAlpha a q (2 * r + 1) * heckeConjGamma q (2 * r + 1) ∧
      heckePa a (-q) =
        (∑' r : ℕ, twovarBaileyAlpha a q (2 * r) * heckeConjGamma q (2 * r)) -
          ∑' r : ℕ, twovarBaileyAlpha a q (2 * r + 1) * heckeConjGamma q (2 * r + 1) := by
  have hneg_q : ‖-q‖ < 1 := by simpa only [norm_neg] using hq
  have hsum_pos : Summable fun R : ℕ ↦ twovarBaileyAlpha a q R * heckeConjGamma q R :=
    (bailey_transform (isBaileyPair_twovar ha hq) (isConjugateBaileyPair_hecke hq)
      (summable_twovar_bailey_double a hq)).2.1
  have hsum_neg : Summable fun R : ℕ ↦ twovarBaileyAlpha a (-q) R * heckeConjGamma (-q) R :=
    (bailey_transform (isBaileyPair_twovar ha hneg_q) (isConjugateBaileyPair_hecke hneg_q)
      (summable_twovar_bailey_double a hneg_q)).2.1
  have hpa_pos : heckePa a q =
      (∑' r : ℕ, twovarBaileyAlpha a q (2 * r) * heckeConjGamma q (2 * r)) +
        ∑' r : ℕ, twovarBaileyAlpha a q (2 * r + 1) * heckeConjGamma q (2 * r + 1) := by
    rw [heckePa_eq_tsum_bailey ha hq]
    exact tsum_even_add_odd hsum_pos
  have hpa_neg : heckePa a (-q) =
      (∑' r : ℕ, twovarBaileyAlpha a (-q) (2 * r) * heckeConjGamma (-q) (2 * r)) +
        ∑' r : ℕ, twovarBaileyAlpha a (-q) (2 * r + 1) * heckeConjGamma (-q) (2 * r + 1) := by
    rw [heckePa_eq_tsum_bailey ha hneg_q]
    exact tsum_even_add_odd hsum_neg
  have heven :
      (∑' r : ℕ, twovarBaileyAlpha a (-q) (2 * r) * heckeConjGamma (-q) (2 * r)) =
        ∑' r : ℕ, twovarBaileyAlpha a q (2 * r) * heckeConjGamma q (2 * r) := by
    refine tsum_congr fun r ↦ ?_
    rw [heckeConjGamma_neg]
    cases r with
    | zero => simp
    | succ r =>
      have hexp : (2 * (r + 1)) ^ 2 = 2 * (2 * (r + 1) ^ 2) := by ring
      rw [twovarBaileyAlpha_def, twovarBaileyAlpha_def, ite_eq_right (by omega),
        ite_eq_right (by omega), hexp, pow_mul (-q), neg_sq, ← pow_mul q]
  have hodd :
      (∑' r : ℕ, twovarBaileyAlpha a (-q) (2 * r + 1) * heckeConjGamma (-q) (2 * r + 1)) =
        -∑' r : ℕ, twovarBaileyAlpha a q (2 * r + 1) * heckeConjGamma q (2 * r + 1) := by
    rw [← tsum_neg]
    refine tsum_congr fun r ↦ ?_
    rw [heckeConjGamma_neg, twovarBaileyAlpha_succ, twovarBaileyAlpha_succ]
    have hsq : (-q) ^ ((2 * r + 1) ^ 2) = -(q ^ ((2 * r + 1) ^ 2)) := by
      rw [neg_eq_neg_one_mul q, mul_pow,
        show (2 * r + 1) ^ 2 = 2 * (2 * r ^ 2 + 2 * r) + 1 by ring, pow_succ, pow_mul (-1 : ℂ),
        neg_one_sq, one_pow, one_mul, neg_one_mul]
    rw [hsq]
    ring
  refine ⟨hpa_pos, ?_⟩
  rw [hpa_neg, heven, hodd, sub_eq_add_neg]

private lemma even_part_heckePa_eq {a q : ℂ} (ha : a ≠ 0) (hq : ‖q‖ < 1) :
    sieveFilter 2 0 (heckePa a) q =
      ∑' r : ℕ, twovarBaileyAlpha a q (2 * r) * heckeConjGamma q (2 * r) := by
  obtain ⟨hpos, hneg⟩ := heckePa_split_even_odd ha hq
  rw [sieveFilter_two_zero, hpos, hneg]
  ring

private lemma odd_part_heckePa_eq {a q : ℂ} (ha : a ≠ 0) (hq : ‖q‖ < 1) :
    sieveFilter 2 1 (heckePa a) q =
      ∑' r : ℕ, twovarBaileyAlpha a q (2 * r + 1) * heckeConjGamma q (2 * r + 1) := by
  obtain ⟨hpos, hneg⟩ := heckePa_split_even_odd ha hq
  rw [sieveFilter_two_one, hpos, hneg]
  ring

/-- Bilateral even-part expansion: for $a \ne 0$ and $\lVert q \rVert < 1$,
$P_a(q) \mid \mathcal{S}_{2, 0} = \sum_{r \in \mathbb{Z}} a^{2 r} q^{4 r^2} \gamma_{2 |r|}$. -/
theorem sieveFilter_two_zero_heckePa_eq_tsum_int {a q : ℂ} (ha : a ≠ 0) (hq : ‖q‖ < 1) :
    sieveFilter 2 0 (heckePa a) q =
      ∑' r : ℤ, a ^ (2 * r) * q ^ (4 * r ^ 2) * heckeConjGamma q (2 * r.natAbs) := by
  have hsum_bailey : Summable fun R : ℕ ↦ twovarBaileyAlpha a q R * heckeConjGamma q R :=
    (bailey_transform (isBaileyPair_twovar ha hq) (isConjugateBaileyPair_hecke hq)
      (summable_twovar_bailey_double a hq)).2.1
  have hsum_even : Summable fun r : ℕ ↦ twovarBaileyAlpha a q (2 * r) * heckeConjGamma q (2 * r) :=
    hsum_bailey.comp_injective fun _ _ h ↦ by omega
  have hq4 : ‖q ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hgamma_even : ∀ r : ℕ, ‖heckeConjGamma q (2 * r)‖ ≤ 2 * ∑' s : ℕ, ‖q‖ ^ s :=
    fun r ↦ heckeConjGamma_norm_le hq (2 * r)
  have hbranch : ∀ b : ℂ, Summable fun r : ℕ ↦ b ^ r * q ^ (4 * r ^ 2) * heckeConjGamma q (2 * r) :=
    fun b ↦ Summable.of_norm_bounded
      ((summable_norm_sq_mul_pow hq4 ‖b‖).mul_left (2 * ∑' s : ℕ, ‖q‖ ^ s)) fun r ↦ by
        simp only [norm_mul, norm_pow]
        have hg := hgamma_even r
        calc
          ‖b‖ ^ r * ‖q‖ ^ (4 * r ^ 2) * ‖heckeConjGamma q (2 * r)‖
              ≤ ‖b‖ ^ r * (‖q‖ ^ 4) ^ (r ^ 2) * (2 * ∑' s : ℕ, ‖q‖ ^ s) := by
                rw [← pow_mul, mul_comm 4 (r ^ 2)]
                gcongr
          _ = (2 * ∑' s : ℕ, ‖q‖ ^ s) * ((‖q‖ ^ 4) ^ (r ^ 2) * ‖b‖ ^ r) := by ring
  let g : ℤ → ℂ := fun r ↦ a ^ (2 * r) * q ^ (4 * r ^ 2) * heckeConjGamma q (2 * r.natAbs)
  have hg_pos : Summable fun n : ℕ ↦ g ((n + 1 : ℕ) : ℤ) :=
    ((summable_nat_add_iff 1).mpr (hbranch (a ^ 2))).congr fun n ↦ by
      dsimp only [g]
      rw [Int.natAbs_natCast, show (2 : ℤ) * ((n + 1 : ℕ) : ℤ) = ((2 * (n + 1) : ℕ) : ℤ) by
        push_cast; ring, zpow_natCast, show 4 * ((n + 1 : ℕ) : ℤ) ^ 2 = ((4 * (n + 1) ^ 2 : ℕ) : ℤ)
        by push_cast; ring, zpow_natCast, pow_mul a 2 (n + 1)]
  have hg_neg : Summable fun n : ℕ ↦ g (Int.negSucc n) :=
    ((summable_nat_add_iff 1).mpr (hbranch ((a ^ 2)⁻¹))).congr fun n ↦ by
      dsimp only [g]
      have ha2 : (a ^ 2)⁻¹ ^ (n + 1) = a ^ (2 * Int.negSucc n) := by
        rw [Int.negSucc_eq, show (2 : ℤ) * -((n : ℤ) + 1) = -((2 * (n + 1) : ℕ) : ℤ) by
            push_cast; ring,
          zpow_neg a, zpow_natCast a, pow_mul a 2 (n + 1), ← inv_pow (a ^ 2)]
      have hq4' : q ^ (4 * (n + 1) ^ 2) = q ^ (4 * (Int.negSucc n) ^ 2) := by
        rw [Int.negSucc_eq,
          show 4 * (-((n : ℤ) + 1)) ^ 2 = ((4 * (n + 1) ^ 2 : ℕ) : ℤ) by push_cast; ring,
          zpow_natCast q]
      rw [Int.natAbs_negSucc, ha2, hq4']
  rw [even_part_heckePa_eq ha hq, tsum_zero_pos_neg hg_pos hg_neg,
    hsum_even.tsum_eq_zero_add, mul_zero, twovarBaileyAlpha_zero, one_mul,
    show g 0 = heckeConjGamma q 0 by simp [g]]
  congr 1
  rw [← hg_pos.tsum_add hg_neg]
  refine tsum_congr fun n ↦ ?_
  rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, twovarBaileyAlpha_succ,
    show (2 * n + 1 + 1 : ℕ) = 2 * (n + 1) by omega,
    show (-1 : ℂ) ^ (2 * (n + 1)) = 1 by rw [pow_mul, neg_one_sq, one_pow], one_mul,
    show (2 * (n + 1)) ^ 2 = 4 * (n + 1) ^ 2 by ring]
  dsimp only [g]
  have hq4p : q ^ (4 * ((n + 1 : ℕ) : ℤ) ^ 2) = q ^ (4 * (n + 1) ^ 2) := by
    rw [show 4 * ((n + 1 : ℕ) : ℤ) ^ 2 = ((4 * (n + 1) ^ 2 : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast q]
  have hq4n : q ^ (4 * (Int.negSucc n) ^ 2) = q ^ (4 * (n + 1) ^ 2) := by
    rw [Int.negSucc_eq,
      show 4 * (-((n : ℤ) + 1)) ^ 2 = ((4 * (n + 1) ^ 2 : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast q]
  have hap : a ^ (2 * ((n + 1 : ℕ) : ℤ)) = a ^ (2 * (n + 1)) := by
    rw [show 2 * ((n + 1 : ℕ) : ℤ) = ((2 * (n + 1) : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast a]
  have han : a ^ (2 * Int.negSucc n) = a ^ (-((2 * (n + 1) : ℕ) : ℤ)) := by
    rw [Int.negSucc_eq,
      show (2 : ℤ) * -((n : ℤ) + 1) = -((2 * (n + 1) : ℕ) : ℤ) by push_cast; ring]
  rw [Int.natAbs_natCast, Int.natAbs_negSucc, hq4p, hq4n, hap, han]
  ring

/-- Shifted-index tail identity for `Papers.arxiv_2605_15107.heckeConjGamma`: for
$\lVert q \rVert < 1$ and
$r \in \mathbb{N}$,
$q^{4 r^2} \gamma_{2 r} = (-1)^r q^{-2 r^2} \sum_{n \ge r} (-1)^n q^{6 n^2 + 4 n}
(1 + q^{4 n + 2})$. -/
theorem pow_four_sq_mul_heckeConjGamma_two_mul {q : ℂ} (hq : ‖q‖ < 1) (r : ℕ) :
    q ^ (4 * r ^ 2) * heckeConjGamma q (2 * r) =
      (-1 : ℂ) ^ r * q ^ (-(2 * (r : ℤ) ^ 2)) *
        ∑' n : ℕ, if r ≤ n then (-1 : ℂ) ^ n * q ^ (6 * n ^ 2 + 4 * n) * (1 + q ^ (4 * n + 2))
          else 0 := by
  by_cases hq0 : q = 0
  · subst hq0
    cases r with
    | zero =>
      simp only [mul_zero, zero_pow, OfNat.ofNat_ne_zero, not_false_eq_true, one_mul,
        heckeConjGamma_def, pow_zero, zero_add, CharP.cast_eq_zero, ne_eq, neg_zero, zpow_zero,
        Nat.zero_le, ↓reduceIte]
    | succ r =>
      have hexp1 : 4 * (r + 1) ^ 2 ≠ 0 := Nat.mul_ne_zero (by decide) (pow_ne_zero 2 (by omega))
      have hexp2 : (-(2 * ((r + 1 : ℕ) : ℤ) ^ 2)) ≠ 0 := by
        have hpos : (0 : ℤ) < 2 * ((r + 1 : ℕ) : ℤ) ^ 2 := by positivity
        omega
      rw [zero_pow hexp1, zero_mul, zero_zpow _ hexp2, mul_zero, zero_mul]
  · rw [heckeConjGamma_def, ← mul_assoc, ← pow_add]
    have hinj : Function.Injective (fun s : ℕ ↦ r + s) := fun _ _ h ↦ Nat.add_left_cancel h
    have hts := hinj.tsum_eq
      (f := fun n : ℕ ↦
        if r ≤ n then (-1 : ℂ) ^ n * q ^ (6 * n ^ 2 + 4 * n) * (1 + q ^ (4 * n + 2)) else 0)
      fun n hn ↦ by
        by_cases hrn : r ≤ n
        · exact ⟨n - r, Nat.add_sub_of_le hrn⟩
        · simp [hrn] at hn
    rw [← hts, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun s ↦ ?_
    simp only [Nat.le_add_right, ↓reduceIte]
    have hsign : (-1 : ℂ) ^ r * (-1 : ℂ) ^ (r + s) = (-1 : ℂ) ^ s := by
      rw [← pow_add, show r + (r + s) = 2 * r + s by omega, pow_add, pow_mul, neg_one_sq,
        one_pow, one_mul]
    have hexpZ :
        (-(2 * (r : ℤ) ^ 2)) + ((6 * (r + s) ^ 2 + 4 * (r + s) : ℕ) : ℤ) =
          ((4 * r ^ 2 + 2 * (2 * r) + (6 * s ^ 2 + (6 * (2 * r) + 4) * s) : ℕ) : ℤ) := by
      push_cast; ring
    have hqpow :
        q ^ (-(2 * (r : ℤ) ^ 2)) * q ^ (6 * (r + s) ^ 2 + 4 * (r + s)) =
          q ^ (4 * r ^ 2 + 2 * (2 * r)) * q ^ (6 * s ^ 2 + (6 * (2 * r) + 4) * s) := by
      rw [← zpow_natCast q (6 * (r + s) ^ 2 + 4 * (r + s)), ← zpow_add₀ hq0, hexpZ,
        zpow_natCast, pow_add]
    have h12 : 2 * (2 * r) + 4 * s + 2 = 4 * (r + s) + 2 := by omega
    rw [h12]
    calc
      q ^ (4 * r ^ 2 + 2 * (2 * r)) *
          ((-1 : ℂ) ^ s * q ^ (6 * s ^ 2 + (6 * (2 * r) + 4) * s) * (1 + q ^ (4 * (r + s) + 2)))
          = (-1 : ℂ) ^ s *
              (q ^ (4 * r ^ 2 + 2 * (2 * r)) * q ^ (6 * s ^ 2 + (6 * (2 * r) + 4) * s)) *
              (1 + q ^ (4 * (r + s) + 2)) := by ring
      _ = ((-1 : ℂ) ^ r * (-1 : ℂ) ^ (r + s)) *
            (q ^ (-(2 * (r : ℤ) ^ 2)) * q ^ (6 * (r + s) ^ 2 + 4 * (r + s))) *
            (1 + q ^ (4 * (r + s) + 2)) := by rw [hsign, hqpow]
      _ = (-1 : ℂ) ^ r * q ^ (-(2 * (r : ℤ) ^ 2)) *
            ((-1 : ℂ) ^ (r + s) * q ^ (6 * (r + s) ^ 2 + 4 * (r + s)) *
              (1 + q ^ (4 * (r + s) + 2))) := by ring

private lemma evenDouble_summable (a : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun p : ℕ × ℤ ↦
      if p.2.natAbs ≤ p.1 then
        (-1 : ℂ) ^ p.1 * q ^ (6 * p.1 ^ 2 + 4 * p.1) * (1 + q ^ (4 * p.1 + 2)) *
          ((-1 : ℂ) ^ p.2 * a ^ (2 * p.2) * q ^ (-(2 * p.2 ^ 2)))
      else 0 := by
  let K : ℕ × ℤ → ℂ := fun p ↦
    if p.2.natAbs ≤ p.1 then
      (-1 : ℂ) ^ p.1 * q ^ (6 * p.1 ^ 2 + 4 * p.1) * (1 + q ^ (4 * p.1 + 2)) *
        ((-1 : ℂ) ^ p.2 * a ^ (2 * p.2) * q ^ (-(2 * p.2 ^ 2)))
    else 0
  let φ : ℤ × ℕ → ℕ × ℤ := fun p ↦ (p.1.natAbs + p.2, p.1)
  have hφ_inj : Function.Injective φ := fun ⟨j₁, s₁⟩ ⟨j₂, s₂⟩ h ↦ by
    simp only [φ, Prod.mk.injEq] at h
    exact Prod.ext h.2 (by rw [h.2] at h; exact Nat.add_left_cancel h.1)
  have hsupp : ∀ p : ℕ × ℤ, p ∉ Set.range φ → K p = 0 := by
    rintro ⟨n, j⟩ hne
    by_cases hjn : j.natAbs ≤ n
    · exact (hne ⟨(j, n - j.natAbs), Prod.ext (Nat.add_sub_of_le hjn) rfl⟩).elim
    · exact ite_eq_right_iff.mpr fun h ↦ (hjn h).elim
  have hq4 : ‖q ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hJ_pos : Summable fun k : ℕ ↦ ‖q ^ 4‖ ^ (k ^ 2) * ‖a ^ 2‖ ^ k :=
    summable_norm_sq_mul_pow hq4 ‖a ^ 2‖
  have hJ_neg : Summable fun k : ℕ ↦ ‖q ^ 4‖ ^ (k ^ 2) * ‖(a ^ 2)⁻¹‖ ^ k :=
    summable_norm_sq_mul_pow hq4 ‖(a ^ 2)⁻¹‖
  have hJ : Summable fun j : ℤ ↦ 2 * ‖a ^ (2 * j)‖ * ‖q‖ ^ (4 * j.natAbs ^ 2) := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · refine (hJ_pos.mul_left 2).congr fun k ↦ ?_
      rw [show (2 : ℤ) * (k : ℤ) = ((2 * k : ℕ) : ℤ) by push_cast; ring, zpow_natCast a,
        pow_mul a 2 k, Int.natAbs_natCast, norm_pow (a ^ 2) k, norm_pow q 4,
        ← pow_mul ‖q‖ 4 (k ^ 2)]
      ring
    · refine (hJ_neg.mul_left 2).congr fun k ↦ ?_
      have ha2 : ‖(a ^ 2)⁻¹‖ ^ k = ‖a ^ (2 * -(k : ℤ))‖ := by
        rw [show (2 : ℤ) * -(k : ℤ) = -((2 * k : ℕ) : ℤ) by push_cast; ring, zpow_neg a,
          zpow_natCast a, pow_mul a 2 k, ← inv_pow (a ^ 2), norm_pow (a ^ 2)⁻¹ k]
      rw [ha2, Int.natAbs_neg, Int.natAbs_natCast, norm_pow q 4, ← pow_mul ‖q‖ 4 (k ^ 2)]
      ring
  have hS : Summable fun s : ℕ ↦ ‖q‖ ^ s := summable_geometric_of_lt_one (norm_nonneg q) hq
  have hKφ : Summable (K ∘ φ) := by
    refine Summable.of_norm_bounded (hJ.mul_of_nonneg hS
      (fun j ↦ by positivity) (fun s ↦ pow_nonneg (norm_nonneg q) s)) fun ⟨j, s⟩ ↦ ?_
    dsimp only [Function.comp_apply, K, φ]
    simp only [Nat.le_add_right, ↓reduceIte]
    have hqprod :
        q ^ (6 * (j.natAbs + s) ^ 2 + 4 * (j.natAbs + s)) * q ^ (-(2 * j ^ 2)) =
          q ^ (4 * j.natAbs ^ 2 + 4 * j.natAbs + 12 * j.natAbs * s + 6 * s ^ 2 + 4 * s) := by
      by_cases hq0 : q = 0
      · subst hq0
        by_cases hjs : j.natAbs + s = 0
        · have hj0 : j = 0 := by omega
          have hs0 : s = 0 := by omega
          subst hj0; subst hs0; simp
        · have h1 : 6 * (j.natAbs + s) ^ 2 + 4 * (j.natAbs + s) ≠ 0 := by
            have : 1 ≤ j.natAbs + s := Nat.pos_of_ne_zero hjs
            nlinarith
          have h2 :
              4 * j.natAbs ^ 2 + 4 * j.natAbs + 12 * j.natAbs * s + 6 * s ^ 2 + 4 * s ≠ 0 := by
            rcases Nat.pos_iff_ne_zero.mpr hjs with hpos
            have : 1 ≤ j.natAbs ∨ 1 ≤ s := by omega
            rcases this with hj1 | hs1 <;> positivity
          rw [zero_pow h1, zero_mul, zero_pow h2]
      · rw [← zpow_natCast q (6 * (j.natAbs + s) ^ 2 + 4 * (j.natAbs + s)), ← zpow_add₀ hq0]
        have hexp :
            ((6 * (j.natAbs + s) ^ 2 + 4 * (j.natAbs + s) : ℕ) : ℤ) + -(2 * j ^ 2) =
              ((4 * j.natAbs ^ 2 + 4 * j.natAbs + 12 * j.natAbs * s + 6 * s ^ 2 + 4 * s : ℕ) :
                ℤ) := by
          have hj2 : j ^ 2 = (j.natAbs : ℤ) ^ 2 := (Int.natAbs_sq j).symm
          rw [hj2]
          push_cast; ring
        rw [hexp, zpow_natCast]
    have hrew :
        (-1 : ℂ) ^ (j.natAbs + s) * q ^ (6 * (j.natAbs + s) ^ 2 + 4 * (j.natAbs + s)) *
            (1 + q ^ (4 * (j.natAbs + s) + 2)) *
            ((-1 : ℂ) ^ j * a ^ (2 * j) * q ^ (-(2 * j ^ 2))) =
          (-1 : ℂ) ^ (j.natAbs + s) * (-1 : ℂ) ^ j * a ^ (2 * j) *
            (q ^ (6 * (j.natAbs + s) ^ 2 + 4 * (j.natAbs + s)) * q ^ (-(2 * j ^ 2))) *
            (1 + q ^ (4 * (j.natAbs + s) + 2)) := by ring
    rw [hrew, hqprod, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_zpow, norm_neg,
      norm_one, one_pow, one_zpow, one_mul, one_mul, norm_pow]
    have hqs :
        ‖q‖ ^ (4 * j.natAbs ^ 2 + 4 * j.natAbs + 12 * j.natAbs * s + 6 * s ^ 2 + 4 * s) ≤
          ‖q‖ ^ (4 * j.natAbs ^ 2) * ‖q‖ ^ s := by
      rw [← pow_add]
      refine pow_le_pow_of_le_one (norm_nonneg q) hq.le ?_
      have hs6 : s ≤ 6 * s ^ 2 + 4 * s := by nlinarith
      omega
    have h12 : ‖1 + q ^ (4 * (j.natAbs + s) + 2)‖ ≤ 2 := by
      refine (norm_add_le 1 _).trans ?_
      rw [norm_one, norm_pow]
      linarith [pow_le_one₀ (norm_nonneg q) hq.le (n := 4 * (j.natAbs + s) + 2)]
    calc
      ‖a ^ (2 * j)‖ *
          ‖q‖ ^ (4 * j.natAbs ^ 2 + 4 * j.natAbs + 12 * j.natAbs * s + 6 * s ^ 2 + 4 * s) *
          ‖1 + q ^ (4 * (j.natAbs + s) + 2)‖
          ≤ ‖a ^ (2 * j)‖ * (‖q‖ ^ (4 * j.natAbs ^ 2) * ‖q‖ ^ s) * 2 := by gcongr
      _ = 2 * ‖a ^ (2 * j)‖ * ‖q‖ ^ (4 * j.natAbs ^ 2) * ‖q‖ ^ s := by ring
  exact (hφ_inj.summable_iff hsupp).mp hKφ

/-- Summability of the outer series on the right-hand side of
`Papers.arxiv_2605_15107.sieveFilter_two_zero_heckePa`
for every $a \in \mathbb{C}$ and $\lVert q \rVert < 1$. -/
theorem summable_twovar_even (a : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦
      (-1 : ℂ) ^ n * q ^ (6 * n ^ 2 + 4 * n) * (1 + q ^ (4 * n + 2)) *
        ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          (-1 : ℂ) ^ j * a ^ (2 * j) * q ^ (-(2 * j ^ 2)) := by
  have hD := evenDouble_summable a hq
  have hrow := (hD.hasSum.prod_fiberwise fun n ↦ (hD.prod_factor n).hasSum).summable
  refine hrow.congr fun n ↦ ?_
  rw [tsum_eq_sum (s := Finset.Icc (-(n : ℤ)) (n : ℤ))]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [ite_eq_left (by omega : j.natAbs ≤ n)]
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact ite_eq_right_iff.mpr fun h ↦ absurd (by omega : -(n : ℤ) ≤ j ∧ j ≤ n) hj

/-- Two-variable even-part Hecke-type identity: for $a \ne 0$ and $\lVert q \rVert < 1$,
$P_a(q) \mid \mathcal{S}_{2, 0} = \sum_{n = 0}^\infty (-1)^n q^{6 n^2 + 4 n} (1 + q^{4 n + 2})
\sum_{j = -n}^n (-1)^j a^{2 j} q^{-2 j^2}$. -/
theorem sieveFilter_two_zero_heckePa {a q : ℂ} (ha : a ≠ 0) (hq : ‖q‖ < 1) :
    sieveFilter 2 0 (heckePa a) q =
      ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (6 * n ^ 2 + 4 * n) * (1 + q ^ (4 * n + 2)) *
        ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          (-1 : ℂ) ^ j * a ^ (2 * j) * q ^ (-(2 * j ^ 2)) := by
  let E : ℕ → ℤ → ℂ := fun n j ↦
    if j.natAbs ≤ n then
      (-1 : ℂ) ^ n * q ^ (6 * n ^ 2 + 4 * n) * (1 + q ^ (4 * n + 2)) *
        ((-1 : ℂ) ^ j * a ^ (2 * j) * q ^ (-(2 * j ^ 2)))
    else 0
  have hD : Summable (Function.uncurry E) := evenDouble_summable a hq
  rw [sieveFilter_two_zero_heckePa_eq_tsum_int ha hq]
  have hcol :
      (∑' r : ℤ, a ^ (2 * r) * q ^ (4 * r ^ 2) * heckeConjGamma q (2 * r.natAbs)) =
        ∑' j : ℤ, ∑' n : ℕ, E n j := by
    refine tsum_congr fun j ↦ ?_
    have hsign : (-1 : ℂ) ^ j.natAbs = (-1 : ℂ) ^ j := by
      rcases Int.le_total 0 j with hj | hj
      · rw [← Int.natAbs_of_nonneg hj]
        exact (zpow_natCast (-1 : ℂ) j.natAbs).symm
      · have hj' : j = -(j.natAbs : ℤ) := by omega
        calc
          (-1 : ℂ) ^ j.natAbs = (-1 : ℂ) ^ (j.natAbs : ℤ) := (zpow_natCast (-1 : ℂ) j.natAbs).symm
          _ = (-1 : ℂ) ^ (-(j.natAbs : ℤ)) := (neg_one_zpow_neg (j.natAbs : ℤ)).symm
          _ = (-1 : ℂ) ^ j := by rw [← hj']
    have hsqZ : (j.natAbs : ℤ) ^ 2 = j ^ 2 := Int.natAbs_sq j
    have hqstep : q ^ (4 * j ^ 2) = q ^ (4 * j.natAbs ^ 2) := by
      have hexp : (4 : ℤ) * j ^ 2 = ((4 * j.natAbs ^ 2 : ℕ) : ℤ) := by
        calc
          (4 : ℤ) * j ^ 2 = 4 * (j.natAbs : ℤ) ^ 2 := by rw [hsqZ]
          _ = ((4 * j.natAbs ^ 2 : ℕ) : ℤ) := by push_cast; ring
      rw [hexp, zpow_natCast]
    calc
      a ^ (2 * j) * q ^ (4 * j ^ 2) * heckeConjGamma q (2 * j.natAbs)
          = a ^ (2 * j) * (q ^ (4 * j.natAbs ^ 2) * heckeConjGamma q (2 * j.natAbs)) := by
            rw [hqstep, mul_assoc]
      _ = a ^ (2 * j) * ((-1 : ℂ) ^ j.natAbs * q ^ (-(2 * (j.natAbs : ℤ) ^ 2)) *
            ∑' n : ℕ, if j.natAbs ≤ n then
              (-1 : ℂ) ^ n * q ^ (6 * n ^ 2 + 4 * n) * (1 + q ^ (4 * n + 2)) else 0) := by
            rw [pow_four_sq_mul_heckeConjGamma_two_mul hq j.natAbs]
      _ = ((-1 : ℂ) ^ j * a ^ (2 * j) * q ^ (-(2 * j ^ 2))) *
            ∑' n : ℕ, if j.natAbs ≤ n then
              (-1 : ℂ) ^ n * q ^ (6 * n ^ 2 + 4 * n) * (1 + q ^ (4 * n + 2)) else 0 := by
            rw [hsign, hsqZ]; ring
      _ = ∑' n : ℕ,
            ((-1 : ℂ) ^ j * a ^ (2 * j) * q ^ (-(2 * j ^ 2))) *
              (if j.natAbs ≤ n then
                (-1 : ℂ) ^ n * q ^ (6 * n ^ 2 + 4 * n) * (1 + q ^ (4 * n + 2)) else 0) :=
            tsum_mul_left.symm
      _ = ∑' n : ℕ, E n j := by
            refine tsum_congr fun n ↦ ?_
            dsimp only [E]
            split_ifs <;> ring
  have hSwap : (∑' j : ℤ, ∑' n : ℕ, E n j) = ∑' n : ℕ, ∑' j : ℤ, E n j :=
    Summable.tsum_comm hD
  rw [hcol, hSwap]
  refine tsum_congr fun n ↦ ?_
  rw [tsum_eq_sum (s := Finset.Icc (-(n : ℤ)) (n : ℤ))]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    dsimp only [E]
    rw [ite_eq_left (by omega : j.natAbs ≤ n)]
  · intro j hj
    rw [Finset.mem_Icc] at hj
    dsimp only [E]
    exact ite_eq_right_iff.mpr fun h ↦ absurd (by omega : -(n : ℤ) ≤ j ∧ j ≤ n) hj

/-- Intermediate odd-part expansion: for $a \ne 0$ and $\lVert q \rVert < 1$,
$P_a(q) \mid \mathcal{S}_{2, 1} = -\sum_{r = 0}^\infty (a^{2 r + 1} + a^{-2 r - 1})
q^{(2 r + 1)^2} \gamma_{2 r + 1}$. -/
theorem sieveFilter_two_one_heckePa_eq_tsum_nat {a q : ℂ} (ha : a ≠ 0) (hq : ‖q‖ < 1) :
    sieveFilter 2 1 (heckePa a) q =
      -∑' r : ℕ, (a ^ (2 * r + 1) + a ^ (-((2 * r + 1 : ℕ) : ℤ))) *
        q ^ ((2 * r + 1) ^ 2) * heckeConjGamma q (2 * r + 1) := by
  rw [odd_part_heckePa_eq ha hq, ← tsum_neg]
  refine tsum_congr fun r ↦ ?_
  rw [twovarBaileyAlpha_succ,
    show (-1 : ℂ) ^ (2 * r + 1) = -1 by
      rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]]
  ring

private noncomputable def oddKernel (a q : ℂ) (n j : ℕ) : ℂ :=
  (-1 : ℂ) ^ (n + 1) * q ^ (6 * n ^ 2 + 10 * n + 3) * (1 + q ^ (4 * n + 4)) *
    ((-1 : ℂ) ^ j * (a ^ (2 * j + 1) + a ^ (-((2 * j + 1 : ℕ) : ℤ))) *
      q ^ (-(2 * (j : ℤ) * (j + 1))))

private lemma oddDouble_F_summable (a : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun p : ℕ × ℕ ↦ oddKernel a q (p.1 + p.2) p.1 := by
  have hq4 : ‖q ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  let M : ℝ := max (‖a‖ ^ 2) ((‖a‖ ^ 2)⁻¹)
  have hM : 0 ≤ M := by positivity
  have hA : 0 ≤ ‖a‖ + ‖a⁻¹‖ := by positivity
  have hr_sum : Summable fun r : ℕ ↦ (2 * (‖a‖ + ‖a⁻¹‖)) * (‖q‖ ^ (4 * r ^ 2) * M ^ r) :=
    ((summable_norm_sq_mul_pow hq4 M).congr fun r ↦ by
      rw [norm_pow, ← pow_mul, mul_comm 4 (r ^ 2)]).mul_left (2 * (‖a‖ + ‖a⁻¹‖))
  have hs_sum : Summable fun s : ℕ ↦ ‖q‖ ^ s := summable_geometric_of_lt_one (norm_nonneg q) hq
  refine Summable.of_norm_bounded (hr_sum.mul_of_nonneg hs_sum
    (fun r ↦ mul_nonneg (by positivity)
      (mul_nonneg (pow_nonneg (norm_nonneg q) _) (pow_nonneg hM r)))
    (fun s ↦ pow_nonneg (norm_nonneg q) s)) fun ⟨r, s⟩ ↦ ?_
  dsimp only [oddKernel]
  have hqprod :
      q ^ (6 * (r + s) ^ 2 + 10 * (r + s) + 3) * q ^ (-(2 * (r : ℤ) * (r + 1))) =
        q ^ (4 * r ^ 2 + 8 * r + 3 + 6 * s ^ 2 + (12 * r + 10) * s) := by
    by_cases hq0 : q = 0
    · subst hq0
      have h1 : 6 * (r + s) ^ 2 + 10 * (r + s) + 3 ≠ 0 := by omega
      have h2 : 4 * r ^ 2 + 8 * r + 3 + 6 * s ^ 2 + (12 * r + 10) * s ≠ 0 := by omega
      rw [zero_pow h1, zero_mul, zero_pow h2]
    · rw [← zpow_natCast q (6 * (r + s) ^ 2 + 10 * (r + s) + 3), ← zpow_add₀ hq0]
      have hexp :
          ((6 * (r + s) ^ 2 + 10 * (r + s) + 3 : ℕ) : ℤ) + -(2 * (r : ℤ) * ((r : ℤ) + 1)) =
            ((4 * r ^ 2 + 8 * r + 3 + 6 * s ^ 2 + (12 * r + 10) * s : ℕ) : ℤ) := by
        push_cast; ring
      rw [hexp, zpow_natCast]
  have hrew :
      (-1 : ℂ) ^ (r + s + 1) * q ^ (6 * (r + s) ^ 2 + 10 * (r + s) + 3) *
          (1 + q ^ (4 * (r + s) + 4)) *
          ((-1 : ℂ) ^ r * (a ^ (2 * r + 1) + a ^ (-((2 * r + 1 : ℕ) : ℤ))) *
            q ^ (-(2 * (r : ℤ) * (r + 1)))) =
        (-1 : ℂ) ^ (r + s + 1) * (-1 : ℂ) ^ r *
          (a ^ (2 * r + 1) + a ^ (-((2 * r + 1 : ℕ) : ℤ))) *
          (q ^ (6 * (r + s) ^ 2 + 10 * (r + s) + 3) * q ^ (-(2 * (r : ℤ) * (r + 1)))) *
          (1 + q ^ (4 * (r + s) + 4)) := by ring
  rw [hrew, hqprod, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_neg,
    norm_one, one_pow, one_pow, one_mul, one_mul]
  have ha_le : ‖a ^ (2 * r + 1) + a ^ (-((2 * r + 1 : ℕ) : ℤ))‖ ≤ (‖a‖ + ‖a⁻¹‖) * M ^ r := by
    refine (norm_add_le _ _).trans ?_
    rw [zpow_neg, zpow_natCast, ← inv_pow, pow_succ a (2 * r), pow_succ a⁻¹ (2 * r),
      norm_mul, norm_mul, pow_mul a 2 r, pow_mul a⁻¹ 2 r, norm_pow, norm_pow, norm_pow, norm_pow,
      norm_inv]
    have h1 : (‖a‖ ^ 2) ^ r ≤ M ^ r := pow_le_pow_left₀ (by positivity) (le_max_left _ _) r
    have h2 : ((‖a‖⁻¹) ^ 2) ^ r ≤ M ^ r := by
      refine pow_le_pow_left₀ (by positivity) ?_ r
      rw [inv_pow]
      exact le_max_right _ _
    have hle_sum : (‖a‖ ^ 2) ^ r * ‖a‖ + ((‖a‖⁻¹) ^ 2) ^ r * ‖a‖⁻¹ ≤
        M ^ r * ‖a‖ + M ^ r * ‖a‖⁻¹ := by
      exact add_le_add (mul_le_mul_of_nonneg_right h1 (norm_nonneg a))
        (mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr (norm_nonneg a)))
    calc
      (‖a‖ ^ 2) ^ r * ‖a‖ + ((‖a‖⁻¹) ^ 2) ^ r * ‖a‖⁻¹ ≤ M ^ r * ‖a‖ + M ^ r * ‖a‖⁻¹ :=
        hle_sum
      _ = (‖a‖ + ‖a‖⁻¹) * M ^ r := by ring
  have hqs :
      ‖q‖ ^ (4 * r ^ 2 + 8 * r + 3 + 6 * s ^ 2 + (12 * r + 10) * s) ≤
        ‖q‖ ^ (4 * r ^ 2) * ‖q‖ ^ s := by
    rw [← pow_add]
    refine pow_le_pow_of_le_one (norm_nonneg q) hq.le ?_
    have hs10 : s ≤ 10 * s := by omega
    nlinarith
  have h12 : ‖1 + q ^ (4 * (r + s) + 4)‖ ≤ 2 := by
    refine (norm_add_le 1 _).trans ?_
    rw [norm_one, norm_pow]
    linarith [pow_le_one₀ (norm_nonneg q) hq.le (n := 4 * (r + s) + 4)]
  calc
    ‖a ^ (2 * r + 1) + a ^ (-((2 * r + 1 : ℕ) : ℤ))‖ *
        ‖q ^ (4 * r ^ 2 + 8 * r + 3 + 6 * s ^ 2 + (12 * r + 10) * s)‖ *
        ‖1 + q ^ (4 * (r + s) + 4)‖
        ≤ ((‖a‖ + ‖a⁻¹‖) * M ^ r) * (‖q‖ ^ (4 * r ^ 2) * ‖q‖ ^ s) * 2 := by
          rw [norm_pow]
          exact mul_le_mul (mul_le_mul ha_le hqs (by positivity) (by positivity)) h12
            (norm_nonneg _) (by positivity)
    _ = 2 * (‖a‖ + ‖a⁻¹‖) * (‖q‖ ^ (4 * r ^ 2) * M ^ r) * ‖q‖ ^ s := by
          rw [norm_inv]; ring

/-- Summability of the outer series on the right-hand side of
`Papers.arxiv_2605_15107.sieveFilter_two_one_heckePa`
for every $a \in \mathbb{C}$ and $\lVert q \rVert < 1$. -/
theorem summable_twovar_odd (a : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦
      (-1 : ℂ) ^ (n + 1) * q ^ (6 * n ^ 2 + 10 * n + 3) * (1 + q ^ (4 * n + 4)) *
        ∑ j ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ j * (a ^ (2 * j + 1) + a ^ (-((2 * j + 1 : ℕ) : ℤ))) *
            q ^ (-(2 * (j : ℤ) * (j + 1))) := by
  refine (QCalculus.summable_range_triangular (oddDouble_F_summable a hq)).congr fun n ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [oddKernel]

/-- Two-variable odd-part Hecke-type identity: for $a \ne 0$ and $\lVert q \rVert < 1$,
$P_a(q) \mid \mathcal{S}_{2, 1} = \sum_{n = 0}^\infty (-1)^{n + 1} q^{6 n^2 + 10 n + 3}
(1 + q^{4 n + 4}) \sum_{j = 0}^n (-1)^j (a^{2 j + 1} + a^{-2 j - 1}) q^{-2 j (j + 1)}$. -/
theorem sieveFilter_two_one_heckePa {a q : ℂ} (ha : a ≠ 0) (hq : ‖q‖ < 1) :
    sieveFilter 2 1 (heckePa a) q =
      ∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * q ^ (6 * n ^ 2 + 10 * n + 3) * (1 + q ^ (4 * n + 4)) *
        ∑ j ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ j * (a ^ (2 * j + 1) + a ^ (-((2 * j + 1 : ℕ) : ℤ))) *
            q ^ (-(2 * (j : ℤ) * (j + 1))) := by
  have htri := QCalculus.tsum_range_triangular (oddDouble_F_summable a hq)
  rw [sieveFilter_two_one_heckePa_eq_tsum_nat ha hq, ← tsum_neg]
  have hcol :
      (∑' r : ℕ, -((a ^ (2 * r + 1) + a ^ (-((2 * r + 1 : ℕ) : ℤ))) *
          q ^ ((2 * r + 1) ^ 2) * heckeConjGamma q (2 * r + 1))) =
        ∑' r : ℕ, ∑' s : ℕ, oddKernel a q (r + s) r := by
    refine tsum_congr fun r ↦ ?_
    rw [heckeConjGamma_def]
    have hexp_mul :
        q ^ ((2 * r + 1) ^ 2) * (q ^ (2 * (2 * r + 1)) * ∑' s : ℕ,
          (-1 : ℂ) ^ s * q ^ (6 * s ^ 2 + (6 * (2 * r + 1) + 4) * s) *
            (1 + q ^ (2 * (2 * r + 1) + 4 * s + 2))) =
        q ^ ((2 * r + 1) ^ 2 + 2 * (2 * r + 1)) * ∑' s : ℕ,
          (-1 : ℂ) ^ s * q ^ (6 * s ^ 2 + (6 * (2 * r + 1) + 4) * s) *
            (1 + q ^ (2 * (2 * r + 1) + 4 * s + 2)) := by
      rw [← mul_assoc, ← pow_add]
    rw [mul_assoc (a ^ (2 * r + 1) + a ^ (-((2 * r + 1 : ℕ) : ℤ))), hexp_mul,
      ← tsum_mul_left, ← tsum_mul_left, ← tsum_neg]
    refine tsum_congr fun s ↦ ?_
    dsimp only [oddKernel]
    have hsign : (-1 : ℂ) ^ (r + s + 1) * (-1 : ℂ) ^ r = -((-1 : ℂ) ^ s) := by
      rw [← pow_add, show r + s + 1 + r = 2 * r + s + 1 by omega, pow_succ, pow_add,
        pow_mul, neg_one_sq, one_pow, one_mul, mul_neg_one]
    have hqpow :
        q ^ ((2 * r + 1) ^ 2 + 2 * (2 * r + 1)) * q ^ (6 * s ^ 2 + (6 * (2 * r + 1) + 4) * s) =
          q ^ (6 * (r + s) ^ 2 + 10 * (r + s) + 3) * q ^ (-(2 * (r : ℤ) * (r + 1))) := by
      by_cases hq0 : q = 0
      · subst hq0
        have h1 : (2 * r + 1) ^ 2 + 2 * (2 * r + 1) ≠ 0 := by omega
        have h2 : 6 * (r + s) ^ 2 + 10 * (r + s) + 3 ≠ 0 := by omega
        rw [zero_pow h1, zero_mul, zero_pow h2, zero_mul]
      · have hexp_nat :
            (2 * r + 1) ^ 2 + 2 * (2 * r + 1) + (6 * s ^ 2 + (6 * (2 * r + 1) + 4) * s) =
              6 * (r + s) ^ 2 + 10 * (r + s) + 3 - 2 * r * (r + 1) := by
          have : 2 * r * (r + 1) ≤ 6 * (r + s) ^ 2 + 10 * (r + s) + 3 := by nlinarith
          zify [this]; ring
        have hexpZ :
            ((6 * (r + s) ^ 2 + 10 * (r + s) + 3 : ℕ) : ℤ) + -(2 * (r : ℤ) * (r + 1)) =
              ((2 * r + 1) ^ 2 + 2 * (2 * r + 1) +
                (6 * s ^ 2 + (6 * (2 * r + 1) + 4) * s) : ℕ) := by
          push_cast; ring
        rw [← pow_add, ← zpow_natCast q (6 * (r + s) ^ 2 + 10 * (r + s) + 3), ← zpow_add₀ hq0,
          hexpZ, zpow_natCast]
    have h12 : 2 * (2 * r + 1) + 4 * s + 2 = 4 * (r + s) + 4 := by omega
    rw [h12]
    calc
      -((a ^ (2 * r + 1) + a ^ (-((2 * r + 1 : ℕ) : ℤ))) *
          (q ^ ((2 * r + 1) ^ 2 + 2 * (2 * r + 1)) *
            ((-1 : ℂ) ^ s * q ^ (6 * s ^ 2 + (6 * (2 * r + 1) + 4) * s) *
              (1 + q ^ (4 * (r + s) + 4)))))
          = -((-1 : ℂ) ^ s) * (a ^ (2 * r + 1) + a ^ (-((2 * r + 1 : ℕ) : ℤ))) *
              (q ^ ((2 * r + 1) ^ 2 + 2 * (2 * r + 1)) *
                q ^ (6 * s ^ 2 + (6 * (2 * r + 1) + 4) * s)) *
              (1 + q ^ (4 * (r + s) + 4)) := by ring
      _ = _ := by rw [← hsign, hqpow]; ring
  rw [hcol, ← htri]
  refine tsum_congr fun n ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [oddKernel]

end TwoVarMainTheorem

end Papers.arxiv_2605_15107
