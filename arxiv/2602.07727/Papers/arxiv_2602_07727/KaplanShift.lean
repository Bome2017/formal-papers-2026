module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennady Bachman, "On Heights and Diameters
   of Ternary Cyclotomic and Inclusion-Exclusion Polynomials", arXiv:2602.07727,
   https://arxiv.org/abs/2602.07727. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07727.KaplanConvolution

import Mathlib.Tactic.Zify

/-!
# Kaplan Periodicity of Coefficient Sets (Lemma 4 `(4.11)`)

This module proves the positive Kaplan shift identity **Lemma 4** `(4.11)` of Bachman
(`arXiv:2602.07727`, Section 4), showing $\mathcal{A}_{\{p,q,r+pq\}} = \mathcal{A}_{\{p,q,r\}}$
for pairwise coprime $p, q, r \ge 2$ with $r > \max(p, q)$, along with the resulting invariance
of `coeffMax`, `coeffMin`, and `coeffHeight`.

## Main declarations

- `coeffSet_inclusionExclusionTernary_add_mul`,
  `coeffSet_inclusionExclusionTernary_add_mul_nat`: **Lemma 4** `(4.11)` (`main.tex:406-411`).
- `coeffMax_inclusionExclusionTernary_add_mul`,
  `coeffMin_inclusionExclusionTernary_add_mul`,
  `coeffHeight_inclusionExclusionTernary_add_mul`: invariance of extremal coefficients and height.

## Source correspondence

- `main.tex` (`arXiv:2602.07727`):
  - Section 4 (`main.tex:406-411`): Lemma 4, equation `(4.11)`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for Lemma 4 `(4.12)` and `Theorem4.lean`.
-/

public section

namespace Papers.arxiv_2602_07727

open Polynomial

section Lemma4

private theorem coprime_add_mul_aux {a b c : ℕ} (hab : a.Coprime b) :
    a.Coprime (b + c * a) := by
  refine Nat.coprime_of_dvd' fun d hd hda hdb ↦ ?_
  have h1 : d ∣ c * a := dvd_mul_of_dvd_right hda c
  have h2 : d ∣ b := (Nat.dvd_add_iff_left h1).2 hdb
  exact hab.coprime_dvd_left hda |>.coprime_dvd_right h2
    |> fun hc ↦ absurd (hc.eq_one_of_dvd dvd_rfl) hd.ne_one

private theorem lt_of_mul_lt_right_aux {a b c : ℤ} (hc : 0 < c) (h : a * c < b * c) :
    a < b := by
  by_contra hle
  have hba : 0 ≤ a - b := by omega
  have hmul : 0 ≤ (a - b) * c := Int.mul_nonneg hba hc.le
  linarith only [h, hmul]

private theorem coeffSet_add_mul_of_lt {p q r : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p)
    (hpq_lt : p < q) (hqr_lt : q < r) :
    (inclusionExclusionTernary p q (r + p * q) ℤ).coeffSet =
      (inclusionExclusionTernary p q r ℤ).coeffSet := by
  let r' := r + p * q
  have hr' : 2 ≤ r' := by omega
  have hqr' : q.Coprime r' := coprime_add_mul_aux hqr
  have hr'p : r'.Coprime p := by
    rw [show r' = r + q * p by dsimp only [r']; ring]
    exact (coprime_add_mul_aux hrp.symm).symm
  have hpr'_lt : p < r' := by omega
  have hqr'_lt : q < r' := by omega
  have hsub1 : (inclusionExclusionTernary p q r ℤ).coeffSet ⊆
      (inclusionExclusionTernary p q r' ℤ).coeffSet := by
    intro c hc
    obtain ⟨m, hm0, hm_le, hm_eq⟩ :=
      (ieCoeff_mem_coeffSet_iff (by omega) (by omega) (by omega) hpq hqr hrp).1 hc
    by_cases hc0 : c = 0
    · rw [hc0]
      have hmin := coeffMin_inclusionExclusionTernary_le_neg_one hp hq hr' hpq hqr' hr'p
      have hmax : 1 ≤ (inclusionExclusionTernary p q r' ℤ).coeffMax := by
        have hmem := (ieCoeff_mem_coeffSet_iff (by omega) (by omega) (by omega) hpq hqr' hr'p).2
          ⟨0, le_rfl, Int.natCast_nonneg _, ieCoeff_zero p q r'⟩
        exact le_coeffMax_of_mem hmem
      exact (mem_coeffSet_iff_coeffMin_le_le_coeffMax hp hq hr' hpq hqr' hr'p 0).2
        ⟨by omega, by omega⟩
    · let m₀ := m.toNat
      have hm₀_eq : (m₀ : ℤ) = m := Int.toNat_of_nonneg hm0
      have hm₀_le : m₀ ≤ phiTriple p q r := by omega
      let K := m₀ / r
      let j := m₀ % r
      have hm₀_div : m₀ = K * r + j := by
        have hdm := Nat.div_add_mod m₀ r
        rw [Nat.mul_comm r (m₀ / r)] at hdm
        dsimp only [K, j]
        omega
      have hj_lt : j < r := Nat.mod_lt m₀ (by omega)
      have hK_lt : K ≤ (p - 1) * (q - 1) := by
        have hdeg : phiTriple p q r < (p - 1) * (q - 1) * r := by
          rw [phiTriple_def]
          have hpq_pos : 0 < (p - 1) * (q - 1) := Nat.mul_pos (by omega) (by omega)
          exact Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (by omega) Nat.zero_lt_one) hpq_pos
        have hKr_le : K * r ≤ phiTriple p q r := by omega
        exact (Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hKr_le hdeg)).le
      let m' : ℕ := K * r' + j
      have hm'_val : ieCoeff p q r' (m' : ℤ) = c := by
        rw [← hm_eq, ← hm₀_eq, ieCoeff_eq_sum_binIE hp hq hr' hpq hqr' hr'p m',
          ieCoeff_eq_sum_binIE hp hq hr hpq hqr hrp m₀]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk_le_r' : k * r' ≤ m' ↔ k ≤ K := by
          constructor
          · intro h
            by_contra hgt
            have hmul : (K + 1) * r' ≤ k * r' := Nat.mul_le_mul_right r' (by omega)
            rw [Nat.add_mul, Nat.one_mul] at hmul
            dsimp only [m'] at h
            omega
          · intro h
            exact le_trans (Nat.mul_le_mul_right r' h) (Nat.le_add_right _ _)
        have hk_le_r : k * r ≤ m₀ ↔ k ≤ K := by
          constructor
          · intro h
            by_contra hgt
            have hmul : (K + 1) * r ≤ k * r := Nat.mul_le_mul_right r (by omega)
            rw [Nat.add_mul, Nat.one_mul] at hmul
            omega
          · intro h
            exact le_trans (Nat.mul_le_mul_right r h) (by omega)
        by_cases hk : k ≤ K
        · rw [ite_eq_left (hk_le_r'.2 hk), ite_eq_left (hk_le_r.2 hk)]
          congr 2
          have hmod_z : ((m' - k * r' : ℕ) : ℤ) ≡ (m₀ - k * r : ℕ) [ZMOD (p * q : ℕ)] := by
            rw [Int.modEq_iff_dvd]
            refine ⟨(k : ℤ) - K, ?_⟩
            zify [hk_le_r'.2 hk, hk_le_r.2 hk]
            simp only [m', hm₀_div, r']
            push_cast
            ring
          exact Int.natCast_modEq_iff.1 hmod_z
        · rw [ite_eq_right (mt hk_le_r'.1 hk), ite_eq_right (mt hk_le_r.1 hk)]
      have hm'_ne0 : ieCoeff p q r' (m' : ℤ) ≠ 0 := by rw [hm'_val]; exact hc0
      have hm'_le : (m' : ℤ) ≤ phiTriple p q r' := by
        by_contra hlt
        rw [ieCoeff_eq_zero_of_phiTriple_lt (by omega) (by omega) (by omega) hpq hqr' hr'p
          (not_le.1 hlt)] at hm'_ne0
        exact hm'_ne0 rfl
      exact (ieCoeff_mem_coeffSet_iff (by omega) (by omega) (by omega) hpq hqr' hr'p).2
        ⟨m', Int.natCast_nonneg m', hm'_le, hm'_val⟩
  have hpq_pos : 0 < p * q := Nat.mul_pos (by omega) (by omega)
  have hr'_z : (r' : ℤ) = (r : ℤ) + (p : ℤ) * q := by dsimp only [r']; push_cast; rfl
  have hpq_prod_lt : (p - 1) * (q - 1) < p * q := by
    zify [show 1 ≤ p by omega, show 1 ≤ q by omega]
    have hp2 : (2 : ℤ) ≤ p := Int.ofNat_le.2 hp
    have hq2 : (2 : ℤ) ≤ q := Int.ofNat_le.2 hq
    nlinarith only [hp2, hq2]
  have hmax_le : (inclusionExclusionTernary p q r' ℤ).coeffMax ≤
      (inclusionExclusionTernary p q r ℤ).coeffMax := by
    let P : ℕ → Prop := fun m ↦ m ≤ phiTriple p q r' ∧
      ieCoeff p q r' (m : ℤ) = (inclusionExclusionTernary p q r' ℤ).coeffMax
    have hP_ex : ∃ m : ℕ, P m := by
      obtain ⟨m, hm0, hm_le, hm_eq⟩ :=
        exists_ieCoeff_eq_coeffMax (by omega) (by omega) (by omega) hpq hqr' hr'p
      exact ⟨m.toNat, by omega, by rwa [Int.toNat_of_nonneg hm0]⟩
    classical
    let m' := Nat.find hP_ex
    have hm'_spec : P m' := Nat.find_spec hP_ex
    have hm'_min : ∀ m < m', ¬ P m := fun m hm ↦ Nat.find_min hP_ex hm
    have hm'_max : 1 ≤ ieCoeff p q r' (m' : ℤ) := by
      rw [hm'_spec.2]
      have hmem := (ieCoeff_mem_coeffSet_iff (by omega) (by omega) (by omega) hpq hqr' hr'p).2
        ⟨0, le_rfl, Int.natCast_nonneg _, ieCoeff_zero p q r'⟩
      exact le_coeffMax_of_mem hmem
    have hm'_ne_sub : ieCoeff p q r' (m' : ℤ) ≠ ieCoeff p q r' ((m' : ℤ) - p * q) := by
      by_cases hsub : (m' : ℤ) - p * q < 0
      · rw [ieCoeff_of_neg hsub]
        omega
      · intro heq
        have hqp_le : p * q ≤ m' := by
          have : ((p * q : ℕ) : ℤ) ≤ m' := by push_cast; omega
          exact Int.ofNat_le.1 this
        have hlt : m' - p * q < m' := Nat.sub_lt (by omega) hpq_pos
        apply hm'_min (m' - p * q) hlt
        refine ⟨le_trans (Nat.sub_le _ _) hm'_spec.1, ?_⟩
        rw [Nat.cast_sub hqp_le, Nat.cast_mul, ← heq, hm'_spec.2]
    have hhas_mult : ¬ ∀ u ∈ argRange p (-(q : ℤ)) (-(r' : ℤ)) (m' : ℤ), ¬ (r' : ℤ) ∣ u := by
      intro hno
      exact hm'_ne_sub (ieCoeff_eq_sub_pq hp hq hr' hpq hqr' hr'p hno)
    push Not at hhas_mult
    obtain ⟨u₀, hu₀_mem, hu₀_dvd⟩ := hhas_mult
    let K := m' / r'
    let j' := m' % r'
    have hm'_div : m' = K * r' + j' := by
      have hdm := Nat.div_add_mod m' r'
      rw [Nat.mul_comm r' (m' / r')] at hdm
      dsimp only [K, j']
      omega
    have hm'_z : (m' : ℤ) = (K : ℤ) * r' + j' := by exact_mod_cast hm'_div
    have hj'_lt : j' < r' := Nat.mod_lt m' (by omega)
    have hK_lt : K < (p - 1) * (q - 1) := by
      have hdeg : phiTriple p q r' < (p - 1) * (q - 1) * r' := by
        rw [phiTriple_def]
        have hpq1_pos : 0 < (p - 1) * (q - 1) := Nat.mul_pos (by omega) (by omega)
        exact Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (by omega) Nat.zero_lt_one) hpq1_pos
      have hKr'_le : K * r' ≤ phiTriple p q r' := by omega
      exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hKr'_le hdeg)
    have hbound_of_eq : ∀ m₁ : ℕ, ieCoeff p q r' (m' : ℤ) ≤ ieCoeff p q r (m₁ : ℤ) →
        (inclusionExclusionTernary p q r' ℤ).coeffMax ≤
          (inclusionExclusionTernary p q r ℤ).coeffMax := by
      intro m₁ hle
      rw [← hm'_spec.2]
      exact le_trans hle (ieCoeff_le_coeffMax (by omega) (by omega) (by omega) hpq hqr hrp (m₁ : ℤ))
    have hshift_eq : ∀ (j₀ : ℕ), j₀ < r → (j₀ : ℤ) ≡ (j' : ℤ) [ZMOD (p * q : ℕ)] →
        ieCoeff p q r' (m' : ℤ) = ieCoeff p q r ((K * r + j₀ : ℕ) : ℤ) := by
      intro j₀ hj₀ hj_mod
      rw [ieCoeff_eq_sum_binIE hp hq hr' hpq hqr' hr'p m',
        ieCoeff_eq_sum_binIE hp hq hr hpq hqr hrp (K * r + j₀)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk1 : k * r' ≤ m' ↔ k ≤ K := by
        constructor
        · intro h
          by_contra hgt
          have hmul : (K + 1) * r' ≤ k * r' := Nat.mul_le_mul_right r' (by omega)
          rw [Nat.add_mul, Nat.one_mul] at hmul
          omega
        · intro h
          exact le_trans (Nat.mul_le_mul_right r' h) (by omega)
      have hk2 : k * r ≤ K * r + j₀ ↔ k ≤ K := by
        constructor
        · intro h
          by_contra hgt
          have hmul : (K + 1) * r ≤ k * r := Nat.mul_le_mul_right r (by omega)
          rw [Nat.add_mul, Nat.one_mul] at hmul
          omega
        · intro h
          exact le_trans (Nat.mul_le_mul_right r h) (Nat.le_add_right _ _)
      by_cases hk : k ≤ K
      · rw [ite_eq_left (hk1.2 hk), ite_eq_left (hk2.2 hk)]
        congr 2
        have hmod_z : ((m' - k * r' : ℕ) : ℤ) ≡
            (K * r + j₀ - k * r : ℕ) [ZMOD (p * q : ℕ)] := by
          rw [Int.modEq_iff_dvd]
          obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.1 hj_mod
          refine ⟨(k : ℤ) - K - t, ?_⟩
          zify [hk1.2 hk, hk2.2 hk]
          rw [hm'_z, hr'_z]
          push_cast at ht ⊢
          linarith only [ht]
        exact Int.natCast_modEq_iff.1 hmod_z
      · rw [ite_eq_right (mt hk1.1 hk), ite_eq_right (mt hk2.1 hk)]
    by_cases hj_low : j' < r
    · exact hbound_of_eq (K * r + j') (hshift_eq j' hj_low rfl).le
    · by_cases hj_hi : p * q ≤ j'
      · have hj₀ : j' - p * q < r := by dsimp only [r'] at hj'_lt; omega
        have hj_mod : ((j' - p * q : ℕ) : ℤ) ≡ (j' : ℤ) [ZMOD (p * q : ℕ)] := by
          rw [Int.modEq_iff_dvd]
          refine ⟨1, ?_⟩
          zify [hj_hi]
          ring
        exact hbound_of_eq (K * r + (j' - p * q)) (hshift_eq (j' - p * q) hj₀ hj_mod).le
      · have hj_mid : r ≤ j' ∧ j' < p * q := ⟨by omega, by omega⟩
        have hj_mid_z : (r : ℤ) ≤ j' ∧ (j' : ℤ) < (p : ℤ) * q := by
          exact ⟨Int.ofNat_le.2 hj_mid.1, by exact_mod_cast hj_mid.2⟩
        have hp2_z : (2 : ℤ) ≤ p := Int.ofNat_le.2 hp
        have hpq_lt_z : (p : ℤ) < q := Int.ofNat_lt.2 hpq_lt
        have hqr_lt_z : (q : ℤ) < r := Int.ofNat_lt.2 hqr_lt
        have hr'_pos_z : (0 : ℤ) < r' := by
          have : 0 < r' := by dsimp only [r']; omega
          exact Int.ofNat_lt.2 this
        have h2pq_gt : (p : ℤ) + q < (p : ℤ) * q := by
          nlinarith only [hp2_z, hpq_lt_z]
        have hu_range : j' < p + q := by
          have hp_lt_j : (p : ℤ) < j' := by linarith only [hpq_lt_z, hqr_lt_z, hj_mid_z.1]
          have hj_lt_rp : (j' : ℤ) < r' - p := by
            linarith only [hj_mid_z.2, hr'_z, hpq_lt_z, hqr_lt_z]
          have hnot_m : u₀ ∉ subRange p (m' : ℤ) := by
            intro hu
            rw [mem_subRange] at hu
            obtain ⟨t, ht⟩ := hu₀_dvd
            have ht' : u₀ = t * r' := by rw [ht, mul_comm]
            have h1 : (K : ℤ) * r' < t * r' := by linarith only [hu.1, ht', hm'_z, hp_lt_j]
            have h2 : t * r' < ((K : ℤ) + 1) * r' := by
              linarith only [hu.2, ht', hm'_z, hj_lt_rp]
            have : (K : ℤ) < t := lt_of_mul_lt_right_aux hr'_pos_z h1
            have : t < (K : ℤ) + 1 := lt_of_mul_lt_right_aux hr'_pos_z h2
            omega
          have hnot_mr : u₀ ∉ subRange p ((m' : ℤ) + -(r' : ℤ)) := by
            intro hu
            rw [mem_subRange] at hu
            obtain ⟨t, ht⟩ := hu₀_dvd
            have ht' : u₀ = t * r' := by rw [ht, mul_comm]
            have h1 : ((K : ℤ) - 1) * r' < t * r' := by linarith only [hu.1, ht', hm'_z, hp_lt_j]
            have h2 : t * r' < (K : ℤ) * r' := by linarith only [hu.2, ht', hm'_z, hj_lt_rp]
            have : (K : ℤ) - 1 < t := lt_of_mul_lt_right_aux hr'_pos_z h1
            have : t < K := lt_of_mul_lt_right_aux hr'_pos_z h2
            omega
          simp only [mem_argRange] at hu₀_mem
          have hqr_mem : u₀ ∈ subRange p ((m' : ℤ) - q) ∨ u₀ ∈ subRange p ((m' : ℤ) - q - r') := by
            rcases hu₀_mem with h | h | h | h
            · exact absurd h hnot_m
            · left; simpa [sub_eq_add_neg] using h
            · exact absurd h hnot_mr
            · right; simpa [sub_eq_add_neg, add_assoc] using h
          obtain ⟨t, ht⟩ := hu₀_dvd
          have ht' : u₀ = t * r' := by rw [ht, mul_comm]
          rcases hqr_mem with hu | hu <;> rw [mem_subRange] at hu
          · by_contra hge_nat
            have h1 : (p : ℤ) + q ≤ j' := by omega
            have h2 : (j' : ℤ) < r' := Int.ofNat_lt.2 hj'_lt
            have ha : (K : ℤ) * r' < t * r' := by linarith only [hu.1, ht', hm'_z, h1]
            have hb : t * r' < ((K : ℤ) + 1) * r' := by
              linarith only [hu.2, ht', hm'_z, h2, hpq_lt_z, hqr_lt_z, hj_mid_z.1]
            have : (K : ℤ) < t := lt_of_mul_lt_right_aux hr'_pos_z ha
            have : t < (K : ℤ) + 1 := lt_of_mul_lt_right_aux hr'_pos_z hb
            omega
          · by_contra hge_nat
            have h1 : (p : ℤ) + q ≤ j' := by omega
            have h2 : (j' : ℤ) < r' := Int.ofNat_lt.2 hj'_lt
            have ha : ((K : ℤ) - 1) * r' < t * r' := by linarith only [hu.1, ht', hm'_z, h1]
            have hb : t * r' < (K : ℤ) * r' := by
              linarith only [hu.2, ht', hm'_z, h2, hpq_lt_z, hqr_lt_z, hj_mid_z.1]
            have : (K : ℤ) - 1 < t := lt_of_mul_lt_right_aux hr'_pos_z ha
            have : t < K := lt_of_mul_lt_right_aux hr'_pos_z hb
            omega
        have hu_range_z : (j' : ℤ) < (p : ℤ) + q := by exact_mod_cast hu_range
        let F := (argRange p (-(q : ℤ)) (-(r' : ℤ)) (m' : ℤ)).filter (fun u ↦ (r' : ℤ) ∣ u)
        have hF_eq : F = {(K : ℤ) * r', ((K : ℤ) - 1) * r'} := by
          ext u
          simp only [F, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, mem_argRange,
            mem_subRange]
          constructor
          · rintro ⟨hu, ⟨t, rfl⟩⟩
            have hcases : t = K ∨ t = (K : ℤ) - 1 := by
              rcases hu with h | h | h | h
              · exfalso
                have ha : (K : ℤ) * r' < t * r' := by
                  rw [mul_comm t]; linarith only [h.1, hm'_z, hj_mid_z.1, hpq_lt_z, hqr_lt_z]
                have hb : t * r' < ((K : ℤ) + 1) * r' := by
                  rw [mul_comm t]; linarith only [h.2, hm'_z, hr'_z, hj_mid_z.2, hpq_lt_z, hqr_lt_z]
                have : (K : ℤ) < t := lt_of_mul_lt_right_aux hr'_pos_z ha
                have : t < (K : ℤ) + 1 := lt_of_mul_lt_right_aux hr'_pos_z hb
                omega
              · have ha : ((K : ℤ) - 1) * r' < t * r' := by
                  rw [mul_comm t]
                  linarith only [h.1, hm'_z, hr'_z, hj_mid_z.1, h2pq_gt]
                have hb : t * r' < ((K : ℤ) + 1) * r' := by
                  rw [mul_comm t]
                  linarith only [h.2, hm'_z, hr'_z, hu_range_z, h2pq_gt, hp2_z, hqr_lt_z]
                have : (K : ℤ) - 1 < t := lt_of_mul_lt_right_aux hr'_pos_z ha
                have : t < (K : ℤ) + 1 := lt_of_mul_lt_right_aux hr'_pos_z hb
                omega
              · exfalso
                have ha : ((K : ℤ) - 1) * r' < t * r' := by
                  rw [mul_comm t]; linarith only [h.1, hm'_z, hj_mid_z.1, hpq_lt_z, hqr_lt_z]
                have hb : t * r' < (K : ℤ) * r' := by
                  rw [mul_comm t]; linarith only [h.2, hm'_z, hr'_z, hj_mid_z.2, hpq_lt_z, hqr_lt_z]
                have : (K : ℤ) - 1 < t := lt_of_mul_lt_right_aux hr'_pos_z ha
                have : t < K := lt_of_mul_lt_right_aux hr'_pos_z hb
                omega
              · have ha : ((K : ℤ) - 2) * r' < t * r' := by
                  rw [mul_comm t]
                  linarith only [h.1, hm'_z, hr'_z, hj_mid_z.1, h2pq_gt]
                have hb : t * r' < (K : ℤ) * r' := by
                  rw [mul_comm t]
                  linarith only [h.2, hm'_z, hr'_z, hu_range_z, h2pq_gt, hp2_z, hqr_lt_z]
                have : (K : ℤ) - 2 < t := lt_of_mul_lt_right_aux hr'_pos_z ha
                have : t < K := lt_of_mul_lt_right_aux hr'_pos_z hb
                omega
            rcases hcases with rfl | rfl <;> [left; right] <;> ring
          · rintro (rfl | rfl)
            · refine ⟨Or.inr (Or.inl ⟨?_, ?_⟩), dvd_mul_left _ _⟩
              · linarith only [hm'_z, hu_range_z]
              · linarith only [hm'_z, hj_mid_z.1, hqr_lt_z]
            · refine ⟨Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩)), dvd_mul_left _ _⟩
              · linarith only [hm'_z, hu_range_z]
              · linarith only [hm'_z, hj_mid_z.1, hqr_lt_z]
        have hcard : F.card = 2 := by
          rw [hF_eq, Finset.card_insert_of_notMem]
          · simp
          · simp; omega
        have hl_mem : ((K : ℤ) - 1) * r' ∈
            subRange p (m' : ℤ) ∪ subRange p ((m' : ℤ) - q - r') := by
          refine Finset.mem_union_right _ (mem_subRange.2 ⟨?_, ?_⟩)
          · linarith only [hm'_z, hu_range_z]
          · linarith only [hm'_z, hj_mid_z.1, hqr_lt_z]
        have hl2_mem : (K : ℤ) * r' ∈
            subRange p ((m' : ℤ) - r') ∪ subRange p ((m' : ℤ) - q) := by
          refine Finset.mem_union_right _ (mem_subRange.2 ⟨?_, ?_⟩)
          · linarith only [hm'_z, hu_range_z]
          · linarith only [hm'_z, hj_mid_z.1, hqr_lt_z]
        have hr'_pos : 0 < r' := by dsimp only [r']; omega
        have hp_pos : 0 < p := by omega
        have hq_pos : 0 < q := by omega
        have hlt_mul_z : (m' : ℤ) < (p : ℤ) * q * r' := by
          exact_mod_cast lt_of_le_of_lt hm'_spec.1 (phiTriple_lt_mul hp_pos hq_pos hr'_pos)
        have hL6 := ieCoeff_sub_pq_of_two_dvd hp_pos hpq_lt hpr'_lt hpq hqr' hr'p
          hlt_mul_z hcard (dvd_mul_left _ _) hl_mem hl2_mem (Or.inr (by ring))
        have hdiff_ge1 : 1 ≤ ieCoeff p q r' (m' : ℤ) - ieCoeff p q r' ((m' : ℤ) - p * q) := by
          by_cases hmpq : (m' : ℤ) - p * q < 0
          · rw [ieCoeff_of_neg hmpq]
            omega
          · have hqp_le : p * q ≤ m' := by
              have : ((p * q : ℕ) : ℤ) ≤ m' := by push_cast; omega
              exact Int.ofNat_le.1 this
            have hlt : m' - p * q < m' := Nat.sub_lt (by omega) hpq_pos
            have hnotP : ¬ P (m' - p * q) := hm'_min _ hlt
            have hle_max := ieCoeff_le_coeffMax (by omega) (by omega) hr'_pos hpq hqr' hr'p
              ((m' : ℤ) - p * q)
            have hne : ieCoeff p q r' ((m' : ℤ) - p * q) ≠
                (inclusionExclusionTernary p q r' ℤ).coeffMax := by
              intro heq
              apply hnotP
              refine ⟨le_trans (Nat.sub_le _ _) hm'_spec.1, ?_⟩
              rwa [Nat.cast_sub hqp_le, Nat.cast_mul]
            rw [hm'_spec.2]
            omega
        have hchi_k1 : chi p q r' (((K : ℤ) - 1) * r') = 1 := by
          have hb1 := chi_zero_or_one p q r' (((K : ℤ) - 1) * r')
          have hb2 := chi_zero_or_one p q r' ((K : ℤ) * r')
          omega
        have hchi_k : chi p q r' ((K : ℤ) * r') = 0 := by
          have hb1 := chi_zero_or_one p q r' (((K : ℤ) - 1) * r')
          have hb2 := chi_zero_or_one p q r' ((K : ℤ) * r')
          omega
        have hsK0 : sInd p q K = 0 := by
          rw [← chi_mul_eq_sInd (by omega) (by omega) hr'_pos hpq hqr' hr'p
            (lt_trans hK_lt hpq_prod_lt)]
          exact hchi_k
        have hbinK1 : 0 ≤ (binIE p q).coeff (K + 1) := by
          have hlt_pq : K + 1 < p * q := by omega
          rw [binIE_coeff_eq_sInd_sub (by omega) (by omega) hpq hlt_pq,
            show ((K + 1 : ℕ) : ℤ) - 1 = K by push_cast; ring, hsK0, sub_zero]
          rcases sInd_zero_or_one p q ((K + 1 : ℕ) : ℤ) with h | h <;> omega
        let m₁ := K * r + j'
        have hm₁_cmp : ieCoeff p q r (m₁ : ℤ) - ieCoeff p q r' (m' : ℤ) =
            (binIE p q).coeff (K + 1) := by
          rw [ieCoeff_eq_sum_binIE hp hq hr hpq hqr hrp m₁,
            ieCoeff_eq_sum_binIE hp hq hr' hpq hqr' hr'p m']
          rw [← Finset.sum_sub_distrib]
          have hK1_mem : K + 1 ∈ Finset.range ((p - 1) * (q - 1) + 1) :=
            Finset.mem_range.2 (by omega)
          rw [Finset.sum_eq_single (K + 1)]
          · have hk1_le : (K + 1) * r ≤ m₁ := by
              dsimp only [m₁]
              rw [Nat.add_mul, Nat.one_mul]
              omega
            have hk2_le : ¬ (K + 1) * r' ≤ m' := by
              intro h
              have h' : (K + 1) * r' ≤ K * r' + j' := hm'_div ▸ h
              rw [Nat.add_mul, Nat.one_mul] at h'
              omega
            rw [ite_eq_left hk1_le, ite_eq_right hk2_le, sub_zero]
            have hrem_lt : m₁ - (K + 1) * r < p := by
              have hrem_eq : m₁ - (K + 1) * r = j' - r := by
                dsimp only [m₁]
                rw [Nat.add_mul, Nat.one_mul]
                omega
              rw [hrem_eq]
              omega
            have hrem_mod : (m₁ - (K + 1) * r) % (p * q) = m₁ - (K + 1) * r :=
              Nat.mod_eq_of_lt (lt_of_lt_of_le hrem_lt (Nat.le_mul_of_pos_right p (by omega)))
            rw [hrem_mod, kerPoly_coeff p q _, ite_eq_left hrem_lt,
              ite_eq_right (by omega : ¬ (q ≤ m₁ - (K + 1) * r ∧ m₁ - (K + 1) * r < p + q)),
              sub_zero, mul_one]
          · intro k hk hne
            rw [Finset.mem_range] at hk
            by_cases hk_le : k ≤ K
            · have ha : k * r ≤ m₁ := by
                dsimp only [m₁]
                exact le_trans (Nat.mul_le_mul_right r hk_le) (Nat.le_add_right _ _)
              have hb : k * r' ≤ m' := by
                rw [hm'_div]; exact le_trans (Nat.mul_le_mul_right r' hk_le) (Nat.le_add_right _ _)
              rw [ite_eq_left ha, ite_eq_left hb]
              have heq_mod : (m₁ - k * r) % (p * q) = (m' - k * r') % (p * q) := by
                have hmod_z : ((m₁ - k * r : ℕ) : ℤ) ≡ (m' - k * r' : ℕ) [ZMOD (p * q : ℕ)] := by
                  rw [Int.modEq_iff_dvd]
                  refine ⟨(K : ℤ) - k, ?_⟩
                  zify [ha, hb]
                  simp only [m₁, hm'_div, r']
                  push_cast
                  ring
                exact Int.natCast_modEq_iff.1 hmod_z
              rw [heq_mod, sub_self]
            · have hk_ge2 : K + 2 ≤ k := by omega
              have ha : ¬ k * r ≤ m₁ := by
                intro h
                have : (K + 2) * r ≤ k * r := Nat.mul_le_mul_right r hk_ge2
                have hj_lt_2r : j' < 2 * r := by omega
                dsimp [m₁] at h
                nlinarith only [h, this, hj_lt_2r]
              have hb : ¬ k * r' ≤ m' := by
                intro h
                have : (K + 1) * r' ≤ k * r' := Nat.mul_le_mul_right r' (by omega)
                rw [hm'_div] at h
                nlinarith only [h, this, hj'_lt]
              rw [ite_eq_right ha, ite_eq_right hb, sub_self]
          · intro hnot
            exact absurd hK1_mem hnot
        exact hbound_of_eq m₁ (by linarith only [hm₁_cmp, hbinK1])
  have hmin_ge : (inclusionExclusionTernary p q r ℤ).coeffMin ≤
      (inclusionExclusionTernary p q r' ℤ).coeffMin := by
    let P : ℕ → Prop := fun m ↦ m ≤ phiTriple p q r' ∧
      ieCoeff p q r' (m : ℤ) = (inclusionExclusionTernary p q r' ℤ).coeffMin
    have hP_ex : ∃ m : ℕ, P m := by
      obtain ⟨m, hm0, hm_le, hm_eq⟩ :=
        exists_ieCoeff_eq_coeffMin (by omega) (by omega) (by omega) hpq hqr' hr'p
      exact ⟨m.toNat, by omega, by rwa [Int.toNat_of_nonneg hm0]⟩
    classical
    let m' := Nat.find hP_ex
    have hm'_spec : P m' := Nat.find_spec hP_ex
    have hm'_min : ∀ m < m', ¬ P m := fun m hm ↦ Nat.find_min hP_ex hm
    have hm'_min1 : ieCoeff p q r' (m' : ℤ) ≤ -1 := by
      rw [hm'_spec.2]
      exact coeffMin_inclusionExclusionTernary_le_neg_one hp hq hr' hpq hqr' hr'p
    have hm'_ne_sub : ieCoeff p q r' (m' : ℤ) ≠ ieCoeff p q r' ((m' : ℤ) - p * q) := by
      by_cases hsub : (m' : ℤ) - p * q < 0
      · rw [ieCoeff_of_neg hsub]
        omega
      · intro heq
        have hqp_le : p * q ≤ m' := by
          have : ((p * q : ℕ) : ℤ) ≤ m' := by push_cast; omega
          exact Int.ofNat_le.1 this
        have hlt : m' - p * q < m' := Nat.sub_lt (by omega) hpq_pos
        apply hm'_min (m' - p * q) hlt
        refine ⟨le_trans (Nat.sub_le _ _) hm'_spec.1, ?_⟩
        rw [Nat.cast_sub hqp_le, Nat.cast_mul, ← heq, hm'_spec.2]
    have hhas_mult : ¬ ∀ u ∈ argRange p (-(q : ℤ)) (-(r' : ℤ)) (m' : ℤ), ¬ (r' : ℤ) ∣ u := by
      intro hno
      exact hm'_ne_sub (ieCoeff_eq_sub_pq hp hq hr' hpq hqr' hr'p hno)
    push Not at hhas_mult
    obtain ⟨u₀, hu₀_mem, hu₀_dvd⟩ := hhas_mult
    let K := m' / r'
    let j' := m' % r'
    have hm'_div : m' = K * r' + j' := by
      have hdm := Nat.div_add_mod m' r'
      rw [Nat.mul_comm r' (m' / r')] at hdm
      dsimp only [K, j']
      omega
    have hm'_z : (m' : ℤ) = (K : ℤ) * r' + j' := by exact_mod_cast hm'_div
    have hj'_lt : j' < r' := Nat.mod_lt m' (by omega)
    have hK_lt : K < (p - 1) * (q - 1) := by
      have hdeg : phiTriple p q r' < (p - 1) * (q - 1) * r' := by
        rw [phiTriple_def]
        have hpq1_pos : 0 < (p - 1) * (q - 1) := Nat.mul_pos (by omega) (by omega)
        exact Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (by omega) Nat.zero_lt_one) hpq1_pos
      have hKr'_le : K * r' ≤ phiTriple p q r' := by omega
      exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hKr'_le hdeg)
    have hbound_of_eq : ∀ m₁ : ℕ, ieCoeff p q r (m₁ : ℤ) ≤ ieCoeff p q r' (m' : ℤ) →
        (inclusionExclusionTernary p q r ℤ).coeffMin ≤
          (inclusionExclusionTernary p q r' ℤ).coeffMin := by
      intro m₁ hle
      rw [← hm'_spec.2]
      exact le_trans (coeffMin_le_ieCoeff hp hq hr hpq hqr hrp (m₁ : ℤ)) hle
    have hshift_eq : ∀ (j₀ : ℕ), j₀ < r → (j₀ : ℤ) ≡ (j' : ℤ) [ZMOD (p * q : ℕ)] →
        ieCoeff p q r' (m' : ℤ) = ieCoeff p q r ((K * r + j₀ : ℕ) : ℤ) := by
      intro j₀ hj₀ hj_mod
      rw [ieCoeff_eq_sum_binIE hp hq hr' hpq hqr' hr'p m',
        ieCoeff_eq_sum_binIE hp hq hr hpq hqr hrp (K * r + j₀)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk1 : k * r' ≤ m' ↔ k ≤ K := by
        constructor
        · intro h
          by_contra hgt
          have hmul : (K + 1) * r' ≤ k * r' := Nat.mul_le_mul_right r' (by omega)
          rw [Nat.add_mul, Nat.one_mul] at hmul
          omega
        · intro h
          exact le_trans (Nat.mul_le_mul_right r' h) (by omega)
      have hk2 : k * r ≤ K * r + j₀ ↔ k ≤ K := by
        constructor
        · intro h
          by_contra hgt
          have hmul : (K + 1) * r ≤ k * r := Nat.mul_le_mul_right r (by omega)
          rw [Nat.add_mul, Nat.one_mul] at hmul
          omega
        · intro h
          exact le_trans (Nat.mul_le_mul_right r h) (Nat.le_add_right _ _)
      by_cases hk : k ≤ K
      · rw [ite_eq_left (hk1.2 hk), ite_eq_left (hk2.2 hk)]
        congr 2
        have hmod_z : ((m' - k * r' : ℕ) : ℤ) ≡
            (K * r + j₀ - k * r : ℕ) [ZMOD (p * q : ℕ)] := by
          rw [Int.modEq_iff_dvd]
          obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.1 hj_mod
          refine ⟨(k : ℤ) - K - t, ?_⟩
          zify [hk1.2 hk, hk2.2 hk]
          rw [hm'_z, hr'_z]
          push_cast at ht ⊢
          linarith only [ht]
        exact Int.natCast_modEq_iff.1 hmod_z
      · rw [ite_eq_right (mt hk1.1 hk), ite_eq_right (mt hk2.1 hk)]
    by_cases hj_low : j' < r
    · exact hbound_of_eq (K * r + j') (hshift_eq j' hj_low rfl).ge
    · by_cases hj_hi : p * q ≤ j'
      · have hj₀ : j' - p * q < r := by dsimp only [r'] at hj'_lt; omega
        have hj_mod : ((j' - p * q : ℕ) : ℤ) ≡ (j' : ℤ) [ZMOD (p * q : ℕ)] := by
          rw [Int.modEq_iff_dvd]
          refine ⟨1, ?_⟩
          zify [hj_hi]
          ring
        exact hbound_of_eq (K * r + (j' - p * q)) (hshift_eq (j' - p * q) hj₀ hj_mod).ge
      · have hj_mid : r ≤ j' ∧ j' < p * q := ⟨by omega, by omega⟩
        have hj_mid_z : (r : ℤ) ≤ j' ∧ (j' : ℤ) < (p : ℤ) * q := by
          exact ⟨Int.ofNat_le.2 hj_mid.1, by exact_mod_cast hj_mid.2⟩
        have hp2_z : (2 : ℤ) ≤ p := Int.ofNat_le.2 hp
        have hpq_lt_z : (p : ℤ) < q := Int.ofNat_lt.2 hpq_lt
        have hqr_lt_z : (q : ℤ) < r := Int.ofNat_lt.2 hqr_lt
        have hr'_pos_z : (0 : ℤ) < r' := by
          have : 0 < r' := by dsimp only [r']; omega
          exact Int.ofNat_lt.2 this
        have h2pq_gt : (p : ℤ) + q < (p : ℤ) * q := by
          nlinarith only [hp2_z, hpq_lt_z]
        have hu_range : j' < p + q := by
          have hp_lt_j : (p : ℤ) < j' := by linarith only [hpq_lt_z, hqr_lt_z, hj_mid_z.1]
          have hj_lt_rp : (j' : ℤ) < r' - p := by
            linarith only [hj_mid_z.2, hr'_z, hpq_lt_z, hqr_lt_z]
          have hnot_m : u₀ ∉ subRange p (m' : ℤ) := by
            intro hu
            rw [mem_subRange] at hu
            obtain ⟨t, ht⟩ := hu₀_dvd
            have ht' : u₀ = t * r' := by rw [ht, mul_comm]
            have h1 : (K : ℤ) * r' < t * r' := by linarith only [hu.1, ht', hm'_z, hp_lt_j]
            have h2 : t * r' < ((K : ℤ) + 1) * r' := by
              linarith only [hu.2, ht', hm'_z, hj_lt_rp]
            have : (K : ℤ) < t := lt_of_mul_lt_right_aux hr'_pos_z h1
            have : t < (K : ℤ) + 1 := lt_of_mul_lt_right_aux hr'_pos_z h2
            omega
          have hnot_mr : u₀ ∉ subRange p ((m' : ℤ) + -(r' : ℤ)) := by
            intro hu
            rw [mem_subRange] at hu
            obtain ⟨t, ht⟩ := hu₀_dvd
            have ht' : u₀ = t * r' := by rw [ht, mul_comm]
            have h1 : ((K : ℤ) - 1) * r' < t * r' := by linarith only [hu.1, ht', hm'_z, hp_lt_j]
            have h2 : t * r' < (K : ℤ) * r' := by linarith only [hu.2, ht', hm'_z, hj_lt_rp]
            have : (K : ℤ) - 1 < t := lt_of_mul_lt_right_aux hr'_pos_z h1
            have : t < K := lt_of_mul_lt_right_aux hr'_pos_z h2
            omega
          simp only [mem_argRange] at hu₀_mem
          have hqr_mem : u₀ ∈ subRange p ((m' : ℤ) - q) ∨ u₀ ∈ subRange p ((m' : ℤ) - q - r') := by
            rcases hu₀_mem with h | h | h | h
            · exact absurd h hnot_m
            · left; simpa [sub_eq_add_neg] using h
            · exact absurd h hnot_mr
            · right; simpa [sub_eq_add_neg, add_assoc] using h
          obtain ⟨t, ht⟩ := hu₀_dvd
          have ht' : u₀ = t * r' := by rw [ht, mul_comm]
          rcases hqr_mem with hu | hu <;> rw [mem_subRange] at hu
          · by_contra hge_nat
            have h1 : (p : ℤ) + q ≤ j' := by omega
            have h2 : (j' : ℤ) < r' := Int.ofNat_lt.2 hj'_lt
            have ha : (K : ℤ) * r' < t * r' := by linarith only [hu.1, ht', hm'_z, h1]
            have hb : t * r' < ((K : ℤ) + 1) * r' := by
              linarith only [hu.2, ht', hm'_z, h2, hpq_lt_z, hqr_lt_z, hj_mid_z.1]
            have : (K : ℤ) < t := lt_of_mul_lt_right_aux hr'_pos_z ha
            have : t < (K : ℤ) + 1 := lt_of_mul_lt_right_aux hr'_pos_z hb
            omega
          · by_contra hge_nat
            have h1 : (p : ℤ) + q ≤ j' := by omega
            have h2 : (j' : ℤ) < r' := Int.ofNat_lt.2 hj'_lt
            have ha : ((K : ℤ) - 1) * r' < t * r' := by linarith only [hu.1, ht', hm'_z, h1]
            have hb : t * r' < (K : ℤ) * r' := by
              linarith only [hu.2, ht', hm'_z, h2, hpq_lt_z, hqr_lt_z, hj_mid_z.1]
            have : (K : ℤ) - 1 < t := lt_of_mul_lt_right_aux hr'_pos_z ha
            have : t < K := lt_of_mul_lt_right_aux hr'_pos_z hb
            omega
        have hu_range_z : (j' : ℤ) < (p : ℤ) + q := by exact_mod_cast hu_range
        let F := (argRange p (-(q : ℤ)) (-(r' : ℤ)) (m' : ℤ)).filter (fun u ↦ (r' : ℤ) ∣ u)
        have hF_eq : F = {(K : ℤ) * r', ((K : ℤ) - 1) * r'} := by
          ext u
          simp only [F, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, mem_argRange,
            mem_subRange]
          constructor
          · rintro ⟨hu, ⟨t, rfl⟩⟩
            have hcases : t = K ∨ t = (K : ℤ) - 1 := by
              rcases hu with h | h | h | h
              · exfalso
                have ha : (K : ℤ) * r' < t * r' := by
                  rw [mul_comm t]; linarith only [h.1, hm'_z, hj_mid_z.1, hpq_lt_z, hqr_lt_z]
                have hb : t * r' < ((K : ℤ) + 1) * r' := by
                  rw [mul_comm t]; linarith only [h.2, hm'_z, hr'_z, hj_mid_z.2, hpq_lt_z, hqr_lt_z]
                have : (K : ℤ) < t := lt_of_mul_lt_right_aux hr'_pos_z ha
                have : t < (K : ℤ) + 1 := lt_of_mul_lt_right_aux hr'_pos_z hb
                omega
              · have ha : ((K : ℤ) - 1) * r' < t * r' := by
                  rw [mul_comm t]
                  linarith only [h.1, hm'_z, hr'_z, hj_mid_z.1, h2pq_gt]
                have hb : t * r' < ((K : ℤ) + 1) * r' := by
                  rw [mul_comm t]
                  linarith only [h.2, hm'_z, hr'_z, hu_range_z, h2pq_gt, hp2_z, hqr_lt_z]
                have : (K : ℤ) - 1 < t := lt_of_mul_lt_right_aux hr'_pos_z ha
                have : t < (K : ℤ) + 1 := lt_of_mul_lt_right_aux hr'_pos_z hb
                omega
              · exfalso
                have ha : ((K : ℤ) - 1) * r' < t * r' := by
                  rw [mul_comm t]; linarith only [h.1, hm'_z, hj_mid_z.1, hpq_lt_z, hqr_lt_z]
                have hb : t * r' < (K : ℤ) * r' := by
                  rw [mul_comm t]; linarith only [h.2, hm'_z, hr'_z, hj_mid_z.2, hpq_lt_z, hqr_lt_z]
                have : (K : ℤ) - 1 < t := lt_of_mul_lt_right_aux hr'_pos_z ha
                have : t < K := lt_of_mul_lt_right_aux hr'_pos_z hb
                omega
              · have ha : ((K : ℤ) - 2) * r' < t * r' := by
                  rw [mul_comm t]
                  linarith only [h.1, hm'_z, hr'_z, hj_mid_z.1, h2pq_gt]
                have hb : t * r' < (K : ℤ) * r' := by
                  rw [mul_comm t]
                  linarith only [h.2, hm'_z, hr'_z, hu_range_z, h2pq_gt, hp2_z, hqr_lt_z]
                have : (K : ℤ) - 2 < t := lt_of_mul_lt_right_aux hr'_pos_z ha
                have : t < K := lt_of_mul_lt_right_aux hr'_pos_z hb
                omega
            rcases hcases with rfl | rfl <;> [left; right] <;> ring
          · rintro (rfl | rfl)
            · refine ⟨Or.inr (Or.inl ⟨?_, ?_⟩), dvd_mul_left _ _⟩
              · linarith only [hm'_z, hu_range_z]
              · linarith only [hm'_z, hj_mid_z.1, hqr_lt_z]
            · refine ⟨Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩)), dvd_mul_left _ _⟩
              · linarith only [hm'_z, hu_range_z]
              · linarith only [hm'_z, hj_mid_z.1, hqr_lt_z]
        have hcard : F.card = 2 := by
          rw [hF_eq, Finset.card_insert_of_notMem]
          · simp
          · simp; omega
        have hl_mem : ((K : ℤ) - 1) * r' ∈
            subRange p (m' : ℤ) ∪ subRange p ((m' : ℤ) - q - r') := by
          refine Finset.mem_union_right _ (mem_subRange.2 ⟨?_, ?_⟩)
          · linarith only [hm'_z, hu_range_z]
          · linarith only [hm'_z, hj_mid_z.1, hqr_lt_z]
        have hl2_mem : (K : ℤ) * r' ∈
            subRange p ((m' : ℤ) - r') ∪ subRange p ((m' : ℤ) - q) := by
          refine Finset.mem_union_right _ (mem_subRange.2 ⟨?_, ?_⟩)
          · linarith only [hm'_z, hu_range_z]
          · linarith only [hm'_z, hj_mid_z.1, hqr_lt_z]
        have hr'_pos : 0 < r' := by dsimp only [r']; omega
        have hp_pos : 0 < p := by omega
        have hq_pos : 0 < q := by omega
        have hlt_mul_z : (m' : ℤ) < (p : ℤ) * q * r' := by
          exact_mod_cast lt_of_le_of_lt hm'_spec.1 (phiTriple_lt_mul hp_pos hq_pos hr'_pos)
        have hL6 := ieCoeff_sub_pq_of_two_dvd hp_pos hpq_lt hpr'_lt hpq hqr' hr'p
          hlt_mul_z hcard (dvd_mul_left _ _) hl_mem hl2_mem (Or.inr (by ring))
        have hdiff_le_neg1 : ieCoeff p q r' (m' : ℤ) - ieCoeff p q r' ((m' : ℤ) - p * q) ≤ -1 := by
          by_cases hmpq : (m' : ℤ) - p * q < 0
          · rw [ieCoeff_of_neg hmpq]
            omega
          · have hqp_le : p * q ≤ m' := by
              have : ((p * q : ℕ) : ℤ) ≤ m' := by push_cast; omega
              exact Int.ofNat_le.1 this
            have hlt : m' - p * q < m' := Nat.sub_lt (by omega) hpq_pos
            have hnotP : ¬ P (m' - p * q) := hm'_min _ hlt
            have hge_min := coeffMin_le_ieCoeff hp hq hr' hpq hqr' hr'p ((m' : ℤ) - p * q)
            have hne : ieCoeff p q r' ((m' : ℤ) - p * q) ≠
                (inclusionExclusionTernary p q r' ℤ).coeffMin := by
              intro heq
              apply hnotP
              refine ⟨le_trans (Nat.sub_le _ _) hm'_spec.1, ?_⟩
              rwa [Nat.cast_sub hqp_le, Nat.cast_mul]
            rw [hm'_spec.2]
            omega
        have hchi_k : chi p q r' ((K : ℤ) * r') = 1 := by
          have hb1 := chi_zero_or_one p q r' (((K : ℤ) - 1) * r')
          have hb2 := chi_zero_or_one p q r' ((K : ℤ) * r')
          omega
        have hsK1 : sInd p q K = 1 := by
          rw [← chi_mul_eq_sInd (by omega) (by omega) hr'_pos hpq hqr' hr'p
            (lt_trans hK_lt hpq_prod_lt)]
          exact hchi_k
        have hbinK1 : (binIE p q).coeff (K + 1) ≤ 0 := by
          have hlt_pq : K + 1 < p * q := by omega
          rw [binIE_coeff_eq_sInd_sub (by omega) (by omega) hpq hlt_pq,
            show ((K + 1 : ℕ) : ℤ) - 1 = K by push_cast; ring, hsK1]
          rcases sInd_zero_or_one p q ((K + 1 : ℕ) : ℤ) with h | h <;> omega
        let m₁ := K * r + j'
        have hm₁_cmp : ieCoeff p q r (m₁ : ℤ) - ieCoeff p q r' (m' : ℤ) =
            (binIE p q).coeff (K + 1) := by
          rw [ieCoeff_eq_sum_binIE hp hq hr hpq hqr hrp m₁,
            ieCoeff_eq_sum_binIE hp hq hr' hpq hqr' hr'p m']
          rw [← Finset.sum_sub_distrib]
          have hK1_mem : K + 1 ∈ Finset.range ((p - 1) * (q - 1) + 1) :=
            Finset.mem_range.2 (by omega)
          rw [Finset.sum_eq_single (K + 1)]
          · have hk1_le : (K + 1) * r ≤ m₁ := by
              dsimp only [m₁]
              rw [Nat.add_mul, Nat.one_mul]
              omega
            have hk2_le : ¬ (K + 1) * r' ≤ m' := by
              intro h
              have h' : (K + 1) * r' ≤ K * r' + j' := hm'_div ▸ h
              rw [Nat.add_mul, Nat.one_mul] at h'
              omega
            rw [ite_eq_left hk1_le, ite_eq_right hk2_le, sub_zero]
            have hrem_lt : m₁ - (K + 1) * r < p := by
              have hrem_eq : m₁ - (K + 1) * r = j' - r := by
                dsimp only [m₁]
                rw [Nat.add_mul, Nat.one_mul]
                omega
              rw [hrem_eq]
              omega
            have hrem_mod : (m₁ - (K + 1) * r) % (p * q) = m₁ - (K + 1) * r :=
              Nat.mod_eq_of_lt (lt_of_lt_of_le hrem_lt (Nat.le_mul_of_pos_right p (by omega)))
            rw [hrem_mod, kerPoly_coeff p q _, ite_eq_left hrem_lt,
              ite_eq_right (by omega : ¬ (q ≤ m₁ - (K + 1) * r ∧ m₁ - (K + 1) * r < p + q)),
              sub_zero, mul_one]
          · intro k hk hne
            rw [Finset.mem_range] at hk
            by_cases hk_le : k ≤ K
            · have ha : k * r ≤ m₁ := by
                dsimp only [m₁]
                exact le_trans (Nat.mul_le_mul_right r hk_le) (Nat.le_add_right _ _)
              have hb : k * r' ≤ m' := by
                rw [hm'_div]; exact le_trans (Nat.mul_le_mul_right r' hk_le) (Nat.le_add_right _ _)
              rw [ite_eq_left ha, ite_eq_left hb]
              have heq_mod : (m₁ - k * r) % (p * q) = (m' - k * r') % (p * q) := by
                have hmod_z : ((m₁ - k * r : ℕ) : ℤ) ≡ (m' - k * r' : ℕ) [ZMOD (p * q : ℕ)] := by
                  rw [Int.modEq_iff_dvd]
                  refine ⟨(K : ℤ) - k, ?_⟩
                  zify [ha, hb]
                  simp only [m₁, hm'_div, r']
                  push_cast
                  ring
                exact Int.natCast_modEq_iff.1 hmod_z
              rw [heq_mod, sub_self]
            · have hk_ge2 : K + 2 ≤ k := by omega
              have ha : ¬ k * r ≤ m₁ := by
                intro h
                have : (K + 2) * r ≤ k * r := Nat.mul_le_mul_right r hk_ge2
                have hj_lt_2r : j' < 2 * r := by omega
                dsimp [m₁] at h
                nlinarith only [h, this, hj_lt_2r]
              have hb : ¬ k * r' ≤ m' := by
                intro h
                have : (K + 1) * r' ≤ k * r' := Nat.mul_le_mul_right r' (by omega)
                rw [hm'_div] at h
                nlinarith only [h, this, hj'_lt]
              rw [ite_eq_right ha, ite_eq_right hb, sub_self]
          · intro hnot
            exact absurd hK1_mem hnot
        exact hbound_of_eq m₁ (by linarith only [hm₁_cmp, hbinK1])
  ext c
  constructor
  · intro hc
    have h1 := le_coeffMax_of_mem hc
    have h2 := coeffMin_le_of_mem hc
    exact (mem_coeffSet_iff_coeffMin_le_le_coeffMax hp hq hr hpq hqr hrp c).2
      ⟨le_trans hmin_ge h2, le_trans h1 hmax_le⟩
  · exact fun hc ↦ hsub1 hc

/-- **Lemma 4** (`main.tex:406-411`, equation `(4.11)`): for pairwise coprime $p, q, r \ge 2$ with
$r > \max(p, q)$, $\mathcal{A}_{\{p,q,r+pq\}} = \mathcal{A}_{\{p,q,r\}}$. -/
theorem coeffSet_inclusionExclusionTernary_add_mul {p q r : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p) (hmax : max p q < r) :
    (inclusionExclusionTernary p q (r + p * q) ℤ).coeffSet =
      (inclusionExclusionTernary p q r ℤ).coeffSet := by
  have hp_ne_q : p ≠ q := by
    intro h; subst h; have := hpq; simp at this; omega
  rcases lt_or_gt_of_ne hp_ne_q with hlt | hgt
  · exact coeffSet_add_mul_of_lt hp hq hr hpq hqr hrp hlt (lt_of_le_of_lt (le_max_right _ _) hmax)
  · rw [inclusionExclusionTernary_swap_left p q (r + p * q) ℤ,
      inclusionExclusionTernary_swap_left p q r ℤ, mul_comm p q]
    exact coeffSet_add_mul_of_lt hq hp hr hpq.symm hrp.symm hqr.symm hgt
      (lt_of_le_of_lt (le_max_left _ _) hmax)

/-- Iterated Kaplan shift invariance: for pairwise coprime $p, q, r \ge 2$ with $r > \max(p, q)$
and any $k \in \mathbb{N}$, $\mathcal{A}_{\{p,q,r+kpq\}} = \mathcal{A}_{\{p,q,r\}}$. -/
theorem coeffSet_inclusionExclusionTernary_add_mul_nat {p q r : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p) (hmax : max p q < r) (k : ℕ) :
    (inclusionExclusionTernary p q (r + k * (p * q)) ℤ).coeffSet =
      (inclusionExclusionTernary p q r ℤ).coeffSet := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hrk : 2 ≤ r + k * (p * q) := by omega
    have hqrk : q.Coprime (r + k * (p * q)) := by
      rw [show k * (p * q) = (k * p) * q by ring]
      exact coprime_add_mul_aux hqr
    have hrkp : (r + k * (p * q)).Coprime p := by
      rw [show k * (p * q) = (k * q) * p by ring]
      exact (coprime_add_mul_aux hrp.symm).symm
    have hmaxk : max p q < r + k * (p * q) := by omega
    rw [show r + (k + 1) * (p * q) = (r + k * (p * q)) + p * q by ring]
    exact (coeffSet_inclusionExclusionTernary_add_mul hp hq hrk hpq hqrk hrkp hmaxk).trans ih

/-- For pairwise coprime $p, q, r \ge 2$ with $r > \max(p, q)$, shifting $r$ by $pq$ preserves
`coeffMax`. -/
theorem coeffMax_inclusionExclusionTernary_add_mul {p q r : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p) (hmax : max p q < r) :
    (inclusionExclusionTernary p q (r + p * q) ℤ).coeffMax =
      (inclusionExclusionTernary p q r ℤ).coeffMax := by
  simp only [coeffMax_def,
    coeffSet_inclusionExclusionTernary_add_mul hp hq hr hpq hqr hrp hmax]

/-- For pairwise coprime $p, q, r \ge 2$ with $r > \max(p, q)$, shifting $r$ by $pq$ preserves
`coeffMin`. -/
theorem coeffMin_inclusionExclusionTernary_add_mul {p q r : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p) (hmax : max p q < r) :
    (inclusionExclusionTernary p q (r + p * q) ℤ).coeffMin =
      (inclusionExclusionTernary p q r ℤ).coeffMin := by
  simp only [coeffMin_def,
    coeffSet_inclusionExclusionTernary_add_mul hp hq hr hpq hqr hrp hmax]

/-- For pairwise coprime $p, q, r \ge 2$ with $r > \max(p, q)$, shifting $r$ by $pq$ preserves
`coeffHeight`. -/
theorem coeffHeight_inclusionExclusionTernary_add_mul {p q r : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p) (hmax : max p q < r) :
    (inclusionExclusionTernary p q (r + p * q) ℤ).coeffHeight =
      (inclusionExclusionTernary p q r ℤ).coeffHeight := by
  apply Int.ofNat.inj
  change ((inclusionExclusionTernary p q (r + p * q) ℤ).coeffHeight : ℤ) =
    ((inclusionExclusionTernary p q r ℤ).coeffHeight : ℤ)
  rw [coeffHeight_eq_max_coeffMax_neg_coeffMin, coeffHeight_eq_max_coeffMax_neg_coeffMin,
    coeffMax_inclusionExclusionTernary_add_mul hp hq hr hpq hqr hrp hmax,
    coeffMin_inclusionExclusionTernary_add_mul hp hq hr hpq hqr hrp hmax]

end Lemma4

end Papers.arxiv_2602_07727
