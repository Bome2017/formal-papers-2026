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

public import Papers.arxiv_2602_07727.Preliminaries

import Mathlib.Tactic.Zify

/-!
# Shift Identities for Inclusion-Exclusion Coefficients (Lemmas 5 and 6)

This module proves **Lemma 5** and **Lemma 6** of Bachman (`arXiv:2602.07727`, Section 4),
relating shifted inclusion-exclusion coefficients $a_m - a_{m-pq}$ and $a_m - a_{m-pr}$ to
multiples of $r$ and $q$ inside the argument range $\mathcal{N}_m$.

## Main declarations

- `ieCoeff_swap_left`, `ieCoeff_swap_right`: symmetry of $a_m$ under permuting $p, q, r$.
- `ieCoeff_eq_sub_pq`, `ieCoeff_eq_sub_pr`: **Lemma 5** (`main.tex:425-430`), proving
  $a_m = a_{m-pq}$ when $\mathcal{N}_m$ contains no multiple of $r$, and $a_m = a_{m-pr}$ when
  $\mathcal{N}_m$ contains no multiple of $q$.
- `existsUnique_pair_dvd_r_of_card_eq_two`, `ieCoeff_sub_pq_of_two_dvd`,
  `existsUnique_pair_dvd_q_of_card_eq_two`, `ieCoeff_sub_pr_of_two_dvd`: **Lemma 6**
  (`main.tex:432-453`), proving uniqueness of the sign pairing in `(4.14)`/`(4.16)` and the
  difference formulas `(4.15)` and `(4.17)` under `p < q`, `p < r`, and `m < p * q * r`.

## Source correspondence

- `main.tex` (`arXiv:2602.07727`):
  - Section 4 (`main.tex:425-453`): Lemma 5, Lemma 6, equations `(4.14)-(4.17)`.

## Formalization Notes

Lemma 6 (`main.tex:432-453`) omits `p < q, r` (whereas Section 2 drops ordering) and the index
bound `m < p * q * r`; both hypotheses are explicitly included here (see
`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2602_07727

open Polynomial

section SymmetryHelpers

/-- Symmetry of `ieCoeff p q r m` under swapping the first two parameters `p` and `q`. -/
theorem ieCoeff_swap_left (p q r : ℕ) (m : ℤ) :
    ieCoeff p q r m = ieCoeff q p r m := by
  simp only [ieCoeff_def, inclusionExclusionTernary_swap_left]

/-- Symmetry of `ieCoeff p q r m` under swapping the last two parameters `q` and `r`. -/
theorem ieCoeff_swap_right (p q r : ℕ) (m : ℤ) :
    ieCoeff p q r m = ieCoeff p r q m := by
  simp only [ieCoeff_def, inclusionExclusionTernary_swap_right]

/-- Swapping `q` and `r` leaves the argument range `argRange p (-q) (-r) m` unchanged. -/
theorem argRange_swap_qr (p q r : ℕ) (m : ℤ) :
    argRange p (-(q : ℤ)) (-(r : ℤ)) m = argRange p (-(r : ℤ)) (-(q : ℤ)) m := by
  ext u
  simp only [mem_argRange]
  rw [show m + -(q : ℤ) + -(r : ℤ) = m + -(r : ℤ) + -(q : ℤ) by ring]
  tauto

end SymmetryHelpers

section Lemma5

private theorem phiTriple_lt_mul_sub_pq {p q r : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r) :
    phiTriple p q r < p * q * r - p * q ∧ p * q ≤ p * q * r := by
  have hle : p * q ≤ p * q * r := Nat.le_mul_of_pos_right (p * q) (by omega)
  have hlt : phiTriple p q r + p * q < p * q * r := by
    rw [phiTriple_def]
    zify [show 1 ≤ p by omega, show 1 ≤ q by omega, show 1 ≤ r by omega]
    have hpr : (0 : ℤ) < ((p : ℤ) - 1) * ((r : ℤ) - 1) := by nlinarith only [hp, hr]
    have hqr : (0 : ℤ) < (q : ℤ) * ((r : ℤ) - 1) := by nlinarith only [hq, hr]
    linarith only [hpr, hqr]
  exact ⟨by omega, hle⟩

private theorem zCoord_eq_zero_iff_dvd {p q r : ℕ} (hr : 0 < r)
    (hqr : q.Coprime r) (hrp : r.Coprime p) (u : ℤ) :
    zCoord p q r u = 0 ↔ (r : ℤ) ∣ u := by
  have hz_mod := zCoord_modEq hqr hrp u
  have hz0 := zCoord_nonneg p q hr u
  have hzr := zCoord_lt p q hr u
  constructor
  · intro hz
    rw [hz, zero_mul] at hz_mod
    exact Int.modEq_zero_iff_dvd.1 hz_mod
  · intro hdvd
    have hmod0 : u ≡ 0 [ZMOD r] := Int.modEq_zero_iff_dvd.2 hdvd
    have hzm : zCoord p q r u * ((p : ℤ) * q) ≡ 0 [ZMOD r] := hz_mod.symm.trans hmod0
    have hdvd_mul : (r : ℤ) ∣ zCoord p q r u * ((p : ℤ) * q) :=
      Int.modEq_zero_iff_dvd.1 hzm
    rw [Int.natCast_dvd] at hdvd_mul
    have hdvd_nat : r ∣ (zCoord p q r u).natAbs * (p * q) := by
      simpa [Int.natAbs_mul] using hdvd_mul
    have hcop : r.Coprime (p * q) := hrp.mul_right hqr.symm
    have hrz : r ∣ (zCoord p q r u).natAbs := hcop.dvd_of_dvd_mul_right hdvd_nat
    have hlt_nat : (zCoord p q r u).natAbs < r := by omega
    have hz_abs : (zCoord p q r u).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hrz hlt_nat
    omega

private theorem chi_sub_pq_eq_of_not_dvd {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p)
    {u : ℤ} (hndvd : ¬ (r : ℤ) ∣ u) :
    chi p q r (u - p * q) = chi p q r u := by
  have hz_ne : zCoord p q r u ≠ 0 := fun h0 ↦
    hndvd ((zCoord_eq_zero_iff_dvd hr hqr hrp u).1 h0)
  have hz0 := zCoord_nonneg p q hr u
  have hzr := zCoord_lt p q hr u
  have hdec := crt_decomp hpq hqr hrp u
  have hrepr : u - p * q =
      xCoord p q r u * (q * r) + yCoord p q r u * (p * r) +
        (zCoord p q r u - 1) * (p * q) + deltaCoord p q r u * (p * q * r) := by
    linear_combination hdec
  have hu := crt_unique hp hq hr hpq hqr hrp
    (xCoord_nonneg hp q r u) (xCoord_lt hp q r u)
    (yCoord_nonneg p hq r u) (yCoord_lt p hq r u)
    (by omega) (by omega) hrepr
  simp only [chi_def, hu.2.2.2]

private theorem chi_sub_pq_of_dvd {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p)
    {u : ℤ} (hu_lt : u < p * q * r) (hdvd : (r : ℤ) ∣ u) :
    chi p q r u - chi p q r (u - p * q) = chi p q r u := by
  by_cases hu0 : u < 0
  · have h1 := chi_of_neg hp hq hr hpq hqr hrp hu0
    have h2 := chi_of_neg hp hq hr hpq hqr hrp (by nlinarith only [hu0, hp, hq] : u - p * q < 0)
    rw [h1, h2, sub_zero]
  · have hz0 : zCoord p q r u = 0 := (zCoord_eq_zero_iff_dvd hr hqr hrp u).2 hdvd
    have hdec := crt_decomp hpq hqr hrp u
    rw [hz0, zero_mul, add_zero] at hdec
    have hrepr : u - p * q =
        xCoord p q r u * (q * r) + yCoord p q r u * (p * r) +
          ((r : ℤ) - 1) * (p * q) + (deltaCoord p q r u - 1) * (p * q * r) := by
      linear_combination hdec
    have hcrt := crt_unique hp hq hr hpq hqr hrp
      (xCoord_nonneg hp q r u) (xCoord_lt hp q r u)
      (yCoord_nonneg p hq r u) (yCoord_lt p hq r u)
      (by omega) (by omega) hrepr
    have hd_shift : deltaCoord p q r (u - p * q) = deltaCoord p q r u - 1 := hcrt.2.2.2.symm
    by_cases hdelta : deltaCoord p q r u = 0
    · have h1 : chi p q r u = 1 := (chi_eq_one_iff p q r u).2 hdelta
      have h2 : chi p q r (u - p * q) = 0 := (chi_eq_zero_iff p q r (u - p * q)).2 (by omega)
      rw [h1, h2, sub_zero]
    · have hx_nn : 0 ≤ xCoord p q r u * (q * r) :=
        mul_nonneg (xCoord_nonneg hp q r u) (by positivity)
      have hy_nn : 0 ≤ yCoord p q r u * (p * r) :=
        mul_nonneg (yCoord_nonneg p hq r u) (by positivity)
      have hpqr_pos : (0 : ℤ) < (p : ℤ) * q * r := by positivity
      have hd_le : deltaCoord p q r u ≤ 0 := by
        by_contra hgt
        have hd1 : 1 ≤ deltaCoord p q r u := by omega
        have hmul : (p : ℤ) * q * r ≤ deltaCoord p q r u * (p * q * r) := by
          simpa [one_mul] using mul_le_mul_of_nonneg_right hd1 hpqr_pos.le
        linarith only [hdec, hx_nn, hy_nn, hmul, hu_lt]
      have hd_neg : deltaCoord p q r u ≤ -1 := by omega
      have h1 : chi p q r u = 0 := (chi_eq_zero_iff p q r u).2 hdelta
      have h2 : chi p q r (u - p * q) = 0 :=
        (chi_eq_zero_iff p q r (u - p * q)).2 (by omega)
      rw [h1, h2, sub_zero]

/-- **Lemma 5** (`main.tex:425-430`, part 1): if $\mathcal{N}_m$ contains no multiple of $r$,
then $a_m = a_{m-pq}$. -/
theorem ieCoeff_eq_sub_pq {p q r : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p) {m : ℤ}
    (hm_no : ∀ u ∈ argRange p (-(q : ℤ)) (-(r : ℤ)) m, ¬ (r : ℤ) ∣ u) :
    ieCoeff p q r m = ieCoeff p q r (m - p * q) := by
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have hr0 : 0 < r := by omega
  by_cases hm_lt : m < p * q * r
  · have hm_sub_lt : m - p * q < p * q * r := by
      have hpq_nn : (0 : ℤ) ≤ p * q := by positivity
      linarith only [hm_lt, hpq_nn]
    rw [ieCoeff_eq_sum_chi hp0 hq0 hr0 hpq hqr hrp hm_lt,
      ieCoeff_eq_sum_chi hp0 hq0 hr0 hpq hqr hrp hm_sub_lt]
    symm
    refine Finset.sum_nbij' (fun n ↦ n + p * q) (fun n ↦ n - p * q)
      (fun n hn ↦ ?_) (fun n hn ↦ ?_) (fun n _ ↦ by ring) (fun n _ ↦ by ring)
      (fun n hn ↦ ?_)
    · rw [mem_subRange] at hn ⊢
      omega
    · rw [mem_subRange] at hn ⊢
      omega
    · have hn' : n + p * q ∈ subRange p m := by
        rw [mem_subRange] at hn ⊢
        omega
      have h0 : ¬ (r : ℤ) ∣ (n + p * q) :=
        hm_no (n + p * q) (mem_argRange.2 (Or.inl hn'))
      have hq_mem : n + p * q - q ∈ subRange p (m + -(q : ℤ)) := by
        rw [mem_subRange] at hn' ⊢
        omega
      have hq_nd : ¬ (r : ℤ) ∣ (n + p * q - q) :=
        hm_no _ (mem_argRange.2 (Or.inr (Or.inl hq_mem)))
      have hr_mem : n + p * q - r ∈ subRange p (m + -(r : ℤ)) := by
        rw [mem_subRange] at hn' ⊢
        omega
      have hr_nd : ¬ (r : ℤ) ∣ (n + p * q - r) :=
        hm_no _ (mem_argRange.2 (Or.inr (Or.inr (Or.inl hr_mem))))
      have hqr_mem : n + p * q - q - r ∈ subRange p (m + -(q : ℤ) + -(r : ℤ)) := by
        rw [mem_subRange] at hn' ⊢
        omega
      have hqr_nd : ¬ (r : ℤ) ∣ (n + p * q - q - r) :=
        hm_no _ (mem_argRange.2 (Or.inr (Or.inr (Or.inr hqr_mem))))
      have e1 := chi_sub_pq_eq_of_not_dvd hp0 hq0 hr0 hpq hqr hrp h0
      have e2 := chi_sub_pq_eq_of_not_dvd hp0 hq0 hr0 hpq hqr hrp hq_nd
      have e3 := chi_sub_pq_eq_of_not_dvd hp0 hq0 hr0 hpq hqr hrp hr_nd
      have e4 := chi_sub_pq_eq_of_not_dvd hp0 hq0 hr0 hpq hqr hrp hqr_nd
      rw [show n + p * q - p * q = n by ring] at e1
      rw [show n + p * q - q - p * q = n - q by ring] at e2
      rw [show n + p * q - r - p * q = n - r by ring] at e3
      rw [show n + p * q - q - r - p * q = n - q - r by ring] at e4
      rw [e1, e2, e3, e4]
  · obtain ⟨hp_lt, hpq_le⟩ := phiTriple_lt_mul_sub_pq hp hq hr
    have hcast_pqr : ((p * q * r : ℕ) : ℤ) = (p : ℤ) * q * r := by push_cast; rfl
    have hcast_pq : ((p * q : ℕ) : ℤ) = (p : ℤ) * q := by push_cast; rfl
    have hphi_lt : (phiTriple p q r : ℤ) < (p : ℤ) * q * r - (p : ℤ) * q := by
      zify [hpq_le] at hp_lt
      simpa [hcast_pqr, hcast_pq] using hp_lt
    have hm1 : (phiTriple p q r : ℤ) < m := by
      linarith only [hm_lt, hphi_lt, show (0 : ℤ) ≤ p * q by positivity]
    have hm2 : (phiTriple p q r : ℤ) < m - p * q := by linarith only [hm_lt, hphi_lt]
    rw [ieCoeff_eq_zero_of_phiTriple_lt (by omega) (by omega) (by omega) hpq hqr hrp hm1,
      ieCoeff_eq_zero_of_phiTriple_lt (by omega) (by omega) (by omega) hpq hqr hrp hm2]

/-- **Lemma 5** (`main.tex:425-430`, part 2): if $\mathcal{N}_m$ contains no multiple of $q$,
then $a_m = a_{m-pr}$. -/
theorem ieCoeff_eq_sub_pr {p q r : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p) {m : ℤ}
    (hm_no : ∀ u ∈ argRange p (-(q : ℤ)) (-(r : ℤ)) m, ¬ (q : ℤ) ∣ u) :
    ieCoeff p q r m = ieCoeff p q r (m - p * r) := by
  rw [ieCoeff_swap_right p q r m, ieCoeff_swap_right p q r (m - p * r)]
  rw [argRange_swap_qr] at hm_no
  exact ieCoeff_eq_sub_pq hp hr hq hrp.symm hqr.symm hpq.symm hm_no

end Lemma5

section Lemma6

private theorem ieCoeff_sub_pq_eq_sum_dvd {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p)
    {m : ℤ} (hm : m < p * q * r) :
    ieCoeff p q r m - ieCoeff p q r (m - p * q) =
      (∑ u ∈ (subRange p m).filter (fun u ↦ (r : ℤ) ∣ u), chi p q r u) -
        (∑ u ∈ (subRange p (m - q)).filter (fun u ↦ (r : ℤ) ∣ u), chi p q r u) -
        (∑ u ∈ (subRange p (m - r)).filter (fun u ↦ (r : ℤ) ∣ u), chi p q r u) +
        (∑ u ∈ (subRange p (m - q - r)).filter (fun u ↦ (r : ℤ) ∣ u), chi p q r u) := by
  have hm_sub : m - p * q < p * q * r := by
    have hpq_nn : (0 : ℤ) ≤ p * q := by positivity
    linarith only [hm, hpq_nn]
  rw [ieCoeff_eq_sum_chi hp hq hr hpq hqr hrp hm,
    ieCoeff_eq_sum_chi hp hq hr hpq hqr hrp hm_sub]
  have hshift :
      ∑ n ∈ subRange p (m - p * q),
        (chi p q r n - chi p q r (n - q) - chi p q r (n - r) + chi p q r (n - q - r)) =
      ∑ n ∈ subRange p m,
        (chi p q r (n - p * q) - chi p q r (n - q - p * q) -
          chi p q r (n - r - p * q) + chi p q r (n - q - r - p * q)) := by
    refine Finset.sum_nbij' (fun n ↦ n + p * q) (fun n ↦ n - p * q)
      (fun n hn ↦ ?_) (fun n hn ↦ ?_) (fun n _ ↦ by ring) (fun n _ ↦ by ring)
      (fun n _ ↦ ?_)
    · rw [mem_subRange] at hn ⊢; omega
    · rw [mem_subRange] at hn ⊢; omega
    · rw [show n + p * q - p * q = n by ring, show n + p * q - q - p * q = n - q by ring,
        show n + p * q - r - p * q = n - r by ring,
        show n + p * q - q - r - p * q = n - q - r by ring]
  rw [hshift, ← Finset.sum_sub_distrib]
  have hterm : ∀ n ∈ subRange p m,
      (chi p q r n - chi p q r (n - q) - chi p q r (n - r) + chi p q r (n - q - r)) -
        (chi p q r (n - p * q) - chi p q r (n - q - p * q) -
          chi p q r (n - r - p * q) + chi p q r (n - q - r - p * q)) =
      (if (r : ℤ) ∣ n then chi p q r n else 0) -
        (if (r : ℤ) ∣ n - q then chi p q r (n - q) else 0) -
        (if (r : ℤ) ∣ n - r then chi p q r (n - r) else 0) +
        (if (r : ℤ) ∣ n - q - r then chi p q r (n - q - r) else 0) := by
    intro n hn
    have hn_le : n ≤ m := (mem_subRange.1 hn).2
    have hdiff : ∀ u : ℤ, u ≤ m →
        chi p q r u - chi p q r (u - p * q) = if (r : ℤ) ∣ u then chi p q r u else 0 := by
      intro u hu
      split_ifs with hd
      · exact chi_sub_pq_of_dvd hp hq hr hpq hqr hrp (by omega) hd
      · rw [chi_sub_pq_eq_of_not_dvd hp hq hr hpq hqr hrp hd, sub_self]
    have d1 := hdiff n (by omega)
    have d2 := hdiff (n - q) (by omega)
    have d3 := hdiff (n - r) (by omega)
    have d4 := hdiff (n - q - r) (by omega)
    rw [← d1, ← d2, ← d3, ← d4]
    ring
  rw [Finset.sum_congr rfl hterm]
  have hsum_shift : ∀ s : ℤ,
      ∑ n ∈ subRange p m, (if (r : ℤ) ∣ n - s then chi p q r (n - s) else 0) =
        ∑ u ∈ (subRange p (m - s)).filter (fun u ↦ (r : ℤ) ∣ u), chi p q r u := by
    intro s
    rw [Finset.sum_filter]
    refine Finset.sum_nbij' (fun n ↦ n - s) (fun u ↦ u + s)
      (fun n hn ↦ ?_) (fun u hu ↦ ?_) (fun _ _ ↦ by ring) (fun _ _ ↦ by ring)
      (fun _ _ ↦ rfl)
    · rw [mem_subRange] at hn ⊢; omega
    · rw [mem_subRange] at hu ⊢; omega
  have h1 : ∑ n ∈ subRange p m, (if (r : ℤ) ∣ n then chi p q r n else 0) =
      ∑ u ∈ (subRange p m).filter (fun u ↦ (r : ℤ) ∣ u), chi p q r u := by
    rw [Finset.sum_filter]
  have h2 := hsum_shift (q : ℤ)
  have h3 := hsum_shift (r : ℤ)
  have h4 : ∑ n ∈ subRange p m,
      (if (r : ℤ) ∣ n - q - r then chi p q r (n - q - r) else 0) =
      ∑ u ∈ (subRange p (m - q - r)).filter (fun u ↦ (r : ℤ) ∣ u), chi p q r u := by
    simpa [sub_sub] using hsum_shift ((q : ℤ) + r)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, h1, h2, h3, h4]

private theorem card_filter_subRange_dvd_le_one {p r : ℕ} (hpr : p < r) (x : ℤ) :
    ((subRange p x).filter (fun u ↦ (r : ℤ) ∣ u)).card ≤ 1 := by
  refine Finset.card_le_one.2 fun a ha b hb ↦ ?_
  rw [Finset.mem_filter, mem_subRange] at ha hb
  obtain ⟨k, hk⟩ := dvd_sub ha.2 hb.2
  have hzero : k = 0 := by nlinarith only [ha.1.1, ha.1.2, hb.1.1, hb.1.2, hk, hpr]
  rw [hzero, mul_zero] at hk
  omega

private theorem subRange_dvd_structure {p q r : ℕ} (hpq_lt : p < q) (hpr_lt : p < r) (m : ℤ)
    (hcard : ((argRange p (-(q : ℤ)) (-(r : ℤ)) m).filter (fun u ↦ (r : ℤ) ∣ u)).card = 2) :
    (∃ l ∈ subRange p m, (r : ℤ) ∣ l ∧ l - r ∈ subRange p (m - r) ∧
      (∀ u ∈ subRange p (m - q), ¬ (r : ℤ) ∣ u) ∧
      (∀ u ∈ subRange p (m - q - r), ¬ (r : ℤ) ∣ u)) ∨
    (∃ l ∈ subRange p (m - q - r), (r : ℤ) ∣ l ∧ l + r ∈ subRange p (m - q) ∧
      (∀ u ∈ subRange p m, ¬ (r : ℤ) ∣ u) ∧
      (∀ u ∈ subRange p (m - r), ¬ (r : ℤ) ∣ u)) := by
  let F := (argRange p (-(q : ℤ)) (-(r : ℤ)) m).filter (fun u ↦ (r : ℤ) ∣ u)
  let F₀ := (subRange p m).filter (fun u ↦ (r : ℤ) ∣ u)
  let Fq := (subRange p (m - q)).filter (fun u ↦ (r : ℤ) ∣ u)
  let Fr := (subRange p (m - r)).filter (fun u ↦ (r : ℤ) ∣ u)
  let Fqr := (subRange p (m - q - r)).filter (fun u ↦ (r : ℤ) ∣ u)
  have hF_card : F.card = 2 := hcard
  have hF_union : F = F₀ ∪ Fq ∪ Fr ∪ Fqr := by
    ext u
    simp only [F, F₀, Fq, Fr, Fqr, Finset.mem_union, Finset.mem_filter, mem_argRange,
      sub_eq_add_neg, add_assoc]
    tauto
  have hno_qr_inter : ∀ u, ¬ (u ∈ Fq ∧ u ∈ Fr) := by
    rintro u ⟨huq, hur⟩
    simp only [Fq, Fr, Finset.mem_filter, mem_subRange] at huq hur
    have hmem1 : u - r ∈ F := by
      simp only [F, Finset.mem_filter, mem_argRange, mem_subRange]
      refine ⟨Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)), dvd_sub huq.2 dvd_rfl⟩
    have hmem2 : u ∈ F := by
      simp only [F, Finset.mem_filter, mem_argRange, mem_subRange]
      refine ⟨Or.inr (Or.inl ⟨by omega, by omega⟩), huq.2⟩
    have hmem3 : u + r ∈ F := by
      simp only [F, Finset.mem_filter, mem_argRange, mem_subRange]
      refine ⟨Or.inl ⟨by omega, by omega⟩, dvd_add hur.2 dvd_rfl⟩
    have hsub : {u - r, u, u + r} ⊆ F := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have h3 : ({u - r, u, u + r} : Finset ℤ).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
    have hle := Finset.card_le_card hsub
    omega
  have hr_to_0 : ∀ u ∈ Fr, u + r ∈ F₀ := by
    intro u hu
    simp only [Fr, F₀, Finset.mem_filter, mem_subRange] at hu ⊢
    exact ⟨⟨by omega, by omega⟩, dvd_add hu.2 dvd_rfl⟩
  have hq_to_qr : ∀ u ∈ Fq, u - r ∈ Fqr := by
    intro u hu
    simp only [Fq, Fqr, Finset.mem_filter, mem_subRange] at hu ⊢
    exact ⟨⟨by omega, by omega⟩, dvd_sub hu.2 dvd_rfl⟩
  have h0_or_qr : F₀.Nonempty ∨ Fqr.Nonempty := by
    by_contra hnone
    have hF0 : F₀ = ∅ := Finset.not_nonempty_iff_eq_empty.1 fun h ↦ hnone (Or.inl h)
    have hFqr : Fqr = ∅ := Finset.not_nonempty_iff_eq_empty.1 fun h ↦ hnone (Or.inr h)
    have hFq : Fq = ∅ := Finset.eq_empty_of_forall_notMem fun u hu ↦
      Finset.not_nonempty_iff_eq_empty.2 hFqr ⟨u - r, hq_to_qr u hu⟩
    have hFr : Fr = ∅ := Finset.eq_empty_of_forall_notMem fun u hu ↦
      Finset.not_nonempty_iff_eq_empty.2 hF0 ⟨u + r, hr_to_0 u hu⟩
    rw [hF_union, hF0, hFq, hFr, hFqr] at hF_card
    simp at hF_card
  have hnot_both : ¬ (F₀.Nonempty ∧ Fqr.Nonempty) := by
    rintro ⟨⟨l, hl⟩, ⟨l', hl'⟩⟩
    simp only [F₀, Fqr, Finset.mem_filter, mem_subRange] at hl hl'
    have h1 : l ∈ F := by
      rw [hF_union]
      simp only [F₀, Finset.mem_union, Finset.mem_filter, mem_subRange]
      exact Or.inl (Or.inl (Or.inl hl))
    have h2 : l - r ∈ F := by
      rw [hF_union]
      refine Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr ?_)))
      simp only [Fr, Finset.mem_filter, mem_subRange]
      exact ⟨⟨by omega, by omega⟩, dvd_sub hl.2 dvd_rfl⟩
    have h3 : l' ∈ F := by
      rw [hF_union]
      refine Finset.mem_union.2 (Or.inr ?_)
      simp only [Fqr, Finset.mem_filter, mem_subRange]
      exact hl'
    have h4 : l' + r ∈ F := by
      rw [hF_union]
      refine Finset.mem_union.2
        (Or.inl (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr ?_)))))
      simp only [Fq, Finset.mem_filter, mem_subRange]
      exact ⟨⟨by omega, by omega⟩, dvd_add hl'.2 dvd_rfl⟩
    have hle_step : l' + r ≤ l - r := by
      obtain ⟨t, ht⟩ := dvd_sub hl.2 hl'.2
      have hgt_r : (r : ℤ) < l - l' := by omega
      have ht_gt : 1 < t := by nlinarith only [hgt_r, ht, hpr_lt]
      have ht2 : (2 : ℤ) ≤ t := by omega
      have h2r : 2 * (r : ℤ) ≤ l - l' := by nlinarith only [ht, ht2, hpr_lt]
      omega
    have hne_step : l' + r ≠ l - r := by
      intro heq
      have hfq : l' + r ∈ Fq := by
        simp only [Fq, Finset.mem_filter, mem_subRange]
        exact ⟨⟨by omega, by omega⟩, dvd_add hl'.2 dvd_rfl⟩
      have hfr : l - r ∈ Fr := by
        simp only [Fr, Finset.mem_filter, mem_subRange]
        exact ⟨⟨by omega, by omega⟩, dvd_sub hl.2 dvd_rfl⟩
      exact hno_qr_inter (l - r) ⟨heq ▸ hfq, hfr⟩
    have hdisj : l' + r < l - r := lt_of_le_of_ne hle_step hne_step
    have hsub : {l', l' + r, l - r, l} ⊆ F := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have h4c : ({l', l' + r, l - r, l} : Finset ℤ).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
    have hle := Finset.card_le_card hsub
    omega
  rcases h0_or_qr with ⟨l, hl⟩ | ⟨l, hl⟩
  · left
    have hFqr_empty : Fqr = ∅ :=
      Finset.not_nonempty_iff_eq_empty.1 fun h ↦ hnot_both ⟨⟨l, hl⟩, h⟩
    have hFq_empty : Fq = ∅ := Finset.eq_empty_of_forall_notMem fun u hu ↦
      Finset.not_nonempty_iff_eq_empty.2 hFqr_empty ⟨u - r, hq_to_qr u hu⟩
    simp only [F₀, Finset.mem_filter, mem_subRange] at hl
    refine ⟨l, mem_subRange.2 hl.1, hl.2, mem_subRange.2 ⟨by omega, by omega⟩, ?_, ?_⟩
    · intro u hu hdu
      have hmem : u ∈ Fq := Finset.mem_filter.2 ⟨hu, hdu⟩
      rw [hFq_empty] at hmem
      simp at hmem
    · intro u hu hdu
      have hmem : u ∈ Fqr := Finset.mem_filter.2 ⟨hu, hdu⟩
      rw [hFqr_empty] at hmem
      simp at hmem
  · right
    have hF0_empty : F₀ = ∅ :=
      Finset.not_nonempty_iff_eq_empty.1 fun h ↦ hnot_both ⟨h, ⟨l, hl⟩⟩
    have hFr_empty : Fr = ∅ := Finset.eq_empty_of_forall_notMem fun u hu ↦
      Finset.not_nonempty_iff_eq_empty.2 hF0_empty ⟨u + r, hr_to_0 u hu⟩
    simp only [Fqr, Finset.mem_filter, mem_subRange] at hl
    refine ⟨l, mem_subRange.2 hl.1, hl.2, mem_subRange.2 ⟨by omega, by omega⟩, ?_, ?_⟩
    · intro u hu hdu
      have hmem : u ∈ F₀ := Finset.mem_filter.2 ⟨hu, hdu⟩
      rw [hF0_empty] at hmem
      simp at hmem
    · intro u hu hdu
      have hmem : u ∈ Fr := Finset.mem_filter.2 ⟨hu, hdu⟩
      rw [hFr_empty] at hmem
      simp at hmem

/-- **Lemma 6** (`main.tex:432-453`, uniqueness of `(4.14)`): when $p < q$, $p < r$, and
$\mathcal{N}_m$ contains exactly two multiples of $r$, there exists a unique pair $(l, l_2)$
with $r \mid l$, $l \in I_m \cup I_{m-q-r}$, $l_2 \in I_{m-r} \cup I_{m-q}$, and
$l_2 = l \mp r$. -/
theorem existsUnique_pair_dvd_r_of_card_eq_two {p q r : ℕ}
    (hpq_lt : p < q) (hpr_lt : p < r) (m : ℤ)
    (hcard : ((argRange p (-(q : ℤ)) (-(r : ℤ)) m).filter (fun u ↦ (r : ℤ) ∣ u)).card = 2) :
    ∃! pl : ℤ × ℤ, (r : ℤ) ∣ pl.1 ∧
      pl.1 ∈ subRange p m ∪ subRange p (m - q - r) ∧
      pl.2 ∈ subRange p (m - r) ∪ subRange p (m - q) ∧
      (pl.2 = pl.1 - r ∨ pl.2 = pl.1 + r) := by
  have hr_pos : 0 < r := lt_of_le_of_lt (Nat.zero_le p) hpr_lt
  have huniq : ∀ {l l₂ l' l₂' : ℤ},
      (r : ℤ) ∣ l → l ∈ subRange p m ∪ subRange p (m - q - r) →
      l₂ ∈ subRange p (m - r) ∪ subRange p (m - q) → (l₂ = l - r ∨ l₂ = l + r) →
      (r : ℤ) ∣ l' → l' ∈ subRange p m ∪ subRange p (m - q - r) →
      l₂' ∈ subRange p (m - r) ∪ subRange p (m - q) → (l₂' = l' - r ∨ l₂' = l' + r) →
      (l', l₂') = (l, l₂) := by
    intro l l₂ l' l₂' hdl hl hl₂ hl₂e hdl' hl' hl₂' hl₂e'
    have hd_l2 : (r : ℤ) ∣ l₂ := by
      rcases hl₂e with rfl | rfl <;> [exact dvd_sub hdl dvd_rfl; exact dvd_add hdl dvd_rfl]
    have hd_l2' : (r : ℤ) ∣ l₂' := by
      rcases hl₂e' with rfl | rfl <;> [exact dvd_sub hdl' dvd_rfl; exact dvd_add hdl' dvd_rfl]
    rcases subRange_dvd_structure hpq_lt hpr_lt m hcard with
      ⟨l₀, hl₀m, hdl₀, hl₀r, hnoq, hnoqr⟩ | ⟨l₀, hl₀qr, hdl₀, hl₀q, hnom, hnor⟩
    · have hl_m : l ∈ subRange p m := (Finset.mem_union.1 hl).resolve_right fun h ↦ hnoqr l h hdl
      have hl'_m : l' ∈ subRange p m :=
        (Finset.mem_union.1 hl').resolve_right fun h ↦ hnoqr l' h hdl'
      have hl₂_r : l₂ ∈ subRange p (m - r) :=
        (Finset.mem_union.1 hl₂).resolve_right fun h ↦ hnoq l₂ h hd_l2
      have hl₂'_r : l₂' ∈ subRange p (m - r) :=
        (Finset.mem_union.1 hl₂').resolve_right fun h ↦ hnoq l₂' h hd_l2'
      have hc1 := Finset.card_le_one.1 (card_filter_subRange_dvd_le_one hpr_lt m)
      have hc2 := Finset.card_le_one.1 (card_filter_subRange_dvd_le_one hpr_lt (m - r))
      have he1 : l' = l :=
        hc1 l' (Finset.mem_filter.2 ⟨hl'_m, hdl'⟩) l (Finset.mem_filter.2 ⟨hl_m, hdl⟩)
      have he2 : l₂' = l₂ :=
        hc2 l₂' (Finset.mem_filter.2 ⟨hl₂'_r, hd_l2'⟩) l₂ (Finset.mem_filter.2 ⟨hl₂_r, hd_l2⟩)
      exact Prod.ext he1 he2
    · have hl_qr : l ∈ subRange p (m - q - r) :=
        (Finset.mem_union.1 hl).resolve_left fun h ↦ hnom l h hdl
      have hl'_qr : l' ∈ subRange p (m - q - r) :=
        (Finset.mem_union.1 hl').resolve_left fun h ↦ hnom l' h hdl'
      have hl₂_q : l₂ ∈ subRange p (m - q) :=
        (Finset.mem_union.1 hl₂).resolve_left fun h ↦ hnor l₂ h hd_l2
      have hl₂'_q : l₂' ∈ subRange p (m - q) :=
        (Finset.mem_union.1 hl₂').resolve_left fun h ↦ hnor l₂' h hd_l2'
      have hc1 := Finset.card_le_one.1 (card_filter_subRange_dvd_le_one hpr_lt (m - q - r))
      have hc2 := Finset.card_le_one.1 (card_filter_subRange_dvd_le_one hpr_lt (m - q))
      have he1 : l' = l :=
        hc1 l' (Finset.mem_filter.2 ⟨hl'_qr, hdl'⟩) l (Finset.mem_filter.2 ⟨hl_qr, hdl⟩)
      have he2 : l₂' = l₂ :=
        hc2 l₂' (Finset.mem_filter.2 ⟨hl₂'_q, hd_l2'⟩) l₂ (Finset.mem_filter.2 ⟨hl₂_q, hd_l2⟩)
      exact Prod.ext he1 he2
  rcases subRange_dvd_structure hpq_lt hpr_lt m hcard with
    ⟨l, hlm, hdl, hl2r, _, _⟩ | ⟨l, hlqr, hdl, hl2q, _, _⟩
  · refine ⟨(l, l - r), ⟨hdl, Finset.mem_union_left _ hlm, Finset.mem_union_left _ hl2r,
      Or.inl rfl⟩, ?_⟩
    rintro ⟨l', l₂'⟩ ⟨hdl', hl', hl₂', hl₂e'⟩
    exact huniq hdl (Finset.mem_union_left _ hlm) (Finset.mem_union_left _ hl2r) (Or.inl rfl)
      hdl' hl' hl₂' hl₂e'
  · refine ⟨(l, l + r), ⟨hdl, Finset.mem_union_right _ hlqr, Finset.mem_union_right _ hl2q,
      Or.inr rfl⟩, ?_⟩
    rintro ⟨l', l₂'⟩ ⟨hdl', hl', hl₂', hl₂e'⟩
    exact huniq hdl (Finset.mem_union_right _ hlqr) (Finset.mem_union_right _ hl2q) (Or.inr rfl)
      hdl' hl' hl₂' hl₂e'

/-- **Lemma 6** (`main.tex:432-453`, equation `(4.15)`): when $p < q$, $p < r$, $m < pqr$, and
$\mathcal{N}_m$ contains exactly two multiples of $r$ paired as in `(4.14)`, we have
$a_m - a_{m-pq} = \chi(l) - \chi(l_2)$. -/
theorem ieCoeff_sub_pq_of_two_dvd {p q r : ℕ} (hp : 0 < p) (hpq_lt : p < q) (hpr_lt : p < r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p)
    {m l l₂ : ℤ} (hm : m < p * q * r)
    (hcard : ((argRange p (-(q : ℤ)) (-(r : ℤ)) m).filter (fun u ↦ (r : ℤ) ∣ u)).card = 2)
    (hl_dvd : (r : ℤ) ∣ l)
    (hl_mem : l ∈ subRange p m ∪ subRange p (m - q - r))
    (hl₂_mem : l₂ ∈ subRange p (m - r) ∪ subRange p (m - q))
    (hl₂_eq : l₂ = l - r ∨ l₂ = l + r) :
    ieCoeff p q r m - ieCoeff p q r (m - p * q) = chi p q r l - chi p q r l₂ := by
  have hq0 : 0 < q := lt_trans hp hpq_lt
  have hr0 : 0 < r := lt_trans hp hpr_lt
  rw [ieCoeff_sub_pq_eq_sum_dvd hp hq0 hr0 hpq hqr hrp hm]
  have hd_l2 : (r : ℤ) ∣ l₂ := by
    rcases hl₂_eq with rfl | rfl <;> [exact dvd_sub hl_dvd dvd_rfl; exact dvd_add hl_dvd dvd_rfl]
  have filter_eq_sing : ∀ {x u : ℤ}, u ∈ subRange p x → (r : ℤ) ∣ u →
      (subRange p x).filter (fun y ↦ (r : ℤ) ∣ y) = {u} := by
    intro x u hu hdu
    ext y
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hy, hdy⟩
      exact Finset.card_le_one.1 (card_filter_subRange_dvd_le_one hpr_lt x)
        y (Finset.mem_filter.2 ⟨hy, hdy⟩) u (Finset.mem_filter.2 ⟨hu, hdu⟩)
    · rintro rfl
      exact ⟨hu, hdu⟩
  have filter_eq_empty : ∀ {x : ℤ}, (∀ u ∈ subRange p x, ¬ (r : ℤ) ∣ u) →
      (subRange p x).filter (fun y ↦ (r : ℤ) ∣ y) = ∅ := by
    intro x hno
    exact Finset.filter_eq_empty_iff.2 fun y hy ↦ hno y hy
  rcases subRange_dvd_structure hpq_lt hpr_lt m hcard with
    ⟨l₀, hl₀m, hdl₀, hl₀r, hnoq, hnoqr⟩ | ⟨l₀, hl₀qr, hdl₀, hl₀q, hnom, hnor⟩
  · have hl_m : l ∈ subRange p m :=
      (Finset.mem_union.1 hl_mem).resolve_right fun h ↦ hnoqr l h hl_dvd
    have hl₂_r : l₂ ∈ subRange p (m - r) :=
      (Finset.mem_union.1 hl₂_mem).resolve_right fun h ↦ hnoq l₂ h hd_l2
    rw [filter_eq_sing hl_m hl_dvd, filter_eq_empty hnoq, filter_eq_sing hl₂_r hd_l2,
      filter_eq_empty hnoqr]
    simp only [Finset.sum_singleton, Finset.sum_empty]
    ring
  · have hl_qr : l ∈ subRange p (m - q - r) :=
      (Finset.mem_union.1 hl_mem).resolve_left fun h ↦ hnom l h hl_dvd
    have hl₂_q : l₂ ∈ subRange p (m - q) :=
      (Finset.mem_union.1 hl₂_mem).resolve_left fun h ↦ hnor l₂ h hd_l2
    rw [filter_eq_empty hnom, filter_eq_sing hl₂_q hd_l2, filter_eq_empty hnor,
      filter_eq_sing hl_qr hl_dvd]
    simp only [Finset.sum_singleton, Finset.sum_empty]
    ring

/-- **Lemma 6** (`main.tex:432-453`, uniqueness of `(4.16)`): when $p < q$, $p < r$, and
$\mathcal{N}_m$ contains exactly two multiples of $q$, there exists a unique pair $(l', l'_2)$
with $q \mid l'$, $l' \in I_m \cup I_{m-q-r}$, $l'_2 \in I_{m-q} \cup I_{m-r}$, and
$l'_2 = l' \mp q$. -/
theorem existsUnique_pair_dvd_q_of_card_eq_two {p q r : ℕ}
    (hpq_lt : p < q) (hpr_lt : p < r) (m : ℤ)
    (hcard : ((argRange p (-(q : ℤ)) (-(r : ℤ)) m).filter (fun u ↦ (q : ℤ) ∣ u)).card = 2) :
    ∃! pl : ℤ × ℤ, (q : ℤ) ∣ pl.1 ∧
      pl.1 ∈ subRange p m ∪ subRange p (m - q - r) ∧
      pl.2 ∈ subRange p (m - q) ∪ subRange p (m - r) ∧
      (pl.2 = pl.1 - q ∨ pl.2 = pl.1 + q) := by
  rw [argRange_swap_qr] at hcard
  have h := existsUnique_pair_dvd_r_of_card_eq_two hpr_lt hpq_lt m hcard
  simpa only [show m - (r : ℤ) - (q : ℤ) = m - q - r by ring] using h

/-- **Lemma 6** (`main.tex:432-453`, equation `(4.17)`): when $p < q$, $p < r$, $m < pqr$, and
$\mathcal{N}_m$ contains exactly two multiples of $q$ paired as in `(4.16)`, we have
$a_m - a_{m-pr} = \chi(l') - \chi(l'_2)$. -/
theorem ieCoeff_sub_pr_of_two_dvd {p q r : ℕ} (hp : 0 < p) (hpq_lt : p < q) (hpr_lt : p < r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p)
    {m l' l₂' : ℤ} (hm : m < p * q * r)
    (hcard : ((argRange p (-(q : ℤ)) (-(r : ℤ)) m).filter (fun u ↦ (q : ℤ) ∣ u)).card = 2)
    (hl_dvd : (q : ℤ) ∣ l')
    (hl_mem : l' ∈ subRange p m ∪ subRange p (m - q - r))
    (hl₂_mem : l₂' ∈ subRange p (m - q) ∪ subRange p (m - r))
    (hl₂_eq : l₂' = l' - q ∨ l₂' = l' + q) :
    ieCoeff p q r m - ieCoeff p q r (m - p * r) = chi p q r l' - chi p q r l₂' := by
  have hq0 : 0 < q := lt_trans hp hpq_lt
  have hr0 : 0 < r := lt_trans hp hpr_lt
  rw [ieCoeff_swap_right p q r m, ieCoeff_swap_right p q r (m - p * r),
    chi_swap_right hp hq0 hr0 hpq hqr hrp l', chi_swap_right hp hq0 hr0 hpq hqr hrp l₂']
  rw [argRange_swap_qr] at hcard
  have hm' : m < p * r * q := by
    simpa [mul_right_comm] using hm
  have hl' : l' ∈ subRange p m ∪ subRange p (m - r - q) := by
    simpa [show m - (r : ℤ) - (q : ℤ) = m - q - r by ring] using hl_mem
  exact ieCoeff_sub_pq_of_two_dvd hp hpr_lt hpq_lt hrp.symm hqr.symm hpq.symm hm' hcard hl_dvd hl'
    hl₂_mem hl₂_eq

end Lemma6

end Papers.arxiv_2602_07727
