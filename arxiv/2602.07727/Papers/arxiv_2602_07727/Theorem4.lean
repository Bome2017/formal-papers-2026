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

public import Papers.arxiv_2602_07727.KaplanShift

import Mathlib.Tactic.Zify

/-!
# Kaplan Sign Reversal and Flatness (Lemma 4 `(4.12)` and Theorem 4)

This module proves the repaired sign-reversal identity **Lemma 4** `(4.12)` and **Theorem 4** of
Bachman (`arXiv:2602.07727`, Sections 2 and 4).

## Main declarations

- `coeffSet_inclusionExclusionTernary_neg_modEq`: **Lemma 4** `(4.12)` (`main.tex:411-415`),
  showing $\mathcal{A}_{\{p,q,r'\}} = -\mathcal{A}_{\{p,q,r\}}$ when $r' \equiv -r \pmod{pq}$ and
  both $r, r' > \max(p, q)$, along with `coeffMax_inclusionExclusionTernary_neg_modEq`,
  `coeffMin_inclusionExclusionTernary_neg_modEq`, and
  `coeffHeight_inclusionExclusionTernary_neg_modEq`.
- `coeffHeight_eq_one_of_modEq_pm_one`, `cyclotomicHeight_eq_one_of_modEq_pm_one`:
  **Theorem 4** (`main.tex:216-218`), showing $A(p, q, r) = 1$ whenever
  $r \equiv \pm 1 \pmod{pq}$ for pairwise coprime $p, q, r \ge 3$ (and $A(pqr) = 1$ for distinct
  odd primes $p, q, r$).

## Source correspondence

- `main.tex` (`arXiv:2602.07727`):
  - Section 2 (`main.tex:216-218`): Theorem 4.
  - Section 4 (`main.tex:411-417`): Lemma 4, equation `(4.12)`.

## Formalization Notes

In Lemma 4 `(4.12)` (`main.tex:411-414`), the paper omits the lower bound $r > \max(p, q)$ on $r$
while imposing $r' > p, q$; this is repaired here by requiring `max p q < r` and `max p q < r'`
(see `README.md#formalization-notes` and `Errata.lean` for the counterexample
`(p, q, r, r') = (3, 11, 4, 29)`).
-/

public section

namespace Papers.arxiv_2602_07727

open Polynomial

private theorem coprime_add_mul_right_aux {a b c : ℕ} (hab : a.Coprime b) :
    a.Coprime (b + c * a) := by
  refine Nat.coprime_of_dvd' fun d hd hda hdb ↦ ?_
  have h1 : d ∣ c * a := dvd_mul_of_dvd_right hda c
  have h2 : d ∣ b := (Nat.dvd_add_iff_left h1).2 hdb
  exact hab.coprime_dvd_left hda |>.coprime_dvd_right h2
    |> fun hc ↦ absurd (hc.eq_one_of_dvd dvd_rfl) hd.ne_one

section Lemma4Neg

private theorem coeffSet_neg_sub_subset {p q r r' : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hr : 2 ≤ r) (hr' : 2 ≤ r')
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p)
    (hqr' : q.Coprime r') (hr'p : r'.Coprime p)
    (hpq_r : p * q < r) (hmod : (r' : ℤ) ≡ -(r : ℤ) [ZMOD (p * q : ℕ)]) :
    (inclusionExclusionTernary p q r' ℤ).coeffSet ⊆
      (inclusionExclusionTernary p q r ℤ).coeffSet.image (-·) := by
  have hpq_pos : 0 < p * q := Nat.mul_pos (by omega) (by omega)
  intro c hc
  rw [Finset.mem_image]
  by_cases hc0 : c = 0
  · refine ⟨0, ?_, by simp [hc0]⟩
    have hmin := coeffMin_inclusionExclusionTernary_le_neg_one hp hq hr hpq hqr hrp
    have hmax : 1 ≤ (inclusionExclusionTernary p q r ℤ).coeffMax := by
      have hmem := (ieCoeff_mem_coeffSet_iff (by omega) (by omega) (by omega) hpq hqr hrp).2
        ⟨0, le_rfl, Int.natCast_nonneg _, ieCoeff_zero p q r⟩
      exact le_coeffMax_of_mem hmem
    exact (mem_coeffSet_iff_coeffMin_le_le_coeffMax hp hq hr hpq hqr hrp 0).2
      ⟨by omega, by omega⟩
  · obtain ⟨m', hm'0, hm'_le, hm'_eq⟩ :=
      (ieCoeff_mem_coeffSet_iff (by omega) (by omega) (by omega) hpq hqr' hr'p).1 hc
    let m₀ := m'.toNat
    have hm₀_eq : (m₀ : ℤ) = m' := Int.toNat_of_nonneg hm'0
    let K := m₀ / r'
    have hm₀_lt : m₀ < (p - 1) * (q - 1) * r' := by
      have hdeg : phiTriple p q r' < (p - 1) * (q - 1) * r' := by
        rw [phiTriple_def]
        exact Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (by omega) Nat.zero_lt_one)
          (Nat.mul_pos (by omega) (by omega))
      omega
    have hK_lt : K < (p - 1) * (q - 1) :=
      Nat.div_lt_of_lt_mul (by nlinarith only [hm₀_lt])
    let L := (p - 1) * (q - 1) - 1 - K
    let j : ℕ := (((m₀ : ℤ) + ((K : ℤ) + 1) * r) % (p * q)).toNat
    have hj_nn : 0 ≤ ((m₀ : ℤ) + ((K : ℤ) + 1) * r) % (p * q) :=
      Int.emod_nonneg _ (by positivity)
    have hj_eq : (j : ℤ) = ((m₀ : ℤ) + ((K : ℤ) + 1) * r) % (p * q) :=
      Int.toNat_of_nonneg hj_nn
    have hj_lt_pq : j < p * q := by
      have h1 : ((m₀ : ℤ) + ((K : ℤ) + 1) * r) % (p * q) < (p : ℤ) * q :=
        Int.emod_lt_of_pos _ (by positivity)
      rw [← Int.ofNat_lt, hj_eq]
      exact_mod_cast h1
    have hj_lt_r : j < r := lt_trans hj_lt_pq hpq_r
    let m : ℕ := L * r + j
    have hm_neg : ieCoeff p q r (m : ℤ) = -c := by
      rw [← hm'_eq, ← hm₀_eq, ieCoeff_eq_sum_binIE hp hq hr hpq hqr hrp m,
        ieCoeff_eq_sum_binIE hp hq hr' hpq hqr' hr'p m₀]
      let N := (p - 1) * (q - 1)
      have hKL : L + 1 + K = N := by dsimp only [L, N]; omega
      have hfull := sum_binIE_kerPoly_eq_zero hp hq hr hpq hqr hrp (m : ℤ)
      have hmod_nat_eq : ∀ {a : ℕ},
          (a % (p * q)) = (((a : ℤ) % ((p : ℤ) * q)).toNat) := by
        intro a
        rw [show ((p : ℤ) * q) = ((p * q : ℕ) : ℤ) by push_cast; rfl,
          ← Int.natCast_emod, Int.toNat_natCast]
      have hsplit :
          (∑ k ∈ Finset.range (N + 1),
            if k * r ≤ m then
              (binIE p q).coeff k * (kerPoly p q).coeff ((m - k * r) % (p * q))
            else 0) +
          (∑ k ∈ Finset.range (N + 1),
            if L < k then
              (binIE p q).coeff k *
                (kerPoly p q).coeff ((((m : ℤ) - k * r) % (p * q)).toNat)
            else 0) = 0 := by
        rw [← Finset.sum_add_distrib]
        have hterm : ∀ k ∈ Finset.range (N + 1),
            (if k * r ≤ m then
              (binIE p q).coeff k * (kerPoly p q).coeff ((m - k * r) % (p * q))
            else 0) +
            (if L < k then
              (binIE p q).coeff k *
                (kerPoly p q).coeff ((((m : ℤ) - k * r) % (p * q)).toNat)
            else 0) =
            (binIE p q).coeff k *
              (kerPoly p q).coeff ((((m : ℤ) - k * r) % (p * q)).toNat) := by
          intro k _
          have hk_iff : k * r ≤ m ↔ k ≤ L := by
            constructor
            · intro h
              have hdiv := Nat.div_le_div_right (c := r) h
              rw [Nat.mul_div_cancel _ (by omega : 0 < r)] at hdiv
              have hm_div : m / r = L := by
                dsimp only [m]
                rw [Nat.mul_comm L r, Nat.mul_add_div (by omega : 0 < r),
                  Nat.div_eq_of_lt hj_lt_r, add_zero]
              omega
            · intro h
              exact le_trans (Nat.mul_le_mul_right r h) (Nat.le_add_right _ _)
          by_cases hkl : k ≤ L
          · rw [ite_eq_left (hk_iff.2 hkl), ite_eq_right (by omega : ¬ L < k), add_zero]
            congr 2
            rw [hmod_nat_eq, Nat.cast_sub (hk_iff.2 hkl), Nat.cast_mul]
          · rw [ite_eq_right (mt hk_iff.1 hkl), ite_eq_left (by omega : L < k), zero_add]
        rw [Finset.sum_congr rfl hterm]
        exact hfull
      have hlhs_eq :
          (∑ k ∈ Finset.range (N + 1),
            if k * r ≤ m then
              (binIE p q).coeff k * (kerPoly p q).coeff ((m - k * r) % (p * q))
            else 0) =
          -(∑ k ∈ Finset.range (N + 1),
            if L < k then
              (binIE p q).coeff k *
                (kerPoly p q).coeff ((((m : ℤ) - k * r) % (p * q)).toNat)
            else 0) := eq_neg_of_add_eq_zero_left hsplit
      rw [hlhs_eq]
      congr 1
      refine Finset.sum_nbij' (fun k ↦ N - k) (fun i ↦ N - i)
        (fun k hk ↦ ?_) (fun i hi ↦ ?_) (fun k hk ↦ ?_) (fun i hi ↦ ?_) (fun k hk ↦ ?_)
      · rw [Finset.mem_range] at hk ⊢; omega
      · rw [Finset.mem_range] at hi ⊢; omega
      · rw [Finset.mem_range] at hk; omega
      · rw [Finset.mem_range] at hi; omega
      · rw [Finset.mem_range] at hk
        have hk_iff : L < k ↔ (N - k) * r' ≤ m₀ := by
          have h1 : L < k ↔ N - k ≤ K := by omega
          rw [h1]
          constructor
          · intro hle
            have hdm := Nat.div_add_mod m₀ r'
            rw [Nat.mul_comm r' (m₀ / r')] at hdm
            have hmul : (N - k) * r' ≤ K * r' := Nat.mul_le_mul_right r' hle
            dsimp only [K] at hmul
            omega
          · intro hle
            have hdiv := Nat.div_le_div_right (c := r') hle
            rwa [Nat.mul_div_cancel _ (by omega : 0 < r')] at hdiv
        by_cases hLk : L < k
        · rw [ite_eq_left hLk, ite_eq_left (hk_iff.1 hLk)]
          have hrev : (binIE p q).coeff k = (binIE p q).coeff (N - k) := by
            have := binIE_coeff_rev (p := p) (q := q) (k := N - k) (by omega) (by omega) hpq
              (by omega)
            have hsub : N - (N - k) = k := by omega
            dsimp only [N] at this hsub ⊢
            rwa [hsub] at this
          rw [hrev]
          congr 2
          let i := N - k
          have hi_le : i * r' ≤ m₀ := hk_iff.1 hLk
          have hk_eq : k = N - i := by dsimp only [i]; omega
          have hmod_arg : ((m : ℤ) - (k : ℤ) * r) ≡
              ((m₀ - i * r' : ℕ) : ℤ) [ZMOD (p * q : ℕ)] := by
            have hj_mod : (j : ℤ) ≡ (m₀ : ℤ) + ((K : ℤ) + 1) * r [ZMOD (p * q : ℕ)] := by
              rw [hj_eq]
              simpa [Nat.cast_mul] using
                (Int.mod_modEq ((m₀ : ℤ) + ((K : ℤ) + 1) * r) ((p * q : ℕ) : ℤ))
            have hir_mod : -(i : ℤ) * r' ≡ (i : ℤ) * r [ZMOD (p * q : ℕ)] := by
              have hm := hmod.mul_left (-(i : ℤ))
              simpa using hm
            have hlin1 : (m : ℤ) - (k : ℤ) * r =
                ((L : ℤ) - k + K + 1) * r + ((j : ℤ) - ((K : ℤ) + 1) * r) := by
              dsimp only [m]
              push_cast
              ring
            have hKL_z : (L : ℤ) - k + K + 1 = i := by
              dsimp only [i]
              omega
            rw [hlin1, hKL_z, Nat.cast_sub hi_le, Nat.cast_mul]
            have hstep1 : (i : ℤ) * r + ((j : ℤ) - ((K : ℤ) + 1) * r) ≡
                -(i : ℤ) * r' + (m₀ : ℤ) [ZMOD (p * q : ℕ)] := by
              have hsub_j : (j : ℤ) - ((K : ℤ) + 1) * r ≡ (m₀ : ℤ) [ZMOD (p * q : ℕ)] := by
                have := hj_mod.sub_right (((K : ℤ) + 1) * r)
                simpa using this
              exact hir_mod.symm.add hsub_j
            simpa [sub_eq_add_neg, add_comm] using hstep1
          have hmod_eq : ((m : ℤ) - (k : ℤ) * r) % ((p * q : ℕ) : ℤ) =
              ((m₀ - i * r' : ℕ) : ℤ) % ((p * q : ℕ) : ℤ) := hmod_arg
          rw [hmod_nat_eq (a := m₀ - i * r')]
          simpa [Nat.cast_mul] using congrArg Int.toNat hmod_eq
        · rw [ite_eq_right hLk, ite_eq_right (mt hk_iff.2 hLk)]
    refine ⟨-c, ?_, by simp⟩
    have hm_ne0 : ieCoeff p q r (m : ℤ) ≠ 0 := by rw [hm_neg]; exact neg_ne_zero.2 hc0
    have hm_le : (m : ℤ) ≤ phiTriple p q r := by
      by_contra hlt
      rw [ieCoeff_eq_zero_of_phiTriple_lt (by omega) (by omega) (by omega) hpq hqr hrp
        (not_le.1 hlt)] at hm_ne0
      exact hm_ne0 rfl
    exact (ieCoeff_mem_coeffSet_iff (by omega) (by omega) (by omega) hpq hqr hrp).2
      ⟨m, Int.natCast_nonneg m, hm_le, hm_neg⟩

/-- **Lemma 4** (`main.tex:411-415`, repaired equation `(4.12)`): for pairwise coprime
$p, q, r \ge 2$ and $r' \ge 2$ with $r > \max(p, q)$, $r' > \max(p, q)$, and
$r' \equiv -r \pmod{pq}$, we have $\mathcal{A}_{\{p,q,r'\}} = -\mathcal{A}_{\{p,q,r\}}$. -/
theorem coeffSet_inclusionExclusionTernary_neg_modEq {p q r r' : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r) (hr' : 2 ≤ r')
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p)
    (hmax : max p q < r) (hmax' : max p q < r')
    (hmod : (r' : ℤ) ≡ -(r : ℤ) [ZMOD (p * q : ℕ)]) :
    (inclusionExclusionTernary p q r' ℤ).coeffSet =
      (inclusionExclusionTernary p q r ℤ).coeffSet.image (-·) := by
  have hqr' : q.Coprime r' := by
    obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.1 hmod.symm
    have heq : (r' : ℤ) = -(r : ℤ) + ((p * q : ℕ) : ℤ) * t := by linarith only [ht]
    refine Nat.coprime_of_dvd' fun d hd hdq hdr' ↦ ?_
    have hdr_z : (d : ℤ) ∣ r := by
      have h1 : (d : ℤ) ∣ r' := Int.natCast_dvd_natCast.2 hdr'
      have h2 : (d : ℤ) ∣ ((p * q : ℕ) : ℤ) * t :=
        dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.2 (dvd_mul_of_dvd_right hdq p)) t
      have h3 : (d : ℤ) ∣ -(r : ℤ) := by
        have := dvd_sub h1 h2
        rwa [show (r' : ℤ) - ((p * q : ℕ) : ℤ) * t = -(r : ℤ) by linarith only [heq]] at this
      exact dvd_neg.1 h3
    exact hqr.coprime_dvd_left hdq |>.coprime_dvd_right (Int.natCast_dvd_natCast.1 hdr_z)
      |> fun hc ↦ absurd (hc.eq_one_of_dvd dvd_rfl) hd.ne_one
  have hr'p : r'.Coprime p := by
    obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.1 hmod.symm
    have heq : (r' : ℤ) = -(r : ℤ) + ((p * q : ℕ) : ℤ) * t := by linarith only [ht]
    refine Nat.coprime_of_dvd' fun d hd hdr' hdp ↦ ?_
    have hdr_z : (d : ℤ) ∣ r := by
      have h1 : (d : ℤ) ∣ r' := Int.natCast_dvd_natCast.2 hdr'
      have h2 : (d : ℤ) ∣ ((p * q : ℕ) : ℤ) * t :=
        dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.2 (dvd_mul_of_dvd_left hdp q)) t
      have h3 : (d : ℤ) ∣ -(r : ℤ) := by
        have := dvd_sub h1 h2
        rwa [show (r' : ℤ) - ((p * q : ℕ) : ℤ) * t = -(r : ℤ) by linarith only [heq]] at this
      exact dvd_neg.1 h3
    exact hrp.coprime_dvd_left (Int.natCast_dvd_natCast.1 hdr_z) |>.coprime_dvd_right hdp
      |> fun hc ↦ absurd (hc.eq_one_of_dvd dvd_rfl) hd.ne_one
  let R₁ := r + p * q
  let R₁' := r' + p * q
  have hR₁_set : (inclusionExclusionTernary p q R₁ ℤ).coeffSet =
      (inclusionExclusionTernary p q r ℤ).coeffSet :=
    coeffSet_inclusionExclusionTernary_add_mul hp hq hr hpq hqr hrp hmax
  have hR₁'_set : (inclusionExclusionTernary p q R₁' ℤ).coeffSet =
      (inclusionExclusionTernary p q r' ℤ).coeffSet :=
    coeffSet_inclusionExclusionTernary_add_mul hp hq hr' hpq hqr' hr'p hmax'
  have hqR₁ : q.Coprime R₁ := coprime_add_mul_right_aux hqr
  have hR₁p : R₁.Coprime p := by
    rw [show R₁ = r + q * p by dsimp only [R₁]; ring]
    exact (coprime_add_mul_right_aux hrp.symm).symm
  have hqR₁' : q.Coprime R₁' := coprime_add_mul_right_aux hqr'
  have hR₁'p : R₁'.Coprime p := by
    rw [show R₁' = r' + q * p by dsimp only [R₁']; ring]
    exact (coprime_add_mul_right_aux hr'p.symm).symm
  have hmod1 : (R₁' : ℤ) ≡ -(R₁ : ℤ) [ZMOD (p * q : ℕ)] := by
    obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.1 hmod
    rw [Int.modEq_iff_dvd]
    refine ⟨t - 2, ?_⟩
    dsimp only [R₁, R₁']
    push_cast at ht ⊢
    linarith only [ht]
  have hmod2 : (R₁ : ℤ) ≡ -(R₁' : ℤ) [ZMOD (p * q : ℕ)] := by
    simpa using hmod1.neg.symm
  have hsub1 := coeffSet_neg_sub_subset hp hq (by dsimp only [R₁]; omega)
    (by dsimp only [R₁']; omega) hpq hqR₁ hR₁p hqR₁' hR₁'p (by dsimp only [R₁]; omega) hmod1
  have hsub2 := coeffSet_neg_sub_subset hp hq (by dsimp only [R₁']; omega)
    (by dsimp only [R₁]; omega) hpq hqR₁' hR₁'p hqR₁ hR₁p (by dsimp only [R₁']; omega) hmod2
  rw [hR₁_set, hR₁'_set] at hsub1 hsub2
  apply Finset.Subset.antisymm hsub1
  intro c hc
  rw [Finset.mem_image] at hc
  rcases hc with ⟨d, hd, rfl⟩
  have hd' := hsub2 hd
  rw [Finset.mem_image] at hd'
  rcases hd' with ⟨e, he, heq⟩
  have hce : -d = e := by omega
  rwa [hce]

/-- Under pairwise coprime $p, q, r \ge 2$, $r' \ge 2$ with $r, r' > \max(p, q)$ and
$r' \equiv -r \pmod{pq}$, `coeffMax` negates `coeffMin`:
$A^+(p, q, r') = -A^-(p, q, r)$. -/
theorem coeffMax_inclusionExclusionTernary_neg_modEq {p q r r' : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r) (hr' : 2 ≤ r')
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p)
    (hmax : max p q < r) (hmax' : max p q < r')
    (hmod : (r' : ℤ) ≡ -(r : ℤ) [ZMOD (p * q : ℕ)]) :
    (inclusionExclusionTernary p q r' ℤ).coeffMax =
      -(inclusionExclusionTernary p q r ℤ).coeffMin := by
  have hset := coeffSet_inclusionExclusionTernary_neg_modEq hp hq hr hr' hpq hqr hrp
    hmax hmax' hmod
  rw [← coeffMax_neg]
  simp only [coeffMax_def, coeffSet_neg, hset]

/-- Under pairwise coprime $p, q, r \ge 2$, $r' \ge 2$ with $r, r' > \max(p, q)$ and
$r' \equiv -r \pmod{pq}$, `coeffMin` negates `coeffMax`:
$A^-(p, q, r') = -A^+(p, q, r)$. -/
theorem coeffMin_inclusionExclusionTernary_neg_modEq {p q r r' : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r) (hr' : 2 ≤ r')
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p)
    (hmax : max p q < r) (hmax' : max p q < r')
    (hmod : (r' : ℤ) ≡ -(r : ℤ) [ZMOD (p * q : ℕ)]) :
    (inclusionExclusionTernary p q r' ℤ).coeffMin =
      -(inclusionExclusionTernary p q r ℤ).coeffMax := by
  have hset := coeffSet_inclusionExclusionTernary_neg_modEq hp hq hr hr' hpq hqr hrp
    hmax hmax' hmod
  rw [← coeffMin_neg]
  simp only [coeffMin_def, coeffSet_neg, hset]

/-- Under pairwise coprime $p, q, r \ge 2$, $r' \ge 2$ with $r, r' > \max(p, q)$ and
$r' \equiv -r \pmod{pq}$, the heights agree: $A(p, q, r') = A(p, q, r)$. -/
theorem coeffHeight_inclusionExclusionTernary_neg_modEq {p q r r' : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r) (hr' : 2 ≤ r')
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p)
    (hmax : max p q < r) (hmax' : max p q < r')
    (hmod : (r' : ℤ) ≡ -(r : ℤ) [ZMOD (p * q : ℕ)]) :
    (inclusionExclusionTernary p q r' ℤ).coeffHeight =
      (inclusionExclusionTernary p q r ℤ).coeffHeight := by
  apply Int.ofNat.inj
  change ((inclusionExclusionTernary p q r' ℤ).coeffHeight : ℤ) =
    ((inclusionExclusionTernary p q r ℤ).coeffHeight : ℤ)
  rw [coeffHeight_eq_max_coeffMax_neg_coeffMin, coeffHeight_eq_max_coeffMax_neg_coeffMin,
    coeffMax_inclusionExclusionTernary_neg_modEq hp hq hr hr' hpq hqr hrp hmax hmax' hmod,
    coeffMin_inclusionExclusionTernary_neg_modEq hp hq hr hr' hpq hqr hrp hmax hmax' hmod,
    neg_neg, max_comm]

end Lemma4Neg

section Theorem4

private noncomputable def sTrunc (p q K : ℕ) (n : ℤ) : ℤ :=
  if n ≤ K then sInd p q n else 0

private noncomputable def hTrunc (p q K : ℕ) (n : ℤ) : ℤ :=
  sTrunc p q K n - sTrunc p q K (n - p) - sTrunc p q K (n - q) + sTrunc p q K (n - p - q)

private theorem sTrunc_zero_or_one (p q K : ℕ) (n : ℤ) :
    sTrunc p q K n = 0 ∨ sTrunc p q K n = 1 := by
  unfold sTrunc
  split_ifs with h
  · exact sInd_zero_or_one p q n
  · left; rfl

private theorem sTrunc_of_neg (p q K : ℕ) {n : ℤ} (hn : n < 0) :
    sTrunc p q K n = 0 := by
  unfold sTrunc
  rw [ite_eq_left (by omega : n ≤ K)]
  exact sInd_of_neg p q hn

private theorem kerMod_diff {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : p.Coprime q) (t : ℤ) :
    (kerPoly p q).coeff ((t % (p * q)).toNat) -
      (kerPoly p q).coeff (((t - 1) % (p * q)).toNat) =
    (if (p * q : ℤ) ∣ t then 1 else 0) -
      (if (p * q : ℤ) ∣ t - p then 1 else 0) -
      (if (p * q : ℤ) ∣ t - q then 1 else 0) +
      (if (p * q : ℤ) ∣ t - p - q then 1 else 0) := by
  have hp_ne_q : p ≠ q := by
    intro h; subst h; simp at hpq; omega
  have hpq_gt_sum : p + q < p * q := by
    rcases lt_or_gt_of_ne hp_ne_q with hlt | hgt
    · nlinarith only [hp, hlt]
    · nlinarith only [hq, hgt]
  have hpq_pos_z : (0 : ℤ) < (p : ℤ) * q := by positivity
  let a := (t % ((p * q : ℕ) : ℤ)).toNat
  have ha_nn : 0 ≤ t % ((p * q : ℕ) : ℤ) := Int.emod_nonneg _ (by positivity)
  have ha_eq : (a : ℤ) = t % ((p * q : ℕ) : ℤ) := Int.toNat_of_nonneg ha_nn
  have ha_lt : a < p * q := by
    rw [← Int.ofNat_lt, ha_eq]
    exact_mod_cast Int.emod_lt_of_pos t (by positivity)
  have hb_eq_aux : (((t - 1) % ((p * q : ℕ) : ℤ)).toNat) =
      if a = 0 then p * q - 1 else a - 1 := by
    split_ifs with ha0
    · have ht_dvd : ((p * q : ℕ) : ℤ) ∣ t := by
        rw [Int.dvd_iff_emod_eq_zero, ← ha_eq, ha0, Nat.cast_zero]
      obtain ⟨u, rfl⟩ := ht_dvd
      have h1 : (((p * q : ℕ) : ℤ) * u - 1) =
          (((p * q : ℕ) : ℤ) - 1) + ((p * q : ℕ) : ℤ) * (u - 1) := by ring
      rw [h1, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (by omega) (by omega)]
      have : ((p * q - 1 : ℕ) : ℤ) = ((p * q : ℕ) : ℤ) - 1 := by omega
      rw [← this, Int.toNat_natCast]
    · have ha_pos : 1 ≤ a := by omega
      have h1 : t - 1 ≡ ((a - 1 : ℕ) : ℤ) [ZMOD ((p * q : ℕ) : ℤ)] := by
        have hmod : t ≡ (a : ℤ) [ZMOD ((p * q : ℕ) : ℤ)] := by
          rw [ha_eq]; exact (Int.mod_modEq t _).symm
        rw [Nat.cast_sub ha_pos, Nat.cast_one]
        exact hmod.sub_right 1
      have h2 : (t - 1) % ((p * q : ℕ) : ℤ) = ((a - 1 : ℕ) : ℤ) := by
        have hmod_eq : (t - 1) % ((p * q : ℕ) : ℤ) =
            ((a - 1 : ℕ) : ℤ) % ((p * q : ℕ) : ℤ) := h1
        rw [hmod_eq, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)]
      rw [h2, Int.toNat_natCast]
  have hdvd_iff : ∀ c : ℕ, c < p * q → (((p : ℤ) * q ∣ t - c) ↔ a = c) := by
    intro c hc
    have hmod_t : (t - c) % ((p * q : ℕ) : ℤ) = ((a : ℤ) - c) % ((p * q : ℕ) : ℤ) := by
      have hm : t ≡ (a : ℤ) [ZMOD ((p * q : ℕ) : ℤ)] := by
        rw [ha_eq]; exact (Int.mod_modEq t _).symm
      exact hm.sub_right (c : ℤ)
    rw [show ((p : ℤ) * q) = ((p * q : ℕ) : ℤ) by push_cast; rfl,
      Int.dvd_iff_emod_eq_zero, hmod_t]
    constructor
    · intro h0
      obtain ⟨k, hk⟩ := Int.dvd_iff_emod_eq_zero.2 h0
      have hk0 : k = 0 := by
        have hlt1 : (a : ℤ) - c < (p * q : ℕ) := by omega
        have hgt1 : -((p * q : ℕ) : ℤ) < (a : ℤ) - c := by omega
        nlinarith only [hk, hlt1, hgt1]
      rw [hk0, mul_zero] at hk
      omega
    · rintro rfl
      simp
  have hd0 := hdvd_iff 0 (by omega)
  have hdp := hdvd_iff p (by omega)
  have hdq := hdvd_iff q (by omega)
  have hdpq := hdvd_iff (p + q) hpq_gt_sum
  simp only [Nat.cast_zero, sub_zero, Nat.cast_add, ← sub_sub] at hd0 hdp hdq hdpq
  change (kerPoly p q).coeff a -
      (kerPoly p q).coeff (((t - 1) % ((p * q : ℕ) : ℤ)).toNat) = _
  simp only [hb_eq_aux, hd0, hdp, hdq, hdpq]
  by_cases ha0 : a = 0
  · simp only [ha0, ↓reduceIte]
    rw [kerPoly_coeff, kerPoly_coeff]
    have h1 : 0 < p := by omega
    have h3 : ¬ (p * q - 1 < p) := by omega
    have h4 : ¬ (q ≤ p * q - 1 ∧ p * q - 1 < p + q) := by omega
    simp [h1, h3, h4, show q ≠ 0 by omega, show (0 : ℕ) ≠ p by omega, show (0 : ℕ) ≠ q by omega,
      show (0 : ℕ) ≠ p + q by omega]
  · rw [ite_eq_right ha0]
    have hmul := congrArg (fun f : ℤ[X] ↦ f.coeff a) (kerPoly_mul_one_sub_X p q)
    have ha_eq_succ : a = (a - 1) + 1 := by omega
    have hlhs : (kerPoly p q * (1 - X)).coeff a =
        (kerPoly p q).coeff a - (kerPoly p q).coeff (a - 1) := by
      rw [mul_sub, mul_one, coeff_sub]
      conv_lhs => arg 2; rw [ha_eq_succ, coeff_mul_X]
    have hrhs : (((1 - X ^ p) * (1 - X ^ q) : ℤ[X]).coeff a) =
        (if a = 0 then 1 else 0) - (if a = p then 1 else 0) -
        (if a = q then 1 else 0) + (if a = p + q then 1 else 0) := by
      have hexp : ((1 - X ^ p) * (1 - X ^ q) : ℤ[X]) =
          1 - X ^ p - X ^ q + X ^ (p + q) := by
        rw [pow_add]; ring
      rw [hexp, coeff_add, coeff_sub, coeff_sub, coeff_one, coeff_X_pow, coeff_X_pow, coeff_X_pow]
    linarith only [hmul, hlhs, hrhs]

private theorem partial_conv_eq {p q K M₀ : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : p.Coprime q)
    (hK : K < (p - 1) * (q - 1)) (hM₀ : M₀ < p * q) :
    (∑ k ∈ Finset.range (K + 1),
      (binIE p q).coeff k *
        (kerPoly p q).coeff ((((M₀ : ℤ) - k) % (p * q)).toNat)) =
    sInd p q K * (kerPoly p q).coeff ((((M₀ : ℤ) - K - 1) % (p * q)).toNat) +
      hTrunc p q K M₀ := by
  have hpq_prod_lt : (p - 1) * (q - 1) < p * q := by
    zify [show 1 ≤ p by omega, show 1 ≤ q by omega]
    nlinarith only [hp, hq]
  let g : ℤ → ℤ := fun t ↦ (kerPoly p q).coeff ((t % (p * q)).toNat)
  have hterm : ∀ k ∈ Finset.range (K + 1),
      (binIE p q).coeff k * g ((M₀ : ℤ) - k) =
        (sInd p q k * g ((M₀ : ℤ) - k) -
          sInd p q ((k : ℤ) - 1) * g ((M₀ : ℤ) - ((k : ℤ) - 1))) +
        sInd p q ((k : ℤ) - 1) *
          (g ((M₀ : ℤ) - ((k : ℤ) - 1)) - g ((M₀ : ℤ) - k)) := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [binIE_coeff_eq_sInd_sub (by omega) (by omega) hpq (by omega)]
    ring
  change (∑ k ∈ Finset.range (K + 1), (binIE p q).coeff k * g ((M₀ : ℤ) - k)) =
    sInd p q K * g ((M₀ : ℤ) - K - 1) + hTrunc p q K M₀
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have htele :
      (∑ k ∈ Finset.range (K + 1),
        (sInd p q k * g ((M₀ : ℤ) - k) -
          sInd p q ((k : ℤ) - 1) * g ((M₀ : ℤ) - ((k : ℤ) - 1)))) =
      sInd p q K * g ((M₀ : ℤ) - K) := by
    let F : ℕ → ℤ := fun k ↦ sInd p q ((k : ℤ) - 1) * g ((M₀ : ℤ) - ((k : ℤ) - 1))
    have hF : ∀ k : ℕ,
        sInd p q k * g ((M₀ : ℤ) - k) -
          sInd p q ((k : ℤ) - 1) * g ((M₀ : ℤ) - ((k : ℤ) - 1)) =
        F (k + 1) - F k := by
      intro k
      dsimp only [F]
      push_cast
      ring_nf
    simp_rw [hF]
    rw [Finset.sum_range_sub]
    dsimp only [F]
    rw [show ((0 : ℕ) : ℤ) - 1 = -1 by ring, sInd_of_neg p q (by omega : (-1 : ℤ) < 0),
      zero_mul, sub_zero]
    push_cast
    ring_nf
  rw [htele]
  have hshift_sum :
      sInd p q K * g ((M₀ : ℤ) - K) +
        (∑ k ∈ Finset.range (K + 1),
          sInd p q ((k : ℤ) - 1) *
            (g ((M₀ : ℤ) - ((k : ℤ) - 1)) - g ((M₀ : ℤ) - k))) =
      sInd p q K * g ((M₀ : ℤ) - K - 1) +
        ∑ j ∈ Finset.range (K + 1),
          sInd p q j * (g ((M₀ : ℤ) - j) - g ((M₀ : ℤ) - j - 1)) := by
    rw [Finset.sum_range_succ']
    rw [show ((0 : ℕ) : ℤ) - 1 = -1 by ring, sInd_of_neg p q (by omega : (-1 : ℤ) < 0),
      zero_mul, add_zero]
    have hinner :
        (∑ j ∈ Finset.range K,
          sInd p q (((j + 1 : ℕ) : ℤ) - 1) *
            (g ((M₀ : ℤ) - (((j + 1 : ℕ) : ℤ) - 1)) - g ((M₀ : ℤ) - (j + 1 : ℕ)))) =
        ∑ j ∈ Finset.range K,
          sInd p q j * (g ((M₀ : ℤ) - j) - g ((M₀ : ℤ) - j - 1)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      push_cast
      ring_nf
    rw [hinner, Finset.sum_range_succ]
    ring
  rw [hshift_sum]
  congr 1
  have hdiff_j : ∀ j ∈ Finset.range (K + 1),
      sInd p q j * (g ((M₀ : ℤ) - j) - g ((M₀ : ℤ) - j - 1)) =
        sInd p q j * ((if (p * q : ℤ) ∣ (M₀ : ℤ) - j then 1 else 0) -
          (if (p * q : ℤ) ∣ (M₀ : ℤ) - j - p then 1 else 0) -
          (if (p * q : ℤ) ∣ (M₀ : ℤ) - j - q then 1 else 0) +
          (if (p * q : ℤ) ∣ (M₀ : ℤ) - j - p - q then 1 else 0)) := by
    intro j _
    congr 1
    exact kerMod_diff hp hq hpq ((M₀ : ℤ) - j)
  rw [Finset.sum_congr rfl hdiff_j]
  have heval_dvd : ∀ c : ℤ, -((p : ℤ) + q) ≤ c → c < (p : ℤ) * q →
      (∑ j ∈ Finset.range (K + 1),
        sInd p q j * (if (p : ℤ) * q ∣ c - j then 1 else 0)) =
      sTrunc p q K c := by
    intro c hc_lo hc_hi
    have hK_le_frob : (K : ℤ) ≤ (p : ℤ) * q - p - q := by
      have h1 : K + 1 ≤ (p - 1) * (q - 1) := hK
      have h2 : (((p - 1) * (q - 1) : ℕ) : ℤ) = (p : ℤ) * q - p - q + 1 := by
        zify [show 1 ≤ p by omega, show 1 ≤ q by omega]
        ring
      have h3 : (K : ℤ) + 1 ≤ ((p - 1) * (q - 1) : ℕ) := by exact_mod_cast h1
      linarith only [h2, h3]
    by_cases hc_in : 0 ≤ c ∧ c ≤ K
    · obtain ⟨hc0, hcK⟩ := hc_in
      let j₀ := c.toNat
      have hj₀_eq : (j₀ : ℤ) = c := Int.toNat_of_nonneg hc0
      have hj₀_mem : j₀ ∈ Finset.range (K + 1) := Finset.mem_range.2 (by omega)
      rw [Finset.sum_eq_single j₀]
      · rw [hj₀_eq, sub_self, ite_eq_left (dvd_zero _), mul_one, sTrunc, ite_eq_left hcK]
      · intro j hj hne
        rw [Finset.mem_range] at hj
        have hnot_dvd : ¬ ((p : ℤ) * q ∣ c - j) := by
          rintro ⟨u, hu⟩
          have hlt1 : c - j < (p : ℤ) * q := by omega
          have hgt1 : -((p : ℤ) * q) < c - j := by omega
          have hu0 : u = 0 := by nlinarith only [hu, hlt1, hgt1]
          rw [hu0, mul_zero] at hu
          omega
        rw [ite_eq_right hnot_dvd, mul_zero]
      · intro hnot
        exact absurd hj₀_mem hnot
    · have htrunc0 : sTrunc p q K c = 0 := by
        unfold sTrunc
        by_cases hcK : c ≤ K
        · rw [ite_eq_left hcK]
          exact sInd_of_neg p q (by omega)
        · rw [ite_eq_right hcK]
      rw [htrunc0]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      by_cases hdvd : (p : ℤ) * q ∣ c - j
      · rcases hdvd with ⟨u, hu⟩
        by_cases hc0 : 0 ≤ c
        · exfalso
          have hpq_pos_z : (0 : ℤ) < (p : ℤ) * q := by positivity
          have hc_gt_K : (K : ℤ) < c := by omega
          have h1 : 0 < c - j := by omega
          have h2 : c - j < (p : ℤ) * q := by omega
          have hu_pos : 0 < u := by nlinarith only [hu, h1, hpq_pos_z]
          have hu_lt1 : u < 1 := by nlinarith only [hu, h2, hpq_pos_z]
          omega
        · have hj_le_frob : (j : ℤ) ≤ (p : ℤ) * q - p - q := by omega
          have hge_neg_pq : -((p : ℤ) * q) ≤ c - j := by omega
          have hlt_zero : c - j < 0 := by omega
          have hu_neg1 : u = -1 := by
            have hpq_pos_z : (0 : ℤ) < (p : ℤ) * q := by positivity
            nlinarith only [hu, hge_neg_pq, hlt_zero, hpq_pos_z]
          rw [hu_neg1] at hu
          have hj_eq_frob : (j : ℤ) = (p : ℤ) * q - p - q := by omega
          rw [hj_eq_frob, sInd_frobenius hp hq hpq, zero_mul]
      · rw [ite_eq_right hdvd, mul_zero]
  have hp_ne_q : p ≠ q := by
    intro h; subst h; simp at hpq; omega
  have hpq_gt_sum : (p : ℤ) + q < (p : ℤ) * q := by
    have hp2 : (2 : ℤ) ≤ p := Int.ofNat_le.2 hp
    have hq2 : (2 : ℤ) ≤ q := Int.ofNat_le.2 hq
    rcases lt_or_gt_of_ne hp_ne_q with hlt | hgt
    · have : (p : ℤ) < q := Int.ofNat_lt.2 hlt; nlinarith only [hp2, this]
    · have : (q : ℤ) < p := Int.ofNat_lt.2 hgt; nlinarith only [hq2, this]
  have hM₀_lt_z : (M₀ : ℤ) < (p : ℤ) * q := by exact_mod_cast hM₀
  have hsplit_j : ∀ j ∈ Finset.range (K + 1),
      sInd p q j * ((if (p * q : ℤ) ∣ (M₀ : ℤ) - j then 1 else 0) -
        (if (p * q : ℤ) ∣ (M₀ : ℤ) - j - p then 1 else 0) -
        (if (p * q : ℤ) ∣ (M₀ : ℤ) - j - q then 1 else 0) +
        (if (p * q : ℤ) ∣ (M₀ : ℤ) - j - p - q then 1 else 0)) =
      (sInd p q j * (if (p : ℤ) * q ∣ (M₀ : ℤ) - j then 1 else 0) -
        sInd p q j * (if (p : ℤ) * q ∣ ((M₀ : ℤ) - p) - j then 1 else 0)) -
        sInd p q j * (if (p : ℤ) * q ∣ ((M₀ : ℤ) - q) - j then 1 else 0) +
        sInd p q j * (if (p : ℤ) * q ∣ ((M₀ : ℤ) - p - q) - j then 1 else 0) := by
    intro j _
    simp only [show (M₀ : ℤ) - j - p = ((M₀ : ℤ) - p) - j by ring,
      show (M₀ : ℤ) - j - q = ((M₀ : ℤ) - q) - j by ring,
      show ((M₀ : ℤ) - p) - j - q = ((M₀ : ℤ) - p - q) - j by ring]
    ring
  rw [Finset.sum_congr rfl hsplit_j, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib,
    heval_dvd (M₀ : ℤ) (by omega) hM₀_lt_z,
    heval_dvd ((M₀ : ℤ) - p) (by omega) (by omega),
    heval_dvd ((M₀ : ℤ) - q) (by omega) (by omega),
    heval_dvd ((M₀ : ℤ) - p - q) (by omega) (by omega), hTrunc]

private theorem abs_partial_conv_le_one {p q K M₀ : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hpq : p.Coprime q) (hK : K < (p - 1) * (q - 1)) (hM₀ : M₀ < p * q) :
    |∑ k ∈ Finset.range (K + 1),
      (binIE p q).coeff k *
        (kerPoly p q).coeff ((((M₀ : ℤ) - k) % (p * q)).toNat)| ≤ 1 := by
  rw [partial_conv_eq hp hq hpq hK hM₀]
  have hp_ne_q : p ≠ q := by
    intro h; subst h; simp at hpq; omega
  have hpq_gt_sum : p + q < p * q := by
    rcases lt_or_gt_of_ne hp_ne_q with hlt | hgt
    · nlinarith only [hp, hlt]
    · nlinarith only [hq, hgt]
  have hK_le_frob : (K : ℤ) ≤ (p : ℤ) * q - p - q := by
    have h1 : K + 1 ≤ (p - 1) * (q - 1) := hK
    have h2 : (((p - 1) * (q - 1) : ℕ) : ℤ) = (p : ℤ) * q - p - q + 1 := by
      zify [show 1 ≤ p by omega, show 1 ≤ q by omega]
      ring
    have h3 : (K : ℤ) + 1 ≤ ((p - 1) * (q - 1) : ℕ) := by exact_mod_cast h1
    linarith only [h2, h3]
  let rem := (((M₀ : ℤ) - K - 1) % ((p * q : ℕ) : ℤ)).toNat
  have hrem_nn : 0 ≤ ((M₀ : ℤ) - K - 1) % ((p * q : ℕ) : ℤ) :=
    Int.emod_nonneg _ (by positivity)
  have hrem_eq : (rem : ℤ) = ((M₀ : ℤ) - K - 1) % ((p * q : ℕ) : ℤ) :=
    Int.toNat_of_nonneg hrem_nn
  have hrem_lt : rem < p * q := by
    rw [← Int.ofNat_lt, hrem_eq]
    exact_mod_cast Int.emod_lt_of_pos ((M₀ : ℤ) - K - 1) (by positivity)
  have hrem_val : (rem : ℤ) =
      if (K : ℤ) + 1 ≤ M₀ then (M₀ : ℤ) - K - 1 else (M₀ : ℤ) - K - 1 + (p : ℤ) * q := by
    split_ifs with hle
    · rw [hrem_eq, Int.emod_eq_of_lt (by omega) (by push_cast; omega)]
    · have hmod : ((M₀ : ℤ) - K - 1) % ((p * q : ℕ) : ℤ) =
          ((M₀ : ℤ) - K - 1 + ((p * q : ℕ) : ℤ)) % ((p * q : ℕ) : ℤ) := by
        change ((M₀ : ℤ) - K - 1) ≡ (M₀ : ℤ) - K - 1 + ((p * q : ℕ) : ℤ)
          [ZMOD ((p * q : ℕ) : ℤ)]
        rw [Int.modEq_iff_dvd]
        refine ⟨1, by ring⟩
      rw [hrem_eq, hmod, Int.emod_eq_of_lt (by push_cast; omega) (by push_cast; omega)]
      push_cast; rfl
  change |sInd p q K * (kerPoly p q).coeff rem + hTrunc p q K M₀| ≤ 1
  have hhTrunc_bounds : -1 ≤ hTrunc p q K M₀ ∧ hTrunc p q K M₀ ≤ 1 := by
    by_cases hMK : M₀ ≤ K
    · have hrec := sInd_recurrence (by omega) (by omega) hpq hM₀
      have ht0 : sTrunc p q K M₀ = sInd p q M₀ := by
        unfold sTrunc; exact ite_eq_left (Int.ofNat_le.2 hMK)
      have htp : sTrunc p q K ((M₀ : ℤ) - p) = sInd p q ((M₀ : ℤ) - p) := by
        unfold sTrunc; exact ite_eq_left (by omega)
      have htq : sTrunc p q K ((M₀ : ℤ) - q) = sInd p q ((M₀ : ℤ) - q) := by
        unfold sTrunc; exact ite_eq_left (by omega)
      have htpq : sTrunc p q K ((M₀ : ℤ) - p - q) = sInd p q ((M₀ : ℤ) - p - q) := by
        unfold sTrunc; exact ite_eq_left (by omega)
      rw [hTrunc, ht0, htp, htq, htpq, hrec]
      split_ifs <;> omega
    · have ht0 : sTrunc p q K M₀ = 0 := by
        unfold sTrunc; exact ite_eq_right (by omega)
      by_cases hMpq : (M₀ : ℤ) - p - q ≤ K
      · have htpq : sTrunc p q K ((M₀ : ℤ) - p - q) = sInd p q ((M₀ : ℤ) - p - q) := by
          unfold sTrunc; exact ite_eq_left hMpq
        rw [hTrunc, ht0, htpq]
        by_cases hspq1 : sInd p q ((M₀ : ℤ) - p - q) = 1
        · rw [hspq1]
          rcases sTrunc_zero_or_one p q K ((M₀ : ℤ) - p) with hpv | hpv <;>
            rcases sTrunc_zero_or_one p q K ((M₀ : ℤ) - q) with hqv | hqv <;>
            omega
        · have hspq0 : sInd p q ((M₀ : ℤ) - p - q) = 0 :=
            (sInd_zero_or_one p q _).resolve_right hspq1
          rw [hspq0]
          have hnot_both : ¬ (sTrunc p q K ((M₀ : ℤ) - p) = 1 ∧
              sTrunc p q K ((M₀ : ℤ) - q) = 1) := by
            rintro ⟨hp1, hq1⟩
            unfold sTrunc at hp1 hq1
            split_ifs at hp1 with h1
            swap; · omega
            split_ifs at hq1 with h2
            swap; · omega
            have hrec := sInd_recurrence (by omega) (by omega) hpq hM₀
            rw [ite_eq_right (by omega : M₀ ≠ 0), hp1, hq1, hspq0] at hrec
            rcases sInd_zero_or_one p q M₀ with hM | hM <;> omega
          rcases sTrunc_zero_or_one p q K ((M₀ : ℤ) - p) with hpv | hpv <;>
            rcases sTrunc_zero_or_one p q K ((M₀ : ℤ) - q) with hqv | hqv <;>
            omega
      · have htpq : sTrunc p q K ((M₀ : ℤ) - p - q) = 0 := by
          unfold sTrunc; exact ite_eq_right hMpq
        have htp0 : sTrunc p q K ((M₀ : ℤ) - p) = 0 := by
          unfold sTrunc; exact ite_eq_right (by omega)
        have htq0 : sTrunc p q K ((M₀ : ℤ) - q) = 0 := by
          unfold sTrunc; exact ite_eq_right (by omega)
        rw [hTrunc, ht0, htp0, htq0, htpq]
        omega
  by_cases hsK : sInd p q K = 0
  · rw [hsK, zero_mul, zero_add, abs_le]
    exact hhTrunc_bounds
  · have hsK1 : sInd p q K = 1 := (sInd_zero_or_one p q K).resolve_left hsK
    have hK_strict : (K : ℤ) < (p : ℤ) * q - p - q := by
      refine lt_of_le_of_ne hK_le_frob fun heq ↦ ?_
      have hfrob := sInd_frobenius hp hq hpq
      rw [heq, hfrob] at hsK1
      omega
    rw [hsK1, one_mul, kerPoly_coeff]
    by_cases h1 : rem < p
    · rw [ite_eq_left h1]
      by_cases h2 : q ≤ rem ∧ rem < p + q
      · rw [ite_eq_left h2, sub_self, zero_add, abs_le]
        exact hhTrunc_bounds
      · rw [ite_eq_right h2, sub_zero]
        have hle : (K : ℤ) + 1 ≤ M₀ := by
          by_contra hlt
          rw [ite_eq_right hlt] at hrem_val
          have hr1 : (rem : ℤ) < p := Int.ofNat_lt.2 h1
          omega
        rw [ite_eq_left hle] at hrem_val
        have hr1 : (rem : ℤ) < p := Int.ofNat_lt.2 h1
        have ht0 : sTrunc p q K M₀ = 0 := by
          unfold sTrunc; exact ite_eq_right (by omega)
        have hhTrunc_le0 : hTrunc p q K M₀ ≤ 0 := by
          have hMp_le_K : (M₀ : ℤ) - p ≤ K := by omega
          have htp : sTrunc p q K ((M₀ : ℤ) - p) = sInd p q ((M₀ : ℤ) - p) := by
            unfold sTrunc; exact ite_eq_left hMp_le_K
          rw [hTrunc, ht0, htp]
          by_cases hspq1 : sTrunc p q K ((M₀ : ℤ) - p - q) = 1
          · have hs_mpq : sInd p q ((M₀ : ℤ) - p - q) = 1 := by
              unfold sTrunc at hspq1
              split_ifs at hspq1 with h <;> omega
            have h0_mpq : 0 ≤ (M₀ : ℤ) - p - q := (sInd_eq_one_iff.1 hs_mpq).1
            have hs_mp : sInd p q ((M₀ : ℤ) - p) = 1 := by
              have := sInd_add_q h0_mpq hs_mpq
              rwa [show (M₀ : ℤ) - p - q + q = (M₀ : ℤ) - p by ring] at this
            rw [hspq1, hs_mp]
            rcases sTrunc_zero_or_one p q K ((M₀ : ℤ) - q) with hqv | hqv <;> omega
          · have hspq0 : sTrunc p q K ((M₀ : ℤ) - p - q) = 0 :=
              (sTrunc_zero_or_one p q K _).resolve_right hspq1
            rw [hspq0]
            rcases sInd_zero_or_one p q ((M₀ : ℤ) - p) with hpv | hpv <;>
              rcases sTrunc_zero_or_one p q K ((M₀ : ℤ) - q) with hqv | hqv <;>
              omega
        rw [abs_le]
        exact ⟨by omega, by omega⟩
    · rw [ite_eq_right h1]
      by_cases h2 : q ≤ rem ∧ rem < p + q
      · rw [ite_eq_left h2, zero_sub]
        have hle : (K : ℤ) + 1 ≤ M₀ := by
          by_contra hlt
          rw [ite_eq_right hlt] at hrem_val
          have hr2 : (rem : ℤ) < (p : ℤ) + q := by exact_mod_cast h2.2
          omega
        rw [ite_eq_left hle] at hrem_val
        have hr_ge_q : (q : ℤ) ≤ rem := Int.ofNat_le.2 h2.1
        have hr_lt_pq : (rem : ℤ) < (p : ℤ) + q := by exact_mod_cast h2.2
        have hr_ge_p : (p : ℤ) ≤ rem := by omega
        have ht0 : sTrunc p q K M₀ = 0 := by
          unfold sTrunc; exact ite_eq_right (by omega)
        have htp0 : sTrunc p q K ((M₀ : ℤ) - p) = 0 := by
          unfold sTrunc; exact ite_eq_right (by omega)
        have htq0 : sTrunc p q K ((M₀ : ℤ) - q) = 0 := by
          unfold sTrunc; exact ite_eq_right (by omega)
        rw [hTrunc, ht0, htp0, htq0]
        rcases sTrunc_zero_or_one p q K ((M₀ : ℤ) - p - q) with hpqv | hpqv <;>
          (rw [hpqv]; norm_num)
      · rw [ite_eq_right h2, sub_zero, zero_add, abs_le]
        exact hhTrunc_bounds

private theorem coeffHeight_one_add_pq {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hpq : p.Coprime q) :
    (inclusionExclusionTernary p q (1 + p * q) ℤ).coeffHeight = 1 := by
  let r₁ := 1 + p * q
  have hr₁ : 2 ≤ r₁ := by dsimp only [r₁]; nlinarith only [hp, hq]
  have hqr₁ : q.Coprime r₁ := coprime_add_mul_right_aux (Nat.coprime_one_right q)
  have hr₁p : r₁.Coprime p := by
    rw [show r₁ = 1 + q * p by dsimp only [r₁]; ring]
    exact (coprime_add_mul_right_aux (Nat.coprime_one_right p)).symm
  have hpq_pos : 0 < p * q := Nat.mul_pos (by omega) (by omega)
  have hbound : ∀ m : ℕ, m ≤ phiTriple p q r₁ → |ieCoeff p q r₁ m| ≤ 1 := by
    intro m hm
    have hm_lt : m < (p - 1) * (q - 1) * r₁ := by
      have hdeg : phiTriple p q r₁ < (p - 1) * (q - 1) * r₁ := by
        rw [phiTriple_def]
        exact Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (by omega) Nat.zero_lt_one)
          (Nat.mul_pos (by omega) (by omega))
      omega
    let K := m / r₁
    have hK_lt : K < (p - 1) * (q - 1) := by
      have hdm := Nat.div_add_mod m r₁
      rw [Nat.mul_comm r₁ (m / r₁)] at hdm
      have hKr : K * r₁ ≤ m := by dsimp only [K]; omega
      exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hKr hm_lt)
    let M₀ := m % (p * q)
    have hM₀_lt : M₀ < p * q := Nat.mod_lt m hpq_pos
    rw [ieCoeff_eq_sum_binIE hp hq hr₁ hpq hqr₁ hr₁p m]
    have hsum_eq :
        (∑ k ∈ Finset.range ((p - 1) * (q - 1) + 1),
          if k * r₁ ≤ m then
            (binIE p q).coeff k * (kerPoly p q).coeff ((m - k * r₁) % (p * q))
          else 0) =
        ∑ k ∈ Finset.range (K + 1),
          (binIE p q).coeff k *
            (kerPoly p q).coeff ((((M₀ : ℤ) - k) % (p * q)).toNat) := by
      have hsplit_range : (p - 1) * (q - 1) + 1 = (K + 1) + ((p - 1) * (q - 1) - K) := by omega
      rw [hsplit_range, Finset.sum_range_add]
      have htail :
          (∑ x ∈ Finset.range ((p - 1) * (q - 1) - K),
            if (K + 1 + x) * r₁ ≤ m then
              (binIE p q).coeff (K + 1 + x) *
                (kerPoly p q).coeff ((m - (K + 1 + x) * r₁) % (p * q))
            else 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        have hnot : ¬ ((K + 1 + x) * r₁ ≤ m) := by
          intro hle
          have hdiv := Nat.div_le_div_right (c := r₁) hle
          rw [Nat.mul_div_cancel _ (by omega : 0 < r₁)] at hdiv
          dsimp only [K] at hdiv
          omega
        rw [ite_eq_right hnot]
      rw [htail, add_zero]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hk_le : k * r₁ ≤ m := by
        have hdm := Nat.div_add_mod m r₁
        rw [Nat.mul_comm r₁ (m / r₁)] at hdm
        have hmul : k * r₁ ≤ K * r₁ := Nat.mul_le_mul_right r₁ (by omega)
        dsimp only [K] at hmul
        omega
      rw [ite_eq_left hk_le]
      congr 2
      have hmod_z : ((m - k * r₁ : ℕ) : ℤ) ≡ (M₀ : ℤ) - k [ZMOD ((p * q : ℕ) : ℤ)] := by
        have hm_mod : (m : ℤ) ≡ (M₀ : ℤ) [ZMOD ((p * q : ℕ) : ℤ)] := by
          dsimp only [M₀]
          exact Int.natCast_modEq_iff.2 (Nat.mod_modEq m (p * q)).symm
        have hr₁_mod : (k : ℤ) * r₁ ≡ (k : ℤ) [ZMOD ((p * q : ℕ) : ℤ)] := by
          rw [Int.modEq_iff_dvd]
          refine ⟨-(k : ℤ), ?_⟩
          dsimp only [r₁]
          push_cast
          ring
        rw [Nat.cast_sub hk_le, Nat.cast_mul]
        exact hm_mod.sub hr₁_mod
      have hrem_eq_z : ((m - k * r₁ : ℕ) : ℤ) % ((p * q : ℕ) : ℤ) =
          ((M₀ : ℤ) - k) % ((p * q : ℕ) : ℤ) := hmod_z
      have hlhs_nat : (((m - k * r₁ : ℕ) : ℤ) % ((p * q : ℕ) : ℤ)).toNat =
          (m - k * r₁) % (p * q) := by
        rw [← Int.natCast_emod, Int.toNat_natCast]
      rw [← hlhs_nat, hrem_eq_z]
      simp [Nat.cast_mul]
    rw [hsum_eq]
    exact abs_partial_conv_le_one hp hq hpq hK_lt hM₀_lt
  have hmax_le : (inclusionExclusionTernary p q r₁ ℤ).coeffMax ≤ 1 := by
    obtain ⟨m, hm0, hm_le, hm_eq⟩ :=
      exists_ieCoeff_eq_coeffMax (by omega) (by omega) (by omega) hpq hqr₁ hr₁p
    have hb := hbound m.toNat (by omega)
    rw [Int.toNat_of_nonneg hm0, hm_eq] at hb
    exact (abs_le.1 hb).2
  have hmin_ge : -1 ≤ (inclusionExclusionTernary p q r₁ ℤ).coeffMin := by
    obtain ⟨m, hm0, hm_le, hm_eq⟩ :=
      exists_ieCoeff_eq_coeffMin (by omega) (by omega) (by omega) hpq hqr₁ hr₁p
    have hb := hbound m.toNat (by omega)
    rw [Int.toNat_of_nonneg hm0, hm_eq] at hb
    exact (abs_le.1 hb).1
  have hmax_ge : 1 ≤ (inclusionExclusionTernary p q r₁ ℤ).coeffMax := by
    have hmem := (ieCoeff_mem_coeffSet_iff (by omega) (by omega) (by omega) hpq hqr₁ hr₁p).2
      ⟨0, le_rfl, Int.natCast_nonneg _, ieCoeff_zero p q r₁⟩
    exact le_coeffMax_of_mem hmem
  have hmin_le := coeffMin_inclusionExclusionTernary_le_neg_one hp hq hr₁ hpq hqr₁ hr₁p
  apply Int.ofNat.inj
  change ((inclusionExclusionTernary p q r₁ ℤ).coeffHeight : ℤ) = (1 : ℤ)
  rw [coeffHeight_eq_max_coeffMax_neg_coeffMin]
  omega

/-- **Theorem 4** (`main.tex:216-218`): for $p, q, r \ge 2$ with $\gcd(p, q) = 1$, if
$r \equiv \pm 1 \pmod{pq}$ (which in particular implies $\gcd(q, r) = \gcd(r, p) = 1$), then
$A(p, q, r) = 1$, i.e. $Q_{\{p,q,r\}}$ is flat with $\mathcal{A}_{\{p,q,r\}} = \{-1, 0, 1\}$. -/
theorem coeffHeight_eq_one_of_modEq_pm_one {p q r : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r) (hpq : p.Coprime q)
    (hmod : (r : ℤ) ≡ 1 [ZMOD (p * q : ℕ)] ∨ (r : ℤ) ≡ -1 [ZMOD (p * q : ℕ)]) :
    (inclusionExclusionTernary p q r ℤ).coeffHeight = 1 := by
  have hp_ne_q : p ≠ q := by
    intro h; subst h; simp at hpq; omega
  have hpq_gt_max : max p q + 1 < p * q := by
    rcases lt_or_gt_of_ne hp_ne_q with hlt | hgt
    · rw [max_eq_right hlt.le]; nlinarith only [hp, hlt]
    · rw [max_eq_left hgt.le]; nlinarith only [hq, hgt]
  let r₁ := 1 + p * q
  have hr₁_gt : max p q < r₁ := by dsimp only [r₁]; omega
  have hr₁_ge2 : 2 ≤ r₁ := by dsimp only [r₁]; omega
  have hqr₁ : q.Coprime r₁ := coprime_add_mul_right_aux (Nat.coprime_one_right q)
  have hr₁p : r₁.Coprime p := by
    rw [show r₁ = 1 + q * p by dsimp only [r₁]; ring]
    exact (coprime_add_mul_right_aux (Nat.coprime_one_right p)).symm
  rcases hmod with hpos | hneg
  · obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 hpos.symm
    have hk_ge1 : 1 ≤ k := by
      by_contra hk0
      have hk_le0 : k ≤ 0 := by omega
      have hmul : ((p * q : ℕ) : ℤ) * k ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hk_le0
      omega
    let u : ℕ := (k - 1).toNat
    have hu_eq : (u : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
    have hr_eq : r = r₁ + u * (p * q) := by
      have hz : (r : ℤ) = (r₁ : ℤ) + (u : ℤ) * (p * q : ℕ) := by
        rw [hu_eq]
        dsimp only [r₁]
        push_cast at hk ⊢
        have hk' : (r : ℤ) - 1 = (k - 1) * ((p : ℤ) * q) + (p : ℤ) * q := by
          linarith only [show (r : ℤ) - 1 = (p : ℤ) * q * k from hk,
            show (p : ℤ) * q * k = (k - 1) * ((p : ℤ) * q) + (p : ℤ) * q by ring]
        linarith only [hk']
      exact_mod_cast hz
    rw [hr_eq]
    have hset := coeffSet_inclusionExclusionTernary_add_mul_nat hp hq hr₁_ge2 hpq hqr₁ hr₁p
      hr₁_gt u
    have hmax : (inclusionExclusionTernary p q (r₁ + u * (p * q)) ℤ).coeffMax =
        (inclusionExclusionTernary p q r₁ ℤ).coeffMax := by
      simp only [coeffMax_def, hset]
    have hmin : (inclusionExclusionTernary p q (r₁ + u * (p * q)) ℤ).coeffMin =
        (inclusionExclusionTernary p q r₁ ℤ).coeffMin := by
      simp only [coeffMin_def, hset]
    have hht : (inclusionExclusionTernary p q (r₁ + u * (p * q)) ℤ).coeffHeight =
        (inclusionExclusionTernary p q r₁ ℤ).coeffHeight := by
      apply Int.ofNat.inj
      change ((inclusionExclusionTernary p q (r₁ + u * (p * q)) ℤ).coeffHeight : ℤ) =
        ((inclusionExclusionTernary p q r₁ ℤ).coeffHeight : ℤ)
      rw [coeffHeight_eq_max_coeffMax_neg_coeffMin, coeffHeight_eq_max_coeffMax_neg_coeffMin,
        hmax, hmin]
    rw [hht]
    exact coeffHeight_one_add_pq hp hq hpq
  · have hr_gt : max p q < r := by
      obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 hneg.symm
      have hk_ge1 : 1 ≤ k := by
        by_contra hk0
        have hk_le0 : k ≤ 0 := by omega
        have hmul : ((p * q : ℕ) : ℤ) * k ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hk_le0
        omega
      have hmul : ((p * q : ℕ) : ℤ) * 1 ≤ ((p * q : ℕ) : ℤ) * k :=
        mul_le_mul_of_nonneg_left hk_ge1 (by positivity)
      have hr_ge : (p * q : ℕ) - 1 ≤ (r : ℤ) := by linarith only [hk, hmul]
      omega
    have hmod_neg : (r : ℤ) ≡ -(r₁ : ℤ) [ZMOD (p * q : ℕ)] := by
      obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 hneg
      rw [Int.modEq_iff_dvd]
      refine ⟨k - 1, ?_⟩
      dsimp only [r₁]
      push_cast at hk ⊢
      linarith only [hk]
    rw [coeffHeight_inclusionExclusionTernary_neg_modEq hp hq hr₁_ge2 hr hpq hqr₁ hr₁p
      hr₁_gt hr_gt hmod_neg]
    exact coeffHeight_one_add_pq hp hq hpq

/-- Cyclotomic specialization of **Theorem 4** (`main.tex:216-218`): for distinct primes
$p, q, r$ with $r \equiv \pm 1 \pmod{pq}$ (note $r \equiv \pm 1 \pmod{pq}$ forces $r \ne p, q$),
$A(pqr) = 1$. -/
theorem cyclotomicHeight_eq_one_of_modEq_pm_one {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hmod : (r : ℤ) ≡ 1 [ZMOD (p * q : ℕ)] ∨ (r : ℤ) ≡ -1 [ZMOD (p * q : ℕ)]) :
    cyclotomicHeight (p * q * r) = 1 := by
  rw [cyclotomicHeight_def, ← inclusionExclusionTernary_prime hp hq hr ℤ]
  exact coeffHeight_eq_one_of_modEq_pm_one hp.two_le hq.two_le hr.two_le
    (hp.coprime_iff_not_dvd.2 fun h ↦ hpq ((hq.dvd_iff_eq hp.ne_one).1 h).symm)
    hmod

end Theorem4

end Papers.arxiv_2602_07727
