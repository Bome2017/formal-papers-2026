module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taylor Daniels, Timothy Huber, James
   McLaughlin, Dongxi Ye, "The $p$-Dissection of a Product of Quintuple Products",
   arXiv:2603.04666, https://arxiv.org/abs/2603.04666, DOI:
   https://doi.org/10.1007/s40993-026-00794-3. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_04666.Preliminaries

import PaperLib.NumberTheory.QSeries.Winquist

/-!
# Section 3 (Part 1): $p$-Dissection and Vanishing for $p \equiv 1 \pmod{12}$

Formal Laurent (`ℤ⸨X⸩`) and analytic (`[NormedField 𝕜] [CompleteSpace 𝕜]`, `‖q‖ < 1`, `q ≠ 0`)
identities for the $p \equiv 1 \pmod{12}$ dissection (`\label{t1}`, `\label{Qdissect1}`) and
arithmetic-progression vanishing (`\label{Qdissectanvanc}`, `\label{p13vancex}`) in Section 3
(`\label{sec:1(mod12)}`) of `arXiv:2603.04666v1` (*The $p$-Dissection of a Product of Quintuple
Products* by Taylor Daniels, Timothy Huber, James McLaughlin, and Dongxi Ye).

## Main declarations

* Dissections (`\label{Qdissect1}`, `\label{t1}`): `m_mod_three_dichotomy`,
  `paramAlpha_sub_sq_ediv_three`, `two_mul_sq_sub_paramBeta_ediv_three`,
  `two_mul_sq_sub_paramAlpha_ediv_three`, `paramBeta_sub_sq_ediv_three`,
  `rComponentTerm_one_mod_twelve_{one,two}`, `quintuplePairSeries_dissect_one_mod_twelve_{one,two}`,
  `dissectComponent_one_mod_twelve_{one,two}`, `quintuplePairSeries_dissect_expanded`,
  `quintupleProd_pair_dissect_one_mod_twelve_{one,two}`, `tsum_rComponent_one_mod_twelve_{one,two}`,
  `quintupleProd_pair_dissect_expanded`.
* Vanishing and $p = 13$ benchmark (`\label{Qdissectanvanc}`, `\label{p13vancex}`):
  `coeffA_eq_zero_one_mod_twelve`, `coeffA_p13_vanishing`, `coeffA_p13_neg_twenty_six`,
  `exists_neg_coeffA_p13_ne_zero`.

## Source correspondence and errata

Corresponds to `pDissectionQuintuple.tex` (`arXiv:2603.04666v1`,
lines 376--385 and 793--1035): `\label{t1}`, `\label{Qdissect1}`, `\label{Qdissectanvanc}`, and
`\label{p13vancex}`.
In `\label{p13vancex}` (p.~9, line 1028), $Q(q^{10}, q^{13}) Q(q^{15}, q^{13})$ has negative-degree
terms such as $a_{-26} = -1$ (`coeffA_p13_neg_twenty_six`, `exists_neg_coeffA_p13_ne_zero`), so the
generating series is bilateral ($\sum_{t \in \mathbb{Z}} a_t q^t$).
-/

public section

namespace Papers.arxiv_2603_04666

open scoped LaurentSeries PowerSeries
open HahnSeries (single)
open LaurentSeries (thetaBracket quintupleSeries dissectComponent)
open QSeries (quintupleProd HasAbsLaurentSum hasAbsLaurentSum_single hasAbsLaurentSum_mul
  hasAbsLaurentSum_sum hasAbsLaurentSum_quintupleSeries hasAbsLaurentSum_dissectComponent)

/-! ### Part 1: Integrality, Termwise Factorization, and $p \equiv 1 \pmod{12}$ Dissection -/

private lemma six_dvd_of_emod {z : ℤ} (h2 : z % 2 = 0) (h3 : z % 3 = 0) : (6 : ℤ) ∣ z :=
  IsCoprime.mul_dvd (by decide) (Int.dvd_of_emod_eq_zero h2) (Int.dvd_of_emod_eq_zero h3)

/-- Residue dichotomy modulo `3` for $m$ when $p \equiv 1 \pmod{12}$, $p = m^2 + n^2$, and
$3 \mid n$. -/
theorem m_mod_three_dichotomy {p : ℕ} (hp12 : p % 12 = 1) {m n : ℤ}
    (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hn3 : (3 : ℤ) ∣ n) :
    m ≡ 1 [ZMOD 3] ∨ m ≡ 2 [ZMOD 3] := by
  obtain ⟨c, rfl⟩ := hn3
  rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with hm0 | hm1 | hm2
  · exfalso; have hsq : (m ^ 2 + (3 * c) ^ 2) % 3 = 0 := by
      rw [show m ^ 2 + (3 * c) ^ 2 = m * m + 3 * (3 * c ^ 2) by ring,
        Int.add_emod, Int.mul_emod m, hm0]; norm_num
    rw [← hmn] at hsq; omega
  · exact Or.inl hm1
  · exact Or.inr hm2

private lemma ediv_three_helper {X p A C d : ℤ} (hd : C = 6 * d) (h2X : 2 * X = 6 * (p * (A + d))) :
    (3 : ℤ) ∣ X ∧ X / 3 = A * p + C * p / 6 ∧ X / 3 = p * (A + C / 6) := by
  have heq : X = 3 * (p * (A + d)) := by linarith
  have hd1 : C / 6 = d := by rw [hd, Int.mul_ediv_cancel_left _ (by decide : (6 : ℤ) ≠ 0)]
  have hd2 : C * p / 6 = d * p := by
    rw [hd, show 6 * d * p = 6 * (d * p) by ring,
      Int.mul_ediv_cancel_left _ (by decide : (6 : ℤ) ≠ 0)]
  refine ⟨⟨p * (A + d), heq⟩, ?_, ?_⟩ <;>
    rw [heq, Int.mul_ediv_cancel_left _ (by decide : (3 : ℤ) ≠ 0)]
  · rw [hd2]; ring
  · rw [hd1]

/-- Divisibility and expanded form of $(\alpha_k - p^2) / 3$ for $p \equiv 1 \pmod{12}$,
$m \equiv 1 \pmod 3$. -/
theorem paramAlpha_sub_sq_ediv_three {p : ℕ} (hp12 : p % 12 = 1) {m n : ℤ}
    (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hn3 : (3 : ℤ) ∣ n) (hm3 : m ≡ 1 [ZMOD 3]) (b k : ℤ) :
    (3 : ℤ) ∣ (paramAlpha p m n b k - (p : ℤ) ^ 2) ∧
      (paramAlpha p m n b k - (p : ℤ) ^ 2) / 3 =
        b * (p : ℤ) + k * m * (p : ℤ) + ((p : ℤ) - m - n) * (p : ℤ) / 6 ∧
      (paramAlpha p m n b k - (p : ℤ) ^ 2) / 3 =
        (p : ℤ) * (b + k * m + ((p : ℤ) - m - n) / 6) := by
  have hpar := two_squares_parity (by omega) hmn; obtain ⟨c, rfl⟩ := hn3; have hm : m % 3 = 1 := hm3
  obtain ⟨d, hd⟩ : (6 : ℤ) ∣ (p : ℤ) - m - 3 * c := six_dvd_of_emod (by omega) (by omega)
  have h := ediv_three_helper (X := paramAlpha p m (3 * c) b k - (p : ℤ) ^ 2) (p := (p : ℤ))
    (A := b + k * m) hd (by linear_combination two_mul_paramAlpha hmn b k + (p : ℤ) * hd)
  exact ⟨h.1, by linear_combination h.2.1, h.2.2⟩

/-- Divisibility and expanded form of $(2 p^2 - \beta_k) / 3$ for $p \equiv 1 \pmod{12}$,
$m \equiv 1 \pmod 3$. -/
theorem two_mul_sq_sub_paramBeta_ediv_three {p : ℕ} (hp12 : p % 12 = 1) {m n : ℤ}
    (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hn3 : (3 : ℤ) ∣ n) (hm3 : m ≡ 1 [ZMOD 3]) (k : ℤ) :
    (3 : ℤ) ∣ (2 * (p : ℤ) ^ 2 - paramBeta p m n k) ∧
      (2 * (p : ℤ) ^ 2 - paramBeta p m n k) / 3 =
        -k * n * (p : ℤ) + ((p : ℤ) - m + n) * (p : ℤ) / 6 ∧
      (2 * (p : ℤ) ^ 2 - paramBeta p m n k) / 3 =
        (p : ℤ) * (-k * n + ((p : ℤ) - m + n) / 6) := by
  have hpar := two_squares_parity (by omega) hmn; obtain ⟨c, rfl⟩ := hn3; have hm : m % 3 = 1 := hm3
  obtain ⟨d, hd⟩ : (6 : ℤ) ∣ (p : ℤ) - m + 3 * c := six_dvd_of_emod (by omega) (by omega)
  exact ediv_three_helper (X := 2 * (p : ℤ) ^ 2 - paramBeta p m (3 * c) k) (p := (p : ℤ))
    (A := -k * (3 * c)) hd (by linear_combination -two_mul_paramBeta hmn k + (p : ℤ) * hd)

/-- Divisibility and expanded form of $(2 p^2 - \alpha_k) / 3$ for $p \equiv 1 \pmod{12}$,
$m \equiv 2 \pmod 3$. -/
theorem two_mul_sq_sub_paramAlpha_ediv_three {p : ℕ} (hp12 : p % 12 = 1) {m n : ℤ}
    (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hn3 : (3 : ℤ) ∣ n) (hm3 : m ≡ 2 [ZMOD 3]) (b k : ℤ) :
    (3 : ℤ) ∣ (2 * (p : ℤ) ^ 2 - paramAlpha p m n b k) ∧
      (2 * (p : ℤ) ^ 2 - paramAlpha p m n b k) / 3 =
        -b * (p : ℤ) - k * m * (p : ℤ) + ((p : ℤ) + m + n) * (p : ℤ) / 6 ∧
      (2 * (p : ℤ) ^ 2 - paramAlpha p m n b k) / 3 =
        (p : ℤ) * (-b - k * m + ((p : ℤ) + m + n) / 6) := by
  have hpar := two_squares_parity (by omega) hmn; obtain ⟨c, rfl⟩ := hn3; have hm : m % 3 = 2 := hm3
  obtain ⟨d, hd⟩ : (6 : ℤ) ∣ (p : ℤ) + m + 3 * c := six_dvd_of_emod (by omega) (by omega)
  have h := ediv_three_helper (X := 2 * (p : ℤ) ^ 2 - paramAlpha p m (3 * c) b k) (p := (p : ℤ))
    (A := -b - k * m) hd (by linear_combination -two_mul_paramAlpha hmn b k + (p : ℤ) * hd)
  exact ⟨h.1, by linear_combination h.2.1, h.2.2⟩

/-- Divisibility and expanded form of $(\beta_k - p^2) / 3$ for $p \equiv 1 \pmod{12}$,
$m \equiv 2 \pmod 3$. -/
theorem paramBeta_sub_sq_ediv_three {p : ℕ} (hp12 : p % 12 = 1) {m n : ℤ}
    (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hn3 : (3 : ℤ) ∣ n) (hm3 : m ≡ 2 [ZMOD 3]) (k : ℤ) :
    (3 : ℤ) ∣ (paramBeta p m n k - (p : ℤ) ^ 2) ∧
      (paramBeta p m n k - (p : ℤ) ^ 2) / 3 =
        k * n * (p : ℤ) + ((p : ℤ) + m - n) * (p : ℤ) / 6 ∧
      (paramBeta p m n k - (p : ℤ) ^ 2) / 3 =
        (p : ℤ) * (k * n + ((p : ℤ) + m - n) / 6) := by
  have hpar := two_squares_parity (by omega) hmn; obtain ⟨c, rfl⟩ := hn3; have hm : m % 3 = 2 := hm3
  obtain ⟨d, hd⟩ : (6 : ℤ) ∣ (p : ℤ) + m - 3 * c := six_dvd_of_emod (by omega) (by omega)
  exact ediv_three_helper (X := paramBeta p m (3 * c) k - (p : ℤ) ^ 2) (p := (p : ℤ))
    (A := k * (3 * c)) hd (by linear_combination two_mul_paramBeta hmn k + (p : ℤ) * hd)

private lemma rComponentTerm_eq_factored (p : ℕ+) {m n b s κ N : ℤ} (hns : n * s = 3 * N) :
    rComponentTerm p m n b s κ =
      single (paramGamma p m b κ) 1 *
        ((thetaBracket (-1 : ℤˣ) (paramAlpha p m n b κ) (paramYPos p) -
            single (paramXi p m b s κ + (N * (paramBeta p m n κ - paramY p) - paramSigma p N)) 1 *
              thetaBracket (-1 : ℤˣ) (paramAlpha p m n b κ - m * s * (p : ℤ) ^ 2) (paramYPos p)) *
          (thetaBracket (-1 : ℤˣ) (paramBeta p m n κ) (paramYPos p) -
            single (paramDelta p n b s +
                (N * (paramAlpha p m n b κ - paramY p) - paramSigma p N)) 1 *
              thetaBracket (-1 : ℤˣ) (paramBeta p m n κ + m * s * (p : ℤ) ^ 2) (paramYPos p))) := by
  have hNy : n * s * (p : ℤ) ^ 2 = N * paramY p := by rw [paramY_def, hns]; ring
  rw [rComponentTerm_def, hNy, thetaBracket_neg_sub_shift_paramSigma,
    thetaBracket_neg_sub_shift_paramSigma, thetaBracket_neg_sub_shift_paramSigma,
    thetaBracket_neg_sub_shift_paramSigma]
  have hs1 (a b : ℤ) : (single a (1 : ℤ) : ℤ⸨X⸩) * single b 1 = single (a + b) 1 := by
    rw [HahnSeries.single_mul_single, mul_one]
  set Tα := thetaBracket (-1 : ℤˣ) (paramAlpha p m n b κ) (paramYPos p)
  set Tβ := thetaBracket (-1 : ℤˣ) (paramBeta p m n κ) (paramYPos p)
  set Tα' := thetaBracket (-1 : ℤˣ) (paramAlpha p m n b κ - m * s * (p : ℤ) ^ 2) (paramYPos p)
  set Tβ' := thetaBracket (-1 : ℤˣ) (paramBeta p m n κ + m * s * (p : ℤ) ^ 2) (paramYPos p)
  set γ := paramGamma p m b κ; set δ := paramDelta p n b s; set ξ := paramXi p m b s κ
  set sβ := N * (paramBeta p m n κ - paramY p) - paramSigma p N
  set sα := N * (paramAlpha p m n b κ - paramY p) - paramSigma p N
  set sα' := N * (paramAlpha p m n b κ - m * s * (p : ℤ) ^ 2 - paramY p) - paramSigma p N
  set sβ' := N * (paramBeta p m n κ + m * s * (p : ℤ) ^ 2 - paramY p) - paramSigma p N
  have h4 : sα' + sβ' = sβ + sα := by dsimp [sα', sβ', sβ, sα]; ring
  have hmul : single (γ + δ) (1 : ℤ) * single sα 1 = single γ 1 * single (δ + sα) 1 ∧
      single (γ + ξ) (1 : ℤ) * single sβ 1 = single γ 1 * single (ξ + sβ) 1 ∧
      single (γ + δ + ξ) (1 : ℤ) * (single sα' 1 * single sβ' 1) =
        single γ 1 * (single (ξ + sβ) 1 * single (δ + sα) 1) := by
    simp only [hs1, h4, add_assoc, add_left_comm, add_comm, and_self]
  linear_combination -(Tα * Tβ') * hmul.1 - (Tα' * Tβ) * hmul.2.1 + (Tα' * Tβ') * hmul.2.2

private lemma paramS_mod_three {p : ℕ} (hp12 : p % 12 = 1) {m μ : ℤ}
    (hμ : 3 * m * μ ≡ 1 [ZMOD p]) : paramS p m μ % 3 = 2 := by
  have h1ps : (1 + (p : ℤ) * paramS p m μ) % 3 = 0 := by
    rw [one_add_mul_paramS hμ, Int.mul_emod]; norm_num
  have hp3 : (p : ℤ) % 3 = 1 := by omega
  rw [Int.add_emod, Int.mul_emod, hp3] at h1ps; omega

private lemma thetaBracket_reflect_paramYPos (p : ℕ+) (x : ℤ) :
    thetaBracket (-1 : ℤˣ) (paramY p - x) (paramYPos p) =
      thetaBracket (-1 : ℤˣ) x (paramYPos p) := by
  have hr := LaurentSeries.thetaBracket_reflect (-1 : ℤˣ) x (paramYPos p)
  rwa [show (-1 : ℤˣ)⁻¹ = (-1 : ℤˣ) by decide, coe_int_paramYPos] at hr

private lemma six_mul_sigma_shift (p : ℕ) {t u : ℤ} (htu : 3 * t = u) (x : ℤ) :
    6 * (t * (x - paramY p) - paramSigma p t) = u * (2 * x - (u + 3) * (p : ℤ) ^ 2) := by
  have hs := two_mul_paramSigma p t; rw [paramY_def] at hs ⊢
  linear_combination -3 * hs + (2 * x - (3 * t + u + 3) * (p : ℤ) ^ 2) * htu

private lemma six_mul_sigma_fwd (p : ℕ) {t u : ℤ} (htu : 3 * t = u) (x : ℤ) :
    6 * (-t * x - paramSigma p t) = u * (-2 * x - (u - 3) * (p : ℤ) ^ 2) := by
  have hs := two_mul_paramSigma p t; rw [paramY_def] at hs
  linear_combination -3 * hs + (-2 * x - (3 * t + u - 3) * (p : ℤ) ^ 2) * htu

private lemma factor_direct_eq_quintuple (p : ℕ+) {x y c a t : ℤ} (h3a : 3 * a = x - (p : ℤ) ^ 2)
    (hy : y = (x + (p : ℤ) ^ 2) + t * paramY p)
    (hE : c + (-t * (x + (p : ℤ) ^ 2) - paramSigma p t) = a) :
    thetaBracket (-1 : ℤˣ) x (paramYPos p) -
        single c 1 * thetaBracket (-1 : ℤˣ) y (paramYPos p) =
      quintupleSeries a (p ^ 2) := by
  have hp2 : (((p ^ 2 : ℕ+) : ℤ)) = (p : ℤ) ^ 2 := by push_cast; rfl
  have hY : paramYPos p = 3 * (p ^ 2) := PNat.eq (by rw [coe_nat_paramYPos]; push_cast; ring)
  rw [LaurentSeries.quintupleSeries_def, ← hY, hp2,
    show 3 * a + (p : ℤ) ^ 2 = x by linarith,
    show 3 * a + 2 * (p : ℤ) ^ 2 = x + (p : ℤ) ^ 2 by linarith,
    hy, thetaBracket_neg_shift_paramSigma, ← mul_assoc, HahnSeries.single_mul_single, mul_one, hE]

private lemma factor_direct_sub_eq_quintuple (p : ℕ+) {x y c a t : ℤ}
    (h3a : 3 * a = x - (p : ℤ) ^ 2) (hy : y = (x + (p : ℤ) ^ 2) - t * paramY p)
    (hE : c + (t * (x + (p : ℤ) ^ 2 - paramY p) - paramSigma p t) = a) :
    thetaBracket (-1 : ℤˣ) x (paramYPos p) -
        single c 1 * thetaBracket (-1 : ℤˣ) y (paramYPos p) =
      quintupleSeries a (p ^ 2) := by
  have hp2 : (((p ^ 2 : ℕ+) : ℤ)) = (p : ℤ) ^ 2 := by push_cast; rfl
  have hY : paramYPos p = 3 * (p ^ 2) := PNat.eq (by rw [coe_nat_paramYPos]; push_cast; ring)
  rw [LaurentSeries.quintupleSeries_def, ← hY, hp2,
    show 3 * a + (p : ℤ) ^ 2 = x by linarith,
    show 3 * a + 2 * (p : ℤ) ^ 2 = x + (p : ℤ) ^ 2 by linarith, hy,
    thetaBracket_neg_sub_shift_paramSigma, ← mul_assoc, HahnSeries.single_mul_single, mul_one, hE]

private lemma factor_reflect_eq_quintuple (p : ℕ+) {x y c a t : ℤ}
    (h3a : 3 * a = 2 * (p : ℤ) ^ 2 - x) (hy : paramY p - y = (4 * (p : ℤ) ^ 2 - x) + t * paramY p)
    (hE : c + (-t * (4 * (p : ℤ) ^ 2 - x) - paramSigma p t) = a) :
    thetaBracket (-1 : ℤˣ) x (paramYPos p) -
        single c 1 * thetaBracket (-1 : ℤˣ) y (paramYPos p) =
      quintupleSeries a (p ^ 2) := by
  have hx4 : paramY p - x + (p : ℤ) ^ 2 = 4 * (p : ℤ) ^ 2 - x := by rw [paramY_def]; ring
  rw [← thetaBracket_reflect_paramYPos p x, ← thetaBracket_reflect_paramYPos p y]
  exact factor_direct_eq_quintuple p (t := t) (by rw [paramY_def]; linarith)
    (by rw [hy, paramY_def]; ring) (by rw [hx4]; exact hE)

private lemma factor_reflect_sub_eq_quintuple (p : ℕ+) {x y c a t : ℤ}
    (h3a : 3 * a = 2 * (p : ℤ) ^ 2 - x) (hy : paramY p - y = (4 * (p : ℤ) ^ 2 - x) - t * paramY p)
    (hE : c + (t * (4 * (p : ℤ) ^ 2 - x - paramY p) - paramSigma p t) = a) :
    thetaBracket (-1 : ℤˣ) x (paramYPos p) -
        single c 1 * thetaBracket (-1 : ℤˣ) y (paramYPos p) =
      quintupleSeries a (p ^ 2) := by
  have hx4 : paramY p - x + (p : ℤ) ^ 2 = 4 * (p : ℤ) ^ 2 - x := by rw [paramY_def]; ring
  rw [← thetaBracket_reflect_paramYPos p x, ← thetaBracket_reflect_paramYPos p y]
  exact factor_direct_sub_eq_quintuple p (t := t) (by rw [paramY_def]; linarith)
    (by rw [hy, paramY_def]; ring) (by rw [hx4]; exact hE)

/-- Termwise factorization of `rComponentTerm` when $p \equiv 1 \pmod{12}$ and
$m \equiv 1 \pmod 3$. -/
theorem rComponentTerm_one_mod_twelve_one (p : ℕ+) (hp12 : (p : ℕ) % 12 = 1) {m n μ : ℤ}
    (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hn3 : (3 : ℤ) ∣ n) (hm3 : m ≡ 1 [ZMOD 3])
    (hμ : 3 * m * μ ≡ 1 [ZMOD (p : ℕ)]) (b κ : ℤ) :
    rComponentTerm p m n b (paramS p m μ) κ =
      single (paramGamma p m b κ) 1 *
        (quintupleSeries ((paramAlpha p m n b κ - (p : ℤ) ^ 2) / 3) (p ^ 2) *
          quintupleSeries ((2 * (p : ℤ) ^ 2 - paramBeta p m n κ) / 3) (p ^ 2)) := by
  set s := paramS p m μ; set α := paramAlpha p m n b κ; set β := paramBeta p m n κ
  obtain ⟨n₀, hn₀⟩ := hn3; set N : ℤ := n₀ * s
  have hns : n * s = 3 * N := by dsimp [N]; rw [hn₀]; ring
  have hs3 := paramS_mod_three hp12 hμ; have hm_rem : m % 3 = 1 := hm3
  obtain ⟨M, hM⟩ : ∃ M : ℤ, m * s = 3 * M + 2 := by
    have hms : (m * s - 2) % 3 = 0 := by rw [Int.sub_emod, Int.mul_emod, hm_rem, hs3]; norm_num
    exact ⟨(m * s - 2) / 3, by linarith [Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hms)]⟩
  have h3a := Int.mul_ediv_cancel' (paramAlpha_sub_sq_ediv_three hp12 hmn ⟨n₀, hn₀⟩ hm3 b κ).1
  have h3a' := Int.mul_ediv_cancel' (two_mul_sq_sub_paramBeta_ediv_three hp12 hmn ⟨n₀, hn₀⟩ hm3 κ).1
  have hp2 : (p : ℕ) % 2 = 1 := by omega
  have h2a := two_mul_paramAlpha hmn b κ; have h2b := two_mul_paramBeta hmn κ
  have hM3 : 3 * (M + 1) = m * s + 1 := by linarith
  rw [rComponentTerm_eq_factored p hns,
    factor_direct_sub_eq_quintuple p (t := M + 1) h3a (by rw [paramY_def, hM]; ring) (by
      linarith [show 6 * (paramXi p m b s κ + (N * (β - paramY p) - paramSigma p N) +
          ((M + 1) * (α + (p : ℤ) ^ 2 - paramY p) - paramSigma p (M + 1))) =
          6 * ((α - (p : ℤ) ^ 2) / 3) by
        linear_combination six_mul_paramXi hp2 hμ b κ + six_mul_sigma_shift p hns.symm β +
          six_mul_sigma_shift p hM3 (α + (p : ℤ) ^ 2) + n * s * h2b + m * s * h2a - 2 * h3a -
          (6 * κ * (p : ℤ) - (p : ℤ) - (p : ℤ) ^ 2 * s) * s * hmn]),
    factor_reflect_sub_eq_quintuple p (t := M + 1) h3a' (by rw [paramY_def, hM]; ring) (by
      linarith [show 6 * (paramDelta p n b s + (N * (α - paramY p) - paramSigma p N) +
          ((M + 1) * (4 * (p : ℤ) ^ 2 - β - paramY p) - paramSigma p (M + 1))) =
          6 * ((2 * (p : ℤ) ^ 2 - β) / 3) by
        linear_combination six_mul_paramDelta hp2 hμ n b + six_mul_sigma_shift p hns.symm α +
          six_mul_sigma_shift p hM3 (4 * (p : ℤ) ^ 2 - β) + n * s * h2a - m * s * h2b -
          2 * h3a' + (p : ℤ) * (1 + (p : ℤ) * s) * s * hmn])]

/-- Termwise factorization of `rComponentTerm` when $p \equiv 1 \pmod{12}$ and
$m \equiv 2 \pmod 3$. -/
theorem rComponentTerm_one_mod_twelve_two (p : ℕ+) (hp12 : (p : ℕ) % 12 = 1) {m n μ : ℤ}
    (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hn3 : (3 : ℤ) ∣ n) (hm3 : m ≡ 2 [ZMOD 3])
    (hμ : 3 * m * μ ≡ 1 [ZMOD (p : ℕ)]) (b κ : ℤ) :
    rComponentTerm p m n b (paramS p m μ) κ =
      single (paramGamma p m b κ) 1 *
        (quintupleSeries ((2 * (p : ℤ) ^ 2 - paramAlpha p m n b κ) / 3) (p ^ 2) *
          quintupleSeries ((paramBeta p m n κ - (p : ℤ) ^ 2) / 3) (p ^ 2)) := by
  set s := paramS p m μ; set α := paramAlpha p m n b κ; set β := paramBeta p m n κ
  obtain ⟨n₀, hn₀⟩ := hn3; set N : ℤ := n₀ * s
  have hns : n * s = 3 * N := by dsimp [N]; rw [hn₀]; ring
  have hs3 := paramS_mod_three hp12 hμ; have hm_rem : m % 3 = 2 := hm3
  obtain ⟨M, hM⟩ : ∃ M : ℤ, m * s = 3 * M + 1 := by
    have hms : (m * s - 1) % 3 = 0 := by rw [Int.sub_emod, Int.mul_emod, hm_rem, hs3]; norm_num
    exact ⟨(m * s - 1) / 3, by linarith [Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hms)]⟩
  have h3a := Int.mul_ediv_cancel'
    (two_mul_sq_sub_paramAlpha_ediv_three hp12 hmn ⟨n₀, hn₀⟩ hm3 b κ).1
  have h3a' := Int.mul_ediv_cancel' (paramBeta_sub_sq_ediv_three hp12 hmn ⟨n₀, hn₀⟩ hm3 κ).1
  have hp2 : (p : ℕ) % 2 = 1 := by omega
  have h2a := two_mul_paramAlpha hmn b κ; have h2b := two_mul_paramBeta hmn κ
  have hM3 : 3 * M = m * s - 1 := by linarith
  rw [rComponentTerm_eq_factored p hns,
    factor_reflect_eq_quintuple p (t := M) h3a (by rw [paramY_def, hM]; ring) (by
      linarith [show 6 * (paramXi p m b s κ + (N * (β - paramY p) - paramSigma p N) +
          (-M * (4 * (p : ℤ) ^ 2 - α) - paramSigma p M)) =
          6 * ((2 * (p : ℤ) ^ 2 - α) / 3) by
        linear_combination six_mul_paramXi hp2 hμ b κ + six_mul_sigma_shift p hns.symm β +
          six_mul_sigma_fwd p hM3 (4 * (p : ℤ) ^ 2 - α) + n * s * h2b + m * s * h2a - 2 * h3a -
          (6 * κ * (p : ℤ) - (p : ℤ) - (p : ℤ) ^ 2 * s) * s * hmn]),
    factor_direct_eq_quintuple p (t := M) h3a' (by rw [paramY_def, hM]; ring) (by
      linarith [show 6 * (paramDelta p n b s + (N * (α - paramY p) - paramSigma p N) +
          (-M * (β + (p : ℤ) ^ 2) - paramSigma p M)) =
          6 * ((β - (p : ℤ) ^ 2) / 3) by
        linear_combination six_mul_paramDelta hp2 hμ n b + six_mul_sigma_shift p hns.symm α +
          six_mul_sigma_fwd p hM3 (β + (p : ℤ) ^ 2) + n * s * h2a - m * s * h2b - 2 * h3a' +
          (p : ℤ) * (1 + (p : ℤ) * s) * s * hmn])]

/-- Formal $p$-dissection of $Q(X^{b m}, X^p) Q(X^{b n}, X^p)$ when $p \equiv 1 \pmod{12}$ and
$m \equiv 1 \pmod 3$. -/
theorem quintuplePairSeries_dissect_one_mod_twelve_one (p : ℕ+) (hp : (p : ℕ).Prime)
    (hp12 : (p : ℕ) % 12 = 1) {m n : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hn3 : (3 : ℤ) ∣ n)
    (hm3 : m ≡ 1 [ZMOD 3]) (b : ℤ) :
    quintuplePairSeries p m n b =
      ∑ k ∈ Finset.range (p : ℕ), single (paramGamma p m b k) 1 *
        (quintupleSeries ((paramAlpha p m n b k - (p : ℤ) ^ 2) / 3) (p ^ 2) *
          quintupleSeries ((2 * (p : ℤ) ^ 2 - paramBeta p m n k) / 3) (p ^ 2)) := by
  obtain ⟨μ, hμ⟩ := exists_mu_modEq hp (by omega) hmn
  rw [quintuplePairSeries_eq_sum_rComponentTerm p hp (by omega) hmn hμ b]
  exact Finset.sum_congr rfl fun k _ ↦ rComponentTerm_one_mod_twelve_one p hp12 hmn hn3 hm3 hμ b k

/-- Formal $p$-dissection of $Q(X^{b m}, X^p) Q(X^{b n}, X^p)$ when $p \equiv 1 \pmod{12}$ and
$m \equiv 2 \pmod 3$. -/
theorem quintuplePairSeries_dissect_one_mod_twelve_two (p : ℕ+) (hp : (p : ℕ).Prime)
    (hp12 : (p : ℕ) % 12 = 1) {m n : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hn3 : (3 : ℤ) ∣ n)
    (hm3 : m ≡ 2 [ZMOD 3]) (b : ℤ) :
    quintuplePairSeries p m n b =
      ∑ k ∈ Finset.range (p : ℕ), single (paramGamma p m b k) 1 *
        (quintupleSeries ((2 * (p : ℤ) ^ 2 - paramAlpha p m n b k) / 3) (p ^ 2) *
          quintupleSeries ((paramBeta p m n k - (p : ℤ) ^ 2) / 3) (p ^ 2)) := by
  obtain ⟨μ, hμ⟩ := exists_mu_modEq hp (by omega) hmn
  rw [quintuplePairSeries_eq_sum_rComponentTerm p hp (by omega) hmn hμ b]
  exact Finset.sum_congr rfl fun k _ ↦ rComponentTerm_one_mod_twelve_two p hp12 hmn hn3 hm3 hμ b k

/-- Formal $r$-component of $Q(X^{b m}, X^p) Q(X^{b n}, X^p)$ when $p \equiv 1 \pmod{12}$,
$m \equiv 1 \pmod 3$, $p \nmid b$, and $3 b \kappa m \equiv r \pmod p$. -/
theorem dissectComponent_one_mod_twelve_one (p : ℕ+) (hp : (p : ℕ).Prime)
    (hp12 : (p : ℕ) % 12 = 1) {m n b r κ : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2)
    (hn3 : (3 : ℤ) ∣ n) (hm3 : m ≡ 1 [ZMOD 3]) (hb : ¬ ((p : ℕ) : ℤ) ∣ b)
    (hκ : 3 * b * κ * m ≡ r [ZMOD (p : ℕ)]) :
    dissectComponent p r (quintuplePairSeries p m n b) =
      single (paramGamma p m b κ) 1 *
        (quintupleSeries ((paramAlpha p m n b κ - (p : ℤ) ^ 2) / 3) (p ^ 2) *
          quintupleSeries ((2 * (p : ℤ) ^ 2 - paramBeta p m n κ) / 3) (p ^ 2)) := by
  obtain ⟨μ, hμ⟩ := exists_mu_modEq hp (by omega) hmn
  rw [dissectComponent_quintuplePairSeries_eq_rComponentTerm p hp (by omega) hmn hμ hb hκ,
    rComponentTerm_one_mod_twelve_one p hp12 hmn hn3 hm3 hμ b κ]

/-- Formal $r$-component of $Q(X^{b m}, X^p) Q(X^{b n}, X^p)$ when $p \equiv 1 \pmod{12}$,
$m \equiv 2 \pmod 3$, $p \nmid b$, and $3 b \kappa m \equiv r \pmod p$. -/
theorem dissectComponent_one_mod_twelve_two (p : ℕ+) (hp : (p : ℕ).Prime)
    (hp12 : (p : ℕ) % 12 = 1) {m n b r κ : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2)
    (hn3 : (3 : ℤ) ∣ n) (hm3 : m ≡ 2 [ZMOD 3]) (hb : ¬ ((p : ℕ) : ℤ) ∣ b)
    (hκ : 3 * b * κ * m ≡ r [ZMOD (p : ℕ)]) :
    dissectComponent p r (quintuplePairSeries p m n b) =
      single (paramGamma p m b κ) 1 *
        (quintupleSeries ((2 * (p : ℤ) ^ 2 - paramAlpha p m n b κ) / 3) (p ^ 2) *
          quintupleSeries ((paramBeta p m n κ - (p : ℤ) ^ 2) / 3) (p ^ 2)) := by
  obtain ⟨μ, hμ⟩ := exists_mu_modEq hp (by omega) hmn
  rw [dissectComponent_quintuplePairSeries_eq_rComponentTerm p hp (by omega) hmn hμ hb hκ,
    rComponentTerm_one_mod_twelve_two p hp12 hmn hn3 hm3 hμ b κ]

/-- Expanded-exponent formal $p$-dissection when $p \equiv 1 \pmod{12}$ and $m \equiv 1 \pmod 3$. -/
theorem quintuplePairSeries_dissect_expanded (p : ℕ+) (hp : (p : ℕ).Prime)
    (hp12 : (p : ℕ) % 12 = 1) {m n : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hn3 : (3 : ℤ) ∣ n)
    (hm3 : m ≡ 1 [ZMOD 3]) (b : ℤ) :
    quintuplePairSeries p m n b =
      ∑ k ∈ Finset.range (p : ℕ),
        single (3 * b * (k : ℤ) * m + (k : ℤ) * (3 * (k : ℤ) - 1) / 2 * (p : ℤ)) 1 *
          (quintupleSeries
              (b * (p : ℤ) + (k : ℤ) * m * (p : ℤ) + ((p : ℤ) - m - n) * (p : ℤ) / 6) (p ^ 2) *
            quintupleSeries
              (-(k : ℤ) * n * (p : ℤ) + ((p : ℤ) - m + n) * (p : ℤ) / 6) (p ^ 2)) := by
  rw [quintuplePairSeries_dissect_one_mod_twelve_one p hp hp12 hmn hn3 hm3 b]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [paramGamma_def, (paramAlpha_sub_sq_ediv_three hp12 hmn hn3 hm3 b k).2.1,
      (two_mul_sq_sub_paramBeta_ediv_three hp12 hmn hn3 hm3 k).2.1]

section DissectAnalytic

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

private lemma hasAbs_single_quintuple_pair {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (p : ℕ+)
    (g a₁ a₂ : ℤ) :
    HasAbsLaurentSum (single g 1 * (quintupleSeries a₁ (p ^ 2) * quintupleSeries a₂ (p ^ 2))) q
      (q ^ g * (quintupleProd (q ^ a₁) (q ^ ((p : ℕ) ^ 2)) *
        quintupleProd (q ^ a₂) (q ^ ((p : ℕ) ^ 2)))) := by
  have h1 := hasAbsLaurentSum_quintupleSeries hq hq0 a₁ (p ^ 2)
  have h2 := hasAbsLaurentSum_quintupleSeries hq hq0 a₂ (p ^ 2)
  rw [show ((p ^ 2 : ℕ+) : ℕ) = (p : ℕ) ^ 2 by push_cast; rfl] at h1 h2
  exact hasAbsLaurentSum_mul hq0 (by simpa using hasAbsLaurentSum_single g 1 q)
    (hasAbsLaurentSum_mul hq0 h1 h2)

/-- Analytic $p$-dissection of $Q(q^{b m}, q^p) Q(q^{b n}, q^p)$ when $p \equiv 1 \pmod{12}$ and
$m \equiv 1 \pmod 3$. -/
theorem quintupleProd_pair_dissect_one_mod_twelve_one {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (p : ℕ+) (hp : (p : ℕ).Prime) (hp12 : (p : ℕ) % 12 = 1) {m n : ℤ}
    (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hn3 : (3 : ℤ) ∣ n) (hm3 : m ≡ 1 [ZMOD 3]) (b : ℤ) :
    quintupleProd (q ^ (b * m)) (q ^ (p : ℕ)) * quintupleProd (q ^ (b * n)) (q ^ (p : ℕ)) =
      ∑ k ∈ Finset.range (p : ℕ), q ^ paramGamma p m b k *
        (quintupleProd (q ^ ((paramAlpha p m n b k - (p : ℤ) ^ 2) / 3)) (q ^ ((p : ℕ) ^ 2)) *
          quintupleProd (q ^ ((2 * (p : ℤ) ^ 2 - paramBeta p m n k) / 3)) (q ^ ((p : ℕ) ^ 2))) :=
  (quintuplePairSeries_dissect_one_mod_twelve_one p hp hp12 hmn hn3 hm3 b ▸
    hasAbsLaurentSum_quintuplePairSeries hq hq0 p m n b).2.unique
      (hasAbsLaurentSum_sum (Finset.range (p : ℕ))
        fun _ _ ↦ hasAbs_single_quintuple_pair hq hq0 p _ _ _).2

/-- Analytic $p$-dissection of $Q(q^{b m}, q^p) Q(q^{b n}, q^p)$ when $p \equiv 1 \pmod{12}$ and
$m \equiv 2 \pmod 3$. -/
theorem quintupleProd_pair_dissect_one_mod_twelve_two {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (p : ℕ+) (hp : (p : ℕ).Prime) (hp12 : (p : ℕ) % 12 = 1) {m n : ℤ}
    (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hn3 : (3 : ℤ) ∣ n) (hm3 : m ≡ 2 [ZMOD 3]) (b : ℤ) :
    quintupleProd (q ^ (b * m)) (q ^ (p : ℕ)) * quintupleProd (q ^ (b * n)) (q ^ (p : ℕ)) =
      ∑ k ∈ Finset.range (p : ℕ), q ^ paramGamma p m b k *
        (quintupleProd (q ^ ((2 * (p : ℤ) ^ 2 - paramAlpha p m n b k) / 3)) (q ^ ((p : ℕ) ^ 2)) *
          quintupleProd (q ^ ((paramBeta p m n k - (p : ℤ) ^ 2) / 3)) (q ^ ((p : ℕ) ^ 2))) :=
  (quintuplePairSeries_dissect_one_mod_twelve_two p hp hp12 hmn hn3 hm3 b ▸
    hasAbsLaurentSum_quintuplePairSeries hq hq0 p m n b).2.unique
      (hasAbsLaurentSum_sum (Finset.range (p : ℕ))
        fun _ _ ↦ hasAbs_single_quintuple_pair hq hq0 p _ _ _).2

/-- Analytic $r$-component evaluation when $p \equiv 1 \pmod{12}$, $m \equiv 1 \pmod 3$,
$p \nmid b$, and $3 b \kappa m \equiv r \pmod p$. -/
theorem tsum_rComponent_one_mod_twelve_one {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (p : ℕ+) (hp : (p : ℕ).Prime) (hp12 : (p : ℕ) % 12 = 1) {m n b r κ : ℤ}
    (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hn3 : (3 : ℤ) ∣ n) (hm3 : m ≡ 1 [ZMOD 3])
    (hb : ¬ ((p : ℕ) : ℤ) ∣ b) (hκ : 3 * b * κ * m ≡ r [ZMOD (p : ℕ)]) :
    (∑' t : ℤ, (coeffA p m n b ((p : ℤ) * t + r) : 𝕜) * q ^ ((p : ℤ) * t + r)) =
      q ^ paramGamma p m b κ *
        (quintupleProd (q ^ ((paramAlpha p m n b κ - (p : ℤ) ^ 2) / 3)) (q ^ ((p : ℕ) ^ 2)) *
          quintupleProd (q ^ ((2 * (p : ℤ) ^ 2 - paramBeta p m n κ) / 3)) (q ^ ((p : ℕ) ^ 2))) := by
  have h1 := hasAbsLaurentSum_dissectComponent p r
    (hasAbsLaurentSum_quintuplePairSeries hq hq0 p m n b)
  simp_rw [coeff_quintuplePairSeries] at h1
  rw [dissectComponent_one_mod_twelve_one p hp hp12 hmn hn3 hm3 hb hκ] at h1
  exact h1.2.unique (hasAbs_single_quintuple_pair hq hq0 p _ _ _).2

/-- Analytic $r$-component evaluation when $p \equiv 1 \pmod{12}$, $m \equiv 2 \pmod 3$,
$p \nmid b$, and $3 b \kappa m \equiv r \pmod p$. -/
theorem tsum_rComponent_one_mod_twelve_two {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (p : ℕ+) (hp : (p : ℕ).Prime) (hp12 : (p : ℕ) % 12 = 1) {m n b r κ : ℤ}
    (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hn3 : (3 : ℤ) ∣ n) (hm3 : m ≡ 2 [ZMOD 3])
    (hb : ¬ ((p : ℕ) : ℤ) ∣ b) (hκ : 3 * b * κ * m ≡ r [ZMOD (p : ℕ)]) :
    (∑' t : ℤ, (coeffA p m n b ((p : ℤ) * t + r) : 𝕜) * q ^ ((p : ℤ) * t + r)) =
      q ^ paramGamma p m b κ *
        (quintupleProd (q ^ ((2 * (p : ℤ) ^ 2 - paramAlpha p m n b κ) / 3)) (q ^ ((p : ℕ) ^ 2)) *
          quintupleProd (q ^ ((paramBeta p m n κ - (p : ℤ) ^ 2) / 3)) (q ^ ((p : ℕ) ^ 2))) := by
  have h1 := hasAbsLaurentSum_dissectComponent p r
    (hasAbsLaurentSum_quintuplePairSeries hq hq0 p m n b)
  simp_rw [coeff_quintuplePairSeries] at h1
  rw [dissectComponent_one_mod_twelve_two p hp hp12 hmn hn3 hm3 hb hκ] at h1
  exact h1.2.unique (hasAbs_single_quintuple_pair hq hq0 p _ _ _).2

/-- Expanded-exponent analytic $p$-dissection when $p \equiv 1 \pmod{12}$ and
$m \equiv 1 \pmod 3$. -/
theorem quintupleProd_pair_dissect_expanded {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (p : ℕ+) (hp : (p : ℕ).Prime) (hp12 : (p : ℕ) % 12 = 1) {m n : ℤ}
    (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hn3 : (3 : ℤ) ∣ n) (hm3 : m ≡ 1 [ZMOD 3]) (b : ℤ) :
    quintupleProd (q ^ (b * m)) (q ^ (p : ℕ)) * quintupleProd (q ^ (b * n)) (q ^ (p : ℕ)) =
      ∑ k ∈ Finset.range (p : ℕ),
        q ^ (3 * b * (k : ℤ) * m + (k : ℤ) * (3 * (k : ℤ) - 1) * (p : ℤ) / 2) *
          (quintupleProd
              (q ^ (b * (p : ℤ) + (k : ℤ) * m * (p : ℤ) + ((p : ℤ) - m - n) * (p : ℤ) / 6))
              (q ^ ((p : ℕ) ^ 2)) *
            quintupleProd
              (q ^ (-(k : ℤ) * n * (p : ℤ) + ((p : ℤ) - m + n) * (p : ℤ) / 6))
              (q ^ ((p : ℕ) ^ 2))) := by
  rw [quintupleProd_pair_dissect_one_mod_twelve_one hq hq0 p hp hp12 hmn hn3 hm3 b]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hd : (2 : ℤ) ∣ (k : ℤ) * (3 * (k : ℤ) - 1) * (p : ℤ) := by
    rw [show (k : ℤ) * (3 * (k : ℤ) - 1) = (k : ℤ) * ((k : ℤ) - 1) + 2 * (k : ℤ) ^ 2 by ring]
    exact dvd_mul_of_dvd_left (dvd_add (Int.even_mul_pred_self _).two_dvd (dvd_mul_right 2 _)) _
  rw [show paramGamma p m b k =
        3 * b * (k : ℤ) * m + (k : ℤ) * (3 * (k : ℤ) - 1) * (p : ℤ) / 2 by
      linarith [two_mul_paramGamma p m b k, Int.mul_ediv_cancel' hd],
    (paramAlpha_sub_sq_ediv_three hp12 hmn hn3 hm3 b k).2.1,
    (two_mul_sq_sub_paramBeta_ediv_three hp12 hmn hn3 hm3 k).2.1]

end DissectAnalytic

/-! ### Part 2: Vanishing in Arithmetic Progressions and $p = 13$ Benchmark -/

private lemma exists_kappa_modEq_of_not_dvd {p : ℕ} (hp : p.Prime) (hp12 : p % 12 = 1)
    {m n b : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hb : ¬ (p : ℤ) ∣ b) (r : ℤ) :
    ∃ κ : ℤ, 3 * b * κ * m ≡ r [ZMOD p] := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hnd3 : ¬ (p : ℤ) ∣ 3 := fun h3 ↦ by
    have hle : p ≤ 3 := Nat.le_of_dvd (by decide) (Int.ofNat_dvd.mp h3); have := hp.ne_one; omega
  have hnd : ¬ (p : ℤ) ∣ 3 * b * m := fun h ↦
    (hpZ.dvd_or_dvd h).elim (fun h3b ↦ (hpZ.dvd_or_dvd h3b).elim hnd3 hb)
      (not_dvd_left_of_sq_add_sq_eq_prime hp hmn)
  obtain ⟨u, v, huv⟩ := (hpZ.coprime_iff_not_dvd.mpr hnd).symm
  exact ⟨u * r, Int.modEq_iff_dvd.mpr ⟨v * r, by linear_combination -r * huv⟩⟩

private lemma quintupleSeries_sq_zero_of_six_mul {p : ℕ+} {x u : ℤ}
    (hx : 6 * x = 6 * ((p : ℤ) ^ 2 * u)) : quintupleSeries (R := ℤ) x (p ^ 2) = 0 :=
  quintupleSeries_eq_zero_of_modEq_zero (Int.modEq_zero_iff_dvd.mpr
    ⟨u, by rw [show (((p ^ 2 : ℕ+) : ℤ)) = (p : ℤ) ^ 2 by push_cast; rfl]; linarith⟩)

/-- Vanishing of $a_{p t + b w}$ and $a_{p t + b (w - 3 b)}$ for all $t \in \mathbb{Z}$ when
$p \equiv 1 \pmod{12}$ is prime, $p = m^2 + n^2$, $3 \mid n$, and $2 w \equiv m + n \pmod p$. -/
theorem coeffA_eq_zero_one_mod_twelve (p : ℕ+) (hp : (p : ℕ).Prime) (hp12 : (p : ℕ) % 12 = 1)
    {m n b w : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hn3 : (3 : ℤ) ∣ n)
    (hw : 2 * w ≡ m + n [ZMOD (p : ℕ)]) (t : ℤ) :
    coeffA p m n b ((p : ℤ) * t + b * w) = 0 ∧
      coeffA p m n b ((p : ℤ) * t + b * (w - 3 * b)) = 0 := by
  by_cases hpb : ((p : ℕ) : ℤ) ∣ b
  · simp [coeffA_def, quintuplePairSeries_eq_zero_of_dvd p m n hpb]
  · have hpZ : Prime ((p : ℕ) : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hpar := two_squares_parity (by omega) hmn
    have hp2 : ((p : ℕ) : ℤ) % 2 = 1 := by omega
    have hp3 : ((p : ℕ) : ℤ) % 3 = 1 := by omega
    obtain ⟨n₀, hn₀⟩ := hn3
    have hcomp_zero (r : ℤ) (hc : dissectComponent p r (quintuplePairSeries p m n b) = 0) :
        coeffA p m n b ((p : ℤ) * t + r) = 0 := by
      rw [coeffA_def]; exact (LaurentSeries.dissectComponent_eq_zero_iff p r _).mp hc t
    constructor <;> apply hcomp_zero
    · obtain ⟨κ, hκ⟩ := exists_kappa_modEq_of_not_dvd hp hp12 hmn hpb (b * w)
      obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp hκ
      obtain ⟨d, hd'⟩ := (hpZ.dvd_or_dvd
        (⟨-c, by linarith⟩ : ((p : ℕ) : ℤ) ∣ b * (3 * κ * m - w))).resolve_left hpb
      have h6km : 6 * κ * m ≡ m + n [ZMOD (p : ℕ)] := by
        have h3 := (Int.modEq_iff_dvd.mpr ⟨-d, by linarith⟩ :
          3 * κ * m ≡ w [ZMOD (p : ℕ)]).mul_left 2
        rw [show 2 * (3 * κ * m) = 6 * κ * m by ring] at h3; exact h3.trans hw
      obtain ⟨K, hK⟩ : ∃ K : ℤ, 6 * (κ * n) - (n - m) = (p : ℤ) * K := by
        obtain ⟨e, he⟩ := Int.modEq_iff_dvd.mp ((h6km.mul_right n).trans
          (Int.modEq_iff_dvd.mpr ⟨-1, by linear_combination hmn⟩ :
            (m + n) * n ≡ m * (n - m) [ZMOD (p : ℕ)]))
        obtain ⟨K, hK⟩ := (hpZ.dvd_or_dvd (⟨-e, by linarith⟩ :
          ((p : ℕ) : ℤ) ∣ m * (6 * κ * n - (n - m)))).resolve_left
            (not_dvd_left_of_sq_add_sq_eq_prime hp hmn)
        exact ⟨K, by linarith⟩
      have hK2 : K % 2 = 1 := by
        have h1 : (6 * (κ * n) - (n - m)) % 2 = 1 := by have := hpar.2; omega
        rw [hK, Int.mul_emod, hp2] at h1; omega
      have hK3 : K % 3 = m % 3 := by
        have h1 : (6 * (κ * n) - (3 * n₀ - m)) % 3 = m % 3 := by omega
        rw [← hn₀, hK, Int.mul_emod, hp3, one_mul, Int.emod_emod] at h1; exact h1
      rcases m_mod_three_dichotomy hp12 hmn ⟨n₀, hn₀⟩ with hm1 | hm2
      · rw [dissectComponent_one_mod_twelve_one p hp hp12 hmn ⟨n₀, hn₀⟩ hm1 hpb hκ]
        have hm_rem : m % 3 = 1 := hm1
        obtain ⟨u, hu⟩ : (6 : ℤ) ∣ 1 - K := six_dvd_of_emod (by omega) (by omega)
        have h3b := Int.mul_ediv_cancel'
          (two_mul_sq_sub_paramBeta_ediv_three hp12 hmn ⟨n₀, hn₀⟩ hm1 κ).1
        rw [quintupleSeries_sq_zero_of_six_mul
          (x := (2 * (p : ℤ) ^ 2 - paramBeta p m n κ) / 3) (u := u) (by
            linear_combination 2 * h3b - two_mul_paramBeta hmn κ - (p : ℤ) * hK +
              (p : ℤ) ^ 2 * hu), mul_zero, mul_zero]
      · rw [dissectComponent_one_mod_twelve_two p hp hp12 hmn ⟨n₀, hn₀⟩ hm2 hpb hκ]
        have hm_rem : m % 3 = 2 := hm2
        obtain ⟨u, hu⟩ : (6 : ℤ) ∣ 1 + K := six_dvd_of_emod (by omega) (by omega)
        have h3b := Int.mul_ediv_cancel'
          (paramBeta_sub_sq_ediv_three hp12 hmn ⟨n₀, hn₀⟩ hm2 κ).1
        rw [quintupleSeries_sq_zero_of_six_mul
          (x := (paramBeta p m n κ - (p : ℤ) ^ 2) / 3) (u := u) (by
            linear_combination 2 * h3b + two_mul_paramBeta hmn κ + (p : ℤ) * hK +
              (p : ℤ) ^ 2 * hu), mul_zero, mul_zero]
    · obtain ⟨κ, hκ⟩ := exists_kappa_modEq_of_not_dvd hp hp12 hmn hpb (b * (w - 3 * b))
      obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp hκ
      obtain ⟨d, hd'⟩ := (hpZ.dvd_or_dvd
        (⟨-c, by linarith⟩ : ((p : ℕ) : ℤ) ∣ b * (3 * κ * m - (w - 3 * b)))).resolve_left hpb
      obtain ⟨K, hK⟩ : ∃ K : ℤ, 6 * b + 6 * (κ * m) - (m + n) = (p : ℤ) * K := by
        have h3 := (Int.modEq_iff_dvd.mpr ⟨-d, by linarith⟩ :
          3 * b + 3 * κ * m ≡ w [ZMOD (p : ℕ)]).mul_left 2
        rw [show 2 * (3 * b + 3 * κ * m) = 6 * b + 6 * κ * m by ring] at h3
        obtain ⟨e, he⟩ := Int.modEq_iff_dvd.mp (h3.trans hw).symm
        exact ⟨e, by linear_combination he⟩
      have hK2 : K % 2 = 1 := by
        have h1 : (6 * b + 6 * (κ * m) - (m + n)) % 2 = 1 := by have := hpar.1; omega
        rw [hK, Int.mul_emod, hp2] at h1; omega
      have hK3 : K % 3 = (-m) % 3 := by
        have h1 : (6 * b + 6 * (κ * m) - (m + 3 * n₀)) % 3 = (-m) % 3 := by omega
        rw [← hn₀, hK, Int.mul_emod, hp3, one_mul, Int.emod_emod] at h1; exact h1
      rcases m_mod_three_dichotomy hp12 hmn ⟨n₀, hn₀⟩ with hm1 | hm2
      · rw [dissectComponent_one_mod_twelve_one p hp hp12 hmn ⟨n₀, hn₀⟩ hm1 hpb hκ]
        have hm_rem : m % 3 = 1 := hm1
        obtain ⟨u, hu⟩ : (6 : ℤ) ∣ 1 + K := six_dvd_of_emod (by omega) (by omega)
        have h3a := Int.mul_ediv_cancel'
          (paramAlpha_sub_sq_ediv_three hp12 hmn ⟨n₀, hn₀⟩ hm1 b κ).1
        rw [quintupleSeries_sq_zero_of_six_mul
          (x := (paramAlpha p m n b κ - (p : ℤ) ^ 2) / 3) (u := u) (by
            linear_combination 2 * h3a + two_mul_paramAlpha hmn b κ + (p : ℤ) * hK +
              (p : ℤ) ^ 2 * hu), zero_mul, mul_zero]
      · rw [dissectComponent_one_mod_twelve_two p hp hp12 hmn ⟨n₀, hn₀⟩ hm2 hpb hκ]
        have hm_rem : m % 3 = 2 := hm2
        obtain ⟨u, hu⟩ : (6 : ℤ) ∣ 1 - K := six_dvd_of_emod (by omega) (by omega)
        have h3a := Int.mul_ediv_cancel'
          (two_mul_sq_sub_paramAlpha_ediv_three hp12 hmn ⟨n₀, hn₀⟩ hm2 b κ).1
        rw [quintupleSeries_sq_zero_of_six_mul
          (x := (2 * (p : ℤ) ^ 2 - paramAlpha p m n b κ) / 3) (u := u) (by
            linear_combination 2 * h3a - two_mul_paramAlpha hmn b κ - (p : ℤ) * hK +
              (p : ℤ) ^ 2 * hu), zero_mul, mul_zero]

/-- Concrete vanishing of $a_{13 t + 6}$ and $a_{13 t + 9}$ for $p = 13 = 2^2 + 3^2$ and $b = 5$. -/
theorem coeffA_p13_vanishing (t : ℤ) :
    coeffA 13 2 3 5 (13 * t + 6) = 0 ∧ coeffA 13 2 3 5 (13 * t + 9) = 0 := by
  have h1 := (coeffA_eq_zero_one_mod_twelve 13 (by decide) (by decide)
    (m := 2) (n := 3) (b := 5) (w := 9) (by decide) (by decide) (by decide) (t - 3)).1
  have h2 := (coeffA_eq_zero_one_mod_twelve 13 (by decide) (by decide)
    (m := 2) (n := 3) (b := 5) (w := 9) (by decide) (by decide) (by decide) (t + 3)).2
  rw [show ((13 : ℕ+) : ℤ) * (t - 3) + 5 * 9 = 13 * t + 6 by push_cast; ring] at h1
  rw [show ((13 : ℕ+) : ℤ) * (t + 3) + 5 * (9 - 3 * 5) = 13 * t + 9 by push_cast; ring] at h2
  exact ⟨h1, h2⟩

private lemma coeff_quintuple_13_neg {x a : ℤ} (hx : 0 ≤ x) (hx15 : x ≤ 15) (ha0 : a < 0)
    (ha2 : a < 65 - 5 * x) :
    (quintupleSeries (R := ℤ) x 13).coeff a =
      (if 26 - 3 * x = a then 1 else 0) - (if 13 - 2 * x = a then 1 else 0) := by
  rw [LaurentSeries.coeff_quintupleSeries_eq_finsum,
    finsum_eq_sum_of_support_subset _ (s := ({-1} : Finset ℤ))]
  · rw [Finset.sum_singleton,
      show ((13 : ℕ+) : ℤ) * ((-1 : ℤ) * (3 * (-1) - 1) / 2) + 3 * (-1) * x = 26 - 3 * x by
        push_cast; ring,
      show ((13 : ℕ+) : ℤ) * ((-1 : ℤ) * (3 * (-1) - 1) / 2) + (3 * (-1) + 1) * x +
        (-1) * ((13 : ℕ+) : ℤ) = 13 - 2 * x by push_cast; ring]
  · intro k hk; rw [Function.mem_support] at hk; rw [Finset.mem_coe, Finset.mem_singleton]
    by_contra hne; apply hk
    have hd : (2 : ℤ) ∣ k * (3 * k - 1) := by
      rw [show k * (3 * k - 1) = k * (k - 1) + 2 * k ^ 2 by ring]
      exact dvd_add (Int.even_mul_pred_self k).two_dvd (dvd_mul_right 2 _)
    have hp := Int.mul_ediv_cancel' hd; have h13 : ((13 : ℕ+) : ℤ) = 13 := rfl
    have hne1 : ((13 : ℕ+) : ℤ) * (k * (3 * k - 1) / 2) + 3 * k * x ≠ a := by
      rw [h13]; rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := mul_nonneg (show 0 ≤ -k - 2 by omega) (show 0 ≤ -39 * k + 1 by omega)
        have := mul_nonneg (show 0 ≤ -6 * k by omega) (show 0 ≤ 15 - x by omega); nlinarith
      · have hkp : 0 ≤ k * (3 * k - 1) := by
          rcases eq_or_lt_of_le (show 0 ≤ k by omega) with rfl | _ <;> nlinarith
        nlinarith
    have hne2 : ((13 : ℕ+) : ℤ) * (k * (3 * k - 1) / 2) + (3 * k + 1) * x +
        k * ((13 : ℕ+) : ℤ) ≠ a := by
      rw [h13]; rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := mul_nonneg (show 0 ≤ -k - 2 by omega) (show 0 ≤ -39 * k - 25 by omega)
        have := mul_nonneg (show 0 ≤ 6 * (-k - 2) by omega) (show 0 ≤ 15 - x by omega); nlinarith
      · have hkp : 0 ≤ k * (3 * k - 1) := by
          rcases eq_or_lt_of_le (show 0 ≤ k by omega) with rfl | _ <;> nlinarith
        nlinarith
    rw [ite_eq_right hne1, ite_eq_right hne2, sub_self]

/-- Explicit negative-degree coefficient $a_{-26} = -1$ for $p = 13, m = 2, n = 3, b = 5$. -/
theorem coeffA_p13_neg_twenty_six : coeffA 13 2 3 5 (-26) = -1 := by
  have hs10 : ∀ u : ℤ, (quintupleSeries (R := ℤ) 10 13).coeff u ≠ 0 → -7 ≤ u := fun u hu ↦ by
    by_contra hlt; apply hu
    rw [coeff_quintuple_13_neg (by decide) (by decide) (by omega) (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), sub_self]
  have hs15 : ∀ v : ℤ, (quintupleSeries (R := ℤ) 15 13).coeff v ≠ 0 → -19 ≤ v := fun v hv ↦ by
    by_contra hlt; apply hv
    rw [coeff_quintuple_13_neg (by decide) (by decide) (by omega) (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), sub_self]
  rw [coeffA_def, quintuplePairSeries_def, show (5 : ℤ) * 2 = 10 by decide,
    show (5 : ℤ) * 3 = 15 by decide,
    LaurentSeries.coeff_mul_eq_sum_Icc _ _ (-7) (-19) (-26) hs10 hs15,
    show Finset.Icc (-7 : ℤ) (-26 - -19) = {-7} by decide, Finset.sum_singleton,
    show (-26 : ℤ) - -7 = -19 by decide,
    coeff_quintuple_13_neg (x := 10) (by decide) (by decide) (by decide) (by decide),
    coeff_quintuple_13_neg (x := 15) (by decide) (by decide) (by decide) (by decide)]
  decide

/-- Witness that $Q(q^{10}, q^{13}) Q(q^{15}, q^{13})$ has negative-degree terms and differs from
the unilateral sum $\sum_{t = 0}^\infty a_t q^t$ on $0 < \lVert q \rVert < 1$. -/
theorem exists_neg_coeffA_p13_ne_zero :
    (∃ t : ℤ, t < 0 ∧ coeffA 13 2 3 5 t ≠ 0) ∧
      ∃ q : ℂ, 0 < ‖q‖ ∧ ‖q‖ < 1 ∧
        quintupleProd (q ^ (10 : ℤ)) (q ^ 13) * quintupleProd (q ^ (15 : ℤ)) (q ^ 13) ≠
          ∑' t : ℕ, (coeffA 13 2 3 5 t : ℂ) * q ^ t := by
  refine ⟨⟨-26, by decide, by rw [coeffA_p13_neg_twenty_six]; decide⟩, ?_⟩
  by_contra hall; push Not at hall
  let Fpos : ℤ⸨X⸩ := PowerSeries.mk fun n : ℕ ↦ coeffA 13 2 3 5 n
  have hbil : ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < 1 →
      HasAbsLaurentSum (quintuplePairSeries 13 2 3 5) q
        (quintupleProd (q ^ (10 : ℤ)) (q ^ 13) * quintupleProd (q ^ (15 : ℤ)) (q ^ 13)) :=
    fun q hq0 hq ↦ by
      simpa [show (5 : ℤ) * 2 = 10 by decide, show (5 : ℤ) * 3 = 15 by decide] using
        hasAbsLaurentSum_quintuplePairSeries hq (norm_pos_iff.mp hq0) 13 2 3 5
  have huni : ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < 1 →
      HasAbsLaurentSum Fpos q
        (quintupleProd (q ^ (10 : ℤ)) (q ^ 13) * quintupleProd (q ^ (15 : ℤ)) (q ^ 13)) := by
    intro q hq0 hq
    have hnormN : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n (PowerSeries.mk fun k : ℕ ↦
        coeffA 13 2 3 5 k) : ℤ) : ℂ) * q ^ n‖ :=
      ((hbil q hq0 hq).1.comp_injective Nat.cast_injective).congr fun n ↦ by
        simp [Function.comp_apply, coeff_quintuplePairSeries, zpow_natCast]
    have hsumN := hnormN.of_norm.hasSum
    rw [show (∑' n : ℕ, ((PowerSeries.coeff n (PowerSeries.mk fun k : ℕ ↦
        coeffA 13 2 3 5 k) : ℤ) : ℂ) * q ^ n) =
      quintupleProd (q ^ (10 : ℤ)) (q ^ 13) * quintupleProd (q ^ (15 : ℤ)) (q ^ 13) by
      simp_rw [PowerSeries.coeff_mk]; exact (hall q hq0 hq).symm] at hsumN
    exact QSeries.hasAbsLaurentSum_coe_powerSeries _ hnormN hsumN
  have hc := congrArg (fun f : ℤ⸨X⸩ ↦ f.coeff (-26))
    (QSeries.eq_of_hasAbsLaurentSum_complex hbil huni)
  have hF0 : Fpos.coeff (-26) = 0 := by
    dsimp [Fpos]; rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
    rintro ⟨n, hn⟩; simp at hn
  rw [coeff_quintuplePairSeries, coeffA_p13_neg_twenty_six, hF0] at hc
  exact absurd hc (by decide)

end Papers.arxiv_2603_04666
