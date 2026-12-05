module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. G. Walsh, "On an elementary method for
   solving $Ax^4-By^2=1$", arXiv:2603.05809, https://arxiv.org/abs/2603.05809v1, DOI:
   https://doi.org/10.7169/facm/251013-23-12. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: P. G. Walsh,
"On an elementary method for solving $Ax^4-By^2=1$", arXiv:2603.05809 (2026-03-06 e-print),
https://arxiv.org/abs/2603.05809v1, DOI: 10.7169/facm/251013-23-12. Original paper copyright
(c) 2026 P. G. Walsh, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2603_05809/README.md.
-/

public import Papers.arxiv_2603_05809.Sequence

import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Tactic.FinCases
import Papers.arxiv_2603_05809.FactorBase
import Papers.arxiv_2603_05809.MainCase

/-!
# Completion of the Proof of Bumby's Theorem (`arXiv:2603.05809`, Section 2.3)

This module formalizes Section 2.3 (`lines 240–246`) and deduces Bumby's 1967 theorem characterizing
all positive integer solutions to $3 x^4 - 2 y^2 = 1$:
- `Papers.arxiv_2603_05809.gcd_seqP_two_three_factor_dvd_three`: for every odd $k \in \mathbb{Z}$,
  $\gcd(P_k(2), 3 P_k(2)^2 + 6 Q_k(2)^2) \mid 3$.
- `Papers.arxiv_2603_05809.seqP_two_eq_sq_iff_of_odd`: for every odd $n \in \mathbb{Z}$, $P_n(2)$
  is a square if and only if $n \in \{1, -1, 3, -3\}$.
- `Papers.arxiv_2603_05809.three_mul_pow_four_sub_two_mul_sq_eq_one_iff` (**Bumby's Theorem**):
  for positive integers $x \ge 1$ and $y \ge 1$, $3 x^4 - 2 y^2 = 1$ if and only if
  $(x, y) = (1, 1)$ or $(x, y) = (3, 11)$.

## Source correspondence

- `bumbyness.tex`:
  - Section 2.3 (`lines 242–246`): `Papers.arxiv_2603_05809.gcd_seqP_two_three_factor_dvd_three`,
    `Papers.arxiv_2603_05809.not_isSquare_seqP_three_mod_840`,
    `Papers.arxiv_2603_05809.not_isSquare_seqP_neg_one_mod_840`,
    `Papers.arxiv_2603_05809.not_isSquare_seqP_neg_three_mod_840`.
  - Section 1 (`line 165`) & Section 2.1 (`lines 182–184`):
    `Papers.arxiv_2603_05809.seqP_two_eq_sq_iff_of_odd`,
    `Papers.arxiv_2603_05809.three_mul_pow_four_sub_two_mul_sq_eq_one_iff`.
-/

public section

namespace Papers.arxiv_2603_05809

section SectionTwoThree

/-- Common-divisor bound: for every odd integer $k \in \mathbb{Z}$,
$\gcd(P_k(2), 3 P_k(2)^2 + 6 Q_k(2)^2) \mid 3$. -/
theorem gcd_seqP_two_three_factor_dvd_three {k : ℤ} (hk : Odd k) :
    (Int.gcd (seqP 2 k) (3 * seqP 2 k ^ 2 + 6 * seqQ 2 k ^ 2) : ℤ) ∣ 3 := by
  have hpell : 3 * seqP 2 k ^ 2 - 2 * seqQ 2 k ^ 2 = 1 := seq_pell_odd 2 hk
  set g : ℤ := (Int.gcd (seqP 2 k) (3 * seqP 2 k ^ 2 + 6 * seqQ 2 k ^ 2) : ℤ)
  have hgP : g ∣ seqP 2 k := Int.gcd_dvd_left _ _
  have hgF : g ∣ 3 * seqP 2 k ^ 2 + 6 * seqQ 2 k ^ 2 := Int.gcd_dvd_right _ _
  have hgQ2 : g ∣ 6 * seqQ 2 k ^ 2 := by
    have hsub : 6 * seqQ 2 k ^ 2 =
        (3 * seqP 2 k ^ 2 + 6 * seqQ 2 k ^ 2) - 3 * seqP 2 k * seqP 2 k := by ring
    rw [hsub]
    exact dvd_sub hgF (dvd_mul_of_dvd_right hgP _)
  have hg3 : g ∣ 3 * (2 * seqQ 2 k ^ 2) := by
    simpa [show 3 * (2 * seqQ 2 k ^ 2) = 6 * seqQ 2 k ^ 2 by ring] using hgQ2
  have hg3_eq : (3 : ℤ) = 3 * (3 * seqP 2 k ^ 2) - 3 * (2 * seqQ 2 k ^ 2) := by
    linear_combination -3 * hpell
  have hgP2 : g ∣ 3 * (3 * seqP 2 k ^ 2) := by
    rw [show 3 * (3 * seqP 2 k ^ 2) = (9 * seqP 2 k) * seqP 2 k by ring]
    exact dvd_mul_of_dvd_right hgP _
  rw [hg3_eq]
  exact dvd_sub hgP2 hg3

private lemma zmod8_sq_cases (x : ZMod 8) : x ^ 2 = 0 ∨ x ^ 2 = 1 ∨ x ^ 2 = 4 := by
  fin_cases x <;> decide

private lemma not_seqP_eq_three_mul_sq {k : ℤ} (hk : Odd k) (u : ℤ) :
    seqP 2 k ≠ 3 * u ^ 2 := by
  intro heq
  have hmod8 : seqP 2 k % 8 = 1 := seqP_two_odd_emod_eight hk
  have h1 : (seqP 2 k : ZMod 8) = 1 := by
    rw [← Int.emod_add_mul_ediv (seqP 2 k) 8, hmod8]
    push_cast
    have h8 : (8 : ZMod 8) = 0 := by decide
    rw [h8]
    ring
  have h3u : (3 * (u : ZMod 8) ^ 2 : ZMod 8) = 1 := by
    have hz := congrArg (Int.cast (R := ZMod 8)) heq
    push_cast at hz
    exact hz.symm.trans h1
  rcases zmod8_sq_cases (u : ZMod 8) with h | h | h <;> rw [h] at h3u <;>
    exact absurd h3u (by decide)

private lemma isSquare_of_mul_eq_sq_of_coprime {A B x : ℤ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : A * B = x ^ 2) (hcop : Int.gcd A B = 1) :
    IsSquare A := by
  rcases eq_or_ne A 0 with rfl | hA0
  · exact ⟨0, by ring⟩
  rcases eq_or_ne B 0 with rfl | hB0
  · have hA1 : A.gcd 0 = A.natAbs := Int.gcd_zero_right A
    rw [hA1] at hcop
    have : A = 1 := by omega
    subst this
    exact ⟨1, by ring⟩
  have hx0 : x ≠ 0 := by
    intro hx
    rw [hx, zero_pow two_ne_zero, mul_eq_zero] at hAB
    exact hAB.elim hA0 hB0
  have hmul_nat : A.natAbs * B.natAbs = x.natAbs ^ 2 := by
    zify
    rw [abs_of_nonneg hA, abs_of_nonneg hB, ← abs_pow, abs_of_nonneg (sq_nonneg x), hAB]
  have hcop_nat : Nat.Coprime A.natAbs B.natAbs := hcop
  have hsq_nat : IsSquare (A.natAbs * B.natAbs) := ⟨x.natAbs, by rw [← sq, hmul_nat]⟩
  have hsqA_nat : IsSquare A.natAbs := by
    rw [Nat.isSquare_iff_even_factorization]
    intro p hp
    have hev_prod : Even ((A.natAbs * B.natAbs).factorization p) :=
      (Nat.isSquare_iff_even_factorization.mp hsq_nat) p hp
    rw [Nat.factorization_mul (Int.natAbs_ne_zero.mpr hA0) (Int.natAbs_ne_zero.mpr hB0),
      Finsupp.coe_add, Pi.add_apply] at hev_prod
    by_cases hpA : p ∣ A.natAbs
    · have hpB : ¬ p ∣ B.natAbs := fun hB_dvd ↦ hp.not_dvd_one (hcop_nat ▸ Nat.dvd_gcd hpA hB_dvd)
      rw [Nat.factorization_eq_zero_of_not_dvd hpB, add_zero] at hev_prod
      exact hev_prod
    · rw [Nat.factorization_eq_zero_of_not_dvd hpA]
      exact Even.zero
  rcases hsqA_nat with ⟨u, hu⟩
  refine ⟨u, ?_⟩
  zify at hu
  rw [abs_of_nonneg hA] at hu
  exact hu

private lemma eq_sq_or_three_mul_sq_of_mul_eq_sq {A B x : ℤ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : A * B = x ^ 2)
    (hgcd : (Int.gcd A B : ℤ) ∣ 3) :
    (∃ u : ℤ, A = u ^ 2) ∨ (∃ u : ℤ, A = 3 * u ^ 2) := by
  have hgcd_pos : 0 < Int.gcd A B := by
    by_contra h0
    have hz : Int.gcd A B = 0 := by omega
    simp [hz] at hgcd
  have hgcd_le : (Int.gcd A B : ℤ) ≤ 3 := Int.le_of_dvd (by decide) hgcd
  rcases (show Int.gcd A B = 1 ∨ Int.gcd A B = 3 by
      have hdiv : Int.gcd A B ∣ 3 := by exact_mod_cast hgcd
      rcases (Nat.dvd_prime Nat.prime_three).mp hdiv with h1 | h3
      · exact Or.inl h1
      · exact Or.inr h3) with h1 | h3
  · left
    have hsqA : IsSquare A := isSquare_of_mul_eq_sq_of_coprime hA hB hAB h1
    rcases hsqA with ⟨u, rfl⟩
    exact ⟨u, by ring⟩
  · right
    have h3A : (3 : ℤ) ∣ A := by
      rw [← show ((Int.gcd A B : ℕ) : ℤ) = 3 by exact_mod_cast h3]
      exact Int.gcd_dvd_left A B
    have h3B : (3 : ℤ) ∣ B := by
      rw [← show ((Int.gcd A B : ℕ) : ℤ) = 3 by exact_mod_cast h3]
      exact Int.gcd_dvd_right A B
    obtain ⟨A', rfl⟩ := h3A
    obtain ⟨B', rfl⟩ := h3B
    have hcop_AB : Int.gcd A' B' = 1 := by
      have hmul := Int.gcd_mul_left 3 A' B'
      rw [h3] at hmul
      have h3nat : (3 : ℤ).natAbs = 3 := by decide
      rw [h3nat] at hmul
      omega
    have h3x : (3 : ℤ) ∣ x ^ 2 := ⟨A' * B' * 3, by linear_combination -hAB⟩
    have h3x' : (3 : ℤ) ∣ x := Int.Prime.dvd_pow' Nat.prime_three h3x
    obtain ⟨x', rfl⟩ := h3x'
    have hAB' : A' * B' = x' ^ 2 := by
      have h9 : 9 * (A' * B') = 9 * x' ^ 2 := by linear_combination hAB
      exact mul_left_cancel₀ (by norm_num) h9
    have hsqA' : IsSquare A' :=
      isSquare_of_mul_eq_sq_of_coprime (by omega) (by omega) hAB' hcop_AB
    rcases hsqA' with ⟨u, rfl⟩
    exact ⟨u, by ring⟩

/-- Elimination of the congruence class $n \equiv 3 \pmod{840}$ with $n \ne 3$:
$P_n(2)$ is not a square. -/
theorem not_isSquare_seqP_three_mod_840 {n : ℤ} (hmod : n ≡ 3 [ZMOD 840]) (hne : n ≠ 3) :
    ¬ IsSquare (seqP 2 n) := by
  rintro ⟨x, hx⟩
  have hn_dvd3 : (3 : ℤ) ∣ n := by
    have hdiff : (840 : ℤ) ∣ n - 3 := Int.modEq_iff_dvd.mp hmod.symm
    obtain ⟨m, hm⟩ := hdiff
    exact ⟨1 + 280 * m, by linarith⟩
  obtain ⟨k, hk_eq⟩ := hn_dvd3
  have hk_mod : k ≡ 1 [ZMOD 280] := by
    have hdiff : (840 : ℤ) ∣ 3 * k - 3 := by
      rw [← hk_eq]
      exact Int.modEq_iff_dvd.mp hmod.symm
    obtain ⟨m, hm⟩ := hdiff
    exact Int.modEq_iff_dvd.mpr ⟨-m, by linarith⟩
  have hk_odd : Odd k := by
    have hk2 : k % 280 = 1 % 280 := hk_mod
    exact Int.odd_iff.mpr (by omega)
  have hk_ne : k ≠ 1 := by
    intro h1
    apply hne
    rw [hk_eq, h1, mul_one]
  have htrip : seqP 2 n = seqP 2 k * (3 * seqP 2 k ^ 2 + 6 * seqQ 2 k ^ 2) := by
    rw [hk_eq]
    exact seqP_two_three_mul_eq hk_odd
  have hAB : seqP 2 k * (3 * seqP 2 k ^ 2 + 6 * seqQ 2 k ^ 2) = x ^ 2 := by
    rw [← htrip, hx]
    ring
  have hA_nonneg : 0 ≤ seqP 2 k := by linarith [one_le_seqP (by omega : (1 : ℤ) ≤ 2) k]
  have hB_nonneg : 0 ≤ 3 * seqP 2 k ^ 2 + 6 * seqQ 2 k ^ 2 := by positivity
  rcases eq_sq_or_three_mul_sq_of_mul_eq_sq hA_nonneg hB_nonneg hAB
      (gcd_seqP_two_three_factor_dvd_three hk_odd) with ⟨u, hu⟩ | ⟨u, hu⟩
  · have hk_sq : IsSquare (seqP 2 k) := ⟨u, by linear_combination hu⟩
    rcases modEq_840_of_odd_of_seqP_eq_sq hk_odd hu with h1 | hneg1 | h3 | hneg3
    · exact not_isSquare_seqP_one_mod_840 h1 hk_ne hk_sq
    · rw [Int.ModEq] at hk_mod hneg1
      omega
    · rw [Int.ModEq] at hk_mod h3
      omega
    · rw [Int.ModEq] at hk_mod hneg3
      omega
  · exact not_seqP_eq_three_mul_sq hk_odd u hu

/-- Elimination of the congruence class $n \equiv -1 \pmod{840}$ with $n \ne -1$:
$P_n(2)$ is not a square. -/
theorem not_isSquare_seqP_neg_one_mod_840 {n : ℤ} (hmod : n ≡ -1 [ZMOD 840]) (hne : n ≠ -1) :
    ¬ IsSquare (seqP 2 n) := by
  rw [← seqP_neg]
  have hmod' : -n ≡ 1 [ZMOD 840] := by simpa using hmod.neg
  exact not_isSquare_seqP_one_mod_840 hmod' (by omega)

/-- Elimination of the congruence class $n \equiv -3 \pmod{840}$ with $n \ne -3$:
$P_n(2)$ is not a square. -/
theorem not_isSquare_seqP_neg_three_mod_840 {n : ℤ} (hmod : n ≡ -3 [ZMOD 840]) (hne : n ≠ -3) :
    ¬ IsSquare (seqP 2 n) := by
  rw [← seqP_neg]
  have hmod' : -n ≡ 3 [ZMOD 840] := by simpa using hmod.neg
  exact not_isSquare_seqP_three_mod_840 hmod' (by omega)

/-- Complete characterization of odd indices $n \in \mathbb{Z}$ for which $P_n(2)$ is a square:
$P_n(2) = x^2$ for odd $n \in \mathbb{Z}$ if and only if $n \in \{1, -1, 3, -3\}$. -/
theorem seqP_two_eq_sq_iff_of_odd {n : ℤ} (hn : Odd n) :
    IsSquare (seqP 2 n) ↔ n = 1 ∨ n = -1 ∨ n = 3 ∨ n = -3 := by
  constructor
  · rintro ⟨x, hx⟩
    have hsq : seqP 2 n = x ^ 2 := by linear_combination hx
    have hIs : IsSquare (seqP 2 n) := ⟨x, hx⟩
    rcases modEq_840_of_odd_of_seqP_eq_sq hn hsq with h1 | hneg1 | h3 | hneg3
    · left
      by_contra hne
      exact not_isSquare_seqP_one_mod_840 h1 hne hIs
    · right; left
      by_contra hne
      exact not_isSquare_seqP_neg_one_mod_840 hneg1 hne hIs
    · right; right; left
      by_contra hne
      exact not_isSquare_seqP_three_mod_840 h3 hne hIs
    · right; right; right
      by_contra hne
      exact not_isSquare_seqP_neg_three_mod_840 hneg3 hne hIs
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨1, by norm_num⟩
    · exact ⟨1, by rw [seqP_neg]; norm_num⟩
    · exact ⟨3, by norm_num⟩
    · exact ⟨3, by rw [seqP_neg]; norm_num⟩

/-- Characterization of positive integer solutions to Bumby's quartic equation: the only
positive integers $(x, y)$ with $x \ge 1$ and $y \ge 1$ satisfying $3 x^4 - 2 y^2 = 1$ are
$(1, 1)$ and $(3, 11)$. -/
theorem three_mul_pow_four_sub_two_mul_sq_eq_one_iff {x y : ℤ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    3 * x ^ 4 - 2 * y ^ 2 = 1 ↔ (x = 1 ∧ y = 1) ∨ (x = 3 ∧ y = 11) := by
  constructor
  · intro hxy
    obtain ⟨n, hn_odd, _, hx2, hy_eq⟩ :=
      bumby_quartic_pos_iff_exists_seq.mp ⟨hx, hy, hxy⟩
    have hIs : IsSquare (seqP 2 (n : ℤ)) := ⟨x, by linear_combination -hx2⟩
    have hn_Z_odd : Odd (n : ℤ) := by
      rcases hn_odd with ⟨m, rfl⟩
      exact ⟨m, by push_cast; ring⟩
    rcases (seqP_two_eq_sq_iff_of_odd hn_Z_odd).mp hIs with h1 | hneg1 | h3 | hneg3
    · have hn1 : n = 1 := by omega
      subst hn1
      simp only [Nat.cast_one, seqP_one, seqQ_one] at hx2 hy_eq
      left
      exact ⟨by nlinarith, hy_eq⟩
    · omega
    · have hn3 : n = 3 := by omega
      subst hn3
      simp only [Nat.cast_ofNat, seqP_three, seqQ_three] at hx2 hy_eq
      right
      exact ⟨by nlinarith, by linarith⟩
    · omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

end SectionTwoThree

end Papers.arxiv_2603_05809
