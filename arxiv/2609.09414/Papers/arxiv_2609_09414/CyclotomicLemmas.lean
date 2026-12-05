module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Abdollahi, J. Bagherian, F. Jafari, M.
   Khatami, Z. Shokoohi, R. Sobhani, "Existence of regular sets in circulant quartic graphs: a
   complete characterization", arXiv:2609.09414v2, https://arxiv.org/abs/2609.09414v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Cyclotomic Root-Sum Nonvanishing Lemmas

This module formalizes the prime-power cyclotomic polynomial identities, minimal-polynomial
divisibility criteria, modular exponent congruence lemmas, and cyclotomic root-sum nonvanishing
lemmas used to analyze circulant quartic graphs in
`submission_revised_v7.tex` (`arXiv:2609.09414v2`).

## Main declarations

- **Prime-power cyclotomic formula and coefficient rigidity** (underlying `\label{lem:zerosum}`):
  - `Papers.arxiv_2609_09414.cyclotomic_prime_pow_eq_geom_sum_nat`
  - `Papers.arxiv_2609_09414.cyclotomic_dvd_int_of_aeval_zero` and
    `Papers.arxiv_2609_09414.cyclotomic_prime_pow_dvd_of_aeval_zero`
  - `Papers.arxiv_2609_09414.coeff_cyclotomic_prime_pow_mul_eq_coeff_zero` and
    `Papers.arxiv_2609_09414.coeff_prime_pow_sum_eq_of_cyclotomic_mul`
  - `Papers.arxiv_2609_09414.neg_add_sum_pow_ne_zero_of_isPrimitiveRoot_prime_pow`
- **Modular exponent congruences**:
  - `Papers.arxiv_2609_09414.modEq_prime_pow_ne_zero_of_not_dvd`
  - `Papers.arxiv_2609_09414.modEq_prime_pow_ne_of_not_dvd_of_dvd` and
    `Papers.arxiv_2609_09414.modEq_prime_pow_pairwise_ne_of_not_dvd_of_dvd`
- **Prime `2` root sums** (supporting `\label{prop:p2}`):
  - `Papers.arxiv_2609_09414.two_add_two_mul_pow_ne_zero_of_isPrimitiveRoot_two_pow`
  - `Papers.arxiv_2609_09414.add_sum_four_pow_mul_ne_zero_of_odd`
  - `Papers.arxiv_2609_09414.add_paired_pow_ne_zero_of_odd_odd`,
    `Papers.arxiv_2609_09414.two_add_paired_pow_ne_zero_of_odd_four_dvd`, and
    `Papers.arxiv_2609_09414.neg_two_add_paired_pow_ne_zero_of_odd_mod_four_eq_two`
- **Prime `3` root sums** (supporting `\label{prop:podd}`):
  - `Papers.arxiv_2609_09414.add_sum_four_pow_ne_zero_of_isPrimitiveRoot_three_pow`
  - `Papers.arxiv_2609_09414.two_add_two_mul_pow_ne_zero_of_modEq_three_pow`
- **Prime `5` root sums** (supporting `\label{prop:podd}`):
  - `Papers.arxiv_2609_09414.add_sum_four_pow_ne_zero_of_isPrimitiveRoot_five_pow`
  - `Papers.arxiv_2609_09414.add_sum_four_pow_ne_zero_of_not_injective_five_pow`
  - `Papers.arxiv_2609_09414.rem_lan_root_sum`
  - `Papers.arxiv_2609_09414.cor_lemb_7`, `Papers.arxiv_2609_09414.lemb_7`, and
    `Papers.arxiv_2609_09414.lemb_8`

## Source correspondence

- `submission_revised_v7.tex`:
  supporting cyclotomic divisibility, coefficient rigidity, modular index congruences, and
  root-sum nonvanishing infrastructure for `\label{lem:zerosum}`, and
  `\label{prop:podd}`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_09414

open Polynomial

/-! ### Prime-power cyclotomic formula and coefficient rigidity -/

/-- For a prime `p` and `0 < α`, the `p ^ α`-th cyclotomic polynomial over any commutative ring
`R` is the geometric sum `∑ i ∈ Finset.range p, X ^ (i * p ^ (α - 1))`. -/
theorem cyclotomic_prime_pow_eq_geom_sum_nat (R : Type*) [CommRing R] {p α : ℕ}
    (hp : p.Prime) (hα : 0 < α) :
    Polynomial.cyclotomic (p ^ α) R = ∑ i ∈ Finset.range p, X ^ (i * p ^ (α - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hα.ne'
  rw [Polynomial.cyclotomic_prime_pow_eq_geom_sum hp]
  simp only [Nat.succ_sub_one, ← pow_mul, mul_comm]

/-- If `ω : ℂ` is a primitive `n`-th root of unity (`0 < n`) and a root of `P : ℤ[X]`, then
`Polynomial.cyclotomic n ℤ ∣ P` in `ℤ[X]`. -/
theorem cyclotomic_dvd_int_of_aeval_zero {n : ℕ} (hn : 0 < n) {ω : ℂ}
    (hω : IsPrimitiveRoot ω n) (P : ℤ[X]) (hP : Polynomial.aeval ω P = 0) :
    Polynomial.cyclotomic n ℤ ∣ P := by
  rw [Polynomial.cyclotomic_eq_minpoly hω hn]
  exact minpoly.isIntegrallyClosed_dvd (hω.isIntegral hn) hP

/-- If `ω : ℂ` is a primitive `p ^ α`-th root of unity (`p.Prime`, `0 < α`) and a root of
`P : ℤ[X]`, then `Polynomial.cyclotomic (p ^ α) ℚ` divides `P.map (Int.castRingHom ℚ)`. -/
theorem cyclotomic_prime_pow_dvd_of_aeval_zero {α p : ℕ} (hα : 0 < α) (hp : p.Prime)
    {ω : ℂ} (hω : IsPrimitiveRoot ω (p ^ α)) (P : ℤ[X]) (hP : Polynomial.aeval ω P = 0) :
    Polynomial.cyclotomic (p ^ α) ℚ ∣ P.map (Int.castRingHom ℚ) := by
  have hpos : 0 < p ^ α := zero_lt_one.trans (one_lt_pow₀ hp.one_lt hα.ne')
  have hdvd : Polynomial.cyclotomic (p ^ α) ℤ ∣ P :=
    cyclotomic_dvd_int_of_aeval_zero hpos hω P hP
  simpa only [Polynomial.map_cyclotomic] using Polynomial.map_dvd (Int.castRingHom ℚ) hdvd

/-- If `f = Polynomial.cyclotomic (p ^ α) R * Ψ` with `p.Prime`, `0 < α`, and
`f.natDegree < p ^ α`, then for every `j ≤ p - 1`, the coefficient of `X ^ (j * p ^ (α - 1))`
in `f` equals `f.coeff 0`. -/
theorem coeff_cyclotomic_prime_pow_mul_eq_coeff_zero {R : Type*} [CommRing R] {p α j : ℕ}
    (hp : p.Prime) (hα : 0 < α) {f Ψ : R[X]}
    (hf : f = Polynomial.cyclotomic (p ^ α) R * Ψ) (hdeg : f.natDegree < p ^ α)
    (hj : j ≤ p - 1) :
    f.coeff (j * p ^ (α - 1)) = f.coeff 0 := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  · by_cases hΨ : Ψ = 0
    · simp [hf, hΨ]
    have hmonic : (Polynomial.cyclotomic (p ^ α) R).Monic := Polynomial.cyclotomic.monic (p ^ α) R
    have hdeg_sum : (Polynomial.cyclotomic (p ^ α) R).natDegree + Ψ.natDegree < p ^ α := by
      rw [← hmonic.natDegree_mul' hΨ, ← hf]; exact hdeg
    have hcyclo_deg : (Polynomial.cyclotomic (p ^ α) R).natDegree = (p - 1) * p ^ (α - 1) := by
      rw [Polynomial.natDegree_cyclotomic]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hα.ne'
      rw [Nat.totient_prime_pow hp (Nat.succ_pos k), Nat.succ_sub_one]; ring
    have hp_pow : p ^ α = (p - 1) * p ^ (α - 1) + p ^ (α - 1) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hα.ne'
      rw [Nat.succ_sub_one, pow_succ']
      calc p * p ^ k = (p - 1 + 1) * p ^ k := by rw [Nat.sub_add_cancel hp.pos]
        _ = (p - 1) * p ^ k + p ^ k := by rw [add_mul, one_mul]
    have hΨ_deg : Ψ.natDegree < p ^ (α - 1) := by rw [hcyclo_deg, hp_pow] at hdeg_sum; omega
    have hj_lt : j < p := Nat.lt_of_le_pred hp.pos hj
    have hpow_pos : 0 < p ^ (α - 1) := pow_pos hp.pos (α - 1)
    have hcoeff_j : f.coeff (j * p ^ (α - 1)) = Ψ.coeff 0 := by
      rw [hf, cyclotomic_prime_pow_eq_geom_sum_nat R hp hα, Finset.sum_mul,
        Polynomial.finsetSum_coeff]
      have hterm : ∀ i ∈ Finset.range p,
          (X ^ (i * p ^ (α - 1)) * Ψ).coeff (j * p ^ (α - 1)) =
            if i = j then Ψ.coeff 0 else 0 := fun i _ ↦ by
        rcases lt_trichotomy i j with hij | rfl | hij
        · have hle : i * p ^ (α - 1) ≤ j * p ^ (α - 1) := Nat.mul_le_mul_right _ hij.le
          simp only [hij.ne, ↓reduceIte, Polynomial.coeff_X_pow_mul', hle]
          apply Polynomial.coeff_eq_zero_of_natDegree_lt
          have hsub : p ^ (α - 1) ≤ j * p ^ (α - 1) - i * p ^ (α - 1) := by
            rw [← Nat.sub_mul]; exact Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt hij)
          exact lt_of_lt_of_le hΨ_deg hsub
        · simp only [↓reduceIte, Polynomial.coeff_X_pow_mul', le_rfl, Nat.sub_self]
        · have hlt : j * p ^ (α - 1) < i * p ^ (α - 1) :=
            Nat.mul_lt_mul_of_pos_right hij hpow_pos
          simp only [hij.ne', ↓reduceIte, Polynomial.coeff_X_pow_mul', not_le_of_gt hlt]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; simp [hj_lt]
    have hcoeff_zero : f.coeff 0 = Ψ.coeff 0 := by
      rw [hf, Polynomial.mul_coeff_zero,
        Polynomial.cyclotomic_coeff_zero R (one_lt_pow₀ hp.one_lt hα.ne'), one_mul]
    rw [hcoeff_j, hcoeff_zero]

/-- Finite-sum integer-polynomial specialization: if `f = C b₀ + ∑ t, C (b t) * X ^ (i t)` with
all `1 ≤ i t ≤ p ^ α - 1` satisfies `f = Polynomial.cyclotomic (p ^ α) ℤ * Ψ`, then the
coefficient of `X ^ (j * p ^ (α - 1))` in `f` equals `b₀` for all `j ≤ p - 1`. -/
theorem coeff_prime_pow_sum_eq_of_cyclotomic_mul {p α k j : ℕ} (hp : p.Prime) (hα : 0 < α)
    (b₀ : ℤ) (b : Fin k → ℤ) (i : Fin k → ℕ) (hi : ∀ t, 1 ≤ i t ∧ i t ≤ p ^ α - 1) {Ψ : ℤ[X]}
    (hf : C b₀ + ∑ t : Fin k, C (b t) * X ^ i t = Polynomial.cyclotomic (p ^ α) ℤ * Ψ)
    (hj : j ≤ p - 1) :
    (C b₀ + ∑ t : Fin k, C (b t) * X ^ i t).coeff (j * p ^ (α - 1)) = b₀ := by
  set f : ℤ[X] := C b₀ + ∑ t : Fin k, C (b t) * X ^ i t
  have hpα_pos : 0 < p ^ α := pow_pos hp.pos α
  have hdeg_sum : (∑ t : Fin k, C (b t) * X ^ i t).natDegree ≤ p ^ α - 1 :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun t _ ↦
      (Polynomial.natDegree_C_mul_X_pow_le (b t) (i t)).trans (hi t).2
  have hdeg : f.natDegree < p ^ α := by
    have hle : f.natDegree ≤ max (C b₀).natDegree (∑ t : Fin k, C (b t) * X ^ i t).natDegree :=
      Polynomial.natDegree_add_le _ _
    rw [Polynomial.natDegree_C] at hle; omega
  have hc0 : f.coeff 0 = b₀ := by
    simp only [f, Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul_X_pow]
    have hzero : ∀ t : Fin k, (if 0 = i t then b t else 0) = 0 := fun t ↦ by
      split_ifs with h
      · have := (hi t).1; omega
      · rfl
    simp [hzero]
  rw [← hc0]; exact coeff_cyclotomic_prime_pow_mul_eq_coeff_zero hp hα hf hdeg hj

/-- For a prime `p`, `0 < α`, a primitive `p ^ α`-th root of unity `ω : ℂ`, positive integers
`b₀` and `b t`, and exponents `1 ≤ i t ≤ p ^ α - 1`, the sum `(-b₀ : ℂ) + ∑ t, (b t : ℂ) * ω ^ i t`
is nonzero. -/
theorem neg_add_sum_pow_ne_zero_of_isPrimitiveRoot_prime_pow {α p k : ℕ} (hα : 0 < α)
    (hp : p.Prime) {ω : ℂ} (hω : IsPrimitiveRoot ω (p ^ α)) {b₀ : ℤ} (hb₀ : 0 < b₀)
    {b : Fin k → ℤ} (hb : ∀ t, 0 < b t) {i : Fin k → ℕ}
    (hi : ∀ t, 1 ≤ i t ∧ i t ≤ p ^ α - 1) :
    (-b₀ : ℂ) + ∑ t : Fin k, (b t : ℂ) * ω ^ i t ≠ 0 := by
  intro hsum
  let P : ℤ[X] := C (-b₀) + ∑ t : Fin k, C (b t) * X ^ i t
  have hP_eval : Polynomial.aeval ω P = 0 := by
    simpa [P, map_add, map_sum, map_mul, map_pow, aeval_C, aeval_X, eq_intCast] using hsum
  obtain ⟨Ψ, hΨ⟩ := cyclotomic_dvd_int_of_aeval_zero (pow_pos hp.pos α) hω P hP_eval
  have hj₂ : 1 ≤ p - 1 := Nat.le_sub_of_add_le (by linarith [hp.two_le])
  have hcoeff := coeff_prime_pow_sum_eq_of_cyclotomic_mul hp hα (-b₀) b i hi hΨ hj₂
  have hpos : 0 ≤ P.coeff (1 * p ^ (α - 1)) := by
    have hpow_ne : (1 * p ^ (α - 1) : ℕ) ≠ 0 :=
      Nat.ne_of_gt (mul_pos one_pos (pow_pos hp.pos (α - 1)))
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_C, hpow_ne, ↓reduceIte,
      Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, zero_add]
    exact Finset.sum_nonneg fun t _ ↦ by split_ifs <;> [exact (hb t).le; exact le_rfl]
  change P.coeff (1 * p ^ (α - 1)) = -b₀ at hcoeff
  rw [hcoeff] at hpos; omega

/-! ### Modular exponent congruences -/

/-- If `p.Prime`, `0 < α`, `1 ≤ j ≤ p ^ α - 1`, `¬ p ∣ i r`, and `i r * j ≡ i' r [MOD p ^ α]`,
then `i' r ≠ 0` for all `r`. -/
theorem modEq_prime_pow_ne_zero_of_not_dvd {p α m j : ℕ} (hp : p.Prime) (hα : 0 < α)
    (hj : 1 ≤ j ∧ j ≤ p ^ α - 1) {i i' : Fin m → ℕ} (hndvd : ∀ r, ¬ p ∣ i r)
    (hmod : ∀ r, i r * j ≡ i' r [MOD p ^ α]) :
    ∀ r, i' r ≠ 0 := by
  intro r hr0
  have h0 := hmod r; rw [hr0, Nat.modEq_zero_iff_dvd] at h0
  have hcop : Nat.Coprime (i r) (p ^ α) := (hp.coprime_iff_not_dvd.mpr (hndvd r)).symm.pow_right α
  have hdvd_j : p ^ α ∣ j := hcop.symm.dvd_of_dvd_mul_left h0
  have hj_lt : j < p ^ α :=
    Nat.lt_of_le_pred (zero_lt_one.trans (one_lt_pow₀ hp.one_lt hα.ne')) hj.2
  have hle := Nat.le_of_dvd hj.1 hdvd_j; omega

/-- Auxiliary congruence helper: if `p.Prime`, `0 < α`, `1 ≤ j ≤ p ^ α - 1`, `¬ p ∣ a`, and
`p ∣ b`, then `a * j ≡ a' [MOD p ^ α]` and `b * j ≡ b' [MOD p ^ α]` imply `a' ≠ b'`. -/
theorem modEq_prime_pow_ne_of_not_dvd_of_dvd {p α a b a' b' j : ℕ} (hp : p.Prime)
    (hα : 0 < α) (hj : 1 ≤ j ∧ j ≤ p ^ α - 1) (ha : ¬ p ∣ a) (hb : p ∣ b)
    (hma : a * j ≡ a' [MOD p ^ α]) (hmb : b * j ≡ b' [MOD p ^ α]) :
    a' ≠ b' := by
  rintro rfl
  have hcon : a * j ≡ b * j [MOD p ^ α] := hma.trans hmb.symm
  have hsub : (p ^ α : ℤ) ∣ (a : ℤ) * j - (b : ℤ) * j := by
    exact_mod_cast ((Int.natCast_modEq_iff).mpr hcon).symm.dvd
  have hzdvd : (p ^ α : ℤ) ∣ ((a : ℤ) - b) * j := by convert hsub using 1; ring
  have hp_ndvd : ¬ (p : ℤ) ∣ (a : ℤ) - b := fun h ↦
    ha (Int.natCast_dvd_natCast.mp (by simpa using dvd_add h (Int.natCast_dvd_natCast.mpr hb)))
  have hcop : IsCoprime ((a : ℤ) - b) (p ^ α : ℤ) :=
    (((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hp_ndvd).symm).pow_right
  have hdvd_nat : p ^ α ∣ j := Int.natCast_dvd_natCast.mp (hcop.symm.dvd_of_dvd_mul_left hzdvd)
  have hj_lt : j < p ^ α :=
    Nat.lt_of_le_pred (zero_lt_one.trans (one_lt_pow₀ hp.one_lt hα.ne')) hj.2
  have hle := Nat.le_of_dvd hj.1 hdvd_nat; omega

/-- Congruence separation between indices not divisible by `p` and indices divisible by `p`
modulo `p ^ α` (`2 ≤ α`): for `1 ≤ j ≤ p ^ α - 1`, if `¬ p ∣ i₁`, `¬ p ∣ i₂`, `p ∣ i₃`,
`p ∣ i₄`, and `i_r * j ≡ i'_r [MOD p ^ α]`, then `i'₁, i'₂` are pairwise distinct from
`i'₃, i'₄`. -/
theorem modEq_prime_pow_pairwise_ne_of_not_dvd_of_dvd {α p i₁ i₂ i₃ i₄ j i'₁ i'₂ i'₃ i'₄ : ℕ}
    (hα : 2 ≤ α) (hp : p.Prime) (hj : 1 ≤ j ∧ j ≤ p ^ α - 1)
    (hnd₁ : ¬ p ∣ i₁) (hnd₂ : ¬ p ∣ i₂) (hd₃ : p ∣ i₃) (hd₄ : p ∣ i₄)
    (hm₁ : i₁ * j ≡ i'₁ [MOD p ^ α]) (hm₂ : i₂ * j ≡ i'₂ [MOD p ^ α])
    (hm₃ : i₃ * j ≡ i'₃ [MOD p ^ α]) (hm₄ : i₄ * j ≡ i'₄ [MOD p ^ α]) :
    i'₁ ≠ i'₃ ∧ i'₁ ≠ i'₄ ∧ i'₂ ≠ i'₃ ∧ i'₂ ≠ i'₄ :=
  ⟨modEq_prime_pow_ne_of_not_dvd_of_dvd hp (by omega) hj hnd₁ hd₃ hm₁ hm₃,
   modEq_prime_pow_ne_of_not_dvd_of_dvd hp (by omega) hj hnd₁ hd₄ hm₁ hm₄,
   modEq_prime_pow_ne_of_not_dvd_of_dvd hp (by omega) hj hnd₂ hd₃ hm₂ hm₃,
   modEq_prime_pow_ne_of_not_dvd_of_dvd hp (by omega) hj hnd₂ hd₄ hm₂ hm₄⟩

/-! ### Prime `2` root sums -/

/-- Auxiliary lemma: if `u, v : ℂ` satisfy `u ^ (2 ^ α) = 1` with `1 ≤ α`, `‖u‖ = 1`, `‖v‖ = 1`,
and `c + 2 * u + 2 * v = 0` for `c ∈ {-2, 2}`, we reach a contradiction. -/
private lemma two_add_two_mul_add_two_mul_ne_zero {α : ℕ} (hα : 1 ≤ α) {u v : ℂ}
    (hu : u ^ (2 ^ α) = 1) (hnu : ‖u‖ = 1) (hnv : ‖v‖ = 1)
    {c : ℤ} (hc : c = -2 ∨ c = 2) :
    (c : ℂ) + 2 * u + 2 * v ≠ 0 := by
  intro hsum
  obtain ⟨s, hs, huv⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ u + v = (s : ℂ) := by
    rcases hc with rfl | rfl
    · exact ⟨1, Or.inl rfl, by simp only [Complex.ofReal_one]; linear_combination hsum / 2⟩
    · exact ⟨-1, Or.inr rfl, by
        simp only [Complex.ofReal_neg, Complex.ofReal_one]; linear_combination hsum / 2⟩
  have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hv_eq : v = (s : ℂ) - u := eq_sub_of_add_eq' huv
  have hnormSq_u : Complex.normSq u = 1 := by rw [Complex.normSq_eq_norm_sq, hnu, one_pow]
  have hnormSq_v : Complex.normSq v = 1 := by rw [Complex.normSq_eq_norm_sq, hnv, one_pow]
  have hu_re : 2 * s * u.re = 1 := by
    have hv_re : v.re = s - u.re := by simp [hv_eq]
    have hv_im : v.im = -u.im := by simp [hv_eq]
    have hnsq_u : u.re * u.re + u.im * u.im = 1 := by simpa [Complex.normSq_apply] using hnormSq_u
    have hnsq_v : v.re * v.re + v.im * v.im = 1 := by simpa [Complex.normSq_apply] using hnormSq_v
    rw [hv_re, hv_im] at hnsq_v; nlinarith [hs_sq]
  have h2re : 2 * u.re = s := by rcases hs with rfl | rfl <;> linarith
  have hu_quad : u ^ 2 - (s : ℂ) * u + 1 = 0 := by
    have hmul_conj : u * (starRingEnd ℂ) u = 1 := by
      rw [Complex.mul_conj, hnormSq_u, Complex.ofReal_one]
    have hadd_conj : u + (starRingEnd ℂ) u = (s : ℂ) := by
      apply Complex.ext
      · simp only [Complex.add_re, Complex.conj_re, Complex.ofReal_re]; linarith
      · simp
    calc u ^ 2 - (s : ℂ) * u + 1 = u * (u + (starRingEnd ℂ) u - (s : ℂ)) := by
          linear_combination -hmul_conj
      _ = 0 := by rw [hadd_conj, sub_self, mul_zero]
  have hu6 : u ^ 6 = 1 := by
    rcases hs with rfl | rfl
    · simp only [Complex.ofReal_one, one_mul] at hu_quad
      have hu3 : u ^ 3 = -1 := by linear_combination (u + 1) * hu_quad
      rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, hu3]; norm_num
    · simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, sub_neg_eq_add] at hu_quad
      have hu3 : u ^ 3 = 1 := by linear_combination (u - 1) * hu_quad
      rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, hu3, one_pow]
  have hu2 : u ^ 2 = 1 := by
    have hgcd : Nat.gcd 6 (2 ^ α) = 2 := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : α ≠ 0)
      rw [pow_succ', show (6 : ℕ) = 2 * 3 by rfl, Nat.gcd_mul_left,
        ((by decide : Nat.Coprime 3 2).pow_right k).gcd_eq_one, mul_one]
    rw [← hgcd, pow_gcd_eq_one]; exact ⟨hu6, hu⟩
  rcases sq_eq_one_iff.mp hu2 with rfl | rfl
  · simp only [Complex.one_re, mul_one] at hu_re; rcases hs with rfl | rfl <;> norm_num at hu_re
  · simp only [Complex.neg_re, Complex.one_re, mul_neg, mul_one] at hu_re
    rcases hs with rfl | rfl <;> norm_num at hu_re

/-- For `3 ≤ α`, a primitive `2 ^ α`-th root of unity `ω : ℂ`, `c ∈ {-2, 2}`, and any
`i₁ i₂ j : ℕ`, `(c : ℂ) + 2 * ω ^ (i₁ * j) + 2 * ω ^ (i₂ * j) ≠ 0`. -/
theorem two_add_two_mul_pow_ne_zero_of_isPrimitiveRoot_two_pow {α : ℕ} (hα : 3 ≤ α) {ω : ℂ}
    (hω : IsPrimitiveRoot ω (2 ^ α)) {c : ℤ} (hc : c = -2 ∨ c = 2) (i₁ i₂ j : ℕ) :
    (c : ℂ) + 2 * ω ^ (i₁ * j) + 2 * ω ^ (i₂ * j) ≠ 0 := by
  have hpow_ne : (2 ^ α : ℕ) ≠ 0 := by positivity
  have hnorm_ω : ‖ω‖ = 1 := hω.norm'_eq_one hpow_ne
  have hu : (ω ^ (i₁ * j)) ^ (2 ^ α) = 1 := by
    rw [← pow_mul, mul_comm (i₁ * j), pow_mul, hω.pow_eq_one, one_pow]
  have hnu : ‖ω ^ (i₁ * j)‖ = 1 := by rw [norm_pow, hnorm_ω, one_pow]
  have hnv : ‖ω ^ (i₂ * j)‖ = 1 := by rw [norm_pow, hnorm_ω, one_pow]
  exact two_add_two_mul_add_two_mul_ne_zero (by omega) hu hnu hnv hc

/-- Core nonvanishing helper for a primitive `2 ^ α`-th root of unity (`1 ≤ α`): for `c ∈ {-2, 2}`
and injective `i : Fin 4 → ℕ` with `1 ≤ i t ≤ 2 ^ α - 1`, `(c : ℂ) + ∑ t, ζ ^ i t ≠ 0`. -/
private lemma add_sum_four_pow_ne_zero_of_isPrimitiveRoot_two_pow {α : ℕ} (hα : 1 ≤ α) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (2 ^ α)) {c : ℤ} (hc : c = -2 ∨ c = 2) {i : Fin 4 → ℕ}
    (hi : ∀ t, 1 ≤ i t ∧ i t ≤ 2 ^ α - 1) (hinj : Function.Injective i) :
    (c : ℂ) + ∑ t : Fin 4, ζ ^ i t ≠ 0 := by
  intro hsum
  have hhalf_sq : ζ ^ (2 ^ (α - 1)) = -1 := by
    have hpow2 : (ζ ^ (2 ^ (α - 1))) ^ 2 = 1 := by
      rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hα, hζ.pow_eq_one]
    have hne1 : ζ ^ (2 ^ (α - 1)) ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by positivity)
      (pow_lt_pow_right₀ one_lt_two (Nat.sub_lt hα one_pos))
    exact (sq_eq_one_iff.mp hpow2).resolve_left hne1
  let q : Fin 4 → ℕ := fun t ↦ i t / 2 ^ (α - 1)
  let r : Fin 4 → ℕ := fun t ↦ i t % 2 ^ (α - 1)
  have hdecomp : ∀ t, ζ ^ i t = (-1 : ℂ) ^ q t * ζ ^ r t := fun t ↦ by
    conv_lhs => rw [← Nat.div_add_mod (i t) (2 ^ (α - 1)), pow_add, pow_mul, hhalf_sq]
  let P : ℤ[X] := C c + ∑ t : Fin 4, C ((-1 : ℤ) ^ q t) * X ^ r t
  have hP_eval : Polynomial.aeval ζ P = 0 := by
    have hsum' : (c : ℂ) + ∑ t : Fin 4, ((-1 : ℂ) ^ q t * ζ ^ r t) = 0 := by
      simpa only [← hdecomp] using hsum
    simpa [P, map_add, map_sum, map_mul, map_pow, aeval_C, aeval_X, eq_intCast] using hsum'
  have hdvd : Polynomial.cyclotomic (2 ^ α) ℤ ∣ P :=
    cyclotomic_dvd_int_of_aeval_zero (pow_pos two_pos α) hζ P hP_eval
  have hr_lt : ∀ t, r t < 2 ^ (α - 1) := fun t ↦ Nat.mod_lt _ (by positivity)
  have hP_deg : P.natDegree < 2 ^ (α - 1) := by
    have hsum_deg : (∑ t : Fin 4, C ((-1 : ℤ) ^ q t) * X ^ r t).natDegree < 2 ^ (α - 1) :=
      (Polynomial.natDegree_sum_le _ _).trans_lt <|
        (Finset.sup_lt_iff (by positivity)).mpr fun t _ ↦
          (Polynomial.natDegree_C_mul_X_pow_le _ _).trans_lt (hr_lt t)
    have hC_deg : (C c : ℤ[X]).natDegree < 2 ^ (α - 1) := by
      rw [Polynomial.natDegree_C]; positivity
    exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt hC_deg hsum_deg)
  have hcyclo_deg : (Polynomial.cyclotomic (2 ^ α) ℤ).natDegree = 2 ^ (α - 1) := by
    rw [Polynomial.natDegree_cyclotomic]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : α ≠ 0)
    rw [Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos k)]
    simp
  have hP_zero : P = 0 := by
    by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd hdvd hne
    rw [hcyclo_deg] at hle; omega
  have hc0 : P.coeff 0 = 0 := by rw [hP_zero, Polynomial.coeff_zero]
  have hcoeff0 : P.coeff 0 = c + ∑ t : Fin 4, if r t = 0 then (-1 : ℤ) ^ q t else 0 := by
    rw [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.finsetSum_coeff]
    congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Polynomial.coeff_C_mul_X_pow]; simp [eq_comm]
  have hr0_unique : ∀ t₁ t₂ : Fin 4, r t₁ = 0 → r t₂ = 0 → t₁ = t₂ := by
    have hr0_eq : ∀ t, r t = 0 → i t = 2 ^ (α - 1) := by
      intro t ht
      obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero ht
      have hpow2 : 2 ^ α = 2 ^ (α - 1) * 2 := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : α ≠ 0)
        rw [Nat.succ_sub_one, pow_succ]
      have hpos_pow : 0 < 2 ^ (α - 1) := by positivity
      have hi_lt : i t < 2 ^ (α - 1) * 2 := by
        have hlt : i t < 2 ^ α := Nat.lt_of_le_pred (by positivity) (hi t).2
        linarith
      have hm_lt : m < 2 := by nlinarith
      have hm_pos : 0 < m := by
        by_contra hm0
        have hm' : m = 0 := by omega
        rw [hm', mul_zero] at hm; linarith [(hi t).1]
      have hm1 : m = 1 := by omega
      rw [hm, hm1, mul_one]
    exact fun t₁ t₂ ht₁ ht₂ ↦ hinj ((hr0_eq t₁ ht₁).trans (hr0_eq t₂ ht₂).symm)
  have hsum_bound : |∑ t : Fin 4, if r t = 0 then (-1 : ℤ) ^ q t else 0| ≤ 1 := by
    by_cases h_ex : ∃ t₀ : Fin 4, r t₀ = 0
    · obtain ⟨t₀, ht₀⟩ := h_ex
      have hsingle : (∑ t : Fin 4, if r t = 0 then (-1 : ℤ) ^ q t else 0) =
          if r t₀ = 0 then (-1 : ℤ) ^ q t₀ else 0 :=
        Finset.sum_eq_single_of_mem t₀ (Finset.mem_univ t₀) fun t _ hne ↦ by
          by_cases ht : r t = 0 <;> [exact False.elim (hne (hr0_unique t t₀ ht ht₀)); simp [ht]]
      simp only [ht₀, ↓reduceIte] at hsingle
      rw [hsingle, abs_pow]; norm_num
    · push Not at h_ex
      rw [Finset.sum_eq_zero fun t _ ↦ by simp [h_ex t]]; norm_num
  rw [abs_le] at hsum_bound; rw [hcoeff0] at hc0
  rcases hc with rfl | rfl <;> omega

/-- For `3 ≤ α`, a primitive `2 ^ α`-th root of unity `ω : ℂ`, `c ∈ {-2, 2}`, injective
`i : Fin 4 → ℕ` with `1 ≤ i t ≤ 2 ^ α - 1`, and an odd `j`,
`(c : ℂ) + ∑ t : Fin 4, ω ^ (i t * j) ≠ 0`. -/
theorem add_sum_four_pow_mul_ne_zero_of_odd {α : ℕ} (hα : 3 ≤ α) {ω : ℂ}
    (hω : IsPrimitiveRoot ω (2 ^ α)) {c : ℤ} (hc : c = -2 ∨ c = 2) {i : Fin 4 → ℕ}
    (hi : ∀ t, 1 ≤ i t ∧ i t ≤ 2 ^ α - 1) (hinj : Function.Injective i)
    {j : ℕ} (hodd : Odd j) :
    (c : ℂ) + ∑ t : Fin 4, ω ^ (i t * j) ≠ 0 := by
  have hcop : Nat.Coprime j (2 ^ α) :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr hodd.not_two_dvd_nat).symm).pow_right α
  have hωj : IsPrimitiveRoot (ω ^ j) (2 ^ α) := hω.pow_of_coprime j hcop
  have hrew : ∑ t : Fin 4, ω ^ (i t * j) = ∑ t : Fin 4, (ω ^ j) ^ i t :=
    Finset.sum_congr rfl fun t _ ↦ by rw [mul_comm, pow_mul]
  rw [hrew]
  exact add_sum_four_pow_ne_zero_of_isPrimitiveRoot_two_pow (by omega) hωj hc hi hinj

private lemma pow_eq_pow_mod {z : ℂ} {N m : ℕ} (hz : z ^ N = 1) :
    z ^ m = z ^ (m % N) := by
  have h := Nat.div_add_mod m N
  conv_lhs => rw [← h, pow_add, pow_mul, hz, one_pow, one_mul]

private lemma mod_sub_inv_pow {z : ℂ} {N m : ℕ} (hz : z ^ N = 1) (hm : m % N < N) :
    (z ^ m)⁻¹ = z ^ (N - m % N) := by
  rw [pow_eq_pow_mod hz]
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_add, Nat.add_sub_cancel' hm.le, hz]

private lemma mod_pos_of_pow_ne_one {z : ℂ} {N m : ℕ} (hz : z ^ N = 1) (hne : z ^ m ≠ 1) :
    1 ≤ m % N := by
  by_contra h0
  have hz0 : m % N = 0 := by omega
  apply hne
  rw [pow_eq_pow_mod hz, hz0, pow_zero]

private lemma paired_pow_distinct_ne_zero {β : ℕ} (hβ : 3 ≤ β) {z u w : ℂ}
    (hz : IsPrimitiveRoot z (2 ^ β)) (hu_prim : IsPrimitiveRoot u (2 ^ β))
    (hw_mem : ∃ e : ℕ, w = z ^ e) (hw_sq : w ^ 2 ≠ 1) (huw₁ : u ≠ w) (huw₂ : u⁻¹ ≠ w)
    {c : ℤ} (hc : c = -2 ∨ c = 2) :
    (c : ℂ) + u + u⁻¹ + w + w⁻¹ ≠ 0 := by
  obtain ⟨eu, _, heu_eq⟩ := hz.eq_pow_of_pow_eq_one hu_prim.pow_eq_one
  rw [← heu_eq] at hu_prim huw₁ huw₂ ⊢; obtain ⟨ew, rfl⟩ := hw_mem
  have h8 : 8 ≤ 2 ^ β := calc 8 = 2 ^ 3 := by norm_num
    _ ≤ 2 ^ β := Nat.pow_le_pow_right Nat.two_pos hβ
  have hz_pow : z ^ (2 ^ β) = 1 := hz.pow_eq_one
  have hnorm_z : z ≠ 0 := hz.ne_zero (by positivity)
  have hm0 : eu % 2 ^ β < 2 ^ β := Nat.mod_lt _ (by positivity)
  have hm2 : ew % 2 ^ β < 2 ^ β := Nat.mod_lt _ (by positivity)
  let e₀ := eu % 2 ^ β; let e₁ := 2 ^ β - eu % 2 ^ β
  let e₂ := ew % 2 ^ β; let e₃ := 2 ^ β - ew % 2 ^ β
  have heu : z ^ eu = z ^ e₀ := pow_eq_pow_mod hz_pow
  have heu_inv : (z ^ eu)⁻¹ = z ^ e₁ := mod_sub_inv_pow hz_pow hm0
  have hew : z ^ ew = z ^ e₂ := pow_eq_pow_mod hz_pow
  have hew_inv : (z ^ ew)⁻¹ = z ^ e₃ := mod_sub_inv_pow hz_pow hm2
  have he₀_pos : 1 ≤ e₀ := mod_pos_of_pow_ne_one hz_pow (hu_prim.ne_one (by omega))
  have he₂_pos : 1 ≤ e₂ := mod_pos_of_pow_ne_one hz_pow fun h ↦ hw_sq (by rw [h, one_pow])
  have he_bounds : ∀ t : Fin 4, 1 ≤ ![e₀, e₁, e₂, e₃] t ∧ ![e₀, e₁, e₂, e₃] t ≤ 2 ^ β - 1 :=
    fun t ↦ by fin_cases t <;> dsimp <;> omega
  have hu_sq : (z ^ eu) ^ 2 ≠ 1 := fun h ↦
    absurd (Nat.le_of_dvd Nat.two_pos (hu_prim.dvd_of_pow_eq_one 2 h)) (by omega)
  have hne_inv : ∀ x : ℂ, x ≠ 0 → x ^ 2 ≠ 1 → x ≠ x⁻¹ := fun x hx0 hx2 h ↦
    hx2 (by rw [sq]; nth_rw 2 [h]; exact mul_inv_cancel₀ hx0)
  have hval_ne : z ^ eu ≠ (z ^ eu)⁻¹ ∧ z ^ ew ≠ (z ^ ew)⁻¹ ∧
      z ^ eu ≠ (z ^ ew)⁻¹ ∧ (z ^ eu)⁻¹ ≠ (z ^ ew)⁻¹ :=
    ⟨hne_inv _ (pow_ne_zero _ hnorm_z) hu_sq, hne_inv _ (pow_ne_zero _ hnorm_z) hw_sq,
      fun h ↦ huw₂ (by apply_fun (·⁻¹) at h; rw [inv_inv] at h; exact h),
      fun h ↦ huw₁ (inv_inj.mp h)⟩
  have hinj : Function.Injective ![e₀, e₁, e₂, e₃] := fun a b hab ↦ by
    have hpow : ![z ^ e₀, z ^ e₁, z ^ e₂, z ^ e₃] a = ![z ^ e₀, z ^ e₁, z ^ e₂, z ^ e₃] b := by
      fin_cases a <;> fin_cases b <;> simp_all
    simp only [← heu, ← heu_inv, ← hew, ← hew_inv] at hpow
    fin_cases a <;> fin_cases b <;> first | rfl | exact False.elim (by dsimp at hpow; tauto)
  have hne0 := add_sum_four_pow_ne_zero_of_isPrimitiveRoot_two_pow (by omega : 1 ≤ β) hz hc
    he_bounds hinj
  simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hne0
  rw [heu_inv, hew_inv, heu, hew]; intro h; apply hne0; linear_combination h

private lemma isPrimitiveRoot_pow_two_pow {α : ℕ} (hα : 1 ≤ α) {ω : ℂ}
    (hω : IsPrimitiveRoot ω (2 ^ α)) {j : ℕ} (hj : 1 ≤ j ∧ j ≤ 2 ^ α - 1) :
    ∃ β : ℕ, 1 ≤ β ∧ β ≤ α ∧ IsPrimitiveRoot (ω ^ j) (2 ^ β) := by
  set d := 2 ^ α / Nat.gcd (2 ^ α) j
  have hprim : IsPrimitiveRoot (ω ^ j) d :=
    hω.pow_div_gcd j (Nat.gcd_pos_of_pos_right _ hj.1).ne'
  have hd_dvd : d ∣ 2 ^ α := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  obtain ⟨β, hβ_le, hβ_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd_dvd
  have hβ_pos : 1 ≤ β := by
    by_contra h0
    have hβ0 : β = 0 := by omega
    rw [hβ0, pow_zero] at hβ_eq
    have hd1 : d = 1 := hβ_eq; rw [hd1, IsPrimitiveRoot.one_right_iff] at hprim
    have hj_lt : j < 2 ^ α :=
      Nat.lt_of_le_pred (zero_lt_one.trans (one_lt_pow₀ one_lt_two (by omega))) hj.2
    have hle := Nat.le_of_dvd hj.1 (hω.dvd_of_pow_eq_one j hprim); omega
  exact ⟨β, hβ_pos, hβ_le, hβ_eq ▸ hprim⟩

private lemma pair_sum_zero_of_sq_eq_neg_one {z : ℂ} (hz2 : z ^ 2 = -1) {m : ℕ} (hm : Odd m) :
    z ^ m + (z ^ m)⁻¹ = 0 := by
  obtain ⟨r, rfl⟩ := hm
  have hz_inv : z⁻¹ = -z := inv_eq_of_mul_eq_one_right (by
    calc z * -z = -(z ^ 2) := by ring
      _ = 1 := by rw [hz2, neg_neg])
  have hneg_inv : ((-1 : ℂ) ^ r)⁻¹ = (-1 : ℂ) ^ r := by rw [← inv_pow, inv_neg, inv_one]
  rw [pow_add, pow_mul, hz2, pow_one, mul_inv, hneg_inv, hz_inv]; ring

private lemma eq_neg_one_of_isPrimitiveRoot_two {z : ℂ} (hz : IsPrimitiveRoot z 2) : z = -1 :=
  (sq_eq_one_iff.mp hz.pow_eq_one).resolve_left (hz.ne_one one_lt_two)

private lemma sq_eq_neg_one_of_isPrimitiveRoot_four {z : ℂ} (hz : IsPrimitiveRoot z 4) :
    z ^ 2 = -1 :=
  (sq_eq_one_iff.mp (by rw [← pow_mul]; exact hz.pow_eq_one)).resolve_left
    (hz.pow_ne_one_of_pos_of_lt two_ne_zero (by norm_num))

private lemma paired_pow_odd_even_ge_three {β : ℕ} (hβ : 3 ≤ β) {z : ℂ}
    (hz : IsPrimitiveRoot z (2 ^ β)) {c : ℤ} (hc : c = -2 ∨ c = 2)
    {k ℓ : ℕ} (hk : Odd k) (hℓ : 2 ∣ ℓ) :
    (c : ℂ) + z ^ k + (z ^ k)⁻¹ + z ^ ℓ + (z ^ ℓ)⁻¹ ≠ 0 := by
  have hk_cop : Nat.Coprime k (2 ^ β) :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr hk.not_two_dvd_nat).symm).pow_right β
  have hu_prim := hz.pow_of_coprime k hk_cop
  have h8 : 8 ≤ 2 ^ β := calc 8 = 2 ^ 3 := by norm_num
    _ ≤ 2 ^ β := Nat.pow_le_pow_right Nat.two_pos hβ
  by_cases hw_sq : (z ^ ℓ) ^ 2 = 1
  · have hnorm_u : ‖z ^ k‖ = 1 := hu_prim.norm'_eq_one (by positivity)
    have hnorm_uinv : ‖(z ^ k)⁻¹‖ = 1 := by rw [norm_inv, hnorm_u, inv_one]
    have hnot_add_zero : z ^ k + (z ^ k)⁻¹ ≠ 0 := fun hsum0 ↦ by
      have hsq : (z ^ k) ^ 2 = -1 := eq_neg_of_add_eq_zero_left <| by
        calc (z ^ k) ^ 2 + 1 = z ^ k * (z ^ k + (z ^ k)⁻¹) := by
              rw [mul_add, mul_inv_cancel₀ (hu_prim.ne_zero (by positivity)), sq]
          _ = 0 := by rw [hsum0, mul_zero]
      have h4 : (z ^ k) ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq]; norm_num
      exact absurd (Nat.le_of_dvd (by norm_num) (hu_prim.dvd_of_pow_eq_one 4 h4)) (by omega)
    have hnot_pm4 : ∀ s : ℝ, (s = 4 ∨ s = -4) → z ^ k + (z ^ k)⁻¹ ≠ (s : ℂ) := fun s hs heq ↦ by
      have htri := norm_add_le (z ^ k) (z ^ k)⁻¹
      rw [heq, Complex.norm_real, hnorm_u, hnorm_uinv] at htri
      rcases hs with rfl | rfl <;> norm_num at htri
    rcases sq_eq_one_iff.mp hw_sq with hw1 | hw1 <;> rcases hc with rfl | rfl <;>
      simp only [hw1, inv_one, inv_neg] <;> intro hsum
    · exact hnot_add_zero (by linear_combination hsum)
    · exact hnot_pm4 (-4) (Or.inr rfl) (by push_cast; linear_combination hsum)
    · exact hnot_pm4 4 (Or.inl rfl) (by push_cast; linear_combination hsum)
    · exact hnot_add_zero (by linear_combination hsum)
  · have hu_half : (z ^ k) ^ (2 ^ (β - 1)) = -1 := by
      have h2 : ((z ^ k) ^ (2 ^ (β - 1))) ^ 2 = 1 := by
        rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel (by omega), hu_prim.pow_eq_one]
      exact (sq_eq_one_iff.mp h2).resolve_left <| hu_prim.pow_ne_one_of_pos_of_lt (by positivity)
        (pow_lt_pow_right₀ one_lt_two (Nat.sub_lt (by omega) one_pos))
    have hw_half : (z ^ ℓ) ^ (2 ^ (β - 1)) = 1 := by
      obtain ⟨m, rfl⟩ := hℓ
      rw [← pow_mul, show 2 * m * 2 ^ (β - 1) = 2 ^ β * m by
        obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : β ≠ 0)
        rw [ht, Nat.succ_sub_one, pow_succ']; ring, pow_mul, hz.pow_eq_one, one_pow]
    have huw₁ : z ^ k ≠ z ^ ℓ := fun h ↦ by
      apply_fun (· ^ (2 ^ (β - 1))) at h; rw [hu_half, hw_half] at h; norm_num at h
    have huw₂ : (z ^ k)⁻¹ ≠ z ^ ℓ := fun h ↦ by
      apply_fun (· ^ (2 ^ (β - 1))) at h
      rw [inv_pow, hu_half, inv_neg, inv_one, hw_half] at h; norm_num at h
    exact paired_pow_distinct_ne_zero hβ hz hu_prim ⟨ℓ, rfl⟩ hw_sq huw₁ huw₂ hc

/-- Paired-exponent nonvanishing lemma (both `k` and `ℓ` odd, `c = -2 ∨ c = 2`), holding for all
`1 ≤ j ≤ 2 ^ α - 1`. -/
theorem add_paired_pow_ne_zero_of_odd_odd {α : ℕ} (hα : 3 ≤ α) {ω : ℂ}
    (hω : IsPrimitiveRoot ω (2 ^ α)) {c : ℤ} (hc : c = -2 ∨ c = 2) {j k ℓ : ℕ}
    (hj : 1 ≤ j ∧ j ≤ 2 ^ α - 1) (hk : Odd k) (hℓ : Odd ℓ) :
    (c : ℂ) + (ω ^ j) ^ k + ((ω ^ j) ^ k)⁻¹ + (ω ^ j) ^ ℓ + ((ω ^ j) ^ ℓ)⁻¹ ≠ 0 := by
  obtain ⟨β, hβ1, _, hz⟩ := isPrimitiveRoot_pow_two_pow (by omega) hω hj
  set z := ω ^ j
  rcases Nat.lt_trichotomy β 2 with hβ_lt | rfl | hβ_gt
  · have hz_neg : z = -1 :=
      eq_neg_one_of_isPrimitiveRoot_two (by rwa [show β = 1 from by omega, pow_one] at hz)
    rw [hz_neg, hk.neg_one_pow, hℓ.neg_one_pow]; rcases hc with rfl | rfl <;> norm_num
  · have hz2 := sq_eq_neg_one_of_isPrimitiveRoot_four (by simpa using hz)
    rw [add_assoc (c : ℂ) (z ^ k) _, pair_sum_zero_of_sq_eq_neg_one hz2 hk, add_zero,
      add_assoc (c : ℂ) (z ^ ℓ) _, pair_sum_zero_of_sq_eq_neg_one hz2 hℓ, add_zero]
    rcases hc with rfl | rfl <;> norm_num
  · have hk_cop : Nat.Coprime k (2 ^ β) :=
      ((Nat.prime_two.coprime_iff_not_dvd.mpr hk.not_two_dvd_nat).symm).pow_right β
    have hℓ_cop : Nat.Coprime ℓ (2 ^ β) :=
      ((Nat.prime_two.coprime_iff_not_dvd.mpr hℓ.not_two_dvd_nat).symm).pow_right β
    have hu_prim := hz.pow_of_coprime k hk_cop
    have hw_prim := hz.pow_of_coprime ℓ hℓ_cop
    have h8 : 8 ≤ 2 ^ β := calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ β := Nat.pow_le_pow_right Nat.two_pos hβ_gt
    have hw_sq : (z ^ ℓ) ^ 2 ≠ 1 := fun h ↦
      absurd (Nat.le_of_dvd Nat.two_pos (hw_prim.dvd_of_pow_eq_one 2 h)) (by omega)
    by_cases heq : z ^ k = z ^ ℓ ∨ (z ^ k)⁻¹ = z ^ ℓ
    · have hnorm_z : ‖z‖ = 1 := hz.norm'_eq_one (by positivity)
      have hnu : ‖z ^ k‖ = 1 := by rw [norm_pow, hnorm_z, one_pow]
      have hnu_inv : ‖(z ^ k)⁻¹‖ = 1 := by rw [norm_inv, hnu, inv_one]
      have hpair : (c : ℂ) + 2 * z ^ k + 2 * (z ^ k)⁻¹ ≠ 0 :=
        two_add_two_mul_add_two_mul_ne_zero (by omega) hu_prim.pow_eq_one hnu hnu_inv hc
      rcases heq with h | h
      · rw [← h]; exact fun hs ↦ hpair (by linear_combination hs)
      · have hinv : (z ^ ℓ)⁻¹ = z ^ k := by rw [← h, inv_inv]
        rw [hinv, ← h]; exact fun hs ↦ hpair (by linear_combination hs)
    · push Not at heq
      exact paired_pow_distinct_ne_zero hβ_gt hz hu_prim ⟨ℓ, rfl⟩ hw_sq heq.1 heq.2 hc

/-- Paired-exponent nonvanishing lemma (`Odd k`, `4 ∣ ℓ`, `c = 2`), holding for all
`1 ≤ j ≤ 2 ^ α - 1`. -/
theorem two_add_paired_pow_ne_zero_of_odd_four_dvd {α : ℕ} (hα : 3 ≤ α) {ω : ℂ}
    (hω : IsPrimitiveRoot ω (2 ^ α)) {j k ℓ : ℕ} (hj : 1 ≤ j ∧ j ≤ 2 ^ α - 1)
    (hk : Odd k) (hℓ : 4 ∣ ℓ) :
    (2 : ℂ) + (ω ^ j) ^ k + ((ω ^ j) ^ k)⁻¹ + (ω ^ j) ^ ℓ + ((ω ^ j) ^ ℓ)⁻¹ ≠ 0 := by
  obtain ⟨β, hβ1, _, hz⟩ := isPrimitiveRoot_pow_two_pow (by omega) hω hj
  set z := ω ^ j
  rcases Nat.lt_trichotomy β 2 with hβ_lt | rfl | hβ_gt
  · have hz_neg : z = -1 :=
      eq_neg_one_of_isPrimitiveRoot_two (by rwa [show β = 1 from by omega, pow_one] at hz)
    obtain ⟨m, rfl⟩ := hℓ
    have hzl : z ^ (4 * m) = 1 := by
      rw [hz_neg, show 4 * m = 2 * (2 * m) by ring, pow_mul, neg_one_sq, one_pow]
    rw [hzl, hz_neg, hk.neg_one_pow]; norm_num
  · have hz4 : z ^ 4 = 1 := by simpa using hz.pow_eq_one
    have hz2 := sq_eq_neg_one_of_isPrimitiveRoot_four (by simpa using hz)
    obtain ⟨m, rfl⟩ := hℓ
    have hzl : z ^ (4 * m) = 1 := by rw [pow_mul, hz4, one_pow]
    rw [add_assoc (2 : ℂ) _ _, pair_sum_zero_of_sq_eq_neg_one hz2 hk, add_zero, hzl]; norm_num
  · exact paired_pow_odd_even_ge_three hβ_gt hz (Or.inr rfl) hk (dvd_trans (by norm_num) hℓ)

/-- Paired-exponent nonvanishing lemma (`Odd k`, `ℓ % 4 = 2`, `c = -2`), holding for all
`1 ≤ j ≤ 2 ^ α - 1`. -/
theorem neg_two_add_paired_pow_ne_zero_of_odd_mod_four_eq_two {α : ℕ} (hα : 3 ≤ α) {ω : ℂ}
    (hω : IsPrimitiveRoot ω (2 ^ α)) {j k ℓ : ℕ} (hj : 1 ≤ j ∧ j ≤ 2 ^ α - 1)
    (hk : Odd k) (hℓ : ℓ % 4 = 2) :
    (-2 : ℂ) + (ω ^ j) ^ k + ((ω ^ j) ^ k)⁻¹ + (ω ^ j) ^ ℓ + ((ω ^ j) ^ ℓ)⁻¹ ≠ 0 := by
  obtain ⟨β, hβ1, _, hz⟩ := isPrimitiveRoot_pow_two_pow (by omega) hω hj
  set z := ω ^ j
  have hℓ_even : 2 ∣ ℓ := by omega
  rcases Nat.lt_trichotomy β 2 with hβ_lt | rfl | hβ_gt
  · have hz_neg : z = -1 :=
      eq_neg_one_of_isPrimitiveRoot_two (by rwa [show β = 1 from by omega, pow_one] at hz)
    obtain ⟨m, rfl⟩ := hℓ_even
    have hzl : z ^ (2 * m) = 1 := by rw [hz_neg, pow_mul, neg_one_sq, one_pow]
    rw [hzl, hz_neg, hk.neg_one_pow]; norm_num
  · have hz4 : z ^ 4 = 1 := by simpa using hz.pow_eq_one
    have hz2 := sq_eq_neg_one_of_isPrimitiveRoot_four (by simpa using hz)
    have hzl : z ^ ℓ = -1 := by rw [pow_eq_pow_mod hz4, hℓ, hz2]
    rw [add_assoc (-2 : ℂ) _ _, pair_sum_zero_of_sq_eq_neg_one hz2 hk, add_zero, hzl]; norm_num
  · simpa using paired_pow_odd_even_ge_three hβ_gt hz (Or.inl rfl) hk hℓ_even

/-! ### Prime `3` root sums -/

private lemma coeff_filter_card_eq_of_sum_eq_zero {p α k : ℕ} (hp : p.Prime) (hα : 0 < α)
    {ω : ℂ} (hω : IsPrimitiveRoot ω (p ^ α)) {b₀ : ℤ} {i : Fin k → ℕ}
    (hi : ∀ t, 1 ≤ i t ∧ i t ≤ p ^ α - 1) (hsum : (b₀ : ℂ) + ∑ t : Fin k, ω ^ i t = 0)
    {j : ℕ} (hj₁ : 1 ≤ j) (hj₂ : j ≤ p - 1) :
    (((Finset.univ.filter fun t : Fin k ↦ i t = j * p ^ (α - 1)).card : ℕ) : ℤ) = b₀ := by
  let P : ℤ[X] := C b₀ + ∑ t : Fin k, C (1 : ℤ) * X ^ i t
  have hP_eval : Polynomial.aeval ω P = 0 := by
    simpa [P, map_add, map_sum, map_mul, map_pow, aeval_C, aeval_X, eq_intCast] using hsum
  obtain ⟨Ψ, hΨ⟩ := cyclotomic_dvd_int_of_aeval_zero (pow_pos hp.pos α) hω P hP_eval
  have hcoeff := coeff_prime_pow_sum_eq_of_cyclotomic_mul hp hα b₀ (fun _ ↦ 1) i hi hΨ hj₂
  have hpow_ne : (j * p ^ (α - 1) : ℕ) ≠ 0 :=
    Nat.ne_of_gt (mul_pos hj₁ (pow_pos hp.pos (α - 1)))
  have hcoeff_card : P.coeff (j * p ^ (α - 1)) =
      (((Finset.univ.filter fun t : Fin k ↦ i t = j * p ^ (α - 1)).card : ℕ) : ℤ) := by
    rw [Finset.card_filter]
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_C, hpow_ne, ↓reduceIte,
      Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, zero_add, Nat.cast_sum,
      Nat.cast_ite, Nat.cast_one, Nat.cast_zero, eq_comm]
  rw [← hcoeff_card]
  exact hcoeff

/-- For `0 < α`, a primitive `3 ^ α`-th root of unity `ω : ℂ`, `b₀ ∈ ℤ \ {0, 1}`, and
exponents `1 ≤ i t ≤ 3 ^ α - 1` not forming two distinct pairs of equal values,
`(b₀ : ℂ) + ∑ t : Fin 4, ω ^ i t ≠ 0`. -/
theorem add_sum_four_pow_ne_zero_of_isPrimitiveRoot_three_pow {α : ℕ} (hα : 0 < α) {ω : ℂ}
    (hω : IsPrimitiveRoot ω (3 ^ α)) {b₀ : ℤ} (hb₀ : b₀ ≠ 0 ∧ b₀ ≠ 1) {i : Fin 4 → ℕ}
    (hi : ∀ t, 1 ≤ i t ∧ i t ≤ 3 ^ α - 1)
    (hnp : ¬ ∃ r₁ r₂ r₃ r₄ : Fin 4,
      r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₁ ≠ r₄ ∧ r₂ ≠ r₃ ∧ r₂ ≠ r₄ ∧ r₃ ≠ r₄ ∧
      i r₁ = i r₂ ∧ i r₃ = i r₄ ∧ i r₁ ≠ i r₃) :
    (b₀ : ℂ) + ∑ t : Fin 4, ω ^ i t ≠ 0 := by
  by_cases hb₀_neg : b₀ < 0
  · set c₀ : ℤ := -b₀
    have hc₀ : 0 < c₀ := by omega
    simpa [c₀] using neg_add_sum_pow_ne_zero_of_isPrimitiveRoot_prime_pow hα Nat.prime_three hω hc₀
      (fun _ ↦ one_pos) hi
  · have hb₀_ge : 2 ≤ b₀ := by omega
    intro hsum
    let A := Finset.univ.filter fun t : Fin 4 ↦ i t = 1 * 3 ^ (α - 1)
    let B := Finset.univ.filter fun t : Fin 4 ↦ i t = 2 * 3 ^ (α - 1)
    have hA : (A.card : ℤ) = b₀ :=
      coeff_filter_card_eq_of_sum_eq_zero Nat.prime_three hα hω hi hsum le_rfl (by omega)
    have hB : (B.card : ℤ) = b₀ :=
      coeff_filter_card_eq_of_sum_eq_zero Nat.prime_three hα hω hi hsum (j := 2) (by omega)
        (by decide)
    have h3_pos : 0 < 3 ^ (α - 1) := pow_pos (by norm_num) (α - 1)
    have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun t _ htA htB ↦ by omega
    have hcard_le : A.card + B.card ≤ 4 := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact (Finset.card_le_univ _).trans_eq (by simp)
    obtain ⟨r₁, hr₁, r₂, hr₂, hr₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
    obtain ⟨r₃, hr₃, r₄, hr₄, hr₃₄⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
    have hne : ∀ a ∈ A, ∀ b ∈ B, a ≠ b := fun a ha b hb h ↦
      Finset.disjoint_left.mp hdisj ha (h ▸ hb)
    have h13 := hne r₁ hr₁ r₃ hr₃; have h14 := hne r₁ hr₁ r₄ hr₄
    have h23 := hne r₂ hr₂ r₃ hr₃; have h24 := hne r₂ hr₂ r₄ hr₄
    rw [Finset.mem_filter] at hr₁ hr₂ hr₃ hr₄
    exact hnp ⟨r₁, r₂, r₃, r₄, hr₁₂, h13, h14, h23, h24, hr₃₄,
      hr₁.2.trans hr₂.2.symm, hr₃.2.trans hr₄.2.symm, by omega⟩

/-- For `0 < α`, a primitive `3 ^ α`-th root of unity `ω : ℂ`, `1 ≤ i'₁, i'₃ ≤ 3 ^ α - 1`,
`¬ 3 ∣ i₁`, `3 ∣ i₃`, `i₁ * j ≡ i'₁ [MOD 3 ^ α]`, and `i₃ * j ≡ i'₃ [MOD 3 ^ α]`,
`(2 : ℂ) + 2 * ω ^ i'₁ + 2 * ω ^ i'₃ ≠ 0`. -/
theorem two_add_two_mul_pow_ne_zero_of_modEq_three_pow {α : ℕ} (hα : 0 < α) {ω : ℂ}
    (hω : IsPrimitiveRoot ω (3 ^ α)) {i₁ i₃ i'₁ i'₃ j : ℕ}
    (hi'₁ : 1 ≤ i'₁ ∧ i'₁ ≤ 3 ^ α - 1) (hi'₃ : 1 ≤ i'₃ ∧ i'₃ ≤ 3 ^ α - 1)
    (hnd₁ : ¬ 3 ∣ i₁) (hd₃ : 3 ∣ i₃)
    (hm₁ : i₁ * j ≡ i'₁ [MOD 3 ^ α]) (hm₃ : i₃ * j ≡ i'₃ [MOD 3 ^ α]) :
    (2 : ℂ) + 2 * ω ^ i'₁ + 2 * ω ^ i'₃ ≠ 0 := by
  intro hsum
  let b : Fin 2 → ℤ := ![2, 2]
  let idx : Fin 2 → ℕ := ![i'₁, i'₃]
  let P : ℤ[X] := C (2 : ℤ) + ∑ t : Fin 2, C (b t) * X ^ idx t
  have hP_eval : Polynomial.aeval ω P = 0 := by
    simp only [P, b, idx, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_add, map_mul, map_pow, map_ofNat, aeval_X]
    linear_combination hsum
  obtain ⟨Ψ, hΨ⟩ := cyclotomic_dvd_int_of_aeval_zero (pow_pos (by norm_num) α) hω P hP_eval
  have hidx : ∀ t : Fin 2, 1 ≤ idx t ∧ idx t ≤ 3 ^ α - 1 := fun t ↦ by
    fin_cases t <;> simpa [idx] using ‹_›
  have hc1 := coeff_prime_pow_sum_eq_of_cyclotomic_mul Nat.prime_three hα 2 b idx hidx hΨ
    (j := 1) (by decide)
  have hc2 := coeff_prime_pow_sum_eq_of_cyclotomic_mul Nat.prime_three hα 2 b idx hidx hΨ
    (j := 2) (by decide)
  have hcoeff_eq : ∀ {m : ℕ}, 0 < m → P.coeff m = 2 → m = i'₁ ∨ m = i'₃ := by
    intro m hm hcm
    simp only [P, b, idx, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Polynomial.coeff_add, Polynomial.coeff_C, hm.ne', ↓reduceIte,
      Polynomial.coeff_C_mul_X_pow] at hcm
    by_cases h1 : m = i'₁
    · exact Or.inl h1
    · by_cases h2 : m = i'₃ <;> [exact Or.inr h2; simp [h1, h2] at hcm]
  have h3_pos : 0 < 3 ^ (α - 1) := pow_pos (by norm_num) (α - 1)
  have hm1_or := hcoeff_eq (by omega) hc1
  have hm2_or := hcoeff_eq (by omega) hc2
  have hdvd_i'₁ : 3 ^ (α - 1) ∣ i'₁ := by
    rcases hm1_or with h | h
    · exact ⟨1, by omega⟩
    · rcases hm2_or with h' | h' <;> [exact ⟨2, by omega⟩; omega]
  have hdvd_mul₁ : 3 ^ (α - 1) ∣ i₁ * j :=
    (hm₁.dvd_iff (pow_dvd_pow 3 (Nat.sub_le α 1))).mpr hdvd_i'₁
  have hcop₁ : Nat.Coprime i₁ (3 ^ (α - 1)) :=
    ((Nat.prime_three.coprime_iff_not_dvd.mpr hnd₁).symm).pow_right (α - 1)
  have hdvd_j : 3 ^ (α - 1) ∣ j := hcop₁.symm.dvd_of_dvd_mul_left hdvd_mul₁
  have hdvd_mul₃ : 3 ^ α ∣ i₃ * j := by
    obtain ⟨q, rfl⟩ := hd₃; obtain ⟨r, rfl⟩ := hdvd_j
    have hpow : 3 ^ α = 3 * 3 ^ (α - 1) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hα.ne'; rw [Nat.succ_sub_one, pow_succ']
    rw [hpow]; exact ⟨q * r, by ring⟩
  have hdvd_i'₃ : 3 ^ α ∣ i'₃ := (hm₃.dvd_iff dvd_rfl).mp hdvd_mul₃
  have hle := Nat.le_of_dvd hi'₃.1 hdvd_i'₃; omega

/-! ### Prime `5` root sums -/

private lemma five_pow_filter_disjoint (α : ℕ) (i : Fin 4 → ℕ) :
    ∀ j₁ j₂ : Fin 4, j₁ ≠ j₂ →
      Disjoint (Finset.univ.filter fun t : Fin 4 ↦ i t = (j₁.1 + 1) * 5 ^ (α - 1))
        (Finset.univ.filter fun t : Fin 4 ↦ i t = (j₂.1 + 1) * 5 ^ (α - 1)) := by
  intro j₁ j₂ hne
  rw [Finset.disjoint_filter]
  intro t _ ht₁ ht₂
  have h5_pos : 0 < 5 ^ (α - 1) := pow_pos (by norm_num) (α - 1)
  exact hne (Fin.ext (by nlinarith [ht₁.symm.trans ht₂]))

/-- For `0 < α`, a primitive `5 ^ α`-th root of unity `ω : ℂ`, `b₀ ∈ ℤ \ {0, 1}`, and
`1 ≤ i t ≤ 5 ^ α - 1`, `(b₀ : ℂ) + ∑ t : Fin 4, ω ^ i t ≠ 0`. -/
theorem add_sum_four_pow_ne_zero_of_isPrimitiveRoot_five_pow {α : ℕ} (hα : 0 < α) {ω : ℂ}
    (hω : IsPrimitiveRoot ω (5 ^ α)) {b₀ : ℤ} (hb₀ : b₀ ≠ 0 ∧ b₀ ≠ 1) {i : Fin 4 → ℕ}
    (hi : ∀ t, 1 ≤ i t ∧ i t ≤ 5 ^ α - 1) :
    (b₀ : ℂ) + ∑ t : Fin 4, ω ^ i t ≠ 0 := by
  by_cases hb₀_neg : b₀ < 0
  · set c₀ : ℤ := -b₀
    have hc₀ : 0 < c₀ := by omega
    simpa [c₀] using neg_add_sum_pow_ne_zero_of_isPrimitiveRoot_prime_pow hα
      (by decide : Nat.Prime 5) hω hc₀ (fun _ ↦ one_pos) hi
  · have hb₀_ge : 2 ≤ b₀ := by omega
    intro hsum
    let A : Fin 4 → Finset (Fin 4) := fun j ↦
      Finset.univ.filter fun t : Fin 4 ↦ i t = (j.1 + 1) * 5 ^ (α - 1)
    have hA : ∀ j : Fin 4, ((A j).card : ℤ) = b₀ := fun j ↦
      coeff_filter_card_eq_of_sum_eq_zero (by decide : Nat.Prime 5) hα hω hi hsum
        (j := j.1 + 1) (by omega) (by have := j.isLt; omega)
    have hsum_le : ∑ j : Fin 4, (A j).card ≤ 4 := by
      rw [← Finset.card_biUnion fun a _ b _ hab ↦ five_pow_filter_disjoint α i a b hab]
      exact (Finset.card_le_univ _).trans_eq (by simp)
    have hsum_ge : 8 ≤ ∑ j : Fin 4, (A j).card := by
      have h8 : ∑ _j : Fin 4, 2 ≤ ∑ j : Fin 4, (A j).card :=
        Finset.sum_le_sum fun j _ ↦ by have := hA j; omega
      simpa using h8
    omega

private lemma five_pow_root_sum_one_mem_image {α : ℕ} (hα : 0 < α) {ω : ℂ}
    (hω : IsPrimitiveRoot ω (5 ^ α)) {i : Fin 4 → ℕ} (hi : ∀ t, 1 ≤ i t ∧ i t ≤ 5 ^ α - 1)
    (hsum : (1 : ℂ) + ∑ t : Fin 4, ω ^ i t = 0) :
    Function.Injective i ∧ ∀ t : Fin 4, ∃ e : Fin 4, i t = (e.1 + 1) * 5 ^ (α - 1) := by
  let A : Fin 4 → Finset (Fin 4) := fun j ↦
    Finset.univ.filter fun t : Fin 4 ↦ i t = (j.1 + 1) * 5 ^ (α - 1)
  have hA : ∀ j : Fin 4, (A j).card = 1 := fun j ↦ Int.ofNat.inj <|
    coeff_filter_card_eq_of_sum_eq_zero (by decide : Nat.Prime 5) hα hω
      (b₀ := (1 : ℤ)) hi (by simpa using hsum) (j := j.1 + 1) (by omega) (by have := j.isLt; omega)
  have hunion_eq : Finset.univ.biUnion A = Finset.univ := Finset.eq_univ_of_card _ <| by
    rw [Finset.card_biUnion fun a _ b _ hab ↦ five_pow_filter_disjoint α i a b hab]
    dsimp only [A] at hA; simp [hA]
  have hmem : ∀ t : Fin 4, ∃ e : Fin 4, i t = (e.1 + 1) * 5 ^ (α - 1) := fun t ↦ by
    have ht : t ∈ Finset.univ.biUnion A := by rw [hunion_eq]; exact Finset.mem_univ t
    obtain ⟨e, _, hte⟩ := Finset.mem_biUnion.mp ht
    exact ⟨e, (Finset.mem_filter.mp hte).2⟩
  refine ⟨fun t₁ t₂ heq ↦ ?_, hmem⟩
  obtain ⟨e₁, he₁⟩ := hmem t₁
  obtain ⟨e₂, he₂⟩ := hmem t₂
  have h5_pos : 0 < 5 ^ (α - 1) := pow_pos (by norm_num) (α - 1)
  have he_eq : e₁ = e₂ := Fin.ext (by nlinarith [he₁, he₂, heq])
  subst he_eq
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (hA e₁)
  have ht₁ : t₁ ∈ A e₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₁⟩
  have ht₂ : t₂ ∈ A e₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₂⟩
  rw [ha, Finset.mem_singleton] at ht₁ ht₂
  exact ht₁.trans ht₂.symm

/-- For `0 < α`, a primitive `5 ^ α`-th root of unity `ω : ℂ`, `b₀ ∈ ℤ \ {0}`, non-injective
`i : Fin 4 → ℕ`, and `1 ≤ i t ≤ 5 ^ α - 1`, `(b₀ : ℂ) + ∑ t : Fin 4, ω ^ i t ≠ 0`. -/
theorem add_sum_four_pow_ne_zero_of_not_injective_five_pow {α : ℕ} (hα : 0 < α) {ω : ℂ}
    (hω : IsPrimitiveRoot ω (5 ^ α)) {b₀ : ℤ} (hb₀ : b₀ ≠ 0) {i : Fin 4 → ℕ}
    (hninj : ¬ Function.Injective i) (hi : ∀ t, 1 ≤ i t ∧ i t ≤ 5 ^ α - 1) :
    (b₀ : ℂ) + ∑ t : Fin 4, ω ^ i t ≠ 0 := by
  by_cases hb₀_one : b₀ = 1
  · subst hb₀_one
    intro hsum
    exact hninj (five_pow_root_sum_one_mem_image hα hω hi (by simpa using hsum)).1
  · exact add_sum_four_pow_ne_zero_of_isPrimitiveRoot_five_pow hα hω ⟨hb₀, hb₀_one⟩ hi

private lemma five_pow_sub_one_dvd_of_modEq {α a b j : ℕ} {e : Fin 4}
    (hndvd : ¬ 5 ∣ a) (hmod : a * j ≡ b [MOD 5 ^ α]) (he : b = (e.1 + 1) * 5 ^ (α - 1)) :
    5 ^ (α - 1) ∣ j := by
  have hdvd_mul : 5 ^ (α - 1) ∣ a * j :=
    (hmod.dvd_iff (pow_dvd_pow 5 (Nat.sub_le α 1))).mpr ⟨e.1 + 1, by linarith⟩
  have hcop : Nat.Coprime a (5 ^ (α - 1)) :=
    (((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hndvd).symm).pow_right (α - 1)
  exact hcop.symm.dvd_of_dvd_mul_left hdvd_mul

private lemma five_pow_eq_five_mul {α : ℕ} (hα : 0 < α) : 5 ^ α = 5 * 5 ^ (α - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hα.ne'; rw [Nat.succ_sub_one, pow_succ']

/-- Prime-`5` root-sum nonvanishing when exponents are congruent to `1, 4, 1, 4` modulo `5`:
if `ω : ℂ` is a primitive `5 ^ α`-th root of unity (`0 < α`), `1 ≤ j ≤ 5 ^ α - 1`,
`i 0 % 5 = 1`, `i 1 % 5 = 4`, `i 2 % 5 = 1`, `i 3 % 5 = 4`, and `1 ≤ i' t ≤ 5 ^ α - 1` with
`i t * j ≡ i' t [MOD 5 ^ α]`, then `(1 : ℂ) + ∑ t : Fin 4, ω ^ i' t ≠ 0`. -/
theorem rem_lan_root_sum {α j : ℕ} (hα : 0 < α) {ω : ℂ} (hω : IsPrimitiveRoot ω (5 ^ α))
    (hj : 1 ≤ j ∧ j ≤ 5 ^ α - 1) {i i' : Fin 4 → ℕ}
    (hi0 : i 0 % 5 = 1) (hi1 : i 1 % 5 = 4) (hi2 : i 2 % 5 = 1) (hi3 : i 3 % 5 = 4)
    (hi' : ∀ t, 1 ≤ i' t ∧ i' t ≤ 5 ^ α - 1 ∧ i t * j ≡ i' t [MOD 5 ^ α]) :
    (1 : ℂ) + ∑ t : Fin 4, ω ^ i' t ≠ 0 := by
  intro hsum
  obtain ⟨_, hmem⟩ := five_pow_root_sum_one_mem_image hα hω
    (fun t ↦ ⟨(hi' t).1, (hi' t).2.1⟩) hsum
  obtain ⟨e₀, he₀⟩ := hmem 0
  obtain ⟨e, hj_eq⟩ := five_pow_sub_one_dvd_of_modEq (by omega : ¬ 5 ∣ i 0) (hi' 0).2.2 he₀
  have h5_pos : 0 < 5 ^ (α - 1) := pow_pos (by norm_num) (α - 1)
  have h5α : 5 ^ α = 5 ^ (α - 1) * 5 := by rw [five_pow_eq_five_mul hα, mul_comm]
  have he_pos : 1 ≤ e := by
    by_contra h0
    have he0 : e = 0 := by omega
    rw [he0, mul_zero] at hj_eq
    omega
  have he_le : e ≤ 4 := by
    have hj_lt : j < 5 ^ α := Nat.lt_of_le_pred (by positivity) hj.2
    have : e < 5 := Nat.lt_of_mul_lt_mul_left (by linarith : 5 ^ (α - 1) * e < 5 ^ (α - 1) * 5)
    omega
  let ω' : ℂ := ω ^ (5 ^ (α - 1))
  have hω' : IsPrimitiveRoot ω' 5 := hω.pow (pow_pos (by norm_num) α) h5α
  let z : ℂ := ω' ^ e
  have hz : IsPrimitiveRoot z 5 := hω'.pow_of_coprime e (by interval_cases e <;> decide)
  have hpow_i' : ∀ t : Fin 4, ω ^ i' t = z ^ i t := fun t ↦ by
    have hi't_lt : i' t < 5 ^ α := Nat.lt_of_le_pred (by positivity) (hi' t).2.1
    have hpow_mod : ω ^ (i t * j) = ω ^ i' t := by
      rw [pow_eq_pow_mod hω.pow_eq_one, pow_eq_pow_mod hω.pow_eq_one]
      have hmod_eq : i t * j % 5 ^ α = i' t := by
        simpa [Nat.ModEq, Nat.mod_eq_of_lt hi't_lt] using (hi' t).2.2
      rw [hmod_eq, Nat.mod_eq_of_lt hi't_lt]
    rw [← hpow_mod, hj_eq]
    calc ω ^ (i t * (5 ^ (α - 1) * e)) = ω ^ ((5 ^ (α - 1) * e) * i t) := by congr 1; ring
      _ = z ^ i t := by dsimp [z, ω']; rw [pow_mul, pow_mul]
  have hz_mod : ∀ {m r : ℕ}, m % 5 = r → z ^ m = z ^ r := fun hm ↦ by
    rw [pow_eq_pow_mod hz.pow_eq_one, hm]
  have hsum_z : (1 : ℂ) + 2 * z + 2 * z ^ 4 = 0 := by
    have hrew : (1 : ℂ) + ∑ t : Fin 4, ω ^ i' t =
        (1 : ℂ) + z ^ i 0 + z ^ i 1 + z ^ i 2 + z ^ i 3 := by
      simp only [Fin.sum_univ_four, hpow_i']; ring
    rw [hrew, hz_mod hi0, hz_mod hi1, hz_mod hi2, hz_mod hi3, pow_one] at hsum
    linear_combination hsum
  let coeff : Fin 5 → ℤ := ![1, 2, 0, 0, 2]
  have hlin : ∑ k : Fin 5, (coeff k : ℂ) * z ^ k.1 = 0 := by
    rw [Fin.sum_univ_five]; simp [coeff]; linear_combination hsum_z
  have heq := (hz.sum_eq_zero_iff_forall_eq_int (by decide : Nat.Prime 5) coeff).mp hlin 0 1
  simp [coeff] at heq

/-- Prime-`5` root-sum nonvanishing when one exponent index is divisible by `5` and another is
not: if `0 < α`, `ω : ℂ` is a primitive `5 ^ α`-th root of unity, `1 ≤ i' t ≤ 5 ^ α - 1` with
`i t * j ≡ i' t [MOD 5 ^ α]`, and there exist `r, s : Fin 4` with `5 ∣ i r` and `¬ 5 ∣ i s`,
then `(1 : ℂ) + ∑ t : Fin 4, ω ^ i' t ≠ 0`. -/
theorem cor_lemb_7 {α j : ℕ} (hα : 0 < α) {ω : ℂ} (hω : IsPrimitiveRoot ω (5 ^ α))
    {i i' : Fin 4 → ℕ} (hi' : ∀ t, 1 ≤ i' t ∧ i' t ≤ 5 ^ α - 1 ∧ i t * j ≡ i' t [MOD 5 ^ α])
    (hdiv : ∃ r s : Fin 4, 5 ∣ i r ∧ ¬ 5 ∣ i s) :
    (1 : ℂ) + ∑ t : Fin 4, ω ^ i' t ≠ 0 := by
  intro hsum
  obtain ⟨_, hmem⟩ := five_pow_root_sum_one_mem_image hα hω
    (fun t ↦ ⟨(hi' t).1, (hi' t).2.1⟩) hsum
  obtain ⟨r, s, hr_dvd, hs_ndvd⟩ := hdiv
  obtain ⟨e, he⟩ := hmem s
  obtain ⟨m, hm⟩ := five_pow_sub_one_dvd_of_modEq hs_ndvd (hi' s).2.2 he
  have hdvd_mul_r : 5 ^ α ∣ i r * j := by
    obtain ⟨q, hq⟩ := hr_dvd
    rw [hq, hm, five_pow_eq_five_mul hα]; exact ⟨q * m, by ring⟩
  have hdvd_i'r : 5 ^ α ∣ i' r := ((hi' r).2.2.dvd_iff dvd_rfl).mp hdvd_mul_r
  have hle := Nat.le_of_dvd (hi' r).1 hdvd_i'r
  have hr_ub := (hi' r).2.1; omega

/-- Prime-`5` root-sum nonvanishing with `¬ 5 ∣ i 0`, `5 ∣ i 2`, and
`i t * j ≡ i' t [MOD 5 ^ α]` where `1 ≤ i' t ≤ 5 ^ α - 1`:
`(1 : ℂ) + ∑ t : Fin 4, ω ^ i' t ≠ 0`. -/
theorem lemb_7 {α j : ℕ} (hα : 0 < α) {ω : ℂ} (hω : IsPrimitiveRoot ω (5 ^ α))
    {i i' : Fin 4 → ℕ} (hi' : ∀ t, 1 ≤ i' t ∧ i' t ≤ 5 ^ α - 1 ∧ i t * j ≡ i' t [MOD 5 ^ α])
    (hnd₀ : ¬ 5 ∣ i 0) (hd₂ : 5 ∣ i 2) :
    (1 : ℂ) + ∑ t : Fin 4, ω ^ i' t ≠ 0 :=
  cor_lemb_7 hα hω hi' ⟨2, 0, hd₂, hnd₀⟩

private lemma two_add_three_pow_ne_zero_five_pow {α : ℕ} (hα : 0 < α) {ω : ℂ}
    (hω : IsPrimitiveRoot ω (5 ^ α)) {a b c : ℕ}
    (ha : 1 ≤ a ∧ a ≤ 5 ^ α - 1) (hb : 1 ≤ b ∧ b ≤ 5 ^ α - 1) (hc : 1 ≤ c ∧ c ≤ 5 ^ α - 1) :
    (2 : ℂ) + ω ^ a + ω ^ b + ω ^ c ≠ 0 := by
  intro hsum
  let idx : Fin 3 → ℕ := ![a, b, c]
  have hidx : ∀ t : Fin 3, 1 ≤ idx t ∧ idx t ≤ 5 ^ α - 1 := fun t ↦ by
    fin_cases t <;> simpa [idx] using ‹_›
  have hsum' : ((2 : ℤ) : ℂ) + ∑ t : Fin 3, ω ^ idx t = 0 := by
    simp only [idx, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Int.cast_ofNat]
    linear_combination hsum
  have h5_pos : 0 < 5 ^ (α - 1) := pow_pos (by norm_num) (α - 1)
  let A := Finset.univ.filter fun t : Fin 3 ↦ idx t = 1 * 5 ^ (α - 1)
  let B := Finset.univ.filter fun t : Fin 3 ↦ idx t = 2 * 5 ^ (α - 1)
  have hA : A.card = 2 := Int.ofNat.inj <|
    coeff_filter_card_eq_of_sum_eq_zero (by decide : Nat.Prime 5) hα hω hidx hsum'
      (j := 1) le_rfl (by decide)
  have hB : B.card = 2 := Int.ofNat.inj <|
    coeff_filter_card_eq_of_sum_eq_zero (by decide : Nat.Prime 5) hα hω hidx hsum'
      (j := 2) (by decide) (by decide)
  have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun t _ htA htB ↦ by omega
  have hle : A.card + B.card ≤ 3 := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ _).trans_eq (by simp)
  omega

/-- For `0 < α`, a primitive `5 ^ α`-th root of unity `ω : ℂ`, `1 ≤ j ≤ 5 ^ α - 1`, and
`i : Fin 4 → ℕ` with `¬ 5 ∣ i 0`, `¬ 5 ∣ i 1`, `5 ∣ i 2`,
`(1 : ℂ) + ∑ t : Fin 4, ω ^ (i t * j) ≠ 0`. -/
theorem lemb_8 {α j : ℕ} (hα : 0 < α) {ω : ℂ} (hω : IsPrimitiveRoot ω (5 ^ α))
    (hj : 1 ≤ j ∧ j ≤ 5 ^ α - 1) {i : Fin 4 → ℕ}
    (hnd₀ : ¬ 5 ∣ i 0) (hnd₁ : ¬ 5 ∣ i 1) (hd₂ : 5 ∣ i 2) :
    (1 : ℂ) + ∑ t : Fin 4, ω ^ (i t * j) ≠ 0 := by
  let i' : Fin 4 → ℕ := fun t ↦ (i t * j) % 5 ^ α
  have hmod : ∀ t, i t * j ≡ i' t [MOD 5 ^ α] := fun t ↦ (Nat.mod_modEq (i t * j) (5 ^ α)).symm
  have hrew : (1 : ℂ) + ∑ t : Fin 4, ω ^ (i t * j) = (1 : ℂ) + ∑ t : Fin 4, ω ^ i' t := by
    congr 1; exact Finset.sum_congr rfl fun t _ ↦ pow_eq_pow_mod hω.pow_eq_one
  rw [hrew]
  have hi'_lt : ∀ t, i' t < 5 ^ α := fun t ↦ Nat.mod_lt _ (pow_pos (by norm_num) α)
  have hne0 := modEq_prime_pow_ne_zero_of_not_dvd (by decide : Nat.Prime 5) hα hj
    (i := ![i 0, i 1]) (i' := ![i' 0, i' 1])
    (fun r : Fin 2 ↦ by fin_cases r <;> assumption)
    (fun r : Fin 2 ↦ by fin_cases r <;> exact hmod _)
  have hi'0_pos : 1 ≤ i' 0 := Nat.pos_of_ne_zero (hne0 0)
  have hi'1_pos : 1 ≤ i' 1 := Nat.pos_of_ne_zero (hne0 1)
  have hnorm_ω : ‖ω‖ = 1 := hω.norm'_eq_one (pow_ne_zero α (by norm_num))
  by_cases h2 : i' 2 = 0 <;> by_cases h3 : i' 3 = 0
  · simp only [Fin.sum_univ_four, Fin.isValue, h2, h3, pow_zero]
    intro hsum
    have htri : (3 : ℝ) = ‖-(3 : ℂ)‖ := by norm_num
    rw [← (show ω ^ i' 0 + ω ^ i' 1 = -3 by linear_combination hsum)] at htri
    have hle := norm_add_le (ω ^ i' 0) (ω ^ i' 1)
    rw [norm_pow, hnorm_ω, one_pow, norm_pow, hnorm_ω, one_pow] at hle; linarith
  · have hne := two_add_three_pow_ne_zero_five_pow hα hω ⟨hi'0_pos, Nat.le_pred_of_lt (hi'_lt 0)⟩
      ⟨hi'1_pos, Nat.le_pred_of_lt (hi'_lt 1)⟩ ⟨Nat.pos_of_ne_zero h3, Nat.le_pred_of_lt (hi'_lt 3)⟩
    simp only [Fin.sum_univ_four, Fin.isValue, h2, pow_zero]
    intro hsum; apply hne; linear_combination hsum
  · have hne := two_add_three_pow_ne_zero_five_pow hα hω ⟨hi'0_pos, Nat.le_pred_of_lt (hi'_lt 0)⟩
      ⟨hi'1_pos, Nat.le_pred_of_lt (hi'_lt 1)⟩ ⟨Nat.pos_of_ne_zero h2, Nat.le_pred_of_lt (hi'_lt 2)⟩
    simp only [Fin.sum_univ_four, Fin.isValue, h3, pow_zero]
    intro hsum; apply hne; linear_combination hsum
  · have hi'_pos : ∀ t : Fin 4, 1 ≤ i' t := fun t ↦ by
      fin_cases t <;> first | exact hi'0_pos | exact hi'1_pos |
        exact Nat.pos_of_ne_zero h2 | exact Nat.pos_of_ne_zero h3
    exact lemb_7 hα hω (fun t ↦ ⟨hi'_pos t, Nat.le_pred_of_lt (hi'_lt t), hmod t⟩) hnd₀ hd₂

end Papers.arxiv_2609_09414
