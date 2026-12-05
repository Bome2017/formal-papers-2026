module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bui Phuoc Minh, Songpon Sriwongsa, "Quantum
   fractional revival on zero-divisor graphs over $\mathbb{Z}_n$", arXiv:2605.00518,
   https://arxiv.org/abs/2605.00518. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00518.ZeroDivisorSpectrum

/-!
# Characteristic Polynomial of `C(Υ_{p^2 q})` and Exclusion of `-1` from Quotient Spectra

Formalizes the characteristic polynomial of the symmetrized quotient matrix `C(Υ_{p^2 q})` and
the non-membership of `-1` in `σ(C(Υ_n))` for `n ∈ {p^2 q, p_1 p_2 p_3, p^k}` in Section 5 of
*Quantum fractional revival on zero-divisor graphs over $\mathbb{Z}_n$* (`arXiv:2605.00518v1`)
under standard Lean axioms:

1. Characteristic polynomial `p2qQuotientIntPoly p q` of `C(Υ_{p^2 q})` (`\label{charpoly-p2q}`).
2. Exclusion of `-1` as an eigenvalue of `C(Υ_{p^2 q})` (`\label{no-minus-one-p2q}`).
3. Exclusion of `-1` as an eigenvalue of `C(Υ_{p_1 p_2 p_3})` (`\label{no-minus-one-p1p2p3}`).
4. Exclusion of `-1` as an eigenvalue of `C(Υ_{p^k})` for arbitrary `k : ℕ`, specializing to odd
   `k` (`\label{no-minus-one-prime-odd}`) and even `k` (`\label{no-minus-one-prime-even}`).

## Main declarations

* `p2qQuotientIntPoly`, `p2qQuotientIntPoly_def`, `eval_p2qQuotientIntPoly`,
  `mem_properDivisorsFinset_prime_sq_mul_prime_iff`, `divPrimeSqMulPrimeOrdering`,
  `card_properDivisorsFinset_prime_sq_mul_prime`, `zdgQuotientMatrix_prime_sq_mul_prime`,
  `charpoly_upsilonSymQuotMatrix_prime_sq_mul_prime`.
* `eval_neg_one_p2qQuotientIntPoly`, `eval_neg_one_p2qQuotientIntPoly_ne_zero`,
  `not_isRoot_neg_one_charpoly_upsilonSymQuotMatrix_prime_sq_mul_prime`.
* `not_isRoot_neg_one_charpoly_upsilonSymQuotMatrix_three_primes`.
* `not_isRoot_neg_one_charpoly_upsilonSymQuotMatrix_prime_pow`,
  `not_isRoot_neg_one_charpoly_upsilonSymQuotMatrix_prime_pow_odd`,
  `not_isRoot_neg_one_charpoly_upsilonSymQuotMatrix_prime_pow_even`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.00518v1`):
* Lines 1139–1144 (`\label{charpoly-p2q}`): `p2qQuotientIntPoly`,
  `divPrimeSqMulPrimeOrdering`, `card_properDivisorsFinset_prime_sq_mul_prime`,
  `charpoly_upsilonSymQuotMatrix_prime_sq_mul_prime`.
* Lines 1444–1470 (`\label{no-minus-one-p2q}`):
  `not_isRoot_neg_one_charpoly_upsilonSymQuotMatrix_prime_sq_mul_prime`.
* Lines 1472–1491 (`\label{no-minus-one-p1p2p3}`):
  `not_isRoot_neg_one_charpoly_upsilonSymQuotMatrix_three_primes`.
* Lines 1493–1547 (`\label{no-minus-one-prime-odd}`, `\label{no-minus-one-prime-even}`):
  `not_isRoot_neg_one_charpoly_upsilonSymQuotMatrix_prime_pow`,
  `not_isRoot_neg_one_charpoly_upsilonSymQuotMatrix_prime_pow_odd`,
  `not_isRoot_neg_one_charpoly_upsilonSymQuotMatrix_prime_pow_even`.
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2605_00518

/-! ### 1. Characteristic Polynomial of `C(Υ_{p^2 q})` -/

section PrimeSqMulPrimeCharpoly

/-- Integer characteristic polynomial of `C(Υ_{p^2 q})` (`\label{charpoly-p2q}`):
`x^4 - (p - 2) x^3 - 2p(p - 1)(q - 1) x^2 + p(p - 1)(p - 2)(q - 1) x + p(p - 1)^3(q - 1)^2`. -/
noncomputable def p2qQuotientIntPoly (p q : ℤ) : ℤ[X] :=
  Polynomial.X ^ 4 - Polynomial.C (p - 2) * Polynomial.X ^ 3 -
    Polynomial.C (2 * p * (p - 1) * (q - 1)) * Polynomial.X ^ 2 +
    Polynomial.C (p * (p - 1) * (p - 2) * (q - 1)) * Polynomial.X +
    Polynomial.C (p * (p - 1) ^ 3 * (q - 1) ^ 2)

/-- Definitional unfolding of `p2qQuotientIntPoly`. -/
theorem p2qQuotientIntPoly_def (p q : ℤ) :
    p2qQuotientIntPoly p q =
      Polynomial.X ^ 4 - Polynomial.C (p - 2) * Polynomial.X ^ 3 -
        Polynomial.C (2 * p * (p - 1) * (q - 1)) * Polynomial.X ^ 2 +
        Polynomial.C (p * (p - 1) * (p - 2) * (q - 1)) * Polynomial.X +
        Polynomial.C (p * (p - 1) ^ 3 * (q - 1) ^ 2) := rfl

/-- Pointwise evaluation of `p2qQuotientIntPoly`. -/
@[simp]
theorem eval_p2qQuotientIntPoly (p q x : ℤ) :
    (p2qQuotientIntPoly p q).eval x =
      x ^ 4 - (p - 2) * x ^ 3 - 2 * p * (p - 1) * (q - 1) * x ^ 2 +
        p * (p - 1) * (p - 2) * (q - 1) * x + p * (p - 1) ^ 3 * (q - 1) ^ 2 := by
  simp [p2qQuotientIntPoly]

/-- Characterization of the proper nontrivial divisors of `p ^ 2 * q` for distinct primes
`p, q`. -/
theorem mem_properDivisorsFinset_prime_sq_mul_prime_iff {p q d : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    d ∈ properDivisorsFinset (p ^ 2 * q) ↔ d = p ∨ d = q ∨ d = p ^ 2 ∨ d = p * q := by
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  rw [mem_properDivisorsFinset]
  refine ⟨fun ⟨hd, hd1, hdlt⟩ ↦ ?_, ?_⟩
  · by_cases hqd : q ∣ d
    · obtain ⟨m, rfl⟩ := hqd
      have hm : m ∣ p ^ 2 := (Nat.mul_dvd_mul_iff_left hq.pos).mp
        (by simpa [mul_comm] using hd)
      obtain ⟨i, hi2, rfl⟩ := (Nat.dvd_prime_pow hp).mp hm
      interval_cases i
      · simp
      · right; right; right; ring
      · exfalso; nlinarith [sq p, show q * p ^ 2 = p ^ 2 * q by ring]
    · have hcop : q.Coprime d := hq.coprime_iff_not_dvd.mpr hqd
      have hd_p2 : d ∣ p ^ 2 := hcop.symm.dvd_of_dvd_mul_left (by simpa [mul_comm] using hd)
      obtain ⟨i, hi2, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd_p2
      interval_cases i
      · simp at hd1
      · left; ring
      · right; right; left; rfl
  · have hp2_ge4 : 4 ≤ p ^ 2 := by nlinarith
    have hp_ne_p2 : p ≠ p ^ 2 := by nlinarith
    have hp_ne_pq : p ≠ p * q := by nlinarith
    have hq_ne_pq : q ≠ p * q := by nlinarith
    have hp2_ne_pq : p ^ 2 ≠ p * q := fun h ↦
      hpq (Nat.eq_of_mul_eq_mul_left hp.pos (by rw [← sq]; exact h))
    rintro (h | h | h | h)
    · rw [h]; exact ⟨⟨p * q, by ring⟩, hp.one_lt, by nlinarith⟩
    · rw [h]; exact ⟨⟨p ^ 2, by ring⟩, hq.one_lt, by nlinarith⟩
    · rw [h]; exact ⟨⟨q, rfl⟩, by nlinarith, by nlinarith⟩
    · rw [h]; exact ⟨⟨p, by ring⟩, by nlinarith, by nlinarith⟩

/-- Explicit ordering `![p, q, p ^ 2, p * q]` of `properDivisorsFinset (p ^ 2 * q)` for distinct
primes `p, q`. -/
def divPrimeSqMulPrimeOrdering {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Fin 4 ≃ properDivisorsFinset (p ^ 2 * q) where
  toFun
    | 0 => ⟨p, (mem_properDivisorsFinset_prime_sq_mul_prime_iff hp hq hpq).mpr (Or.inl rfl)⟩
    | 1 => ⟨q, (mem_properDivisorsFinset_prime_sq_mul_prime_iff hp hq hpq).mpr
              (Or.inr (Or.inl rfl))⟩
    | 2 => ⟨p ^ 2, (mem_properDivisorsFinset_prime_sq_mul_prime_iff hp hq hpq).mpr
              (Or.inr (Or.inr (Or.inl rfl)))⟩
    | 3 => ⟨p * q, (mem_properDivisorsFinset_prime_sq_mul_prime_iff hp hq hpq).mpr
              (Or.inr (Or.inr (Or.inr rfl)))⟩
  invFun d := if d.1 = p then 0 else if d.1 = q then 1 else if d.1 = p ^ 2 then 2 else 3
  left_inv i := by
    have hp2 : 2 ≤ p := hp.two_le
    have hq2 : 2 ≤ q := hq.two_le
    have hp2_ge4 : 4 ≤ p ^ 2 := by nlinarith
    have hq_ne_p2 : q ≠ p ^ 2 := fun h ↦ by
      have hqp : q ∣ p := hq.dvd_of_dvd_pow (by rw [← h])
      exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp).symm
    have hp2_ne_pq : p ^ 2 ≠ p * q := fun h ↦
      hpq (Nat.eq_of_mul_eq_mul_left hp.pos (by rw [← sq]; exact h))
    fin_cases i <;> simp [hpq.symm, hq_ne_p2.symm,
      show p ^ 2 ≠ p by nlinarith, show p * q ≠ p by nlinarith,
      show p * q ≠ q by nlinarith, hp2_ne_pq.symm]
  right_inv d := by
    have hp2 : 2 ≤ p := hp.two_le
    have hq2 : 2 ≤ q := hq.two_le
    have hp2_ge4 : 4 ≤ p ^ 2 := by nlinarith
    have hq_ne_p2 : q ≠ p ^ 2 := fun h ↦ by
      have hqp : q ∣ p := hq.dvd_of_dvd_pow (by rw [← h])
      exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp).symm
    have hp2_ne_pq : p ^ 2 ≠ p * q := fun h ↦
      hpq (Nat.eq_of_mul_eq_mul_left hp.pos (by rw [← sq]; exact h))
    rcases (mem_properDivisorsFinset_prime_sq_mul_prime_iff hp hq hpq).mp d.2 with h | h | h | h <;>
      ext <;> simp [h, hpq.symm, hq_ne_p2.symm,
        show p ^ 2 ≠ p by nlinarith, show p * q ≠ p by nlinarith,
        show p * q ≠ q by nlinarith, hp2_ne_pq.symm]

@[simp]
theorem divPrimeSqMulPrimeOrdering_apply {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (i : Fin 4) :
    (divPrimeSqMulPrimeOrdering hp hq hpq i : ℕ) = ![p, q, p ^ 2, p * q] i := by
  fin_cases i <;> rfl

/-- For distinct primes `p, q`, `p ^ 2 * q` has exactly `4` proper nontrivial divisors. -/
theorem card_properDivisorsFinset_prime_sq_mul_prime {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (properDivisorsFinset (p ^ 2 * q)).card = 4 := by
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card,
    ← Nat.card_congr (divPrimeSqMulPrimeOrdering hp hq hpq), Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- Explicit `4 × 4` equitable quotient matrix `zdgQuotientMatrix (p ^ 2 * q)` under the ordering
`![p, q, p ^ 2, p * q]`. -/
theorem zdgQuotientMatrix_prime_sq_mul_prime {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    let e := divPrimeSqMulPrimeOrdering hp hq hpq
    Matrix.reindex e.symm e.symm (zdgQuotientMatrix (p ^ 2 * q)) =
      Matrix.of (fun
        | (0 : Fin 4), 3 => ((p - 1 : ℤ) : ℝ)
        | 1, 2 => ((q - 1 : ℤ) : ℝ)
        | 2, 1 => ((p * (p - 1) : ℤ) : ℝ)
        | 2, 3 => ((p - 1 : ℤ) : ℝ)
        | 3, 0 => (((p - 1) * (q - 1) : ℤ) : ℝ)
        | 3, 2 => ((q - 1 : ℤ) : ℝ)
        | 3, 3 => ((p - 2 : ℤ) : ℝ)
        | _, _ => 0) := by
  intro e
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  have hp2_ge4 : 4 ≤ p ^ 2 := by nlinarith
  have hcop_pq : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  have hq_ne_p2 : q ≠ p ^ 2 := fun h ↦ by
    have hqp : q ∣ p := hq.dvd_of_dvd_pow (by rw [← h])
    exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp).symm
  have hp2_ne_pq : p ^ 2 ≠ p * q := fun h ↦
    hpq (Nat.eq_of_mul_eq_mul_left hp.pos (by rw [← sq]; exact h))
  have hphi_p : Nat.totient p = p - 1 := Nat.totient_prime hp
  have hphi_q : Nat.totient q = q - 1 := Nat.totient_prime hq
  have hphi_p2 : Nat.totient (p ^ 2) = p * (p - 1) := by
    rw [Nat.totient_prime_pow hp (by omega : 0 < 2)]; ring
  have hphi_pq : Nat.totient (p * q) = (p - 1) * (q - 1) := by
    rw [Nat.totient_mul hcop_pq, hphi_p, hphi_q]
  have hdiv_0 : (p ^ 2 * q) / p = p * q := by
    rw [show p ^ 2 * q = p * (p * q) by ring, Nat.mul_div_right _ hp.pos]
  have hdiv_1 : (p ^ 2 * q) / q = p ^ 2 := Nat.mul_div_left _ hq.pos
  have hdiv_2 : (p ^ 2 * q) / (p ^ 2) = q := Nat.mul_div_right _ (sq_pos_of_pos hp.pos)
  have hdiv_3 : (p ^ 2 * q) / (p * q) = p := by
    rw [show p ^ 2 * q = (p * q) * p by ring, Nat.mul_div_right _ (Nat.mul_pos hp.pos hq.pos)]
  have hndvd_0 : ¬ (p ^ 2 * q) ∣ p ^ 2 :=
    Nat.not_dvd_of_pos_of_lt (sq_pos_of_pos hp.pos) (by nlinarith)
  have hndvd_1 : ¬ (p ^ 2 * q) ∣ q ^ 2 := fun h ↦ by
    have hpq_dvd : p ∣ q ^ 2 := dvd_trans ⟨p * q, by ring⟩ h
    exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hpq_dvd))
  have hndvd_2 : ¬ (p ^ 2 * q) ∣ (p ^ 2) ^ 2 := fun h ↦ by
    have hq_dvd : q ∣ p ^ 4 := by
      rw [show (p ^ 2) ^ 2 = p ^ 4 by ring] at h
      exact dvd_trans ⟨p ^ 2, by ring⟩ h
    exact hpq.symm ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hq_dvd))
  have hdvd_3 : (p ^ 2 * q) ∣ (p * q) ^ 2 := ⟨q, by ring⟩
  have hndvd_01 : ¬ (p ^ 2 * q) ∣ p * q :=
    Nat.not_dvd_of_pos_of_lt (Nat.mul_pos hp.pos hq.pos) (by
      rw [sq, mul_assoc]; exact lt_mul_of_one_lt_left (Nat.mul_pos hp.pos hq.pos) hp.one_lt)
  have hndvd_02 : ¬ (p ^ 2 * q) ∣ p * p ^ 2 := fun h ↦ by
    have hq_dvd : q ∣ p ^ 3 := by
      rw [show p * p ^ 2 = p ^ 3 by ring] at h
      exact dvd_trans ⟨p ^ 2, by ring⟩ h
    exact hpq.symm ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hq_dvd))
  have hndvd_13 : ¬ (p ^ 2 * q) ∣ q * (p * q) := fun h ↦ by
    have hp2_dvd : p ^ 2 ∣ p * q ^ 2 := by
      rw [show q * (p * q) = p * q ^ 2 by ring] at h
      exact dvd_trans ⟨q, by ring⟩ h
    rw [sq] at hp2_dvd
    have hp_dvd : p ∣ q ^ 2 := (Nat.mul_dvd_mul_iff_left hp.pos).mp hp2_dvd
    exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hp_dvd))
  have hndvd_10 : ¬ (p ^ 2 * q) ∣ q * p := by rw [mul_comm q p]; exact hndvd_01
  have hndvd_20 : ¬ (p ^ 2 * q) ∣ p ^ 2 * p := by rw [mul_comm (p ^ 2) p]; exact hndvd_02
  have hndvd_31 : ¬ (p ^ 2 * q) ∣ (p * q) * q := by rw [mul_comm (p * q) q]; exact hndvd_13
  have hdvd_03 : (p ^ 2 * q) ∣ p * (p * q) := ⟨1, by ring⟩
  have hdvd_30 : (p ^ 2 * q) ∣ (p * q) * p := ⟨1, by ring⟩
  have hdvd_12 : (p ^ 2 * q) ∣ q * p ^ 2 := ⟨1, by ring⟩
  have hdvd_21 : (p ^ 2 * q) ∣ p ^ 2 * q := dvd_refl _
  have hdvd_23 : (p ^ 2 * q) ∣ p ^ 2 * (p * q) := ⟨p, by ring⟩
  have hdvd_32 : (p ^ 2 * q) ∣ (p * q) * p ^ 2 := ⟨p, by ring⟩
  have he0_val : (e 0).1 = p := rfl
  have he1_val : (e 1).1 = q := rfl
  have he2_val : (e 2).1 = p ^ 2 := rfl
  have he3_val : (e 3).1 = p * q := rfl
  have hcell_diag : ∀ k : Fin 4,
      zdgQuotientMatrix (p ^ 2 * q) (e k) (e k) =
        if (p ^ 2 * q) ∣ (e k).1 ^ 2 then (Nat.totient ((p ^ 2 * q) / (e k).1) : ℝ) - 1
        else 0 := fun k ↦ by
    simp only [zdgQuotientMatrix_apply, ↓reduceIte]
    split_ifs with h
    · have hk_mem := mem_properDivisorsFinset.mp (e k).2
      have hpos : 1 ≤ Nat.totient ((p ^ 2 * q) / (e k).1) :=
        Nat.totient_pos.mpr
          (Nat.div_pos (Nat.le_of_dvd (by positivity) hk_mem.1) (by omega))
      rw [Nat.cast_sub hpos, Nat.cast_one]
    · rfl
  have hcell_off : ∀ {i j : Fin 4}, i ≠ j →
      zdgQuotientMatrix (p ^ 2 * q) (e i) (e j) =
        if (p ^ 2 * q) ∣ (e i).1 * (e j).1 then (Nat.totient ((p ^ 2 * q) / (e j).1) : ℝ)
        else 0 := fun {i j} hij ↦ by
    simp only [zdgQuotientMatrix_apply, upsilonGraph_adj, e.injective.ne hij,
      ne_eq, ↓reduceIte, not_false_eq_true, true_and]
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.of_apply]
  fin_cases i <;> fin_cases j
  · rw [hcell_diag]; simp [he0_val, hndvd_0]
  · rw [hcell_off (by decide)]; simp [he0_val, he1_val, hndvd_01]
  · rw [hcell_off (by decide)]; simp [he0_val, he2_val, hndvd_02]
  · rw [hcell_off (by decide)]; simp [he0_val, he3_val, hdvd_03, hdiv_3, hphi_p,
      Nat.cast_sub (by omega : 1 ≤ p)]
  · rw [hcell_off (by decide)]; simp [he1_val, he0_val, hndvd_10]
  · rw [hcell_diag]; simp [he1_val, hndvd_1]
  · rw [hcell_off (by decide)]; simp [he1_val, he2_val, hdvd_12, hdiv_2, hphi_q,
      Nat.cast_sub (by omega : 1 ≤ q)]
  · rw [hcell_off (by decide)]; simp [he1_val, he3_val, hndvd_13]
  · rw [hcell_off (by decide)]; simp [he2_val, he0_val, hndvd_20]
  · rw [hcell_off (by decide)]; simp [he2_val, he1_val, hdiv_1, hphi_p2,
      Nat.cast_sub (by omega : 1 ≤ p)]
  · rw [hcell_diag]; simp [he2_val, hndvd_2]
  · rw [hcell_off (by decide)]; simp [he2_val, he3_val, hdvd_23, hdiv_3, hphi_p,
      Nat.cast_sub (by omega : 1 ≤ p)]
  · rw [hcell_off (by decide)]; simp [he3_val, he0_val, hdvd_30, hdiv_0, hphi_pq,
      Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : 1 ≤ q)]
  · rw [hcell_off (by decide)]; simp [he3_val, he1_val, hndvd_31]
  · rw [hcell_off (by decide)]; simp [he3_val, he2_val, hdvd_32, hdiv_2, hphi_q,
      Nat.cast_sub (by omega : 1 ≤ q)]
  · rw [hcell_diag]; simp [he3_val, hdvd_3, hdiv_3, hphi_p,
      Nat.cast_sub (by omega : 1 ≤ p)]; ring

private lemma det_fin_four {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    A.det =
      A 0 0 * (A.submatrix Fin.succ (Fin.succAbove 0)).det -
      A 0 1 * (A.submatrix Fin.succ (Fin.succAbove 1)).det +
      A 0 2 * (A.submatrix Fin.succ (Fin.succAbove 2)).det -
      A 0 3 * (A.submatrix Fin.succ (Fin.succAbove 3)).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul,
    Fin.val_two, Even.neg_one_pow (by decide : Even 2),
    show (3 : Fin 4).1 = 3 from rfl, Odd.neg_one_pow (by decide : Odd 3)]
  ring

/-- **Characteristic polynomial of `C(Υ_{p^2 q})`** (`\label{charpoly-p2q}`): for distinct primes
`p, q`, `(upsilonSymQuotMatrix (p ^ 2 * q)).charpoly` equals `p2qQuotientIntPoly p q` cast to
`ℝ[X]`. -/
theorem charpoly_upsilonSymQuotMatrix_prime_sq_mul_prime {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (upsilonSymQuotMatrix (p ^ 2 * q)).charpoly =
      (p2qQuotientIntPoly p q).map (Int.castRingHom ℝ) := by
  have : NeZero (p ^ 2 * q) := ⟨Nat.mul_ne_zero (pow_ne_zero 2 hp.ne_zero) hq.ne_zero⟩
  let e := divPrimeSqMulPrimeOrdering hp hq hpq
  rw [charpoly_upsilonSymQuotMatrix_eq_zdgQuotientMatrix,
    ← Matrix.charpoly_reindex e.symm (zdgQuotientMatrix (p ^ 2 * q)),
    zdgQuotientMatrix_prime_sq_mul_prime hp hq hpq,
    Matrix.charpoly, det_fin_four,
    Matrix.det_fin_three, Matrix.det_fin_three, Matrix.det_fin_three, Matrix.det_fin_three]
  simp [Matrix.charmatrix, p2qQuotientIntPoly, Fin.succAbove, map_ofNat]
  ring

end PrimeSqMulPrimeCharpoly

/-! ### 2. Theorem 5.21: Exclusion of `-1` for `n = p^2 q` -/

section PrimeSqMulPrimeExclusion

/-- Factored evaluation of `p2qQuotientIntPoly p q` at `-1` (`main.tex` lines 1455–1463). -/
theorem eval_neg_one_p2qQuotientIntPoly (p q : ℤ) :
    (p2qQuotientIntPoly p q).eval (-1) =
      (p - 1) * (p * (q - 1) * ((p - 1) ^ 2 * (q - 1) - p) + 1) := by
  simp only [eval_p2qQuotientIntPoly]
  ring

/-- For primes `p, q`, `(p2qQuotientIntPoly p q).eval (-1) ≠ 0`. -/
theorem eval_neg_one_p2qQuotientIntPoly_ne_zero {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (p2qQuotientIntPoly p q).eval (-1) ≠ 0 := by
  rw [eval_neg_one_p2qQuotientIntPoly]
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  have hq2 : (2 : ℤ) ≤ q := by exact_mod_cast hq.two_le
  have hp1_ne : (p : ℤ) - 1 ≠ 0 := by omega
  refine mul_ne_zero hp1_ne ?_
  by_cases hp_eq2 : (p : ℤ) = 2
  · rw [hp_eq2]
    by_cases hq_eq2 : (q : ℤ) = 2
    · rw [hq_eq2]; norm_num
    · have hq3 : (3 : ℤ) ≤ q := by omega
      nlinarith
  · have hp3 : (3 : ℤ) ≤ p := by omega
    have hq1_ge : (1 : ℤ) ≤ q - 1 := by omega
    have hp1_sq_ge : (4 : ℤ) ≤ (p - 1) ^ 2 := by nlinarith
    have hinner : (1 : ℤ) ≤ (p - 1) ^ 2 * (q - 1) - p := by nlinarith
    have hpq1_pos : (0 : ℤ) ≤ p * (q - 1) := by nlinarith
    have hprod_nonneg : (0 : ℤ) ≤ p * (q - 1) * ((p - 1) ^ 2 * (q - 1) - p) :=
      mul_nonneg hpq1_pos (by omega)
    linarith

/-- **Theorem 5.21 (`\label{no-minus-one-p2q}`)**: for distinct primes `p, q`, `-1` is not an
eigenvalue of `C(Υ_{p^2 q})`. -/
theorem not_isRoot_neg_one_charpoly_upsilonSymQuotMatrix_prime_sq_mul_prime {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ¬ (upsilonSymQuotMatrix (p ^ 2 * q)).charpoly.IsRoot (-1) := by
  rw [Polynomial.IsRoot, charpoly_upsilonSymQuotMatrix_prime_sq_mul_prime hp hq hpq]
  have heval : ((p2qQuotientIntPoly p q).map (Int.castRingHom ℝ)).eval (-1) =
      (((p2qQuotientIntPoly p q).eval (-1) : ℤ) : ℝ) := by
    simp [p2qQuotientIntPoly]; ring
  rw [heval, Int.cast_eq_zero]
  exact eval_neg_one_p2qQuotientIntPoly_ne_zero hp hq

end PrimeSqMulPrimeExclusion

/-! ### Shared Eigenvector Criterion at `-1` -/

section EigenvectorCriterion

private lemma not_isRoot_neg_one_charpoly_of_add_one_mulVec_eq_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ)
    (h : ∀ v : ι → ℝ, (M + 1) *ᵥ v = 0 → v = 0) :
    ¬ M.charpoly.IsRoot (-1) := by
  intro hroot
  have hdet0 : (M + 1).det = 0 := by
    have hev : M.charpoly.eval (-1) = 0 := hroot
    have h0 : M.charpoly.eval (-1) = (-1 : ℝ) ^ Fintype.card ι * (M + 1).det := by
      rw [Matrix.charpoly, ← Polynomial.coe_evalRingHom, RingHom.map_det]
      have hmat :
          (Polynomial.evalRingHom (-1 : ℝ)).mapMatrix M.charmatrix = -(M + 1) := by
        ext i j; by_cases hij : i = j <;> simp [Matrix.charmatrix, hij, sub_eq_add_neg]
      rw [hmat, Matrix.det_neg]
    rw [h0] at hev
    exact (mul_eq_zero.mp hev).resolve_left (pow_ne_zero _ (by norm_num))
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  exact hv_ne (h v hv_zero)

end EigenvectorCriterion

/-! ### 3. Theorem 5.22: Exclusion of `-1` for `n = p_1 p_2 p_3` -/

section ThreePrimesExclusion

private lemma mem_properDivisors_three_primes_iff {p₁ p₂ p₃ d : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime)
    (h12 : p₁ ≠ p₂) (h23 : p₂ ≠ p₃) (h13 : p₁ ≠ p₃) :
    d ∈ properDivisorsFinset (p₁ * p₂ * p₃) ↔
      d = p₁ ∨ d = p₂ ∨ d = p₃ ∨ d = p₂ * p₃ ∨ d = p₁ * p₃ ∨ d = p₁ * p₂ := by
  have h1 : 2 ≤ p₁ := hp₁.two_le
  have h2 : 2 ≤ p₂ := hp₂.two_le
  have h3 : 2 ≤ p₃ := hp₃.two_le
  rw [mem_properDivisorsFinset]
  refine ⟨fun ⟨hd, hd1, hdlt⟩ ↦ ?_, ?_⟩
  · have hcase23 : ∀ m : ℕ, m ∣ p₂ * p₃ → m = 1 ∨ m = p₂ ∨ m = p₃ ∨ m = p₂ * p₃ := by
      intro m hm
      by_cases hp₂m : p₂ ∣ m
      · obtain ⟨r, rfl⟩ := hp₂m
        have hr : r ∣ p₃ := (Nat.mul_dvd_mul_iff_left hp₂.pos).mp hm
        rcases (Nat.dvd_prime hp₃).mp hr with rfl | rfl
        · right; left; ring
        · right; right; right; rfl
      · have hcop : p₂.Coprime m := hp₂.coprime_iff_not_dvd.mpr hp₂m
        have hm3 : m ∣ p₃ := hcop.symm.dvd_of_dvd_mul_left hm
        rcases (Nat.dvd_prime hp₃).mp hm3 with rfl | rfl
        · left; rfl
        · right; right; left; rfl
    by_cases hp₁d : p₁ ∣ d
    · obtain ⟨m, rfl⟩ := hp₁d
      have hm : m ∣ p₂ * p₃ := (Nat.mul_dvd_mul_iff_left hp₁.pos).mp
        (by simpa [mul_assoc] using hd)
      rcases hcase23 m hm with rfl | rfl | rfl | rfl
      · left; ring
      · right; right; right; right; right; rfl
      · right; right; right; right; left; rfl
      · exfalso; nlinarith [show p₁ * (p₂ * p₃) = p₁ * p₂ * p₃ by ring]
    · have hcop : p₁.Coprime d := hp₁.coprime_iff_not_dvd.mpr hp₁d
      have hd23 : d ∣ p₂ * p₃ := hcop.symm.dvd_of_dvd_mul_left (by simpa [mul_assoc] using hd)
      rcases hcase23 d hd23 with rfl | rfl | rfl | rfl
      · omega
      · right; left; rfl
      · right; right; left; rfl
      · right; right; right; left; rfl
  · have h12_ge4 : 4 ≤ p₁ * p₂ := by nlinarith
    have h23_ge4 : 4 ≤ p₂ * p₃ := by nlinarith
    have h13_ge4 : 4 ≤ p₁ * p₃ := by nlinarith
    rintro (h | h | h | h | h | h)
    · rw [h]; exact ⟨⟨p₂ * p₃, by ring⟩, hp₁.one_lt, by nlinarith⟩
    · rw [h]; exact ⟨⟨p₁ * p₃, by ring⟩, hp₂.one_lt, by nlinarith⟩
    · rw [h]; exact ⟨⟨p₁ * p₂, by ring⟩, hp₃.one_lt, by nlinarith⟩
    · rw [h]; exact ⟨⟨p₁, by ring⟩, by nlinarith, by nlinarith⟩
    · rw [h]; exact ⟨⟨p₂, by ring⟩, by nlinarith, by nlinarith⟩
    · rw [h]; exact ⟨⟨p₃, by ring⟩, by nlinarith, by nlinarith⟩

/-- **Theorem 5.22 (`\label{no-minus-one-p1p2p3}`)**: for pairwise distinct primes `p₁, p₂, p₃`,
`-1` is not an eigenvalue of `C(Υ_{p₁ p₂ p₃})`. -/
theorem not_isRoot_neg_one_charpoly_upsilonSymQuotMatrix_three_primes {p₁ p₂ p₃ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime)
    (h12 : p₁ ≠ p₂) (h23 : p₂ ≠ p₃) (h13 : p₁ ≠ p₃) :
    ¬ (upsilonSymQuotMatrix (p₁ * p₂ * p₃)).charpoly.IsRoot (-1) := by
  let n := p₁ * p₂ * p₃
  have hn_pos : 0 < n := Nat.mul_pos (Nat.mul_pos hp₁.pos hp₂.pos) hp₃.pos
  have : NeZero n := ⟨hn_pos.ne'⟩
  rw [charpoly_upsilonSymQuotMatrix_eq_zdgQuotientMatrix]
  refine not_isRoot_neg_one_charpoly_of_add_one_mulVec_eq_zero (zdgQuotientMatrix n) fun v hv ↦ ?_
  have hmem (d : ℕ) := mem_properDivisors_three_primes_iff (d := d) hp₁ hp₂ hp₃ h12 h23 h13
  let d₁ : properDivisorsFinset n := ⟨p₁, (hmem p₁).mpr (Or.inl rfl)⟩
  let d₂ : properDivisorsFinset n := ⟨p₂, (hmem p₂).mpr (Or.inr (Or.inl rfl))⟩
  let d₃ : properDivisorsFinset n := ⟨p₃, (hmem p₃).mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
  let d₂₃ : properDivisorsFinset n :=
    ⟨p₂ * p₃, (hmem (p₂ * p₃)).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
  let d₁₃ : properDivisorsFinset n :=
    ⟨p₁ * p₃, (hmem (p₁ * p₃)).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩
  let d₁₂ : properDivisorsFinset n :=
    ⟨p₁ * p₂, (hmem (p₁ * p₂)).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))⟩
  have h1 : 2 ≤ p₁ := hp₁.two_le
  have h2 : 2 ≤ p₂ := hp₂.two_le
  have h3 : 2 ≤ p₃ := hp₃.two_le
  have hcop12 : p₁.Coprime p₂ := (Nat.coprime_primes hp₁ hp₂).mpr h12
  have hcop23 : p₂.Coprime p₃ := (Nat.coprime_primes hp₂ hp₃).mpr h23
  have hcop13 : p₁.Coprime p₃ := (Nat.coprime_primes hp₁ hp₃).mpr h13
  have hp1_ndvd_23 : ¬ p₁ ∣ p₂ * p₃ := fun h ↦ by
    rcases hp₁.dvd_mul.mp h with h' | h'
    · exact h12 ((Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp h')
    · exact h13 ((Nat.prime_dvd_prime_iff_eq hp₁ hp₃).mp h')
  have hp2_ndvd_13 : ¬ p₂ ∣ p₁ * p₃ := fun h ↦ by
    rcases hp₂.dvd_mul.mp h with h' | h'
    · exact h12.symm ((Nat.prime_dvd_prime_iff_eq hp₂ hp₁).mp h')
    · exact h23 ((Nat.prime_dvd_prime_iff_eq hp₂ hp₃).mp h')
  have hp3_ndvd_12 : ¬ p₃ ∣ p₁ * p₂ := fun h ↦ by
    rcases hp₃.dvd_mul.mp h with h' | h'
    · exact h13.symm ((Nat.prime_dvd_prime_iff_eq hp₃ hp₁).mp h')
    · exact h23.symm ((Nat.prime_dvd_prime_iff_eq hp₃ hp₂).mp h')
  have hne_1_23 : p₁ ≠ p₂ * p₃ := fun h ↦ hp1_ndvd_23 (h ▸ dvd_refl p₁)
  have hne_2_13 : p₂ ≠ p₁ * p₃ := fun h ↦ hp2_ndvd_13 (h ▸ dvd_refl p₂)
  have hne_3_12 : p₃ ≠ p₁ * p₂ := fun h ↦ hp3_ndvd_12 (h ▸ dvd_refl p₃)
  have hne_23_13 : p₂ * p₃ ≠ p₁ * p₃ := fun h ↦
    h12.symm (Nat.eq_of_mul_eq_mul_left hp₃.pos (by simpa [mul_comm] using h))
  have hne_23_12 : p₂ * p₃ ≠ p₁ * p₂ := fun h ↦
    h13.symm (Nat.eq_of_mul_eq_mul_left hp₂.pos (by simpa [mul_comm] using h))
  have hne_13_12 : p₁ * p₃ ≠ p₁ * p₂ := fun h ↦ h23.symm (Nat.eq_of_mul_eq_mul_left hp₁.pos h)
  have huniv :
      (Finset.univ : Finset (properDivisorsFinset n)) = {d₁, d₂, d₃, d₂₃, d₁₃, d₁₂} := by
    ext d; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
      true_iff]
    exact (hmem d.1).mp d.2
  have hne_1_13 : p₁ ≠ p₁ * p₃ := Nat.ne_of_lt (lt_mul_of_one_lt_right hp₁.pos hp₃.one_lt)
  have hne_1_12 : p₁ ≠ p₁ * p₂ := Nat.ne_of_lt (lt_mul_of_one_lt_right hp₁.pos hp₂.one_lt)
  have hne_2_23 : p₂ ≠ p₂ * p₃ := Nat.ne_of_lt (lt_mul_of_one_lt_right hp₂.pos hp₃.one_lt)
  have hne_2_12 : p₂ ≠ p₁ * p₂ := Nat.ne_of_lt (lt_mul_of_one_lt_left hp₂.pos hp₁.one_lt)
  have hne_3_23 : p₃ ≠ p₂ * p₃ := Nat.ne_of_lt (lt_mul_of_one_lt_left hp₃.pos hp₂.one_lt)
  have hne_3_13 : p₃ ≠ p₁ * p₃ := Nat.ne_of_lt (lt_mul_of_one_lt_left hp₃.pos hp₁.one_lt)
  have hnot1 : d₁ ∉ ({d₂, d₃, d₂₃, d₁₃, d₁₂} : Finset (properDivisorsFinset n)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, d₁, d₂, d₃, d₂₃, d₁₃,
      d₁₂]
    push Not
    exact ⟨h12, h13, hne_1_23, hne_1_13, hne_1_12⟩
  have hnot2 : d₂ ∉ ({d₃, d₂₃, d₁₃, d₁₂} : Finset (properDivisorsFinset n)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, d₂, d₃, d₂₃, d₁₃, d₁₂]
    push Not
    exact ⟨h23, hne_2_23, hne_2_13, hne_2_12⟩
  have hnot3 : d₃ ∉ ({d₂₃, d₁₃, d₁₂} : Finset (properDivisorsFinset n)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, d₃, d₂₃, d₁₃, d₁₂]
    push Not
    exact ⟨hne_3_23, hne_3_13, hne_3_12⟩
  have hnot23 : d₂₃ ∉ ({d₁₃, d₁₂} : Finset (properDivisorsFinset n)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, d₂₃, d₁₃, d₁₂]
    push Not
    exact ⟨hne_23_13, hne_23_12⟩
  have hnot13 : d₁₃ ∉ ({d₁₂} : Finset (properDivisorsFinset n)) := by
    simp only [Finset.mem_singleton, Subtype.ext_iff, d₁₃, d₁₂]
    exact hne_13_12
  have hsum_univ : ∀ f : properDivisorsFinset n → ℝ,
      ∑ j : properDivisorsFinset n, f j = f d₁ + f d₂ + f d₃ + f d₂₃ + f d₁₃ + f d₁₂ := by
    intro f
    rw [huniv, Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_insert hnot3,
      Finset.sum_insert hnot23, Finset.sum_insert hnot13, Finset.sum_singleton]
    ring
  have hnsq : ∀ d : properDivisorsFinset n, ¬ n ∣ d.1 ^ 2 := by
    intro d hsq
    have h1d : p₁ ∣ d.1 := hp₁.dvd_of_dvd_pow (dvd_trans ⟨p₂ * p₃, by dsimp [n]; ring⟩ hsq)
    have h2d : p₂ ∣ d.1 := hp₂.dvd_of_dvd_pow (dvd_trans ⟨p₁ * p₃, by dsimp [n]; ring⟩ hsq)
    have h3d : p₃ ∣ d.1 := hp₃.dvd_of_dvd_pow (dvd_trans ⟨p₁ * p₂, by dsimp [n]; ring⟩ hsq)
    have h12d : p₁ * p₂ ∣ d.1 := hcop12.mul_dvd_of_dvd_of_dvd h1d h2d
    have h123d : n ∣ d.1 := by
      dsimp [n]
      exact (Nat.Coprime.mul_left hcop13 hcop23).mul_dvd_of_dvd_of_dvd h12d h3d
    exact Nat.not_dvd_of_pos_of_lt (by have := (mem_properDivisorsFinset.mp d.2).2.1; omega)
      (mem_properDivisorsFinset.mp d.2).2.2 h123d
  have hphi_1 : Nat.totient (n / d₁.1) = (p₂ - 1) * (p₃ - 1) := by
    have : n / d₁.1 = p₂ * p₃ := by
      dsimp [n, d₁]; rw [show p₁ * p₂ * p₃ = p₁ * (p₂ * p₃) by ring, Nat.mul_div_right _ hp₁.pos]
    rw [this, Nat.totient_mul hcop23, Nat.totient_prime hp₂, Nat.totient_prime hp₃]
  have hphi_2 : Nat.totient (n / d₂.1) = (p₁ - 1) * (p₃ - 1) := by
    have : n / d₂.1 = p₁ * p₃ := by
      dsimp [n, d₂]; rw [show p₁ * p₂ * p₃ = p₂ * (p₁ * p₃) by ring, Nat.mul_div_right _ hp₂.pos]
    rw [this, Nat.totient_mul hcop13, Nat.totient_prime hp₁, Nat.totient_prime hp₃]
  have hphi_3 : Nat.totient (n / d₃.1) = (p₁ - 1) * (p₂ - 1) := by
    have : n / d₃.1 = p₁ * p₂ := by
      dsimp [n, d₃]; rw [show p₁ * p₂ * p₃ = (p₁ * p₂) * p₃ by ring, Nat.mul_div_left _ hp₃.pos]
    rw [this, Nat.totient_mul hcop12, Nat.totient_prime hp₁, Nat.totient_prime hp₂]
  have hphi_23 : Nat.totient (n / d₂₃.1) = p₁ - 1 := by
    have : n / d₂₃.1 = p₁ := by
      dsimp [n, d₂₃]; rw [show p₁ * p₂ * p₃ = p₁ * (p₂ * p₃) by ring,
        Nat.mul_div_left _ (Nat.mul_pos hp₂.pos hp₃.pos)]
    rw [this, Nat.totient_prime hp₁]
  have hphi_13 : Nat.totient (n / d₁₃.1) = p₂ - 1 := by
    have : n / d₁₃.1 = p₂ := by
      dsimp [n, d₁₃]; rw [show p₁ * p₂ * p₃ = p₂ * (p₁ * p₃) by ring,
        Nat.mul_div_left _ (Nat.mul_pos hp₁.pos hp₃.pos)]
    rw [this, Nat.totient_prime hp₂]
  have hphi_12 : Nat.totient (n / d₁₂.1) = p₃ - 1 := by
    have : n / d₁₂.1 = p₃ := by
      dsimp [n, d₁₂]; rw [Nat.mul_div_right _ (Nat.mul_pos hp₁.pos hp₂.pos)]
    rw [this, Nat.totient_prime hp₃]
  have hdvd_iff_1 : ∀ m : ℕ, n ∣ p₁ * m ↔ p₂ * p₃ ∣ m := fun m ↦ by
    dsimp [n]; rw [show p₁ * p₂ * p₃ = p₁ * (p₂ * p₃) by ring]
    exact Nat.mul_dvd_mul_iff_left hp₁.pos
  have hdvd_iff_2 : ∀ m : ℕ, n ∣ p₂ * m ↔ p₁ * p₃ ∣ m := fun m ↦ by
    dsimp [n]; rw [show p₁ * p₂ * p₃ = p₂ * (p₁ * p₃) by ring]
    exact Nat.mul_dvd_mul_iff_left hp₂.pos
  have hdvd_iff_3 : ∀ m : ℕ, n ∣ p₃ * m ↔ p₁ * p₂ ∣ m := fun m ↦ by
    dsimp [n]; rw [show p₁ * p₂ * p₃ = p₃ * (p₁ * p₂) by ring]
    exact Nat.mul_dvd_mul_iff_left hp₃.pos
  have hdvd_iff_23 : ∀ m : ℕ, n ∣ (p₂ * p₃) * m ↔ p₁ ∣ m := fun m ↦ by
    dsimp [n]; rw [show p₁ * p₂ * p₃ = (p₂ * p₃) * p₁ by ring]
    exact Nat.mul_dvd_mul_iff_left (Nat.mul_pos hp₂.pos hp₃.pos)
  have hdvd_iff_13 : ∀ m : ℕ, n ∣ (p₁ * p₃) * m ↔ p₂ ∣ m := fun m ↦ by
    dsimp [n]; rw [show p₁ * p₂ * p₃ = (p₁ * p₃) * p₂ by ring]
    exact Nat.mul_dvd_mul_iff_left (Nat.mul_pos hp₁.pos hp₃.pos)
  have hdvd_iff_12 : ∀ m : ℕ, n ∣ (p₁ * p₂) * m ↔ p₃ ∣ m := fun m ↦ by
    dsimp [n]
    exact Nat.mul_dvd_mul_iff_left (Nat.mul_pos hp₁.pos hp₂.pos)
  have hmat_diag : ∀ x : properDivisorsFinset n,
      (zdgQuotientMatrix n + 1) x x = 1 := fun x ↦ by
    simp [zdgQuotientMatrix_apply, hnsq]
  have hmat_off : ∀ x y : properDivisorsFinset n, x.1 ≠ y.1 →
      (zdgQuotientMatrix n + 1) x y =
        if n ∣ x.1 * y.1 then (Nat.totient (n / y.1) : ℝ) else 0 := fun x y hne ↦ by
    have hxy : x ≠ y := fun h ↦ hne (congrArg Subtype.val h)
    simp [zdgQuotientMatrix_apply, hxy, upsilonGraph_adj]
  have hndvd_23_2 : ¬ p₂ * p₃ ∣ p₂ :=
    Nat.not_dvd_of_pos_of_lt hp₂.pos (lt_mul_of_one_lt_right hp₂.pos hp₃.one_lt)
  have hndvd_23_3 : ¬ p₂ * p₃ ∣ p₃ :=
    Nat.not_dvd_of_pos_of_lt hp₃.pos (lt_mul_of_one_lt_left hp₃.pos hp₂.one_lt)
  have hndvd_23_13 : ¬ p₂ * p₃ ∣ p₁ * p₃ := fun h ↦
    h12.symm ((Nat.prime_dvd_prime_iff_eq hp₂ hp₁).mp ((Nat.mul_dvd_mul_iff_right hp₃.pos).mp h))
  have hndvd_23_12 : ¬ p₂ * p₃ ∣ p₁ * p₂ := fun h ↦
    h13.symm ((Nat.prime_dvd_prime_iff_eq hp₃ hp₁).mp
      ((Nat.mul_dvd_mul_iff_left hp₂.pos).mp (by simpa [mul_comm] using h)))
  have hndvd_13_1 : ¬ p₁ * p₃ ∣ p₁ :=
    Nat.not_dvd_of_pos_of_lt hp₁.pos (lt_mul_of_one_lt_right hp₁.pos hp₃.one_lt)
  have hndvd_13_3 : ¬ p₁ * p₃ ∣ p₃ :=
    Nat.not_dvd_of_pos_of_lt hp₃.pos (lt_mul_of_one_lt_left hp₃.pos hp₁.one_lt)
  have hndvd_13_23 : ¬ p₁ * p₃ ∣ p₂ * p₃ := fun h ↦
    h12 ((Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp ((Nat.mul_dvd_mul_iff_right hp₃.pos).mp h))
  have hndvd_13_12 : ¬ p₁ * p₃ ∣ p₁ * p₂ := fun h ↦
    h23.symm ((Nat.prime_dvd_prime_iff_eq hp₃ hp₂).mp ((Nat.mul_dvd_mul_iff_left hp₁.pos).mp h))
  have hndvd_12_1 : ¬ p₁ * p₂ ∣ p₁ :=
    Nat.not_dvd_of_pos_of_lt hp₁.pos (lt_mul_of_one_lt_right hp₁.pos hp₂.one_lt)
  have hndvd_12_2 : ¬ p₁ * p₂ ∣ p₂ :=
    Nat.not_dvd_of_pos_of_lt hp₂.pos (lt_mul_of_one_lt_left hp₂.pos hp₁.one_lt)
  have hndvd_12_23 : ¬ p₁ * p₂ ∣ p₂ * p₃ := fun h ↦
    h13 ((Nat.prime_dvd_prime_iff_eq hp₁ hp₃).mp
      ((Nat.mul_dvd_mul_iff_right hp₂.pos).mp (by rwa [mul_comm p₂ p₃] at h)))
  have hndvd_12_13 : ¬ p₁ * p₂ ∣ p₁ * p₃ := fun h ↦
    h23 ((Nat.prime_dvd_prime_iff_eq hp₂ hp₃).mp ((Nat.mul_dvd_mul_iff_left hp₁.pos).mp h))
  have hndvd_1_2 : ¬ p₁ ∣ p₂ := fun h ↦ h12 ((Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp h)
  have hndvd_1_3 : ¬ p₁ ∣ p₃ := fun h ↦ h13 ((Nat.prime_dvd_prime_iff_eq hp₁ hp₃).mp h)
  have hndvd_2_1 : ¬ p₂ ∣ p₁ := fun h ↦ h12.symm ((Nat.prime_dvd_prime_iff_eq hp₂ hp₁).mp h)
  have hndvd_2_3 : ¬ p₂ ∣ p₃ := fun h ↦ h23 ((Nat.prime_dvd_prime_iff_eq hp₂ hp₃).mp h)
  have hndvd_3_1 : ¬ p₃ ∣ p₁ := fun h ↦ h13.symm ((Nat.prime_dvd_prime_iff_eq hp₃ hp₁).mp h)
  have hndvd_3_2 : ¬ p₃ ∣ p₂ := fun h ↦ h23.symm ((Nat.prime_dvd_prime_iff_eq hp₃ hp₂).mp h)
  have hrow : ∀ x : properDivisorsFinset n,
      ∑ j : properDivisorsFinset n, ((zdgQuotientMatrix n + 1) x j) * v j = 0 := fun x ↦ by
    simpa [Matrix.mulVec, dotProduct] using congrFun hv x
  have hrow_d1 : v d₁ + ((p₁ - 1 : ℕ) : ℝ) * v d₂₃ = 0 := by
    have h0 := hrow d₁
    rw [hsum_univ, hmat_diag d₁,
      hmat_off d₁ d₂ h12, hmat_off d₁ d₃ h13, hmat_off d₁ d₂₃ hne_1_23,
      hmat_off d₁ d₁₃ hne_1_13, hmat_off d₁ d₁₂ hne_1_12] at h0
    simp only [hphi_23, d₁, d₂, d₃, d₂₃, d₁₃, d₁₂, hdvd_iff_1,
      hndvd_23_2, hndvd_23_3, dvd_refl, hndvd_23_13, hndvd_23_12, ↓reduceIte] at h0
    linarith
  have hrow_d2 : v d₂ + ((p₂ - 1 : ℕ) : ℝ) * v d₁₃ = 0 := by
    have h0 := hrow d₂
    rw [hsum_univ, hmat_diag d₂,
      hmat_off d₂ d₁ h12.symm, hmat_off d₂ d₃ h23,
      hmat_off d₂ d₂₃ hne_2_23, hmat_off d₂ d₁₃ hne_2_13, hmat_off d₂ d₁₂ hne_2_12] at h0
    simp only [hphi_13, d₁, d₂, d₃, d₂₃, d₁₃, d₁₂, hdvd_iff_2,
      hndvd_13_1, hndvd_13_3, hndvd_13_23, dvd_refl, hndvd_13_12, ↓reduceIte] at h0
    linarith
  have hrow_d3 : v d₃ + ((p₃ - 1 : ℕ) : ℝ) * v d₁₂ = 0 := by
    have h0 := hrow d₃
    rw [hsum_univ, hmat_diag d₃,
      hmat_off d₃ d₁ h13.symm, hmat_off d₃ d₂ h23.symm,
      hmat_off d₃ d₂₃ hne_3_23, hmat_off d₃ d₁₃ hne_3_13, hmat_off d₃ d₁₂ hne_3_12] at h0
    simp only [hphi_12, d₁, d₂, d₃, d₂₃, d₁₃, d₁₂, hdvd_iff_3,
      hndvd_12_1, hndvd_12_2, hndvd_12_23, hndvd_12_13, dvd_refl, ↓reduceIte] at h0
    linarith
  have hdvd_1_13 : p₁ ∣ p₁ * p₃ := dvd_mul_right p₁ p₃
  have hdvd_1_12 : p₁ ∣ p₁ * p₂ := dvd_mul_right p₁ p₂
  have hdvd_2_23 : p₂ ∣ p₂ * p₃ := dvd_mul_right p₂ p₃
  have hdvd_2_12 : p₂ ∣ p₁ * p₂ := dvd_mul_left p₂ p₁
  have hdvd_3_23 : p₃ ∣ p₂ * p₃ := dvd_mul_left p₃ p₂
  have hdvd_3_13 : p₃ ∣ p₁ * p₃ := dvd_mul_left p₃ p₁
  have hrow_d23 :
      v d₂₃ + (((p₂ - 1) * (p₃ - 1) : ℕ) : ℝ) * v d₁ +
        ((p₂ - 1 : ℕ) : ℝ) * v d₁₃ + ((p₃ - 1 : ℕ) : ℝ) * v d₁₂ = 0 := by
    have h0 := hrow d₂₃
    rw [hsum_univ, hmat_diag d₂₃,
      hmat_off d₂₃ d₁ hne_1_23.symm, hmat_off d₂₃ d₂ hne_2_23.symm, hmat_off d₂₃ d₃ hne_3_23.symm,
      hmat_off d₂₃ d₁₃ hne_23_13, hmat_off d₂₃ d₁₂ hne_23_12] at h0
    simp only [hphi_1, hphi_13, hphi_12, d₁, d₂, d₃, d₂₃, d₁₃, d₁₂, hdvd_iff_23,
      dvd_refl, hndvd_1_2, hndvd_1_3, hdvd_1_13, hdvd_1_12, ↓reduceIte] at h0
    linarith
  have hrow_d13 :
      v d₁₃ + (((p₁ - 1) * (p₃ - 1) : ℕ) : ℝ) * v d₂ +
        ((p₁ - 1 : ℕ) : ℝ) * v d₂₃ + ((p₃ - 1 : ℕ) : ℝ) * v d₁₂ = 0 := by
    have h0 := hrow d₁₃
    rw [hsum_univ, hmat_diag d₁₃,
      hmat_off d₁₃ d₁ hne_1_13.symm, hmat_off d₁₃ d₂ hne_2_13.symm, hmat_off d₁₃ d₃ hne_3_13.symm,
      hmat_off d₁₃ d₂₃ hne_23_13.symm, hmat_off d₁₃ d₁₂ hne_13_12] at h0
    simp only [hphi_2, hphi_23, hphi_12, d₁, d₂, d₃, d₂₃, d₁₃, d₁₂, hdvd_iff_13,
      hndvd_2_1, dvd_refl, hndvd_2_3, hdvd_2_23, hdvd_2_12, ↓reduceIte] at h0
    linarith
  have hrow_d12 :
      v d₁₂ + (((p₁ - 1) * (p₂ - 1) : ℕ) : ℝ) * v d₃ +
        ((p₁ - 1 : ℕ) : ℝ) * v d₂₃ + ((p₂ - 1 : ℕ) : ℝ) * v d₁₃ = 0 := by
    have h0 := hrow d₁₂
    rw [hsum_univ, hmat_diag d₁₂,
      hmat_off d₁₂ d₁ hne_1_12.symm, hmat_off d₁₂ d₂ hne_2_12.symm, hmat_off d₁₂ d₃ hne_3_12.symm,
      hmat_off d₁₂ d₂₃ hne_23_12.symm, hmat_off d₁₂ d₁₃ hne_13_12.symm] at h0
    simp only [hphi_3, hphi_23, hphi_13, d₁, d₂, d₃, d₂₃, d₁₃, d₁₂, hdvd_iff_12,
      hndvd_3_1, hndvd_3_2, dvd_refl, hdvd_3_23, hdvd_3_13, ↓reduceIte] at h0
    linarith
  let a₁ : ℤ := (p₁ : ℤ) - 1
  let a₂ : ℤ := (p₂ : ℤ) - 1
  let a₃ : ℤ := (p₃ : ℤ) - 1
  let Q₀ : ℤ := a₁ * a₂ * a₃
  let S₀ : ℤ := a₁ * a₂ + a₂ * a₃ + a₃ * a₁
  let Δ : ℤ := (Q₀ - 1) ^ 3 - S₀ * (Q₀ - 1) - 2 * Q₀
  have ha1 : ((p₁ - 1 : ℕ) : ℝ) = (a₁ : ℝ) := by
    dsimp [a₁]; rw [Nat.cast_sub (by omega)]; push_cast; rfl
  have ha2 : ((p₂ - 1 : ℕ) : ℝ) = (a₂ : ℝ) := by
    dsimp [a₂]; rw [Nat.cast_sub (by omega)]; push_cast; rfl
  have ha3 : ((p₃ - 1 : ℕ) : ℝ) = (a₃ : ℝ) := by
    dsimp [a₃]; rw [Nat.cast_sub (by omega)]; push_cast; rfl
  have ha23 : (((p₂ - 1) * (p₃ - 1) : ℕ) : ℝ) = (a₂ : ℝ) * (a₃ : ℝ) := by
    rw [Nat.cast_mul, ha2, ha3]
  have ha13 : (((p₁ - 1) * (p₃ - 1) : ℕ) : ℝ) = (a₁ : ℝ) * (a₃ : ℝ) := by
    rw [Nat.cast_mul, ha1, ha3]
  have ha12 : (((p₁ - 1) * (p₂ - 1) : ℕ) : ℝ) = (a₁ : ℝ) * (a₂ : ℝ) := by
    rw [Nat.cast_mul, ha1, ha2]
  rw [ha1] at hrow_d1 hrow_d13 hrow_d12
  rw [ha2] at hrow_d2 hrow_d23 hrow_d12
  rw [ha3] at hrow_d3 hrow_d23 hrow_d13
  rw [ha23] at hrow_d23
  rw [ha13] at hrow_d13
  rw [ha12] at hrow_d12
  have heq1 : ((Q₀ - 1 : ℤ) : ℝ) * v d₂₃ - ((a₂ : ℝ) * v d₁₃ + (a₃ : ℝ) * v d₁₂) = 0 := by
    have : (v d₂₃ + (a₂ : ℝ) * (a₃ : ℝ) * v d₁ + (a₂ : ℝ) * v d₁₃ + (a₃ : ℝ) * v d₁₂) -
        (a₂ : ℝ) * (a₃ : ℝ) * (v d₁ + (a₁ : ℝ) * v d₂₃) = 0 := by
      rw [hrow_d23, hrow_d1]; ring
    dsimp [Q₀]; push_cast; linarith
  have heq2 : ((Q₀ - 1 : ℤ) : ℝ) * v d₁₃ - ((a₁ : ℝ) * v d₂₃ + (a₃ : ℝ) * v d₁₂) = 0 := by
    have : (v d₁₃ + (a₁ : ℝ) * (a₃ : ℝ) * v d₂ + (a₁ : ℝ) * v d₂₃ + (a₃ : ℝ) * v d₁₂) -
        (a₁ : ℝ) * (a₃ : ℝ) * (v d₂ + (a₂ : ℝ) * v d₁₃) = 0 := by
      rw [hrow_d13, hrow_d2]; ring
    dsimp [Q₀]; push_cast; linarith
  have heq3 : ((Q₀ - 1 : ℤ) : ℝ) * v d₁₂ - ((a₁ : ℝ) * v d₂₃ + (a₂ : ℝ) * v d₁₃) = 0 := by
    have : (v d₁₂ + (a₁ : ℝ) * (a₂ : ℝ) * v d₃ + (a₁ : ℝ) * v d₂₃ + (a₂ : ℝ) * v d₁₃) -
        (a₁ : ℝ) * (a₂ : ℝ) * (v d₃ + (a₃ : ℝ) * v d₁₂) = 0 := by
      rw [hrow_d12, hrow_d3]; ring
    dsimp [Q₀]; push_cast; linarith
  have hΔ_ne : (Δ : ℝ) ≠ 0 := by
    norm_cast
    intro hΔ0
    have hQ8 : (8 : ℤ) ≤ Q₀ := by
      have ha_cases : ∀ {p : ℕ}, p.Prime →
          (p : ℤ) - 1 = 1 ∨ (p : ℤ) - 1 = 2 ∨ (4 : ℤ) ≤ (p : ℤ) - 1 := by
        intro p hp
        have hp2 : 2 ≤ p := hp.two_le
        have hp_ne4 : p ≠ 4 := fun h ↦ by subst h; revert hp; decide
        have hnat : p = 2 ∨ p = 3 ∨ 5 ≤ p := by omega
        rcases hnat with rfl | rfl | hp5
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (by omega))
      have ha1_pos : 1 ≤ a₁ := by dsimp [a₁]; have := hp₁.two_le; omega
      have ha2_pos : 1 ≤ a₂ := by dsimp [a₂]; have := hp₂.two_le; omega
      have ha3_pos : 1 ≤ a₃ := by dsimp [a₃]; have := hp₃.two_le; omega
      have hne12 : a₁ ≠ a₂ := fun h ↦
        h12 (by exact_mod_cast (show (p₁ : ℤ) = p₂ by dsimp [a₁, a₂] at h; omega))
      have hne23 : a₂ ≠ a₃ := fun h ↦
        h23 (by exact_mod_cast (show (p₂ : ℤ) = p₃ by dsimp [a₂, a₃] at h; omega))
      have hne13 : a₁ ≠ a₃ := fun h ↦
        h13 (by exact_mod_cast (show (p₁ : ℤ) = p₃ by dsimp [a₁, a₃] at h; omega))
      have hmul8 : ∀ x y z : ℤ, 1 ≤ x → 1 ≤ y → 1 ≤ z → x ≠ y → y ≠ z → x ≠ z →
          (x = 1 ∨ x = 2 ∨ 4 ≤ x) → (y = 1 ∨ y = 2 ∨ 4 ≤ y) →
          (z = 1 ∨ z = 2 ∨ 4 ≤ z) → 8 ≤ x * y * z := by
        intro x y z hx1 hy1 hz1 hxy hyz hxz hx hy hz
        have hpair : ∀ u v : ℤ, 1 ≤ u → 1 ≤ v → u ≠ v → 2 ≤ u * v := by
          intro u v hu hv huv
          rcases (by omega : u = 1 ∨ 2 ≤ u) with rfl | hu2
          · rw [one_mul]; omega
          · exact le_trans (by omega : (2 : ℤ) ≤ u * 1)
              (mul_le_mul_of_nonneg_left hv (by omega))
        rcases hx with rfl | rfl | hx4
        · rcases hy with rfl | rfl | hy4
          · exact absurd rfl hxy
          · rcases hz with rfl | rfl | hz4 <;> omega
          · have hz2 : 2 ≤ z := by omega
            calc (8 : ℤ) = 4 * 2 := by norm_num
              _ ≤ y * z := mul_le_mul hy4 hz2 (by norm_num) (by omega)
              _ = 1 * y * z := by ring
        · rcases hy with rfl | rfl | hy4
          · rcases hz with rfl | rfl | hz4 <;> omega
          · exact absurd rfl hxy
          · have h2 : 2 ≤ 2 * z := by omega
            calc (8 : ℤ) = 4 * 2 := by norm_num
              _ ≤ y * (2 * z) := mul_le_mul hy4 h2 (by norm_num) (by omega)
              _ = 2 * y * z := by ring
        · have hyz2 : 2 ≤ y * z := hpair y z hy1 hz1 hyz
          calc (8 : ℤ) = 4 * 2 := by norm_num
            _ ≤ x * (y * z) := mul_le_mul hx4 hyz2 (by norm_num) (by omega)
            _ = x * y * z := by ring
      exact hmul8 a₁ a₂ a₃ ha1_pos ha2_pos ha3_pos hne12 hne23 hne13
        (ha_cases hp₁) (ha_cases hp₂) (ha_cases hp₃)
    have hfac : (Q₀ - 1) * ((Q₀ - 1) ^ 2 - S₀ - 2) = 2 := by
      dsimp [Δ] at hΔ0; linarith
    have hdiv2 : (Q₀ - 1) ∣ (2 : ℤ) := ⟨(Q₀ - 1) ^ 2 - S₀ - 2, hfac.symm⟩
    have hle2 : Q₀ - 1 ≤ 2 := Int.le_of_dvd (by norm_num) hdiv2
    omega
  have hu23 : v d₂₃ = 0 := by
    have hcomb : (Δ : ℝ) * v d₂₃ = 0 := by
      have hpoly :
          (((Q₀ - 1 : ℤ) : ℝ) ^ 2 - (a₂ : ℝ) * (a₃ : ℝ)) *
              (((Q₀ - 1 : ℤ) : ℝ) * v d₂₃ - ((a₂ : ℝ) * v d₁₃ + (a₃ : ℝ) * v d₁₂)) +
            (a₂ : ℝ) * (((Q₀ - 1 : ℤ) : ℝ) + (a₃ : ℝ)) *
              (((Q₀ - 1 : ℤ) : ℝ) * v d₁₃ - ((a₁ : ℝ) * v d₂₃ + (a₃ : ℝ) * v d₁₂)) +
            (a₃ : ℝ) * (((Q₀ - 1 : ℤ) : ℝ) + (a₂ : ℝ)) *
              (((Q₀ - 1 : ℤ) : ℝ) * v d₁₂ - ((a₁ : ℝ) * v d₂₃ + (a₂ : ℝ) * v d₁₃)) =
            (Δ : ℝ) * v d₂₃ := by
        dsimp [Δ, S₀, Q₀]; push_cast; ring
      rw [heq1, heq2, heq3] at hpoly
      simpa only [mul_zero, add_zero] using hpoly.symm
    exact (mul_eq_zero.mp hcomb).resolve_left hΔ_ne
  have hu13 : v d₁₃ = 0 := by
    have hcomb : (Δ : ℝ) * v d₁₃ = 0 := by
      have hpoly :
          (a₁ : ℝ) * (((Q₀ - 1 : ℤ) : ℝ) + (a₃ : ℝ)) *
              (((Q₀ - 1 : ℤ) : ℝ) * v d₂₃ - ((a₂ : ℝ) * v d₁₃ + (a₃ : ℝ) * v d₁₂)) +
            (((Q₀ - 1 : ℤ) : ℝ) ^ 2 - (a₁ : ℝ) * (a₃ : ℝ)) *
              (((Q₀ - 1 : ℤ) : ℝ) * v d₁₃ - ((a₁ : ℝ) * v d₂₃ + (a₃ : ℝ) * v d₁₂)) +
            (a₃ : ℝ) * (((Q₀ - 1 : ℤ) : ℝ) + (a₁ : ℝ)) *
              (((Q₀ - 1 : ℤ) : ℝ) * v d₁₂ - ((a₁ : ℝ) * v d₂₃ + (a₂ : ℝ) * v d₁₃)) =
            (Δ : ℝ) * v d₁₃ := by
        dsimp [Δ, S₀, Q₀]; push_cast; ring
      rw [heq1, heq2, heq3] at hpoly
      simpa only [mul_zero, add_zero] using hpoly.symm
    exact (mul_eq_zero.mp hcomb).resolve_left hΔ_ne
  have hu12 : v d₁₂ = 0 := by
    have hcomb : (Δ : ℝ) * v d₁₂ = 0 := by
      have hpoly :
          (a₁ : ℝ) * (((Q₀ - 1 : ℤ) : ℝ) + (a₂ : ℝ)) *
              (((Q₀ - 1 : ℤ) : ℝ) * v d₂₃ - ((a₂ : ℝ) * v d₁₃ + (a₃ : ℝ) * v d₁₂)) +
            (a₂ : ℝ) * (((Q₀ - 1 : ℤ) : ℝ) + (a₁ : ℝ)) *
              (((Q₀ - 1 : ℤ) : ℝ) * v d₁₃ - ((a₁ : ℝ) * v d₂₃ + (a₃ : ℝ) * v d₁₂)) +
            (((Q₀ - 1 : ℤ) : ℝ) ^ 2 - (a₁ : ℝ) * (a₂ : ℝ)) *
              (((Q₀ - 1 : ℤ) : ℝ) * v d₁₂ - ((a₁ : ℝ) * v d₂₃ + (a₂ : ℝ) * v d₁₃)) =
            (Δ : ℝ) * v d₁₂ := by
        dsimp [Δ, S₀, Q₀]; push_cast; ring
      rw [heq1, heq2, heq3] at hpoly
      simpa only [mul_zero, add_zero] using hpoly.symm
    exact (mul_eq_zero.mp hcomb).resolve_left hΔ_ne
  have hu1 : v d₁ = 0 := by
    rw [hu23, mul_zero, add_zero] at hrow_d1; exact hrow_d1
  have hu2 : v d₂ = 0 := by
    rw [hu13, mul_zero, add_zero] at hrow_d2; exact hrow_d2
  have hu3 : v d₃ = 0 := by
    rw [hu12, mul_zero, add_zero] at hrow_d3; exact hrow_d3
  ext d
  have hd_mem : d ∈ ({d₁, d₂, d₃, d₂₃, d₁₃, d₁₂} : Finset (properDivisorsFinset n)) := by
    rw [← huniv]; exact Finset.mem_univ d
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd_mem
  rcases hd_mem with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hu1, hu2, hu3, hu23, hu13, hu12]

end ThreePrimesExclusion

/-! ### 4. Theorems 5.23 & 5.24: Exclusion of `-1` for `n = p^k` -/

section PrimePowExclusion

private lemma mem_properDivisors_prime_pow_iff {p k d : ℕ} (hp : p.Prime) :
    d ∈ properDivisorsFinset (p ^ k) ↔ ∃ i ∈ Finset.Icc 1 (k - 1), d = p ^ i := by
  have hp1 : 1 < p := hp.one_lt
  rw [mem_properDivisorsFinset]
  refine ⟨fun ⟨hd, hd1, hdlt⟩ ↦ ?_, ?_⟩
  · obtain ⟨i, hik, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
    have hi1 : 1 ≤ i := by
      by_contra! hi0
      interval_cases i; simp at hd1
    have hik_lt : i < k := by
      by_contra! hge
      exact not_lt_of_ge (Nat.pow_le_pow_right hp.pos hge) hdlt
    exact ⟨i, Finset.mem_Icc.mpr ⟨hi1, by omega⟩, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    rw [Finset.mem_Icc] at hi
    exact ⟨Nat.pow_dvd_pow p (by omega), Nat.one_lt_pow (by omega) hp1,
      Nat.pow_lt_pow_right hp1 (by omega)⟩

/-- **Theorems 5.23 & 5.24 (`\label{no-minus-one-prime-odd}`, `\label{no-minus-one-prime-even}`)**:
for any prime `p` and any exponent `k : ℕ`, `-1` is not an eigenvalue of `C(Υ_{p^k})`. -/
theorem not_isRoot_neg_one_charpoly_upsilonSymQuotMatrix_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ¬ (upsilonSymQuotMatrix (p ^ k)).charpoly.IsRoot (-1) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  rw [charpoly_upsilonSymQuotMatrix_eq_zdgQuotientMatrix]
  refine not_isRoot_neg_one_charpoly_of_add_one_mulVec_eq_zero
    (zdgQuotientMatrix (p ^ k)) fun v hv ↦ ?_
  have hmem (d : ℕ) := mem_properDivisors_prime_pow_iff (d := d) hp (k := k)
  by_cases hk2 : k < 2
  · ext d
    obtain ⟨i, hi, _⟩ := (hmem d.1).mp d.2
    rw [Finset.mem_Icc] at hi
    omega
  have h1_mem : p ^ 1 ∈ properDivisorsFinset (p ^ k) :=
    (hmem (p ^ 1)).mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩
  let emb : ℕ → properDivisorsFinset (p ^ k) := fun i ↦
    if hi : i ∈ Finset.Icc 1 (k - 1) then ⟨p ^ i, (hmem (p ^ i)).mpr ⟨i, hi, rfl⟩⟩
    else ⟨p ^ 1, h1_mem⟩
  have hemb_val : ∀ {i : ℕ}, i ∈ Finset.Icc 1 (k - 1) → (emb i).1 = p ^ i := fun hi ↦ by
    simp only [emb]; split_ifs; rfl
  let Q1 := zdgQuotientMatrix (p ^ k) + 1
  let w : ℕ → ℝ := fun i ↦ if i ∈ Finset.Icc 1 (k - 1) then v (emb i) else 0
  have hrow_sum : ∀ i ∈ Finset.Icc 1 (k - 1),
      ∑ j ∈ Finset.Icc 1 (k - 1), Q1 (emb i) (emb j) * w j = 0 := by
    intro i hi
    have h0 : ∑ d : properDivisorsFinset (p ^ k), Q1 (emb i) d * v d = 0 := by
      simpa [Q1, Matrix.mulVec, dotProduct] using congrFun hv (emb i)
    have hbij :
        ∑ j ∈ Finset.Icc 1 (k - 1), Q1 (emb i) (emb j) * w j =
          ∑ d ∈ Finset.univ, Q1 (emb i) d * v d := by
      refine Finset.sum_bij (fun j _ ↦ emb j)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by
          have hval : (emb j₁).1 = (emb j₂).1 := congrArg Subtype.val h
          rw [hemb_val hj₁, hemb_val hj₂] at hval
          exact Nat.pow_right_injective hp.two_le hval)
        (fun d _ ↦ ?_)
        (fun j hj ↦ by simp only [w, ite_eq_left_iff.mpr (fun h ↦ absurd hj h)])
      obtain ⟨j, hj, hdj⟩ := (hmem d.1).mp d.2
      refine ⟨j, hj, Subtype.ext ?_⟩
      rw [hemb_val hj, hdj]
    rw [hbij, h0]
  have hdvd_pow_iff : ∀ a b : ℕ, p ^ a ∣ p ^ b ↔ a ≤ b :=
    fun a b ↦ Nat.pow_dvd_pow_iff_le_right hp.one_lt
  have hphi_pos : ∀ m : ℕ, 1 ≤ m → (1 : ℝ) ≤ (Nat.totient (p ^ m) : ℝ) := fun m hm ↦ by
    exact_mod_cast Nat.totient_pos.mpr (pow_pos hp.pos m)
  have heq_ge : ∀ i ∈ Finset.Icc 1 (k - 1), k ≤ 2 * i →
      ∑ j ∈ Finset.Icc (k - i) (k - 1), (Nat.totient (p ^ (k - j)) : ℝ) * w j = 0 := by
    intro i hi h2i
    have hi_bounds := Finset.mem_Icc.mp hi
    have h0 := hrow_sum i hi
    change ∑ j ∈ Finset.Icc 1 (k - 1),
      ((zdgQuotientMatrix (p ^ k) + 1) (emb i) (emb j)) * w j = 0 at h0
    have hrewrite :
        ∑ j ∈ Finset.Icc 1 (k - 1),
            ((zdgQuotientMatrix (p ^ k) + 1) (emb i) (emb j)) * w j =
          ∑ j ∈ Finset.Icc 1 (k - 1),
            if j ∈ Finset.Icc (k - i) (k - 1) then (Nat.totient (p ^ (k - j)) : ℝ) * w j
            else 0 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_bounds := Finset.mem_Icc.mp hj
      have hdiv : p ^ k / p ^ j = p ^ (k - j) := Nat.pow_div (by omega) hp.pos
      by_cases hij : i = j
      · subst hij
        have hmem_i : i ∈ Finset.Icc (k - i) (k - 1) :=
          Finset.mem_Icc.mpr ⟨by omega, hi_bounds.2⟩
        have hsq : p ^ k ∣ (p ^ i) ^ 2 := by
          rw [← pow_mul, hdvd_pow_iff]; omega
        have h1 : 1 ≤ Nat.totient (p ^ (k - i)) :=
          Nat.totient_pos.mpr (pow_pos hp.pos _)
        simp only [Matrix.add_apply, Matrix.one_apply, zdgQuotientMatrix_apply,
          ↓reduceIte, hemb_val hi, hdiv, hsq, hmem_i]
        rw [Nat.cast_sub h1, Nat.cast_one]; ring
      · have hne_emb : emb i ≠ emb j := fun h ↦ by
          have hval : (emb i).1 = (emb j).1 := congrArg Subtype.val h
          rw [hemb_val hi, hemb_val hj] at hval
          exact hij (Nat.pow_right_injective hp.two_le hval)
        have hmul_dvd : p ^ k ∣ p ^ i * p ^ j ↔ j ∈ Finset.Icc (k - i) (k - 1) := by
          rw [← pow_add, hdvd_pow_iff, Finset.mem_Icc]; omega
        simp only [Matrix.add_apply, Matrix.one_apply, zdgQuotientMatrix_apply,
          hne_emb, ↓reduceIte, upsilonGraph_adj, ne_eq, not_false_eq_true, true_and,
          hemb_val hi, hemb_val hj, hdiv, hmul_dvd]
        split_ifs <;> simp
    rw [hrewrite, ← Finset.sum_filter] at h0
    have hfilt :
        (Finset.Icc 1 (k - 1)).filter (fun j ↦ j ∈ Finset.Icc (k - i) (k - 1)) =
          Finset.Icc (k - i) (k - 1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rwa [hfilt] at h0
  have heq_lt : ∀ i ∈ Finset.Icc 1 (k - 1), 2 * i < k →
      w i + ∑ j ∈ Finset.Icc (k - i) (k - 1), (Nat.totient (p ^ (k - j)) : ℝ) * w j = 0 := by
    intro i hi h2i
    have hi_bounds := Finset.mem_Icc.mp hi
    have h0 := hrow_sum i hi
    change ∑ j ∈ Finset.Icc 1 (k - 1),
      ((zdgQuotientMatrix (p ^ k) + 1) (emb i) (emb j)) * w j = 0 at h0
    have hrewrite :
        ∑ j ∈ Finset.Icc 1 (k - 1),
            ((zdgQuotientMatrix (p ^ k) + 1) (emb i) (emb j)) * w j =
          ∑ j ∈ Finset.Icc 1 (k - 1),
            ((if j = i then w i else 0) +
              if j ∈ Finset.Icc (k - i) (k - 1) then (Nat.totient (p ^ (k - j)) : ℝ) * w j
              else 0) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_bounds := Finset.mem_Icc.mp hj
      have hdiv : p ^ k / p ^ j = p ^ (k - j) := Nat.pow_div (by omega) hp.pos
      by_cases hij : i = j
      · subst hij
        have hnmem_i : i ∉ Finset.Icc (k - i) (k - 1) := by simp [Finset.mem_Icc]; omega
        have hnsq : ¬ p ^ k ∣ (p ^ i) ^ 2 := by
          rw [← pow_mul, hdvd_pow_iff]; omega
        simp [Matrix.add_apply, zdgQuotientMatrix_apply, hemb_val hi, hnsq, hnmem_i]
      · have hji : j ≠ i := Ne.symm hij
        have hne_emb : emb i ≠ emb j := fun h ↦ by
          have hval : (emb i).1 = (emb j).1 := congrArg Subtype.val h
          rw [hemb_val hi, hemb_val hj] at hval
          exact hij (Nat.pow_right_injective hp.two_le hval)
        have hmul_dvd : p ^ k ∣ p ^ i * p ^ j ↔ j ∈ Finset.Icc (k - i) (k - 1) := by
          rw [← pow_add, hdvd_pow_iff, Finset.mem_Icc]; omega
        simp only [Matrix.add_apply, Matrix.one_apply, zdgQuotientMatrix_apply,
          hne_emb, ↓reduceIte, upsilonGraph_adj, ne_eq, not_false_eq_true, true_and,
          hemb_val hi, hemb_val hj, hdiv, hmul_dvd, hji]
        split_ifs <;> simp
    rw [hrewrite, Finset.sum_add_distrib,
      Finset.sum_ite_eq' (Finset.Icc 1 (k - 1)) i (fun _ ↦ w i),
      ite_eq_left_iff.mpr (fun h ↦ absurd hi h), ← Finset.sum_filter] at h0
    have hfilt :
        (Finset.Icc 1 (k - 1)).filter (fun j ↦ j ∈ Finset.Icc (k - i) (k - 1)) =
          Finset.Icc (k - i) (k - 1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rwa [hfilt] at h0
  have hsplit_icc : ∀ a b : ℕ, a ≤ b →
      ∑ j ∈ Finset.Icc a b, (Nat.totient (p ^ (k - j)) : ℝ) * w j =
        (Nat.totient (p ^ (k - a)) : ℝ) * w a +
          ∑ j ∈ Finset.Icc (a + 1) b, (Nat.totient (p ^ (k - j)) : ℝ) * w j := by
    intro a b hab
    have hcons : Finset.Icc a b = insert a (Finset.Icc (a + 1) b) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : a ∉ Finset.Icc (a + 1) b := by simp [Finset.mem_Icc]
    rw [hcons, Finset.sum_insert hnot]
  have hw_lower_strict : ∀ r : ℕ, 1 ≤ r → 2 * r + 2 ≤ k → w r = 0 := by
    intro r hr1 h2r2
    have hsum1 := heq_ge (k - r) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)
    have hsum2 := heq_ge (k - (r + 1)) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)
    rw [show k - (k - r) = r by omega] at hsum1
    rw [show k - (k - (r + 1)) = r + 1 by omega] at hsum2
    rw [hsplit_icc r (k - 1) (by omega), hsum2, add_zero] at hsum1
    have hphi_ne : (Nat.totient (p ^ (k - r)) : ℝ) ≠ 0 := by
      have := hphi_pos (k - r) (by omega); linarith
    exact (mul_eq_zero.mp hsum1).resolve_left hphi_ne
  have hw_mid : ∀ r : ℕ, 1 ≤ r → 2 * r ≤ k → w r = 0 := by
    intro r hr1 h2r
    by_cases h2r2 : 2 * r + 2 ≤ k
    · exact hw_lower_strict r hr1 h2r2
    · have hsum1 := heq_ge (k - r) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)
      rw [show k - (k - r) = r by omega, hsplit_icc r (k - 1) (by omega)] at hsum1
      have hphi_ne : (Nat.totient (p ^ (k - r)) : ℝ) ≠ 0 := by
        have := hphi_pos (k - r) (by omega); linarith
      rcases (by omega : k = 2 * r ∨ k = 2 * r + 1) with hk_even | hk_odd
      · by_cases hr_eq1 : r = 1
        · subst hr_eq1 hk_even
          have hemp : Finset.Icc (1 + 1) (2 * 1 - 1) = ∅ := by simp
          rw [hemp, Finset.sum_empty, add_zero] at hsum1
          exact (mul_eq_zero.mp hsum1).resolve_left hphi_ne
        · have hprev := hw_lower_strict (r - 1) (by omega) (by omega)
          have hlt_eq := heq_lt (r - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)
          rw [show k - (r - 1) = r + 1 by omega, hprev, zero_add] at hlt_eq
          rw [hlt_eq, add_zero] at hsum1
          exact (mul_eq_zero.mp hsum1).resolve_left hphi_ne
      · have hlt_eq := heq_lt r (Finset.mem_Icc.mpr ⟨hr1, by omega⟩) (by omega)
        rw [show k - r = r + 1 by omega] at hlt_eq hsum1
        have hdiff : ((Nat.totient (p ^ (r + 1)) : ℝ) - 1) * w r = 0 := by linarith
        have hphi_ge2 : (2 : ℝ) ≤ (Nat.totient (p ^ (r + 1)) : ℝ) := by
          have hpow : Nat.totient (p ^ (r + 1)) = p ^ r * (p - 1) :=
            Nat.totient_prime_pow hp (by omega)
          have hp2 : 2 ≤ p := hp.two_le
          have hp1 : 1 ≤ p - 1 := by omega
          have hpr : 2 ≤ p ^ r := le_trans hp2 (Nat.le_self_pow (by omega) p)
          have hprod : 2 ≤ p ^ r * (p - 1) := by nlinarith
          exact_mod_cast (hpow ▸ hprod)
        exact (mul_eq_zero.mp hdiff).resolve_left (by linarith)
  have hw_upper : ∀ i : ℕ, 1 ≤ i → 2 * i < k → w (k - i) = 0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi1 h2i
      have hlt_eq := heq_lt i (Finset.mem_Icc.mpr ⟨hi1, by omega⟩) h2i
      have hwi : w i = 0 := hw_mid i hi1 (by omega)
      rw [hwi, zero_add, hsplit_icc (k - i) (k - 1) (by omega)] at hlt_eq
      have htail :
          ∑ j ∈ Finset.Icc (k - i + 1) (k - 1), (Nat.totient (p ^ (k - j)) : ℝ) * w j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        have hkj_eq : j = k - (k - j) := by omega
        rw [hkj_eq, ih (k - j) (by omega) (by omega) (by omega), mul_zero]
      rw [htail, add_zero] at hlt_eq
      have hphi_ne : (Nat.totient (p ^ (k - (k - i))) : ℝ) ≠ 0 := by
        have := hphi_pos (k - (k - i)) (by omega); linarith
      exact (mul_eq_zero.mp hlt_eq).resolve_left hphi_ne
  ext d
  obtain ⟨r, hr, hdr⟩ := (hmem d.1).mp d.2
  have hd_eq : d = emb r := Subtype.ext (by rw [hdr, hemb_val hr])
  rw [hd_eq]
  have hwr : w r = 0 := by
    rw [Finset.mem_Icc] at hr
    by_cases h2r : 2 * r ≤ k
    · exact hw_mid r hr.1 h2r
    · have hk_eq : r = k - (k - r) := by omega
      rw [hk_eq]
      exact hw_upper (k - r) (by omega) (by omega)
  simp only [w, ite_eq_left_iff.mpr (fun h ↦ absurd hr h)] at hwr
  exact hwr

/-- **Theorem 5.23 (`\label{no-minus-one-prime-odd}`)**: for any prime `p` and odd `k`, `-1` is
not an eigenvalue of `C(Υ_{p^k})`. -/
theorem not_isRoot_neg_one_charpoly_upsilonSymQuotMatrix_prime_pow_odd {p k : ℕ}
    (hp : p.Prime) (hk : Odd k) :
    ¬ (upsilonSymQuotMatrix (p ^ k)).charpoly.IsRoot (-1) := by
  obtain ⟨m, rfl⟩ := hk
  exact not_isRoot_neg_one_charpoly_upsilonSymQuotMatrix_prime_pow hp (2 * m + 1)

/-- **Theorem 5.24 (`\label{no-minus-one-prime-even}`)**: for any prime `p` and even `k`, `-1` is
not an eigenvalue of `C(Υ_{p^k})`. -/
theorem not_isRoot_neg_one_charpoly_upsilonSymQuotMatrix_prime_pow_even {p k : ℕ}
    (hp : p.Prime) (hk : Even k) :
    ¬ (upsilonSymQuotMatrix (p ^ k)).charpoly.IsRoot (-1) := by
  obtain ⟨m, rfl⟩ := hk
  exact not_isRoot_neg_one_charpoly_upsilonSymQuotMatrix_prime_pow hp (m + m)

end PrimePowExclusion

end Papers.arxiv_2605_00518
