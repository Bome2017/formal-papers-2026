module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Mokhtar, Noboru Inoue, Takashi
   Tsuchimochi, "Classically Driven Hybrid Quantum Algorithms with Sequential Givens Rotations
   for Reduced Measurement Cost", arXiv:2603.08025, https://arxiv.org/abs/2603.08025. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_08025.Defs
public import Papers.arxiv_2603_08025.JacobiGivens
public import Papers.arxiv_2603_08025.PauliBCH

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Jordan–Wigner Fermionic CAR Algebra and Pure Excitations

Formalizes the Jordan–Wigner representation (`main.tex:329`), canonical anticommutation relations
(CAR), normal-ordered excitation operators (`excitation_term`, `main.tex:196-200`),
pure-and-spectator factorization (`eq:pure_and_spectator`, `main.tex:404-410`), high-rank
annihilation (`main.tex:471`), nilpotency `A^3 = -A` (`main.tex:372`), and transfer-generator
properties (`eq:10`–`eq:11`) of Mokhtar–Inoue–Tsuchimochi (`arXiv:2603.08025`).

## Main definitions

* `listMask`: bitmask flipping every orbital in a list.
* `IsPureExcitation`: predicate for a pure `m`-body excitation `(ps, qs)` (`m ≥ 1`, nodup,
  disjoint `ps` and `qs`).

## Main results

* `jwAnnihilate_eq_pauli`: exact Jordan–Wigner formula `a_p = ½ (X_p + i Y_p) Z_{< p}` over
  `Cslib.Quantum` Pauli strings (`main.tex:329`).
* `jwAnnihilate_anticomm`, `jwCreate_anticomm`, `jwAnnihilate_jwCreate_anticomm`: exact canonical
  anticommutation relations (CAR).
* `fermionExcitation_pure_spectator`, `fermionExcitation_spectator_mulVec_ket`:
  pure-and-spectator factorization (`eq:pure_and_spectator`, `main.tex:404-410`).
* `fermionExcitation_annihilates_low_particle`: operators of rank `> N_e` annihilate `N_e`-electron
  Slater determinants (`main.tex:471`).
* `fermionAntiHerm_cube_eq_neg`, `fermionGenerator_isHermitian`,
  `fermionGenerator_isTransferGenerator`: nilpotency `A^3 = -A` (`main.tex:372`) and transfer
  generator verification (`eq:10`–`eq:11`).
-/

public section

namespace Papers.arxiv_2603_08025

open Matrix Finset Cslib.Quantum Cslib.BitString

/-! ### Jordan–Wigner representation and CAR algebra (`main.tex:198-200`, `329`) -/

/-- Coordinate formula for flipping a single orbital bit `p` in bitstring `z`. -/
theorem bit_add_singleBit {n : ℕ} (z : Fin n → Bool) (p q : Fin n) :
    (z + singleBit p) q = (z q ^^ decide (q = p)) := by
  rw [Pi.add_apply, singleBit_apply]; rfl

private lemma jwPrefix_dotProduct_singleBit {n : ℕ} (p q : Fin n) :
    jwPrefix p ⬝ᵥ singleBit q = decide (q < p) := by
  rw [dotProduct, Finset.sum_eq_single q]
  · simp only [jwPrefix_apply, singleBit_apply, decide_true]; exact mul_one _
  · intro j _ hj; simp only [jwPrefix_apply, singleBit_apply, decide_eq_false hj]; exact mul_zero _
  · intro h; exact absurd (Finset.mem_univ q) h

private lemma jwPrefix_dotProduct_add_singleBit {n : ℕ} (p q : Fin n) (z : Fin n → Bool) :
    jwPrefix p ⬝ᵥ (z + singleBit q) = (jwPrefix p ⬝ᵥ z ^^ decide (q < p)) := by
  rw [dotProduct_add, jwPrefix_dotProduct_singleBit]; rfl

private lemma singleBit_dotProduct {n : ℕ} (p : Fin n) (z : Fin n → Bool) :
    singleBit p ⬝ᵥ z = z p := by
  rw [dotProduct, Finset.sum_eq_single p]
  · simp only [singleBit_apply, decide_true]; exact one_mul (z p)
  · intro j _ hj; simp only [singleBit_apply, decide_eq_false hj]; exact zero_mul (z j)
  · intro h; exact absurd (Finset.mem_univ p) h

/-- Exact Jordan–Wigner formula (`main.tex:329`):
`jwAnnihilate p = ½ (X_p + i Y_p) Z_{< p}` expressed in terms of `Cslib.Quantum` Pauli strings. -/
theorem jwAnnihilate_eq_pauli {n : ℕ} (p : Fin n) :
    jwAnnihilate p =
      (1 / 2 : ℂ) • (pauliXPow (singleBit p) +
        Complex.I • hermPauliString (singleBit p) (singleBit p)) *
      pauliZPow (jwPrefix p) := by
  have hyc : pauliYCount (singleBit p) (singleBit p) = 1 := by
    rw [pauliYCount_eq_card]
    have hf : (Finset.univ.filter fun j : Fin n ↦
        singleBit p j = true ∧ singleBit p j = true) = {p} := by
      ext j; simp [singleBit_apply]
    rw [hf, Finset.card_singleton]
  ext y z
  rw [jwAnnihilate_apply, Matrix.mul_apply, Finset.sum_eq_single z]
  · simp only [Matrix.smul_apply, Matrix.add_apply, hermPauliString_eq_smul, hyc, pow_one,
      smul_smul, Complex.I_mul_I, pauliXPow_apply, pauliString_apply, pauliZPow_apply,
      ite_true, singleBit_dotProduct, smul_eq_mul]
    have heq : (z = y + singleBit p) ↔ (y = z + singleBit p) := by
      constructor <;> rintro rfl <;> rw [add_assoc, Cslib.BitString.add_self, add_zero]
    by_cases h1 : y = z + singleBit p
    · have h2 : z = y + singleBit p := heq.mpr h1
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h,
        ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
      cases hzp : z p
      · simp
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, h1⟩ h]
        simp only [signVal_true, Complex.ofReal_neg, Complex.ofReal_one]
        ring
    · have h2 : z ≠ y + singleBit p := fun h ↦ h1 (heq.mp h)
      rw [ite_eq_right (fun h ↦ absurd h h2),
        ite_eq_right (fun h ↦ absurd h.2 h1)]
      simp [h2]
  · intro w _ hw; simp [pauliZPow_apply, hw]
  · intro h; exact absurd (Finset.mem_univ z) h

/-- Entry formula for `jwCreate p = (jwAnnihilate p)ᴴ`. -/
theorem jwCreate_apply {n : ℕ} (p : Fin n) (y z : Fin n → Bool) :
    jwCreate p y z =
      if z p = false ∧ y = z + singleBit p then
        (signVal (jwPrefix p ⬝ᵥ z) : ℂ)
      else 0 := by
  rw [jwCreate_eq_conjTranspose, Matrix.conjTranspose_apply, jwAnnihilate_apply]
  have hiff : (y p = true ∧ z = y + singleBit p) ↔ (z p = false ∧ y = z + singleBit p) := by
    constructor
    · rintro ⟨hyp, rfl⟩
      refine ⟨?_, by rw [add_assoc, Cslib.BitString.add_self, add_zero]⟩
      rw [bit_add_singleBit]; simp [hyp]
    · rintro ⟨hzp, rfl⟩
      refine ⟨?_, by rw [add_assoc, Cslib.BitString.add_self, add_zero]⟩
      rw [bit_add_singleBit]; simp [hzp]
  by_cases h : z p = false ∧ y = z + singleBit p
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd (hiff.mpr h) hc,
      ite_eq_left_iff.mpr fun hc ↦ absurd h hc]
    rw [h.2, jwPrefix_dotProduct_add_singleBit]
    simp [Complex.conj_ofReal]
  · rw [ite_eq_right (fun hc ↦ absurd (hiff.mp hc) h),
      ite_eq_right (fun hc ↦ absurd hc h), star_zero]

/-- Action of `jwAnnihilate p` on a Slater determinant `ket z`. -/
theorem jwAnnihilate_mulVec_ket {n : ℕ} (p : Fin n) (z : Fin n → Bool) :
    jwAnnihilate p *ᵥ (ket z).ofLp =
      if z p = true then (signVal (jwPrefix p ⬝ᵥ z) : ℂ) • (ket (z + singleBit p)).ofLp
      else 0 := by
  ext y
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single z]
  · simp only [ket_apply, ite_true, mul_one, jwAnnihilate_apply]
    by_cases hzp : z p = true <;> by_cases hy : y = z + singleBit p <;> simp [hzp, hy]
  · intro w _ hw; simp [ket_apply, hw]
  · intro h; exact absurd (Finset.mem_univ z) h

/-- Action of `jwCreate p` on a Slater determinant `ket z`. -/
theorem jwCreate_mulVec_ket {n : ℕ} (p : Fin n) (z : Fin n → Bool) :
    jwCreate p *ᵥ (ket z).ofLp =
      if z p = false then (signVal (jwPrefix p ⬝ᵥ z) : ℂ) • (ket (z + singleBit p)).ofLp
      else 0 := by
  ext y
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single z]
  · simp only [ket_apply, ite_true, mul_one, jwCreate_apply]
    by_cases hzp : z p = false <;> by_cases hy : y = z + singleBit p <;> simp [hzp, hy]
  · intro w _ hw; simp [ket_apply, hw]
  · intro h; exact absurd (Finset.mem_univ z) h

/-- Two matrices are equal if they agree on every computational basis state `ket z`. -/
theorem matrix_eq_of_mulVec_ket {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (h : ∀ z : ι, A *ᵥ (ket z).ofLp = B *ᵥ (ket z).ofLp) : A = B := by
  ext y z
  have hz := congrFun (h z) y
  simpa [Matrix.mulVec, dotProduct, ket_apply] using hz

/-- Canonical anticommutation relation `{a_p, a_q} = 0` (`main.tex:329`). -/
theorem jwAnnihilate_anticomm {n : ℕ} (p q : Fin n) :
    jwAnnihilate p * jwAnnihilate q + jwAnnihilate q * jwAnnihilate p = 0 := by
  refine matrix_eq_of_mulVec_ket fun z ↦ ?_
  rw [Matrix.add_mulVec, Matrix.zero_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    jwAnnihilate_mulVec_ket, jwAnnihilate_mulVec_ket]
  rcases lt_trichotomy p q with hpq | rfl | hqp
  · have hp_ne : p ≠ q := ne_of_lt hpq
    by_cases hzp : z p = true
    · by_cases hzq : z q = true
      · have hzqp : (z + singleBit q) p = true := by
          rw [bit_add_singleBit]; simp [hzp, hp_ne]
        have hzpq : (z + singleBit p) q = true := by
          rw [bit_add_singleBit]; simp [hzq, hp_ne.symm]
        simp only [hzp, hzq, ite_true, Matrix.mulVec_smul, jwAnnihilate_mulVec_ket, hzqp, hzpq,
          smul_smul, jwPrefix_dotProduct_add_singleBit, add_assoc, add_comm (singleBit q)]
        have hlt1 : decide (q < p) = false := decide_eq_false (not_lt_of_gt hpq)
        have hlt2 : decide (p < q) = true := decide_eq_true hpq
        rw [hlt1, hlt2, signVal_xor, signVal_xor, signVal_false, signVal_true, ← add_smul]
        have h0 : (signVal (jwPrefix q ⬝ᵥ z) : ℂ) * ((signVal (jwPrefix p ⬝ᵥ z) * 1 : ℝ) : ℂ) +
            (signVal (jwPrefix p ⬝ᵥ z) : ℂ) * ((signVal (jwPrefix q ⬝ᵥ z) * -1 : ℝ) : ℂ) = 0 := by
          push_cast; ring
        rw [h0, zero_smul]
      · have hzpq : ¬ (z + singleBit p) q = true := by
          rw [bit_add_singleBit]; simp [hzq, hp_ne.symm]
        simp [hzp, hzq, hzpq, Matrix.mulVec_smul, jwAnnihilate_mulVec_ket]
    · by_cases hzq : z q = true
      · have hzqp : ¬ (z + singleBit q) p = true := by
          rw [bit_add_singleBit]; simp [hzp, hp_ne]
        simp [hzp, hzq, hzqp, Matrix.mulVec_smul, jwAnnihilate_mulVec_ket]
      · simp [hzp, hzq]
  · by_cases hzp : z p = true
    · have hzpp : ¬ (z + singleBit p) p = true := by
        rw [bit_add_singleBit]; simp [hzp]
      simp [hzp, hzpp, Matrix.mulVec_smul, jwAnnihilate_mulVec_ket]
    · simp [hzp]
  · have hq_ne : q ≠ p := ne_of_lt hqp
    by_cases hzp : z p = true
    · by_cases hzq : z q = true
      · have hzqp : (z + singleBit q) p = true := by
          rw [bit_add_singleBit]; simp [hzp, hq_ne.symm]
        have hzpq : (z + singleBit p) q = true := by
          rw [bit_add_singleBit]; simp [hzq, hq_ne]
        simp only [hzp, hzq, ite_true, Matrix.mulVec_smul, jwAnnihilate_mulVec_ket, hzqp, hzpq,
          smul_smul, jwPrefix_dotProduct_add_singleBit, add_assoc, add_comm (singleBit q)]
        have hlt1 : decide (q < p) = true := decide_eq_true hqp
        have hlt2 : decide (p < q) = false := decide_eq_false (not_lt_of_gt hqp)
        rw [hlt1, hlt2, signVal_xor, signVal_xor, signVal_false, signVal_true, ← add_smul]
        have h0 : (signVal (jwPrefix q ⬝ᵥ z) : ℂ) * ((signVal (jwPrefix p ⬝ᵥ z) * -1 : ℝ) : ℂ) +
            (signVal (jwPrefix p ⬝ᵥ z) : ℂ) * ((signVal (jwPrefix q ⬝ᵥ z) * 1 : ℝ) : ℂ) = 0 := by
          push_cast; ring
        rw [h0, zero_smul]
      · have hzpq : ¬ (z + singleBit p) q = true := by
          rw [bit_add_singleBit]; simp [hzq, hq_ne]
        simp [hzp, hzq, hzpq, Matrix.mulVec_smul, jwAnnihilate_mulVec_ket]
    · by_cases hzq : z q = true
      · have hzqp : ¬ (z + singleBit q) p = true := by
          rw [bit_add_singleBit]; simp [hzp, hq_ne.symm]
        simp [hzp, hzq, hzqp, Matrix.mulVec_smul, jwAnnihilate_mulVec_ket]
      · simp [hzp, hzq]

/-- Canonical anticommutation relation `{a_p†, a_q†} = 0` (`main.tex:329`). -/
theorem jwCreate_anticomm {n : ℕ} (p q : Fin n) :
    jwCreate p * jwCreate q + jwCreate q * jwCreate p = 0 := by
  have h := congrArg Matrix.conjTranspose (jwAnnihilate_anticomm q p)
  simpa [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, jwCreate_eq_conjTranspose] using h

/-- Canonical anticommutation relation `{a_p, a_q†} = δ_{pq} I` (`main.tex:329`). -/
theorem jwAnnihilate_jwCreate_anticomm {n : ℕ} (p q : Fin n) :
    jwAnnihilate p * jwCreate q + jwCreate q * jwAnnihilate p =
      if p = q then 1 else 0 := by
  refine matrix_eq_of_mulVec_ket fun z ↦ ?_
  rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    jwAnnihilate_mulVec_ket, jwCreate_mulVec_ket]
  rcases lt_trichotomy p q with hpq | rfl | hqp
  · have hp_ne : p ≠ q := ne_of_lt hpq
    rw [ite_eq_right (fun h ↦ absurd h hp_ne), Matrix.zero_mulVec]
    by_cases hzp : z p = true
    · by_cases hzq : z q = false
      · have hzqp : (z + singleBit q) p = true := by
          rw [bit_add_singleBit]; simp [hzp, hp_ne]
        have hzpq : (z + singleBit p) q = false := by
          rw [bit_add_singleBit]; simp [hzq, hp_ne.symm]
        simp only [hzp, hzq, ite_true, Matrix.mulVec_smul, jwAnnihilate_mulVec_ket,
          jwCreate_mulVec_ket, hzqp, hzpq, smul_smul, jwPrefix_dotProduct_add_singleBit,
          add_assoc, add_comm (singleBit q)]
        have hlt1 : decide (q < p) = false := decide_eq_false (not_lt_of_gt hpq)
        have hlt2 : decide (p < q) = true := decide_eq_true hpq
        rw [hlt1, hlt2, signVal_xor, signVal_xor, signVal_false, signVal_true, ← add_smul]
        have h0 : (signVal (jwPrefix q ⬝ᵥ z) : ℂ) * ((signVal (jwPrefix p ⬝ᵥ z) * 1 : ℝ) : ℂ) +
            (signVal (jwPrefix p ⬝ᵥ z) : ℂ) * ((signVal (jwPrefix q ⬝ᵥ z) * -1 : ℝ) : ℂ) = 0 := by
          push_cast; ring
        rw [h0, zero_smul]
      · have hzpq : ¬ (z + singleBit p) q = false := by
          rw [bit_add_singleBit]; simp [hzq, hp_ne.symm]
        simp [hzp, hzq, hzpq, Matrix.mulVec_smul, jwCreate_mulVec_ket]
    · by_cases hzq : z q = false
      · have hzqp : ¬ (z + singleBit q) p = true := by
          rw [bit_add_singleBit]; simp [hzp, hp_ne]
        simp [hzp, hzq, hzqp, Matrix.mulVec_smul, jwAnnihilate_mulVec_ket]
      · simp [hzp, hzq]
  · simp only [ite_true, Matrix.one_mulVec]
    cases hzp : z p
    · have hzpp : (z + singleBit p) p = true := by
        rw [bit_add_singleBit]; simp [hzp]
      simp only [Bool.false_eq_true, ite_false, ite_true, Matrix.mulVec_smul,
        jwAnnihilate_mulVec_ket, hzpp, Matrix.mulVec_zero, add_zero, smul_smul,
        jwPrefix_dotProduct_add_singleBit, add_assoc, Cslib.BitString.add_self]
      have hlt : decide (p < p) = false := decide_eq_false (lt_irrefl p)
      rw [hlt, signVal_xor, signVal_false, mul_one]
      have hsq : (signVal (jwPrefix p ⬝ᵥ z) : ℂ) * (signVal (jwPrefix p ⬝ᵥ z) : ℂ) = 1 := by
        exact_mod_cast signVal_mul_self (jwPrefix p ⬝ᵥ z)
      rw [hsq, one_smul]
    · have hzpp : (z + singleBit p) p = false := by
        rw [bit_add_singleBit]; simp [hzp]
      simp only [Bool.true_eq_false, ite_false, ite_true, Matrix.mulVec_smul,
        jwCreate_mulVec_ket, hzpp, Matrix.mulVec_zero, zero_add, smul_smul,
        jwPrefix_dotProduct_add_singleBit, add_assoc, Cslib.BitString.add_self, add_zero]
      have hlt : decide (p < p) = false := decide_eq_false (lt_irrefl p)
      rw [hlt, signVal_xor, signVal_false, mul_one]
      have hsq : (signVal (jwPrefix p ⬝ᵥ z) : ℂ) * (signVal (jwPrefix p ⬝ᵥ z) : ℂ) = 1 := by
        exact_mod_cast signVal_mul_self (jwPrefix p ⬝ᵥ z)
      rw [hsq, one_smul]
  · have hq_ne : q ≠ p := ne_of_lt hqp
    rw [ite_eq_right (fun h ↦ absurd h hq_ne.symm), Matrix.zero_mulVec]
    by_cases hzp : z p = true
    · by_cases hzq : z q = false
      · have hzqp : (z + singleBit q) p = true := by
          rw [bit_add_singleBit]; simp [hzp, hq_ne.symm]
        have hzpq : (z + singleBit p) q = false := by
          rw [bit_add_singleBit]; simp [hzq, hq_ne]
        simp only [hzp, hzq, ite_true, Matrix.mulVec_smul, jwAnnihilate_mulVec_ket,
          jwCreate_mulVec_ket, hzqp, hzpq, smul_smul, jwPrefix_dotProduct_add_singleBit,
          add_assoc, add_comm (singleBit q)]
        have hlt1 : decide (q < p) = true := decide_eq_true hqp
        have hlt2 : decide (p < q) = false := decide_eq_false (not_lt_of_gt hqp)
        rw [hlt1, hlt2, signVal_xor, signVal_xor, signVal_false, signVal_true, ← add_smul]
        have h0 : (signVal (jwPrefix q ⬝ᵥ z) : ℂ) * ((signVal (jwPrefix p ⬝ᵥ z) * -1 : ℝ) : ℂ) +
            (signVal (jwPrefix p ⬝ᵥ z) : ℂ) * ((signVal (jwPrefix q ⬝ᵥ z) * 1 : ℝ) : ℂ) = 0 := by
          push_cast; ring
        rw [h0, zero_smul]
      · have hzpq : ¬ (z + singleBit p) q = false := by
          rw [bit_add_singleBit]; simp [hzq, hq_ne]
        simp [hzp, hzq, hzpq, Matrix.mulVec_smul, jwCreate_mulVec_ket]
    · by_cases hzq : z q = false
      · have hzqp : ¬ (z + singleBit q) p = true := by
          rw [bit_add_singleBit]; simp [hzp, hq_ne.symm]
        simp [hzp, hzq, hzqp, Matrix.mulVec_smul, jwAnnihilate_mulVec_ket]
      · simp [hzp, hzq]

/-- Nilpotency `a_p^2 = 0`. -/
theorem jwAnnihilate_mul_self {n : ℕ} (p : Fin n) :
    jwAnnihilate p * jwAnnihilate p = 0 := by
  have h := jwAnnihilate_anticomm p p
  ext y z
  have h0 := congrFun (congrFun h y) z
  simp only [Matrix.add_apply, Matrix.zero_apply] at h0 ⊢
  linear_combination h0 / 2

/-- Nilpotency `(a_p†)^2 = 0`. -/
theorem jwCreate_mul_self {n : ℕ} (p : Fin n) :
    jwCreate p * jwCreate p = 0 := by
  have h := congrArg Matrix.conjTranspose (jwAnnihilate_mul_self p)
  simpa [Matrix.conjTranspose_mul, jwCreate_eq_conjTranspose] using h

/-- `numberOpAt p = a_p† a_p` is diagonal with eigenvalue `1` if `z p = true` and `0` otherwise. -/
theorem numberOpAt_mulVec_ket {n : ℕ} (p : Fin n) (z : Fin n → Bool) :
    numberOpAt p *ᵥ (ket z).ofLp = (if z p = true then (1 : ℂ) else 0) • (ket z).ofLp := by
  rw [numberOpAt_eq_mul, ← Matrix.mulVec_mulVec, jwAnnihilate_mulVec_ket]
  cases hzp : z p
  · simp
  · have hzpp : (z + singleBit p) p = false := by
      rw [bit_add_singleBit]; simp [hzp]
    simp only [ite_true, Matrix.mulVec_smul, jwCreate_mulVec_ket, hzpp, smul_smul,
      jwPrefix_dotProduct_add_singleBit, add_assoc, Cslib.BitString.add_self, add_zero]
    have hlt : decide (p < p) = false := decide_eq_false (lt_irrefl p)
    rw [hlt, signVal_xor, signVal_false, mul_one]
    have hsq : (signVal (jwPrefix p ⬝ᵥ z) : ℂ) * (signVal (jwPrefix p ⬝ᵥ z) : ℂ) = 1 := by
      exact_mod_cast signVal_mul_self (jwPrefix p ⬝ᵥ z)
    rw [hsq]

/-- `totalNumberOp n` acts diagonally on Slater determinants with eigenvalue `occupationCount z`. -/
theorem totalNumberOp_mulVec_ket {n : ℕ} (z : Fin n → Bool) :
    totalNumberOp n *ᵥ (ket z).ofLp = ((occupationCount z : ℕ) : ℂ) • (ket z).ofLp := by
  rw [totalNumberOp_eq_sum, Matrix.sum_mulVec]
  simp_rw [numberOpAt_mulVec_ket]
  rw [← Finset.sum_smul, occupationCount_eq_card, Finset.sum_boole]

/-- `spinZOp spin` acts diagonally on Slater determinants. -/
theorem spinZOp_mulVec_ket {n : ℕ} (spin z : Fin n → Bool) :
    spinZOp spin *ᵥ (ket z).ofLp =
      ((1 / 2 : ℂ) * ∑ p : Fin n, if z p = true then (signVal (spin p) : ℂ) else 0) •
        (ket z).ofLp := by
  rw [spinZOp_eq_sum, Matrix.smul_mulVec, Matrix.sum_mulVec]
  simp_rw [Matrix.smul_mulVec, numberOpAt_mulVec_ket, smul_smul]
  rw [← Finset.sum_smul, smul_smul]
  congr 2
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  split_ifs <;> simp

/-! ### Normal-ordered excitation operators, pure/spectator factorization, and Slater action -/

/-- `createProd` distributes over list concatenation. -/
theorem createProd_append {n : ℕ} (ps₁ ps₂ : List (Fin n)) :
    createProd (ps₁ ++ ps₂) = createProd ps₁ * createProd ps₂ := by
  induction ps₁ with
  | nil => simp
  | cons p ps ih => simp [ih, Matrix.mul_assoc]

/-- `annihilateProd` reverses list concatenation. -/
theorem annihilateProd_append {n : ℕ} (qs₁ qs₂ : List (Fin n)) :
    annihilateProd (qs₁ ++ qs₂) = annihilateProd qs₂ * annihilateProd qs₁ := by
  induction qs₁ with
  | nil => simp
  | cons q qs ih => simp [ih, Matrix.mul_assoc]

/-- Adjoint of `createProd ps` is `annihilateProd ps`. -/
theorem createProd_conjTranspose {n : ℕ} (ps : List (Fin n)) :
    (createProd ps)ᴴ = annihilateProd ps := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp [Matrix.conjTranspose_mul, ih, jwCreate_eq_conjTranspose]

/-- Adjoint of `annihilateProd qs` is `createProd qs`. -/
theorem annihilateProd_conjTranspose {n : ℕ} (qs : List (Fin n)) :
    (annihilateProd qs)ᴴ = createProd qs := by
  rw [← createProd_conjTranspose, Matrix.conjTranspose_conjTranspose]

/-- Adjoint of a normal-ordered excitation operator swaps creation and annihilation lists:
`(Ê^{ps}_{qs})† = Ê^{qs}_{ps}`. -/
theorem fermionExcitation_conjTranspose {n : ℕ} (ps qs : List (Fin n)) :
    (fermionExcitation ps qs)ᴴ = fermionExcitation qs ps := by
  rw [fermionExcitation_eq_mul, fermionExcitation_eq_mul, Matrix.conjTranspose_mul,
    createProd_conjTranspose, annihilateProd_conjTranspose]

/-- Bitmask flipping every orbital in a list `l` (XOR of `singleBit p` for `p ∈ l`). -/
def listMask {n : ℕ} : List (Fin n) → (Fin n → Bool)
  | [] => 0
  | p :: ps => singleBit p + listMask ps

/-- `listMask` on `[]` is `0`. -/
@[simp] theorem listMask_nil {n : ℕ} : listMask ([] : List (Fin n)) = 0 := by rfl

/-- `listMask` on `p :: ps` flips bit `p` relative to `listMask ps`. -/
@[simp] theorem listMask_cons {n : ℕ} (p : Fin n) (ps : List (Fin n)) :
    listMask (p :: ps) = singleBit p + listMask ps := by rfl

/-- For a nodup list `l`, `listMask l i = true` iff `i ∈ l`. -/
theorem listMask_apply_of_nodup {n : ℕ} {l : List (Fin n)} (hl : l.Nodup) (i : Fin n) :
    listMask l i = decide (i ∈ l) := by
  induction l with
  | nil => simp only [listMask_nil, List.not_mem_nil, decide_false]; rfl
  | cons p ps ih =>
    rw [List.nodup_cons] at hl
    rw [listMask_cons, Pi.add_apply, singleBit_apply, ih hl.2]
    change (decide (i = p) ^^ decide (i ∈ ps)) = decide (i ∈ p :: ps)
    by_cases hip : i = p
    · subst hip; simp [hl.1]
    · simp [hip]

/-- Moving `jwAnnihilate q` past `createProd rs` multiplies by `(-1)^rs.length` when `q ∉ rs`. -/
private lemma createProd_mul_jwAnnihilate_of_not_mem {n : ℕ} (rs : List (Fin n)) {q : Fin n}
    (hq : q ∉ rs) :
    createProd rs * jwAnnihilate q = ((-1 : ℂ) ^ rs.length) • (jwAnnihilate q * createProd rs) := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    have hne : q ≠ r := fun h ↦ hq (by simp [h])
    have hq' : q ∉ rs := fun h ↦ hq (by simp [h])
    have hanti : jwCreate r * jwAnnihilate q = -(jwAnnihilate q * jwCreate r) := by
      have h := jwAnnihilate_jwCreate_anticomm q r
      rw [ite_eq_right (fun hc ↦ absurd hc hne)] at h
      exact eq_neg_of_add_eq_zero_right h
    calc createProd (r :: rs) * jwAnnihilate q
        = jwCreate r * (createProd rs * jwAnnihilate q) := by
            simp only [createProd_cons, Matrix.mul_assoc]
      _ = jwCreate r * (((-1 : ℂ) ^ rs.length) • (jwAnnihilate q * createProd rs)) := by
            rw [ih hq']
      _ = ((-1 : ℂ) ^ rs.length) • ((jwCreate r * jwAnnihilate q) * createProd rs) := by
            rw [Matrix.mul_smul, Matrix.mul_assoc]
      _ = ((-1 : ℂ) ^ rs.length) • ((-(jwAnnihilate q * jwCreate r)) * createProd rs) := by
            rw [hanti]
      _ = ((-1 : ℂ) ^ (r :: rs).length) • (jwAnnihilate q * createProd (r :: rs)) := by
            simp only [Matrix.neg_mul, smul_neg, List.length_cons, pow_succ, mul_neg_one,
              neg_smul, Matrix.mul_assoc, createProd_cons]

/-- Moving `jwAnnihilate q` past `annihilateProd rs` multiplies by `(-1)^rs.length`. -/
theorem annihilateProd_mul_jwAnnihilate {n : ℕ} (rs : List (Fin n)) (q : Fin n) :
    annihilateProd rs * jwAnnihilate q =
      ((-1 : ℂ) ^ rs.length) • (jwAnnihilate q * annihilateProd rs) := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    have hanti : jwAnnihilate r * jwAnnihilate q = -(jwAnnihilate q * jwAnnihilate r) :=
      eq_neg_of_add_eq_zero_left (jwAnnihilate_anticomm r q)
    calc annihilateProd (r :: rs) * jwAnnihilate q
        = annihilateProd rs * (jwAnnihilate r * jwAnnihilate q) := by
            simp only [annihilateProd_cons, Matrix.mul_assoc]
      _ = -(annihilateProd rs * jwAnnihilate q * jwAnnihilate r) := by
            rw [hanti, Matrix.mul_neg, Matrix.mul_assoc]
      _ = -(((-1 : ℂ) ^ rs.length) • (jwAnnihilate q * annihilateProd rs) * jwAnnihilate r) := by
            rw [ih]
      _ = ((-1 : ℂ) ^ (r :: rs).length) • (jwAnnihilate q * annihilateProd (r :: rs)) := by
            simp only [Matrix.smul_mul, ← smul_neg, List.length_cons, pow_succ, mul_neg_one,
              neg_smul, Matrix.mul_assoc, annihilateProd_cons]

/-- Moving `jwCreate p` past `createProd rs` multiplies by `(-1)^rs.length`. -/
theorem createProd_mul_jwCreate {n : ℕ} (rs : List (Fin n)) (p : Fin n) :
    createProd rs * jwCreate p = ((-1 : ℂ) ^ rs.length) • (jwCreate p * createProd rs) := by
  have h := congrArg Matrix.conjTranspose (annihilateProd_mul_jwAnnihilate rs p)
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul,
    annihilateProd_conjTranspose] at h
  rw [← jwCreate_eq_conjTranspose] at h
  have hstar : star ((-1 : ℂ) ^ rs.length) = (-1 : ℂ) ^ rs.length := by
    induction rs.length with
    | zero => simp
    | succ k ih => simp [pow_succ, ih]
  rw [hstar] at h
  have h2 := congrArg (fun M ↦ ((-1 : ℂ) ^ rs.length) • M) h.symm
  simp only [smul_smul, ← mul_pow, neg_mul_neg, mul_one, one_pow, one_smul] at h2
  exact h2

/-- **Pure-and-spectator factorization (`eq:pure_and_spectator`, `main.tex:404-408`)**:
for lists `ps, qs, rs` with `qs` disjoint from `rs`,
`Ê^{ps ++ rs}_{qs ++ rs} = Ê^{ps}_{qs} * Ê^{rs}_{rs}`. -/
theorem fermionExcitation_pure_spectator {n : ℕ} (ps qs rs : List (Fin n))
    (hdisj : ∀ q ∈ qs, q ∉ rs) :
    fermionExcitation (ps ++ rs) (qs ++ rs) =
      fermionExcitation ps qs * fermionExcitation rs rs := by
  have hcomm_one : ∀ q : Fin n, q ∉ rs →
      fermionExcitation rs rs * jwAnnihilate q = jwAnnihilate q * fermionExcitation rs rs := by
    intro q hq
    rw [fermionExcitation_eq_mul, Matrix.mul_assoc, annihilateProd_mul_jwAnnihilate,
      Matrix.mul_smul, ← Matrix.mul_assoc, createProd_mul_jwAnnihilate_of_not_mem rs hq,
      Matrix.smul_mul, smul_smul, ← mul_pow, neg_mul_neg, mul_one, one_pow, one_smul,
      Matrix.mul_assoc]
  have hcomm : fermionExcitation rs rs * annihilateProd qs =
      annihilateProd qs * fermionExcitation rs rs := by
    induction qs with
    | nil => simp
    | cons q qs ih =>
      have hq : q ∉ rs := hdisj q (by simp)
      have hqs : ∀ x ∈ qs, x ∉ rs := fun x hx ↦ hdisj x (by simp [hx])
      calc fermionExcitation rs rs * annihilateProd (q :: qs)
          = (fermionExcitation rs rs * annihilateProd qs) * jwAnnihilate q := by
              simp only [annihilateProd_cons, Matrix.mul_assoc]
        _ = annihilateProd qs * (fermionExcitation rs rs * jwAnnihilate q) := by
              rw [ih hqs, Matrix.mul_assoc]
        _ = annihilateProd (q :: qs) * fermionExcitation rs rs := by
              rw [hcomm_one q hq, annihilateProd_cons, Matrix.mul_assoc]
  calc fermionExcitation (ps ++ rs) (qs ++ rs)
      = createProd ps * (fermionExcitation rs rs * annihilateProd qs) := by
          rw [fermionExcitation_eq_mul, createProd_append, annihilateProd_append,
            fermionExcitation_eq_mul]
          simp only [Matrix.mul_assoc]
    _ = fermionExcitation ps qs * fermionExcitation rs rs := by
          rw [hcomm, ← Matrix.mul_assoc, ← fermionExcitation_eq_mul]

/-- Any nodup spectator operator `Ê^{rs}_{rs}` acts diagonally on Slater determinants with
eigenvalue `1` if every `r ∈ rs` is occupied and `0` otherwise (`main.tex:410`). -/
theorem fermionExcitation_spectator_mulVec_ket {n : ℕ} {rs : List (Fin n)} (hrs : rs.Nodup)
    (z : Fin n → Bool) :
    fermionExcitation rs rs *ᵥ (ket z).ofLp =
      (if ∀ r ∈ rs, z r = true then (1 : ℂ) else 0) • (ket z).ofLp := by
  induction rs with
  | nil => simp [fermionExcitation_eq_mul]
  | cons r rs ih =>
    rw [List.nodup_cons] at hrs
    have hfact : fermionExcitation (r :: rs) (r :: rs) =
        fermionExcitation [r] [r] * fermionExcitation rs rs := by
      simpa using fermionExcitation_pure_spectator [r] [r] rs (fun q hq ↦ by
        simp only [List.mem_singleton] at hq; subst hq; exact hrs.1)
    have hsingle : fermionExcitation [r] [r] = numberOpAt r := by
      simp [fermionExcitation_eq_mul, numberOpAt_eq_mul]
    rw [hfact, hsingle, ← Matrix.mulVec_mulVec, ih hrs.2, Matrix.mulVec_smul,
      numberOpAt_mulVec_ket, smul_smul]
    congr 1
    by_cases hr : z r = true <;> simp [hr]

/-- Action of `annihilateProd qs` on `ket z` when `qs` is nodup and all `q ∈ qs` are occupied. -/
theorem annihilateProd_mulVec_ket_of_nodup {n : ℕ} {qs : List (Fin n)} (hnd : qs.Nodup)
    {z : Fin n → Bool} (hocc : ∀ q ∈ qs, z q = true) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      annihilateProd qs *ᵥ (ket z).ofLp = s • (ket (z + listMask qs)).ofLp := by
  induction qs generalizing z with
  | nil => exact ⟨1, .inl rfl, by simp⟩
  | cons q qs ih =>
    rw [List.nodup_cons] at hnd
    have hzq : z q = true := hocc q (by simp)
    have hocc' : ∀ x ∈ qs, (z + singleBit q) x = true := by
      intro x hx
      have hne : x ≠ q := fun h ↦ hnd.1 (h ▸ hx)
      rw [bit_add_singleBit]
      simp [hocc x (by simp [hx]), hne]
    obtain ⟨s', hs', hact⟩ := ih hnd.2 hocc'
    refine ⟨s' * (signVal (jwPrefix q ⬝ᵥ z) : ℂ), ?_, ?_⟩
    · rcases hs' with rfl | rfl <;> cases jwPrefix q ⬝ᵥ z <;> simp
    · rw [annihilateProd_cons, ← Matrix.mulVec_mulVec, jwAnnihilate_mulVec_ket,
        ite_eq_left_iff.mpr fun h ↦ absurd hzq h, Matrix.mulVec_smul, hact, smul_smul,
        listMask_cons, add_assoc]
      rw [mul_comm]

/-- `annihilateProd qs *ᵥ ket z = 0` whenever `qs` has a duplicate or an unoccupied index. -/
theorem annihilateProd_mulVec_ket_eq_zero {n : ℕ} (qs : List (Fin n)) (z : Fin n → Bool)
    (h : ¬ qs.Nodup ∨ ∃ q ∈ qs, z q = false) :
    annihilateProd qs *ᵥ (ket z).ofLp = 0 := by
  induction qs generalizing z with
  | nil =>
    rcases h with hnd | ⟨q, hq, _⟩
    · exact absurd List.nodup_nil hnd
    · exact absurd hq (by simp)
  | cons q qs ih =>
    rw [annihilateProd_cons, ← Matrix.mulVec_mulVec, jwAnnihilate_mulVec_ket]
    by_cases hzq : z q = true
    · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hzq hc, Matrix.mulVec_smul]
      suffices hzero : annihilateProd qs *ᵥ (ket (z + singleBit q)).ofLp = 0 by
        rw [hzero, smul_zero]
      apply ih
      rcases h with hnd | ⟨x, hx, hzx⟩
      · rw [List.nodup_cons, not_and_or] at hnd
        rcases hnd with hmem | hnd'
        · right
          refine ⟨q, not_not.mp hmem, ?_⟩
          rw [bit_add_singleBit]; simp [hzq]
        · exact .inl hnd'
      · rcases List.mem_cons.mp hx with rfl | hx'
        · simp [hzq] at hzx
        · by_cases hxq : x = q
          · subst hxq; simp [hzq] at hzx
          · right
            refine ⟨x, hx', ?_⟩
            rw [bit_add_singleBit]; simp [hzx, hxq]
    · rw [ite_eq_right (fun hc ↦ absurd hc hzq), Matrix.mulVec_zero]

/-- Action of `createProd ps` on `ket z` when `ps` is nodup and all `p ∈ ps` are unoccupied. -/
theorem createProd_mulVec_ket_of_nodup {n : ℕ} {ps : List (Fin n)} (hnd : ps.Nodup)
    {z : Fin n → Bool} (hemp : ∀ p ∈ ps, z p = false) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      createProd ps *ᵥ (ket z).ofLp = s • (ket (z + listMask ps)).ofLp := by
  induction ps with
  | nil => exact ⟨1, .inl rfl, by simp⟩
  | cons p ps ih =>
    rw [List.nodup_cons] at hnd
    have hemp' : ∀ x ∈ ps, z x = false := fun x hx ↦ hemp x (by simp [hx])
    obtain ⟨s', hs', hact⟩ := ih hnd.2 hemp'
    have hzp : (z + listMask ps) p = false := by
      rw [Pi.add_apply, listMask_apply_of_nodup hnd.2]
      change (z p ^^ decide (p ∈ ps)) = false
      simp [hemp p (by simp), hnd.1]
    refine ⟨(signVal (jwPrefix p ⬝ᵥ (z + listMask ps)) : ℂ) * s', ?_, ?_⟩
    · rcases hs' with rfl | rfl <;> cases jwPrefix p ⬝ᵥ (z + listMask ps) <;> simp
    · rw [createProd_cons, ← Matrix.mulVec_mulVec, hact, Matrix.mulVec_smul,
        jwCreate_mulVec_ket, ite_eq_left_iff.mpr fun h ↦ absurd hzp h, smul_smul,
        listMask_cons, add_assoc, add_comm (listMask ps), mul_comm]

/-- `createProd ps *ᵥ ket z = 0` whenever `ps` has a duplicate or an occupied index. -/
theorem createProd_mulVec_ket_eq_zero {n : ℕ} (ps : List (Fin n)) (z : Fin n → Bool)
    (h : ¬ ps.Nodup ∨ ∃ p ∈ ps, z p = true) :
    createProd ps *ᵥ (ket z).ofLp = 0 := by
  induction ps with
  | nil =>
    rcases h with hnd | ⟨p, hp, _⟩
    · exact absurd List.nodup_nil hnd
    · exact absurd hp (by simp)
  | cons p ps ih =>
    rw [createProd_cons, ← Matrix.mulVec_mulVec]
    by_cases hsub : ¬ ps.Nodup ∨ ∃ x ∈ ps, z x = true
    · rw [ih hsub, Matrix.mulVec_zero]
    · push Not at hsub
      obtain ⟨hnd_ps, hemp_ps⟩ := hsub
      obtain ⟨s', _, hact⟩ := createProd_mulVec_ket_of_nodup hnd_ps (fun x hx ↦
        Bool.eq_false_iff.mpr (hemp_ps x hx))
      rw [hact, Matrix.mulVec_smul, jwCreate_mulVec_ket]
      have hzp : ¬ (z + listMask ps) p = false := by
        rw [Pi.add_apply, listMask_apply_of_nodup hnd_ps]
        change ¬ (z p ^^ decide (p ∈ ps)) = false
        rcases h with hnd | ⟨x, hx, hzx⟩
        · rw [List.nodup_cons, not_and_or] at hnd
          rcases hnd with hmem | hnd'
          · have hpm : p ∈ ps := not_not.mp hmem
            have hzpf : z p = false := Bool.eq_false_iff.mpr (hemp_ps p hpm)
            simp [hpm, hzpf]
          · exact absurd hnd_ps hnd'
        · rcases List.mem_cons.mp hx with hxp | hx'
          · subst hxp
            by_cases hpm : x ∈ ps
            · exact absurd hzx (hemp_ps x hpm)
            · simp [hzx, hpm]
          · exact absurd hzx (hemp_ps x hx')
      rw [ite_eq_right (fun hc ↦ absurd hc hzp), smul_zero]

/-- **High-rank annihilation (`main.tex:471`)**: any normal-ordered excitation operator with
excitation rank strictly exceeding `occupationCount z` annihilates `|z⟩`. -/
theorem fermionExcitation_annihilates_low_particle {n : ℕ} (ps qs : List (Fin n))
    (z : Fin n → Bool) (hrank : occupationCount z < qs.length) :
    fermionExcitation ps qs *ᵥ (ket z).ofLp = 0 := by
  rw [fermionExcitation_eq_mul, ← Matrix.mulVec_mulVec]
  suffices hzero : annihilateProd qs *ᵥ (ket z).ofLp = 0 by
    rw [hzero, Matrix.mulVec_zero]
  apply annihilateProd_mulVec_ket_eq_zero
  by_cases hnd : qs.Nodup
  · right
    by_contra hall
    push Not at hall
    have hsub : qs.toFinset ⊆ Finset.univ.filter (fun p : Fin n ↦ z p = true) := by
      intro q hq
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false (hall q (List.mem_toFinset.mp hq))⟩
    have hcard : qs.length ≤ occupationCount z := by
      rw [occupationCount_eq_card, ← List.toFinset_card_of_nodup hnd]
      exact Finset.card_le_card hsub
    omega
  · exact .inl hnd

/-! ### Pure excitations, `A^3 = -A`, Rodrigues formula, and Evangelista–Magoulas BCH -/

/-- A pure `m`-body excitation `(ps, qs)` (`m ≥ 1`): equal lengths, no duplicate indices, and
disjoint creation and annihilation orbital sets (`main.tex:409-411`). -/
structure IsPureExcitation {n : ℕ} (ps qs : List (Fin n)) : Prop where
  /-- Equal creation and annihilation rank (`m`). -/
  len_eq : ps.length = qs.length
  /-- Positive excitation rank (`m ≥ 1`). -/
  pos : 0 < ps.length
  /-- Creation indices are pairwise distinct. -/
  nodup_p : ps.Nodup
  /-- Annihilation indices are pairwise distinct. -/
  nodup_q : qs.Nodup
  /-- Creation and annihilation index sets are disjoint. -/
  disjoint : ∀ p ∈ ps, p ∉ qs

/-- Action of a pure excitation operator `Ê^{ps}_{qs}` on a Slater determinant `ket z`. -/
theorem fermionExcitation_mulVec_ket_of_pure {n : ℕ} {ps qs : List (Fin n)}
    (h : IsPureExcitation ps qs) (z : Fin n → Bool) :
    ((∀ q ∈ qs, z q = true) ∧ (∀ p ∈ ps, z p = false) →
      ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
        fermionExcitation ps qs *ᵥ (ket z).ofLp =
          s • (ket (z + listMask qs + listMask ps)).ofLp) ∧
    (¬ ((∀ q ∈ qs, z q = true) ∧ (∀ p ∈ ps, z p = false)) →
      fermionExcitation ps qs *ᵥ (ket z).ofLp = 0) := by
  constructor
  · rintro ⟨hocc, hemp⟩
    obtain ⟨s₁, hs₁, ha⟩ := annihilateProd_mulVec_ket_of_nodup h.nodup_q hocc
    have hemp' : ∀ p ∈ ps, (z + listMask qs) p = false := by
      intro p hp
      rw [Pi.add_apply, listMask_apply_of_nodup h.nodup_q]
      change (z p ^^ decide (p ∈ qs)) = false
      simp [hemp p hp, h.disjoint p hp]
    obtain ⟨s₂, hs₂, hc⟩ := createProd_mulVec_ket_of_nodup h.nodup_p hemp'
    refine ⟨s₂ * s₁, ?_, ?_⟩
    · rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> simp
    · rw [fermionExcitation_eq_mul, ← Matrix.mulVec_mulVec, ha, Matrix.mulVec_smul, hc,
        smul_smul, mul_comm]
  · intro hnot
    rw [fermionExcitation_eq_mul, ← Matrix.mulVec_mulVec]
    by_cases hocc : ∀ q ∈ qs, z q = true
    · obtain ⟨s₁, _, ha⟩ := annihilateProd_mulVec_ket_of_nodup h.nodup_q hocc
      rw [ha, Matrix.mulVec_smul]
      have hex : ∃ p ∈ ps, (z + listMask qs) p = true := by
        have hnot_emp : ¬ ∀ p ∈ ps, z p = false := fun hemp ↦ hnot ⟨hocc, hemp⟩
        push Not at hnot_emp
        obtain ⟨p, hp, hzp⟩ := hnot_emp
        refine ⟨p, hp, ?_⟩
        rw [Pi.add_apply, listMask_apply_of_nodup h.nodup_q]
        change (z p ^^ decide (p ∈ qs)) = true
        simp [Bool.eq_true_of_not_eq_false hzp, h.disjoint p hp]
      rw [createProd_mulVec_ket_eq_zero ps _ (.inr hex), smul_zero]
    · push Not at hocc
      obtain ⟨q, hq, hzq⟩ := hocc
      rw [annihilateProd_mulVec_ket_eq_zero qs z (.inr ⟨q, hq, Bool.eq_false_iff.mpr hzq⟩),
        Matrix.mulVec_zero]

/-- Symmetry of `IsPureExcitation` under swapping `ps` and `qs`. -/
theorem IsPureExcitation.symm {n : ℕ} {ps qs : List (Fin n)} (h : IsPureExcitation ps qs) :
    IsPureExcitation qs ps :=
  ⟨h.len_eq.symm, h.len_eq ▸ h.pos, h.nodup_q, h.nodup_p,
    fun q hq hp ↦ h.disjoint q hp hq⟩

/-- Every pure excitation operator squares to zero: `Ê^2 = 0`. -/
theorem fermionExcitation_mul_self_of_pure {n : ℕ} {ps qs : List (Fin n)}
    (h : IsPureExcitation ps qs) :
    fermionExcitation ps qs * fermionExcitation ps qs = 0 := by
  refine matrix_eq_of_mulVec_ket fun z ↦ ?_
  rw [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec]
  by_cases hcond : (∀ q ∈ qs, z q = true) ∧ (∀ p ∈ ps, z p = false)
  · obtain ⟨s, _, hact⟩ := (fermionExcitation_mulVec_ket_of_pure h z).1 hcond
    rw [hact, Matrix.mulVec_smul]
    obtain ⟨p₀, hp₀⟩ := List.exists_mem_of_ne_nil ps (List.ne_nil_of_length_pos h.pos)
    have hnot : ¬ ((∀ q ∈ qs, (z + listMask qs + listMask ps) q = true) ∧
        (∀ p ∈ ps, (z + listMask qs + listMask ps) p = false)) := by
      rintro ⟨_, hemp2⟩
      have hp0_val : (z + listMask qs + listMask ps) p₀ = true := by
        simp only [Pi.add_apply, listMask_apply_of_nodup h.nodup_q,
          listMask_apply_of_nodup h.nodup_p]
        change ((z p₀ ^^ decide (p₀ ∈ qs)) ^^ decide (p₀ ∈ ps)) = true
        simp [hcond.2 p₀ hp₀, h.disjoint p₀ hp₀, hp₀]
      have := hemp2 p₀ hp₀
      simp [hp0_val] at this
    rw [(fermionExcitation_mulVec_ket_of_pure h _).2 hnot, smul_zero]
  · rw [(fermionExcitation_mulVec_ket_of_pure h z).2 hcond, Matrix.mulVec_zero]

/-- `Ê† Ê` acts as the orthogonal projection onto determinants where `qs` are occupied and `ps`
are unoccupied. -/
theorem fermionExcitation_conjTranspose_mul_self_of_pure {n : ℕ} {ps qs : List (Fin n)}
    (h : IsPureExcitation ps qs) (z : Fin n → Bool) :
    ((fermionExcitation ps qs)ᴴ * fermionExcitation ps qs) *ᵥ (ket z).ofLp =
      (if (∀ q ∈ qs, z q = true) ∧ (∀ p ∈ ps, z p = false) then (1 : ℂ) else 0) •
        (ket z).ofLp := by
  rw [← Matrix.mulVec_mulVec]
  by_cases hcond : (∀ q ∈ qs, z q = true) ∧ (∀ p ∈ ps, z p = false)
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hcond hc, one_smul]
    obtain ⟨s, hs, hact⟩ := (fermionExcitation_mulVec_ket_of_pure h z).1 hcond
    set z' := z + listMask qs + listMask ps
    have hcond' : (∀ p ∈ ps, z' p = true) ∧ (∀ q ∈ qs, z' q = false) := by
      constructor
      · intro p hp
        dsimp only [z']
        simp only [Pi.add_apply, listMask_apply_of_nodup h.nodup_q,
          listMask_apply_of_nodup h.nodup_p]
        change ((z p ^^ decide (p ∈ qs)) ^^ decide (p ∈ ps)) = true
        simp [hcond.2 p hp, h.disjoint p hp, hp]
      · intro q hq
        dsimp only [z']
        simp only [Pi.add_apply, listMask_apply_of_nodup h.nodup_q,
          listMask_apply_of_nodup h.nodup_p]
        have hq_not_p : q ∉ ps := fun hp ↦ h.disjoint q hp hq
        change ((z q ^^ decide (q ∈ qs)) ^^ decide (q ∈ ps)) = false
        simp [hcond.1 q hq, hq, hq_not_p]
    obtain ⟨t, ht, hact'⟩ := (fermionExcitation_mulVec_ket_of_pure h.symm z').1 hcond'
    have hz'_back : z' + listMask ps + listMask qs = z := by
      dsimp only [z']
      rw [add_assoc (z + listMask qs), Cslib.BitString.add_self, add_zero, add_assoc,
        Cslib.BitString.add_self, add_zero]
    rw [hz'_back] at hact'
    rw [hact, Matrix.mulVec_smul, fermionExcitation_conjTranspose, hact', smul_smul]
    have hst : s * t = 1 := by
      have hinner : star (ket z').ofLp ⬝ᵥ (fermionExcitation ps qs *ᵥ (ket z).ofLp) = s := by
        rw [hact, dotProduct_smul, smul_eq_mul]
        have hkk : star (ket z').ofLp ⬝ᵥ (ket z').ofLp = 1 := by
          rw [dotProduct, Finset.sum_eq_single z']
          · simp [ket_apply]
          · intro x _ hx; simp [ket_apply, hx]
          · intro hc; exact absurd (Finset.mem_univ z') hc
        rw [hkk, mul_one]
      have hinner2 : star (ket z).ofLp ⬝ᵥ ((fermionExcitation ps qs)ᴴ *ᵥ (ket z').ofLp) = t := by
        rw [fermionExcitation_conjTranspose, hact', dotProduct_smul, smul_eq_mul]
        have hkk : star (ket z).ofLp ⬝ᵥ (ket z).ofLp = 1 := by
          rw [dotProduct, Finset.sum_eq_single z]
          · simp [ket_apply]
          · intro x _ hx; simp [ket_apply, hx]
          · intro hc; exact absurd (Finset.mem_univ z) hc
        rw [hkk, mul_one]
      have hadj : star (ket z).ofLp ⬝ᵥ ((fermionExcitation ps qs)ᴴ *ᵥ (ket z').ofLp) =
          star (star (ket z').ofLp ⬝ᵥ (fermionExcitation ps qs *ᵥ (ket z).ofLp)) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
          Finset.mul_sum, star_sum, star_mul', star_star]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hinner2, hinner] at hadj
      rcases hs with rfl | rfl <;> simp at hadj <;> simp [hadj]
    rw [hst, one_smul]
  · rw [ite_eq_right (fun hc ↦ absurd hc hcond), zero_smul,
      (fermionExcitation_mulVec_ket_of_pure h z).2 hcond, Matrix.mulVec_zero]

/-- Partial-isometry identity `Ê Ê† Ê = Ê` for pure excitations. -/
theorem fermionExcitation_partialIsometry_of_pure {n : ℕ} {ps qs : List (Fin n)}
    (h : IsPureExcitation ps qs) :
    fermionExcitation ps qs * (fermionExcitation ps qs)ᴴ * fermionExcitation ps qs =
      fermionExcitation ps qs := by
  refine matrix_eq_of_mulVec_ket fun z ↦ ?_
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    fermionExcitation_conjTranspose_mul_self_of_pure h z]
  by_cases hcond : (∀ q ∈ qs, z q = true) ∧ (∀ p ∈ ps, z p = false)
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hcond hc, one_smul]
  · rw [ite_eq_right (fun hc ↦ absurd hc hcond), zero_smul, Matrix.mulVec_zero]
    exact ((fermionExcitation_mulVec_ket_of_pure h z).2 hcond).symm

/-- **Nilpotency identity `Â^3 = -Â` (`main.tex:372`)** for every pure fermionic anti-Hermitian
generator `Â = Ê - Ê†`. -/
theorem fermionAntiHerm_cube_eq_neg {n : ℕ} {ps qs : List (Fin n)}
    (h : IsPureExcitation ps qs) :
    fermionAntiHerm ps qs * fermionAntiHerm ps qs * fermionAntiHerm ps qs =
      -fermionAntiHerm ps qs := by
  set E := fermionExcitation ps qs
  have hE2 : E * E = 0 := fermionExcitation_mul_self_of_pure h
  have hEd2 : Eᴴ * Eᴴ = 0 := by
    rw [fermionExcitation_conjTranspose]; exact fermionExcitation_mul_self_of_pure h.symm
  have hEE : E * Eᴴ * E = E := fermionExcitation_partialIsometry_of_pure h
  have hEdE : Eᴴ * E * Eᴴ = Eᴴ := by
    have := fermionExcitation_partialIsometry_of_pure h.symm
    simpa [E, fermionExcitation_conjTranspose] using this
  have hA2 : fermionAntiHerm ps qs * fermionAntiHerm ps qs = -(E * Eᴴ + Eᴴ * E) := by
    rw [fermionAntiHerm_eq_sub]
    calc (E - Eᴴ) * (E - Eᴴ)
        = E * E - E * Eᴴ - Eᴴ * E + Eᴴ * Eᴴ := by
            simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
      _ = -(E * Eᴴ + Eᴴ * E) := by rw [hE2, hEd2]; abel
  rw [hA2, fermionAntiHerm_eq_sub]
  calc -(E * Eᴴ + Eᴴ * E) * (E - Eᴴ)
      = -(E * Eᴴ * E - E * Eᴴ * Eᴴ + Eᴴ * E * E - Eᴴ * E * Eᴴ) := by
          simp only [Matrix.neg_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
    _ = -(E - Eᴴ) := by
          rw [hEE, hEdE, Matrix.mul_assoc E Eᴴ Eᴴ, hEd2, Matrix.mul_zero,
            Matrix.mul_assoc Eᴴ E E, hE2, Matrix.mul_zero]
          abel

/-- `fermionGenerator ps qs = -i (Ê - Ê†)` is Hermitian (`Fermion exp`, `main.tex:363`). -/
theorem fermionGenerator_isHermitian {n : ℕ} (ps qs : List (Fin n)) :
    (fermionGenerator ps qs).IsHermitian := by
  rw [Matrix.IsHermitian, fermionGenerator_eq_smul, fermionAntiHerm_eq_sub,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
  simp only [star_neg, Complex.star_def, Complex.conj_I, neg_neg, smul_sub, neg_smul]
  abel

/-- `givensUnitary (fermionGenerator ps qs) θ = exp(θ Â)` (`main.tex:370`). -/
theorem givensUnitary_fermionGenerator_eq_exp_antiHerm {n : ℕ} (ps qs : List (Fin n)) (θ : ℝ) :
    givensUnitary (fermionGenerator ps qs) θ =
      NormedSpace.exp ((θ : ℂ) • fermionAntiHerm ps qs) := by
  rw [givensUnitary_eq_exp, fermionGenerator_eq_smul, smul_smul]
  congr 2
  linear_combination -(θ : ℂ) * Complex.I_sq

/-- A pure fermionic generator (with sign `s = ±1` matching `Ê |z₀⟩ = s |z₁⟩`) satisfies
`IsTransferGenerator` between `z₀` and `z₁` (`eq:10`–`eq:11` and `Fermion exp`). -/
theorem fermionGenerator_isTransferGenerator {n : ℕ} {ps qs : List (Fin n)}
    (h : IsPureExcitation ps qs) {z₀ : Fin n → Bool}
    (hocc : ∀ q ∈ qs, z₀ q = true) (hemp : ∀ p ∈ ps, z₀ p = false) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      IsTransferGenerator (s • fermionGenerator ps qs) z₀ (z₀ + listMask qs + listMask ps) := by
  obtain ⟨s, hs, hact⟩ := (fermionExcitation_mulVec_ket_of_pure h z₀).1 ⟨hocc, hemp⟩
  set z₁ := z₀ + listMask qs + listMask ps
  have hne : z₀ ≠ z₁ := by
    obtain ⟨p₀, hp₀⟩ := List.exists_mem_of_ne_nil ps (List.ne_nil_of_length_pos h.pos)
    intro heq
    have h1 := congrFun heq p₀
    dsimp only [z₁] at h1
    simp only [Pi.add_apply, listMask_apply_of_nodup h.nodup_q,
      listMask_apply_of_nodup h.nodup_p] at h1
    have h2 : z₀ p₀ = ((z₀ p₀ ^^ decide (p₀ ∈ qs)) ^^ decide (p₀ ∈ ps)) := h1
    simp [hemp p₀ hp₀, h.disjoint p₀ hp₀, hp₀] at h2
  have hs_real : star s = s := by rcases hs with rfl | rfl <;> simp
  have hs_sq : s * s = 1 := by rcases hs with rfl | rfl <;> simp
  have hI_gen : Complex.I • (s • fermionGenerator ps qs) = s • fermionAntiHerm ps qs := by
    rw [fermionGenerator_eq_smul, smul_smul, smul_smul]
    congr 1
    linear_combination -s * Complex.I_sq
  have hEd_z0 : (fermionExcitation ps qs)ᴴ *ᵥ (ket z₀).ofLp = 0 := by
    rw [fermionExcitation_conjTranspose]
    obtain ⟨p₀, hp₀⟩ := List.exists_mem_of_ne_nil ps (List.ne_nil_of_length_pos h.pos)
    have hnot : ¬ ((∀ p ∈ ps, z₀ p = true) ∧ (∀ q ∈ qs, z₀ q = false)) := by
      rintro ⟨h1, _⟩; have := h1 p₀ hp₀; simp [hemp p₀ hp₀] at this
    exact (fermionExcitation_mulVec_ket_of_pure h.symm z₀).2 hnot
  have hE_z1 : fermionExcitation ps qs *ᵥ (ket z₁).ofLp = 0 := by
    obtain ⟨p₀, hp₀⟩ := List.exists_mem_of_ne_nil ps (List.ne_nil_of_length_pos h.pos)
    have hnot : ¬ ((∀ q ∈ qs, z₁ q = true) ∧ (∀ p ∈ ps, z₁ p = false)) := by
      rintro ⟨_, h2⟩
      have hv : z₁ p₀ = true := by
        dsimp only [z₁]
        simp only [Pi.add_apply, listMask_apply_of_nodup h.nodup_q,
          listMask_apply_of_nodup h.nodup_p]
        change ((z₀ p₀ ^^ decide (p₀ ∈ qs)) ^^ decide (p₀ ∈ ps)) = true
        simp [hemp p₀ hp₀, h.disjoint p₀ hp₀, hp₀]
      have := h2 p₀ hp₀; simp [hv] at this
    exact (fermionExcitation_mulVec_ket_of_pure h z₁).2 hnot
  have hEd_z1 : (fermionExcitation ps qs)ᴴ *ᵥ (ket z₁).ofLp = s • (ket z₀).ofLp := by
    have hproj := fermionExcitation_conjTranspose_mul_self_of_pure h z₀
    rw [ite_eq_left_iff.mpr fun hc ↦ absurd ⟨hocc, hemp⟩ hc, one_smul] at hproj
    rw [← Matrix.mulVec_mulVec, hact, Matrix.mulVec_smul] at hproj
    have hmul := congrArg (fun v ↦ s • v) hproj
    simpa [smul_smul, hs_sq] using hmul
  refine ⟨s, hs, ⟨hne, ?_, ?_, ?_⟩⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hs_real,
      (fermionGenerator_isHermitian ps qs).eq]
  · rw [hI_gen, fermionAntiHerm_eq_sub, Matrix.smul_mulVec, Matrix.sub_mulVec, hact, hEd_z0,
      sub_zero, smul_smul, hs_sq, one_smul]
  · rw [hI_gen, fermionAntiHerm_eq_sub, Matrix.smul_mulVec, Matrix.sub_mulVec, hE_z1, hEd_z1,
      zero_sub, smul_neg, smul_smul, hs_sq, one_smul]


end Papers.arxiv_2603_08025
