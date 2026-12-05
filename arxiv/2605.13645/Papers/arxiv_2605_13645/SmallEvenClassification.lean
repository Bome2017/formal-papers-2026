module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duaa Abdullah, "Quantum Fractional Revival
   and Entanglement Entropy in Unitary Cayley Graphs", arXiv:2605.13645,
   https://arxiv.org/abs/2605.13645. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13645.CospectralAndEntropy

/-!
# Complete Classification of Quantum Fractional Revival for Small Even Orders

This module formalizes Section 4.2 of *Quantum Fractional Revival and Entanglement Entropy in
Unitary Cayley Graphs* (`arXiv:2605.13645v1`), establishing the complete classification of quantum
fractional revival (QFR) under the adjacency Hamiltonian for unitary Cayley graphs `X_n` with even
`n ≤ 12`:

1. `n = 2`: PST between `(0, 1)` at `t = π / 2` with `α = 0`, `β = -i`.
2. `n = 4`: PST between `(0, 2)` at `t = π / 2` with `α = 0`, `β = -1`.
3. `n = 6`: proper QFR between `(0, 3)` at `t^* = 2π / 3` with `α = -1 / 2`, `β = i √3 / 2`.
4. `n = 8`: exact evolution formulas `U_A(t)_{0, 0} = (cos(4 t) + 3) / 4` and
   `U_A(t)_{4, 0} = (cos(4 t) - 1) / 4`, non-occurrence of QFR between any antipodal pair
   `(u, u + 4)` at any time `t`, and the counterexample at `t = 0` to the omitted `-1 / 4` term.
5. `n = 10`: proper QFR between `(0, 5)` at `t^* = 2π / 5` with `α = (√5 - 1) / 4`,
   `β = i √(10 + 2 √5) / 4`.
6. `n = 12`: exact evolution formulas `U_A(t)_{0, 0} = (cos(4 t) + 2 cos(2 t) + 3) / 6` and
   `U_A(t)_{6, 0} = (cos(4 t) + 2 cos(2 t) - 3) / 6`, and non-occurrence of QFR between any
   antipodal pair `(u, u + 6)` at any time `t`.

## Main declarations

* `Papers.arxiv_2605_13645.hamiltonianEvolution_eight_entries`,
  `Papers.arxiv_2605_13645.not_hasFractionalRevivalAt_eight`,
  `Papers.arxiv_2605_13645.erratum_Thm6classification_counterexample_eight`: `n = 8`
  evolution amplitudes, QFR non-existence, and entry counterexample.
* `Papers.arxiv_2605_13645.hamiltonianEvolution_twelve_entries`,
  `Papers.arxiv_2605_13645.not_hasFractionalRevivalAt_twelve`: `n = 12` evolution amplitudes
  and QFR non-existence.
* `Papers.arxiv_2605_13645.classification_even_le_twelve`: complete classification for even
  `n ≤ 12`.

## Source correspondence

`Art05.tex` (`arXiv:2605.13645v1`):
* `\label{Thm6classification}`: `hamiltonianEvolution_eight_entries`,
  `not_hasFractionalRevivalAt_eight`, `erratum_Thm6classification_counterexample_eight`,
  `hamiltonianEvolution_twelve_entries`, `not_hasFractionalRevivalAt_twelve`,
  `classification_even_le_twelve`.

## Formalization Notes

* `\label{Thm6classification}` (proof of Case `n = 8`): omits the constant term `-1 / 4` in
  `U_A(t)_{4, 0} = (cos(4 t) - 1) / 4`, writing `(cos(4 t)) / 4`. The conclusion that no QFR
  occurs between antipodal pairs for `n = 8` still holds (`not_hasFractionalRevivalAt_eight`), and
  the entry formula discrepancy is witnessed in `erratum_Thm6classification_counterexample_eight`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2605_13645

section SmallEvenClassification

private lemma exp_neg_I_add_exp_I_small (θ : ℝ) :
    Complex.exp (-Complex.I * (θ : ℂ)) + Complex.exp (Complex.I * (θ : ℂ)) =
      (2 * Real.cos θ : ℂ) := by
  have h := Complex.two_cos θ
  rw [show ((θ : ℂ) * Complex.I : ℂ) = Complex.I * (θ : ℂ) by ring,
    show -(θ : ℂ) * Complex.I = -Complex.I * (θ : ℂ) by ring] at h
  push_cast
  linear_combination -h

private lemma exp_neg_I_sub_exp_I_small (θ : ℝ) :
    Complex.exp (-Complex.I * (θ : ℂ)) - Complex.exp (Complex.I * (θ : ℂ)) =
      -Complex.I * (2 * Complex.sin (θ : ℂ)) := by
  have h := Complex.two_sin θ
  rw [show ((θ : ℂ) * Complex.I : ℂ) = Complex.I * (θ : ℂ) by ring,
    show -(θ : ℂ) * Complex.I = -Complex.I * (θ : ℂ) by ring] at h
  calc
    Complex.exp (-Complex.I * (θ : ℂ)) - Complex.exp (Complex.I * (θ : ℂ))
        = -Complex.I * ((Complex.exp (-Complex.I * (θ : ℂ)) -
            Complex.exp (Complex.I * (θ : ℂ))) * Complex.I) := by
          linear_combination (Complex.exp (-Complex.I * (θ : ℂ)) -
            Complex.exp (Complex.I * (θ : ℂ))) * Complex.I_sq
    _ = -Complex.I * (2 * Complex.sin (θ : ℂ)) := by rw [← h]

private lemma eig_eight_zero : eigenvalue 8 (0 : ZMod 8) = 4 := by
  have hdiv : 8 / Nat.gcd (0 : ZMod 8).val 8 = 1 := by decide
  have htot : (8 : ℕ).totient / (1 : ℕ).totient = 4 := by decide
  rw [eigenvalue_eq_holder, hdiv, htot, ArithmeticFunction.moebius_apply_one]
  norm_num

private lemma eig_eight_four : eigenvalue 8 (4 : ZMod 8) = -4 := by
  have hdiv : 8 / Nat.gcd (4 : ZMod 8).val 8 = 2 := by decide
  have htot : (8 : ℕ).totient / (2 : ℕ).totient = 4 := by decide
  rw [eigenvalue_eq_holder, hdiv, htot, ArithmeticFunction.moebius_apply_prime Nat.prime_two]
  norm_num

private lemma eig_eight_nsf {κ : ZMod 8} {d : ℕ} (hd : 8 / Nat.gcd κ.val 8 = d)
    (hnsf : ¬ Squarefree d) : eigenvalue 8 κ = 0 := by
  rw [eigenvalue_eq_holder, hd, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsf, zero_mul]

/-- Exact diagonal and antipodal evolution entries for `n = 8`:
`U_A(t)_{0, 0} = (cos(4 t) + 3) / 4` and `U_A(t)_{4, 0} = (cos(4 t) - 1) / 4`. -/
theorem hamiltonianEvolution_eight_entries (t : ℝ) :
    hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph 8).adjMatrix ℂ) t 0 0 =
      (((Real.cos (4 * t) + 3) / 4 : ℝ) : ℂ) ∧
    hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph 8).adjMatrix ℂ) t 4 0 =
      (((Real.cos (4 * t) - 1) / 4 : ℝ) : ℂ) := by
  have huniv8 : (Finset.univ : Finset (ZMod 8)) = {0, 1, 2, 3, 4, 5, 6, 7} := by decide
  have hnsf8 : ¬ Squarefree 8 := by decide
  have hnsf4 : ¬ Squarefree 4 := by decide
  have he0 : eigenvalue 8 0 = 4 := eig_eight_zero
  have he1 : eigenvalue 8 1 = 0 := eig_eight_nsf (by decide) hnsf8
  have he2 : eigenvalue 8 2 = 0 := eig_eight_nsf (by decide) hnsf4
  have he3 : eigenvalue 8 3 = 0 := eig_eight_nsf (by decide) hnsf8
  have he4 : eigenvalue 8 4 = -4 := eig_eight_four
  have he5 : eigenvalue 8 5 = 0 := eig_eight_nsf (by decide) hnsf8
  have he6 : eigenvalue 8 6 = 0 := eig_eight_nsf (by decide) hnsf4
  have he7 : eigenvalue 8 7 = 0 := eig_eight_nsf (by decide) hnsf8
  have hcos4 :
      Complex.exp (-Complex.I * (t : ℂ) * 4) + Complex.exp (Complex.I * (t : ℂ) * 4) =
        2 * Complex.cos (4 * (t : ℂ)) := by
    have h := Complex.two_cos (4 * (t : ℂ))
    rw [show (4 * (t : ℂ)) * Complex.I = Complex.I * (t : ℂ) * 4 by ring,
      show -(4 * (t : ℂ)) * Complex.I = -Complex.I * (t : ℂ) * 4 by ring] at h
    linear_combination -h
  have hneg4 : -(-Complex.I * (t : ℂ) * 4) = Complex.I * (t : ℂ) * 4 := by ring
  constructor
  · rw [hamiltonianEvolution_adjMatrix_unitaryCayleyGraph_apply (by decide), huniv8]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    simp only [sub_zero, he0, he1, he2, he3, he4, he5, he6, he7, Int.cast_ofNat, Int.cast_neg,
      Int.cast_zero, mul_zero, Complex.exp_zero, AddChar.map_zero_eq_one, mul_one, mul_neg]
    rw [hneg4]
    push_cast
    linear_combination (1 / 8 : ℂ) * hcos4
  · have hω4 : ZMod.stdAddChar (4 : ZMod 8) = -1 := by
      rw [show (4 : ZMod 8) = ((4 : ℤ) : ZMod 8) by decide, ZMod.stdAddChar_coe,
        show (2 * Real.pi * Complex.I * ((4 : ℤ) : ℂ) / ((8 : ℕ) : ℂ)) =
          Real.pi * Complex.I by push_cast; ring,
        Complex.exp_pi_mul_I]
    have hm1 : (1 * 4 : ZMod 8) = 4 := by decide
    have hm2 : (2 * 4 : ZMod 8) = 0 := by decide
    have hm3 : (3 * 4 : ZMod 8) = 4 := by decide
    have hm4 : (4 * 4 : ZMod 8) = 0 := by decide
    have hm5 : (5 * 4 : ZMod 8) = 4 := by decide
    have hm6 : (6 * 4 : ZMod 8) = 0 := by decide
    have hm7 : (7 * 4 : ZMod 8) = 4 := by decide
    rw [hamiltonianEvolution_adjMatrix_unitaryCayleyGraph_apply (by decide), huniv8]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    simp only [sub_zero, zero_mul, hm1, hm2, hm3, hm4, hm5, hm6, hm7, he0, he1, he2, he3, he4, he5,
      he6, he7, Int.cast_ofNat, Int.cast_neg, Int.cast_zero, mul_zero, Complex.exp_zero,
      AddChar.map_zero_eq_one, mul_one, hω4, mul_neg]
    rw [hneg4]
    push_cast
    linear_combination (1 / 8 : ℂ) * hcos4

/-- For `n = 8`, no QFR occurs between any antipodal pair `(u, u + 4)` at any time `t`. -/
theorem not_hasFractionalRevivalAt_eight (u : ZMod 8) (t : ℝ) :
    ¬ HasFractionalRevivalAt ((SimpleGraph.unitaryCayleyGraph 8).adjMatrix ℂ) u (u + 4) t := by
  let G := SimpleGraph.unitaryCayleyGraph 8
  rw [hasFractionalRevivalAt_iff_of_isHermitian (G.isHermitian_adjMatrix ℂ)]
  rintro ⟨_, _, hnorm, hβ⟩
  have hdiag : hamiltonianEvolution (G.adjMatrix ℂ) t u u =
      hamiltonianEvolution (G.adjMatrix ℂ) t 0 0 := by
    have ht := hamiltonianEvolution_adjMatrix_unitaryCayleyGraph_translate (by decide) t 0 0 u
    simpa [G] using ht
  have hant : hamiltonianEvolution (G.adjMatrix ℂ) t (u + 4) u =
      hamiltonianEvolution (G.adjMatrix ℂ) t 4 0 := by
    have ht := hamiltonianEvolution_adjMatrix_unitaryCayleyGraph_translate (by decide) t 4 0 u
    simpa [G, add_comm] using ht
  obtain ⟨h00, h40⟩ := hamiltonianEvolution_eight_entries t
  rw [hdiag, h00, hant, h40] at hnorm
  rw [hant, h40] at hβ
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at hnorm
  have hpoly : (Real.cos (4 * t) - 1) * (Real.cos (4 * t) + 3) = 0 := by linarith
  have hge : -1 ≤ Real.cos (4 * t) := Real.neg_one_le_cos _
  have hpos : Real.cos (4 * t) + 3 ≠ 0 := by linarith
  have hcos1 : Real.cos (4 * t) = 1 := by
    rcases mul_eq_zero.mp hpoly with h | h
    · linarith
    · exact absurd h hpos
  apply hβ
  rw [hcos1]
  norm_num

/-- Counterexample at `n = 8` (`t = 0`) witnessing the omitted constant term `-1 / 4` in the
proof of `\label{Thm6classification}` Case `n = 8`: the true off-diagonal entry is
`U_A(0)_{4, 0} = (cos(0) - 1) / 4 = 0 ≠ 1 / 4 = cos(0) / 4`. -/
theorem erratum_Thm6classification_counterexample_eight :
    hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph 8).adjMatrix ℂ) 0 4 0 = 0 ∧
    hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph 8).adjMatrix ℂ) 0 4 0 ≠
      ((Real.cos (4 * 0) / 4 : ℝ) : ℂ) := by
  have h40 := (hamiltonianEvolution_eight_entries 0).2
  simp only [mul_zero, Real.cos_zero] at h40 ⊢
  rw [h40]
  norm_num

private lemma eig_twelve_zero : eigenvalue 12 (0 : ZMod 12) = 4 := by
  have hdiv : 12 / Nat.gcd (0 : ZMod 12).val 12 = 1 := by decide
  have htot : (12 : ℕ).totient / (1 : ℕ).totient = 4 := by decide
  rw [eigenvalue_eq_holder, hdiv, htot, ArithmeticFunction.moebius_apply_one]
  norm_num

private lemma eig_twelve_six : eigenvalue 12 (6 : ZMod 12) = -4 := by
  have hdiv : 12 / Nat.gcd (6 : ZMod 12).val 12 = 2 := by decide
  have htot : (12 : ℕ).totient / (2 : ℕ).totient = 4 := by decide
  rw [eigenvalue_eq_holder, hdiv, htot, ArithmeticFunction.moebius_apply_prime Nat.prime_two]
  norm_num

private lemma eig_twelve_two_iff {κ : ZMod 12} (hdiv : 12 / Nat.gcd κ.val 12 = 6) :
    eigenvalue 12 κ = 2 := by
  have htot : (12 : ℕ).totient / (6 : ℕ).totient = 2 := by decide
  have hmu6 : ArithmeticFunction.moebius 6 = 1 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide),
      ArithmeticFunction.moebius_apply_prime Nat.prime_two,
      ArithmeticFunction.moebius_apply_prime Nat.prime_three]
    norm_num
  rw [eigenvalue_eq_holder, hdiv, htot, hmu6]
  norm_num

private lemma eig_twelve_neg_two_iff {κ : ZMod 12} (hdiv : 12 / Nat.gcd κ.val 12 = 3) :
    eigenvalue 12 κ = -2 := by
  have htot : (12 : ℕ).totient / (3 : ℕ).totient = 2 := by decide
  rw [eigenvalue_eq_holder, hdiv, htot, ArithmeticFunction.moebius_apply_prime Nat.prime_three]
  norm_num

private lemma eig_twelve_nsf {κ : ZMod 12} {d : ℕ} (hd : 12 / Nat.gcd κ.val 12 = d)
    (hnsf : ¬ Squarefree d) : eigenvalue 12 κ = 0 := by
  rw [eigenvalue_eq_holder, hd, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsf, zero_mul]

/-- Exact diagonal and antipodal evolution entries for `n = 12`:
`U_A(t)_{0, 0} = (cos(4 t) + 2 cos(2 t) + 3) / 6` and
`U_A(t)_{6, 0} = (cos(4 t) + 2 cos(2 t) - 3) / 6`. -/
theorem hamiltonianEvolution_twelve_entries (t : ℝ) :
    hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph 12).adjMatrix ℂ) t 0 0 =
      (((Real.cos (4 * t) + 2 * Real.cos (2 * t) + 3) / 6 : ℝ) : ℂ) ∧
    hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph 12).adjMatrix ℂ) t 6 0 =
      (((Real.cos (4 * t) + 2 * Real.cos (2 * t) - 3) / 6 : ℝ) : ℂ) := by
  have huniv12 : (Finset.univ : Finset (ZMod 12)) =
      {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11} := by decide
  have hnsf12 : ¬ Squarefree 12 := by decide
  have hnsf4 : ¬ Squarefree 4 := by decide
  have he0 : eigenvalue 12 0 = 4 := eig_twelve_zero
  have he1 : eigenvalue 12 1 = 0 := eig_twelve_nsf (by decide) hnsf12
  have he2 : eigenvalue 12 2 = 2 := eig_twelve_two_iff (by decide)
  have he3 : eigenvalue 12 3 = 0 := eig_twelve_nsf (by decide) hnsf4
  have he4 : eigenvalue 12 4 = -2 := eig_twelve_neg_two_iff (by decide)
  have he5 : eigenvalue 12 5 = 0 := eig_twelve_nsf (by decide) hnsf12
  have he6 : eigenvalue 12 6 = -4 := eig_twelve_six
  have he7 : eigenvalue 12 7 = 0 := eig_twelve_nsf (by decide) hnsf12
  have he8 : eigenvalue 12 8 = -2 := eig_twelve_neg_two_iff (by decide)
  have he9 : eigenvalue 12 9 = 0 := eig_twelve_nsf (by decide) hnsf4
  have he10 : eigenvalue 12 10 = 2 := eig_twelve_two_iff (by decide)
  have he11 : eigenvalue 12 11 = 0 := eig_twelve_nsf (by decide) hnsf12
  have hcos4 :
      Complex.exp (-Complex.I * (t : ℂ) * 4) + Complex.exp (Complex.I * (t : ℂ) * 4) =
        2 * Complex.cos (4 * (t : ℂ)) := by
    have h := Complex.two_cos (4 * (t : ℂ))
    rw [show (4 * (t : ℂ)) * Complex.I = Complex.I * (t : ℂ) * 4 by ring,
      show -(4 * (t : ℂ)) * Complex.I = -Complex.I * (t : ℂ) * 4 by ring] at h
    linear_combination -h
  have hcos2 :
      Complex.exp (-Complex.I * (t : ℂ) * 2) + Complex.exp (Complex.I * (t : ℂ) * 2) =
        2 * Complex.cos (2 * (t : ℂ)) := by
    have h := Complex.two_cos (2 * (t : ℂ))
    rw [show (2 * (t : ℂ)) * Complex.I = Complex.I * (t : ℂ) * 2 by ring,
      show -(2 * (t : ℂ)) * Complex.I = -Complex.I * (t : ℂ) * 2 by ring] at h
    linear_combination -h
  have hneg4 : -(-Complex.I * (t : ℂ) * 4) = Complex.I * (t : ℂ) * 4 := by ring
  have hneg2 : -(-Complex.I * (t : ℂ) * 2) = Complex.I * (t : ℂ) * 2 := by ring
  constructor
  · rw [hamiltonianEvolution_adjMatrix_unitaryCayleyGraph_apply (by decide), huniv12]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    simp only [sub_zero, he0, he1, he2, he3, he4, he5, he6, he7, he8, he9, he10, he11,
      Int.cast_ofNat, Int.cast_neg, Int.cast_zero, mul_zero, Complex.exp_zero,
      AddChar.map_zero_eq_one, mul_one, mul_neg]
    rw [hneg4, hneg2]
    push_cast
    linear_combination (1 / 12 : ℂ) * hcos4 + (1 / 6 : ℂ) * hcos2
  · have hω6 : ZMod.stdAddChar (6 : ZMod 12) = -1 := by
      rw [show (6 : ZMod 12) = ((6 : ℤ) : ZMod 12) by decide, ZMod.stdAddChar_coe,
        show (2 * Real.pi * Complex.I * ((6 : ℤ) : ℂ) / ((12 : ℕ) : ℂ)) =
          Real.pi * Complex.I by push_cast; ring,
        Complex.exp_pi_mul_I]
    have hm1 : (1 * 6 : ZMod 12) = 6 := by decide
    have hm2 : (2 * 6 : ZMod 12) = 0 := by decide
    have hm3 : (3 * 6 : ZMod 12) = 6 := by decide
    have hm4 : (4 * 6 : ZMod 12) = 0 := by decide
    have hm5 : (5 * 6 : ZMod 12) = 6 := by decide
    have hm6 : (6 * 6 : ZMod 12) = 0 := by decide
    have hm7 : (7 * 6 : ZMod 12) = 6 := by decide
    have hm8 : (8 * 6 : ZMod 12) = 0 := by decide
    have hm9 : (9 * 6 : ZMod 12) = 6 := by decide
    have hm10 : (10 * 6 : ZMod 12) = 0 := by decide
    have hm11 : (11 * 6 : ZMod 12) = 6 := by decide
    rw [hamiltonianEvolution_adjMatrix_unitaryCayleyGraph_apply (by decide), huniv12]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    simp only [sub_zero, zero_mul, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10, hm11,
      he0, he1, he2, he3, he4, he5, he6, he7, he8, he9, he10, he11,
      Int.cast_ofNat, Int.cast_neg, Int.cast_zero, mul_zero, Complex.exp_zero,
      AddChar.map_zero_eq_one, mul_one, hω6, mul_neg]
    rw [hneg4, hneg2]
    push_cast
    linear_combination (1 / 12 : ℂ) * hcos4 + (1 / 6 : ℂ) * hcos2

/-- For `n = 12`, no QFR occurs between any antipodal pair `(u, u + 6)` at any time `t`. -/
theorem not_hasFractionalRevivalAt_twelve (u : ZMod 12) (t : ℝ) :
    ¬ HasFractionalRevivalAt ((SimpleGraph.unitaryCayleyGraph 12).adjMatrix ℂ) u (u + 6) t := by
  let G := SimpleGraph.unitaryCayleyGraph 12
  rw [hasFractionalRevivalAt_iff_of_isHermitian (G.isHermitian_adjMatrix ℂ)]
  rintro ⟨_, _, hnorm, hβ⟩
  have hdiag : hamiltonianEvolution (G.adjMatrix ℂ) t u u =
      hamiltonianEvolution (G.adjMatrix ℂ) t 0 0 := by
    have ht := hamiltonianEvolution_adjMatrix_unitaryCayleyGraph_translate (by decide) t 0 0 u
    simpa [G] using ht
  have hant : hamiltonianEvolution (G.adjMatrix ℂ) t (u + 6) u =
      hamiltonianEvolution (G.adjMatrix ℂ) t 6 0 := by
    have ht := hamiltonianEvolution_adjMatrix_unitaryCayleyGraph_translate (by decide) t 6 0 u
    simpa [G, add_comm] using ht
  obtain ⟨h00, h60⟩ := hamiltonianEvolution_twelve_entries t
  rw [hdiag, h00, hant, h60] at hnorm
  rw [hant, h60] at hβ
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at hnorm
  set x : ℝ := Real.cos (4 * t) + 2 * Real.cos (2 * t)
  have hpoly : (x - 3) * (x + 3) = 0 := by linarith
  have hcos4 : Real.cos (4 * t) = 2 * Real.cos (2 * t) ^ 2 - 1 := by
    rw [show (4 * t : ℝ) = 2 * (2 * t) by ring, Real.cos_two_mul]
  have hx_pos : 0 < x + 3 := by
    have hsq1 : 0 ≤ (Real.cos (2 * t) + 1) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ Real.cos (2 * t) ^ 2 := sq_nonneg _
    dsimp only [x]
    rw [hcos4]
    linarith
  have hx3 : x = 3 := by
    rcases mul_eq_zero.mp hpoly with h | h
    · linarith
    · linarith
  apply hβ
  rw [hx3]
  norm_num

/-- Complete QFR classification for small even `n ≤ 12`:
1. `n = 2`: PST between `(0, 1)` at `t = π / 2` with `α = 0`, `β = -i`.
2. `n = 4`: PST between `(0, 2)` at `t = π / 2` with `α = 0`, `β = -1`.
3. `n = 6`: proper QFR between `(0, 3)` at `t^* = 2π / 3` with `α = -1 / 2`, `β = i √3 / 2`.
4. `n = 8`: no QFR between any antipodal pair `(u, u + 4)` at any time.
5. `n = 10`: proper QFR between `(0, 5)` at `t^* = 2π / 5` with `α = (√5 - 1) / 4`,
   `β = i √(10 + 2 √5) / 4`.
6. `n = 12`: no QFR between any antipodal pair `(u, u + 6)` at any time. -/
theorem classification_even_le_twelve :
    ((SimpleGraph.unitaryCayleyGraph 2).HasPerfectStateTransferAt 0 1 (Real.pi / 2) ∧
      HasFractionalRevivalAt ((SimpleGraph.unitaryCayleyGraph 2).adjMatrix ℂ) 0 1 (Real.pi / 2) ∧
      hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph 2).adjMatrix ℂ) (Real.pi / 2) 0 0 =
        0 ∧
      hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph 2).adjMatrix ℂ) (Real.pi / 2) 1 0 =
        -Complex.I) ∧
    ((SimpleGraph.unitaryCayleyGraph 4).HasPerfectStateTransferAt 0 2 (Real.pi / 2) ∧
      HasFractionalRevivalAt ((SimpleGraph.unitaryCayleyGraph 4).adjMatrix ℂ) 0 2 (Real.pi / 2) ∧
      hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph 4).adjMatrix ℂ) (Real.pi / 2) 0 0 =
        0 ∧
      hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph 4).adjMatrix ℂ) (Real.pi / 2) 2 0 =
        -1) ∧
    (HasProperFractionalRevivalAt ((SimpleGraph.unitaryCayleyGraph 6).adjMatrix ℂ)
        0 3 (2 * Real.pi / 3) ∧
      hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph 6).adjMatrix ℂ)
        (2 * Real.pi / 3) 0 0 = (-1 / 2 : ℂ) ∧
      hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph 6).adjMatrix ℂ)
        (2 * Real.pi / 3) 3 0 = Complex.I * ((Real.sqrt 3 / 2 : ℝ) : ℂ)) ∧
    (∀ u : ZMod 8, ∀ t : ℝ,
      ¬ HasFractionalRevivalAt ((SimpleGraph.unitaryCayleyGraph 8).adjMatrix ℂ) u (u + 4) t) ∧
    (HasProperFractionalRevivalAt ((SimpleGraph.unitaryCayleyGraph 10).adjMatrix ℂ)
        0 5 (2 * Real.pi / 5) ∧
      hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph 10).adjMatrix ℂ)
        (2 * Real.pi / 5) 0 0 = (((Real.sqrt 5 - 1) / 4 : ℝ) : ℂ) ∧
      hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph 10).adjMatrix ℂ)
        (2 * Real.pi / 5) 5 0 =
        Complex.I * ((Real.sqrt (10 + 2 * Real.sqrt 5) / 4 : ℝ) : ℂ)) ∧
    (∀ u : ZMod 12, ∀ t : ℝ,
      ¬ HasFractionalRevivalAt ((SimpleGraph.unitaryCayleyGraph 12).adjMatrix ℂ) u (u + 6) t) := by
  have huniv2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have he2_0 : eigenvalue 2 0 = 1 := by
    have hdiv : 2 / Nat.gcd (0 : ZMod 2).val 2 = 1 := by decide
    have htot : (2 : ℕ).totient / (1 : ℕ).totient = 1 := by decide
    rw [eigenvalue_eq_holder, hdiv, htot, ArithmeticFunction.moebius_apply_one]
    norm_num
  have he2_1 : eigenvalue 2 1 = -1 := by
    have hdiv : 2 / Nat.gcd (1 : ZMod 2).val 2 = 2 := by decide
    have htot : (2 : ℕ).totient / (2 : ℕ).totient = 1 := by decide
    rw [eigenvalue_eq_holder, hdiv, htot, ArithmeticFunction.moebius_apply_prime Nat.prime_two]
    norm_num
  have h2_00 : hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph 2).adjMatrix ℂ)
      (Real.pi / 2) 0 0 = 0 := by
    rw [hamiltonianEvolution_adjMatrix_unitaryCayleyGraph_apply (by decide), huniv2,
      Finset.sum_pair (by decide)]
    simp [he2_0, he2_1]
    have hsum := exp_neg_I_add_exp_I_small (Real.pi / 2)
    rw [Real.cos_pi_div_two] at hsum
    simpa using hsum
  have h2_10 : hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph 2).adjMatrix ℂ)
      (Real.pi / 2) 1 0 = -Complex.I := by
    rw [hamiltonianEvolution_adjMatrix_unitaryCayleyGraph_apply (by decide), huniv2,
      Finset.sum_pair (by decide)]
    have hω : ZMod.stdAddChar (1 : ZMod 2) = -1 := by
      rw [show (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) by decide, ZMod.stdAddChar_coe,
        show (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) / ((2 : ℕ) : ℂ)) =
          Real.pi * Complex.I by push_cast; ring,
        Complex.exp_pi_mul_I]
    have hsub := exp_neg_I_sub_exp_I_small (Real.pi / 2)
    rw [← Complex.ofReal_sin, Real.sin_pi_div_two] at hsub
    simp only [Nat.cast_ofNat, one_div, sub_zero, he2_0, Int.cast_one, mul_one,
      AddChar.map_zero_eq_one, he2_1, Int.cast_neg, hω, mul_neg, neg_mul, neg_neg,
      Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one] at hsub ⊢
    linear_combination (1 / 2 : ℂ) * hsub
  have h2_qfr : HasFractionalRevivalAt ((SimpleGraph.unitaryCayleyGraph 2).adjMatrix ℂ)
      0 1 (Real.pi / 2) := by
    rw [hasFractionalRevivalAt_iff_of_isHermitian
      ((SimpleGraph.unitaryCayleyGraph 2).isHermitian_adjMatrix ℂ)]
    refine ⟨by decide, by positivity, ?_, by rw [h2_10]; simp⟩
    rw [h2_00, h2_10]
    simp
  have h2_pst : (SimpleGraph.unitaryCayleyGraph 2).HasPerfectStateTransferAt 0 1 (Real.pi / 2) :=
    (hasFractionalRevivalAt_iff_hasPerfectStateTransferAt_of_diag_eq_zero _ 0 1 (Real.pi / 2)).mp
      ⟨h2_qfr, h2_00⟩
  have huniv4 : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  have hnsf4 : ¬ Squarefree 4 := by decide
  have he4_0 : eigenvalue 4 0 = 2 := by
    have hdiv : 4 / Nat.gcd (0 : ZMod 4).val 4 = 1 := by decide
    have htot : (4 : ℕ).totient / (1 : ℕ).totient = 2 := by decide
    rw [eigenvalue_eq_holder, hdiv, htot, ArithmeticFunction.moebius_apply_one]
    norm_num
  have he4_1 : eigenvalue 4 1 = 0 := by
    have hdiv : 4 / Nat.gcd (1 : ZMod 4).val 4 = 4 := by decide
    rw [eigenvalue_eq_holder, hdiv, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsf4,
      zero_mul]
  have he4_2 : eigenvalue 4 2 = -2 := by
    have hdiv : 4 / Nat.gcd (2 : ZMod 4).val 4 = 2 := by decide
    have htot : (4 : ℕ).totient / (2 : ℕ).totient = 2 := by decide
    rw [eigenvalue_eq_holder, hdiv, htot, ArithmeticFunction.moebius_apply_prime Nat.prime_two]
    norm_num
  have he4_3 : eigenvalue 4 3 = 0 := by
    have hdiv : 4 / Nat.gcd (3 : ZMod 4).val 4 = 4 := by decide
    rw [eigenvalue_eq_holder, hdiv, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsf4,
      zero_mul]
  have hexp_neg : Complex.exp (-(Complex.I * (Real.pi / 2 : ℂ) * 2)) = -1 := by
    rw [show -(Complex.I * (Real.pi / 2 : ℂ) * 2) = -(Real.pi * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have hexp_pos : Complex.exp (Complex.I * (Real.pi / 2 : ℂ) * 2) = -1 := by
    rw [show Complex.I * (Real.pi / 2 : ℂ) * 2 = Real.pi * Complex.I by ring,
      Complex.exp_pi_mul_I]
  have h4_00 : hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph 4).adjMatrix ℂ)
      (Real.pi / 2) 0 0 = 0 := by
    rw [hamiltonianEvolution_adjMatrix_unitaryCayleyGraph_apply (by decide), huniv4,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp [he4_0, he4_1, he4_2, he4_3, hexp_neg, hexp_pos]
  have h4_20 : hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph 4).adjMatrix ℂ)
      (Real.pi / 2) 2 0 = -1 := by
    rw [hamiltonianEvolution_adjMatrix_unitaryCayleyGraph_apply (by decide), huniv4,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    have h22 : (2 * 2 : ZMod 4) = 0 := by decide
    have h32 : (3 * 2 : ZMod 4) = 2 := by decide
    have hω2 : ZMod.stdAddChar (2 : ZMod 4) = -1 := by
      rw [show (2 : ZMod 4) = ((2 : ℤ) : ZMod 4) by decide, ZMod.stdAddChar_coe,
        show (2 * Real.pi * Complex.I * ((2 : ℤ) : ℂ) / ((4 : ℕ) : ℂ)) =
          Real.pi * Complex.I by push_cast; ring,
        Complex.exp_pi_mul_I]
    simp [he4_0, he4_1, he4_2, he4_3, hexp_neg, hexp_pos, h22, h32, hω2]
    norm_num
  have h4_qfr : HasFractionalRevivalAt ((SimpleGraph.unitaryCayleyGraph 4).adjMatrix ℂ)
      0 2 (Real.pi / 2) := by
    rw [hasFractionalRevivalAt_iff_of_isHermitian
      ((SimpleGraph.unitaryCayleyGraph 4).isHermitian_adjMatrix ℂ)]
    refine ⟨by decide, by positivity, ?_, by rw [h4_20]; simp⟩
    rw [h4_00, h4_20]
    simp
  have h4_pst : (SimpleGraph.unitaryCayleyGraph 4).HasPerfectStateTransferAt 0 2 (Real.pi / 2) :=
    (hasFractionalRevivalAt_iff_hasPerfectStateTransferAt_of_diag_eq_zero _ 0 2 (Real.pi / 2)).mp
      ⟨h4_qfr, h4_00⟩
  obtain ⟨h6_qfr, h6_00, h6_30, _, _⟩ := revival_example_six
  have h6_prop : HasProperFractionalRevivalAt ((SimpleGraph.unitaryCayleyGraph 6).adjMatrix ℂ)
      0 3 (2 * Real.pi / 3) :=
    (hasProperFractionalRevivalAt_iff_and_diag_ne_zero
      ((SimpleGraph.unitaryCayleyGraph 6).isHermitian_adjMatrix ℂ) 0 3 (2 * Real.pi / 3)).mpr
      ⟨h6_qfr, by rw [h6_00]; norm_num⟩
  obtain ⟨h10_qfr, h10_00, h10_50⟩ := revival_example_ten
  have h10_prop : HasProperFractionalRevivalAt ((SimpleGraph.unitaryCayleyGraph 10).adjMatrix ℂ)
      0 5 (2 * Real.pi / 5) :=
    (hasProperFractionalRevivalAt_iff_and_diag_ne_zero
      ((SimpleGraph.unitaryCayleyGraph 10).isHermitian_adjMatrix ℂ) 0 5 (2 * Real.pi / 5)).mpr
      ⟨h10_qfr, by
        rw [h10_00]
        intro h
        have hR : (Real.sqrt 5 - 1) / 4 = 0 := Complex.ofReal_inj.mp h
        have hsq : Real.sqrt 5 ^ 2 = 1 ^ 2 := by nlinarith
        rw [Real.sq_sqrt (by norm_num)] at hsq
        norm_num at hsq⟩
  exact ⟨⟨h2_pst, h2_qfr, h2_00, h2_10⟩, ⟨h4_pst, h4_qfr, h4_00, h4_20⟩,
    ⟨h6_prop, h6_00, h6_30⟩, not_hasFractionalRevivalAt_eight,
    ⟨h10_prop, h10_00, h10_50⟩, not_hasFractionalRevivalAt_twelve⟩

end SmallEvenClassification

end Papers.arxiv_2605_13645
