module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunal Marwaha, "The QAOA on the ring of
   disagrees", arXiv:2606.29562, https://arxiv.org/abs/2606.29562. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29562.JordanWigner

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Free-Fermion Fourier Transform and Pair-Pseudospin Algebra

This module develops the discrete Fourier transform of Jordan-Wigner fermionic operators and the
abstract two-mode pseudospin algebra used in `FreeFermion.lean` (`main.tex` §2, §5.2, Appendix A):

- `sum_exp_nat_mul_eq_zero`: roots-of-unity orthogonality.
- `ftA`, `ftADag`: Fourier-mode fermionic operators satisfying canonical anticommutation relations.
- `mixerHamiltonian_eq_ft`, `fermionHop_eq_ft`: Fourier-mode expansions of the mixer and hopping
  Hamiltonians.
- `pairX`, `pairZ`: two-mode fermionic pseudospin operators and their Pauli-algebra identities.
-/

public section

namespace Papers.arxiv_2606_29562

open Complex Finset Function Matrix
open scoped BigOperators ComplexConjugate InnerProductSpace

/-! ### 1. Discrete roots-of-unity orthogonality -/

/-- Geometric sum of roots of unity vanishes whenever `N ∤ m`. -/
theorem sum_exp_nat_mul_eq_zero {N : ℕ} (hN : 1 ≤ N) {m : ℤ} (hndvd : ¬ ((N : ℤ) ∣ m)) :
    ∑ j : Fin N, Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) / (N : ℝ) * (j.val : ℝ) : ℝ) :
      ℂ)) = 0 := by
  let ω : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) / (N : ℝ) : ℝ) : ℂ))
  have hω_pow : ∀ j : ℕ,
      Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) / (N : ℝ) * (j : ℝ) : ℝ) : ℂ)) =
        ω ^ j := by
    intro j
    dsimp only [ω]
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hωN : ω ^ N = 1 := by
    dsimp only [ω]
    rw [← Complex.exp_nat_mul]
    have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    have harg : (N : ℂ) * (Complex.I * ((2 * Real.pi * (m : ℝ) / (N : ℝ) : ℝ) : ℂ)) =
        (m : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; field_simp [hN0]
    rw [harg]
    exact Complex.exp_int_mul_two_pi_mul_I m
  have hωne : ω ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨k, hk⟩ := h1
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    have hm : (m : ℂ) = (k : ℂ) * (N : ℂ) := by
      push_cast at hk
      have h2 : (2 * (Real.pi : ℂ) * Complex.I) * ((m : ℂ) / (N : ℂ)) =
          (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ) := by
        linear_combination hk
      have hfac : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero (by norm_num) hpi) hI
      have hdiv : (m : ℂ) / (N : ℂ) = (k : ℂ) := mul_left_cancel₀ hfac h2
      exact (div_eq_iff hN0).mp hdiv
    have hmint : m = k * (N : ℤ) := by exact_mod_cast hm
    exact hndvd ⟨k, by rw [hmint, mul_comm]⟩
  have hsum : ∑ j : Fin N, ω ^ j.val = ∑ j ∈ Finset.range N, ω ^ j := by
    exact Fin.sum_univ_eq_sum_range (fun j ↦ ω ^ j) N
  have hmul : (ω - 1) * ∑ j ∈ Finset.range N, ω ^ j = 0 := by
    rw [mul_comm, geom_sum_mul, hωN, sub_self]
  have hzero : ∑ j ∈ Finset.range N, ω ^ j = 0 :=
    (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hωne)
  simp_rw [hω_pow]
  rw [hsum, hzero]

/-! ### 2. Generic Fourier-mode fermionic operators and CARs -/

/-- Fourier-mode annihilation operator $c_m = \frac{1}{\sqrt{n}} \sum_u e^{i \phi_m u} a_u$. -/
noncomputable def ftA {n : ℕ} (φ : Fin n → ℝ) (m : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ((Real.sqrt (n : ℝ) : ℂ)⁻¹) •
    ∑ u : Fin n, Complex.exp (Complex.I * ((φ m * (u.val : ℝ) : ℝ) : ℂ)) • jwA u

/-- Fourier-mode creation operator $c_m^\dagger = \frac{1}{\sqrt{n}} \sum_u e^{-i \phi_m u}
a_u^\dagger$. -/
noncomputable def ftADag {n : ℕ} (φ : Fin n → ℝ) (m : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ((Real.sqrt (n : ℝ) : ℂ)⁻¹) •
    ∑ u : Fin n, Complex.exp (-Complex.I * ((φ m * (u.val : ℝ) : ℝ) : ℂ)) • jwADag u

theorem ftA_conjTranspose {n : ℕ} (φ : Fin n → ℝ) (m : Fin n) :
    (ftA φ m)ᴴ = ftADag φ m := by
  rw [ftA, ftADag, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  congr 1
  · simp [star_inv₀]
  · apply Finset.sum_congr rfl
    intro u _
    rw [Matrix.conjTranspose_smul, jwA_conjTranspose]
    congr 1
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp [map_mul]

theorem ftA_anticomm {n : ℕ} (φ : Fin n → ℝ) (r s : Fin n) :
    ftA φ r * ftA φ s + ftA φ s * ftA φ r = 0 := by
  rw [ftA, ftA, smul_mul_smul_comm, smul_mul_smul_comm, ← smul_add]
  suffices h :
      (∑ u : Fin n, Complex.exp (Complex.I * ((φ r * (u.val : ℝ) : ℝ) : ℂ)) • jwA u) *
        (∑ v : Fin n, Complex.exp (Complex.I * ((φ s * (v.val : ℝ) : ℝ) : ℂ)) • jwA v) +
      (∑ v : Fin n, Complex.exp (Complex.I * ((φ s * (v.val : ℝ) : ℝ) : ℂ)) • jwA v) *
        (∑ u : Fin n, Complex.exp (Complex.I * ((φ r * (u.val : ℝ) : ℝ) : ℂ)) • jwA u) = 0 by
    rw [h, smul_zero]
  simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
  conv_rhs => rw [← Finset.sum_const_zero (s := (Finset.univ : Finset (Fin n)))]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun v u ↦ (Complex.exp _ * Complex.exp _) • (jwA v * jwA u))]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro v _
  rw [mul_comm (Complex.exp (Complex.I * ((φ s * (u.val : ℝ) : ℝ) : ℂ))), ← smul_add,
    jwA_anticomm v u, smul_zero]

theorem ftADag_anticomm {n : ℕ} (φ : Fin n → ℝ) (r s : Fin n) :
    ftADag φ r * ftADag φ s + ftADag φ s * ftADag φ r = 0 := by
  have h := congr_arg Matrix.conjTranspose (ftA_anticomm φ s r)
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    ftA_conjTranspose, ftA_conjTranspose, Matrix.conjTranspose_zero] at h
  exact h

theorem ftA_ftADag_anticomm {n : ℕ} (hn : 1 ≤ n) (φ : Fin n → ℝ)
    (horth : ∀ r s : Fin n,
      ∑ u : Fin n, Complex.exp (Complex.I * (((φ r - φ s) * (u.val : ℝ) : ℝ) : ℂ)) =
        if r = s then (n : ℂ) else 0)
    (r s : Fin n) :
    ftA φ r * ftADag φ s + ftADag φ s * ftA φ r = if r = s then 1 else 0 := by
  rw [ftA, ftADag, smul_mul_smul_comm, smul_mul_smul_comm, ← smul_add]
  have hsq : ((Real.sqrt (n : ℝ) : ℂ)⁻¹) * ((Real.sqrt (n : ℝ) : ℂ)⁻¹) = (n : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_natCast]
  rw [hsq]
  have hsum :
      (∑ u : Fin n, Complex.exp (Complex.I * ((φ r * (u.val : ℝ) : ℝ) : ℂ)) • jwA u) *
        (∑ v : Fin n, Complex.exp (-Complex.I * ((φ s * (v.val : ℝ) : ℝ) : ℂ)) • jwADag v) +
      (∑ v : Fin n, Complex.exp (-Complex.I * ((φ s * (v.val : ℝ) : ℝ) : ℂ)) • jwADag v) *
        (∑ u : Fin n, Complex.exp (Complex.I * ((φ r * (u.val : ℝ) : ℝ) : ℂ)) • jwA u) =
      (∑ u : Fin n, Complex.exp (Complex.I * (((φ r - φ s) * (u.val : ℝ) : ℝ) : ℂ))) •
        (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun v u ↦ (Complex.exp _ * Complex.exp _) • (jwADag v * jwA u))]
    rw [← Finset.sum_add_distrib, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro u _
    rw [← Finset.sum_add_distrib]
    rw [Finset.sum_eq_single u]
    · rw [mul_comm (Complex.exp (-Complex.I * ((φ s * (u.val : ℝ) : ℝ) : ℂ))), ← smul_add,
        jwA_jwADag_anticomm u u, ite_eq_left_of_eq_true _ _ (eq_true rfl), ← Complex.exp_add]
      congr 2; push_cast; ring
    · intro v _ hvu
      rw [mul_comm (Complex.exp (-Complex.I * ((φ s * (v.val : ℝ) : ℝ) : ℂ))), ← smul_add,
        jwA_jwADag_anticomm u v, ite_eq_right_of_eq_false _ _ (eq_false hvu.symm), smul_zero]
    · intro h; exact (h (Finset.mem_univ u)).elim
  rw [hsum, horth r s]
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  split_ifs with hrs
  · rw [smul_smul, inv_mul_cancel₀ hn0, one_smul]
  · rw [zero_smul, smul_zero]

/-- `jwADag u` annihilates `plusState n`. -/
private lemma jwADag_plusState {n : ℕ} (u : Fin n) :
    (jwADag u).toEuclideanLin (plusState n) = 0 := by
  have hnorm0 : ‖(jwADag u).toEuclideanLin (plusState n)‖ ^ 2 = 0 := by
    have h1 : (‖(jwADag u).toEuclideanLin (plusState n)‖ ^ 2 : ℂ) =
        ⟪(jwADag u).toEuclideanLin (plusState n), (jwADag u).toEuclideanLin (plusState n)⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]; rfl
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      jwADag_conjTranspose, ← toEuclideanLin_mul_apply, jwA_mul_jwADag_self, map_smul, map_sub,
      LinearMap.smul_apply, LinearMap.sub_apply, toEuclideanLin_one_apply, sitePauliX_plusState,
      sub_self, smul_zero, inner_zero_right] at h1
    exact_mod_cast h1
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)

private lemma ftADag_plusState {n : ℕ} (φ : Fin n → ℝ) (m : Fin n) :
    (ftADag φ m).toEuclideanLin (plusState n) = 0 := by
  rw [ftADag, map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply]
  suffices h : ∑ u : Fin n,
      (Complex.exp (-Complex.I * ((φ m * (u.val : ℝ) : ℝ) : ℂ)) • jwADag u).toEuclideanLin
        (plusState n) = 0 by
    rw [h, smul_zero]
  apply Finset.sum_eq_zero
  intro u _
  rw [map_smul, LinearMap.smul_apply, jwADag_plusState u, smul_zero]

theorem ftADag_mul_ftA_plusState {n : ℕ} (hn : 1 ≤ n) (φ : Fin n → ℝ)
    (horth : ∀ r s : Fin n,
      ∑ u : Fin n, Complex.exp (Complex.I * (((φ r - φ s) * (u.val : ℝ) : ℝ) : ℂ)) =
        if r = s then (n : ℂ) else 0)
    (m : Fin n) :
    (ftADag φ m * ftA φ m).toEuclideanLin (plusState n) = plusState n := by
  have hcar := ftA_ftADag_anticomm hn φ horth m m
  rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hcar
  have hsub : ftADag φ m * ftA φ m = 1 - ftA φ m * ftADag φ m := eq_sub_of_add_eq' hcar
  rw [hsub, map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply, toEuclideanLin_mul_apply,
    ftADag_plusState, map_zero, sub_zero]

private lemma anticomm_jwA_negXProd_univ {n : ℕ} (u : Fin n) :
    jwA u * negXProd (Finset.univ : Finset (Fin n)) =
      -(negXProd (Finset.univ : Finset (Fin n)) * jwA u) := by
  rw [jwA_eq]
  have hanti := anticommute_siteOp_negXProd (Finset.mem_univ u) spinMinusMat_mul_pauliX
  have hcomm := (commute_negXProd (Finset.Iio u) Finset.univ).eq
  calc
    (siteOp u spinMinusMat * negXProd (Finset.Iio u)) * negXProd Finset.univ
      = siteOp u spinMinusMat * (negXProd (Finset.Iio u) * negXProd Finset.univ) := by
        rw [Matrix.mul_assoc]
    _ = siteOp u spinMinusMat * (negXProd Finset.univ * negXProd (Finset.Iio u)) := by
        rw [hcomm]
    _ = (siteOp u spinMinusMat * negXProd Finset.univ) * negXProd (Finset.Iio u) := by
        rw [Matrix.mul_assoc]
    _ = -(negXProd Finset.univ * (siteOp u spinMinusMat * negXProd (Finset.Iio u))) := by
        rw [hanti, neg_mul, Matrix.mul_assoc]

private lemma anticomm_jwADag_negXProd_univ {n : ℕ} (u : Fin n) :
    jwADag u * negXProd (Finset.univ : Finset (Fin n)) =
      -(negXProd (Finset.univ : Finset (Fin n)) * jwADag u) := by
  have h := congr_arg Matrix.conjTranspose (anticomm_jwA_negXProd_univ u)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_neg, Matrix.conjTranspose_mul,
    jwA_conjTranspose, (negXProd_isHermitian _).eq] at h
  have h2 := congr_arg Neg.neg h
  simpa using h2.symm

theorem anticomm_ftA_negXProd_univ {n : ℕ} (φ : Fin n → ℝ) (m : Fin n) :
    ftA φ m * negXProd (Finset.univ : Finset (Fin n)) =
      -(negXProd (Finset.univ : Finset (Fin n)) * ftA φ m) := by
  rw [ftA, Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum, ← smul_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  rw [Matrix.smul_mul, Matrix.mul_smul, anticomm_jwA_negXProd_univ u, smul_neg]

theorem anticomm_ftADag_negXProd_univ {n : ℕ} (φ : Fin n → ℝ) (m : Fin n) :
    ftADag φ m * negXProd (Finset.univ : Finset (Fin n)) =
      -(negXProd (Finset.univ : Finset (Fin n)) * ftADag φ m) := by
  rw [ftADag, Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum, ← smul_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  rw [Matrix.smul_mul, Matrix.mul_smul, anticomm_jwADag_negXProd_univ u, smul_neg]

private lemma jwA_eq_invFT {n : ℕ} (hn : 1 ≤ n) (φ : Fin n → ℝ)
    (horth_dual : ∀ u v : Fin n,
      ∑ m : Fin n, Complex.exp (Complex.I * ((φ m * ((v.val : ℝ) - (u.val : ℝ)) : ℝ) : ℂ)) =
        if u = v then (n : ℂ) else 0)
    (u : Fin n) :
    jwA u = ((Real.sqrt (n : ℝ) : ℂ)⁻¹) •
      ∑ m : Fin n, Complex.exp (-Complex.I * ((φ m * (u.val : ℝ) : ℝ) : ℂ)) • ftA φ m := by
  have hpull :
      ∑ m : Fin n, Complex.exp (-Complex.I * ((φ m * (u.val : ℝ) : ℝ) : ℂ)) • ftA φ m =
        ((Real.sqrt (n : ℝ) : ℂ)⁻¹) • ∑ m : Fin n,
          Complex.exp (-Complex.I * ((φ m * (u.val : ℝ) : ℝ) : ℂ)) •
            ∑ v : Fin n, Complex.exp (Complex.I * ((φ m * (v.val : ℝ) : ℝ) : ℂ)) • jwA v := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [ftA, smul_comm]
  rw [hpull, smul_smul]
  have hsq : ((Real.sqrt (n : ℝ) : ℂ)⁻¹) * ((Real.sqrt (n : ℝ) : ℂ)⁻¹) = (n : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_natCast]
  rw [hsq]
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hinner : ∀ v : Fin n,
      ∑ m : Fin n,
          ((n : ℂ)⁻¹ * (Complex.exp (-Complex.I * ((φ m * (u.val : ℝ) : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((φ m * (v.val : ℝ) : ℝ) : ℂ)))) • jwA v =
        ((n : ℂ)⁻¹ * (if u = v then (n : ℂ) else 0)) • jwA v := by
    intro v
    rw [← Finset.sum_smul, ← Finset.mul_sum, ← horth_dual u v]
    congr 2
    apply Finset.sum_congr rfl
    intro m _
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  simp_rw [hinner]
  rw [Finset.sum_eq_single u]
  · have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), inv_mul_cancel₀ hn0, one_smul]
  · intro v _ hvu
    rw [ite_eq_right_of_eq_false _ _ (eq_false hvu.symm), mul_zero, zero_smul]
  · intro h; exact (h (Finset.mem_univ u)).elim

private lemma jwADag_eq_invFT {n : ℕ} (hn : 1 ≤ n) (φ : Fin n → ℝ)
    (horth_dual : ∀ u v : Fin n,
      ∑ m : Fin n, Complex.exp (Complex.I * ((φ m * ((v.val : ℝ) - (u.val : ℝ)) : ℝ) : ℂ)) =
        if u = v then (n : ℂ) else 0)
    (u : Fin n) :
    jwADag u = ((Real.sqrt (n : ℝ) : ℂ)⁻¹) •
      ∑ m : Fin n, Complex.exp (Complex.I * ((φ m * (u.val : ℝ) : ℝ) : ℂ)) • ftADag φ m := by
  have h := congr_arg Matrix.conjTranspose (jwA_eq_invFT hn φ horth_dual u)
  rw [jwA_conjTranspose, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum] at h
  rw [h]
  congr 1
  · simp [star_inv₀]
  · apply Finset.sum_congr rfl
    intro m _
    rw [Matrix.conjTranspose_smul, ftA_conjTranspose]
    congr 1
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp [map_mul]

theorem mixerHamiltonian_eq_ft {n : ℕ} (hn : 1 ≤ n) (φ : Fin n → ℝ)
    (horth_diff : ∀ r s : Fin n,
      ∑ u : Fin n, Complex.exp (Complex.I * (((φ r - φ s) * (u.val : ℝ) : ℝ) : ℂ)) =
        if r = s then (n : ℂ) else 0)
    (horth_dual : ∀ u v : Fin n,
      ∑ m : Fin n, Complex.exp (Complex.I * ((φ m * ((v.val : ℝ) - (u.val : ℝ)) : ℝ) : ℂ)) =
        if u = v then (n : ℂ) else 0) :
    mixerHamiltonian n = ∑ m : Fin n, ((2 : ℂ) • (ftADag φ m * ftA φ m) - 1) := by
  rw [mixerHamiltonian_eq_jw, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  congr 1
  rw [← Finset.smul_sum, ← Finset.smul_sum]
  congr 1
  have hsq : ((Real.sqrt (n : ℝ) : ℂ)⁻¹) * ((Real.sqrt (n : ℝ) : ℂ)⁻¹) = (n : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_natCast]
  have hterm : ∀ u : Fin n,
      jwADag u * jwA u =
        (n : ℂ)⁻¹ • ∑ r : Fin n, ∑ s : Fin n,
          Complex.exp (Complex.I * (((φ r - φ s) * (u.val : ℝ) : ℝ) : ℂ)) •
            (ftADag φ r * ftA φ s) := by
    intro u
    rw [jwADag_eq_invFT hn φ horth_dual u, jwA_eq_invFT hn φ horth_dual u, smul_mul_smul_comm, hsq]
    congr 1
    simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
    apply Finset.sum_congr rfl; intro r _
    apply Finset.sum_congr rfl; intro s _
    rw [← Complex.exp_add]
    congr 2; push_cast; ring
  simp_rw [hterm, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ r : Fin n,
      ∑ u : Fin n, ∑ s : Fin n,
          Complex.exp (Complex.I * (((φ r - φ s) * (u.val : ℝ) : ℝ) : ℂ)) •
            (ftADag φ r * ftA φ s) =
        (n : ℂ) • (ftADag φ r * ftA φ r) := by
    intro r
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single r]
    · rw [← Finset.sum_smul, horth_diff r r, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    · intro s _ hsr
      rw [← Finset.sum_smul, horth_diff r s, ite_eq_right_of_eq_false _ _ (eq_false hsr.symm),
        zero_smul]
    · intro h; exact (h (Finset.mem_univ r)).elim
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  simp_rw [hinner, ← Finset.smul_sum, smul_smul, inv_mul_cancel₀ hn0, one_smul]

/-- General Fourier-space hopping identity covering both anti-periodic even cycles and periodic
odd cycles (`main.tex` L820–831). -/
theorem fermionHop_eq_ft {n : ℕ} (hn : 1 ≤ n) (φ : Fin n → ℝ)
    (σ : Fin n → ℂ) (rev : Fin n → Fin n)
    (hstep : ∀ m u : Fin n,
      σ u * Complex.exp (Complex.I * ((φ m * ((cycleNext u).val : ℝ) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (φ m : ℂ)) *
          Complex.exp (Complex.I * ((φ m * (u.val : ℝ) : ℝ) : ℂ)))
    (hstep_neg : ∀ m u : Fin n,
      σ u * Complex.exp (-Complex.I * ((φ m * ((cycleNext u).val : ℝ) : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * (φ m : ℂ)) *
          Complex.exp (-Complex.I * ((φ m * (u.val : ℝ) : ℝ) : ℂ)))
    (horth_diff : ∀ r s : Fin n,
      ∑ u : Fin n, Complex.exp (Complex.I * (((φ r - φ s) * (u.val : ℝ) : ℝ) : ℂ)) =
        if r = s then (n : ℂ) else 0)
    (horth_sum : ∀ r s : Fin n,
      ∑ u : Fin n, Complex.exp (Complex.I * (((φ r + φ s) * (u.val : ℝ) : ℝ) : ℂ)) =
        if s = rev r then (n : ℂ) else 0)
    (horth_sum_neg : ∀ r s : Fin n,
      ∑ u : Fin n, Complex.exp (-Complex.I * (((φ r + φ s) * (u.val : ℝ) : ℝ) : ℂ)) =
        if s = rev r then (n : ℂ) else 0)
    (horth_dual : ∀ u v : Fin n,
      ∑ m : Fin n, Complex.exp (Complex.I * ((φ m * ((v.val : ℝ) - (u.val : ℝ)) : ℝ) : ℂ)) =
        if u = v then (n : ℂ) else 0)
    (hrev_phi : ∀ r : Fin n,
      Complex.exp (Complex.I * (φ (rev r) : ℂ)) = Complex.exp (-Complex.I * (φ r : ℂ))) :
    ∑ u : Fin n, σ u • ((jwA u + jwADag u) * (jwA (cycleNext u) - jwADag (cycleNext u))) =
      ∑ r : Fin n,
        (Complex.exp (Complex.I * (φ r : ℂ)) • (ftA φ r * ftA φ (rev r)) -
          Complex.exp (Complex.I * (φ r : ℂ)) • (ftA φ r * ftADag φ r) +
          Complex.exp (-Complex.I * (φ r : ℂ)) • (ftADag φ r * ftA φ r) -
          Complex.exp (-Complex.I * (φ r : ℂ)) • (ftADag φ r * ftADag φ (rev r))) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hsq : ((Real.sqrt (n : ℝ) : ℂ)⁻¹) * ((Real.sqrt (n : ℝ) : ℂ)⁻¹) = (n : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_natCast]
  have hrev_neg : ∀ r : Fin n,
      Complex.exp (-Complex.I * (φ (rev r) : ℂ)) = Complex.exp (Complex.I * (φ r : ℂ)) := by
    intro r
    have h1 := congr_arg Inv.inv (hrev_phi r)
    simpa [← Complex.exp_neg] using h1
  have hT1 : ∑ u : Fin n, σ u • (jwA u * jwA (cycleNext u)) =
      ∑ r : Fin n, Complex.exp (Complex.I * (φ r : ℂ)) • (ftA φ r * ftA φ (rev r)) := by
    have ht : ∀ u : Fin n,
        σ u • (jwA u * jwA (cycleNext u)) =
          (n : ℂ)⁻¹ • ∑ r : Fin n, ∑ s : Fin n,
            (Complex.exp (-Complex.I * (φ s : ℂ)) *
              Complex.exp (-Complex.I * (((φ r + φ s) * (u.val : ℝ) : ℝ) : ℂ))) •
                (ftA φ r * ftA φ s) := by
      intro u
      rw [jwA_eq_invFT hn φ horth_dual u, jwA_eq_invFT hn φ horth_dual (cycleNext u),
        smul_mul_smul_comm, hsq, smul_comm]
      congr 1
      simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, Finset.smul_sum, smul_smul]
      apply Finset.sum_congr rfl; intro r _
      apply Finset.sum_congr rfl; intro s _
      congr 1
      calc
        σ u * (Complex.exp (-Complex.I * ((φ r * (u.val : ℝ) : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * ((φ s * ((cycleNext u).val : ℝ) : ℝ) : ℂ)))
          = Complex.exp (-Complex.I * ((φ r * (u.val : ℝ) : ℝ) : ℂ)) *
              (σ u * Complex.exp (-Complex.I * ((φ s * ((cycleNext u).val : ℝ) : ℝ) : ℂ))) := by
            ring
        _ = Complex.exp (-Complex.I * (φ s : ℂ)) *
              (Complex.exp (-Complex.I * ((φ r * (u.val : ℝ) : ℝ) : ℂ)) *
                Complex.exp (-Complex.I * ((φ s * (u.val : ℝ) : ℝ) : ℂ))) := by
            rw [hstep_neg s u]; ring
        _ = Complex.exp (-Complex.I * (φ s : ℂ)) *
              Complex.exp (-Complex.I * (((φ r + φ s) * (u.val : ℝ) : ℝ) : ℂ)) := by
            rw [← Complex.exp_add]; congr 2; push_cast; ring
    simp_rw [ht, ← Finset.smul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ r : Fin n,
        ∑ u : Fin n, ∑ s : Fin n,
            (Complex.exp (-Complex.I * (φ s : ℂ)) *
              Complex.exp (-Complex.I * (((φ r + φ s) * (u.val : ℝ) : ℝ) : ℂ))) •
                (ftA φ r * ftA φ s) =
          (n : ℂ) • (Complex.exp (Complex.I * (φ r : ℂ)) • (ftA φ r * ftA φ (rev r))) := by
      intro r
      rw [Finset.sum_comm, Finset.sum_eq_single (rev r)]
      · rw [← Finset.sum_smul, ← Finset.mul_sum, horth_sum_neg r (rev r),
          ite_eq_left_of_eq_true _ _ (eq_true rfl), hrev_neg r, smul_smul, mul_comm]
      · intro s _ hs
        rw [← Finset.sum_smul, ← Finset.mul_sum, horth_sum_neg r s,
          ite_eq_right_of_eq_false _ _ (eq_false hs), mul_zero, zero_smul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hinner, ← Finset.smul_sum, smul_smul, inv_mul_cancel₀ hn0, one_smul]
  have hT2 : ∑ u : Fin n, σ u • (jwA u * jwADag (cycleNext u)) =
      ∑ r : Fin n, Complex.exp (Complex.I * (φ r : ℂ)) • (ftA φ r * ftADag φ r) := by
    have ht : ∀ u : Fin n,
        σ u • (jwA u * jwADag (cycleNext u)) =
          (n : ℂ)⁻¹ • ∑ r : Fin n, ∑ s : Fin n,
            (Complex.exp (Complex.I * (φ s : ℂ)) *
              Complex.exp (Complex.I * (((φ s - φ r) * (u.val : ℝ) : ℝ) : ℂ))) •
                (ftA φ r * ftADag φ s) := by
      intro u
      rw [jwA_eq_invFT hn φ horth_dual u, jwADag_eq_invFT hn φ horth_dual (cycleNext u),
        smul_mul_smul_comm, hsq, smul_comm]
      congr 1
      simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, Finset.smul_sum, smul_smul]
      apply Finset.sum_congr rfl; intro r _
      apply Finset.sum_congr rfl; intro s _
      congr 1
      calc
        σ u * (Complex.exp (-Complex.I * ((φ r * (u.val : ℝ) : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((φ s * ((cycleNext u).val : ℝ) : ℝ) : ℂ)))
          = Complex.exp (-Complex.I * ((φ r * (u.val : ℝ) : ℝ) : ℂ)) *
              (σ u * Complex.exp (Complex.I * ((φ s * ((cycleNext u).val : ℝ) : ℝ) : ℂ))) := by
            ring
        _ = Complex.exp (Complex.I * (φ s : ℂ)) *
              (Complex.exp (-Complex.I * ((φ r * (u.val : ℝ) : ℝ) : ℂ)) *
                Complex.exp (Complex.I * ((φ s * (u.val : ℝ) : ℝ) : ℂ))) := by
            rw [hstep s u]; ring
        _ = Complex.exp (Complex.I * (φ s : ℂ)) *
              Complex.exp (Complex.I * (((φ s - φ r) * (u.val : ℝ) : ℝ) : ℂ)) := by
            rw [← Complex.exp_add]; congr 2; push_cast; ring
    simp_rw [ht, ← Finset.smul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ r : Fin n,
        ∑ u : Fin n, ∑ s : Fin n,
            (Complex.exp (Complex.I * (φ s : ℂ)) *
              Complex.exp (Complex.I * (((φ s - φ r) * (u.val : ℝ) : ℝ) : ℂ))) •
                (ftA φ r * ftADag φ s) =
          (n : ℂ) • (Complex.exp (Complex.I * (φ r : ℂ)) • (ftA φ r * ftADag φ r)) := by
      intro r
      rw [Finset.sum_comm, Finset.sum_eq_single r]
      · rw [← Finset.sum_smul, ← Finset.mul_sum, horth_diff r r,
          ite_eq_left_of_eq_true _ _ (eq_true rfl), smul_smul, mul_comm]
      · intro s _ hs
        rw [← Finset.sum_smul, ← Finset.mul_sum, horth_diff s r,
          ite_eq_right_of_eq_false _ _ (eq_false hs), mul_zero, zero_smul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hinner, ← Finset.smul_sum, smul_smul, inv_mul_cancel₀ hn0, one_smul]
  have hT3 : ∑ u : Fin n, σ u • (jwADag u * jwA (cycleNext u)) =
      ∑ r : Fin n, Complex.exp (-Complex.I * (φ r : ℂ)) • (ftADag φ r * ftA φ r) := by
    have ht : ∀ u : Fin n,
        σ u • (jwADag u * jwA (cycleNext u)) =
          (n : ℂ)⁻¹ • ∑ r : Fin n, ∑ s : Fin n,
            (Complex.exp (-Complex.I * (φ s : ℂ)) *
              Complex.exp (Complex.I * (((φ r - φ s) * (u.val : ℝ) : ℝ) : ℂ))) •
                (ftADag φ r * ftA φ s) := by
      intro u
      rw [jwADag_eq_invFT hn φ horth_dual u, jwA_eq_invFT hn φ horth_dual (cycleNext u),
        smul_mul_smul_comm, hsq, smul_comm]
      congr 1
      simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, Finset.smul_sum, smul_smul]
      apply Finset.sum_congr rfl; intro r _
      apply Finset.sum_congr rfl; intro s _
      congr 1
      calc
        σ u * (Complex.exp (Complex.I * ((φ r * (u.val : ℝ) : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * ((φ s * ((cycleNext u).val : ℝ) : ℝ) : ℂ)))
          = Complex.exp (Complex.I * ((φ r * (u.val : ℝ) : ℝ) : ℂ)) *
              (σ u * Complex.exp (-Complex.I * ((φ s * ((cycleNext u).val : ℝ) : ℝ) : ℂ))) := by
            ring
        _ = Complex.exp (-Complex.I * (φ s : ℂ)) *
              (Complex.exp (Complex.I * ((φ r * (u.val : ℝ) : ℝ) : ℂ)) *
                Complex.exp (-Complex.I * ((φ s * (u.val : ℝ) : ℝ) : ℂ))) := by
            rw [hstep_neg s u]; ring
        _ = Complex.exp (-Complex.I * (φ s : ℂ)) *
              Complex.exp (Complex.I * (((φ r - φ s) * (u.val : ℝ) : ℝ) : ℂ)) := by
            rw [← Complex.exp_add]; congr 2; push_cast; ring
    simp_rw [ht, ← Finset.smul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ r : Fin n,
        ∑ u : Fin n, ∑ s : Fin n,
            (Complex.exp (-Complex.I * (φ s : ℂ)) *
              Complex.exp (Complex.I * (((φ r - φ s) * (u.val : ℝ) : ℝ) : ℂ))) •
                (ftADag φ r * ftA φ s) =
          (n : ℂ) • (Complex.exp (-Complex.I * (φ r : ℂ)) • (ftADag φ r * ftA φ r)) := by
      intro r
      rw [Finset.sum_comm, Finset.sum_eq_single r]
      · rw [← Finset.sum_smul, ← Finset.mul_sum, horth_diff r r,
          ite_eq_left_of_eq_true _ _ (eq_true rfl), smul_smul, mul_comm]
      · intro s _ hs
        rw [← Finset.sum_smul, ← Finset.mul_sum, horth_diff r s,
          ite_eq_right_of_eq_false _ _ (eq_false hs.symm), mul_zero, zero_smul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hinner, ← Finset.smul_sum, smul_smul, inv_mul_cancel₀ hn0, one_smul]
  have hT4 : ∑ u : Fin n, σ u • (jwADag u * jwADag (cycleNext u)) =
      ∑ r : Fin n, Complex.exp (-Complex.I * (φ r : ℂ)) • (ftADag φ r * ftADag φ (rev r)) := by
    have ht : ∀ u : Fin n,
        σ u • (jwADag u * jwADag (cycleNext u)) =
          (n : ℂ)⁻¹ • ∑ r : Fin n, ∑ s : Fin n,
            (Complex.exp (Complex.I * (φ s : ℂ)) *
              Complex.exp (Complex.I * (((φ r + φ s) * (u.val : ℝ) : ℝ) : ℂ))) •
                (ftADag φ r * ftADag φ s) := by
      intro u
      rw [jwADag_eq_invFT hn φ horth_dual u, jwADag_eq_invFT hn φ horth_dual (cycleNext u),
        smul_mul_smul_comm, hsq, smul_comm]
      congr 1
      simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, Finset.smul_sum, smul_smul]
      apply Finset.sum_congr rfl; intro r _
      apply Finset.sum_congr rfl; intro s _
      congr 1
      calc
        σ u * (Complex.exp (Complex.I * ((φ r * (u.val : ℝ) : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((φ s * ((cycleNext u).val : ℝ) : ℝ) : ℂ)))
          = Complex.exp (Complex.I * ((φ r * (u.val : ℝ) : ℝ) : ℂ)) *
              (σ u * Complex.exp (Complex.I * ((φ s * ((cycleNext u).val : ℝ) : ℝ) : ℂ))) := by
            ring
        _ = Complex.exp (Complex.I * (φ s : ℂ)) *
              (Complex.exp (Complex.I * ((φ r * (u.val : ℝ) : ℝ) : ℂ)) *
                Complex.exp (Complex.I * ((φ s * (u.val : ℝ) : ℝ) : ℂ))) := by
            rw [hstep s u]; ring
        _ = Complex.exp (Complex.I * (φ s : ℂ)) *
              Complex.exp (Complex.I * (((φ r + φ s) * (u.val : ℝ) : ℝ) : ℂ)) := by
            rw [← Complex.exp_add]; congr 2; push_cast; ring
    simp_rw [ht, ← Finset.smul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ r : Fin n,
        ∑ u : Fin n, ∑ s : Fin n,
            (Complex.exp (Complex.I * (φ s : ℂ)) *
              Complex.exp (Complex.I * (((φ r + φ s) * (u.val : ℝ) : ℝ) : ℂ))) •
                (ftADag φ r * ftADag φ s) =
          (n : ℂ) • (Complex.exp (-Complex.I * (φ r : ℂ)) • (ftADag φ r * ftADag φ (rev r))) := by
      intro r
      rw [Finset.sum_comm, Finset.sum_eq_single (rev r)]
      · rw [← Finset.sum_smul, ← Finset.mul_sum, horth_sum r (rev r),
          ite_eq_left_of_eq_true _ _ (eq_true rfl), hrev_phi r, smul_smul, mul_comm]
      · intro s _ hs
        rw [← Finset.sum_smul, ← Finset.mul_sum, horth_sum r s,
          ite_eq_right_of_eq_false _ _ (eq_false hs), mul_zero, zero_smul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hinner, ← Finset.smul_sum, smul_smul, inv_mul_cancel₀ hn0, one_smul]
  have hexpand : ∀ u : Fin n,
      σ u • ((jwA u + jwADag u) * (jwA (cycleNext u) - jwADag (cycleNext u))) =
        σ u • (jwA u * jwA (cycleNext u)) - σ u • (jwA u * jwADag (cycleNext u)) +
          σ u • (jwADag u * jwA (cycleNext u)) - σ u • (jwADag u * jwADag (cycleNext u)) := by
    intro u
    rw [add_mul, mul_sub, mul_sub, smul_add, smul_sub, smul_sub]
    abel
  simp only [hexpand, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hT1, hT2, hT3, hT4]

/-! ### 3. Abstract two-mode fermionic pseudospin algebra -/

/-- Paired fermionic pseudospin $X$-operator $c_a^\dagger c_a + c_b^\dagger c_b - I$. -/
noncomputable def pairX {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (c cDag : Fin n → Matrix ι ι ℂ) (a b : Fin n) : Matrix ι ι ℂ :=
  cDag a * c a + cDag b * c b - 1

/-- Unfolding equation for `pairX`. -/
theorem pairX_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (c cDag : Fin n → Matrix ι ι ℂ) (a b : Fin n) :
    pairX c cDag a b = cDag a * c a + cDag b * c b - 1 := by
  rfl

/-- Paired fermionic pseudospin $Z$-operator $i (c_a c_b + c_a^\dagger c_b^\dagger)$. -/
noncomputable def pairZ {ι : Type*} [Fintype ι] {n : ℕ}
    (c cDag : Fin n → Matrix ι ι ℂ) (a b : Fin n) : Matrix ι ι ℂ :=
  Complex.I • (c a * c b + cDag a * cDag b)

/-- Unfolding equation for `pairZ`. -/
theorem pairZ_eq {ι : Type*} [Fintype ι] {n : ℕ}
    (c cDag : Fin n → Matrix ι ι ℂ) (a b : Fin n) :
    pairZ c cDag a b = Complex.I • (c a * c b + cDag a * cDag b) := by
  rfl

theorem car_sq_zero {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ}
    (h : A * A + A * A = 0) : A * A = 0 := by
  have h2 : (2 : ℂ) • (A * A) = 0 := by rw [two_smul]; exact h
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

theorem pairX_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {c cDag : Fin n → Matrix ι ι ℂ} (hconj : ∀ m, (c m)ᴴ = cDag m) (a b : Fin n) :
    (pairX c cDag a b).IsHermitian := by
  rw [Matrix.IsHermitian, pairX, Matrix.conjTranspose_sub, Matrix.conjTranspose_add,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_one,
    hconj a, hconj b]
  have hcd : ∀ m, (cDag m)ᴴ = c m := fun m ↦ by
    rw [← hconj m, Matrix.conjTranspose_conjTranspose]
  rw [hcd a, hcd b]

theorem pairZ_isHermitian {ι : Type*} [Fintype ι] {n : ℕ}
    {c cDag : Fin n → Matrix ι ι ℂ} (hconj : ∀ m, (c m)ᴴ = cDag m)
    (hcc : ∀ r s, c r * c s + c s * c r = 0)
    (hcdcd : ∀ r s, cDag r * cDag s + cDag s * cDag r = 0) (a b : Fin n) :
    (pairZ c cDag a b).IsHermitian := by
  have hcd : ∀ m, (cDag m)ᴴ = c m := fun m ↦ by
    rw [← hconj m, Matrix.conjTranspose_conjTranspose]
  have hba : c b * c a = -(c a * c b) := eq_neg_of_add_eq_zero_right (hcc a b)
  have hbdad : cDag b * cDag a = -(cDag a * cDag b) := eq_neg_of_add_eq_zero_right (hcdcd a b)
  rw [Matrix.IsHermitian, pairZ, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hconj a, hconj b, hcd a, hcd b,
    hba, hbdad, Complex.star_def, Complex.conj_I]
  rw [neg_smul, ← neg_add, smul_neg, neg_neg, add_comm]

theorem pairX_mul_pairZ_anticomm {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {c cDag : Fin n → Matrix ι ι ℂ}
    (hcc : ∀ r s, c r * c s + c s * c r = 0)
    (hcdcd : ∀ r s, cDag r * cDag s + cDag s * cDag r = 0)
    (hccd : ∀ r s, c r * cDag s + cDag s * c r = if r = s then 1 else 0)
    {a b : Fin n} (hab : a ≠ b) :
    pairX c cDag a b * pairZ c cDag a b = -(pairZ c cDag a b * pairX c cDag a b) := by
  have ha2 : c a * c a = 0 := car_sq_zero (hcc a a)
  have hb2 : c b * c b = 0 := car_sq_zero (hcc b b)
  have had2 : cDag a * cDag a = 0 := car_sq_zero (hcdcd a a)
  have hbd2 : cDag b * cDag b = 0 := car_sq_zero (hcdcd b b)
  have hba : c b * c a = -(c a * c b) := eq_neg_of_add_eq_zero_right (hcc a b)
  have hbdad : cDag b * cDag a = -(cDag a * cDag b) := eq_neg_of_add_eq_zero_right (hcdcd a b)
  have habd : c a * cDag b = -(cDag b * c a) :=
    eq_neg_of_add_eq_zero_left (by simpa [hab] using hccd a b)
  have hbad : c b * cDag a = -(cDag a * c b) :=
    eq_neg_of_add_eq_zero_left (by simpa [hab.symm] using hccd b a)
  have haa : c a * cDag a = 1 - cDag a * c a :=
    eq_sub_of_add_eq (by simpa using hccd a a)
  have hbb : c b * cDag b = 1 - cDag b * c b :=
    eq_sub_of_add_eq (by simpa using hccd b b)
  -- Check (n_a + n_b - 1) (c_a c_b) = -(c_a c_b) and (c_a c_b) (n_a + n_b - 1) = +(c_a c_b).
  have hna_ab : (cDag a * c a) * (c a * c b) = 0 := by
    calc
      (cDag a * c a) * (c a * c b) = cDag a * ((c a * c a) * c b) := by simp [Matrix.mul_assoc]
      _ = 0 := by rw [ha2, Matrix.zero_mul, Matrix.mul_zero]
  have hnb_ab : (cDag b * c b) * (c a * c b) = 0 := by
    calc
      (cDag b * c b) * (c a * c b) = cDag b * ((c b * c a) * c b) := by simp [Matrix.mul_assoc]
      _ = -(cDag b * (c a * (c b * c b))) := by rw [hba, neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
      _ = 0 := by rw [hb2, Matrix.mul_zero, Matrix.mul_zero, neg_zero]
  have hab_na : (c a * c b) * (cDag a * c a) = c a * c b := by
    calc
      (c a * c b) * (cDag a * c a) = c a * ((c b * cDag a) * c a) := by simp [Matrix.mul_assoc]
      _ = -(c a * (cDag a * (c b * c a))) := by rw [hbad, neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
      _ = (c a * cDag a) * (c a * c b) := by rw [hba, Matrix.mul_neg, Matrix.mul_neg, neg_neg,
            Matrix.mul_assoc]
      _ = (1 - cDag a * c a) * (c a * c b) := by rw [haa]
      _ = c a * c b := by rw [sub_mul, Matrix.one_mul, hna_ab, sub_zero]
  have hab_nb : (c a * c b) * (cDag b * c b) = c a * c b := by
    calc
      (c a * c b) * (cDag b * c b) = c a * ((c b * cDag b) * c b) := by simp [Matrix.mul_assoc]
      _ = c a * ((1 - cDag b * c b) * c b) := by rw [hbb]
      _ = c a * c b := by
        rw [sub_mul, Matrix.one_mul, Matrix.mul_assoc (cDag b), hb2, Matrix.mul_zero, sub_zero]
  -- Check (n_a + n_b - 1) (cDag_a cDag_b) = +(cDag_a cDag_b) and right = -(cDag_a cDag_b).
  have hadbd_na : (cDag a * cDag b) * (cDag a * c a) = 0 := by
    calc
      (cDag a * cDag b) * (cDag a * c a) = cDag a * ((cDag b * cDag a) * c a) := by
        simp [Matrix.mul_assoc]
      _ = -(cDag a * cDag a * (cDag b * c a)) := by
        rw [hbdad, neg_mul, Matrix.mul_neg]; simp [Matrix.mul_assoc]
      _ = 0 := by rw [had2, Matrix.zero_mul, neg_zero]
  have hadbd_nb : (cDag a * cDag b) * (cDag b * c b) = 0 := by
    calc
      (cDag a * cDag b) * (cDag b * c b) = cDag a * ((cDag b * cDag b) * c b) := by
        simp [Matrix.mul_assoc]
      _ = 0 := by rw [hbd2, Matrix.zero_mul, Matrix.mul_zero]
  have hna_adbd : (cDag a * c a) * (cDag a * cDag b) = cDag a * cDag b := by
    calc
      (cDag a * c a) * (cDag a * cDag b) = cDag a * ((c a * cDag a) * cDag b) := by
        simp [Matrix.mul_assoc]
      _ = cDag a * ((1 - cDag a * c a) * cDag b) := by rw [haa]
      _ = cDag a * cDag b := by
        rw [sub_mul, Matrix.one_mul, mul_sub, Matrix.mul_assoc (cDag a),
          ← Matrix.mul_assoc (cDag a), had2, Matrix.zero_mul, sub_zero]
  have hnb_adbd : (cDag b * c b) * (cDag a * cDag b) = cDag a * cDag b := by
    calc
      (cDag b * c b) * (cDag a * cDag b) = cDag b * ((c b * cDag a) * cDag b) := by
        simp [Matrix.mul_assoc]
      _ = -(cDag b * (cDag a * (c b * cDag b))) := by
        rw [hbad, neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
      _ = (cDag a * cDag b) * (c b * cDag b) := by
        rw [← Matrix.mul_assoc (cDag b), hbdad, neg_mul, neg_neg]
      _ = (cDag a * cDag b) * (1 - cDag b * c b) := by rw [hbb]
      _ = cDag a * cDag b := by rw [mul_sub, Matrix.mul_one, hadbd_nb, sub_zero]
  rw [pairX, pairZ, Matrix.mul_smul, Matrix.smul_mul, ← smul_neg]
  congr 1
  rw [mul_add, add_mul, sub_mul, add_mul, sub_mul, add_mul, mul_sub, mul_add, mul_sub, mul_add,
    hna_ab, hnb_ab, hna_adbd, hnb_adbd, hab_na, hab_nb, hadbd_na, hadbd_nb]
  simp only [Matrix.one_mul, Matrix.mul_one]
  abel

theorem pairZ_mul_self_eq_pairX_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {c cDag : Fin n → Matrix ι ι ℂ}
    (hcc : ∀ r s, c r * c s + c s * c r = 0)
    (hcdcd : ∀ r s, cDag r * cDag s + cDag s * cDag r = 0)
    (hccd : ∀ r s, c r * cDag s + cDag s * c r = if r = s then 1 else 0)
    {a b : Fin n} (hab : a ≠ b) :
    pairZ c cDag a b * pairZ c cDag a b = pairX c cDag a b * pairX c cDag a b := by
  have ha2 : c a * c a = 0 := car_sq_zero (hcc a a)
  have hb2 : c b * c b = 0 := car_sq_zero (hcc b b)
  have had2 : cDag a * cDag a = 0 := car_sq_zero (hcdcd a a)
  have hbd2 : cDag b * cDag b = 0 := car_sq_zero (hcdcd b b)
  have hba : c b * c a = -(c a * c b) := eq_neg_of_add_eq_zero_right (hcc a b)
  have hbdad : cDag b * cDag a = -(cDag a * cDag b) := eq_neg_of_add_eq_zero_right (hcdcd a b)
  have habd : c a * cDag b = -(cDag b * c a) :=
    eq_neg_of_add_eq_zero_left (by simpa [hab] using hccd a b)
  have hbad : c b * cDag a = -(cDag a * c b) :=
    eq_neg_of_add_eq_zero_left (by simpa [hab.symm] using hccd b a)
  have haa : c a * cDag a = 1 - cDag a * c a := eq_sub_of_add_eq (by simpa using hccd a a)
  have hbb : c b * cDag b = 1 - cDag b * c b := eq_sub_of_add_eq (by simpa using hccd b b)
  have hna2 : (cDag a * c a) * (cDag a * c a) = cDag a * c a := by
    calc
      (cDag a * c a) * (cDag a * c a) = cDag a * ((c a * cDag a) * c a) := by
        simp [Matrix.mul_assoc]
      _ = cDag a * ((1 - cDag a * c a) * c a) := by rw [haa]
      _ = cDag a * c a := by
        rw [sub_mul, Matrix.one_mul, Matrix.mul_assoc (cDag a), ha2, Matrix.mul_zero, sub_zero]
  have hnb2 : (cDag b * c b) * (cDag b * c b) = cDag b * c b := by
    calc
      (cDag b * c b) * (cDag b * c b) = cDag b * ((c b * cDag b) * c b) := by
        simp [Matrix.mul_assoc]
      _ = cDag b * ((1 - cDag b * c b) * c b) := by rw [hbb]
      _ = cDag b * c b := by
        rw [sub_mul, Matrix.one_mul, Matrix.mul_assoc (cDag b), hb2, Matrix.mul_zero, sub_zero]
  have hnanb : (cDag b * c b) * (cDag a * c a) = (cDag a * c a) * (cDag b * c b) := by
    calc
      (cDag b * c b) * (cDag a * c a) = cDag b * ((c b * cDag a) * c a) := by
        simp [Matrix.mul_assoc]
      _ = -(cDag b * cDag a * (c b * c a)) := by
        rw [hbad, neg_mul, Matrix.mul_neg]; simp [Matrix.mul_assoc]
      _ = -(cDag a * cDag b * (c a * c b)) := by
        rw [hbdad, hba, neg_mul, mul_neg, neg_neg]
      _ = cDag a * (-(cDag b * c a) * c b) := by simp [Matrix.mul_assoc]
      _ = (cDag a * c a) * (cDag b * c b) := by
        rw [habd.symm]; simp [Matrix.mul_assoc]
  have hab2 : (c a * c b) * (c a * c b) = 0 := by
    calc
      (c a * c b) * (c a * c b) = c a * ((c b * c a) * c b) := by simp [Matrix.mul_assoc]
      _ = -(c a * c a * (c b * c b)) := by
        rw [hba, neg_mul, Matrix.mul_neg]; simp [Matrix.mul_assoc]
      _ = 0 := by rw [ha2, Matrix.zero_mul, neg_zero]
  have hadbd2 : (cDag a * cDag b) * (cDag a * cDag b) = 0 := by
    calc
      (cDag a * cDag b) * (cDag a * cDag b) = cDag a * ((cDag b * cDag a) * cDag b) := by
        simp [Matrix.mul_assoc]
      _ = -(cDag a * cDag a * (cDag b * cDag b)) := by
        rw [hbdad, neg_mul, Matrix.mul_neg]; simp [Matrix.mul_assoc]
      _ = 0 := by rw [had2, Matrix.zero_mul, neg_zero]
  have h1 : (c a * c b) * (cDag a * cDag b) =
      -(1 - cDag a * c a - cDag b * c b + (cDag a * c a) * (cDag b * c b)) := by
    calc
      (c a * c b) * (cDag a * cDag b) = c a * ((c b * cDag a) * cDag b) := by
        simp [Matrix.mul_assoc]
      _ = -((c a * cDag a) * (c b * cDag b)) := by
        rw [hbad, neg_mul, Matrix.mul_neg]; simp [Matrix.mul_assoc]
      _ = -((1 - cDag a * c a) * (1 - cDag b * c b)) := by rw [haa, hbb]
      _ = -(1 - cDag a * c a - cDag b * c b + (cDag a * c a) * (cDag b * c b)) := by
        rw [sub_mul, mul_sub, mul_sub]
        simp only [Matrix.one_mul, Matrix.mul_one]
        abel
  have h2 : (cDag a * cDag b) * (c a * c b) = -((cDag a * c a) * (cDag b * c b)) := by
    calc
      (cDag a * cDag b) * (c a * c b) = cDag a * ((cDag b * c a) * c b) := by
        simp [Matrix.mul_assoc]
      _ = -((cDag a * c a) * (cDag b * c b)) := by
        have h1' : cDag b * c a = -(c a * cDag b) := by rw [habd, neg_neg]
        rw [h1', neg_mul, Matrix.mul_neg]; simp [Matrix.mul_assoc]
  rw [pairZ, pairX, smul_mul_smul_comm, Complex.I_mul_I, neg_smul, one_smul]
  rw [add_mul, mul_add, mul_add, hab2, hadbd2, h1, h2]
  rw [sub_mul, add_mul, mul_sub, mul_add, mul_sub, mul_add, mul_sub, mul_add,
    hna2, hnb2, hnanb]
  simp only [Matrix.one_mul, Matrix.mul_one]
  abel

/-- Any two quadratic fermion products on disjoint index pairs commute. -/
theorem commute_quad_of_disjoint {ι : Type*} [Fintype ι]
    {A B C D : Matrix ι ι ℂ}
    (hAC : A * C = -(C * A)) (hAD : A * D = -(D * A))
    (hBC : B * C = -(C * B)) (hBD : B * D = -(D * B)) :
    Commute (A * B) (C * D) := by
  rw [Commute, SemiconjBy]
  calc
    (A * B) * (C * D) = A * (B * C) * D := by simp [Matrix.mul_assoc]
    _ = -(A * C * (B * D)) := by rw [hBC, mul_neg, neg_mul]; simp [Matrix.mul_assoc]
    _ = -((-(C * A)) * (-(D * B))) := by rw [hAC, hBD]
    _ = -(C * (A * D) * B) := by rw [neg_mul_neg]; simp [Matrix.mul_assoc]
    _ = (C * D) * (A * B) := by rw [hAD, mul_neg, neg_mul, neg_neg]; simp [Matrix.mul_assoc]

/-- Pair sum identity in Fourier space: summing mode `a` (angle `φ`) and mode `b` (angle `-φ`)
equals `2 cos φ • pairX + 2 sin φ • pairZ`. -/
theorem pair_fermion_sum_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {c cDag : Fin n → Matrix ι ι ℂ}
    (hcc : ∀ r s, c r * c s + c s * c r = 0)
    (hcdcd : ∀ r s, cDag r * cDag s + cDag s * cDag r = 0)
    (hccd : ∀ r s, c r * cDag s + cDag s * c r = if r = s then 1 else 0)
    (a b : Fin n) (φ : ℝ) :
    (Complex.exp (Complex.I * (φ : ℂ)) • (c a * c b) -
      Complex.exp (Complex.I * (φ : ℂ)) • (c a * cDag a) +
      Complex.exp (-Complex.I * (φ : ℂ)) • (cDag a * c a) -
      Complex.exp (-Complex.I * (φ : ℂ)) • (cDag a * cDag b)) +
    (Complex.exp (-Complex.I * (φ : ℂ)) • (c b * c a) -
      Complex.exp (-Complex.I * (φ : ℂ)) • (c b * cDag b) +
      Complex.exp (Complex.I * (φ : ℂ)) • (cDag b * c b) -
      Complex.exp (Complex.I * (φ : ℂ)) • (cDag b * cDag a)) =
    (2 * (Real.cos φ : ℂ)) • pairX c cDag a b +
      (2 * (Real.sin φ : ℂ)) • pairZ c cDag a b := by
  have hba : c b * c a = -(c a * c b) := eq_neg_of_add_eq_zero_right (hcc a b)
  have hbdad : cDag b * cDag a = -(cDag a * cDag b) := eq_neg_of_add_eq_zero_right (hcdcd a b)
  have haa : c a * cDag a = 1 - cDag a * c a := eq_sub_of_add_eq (by simpa using hccd a a)
  have hbb : c b * cDag b = 1 - cDag b * c b := eq_sub_of_add_eq (by simpa using hccd b b)
  have hcos : (2 * (Real.cos φ : ℂ)) =
      Complex.exp (Complex.I * (φ : ℂ)) + Complex.exp (-Complex.I * (φ : ℂ)) := by
    rw [Complex.ofReal_cos, Complex.cos]
    have h1 : (φ : ℂ) * Complex.I = Complex.I * (φ : ℂ) := mul_comm _ _
    have h2 : (-(φ : ℂ)) * Complex.I = -Complex.I * (φ : ℂ) := by ring
    rw [h1, h2]; ring
  have hsin : (2 * (Real.sin φ : ℂ)) * Complex.I =
      Complex.exp (Complex.I * (φ : ℂ)) - Complex.exp (-Complex.I * (φ : ℂ)) := by
    rw [Complex.ofReal_sin, Complex.sin]
    have h1 : (φ : ℂ) * Complex.I = Complex.I * (φ : ℂ) := mul_comm _ _
    have h2 : (-(φ : ℂ)) * Complex.I = -Complex.I * (φ : ℂ) := by ring
    rw [h1, h2]
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    field_simp [hI]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hba, hbdad, haa, hbb, pairX, pairZ, smul_smul, hcos, hsin]
  simp only [smul_sub, smul_add, smul_neg, add_smul, sub_smul]
  abel


end Papers.arxiv_2606_29562
