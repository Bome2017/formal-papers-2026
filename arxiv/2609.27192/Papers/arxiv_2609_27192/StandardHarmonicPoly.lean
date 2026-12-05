module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergii Myroshnychenko, Dmitry Ryabogin,
   Christos Saroglou, "On convex bodies with rotationally symmetric planar projections",
   arXiv:2609.27192, https://arxiv.org/abs/2609.27192. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Harmonics
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import TauCeti.Analysis.MvPolynomial.Sphere
public import TauCeti.RingTheory.MvPolynomial.Harmonic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Standard Spherical Harmonics as Homogeneous Harmonic Polynomials and Equator Nonvanishing

This module formalizes the algebraic realization of the standard complex spherical harmonics
$Y_\ell^r$ as restrictions of explicit homogeneous harmonic polynomials in three variables,
together with the exact parity criterion for nonvanishing of associated Legendre functions and
spherical harmonics on the equator $\varphi = \pi / 2$. All results are proved under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2609_27192.iterate_derivative_legendre_eval_zero_ne_zero`
- `Papers.arxiv_2609_27192.assocLegendre_zero_eq_zero_of_odd`
- `Papers.arxiv_2609_27192.assocLegendre_zero_ne_zero_iff`
- `Papers.arxiv_2609_27192.standardHarmonicPoly`
- `Papers.arxiv_2609_27192.standardHarmonicPoly_mem_harmonicSubmodule`
- `Papers.arxiv_2609_27192.polyRe`, `Papers.arxiv_2609_27192.polyIm`
- `Papers.arxiv_2609_27192.standardHarmonicPolyRe`,
  `Papers.arxiv_2609_27192.standardHarmonicPolyIm`
- `Papers.arxiv_2609_27192.sphericalHarmonic_eq_const_mul_eval_standardHarmonicPoly`
- `Papers.arxiv_2609_27192.eval_standardHarmonicPoly_equator`
- `Papers.arxiv_2609_27192.sphericalHarmonic_equator`
- `Papers.arxiv_2609_27192.normFactor_mul_assocLegendre_zero_ne_zero_iff`

## Source correspondence

Supports Section 4.6 of `RotTransSC2_revised.tex`
(`arXiv:2609.27192v1`, lines 713–763, Lemma 4.11 `\label{votono1}`).
-/

public section

namespace Papers.arxiv_2609_27192

/-! ### Part 1: Nonvanishing of associated Legendre functions at `0` -/

private lemma iterate_derivative_legendre_self_eval_zero_ne_zero (ℓ : ℕ) :
    (Polynomial.derivative^[ℓ] (Polynomial.legendre ℓ)).eval 0 ≠ 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add,
    Nat.descFactorial_self, nsmul_eq_mul]
  have hlead : (Polynomial.legendre ℓ).coeff ℓ ≠ 0 := by
    have hne := Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.legendre_ne_zero ℓ)
    rwa [Polynomial.leadingCoeff, Polynomial.natDegree_legendre ℓ] at hne
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ)) hlead

/-- The `k`-th derivative of the `ℓ`-th Legendre polynomial does not vanish at `0` whenever
`k ≤ ℓ` and `ℓ - k` is even. -/
theorem iterate_derivative_legendre_eval_zero_ne_zero {ℓ k : ℕ} (hk : k ≤ ℓ)
    (heven : Even (ℓ - k)) :
    (Polynomial.derivative^[k] (Polynomial.legendre ℓ)).eval 0 ≠ 0 := by
  obtain ⟨t, ht⟩ := heven
  have hsub : ℓ - k = 2 * t := by omega
  clear ht
  induction t generalizing k with
  | zero =>
    have hkeq : k = ℓ := by omega
    subst hkeq
    exact iterate_derivative_legendre_self_eval_zero_ne_zero k
  | succ t ih =>
    have hk2 : k + 2 ≤ ℓ := by omega
    have hsub2 : ℓ - (k + 2) = 2 * t := by omega
    have hne := ih hk2 hsub2
    have hode := Polynomial.iterate_derivative_legendre_eval_ode ℓ k 0
    simp only [sq, mul_zero, zero_mul, sub_zero, one_mul] at hode
    intro hzero
    rw [hzero, mul_zero, add_zero] at hode
    exact hne hode

/-- The associated Legendre function `Real.assocLegendre ℓ r` vanishes at `0` whenever
`ℓ + |r|` is odd. -/
theorem assocLegendre_zero_eq_zero_of_odd {ℓ : ℕ} {r : ℤ} (hodd : Odd (ℓ + r.natAbs)) :
    Real.assocLegendre ℓ r 0 = 0 := by
  have h := Real.assocLegendre_neg ℓ r 0
  rw [neg_zero, hodd.neg_one_pow] at h
  linarith

/-- Exact nonvanishing criterion for `Real.assocLegendre ℓ r` at `0`: it is nonzero if and only
if `|r| ≤ ℓ` and `ℓ - |r|` is even. -/
theorem assocLegendre_zero_ne_zero_iff (ℓ : ℕ) (r : ℤ) :
    Real.assocLegendre ℓ r 0 ≠ 0 ↔ r.natAbs ≤ ℓ ∧ Even (ℓ - r.natAbs) := by
  constructor
  · intro hne
    have hle : r.natAbs ≤ ℓ := by
      by_contra hlt
      push Not at hlt
      rcases le_or_gt 0 r with hr | hr
      · have hgt : (ℓ : ℤ) < r := by omega
        exact hne (Real.assocLegendre_eq_zero_of_gt hgt 0)
      · have hlt' : r < -(ℓ : ℤ) := by omega
        exact hne (Real.assocLegendre_eq_zero_of_lt hlt' 0)
    refine ⟨hle, ?_⟩
    by_contra hneven
    have hodd : Odd (ℓ - r.natAbs) := Nat.not_even_iff_odd.mp hneven
    have hodd' : Odd (ℓ + r.natAbs) := by
      obtain ⟨m, hm⟩ := hodd
      exact ⟨m + r.natAbs, by omega⟩
    exact hne (assocLegendre_zero_eq_zero_of_odd hodd')
  · rintro ⟨hle, heven⟩
    have hderiv := iterate_derivative_legendre_eval_zero_ne_zero hle heven
    rcases le_or_gt 0 r with hr | hr
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hr
      rw [Int.natAbs_natCast] at hle heven hderiv
      rw [Real.assocLegendre_natCast]
      have hone : (1 - (0 : ℝ) ^ 2) ^ ((k : ℝ) / 2) = 1 := by simp
      rw [hone, mul_one]
      exact mul_ne_zero (pow_ne_zero k (by norm_num)) hderiv
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, r = -(k : ℤ) := ⟨r.natAbs, by omega⟩
      rw [Int.natAbs_neg, Int.natAbs_natCast] at hle heven hderiv
      rw [Real.assocLegendre_neg_natCast]
      have hone : (1 - (0 : ℝ) ^ 2) ^ ((k : ℝ) / 2) = 1 := by simp
      rw [hone, mul_one]
      have hfac : (((ℓ - k).factorial : ℝ) / ((ℓ + k).factorial : ℝ)) ≠ 0 :=
        div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      exact mul_ne_zero hfac hderiv

/-! ### Part 2: Explicit complex homogeneous harmonic polynomial realizing `Y_ℓ^r` -/

/-- The explicit complex homogeneous harmonic polynomial in three variables whose restriction to
the unit sphere is proportional to the standard spherical harmonic `Y_ℓ^r`. -/
noncomputable def standardHarmonicPoly (ℓ : ℕ) (r : ℤ) : MvPolynomial (Fin 3) ℂ :=
  let k := r.natAbs
  let u : MvPolynomial (Fin 3) ℂ :=
    if 0 ≤ r then
      MvPolynomial.X (0 : Fin 3) + MvPolynomial.C Complex.I * MvPolynomial.X (1 : Fin 3)
    else
      MvPolynomial.X (0 : Fin 3) - MvPolynomial.C Complex.I * MvPolynomial.X (1 : Fin 3)
  if k ≤ ℓ then
    u ^ k *
      ∑ j ∈ Finset.range ((ℓ - k) / 2 + 1),
        MvPolynomial.C
            ((((Polynomial.derivative^[k] (Polynomial.legendre ℓ)).coeff (ℓ - k - 2 * j)) :
              ℝ) : ℂ) *
          MvPolynomial.X (2 : Fin 3) ^ (ℓ - k - 2 * j) *
          MvPolynomial.normSq (Fin 3) ℂ ^ j
  else 0

/-- Unfolding formula for `standardHarmonicPoly`. -/
theorem standardHarmonicPoly_def (ℓ : ℕ) (r : ℤ) :
    standardHarmonicPoly ℓ r =
      let k := r.natAbs
      let u : MvPolynomial (Fin 3) ℂ :=
        if 0 ≤ r then
          MvPolynomial.X (0 : Fin 3) + MvPolynomial.C Complex.I * MvPolynomial.X (1 : Fin 3)
        else
          MvPolynomial.X (0 : Fin 3) - MvPolynomial.C Complex.I * MvPolynomial.X (1 : Fin 3)
      if k ≤ ℓ then
        u ^ k *
          ∑ j ∈ Finset.range ((ℓ - k) / 2 + 1),
            MvPolynomial.C
                ((((Polynomial.derivative^[k] (Polynomial.legendre ℓ)).coeff (ℓ - k - 2 * j)) :
                  ℝ) : ℂ) *
              MvPolynomial.X (2 : Fin 3) ^ (ℓ - k - 2 * j) *
              MvPolynomial.normSq (Fin 3) ℂ ^ j
      else 0 :=
  (rfl)

/-- `standardHarmonicPoly ℓ r` vanishes whenever `ℓ < |r|`. -/
theorem standardHarmonicPoly_eq_zero_of_lt {ℓ : ℕ} {r : ℤ} (h : ℓ < r.natAbs) :
    standardHarmonicPoly ℓ r = 0 := by
  rw [standardHarmonicPoly_def]
  simp [Nat.not_le.mpr h]

private lemma isHomogeneous_linear_xy (s : ℂ) :
    (MvPolynomial.X (0 : Fin 3) + MvPolynomial.C s * MvPolynomial.X (1 : Fin 3)).IsHomogeneous 1 :=
  (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 3)).add
    ((MvPolynomial.isHomogeneous_X ℂ (1 : Fin 3)).C_mul s)

private lemma pderiv_linear_xy_zero (s : ℂ) :
    MvPolynomial.pderiv (0 : Fin 3)
      (MvPolynomial.X (0 : Fin 3) + MvPolynomial.C s * MvPolynomial.X (1 : Fin 3)) = 1 := by
  simp [MvPolynomial.pderiv_X]

private lemma pderiv_linear_xy_one (s : ℂ) :
    MvPolynomial.pderiv (1 : Fin 3)
      (MvPolynomial.X (0 : Fin 3) + MvPolynomial.C s * MvPolynomial.X (1 : Fin 3)) =
      MvPolynomial.C s := by
  simp [MvPolynomial.pderiv_X]

private lemma pderiv_linear_xy_two (s : ℂ) :
    MvPolynomial.pderiv (2 : Fin 3)
      (MvPolynomial.X (0 : Fin 3) + MvPolynomial.C s * MvPolynomial.X (1 : Fin 3)) = 0 := by
  simp [MvPolynomial.pderiv_X]

private lemma pderiv_linear_xy_pow (s : ℂ) (k : ℕ) :
    let u : MvPolynomial (Fin 3) ℂ :=
      MvPolynomial.X (0 : Fin 3) + MvPolynomial.C s * MvPolynomial.X (1 : Fin 3)
    MvPolynomial.pderiv (1 : Fin 3) (u ^ k) =
        MvPolynomial.C s * MvPolynomial.pderiv (0 : Fin 3) (u ^ k) ∧
      MvPolynomial.pderiv (2 : Fin 3) (u ^ k) = 0 := by
  intro u
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [pow_succ']
    refine ⟨?_, ?_⟩
    · rw [Derivation.leibniz, Derivation.leibniz, pderiv_linear_xy_one, pderiv_linear_xy_zero,
        ih.1]
      simp only [smul_eq_mul, mul_one]
      ring
    · rw [Derivation.leibniz, pderiv_linear_xy_two, ih.2]
      simp

private lemma laplacian_linear_xy_pow {s : ℂ} (hs : s ^ 2 = -1) (k : ℕ) :
    MvPolynomial.laplacian
      ((MvPolynomial.X (0 : Fin 3) + MvPolynomial.C s * MvPolynomial.X (1 : Fin 3)) ^ k) = 0 := by
  set u : MvPolynomial (Fin 3) ℂ :=
    MvPolynomial.X (0 : Fin 3) + MvPolynomial.C s * MvPolynomial.X (1 : Fin 3)
  have huΔ : MvPolynomial.laplacian u = 0 :=
    (isHomogeneous_linear_xy s).laplacian_eq_zero_of_le_one le_rfl
  induction k with
  | zero =>
    rw [pow_zero]
    exact MvPolynomial.laplacian_C (1 : ℂ)
  | succ k ih =>
    rw [pow_succ', MvPolynomial.laplacian_mul, huΔ, ih, zero_mul, mul_zero, zero_add, add_zero]
    have hsum :
        ∑ i : Fin 3, MvPolynomial.pderiv i u * MvPolynomial.pderiv i (u ^ k) = 0 := by
      have hp := pderiv_linear_xy_pow s k
      rw [Fin.sum_univ_three, pderiv_linear_xy_zero, pderiv_linear_xy_one, pderiv_linear_xy_two,
        hp.1, hp.2]
      have hs' : (1 : MvPolynomial (Fin 3) ℂ) + MvPolynomial.C s * MvPolynomial.C s = 0 := by
        rw [← map_mul, ← sq, hs, map_neg, map_one, add_neg_cancel]
      calc
        1 * MvPolynomial.pderiv 0 (u ^ k) +
            MvPolynomial.C s * (MvPolynomial.C s * MvPolynomial.pderiv 0 (u ^ k)) + 0 * 0
          = (1 + MvPolynomial.C s * MvPolynomial.C s) * MvPolynomial.pderiv 0 (u ^ k) := by ring
        _ = 0 := by rw [hs', zero_mul]
    rw [hsum, mul_zero]

private lemma pderiv_X_two_pow_ne {i : Fin 3} (hi : i ≠ 2) (a : ℕ) :
    MvPolynomial.pderiv i (MvPolynomial.X (2 : Fin 3) ^ a : MvPolynomial (Fin 3) ℂ) = 0 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', Derivation.leibniz, ih, MvPolynomial.pderiv_X, Pi.single_eq_of_ne hi.symm]
    simp

private lemma pderiv_X_two_pow_two (a : ℕ) :
    MvPolynomial.pderiv (2 : Fin 3) (MvPolynomial.X (2 : Fin 3) ^ a : MvPolynomial (Fin 3) ℂ) =
      (a : ℂ) • (MvPolynomial.X (2 : Fin 3) ^ (a - 1) : MvPolynomial (Fin 3) ℂ) := by
  cases a with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel]
    induction n with
    | zero => simp [MvPolynomial.pderiv_X]
    | succ n ih =>
      rw [pow_succ', Derivation.leibniz, ih, MvPolynomial.pderiv_X, Pi.single_eq_same]
      simp only [smul_eq_mul, mul_one]
      rw [mul_smul_comm, ← pow_succ']
      conv_lhs => rhs; rw [← one_smul ℂ (MvPolynomial.X (2 : Fin 3) ^ (n + 1))]
      rw [← add_smul]
      congr 1
      push_cast
      ring

private lemma laplacian_X_two_pow (a : ℕ) :
    MvPolynomial.laplacian (MvPolynomial.X (2 : Fin 3) ^ a : MvPolynomial (Fin 3) ℂ) =
      ((a * (a - 1) : ℕ) : ℂ) •
        (MvPolynomial.X (2 : Fin 3) ^ (a - 2) : MvPolynomial (Fin 3) ℂ) := by
  rw [MvPolynomial.laplacian_apply, Fin.sum_univ_three]
  rw [pderiv_X_two_pow_ne (by decide), pderiv_X_two_pow_ne (by decide), map_zero, map_zero,
    zero_add, zero_add]
  rw [pderiv_X_two_pow_two, Derivation.map_smul, pderiv_X_two_pow_two, smul_smul, Nat.sub_sub]
  simp only [Nat.cast_mul]

private lemma laplacian_linear_xy_pow_mul_X_two_pow {s : ℂ} (hs : s ^ 2 = -1) (k a : ℕ) :
    let u : MvPolynomial (Fin 3) ℂ :=
      MvPolynomial.X (0 : Fin 3) + MvPolynomial.C s * MvPolynomial.X (1 : Fin 3)
    MvPolynomial.laplacian (u ^ k * MvPolynomial.X (2 : Fin 3) ^ a) =
      ((a * (a - 1) : ℕ) : ℂ) • (u ^ k * MvPolynomial.X (2 : Fin 3) ^ (a - 2)) := by
  intro u
  rw [MvPolynomial.laplacian_mul, laplacian_linear_xy_pow hs k, zero_mul, zero_add]
  have hcross :
      ∑ i : Fin 3, MvPolynomial.pderiv i (u ^ k) *
          MvPolynomial.pderiv i (MvPolynomial.X (2 : Fin 3) ^ a) = 0 := by
    rw [Fin.sum_univ_three, pderiv_X_two_pow_ne (by decide), pderiv_X_two_pow_ne (by decide),
      (pderiv_linear_xy_pow s k).2]
    simp
  rw [hcross, mul_zero, zero_add, laplacian_X_two_pow, mul_smul_comm]

private lemma laplacian_normSq_pow_mul_homog {h : MvPolynomial (Fin 3) ℂ} {d : ℕ}
    (hh : h.IsHomogeneous d) (j : ℕ) :
    MvPolynomial.laplacian (MvPolynomial.normSq (Fin 3) ℂ ^ j * h) =
      MvPolynomial.normSq (Fin 3) ℂ ^ j * MvPolynomial.laplacian h +
        ((2 * j * (2 * d + 2 * j + 1) : ℕ) : ℂ) •
          (MvPolynomial.normSq (Fin 3) ℂ ^ (j - 1) * h) := by
  induction j with
  | zero =>
    simp
  | succ j ih =>
    have hq : (MvPolynomial.normSq (Fin 3) ℂ ^ j * h).IsHomogeneous (2 * j + d) :=
      ((MvPolynomial.isHomogeneous_normSq (Fin 3) ℂ).pow j).mul hh
    conv_lhs => rw [pow_succ', mul_assoc, MvPolynomial.laplacian_normSq_mul hq, ih]
    simp only [Fintype.card_fin, Nat.add_sub_cancel]
    have hmul :
        MvPolynomial.normSq (Fin 3) ℂ *
            (MvPolynomial.normSq (Fin 3) ℂ ^ j * MvPolynomial.laplacian h +
              ((2 * j * (2 * d + 2 * j + 1) : ℕ) : ℂ) •
                (MvPolynomial.normSq (Fin 3) ℂ ^ (j - 1) * h)) =
          MvPolynomial.normSq (Fin 3) ℂ ^ (j + 1) * MvPolynomial.laplacian h +
            ((2 * j * (2 * d + 2 * j + 1) : ℕ) : ℂ) •
              (MvPolynomial.normSq (Fin 3) ℂ ^ j * h) := by
      rw [mul_add, ← mul_assoc, ← pow_succ', mul_smul_comm]
      cases j with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel]
        rw [← mul_assoc, ← pow_succ']
    rw [hmul, add_assoc]
    congr 1
    rw [← Nat.cast_smul_eq_nsmul ℂ, ← add_smul]
    congr 1
    push_cast
    ring

private lemma coeff_X_mul_derivative (p : Polynomial ℝ) (m : ℕ) :
    (Polynomial.X * Polynomial.derivative p).coeff m = (m : ℝ) * p.coeff m := by
  cases m with
  | zero =>
    simp
  | succ n =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
    push_cast
    ring

private lemma coeff_X_sq_mul_derivative_two (p : Polynomial ℝ) (m : ℕ) :
    (Polynomial.X ^ 2 * Polynomial.derivative^[2] p).coeff m =
      (m : ℝ) * ((m : ℝ) - 1) * p.coeff m := by
  rcases m with _ | _ | n
  · simp [sq, mul_assoc]
  · simp [sq, mul_assoc]
  · rw [Polynomial.coeff_X_pow_mul, Function.iterate_succ_apply', Function.iterate_one,
      Polynomial.coeff_derivative, Polynomial.coeff_derivative]
    push_cast
    ring

private lemma iterate_derivative_legendre_coeff_recurrence (ℓ k m : ℕ) :
    let q := Polynomial.derivative^[k] (Polynomial.legendre ℓ)
    ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * q.coeff (m + 2) +
        (((ℓ : ℝ) - k - m) * ((ℓ : ℝ) + k + m + 1)) * q.coeff m = 0 := by
  intro q
  have hode := congr_arg (fun p : Polynomial ℝ ↦ p.coeff m)
    (Polynomial.iterate_derivative_legendre_ode ℓ k)
  have h1 : Polynomial.derivative^[k + 1] (Polynomial.legendre ℓ) = Polynomial.derivative q := by
    simp [q, Function.iterate_succ_apply']
  have h2 : Polynomial.derivative^[k + 2] (Polynomial.legendre ℓ) =
      Polynomial.derivative^[2] q := by
    simp [q, Function.iterate_succ_apply']
  rw [h1, h2] at hode
  have hsub : ((1 - Polynomial.X ^ 2) * Polynomial.derivative^[2] q).coeff m =
      ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * q.coeff (m + 2) -
        (m : ℝ) * ((m : ℝ) - 1) * q.coeff m := by
    rw [sub_mul, one_mul, Polynomial.coeff_sub, coeff_X_sq_mul_derivative_two]
    rw [Function.iterate_succ_apply', Function.iterate_one, Polynomial.coeff_derivative,
      Polynomial.coeff_derivative]
    push_cast
    ring
  have hmid : (Polynomial.C (2 * ((k : ℝ) + 1)) * Polynomial.X * Polynomial.derivative q).coeff m =
      2 * ((k : ℝ) + 1) * (m : ℝ) * q.coeff m := by
    rw [mul_assoc, Polynomial.coeff_C_mul, coeff_X_mul_derivative]
    ring
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_zero] at hode
  rw [hsub, hmid] at hode
  linarith

/-- `standardHarmonicPoly ℓ r` belongs to the space of complex homogeneous harmonic polynomials
of degree `ℓ` in three variables. -/
theorem standardHarmonicPoly_mem_harmonicSubmodule (ℓ : ℕ) (r : ℤ) :
    standardHarmonicPoly ℓ r ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℂ ℓ := by
  rw [standardHarmonicPoly_def]
  set k := r.natAbs
  set s : ℂ := if 0 ≤ r then Complex.I else -Complex.I
  have hs : s ^ 2 = -1 := by
    by_cases hr : 0 ≤ r <;> simp [s, hr]
  have hu_eq :
      (if 0 ≤ r then
          MvPolynomial.X (0 : Fin 3) + MvPolynomial.C Complex.I * MvPolynomial.X (1 : Fin 3)
        else
          MvPolynomial.X (0 : Fin 3) - MvPolynomial.C Complex.I * MvPolynomial.X (1 : Fin 3)) =
        MvPolynomial.X (0 : Fin 3) + MvPolynomial.C s * MvPolynomial.X (1 : Fin 3) := by
    by_cases hr : 0 ≤ r
    · simp [s, hr]
    · simp [s, hr, sub_eq_add_neg]
  rw [hu_eq]
  set u : MvPolynomial (Fin 3) ℂ :=
    MvPolynomial.X (0 : Fin 3) + MvPolynomial.C s * MvPolynomial.X (1 : Fin 3)
  by_cases hk : k ≤ ℓ
  · simp only [hk, ↓reduceIte, MvPolynomial.mem_harmonicSubmodule_iff]
    set q := Polynomial.derivative^[k] (Polynomial.legendre ℓ)
    set M := (ℓ - k) / 2
    constructor
    · have huk : (u ^ k).IsHomogeneous k := by
        simpa [one_mul] using (isHomogeneous_linear_xy s).pow k
      have hsum :
          (∑ j ∈ Finset.range (M + 1),
              MvPolynomial.C ((q.coeff (ℓ - k - 2 * j) : ℝ) : ℂ) *
                MvPolynomial.X (2 : Fin 3) ^ (ℓ - k - 2 * j) *
                MvPolynomial.normSq (Fin 3) ℂ ^ j).IsHomogeneous (ℓ - k) := by
        apply MvPolynomial.IsHomogeneous.sum
        intro j hj
        have hjle : 2 * j ≤ ℓ - k := by
          have := Finset.mem_range.mp hj
          omega
        have h1 : (MvPolynomial.X (2 : Fin 3) ^ (ℓ - k - 2 * j) :
            MvPolynomial (Fin 3) ℂ).IsHomogeneous (ℓ - k - 2 * j) := by
          simpa [one_mul] using (MvPolynomial.isHomogeneous_X ℂ (2 : Fin 3)).pow (ℓ - k - 2 * j)
        have h2 : (MvPolynomial.normSq (Fin 3) ℂ ^ j).IsHomogeneous (2 * j) :=
          (MvPolynomial.isHomogeneous_normSq (Fin 3) ℂ).pow j
        have hsub {a b : ℕ} {q₀ : MvPolynomial (Fin 3) ℂ}
            (hq₀ : q₀.IsHomogeneous a) (h : a = b) : q₀.IsHomogeneous b := h ▸ hq₀
        have hdeg : (ℓ - k - 2 * j) + 2 * j = ℓ - k := by omega
        exact hsub ((h1.C_mul _).mul h2) hdeg
      have hsub {a b : ℕ} {q₀ : MvPolynomial (Fin 3) ℂ}
          (hq₀ : q₀.IsHomogeneous a) (h : a = b) : q₀.IsHomogeneous b := h ▸ hq₀
      have hdeg : k + (ℓ - k) = ℓ := by omega
      exact hsub (huk.mul hsum) hdeg
    · have hrew :
          u ^ k *
              ∑ j ∈ Finset.range (M + 1),
                MvPolynomial.C ((q.coeff (ℓ - k - 2 * j) : ℝ) : ℂ) *
                  MvPolynomial.X (2 : Fin 3) ^ (ℓ - k - 2 * j) *
                  MvPolynomial.normSq (Fin 3) ℂ ^ j =
            ∑ j ∈ Finset.range (M + 1),
              ((q.coeff (ℓ - k - 2 * j) : ℝ) : ℂ) •
                (MvPolynomial.normSq (Fin 3) ℂ ^ j *
                  (u ^ k * MvPolynomial.X (2 : Fin 3) ^ (ℓ - k - 2 * j))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
        ring
      rw [hrew, map_sum]
      have hterm :
          ∀ j ∈ Finset.range (M + 1),
            MvPolynomial.laplacian
                (((q.coeff (ℓ - k - 2 * j) : ℝ) : ℂ) •
                  (MvPolynomial.normSq (Fin 3) ℂ ^ j *
                    (u ^ k * MvPolynomial.X (2 : Fin 3) ^ (ℓ - k - 2 * j)))) =
              (((q.coeff (ℓ - k - 2 * j) *
                    (((ℓ - k - 2 * j) * ((ℓ - k - 2 * j) - 1) : ℕ) : ℝ)) : ℝ) : ℂ) •
                  (MvPolynomial.normSq (Fin 3) ℂ ^ j *
                    (u ^ k * MvPolynomial.X (2 : Fin 3) ^ (ℓ - k - 2 * j - 2))) +
                (((q.coeff (ℓ - k - 2 * j) *
                    ((2 * j * (2 * (k + (ℓ - k - 2 * j)) + 2 * j + 1) : ℕ) : ℝ)) : ℝ) : ℂ) •
                  (MvPolynomial.normSq (Fin 3) ℂ ^ (j - 1) *
                    (u ^ k * MvPolynomial.X (2 : Fin 3) ^ (ℓ - k - 2 * j))) := by
        intro j _
        set a := ℓ - k - 2 * j
        have hh : (u ^ k * MvPolynomial.X (2 : Fin 3) ^ a).IsHomogeneous (k + a) := by
          have huk : (u ^ k).IsHomogeneous k := by
            simpa [one_mul] using (isHomogeneous_linear_xy s).pow k
          have hxa : (MvPolynomial.X (2 : Fin 3) ^ a : MvPolynomial (Fin 3) ℂ).IsHomogeneous a := by
            simpa [one_mul] using (MvPolynomial.isHomogeneous_X ℂ (2 : Fin 3)).pow a
          exact huk.mul hxa
        rw [map_smul, laplacian_normSq_pow_mul_homog hh j,
          laplacian_linear_xy_pow_mul_X_two_pow hs k a, mul_smul_comm, smul_add, smul_smul,
          smul_smul]
        simp only [Complex.ofReal_mul, Complex.ofReal_natCast]
        rfl
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have hfirst :
          ∑ j ∈ Finset.range (M + 1),
              (((q.coeff (ℓ - k - 2 * j) *
                  (((ℓ - k - 2 * j) * ((ℓ - k - 2 * j) - 1) : ℕ) : ℝ)) : ℝ) : ℂ) •
                (MvPolynomial.normSq (Fin 3) ℂ ^ j *
                  (u ^ k * MvPolynomial.X (2 : Fin 3) ^ (ℓ - k - 2 * j - 2))) =
            ∑ j ∈ Finset.range M,
              (((q.coeff (ℓ - k - 2 * j) *
                  (((ℓ - k - 2 * j) * ((ℓ - k - 2 * j) - 1) : ℕ) : ℝ)) : ℝ) : ℂ) •
                (MvPolynomial.normSq (Fin 3) ℂ ^ j *
                  (u ^ k * MvPolynomial.X (2 : Fin 3) ^ (ℓ - k - 2 * j - 2))) := by
        rw [Finset.sum_range_succ]
        have hM : (ℓ - k - 2 * M) * ((ℓ - k - 2 * M) - 1) = 0 := by
          have : ℓ - k - 2 * M ≤ 1 := by omega
          interval_cases (ℓ - k - 2 * M) <;> rfl
        simp [hM]
      have hsecond :
          ∑ j ∈ Finset.range (M + 1),
              (((q.coeff (ℓ - k - 2 * j) *
                  ((2 * j * (2 * (k + (ℓ - k - 2 * j)) + 2 * j + 1) : ℕ) : ℝ)) : ℝ) : ℂ) •
                (MvPolynomial.normSq (Fin 3) ℂ ^ (j - 1) *
                  (u ^ k * MvPolynomial.X (2 : Fin 3) ^ (ℓ - k - 2 * j))) =
            ∑ j ∈ Finset.range M,
              (((q.coeff (ℓ - k - 2 * (j + 1)) *
                  ((2 * (j + 1) *
                      (2 * (k + (ℓ - k - 2 * (j + 1))) + 2 * (j + 1) + 1) : ℕ) : ℝ)) : ℝ) : ℂ) •
                (MvPolynomial.normSq (Fin 3) ℂ ^ j *
                  (u ^ k * MvPolynomial.X (2 : Fin 3) ^ (ℓ - k - 2 * (j + 1)))) := by
        rw [Finset.sum_range_succ']
        simp only [mul_zero, zero_mul, Nat.cast_zero, Complex.ofReal_zero, zero_smul, add_zero,
          Nat.add_sub_cancel]
      rw [hfirst, hsecond, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjlt : j < M := Finset.mem_range.mp hj
      set m := ℓ - k - 2 * (j + 1)
      have hm_le : k + m ≤ ℓ := by omega
      have h1 : ℓ - k - 2 * j = m + 2 := by omega
      have h2 : ℓ - k - 2 * j - 2 = m := by omega
      rw [h2, h1, ← add_smul]
      have hrec := iterate_derivative_legendre_coeff_recurrence ℓ k m
      have hcoeff :
          q.coeff (m + 2) * (((m + 2) * (m + 2 - 1) : ℕ) : ℝ) +
            q.coeff m * ((2 * (j + 1) * (2 * (k + m) + 2 * (j + 1) + 1) : ℕ) : ℝ) = 0 := by
        have hkm : (k : ℝ) + (m : ℝ) = (ℓ : ℝ) - 2 * ((j : ℝ) + 1) := by
          have : k + m + 2 * (j + 1) = ℓ := by omega
          have hcast : ((k + m + 2 * (j + 1) : ℕ) : ℝ) = (ℓ : ℝ) := by exact_mod_cast this
          push_cast at hcast
          linarith
        have hsub1 : m + 2 - 1 = m + 1 := by omega
        rw [hsub1]
        push_cast
        have hlin :
            ((m : ℝ) + 2) * ((m : ℝ) + 1) * q.coeff (m + 2) +
              ((ℓ : ℝ) - k - m) * ((ℓ : ℝ) + k + m + 1) * q.coeff m = 0 := by
          simpa [q] using hrec
        have hfactor :
            2 * ((j : ℝ) + 1) * (2 * ((k : ℝ) + m) + 2 * ((j : ℝ) + 1) + 1) =
              ((ℓ : ℝ) - k - m) * ((ℓ : ℝ) + k + m + 1) := by
          have h2j : 2 * ((j : ℝ) + 1) = (ℓ : ℝ) - k - m := by linarith
          rw [h2j]
          ring
        rw [hfactor]
        linarith
      rw [← Complex.ofReal_add, hcoeff, Complex.ofReal_zero, zero_smul]
  · simp only [hk, ↓reduceIte]
    exact Submodule.zero_mem _

/-! ### Real and imaginary parts of complex multivariate polynomials -/

/-- Coefficientwise real part of a complex multivariate polynomial. -/
noncomputable def polyRe {σ : Type*} (p : MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  ∑ s ∈ p.support, MvPolynomial.monomial s (p.coeff s).re

/-- Coefficientwise imaginary part of a complex multivariate polynomial. -/
noncomputable def polyIm {σ : Type*} (p : MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  ∑ s ∈ p.support, MvPolynomial.monomial s (p.coeff s).im

/-- Unfolding formula for `polyRe`. -/
theorem polyRe_def {σ : Type*} (p : MvPolynomial σ ℂ) :
    polyRe p = ∑ s ∈ p.support, MvPolynomial.monomial s (p.coeff s).re :=
  (rfl)

/-- Unfolding formula for `polyIm`. -/
theorem polyIm_def {σ : Type*} (p : MvPolynomial σ ℂ) :
    polyIm p = ∑ s ∈ p.support, MvPolynomial.monomial s (p.coeff s).im :=
  (rfl)

/-- The `d`-th coefficient of `polyRe p` is the real part of the `d`-th coefficient of `p`. -/
@[simp]
theorem coeff_polyRe {σ : Type*} (p : MvPolynomial σ ℂ) (d : σ →₀ ℕ) :
    (polyRe p).coeff d = (p.coeff d).re := by
  classical
  rw [polyRe_def, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hd : d ∈ p.support
  · rw [Finset.sum_eq_single d]
    · simp
    · intro s _ hsd
      simp [hsd]
    · intro h
      exact (h hd).elim
  · have hzero : p.coeff d = 0 := MvPolynomial.notMem_support_iff.mp hd
    rw [hzero, Complex.zero_re]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hsd : s ≠ d := fun h ↦ hd (h ▸ hs)
    simp [hsd]

/-- The `d`-th coefficient of `polyIm p` is the imaginary part of the `d`-th coefficient of `p`. -/
@[simp]
theorem coeff_polyIm {σ : Type*} (p : MvPolynomial σ ℂ) (d : σ →₀ ℕ) :
    (polyIm p).coeff d = (p.coeff d).im := by
  classical
  rw [polyIm_def, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hd : d ∈ p.support
  · rw [Finset.sum_eq_single d]
    · simp
    · intro s _ hsd
      simp [hsd]
    · intro h
      exact (h hd).elim
  · have hzero : p.coeff d = 0 := MvPolynomial.notMem_support_iff.mp hd
    rw [hzero, Complex.zero_im]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hsd : s ≠ d := fun h ↦ hd (h ▸ hs)
    simp [hsd]

@[simp]
private lemma polyRe_zero {σ : Type*} : polyRe (0 : MvPolynomial σ ℂ) = 0 := by
  ext d
  simp

@[simp]
private lemma polyIm_zero {σ : Type*} : polyIm (0 : MvPolynomial σ ℂ) = 0 := by
  ext d
  simp

private lemma polyRe_sum {σ ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℂ) :
    polyRe (∑ i ∈ s, f i) = ∑ i ∈ s, polyRe (f i) := by
  ext d
  simp

private lemma polyIm_sum {σ ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℂ) :
    polyIm (∑ i ∈ s, f i) = ∑ i ∈ s, polyIm (f i) := by
  ext d
  simp

private lemma pderiv_polyRe {σ : Type*} (i : σ) (p : MvPolynomial σ ℂ) :
    MvPolynomial.pderiv i (polyRe p) = polyRe (MvPolynomial.pderiv i p) := by
  ext d
  simp [MvPolynomial.coeff_pderiv]

private lemma pderiv_polyIm {σ : Type*} (i : σ) (p : MvPolynomial σ ℂ) :
    MvPolynomial.pderiv i (polyIm p) = polyIm (MvPolynomial.pderiv i p) := by
  ext d
  simp [MvPolynomial.coeff_pderiv]

private lemma laplacian_polyRe {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℂ) :
    MvPolynomial.laplacian (polyRe p) = polyRe (MvPolynomial.laplacian p) := by
  rw [MvPolynomial.laplacian_apply, MvPolynomial.laplacian_apply, polyRe_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pderiv_polyRe, pderiv_polyRe]

private lemma laplacian_polyIm {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℂ) :
    MvPolynomial.laplacian (polyIm p) = polyIm (MvPolynomial.laplacian p) := by
  rw [MvPolynomial.laplacian_apply, MvPolynomial.laplacian_apply, polyIm_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pderiv_polyIm, pderiv_polyIm]

/-- Evaluation of `polyRe p` at a real point equals the real part of evaluating `p` there. -/
theorem eval_polyRe {σ : Type*} (p : MvPolynomial σ ℂ) (x : σ → ℝ) :
    MvPolynomial.eval x (polyRe p) = (MvPolynomial.eval (fun i ↦ (x i : ℂ)) p).re := by
  conv_rhs => rw [MvPolynomial.as_sum p]
  rw [polyRe_def, map_sum, map_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
  have hprod : (s.prod fun i e ↦ (x i : ℂ) ^ e) = ((s.prod fun i e ↦ x i ^ e : ℝ) : ℂ) := by
    simp only [Finsupp.prod]
    push_cast
    rfl
  rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

/-- Evaluation of `polyIm p` at a real point equals the imaginary part of evaluating `p` there. -/
theorem eval_polyIm {σ : Type*} (p : MvPolynomial σ ℂ) (x : σ → ℝ) :
    MvPolynomial.eval x (polyIm p) = (MvPolynomial.eval (fun i ↦ (x i : ℂ)) p).im := by
  conv_rhs => rw [MvPolynomial.as_sum p]
  rw [polyIm_def, map_sum, map_sum, Complex.im_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
  have hprod : (s.prod fun i e ↦ (x i : ℂ) ^ e) = ((s.prod fun i e ↦ x i ^ e : ℝ) : ℂ) := by
    simp only [Finsupp.prod]
    push_cast
    rfl
  rw [hprod, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]

/-- The real part of a complex homogeneous harmonic polynomial is real homogeneous harmonic. -/
theorem polyRe_mem_harmonicSubmodule {σ : Type*} [Fintype σ] {p : MvPolynomial σ ℂ} {d : ℕ}
    (hp : p ∈ MvPolynomial.harmonicSubmodule σ ℂ d) :
    polyRe p ∈ MvPolynomial.harmonicSubmodule σ ℝ d := by
  rw [MvPolynomial.mem_harmonicSubmodule_iff] at hp ⊢
  refine ⟨?_, ?_⟩
  · intro s hs
    apply hp.1
    intro hzero
    exact hs (by rw [coeff_polyRe, hzero, Complex.zero_re])
  · rw [laplacian_polyRe, hp.2, polyRe_zero]

/-- The imaginary part of a complex homogeneous harmonic polynomial is real homogeneous harmonic. -/
theorem polyIm_mem_harmonicSubmodule {σ : Type*} [Fintype σ] {p : MvPolynomial σ ℂ} {d : ℕ}
    (hp : p ∈ MvPolynomial.harmonicSubmodule σ ℂ d) :
    polyIm p ∈ MvPolynomial.harmonicSubmodule σ ℝ d := by
  rw [MvPolynomial.mem_harmonicSubmodule_iff] at hp ⊢
  refine ⟨?_, ?_⟩
  · intro s hs
    apply hp.1
    intro hzero
    exact hs (by rw [coeff_polyIm, hzero, Complex.zero_im])
  · rw [laplacian_polyIm, hp.2, polyIm_zero]

/-- Real part of `standardHarmonicPoly ℓ r`. -/
noncomputable def standardHarmonicPolyRe (ℓ : ℕ) (r : ℤ) : MvPolynomial (Fin 3) ℝ :=
  polyRe (standardHarmonicPoly ℓ r)

/-- Imaginary part of `standardHarmonicPoly ℓ r`. -/
noncomputable def standardHarmonicPolyIm (ℓ : ℕ) (r : ℤ) : MvPolynomial (Fin 3) ℝ :=
  polyIm (standardHarmonicPoly ℓ r)

/-- Unfolding formula for `standardHarmonicPolyRe`. -/
theorem standardHarmonicPolyRe_def (ℓ : ℕ) (r : ℤ) :
    standardHarmonicPolyRe ℓ r = polyRe (standardHarmonicPoly ℓ r) :=
  (rfl)

/-- Unfolding formula for `standardHarmonicPolyIm`. -/
theorem standardHarmonicPolyIm_def (ℓ : ℕ) (r : ℤ) :
    standardHarmonicPolyIm ℓ r = polyIm (standardHarmonicPoly ℓ r) :=
  (rfl)

/-- `standardHarmonicPolyRe ℓ r` is a real homogeneous harmonic polynomial of degree `ℓ`. -/
theorem standardHarmonicPolyRe_mem_harmonicSubmodule (ℓ : ℕ) (r : ℤ) :
    standardHarmonicPolyRe ℓ r ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℝ ℓ :=
  polyRe_mem_harmonicSubmodule (standardHarmonicPoly_mem_harmonicSubmodule ℓ r)

/-- `standardHarmonicPolyIm ℓ r` is a real homogeneous harmonic polynomial of degree `ℓ`. -/
theorem standardHarmonicPolyIm_mem_harmonicSubmodule (ℓ : ℕ) (r : ℤ) :
    standardHarmonicPolyIm ℓ r ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℝ ℓ :=
  polyIm_mem_harmonicSubmodule (standardHarmonicPoly_mem_harmonicSubmodule ℓ r)

/-- Evaluation of `standardHarmonicPolyRe ℓ r` at a real point equals the real part of evaluating
`standardHarmonicPoly ℓ r` at that point. -/
theorem eval_standardHarmonicPolyRe (ℓ : ℕ) (r : ℤ) (x : Fin 3 → ℝ) :
    MvPolynomial.eval x (standardHarmonicPolyRe ℓ r) =
      (MvPolynomial.eval (fun i ↦ (x i : ℂ)) (standardHarmonicPoly ℓ r)).re :=
  eval_polyRe (standardHarmonicPoly ℓ r) x

/-- Evaluation of `standardHarmonicPolyIm ℓ r` at a real point equals the imaginary part of
evaluating `standardHarmonicPoly ℓ r` at that point. -/
theorem eval_standardHarmonicPolyIm (ℓ : ℕ) (r : ℤ) (x : Fin 3 → ℝ) :
    MvPolynomial.eval x (standardHarmonicPolyIm ℓ r) =
      (MvPolynomial.eval (fun i ↦ (x i : ℂ)) (standardHarmonicPoly ℓ r)).im :=
  eval_polyIm (standardHarmonicPoly ℓ r) x

/-- At any real point `x : Fin 3 → ℝ`, `standardHarmonicPoly ℓ r` decomposes into its real and
imaginary polynomial parts. -/
theorem eval_standardHarmonicPoly_eq_re_add_I_mul_im (ℓ : ℕ) (r : ℤ) (x : Fin 3 → ℝ) :
    MvPolynomial.eval (fun i ↦ (x i : ℂ)) (standardHarmonicPoly ℓ r) =
      (MvPolynomial.eval x (standardHarmonicPolyRe ℓ r) : ℂ) +
        Complex.I * (MvPolynomial.eval x (standardHarmonicPolyIm ℓ r) : ℂ) := by
  rw [eval_standardHarmonicPolyRe, eval_standardHarmonicPolyIm, mul_comm Complex.I,
    Complex.re_add_im]

/-! ### Part 3: Spherical-coordinate and equator evaluation -/

private lemma natDegree_iterate_derivative_le (p : Polynomial ℝ) (k : ℕ) :
    (Polynomial.derivative^[k] p).natDegree ≤ p.natDegree - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hle := Polynomial.natDegree_derivative_le (Polynomial.derivative^[k] p)
    omega

private lemma coeff_comp_neg_X (p : Polynomial ℝ) (m : ℕ) :
    (p.comp (-Polynomial.X)).coeff m = (-1 : ℝ) ^ m * p.coeff m := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [Polynomial.add_comp, hp, hq, mul_add]
  | monomial n a =>
    rw [Polynomial.monomial_comp, neg_pow]
    have hmul :
        Polynomial.C a * ((-1 : Polynomial ℝ) ^ n * Polynomial.X ^ n) =
          Polynomial.C (a * (-1 : ℝ) ^ n) * Polynomial.X ^ n := by
      simp [← mul_assoc]
    rw [hmul, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
    by_cases h : m = n
    · subst h; simp [mul_comm]
    · simp [h]

private lemma iterate_derivative_legendre_coeff_eq_zero_of_odd {ℓ k m : ℕ}
    (hodd : Odd (ℓ + k + m)) :
    (Polynomial.derivative^[k] (Polynomial.legendre ℓ)).coeff m = 0 := by
  have h := congr_arg (fun p : Polynomial ℝ ↦ p.coeff m)
    (Polynomial.iterate_derivative_legendre_comp_neg ℓ k)
  rw [coeff_comp_neg_X, Polynomial.coeff_C_mul] at h
  have hsign : (-1 : ℝ) ^ m = -((-1 : ℝ) ^ (ℓ + k)) := by
    have hp := hodd.neg_one_pow (α := ℝ)
    rw [pow_add] at hp
    have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    have h1 := congr_arg (· * (-1 : ℝ) ^ m) hp
    rw [mul_assoc, hsq, mul_one, neg_one_mul] at h1
    linarith
  rw [hsign] at h
  have hnz : (-1 : ℝ) ^ (ℓ + k) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hzero :
      2 * ((-1 : ℝ) ^ (ℓ + k) * (Polynomial.derivative^[k] (Polynomial.legendre ℓ)).coeff m) =
        0 := by linarith
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (by norm_num))).resolve_left hnz

private lemma iterate_derivative_legendre_eval_eq_sum_even_steps {ℓ k : ℕ} (hk : k ≤ ℓ) (t : ℝ) :
    (Polynomial.derivative^[k] (Polynomial.legendre ℓ)).eval t =
      ∑ j ∈ Finset.range ((ℓ - k) / 2 + 1),
        (Polynomial.derivative^[k] (Polynomial.legendre ℓ)).coeff (ℓ - k - 2 * j) *
          t ^ (ℓ - k - 2 * j) := by
  set q := Polynomial.derivative^[k] (Polynomial.legendre ℓ)
  have hdeg : q.natDegree < ℓ - k + 1 := by
    have h1 : q.natDegree ≤ (Polynomial.legendre ℓ).natDegree - k :=
      natDegree_iterate_derivative_le (Polynomial.legendre ℓ) k
    rw [Polynomial.natDegree_legendre] at h1
    omega
  rw [Polynomial.eval_eq_sum_range' hdeg]
  have hfilt :
      ∑ m ∈ Finset.range (ℓ - k + 1), q.coeff m * t ^ m =
        ∑ m ∈ (Finset.range (ℓ - k + 1)).filter (fun m ↦ Even (ℓ - k - m)),
          q.coeff m * t ^ m := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun m hm hm' ↦ ?_
    have hmle : m ≤ ℓ - k := by
      have := Finset.mem_range.mp hm
      omega
    have hneven : ¬ Even (ℓ - k - m) := fun hev ↦ hm' (Finset.mem_filter.mpr ⟨hm, hev⟩)
    have hodd : Odd (ℓ + k + m) := by
      obtain ⟨u, hu⟩ := Nat.not_even_iff_odd.mp hneven
      exact ⟨u + k + m, by omega⟩
    rw [iterate_derivative_legendre_coeff_eq_zero_of_odd hodd, zero_mul]
  rw [hfilt]
  symm
  refine Finset.sum_nbij' (fun j ↦ ℓ - k - 2 * j) (fun m ↦ (ℓ - k - m) / 2)
    ?_ ?_ ?_ ?_ ?_
  · intro j hj
    have hjle : 2 * j ≤ ℓ - k := by
      have := Finset.mem_range.mp hj
      omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨j, by omega⟩⟩
  · intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hmr, ⟨u, hu⟩⟩
    have hmle : m ≤ ℓ - k := by
      have := Finset.mem_range.mp hmr
      omega
    exact Finset.mem_range.mpr (by omega)
  · intro j hj
    have hjle : 2 * j ≤ ℓ - k := by
      have := Finset.mem_range.mp hj
      omega
    omega
  · intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hmr, ⟨u, hu⟩⟩
    have hmle : m ≤ ℓ - k := by
      have := Finset.mem_range.mp hmr
      omega
    omega
  · intro j _
    rfl

private lemma eval_normSq_spherical (θ φ : ℝ) :
    MvPolynomial.eval
        ![((Real.sin φ * Real.cos θ : ℝ) : ℂ), ((Real.sin φ * Real.sin θ : ℝ) : ℂ),
          ((Real.cos φ : ℝ) : ℂ)]
        (MvPolynomial.normSq (Fin 3) ℂ) = 1 := by
  rw [MvPolynomial.eval_normSq, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hreal :
      (Real.sin φ * Real.cos θ) ^ 2 + (Real.sin φ * Real.sin θ) ^ 2 + Real.cos φ ^ 2 = 1 := by
    have h1 := Real.sin_sq_add_cos_sq θ
    have h2 := Real.sin_sq_add_cos_sq φ
    nlinarith
  exact_mod_cast hreal

private lemma eval_linear_xy_pow_spherical (r : ℤ) (θ φ : ℝ) :
    let u : MvPolynomial (Fin 3) ℂ :=
      if 0 ≤ r then
        MvPolynomial.X (0 : Fin 3) + MvPolynomial.C Complex.I * MvPolynomial.X (1 : Fin 3)
      else
        MvPolynomial.X (0 : Fin 3) - MvPolynomial.C Complex.I * MvPolynomial.X (1 : Fin 3)
    MvPolynomial.eval
        ![((Real.sin φ * Real.cos θ : ℝ) : ℂ), ((Real.sin φ * Real.sin θ : ℝ) : ℂ),
          ((Real.cos φ : ℝ) : ℂ)]
        (u ^ r.natAbs) =
      ((Real.sin φ : ℝ) : ℂ) ^ r.natAbs * Complex.exp (Complex.I * (r : ℂ) * (θ : ℂ)) := by
  intro u
  rw [map_pow]
  rcases le_or_gt 0 r with hr | hr
  · have hu :
        MvPolynomial.eval
            ![((Real.sin φ * Real.cos θ : ℝ) : ℂ), ((Real.sin φ * Real.sin θ : ℝ) : ℂ),
              ((Real.cos φ : ℝ) : ℂ)] u =
          ((Real.sin φ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
      simp only [u, hr, ↓reduceIte, map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
        Matrix.cons_val_zero, Matrix.cons_val_one, Complex.exp_mul_I, Complex.ofReal_mul,
        Complex.ofReal_cos, Complex.ofReal_sin]
      ring
    rw [hu, mul_pow, ← Complex.exp_nat_mul]
    congr 2
    have hnat : ((r.natAbs : ℕ) : ℂ) = (r : ℂ) := by
      rw [← Int.cast_natCast (R := ℂ), Int.natAbs_of_nonneg hr]
    rw [hnat]
    ring
  · have hu :
        MvPolynomial.eval
            ![((Real.sin φ * Real.cos θ : ℝ) : ℂ), ((Real.sin φ * Real.sin θ : ℝ) : ℂ),
              ((Real.cos φ : ℝ) : ℂ)] u =
          ((Real.sin φ : ℝ) : ℂ) * Complex.exp ((-(θ : ℂ)) * Complex.I) := by
      simp only [u, not_le_of_gt hr, ↓reduceIte, map_sub, map_mul, MvPolynomial.eval_X,
        MvPolynomial.eval_C, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.exp_mul_I,
        Complex.cos_neg, Complex.sin_neg, Complex.ofReal_mul, Complex.ofReal_cos,
        Complex.ofReal_sin]
      ring
    rw [hu, mul_pow, ← Complex.exp_nat_mul]
    congr 2
    have hnat : -((r.natAbs : ℕ) : ℂ) = (r : ℂ) := by
      have : -(r.natAbs : ℤ) = r := by omega
      exact_mod_cast this
    calc
      ((r.natAbs : ℕ) : ℂ) * (-(θ : ℂ) * Complex.I)
        = Complex.I * (-((r.natAbs : ℕ) : ℂ)) * (θ : ℂ) := by ring
      _ = Complex.I * (r : ℂ) * (θ : ℂ) := by rw [hnat]

/-- Spherical-coordinate evaluation of `standardHarmonicPoly ℓ r`. -/
theorem eval_standardHarmonicPoly_spherical {ℓ : ℕ} {r : ℤ} (hr : r.natAbs ≤ ℓ) (θ φ : ℝ) :
    MvPolynomial.eval
        ![((Real.sin φ * Real.cos θ : ℝ) : ℂ), ((Real.sin φ * Real.sin θ : ℝ) : ℂ),
          ((Real.cos φ : ℝ) : ℂ)]
        (standardHarmonicPoly ℓ r) =
      ((Real.sin φ : ℝ) : ℂ) ^ r.natAbs * Complex.exp (Complex.I * (r : ℂ) * (θ : ℂ)) *
        (((Polynomial.derivative^[r.natAbs] (Polynomial.legendre ℓ)).eval (Real.cos φ) : ℝ) :
          ℂ) := by
  rw [standardHarmonicPoly_def]
  simp only [hr, ↓reduceIte, map_mul]
  rw [eval_linear_xy_pow_spherical r θ φ]
  congr 1
  rw [map_sum]
  have hterm :
      ∀ j ∈ Finset.range ((ℓ - r.natAbs) / 2 + 1),
        MvPolynomial.eval
            ![((Real.sin φ * Real.cos θ : ℝ) : ℂ), ((Real.sin φ * Real.sin θ : ℝ) : ℂ),
              ((Real.cos φ : ℝ) : ℂ)]
            (MvPolynomial.C
                ((((Polynomial.derivative^[r.natAbs] (Polynomial.legendre ℓ)).coeff
                    (ℓ - r.natAbs - 2 * j)) : ℝ) : ℂ) *
              MvPolynomial.X (2 : Fin 3) ^ (ℓ - r.natAbs - 2 * j) *
              MvPolynomial.normSq (Fin 3) ℂ ^ j) =
          ((((Polynomial.derivative^[r.natAbs] (Polynomial.legendre ℓ)).coeff
                (ℓ - r.natAbs - 2 * j)) *
              Real.cos φ ^ (ℓ - r.natAbs - 2 * j) : ℝ) : ℂ) := by
    intro j _
    simp only [map_mul, map_pow]
    rw [eval_normSq_spherical]
    simp only [MvPolynomial.eval_C, MvPolynomial.eval_X, one_pow, mul_one, Matrix.cons_val,
      Complex.ofReal_mul, Complex.ofReal_pow]
  rw [Finset.sum_congr rfl hterm, ← Complex.ofReal_sum,
    ← iterate_derivative_legendre_eval_eq_sum_even_steps hr (Real.cos φ)]

/-- On the unit sphere in standard spherical coordinates `(θ, φ)` with `φ ∈ [0, π]`, the standard
spherical harmonic `SphericalHarmonic.sphericalHarmonic ℓ r θ φ` equals an explicit nonzero real
multiple of `standardHarmonicPoly ℓ r`. -/
theorem sphericalHarmonic_eq_const_mul_eval_standardHarmonicPoly {ℓ : ℕ} {r : ℤ}
    (hr : r.natAbs ≤ ℓ) (θ : ℝ) {φ : ℝ} (hφ : φ ∈ Set.Icc 0 Real.pi) :
    SphericalHarmonic.sphericalHarmonic ℓ r θ φ =
      ((SphericalHarmonic.normFactor ℓ r *
          (if 0 ≤ r then (-1 : ℝ) ^ r.natAbs
            else ((ℓ - r.natAbs).factorial : ℝ) / ((ℓ + r.natAbs).factorial : ℝ)) : ℝ) : ℂ) *
        MvPolynomial.eval
          ![((Real.sin φ * Real.cos θ : ℝ) : ℂ), ((Real.sin φ * Real.sin θ : ℝ) : ℂ),
            ((Real.cos φ : ℝ) : ℂ)]
          (standardHarmonicPoly ℓ r) := by
  rw [SphericalHarmonic.sphericalHarmonic_def, Real.assocLegendre_cos ℓ r hφ,
    eval_standardHarmonicPoly_spherical hr θ φ]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow]
  ring

/-- Evaluation of `standardHarmonicPoly ℓ r` along the equator `(cos θ, sin θ, 0)`. -/
theorem eval_standardHarmonicPoly_equator {ℓ : ℕ} {r : ℤ} (hr : r.natAbs ≤ ℓ) (θ : ℝ) :
    MvPolynomial.eval ![((Real.cos θ : ℝ) : ℂ), ((Real.sin θ : ℝ) : ℂ), 0]
        (standardHarmonicPoly ℓ r) =
      (((Polynomial.derivative^[r.natAbs] (Polynomial.legendre ℓ)).eval 0 : ℝ) : ℂ) *
        Complex.exp (Complex.I * (r : ℂ) * (θ : ℂ)) := by
  have h := eval_standardHarmonicPoly_spherical hr θ (Real.pi / 2)
  rw [Real.sin_pi_div_two, Real.cos_pi_div_two] at h
  simp only [one_mul, Complex.ofReal_one, Complex.ofReal_zero, one_pow] at h
  rw [h, mul_comm]

/-- Restriction of the standard spherical harmonic `Y_ℓ^r` to the equator `φ = π / 2`. -/
theorem sphericalHarmonic_equator (ℓ : ℕ) (r : ℤ) (θ : ℝ) :
    SphericalHarmonic.sphericalHarmonic ℓ r θ (Real.pi / 2) =
      ((SphericalHarmonic.normFactor ℓ r * Real.assocLegendre ℓ r 0 : ℝ) : ℂ) *
        Complex.exp (Complex.I * (r : ℂ) * (θ : ℂ)) := by
  rw [SphericalHarmonic.sphericalHarmonic_def, Real.cos_pi_div_two]

/-- The equator amplitude `normFactor ℓ r * assocLegendre ℓ r 0` of `Y_ℓ^r` is nonzero if and
only if `|r| ≤ ℓ` and `ℓ - |r|` is even. -/
theorem normFactor_mul_assocLegendre_zero_ne_zero_iff (ℓ : ℕ) (r : ℤ) :
    SphericalHarmonic.normFactor ℓ r * Real.assocLegendre ℓ r 0 ≠ 0 ↔
      r.natAbs ≤ ℓ ∧ Even (ℓ - r.natAbs) := by
  constructor
  · intro hne
    exact (assocLegendre_zero_ne_zero_iff ℓ r).mp (mul_ne_zero_iff.mp hne).2
  · intro h
    have habs : |r| ≤ (ℓ : ℤ) := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h.1
    exact mul_ne_zero (SphericalHarmonic.normFactor_pos habs).ne'
      ((assocLegendre_zero_ne_zero_iff ℓ r).mpr h)

end Papers.arxiv_2609_27192
