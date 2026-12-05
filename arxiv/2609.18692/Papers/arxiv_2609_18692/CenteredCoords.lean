module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Vinciguerra, "An Operator Approach
   to Register Programs for Catalytic Computing", arXiv:2609.18692,
   https://arxiv.org/abs/2609.18692. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18692.FourDerivations
public import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Centered Coordinates and the Transgression Operator

This module formalizes the centered-coordinate equivalence, potential space `𝒱_a`,
and integral representation `T_map = K_op` from Section 4.2 of `arXiv:2609.18692`.
-/

namespace Papers.arxiv_2609_18692

open scoped BigOperators Polynomial

public section CenteredCoords

variable (K : Type*) [Field K] [CharZero K]

/-! ### Auxiliary polynomial coefficient lemmas -/

omit [CharZero K] in
private theorem coeff_X_add_C_pow_self {R : Type*} [CommRing R] (c : R) (n : ℕ) :
    ((Polynomial.X + Polynomial.C c) ^ n).coeff n = 1 := by
  rw [add_pow, poly_coeff_sum, Finset.sum_eq_single n]
  · simp [Polynomial.coeff_X_pow]
  · intro m hm hne
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [← Polynomial.C_pow, ← map_natCast Polynomial.C,
      show Polynomial.X ^ m * Polynomial.C (c ^ (n - m)) * Polynomial.C (n.choose m : R) =
        Polynomial.C (c ^ (n - m) * (n.choose m : R)) * Polynomial.X ^ m by
          simp only [map_mul]; ring,
      Polynomial.coeff_C_mul_X_pow]
    simp [Ne.symm hne]
  · intro h; simp only [Finset.mem_range, not_lt] at h; omega

omit [CharZero K] in
private theorem coeff_X_add_C_pow_of_gt {R : Type*} [CommRing R] (c : R) {n m : ℕ} (h : n < m) :
    ((Polynomial.X + Polynomial.C c) ^ n).coeff m = 0 := by
  rw [add_pow, poly_coeff_sum]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [← Polynomial.C_pow, ← map_natCast Polynomial.C,
    show Polynomial.X ^ k * Polynomial.C (c ^ (n - k)) * Polynomial.C (n.choose k : R) =
      Polynomial.C (c ^ (n - k) * (n.choose k : R)) * Polynomial.X ^ k by
        simp only [map_mul]; ring,
    Polynomial.coeff_C_mul_X_pow]
  simp [show m ≠ k by omega]

omit [CharZero K] in
private theorem coeff_C_mul_X_add_C_pow_of_gt {R : Type*} [CommRing R] (r c : R) {n m : ℕ}
    (h : n < m) : (Polynomial.C r * (Polynomial.X + Polynomial.C c) ^ n).coeff m = 0 := by
  rw [Polynomial.coeff_C_mul, coeff_X_add_C_pow_of_gt c h, mul_zero]

omit [CharZero K] in
private theorem polyMapAdd_deriv_mul {A : Type*} [CommRing A] [Algebra K A]
    (δ : Derivation K A A) (p q : Polynomial A) :
    polyMapAdd δ.toAddMonoidHom (p * q) =
      polyMapAdd δ.toAddMonoidHom p * q + p * polyMapAdd δ.toAddMonoidHom q := by
  refine poly_ext fun n => ?_
  rw [coeff_polyMapAdd, Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul,
    Polynomial.coeff_mul, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij _ => ?_
  simp only [coeff_polyMapAdd]
  change δ (p.coeff ij.1 * q.coeff ij.2) =
    δ (p.coeff ij.1) * q.coeff ij.2 + p.coeff ij.1 * δ (q.coeff ij.2)
  rw [δ.leibniz]
  simp [smul_eq_mul, add_comm, mul_comm]

omit [CharZero K] in
private theorem polyMapAdd_deriv_pow {A : Type*} [CommRing A] [Algebra K A]
    (δ : Derivation K A A) (p : Polynomial A) (k : ℕ) :
    polyMapAdd δ.toAddMonoidHom (p ^ k) =
      Polynomial.C (k : A) * p ^ (k - 1) * polyMapAdd δ.toAddMonoidHom p := by
  induction k with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, map_zero, zero_mul]
    refine poly_ext fun n => ?_
    rw [coeff_polyMapAdd, Polynomial.coeff_one, Polynomial.coeff_zero]
    split_ifs
    · exact δ.map_one_eq_zero
    · exact map_zero δ
  | succ k ih =>
    rw [pow_succ, polyMapAdd_deriv_mul, ih]
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_one]
      ring

/-! ### Centered coordinates and the potential space `𝒱_a` (Section 4.2) -/

/-- The centered monic polynomial `C(v) = v^a + ∑_{j ≥ 1} c_{j+1} v^{a - 1 - j}` in
`Polynomial (MvPolynomial (Fin a) K)`, where `X 0` represents `h` and `X j` (`j ≥ 1`) represents
`c_{j+1}`. -/
noncomputable def centeredStatePoly (a : ℕ) : Polynomial (MvPolynomial (Fin a) K) :=
  Polynomial.X ^ a +
    ∑ j : Fin a,
      if j.1 = 0 then 0 else Polynomial.C (MvPolynomial.X j) * Polynomial.X ^ (a - 1 - j.1)

omit [CharZero K] in
theorem coeff_centeredStatePoly_of_lt (a k : ℕ) (hk : k < a) :
    (centeredStatePoly K a).coeff k =
      if k = a - 1 then 0 else MvPolynomial.X ⟨a - 1 - k, by omega⟩ := by
  classical
  unfold centeredStatePoly
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow,
    show (if k = a then (1 : MvPolynomial (Fin a) K) else 0) = 0 by simp [show k ≠ a by omega],
    zero_add, poly_coeff_sum]
  rw [Finset.sum_eq_single (⟨a - 1 - k, by omega⟩ : Fin a)]
  · by_cases htop : k = a - 1
    · simp [htop]
    · have hne0 : a - 1 - k ≠ 0 := by omega
      have hkeq : a - 1 - (a - 1 - k) = k := by omega
      rw [show (if k = a - 1 then (0 : MvPolynomial (Fin a) K) else
          MvPolynomial.X ⟨a - 1 - k, by omega⟩) = MvPolynomial.X ⟨a - 1 - k, by omega⟩ by
            simp [htop]]
      rw [show (if (⟨a - 1 - k, by omega⟩ : Fin a).1 = 0 then
          (0 : Polynomial (MvPolynomial (Fin a) K)) else
          Polynomial.C (MvPolynomial.X ⟨a - 1 - k, by omega⟩) *
            Polynomial.X ^ (a - 1 - (a - 1 - k))) =
          Polynomial.C (MvPolynomial.X ⟨a - 1 - k, by omega⟩) *
            Polynomial.X ^ k by simp [hne0, hkeq]]
      rw [Polynomial.coeff_C_mul_X_pow]; simp
  · intro j _ hj
    split_ifs with h0
    · simp
    · rw [Polynomial.coeff_C_mul_X_pow]
      have hne : k ≠ a - 1 - j.1 := by intro heq; apply hj; ext; dsimp; omega
      simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

omit [CharZero K] in
theorem coeff_centeredStatePoly_self (a : ℕ) : (centeredStatePoly K a).coeff a = 1 := by
  unfold centeredStatePoly
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow,
    show (if a = a then (1 : MvPolynomial (Fin a) K) else 0) = 1 by simp, poly_coeff_sum]
  have h0 : ∑ j : Fin a, (if j.1 = 0 then (0 : Polynomial (MvPolynomial (Fin a) K))
      else Polynomial.C (MvPolynomial.X j) * Polynomial.X ^ (a - 1 - j.1)).coeff a = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs
    · simp
    · rw [Polynomial.coeff_C_mul_X_pow]; simp [show a ≠ a - 1 - j.1 by omega]
  rw [h0, add_zero]

omit [CharZero K] in
theorem coeff_centeredStatePoly_of_gt (a k : ℕ) (hk : a < k) :
    (centeredStatePoly K a).coeff k = 0 := by
  unfold centeredStatePoly
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow,
    show (if k = a then (1 : MvPolynomial (Fin a) K) else 0) = 0 by simp [show k ≠ a by omega],
    zero_add, poly_coeff_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  split_ifs
  · simp
  · rw [Polynomial.coeff_C_mul_X_pow]; simp [show k ≠ a - 1 - j.1 by omega]

/-- The monic polynomial `P_0(u) = C(u - h)` expressed in centered coordinates
`(h, c_2, …, c_a)`. -/
noncomputable def centeredToMonicPoly (a : ℕ) (ha : 1 ≤ a) :
    Polynomial (MvPolynomial (Fin a) K) :=
  (centeredStatePoly K a).comp (Polynomial.X - Polynomial.C (MvPolynomial.X ⟨0, by omega⟩))

/-- Forward coordinate map `y_j ↦ coeff_{a - 1 - j}(C(u - h))` sending polynomials in `(y_1,…,y_a)`
to polynomials in `(h, c_2, …, c_a)`. -/
noncomputable def yToCenteredHom (a : ℕ) (ha : 1 ≤ a) :
    MvPolynomial (Fin a) K →ₐ[K] MvPolynomial (Fin a) K :=
  MvPolynomial.aeval fun j : Fin a => (centeredToMonicPoly K a ha).coeff (a - 1 - j.1)

/-- Inverse coordinate map `h ↦ -y_1 / a`, `c_j ↦ coeff_{a - j}(P(v - y_1/a))` sending polynomials
in `(h, c_2, …, c_a)` to polynomials in `(y_1, …, y_a)`. -/
noncomputable def centeredToYHom (a : ℕ) (ha : 1 ≤ a) :
    MvPolynomial (Fin a) K →ₐ[K] MvPolynomial (Fin a) K :=
  let hOfY : MvPolynomial (Fin a) K := -((a : K)⁻¹) • MvPolynomial.X ⟨0, by omega⟩
  let COfY : Polynomial (MvPolynomial (Fin a) K) :=
    (monicStatePoly K a).comp (Polynomial.X + Polynomial.C hOfY)
  MvPolynomial.aeval fun j : Fin a =>
    if j.1 = 0 then hOfY else COfY.coeff (a - 1 - j.1)

omit [CharZero K] in
theorem map_monicStatePoly_yToCentered (a : ℕ) (ha : 1 ≤ a) :
    (monicStatePoly K a).map (yToCenteredHom K a ha).toRingHom = centeredToMonicPoly K a ha := by
  let hVar : MvPolynomial (Fin a) K := MvPolynomial.X ⟨0, by omega⟩
  refine poly_ext fun k => ?_
  rw [Polynomial.coeff_map]
  by_cases hlt : k < a
  · rw [coeff_monicStatePoly_of_lt K a k hlt]
    change yToCenteredHom K a ha (MvPolynomial.X ⟨a - 1 - k, by omega⟩) = _
    simp only [yToCenteredHom, MvPolynomial.aeval_X]
    congr 1; omega
  · have hcoeff_comp : ∀ m, a ≤ m →
        (centeredToMonicPoly K a ha).coeff m = if m = a then 1 else 0 := by
      intro m hm
      unfold centeredToMonicPoly centeredStatePoly
      rw [Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.sum_comp,
        Polynomial.coeff_add, poly_coeff_sum]
      have hsub : Polynomial.X - Polynomial.C hVar = Polynomial.X + Polynomial.C (-hVar) := by
        rw [map_neg, sub_eq_add_neg]
      have hrest : ∑ j : Fin a, ((if j.1 = 0 then (0 : Polynomial (MvPolynomial (Fin a) K))
          else Polynomial.C (MvPolynomial.X j) * Polynomial.X ^ (a - 1 - j.1)).comp
            (Polynomial.X - Polynomial.C hVar)).coeff m = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        split_ifs with h0
        · simp
        · rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, hsub]
          exact coeff_C_mul_X_add_C_pow_of_gt (MvPolynomial.X j) (-hVar) (by omega)
      change ((Polynomial.X - Polynomial.C hVar) ^ a).coeff m +
        ∑ j : Fin a, ((if j.1 = 0 then (0 : Polynomial (MvPolynomial (Fin a) K))
          else Polynomial.C (MvPolynomial.X j) * Polynomial.X ^ (a - 1 - j.1)).comp
            (Polynomial.X - Polynomial.C hVar)).coeff m = _
      rw [hrest, add_zero, hsub]
      by_cases heq : m = a
      · rw [heq, coeff_X_add_C_pow_self]; simp
      · rw [coeff_X_add_C_pow_of_gt (-hVar) (by omega)]; simp [heq]
    by_cases heq : k = a
    · rw [heq, coeff_monicStatePoly_self, map_one, hcoeff_comp a le_rfl]; simp
    · rw [coeff_monicStatePoly_of_gt K a k (by omega), map_zero, hcoeff_comp k (by omega)]
      simp [heq]

omit [CharZero K] in
theorem coeff_centeredToMonicPoly_pred (a : ℕ) (ha : 1 ≤ a) :
    (centeredToMonicPoly K a ha).coeff (a - 1) =
      -((a : K) • MvPolynomial.X ⟨0, by omega⟩) := by
  let hVar : MvPolynomial (Fin a) K := MvPolynomial.X ⟨0, by omega⟩
  unfold centeredToMonicPoly centeredStatePoly
  rw [Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.sum_comp,
    Polynomial.coeff_add, poly_coeff_sum]
  have hsub : Polynomial.X - Polynomial.C hVar = Polynomial.X + Polynomial.C (-hVar) := by
    rw [map_neg, sub_eq_add_neg]
  have hrest : ∑ j : Fin a, ((if j.1 = 0 then (0 : Polynomial (MvPolynomial (Fin a) K))
      else Polynomial.C (MvPolynomial.X j) * Polynomial.X ^ (a - 1 - j.1)).comp
        (Polynomial.X - Polynomial.C hVar)).coeff (a - 1) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with h0
    · simp
    · rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, hsub]
      exact coeff_C_mul_X_add_C_pow_of_gt (MvPolynomial.X j) (-hVar) (by omega)
  change ((Polynomial.X - Polynomial.C hVar) ^ a).coeff (a - 1) +
    ∑ j : Fin a, ((if j.1 = 0 then (0 : Polynomial (MvPolynomial (Fin a) K))
      else Polynomial.C (MvPolynomial.X j) * Polynomial.X ^ (a - 1 - j.1)).comp
        (Polynomial.X - Polynomial.C hVar)).coeff (a - 1) = _
  rw [hrest, add_zero, hsub, add_pow, poly_coeff_sum, Finset.sum_eq_single (a - 1)]
  · have h1 : a - (a - 1) = 1 := by omega
    have hch : a.choose (a - 1) = a := by
      rw [← Nat.choose_symm (by omega : a - 1 ≤ a), h1, Nat.choose_one_right]
    rw [h1, hch, pow_one, ← map_natCast Polynomial.C,
      show Polynomial.X ^ (a - 1) * Polynomial.C (-hVar) *
          Polynomial.C (a : MvPolynomial (Fin a) K) =
        Polynomial.C (-(a : MvPolynomial (Fin a) K) * hVar) * Polynomial.X ^ (a - 1) by
          simp only [map_neg, map_mul]; ring,
      Polynomial.coeff_C_mul_X_pow]
    simp only [↓reduceIte, Algebra.smul_def, neg_mul, hVar]
    simp
  · intro m hm hne
    rw [← Polynomial.C_pow, ← map_natCast Polynomial.C,
      show Polynomial.X ^ m * Polynomial.C ((-hVar) ^ (a - m)) *
        Polynomial.C (a.choose m : MvPolynomial (Fin a) K) =
        Polynomial.C ((-hVar) ^ (a - m) * (a.choose m : MvPolynomial (Fin a) K)) *
          Polynomial.X ^ m by simp only [map_mul]; ring,
      Polynomial.coeff_C_mul_X_pow]
    simp [show a - 1 ≠ m by omega]
  · intro h; simp only [Finset.mem_range, not_lt] at h; omega

theorem map_centeredStatePoly_centeredToY (a : ℕ) (ha : 1 ≤ a) :
    (centeredStatePoly K a).map (centeredToYHom K a ha).toRingHom =
      (monicStatePoly K a).comp
        (Polynomial.X + Polynomial.C (-((a : K)⁻¹) • MvPolynomial.X ⟨0, by omega⟩)) := by
  let hOfY : MvPolynomial (Fin a) K := -((a : K)⁻¹) • MvPolynomial.X ⟨0, by omega⟩
  let COfY : Polynomial (MvPolynomial (Fin a) K) :=
    (monicStatePoly K a).comp (Polynomial.X + Polynomial.C hOfY)
  have hCOfY_top : COfY.coeff (a - 1) = 0 := by
    unfold COfY
    rw [monicStatePoly_def, Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.sum_comp, Polynomial.coeff_add, poly_coeff_sum]
    have hXa : ((Polynomial.X + Polynomial.C hOfY) ^ a).coeff (a - 1) =
        (a : MvPolynomial (Fin a) K) * hOfY := by
      rw [add_pow, poly_coeff_sum, Finset.sum_eq_single (a - 1)]
      · have h1 : a - (a - 1) = 1 := by omega
        have hch : a.choose (a - 1) = a := by
          rw [← Nat.choose_symm (by omega : a - 1 ≤ a), h1, Nat.choose_one_right]
        rw [h1, hch, pow_one, ← map_natCast Polynomial.C,
          show Polynomial.X ^ (a - 1) * Polynomial.C hOfY *
            Polynomial.C (a : MvPolynomial (Fin a) K) =
            Polynomial.C ((a : MvPolynomial (Fin a) K) * hOfY) * Polynomial.X ^ (a - 1) by
              simp only [map_mul]; ring,
          Polynomial.coeff_C_mul_X_pow]
        simp
      · intro m hm hne
        rw [← Polynomial.C_pow, ← map_natCast Polynomial.C,
          show Polynomial.X ^ m * Polynomial.C (hOfY ^ (a - m)) *
            Polynomial.C (a.choose m : MvPolynomial (Fin a) K) =
            Polynomial.C (hOfY ^ (a - m) * (a.choose m : MvPolynomial (Fin a) K)) *
              Polynomial.X ^ m by simp only [map_mul]; ring,
          Polynomial.coeff_C_mul_X_pow]
        simp [show a - 1 ≠ m by omega]
      · intro h; simp only [Finset.mem_range, not_lt] at h; omega
    have hsum : ∑ j : Fin a, ((Polynomial.C (MvPolynomial.X j) *
        Polynomial.X ^ (a - 1 - j.1)).comp (Polynomial.X + Polynomial.C hOfY)).coeff (a - 1) =
        MvPolynomial.X ⟨0, by omega⟩ := by
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin a)]
      · simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
          Nat.sub_zero, Polynomial.coeff_C_mul, coeff_X_add_C_pow_self, mul_one]
      · intro j _ hj
        rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
        have hj0 : 0 < j.1 := Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
        exact coeff_C_mul_X_add_C_pow_of_gt (MvPolynomial.X j) hOfY (by omega)
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hXa, hsum]
    have ha0 : (a : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [hOfY, Algebra.smul_def, map_neg, neg_mul, mul_neg]
    rw [show (a : MvPolynomial (Fin a) K) = MvPolynomial.C (a : K) by simp,
      show algebraMap K (MvPolynomial (Fin a) K) (a : K)⁻¹ = MvPolynomial.C (a : K)⁻¹ by rfl,
      ← mul_assoc, ← map_mul, mul_inv_cancel₀ ha0, map_one, one_mul, neg_add_cancel]
  refine poly_ext fun k => ?_
  rw [Polynomial.coeff_map]
  by_cases hlt : k < a
  · by_cases htop : k = a - 1
    · subst htop
      rw [coeff_centeredStatePoly_of_lt K a (a - 1) hlt]
      simp only [↓reduceIte, map_zero]
      exact hCOfY_top.symm
    · rw [coeff_centeredStatePoly_of_lt K a k hlt]
      simp only [htop, ↓reduceIte]
      change centeredToYHom K a ha (MvPolynomial.X ⟨a - 1 - k, by omega⟩) = COfY.coeff k
      simp only [centeredToYHom, MvPolynomial.aeval_X, show a - 1 - k ≠ 0 by omega, ↓reduceIte]
      congr 1; omega
  · have hCOfY_ge : ∀ m, a ≤ m → COfY.coeff m = if m = a then 1 else 0 := by
      intro m hm
      unfold COfY
      rw [monicStatePoly_def, Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp,
        Polynomial.sum_comp, Polynomial.coeff_add, poly_coeff_sum]
      have hrest : ∑ j : Fin a, ((Polynomial.C (MvPolynomial.X j) *
          Polynomial.X ^ (a - 1 - j.1)).comp (Polynomial.X + Polynomial.C hOfY)).coeff m = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
        exact coeff_C_mul_X_add_C_pow_of_gt (MvPolynomial.X j) hOfY (by omega)
      rw [hrest, add_zero]
      by_cases heq : m = a
      · rw [heq, coeff_X_add_C_pow_self]; simp
      · rw [coeff_X_add_C_pow_of_gt hOfY (by omega)]; simp [heq]
    by_cases heq : k = a
    · rw [heq, coeff_centeredStatePoly_self, map_one, hCOfY_ge a le_rfl]; simp
    · rw [coeff_centeredStatePoly_of_gt K a k (by omega), map_zero, hCOfY_ge k (by omega)]
      simp [heq]

/-- The invertible triangular change of coordinates `centeredEquiv`: maps polynomials in
`(y_1, …, y_a)` to polynomials in centered coordinates `(h, c_2, …, c_a)`. -/
noncomputable def centeredEquiv (a : ℕ) (ha : 1 ≤ a) :
    MvPolynomial (Fin a) K ≃ₐ[K] MvPolynomial (Fin a) K :=
  AlgEquiv.ofAlgHom (yToCenteredHom K a ha) (centeredToYHom K a ha)
    (by
      apply MvPolynomial.algHom_ext; intro j
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      have ha0 : (a : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hh : yToCenteredHom K a ha (-((a : K)⁻¹) • MvPolynomial.X ⟨0, by omega⟩) =
          MvPolynomial.X ⟨0, by omega⟩ := by
        rw [neg_smul, map_neg, map_smul]
        simp only [yToCenteredHom, MvPolynomial.aeval_X, Nat.sub_zero,
          coeff_centeredToMonicPoly_pred K a ha, smul_neg, neg_neg, smul_smul,
          inv_mul_cancel₀ ha0, one_smul]
      by_cases hj : j.1 = 0
      · have hj' : j = ⟨0, by omega⟩ := Fin.ext hj
        rw [hj']
        simp only [centeredToYHom, MvPolynomial.aeval_X, ↓reduceIte]
        exact hh
      · simp only [centeredToYHom, MvPolynomial.aeval_X, hj, ↓reduceIte]
        have hmap := congrArg (fun p : Polynomial (MvPolynomial (Fin a) K) => p.coeff (a - 1 - j.1))
          (show ((monicStatePoly K a).comp (Polynomial.X + Polynomial.C
              (-((a : K)⁻¹) • MvPolynomial.X ⟨0, by omega⟩))).map
                (yToCenteredHom K a ha).toRingHom =
              centeredStatePoly K a by
            rw [Polynomial.map_comp, map_monicStatePoly_yToCentered, Polynomial.map_add,
              Polynomial.map_X, Polynomial.map_C]
            change (centeredToMonicPoly K a ha).comp
              (Polynomial.X + Polynomial.C (yToCenteredHom K a ha _)) = _
            rw [hh, centeredToMonicPoly, Polynomial.comp_assoc]
            simp [Polynomial.sub_comp])
        rw [Polynomial.coeff_map, coeff_centeredStatePoly_of_lt K a (a - 1 - j.1) (by omega),
          show (if a - 1 - j.1 = a - 1 then (0 : MvPolynomial (Fin a) K)
            else MvPolynomial.X ⟨a - 1 - (a - 1 - j.1), by omega⟩) =
            MvPolynomial.X ⟨a - 1 - (a - 1 - j.1), by omega⟩ by
              simp [show a - 1 - j.1 ≠ a - 1 by omega]] at hmap
        convert hmap using 2
        ext; dsimp; omega)
    (by
      apply MvPolynomial.algHom_ext; intro j
      simp only [AlgHom.comp_apply, AlgHom.id_apply, yToCenteredHom, MvPolynomial.aeval_X]
      have hmap := congrArg (fun p : Polynomial (MvPolynomial (Fin a) K) => p.coeff (a - 1 - j.1))
        (show (centeredToMonicPoly K a ha).map (centeredToYHom K a ha).toRingHom =
            monicStatePoly K a by
          rw [centeredToMonicPoly, Polynomial.map_comp, map_centeredStatePoly_centeredToY,
            Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
          have hh : centeredToYHom K a ha (MvPolynomial.X ⟨0, by omega⟩) =
              -((a : K)⁻¹) • MvPolynomial.X ⟨0, by omega⟩ := by
            simp [centeredToYHom]
          change ((monicStatePoly K a).comp _).comp
            (Polynomial.X - Polynomial.C (centeredToYHom K a ha _)) = _
          rw [hh, Polynomial.comp_assoc]
          simp [Polynomial.add_comp])
      rw [Polynomial.coeff_map, coeff_monicStatePoly_sub] at hmap
      exact hmap)

/-- Transported derivation `B` in centered coordinates `(h, c_2, …, c_a)`. -/
noncomputable def B_centered (a : ℕ) (ha : 1 ≤ a) :
    Derivation K (MvPolynomial (Fin a) K) (MvPolynomial (Fin a) K) :=
  let e := centeredEquiv K a ha
  { toLinearMap := e.toLinearMap.comp ((B_deriv K a).toLinearMap.comp e.symm.toLinearMap)
    map_one_eq_zero' := by simp
    leibniz' := fun p q => by
      change e (B_deriv K a (e.symm (p * q))) = _
      rw [map_mul, (B_deriv K a).leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
        e.apply_symm_apply, e.apply_symm_apply]
      simp [smul_eq_mul] }

/-- Transported derivation `A` in centered coordinates `(h, c_2, …, c_a)`. -/
noncomputable def A_centered (a : ℕ) (ha : 1 ≤ a) :
    Derivation K (MvPolynomial (Fin a) K) (MvPolynomial (Fin a) K) :=
  let e := centeredEquiv K a ha
  { toLinearMap := e.toLinearMap.comp ((A_deriv K a).toLinearMap.comp e.symm.toLinearMap)
    map_one_eq_zero' := by simp
    leibniz' := fun p q => by
      change e (A_deriv K a (e.symm (p * q))) = _
      rw [map_mul, (A_deriv K a).leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
        e.apply_symm_apply, e.apply_symm_apply]
      simp [smul_eq_mul] }

/-- In centered coordinates `(h, c_2, …, c_a)`, `B` is literally `∂/∂h` (`pderiv 0`)! -/
theorem B_centered_eq_pderiv (a : ℕ) (ha : 1 ≤ a) :
    B_centered K a ha = MvPolynomial.pderiv ⟨0, by omega⟩ := by
  apply MvPolynomial.derivation_ext; intro j
  have ha0 : (a : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let hOfY : MvPolynomial (Fin a) K := -((a : K)⁻¹) • MvPolynomial.X ⟨0, by omega⟩
  have hBh : B_deriv K a hOfY = 1 := by
    simp only [hOfY, neg_smul, map_neg, (B_deriv K a).map_smul, B_deriv_X_zero]
    rw [MvPolynomial.smul_eq_C_mul, mul_neg, neg_neg, ← map_mul, inv_mul_cancel₀ ha0, map_one]
  by_cases hj : j.1 = 0
  · have hj' : j = ⟨0, by omega⟩ := Fin.ext hj
    rw [hj', MvPolynomial.pderiv_X_self]
    change centeredEquiv K a ha
      (B_deriv K a ((centeredEquiv K a ha).symm (MvPolynomial.X ⟨0, by omega⟩))) = 1
    have hsym : (centeredEquiv K a ha).symm (MvPolynomial.X ⟨0, by omega⟩) = hOfY := by
      simp [centeredEquiv, centeredToYHom, hOfY]
    rw [hsym, hBh, map_one]
  · rw [MvPolynomial.pderiv_X_of_ne (fun h => hj (congrArg Fin.val h))]
    change centeredEquiv K a ha (B_deriv K a ((centeredEquiv K a ha).symm (MvPolynomial.X j))) = 0
    have hsym : (centeredEquiv K a ha).symm (MvPolynomial.X j) =
        ((monicStatePoly K a).comp (Polynomial.X + Polynomial.C hOfY)).coeff (a - 1 - j.1) := by
      simp [centeredEquiv, centeredToYHom, hj, hOfY]
    rw [hsym]
    have hchain : ∀ p : Polynomial (MvPolynomial (Fin a) K),
        polyMapAdd (B_deriv K a).toAddMonoidHom (p.comp (Polynomial.X + Polynomial.C hOfY)) =
        (polyMapAdd (B_deriv K a).toAddMonoidHom p).comp (Polynomial.X + Polynomial.C hOfY) +
          p.derivative.comp (Polynomial.X + Polynomial.C hOfY) := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p q ihp ihq =>
        rw [Polynomial.add_comp, polyMapAdd_add, ihp, ihq, polyMapAdd_add, Polynomial.add_comp,
          Polynomial.derivative_add, Polynomial.add_comp]; ring
      | monomial k c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
          Polynomial.pow_comp, Polynomial.X_comp, polyMapAdd_deriv_mul,
          polyMapAdd_C_mul_X_pow, polyMapAdd_deriv_pow]
        have hX : polyMapAdd (B_deriv K a).toAddMonoidHom
            (Polynomial.X + Polynomial.C hOfY) = 1 := by
          rw [polyMapAdd_add]
          have hX0 : polyMapAdd (B_deriv K a).toAddMonoidHom
              (Polynomial.X : Polynomial (MvPolynomial (Fin a) K)) = 0 := by
            refine poly_ext fun n => ?_
            rw [coeff_polyMapAdd, Polynomial.coeff_X, Polynomial.coeff_zero]
            split_ifs
            · exact (B_deriv K a).map_one_eq_zero
            · exact map_zero _
          have hC1 : polyMapAdd (B_deriv K a).toAddMonoidHom (Polynomial.C hOfY) = 1 := by
            refine poly_ext fun n => ?_
            rw [coeff_polyMapAdd, Polynomial.coeff_C, Polynomial.coeff_one]
            split_ifs
            · exact hBh
            · exact map_zero _
          rw [hX0, hC1, zero_add]
        have hCc : polyMapAdd (B_deriv K a).toAddMonoidHom (Polynomial.C c) =
            Polynomial.C ((B_deriv K a).toAddMonoidHom c) := by
          simpa using polyMapAdd_C_mul_X_pow (B_deriv K a).toAddMonoidHom c 0
        rw [hX, hCc, mul_one, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow,
          Polynomial.mul_comp, Polynomial.C_comp, Polynomial.mul_comp, Polynomial.C_comp,
          Polynomial.pow_comp, Polynomial.X_comp, Polynomial.mul_comp, Polynomial.C_comp,
          Polynomial.pow_comp, Polynomial.X_comp]
    have h0 := hchain (monicStatePoly K a)
    rw [B_deriv_monicStatePoly, Polynomial.neg_comp, neg_add_cancel] at h0
    have hc := congrArg (fun p : Polynomial (MvPolynomial (Fin a) K) => p.coeff (a - 1 - j.1)) h0
    rw [coeff_polyMapAdd, Polynomial.coeff_zero] at hc
    change centeredEquiv K a ha ((B_deriv K a).toAddMonoidHom _) = 0
    rw [hc, map_zero]

theorem A_centered_h (a : ℕ) (ha : 1 ≤ a) :
    A_centered K a ha (MvPolynomial.X ⟨0, by omega⟩) = MvPolynomial.C (-3 : K) := by
  have ha0 : (a : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  change centeredEquiv K a ha
    (A_deriv K a ((centeredEquiv K a ha).symm (MvPolynomial.X ⟨0, by omega⟩))) = _
  have hsym : (centeredEquiv K a ha).symm (MvPolynomial.X ⟨0, by omega⟩) =
      -((a : K)⁻¹) • MvPolynomial.X ⟨0, by omega⟩ := by
    simp [centeredEquiv, centeredToYHom]
  rw [hsym, neg_smul, map_neg, (A_deriv K a).map_smul]
  have hA0 : A_deriv K a (MvPolynomial.X ⟨0, by omega⟩) = MvPolynomial.C (3 * (a : K)) := by
    rw [A_deriv_apply, L_deriv_X_zero, B_deriv_X_zero, MvPolynomial.smul_eq_C_mul, ← map_mul,
      ← map_sub]
    congr 1; ring
  rw [hA0, MvPolynomial.smul_eq_C_mul, ← map_mul, map_neg]
  change -(centeredEquiv K a ha (algebraMap K (MvPolynomial (Fin a) K) ((a : K)⁻¹ * (3 * (a : K)))))
    = MvPolynomial.C (-3 : K)
  rw [AlgEquiv.commutes]
  change -(MvPolynomial.C ((a : K)⁻¹ * (3 * (a : K)))) = MvPolynomial.C (-3 : K)
  rw [← map_neg]; congr 1; field_simp [ha0]

/-- The potential space `𝒱_a` (eq. (188)–(192) of `arXiv:2609.18692`) in centered coordinates
`(h, c_2, …, c_a)`: the `K`-span of `{h^{2a+1}}`, `{c_i h^{2a+1-i}}`, and
`{c_i c_j h^{2a+1-i-j}}`. -/
noncomputable def potentialSpace (a : ℕ) (ha : 2 ≤ a) : Submodule K (MvPolynomial (Fin a) K) :=
  let h : MvPolynomial (Fin a) K := MvPolynomial.X ⟨0, by omega⟩
  Submodule.span K
    ({h ^ (2 * a + 1)} ∪
     {p | ∃ i : Fin a, 1 ≤ i.1 ∧ p = MvPolynomial.X i * h ^ (2 * a + 1 - (i.1 + 1))} ∪
     {p | ∃ (i j : Fin a), 1 ≤ i.1 ∧ i.1 ≤ j.1 ∧
       p = MvPolynomial.X i * MvPolynomial.X j * h ^ (2 * a + 1 - (i.1 + 1) - (j.1 + 1))})

omit [CharZero K] in
/-- Every element of `𝒱_a` vanishes when `h = 0` (since every generator has `h`-exponent `≥ 1`,
as `2a + 1 > a + a`). -/
theorem eval_h_zero_of_mem_potentialSpace {a : ℕ} (ha : 2 ≤ a) {Φ : MvPolynomial (Fin a) K}
    (hΦ : Φ ∈ potentialSpace K a ha) :
    MvPolynomial.aeval (R := K)
      (Function.update (fun j : Fin a => (MvPolynomial.X j : MvPolynomial (Fin a) K))
        ⟨0, by omega⟩ 0) Φ = 0 := by
  let ev : MvPolynomial (Fin a) K →ₐ[K] MvPolynomial (Fin a) K := MvPolynomial.aeval
    (Function.update (fun j : Fin a => (MvPolynomial.X j : MvPolynomial (Fin a) K))
      ⟨0, by omega⟩ 0)
  have hker : potentialSpace K a ha ≤ LinearMap.ker ev.toLinearMap := by
    rw [potentialSpace, Submodule.span_le]
    rintro p ((rfl | ⟨i, hi, rfl⟩) | ⟨i, j, hi, hij, rfl⟩)
    · simp [ev, zero_pow (by omega : 2 * a + 1 ≠ 0)]
    · simp [ev, show 2 * a - i.1 ≠ 0 by omega]
    · simp [ev, show 2 * a - i.1 - (j.1 + 1) ≠ 0 by omega]
  exact hker hΦ

/-! ### The transgression operator `T_map` and its integral representation `K_op` -/

/-- Evaluate a `y`-coordinate polynomial `f ∈ K[y_1,…,y_a]` at the coefficients of a monic
degree-`a` polynomial `P ∈ Polynomial R`. -/
noncomputable def evalAtMonic {R : Type*} [CommRing R] [Algebra K R] (a : ℕ)
    (f : MvPolynomial (Fin a) K) (P : Polynomial R) : R :=
  MvPolynomial.aeval (fun j : Fin a => P.coeff (a - 1 - j.1)) f

/-- Evaluate a centered-coordinate polynomial `Φ ∈ K[h, c_2,…,c_a]` at a monic degree-`a`
polynomial `P ∈ Polynomial R`. -/
noncomputable def evalAtMonicCentered {R : Type*} [CommRing R] [Algebra K R] {a : ℕ} (ha : 1 ≤ a)
    (Φ : MvPolynomial (Fin a) K) (P : Polynomial R) : R :=
  evalAtMonic K a ((centeredEquiv K a ha).symm Φ) P

/-- The four successive monic states `P_0, P_1, P_2, P_3` in `Polynomial R` starting from a base
monic polynomial `P_0` and step `x : R`. -/
noncomputable def stateP1 {R : Type*} [CommRing R] [Algebra K R] (a : ℕ) (x : R)
    (P0 : Polynomial R) : Polynomial R :=
  shiftAhalf K a x P0

/-- Second monic state `P_2 = shiftB x P_1` in the Strang loop. -/
noncomputable def stateP2 {R : Type*} [CommRing R] [Algebra K R] (a : ℕ) (x : R)
    (P0 : Polynomial R) : Polynomial R :=
  shiftB x (stateP1 K a x P0)

/-- Third monic state `P_3 = shiftAhalf K a x P_2` in the Strang loop. -/
noncomputable def stateP3 {R : Type*} [CommRing R] [Algebra K R] (a : ℕ) (x : R)
    (P0 : Polynomial R) : Polynomial R :=
  shiftAhalf K a x (stateP2 K a x P0)

/-- The transgression operator `𝒯(Φ, Ψ)` (eq. (198)–(202) of `arXiv:2609.18692`), defined in
centered coordinates as an element of `MvPolynomial (Fin a) K[X]`. -/
noncomputable def T_map {a : ℕ} (ha : 1 ≤ a) (Φ Ψ : MvPolynomial (Fin a) K) :
    MvPolynomial (Fin a) K[X] :=
  let x : MvPolynomial (Fin a) K[X] := MvPolynomial.C Polynomial.X
  let P0 : Polynomial (MvPolynomial (Fin a) K[X]) :=
    (centeredToMonicPoly K a ha).map (MvPolynomial.map Polynomial.C)
  let P1 := stateP1 K a x P0
  let P2 := stateP2 K a x P0
  let P3 := stateP3 K a x P0
  evalAtMonicCentered K ha Φ P1 - evalAtMonicCentered K ha Φ P0 +
    (evalAtMonicCentered K ha Ψ P2 - evalAtMonicCentered K ha Ψ P1) +
    (evalAtMonicCentered K ha Φ P3 - evalAtMonicCentered K ha Φ P2)

/-- First 1-parameter branch polynomial `P^{(1)}(t)` along the initial `A/2` segment of the Strang
loop from `P0`. -/
noncomputable def branchState1 {R : Type*} [CommRing R] [Algebra K R] (a : ℕ)
    (P0 : Polynomial R) : Polynomial (Polynomial R) :=
  let t : Polynomial R := Polynomial.X
  let P0' : Polynomial (Polynomial R) := P0.map Polynomial.C
  shiftAhalf K a (2 • t) P0'

/-- Second 1-parameter branch polynomial `P^{(2)}(t)` along the middle `B` segment of the Strang
loop from `P1 = stateP1 K a x P0`. -/
noncomputable def branchState2 {R : Type*} [CommRing R] [Algebra K R] (a : ℕ) (x : R)
    (P0 : Polynomial R) : Polynomial (Polynomial R) :=
  let t : Polynomial R := Polynomial.X
  let P1' : Polynomial (Polynomial R) := (stateP1 K a x P0).map Polynomial.C
  shiftB t P1'

/-- Third 1-parameter branch polynomial `P^{(3)}(t)` along the final `A/2` segment of the Strang
loop from `P2 = stateP2 K a x P0`. -/
noncomputable def branchState3 {R : Type*} [CommRing R] [Algebra K R] (a : ℕ) (x : R)
    (P0 : Polynomial R) : Polynomial (Polynomial R) :=
  let t : Polynomial R := Polynomial.X
  let P2' : Polynomial (Polynomial R) := (stateP2 K a x P0).map Polynomial.C
  shiftAhalf K a (2 • t) P2'

/-- The integral operator `K_op` acting on a centered-coordinate polynomial `H`:
`K_op H = -∫_0^{x/2} H(P^{(1)}(t)) dt + ∫_0^x H(P^{(2)}(t)) dt - ∫_0^{x/2} H(P^{(3)}(t)) dt`. -/
noncomputable def K_op {a : ℕ} (ha : 1 ≤ a) (H : MvPolynomial (Fin a) K) :
    MvPolynomial (Fin a) K[X] :=
  let x : MvPolynomial (Fin a) K[X] := MvPolynomial.C Polynomial.X
  let xhalf : MvPolynomial (Fin a) K[X] := ((2 : K)⁻¹) • x
  let P0 : Polynomial (MvPolynomial (Fin a) K[X]) :=
    (centeredToMonicPoly K a ha).map (MvPolynomial.map Polynomial.C)
  (-defInt (evalAtMonicCentered K ha H (branchState1 K a P0)) 0 xhalf) +
    defInt (evalAtMonicCentered K ha H (branchState2 K a x P0)) 0 x -
    defInt (evalAtMonicCentered K ha H (branchState3 K a x P0)) 0 xhalf

/-- Derivative of `expDerivPoly δ hln f` equals `expDerivPoly δ hln (δ f)`. -/
theorem derivative_expDerivPoly {A : Type*} [CommRing A] [Algebra K A]
    (δ : Derivation K A A) (hln : IsLocallyNilpotent δ) (f : A) :
    (expDerivPoly δ hln f).derivative = expDerivPoly δ hln (δ f) := by
  refine poly_ext fun n => ?_
  rw [Polynomial.coeff_derivative, coeff_expDerivPoly, coeff_expDerivPoly]
  have hpow : (δ.toLinearMap ^ (n + 1)) f = (δ.toLinearMap ^ n) (δ f) := by
    rw [pow_succ]; rfl
  rw [hpow, Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_smul, Algebra.smul_def, Algebra.smul_def]
  have hne : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have h1 : algebraMap K A ((n + 1 : ℕ) : K)⁻¹ * ((n + 1 : ℕ) : A) = 1 := by
    rw [show ((n + 1 : ℕ) : A) = algebraMap K A ((n + 1 : ℕ) : K) by simp, ← map_mul,
      inv_mul_cancel₀ hne, map_one]
  rw [← Nat.cast_succ]
  calc
    algebraMap K A ((n + 1 : ℕ) : K)⁻¹ * (algebraMap K A (n.factorial : K)⁻¹ *
        (δ.toLinearMap ^ n) (δ f)) * ((n + 1 : ℕ) : A)
      = (algebraMap K A ((n + 1 : ℕ) : K)⁻¹ * ((n + 1 : ℕ) : A)) *
        (algebraMap K A (n.factorial : K)⁻¹ * (δ.toLinearMap ^ n) (δ f)) := by ring
    _ = algebraMap K A (n.factorial : K)⁻¹ * (δ.toLinearMap ^ n) (δ f) := by rw [h1, one_mul]

/-- A polynomial `P ∈ Polynomial R` is monic of exact degree `a` (leading coeff `1` at `a` and
zero above `a`). -/
def IsMonicDeg {R : Type*} [CommRing R] (a : ℕ) (P : Polynomial R) : Prop :=
  P.coeff a = 1 ∧ ∀ k, a < k → P.coeff k = 0

omit [CharZero K] in
theorem isMonicDeg_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {a : ℕ}
    {P : Polynomial R} (hP : IsMonicDeg a P) : IsMonicDeg a (P.map φ) := by
  refine ⟨by rw [Polynomial.coeff_map, hP.1, map_one], fun k hk => ?_⟩
  rw [Polynomial.coeff_map, hP.2 k hk, map_zero]

omit [CharZero K] in
theorem isMonicDeg_comp_X_add_C {R : Type*} [CommRing R] {a : ℕ} {P : Polynomial R}
    (hP : IsMonicDeg a P) (c : R) : IsMonicDeg a (P.comp (Polynomial.X + Polynomial.C c)) := by
  have hsum : P = Polynomial.X ^ a + ∑ k ∈ Finset.range a, Polynomial.C (P.coeff k) *
      Polynomial.X ^ k := by
    refine poly_ext fun k => ?_
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, poly_coeff_sum]
    by_cases hlt : k < a
    · rw [show (if k = a then (1 : R) else 0) = 0 by simp [show k ≠ a by omega], zero_add,
        Finset.sum_eq_single k]
      · simp
      · intro m _ hne; rw [Polynomial.coeff_C_mul_X_pow]; simp [Ne.symm hne]
      · intro h; simp only [Finset.mem_range, not_lt] at h; omega
    · have h0 : ∑ m ∈ Finset.range a,
          (Polynomial.C (P.coeff m) * Polynomial.X ^ m).coeff k = 0 := by
        refine Finset.sum_eq_zero fun m hm => ?_
        have hma : m < a := Finset.mem_range.mp hm
        rw [Polynomial.coeff_C_mul_X_pow]; simp [show k ≠ m by omega]
      rw [h0, add_zero]
      by_cases heq : k = a
      · subst heq; simp [hP.1]
      · simp [heq, hP.2 k (by omega)]
  have hlow : ∀ m, a ≤ m →
      ((∑ k ∈ Finset.range a, Polynomial.C (P.coeff k) * Polynomial.X ^ k).comp
        (Polynomial.X + Polynomial.C c)).coeff m = 0 := by
    intro m hm
    rw [Polynomial.sum_comp, poly_coeff_sum]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hka : k < a := Finset.mem_range.mp hk
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
    exact coeff_C_mul_X_add_C_pow_of_gt (P.coeff k) c (by omega)
  rw [hsum, Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp]
  refine ⟨?_, fun k hk => ?_⟩
  · rw [Polynomial.coeff_add, hlow a le_rfl, add_zero, coeff_X_add_C_pow_self]
  · rw [Polynomial.coeff_add, hlow k (by omega), add_zero, coeff_X_add_C_pow_of_gt c hk]

omit [CharZero K] in
theorem isMonicDeg_shiftB {R : Type*} [CommRing R] {a : ℕ} {P : Polynomial R}
    (hP : IsMonicDeg a P) (x : R) : IsMonicDeg a (shiftB x P) := by
  rw [shiftB_def, sub_eq_add_neg, ← map_neg]
  exact isMonicDeg_comp_X_add_C hP (-x)

omit [CharZero K] in
theorem isMonicDeg_shiftAhalf {R : Type*} [CommRing R] [Algebra K R] {a : ℕ} {P : Polynomial R}
    (hP : IsMonicDeg a P) (x : R) : IsMonicDeg a (shiftAhalf K a x P) := by
  rw [shiftAhalf_def]
  have h1 := isMonicDeg_comp_X_add_C hP x
  have hdiff : ∀ k, a ≤ k →
      ((Polynomial.X + Polynomial.C x) ^ a - Polynomial.X ^ a).coeff k = 0 := by
    intro k hk
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow]
    by_cases heq : k = a
    · rw [heq, coeff_X_add_C_pow_self]; simp
    · rw [coeff_X_add_C_pow_of_gt x (by omega)]; simp [heq]
  refine ⟨?_, fun k hk => ?_⟩
  · rw [Polynomial.coeff_add, h1.1, Polynomial.coeff_C_mul, hdiff a le_rfl, mul_zero, add_zero]
  · rw [Polynomial.coeff_add, h1.2 k hk, Polynomial.coeff_C_mul, hdiff k (by omega), mul_zero,
      add_zero]

omit [CharZero K] in
theorem isMonicDeg_centeredToMonicPoly (a : ℕ) (ha : 1 ≤ a) :
    IsMonicDeg a (centeredToMonicPoly K a ha) := by
  have hC : IsMonicDeg a (centeredStatePoly K a) :=
    ⟨coeff_centeredStatePoly_self K a, coeff_centeredStatePoly_of_gt K a⟩
  unfold centeredToMonicPoly
  rw [sub_eq_add_neg, ← map_neg]
  exact isMonicDeg_comp_X_add_C hC _

omit [CharZero K] in
/-- Helper: `expDerivPoly` under scalar scaling `c • δ` corresponds to `p.comp (C c * X)`. -/
theorem expDerivPoly_smul_deriv {A : Type*} [CommRing A] [Algebra K A] (c : K)
    (δ : Derivation K A A) (hln : IsLocallyNilpotent δ) (hln' : IsLocallyNilpotent (c • δ))
    (f : A) :
    expDerivPoly (c • δ) hln' f =
      (expDerivPoly δ hln f).comp (Polynomial.C (algebraMap K A c) * Polynomial.X) := by
  have hpow : ∀ n x, ((c • δ).toLinearMap ^ n) x = (c ^ n) • ((δ.toLinearMap ^ n) x) := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [pow_succ (c • δ).toLinearMap, pow_succ δ.toLinearMap,
        mul_apply_eq_comp, mul_apply_eq_comp]
      change ((c • δ).toLinearMap ^ n) (c • δ x) = _
      rw [map_smul, ih, smul_smul, pow_succ']
      rfl
  obtain ⟨N, hN⟩ := hln f
  have hN' : ((c • δ).toLinearMap ^ N) f = 0 := by rw [hpow, hN, smul_zero]
  rw [expDerivPoly_eq_sum (c • δ) hln' hN', expDerivPoly_eq_sum δ hln hN, Polynomial.sum_comp]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
    Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
    mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
    hpow n f, smul_smul, Algebra.smul_def, Algebra.smul_def,
    map_mul (algebraMap K A), map_pow (algebraMap K A)]
  congr 2; ring

/-- Local `K`-algebra hom wrapper around `expDerivPoly` with definitional `toFun = expDerivPoly`. -/
private noncomputable def expDerivHom {A : Type*} [CommRing A] [Algebra K A]
    (δ : Derivation K A A) (hln : IsLocallyNilpotent δ) : A →ₐ[K] Polynomial A where
  toFun := expDerivPoly δ hln
  map_one' := expDerivPoly_one δ hln
  map_mul' := expDerivPoly_mul δ hln
  map_zero' := by refine poly_ext fun n => ?_; simp [coeff_expDerivPoly]
  map_add' := expDerivPoly_add δ hln
  commutes' c := by
    refine poly_ext fun n => ?_
    rw [coeff_expDerivPoly]
    change _ = (Polynomial.C (algebraMap K A c)).coeff n
    rw [Polynomial.coeff_C]
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [pow_succ, mul_apply_eq_comp]
      change ((n + 1).factorial : K)⁻¹ • (δ.toLinearMap ^ n) (δ (algebraMap K A c)) = 0
      rw [δ.map_algebraMap, map_zero, smul_zero]

/-- Helper: for any monic degree-`a` polynomial `P0 ∈ Polynomial R`, evaluating `f ∈ K[y_1,…,y_a]`
along `shiftAhalf K a (2 • T) P0` equals `expDerivPoly (A_deriv K a) f` mapped via `P0`. -/
private theorem evalAtMonic_shiftAhalf_eq_expDerivPoly {R : Type*} [CommRing R] [Algebra K R]
    {a : ℕ} (ha : 1 ≤ a) (f : MvPolynomial (Fin a) K) {P0 : Polynomial R}
    (hP0 : IsMonicDeg a P0) :
    evalAtMonic K a f (shiftAhalf K a (2 • (Polynomial.X : Polynomial R)) (P0.map Polynomial.C)) =
      (expDerivPoly (A_deriv K a) (A_deriv_locallyNilpotent K a) f).map
        (MvPolynomial.aeval (fun j : Fin a => P0.coeff (a - 1 - j.1))).toRingHom := by
  let ev0 : MvPolynomial (Fin a) K →ₐ[K] R :=
    MvPolynomial.aeval fun j : Fin a => P0.coeff (a - 1 - j.1)
  let rhsHom : MvPolynomial (Fin a) K →ₐ[K] Polynomial R :=
    (Polynomial.mapAlgHom ev0).comp
      (expDerivHom K (A_deriv K a) (A_deriv_locallyNilpotent K a))
  have hEq : MvPolynomial.aeval (fun j : Fin a =>
        (shiftAhalf K a (2 • (Polynomial.X : Polynomial R)) (P0.map Polynomial.C)).coeff
          (a - 1 - j.1)) = rhsHom := by
    apply MvPolynomial.algHom_ext; intro j
    simp only [MvPolynomial.aeval_X, rhsHom, AlgHom.comp_apply, Polynomial.coe_mapAlgHom]
    change (shiftAhalf K a (2 • (Polynomial.X : Polynomial R)) (P0.map Polynomial.C)).coeff
        (a - 1 - j.1) =
      (expDerivPoly (A_deriv K a) (A_deriv_locallyNilpotent K a) (MvPolynomial.X j)).map
        ev0.toRingHom
    obtain ⟨_, hAh, _⟩ := expDerivMvPoly_state_formulas K ha
    let scale2 : K[X] →ₐ[K] Polynomial R :=
      Polynomial.aeval (2 • (Polynomial.X : Polynomial R))
    let ψ : MvPolynomial (Fin a) K[X] →+* Polynomial R :=
      MvPolynomial.eval₂Hom scale2.toRingHom (fun k => Polynomial.C (P0.coeff (a - 1 - k.1)))
    have hψ_poly : (monicStatePolyLift K a).map ψ = P0.map Polynomial.C := by
      refine poly_ext fun k => ?_
      rw [Polynomial.coeff_map, monicStatePolyLift_def, Polynomial.coeff_map, Polynomial.coeff_map]
      by_cases hlt : k < a
      · rw [coeff_monicStatePoly_of_lt K a k hlt, MvPolynomial.map_X]
        simp only [ψ, MvPolynomial.eval₂Hom_X']
        congr 2; omega
      · by_cases heq : k = a
        · subst heq; rw [coeff_monicStatePoly_self, map_one, map_one, hP0.1, map_one]
        · rw [coeff_monicStatePoly_of_gt K a k (by omega), map_zero, map_zero, hP0.2 k (by omega),
            map_zero]
    have hψ_CX : ψ (MvPolynomial.C Polynomial.X) = 2 • (Polynomial.X : Polynomial R) := by
      simp [ψ, scale2]
    have hψ_C2 : ψ (algebraMap K (MvPolynomial (Fin a) K[X]) (2 : K)⁻¹) =
        algebraMap K (Polynomial R) (2 : K)⁻¹ := by
      change ψ (MvPolynomial.C (Polynomial.C (2 : K)⁻¹)) = _
      simp [ψ, scale2]
    have hψ_Ah := congrArg (Polynomial.map ψ) hAh
    rw [Polynomial.map_map] at hψ_Ah
    have hψ_shift : (shiftAhalf K a (MvPolynomial.C Polynomial.X) (monicStatePolyLift K a)).map ψ =
        shiftAhalf K a (2 • (Polynomial.X : Polynomial R)) (P0.map Polynomial.C) := by
      rw [shiftAhalf_def, shiftAhalf_def]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sub,
        Polynomial.map_pow, Polynomial.map_X, Polynomial.map_comp, hψ_poly, hψ_CX, hψ_C2]
    rw [hψ_shift] at hψ_Ah
    have hc := congrArg (fun p : Polynomial (Polynomial R) => p.coeff (a - 1 - j.1)) hψ_Ah
    rw [Polynomial.coeff_map, coeff_monicStatePoly_sub, RingHom.comp_apply,
      expDerivMvPolyHom_apply] at hc
    rw [← hc]
    have hA2 : A_deriv K a = (2 : K) • Ahalf_deriv K a := by
      apply Derivation.ext; intro x
      rw [smul_apply, Ahalf_deriv_apply, smul_smul, mul_inv_cancel₀ (two_ne_zero (α := K)),
        one_smul]
    have hcomp : expDerivPoly (A_deriv K a) (A_deriv_locallyNilpotent K a) (MvPolynomial.X j) =
        (expDerivPoly (Ahalf_deriv K a) (Ahalf_deriv_locallyNilpotent K a) (MvPolynomial.X j)).comp
          (Polynomial.C (algebraMap K (MvPolynomial (Fin a) K) 2) * Polynomial.X) := by
      have h := expDerivPoly_smul_deriv K 2 (Ahalf_deriv K a) (Ahalf_deriv_locallyNilpotent K a)
        (by rw [← hA2]; exact A_deriv_locallyNilpotent K a) (MvPolynomial.X j)
      simpa [hA2] using h
    rw [hcomp, Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
    obtain ⟨N, hN⟩ := Ahalf_deriv_locallyNilpotent K a (MvPolynomial.X j)
    rw [expDerivMvPoly_eq_sum _ _ hN, expDerivPoly_eq_sum _ _ hN, map_sum, Polynomial.map_sum,
      Polynomial.sum_comp]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hψ_mon : ψ (MvPolynomial.C (Polynomial.monomial n ((n.factorial : K)⁻¹))) =
        Polynomial.C (algebraMap K R (n.factorial : K)⁻¹) *
          (2 • (Polynomial.X : Polynomial R)) ^ n := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow, hψ_CX]
      simp [ψ, scale2]
    have hψ_mapC : ∀ g : MvPolynomial (Fin a) K,
        ψ (MvPolynomial.map Polynomial.C g) = Polynomial.C (ev0 g) := by
      intro g
      induction g using MvPolynomial.induction_on with
      | C c => simp [ψ, ev0, scale2]
      | add g₁ g₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
      | mul_X g₁ k ih =>
        rw [map_mul, MvPolynomial.map_X, map_mul, ih, map_mul, MvPolynomial.aeval_X]
        simp [ψ, ev0]
    rw [map_mul, hψ_mon, hψ_mapC, Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      show (ev0.toRingHom : MvPolynomial (Fin a) K → R) = ev0 from rfl,
      map_smul, Algebra.smul_def (R := K), map_mul]
    have h2ev : ev0 (algebraMap K (MvPolynomial (Fin a) K) 2) = algebraMap K R 2 :=
      ev0.commutes 2
    rw [h2ev, show (2 • (Polynomial.X : Polynomial R)) =
      Polynomial.C (algebraMap K R 2) * Polynomial.X by
        rw [two_nsmul, show (Polynomial.C (algebraMap K R 2) : Polynomial R) = 2 by
          rw [map_ofNat, map_ofNat]]
        ring]
    ring
  exact AlgHom.congr_fun hEq f

/-- Helper: for any monic degree-`a` polynomial `P0 ∈ Polynomial R`, evaluating `f ∈ K[y_1,…,y_a]`
along `shiftB T P0` equals `expDerivPoly (B_deriv K a) f` mapped via `P0`. -/
private theorem evalAtMonic_shiftB_eq_expDerivPoly {R : Type*} [CommRing R] [Algebra K R]
    {a : ℕ} (ha : 1 ≤ a) (f : MvPolynomial (Fin a) K) {P0 : Polynomial R}
    (hP0 : IsMonicDeg a P0) :
    evalAtMonic K a f (shiftB (Polynomial.X : Polynomial R) (P0.map Polynomial.C)) =
      (expDerivPoly (B_deriv K a) (B_deriv_locallyNilpotent K a) f).map
        (MvPolynomial.aeval (fun j : Fin a => P0.coeff (a - 1 - j.1))).toRingHom := by
  let ev0 : MvPolynomial (Fin a) K →ₐ[K] R :=
    MvPolynomial.aeval fun j : Fin a => P0.coeff (a - 1 - j.1)
  let rhsHom : MvPolynomial (Fin a) K →ₐ[K] Polynomial R :=
    (Polynomial.mapAlgHom ev0).comp
      (expDerivHom K (B_deriv K a) (B_deriv_locallyNilpotent K a))
  have hEq : MvPolynomial.aeval (fun j : Fin a =>
        (shiftB (Polynomial.X : Polynomial R) (P0.map Polynomial.C)).coeff (a - 1 - j.1)) =
      rhsHom := by
    apply MvPolynomial.algHom_ext; intro j
    simp only [MvPolynomial.aeval_X, rhsHom, AlgHom.comp_apply, Polynomial.coe_mapAlgHom]
    change (shiftB (Polynomial.X : Polynomial R) (P0.map Polynomial.C)).coeff (a - 1 - j.1) =
      (expDerivPoly (B_deriv K a) (B_deriv_locallyNilpotent K a) (MvPolynomial.X j)).map
        ev0.toRingHom
    obtain ⟨hB, _, _⟩ := expDerivMvPoly_state_formulas K ha
    let scale1 : K[X] →ₐ[K] Polynomial R := Polynomial.aeval (Polynomial.X : Polynomial R)
    let ψ : MvPolynomial (Fin a) K[X] →+* Polynomial R :=
      MvPolynomial.eval₂Hom scale1.toRingHom (fun k => Polynomial.C (P0.coeff (a - 1 - k.1)))
    have hψ_poly : (monicStatePolyLift K a).map ψ = P0.map Polynomial.C := by
      refine poly_ext fun k => ?_
      rw [Polynomial.coeff_map, monicStatePolyLift_def, Polynomial.coeff_map, Polynomial.coeff_map]
      by_cases hlt : k < a
      · rw [coeff_monicStatePoly_of_lt K a k hlt, MvPolynomial.map_X]
        simp only [ψ, MvPolynomial.eval₂Hom_X']
        congr 2; omega
      · by_cases heq : k = a
        · subst heq; rw [coeff_monicStatePoly_self, map_one, map_one, hP0.1, map_one]
        · rw [coeff_monicStatePoly_of_gt K a k (by omega), map_zero, map_zero, hP0.2 k (by omega),
            map_zero]
    have hψ_CX : ψ (MvPolynomial.C Polynomial.X) = (Polynomial.X : Polynomial R) := by
      simp [ψ, scale1]
    have hψ_B := congrArg (Polynomial.map ψ) hB
    rw [Polynomial.map_map] at hψ_B
    have hψ_shift : (shiftB (MvPolynomial.C Polynomial.X) (monicStatePolyLift K a)).map ψ =
        shiftB (Polynomial.X : Polynomial R) (P0.map Polynomial.C) := by
      rw [shiftB_def, shiftB_def]
      simp only [Polynomial.map_sub, Polynomial.map_C, Polynomial.map_X, Polynomial.map_comp,
        hψ_poly, hψ_CX]
    rw [hψ_shift] at hψ_B
    have hc := congrArg (fun p : Polynomial (Polynomial R) => p.coeff (a - 1 - j.1)) hψ_B
    rw [Polynomial.coeff_map, coeff_monicStatePoly_sub, RingHom.comp_apply,
      expDerivMvPolyHom_apply] at hc
    rw [← hc]
    obtain ⟨N, hN⟩ := B_deriv_locallyNilpotent K a (MvPolynomial.X j)
    rw [expDerivMvPoly_eq_sum _ _ hN, expDerivPoly_eq_sum _ _ hN, map_sum, Polynomial.map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hψ_mon : ψ (MvPolynomial.C (Polynomial.monomial n ((n.factorial : K)⁻¹))) =
        Polynomial.C (algebraMap K R (n.factorial : K)⁻¹) * (Polynomial.X : Polynomial R) ^ n := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow, hψ_CX]
      simp [ψ, scale1]
    have hψ_mapC : ∀ g : MvPolynomial (Fin a) K,
        ψ (MvPolynomial.map Polynomial.C g) = Polynomial.C (ev0 g) := by
      intro g
      induction g using MvPolynomial.induction_on with
      | C c => simp [ψ, ev0, scale1]
      | add g₁ g₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
      | mul_X g₁ k ih =>
        rw [map_mul, MvPolynomial.map_X, map_mul, ih, map_mul, MvPolynomial.aeval_X]
        simp [ψ, ev0]
    rw [map_mul, hψ_mon, hψ_mapC, Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
      show (ev0.toRingHom : MvPolynomial (Fin a) K → R) = ev0 from rfl,
      map_smul, Algebra.smul_def, map_mul]
    ring
  exact AlgHom.congr_fun hEq f

omit [CharZero K] in
/-- Helper: evaluating `evalAtMonic f (P_branch)` at a scalar endpoint `c : R` equals
`evalAtMonic f (P_branch.map (evalRingHom c))`. -/
private theorem eval_evalAtMonic_branch {R : Type*} [CommRing R] [Algebra K R] {a : ℕ}
    (f : MvPolynomial (Fin a) K) (P : Polynomial (Polynomial R)) (c : R) :
    (evalAtMonic K a f P).eval c =
      evalAtMonic K a f (P.map (Polynomial.evalRingHom c)) := by
  let φ : Polynomial R →ₐ[K] R := (Polynomial.aeval (R := R) c).restrictScalars K
  have hcomp : φ.comp (MvPolynomial.aeval (fun j : Fin a => P.coeff (a - 1 - j.1))) =
      MvPolynomial.aeval
        (fun j : Fin a => (P.map (Polynomial.evalRingHom c)).coeff (a - 1 - j.1)) := by
    apply MvPolynomial.algHom_ext; intro j
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, Polynomial.coeff_map]
    rfl
  exact AlgHom.congr_fun hcomp f

/-- **Integral representation of `T_map`**: whenever `B_centered Ψ = H` and `A_centered Φ = -H`,
`T_map Φ Ψ = K_op H`. -/
theorem T_map_eq_K_op {a : ℕ} (ha : 1 ≤ a) {Φ Ψ H : MvPolynomial (Fin a) K}
    (hB : B_centered K a ha Ψ = H) (hA : A_centered K a ha Φ = -H) :
    T_map K ha Φ Ψ = K_op K ha H := by
  let x : MvPolynomial (Fin a) K[X] := MvPolynomial.C Polynomial.X
  let xhalf : MvPolynomial (Fin a) K[X] := ((2 : K)⁻¹) • x
  let P0 : Polynomial (MvPolynomial (Fin a) K[X]) :=
    (centeredToMonicPoly K a ha).map (MvPolynomial.map Polynomial.C)
  let P1 : Polynomial (MvPolynomial (Fin a) K[X]) := stateP1 K a x P0
  let P2 : Polynomial (MvPolynomial (Fin a) K[X]) := stateP2 K a x P0
  let P3 : Polynomial (MvPolynomial (Fin a) K[X]) := stateP3 K a x P0
  have hP0 : IsMonicDeg a P0 := isMonicDeg_map _ (isMonicDeg_centeredToMonicPoly K a ha)
  have hP1 : IsMonicDeg a P1 := isMonicDeg_shiftAhalf K hP0 x
  have hP2 : IsMonicDeg a P2 := isMonicDeg_shiftB hP1 x
  have h2x : (2 • (Polynomial.X : Polynomial (MvPolynomial (Fin a) K[X]))).eval xhalf = x := by
    rw [two_nsmul, Polynomial.eval_add, Polynomial.eval_X]
    simp only [xhalf, Algebra.smul_def]
    have h2 : algebraMap K (MvPolynomial (Fin a) K[X]) (2 : K)⁻¹ +
        algebraMap K (MvPolynomial (Fin a) K[X]) (2 : K)⁻¹ = 1 := by
      rw [← map_add]
      have h2K : (2 : K)⁻¹ + (2 : K)⁻¹ = 1 := by
        have hne : (2 : K) ≠ 0 := two_ne_zero
        field_simp [hne]; ring
      rw [h2K, map_one]
    linear_combination x * h2
  have h20 : (2 • (Polynomial.X : Polynomial (MvPolynomial (Fin a) K[X]))).eval 0 = 0 := by simp
  have hmap_Ah : ∀ (Q : Polynomial (MvPolynomial (Fin a) K[X])),
      (shiftAhalf K a (2 • (Polynomial.X : Polynomial (MvPolynomial (Fin a) K[X])))
          (Q.map Polynomial.C)).map (Polynomial.evalRingHom xhalf) = shiftAhalf K a x Q ∧
      (shiftAhalf K a (2 • (Polynomial.X : Polynomial (MvPolynomial (Fin a) K[X])))
          (Q.map Polynomial.C)).map (Polynomial.evalRingHom 0) = Q := by
    intro Q
    have hQ : ∀ c : MvPolynomial (Fin a) K[X],
        (Q.map Polynomial.C).map (Polynomial.evalRingHom c) = Q := by
      intro c; rw [Polynomial.map_map]; refine poly_ext fun k => ?_; simp
    have hC2 : ∀ c : MvPolynomial (Fin a) K[X],
        Polynomial.evalRingHom c
          (algebraMap K (Polynomial (MvPolynomial (Fin a) K[X])) (2 : K)⁻¹) =
        algebraMap K (MvPolynomial (Fin a) K[X]) (2 : K)⁻¹ := by intro c; simp
    refine ⟨?_, ?_⟩
    · rw [shiftAhalf_def, shiftAhalf_def]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sub,
        Polynomial.map_pow, Polynomial.map_X, Polynomial.map_comp, hQ, hC2]
      change Q.comp (Polynomial.X + Polynomial.C ((2 • Polynomial.X).eval xhalf)) +
        Polynomial.C (algebraMap K (MvPolynomial (Fin a) K[X]) (2 : K)⁻¹) *
          ((Polynomial.X + Polynomial.C ((2 • Polynomial.X).eval xhalf)) ^ a - Polynomial.X ^ a) =
        _
      rw [h2x]
    · rw [shiftAhalf_def]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sub,
        Polynomial.map_pow, Polynomial.map_X, Polynomial.map_comp, hQ, hC2]
      change Q.comp (Polynomial.X + Polynomial.C ((2 • Polynomial.X).eval 0)) +
        Polynomial.C (algebraMap K (MvPolynomial (Fin a) K[X]) (2 : K)⁻¹) *
          ((Polynomial.X + Polynomial.C ((2 • Polynomial.X).eval 0)) ^ a - Polynomial.X ^ a) = _
      rw [h20]; simp
  have hmap_B : ∀ (Q : Polynomial (MvPolynomial (Fin a) K[X])),
      (shiftB (Polynomial.X : Polynomial (MvPolynomial (Fin a) K[X])) (Q.map Polynomial.C)).map
        (Polynomial.evalRingHom x) = shiftB x Q ∧
      (shiftB (Polynomial.X : Polynomial (MvPolynomial (Fin a) K[X])) (Q.map Polynomial.C)).map
        (Polynomial.evalRingHom 0) = Q := by
    intro Q
    have hQ : ∀ c : MvPolynomial (Fin a) K[X],
        (Q.map Polynomial.C).map (Polynomial.evalRingHom c) = Q := by
      intro c; rw [Polynomial.map_map]; refine poly_ext fun k => ?_; simp
    refine ⟨?_, ?_⟩
    · rw [shiftB_def, shiftB_def]
      simp only [Polynomial.map_sub, Polynomial.map_C, Polynomial.map_X, Polynomial.map_comp, hQ]
      change Q.comp (Polynomial.X -
        Polynomial.C ((Polynomial.X : Polynomial (MvPolynomial (Fin a) K[X])).eval x)) = _
      simp
    · rw [shiftB_def]
      simp only [Polynomial.map_sub, Polynomial.map_C, Polynomial.map_X, Polynomial.map_comp, hQ]
      change Q.comp (Polynomial.X -
        Polynomial.C ((Polynomial.X : Polynomial (MvPolynomial (Fin a) K[X])).eval 0)) = Q
      simp
  have hA_symm : A_deriv K a ((centeredEquiv K a ha).symm Φ) =
      -((centeredEquiv K a ha).symm H) := by
    apply (centeredEquiv K a ha).injective
    rw [map_neg, AlgEquiv.apply_symm_apply]
    exact hA
  have hB_symm : B_deriv K a ((centeredEquiv K a ha).symm Ψ) =
      (centeredEquiv K a ha).symm H := by
    apply (centeredEquiv K a ha).injective
    rw [AlgEquiv.apply_symm_apply]
    exact hB
  have hbranchA : ∀ (Q : Polynomial (MvPolynomial (Fin a) K[X])), IsMonicDeg a Q →
      evalAtMonicCentered K ha Φ (shiftAhalf K a x Q) - evalAtMonicCentered K ha Φ Q =
        -defInt (evalAtMonicCentered K ha H
          (shiftAhalf K a (2 • (Polynomial.X : Polynomial (MvPolynomial (Fin a) K[X])))
            (Q.map Polynomial.C))) 0 xhalf := by
    intro Q hQ
    let p : Polynomial (MvPolynomial (Fin a) K[X]) := evalAtMonicCentered K ha Φ
      (shiftAhalf K a (2 • (Polynomial.X : Polynomial (MvPolynomial (Fin a) K[X])))
        (Q.map Polynomial.C))
    have hp_deriv : p.derivative = -evalAtMonicCentered K ha H
        (shiftAhalf K a (2 • (Polynomial.X : Polynomial (MvPolynomial (Fin a) K[X])))
          (Q.map Polynomial.C)) := by
      unfold p evalAtMonicCentered
      rw [evalAtMonic_shiftAhalf_eq_expDerivPoly K ha _ hQ,
        evalAtMonic_shiftAhalf_eq_expDerivPoly K ha _ hQ,
        Polynomial.derivative_map, derivative_expDerivPoly, hA_symm]
      have hneg : expDerivPoly (A_deriv K a) (A_deriv_locallyNilpotent K a)
          (-((centeredEquiv K a ha).symm H)) =
          -expDerivPoly (A_deriv K a) (A_deriv_locallyNilpotent K a)
            ((centeredEquiv K a ha).symm H) :=
        map_neg (expDerivHom K (A_deriv K a) (A_deriv_locallyNilpotent K a)) _
      rw [hneg, Polynomial.map_neg]
    have hftc := defInt_derivative p 0 xhalf
    rw [hp_deriv, defInt_neg] at hftc
    rw [hftc]
    unfold p evalAtMonicCentered
    rw [eval_evalAtMonic_branch, eval_evalAtMonic_branch, (hmap_Ah Q).1, (hmap_Ah Q).2]
  have hbranchB : ∀ (Q : Polynomial (MvPolynomial (Fin a) K[X])), IsMonicDeg a Q →
      evalAtMonicCentered K ha Ψ (shiftB x Q) - evalAtMonicCentered K ha Ψ Q =
        defInt (evalAtMonicCentered K ha H
          (shiftB (Polynomial.X : Polynomial (MvPolynomial (Fin a) K[X]))
            (Q.map Polynomial.C))) 0 x := by
    intro Q hQ
    let p : Polynomial (MvPolynomial (Fin a) K[X]) := evalAtMonicCentered K ha Ψ
      (shiftB (Polynomial.X : Polynomial (MvPolynomial (Fin a) K[X])) (Q.map Polynomial.C))
    have hp_deriv : p.derivative = evalAtMonicCentered K ha H
        (shiftB (Polynomial.X : Polynomial (MvPolynomial (Fin a) K[X])) (Q.map Polynomial.C)) := by
      unfold p evalAtMonicCentered
      rw [evalAtMonic_shiftB_eq_expDerivPoly K ha _ hQ,
        evalAtMonic_shiftB_eq_expDerivPoly K ha _ hQ,
        Polynomial.derivative_map, derivative_expDerivPoly, hB_symm]
    have hftc := defInt_derivative p 0 x
    rw [hp_deriv] at hftc
    rw [hftc]
    unfold p evalAtMonicCentered
    rw [eval_evalAtMonic_branch, eval_evalAtMonic_branch, (hmap_B Q).1, (hmap_B Q).2]
  unfold T_map K_op branchState1 branchState2 branchState3
  change evalAtMonicCentered K ha Φ (shiftAhalf K a x P0) - evalAtMonicCentered K ha Φ P0 +
      (evalAtMonicCentered K ha Ψ (shiftB x P1) - evalAtMonicCentered K ha Ψ P1) +
      (evalAtMonicCentered K ha Φ (shiftAhalf K a x P2) - evalAtMonicCentered K ha Φ P2) = _
  rw [hbranchA P0 hP0, hbranchB P1 hP1, hbranchA P2 hP2]
  ring

/-! ### Exported definitional equations for downstream modules -/

omit [CharZero K] in
theorem centeredStatePoly_def (a : ℕ) :
    centeredStatePoly K a =
      Polynomial.X ^ a + ∑ j : Fin a,
        if j.1 = 0 then 0 else Polynomial.C (MvPolynomial.X j) * Polynomial.X ^ (a - 1 - j.1) := by
  rfl

omit [CharZero K] in
theorem centeredToMonicPoly_def (a : ℕ) (ha : 1 ≤ a) :
    centeredToMonicPoly K a ha =
      (centeredStatePoly K a).comp
        (Polynomial.X - Polynomial.C (MvPolynomial.X ⟨0, by omega⟩)) := by
  rfl

omit [CharZero K] in
theorem evalAtMonic_def {R : Type*} [CommRing R] [Algebra K R] (a : ℕ)
    (f : MvPolynomial (Fin a) K) (P : Polynomial R) :
    evalAtMonic K a f P = MvPolynomial.aeval (fun j : Fin a => P.coeff (a - 1 - j.1)) f := by
  rfl

theorem evalAtMonicCentered_def {R : Type*} [CommRing R] [Algebra K R] {a : ℕ} (ha : 1 ≤ a)
    (Φ : MvPolynomial (Fin a) K) (P : Polynomial R) :
    evalAtMonicCentered K ha Φ P = evalAtMonic K a ((centeredEquiv K a ha).symm Φ) P := by
  rfl

omit [CharZero K] in
theorem stateP1_def {R : Type*} [CommRing R] [Algebra K R] (a : ℕ) (x : R) (P0 : Polynomial R) :
    stateP1 K a x P0 = shiftAhalf K a x P0 := by rfl

omit [CharZero K] in
theorem stateP2_def {R : Type*} [CommRing R] [Algebra K R] (a : ℕ) (x : R) (P0 : Polynomial R) :
    stateP2 K a x P0 = shiftB x (stateP1 K a x P0) := by rfl

omit [CharZero K] in
theorem stateP3_def {R : Type*} [CommRing R] [Algebra K R] (a : ℕ) (x : R) (P0 : Polynomial R) :
    stateP3 K a x P0 = shiftAhalf K a x (stateP2 K a x P0) := by rfl

omit [CharZero K] in
theorem branchState1_def {R : Type*} [CommRing R] [Algebra K R] (a : ℕ) (P0 : Polynomial R) :
    branchState1 K a P0 =
      shiftAhalf K a (2 • (Polynomial.X : Polynomial R)) (P0.map Polynomial.C) := by
  rfl

omit [CharZero K] in
theorem branchState2_def {R : Type*} [CommRing R] [Algebra K R] (a : ℕ) (x : R)
    (P0 : Polynomial R) :
    branchState2 K a x P0 =
      shiftB (Polynomial.X : Polynomial R) ((stateP1 K a x P0).map Polynomial.C) := by rfl

omit [CharZero K] in
theorem branchState3_def {R : Type*} [CommRing R] [Algebra K R] (a : ℕ) (x : R)
    (P0 : Polynomial R) :
    branchState3 K a x P0 =
      shiftAhalf K a (2 • (Polynomial.X : Polynomial R)) ((stateP2 K a x P0).map Polynomial.C) := by
  rfl

theorem T_map_def {a : ℕ} (ha : 1 ≤ a) (Φ Ψ : MvPolynomial (Fin a) K) :
    T_map K ha Φ Ψ =
      let x : MvPolynomial (Fin a) K[X] := MvPolynomial.C Polynomial.X
      let P0 : Polynomial (MvPolynomial (Fin a) K[X]) :=
        (centeredToMonicPoly K a ha).map (MvPolynomial.map Polynomial.C)
      evalAtMonicCentered K ha Φ (stateP1 K a x P0) - evalAtMonicCentered K ha Φ P0 +
        (evalAtMonicCentered K ha Ψ (stateP2 K a x P0) -
          evalAtMonicCentered K ha Ψ (stateP1 K a x P0)) +
        (evalAtMonicCentered K ha Φ (stateP3 K a x P0) -
          evalAtMonicCentered K ha Φ (stateP2 K a x P0)) := by rfl

theorem K_op_def {a : ℕ} (ha : 1 ≤ a) (H : MvPolynomial (Fin a) K) :
    K_op K ha H =
      let x : MvPolynomial (Fin a) K[X] := MvPolynomial.C Polynomial.X
      let xhalf : MvPolynomial (Fin a) K[X] := ((2 : K)⁻¹) • x
      let P0 : Polynomial (MvPolynomial (Fin a) K[X]) :=
        (centeredToMonicPoly K a ha).map (MvPolynomial.map Polynomial.C)
      (-defInt (evalAtMonicCentered K ha H (branchState1 K a P0)) 0 xhalf) +
        defInt (evalAtMonicCentered K ha H (branchState2 K a x P0)) 0 x -
        defInt (evalAtMonicCentered K ha H (branchState3 K a x P0)) 0 xhalf := by rfl

omit [CharZero K] in
theorem potentialSpace_def (a : ℕ) (ha : 2 ≤ a) :
    potentialSpace K a ha =
      let h : MvPolynomial (Fin a) K := MvPolynomial.X ⟨0, by omega⟩
      Submodule.span K
        ({h ^ (2 * a + 1)} ∪
         {p | ∃ i : Fin a, 1 ≤ i.1 ∧ p = MvPolynomial.X i * h ^ (2 * a + 1 - (i.1 + 1))} ∪
         {p | ∃ (i j : Fin a), 1 ≤ i.1 ∧ i.1 ≤ j.1 ∧
           p = MvPolynomial.X i * MvPolynomial.X j *
             h ^ (2 * a + 1 - (i.1 + 1) - (j.1 + 1))}) := by rfl

theorem A_centered_apply (a : ℕ) (ha : 1 ≤ a) (Φ : MvPolynomial (Fin a) K) :
    A_centered K a ha Φ =
      centeredEquiv K a ha (A_deriv K a ((centeredEquiv K a ha).symm Φ)) := by rfl

theorem B_centered_apply (a : ℕ) (ha : 1 ≤ a) (Φ : MvPolynomial (Fin a) K) :
    B_centered K a ha Φ =
      centeredEquiv K a ha (B_deriv K a ((centeredEquiv K a ha).symm Φ)) := by rfl

omit [CharZero K] in
theorem isMonicDeg_iff {R : Type*} [CommRing R] {a : ℕ} {P : Polynomial R} :
    IsMonicDeg a P ↔ P.coeff a = 1 ∧ ∀ k, a < k → P.coeff k = 0 := by rfl

omit [CharZero K] in
theorem isMonicDeg_X_pow {R : Type*} [CommRing R] (a : ℕ) :
    IsMonicDeg a (Polynomial.X ^ a : Polynomial R) := by
  refine ⟨by simp, fun k hk => ?_⟩
  simp [show k ≠ a by omega]

theorem centeredEquiv_symm_apply (a : ℕ) (ha : 1 ≤ a) (Φ : MvPolynomial (Fin a) K) :
    (centeredEquiv K a ha).symm Φ = centeredToYHom K a ha Φ := by rfl

omit [CharZero K] in
theorem centeredToYHom_def (a : ℕ) (ha : 1 ≤ a) :
    centeredToYHom K a ha =
      let hOfY : MvPolynomial (Fin a) K := -((a : K)⁻¹) • MvPolynomial.X ⟨0, by omega⟩
      let COfY : Polynomial (MvPolynomial (Fin a) K) :=
        (monicStatePoly K a).comp (Polynomial.X + Polynomial.C hOfY)
      MvPolynomial.aeval fun j : Fin a =>
        if j.1 = 0 then hOfY else COfY.coeff (a - 1 - j.1) := by rfl

theorem centeredEquiv_symm_X_zero (a : ℕ) (ha : 1 ≤ a) :
    (centeredEquiv K a ha).symm (MvPolynomial.X ⟨0, by omega⟩) =
      -((a : K)⁻¹) • MvPolynomial.X ⟨0, by omega⟩ := by
  rw [centeredEquiv_symm_apply, centeredToYHom_def]
  simp

end CenteredCoords

end Papers.arxiv_2609_18692
