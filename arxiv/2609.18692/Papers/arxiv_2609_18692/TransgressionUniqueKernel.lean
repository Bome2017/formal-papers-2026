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

public import Papers.arxiv_2609_18692.TransgressionUniqueAux
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Quadratic and Linear Kernel Analysis for Transgression Uniqueness (Lemma 4.3, Appendix A)

This module solves the quadratic kernel equation `(A_0 + B_0)(A_0 + 2 B_0) Δ^{(2)} = 0` via the
unitriangular automorphisms `shiftEquiv`, computes `cPart 2 (Q_centered)`, proves the exact
annihilation `(A^2 + 3 B A + 2 B^2)(y_a^2) = 0` for `a ≥ 3`, and proves vanishing of the linear
part `cPart 1`.
-/

public section

namespace Papers.arxiv_2609_18692

open scoped Polynomial

section TransgressionUniqueKernel

variable (K : Type*) [Field K] [CharZero K]

/-! ### Solving `(A_0 + B_0)(A_0 + 2 B_0) Δ^{(2)} = 0` via shifted polynomials `R(v - α h)` -/

/-- The remainder polynomial `R(v) = C(v) - v^a = ∑_{p=0}^{a-2} c_{a-p} v^p`. -/
noncomputable def R_poly (a : ℕ) : Polynomial (MvPolynomial (Fin a) K) :=
  ∑ p : Fin (a - 1),
    Polynomial.C (MvPolynomial.X ⟨a - 1 - p.1, by omega⟩) * Polynomial.X ^ p.1

omit [CharZero K] in
theorem coeff_R_poly {a : ℕ} (p : ℕ) :
    (R_poly K a).coeff p =
      if hp : p < a - 1 then MvPolynomial.X ⟨a - 1 - p, by omega⟩ else 0 := by
  unfold R_poly
  rw [poly_coeff_sum]
  by_cases hp : p < a - 1
  · rw [dite_eq_left hp, Finset.sum_eq_single (⟨p, hp⟩ : Fin (a - 1))]
    · simp
    · intro q _ hqp
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (fun h => hqp (Fin.ext h.symm))]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [dite_eq_right hp]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]

omit [CharZero K] in
private theorem polyMapAdd_A0_R_poly {a : ℕ} (ha : 1 ≤ a) :
    polyMapAdd (A0_deriv K a ha).toAddMonoidHom (R_poly K a) = -(R_poly K a).derivative := by
  refine poly_ext fun p => ?_
  rw [coeff_polyMapAdd, Polynomial.coeff_neg, Polynomial.coeff_derivative, coeff_R_poly,
    coeff_R_poly]
  by_cases hp : p < a - 1
  · rw [dite_eq_left hp]
    change A0_deriv K a ha (MvPolynomial.X ⟨a - 1 - p, by omega⟩) = _
    rw [A0_deriv_X_pos K ha ⟨a - 1 - p, by omega⟩ (by dsimp; omega)]
    by_cases hp1 : p + 1 < a - 1
    · rw [dite_eq_left hp1, dite_eq_left (by dsimp; omega)]
      have hidx : (⟨a - 1 - p - 1, by omega⟩ : Fin a) = ⟨a - 1 - (p + 1), by omega⟩ := by
        ext; dsimp; omega
      have hcoef : (a - (a - 1 - p) : ℕ) = p + 1 := by omega
      rw [hidx, hcoef, neg_smul, Algebra.smul_def, map_natCast, Nat.cast_add, Nat.cast_one]
      ring
    · rw [dite_eq_right hp1, dite_eq_right (by dsimp; omega)]; simp
  · rw [dite_eq_right hp, dite_eq_right (by omega)]; simp

/-- The shifted polynomial `R(v - α h)`. -/
noncomputable def shiftR (a : ℕ) (ha : 1 ≤ a) (α : K) :
    Polynomial (MvPolynomial (Fin a) K) :=
  (R_poly K a).comp (Polynomial.X - Polynomial.C (α • MvPolynomial.X ⟨0, by omega⟩))

/-- The unitriangular `K`-algebra automorphism sending `h ↦ h` and `c_{a-p} ↦ [v^p] R(v - α h)`. -/
noncomputable def shiftHom (a : ℕ) (ha : 1 ≤ a) (α : K) :
    MvPolynomial (Fin a) K →ₐ[K] MvPolynomial (Fin a) K :=
  MvPolynomial.aeval fun j : Fin a =>
    if j.1 = 0 then MvPolynomial.X ⟨0, by omega⟩
    else (shiftR K a ha α).coeff (a - 1 - j.1)

omit [CharZero K] in
private theorem map_R_poly_shiftHom {a : ℕ} (ha : 1 ≤ a) (α : K) :
    (R_poly K a).map (shiftHom K a ha α).toRingHom = shiftR K a ha α := by
  refine poly_ext fun p => ?_
  rw [Polynomial.coeff_map, coeff_R_poly]
  by_cases hp : p < a - 1
  · rw [dite_eq_left hp]
    change shiftHom K a ha α (MvPolynomial.X ⟨a - 1 - p, by omega⟩) = _
    simp only [shiftHom, MvPolynomial.aeval_X, show a - 1 - p ≠ 0 by omega, ↓reduceIte,
      show a - 1 - (a - 1 - p) = p by omega]
  · rw [dite_eq_right hp, map_zero]
    symm
    have hdeg : (shiftR K a ha α).natDegree ≤ a - 2 := by
      unfold shiftR
      have hR : (R_poly K a).natDegree ≤ a - 2 := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro n hn; rw [coeff_R_poly, dite_eq_right (by omega)]
      have hlin : (Polynomial.X - Polynomial.C (α • MvPolynomial.X (⟨0, by omega⟩ : Fin a) :
          MvPolynomial (Fin a) K)).natDegree ≤ 1 := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro n hn
        simp [Polynomial.coeff_X, Polynomial.coeff_C, show 1 ≠ n by omega, show n ≠ 0 by omega]
      calc ((R_poly K a).comp _).natDegree
          ≤ (R_poly K a).natDegree * _ := Polynomial.natDegree_comp_le
        _ ≤ (a - 2) * 1 := Nat.mul_le_mul hR hlin
        _ = a - 2 := mul_one _
    by_cases ha2 : a = 1
    · subst ha2; simp [shiftR, R_poly]
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

omit [CharZero K] in
private theorem shiftHom_comp {a : ℕ} (ha : 1 ≤ a) (α β : K) :
    (shiftHom K a ha α).comp (shiftHom K a ha β) = shiftHom K a ha (α + β) := by
  apply MvPolynomial.algHom_ext; intro j
  simp only [AlgHom.comp_apply]
  by_cases hj : j.1 = 0
  · have hj' : j = ⟨0, ha⟩ := Fin.ext hj
    subst hj'; simp [shiftHom]
  · have hj1 : 1 ≤ j.1 := by omega
    simp only [shiftHom, MvPolynomial.aeval_X, show j.1 ≠ 0 by omega, ↓reduceIte]
    have hmap : (shiftR K a ha β).map (shiftHom K a ha α).toRingHom =
        shiftR K a ha (α + β) := by
      unfold shiftR
      rw [Polynomial.map_comp, map_R_poly_shiftHom, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_C]
      have hh : (shiftHom K a ha α).toRingHom (β • MvPolynomial.X ⟨0, by omega⟩) =
          β • MvPolynomial.X ⟨0, by omega⟩ := by
        change shiftHom K a ha α _ = _
        rw [map_smul]; simp [shiftHom]
      rw [hh, shiftR, Polynomial.comp_assoc]
      congr 1
      simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, add_smul, map_add]
      ring
    have hcoeff := congrArg (fun P : Polynomial (MvPolynomial (Fin a) K) =>
      P.coeff (a - 1 - j.1)) hmap
    rw [Polynomial.coeff_map] at hcoeff
    exact hcoeff

omit [CharZero K] in
private theorem shiftHom_zero {a : ℕ} (ha : 1 ≤ a) :
    shiftHom K a ha 0 = AlgHom.id K (MvPolynomial (Fin a) K) := by
  apply MvPolynomial.algHom_ext; intro j
  by_cases hj : j.1 = 0
  · have hj' : j = ⟨0, ha⟩ := Fin.ext hj
    subst hj'; simp [shiftHom]
  · simp only [shiftHom, MvPolynomial.aeval_X, hj, ↓reduceIte, AlgHom.id_apply,
      shiftR, zero_smul, map_zero, sub_zero, Polynomial.comp_X, coeff_R_poly,
      show a - 1 - j.1 < a - 1 by omega, ↓reduceDIte]
    congr 1; ext; dsimp; omega

/-- The centered-coordinate `K`-algebra automorphism induced by shifting the monic polynomial
variable by `α : K`, with inverse `shiftHom K a ha (-α)`. -/
noncomputable def shiftEquiv (a : ℕ) (ha : 1 ≤ a) (α : K) :
    MvPolynomial (Fin a) K ≃ₐ[K] MvPolynomial (Fin a) K :=
  AlgEquiv.ofAlgHom (shiftHom K a ha α) (shiftHom K a ha (-α))
    (by rw [shiftHom_comp, add_neg_cancel, shiftHom_zero])
    (by rw [shiftHom_comp, neg_add_cancel, shiftHom_zero])

omit [CharZero K] in
private theorem polyMapAdd_deriv_mul_local {A : Type*} [CommRing A] [Algebra K A]
    (D : Derivation K A A) (P Q : Polynomial A) :
    polyMapAdd D.toAddMonoidHom (P * Q) =
      polyMapAdd D.toAddMonoidHom P * Q + P * polyMapAdd D.toAddMonoidHom Q := by
  refine poly_ext fun k => ?_
  rw [coeff_polyMapAdd, Polynomial.coeff_mul, map_sum, Polynomial.coeff_add,
    Polynomial.coeff_mul, Polynomial.coeff_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij _ => ?_
  change D (P.coeff ij.1 * Q.coeff ij.2) = _
  rw [D.leibniz, coeff_polyMapAdd, coeff_polyMapAdd]
  change P.coeff ij.1 * D (Q.coeff ij.2) + Q.coeff ij.2 * D (P.coeff ij.1) =
    D (P.coeff ij.1) * Q.coeff ij.2 + P.coeff ij.1 * D (Q.coeff ij.2)
  ring

omit [CharZero K] in
private theorem polyMapAdd_deriv_pow_local {A : Type*} [CommRing A] [Algebra K A]
    (D : Derivation K A A) (P : Polynomial A) (n : ℕ) :
    polyMapAdd D.toAddMonoidHom (P ^ n) =
      (n : Polynomial A) * P ^ (n - 1) * polyMapAdd D.toAddMonoidHom P := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, zero_mul]
    refine poly_ext fun k => ?_
    rw [coeff_polyMapAdd, Polynomial.coeff_one, Polynomial.coeff_zero]
    split_ifs <;> simp [D.map_one_eq_zero]
  | succ n ih =>
    rw [pow_succ, polyMapAdd_deriv_mul_local, ih, Nat.add_sub_cancel]
    cases n with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel, Nat.cast_succ, Nat.cast_succ, Nat.cast_add, Nat.cast_one]
      ring

/-- Action of `A_0 + μ B` on `shiftR α`: `(α(3 - μ) - 1) (shiftR α)'`. -/
private theorem polyMapAdd_A0_add_smul_B_shiftR {a : ℕ} (ha : 1 ≤ a) (μ α : K) :
    polyMapAdd (A0_deriv K a ha + μ • B_centered K a ha).toAddMonoidHom (shiftR K a ha α) =
      Polynomial.C (MvPolynomial.C (α * (3 - μ) - 1)) * (shiftR K a ha α).derivative := by
  let D : Derivation K (MvPolynomial (Fin a) K) (MvPolynomial (Fin a) K) :=
    A0_deriv K a ha + μ • B_centered K a ha
  have hD_h : D (MvPolynomial.X ⟨0, by omega⟩) = MvPolynomial.C (μ - 3) := by
    change A0_deriv K a ha _ + μ • B_centered K a ha _ = _
    rw [A0_deriv_X_zero, B_centered_eq_pderiv, MvPolynomial.pderiv_X_self,
      MvPolynomial.smul_eq_C_mul,
      mul_one, ← map_add]
    congr 1; ring
  have hD_R : polyMapAdd D.toAddMonoidHom (R_poly K a) = -(R_poly K a).derivative := by
    refine poly_ext fun p => ?_
    rw [coeff_polyMapAdd, Polynomial.coeff_neg, Polynomial.coeff_derivative, coeff_R_poly]
    by_cases hp : p < a - 1
    · rw [dite_eq_left hp]
      have hB0 : B_centered K a ha (MvPolynomial.X ⟨a - 1 - p, by omega⟩) = 0 := by
        rw [B_centered_eq_pderiv, MvPolynomial.pderiv_X_of_ne (fun h => by
          have := congrArg Fin.val h; dsimp at this; omega)]
      change A0_deriv K a ha _ + μ • B_centered K a ha _ = _
      rw [hB0, smul_zero, add_zero]
      have hA0 := congrArg (fun P => P.coeff p) (polyMapAdd_A0_R_poly K ha)
      rw [coeff_polyMapAdd, coeff_R_poly, dite_eq_left hp, Polynomial.coeff_neg,
        Polynomial.coeff_derivative] at hA0
      exact hA0
    · rw [dite_eq_right hp, coeff_R_poly, dite_eq_right (by omega)]; simp
  -- Chain rule for `D` on `P.comp (X - C (α • h))`
  let lin : Polynomial (MvPolynomial (Fin a) K) :=
    Polynomial.X - Polynomial.C (α • MvPolynomial.X ⟨0, by omega⟩)
  have hD_lin : polyMapAdd D.toAddMonoidHom lin =
      Polynomial.C (MvPolynomial.C (α * (3 - μ))) := by
    refine poly_ext fun k => ?_
    rw [coeff_polyMapAdd]
    change D ((Polynomial.X - Polynomial.C (α • (MvPolynomial.X ⟨0, by omega⟩ :
      MvPolynomial (Fin a) K))).coeff k) = _
    rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_C]
    by_cases hk0 : k = 0
    · subst hk0
      rw [ite_eq_right Nat.one_ne_zero, ite_eq_left rfl, ite_eq_left rfl, zero_sub, map_neg,
        D.map_smul, hD_h, MvPolynomial.smul_eq_C_mul, ← map_mul, ← map_neg]
      congr 1; ring
    · by_cases hk1 : k = 1
      · subst hk1; simp [D.map_one_eq_zero]
      · simp [hk0, Ne.symm hk1]
  have hchain : ∀ P : Polynomial (MvPolynomial (Fin a) K),
      polyMapAdd D.toAddMonoidHom (P.comp lin) =
        (polyMapAdd D.toAddMonoidHom P).comp lin +
          Polynomial.C (MvPolynomial.C (α * (3 - μ))) * (P.derivative.comp lin) := by
    intro P
    induction P using Polynomial.induction_on' with
    | add p q ihp ihq =>
      rw [Polynomial.add_comp, polyMapAdd_add, ihp, ihq, polyMapAdd_add, Polynomial.add_comp,
        Polynomial.derivative_add, Polynomial.add_comp]
      ring
    | monomial k c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, polyMapAdd_deriv_mul_local,
        polyMapAdd_C_mul_X_pow, polyMapAdd_deriv_pow_local, hD_lin,
        Polynomial.derivative_C_mul, Polynomial.derivative_X_pow,
        Polynomial.mul_comp, Polynomial.C_comp, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp]
      have hCc : polyMapAdd D.toAddMonoidHom (Polynomial.C c) = Polynomial.C (D c) := by
        simpa using polyMapAdd_C_mul_X_pow D.toAddMonoidHom c 0
      rw [hCc, map_natCast Polynomial.C]
      change Polynomial.C (D c) * lin ^ k + _ = Polynomial.C (D c) * lin ^ k + _
      ring
  have hder_shift : (shiftR K a ha α).derivative = (R_poly K a).derivative.comp lin := by
    unfold shiftR
    rw [Polynomial.derivative_comp]
    have hlin' : lin.derivative = 1 := by simp [lin]
    rw [hlin', one_mul]
  change polyMapAdd D.toAddMonoidHom ((R_poly K a).comp lin) = _
  rw [hchain (R_poly K a), hD_R, Polynomial.neg_comp, hder_shift,
    map_sub, map_one, map_sub, map_one]
  ring

omit [CharZero K] in
/-- Preserving `wtDeg` and exact `cDeg` under `shiftHom`. -/
private theorem hasWtCDeg_shiftHom {a W C : ℕ} (ha : 1 ≤ a) (α : K) {f : MvPolynomial (Fin a) K}
    (hf : ∀ m ∈ f.support, wtDeg m = W ∧ cDeg m = C) :
    ∀ m ∈ (shiftHom K a ha α f).support, wtDeg m = W ∧ cDeg m = C := by
  have hgen : ∀ j : Fin a,
      ∀ m ∈ (shiftHom K a ha α (MvPolynomial.X j)).support,
        wtDeg m = j.1 + 1 ∧ cDeg m = (if j.1 = 0 then 0 else 1) := by
    intro j m hm
    by_cases hj : j.1 = 0
    · have hj' : j = ⟨0, ha⟩ := Fin.ext hj
      subst hj'
      simp only [shiftHom, MvPolynomial.aeval_X, ↓reduceIte, MvPolynomial.support_X,
        Finset.mem_singleton] at hm
      subst hm; simp [wtDeg_single, cDeg_single]
    · simp only [shiftHom, MvPolynomial.aeval_X, hj, ↓reduceIte] at hm
      unfold shiftR R_poly at hm
      rw [Polynomial.sum_comp, poly_coeff_sum] at hm
      have hne := MvPolynomial.mem_support_iff.mp hm
      rw [MvPolynomial.coeff_sum] at hne
      obtain ⟨p, _, hp_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have hp_lt : p.1 < a - 1 := p.2
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
        sub_eq_add_neg, add_pow, Finset.mul_sum, poly_coeff_sum, MvPolynomial.coeff_sum] at hp_ne
      obtain ⟨k, hk_mem, hk_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp_ne
      have hk_le : k ≤ p.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
      rw [← Polynomial.C_neg, ← Polynomial.C_pow, ← map_natCast Polynomial.C,
        show Polynomial.C (MvPolynomial.X (⟨a - 1 - p.1, by omega⟩ : Fin a)) *
            (Polynomial.X ^ k *
              Polynomial.C ((-(α • (MvPolynomial.X ⟨0, by omega⟩ :
                MvPolynomial (Fin a) K))) ^ (p.1 - k)) *
              Polynomial.C (p.1.choose k : MvPolynomial (Fin a) K)) =
          Polynomial.C (((p.1.choose k : K) * (-α) ^ (p.1 - k)) •
            (MvPolynomial.X ⟨a - 1 - p.1, by omega⟩ *
              (MvPolynomial.X ⟨0, by omega⟩ : MvPolynomial (Fin a) K) ^ (p.1 - k))) *
            Polynomial.X ^ k by
            have hpow : (-(α • (MvPolynomial.X ⟨0, by omega⟩ :
                MvPolynomial (Fin a) K))) ^ (p.1 - k) =
                ((-α) ^ (p.1 - k)) • (MvPolynomial.X ⟨0, by omega⟩ :
                  MvPolynomial (Fin a) K) ^ (p.1 - k) := by
              rw [← neg_smul, smul_pow]
            rw [hpow]
            simp only [Algebra.smul_def, map_mul, map_natCast]
            ring,
        Polynomial.coeff_C_mul_X_pow] at hk_ne
      split_ifs at hk_ne with hkj
      · rw [MvPolynomial.coeff_smul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial] at hk_ne
        split_ifs at hk_ne with hmeq
        · subst hmeq
          rw [wtDeg_add, wtDeg_single, wtDeg_single, cDeg_add, cDeg_single, cDeg_single]
          simp only [show a - 1 - p.1 ≠ 0 by omega, ↓reduceIte, add_zero, zero_add, mul_one,
            one_mul]
          refine ⟨by omega, by simp [hj]⟩
        · simp at hk_ne
      · simp at hk_ne
  have hprod : ∀ m ∈ f.support, ∀ d ∈ (shiftHom K a ha α (MvPolynomial.monomial m 1)).support,
      wtDeg d = wtDeg m ∧ cDeg d = cDeg m := by
    intro m _
    have hprod_eq : MvPolynomial.monomial m (1 : K) =
        ∏ j : Fin a, (MvPolynomial.X j : MvPolynomial (Fin a) K) ^ m j := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rw [hprod_eq, map_prod]
    have hmul_pres : ∀ (W₁ C₁ W₂ C₂ : ℕ) (p q : MvPolynomial (Fin a) K),
        (∀ d ∈ p.support, wtDeg d = W₁ ∧ cDeg d = C₁) →
        (∀ d ∈ q.support, wtDeg d = W₂ ∧ cDeg d = C₂) →
        ∀ d ∈ (p * q).support, wtDeg d = W₁ + W₂ ∧ cDeg d = C₁ + C₂ := by
      intro W₁ C₁ W₂ C₂ p q hp hq d hd
      rcases Finset.mem_add.mp (MvPolynomial.support_mul p q hd) with ⟨d₁, hd₁, d₂, hd₂, rfl⟩
      rw [wtDeg_add, cDeg_add]
      exact ⟨by rw [(hp d₁ hd₁).1, (hq d₂ hd₂).1], by rw [(hp d₁ hd₁).2, (hq d₂ hd₂).2]⟩
    have hpow_pres : ∀ (W₁ C₁ n : ℕ) (p : MvPolynomial (Fin a) K),
        (∀ d ∈ p.support, wtDeg d = W₁ ∧ cDeg d = C₁) →
        ∀ d ∈ (p ^ n).support, wtDeg d = n * W₁ ∧ cDeg d = n * C₁ := by
      intro W₁ C₁ n p hp
      induction n with
      | zero =>
        intro d hd; simp only [pow_zero] at hd
        have : d = 0 := by
          have h1 := MvPolynomial.mem_support_iff.mp hd
          rw [MvPolynomial.coeff_one] at h1
          split_ifs at h1 with h
          · exact h.symm
          · exact absurd rfl h1
        subst this; simp [wtDeg_def, cDeg_def]
      | succ n ih =>
        rw [pow_succ']
        intro d hd
        obtain ⟨hw, hc⟩ := hmul_pres W₁ C₁ (n * W₁) (n * C₁) p (p ^ n) hp ih d hd
        exact ⟨by rw [hw]; ring, by rw [hc]; ring⟩
    have hfin : ∀ S : Finset (Fin a),
        ∀ d ∈ (∏ j ∈ S, shiftHom K a ha α (MvPolynomial.X j) ^ m j).support,
          wtDeg d = (∑ j ∈ S, (j.1 + 1) * m j) ∧
          cDeg d = (∑ j ∈ S, if j.1 = 0 then 0 else m j) := by
      intro S
      classical
      induction S using Finset.induction_on with
      | empty =>
        intro d hd; simp only [Finset.prod_empty] at hd
        have : d = 0 := by
          have h1 := MvPolynomial.mem_support_iff.mp hd
          rw [MvPolynomial.coeff_one] at h1
          split_ifs at h1 with h
          · exact h.symm
          · exact absurd rfl h1
        subst this; simp [wtDeg_def, cDeg_def]
      | insert j S hjS ih =>
        rw [Finset.prod_insert hjS, Finset.sum_insert hjS, Finset.sum_insert hjS]
        intro d hd
        have hjp := hpow_pres (j.1 + 1) (if j.1 = 0 then 0 else 1) (m j) _ (hgen j)
        obtain ⟨hw, hc⟩ := hmul_pres _ _ _ _ _ _ hjp ih d hd
        refine ⟨by rw [hw]; ring, by rw [hc]; split_ifs <;> simp⟩
    simpa only [map_pow, wtDeg_def, cDeg_def] using hfin Finset.univ
  intro d hd
  rw [f.as_sum, map_sum] at hd
  have hne := MvPolynomial.mem_support_iff.mp hd
  rw [MvPolynomial.coeff_sum] at hne
  obtain ⟨m, hm, hmne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hsm : MvPolynomial.monomial m (f.coeff m) = f.coeff m • MvPolynomial.monomial m 1 := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hsm, map_smul, MvPolynomial.coeff_smul] at hmne
  have hd_mem : d ∈ (shiftHom K a ha α (MvPolynomial.monomial m 1)).support :=
    MvPolynomial.mem_support_iff.mpr fun h0 => hmne (by simp [h0])
  obtain ⟨hw, hc⟩ := hprod m hm d hd_mem
  rw [hw, hc]
  exact hf m hm

/-- Every monomial in `(shiftR K a ha α).coeff 0` has `wtDeg = a` and `cDeg = 1`. -/
theorem shiftR_coeff_zero_wtCDeg {a : ℕ} (ha : 2 ≤ a) (α : K) :
    ∀ m ∈ ((shiftR K a (by omega) α).coeff 0).support, wtDeg m = a ∧ cDeg m = 1 := by
  have h1 : shiftHom K a (by omega) α (MvPolynomial.X ⟨a - 1, by omega⟩) =
      (shiftR K a (by omega) α).coeff 0 := by
    simp only [shiftHom, MvPolynomial.aeval_X, show a - 1 ≠ 0 by omega, ↓reduceIte,
      show a - 1 - (a - 1) = 0 by omega]
  rw [← h1]
  refine hasWtCDeg_shiftHom K (by omega) α fun d hd => ?_
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hd
  subst hd; rw [wtDeg_single, cDeg_single]
  refine ⟨by simp; omega, by simp [show a - 1 ≠ 0 by omega]⟩

/-- Conjugate `A_0 + μ B` by `shiftEquiv α` when `α * (3 - μ) = 1`: it becomes `(μ - 3) ∂/∂h`! -/
private theorem deriv_shiftHom_eq_pderiv {a : ℕ} (ha : 1 ≤ a) (μ α : K)
    (hα : α * (3 - μ) = 1) (F : MvPolynomial (Fin a) K) :
    (A0_deriv K a ha + μ • B_centered K a ha) (shiftHom K a ha α F) =
      (μ - 3) • shiftHom K a ha α (MvPolynomial.pderiv ⟨0, by omega⟩ F) := by
  let D : Derivation K (MvPolynomial (Fin a) K) (MvPolynomial (Fin a) K) :=
    A0_deriv K a ha + μ • B_centered K a ha
  have hD_X : ∀ j : Fin a, D (shiftHom K a ha α (MvPolynomial.X j)) =
      (μ - 3) • shiftHom K a ha α (MvPolynomial.pderiv ⟨0, by omega⟩ (MvPolynomial.X j)) := by
    intro j
    by_cases hj : j.1 = 0
    · have hj' : j = ⟨0, ha⟩ := Fin.ext hj
      subst hj'
      simp only [shiftHom, MvPolynomial.aeval_X, ↓reduceIte, MvPolynomial.pderiv_X_self, map_one]
      change A0_deriv K a ha _ + μ • B_centered K a ha _ = _
      rw [A0_deriv_X_zero, B_centered_eq_pderiv, MvPolynomial.pderiv_X_self,
        MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, mul_one, mul_one, ← map_add]
      congr 1; ring
    · rw [MvPolynomial.pderiv_X_of_ne (fun h => hj (congrArg Fin.val h)), map_zero, smul_zero]
      simp only [shiftHom, MvPolynomial.aeval_X, hj, ↓reduceIte]
      have h0 := congrArg (fun P => P.coeff (a - 1 - j.1))
        (polyMapAdd_A0_add_smul_B_shiftR K ha μ α)
      rw [coeff_polyMapAdd, hα, sub_self, map_zero, map_zero, zero_mul, Polynomial.coeff_zero]
        at h0
      exact h0
  change D (shiftHom K a ha α F) = _
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q ihp ihq => simp [map_add, ihp, ihq, smul_add]
  | mul_X p j ih =>
    simp only [map_mul, Derivation.leibniz, ih, hD_X, smul_eq_mul, map_add, Algebra.smul_def]
    ring

/-- Kernel characterization: if `(A_0 + μ B) F = 0` with `α * (3 - μ) = 1` and `μ ≠ 3`, then
`(shiftEquiv α).symm F` is independent of `h = X 0`. -/
private theorem coeff_zero_of_ker_A0_add_smul_B {a : ℕ} (ha : 1 ≤ a) (μ α : K)
    (hα : α * (3 - μ) = 1) (hμ : μ ≠ 3) {F : MvPolynomial (Fin a) K}
    (hker : (A0_deriv K a ha + μ • B_centered K a ha) F = 0) :
    ∀ m ∈ ((shiftEquiv K a ha α).symm F).support, m ⟨0, by omega⟩ = 0 := by
  let G := (shiftEquiv K a ha α).symm F
  have hFG : shiftHom K a ha α G = F := (shiftEquiv K a ha α).apply_symm_apply F
  have h0 : (μ - 3) • shiftHom K a ha α (MvPolynomial.pderiv ⟨0, by omega⟩ G) = 0 := by
    rw [← deriv_shiftHom_eq_pderiv K ha μ α hα G, hFG, hker]
  have hpd0 : MvPolynomial.pderiv ⟨0, by omega⟩ G = 0 := by
    have h1 : shiftHom K a ha α (MvPolynomial.pderiv ⟨0, by omega⟩ G) = 0 :=
      (smul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hμ)
    exact (shiftEquiv K a ha α).injective (by simpa [shiftEquiv] using h1)
  intro m hm
  by_contra hm0
  let m' := m - Finsupp.single ⟨0, by omega⟩ 1
  have hm_eq : m' + Finsupp.single ⟨0, by omega⟩ 1 = m := by
    ext k; by_cases hk : k = ⟨0, by omega⟩
    · subst hk; simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
    · simp [m', Finsupp.single_eq_of_ne hk]
  have hc := congrArg (fun p : MvPolynomial (Fin a) K => p.coeff m') hpd0
  rw [MvPolynomial.coeff_pderiv, hm_eq, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
  have hcast : ((m' ⟨0, by omega⟩ : ℕ) + 1 : K) ≠ 0 := by
    have : m' ⟨0, by omega⟩ + 1 ≠ 0 := by omega
    exact_mod_cast this
  exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm) hcast hc

/-- Every `cDeg = 2`, `wtDeg = 2 * a` solution of `(A_0 + B)(A_0 + 2 B) F = 0` is a linear
combination `γ • R(-h/2)^2 + β • R(-h)^2` (with `β = 0` when `a = 2`). -/
theorem quadratic_kernel_classification {a : ℕ} (ha : 2 ≤ a) {F : MvPolynomial (Fin a) K}
    (hF : ∀ m ∈ F.support, wtDeg m = 2 * a ∧ cDeg m = 2)
    (hker : (A0_deriv K a (by omega) + B_centered K a (by omega))
      ((A0_deriv K a (by omega) + (2 : K) • B_centered K a (by omega)) F) = 0) :
    ∃ γ β : K, (a = 2 → β = 0) ∧
      F = γ • ((shiftR K a (by omega) (2 : K)⁻¹).coeff 0) ^ 2 +
        β • ((shiftR K a (by omega) 1).coeff 0) ^ 2 := by
  have ha1 : 1 ≤ a := by omega
  -- Helper: unique monomial of `cDeg = 2`, `m 0 = 0`, `wtDeg = 2a` is `2 • e_{a-1}`.
  have huniq_2a : ∀ G : MvPolynomial (Fin a) K,
      (∀ m ∈ G.support, wtDeg m = 2 * a ∧ cDeg m = 2) →
      (∀ m ∈ G.support, m ⟨0, by omega⟩ = 0) →
      ∃ c : K, G = c • (MvPolynomial.X ⟨a - 1, by omega⟩) ^ 2 := by
    intro G hG hm0
    let eMax : Fin a →₀ ℕ := Finsupp.single ⟨a - 1, by omega⟩ 2
    refine ⟨G.coeff eMax, ?_⟩
    ext m
    rw [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.coeff_monomial]
    by_cases hm : m = eMax
    · subst hm; simp [eMax]
    · rw [ite_eq_right (Ne.symm hm), mul_zero]
      by_contra hne
      have hmem : m ∈ G.support := MvPolynomial.mem_support_iff.mpr hne
      obtain ⟨hw, hc⟩ := hG m hmem
      have h0 := hm0 m hmem
      -- Every `j < a - 1` must have `m j = 0`, otherwise `wtDeg m < a * cDeg m = 2 * a`!
      have hall : ∀ j : Fin a, j ≠ ⟨a - 1, by omega⟩ → m j = 0 := by
        intro j hjne
        by_contra hmj
        have hjlt : j.1 + 1 < a := by
          have : j.1 ≠ a - 1 := fun h => hjne (Fin.ext h)
          omega
        have hlt : cWt m < a * cDeg m := by
          rw [cWt_def, cDeg_def]
          rw [Finset.mul_sum]
          refine Finset.sum_lt_sum (fun k _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
          · split_ifs <;> [simp; exact Nat.mul_le_mul_right _ (by omega)]
          · by_cases hj0 : j.1 = 0
            · have : j = ⟨0, by omega⟩ := Fin.ext hj0
              rw [this] at hmj; exact absurd h0 hmj
            · simp only [hj0, ↓reduceIte]
              exact Nat.mul_lt_mul_of_pos_right hjlt (by omega)
        have := wtDeg_eq_h_add_cWt ha1 m
        rw [hc] at hlt
        omega
      apply hm
      ext j
      by_cases hj : j = ⟨a - 1, by omega⟩
      · subst hj
        rw [show eMax ⟨a - 1, by omega⟩ = 2 by simp [eMax]]
        have h1 : cDeg m = m ⟨a - 1, by omega⟩ := by
          rw [cDeg_def]
          rw [Finset.sum_eq_single ⟨a - 1, by omega⟩]
          · simp [show a - 1 ≠ 0 by omega]
          · intro k _ hk; split_ifs <;> [rfl; exact hall k hk]
          · intro h; exact absurd (Finset.mem_univ _) h
        omega
      · simp [eMax, Finsupp.single_eq_of_ne hj, hall j hj]
  -- Case `a = 2`: `F` is ALREADY a multiple of `c_2^2 = (shiftR (1/2) 0)^2`!
  by_cases ha2 : a = 2
  · subst ha2
    have hF_0 : ∀ m ∈ F.support, m ⟨0, by omega⟩ = 0 := by
      intro m hm
      obtain ⟨hw, hc⟩ := hF m hm
      have h1 := wtDeg_eq_h_add_cWt (by omega : 1 ≤ 2) m
      have h2 : cWt m = 2 * cDeg m := by
        rw [cWt_def, cDeg_def]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        fin_cases j <;> simp
      omega
    obtain ⟨γ, hγ⟩ := huniq_2a F hF hF_0
    refine ⟨γ, 0, fun _ => rfl, ?_⟩
    rw [zero_smul, add_zero, hγ]
    congr 2
    unfold shiftR R_poly
    simp
  -- Case `a ≥ 3`: use `shiftEquiv (1/2)` then `shiftEquiv 1`.
  have ha3 : 3 ≤ a := by omega
  let W := (A0_deriv K a ha1 + (2 : K) • B_centered K a ha1) F
  have hW_deg : ∀ m ∈ W.support, wtDeg m = 2 * a - 1 ∧ cDeg m = 2 := by
    have hA0_W : ∀ f : MvPolynomial (Fin a) K,
        (∀ m ∈ f.support, wtDeg m = 2 * a ∧ cDeg m = 2) →
        ∀ m ∈ (A0_deriv K a ha1 f).support, wtDeg m = 2 * a - 1 ∧ cDeg m = 2 := by
      intro f hf m hm
      have hA_le : HasWtCDegLe (2 * a - 1) 2 (A_centered K a ha1 f) :=
        (hasWtCDegLe_A_centered K ha1 (hasWtCDegLe_iff.mpr fun d hd =>
          ⟨(hf d hd).1, le_of_eq (hf d hd).2⟩)).2 (by omega)
      have hfc2 : cPart K 2 f = f := by
        ext d; rw [coeff_cPart]; split_ifs with hc
        · rfl
        · symm; by_contra hne; exact hc (hf d (MvPolynomial.mem_support_iff.mpr hne)).2
      have hA_eq : cPart K 2 (A_centered K a ha1 f) = A0_deriv K a ha1 f := by
        rw [A_centered_eq_A0_add_A1, cPart_add, cPart_A0_deriv, cPart_A1_deriv, hfc2]
        have hc3 : cPart K 3 f = 0 :=
          cPart_two_eq_zero_of_le_two K ha1 (hasWtCDegLe_iff.mpr fun d hd =>
            ⟨(hf d hd).1, le_of_eq (hf d hd).2⟩)
        rw [hc3, map_zero, add_zero]
      rw [← hA_eq] at hm
      have hmem := MvPolynomial.mem_support_iff.mp hm
      rw [coeff_cPart] at hmem
      split_ifs at hmem with hcm
      · exact ⟨(hasWtCDegLe_iff.mp hA_le m (MvPolynomial.mem_support_iff.mpr hmem)).1, hcm⟩
      · exact absurd rfl hmem
    have hB_W : ∀ m ∈ (B_centered K a ha1 F).support, wtDeg m = 2 * a - 1 ∧ cDeg m = 2 := by
      intro m hm
      have hle : HasWtCDegLe (2 * a - 1) 2 (B_centered K a ha1 F) :=
        hasWtCDegLe_B_centered K ha1 (hasWtCDegLe_iff.mpr fun d hd =>
          ⟨(hF d hd).1, le_of_eq (hF d hd).2⟩)
      have hfc2 : cPart K 2 F = F := by
        ext d; rw [coeff_cPart]; split_ifs with hc
        · rfl
        · symm; by_contra hne; exact hc (hF d (MvPolynomial.mem_support_iff.mpr hne)).2
      rw [← hfc2, ← cPart_B_centered] at hm
      have hmem := MvPolynomial.mem_support_iff.mp hm
      rw [coeff_cPart] at hmem
      split_ifs at hmem with hcm
      · exact ⟨(hasWtCDegLe_iff.mp hle m (MvPolynomial.mem_support_iff.mpr hmem)).1, hcm⟩
      · exact absurd rfl hmem
    intro m hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
    · exact hA0_W F hF m h1
    · exact hB_W m (MvPolynomial.support_smul h2)
  have hG1_deg : ∀ m ∈ ((shiftEquiv K a ha1 (2 : K)⁻¹).symm W).support,
      wtDeg m = 2 * a - 1 ∧ cDeg m = 2 :=
    hasWtCDeg_shiftHom K ha1 (-(2 : K)⁻¹) hW_deg
  have hW_ker : (A0_deriv K a ha1 + (1 : K) • B_centered K a ha1) W = 0 := by
    rw [one_smul]; exact hker
  have hG1_h0 : ∀ m ∈ ((shiftEquiv K a ha1 (2 : K)⁻¹).symm W).support, m ⟨0, by omega⟩ = 0 :=
    coeff_zero_of_ker_A0_add_smul_B K ha1 1 (2 : K)⁻¹
      (by field_simp [show (2 : K) ≠ 0 by norm_num]; ring) (by norm_num) hW_ker
  -- The ONLY monomial with `m 0 = 0`, `cDeg = 2`, `wtDeg = 2 * a - 1` is `e_{a-1} + e_{a-2}`!
  let e12 : Fin a →₀ ℕ := Finsupp.single ⟨a - 1, by omega⟩ 1 + Finsupp.single ⟨a - 2, by omega⟩ 1
  have hG1_eq : (shiftEquiv K a ha1 (2 : K)⁻¹).symm W =
      (((shiftEquiv K a ha1 (2 : K)⁻¹).symm W).coeff e12) •
        (MvPolynomial.X ⟨a - 1, by omega⟩ * MvPolynomial.X ⟨a - 2, by omega⟩) := by
    ext m
    rw [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.X, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
    by_cases hm : m = e12
    · subst hm; simp [e12]
    · rw [ite_eq_right (Ne.symm hm), mul_zero]
      by_contra hne
      have hmem : m ∈ ((shiftEquiv K a ha1 (2 : K)⁻¹).symm W).support :=
        MvPolynomial.mem_support_iff.mpr hne
      obtain ⟨hw, hc⟩ := hG1_deg m hmem
      have h0 := hG1_h0 m hmem
      have hwt := wtDeg_eq_h_add_cWt ha1 m
      have hcw_eq : cWt m = 2 * a - 1 := by omega
      -- Sum of `(a - (j.1 + 1)) * m j` equals `a * cDeg m - cWt m = 1`.
      have hdef : ∑ j : Fin a, (if j.1 = 0 then 0 else (a - (j.1 + 1)) * m j) = 1 := by
        have hsum : (∑ j : Fin a, if j.1 = 0 then 0 else (a - (j.1 + 1)) * m j) + cWt m =
            a * cDeg m := by
          rw [cWt_def, cDeg_def]
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs with hj
          · simp
          · have : (a - (j.1 + 1)) + (j.1 + 1) = a := by omega
            calc (a - (j.1 + 1)) * m j + (j.1 + 1) * m j
                = ((a - (j.1 + 1)) + (j.1 + 1)) * m j := by ring
              _ = a * m j := by rw [this]
        rw [hc] at hsum
        omega
      -- Every `j` with `j.1 < a - 2` has `a - (j.1 + 1) ≥ 2`, so `m j = 0`!
      have hlt_zero : ∀ j : Fin a, j.1 < a - 2 → m j = 0 := by
        intro j hj
        by_cases hj0 : j.1 = 0
        · have : j = ⟨0, by omega⟩ := Fin.ext hj0
          rw [this]; exact h0
        · have hle := Finset.single_le_sum (f := fun k : Fin a =>
            if k.1 = 0 then 0 else (a - (k.1 + 1)) * m k) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ j)
          simp only [hj0, ↓reduceIte] at hle
          have hge2 : 2 ≤ a - (j.1 + 1) := by omega
          nlinarith
      -- At `j = a - 2`, `a - (j.1 + 1) = 1`, so `m ⟨a - 2, _⟩ = 1`!
      have hm2 : m ⟨a - 2, by omega⟩ = 1 := by
        have hsingle : ∑ j : Fin a, (if j.1 = 0 then 0 else (a - (j.1 + 1)) * m j) =
            m ⟨a - 2, by omega⟩ := by
          rw [Finset.sum_eq_single ⟨a - 2, by omega⟩]
          · simp [show a - 2 ≠ 0 by omega, show a - (a - 2 + 1) = 1 by omega]
          · intro j _ hjne
            by_cases hjmax : j.1 = a - 1
            · simp [hjmax, show a - (a - 1 + 1) = 0 by omega]
            · have : j.1 < a - 2 := by
                have : j.1 ≠ a - 2 := fun h => hjne (Fin.ext h)
                omega
              simp [hlt_zero j this]
          · intro h; exact absurd (Finset.mem_univ _) h
        omega
      -- And `cDeg m = m (a-1) + m (a-2) = 2`, so `m (a-1) = 1`!
      have hm1 : m ⟨a - 1, by omega⟩ = 1 := by
        have hcd : cDeg m = m ⟨a - 1, by omega⟩ + m ⟨a - 2, by omega⟩ := by
          rw [cDeg_def]
          have hne12 : (⟨a - 2, by omega⟩ : Fin a) ≠ ⟨a - 1, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨a - 1, by omega⟩ : Fin a)),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne12, Finset.mem_univ _⟩)]
          have hrest : ∑ j ∈ (Finset.univ.erase (⟨a - 1, by omega⟩ : Fin a)).erase
              ⟨a - 2, by omega⟩, (if j.1 = 0 then 0 else m j) = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            have h1 := Finset.ne_of_mem_erase hj
            have h2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
            have : j.1 < a - 2 := by
              have : j.1 ≠ a - 2 := fun h => h1 (Fin.ext h)
              have : j.1 ≠ a - 1 := fun h => h2 (Fin.ext h)
              omega
            simp [hlt_zero j this]
          rw [hrest, add_zero]
          simp [show a - 1 ≠ 0 by omega, show a - 2 ≠ 0 by omega]
        omega
      apply hm
      ext j
      by_cases h1 : j = ⟨a - 1, by omega⟩
      · subst h1
        have hne12 : (⟨a - 1, by omega⟩ : Fin a) ≠ ⟨a - 2, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        simp [e12, hne12.symm, hm1]
      · by_cases h2 : j = ⟨a - 2, by omega⟩
        · subst h2
          have hne12 : (⟨a - 2, by omega⟩ : Fin a) ≠ ⟨a - 1, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          simp [e12, hne12.symm, hm2]
        · have : j.1 < a - 2 := by
            have : j.1 ≠ a - 1 := fun h => h1 (Fin.ext h)
            have : j.1 ≠ a - 2 := fun h => h2 (Fin.ext h)
            omega
          simp [e12, Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2,
            hlt_zero j this]
  -- Apply `shiftHom (1/2)` to `hG1_eq`: `W = -γ • J_0 * J_1`, where `J_0 = (shiftR (1/2)).coeff 0`.
  let γ : K := -(((shiftEquiv K a ha1 (2 : K)⁻¹).symm W).coeff e12)
  have hW_eq : W = -γ • ((shiftR K a ha1 (2 : K)⁻¹).coeff 0 *
      (shiftR K a ha1 (2 : K)⁻¹).coeff 1) := by
    have h1 := congrArg (shiftEquiv K a ha1 (2 : K)⁻¹) hG1_eq
    rw [AlgEquiv.apply_symm_apply, map_smul, map_mul] at h1
    rw [h1]
    have hneg : -γ = ((shiftEquiv K a ha1 (2 : K)⁻¹).symm W).coeff e12 := neg_neg _
    rw [hneg]
    congr 1
    change shiftHom K a ha1 (2 : K)⁻¹ (MvPolynomial.X ⟨a - 1, by omega⟩) *
      shiftHom K a ha1 (2 : K)⁻¹ (MvPolynomial.X ⟨a - 2, by omega⟩) = _
    simp only [shiftHom, MvPolynomial.aeval_X, show a - 1 ≠ 0 by omega, show a - 2 ≠ 0 by omega,
      ↓reduceIte, show a - 1 - (a - 1) = 0 by omega, show a - 1 - (a - 2) = 1 by omega]
  -- Check `(A_0 + 2 B)(J_0^2) = -J_0 * J_1`.
  have hJ0_der : (A0_deriv K a ha1 + (2 : K) • B_centered K a ha1)
      (((shiftR K a ha1 (2 : K)⁻¹).coeff 0) ^ 2) =
      -((shiftR K a ha1 (2 : K)⁻¹).coeff 0 * (shiftR K a ha1 (2 : K)⁻¹).coeff 1) := by
    have h0 := congrArg (fun P => P.coeff 0) (polyMapAdd_A0_add_smul_B_shiftR K ha1 2 (2 : K)⁻¹)
    rw [coeff_polyMapAdd, Polynomial.coeff_C_mul, Polynomial.coeff_derivative] at h0
    simp only [zero_add, Nat.cast_zero, mul_one] at h0
    have hcoef : (2 : K)⁻¹ * (3 - 2) - 1 = -(2 : K)⁻¹ := by
      field_simp [show (2 : K) ≠ 0 by norm_num]; ring
    rw [hcoef] at h0
    change (A0_deriv K a ha1 + (2 : K) • B_centered K a ha1)
      ((shiftR K a ha1 (2 : K)⁻¹).coeff 0) = _ at h0
    rw [Derivation.leibniz_pow]
    change (2 : ℕ) • ((shiftR K a ha1 (2 : K)⁻¹).coeff 0 ^ 1 •
      ((A0_deriv K a ha1 + (2 : K) • B_centered K a ha1)
        ((shiftR K a ha1 (2 : K)⁻¹).coeff 0))) = _
    rw [h0]
    simp only [pow_one, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    have h2 : (2 : MvPolynomial (Fin a) K) * MvPolynomial.C (-(2 : K)⁻¹) = -1 := by
      rw [← map_ofNat MvPolynomial.C 2, ← map_mul]
      have : (2 : K) * -(2 : K)⁻¹ = -1 := by field_simp [show (2 : K) ≠ 0 by norm_num]
      rw [this, map_neg, map_one]
    linear_combination ((shiftR K a ha1 (2 : K)⁻¹).coeff 0 *
      (shiftR K a ha1 (2 : K)⁻¹).coeff 1) * h2
  -- Therefore `F' := F - γ • J_0^2 ∈ ker (A_0 + 2 B)`.
  let F' := F - γ • ((shiftR K a ha1 (2 : K)⁻¹).coeff 0) ^ 2
  have hF'_ker : (A0_deriv K a ha1 + (2 : K) • B_centered K a ha1) F' = 0 := by
    change (A0_deriv K a ha1 + (2 : K) • B_centered K a ha1)
      (F - γ • ((shiftR K a ha1 (2 : K)⁻¹).coeff 0) ^ 2) = 0
    rw [map_sub, Derivation.map_smul, hJ0_der,
      show (A0_deriv K a ha1 + (2 : K) • B_centered K a ha1) F = W from rfl, hW_eq]
    rw [smul_neg, neg_smul, sub_self]
  have hJ0_deg : ∀ m ∈ (((shiftR K a ha1 (2 : K)⁻¹).coeff 0) ^ 2).support,
      wtDeg m = 2 * a ∧ cDeg m = 2 := by
    have h1 : shiftHom K a ha1 (2 : K)⁻¹ ((MvPolynomial.X ⟨a - 1, by omega⟩) ^ 2) =
        ((shiftR K a ha1 (2 : K)⁻¹).coeff 0) ^ 2 := by
      rw [map_pow]
      simp only [shiftHom, MvPolynomial.aeval_X, show a - 1 ≠ 0 by omega, ↓reduceIte,
        show a - 1 - (a - 1) = 0 by omega]
    rw [← h1]
    refine hasWtCDeg_shiftHom K ha1 (2 : K)⁻¹ fun m hm => ?_
    rw [MvPolynomial.X_pow_eq_monomial] at hm
    have hne := MvPolynomial.mem_support_iff.mp hm
    rw [MvPolynomial.coeff_monomial] at hne
    split_ifs at hne with heq
    · subst heq
      rw [wtDeg_single, cDeg_single]
      refine ⟨by simp; omega, by simp [show a - 1 ≠ 0 by omega]⟩
    · exact absurd rfl hne
  have hF'_deg : ∀ m ∈ F'.support, wtDeg m = 2 * a ∧ cDeg m = 2 := by
    intro m hm
    dsimp only [F'] at hm
    rw [sub_eq_add_neg] at hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
    · exact hF m h1
    · rw [MvPolynomial.support_neg] at h2
      exact hJ0_deg m (MvPolynomial.support_smul h2)
  have hG2_deg := hasWtCDeg_shiftHom K ha1 (-1 : K) hF'_deg
  have hG2_h0 := coeff_zero_of_ker_A0_add_smul_B K ha1 2 1 (by norm_num) (by norm_num) hF'_ker
  obtain ⟨β, hβ⟩ := huniq_2a ((shiftEquiv K a ha1 1).symm F') hG2_deg hG2_h0
  refine ⟨γ, β, fun h => absurd h ha2, ?_⟩
  have hF'_eq : F' = β • ((shiftR K a ha1 1).coeff 0) ^ 2 := by
    have h1 := congrArg (shiftEquiv K a ha1 1) hβ
    rw [AlgEquiv.apply_symm_apply, map_smul, map_pow] at h1
    rw [h1]
    congr 2
    simp only [shiftEquiv, AlgEquiv.ofAlgHom_apply, shiftHom, MvPolynomial.aeval_X,
      show a - 1 ≠ 0 by omega, ↓reduceIte, show a - 1 - (a - 1) = 0 by omega]
  have hadd : F = γ • ((shiftR K a ha1 (2 : K)⁻¹).coeff 0) ^ 2 + F' := by
    simp [F']
  rw [hadd, hF'_eq]

/-! ### Quadratic part of `H_sol`, exact annihilation of `y_a^2` for `a ≥ 3`, and linear step -/

omit [CharZero K] in
private theorem centeredStatePoly_eq_X_pow_add_R_poly (a : ℕ) :
    centeredStatePoly K a = Polynomial.X ^ a + R_poly K a := by
  refine poly_ext fun k => ?_
  rw [centeredStatePoly_def, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_X_pow, coeff_R_poly]
  by_cases hka : k = a
  · rw [hka, ite_eq_left rfl, dite_eq_right (by omega), poly_coeff_sum, add_zero]
    have hsum0 : ∑ j : Fin a,
        (if j.1 = 0 then (0 : Polynomial (MvPolynomial (Fin a) K))
         else Polynomial.C (MvPolynomial.X j) * Polynomial.X ^ (a - 1 - j.1)).coeff a = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj0 : j.1 = 0
      · simp [hj0]
      · simp only [hj0, ↓reduceIte, Polynomial.coeff_C_mul_X_pow]
        rw [ite_eq_right (by omega)]
    rw [hsum0, add_zero]
  · simp only [ite_eq_right hka, zero_add]
    by_cases hklt : k < a - 1
    · rw [dite_eq_left hklt, poly_coeff_sum, Finset.sum_eq_single ⟨a - 1 - k, by omega⟩]
      · simp [show a - 1 - k ≠ 0 by omega, show a - 1 - (a - 1 - k) = k by omega]
      · intro j _ hj
        by_cases hj0 : j.1 = 0
        · simp [hj0]
        · simp only [hj0, ↓reduceIte, Polynomial.coeff_C_mul_X_pow]
          rw [ite_eq_right (by intro heq; apply hj; ext; dsimp; omega)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dite_eq_right hklt, poly_coeff_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj0 : j.1 = 0
      · simp [hj0]
      · simp only [hj0, ↓reduceIte, Polynomial.coeff_C_mul_X_pow]
        rw [ite_eq_right (by omega)]

/-- `cPart 2 (Q_centered K a ha1) = ((shiftR (1/2)).coeff 0)^2`. -/
theorem cPart_two_Q_centered {a : ℕ} (ha : 2 ≤ a) :
    cPart K 2 (Q_centered K a (by omega)) = ((shiftR K a (by omega) (2 : K)⁻¹).coeff 0) ^ 2 := by
  have ha1 : 1 ≤ a := by omega
  rw [Q_centered_eq_Q_val, Q_val_def]
  let hVar : MvPolynomial (Fin a) K := MvPolynomial.X ⟨0, by omega⟩
  let hHalf : MvPolynomial (Fin a) K := algebraMap ℚ (MvPolynomial (Fin a) K) 2⁻¹ * hVar
  have hpoly : centeredToMonicPoly K a ha1 + Polynomial.X ^ a =
      (R_poly K a).comp (Polynomial.X - Polynomial.C hVar) +
        ((Polynomial.X - Polynomial.C hVar) ^ a + Polynomial.X ^ a) := by
    rw [centeredToMonicPoly_def, centeredStatePoly_eq_X_pow_add_R_poly, Polynomial.add_comp,
      Polynomial.pow_comp, Polynomial.X_comp]
    ring
  rw [hpoly]
  -- Evaluate at `hHalf`: `(R_poly.comp (X - C hVar)).eval hHalf = (shiftR (1/2)).coeff 0`!
  have hev_R : ((R_poly K a).comp (Polynomial.X - Polynomial.C hVar)).eval hHalf =
      (shiftR K a ha1 (2 : K)⁻¹).coeff 0 := by
    rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hsub : hHalf - hVar = -((2 : K)⁻¹ • hVar) := by
      dsimp only [hHalf]
      rw [show algebraMap ℚ (MvPolynomial (Fin a) K) 2⁻¹ = MvPolynomial.C (2 : K)⁻¹ by
        rw [IsScalarTower.algebraMap_apply ℚ K (MvPolynomial (Fin a) K)]; simp,
        ← MvPolynomial.smul_eq_C_mul]
      have h1 : (2 : K)⁻¹ - 1 = -(2 : K)⁻¹ := by field_simp [show (2 : K) ≠ 0 by norm_num]; ring
      calc (2 : K)⁻¹ • hVar - hVar = ((2 : K)⁻¹ - 1) • hVar := by rw [sub_smul, one_smul]
        _ = -((2 : K)⁻¹ • hVar) := by rw [h1, neg_smul]
    rw [hsub]
    unfold shiftR
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, zero_sub]
  have hpure_c0 : ∀ G : MvPolynomial (Fin a) K,
      (∀ m ∈ G.support, cDeg m = 0) → cPart K 2 G = 0 := by
    intro G hG; ext m; rw [coeff_cPart, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    split_ifs with h
    · by_contra hne; have := hG m (MvPolynomial.mem_support_iff.mpr hne); omega
    · rfl
  have hcDeg_le1_cPart2 : ∀ G : MvPolynomial (Fin a) K,
      (∀ m ∈ G.support, cDeg m ≤ 1) → cPart K 2 G = 0 := by
    intro G hG; ext m; rw [coeff_cPart, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    split_ifs with h
    · by_contra hne; have := hG m (MvPolynomial.mem_support_iff.mpr hne); omega
    · rfl
  have hcDeg_h : ∀ n : ℕ, ∀ m ∈ (hVar ^ n).support, cDeg m = 0 := by
    intro n m hm
    rw [MvPolynomial.X_pow_eq_monomial] at hm
    have hne := MvPolynomial.mem_support_iff.mp hm
    rw [MvPolynomial.coeff_monomial] at hne
    split_ifs at hne with heq
    · subst heq; rw [cDeg_single]; simp
    · exact absurd rfl hne
  have hcDeg_E : ∀ m ∈ (((Polynomial.X - Polynomial.C hVar) ^ a +
    Polynomial.X ^ a).eval hHalf).support,
      cDeg m = 0 := by
    have hE : ((Polynomial.X - Polynomial.C hVar) ^ a + Polynomial.X ^ a).eval hHalf =
        ((-(2 : K)⁻¹) ^ a + (2 : K)⁻¹ ^ a) • hVar ^ a := by
      simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
      have h1 : hHalf = (2 : K)⁻¹ • hVar := by
        dsimp only [hHalf]
        rw [show algebraMap ℚ (MvPolynomial (Fin a) K) 2⁻¹ = MvPolynomial.C (2 : K)⁻¹ by
          rw [IsScalarTower.algebraMap_apply ℚ K (MvPolynomial (Fin a) K)]; simp,
          ← MvPolynomial.smul_eq_C_mul]
      have h2 : hHalf - hVar = (-(2 : K)⁻¹) • hVar := by
        have h1' : (2 : K)⁻¹ - 1 = -(2 : K)⁻¹ := by
          field_simp [show (2 : K) ≠ 0 by norm_num]; ring
        rw [h1, ← h1', sub_smul, one_smul]
      rw [h2, h1, smul_pow, smul_pow, add_smul]
    rw [hE]
    intro m hm; exact hcDeg_h a m (MvPolynomial.support_smul hm)
  have hcDeg_R0 : ∀ m ∈ ((shiftR K a ha1 (2 : K)⁻¹).coeff 0).support, cDeg m = 1 := by
    have h1 : shiftHom K a ha1 (2 : K)⁻¹ (MvPolynomial.X ⟨a - 1, by omega⟩) =
        (shiftR K a ha1 (2 : K)⁻¹).coeff 0 := by
      simp only [shiftHom, MvPolynomial.aeval_X, show a - 1 ≠ 0 by omega, ↓reduceIte,
        show a - 1 - (a - 1) = 0 by omega]
    rw [← h1]
    intro m hm
    have h := hasWtCDeg_shiftHom K ha1 (2 : K)⁻¹ (W := a) (C := 1)
      (f := MvPolynomial.X ⟨a - 1, by omega⟩) (fun d hd => by
        rw [MvPolynomial.support_X, Finset.mem_singleton] at hd
        subst hd; rw [wtDeg_single, cDeg_single]
        simp [show a - 1 ≠ 0 by omega]; omega) m hm
    exact h.2
  have hcDeg_int : ∀ m ∈ (defInt (Polynomial.X ^ (a - 1) *
      ((R_poly K a).comp (Polynomial.X - Polynomial.C hVar) +
        ((Polynomial.X - Polynomial.C hVar) ^ a + Polynomial.X ^ a))) 0 hHalf).support,
      cDeg m ≤ 1 := by
    have h1 : ∀ k, ∀ m ∈ (((R_poly K a).comp (Polynomial.X - Polynomial.C hVar) +
        ((Polynomial.X - Polynomial.C hVar) ^ a + Polynomial.X ^ a)).coeff k).support,
        cDeg m ≤ 1 := by
      intro k m hm
      rw [Polynomial.coeff_add] at hm
      rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hR | hE
      · by_cases hk : k < a - 1
        · have hsh : ((R_poly K a).comp (Polynomial.X - Polynomial.C hVar)).coeff k =
              (shiftR K a ha1 1).coeff k := by
            simp [shiftR, hVar]
          rw [hsh] at hR
          have h1 : shiftHom K a ha1 1 (MvPolynomial.X ⟨a - 1 - k, by omega⟩) =
              (shiftR K a ha1 1).coeff k := by
            simp only [shiftHom, MvPolynomial.aeval_X, show a - 1 - k ≠ 0 by omega, ↓reduceIte,
              show a - 1 - (a - 1 - k) = k by omega]
          rw [← h1] at hR
          have hdeg := hasWtCDeg_shiftHom K ha1 1 (W := a - k) (C := 1)
            (f := MvPolynomial.X ⟨a - 1 - k, by omega⟩) (fun d hd => by
              rw [MvPolynomial.support_X, Finset.mem_singleton] at hd
              subst hd; rw [wtDeg_single, cDeg_single]
              simp [show a - 1 - k ≠ 0 by omega]; omega) m hR
          omega
        · have hdeg : ((R_poly K a).comp (Polynomial.X - Polynomial.C hVar)).natDegree ≤ a - 2 := by
            calc ((R_poly K a).comp _).natDegree
                ≤ (R_poly K a).natDegree * (Polynomial.X - Polynomial.C hVar).natDegree :=
                  Polynomial.natDegree_comp_le
              _ ≤ (a - 2) * 1 := Nat.mul_le_mul (by
                  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; intro n hn
                  rw [coeff_R_poly, dite_eq_right (by omega)]) (by
                  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; intro n hn
                  simp [Polynomial.coeff_X, Polynomial.coeff_C, show 1 ≠ n by omega, show n ≠
                    0 by omega])
              _ = a - 2 := mul_one _
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)] at hR; simp at hR
      · rw [Polynomial.coeff_add, sub_eq_add_neg, add_pow, poly_coeff_sum] at hE
        rcases Finset.mem_union.mp (MvPolynomial.support_add hE) with hE1 | hE2
        · have hne := MvPolynomial.mem_support_iff.mp hE1
          rw [MvPolynomial.coeff_sum] at hne
          obtain ⟨j, _, hjne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
          rw [← Polynomial.C_neg, ← Polynomial.C_pow, ← map_natCast Polynomial.C,
            show Polynomial.X ^ j * Polynomial.C ((-hVar) ^ (a - j)) *
                Polynomial.C (a.choose j : MvPolynomial (Fin a) K) =
              Polynomial.C (((-1 : K) ^ (a - j) * (a.choose j : K)) • hVar ^ (a - j)) *
                Polynomial.X ^ j by
                have hpow : (-hVar) ^ (a - j) = ((-1 : K) ^ (a - j)) • hVar ^ (a - j) := by
                  rw [← neg_one_smul K hVar, smul_pow]
                rw [hpow]
                simp only [Algebra.smul_def, map_mul, map_natCast]
                ring,
            Polynomial.coeff_C_mul_X_pow] at hjne
          split_ifs at hjne with hjk
          · have hmem := MvPolynomial.support_smul (MvPolynomial.mem_support_iff.mpr hjne)
            have := hcDeg_h (a - j) m hmem; omega
          · simp at hjne
        · rw [Polynomial.coeff_X_pow] at hE2
          split_ifs at hE2 with hka
          · have : m = 0 := by
              have hne := MvPolynomial.mem_support_iff.mp hE2
              rw [MvPolynomial.coeff_one] at hne
              split_ifs at hne with h
              · exact h.symm
              · exact absurd rfl hne
            subst this; simp [cDeg_def]
          · simp at hE2
    -- Each term of `defInt` multiplies a coefficient of `cDeg ≤ 1` by a power of `hHalf` (`cDeg =
    -- 0`).
    have hcoeff_mul : ∀ k, ∀ m ∈ ((Polynomial.X ^ (a - 1) *
        ((R_poly K a).comp (Polynomial.X - Polynomial.C hVar) +
          ((Polynomial.X - Polynomial.C hVar) ^ a + Polynomial.X ^ a))).coeff k).support,
        cDeg m ≤ 1 := by
      intro k m hm
      rw [Polynomial.coeff_X_pow_mul'] at hm
      split_ifs at hm with hk
      · exact h1 (k - (a - 1)) m hm
      · simp at hm
    intro m hm
    set P_int := Polynomial.X ^ (a - 1) *
      ((R_poly K a).comp (Polynomial.X - Polynomial.C hVar) +
        ((Polynomial.X - Polynomial.C hVar) ^ a + Polynomial.X ^ a))
    rw [P_int.as_sum_range_C_mul_X_pow, defInt_sum] at hm
    have hne := MvPolynomial.mem_support_iff.mp hm
    rw [MvPolynomial.coeff_sum] at hne
    obtain ⟨k, _, hkne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [defInt_C_mul, defInt_X_pow, zero_pow (Nat.succ_ne_zero k), sub_zero] at hkne
    have hmul_sm : P_int.coeff k * (algebraMap ℚ (MvPolynomial (Fin a) K) ((k : ℚ) + 1)⁻¹ *
        hHalf ^ (k + 1)) =
        (((k : K) + 1)⁻¹ * (2 : K)⁻¹ ^ (k + 1)) • (P_int.coeff k * hVar ^ (k + 1)) := by
      dsimp only [hHalf]
      rw [show algebraMap ℚ (MvPolynomial (Fin a) K) 2⁻¹ = MvPolynomial.C (2 : K)⁻¹ by
            rw [IsScalarTower.algebraMap_apply ℚ K (MvPolynomial (Fin a) K)]; simp,
        show algebraMap ℚ (MvPolynomial (Fin a) K) ((k : ℚ) + 1)⁻¹ =
            MvPolynomial.C ((k : K) + 1)⁻¹ by
            rw [IsScalarTower.algebraMap_apply ℚ K (MvPolynomial (Fin a) K)]; simp,
        mul_pow, Algebra.smul_def, map_mul, map_pow, ← MvPolynomial.C_eq_algebraMap]
      ring
    rw [hmul_sm, MvPolynomial.coeff_smul] at hkne
    have hmem' : m ∈ (P_int.coeff k * hVar ^ (k + 1)).support :=
      MvPolynomial.mem_support_iff.mpr fun h0 => hkne (by simp [h0])
    rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hmem') with ⟨d₁, hd₁, d₂, hd₂, rfl⟩
    rw [cDeg_add]
    have hd1 : cDeg d₁ ≤ 1 := hcoeff_mul k d₁ hd₁
    have hd2 : cDeg d₂ = 0 := hcDeg_h (k + 1) d₂ hd₂
    omega
  rw [Polynomial.eval_add, hev_R, add_sq, cPart_sub, cPart_add, cPart_add]
  have h2_self : cPart K 2 (((shiftR K a ha1 (2 : K)⁻¹).coeff 0) ^ 2) =
      ((shiftR K a ha1 (2 : K)⁻¹).coeff 0) ^ 2 := by
    ext m; rw [coeff_cPart]; split_ifs with h
    · rfl
    · symm; by_contra hne
      rw [pow_two] at hne
      rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ (MvPolynomial.mem_support_iff.mpr hne))
        with ⟨d₁, hd₁, d₂, hd₂, rfl⟩
      have := hcDeg_R0 d₁ hd₁; have := hcDeg_R0 d₂ hd₂; rw [cDeg_add] at h; omega
  have hcross : cPart K 2 (2 * (shiftR K a ha1 (2 : K)⁻¹).coeff 0 *
      ((Polynomial.X - Polynomial.C hVar) ^ a + Polynomial.X ^ a).eval hHalf) = 0 := by
    apply hcDeg_le1_cPart2
    intro m hm
    rw [mul_assoc] at hm
    have hm' : m ∈ ((shiftR K a ha1 (2 : K)⁻¹).coeff 0 *
        ((Polynomial.X - Polynomial.C hVar) ^ a + Polynomial.X ^ a).eval hHalf).support := by
      set prod := (shiftR K a ha1 (2 : K)⁻¹).coeff 0 *
        ((Polynomial.X - Polynomial.C hVar) ^ a + Polynomial.X ^ a).eval hHalf
      have h2sm : (2 : MvPolynomial (Fin a) K) * prod = (2 : K) • prod := by
        rw [Algebra.smul_def, ← MvPolynomial.C_eq_algebraMap, map_ofNat]
      rw [h2sm] at hm; exact MvPolynomial.support_smul hm
    rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm') with ⟨d₁, hd₁, d₂, hd₂, rfl⟩
    rw [cDeg_add, hcDeg_R0 d₁ hd₁, hcDeg_E d₂ hd₂]
  have hEsq : cPart K 2 (((((Polynomial.X - Polynomial.C hVar) ^ a +
    Polynomial.X ^ a).eval hHalf)) ^ 2) = 0 := by
    apply hpure_c0
    intro m hm
    rw [pow_two] at hm
    rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm) with ⟨d₁, hd₁, d₂, hd₂, rfl⟩
    rw [cDeg_add, hcDeg_E d₁ hd₁, hcDeg_E d₂ hd₂]
  have hint0 : cPart K 2 (algebraMap ℚ (MvPolynomial (Fin a) K) (4 * a : ℚ) *
      defInt (Polynomial.X ^ (a - 1) *
        ((R_poly K a).comp (Polynomial.X - Polynomial.C hVar) +
          ((Polynomial.X - Polynomial.C hVar) ^ a + Polynomial.X ^ a))) 0 hHalf) = 0 := by
    apply hcDeg_le1_cPart2
    intro m hm
    set I : MvPolynomial (Fin a) K := defInt (Polynomial.X ^ (a - 1) *
      ((R_poly K a).comp (Polynomial.X - Polynomial.C hVar) +
        ((Polynomial.X - Polynomial.C hVar) ^ a + Polynomial.X ^ a))) 0 hHalf
    have hsm : algebraMap ℚ (MvPolynomial (Fin a) K) (4 * a : ℚ) * I =
        ((4 * a : ℚ) : K) • I := by
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℚ K (MvPolynomial (Fin a) K)]
      rfl
    rw [hsm] at hm
    exact hcDeg_int m (MvPolynomial.support_smul hm)
  rw [h2_self, hcross, hEsq, hint0, add_zero, add_zero, sub_zero]

/-- For `a ≥ 3`, `(A^2 + 3 B A + 2 B^2)(y_a^2) = 0` identically in `y`-coordinates! -/
theorem x3_op_ya_sq_eq_zero {a : ℕ} (ha : 3 ≤ a) :
    let ya : MvPolynomial (Fin a) K := MvPolynomial.X ⟨a - 1, by omega⟩
    let ya_c := centeredEquiv K a (by omega) ya
    A_centered K a (by omega) (A_centered K a (by omega) (ya_c ^ 2)) +
      (3 : K) • B_centered K a (by omega) (A_centered K a (by omega) (ya_c ^ 2)) +
      (2 : K) • B_centered K a (by omega) (B_centered K a (by omega) (ya_c ^ 2)) = 0 := by
  have ha1 : 1 ≤ a := by omega
  intro ya ya_c
  apply (centeredEquiv K a ha1).symm.injective
  have hA_y : ∀ f, (centeredEquiv K a ha1).symm (A_centered K a ha1 f) =
      A_deriv K a ((centeredEquiv K a ha1).symm f) := fun f => by
    rw [A_centered_apply, AlgEquiv.symm_apply_apply]
  have hB_y : ∀ f, (centeredEquiv K a ha1).symm (B_centered K a ha1 f) =
      B_deriv K a ((centeredEquiv K a ha1).symm f) := fun f => by
    rw [B_centered_apply, AlgEquiv.symm_apply_apply]
  simp only [map_add, map_smul, map_zero, hA_y, hB_y, map_pow, ya_c, AlgEquiv.symm_apply_apply]
  let y1 : MvPolynomial (Fin a) K := MvPolynomial.X ⟨a - 2, by omega⟩
  let y2 : MvPolynomial (Fin a) K := MvPolynomial.X ⟨a - 3, by omega⟩
  have hBya : B_deriv K a ya = -y1 := by
    have h := B_deriv_X_succ K (a := a) (k := a - 2) (by omega)
    have hidx : (⟨a - 2 + 1, by omega⟩ : Fin a) = ⟨a - 1, by omega⟩ := by ext; dsimp; omega
    rw [hidx] at h
    have hcoef : (a - (a - 2 + 1) : ℕ) = 1 := by omega
    rw [hcoef] at h; simpa [ya, y1] using h
  have hAya : A_deriv K a ya = (2 : K) • y1 := by
    rw [A_deriv_apply]
    have hL := L_deriv_X_of_ne_zero K (j := (⟨a - 1, by omega⟩ : Fin a)) (by dsimp; omega)
    rw [hL, hBya]; simp [smul_neg]
  have hBy1 : B_deriv K a y1 = -(2 : K) • y2 := by
    have h := B_deriv_X_succ K (a := a) (k := a - 3) (by omega)
    have hidx : (⟨a - 3 + 1, by omega⟩ : Fin a) = ⟨a - 2, by omega⟩ := by ext; dsimp; omega
    rw [hidx] at h
    have hcoef : (a - (a - 3 + 1) : ℕ) = 2 := by omega
    rw [hcoef] at h
    simpa [y1, y2, MvPolynomial.smul_eq_C_mul] using h
  have hAy1 : A_deriv K a y1 = (4 : K) • y2 := by
    rw [A_deriv_apply]
    have hL := L_deriv_X_of_ne_zero K (j := (⟨a - 2, by omega⟩ : Fin a)) (by dsimp; omega)
    rw [hL, hBy1]
    simp only [zero_sub, neg_smul, smul_neg, neg_neg, smul_smul]; norm_num
  have hA_sq : A_deriv K a (ya ^ 2) = (4 : K) • (ya * y1) := by
    rw [pow_two, Derivation.leibniz, hAya]
    simp only [smul_eq_mul, Algebra.smul_def, map_ofNat]; ring
  have hB_sq : B_deriv K a (ya ^ 2) = -(2 : K) • (ya * y1) := by
    rw [pow_two, Derivation.leibniz, hBya]
    simp only [smul_eq_mul, Algebra.smul_def, map_ofNat, map_neg]; ring
  rw [hA_sq, hB_sq, Derivation.map_smul, Derivation.map_smul, Derivation.map_smul,
    Derivation.leibniz, Derivation.leibniz, hAya, hAy1, hBya, hBy1]
  simp only [smul_eq_mul, Algebra.smul_def, map_ofNat, map_neg]; ring

/-- `centeredEquiv (y_a) = (centeredToMonicPoly).coeff 0 = (-h)^a + (shiftR 1).coeff 0`, so
`cPart 2 ((centeredEquiv y_a)^2) = ((shiftR 1).coeff 0)^2` and `HasWtCDegLe (2 * a) 2`. -/
theorem centeredEquiv_ya_eq {a : ℕ} (ha : 2 ≤ a) :
    centeredEquiv K a (by omega) (MvPolynomial.X ⟨a - 1, by omega⟩) =
      (-MvPolynomial.X ⟨0, by omega⟩) ^ a + (shiftR K a (by omega) 1).coeff 0 := by
  have ha1 : 1 ≤ a := by omega
  have h1 : centeredEquiv K a ha1 (MvPolynomial.X ⟨a - 1, by omega⟩) =
      (centeredToMonicPoly K a ha1).coeff 0 := by
    apply (centeredEquiv K a ha1).symm.injective
    rw [AlgEquiv.symm_apply_apply, centeredEquiv_symm_apply]
    have hback : (centeredToMonicPoly K a ha1).map (centeredToYHom K a ha1).toRingHom =
        monicStatePoly K a := by
      rw [centeredToMonicPoly_def, Polynomial.map_comp, map_centeredStatePoly_centeredToY,
        Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      have hh : centeredToYHom K a ha1 (MvPolynomial.X ⟨0, by omega⟩) =
          -((a : K)⁻¹) • MvPolynomial.X ⟨0, by omega⟩ := by
        rw [centeredToYHom_def]; simp
      change ((monicStatePoly K a).comp _).comp
        (Polynomial.X - Polynomial.C (centeredToYHom K a ha1 _)) = _
      rw [hh, Polynomial.comp_assoc]
      simp [Polynomial.add_comp]
    have hc0 := congrArg (fun P => P.coeff 0) hback
    rw [Polynomial.coeff_map, coeff_monicStatePoly_of_lt K a 0 (by omega)] at hc0
    exact hc0.symm
  rw [h1, centeredToMonicPoly_def, centeredStatePoly_eq_X_pow_add_R_poly, Polynomial.add_comp,
    Polynomial.pow_comp, Polynomial.X_comp, Polynomial.coeff_add]
  have h0 : ((Polynomial.X - Polynomial.C (MvPolynomial.X ⟨0, by omega⟩ :
      MvPolynomial (Fin a) K)) ^ a).coeff 0 = (-MvPolynomial.X ⟨0, by omega⟩) ^ a := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, zero_sub]
  rw [h0]
  congr 1
  simp [shiftR]

/-- Triangular linear-part vanishing: if `HasWtCDegLe (2 * a) 1 F` and
`cPart 1 ((A^2 + 3 B A + 2 B^2) F) = 0`, then `cPart 1 F = 0`! -/
theorem cPart_one_eq_zero_of_x3_zero {a : ℕ} (ha : 2 ≤ a) {F : MvPolynomial (Fin a) K}
    (hF : HasWtCDegLe (2 * a) 1 F)
    (h0 : cPart K 1 (A_centered K a (by omega) (A_centered K a (by omega) F) +
      (3 : K) • B_centered K a (by omega) (A_centered K a (by omega) F) +
      (2 : K) • B_centered K a (by omega) (B_centered K a (by omega) F)) = 0) :
    cPart K 1 F = 0 := by
  have ha1 : 1 ≤ a := by omega
  -- Since `HasWtCDegLe (2 * a) 1 F`, `cPart 1 F` has `cDeg = 1`, `wtDeg = 2 * a`, so its
  -- monomials are ONLY `m_q := e_{a - 1 - q} + (a + q) • e_0` for `0 ≤ q ≤ a - 2`!
  let mq : ∀ q : ℕ, q < a - 1 → (Fin a →₀ ℕ) := fun q hq =>
    Finsupp.single ⟨a - 1 - q, by omega⟩ 1 + Finsupp.single ⟨0, by omega⟩ (a + q)
  have hsupp_mq : ∀ m ∈ (cPart K 1 F).support, ∃ (q : ℕ) (hq : q < a - 1), m = mq q hq := by
    intro m hm
    have hmem := MvPolynomial.mem_support_iff.mp hm
    rw [coeff_cPart] at hmem
    split_ifs at hmem with hcm
    · have hwm := (hasWtCDegLe_iff.mp hF m (MvPolynomial.mem_support_iff.mpr hmem)).1
      -- Exactly one `j` with `1 ≤ j.1` has `m j = 1`, all other `j ≥ 1` have `m j = 0`.
      have hex : ∃ j : Fin a, 1 ≤ j.1 ∧ m j = 1 ∧ ∀ k : Fin a, 1 ≤ k.1 → k ≠ j → m k = 0 := by
        have hpos : ∃ j : Fin a, j.1 ≠ 0 ∧ 0 < m j := by
          by_contra hall; push Not at hall
          have hc0 : cDeg m = 0 := by
            rw [cDeg_def]
            refine Finset.sum_eq_zero fun j _ => ?_
            split_ifs with hj0
            · rfl
            · exact Nat.eq_zero_of_le_zero (hall j hj0)
          omega
        obtain ⟨j, hj0, hmj_pos⟩ := hpos
        have hle := Finset.single_le_sum (f := fun k : Fin a => if k.1 = 0 then 0 else m k)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        simp only [hj0, ↓reduceIte] at hle
        rw [← cDeg_def] at hle
        have hmj1 : m j = 1 := by omega
        refine ⟨j, by omega, hmj1, fun k hk hkj => ?_⟩
        have hsum2 : m j + m k ≤ cDeg m := by
          rw [cDeg_def]
          have := Finset.add_le_sum (f := fun l : Fin a => if l.1 = 0 then 0 else m l)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j) (Finset.mem_univ k) hkj.symm
          simpa [hj0, show k.1 ≠ 0 by omega] using this
        omega
      obtain ⟨j, hj1, hmj1, hother⟩ := hex
      have hcw : cWt m = j.1 + 1 := by
        rw [cWt_def]
        rw [Finset.sum_eq_single j]
        · simp [show j.1 ≠ 0 by omega, hmj1]
        · intro k _ hkj; split_ifs with hk0
          · rfl
          · simp [hother k (by omega) hkj]
        · intro h; exact absurd (Finset.mem_univ j) h
      have hm0 : m ⟨0, by omega⟩ = 2 * a - (j.1 + 1) := by
        have := wtDeg_eq_h_add_cWt ha1 m; omega
      refine ⟨a - 1 - j.1, by omega, ?_⟩
      ext k
      have hj_eq : (⟨a - 1 - (a - 1 - j.1), by omega⟩ : Fin a) = j := by ext; dsimp; omega
      simp only [mq, hj_eq, Finsupp.add_apply]
      by_cases hk0 : k = ⟨0, by omega⟩
      · subst hk0
        have hne : (⟨0, by omega⟩ : Fin a) ≠ j := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        simp only [Finsupp.single_eq_of_ne hne, Finsupp.single_eq_same, zero_add]
        omega
      · by_cases hkj : k = j
        · subst hkj
          simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hk0, add_zero, hmj1]
        · have hk1 : 1 ≤ k.1 := by
            have : k.1 ≠ 0 := fun h => hk0 (Fin.ext h); omega
          simp [Finsupp.single_eq_of_ne hkj, Finsupp.single_eq_of_ne hk0,
            hother k hk1 hkj]
    · exact absurd rfl hmem
  -- Simplify `cPart 1 ((A^2 + 3 B A + 2 B^2) F) = (A_0 + B)(A_0 + 2 B)(cPart 1 F)`!
  have h1_op : cPart K 1 (A_centered K a ha1 (A_centered K a ha1 F) +
        (3 : K) • B_centered K a ha1 (A_centered K a ha1 F) +
        (2 : K) • B_centered K a ha1 (B_centered K a ha1 F)) =
      (A0_deriv K a ha1 + B_centered K a ha1)
        ((A0_deriv K a ha1 + (2 : K) • B_centered K a ha1) (cPart K 1 F)) := by
    have hc2_F : cPart K 2 F = 0 := by
      ext m; rw [coeff_cPart, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]; split_ifs with h
      · by_contra hne; have := (hasWtCDegLe_iff.mp hF m (MvPolynomial.mem_support_iff.mpr hne)).2
        omega
      · rfl
    have hc2_AF : cPart K 2 (A_centered K a ha1 F) = 0 := by
      have hAF := (hasWtCDegLe_A_centered K ha1 hF).2 (by omega)
      ext m; rw [coeff_cPart, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]; split_ifs with h
      · by_contra hne; have := (hasWtCDegLe_iff.mp hAF m (MvPolynomial.mem_support_iff.mpr hne)).2
        omega
      · rfl
    have hA1F : cPart K 1 (A_centered K a ha1 F) = A0_deriv K a ha1 (cPart K 1 F) := by
      rw [A_centered_eq_A0_add_A1, cPart_add, cPart_A0_deriv, cPart_A1_deriv, hc2_F, map_zero,
        add_zero]
    have hA2F : cPart K 1 (A_centered K a ha1 (A_centered K a ha1 F)) =
        A0_deriv K a ha1 (A0_deriv K a ha1 (cPart K 1 F)) := by
      rw [A_centered_eq_A0_add_A1, cPart_add, cPart_A0_deriv, cPart_A1_deriv, hc2_AF, map_zero,
        add_zero, hA1F]
    rw [cPart_add, cPart_add, cPart_smul, cPart_smul, hA2F, cPart_B_centered, hA1F,
      cPart_B_centered, cPart_B_centered]
    change A0_deriv K a ha1 (A0_deriv K a ha1 (cPart K 1 F)) +
        (3 : K) • B_centered K a ha1 (A0_deriv K a ha1 (cPart K 1 F)) +
        (2 : K) • B_centered K a ha1 (B_centered K a ha1 (cPart K 1 F)) =
      A0_deriv K a ha1 (A0_deriv K a ha1 (cPart K 1 F) +
          (2 : K) • B_centered K a ha1 (cPart K 1 F)) +
        B_centered K a ha1 (A0_deriv K a ha1 (cPart K 1 F) +
          (2 : K) • B_centered K a ha1 (cPart K 1 F))
    simp only [map_add, Derivation.map_smul, A0_B_comm K ha1]
    module
  rw [h1_op] at h0
  have hF1_deg : ∀ m ∈ (cPart K 1 F).support, wtDeg m = 2 * a ∧ cDeg m = 1 := by
    intro m hm
    obtain ⟨q, hq, rfl⟩ := hsupp_mq m hm
    have h := hasWtCDegLe_iff.mp hF (mq q hq) (by
      have := MvPolynomial.mem_support_iff.mp hm
      rw [coeff_cPart] at this
      split_ifs at this
      · exact MvPolynomial.mem_support_iff.mpr this
      · exact absurd rfl this)
    have hc : cDeg (mq q hq) = 1 := by
      rw [cDeg_add, cDeg_single, cDeg_single]; simp [show a - 1 - q ≠ 0 by omega]
    exact ⟨h.1, hc⟩
  let G := (A0_deriv K a ha1 + (2 : K) • B_centered K a ha1) (cPart K 1 F)
  have hG_deg : ∀ m ∈ G.support, wtDeg m = 2 * a - 1 ∧ cDeg m = 1 := by
    have hc2 : cPart K 2 (cPart K 1 F) = 0 := by
      ext m; rw [coeff_cPart, coeff_cPart, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      split_ifs <;> simp_all
    have hA_eq : cPart K 1 (A_centered K a ha1 (cPart K 1 F)) = A0_deriv K a ha1 (cPart K 1 F) := by
      rw [A_centered_eq_A0_add_A1, cPart_add, cPart_A0_deriv, cPart_A1_deriv, hc2, map_zero,
        add_zero]
      have : cPart K 1 (cPart K 1 F) = cPart K 1 F := by
        ext m; rw [coeff_cPart, coeff_cPart]; split_ifs <;> rfl
      rw [this]
    have hA_le : HasWtCDegLe (2 * a - 1) 1 (A_centered K a ha1 (cPart K 1 F)) :=
      (hasWtCDegLe_A_centered K ha1 (hasWtCDegLe_iff.mpr fun d hd =>
        ⟨(hF1_deg d hd).1, le_of_eq (hF1_deg d hd).2⟩)).2 (by omega)
    have hB_le : HasWtCDegLe (2 * a - 1) 1 (B_centered K a ha1 (cPart K 1 F)) :=
      hasWtCDegLe_B_centered K ha1 (hasWtCDegLe_iff.mpr fun d hd =>
        ⟨(hF1_deg d hd).1, le_of_eq (hF1_deg d hd).2⟩)
    intro m hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
    · change m ∈ (A0_deriv K a ha1 (cPart K 1 F)).support at h1
      rw [← hA_eq] at h1
      have hmem := MvPolynomial.mem_support_iff.mp h1
      rw [coeff_cPart] at hmem; split_ifs at hmem with hcm
      · exact ⟨(hasWtCDegLe_iff.mp hA_le m (MvPolynomial.mem_support_iff.mpr hmem)).1, hcm⟩
      · exact absurd rfl hmem
    · have h2' := MvPolynomial.support_smul h2
      change m ∈ (B_centered K a ha1 (cPart K 1 F)).support at h2'
      have h1' : cPart K 1 (B_centered K a ha1 (cPart K 1 F)) =
          B_centered K a ha1 (cPart K 1 F) := by
        rw [cPart_B_centered]; congr 1
        ext d; rw [coeff_cPart, coeff_cPart]; split_ifs <;> rfl
      rw [← h1'] at h2'
      have hmem := MvPolynomial.mem_support_iff.mp h2'
      rw [coeff_cPart] at hmem; split_ifs at hmem with hcm
      · exact ⟨(hasWtCDegLe_iff.mp hB_le m (MvPolynomial.mem_support_iff.mpr hmem)).1, hcm⟩
      · exact absurd rfl hmem
  have hG_zero : G = 0 := by
    apply (shiftEquiv K a ha1 (2 : K)⁻¹).symm.injective
    rw [map_zero]
    ext m; rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_contra hne
    have hmem := MvPolynomial.mem_support_iff.mpr hne
    obtain ⟨hw, hc⟩ := hasWtCDeg_shiftHom K ha1 (-(2 : K)⁻¹) hG_deg m hmem
    have hG_ker : (A0_deriv K a ha1 + (1 : K) • B_centered K a ha1) G = 0 := by
      rw [one_smul]; exact h0
    have hm0 := coeff_zero_of_ker_A0_add_smul_B K ha1 1 (2 : K)⁻¹
      (by field_simp [show (2 : K) ≠ 0 by norm_num]; ring) (by norm_num) hG_ker m hmem
    have h1 := wtDeg_eq_h_add_cWt ha1 m
    have h2 := cWt_le_a_mul_cDeg m
    rw [hc] at h2
    omega
  apply (shiftEquiv K a ha1 1).symm.injective
  rw [map_zero]
  ext m; rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_contra hne
  have hmem := MvPolynomial.mem_support_iff.mpr hne
  obtain ⟨hw, hc⟩ := hasWtCDeg_shiftHom K ha1 (-1 : K) hF1_deg m hmem
  have hm0 := coeff_zero_of_ker_A0_add_smul_B K ha1 2 1 (by norm_num) (by norm_num) hG_zero m hmem
  have h1 := wtDeg_eq_h_add_cWt ha1 m
  have h2 := cWt_le_a_mul_cDeg m
  rw [hc] at h2
  omega


end TransgressionUniqueKernel

end Papers.arxiv_2609_18692
