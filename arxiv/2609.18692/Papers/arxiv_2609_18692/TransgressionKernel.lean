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

public import Papers.arxiv_2609_18692.CenteredCoords
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Transgression Kernel Cancellation (Lemma 4.3, Integral Evaluation)

This module defines the closed-form quadratic-integral potential `Q_val` and its centered
realization `Q_centered` / `H_sol = γ_a • Q_centered`, and proves the exact three-branch
cancellation identity `K_op H_sol = x^{2a+1}` of Lemma 4.3 of `arXiv:2609.18692` (Section 4.2).
-/

public section

namespace Papers.arxiv_2609_18692

open scoped Polynomial

section TransgressionKernel

/-! ### The closed-form functional `Q_val` -/

/-- The quadratic-integral functional `Q_val a G hh = G(hh/2)^2 - 4a ∫_0^{hh/2} u^{a-1} G(u) du`
defined over any commutative `ℚ`-algebra `A`. -/
noncomputable def Q_val {A : Type*} [CommRing A] [Algebra ℚ A] (a : ℕ) (G : Polynomial A)
    (hh : A) : A :=
  (G.eval (algebraMap ℚ A 2⁻¹ * hh)) ^ 2 -
    algebraMap ℚ A (4 * a : ℚ) *
      defInt (Polynomial.X ^ (a - 1) * G) 0 (algebraMap ℚ A 2⁻¹ * hh)

theorem Q_val_def {A : Type*} [CommRing A] [Algebra ℚ A] (a : ℕ) (G : Polynomial A) (hh : A) :
    Q_val a G hh =
      (G.eval (algebraMap ℚ A 2⁻¹ * hh)) ^ 2 -
        algebraMap ℚ A (4 * a : ℚ) *
          defInt (Polynomial.X ^ (a - 1) * G) 0 (algebraMap ℚ A 2⁻¹ * hh) := by
  rfl

theorem map_Q_val {A B : Type*} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    (φ : A →ₐ[ℚ] B) (a : ℕ) (G : Polynomial A) (hh : A) :
    φ (Q_val a G hh) = Q_val a (G.map φ.toRingHom) (φ hh) := by
  unfold Q_val
  have hhalf : φ (algebraMap ℚ A 2⁻¹ * hh) = algebraMap ℚ B 2⁻¹ * φ hh := by
    rw [map_mul, φ.commutes]
  have hev : φ (G.eval (algebraMap ℚ A 2⁻¹ * hh)) =
      (G.map φ.toRingHom).eval (algebraMap ℚ B 2⁻¹ * φ hh) := by
    rw [← hhalf]
    simpa [Polynomial.eval_map] using
      Polynomial.hom_eval₂ G (RingHom.id A) φ.toRingHom (algebraMap ℚ A 2⁻¹ * hh)
  rw [map_sub, map_pow, hev, map_mul, φ.commutes, map_defInt, hhalf, map_zero,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]

/-- Linear-quadratic decomposition of `Q_val a (P + E) hh`. -/
private theorem Q_val_add {A : Type*} [CommRing A] [Algebra ℚ A] (a : ℕ)
    (P E : Polynomial A) (hh : A) :
    Q_val a (P + E) hh =
      (P.eval (algebraMap ℚ A 2⁻¹ * hh)) ^ 2 +
      (2 * P.eval (algebraMap ℚ A 2⁻¹ * hh) * E.eval (algebraMap ℚ A 2⁻¹ * hh) -
        algebraMap ℚ A (4 * a : ℚ) *
          defInt (Polynomial.X ^ (a - 1) * P) 0 (algebraMap ℚ A 2⁻¹ * hh)) +
      Q_val a E hh := by
  unfold Q_val
  rw [Polynomial.eval_add, mul_add, defInt_add]
  ring

/-! ### Rational-constant and calculus helpers -/

private theorem algMap_rat_eq {A : Type*} [CommRing A] [Algebra ℚ A] {q₁ q₂ : ℚ} (h : q₁ = q₂) :
    algebraMap ℚ A q₁ = algebraMap ℚ A q₂ :=
  congrArg (algebraMap ℚ A) h

private theorem algMap_rat_poly {A : Type*} [CommRing A] [Algebra ℚ A] (q : ℚ) :
    algebraMap ℚ (Polynomial A) q = Polynomial.C (algebraMap ℚ A q) := rfl

private theorem eval_map_C {A : Type*} [CommRing A] (W β : Polynomial A) :
    (W.map Polynomial.C).eval β = W.comp β := by
  induction W using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [Polynomial.map_add, Polynomial.eval_add, Polynomial.add_comp, ihp, ihq]
  | monomial k c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp]

private theorem eval_defInt {A : Type*} [CommRing A] [Algebra ℚ A]
    (G : Polynomial (Polynomial A)) (α β : Polynomial A) (c : A) :
    (defInt G α β).eval c =
      defInt (G.map (Polynomial.evalRingHom c)) (α.eval c) (β.eval c) := by
  let φ : Polynomial A →ₐ[ℚ] A :=
    { toRingHom := Polynomial.evalRingHom c
      commutes' := fun q => by
        change (Polynomial.C (algebraMap ℚ A q)).eval c = algebraMap ℚ A q
        rw [Polynomial.eval_C] }
  exact map_defInt φ G α β

private noncomputable def polyDerivD {A : Type*} [CommRing A] [Algebra ℚ A] :
    Derivation ℚ (Polynomial A) (Polynomial A) where
  toLinearMap :=
    { toFun := Polynomial.derivative
      map_add' := fun _ _ => Polynomial.derivative_add
      map_smul' := fun q p => by
        change Polynomial.derivative (q • p) = q • Polynomial.derivative p
        rw [Algebra.smul_def, Algebra.smul_def, algMap_rat_poly, Polynomial.derivative_mul,
          Polynomial.derivative_C, zero_mul, zero_add] }
  map_one_eq_zero' := Polynomial.derivative_one
  leibniz' p q := by
    change Polynomial.derivative (p * q) = p • Polynomial.derivative q + q • Polynomial.derivative p
    rw [Polynomial.derivative_mul]
    simp only [smul_eq_mul]; ring

private theorem polyMapAdd_deriv_map_C {A : Type*} [CommRing A] [Algebra ℚ A]
    (p : Polynomial A) :
    polyMapAdd (polyDerivD (A := A)).toAddMonoidHom (p.map Polynomial.C) = 0 := by
  refine poly_ext fun n => ?_
  rw [coeff_polyMapAdd, Polynomial.coeff_map, Polynomial.coeff_zero]
  exact Polynomial.derivative_C

private theorem polyMapAdd_deriv_X_sub_C_pow {A : Type*} [CommRing A] [Algebra ℚ A]
    (a : ℕ) (α : Polynomial A) :
    polyMapAdd (polyDerivD (A := A)).toAddMonoidHom ((Polynomial.X - Polynomial.C α) ^ a) =
      Polynomial.C (-(a : Polynomial A) * α.derivative) *
        (Polynomial.X - Polynomial.C α) ^ (a - 1) := by
  rw [polyMapAdd_derivation_pow, polyMapAdd_sub]
  have hX : polyMapAdd (polyDerivD (A := A)).toAddMonoidHom
      (Polynomial.X : Polynomial (Polynomial A)) = 0 := by
    refine poly_ext fun n => ?_
    rw [coeff_polyMapAdd, Polynomial.coeff_X, Polynomial.coeff_zero]
    split_ifs
    · exact Polynomial.derivative_one
    · exact Polynomial.derivative_zero
  have hC : polyMapAdd (polyDerivD (A := A)).toAddMonoidHom (Polynomial.C α) =
      Polynomial.C α.derivative := by
    have h0 := polyMapAdd_C_mul_X_pow (polyDerivD (A := A)).toAddMonoidHom α 0
    simp only [pow_zero, mul_one] at h0
    exact h0
  rw [hX, hC, zero_sub, ← map_neg]
  simp only [map_neg, map_mul]; ring

/-- Fundamental derivative identity for `J(t) = ∫_{α(t)}^{β(t)} (s - α(t))^a * W(s) ds`. -/
private theorem deriv_defInt_kernel {A : Type*} [CommRing A] [Algebra ℚ A]
    {a : ℕ} (ha : 1 ≤ a) (W α β : Polynomial A) :
    (defInt ((Polynomial.X - Polynomial.C α) ^ a * W.map Polynomial.C) α β).derivative =
      (β - α) ^ a * (W.comp β) * β.derivative -
        (a : Polynomial A) * α.derivative *
          defInt ((Polynomial.X - Polynomial.C α) ^ (a - 1) * W.map Polynomial.C) α β := by
  change polyDerivD (defInt ((Polynomial.X - Polynomial.C α) ^ a * W.map Polynomial.C) α β) = _
  rw [derivation_defInt]
  have hevβ : ((Polynomial.X - Polynomial.C α) ^ a * W.map Polynomial.C).eval β =
      (β - α) ^ a * (W.comp β) := by
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, eval_map_C]
  have hevα : ((Polynomial.X - Polynomial.C α) ^ a * W.map Polynomial.C).eval α = 0 := by
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_self, zero_pow (by omega), zero_mul]
  rw [hevβ, hevα, zero_mul, sub_zero, polyMapAdd_derivation_mul, polyMapAdd_deriv_map_C,
    mul_zero, add_zero, polyMapAdd_deriv_X_sub_C_pow, mul_assoc (Polynomial.C _), defInt_C_mul]
  change (β - α) ^ a * W.comp β * β.derivative + _ = _
  ring

private theorem defInt_shift_kernel {A : Type*} [CommRing A] [Algebra ℚ A]
    (m : ℕ) (W α β : Polynomial A) :
    defInt (Polynomial.X ^ m * (W.map Polynomial.C).comp (Polynomial.X + Polynomial.C α))
        0 (β - α) =
      defInt ((Polynomial.X - Polynomial.C α) ^ m * W.map Polynomial.C) α β := by
  have h := defInt_comp_shift ((Polynomial.X - Polynomial.C α) ^ m * W.map Polynomial.C)
    α 0 (β - α)
  rw [zero_add, sub_add_cancel] at h
  rw [← h]; congr 1
  rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp,
    Polynomial.C_comp, add_sub_cancel_right]

private theorem defInt_comp_qscale {A : Type*} [CommRing A] [Algebra ℚ A]
    (p : Polynomial A) (q : ℚ) (hq : q ≠ 0) (d a b : A) :
    defInt (p.comp (Polynomial.C (algebraMap ℚ A q) * Polynomial.X + Polynomial.C d)) a b =
      algebraMap ℚ A q⁻¹ *
        defInt p (algebraMap ℚ A q * a + d) (algebraMap ℚ A q * b + d) := by
  have h := defInt_comp_affine p (algebraMap ℚ A q) d a b
  have hmul := congrArg (algebraMap ℚ A q⁻¹ * ·) h
  have h1 : algebraMap ℚ A q⁻¹ * algebraMap ℚ A q = (1 : A) := by
    rw [← map_mul, inv_mul_cancel₀ hq, map_one]
  rw [← mul_assoc, h1, one_mul] at hmul
  exact hmul

private theorem eval_defInt_kernel_at {A : Type*} [CommRing A] [Algebra ℚ A]
    (a : ℕ) (G α β : Polynomial A) (c : A) :
    (defInt ((Polynomial.X - Polynomial.C α) ^ a * G.map Polynomial.C) α β).eval c =
      defInt ((Polynomial.X - Polynomial.C (α.eval c)) ^ a * G) (α.eval c) (β.eval c) := by
  rw [eval_defInt, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C, Polynomial.map_map]
  have hG : G.map ((Polynomial.evalRingHom c).comp Polynomial.C) = G := by
    refine poly_ext fun k => ?_; simp
  rw [hG]; rfl

/-! ### Shared branch-parameter linear algebra -/

private noncomputable abbrev branchH1 {A : Type*} [CommRing A] [Algebra ℚ A] (h : A) :
    Polynomial A :=
  Polynomial.C h - Polynomial.C (algebraMap ℚ A 3) * Polynomial.X

private noncomputable abbrev branchH2 {A : Type*} [CommRing A] [Algebra ℚ A] (h x : A) :
    Polynomial A :=
  Polynomial.C (h - algebraMap ℚ A (3 / 2) * x) + Polynomial.X

private noncomputable abbrev branchH3 {A : Type*} [CommRing A] [Algebra ℚ A] (h x : A) :
    Polynomial A :=
  Polynomial.C (h - algebraMap ℚ A 2⁻¹ * x) - Polynomial.C (algebraMap ℚ A 3) * Polynomial.X

private noncomputable abbrev branchD1 {A : Type*} [CommRing A] [Algebra ℚ A] : Polynomial A :=
  Polynomial.C (algebraMap ℚ A 2) * Polynomial.X

private noncomputable abbrev branchD2 {A : Type*} [CommRing A] (x : A) :
    Polynomial A :=
  Polynomial.C x - Polynomial.X

private noncomputable abbrev branchE1 {A : Type*} [CommRing A] [Algebra ℚ A] (a : ℕ) :
    Polynomial (Polynomial A) :=
  Polynomial.C (Polynomial.C (algebraMap ℚ A 2⁻¹)) *
    (Polynomial.X ^ a - (Polynomial.X + Polynomial.C (branchD1 (A := A))) ^ a)

private noncomputable abbrev branchE2 {A : Type*} [CommRing A] [Algebra ℚ A] (a : ℕ) (x : A) :
    Polynomial (Polynomial A) :=
  Polynomial.X ^ a - Polynomial.C (Polynomial.C (algebraMap ℚ A 2⁻¹)) *
    ((Polynomial.X + Polynomial.C (branchD2 x)) ^ a +
      (Polynomial.X - Polynomial.C Polynomial.X) ^ a)

private noncomputable abbrev branchE3 {A : Type*} [CommRing A] [Algebra ℚ A] (a : ℕ) (x : A) :
    Polynomial (Polynomial A) :=
  Polynomial.C (Polynomial.C (algebraMap ℚ A 2⁻¹)) *
    (Polynomial.X ^ a - (Polynomial.X + Polynomial.C (branchD1 (A := A) - Polynomial.C x)) ^ a)

private theorem branch_lin_identities {A : Type*} [CommRing A] [Algebra ℚ A] (h x : A) :
    let t : Polynomial A := Polynomial.X
    let q : ℚ →+* A := algebraMap ℚ A
    let xhalf : A := q 2⁻¹ * x
    let β1 : Polynomial A := Polynomial.C (q 2⁻¹) * t + Polynomial.C (q 2⁻¹ * h)
    let β2 : Polynomial A :=
      Polynomial.C (q (-2⁻¹)) * t + Polynomial.C (q 2⁻¹ * h + q 4⁻¹ * x)
    let β3 : Polynomial A := Polynomial.C (q 2⁻¹) * t + Polynomial.C (q 2⁻¹ * h - q 4⁻¹ * x)
    (β1 - branchD1 = Polynomial.C (q 2⁻¹) * branchH1 h) ∧
    (β2 - branchD2 x = Polynomial.C (q 2⁻¹) * branchH2 h x) ∧
    (β3 - branchD1 = Polynomial.C (q 2⁻¹) * branchH3 h x) ∧
    (β1.eval xhalf = q 2⁻¹ * h + q 4⁻¹ * x) ∧
    (β2.eval x = q 2⁻¹ * h - q 4⁻¹ * x) ∧
    (β3.eval xhalf = q 2⁻¹ * h) := by
  intro t q xhalf β1 β2 β3
  have hq : ∀ r₁ r₂ : ℚ, q r₁ * q r₂ = q (r₁ * r₂) := fun r₁ r₂ => (map_mul q r₁ r₂).symm
  have hqa : ∀ r₁ r₂ : ℚ, q r₁ + q r₂ = q (r₁ + r₂) := fun r₁ r₂ => (map_add q r₁ r₂).symm
  have hqs : ∀ r₁ r₂ : ℚ, q r₁ - q r₂ = q (r₁ - r₂) := fun r₁ r₂ => (map_sub q r₁ r₂).symm
  have hq1 : (1 : A) = q 1 := (map_one q).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [β1, branchD1, branchH1, t, mul_sub]
    rw [← mul_assoc (Polynomial.C (q 2⁻¹)), ← map_mul Polynomial.C, ← map_mul Polynomial.C,
      hq, show (2⁻¹ * 3 : ℚ) = 3 / 2 by norm_num]
    have ht : Polynomial.C (q 2⁻¹) - Polynomial.C (q 2) = -Polynomial.C (q (3 / 2)) := by
      rw [← map_sub, ← map_neg, hqs, ← map_neg]; congr 2; norm_num
    linear_combination t * ht
  · simp only [β2, branchD2, branchH2, t, mul_add, mul_sub, map_sub, map_add, ← map_mul]
    rw [← mul_assoc (q 2⁻¹), hq, show (2⁻¹ * (3 / 2) : ℚ) = 3 / 4 by norm_num]
    have ht : Polynomial.C (q (-2⁻¹)) + 1 = Polynomial.C (q 2⁻¹) := by
      rw [show (1 : Polynomial A) = Polynomial.C (q 1) by rw [map_one, map_one], ← map_add, hqa]
      congr 2; norm_num
    have hx : Polynomial.C (q 4⁻¹ * x) - Polynomial.C x = -Polynomial.C (q (3 / 4) * x) := by
      rw [← map_sub, ← map_neg]; congr 1
      have : q 4⁻¹ - 1 = -q (3 / 4) := by
        rw [hq1, hqs, ← map_neg]; exact algMap_rat_eq (by norm_num)
      linear_combination x * this
    linear_combination t * ht + hx
  · simp only [β3, branchD1, branchH3, t, mul_sub, map_sub]
    rw [← mul_assoc (Polynomial.C (q 2⁻¹)), ← map_mul Polynomial.C, ← map_mul Polynomial.C,
      ← map_mul Polynomial.C, ← mul_assoc (q 2⁻¹), hq, hq,
      show (2⁻¹ * 3 : ℚ) = 3 / 2 by norm_num, show (2⁻¹ * 2⁻¹ : ℚ) = 4⁻¹ by norm_num]
    have ht : Polynomial.C (q 2⁻¹) - Polynomial.C (q 2) = -Polynomial.C (q (3 / 2)) := by
      rw [← map_sub, ← map_neg, hqs, ← map_neg]; congr 2; norm_num
    linear_combination t * ht
  · simp only [β1, t, xhalf, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, ← mul_assoc, hq, show (2⁻¹ * 2⁻¹ : ℚ) = 4⁻¹ by norm_num]
    ring
  · simp only [β2, t, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    have : q (-2⁻¹) + q 4⁻¹ = -q 4⁻¹ := by rw [hqa, ← map_neg]; exact algMap_rat_eq (by norm_num)
    linear_combination x * this
  · simp only [β3, t, xhalf, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, ← mul_assoc, hq, show (2⁻¹ * 2⁻¹ : ℚ) = 4⁻¹ by norm_num]
    ring

/-! ### Three-branch cancellation of `Q_val` -/

private theorem three_branch_quad_cancel {A : Type*} [CommRing A] [Algebra ℚ A]
    (F : Polynomial A) (h x : A) :
    let q : ℚ →+* A := algebraMap ℚ A
    let t : Polynomial A := Polynomial.X
    let xhalf : A := q 2⁻¹ * x
    let β1 : Polynomial A := Polynomial.C (q 2⁻¹) * t + Polynomial.C (q 2⁻¹ * h)
    let β2 : Polynomial A :=
      Polynomial.C (q (-2⁻¹)) * t + Polynomial.C (q 2⁻¹ * h + q 4⁻¹ * x)
    let β3 : Polynomial A := Polynomial.C (q 2⁻¹) * t + Polynomial.C (q 2⁻¹ * h - q 4⁻¹ * x)
    (-defInt ((F.comp β1) ^ 2) 0 xhalf) + defInt ((F.comp β2) ^ 2) 0 x -
      defInt ((F.comp β3) ^ 2) 0 xhalf = 0 := by
  intro q t xhalf β1 β2 β3
  obtain ⟨_, _, _, hβ1, hβ2, hβ3⟩ := branch_lin_identities h x
  have hsq : ∀ β : Polynomial A, (F.comp β) ^ 2 = (F ^ 2).comp β := fun β => by
    rw [Polynomial.pow_comp]
  rw [hsq β1, hsq β2, hsq β3,
    defInt_comp_qscale (F ^ 2) 2⁻¹ (by norm_num),
    defInt_comp_qscale (F ^ 2) (-2⁻¹) (by norm_num),
    defInt_comp_qscale (F ^ 2) 2⁻¹ (by norm_num)]
  have e1b : q 2⁻¹ * xhalf + q 2⁻¹ * h = q 2⁻¹ * h + q 4⁻¹ * x := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] at hβ1
    exact hβ1
  have e2b : q (-2⁻¹) * x + (q 2⁻¹ * h + q 4⁻¹ * x) = q 2⁻¹ * h - q 4⁻¹ * x := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] at hβ2
    exact hβ2
  have e3b : q 2⁻¹ * xhalf + (q 2⁻¹ * h - q 4⁻¹ * x) = q 2⁻¹ * h := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] at hβ3
    exact hβ3
  change -(q (2⁻¹)⁻¹ * defInt (F ^ 2) (q 2⁻¹ * 0 + q 2⁻¹ * h) (q 2⁻¹ * xhalf + q 2⁻¹ * h)) +
      q (-2⁻¹)⁻¹ * defInt (F ^ 2) (q (-2⁻¹) * 0 + (q 2⁻¹ * h + q 4⁻¹ * x))
        (q (-2⁻¹) * x + (q 2⁻¹ * h + q 4⁻¹ * x)) -
      q (2⁻¹)⁻¹ * defInt (F ^ 2) (q 2⁻¹ * 0 + (q 2⁻¹ * h - q 4⁻¹ * x))
        (q 2⁻¹ * xhalf + (q 2⁻¹ * h - q 4⁻¹ * x)) = 0
  simp only [mul_zero, zero_add]
  rw [e1b, e2b, e3b,
    defInt_swap (F ^ 2) (q 2⁻¹ * h + q 4⁻¹ * x) (q 2⁻¹ * h - q 4⁻¹ * x),
    show q (-2⁻¹)⁻¹ = -q (2⁻¹)⁻¹ by rw [← map_neg]; exact algMap_rat_eq (by norm_num)]
  have hsplit := defInt_split (F ^ 2) (q 2⁻¹ * h - q 4⁻¹ * x) (q 2⁻¹ * h) (q 2⁻¹ * h + q 4⁻¹ * x)
  linear_combination -q (2⁻¹)⁻¹ * hsplit

private theorem three_branch_lin_cancel {A : Type*} [CommRing A] [Algebra ℚ A]
    {a : ℕ} (ha : 1 ≤ a) (F : Polynomial A) (h x : A) :
    let q : ℚ →+* A := algebraMap ℚ A
    let xhalf : A := q 2⁻¹ * x
    let h1 : Polynomial A := branchH1 h
    let h2 : Polynomial A := branchH2 h x
    let h3 : Polynomial A := branchH3 h x
    let δ1 : Polynomial A := branchD1
    let δ2 : Polynomial A := branchD2 x
    let δ3 : Polynomial A := branchD1
    let E1 : Polynomial (Polynomial A) := branchE1 a
    let E2 : Polynomial (Polynomial A) := branchE2 a x
    let E3 : Polynomial (Polynomial A) := branchE3 a x
    let L1 : Polynomial A :=
      2 * ((F.map Polynomial.C).comp (Polynomial.X + Polynomial.C δ1)).eval
            (algebraMap ℚ (Polynomial A) 2⁻¹ * h1) *
          E1.eval (algebraMap ℚ (Polynomial A) 2⁻¹ * h1) -
        algebraMap ℚ (Polynomial A) (4 * a : ℚ) *
          defInt (Polynomial.X ^ (a - 1) *
            (F.map Polynomial.C).comp (Polynomial.X + Polynomial.C δ1))
            0 (algebraMap ℚ (Polynomial A) 2⁻¹ * h1)
    let L2 : Polynomial A :=
      2 * ((F.map Polynomial.C).comp (Polynomial.X + Polynomial.C δ2)).eval
            (algebraMap ℚ (Polynomial A) 2⁻¹ * h2) *
          E2.eval (algebraMap ℚ (Polynomial A) 2⁻¹ * h2) -
        algebraMap ℚ (Polynomial A) (4 * a : ℚ) *
          defInt (Polynomial.X ^ (a - 1) *
            (F.map Polynomial.C).comp (Polynomial.X + Polynomial.C δ2))
            0 (algebraMap ℚ (Polynomial A) 2⁻¹ * h2)
    let L3 : Polynomial A :=
      2 * ((F.map Polynomial.C).comp (Polynomial.X + Polynomial.C δ3)).eval
            (algebraMap ℚ (Polynomial A) 2⁻¹ * h3) *
          E3.eval (algebraMap ℚ (Polynomial A) 2⁻¹ * h3) -
        algebraMap ℚ (Polynomial A) (4 * a : ℚ) *
          defInt (Polynomial.X ^ (a - 1) *
            (F.map Polynomial.C).comp (Polynomial.X + Polynomial.C δ3))
            0 (algebraMap ℚ (Polynomial A) 2⁻¹ * h3)
    (-defInt L1 0 xhalf) + defInt L2 0 x - defInt L3 0 xhalf = 0 := by
  intro q xhalf h1 h2 h3 δ1 δ2 δ3 E1 E2 E3 L1 L2 L3
  let t : Polynomial A := Polynomial.X
  let β1 : Polynomial A := Polynomial.C (q 2⁻¹) * t + Polynomial.C (q 2⁻¹ * h)
  let β2 : Polynomial A :=
    Polynomial.C (q (-2⁻¹)) * t + Polynomial.C (q 2⁻¹ * h + q 4⁻¹ * x)
  let β3 : Polynomial A := Polynomial.C (q 2⁻¹) * t + Polynomial.C (q 2⁻¹ * h - q 4⁻¹ * x)
  have hβ1_sub : β1 - δ1 = Polynomial.C (q 2⁻¹) * h1 := (branch_lin_identities h x).1
  have hβ2_sub : β2 - δ2 = Polynomial.C (q 2⁻¹) * h2 := (branch_lin_identities h x).2.1
  have hβ3_sub : β3 - δ3 = Polynomial.C (q 2⁻¹) * h3 := (branch_lin_identities h x).2.2.1
  have hβ1_h : β1.eval xhalf = q 2⁻¹ * h + q 4⁻¹ * x := (branch_lin_identities h x).2.2.2.1
  have hβ2_x : β2.eval x = q 2⁻¹ * h - q 4⁻¹ * x := (branch_lin_identities h x).2.2.2.2.1
  have hβ3_h : β3.eval xhalf = q 2⁻¹ * h := (branch_lin_identities h x).2.2.2.2.2
  have hβ1_add : Polynomial.C (q 2⁻¹) * h1 + δ1 = β1 := by rw [← hβ1_sub]; ring
  have hβ2_add : Polynomial.C (q 2⁻¹) * h2 + δ2 = β2 := by rw [← hβ2_sub]; ring
  have hβ3_add : Polynomial.C (q 2⁻¹) * h3 + δ3 = β3 := by rw [← hβ3_sub]; ring
  have h2half : ∀ u : Polynomial A,
      algebraMap ℚ (Polynomial A) 2⁻¹ * u = Polynomial.C (q 2⁻¹) * u :=
    fun _ => rfl
  have h4a : algebraMap ℚ (Polynomial A) (4 * a : ℚ) = 4 * (a : Polynomial A) := by
    rw [algMap_rat_poly, map_mul, map_ofNat, map_natCast, map_mul, map_ofNat, map_natCast]
  have h2c : (2 : Polynomial A) * Polynomial.C (q 2⁻¹) = 1 := by
    rw [← map_ofNat Polynomial.C 2, ← map_ofNat q 2, ← map_mul, ← map_mul]
    rw [show (2 * 2⁻¹ : ℚ) = 1 by norm_num, map_one, map_one]
  have hq2 : (Polynomial.C (q 2) : Polynomial A) = 2 := by rw [map_ofNat, map_ofNat]
  let J1 : Polynomial A := 2 * defInt ((Polynomial.X - Polynomial.C δ1) ^ a * F.map Polynomial.C)
    δ1 β1
  let J2 : Polynomial A := -4 * defInt ((Polynomial.X - Polynomial.C δ2) ^ a * F.map Polynomial.C)
    δ2 β2
  let J3 : Polynomial A := 2 * defInt ((Polynomial.X - Polynomial.C δ3) ^ a * F.map Polynomial.C)
    δ3 β3
  have hL1 : L1 = J1.derivative - β1 ^ a * F.comp β1 := by
    dsimp only [L1, J1, E1]
    have hβ1_add' : Polynomial.C (q 2⁻¹) * h1 + branchD1 = β1 := hβ1_add
    rw [h2half, ← hβ1_sub, defInt_shift_kernel (a - 1) F δ1 β1, hβ1_sub]
    simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, hβ1_add, hβ1_add', eval_map_C]
    rw [Polynomial.derivative_mul, Polynomial.derivative_ofNat, zero_mul, zero_add,
      deriv_defInt_kernel ha F δ1 β1, hβ1_sub]
    have hβ1' : β1.derivative = Polynomial.C (q 2⁻¹) := by simp [β1, t]
    have hδ1' : δ1.derivative = 2 := by
      dsimp only [δ1, branchD1]
      rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
        Polynomial.derivative_X, mul_one]
      exact hq2
    rw [hβ1', hδ1', h4a]
    linear_combination -β1 ^ a * F.comp β1 * h2c
  have hL2 : L2 = J2.derivative - (β2 ^ a + (β2 - Polynomial.C x) ^ a) * F.comp β2 := by
    dsimp only [L2, J2, E2]
    have hβ2_add' : Polynomial.C (q 2⁻¹) * h2 + branchD2 x = β2 := hβ2_add
    rw [h2half, ← hβ2_sub, defInt_shift_kernel (a - 1) F δ2 β2, hβ2_sub]
    simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, hβ2_add, hβ2_add', eval_map_C]
    rw [Polynomial.derivative_mul, show (-4 : Polynomial A).derivative = 0 by simp, zero_mul,
      zero_add, deriv_defInt_kernel ha F δ2 β2, hβ2_sub]
    have hβ2' : β2.derivative = -Polynomial.C (q 2⁻¹) := by
      simp only [β2, t, Polynomial.derivative_add, Polynomial.derivative_mul,
        Polynomial.derivative_C, zero_mul, Polynomial.derivative_X, mul_one, zero_add, add_zero]
      rw [map_neg q, map_neg Polynomial.C]
    have hδ2' : δ2.derivative = -1 := by simp [δ2]
    have hsub : Polynomial.C (q 2⁻¹) * h2 - Polynomial.X = β2 - Polynomial.C x := by
      rw [← hβ2_sub]; simp only [δ2]; ring
    rw [hβ2', hδ2', hsub, h4a]
    linear_combination
      -((β2 ^ a + (β2 - Polynomial.C x) ^ a) * F.comp β2) * h2c
        - (2 * (Polynomial.C (q 2⁻¹) * h2) ^ a * F.comp β2) * h2c
  have hL3 : L3 = J3.derivative - (β3 - Polynomial.C x) ^ a * F.comp β3 := by
    dsimp only [L3, J3, E3]
    rw [h2half, ← hβ3_sub, defInt_shift_kernel (a - 1) F δ3 β3, hβ3_sub]
    simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, hβ3_add, eval_map_C]
    rw [Polynomial.derivative_mul, Polynomial.derivative_ofNat, zero_mul, zero_add,
      deriv_defInt_kernel ha F δ3 β3, hβ3_sub]
    have hβ3' : β3.derivative = Polynomial.C (q 2⁻¹) := by simp [β3, t]
    have hδ3' : δ3.derivative = 2 := by
      dsimp only [δ3, branchD1]
      rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
        Polynomial.derivative_X, mul_one]
      exact hq2
    have hsub : Polynomial.C (q 2⁻¹) * h3 + (branchD1 - Polynomial.C x) = β3 - Polynomial.C x := by
      rw [← hβ3_sub]; ring
    rw [hβ3', hδ3', hsub, h4a]
    linear_combination -(β3 - Polynomial.C x) ^ a * F.comp β3 * h2c
  rw [hL1, hL2, hL3, defInt_sub, defInt_sub, defInt_sub, defInt_derivative, defInt_derivative,
    defInt_derivative]
  let P_s : Polynomial A := Polynomial.X ^ a * F
  let P_sx : Polynomial A := (Polynomial.X - Polynomial.C x) ^ a * F
  have h2x : q 2 * xhalf = x := by
    simp only [xhalf, ← mul_assoc, ← map_mul]; rw [show (2 * 2⁻¹ : ℚ) = 1 by norm_num, map_one,
      one_mul]
  have hq2i : q (2⁻¹)⁻¹ = 2 := by rw [inv_inv, map_ofNat]
  have hq2ni : q (-2⁻¹)⁻¹ = -2 := by
    rw [show ((-2⁻¹ : ℚ)⁻¹) = -2 by norm_num, map_neg, map_ofNat]
  have hδ1_h : δ1.eval xhalf = x := by
    dsimp only [δ1, branchD1]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    exact h2x
  have hδ1_0 : δ1.eval 0 = 0 := by
    dsimp only [δ1, branchD1]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_zero]
  have hδ2_x : δ2.eval x = 0 := by simp [δ2]
  have hδ2_0 : δ2.eval 0 = x := by simp [δ2]
  have hβ1_0 : β1.eval 0 = q 2⁻¹ * h := by simp [β1, t]
  have hβ2_0 : β2.eval 0 = q 2⁻¹ * h + q 4⁻¹ * x := by simp [β2, t]
  have hβ3_0 : β3.eval 0 = q 2⁻¹ * h - q 4⁻¹ * x := by simp [β3, t]
  have hJ1_h : J1.eval xhalf = 2 * defInt P_sx x (q 2⁻¹ * h + q 4⁻¹ * x) := by
    dsimp only [J1, P_sx]; rw [Polynomial.eval_mul, Polynomial.eval_ofNat, eval_defInt_kernel_at,
      hδ1_h, hβ1_h]
  have hJ1_0 : J1.eval 0 = 2 * defInt P_s 0 (q 2⁻¹ * h) := by
    dsimp only [J1, P_s]; rw [Polynomial.eval_mul, Polynomial.eval_ofNat, eval_defInt_kernel_at,
      hδ1_0, hβ1_0]; simp
  have hJ2_x : J2.eval x = -4 * defInt P_s 0 (q 2⁻¹ * h - q 4⁻¹ * x) := by
    dsimp only [J2, P_s]; rw [Polynomial.eval_mul, show (-4 : Polynomial A).eval x = -4 by simp,
      eval_defInt_kernel_at, hδ2_x, hβ2_x]; simp
  have hJ2_0 : J2.eval 0 = -4 * defInt P_sx x (q 2⁻¹ * h + q 4⁻¹ * x) := by
    dsimp only [J2, P_sx]; rw [Polynomial.eval_mul, show (-4 : Polynomial A).eval 0 = -4 by simp,
      eval_defInt_kernel_at, hδ2_0, hβ2_0]
  have hJ3_h : J3.eval xhalf = 2 * defInt P_sx x (q 2⁻¹ * h) := by
    dsimp only [J3, P_sx]; rw [Polynomial.eval_mul, Polynomial.eval_ofNat, eval_defInt_kernel_at,
      hδ1_h, hβ3_h]
  have hJ3_0 : J3.eval 0 = 2 * defInt P_s 0 (q 2⁻¹ * h - q 4⁻¹ * x) := by
    dsimp only [J3, P_s]; rw [Polynomial.eval_mul, Polynomial.eval_ofNat, eval_defInt_kernel_at,
      hδ1_0, hβ3_0]; simp
  have e1b : q 2⁻¹ * xhalf + q 2⁻¹ * h = q 2⁻¹ * h + q 4⁻¹ * x := by
    simp only [β1, t, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] at hβ1_h
    exact hβ1_h
  have e2b : q (-2⁻¹) * x + (q 2⁻¹ * h + q 4⁻¹ * x) = q 2⁻¹ * h - q 4⁻¹ * x := by
    simp only [β2, t, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] at hβ2_x
    exact hβ2_x
  have e3b : q 2⁻¹ * xhalf + (q 2⁻¹ * h - q 4⁻¹ * x) = q 2⁻¹ * h := by
    simp only [β3, t, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] at hβ3_h
    exact hβ3_h
  have hI1 : defInt (β1 ^ a * F.comp β1) 0 xhalf =
      2 * defInt P_s (q 2⁻¹ * h) (q 2⁻¹ * h + q 4⁻¹ * x) := by
    rw [show β1 ^ a * F.comp β1 = P_s.comp β1 by
        simp [P_s, Polynomial.mul_comp, Polynomial.pow_comp],
      defInt_comp_qscale P_s 2⁻¹ (by norm_num)]
    change q (2⁻¹)⁻¹ * defInt P_s (q 2⁻¹ * 0 + q 2⁻¹ * h) (q 2⁻¹ * xhalf + q 2⁻¹ * h) = _
    rw [hq2i, mul_zero, zero_add, e1b]
  have hI2 : defInt ((β2 ^ a + (β2 - Polynomial.C x) ^ a) * F.comp β2) 0 x =
      2 * defInt P_s (q 2⁻¹ * h - q 4⁻¹ * x) (q 2⁻¹ * h + q 4⁻¹ * x) +
      2 * defInt P_sx (q 2⁻¹ * h - q 4⁻¹ * x) (q 2⁻¹ * h + q 4⁻¹ * x) := by
    rw [show (β2 ^ a + (β2 - Polynomial.C x) ^ a) * F.comp β2 = (P_s + P_sx).comp β2 by
      simp [P_s, P_sx, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp,
        Polynomial.sub_comp, add_mul],
      defInt_comp_qscale (P_s + P_sx) (-2⁻¹) (by norm_num)]
    change q (-2⁻¹)⁻¹ * defInt (P_s + P_sx) (q (-2⁻¹) * 0 + (q 2⁻¹ * h + q 4⁻¹ * x))
      (q (-2⁻¹) * x + (q 2⁻¹ * h + q 4⁻¹ * x)) = _
    rw [hq2ni, mul_zero, zero_add, e2b,
      defInt_swap (P_s + P_sx) (q 2⁻¹ * h + q 4⁻¹ * x) (q 2⁻¹ * h - q 4⁻¹ * x), defInt_add]
    ring
  have hI3 : defInt ((β3 - Polynomial.C x) ^ a * F.comp β3) 0 xhalf =
      2 * defInt P_sx (q 2⁻¹ * h - q 4⁻¹ * x) (q 2⁻¹ * h) := by
    rw [show (β3 - Polynomial.C x) ^ a * F.comp β3 = P_sx.comp β3 by
      simp [P_sx, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp],
      defInt_comp_qscale P_sx 2⁻¹ (by norm_num)]
    change q (2⁻¹)⁻¹ * defInt P_sx (q 2⁻¹ * 0 + (q 2⁻¹ * h - q 4⁻¹ * x))
      (q 2⁻¹ * xhalf + (q 2⁻¹ * h - q 4⁻¹ * x)) = _
    rw [hq2i, mul_zero, zero_add, e3b]
  rw [hJ1_h, hJ1_0, hJ2_x, hJ2_0, hJ3_h, hJ3_0, hI1, hI2, hI3]
  have hs1 := defInt_split P_s 0 (q 2⁻¹ * h - q 4⁻¹ * x) (q 2⁻¹ * h)
  have hs2 := defInt_split P_s (q 2⁻¹ * h - q 4⁻¹ * x) (q 2⁻¹ * h) (q 2⁻¹ * h + q 4⁻¹ * x)
  have hs3 := defInt_split P_sx x (q 2⁻¹ * h) (q 2⁻¹ * h + q 4⁻¹ * x)
  have hs4 := defInt_split P_sx (q 2⁻¹ * h - q 4⁻¹ * x) (q 2⁻¹ * h) (q 2⁻¹ * h + q 4⁻¹ * x)
  linear_combination -2 * hs1 + 2 * hs2 - 2 * hs3 + 2 * hs4

private theorem three_branch_const_eval {A : Type*} [CommRing A] [Algebra ℚ A]
    {a : ℕ} (ha : 1 ≤ a) (h x : A) :
    let q : ℚ →+* A := algebraMap ℚ A
    let xhalf : A := q 2⁻¹ * x
    (-defInt (Q_val a (branchE1 a) (branchH1 h)) 0 xhalf) +
      defInt (Q_val a (branchE2 a x) (branchH2 h x)) 0 x -
      defInt (Q_val a (branchE3 a x) (branchH3 h x)) 0 xhalf =
      defInt (Polynomial.X ^ a * (Polynomial.X - Polynomial.C x) ^ a) 0 x := by
  intro q xhalf
  let t : Polynomial A := Polynomial.X
  let h1 : Polynomial A := Polynomial.C h - Polynomial.C (q 3) * t
  let h2 : Polynomial A := Polynomial.C (h - q (3 / 2) * x) + t
  let h3 : Polynomial A := Polynomial.C (h - xhalf) - Polynomial.C (q 3) * t
  let δ1 : Polynomial A := Polynomial.C (q 2) * t
  let δ2 : Polynomial A := Polynomial.C x - t
  let δ3 : Polynomial A := Polynomial.C (q 2) * t
  let E1 : Polynomial (Polynomial A) := branchE1 a
  let E2 : Polynomial (Polynomial A) := branchE2 a x
  let E3 : Polynomial (Polynomial A) := branchE3 a x
  change (-defInt (Q_val a E1 h1) 0 xhalf) + defInt (Q_val a E2 h2) 0 x -
    defInt (Q_val a E3 h3) 0 xhalf =
    defInt (Polynomial.X ^ a * (Polynomial.X - Polynomial.C x) ^ a) 0 x
  let β1 : Polynomial A := Polynomial.C (q 2⁻¹) * t + Polynomial.C (q 2⁻¹ * h)
  let β2 : Polynomial A :=
    Polynomial.C (q (-2⁻¹)) * t + Polynomial.C (q 2⁻¹ * h + q 4⁻¹ * x)
  let β3 : Polynomial A := Polynomial.C (q 2⁻¹) * t + Polynomial.C (q 2⁻¹ * h - q 4⁻¹ * x)
  have hβ1_sub : β1 - δ1 = Polynomial.C (q 2⁻¹) * h1 := (branch_lin_identities h x).1
  have hβ2_sub : β2 - δ2 = Polynomial.C (q 2⁻¹) * h2 := (branch_lin_identities h x).2.1
  have hβ3_sub : β3 - δ3 = Polynomial.C (q 2⁻¹) * h3 := (branch_lin_identities h x).2.2.1
  have hβ1_h : β1.eval xhalf = q 2⁻¹ * h + q 4⁻¹ * x := (branch_lin_identities h x).2.2.2.1
  have hβ2_x : β2.eval x = q 2⁻¹ * h - q 4⁻¹ * x := (branch_lin_identities h x).2.2.2.2.1
  have hβ3_h : β3.eval xhalf = q 2⁻¹ * h := (branch_lin_identities h x).2.2.2.2.2
  have hβ1_add : Polynomial.C (q 2⁻¹) * h1 + δ1 = β1 := by rw [← hβ1_sub]; ring
  have hβ2_add : Polynomial.C (q 2⁻¹) * h2 + δ2 = β2 := by rw [← hβ2_sub]; ring
  have hβ3_add : Polynomial.C (q 2⁻¹) * h3 + δ3 = β3 := by rw [← hβ3_sub]; ring
  have h2half : ∀ u : Polynomial A,
      algebraMap ℚ (Polynomial A) 2⁻¹ * u = Polynomial.C (q 2⁻¹) * u :=
    fun _ => rfl
  have hq2 : (Polynomial.C (q 2) : Polynomial A) = 2 := by rw [map_ofNat, map_ofNat]
  have h2a_int : ∀ b : Polynomial A,
      algebraMap ℚ (Polynomial A) (2 * a : ℚ) *
        defInt (Polynomial.X ^ (a - 1) * Polynomial.X ^ a) 0 b = b ^ (2 * a) := by
    intro b
    rw [← pow_add, show a - 1 + a = 2 * a - 1 by omega, defInt_X_pow,
      show 2 * a - 1 + 1 = 2 * a by omega, zero_pow (by omega), sub_zero, ← mul_assoc, ← map_mul]
    have h1 : (2 * (a : ℚ)) * ((2 * a - 1 : ℕ) + 1 : ℚ)⁻¹ = 1 := by
      have hne : (2 * a : ℚ) ≠ 0 := by positivity
      rw [← Nat.cast_succ, show (2 * a - 1).succ = 2 * a by omega, Nat.cast_mul,
        Nat.cast_ofNat, mul_inv_cancel₀ hne]
    rw [h1, map_one, one_mul]
  let Wa : Polynomial A := Polynomial.X ^ a
  let Wx : Polynomial A := (Polynomial.X - Polynomial.C x) ^ a
  let K1 : Polynomial A := -defInt ((Polynomial.X - Polynomial.C δ1) ^ a * Wa.map Polynomial.C)
    δ1 β1
  let K2 : Polynomial A := 2 * defInt ((Polynomial.X - Polynomial.C δ2) ^ a *
    (Wa + Wx).map Polynomial.C) δ2 β2
  let K3 : Polynomial A := -defInt ((Polynomial.X - Polynomial.C δ3) ^ a * Wx.map Polynomial.C)
    δ3 β3
  have h4a_split : algebraMap ℚ (Polynomial A) (4 * a : ℚ) * Polynomial.C (q 2⁻¹) =
      algebraMap ℚ (Polynomial A) (2 * a : ℚ) := by
    rw [algMap_rat_poly, algMap_rat_poly, ← map_mul, ← map_mul]; congr 2; ring
  have h2a_cast : algebraMap ℚ (Polynomial A) (2 * a : ℚ) = 2 * (a : Polynomial A) := by
    rw [algMap_rat_poly, map_mul, map_ofNat, map_natCast, map_mul, map_ofNat, map_natCast]
  have hc2_sq : Polynomial.C (q 2⁻¹) * Polynomial.C (q 2⁻¹) = Polynomial.C (q 4⁻¹) := by
    rw [← map_mul, ← map_mul]; congr 2; norm_num
  have hq34 : Polynomial.C (q 4⁻¹) - 1 = -Polynomial.C (q (3 / 4)) := by
    rw [show (1 : Polynomial A) = Polynomial.C (q 1) by rw [map_one, map_one], ← map_sub,
      ← map_neg, ← map_sub, ← map_neg]; congr 2; norm_num
  have h2c4 : (2 : Polynomial A) * Polynomial.C (q 4⁻¹) = Polynomial.C (q 2⁻¹) := by
    rw [← hq2, ← map_mul, ← map_mul]; congr 2; norm_num
  have hQ1 : Q_val a E1 h1 = K1.derivative -
      Polynomial.C (q (3 / 4)) * (Polynomial.C (q 2⁻¹) * h1) ^ (2 * a) +
      Polynomial.C (q 4⁻¹) * β1 ^ (2 * a) := by
    dsimp only [Q_val, E1, K1]
    rw [h2half, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C, hβ1_add]
    have hmul : Polynomial.X ^ (a - 1) * (Polynomial.C (Polynomial.C (q 2⁻¹)) *
        (Polynomial.X ^ a - (Polynomial.X + Polynomial.C δ1) ^ a)) =
        Polynomial.C (Polynomial.C (q 2⁻¹)) * (Polynomial.X ^ (a - 1) * Polynomial.X ^ a -
          Polynomial.X ^ (a - 1) *
            (Wa.map Polynomial.C).comp (Polynomial.X + Polynomial.C δ1)) := by
      simp [Wa, Polynomial.pow_comp, mul_sub]; ring
    rw [hmul, defInt_C_mul, ← mul_assoc, h4a_split, defInt_sub,
      mul_sub (algebraMap ℚ (Polynomial A) (2 * a : ℚ)), h2a_int, ← hβ1_sub,
      defInt_shift_kernel (a - 1) Wa δ1 β1, hβ1_sub, Polynomial.derivative_neg,
      deriv_defInt_kernel ha Wa δ1 β1, hβ1_sub]
    have hβ1' : β1.derivative = Polynomial.C (q 2⁻¹) := by simp [β1, t]
    have hδ1' : δ1.derivative = 2 := by simp [δ1, t, hq2]
    have hWa_comp : Wa.comp β1 = β1 ^ a := by simp [Wa]
    have hpow_2a : ∀ u : Polynomial A, u ^ (2 * a) = (u ^ a) ^ 2 := fun u => by
      rw [← pow_mul, mul_comm a 2]
    rw [hβ1', hδ1', hWa_comp, h2a_cast, mul_pow, sq (Polynomial.C (q 2⁻¹)),
      hpow_2a (Polynomial.C (q 2⁻¹) * h1), hpow_2a β1]
    linear_combination
      (((Polynomial.C (q 2⁻¹) * h1) ^ a - β1 ^ a) ^ 2) * hc2_sq
        + ((Polynomial.C (q 2⁻¹) * h1) ^ a) ^ 2 * hq34
        - ((Polynomial.C (q 2⁻¹) * h1) ^ a * β1 ^ a) * h2c4
  have hQ2 : Q_val a E2 h2 = K2.derivative - (Polynomial.C (q 2⁻¹) * h2) ^ (2 * a) +
      Polynomial.C (q 4⁻¹) * β2 ^ (2 * a) + Polynomial.C (q 4⁻¹) * (β2 - Polynomial.C x) ^ (2 * a) +
      Polynomial.C (q 2⁻¹) * (β2 ^ a * (β2 - Polynomial.C x) ^ a) := by
    dsimp only [Q_val, E2, K2]
    rw [h2half, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, hβ2_add]
    have hsub : Polynomial.C (q 2⁻¹) * h2 - t = β2 - Polynomial.C x := by
      rw [← hβ2_sub]; simp only [δ2]; ring
    rw [hsub]
    have hcomp_add : ((Wa + Wx).map Polynomial.C).comp (Polynomial.X + Polynomial.C δ2) =
        (Polynomial.X + Polynomial.C δ2) ^ a + (Polynomial.X - Polynomial.C t) ^ a := by
      simp only [Wa, Wx, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sub,
        Polynomial.map_X, Polynomial.map_C, Polynomial.add_comp, Polynomial.pow_comp,
        Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
      congr 2; simp only [δ2, Polynomial.C_sub]; ring
    have hmul : Polynomial.X ^ (a - 1) * (Polynomial.X ^ a - Polynomial.C (Polynomial.C (q 2⁻¹)) *
        ((Polynomial.X + Polynomial.C δ2) ^ a + (Polynomial.X - Polynomial.C t) ^ a)) =
        Polynomial.X ^ (a - 1) * Polynomial.X ^ a - Polynomial.C (Polynomial.C (q 2⁻¹)) *
          (Polynomial.X ^ (a - 1) *
            ((Wa + Wx).map Polynomial.C).comp (Polynomial.X + Polynomial.C δ2)) := by
      rw [hcomp_add]; ring
    rw [hmul, defInt_sub, defInt_C_mul, mul_sub (algebraMap ℚ (Polynomial A) (4 * a : ℚ)),
      ← mul_assoc, h4a_split,
      show algebraMap ℚ (Polynomial A) (4 * a : ℚ) =
        2 * algebraMap ℚ (Polynomial A) (2 * a : ℚ) by
          rw [algMap_rat_poly, algMap_rat_poly, ← hq2, ← map_mul, ← map_mul]; congr 2; ring,
      mul_assoc, h2a_int, ← hβ2_sub, defInt_shift_kernel (a - 1) (Wa + Wx) δ2 β2, hβ2_sub,
      Polynomial.derivative_mul, Polynomial.derivative_ofNat, zero_mul, zero_add,
      deriv_defInt_kernel ha (Wa + Wx) δ2 β2, hβ2_sub]
    have hβ2' : β2.derivative = -Polynomial.C (q 2⁻¹) := by
      simp only [β2, t, Polynomial.derivative_add, Polynomial.derivative_mul,
        Polynomial.derivative_C, zero_mul, Polynomial.derivative_X, mul_one, zero_add, add_zero]
      rw [map_neg q, map_neg Polynomial.C]
    have hδ2' : δ2.derivative = -1 := by simp [δ2, t]
    have hW_comp : (Wa + Wx).comp β2 = β2 ^ a + (β2 - Polynomial.C x) ^ a := by
      simp [Wa, Wx, Polynomial.add_comp, Polynomial.pow_comp, Polynomial.sub_comp]
    have hpow_2a : ∀ u : Polynomial A, u ^ (2 * a) = (u ^ a) ^ 2 := fun u => by
      rw [← pow_mul, mul_comm a 2]
    rw [hβ2', hδ2', hW_comp, h2a_cast,
      hpow_2a (Polynomial.C (q 2⁻¹) * h2), hpow_2a β2, hpow_2a (β2 - Polynomial.C x)]
    linear_combination
      ((β2 ^ a + (β2 - Polynomial.C x) ^ a) ^ 2) * hc2_sq
        + (β2 ^ a * (β2 - Polynomial.C x) ^ a) * h2c4
  have hQ3 : Q_val a E3 h3 = K3.derivative -
      Polynomial.C (q (3 / 4)) * (Polynomial.C (q 2⁻¹) * h3) ^ (2 * a) +
      Polynomial.C (q 4⁻¹) * (β3 - Polynomial.C x) ^ (2 * a) := by
    dsimp only [Q_val, E3, K3]
    rw [h2half, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C]
    have hsub : Polynomial.C (q 2⁻¹) * h3 + (δ3 - Polynomial.C x) = β3 - Polynomial.C x := by
      rw [← hβ3_sub]; ring
    rw [hsub]
    have hcomp_wx : (Wx.map Polynomial.C).comp (Polynomial.X + Polynomial.C δ3) =
        (Polynomial.X + Polynomial.C (δ3 - Polynomial.C x)) ^ a := by
      simp only [Wx, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
        Polynomial.C_sub]; ring
    have hmul : Polynomial.X ^ (a - 1) * (Polynomial.C (Polynomial.C (q 2⁻¹)) *
        (Polynomial.X ^ a - (Polynomial.X + Polynomial.C (δ3 - Polynomial.C x)) ^ a)) =
        Polynomial.C (Polynomial.C (q 2⁻¹)) * (Polynomial.X ^ (a - 1) * Polynomial.X ^ a -
          Polynomial.X ^ (a - 1) *
            (Wx.map Polynomial.C).comp (Polynomial.X + Polynomial.C δ3)) := by
      rw [hcomp_wx]; ring
    rw [hmul, defInt_C_mul, ← mul_assoc, h4a_split, defInt_sub,
      mul_sub (algebraMap ℚ (Polynomial A) (2 * a : ℚ)), h2a_int, ← hβ3_sub,
      defInt_shift_kernel (a - 1) Wx δ3 β3, hβ3_sub, Polynomial.derivative_neg,
      deriv_defInt_kernel ha Wx δ3 β3, hβ3_sub]
    have hβ3' : β3.derivative = Polynomial.C (q 2⁻¹) := by simp [β3, t]
    have hδ3' : δ3.derivative = 2 := by simp [δ3, t, hq2]
    have hWx_comp : Wx.comp β3 = (β3 - Polynomial.C x) ^ a := by
      simp [Wx, Polynomial.pow_comp, Polynomial.sub_comp]
    have hpow_2a : ∀ u : Polynomial A, u ^ (2 * a) = (u ^ a) ^ 2 := fun u => by
      rw [← pow_mul, mul_comm a 2]
    rw [hβ3', hδ3', hWx_comp, h2a_cast, mul_pow, sq (Polynomial.C (q 2⁻¹)),
      hpow_2a (Polynomial.C (q 2⁻¹) * h3), hpow_2a (β3 - Polynomial.C x)]
    linear_combination
      (((Polynomial.C (q 2⁻¹) * h3) ^ a - (β3 - Polynomial.C x) ^ a) ^ 2) * hc2_sq
        + ((Polynomial.C (q 2⁻¹) * h3) ^ a) ^ 2 * hq34
        - ((Polynomial.C (q 2⁻¹) * h3) ^ a * (β3 - Polynomial.C x) ^ a) * h2c4
  rw [hQ1, hQ2, hQ3]
  simp only [defInt_add, defInt_sub, defInt_C_mul, defInt_derivative]
  let P_2a : Polynomial A := Polynomial.X ^ (2 * a)
  let P_2ax : Polynomial A := (Polynomial.X - Polynomial.C x) ^ (2 * a)
  let P_mix : Polynomial A := Polynomial.X ^ a * (Polynomial.X - Polynomial.C x) ^ a
  have h2x : q 2 * xhalf = x := by
    simp only [xhalf, ← mul_assoc, ← map_mul]; rw [show (2 * 2⁻¹ : ℚ) = 1 by norm_num, map_one,
      one_mul]
  have hpow2a : ∀ u : Polynomial A, u ^ a * u ^ a = u ^ (2 * a) := fun u => by
    rw [← pow_add, two_mul]
  let u0 : A := q 2⁻¹ * h
  let u1 : A := q 2⁻¹ * h - q 4⁻¹ * x
  let u2 : A := q 2⁻¹ * h - q (3 / 4) * x
  let u3 : A := q 2⁻¹ * h - x
  let u4 : A := q 2⁻¹ * h + q 4⁻¹ * x
  let u5 : A := q 2⁻¹ * h - q (5 / 4) * x
  let Fv : A → A := fun v => q ((2 * a + 1 : ℕ) : ℚ)⁻¹ * v ^ (2 * a + 1)
  have hP2a_int : ∀ p r : A, defInt P_2a p r = Fv r - Fv p := fun p r => by
    simp only [P_2a, Fv, defInt_X_pow]
    have hqeq : algebraMap ℚ A ((2 * a : ℕ) + 1 : ℚ)⁻¹ = q ((2 * a + 1 : ℕ) : ℚ)⁻¹ := by
      congr 1; push_cast; rfl
    rw [hqeq]; ring
  have hP2ax_int : ∀ p r : A, defInt P_2ax p r = Fv (r - x) - Fv (p - x) := fun p r => by
    rw [show P_2ax = P_2a.comp (Polynomial.X + Polynomial.C (-x)) by
      simp [P_2ax, P_2a, Polynomial.pow_comp, sub_eq_add_neg], defInt_comp_shift, hP2a_int]
    simp [sub_eq_add_neg]
  have hδ1_h : δ1.eval xhalf = x := by simp [δ1, t, h2x]
  have hδ1_0 : δ1.eval 0 = 0 := by simp [δ1, t]
  have hδ2_x : δ2.eval x = 0 := by simp [δ2, t]
  have hδ2_0 : δ2.eval 0 = x := by simp [δ2, t]
  have hβ1_0 : β1.eval 0 = u0 := by simp [β1, t, u0]
  have hβ2_0 : β2.eval 0 = u4 := by simp [β2, t, u4]
  have hβ3_0 : β3.eval 0 = u1 := by simp [β3, t, u1]
  have hK1_h : K1.eval xhalf = -defInt P_mix x u4 := by
    dsimp only [K1, P_mix, Wa]; rw [Polynomial.eval_neg, eval_defInt_kernel_at, hδ1_h, hβ1_h]
    rw [mul_comm]
  have hK1_0 : K1.eval 0 = -defInt P_2a 0 u0 := by
    dsimp only [K1, P_2a, Wa]; rw [Polynomial.eval_neg, eval_defInt_kernel_at, hδ1_0, hβ1_0]
    simp [hpow2a]
  have hK2_x : K2.eval x = 2 * (defInt P_2a 0 u1 + defInt P_mix 0 u1) := by
    dsimp only [K2, P_2a, P_mix, Wa, Wx]
    rw [Polynomial.eval_mul, Polynomial.eval_ofNat, eval_defInt_kernel_at, hδ2_x, hβ2_x]
    simp [u1, mul_add, defInt_add, hpow2a]
  have hK2_0 : K2.eval 0 = 2 * (defInt P_mix x u4 + defInt P_2ax x u4) := by
    dsimp only [K2, P_mix, P_2ax, Wa, Wx]
    rw [Polynomial.eval_mul, Polynomial.eval_ofNat, eval_defInt_kernel_at, hδ2_0, hβ2_0]
    rw [mul_add, defInt_add, hpow2a, mul_comm ((Polynomial.X - Polynomial.C x) ^ a)]
  have hK3_h : K3.eval xhalf = -defInt P_2ax x u0 := by
    dsimp only [K3, P_2ax, Wx]; rw [Polynomial.eval_neg, eval_defInt_kernel_at, hδ1_h, hβ3_h]
    rw [hpow2a]
  have hK3_0 : K3.eval 0 = -defInt P_mix 0 u1 := by
    dsimp only [K3, P_mix, Wx]; rw [Polynomial.eval_neg, eval_defInt_kernel_at, hδ1_0, hβ3_0]
    simp
  have hq2i : q (2⁻¹)⁻¹ = 2 := by rw [inv_inv, map_ofNat]
  have hq2ni : q (-2⁻¹)⁻¹ = -2 := by
    rw [show ((-2⁻¹ : ℚ)⁻¹) = -2 by norm_num, map_neg, map_ofNat]
  have hq32ni : q (-(3 / 2))⁻¹ = -q (2 / 3) := by
    rw [← map_neg]; exact algMap_rat_eq (by norm_num)
  have e1b : q 2⁻¹ * xhalf + q 2⁻¹ * h = u4 := by
    simp only [β1, t, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] at hβ1_h
    exact hβ1_h
  have e2b : q (-2⁻¹) * x + (q 2⁻¹ * h + q 4⁻¹ * x) = u1 := by
    simp only [β2, t, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] at hβ2_x
    exact hβ2_x
  have e3b : q 2⁻¹ * xhalf + (q 2⁻¹ * h - q 4⁻¹ * x) = u0 := by
    simp only [β3, t, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] at hβ3_h
    exact hβ3_h
  have hu1x : u1 - x = u5 := by
    simp only [u1, u5]
    have : -q 4⁻¹ - 1 = -q (5 / 4) := by
      rw [show (1 : A) = q 1 by rw [map_one], ← map_neg, ← map_sub, ← map_neg]
      exact algMap_rat_eq (by norm_num)
    linear_combination x * this
  have hu4x : u4 - x = u2 := by
    simp only [u4, u2]
    have : q 4⁻¹ - 1 = -q (3 / 4) := by
      rw [show (1 : A) = q 1 by rw [map_one], ← map_sub, ← map_neg]
      exact algMap_rat_eq (by norm_num)
    linear_combination x * this
  have hImix : defInt (β2 ^ a * (β2 - Polynomial.C x) ^ a) 0 x =
      2 * defInt P_mix u1 u4 := by
    rw [show β2 ^ a * (β2 - Polynomial.C x) ^ a = P_mix.comp β2 by
      simp [P_mix, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp],
      defInt_comp_qscale P_mix (-2⁻¹) (by norm_num)]
    change q (-2⁻¹)⁻¹ * defInt P_mix (q (-2⁻¹) * 0 + u4)
      (q (-2⁻¹) * x + (q 2⁻¹ * h + q 4⁻¹ * x)) = _
    rw [hq2ni, mul_zero, zero_add, e2b, defInt_swap P_mix u4 u1]
    ring
  have hI_h1 : defInt ((Polynomial.C (q 2⁻¹) * h1) ^ (2 * a)) 0 xhalf =
      q (2 / 3) * (Fv u0 - Fv u2) := by
    have hlin : Polynomial.C (q 2⁻¹) * h1 = Polynomial.C (q (-(3 / 2))) * t + Polynomial.C u0 := by
      simp only [h1, u0, t, mul_sub]
      rw [← mul_assoc (Polynomial.C (q 2⁻¹)), ← map_mul Polynomial.C, ← map_mul Polynomial.C,
        ← map_mul q, show (2⁻¹ * 3 : ℚ) = -(-(3 / 2)) by norm_num, map_neg, map_neg]; ring
    rw [hlin, show (Polynomial.C (q (-(3 / 2))) * t + Polynomial.C u0) ^ (2 * a) =
        P_2a.comp (Polynomial.C (q (-(3 / 2))) * t + Polynomial.C u0) by simp [P_2a],
      defInt_comp_qscale P_2a (-(3 / 2)) (by norm_num)]
    change q (-(3 / 2))⁻¹ * defInt P_2a (q (-(3 / 2)) * 0 + u0) (q (-(3 / 2)) * xhalf + u0) = _
    rw [hq32ni, mul_zero, zero_add, hP2a_int]
    have ea : q (-(3 / 2)) * xhalf + u0 = u2 := by
      simp only [xhalf, u0, u2, ← mul_assoc, ← map_mul]
      rw [show (-(3 / 2) * 2⁻¹ : ℚ) = -(3 / 4) by norm_num, map_neg]; ring
    rw [ea]; ring
  have hI_h2 : defInt ((Polynomial.C (q 2⁻¹) * h2) ^ (2 * a)) 0 x = 2 * (Fv u1 - Fv u2) := by
    have hlin : Polynomial.C (q 2⁻¹) * h2 = Polynomial.C (q 2⁻¹) * t + Polynomial.C u2 := by
      simp only [h2, u2, t, mul_add, mul_sub, map_sub, ← map_mul]
      rw [← mul_assoc (q 2⁻¹), ← map_mul q, show (2⁻¹ * (3 / 2) : ℚ) = 3 / 4 by norm_num]; ring
    rw [hlin, show (Polynomial.C (q 2⁻¹) * t + Polynomial.C u2) ^ (2 * a) =
        P_2a.comp (Polynomial.C (q 2⁻¹) * t + Polynomial.C u2) by simp [P_2a],
      defInt_comp_qscale P_2a 2⁻¹ (by norm_num)]
    change q (2⁻¹)⁻¹ * defInt P_2a (q 2⁻¹ * 0 + u2) (q 2⁻¹ * x + u2) = _
    rw [hq2i, mul_zero, zero_add, hP2a_int]
    have eb : q 2⁻¹ * x + u2 = u1 := by
      simp only [u1, u2]
      have : q 2⁻¹ - q (3 / 4) = -q 4⁻¹ := by
        rw [← map_sub, ← map_neg]; exact algMap_rat_eq (by norm_num)
      linear_combination x * this
    rw [eb]
  have hI_h3 : defInt ((Polynomial.C (q 2⁻¹) * h3) ^ (2 * a)) 0 xhalf =
      q (2 / 3) * (Fv u1 - Fv u3) := by
    have hlin : Polynomial.C (q 2⁻¹) * h3 = Polynomial.C (q (-(3 / 2))) * t + Polynomial.C u1 := by
      simp only [h3, xhalf, u1, t, mul_sub, map_sub]
      rw [← mul_assoc (Polynomial.C (q 2⁻¹)), ← map_mul Polynomial.C, ← map_mul Polynomial.C,
        ← map_mul Polynomial.C, ← mul_assoc (q 2⁻¹), ← map_mul q, ← map_mul q,
        show (2⁻¹ * 3 : ℚ) = -(-(3 / 2)) by norm_num, show (2⁻¹ * 2⁻¹ : ℚ) = 4⁻¹ by norm_num,
        map_neg, map_neg]; ring
    rw [hlin, show (Polynomial.C (q (-(3 / 2))) * t + Polynomial.C u1) ^ (2 * a) =
        P_2a.comp (Polynomial.C (q (-(3 / 2))) * t + Polynomial.C u1) by simp [P_2a],
      defInt_comp_qscale P_2a (-(3 / 2)) (by norm_num)]
    change q (-(3 / 2))⁻¹ * defInt P_2a (q (-(3 / 2)) * 0 + u1) (q (-(3 / 2)) * xhalf + u1) = _
    rw [hq32ni, mul_zero, zero_add, hP2a_int]
    have ea : q (-(3 / 2)) * xhalf + u1 = u3 := by
      simp only [xhalf, u1, u3, ← mul_assoc, ← map_mul]
      have : q (-(3 / 2) * 2⁻¹) - q 4⁻¹ = -1 := by
        rw [← map_sub, show (-(3 / 2) * 2⁻¹ - 4⁻¹ : ℚ) = -1 by norm_num, map_neg, map_one]
      linear_combination x * this
    rw [ea]; ring
  have hI_β1 : defInt (β1 ^ (2 * a)) 0 xhalf = 2 * (Fv u4 - Fv u0) := by
    rw [show β1 ^ (2 * a) = P_2a.comp β1 by simp [P_2a],
      defInt_comp_qscale P_2a 2⁻¹ (by norm_num)]
    change q (2⁻¹)⁻¹ * defInt P_2a (q 2⁻¹ * 0 + u0) (q 2⁻¹ * xhalf + q 2⁻¹ * h) = _
    rw [hq2i, mul_zero, zero_add, hP2a_int, e1b]
  have hI_β2 : defInt (β2 ^ (2 * a)) 0 x = 2 * (Fv u4 - Fv u1) := by
    rw [show β2 ^ (2 * a) = P_2a.comp β2 by simp [P_2a],
      defInt_comp_qscale P_2a (-2⁻¹) (by norm_num)]
    change q (-2⁻¹)⁻¹ * defInt P_2a (q (-2⁻¹) * 0 + u4) (q (-2⁻¹) * x + (q 2⁻¹ * h + q 4⁻¹ * x)) = _
    rw [hq2ni, mul_zero, zero_add, hP2a_int, e2b]; ring
  have hI_β2x : defInt ((β2 - Polynomial.C x) ^ (2 * a)) 0 x = 2 * (Fv u2 - Fv u5) := by
    rw [show (β2 - Polynomial.C x) ^ (2 * a) = P_2ax.comp β2 by
      simp [P_2ax, Polynomial.pow_comp, Polynomial.sub_comp],
      defInt_comp_qscale P_2ax (-2⁻¹) (by norm_num)]
    change q (-2⁻¹)⁻¹ * defInt P_2ax (q (-2⁻¹) * 0 + u4)
      (q (-2⁻¹) * x + (q 2⁻¹ * h + q 4⁻¹ * x)) = _
    rw [hq2ni, mul_zero, zero_add, hP2ax_int, e2b, hu1x, hu4x]; ring
  have hI_β3x : defInt ((β3 - Polynomial.C x) ^ (2 * a)) 0 xhalf = 2 * (Fv u3 - Fv u5) := by
    rw [show (β3 - Polynomial.C x) ^ (2 * a) = P_2ax.comp β3 by
      simp [P_2ax, Polynomial.pow_comp, Polynomial.sub_comp],
      defInt_comp_qscale P_2ax 2⁻¹ (by norm_num)]
    change q (2⁻¹)⁻¹ * defInt P_2ax (q 2⁻¹ * 0 + u1) (q 2⁻¹ * xhalf + (q 2⁻¹ * h - q 4⁻¹ * x)) = _
    rw [hq2i, mul_zero, zero_add, hP2ax_int, e3b, hu1x]
  rw [hK1_h, hK1_0, hK2_x, hK2_0, hK3_h, hK3_0, hImix, hI_h1, hI_h2, hI_h3, hI_β1, hI_β2,
    hI_β2x, hI_β3x, hP2a_int, hP2a_int, hP2ax_int, hP2ax_int]
  have hmix1 := defInt_split P_mix 0 u1 u4
  have hmix2 := defInt_split P_mix 0 x u4
  have hr1 : q (3 / 4) * q (2 / 3) = q 2⁻¹ := by rw [← map_mul]; exact algMap_rat_eq (by norm_num)
  have hr2 : q 4⁻¹ * 2 = q 2⁻¹ := by
    rw [← map_ofNat q 2, ← map_mul]; exact algMap_rat_eq (by norm_num)
  have hr3 : q 2⁻¹ * 2 = 1 := by
    rw [← map_ofNat q 2, ← map_mul, show (2⁻¹ * 2 : ℚ) = 1 by norm_num, map_one]
  have hr5 : q 2⁻¹ + q 2⁻¹ = 1 := by
    rw [← map_add, show (2⁻¹ + 2⁻¹ : ℚ) = 1 by norm_num, map_one]
  rw [hu4x, show u0 - x = u3 from rfl, sub_self]
  linear_combination
    (Fv u0 - Fv u2 + (Fv u1 - Fv u3)) * hr1
      + (Fv u4 - Fv u1 + (Fv u2 - Fv u5) - (Fv u4 - Fv u0) - (Fv u3 - Fv u5)) * hr2
      + defInt P_mix u1 u4 * hr3
      + (Fv u0 - Fv u3) * hr5
      + hmix1 - hmix2

private theorem three_branch_Q_val {A : Type*} [CommRing A] [Algebra ℚ A]
    {a : ℕ} (ha : 1 ≤ a) (F : Polynomial A) (h x : A) :
    let xhalf : A := algebraMap ℚ A 2⁻¹ * x
    let G1 : Polynomial (Polynomial A) :=
      (F.map Polynomial.C).comp (Polynomial.X + Polynomial.C branchD1) + branchE1 a
    let G2 : Polynomial (Polynomial A) :=
      (F.map Polynomial.C).comp (Polynomial.X + Polynomial.C (branchD2 x)) + branchE2 a x
    let G3 : Polynomial (Polynomial A) :=
      (F.map Polynomial.C).comp (Polynomial.X + Polynomial.C branchD1) + branchE3 a x
    (-defInt (Q_val a G1 (branchH1 h)) 0 xhalf) + defInt (Q_val a G2 (branchH2 h x)) 0 x -
      defInt (Q_val a G3 (branchH3 h x)) 0 xhalf =
      defInt (Polynomial.X ^ a * (Polynomial.X - Polynomial.C x) ^ a) 0 x := by
  intro xhalf G1 G2 G3
  rw [Q_val_add, Q_val_add, Q_val_add]
  simp only [defInt_add]
  have hquad := three_branch_quad_cancel F h x
  have hlin := three_branch_lin_cancel ha F h x
  have hconst := three_branch_const_eval ha h x
  have hq : ∀ u : Polynomial A,
      algebraMap ℚ (Polynomial A) 2⁻¹ * u = Polynomial.C (algebraMap ℚ A 2⁻¹) * u :=
    fun _ => rfl
  have hev : ∀ (δ β hb : Polynomial A), β - δ = Polynomial.C (algebraMap ℚ A 2⁻¹) * hb →
      ((F.map Polynomial.C).comp (Polynomial.X + Polynomial.C δ)).eval
        (algebraMap ℚ (Polynomial A) 2⁻¹ * hb) = F.comp β := by
    intro δ β hb hsub
    rw [hq, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      eval_map_C, ← hsub, sub_add_cancel]
  have hev1 := hev _ _ _ (branch_lin_identities h x).1
  have hev2 := hev _ _ _ (branch_lin_identities h x).2.1
  have hev3 := hev _ _ _ (branch_lin_identities h x).2.2.1
  dsimp only at hlin
  rw [hev1, hev2, hev3] at hlin ⊢
  linear_combination hquad + hlin + hconst

/-! ### `Q_centered`, `H_sol`, and `K_op_H_sol` -/

variable (K : Type*) [Field K] [CharZero K]

/-- The unnormalized transgression density `Q` in `y`-coordinates. -/
noncomputable def Q_y (a : ℕ) (ha : 1 ≤ a) : MvPolynomial (Fin a) K :=
  Q_val a (monicStatePoly K a + Polynomial.X ^ a)
    (-((a : K)⁻¹) • MvPolynomial.X ⟨0, by omega⟩)

/-- The unnormalized transgression density `Q` in centered coordinates `(h, c_2, …, c_a)`. -/
noncomputable def Q_centered (a : ℕ) (ha : 1 ≤ a) : MvPolynomial (Fin a) K :=
  centeredEquiv K a ha (Q_y K a ha)

theorem Q_centered_eq_Q_val (a : ℕ) (ha : 1 ≤ a) :
    Q_centered K a ha =
      Q_val a (centeredToMonicPoly K a ha + Polynomial.X ^ a)
        (MvPolynomial.X ⟨0, by omega⟩) := by
  let φ : MvPolynomial (Fin a) K →ₐ[ℚ] MvPolynomial (Fin a) K :=
    (centeredEquiv K a ha).toAlgHom.restrictScalars ℚ
  have hφ : ∀ g, centeredEquiv K a ha g = φ g := fun _ => rfl
  rw [Q_centered, hφ, Q_y, map_Q_val]
  have hmap : (monicStatePoly K a + Polynomial.X ^ a).map φ.toRingHom =
      centeredToMonicPoly K a ha + Polynomial.X ^ a := by
    rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X]
    congr 1
    apply Polynomial.map_injective (centeredEquiv K a ha).symm.toRingHom
      (centeredEquiv K a ha).symm.injective
    rw [Polynomial.map_map]
    have hid : (centeredEquiv K a ha).symm.toRingHom.comp φ.toRingHom = RingHom.id _ :=
      RingHom.ext fun g => by
        change (centeredEquiv K a ha).symm (φ g) = g
        rw [← hφ, AlgEquiv.symm_apply_apply]
    have hsymR : (centeredEquiv K a ha).symm.toRingHom = (centeredToYHom K a ha).toRingHom :=
      RingHom.ext fun g => centeredEquiv_symm_apply K a ha g
    rw [hid, Polynomial.map_id, hsymR, centeredToMonicPoly_def, Polynomial.map_comp,
      map_centeredStatePoly_centeredToY, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    have hx0 : (centeredToYHom K a ha).toRingHom (MvPolynomial.X ⟨0, by omega⟩) =
        -((a : K)⁻¹) • MvPolynomial.X ⟨0, by omega⟩ := by
      rw [← hsymR]; exact centeredEquiv_symm_X_zero K a ha
    rw [hx0, Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp,
      Polynomial.C_comp, sub_add_cancel, Polynomial.comp_X]
  have hh : φ (-((a : K)⁻¹) • MvPolynomial.X ⟨0, by omega⟩) =
      MvPolynomial.X ⟨0, by omega⟩ := by
    rw [← hφ, ← centeredEquiv_symm_X_zero K a ha, AlgEquiv.apply_symm_apply]
  exact congrArg₂ (Q_val a) hmap hh

theorem evalAtMonicCentered_Q_centered {R : Type*} [CommRing R] [Algebra K R] [Algebra ℚ R]
    [IsScalarTower ℚ K R] {a : ℕ} (ha : 1 ≤ a) {P : Polynomial R} (hP : IsMonicDeg a P) :
    evalAtMonicCentered K ha (Q_centered K a ha) P =
      Q_val a (P + Polynomial.X ^ a) (-(algebraMap K R (a : K)⁻¹) * P.coeff (a - 1)) := by
  obtain ⟨hPa, hPgt⟩ := isMonicDeg_iff.mp hP
  rw [evalAtMonicCentered_def, Q_centered, AlgEquiv.symm_apply_apply, evalAtMonic_def]
  let evK : MvPolynomial (Fin a) K →ₐ[K] R :=
    MvPolynomial.aeval (R := K) (fun j : Fin a => P.coeff (a - 1 - j.1))
  let ev : MvPolynomial (Fin a) K →ₐ[ℚ] R := evK.restrictScalars ℚ
  have hev : ∀ g, evK g = ev g := fun _ => rfl
  rw [show MvPolynomial.aeval (R := K) (fun j : Fin a => P.coeff (a - 1 - j.1)) (Q_y K a ha) =
    ev (Q_y K a ha) from hev _, Q_y, map_Q_val]
  have hmap : (monicStatePoly K a + Polynomial.X ^ a).map ev.toRingHom =
      P + Polynomial.X ^ a := by
    rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X]
    congr 1
    refine poly_ext fun k => ?_
    rw [Polynomial.coeff_map]
    by_cases hlt : k < a
    · rw [coeff_monicStatePoly_of_lt K a k hlt]
      rw [show ev.toRingHom (MvPolynomial.X ⟨a - 1 - k, by omega⟩) =
        evK (MvPolynomial.X ⟨a - 1 - k, by omega⟩) from (hev _).symm]
      simp only [evK, MvPolynomial.aeval_X]; congr 1; omega
    · by_cases heq : k = a
      · subst heq; rw [coeff_monicStatePoly_self, map_one, hPa]
      · rw [coeff_monicStatePoly_of_gt K a k (by omega), map_zero, hPgt k (by omega)]
  have hh : ev (-((a : K)⁻¹) • MvPolynomial.X ⟨0, by omega⟩) =
      -(algebraMap K R (a : K)⁻¹) * P.coeff (a - 1) := by
    rw [← hev, neg_smul, map_neg, map_smul, Algebra.smul_def, neg_mul]
    simp only [evK, MvPolynomial.aeval_X, Nat.sub_zero]
  exact congrArg₂ (Q_val a) hmap hh

private theorem coeff_X_add_C_pow_self' {R : Type*} [CommRing R] (c : R) (k : ℕ) :
    ((Polynomial.X + Polynomial.C c) ^ k).coeff k = 1 := by
  rw [add_pow, poly_coeff_sum, Finset.sum_eq_single k]
  · simp [Polynomial.coeff_X_pow]
  · intro m _ hm
    rw [← Polynomial.C_pow, ← map_natCast Polynomial.C,
      show Polynomial.X ^ m * Polynomial.C (c ^ (k - m)) * Polynomial.C (k.choose m : R) =
        Polynomial.C (c ^ (k - m) * (k.choose m : R)) * Polynomial.X ^ m by
          simp only [map_mul]; ring,
      Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm hm)]
  · intro h; exfalso; exact h (Finset.mem_range.mpr (Nat.lt_succ_self k))

private theorem coeff_X_add_C_pow_of_gt' {R : Type*} [CommRing R] (c : R) {k m : ℕ} (h : k < m) :
    ((Polynomial.X + Polynomial.C c) ^ k).coeff m = 0 := by
  rw [add_pow, poly_coeff_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [← Polynomial.C_pow, ← map_natCast Polynomial.C,
    show Polynomial.X ^ j * Polynomial.C (c ^ (k - j)) * Polynomial.C (k.choose j : R) =
      Polynomial.C (c ^ (k - j) * (k.choose j : R)) * Polynomial.X ^ j by
        simp only [map_mul]; ring,
    Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega : m ≠ j)]

private theorem coeff_comp_X_add_C_pred {R : Type*} [CommRing R] {a : ℕ} (ha : 1 ≤ a)
    {P : Polynomial R} (hP : IsMonicDeg a P) (c : R) :
    (P.comp (Polynomial.X + Polynomial.C c)).coeff (a - 1) =
      P.coeff (a - 1) + (a : R) * c := by
  obtain ⟨hPa, hPgt⟩ := isMonicDeg_iff.mp hP
  have hsum : P = Polynomial.X ^ a + ∑ k ∈ Finset.range a,
      Polynomial.C (P.coeff k) * Polynomial.X ^ k := by
    refine poly_ext fun k => ?_
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, poly_coeff_sum]
    by_cases hlt : k < a
    · rw [ite_eq_right (by omega : k ≠ a), zero_add, Finset.sum_eq_single k]
      · simp
      · intro m _ hm; rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm hm)]
      · intro hk; exfalso; exact hk (Finset.mem_range.mpr hlt)
    · have h0 : ∑ m ∈ Finset.range a,
          (Polynomial.C (P.coeff m) * Polynomial.X ^ m).coeff k = 0 := by
        refine Finset.sum_eq_zero fun m hm => ?_
        rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by rw [Finset.mem_range] at hm; omega)]
      rw [h0, add_zero]
      by_cases heq : k = a
      · subst heq; rw [ite_eq_left rfl, hPa]
      · rw [ite_eq_right heq, hPgt k (by omega)]
  conv_lhs => rw [hsum]
  rw [Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.sum_comp,
    Polynomial.coeff_add, poly_coeff_sum]
  have hXa : ((Polynomial.X + Polynomial.C c) ^ a).coeff (a - 1) = (a : R) * c := by
    rw [add_pow, poly_coeff_sum, Finset.sum_eq_single (a - 1)]
    · have h1 : a - (a - 1) = 1 := by omega
      have hch : a.choose (a - 1) = a := by
        rw [← Nat.choose_symm (by omega : a - 1 ≤ a), h1, Nat.choose_one_right]
      rw [h1, hch, pow_one, ← map_natCast Polynomial.C,
        show Polynomial.X ^ (a - 1) * Polynomial.C c * Polynomial.C (a : R) =
          Polynomial.C ((a : R) * c) * Polynomial.X ^ (a - 1) by simp only [map_mul]; ring,
        Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
    · intro m _ hm
      rw [← Polynomial.C_pow, ← map_natCast Polynomial.C,
        show Polynomial.X ^ m * Polynomial.C (c ^ (a - m)) * Polynomial.C (a.choose m : R) =
          Polynomial.C (c ^ (a - m) * (a.choose m : R)) * Polynomial.X ^ m by
            simp only [map_mul]; ring,
        Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm hm)]
    · intro h; exfalso; exact h (Finset.mem_range.mpr (by omega))
  have hrest : ∑ k ∈ Finset.range a,
      ((Polynomial.C (P.coeff k) * Polynomial.X ^ k).comp
        (Polynomial.X + Polynomial.C c)).coeff (a - 1) = P.coeff (a - 1) := by
    rw [Finset.sum_eq_single (a - 1)]
    · rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
        Polynomial.coeff_C_mul, coeff_X_add_C_pow_self', mul_one]
    · intro m hm hne
      rw [Finset.mem_range] at hm
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
        Polynomial.coeff_C_mul, coeff_X_add_C_pow_of_gt' c (by omega), mul_zero]
    · intro h; exfalso; exact h (Finset.mem_range.mpr (by omega))
  rw [hXa, hrest, add_comm]

private theorem coeff_shiftAhalf_pred {R : Type*} [CommRing R] [Algebra K R] {a : ℕ} (ha : 1 ≤ a)
    {P : Polynomial R} (hP : IsMonicDeg a P) (x : R) :
    (shiftAhalf K a x P).coeff (a - 1) =
      P.coeff (a - 1) + algebraMap K R (3 / 2 : K) * (a : R) * x := by
  rw [shiftAhalf_def, Polynomial.coeff_add, coeff_comp_X_add_C_pred ha hP x,
    Polynomial.coeff_C_mul, Polynomial.coeff_sub,
    Polynomial.coeff_X_pow, ite_eq_right (by omega : a - 1 ≠ a), sub_zero]
  have hXa : ((Polynomial.X + Polynomial.C x) ^ a).coeff (a - 1) = (a : R) * x := by
    have h := coeff_comp_X_add_C_pred ha (isMonicDeg_X_pow (R := R) a) x
    simpa [Polynomial.coeff_X_pow, show a - 1 ≠ a by omega] using h
  rw [hXa]
  have h32 : (1 : R) + algebraMap K R (2 : K)⁻¹ = algebraMap K R (3 / 2 : K) := by
    rw [show (1 : R) = algebraMap K R 1 by rw [map_one], ← map_add]
    congr 1; ring
  linear_combination (a : R) * x * h32

/-- Evaluation of `K_op` on `Q_centered`:
`K_op (Q_centered) = (-1)^a (a!)^2 / (2a+1)! · x^{2a+1}`. -/
theorem K_op_Q_centered {a : ℕ} (ha : 1 ≤ a) :
    K_op K ha (Q_centered K a ha) =
      algebraMap ℚ (MvPolynomial (Fin a) K[X])
        ((-1 : ℚ) ^ a * ((a.factorial * a.factorial : ℕ) : ℚ) /
          (((2 * a + 1).factorial : ℕ) : ℚ)) *
      (MvPolynomial.C Polynomial.X) ^ (2 * a + 1) := by
  let A := MvPolynomial (Fin a) K[X]
  let q : ℚ →+* A := algebraMap ℚ A
  let x : A := MvPolynomial.C Polynomial.X
  let h : A := MvPolynomial.X ⟨0, by omega⟩
  let xhalf : A := ((2 : K)⁻¹) • x
  let P0 : Polynomial A := (centeredToMonicPoly K a ha).map (MvPolynomial.map Polynomial.C)
  let F : Polynomial A := P0 + Polynomial.X ^ a
  have hP0 : IsMonicDeg a P0 := isMonicDeg_map _ (isMonicDeg_centeredToMonicPoly K a ha)
  have hP1 : IsMonicDeg a (stateP1 K a x P0) := by
    rw [stateP1_def]; exact isMonicDeg_shiftAhalf K hP0 x
  have hP2 : IsMonicDeg a (stateP2 K a x P0) := by
    rw [stateP2_def]; exact isMonicDeg_shiftB hP1 x
  have hb1 : IsMonicDeg a (branchState1 K a P0) := by
    rw [branchState1_def]; exact isMonicDeg_shiftAhalf K (isMonicDeg_map _ hP0) _
  have hb2 : IsMonicDeg a (branchState2 K a x P0) := by
    rw [branchState2_def]; exact isMonicDeg_shiftB (isMonicDeg_map _ hP1) _
  have hb3 : IsMonicDeg a (branchState3 K a x P0) := by
    rw [branchState3_def]; exact isMonicDeg_shiftAhalf K (isMonicDeg_map _ hP2) _
  have hP0_pred : P0.coeff (a - 1) = -((a : A) * h) := by
    simp only [P0, Polynomial.coeff_map, coeff_centeredToMonicPoly_pred K a ha, map_neg,
      Algebra.smul_def, map_mul, map_natCast, h]
    rw [MvPolynomial.map_X]
  have ha_cancel : algebraMap K (Polynomial A) (a : K)⁻¹ * (a : Polynomial A) = 1 := by
    rw [show (a : Polynomial A) = algebraMap K (Polynomial A) (a : K) by simp, ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), map_one]
  have h2KA : algebraMap K A (2 : K)⁻¹ = q 2⁻¹ := by
    rw [show (2 : K)⁻¹ = algebraMap ℚ K 2⁻¹ by simp, ← IsScalarTower.algebraMap_apply ℚ K A]
  have h32KA : algebraMap K A (3 / 2 : K) = q (3 / 2) := by
    rw [show (3 / 2 : K) = algebraMap ℚ K (3 / 2) by simp, ← IsScalarTower.algebraMap_apply ℚ K A]
  have h2K : algebraMap K (Polynomial A) (2 : K)⁻¹ = Polynomial.C (q 2⁻¹) := by
    rw [← h2KA]; rfl
  have h32K : algebraMap K (Polynomial A) (3 / 2 : K) = Polynomial.C (q (3 / 2)) := by
    rw [← h32KA]; rfl
  let t : Polynomial A := Polynomial.X
  let h1 : Polynomial A := Polynomial.C h - Polynomial.C (q 3) * t
  let h2 : Polynomial A := Polynomial.C (h - q (3 / 2) * x) + t
  let h3 : Polynomial A := Polynomial.C (h - q 2⁻¹ * x) - Polynomial.C (q 3) * t
  let δ1 : Polynomial A := Polynomial.C (q 2) * t
  let δ2 : Polynomial A := Polynomial.C x - t
  let δ3 : Polynomial A := Polynomial.C (q 2) * t
  let E1 : Polynomial (Polynomial A) :=
    Polynomial.C (Polynomial.C (q 2⁻¹)) * (Polynomial.X ^ a - (Polynomial.X + Polynomial.C δ1) ^ a)
  let E2 : Polynomial (Polynomial A) :=
    Polynomial.X ^ a - Polynomial.C (Polynomial.C (q 2⁻¹)) *
      ((Polynomial.X + Polynomial.C δ2) ^ a + (Polynomial.X - Polynomial.C t) ^ a)
  let E3 : Polynomial (Polynomial A) :=
    Polynomial.C (Polynomial.C (q 2⁻¹)) *
      (Polynomial.X ^ a - (Polynomial.X + Polynomial.C (δ3 - Polynomial.C x)) ^ a)
  have h2t : (2 • t : Polynomial A) = δ1 := by
    simp only [δ1, two_nsmul, map_ofNat q 2, map_ofNat Polynomial.C 2]; ring
  have h2_sum : (2 : Polynomial (Polynomial A)) * Polynomial.C (Polynomial.C (q 2⁻¹)) = 1 := by
    rw [← map_ofNat Polynomial.C 2, ← map_ofNat Polynomial.C 2, ← map_ofNat q 2,
      ← map_mul, ← map_mul, ← map_mul, show (2 * 2⁻¹ : ℚ) = 1 by norm_num,
      map_one, map_one, map_one]
  have hG1 : branchState1 K a P0 + Polynomial.X ^ a =
      (F.map Polynomial.C).comp (Polynomial.X + Polynomial.C δ1) + E1 := by
    rw [branchState1_def, shiftAhalf_def, h2t, h2K]
    simp only [F, E1, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp]
    linear_combination ((Polynomial.X + Polynomial.C δ1) ^ a - Polynomial.X ^ a) * h2_sum
  have hG2 : branchState2 K a x P0 + Polynomial.X ^ a =
      (F.map Polynomial.C).comp (Polynomial.X + Polynomial.C δ2) + E2 := by
    rw [branchState2_def, stateP1_def, shiftB_def, shiftAhalf_def]
    simp only [F, E2, δ2, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_comp,
      Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.sub_comp,
      Polynomial.pow_comp, Polynomial.X_comp, Polynomial.comp_assoc, Polynomial.C_sub, h2KA]
    rw [show (Polynomial.X - Polynomial.C t) + Polynomial.C (Polynomial.C x) =
      Polynomial.X + (Polynomial.C (Polynomial.C x) - Polynomial.C t) by ring]
    linear_combination
      ((Polynomial.X + (Polynomial.C (Polynomial.C x) - Polynomial.C t)) ^ a) * h2_sum
  have hG3 : branchState3 K a x P0 + Polynomial.X ^ a =
      (F.map Polynomial.C).comp (Polynomial.X + Polynomial.C δ3) + E3 := by
    rw [branchState3_def, stateP2_def, stateP1_def, shiftAhalf_def, shiftB_def, shiftAhalf_def,
      h2t, h2K]
    simp only [F, E3, δ3, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_comp,
      Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.sub_comp,
      Polynomial.pow_comp, Polynomial.X_comp, Polynomial.comp_assoc, Polynomial.C_sub, h2KA]
    rw [show (Polynomial.X + Polynomial.C δ1 - Polynomial.C (Polynomial.C x)) +
        Polynomial.C (Polynomial.C x) = Polynomial.X + Polynomial.C δ1 by ring,
      show Polynomial.X + Polynomial.C δ1 - Polynomial.C (Polynomial.C x) =
        Polynomial.X + (Polynomial.C δ1 - Polynomial.C (Polynomial.C x)) by ring]
    linear_combination ((Polynomial.X + Polynomial.C δ1) ^ a - Polynomial.X ^ a) * h2_sum
  have h3p : Polynomial.C (q (3 / 2)) * Polynomial.C (q 2) = Polynomial.C (q 3) := by
    rw [← map_mul, ← map_mul]; congr 2; norm_num
  have hh1 : -(algebraMap K (Polynomial A) (a : K)⁻¹) *
      (branchState1 K a P0).coeff (a - 1) = h1 := by
    rw [branchState1_def, coeff_shiftAhalf_pred K ha (isMonicDeg_map _ hP0),
      Polynomial.coeff_map, hP0_pred, h2t, h32K]
    simp only [h1, δ1, map_neg, map_mul, map_natCast]
    linear_combination
      (Polynomial.C h - Polynomial.C (q 3) * t) * ha_cancel
        - (algebraMap K (Polynomial A) (a : K)⁻¹ * (a : Polynomial A) * t) * h3p
  have hh2 : -(algebraMap K (Polynomial A) (a : K)⁻¹) *
      (branchState2 K a x P0).coeff (a - 1) = h2 := by
    rw [branchState2_def, shiftB_def,
      show Polynomial.X - Polynomial.C t = Polynomial.X + Polynomial.C (-t) by
        rw [map_neg, sub_eq_add_neg],
      coeff_comp_X_add_C_pred ha (isMonicDeg_map _ hP1), Polynomial.coeff_map,
      stateP1_def, coeff_shiftAhalf_pred K ha hP0, hP0_pred, h32KA]
    simp only [h2, map_add, map_neg, map_mul, map_sub, map_natCast]
    linear_combination
      (Polynomial.C h - Polynomial.C (q (3 / 2)) * Polynomial.C x + t) * ha_cancel
  have hh3 : -(algebraMap K (Polynomial A) (a : K)⁻¹) *
      (branchState3 K a x P0).coeff (a - 1) = h3 := by
    rw [branchState3_def, coeff_shiftAhalf_pred K ha (isMonicDeg_map _ hP2),
      Polynomial.coeff_map, stateP2_def, shiftB_def,
      show Polynomial.X - Polynomial.C x = Polynomial.X + Polynomial.C (-x) by
        rw [map_neg, sub_eq_add_neg],
      coeff_comp_X_add_C_pred ha hP1, stateP1_def, coeff_shiftAhalf_pred K ha hP0,
      hP0_pred, h2t, h32K, h32KA]
    simp only [h3, δ1, map_add, map_neg, map_mul, map_sub, map_natCast]
    have hsubp : Polynomial.C (q (3 / 2)) - 1 = Polynomial.C (q 2⁻¹) := by
      rw [show (1 : Polynomial A) = Polynomial.C (q 1) by rw [map_one, map_one], ← map_sub,
        ← map_sub]
      congr 2; norm_num
    linear_combination
      (Polynomial.C h - Polynomial.C (q 2⁻¹) * Polynomial.C x -
          Polynomial.C (q 3) * t) * ha_cancel
        - (algebraMap K (Polynomial A) (a : K)⁻¹ * (a : Polynomial A) * t) * h3p
        - (algebraMap K (Polynomial A) (a : K)⁻¹ * (a : Polynomial A) * Polynomial.C x) * hsubp
  rw [K_op_def]
  change (-defInt (evalAtMonicCentered K ha (Q_centered K a ha) (branchState1 K a P0)) 0 xhalf) +
      defInt (evalAtMonicCentered K ha (Q_centered K a ha) (branchState2 K a x P0)) 0 x -
      defInt (evalAtMonicCentered K ha (Q_centered K a ha) (branchState3 K a x P0)) 0 xhalf = _
  rw [evalAtMonicCentered_Q_centered K ha hb1, evalAtMonicCentered_Q_centered K ha hb2,
    evalAtMonicCentered_Q_centered K ha hb3, hG1, hG2, hG3, hh1, hh2, hh3]
  have hxh : xhalf = q 2⁻¹ * x := by
    simp only [xhalf, Algebra.smul_def, h2KA]
  rw [hxh, three_branch_Q_val ha F h x, defInt_pow_mul_sub_pow, two_mul]

/-- The integer rescaling factor `γ_a = (-1)^a (2a + 1) C(2a, a)` of Lemma 4.3. -/
def gamma_a (a : ℕ) : ℤ :=
  (-1 : ℤ) ^ a * (((2 * a + 1) * (2 * a).choose a : ℕ) : ℤ)

/-- The normalized transgression density `H_a = γ_a · Q_a` in centered coordinates. -/
noncomputable def H_sol (a : ℕ) (ha : 1 ≤ a) : MvPolynomial (Fin a) K :=
  (gamma_a a : K) • Q_centered K a ha

theorem H_sol_def (a : ℕ) (ha : 1 ≤ a) :
    H_sol K a ha = (gamma_a a : K) • Q_centered K a ha := by rfl

theorem K_op_H_sol {a : ℕ} (ha : 1 ≤ a) :
    K_op K ha (H_sol K a ha) = (MvPolynomial.C Polynomial.X) ^ (2 * a + 1) := by
  have hlin : K_op K ha (H_sol K a ha) =
      (gamma_a a : K) • K_op K ha (Q_centered K a ha) := by
    rw [K_op_def, K_op_def, H_sol]
    dsimp only
    have hsm : ∀ (P : Polynomial (Polynomial (MvPolynomial (Fin a) K[X]))),
        evalAtMonicCentered K ha ((gamma_a a : K) • Q_centered K a ha) P =
          Polynomial.C (algebraMap K (MvPolynomial (Fin a) K[X]) (gamma_a a : K)) *
            evalAtMonicCentered K ha (Q_centered K a ha) P := by
      intro P
      rw [evalAtMonicCentered_def, evalAtMonicCentered_def, map_smul, evalAtMonic_def,
        evalAtMonic_def, map_smul, Algebra.smul_def]; rfl
    rw [hsm, hsm, hsm, defInt_C_mul, defInt_C_mul, defInt_C_mul]
    simp only [Algebra.smul_def]
    ring
  rw [hlin, K_op_Q_centered K ha, Algebra.smul_def, ← mul_assoc]
  have h1 : algebraMap K (MvPolynomial (Fin a) K[X]) (gamma_a a : K) *
      algebraMap ℚ (MvPolynomial (Fin a) K[X])
        ((-1 : ℚ) ^ a * ((a.factorial * a.factorial : ℕ) : ℚ) /
          (((2 * a + 1).factorial : ℕ) : ℚ)) = 1 := by
    rw [show algebraMap K (MvPolynomial (Fin a) K[X]) (gamma_a a : K) =
        algebraMap ℚ (MvPolynomial (Fin a) K[X]) (gamma_a a : ℚ) by
          rw [show (gamma_a a : K) = algebraMap ℚ K (gamma_a a : ℚ) by simp,
            ← IsScalarTower.algebraMap_apply ℚ K (MvPolynomial (Fin a) K[X])],
      ← map_mul]
    have hq : (gamma_a a : ℚ) * ((-1 : ℚ) ^ a * ((a.factorial * a.factorial : ℕ) : ℚ) /
        (((2 * a + 1).factorial : ℕ) : ℚ)) = 1 := by
      have hfac : (2 * a + 1) * (2 * a).choose a * (a.factorial * a.factorial) =
          (2 * a + 1).factorial := by
        rw [Nat.factorial_succ, mul_assoc]
        congr 1
        have hch := Nat.choose_mul_factorial_mul_factorial (by omega : a ≤ 2 * a)
        rw [show 2 * a - a = a by omega] at hch
        linarith [hch]
      have hne : (((2 * a + 1).factorial : ℕ) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hsign : (-1 : ℚ) ^ a * (-1 : ℚ) ^ a = 1 := by rw [← mul_pow]; norm_num
      simp only [gamma_a]; push_cast
      rw [show (-1 : ℚ) ^ a * ((2 * (a : ℚ) + 1) * ((2 * a).choose a : ℚ)) *
          ((-1 : ℚ) ^ a * ((a.factorial : ℚ) * (a.factorial : ℚ)) /
            ((2 * a + 1).factorial : ℚ)) =
          ((-1 : ℚ) ^ a * (-1 : ℚ) ^ a) *
            ((((2 * a + 1) * (2 * a).choose a * (a.factorial * a.factorial) : ℕ) : ℚ) /
              ((2 * a + 1).factorial : ℚ)) by push_cast; ring,
        hsign, hfac, one_mul, div_self hne]
    rw [hq, map_one]
  rw [h1, one_mul]

end TransgressionKernel

end Papers.arxiv_2609_18692
