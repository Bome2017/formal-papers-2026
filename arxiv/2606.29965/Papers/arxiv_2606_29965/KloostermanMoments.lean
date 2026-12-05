module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tao Zhang, "A Delsarte Linear Programming
   Approach to the Erdős--Falconer Distance Problem over Finite Fields", arXiv:2606.29965,
   https://arxiv.org/abs/2606.29965v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Papers.arxiv_2606_29965.Defs

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic

/-!
# Kloosterman Matrix Identities and Cubic Moment Estimates

This module formalizes the algebraic identities and cubic moment bounds for Kloosterman sums and
the Kloosterman operator $K\mu$ over finite fields from Section 2 of *A Delsarte Linear Programming
Approach to the Erdős--Falconer Distance Problem over Finite Fields* (`arXiv:2606.29965v1`), proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_29965.kloostermanMatrix_mulVec_ones`,
  `Papers.arxiv_2606_29965.kloostermanMatrix_sq`,
  `Papers.arxiv_2606_29965.kloostermanTransform_ones`,
  `Papers.arxiv_2606_29965.kloostermanTransform_kloostermanTransform`: Lemma 2.2
  ($K\mathbf{1} = \mathbf{1}$ and $K^2 = q^2 I - (q + 1) J$) in matrix and operator forms.
* `Papers.arxiv_2606_29965.abs_sum_kloostermanSumVal_mul_three_le`: Lemma 2.3, bounding the
  twisted cubic Kloosterman moment $|\sum_{s \in F^\times} K(st_1) K(st_2) K(st_3)| \le (q + 1)^2$.
* `Papers.arxiv_2606_29965.sum_kloostermanTransform`,
  `Papers.arxiv_2606_29965.sum_kloostermanTransform_sq`,
  `Papers.arxiv_2606_29965.abs_sum_kloostermanTransform_cube_le`,
  `Papers.arxiv_2606_29965.abs_finiteAvg_centered_kloostermanTransform_cube_le`: Lemma 2.4,
  establishing the first, second, third, and centered third moments of $F = K\mu$ for any
  probability vector $\mu \in \Delta(F^\times)$ (`Convexity.StdSimplex ℝ Fˣ`).

## Source correspondence

* `main.tex` (`arXiv:2606.29965v1`):
  - Lemma 2.2 (`\label{lem-1}`, lines 233–276): `kloostermanMatrix_mulVec_ones`,
    `kloostermanMatrix_sq`, `kloostermanTransform_ones`,
    `kloostermanTransform_kloostermanTransform`.
  - Lemma 2.3 (`\label{lem-2}`, lines 280–334): `abs_sum_kloostermanSumVal_mul_three_le`.
  - Lemma 2.4 (`\label{lem-3}`, lines 349–418): `sum_kloostermanTransform`,
    `sum_kloostermanTransform_sq`, `abs_sum_kloostermanTransform_cube_le`,
    `abs_finiteAvg_centered_kloostermanTransform_cube_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_29965

open scoped Matrix

/-! ### 1. Character orthogonality over `Fˣ` and Kloosterman operator linearity -/

section CharacterHelpers

private lemma sum_addChar_mul_eq_ite {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) (u : F) :
    ∑ x : F, χ (x * u) = if u = 0 then (Fintype.card F : ℂ) else 0 := by
  split_ifs with hu
  · simp [hu]
  · have heq := Fintype.sum_equiv (Equiv.mulRight₀ u hu)
      (fun x : F ↦ χ (x * u)) (fun y : F ↦ χ y) (fun _ ↦ rfl)
    rw [heq, AddChar.sum_eq_zero_of_ne_one hχ]

private lemma sum_units_addChar {F : Type*} [Field F] [Finite F] [Fintype Fˣ]
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) :
    ∑ x : Fˣ, χ (x : F) = -1 := by
  let _ := Fintype.ofFinite F
  have h := Fintype.sum_eq_zero_add_sum_units (fun x : F ↦ χ x)
  rw [AddChar.sum_eq_zero_of_ne_one hχ, χ.map_zero_eq_one] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma sum_units_addChar_mul {F : Type*} [Field F] [Fintype F] [Fintype Fˣ]
    [DecidableEq F] {χ : AddChar F ℂ} (hχ : χ ≠ 1) (u : F) :
    ∑ s : Fˣ, χ ((s : F) * u) = (if u = 0 then (Fintype.card F : ℂ) else 0) - 1 := by
  have h := Fintype.sum_eq_zero_add_sum_units (fun x : F ↦ χ (x * u))
  rw [sum_addChar_mul_eq_ite hχ u, zero_mul, χ.map_zero_eq_one] at h
  linear_combination -h

private lemma card_units_field {F : Type*} [Field F] [Fintype F] [Fintype Fˣ] :
    Fintype.card Fˣ = Fintype.card F - 1 := by
  have h := Fintype.sum_eq_zero_add_sum_units (fun _ : F ↦ (1 : ℕ))
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h
  omega

private lemma card_units_field_real {F : Type*} [Field F] [Fintype F] [Fintype Fˣ] :
    (Fintype.card Fˣ : ℝ) = (Fintype.card F : ℝ) - 1 := by
  have h1 : 1 ≤ Fintype.card F := Nat.one_le_of_lt Fintype.one_lt_card
  rw [card_units_field, Nat.cast_sub h1, Nat.cast_one]

private lemma prod_three_sums {ι R : Type*} [Fintype ι] [CommSemiring R] (f g h : ι → R) :
    (∑ x₁ : ι, f x₁) * (∑ x₂ : ι, g x₂) * (∑ x₃ : ι, h x₃) =
      ∑ x₁ : ι, ∑ x₂ : ι, ∑ x₃ : ι, f x₁ * g x₂ * h x₃ := by
  rw [Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x₂ _ ↦ Finset.mul_sum _ _ _

/-- Linearity of `kloostermanTransform` under addition. -/
theorem kloostermanTransform_add {F : Type*} [Field F] [Fintype F] [Fintype Fˣ]
    (χ : AddChar F ℂ) (μ ν : Fˣ → ℝ) :
    kloostermanTransform χ (μ + ν) = kloostermanTransform χ μ + kloostermanTransform χ ν := by
  ext s
  simp [kloostermanTransform_apply, mul_add, Finset.sum_add_distrib]

/-- Linearity of `kloostermanTransform` under subtraction. -/
theorem kloostermanTransform_sub {F : Type*} [Field F] [Fintype F] [Fintype Fˣ]
    (χ : AddChar F ℂ) (μ ν : Fˣ → ℝ) :
    kloostermanTransform χ (μ - ν) = kloostermanTransform χ μ - kloostermanTransform χ ν := by
  ext s
  simp [kloostermanTransform_apply, mul_sub, Finset.sum_sub_distrib]

/-- Homogeneity of `kloostermanTransform` under scalar multiplication. -/
theorem kloostermanTransform_smul {F : Type*} [Field F] [Fintype F] [Fintype Fˣ]
    (χ : AddChar F ℂ) (c : ℝ) (μ : Fˣ → ℝ) :
    kloostermanTransform χ (c • μ) = c • kloostermanTransform χ μ := by
  ext s
  simp only [kloostermanTransform_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  ring

end CharacterHelpers

/-! ### 2. Lemma 2.2: Kloosterman matrix row sums and square identity -/

section Lemma2_2

/-- **Lemma 2.2, part 1 (operator form)**: the all-one vector on $F^\times$ is
fixed by the Kloosterman operator, $K\mathbf{1} = \mathbf{1}$. -/
theorem kloostermanTransform_ones {F : Type*} [Field F] [Fintype F] [Fintype Fˣ]
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) :
    kloostermanTransform χ (fun _ : Fˣ ↦ (1 : ℝ)) = fun _ : Fˣ ↦ (1 : ℝ) := by
  ext s
  rw [kloostermanTransform_apply]
  simp only [mul_one]
  apply Complex.ofReal_injective
  push_cast
  simp only [ofReal_kloostermanSumVal]
  have heq := Fintype.sum_equiv (Equiv.mulLeft s)
    (fun t : Fˣ ↦ AddChar.kloostermanSum χ 1 ((s : F) * (t : F)))
    (fun u : Fˣ ↦ AddChar.kloostermanSum χ 1 (u : F))
    (fun _ ↦ rfl)
  rw [heq]
  exact AddChar.sum_unit_kloostermanSum_right hχ one_ne_zero

/-- **Lemma 2.2, part 1 (matrix form)**: $K\mathbf{1} = \mathbf{1}$ for the
Kloosterman matrix $K = (K(st))_{s, t \in F^\times}$. -/
theorem kloostermanMatrix_mulVec_ones {F : Type*} [Field F] [Fintype F] [Fintype Fˣ]
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) :
    kloostermanMatrix χ *ᵥ (fun _ : Fˣ ↦ (1 : ℝ)) = fun _ : Fˣ ↦ (1 : ℝ) := by
  rw [← kloostermanTransform_eq_mulVec, kloostermanTransform_ones hχ]

private lemma sum_kloostermanSumVal_mul {F : Type*} [Field F] [Fintype F] [Fintype Fˣ]
    [DecidableEq Fˣ] {χ : AddChar F ℂ} (hχ : χ ≠ 1) (s u : Fˣ) :
    ∑ t : Fˣ, kloostermanSumVal χ ((s : F) * (t : F)) *
        kloostermanSumVal χ ((t : F) * (u : F)) =
      (if s = u then (Fintype.card F : ℝ) ^ 2 else 0) - ((Fintype.card F : ℝ) + 1) := by
  classical
  apply Complex.ofReal_injective
  push_cast
  simp only [ofReal_kloostermanSumVal, AddChar.kloostermanSum_def, one_mul]
  simp_rw [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext x
    rw [Finset.sum_comm]
  have hinner (x y : Fˣ) :
      ∑ t : Fˣ, χ ((x : F) + (s : F) * (t : F) * ↑x⁻¹) *
          χ ((y : F) + (t : F) * (u : F) * ↑y⁻¹) =
        χ ((x : F) + (y : F)) *
          ((if (s : F) * ↑x⁻¹ + (u : F) * ↑y⁻¹ = 0 then (Fintype.card F : ℂ) else 0) - 1) := by
    have hterm (t : Fˣ) :
        χ ((x : F) + (s : F) * (t : F) * ↑x⁻¹) * χ ((y : F) + (t : F) * (u : F) * ↑y⁻¹) =
          χ ((x : F) + (y : F)) * χ ((t : F) * ((s : F) * ↑x⁻¹ + (u : F) * ↑y⁻¹)) := by
      rw [← χ.map_add_eq_mul, ← χ.map_add_eq_mul]
      congr 1
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [sum_units_addChar_mul hχ]
  simp_rw [hinner, mul_sub, mul_one, Finset.sum_sub_distrib]
  have hsecond : ∑ x : Fˣ, ∑ y : Fˣ, χ ((x : F) + (y : F)) = 1 := by
    simp_rw [χ.map_add_eq_mul, ← Finset.sum_mul_sum, sum_units_addChar hχ]
    ring
  have hfirst : ∑ x : Fˣ, ∑ y : Fˣ, χ ((x : F) + (y : F)) *
        (if (s : F) * ↑x⁻¹ + (u : F) * ↑y⁻¹ = 0 then (Fintype.card F : ℂ) else 0) =
      (Fintype.card F : ℂ) * ∑ x : Fˣ, χ ((x : F) * (1 - (u : F) * ↑s⁻¹)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    let y₀ : Fˣ := -(u * x * s⁻¹)
    rw [Finset.sum_eq_single y₀]
    · have hy₀_val : (y₀ : F) = -((u : F) * (x : F) * ↑s⁻¹) := by simp [y₀]
      have hcond : (s : F) * ↑x⁻¹ + (u : F) * ↑y₀⁻¹ = 0 := by
        simp only [y₀, Units.val_inv_eq_inv_val, Units.val_neg, Units.val_mul]
        field_simp [s.ne_zero, u.ne_zero, x.ne_zero]
        ring
      rw [ite_eq_left hcond, hy₀_val]
      have harg : (x : F) + -((u : F) * (x : F) * ↑s⁻¹) = (x : F) * (1 - (u : F) * ↑s⁻¹) := by
        ring
      rw [harg, mul_comm]
    · intro y _ hy
      have hcond : (s : F) * ↑x⁻¹ + (u : F) * ↑y⁻¹ ≠ 0 := by
        intro h0
        apply hy
        ext
        have hsy : (s : F) * (y : F) + (u : F) * (x : F) = 0 := by
          have hx1 : (↑x⁻¹ : F) * (x : F) = 1 := Units.inv_mul x
          have hy1 : (↑y⁻¹ : F) * (y : F) = 1 := Units.inv_mul y
          linear_combination (x : F) * (y : F) * h0 - (s : F) * (y : F) * hx1 -
            (u : F) * (x : F) * hy1
        have hs1 : (s : F) * (↑s⁻¹ : F) = 1 := Units.mul_inv s
        simp only [y₀, Units.val_neg, Units.val_mul]
        linear_combination (↑s⁻¹ : F) * hsy - (y : F) * hs1
      rw [ite_eq_right hcond, mul_zero]
    · intro hx
      exact False.elim (hx (Finset.mem_univ _))
  rw [hfirst, hsecond, sum_units_addChar_mul hχ]
  have hiff : (1 - (u : F) * ↑s⁻¹ = 0) ↔ s = u := by
    constructor
    · intro h0
      ext
      have hs1 : (↑s⁻¹ : F) * (s : F) = 1 := Units.inv_mul s
      linear_combination (s : F) * h0 + (u : F) * hs1
    · rintro rfl
      rw [Units.mul_inv s, sub_self]
  by_cases hsu : s = u
  · rw [ite_eq_left (hiff.mpr hsu), ite_eq_left hsu]
    push_cast
    ring
  · rw [ite_eq_right (mt hiff.mp hsu), ite_eq_right hsu]
    push_cast
    ring

/-- **Lemma 2.2, part 2 (matrix form)**: for the Kloosterman matrix $K$,
$K^2 = q^2 I - (q + 1) J$. -/
theorem kloostermanMatrix_sq {F : Type*} [Field F] [Fintype F] [Fintype Fˣ] [DecidableEq Fˣ]
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) :
    kloostermanMatrix χ ^ 2 =
      ((Fintype.card F : ℝ) ^ 2) • (1 : Matrix Fˣ Fˣ ℝ) -
        ((Fintype.card F : ℝ) + 1) • Matrix.of (fun (_ _ : Fˣ) ↦ (1 : ℝ)) := by
  ext s u
  rw [sq, Matrix.mul_apply]
  simp only [kloostermanMatrix_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.of_apply, smul_eq_mul, mul_one, mul_ite, mul_zero]
  exact sum_kloostermanSumVal_mul hχ s u

/-- Pointwise evaluation of $K(K\mu)$:
$(K(K\mu))(s) = q^2 \mu(s) - (q + 1) \sum_{t \in F^\times} \mu(t)$. -/
theorem kloostermanTransform_kloostermanTransform_apply {F : Type*} [Field F] [Fintype F]
    [Fintype Fˣ] {χ : AddChar F ℂ} (hχ : χ ≠ 1) (μ : Fˣ → ℝ) (s : Fˣ) :
    kloostermanTransform χ (kloostermanTransform χ μ) s =
      (Fintype.card F : ℝ) ^ 2 * μ s - ((Fintype.card F : ℝ) + 1) * ∑ t : Fˣ, μ t := by
  classical
  simp_rw [kloostermanTransform_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner (t : Fˣ) :
      ∑ u : Fˣ, kloostermanSumVal χ ((s : F) * (u : F)) *
          (kloostermanSumVal χ ((u : F) * (t : F)) * μ t) =
        ((if s = t then (Fintype.card F : ℝ) ^ 2 else 0) - ((Fintype.card F : ℝ) + 1)) *
          μ t := by
    simp_rw [← mul_assoc, ← Finset.sum_mul, sum_kloostermanSumVal_mul hχ s t]
  simp_rw [hinner, sub_mul, ite_mul, zero_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq Finset.univ s,
    ite_eq_left (Finset.mem_univ s), ← Finset.mul_sum]

/-- **Lemma 2.2, part 2 (operator form)**:
$K(K\mu) = q^2 \mu - ((q + 1) \sum_{t \in F^\times} \mu(t)) \mathbf{1}$, avoiding any
`[DecidableEq Fˣ]` hypothesis. -/
theorem kloostermanTransform_kloostermanTransform {F : Type*} [Field F] [Fintype F] [Fintype Fˣ]
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) (μ : Fˣ → ℝ) :
    kloostermanTransform χ (kloostermanTransform χ μ) =
      (Fintype.card F : ℝ) ^ 2 • μ -
        (((Fintype.card F : ℝ) + 1) * ∑ t : Fˣ, μ t) • (fun _ : Fˣ ↦ (1 : ℝ)) := by
  ext s
  rw [kloostermanTransform_kloostermanTransform_apply hχ μ s]
  simp

end Lemma2_2

/-! ### 3. Lemma 2.3: Twisted cubic Kloosterman sum bound -/

section Lemma2_3

private lemma card_admissible_roots_le_two {F : Type*} [Field F] [Fintype Fˣ]
    [DecidableEq F] [DecidableEq Fˣ] (t₁ t₂ t₃ : Fˣ) :
    ((Finset.univ.erase (-(t₁ * t₂⁻¹))).filter fun r : Fˣ ↦
      (r : F) + 1 - (t₃ : F) * (r : F) * ((t₁ : F) + (t₂ : F) * (r : F))⁻¹ = 0).card ≤ 2 := by
  let R₀ : Finset Fˣ := (Finset.univ.erase (-(t₁ * t₂⁻¹))).filter fun r : Fˣ ↦
    (r : F) + 1 - (t₃ : F) * (r : F) * ((t₁ : F) + (t₂ : F) * (r : F))⁻¹ = 0
  let P : Polynomial F :=
    Polynomial.C (t₂ : F) * Polynomial.X ^ 2 +
      Polynomial.C ((t₁ : F) + (t₂ : F) - (t₃ : F)) * Polynomial.X +
      Polynomial.C (t₁ : F)
  have hP_deg : P.natDegree ≤ 2 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    · simp
  have hP_ne : P ≠ 0 := by
    intro h0
    have hc2 : P.coeff 2 = (t₂ : F) := by
      simp [P, Polynomial.coeff_X_pow]
    rw [h0, Polynomial.coeff_zero] at hc2
    exact t₂.ne_zero hc2.symm
  let R_val : Finset F := R₀.map ⟨Units.val, Units.val_injective⟩
  have hsub : R_val ⊆ P.roots.toFinset := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨r, hr, rfl⟩
    simp only [R₀, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hr
    have hdenom : (t₁ : F) + (t₂ : F) * (r : F) ≠ 0 := by
      intro hd
      apply hr.1
      ext
      have ht2 : (t₂ : F) * (↑t₂⁻¹ : F) = 1 := t₂.mul_inv
      simp only [Units.val_neg, Units.val_mul]
      linear_combination (↑t₂⁻¹ : F) * hd - (r : F) * ht2
    have hroot : P.eval (r : F) = 0 := by
      have hd_inv : ((t₁ : F) + (t₂ : F) * (r : F))⁻¹ * ((t₁ : F) + (t₂ : F) * (r : F)) = 1 :=
        inv_mul_cancel₀ hdenom
      simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X]
      linear_combination ((t₁ : F) + (t₂ : F) * (r : F)) * hr.2 +
        (t₃ : F) * (r : F) * hd_inv
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr hroot)
  calc
    R₀.card = R_val.card := (Finset.card_map _).symm
    _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Multiset.card P.roots := Multiset.toFinset_card_le P.roots
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ 2 := hP_deg

/-- **Lemma 2.3**: for any $t_1, t_2, t_3 \in F^\times$,
$|\sum_{s \in F^\times} K(st_1) K(st_2) K(st_3)| \le (q + 1)^2$. -/
theorem abs_sum_kloostermanSumVal_mul_three_le {F : Type*} [Field F] [Fintype F] [Fintype Fˣ]
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) (t₁ t₂ t₃ : Fˣ) :
    |∑ s : Fˣ, kloostermanSumVal χ ((s : F) * (t₁ : F)) *
        kloostermanSumVal χ ((s : F) * (t₂ : F)) *
        kloostermanSumVal χ ((s : F) * (t₃ : F))| ≤ ((Fintype.card F : ℝ) + 1) ^ 2 := by
  classical
  let r_bad : Fˣ := -(t₁ * t₂⁻¹)
  let S_adm : Finset Fˣ := Finset.univ.erase r_bad
  let R₀ : Finset Fˣ := S_adm.filter fun r : Fˣ ↦
    (r : F) + 1 - (t₃ : F) * (r : F) * ((t₁ : F) + (t₂ : F) * (r : F))⁻¹ = 0
  let N : ℕ := R₀.card
  have hN_le : N ≤ 2 := card_admissible_roots_le_two t₁ t₂ t₃
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hS_card : S_adm.card = Fintype.card F - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ r_bad), Finset.card_univ, card_units_field]
    omega
  have heval_C : (∑ s : Fˣ, (kloostermanSumVal χ ((s : F) * (t₁ : F)) *
        kloostermanSumVal χ ((s : F) * (t₂ : F)) *
        kloostermanSumVal χ ((s : F) * (t₃ : F)) : ℂ)) =
      (Fintype.card F : ℂ) ^ 2 * ((N : ℂ) - 1) + 2 * (Fintype.card F : ℂ) + 1 := by
    simp only [ofReal_kloostermanSumVal, AddChar.kloostermanSum_def, one_mul]
    simp_rw [prod_three_sums]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext x₁
      rw [Finset.sum_comm]
      arg 2; ext x₂
      rw [Finset.sum_comm]
    have hinner (x₁ x₂ x₃ : Fˣ) :
        ∑ s : Fˣ, χ ((x₁ : F) + (s : F) * (t₁ : F) * ↑x₁⁻¹) *
            χ ((x₂ : F) + (s : F) * (t₂ : F) * ↑x₂⁻¹) *
            χ ((x₃ : F) + (s : F) * (t₃ : F) * ↑x₃⁻¹) =
          χ ((x₁ : F) + (x₂ : F) + (x₃ : F)) *
            ((if (t₁ : F) * ↑x₁⁻¹ + (t₂ : F) * ↑x₂⁻¹ + (t₃ : F) * ↑x₃⁻¹ = 0 then
              (Fintype.card F : ℂ) else 0) - 1) := by
      have hterm (s : Fˣ) :
          χ ((x₁ : F) + (s : F) * (t₁ : F) * ↑x₁⁻¹) *
              χ ((x₂ : F) + (s : F) * (t₂ : F) * ↑x₂⁻¹) *
              χ ((x₃ : F) + (s : F) * (t₃ : F) * ↑x₃⁻¹) =
            χ ((x₁ : F) + (x₂ : F) + (x₃ : F)) *
              χ ((s : F) * ((t₁ : F) * ↑x₁⁻¹ + (t₂ : F) * ↑x₂⁻¹ + (t₃ : F) * ↑x₃⁻¹)) := by
        rw [← χ.map_add_eq_mul, ← χ.map_add_eq_mul, ← χ.map_add_eq_mul]
        congr 1
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      rw [sum_units_addChar_mul hχ]
    simp_rw [hinner, mul_sub, mul_one, Finset.sum_sub_distrib]
    have hconst : ∑ x₁ : Fˣ, ∑ x₂ : Fˣ, ∑ x₃ : Fˣ, χ ((x₁ : F) + (x₂ : F) + (x₃ : F)) = -1 := by
      simp_rw [χ.map_add_eq_mul, ← prod_three_sums, sum_units_addChar hχ]
      ring
    have hmain : ∑ x₁ : Fˣ, ∑ x₂ : Fˣ, ∑ x₃ : Fˣ, χ ((x₁ : F) + (x₂ : F) + (x₃ : F)) *
          (if (t₁ : F) * ↑x₁⁻¹ + (t₂ : F) * ↑x₂⁻¹ + (t₃ : F) * ↑x₃⁻¹ = 0 then
            (Fintype.card F : ℂ) else 0) =
        (Fintype.card F : ℂ) * ((N : ℂ) * (Fintype.card F : ℂ) - ((Fintype.card F : ℂ) - 2)) := by
      have hswap : ∑ x₁ : Fˣ, ∑ x₂ : Fˣ, ∑ x₃ : Fˣ, χ ((x₁ : F) + (x₂ : F) + (x₃ : F)) *
            (if (t₁ : F) * ↑x₁⁻¹ + (t₂ : F) * ↑x₂⁻¹ + (t₃ : F) * ↑x₃⁻¹ = 0 then
              (Fintype.card F : ℂ) else 0) =
          ∑ r : Fˣ, ∑ x₂ : Fˣ, ∑ x₃ : Fˣ, χ (((r * x₂ : Fˣ) : F) + (x₂ : F) + (x₃ : F)) *
            (if (t₁ : F) * ↑(r * x₂)⁻¹ + (t₂ : F) * ↑x₂⁻¹ + (t₃ : F) * ↑x₃⁻¹ = 0 then
              (Fintype.card F : ℂ) else 0) := by
        rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
        exact Fintype.sum_equiv (Equiv.mulRight x₂).symm _ _ fun x₁ ↦ by simp
      rw [hswap]
      have hr_eval (r : Fˣ) :
          ∑ x₂ : Fˣ, ∑ x₃ : Fˣ, χ (((r * x₂ : Fˣ) : F) + (x₂ : F) + (x₃ : F)) *
              (if (t₁ : F) * ↑(r * x₂)⁻¹ + (t₂ : F) * ↑x₂⁻¹ + (t₃ : F) * ↑x₃⁻¹ = 0 then
                (Fintype.card F : ℂ) else 0) =
            if r = r_bad then 0 else
              (Fintype.card F : ℂ) *
                ((if (r : F) + 1 - (t₃ : F) * (r : F) * ((t₁ : F) + (t₂ : F) * (r : F))⁻¹ = 0
                  then (Fintype.card F : ℂ) else 0) - 1) := by
        by_cases hr : r = r_bad
        · rw [ite_eq_left hr]
          refine Finset.sum_eq_zero fun x₂ _ ↦ Finset.sum_eq_zero fun x₃ _ ↦ ?_
          have hne : (t₁ : F) * ↑(r * x₂)⁻¹ + (t₂ : F) * ↑x₂⁻¹ + (t₃ : F) * ↑x₃⁻¹ ≠ 0 := by
            intro h0
            have hrx : (↑(r * x₂)⁻¹ : F) * ((r : F) * (x₂ : F)) = 1 := by
              simpa [Units.val_mul] using Units.inv_mul (r * x₂)
            have hx2 : (↑x₂⁻¹ : F) * (x₂ : F) = 1 := Units.inv_mul x₂
            have hx3 : (↑x₃⁻¹ : F) * (x₃ : F) = 1 := Units.inv_mul x₃
            have hlin : ((t₁ : F) + (t₂ : F) * (r : F)) * (x₃ : F) +
                (t₃ : F) * (r : F) * (x₂ : F) = 0 := by
              linear_combination ((r : F) * (x₂ : F) * (x₃ : F)) * h0 -
                (t₁ : F) * (x₃ : F) * hrx - (t₂ : F) * (r : F) * (x₃ : F) * hx2 -
                (t₃ : F) * (r : F) * (x₂ : F) * hx3
            have ht12 : (t₁ : F) + (t₂ : F) * (r : F) = 0 := by
              simp only [hr, r_bad, Units.val_neg, Units.val_mul, Units.val_inv_eq_inv_val]
              field_simp [t₂.ne_zero]
              ring
            rw [ht12, zero_mul, zero_add] at hlin
            exact mul_ne_zero (mul_ne_zero t₃.ne_zero r.ne_zero) x₂.ne_zero hlin
          rw [ite_eq_right hne, mul_zero]
        · rw [ite_eq_right hr]
          have hdenom : (t₁ : F) + (t₂ : F) * (r : F) ≠ 0 := by
            intro hd
            apply hr
            ext
            have ht2 : (t₂ : F) * (↑t₂⁻¹ : F) = 1 := Units.mul_inv t₂
            simp only [r_bad, Units.val_neg, Units.val_mul]
            linear_combination (↑t₂⁻¹ : F) * hd - (r : F) * ht2
          let d : Fˣ := Units.mk0 ((t₁ : F) + (t₂ : F) * (r : F)) hdenom
          have hx2_sum (x₂ : Fˣ) :
              ∑ x₃ : Fˣ, χ (((r * x₂ : Fˣ) : F) + (x₂ : F) + (x₃ : F)) *
                  (if (t₁ : F) * ↑(r * x₂)⁻¹ + (t₂ : F) * ↑x₂⁻¹ + (t₃ : F) * ↑x₃⁻¹ = 0 then
                    (Fintype.card F : ℂ) else 0) =
                (Fintype.card F : ℂ) *
                  χ ((x₂ : F) * ((r : F) + 1 -
                    (t₃ : F) * (r : F) * ((t₁ : F) + (t₂ : F) * (r : F))⁻¹)) := by
            let x₃₀ : Fˣ := -(t₃ * r * x₂ * d⁻¹)
            rw [Finset.sum_eq_single x₃₀]
            · have hx₃₀_val : (x₃₀ : F) =
                  -((t₃ : F) * (r : F) * (x₂ : F) * ((t₁ : F) + (t₂ : F) * (r : F))⁻¹) := by
                simp [x₃₀, d]
              have hcond : (t₁ : F) * ↑(r * x₂)⁻¹ + (t₂ : F) * ↑x₂⁻¹ + (t₃ : F) * ↑x₃₀⁻¹ = 0 := by
                simp only [x₃₀, d, mul_inv_rev, Units.val_mul, Units.val_neg, Units.val_mk0,
                  Units.val_inv_eq_inv_val]
                field_simp [hdenom, t₃.ne_zero, r.ne_zero, x₂.ne_zero]
                ring
              rw [ite_eq_left hcond, hx₃₀_val, mul_comm]
              congr 2
              simp only [Units.val_mul]
              ring
            · intro x₃ _ hx₃
              have hcond : (t₁ : F) * ↑(r * x₂)⁻¹ + (t₂ : F) * ↑x₂⁻¹ + (t₃ : F) * ↑x₃⁻¹ ≠ 0 := by
                intro h0
                apply hx₃
                ext
                have hrx : (↑(r * x₂)⁻¹ : F) * ((r : F) * (x₂ : F)) = 1 := by
                  simpa [Units.val_mul] using Units.inv_mul (r * x₂)
                have hx2 : (↑x₂⁻¹ : F) * (x₂ : F) = 1 := Units.inv_mul x₂
                have hx3 : (↑x₃⁻¹ : F) * (x₃ : F) = 1 := Units.inv_mul x₃
                have hlin : ((t₁ : F) + (t₂ : F) * (r : F)) * (x₃ : F) +
                    (t₃ : F) * (r : F) * (x₂ : F) = 0 := by
                  linear_combination ((r : F) * (x₂ : F) * (x₃ : F)) * h0 -
                    (t₁ : F) * (x₃ : F) * hrx - (t₂ : F) * (r : F) * (x₃ : F) * hx2 -
                    (t₃ : F) * (r : F) * (x₂ : F) * hx3
                have hd1 : ((t₁ : F) + (t₂ : F) * (r : F)) *
                    ((t₁ : F) + (t₂ : F) * (r : F))⁻¹ = 1 := mul_inv_cancel₀ hdenom
                simp only [x₃₀, d, Units.val_neg, Units.val_mul, Units.val_inv_eq_inv_val,
                  Units.val_mk0]
                linear_combination ((t₁ : F) + (t₂ : F) * (r : F))⁻¹ * hlin - (x₃ : F) * hd1
              rw [ite_eq_right hcond, mul_zero]
            · intro hx
              exact False.elim (hx (Finset.mem_univ _))
          simp_rw [hx2_sum, ← Finset.mul_sum]
          rw [sum_units_addChar_mul hχ]
      simp_rw [hr_eval]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ r_bad), ite_eq_left rfl, add_zero]
      have herase_eq : ∑ r ∈ S_adm, (if r = r_bad then (0 : ℂ) else
            (Fintype.card F : ℂ) *
              ((if (r : F) + 1 - (t₃ : F) * (r : F) * ((t₁ : F) + (t₂ : F) * (r : F))⁻¹ = 0
                then (Fintype.card F : ℂ) else 0) - 1)) =
          (Fintype.card F : ℂ) * ∑ r ∈ S_adm,
            ((if (r : F) + 1 - (t₃ : F) * (r : F) * ((t₁ : F) + (t₂ : F) * (r : F))⁻¹ = 0
              then (Fintype.card F : ℂ) else 0) - 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [ite_eq_right (Finset.ne_of_mem_erase hr)]
      rw [herase_eq]
      congr 1
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hS_card,
        Nat.cast_sub hq2, Nat.cast_ofNat]
      congr 1
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hmain, hconst]
    ring
  have heval_R : ∑ s : Fˣ, kloostermanSumVal χ ((s : F) * (t₁ : F)) *
        kloostermanSumVal χ ((s : F) * (t₂ : F)) *
        kloostermanSumVal χ ((s : F) * (t₃ : F)) =
      (Fintype.card F : ℝ) ^ 2 * ((N : ℝ) - 1) + 2 * (Fintype.card F : ℝ) + 1 := by
    apply Complex.ofReal_injective
    simpa using heval_C
  rw [heval_R, abs_le]
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hN2 : (N : ℝ) ≤ 2 := by exact_mod_cast hN_le
  have hq0 : (0 : ℝ) ≤ (Fintype.card F : ℝ) := Nat.cast_nonneg _
  constructor <;> nlinarith [sq_nonneg (Fintype.card F : ℝ)]

end Lemma2_3

/-! ### 4. Lemma 2.4: Moments of the Kloosterman transform of a probability vector -/

section Lemma2_4

/-- **Lemma 2.4, part 1**: for any probability vector
$\mu \in \Delta(F^\times)$, $\sum_{s \in F^\times} (K\mu)(s) = 1$. -/
theorem sum_kloostermanTransform {F : Type*} [Field F] [Fintype F] [Fintype Fˣ]
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) (μ : Convexity.StdSimplex ℝ Fˣ) :
    ∑ s : Fˣ, kloostermanTransform χ μ.weights s = 1 := by
  simp_rw [kloostermanTransform_apply]
  rw [Finset.sum_comm]
  have hcol (t : Fˣ) :
      ∑ s : Fˣ, kloostermanSumVal χ ((s : F) * (t : F)) * μ.weights t = μ.weights t := by
    have hones := congrFun (kloostermanTransform_ones hχ) t
    simp only [kloostermanTransform_apply, mul_one] at hones
    have hcomm (s : Fˣ) :
        kloostermanSumVal χ ((s : F) * (t : F)) = kloostermanSumVal χ ((t : F) * (s : F)) := by
      rw [mul_comm]
    simp_rw [hcomm, ← Finset.sum_mul, hones, one_mul]
  simp_rw [hcol]
  exact μ.total_of_fintype

/-- **Lemma 2.4, part 2**: for any probability vector
$\mu \in \Delta(F^\times)$,
$\sum_{s \in F^\times} (K\mu)(s)^2 = q^2 \sum_{t \in F^\times} \mu(t)^2 - q - 1$. -/
theorem sum_kloostermanTransform_sq {F : Type*} [Field F] [Fintype F] [Fintype Fˣ]
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) (μ : Convexity.StdSimplex ℝ Fˣ) :
    ∑ s : Fˣ, (kloostermanTransform χ μ.weights s) ^ 2 =
      (Fintype.card F : ℝ) ^ 2 * (∑ t : Fˣ, μ.weights t ^ 2) - (Fintype.card F : ℝ) - 1 := by
  have hsymm : ∑ s : Fˣ, (kloostermanTransform χ μ.weights s) ^ 2 =
      ∑ t : Fˣ, μ.weights t * kloostermanTransform χ (kloostermanTransform χ μ.weights) t := by
    have hpt (s : Fˣ) : (kloostermanTransform χ μ.weights s) ^ 2 =
        kloostermanTransform χ μ.weights s *
          ∑ t : Fˣ, kloostermanSumVal χ ((s : F) * (t : F)) * μ.weights t := by
      rw [sq]
      congr 1
      exact kloostermanTransform_apply χ μ.weights s
    simp_rw [hpt, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    conv_rhs => rw [kloostermanTransform_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [mul_comm (s : F) (t : F)]
    ring
  rw [hsymm]
  simp_rw [kloostermanTransform_kloostermanTransform_apply hχ μ.weights, μ.total_of_fintype,
    mul_one, mul_sub]
  rw [Finset.sum_sub_distrib]
  have hsq : ∑ t : Fˣ, μ.weights t * ((Fintype.card F : ℝ) ^ 2 * μ.weights t) =
      (Fintype.card F : ℝ) ^ 2 * ∑ t : Fˣ, μ.weights t ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ by ring
  have hlin : ∑ t : Fˣ, μ.weights t * ((Fintype.card F : ℝ) + 1) =
      (Fintype.card F : ℝ) + 1 := by
    rw [← Finset.sum_mul, μ.total_of_fintype, one_mul]
  rw [hsq, hlin]
  ring

/-- **Lemma 2.4, part 3**: for any probability vector
$\mu \in \Delta(F^\times)$, $|\sum_{s \in F^\times} (K\mu)(s)^3| \le (q + 1)^2$. -/
theorem abs_sum_kloostermanTransform_cube_le {F : Type*} [Field F] [Fintype F] [Fintype Fˣ]
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) (μ : Convexity.StdSimplex ℝ Fˣ) :
    |∑ s : Fˣ, (kloostermanTransform χ μ.weights s) ^ 3| ≤ ((Fintype.card F : ℝ) + 1) ^ 2 := by
  have hexp : ∑ s : Fˣ, (kloostermanTransform χ μ.weights s) ^ 3 =
      ∑ t₁ : Fˣ, ∑ t₂ : Fˣ, ∑ t₃ : Fˣ, μ.weights t₁ * μ.weights t₂ * μ.weights t₃ *
        ∑ s : Fˣ, kloostermanSumVal χ ((s : F) * (t₁ : F)) *
          kloostermanSumVal χ ((s : F) * (t₂ : F)) *
          kloostermanSumVal χ ((s : F) * (t₃ : F)) := by
    have hpow3 (x : ℝ) : x ^ 3 = x * x * x := by ring
    simp_rw [hpow3, kloostermanTransform_apply, prod_three_sums]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext t₁
      rw [Finset.sum_comm]
      arg 2; ext t₂
      rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t₁ _ ↦ Finset.sum_congr rfl fun t₂ _ ↦
      Finset.sum_congr rfl fun t₃ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hexp]
  calc
    |∑ t₁ : Fˣ, ∑ t₂ : Fˣ, ∑ t₃ : Fˣ, μ.weights t₁ * μ.weights t₂ * μ.weights t₃ *
        ∑ s : Fˣ, kloostermanSumVal χ ((s : F) * (t₁ : F)) *
          kloostermanSumVal χ ((s : F) * (t₂ : F)) *
          kloostermanSumVal χ ((s : F) * (t₃ : F))|
      ≤ ∑ t₁ : Fˣ, ∑ t₂ : Fˣ, ∑ t₃ : Fˣ, |μ.weights t₁ * μ.weights t₂ * μ.weights t₃ *
          ∑ s : Fˣ, kloostermanSumVal χ ((s : F) * (t₁ : F)) *
            kloostermanSumVal χ ((s : F) * (t₂ : F)) *
            kloostermanSumVal χ ((s : F) * (t₃ : F))| := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun t₁ _ ↦ ?_)
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun t₂ _ ↦ ?_)
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t₁ : Fˣ, ∑ t₂ : Fˣ, ∑ t₃ : Fˣ,
          μ.weights t₁ * μ.weights t₂ * μ.weights t₃ * ((Fintype.card F : ℝ) + 1) ^ 2 := by
        refine Finset.sum_le_sum fun t₁ _ ↦ Finset.sum_le_sum fun t₂ _ ↦
          Finset.sum_le_sum fun t₃ _ ↦ ?_
        have hμ_nonneg : 0 ≤ μ.weights t₁ * μ.weights t₂ * μ.weights t₃ :=
          mul_nonneg (mul_nonneg (μ.weights_nonneg t₁) (μ.weights_nonneg t₂))
            (μ.weights_nonneg t₃)
        rw [abs_mul, abs_of_nonneg hμ_nonneg]
        exact mul_le_mul_of_nonneg_left
          (abs_sum_kloostermanSumVal_mul_three_le hχ t₁ t₂ t₃) hμ_nonneg
    _ = ((Fintype.card F : ℝ) + 1) ^ 2 := by
        have hsum3 : ∑ t₁ : Fˣ, ∑ t₂ : Fˣ, ∑ t₃ : Fˣ,
            μ.weights t₁ * μ.weights t₂ * μ.weights t₃ = 1 := by
          rw [← prod_three_sums, μ.total_of_fintype]
          ring
        simp_rw [← Finset.sum_mul]
        rw [hsum3, one_mul]

private lemma abs_finiteAvg_centered_cube_le_aux {F : Type*} [Field F] [Fintype F]
    [Fintype Fˣ] {χ : AddChar F ℂ} (hχ : χ ≠ 1) (μ : Convexity.StdSimplex ℝ Fˣ) :
    |finiteAvg (fun s : Fˣ ↦
      (kloostermanTransform χ μ.weights s - ((Fintype.card F : ℝ) - 1)⁻¹) ^ 3)| ≤
        6 * (Fintype.card F : ℝ) := by
  let q : ℝ := Fintype.card F
  let G : Fˣ → ℝ := kloostermanTransform χ μ.weights
  have hq2_nat : 2 ≤ Fintype.card F := Fintype.one_lt_card
  rcases eq_or_lt_of_le hq2_nat with hq_eq2 | hq_gt2
  · have hcard1 : Fintype.card Fˣ = 1 := by
      rw [card_units_field, ← hq_eq2]
    have : Subsingleton Fˣ := Fintype.card_le_one_iff_subsingleton.mp hcard1.le
    have hzero : (fun s : Fˣ ↦
        (kloostermanTransform χ μ.weights s - ((Fintype.card F : ℝ) - 1)⁻¹) ^ 3) =
          fun _ ↦ 0 := by
      ext s
      have hGs : kloostermanTransform χ μ.weights s = 1 := by
        have hsum := sum_kloostermanTransform hχ μ
        rw [Finset.sum_eq_single s (fun u _ hu ↦ False.elim (hu (Subsingleton.elim u s)))
          (fun hs ↦ False.elim (hs (Finset.mem_univ s)))] at hsum
        exact hsum
      have hq_val : (Fintype.card F : ℝ) = 2 := by exact_mod_cast hq_eq2.symm
      rw [hGs, hq_val]
      norm_num
    rw [hzero]
    simp only [finiteAvg_def, Finset.sum_const_zero, mul_zero, abs_zero]
    positivity
  · have hq_ge3 : 3 ≤ Fintype.card F := hq_gt2
    have hq3' : (3 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq_ge3
    have hq3 : (3 : ℝ) ≤ q := hq3'
    have hqm1_pos : 0 < q - 1 := by linarith
    have : Nonempty Fˣ := Fintype.card_pos_iff.mp (by rw [card_units_field]; omega)
    let c : ℝ := (q - 1)⁻¹
    have hc_pos : 0 < c := inv_pos.mpr hqm1_pos
    have havg1 : finiteAvg G = c := by
      rw [finiteAvg_def, card_units_field_real, sum_kloostermanTransform hχ μ, mul_one]
    have hexpand : finiteAvg (fun s : Fˣ ↦ (G s - c) ^ 3) =
        finiteAvg (fun s : Fˣ ↦ G s ^ 3) - 3 * c * finiteAvg (fun s : Fˣ ↦ G s ^ 2) +
          2 * c ^ 3 := by
      have hpt : (fun s : Fˣ ↦ (G s - c) ^ 3) =
          fun s : Fˣ ↦ G s ^ 3 - 3 * c * G s ^ 2 + (3 * c ^ 2 * G s - c ^ 3) := by
        ext s; ring
      rw [hpt, finiteAvg_add, finiteAvg_sub, finiteAvg_sub, finiteAvg_smul, finiteAvg_smul,
        finiteAvg_const, havg1]
      ring
    have havg2_nonneg : 0 ≤ finiteAvg (fun s : Fˣ ↦ G s ^ 2) := by
      rw [finiteAvg_def, card_units_field_real]
      exact mul_nonneg hc_pos.le (Finset.sum_nonneg fun s _ ↦ sq_nonneg (G s))
    have hμ_sq_le : ∑ t : Fˣ, μ.weights t ^ 2 ≤ 1 := by
      calc
        ∑ t : Fˣ, μ.weights t ^ 2 ≤ ∑ t : Fˣ, μ.weights t := by
          refine Finset.sum_le_sum fun t _ ↦ ?_
          have ht0 : 0 ≤ μ.weights t := μ.weights_nonneg t
          have ht1 : μ.weights t ≤ 1 := by
            rw [← μ.total_of_fintype]
            exact Finset.single_le_sum (fun u _ ↦ μ.weights_nonneg u) (Finset.mem_univ t)
          nlinarith
        _ = 1 := μ.total_of_fintype
    have havg2_le : finiteAvg (fun s : Fˣ ↦ G s ^ 2) ≤ c * q ^ 2 := by
      rw [finiteAvg_def, card_units_field_real, sum_kloostermanTransform_sq hχ μ]
      refine mul_le_mul_of_nonneg_left ?_ hc_pos.le
      nlinarith [sq_nonneg q]
    have havg3_le : |finiteAvg (fun s : Fˣ ↦ G s ^ 3)| ≤ c * (q + 1) ^ 2 := by
      rw [finiteAvg_def, card_units_field_real, abs_mul, abs_of_nonneg hc_pos.le]
      exact mul_le_mul_of_nonneg_left (abs_sum_kloostermanTransform_cube_le hχ μ) hc_pos.le
    change |finiteAvg (fun s : Fˣ ↦ (G s - c) ^ 3)| ≤ 6 * q
    rw [hexpand]
    have htri : |finiteAvg (fun s : Fˣ ↦ G s ^ 3) - 3 * c * finiteAvg (fun s : Fˣ ↦ G s ^ 2) +
          2 * c ^ 3| ≤
        |finiteAvg (fun s : Fˣ ↦ G s ^ 3)| + 3 * c * finiteAvg (fun s : Fˣ ↦ G s ^ 2) +
          2 * c ^ 3 := by
      have h1 := abs_add_le
        (finiteAvg (fun s : Fˣ ↦ G s ^ 3) - 3 * c * finiteAvg (fun s : Fˣ ↦ G s ^ 2))
        (2 * c ^ 3)
      have h2 := abs_sub (finiteAvg (fun s : Fˣ ↦ G s ^ 3))
        (3 * c * finiteAvg (fun s : Fˣ ↦ G s ^ 2))
      have h3 : |3 * c * finiteAvg (fun s : Fˣ ↦ G s ^ 2)| =
          3 * c * finiteAvg (fun s : Fˣ ↦ G s ^ 2) :=
        abs_of_nonneg (by positivity)
      have h4 : |2 * c ^ 3| = 2 * c ^ 3 := abs_of_nonneg (by positivity)
      linarith
    have hcomb : |finiteAvg (fun s : Fˣ ↦ G s ^ 3)| + 3 * c * finiteAvg (fun s : Fˣ ↦ G s ^ 2) +
          2 * c ^ 3 ≤
        c * (q + 1) ^ 2 + 3 * c ^ 2 * q ^ 2 + 2 * c ^ 3 := by
      nlinarith
    refine le_trans htri (le_trans hcomb ?_)
    have hpoly : (q + 1) ^ 2 * (q - 1) ^ 2 + 3 * q ^ 2 * (q - 1) + 2 ≤
        6 * q * (q - 1) ^ 3 := by
      have hid : 6 * q * (q - 1) ^ 3 -
          ((q + 1) ^ 2 * (q - 1) ^ 2 + 3 * q ^ 2 * (q - 1) + 2) =
          5 * (q - 3) ^ 4 + 39 * (q - 3) ^ 3 + 104 * (q - 3) ^ 2 + 105 * (q - 3) + 24 := by
        ring
      have hd0 : 0 ≤ q - 3 := by linarith
      have hd3 : 0 ≤ (q - 3) ^ 3 := pow_nonneg hd0 3
      have hd4 : 0 ≤ (q - 3) ^ 4 := pow_nonneg hd0 4
      nlinarith [sq_nonneg (q - 3)]
    have hc_mul : c * (q - 1) = 1 := inv_mul_cancel₀ hqm1_pos.ne'
    have hscale : (c * (q + 1) ^ 2 + 3 * c ^ 2 * q ^ 2 + 2 * c ^ 3) * (q - 1) ^ 3 =
        (q + 1) ^ 2 * (q - 1) ^ 2 + 3 * q ^ 2 * (q - 1) + 2 := by
      linear_combination ((q + 1) ^ 2 * (q - 1) ^ 2 + 3 * q ^ 2 * (q - 1) * (1 + c * (q - 1)) +
        2 * (1 + c * (q - 1) + c ^ 2 * (q - 1) ^ 2)) * hc_mul
    exact (le_of_mul_le_mul_right (hscale.trans_le hpoly) (pow_pos hqm1_pos 3))

/-- **Lemma 2.4, part 4**: for any probability vector
$\mu \in \Delta(F^\times)$, if $X = K\mu - \frac{1}{q - 1}$ or $X = \frac{1}{q - 1} - K\mu$, then
$|\mathbb{E}_{F^\times} X^3| \le 6q$. -/
theorem abs_finiteAvg_centered_kloostermanTransform_cube_le {F : Type*} [Field F] [Fintype F]
    [Fintype Fˣ] {χ : AddChar F ℂ} (hχ : χ ≠ 1) (μ : Convexity.StdSimplex ℝ Fˣ)
    {X : Fˣ → ℝ}
    (hX : X = (fun s ↦ kloostermanTransform χ μ.weights s - ((Fintype.card F : ℝ) - 1)⁻¹) ∨
      X = (fun s ↦ ((Fintype.card F : ℝ) - 1)⁻¹ - kloostermanTransform χ μ.weights s)) :
    |finiteAvg (fun s : Fˣ ↦ X s ^ 3)| ≤ 6 * (Fintype.card F : ℝ) := by
  rcases hX with rfl | rfl
  · exact abs_finiteAvg_centered_cube_le_aux hχ μ
  · have hneg : (fun s : Fˣ ↦ (((Fintype.card F : ℝ) - 1)⁻¹ -
          kloostermanTransform χ μ.weights s) ^ 3) =
        fun s : Fˣ ↦ -(kloostermanTransform χ μ.weights s - ((Fintype.card F : ℝ) - 1)⁻¹) ^ 3 := by
      ext s; ring
    rw [hneg, finiteAvg_neg, abs_neg]
    exact abs_finiteAvg_centered_cube_le_aux hχ μ

end Lemma2_4

end Papers.arxiv_2606_29965
