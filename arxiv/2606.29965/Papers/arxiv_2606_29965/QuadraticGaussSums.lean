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

public import Papers.arxiv_2606_29965.Defs

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm
import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.Basic

/-!
# Quadratic Gauss Sums and Exponential Sums of Even-Dimensional Quadratic Forms

This module formalizes the quadratic Gauss sum identities and quadratic-form exponential sum
evaluations from Section 2 and the beginning of Section 3 of *A Delsarte Linear Programming
Approach to the Erdős--Falconer Distance Problem over Finite Fields* (`arXiv:2606.29965v1`),
under standard Lean axioms.

Specifically, for a finite field $F$ of odd cardinality $q$ and a nontrivial complex additive
character $\chi : F \to \mathbb{C}$:
- $G(\chi) = \sum_{x \in F} \chi(x^2)$ coincides with the quadratic Gauss sum, satisfies
  $G(\chi)^2 = \eta(-1) q$, and scales via $\sum_{x \in F} \chi(t x^2) = \eta(t) G(\chi)$ for
  every $t \in F^\times$.
- **Lemma 2.1**: for every nondegenerate quadratic form $Q$ on $F^{2m}$
  (given either abstractly or as $Q(x) = x^{\mathsf{T}} A x$ for a symmetric invertible matrix
  $A$) and every $t \in F^\times$,
  $$\sum_{x \in F^{2m}} \chi(t Q(x)) = \eta(\det A)\,\eta(-1)^m q^m = \varepsilon_Q\, q^m.$$
- Matrix-representation, nondegeneracy, sign $\varepsilon_Q \in \{\pm 1\}$, and dual quadratic
  form $Q^\perp(z) = \frac{1}{4} z^{\mathsf{T}} A^{-1} z$ properties used in the Delsarte linear
  programming constraints.

## Main declarations

* `Papers.arxiv_2606_29965.sum_addChar_sq_eq_gaussSum`,
  `Papers.arxiv_2606_29965.sum_addChar_sq_sq`,
  `Papers.arxiv_2606_29965.sum_addChar_mul_sq`: one-variable quadratic Gauss sum identities.
* `Papers.arxiv_2606_29965.toQuadraticForm'_toMatrix'`,
  `Papers.arxiv_2606_29965.isUnit_det_toMatrix'_of_nondegenerate`,
  `Papers.arxiv_2606_29965.nondegenerate_toQuadraticForm'_iff_isUnit_det`,
  `Papers.arxiv_2606_29965.formSign_eq_one_or_neg_one`,
  `Papers.arxiv_2606_29965.formSign_mul_self`,
  `Papers.arxiv_2606_29965.one_le_of_formSign_eq_neg_one`: matrix-form correspondence and
  sign properties.
* `Papers.arxiv_2606_29965.sum_addChar_quadraticForm`,
  `Papers.arxiv_2606_29965.sum_addChar_toQuadraticForm'`: Lemma 2.1
  in both `QuadraticForm` and symmetric-matrix forms.
* `Papers.arxiv_2606_29965.dualQuadraticForm_isSymm_matrix`,
  `Papers.arxiv_2606_29965.dualQuadraticForm_nondegenerate`,
  `Papers.arxiv_2606_29965.formSign_dualQuadraticForm`: symmetry, nondegeneracy, and sign
  invariance of the dual quadratic form $Q^\perp$.

## Source correspondence

* `main.tex` (`arXiv:2606.29965v1`):
  - Section 2 (`main.tex:175-186`): `sum_addChar_sq_eq_gaussSum`, `sum_addChar_sq_sq`,
    `sum_addChar_mul_sq`.
  - Lemma 2.1 (`\label{lem-gauss-qf}`, `main.tex:190-215`): `sum_addChar_toQuadraticForm'`,
    `sum_addChar_quadraticForm`.
  - Section 3 (`main.tex:641-655`): `formSign_eq_one_or_neg_one`, `formSign_mul_self`,
    `one_le_of_formSign_eq_neg_one`, `dualQuadraticForm_isSymm_matrix`,
    `dualQuadraticForm_nondegenerate`, `formSign_dualQuadraticForm`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_29965

open scoped Matrix

/-! ### 1. One-variable quadratic Gauss sums -/

section OneVariableGaussSums

private lemma addChar_map_sum {F M ι : Type*} [AddCommMonoid F] [CommMonoid M]
    (χ : AddChar F M) (s : Finset ι) (f : ι → F) :
    χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | insert a s ha ih => simp [Finset.sum_insert ha, Finset.prod_insert ha,
      AddChar.map_add_eq_mul, ih]

/-- Over a finite field $F$ of odd cardinality, the square-character sum
$G(\chi) = \sum_{x \in F} \chi(x^2)$ of a nontrivial additive character $\chi \ne 1$ equals the
Gauss sum `gaussSum` attached to the quadratic character $\eta$ and $\chi$. -/
theorem sum_addChar_sq_eq_gaussSum {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hodd : Odd (Fintype.card F)) {χ : AddChar F ℂ} (hχ : χ ≠ 1) :
    ∑ x : F, χ (x ^ 2) = gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) χ := by
  have hchar : ringChar F ≠ 2 := ringChar_ne_two_of_odd_card hodd
  have hfib : ∑ x : F, χ (x ^ 2) =
      ∑ y : F, ∑ x ∈ Finset.univ.filter (fun x : F ↦ x ^ 2 = y), χ (x ^ 2) :=
    (Finset.sum_fiberwise_of_maps_to (g := fun x : F ↦ x ^ 2)
      (fun _ _ ↦ Finset.mem_univ _) _).symm
  rw [hfib]
  have hterm (y : F) :
      (∑ x ∈ Finset.univ.filter (fun x : F ↦ x ^ 2 = y), χ (x ^ 2)) =
        ((quadraticChar F y : ℂ) + 1) * χ y := by
    have hconst : (∑ x ∈ Finset.univ.filter (fun x : F ↦ x ^ 2 = y), χ (x ^ 2)) =
        ((Finset.univ.filter (fun x : F ↦ x ^ 2 = y)).card : ℂ) * χ y := by
      calc
        (∑ x ∈ Finset.univ.filter (fun x : F ↦ x ^ 2 = y), χ (x ^ 2))
            = ∑ _x ∈ Finset.univ.filter (fun x : F ↦ x ^ 2 = y), χ y := by
              refine Finset.sum_congr rfl fun x hx ↦ ?_
              rw [(Finset.mem_filter.mp hx).2]
        _ = ((Finset.univ.filter (fun x : F ↦ x ^ 2 = y)).card : ℂ) * χ y := by
              simp
    have hset : {x : F | x ^ 2 = y}.toFinset = Finset.univ.filter (fun x : F ↦ x ^ 2 = y) := by
      ext x
      simp
    have hcard_int : (((Finset.univ.filter (fun x : F ↦ x ^ 2 = y)).card : ℕ) : ℤ) =
        quadraticChar F y + 1 := by
      rw [← hset]
      exact quadraticChar_card_sqrts hchar y
    have hcard_c : ((Finset.univ.filter (fun x : F ↦ x ^ 2 = y)).card : ℂ) =
        (quadraticChar F y : ℂ) + 1 := by
      exact_mod_cast hcard_int
    rw [hconst, hcard_c]
  simp_rw [hterm, add_mul, one_mul]
  rw [Finset.sum_add_distrib, AddChar.sum_eq_zero_of_ne_one hχ, add_zero, gaussSum]
  rfl

/-- Evaluation of $G(\chi)^2$: over a finite field $F$ of odd cardinality, for every nontrivial
additive character $\chi : F \to \mathbb{C}$,
$\left(\sum_{x \in F} \chi(x^2)\right)^2 = \eta(-1)\,|F|$. -/
theorem sum_addChar_sq_sq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hodd : Odd (Fintype.card F)) {χ : AddChar F ℂ} (hχ : χ ≠ 1) :
    (∑ x : F, χ (x ^ 2)) ^ 2 = (quadraticChar F (-1) : ℂ) * (Fintype.card F : ℂ) := by
  let ηℂ : MulChar F ℂ := (quadraticChar F).ringHomComp (Int.castRingHom ℂ)
  have hη_ne : ηℂ ≠ 1 := by
    obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' (ringChar_ne_two_of_odd_card hodd)
    intro h1
    have hval : ηℂ (a : F) = 1 := by
      rw [h1, MulChar.one_apply a.isUnit]
    have hval' : (quadraticChar F (a : F) : ℂ) = 1 := hval
    rw [ha] at hval'
    norm_num at hval'
  have hη_quad : ηℂ.IsQuadratic := (quadraticChar_isQuadratic F).comp (Int.castRingHom ℂ)
  have hχ_prim : χ.IsPrimitive := AddChar.IsPrimitive.of_ne_one hχ
  rw [sum_addChar_sq_eq_gaussSum hodd hχ]
  exact gaussSum_sq hη_ne hη_quad hχ_prim

/-- Scaling identity for one-variable quadratic Gauss sums: for every $t \in F^\times$ and
nontrivial additive character $\chi : F \to \mathbb{C}$,
$\sum_{x \in F} \chi(t x^2) = \eta(t) \sum_{x \in F} \chi(x^2)$. -/
theorem sum_addChar_mul_sq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hodd : Odd (Fintype.card F)) {χ : AddChar F ℂ} (hχ : χ ≠ 1) (t : Fˣ) :
    ∑ x : F, χ ((t : F) * x ^ 2) = (quadraticChar F (t : F) : ℂ) * ∑ x : F, χ (x ^ 2) := by
  let ηℂ : MulChar F ℂ := (quadraticChar F).ringHomComp (Int.castRingHom ℂ)
  have hχ_prim : χ.IsPrimitive := AddChar.IsPrimitive.of_ne_one hχ
  have hχt : χ.mulShift (t : F) ≠ 1 := hχ_prim t.ne_zero
  have hshift : (∑ x : F, χ ((t : F) * x ^ 2)) = ∑ x : F, (χ.mulShift (t : F)) (x ^ 2) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [AddChar.mulShift_apply]
  rw [hshift, sum_addChar_sq_eq_gaussSum hodd hχt, sum_addChar_sq_eq_gaussSum hodd hχ]
  have hgs : ηℂ (t : F) * gaussSum ηℂ (χ.mulShift (t : F)) = gaussSum ηℂ χ :=
    gaussSum_mulShift ηℂ χ t
  have hsq : ηℂ (t : F) * ηℂ (t : F) = 1 := by
    change (quadraticChar F (t : F) : ℂ) * (quadraticChar F (t : F) : ℂ) = 1
    rw [← sq]
    exact_mod_cast quadraticChar_sq_one t.ne_zero
  calc
    gaussSum ηℂ (χ.mulShift (t : F))
        = (ηℂ (t : F) * ηℂ (t : F)) * gaussSum ηℂ (χ.mulShift (t : F)) := by rw [hsq, one_mul]
    _ = ηℂ (t : F) * (ηℂ (t : F) * gaussSum ηℂ (χ.mulShift (t : F))) := by ring
    _ = (quadraticChar F (t : F) : ℂ) * gaussSum ηℂ χ := by rw [hgs]; rfl

end OneVariableGaussSums

/-! ### 2. Matrix representation, nondegeneracy, and quadratic form sign -/

section MatrixAndSign

/-- Round-trip identity recovering a quadratic form $Q$ on $F^n$ from its symmetric matrix
`Q.toMatrix'` when $(2 : F)$ is invertible. -/
theorem toQuadraticForm'_toMatrix' {F : Type*} [Field F] [Invertible (2 : F)] {n : ℕ}
    (Q : QuadraticForm F (Fin n → F)) :
    Q.toMatrix'.toQuadraticForm' = Q := by
  ext x
  rw [Matrix.toQuadraticForm', QuadraticForm.toMatrix', Matrix.toLinearMap₂',
    LinearEquiv.symm_apply_apply, LinearMap.BilinMap.toQuadraticMap_apply,
    QuadraticMap.associated_eq_self_apply]

/-- Over a field $F$ in which $2$ is invertible, a quadratic form $Q$ on $F^n$ is nondegenerate
if and only if `IsUnit Q.toMatrix'.det`. -/
private theorem nondegenerate_iff_isUnit_det_toMatrix' {F : Type*} [Field F] [Invertible (2 : F)]
    {n : ℕ} (Q : QuadraticForm F (Fin n → F)) :
    Q.Nondegenerate ↔ IsUnit Q.toMatrix'.det := by
  rw [← QuadraticMap.nondegenerate_associated_iff (R := F),
    ← LinearMap.nondegenerate_toMatrix₂'_iff (R := F), ← QuadraticForm.toMatrix',
    Matrix.nondegenerate_iff_det_ne_zero, isUnit_iff_ne_zero]

/-- If $Q$ is a nondegenerate quadratic form on $F^n$ over a field $F$ with `Invertible (2 : F)`,
then `Q.toMatrix'.det` is a unit. -/
theorem isUnit_det_toMatrix'_of_nondegenerate {F : Type*} [Field F] [Invertible (2 : F)]
    {n : ℕ} {Q : QuadraticForm F (Fin n → F)} (hQ : Q.Nondegenerate) :
    IsUnit Q.toMatrix'.det :=
  (nondegenerate_iff_isUnit_det_toMatrix' Q).mp hQ

/-- Over a finite field $F$ of odd cardinality, a symmetric matrix $A \in M_n(F)$ defines a
nondegenerate quadratic form $x^{\mathsf{T}} A x$ if and only if $\det A \in F^\times$. -/
theorem nondegenerate_toQuadraticForm'_iff_isUnit_det {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) {n : ℕ} {A : Matrix (Fin n) (Fin n) F} (hSym : A.IsSymm) :
    A.toQuadraticForm'.Nondegenerate ↔ IsUnit A.det := by
  let _ : Invertible (2 : F) := invertibleOfNonzero (two_ne_zero_of_odd_card hodd)
  rw [nondegenerate_iff_isUnit_det_toMatrix', toMatrix'_toQuadraticForm' hSym]

/-- For every nondegenerate quadratic form $Q$ on $F^{2m}$ over an odd-order finite field $F$,
the sign $\varepsilon_Q$ belongs to $\{1, -1\}$. -/
theorem formSign_eq_one_or_neg_one {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) {m : ℕ} {Q : QuadraticForm F (Fin (2 * m) → F)}
    (hQ : Q.Nondegenerate) : formSign Q = 1 ∨ formSign Q = -1 := by
  classical
  let _ : Invertible (2 : F) := invertibleOfNonzero (two_ne_zero_of_odd_card hodd)
  rw [formSign_eq]
  have hdiscr : Q.discr' ≠ 0 := by
    rw [QuadraticForm.discr']
    exact (isUnit_det_toMatrix'_of_nondegenerate hQ).ne_zero
  have hdich₁ : quadraticChar F Q.discr' = 1 ∨ quadraticChar F Q.discr' = -1 :=
    quadraticChar_dichotomy hdiscr
  have hdich₂ : ((quadraticChar F (-1) : ℝ) ^ m) = 1 ∨ ((quadraticChar F (-1) : ℝ) ^ m) = -1 := by
    rcases quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0)) with h1 | hm1
    · left; rw [h1, Int.cast_one, one_pow]
    · rw [hm1, Int.cast_neg, Int.cast_one]
      exact neg_one_pow_eq_or ℝ m
  rcases hdich₁ with h₁ | h₁ <;> rcases hdich₂ with h₂ | h₂ <;> rw [h₁, h₂] <;> norm_num

/-- For every nondegenerate quadratic form $Q$ on $F^{2m}$ over an odd-order finite field $F$,
$\varepsilon_Q^2 = \varepsilon_Q \cdot \varepsilon_Q = 1$. -/
theorem formSign_mul_self {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) {m : ℕ} {Q : QuadraticForm F (Fin (2 * m) → F)}
    (hQ : Q.Nondegenerate) : formSign Q * formSign Q = 1 := by
  rcases formSign_eq_one_or_neg_one hodd hQ with h | h <;> rw [h] <;> norm_num

/-- Whenever $\varepsilon_Q = -1$ for a quadratic form $Q$ on $F^{2m}$ over an odd-order finite
field, the half-dimension satisfies $m \ge 1$. -/
theorem one_le_of_formSign_eq_neg_one {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) {m : ℕ} {Q : QuadraticForm F (Fin (2 * m) → F)}
    (hSign : formSign Q = -1) : 1 ≤ m := by
  classical
  by_contra hm
  have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
  subst hm0
  let _ : Invertible (2 : F) := invertibleOfNonzero (two_ne_zero_of_odd_card hodd)
  have _ : IsEmpty (Fin (2 * 0)) := Fin.isEmpty
  have hdiscr : Q.discr' = 1 := by
    rw [QuadraticForm.discr']
    exact Matrix.det_isEmpty
  rw [formSign_eq, hdiscr, pow_zero, mul_one, map_one, Int.cast_one] at hSign
  norm_num at hSign

end MatrixAndSign

/-! ### 3. Exponential sums of nondegenerate quadratic forms -/

section QuadraticFormGaussSums

/-- Exponential sum of a nondegenerate quadratic form $Q$ on $F^{2m}$ over a finite field $F$ of
odd cardinality $q$: for every nontrivial additive character $\chi : F \to \mathbb{C}$ and every
$t \in F^\times$, $\sum_{x \in F^{2m}} \chi(t Q(x)) = \varepsilon_Q\, q^m$. -/
theorem sum_addChar_quadraticForm {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) {m : ℕ} {Q : QuadraticForm F (Fin (2 * m) → F)}
    (hQ : Q.Nondegenerate) {χ : AddChar F ℂ} (hχ : χ ≠ 1) (t : Fˣ) :
    ∑ x : Fin (2 * m) → F, χ ((t : F) * Q x) =
      (formSign Q : ℂ) * (Fintype.card F : ℂ) ^ m := by
  classical
  let _ : Invertible (2 : F) := invertibleOfNonzero (two_ne_zero_of_odd_card hodd)
  have hAssocNondegen : (QuadraticMap.associated (R := F) Q).Nondegenerate :=
    QuadraticMap.nondegenerate_associated_iff.mpr hQ
  obtain ⟨w₀, ⟨e₀⟩⟩ :=
    QuadraticForm.equivalent_weightedSumSquares_units_of_nondegenerate' Q hAssocNondegen.1
  let σ : Fin (2 * m) ≃ Fin (Module.finrank F (Fin (2 * m) → F)) :=
    (finCongr (Module.finrank_fin_fun F)).symm
  let a : Fin (2 * m) → Fˣ := w₀ ∘ σ
  obtain ⟨e₁⟩ := TauCeti.equivalent_weightedSumSquares_comp (R := F) (fun i ↦ (w₀ i : F)) σ
  let e₀' : Q.IsometryEquiv (QuadraticMap.weightedSumSquares F (fun i ↦ (w₀ i : F))) :=
    { e₀.toLinearEquiv with
      map_app' := fun x ↦ by
        rw [← QuadraticMap.weightedSumSquares_units w₀]
        exact e₀.map_app x }
  let e : Q.IsometryEquiv
      (QuadraticMap.weightedSumSquares F (fun i : Fin (2 * m) ↦ (a i : F))) :=
    e₀'.trans e₁
  have hQ_comp :
      Q = (QuadraticMap.weightedSumSquares F (fun i : Fin (2 * m) ↦ (a i : F))).comp
        e.toLinearEquiv.toLinearMap := by
    ext x
    exact (e.map_app x).symm
  have hdiscr_ne : Q.discr' ≠ 0 := by
    rw [QuadraticForm.discr']
    exact (isUnit_det_toMatrix'_of_nondegenerate hQ).ne_zero
  set d : F := (LinearMap.toMatrix' e.toLinearEquiv.toLinearMap).det
  have hdiscr_eq : Q.discr' = d ^ 2 * ∏ i : Fin (2 * m), (a i : F) := by
    calc
      Q.discr' = QuadraticForm.discr'
          ((QuadraticMap.weightedSumSquares F (fun i : Fin (2 * m) ↦ (a i : F))).comp
            e.toLinearEquiv.toLinearMap) := congrArg QuadraticForm.discr' hQ_comp
      _ = d * d * QuadraticForm.discr'
          (QuadraticMap.weightedSumSquares F (fun i : Fin (2 * m) ↦ (a i : F))) :=
          QuadraticForm.discr'_comp e.toLinearEquiv.toLinearMap
      _ = d ^ 2 * ∏ i : Fin (2 * m), (a i : F) := by
          rw [sq, QuadraticForm.discr'_weightedSumSquares]
  have hd_ne : d ≠ 0 := by
    intro hd0
    rw [hd0, zero_pow two_ne_zero, zero_mul] at hdiscr_eq
    exact hdiscr_ne hdiscr_eq
  have hchar_discr : quadraticChar F Q.discr' = ∏ i : Fin (2 * m), quadraticChar F (a i : F) := by
    rw [hdiscr_eq, map_mul, quadraticChar_sq_one' hd_ne, one_mul, map_prod]
  have hreindex :
      (∑ x : Fin (2 * m) → F, χ ((t : F) * Q x)) =
        ∑ y : Fin (2 * m) → F,
          χ ((t : F) * QuadraticMap.weightedSumSquares F (fun i ↦ (a i : F)) y) := by
    refine Fintype.sum_equiv e.toLinearEquiv.toEquiv _ _ fun x ↦ ?_
    change χ ((t : F) * Q x) =
      χ ((t : F) * QuadraticMap.weightedSumSquares F (fun i ↦ (a i : F)) (e x))
    rw [e.map_app]
  rw [hreindex]
  have hprod_sum :
      (∑ y : Fin (2 * m) → F,
          χ ((t : F) * QuadraticMap.weightedSumSquares F (fun i ↦ (a i : F)) y)) =
        ∏ i : Fin (2 * m), ∑ z : F, χ (((t * a i : Fˣ) : F) * z ^ 2) := by
    calc
      (∑ y : Fin (2 * m) → F,
          χ ((t : F) * QuadraticMap.weightedSumSquares F (fun i ↦ (a i : F)) y))
          = ∑ y : Fin (2 * m) → F,
              ∏ i : Fin (2 * m), χ (((t * a i : Fˣ) : F) * y i ^ 2) := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [QuadraticMap.weightedSumSquares_apply, Finset.mul_sum, ← addChar_map_sum]
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [Units.val_mul, sq, mul_assoc]
      _ = ∏ i : Fin (2 * m), ∑ z : F, χ (((t * a i : Fˣ) : F) * z ^ 2) :=
          (Fintype.prod_sum fun (i : Fin (2 * m)) (z : F) ↦
            χ (((t * a i : Fˣ) : F) * z ^ 2)).symm
  rw [hprod_sum]
  simp_rw [sum_addChar_mul_sq hodd hχ]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  have hprod_eta :
      (∏ i : Fin (2 * m), (quadraticChar F ((t * a i : Fˣ) : F) : ℂ)) =
        (quadraticChar F Q.discr' : ℂ) := by
    have hsplit :
        (∏ i : Fin (2 * m), (quadraticChar F ((t * a i : Fˣ) : F) : ℂ)) =
          ((quadraticChar F (t : F) : ℂ) ^ (2 * m)) *
            ∏ i : Fin (2 * m), (quadraticChar F (a i : F) : ℂ) := by
      calc
        (∏ i : Fin (2 * m), (quadraticChar F ((t * a i : Fˣ) : F) : ℂ))
            = ∏ i : Fin (2 * m),
                ((quadraticChar F (t : F) : ℂ) * (quadraticChar F (a i : F) : ℂ)) := by
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              rw [Units.val_mul, map_mul, Int.cast_mul]
        _ = ((quadraticChar F (t : F) : ℂ) ^ (2 * m)) *
              ∏ i : Fin (2 * m), (quadraticChar F (a i : F) : ℂ) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    have ht_even : (quadraticChar F (t : F) : ℂ) ^ (2 * m) = 1 := by
      rw [pow_mul]
      have ht2 : (quadraticChar F (t : F) : ℂ) ^ 2 = 1 := by
        exact_mod_cast quadraticChar_sq_one t.ne_zero
      rw [ht2, one_pow]
    rw [hsplit, ht_even, one_mul, hchar_discr, Int.cast_prod]
  have hG_pow :
      (∑ z : F, χ (z ^ 2)) ^ (2 * m) =
        (quadraticChar F (-1) : ℂ) ^ m * (Fintype.card F : ℂ) ^ m := by
    rw [pow_mul, sum_addChar_sq_sq hodd hχ, mul_pow]
  rw [hprod_eta, hG_pow, formSign_eq]
  push_cast
  ring

/-- Exponential sum of a symmetric invertible matrix quadratic form $x^{\mathsf{T}} A x$ on
$F^{2m}$ over a finite field $F$ of odd cardinality $q$: for every nontrivial additive character
$\chi : F \to \mathbb{C}$ and every $t \in F^\times$,
$\sum_{x \in F^{2m}} \chi(t x^{\mathsf{T}} A x) = \eta(\det A)\,\eta(-1)^m q^m$. -/
theorem sum_addChar_toQuadraticForm' {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hodd : Odd (Fintype.card F)) {m : ℕ} {A : Matrix (Fin (2 * m)) (Fin (2 * m)) F}
    (hSym : A.IsSymm) (hDet : IsUnit A.det) {χ : AddChar F ℂ} (hχ : χ ≠ 1) (t : Fˣ) :
    ∑ x : Fin (2 * m) → F, χ ((t : F) * A.toQuadraticForm' x) =
      (quadraticChar F A.det : ℂ) * (quadraticChar F (-1) : ℂ) ^ m *
        (Fintype.card F : ℂ) ^ m := by
  have hQ : A.toQuadraticForm'.Nondegenerate :=
    (nondegenerate_toQuadraticForm'_iff_isUnit_det hodd hSym).mpr hDet
  rw [sum_addChar_quadraticForm hodd hQ hχ t, formSign_toQuadraticForm' hodd hSym]
  push_cast
  rfl

end QuadraticFormGaussSums

/-! ### 4. Symmetry, nondegeneracy, and sign of the dual quadratic form -/

section DualQuadraticForm

/-- Symmetry of the matrix $\frac{1}{4} A^{-1}$ defining `dualQuadraticForm A` when $A$ is
symmetric. -/
theorem dualQuadraticForm_isSymm_matrix {F : Type*} [Field F] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) F} (hSym : A.IsSymm) :
    ((4 : F)⁻¹ • A⁻¹).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_nonsing_inv, hSym.eq]

/-- Over an odd-order finite field $F$, if $A \in M_n(F)$ is symmetric and invertible, then the
dual quadratic form $Q^\perp(z) = \frac{1}{4} z^{\mathsf{T}} A^{-1} z$ is nondegenerate. -/
theorem dualQuadraticForm_nondegenerate {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) {n : ℕ} {A : Matrix (Fin n) (Fin n) F}
    (hSym : A.IsSymm) (hDet : IsUnit A.det) :
    (dualQuadraticForm A).Nondegenerate := by
  rw [dualQuadraticForm_def,
    nondegenerate_toQuadraticForm'_iff_isUnit_det hodd (dualQuadraticForm_isSymm_matrix hSym),
    Matrix.det_smul, Fintype.card_fin, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_odd_card hodd
  have h4 : (4 : F) ≠ 0 := by
    have h22 : (4 : F) = 2 * 2 := by norm_num
    rw [h22]
    exact mul_ne_zero h2 h2
  rw [isUnit_iff_ne_zero]
  exact mul_ne_zero (pow_ne_zero n (inv_ne_zero h4)) (inv_ne_zero hDet.ne_zero)

/-- Over an odd-order finite field $F$, the dual quadratic form $Q^\perp$ of an invertible
symmetric matrix $A \in M_{2m}(F)$ has the same sign $\varepsilon_{Q^\perp} = \varepsilon_Q$ as
$Q(x) = x^{\mathsf{T}} A x$. -/
theorem formSign_dualQuadraticForm {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) {m : ℕ} {A : Matrix (Fin (2 * m)) (Fin (2 * m)) F}
    (hSym : A.IsSymm) (hDet : IsUnit A.det) :
    formSign (dualQuadraticForm A) = formSign A.toQuadraticForm' := by
  classical
  rw [dualQuadraticForm_def,
    formSign_toQuadraticForm' hodd (dualQuadraticForm_isSymm_matrix hSym),
    formSign_toQuadraticForm' hodd hSym]
  congr 2
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_odd_card hodd
  have h4 : (4 : F) ≠ 0 := by
    have h22 : (4 : F) = 2 * 2 := by norm_num
    rw [h22]
    exact mul_ne_zero h2 h2
  have hd : A.det ≠ 0 := hDet.ne_zero
  let c : F := ((4 : F)⁻¹) ^ m * (A.det)⁻¹
  have hc : c ≠ 0 := mul_ne_zero (pow_ne_zero m (inv_ne_zero h4)) (inv_ne_zero hd)
  have hdet_sq : ((4 : F)⁻¹) ^ (2 * m) * (A.det)⁻¹ = c ^ 2 * A.det := by
    have hinv_sq : (A.det)⁻¹ ^ 2 * A.det = (A.det)⁻¹ := by
      rw [sq, mul_assoc, inv_mul_cancel₀ hd, mul_one]
    have h4pow : ((4 : F)⁻¹) ^ (2 * m) = (((4 : F)⁻¹) ^ m) ^ 2 := by ring
    calc
      ((4 : F)⁻¹) ^ (2 * m) * (A.det)⁻¹
          = (((4 : F)⁻¹) ^ m) ^ 2 * ((A.det)⁻¹ ^ 2 * A.det) := by rw [h4pow, hinv_sq]
      _ = c ^ 2 * A.det := by simp [c, mul_pow, mul_assoc]
  rw [hdet_sq, map_mul, quadraticChar_sq_one' hc, one_mul]

end DualQuadraticForm

end Papers.arxiv_2606_29965
