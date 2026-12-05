module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Müller, "Explicitly combing hedgehogs
   over fields of Stufe 4", arXiv:2605.15452 (2026-05-14), https://arxiv.org/abs/2605.15452.
   Original paper copyright (c) 2026 Peter Müller, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Mathlib.NumberTheory.Padics.RingHoms
public import Papers.arxiv_2605_15452.PadicExamples

import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Affine Search Ansatz, Gauge Reductions, and Sum-of-Five-Squares Parameterization

Over a field $K$ with `2 < Ring.stufe K`, no row of a unit-determinant $3 \times 3$ completion of
$(x, y, z)$ over $K[x, y, z]$ is scalar. For degree-$\le 1$ matrices $M(a)$ ($a \in R^{24}$),
$(X_0^2 + X_1^2 + X_2^2 - 1) \mid \det M(a) - 1$ is equivalent over any commutative ring $R$ to
$\det M(a) = 1 + (b_0 X_0 + b_1 X_1 + b_2 X_2 + 1)(X_0^2 + X_1^2 + X_2^2 - 1)$ and to the vanishing
of $16$ quadratics $Q \subset \mathbb{Z}[a_0, \dots, a_{23}]$ defining $V(R)$, with gauge reductions
normalizing $(a_0, a_3, a_{12}, a_{15}) = (0, 0, 0, 1)$ (and $a_{13} = 0$ when $a_1 \in R^\times$).
Elimination yields $F(r, s, t, u) = q_0^2 + q_1^2 + q_2^2 + q_3^2 + q_4^2$ and a rational
parameterization of $F = 0$ from any $a^2 + b^2 + c^2 + d^2 = -1$.

## Main declarations

- `eq_zero_of_sum_three_sq_eq_zero_of_two_lt_stufe`, `not_exists_scalar_row_of_two_lt_stufe`,
  `not_exists_scalar_row_sl3_of_stufe_eq_four`, `affineAnsatzMatrix`, `affineAnsatzQuad`,
  `affineAnsatzSolutions`, `spherePoly_dvd_det_affineAnsatzMatrix_sub_one_iff`,
  `isUnit_const_entry_of_mem_affineAnsatzSolutions_padicInt_two`,
  `exists_normalized_mem_affineAnsatzSolutions`, `padicIntTwoAnsatzTuple`,
  `exists_padicInt_two_affineAnsatzSolutions_witness`, `searchPolyF`, `searchPolyF_eq_sum_five_sq`,
  `searchPolyF_real_eq_zero_iff`, `searchPolyF_eq_zero_iff_sum_four_sq_eq_neg_one`,
  `searchParamR`–`searchParamU`, `searchPolyF_searchParam_eq_zero`.

## Source correspondence

- `combing.tex` (`arXiv:2605.15452`), Section 3 `\label{comp}`
  (lines 289–548): lines 306–317 (`not_exists_scalar_row_of_two_lt_stufe`); lines 318–355
  (`affineAnsatzMatrix`, `affineAnsatzQuad`, `spherePoly_dvd_det_affineAnsatzMatrix_sub_one_iff`);
  lines 356–411 (`isUnit_const_entry_of_mem_affineAnsatzSolutions_padicInt_two`,
  `exists_normalized_mem_affineAnsatzSolutions`,
  `exists_fully_normalized_mem_affineAnsatzSolutions`,
  `exists_padicInt_two_affineAnsatzSolutions_witness`); lines 446 & 497–548 (`searchPolyF`,
  `searchPolyF_eq_sum_five_sq`, `searchParamR`–`searchParamU`, `searchPolyF_searchParam_eq_zero`).

## Formalization Notes

- `combing.tex` (`arXiv:2605.15452`), Section 3, line 520 writes
  $F = q_0^2 + q_1^2 + q_2^2 + q_3^2 + q_4^4$; the true identity (lines 529–533) has $q_4^2$
  (`searchPolyF_eq_sum_five_sq`), while $q_4^4$ fails at $(1, 0, 0, 2)$ over $\mathbb{Q}$ and
  $\mathbb{Q}_2$ (`searchPolyF_ne_sum_with_fourth_pow_rat`,
  `searchPolyF_ne_sum_with_fourth_pow_padic_two`).
- `combing.tex` (`arXiv:2605.15452`), Section 3, line 517 states
  informally that "$F$ is positive on $\mathbb{R}^4$"; precisely, $F(r, s, t, u) = 0 \iff u = 0
  \land s t = 0$, vanishing e.g. at $(0, 0, 1, 0)$ (`searchPolyF_real_eq_zero_iff`,
  `searchPolyF_zero_zero_one_zero`).
-/

public section

namespace Papers.arxiv_2605_15452

/-! ### 1. Non-constancy of rows over fields of Stufe greater than `2` -/

section NonConstantRows

/-- Over any field $K$ with `2 < Ring.stufe K`, if $c_0^2 + c_1^2 + c_2^2 = 0$, then $c = 0$. -/
theorem eq_zero_of_sum_three_sq_eq_zero_of_two_lt_stufe {K : Type*} [Field K]
    (hs : 2 < Ring.stufe K) {c : Fin 3 → K} (hc : c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 = 0) : c = 0 := by
  by_contra hne; obtain ⟨j, hj⟩ := Function.ne_iff.mp hne; refine not_le_of_gt hs ?_
  rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, Ring.stufe_le_nat_iff (by decide),
    Ring.mem_sumSqBounded_two_iff]
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.zero_apply] at hj
  · exact ⟨c 1 / c 0, c 2 / c 0, by field_simp [hj]; linear_combination -hc⟩
  · exact ⟨c 0 / c 1, c 2 / c 1, by field_simp [hj]; linear_combination -hc⟩
  · exact ⟨c 0 / c 2, c 1 / c 2, by field_simp [hj]; linear_combination -hc⟩

/-- Over any field $K$ with `2 < Ring.stufe K`, $c \ne 0$ implies $c_0^2 + c_1^2 + c_2^2 \ne 0$. -/
theorem sum_three_sq_ne_zero_of_two_lt_stufe {K : Type*} [Field K] (hs : 2 < Ring.stufe K)
    {c : Fin 3 → K} (hc : c ≠ 0) : c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 ≠ 0 :=
  fun h0 ↦ hc (eq_zero_of_sum_three_sq_eq_zero_of_two_lt_stufe hs h0)

/-- Over any field $K$ with `2 < Ring.stufe K`, $x^2 + y^2 + 1 \ne 0$ for all $x, y \in K$. -/
theorem sq_add_sq_add_one_ne_zero_of_two_lt_stufe {K : Type*} [Field K] (hs : 2 < Ring.stufe K)
    (x y : K) : x ^ 2 + y ^ 2 + 1 ≠ 0 := by
  simpa using sum_three_sq_ne_zero_of_two_lt_stufe hs
    (fun h0 : (![x, y, 1] : Fin 3 → K) = 0 ↦ one_ne_zero (congrFun h0 2))

/-- Over any field $K$ with `2 < Ring.stufe K`, $(t^2 + u^2)^2 \ne 0$ whenever $t \ne 0$. -/
theorem sq_add_sq_pow_two_ne_zero_of_two_lt_stufe {K : Type*} [Field K] (hs : 2 < Ring.stufe K)
    {t : K} (ht : t ≠ 0) (u : K) : (t ^ 2 + u ^ 2) ^ 2 ≠ 0 := by
  have hc : (![t, u, 0] : Fin 3 → K) ≠ 0 := fun h0 ↦ ht (congrFun h0 0)
  exact pow_ne_zero 2 (by simpa using sum_three_sq_ne_zero_of_two_lt_stufe hs hc)

/-- Over any field $K$ with `2 < Ring.stufe K`, if $M \in K[x, y, z]^{3 \times 3}$ has row $0$
equal to `sphereCoordRow K` and invertible determinant, then for $i \ne 0$ row $i$ of $M$ cannot
consist purely of scalars from $K$. -/
theorem not_exists_scalar_row_of_two_lt_stufe {K : Type*} [Field K] (hs : 2 < Ring.stufe K)
    {M : Matrix (Fin 3) (Fin 3) (SphereCoordRing K)} (hrow0 : M 0 = sphereCoordRow K)
    (hdet : IsUnit M.det) {i : Fin 3} (hi : i ≠ 0) :
    ¬ ∃ c : Fin 3 → K, ∀ j : Fin 3, M i j = algebraMap K (SphereCoordRing K) (c j) := by
  rintro ⟨c, hc⟩; let L := AlgebraicClosure K
  by_cases hc0 : c = 0
  · let p₀ : AlgebraicSphere K := ⟨![1, 0, 0], northPole_mem_algebraicSphere K⟩
    have hunit : IsUnit (M.map (sphereEval p₀)).det := by
      rw [show (M.map (sphereEval p₀)).det = sphereEval p₀ M.det from
        (RingHom.map_det (sphereEval p₀).toRingHom M).symm]
      exact hdet.map (sphereEval p₀).toMonoidHom
    exact hunit.ne_zero (Matrix.det_eq_zero_of_row_eq_zero i fun j ↦ by simp [hc j, hc0])
  · let sL : L := algebraMap K L (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2)
    have hsL_ne : sL ≠ 0 := by
      simpa [sL] using (RingHom.injective (algebraMap K L)).ne
        (sum_three_sq_ne_zero_of_two_lt_stufe hs hc0)
    obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq sL (by decide : 0 < 2)
    have hγ_ne : γ ≠ 0 := fun h0 ↦ hsL_ne (by rw [← hγ, h0, zero_pow two_ne_zero])
    let p : AlgebraicSphere L := ⟨fun j ↦ algebraMap K L (c j) / γ, by
      rw [mem_algebraicSphere_iff]; field_simp [hγ_ne]
      simpa [sL, map_add, map_pow] using hγ.symm⟩
    let ML : Matrix (Fin 3) (Fin 3) L := M.map (sphereEval p)
    have hML_unit : IsUnit ML.det := by
      rw [show ML.det = sphereEval p M.det from (RingHom.map_det (sphereEval p).toRingHom M).symm]
      exact hdet.map (sphereEval p).toMonoidHom
    have hli := Matrix.linearIndependent_rows_of_det_ne_zero hML_unit.ne_zero
    have hdep : ML i = γ • ML 0 := by
      ext j; change sphereEval p (M i j) = γ * sphereEval p (M 0 j)
      rw [hc j, hrow0, sphereEval_algebraMap, sphereEval_sphereCoordRow]
      exact (mul_div_cancel₀ _ hγ_ne).symm
    have hpair : LinearIndependent L ![ML 0, ML i] := by
      convert hli.comp ![0, i] (fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;> simp_all [hi.symm]) using 1
      ext k; fin_cases k <;> rfl
    rw [LinearIndependent.pair_iff] at hpair
    exact one_ne_zero (hpair (-γ) 1 (by rw [hdep, neg_smul, one_smul, neg_add_cancel])).2

/-- Row $1$ of a unit-determinant completion of `sphereCoordRow K` (`2 < Ring.stufe K`) is
non-scalar. -/
theorem not_exists_scalar_row_one_of_two_lt_stufe {K : Type*} [Field K] (hs : 2 < Ring.stufe K)
    {M : Matrix (Fin 3) (Fin 3) (SphereCoordRing K)} (hrow0 : M 0 = sphereCoordRow K)
    (hdet : IsUnit M.det) :
    ¬ ∃ c : Fin 3 → K, ∀ j : Fin 3, M 1 j = algebraMap K (SphereCoordRing K) (c j) :=
  not_exists_scalar_row_of_two_lt_stufe hs hrow0 hdet (by decide)
/-- Row $2$ of a unit-determinant completion of `sphereCoordRow K` (`2 < Ring.stufe K`) is
non-scalar. -/
theorem not_exists_scalar_row_two_of_two_lt_stufe {K : Type*} [Field K] (hs : 2 < Ring.stufe K)
    {M : Matrix (Fin 3) (Fin 3) (SphereCoordRing K)} (hrow0 : M 0 = sphereCoordRow K)
    (hdet : IsUnit M.det) :
    ¬ ∃ c : Fin 3 → K, ∀ j : Fin 3, M 2 j = algebraMap K (SphereCoordRing K) (c j) :=
  not_exists_scalar_row_of_two_lt_stufe hs hrow0 hdet (by decide)
/-- Over a field $K$ of Stufe $4$, neither row $1$ nor row $2$ of any
$\mathrm{SL}_3(K[x, y, z])$ matrix with row $0$ equal to `sphereCoordRow K` can be scalar. -/
theorem not_exists_scalar_row_sl3_of_stufe_eq_four {K : Type*} [Field K]
    (hs : Ring.stufe K = 4) (M : Matrix.SpecialLinearGroup (Fin 3) (SphereCoordRing K))
    (hrow0 : (M : Matrix (Fin 3) (Fin 3) (SphereCoordRing K)) 0 = sphereCoordRow K) :
    (¬ ∃ c : Fin 3 → K, ∀ j : Fin 3, (M : Matrix (Fin 3) (Fin 3) (SphereCoordRing K)) 1 j =
        algebraMap K (SphereCoordRing K) (c j)) ∧
      (¬ ∃ c : Fin 3 → K, ∀ j : Fin 3, (M : Matrix (Fin 3) (Fin 3) (SphereCoordRing K)) 2 j =
        algebraMap K (SphereCoordRing K) (c j)) := by
  have hgt : 2 < Ring.stufe K := by rw [hs]; decide
  have hdet : IsUnit (M : Matrix (Fin 3) (Fin 3) (SphereCoordRing K)).det := by
    rw [M.det_coe]; exact isUnit_one
  exact ⟨not_exists_scalar_row_one_of_two_lt_stufe hgt hrow0 hdet,
    not_exists_scalar_row_two_of_two_lt_stufe hgt hrow0 hdet⟩
end NonConstantRows

/-! ### 2. Degree-`≤ 1` affine matrix ansatz, the `16` quadratics `Q`, and gauge reductions -/

section AffineAnsatz

open MvPolynomial

/-- The $3 \times 3$ degree-$\le 1$ polynomial matrix $M(a) \in R[X_0, X_1, X_2]^{3 \times 3}$
with row $0$ equal to $(X_0, X_1, X_2)$, row $1$ entry $j$ equal to
$a_{4j} X_0 + a_{4j+1} X_1 + a_{4j+2} X_2 + a_{4j+3}$, and row $2$ entry $j$ equal to
$a_{12+4j} X_0 + a_{12+4j+1} X_1 + a_{12+4j+2} X_2 + a_{12+4j+3}$. -/
noncomputable def affineAnsatzMatrix {R : Type*} [CommRing R] (a : Fin 24 → R) :
    Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) R) :=
  Matrix.of ![![X 0, X 1, X 2],
    fun j : Fin 3 ↦ C (a ⟨4 * j.1, by omega⟩) * X 0 + C (a ⟨4 * j.1 + 1, by omega⟩) * X 1 +
      C (a ⟨4 * j.1 + 2, by omega⟩) * X 2 + C (a ⟨4 * j.1 + 3, by omega⟩),
    fun j : Fin 3 ↦ C (a ⟨12 + 4 * j.1, by omega⟩) * X 0 +
      C (a ⟨12 + 4 * j.1 + 1, by omega⟩) * X 1 + C (a ⟨12 + 4 * j.1 + 2, by omega⟩) * X 2 +
      C (a ⟨12 + 4 * j.1 + 3, by omega⟩)]

@[simp] theorem affineAnsatzMatrix_row_zero {R : Type*} [CommRing R] (a : Fin 24 → R) :
    affineAnsatzMatrix a 0 = ![X 0, X 1, X 2] := by rfl
@[simp] theorem affineAnsatzMatrix_row_one {R : Type*} [CommRing R] (a : Fin 24 → R) (j : Fin 3) :
    affineAnsatzMatrix a 1 j = C (a ⟨4 * j.1, by omega⟩) * X 0 +
      C (a ⟨4 * j.1 + 1, by omega⟩) * X 1 + C (a ⟨4 * j.1 + 2, by omega⟩) * X 2 +
      C (a ⟨4 * j.1 + 3, by omega⟩) := by rfl
@[simp] theorem affineAnsatzMatrix_row_two {R : Type*} [CommRing R] (a : Fin 24 → R) (j : Fin 3) :
    affineAnsatzMatrix a 2 j = C (a ⟨12 + 4 * j.1, by omega⟩) * X 0 +
      C (a ⟨12 + 4 * j.1 + 1, by omega⟩) * X 1 + C (a ⟨12 + 4 * j.1 + 2, by omega⟩) * X 2 +
      C (a ⟨12 + 4 * j.1 + 3, by omega⟩) := by rfl

/-- Linear cofactor $b_0 X_0 + b_1 X_1 + b_2 X_2 + 1 \in R[X_0, X_1, X_2]$ with
$b_0 = a_4 a_{20} - a_8 a_{16}$, $b_1 = a_9 a_{13} - a_1 a_{21}$, and
$b_2 = a_2 a_{18} - a_6 a_{14}$. -/
@[expose] noncomputable def affineAnsatzCofactor {R : Type*} [CommRing R] (a : Fin 24 → R) :
    MvPolynomial (Fin 3) R :=
  C (a 4 * a 20 - a 8 * a 16) * X 0 + C (a 9 * a 13 - a 1 * a 21) * X 1 +
    C (a 2 * a 18 - a 6 * a 14) * X 2 + 1

/-- Exponent triples $(e_0, e_1, e_2) \in \mathbb{N}^3$ of the $16$ remaining monomials of degree
$1, 2, 3$ in $\det M(a) - (1 + \mathrm{affineAnsatzCofactor}(a) \cdot \mathrm{spherePoly}(R))$. -/
def affineAnsatzExp (k : Fin 16) : ℕ × ℕ × ℕ :=
  ![(2, 1, 0), (2, 0, 1), (2, 0, 0), (1, 2, 0), (1, 1, 1), (1, 1, 0), (1, 0, 2), (1, 0, 1),
    (1, 0, 0), (0, 2, 1), (0, 2, 0), (0, 1, 2), (0, 1, 1), (0, 1, 0), (0, 0, 2), (0, 0, 1)] k

/-- The $16$ quadratic polynomials $Q \subset \mathbb{Z}[a_0, \dots, a_{23}]$ arising as the
coefficients of $X_0^{e_0} X_1^{e_1} X_2^{e_2}$ in
$\det M(a) - (1 + \mathrm{affineAnsatzCofactor}(a)(X_0^2 + X_1^2 + X_2^2 - 1))$. -/
def affineAnsatzQuad {R : Type*} [CommRing R] (k : Fin 16) (a : Fin 24 → R) : R :=
  ![-a 0 * a 20 + a 1 * a 21 + a 4 * a 21 + a 5 * a 20 + a 8 * a 12 - a 8 * a 17 - a 9 * a 13 -
      a 9 * a 16,
    a 0 * a 16 - a 2 * a 18 - a 4 * a 12 + a 4 * a 22 + a 6 * a 14 + a 6 * a 20 - a 8 * a 18 -
      a 10 * a 16,
    a 4 * a 23 + a 7 * a 20 - a 8 * a 19 - a 11 * a 16 - 1,
    -a 0 * a 21 - a 1 * a 20 - a 4 * a 20 + a 5 * a 21 + a 8 * a 13 + a 8 * a 16 + a 9 * a 12 -
      a 9 * a 17,
    a 0 * a 17 - a 0 * a 22 + a 1 * a 16 - a 2 * a 20 - a 4 * a 13 - a 5 * a 12 + a 5 * a 22 +
      a 6 * a 21 + a 8 * a 14 - a 9 * a 18 + a 10 * a 12 - a 10 * a 17,
    -a 0 * a 23 - a 3 * a 20 + a 5 * a 23 + a 7 * a 21 + a 8 * a 15 - a 9 * a 19 + a 11 * a 12 -
      a 11 * a 17,
    a 0 * a 18 + a 2 * a 16 - a 4 * a 14 - a 4 * a 20 - a 6 * a 12 + a 6 * a 22 + a 8 * a 16 -
      a 10 * a 18,
    a 0 * a 19 + a 3 * a 16 - a 4 * a 15 + a 6 * a 23 - a 7 * a 12 + a 7 * a 22 - a 10 * a 19 -
      a 11 * a 18,
    a 4 * a 20 + a 7 * a 23 - a 8 * a 16 - a 11 * a 19,
    a 1 * a 17 - a 1 * a 22 - a 2 * a 18 - a 2 * a 21 - a 5 * a 13 + a 6 * a 14 + a 9 * a 14 +
      a 10 * a 13,
    a 11 * a 13 + a 9 * a 15 - a 3 * a 21 - a 1 * a 23 - 1,
    a 1 * a 18 + a 1 * a 21 + a 2 * a 17 - a 2 * a 22 - a 5 * a 14 - a 6 * a 13 - a 9 * a 13 +
      a 10 * a 14,
    a 1 * a 19 - a 2 * a 23 + a 3 * a 17 - a 3 * a 22 - a 5 * a 15 - a 7 * a 13 + a 10 * a 15 +
      a 11 * a 14,
    -a 1 * a 21 - a 3 * a 23 + a 9 * a 13 + a 11 * a 15,
    a 2 * a 19 + a 3 * a 18 - a 6 * a 15 - a 7 * a 14 - 1,
    a 2 * a 18 + a 3 * a 19 - a 6 * a 14 - a 7 * a 15] k

@[simp, grind =] theorem affineAnsatzQuad_ten {R : Type*} [CommRing R] (a : Fin 24 → R) :
    affineAnsatzQuad 10 a = a 11 * a 13 + a 9 * a 15 - a 3 * a 21 - a 1 * a 23 - 1 := by rfl
@[simp] theorem map_affineAnsatzQuad {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (k : Fin 16) (a : Fin 24 → R) : f (affineAnsatzQuad k a) = affineAnsatzQuad k (f ∘ a) := by
  fin_cases k <;> simp [affineAnsatzQuad]

/-- The affine solution set $V(R) \subseteq R^{24}$ where all $16$ quadratics vanish. -/
def affineAnsatzSolutions (R : Type*) [CommRing R] : Set (Fin 24 → R) :=
  {a : Fin 24 → R | ∀ k : Fin 16, affineAnsatzQuad k a = 0}
@[simp, grind =] theorem mem_affineAnsatzSolutions_iff {R : Type*} [CommRing R] {a : Fin 24 → R} :
    a ∈ affineAnsatzSolutions R ↔ ∀ k : Fin 16, affineAnsatzQuad k a = 0 := by rfl

/-- Polynomial decomposition of
$\det M(a) - (1 + \mathrm{affineAnsatzCofactor}(a) \cdot \mathrm{spherePoly}(R))$. -/
theorem det_affineAnsatzMatrix_sub_cofactor {R : Type*} [CommRing R] (a : Fin 24 → R) :
    (affineAnsatzMatrix a).det - (1 + affineAnsatzCofactor a * spherePoly R) =
      ∑ k : Fin 16, C (affineAnsatzQuad k a) * X 0 ^ (affineAnsatzExp k).1 *
        X 1 ^ (affineAnsatzExp k).2.1 * X 2 ^ (affineAnsatzExp k).2.2 := by
  rw [Matrix.det_fin_three, affineAnsatzCofactor, spherePoly_eq]; iterate 16 rw [Fin.sum_univ_succ]
  rw [Fin.sum_univ_zero]; simp [affineAnsatzExp, affineAnsatzQuad]; ring

private lemma coeff_add_apply {R : Type*} [CommRing R] (p q : MvPolynomial (Fin 3) R)
    (m : Fin 3 →₀ ℕ) : (p + q).coeff m = p.coeff m + q.coeff m := rfl
private lemma coeff_sub_apply {R : Type*} [CommRing R] (p q : MvPolynomial (Fin 3) R)
    (m : Fin 3 →₀ ℕ) : (p - q).coeff m = p.coeff m - q.coeff m := rfl
private lemma coeff_zero_apply {R : Type*} [CommRing R] (m : Fin 3 →₀ ℕ) :
    (0 : MvPolynomial (Fin 3) R).coeff m = 0 := rfl

private lemma coeff_C_mul_X_pow {R : Type*} [CommRing R] (c : R) (e₀ e₁ e₂ : ℕ) (m : Fin 3 →₀ ℕ) :
    ((C c : MvPolynomial (Fin 3) R) * X 0 ^ e₀ * X 1 ^ e₁ * X 2 ^ e₂).coeff m =
      if m 0 = e₀ ∧ m 1 = e₁ ∧ m 2 = e₂ then c else 0 := by
  classical
  rw [← monomial_zero', X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial,
    monomial_mul_monomial, monomial_mul_monomial, monomial_mul_monomial, zero_add, mul_one,
    mul_one, mul_one, coeff_monomial]
  have heq : (Finsupp.single (0 : Fin 3) e₀ + Finsupp.single 1 e₁ + Finsupp.single 2 e₂ = m) ↔
      (m 0 = e₀ ∧ m 1 = e₁ ∧ m 2 = e₂) :=
    ⟨fun h ↦ by subst h; simp, fun ⟨h0, h1, h2⟩ ↦ by ext j; fin_cases j <;> simp [h0, h1, h2]⟩
  by_cases h : m 0 = e₀ ∧ m 1 = e₁ ∧ m 2 = e₂ <;> simp [h, heq]

private lemma coeff_det_sub_cofactor {R : Type*} [CommRing R] (k : Fin 16) (a : Fin 24 → R) :
    ((affineAnsatzMatrix a).det - (1 + affineAnsatzCofactor a * spherePoly R)).coeff
        (Finsupp.single 0 (affineAnsatzExp k).1 + Finsupp.single 1 (affineAnsatzExp k).2.1 +
          Finsupp.single 2 (affineAnsatzExp k).2.2) = affineAnsatzQuad k a := by
  set m : Fin 3 →₀ ℕ := Finsupp.single 0 (affineAnsatzExp k).1 +
    Finsupp.single 1 (affineAnsatzExp k).2.1 + Finsupp.single 2 (affineAnsatzExp k).2.2
  have hm : m 0 = (affineAnsatzExp k).1 ∧ m 1 = (affineAnsatzExp k).2.1 ∧
      m 2 = (affineAnsatzExp k).2.2 := by simp [m]
  rw [det_affineAnsatzMatrix_sub_cofactor, coeff_sum, Finset.sum_eq_single k]
  · rw [coeff_C_mul_X_pow]; simp [hm]
  · intro j _ hjk; rw [coeff_C_mul_X_pow]
    have hne : ¬ ((affineAnsatzExp k).1 = (affineAnsatzExp j).1 ∧
        (affineAnsatzExp k).2.1 = (affineAnsatzExp j).2.1 ∧
        (affineAnsatzExp k).2.2 = (affineAnsatzExp j).2.2) := by clear m hm; revert j k hjk; decide
    simp [hm.1, hm.2.1, hm.2.2, hne]
  · exact fun hk ↦ absurd (Finset.mem_univ k) hk

/-- Simultaneous vanishing of all $16$ quadratics `affineAnsatzQuad k a` iff
$\det M(a) = 1 + \mathrm{affineAnsatzCofactor}(a)(X_0^2 + X_1^2 + X_2^2 - 1)$. -/
theorem forall_affineAnsatzQuad_eq_zero_iff_det_eq {R : Type*} [CommRing R] {a : Fin 24 → R} :
    (∀ k : Fin 16, affineAnsatzQuad k a = 0) ↔
      (affineAnsatzMatrix a).det = 1 + affineAnsatzCofactor a * spherePoly R :=
  ⟨fun ha ↦ sub_eq_zero.mp (by
    rw [det_affineAnsatzMatrix_sub_cofactor]; exact Finset.sum_eq_zero fun k _ ↦ by simp [ha k]),
    fun hdet k ↦ by rw [← coeff_det_sub_cofactor k a, hdet, sub_self, coeff_zero_apply]⟩

private lemma coeff_yz_eq_zero {R : Type*} [CommRing R] {m : Fin 3 →₀ ℕ} (hm : m 0 ≠ 0) :
    ((X 1 : MvPolynomial (Fin 3) R) ^ 2 + X 2 ^ 2 - 1).coeff m = 0 := by
  rw [show (X 1 : MvPolynomial (Fin 3) R) ^ 2 + X 2 ^ 2 - 1 =
      (C 1 : MvPolynomial (Fin 3) R) * X 0 ^ 0 * X 1 ^ 2 * X 2 ^ 0 +
        C 1 * X 0 ^ 0 * X 1 ^ 0 * X 2 ^ 2 - C 1 * X 0 ^ 0 * X 1 ^ 0 * X 2 ^ 0 by simp,
    coeff_sub_apply, coeff_add_apply, coeff_C_mul_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
  simp [hm]

private lemma eq_zero_of_coeff_mul_spherePoly_eq_zero {R : Type*} [CommRing R]
    {h : MvPolynomial (Fin 3) R}
    (hc : ∀ m : Fin 3 →₀ ℕ, 2 ≤ m 0 → (h * spherePoly R).coeff m = 0) : h = 0 := by
  classical
  by_contra hne
  obtain ⟨m₀, hm₀_mem, hm₀_max⟩ :=
    h.support.exists_max_image (fun m : Fin 3 →₀ ℕ ↦ m 0) (support_nonempty.mpr hne)
  let m₁ : Fin 3 →₀ ℕ := m₀ + Finsupp.single 0 1 + Finsupp.single 0 1
  have hzero := hc m₁ (by simp [m₁])
  have hsplit : h * spherePoly R = h * X 0 * X 0 +
      h * ((X 1 : MvPolynomial (Fin 3) R) ^ 2 + X 2 ^ 2 - 1) := by rw [spherePoly_eq]; ring
  rw [hsplit, coeff_add_apply] at hzero
  have hlead : (h * X 0 * X 0).coeff m₁ = h.coeff m₀ := by dsimp [m₁]; rw [coeff_mul_X, coeff_mul_X]
  have htail : (h * ((X 1 : MvPolynomial (Fin 3) R) ^ 2 + X 2 ^ 2 - 1)).coeff m₁ = 0 := by
    rw [coeff_mul]; refine Finset.sum_eq_zero fun x hx ↦ ?_
    by_cases hx1 : x.1 ∈ h.support
    · have hle := hm₀_max x.1 hx1
      have hsum : x.1 0 + x.2 0 = m₀ 0 + 2 := by
        simpa [m₁, Nat.add_assoc] using
          congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) (Finset.mem_antidiagonal.mp hx)
      have hx2 : x.2 0 ≠ 0 := by omega
      rw [coeff_yz_eq_zero hx2, mul_zero]
    · rw [notMem_support_iff.mp hx1, zero_mul]
  rw [hlead, htail, add_zero] at hzero; exact (mem_support_iff.mp hm₀_mem) hzero

/-- Over every commutative ring $R$, `spherePoly R` divides `(affineAnsatzMatrix a).det - 1` if and
only if $a \in V(R)$ (`affineAnsatzSolutions R`). -/
theorem spherePoly_dvd_det_affineAnsatzMatrix_sub_one_iff {R : Type*} [CommRing R]
    {a : Fin 24 → R} :
    spherePoly R ∣ (affineAnsatzMatrix a).det - 1 ↔ a ∈ affineAnsatzSolutions R := by
  classical
  refine ⟨?_, fun ha ↦ ⟨affineAnsatzCofactor a, by
    linear_combination forall_affineAnsatzQuad_eq_zero_iff_det_eq.mp
      (mem_affineAnsatzSolutions_iff.mp ha)⟩⟩
  rintro ⟨q, hq⟩
  let Y : MvPolynomial (Fin 3) R := (X 1 : MvPolynomial (Fin 3) R) ^ 2 + X 2 ^ 2 - 1
  let L : MvPolynomial (Fin 3) R :=
    C (affineAnsatzQuad 0 a) * X 1 + C (affineAnsatzQuad 1 a) * X 2 + C (affineAnsatzQuad 2 a)
  let D : MvPolynomial (Fin 3) R :=
    (affineAnsatzMatrix a).det - (1 + affineAnsatzCofactor a * spherePoly R)
  have hD_def : D = (affineAnsatzMatrix a).det - (1 + affineAnsatzCofactor a * spherePoly R) := rfl
  have hY_def : Y = (X 1 : MvPolynomial (Fin 3) R) ^ 2 + X 2 ^ 2 - 1 := rfl
  have hD_eq : D - L * spherePoly R = (q - affineAnsatzCofactor a - L) * spherePoly R := by
    rw [hD_def]; linear_combination hq
  have hL_x0 (n : Fin 3 →₀ ℕ) (hn : n 0 ≠ 0) : L.coeff n = 0 := by
    have heq : L = (C (affineAnsatzQuad 0 a) : MvPolynomial (Fin 3) R) * X 0 ^ 0 * X 1 ^ 1 *
          X 2 ^ 0 + C (affineAnsatzQuad 1 a) * X 0 ^ 0 * X 1 ^ 0 * X 2 ^ 1 +
        C (affineAnsatzQuad 2 a) * X 0 ^ 0 * X 1 ^ 0 * X 2 ^ 0 := by simp [L]
    rw [heq, coeff_add_apply, coeff_add_apply, coeff_C_mul_X_pow, coeff_C_mul_X_pow,
      coeff_C_mul_X_pow]; simp [hn]
  have hD_deg (m : Fin 3 →₀ ℕ) (hm : 2 ≤ m 0) : (D - L * spherePoly R).coeff m = 0 := by
    let f (k : Fin 16) : MvPolynomial (Fin 3) R :=
      (C (affineAnsatzQuad k a) : MvPolynomial (Fin 3) R) * X 0 ^ (affineAnsatzExp k).1 *
        X 1 ^ (affineAnsatzExp k).2.1 * X 2 ^ (affineAnsatzExp k).2.2
    have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin 16 ↦ 3 ≤ k.1) f)
    rw [show Finset.univ.filter (fun k : Fin 16 ↦ ¬ 3 ≤ k.1) = {0, 1, 2} by decide] at hpart
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true,
      Finset.sum_insert, Finset.sum_singleton] at hpart
    have hrem : D - L * spherePoly R =
        (∑ k ∈ Finset.univ.filter (fun k : Fin 16 ↦ 3 ≤ k.1), f k) - L * Y := by
      rw [hD_def, det_affineAnsatzMatrix_sub_cofactor]
      change (∑ k : Fin 16, f k) - L * spherePoly R = _
      rw [← hpart, spherePoly_eq, hY_def]; simp [f, L, affineAnsatzExp]; ring
    rw [hrem, coeff_sub_apply, coeff_sum, coeff_mul, Finset.sum_eq_zero fun k hk ↦ by
      have hk3 : 3 ≤ k.1 := (Finset.mem_filter.mp hk).2
      have hlt : (affineAnsatzExp k).1 < 2 := by fin_cases k <;> simp_all [affineAnsatzExp]
      change ((C (affineAnsatzQuad k a) : MvPolynomial (Fin 3) R) * X 0 ^ (affineAnsatzExp k).1 *
        X 1 ^ (affineAnsatzExp k).2.1 * X 2 ^ (affineAnsatzExp k).2.2).coeff m = 0
      rw [coeff_C_mul_X_pow]; have hne : m 0 ≠ (affineAnsatzExp k).1 := by omega
      simp [hne], Finset.sum_eq_zero fun x hx ↦ by
      have h0 : x.1 0 + x.2 0 = m 0 :=
        congrArg (fun g : Fin 3 →₀ ℕ ↦ g 0) (Finset.mem_antidiagonal.mp hx)
      by_cases hx1 : x.1 0 = 0
      · have hx2 : x.2 0 ≠ 0 := by omega
        rw [hY_def, coeff_yz_eq_zero hx2, mul_zero]
      · rw [hL_x0 x.1 hx1, zero_mul], sub_zero]
  have hh0 := eq_zero_of_coeff_mul_spherePoly_eq_zero (R := R)
    (h := q - affineAnsatzCofactor a - L) fun m hm ↦ by rw [← hD_eq]; exact hD_deg m hm
  have hDL : D = L * spherePoly R := sub_eq_zero.mp (by rw [hD_eq, hh0, zero_mul])
  have hcoeffD_zero (n : Fin 3 →₀ ℕ)
      (hn : ∀ k : Fin 16, ¬ (n 0 = (affineAnsatzExp k).1 ∧ n 1 = (affineAnsatzExp k).2.1 ∧
        n 2 = (affineAnsatzExp k).2.2)) : D.coeff n = 0 := by
    rw [hD_def, det_affineAnsatzMatrix_sub_cofactor, coeff_sum]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [coeff_C_mul_X_pow]; simp [hn k]
  have hq2 : affineAnsatzQuad 2 a = 0 := by
    have h0 := congrArg (eval 0) hDL
    rw [show eval 0 D = 0 by
      rw [hD_def, det_affineAnsatzMatrix_sub_cofactor, map_sum]
      exact Finset.sum_eq_zero fun k _ ↦ by fin_cases k <;> simp [affineAnsatzExp],
      show eval 0 (L * spherePoly R) = -affineAnsatzQuad 2 a by
        simp only [L, map_mul, map_add, eval_spherePoly, eval_C, eval_X, Pi.zero_apply]; ring] at h0
    linear_combination h0
  let c0 : MvPolynomial (Fin 3) R := C (affineAnsatzQuad 0 a)
  let c1 : MvPolynomial (Fin 3) R := C (affineAnsatzQuad 1 a)
  have hL_red : L * spherePoly R = c0 * X 0 ^ 2 * X 1 ^ 1 * X 2 ^ 0 +
      c0 * X 0 ^ 0 * X 1 ^ 3 * X 2 ^ 0 + c0 * X 0 ^ 0 * X 1 ^ 1 * X 2 ^ 2 -
      c0 * X 0 ^ 0 * X 1 ^ 1 * X 2 ^ 0 + c1 * X 0 ^ 2 * X 1 ^ 0 * X 2 ^ 1 +
      c1 * X 0 ^ 0 * X 1 ^ 2 * X 2 ^ 1 + c1 * X 0 ^ 0 * X 1 ^ 0 * X 2 ^ 3 -
      c1 * X 0 ^ 0 * X 1 ^ 0 * X 2 ^ 1 := by
    dsimp [L, c0, c1]; rw [hq2, map_zero, add_zero, spherePoly_eq]
    simp only [pow_zero, pow_one, mul_one]; ring
  have hq0 : affineAnsatzQuad 0 a = 0 := by
    have h0 := hcoeffD_zero (Finsupp.single 1 3) (by
      simp only [Fin.isValue, ne_eq, zero_ne_one, not_false_eq_true, Finsupp.single_eq_of_ne,
        Finsupp.single_eq_same, Fin.reduceEq, not_and]; decide)
    rw [hDL, hL_red] at h0; dsimp only [c0, c1] at h0
    simp only [coeff_add_apply, coeff_sub_apply, coeff_C_mul_X_pow, Finsupp.single_apply,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, Nat.reduceEqDiff, and_self, and_false, false_and] at h0
    linear_combination h0
  have hq1 : affineAnsatzQuad 1 a = 0 := by
    have h0 := hcoeffD_zero (Finsupp.single 2 3) (by
      simp only [Fin.isValue, ne_eq, Fin.reduceEq, not_false_eq_true, Finsupp.single_eq_of_ne,
        Finsupp.single_eq_same, not_and]; decide)
    rw [hDL, hL_red] at h0; dsimp only [c0, c1] at h0
    simp only [coeff_add_apply, coeff_sub_apply, coeff_C_mul_X_pow, Finsupp.single_apply,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, Nat.reduceEqDiff, and_self, and_false] at h0
    linear_combination h0
  have hD0 : (affineAnsatzMatrix a).det - (1 + affineAnsatzCofactor a * spherePoly R) = 0 := by
    rw [← hD_def, hDL, show L = 0 by simp [L, hq0, hq1, hq2], zero_mul]
  exact mem_affineAnsatzSolutions_iff.mpr
    (forall_affineAnsatzQuad_eq_zero_iff_det_eq.mpr (sub_eq_zero.mp hD0))
/-- Any solution $a \in V(R)$ yields an explicit matrix in $\mathrm{SL}_3(R[x, y, z])$ with row
$0$ equal to `sphereCoordRow R` by projecting `affineAnsatzMatrix a` via `sphereQuotMk R`. -/
noncomputable def sl3OfAffineAnsatzSolution {R : Type*} [CommRing R] {a : Fin 24 → R}
    (ha : a ∈ affineAnsatzSolutions R) : Matrix.SpecialLinearGroup (Fin 3) (SphereCoordRing R) :=
  ⟨(affineAnsatzMatrix a).map (sphereQuotMk R), by
    change ((sphereQuotMk R).toRingHom.mapMatrix (affineAnsatzMatrix a)).det = 1
    rw [← RingHom.map_det]
    have hdet := forall_affineAnsatzQuad_eq_zero_iff_det_eq.mp (mem_affineAnsatzSolutions_iff.mp ha)
    change sphereQuotMk R (affineAnsatzMatrix a).det = 1
    rw [hdet, map_add, map_one, map_mul, sphereQuotMk_spherePoly, mul_zero, add_zero]⟩
@[simp] theorem coe_sl3OfAffineAnsatzSolution {R : Type*} [CommRing R] {a : Fin 24 → R}
    (ha : a ∈ affineAnsatzSolutions R) :
    (sl3OfAffineAnsatzSolution ha : Matrix (Fin 3) (Fin 3) (SphereCoordRing R)) =
      (affineAnsatzMatrix a).map (sphereQuotMk R) := by rfl
@[simp] theorem sl3OfAffineAnsatzSolution_row_zero {R : Type*} [CommRing R] {a : Fin 24 → R}
    (ha : a ∈ affineAnsatzSolutions R) :
    (sl3OfAffineAnsatzSolution ha : Matrix (Fin 3) (Fin 3) (SphereCoordRing R)) 0 =
      sphereCoordRow R := by ext j; fin_cases j <;> simp
/-- Over $\mathbb{R}$, $V(\mathbb{R}) = \emptyset$ because the real $2$-sphere admits no
$\mathrm{SL}_3(\mathbb{R}[x, y, z])$ completion of $(x, y, z)$. -/
theorem affineAnsatzSolutions_real_eq_empty : affineAnsatzSolutions ℝ = ∅ := by
  ext a; simp only [Set.mem_empty_iff_false, iff_false]
  exact fun ha ↦ not_exists_sl3_sphereCoordRow_real
    ⟨sl3OfAffineAnsatzSolution ha, sl3OfAffineAnsatzSolution_row_zero ha⟩
/-- Every $a \in V(R)$ satisfies $a_{11} a_{13} + a_9 a_{15} - a_3 a_{21} - a_1 a_{23} = 1$. -/
theorem affineAnsatz_const_rel_of_mem {R : Type*} [CommRing R] {a : Fin 24 → R}
    (ha : a ∈ affineAnsatzSolutions R) :
    a 11 * a 13 + a 9 * a 15 - a 3 * a 21 - a 1 * a 23 = 1 := by
  have h10 := mem_affineAnsatzSolutions_iff.mp ha 10; rwa [affineAnsatzQuad_ten, sub_eq_zero] at h10
/-- Over any nontrivial commutative ring $R$, every $a \in V(R)$ has at least one nonzero entry
among $a_3, a_{11}, a_{15}, a_{23}$. -/
theorem exists_const_entry_ne_zero_of_mem_affineAnsatzSolutions {R : Type*} [CommRing R]
    [Nontrivial R] {a : Fin 24 → R} (ha : a ∈ affineAnsatzSolutions R) :
    a 3 ≠ 0 ∨ a 11 ≠ 0 ∨ a 15 ≠ 0 ∨ a 23 ≠ 0 := by
  by_contra h; push Not at h; rcases h with ⟨h3, h11, h15, h23⟩
  have hrel := affineAnsatz_const_rel_of_mem ha; simp [h3, h11, h15, h23] at hrel
/-- Functoriality of $V(R)$ under any ring homomorphism $f : R \to+* S$. -/
theorem map_mem_affineAnsatzSolutions {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {a : Fin 24 → R} (ha : a ∈ affineAnsatzSolutions R) : (f ∘ a) ∈ affineAnsatzSolutions S :=
  mem_affineAnsatzSolutions_iff.mpr fun k ↦ by
    rw [← map_affineAnsatzQuad, mem_affineAnsatzSolutions_iff.mp ha k, map_zero]
/-- For every $a \in V(\mathbb{Z}_2)$, reduction via `PadicInt.toZMod : ℤ_[2] →+* ZMod 2` implies
that at least one of $a_3, a_{11}, a_{15}, a_{23}$ is a unit in $\mathbb{Z}_2$. -/
theorem isUnit_const_entry_of_mem_affineAnsatzSolutions_padicInt_two {a : Fin 24 → ℤ_[2]}
    (ha : a ∈ affineAnsatzSolutions ℤ_[2]) :
    IsUnit (a 3) ∨ IsUnit (a 11) ∨ IsUnit (a 15) ∨ IsUnit (a 23) := by
  have hunit (x : ℤ_[2]) (hx : PadicInt.toZMod x ≠ 0) : IsUnit x := by
    have hnot : x ∉ RingHom.ker (PadicInt.toZMod : ℤ_[2] →+* ZMod 2) := hx
    rw [PadicInt.ker_toZMod] at hnot; exact IsLocalRing.notMem_maximalIdeal.mp hnot
  rcases exists_const_entry_ne_zero_of_mem_affineAnsatzSolutions
      (map_mem_affineAnsatzSolutions (PadicInt.toZMod (p := 2)) ha) with h3 | h11 | h15 | h23
  · exact Or.inl (hunit _ h3)
  · exact Or.inr (Or.inl (hunit _ h11))
  · exact Or.inr (Or.inr (Or.inl (hunit _ h15)))
  · exact Or.inr (Or.inr (Or.inr (hunit _ h23)))

private lemma mem_solutions_iff_of_det_eq {R : Type*} [CommRing R] {a b : Fin 24 → R}
    (h : (affineAnsatzMatrix a).det = (affineAnsatzMatrix b).det) :
    a ∈ affineAnsatzSolutions R ↔ b ∈ affineAnsatzSolutions R := by
  rw [← spherePoly_dvd_det_affineAnsatzMatrix_sub_one_iff,
    ← spherePoly_dvd_det_affineAnsatzMatrix_sub_one_iff, h]

/-- Gauge transformation scaling row $1$ by $u \in R^\times$ and row $2$ by $u^{-1}$. -/
def scaleAnsatzRows {R : Type*} [CommRing R] (u : Rˣ) (a : Fin 24 → R) : Fin 24 → R :=
  fun i ↦ if i.1 < 12 then (u : R) * a i else (↑u⁻¹ : R) * a i

theorem scaleAnsatzRows_mem_affineAnsatzSolutions_iff {R : Type*} [CommRing R] (u : Rˣ)
    {a : Fin 24 → R} :
    scaleAnsatzRows u a ∈ affineAnsatzSolutions R ↔ a ∈ affineAnsatzSolutions R := by
  refine mem_solutions_iff_of_det_eq ?_
  let cu : MvPolynomial (Fin 3) R := C (u : R); let ci : MvPolynomial (Fin 3) R := C (↑u⁻¹ : R)
  have hmul : cu * ci = 1 := by dsimp [cu, ci]; rw [← map_mul, Units.mul_inv, map_one]
  let M₁ := (affineAnsatzMatrix a).updateRow 1 (cu • affineAnsatzMatrix a 1)
  have hmat : affineAnsatzMatrix (scaleAnsatzRows u a) = M₁.updateRow 2 (ci • M₁ 2) := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [M₁, cu, ci, scaleAnsatzRows, smul_eq_mul, map_mul] <;>
      ring
  rw [hmat, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, Matrix.det_updateRow_smul,
    Matrix.updateRow_eq_self, ← mul_assoc, mul_comm ci, hmul, one_mul]

/-- Gauge transformation subtracting $c$ times row $2$ from row $1$ in `affineAnsatzMatrix`. -/
def subRowTwoFromOne {R : Type*} [CommRing R] (c : R) (a : Fin 24 → R) : Fin 24 → R :=
  fun i ↦ if h : i.1 < 12 then a i - c * a ⟨i.1 + 12, by omega⟩ else a i

theorem subRowTwoFromOne_mem_affineAnsatzSolutions_iff {R : Type*} [CommRing R] (c : R)
    {a : Fin 24 → R} :
    subRowTwoFromOne c a ∈ affineAnsatzSolutions R ↔ a ∈ affineAnsatzSolutions R := by
  refine mem_solutions_iff_of_det_eq ?_
  rw [show affineAnsatzMatrix (subRowTwoFromOne c a) = (affineAnsatzMatrix a).updateRow 1
      (affineAnsatzMatrix a 1 + (C (-c) : MvPolynomial (Fin 3) R) • affineAnsatzMatrix a 2) by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [subRowTwoFromOne, smul_eq_mul, map_sub, map_mul] <;> ring,
    Matrix.det_updateRow_add_smul_self _ (by decide : (1 : Fin 3) ≠ 2)]

/-- Gauge transformation subtracting $a_0$ times row $0$ from row $1$ and $a_{12}$ times row $0$
from row $2$. -/
def elimAnsatzRowZero {R : Type*} [CommRing R] (a : Fin 24 → R) : Fin 24 → R :=
  fun i ↦ if i.1 = 0 then 0 else if i.1 = 5 then a 5 - a 0 else if i.1 = 10 then a 10 - a 0
    else if i.1 = 12 then 0 else if i.1 = 17 then a 17 - a 12 else if i.1 = 22 then a 22 - a 12
    else a i

theorem elimAnsatzRowZero_mem_affineAnsatzSolutions_iff {R : Type*} [CommRing R]
    {a : Fin 24 → R} :
    elimAnsatzRowZero a ∈ affineAnsatzSolutions R ↔ a ∈ affineAnsatzSolutions R := by
  refine mem_solutions_iff_of_det_eq ?_
  let M₁ := (affineAnsatzMatrix a).updateRow 1
    (affineAnsatzMatrix a 1 + (C (-a 0) : MvPolynomial (Fin 3) R) • affineAnsatzMatrix a 0)
  rw [show affineAnsatzMatrix (elimAnsatzRowZero a) =
      M₁.updateRow 2 (M₁ 2 + (C (-a 12) : MvPolynomial (Fin 3) R) • M₁ 0) by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [M₁, elimAnsatzRowZero, Matrix.vecHead, Matrix.vecTail, smul_eq_mul, map_sub] <;> ring,
    Matrix.det_updateRow_add_smul_self _ (by decide : (2 : Fin 3) ≠ 0),
    Matrix.det_updateRow_add_smul_self _ (by decide : (1 : Fin 3) ≠ 0)]

/-- Gauge transformation subtracting $c$ times row $1$ from row $2$ in `affineAnsatzMatrix`. -/
def subRowOneFromTwo {R : Type*} [CommRing R] (c : R) (a : Fin 24 → R) : Fin 24 → R :=
  fun i ↦ if h : 12 ≤ i.1 then a i - c * a ⟨i.1 - 12, by omega⟩ else a i

theorem subRowOneFromTwo_mem_affineAnsatzSolutions_iff {R : Type*} [CommRing R] (c : R)
    {a : Fin 24 → R} :
    subRowOneFromTwo c a ∈ affineAnsatzSolutions R ↔ a ∈ affineAnsatzSolutions R := by
  refine mem_solutions_iff_of_det_eq ?_
  rw [show affineAnsatzMatrix (subRowOneFromTwo c a) = (affineAnsatzMatrix a).updateRow 2
      (affineAnsatzMatrix a 2 + (C (-c) : MvPolynomial (Fin 3) R) • affineAnsatzMatrix a 1) by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [subRowOneFromTwo, smul_eq_mul, map_sub, map_mul] <;> ring,
    Matrix.det_updateRow_add_smul_self _ (by decide : (2 : Fin 3) ≠ 1)]

/-- Whenever $a \in V(R)$ has $a_{15} \in R^\times$, row operations produce $a' \in V(R)$ with
$(a'_0, a'_3, a'_{12}, a'_{15}) = (0, 0, 0, 1)$. -/
theorem exists_normalized_mem_affineAnsatzSolutions {R : Type*} [CommRing R] {a : Fin 24 → R}
    (ha : a ∈ affineAnsatzSolutions R) (hu : IsUnit (a 15)) :
    ∃ a' ∈ affineAnsatzSolutions R, a' 0 = 0 ∧ a' 3 = 0 ∧ a' 12 = 0 ∧ a' 15 = 1 := by
  let a₁ := scaleAnsatzRows hu.unit a; let a₂ := subRowTwoFromOne (a₁ 3) a₁
  have ha₁_15 : a₁ 15 = 1 := by
    change (if (15 : ℕ) < 12 then _ else (↑hu.unit⁻¹ : R) * a 15) = 1; simp [IsUnit.val_inv_mul]
  have ha₂_3 : a₂ 3 = 0 := by change a₁ 3 - a₁ 3 * a₁ 15 = 0; rw [ha₁_15, mul_one, sub_self]
  have ha₂_15 : a₂ 15 = 1 := by change (if h : (15 : ℕ) < 12 then _ else a₁ 15) = 1; simp [ha₁_15]
  exact ⟨elimAnsatzRowZero a₂, elimAnsatzRowZero_mem_affineAnsatzSolutions_iff.mpr
      ((subRowTwoFromOne_mem_affineAnsatzSolutions_iff _).mpr
        ((scaleAnsatzRows_mem_affineAnsatzSolutions_iff _).mpr ha)),
    by simp [elimAnsatzRowZero], by simp [elimAnsatzRowZero, ha₂_3],
    by simp [elimAnsatzRowZero], by simp [elimAnsatzRowZero, ha₂_15]⟩

/-- If $a \in V(R)$ has $(a_0, a_3, a_{12}, a_{15}) = (0, 0, 0, 1)$ and $a_1 \in R^\times$, one
finds $a' \in V(R)$ with $(a'_0, a'_3, a'_{12}, a'_{13}, a'_{15}) = (0, 0, 0, 0, 1)$. -/
theorem exists_fully_normalized_mem_affineAnsatzSolutions {R : Type*} [CommRing R]
    {a : Fin 24 → R} (ha : a ∈ affineAnsatzSolutions R) (h0 : a 0 = 0) (h3 : a 3 = 0)
    (h12 : a 12 = 0) (h15 : a 15 = 1) (hu1 : IsUnit (a 1)) :
    ∃ a' ∈ affineAnsatzSolutions R,
      a' 0 = 0 ∧ a' 3 = 0 ∧ a' 12 = 0 ∧ a' 13 = 0 ∧ a' 15 = 1 := by
  refine ⟨subRowOneFromTwo (a 13 * ↑hu1.unit⁻¹) a,
    (subRowOneFromTwo_mem_affineAnsatzSolutions_iff _).mpr ha,
    by simp [subRowOneFromTwo, h0], by simp [subRowOneFromTwo, h3], ?_, ?_, ?_⟩
  · change a 12 - a 13 * ↑hu1.unit⁻¹ * a 0 = 0; simp [h0, h12]
  · change a 13 - a 13 * ↑hu1.unit⁻¹ * a 1 = 0
    rw [mul_assoc, IsUnit.val_inv_mul, mul_one, sub_self]
  · change a 15 - a 13 * ↑hu1.unit⁻¹ * a 3 = 1; simp [h3, h15]

/-- Explicit $24$-coefficient tuple in $\mathbb{Z}_2^{24}$ obtained by pushing
`muellerSevenPolyMatrix` to $\mathbb{Z}_2[X_0, X_1, X_2]$ via `zsqrtdNegSevenToPadicIntTwo` and
scaling row $1$ by $5^{-1} \in \mathbb{Z}_2^\times$. -/
noncomputable def padicIntTwoAnsatzTuple : Fin 24 → ℤ_[2] :=
  let ω : ℤ_[2] := padicIntTwoSqrtNegSeven
  let u5 : ℤ_[2] := ↑isUnit_five_padicInt_two.unit⁻¹
  ![0, u5 * ω, -1, 0,
    u5 * (2 * ω), -(u5 * ω), u5 * 8, u5 * 3,
    -1, 1, u5 * (4 * ω), u5 * ω,
    0, 0, -6, 1,
    3 * ω, ω, 9, 1,
    -7, 1, 5 * ω, 0]

private lemma affineAnsatzMatrix_padicIntTwoAnsatzTuple :
    affineAnsatzMatrix padicIntTwoAnsatzTuple =
      (muellerSevenPolyMatrix.map (MvPolynomial.map zsqrtdNegSevenToPadicIntTwo)).updateRow 1
        ((C (↑isUnit_five_padicInt_two.unit⁻¹ : ℤ_[2]) : MvPolynomial (Fin 3) ℤ_[2]) •
          (muellerSevenPolyMatrix.map (MvPolynomial.map zsqrtdNegSevenToPadicIntTwo)) 1) := by
  have hCu5 : (C (↑isUnit_five_padicInt_two.unit⁻¹ : ℤ_[2]) : MvPolynomial (Fin 3) ℤ_[2]) * 5 =
      1 := by
    rw [show (5 : MvPolynomial (Fin 3) ℤ_[2]) = C 5 from (map_ofNat C 5).symm, ← map_mul,
      isUnit_five_padicInt_two.val_inv_mul, map_one]
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [padicIntTwoAnsatzTuple, muellerSevenPolyMatrix_def, smul_eq_mul, map_add, map_sub,
      map_mul, map_ofNat]
  · linear_combination X 2 * hCu5
  · linear_combination
  · linear_combination (X 0 - X 1) * hCu5

/-- The $2$-adic integer tuple `padicIntTwoAnsatzTuple` belongs to `affineAnsatzSolutions ℤ_[2]`.
-/
theorem padicIntTwoAnsatzTuple_mem : padicIntTwoAnsatzTuple ∈ affineAnsatzSolutions ℤ_[2] := by
  apply spherePoly_dvd_det_affineAnsatzMatrix_sub_one_iff.mp
  set f := MvPolynomial.map zsqrtdNegSevenToPadicIntTwo
  set u5 : ℤ_[2] := ↑isUnit_five_padicInt_two.unit⁻¹
  have hCu5 : (C u5 : MvPolynomial (Fin 3) ℤ_[2]) * 5 = 1 := by
    rw [show (5 : MvPolynomial (Fin 3) ℤ_[2]) = C 5 from (map_ofNat C 5).symm, ← map_mul,
      isUnit_five_padicInt_two.val_inv_mul, map_one]
  have hdet : (affineAnsatzMatrix padicIntTwoAnsatzTuple).det =
      C u5 * f muellerSevenPolyMatrix.det := by
    rw [affineAnsatzMatrix_padicIntTwoAnsatzTuple, Matrix.det_updateRow_smul,
      Matrix.updateRow_eq_self]
    congr 1
    exact (RingHom.map_det f muellerSevenPolyMatrix).symm
  obtain ⟨q, hq⟩ := spherePoly_dvd_det_muellerSevenPolyMatrix_sub_five
  have hmap_sp : f (spherePoly (ℤ√(-7))) = spherePoly ℤ_[2] := by
    simp [f, spherePoly_eq]
  have hfq : f muellerSevenPolyMatrix.det - 5 = spherePoly ℤ_[2] * f q := by
    have h1 := congrArg f hq
    simpa [map_sub, map_mul, map_ofNat, hmap_sp] using h1
  refine ⟨C u5 * f q, ?_⟩
  linear_combination hdet + C u5 * hfq + hCu5

/-- Entry `1` (`u5 * ω`) of `padicIntTwoAnsatzTuple` is a unit in $\mathbb{Z}_2$. -/
theorem isUnit_padicIntTwoAnsatzTuple_one : IsUnit (padicIntTwoAnsatzTuple 1) := by
  have hω_unit : IsUnit padicIntTwoSqrtNegSeven :=
    IsUnit.of_mul_eq_one (-padicIntTwoSqrtNegSeven * ↑isUnit_seven_padicInt_two.unit⁻¹) (by
      calc padicIntTwoSqrtNegSeven *
            (-padicIntTwoSqrtNegSeven * ↑isUnit_seven_padicInt_two.unit⁻¹)
          = (-padicIntTwoSqrtNegSeven ^ 2) * ↑isUnit_seven_padicInt_two.unit⁻¹ := by ring
        _ = 7 * ↑isUnit_seven_padicInt_two.unit⁻¹ := by rw [sq_padicIntTwoSqrtNegSeven]; ring
        _ = 1 := isUnit_seven_padicInt_two.mul_val_inv)
  exact (Units.isUnit _).mul hω_unit

/-- Projecting `affineAnsatzMatrix padicIntTwoAnsatzTuple` to $\mathrm{SL}_3(\mathbb{Z}_2[x, y, z])$
via `sl3OfAffineAnsatzSolution` recovers `padicIntTwoSL3` identically. -/
theorem sl3OfAffineAnsatzSolution_padicIntTwoAnsatzTuple :
    sl3OfAffineAnsatzSolution padicIntTwoAnsatzTuple_mem = padicIntTwoSL3 := by
  ext i j
  rw [coe_sl3OfAffineAnsatzSolution, coe_padicIntTwoSL3, Matrix.map_apply,
    affineAnsatzMatrix_padicIntTwoAnsatzTuple, scaleRowOne_apply]
  have hu5_eq : (↑isUnit_five_sphereCoordRing_padicInt_two.unit⁻¹ : SphereCoordRing ℤ_[2]) =
      algebraMap ℤ_[2] (SphereCoordRing ℤ_[2]) (↑isUnit_five_padicInt_two.unit⁻¹ : ℤ_[2]) := by
    apply isUnit_five_sphereCoordRing_padicInt_two.mul_left_inj.mp
    rw [isUnit_five_sphereCoordRing_padicInt_two.val_inv_mul,
      show (5 : SphereCoordRing ℤ_[2]) = algebraMap ℤ_[2] (SphereCoordRing ℤ_[2]) 5 from
        (map_ofNat _ 5).symm,
      ← map_mul, isUnit_five_padicInt_two.val_inv_mul, map_one]
  have hentry (r c : Fin 3) :
      sphereQuotMk ℤ_[2]
          (MvPolynomial.map zsqrtdNegSevenToPadicIntTwo (muellerSevenPolyMatrix r c)) =
        padicIntTwoMuellerMatrix r c := by
    rw [← sphereCoordMap_sphereQuotMk, padicIntTwoMuellerMatrix_apply,
      ← map_sphereQuotMk_muellerSevenPolyMatrix, Matrix.map_apply]
  by_cases hi : i = 1
  · subst hi
    simp only [Matrix.updateRow_self, Pi.smul_apply, smul_eq_mul, Matrix.map_apply, map_mul,
      sphereQuotMk_C, hentry, ↓reduceIte, hu5_eq]
  · simp only [Matrix.updateRow_ne hi, Matrix.map_apply, hentry, hi, ↓reduceIte]

/-- Joint intended-domain non-vacuity and bridge witness on $\mathbb{Z}_2$:
`padicIntTwoAnsatzTuple` lies in `affineAnsatzSolutions ℤ_[2]`, satisfies the full gauge
normalization $(a_0, a_3, a_{12}, a_{13}, a_{15}) = (0, 0, 0, 0, 1)$ together with the unit
conditions `IsUnit (a 15)` and `IsUnit (a 1)`, and induces `padicIntTwoSL3` in
$\mathrm{SL}_3(\mathbb{Z}_2[x, y, z])$. -/
theorem exists_padicInt_two_affineAnsatzSolutions_witness :
    ∃ a : Fin 24 → ℤ_[2], ∃ ha : a ∈ affineAnsatzSolutions ℤ_[2],
      a 0 = 0 ∧ a 3 = 0 ∧ a 12 = 0 ∧ a 13 = 0 ∧ a 15 = 1 ∧
      IsUnit (a 15) ∧ IsUnit (a 1) ∧
      sl3OfAffineAnsatzSolution ha = padicIntTwoSL3 :=
  ⟨padicIntTwoAnsatzTuple, padicIntTwoAnsatzTuple_mem, rfl, rfl, rfl, rfl, rfl,
    isUnit_one, isUnit_padicIntTwoAnsatzTuple_one,
    sl3OfAffineAnsatzSolution_padicIntTwoAnsatzTuple⟩

/-- The affine ansatz solution set `affineAnsatzSolutions ℤ_[2]` is nonempty. -/
theorem affineAnsatzSolutions_padicInt_two_nonempty :
    (affineAnsatzSolutions ℤ_[2]).Nonempty :=
  ⟨padicIntTwoAnsatzTuple, padicIntTwoAnsatzTuple_mem⟩

/-- The affine ansatz solution set `affineAnsatzSolutions ℚ_[2]` over the Stufe-$4$ field
$\mathbb{Q}_2$ is nonempty. -/
theorem affineAnsatzSolutions_padic_two_nonempty :
    (affineAnsatzSolutions ℚ_[2]).Nonempty :=
  ⟨algebraMap ℤ_[2] ℚ_[2] ∘ padicIntTwoAnsatzTuple,
    map_mem_affineAnsatzSolutions (algebraMap ℤ_[2] ℚ_[2]) padicIntTwoAnsatzTuple_mem⟩

end AffineAnsatz

/-! ### 3. Sum-of-five-squares polynomial `F(r, s, t, u)` and Stufe-`4` rational parameterization -/
section SumOfFiveSquares

/-- The $12$-term elimination polynomial $F(r, s, t, u)$ over a commutative ring $R$. -/
@[expose] def searchPolyF {R : Type*} [CommRing R] (r s t u : R) : R :=
  36 * r ^ 2 * s ^ 2 * t ^ 4 - 36 * r ^ 2 * s * t ^ 4 * u + 9 * r ^ 2 * t ^ 4 * u ^ 2 -
    12 * r ^ 2 * s * t ^ 2 * u ^ 3 + 6 * r ^ 2 * t ^ 2 * u ^ 4 + r ^ 2 * u ^ 6 +
    9 * r ^ 2 * t ^ 2 * u ^ 2 + 9 * r ^ 2 * u ^ 4 + 9 * s ^ 2 * t ^ 2 - 12 * s * t ^ 2 * u +
    4 * t ^ 2 * u ^ 2 + u ^ 4

/-- First summand polynomial $q_0(r, s, t, u) = u^2$. -/
@[expose] def searchQuad0 {R : Type*} [CommRing R] (_ _ _ u : R) : R := u ^ 2
/-- Second summand polynomial $q_1(r, s, t, u) = -3 s t + 2 t u$. -/
@[expose] def searchQuad1 {R : Type*} [CommRing R] (_ s t u : R) : R := -3 * s * t + 2 * t * u
/-- Third summand polynomial $q_2(r, s, t, u) = 3 r t u$. -/
@[expose] def searchQuad2 {R : Type*} [CommRing R] (r _ t u : R) : R := 3 * r * t * u
/-- Fourth summand polynomial $q_3(r, s, t, u) = 3 r u^2$. -/
@[expose] def searchQuad3 {R : Type*} [CommRing R] (r _ _ u : R) : R := 3 * r * u ^ 2
/-- Fifth summand polynomial $q_4(r, s, t, u) = 6 r s t^2 - 3 r t^2 u - r u^3$. -/
@[expose] def searchQuad4 {R : Type*} [CommRing R] (r s t u : R) : R :=
  6 * r * s * t ^ 2 - 3 * r * t ^ 2 * u - r * u ^ 3

/-- Exact sum-of-five-squares decomposition $F = q_0^2 + q_1^2 + q_2^2 + q_3^2 + q_4^2$. -/
theorem searchPolyF_eq_sum_five_sq {R : Type*} [CommRing R] (r s t u : R) :
    searchPolyF r s t u = searchQuad0 r s t u ^ 2 + searchQuad1 r s t u ^ 2 +
      searchQuad2 r s t u ^ 2 + searchQuad3 r s t u ^ 2 + searchQuad4 r s t u ^ 2 := by
  simp only [searchPolyF, searchQuad0, searchQuad1, searchQuad2, searchQuad3, searchQuad4]; ring

/-- Counterexample over $\mathbb{Q}$ to $q_0^2 + q_1^2 + q_2^2 + q_3^2 + q_4^4$. -/
theorem searchPolyF_ne_sum_with_fourth_pow_rat :
    searchPolyF (1 : ℚ) 0 0 2 ≠ searchQuad0 (1 : ℚ) 0 0 2 ^ 2 + searchQuad1 (1 : ℚ) 0 0 2 ^ 2 +
      searchQuad2 (1 : ℚ) 0 0 2 ^ 2 + searchQuad3 (1 : ℚ) 0 0 2 ^ 2 +
      searchQuad4 (1 : ℚ) 0 0 2 ^ 4 := by
  norm_num [searchPolyF, searchQuad0, searchQuad1, searchQuad2, searchQuad3, searchQuad4]

/-- Counterexample over $\mathbb{Q}_2$ to $q_0^2 + q_1^2 + q_2^2 + q_3^2 + q_4^4$. -/
theorem searchPolyF_ne_sum_with_fourth_pow_padic_two :
    searchPolyF (1 : ℚ_[2]) 0 0 2 ≠ searchQuad0 (1 : ℚ_[2]) 0 0 2 ^ 2 +
      searchQuad1 (1 : ℚ_[2]) 0 0 2 ^ 2 + searchQuad2 (1 : ℚ_[2]) 0 0 2 ^ 2 +
      searchQuad3 (1 : ℚ_[2]) 0 0 2 ^ 2 + searchQuad4 (1 : ℚ_[2]) 0 0 2 ^ 4 := by
  norm_num [searchPolyF, searchQuad0, searchQuad1, searchQuad2, searchQuad3, searchQuad4]

@[simp] theorem searchPolyF_zero_zero_zero_one (R : Type*) [CommRing R] :
    searchPolyF (0 : R) 0 0 1 = 1 := by simp [searchPolyF]
@[simp] theorem searchPolyF_zero_zero_one_zero (R : Type*) [CommRing R] :
    searchPolyF (0 : R) 0 1 0 = 0 := by simp [searchPolyF]

/-- On $\mathbb{R}^4$, `searchPolyF r s t u` is everywhere nonnegative. -/
theorem searchPolyF_real_nonneg (r s t u : ℝ) : 0 ≤ searchPolyF r s t u := by
  rw [searchPolyF_eq_sum_five_sq]; positivity
/-- On $\mathbb{R}^4$, `searchPolyF r s t u` is strictly positive whenever $u \ne 0$. -/
theorem searchPolyF_real_pos_of_u_ne_zero {r s t u : ℝ} (hu : u ≠ 0) :
    0 < searchPolyF r s t u := by
  rw [searchPolyF_eq_sum_five_sq, searchQuad0]
  have hu4 : 0 < (u ^ 2) ^ 2 := by positivity
  have hrest : 0 ≤ searchQuad1 r s t u ^ 2 + searchQuad2 r s t u ^ 2 +
      searchQuad3 r s t u ^ 2 + searchQuad4 r s t u ^ 2 := by positivity
  linarith

/-- Exact real zero locus of `searchPolyF`: $F(r, s, t, u) = 0 \iff u = 0 \land s t = 0$. -/
theorem searchPolyF_real_eq_zero_iff (r s t u : ℝ) :
    searchPolyF r s t u = 0 ↔ u = 0 ∧ s * t = 0 := by
  refine ⟨fun h0 ↦ ?_, fun ⟨h0, hst⟩ ↦ ?_⟩
  · have hu0 : u = 0 := by
      by_contra hne; exact (ne_of_gt (searchPolyF_real_pos_of_u_ne_zero hne)) h0
    rw [searchPolyF_eq_sum_five_sq] at h0
    simp only [hu0, searchQuad0, searchQuad1, searchQuad2, searchQuad3, searchQuad4, mul_zero,
      add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h0
    have hq1 : (-3 * s * t) ^ 2 = 0 := by
      have := sq_nonneg (-3 * s * t); have := sq_nonneg (6 * r * s * t ^ 2); linarith
    have hlin : -3 * (s * t) = 0 := by linear_combination sq_eq_zero_iff.mp hq1
    exact ⟨hu0, by linarith⟩
  · subst h0; rw [searchPolyF_eq_sum_five_sq]
    simp only [searchQuad0, searchQuad1, searchQuad2, searchQuad3, searchQuad4, mul_zero,
      add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    rw [show -3 * s * t = -3 * (s * t) by ring,
      show 6 * r * s * t ^ 2 = 6 * r * t * (s * t) by ring, hst]; ring

/-- Over any field $K$, when $u \ne 0$, `searchPolyF r s t u = 0` iff
$(q_1 / q_0)^2 + (q_2 / q_0)^2 + (q_3 / q_0)^2 + (q_4 / q_0)^2 = -1$. -/
theorem searchPolyF_eq_zero_iff_sum_four_sq_eq_neg_one {K : Type*} [Field K] {r s t u : K}
    (hu : u ≠ 0) : searchPolyF r s t u = 0 ↔ (searchQuad1 r s t u / searchQuad0 r s t u) ^ 2 +
      (searchQuad2 r s t u / searchQuad0 r s t u) ^ 2 +
      (searchQuad3 r s t u / searchQuad0 r s t u) ^ 2 +
      (searchQuad4 r s t u / searchQuad0 r s t u) ^ 2 = -1 := by
  have hq0 : searchQuad0 r s t u ≠ 0 := pow_ne_zero 2 hu; rw [searchPolyF_eq_sum_five_sq]
  exact ⟨fun hF ↦ by field_simp [hq0]; linear_combination hF,
    fun hdiv ↦ by field_simp [hq0] at hdiv; linear_combination hdiv⟩

/-- Rational parameterization coordinate $r(a, b, c, d) = c / 3$. -/
@[expose] def searchParamR {K : Type*} [Field K] (_ _ c _ : K) : K := c / 3
/-- Coordinate $s(a, b, c, d) = (a c^2 d - 2 b c d) / (2 a b^2 c - b^3 + b c^2)$. -/
@[expose] def searchParamS {K : Type*} [Field K] (a b c d : K) : K :=
  (a * c ^ 2 * d - 2 * b * c * d) / (2 * a * b ^ 2 * c - b ^ 3 + b * c ^ 2)
/-- Coordinate $t(a, b, c, d) = (-3 b d) / (2 a b c - b^2 + c^2)$. -/
@[expose] def searchParamT {K : Type*} [Field K] (a b c d : K) : K :=
  (-3 * b * d) / (2 * a * b * c - b ^ 2 + c ^ 2)
/-- Coordinate $u(a, b, c, d) = (-3 c d) / (2 a b c - b^2 + c^2)$. -/
@[expose] def searchParamU {K : Type*} [Field K] (a b c d : K) : K :=
  (-3 * c * d) / (2 * a * b * c - b ^ 2 + c ^ 2)
/-- Non-vanishing of the denominator of `searchParamS`. -/
theorem searchParamS_den_ne_zero {K : Type*} [Field K] {a b c : K} (hb : b ≠ 0)
    (hden : 2 * a * b * c - b ^ 2 + c ^ 2 ≠ 0) : 2 * a * b ^ 2 * c - b ^ 3 + b * c ^ 2 ≠ 0 := by
  rw [show 2 * a * b ^ 2 * c - b ^ 3 + b * c ^ 2 = b * (2 * a * b * c - b ^ 2 + c ^ 2) by ring]
  exact mul_ne_zero hb hden

private lemma searchParamS_factored {K : Type*} [Field K] (a b c d : K) :
    searchParamS a b c d =
      (a * c ^ 2 * d - 2 * b * c * d) / (b * (2 * a * b * c - b ^ 2 + c ^ 2)) := by
  rw [searchParamS]; congr 1; ring
/-- Under `b ≠ 0`, $q_1(r, s, t, u) = a \, q_0(r, s, t, u)$. -/
theorem searchQuad1_searchParam {K : Type*} [Field K] {a b c d : K} (hb : b ≠ 0) :
    searchQuad1 (searchParamR a b c d) (searchParamS a b c d) (searchParamT a b c d)
      (searchParamU a b c d) = a * searchQuad0 (searchParamR a b c d) (searchParamS a b c d)
      (searchParamT a b c d) (searchParamU a b c d) := by
  rw [searchQuad1, searchQuad0, searchParamS_factored, searchParamT, searchParamU]
  by_cases hden : 2 * a * b * c - b ^ 2 + c ^ 2 = 0
  · simp [hden]
  · field_simp [hb]; ring
/-- Under `(3 : K) ≠ 0`, $q_2(r, s, t, u) = b \, q_0(r, s, t, u)$. -/
theorem searchQuad2_searchParam {K : Type*} [Field K] {a b c d : K} (h3 : (3 : K) ≠ 0) :
    searchQuad2 (searchParamR a b c d) (searchParamS a b c d) (searchParamT a b c d)
      (searchParamU a b c d) = b * searchQuad0 (searchParamR a b c d) (searchParamS a b c d)
      (searchParamT a b c d) (searchParamU a b c d) := by
  simp only [searchQuad2, searchQuad0, searchParamR, searchParamT, searchParamU]
  by_cases hden : 2 * a * b * c - b ^ 2 + c ^ 2 = 0
  · simp [hden]
  · field_simp [h3]
/-- Under `(3 : K) ≠ 0`, $q_3(r, s, t, u) = c \, q_0(r, s, t, u)$. -/
theorem searchQuad3_searchParam {K : Type*} [Field K] {a b c d : K} (h3 : (3 : K) ≠ 0) :
    searchQuad3 (searchParamR a b c d) (searchParamS a b c d) (searchParamT a b c d)
      (searchParamU a b c d) = c * searchQuad0 (searchParamR a b c d) (searchParamS a b c d)
      (searchParamT a b c d) (searchParamU a b c d) := by
  simp only [searchQuad3, searchQuad0, searchParamR]; field_simp [h3]

/-- Under `(3 : K) ≠ 0` and `2 * a * b * c - b ^ 2 + c ^ 2 ≠ 0`,
$q_4(r, s, t, u) = d \, q_0(r, s, t, u)$. -/
theorem searchQuad4_searchParam {K : Type*} [Field K] {a b c d : K} (h3 : (3 : K) ≠ 0)
    (hden : 2 * a * b * c - b ^ 2 + c ^ 2 ≠ 0) :
    searchQuad4 (searchParamR a b c d) (searchParamS a b c d) (searchParamT a b c d)
      (searchParamU a b c d) = d * searchQuad0 (searchParamR a b c d) (searchParamS a b c d)
      (searchParamT a b c d) (searchParamU a b c d) := by
  rw [searchQuad4, searchQuad0, searchParamR, searchParamS_factored, searchParamT, searchParamU]
  set den := 2 * a * b * c - b ^ 2 + c ^ 2 with hden_def
  have hden_ne : den ≠ 0 := hden; field_simp [h3, hden_ne]; rw [hden_def]; ring

/-- Whenever $a^2 + b^2 + c^2 + d^2 = -1$ with $(3 : K) \ne 0$, $b \ne 0$, and
$2 a b c - b^2 + c^2 \ne 0$, `(searchParamR, searchParamS, searchParamT, searchParamU)`
annihilates `searchPolyF`. -/
theorem searchPolyF_searchParam_eq_zero {K : Type*} [Field K] {a b c d : K} (h3 : (3 : K) ≠ 0)
    (hb : b ≠ 0) (hden : 2 * a * b * c - b ^ 2 + c ^ 2 ≠ 0)
    (habcd : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = -1) :
    searchPolyF (searchParamR a b c d) (searchParamS a b c d) (searchParamT a b c d)
      (searchParamU a b c d) = 0 := by
  rw [searchPolyF_eq_sum_five_sq, searchQuad1_searchParam hb, searchQuad2_searchParam h3,
    searchQuad3_searchParam h3, searchQuad4_searchParam h3 hden]
  set q₀ := searchQuad0 (searchParamR a b c d) (searchParamS a b c d) (searchParamT a b c d)
    (searchParamU a b c d)
  linear_combination q₀ ^ 2 * habcd

/-- Non-degeneracy of `searchParamU`. -/
theorem searchParamU_ne_zero {K : Type*} [Field K] {a b c d : K} (h3 : (3 : K) ≠ 0)
    (hc : c ≠ 0) (hd : d ≠ 0) (hden : 2 * a * b * c - b ^ 2 + c ^ 2 ≠ 0) :
    searchParamU a b c d ≠ 0 :=
  div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h3) hc) hd) hden

/-- Intended-domain non-vacuity witness on the Stufe-$4$ field $\mathbb{Q}_2$. -/
theorem exists_padic_two_searchParam_witness :
    ∃ a b c d : ℚ_[2], b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧ 2 * a * b * c - b ^ 2 + c ^ 2 ≠ 0 ∧
      a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = -1 ∧ searchParamU a b c d ≠ 0 ∧
      searchPolyF (searchParamR a b c d) (searchParamS a b c d) (searchParamT a b c d)
        (searchParamU a b c d) = 0 := by
  let ω : ℚ_[2] := padicTwoSqrtNegSeven
  have hω_sq : ω ^ 2 = -7 := sq_padicTwoSqrtNegSeven
  have hω_ne : ω ≠ 0 := fun h0 ↦ by rw [h0, zero_pow two_ne_zero] at hω_sq; norm_num at hω_sq
  let a : ℚ_[2] := 2 / ω; let b : ℚ_[2] := 1 / ω; have hb : b ≠ 0 := one_div_ne_zero hω_ne
  have hden : 2 * a * b * b - b ^ 2 + b ^ 2 ≠ 0 := by
    convert (div_ne_zero (by norm_num) (pow_ne_zero 3 hω_ne) : (4 : ℚ_[2]) / ω ^ 3 ≠ 0) using 1
    dsimp [a, b]; field_simp [hω_ne]; ring
  have habcd : a ^ 2 + b ^ 2 + b ^ 2 + b ^ 2 = -1 := by
    dsimp [a, b]; field_simp [hω_ne]; rw [hω_sq]; norm_num
  have h3 : (3 : ℚ_[2]) ≠ 0 := by norm_num
  exact ⟨a, b, b, b, hb, hb, hb, hden, habcd, searchParamU_ne_zero h3 hb hb hden,
    searchPolyF_searchParam_eq_zero h3 hb hden habcd⟩

end SumOfFiveSquares

end Papers.arxiv_2605_15452
