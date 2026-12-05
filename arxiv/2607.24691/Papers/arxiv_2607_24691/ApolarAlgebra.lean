module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Matić, Radoš Radoičić, "A
   computer-assisted proof of Kuperberg's six-cylinder conjecture", arXiv:2607.24691,
   https://arxiv.org/abs/2607.24691. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import TauCeti.RingTheory.MvPolynomial.Harmonic
public import PaperLib.Algebra.Quaternion.AttitudeRotation
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Quaternion Rotation Polynomials, Linear Substitution, and Apolar Inner Product

Polynomial realization of the Hamilton rotation matrix `quatRotPoly`, Hamilton multiplication
polynomials `quatMulPoly`, linear change of variables `linSubst` on `MvPolynomial (Fin 3) R`,
Laplacian equivariance, and orthogonal invariance of the apolar inner product `apolarInner`.

## Main declarations

* `Papers.arxiv_2607_24691.quatRotPoly`, `quatMulPoly`, `quatLeftEmb`, `quatRightEmb`:
  polynomial Hamilton rotation matrix and Hamilton product polynomials, with evaluation
  (`eval_quatRotPoly`), homogeneity, orthogonality, and composition identities.
* `Papers.arxiv_2607_24691.linSubst`, `pderiv_linSubst`, `laplacian_linSubst`:
  linear substitution on three-variable polynomials, chain rule, and Laplacian equivariance.
* `Papers.arxiv_2607_24691.apolarInner`, `apolarInner_rec`, `apolarInner_linSubst`:
  apolar inner product, derivative recurrence, and scaled orthogonal invariance.

## Source correspondence

* `cylindersKuperberg.tex` (`arXiv:2607.24691`):
  - Section 5.1: polynomial Hamilton rotation matrix and
    multiplicativity under quaternion multiplication.
  - Section 8.2–8.3: orthogonal action of `SO(3)` on homogeneous
    harmonic polynomials in three variables.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_24691

open scoped Matrix Quaternion

/-! ### 1. Quaternion Polynomial Matrix & Hamilton Product -/

/-- The `3 × 3` Hamilton rotation matrix as homogeneous quadratic polynomials in
`MvPolynomial (Fin 4) ℚ`. -/
noncomputable def quatRotPoly : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 4) ℚ) :=
  let q0 : MvPolynomial (Fin 4) ℚ := MvPolynomial.X 0
  let q1 : MvPolynomial (Fin 4) ℚ := MvPolynomial.X 1
  let q2 : MvPolynomial (Fin 4) ℚ := MvPolynomial.X 2
  let q3 : MvPolynomial (Fin 4) ℚ := MvPolynomial.X 3
  Matrix.of
    ![![q0 ^ 2 + q1 ^ 2 - q2 ^ 2 - q3 ^ 2,
        2 * (q1 * q2 - q0 * q3),
        2 * (q1 * q3 + q0 * q2)],
      ![2 * (q1 * q2 + q0 * q3),
        q0 ^ 2 - q1 ^ 2 + q2 ^ 2 - q3 ^ 2,
        2 * (q2 * q3 - q0 * q1)],
      ![2 * (q1 * q3 - q0 * q2),
        2 * (q2 * q3 + q0 * q1),
        q0 ^ 2 - q1 ^ 2 - q2 ^ 2 + q3 ^ 2]]

theorem quatRotPoly_def :
    quatRotPoly =
      Matrix.of
        ![![MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 -
              MvPolynomial.X 2 ^ 2 - MvPolynomial.X 3 ^ 2,
            2 * (MvPolynomial.X 1 * MvPolynomial.X 2 - MvPolynomial.X 0 * MvPolynomial.X 3),
            2 * (MvPolynomial.X 1 * MvPolynomial.X 3 + MvPolynomial.X 0 * MvPolynomial.X 2)],
          ![2 * (MvPolynomial.X 1 * MvPolynomial.X 2 + MvPolynomial.X 0 * MvPolynomial.X 3),
            MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 +
              MvPolynomial.X 2 ^ 2 - MvPolynomial.X 3 ^ 2,
            2 * (MvPolynomial.X 2 * MvPolynomial.X 3 - MvPolynomial.X 0 * MvPolynomial.X 1)],
          ![2 * (MvPolynomial.X 1 * MvPolynomial.X 3 - MvPolynomial.X 0 * MvPolynomial.X 2),
            2 * (MvPolynomial.X 2 * MvPolynomial.X 3 + MvPolynomial.X 0 * MvPolynomial.X 1),
            MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 -
              MvPolynomial.X 2 ^ 2 + MvPolynomial.X 3 ^ 2]] := by
  rw [quatRotPoly]

@[simp] theorem quatRotPoly_zero_zero :
    quatRotPoly 0 0 = MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 -
      MvPolynomial.X 2 ^ 2 - MvPolynomial.X 3 ^ 2 := by rw [quatRotPoly_def]; rfl
@[simp] theorem quatRotPoly_zero_one :
    quatRotPoly 0 1 = 2 * (MvPolynomial.X 1 * MvPolynomial.X 2 -
      MvPolynomial.X 0 * MvPolynomial.X 3) := by rw [quatRotPoly_def]; rfl
@[simp] theorem quatRotPoly_zero_two :
    quatRotPoly 0 2 = 2 * (MvPolynomial.X 1 * MvPolynomial.X 3 +
      MvPolynomial.X 0 * MvPolynomial.X 2) := by rw [quatRotPoly_def]; rfl
@[simp] theorem quatRotPoly_one_zero :
    quatRotPoly 1 0 = 2 * (MvPolynomial.X 1 * MvPolynomial.X 2 +
      MvPolynomial.X 0 * MvPolynomial.X 3) := by rw [quatRotPoly_def]; rfl
@[simp] theorem quatRotPoly_one_one :
    quatRotPoly 1 1 = MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 +
      MvPolynomial.X 2 ^ 2 - MvPolynomial.X 3 ^ 2 := by rw [quatRotPoly_def]; rfl
@[simp] theorem quatRotPoly_one_two :
    quatRotPoly 1 2 = 2 * (MvPolynomial.X 2 * MvPolynomial.X 3 -
      MvPolynomial.X 0 * MvPolynomial.X 1) := by rw [quatRotPoly_def]; rfl
@[simp] theorem quatRotPoly_two_zero :
    quatRotPoly 2 0 = 2 * (MvPolynomial.X 1 * MvPolynomial.X 3 -
      MvPolynomial.X 0 * MvPolynomial.X 2) := by rw [quatRotPoly_def]; rfl
@[simp] theorem quatRotPoly_two_one :
    quatRotPoly 2 1 = 2 * (MvPolynomial.X 2 * MvPolynomial.X 3 +
      MvPolynomial.X 0 * MvPolynomial.X 1) := by rw [quatRotPoly_def]; rfl
@[simp] theorem quatRotPoly_two_two :
    quatRotPoly 2 2 = MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 -
      MvPolynomial.X 2 ^ 2 + MvPolynomial.X 3 ^ 2 := by rw [quatRotPoly_def]; rfl

/-- Evaluating `quatRotPoly` at the coordinates of a real quaternion `q` yields
`Quaternion.rotMatrix q`. -/
theorem eval_quatRotPoly_entry (q : ℍ[ℝ]) (i j : Fin 3) :
    MvPolynomial.eval ![q.re, q.imI, q.imJ, q.imK]
      (MvPolynomial.map (algebraMap ℚ ℝ) (quatRotPoly i j)) =
      Quaternion.rotMatrix q i j := by
  fin_cases i <;> fin_cases j <;> simp

/-- Matrix-level evaluation identity between `quatRotPoly` and `Quaternion.rotMatrix`. -/
theorem eval_quatRotPoly (q : ℍ[ℝ]) :
    quatRotPoly.map (fun p ↦ MvPolynomial.eval ![q.re, q.imI, q.imJ, q.imK]
      (MvPolynomial.map (algebraMap ℚ ℝ) p)) = Quaternion.rotMatrix q := by
  ext i j
  exact eval_quatRotPoly_entry q i j

/-- Every entry of `quatRotPoly` is homogeneous of degree `2`. -/
theorem quatRotPoly_isHomogeneous (i j : Fin 3) : (quatRotPoly i j).IsHomogeneous 2 := by
  have hx (k : Fin 4) : (MvPolynomial.X k : MvPolynomial (Fin 4) ℚ).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X ℚ k
  have hsq (k : Fin 4) : ((MvPolynomial.X k : MvPolynomial (Fin 4) ℚ) ^ 2).IsHomogeneous 2 :=
    (hx k).pow 2
  have hmul (a b : Fin 4) :
      ((MvPolynomial.X a : MvPolynomial (Fin 4) ℚ) * MvPolynomial.X b).IsHomogeneous 2 :=
    (hx a).mul (hx b)
  have h2 {p : MvPolynomial (Fin 4) ℚ} (hp : p.IsHomogeneous 2) : (2 * p).IsHomogeneous 2 := by
    have h := (MvPolynomial.isHomogeneous_C (Fin 4) (2 : ℚ)).mul hp
    simpa [map_ofNat] using h
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    quatRotPoly_zero_zero, quatRotPoly_zero_one, quatRotPoly_zero_two,
    quatRotPoly_one_zero, quatRotPoly_one_one, quatRotPoly_one_two,
    quatRotPoly_two_zero, quatRotPoly_two_one, quatRotPoly_two_two]
  · exact (((hsq 0).add (hsq 1)).sub (hsq 2)).sub (hsq 3)
  · exact h2 ((hmul 1 2).sub (hmul 0 3))
  · exact h2 ((hmul 1 3).add (hmul 0 2))
  · exact h2 ((hmul 1 2).add (hmul 0 3))
  · exact (((hsq 0).sub (hsq 1)).add (hsq 2)).sub (hsq 3)
  · exact h2 ((hmul 2 3).sub (hmul 0 1))
  · exact h2 ((hmul 1 3).sub (hmul 0 2))
  · exact h2 ((hmul 2 3).add (hmul 0 1))
  · exact (((hsq 0).sub (hsq 1)).sub (hsq 2)).add (hsq 3)

/-- Hamilton product polynomials `(p * q)_i` in `MvPolynomial (Fin 8) ℚ` for
`p = (X 0, X 1, X 2, X 3)` and `q = (X 4, X 5, X 6, X 7)`. -/
noncomputable def quatMulPoly (i : Fin 4) : MvPolynomial (Fin 8) ℚ :=
  let p0 : MvPolynomial (Fin 8) ℚ := MvPolynomial.X 0
  let p1 : MvPolynomial (Fin 8) ℚ := MvPolynomial.X 1
  let p2 : MvPolynomial (Fin 8) ℚ := MvPolynomial.X 2
  let p3 : MvPolynomial (Fin 8) ℚ := MvPolynomial.X 3
  let q0 : MvPolynomial (Fin 8) ℚ := MvPolynomial.X 4
  let q1 : MvPolynomial (Fin 8) ℚ := MvPolynomial.X 5
  let q2 : MvPolynomial (Fin 8) ℚ := MvPolynomial.X 6
  let q3 : MvPolynomial (Fin 8) ℚ := MvPolynomial.X 7
  ![p0 * q0 - p1 * q1 - p2 * q2 - p3 * q3,
    p0 * q1 + p1 * q0 + p2 * q3 - p3 * q2,
    p0 * q2 - p1 * q3 + p2 * q0 + p3 * q1,
    p0 * q3 + p1 * q2 - p2 * q1 + p3 * q0] i

theorem quatMulPoly_def (i : Fin 4) :
    quatMulPoly i =
      ![MvPolynomial.X 0 * MvPolynomial.X 4 - MvPolynomial.X 1 * MvPolynomial.X 5 -
          MvPolynomial.X 2 * MvPolynomial.X 6 - MvPolynomial.X 3 * MvPolynomial.X 7,
        MvPolynomial.X 0 * MvPolynomial.X 5 + MvPolynomial.X 1 * MvPolynomial.X 4 +
          MvPolynomial.X 2 * MvPolynomial.X 7 - MvPolynomial.X 3 * MvPolynomial.X 6,
        MvPolynomial.X 0 * MvPolynomial.X 6 - MvPolynomial.X 1 * MvPolynomial.X 7 +
          MvPolynomial.X 2 * MvPolynomial.X 4 + MvPolynomial.X 3 * MvPolynomial.X 5,
        MvPolynomial.X 0 * MvPolynomial.X 7 + MvPolynomial.X 1 * MvPolynomial.X 6 -
          MvPolynomial.X 2 * MvPolynomial.X 5 + MvPolynomial.X 3 * MvPolynomial.X 4] i := by
  rw [quatMulPoly]

@[simp] theorem quatMulPoly_zero :
    quatMulPoly 0 = MvPolynomial.X 0 * MvPolynomial.X 4 - MvPolynomial.X 1 * MvPolynomial.X 5 -
      MvPolynomial.X 2 * MvPolynomial.X 6 - MvPolynomial.X 3 * MvPolynomial.X 7 := by
  rw [quatMulPoly_def]; rfl
@[simp] theorem quatMulPoly_one :
    quatMulPoly 1 = MvPolynomial.X 0 * MvPolynomial.X 5 + MvPolynomial.X 1 * MvPolynomial.X 4 +
      MvPolynomial.X 2 * MvPolynomial.X 7 - MvPolynomial.X 3 * MvPolynomial.X 6 := by
  rw [quatMulPoly_def]; rfl
@[simp] theorem quatMulPoly_two :
    quatMulPoly 2 = MvPolynomial.X 0 * MvPolynomial.X 6 - MvPolynomial.X 1 * MvPolynomial.X 7 +
      MvPolynomial.X 2 * MvPolynomial.X 4 + MvPolynomial.X 3 * MvPolynomial.X 5 := by
  rw [quatMulPoly_def]; rfl
@[simp] theorem quatMulPoly_three :
    quatMulPoly 3 = MvPolynomial.X 0 * MvPolynomial.X 7 + MvPolynomial.X 1 * MvPolynomial.X 6 -
      MvPolynomial.X 2 * MvPolynomial.X 5 + MvPolynomial.X 3 * MvPolynomial.X 4 := by
  rw [quatMulPoly_def]; rfl

/-- Embedding of the first quaternion coordinates `p₀..p₃` into `MvPolynomial (Fin 8) R`. -/
noncomputable def quatLeftEmb (R : Type*) [CommSemiring R] (i : Fin 4) : MvPolynomial (Fin 8) R :=
  MvPolynomial.X ⟨i.1, by omega⟩

/-- Embedding of the second quaternion coordinates `q₀..q₃` into `MvPolynomial (Fin 8) R`. -/
noncomputable def quatRightEmb (R : Type*) [CommSemiring R] (i : Fin 4) : MvPolynomial (Fin 8) R :=
  MvPolynomial.X ⟨i.1 + 4, by omega⟩

theorem quatLeftEmb_def (R : Type*) [CommSemiring R] (i : Fin 4) :
    quatLeftEmb R i = MvPolynomial.X ⟨i.1, by omega⟩ := by rw [quatLeftEmb]

theorem quatRightEmb_def (R : Type*) [CommSemiring R] (i : Fin 4) :
    quatRightEmb R i = MvPolynomial.X ⟨i.1 + 4, by omega⟩ := by rw [quatRightEmb]

@[simp] theorem quatLeftEmb_apply (R : Type*) [CommSemiring R] (i : Fin 4) :
    quatLeftEmb R i = MvPolynomial.X ⟨i.1, by omega⟩ := quatLeftEmb_def R i

@[simp] theorem quatRightEmb_apply (R : Type*) [CommSemiring R] (i : Fin 4) :
    quatRightEmb R i = MvPolynomial.X ⟨i.1 + 4, by omega⟩ := quatRightEmb_def R i

/-- Left orthogonality of the polynomial Hamilton rotation matrix:
`quatRotPolyᵀ * quatRotPoly = (normSq (Fin 4) ℚ) ^ 2 • 1`. -/
theorem quatRotPoly_transpose_mul_self :
    quatRotPolyᵀ * quatRotPoly = (MvPolynomial.normSq (Fin 4) ℚ) ^ 2 • 1 := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, MvPolynomial.normSq_def, Fin.sum_univ_four] <;>
    ring

/-- Right orthogonality of the polynomial Hamilton rotation matrix:
`quatRotPoly * quatRotPolyᵀ = (normSq (Fin 4) ℚ) ^ 2 • 1`. -/
theorem quatRotPoly_mul_transpose_self :
    quatRotPoly * quatRotPolyᵀ = (MvPolynomial.normSq (Fin 4) ℚ) ^ 2 • 1 := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, MvPolynomial.normSq_def, Fin.sum_univ_four] <;>
    ring

/-- Polynomial multiplicativity of `quatRotPoly` under the Hamilton product `quatMulPoly`. -/
theorem quatRotPoly_comp_mul :
    quatRotPoly.map (MvPolynomial.aeval quatMulPoly) =
      quatRotPoly.map (MvPolynomial.aeval (quatLeftEmb ℚ)) *
        quatRotPoly.map (MvPolynomial.aeval (quatRightEmb ℚ)) := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
    ring

/-! ### 2. Linear Substitution, Laplacian Equivariance, and Apolar Inner Product -/

/-- Linear substitution algebra endomorphism `X k ↦ ∑ j, C (A k j) * X j` on
`MvPolynomial (Fin 3) R`. -/
noncomputable def linSubst {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) :
    MvPolynomial (Fin 3) R →ₐ[R] MvPolynomial (Fin 3) R :=
  MvPolynomial.aeval fun k ↦ ∑ j : Fin 3, MvPolynomial.C (A k j) * MvPolynomial.X j

theorem linSubst_def {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) :
    linSubst A = MvPolynomial.aeval
      (fun k ↦ ∑ j : Fin 3, MvPolynomial.C (A k j) * MvPolynomial.X j) := by
  rw [linSubst]

@[simp] theorem linSubst_X {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) (k : Fin 3) :
    linSubst A (MvPolynomial.X k) = ∑ j : Fin 3, MvPolynomial.C (A k j) * MvPolynomial.X j := by
  rw [linSubst_def, MvPolynomial.aeval_X]

theorem linSubst_C {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) (a : R) :
    linSubst A (MvPolynomial.C a) = MvPolynomial.C a := by
  rw [linSubst_def, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]

@[simp] theorem linSubst_one {R : Type*} [CommRing R] (p : MvPolynomial (Fin 3) R) :
    linSubst (1 : Matrix (Fin 3) (Fin 3) R) p = p := by
  have h : linSubst (1 : Matrix (Fin 3) (Fin 3) R) = AlgHom.id R (MvPolynomial (Fin 3) R) := by
    ext k
    simp [Matrix.one_apply]
  exact DFunLike.congr_fun h p

/-- Contravariance of linear substitution: `linSubst (A * B) p = linSubst B (linSubst A p)`. -/
theorem linSubst_mul {R : Type*} [CommRing R] (A B : Matrix (Fin 3) (Fin 3) R)
    (p : MvPolynomial (Fin 3) R) :
    linSubst (A * B) p = linSubst B (linSubst A p) := by
  have h : linSubst (A * B) = (linSubst B).comp (linSubst A) := by
    ext k
    simp only [AlgHom.comp_apply, linSubst_X, map_sum, map_mul, linSubst_C]
    have hL : ∑ j : Fin 3, MvPolynomial.C ((A * B) k j) * MvPolynomial.X j =
        ∑ j : Fin 3, ∑ i : Fin 3,
          MvPolynomial.C (A k i) * (MvPolynomial.C (B i j) * MvPolynomial.X j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, mul_assoc]
    have hR : ∑ i : Fin 3,
          MvPolynomial.C (A k i) * ∑ j : Fin 3, MvPolynomial.C (B i j) * MvPolynomial.X j =
        ∑ i : Fin 3, ∑ j : Fin 3,
          MvPolynomial.C (A k i) * (MvPolynomial.C (B i j) * MvPolynomial.X j) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    rw [hL, hR, Finset.sum_comm]
  exact DFunLike.congr_fun h p

/-- Base-change compatibility of `linSubst` with `MvPolynomial.map`. -/
theorem map_linSubst {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (A : Matrix (Fin 3) (Fin 3) R) (p : MvPolynomial (Fin 3) R) :
    MvPolynomial.map f (linSubst A p) = linSubst (A.map f) (MvPolynomial.map f p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp => simp [hp]

/-- Linear substitution preserves homogeneity of degree `d`. -/
theorem isHomogeneous_linSubst {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R)
    {p : MvPolynomial (Fin 3) R} {d : ℕ} (hp : p.IsHomogeneous d) :
    (linSubst A p).IsHomogeneous d := by
  have hX (k : Fin 3) : (linSubst A (MvPolynomial.X k)).IsHomogeneous 1 := by
    rw [linSubst_X]
    exact MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦ by
      simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (A k j)).mul
        (MvPolynomial.isHomogeneous_X R j)
  rw [p.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun α hα ↦ ?_
  have hdeg : ∑ k ∈ α.support, α k = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hp (MvPolynomial.mem_support_iff.mp hα)
  rw [MvPolynomial.monomial_eq, map_mul, linSubst_C, map_finsuppProd, Finsupp.prod]
  have hprod : ∀ s : Finset (Fin 3),
      (∏ k ∈ s, linSubst A (MvPolynomial.X k) ^ α k).IsHomogeneous (∑ k ∈ s, α k) := by
    intro s
    induction s using Finset.induction with
    | empty => simpa using MvPolynomial.isHomogeneous_one (Fin 3) R
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have ha' : (linSubst A (MvPolynomial.X a) ^ α a).IsHomogeneous (α a) := by
        simpa using (hX a).pow (α a)
      exact ha'.mul ih
  have hα' := hprod α.support
  rw [hdeg] at hα'
  simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (p.coeff α)).mul hα'

/-- If every entry of `A` is homogeneous of degree `k` in `MvPolynomial σ R` and `p` is
homogeneous of degree `d`, then every `Fin 3`-coefficient of `linSubst A (map C p)` is
homogeneous of degree `k * d`. -/
theorem coeff_linSubst_map_C_isHomogeneous {σ R : Type*} [CommRing R]
    (A : Matrix (Fin 3) (Fin 3) (MvPolynomial σ R)) {k d : ℕ}
    (hA : ∀ i j, (A i j).IsHomogeneous k) {p : MvPolynomial (Fin 3) R} (hp : p.IsHomogeneous d)
    (α : Fin 3 →₀ ℕ) :
    ((linSubst A (MvPolynomial.map MvPolynomial.C p)).coeff α).IsHomogeneous (k * d) := by
  have hmul {m₁ m₂ : ℕ} {q₁ q₂ : MvPolynomial (Fin 3) (MvPolynomial σ R)}
      (hq₁ : ∀ β, (q₁.coeff β).IsHomogeneous m₁)
      (hq₂ : ∀ β, (q₂.coeff β).IsHomogeneous m₂) (β : Fin 3 →₀ ℕ) :
      ((q₁ * q₂).coeff β).IsHomogeneous (m₁ + m₂) := by
    rw [MvPolynomial.coeff_mul]
    exact MvPolynomial.IsHomogeneous.sum _ _ _ fun x _ ↦ (hq₁ x.1).mul (hq₂ x.2)
  have hpow {m : ℕ} {q : MvPolynomial (Fin 3) (MvPolynomial σ R)}
      (hq : ∀ β, (q.coeff β).IsHomogeneous m) (n : ℕ) :
      ∀ β, ((q ^ n).coeff β).IsHomogeneous (m * n) := by
    induction n with
    | zero =>
      intro β
      simp only [pow_zero, mul_zero, MvPolynomial.coeff_one]
      split_ifs
      · exact MvPolynomial.isHomogeneous_one σ R
      · exact MvPolynomial.isHomogeneous_zero σ R 0
    | succ n ih =>
      intro β
      rw [pow_succ, mul_add, mul_one]
      exact hmul ih hq β
  have hX (i : Fin 3) (β : Fin 3 →₀ ℕ) :
      ((linSubst A (MvPolynomial.X i)).coeff β).IsHomogeneous k := by
    rw [linSubst_X, MvPolynomial.coeff_sum]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦ ?_
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    split_ifs
    · simpa using hA i j
    · simp [MvPolynomial.isHomogeneous_zero]
  rw [p.as_sum, map_sum, map_sum, MvPolynomial.coeff_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun γ hγ ↦ ?_
  have hdeg : ∑ i ∈ γ.support, γ i = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hp (MvPolynomial.mem_support_iff.mp hγ)
  rw [MvPolynomial.map_monomial, MvPolynomial.monomial_eq, map_mul, linSubst_C,
    MvPolynomial.coeff_C_mul, map_finsuppProd, Finsupp.prod]
  have hprod : ∀ (s : Finset (Fin 3)) (β : Fin 3 →₀ ℕ),
      ((∏ i ∈ s, linSubst A (MvPolynomial.X i) ^ γ i).coeff β).IsHomogeneous
        (k * ∑ i ∈ s, γ i) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro β
      simp only [Finset.prod_empty, Finset.sum_empty, mul_zero, MvPolynomial.coeff_one]
      split_ifs
      · exact MvPolynomial.isHomogeneous_one σ R
      · exact MvPolynomial.isHomogeneous_zero σ R 0
    | insert a s ha ih =>
      intro β
      rw [Finset.prod_insert ha, Finset.sum_insert ha, mul_add]
      exact hmul (hpow (hX a) (γ a)) ih β
  have hγ' := hprod γ.support α
  rw [hdeg] at hγ'
  simpa [zero_add] using (MvPolynomial.isHomogeneous_C σ (p.coeff γ)).mul hγ'

/-- Chain rule for partial derivatives under `linSubst`. -/
theorem pderiv_linSubst {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) (i : Fin 3)
    (p : MvPolynomial (Fin 3) R) :
    MvPolynomial.pderiv i (linSubst A p) =
      ∑ k : Fin 3, MvPolynomial.C (A k i) * linSubst A (MvPolynomial.pderiv k p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p m hp =>
    rw [map_mul, MvPolynomial.pderiv_mul, hp]
    have hXm : MvPolynomial.pderiv i (linSubst A (MvPolynomial.X m)) = MvPolynomial.C (A m i) := by
      rw [linSubst_X, map_sum]
      simp [MvPolynomial.pderiv_X, Pi.single_apply]
    rw [hXm]
    have hR : ∀ k : Fin 3,
        MvPolynomial.pderiv k (p * MvPolynomial.X m) =
          MvPolynomial.pderiv k p * MvPolynomial.X m +
            if k = m then p else 0 := by
      intro k
      rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X]
      by_cases hkm : k = m
      · subst hkm; simp [add_comm]
      · simp [hkm, Ne.symm hkm]
    have hRHS :
        ∑ k : Fin 3,
            MvPolynomial.C (A k i) * linSubst A (MvPolynomial.pderiv k (p * MvPolynomial.X m)) =
        (∑ k : Fin 3, MvPolynomial.C (A k i) *
            (linSubst A (MvPolynomial.pderiv k p) * linSubst A (MvPolynomial.X m))) +
          ∑ k : Fin 3, MvPolynomial.C (A k i) * linSubst A (if k = m then p else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hR k, map_add, map_mul, mul_add]
    rw [hRHS]
    have h1 : (∑ k : Fin 3, MvPolynomial.C (A k i) * linSubst A (MvPolynomial.pderiv k p)) *
        linSubst A (MvPolynomial.X m) =
        ∑ k : Fin 3, MvPolynomial.C (A k i) *
          (linSubst A (MvPolynomial.pderiv k p) * linSubst A (MvPolynomial.X m)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have h2 : ∑ k : Fin 3, MvPolynomial.C (A k i) * linSubst A (if k = m then p else 0) =
        MvPolynomial.C (A m i) * linSubst A p := by
      rw [Finset.sum_eq_single m]
      · simp only [↓reduceIte]
      · intro k _ hkm
        simp only [hkm, ↓reduceIte, map_zero, mul_zero]
      · intro hm; exact (hm (Finset.mem_univ m)).elim
    rw [h1, h2]
    ring

/-- Laplacian equivariance under scaled orthogonal linear substitutions `A * Aᵀ = c • 1`. -/
theorem laplacian_linSubst {R : Type*} [CommRing R] {A : Matrix (Fin 3) (Fin 3) R} {c : R}
    (hA : A * Aᵀ = c • 1) (p : MvPolynomial (Fin 3) R) :
    MvPolynomial.laplacian (linSubst A p) = c • linSubst A (MvPolynomial.laplacian p) := by
  rw [MvPolynomial.laplacian_apply, MvPolynomial.laplacian_apply, map_sum]
  simp_rw [pderiv_linSubst, map_sum, MvPolynomial.pderiv_C_mul, pderiv_linSubst, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext k
    rw [Finset.sum_comm]
  have hstep : ∀ k m : Fin 3,
      ∑ i : Fin 3, MvPolynomial.C (A k i) *
        (MvPolynomial.C (A m i) * linSubst A (MvPolynomial.pderiv m (MvPolynomial.pderiv k p))) =
      MvPolynomial.C ((A * Aᵀ) k m) *
        linSubst A (MvPolynomial.pderiv m (MvPolynomial.pderiv k p)) := by
    intro k m
    rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.transpose_apply, map_mul, mul_assoc]
  simp_rw [hstep, hA, Matrix.smul_apply, Matrix.one_apply, smul_ite, smul_zero, smul_eq_mul,
    mul_one]
  rw [MvPolynomial.smul_eq_C_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single k]
  · simp
  · intro m _ hmk; simp [Ne.symm hmk]
  · simp

/-- Scaled orthogonal substitutions preserve harmonicity. -/
theorem laplacian_linSubst_eq_zero {R : Type*} [CommRing R] {A : Matrix (Fin 3) (Fin 3) R} {c : R}
    (hA : A * Aᵀ = c • 1) {p : MvPolynomial (Fin 3) R} (hp : MvPolynomial.laplacian p = 0) :
    MvPolynomial.laplacian (linSubst A p) = 0 := by
  rw [laplacian_linSubst hA, hp, map_zero, smul_zero]

/-- The apolar (Bombieri / Fischer) inner product on `MvPolynomial (Fin 3) R`:
`⟨p, r⟩_ap = ∑ α, (α 0)! (α 1)! (α 2)! * coeff α p * coeff α r`. -/
noncomputable def apolarInner {R : Type*} [CommSemiring R] (p r : MvPolynomial (Fin 3) R) : R :=
  ∑ α ∈ p.support, (∏ k : Fin 3, ((α k).factorial : R)) * p.coeff α * r.coeff α

theorem apolarInner_def {R : Type*} [CommSemiring R] (p r : MvPolynomial (Fin 3) R) :
    apolarInner p r =
      ∑ α ∈ p.support, (∏ k : Fin 3, ((α k).factorial : R)) * p.coeff α * r.coeff α := by
  rw [apolarInner]

/-- `apolarInner p r` can be summed over any finite set containing `p.support`. -/
theorem apolarInner_eq_sum_of_support_subset {R : Type*} [CommSemiring R]
    {p r : MvPolynomial (Fin 3) R} {s : Finset (Fin 3 →₀ ℕ)} (hs : p.support ⊆ s) :
    apolarInner p r =
      ∑ α ∈ s, (∏ k : Fin 3, ((α k).factorial : R)) * p.coeff α * r.coeff α := by
  rw [apolarInner_def]
  refine Finset.sum_subset hs fun α _ hα ↦ ?_
  rw [MvPolynomial.notMem_support_iff.mp hα, mul_zero, zero_mul]

/-- Symmetry of the apolar inner product. -/
theorem apolarInner_comm {R : Type*} [CommSemiring R] (p r : MvPolynomial (Fin 3) R) :
    apolarInner p r = apolarInner r p := by
  rw [apolarInner_eq_sum_of_support_subset Finset.subset_union_left,
    apolarInner_eq_sum_of_support_subset Finset.subset_union_right]
  refine Finset.sum_congr rfl fun α _ ↦ by ring

@[simp] theorem apolarInner_zero_left {R : Type*} [CommSemiring R] (r : MvPolynomial (Fin 3) R) :
    apolarInner 0 r = 0 := by
  simp [apolarInner_def]

@[simp] theorem apolarInner_zero_right {R : Type*} [CommSemiring R] (p : MvPolynomial (Fin 3) R) :
    apolarInner p 0 = 0 := by
  rw [apolarInner_comm, apolarInner_zero_left]

theorem apolarInner_add_left {R : Type*} [CommSemiring R] (p₁ p₂ r : MvPolynomial (Fin 3) R) :
    apolarInner (p₁ + p₂) r = apolarInner p₁ r + apolarInner p₂ r := by
  have hsub : (p₁ + p₂).support ⊆ p₁.support ∪ p₂.support := MvPolynomial.support_add
  rw [apolarInner_eq_sum_of_support_subset hsub,
    apolarInner_eq_sum_of_support_subset Finset.subset_union_left,
    apolarInner_eq_sum_of_support_subset Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  change (∏ k : Fin 3, ((α k).factorial : R)) * (p₁.coeff α + p₂.coeff α) * r.coeff α = _
  ring

theorem apolarInner_add_right {R : Type*} [CommSemiring R] (p r₁ r₂ : MvPolynomial (Fin 3) R) :
    apolarInner p (r₁ + r₂) = apolarInner p r₁ + apolarInner p r₂ := by
  rw [apolarInner_comm, apolarInner_add_left, apolarInner_comm p r₁, apolarInner_comm p r₂]

theorem apolarInner_smul_left {R : Type*} [CommSemiring R] (c : R) (p r : MvPolynomial (Fin 3) R) :
    apolarInner (c • p) r = c * apolarInner p r := by
  have hsub : (c • p).support ⊆ p.support := MvPolynomial.support_smul
  rw [apolarInner_eq_sum_of_support_subset hsub, apolarInner_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [MvPolynomial.coeff_smul, smul_eq_mul]
  ring

theorem apolarInner_smul_right {R : Type*} [CommSemiring R] (c : R) (p r : MvPolynomial (Fin 3) R) :
    apolarInner p (c • r) = c * apolarInner p r := by
  rw [apolarInner_comm, apolarInner_smul_left, apolarInner_comm]

theorem apolarInner_C_mul_left {R : Type*} [CommSemiring R] (c : R)
    (p r : MvPolynomial (Fin 3) R) :
    apolarInner (MvPolynomial.C c * p) r = c * apolarInner p r := by
  rw [← MvPolynomial.smul_eq_C_mul, apolarInner_smul_left]

theorem apolarInner_C_mul_right {R : Type*} [CommSemiring R] (c : R)
    (p r : MvPolynomial (Fin 3) R) :
    apolarInner p (MvPolynomial.C c * r) = c * apolarInner p r := by
  rw [← MvPolynomial.smul_eq_C_mul, apolarInner_smul_right]

theorem apolarInner_sum_left {R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → MvPolynomial (Fin 3) R) (r : MvPolynomial (Fin 3) R) :
    apolarInner (∑ i ∈ s, f i) r = ∑ i ∈ s, apolarInner (f i) r := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, apolarInner_add_left, ih]

theorem apolarInner_sum_right {R ι : Type*} [CommSemiring R] (s : Finset ι)
    (p : MvPolynomial (Fin 3) R) (f : ι → MvPolynomial (Fin 3) R) :
    apolarInner p (∑ i ∈ s, f i) = ∑ i ∈ s, apolarInner p (f i) := by
  rw [apolarInner_comm, apolarInner_sum_left]
  refine Finset.sum_congr rfl fun i _ ↦ apolarInner_comm _ _

/-- Ring homomorphisms commute with the apolar inner product. -/
theorem apolarInner_map {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (p r : MvPolynomial (Fin 3) R) :
    apolarInner (MvPolynomial.map f p) (MvPolynomial.map f r) = f (apolarInner p r) := by
  rw [apolarInner_eq_sum_of_support_subset (MvPolynomial.support_map_subset (f := f) (p := p)),
    apolarInner_def, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp [MvPolynomial.coeff_map, map_mul, map_prod]

theorem apolarInner_monomial_left {R : Type*} [CommSemiring R] (α : Fin 3 →₀ ℕ) (c : R)
    (r : MvPolynomial (Fin 3) R) :
    apolarInner (MvPolynomial.monomial α c) r =
      (∏ k : Fin 3, ((α k).factorial : R)) * c * r.coeff α := by
  classical
  rw [apolarInner_eq_sum_of_support_subset (s := {α}) MvPolynomial.support_monomial_subset]
  simp

/-- Derivative recurrence for the apolar inner product on homogeneous polynomials of degree `d + 1`:
`(d + 1) * ⟨p, r⟩_ap = ∑ k, ⟨∂_k p, ∂_k r⟩_ap`. -/
theorem apolarInner_rec {R : Type*} [CommSemiring R] {p r : MvPolynomial (Fin 3) R} {d : ℕ}
    (hp : p.IsHomogeneous (d + 1)) :
    ((d + 1 : ℕ) : R) * apolarInner p r =
      ∑ k : Fin 3, apolarInner (MvPolynomial.pderiv k p) (MvPolynomial.pderiv k r) := by
  classical
  have hk_term (k : Fin 3) :
      apolarInner (MvPolynomial.pderiv k p) (MvPolynomial.pderiv k r) =
        ∑ α ∈ p.support,
          ((α k : ℕ) : R) * ((∏ j : Fin 3, ((α j).factorial : R)) * p.coeff α * r.coeff α) := by
    let s₀ : Finset (Fin 3 →₀ ℕ) := p.support.filter (fun α ↦ α k ≠ 0)
    let pred : (Fin 3 →₀ ℕ) → (Fin 3 →₀ ℕ) := fun α ↦ α - Finsupp.single k 1
    have hsub : (MvPolynomial.pderiv k p).support ⊆ s₀.image pred := by
      intro β hβ
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hβ
      have hα_ne : p.coeff (β + Finsupp.single k 1) ≠ 0 := by
        intro h0; simp [h0] at hβ
      refine Finset.mem_image.mpr ⟨β + Finsupp.single k 1, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr hα_ne, ?_⟩
        simp
      · ext j
        simp [pred]
    rw [apolarInner_eq_sum_of_support_subset hsub]
    have hinj : Set.InjOn pred s₀ := by
      intro α₁ hα₁ α₂ hα₂ heq
      have h1 : α₁ k ≠ 0 := (Finset.mem_filter.mp hα₁).2
      have h2 : α₂ k ≠ 0 := (Finset.mem_filter.mp hα₂).2
      ext j
      have hj := DFunLike.congr_fun heq j
      simp only [pred, Finsupp.tsub_apply, Finsupp.single_apply] at hj
      by_cases hjk : k = j
      · subst hjk; simp only [ite_true] at hj; omega
      · simp only [hjk, ite_false, Nat.sub_zero] at hj; exact hj
    rw [Finset.sum_image hinj]
    have hsum_s₀ :
        ∑ α ∈ p.support,
          ((α k : ℕ) : R) * ((∏ j : Fin 3, ((α j).factorial : R)) * p.coeff α * r.coeff α) =
        ∑ α ∈ s₀,
          ((α k : ℕ) : R) * ((∏ j : Fin 3, ((α j).factorial : R)) * p.coeff α * r.coeff α) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun α hα hα' ↦ ?_
      have h0 : α k = 0 := by
        by_contra hne
        exact hα' (Finset.mem_filter.mpr ⟨hα, hne⟩)
      simp [h0]
    rw [hsum_s₀]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hαk : α k ≠ 0 := (Finset.mem_filter.mp hα).2
    have hadd : pred α + Finsupp.single k 1 = α := by
      ext j
      simp only [pred, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hjk : k = j
      · subst hjk; simp only [ite_true]; omega
      · simp [hjk]
    have hpk : pred α k + 1 = α k := by
      simp only [pred, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
    rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv, hadd]
    have hfact : (∏ j : Fin 3, ((pred α j).factorial : R)) * ((pred α k + 1 : ℕ) : R) =
        ∏ j : Fin 3, ((α j).factorial : R) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
        ← Finset.mul_prod_erase Finset.univ (fun j : Fin 3 ↦ ((α j).factorial : R))
          (Finset.mem_univ k)]
      have hrest : ∏ j ∈ Finset.univ.erase k, ((pred α j).factorial : R) =
          ∏ j ∈ Finset.univ.erase k, ((α j).factorial : R) := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hkj : k ≠ j := (Finset.ne_of_mem_erase hj).symm
        simp [pred, Finsupp.tsub_apply, hkj]
      rw [hrest]
      have hfk : ((pred α k).factorial : R) * ((pred α k + 1 : ℕ) : R) =
          ((α k).factorial : R) := by
        rw [← hpk, Nat.factorial_succ]
        push_cast
        ring
      calc (((pred α k).factorial : R) * ∏ j ∈ Finset.univ.erase k, ((α j).factorial : R)) *
            ((pred α k + 1 : ℕ) : R)
          = (((pred α k).factorial : R) * ((pred α k + 1 : ℕ) : R)) *
              ∏ j ∈ Finset.univ.erase k, ((α j).factorial : R) := by ring
        _ = ((α k).factorial : R) * ∏ j ∈ Finset.univ.erase k, ((α j).factorial : R) := by
            rw [hfk]
    have hcast : ((pred α k : R) + 1) = ((α k : ℕ) : R) := by
      rw [← hpk]; push_cast; rfl
    calc (∏ j : Fin 3, ((pred α j).factorial : R)) *
            (p.coeff α * ((pred α k : R) + 1)) * (r.coeff α * ((pred α k : R) + 1))
        = ((pred α k : R) + 1) *
            (((∏ j : Fin 3, ((pred α j).factorial : R)) * ((pred α k + 1 : ℕ) : R)) *
              p.coeff α * r.coeff α) := by push_cast; ring
      _ = ((α k : ℕ) : R) *
            ((∏ j : Fin 3, ((α j).factorial : R)) * p.coeff α * r.coeff α) := by
            rw [hfact, hcast]
  simp_rw [hk_term]
  rw [Finset.sum_comm, apolarInner_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [← Finset.sum_mul]
  have hdeg : ∑ k : Fin 3, α k = d + 1 := by
    have h1 := hp (MvPolynomial.mem_support_iff.mp hα)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h1
  rw [← Nat.cast_sum, hdeg]

/-- Scaled orthogonal invariance of the apolar inner product:
if `A * Aᵀ = c • 1` and `p, r` are homogeneous of degree `d`, then
`apolarInner (linSubst A p) (linSubst A r) = c ^ d * apolarInner p r`. -/
theorem apolarInner_linSubst {R : Type*} [CommRing R] [CharZero R] [IsDomain R]
    {A : Matrix (Fin 3) (Fin 3) R} {c : R} (hA : A * Aᵀ = c • 1) :
    ∀ {d : ℕ} {p r : MvPolynomial (Fin 3) R},
      p.IsHomogeneous d → r.IsHomogeneous d →
      apolarInner (linSubst A p) (linSubst A r) = c ^ d * apolarInner p r
  | 0, p, r, hp, hr => by
    rw [← MvPolynomial.totalDegree_zero_iff_isHomogeneous,
      MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hp hr
    rw [hp, hr, linSubst_C, linSubst_C, pow_zero, one_mul]
  | d + 1, p, r, hp, hr => by
    have hd_ne : ((d + 1 : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
    apply mul_left_cancel₀ hd_ne
    rw [apolarInner_rec (isHomogeneous_linSubst A hp)]
    simp_rw [pderiv_linSubst, apolarInner_sum_left, apolarInner_sum_right,
      apolarInner_C_mul_left, apolarInner_C_mul_right]
    rw [Finset.sum_comm]
    have hreord :
        ∑ k : Fin 3, ∑ i : Fin 3, ∑ m : Fin 3,
          A k i * (A m i * apolarInner (linSubst A (MvPolynomial.pderiv k p))
            (linSubst A (MvPolynomial.pderiv m r))) =
        ∑ k : Fin 3, ∑ m : Fin 3,
          (A * Aᵀ) k m * apolarInner (linSubst A (MvPolynomial.pderiv k p))
            (linSubst A (MvPolynomial.pderiv m r)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Matrix.transpose_apply, mul_assoc]
    rw [hreord, hA]
    have hdiag :
        ∑ k : Fin 3, ∑ m : Fin 3,
          ((c • (1 : Matrix (Fin 3) (Fin 3) R)) k m) *
            apolarInner (linSubst A (MvPolynomial.pderiv k p))
              (linSubst A (MvPolynomial.pderiv m r)) =
        c * ∑ k : Fin 3,
          apolarInner (linSubst A (MvPolynomial.pderiv k p))
            (linSubst A (MvPolynomial.pderiv k r)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single k]
      · simp
      · intro m _ hmk; simp [Ne.symm hmk]
      · simp
    rw [hdiag]
    have hih : ∀ k : Fin 3,
        apolarInner (linSubst A (MvPolynomial.pderiv k p))
          (linSubst A (MvPolynomial.pderiv k r)) =
        c ^ d * apolarInner (MvPolynomial.pderiv k p) (MvPolynomial.pderiv k r) := by
      intro k
      exact apolarInner_linSubst hA (by simpa using hp.pderiv (i := k))
        (by simpa using hr.pderiv (i := k))
    simp_rw [hih, ← Finset.mul_sum, ← apolarInner_rec hp]
    rw [pow_succ']
    ring


end Papers.arxiv_2607_24691
