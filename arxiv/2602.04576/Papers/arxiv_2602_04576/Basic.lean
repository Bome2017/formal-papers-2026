module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saikat Panja, Ayon Roy, Anupam Singh,
   "Lifting solutions of polynomial equations on matrices over field to complete local principal
   ideal rings", arXiv:2602.04576v1, https://arxiv.org/abs/2602.04576v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.PrincipalIdealDomain

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Ideal.Quotient.PowTransition

/-!
# Foundations for Lifting Matrix Polynomial Solutions over Complete Local PIRs

This module formalizes the standing notation, quotient towers $\mathscr{O}_\ell$, reduction maps on
matrices and polynomials, multivariable matrix polynomial evaluation, and inverse-limit
equivalences from `sec-intro.tex` (Section 1.1) and
`sec-res.tex` (Section 2) of `arXiv:2602.04576`.

## Main declarations

- `levelRing`: the quotient ring $\mathscr{O}_\ell = \widehat{\mathscr{O}} / \mathfrak{m}^\ell$.
- `levelProj`, `levelMap`, `levelToResidue`, `residueRingEquiv`: canonical quotient projections
  $\widehat{\theta}_\ell : \widehat{\mathscr{O}} \to \mathscr{O}_\ell$, transition maps
  $\theta_\ell : \mathscr{O}_{\ell+1} \to \mathscr{O}_\ell$, and identification
  $\mathscr{O}_1 \simeq+* k$.
- `levelMatrix`, `stepMatrix`, `levelPoly`, `stepPoly`, `levelMvPoly`, `stepMvPoly`: induced
  reduction maps on matrices, univariate polynomials, and multivariable polynomials.
- `evalMvMatrix`: evaluation of a multivariable polynomial $F \in \mathscr{R}[x_1,\dots,x_m]$ at
  a tuple of matrices $(B_1,\dots,B_m) \in \mathrm{M}_n(\mathscr{R})^m$.
- `CompatibleMatrixSeq`, `matrixProjLimEquiv`: the inverse limit
  $\varprojlim_{j \ge 1} \mathrm{M}_n(\mathscr{O}_j)$ and the canonical isomorphism
  $\mathscr{T}^* : \mathrm{M}_n(\widehat{\mathscr{O}}) \simeq+*
  \varprojlim_{j \ge 1} \mathrm{M}_n(\mathscr{O}_j)$.

## Source correspondence

- `sec-intro.tex` (Section 1.1, lines 60–90): notation for
  $\mathscr{O}_\ell$, $\theta_\ell$, $\widehat{\theta}_\ell$, and polynomial evaluation.
- `sec-res.tex` (Section 2, lines 118–132, 244–258):
  inverse-limit isomorphism $\mathscr{T}^*$ and compatibility with polynomial evaluation.
-/

@[expose] public section

namespace Papers.arxiv_2602_04576

open Polynomial MvPolynomial IsLocalRing

section QuotientTower

variable (O : Type*) [CommRing O] [IsLocalRing O]

/-- The quotient ring $\mathscr{O}_\ell = \widehat{\mathscr{O}} / \mathfrak{m}^\ell$ at level
$\ell$. -/
abbrev levelRing (l : ℕ) : Type _ :=
  O ⧸ (maximalIdeal O) ^ l

/-- The canonical projection $\widehat{\theta}_\ell : \widehat{\mathscr{O}} \to \mathscr{O}_\ell$.
-/
def levelProj (l : ℕ) : O →+* levelRing O l :=
  Ideal.Quotient.mk ((maximalIdeal O) ^ l)

/-- The canonical transition map $\theta_\ell : \mathscr{O}_{\ell+1} \to \mathscr{O}_\ell$. -/
def levelMap (l : ℕ) : levelRing O (l + 1) →+* levelRing O l :=
  Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ l))

/-- The canonical projection from $\mathscr{O}_{\ell+1}$ to the residue field
$k = \widehat{\mathscr{O}} / \mathfrak{m}$. -/
def levelToResidue (l : ℕ) : levelRing O (l + 1) →+* ResidueField O :=
  Ideal.Quotient.factor (Ideal.pow_le_self (Nat.succ_ne_zero l))

/-- The ring isomorphism $\mathscr{O}_1 = \widehat{\mathscr{O}} / \mathfrak{m}^1 \simeq+* k$
identifying level $1$ with the residue field. -/
def residueRingEquiv : levelRing O 1 ≃+* ResidueField O :=
  (Ideal.quotientEquivAlgOfEq O (pow_one (maximalIdeal O))).toRingEquiv

theorem levelProj_apply (l : ℕ) (a : O) :
    levelProj O l a = Ideal.Quotient.mk ((maximalIdeal O) ^ l) a :=
  rfl

@[simp]
theorem levelMap_levelProj (l : ℕ) (a : O) :
    levelMap O l (levelProj O (l + 1) a) = levelProj O l a :=
  Ideal.Quotient.factor_mk _ a

theorem levelMap_comp_levelProj (l : ℕ) :
    (levelMap O l).comp (levelProj O (l + 1)) = levelProj O l :=
  RingHom.ext (levelMap_levelProj O l)

@[simp]
theorem levelToResidue_levelProj (l : ℕ) (a : O) :
    levelToResidue O l (levelProj O (l + 1) a) = residue O a :=
  Ideal.Quotient.factor_mk _ a

@[simp]
theorem levelToResidue_levelMap (l : ℕ) (x : levelRing O (l + 1 + 1)) :
    levelToResidue O l (levelMap O (l + 1) x) = levelToResidue O (l + 1) x := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← levelProj_apply, levelMap_levelProj, levelToResidue_levelProj, levelToResidue_levelProj]

@[simp]
theorem residueRingEquiv_levelProj (a : O) :
    residueRingEquiv O (levelProj O 1 a) = residue O a :=
  Ideal.quotientEquivAlgOfEq_mk O (pow_one (maximalIdeal O)) a

@[simp]
theorem levelToResidue_zero_eq_residueRingEquiv (x : levelRing O 1) :
    levelToResidue O 0 x = residueRingEquiv O x := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← levelProj_apply, levelToResidue_levelProj, residueRingEquiv_levelProj]

theorem levelProj_surjective (l : ℕ) : Function.Surjective (levelProj O l) :=
  Ideal.Quotient.mk_surjective

theorem levelMap_surjective (l : ℕ) : Function.Surjective (levelMap O l) :=
  Ideal.Quotient.factor_surjective _

theorem levelToResidue_surjective (l : ℕ) : Function.Surjective (levelToResidue O l) :=
  Ideal.Quotient.factor_surjective _

scoped instance instNontrivialLevelRingSucc (l : ℕ) : Nontrivial (levelRing O (l + 1)) :=
  RingHom.domain_nontrivial (levelToResidue O l)

scoped instance instIsLocalRingLevelRingSucc (l : ℕ) : IsLocalRing (levelRing O (l + 1)) :=
  IsLocalRing.of_surjective' (levelProj O (l + 1)) (levelProj_surjective O (l + 1))

theorem levelRing_isPrincipalIdealRing [IsPrincipalIdealRing O] (l : ℕ) :
    IsPrincipalIdealRing (levelRing O l) :=
  IsPrincipalIdealRing.of_surjective (levelProj O l) (levelProj_surjective O l)

theorem ker_levelMap (l : ℕ) :
    RingHom.ker (levelMap O l) = ((maximalIdeal O) ^ l).map (levelProj O (l + 1)) :=
  Ideal.Quotient.factor_ker (Ideal.pow_le_pow_right (Nat.le_succ l))

theorem ker_levelToResidue (l : ℕ) :
    RingHom.ker (levelToResidue O l) = (maximalIdeal O).map (levelProj O (l + 1)) :=
  Ideal.Quotient.factor_ker (Ideal.pow_le_self (Nat.succ_ne_zero l))

end QuotientTower

section MatrixAndPolyMaps

/-- Ordered monomial product $\prod_{i=0}^{m-1} B_i^{d_i}$ in a (possibly noncommutative) matrix
ring. -/
def matrixMonomial {R : Type*} [CommRing R] {m n : ℕ}
    (B : Fin m → Matrix (Fin n) (Fin n) R) (d : Fin m →₀ ℕ) :
    Matrix (Fin n) (Fin n) R :=
  ((List.finRange m).map fun i ↦ B i ^ d i).prod

theorem matrixMonomial_def {R : Type*} [CommRing R] {m n : ℕ}
    (B : Fin m → Matrix (Fin n) (Fin n) R) (d : Fin m →₀ ℕ) :
    matrixMonomial B d = ((List.finRange m).map fun i ↦ B i ^ d i).prod :=
  rfl

/-- Evaluation of a multivariable polynomial $F \in \mathscr{R}[x_1,\dots,x_m]$ at a tuple of
matrices $\mathbf{B} = (B_1,\dots,B_m) \in \mathrm{M}_n(\mathscr{R})^m$. -/
noncomputable def evalMvMatrix {R : Type*} [CommRing R] {m n : ℕ}
    (B : Fin m → Matrix (Fin n) (Fin n) R) (F : MvPolynomial (Fin m) R) :
    Matrix (Fin n) (Fin n) R :=
  ∑ d ∈ F.support, F.coeff d • matrixMonomial B d

theorem evalMvMatrix_def {R : Type*} [CommRing R] {m n : ℕ}
    (B : Fin m → Matrix (Fin n) (Fin n) R) (F : MvPolynomial (Fin m) R) :
    evalMvMatrix B F = ∑ d ∈ F.support, F.coeff d • matrixMonomial B d :=
  rfl

private theorem matrixMonomial_zero {R : Type*} [CommRing R] {m n : ℕ}
    (B : Fin m → Matrix (Fin n) (Fin n) R) :
    matrixMonomial B 0 = 1 := by
  simp [matrixMonomial, List.map_const']

private theorem matrixMonomial_single {R : Type*} [CommRing R] {m n : ℕ}
    (B : Fin m → Matrix (Fin n) (Fin n) R) (i : Fin m) :
    matrixMonomial B (Finsupp.single i 1) = B i := by
  have haux : ∀ (l : List (Fin m)), l.Nodup →
      (l.map fun j ↦ B j ^ (Finsupp.single i 1) j).prod = if i ∈ l then B i else 1 := by
    intro l hl
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.nodup_cons] at hl
      rw [List.map_cons, List.prod_cons, ih hl.2]
      by_cases hia : a = i
      · subst hia
        simp [hl.1]
      · have hne : i ≠ a := Ne.symm hia
        simp [hne]
  simpa [matrixMonomial, List.mem_finRange] using
    haux (List.finRange m) (List.nodup_finRange m)

private theorem evalMvMatrix_eq_sum_of_support_subset {R : Type*} [CommRing R] {m n : ℕ}
    (B : Fin m → Matrix (Fin n) (Fin n) R) (F : MvPolynomial (Fin m) R)
    (s : Finset (Fin m →₀ ℕ)) (hs : F.support ⊆ s) :
    evalMvMatrix B F = ∑ d ∈ s, F.coeff d • matrixMonomial B d := by
  rw [evalMvMatrix_def]
  refine Finset.sum_subset hs fun d _ hd ↦ ?_
  rw [MvPolynomial.notMem_support_iff.mp hd, zero_smul]

@[simp]
theorem evalMvMatrix_C {R : Type*} [CommRing R] {m n : ℕ}
    (B : Fin m → Matrix (Fin n) (Fin n) R) (a : R) :
    evalMvMatrix B (MvPolynomial.C a) = algebraMap R (Matrix (Fin n) (Fin n) R) a := by
  classical
  have hsupp : (MvPolynomial.C a : MvPolynomial (Fin m) R).support ⊆ {0} := by
    rw [MvPolynomial.support_C]
    split_ifs <;> simp
  rw [evalMvMatrix_eq_sum_of_support_subset B _ {0} hsupp]
  simp [matrixMonomial_zero, Algebra.algebraMap_eq_smul_one]

@[simp]
theorem evalMvMatrix_X {R : Type*} [CommRing R] {m n : ℕ}
    (B : Fin m → Matrix (Fin n) (Fin n) R) (i : Fin m) :
    evalMvMatrix B (MvPolynomial.X i) = B i := by
  nontriviality R
  rw [evalMvMatrix_eq_sum_of_support_subset B _ {Finsupp.single i 1} MvPolynomial.support_X.subset]
  simp [matrixMonomial_single]

@[simp]
theorem evalMvMatrix_zero {R : Type*} [CommRing R] {m n : ℕ}
    (B : Fin m → Matrix (Fin n) (Fin n) R) :
    evalMvMatrix B 0 = 0 := by
  simp [evalMvMatrix_def]

@[simp]
theorem evalMvMatrix_one {R : Type*} [CommRing R] {m n : ℕ}
    (B : Fin m → Matrix (Fin n) (Fin n) R) :
    evalMvMatrix B 1 = 1 := by
  rw [← MvPolynomial.C_1, evalMvMatrix_C, map_one]

@[simp]
theorem evalMvMatrix_add {R : Type*} [CommRing R] {m n : ℕ}
    (B : Fin m → Matrix (Fin n) (Fin n) R) (F G : MvPolynomial (Fin m) R) :
    evalMvMatrix B (F + G) = evalMvMatrix B F + evalMvMatrix B G := by
  classical
  let s := F.support ∪ G.support
  have hFG : (F + G).support ⊆ s := MvPolynomial.support_add
  rw [evalMvMatrix_eq_sum_of_support_subset B (F + G) s hFG,
    evalMvMatrix_eq_sum_of_support_subset B F s Finset.subset_union_left,
    evalMvMatrix_eq_sum_of_support_subset B G s Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  exact add_smul (F.coeff d) (G.coeff d) (matrixMonomial B d)

@[simp]
theorem evalMvMatrix_neg {R : Type*} [CommRing R] {m n : ℕ}
    (B : Fin m → Matrix (Fin n) (Fin n) R) (F : MvPolynomial (Fin m) R) :
    evalMvMatrix B (-F) = -evalMvMatrix B F := by
  have h : evalMvMatrix B (F + -F) = evalMvMatrix B F + evalMvMatrix B (-F) :=
    evalMvMatrix_add B F (-F)
  rw [add_neg_cancel, evalMvMatrix_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

@[simp]
theorem evalMvMatrix_sub {R : Type*} [CommRing R] {m n : ℕ}
    (B : Fin m → Matrix (Fin n) (Fin n) R) (F G : MvPolynomial (Fin m) R) :
    evalMvMatrix B (F - G) = evalMvMatrix B F - evalMvMatrix B G := by
  rw [sub_eq_add_neg, evalMvMatrix_add, evalMvMatrix_neg, sub_eq_add_neg]

private theorem evalMvMatrix_monomial {R : Type*} [CommRing R] {m n : ℕ}
    (B : Fin m → Matrix (Fin n) (Fin n) R) (d : Fin m →₀ ℕ) (a : R) :
    evalMvMatrix B (MvPolynomial.monomial d a) = a • matrixMonomial B d := by
  rw [evalMvMatrix_eq_sum_of_support_subset B _ {d} MvPolynomial.support_monomial_subset]
  simp

private theorem list_prod_pow_add_of_commute {M : Type*} [Monoid M] {ι : Type*} (l : List ι)
    (f : ι → M) (hcomm : ∀ i j, Commute (f i) (f j)) (d e : ι → ℕ) :
    (l.map fun i ↦ f i ^ (d i + e i)).prod =
      (l.map fun i ↦ f i ^ d i).prod * (l.map fun i ↦ f i ^ e i).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.map_cons, List.map_cons,
      List.prod_cons, List.prod_cons, List.prod_cons, pow_add, ih]
    have hc : Commute (f a ^ e a) (l.map fun i ↦ f i ^ d i).prod := by
      refine Commute.list_prod_right _ _ fun x hx ↦ ?_
      rw [List.mem_map] at hx
      obtain ⟨i, _, rfl⟩ := hx
      exact (hcomm a i).pow_pow (e a) (d i)
    calc f a ^ d a * f a ^ e a * ((l.map fun i ↦ f i ^ d i).prod * (l.map fun i ↦ f i ^ e i).prod)
        = f a ^ d a * (f a ^ e a * (l.map fun i ↦ f i ^ d i).prod) *
            (l.map fun i ↦ f i ^ e i).prod := by simp only [mul_assoc]
      _ = f a ^ d a * ((l.map fun i ↦ f i ^ d i).prod * f a ^ e a) *
            (l.map fun i ↦ f i ^ e i).prod := by rw [hc.eq]
      _ = (f a ^ d a * (l.map fun i ↦ f i ^ d i).prod) *
            (f a ^ e a * (l.map fun i ↦ f i ^ e i).prod) := by simp only [mul_assoc]

theorem evalMvMatrix_mul_of_commute {R : Type*} [CommRing R] {m n : ℕ}
    {B : Fin m → Matrix (Fin n) (Fin n) R} (hcomm : ∀ i j : Fin m, Commute (B i) (B j))
    (F G : MvPolynomial (Fin m) R) :
    evalMvMatrix B (F * G) = evalMvMatrix B F * evalMvMatrix B G := by
  induction F using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [add_mul, evalMvMatrix_add, hp, hq, evalMvMatrix_add, add_mul]
  | monomial d a =>
    induction G using MvPolynomial.induction_on' with
    | add p q hp hq =>
      rw [mul_add, evalMvMatrix_add, hp, hq, evalMvMatrix_add, mul_add]
    | monomial e b =>
      rw [MvPolynomial.monomial_mul_monomial, evalMvMatrix_monomial, evalMvMatrix_monomial,
        evalMvMatrix_monomial]
      have hpow : matrixMonomial B (d + e) = matrixMonomial B d * matrixMonomial B e := by
        simpa [matrixMonomial, Finsupp.coe_add, Pi.add_apply] using
          list_prod_pow_add_of_commute (List.finRange m) B hcomm d e
      rw [hpow, mul_smul, smul_mul_assoc, mul_smul_comm]

variable (O : Type*) [CommRing O] [IsLocalRing O]

/-- Entrywise reduction $\widehat{\theta}_\ell : \mathrm{M}_n(\widehat{\mathscr{O}}) \to
\mathrm{M}_n(\mathscr{O}_\ell)$. -/
noncomputable def levelMatrix (n l : ℕ) :
    Matrix (Fin n) (Fin n) O →+* Matrix (Fin n) (Fin n) (levelRing O l) :=
  (levelProj O l).mapMatrix

/-- Entrywise transition map $\theta_\ell : \mathrm{M}_n(\mathscr{O}_{\ell+1}) \to
\mathrm{M}_n(\mathscr{O}_\ell)$. -/
noncomputable def stepMatrix (n l : ℕ) :
    Matrix (Fin n) (Fin n) (levelRing O (l + 1)) →+* Matrix (Fin n) (Fin n) (levelRing O l) :=
  (levelMap O l).mapMatrix

theorem stepMatrix_apply (n l : ℕ) (M : Matrix (Fin n) (Fin n) (levelRing O (l + 1)))
    (i j : Fin n) :
    stepMatrix O n l M i j = levelMap O l (M i j) :=
  rfl

/-- Entrywise reduction $\mathrm{M}_n(\mathscr{O}_{\ell+1}) \to \mathrm{M}_n(k)$ to the residue
field. -/
noncomputable def residueLevelMatrix (n l : ℕ) :
    Matrix (Fin n) (Fin n) (levelRing O (l + 1)) →+* Matrix (Fin n) (Fin n) (ResidueField O) :=
  (levelToResidue O l).mapMatrix

/-- Entrywise reduction $\mathrm{M}_n(\widehat{\mathscr{O}}) \to \mathrm{M}_n(k)$ to the residue
field. -/
noncomputable def residueMatrix (n : ℕ) :
    Matrix (Fin n) (Fin n) O →+* Matrix (Fin n) (Fin n) (ResidueField O) :=
  (residue O).mapMatrix

theorem residueMatrix_apply (n : ℕ) (M : Matrix (Fin n) (Fin n) O) (i j : Fin n) :
    residueMatrix O n M i j = residue O (M i j) :=
  rfl

/-- Coefficientwise reduction $\widehat{\theta}_\ell : \widehat{\mathscr{O}}[t] \to
\mathscr{O}_\ell[t]$ on univariate polynomials. -/
noncomputable def levelPoly (l : ℕ) : Polynomial O →+* Polynomial (levelRing O l) :=
  Polynomial.mapRingHom (levelProj O l)

theorem levelPoly_def (l : ℕ) :
    levelPoly O l = Polynomial.mapRingHom (levelProj O l) :=
  rfl

/-- Coefficientwise transition map $\theta_\ell : \mathscr{O}_{\ell+1}[t] \to
\mathscr{O}_\ell[t]$ on univariate polynomials. -/
noncomputable def stepPoly (l : ℕ) :
    Polynomial (levelRing O (l + 1)) →+* Polynomial (levelRing O l) :=
  Polynomial.mapRingHom (levelMap O l)

theorem stepPoly_def (l : ℕ) :
    stepPoly O l = Polynomial.mapRingHom (levelMap O l) :=
  rfl

/-- Coefficientwise reduction $\mathscr{O}_{\ell+1}[t] \to k[t]$ to the residue field. -/
noncomputable def residueLevelPoly (l : ℕ) :
    Polynomial (levelRing O (l + 1)) →+* Polynomial (ResidueField O) :=
  Polynomial.mapRingHom (levelToResidue O l)

theorem residueLevelPoly_def (l : ℕ) :
    residueLevelPoly O l = Polynomial.mapRingHom (levelToResidue O l) :=
  rfl

/-- Coefficientwise reduction $\widehat{\mathscr{O}}[t] \to k[t]$ to the residue field. -/
noncomputable def residuePoly : Polynomial O →+* Polynomial (ResidueField O) :=
  Polynomial.mapRingHom (residue O)

theorem residuePoly_def :
    residuePoly O = Polynomial.mapRingHom (residue O) :=
  rfl

/-- Coefficientwise reduction $\widehat{\theta}_\ell : \widehat{\mathscr{O}}[x_1,\dots,x_m] \to
\mathscr{O}_\ell[x_1,\dots,x_m]$ on multivariable polynomials. -/
noncomputable def levelMvPoly (m l : ℕ) :
    MvPolynomial (Fin m) O →+* MvPolynomial (Fin m) (levelRing O l) :=
  MvPolynomial.map (levelProj O l)

theorem levelMvPoly_def (m l : ℕ) :
    levelMvPoly O m l = MvPolynomial.map (levelProj O l) :=
  rfl

/-- Coefficientwise transition map $\theta_\ell : \mathscr{O}_{\ell+1}[x_1,\dots,x_m] \to
\mathscr{O}_\ell[x_1,\dots,x_m]$. -/
noncomputable def stepMvPoly (m l : ℕ) :
    MvPolynomial (Fin m) (levelRing O (l + 1)) →+* MvPolynomial (Fin m) (levelRing O l) :=
  MvPolynomial.map (levelMap O l)

/-- Coefficientwise reduction $\mathscr{O}_{\ell+1}[x_1,\dots,x_m] \to k[x_1,\dots,x_m]$ to
the residue field. -/
noncomputable def residueLevelMvPoly (m l : ℕ) :
    MvPolynomial (Fin m) (levelRing O (l + 1)) →+* MvPolynomial (Fin m) (ResidueField O) :=
  MvPolynomial.map (levelToResidue O l)

/-- Coefficientwise reduction $\widehat{\mathscr{O}}[x_1,\dots,x_m] \to k[x_1,\dots,x_m]$ to the
residue field. -/
noncomputable def residueMvPoly (m : ℕ) :
    MvPolynomial (Fin m) O →+* MvPolynomial (Fin m) (ResidueField O) :=
  MvPolynomial.map (residue O)

theorem residueMvPoly_def (m : ℕ) :
    residueMvPoly O m = MvPolynomial.map (residue O) :=
  rfl

@[simp]
theorem stepMatrix_levelMatrix (n l : ℕ) (A : Matrix (Fin n) (Fin n) O) :
    stepMatrix O n l (levelMatrix O n (l + 1) A) = levelMatrix O n l A := by
  ext i j
  exact levelMap_levelProj O l (A i j)

@[simp]
theorem residueLevelMatrix_levelMatrix (n l : ℕ) (A : Matrix (Fin n) (Fin n) O) :
    residueLevelMatrix O n l (levelMatrix O n (l + 1) A) = residueMatrix O n A := by
  ext i j
  exact levelToResidue_levelProj O l (A i j)

@[simp]
theorem residueLevelMatrix_stepMatrix (n l : ℕ)
    (A : Matrix (Fin n) (Fin n) (levelRing O (l + 1 + 1))) :
    residueLevelMatrix O n l (stepMatrix O n (l + 1) A) = residueLevelMatrix O n (l + 1) A := by
  ext i j
  exact levelToResidue_levelMap O l (A i j)

@[simp]
theorem stepPoly_levelPoly (l : ℕ) (F : Polynomial O) :
    stepPoly O l (levelPoly O (l + 1) F) = levelPoly O l F := by
  ext d
  rw [stepPoly, levelPoly, levelPoly, Polynomial.coe_mapRingHom, Polynomial.coe_mapRingHom,
    Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_map,
    Polynomial.coeff_map, levelMap_levelProj]

@[simp]
theorem residueLevelPoly_levelPoly (l : ℕ) (F : Polynomial O) :
    residueLevelPoly O l (levelPoly O (l + 1) F) = residuePoly O F := by
  ext d
  rw [residueLevelPoly, levelPoly, residuePoly, Polynomial.coe_mapRingHom,
    Polynomial.coe_mapRingHom, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
    Polynomial.coeff_map, Polynomial.coeff_map, levelToResidue_levelProj]

@[simp]
theorem residueLevelPoly_stepPoly (l : ℕ) (F : Polynomial (levelRing O (l + 1 + 1))) :
    residueLevelPoly O l (stepPoly O (l + 1) F) = residueLevelPoly O (l + 1) F := by
  ext d
  rw [residueLevelPoly, stepPoly, residueLevelPoly, Polynomial.coe_mapRingHom,
    Polynomial.coe_mapRingHom, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
    Polynomial.coeff_map, Polynomial.coeff_map, levelToResidue_levelMap]

@[simp]
theorem stepMvPoly_levelMvPoly (m l : ℕ) (F : MvPolynomial (Fin m) O) :
    stepMvPoly O m l (levelMvPoly O m (l + 1) F) = levelMvPoly O m l F := by
  refine MvPolynomial.ext _ _ fun s ↦ ?_
  rw [stepMvPoly, levelMvPoly, levelMvPoly, MvPolynomial.coeff_map, MvPolynomial.coeff_map,
    MvPolynomial.coeff_map, levelMap_levelProj]

@[simp]
theorem residueLevelMvPoly_levelMvPoly (m l : ℕ) (F : MvPolynomial (Fin m) O) :
    residueLevelMvPoly O m l (levelMvPoly O m (l + 1) F) = residueMvPoly O m F := by
  refine MvPolynomial.ext _ _ fun s ↦ ?_
  rw [residueLevelMvPoly, levelMvPoly, residueMvPoly, MvPolynomial.coeff_map,
    MvPolynomial.coeff_map, MvPolynomial.coeff_map, levelToResidue_levelProj]

@[simp]
theorem residueLevelMvPoly_stepMvPoly (m l : ℕ)
    (F : MvPolynomial (Fin m) (levelRing O (l + 1 + 1))) :
    residueLevelMvPoly O m l (stepMvPoly O m (l + 1) F) = residueLevelMvPoly O m (l + 1) F := by
  refine MvPolynomial.ext _ _ fun s ↦ ?_
  rw [residueLevelMvPoly, stepMvPoly, residueLevelMvPoly, MvPolynomial.coeff_map,
    MvPolynomial.coeff_map, MvPolynomial.coeff_map, levelToResidue_levelMap]

private theorem map_algebraMap_matrix {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (n : ℕ) (a : R) :
    φ.mapMatrix (algebraMap R (Matrix (Fin n) (Fin n) R) a) =
      algebraMap S (Matrix (Fin n) (Fin n) S) (φ a) := by
  ext i j
  simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply, apply_ite φ]

private theorem map_eval₂_poly {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {n : ℕ} (F : Polynomial R) (B : Matrix (Fin n) (Fin n) R) :
    φ.mapMatrix (Polynomial.aeval B F) =
      Polynomial.aeval (φ.mapMatrix B) (Polynomial.mapRingHom φ F) := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial k a =>
    simp only [Polynomial.coe_mapRingHom, Polynomial.map_monomial, Polynomial.aeval_monomial,
      map_mul, map_pow]
    rw [map_algebraMap_matrix]

theorem stepPoly_eval (n l : ℕ) (F : Polynomial (levelRing O (l + 1)))
    (B : Matrix (Fin n) (Fin n) (levelRing O (l + 1))) :
    stepMatrix O n l (Polynomial.aeval B F) =
      Polynomial.aeval (stepMatrix O n l B) (stepPoly O l F) :=
  map_eval₂_poly (levelMap O l) F B

theorem levelPoly_eval (n l : ℕ) (F : Polynomial O) (B : Matrix (Fin n) (Fin n) O) :
    levelMatrix O n l (Polynomial.aeval B F) =
      Polynomial.aeval (levelMatrix O n l B) (levelPoly O l F) :=
  map_eval₂_poly (levelProj O l) F B

theorem residuePoly_eval (n : ℕ) (F : Polynomial O) (B : Matrix (Fin n) (Fin n) O) :
    residueMatrix O n (Polynomial.aeval B F) =
      Polynomial.aeval (residueMatrix O n B) (residuePoly O F) :=
  map_eval₂_poly (residue O) F B

private theorem map_matrixMonomial {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {m n : ℕ} (B : Fin m → Matrix (Fin n) (Fin n) R) (d : Fin m →₀ ℕ) :
    φ.mapMatrix (matrixMonomial B d) = matrixMonomial (fun i ↦ φ.mapMatrix (B i)) d := by
  have haux : ∀ l : List (Fin m),
      φ.mapMatrix ((l.map fun i ↦ B i ^ d i).prod) =
        (l.map fun i ↦ (φ.mapMatrix (B i)) ^ d i).prod := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.prod_cons, map_mul, map_pow, ih]
  exact haux (List.finRange m)

private theorem map_smul_matrix {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {n : ℕ} (a : R) (M : Matrix (Fin n) (Fin n) R) :
    φ.mapMatrix (a • M) = φ a • φ.mapMatrix M := by
  ext u v
  simp

private theorem map_evalMvMatrix {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {m n : ℕ} (B : Fin m → Matrix (Fin n) (Fin n) R) (F : MvPolynomial (Fin m) R) :
    φ.mapMatrix (evalMvMatrix B F) =
      evalMvMatrix (fun i ↦ φ.mapMatrix (B i)) (MvPolynomial.map φ F) := by
  induction F using MvPolynomial.induction_on' with
  | add p q hp hq => simp [evalMvMatrix_add, map_add, hp, hq]
  | monomial d a =>
    rw [evalMvMatrix_monomial, MvPolynomial.map_monomial, evalMvMatrix_monomial,
      map_smul_matrix, map_matrixMonomial]

theorem stepMvPoly_eval (m n l : ℕ) (F : MvPolynomial (Fin m) (levelRing O (l + 1)))
    (B : Fin m → Matrix (Fin n) (Fin n) (levelRing O (l + 1))) :
    stepMatrix O n l (evalMvMatrix B F) =
      evalMvMatrix (fun i ↦ stepMatrix O n l (B i)) (stepMvPoly O m l F) :=
  map_evalMvMatrix (levelMap O l) B F

theorem levelMvPoly_eval (m n l : ℕ) (F : MvPolynomial (Fin m) O)
    (B : Fin m → Matrix (Fin n) (Fin n) O) :
    levelMatrix O n l (evalMvMatrix B F) =
      evalMvMatrix (fun i ↦ levelMatrix O n l (B i)) (levelMvPoly O m l F) :=
  map_evalMvMatrix (levelProj O l) B F

theorem residueMvPoly_eval (m n : ℕ) (F : MvPolynomial (Fin m) O)
    (B : Fin m → Matrix (Fin n) (Fin n) O) :
    residueMatrix O n (evalMvMatrix B F) =
      evalMvMatrix (fun i ↦ residueMatrix O n (B i)) (residueMvPoly O m F) :=
  map_evalMvMatrix (residue O) B F

end MatrixAndPolyMaps

section InverseLimit

variable (O : Type*) [CommRing O] [IsLocalRing O]

/-- The inverse limit $\varprojlim_{j \ge 1} \mathrm{M}_n(\mathscr{O}_j)$ of compatible matrix
sequences along the transition maps $\theta_j : \mathrm{M}_n(\mathscr{O}_{j+1}) \to
\mathrm{M}_n(\mathscr{O}_j)$. -/
noncomputable def CompatibleMatrixSeq (n : ℕ) :
    Subring (∀ j : ℕ, Matrix (Fin n) (Fin n) (levelRing O (j + 1))) where
  carrier := { X | ∀ j : ℕ, stepMatrix O n (j + 1) (X (j + 1)) = X j }
  mul_mem' {X Y} hX hY j := by simp [map_mul, hX j, hY j]
  one_mem' j := by simp
  add_mem' {X Y} hX hY j := by simp [map_add, hX j, hY j]
  zero_mem' j := by simp
  neg_mem' {X} hX j := by simp [map_neg, hX j]

@[ext]
theorem CompatibleMatrixSeq.ext {n : ℕ} {X Y : CompatibleMatrixSeq O n}
    (h : ∀ j : ℕ, X.1 j = Y.1 j) : X = Y :=
  Subtype.ext (funext h)

/-- The canonical ring isomorphism $\mathscr{T} : \widehat{\mathscr{O}} \simeq+*
\mathrm{AdicCompletion}\ \mathfrak{m}\ \widehat{\mathscr{O}}$ for a complete local ring
$\widehat{\mathscr{O}}$. -/
noncomputable def ringCompletionEquiv [IsAdicComplete (maximalIdeal O) O] :
    O ≃+* AdicCompletion (maximalIdeal O) O :=
  (AdicCompletion.ofAlgEquiv (maximalIdeal O)).toRingEquiv

/-- The entrywise ring isomorphism $\mathfrak{T} : \mathrm{M}_n(\widehat{\mathscr{O}}) \simeq+*
\mathrm{M}_n(\mathrm{AdicCompletion}\ \mathfrak{m}\ \widehat{\mathscr{O}})$. -/
noncomputable def matrixCompletionEquiv [IsAdicComplete (maximalIdeal O) O] (n : ℕ) :
    Matrix (Fin n) (Fin n) O ≃+*
      Matrix (Fin n) (Fin n) (AdicCompletion (maximalIdeal O) O) :=
  (ringCompletionEquiv O).mapMatrix

/-- Canonical ring isomorphism identifying $\widehat{\mathscr{O}} / (\mathfrak{m}^k \cdot \top)$
with $\mathscr{O}_k = \widehat{\mathscr{O}} / \mathfrak{m}^k$. -/
def levelSmulTopEquiv (k : ℕ) :
    (O ⧸ (maximalIdeal O ^ k • ⊤ : Ideal O)) ≃+* levelRing O k :=
  (Ideal.quotientEquivAlgOfEq O (Ideal.mul_top ((maximalIdeal O) ^ k))).toRingEquiv

private theorem subsingleton_quotient_pow_zero :
    Subsingleton (O ⧸ (maximalIdeal O ^ 0 • ⊤ : Ideal O)) := by
  have htop : (maximalIdeal O ^ 0 • ⊤ : Ideal O) = ⊤ := by simp
  rw [htop]
  exact Ideal.Quotient.subsingleton_iff.mpr rfl

/-- The canonical ring isomorphism $\mathfrak{T}^* :
\mathrm{M}_n(\mathrm{AdicCompletion}\ \mathfrak{m}\ \widehat{\mathscr{O}}) \simeq+*
\varprojlim_{j \ge 1} \mathrm{M}_n(\mathscr{O}_j)$ commuting matrices with the inverse limit. -/
noncomputable def matrixLimEquiv (n : ℕ) :
    Matrix (Fin n) (Fin n) (AdicCompletion (maximalIdeal O) O) ≃+*
      CompatibleMatrixSeq O n where
  toFun M :=
    ⟨fun j u v ↦ levelSmulTopEquiv O (j + 1) ((M u v).val (j + 1)), fun j ↦ by
      ext u v
      have hcomp := (M u v).property (Nat.le_succ (j + 1))
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective ((M u v).val (j + 1 + 1))
      change Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ (j + 1)))
          (levelSmulTopEquiv O (j + 1 + 1) ((M u v).val (j + 1 + 1))) =
        levelSmulTopEquiv O (j + 1) ((M u v).val (j + 1))
      rw [← hcomp, ← hr]
      rfl⟩
  invFun X :=
    Matrix.of fun u v ↦
      ⟨fun k ↦ match k with
        | 0 => Ideal.Quotient.mk _ 0
        | j + 1 => (levelSmulTopEquiv O (j + 1)).symm (X.1 j u v),
        fun {a b} hab ↦ by
          cases a with
          | zero =>
            have : Subsingleton (O ⧸ (maximalIdeal O ^ 0 • ⊤ : Ideal O)) :=
              subsingleton_quotient_pow_zero O
            exact Subsingleton.elim _ _
          | succ a' =>
            cases b with
            | zero => omega
            | succ b' =>
              have hab' : a' ≤ b' := Nat.le_of_succ_le_succ hab
              obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab'
              induction d with
              | zero => simp
              | succ d ih =>
                have hstep : stepMatrix O n (a' + d + 1) (X.1 (a' + d + 1)) = X.1 (a' + d) :=
                  X.2 (a' + d)
                have huv : levelMap O (a' + d + 1) (X.1 (a' + d + 1) u v) =
                    X.1 (a' + d) u v :=
                  congr_fun (congr_fun hstep u) v
                have hinner : AdicCompletion.transitionMap (maximalIdeal O) O
                    (by omega : a' + 1 ≤ a' + (d + 1) + 1)
                    ((levelSmulTopEquiv O (a' + (d + 1) + 1)).symm (X.1 (a' + (d + 1)) u v)) =
                    AdicCompletion.transitionMap (maximalIdeal O) O (by omega : a' + 1 ≤ a' + d + 1)
                      ((levelSmulTopEquiv O (a' + d + 1)).symm (X.1 (a' + d) u v)) := by
                  have hidx : a' + (d + 1) = a' + d + 1 := by omega
                  have hx : (levelSmulTopEquiv O (a' + (d + 1) + 1)).symm (X.1 (a' + (d + 1)) u v) =
                      (levelSmulTopEquiv O (a' + d + 1 + 1)).symm (X.1 (a' + d + 1) u v) := by
                    cases hidx
                    rfl
                  rw [hx, ← huv]
                  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (X.1 (a' + d + 1) u v)
                  rw [← hr]
                  rfl
                exact hinner.trans (ih (by omega) (by omega))⟩
  left_inv M := by
    ext u v k
    cases k with
    | zero =>
      have : Subsingleton (O ⧸ (maximalIdeal O ^ 0 • ⊤ : Ideal O)) :=
        subsingleton_quotient_pow_zero O
      exact Subsingleton.elim _ _
    | succ j =>
      exact Equiv.symm_apply_apply (levelSmulTopEquiv O (j + 1)).toEquiv ((M u v).val (j + 1))
  right_inv X := by
    ext j u v
    exact Equiv.apply_symm_apply (levelSmulTopEquiv O (j + 1)).toEquiv (X.1 j u v)
  map_mul' M N := by
    apply Subtype.ext
    funext j
    ext u v
    change levelSmulTopEquiv O (j + 1) (((M * N) u v).val (j + 1)) =
      ∑ x, levelSmulTopEquiv O (j + 1) ((M u x).val (j + 1)) *
        levelSmulTopEquiv O (j + 1) ((N x v).val (j + 1))
    simp [Matrix.mul_apply, map_sum, map_mul]
  map_add' M N := by
    apply Subtype.ext
    funext j
    ext u v
    change levelSmulTopEquiv O (j + 1) (((M + N) u v).val (j + 1)) =
      levelSmulTopEquiv O (j + 1) ((M u v).val (j + 1)) +
        levelSmulTopEquiv O (j + 1) ((N u v).val (j + 1))
    simp [map_add]

/-- The composite canonical ring isomorphism $\mathscr{T}^* = \mathfrak{T}^* \circ \mathfrak{T} :
\mathrm{M}_n(\widehat{\mathscr{O}}) \simeq+* \varprojlim_{j \ge 1} \mathrm{M}_n(\mathscr{O}_j)$. -/
noncomputable def matrixProjLimEquiv [IsAdicComplete (maximalIdeal O) O] (n : ℕ) :
    Matrix (Fin n) (Fin n) O ≃+* CompatibleMatrixSeq O n :=
  (matrixCompletionEquiv O n).trans (matrixLimEquiv O n)

@[simp]
theorem matrixProjLimEquiv_apply [IsAdicComplete (maximalIdeal O) O] (n : ℕ)
    (A : Matrix (Fin n) (Fin n) O) (j : ℕ) :
    (matrixProjLimEquiv O n A).1 j = levelMatrix O n (j + 1) A := by
  ext u v
  simp [matrixProjLimEquiv, matrixCompletionEquiv, matrixLimEquiv, ringCompletionEquiv,
    levelSmulTopEquiv, levelMatrix]
  rfl

/-- Commutativity of univariate polynomial evaluation with the inverse-limit isomorphism
$\mathscr{T}^*$. -/
theorem matrixProjLimEquiv_aeval [IsAdicComplete (maximalIdeal O) O] (n : ℕ)
    (H : Polynomial O) (B : Matrix (Fin n) (Fin n) O) (j : ℕ) :
    (matrixProjLimEquiv O n (Polynomial.aeval B H)).1 j =
      Polynomial.aeval ((matrixProjLimEquiv O n B).1 j) (levelPoly O (j + 1) H) := by
  rw [matrixProjLimEquiv_apply, matrixProjLimEquiv_apply, levelPoly_eval]

/-- Commutativity of multivariable polynomial evaluation with the inverse-limit isomorphism
$\mathscr{T}^*$. -/
theorem matrixProjLimEquiv_mvAeval [IsAdicComplete (maximalIdeal O) O] (m n : ℕ)
    (H : MvPolynomial (Fin m) O) (B : Fin m → Matrix (Fin n) (Fin n) O) (j : ℕ) :
    (matrixProjLimEquiv O n (evalMvMatrix B H)).1 j =
      evalMvMatrix (fun i ↦ (matrixProjLimEquiv O n (B i)).1 j)
        (levelMvPoly O m (j + 1) H) := by
  simp only [matrixProjLimEquiv_apply, levelMvPoly_eval]

end InverseLimit

end Papers.arxiv_2602_04576
