module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Math Dicker, "Adolf Hurwitz and the
   Fundamental Theorem of Galois Theorie: The Königsberg Lectures of 1890-1891",
   arXiv:2604.16122 (v1), https://arxiv.org/abs/2604.16122v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Papers.arxiv_2604_16122.Setup
import PaperLib.FieldTheory.Galois.HurwitzResolvent
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Fintype.Perm
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem

/-!
# Hurwitz's Universal Resolvent, Differentiation Identity, and Rational Reconstruction

Formalization of Hurwitz's 1 July 1909 resolvent construction (`artikel1.tex:125-236` and
Footnote 1 at `artikel1.tex:309-315`) under the standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2604_16122.hurwitzUnivPoly`: universal resolvent polynomial
  `∏ σ, (X - C (∑ k, x (σ k) * u k))` over `MvPolynomial (Fin n) L`.
- `Papers.arxiv_2604_16122.hurwitzUnivPolySubfield`: descent of `hurwitzUnivPoly` to
  `Polynomial (MvPolynomial (Fin n) ↥R)` via `MvPolynomial.esymmAlgEquiv` when the elementary
  symmetric functions of `x` lie in `R : Subfield L`, with coefficient `j` (corresponding to
  `A_{n! - j}`) homogeneous of degree `n! - j`.
- `Papers.arxiv_2604_16122.pderiv_polynomial_eval` and
  `Papers.arxiv_2604_16122.hurwitzUnivPoly_pderiv_identity`: partial differentiation identity
  `F'(V_σ) * x (σ k) + ∑ j, (∂A_j / ∂u_k) * V_σ ^ j = 0`.
- `Papers.arxiv_2604_16122.hurwitzSpecPoly`, `Papers.arxiv_2604_16122.hurwitzRatNumer`,
  `Papers.arxiv_2604_16122.hurwitzRatDenom`, and `Papers.arxiv_2604_16122.hurwitzRatFun`:
  specialization at integer weights `a : Fin n → ℤ` and rational functions `R_k ∈ RatFunc ↥R`
  recovering `R_k(V_σ) = x (σ k)`.
- `Papers.arxiv_2604_16122.adjoin_range_eq_adjoin_hurwitzLinearForm` and
  `Papers.arxiv_2604_16122.exists_poly_eval₂_eq_of_mem_adjoin_range`: field equality
  `R(x_0, ..., x_{n-1}) = R(V_1)` and polynomial representation `y = Φ(V_1)` for `Φ ∈ R[X]`.

## Source correspondence

- `artikel1.tex:125-152` (rational reconstruction `R_k(V_i)` and linear form reconstruction)
- `artikel1.tex:169-186` (universal Hurwitz polynomial `F(v)` and homogeneity)
- `artikel1.tex:194-236` (differentiation identity, nonzero denominators, `R_k` tableau)
- `artikel1.tex:309-315` (Footnote 1: primitive element and polynomial representation `Φ(V_1)`)
-/

namespace Papers.arxiv_2604_16122

public section

open scoped BigOperators

section UniversalHurwitzPolynomial

/-- The universal Hurwitz polynomial
`F(v) = ∏ σ : Perm (Fin n), (v - ∑ k, x (σ k) * u_k)` in `Polynomial (MvPolynomial (Fin n) L)`
(`artikel1.tex:170-178`). -/
noncomputable def hurwitzUnivPoly {n : ℕ} {L : Type*} [Field L] (x : Fin n → L) :
    Polynomial (MvPolynomial (Fin n) L) :=
  ∏ σ : Equiv.Perm (Fin n),
    (Polynomial.X -
      Polynomial.C (∑ k : Fin n, MvPolynomial.C (x (σ k)) * MvPolynomial.X k))

theorem hurwitzUnivPoly_def {n : ℕ} {L : Type*} [Field L] (x : Fin n → L) :
    hurwitzUnivPoly x =
      ∏ σ : Equiv.Perm (Fin n),
        (Polynomial.X -
          Polynomial.C (∑ k : Fin n, MvPolynomial.C (x (σ k)) * MvPolynomial.X k)) := by
  rfl

theorem hurwitzUnivPoly_monic {n : ℕ} {L : Type*} [Field L] (x : Fin n → L) :
    (hurwitzUnivPoly x).Monic := by
  rw [hurwitzUnivPoly_def]
  exact Polynomial.monic_prod_of_monic _ _ (fun _ _ ↦ Polynomial.monic_X_sub_C _)

theorem hurwitzUnivPoly_natDegree {n : ℕ} {L : Type*} [Field L] (x : Fin n → L) :
    (hurwitzUnivPoly x).natDegree = Nat.factorial n := by
  rw [hurwitzUnivPoly_def,
    Polynomial.natDegree_prod_of_monic _ _ (fun _ _ ↦ Polynomial.monic_X_sub_C _),
    Finset.sum_congr rfl (fun σ _ ↦ Polynomial.natDegree_X_sub_C _)]
  simp [Fintype.card_perm]

theorem hurwitzUnivPoly_eval_eq_zero {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (σ : Equiv.Perm (Fin n)) :
    (hurwitzUnivPoly x).eval
      (∑ k : Fin n, MvPolynomial.C (x (σ k)) * MvPolynomial.X k) = 0 := by
  rw [hurwitzUnivPoly_def, Polynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ σ) ?_
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]

private noncomputable def formalUnivPoly (n : ℕ) (A : Type*) [CommRing A] :
    Polynomial (MvPolynomial (Fin n) (MvPolynomial (Fin n) A)) :=
  ∏ σ : Equiv.Perm (Fin n),
    (Polynomial.X - Polynomial.C (∑ k : Fin n,
      MvPolynomial.C (MvPolynomial.X k : MvPolynomial (Fin n) A) * MvPolynomial.X (σ k)))

private lemma formalUnivPoly_coeff_isSymmetric (n : ℕ) (A : Type*) [CommRing A] (j : ℕ) :
    ((formalUnivPoly n A).coeff j).IsSymmetric := by
  intro τ
  let rHom : MvPolynomial (Fin n) (MvPolynomial (Fin n) A) →+*
      MvPolynomial (Fin n) (MvPolynomial (Fin n) A) :=
    (MvPolynomial.rename τ).toRingHom
  have hmap : (formalUnivPoly n A).map rHom = formalUnivPoly n A := by
    rw [formalUnivPoly, Polynomial.map_prod]
    refine Fintype.prod_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ ?_
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    congr 2
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [rHom]
  calc
    MvPolynomial.rename τ ((formalUnivPoly n A).coeff j)
      = ((formalUnivPoly n A).map rHom).coeff j := by
        rw [Polynomial.coeff_map]
        rfl
    _ = (formalUnivPoly n A).coeff j := by rw [hmap]

/-- Descent of the universal Hurwitz polynomial to `Polynomial (MvPolynomial (Fin n) ↥R)`
when all elementary symmetric polynomials of `x` lie in `R : Subfield L` (`artikel1.tex:180-185`):
its `j`-th coefficient corresponds to `A_{n! - j}` as a polynomial in `u_0, ..., u_{n-1}` over
`R`. -/
noncomputable def hurwitzUnivPolySubfield {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R) :
    Polynomial (MvPolynomial (Fin n) ↥R) :=
  ∑ j ∈ Finset.range (Nat.factorial n + 1),
    Polynomial.monomial j
      (MvPolynomial.aeval
        (fun k : Fin n ↦ MvPolynomial.C
          (⟨MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L ((k : ℕ) + 1)),
            hx_symm ((k : ℕ) + 1)⟩ : ↥R))
        ((MvPolynomial.esymmAlgEquiv (Fin n) (MvPolynomial (Fin n) ↥R)
          (Fintype.card_fin n)).symm
          ⟨(formalUnivPoly n ↥R).coeff j,
            formalUnivPoly_coeff_isSymmetric n ↥R j⟩))

private lemma map_evalSymm_eq {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (c : MvPolynomial.symmetricSubalgebra (Fin n) (MvPolynomial (Fin n) ↥R)) :
    MvPolynomial.map R.subtype
      (MvPolynomial.aeval
        (fun k : Fin n ↦ MvPolynomial.C
          (⟨MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L ((k : ℕ) + 1)),
            hx_symm ((k : ℕ) + 1)⟩ : ↥R))
        ((MvPolynomial.esymmAlgEquiv (Fin n) (MvPolynomial (Fin n) ↥R)
          (Fintype.card_fin n)).symm c)) =
      MvPolynomial.eval₂Hom (MvPolynomial.map R.subtype)
        (fun i ↦ MvPolynomial.C (x i)) c.1 := by
  let S := MvPolynomial (Fin n) ↥R
  let φ : S →+* MvPolynomial (Fin n) L := MvPolynomial.map R.subtype
  let ψ : MvPolynomial (Fin n) S →+* MvPolynomial (Fin n) L :=
    MvPolynomial.eval₂Hom φ (fun i ↦ MvPolynomial.C (x i))
  let eR : Fin n → S := fun k ↦ MvPolynomial.C
    ⟨MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L ((k : ℕ) + 1)),
      hx_symm ((k : ℕ) + 1)⟩
  let E := (MvPolynomial.esymmAlgEquiv (Fin n) S (Fintype.card_fin n)).symm c
  have hc : c.1 =
      MvPolynomial.aeval (fun i : Fin n ↦ MvPolynomial.esymm (Fin n) S ((i : ℕ) + 1)) E := by
    have hEq := congrArg Subtype.val
      ((MvPolynomial.esymmAlgEquiv (Fin n) S (Fintype.card_fin n)).apply_symm_apply c)
    rw [MvPolynomial.esymmAlgEquiv_apply, MvPolynomial.esymmAlgHom_apply] at hEq
    exact hEq.symm
  have hlhs : φ (MvPolynomial.aeval eR E) =
      MvPolynomial.eval₂ φ (fun k : Fin n ↦ MvPolynomial.C
        (MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L ((k : ℕ) + 1)))) E := by
    rw [MvPolynomial.aeval_def, MvPolynomial.hom_eval₂]
    have hcomp : φ.comp (algebraMap S S) = φ := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp
      · intro k
        simp
    have hgen : (fun k : Fin n ↦ φ (eR k)) = fun k : Fin n ↦ MvPolynomial.C
        (MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L ((k : ℕ) + 1))) := by
      funext k
      dsimp only [φ, eR]
      rw [MvPolynomial.map_C]
      rfl
    rw [hcomp, hgen]
  have hrhs : ψ c.1 =
      MvPolynomial.eval₂ φ (fun k : Fin n ↦ MvPolynomial.C
        (MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L ((k : ℕ) + 1)))) E := by
    rw [hc, MvPolynomial.aeval_def, MvPolynomial.hom_eval₂]
    have hcomp : ψ.comp (algebraMap S (MvPolynomial (Fin n) S)) = φ := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp [ψ, MvPolynomial.algebraMap_eq]
      · intro k
        simp [ψ, MvPolynomial.algebraMap_eq]
    have hgen : (fun k : Fin n ↦ ψ (MvPolynomial.esymm (Fin n) S ((k : ℕ) + 1))) =
        fun k : Fin n ↦ MvPolynomial.C
          (MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L ((k : ℕ) + 1))) := by
      funext k
      simp only [ψ, MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.eval₂Hom_X',
        MvPolynomial.eval_X]
    rw [hcomp, hgen]
  exact hlhs.trans hrhs.symm

theorem hurwitzUnivPolySubfield_map_eq {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R) :
    (hurwitzUnivPolySubfield x R hx_symm).map (MvPolynomial.map R.subtype) =
      hurwitzUnivPoly x := by
  let φ : MvPolynomial (Fin n) ↥R →+* MvPolynomial (Fin n) L := MvPolynomial.map R.subtype
  let ψ : MvPolynomial (Fin n) (MvPolynomial (Fin n) ↥R) →+* MvPolynomial (Fin n) L :=
    MvPolynomial.eval₂Hom φ (fun i ↦ MvPolynomial.C (x i))
  have hformal : (formalUnivPoly n ↥R).map ψ = hurwitzUnivPoly x := by
    rw [formalUnivPoly, hurwitzUnivPoly_def, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun σ _ ↦ ?_
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    congr 2
    simp only [ψ, map_sum, map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', φ,
      MvPolynomial.map_X]
    refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [hurwitzUnivPolySubfield, Polynomial.map_sum]
  have hterm : ∀ j ∈ Finset.range (Nat.factorial n + 1),
      (Polynomial.monomial j
        (MvPolynomial.aeval
          (fun k : Fin n ↦ MvPolynomial.C
            (⟨MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L ((k : ℕ) + 1)),
              hx_symm ((k : ℕ) + 1)⟩ : ↥R))
          ((MvPolynomial.esymmAlgEquiv (Fin n) (MvPolynomial (Fin n) ↥R)
            (Fintype.card_fin n)).symm
            ⟨(formalUnivPoly n ↥R).coeff j,
              formalUnivPoly_coeff_isSymmetric n ↥R j⟩))).map φ =
        Polynomial.monomial j ((hurwitzUnivPoly x).coeff j) := by
    intro j _
    rw [Polynomial.map_monomial]
    congr 1
    rw [map_evalSymm_eq x R hx_symm]
    change ψ ((formalUnivPoly n ↥R).coeff j) = (hurwitzUnivPoly x).coeff j
    rw [← Polynomial.coeff_map, hformal]
  rw [Finset.sum_congr rfl hterm]
  have hdeg := hurwitzUnivPoly_natDegree x
  conv_rhs => rw [Polynomial.as_sum_range (hurwitzUnivPoly x), hdeg]

theorem hurwitzUnivPolySubfield_monic {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R) :
    (hurwitzUnivPolySubfield x R hx_symm).Monic := by
  have hinj : Function.Injective (MvPolynomial.map R.subtype :
      MvPolynomial (Fin n) ↥R →+* MvPolynomial (Fin n) L) :=
    MvPolynomial.map_injective R.subtype R.subtype_injective
  have hlc : (MvPolynomial.map R.subtype)
      (hurwitzUnivPolySubfield x R hx_symm).leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_map_of_injective hinj, hurwitzUnivPolySubfield_map_eq]
    exact hurwitzUnivPoly_monic x
  apply hinj
  simpa using hlc

theorem hurwitzUnivPolySubfield_natDegree {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R) :
    (hurwitzUnivPolySubfield x R hx_symm).natDegree = Nat.factorial n := by
  have hinj : Function.Injective (MvPolynomial.map R.subtype :
      MvPolynomial (Fin n) ↥R →+* MvPolynomial (Fin n) L) :=
    MvPolynomial.map_injective R.subtype R.subtype_injective
  rw [← Polynomial.natDegree_map_eq_of_injective hinj, hurwitzUnivPolySubfield_map_eq]
  exact hurwitzUnivPoly_natDegree x

private lemma prod_X_sub_C_linear_homog {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (s : Finset (Equiv.Perm (Fin n))) :
    let p : Polynomial (MvPolynomial (Fin n) L) :=
      ∏ σ ∈ s, (Polynomial.X -
        Polynomial.C (∑ k : Fin n, MvPolynomial.C (x (σ k)) * MvPolynomial.X k))
    (∀ j > s.card, p.coeff j = 0) ∧
      (∀ j : ℕ, (p.coeff j).IsHomogeneous (s.card - j)) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty]
    refine ⟨fun j hj ↦ ?_, fun j ↦ ?_⟩
    · rw [Polynomial.coeff_one]
      exact ite_eq_right_iff.mpr fun h ↦ by omega
    · by_cases hj : j = 0
      · subst hj
        simpa using MvPolynomial.isHomogeneous_one (Fin n) L
      · rw [Polynomial.coeff_one, ite_eq_right_iff.mpr fun h ↦ absurd h hj]
        exact MvPolynomial.isHomogeneous_zero (Fin n) L _
  | @insert σ s hσ ih =>
    obtain ⟨ih_zero, ih_hom⟩ := ih
    let Lσ : MvPolynomial (Fin n) L :=
      ∑ k : Fin n, MvPolynomial.C (x (σ k)) * MvPolynomial.X k
    have hLσ_hom : Lσ.IsHomogeneous 1 :=
      MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ ↦ MvPolynomial.isHomogeneous_C_mul_X _ _
    let q : Polynomial (MvPolynomial (Fin n) L) :=
      ∏ τ ∈ s, (Polynomial.X -
        Polynomial.C (∑ k : Fin n, MvPolynomial.C (x (τ k)) * MvPolynomial.X k))
    dsimp only
    rw [Finset.prod_insert hσ, Finset.card_insert_of_notMem hσ]
    have hexpand : ∀ j : ℕ,
        ((Polynomial.X - Polynomial.C Lσ) * q).coeff j =
          (Polynomial.X * q).coeff j - Lσ * q.coeff j := by
      intro j
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    refine ⟨fun j hj ↦ ?_, fun j ↦ ?_⟩
    · rw [hexpand j]
      have hq_j : q.coeff j = 0 := ih_zero j (by omega)
      have hXq : (Polynomial.X * q).coeff j = 0 := by
        cases j with
        | zero => simp
        | succ m =>
          rw [Polynomial.coeff_X_mul]
          exact ih_zero m (by omega)
      rw [hXq, hq_j, mul_zero, sub_zero]
    · rw [hexpand j]
      have hterm1 : ((Polynomial.X * q).coeff j).IsHomogeneous (s.card + 1 - j) := by
        cases j with
        | zero =>
          simp only [Polynomial.coeff_X_mul_zero]
          exact MvPolynomial.isHomogeneous_zero (Fin n) L _
        | succ m =>
          rw [Polynomial.coeff_X_mul]
          rw [show s.card + 1 - (m + 1) = s.card - m by omega]
          exact ih_hom m
      have hterm2 : (Lσ * q.coeff j).IsHomogeneous (s.card + 1 - j) := by
        by_cases hj : j ≤ s.card
        · have hdeg : 1 + (s.card - j) = s.card + 1 - j := by omega
          rw [← hdeg]
          exact hLσ_hom.mul (ih_hom j)
        · have hzero : q.coeff j = 0 := ih_zero j (by omega)
          rw [hzero, mul_zero]
          exact MvPolynomial.isHomogeneous_zero (Fin n) L _
      exact hterm1.sub hterm2

/-- Every coefficient `j` of `hurwitzUnivPoly x` is homogeneous of degree `n! - j`
in the formal weights `u_0, ..., u_{n-1}` (`artikel1.tex:181`). -/
theorem hurwitzUnivPoly_coeff_isHomogeneous {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (j : ℕ) :
    ((hurwitzUnivPoly x).coeff j).IsHomogeneous (Nat.factorial n - j) := by
  have h := (prod_X_sub_C_linear_homog x Finset.univ).2 j
  have hcard : (Finset.univ : Finset (Equiv.Perm (Fin n))).card = Nat.factorial n := by
    simp [Fintype.card_perm]
  rw [hcard] at h
  simpa [hurwitzUnivPoly_def] using h

/-- Every coefficient `j` (corresponding to `A_{n! - j}` in `F(v) = v^{n!} + A_1 v^{n! - 1} + ...
+ A_{n!}`) of `hurwitzUnivPolySubfield x R hx_symm` is a polynomial in `u_0, ..., u_{n-1}` over `R`
that is homogeneous of degree `n! - j` (`artikel1.tex:180-185`). -/
theorem hurwitzUnivPolySubfield_coeff_isHomogeneous {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R) (j : ℕ) :
    ((hurwitzUnivPolySubfield x R hx_symm).coeff j).IsHomogeneous (Nat.factorial n - j) := by
  refine MvPolynomial.IsHomogeneous.of_map R.subtype_injective ?_
  rw [← Polynomial.coeff_map, hurwitzUnivPolySubfield_map_eq]
  exact hurwitzUnivPoly_coeff_isHomogeneous x j

end UniversalHurwitzPolynomial

section DifferentiationIdentity

/-- Chain rule for `MvPolynomial.pderiv k` applied to `P.eval g` (`artikel1.tex:194-202`). -/
theorem pderiv_polynomial_eval {σ A : Type*} [CommRing A]
    (k : σ) (P : Polynomial (MvPolynomial σ A)) (g : MvPolynomial σ A) :
    MvPolynomial.pderiv k (P.eval g) =
      P.derivative.eval g * MvPolynomial.pderiv k g +
        ∑ j ∈ Finset.range (P.natDegree + 1), MvPolynomial.pderiv k (P.coeff j) * g ^ j :=
  Polynomial.pderiv_eval_chain k P g

/-- Hurwitz's partial differentiation identity (`artikel1.tex:194-202`):
`F'(L_σ) * x (σ k) + ∑ j < n!, (∂A_j / ∂u_k) * L_σ ^ j = 0`. -/
theorem hurwitzUnivPoly_pderiv_identity {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    let Lσ : MvPolynomial (Fin n) L :=
      ∑ i : Fin n, MvPolynomial.C (x (σ i)) * MvPolynomial.X i
    (hurwitzUnivPoly x).derivative.eval Lσ * MvPolynomial.C (x (σ k)) +
      ∑ j ∈ Finset.range (Nat.factorial n),
        MvPolynomial.pderiv k ((hurwitzUnivPoly x).coeff j) * Lσ ^ j = 0 := by
  intro Lσ
  have hev0 : (hurwitzUnivPoly x).eval Lσ = 0 := hurwitzUnivPoly_eval_eq_zero x σ
  have hpderiv0 : MvPolynomial.pderiv k ((hurwitzUnivPoly x).eval Lσ) = 0 := by
    rw [hev0, map_zero]
  have hpderiv_Lσ : MvPolynomial.pderiv k Lσ = MvPolynomial.C (x (σ k)) := by
    classical
    simp only [Lσ, map_sum, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X, Pi.single_apply]
    simp
  have hsum_range :
      ∑ j ∈ Finset.range ((hurwitzUnivPoly x).natDegree + 1),
          MvPolynomial.pderiv k ((hurwitzUnivPoly x).coeff j) * Lσ ^ j =
        ∑ j ∈ Finset.range (Nat.factorial n),
          MvPolynomial.pderiv k ((hurwitzUnivPoly x).coeff j) * Lσ ^ j := by
    rw [hurwitzUnivPoly_natDegree x, Finset.sum_range_succ]
    have hlead : (hurwitzUnivPoly x).coeff (Nat.factorial n) = 1 := by
      rw [← hurwitzUnivPoly_natDegree x, ← Polynomial.leadingCoeff]
      exact (hurwitzUnivPoly_monic x).leadingCoeff
    rw [hlead, MvPolynomial.pderiv_one, zero_mul, add_zero]
  rw [pderiv_polynomial_eval k (hurwitzUnivPoly x) Lσ, hpderiv_Lσ, hsum_range] at hpderiv0
  exact hpderiv0

end DifferentiationIdentity

section SpecializationAndRationalFunctions

/-- Specialization of `hurwitzUnivPolySubfield` at integer weights `a : Fin n → ℤ`
(`artikel1.tex:244-246`). -/
noncomputable def hurwitzSpecPoly {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ) : Polynomial ↥R :=
  (hurwitzUnivPolySubfield x R hx_symm).map (MvPolynomial.eval (fun k ↦ (a k : ↥R)))

theorem hurwitzSpecPoly_def {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ) :
    hurwitzSpecPoly x R hx_symm a =
      (hurwitzUnivPolySubfield x R hx_symm).map (MvPolynomial.eval (fun k ↦ (a k : ↥R))) := by
  rfl

private lemma eval_intCast_comp_map {n : ℕ} {L : Type*} [Field L]
    (R : Subfield L) (a : Fin n → ℤ) :
    R.subtype.comp (MvPolynomial.eval (fun k ↦ (a k : ↥R))) =
      (MvPolynomial.eval (fun k ↦ (a k : L))).comp (MvPolynomial.map R.subtype) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp
  · intro k
    simp

theorem hurwitzSpecPoly_map_eq {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ) :
    (hurwitzSpecPoly x R hx_symm a).map R.subtype =
      ∏ σ : Equiv.Perm (Fin n), (Polynomial.X - Polynomial.C (hurwitzLinearForm x a σ)) := by
  rw [hurwitzSpecPoly_def, Polynomial.map_map, eval_intCast_comp_map, ← Polynomial.map_map,
    hurwitzUnivPolySubfield_map_eq, hurwitzUnivPoly_def, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun σ _ ↦ ?_
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hurwitzLinearForm_apply]
  congr 2
  simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

theorem hurwitzSpecPoly_monic {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ) :
    (hurwitzSpecPoly x R hx_symm a).Monic := by
  rw [hurwitzSpecPoly_def]
  exact (hurwitzUnivPolySubfield_monic x R hx_symm).map _

theorem hurwitzSpecPoly_natDegree {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ) :
    (hurwitzSpecPoly x R hx_symm a).natDegree = Nat.factorial n := by
  rw [← Polynomial.natDegree_map_eq_of_injective R.subtype_injective, hurwitzSpecPoly_map_eq,
    Polynomial.natDegree_prod_of_monic _ _ (fun _ _ ↦ Polynomial.monic_X_sub_C _),
    Finset.sum_congr rfl (fun σ _ ↦ Polynomial.natDegree_X_sub_C _)]
  simp [Fintype.card_perm]

theorem hurwitzSpecPoly_eval₂_eq_zero {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) :
    (hurwitzSpecPoly x R hx_symm a).eval₂ R.subtype (hurwitzLinearForm x a σ) = 0 := by
  rw [← Polynomial.eval_map, hurwitzSpecPoly_map_eq, Polynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ σ) ?_
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]

/-- Numerator polynomial over `↥R` for the `k`-th rational reconstruction function `R_k`
(`artikel1.tex:196-209`). -/
noncomputable def hurwitzRatNumer {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ) (k : Fin n) : Polynomial ↥R :=
  -∑ j ∈ Finset.range (Nat.factorial n),
    Polynomial.C (MvPolynomial.eval (fun i ↦ (a i : ↥R))
      (MvPolynomial.pderiv k ((hurwitzUnivPolySubfield x R hx_symm).coeff j))) *
      Polynomial.X ^ j

theorem hurwitzRatNumer_def {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ) (k : Fin n) :
    hurwitzRatNumer x R hx_symm a k =
      -∑ j ∈ Finset.range (Nat.factorial n),
        Polynomial.C (MvPolynomial.eval (fun i ↦ (a i : ↥R))
          (MvPolynomial.pderiv k ((hurwitzUnivPolySubfield x R hx_symm).coeff j))) *
          Polynomial.X ^ j := by
  rfl

/-- Denominator polynomial `F'(v)` over `↥R` for the rational reconstruction functions `R_k`
(`artikel1.tex:225-235`). -/
noncomputable def hurwitzRatDenom {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ) : Polynomial ↥R :=
  (hurwitzSpecPoly x R hx_symm a).derivative

theorem hurwitzRatDenom_def {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ) :
    hurwitzRatDenom x R hx_symm a = (hurwitzSpecPoly x R hx_symm a).derivative := by
  rfl

/-- Rational function `R_k ∈ RatFunc ↥R` reconstructing `x (σ k)` from `V_σ`
(`artikel1.tex:130-152, 206-236`). -/
noncomputable def hurwitzRatFun {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ) (k : Fin n) : RatFunc ↥R :=
  algebraMap (Polynomial ↥R) (RatFunc ↥R) (hurwitzRatNumer x R hx_symm a k) /
    algebraMap (Polynomial ↥R) (RatFunc ↥R) (hurwitzRatDenom x R hx_symm a)

theorem hurwitzRatFun_def {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ) (k : Fin n) :
    hurwitzRatFun x R hx_symm a k =
      algebraMap (Polynomial ↥R) (RatFunc ↥R) (hurwitzRatNumer x R hx_symm a k) /
        algebraMap (Polynomial ↥R) (RatFunc ↥R) (hurwitzRatDenom x R hx_symm a) := by
  rfl

/-- Derivative formula `F'(V_σ) = ∏ τ ≠ σ, (V_σ - V_τ)` (`artikel1.tex:228`). -/
theorem hurwitzRatDenom_eval_eq_prod {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) :
    (hurwitzRatDenom x R hx_symm a).eval₂ R.subtype (hurwitzLinearForm x a σ) =
      ∏ τ ∈ Finset.univ.erase σ, (hurwitzLinearForm x a σ - hurwitzLinearForm x a τ) := by
  rw [hurwitzRatDenom_def, ← Polynomial.eval_map, ← Polynomial.derivative_map,
    hurwitzSpecPoly_map_eq]
  let q : Polynomial L :=
    ∏ τ ∈ Finset.univ.erase σ, (Polynomial.X - Polynomial.C (hurwitzLinearForm x a τ))
  have hsplit : (∏ τ : Equiv.Perm (Fin n),
      (Polynomial.X - Polynomial.C (hurwitzLinearForm x a τ))) =
      (Polynomial.X - Polynomial.C (hurwitzLinearForm x a σ)) * q := by
    simpa [q] using (Finset.mul_prod_erase Finset.univ
      (fun τ ↦ Polynomial.X - Polynomial.C (hurwitzLinearForm x a τ))
      (Finset.mem_univ σ)).symm
  rw [hsplit, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
    Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero]
  rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

theorem hurwitzRatDenom_eval_ne_zero {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    (σ : Equiv.Perm (Fin n)) :
    (hurwitzRatDenom x R hx_symm a).eval₂ R.subtype (hurwitzLinearForm x a σ) ≠ 0 := by
  rw [hurwitzRatDenom_eval_eq_prod]
  refine Finset.prod_ne_zero_iff.mpr fun τ hτ ↦ ?_
  have hne : τ ≠ σ := (Finset.mem_erase.mp hτ).1
  exact sub_ne_zero.mpr (fun h ↦ hne (ha_inj h).symm)

theorem hurwitzRatDenom_ne_zero {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ)) :
    hurwitzRatDenom x R hx_symm a ≠ 0 := by
  intro h0
  apply hurwitzRatDenom_eval_ne_zero x R hx_symm a ha_inj 1
  simp [h0]

theorem hurwitzRatNumer_div_denom_eq {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    (hurwitzRatNumer x R hx_symm a k).eval₂ R.subtype (hurwitzLinearForm x a σ) /
      (hurwitzRatDenom x R hx_symm a).eval₂ R.subtype (hurwitzLinearForm x a σ) =
      x (σ k) := by
  have hdenom_ne := hurwitzRatDenom_eval_ne_zero x R hx_symm a ha_inj σ
  rw [div_eq_iff hdenom_ne]
  let evA : MvPolynomial (Fin n) L →+* L := MvPolynomial.eval (fun i ↦ (a i : L))
  let Lσ : MvPolynomial (Fin n) L :=
    ∑ i : Fin n, MvPolynomial.C (x (σ i)) * MvPolynomial.X i
  have hev_Lσ : evA Lσ = hurwitzLinearForm x a σ := by
    simp only [evA, Lσ, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      hurwitzLinearForm_apply]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hterm1 :
      evA ((hurwitzUnivPoly x).derivative.eval Lσ) =
        (hurwitzRatDenom x R hx_symm a).eval₂ R.subtype (hurwitzLinearForm x a σ) := by
    rw [← hurwitzUnivPolySubfield_map_eq x R hx_symm, Polynomial.derivative_map,
      Polynomial.eval_map, Polynomial.hom_eval₂, ← eval_intCast_comp_map R a, hev_Lσ,
      ← Polynomial.eval₂_map, ← Polynomial.derivative_map, ← hurwitzSpecPoly_def,
      ← hurwitzRatDenom_def]
  have hev_x : evA (MvPolynomial.C (x (σ k))) = x (σ k) := by
    simp [evA]
  have hsum : evA (∑ j ∈ Finset.range (Nat.factorial n),
      MvPolynomial.pderiv k ((hurwitzUnivPoly x).coeff j) * Lσ ^ j) =
      -(hurwitzRatNumer x R hx_symm a k).eval₂ R.subtype (hurwitzLinearForm x a σ) := by
    rw [hurwitzRatNumer_def, Polynomial.eval₂_neg, neg_neg, ← Polynomial.coe_eval₂RingHom,
      map_sum]
    simp only [Polynomial.coe_eval₂RingHom, map_sum, map_mul, map_pow, hev_Lσ,
      Polynomial.eval₂_C, Polynomial.eval₂_X]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    rw [← hurwitzUnivPolySubfield_map_eq x R hx_symm, Polynomial.coeff_map,
      MvPolynomial.pderiv_map]
    exact (congrArg (fun f ↦ f (MvPolynomial.pderiv k
      ((hurwitzUnivPolySubfield x R hx_symm).coeff j)))
      (eval_intCast_comp_map R a)).symm
  have hid := congrArg evA (hurwitzUnivPoly_pderiv_identity x σ k)
  rw [map_zero, map_add, map_mul, hterm1, hev_x, hsum, ← sub_eq_add_neg, sub_eq_zero,
    mul_comm] at hid
  exact hid.symm

private lemma ratFunc_eval_div_of_eval₂_ne_zero {K L : Type*}
    [Field K] [Field L] (f : K →+* L) (v : L) {P Q : Polynomial K}
    (hQ : Q.eval₂ f v ≠ 0) :
    (RatFunc.num (algebraMap (Polynomial K) (RatFunc K) P /
      algebraMap (Polynomial K) (RatFunc K) Q)).eval₂ f v /
    (RatFunc.denom (algebraMap (Polynomial K) (RatFunc K) P /
      algebraMap (Polynomial K) (RatFunc K) Q)).eval₂ f v =
      P.eval₂ f v / Q.eval₂ f v := by
  have hQ0 : Q ≠ 0 := by
    intro h0
    simp [h0] at hQ
  let u : RatFunc K :=
    algebraMap (Polynomial K) (RatFunc K) P / algebraMap (Polynomial K) (RatFunc K) Q
  have hdvd : u.denom ∣ Q := RatFunc.denom_div_dvd P Q
  have huden_ne : u.denom.eval₂ f v ≠ 0 := by
    intro h0
    exact hQ (Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero f v hdvd h0)
  have hmul : u.num * Q = P * u.denom := (RatFunc.num_mul_eq_mul_denom_iff hQ0).mpr rfl
  have hevmul := congrArg (Polynomial.eval₂ f v) hmul
  simp only [Polynomial.eval₂_mul] at hevmul
  exact (div_eq_div_iff huden_ne hQ).mpr hevmul

/-- Rational reconstruction (`artikel1.tex:130-152, 206-236`):
`R_k(V_σ) = x (σ k)` for every permutation `σ : Perm (Fin n)` and index `k : Fin n`. -/
theorem ratFunc_eval_hurwitzRatFun {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    RatFunc.eval R.subtype (hurwitzLinearForm x a σ) (hurwitzRatFun x R hx_symm a k) =
      x (σ k) := by
  rw [hurwitzRatFun_def, RatFunc.eval,
    ratFunc_eval_div_of_eval₂_ne_zero R.subtype (hurwitzLinearForm x a σ)
      (hurwitzRatDenom_eval_ne_zero x R hx_symm a ha_inj σ)]
  exact hurwitzRatNumer_div_denom_eq x R hx_symm a ha_inj σ k

/-- Reconstruction of the primitive linear form (`artikel1.tex:137`):
`V_σ = ∑ k, a k * R_k(V_σ)`. -/
theorem hurwitzLinearForm_eq_sum_hurwitzRatFun {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    (σ : Equiv.Perm (Fin n)) :
    hurwitzLinearForm x a σ =
      ∑ k : Fin n, (a k : L) *
        RatFunc.eval R.subtype (hurwitzLinearForm x a σ) (hurwitzRatFun x R hx_symm a k) := by
  conv_lhs => rw [hurwitzLinearForm_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ratFunc_eval_hurwitzRatFun x R hx_symm a ha_inj σ k]

/-- Distinctness of the `n!` values `V_σ` implies distinctness of `x_0, ..., x_{n-1}`. -/
theorem injective_of_injective_hurwitzLinearForm {n : ℕ} {L : Type*} [Field L]
    {x : Fin n → L} {a : Fin n → ℤ}
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ)) :
    Function.Injective x := by
  intro i j hij
  by_contra hne
  have hswap : Equiv.swap i j ≠ (1 : Equiv.Perm (Fin n)) := by
    intro h
    have := Equiv.ext_iff.mp h i
    simp at this
    exact hne this.symm
  have hval : hurwitzLinearForm x a (Equiv.swap i j) = hurwitzLinearForm x a 1 := by
    simp only [hurwitzLinearForm_apply, Equiv.Perm.one_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    by_cases hki : k = i
    · subst hki; simp [hij]
    · by_cases hkj : k = j
      · subst hkj; simp [hij]
      · simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
  exact hswap (ha_inj hval)

/-- The `n!` rows `(R_1(V_σ), ..., R_n(V_σ))` are pairwise distinct and exhaust all
permutations of `x` (`artikel1.tex:214-224`). -/
theorem hurwitzTableau_injective {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ)) :
    Function.Injective (fun (σ : Equiv.Perm (Fin n)) (k : Fin n) ↦
      RatFunc.eval R.subtype (hurwitzLinearForm x a σ) (hurwitzRatFun x R hx_symm a k)) := by
  have hx := injective_of_injective_hurwitzLinearForm ha_inj
  intro σ τ hστ
  apply Equiv.ext
  intro k
  apply hx
  have hk := congrFun hστ k
  dsimp only at hk
  rwa [ratFunc_eval_hurwitzRatFun x R hx_symm a ha_inj σ k,
    ratFunc_eval_hurwitzRatFun x R hx_symm a ha_inj τ k] at hk

theorem hurwitzTableau_card {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ)) :
    Nat.card (Set.range (fun (σ : Equiv.Perm (Fin n)) (k : Fin n) ↦
      RatFunc.eval R.subtype (hurwitzLinearForm x a σ) (hurwitzRatFun x R hx_symm a k))) =
      Nat.factorial n := by
  rw [Nat.card_range_of_injective (hurwitzTableau_injective x R hx_symm a ha_inj),
    Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

/-- Field equality `R(x_0, ..., x_{n-1}) = R(V_1)` (`artikel1.tex:309-315`, Footnote 1). -/
theorem adjoin_range_eq_adjoin_hurwitzLinearForm {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ)) :
    IntermediateField.adjoin ↥R (Set.range x) =
      IntermediateField.adjoin ↥R ({hurwitzLinearForm x a 1} : Set L) := by
  have halgMap : (algebraMap ↥R L) = R.subtype := rfl
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨k, rfl⟩
    rw [SetLike.mem_coe, IntermediateField.mem_adjoin_simple_iff]
    refine ⟨hurwitzRatNumer x R hx_symm a k, hurwitzRatDenom x R hx_symm a, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.aeval_def, halgMap]
    exact (hurwitzRatNumer_div_denom_eq x R hx_symm a ha_inj 1 k).symm
  · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff, SetLike.mem_coe,
      hurwitzLinearForm_apply]
    refine sum_mem fun k _ ↦ mul_mem ?_ (IntermediateField.subset_adjoin _ _ ⟨k, rfl⟩)
    rw [← map_intCast (algebraMap ↥R L)]
    exact IntermediateField.algebraMap_mem _ _

/-- Polynomial representation in `V_1` (`artikel1.tex:309-315`, Footnote 1): every element of
`R(x_0, ..., x_{n-1})` is of the form `Φ(V_1)` for some polynomial `Φ ∈ R[X]`. -/
theorem exists_poly_eval₂_eq_of_mem_adjoin_range {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    {y : L} (hy : y ∈ IntermediateField.adjoin ↥R (Set.range x)) :
    ∃ Φ : Polynomial ↥R, Φ.eval₂ R.subtype (hurwitzLinearForm x a 1) = y := by
  have halgMap : (algebraMap ↥R L) = R.subtype := rfl
  have hy' : y ∈ IntermediateField.adjoin ↥R ({hurwitzLinearForm x a 1} : Set L) := by
    rwa [← adjoin_range_eq_adjoin_hurwitzLinearForm x R hx_symm a ha_inj]
  have hint : IsIntegral ↥R (hurwitzLinearForm x a 1) := by
    refine ⟨hurwitzSpecPoly x R hx_symm a, hurwitzSpecPoly_monic x R hx_symm a, ?_⟩
    change Polynomial.eval₂ (algebraMap ↥R L) (hurwitzLinearForm x a 1)
      (hurwitzSpecPoly x R hx_symm a) = 0
    rw [halgMap]
    exact hurwitzSpecPoly_eval₂_eq_zero x R hx_symm a 1
  have halg : IsAlgebraic ↥R (hurwitzLinearForm x a 1) := hint.isAlgebraic
  have hsub := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg
  have hy_alg : y ∈ Algebra.adjoin ↥R ({hurwitzLinearForm x a 1} : Set L) := by
    rw [← hsub]
    exact hy'
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hy_alg
  obtain ⟨Φ, hΦ⟩ := hy_alg
  refine ⟨Φ, ?_⟩
  change Polynomial.eval₂ (algebraMap ↥R L) (hurwitzLinearForm x a 1) Φ = y at hΦ
  rwa [halgMap] at hΦ

/-- Rational-coefficient specialization of `exists_poly_eval₂_eq_of_mem_adjoin_range` over
the prime subfield `ℚ` in characteristic zero (`artikel1.tex:309-315`, Footnote 1). -/
theorem exists_rat_poly_eval₂_eq_of_mem_adjoin_range {n : ℕ} {L : Type*} [Field L] [CharZero L]
    (x : Fin n → L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ (⊥ : Subfield L))
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    {y : L} (hy : y ∈ IntermediateField.adjoin ℚ (Set.range x)) :
    ∃ Φ : Polynomial ℚ, Φ.eval₂ (algebraMap ℚ L) (hurwitzLinearForm x a 1) = y := by
  let f : ℚ →+* ↥(⊥ : Subfield L) := (algebraMap ℚ L).codRestrict (⊥ : Subfield L) (fun q ↦ by
    change ((q : L) ∈ (⊥ : Subfield L))
    exact SubfieldClass.ratCast_mem (⊥ : Subfield L) q)
  have hf_bij : Function.Bijective f := by
    refine ⟨fun p q hpq ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
    · apply (algebraMap ℚ L).injective
      exact congrArg Subtype.val hpq
    · have hmem : z ∈ RingHom.fieldRange (algebraMap ℚ L) :=
        bot_le (a := RingHom.fieldRange (algebraMap ℚ L)) hz
      obtain ⟨q, rfl⟩ := hmem
      exact ⟨q, Subtype.ext rfl⟩
  let e : ℚ ≃+* ↥(⊥ : Subfield L) := RingEquiv.ofBijective f hf_bij
  have he_comp : (⊥ : Subfield L).subtype.comp e.toRingHom = algebraMap ℚ L := by
    ext q
    rfl
  have hy_bot : y ∈ IntermediateField.adjoin ↥(⊥ : Subfield L) (Set.range x) := by
    let K : IntermediateField ℚ L :=
      { (IntermediateField.adjoin ↥(⊥ : Subfield L) (Set.range x)).toSubfield with
        algebraMap_mem' := fun q ↦ by
          change (q : L) ∈ IntermediateField.adjoin ↥(⊥ : Subfield L) (Set.range x)
          exact IntermediateField.algebraMap_mem _ (f q) }
    have hle : IntermediateField.adjoin ℚ (Set.range x) ≤ K :=
      IntermediateField.adjoin_le_iff.mpr fun z hz ↦
        IntermediateField.subset_adjoin ↥(⊥ : Subfield L) (Set.range x) hz
    exact hle hy
  obtain ⟨Φ₀, hΦ₀⟩ :=
    exists_poly_eval₂_eq_of_mem_adjoin_range x (⊥ : Subfield L) hx_symm a ha_inj hy_bot
  refine ⟨Φ₀.map e.symm.toRingHom, ?_⟩
  rw [Polynomial.eval₂_map]
  have hcomp : (algebraMap ℚ L).comp e.symm.toRingHom = (⊥ : Subfield L).subtype := by
    apply RingHom.ext
    rintro ⟨z, hz⟩
    change (algebraMap ℚ L) (e.symm ⟨z, hz⟩) = (⊥ : Subfield L).subtype ⟨z, hz⟩
    rw [← he_comp, RingHom.comp_apply]
    exact congrArg (⊥ : Subfield L).subtype (e.apply_symm_apply ⟨z, hz⟩)
  rwa [hcomp]

end SpecializationAndRationalFunctions

end

end Papers.arxiv_2604_16122
