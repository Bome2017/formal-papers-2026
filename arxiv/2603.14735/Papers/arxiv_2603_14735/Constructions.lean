module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lamei Yuan, Hao Fang, "On transposed
   Poisson conformal algebras", arXiv:2603.14735 (v1), https://arxiv.org/abs/2603.14735v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_14735.Identities
import Mathlib.Tactic.Abel

/-!
# Constructions of Transposed Poisson Conformal Algebras and Novikov/Pre-Lie Structures

This module formalizes Section 4 of Lamei Yuan and Hao Fang, *"On transposed
Poisson conformal algebras"* (`arXiv:2603.14735v1`), over an arbitrary commutative ring `R`.

## Main declarations

- `rescaledBracket`, `IsTPCA.isTPCA_rescaledBracket`: zeroth-product rescaled conformal bracket
  `[x_λ y]^h = h ∘_{(0)} [x_λ y]` and closure of transposed Poisson conformal algebras.
- `IsNovikovPoissonConformal`, `IsPreLieCommConformal`, `IsDiffNovikovPoissonConformal`,
  `IsPreLiePoissonConformal`: Novikov--Poisson, pre-Lie commutative, differential Novikov--Poisson,
  and pre-Lie Poisson conformal algebras, shifted mixed-associativity identities, and hierarchy.
- `IsPreLiePoissonConformal.isTPCA_subadjacentBracket`,
  `IsNovikovPoissonConformal.isTPCA_subadjacentBracket`,
  `IsPreLieCommConformal.isTPCA_subadjacentBracket`,
  `IsDiffNovikovPoissonConformal.isTPCA_subadjacentBracket`: sub-adjacent commutator TPCAs.
- `derivConformalProd`, `wronskianConformalBracket`, `isNovikov_derivConformalProd`,
  `isNovikovPoissonConformal_derivConformalProd`, `isPreLieCommConformal_derivConformalProd`,
  `isTPCA_wronskianConformalBracket`, `wronskianConformalBracket_mkRank1_one_partial`:
  derivation-twisted products, the Wronskian conformal bracket, and the rank-`1` Virasoro TPCA.

## Source correspondence

* `TpCa.tex` (`arXiv:2603.14735v1`, Section 4 `\label{sec4}`):
  - Proposition 4.1: `rescaledBracket`, `IsTPCA.isTPCA_rescaledBracket`.
  - Definition 4.2, Remark 4.3, Theorem 4.4: `IsNovikovPoissonConformal`, `assoc_neg_partial_right`,
    `assoc_neg_partial_left`, `assoc_neg_partial_both`,
    `IsNovikovPoissonConformal.isTPCA_subadjacentBracket`.
  - Lemma 4.5 & Corollary 4.6: `derivConformalProd`,
    `isNovikov_derivConformalProd`, `isNovikovPoissonConformal_derivConformalProd`,
    `wronskianConformalBracket`, `isTPCA_wronskianConformalBracket`.
  - Definition 4.7, Example 4.8 & differential Novikov--Poisson conformal algebras:
    `IsPreLieCommConformal`, `isPreLieCommConformal_derivConformalProd`,
    `IsDiffNovikovPoissonConformal`, `isDiffNovikovPoissonConformal_derivConformalProd`.
  - Definition 4.9, Lemma 4.10, Proposition 4.11 & Corollary
    4.12: `IsPreLiePoissonConformal`, `IsNovikovPoissonConformal.isPreLiePoissonConformal`,
    `IsPreLieCommConformal.isPreLiePoissonConformal`,
    `IsDiffNovikovPoissonConformal.isPreLiePoissonConformal`,
    `IsPreLiePoissonConformal.isTPCA_subadjacentBracket`,
    `IsPreLieCommConformal.isTPCA_subadjacentBracket`,
    `IsDiffNovikovPoissonConformal.isTPCA_subadjacentBracket`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_14735

open Polynomial ConformalAlgebra
open ConformalSpace (ofVal)

/-! ### 1. Zeroth-Product Rescaled Transposed Poisson Conformal Algebras -/

section PolyModuleHelpers

variable {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R[X] A]
  [AddCommGroup B] [Module R[X] B]

private lemma polyModule_map_smul_poly (f : A →ₗ[R[X]] B) (p : R[X][X])
    (q : PolynomialModule R[X] A) :
    PolynomialModule.map R[X] f (p • q) = p • PolynomialModule.map R[X] f q := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ => rw [add_smul, map_add, hp₁, hp₂, add_smul]
  | monomial n a =>
    induction q using PolynomialModule.induction_linear with
    | zero => simp
    | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]
    | single k w =>
      rw [PolynomialModule.monomial_smul_single, PolynomialModule.map_single, f.map_smul,
        PolynomialModule.map_single, PolynomialModule.monomial_smul_single]

private lemma polyModule_map_comp_poly (f : A →ₗ[R[X]] B) (p : R[X][X])
    (q : PolynomialModule R[X] A) :
    PolynomialModule.map R[X] f (PolynomialModule.comp p q) =
      PolynomialModule.comp p (PolynomialModule.map R[X] f q) := by
  induction q using PolynomialModule.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, ← map_add, ← map_add]
  | single k w =>
    rw [PolynomialModule.comp_single, polyModule_map_smul_poly, PolynomialModule.map_single,
      PolynomialModule.map_single, PolynomialModule.comp_single]

end PolyModuleHelpers

section RescaledBracket

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A] [Module R[X] A]
  [IsScalarTower R R[X] A]

private lemma mapLinear_evalPolyModuleAt {σ B : Type*} [AddCommGroup B] [Module R B]
    [Module R[X] B] [IsScalarTower R R[X] B] (f : A →ₗ[R[X]] B) (P : (MvPolynomial σ R)[X])
    (q : PolynomialModule R[X] A) :
    ConformalSpace.mapLinear f (evalPolyModuleAt P q) =
      evalPolyModuleAt P (PolynomialModule.map R[X] f q) := by
  induction q using PolynomialModule.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add]; rw [hx, hy]
  | single n w =>
    rw [evalPolyModuleAt_single, PolynomialModule.map_single, evalPolyModuleAt_single,
      ConformalSpace.mapLinear_paramEnd, ConformalSpace.mapLinear_ofVal]

private lemma evalAt_zero_ofVal_left {σ : Type*} (c : ConformalProd R A) (h₀ : A)
    (u : ConformalSpace R σ A) :
    c.evalAt (0 : (MvPolynomial σ R)[X]) (ofVal R σ h₀) u =
      ConformalSpace.mapLinear (c.leftZerothEnd h₀) u := by
  induction u using ConformalSpace.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single m a =>
    have hs : ConformalSpace.single R m a =
        ConformalSpace.specSMul (MvPolynomial.monomial m 1) (ofVal R σ a) := by
      rw [ConformalSpace.ofVal_def, ConformalSpace.specSMul_monomial_single, add_zero, one_smul]
    rw [hs, c.evalAt_specSMul_right, c.evalAt_zero_ofVal, ConformalSpace.mapLinear_specSMul,
      ConformalSpace.mapLinear_ofVal, c.leftZerothEnd_apply]

/-- The zeroth-product rescaled conformal `λ`-bracket `[x_λ y]^h = (h ∘_μ [x_λ y])|_{μ = 0}`
obtained by applying `circ.leftZerothEnd h₀` coefficientwise in `λ` to `br x y`. -/
def rescaledBracket (circ br : ConformalProd R A) (h₀ : A) : ConformalProd R A where
  toLinearMap :=
    LinearMap.mk₂ R (fun x y ↦ PolynomialModule.map R[X] (circ.leftZerothEnd h₀) (br x y))
      (fun _ _ _ ↦ by simp [map_add])
      (fun r x y ↦ by rw [br.map_smul_left, LinearMap.map_smul_of_tower])
      (fun _ _ _ ↦ by simp [map_add])
      (fun r x y ↦ by rw [br.map_smul_right, LinearMap.map_smul_of_tower])
  map_partial_left' x y := by dsimp; rw [br.map_partial_left, polyModule_map_smul_poly]
  map_partial_right' x y := by dsimp; rw [br.map_partial_right, polyModule_map_smul_poly]

theorem rescaledBracket_def (circ br : ConformalProd R A) (h₀ : A) :
    (rescaledBracket circ br h₀).toLinearMap =
      LinearMap.mk₂ R (fun x y ↦ PolynomialModule.map R[X] (circ.leftZerothEnd h₀) (br x y))
        (fun _ _ _ ↦ by simp [map_add])
        (fun r x y ↦ by rw [br.map_smul_left, LinearMap.map_smul_of_tower])
        (fun _ _ _ ↦ by simp [map_add])
        (fun r x y ↦ by rw [br.map_smul_right, LinearMap.map_smul_of_tower]) := by rfl

@[simp, grind =]
theorem rescaledBracket_apply (circ br : ConformalProd R A) (h₀ x y : A) :
    rescaledBracket circ br h₀ x y =
      PolynomialModule.map R[X] (circ.leftZerothEnd h₀) (br x y) := by rfl

/-- Operator-valued evaluation of `rescaledBracket circ br h₀` applies `circ.leftZerothEnd h₀`
coefficientwise to `br.evalAt P u v`. -/
theorem rescaledBracket_evalAt {σ : Type*} (circ br : ConformalProd R A) (h₀ : A)
    (P : (MvPolynomial σ R)[X]) (u v : ConformalSpace R σ A) :
    (rescaledBracket circ br h₀).evalAt P u v =
      ConformalSpace.mapLinear (circ.leftZerothEnd h₀) (br.evalAt P u v) := by
  induction u using ConformalSpace.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply]; rw [hx, hy]
  | single m₁ a =>
    induction v using ConformalSpace.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add]; rw [hx, hy]
    | single m₂ b =>
      rw [(rescaledBracket circ br h₀).evalAt_single, br.evalAt_single,
        ConformalSpace.mapLinear_specSMul, mapLinear_evalPolyModuleAt, rescaledBracket_apply]

/-- If `(A, ∘_λ, [·_λ ·])` is a transposed Poisson conformal algebra, then for every `h₀ ∈ A`,
rescaling the Lie conformal bracket by `[x_λ y]^{h₀} = h₀ ∘_{(0)} [x_λ y]` yields a transposed
Poisson conformal algebra `(A, ∘_λ, [·_λ ·]^{h₀})`. -/
theorem IsTPCA.isTPCA_rescaledBracket {circ br : ConformalProd R A} (h : IsTPCA circ br)
    (h₀ : A) : IsTPCA circ (rescaledBracket circ br h₀) := by
  rcases isTPCA_iff.mp h with ⟨hca, hlie, _⟩
  rcases ConformalProd.isCommAssociative_iff.mp hca with ⟨hcomm, hassoc⟩
  rcases ConformalProd.isLieConformal_iff.mp hlie with ⟨hskew, _⟩
  have hskew_h : (rescaledBracket circ br h₀).IsSkewSymmetric := by
    refine ConformalProd.isSkewSymmetric_iff.mpr fun x y ↦ ?_
    rw [rescaledBracket_apply, ConformalProd.isSkewSymmetric_iff.mp hskew x y, map_neg,
      ConformalProd.op_def, ConformalProd.op_def, rescaledBracket_apply, polyModule_map_comp_poly]
  have hjac_h : (rescaledBracket circ br h₀).IsJacobi := by
    refine ConformalProd.isJacobi_iff.mpr fun x y z ↦ ?_
    let φ : MvPolynomial (Fin 3) R →ₐ[R] MvPolynomial (Fin 2) R :=
      MvPolynomial.aeval ![0, MvPolynomial.X 0 + MvPolynomial.X 1, MvPolynomial.X 0]
    have hm := congr_arg (ConformalSpace.mapSpec φ) (h.eqs h₀ x y z)
    simp only [φ, map_add, map_zero, ConformalProd.mapSpec_evalAt, Polynomial.map_sub,
      Polynomial.map_add, Polynomial.map_neg, map_lam₃, map_mu₃, map_gam₃, map_partial₃,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      ConformalSpace.mapSpec_ofVal, zero_add] at hm
    have hsub1 : C (MvPolynomial.X 0) + C (MvPolynomial.X 1) - C (MvPolynomial.X 0) =
        (mu₂ R : (MvPolynomial (Fin 2) R)[X]) := by rw [mu₂_def]; ring
    have hp1 : -Polynomial.X - C (MvPolynomial.X 0) = -Polynomial.X - lam₂ R := by rw [lam₂_def]
    have hp2 : -Polynomial.X - (C (MvPolynomial.X 0) + C (MvPolynomial.X 1)) +
        C (MvPolynomial.X 0) = -Polynomial.X - mu₂ R := by rw [mu₂_def]; ring
    rw [hsub1, hp1, hp2, ← lam₂_def, ← mu₂_def, evalAt_zero_ofVal_left, evalAt_zero_ofVal_left,
      evalAt_zero_ofVal_left, hskew.evalAt_neg_partial_sub (lam₂ R),
      hskew.evalAt_neg_partial_sub (lam₂ R), map_neg, map_neg, LinearMap.neg_apply,
      hskew.evalAt_neg_partial_sub (mu₂ R), neg_neg,
      ← rescaledBracket_evalAt, ← rescaledBracket_evalAt, ← rescaledBracket_evalAt] at hm
    have hm0 := congr_arg (ConformalSpace.mapLinear (circ.leftZerothEnd h₀)) hm
    rw [map_add, map_add, map_neg, map_zero, ← rescaledBracket_evalAt, ← rescaledBracket_evalAt,
      ← rescaledBracket_evalAt] at hm0
    refine sub_eq_zero.mp (neg_eq_zero.mp ?_)
    convert hm0 using 1; abel
  have htl_h : IsTransposedConformalLeibniz circ (rescaledBracket circ br h₀) := by
    refine (isTransposedConformalLeibniz_iff_dual hcomm hskew_h).mpr fun x y z ↦ ?_
    rw [rescaledBracket_evalAt, rescaledBracket_evalAt, rescaledBracket_evalAt, mu₂_def,
      hassoc.zerothProd_evalAt_pure h₀ (MvPolynomial.X 1), ← mu₂_def, ← map_nsmul,
      h.dual_leibniz x y z, map_sub]
  exact isTPCA_iff.mpr ⟨hca, ConformalProd.isLieConformal_iff.mpr ⟨hskew_h, hjac_h⟩, htl_h⟩

end RescaledBracket

/-! ### 2. Novikov--Poisson and Pre-Lie Conformal Algebra Families and Their Hierarchy -/

private def swapSpec2 (R : Type*) [CommRing R] :
    MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
  MvPolynomial.aeval ![MvPolynomial.X 1, MvPolynomial.X 0]

section NovikovAndPreLieFamilies

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A] [Module R[X] A]
  [IsScalarTower R R[X] A]

/-- A *Novikov--Poisson conformal algebra* `(A, ∘_λ, *_λ)` consists of a commutative associative
conformal product `circ` and a Novikov conformal product `star` satisfying mixed associativity
`(a ∘_λ b) *_{λ + μ} c = a ∘_λ (b *_μ c)` and the compatibility identity
`(a *_λ b) ∘_{λ + μ} c - a *_λ (b ∘_μ c) = (b *_μ a) ∘_{λ + μ} c - b *_μ (a ∘_λ c)`. -/
def IsNovikovPoissonConformal (circ star : ConformalProd R A) : Prop :=
  circ.IsCommAssociative ∧ star.IsNovikov ∧ IsMixedAssociative circ star ∧ ∀ a b c : A,
    circ.evalAt (lam₂ R + mu₂ R)
      (star.evalAt (lam₂ R) (ofVal R (Fin 2) a) (ofVal R (Fin 2) b)) (ofVal R (Fin 2) c) -
    star.evalAt (lam₂ R) (ofVal R (Fin 2) a)
      (circ.evalAt (mu₂ R) (ofVal R (Fin 2) b) (ofVal R (Fin 2) c)) =
    circ.evalAt (lam₂ R + mu₂ R)
      (star.evalAt (mu₂ R) (ofVal R (Fin 2) b) (ofVal R (Fin 2) a)) (ofVal R (Fin 2) c) -
    star.evalAt (mu₂ R) (ofVal R (Fin 2) b)
      (circ.evalAt (lam₂ R) (ofVal R (Fin 2) a) (ofVal R (Fin 2) c))

theorem isNovikovPoissonConformal_def (circ star : ConformalProd R A) :
    IsNovikovPoissonConformal circ star =
      (circ.IsCommAssociative ∧ star.IsNovikov ∧ IsMixedAssociative circ star ∧ ∀ a b c : A,
        circ.evalAt (lam₂ R + mu₂ R)
          (star.evalAt (lam₂ R) (ofVal R (Fin 2) a) (ofVal R (Fin 2) b)) (ofVal R (Fin 2) c) -
        star.evalAt (lam₂ R) (ofVal R (Fin 2) a)
          (circ.evalAt (mu₂ R) (ofVal R (Fin 2) b) (ofVal R (Fin 2) c)) =
        circ.evalAt (lam₂ R + mu₂ R)
          (star.evalAt (mu₂ R) (ofVal R (Fin 2) b) (ofVal R (Fin 2) a)) (ofVal R (Fin 2) c) -
        star.evalAt (mu₂ R) (ofVal R (Fin 2) b)
          (circ.evalAt (lam₂ R) (ofVal R (Fin 2) a) (ofVal R (Fin 2) c))) := by rfl

@[simp, grind =]
theorem isNovikovPoissonConformal_iff {circ star : ConformalProd R A} :
    IsNovikovPoissonConformal circ star ↔
      circ.IsCommAssociative ∧ star.IsNovikov ∧ IsMixedAssociative circ star ∧ ∀ a b c : A,
        circ.evalAt (lam₂ R + mu₂ R)
          (star.evalAt (lam₂ R) (ofVal R (Fin 2) a) (ofVal R (Fin 2) b)) (ofVal R (Fin 2) c) -
        star.evalAt (lam₂ R) (ofVal R (Fin 2) a)
          (circ.evalAt (mu₂ R) (ofVal R (Fin 2) b) (ofVal R (Fin 2) c)) =
        circ.evalAt (lam₂ R + mu₂ R)
          (star.evalAt (mu₂ R) (ofVal R (Fin 2) b) (ofVal R (Fin 2) a)) (ofVal R (Fin 2) c) -
        star.evalAt (mu₂ R) (ofVal R (Fin 2) b)
          (circ.evalAt (lam₂ R) (ofVal R (Fin 2) a) (ofVal R (Fin 2) c)) := Iff.rfl

/-- Mixed conformal associativity `(a ∘_λ b) *_{λ + μ} c = a ∘_λ (b *_μ c)` in a Novikov--Poisson
conformal algebra. -/
theorem IsNovikovPoissonConformal.mixed_assoc {circ star : ConformalProd R A}
    (h : IsNovikovPoissonConformal circ star) (a b c : A) :
    star.evalAt (lam₂ R + mu₂ R)
      (circ.evalAt (lam₂ R) (ofVal R (Fin 2) a) (ofVal R (Fin 2) b)) (ofVal R (Fin 2) c) =
    circ.evalAt (lam₂ R) (ofVal R (Fin 2) a)
      (star.evalAt (mu₂ R) (ofVal R (Fin 2) b) (ofVal R (Fin 2) c)) :=
  (isMixedAssociative_iff.mp h.2.2.1 a b c).symm

/-- First shifted mixed-associativity identity in a Novikov--Poisson conformal algebra:
`a ∘_λ (b *_{-∂ - μ} c) = (a ∘_λ b) *_{-∂ - μ} c`. -/
theorem IsNovikovPoissonConformal.assoc_neg_partial_right {circ star : ConformalProd R A}
    (h : IsNovikovPoissonConformal circ star) (a b c : A) :
    circ.evalAt (lam₂ R) (ofVal R (Fin 2) a)
      (star.evalAt (-partial₂ R - mu₂ R) (ofVal R (Fin 2) b) (ofVal R (Fin 2) c)) =
    star.evalAt (-partial₂ R - mu₂ R)
      (circ.evalAt (lam₂ R) (ofVal R (Fin 2) a) (ofVal R (Fin 2) b)) (ofVal R (Fin 2) c) :=
  ConformalAlgebra.assoc_neg_partial_right h.2.2.1 a b c

/-- Second shifted mixed-associativity identity in a Novikov--Poisson conformal algebra:
`a ∘_{-∂ - λ} (b *_μ c) = (a ∘_{-∂ - μ} b) *_{-∂ + μ - λ} c`. -/
theorem IsNovikovPoissonConformal.assoc_neg_partial_left {circ star : ConformalProd R A}
    (h : IsNovikovPoissonConformal circ star) (a b c : A) :
    circ.evalAt (-partial₂ R - lam₂ R) (ofVal R (Fin 2) a)
      (star.evalAt (mu₂ R) (ofVal R (Fin 2) b) (ofVal R (Fin 2) c)) =
    star.evalAt (-partial₂ R + mu₂ R - lam₂ R)
      (circ.evalAt (-partial₂ R - mu₂ R) (ofVal R (Fin 2) a) (ofVal R (Fin 2) b))
      (ofVal R (Fin 2) c) :=
  ConformalAlgebra.assoc_neg_partial_left h.2.2.1 a b c

/-- Third shifted mixed-associativity identity in a Novikov--Poisson conformal algebra:
`a ∘_{-∂ - λ} (b *_{-∂ - μ} c) = (a ∘_{-∂ + μ - λ} b) *_{-∂ - μ} c`. -/
theorem IsNovikovPoissonConformal.assoc_neg_partial_both {circ star : ConformalProd R A}
    (h : IsNovikovPoissonConformal circ star) (a b c : A) :
    circ.evalAt (-partial₂ R - lam₂ R) (ofVal R (Fin 2) a)
      (star.evalAt (-partial₂ R - mu₂ R) (ofVal R (Fin 2) b) (ofVal R (Fin 2) c)) =
    star.evalAt (-partial₂ R - mu₂ R)
      (circ.evalAt (-partial₂ R + mu₂ R - lam₂ R) (ofVal R (Fin 2) a) (ofVal R (Fin 2) b))
      (ofVal R (Fin 2) c) :=
  ConformalAlgebra.assoc_neg_partial_both h.2.2.1 a b c

/-- A *pre-Lie commutative conformal algebra* `(A, ∘_λ, *_λ)` consists of a commutative associative
conformal product `circ` and a left-symmetric conformal product `star` satisfying the derivation
rule `a *_λ (b ∘_μ c) = (a *_λ b) ∘_{λ + μ} c + b ∘_μ (a *_λ c)`. -/
def IsPreLieCommConformal (circ star : ConformalProd R A) : Prop :=
  circ.IsCommAssociative ∧ star.IsLeftSymmetric ∧ ∀ a b c : A,
    star.evalAt (lam₂ R) (ofVal R (Fin 2) a)
      (circ.evalAt (mu₂ R) (ofVal R (Fin 2) b) (ofVal R (Fin 2) c)) =
    circ.evalAt (lam₂ R + mu₂ R)
      (star.evalAt (lam₂ R) (ofVal R (Fin 2) a) (ofVal R (Fin 2) b)) (ofVal R (Fin 2) c) +
    circ.evalAt (mu₂ R) (ofVal R (Fin 2) b)
      (star.evalAt (lam₂ R) (ofVal R (Fin 2) a) (ofVal R (Fin 2) c))

theorem isPreLieCommConformal_def (circ star : ConformalProd R A) :
    IsPreLieCommConformal circ star =
      (circ.IsCommAssociative ∧ star.IsLeftSymmetric ∧ ∀ a b c : A,
        star.evalAt (lam₂ R) (ofVal R (Fin 2) a)
          (circ.evalAt (mu₂ R) (ofVal R (Fin 2) b) (ofVal R (Fin 2) c)) =
        circ.evalAt (lam₂ R + mu₂ R)
          (star.evalAt (lam₂ R) (ofVal R (Fin 2) a) (ofVal R (Fin 2) b)) (ofVal R (Fin 2) c) +
        circ.evalAt (mu₂ R) (ofVal R (Fin 2) b)
          (star.evalAt (lam₂ R) (ofVal R (Fin 2) a) (ofVal R (Fin 2) c))) := by rfl

@[simp, grind =]
theorem isPreLieCommConformal_iff {circ star : ConformalProd R A} :
    IsPreLieCommConformal circ star ↔
      circ.IsCommAssociative ∧ star.IsLeftSymmetric ∧ ∀ a b c : A,
        star.evalAt (lam₂ R) (ofVal R (Fin 2) a)
          (circ.evalAt (mu₂ R) (ofVal R (Fin 2) b) (ofVal R (Fin 2) c)) =
        circ.evalAt (lam₂ R + mu₂ R)
          (star.evalAt (lam₂ R) (ofVal R (Fin 2) a) (ofVal R (Fin 2) b)) (ofVal R (Fin 2) c) +
        circ.evalAt (mu₂ R) (ofVal R (Fin 2) b)
          (star.evalAt (lam₂ R) (ofVal R (Fin 2) a) (ofVal R (Fin 2) c)) := Iff.rfl

/-- A *differential Novikov--Poisson conformal algebra* `(A, ∘_λ, *_λ)` is a Novikov--Poisson
conformal algebra additionally satisfying the conformal derivation identity
`a *_λ (b ∘_μ c) = (a *_λ b) ∘_{λ + μ} c + b ∘_μ (a *_λ c)`. -/
def IsDiffNovikovPoissonConformal (circ star : ConformalProd R A) : Prop :=
  IsNovikovPoissonConformal circ star ∧ ∀ a b c : A,
    star.evalAt (lam₂ R) (ofVal R (Fin 2) a)
      (circ.evalAt (mu₂ R) (ofVal R (Fin 2) b) (ofVal R (Fin 2) c)) =
    circ.evalAt (lam₂ R + mu₂ R)
      (star.evalAt (lam₂ R) (ofVal R (Fin 2) a) (ofVal R (Fin 2) b)) (ofVal R (Fin 2) c) +
    circ.evalAt (mu₂ R) (ofVal R (Fin 2) b)
      (star.evalAt (lam₂ R) (ofVal R (Fin 2) a) (ofVal R (Fin 2) c))

theorem isDiffNovikovPoissonConformal_def (circ star : ConformalProd R A) :
    IsDiffNovikovPoissonConformal circ star =
      (IsNovikovPoissonConformal circ star ∧ ∀ a b c : A,
        star.evalAt (lam₂ R) (ofVal R (Fin 2) a)
          (circ.evalAt (mu₂ R) (ofVal R (Fin 2) b) (ofVal R (Fin 2) c)) =
        circ.evalAt (lam₂ R + mu₂ R)
          (star.evalAt (lam₂ R) (ofVal R (Fin 2) a) (ofVal R (Fin 2) b)) (ofVal R (Fin 2) c) +
        circ.evalAt (mu₂ R) (ofVal R (Fin 2) b)
          (star.evalAt (lam₂ R) (ofVal R (Fin 2) a) (ofVal R (Fin 2) c))) := by rfl

@[simp, grind =]
theorem isDiffNovikovPoissonConformal_iff {circ star : ConformalProd R A} :
    IsDiffNovikovPoissonConformal circ star ↔
      IsNovikovPoissonConformal circ star ∧ ∀ a b c : A,
        star.evalAt (lam₂ R) (ofVal R (Fin 2) a)
          (circ.evalAt (mu₂ R) (ofVal R (Fin 2) b) (ofVal R (Fin 2) c)) =
        circ.evalAt (lam₂ R + mu₂ R)
          (star.evalAt (lam₂ R) (ofVal R (Fin 2) a) (ofVal R (Fin 2) b)) (ofVal R (Fin 2) c) +
        circ.evalAt (mu₂ R) (ofVal R (Fin 2) b)
          (star.evalAt (lam₂ R) (ofVal R (Fin 2) a) (ofVal R (Fin 2) c)) := Iff.rfl

/-- A *pre-Lie Poisson conformal algebra* `(A, ∘_λ, *_λ)` consists of a commutative associative
conformal product `circ` and a left-symmetric conformal product `star` satisfying mixed
associativity `(a ∘_λ b) *_{λ + μ} c = a ∘_λ (b *_μ c)` and
`(a *_λ b) ∘_{λ + μ} c - a *_λ (b ∘_μ c) = (b *_μ a) ∘_{λ + μ} c - b *_μ (a ∘_λ c)`. -/
def IsPreLiePoissonConformal (circ star : ConformalProd R A) : Prop :=
  circ.IsCommAssociative ∧ star.IsLeftSymmetric ∧ IsMixedAssociative circ star ∧ ∀ a b c : A,
    circ.evalAt (lam₂ R + mu₂ R)
      (star.evalAt (lam₂ R) (ofVal R (Fin 2) a) (ofVal R (Fin 2) b)) (ofVal R (Fin 2) c) -
    star.evalAt (lam₂ R) (ofVal R (Fin 2) a)
      (circ.evalAt (mu₂ R) (ofVal R (Fin 2) b) (ofVal R (Fin 2) c)) =
    circ.evalAt (lam₂ R + mu₂ R)
      (star.evalAt (mu₂ R) (ofVal R (Fin 2) b) (ofVal R (Fin 2) a)) (ofVal R (Fin 2) c) -
    star.evalAt (mu₂ R) (ofVal R (Fin 2) b)
      (circ.evalAt (lam₂ R) (ofVal R (Fin 2) a) (ofVal R (Fin 2) c))

theorem isPreLiePoissonConformal_def (circ star : ConformalProd R A) :
    IsPreLiePoissonConformal circ star =
      (circ.IsCommAssociative ∧ star.IsLeftSymmetric ∧ IsMixedAssociative circ star ∧ ∀ a b c : A,
        circ.evalAt (lam₂ R + mu₂ R)
          (star.evalAt (lam₂ R) (ofVal R (Fin 2) a) (ofVal R (Fin 2) b)) (ofVal R (Fin 2) c) -
        star.evalAt (lam₂ R) (ofVal R (Fin 2) a)
          (circ.evalAt (mu₂ R) (ofVal R (Fin 2) b) (ofVal R (Fin 2) c)) =
        circ.evalAt (lam₂ R + mu₂ R)
          (star.evalAt (mu₂ R) (ofVal R (Fin 2) b) (ofVal R (Fin 2) a)) (ofVal R (Fin 2) c) -
        star.evalAt (mu₂ R) (ofVal R (Fin 2) b)
          (circ.evalAt (lam₂ R) (ofVal R (Fin 2) a) (ofVal R (Fin 2) c))) := by rfl

@[simp, grind =]
theorem isPreLiePoissonConformal_iff {circ star : ConformalProd R A} :
    IsPreLiePoissonConformal circ star ↔
      circ.IsCommAssociative ∧ star.IsLeftSymmetric ∧ IsMixedAssociative circ star ∧ ∀ a b c : A,
        circ.evalAt (lam₂ R + mu₂ R)
          (star.evalAt (lam₂ R) (ofVal R (Fin 2) a) (ofVal R (Fin 2) b)) (ofVal R (Fin 2) c) -
        star.evalAt (lam₂ R) (ofVal R (Fin 2) a)
          (circ.evalAt (mu₂ R) (ofVal R (Fin 2) b) (ofVal R (Fin 2) c)) =
        circ.evalAt (lam₂ R + mu₂ R)
          (star.evalAt (mu₂ R) (ofVal R (Fin 2) b) (ofVal R (Fin 2) a)) (ofVal R (Fin 2) c) -
        star.evalAt (mu₂ R) (ofVal R (Fin 2) b)
          (circ.evalAt (lam₂ R) (ofVal R (Fin 2) a) (ofVal R (Fin 2) c)) := Iff.rfl

/-- Mixed conformal associativity `(a ∘_λ b) *_{λ + μ} c = a ∘_λ (b *_μ c)` in a pre-Lie Poisson
conformal algebra. -/
theorem IsPreLiePoissonConformal.mixed_assoc {circ star : ConformalProd R A}
    (h : IsPreLiePoissonConformal circ star) (a b c : A) :
    star.evalAt (lam₂ R + mu₂ R)
      (circ.evalAt (lam₂ R) (ofVal R (Fin 2) a) (ofVal R (Fin 2) b)) (ofVal R (Fin 2) c) =
    circ.evalAt (lam₂ R) (ofVal R (Fin 2) a)
      (star.evalAt (mu₂ R) (ofVal R (Fin 2) b) (ofVal R (Fin 2) c)) :=
  (isMixedAssociative_iff.mp h.2.2.1 a b c).symm

/-- Every Novikov--Poisson conformal algebra is a pre-Lie Poisson conformal algebra. -/
theorem IsNovikovPoissonConformal.isPreLiePoissonConformal {circ star : ConformalProd R A}
    (h : IsNovikovPoissonConformal circ star) : IsPreLiePoissonConformal circ star := by
  rcases isNovikovPoissonConformal_iff.mp h with ⟨hca, hnov, hf7, hh8⟩
  exact isPreLiePoissonConformal_iff.mpr ⟨hca, (ConformalProd.isNovikov_iff.mp hnov).1, hf7, hh8⟩

/-- Every pre-Lie commutative conformal algebra satisfying mixed associativity
`(a ∘_λ b) *_{λ + μ} c = a ∘_λ (b *_μ c)` is a pre-Lie Poisson conformal algebra. -/
theorem IsPreLieCommConformal.isPreLiePoissonConformal {circ star : ConformalProd R A}
    (h : IsPreLieCommConformal circ star) (hf7 : IsMixedAssociative circ star) :
    IsPreLiePoissonConformal circ star := by
  rcases isPreLieCommConformal_iff.mp h with ⟨hca, hls, hderiv⟩
  have hcomm := (ConformalProd.isCommAssociative_iff.mp hca).1
  refine isPreLiePoissonConformal_iff.mpr ⟨hca, hls, hf7, fun a b c ↦ ?_⟩
  have hd1 := hderiv a b c
  have hd2 := congr_arg (ConformalSpace.mapSpec (swapSpec2 R)) (hderiv b a c)
  simp only [swapSpec2, map_add, ConformalProd.mapSpec_evalAt, Polynomial.map_add, map_lam₂,
    map_mu₂, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, ConformalSpace.mapSpec_ofVal, ← lam₂_def,
    ← mu₂_def] at hd2
  rw [add_comm (mu₂ R) (lam₂ R)] at hd2
  have hm1 := hf7.evalAt_pure (MvPolynomial.X 1) (MvPolynomial.X 0)
    (ofVal R (Fin 2) b) (ofVal R (Fin 2) a) (ofVal R (Fin 2) c)
  rw [Polynomial.C_add, add_comm (C (MvPolynomial.X 1) : (MvPolynomial (Fin 2) R)[X]),
    ← lam₂_def, ← mu₂_def] at hm1
  have hm2 := isMixedAssociative_iff.mp hf7 a b c
  have hcongr : star.evalAt (lam₂ R + mu₂ R)
      (circ.evalAt (lam₂ R) (ofVal R (Fin 2) a) (ofVal R (Fin 2) b)) (ofVal R (Fin 2) c) =
      star.evalAt (lam₂ R + mu₂ R)
      (circ.evalAt (mu₂ R) (ofVal R (Fin 2) b) (ofVal R (Fin 2) a)) (ofVal R (Fin 2) c) := by
    rw [← hcomm.evalAt_neg_partial_sub (lam₂ R)]
    exact ConformalProd.evalAt_congr_left circ star
      (P₁ := -Polynomial.X - lam₂ R) (P₂ := mu₂ R) (Q := lam₂ R + mu₂ R)
      (by simp [Polynomial.eval₂_sub, Polynomial.eval₂_neg, Polynomial.eval₂_X]) _ _ _
  rw [hd1, hd2, hm1, hm2, hcongr]; abel

/-- Every differential Novikov--Poisson conformal algebra is a pre-Lie commutative conformal
algebra. -/
theorem IsDiffNovikovPoissonConformal.isPreLieCommConformal {circ star : ConformalProd R A}
    (h : IsDiffNovikovPoissonConformal circ star) : IsPreLieCommConformal circ star := by
  rcases isDiffNovikovPoissonConformal_iff.mp h with ⟨hnp, hderiv⟩
  rcases isNovikovPoissonConformal_iff.mp hnp with ⟨hca, hnov, _, _⟩
  exact isPreLieCommConformal_iff.mpr ⟨hca, (ConformalProd.isNovikov_iff.mp hnov).1, hderiv⟩

/-- Every differential Novikov--Poisson conformal algebra satisfies mixed associativity
`IsMixedAssociative circ star`. -/
theorem IsDiffNovikovPoissonConformal.isMixedAssociative {circ star : ConformalProd R A}
    (h : IsDiffNovikovPoissonConformal circ star) : IsMixedAssociative circ star :=
  (isNovikovPoissonConformal_iff.mp (isDiffNovikovPoissonConformal_iff.mp h).1).2.2.1

/-- Every differential Novikov--Poisson conformal algebra is a pre-Lie Poisson conformal algebra. -/
theorem IsDiffNovikovPoissonConformal.isPreLiePoissonConformal {circ star : ConformalProd R A}
    (h : IsDiffNovikovPoissonConformal circ star) : IsPreLiePoissonConformal circ star :=
  h.isPreLieCommConformal.isPreLiePoissonConformal h.isMixedAssociative

/-! ### 3. Sub-adjacent Commutator Constructions of Transposed Poisson Conformal Algebras -/

/-- If `(A, ∘_λ, *_λ)` is a pre-Lie Poisson conformal algebra, then its sub-adjacent conformal
bracket `[a_λ b] = a *_λ b - b *_{-∂ - λ} a` makes `(A, ∘_λ, [·_λ ·])` a transposed Poisson
conformal algebra. -/
theorem IsPreLiePoissonConformal.isTPCA_subadjacentBracket {circ star : ConformalProd R A}
    (h : IsPreLiePoissonConformal circ star) : IsTPCA circ star.subadjacentBracket := by
  rcases isPreLiePoissonConformal_iff.mp h with ⟨hca, hls, hf7, hh8⟩
  have hcomm := (ConformalProd.isCommAssociative_iff.mp hca).1
  refine isTPCA_iff.mpr ⟨hca, hls.isLieConformal_subadjacentBracket,
    (isTransposedConformalLeibniz_iff_dual hcomm star.isSkewSymmetric_subadjacentBracket).mpr ?_⟩
  intro a b c
  have hr1 := congr_arg (ConformalSpace.mapSpec (swapSpec2 R))
    (ConformalAlgebra.assoc_neg_partial_left hf7 c a b)
  simp only [swapSpec2, ConformalProd.mapSpec_evalAt, Polynomial.map_sub, Polynomial.map_add,
    Polynomial.map_neg, map_lam₂, map_mu₂, map_partial₂, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    ConformalSpace.mapSpec_ofVal, ← lam₂_def, ← mu₂_def] at hr1
  have hp_sub : -Polynomial.X + lam₂ R - mu₂ R = -Polynomial.X - (mu₂ R - lam₂ R) := by ring
  rw [hcomm.evalAt_neg_partial_sub (mu₂ R), hcomm.evalAt_neg_partial_sub (lam₂ R), hp_sub] at hr1
  have hr2 := congr_arg (ConformalSpace.mapSpec (swapSpec2 R))
    (ConformalAlgebra.assoc_neg_partial_both hf7 c b a)
  simp only [swapSpec2, ConformalProd.mapSpec_evalAt, Polynomial.map_sub, Polynomial.map_add,
    Polynomial.map_neg, map_lam₂, map_mu₂, map_partial₂, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    ConformalSpace.mapSpec_ofVal, ← lam₂_def, ← mu₂_def] at hr2
  rw [hcomm.evalAt_neg_partial_sub (mu₂ R), hp_sub,
    hcomm.evalAt_neg_partial_sub (mu₂ R - lam₂ R)] at hr2
  let ψ : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1 - MvPolynomial.X 0]
  have hh8_sp := congr_arg (ConformalSpace.mapSpec ψ) (hh8 a b c)
  simp only [ψ, map_sub, ConformalProd.mapSpec_evalAt, Polynomial.map_add, map_lam₂, map_mu₂,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, ConformalSpace.mapSpec_ofVal, ← lam₂_def,
    ← mu₂_def] at hh8_sp
  have hsum : lam₂ R + (mu₂ R - lam₂ R) = mu₂ R := by ring
  have hcongr := ConformalProd.evalAt_congr_left star circ
    (P₁ := -Polynomial.X - lam₂ R) (P₂ := mu₂ R - lam₂ R) (Q := mu₂ R)
    (by simp [Polynomial.eval₂_sub, Polynomial.eval₂_neg, Polynomial.eval₂_X])
    (ofVal R (Fin 2) b) (ofVal R (Fin 2) a) (ofVal R (Fin 2) c)
  rw [hsum, ← hcongr] at hh8_sp
  simp only [ConformalProd.subadjacentBracket_def, ConformalProd.evalAt_sub_op,
    ConformalProd.op_evalAt, map_sub, LinearMap.sub_apply]
  rw [← hr1, ← hr2, two_nsmul]
  refine sub_eq_zero.mp ?_
  convert sub_eq_zero.mpr hh8_sp using 1; abel

/-- If `(A, ∘_λ, *_λ)` is a Novikov--Poisson conformal algebra, then its sub-adjacent conformal
bracket `[a_λ b] = a *_λ b - b *_{-∂ - λ} a` makes `(A, ∘_λ, [·_λ ·])` a transposed Poisson
conformal algebra. -/
theorem IsNovikovPoissonConformal.isTPCA_subadjacentBracket {circ star : ConformalProd R A}
    (h : IsNovikovPoissonConformal circ star) : IsTPCA circ star.subadjacentBracket :=
  h.isPreLiePoissonConformal.isTPCA_subadjacentBracket

/-- If `(A, ∘_λ, *_λ)` is a pre-Lie commutative conformal algebra satisfying mixed associativity
`(a ∘_λ b) *_{λ + μ} c = a ∘_λ (b *_μ c)`, then `(A, ∘_λ, star.subadjacentBracket)` is a
transposed Poisson conformal algebra. -/
theorem IsPreLieCommConformal.isTPCA_subadjacentBracket {circ star : ConformalProd R A}
    (h : IsPreLieCommConformal circ star) (hf7 : IsMixedAssociative circ star) :
    IsTPCA circ star.subadjacentBracket :=
  (h.isPreLiePoissonConformal hf7).isTPCA_subadjacentBracket

/-- If `(A, ∘_λ, *_λ)` is a differential Novikov--Poisson conformal algebra, then
`(A, ∘_λ, star.subadjacentBracket)` is a transposed Poisson conformal algebra. -/
theorem IsDiffNovikovPoissonConformal.isTPCA_subadjacentBracket {circ star : ConformalProd R A}
    (h : IsDiffNovikovPoissonConformal circ star) : IsTPCA circ star.subadjacentBracket :=
  h.isPreLiePoissonConformal.isTPCA_subadjacentBracket

end NovikovAndPreLieFamilies

/-! ### 4. Conformal Derivations, Wronskian Brackets, and the Virasoro Witness -/

section DerivationAndWronskian

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A] [Module R[X] A]
  [IsScalarTower R R[X] A]

/-- The conformal `λ`-product `a *_λ b = a ∘_λ D(b)` twisted on the right by an `R[∂]`-linear
endomorphism `D : A →ₗ[R[X]] A`. -/
def derivConformalProd (circ : ConformalProd R A) (D : A →ₗ[R[X]] A) : ConformalProd R A where
  toLinearMap :=
    LinearMap.mk₂ R (fun a b ↦ circ a (D b))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      (fun r a b ↦ by rw [LinearMap.map_smul_of_tower, circ.map_smul_right])
  map_partial_left' a b := circ.map_partial_left a (D b)
  map_partial_right' a b := by dsimp; rw [D.map_smul (X : R[X]) b, circ.map_partial_right]

theorem derivConformalProd_def (circ : ConformalProd R A) (D : A →ₗ[R[X]] A) :
    (derivConformalProd circ D).toLinearMap =
      LinearMap.mk₂ R (fun a b ↦ circ a (D b))
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
        (fun r a b ↦ by rw [LinearMap.map_smul_of_tower, circ.map_smul_right]) := by rfl

@[simp, grind =]
theorem derivConformalProd_apply (circ : ConformalProd R A) (D : A →ₗ[R[X]] A) (a b : A) :
    derivConformalProd circ D a b = circ a (D b) := by rfl

/-- Operator-valued evaluation of `derivConformalProd circ D` acts as `circ.evalAt P` with `D`
applied to the second factor. -/
theorem derivConformalProd_evalAt {σ : Type*} (circ : ConformalProd R A) (D : A →ₗ[R[X]] A)
    (P : (MvPolynomial σ R)[X]) (u v : ConformalSpace R σ A) :
    (derivConformalProd circ D).evalAt P u v = circ.evalAt P u (ConformalSpace.mapLinear D v) := by
  induction u using ConformalSpace.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply]; rw [hx, hy]
  | single m₁ a =>
    induction v using ConformalSpace.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add]; rw [hx, hy]
    | single m₂ b =>
      rw [(derivConformalProd circ D).evalAt_single, ConformalSpace.mapLinear_single,
        circ.evalAt_single, derivConformalProd_apply]

private lemma isMixedAssociative_derivConformalProd {circ : ConformalProd R A}
    (hassoc : circ.IsAssociative) (D : A →ₗ[R[X]] A) :
    IsMixedAssociative circ (derivConformalProd circ D) := by
  refine isMixedAssociative_iff.mpr fun a b c ↦ ?_
  rw [derivConformalProd_evalAt, derivConformalProd_evalAt, ConformalSpace.mapLinear_ofVal]
  simpa only [Polynomial.C_add, ← lam₂_def, ← mu₂_def] using
    hassoc.evalAt_pure (MvPolynomial.X 0) (MvPolynomial.X 1)
      (ofVal R (Fin 2) a) (ofVal R (Fin 2) b) (ofVal R (Fin 2) (D c))

/-- For any commutative associative conformal algebra `(A, ∘_λ)` and conformal derivation `D`, the
product `a *_λ b = a ∘_λ D(b)` defines a Novikov conformal algebra. -/
theorem isNovikov_derivConformalProd {circ : ConformalProd R A} {D : A →ₗ[R[X]] A}
    (hca : circ.IsCommAssociative) (hD : IsConformalDerivation circ D) :
    (derivConformalProd circ D).IsNovikov := by
  rcases ConformalProd.isCommAssociative_iff.mp hca with ⟨hcomm, hassoc⟩
  refine ConformalProd.isNovikov_iff.mpr ⟨ConformalProd.isLeftSymmetric_iff.mpr fun a b c ↦ ?_,
    fun a b c ↦ ?_⟩
  · simp only [derivConformalProd_evalAt, hD.mapLinear_evalAt, ConformalSpace.mapLinear_ofVal,
      map_add]
    have ha1 := hassoc.evalAt_pure (MvPolynomial.X 0) (MvPolynomial.X 1)
      (ofVal R (Fin 2) a) (ofVal R (Fin 2) (D b)) (ofVal R (Fin 2) (D c))
    have ha2 := hassoc.evalAt_pure (MvPolynomial.X 1) (MvPolynomial.X 0)
      (ofVal R (Fin 2) b) (ofVal R (Fin 2) (D a)) (ofVal R (Fin 2) (D c))
    rw [Polynomial.C_add, ← lam₂_def, ← mu₂_def] at ha1
    rw [Polynomial.C_add, add_comm (C (MvPolynomial.X 1) : (MvPolynomial (Fin 2) R)[X]),
      ← lam₂_def, ← mu₂_def] at ha2
    rw [← ha1, ← ha2, hca.left_comm a b (D (D c))]
    abel
  · simp only [derivConformalProd_evalAt, ConformalSpace.mapLinear_ofVal]
    have hp : -partial₂ R - mu₂ R = -Polynomial.X - mu₂ R := by rw [partial₂_def]
    have ha := hassoc.evalAt_pure (MvPolynomial.X 0) (MvPolynomial.X 1)
      (ofVal R (Fin 2) a) (ofVal R (Fin 2) (D b)) (ofVal R (Fin 2) (D c))
    rw [Polynomial.C_add, ← lam₂_def, ← mu₂_def] at ha
    rw [hp, hcomm.evalAt_neg_partial_sub (mu₂ R), ← hca.left_comm a (D b) (D c), ha]

/-- For any commutative associative conformal algebra `(A, ∘_λ)` and conformal derivation `D`, the
triple `(A, ∘_λ, derivConformalProd circ D)` is a pre-Lie commutative conformal algebra. -/
theorem isPreLieCommConformal_derivConformalProd {circ : ConformalProd R A} {D : A →ₗ[R[X]] A}
    (hca : circ.IsCommAssociative) (hD : IsConformalDerivation circ D) :
    IsPreLieCommConformal circ (derivConformalProd circ D) := by
  have hassoc := (ConformalProd.isCommAssociative_iff.mp hca).2
  refine isPreLieCommConformal_iff.mpr
    ⟨hca, (ConformalProd.isNovikov_iff.mp (isNovikov_derivConformalProd hca hD)).1, fun a b c ↦ ?_⟩
  simp only [derivConformalProd_evalAt, hD.mapLinear_evalAt, ConformalSpace.mapLinear_ofVal,
    map_add]
  have ha := hassoc.evalAt_pure (MvPolynomial.X 0) (MvPolynomial.X 1)
    (ofVal R (Fin 2) a) (ofVal R (Fin 2) (D b)) (ofVal R (Fin 2) c)
  rw [Polynomial.C_add, ← lam₂_def, ← mu₂_def] at ha
  rw [ha, hca.left_comm a b (D c)]

/-- For any commutative associative conformal algebra `(A, ∘_λ)` and conformal derivation `D`, the
triple `(A, ∘_λ, derivConformalProd circ D)` is a Novikov--Poisson conformal algebra. -/
theorem isNovikovPoissonConformal_derivConformalProd {circ : ConformalProd R A} {D : A →ₗ[R[X]] A}
    (hca : circ.IsCommAssociative) (hD : IsConformalDerivation circ D) :
    IsNovikovPoissonConformal circ (derivConformalProd circ D) := by
  have hassoc := (ConformalProd.isCommAssociative_iff.mp hca).2
  have hf7 := isMixedAssociative_derivConformalProd hassoc D
  have hplp := (isPreLieCommConformal_derivConformalProd hca hD).isPreLiePoissonConformal hf7
  exact isNovikovPoissonConformal_iff.mpr
    ⟨hca, isNovikov_derivConformalProd hca hD, hf7, (isPreLiePoissonConformal_iff.mp hplp).2.2.2⟩

/-- For any commutative associative conformal algebra `(A, ∘_λ)` and conformal derivation `D`, the
triple `(A, ∘_λ, derivConformalProd circ D)` is a differential Novikov--Poisson conformal algebra.
-/
theorem isDiffNovikovPoissonConformal_derivConformalProd {circ : ConformalProd R A}
    {D : A →ₗ[R[X]] A} (hca : circ.IsCommAssociative) (hD : IsConformalDerivation circ D) :
    IsDiffNovikovPoissonConformal circ (derivConformalProd circ D) :=
  isDiffNovikovPoissonConformal_iff.mpr
    ⟨isNovikovPoissonConformal_derivConformalProd hca hD,
      (isPreLieCommConformal_derivConformalProd hca hD).2.2⟩

/-- The Wronskian conformal bracket `[a_λ b] = a ∘_λ D(b) - b ∘_{-∂ - λ} D(a)` defined as the
sub-adjacent commutator of `derivConformalProd circ D`. -/
def wronskianConformalBracket (circ : ConformalProd R A) (D : A →ₗ[R[X]] A) : ConformalProd R A :=
  (derivConformalProd circ D).subadjacentBracket

theorem wronskianConformalBracket_def (circ : ConformalProd R A) (D : A →ₗ[R[X]] A) :
    wronskianConformalBracket circ D = (derivConformalProd circ D).subadjacentBracket := by rfl

@[simp, grind =]
theorem wronskianConformalBracket_apply (circ : ConformalProd R A) (D : A →ₗ[R[X]] A) (a b : A) :
    wronskianConformalBracket circ D a b = circ a (D b) - circ.op (D a) b := by
  rw [wronskianConformalBracket_def, ConformalProd.subadjacentBracket_apply,
    derivConformalProd_apply, ConformalProd.op_def, derivConformalProd_apply, ConformalProd.op_def]

/-- Operator-valued evaluation of `wronskianConformalBracket circ D` at `P`:
`[u_P v] = u ∘_P D(v) - v ∘_{-∂ - P} D(u)`. -/
theorem wronskianConformalBracket_evalAt {σ : Type*} (circ : ConformalProd R A) (D : A →ₗ[R[X]] A)
    (P : (MvPolynomial σ R)[X]) (u v : ConformalSpace R σ A) :
    (wronskianConformalBracket circ D).evalAt P u v =
      circ.evalAt P u (ConformalSpace.mapLinear D v) -
        circ.evalAt (-Polynomial.X - P) v (ConformalSpace.mapLinear D u) := by
  rw [wronskianConformalBracket_def, ConformalProd.subadjacentBracket_def,
    ConformalProd.evalAt_sub_op, ConformalProd.op_evalAt, derivConformalProd_evalAt,
    derivConformalProd_evalAt]

/-- Explicit Wronskian formula `[a_P b] = a ∘_P D(b) - b ∘_{-∂ - P} D(a)` on constant elements in
`ConformalSpace R σ A`. -/
theorem wronskianConformalBracket_evalAt_ofVal {σ : Type*} (circ : ConformalProd R A)
    (D : A →ₗ[R[X]] A) (P : (MvPolynomial σ R)[X]) (a b : A) :
    (wronskianConformalBracket circ D).evalAt P (ofVal R σ a) (ofVal R σ b) =
      circ.evalAt P (ofVal R σ a) (ofVal R σ (D b)) -
        circ.evalAt (-Polynomial.X - P) (ofVal R σ b) (ofVal R σ (D a)) := by
  rw [wronskianConformalBracket_evalAt, ConformalSpace.mapLinear_ofVal,
    ConformalSpace.mapLinear_ofVal]

/-- For any commutative associative conformal algebra `(A, ∘_λ)` and conformal derivation `D`, the
Wronskian conformal bracket `[a_λ b] = a ∘_λ D(b) - b ∘_{-∂ - λ} D(a)` makes `(A, ∘_λ, [·_λ ·])` a
transposed Poisson conformal algebra. -/
theorem isTPCA_wronskianConformalBracket {circ : ConformalProd R A} {D : A →ₗ[R[X]] A}
    (hca : circ.IsCommAssociative) (hD : IsConformalDerivation circ D) :
    IsTPCA circ (wronskianConformalBracket circ D) :=
  (isNovikovPoissonConformal_derivConformalProd hca hD).isTPCA_subadjacentBracket

/-- On every commutative associative conformal algebra `(A, ∘_λ)`, the canonical translation
derivation `D = ∂` (`partialLinearMap R A`) produces a transposed Poisson conformal algebra via
`[a_λ b] = a ∘_λ (∂ b) - b ∘_{-∂ - λ} (∂ a)`. -/
theorem isTPCA_wronskianConformalBracket_partial {circ : ConformalProd R A}
    (hca : circ.IsCommAssociative) :
    IsTPCA circ (wronskianConformalBracket circ (partialLinearMap R A)) :=
  isTPCA_wronskianConformalBracket hca (isConformalDerivation_partial circ)

end DerivationAndWronskian

/-! ### 5. Concrete Rank-`1` Realization: Free Commutative Conformal Algebra and Virasoro TPCA -/

section Rank1VirasoroRealization

variable {R : Type*} [CommRing R]

/-- The free rank-`1` conformal product `mkRank1 (1 : R[X][X])` (`1 ∘_λ 1 = 1`) on `R[X]` is
commutative and associative over every commutative ring `R`. -/
theorem isCommAssociative_mkRank1_one : (mkRank1 (1 : R[X][X])).IsCommAssociative := by
  refine ConformalProd.isCommAssociative_iff.mpr
    ⟨isCommutative_of_span span_singleton_one ?_, isAssociative_of_span span_singleton_one ?_⟩
  · rintro x rfl y rfl
    rw [ConformalProd.op_def, mkRank1_one_one, one_smul, PolynomialModule.comp_single, pow_zero,
      one_smul]
  · rintro x rfl y rfl z rfl
    simp only [mkRank1_evalAt_one, map_one, one_apply_eq_self]

/-- On the free rank-`1` commutative associative conformal algebra `(R[X], mkRank1 1)`, the
Wronskian conformal bracket with respect to `∂` (`partialLinearMap R R[X]`) coincides identically
with the Virasoro Lie conformal bracket `[L_λ L] = (∂ + 2λ) L`. -/
theorem wronskianConformalBracket_mkRank1_one_partial :
    wronskianConformalBracket (mkRank1 (1 : R[X][X])) (partialLinearMap R R[X]) =
      virasoroBracket R := by
  refine conformalProd_eq_of_span span_singleton_one ?_
  rintro x rfl y rfl
  have hcomm := (ConformalProd.isCommAssociative_iff.mp (isCommAssociative_mkRank1_one (R := R))).1
  rw [wronskianConformalBracket_apply, hcomm.op_eq, partialLinearMap_apply,
    ConformalProd.map_partial_right, ConformalProd.map_partial_left, mkRank1_one_one, one_smul,
    virasoroBracket_one_one, ← sub_smul]
  congr 1
  ring

/-- Concrete non-degenerate differential Novikov--Poisson conformal algebra structure on `R[X]`
arising from `mkRank1 1` and `∂`. -/
theorem isDiffNovikovPoissonConformal_mkRank1_one_partial :
    IsDiffNovikovPoissonConformal (mkRank1 (1 : R[X][X]))
      (derivConformalProd (mkRank1 (1 : R[X][X])) (partialLinearMap R R[X])) :=
  isDiffNovikovPoissonConformal_derivConformalProd isCommAssociative_mkRank1_one
    (isConformalDerivation_partial _)

/-- The free rank-`1` commutative associative product `mkRank1 1` and the Virasoro Lie conformal
bracket form a transposed Poisson conformal algebra on `R[X]`. -/
theorem isTPCA_mkRank1_one_virasoroBracket :
    IsTPCA (mkRank1 (1 : R[X][X])) (virasoroBracket R) := by
  rw [← wronskianConformalBracket_mkRank1_one_partial]
  exact isTPCA_wronskianConformalBracket_partial isCommAssociative_mkRank1_one

/-- Non-vanishing witness on `R[X]` over any nontrivial commutative ring `R`: the commutative
associative product `mkRank1 1`, the derivation-twisted Novikov product, and the resulting
Wronskian/Virasoro bracket are all nonzero. -/
theorem mkRank1_one_virasoro_ne_zero [Nontrivial R] :
    mkRank1 (1 : R[X][X]) ≠ 0 ∧
      derivConformalProd (mkRank1 (1 : R[X][X])) (partialLinearMap R R[X]) ≠ 0 ∧
      virasoroBracket R ≠ 0 := by
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · have hc := congr_arg (fun p ↦ (p.coeff 0).coeff 0) (congr_fun (DFunLike.congr_fun h0 1) 1)
    simp [mkRank1_one_one] at hc
  · have hc := congr_arg (fun p ↦ ((PolynomialModule.equivPolynomialSelf p).coeff 1).coeff 0)
      (congr_fun (DFunLike.congr_fun h1 1) 1)
    rw [derivConformalProd_apply, partialLinearMap_apply, ConformalProd.map_partial_right,
      mkRank1_one_one, one_smul, ConformalProd.zero_apply, map_smul] at hc
    simp at hc
  · have hc := congr_arg (fun p ↦ ((PolynomialModule.equivPolynomialSelf p).coeff 0).coeff 1)
      (congr_fun (DFunLike.congr_fun h2 1) 1)
    rw [virasoroBracket_one_one, ConformalProd.zero_apply, map_smul] at hc
    simp at hc

end Rank1VirasoroRealization

end Papers.arxiv_2603_14735
