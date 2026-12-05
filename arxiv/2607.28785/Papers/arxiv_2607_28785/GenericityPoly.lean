module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Gabrielov, Dm. Novikov, T. Novikov, B.
   Shapiro, "From 12 to 6: Sharpening the Three-Charge Bound in Maxwell's Problem",
   arXiv:2607.28785, https://arxiv.org/abs/2607.28785. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28785.Defs
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import TauCeti.RingTheory.Polynomial.Resultant.Basic

import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Integral

/-!
# Universal Resultant Polynomials and Zariski-Open Parameter Locus

This module equips `ChargeParams ℝ` with the Euclidean product topology, introduces the rational
witness tuple `thetaWitness = (3 / 10, 7 / 5, 7 / 10, 14 / 5, 1 / 2)`, develops bivariate
specialization and Sylvester resultant degree bounds, and constructs the universal integer
polynomial `witnessPolyInt : MvPolynomial (Fin 5) ℤ` and its complexification
`witnessPoly : MvPolynomial (Fin 5) ℂ` cutting out the complement of `genericParams`.

## Main declarations

* `ChargeParams.equivFin5`, `instTopologicalSpaceChargeParams`, `ChargeParams.homeomorphFin5`:
  Euclidean topology on `ChargeParams ℝ` via `Fin 5 → ℝ`.
* `thetaWitness`, `thetaWitnessReal`, `thetaWitnessComplex`: rational witness parameter tuple and
  its real and complex embeddings.
* `evalFPoly`, `evalGPoly`, `toBivarG`, `toBivarF`: univariate specialization and bivariate view
  homomorphisms on `MvPolynomial (Fin 2) K`.
* `witnessPolyInt`, `witnessPoly`, `genericParams`: explicit nondegeneracy and resultant
  polynomial and its nonvanishing locus in `ChargeParams ℂ`.

## Source correspondence

* Section `\label{sec:genericity}` (`\eqref{eq:witness}`--`\eqref{eq:generic-gcd}`): universal
  resultant construction and parameter-space topology.

## Formalization Notes

None.
-/

public section

open MvPolynomial
open scoped Polynomial

namespace Papers.arxiv_2607_28785

/-! ### 1. Topology on `ChargeParams ℝ` and witness parameters -/

/-- Equivalence between `ChargeParams K` and `Fin 5 → K`. -/
@[expose]
def ChargeParams.equivFin5 (K : Type*) : ChargeParams K ≃ (Fin 5 → K) where
  toFun := ChargeParams.toVec
  invFun v := ⟨v 0, v 1, v 2, v 3, v 4⟩
  left_inv θ := by ext <;> rfl
  right_inv v := by
    ext i
    fin_cases i <;> rfl

/-- Evaluation of `ChargeParams.equivFin5`. -/
@[simp, grind =]
theorem ChargeParams.equivFin5_apply (K : Type*) (θ : ChargeParams K) :
    ChargeParams.equivFin5 K θ = θ.toVec := rfl

/-- Evaluation of `(ChargeParams.equivFin5 K).symm`. -/
@[simp, grind =]
theorem ChargeParams.equivFin5_symm_apply (K : Type*) (v : Fin 5 → K) :
    (ChargeParams.equivFin5 K).symm v = ⟨v 0, v 1, v 2, v 3, v 4⟩ := rfl

/-- Euclidean product topology on `ChargeParams ℝ` induced from `Fin 5 → ℝ`. -/
instance instTopologicalSpaceChargeParams : TopologicalSpace (ChargeParams ℝ) :=
  TopologicalSpace.induced (ChargeParams.equivFin5 ℝ) inferInstance

/-- Homeomorphism between `ChargeParams ℝ` and `Fin 5 → ℝ`. -/
@[expose]
def ChargeParams.homeomorphFin5 : ChargeParams ℝ ≃ₜ (Fin 5 → ℝ) where
  toEquiv := ChargeParams.equivFin5 ℝ
  continuous_toFun := continuous_induced_dom
  continuous_invFun := by
    refine continuous_induced_rng.mpr ?_
    have hid : (⇑(ChargeParams.equivFin5 ℝ) ∘ (ChargeParams.equivFin5 ℝ).invFun) = id := by
      ext v i
      fin_cases i <;> rfl
    rw [hid]
    exact continuous_id

/-- Evaluation of `ChargeParams.homeomorphFin5`. -/
@[simp, grind =]
theorem ChargeParams.homeomorphFin5_apply (θ : ChargeParams ℝ) :
    ChargeParams.homeomorphFin5 θ = θ.toVec := rfl

/-- Evaluation of `ChargeParams.homeomorphFin5.symm`. -/
@[simp, grind =]
theorem ChargeParams.homeomorphFin5_symm_apply (v : Fin 5 → ℝ) :
    ChargeParams.homeomorphFin5.symm v = ⟨v 0, v 1, v 2, v 3, v 4⟩ := rfl

/-- Rational witness parameter tuple `(3 / 10, 7 / 5, 7 / 10, 14 / 5, 1 / 2)`. -/
@[expose]
def thetaWitness : ChargeParams ℚ :=
  ⟨3 / 10, 7 / 5, 7 / 10, 14 / 5, 1 / 2⟩

/-- Defining formula for `thetaWitness`. -/
theorem thetaWitness_def :
    thetaWitness = (⟨3 / 10, 7 / 5, 7 / 10, 14 / 5, 1 / 2⟩ : ChargeParams ℚ) := rfl

/-- Real witness parameter tuple. -/
@[expose]
noncomputable def thetaWitnessReal : ChargeParams ℝ :=
  thetaWitness.map (algebraMap ℚ ℝ)

/-- Defining formula for `thetaWitnessReal`. -/
theorem thetaWitnessReal_def :
    thetaWitnessReal = thetaWitness.map (algebraMap ℚ ℝ) := rfl

/-- Complex witness parameter tuple. -/
@[expose]
noncomputable def thetaWitnessComplex : ChargeParams ℂ :=
  thetaWitness.map (algebraMap ℚ ℂ)

/-- Defining formula for `thetaWitnessComplex`. -/
theorem thetaWitnessComplex_def :
    thetaWitnessComplex = thetaWitness.map (algebraMap ℚ ℂ) := rfl

/-- Complexification of `thetaWitnessReal` equals `thetaWitnessComplex`. -/
@[simp, grind =]
theorem toComplex_thetaWitnessReal : thetaWitnessReal.toComplex = thetaWitnessComplex := by
  ext <;> simp [ChargeParams.toComplex_def, thetaWitnessReal, thetaWitnessComplex]

/-- The real witness `thetaWitnessReal` is admissible. -/
theorem isAdmissible_thetaWitnessReal : IsAdmissible thetaWitnessReal := by
  rw [isAdmissible_iff]
  norm_num [thetaWitnessReal, thetaWitness]

/-! ### 2. Polynomial specialization and resultant helpers -/

/-- Base change of `xi1Poly` along a ring homomorphism. -/
theorem map_xi1Poly {K L : Type*} [CommRing K] [CommRing L]
    (φ : K →+* L) (θ : ChargeParams K) :
    MvPolynomial.map φ (xi1Poly θ) = xi1Poly (θ.map φ) := by
  simp [xi1Poly_def]

/-- Base change of `xi2Poly` along a ring homomorphism. -/
theorem map_xi2Poly {K L : Type*} [CommRing K] [CommRing L]
    (φ : K →+* L) (θ : ChargeParams K) :
    MvPolynomial.map φ (xi2Poly θ) = xi2Poly (θ.map φ) := by
  simp [xi2Poly_def]

/-- Base change of `xi3Poly` along a ring homomorphism. -/
theorem map_xi3Poly {K L : Type*} [CommRing K] [CommRing L]
    (φ : K →+* L) (θ : ChargeParams K) :
    MvPolynomial.map φ (xi3Poly θ) = xi3Poly (θ.map φ) := by
  simp [xi3Poly_def]

/-- Base change of `piPoly` along a ring homomorphism. -/
theorem map_piPoly {K L : Type*} [CommRing K] [CommRing L]
    (φ : K →+* L) (θ : ChargeParams K) :
    MvPolynomial.map φ (piPoly θ) = piPoly (θ.map φ) := by
  simp [piPoly_def, map_xi3Poly]

/-- Base change of `sigmaPoly` along a ring homomorphism. -/
theorem map_sigmaPoly {K L : Type*} [CommRing K] [CommRing L]
    (φ : K →+* L) (θ : ChargeParams K) :
    MvPolynomial.map φ (sigmaPoly θ) = sigmaPoly (θ.map φ) := by
  simp [sigmaPoly_def, map_xi2Poly]

/-- Base change of `QPoly` along a ring homomorphism. -/
theorem map_QPoly {K L : Type*} [CommRing K] [CommRing L]
    (φ : K →+* L) (θ : ChargeParams K) :
    MvPolynomial.map φ (QPoly θ) = QPoly (θ.map φ) := by
  simp [QPoly_def, map_xi1Poly, map_xi2Poly, map_xi3Poly, map_piPoly, map_sigmaPoly]

/-- Base change of `Q1Poly` along a ring homomorphism. -/
theorem map_Q1Poly {K L : Type*} [CommRing K] [CommRing L]
    (φ : K →+* L) (θ : ChargeParams K) :
    MvPolynomial.map φ (Q1Poly θ) = Q1Poly (θ.map φ) := by
  simp [Q1Poly_def, map_ofNat]

/-- Base change of `qBoundPoly` along a ring homomorphism. -/
theorem map_qBoundPoly {K L : Type*} [CommRing K] [CommRing L]
    (φ : K →+* L) (θ : ChargeParams K) :
    MvPolynomial.map φ (qBoundPoly θ) = qBoundPoly (θ.map φ) := by
  simp [qBoundPoly_def, map_ofNat]

/-- Base change of `BHatPoly` along a ring homomorphism. -/
theorem map_BHatPoly {K L : Type*} [CommRing K] [CommRing L]
    (φ : K →+* L) (θ : ChargeParams K) :
    MvPolynomial.map φ (BHatPoly θ) = BHatPoly (θ.map φ) := by
  simp [BHatPoly_def, map_ofNat]

/-- Base change of `RHatPoly` along a ring homomorphism. -/
theorem map_RHatPoly {K L : Type*} [CommRing K] [CommRing L]
    (φ : K →+* L) (θ : ChargeParams K) :
    MvPolynomial.map φ (RHatPoly θ) = RHatPoly (θ.map φ) := by
  have hp0 : MvPolynomial.map φ (pderiv 0 (Q1Poly θ)) = pderiv 0 (Q1Poly (θ.map φ)) := by
    rw [← pderiv_map, map_Q1Poly]
  have hp1 : MvPolynomial.map φ (pderiv 1 (Q1Poly θ)) = pderiv 1 (Q1Poly (θ.map φ)) := by
    rw [← pderiv_map, map_Q1Poly]
  rw [RHatPoly_def, RHatPoly_def]
  simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_one, map_ofNat,
    map_C, map_X, map_xi2Poly, map_xi3Poly, map_piPoly, map_sigmaPoly,
    map_Q1Poly, map_qBoundPoly, map_BHatPoly, ChargeParams.map_alpha, hp0, hp1]

/-- Specialize `X 0 ↦ f₀` in `MvPolynomial (Fin 2) K`, yielding a univariate polynomial in `X 1`. -/
@[expose]
noncomputable def evalFPoly {K : Type*} [CommRing K] (f₀ : K) :
    MvPolynomial (Fin 2) K →+* K[X] :=
  MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.C f₀, Polynomial.X]

/-- Defining formula for `evalFPoly`. -/
theorem evalFPoly_def {K : Type*} [CommRing K] (f₀ : K) :
    evalFPoly f₀ = MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.C f₀, Polynomial.X] := rfl

/-- Specialize `X 1 ↦ g₀` in `MvPolynomial (Fin 2) K`, yielding a univariate polynomial in `X 0`. -/
@[expose]
noncomputable def evalGPoly {K : Type*} [CommRing K] (g₀ : K) :
    MvPolynomial (Fin 2) K →+* K[X] :=
  MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.C g₀]

/-- Defining formula for `evalGPoly`. -/
theorem evalGPoly_def {K : Type*} [CommRing K] (g₀ : K) :
    evalGPoly g₀ = MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.C g₀] := rfl

/-- View `MvPolynomial (Fin 2) K` as a polynomial in `g = X 1` over `K[f] = K[X]`. -/
@[expose]
noncomputable def toBivarG {K : Type*} [CommRing K] :
    MvPolynomial (Fin 2) K →+* K[X][X] :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C) ![Polynomial.C Polynomial.X, Polynomial.X]

/-- Defining formula for `toBivarG`. -/
theorem toBivarG_def {K : Type*} [CommRing K] :
    (toBivarG : MvPolynomial (Fin 2) K →+* K[X][X]) =
      MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
        ![Polynomial.C Polynomial.X, Polynomial.X] := rfl

/-- View `MvPolynomial (Fin 2) K` as a polynomial in `f = X 0` over `K[g] = K[X]`. -/
@[expose]
noncomputable def toBivarF {K : Type*} [CommRing K] :
    MvPolynomial (Fin 2) K →+* K[X][X] :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C) ![Polynomial.X, Polynomial.C Polynomial.X]

/-- Defining formula for `toBivarF`. -/
theorem toBivarF_def {K : Type*} [CommRing K] :
    (toBivarF : MvPolynomial (Fin 2) K →+* K[X][X]) =
      MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
        ![Polynomial.X, Polynomial.C Polynomial.X] := rfl

/-- Evaluating `evalFPoly f₀ P` at `g₀` equals `MvPolynomial.eval ![f₀, g₀] P`. -/
theorem eval_evalFPoly {K : Type*} [CommRing K] (f₀ g₀ : K)
    (P : MvPolynomial (Fin 2) K) :
    (evalFPoly f₀ P).eval g₀ = MvPolynomial.eval ![f₀, g₀] P := by
  rw [evalFPoly_def, ← Polynomial.coe_evalRingHom, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.hom_eval₂]
  congr 1
  · ext; simp
  · ext i; fin_cases i <;> simp

/-- Evaluating `evalGPoly g₀ P` at `f₀` equals `MvPolynomial.eval ![f₀, g₀] P`. -/
theorem eval_evalGPoly {K : Type*} [CommRing K] (f₀ g₀ : K)
    (P : MvPolynomial (Fin 2) K) :
    (evalGPoly g₀ P).eval f₀ = MvPolynomial.eval ![f₀, g₀] P := by
  rw [evalGPoly_def, ← Polynomial.coe_evalRingHom, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.hom_eval₂]
  congr 1
  · ext; simp
  · ext i; fin_cases i <;> simp

/-- Mapping coefficients of `evalFPoly f₀ P` commutes with `MvPolynomial.map`. -/
theorem map_evalFPoly {K L : Type*} [CommRing K] [CommRing L]
    (φ : K →+* L) (f₀ : K) (P : MvPolynomial (Fin 2) K) :
    (evalFPoly f₀ P).map φ = evalFPoly (φ f₀) (P.map φ) := by
  rw [evalFPoly_def, evalFPoly_def, ← Polynomial.coe_mapRingHom, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.coe_eval₂Hom, MvPolynomial.hom_eval₂, MvPolynomial.eval₂_map]
  congr 1
  · ext; simp
  · ext i; fin_cases i <;> simp

/-- Mapping coefficients of `evalGPoly g₀ P` commutes with `MvPolynomial.map`. -/
theorem map_evalGPoly {K L : Type*} [CommRing K] [CommRing L]
    (φ : K →+* L) (g₀ : K) (P : MvPolynomial (Fin 2) K) :
    (evalGPoly g₀ P).map φ = evalGPoly (φ g₀) (P.map φ) := by
  rw [evalGPoly_def, evalGPoly_def, ← Polynomial.coe_mapRingHom, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.coe_eval₂Hom, MvPolynomial.hom_eval₂, MvPolynomial.eval₂_map]
  congr 1
  · ext; simp
  · ext i; fin_cases i <;> simp

/-- Mapping coefficients of `toBivarG P` commutes with `MvPolynomial.map`. -/
theorem map_toBivarG {K L : Type*} [CommRing K] [CommRing L]
    (φ : K →+* L) (P : MvPolynomial (Fin 2) K) :
    (toBivarG P).map (Polynomial.mapRingHom φ) = toBivarG (P.map φ) := by
  rw [toBivarG_def, toBivarG_def, ← Polynomial.coe_mapRingHom, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.coe_eval₂Hom, MvPolynomial.hom_eval₂, MvPolynomial.eval₂_map]
  congr 1
  · ext; simp
  · ext i; fin_cases i <;> simp

/-- Mapping coefficients of `toBivarF P` commutes with `MvPolynomial.map`. -/
theorem map_toBivarF {K L : Type*} [CommRing K] [CommRing L]
    (φ : K →+* L) (P : MvPolynomial (Fin 2) K) :
    (toBivarF P).map (Polynomial.mapRingHom φ) = toBivarF (P.map φ) := by
  rw [toBivarF_def, toBivarF_def, ← Polynomial.coe_mapRingHom, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.coe_eval₂Hom, MvPolynomial.hom_eval₂, MvPolynomial.eval₂_map]
  congr 1
  · ext; simp
  · ext i; fin_cases i <;> simp

/-- Evaluating the base variable `f₀` in `toBivarG P` recovers `evalFPoly f₀ P`. -/
theorem map_evalRingHom_toBivarG {K : Type*} [CommRing K] (f₀ : K)
    (P : MvPolynomial (Fin 2) K) :
    (toBivarG P).map (Polynomial.evalRingHom f₀) = evalFPoly f₀ P := by
  rw [toBivarG_def, evalFPoly_def, ← Polynomial.coe_mapRingHom, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.coe_eval₂Hom, MvPolynomial.hom_eval₂]
  congr 1
  · ext; simp
  · ext i; fin_cases i <;> simp

/-- Evaluating the base variable `g₀` in `toBivarF P` recovers `evalGPoly g₀ P`. -/
theorem map_evalRingHom_toBivarF {K : Type*} [CommRing K] (g₀ : K)
    (P : MvPolynomial (Fin 2) K) :
    (toBivarF P).map (Polynomial.evalRingHom g₀) = evalGPoly g₀ P := by
  rw [toBivarF_def, evalGPoly_def, ← Polynomial.coe_mapRingHom, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.coe_eval₂Hom, MvPolynomial.hom_eval₂]
  congr 1
  · ext; simp
  · ext i; fin_cases i <;> simp

private theorem monomial_fin2_eq {K : Type*} [CommRing K] (m : Fin 2 →₀ ℕ) (c : K) :
    MvPolynomial.monomial m c =
      MvPolynomial.C c * (MvPolynomial.X 0) ^ m 0 * (MvPolynomial.X 1) ^ m 1 := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Fin.prod_univ_two, mul_assoc]

private theorem evalFPoly_eq_sum {K : Type*} [CommRing K] (f₀ : K)
    (P : MvPolynomial (Fin 2) K) :
    evalFPoly f₀ P =
      ∑ m ∈ P.support, Polynomial.C (P.coeff m * f₀ ^ m 0) * Polynomial.X ^ m 1 := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [monomial_fin2_eq]
  simp [evalFPoly_def, mul_assoc]

private theorem evalGPoly_eq_sum {K : Type*} [CommRing K] (g₀ : K)
    (P : MvPolynomial (Fin 2) K) :
    evalGPoly g₀ P =
      ∑ m ∈ P.support, Polynomial.C (P.coeff m * g₀ ^ m 1) * Polynomial.X ^ m 0 := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [monomial_fin2_eq]
  simp [evalGPoly_def, mul_comm (Polynomial.X ^ m 0), mul_assoc]

private theorem toBivarG_eq_sum {K : Type*} [CommRing K] (P : MvPolynomial (Fin 2) K) :
    toBivarG P =
      ∑ m ∈ P.support,
        Polynomial.C (Polynomial.C (P.coeff m) * Polynomial.X ^ m 0) *
          (Polynomial.X : K[X][X]) ^ m 1 := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [monomial_fin2_eq]
  simp [toBivarG_def, mul_assoc]

/-- Univariate degree bound `(evalFPoly f₀ P).natDegree ≤ P.degreeOf 1`. -/
theorem natDegree_evalFPoly_le {K : Type*} [CommRing K] (f₀ : K)
    (P : MvPolynomial (Fin 2) K) :
    (evalFPoly f₀ P).natDegree ≤ P.degreeOf 1 := by
  rw [evalFPoly_eq_sum]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (le_degreeOf_of_mem_support 1 hm)

/-- Univariate degree bound `(evalGPoly g₀ P).natDegree ≤ P.degreeOf 0`. -/
theorem natDegree_evalGPoly_le {K : Type*} [CommRing K] (g₀ : K)
    (P : MvPolynomial (Fin 2) K) :
    (evalGPoly g₀ P).natDegree ≤ P.degreeOf 0 := by
  rw [evalGPoly_eq_sum]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (le_degreeOf_of_mem_support 0 hm)

private theorem natDegree_toBivarG_le {K : Type*} [CommRing K] (P : MvPolynomial (Fin 2) K) :
    (toBivarG P).natDegree ≤ P.degreeOf 1 := by
  rw [toBivarG_eq_sum]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (le_degreeOf_of_mem_support 1 hm)

private theorem natDegree_coeff_toBivarG_le_zero {K : Type*} [CommRing K]
    (P : MvPolynomial (Fin 2) K) (d : ℕ) :
    ((toBivarG P).coeff d).natDegree ≤ P.degreeOf 0 := by
  rw [toBivarG_eq_sum, Polynomial.finsetSum_coeff]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs
  · exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (le_degreeOf_of_mem_support 0 hm)
  · simp

private theorem natDegree_coeff_toBivarG_le_totalDegree {K : Type*} [CommRing K]
    (P : MvPolynomial (Fin 2) K) (d : ℕ) :
    ((toBivarG P).coeff d).natDegree ≤ P.totalDegree - d := by
  rw [toBivarG_eq_sum, Polynomial.finsetSum_coeff]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hd
  · have hle := le_totalDegree hm
    have hsum : m.sum (fun _ e ↦ e) = m 0 + m 1 := by
      have hm2 : m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) := by
        ext i; fin_cases i <;> simp
      conv_lhs => rw [hm2]
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
    refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    omega
  · simp

/-- Vanishing of the formal Sylvester resultant at a common root of two polynomials. -/
theorem resultant_eq_zero_of_eval_eq_zero {R : Type*} [CommRing R] {p q : R[X]}
    {m n : ℕ} (hp : p.natDegree ≤ m + 1) (hq : q.natDegree ≤ n + 1) {x : R}
    (hpx : p.eval x = 0) (hqx : q.eval x = 0) :
    p.resultant q (m + 1) (n + 1) = 0 := by
  nontriviality R
  obtain ⟨p₁, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hpx
  rcases eq_or_ne p₁ 0 with rfl | hp₁
  · rw [mul_zero]; simp
  · have hdeg : p₁.natDegree ≤ m := by
      have hmul := (Polynomial.monic_X_sub_C x).natDegree_mul' hp₁
      rw [Polynomial.natDegree_X_sub_C] at hmul
      omega
    rw [add_comm m 1, Polynomial.resultant_mul_left_of_natDegree_le
      (Polynomial.natDegree_X_sub_C_le x) hdeg hq,
      Polynomial.resultant_X_sub_C_left q (n + 1) x hq, hqx, zero_mul]

private theorem dvd_resultant_of_dvd_eval {R : Type*} [CommRing R] {p q : R[X]}
    {m n : ℕ} (hp : p.natDegree ≤ m + 1) (hq : q.natDegree ≤ n + 1) {x w : R}
    (hpx : w ∣ p.eval x) (hqx : w ∣ q.eval x) :
    w ∣ p.resultant q (m + 1) (n + 1) := by
  let π := Ideal.Quotient.mk (Ideal.span {w})
  have hw0 : π w = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have hpx' : (p.map π).eval (π x) = 0 := by
    rcases hpx with ⟨k, hk⟩
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, hk, map_mul, hw0, zero_mul]
  have hqx' : (q.map π).eval (π x) = 0 := by
    rcases hqx with ⟨k, hk⟩
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, hk, map_mul, hw0, zero_mul]
  have hres : π (p.resultant q (m + 1) (n + 1)) = 0 := by
    rw [← Polynomial.resultant_map_map]
    exact resultant_eq_zero_of_eval_eq_zero
      (Polynomial.natDegree_map_le.trans hp) (Polynomial.natDegree_map_le.trans hq) hpx' hqx'
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hres)

private theorem natDegree_det_le_of_potentials {R : Type*} [CommRing R]
    (M : Matrix (Fin 7) (Fin 7) R[X]) (u v : Fin 7 → ℤ) (D : ℕ)
    (hD : (∑ r : Fin 7, u r + ∑ c : Fin 7, v c) = D)
    (hM : ∀ r c : Fin 7, M r c ≠ 0 → ((M r c).natDegree : ℤ) ≤ u r + v c) :
    M.det.natDegree ≤ D := by
  rw [Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  by_cases h0 : ∃ c : Fin 7, M (σ c) c = 0
  · obtain ⟨c, hc⟩ := h0
    have hprod0 : (∏ i : Fin 7, M (σ i) i) = 0 := Finset.prod_eq_zero (Finset.mem_univ c) hc
    rw [hprod0, Polynomial.natDegree_zero]
    exact Nat.zero_le D
  · push Not at h0
    have hprod : ((∏ c : Fin 7, M (σ c) c).natDegree : ℤ) ≤ (D : ℤ) := by
      calc ((∏ c : Fin 7, M (σ c) c).natDegree : ℤ)
          ≤ ((∑ c : Fin 7, (M (σ c) c).natDegree : ℕ) : ℤ) :=
            Int.ofNat_le.mpr (Polynomial.natDegree_prod_le Finset.univ (fun c ↦ M (σ c) c))
        _ = ∑ c : Fin 7, ((M (σ c) c).natDegree : ℤ) := by simp
        _ ≤ ∑ c : Fin 7, (u (σ c) + v c) :=
            Finset.sum_le_sum fun c _ ↦ hM (σ c) c (h0 c)
        _ = (∑ c : Fin 7, u (σ c)) + ∑ c : Fin 7, v c := Finset.sum_add_distrib
        _ = (∑ r : Fin 7, u r) + ∑ c : Fin 7, v c := by rw [Equiv.sum_comp σ u]
        _ = D := hD
    exact Int.ofNat_le.mp hprod

private theorem natDegree_sylvester43_le {R : Type*} [CommRing R]
    (p q : R[X][X]) (dp dq : ℕ → ℕ)
    (hp : ∀ d, (p.coeff d).natDegree ≤ dp d)
    (hq : ∀ d, (q.coeff d).natDegree ≤ dq d)
    (u v : Fin 7 → ℤ) (D : ℕ)
    (hD : (∑ r : Fin 7, u r + ∑ c : Fin 7, v c) = D)
    (hdq : ∀ (c : Fin 4) (r : Fin 7), (c : ℕ) ≤ (r : ℕ) → (r : ℕ) ≤ (c : ℕ) + 3 →
      (dq ((r : ℕ) - (c : ℕ)) : ℤ) ≤ u r + v ⟨(c : ℕ), by omega⟩)
    (hdp : ∀ (c : Fin 3) (r : Fin 7), (c : ℕ) ≤ (r : ℕ) → (r : ℕ) ≤ (c : ℕ) + 4 →
      (dp ((r : ℕ) - (c : ℕ)) : ℤ) ≤ u r + v ⟨4 + (c : ℕ), by omega⟩) :
    (p.resultant q 4 3).natDegree ≤ D := by
  refine natDegree_det_le_of_potentials (Polynomial.sylvester p q 4 3) u v D hD fun r c hne ↦ ?_
  have hc : ∀ c' : Fin (4 + 3),
      (Polynomial.sylvester p q 4 3 r c' ≠ 0 →
        ((Polynomial.sylvester p q 4 3 r c').natDegree : ℤ) ≤ u r + v c') := by
    intro c'
    induction c' using Fin.addCases with
    | left c₀ =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Set.mem_Icc]
      split_ifs with hr
      · intro _; exact (Int.ofNat_le.mpr (hq (r - c₀))).trans (hdq c₀ r hr.1 hr.2)
      · intro h0; exact absurd rfl h0
    | right c₀ =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, Set.mem_Icc]
      split_ifs with hr
      · intro _; exact (Int.ofNat_le.mpr (hp (r - c₀))).trans (hdp c₀ r hr.1 hr.2)
      · intro h0; exact absurd rfl h0
  exact hc c hne

/-! ### 3. Universal resultant and subresultant-quotient polynomials -/

/-- Universal 5-variable integer polynomial ring `ℤ[a, b, ζ₁, ζ₂, α]`. -/
abbrev UnivRing := MvPolynomial (Fin 5) ℤ

/-- Universal parameter tuple in `UnivRing`. -/
@[expose]
noncomputable def thetaUniv : ChargeParams UnivRing :=
  ⟨MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3, MvPolynomial.X 4⟩

/-- Defining formula for `thetaUniv`. -/
theorem thetaUniv_def :
    thetaUniv =
      (⟨MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3,
        MvPolynomial.X 4⟩ : ChargeParams UnivRing) := rfl

/-- Universal nondegeneracy factor in `UnivRing`. -/
@[expose]
noncomputable def nondegPolyInt : UnivRing :=
  MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3 * MvPolynomial.X 4 *
    (MvPolynomial.X 4 + 1) * (2 * MvPolynomial.X 4 + 1) *
    ((MvPolynomial.X 0 - 1) ^ 2 + MvPolynomial.X 1 ^ 2) *
    (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2)

/-- Defining formula for `nondegPolyInt`. -/
theorem nondegPolyInt_def :
    nondegPolyInt =
      MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3 * MvPolynomial.X 4 *
        (MvPolynomial.X 4 + 1) * (2 * MvPolynomial.X 4 + 1) *
        ((MvPolynomial.X 0 - 1) ^ 2 + MvPolynomial.X 1 ^ 2) *
        (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) := rfl

/-- Universal resultant at `f = 1` of `Q` and `R̂`. -/
@[expose]
noncomputable def resG1Int : UnivRing :=
  Polynomial.resultant (evalFPoly 1 (QPoly thetaUniv))
    (evalFPoly 1 (RHatPoly thetaUniv)) 4 4

/-- Defining formula for `resG1Int`. -/
theorem resG1Int_def :
    resG1Int =
      Polynomial.resultant (evalFPoly 1 (QPoly thetaUniv))
        (evalFPoly 1 (RHatPoly thetaUniv)) 4 4 := rfl

/-- Universal resultant at `g = 1` of `Q` and `R̂`. -/
@[expose]
noncomputable def resF1Int : UnivRing :=
  Polynomial.resultant (evalGPoly 1 (QPoly thetaUniv))
    (evalGPoly 1 (RHatPoly thetaUniv)) 4 4

/-- Defining formula for `resF1Int`. -/
theorem resF1Int_def :
    resF1Int =
      Polynomial.resultant (evalGPoly 1 (QPoly thetaUniv))
        (evalGPoly 1 (RHatPoly thetaUniv)) 4 4 := rfl

/-- Universal `g`-resultant of `Q` and `∂_g Q`. -/
@[expose]
noncomputable def r2Univ : UnivRing[X] :=
  Polynomial.resultant (toBivarG (QPoly thetaUniv))
    (toBivarG (pderiv 1 (QPoly thetaUniv))) 4 3

/-- Defining formula for `r2Univ`. -/
theorem r2Univ_def :
    r2Univ =
      Polynomial.resultant (toBivarG (QPoly thetaUniv))
        (toBivarG (pderiv 1 (QPoly thetaUniv))) 4 3 := rfl

/-- Universal `g`-resultant of `∂_f Q` and `∂_g Q`. -/
@[expose]
noncomputable def r4Univ : UnivRing[X] :=
  Polynomial.resultant (toBivarG (pderiv 0 (QPoly thetaUniv)))
    (toBivarG (pderiv 1 (QPoly thetaUniv))) 4 3

/-- Defining formula for `r4Univ`. -/
theorem r4Univ_def :
    r4Univ =
      Polynomial.resultant (toBivarG (pderiv 0 (QPoly thetaUniv)))
        (toBivarG (pderiv 1 (QPoly thetaUniv))) 4 3 := rfl

private theorem natDegree_r2Univ_le : r2Univ.natDegree ≤ 24 := by
  rw [r2Univ_def]
  refine natDegree_sylvester43_le _ _ (fun d ↦ min 4 (6 - d)) (fun d ↦ min 4 (5 - d))
    (fun d ↦ le_min
      ((natDegree_coeff_toBivarG_le_zero _ d).trans (degreeOf_zero_QPoly_le thetaUniv))
      ((natDegree_coeff_toBivarG_le_totalDegree _ d).trans
        (Nat.sub_le_sub_right (totalDegree_QPoly_le thetaUniv) d)))
    (fun d ↦ le_min
      ((natDegree_coeff_toBivarG_le_zero _ d).trans
        ((degreeOf_pderiv_le 1 0 (QPoly thetaUniv)).trans
          (by simpa using degreeOf_zero_QPoly_le thetaUniv)))
      ((natDegree_coeff_toBivarG_le_totalDegree _ d).trans
        (Nat.sub_le_sub_right ((totalDegree_pderiv_le 1 (QPoly thetaUniv)).trans
          (Nat.sub_le_sub_right (totalDegree_QPoly_le thetaUniv) 1)) d)))
    ![5, 5, 5, 5, 4, 3, 2] ![-1, -1, -1, 0, -1, -1, 0] 24 (by decide)
    (fun c r h1 h2 ↦ by fin_cases c <;> fin_cases r <;> simp_all)
    (fun c r h1 h2 ↦ by fin_cases c <;> fin_cases r <;> simp_all)

private theorem natDegree_r4Univ_le : r4Univ.natDegree ≤ 21 := by
  rw [r4Univ_def]
  refine natDegree_sylvester43_le _ _ (fun d ↦ min 3 (5 - d)) (fun d ↦ min 4 (5 - d))
    (fun d ↦ le_min
      ((natDegree_coeff_toBivarG_le_zero _ d).trans
        ((degreeOf_pderiv_le 0 0 (QPoly thetaUniv)).trans
          (by simpa using Nat.sub_le_sub_right (degreeOf_zero_QPoly_le thetaUniv) 1)))
      ((natDegree_coeff_toBivarG_le_totalDegree _ d).trans
        (Nat.sub_le_sub_right ((totalDegree_pderiv_le 0 (QPoly thetaUniv)).trans
          (Nat.sub_le_sub_right (totalDegree_QPoly_le thetaUniv) 1)) d)))
    (fun d ↦ le_min
      ((natDegree_coeff_toBivarG_le_zero _ d).trans
        ((degreeOf_pderiv_le 1 0 (QPoly thetaUniv)).trans
          (by simpa using degreeOf_zero_QPoly_le thetaUniv)))
      ((natDegree_coeff_toBivarG_le_totalDegree _ d).trans
        (Nat.sub_le_sub_right ((totalDegree_pderiv_le 1 (QPoly thetaUniv)).trans
          (Nat.sub_le_sub_right (totalDegree_QPoly_le thetaUniv) 1)) d)))
    ![5, 5, 5, 5, 4, 3, 2] ![-1, -1, -1, 0, -2, -2, -1] 21 (by decide)
    (fun c r h1 h2 ↦ by fin_cases c <;> fin_cases r <;> simp_all)
    (fun c r h1 h2 ↦ by fin_cases c <;> fin_cases r <;> simp_all)

/-- Universal leading coefficient of `ξ₃(f)`. -/
@[expose]
noncomputable def denomPolyInt : UnivRing :=
  ((MvPolynomial.X 0 - 1) ^ 2 + MvPolynomial.X 1 ^ 2) * MvPolynomial.X 3 ^ 2

/-- Defining formula for `denomPolyInt`. -/
theorem denomPolyInt_def :
    denomPolyInt = ((MvPolynomial.X 0 - 1) ^ 2 + MvPolynomial.X 1 ^ 2) * MvPolynomial.X 3 ^ 2 :=
  rfl

/-- Universal univariate polynomial `ξ₃(f)` over `UnivRing`. -/
@[expose]
noncomputable def xi3Univ : UnivRing[X] :=
  evalGPoly 0 (xi3Poly thetaUniv)

/-- Defining formula for `xi3Univ`. -/
theorem xi3Univ_def : xi3Univ = evalGPoly 0 (xi3Poly thetaUniv) := rfl

private theorem xi3Univ_eq :
    xi3Univ =
      Polynomial.C denomPolyInt * Polynomial.X ^ 2 +
        Polynomial.C (2 * (MvPolynomial.X 0 * (MvPolynomial.X 0 - 1) + MvPolynomial.X 1 ^ 2) *
          MvPolynomial.X 2 * MvPolynomial.X 3) * Polynomial.X +
        Polynomial.C ((MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) * MvPolynomial.X 2 ^ 2) := by
  simp only [xi3Univ_def, xi3Poly_def, denomPolyInt_def, thetaUniv_def, evalGPoly_def,
    map_add, map_mul, map_pow, map_sub, map_one, eval₂Hom_C, eval₂Hom_X', Matrix.cons_val_zero]
  simp only [Polynomial.C_ofNat]
  ring

private theorem eval_toBivarG_eq {K : Type*} [CommRing K] (P : MvPolynomial (Fin 2) K)
    (g₀ : K[X]) :
    (toBivarG P).eval g₀ = MvPolynomial.eval ![Polynomial.X, g₀] (P.map Polynomial.C) := by
  rw [toBivarG_def, ← Polynomial.coe_evalRingHom, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.hom_eval₂, MvPolynomial.eval_map]
  congr 1
  · ext; simp
  · ext i; fin_cases i <;> simp

private theorem X_dvd_r2Univ_and_r4Univ :
    Polynomial.X ∣ r2Univ ∧ Polynomial.X ∣ r4Univ := by
  have hxi1 : MvPolynomial.eval ![Polynomial.X, (0 : UnivRing[X])]
      (xi1Poly (thetaUniv.map Polynomial.C)) =
      Polynomial.C (thetaUniv.zeta2 ^ 2) * Polynomial.X ^ 2 := by
    simp only [xi1Poly_def, ChargeParams.map_a, ChargeParams.map_b, ChargeParams.map_zeta2,
      MvPolynomial.eval_add, MvPolynomial.eval_pow, MvPolynomial.eval_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Polynomial.C_pow]
    ring
  have hp0 : MvPolynomial.eval ![Polynomial.X, (0 : UnivRing[X])]
      (pderiv 0 (xi1Poly (thetaUniv.map Polynomial.C))) =
      2 * Polynomial.C (thetaUniv.zeta2 ^ 2) * Polynomial.X := by
    simp only [pderiv_zero_xi1Poly, ChargeParams.map_a, ChargeParams.map_zeta2,
      MvPolynomial.eval_mul, MvPolynomial.eval_ofNat, MvPolynomial.eval_C, MvPolynomial.eval_add,
      MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Polynomial.C_pow]
    ring
  have hQ0 : Polynomial.X ∣ (toBivarG (QPoly thetaUniv)).eval 0 := by
    rw [eval_toBivarG_eq, map_QPoly, QPoly_def]
    simp only [map_sub, map_mul, map_neg, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_zero]
    rw [hxi1, hp0]
    refine ⟨(Polynomial.C (thetaUniv.zeta2 ^ 2) * Polynomial.X -
      Polynomial.C (thetaUniv.alpha + 1) * (2 * Polynomial.C (thetaUniv.zeta2 ^ 2) *
        Polynomial.X)) *
      (-MvPolynomial.eval ![Polynomial.X, 0] (sigmaPoly (thetaUniv.map Polynomial.C))) *
      MvPolynomial.eval ![Polynomial.X, 0] (xi3Poly (thetaUniv.map Polynomial.C)), ?_⟩
    simp only [ChargeParams.map_alpha, Polynomial.C_add, Polynomial.C_1]
    ring
  have hQf0 : Polynomial.X ∣ (toBivarG (pderiv 0 (QPoly thetaUniv))).eval 0 := by
    rw [eval_toBivarG_eq, ← pderiv_map, map_QPoly, pderiv_zero_QPoly]
    simp only [map_add, map_neg, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero]
    rw [hxi1, hp0]
    refine ⟨-Polynomial.C (1 + 2 * thetaUniv.alpha) *
      (2 * Polynomial.C (thetaUniv.zeta2 ^ 2) *
        MvPolynomial.eval ![Polynomial.X, 0] (xi2Poly (thetaUniv.map Polynomial.C)) *
        MvPolynomial.eval ![Polynomial.X, 0] (xi3Poly (thetaUniv.map Polynomial.C)) +
      Polynomial.C (thetaUniv.zeta2 ^ 2) * Polynomial.X *
        MvPolynomial.eval ![Polynomial.X, 0] (xi2Poly (thetaUniv.map Polynomial.C)) *
        MvPolynomial.eval ![Polynomial.X, 0]
          (pderiv 0 (xi3Poly (thetaUniv.map Polynomial.C)))), ?_⟩
    simp only [ChargeParams.map_alpha, Polynomial.C_add, Polynomial.C_mul, Polynomial.C_1,
      Polynomial.C_ofNat]
    ring
  have hQg0 : Polynomial.X ∣ (toBivarG (pderiv 1 (QPoly thetaUniv))).eval 0 := by
    rw [eval_toBivarG_eq, ← pderiv_map, map_QPoly, pderiv_one_QPoly]
    simp only [map_add, map_neg, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hp1 : MvPolynomial.eval ![Polynomial.X, (0 : UnivRing[X])]
        (pderiv 1 (xi1Poly (thetaUniv.map Polynomial.C))) =
        2 * Polynomial.C (thetaUniv.a * thetaUniv.zeta2) * Polynomial.X := by
      simp only [pderiv_one_xi1Poly, ChargeParams.map_a, ChargeParams.map_b, ChargeParams.map_zeta2,
        MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_ofNat, MvPolynomial.eval_C,
        MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Polynomial.C_mul]
      ring
    rw [hxi1, hp1]
    refine ⟨-Polynomial.C (1 + 2 * thetaUniv.alpha) *
      (2 * Polynomial.C (thetaUniv.a * thetaUniv.zeta2) *
        MvPolynomial.eval ![Polynomial.X, 0] (xi2Poly (thetaUniv.map Polynomial.C)) *
        MvPolynomial.eval ![Polynomial.X, 0] (xi3Poly (thetaUniv.map Polynomial.C)) +
      Polynomial.C (thetaUniv.zeta2 ^ 2) * Polynomial.X *
        MvPolynomial.eval ![Polynomial.X, 0]
          (pderiv 1 (xi2Poly (thetaUniv.map Polynomial.C))) *
        MvPolynomial.eval ![Polynomial.X, 0] (xi3Poly (thetaUniv.map Polynomial.C))) +
      Polynomial.C ((thetaUniv.alpha + 1) ^ 2) *
        (MvPolynomial.eval ![Polynomial.X, 0] (Q1Poly (thetaUniv.map Polynomial.C)) +
          0 * MvPolynomial.eval ![Polynomial.X, 0]
            (pderiv 1 (Q1Poly (thetaUniv.map Polynomial.C)))), ?_⟩
    simp only [ChargeParams.map_alpha, Polynomial.C_pow, Polynomial.C_add, Polynomial.C_mul,
      Polynomial.C_1, Polynomial.C_ofNat]
    ring
  have hdQ := (natDegree_toBivarG_le (QPoly thetaUniv)).trans (degreeOf_one_QPoly_le thetaUniv)
  have hdQf : (toBivarG (pderiv 0 (QPoly thetaUniv))).natDegree ≤ 4 :=
    (natDegree_toBivarG_le _).trans ((degreeOf_pderiv_le 0 1 (QPoly thetaUniv)).trans
      (by simpa using degreeOf_one_QPoly_le thetaUniv))
  have hdQg : (toBivarG (pderiv 1 (QPoly thetaUniv))).natDegree ≤ 3 :=
    (natDegree_toBivarG_le _).trans ((degreeOf_pderiv_le 1 1 (QPoly thetaUniv)).trans
      (by simpa using Nat.sub_le_sub_right (degreeOf_one_QPoly_le thetaUniv) 1))
  rw [r2Univ_def, r4Univ_def]
  exact ⟨dvd_resultant_of_dvd_eval hdQ hdQg hQ0 hQg0,
    dvd_resultant_of_dvd_eval hdQf hdQg hQf0 hQg0⟩

private theorem xi3Univ_dvd_r2Univ_and_r4Univ :
    xi3Univ ∣ r2Univ ∧ xi3Univ ∣ r4Univ := by
  let θp := thetaUniv.map Polynomial.C
  let g₀ : UnivRing[X] :=
    -(Polynomial.C thetaUniv.zeta2 * Polynomial.X + Polynomial.C thetaUniv.zeta1)
  have hxi3 : MvPolynomial.eval ![Polynomial.X, g₀] (xi3Poly θp) = xi3Univ := by
    rw [xi3Univ_eq, denomPolyInt_def]
    simp only [θp, xi3Poly_def, thetaUniv_def, ChargeParams.map_a, ChargeParams.map_b,
      ChargeParams.map_zeta1, ChargeParams.map_zeta2, MvPolynomial.eval_add, MvPolynomial.eval_pow,
      MvPolynomial.eval_mul, map_sub, map_one, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Matrix.cons_val_zero, Polynomial.C_add,
      Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_ofNat]
    ring
  have hxi1 : MvPolynomial.eval ![Polynomial.X, g₀] (xi1Poly θp) = xi3Univ := by
    rw [← hxi3]
    simp only [θp, g₀, xi1Poly_def, xi3Poly_def, thetaUniv_def, ChargeParams.map_a,
      ChargeParams.map_b, ChargeParams.map_zeta1, ChargeParams.map_zeta2, MvPolynomial.eval_add,
      MvPolynomial.eval_pow, MvPolynomial.eval_mul, map_sub, map_one, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hxi2 : MvPolynomial.eval ![Polynomial.X, g₀] (xi2Poly θp) = xi3Univ := by
    rw [← hxi3]
    simp only [θp, g₀, xi2Poly_def, xi3Poly_def, thetaUniv_def, ChargeParams.map_a,
      ChargeParams.map_b, ChargeParams.map_zeta1, ChargeParams.map_zeta2, MvPolynomial.eval_add,
      MvPolynomial.eval_pow, MvPolynomial.eval_mul, map_sub, map_one, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hQ1 : MvPolynomial.eval ![Polynomial.X, g₀] (Q1Poly θp) = 0 := by
    simp only [θp, g₀, Q1Poly_def, thetaUniv_def, ChargeParams.map_a, ChargeParams.map_b,
      ChargeParams.map_zeta1, ChargeParams.map_zeta2, MvPolynomial.eval_add, MvPolynomial.eval_pow,
      MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hQ1f : MvPolynomial.eval ![Polynomial.X, g₀] (pderiv 0 (Q1Poly θp)) =
      -4 * Polynomial.C (thetaUniv.b ^ 2 * thetaUniv.zeta1 * thetaUniv.zeta2 ^ 2) * xi3Univ := by
    rw [← hxi3]
    simp only [θp, g₀, pderiv_zero_Q1Poly, xi3Poly_def, thetaUniv_def, ChargeParams.map_a,
      ChargeParams.map_b, ChargeParams.map_zeta1, ChargeParams.map_zeta2, MvPolynomial.eval_add,
      MvPolynomial.eval_pow, MvPolynomial.eval_mul, map_sub, map_one,
      MvPolynomial.eval_ofNat, MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Polynomial.C_mul, Polynomial.C_pow]
    ring
  have hQ1g : MvPolynomial.eval ![Polynomial.X, g₀] (pderiv 1 (Q1Poly θp)) =
      -4 * Polynomial.C (thetaUniv.b ^ 2 * thetaUniv.zeta1 * thetaUniv.zeta2) * xi3Univ := by
    rw [← hxi3]
    simp only [θp, g₀, pderiv_one_Q1Poly, xi3Poly_def, thetaUniv_def, ChargeParams.map_a,
      ChargeParams.map_b, ChargeParams.map_zeta1, ChargeParams.map_zeta2, MvPolynomial.eval_add,
      MvPolynomial.eval_pow, MvPolynomial.eval_mul, map_sub, map_one,
      MvPolynomial.eval_ofNat, MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Polynomial.C_mul, Polynomial.C_pow]
    ring
  have hQ : xi3Univ ∣ (toBivarG (QPoly thetaUniv)).eval g₀ := by
    rw [eval_toBivarG_eq, map_QPoly]
    have hGNS := congr_arg (MvPolynomial.eval ![Polynomial.X, g₀]) (GNS_identity θp)
    simp only [MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hGNS
    rw [hxi1, hxi2, hxi3, hQ1, mul_zero] at hGNS
    have hGNS' : MvPolynomial.eval ![Polynomial.X, g₀] (QPoly θp) +
        Polynomial.C (1 + 2 * thetaUniv.alpha) * xi3Univ * xi3Univ * xi3Univ = 0 := by
      simpa [θp, Polynomial.C_add, Polynomial.C_1, Polynomial.C_mul, Polynomial.C_ofNat] using hGNS
    have hQeq : MvPolynomial.eval ![Polynomial.X, g₀] (QPoly θp) =
        -Polynomial.C (1 + 2 * thetaUniv.alpha) * xi3Univ ^ 3 := by
      linear_combination hGNS'
    change xi3Univ ∣ MvPolynomial.eval ![Polynomial.X, g₀] (QPoly θp)
    rw [hQeq]
    exact ⟨-Polynomial.C (1 + 2 * thetaUniv.alpha) * xi3Univ ^ 2, by ring⟩
  have hQf : xi3Univ ∣ (toBivarG (pderiv 0 (QPoly thetaUniv))).eval g₀ := by
    rw [eval_toBivarG_eq, ← pderiv_map, map_QPoly, pderiv_zero_QPoly]
    simp only [MvPolynomial.eval_add, map_neg, MvPolynomial.eval_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h12 : -(1 + 2 * θp.alpha) = -Polynomial.C (1 + 2 * thetaUniv.alpha) := by
      simp [θp, Polynomial.C_add, Polynomial.C_mul, Polynomial.C_1, Polynomial.C_ofNat]
    have hal : (θp.alpha + 1) ^ 2 = Polynomial.C ((thetaUniv.alpha + 1) ^ 2) := by
      simp [θp, Polynomial.C_pow, Polynomial.C_add, Polynomial.C_1]
    change xi3Univ ∣ -(1 + 2 * θp.alpha) *
      (MvPolynomial.eval ![Polynomial.X, g₀] (pderiv 0 (xi1Poly θp)) *
        MvPolynomial.eval ![Polynomial.X, g₀] (xi2Poly θp) *
        MvPolynomial.eval ![Polynomial.X, g₀] (xi3Poly θp) +
       MvPolynomial.eval ![Polynomial.X, g₀] (xi1Poly θp) *
        MvPolynomial.eval ![Polynomial.X, g₀] (xi2Poly θp) *
        MvPolynomial.eval ![Polynomial.X, g₀] (pderiv 0 (xi3Poly θp))) +
      (θp.alpha + 1) ^ 2 * g₀ *
        (MvPolynomial.eval ![Polynomial.X, g₀] (Q1Poly θp) +
         Polynomial.X * MvPolynomial.eval ![Polynomial.X, g₀] (pderiv 0 (Q1Poly θp)))
    rw [hxi1, hxi2, hxi3, hQ1, hQ1f, h12, hal]
    refine ⟨-Polynomial.C (1 + 2 * thetaUniv.alpha) *
      (MvPolynomial.eval ![Polynomial.X, g₀] (pderiv 0 (xi1Poly θp)) * xi3Univ +
       xi3Univ * MvPolynomial.eval ![Polynomial.X, g₀] (pderiv 0 (xi3Poly θp))) +
      Polynomial.C ((thetaUniv.alpha + 1) ^ 2) * g₀ *
        (Polynomial.X * (-4 * Polynomial.C (thetaUniv.b ^ 2 * thetaUniv.zeta1 *
          thetaUniv.zeta2 ^ 2))), ?_⟩
    ring
  have hQg : xi3Univ ∣ (toBivarG (pderiv 1 (QPoly thetaUniv))).eval g₀ := by
    rw [eval_toBivarG_eq, ← pderiv_map, map_QPoly, pderiv_one_QPoly]
    simp only [MvPolynomial.eval_add, map_neg, MvPolynomial.eval_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h12 : -(1 + 2 * θp.alpha) = -Polynomial.C (1 + 2 * thetaUniv.alpha) := by
      simp [θp, Polynomial.C_add, Polynomial.C_mul, Polynomial.C_1, Polynomial.C_ofNat]
    have hal : (θp.alpha + 1) ^ 2 = Polynomial.C ((thetaUniv.alpha + 1) ^ 2) := by
      simp [θp, Polynomial.C_pow, Polynomial.C_add, Polynomial.C_1]
    change xi3Univ ∣ -(1 + 2 * θp.alpha) *
      (MvPolynomial.eval ![Polynomial.X, g₀] (pderiv 1 (xi1Poly θp)) *
        MvPolynomial.eval ![Polynomial.X, g₀] (xi2Poly θp) *
        MvPolynomial.eval ![Polynomial.X, g₀] (xi3Poly θp) +
       MvPolynomial.eval ![Polynomial.X, g₀] (xi1Poly θp) *
        MvPolynomial.eval ![Polynomial.X, g₀] (pderiv 1 (xi2Poly θp)) *
        MvPolynomial.eval ![Polynomial.X, g₀] (xi3Poly θp)) +
      (θp.alpha + 1) ^ 2 * Polynomial.X *
        (MvPolynomial.eval ![Polynomial.X, g₀] (Q1Poly θp) +
         g₀ * MvPolynomial.eval ![Polynomial.X, g₀] (pderiv 1 (Q1Poly θp)))
    rw [hxi1, hxi2, hxi3, hQ1, hQ1g, h12, hal]
    refine ⟨-Polynomial.C (1 + 2 * thetaUniv.alpha) *
      (MvPolynomial.eval ![Polynomial.X, g₀] (pderiv 1 (xi1Poly θp)) * xi3Univ +
       xi3Univ * MvPolynomial.eval ![Polynomial.X, g₀] (pderiv 1 (xi2Poly θp))) +
      Polynomial.C ((thetaUniv.alpha + 1) ^ 2) * Polynomial.X *
        (g₀ * (-4 * Polynomial.C (thetaUniv.b ^ 2 * thetaUniv.zeta1 * thetaUniv.zeta2))), ?_⟩
    ring
  have hdQ := (natDegree_toBivarG_le (QPoly thetaUniv)).trans (degreeOf_one_QPoly_le thetaUniv)
  have hdQf : (toBivarG (pderiv 0 (QPoly thetaUniv))).natDegree ≤ 4 :=
    (natDegree_toBivarG_le _).trans ((degreeOf_pderiv_le 0 1 (QPoly thetaUniv)).trans
      (by simpa using degreeOf_one_QPoly_le thetaUniv))
  have hdQg : (toBivarG (pderiv 1 (QPoly thetaUniv))).natDegree ≤ 3 :=
    (natDegree_toBivarG_le _).trans ((degreeOf_pderiv_le 1 1 (QPoly thetaUniv)).trans
      (by simpa using Nat.sub_le_sub_right (degreeOf_one_QPoly_le thetaUniv) 1))
  rw [r2Univ_def, r4Univ_def]
  exact ⟨dvd_resultant_of_dvd_eval hdQ hdQg hQ hQg,
    dvd_resultant_of_dvd_eval hdQf hdQg hQf hQg⟩

/-- Localization of `UnivRing` away from `denomPolyInt`. -/
abbrev LocRing := Localization.Away denomPolyInt

/-- Canonical ring homomorphism `UnivRing →+* LocRing`. -/
@[expose]
noncomputable def locMap : UnivRing →+* LocRing :=
  algebraMap UnivRing LocRing

/-- Defining formula for `locMap`. -/
theorem locMap_def : (locMap : UnivRing →+* LocRing) = algebraMap UnivRing LocRing := rfl

private theorem denomPolyInt_ne_zero : denomPolyInt ≠ 0 := by
  intro h
  have hev := congr_arg (MvPolynomial.eval ![1, 1, 1, 1, 1]) h
  simp [denomPolyInt_def] at hev

private noncomputable def xi3Monic : LocRing[X] :=
  let dInv := IsLocalization.Away.invSelf denomPolyInt
  Polynomial.X ^ 2 +
    Polynomial.C (dInv * locMap (2 * (MvPolynomial.X 0 * (MvPolynomial.X 0 - 1) +
      MvPolynomial.X 1 ^ 2) * MvPolynomial.X 2 * MvPolynomial.X 3)) * Polynomial.X +
    Polynomial.C (dInv * locMap ((MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) *
      MvPolynomial.X 2 ^ 2))

/-- Monic degree-`3` cofactor `f * ξ₃Monic(f)` over `LocRing`. -/
noncomputable def wMonic : LocRing[X] :=
  Polynomial.X * xi3Monic

private theorem xi3Monic_tail_degree_lt :
    (Polynomial.C (IsLocalization.Away.invSelf denomPolyInt *
      locMap (2 * (MvPolynomial.X 0 * (MvPolynomial.X 0 - 1) + MvPolynomial.X 1 ^ 2) *
        MvPolynomial.X 2 * MvPolynomial.X 3)) * Polynomial.X +
    Polynomial.C (IsLocalization.Away.invSelf denomPolyInt *
      locMap ((MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) *
        MvPolynomial.X 2 ^ 2))).degree < 2 := by
  refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
  · refine (Polynomial.degree_mul_le _ _).trans_lt ?_
    calc (Polynomial.C _).degree + (Polynomial.X : LocRing[X]).degree
        ≤ 0 + 1 := add_le_add Polynomial.degree_C_le Polynomial.degree_X_le
      _ < 2 := by decide
  · exact Polynomial.degree_C_le.trans_lt (by decide)

private theorem xi3Monic_monic : xi3Monic.Monic := by
  have : IsDomain LocRing := IsLocalization.isDomain_localization
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero denomPolyInt_ne_zero))
  dsimp [xi3Monic]
  rw [add_assoc]
  refine (Polynomial.monic_X_pow 2).add_of_left ?_
  simpa using xi3Monic_tail_degree_lt

private theorem natDegree_xi3Monic : xi3Monic.natDegree = 2 := by
  have : IsDomain LocRing := IsLocalization.isDomain_localization
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero denomPolyInt_ne_zero))
  dsimp [xi3Monic]
  rw [add_assoc, Polynomial.natDegree_add_eq_left_of_degree_lt]
  · simp
  · simpa using xi3Monic_tail_degree_lt

private theorem wMonic_monic : wMonic.Monic :=
  Polynomial.monic_X.mul xi3Monic_monic

private theorem natDegree_wMonic : wMonic.natDegree = 3 := by
  have : IsDomain LocRing := IsLocalization.isDomain_localization
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero denomPolyInt_ne_zero))
  rw [wMonic, mul_comm, Polynomial.natDegree_mul_X xi3Monic_monic.ne_zero, natDegree_xi3Monic]

private theorem C_denom_mul_xi3Monic :
    Polynomial.C (locMap denomPolyInt) * xi3Monic = xi3Univ.map locMap := by
  have hinv : algebraMap UnivRing LocRing denomPolyInt *
      IsLocalization.Away.invSelf denomPolyInt = 1 :=
    IsLocalization.Away.mul_invSelf denomPolyInt
  have h_assoc1 (d i x : LocRing) :
      Polynomial.C d * (Polynomial.C (i * x) * Polynomial.X) =
        Polynomial.C ((d * i) * x) * Polynomial.X := by
    rw [← mul_assoc, ← Polynomial.C_mul, ← mul_assoc]
  have h_assoc0 (d i x : LocRing) :
      Polynomial.C d * Polynomial.C (i * x) = Polynomial.C ((d * i) * x) := by
    rw [← Polynomial.C_mul, ← mul_assoc]
  rw [xi3Univ_eq]
  simp only [xi3Monic, locMap_def, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X]
  rw [mul_add, mul_add, h_assoc1, h_assoc0, hinv, one_mul, one_mul]

/-- Clearing the denominator of `wMonic` recovers `X * xi3Univ.map locMap`. -/
theorem C_denom_mul_wMonic :
    Polynomial.C (locMap denomPolyInt) * wMonic = Polynomial.X * xi3Univ.map locMap := by
  rw [wMonic, ← mul_assoc, mul_comm (Polynomial.C (locMap denomPolyInt)) Polynomial.X,
    mul_assoc, C_denom_mul_xi3Monic]

private theorem wMonic_dvd_of_X_and_xi3Univ {P : UnivRing[X]}
    (hX : Polynomial.X ∣ P) (hxi3 : xi3Univ ∣ P) :
    wMonic ∣ P.map locMap := by
  have hX' : Polynomial.X ∣ P.map locMap := by
    simpa using Polynomial.map_dvd locMap hX
  have hxi3' : xi3Monic ∣ P.map locMap := by
    have hd := Polynomial.map_dvd locMap hxi3
    rw [← C_denom_mul_xi3Monic] at hd
    exact dvd_of_mul_left_dvd hd
  obtain ⟨h, hh⟩ := hX'
  have : IsDomain LocRing := IsLocalization.isDomain_localization
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero denomPolyInt_ne_zero))
  let r := h %ₘ xi3Monic
  have hxi3_ne1 : xi3Monic ≠ 1 := fun h1 ↦ by
    have := congr_arg Polynomial.natDegree h1
    rw [natDegree_xi3Monic, Polynomial.natDegree_one] at this
    omega
  have hr_deg : r.natDegree < 2 :=
    (Polynomial.natDegree_modByMonic_lt h xi3Monic_monic hxi3_ne1).trans_eq natDegree_xi3Monic
  have hr_expand : r = Polynomial.C (r.coeff 1) * Polynomial.X + Polynomial.C (r.coeff 0) :=
    Polynomial.eq_X_add_C_of_natDegree_le_one (by omega)
  let c₁ := xi3Monic.coeff 1
  let c₀ := xi3Monic.coeff 0
  have hxi3_expand : xi3Monic = Polynomial.X ^ 2 + Polynomial.C c₁ * Polynomial.X +
      Polynomial.C c₀ := by
    dsimp [c₁, c₀, xi3Monic]
    simp only [Polynomial.coeff_X_pow, Polynomial.coeff_mul_X, Polynomial.coeff_mul_X_zero,
      Polynomial.coeff_C_zero, Polynomial.coeff_C_succ]
    simp only [OfNat.one_ne_ofNat, OfNat.zero_ne_ofNat, ↓reduceIte, zero_add, add_zero]
  have hdvd_rem : xi3Monic ∣
      Polynomial.C (r.coeff 0 - r.coeff 1 * c₁) * Polynomial.X -
        Polynomial.C (r.coeff 1 * c₀) := by
    have hdiv : h = r + xi3Monic * (h /ₘ xi3Monic) :=
      (Polynomial.modByMonic_add_div h xi3Monic).symm
    have hidentity : Polynomial.C (r.coeff 0 - r.coeff 1 * c₁) * Polynomial.X -
        Polynomial.C (r.coeff 1 * c₀) =
        P.map locMap - xi3Monic * (Polynomial.X * (h /ₘ xi3Monic) +
          Polynomial.C (r.coeff 1)) := by
      have h1 : P.map locMap = Polynomial.X * r +
          xi3Monic * (Polynomial.X * (h /ₘ xi3Monic)) := by
        rw [hh]; conv_lhs => rw [hdiv]; rw [mul_add, mul_left_comm Polynomial.X xi3Monic]
      rw [h1]
      calc Polynomial.C (r.coeff 0 - r.coeff 1 * c₁) * Polynomial.X -
            Polynomial.C (r.coeff 1 * c₀)
          = Polynomial.X * (Polynomial.C (r.coeff 1) * Polynomial.X + Polynomial.C (r.coeff 0)) -
              (Polynomial.X ^ 2 + Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀) *
                Polynomial.C (r.coeff 1) := by
            simp only [Polynomial.C_sub, Polynomial.C_mul]; ring
        _ = Polynomial.X * r - xi3Monic * Polynomial.C (r.coeff 1) := by
            rw [← hr_expand, ← hxi3_expand]
        _ = _ := by ring
    rw [hidentity]
    exact dvd_sub hxi3' (dvd_mul_right _ _)
  have hrem_zero : Polynomial.C (r.coeff 0 - r.coeff 1 * c₁) * Polynomial.X -
      Polynomial.C (r.coeff 1 * c₀) = 0 := by
    by_contra hne
    have hdeg1 : (Polynomial.C (r.coeff 0 - r.coeff 1 * c₁) * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_mul_le).trans (by
        rw [Polynomial.natDegree_C, Polynomial.natDegree_X, zero_add])
    have hdeg_lt : (Polynomial.C (r.coeff 0 - r.coeff 1 * c₁) * Polynomial.X -
        Polynomial.C (r.coeff 1 * c₀)).natDegree < xi3Monic.natDegree := by
      rw [natDegree_xi3Monic]
      exact (Polynomial.natDegree_sub_le _ _).trans_lt
        (max_lt (hdeg1.trans_lt (by decide)) (by rw [Polynomial.natDegree_C]; decide))
    exact absurd (Polynomial.natDegree_le_of_dvd hdvd_rem hne) (not_le_of_gt hdeg_lt)
  have hc0_eq : c₀ = IsLocalization.Away.invSelf denomPolyInt *
      locMap ((MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) * MvPolynomial.X 2 ^ 2) := by
    dsimp [c₀, xi3Monic]
    simp only [Polynomial.coeff_X_pow, OfNat.zero_ne_ofNat, ↓reduceIte,
      Polynomial.coeff_mul_X_zero, Polynomial.coeff_C_zero, zero_add]
  have hc0_ne : c₀ ≠ 0 := by
    rw [hc0_eq]
    refine mul_ne_zero ?_ ?_
    · intro hinv0
      have h1 : algebraMap UnivRing LocRing denomPolyInt *
          IsLocalization.Away.invSelf denomPolyInt = 1 :=
        IsLocalization.Away.mul_invSelf denomPolyInt
      rw [hinv0, mul_zero] at h1
      exact zero_ne_one h1
    · intro hmap0
      have hmap0' : algebraMap UnivRing LocRing
          ((MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) * MvPolynomial.X 2 ^ 2) =
          algebraMap UnivRing LocRing 0 := by
        simpa [locMap_def] using hmap0
      rw [IsLocalization.eq_iff_exists (Submonoid.powers denomPolyInt) LocRing] at hmap0'
      obtain ⟨⟨_, n, rfl⟩, hn⟩ := hmap0'
      have hev := congr_arg (MvPolynomial.eval ![1, 1, 1, 1, 1]) hn
      simp [denomPolyInt_def] at hev
  have hr1 : r.coeff 1 = 0 := by
    have h0 := congr_arg (fun p : LocRing[X] ↦ p.coeff 0) hrem_zero
    simp only [Polynomial.coeff_sub, Polynomial.coeff_mul_X_zero, Polynomial.coeff_C_zero,
      Polynomial.coeff_zero, zero_sub, neg_eq_zero, mul_eq_zero] at h0
    exact h0.resolve_right hc0_ne
  have hr0 : r.coeff 0 = 0 := by
    have h1 := congr_arg (fun p : LocRing[X] ↦ p.coeff 1) hrem_zero
    simp only [Polynomial.coeff_sub, Polynomial.coeff_mul_X, Polynomial.coeff_C_succ,
      Polynomial.coeff_C_zero, Polynomial.coeff_zero, hr1, zero_mul, sub_zero] at h1
    exact h1
  have hr_eq : r = 0 := by
    rw [hr_expand, hr1, hr0]
    simp
  have hdvd_h : xi3Monic ∣ h := (Polynomial.modByMonic_eq_zero_iff_dvd xi3Monic_monic).mp hr_eq
  rw [hh, wMonic]
  exact mul_dvd_mul_left Polynomial.X hdvd_h

/-- Reduced resultant quotient `r2Univ / wMonic` over `LocRing`. -/
noncomputable def q2Loc : LocRing[X] :=
  (r2Univ.map locMap) /ₘ wMonic

/-- Reduced resultant quotient `r4Univ / wMonic` over `LocRing`. -/
noncomputable def q4Loc : LocRing[X] :=
  (r4Univ.map locMap) /ₘ wMonic

/-- Factorization `wMonic * q2Loc = r2Univ.map locMap`. -/
theorem wMonic_mul_q2Loc : wMonic * q2Loc = r2Univ.map locMap := by
  have hdvd := wMonic_dvd_of_X_and_xi3Univ X_dvd_r2Univ_and_r4Univ.1 xi3Univ_dvd_r2Univ_and_r4Univ.1
  have hmod := (Polynomial.modByMonic_eq_zero_iff_dvd wMonic_monic).mpr hdvd
  have hdiv := Polynomial.modByMonic_add_div (r2Univ.map locMap) wMonic
  rw [hmod, zero_add] at hdiv
  exact hdiv

/-- Factorization `wMonic * q4Loc = r4Univ.map locMap`. -/
theorem wMonic_mul_q4Loc : wMonic * q4Loc = r4Univ.map locMap := by
  have hdvd := wMonic_dvd_of_X_and_xi3Univ X_dvd_r2Univ_and_r4Univ.2 xi3Univ_dvd_r2Univ_and_r4Univ.2
  have hmod := (Polynomial.modByMonic_eq_zero_iff_dvd wMonic_monic).mpr hdvd
  have hdiv := Polynomial.modByMonic_add_div (r4Univ.map locMap) wMonic
  rw [hmod, zero_add] at hdiv
  exact hdiv

/-- Degree bound `q2Loc.natDegree ≤ 21`. -/
theorem natDegree_q2Loc_le : q2Loc.natDegree ≤ 21 := by
  have : IsDomain LocRing := IsLocalization.isDomain_localization
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero denomPolyInt_ne_zero))
  rcases eq_or_ne q2Loc 0 with h0 | hne
  · simp [h0]
  · have hmul := wMonic_monic.natDegree_mul' hne
    rw [natDegree_wMonic, wMonic_mul_q2Loc] at hmul
    have hle := (Polynomial.natDegree_map_le (p := r2Univ) (f := locMap)).trans natDegree_r2Univ_le
    omega

/-- Degree bound `q4Loc.natDegree ≤ 18`. -/
theorem natDegree_q4Loc_le : q4Loc.natDegree ≤ 18 := by
  have : IsDomain LocRing := IsLocalization.isDomain_localization
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero denomPolyInt_ne_zero))
  rcases eq_or_ne q4Loc 0 with h0 | hne
  · simp [h0]
  · have hmul := wMonic_monic.natDegree_mul' hne
    rw [natDegree_wMonic, wMonic_mul_q4Loc] at hmul
    have hle := (Polynomial.natDegree_map_le (p := r4Univ) (f := locMap)).trans natDegree_r4Univ_le
    omega

/-- Localized Sylvester resultant of `q2Loc` and `q4Loc`. -/
@[expose]
noncomputable def resFLoc : LocRing :=
  Polynomial.resultant q2Loc q4Loc 21 18

/-- Defining formula for `resFLoc`. -/
theorem resFLoc_def : resFLoc = Polynomial.resultant q2Loc q4Loc 21 18 := rfl

/-- Cleared integer numerator of `resFLoc`. -/
@[expose]
noncomputable def resFPolyInt : UnivRing :=
  (IsLocalization.Away.sec denomPolyInt resFLoc).1

private noncomputable def resFExp : ℕ :=
  (IsLocalization.Away.sec denomPolyInt resFLoc).2

/-- Denominator-clearing relation `resFLoc * locMap (denomPolyInt ^ k) = locMap resFPolyInt`. -/
theorem resFLoc_mul_denom_pow :
    ∃ k : ℕ, resFLoc * locMap (denomPolyInt ^ k) = locMap resFPolyInt := by
  refine ⟨resFExp, ?_⟩
  rw [locMap_def]
  exact IsLocalization.Away.sec_spec denomPolyInt resFLoc

/-- Integer polynomial cutting out the non-generic parameter locus in `ℂ⁵`. -/
@[expose]
noncomputable def witnessPolyInt : MvPolynomial (Fin 5) ℤ :=
  nondegPolyInt * resG1Int * resF1Int * resFPolyInt

/-- Defining formula for `witnessPolyInt`. -/
theorem witnessPolyInt_def :
    witnessPolyInt = nondegPolyInt * resG1Int * resF1Int * resFPolyInt := rfl

/-- Complex polynomial cutting out the non-generic parameter locus in `ℂ⁵`. -/
@[expose]
noncomputable def witnessPoly : MvPolynomial (Fin 5) ℂ :=
  witnessPolyInt.map (Int.castRingHom ℂ)

/-- Defining formula for `witnessPoly`. -/
theorem witnessPoly_def :
    witnessPoly = witnessPolyInt.map (Int.castRingHom ℂ) := rfl

/-- Zariski-open locus of generic complex parameters where `witnessPoly` does not vanish. -/
@[expose]
def genericParams : Set (ChargeParams ℂ) :=
  {θ | MvPolynomial.eval θ.toVec witnessPoly ≠ 0}

/-- Defining formula for `genericParams`. -/
theorem genericParams_def :
    genericParams = {θ | MvPolynomial.eval θ.toVec witnessPoly ≠ 0} := rfl

/-- Membership characterization for `genericParams`. -/
@[simp, grind =]
theorem mem_genericParams_iff (θ : ChargeParams ℂ) :
    θ ∈ genericParams ↔ MvPolynomial.eval θ.toVec witnessPoly ≠ 0 := Iff.rfl

end Papers.arxiv_2607_28785

end
