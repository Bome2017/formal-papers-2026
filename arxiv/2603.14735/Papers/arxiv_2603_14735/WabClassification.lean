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

public import Papers.arxiv_2603_14735.WabSolutions
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Isomorphism Classification of Noncommutative TPCA Structures on `W(a, b)`

This module classifies all nontrivial compatible noncommutative transposed Poisson conformal
algebra structures over the rank-`2` Lie conformal algebra `W(a, b)` up to `ConformalPairEquiv`
isomorphism, and provides explicit specializations and non-commutativity witnesses over `ℂ`.

## Main declarations

- `ConformalPairEquiv.isAssociative_iff`, `ConformalPairEquiv.isCommutative_iff`,
  `ConformalPairEquiv.isLieConformal_iff`, `ConformalPairEquiv.isTransposedConformalLeibniz_iff`,
  `ConformalPairEquiv.isCompatibleNoncommTPCA_iff`, `ConformalPairEquiv.isCompatibleTPCA_iff`,
  `ConformalPairEquiv.ne_zero_iff`: invariance of conformal properties and non-triviality.
- `wabNormalForm1`–`wabNormalForm5`: the five canonical normal forms on `R[X] × R[X]`.
- `wabShearLinearEquiv`, `wabShearConformalEquiv`, `wabScaleLinearEquiv`,
  `wabScaleConformalEquiv`: `R[∂]`-linear shear and scaling automorphisms of `W(2, b)` and
  `W(a, b)`.
- `wabPairEquiv22`, `wabPairEquiv23_b_ne_zero`, `wabPairEquiv23_b_zero`, `wabPairEquiv24`:
  explicit `ConformalPairEquiv` reductions to the five canonical normal forms.
- `isCompatibleNoncommTPCA_wabBracket_ne_zero_classification`,
  `isCompatibleNoncommTPCA_wabNormalForm1`–`isCompatibleNoncommTPCA_wabNormalForm5`:
  up-to-isomorphism classification and converse soundness over characteristic-zero fields `K`.
- `isCompatibleNoncommTPCA_wabBracket_complex_iff`,
  `wab_nontrivial_noncommTPCA_complex_classification`, `wabNormalForm2_not_isCommutative_complex`,
  `wabNormalForm5_not_isCommutative_complex`: `ℂ`-specializations and non-commutativity witnesses.

## Source correspondence

* `TpCa.tex` (`arXiv:2603.14735v1`, Section 5, lines 1393–1444):
  - Basis-change reductions for Cases `(2.1)`–`(2.4)` (lines 1393–1430):
    `wabShearLinearEquiv`, `wabShearConformalEquiv`, `wabScaleLinearEquiv`,
    `wabScaleConformalEquiv`, `wabPairEquiv22`, `wabPairEquiv23_b_ne_zero`,
    `wabPairEquiv23_b_zero`, `wabPairEquiv24`.
  - Theorem 5.6 (lines 1432–1443): `wabNormalForm1`–`wabNormalForm5`,
    `isCompatibleNoncommTPCA_wabBracket_ne_zero_classification`,
    `isCompatibleNoncommTPCA_wabNormalForm1`–`isCompatibleNoncommTPCA_wabNormalForm5`, and
    `wabNormalForm1_ne_zero`–`wabNormalForm5_ne_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_14735

open Polynomial ConformalAlgebra

/-! ### 1. Isomorphism Transport for `ConformalPairEquiv` -/

section Transport

variable {R A B C : Type*} [CommRing R] [AddCommGroup A] [Module R[X] A]
  [AddCommGroup B] [Module R[X] B] [AddCommGroup C] [Module R[X] C]

private lemma polyModule_map_comp (f : A →ₗ[R[X]] B) (g : B →ₗ[R[X]] C)
    (q : PolynomialModule R[X] A) : PolynomialModule.map R[X] g (PolynomialModule.map R[X] f q) =
      PolynomialModule.map R[X] (g.comp f) q :=
  PolynomialModule.induction_linear q (by simp)
    (fun _ _ hx hy ↦ by rw [map_add, map_add, map_add, hx, hy]) fun _ _ ↦ by simp

private lemma polyModule_map_id (q : PolynomialModule R[X] A) :
    PolynomialModule.map R[X] (LinearMap.id : A →ₗ[R[X]] A) q = q :=
  PolynomialModule.induction_linear q (by simp) (fun _ _ hx hy ↦ by rw [map_add, hx, hy])
    fun _ _ ↦ by simp

private lemma polyModule_map_comp_poly (f : A →ₗ[R[X]] B) (p : R[X][X])
    (q : PolynomialModule R[X] A) : PolynomialModule.map R[X] f (PolynomialModule.comp p q) =
      PolynomialModule.comp p (PolynomialModule.map R[X] f q) :=
  PolynomialModule.induction_linear q (by simp)
    (fun _ _ hx hy ↦ by rw [map_add, map_add, map_add, map_add, hx, hy]) fun _ _ ↦ by
      rw [PolynomialModule.comp_single, PolynomialModule.map_smul, Algebra.algebraMap_self,
        Polynomial.map_id, PolynomialModule.map_single, PolynomialModule.map_single,
        PolynomialModule.comp_single]

variable [Module R A] [IsScalarTower R R[X] A] [Module R B] [IsScalarTower R R[X] B]

private lemma conformalEquiv_isAssociative {c₁ : ConformalProd R A} {c₂ : ConformalProd R B}
    (e : ConformalEquiv c₁ c₂) (h : c₁.IsAssociative) : c₂.IsAssociative :=
  ConformalProd.isAssociative_iff.mpr fun x y z ↦ by
    simpa only [e.mapLinear_evalAt, ConformalSpace.mapLinear_ofVal, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply] using
      congr_arg (ConformalSpace.mapLinear (σ := Fin 2) e.toLinearEquiv.toLinearMap)
        (ConformalProd.isAssociative_iff.mp h
          (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y) (e.toLinearEquiv.symm z))

private lemma conformalEquiv_isCommutative {c₁ : ConformalProd R A} {c₂ : ConformalProd R B}
    (e : ConformalEquiv c₁ c₂) (h : c₁.IsCommutative) : c₂.IsCommutative :=
  ConformalProd.isCommutative_iff.mpr fun x y ↦ by
    have hxy := congr_arg (PolynomialModule.map R[X] e.toLinearEquiv.toLinearMap)
      (ConformalProd.isCommutative_iff.mp h (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y))
    rw [e.map_prod', ConformalProd.op_def, polyModule_map_comp_poly, e.map_prod',
      ← ConformalProd.op_def] at hxy
    simpa only [LinearEquiv.apply_symm_apply] using hxy

private lemma conformalEquiv_isLieConformal {br₁ : ConformalProd R A} {br₂ : ConformalProd R B}
    (e : ConformalEquiv br₁ br₂) (h : br₁.IsLieConformal) : br₂.IsLieConformal := by
  rcases ConformalProd.isLieConformal_iff.mp h with ⟨hskew, hjac⟩
  refine ConformalProd.isLieConformal_iff.mpr
    ⟨ConformalProd.isSkewSymmetric_iff.mpr fun x y ↦ ?_,
      ConformalProd.isJacobi_iff.mpr fun x y z ↦ ?_⟩
  · have hxy := congr_arg (PolynomialModule.map R[X] e.toLinearEquiv.toLinearMap)
      (ConformalProd.isSkewSymmetric_iff.mp hskew
        (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y))
    rw [e.map_prod', map_neg, ConformalProd.op_def, polyModule_map_comp_poly, e.map_prod',
      ← ConformalProd.op_def] at hxy
    simpa only [LinearEquiv.apply_symm_apply] using hxy
  · simpa only [map_add, e.mapLinear_evalAt, ConformalSpace.mapLinear_ofVal,
      LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] using
      congr_arg (ConformalSpace.mapLinear (σ := Fin 2) e.toLinearEquiv.toLinearMap)
        (ConformalProd.isJacobi_iff.mp hjac
          (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y) (e.toLinearEquiv.symm z))

private def pairToCircEquiv {circ₁ br₁ : ConformalProd R A} {circ₂ br₂ : ConformalProd R B}
    (e : ConformalPairEquiv circ₁ br₁ circ₂ br₂) : ConformalEquiv circ₁ circ₂ :=
  ⟨e.toLinearEquiv, e.map_circ'⟩
private def pairToBrEquiv {circ₁ br₁ : ConformalProd R A} {circ₂ br₂ : ConformalProd R B}
    (e : ConformalPairEquiv circ₁ br₁ circ₂ br₂) : ConformalEquiv br₁ br₂ :=
  ⟨e.toLinearEquiv, e.map_br'⟩

/-- Associativity of the first conformal product is invariant under `ConformalPairEquiv`. -/
theorem ConformalPairEquiv.isAssociative_iff {circ₁ br₁ : ConformalProd R A}
    {circ₂ br₂ : ConformalProd R B} (e : ConformalPairEquiv circ₁ br₁ circ₂ br₂) :
    circ₁.IsAssociative ↔ circ₂.IsAssociative :=
  ⟨conformalEquiv_isAssociative (pairToCircEquiv e),
    conformalEquiv_isAssociative (pairToCircEquiv e.symm)⟩

/-- Commutativity of the first conformal product is invariant under `ConformalPairEquiv`. -/
theorem ConformalPairEquiv.isCommutative_iff {circ₁ br₁ : ConformalProd R A}
    {circ₂ br₂ : ConformalProd R B} (e : ConformalPairEquiv circ₁ br₁ circ₂ br₂) :
    circ₁.IsCommutative ↔ circ₂.IsCommutative :=
  ⟨conformalEquiv_isCommutative (pairToCircEquiv e),
    conformalEquiv_isCommutative (pairToCircEquiv e.symm)⟩

/-- The Lie conformal property of the bracket is invariant under `ConformalPairEquiv`. -/
theorem ConformalPairEquiv.isLieConformal_iff {circ₁ br₁ : ConformalProd R A}
    {circ₂ br₂ : ConformalProd R B} (e : ConformalPairEquiv circ₁ br₁ circ₂ br₂) :
    br₁.IsLieConformal ↔ br₂.IsLieConformal :=
  ⟨conformalEquiv_isLieConformal (pairToBrEquiv e),
    conformalEquiv_isLieConformal (pairToBrEquiv e.symm)⟩

private lemma conformalPairEquiv_isTransposedConformalLeibniz
    {circ₁ br₁ : ConformalProd R A} {circ₂ br₂ : ConformalProd R B}
    (e : ConformalPairEquiv circ₁ br₁ circ₂ br₂)
    (h : IsTransposedConformalLeibniz circ₁ br₁) : IsTransposedConformalLeibniz circ₂ br₂ :=
  isTransposedConformalLeibniz_iff.mpr fun x y z ↦ by
    have h1 := congr_arg (ConformalSpace.mapLinear (σ := Fin 2) e.toLinearEquiv.toLinearMap)
      (isTransposedConformalLeibniz_iff.mp h
        (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y) (e.toLinearEquiv.symm z))
    have hc := (pairToCircEquiv e).mapLinear_evalAt (σ := Fin 2)
    have hb := (pairToBrEquiv e).mapLinear_evalAt (σ := Fin 2)
    change ∀ P u v, ConformalSpace.mapLinear e.toLinearEquiv.toLinearMap (circ₁.evalAt P u v) =
      circ₂.evalAt P (ConformalSpace.mapLinear e.toLinearEquiv.toLinearMap u)
        (ConformalSpace.mapLinear e.toLinearEquiv.toLinearMap v) at hc
    change ∀ P u v, ConformalSpace.mapLinear e.toLinearEquiv.toLinearMap (br₁.evalAt P u v) =
      br₂.evalAt P (ConformalSpace.mapLinear e.toLinearEquiv.toLinearMap u)
        (ConformalSpace.mapLinear e.toLinearEquiv.toLinearMap v) at hb
    rw [map_nsmul, map_add, hc, hb, hb, hc, hb, hc] at h1
    simpa only [ConformalSpace.mapLinear_ofVal, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply] using h1

/-- The transposed conformal Leibniz rule is invariant under `ConformalPairEquiv`. -/
theorem ConformalPairEquiv.isTransposedConformalLeibniz_iff
    {circ₁ br₁ : ConformalProd R A} {circ₂ br₂ : ConformalProd R B}
    (e : ConformalPairEquiv circ₁ br₁ circ₂ br₂) :
    IsTransposedConformalLeibniz circ₁ br₁ ↔ IsTransposedConformalLeibniz circ₂ br₂ :=
  ⟨conformalPairEquiv_isTransposedConformalLeibniz e,
    conformalPairEquiv_isTransposedConformalLeibniz e.symm⟩

/-- Compatible noncommutative TPCA structure is invariant under `ConformalPairEquiv`. -/
theorem ConformalPairEquiv.isCompatibleNoncommTPCA_iff
    {circ₁ br₁ : ConformalProd R A} {circ₂ br₂ : ConformalProd R B}
    (e : ConformalPairEquiv circ₁ br₁ circ₂ br₂) :
    IsCompatibleNoncommTPCA br₁ circ₁ ↔ IsCompatibleNoncommTPCA br₂ circ₂ := by
  rw [Papers.arxiv_2603_14735.isCompatibleNoncommTPCA_iff,
    Papers.arxiv_2603_14735.isCompatibleNoncommTPCA_iff, isNoncommTPCA_iff, isNoncommTPCA_iff,
    ConformalPairEquiv.isAssociative_iff e, ConformalPairEquiv.isLieConformal_iff e,
    ConformalPairEquiv.isTransposedConformalLeibniz_iff e]

/-- Compatible commutative TPCA structure is invariant under `ConformalPairEquiv`. -/
theorem ConformalPairEquiv.isCompatibleTPCA_iff
    {circ₁ br₁ : ConformalProd R A} {circ₂ br₂ : ConformalProd R B}
    (e : ConformalPairEquiv circ₁ br₁ circ₂ br₂) :
    IsCompatibleTPCA br₁ circ₁ ↔ IsCompatibleTPCA br₂ circ₂ := by
  rw [Papers.arxiv_2603_14735.isCompatibleTPCA_iff,
    Papers.arxiv_2603_14735.isCompatibleTPCA_iff, isTPCA_iff, isTPCA_iff,
    ConformalProd.isCommAssociative_iff, ConformalProd.isCommAssociative_iff,
    ConformalPairEquiv.isCommutative_iff e, ConformalPairEquiv.isAssociative_iff e,
    ConformalPairEquiv.isLieConformal_iff e, ConformalPairEquiv.isTransposedConformalLeibniz_iff e]

omit [IsScalarTower R R[X] A] [IsScalarTower R R[X] B] in
private lemma conformalPairEquiv_eq_zero {circ₁ br₁ : ConformalProd R A}
    {circ₂ br₂ : ConformalProd R B} (e : ConformalPairEquiv circ₁ br₁ circ₂ br₂)
    (h : circ₁ = 0) : circ₂ = 0 := ConformalProd.ext_apply fun x y ↦ by
  simpa [e.map_circ'] using congr_arg (PolynomialModule.map R[X] e.toLinearEquiv.toLinearMap)
    (congr_fun (DFunLike.congr_fun h (e.toLinearEquiv.symm x)) (e.toLinearEquiv.symm y))

omit [IsScalarTower R R[X] A] [IsScalarTower R R[X] B] in
/-- Non-vanishing of the conformal product is invariant under `ConformalPairEquiv`. -/
theorem ConformalPairEquiv.ne_zero_iff {circ₁ br₁ : ConformalProd R A}
    {circ₂ br₂ : ConformalProd R B} (e : ConformalPairEquiv circ₁ br₁ circ₂ br₂) :
    circ₁ ≠ 0 ↔ circ₂ ≠ 0 :=
  not_congr ⟨conformalPairEquiv_eq_zero e, conformalPairEquiv_eq_zero e.symm⟩

end Transport

/-! ### 2. The Five Canonical Normal Forms on `W(2, b)` -/

section NormalForms

variable {R : Type*} [CommRing R]

/-- First canonical normal form: `L ∘_λ L = s(λ) M`, remaining generator products `0`. -/
def wabNormalForm1 (s : R[X]) : ConformalProd R (R[X] × R[X]) := mkRank2 (wabCoeffs21 s)
theorem wabNormalForm1_def (s : R[X]) : wabNormalForm1 s = mkRank2 (wabCoeffs21 s) := by rfl
/-- Second canonical normal form: `L ∘_λ L = c₁ L`, `L ∘_λ M = c₁ M`, others `0`. -/
def wabNormalForm2 (c₁ : R) : ConformalProd R (R[X] × R[X]) := mkRank2 (wabCoeffs22 c₁ 0)
theorem wabNormalForm2_def (c₁ : R) : wabNormalForm2 c₁ = mkRank2 (wabCoeffs22 c₁ 0) := by rfl
/-- Third canonical normal form: `L ∘_λ L = c₁ L`, `L ∘_λ M = M ∘_λ L = c₁ M`, `M ∘_λ M = 0`. -/
def wabNormalForm3 (c₁ : R) : ConformalProd R (R[X] × R[X]) := mkRank2 (wabCoeffs23 c₁ 0)
theorem wabNormalForm3_def (c₁ : R) : wabNormalForm3 c₁ = mkRank2 (wabCoeffs23 c₁ 0) := by rfl
/-- Fourth canonical normal form: `L ∘_λ L = c₁ L + M`, `L ∘_λ M = M ∘_λ L = c₁ M`,
`M ∘_λ M = 0`. -/
def wabNormalForm4 (c₁ : R) : ConformalProd R (R[X] × R[X]) := mkRank2 (wabCoeffs23 c₁ 1)
theorem wabNormalForm4_def (c₁ : R) : wabNormalForm4 c₁ = mkRank2 (wabCoeffs23 c₁ 1) := by rfl
/-- Fifth canonical normal form: `L ∘_λ L = c L`, `L ∘_λ M = c M`, `M ∘_λ L = L`,
`M ∘_λ M = M`. -/
def wabNormalForm5 (c : R) : ConformalProd R (R[X] × R[X]) :=
  mkRank2 (wabCaseA2Coeffs 1 (C c) 0 0)
theorem wabNormalForm5_def (c : R) :
    wabNormalForm5 c = mkRank2 (wabCaseA2Coeffs 1 (C c) 0 0) := by rfl

section GenLemmas
local notation "s₀" => PolynomialModule.single _ 0
@[simp, grind =] theorem wabNormalForm1_genL_genL (s : R[X]) :
    wabNormalForm1 s (genL R) (genL R) = s.map C • s₀ (genM R) := by simp [wabNormalForm1_def]
@[simp, grind =] theorem wabNormalForm1_genL_genM (s : R[X]) :
    wabNormalForm1 s (genL R) (genM R) = 0 := by simp [wabNormalForm1_def]
@[simp, grind =] theorem wabNormalForm1_genM_genL (s : R[X]) :
    wabNormalForm1 s (genM R) (genL R) = 0 := by simp [wabNormalForm1_def]
@[simp, grind =] theorem wabNormalForm1_genM_genM (s : R[X]) :
    wabNormalForm1 s (genM R) (genM R) = 0 := by simp [wabNormalForm1_def]
@[simp, grind =] theorem wabNormalForm2_genL_genL (c₁ : R) :
    wabNormalForm2 c₁ (genL R) (genL R) = C (C c₁) • s₀ (genL R) := by simp [wabNormalForm2_def]
@[simp, grind =] theorem wabNormalForm2_genL_genM (c₁ : R) :
    wabNormalForm2 c₁ (genL R) (genM R) = C (C c₁) • s₀ (genM R) := by simp [wabNormalForm2_def]
@[simp, grind =] theorem wabNormalForm2_genM_genL (c₁ : R) :
    wabNormalForm2 c₁ (genM R) (genL R) = 0 := by simp [wabNormalForm2_def]
@[simp, grind =] theorem wabNormalForm2_genM_genM (c₁ : R) :
    wabNormalForm2 c₁ (genM R) (genM R) = 0 := by simp [wabNormalForm2_def]
@[simp, grind =] theorem wabNormalForm3_genL_genL (c₁ : R) :
    wabNormalForm3 c₁ (genL R) (genL R) = C (C c₁) • s₀ (genL R) := by simp [wabNormalForm3_def]
@[simp, grind =] theorem wabNormalForm3_genL_genM (c₁ : R) :
    wabNormalForm3 c₁ (genL R) (genM R) = C (C c₁) • s₀ (genM R) := by simp [wabNormalForm3_def]
@[simp, grind =] theorem wabNormalForm3_genM_genL (c₁ : R) :
    wabNormalForm3 c₁ (genM R) (genL R) = C (C c₁) • s₀ (genM R) := by simp [wabNormalForm3_def]
@[simp, grind =] theorem wabNormalForm3_genM_genM (c₁ : R) :
    wabNormalForm3 c₁ (genM R) (genM R) = 0 := by simp [wabNormalForm3_def]
@[simp, grind =] theorem wabNormalForm4_genL_genL (c₁ : R) : wabNormalForm4 c₁ (genL R) (genL R) =
    C (C c₁) • s₀ (genL R) + s₀ (genM R) := by simp [wabNormalForm4_def]
@[simp, grind =] theorem wabNormalForm4_genL_genM (c₁ : R) :
    wabNormalForm4 c₁ (genL R) (genM R) = C (C c₁) • s₀ (genM R) := by simp [wabNormalForm4_def]
@[simp, grind =] theorem wabNormalForm4_genM_genL (c₁ : R) :
    wabNormalForm4 c₁ (genM R) (genL R) = C (C c₁) • s₀ (genM R) := by simp [wabNormalForm4_def]
@[simp, grind =] theorem wabNormalForm4_genM_genM (c₁ : R) :
    wabNormalForm4 c₁ (genM R) (genM R) = 0 := by simp [wabNormalForm4_def]
@[simp, grind =] theorem wabNormalForm5_genL_genL (c : R) :
    wabNormalForm5 c (genL R) (genL R) = C (C c) • s₀ (genL R) := by simp [wabNormalForm5_def]
@[simp, grind =] theorem wabNormalForm5_genL_genM (c : R) :
    wabNormalForm5 c (genL R) (genM R) = C (C c) • s₀ (genM R) := by simp [wabNormalForm5_def]
@[simp, grind =] theorem wabNormalForm5_genM_genL (c : R) :
    wabNormalForm5 c (genM R) (genL R) = s₀ (genL R) := by simp [wabNormalForm5_def]
@[simp, grind =] theorem wabNormalForm5_genM_genM (c : R) :
    wabNormalForm5 c (genM R) (genM R) = s₀ (genM R) := by simp [wabNormalForm5_def]
end GenLemmas
end NormalForms

/-! ### 3. Basis-Change Automorphisms and Explicit Normal-Form Reductions -/

section BasisChanges
section Automorphisms
variable {R : Type*} [CommRing R]

/-- `R[∂]`-linear shear automorphism `(P, Q) ↦ (P, Q + α (∂ - b) P)` on `R[X] × R[X]`, sending
`L ↦ L + α (∂ - b) M` and `M ↦ M`. -/
def wabShearLinearEquiv (b α : R) : (R[X] × R[X]) ≃ₗ[R[X]] (R[X] × R[X]) where
  toFun x := (x.1, x.2 + C α * (X - C b) * x.1)
  map_add' _ _ := Prod.ext rfl (by simp only [Prod.fst_add, Prod.snd_add]; ring)
  map_smul' _ _ := Prod.ext rfl
    (by simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul]; ring)
  invFun x := (x.1, x.2 - C α * (X - C b) * x.1)
  left_inv _ := Prod.ext rfl (by dsimp; ring); right_inv _ := Prod.ext rfl (by dsimp; ring)

@[simp, grind =] theorem wabShearLinearEquiv_genL (b α : R) :
    wabShearLinearEquiv b α (genL R) = genL R + (C α * (X - C b)) • genM R := by
  apply Prod.ext <;> simp [wabShearLinearEquiv, genL_def, genM_def]
@[simp, grind =] theorem wabShearLinearEquiv_genM (b α : R) :
    wabShearLinearEquiv b α (genM R) = genM R := by
  apply Prod.ext <;> simp [wabShearLinearEquiv, genM_def]

/-- `R[∂]`-linear scaling automorphism `(P, Q) ↦ (P, u Q)` on `R[X] × R[X]`, sending `L ↦ L` and
`M ↦ u M`. -/
def wabScaleLinearEquiv (u : Rˣ) : (R[X] × R[X]) ≃ₗ[R[X]] (R[X] × R[X]) where
  toFun x := (x.1, C (u : R) * x.2)
  map_add' _ _ := Prod.ext rfl (by simp only [Prod.snd_add]; ring)
  map_smul' _ _ := Prod.ext rfl (by simp only [Prod.smul_snd, RingHom.id_apply, smul_eq_mul]; ring)
  invFun x := (x.1, C ((u⁻¹ : Rˣ) : R) * x.2)
  left_inv _ := Prod.ext rfl (by
    dsimp; rw [← mul_assoc, ← Polynomial.C_mul, Units.inv_mul, map_one, one_mul])
  right_inv _ := Prod.ext rfl (by
    dsimp; rw [← mul_assoc, ← Polynomial.C_mul, Units.mul_inv, map_one, one_mul])

@[simp, grind =] theorem wabScaleLinearEquiv_genL (u : Rˣ) :
    wabScaleLinearEquiv u (genL R) = genL R := by
  apply Prod.ext <;> simp [wabScaleLinearEquiv, genL_def]
@[simp, grind =] theorem wabScaleLinearEquiv_genM (u : Rˣ) :
    wabScaleLinearEquiv u (genM R) = (C (u : R)) • genM R := by
  apply Prod.ext <;> simp [wabScaleLinearEquiv, genM_def]

private def conformalEquivTrans {A B C : Type*}
    [AddCommGroup A] [Module R A] [Module R[X] A] [AddCommGroup B] [Module R B] [Module R[X] B]
    [AddCommGroup C] [Module R C] [Module R[X] C]
    {c₁ : ConformalProd R A} {c₂ : ConformalProd R B} {c₃ : ConformalProd R C}
    (e₁ : ConformalEquiv c₁ c₂) (e₂ : ConformalEquiv c₂ c₃) : ConformalEquiv c₁ c₃ where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_prod' a b := by
    have h := congr_arg (PolynomialModule.map R[X] e₂.toLinearEquiv.toLinearMap) (e₁.map_prod' a b)
    rw [polyModule_map_comp] at h; exact h.trans (e₂.map_prod' _ _)

private lemma conformalProd_map_equiv_of_span {A B : Type*}
    [AddCommGroup A] [Module R A] [Module R[X] A] [IsScalarTower R R[X] A]
    [AddCommGroup B] [Module R B] [Module R[X] B] [IsScalarTower R R[X] B]
    (e : A ≃ₗ[R[X]] B) (c₁ : ConformalProd R A) (c₂ : ConformalProd R B)
    {S : Set A} (hS : Submodule.span R[X] S = ⊤)
    (h : ∀ x ∈ S, ∀ y ∈ S, PolynomialModule.map R[X] e.toLinearMap (c₁ x y) = c₂ (e x) (e y)) :
    ∀ x y : A, PolynomialModule.map R[X] e.toLinearMap (c₁ x y) = c₂ (e x) (e y) := by
  let c₁' : ConformalProd R A :=
    { toLinearMap := LinearMap.mk₂ R
        (fun x y ↦ PolynomialModule.map R[X] e.symm.toLinearMap (c₂ (e x) (e y)))
        (fun _ _ _ ↦ by simp [map_add])
        (fun r x y ↦ by rw [← IsScalarTower.algebraMap_smul R[X] r x, LinearEquiv.map_smul,
          IsScalarTower.algebraMap_smul, c₂.map_smul_left, LinearMap.map_smul_of_tower])
        (fun _ _ _ ↦ by simp [map_add])
        (fun r x y ↦ by rw [← IsScalarTower.algebraMap_smul R[X] r y, LinearEquiv.map_smul,
          IsScalarTower.algebraMap_smul, c₂.map_smul_right, LinearMap.map_smul_of_tower])
      map_partial_left' x y := by dsimp; rw [LinearEquiv.map_smul, c₂.map_partial_left,
        PolynomialModule.map_smul, Algebra.algebraMap_self, Polynomial.map_id]
      map_partial_right' x y := by dsimp; rw [LinearEquiv.map_smul, c₂.map_partial_right,
        PolynomialModule.map_smul, Algebra.algebraMap_self, Polynomial.map_id] }
  have hc : c₁ = c₁' := conformalProd_eq_of_span hS fun x hx y hy ↦ by
    change c₁ x y = PolynomialModule.map R[X] e.symm.toLinearMap (c₂ (e x) (e y))
    have hxy := congr_arg (PolynomialModule.map R[X] e.symm.toLinearMap) (h x hx y hy)
    rwa [polyModule_map_comp, e.symm_comp, polyModule_map_id] at hxy
  intro x y
  have hxy := congr_arg (PolynomialModule.map R[X] e.toLinearMap)
    (congr_fun (DFunLike.congr_fun hc x) y)
  change PolynomialModule.map R[X] e.toLinearMap (c₁ x y) = PolynomialModule.map R[X] e.toLinearMap
    (PolynomialModule.map R[X] e.symm.toLinearMap (c₂ (e x) (e y))) at hxy
  rwa [polyModule_map_comp, e.comp_symm, polyModule_map_id] at hxy

section
local notation "π₁" => LinearMap.fst _ _ _
local notation "π₂" => LinearMap.snd _ _ _
local notation "s₀" => PolynomialModule.single _ 0
private def rank2Proj (φ : (R[X] × R[X]) →ₗ[R[X]] R[X]) :
    PolynomialModule R[X] (R[X] × R[X]) →ₗ[R[X][X]] R[X][X] where
  toFun q := PolynomialModule.equivPolynomialSelf (PolynomialModule.map R[X] φ q)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp only [PolynomialModule.map_smul, Algebra.algebraMap_self,
    Polynomial.map_id, map_smul, RingHom.id_apply, smul_eq_mul]
private lemma rank2Proj_smul (φ : (R[X] × R[X]) →ₗ[R[X]] R[X]) (p : R[X][X])
    (q : PolynomialModule R[X] (R[X] × R[X])) : rank2Proj φ (p • q) = p * rank2Proj φ q :=
  ((rank2Proj φ).map_smul p q).trans (smul_eq_mul _ _)
@[simp] private lemma rank2Proj_fst_genL : rank2Proj π₁ (s₀ (genL R)) = 1 := by
  simp [rank2Proj, genL_def]
@[simp] private lemma rank2Proj_fst_genM : rank2Proj π₁ (s₀ (genM R)) = 0 := by
  simp [rank2Proj, genM_def]
@[simp] private lemma rank2Proj_snd_genL : rank2Proj π₂ (s₀ (genL R)) = 0 := by
  simp [rank2Proj, genL_def]
@[simp] private lemma rank2Proj_snd_genM : rank2Proj π₂ (s₀ (genM R)) = 1 := by
  simp [rank2Proj, genM_def]
private lemma polyModule_rank2_decomp (q : PolynomialModule R[X] (R[X] × R[X])) :
    q = rank2Proj π₁ q • s₀ (genL R) + rank2Proj π₂ q • s₀ (genM R) := by
  induction q using PolynomialModule.induction_linear with
  | zero => simp | add x y hx hy => simp only [map_add, add_smul]; nth_rw 1 [hx, hy]; abel
  | single n w => rcases w with ⟨p₁, p₂⟩; simp only [rank2Proj, LinearMap.coe_mk, AddHom.coe_mk,
      PolynomialModule.map_single, LinearMap.fst_apply, LinearMap.snd_apply,
      PolynomialModule.equivPolynomialSelf_apply_eq, PolynomialModule.equivPolynomial_single,
      PolynomialModule.monomial_smul_single, add_zero, genL_def, genM_def, Prod.smul_mk, mul_one,
      mul_zero, smul_eq_mul, ← PolynomialModule.single_add, Prod.mk_add_mk, zero_add]
private lemma rank2_polyModule_ext {q₁ q₂ : PolynomialModule R[X] (R[X] × R[X])}
    (h₁ : rank2Proj π₁ q₁ = rank2Proj π₁ q₂) (h₂ : rank2Proj π₂ q₁ = rank2Proj π₂ q₂) :
    q₁ = q₂ := by rw [polyModule_rank2_decomp q₁, polyModule_rank2_decomp q₂, h₁, h₂]
private lemma rank2Proj_fst_map_shear (b α : R) (q : PolynomialModule R[X] (R[X] × R[X])) :
    rank2Proj π₁ (PolynomialModule.map R[X] (wabShearLinearEquiv b α).toLinearMap q) =
      rank2Proj π₁ q := by
  induction q using PolynomialModule.induction_linear with
  | zero => simp | add _ _ hx hy => simp only [map_add, hx, hy]
  | single _ _ => simp [rank2Proj, wabShearLinearEquiv]
private lemma rank2Proj_snd_map_shear (b α : R) (q : PolynomialModule R[X] (R[X] × R[X])) :
    rank2Proj π₂ (PolynomialModule.map R[X] (wabShearLinearEquiv b α).toLinearMap q) =
      rank2Proj π₂ q + C (C α) * (C (X : R[X]) - C (C b)) * rank2Proj π₁ q := by
  induction q using PolynomialModule.induction_linear with
  | zero => simp | add _ _ hx hy => simp only [map_add, hx, hy]; ring | single _ _ =>
    simp only [rank2Proj, LinearMap.coe_mk, AddHom.coe_mk, PolynomialModule.map_single,
      LinearMap.snd_apply, LinearMap.fst_apply, wabShearLinearEquiv,
      PolynomialModule.equivPolynomialSelf_apply_eq, PolynomialModule.equivPolynomial_single,
      ← Polynomial.C_mul_X_pow_eq_monomial, map_add, map_mul, map_sub]; ring
private lemma rank2Proj_fst_map_scale (u : Rˣ) (q : PolynomialModule R[X] (R[X] × R[X])) :
    rank2Proj π₁ (PolynomialModule.map R[X] (wabScaleLinearEquiv u).toLinearMap q) =
      rank2Proj π₁ q := by
  induction q using PolynomialModule.induction_linear with
  | zero => simp | add _ _ hx hy => simp only [map_add, hx, hy]
  | single _ _ => simp [rank2Proj, wabScaleLinearEquiv]
private lemma rank2Proj_snd_map_scale (u : Rˣ) (q : PolynomialModule R[X] (R[X] × R[X])) :
    rank2Proj π₂ (PolynomialModule.map R[X] (wabScaleLinearEquiv u).toLinearMap q) =
      C (C (u : R)) * rank2Proj π₂ q := by
  induction q using PolynomialModule.induction_linear with
  | zero => simp | add _ _ hx hy => simp only [map_add, hx, hy]; ring
  | single _ _ => simp [rank2Proj, wabScaleLinearEquiv, mul_comm]
private lemma aeval_C_R (P : R[X][X]) (r : R) : (C r : R[X]).aeval P = C (C r) := by
  rw [Polynomial.aeval_C, Polynomial.algebraMap_apply, ← Polynomial.C_eq_algebraMap]
private lemma aeval_shear_right (b α : R) :
    (C α * (X - C b)).aeval (C (X : R[X]) + X) = C (C α) * (C (X : R[X]) + X - C (C b)) := by
  simp only [map_mul, map_sub, aeval_C_R, Polynomial.aeval_X]
private lemma aeval_shear_left (b α : R) :
    (C α * (X - C b)).aeval (-(X : R[X][X])) = C (C α) * (-X - C (C b)) := by
  simp only [map_mul, map_sub, aeval_C_R, Polynomial.aeval_X]
private lemma mkRank2_shear_equiv (C₁ C₂ : Rank2Coeffs R) (b α : R)
    (hLL1 : C₁.f₁ = C₂.f₁ + C (C α) * (-X - C (C b)) * C₂.h₁ +
      C (C α) * (C (X : R[X]) + X - C (C b)) * C₂.g₁ +
      C (C α) * (-X - C (C b)) * (C (C α) * (C (X : R[X]) + X - C (C b))) * C₂.q₁)
    (hLL2 : C₁.f₂ + C (C α) * (C (X : R[X]) - C (C b)) * C₁.f₁ = C₂.f₂ +
      C (C α) * (-X - C (C b)) * C₂.h₂ + C (C α) * (C (X : R[X]) + X - C (C b)) * C₂.g₂ +
      C (C α) * (-X - C (C b)) * (C (C α) * (C (X : R[X]) + X - C (C b))) * C₂.q₂)
    (hLM1 : C₁.g₁ = C₂.g₁ + C (C α) * (-X - C (C b)) * C₂.q₁)
    (hLM2 : C₁.g₂ + C (C α) * (C (X : R[X]) - C (C b)) * C₁.g₁ =
      C₂.g₂ + C (C α) * (-X - C (C b)) * C₂.q₂)
    (hML1 : C₁.h₁ = C₂.h₁ + C (C α) * (C (X : R[X]) + X - C (C b)) * C₂.q₁)
    (hML2 : C₁.h₂ + C (C α) * (C (X : R[X]) - C (C b)) * C₁.h₁ =
      C₂.h₂ + C (C α) * (C (X : R[X]) + X - C (C b)) * C₂.q₂)
    (hMM1 : C₁.q₁ = C₂.q₁)
    (hMM2 : C₁.q₂ + C (C α) * (C (X : R[X]) - C (C b)) * C₁.q₁ = C₂.q₂) :
    ∀ x y : R[X] × R[X],
      PolynomialModule.map R[X] (wabShearLinearEquiv b α).toLinearMap (mkRank2 C₁ x y) =
        mkRank2 C₂ (wabShearLinearEquiv b α x) (wabShearLinearEquiv b α y) :=
  conformalProd_map_equiv_of_span (wabShearLinearEquiv b α) (mkRank2 C₁) (mkRank2 C₂)
    span_genL_genM fun x hx y hy ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        refine rank2_polyModule_ext ?_ ?_ <;>
        simp only [rank2Proj_fst_map_shear, rank2Proj_snd_map_shear, wabShearLinearEquiv_genL,
          wabShearLinearEquiv_genM, ConformalProd.map_add_left, ConformalProd.map_add_right,
          ConformalProd.map_poly_left, ConformalProd.map_poly_right, aeval_shear_left,
          aeval_shear_right, map_add, rank2Proj_smul, mkRank2_genL_genL, mkRank2_genL_genM,
          mkRank2_genM_genL, mkRank2_genM_genM, rank2Proj_fst_genL, rank2Proj_fst_genM,
          rank2Proj_snd_genL, rank2Proj_snd_genM, mul_one, mul_zero, add_zero, zero_add]
      · linear_combination hLL1
      · linear_combination hLL2
      · linear_combination hLM1
      · linear_combination hLM2
      · linear_combination hML1
      · linear_combination hML2
      · exact hMM1
      · linear_combination hMM2
private lemma mkRank2_scale_equiv (C₁ C₂ : Rank2Coeffs R) (u : Rˣ)
    (hLL1 : C₁.f₁ = C₂.f₁) (hLL2 : C (C (u : R)) * C₁.f₂ = C₂.f₂)
    (hLM1 : C₁.g₁ = C (C (u : R)) * C₂.g₁) (hLM2 : C₁.g₂ = C₂.g₂)
    (hML1 : C₁.h₁ = C (C (u : R)) * C₂.h₁) (hML2 : C₁.h₂ = C₂.h₂)
    (hMM1 : C₁.q₁ = C (C (u : R)) * C (C (u : R)) * C₂.q₁) (hMM2 : C₁.q₂ = C (C (u : R)) * C₂.q₂) :
    ∀ x y : R[X] × R[X],
      PolynomialModule.map R[X] (wabScaleLinearEquiv u).toLinearMap (mkRank2 C₁ x y) =
        mkRank2 C₂ (wabScaleLinearEquiv u x) (wabScaleLinearEquiv u y) :=
  conformalProd_map_equiv_of_span (wabScaleLinearEquiv u) (mkRank2 C₁) (mkRank2 C₂)
    span_genL_genM fun x hx y hy ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        refine rank2_polyModule_ext ?_ ?_ <;>
        simp only [rank2Proj_fst_map_scale, rank2Proj_snd_map_scale, wabScaleLinearEquiv_genL,
          wabScaleLinearEquiv_genM, ConformalProd.map_poly_left, ConformalProd.map_poly_right,
          aeval_C_R, map_add, rank2Proj_smul, mkRank2_genL_genL, mkRank2_genL_genM,
          mkRank2_genM_genL, mkRank2_genM_genM, rank2Proj_fst_genL, rank2Proj_fst_genM,
          rank2Proj_snd_genL, rank2Proj_snd_genM, mul_one, mul_zero, add_zero, zero_add]
      · exact hLL1
      · exact hLL2
      · exact hLM1
      · linear_combination C (C (u : R)) * hLM2
      · exact hML1
      · linear_combination C (C (u : R)) * hML2
      · linear_combination hMM1
      · linear_combination C (C (u : R)) * hMM2
end

/-- The shear map `wabShearLinearEquiv b α` is a Lie conformal automorphism of `W(2, b)` over
any commutative ring `R`. -/
def wabShearConformalEquiv (b α : R) :
    ConformalEquiv (wabBracket (2 : R) b) (wabBracket (2 : R) b) where
  toLinearEquiv := wabShearLinearEquiv b α
  map_prod' := by
    rw [wabBracket_def]; refine mkRank2_shear_equiv _ _ b α ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [map_ofNat]; ring

/-- The scaling map `wabScaleLinearEquiv u` is a Lie conformal automorphism of `W(a, b)` over any
commutative ring `R`. -/
def wabScaleConformalEquiv (a b : R) (u : Rˣ) :
    ConformalEquiv (wabBracket a b) (wabBracket a b) where
  toLinearEquiv := wabScaleLinearEquiv u
  map_prod' := by
    rw [wabBracket_def]; refine mkRank2_scale_equiv _ _ u ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> dsimp <;> ring

end Automorphisms

section FieldReductions
variable {K : Type*} [Field K]

/-- Reduction of the second `W(2, b)` family (`c₁ ≠ 0`) to `wabNormalForm2 c₁` via the shear
automorphism `L ↦ L + (c₂ / c₁)(∂ - b) M`. -/
def wabPairEquiv22 (b : K) {c₁ : K} (hc₁ : c₁ ≠ 0) (c₂ : K) :
    ConformalPairEquiv (mkRank2 (wabCoeffs22 c₁ c₂)) (wabBracket 2 b)
      (wabNormalForm2 c₁) (wabBracket 2 b) where
  toLinearEquiv := wabShearLinearEquiv b (c₂ / c₁)
  map_circ' := by
    have hc : C (C c₁) * C (C (c₂ / c₁)) = (C (C c₂) : K[X][X]) := by
      rw [← Polynomial.C_mul, ← Polynomial.C_mul, mul_div_cancel₀ _ hc₁]
    rw [wabNormalForm2_def]
    refine mkRank2_shear_equiv _ _ b (c₂ / c₁) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [wabCoeffs22_f₁, wabCoeffs22_f₂, wabCoeffs22_g₁, wabCoeffs22_g₂, wabCoeffs22_h₁,
        wabCoeffs22_h₂, wabCoeffs22_q₁, wabCoeffs22_q₂, Polynomial.C_0]
    · ring
    · rw [← hc]; ring
    all_goals ring
  map_br' x y := (wabShearConformalEquiv b (c₂ / c₁)).map_prod' x y

/-- Reduction of the third `W(2, b)` family (`b ≠ 0`, `c₁ ≠ 0`) to `wabNormalForm3 c₁` via the
shear automorphism `L ↦ L - (c₃ / (b c₁))(∂ - b) M`. -/
def wabPairEquiv23_b_ne_zero {b c₁ : K} (hb : b ≠ 0) (hc₁ : c₁ ≠ 0) (c₃ : K) :
    ConformalPairEquiv (mkRank2 (wabCoeffs23 c₁ c₃)) (wabBracket 2 b)
      (wabNormalForm3 c₁) (wabBracket 2 b) where
  toLinearEquiv := wabShearLinearEquiv b (-c₃ / (b * c₁))
  map_circ' := by
    have hc : C (C c₃) = -(C (C c₁) * C (C (-c₃ / (b * c₁))) * C (C b) : K[X][X]) := by
      rw [← Polynomial.C_mul, ← Polynomial.C_mul, ← Polynomial.C_mul, ← Polynomial.C_mul,
        ← Polynomial.C_neg, ← Polynomial.C_neg]
      congr 2
      calc c₃ = -((b * c₁) * (-c₃ / (b * c₁))) := by
            rw [mul_div_cancel₀ _ (mul_ne_zero hb hc₁)]; ring
        _ = -(c₁ * (-c₃ / (b * c₁)) * b) := by ring
    rw [wabNormalForm3_def]
    refine mkRank2_shear_equiv _ _ b (-c₃ / (b * c₁)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [wabCoeffs23_f₁, wabCoeffs23_f₂, wabCoeffs23_g₁, wabCoeffs23_g₂, wabCoeffs23_h₁,
        wabCoeffs23_h₂, wabCoeffs23_q₁, wabCoeffs23_q₂, Polynomial.C_0]
    · ring
    · rw [hc]; ring
    all_goals ring
  map_br' x y := (wabShearConformalEquiv b (-c₃ / (b * c₁))).map_prod' x y

/-- Reduction of the third `W(2, 0)` family (`c₃ ≠ 0`) to `wabNormalForm4 c₁` via the scaling
automorphism `M ↦ c₃⁻¹ M`. -/
def wabPairEquiv23_b_zero {c₁ c₃ : K} (hc₃ : c₃ ≠ 0) :
    ConformalPairEquiv (mkRank2 (wabCoeffs23 c₁ c₃)) (wabBracket 2 0)
      (wabNormalForm4 c₁) (wabBracket 2 0) where
  toLinearEquiv := wabScaleLinearEquiv (Units.mk0 c₃ hc₃)⁻¹
  map_circ' := by
    rw [wabNormalForm4_def]
    refine mkRank2_scale_equiv _ _ (Units.mk0 c₃ hc₃)⁻¹ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [wabCoeffs23_f₁, wabCoeffs23_f₂, wabCoeffs23_g₁, wabCoeffs23_g₂, wabCoeffs23_h₁,
        wabCoeffs23_h₂, wabCoeffs23_q₁, wabCoeffs23_q₂, Units.val_inv_eq_inv_val, Units.val_mk0,
        ← Polynomial.C_mul, inv_mul_cancel₀ hc₃, Polynomial.C_1] <;> ring
  map_br' x y := (wabScaleConformalEquiv 2 0 (Units.mk0 c₃ hc₃)⁻¹).map_prod' x y

private lemma wabPairEquiv24_step1 {c₀ : K} (hc₀ : c₀ ≠ 0) (m k : K) :
    ∀ x y : K[X] × K[X],
      PolynomialModule.map K[X] (wabScaleLinearEquiv (Units.mk0 c₀ hc₀)).toLinearMap
        (mkRank2 (wabCoeffs24 c₀ m k) x y) =
      mkRank2 (wabCaseA2Coeffs 1 (C m - C k * X) (C (k * m) * X - C (k ^ 2) * X ^ 2) (C k * X))
        (wabScaleLinearEquiv (Units.mk0 c₀ hc₀) x) (wabScaleLinearEquiv (Units.mk0 c₀ hc₀) y) := by
  have hc : C (C c₀) * C (C c₀⁻¹) = (1 : K[X][X]) := by
    rw [← Polynomial.C_mul, ← Polynomial.C_mul, mul_inv_cancel₀ hc₀, map_one, map_one]
  refine mkRank2_scale_equiv _ _ (Units.mk0 c₀ hc₀) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [wabCoeffs24_f₁, wabCoeffs24_f₂, wabCoeffs24_g₁, wabCoeffs24_g₂, wabCoeffs24_h₁,
      wabCoeffs24_h₂, wabCoeffs24_q₁, wabCoeffs24_q₂, wabCaseA2Coeffs_f₁, wabCaseA2Coeffs_f₂,
      wabCaseA2Coeffs_g₁, wabCaseA2Coeffs_g₂, wabCaseA2Coeffs_h₁, wabCaseA2Coeffs_h₂,
      wabCaseA2Coeffs_q₁, wabCaseA2Coeffs_q₂, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, Units.val_mk0, map_one,
      Polynomial.C_mul, div_eq_mul_inv]
  · linear_combination (C (C k) * C (C m) * X - X ^ 2 * C (C (k ^ 2))) * hc
  all_goals ring

private lemma wabPairEquiv24_step2 (b m k : K) :
    ∀ x y : K[X] × K[X],
      PolynomialModule.map K[X] (wabShearLinearEquiv b k).toLinearMap
        (mkRank2 (wabCaseA2Coeffs 1 (C m - C k * X) (C (k * m) * X - C (k ^ 2) * X ^ 2) (C k * X))
          x y) =
      wabNormalForm5 (m + k * b) (wabShearLinearEquiv b k x) (wabShearLinearEquiv b k y) := by
  rw [wabNormalForm5_def]
  refine mkRank2_shear_equiv _ _ b k ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [wabCaseA2Coeffs_f₁, wabCaseA2Coeffs_f₂, wabCaseA2Coeffs_g₁, wabCaseA2Coeffs_g₂,
      wabCaseA2Coeffs_h₁, wabCaseA2Coeffs_h₂, wabCaseA2Coeffs_q₁, wabCaseA2Coeffs_q₂,
      Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X, Polynomial.map_zero, map_one, Polynomial.C_add,
      Polynomial.C_mul, Polynomial.C_pow] <;> ring

/-- Reduction of the fourth `W(2, b)` family (`c₀ ≠ 0`) to `wabNormalForm5 (m + k b)` via the
composite basis change `L ↦ L + k (∂ - b) M`, `M ↦ c₀ M`. -/
def wabPairEquiv24 (b : K) {c₀ : K} (hc₀ : c₀ ≠ 0) (m k : K) :
    ConformalPairEquiv (mkRank2 (wabCoeffs24 c₀ m k)) (wabBracket 2 b)
      (wabNormalForm5 (m + k * b)) (wabBracket 2 b) where
  toLinearEquiv := (wabScaleLinearEquiv (Units.mk0 c₀ hc₀)).trans (wabShearLinearEquiv b k)
  map_circ' x y := by
    change PolynomialModule.map K[X] ((wabShearLinearEquiv b k).toLinearMap.comp
      (wabScaleLinearEquiv (Units.mk0 c₀ hc₀)).toLinearMap) _ = _
    rw [← polyModule_map_comp, wabPairEquiv24_step1 hc₀ m k x y, wabPairEquiv24_step2 b m k]; rfl
  map_br' x y := (conformalEquivTrans (wabScaleConformalEquiv 2 b (Units.mk0 c₀ hc₀))
    (wabShearConformalEquiv b k)).map_prod' x y

end FieldReductions
end BasisChanges

/-! ### 4. Complete Up-to-Isomorphism Classification and Complex Specializations -/

section ClassificationAndComplex
section SoundnessAndNonZero
local notation "π₁" => LinearMap.fst _ _ _
local notation "π₂" => LinearMap.snd _ _ _
variable {R : Type*} [CommRing R]

/-- The first canonical normal form `wabNormalForm1 s` is nonzero whenever `s ≠ 0`. -/
theorem wabNormalForm1_ne_zero {s : R[X]} (hs : s ≠ 0) : wabNormalForm1 s ≠ 0 := fun h0 ↦
  hs (Polynomial.map_injective C Polynomial.C_injective (by
    simpa using congr_arg (rank2Proj π₂) (congr_fun (DFunLike.congr_fun h0 (genL R)) (genL R))))
/-- The second canonical normal form `wabNormalForm2 c₁` is nonzero whenever `c₁ ≠ 0`. -/
theorem wabNormalForm2_ne_zero {c₁ : R} (hc₁ : c₁ ≠ 0) : wabNormalForm2 c₁ ≠ 0 := fun h0 ↦
  hc₁ (Polynomial.C_injective (Polynomial.C_injective (by
    simpa using congr_arg (rank2Proj π₁) (congr_fun (DFunLike.congr_fun h0 (genL R)) (genL R)))))
/-- The third canonical normal form `wabNormalForm3 c₁` is nonzero whenever `c₁ ≠ 0`. -/
theorem wabNormalForm3_ne_zero {c₁ : R} (hc₁ : c₁ ≠ 0) : wabNormalForm3 c₁ ≠ 0 := fun h0 ↦
  hc₁ (Polynomial.C_injective (Polynomial.C_injective (by
    simpa using congr_arg (rank2Proj π₁) (congr_fun (DFunLike.congr_fun h0 (genL R)) (genL R)))))
/-- The fourth canonical normal form `wabNormalForm4 c₁` is nonzero over any nontrivial
commutative ring `R`. -/
theorem wabNormalForm4_ne_zero [Nontrivial R] (c₁ : R) : wabNormalForm4 c₁ ≠ 0 := fun h0 ↦
  (one_ne_zero : (1 : R[X][X]) ≠ 0) (by
    simpa using congr_arg (rank2Proj π₂) (congr_fun (DFunLike.congr_fun h0 (genL R)) (genL R)))
/-- The fifth canonical normal form `wabNormalForm5 c` is nonzero over any nontrivial
commutative ring `R`. -/
theorem wabNormalForm5_ne_zero [Nontrivial R] (c : R) : wabNormalForm5 c ≠ 0 := fun h0 ↦
  (one_ne_zero : (1 : R[X][X]) ≠ 0) (by
    simpa using congr_arg (rank2Proj π₂) (congr_fun (DFunLike.congr_fun h0 (genM R)) (genM R)))
/-- Genuine non-commutativity of the second canonical normal form `wabNormalForm2 c₁` whenever
`c₁ ≠ 0`. -/
theorem wabNormalForm2_not_isCommutative {c₁ : R} (hc₁ : c₁ ≠ 0) :
    ¬ (wabNormalForm2 c₁).IsCommutative := fun hcomm ↦
  hc₁ (Polynomial.C_injective (Polynomial.C_injective (by
    simpa [ConformalProd.op_def] using congr_arg (rank2Proj π₂)
      (ConformalProd.isCommutative_iff.mp hcomm (genL R) (genM R)))))
/-- Genuine non-commutativity of the fifth canonical normal form `wabNormalForm5 c` over any
nontrivial commutative ring `R`. -/
theorem wabNormalForm5_not_isCommutative [Nontrivial R] (c : R) :
    ¬ (wabNormalForm5 c).IsCommutative := fun hcomm ↦
  zero_ne_one (by
    have h := congr_arg (rank2Proj π₁) (ConformalProd.isCommutative_iff.mp hcomm (genL R) (genM R))
    simp only [ConformalProd.op_def, wabNormalForm5_genL_genM, wabNormalForm5_genM_genL,
      PolynomialModule.comp_single, pow_zero, one_smul, rank2Proj_smul, rank2Proj_fst_genM,
      rank2Proj_fst_genL, mul_zero] at h
    exact h)
end SoundnessAndNonZero
section FieldClassification
variable {K : Type*} [Field K]

/-- Every `wabNormalForm1 s` is a compatible noncommutative TPCA structure on `W(2, b)`. -/
theorem isCompatibleNoncommTPCA_wabNormalForm1 (b : K) (s : K[X]) :
    IsCompatibleNoncommTPCA (wabBracket 2 b) (wabNormalForm1 s) := by
  rw [wabNormalForm1_def, isCompatibleNoncommTPCA_wabBracket_mkRank2_iff, wabCoeffs21_def,
    isWabCoeffEqs_wabCaseA2Coeffs_iff]; exact isWabReducedSolution_21 s
/-- Every `wabNormalForm2 c₁` is a compatible noncommutative TPCA structure on `W(2, b)`. -/
theorem isCompatibleNoncommTPCA_wabNormalForm2 (b c₁ : K) :
    IsCompatibleNoncommTPCA (wabBracket 2 b) (wabNormalForm2 c₁) := by
  rw [wabNormalForm2_def, isCompatibleNoncommTPCA_wabBracket_mkRank2_iff, wabCoeffs22_def,
    isWabCoeffEqs_wabCaseA2Coeffs_iff]; exact isWabReducedSolution_22 c₁ 0
/-- Every `wabNormalForm3 c₁` is a compatible noncommutative TPCA structure on `W(2, b)`. -/
theorem isCompatibleNoncommTPCA_wabNormalForm3 (b c₁ : K) :
    IsCompatibleNoncommTPCA (wabBracket 2 b) (wabNormalForm3 c₁) := by
  rw [wabNormalForm3_def, isCompatibleNoncommTPCA_wabBracket_mkRank2_iff, wabCoeffs23_def,
    isWabCoeffEqs_wabCaseA2Coeffs_iff]; exact isWabReducedSolution_23 c₁ 0
/-- Every `wabNormalForm4 c₁` is a compatible noncommutative TPCA structure on `W(2, b)`. -/
theorem isCompatibleNoncommTPCA_wabNormalForm4 (b c₁ : K) :
    IsCompatibleNoncommTPCA (wabBracket 2 b) (wabNormalForm4 c₁) := by
  rw [wabNormalForm4_def, isCompatibleNoncommTPCA_wabBracket_mkRank2_iff, wabCoeffs23_def,
    isWabCoeffEqs_wabCaseA2Coeffs_iff]; exact isWabReducedSolution_23 c₁ 1
/-- Every `wabNormalForm5 c` is a compatible noncommutative TPCA structure on `W(2, b)`. -/
theorem isCompatibleNoncommTPCA_wabNormalForm5 (b c : K) :
    IsCompatibleNoncommTPCA (wabBracket 2 b) (wabNormalForm5 c) := by
  have heq : wabNormalForm5 c = mkRank2 (wabCoeffs24 (1 : K) c 0) := by
    rw [wabNormalForm5_def, wabCoeffs24_def]; simp
  rw [heq, isCompatibleNoncommTPCA_wabBracket_mkRank2_iff, wabCoeffs24_def,
    isWabCoeffEqs_wabCaseA2Coeffs_iff]; exact isWabReducedSolution_24 one_ne_zero c 0

/-- Up-to-isomorphism classification of all nontrivial compatible noncommutative TPCA structures
over `W(a, b)` over any characteristic-zero field `K`: necessarily `a = 2`, and `(W(2, b), circ,
wabBracket 2 b)` is isomorphic via `ConformalPairEquiv` to one of the five canonical normal
forms `wabNormalForm1`–`wabNormalForm5`. -/
theorem isCompatibleNoncommTPCA_wabBracket_ne_zero_classification [CharZero K] (a b : K)
    {circ : ConformalProd K (K[X] × K[X])}
    (h : IsCompatibleNoncommTPCA (wabBracket a b) circ) (hne : circ ≠ 0) :
    a = 2 ∧
      ((∃ s : K[X], s ≠ 0 ∧ Nonempty
          (ConformalPairEquiv circ (wabBracket a b) (wabNormalForm1 s) (wabBracket a b))) ∨
        (∃ c₁ : K, c₁ ≠ 0 ∧ Nonempty
          (ConformalPairEquiv circ (wabBracket a b) (wabNormalForm2 c₁) (wabBracket a b))) ∨
        (∃ c₁ : K, c₁ ≠ 0 ∧ Nonempty
          (ConformalPairEquiv circ (wabBracket a b) (wabNormalForm3 c₁) (wabBracket a b))) ∨
        (∃ c₁ : K, c₁ ≠ 0 ∧ Nonempty
          (ConformalPairEquiv circ (wabBracket a b) (wabNormalForm4 c₁) (wabBracket a b))) ∨
        (∃ c : K, Nonempty
          (ConformalPairEquiv circ (wabBracket a b) (wabNormalForm5 c) (wabBracket a b)))) := by
  rcases (isCompatibleNoncommTPCA_wabBracket_iff a b).mp h with ⟨_, h0⟩ | ⟨rfl, hcases⟩
  · exact absurd h0 hne
  · refine ⟨rfl, ?_⟩
    rcases hcases with ⟨s, rfl⟩ | ⟨c₁, c₂, hc₁, rfl⟩ | ⟨c₁, c₃, hc₁, rfl⟩ | ⟨c₀, m, k, hc₀, rfl⟩
    · have hs : s ≠ 0 := fun hs0 ↦ hne (hs0 ▸ (conformalProd_eq_of_span span_genL_genM
        (by rintro x (rfl | rfl) y (rfl | rfl) <;> simp)).symm)
      exact Or.inl ⟨s, hs, ⟨ConformalPairEquiv.refl _ _⟩⟩
    · exact Or.inr (Or.inl ⟨c₁, hc₁, ⟨wabPairEquiv22 b hc₁ c₂⟩⟩)
    · by_cases hb : b = 0
      · subst hb; by_cases hc₃ : c₃ = 0
        · subst hc₃; exact Or.inr (Or.inr (Or.inl ⟨c₁, hc₁, ⟨ConformalPairEquiv.refl _ _⟩⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c₁, hc₁, ⟨wabPairEquiv23_b_zero hc₃⟩⟩)))
      · exact Or.inr (Or.inr (Or.inl ⟨c₁, hc₁, ⟨wabPairEquiv23_b_ne_zero hb hc₁ c₃⟩⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨m + k * b, ⟨wabPairEquiv24 b hc₀ m k⟩⟩)))
end FieldClassification

section ComplexSpecializations
/-- Explicit `ℂ`-specialization of the parametric classification of compatible noncommutative TPCA
structures over `W(a, b)`. -/
theorem isCompatibleNoncommTPCA_wabBracket_complex_iff (a b : ℂ)
    {circ : ConformalProd ℂ (ℂ[X] × ℂ[X])} :
    IsCompatibleNoncommTPCA (wabBracket a b) circ ↔ (a ≠ 2 ∧ circ = 0) ∨ (a = 2 ∧
      ((∃ s : ℂ[X], circ = mkRank2 (wabCoeffs21 s)) ∨
        (∃ c₁ c₂ : ℂ, c₁ ≠ 0 ∧ circ = mkRank2 (wabCoeffs22 c₁ c₂)) ∨
        (∃ c₁ c₃ : ℂ, c₁ ≠ 0 ∧ circ = mkRank2 (wabCoeffs23 c₁ c₃)) ∨
        (∃ c₀ m k : ℂ, c₀ ≠ 0 ∧ circ = mkRank2 (wabCoeffs24 c₀ m k)))) :=
  isCompatibleNoncommTPCA_wabBracket_iff a b
/-- Explicit `ℂ`-specialization of the up-to-isomorphism classification of nontrivial compatible
noncommutative TPCA structures over `W(a, b)`. -/
theorem wab_nontrivial_noncommTPCA_complex_classification (a b : ℂ)
    {circ : ConformalProd ℂ (ℂ[X] × ℂ[X])}
    (h : IsCompatibleNoncommTPCA (wabBracket a b) circ) (hne : circ ≠ 0) :
    a = 2 ∧
      ((∃ s : ℂ[X], s ≠ 0 ∧ Nonempty
          (ConformalPairEquiv circ (wabBracket a b) (wabNormalForm1 s) (wabBracket a b))) ∨
        (∃ c₁ : ℂ, c₁ ≠ 0 ∧ Nonempty
          (ConformalPairEquiv circ (wabBracket a b) (wabNormalForm2 c₁) (wabBracket a b))) ∨
        (∃ c₁ : ℂ, c₁ ≠ 0 ∧ Nonempty
          (ConformalPairEquiv circ (wabBracket a b) (wabNormalForm3 c₁) (wabBracket a b))) ∨
        (∃ c₁ : ℂ, c₁ ≠ 0 ∧ Nonempty
          (ConformalPairEquiv circ (wabBracket a b) (wabNormalForm4 c₁) (wabBracket a b))) ∨
        (∃ c : ℂ, Nonempty
          (ConformalPairEquiv circ (wabBracket a b) (wabNormalForm5 c) (wabBracket a b)))) :=
  isCompatibleNoncommTPCA_wabBracket_ne_zero_classification a b h hne
/-- Non-commutativity witness over `ℂ`: `wabNormalForm2 1` is a genuine noncommutative TPCA
structure on `W(2, b)`. -/
theorem wabNormalForm2_not_isCommutative_complex : ¬ (wabNormalForm2 (1 : ℂ)).IsCommutative :=
  wabNormalForm2_not_isCommutative one_ne_zero
/-- Non-commutativity witness over `ℂ`: `wabNormalForm5 0` is a genuine noncommutative TPCA
structure on `W(2, b)`. -/
theorem wabNormalForm5_not_isCommutative_complex : ¬ (wabNormalForm5 (0 : ℂ)).IsCommutative :=
  wabNormalForm5_not_isCommutative 0
end ComplexSpecializations
end ClassificationAndComplex
end Papers.arxiv_2603_14735
