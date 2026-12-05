module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Cid, Marcelo Veloso, "On isotropy
   group of locally finite derivations on $\mathbb{K}[X,Y]$", arXiv:2603.23709 (v1),
   https://arxiv.org/abs/2603.23709v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_23709.Preliminaries
public import Papers.arxiv_2603_23709.DerivationIsotropy

import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.PlaneAutomorphism
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Isotropy Groups for Exponential Automorphisms on $\mathbb{C}[X,Y]$

Section 4.1–4.2 (through `Remark \ref{rem:Jordan}` and the exponential normal-form realizations
in the classification proof) of Luis Cid & Marcelo Veloso,
*On isotropy group of locally finite derivations on $\mathbb{K}[X,Y]$* (`arXiv:2603.23709v1`),
inside `Papers.arxiv_2603_23709`:

- **Exponential conjugation & commutation (`\eqref{eq:conj-exp}`, `Lemma \ref{lem:comm-exp}`)**:
  - `exp_conj_diagram`: `φ * D.exp hD * φ⁻¹ = (D.conjAlgEquiv φ).exp (hD.conjAlgEquiv φ)` and
    `D.isotropySubgroup ≤ (D.exp hD).isotropySubgroup`.
  - `mem_isotropySubgroup_exp_of_lie_eq_zero_paper` and
    `lie_eq_zero_of_isLocallyNilpotent_of_mem_isotropySubgroup_exp_paper`.
  - Examples for `X_0 ∂_0` (`exp(∂_1)`) and `∂_0` (explicit three-factor exponential
    factorization of `Aut(ℂ[X_0, X_1])_{∂_0}`).
- **Isotropy comparison criteria (`Proposition \ref{prop:LND-equality}`,
  `Example \ref{ex:semisimple-diff}`, `Proposition \ref{prop:criterion-equality}`,
  `Corollary \ref{cor:ker-subgroup}`)**:
  - `isotropySubgroup_exp_eq_of_isLocallyNilpotent_paper`.
  - `exp_twoPiIXDeriv_eq_one`, `mem_isotropySubgroup_twoPiIXDeriv_iff`, and
    `isotropySubgroup_lt_isotropySubgroup_exp_twoPiIXDeriv` for `2πi X_0 ∂_0`.
  - `isotropySubgroup_exp_eq_of_injOn_paper` and
    `exp_eq_exp_lfSemisimplePart_mul_exp_lfNilpotentPart`.
  - `lie_smul_eq_zero_of_mem_kerSubalgebra`, `kerExpSubgroup_le_isotropySubgroup_paper`, and
    the shear example `f(X_0) ∂_1`.
- **Exponential plane normal forms & Jordan conjugation (`Remark \ref{rem:Jordan}`)**:
  - `expUnit`, `exp_shearDeriv`, `exp_shiftScaleDeriv`, `exp_powerShearDeriv`,
    `exp_diagLinearDeriv_eq_diagAut`, `exp_diagLinearDeriv`, `exp_jordanLinearDeriv`,
    `linearAut_exists_conj_exp_jordan`, and `linearAut_isotropySubgroup_conj`.

## Main declarations

- `Papers.arxiv_2603_23709.exp_conj_diagram`
- `Papers.arxiv_2603_23709.mem_isotropySubgroup_exp_of_lie_eq_zero_paper`
- `Papers.arxiv_2603_23709.lie_eq_zero_of_isLocallyNilpotent_of_mem_isotropySubgroup_exp_paper`
- `Papers.arxiv_2603_23709.exp_pderiv_one_mem_isotropySubgroup_X_zero_smul_pderiv_zero`
- `Papers.arxiv_2603_23709.pderiv_zero_factor_exp_apply`
- `Papers.arxiv_2603_23709.mem_isotropySubgroup_pderiv_zero_iff_factor_exp`
- `Papers.arxiv_2603_23709.isotropySubgroup_exp_eq_of_isLocallyNilpotent_paper`
- `Papers.arxiv_2603_23709.twoPiIXDeriv_isSemisimple`
- `Papers.arxiv_2603_23709.exp_twoPiIXDeriv_eq_one`
- `Papers.arxiv_2603_23709.mem_isotropySubgroup_twoPiIXDeriv_iff`
- `Papers.arxiv_2603_23709.isotropySubgroup_lt_isotropySubgroup_exp_twoPiIXDeriv`
- `Papers.arxiv_2603_23709.isotropySubgroup_exp_eq_of_injOn_paper`
- `Papers.arxiv_2603_23709.exp_eq_exp_lfSemisimplePart_mul_exp_lfNilpotentPart`
- `Papers.arxiv_2603_23709.lie_smul_eq_zero_of_mem_kerSubalgebra`
- `Papers.arxiv_2603_23709.kerExpSubgroup_le_isotropySubgroup_paper`
- `Papers.arxiv_2603_23709.shearDeriv_isotropySubgroup_exp_eq`
- `Papers.arxiv_2603_23709.expUnit`
- `Papers.arxiv_2603_23709.exp_shearDeriv`
- `Papers.arxiv_2603_23709.exp_shiftScaleDeriv`
- `Papers.arxiv_2603_23709.exp_powerShearDeriv`
- `Papers.arxiv_2603_23709.exp_diagLinearDeriv_eq_diagAut`
- `Papers.arxiv_2603_23709.exp_diagLinearDeriv`
- `Papers.arxiv_2603_23709.exp_jordanLinearDeriv`
- `Papers.arxiv_2603_23709.linearAut_exists_conj_exp_jordan`
- `Papers.arxiv_2603_23709.linearAut_isotropySubgroup_conj`

## Formalization Notes

None.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2603_23709

open MvPolynomial

section Helpers

private lemma exp_congr_deriv {B : Type*} [CommRing B] [Algebra ℂ B]
    {D₁ D₂ : Derivation ℂ B B} (h₁ : D₁.IsLocallyFinite) (h₂ : D₂.IsLocallyFinite)
    (h : D₁ = D₂) :
    D₁.exp h₁ = D₂.exp h₂ := by
  subst h
  rfl

private lemma algEquiv_C_complex (ρ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ)
    (r : ℂ) :
    ρ (C r) = C r := by
  rw [← algebraMap_eq, ρ.commutes, algebraMap_eq]

private lemma deriv_C_eq_zero_complex
    (D : Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ)) (r : ℂ) :
    D (C r) = 0 := by
  rw [← algebraMap_eq, D.map_algebraMap]

private lemma exp_apply_eq_self_of_apply_eq_zero {B : Type*} [CommRing B] [Algebra ℂ B]
    {D : Derivation ℂ B B} (hD : D.IsLocallyFinite) {a : B} (ha : D a = 0) :
    D.exp hD a = a := by
  have hv : a ∈ Module.End.eigenspace D.toLinearMap (0 : ℂ) := by
    rw [Module.End.mem_eigenspace_iff, zero_smul]
    exact ha
  rw [Derivation.exp_apply_of_mem_eigenspace D hD hv, Complex.exp_zero, one_smul]

private lemma exp_apply_of_iterate_two_eq_zero
    {D : Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ)}
    (hD : D.IsLocallyNilpotent) {a : MvPolynomial (Fin 2) ℂ} (ha : (⇑D)^[2] a = 0) :
    D.exp hD.isLocallyFinite a = a + D a := by
  let : Algebra ℚ (MvPolynomial (Fin 2) ℂ) :=
    RingHom.toAlgebra ((algebraMap ℂ (MvPolynomial (Fin 2) ℂ)).comp (algebraMap ℚ ℂ))
  rw [Derivation.exp_eq_taylorExpAlgEquiv hD,
    Derivation.taylorExpAlgEquiv_apply_eq_sum hD ha,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one,
    Function.iterate_zero, Function.iterate_one, Algebra.smul_def, map_one, one_mul]
  rfl

private lemma isLocallyNilpotent_of_iterate_two
    {D : Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ)}
    (h0 : (⇑D)^[2] (X (0 : Fin 2)) = 0) (h1 : (⇑D)^[2] (X (1 : Fin 2)) = 0) :
    D.IsLocallyNilpotent := by
  rw [MvPolynomial.isLocallyNilpotent_iff_forall_X]
  intro i
  fin_cases i
  · exact ⟨2, h0⟩
  · exact ⟨2, h1⟩

private lemma isLocallyNilpotent_aeval_X_zero_smul_pderiv_one (f : ℂ[X]) :
    (Polynomial.aeval (R := ℂ) (X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) f •
      MvPolynomial.pderiv (1 : Fin 2) :
      Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ)).IsLocallyNilpotent := by
  let D : Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ) :=
    Polynomial.aeval (R := ℂ) (X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) f •
      MvPolynomial.pderiv (1 : Fin 2)
  have hD0 : D (X 0) = 0 := by
    simp [D, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  have hD1 : D (X 1) = Polynomial.aeval (R := ℂ) (X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) f := by
    simp [D]
  have hDf : D (Polynomial.aeval (R := ℂ) (X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) f) = 0 := by
    rw [Derivation.map_aeval, hD0, smul_zero]
  refine isLocallyNilpotent_of_iterate_two ?_ ?_
  · rw [Function.iterate_succ_apply', Function.iterate_one, hD0, map_zero]
  · rw [Function.iterate_succ_apply', Function.iterate_one, hD1, hDf]

private lemma isLocallyNilpotent_aeval_X_one_smul_pderiv_zero (p : ℂ[X]) :
    (Polynomial.aeval (R := ℂ) (X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) p •
      MvPolynomial.pderiv (0 : Fin 2) :
      Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ)).IsLocallyNilpotent := by
  let D : Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ) :=
    Polynomial.aeval (R := ℂ) (X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) p •
      MvPolynomial.pderiv (0 : Fin 2)
  have hD0 : D (X 0) = Polynomial.aeval (R := ℂ) (X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) p := by
    simp [D]
  have hD1 : D (X 1) = 0 := by
    simp [D, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  have hDp : D (Polynomial.aeval (R := ℂ) (X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) p) = 0 := by
    rw [Derivation.map_aeval, hD1, smul_zero]
  refine isLocallyNilpotent_of_iterate_two ?_ ?_
  · rw [Function.iterate_succ_apply', Function.iterate_one, hD0, hDp]
  · rw [Function.iterate_succ_apply', Function.iterate_one, hD1, map_zero]

private lemma isSemisimple_diagLinearDeriv (u v : ℂ) :
    (linearDeriv u 0 0 v).IsSemisimple := by
  refine Derivation.isSemisimple_of_adjoin_eq_top
    (s := Set.range (X : Fin 2 → MvPolynomial (Fin 2) ℂ))
    (MvPolynomial.adjoin_range_X (R := ℂ) (σ := Fin 2)) ?_
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · refine Submodule.mem_iSup_of_mem u ?_
    rw [Module.End.mem_eigenspace_iff]
    change linearDeriv u 0 0 v (X 0) = u • X 0
    simp [Algebra.smul_def]
  · refine Submodule.mem_iSup_of_mem v ?_
    rw [Module.End.mem_eigenspace_iff]
    change linearDeriv u 0 0 v (X 1) = v • X 1
    simp [Algebra.smul_def]

private lemma exp_diagLinearDeriv_aux (u v : ℂ) (hD : (linearDeriv u 0 0 v).IsLocallyFinite) :
    (linearDeriv u 0 0 v).exp hD (X 0) = C (Complex.exp u) * X 0 ∧
      (linearDeriv u 0 0 v).exp hD (X 1) = C (Complex.exp v) * X 1 := by
  constructor
  · have hv : X (0 : Fin 2) ∈
        Module.End.eigenspace (linearDeriv u 0 0 v).toLinearMap u := by
      rw [Module.End.mem_eigenspace_iff]
      change linearDeriv u 0 0 v (X 0) = u • X 0
      simp [Algebra.smul_def]
    rw [Derivation.exp_apply_of_mem_eigenspace _ hD hv, Algebra.smul_def, algebraMap_eq]
  · have hv : X (1 : Fin 2) ∈
        Module.End.eigenspace (linearDeriv u 0 0 v).toLinearMap v := by
      rw [Module.End.mem_eigenspace_iff]
      change linearDeriv u 0 0 v (X 1) = v • X 1
      simp [Algebra.smul_def]
    rw [Derivation.exp_apply_of_mem_eigenspace _ hD hv, Algebra.smul_def, algebraMap_eq]

private lemma lie_eq_zero_of_generators
    {D₁ D₂ : Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ)}
    (h0 : D₁ (D₂ (X 0)) = D₂ (D₁ (X 0))) (h1 : D₁ (D₂ (X 1)) = D₂ (D₁ (X 1))) :
    ⁅D₁, D₂⁆ = 0 := by
  refine MvPolynomial.derivation_ext fun i ↦ ?_
  rw [Derivation.commutator_apply, zero_apply, sub_eq_zero]
  fin_cases i
  · exact h0
  · exact h1

end Helpers

/-! ### 1. Exponential conjugation, commutation, and initial examples -/

section ConjugationAndCommutation

/-- **Exponential conjugation and isotropy inclusion (`\eqref{eq:conj-exp}`, L554–582)**:
conjugating a locally finite derivation `D` by `φ` conjugates `exp(D)`, and hence every
automorphism fixing `D` also fixes `exp(D)`. -/
theorem exp_conj_diagram {A : Type*} [CommRing A] [Algebra ℂ A]
    (D : Derivation ℂ A A) (hD : D.IsLocallyFinite) (φ : A ≃ₐ[ℂ] A) :
    φ * D.exp hD * φ⁻¹ = (D.conjAlgEquiv φ).exp (hD.conjAlgEquiv φ) ∧
      D.isotropySubgroup ≤ (D.exp hD).isotropySubgroup :=
  ⟨(D.exp_conjAlgEquiv hD φ).symm, D.isotropySubgroup_le_isotropySubgroup_exp hD⟩

/-- **Commutation implies exponential isotropy (`Lemma \ref{lem:comm-exp}` forward)**:
if `[D', D] = 0` with `D'` locally finite, then `exp(D') ∈ Aut(A)_D`. -/
theorem mem_isotropySubgroup_exp_of_lie_eq_zero_paper {A : Type*} [CommRing A] [Algebra ℂ A]
    {D' D : Derivation ℂ A A} (hD' : D'.IsLocallyFinite) (hcomm : ⁅D', D⁆ = 0) :
    D'.exp hD' ∈ D.isotropySubgroup :=
  Derivation.mem_isotropySubgroup_exp_of_lie_eq_zero hD' hcomm

/-- **Exponential isotropy implies commutation for LNDs (`Lemma \ref{lem:comm-exp}` converse)**:
if `D'` is locally nilpotent and `exp(D') ∈ Aut(A)_D`, then `[D', D] = 0`. -/
theorem lie_eq_zero_of_isLocallyNilpotent_of_mem_isotropySubgroup_exp_paper
    {A : Type*} [CommRing A] [Algebra ℂ A] {D' D : Derivation ℂ A A}
    (hD' : D'.IsLocallyNilpotent) (hmem : D'.exp hD'.isLocallyFinite ∈ D.isotropySubgroup) :
    ⁅D', D⁆ = 0 :=
  Derivation.lie_eq_zero_of_isLocallyNilpotent_of_mem_isotropySubgroup_exp hD' hmem

/-- **Example (L606–610)**: for `D = X_0 ∂_0`, `[∂_1, D] = 0`, and therefore
`exp(∂_1) = (X_0, X_1 + 1) ∈ Aut(ℂ[X_0, X_1])_D`. -/
theorem exp_pderiv_one_mem_isotropySubgroup_X_zero_smul_pderiv_zero :
    let D : Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ) :=
      (X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) • MvPolynomial.pderiv (0 : Fin 2)
    let D' : Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ) :=
      MvPolynomial.pderiv (1 : Fin 2)
    ⁅D', D⁆ = 0 ∧
      ∃ h₁ : D'.IsLocallyFinite,
        D'.exp h₁ (X 0) = X 0 ∧
          D'.exp h₁ (X 1) = X 1 + 1 ∧
          D'.exp h₁ ∈ D.isotropySubgroup := by
  intro D D'
  have hcomm : ⁅D', D⁆ = 0 := by
    refine lie_eq_zero_of_generators ?_ ?_
    · simp [D, D', pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    · simp [D, D', pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  have hln : D'.IsLocallyNilpotent := Derivation.isLocallyNilpotent_pderiv ℂ (1 : Fin 2)
  have h₁ : D'.IsLocallyFinite := hln.isLocallyFinite
  have hx0 : D'.exp h₁ (X 0) = X 0 := by
    refine exp_apply_eq_self_of_apply_eq_zero h₁ ?_
    simp [D', pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  have hx1 : D'.exp h₁ (X 1) = X 1 + 1 := by
    have h2 : (⇑D')^[2] (X (1 : Fin 2)) = 0 := by
      rw [Function.iterate_succ_apply', Function.iterate_one]
      simp [D']
    simpa [D'] using exp_apply_of_iterate_two_eq_zero hln h2
  exact ⟨hcomm, h₁, hx0, hx1, mem_isotropySubgroup_exp_of_lie_eq_zero_paper h₁ hcomm⟩

/-- **Example (L612–634, explicit factorization)**: for `p : ℂ[X]`, `a : ℂˣ`, `b : ℂ`, and
`lam : ℂ` with `Complex.exp lam = a`, the derivations
`D₁ = p(X_1) ∂_0` (LND), `D₂ = (b / a) ∂_1` (LND), and `D₃ = lam X_1 ∂_1` (semisimple)
all commute with `∂_0`, and `exp(D₁) * exp(D₂) * exp(D₃)` acts as `(X_0 + p(X_1), a X_1 + b)`
inside `Aut(ℂ[X_0, X_1])_{∂_0}`. -/
theorem pderiv_zero_factor_exp_apply (p : ℂ[X]) (a : ℂˣ) (b lam : ℂ)
    (hlam : Complex.exp lam = (a : ℂ)) :
    let D₀ : Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ) :=
      MvPolynomial.pderiv (0 : Fin 2)
    let D₁ : Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ) :=
      Polynomial.aeval (R := ℂ) (X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) p •
        MvPolynomial.pderiv (0 : Fin 2)
    let D₂ : Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ) :=
      (C (b / (a : ℂ)) : MvPolynomial (Fin 2) ℂ) • MvPolynomial.pderiv (1 : Fin 2)
    let D₃ : Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ) :=
      (C lam * X (1 : Fin 2)) • MvPolynomial.pderiv (1 : Fin 2)
    D₁.IsLocallyNilpotent ∧ D₂.IsLocallyNilpotent ∧ D₃.IsSemisimple ∧
      ⁅D₁, D₀⁆ = 0 ∧ ⁅D₂, D₀⁆ = 0 ∧ ⁅D₃, D₀⁆ = 0 ∧
      ∃ (h₁ : D₁.IsLocallyFinite) (h₂ : D₂.IsLocallyFinite) (h₃ : D₃.IsLocallyFinite),
        (D₁.exp h₁ * D₂.exp h₂ * D₃.exp h₃) (X 0) =
          X 0 + Polynomial.aeval (R := ℂ) (X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) p ∧
        (D₁.exp h₁ * D₂.exp h₂ * D₃.exp h₃) (X 1) = C (a : ℂ) * X 1 + C b ∧
        D₁.exp h₁ * D₂.exp h₂ * D₃.exp h₃ ∈ D₀.isotropySubgroup := by
  intro D₀ D₁ D₂ D₃
  have hln1 : D₁.IsLocallyNilpotent := isLocallyNilpotent_aeval_X_one_smul_pderiv_zero p
  have hln2 : D₂.IsLocallyNilpotent := by
    refine isLocallyNilpotent_of_iterate_two ?_ ?_
    · rw [Function.iterate_succ_apply', Function.iterate_one]
      simp [D₂, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    · rw [Function.iterate_succ_apply', Function.iterate_one]
      simp [D₂]
  have hss3 : D₃.IsSemisimple := by
    rw [show D₃ = linearDeriv 0 0 0 lam by
      refine MvPolynomial.derivation_ext fun i ↦ ?_
      fin_cases i <;> simp [D₃, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]]
    exact isSemisimple_diagLinearDeriv 0 lam
  have hcomm1 : ⁅D₁, D₀⁆ = 0 := by
    refine lie_eq_zero_of_generators ?_ ?_
    · have hp0 : D₀ (Polynomial.aeval (R := ℂ) (X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) p) =
          0 := by
        rw [Derivation.map_aeval]
        simp [D₀, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      simp [D₀, D₁, hp0]
    · simp [D₀, D₁, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  have hcomm2 : ⁅D₂, D₀⁆ = 0 := by
    refine lie_eq_zero_of_generators ?_ ?_
    · simp [D₀, D₂, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    · simp [D₀, D₂, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  have hcomm3 : ⁅D₃, D₀⁆ = 0 := by
    refine lie_eq_zero_of_generators ?_ ?_
    · simp [D₀, D₃, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    · simp [D₀, D₃, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  have h₁ : D₁.IsLocallyFinite := hln1.isLocallyFinite
  have h₂ : D₂.IsLocallyFinite := hln2.isLocallyFinite
  have h₃ : D₃.IsLocallyFinite := hss3.isLocallyFinite
  have hD₁X0 : D₁.exp h₁ (X 0) =
      X 0 + Polynomial.aeval (R := ℂ) (X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) p := by
    have h2' : (⇑D₁)^[2] (X (0 : Fin 2)) = 0 := by
      rw [Function.iterate_succ_apply', Function.iterate_one]
      simp [D₁]
    simpa [D₁] using exp_apply_of_iterate_two_eq_zero hln1 h2'
  have hD₁X1 : D₁.exp h₁ (X 1) = X 1 := by
    refine exp_apply_eq_self_of_apply_eq_zero h₁ ?_
    simp [D₁, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  have hD₂X0 : D₂.exp h₂ (X 0) = X 0 := by
    refine exp_apply_eq_self_of_apply_eq_zero h₂ ?_
    simp [D₂, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  have hD₂X1 : D₂.exp h₂ (X 1) = X 1 + C (b / (a : ℂ)) := by
    have h2' : (⇑D₂)^[2] (X (1 : Fin 2)) = 0 := by
      rw [Function.iterate_succ_apply', Function.iterate_one]
      simp [D₂]
    simpa [D₂] using exp_apply_of_iterate_two_eq_zero hln2 h2'
  have hD₃_eq : D₃ = linearDeriv 0 0 0 lam := by
    refine MvPolynomial.derivation_ext fun i ↦ ?_
    fin_cases i <;> simp [D₃, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  have hD₃_eval : D₃.exp h₃ (X 0) = X 0 ∧ D₃.exp h₃ (X 1) = C (a : ℂ) * X 1 := by
    have h3' := h₃
    rw [hD₃_eq] at h3'
    have haux := exp_diagLinearDeriv_aux 0 lam h3'
    rw [← exp_congr_deriv h₃ h3' hD₃_eq] at haux
    simpa [Complex.exp_zero, hlam] using haux
  have hx0 : (D₁.exp h₁ * D₂.exp h₂ * D₃.exp h₃) (X 0) =
      X 0 + Polynomial.aeval (R := ℂ) (X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) p := by
    change D₁.exp h₁ (D₂.exp h₂ (D₃.exp h₃ (X 0))) = _
    rw [hD₃_eval.1, hD₂X0, hD₁X0]
  have hx1 : (D₁.exp h₁ * D₂.exp h₂ * D₃.exp h₃) (X 1) = C (a : ℂ) * X 1 + C b := by
    change D₁.exp h₁ (D₂.exp h₂ (D₃.exp h₃ (X 1))) = _
    rw [hD₃_eval.2, map_mul, algEquiv_C_complex, hD₂X1, map_mul, algEquiv_C_complex, map_add,
      algEquiv_C_complex, hD₁X1, mul_add, ← C_mul, mul_div_cancel₀ _ a.ne_zero]
  have hmem : D₁.exp h₁ * D₂.exp h₂ * D₃.exp h₃ ∈ D₀.isotropySubgroup :=
    Subgroup.mul_mem _ (Subgroup.mul_mem _
      (mem_isotropySubgroup_exp_of_lie_eq_zero_paper h₁ hcomm1)
      (mem_isotropySubgroup_exp_of_lie_eq_zero_paper h₂ hcomm2))
      (mem_isotropySubgroup_exp_of_lie_eq_zero_paper h₃ hcomm3)
  exact ⟨hln1, hln2, hss3, hcomm1, hcomm2, hcomm3, h₁, h₂, h₃, hx0, hx1, hmem⟩

/-- **Example (L612–634, isotropy factorization)**: an automorphism `ρ` of `ℂ[X_0, X_1]` lies in
`Aut(ℂ[X_0, X_1])_{∂_0}` if and only if it factors as
`exp(p(X_1) ∂_0) * exp((b / a) ∂_1) * exp(lam X_1 ∂_1)` for some `p : ℂ[X]`, `a : ℂˣ`, `b : ℂ`,
and `lam : ℂ` with `Complex.exp lam = a`. -/
theorem mem_isotropySubgroup_pderiv_zero_iff_factor_exp
    (ρ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ) :
    ρ ∈ (MvPolynomial.pderiv (0 : Fin 2) :
      Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ)).isotropySubgroup ↔
      ∃ (p : ℂ[X]) (a : ℂˣ) (b lam : ℂ)
        (h₁ : (Polynomial.aeval (R := ℂ) (X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) p •
          MvPolynomial.pderiv (0 : Fin 2) :
          Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ)).IsLocallyFinite)
        (h₂ : ((C (b / (a : ℂ)) : MvPolynomial (Fin 2) ℂ) •
          (MvPolynomial.pderiv (1 : Fin 2) :
            Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ))).IsLocallyFinite)
        (h₃ : ((C lam * X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) •
          (MvPolynomial.pderiv (1 : Fin 2) :
            Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ))).IsLocallyFinite),
        Complex.exp lam = (a : ℂ) ∧
          ρ = (Polynomial.aeval (R := ℂ) (X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) p •
              (MvPolynomial.pderiv (0 : Fin 2) :
                Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ))).exp h₁ *
            ((C (b / (a : ℂ)) : MvPolynomial (Fin 2) ℂ) •
              (MvPolynomial.pderiv (1 : Fin 2) :
                Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ))).exp h₂ *
            ((C lam * X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) •
              (MvPolynomial.pderiv (1 : Fin 2) :
                Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ))).exp h₃ := by
  constructor
  · intro hρ
    have hρ' := (mem_isotropySubgroup_pderiv_zero_iff ρ).mp hρ
    rcases hρ' with ⟨a, b, p, hp0, hp1⟩
    have hlam : Complex.exp (Complex.log (a : ℂ)) = (a : ℂ) := Complex.exp_log a.ne_zero
    obtain ⟨_, _, _, _, _, _, h₁, h₂, h₃, hx0, hx1, _⟩ :=
      pderiv_zero_factor_exp_apply p a b (Complex.log (a : ℂ)) hlam
    let τ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
      (Polynomial.aeval (R := ℂ) (X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) p •
          (MvPolynomial.pderiv (0 : Fin 2) :
            Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ))).exp h₁ *
        ((C (b / (a : ℂ)) : MvPolynomial (Fin 2) ℂ) •
          (MvPolynomial.pderiv (1 : Fin 2) :
            Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ))).exp h₂ *
        ((C (Complex.log (a : ℂ)) * X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) •
          (MvPolynomial.pderiv (1 : Fin 2) :
            Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ))).exp h₃
    refine ⟨p, a, b, Complex.log (a : ℂ), h₁, h₂, h₃, hlam, ?_⟩
    apply AlgEquiv.ext
    intro q
    change ρ.toAlgHom q = τ.toAlgHom q
    refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun i ↦ ?_) q
    fin_cases i
    · exact hp0.trans hx0.symm
    · exact hp1.trans hx1.symm
  · rintro ⟨p, a, b, lam, h₁, h₂, h₃, hlam, rfl⟩
    obtain ⟨_, _, _, _, _, _, h₁', h₂', h₃', _, _, hmem⟩ :=
      pderiv_zero_factor_exp_apply p a b lam hlam
    exact hmem

end ConjugationAndCommutation

/-! ### 2. Isotropy equality criteria and semisimple obstruction -/

section EqualityAndObstruction

/-- **Proposition (`\ref{prop:LND-equality}`, L639–650)**: for every locally nilpotent
`ℂ`-derivation `D` on `B`, `Aut_ℂ(B)_D = Aut_ℂ(B)_{exp(D)}`. -/
theorem isotropySubgroup_exp_eq_of_isLocallyNilpotent_paper
    {B : Type*} [CommRing B] [Algebra ℂ B] (D : Derivation ℂ B B)
    (hD : D.IsLocallyNilpotent) :
    D.isotropySubgroup = (D.exp hD.isLocallyFinite).isotropySubgroup :=
  Derivation.isotropySubgroup_exp_eq_of_isLocallyNilpotent hD

/-- **Example (`\ref{ex:semisimple-diff}`, L654)**: the derivation
`D = (2πi X_0) ∂_0` on `ℂ[X_0, X_1]` is semisimple (hence locally finite). -/
theorem twoPiIXDeriv_isSemisimple :
    let D : Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ) :=
      (C (2 * Real.pi * Complex.I) * X (0 : Fin 2)) • MvPolynomial.pderiv (0 : Fin 2)
    D.IsSemisimple := by
  intro D
  have hD_eq : D = linearDeriv (2 * Real.pi * Complex.I) 0 0 0 := by
    refine MvPolynomial.derivation_ext fun i ↦ ?_
    fin_cases i <;> simp [D, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  rw [hD_eq]
  exact isSemisimple_diagLinearDeriv (2 * Real.pi * Complex.I) 0

/-- **Example (`\ref{ex:semisimple-diff}`, L656–657)**: for `D = (2πi X_0) ∂_0`,
`exp(D) = 1` and `(exp(D)).isotropySubgroup = ⊤`. -/
theorem exp_twoPiIXDeriv_eq_one :
    let D : Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ) :=
      (C (2 * Real.pi * Complex.I) * X (0 : Fin 2)) • MvPolynomial.pderiv (0 : Fin 2)
    ∀ hD : D.IsLocallyFinite, D.exp hD = 1 ∧ (D.exp hD).isotropySubgroup = ⊤ := by
  intro D hD
  have hD_eq : D = linearDeriv (2 * Real.pi * Complex.I) 0 0 0 := by
    refine MvPolynomial.derivation_ext fun i ↦ ?_
    fin_cases i <;> simp [D, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  have hD' := hD
  rw [hD_eq] at hD'
  have haux := exp_diagLinearDeriv_aux (2 * Real.pi * Complex.I) 0 hD'
  rw [← exp_congr_deriv hD hD' hD_eq, Complex.exp_two_pi_mul_I, Complex.exp_zero, C_1, one_mul,
    one_mul] at haux
  have hexp1 : D.exp hD = 1 := by
    apply AlgEquiv.ext
    intro q
    change (D.exp hD).toAlgHom q =
      (1 : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ).toAlgHom q
    refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun i ↦ ?_) q
    fin_cases i
    · exact haux.1
    · exact haux.2
  refine ⟨hexp1, ?_⟩
  ext ρ
  simp [hexp1, AlgEquiv.mem_isotropySubgroup_iff]

/-- **Example (`\ref{ex:semisimple-diff}`, L659–675)**: full characterization of the isotropy
group of `D = (2πi X_0) ∂_0` on `ℂ[X_0, X_1]`:
`Aut(ℂ[X_0, X_1])_D = { (c X_0, a X_1 + b) | c, a ∈ ℂˣ, b ∈ ℂ }`. -/
theorem mem_isotropySubgroup_twoPiIXDeriv_iff
    (ρ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ) :
    let D : Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ) :=
      (C (2 * Real.pi * Complex.I) * X (0 : Fin 2)) • MvPolynomial.pderiv (0 : Fin 2)
    ρ ∈ D.isotropySubgroup ↔
      ∃ (c a : ℂˣ) (b : ℂ),
        ρ (X 0) = C (c : ℂ) * X 0 ∧ ρ (X 1) = C (a : ℂ) * X 1 + C b := by
  intro D
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hDX0 : D (X 0) = C (2 * Real.pi * Complex.I) * X 0 := by
    simp [D]
  have hDX1 : D (X 1) = 0 := by
    simp [D, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  constructor
  · intro hρ
    rw [mem_isotropy_iff_generators, hDX0, hDX1, map_mul, algEquiv_C_complex, map_zero] at hρ
    rcases hρ with ⟨h0, h1⟩
    have hpd1 : pderiv (0 : Fin 2) (ρ (X 1)) = 0 := by
      have hmul : (C (2 * Real.pi * Complex.I) * X (0 : Fin 2)) * pderiv (0 : Fin 2) (ρ (X 1)) =
          0 := by
        simpa [D] using h1.symm
      exact (mul_eq_zero.mp hmul).resolve_left
        (mul_ne_zero (C_ne_zero.mpr hpi) (X_ne_zero 0))
    obtain ⟨h, hh⟩ := MvPolynomial.PlaneAutomorphism.exists_aeval_X_one_of_pderiv_zero_eq_zero hpd1
    have hX0pd : X (0 : Fin 2) * pderiv (0 : Fin 2) (ρ (X 0)) = ρ (X 0) := by
      have hmul : C (2 * Real.pi * Complex.I) *
          (X (0 : Fin 2) * pderiv (0 : Fin 2) (ρ (X 0)) - ρ (X 0)) = 0 := by
        change C (2 * Real.pi * Complex.I) * ρ (X 0) =
          (C (2 * Real.pi * Complex.I) * X (0 : Fin 2)) * pderiv (0 : Fin 2) (ρ (X 0)) at h0
        linear_combination -h0
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (C_ne_zero.mpr hpi))
    let Q0 := bivarEquiv ℂ (ρ (X 0))
    let g : ℂ[X] := ∑ k ∈ Q0.support, Polynomial.C ((Q0.coeff k).coeff 1) * Polynomial.X ^ k
    have hg : ρ (X 0) = X 0 * Polynomial.aeval (R := ℂ) (X (1 : Fin 2)) g := by
      have hcoeff_X0 :
          ∀ k : ℕ, Q0.coeff k = Polynomial.C ((Q0.coeff k).coeff 1) * Polynomial.X := by
        intro k
        have hode : Polynomial.X * (Q0.coeff k).derivative = Q0.coeff k := by
          have hc := congrArg (fun R : (ℂ[X])[X] ↦ R.coeff k) (congrArg (bivarEquiv ℂ) hX0pd)
          rw [map_mul, bivarEquiv_X_zero, Polynomial.coeff_C_mul,
            coeff_bivarEquiv_pderiv_zero] at hc
          exact hc
        obtain ⟨ck, hck⟩ := eq_C_mul_X_of_X_mul_derivative_eq hode
        rw [hck]
        simp
      apply (bivarEquiv ℂ).injective
      rw [map_mul, bivarEquiv_X_zero, ← Polynomial.aeval_algHom_apply, bivarEquiv_X_one]
      refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
      rw [Polynomial.coeff_C_mul]
      change Q0.coeff k = _
      rw [hcoeff_X0 k]
      simp only [g, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        show ∀ r : ℂ, algebraMap ℂ (ℂ[X])[X] r = Polynomial.C (Polynomial.C r) from fun _ ↦ rfl,
        Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      simp_rw [eq_comm (a := k)]
      rw [Finset.sum_ite_eq']
      split_ifs with hk
      · ring
      · rw [Polynomial.notMem_support_iff.mp hk]
        simp
    obtain ⟨u, hu0, hJ⟩ := MvPolynomial.PlaneAutomorphism.exists_jacobian_eq_C_ne_zero ρ
    have hpd0_g : pderiv (0 : Fin 2)
        (Polynomial.aeval (R := ℂ) (X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) g) = 0 := by
      rw [Derivation.map_aeval, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), smul_zero]
    have hpd0_h : pderiv (0 : Fin 2)
        (Polynomial.aeval (R := ℂ) (X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) h) = 0 := by
      rw [Derivation.map_aeval, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), smul_zero]
    have hJ_eval : MvPolynomial.PlaneAutomorphism.jacobian (ρ (X 0)) (ρ (X 1)) =
        Polynomial.aeval (R := ℂ) (X (1 : Fin 2)) (g * h.derivative) := by
      change pderiv (0 : Fin 2) (ρ (X 0)) * pderiv (1 : Fin 2) (ρ (X 1)) -
          pderiv (1 : Fin 2) (ρ (X 0)) * pderiv (0 : Fin 2) (ρ (X 1)) = _
      rw [hg, hh, Derivation.leibniz, pderiv_X_self,
        smul_eq_mul, smul_eq_mul, mul_one, hpd0_g, mul_zero, zero_add, hpd0_h, mul_zero,
        sub_zero, Derivation.map_aeval, pderiv_X_self, smul_eq_mul, mul_one, map_mul]
    rw [hJ_eval, show C u = Polynomial.aeval (R := ℂ) (X (1 : Fin 2)) (Polynomial.C u) by simp]
      at hJ
    have hpoly : g * h.derivative = Polynomial.C u :=
      MvPolynomial.PlaneAutomorphism.aeval_X_one_injective hJ
    have hg0 : g ≠ 0 :=
      fun hz ↦ hu0 (by simpa [hz] using (congrArg (fun p : ℂ[X] ↦ p.coeff 0) hpoly).symm)
    have hhd0 : h.derivative ≠ 0 :=
      fun hz ↦ hu0 (by simpa [hz] using (congrArg (fun p : ℂ[X] ↦ p.coeff 0) hpoly).symm)
    have hdeg_sum : g.natDegree + h.derivative.natDegree = 0 := by
      rw [← Polynomial.natDegree_mul hg0 hhd0, hpoly, Polynomial.natDegree_C]
    have hg_deg : g.natDegree = 0 := by omega
    have hhd_deg : h.derivative.natDegree = 0 := by omega
    obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hg_deg
    obtain ⟨a, ha⟩ := Polynomial.natDegree_eq_zero.mp hhd_deg
    have hc0 : c ≠ 0 := fun hz ↦ hg0 (by rw [← hc, hz, Polynomial.C_0])
    have ha0 : a ≠ 0 := fun hz ↦ hhd0 (by rw [← ha, hz, Polynomial.C_0])
    have hh_deg : h.natDegree ≤ 1 := by
      have hd : h.derivative.natDegree = 0 := hhd_deg
      have hsub : h.natDegree - 1 ≤ 0 := by
        rw [← Polynomial.natDegree_derivative]
        exact hd.le
      omega
    have hh_lin : h = Polynomial.C a * Polynomial.X + Polynomial.C (h.coeff 0) := by
      ext k
      rcases k with _ | _ | k
      · simp
      · have hck := congrArg (fun q : ℂ[X] ↦ q.coeff 0) ha
        simp only [Polynomial.coeff_derivative, Nat.cast_zero, zero_add, mul_one,
          Polynomial.coeff_C, ↓reduceIte] at hck
        simp [hck]
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : h.natDegree < k + 2)]
    refine ⟨Units.mk0 c hc0, Units.mk0 a ha0, h.coeff 0, ?_, ?_⟩
    · rw [hg, ← hc]
      simp [mul_comm]
    · rw [hh, hh_lin]
      simp
  · rintro ⟨c, a, b, h0, h1⟩
    rw [mem_isotropy_iff_generators, hDX0, hDX1, map_mul, algEquiv_C_complex, map_zero, h0, h1]
    refine ⟨?_, ?_⟩
    · rw [Derivation.leibniz, deriv_C_eq_zero_complex, smul_zero, add_zero, smul_eq_mul, hDX0]
      ring
    · rw [map_add, Derivation.leibniz, deriv_C_eq_zero_complex, smul_zero, add_zero, smul_eq_mul,
        deriv_C_eq_zero_complex, hDX1, mul_zero, add_zero]

/-- **Example (`\ref{ex:semisimple-diff}`, L672–677)**: strict containment
`Aut_ℂ(ℂ[X_0, X_1])_D < Aut_ℂ(ℂ[X_0, X_1])_{exp(D)}` for `D = (2πi X_0) ∂_0`. -/
theorem isotropySubgroup_lt_isotropySubgroup_exp_twoPiIXDeriv :
    let D : Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ) :=
      (C (2 * Real.pi * Complex.I) * X (0 : Fin 2)) • MvPolynomial.pderiv (0 : Fin 2)
    ∀ hD : D.IsLocallyFinite, D.isotropySubgroup < (D.exp hD).isotropySubgroup := by
  intro D hD
  refine lt_of_le_of_ne (Derivation.isotropySubgroup_le_isotropySubgroup_exp D hD) ?_
  intro heq
  let sw : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1)
  have htop := (exp_twoPiIXDeriv_eq_one hD).2
  have hsw_mem : sw ∈ (D.exp hD).isotropySubgroup := by
    rw [htop]
    exact Subgroup.mem_top sw
  have hsw_mem' : sw ∈ D.isotropySubgroup := heq ▸ hsw_mem
  have hsw'' := (mem_isotropySubgroup_twoPiIXDeriv_iff sw).mp hsw_mem'
  rcases hsw'' with ⟨c, _, _, h0, _⟩
  have hsw0 : sw (X 0) = X 1 := by simp [sw]
  rw [hsw0] at h0
  have hc := congrArg (fun p : MvPolynomial (Fin 2) ℂ ↦ p.coeff (Finsupp.single 1 1)) h0
  have hne : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (1 : Fin 2) 1 := fun h ↦ by
    have := DFunLike.congr_fun h 0
    simp at this
  simp [coeff_C_mul, coeff_X, hne] at hc

/-- **Proposition (`\ref{prop:criterion-equality}`, L688–696)**: for any commutative `ℂ`-algebra
`B`, if `D ∈ LFD(B)` has all orbit eigenvalues of `D_s` in a subset `Ω ⊆ ℂ` on which `Complex.exp`
is injective, then `Aut_ℂ(B)_D = Aut_ℂ(B)_{exp(D)}`. -/
theorem isotropySubgroup_exp_eq_of_injOn_paper
    {B : Type*} [CommRing B] [Algebra ℂ B]
    (D : Derivation ℂ B B) (hD : D.IsLocallyFinite) {Ω : Set ℂ}
    (hΩ : ∀ b : B, ∀ μ : ℂ, Module.End.HasEigenvalue
      ((D.lfSemisimplePart hD).toLinearMap.restrict
        (fun (_ : B) (hx : _ ∈ D.orbitSubmodule b) ↦
          Derivation.mem_orbitSubmodule_lfSemisimplePart hD hx)) μ → μ ∈ Ω)
    (hinj : Set.InjOn Complex.exp Ω) :
    D.isotropySubgroup = (D.exp hD).isotropySubgroup :=
  Derivation.isotropySubgroup_exp_eq_of_injOn hD hΩ hinj

/-- **Remark (L714–718)**: for any `D ∈ LFD(B)` with Jordan decomposition `D = D_s + D_n`,
`exp(D) = exp(D_s) * exp(D_n)` via `[D_s, D_n] = 0`. -/
theorem exp_eq_exp_lfSemisimplePart_mul_exp_lfNilpotentPart
    {B : Type*} [CommRing B] [Algebra ℂ B] (D : Derivation ℂ B B) (hD : D.IsLocallyFinite) :
    D.exp hD =
      (D.lfSemisimplePart hD).exp (D.isLocallySemisimple_lfSemisimplePart hD).1 *
        (D.lfNilpotentPart hD).exp
          (D.isLocallyNilpotent_lfNilpotentPart hD).isLocallyFinite := by
  have hadd := Derivation.exp_add_of_lie_eq_zero
    (D.isLocallySemisimple_lfSemisimplePart hD).1
    (D.isLocallyNilpotent_lfNilpotentPart hD).isLocallyFinite
    (D.lie_lfSemisimplePart_lfNilpotentPart hD)
  rw [← hadd]
  exact exp_congr_deriv hD _ (D.lfSemisimplePart_add_lfNilpotentPart hD).symm

/-- For any derivation `D` and `a ∈ ker(D)`, the scaled derivation `a • D` commutes with `D`. -/
theorem lie_smul_eq_zero_of_mem_kerSubalgebra {R B : Type*} [CommRing R] [CommRing B]
    [Algebra R B] (D : Derivation R B B) {a : B} (ha : a ∈ D.kerSubalgebra) :
    ⁅a • D, D⁆ = 0 := by
  ext x
  rw [Derivation.commutator_apply, zero_apply, sub_eq_zero]
  change a * D (D x) = D (a * D x)
  rw [D.map_mul_of_mem_kerSubalgebra_left ha]

/-- **Corollary (`\ref{cor:ker-subgroup}`, L721–724)**: for any commutative `ℂ`-algebra `B` and
`D ∈ LND(B)`, the kernel exponential subgroup `{exp(a • D) | a ∈ ker(D)}` is contained in
`Aut_ℂ(B)_D`. -/
theorem kerExpSubgroup_le_isotropySubgroup_paper
    {B : Type*} [CommRing B] [Algebra ℂ B]
    (D : Derivation ℂ B B) (hD : D.IsLocallyNilpotent) :
    D.kerExpSubgroup hD ≤ D.isotropySubgroup :=
  Derivation.kerExpSubgroup_le_isotropySubgroup hD

/-- **Example (L726–728)**: `D = f(X_0) ∂_1` on `ℂ[X_0, X_1]` is locally nilpotent,
`exp(D)` sends `(X_0, X_1) ↦ (X_0, X_1 + f(X_0))`, and
`Aut(ℂ[X_0, X_1])_D = Aut(ℂ[X_0, X_1])_{exp(D)}`. -/
theorem shearDeriv_isotropySubgroup_exp_eq (f : ℂ[X]) :
    let D : Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ) :=
      Polynomial.aeval (R := ℂ) (X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) f •
        MvPolynomial.pderiv (1 : Fin 2)
    D.IsLocallyNilpotent ∧
      ∀ hD : D.IsLocallyFinite,
        D.exp hD (X 0) = X 0 ∧
          D.exp hD (X 1) =
            X 1 + Polynomial.aeval (R := ℂ) (X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) f ∧
          D.isotropySubgroup = (D.exp hD).isotropySubgroup := by
  intro D
  have hln : D.IsLocallyNilpotent := isLocallyNilpotent_aeval_X_zero_smul_pderiv_one f
  refine ⟨hln, fun hD ↦ ?_⟩
  have hD0 : D (X 0) = 0 := by
    simp [D, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  have hD1 : D (X 1) =
      Polynomial.aeval (R := ℂ) (X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) f := by
    simp [D]
  have h2 : (⇑D)^[2] (X (1 : Fin 2)) = 0 := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hD1, Derivation.map_aeval, hD0,
      smul_zero]
  have hx0 : D.exp hD (X 0) = X 0 := exp_apply_eq_self_of_apply_eq_zero hD hD0
  have hx1 : D.exp hD (X 1) =
      X 1 + Polynomial.aeval (R := ℂ) (X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) f := by
    rw [exp_congr_deriv hD hln.isLocallyFinite rfl, exp_apply_of_iterate_two_eq_zero hln h2, hD1]
  have heq : D.isotropySubgroup = (D.exp hD).isotropySubgroup := by
    rw [exp_congr_deriv hD hln.isLocallyFinite rfl]
    exact isotropySubgroup_exp_eq_of_isLocallyNilpotent_paper D hln
  exact ⟨hx0, hx1, heq⟩

end EqualityAndObstruction

/-! ### 3. Explicit normal-form exponentials and linear Jordan forms (`Remark \ref{rem:Jordan}`) -/

section NormalFormExponentials

/-- Nonzero complex exponential `Complex.exp u` viewed in `ℂˣ`. -/
@[expose] noncomputable def expUnit (u : ℂ) : ℂˣ :=
  Units.mk0 (Complex.exp u) (Complex.exp_ne_zero u)

theorem expUnit_def (u : ℂ) :
    expUnit u = Units.mk0 (Complex.exp u) (Complex.exp_ne_zero u) := rfl

@[simp]
theorem coe_expUnit (u : ℂ) : (expUnit u : ℂ) = Complex.exp u := rfl

/-- The shear derivation `f(X_0) ∂_1` on `ℂ[X_0, X_1]` is locally nilpotent (hence locally
finite). -/
theorem isLocallyNilpotent_shearDeriv (f : ℂ[X]) :
    (Polynomial.aeval (R := ℂ) (X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) f •
      MvPolynomial.pderiv (1 : Fin 2) :
      Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ)).IsLocallyNilpotent :=
  isLocallyNilpotent_aeval_X_zero_smul_pderiv_one f

/-- Explicit exponential of a shear derivation: `exp(f(X_0) ∂_1) = (X_0, X_1 + f(X_0))`. -/
theorem exp_shearDeriv (f : ℂ[X]) :
    let D : Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ) :=
      Polynomial.aeval (R := ℂ) (X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) f •
        MvPolynomial.pderiv (1 : Fin 2)
    ∀ hD : D.IsLocallyFinite,
      D.exp hD (X 0) = X 0 ∧
        D.exp hD (X 1) =
          X 1 + Polynomial.aeval (R := ℂ) (X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) f := by
  intro D hD
  have hres := (shearDeriv_isotropySubgroup_exp_eq f).2 hD
  exact ⟨hres.1, hres.2.1⟩

/-- The shift-scale derivation `∂_0 + b X_1 ∂_1` on `ℂ[X_0, X_1]` is locally finite. -/
theorem isLocallyFinite_shiftScaleDeriv (b : ℂ) :
    (MvPolynomial.pderiv (0 : Fin 2) +
      (C b * X (1 : Fin 2)) • MvPolynomial.pderiv (1 : Fin 2) :
      Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ)).IsLocallyFinite := by
  let D₁ : Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ) :=
    MvPolynomial.pderiv (0 : Fin 2)
  let D₂ : Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ) :=
    (C b * X (1 : Fin 2)) • MvPolynomial.pderiv (1 : Fin 2)
  have hcomm : ⁅D₁, D₂⁆ = 0 := by
    refine lie_eq_zero_of_generators ?_ ?_
    · simp [D₁, D₂, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    · simp [D₁, D₂, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  have h1 : D₁.IsLocallyFinite :=
    (Derivation.isLocallyNilpotent_pderiv ℂ (0 : Fin 2)).isLocallyFinite
  have h2 : D₂.IsLocallyFinite := by
    have heq : D₂ = linearDeriv 0 0 0 b := by
      refine MvPolynomial.derivation_ext fun i ↦ ?_
      fin_cases i <;> simp [D₂, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    rw [heq]
    exact (isSemisimple_diagLinearDeriv 0 b).isLocallyFinite
  exact h1.add_of_commute h2 hcomm

/-- Explicit exponential of the shift-scale derivation:
`exp(∂_0 + b X_1 ∂_1) = (X_0 + 1, exp(b) X_1)`. -/
theorem exp_shiftScaleDeriv (b : ℂ) :
    let D : Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ) :=
      MvPolynomial.pderiv (0 : Fin 2) +
        (C b * X (1 : Fin 2)) • MvPolynomial.pderiv (1 : Fin 2)
    ∀ hD : D.IsLocallyFinite,
      D.exp hD (X 0) = X 0 + 1 ∧ D.exp hD (X 1) = C (Complex.exp b) * X 1 := by
  intro D hD
  let D₁ : Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ) :=
    MvPolynomial.pderiv (0 : Fin 2)
  let D₂ : Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ) :=
    linearDeriv 0 0 0 b
  have hsum : D₁ + D₂ = D := by
    refine MvPolynomial.derivation_ext fun i ↦ ?_
    fin_cases i <;> simp [D, D₁, D₂, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
      pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  have hcomm : ⁅D₁, D₂⁆ = 0 := by
    refine lie_eq_zero_of_generators ?_ ?_
    · simp [D₁, D₂]
    · simp [D₁, D₂, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  have hln1 : D₁.IsLocallyNilpotent := Derivation.isLocallyNilpotent_pderiv ℂ (0 : Fin 2)
  have h1 : D₁.IsLocallyFinite := hln1.isLocallyFinite
  have h2 : D₂.IsLocallyFinite := (isSemisimple_diagLinearDeriv 0 b).isLocallyFinite
  have hexp : D.exp hD = D₁.exp h1 * D₂.exp h2 := by
    rw [exp_congr_deriv hD (h1.add_of_commute h2 hcomm) hsum.symm]
    exact Derivation.exp_add_of_lie_eq_zero h1 h2 hcomm
  have hD₁X0 : D₁.exp h1 (X 0) = X 0 + 1 := by
    have h2' : (⇑D₁)^[2] (X (0 : Fin 2)) = 0 := by
      rw [Function.iterate_succ_apply', Function.iterate_one]
      simp [D₁]
    simpa [D₁] using exp_apply_of_iterate_two_eq_zero hln1 h2'
  have hD₁X1 : D₁.exp h1 (X 1) = X 1 := by
    refine exp_apply_eq_self_of_apply_eq_zero h1 ?_
    simp [D₁, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  have hD₂ : D₂.exp h2 (X 0) = X 0 ∧ D₂.exp h2 (X 1) = C (Complex.exp b) * X 1 := by
    have haux := exp_diagLinearDeriv_aux 0 b h2
    simpa [Complex.exp_zero] using haux
  rw [hexp]
  constructor
  · change D₁.exp h1 (D₂.exp h2 (X 0)) = X 0 + 1
    rw [hD₂.1, hD₁X0]
  · change D₁.exp h1 (D₂.exp h2 (X 1)) = C (Complex.exp b) * X 1
    rw [hD₂.2, map_mul, algEquiv_C_complex, hD₁X1]

/-- The power-shear derivation `a X_0 ∂_0 + (a m X_1 + X_0^m) ∂_1` on `ℂ[X_0, X_1]` is locally
finite for every `a : ℂ` and `m : ℕ`. -/
theorem isLocallyFinite_powerShearDeriv (a : ℂ) (m : ℕ) :
    ((C a * X (0 : Fin 2)) • MvPolynomial.pderiv (0 : Fin 2) +
      (C (a * (m : ℂ)) * X (1 : Fin 2) + X (0 : Fin 2) ^ m) •
        MvPolynomial.pderiv (1 : Fin 2) :
      Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ)).IsLocallyFinite := by
  let Ds : Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ) :=
    linearDeriv a 0 0 (a * (m : ℂ))
  let Dn : Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ) :=
    (X (0 : Fin 2) ^ m : MvPolynomial (Fin 2) ℂ) • MvPolynomial.pderiv (1 : Fin 2)
  have hsum : Ds + Dn =
      (C a * X (0 : Fin 2)) • MvPolynomial.pderiv (0 : Fin 2) +
        (C (a * (m : ℂ)) * X (1 : Fin 2) + X (0 : Fin 2) ^ m) •
          MvPolynomial.pderiv (1 : Fin 2) := by
    refine MvPolynomial.derivation_ext fun i ↦ ?_
    fin_cases i <;> simp [Ds, Dn, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
      pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  have hcomm : ⁅Ds, Dn⁆ = 0 := by
    refine lie_eq_zero_of_generators ?_ ?_
    · simp [Ds, Dn, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    · have hDn1 : Dn (X 1) = X 0 ^ m := by simp [Dn]
      have hDs1 : Ds (X 1) = C (a * (m : ℂ)) * X 1 := by simp [Ds]
      rw [hDn1, hDs1, Derivation.leibniz, deriv_C_eq_zero_complex, smul_zero, add_zero,
        smul_eq_mul, hDn1, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul,
        linearDeriv_X_zero, C_0, zero_mul, add_zero]
      rcases m with _ | m
      · simp
      · have hpow : X (0 : Fin 2) ^ m * (C a * X (0 : Fin 2)) = C a * X (0 : Fin 2) ^ (m + 1) := by
          calc X (0 : Fin 2) ^ m * (C a * X (0 : Fin 2)) =
                C a * (X (0 : Fin 2) ^ m * X (0 : Fin 2)) := by ring
            _ = C a * X (0 : Fin 2) ^ (m + 1) := by rw [← pow_succ]
        rw [Nat.add_sub_cancel, hpow, C_mul, map_natCast (C : ℂ →+* MvPolynomial (Fin 2) ℂ)]
        ring
  have hs : Ds.IsLocallyFinite := (isSemisimple_diagLinearDeriv a (a * (m : ℂ))).isLocallyFinite
  have hn : Dn.IsLocallyFinite := by
    have heq : Dn = Polynomial.aeval (R := ℂ) (X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ)
        (Polynomial.X ^ m) • MvPolynomial.pderiv (1 : Fin 2) := by
      simp [Dn]
    rw [heq]
    exact (isLocallyNilpotent_aeval_X_zero_smul_pderiv_one _).isLocallyFinite
  rw [← hsum]
  exact hs.add_of_commute hn hcomm

/-- Explicit exponential of the power-shear derivation:
`exp(a X_0 ∂_0 + (a m X_1 + X_0^m) ∂_1) = (exp(a) X_0, exp(a m) X_1 + exp(a m) X_0^m)`. -/
theorem exp_powerShearDeriv (a : ℂ) (m : ℕ) :
    let D : Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ) :=
      (C a * X (0 : Fin 2)) • MvPolynomial.pderiv (0 : Fin 2) +
        (C (a * (m : ℂ)) * X (1 : Fin 2) + X (0 : Fin 2) ^ m) •
          MvPolynomial.pderiv (1 : Fin 2)
    ∀ hD : D.IsLocallyFinite,
      D.exp hD (X 0) = C (Complex.exp a) * X 0 ∧
        D.exp hD (X 1) =
          C (Complex.exp (a * (m : ℂ))) * X 1 +
            C (Complex.exp (a * (m : ℂ))) * X (0 : Fin 2) ^ m := by
  intro D hD
  let Ds : Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ) :=
    linearDeriv a 0 0 (a * (m : ℂ))
  let Dn : Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ) :=
    (X (0 : Fin 2) ^ m : MvPolynomial (Fin 2) ℂ) • MvPolynomial.pderiv (1 : Fin 2)
  have hsum : Ds + Dn = D := by
    refine MvPolynomial.derivation_ext fun i ↦ ?_
    fin_cases i <;> simp [D, Ds, Dn, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
      pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  have hcomm : ⁅Ds, Dn⁆ = 0 := by
    refine lie_eq_zero_of_generators ?_ ?_
    · simp [Ds, Dn, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    · have hDn1 : Dn (X 1) = X 0 ^ m := by simp [Dn]
      have hDs1 : Ds (X 1) = C (a * (m : ℂ)) * X 1 := by simp [Ds]
      rw [hDn1, hDs1, Derivation.leibniz, deriv_C_eq_zero_complex, smul_zero, add_zero,
        smul_eq_mul, hDn1, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul,
        linearDeriv_X_zero, C_0, zero_mul, add_zero]
      rcases m with _ | m
      · simp
      · have hpow : X (0 : Fin 2) ^ m * (C a * X (0 : Fin 2)) = C a * X (0 : Fin 2) ^ (m + 1) := by
          calc X (0 : Fin 2) ^ m * (C a * X (0 : Fin 2)) =
                C a * (X (0 : Fin 2) ^ m * X (0 : Fin 2)) := by ring
            _ = C a * X (0 : Fin 2) ^ (m + 1) := by rw [← pow_succ]
        rw [Nat.add_sub_cancel, hpow, C_mul, map_natCast (C : ℂ →+* MvPolynomial (Fin 2) ℂ)]
        ring
  have hs : Ds.IsLocallyFinite := (isSemisimple_diagLinearDeriv a (a * (m : ℂ))).isLocallyFinite
  have hn_eq : Dn = Polynomial.aeval (R := ℂ) (X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ)
      (Polynomial.X ^ m) • MvPolynomial.pderiv (1 : Fin 2) := by
    simp [Dn]
  have hn_ln : Dn.IsLocallyNilpotent := by
    rw [hn_eq]
    exact isLocallyNilpotent_aeval_X_zero_smul_pderiv_one _
  have hn : Dn.IsLocallyFinite := hn_ln.isLocallyFinite
  have hexp : D.exp hD = Ds.exp hs * Dn.exp hn := by
    rw [exp_congr_deriv hD (hs.add_of_commute hn hcomm) hsum.symm]
    exact Derivation.exp_add_of_lie_eq_zero hs hn hcomm
  have hDn_eval : Dn.exp hn (X 0) = X 0 ∧ Dn.exp hn (X 1) = X 1 + X (0 : Fin 2) ^ m := by
    have hn' := hn
    rw [hn_eq] at hn'
    have hsh := exp_shearDeriv (Polynomial.X ^ m) hn'
    rw [← exp_congr_deriv hn hn' hn_eq] at hsh
    simpa using hsh
  have hDs_eval := exp_diagLinearDeriv_aux a (a * (m : ℂ)) hs
  have hpow_exp : Complex.exp a ^ m = Complex.exp (a * (m : ℂ)) := by
    rw [← Complex.exp_nat_mul, mul_comm]
  rw [hexp]
  constructor
  · change Ds.exp hs (Dn.exp hn (X 0)) = C (Complex.exp a) * X 0
    rw [hDn_eval.1, hDs_eval.1]
  · change Ds.exp hs (Dn.exp hn (X 1)) = _
    rw [hDn_eval.2, map_add, map_pow, hDs_eval.1, hDs_eval.2, mul_pow, ← C_pow, hpow_exp]

/-- Every diagonal linear derivation `u X_0 ∂_0 + v X_1 ∂_1` on `ℂ[X_0, X_1]` is locally finite. -/
theorem isLocallyFinite_diagLinearDeriv (u v : ℂ) :
    (linearDeriv u 0 0 v).IsLocallyFinite :=
  (isSemisimple_diagLinearDeriv u v).isLocallyFinite

/-- Exponential of a diagonal linear derivation as `MvPolynomial.diagAut`. -/
theorem exp_diagLinearDeriv_eq_diagAut (u v : ℂ)
    (hD : (linearDeriv u 0 0 v).IsLocallyFinite) :
    (linearDeriv u 0 0 v).exp hD = MvPolynomial.diagAut (expUnit u) (expUnit v) := by
  have haux := exp_diagLinearDeriv_aux u v hD
  apply AlgEquiv.ext
  intro q
  change ((linearDeriv u 0 0 v).exp hD).toAlgHom q =
    (MvPolynomial.diagAut (expUnit u) (expUnit v)).toAlgHom q
  refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun i ↦ ?_) q
  fin_cases i
  · simpa [diagAut_X_zero] using haux.1
  · simpa [diagAut_X_one] using haux.2

/-- Explicit generator action of `exp(u X_0 ∂_0 + v X_1 ∂_1)`. -/
theorem exp_diagLinearDeriv (u v : ℂ) (hD : (linearDeriv u 0 0 v).IsLocallyFinite) :
    (linearDeriv u 0 0 v).exp hD (X 0) = C (Complex.exp u) * X 0 ∧
      (linearDeriv u 0 0 v).exp hD (X 1) = C (Complex.exp v) * X 1 :=
  exp_diagLinearDeriv_aux u v hD

/-- Every upper Jordan block derivation `(u X_0 + X_1) ∂_0 + u X_1 ∂_1` on `ℂ[X_0, X_1]` is
locally finite. -/
theorem isLocallyFinite_jordanLinearDeriv (u : ℂ) :
    (linearDeriv u 1 0 u).IsLocallyFinite := by
  let Ds : Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ) :=
    linearDeriv u 0 0 u
  let Dn : Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ) :=
    (X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) • MvPolynomial.pderiv (0 : Fin 2)
  have hsum : Ds + Dn = linearDeriv u 1 0 u := by
    refine MvPolynomial.derivation_ext fun i ↦ ?_
    fin_cases i <;> simp [Ds, Dn, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  have hcomm : ⁅Ds, Dn⁆ = 0 := by
    refine lie_eq_zero_of_generators ?_ ?_
    · simp [Ds, Dn, mul_comm]
    · simp [Ds, Dn, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  have hs : Ds.IsLocallyFinite := isLocallyFinite_diagLinearDeriv u u
  have hn : Dn.IsLocallyFinite := by
    have heq : Dn = Polynomial.aeval (R := ℂ) (X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ)
        Polynomial.X • MvPolynomial.pderiv (0 : Fin 2) := by
      simp [Dn]
    rw [heq]
    exact (isLocallyNilpotent_aeval_X_one_smul_pderiv_zero Polynomial.X).isLocallyFinite
  rw [← hsum]
  exact hs.add_of_commute hn hcomm

/-- Explicit exponential of an upper Jordan block derivation:
`exp((u X_0 + X_1) ∂_0 + u X_1 ∂_1) = (exp(u)(X_0 + X_1), exp(u) X_1)`. -/
theorem exp_jordanLinearDeriv (u : ℂ) (hD : (linearDeriv u 1 0 u).IsLocallyFinite) :
    (linearDeriv u 1 0 u).exp hD (X 0) = C (Complex.exp u) * (X 0 + X 1) ∧
      (linearDeriv u 1 0 u).exp hD (X 1) = C (Complex.exp u) * X 1 := by
  let Ds : Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ) :=
    linearDeriv u 0 0 u
  let Dn : Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ) :=
    (X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) • MvPolynomial.pderiv (0 : Fin 2)
  have hsum : Ds + Dn = linearDeriv u 1 0 u := by
    refine MvPolynomial.derivation_ext fun i ↦ ?_
    fin_cases i <;> simp [Ds, Dn, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  have hcomm : ⁅Ds, Dn⁆ = 0 := by
    refine lie_eq_zero_of_generators ?_ ?_
    · simp [Ds, Dn, mul_comm]
    · simp [Ds, Dn, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  have hs : Ds.IsLocallyFinite := isLocallyFinite_diagLinearDeriv u u
  have hn_eq : Dn = Polynomial.aeval (R := ℂ) (X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ)
      Polynomial.X • MvPolynomial.pderiv (0 : Fin 2) := by
    simp [Dn]
  have hn_ln : Dn.IsLocallyNilpotent := by
    rw [hn_eq]
    exact isLocallyNilpotent_aeval_X_one_smul_pderiv_zero Polynomial.X
  have hn : Dn.IsLocallyFinite := hn_ln.isLocallyFinite
  have hexp : (linearDeriv u 1 0 u).exp hD = Ds.exp hs * Dn.exp hn := by
    rw [exp_congr_deriv hD (hs.add_of_commute hn hcomm) hsum.symm]
    exact Derivation.exp_add_of_lie_eq_zero hs hn hcomm
  have hDnX0 : Dn.exp hn (X 0) = X 0 + X 1 := by
    have h2' : (⇑Dn)^[2] (X (0 : Fin 2)) = 0 := by
      rw [Function.iterate_succ_apply', Function.iterate_one]
      simp [Dn, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    simpa [Dn] using exp_apply_of_iterate_two_eq_zero hn_ln h2'
  have hDnX1 : Dn.exp hn (X 1) = X 1 := by
    refine exp_apply_eq_self_of_apply_eq_zero hn ?_
    simp [Dn, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  have hDs := exp_diagLinearDeriv_aux u u hs
  rw [hexp]
  constructor
  · change Ds.exp hs (Dn.exp hn (X 0)) = C (Complex.exp u) * (X 0 + X 1)
    rw [hDnX0, map_add, hDs.1, hDs.2, mul_add]
  · change Ds.exp hs (Dn.exp hn (X 1)) = C (Complex.exp u) * X 1
    rw [hDnX1, hDs.2]

/-- **Jordan exponential normal form (`Remark \ref{rem:Jordan}`, L731–752)**: over `ℂ`, every
invertible linear automorphism `linearAut a b c d hdet` is conjugate by some `φ` to
`(exp(λ₁) X_0, exp(λ₂) X_1)` (`λ₁ ≠ λ₂`, `exp(λ₁) ≠ exp(λ₂)`), `(exp(λ) X_0, exp(λ) X_1)`, or
`(exp(λ)(X_0 + X_1), exp(λ) X_1)`. -/
theorem linearAut_exists_conj_exp_jordan (a b c d : ℂ) (hdet : a * d - b * c ≠ 0) :
    ∃ φ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ,
      (∃ lam₁ lam₂ : ℂ, lam₁ ≠ lam₂ ∧ Complex.exp lam₁ ≠ Complex.exp lam₂ ∧
        φ * linearAut a b c d hdet * φ⁻¹ =
          MvPolynomial.diagAut (expUnit lam₁) (expUnit lam₂)) ∨
      (∃ lam : ℂ,
        φ * linearAut a b c d hdet * φ⁻¹ =
          MvPolynomial.diagAut (expUnit lam) (expUnit lam)) ∨
      (∃ lam : ℂ,
        (φ * linearAut a b c d hdet * φ⁻¹) (X 0) = C (Complex.exp lam) * (X 0 + X 1) ∧
          (φ * linearAut a b c d hdet * φ⁻¹) (X 1) = C (Complex.exp lam) * X 1) := by
  obtain ⟨φ, ⟨μ₁, μ₂, hμ, hconj⟩ | ⟨μ, hconj⟩ | ⟨μ, h0, h1⟩⟩ :=
    linearAut_exists_conj_jordan a b c d hdet
  · let lam₁ := Complex.log (μ₁ : ℂ)
    let lam₂ := Complex.log (μ₂ : ℂ)
    have hlam₁ : Complex.exp lam₁ = (μ₁ : ℂ) := Complex.exp_log μ₁.ne_zero
    have hlam₂ : Complex.exp lam₂ = (μ₂ : ℂ) := Complex.exp_log μ₂.ne_zero
    have hexp_ne : Complex.exp lam₁ ≠ Complex.exp lam₂ := by
      rw [hlam₁, hlam₂]
      exact fun heq ↦ hμ (Units.ext heq)
    have hlam_ne : lam₁ ≠ lam₂ := ne_of_apply_ne Complex.exp hexp_ne
    have hu₁ : expUnit lam₁ = μ₁ := Units.ext hlam₁
    have hu₂ : expUnit lam₂ = μ₂ := Units.ext hlam₂
    refine ⟨φ, Or.inl ⟨lam₁, lam₂, hlam_ne, hexp_ne, ?_⟩⟩
    rw [hu₁, hu₂]
    exact hconj
  · let lam := Complex.log (μ : ℂ)
    have hlam : Complex.exp lam = (μ : ℂ) := Complex.exp_log μ.ne_zero
    have hu : expUnit lam = μ := Units.ext hlam
    refine ⟨φ, Or.inr (Or.inl ⟨lam, ?_⟩)⟩
    rw [hu]
    exact hconj
  · let lam := Complex.log (μ : ℂ)
    have hlam : Complex.exp lam = (μ : ℂ) := Complex.exp_log μ.ne_zero
    refine ⟨φ, Or.inr (Or.inr ⟨lam, ?_, ?_⟩)⟩
    · rw [hlam]; exact h0
    · rw [hlam]; exact h1

/-- **Jordan isotropy transport (`Remark \ref{rem:Jordan}`, L751)**: conjugates `linearAut` over
`ℂ` into one of the three canonical exponential Jordan forms together with exact isotropy
transport `φ * σ * φ⁻¹ ∈ J.isotropySubgroup ↔ σ ∈ (linearAut a b c d hdet).isotropySubgroup`. -/
theorem linearAut_isotropySubgroup_conj (a b c d : ℂ) (hdet : a * d - b * c ≠ 0) :
    ∃ φ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ,
      (∃ lam₁ lam₂ : ℂ, lam₁ ≠ lam₂ ∧ Complex.exp lam₁ ≠ Complex.exp lam₂ ∧
        φ * linearAut a b c d hdet * φ⁻¹ =
          MvPolynomial.diagAut (expUnit lam₁) (expUnit lam₂) ∧
        ∀ σ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ,
          φ * σ * φ⁻¹ ∈ (MvPolynomial.diagAut (expUnit lam₁) (expUnit lam₂)).isotropySubgroup ↔
            σ ∈ (linearAut a b c d hdet).isotropySubgroup) ∨
      (∃ lam : ℂ,
        φ * linearAut a b c d hdet * φ⁻¹ =
          MvPolynomial.diagAut (expUnit lam) (expUnit lam) ∧
        ∀ σ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ,
          φ * σ * φ⁻¹ ∈ (MvPolynomial.diagAut (expUnit lam) (expUnit lam)).isotropySubgroup ↔
            σ ∈ (linearAut a b c d hdet).isotropySubgroup) ∨
      (∃ lam : ℂ,
        let J : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
          (linearDeriv lam 1 0 lam).exp (isLocallyFinite_jordanLinearDeriv lam)
        φ * linearAut a b c d hdet * φ⁻¹ = J ∧
        ∀ σ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ,
          φ * σ * φ⁻¹ ∈ J.isotropySubgroup ↔
            σ ∈ (linearAut a b c d hdet).isotropySubgroup) := by
  obtain ⟨φ, ⟨lam₁, lam₂, hlam, hexp, hconj⟩ | ⟨lam, hconj⟩ | ⟨lam, h0, h1⟩⟩ :=
    linearAut_exists_conj_exp_jordan a b c d hdet
  · refine ⟨φ, Or.inl ⟨lam₁, lam₂, hlam, hexp, hconj, fun σ ↦ ?_⟩⟩
    rw [← hconj, AlgEquiv.isotropySubgroup_conj]
    simp [show φ⁻¹ * (φ * σ * φ⁻¹) * φ = σ by group]
  · refine ⟨φ, Or.inr (Or.inl ⟨lam, hconj, fun σ ↦ ?_⟩)⟩
    rw [← hconj, AlgEquiv.isotropySubgroup_conj]
    simp [show φ⁻¹ * (φ * σ * φ⁻¹) * φ = σ by group]
  · let J : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
      (linearDeriv lam 1 0 lam).exp (isLocallyFinite_jordanLinearDeriv lam)
    have hconj : φ * linearAut a b c d hdet * φ⁻¹ = J := by
      have hJ := exp_jordanLinearDeriv lam (isLocallyFinite_jordanLinearDeriv lam)
      apply AlgEquiv.ext
      intro q
      change (φ * linearAut a b c d hdet * φ⁻¹).toAlgHom q = J.toAlgHom q
      refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun i ↦ ?_) q
      fin_cases i
      · exact h0.trans hJ.1.symm
      · exact h1.trans hJ.2.symm
    refine ⟨φ, Or.inr (Or.inr ⟨lam, hconj, fun σ ↦ ?_⟩)⟩
    change φ * σ * φ⁻¹ ∈ J.isotropySubgroup ↔ σ ∈ (linearAut a b c d hdet).isotropySubgroup
    rw [← hconj, AlgEquiv.isotropySubgroup_conj]
    simp [show φ⁻¹ * (φ * σ * φ⁻¹) * φ = σ by group]

end NormalFormExponentials

end Papers.arxiv_2603_23709
