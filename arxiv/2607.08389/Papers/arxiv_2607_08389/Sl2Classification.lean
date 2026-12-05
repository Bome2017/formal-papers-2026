module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengyang Lu, Yanyong Hong, "On $q$-pre-Lie
   algebras", arXiv:2607.08389v3, https://arxiv.org/abs/2607.08389. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_08389/README.md.
-/

public import Papers.arxiv_2607_08389.SimpleLie
public import Papers.arxiv_2607_08389.Sl2Derivations
public import Papers.arxiv_2607_08389.Sl2Parametrization

import PaperLib.Algebra.Lie.RankOne
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Weights.IsSimple
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Classification of Compatible $q$-Pre-Lie Structures on Simple Lie Algebras and
$\mathfrak{sl}_2(\mathbb{C})$ (Section 4)

This module completes Section 4 of Chengyang Lu and Yanyong Hong, "On $q$-pre-Lie algebras"
(`arXiv:2607.08389v3`), proved over standard Lean axioms. It constructs the five-parameter family
`sl2NegOneParamEquiv` of invertible `(-1)`-derivations on `sl₂(ℂ)`, proves Theorem
`\ref{thm:classification-sl2}` classifying all compatible
$q$-pre-Lie algebra structures on `sl₂(ℂ)`, connects the two Section 4.2 examples (lines
1700–1713), establishes that the second example `sl2NonRootGradedMul` is not root-graded relative
to any Cartan subalgebra of `sl₂(ℂ)`, and combines Sections 4.1 and 4.2 into the complete
classification over finite-dimensional complex simple Lie algebras (lines 1509–1511).

## Main declarations

* `sl2NegOneParamEquiv`, `sl2NegOneParamEquiv_toLinearMap`, `sl2NegOneParamEquiv_apply`,
  `sl2ParamMap_neg_one_eq_smul_iff`: five-parameter `LinearEquiv` family of invertible
  `(-1)`-derivations of `sl₂(ℂ)` and its scalar-proportionality criterion.
* `exists_isCompatibleQPreLie_sl2_iff_two_or_neg_one`,
  `eq_halfBracketMul_of_isCompatibleQPreLie_sl2_two`, `isCompatibleQPreLie_sl2_two_iff`,
  `isCompatibleQPreLie_sl2_neg_one_iff`, `sl2QDerivMul_sl2NegOneParamEquiv_eq_iff`,
  `isCompatibleQPreLie_sl2_iff`: Theorem `\ref{thm:classification-sl2}` (lines 1681–1698).
* `sl2RootGradedPhi`, `sl2NegOneMul_eq_sl2QDerivMul`, `sl2NonRootGradedPhi_eq_param`: explicit
  realizations of the two Section 4.2 examples (lines 1700–1713) inside `sl2NegOneParamEquiv`.
* `isSimple_sl2`, `not_isRootGradedQPreLie_of_isCartanSubalgebra_sl2NonRootGradedMul`:
  simplicity of `sl₂(ℂ)` and non-root-gradedness of `sl2NonRootGradedMul` for every Cartan
  subalgebra of `sl₂(ℂ)`.
* `exists_isCompatibleQPreLie_of_isSimple_iff`, `nonvacuity_sl2_compatible`: combined complex
  simple Lie algebra existence classification (Section 4, lines 1509–1511) and non-vacuity.

## Source correspondence

* `q-pre-Lie_algebras-11-13-Final-1.tex` (`arXiv:2607.08389v3`):
  Section 4 intro (lines 1509–1511), Theorem `\ref{thm:classification-sl2}` (lines 1681–1698),
  and Section 4.2 Examples (lines 1700–1713).
-/

public section

namespace Papers.arxiv_2607_08389

open LieAlgebra LieModule LinearMap Module

section Sl2ParamEquiv

private lemma fin_three_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  rcases k with ⟨k, hk⟩
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private lemma sl2_linearMap_ext {φ ψ : SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ]
    SpecialLinear.sl (Fin 2) ℂ}
    (he : φ sl2E12 = ψ sl2E12) (hf : φ sl2E21 = ψ sl2E21) (hh : φ sl2H1 = ψ sl2H1) :
    φ = ψ := by
  apply (TauCeti.slFinTwoBasis ℂ).ext
  intro i
  rcases fin_three_cases i with rfl | rfl | rfl
  · simpa [sl2E12_def] using he
  · simpa [sl2E21_def] using hf
  · simpa [sl2H1_def] using hh

private lemma sl2_repr_combo (a b c : ℂ) :
    (TauCeti.slFinTwoBasis ℂ).repr (a • sl2E12 + b • sl2E21 + c • sl2H1) 0 = a ∧
    (TauCeti.slFinTwoBasis ℂ).repr (a • sl2E12 + b • sl2E21 + c • sl2H1) 1 = b ∧
    (TauCeti.slFinTwoBasis ℂ).repr (a • sl2E12 + b • sl2E21 + c • sl2H1) 2 = c := by
  rw [sl2E12_def, sl2E21_def, sl2H1_def]
  simp only [map_add, map_smul, Module.Basis.repr_self, Finsupp.coe_add, Finsupp.coe_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

private lemma sl2_combo_eq_iff (a₁ b₁ c₁ a₂ b₂ c₂ : ℂ) :
    a₁ • sl2E12 + b₁ • sl2E21 + c₁ • sl2H1 = a₂ • sl2E12 + b₂ • sl2E21 + c₂ • sl2H1 ↔
      a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  constructor
  · intro h
    have hr := congrArg (TauCeti.slFinTwoBasis ℂ).repr h
    have h0 := congrArg (fun f : Fin 3 →₀ ℂ ↦ f 0) hr
    have h1 := congrArg (fun f : Fin 3 →₀ ℂ ↦ f 1) hr
    have h2 := congrArg (fun f : Fin 3 →₀ ℂ ↦ f 2) hr
    rw [(sl2_repr_combo a₁ b₁ c₁).1, (sl2_repr_combo a₂ b₂ c₂).1] at h0
    rw [(sl2_repr_combo a₁ b₁ c₁).2.1, (sl2_repr_combo a₂ b₂ c₂).2.1] at h1
    rw [(sl2_repr_combo a₁ b₁ c₁).2.2, (sl2_repr_combo a₂ b₂ c₂).2.2] at h2
    exact ⟨h0, h1, h2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- Five-parameter linear automorphism `sl2NegOneParamEquiv k₁ k₂ k₃ k₄ k₅ hdet` of `sl₂(ℂ)`
associated to an invertible `(-1)`-derivation (Theorem `\ref{thm:classification-sl2}`(b)). -/
noncomputable def sl2NegOneParamEquiv (k₁ k₂ k₃ k₄ k₅ : ℂ)
    (hdet : sl2NegOneDetPoly k₁ k₂ k₃ k₄ k₅ ≠ 0) :
    SpecialLinear.sl (Fin 2) ℂ ≃ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ :=
  LinearEquiv.ofBijective (sl2ParamMap (-1) k₁ k₂ k₃ k₄ k₅)
    ((bijective_sl2ParamMap_neg_one_iff k₁ k₂ k₃ k₄ k₅).mpr hdet)

/-- Underlying linear map of `sl2NegOneParamEquiv`. -/
@[simp] theorem sl2NegOneParamEquiv_toLinearMap (k₁ k₂ k₃ k₄ k₅ : ℂ)
    (hdet : sl2NegOneDetPoly k₁ k₂ k₃ k₄ k₅ ≠ 0) :
    (sl2NegOneParamEquiv k₁ k₂ k₃ k₄ k₅ hdet).toLinearMap =
      sl2ParamMap (-1) k₁ k₂ k₃ k₄ k₅ := by
  unfold sl2NegOneParamEquiv
  rfl

/-- Evaluation formula for `sl2NegOneParamEquiv`. -/
@[simp] theorem sl2NegOneParamEquiv_apply (k₁ k₂ k₃ k₄ k₅ : ℂ)
    (hdet : sl2NegOneDetPoly k₁ k₂ k₃ k₄ k₅ ≠ 0) (x : SpecialLinear.sl (Fin 2) ℂ) :
    sl2NegOneParamEquiv k₁ k₂ k₃ k₄ k₅ hdet x = sl2ParamMap (-1) k₁ k₂ k₃ k₄ k₅ x := by
  unfold sl2NegOneParamEquiv
  rfl

/-- Two `(-1)`-derivations `sl2ParamMap (-1)` are scalar multiples by `lam` if and only if all
five parameters scale by `lam`. -/
theorem sl2ParamMap_neg_one_eq_smul_iff (k₁ k₂ k₃ k₄ k₅ k₁' k₂' k₃' k₄' k₅' lam : ℂ) :
    sl2ParamMap (-1) k₁' k₂' k₃' k₄' k₅' = lam • sl2ParamMap (-1) k₁ k₂ k₃ k₄ k₅ ↔
      k₁' = lam * k₁ ∧ k₂' = lam * k₂ ∧ k₃' = lam * k₃ ∧
        k₄' = lam * k₄ ∧ k₅' = lam * k₅ := by
  constructor
  · intro h
    have he := LinearMap.congr_fun h sl2E12
    have hf := LinearMap.congr_fun h sl2E21
    simp only [LinearMap.smul_apply, sl2ParamMap_e12, sl2ParamMap_e21, smul_add, smul_smul] at he hf
    have he' : k₁' • sl2E12 + k₂' • sl2E21 + k₃' • sl2H1 =
        (lam * k₁) • sl2E12 + (lam * k₂) • sl2E21 + (lam * k₃) • sl2H1 := he
    have hf' : k₄' • sl2E12 + k₁' • sl2E21 + k₅' • sl2H1 =
        (lam * k₄) • sl2E12 + (lam * k₁) • sl2E21 + (lam * k₅) • sl2H1 := by
      rw [show ((-1 : ℂ) ^ 2 - (-1 : ℂ) - 1) = 1 by norm_num, one_mul, one_mul] at hf
      exact hf
    have hce := (sl2_combo_eq_iff _ _ _ _ _ _).mp he'
    have hcf := (sl2_combo_eq_iff _ _ _ _ _ _).mp hf'
    exact ⟨hce.1, hce.2.1, hce.2.2, hcf.1, hcf.2.2⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
    apply sl2_linearMap_ext
    · simp only [LinearMap.smul_apply, sl2ParamMap_e12, smul_add, smul_smul]
    · simp only [LinearMap.smul_apply, sl2ParamMap_e21, smul_add, smul_smul]
      module
    · simp only [LinearMap.smul_apply, sl2ParamMap_h1, smul_add, smul_smul]
      module

end Sl2ParamEquiv

section Sl2Classification

/-- Theorem `\ref{thm:classification-sl2}` (existence criterion, lines 1681–1682): there exists a
compatible $q$-pre-Lie algebra structure on `sl₂(ℂ)` if and only if `q = 2` or `q = -1`. -/
theorem exists_isCompatibleQPreLie_sl2_iff_two_or_neg_one (q : ℂ) :
    (∃ mul : SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ]
        SpecialLinear.sl (Fin 2) ℂ, IsCompatibleQPreLie q mul) ↔ q = 2 ∨ q = -1 := by
  constructor
  · rintro ⟨mul, hmul⟩
    have hq : q ≠ 0 := hmul.ne_zero
    obtain ⟨φ, hφ, _⟩ := exists_equiv_isDeltaDerivation_of_isCompatibleQPreLie_sl2 hmul
    exact eq_two_or_neg_one_of_isDeltaDerivation_inv_of_bijective hq hφ φ.bijective
  · rintro (rfl | rfl)
    · exact ⟨halfBracketMul, isCompatibleQPreLie_two_halfBracketMul (by norm_num)⟩
    · exact ⟨sl2NonRootGradedMul, isCompatibleQPreLie_sl2NonRootGradedMul⟩

/-- Theorem `\ref{thm:classification-sl2}`(a) (uniqueness at `q = 2`, lines 1684–1687): any
compatible `2`-pre-Lie algebra structure on `sl₂(ℂ)` equals `halfBracketMul`. -/
theorem eq_halfBracketMul_of_isCompatibleQPreLie_sl2_two
    {mul : SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ]
      SpecialLinear.sl (Fin 2) ℂ}
    (hmul : IsCompatibleQPreLie (2 : ℂ) mul) :
    mul = halfBracketMul := by
  obtain ⟨φ, hφ, rfl⟩ := exists_equiv_isDeltaDerivation_of_isCompatibleQPreLie_sl2 hmul
  obtain ⟨k, hk, hφ_eq⟩ :=
    (isDeltaDerivation_inv_two_bijective_iff φ.toLinearMap).mp ⟨hφ, φ.bijective⟩
  exact sl2QDerivMul_eq_halfBracketMul_of_smul_id hk hφ_eq

/-- Theorem `\ref{thm:classification-sl2}`(a) (lines 1684–1687): a bilinear product on `sl₂(ℂ)`
is a compatible `2`-pre-Lie algebra structure if and only if it equals `halfBracketMul`. -/
theorem isCompatibleQPreLie_sl2_two_iff
    (mul : SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ]
      SpecialLinear.sl (Fin 2) ℂ) :
    IsCompatibleQPreLie (2 : ℂ) mul ↔ mul = halfBracketMul :=
  ⟨eq_halfBracketMul_of_isCompatibleQPreLie_sl2_two,
   fun h ↦ h ▸ isCompatibleQPreLie_two_halfBracketMul (by norm_num)⟩

/-- Theorem `\ref{thm:classification-sl2}`(b) (`\label{eq:minus-one-multiplication}`, lines
1688–1694): a bilinear product on `sl₂(ℂ)` is a compatible `(-1)`-pre-Lie algebra structure if
and only if it is `sl2QDerivMul (-1) (sl2NegOneParamEquiv k₁ k₂ k₃ k₄ k₅ hdet)`. -/
theorem isCompatibleQPreLie_sl2_neg_one_iff
    (mul : SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ]
      SpecialLinear.sl (Fin 2) ℂ) :
    IsCompatibleQPreLie (-1 : ℂ) mul ↔
      ∃ (k₁ k₂ k₃ k₄ k₅ : ℂ) (hdet : sl2NegOneDetPoly k₁ k₂ k₃ k₄ k₅ ≠ 0),
        mul = sl2QDerivMul (-1) (sl2NegOneParamEquiv k₁ k₂ k₃ k₄ k₅ hdet) := by
  have hinv : (-1 : ℂ)⁻¹ = -1 := by norm_num
  constructor
  · intro hmul
    obtain ⟨φ, hφ, rfl⟩ := exists_equiv_isDeltaDerivation_of_isCompatibleQPreLie_sl2 hmul
    rw [hinv] at hφ
    obtain ⟨k₁, k₂, k₃, k₄, k₅, hφ_eq, hdet⟩ :=
      (isDeltaDerivation_neg_one_bijective_iff φ.toLinearMap).mp ⟨hφ, φ.bijective⟩
    have heq : φ = sl2NegOneParamEquiv k₁ k₂ k₃ k₄ k₅ hdet := by
      apply LinearEquiv.toLinearMap_injective
      rw [sl2NegOneParamEquiv_toLinearMap, hφ_eq]
    exact ⟨k₁, k₂, k₃, k₄, k₅, hdet, by rw [heq]⟩
  · rintro ⟨k₁, k₂, k₃, k₄, k₅, hdet, rfl⟩
    have hder :
        LieAlgebra.IsDeltaDerivation (-1 : ℂ)⁻¹
          (sl2NegOneParamEquiv k₁ k₂ k₃ k₄ k₅ hdet).toLinearMap := by
      rw [hinv]
      exact ((isDeltaDerivation_neg_one_bijective_iff _).mpr
        ⟨k₁, k₂, k₃, k₄, k₅, sl2NegOneParamEquiv_toLinearMap _ _ _ _ _ hdet, hdet⟩).1
    exact isCompatibleQPreLie_sl2QDerivMul (by norm_num) hder

/-- Theorem `\ref{thm:classification-sl2}`(b) coincidence criterion (lines 1693–1694): two
five-parameter compatible `(-1)`-pre-Lie multiplications on `sl₂(ℂ)` coincide if and only if
their parameters are nonzero scalar multiples of each other. -/
theorem sl2QDerivMul_sl2NegOneParamEquiv_eq_iff
    {k₁ k₂ k₃ k₄ k₅ k₁' k₂' k₃' k₄' k₅' : ℂ}
    (hdet : sl2NegOneDetPoly k₁ k₂ k₃ k₄ k₅ ≠ 0)
    (hdet' : sl2NegOneDetPoly k₁' k₂' k₃' k₄' k₅' ≠ 0) :
    sl2QDerivMul (-1) (sl2NegOneParamEquiv k₁ k₂ k₃ k₄ k₅ hdet) =
        sl2QDerivMul (-1) (sl2NegOneParamEquiv k₁' k₂' k₃' k₄' k₅' hdet') ↔
      ∃ lam : ℂ, lam ≠ 0 ∧ k₁' = lam * k₁ ∧ k₂' = lam * k₂ ∧ k₃' = lam * k₃ ∧
        k₄' = lam * k₄ ∧ k₅' = lam * k₅ := by
  have hinv : (-1 : ℂ)⁻¹ = -1 := by norm_num
  have h1 : LieAlgebra.IsDeltaDerivation (-1 : ℂ)⁻¹
      (sl2NegOneParamEquiv k₁ k₂ k₃ k₄ k₅ hdet).toLinearMap := by
    rw [hinv]
    exact ((isDeltaDerivation_neg_one_bijective_iff _).mpr
      ⟨k₁, k₂, k₃, k₄, k₅, sl2NegOneParamEquiv_toLinearMap _ _ _ _ _ hdet, hdet⟩).1
  have h2 : LieAlgebra.IsDeltaDerivation (-1 : ℂ)⁻¹
      (sl2NegOneParamEquiv k₁' k₂' k₃' k₄' k₅' hdet').toLinearMap := by
    rw [hinv]
    exact ((isDeltaDerivation_neg_one_bijective_iff _).mpr
      ⟨k₁', k₂', k₃', k₄', k₅', sl2NegOneParamEquiv_toLinearMap _ _ _ _ _ hdet', hdet'⟩).1
  rw [sl2QDerivMul_eq_iff (by norm_num) h1 h2]
  simp only [sl2NegOneParamEquiv_toLinearMap, sl2ParamMap_neg_one_eq_smul_iff]

/-- Theorem `\ref{thm:classification-sl2}` (complete classification, lines 1681–1698): `mul` is a
compatible $q$-pre-Lie algebra structure on `sl₂(ℂ)` if and only if either `q = 2` and
`mul = halfBracketMul`, or `q = -1` and `mul = sl2QDerivMul (-1) (sl2NegOneParamEquiv ...)`. -/
theorem isCompatibleQPreLie_sl2_iff (q : ℂ)
    (mul : SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ]
      SpecialLinear.sl (Fin 2) ℂ) :
    IsCompatibleQPreLie q mul ↔
      (q = 2 ∧ mul = halfBracketMul) ∨
      (q = -1 ∧ ∃ (k₁ k₂ k₃ k₄ k₅ : ℂ) (hdet : sl2NegOneDetPoly k₁ k₂ k₃ k₄ k₅ ≠ 0),
        mul = sl2QDerivMul (-1) (sl2NegOneParamEquiv k₁ k₂ k₃ k₄ k₅ hdet)) := by
  constructor
  · intro hmul
    rcases (exists_isCompatibleQPreLie_sl2_iff_two_or_neg_one q).mp ⟨mul, hmul⟩ with rfl | rfl
    · exact Or.inl ⟨rfl, eq_halfBracketMul_of_isCompatibleQPreLie_sl2_two hmul⟩
    · exact Or.inr ⟨rfl, (isCompatibleQPreLie_sl2_neg_one_iff mul).mp hmul⟩
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact (isCompatibleQPreLie_sl2_two_iff mul).mpr h
    · exact (isCompatibleQPreLie_sl2_neg_one_iff mul).mpr h

end Sl2Classification

section ExamplesAndCartan

/-- Section 4.2 first Example (lines 1700–1705): the invertible `(-1)`-derivation
`e ↦ -e`, `f ↦ -f`, `h ↦ 2h` of `sl₂(ℂ)` realized as `sl2NegOneParamEquiv (-1) 0 0 0 0`. -/
noncomputable def sl2RootGradedPhi :
    SpecialLinear.sl (Fin 2) ℂ ≃ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ :=
  sl2NegOneParamEquiv (-1) 0 0 0 0 (by norm_num [sl2NegOneDetPoly_def])

/-- Definitional unfolding of `sl2RootGradedPhi`. -/
theorem sl2RootGradedPhi_def :
    sl2RootGradedPhi =
      sl2NegOneParamEquiv (-1) 0 0 0 0 (by norm_num [sl2NegOneDetPoly_def]) := by
  unfold sl2RootGradedPhi
  rfl

private lemma sl2RootGradedPhi_e12 : sl2RootGradedPhi sl2E12 = -sl2E12 := by
  rw [sl2RootGradedPhi_def, sl2NegOneParamEquiv_apply, sl2ParamMap_e12]
  module

private lemma sl2RootGradedPhi_e21 : sl2RootGradedPhi sl2E21 = -sl2E21 := by
  rw [sl2RootGradedPhi_def, sl2NegOneParamEquiv_apply, sl2ParamMap_e21]
  module

private lemma sl2RootGradedPhi_h1 : sl2RootGradedPhi sl2H1 = (2 : ℂ) • sl2H1 := by
  rw [sl2RootGradedPhi_def, sl2NegOneParamEquiv_apply, sl2ParamMap_h1]
  module

private lemma sl2RootGradedPhi_symm_e12 : sl2RootGradedPhi.symm sl2E12 = -sl2E12 := by
  rw [sl2RootGradedPhi.symm_apply_eq, map_neg, sl2RootGradedPhi_e12, neg_neg]

private lemma sl2RootGradedPhi_symm_e21 : sl2RootGradedPhi.symm sl2E21 = -sl2E21 := by
  rw [sl2RootGradedPhi.symm_apply_eq, map_neg, sl2RootGradedPhi_e21, neg_neg]

private lemma sl2RootGradedPhi_symm_h1 : sl2RootGradedPhi.symm sl2H1 = (2⁻¹ : ℂ) • sl2H1 := by
  rw [sl2RootGradedPhi.symm_apply_eq, map_smul, sl2RootGradedPhi_h1, smul_smul,
    inv_mul_cancel₀ (by norm_num), one_smul]

/-- Section 4.2 first Example (lines 1700–1705): the root-graded `(-1)`-pre-Lie multiplication
`sl2NegOneMul` coincides with `sl2QDerivMul (-1) sl2RootGradedPhi`. -/
theorem sl2NegOneMul_eq_sl2QDerivMul :
    sl2NegOneMul = sl2QDerivMul (-1 : ℂ) sl2RootGradedPhi := by
  have hinv : (-1 : ℂ)⁻¹ = -1 := by norm_num
  apply (TauCeti.slFinTwoBasis ℂ).ext
  intro i
  apply (TauCeti.slFinTwoBasis ℂ).ext
  intro j
  rcases fin_three_cases i with rfl | rfl | rfl <;>
    rcases fin_three_cases j with rfl | rfl | rfl <;>
    simp only [← sl2E12_def, ← sl2E21_def, ← sl2H1_def, sl2NegOneMul_e12_e12,
      sl2NegOneMul_e12_e21, sl2NegOneMul_e12_h1, sl2NegOneMul_e21_e12,
      sl2NegOneMul_e21_e21, sl2NegOneMul_e21_h1, sl2NegOneMul_h1_e12,
      sl2NegOneMul_h1_e21, sl2NegOneMul_h1_h1, sl2QDerivMul_apply, hinv,
      sl2RootGradedPhi_e12, sl2RootGradedPhi_e21, sl2RootGradedPhi_h1,
      lie_neg, lie_smul, lie_self, lie_sl2E12_sl2E21, lie_sl2E21_sl2E12,
      lie_sl2E12_sl2H1, lie_sl2H1_sl2E12, lie_sl2E21_sl2H1, lie_sl2H1_sl2E21,
      map_zero, map_neg, map_smul, sl2RootGradedPhi_symm_e12,
      sl2RootGradedPhi_symm_e21, sl2RootGradedPhi_symm_h1] <;>
    module

/-- Section 4.2 second Example (lines 1707–1713): `sl2NonRootGradedPhi` is the five-parameter
`(-1)`-derivation with `(k₁, k₂, k₃, k₄, k₅) = (-1, 0, 0, 1, 0)`. -/
theorem sl2NonRootGradedPhi_eq_param :
    sl2NonRootGradedPhi.toLinearMap =
      (sl2NegOneParamEquiv (-1) 0 0 1 0 (by norm_num [sl2NegOneDetPoly_def])).toLinearMap := by
  rw [sl2NegOneParamEquiv_toLinearMap]
  apply sl2_linearMap_ext
  · simp only [LinearEquiv.coe_coe, sl2NonRootGradedPhi_e12, sl2ParamMap_e12]
    module
  · simp only [LinearEquiv.coe_coe, sl2NonRootGradedPhi_e21, sl2ParamMap_e21]
    module
  · simp only [LinearEquiv.coe_coe, sl2NonRootGradedPhi_h1, sl2ParamMap_h1]
    module

/-- `SpecialLinear.sl (Fin 2) ℂ` is a simple complex Lie algebra. -/
theorem isSimple_sl2 : LieAlgebra.IsSimple ℂ (SpecialLinear.sl (Fin 2) ℂ) where
  non_abelian := by
    intro hab
    have h0 : ⁅sl2E12, sl2E21⁆ = 0 := hab.trivial sl2E12 sl2E21
    rw [lie_sl2E12_sl2E21] at h0
    exact sl2H1_ne_zero h0
  eq_bot_or_eq_top I := by
    have : LieModule.IsIrreducible ℂ (SpecialLinear.sl (Fin 2) ℂ)
        (SpecialLinear.sl (Fin 2) ℂ) := sl2_adjoint_isIrreducible
    exact IsSimpleOrder.eq_bot_or_eq_top I

private lemma sl2NonRootGradedMul_sq_eq_zero_imp
    {v : SpecialLinear.sl (Fin 2) ℂ} (hv : sl2NonRootGradedMul v v = 0) :
    v ∈ ℂ ∙ sl2E12 ∨ v ∈ ℂ ∙ sl2H1 := by
  set a : ℂ := v.val 0 1
  set b : ℂ := v.val 1 0
  set c : ℂ := v.val 0 0
  have hv_exp : v = a • sl2E12 + b • sl2E21 + c • sl2H1 := sl2_eq_smul_add v
  have hmul : sl2NonRootGradedMul v v =
      (-6 * a * c + 8 * b * c) • sl2E12 + (6 * b * c) • sl2E21 + (2⁻¹ * b ^ 2) • sl2H1 := by
    conv_lhs => rw [hv_exp]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      sl2NonRootGradedMul_e12_e12, sl2NonRootGradedMul_e12_e21, sl2NonRootGradedMul_e12_h1,
      sl2NonRootGradedMul_e21_e12, sl2NonRootGradedMul_e21_e21, sl2NonRootGradedMul_e21_h1,
      sl2NonRootGradedMul_h1_e12, sl2NonRootGradedMul_h1_e21, sl2NonRootGradedMul_h1_h1]
    module
  rw [hv] at hmul
  have hr := congrArg (TauCeti.slFinTwoBasis ℂ).repr hmul
  have h0 := congrArg (fun f : Fin 3 →₀ ℂ ↦ f 0) hr
  have h2 := congrArg (fun f : Fin 3 →₀ ℂ ↦ f 2) hr
  simp only [map_zero, Finsupp.zero_apply] at h0 h2
  rw [(sl2_repr_combo (-6 * a * c + 8 * b * c) (6 * b * c) (2⁻¹ * b ^ 2)).1] at h0
  rw [(sl2_repr_combo (-6 * a * c + 8 * b * c) (6 * b * c) (2⁻¹ * b ^ 2)).2.2] at h2
  have hb2 : b ^ 2 = 0 := (mul_eq_zero.mp h2.symm).resolve_left (by norm_num)
  have hb : b = 0 := mul_self_eq_zero.mp (by simpa [sq] using hb2)
  have h0' : -6 * a * c + 8 * b * c = 0 := h0.symm
  rw [hb] at h0'
  have hac : (-6 : ℂ) * (a * c) = 0 := by linear_combination h0'
  have hac0 : a * c = 0 := (mul_eq_zero.mp hac).resolve_left (by norm_num)
  rcases mul_eq_zero.mp hac0 with ha | hc
  · right
    rw [Submodule.mem_span_singleton]
    refine ⟨c, ?_⟩
    rw [hv_exp, ha, hb, zero_smul, zero_smul, zero_add, zero_add]
  · left
    rw [Submodule.mem_span_singleton]
    refine ⟨a, ?_⟩
    rw [hv_exp, hb, hc, zero_smul, zero_smul, add_zero, add_zero]

/-- Section 4.2 second Example (line 1712): `sl2NonRootGradedMul` is not root-graded relative to
*any* Cartan subalgebra `H` of `sl₂(ℂ)`. -/
theorem not_isRootGradedQPreLie_of_isCartanSubalgebra_sl2NonRootGradedMul
    (H : LieSubalgebra ℂ (SpecialLinear.sl (Fin 2) ℂ)) [H.IsCartanSubalgebra] :
    ¬ IsRootGradedQPreLie H (-1 : ℂ) sl2NonRootGradedMul := by
  intro hrg
  let _ : LieAlgebra.IsSimple ℂ (SpecialLinear.sl (Fin 2) ℂ) := isSimple_sl2
  have hH_dim : Module.finrank ℂ H = 1 :=
    LieAlgebra.IsKilling.finrank_cartan_eq_one_of_nonempty_lieEquiv_slFinTwo (H := H)
      ⟨LieEquiv.refl⟩
  have hex_wt : ∃ α : Weight ℂ H (SpecialLinear.sl (Fin 2) ℂ), α.IsNonZero := by
    by_contra hnone
    have hsup : (⨆ α : Weight ℂ H (SpecialLinear.sl (Fin 2) ℂ),
        ⨆ (_ : α.IsNonZero), LieAlgebra.rootSpace H α) = ⊥ := by
      refine iSup_eq_bot.mpr fun α ↦ iSup_eq_bot.mpr fun hα ↦ False.elim (hnone ⟨α, hα⟩)
    have htop := LieAlgebra.cartan_sup_iSup_rootSpace_eq_top (K := ℂ) (H := H)
    rw [hsup, sup_bot_eq] at htop
    have hsub_top : H.toSubmodule = ⊤ := congrArg LieSubmodule.toSubmodule htop
    let valMap : H →ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ :=
      { toFun := Subtype.val
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let e : H ≃ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ :=
      LinearEquiv.ofBijective valMap
        ⟨Subtype.val_injective, fun x ↦
          ⟨⟨x, by rw [← LieSubalgebra.mem_toSubmodule, hsub_top]; trivial⟩, rfl⟩⟩
    have hdim3 : Module.finrank ℂ H = 3 := by
      rw [e.finrank_eq, Module.finrank_eq_card_basis (TauCeti.slFinTwoBasis ℂ), Fintype.card_fin]
    omega
  obtain ⟨α, hα⟩ := hex_wt
  obtain ⟨_, x, y, t, hx, hy⟩ := LieAlgebra.IsKilling.exists_isSl2Triple_of_weight_isNonZero hα
  have hx0 : x ≠ 0 := t.e_ne_zero
  have hy0 : y ≠ 0 := t.f_ne_zero
  have hx_mul : sl2NonRootGradedMul x x = 0 := by
    have hmem := hrg.mul_mem_rootSpace hx hx
    have hbot : LieAlgebra.rootSpace H ((α : H → ℂ) + (α : H → ℂ)) = ⊥ := by
      have hsum : ((α : H → ℂ) + (α : H → ℂ)) = (2 : ℕ) • (α : H → ℂ) := by
        ext z
        simp only [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
        ring
      rw [hsum]
      exact LieAlgebra.IsKilling.rootSpace_two_smul α hα
    rwa [hbot, LieSubmodule.mem_bot] at hmem
  have hy_mul : sl2NonRootGradedMul y y = 0 := by
    have hmem := hrg.mul_mem_rootSpace hy hy
    have hbot : LieAlgebra.rootSpace H (-(α : H → ℂ) + -(α : H → ℂ)) = ⊥ := by
      have hsum : (-(α : H → ℂ) + -(α : H → ℂ)) =
          (2 : ℕ) • ((-α : Weight ℂ H _) : H → ℂ) := by
        rw [LieModule.Weight.coe_neg]
        ext z
        simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, nsmul_eq_mul, Nat.cast_ofNat]
        ring
      rw [hsum]
      exact LieAlgebra.IsKilling.rootSpace_two_smul (-α) hα.neg
    rwa [hbot, LieSubmodule.mem_bot] at hmem
  have hα_ne_neg : (α : H → ℂ) ≠ -(α : H → ℂ) := by
    intro h
    apply hα
    rw [← LieModule.Weight.coe_eq_zero_iff α]
    ext z
    have hz := congrFun h z
    simp only [Pi.neg_apply, Pi.zero_apply] at hz ⊢
    linear_combination (1 / 2 : ℂ) * hz
  have hα_ne_zero : (0 : H → ℂ) ≠ (α : H → ℂ) := by
    intro h
    exact hα ((LieModule.Weight.coe_eq_zero_iff α).mp (funext fun z ↦ (congrFun h z).symm))
  have hnegα_ne_zero : (0 : H → ℂ) ≠ -(α : H → ℂ) := by
    intro h
    apply hα.neg
    rw [← LieModule.Weight.coe_eq_zero_iff (-α), LieModule.Weight.coe_neg]
    exact funext fun z ↦ (congrFun h z).symm
  have hdisj_pn : Disjoint (LieAlgebra.rootSpace H α) (LieAlgebra.rootSpace H (-(α : H → ℂ))) :=
    LieModule.disjoint_genWeightSpace ℂ H (SpecialLinear.sl (Fin 2) ℂ) hα_ne_neg
  have hdisj_zp : Disjoint (LieAlgebra.rootSpace H 0) (LieAlgebra.rootSpace H α) :=
    LieModule.disjoint_genWeightSpace ℂ H (SpecialLinear.sl (Fin 2) ℂ) hα_ne_zero
  have hdisj_zn : Disjoint (LieAlgebra.rootSpace H 0) (LieAlgebra.rootSpace H (-(α : H → ℂ))) :=
    LieModule.disjoint_genWeightSpace ℂ H (SpecialLinear.sl (Fin 2) ℂ) hnegα_ne_zero
  have hbr_zero : ⁅x, y⁆ ∈ LieAlgebra.rootSpace H 0 := by
    have hmem := LieAlgebra.lie_mem_genWeightSpace_of_mem_genWeightSpace hx hy
    rwa [add_neg_cancel] at hmem
  have hscale : ∀ {χ : H → ℂ} {c : ℂ} {v : SpecialLinear.sl (Fin 2) ℂ},
      c ≠ 0 → c • v ∈ LieAlgebra.rootSpace H χ → v ∈ LieAlgebra.rootSpace H χ :=
    fun {χ c v} hc hv ↦ by
      have hm := (LieAlgebra.rootSpace H χ).smul_mem c⁻¹ hv
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hm
  have hcontra : ∀ {χ₁ χ₂ : H → ℂ} {v : SpecialLinear.sl (Fin 2) ℂ},
      Disjoint (LieAlgebra.rootSpace H χ₁) (LieAlgebra.rootSpace H χ₂) →
      v ≠ 0 → v ∈ LieAlgebra.rootSpace H χ₁ → v ∈ LieAlgebra.rootSpace H χ₂ → False :=
    fun {χ₁ χ₂ v} hdisj hv0 hv₁ hv₂ ↦ by
      have hinf := (LieSubmodule.mem_inf _ _ v).mpr ⟨hv₁, hv₂⟩
      rw [disjoint_iff.mp hdisj, LieSubmodule.mem_bot] at hinf
      exact hv0 hinf
  rcases sl2NonRootGradedMul_sq_eq_zero_imp hx_mul with hxE | hxH <;>
    rcases sl2NonRootGradedMul_sq_eq_zero_imp hy_mul with hyE | hyH
  · rw [Submodule.mem_span_singleton] at hxE hyE
    obtain ⟨a, rfl⟩ := hxE; obtain ⟨b, rfl⟩ := hyE
    exact hcontra hdisj_pn sl2E12_ne_zero
      (hscale (fun h ↦ hx0 (by rw [h, zero_smul])) hx)
      (hscale (fun h ↦ hy0 (by rw [h, zero_smul])) hy)
  · rw [Submodule.mem_span_singleton] at hxE hyH
    obtain ⟨a, rfl⟩ := hxE; obtain ⟨c, rfl⟩ := hyH
    have ha : a ≠ 0 := fun h ↦ hx0 (by rw [h, zero_smul])
    have hc : c ≠ 0 := fun h ↦ hy0 (by rw [h, zero_smul])
    have hbr_eq : ⁅a • sl2E12, c • sl2H1⁆ = (-2 * a * c) • sl2E12 := by
      rw [smul_lie, lie_smul, lie_sl2E12_sl2H1]; module
    rw [hbr_eq] at hbr_zero
    exact hcontra hdisj_zp sl2E12_ne_zero
      (hscale (mul_ne_zero (mul_ne_zero (by norm_num) ha) hc) hbr_zero) (hscale ha hx)
  · rw [Submodule.mem_span_singleton] at hxH hyE
    obtain ⟨c, rfl⟩ := hxH; obtain ⟨a, rfl⟩ := hyE
    have hc : c ≠ 0 := fun h ↦ hx0 (by rw [h, zero_smul])
    have ha : a ≠ 0 := fun h ↦ hy0 (by rw [h, zero_smul])
    have hbr_eq : ⁅c • sl2H1, a • sl2E12⁆ = (2 * c * a) • sl2E12 := by
      rw [smul_lie, lie_smul, lie_sl2H1_sl2E12]; module
    rw [hbr_eq] at hbr_zero
    exact hcontra hdisj_zn sl2E12_ne_zero
      (hscale (mul_ne_zero (mul_ne_zero (by norm_num) hc) ha) hbr_zero) (hscale ha hy)
  · rw [Submodule.mem_span_singleton] at hxH hyH
    obtain ⟨c₁, rfl⟩ := hxH; obtain ⟨c₂, rfl⟩ := hyH
    exact hcontra hdisj_pn sl2H1_ne_zero
      (hscale (fun h ↦ hx0 (by rw [h, zero_smul])) hx)
      (hscale (fun h ↦ hy0 (by rw [h, zero_smul])) hy)

end ExamplesAndCartan

section CombinedSimpleAndNonVacuity

private noncomputable def mapQPreLieMul {L L' : Type*} [LieRing L] [LieAlgebra ℂ L]
    [LieRing L'] [LieAlgebra ℂ L'] (e : L ≃ₗ⁅ℂ⁆ L')
    (mul : L →ₗ[ℂ] L →ₗ[ℂ] L) : L' →ₗ[ℂ] L' →ₗ[ℂ] L' where
  toFun x := e.toLinearMap.comp ((mul (e.symm x)).comp e.symm.toLinearMap)
  map_add' x₁ x₂ := by
    ext y
    change e (mul (e.symm (x₁ + x₂)) (e.symm y)) =
      e (mul (e.symm x₁) (e.symm y)) + e (mul (e.symm x₂) (e.symm y))
    rw [map_add, map_add, LinearMap.add_apply, map_add]
  map_smul' r x := by
    ext y
    change e (mul (e.symm (r • x)) (e.symm y)) = r • e (mul (e.symm x) (e.symm y))
    rw [map_smul, map_smul, LinearMap.smul_apply, map_smul]

private lemma mapQPreLieMul_apply {L L' : Type*} [LieRing L] [LieAlgebra ℂ L]
    [LieRing L'] [LieAlgebra ℂ L'] (e : L ≃ₗ⁅ℂ⁆ L')
    (mul : L →ₗ[ℂ] L →ₗ[ℂ] L) (x y : L') :
    mapQPreLieMul e mul x y = e (mul (e.symm x) (e.symm y)) := rfl

private lemma isCompatibleQPreLie_mapQPreLieMul {L L' : Type*} [LieRing L] [LieAlgebra ℂ L]
    [LieRing L'] [LieAlgebra ℂ L'] (e : L ≃ₗ⁅ℂ⁆ L') {q : ℂ}
    {mul : L →ₗ[ℂ] L →ₗ[ℂ] L} (hmul : IsCompatibleQPreLie q mul) :
    IsCompatibleQPreLie q (mapQPreLieMul e mul) := by
  obtain ⟨hqpre, hcomm⟩ := (isCompatibleQPreLie_def q mul).mp hmul
  have hcomm' : ∀ x y : L', commBracket (mapQPreLieMul e mul) x y = ⁅x, y⁆ := fun x y ↦ by
    rw [commBracket_apply, mapQPreLieMul_apply, mapQPreLieMul_apply, ← map_sub,
      ← commBracket_apply, hcomm, e.map_lie, e.apply_symm_apply, e.apply_symm_apply]
  rw [isCompatibleQPreLie_def]
  refine ⟨?_, hcomm'⟩
  rw [isQPreLie_iff]
  refine ⟨hqpre.ne_zero, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · have h1 := congrArg e (hqpre.eq_one (e.symm x) (e.symm y) (e.symm z))
    rw [map_smul, map_sub, hcomm] at h1
    simp only [mapQPreLieMul_apply, hcomm', e.symm_apply_apply, e.symm.map_lie]
    exact h1
  · have h2 := congrArg e (hqpre.eq_two (e.symm x) (e.symm y) (e.symm z))
    rw [map_smul, map_add, map_add, hcomm, hcomm, hcomm, map_zero] at h2
    simp only [mapQPreLieMul_apply, hcomm', e.symm.map_lie]
    exact h2

/-- Section 4 combined classification (lines 1509–1511): for any finite-dimensional complex simple
Lie algebra `L`, there exists a compatible $q$-pre-Lie algebra structure on `L` if and only if
either `q = 2`, or `q = -1` and `L` is isomorphic to `sl₂(ℂ)`. -/
theorem exists_isCompatibleQPreLie_of_isSimple_iff {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] [LieAlgebra.IsSimple ℂ L] (q : ℂ) :
    (∃ mul : L →ₗ[ℂ] L →ₗ[ℂ] L, IsCompatibleQPreLie q mul) ↔
      q = 2 ∨ (q = -1 ∧ Nonempty (L ≃ₗ⁅ℂ⁆ SpecialLinear.sl (Fin 2) ℂ)) := by
  by_cases h : Nonempty (L ≃ₗ⁅ℂ⁆ SpecialLinear.sl (Fin 2) ℂ)
  · obtain ⟨e⟩ := h
    have hex : (∃ mul : L →ₗ[ℂ] L →ₗ[ℂ] L, IsCompatibleQPreLie q mul) ↔
        ∃ mul' : SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ]
          SpecialLinear.sl (Fin 2) ℂ, IsCompatibleQPreLie q mul' :=
      ⟨fun ⟨mul, hmul⟩ ↦ ⟨mapQPreLieMul e mul, isCompatibleQPreLie_mapQPreLieMul e hmul⟩,
       fun ⟨mul', hmul'⟩ ↦ ⟨mapQPreLieMul e.symm mul',
         isCompatibleQPreLie_mapQPreLieMul e.symm hmul'⟩⟩
    rw [hex, exists_isCompatibleQPreLie_sl2_iff_two_or_neg_one]
    exact ⟨fun h2 ↦ h2.imp id fun h1 ↦ ⟨h1, ⟨e⟩⟩, fun h2 ↦ h2.imp id And.left⟩
  · have hempty : IsEmpty (L ≃ₗ⁅ℂ⁆ SpecialLinear.sl (Fin 2) ℂ) := not_nonempty_iff.mp h
    rw [exists_isCompatibleQPreLie_iff_of_isSimple_not_sl2 hempty]
    exact ⟨Or.inl, fun h2 ↦ h2.elim id fun h1 ↦ False.elim (h h1.2)⟩

/-- Non-vacuity witness showing that `SpecialLinear.sl (Fin 2) ℂ` admits compatible $q$-pre-Lie
algebra structures at both `q = 2` and `q = -1`. -/
theorem nonvacuity_sl2_compatible :
    (∃ mul : SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ]
        SpecialLinear.sl (Fin 2) ℂ, IsCompatibleQPreLie (2 : ℂ) mul) ∧
    (∃ mul : SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ]
        SpecialLinear.sl (Fin 2) ℂ, IsCompatibleQPreLie (-1 : ℂ) mul) :=
  ⟨⟨halfBracketMul, isCompatibleQPreLie_two_halfBracketMul (by norm_num)⟩,
   ⟨sl2NonRootGradedMul, isCompatibleQPreLie_sl2NonRootGradedMul⟩⟩

end CombinedSimpleAndNonVacuity

end Papers.arxiv_2607_08389
