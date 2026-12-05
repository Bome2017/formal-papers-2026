module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengyang Lu, Yanyong Hong, "On $q$-pre-Lie
   algebras", arXiv:2607.08389v3, https://arxiv.org/abs/2607.08389. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_08389/README.md.
-/

public import PaperLib.Algebra.Lie.DeltaDerivation.Basic
public import Papers.arxiv_2607_08389.Sl2RootGraded
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# $\frac{1}{q}$-Derivations of $\mathfrak{sl}_2(\mathbb{C})$

This module formalizes the characterization of $\frac{1}{q}$-derivations and invertible
$\frac{1}{q}$-derivations of $\mathfrak{sl}_2(\mathbb{C})$ from Section 4.2 of Chengyang Lu
and Yanyong Hong, "On $q$-pre-Lie algebras" (`arXiv:2607.08389v3`), proved over standard Lean
axioms.

## Main declarations

* `sl2_isDeltaDerivation_iff_basis`: basis characterization of `LieAlgebra.IsDeltaDerivation δ φ`
  on `SpecialLinear.sl (Fin 2) ℂ` via the three pairs `(e, f)`, `(e, h)`, and `(f, h)`.
* `sl2ParamMap`, `sl2ParamMap_def`, `sl2ParamMap_e12`, `sl2ParamMap_e21`, `sl2ParamMap_h1`:
  explicit five-parameter family of linear endomorphisms of `sl₂(ℂ)` from
  Lemma `\ref{lem:q-derivation-equations}`.
* `isDeltaDerivation_inv_sl2_iff`: Lemma `\ref{lem:q-derivation-equations}` characterizing all
  `q⁻¹`-derivations of `sl₂(ℂ)` for `q ≠ 0` by `sl2ParamMap` and
  Eqs. `\ref{condition-1}`–`\ref{condition-3}`.
* `sl2NegOneDetPoly`, `det_toMatrix_sl2ParamMap_neg_one`, `bijective_sl2ParamMap_neg_one_iff`,
  `sl2ParamMap_two_eq_smul_id`, `not_bijective_sl2ParamMap_one`: determinant formulas and
  invertibility criteria at `q = 2`, `q = 1`, and `q = -1`.
* `eq_two_or_neg_one_of_isDeltaDerivation_inv_of_bijective`,
  `isDeltaDerivation_inv_two_bijective_iff`, `isDeltaDerivation_neg_one_bijective_iff`:
  Proposition `\ref{pro:invertible-q-derivations}` classifying all invertible `q⁻¹`-derivations
  of `sl₂(ℂ)`.

## Source correspondence

* `q-pre-Lie_algebras-11-13-Final-1.tex` (`arXiv:2607.08389v3`):
  Section 4.2, Definition, Lemma `\ref{lem:q-derivation-equations}`
  (lines 1624–1649, Eqs. `\ref{condition-1}`–`\ref{condition-3}`), and Proposition
  `\ref{pro:invertible-q-derivations}` (lines 1651–1679, Eq. `\ref{case:q=-1}`).
-/

public section

namespace Papers.arxiv_2607_08389

open LieAlgebra LinearMap Module

section BasisHelpers

private abbrev sl2 := SpecialLinear.sl (Fin 2) ℂ

private lemma sl2_val_add (x y : sl2) (i j : Fin 2) :
    (x + y).val i j = x.val i j + y.val i j := rfl

private lemma sl2_val_sub (x y : sl2) (i j : Fin 2) :
    (x - y).val i j = x.val i j - y.val i j := rfl

private lemma sl2_val_neg (x : sl2) (i j : Fin 2) :
    (-x).val i j = -x.val i j := rfl

private lemma sl2_val_smul (c : ℂ) (x : sl2) (i j : Fin 2) :
    (c • x).val i j = c * x.val i j := rfl

private lemma sl2E12_val_01 : sl2E12.val 0 1 = 1 := by
  rw [sl2E12_def, TauCeti.slFinTwoBasis_zero, SpecialLinear.val_single]; simp

private lemma sl2E12_val_10 : sl2E12.val 1 0 = 0 := by
  rw [sl2E12_def, TauCeti.slFinTwoBasis_zero, SpecialLinear.val_single]; simp

private lemma sl2E12_val_00 : sl2E12.val 0 0 = 0 := by
  rw [sl2E12_def, TauCeti.slFinTwoBasis_zero, SpecialLinear.val_single]; simp

private lemma sl2E21_val_01 : sl2E21.val 0 1 = 0 := by
  rw [sl2E21_def, TauCeti.slFinTwoBasis_one, SpecialLinear.val_single]; simp

private lemma sl2E21_val_10 : sl2E21.val 1 0 = 1 := by
  rw [sl2E21_def, TauCeti.slFinTwoBasis_one, SpecialLinear.val_single]; simp

private lemma sl2E21_val_00 : sl2E21.val 0 0 = 0 := by
  rw [sl2E21_def, TauCeti.slFinTwoBasis_one, SpecialLinear.val_single]; simp

private lemma sl2H1_val_01 : sl2H1.val 0 1 = 0 := by
  rw [sl2H1_def, TauCeti.slFinTwoBasis_two, SpecialLinear.val_singleSubSingle]; simp

private lemma sl2H1_val_10 : sl2H1.val 1 0 = 0 := by
  rw [sl2H1_def, TauCeti.slFinTwoBasis_two, SpecialLinear.val_singleSubSingle]; simp

private lemma sl2H1_val_00 : sl2H1.val 0 0 = 1 := by
  rw [sl2H1_def, TauCeti.slFinTwoBasis_two, SpecialLinear.val_singleSubSingle]; simp

private lemma sl2_combo_val_01 (a b c : ℂ) :
    (a • sl2E12 + b • sl2E21 + c • sl2H1).val 0 1 = a := by
  simp [sl2_val_add, sl2_val_smul, sl2E12_val_01, sl2E21_val_01, sl2H1_val_01]

private lemma sl2_combo_val_10 (a b c : ℂ) :
    (a • sl2E12 + b • sl2E21 + c • sl2H1).val 1 0 = b := by
  simp [sl2_val_add, sl2_val_smul, sl2E12_val_10, sl2E21_val_10, sl2H1_val_10]

private lemma sl2_combo_val_00 (a b c : ℂ) :
    (a • sl2E12 + b • sl2E21 + c • sl2H1).val 0 0 = c := by
  simp [sl2_val_add, sl2_val_smul, sl2E12_val_00, sl2E21_val_00, sl2H1_val_00]

private lemma sl2_combo_eq_iff (a₁ b₁ c₁ a₂ b₂ c₂ : ℂ) :
    a₁ • sl2E12 + b₁ • sl2E21 + c₁ • sl2H1 = a₂ • sl2E12 + b₂ • sl2E21 + c₂ • sl2H1 ↔
      a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · have h01 := congrArg (fun x : sl2 ↦ x.val 0 1) h
      simpa [sl2_combo_val_01] using h01
    · have h10 := congrArg (fun x : sl2 ↦ x.val 1 0) h
      simpa [sl2_combo_val_10] using h10
    · have h00 := congrArg (fun x : sl2 ↦ x.val 0 0) h
      simpa [sl2_combo_val_00] using h00
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

private lemma sl2_repr_combo (a b c : ℂ) :
    (TauCeti.slFinTwoBasis ℂ).repr (a • sl2E12 + b • sl2E21 + c • sl2H1) 0 = a ∧
    (TauCeti.slFinTwoBasis ℂ).repr (a • sl2E12 + b • sl2E21 + c • sl2H1) 1 = b ∧
    (TauCeti.slFinTwoBasis ℂ).repr (a • sl2E12 + b • sl2E21 + c • sl2H1) 2 = c := by
  rw [sl2E12_def, sl2E21_def, sl2H1_def]
  simp only [map_add, map_smul, Module.Basis.repr_self, Finsupp.coe_add, Finsupp.coe_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

private lemma sl2_linearMap_ext {φ ψ : sl2 →ₗ[ℂ] sl2}
    (he : φ sl2E12 = ψ sl2E12) (hf : φ sl2E21 = ψ sl2E21) (hh : φ sl2H1 = ψ sl2H1) :
    φ = ψ := by
  apply (TauCeti.slFinTwoBasis ℂ).ext
  intro i
  fin_cases i
  · simpa [sl2E12_def] using he
  · simpa [sl2E21_def] using hf
  · simpa [sl2H1_def] using hh

private lemma sl2_deltaDer_pair_self (δ : ℂ) (φ : sl2 →ₗ[ℂ] sl2) (x : sl2) :
    φ ⁅x, x⁆ = δ • (⁅φ x, x⁆ + ⁅x, φ x⁆) := by
  rw [lie_self, map_zero, ← lie_skew (φ x) x, neg_add_cancel, smul_zero]

private lemma sl2_deltaDer_pair_symm {δ : ℂ} {φ : sl2 →ₗ[ℂ] sl2} {x y : sl2}
    (h : φ ⁅x, y⁆ = δ • (⁅φ x, y⁆ + ⁅x, φ y⁆)) :
    φ ⁅y, x⁆ = δ • (⁅φ y, x⁆ + ⁅y, φ x⁆) := by
  have hyx : ⁅y, x⁆ = -⁅x, y⁆ := by rw [← lie_skew]
  have h1 : ⁅φ y, x⁆ = -⁅x, φ y⁆ := by rw [← lie_skew]
  have h2 : ⁅y, φ x⁆ = -⁅φ x, y⁆ := by rw [← lie_skew]
  rw [hyx, map_neg, h, ← smul_neg, neg_add, h1, h2, add_comm]

private lemma sl2_deltaDer_pair_add_left {δ : ℂ} {φ : sl2 →ₗ[ℂ] sl2} {x₁ x₂ y : sl2}
    (h₁ : φ ⁅x₁, y⁆ = δ • (⁅φ x₁, y⁆ + ⁅x₁, φ y⁆))
    (h₂ : φ ⁅x₂, y⁆ = δ • (⁅φ x₂, y⁆ + ⁅x₂, φ y⁆)) :
    φ ⁅x₁ + x₂, y⁆ = δ • (⁅φ (x₁ + x₂), y⁆ + ⁅x₁ + x₂, φ y⁆) := by
  rw [add_lie, map_add, h₁, h₂, map_add, add_lie, add_lie, ← smul_add]
  congr 1
  abel

private lemma sl2_deltaDer_pair_smul_left {δ : ℂ} {φ : sl2 →ₗ[ℂ] sl2} {c : ℂ} {x y : sl2}
    (h : φ ⁅x, y⁆ = δ • (⁅φ x, y⁆ + ⁅x, φ y⁆)) :
    φ ⁅c • x, y⁆ = δ • (⁅φ (c • x), y⁆ + ⁅c • x, φ y⁆) := by
  rw [smul_lie, map_smul, h, map_smul, smul_lie, smul_lie, ← smul_add, smul_comm]

private lemma sl2_deltaDer_pair_add_right {δ : ℂ} {φ : sl2 →ₗ[ℂ] sl2} {x y₁ y₂ : sl2}
    (h₁ : φ ⁅x, y₁⁆ = δ • (⁅φ x, y₁⁆ + ⁅x, φ y₁⁆))
    (h₂ : φ ⁅x, y₂⁆ = δ • (⁅φ x, y₂⁆ + ⁅x, φ y₂⁆)) :
    φ ⁅x, y₁ + y₂⁆ = δ • (⁅φ x, y₁ + y₂⁆ + ⁅x, φ (y₁ + y₂)⁆) := by
  rw [lie_add, map_add, h₁, h₂, map_add, lie_add, lie_add, ← smul_add]
  congr 1
  abel

private lemma sl2_deltaDer_pair_smul_right {δ : ℂ} {φ : sl2 →ₗ[ℂ] sl2} {c : ℂ} {x y : sl2}
    (h : φ ⁅x, y⁆ = δ • (⁅φ x, y⁆ + ⁅x, φ y⁆)) :
    φ ⁅x, c • y⁆ = δ • (⁅φ x, c • y⁆ + ⁅x, φ (c • y)⁆) := by
  rw [lie_smul, map_smul, h, map_smul, lie_smul, lie_smul, ← smul_add, smul_comm]

/-- A linear endomorphism of `sl₂(ℂ)` is a `δ`-derivation if and only if the `δ`-derivation
identity holds on the three basis pairs `(e₁₂, e₂₁)`, `(e₁₂, h₁)`, and `(e₂₁, h₁)`. -/
theorem sl2_isDeltaDerivation_iff_basis (δ : ℂ)
    (φ : SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ) :
    LieAlgebra.IsDeltaDerivation δ φ ↔
      φ ⁅sl2E12, sl2E21⁆ = δ • (⁅φ sl2E12, sl2E21⁆ + ⁅sl2E12, φ sl2E21⁆) ∧
      φ ⁅sl2E12, sl2H1⁆ = δ • (⁅φ sl2E12, sl2H1⁆ + ⁅sl2E12, φ sl2H1⁆) ∧
      φ ⁅sl2E21, sl2H1⁆ = δ • (⁅φ sl2E21, sl2H1⁆ + ⁅sl2E21, φ sl2H1⁆) := by
  rw [LieAlgebra.isDeltaDerivation_iff]
  constructor
  · intro h
    exact ⟨h sl2E12 sl2E21, h sl2E12 sl2H1, h sl2E21 sl2H1⟩
  · rintro ⟨h12, h13, h23⟩ x y
    have hfor_y : ∀ a : sl2,
        (φ ⁅a, sl2E12⁆ = δ • (⁅φ a, sl2E12⁆ + ⁅a, φ sl2E12⁆)) →
        (φ ⁅a, sl2E21⁆ = δ • (⁅φ a, sl2E21⁆ + ⁅a, φ sl2E21⁆)) →
        (φ ⁅a, sl2H1⁆ = δ • (⁅φ a, sl2H1⁆ + ⁅a, φ sl2H1⁆)) →
        φ ⁅a, y⁆ = δ • (⁅φ a, y⁆ + ⁅a, φ y⁆) := by
      intro a ha1 ha2 ha3
      rw [sl2_eq_smul_add y]
      exact sl2_deltaDer_pair_add_right
        (sl2_deltaDer_pair_add_right
          (sl2_deltaDer_pair_smul_right ha1)
          (sl2_deltaDer_pair_smul_right ha2))
        (sl2_deltaDer_pair_smul_right ha3)
    rw [sl2_eq_smul_add x]
    refine sl2_deltaDer_pair_add_left
      (sl2_deltaDer_pair_add_left
        (sl2_deltaDer_pair_smul_left ?_)
        (sl2_deltaDer_pair_smul_left ?_))
      (sl2_deltaDer_pair_smul_left ?_)
    · exact hfor_y sl2E12 (sl2_deltaDer_pair_self δ φ sl2E12) h12 h13
    · exact hfor_y sl2E21 (sl2_deltaDer_pair_symm h12) (sl2_deltaDer_pair_self δ φ sl2E21) h23
    · exact hfor_y sl2H1 (sl2_deltaDer_pair_symm h13) (sl2_deltaDer_pair_symm h23)
        (sl2_deltaDer_pair_self δ φ sl2H1)

end BasisHelpers

section ParamMapAndEquations

/-- The five-parameter family of linear endomorphisms of `sl₂(ℂ)` defined on the standard basis
`{e₁₂, e₂₁, h₁}` by `e ↦ k₁ e + k₂ f + k₃ h`, `f ↦ k₄ e + (q² - q - 1) k₁ f + k₅ h`, and
`h ↦ -2 q k₅ e - 2 q k₃ f + (q - 1) k₁ h`. -/
noncomputable def sl2ParamMap (q k₁ k₂ k₃ k₄ k₅ : ℂ) :
    SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ :=
  (TauCeti.slFinTwoBasis ℂ).constr ℂ
    ![k₁ • sl2E12 + k₂ • sl2E21 + k₃ • sl2H1,
      k₄ • sl2E12 + ((q ^ 2 - q - 1) * k₁) • sl2E21 + k₅ • sl2H1,
      (-2 * q * k₅) • sl2E12 + (-2 * q * k₃) • sl2E21 + ((q - 1) * k₁) • sl2H1]

/-- Definitional unfolding of `sl2ParamMap`. -/
theorem sl2ParamMap_def (q k₁ k₂ k₃ k₄ k₅ : ℂ) :
    sl2ParamMap q k₁ k₂ k₃ k₄ k₅ =
      (TauCeti.slFinTwoBasis ℂ).constr ℂ
        ![k₁ • sl2E12 + k₂ • sl2E21 + k₃ • sl2H1,
          k₄ • sl2E12 + ((q ^ 2 - q - 1) * k₁) • sl2E21 + k₅ • sl2H1,
          (-2 * q * k₅) • sl2E12 + (-2 * q * k₃) • sl2E21 + ((q - 1) * k₁) • sl2H1] := by
  unfold sl2ParamMap
  rfl

/-- Evaluation of `sl2ParamMap` on `sl2E12`. -/
@[simp] theorem sl2ParamMap_e12 (q k₁ k₂ k₃ k₄ k₅ : ℂ) :
    sl2ParamMap q k₁ k₂ k₃ k₄ k₅ sl2E12 =
      k₁ • sl2E12 + k₂ • sl2E21 + k₃ • sl2H1 := by
  rw [sl2ParamMap_def, sl2E12_def, Module.Basis.constr_basis]
  rfl

/-- Evaluation of `sl2ParamMap` on `sl2E21`. -/
@[simp] theorem sl2ParamMap_e21 (q k₁ k₂ k₃ k₄ k₅ : ℂ) :
    sl2ParamMap q k₁ k₂ k₃ k₄ k₅ sl2E21 =
      k₄ • sl2E12 + ((q ^ 2 - q - 1) * k₁) • sl2E21 + k₅ • sl2H1 := by
  rw [sl2ParamMap_def, sl2E21_def, Module.Basis.constr_basis]
  rfl

/-- Evaluation of `sl2ParamMap` on `sl2H1`. -/
@[simp] theorem sl2ParamMap_h1 (q k₁ k₂ k₃ k₄ k₅ : ℂ) :
    sl2ParamMap q k₁ k₂ k₃ k₄ k₅ sl2H1 =
      (-2 * q * k₅) • sl2E12 + (-2 * q * k₃) • sl2E21 + ((q - 1) * k₁) • sl2H1 := by
  rw [sl2ParamMap_def, sl2H1_def, Module.Basis.constr_basis]
  rfl

private lemma sl2_bracket_ef_rhs (a₁ a₂ a₃ b₁ b₂ b₃ : ℂ) :
    ⁅a₁ • sl2E12 + a₂ • sl2E21 + a₃ • sl2H1, sl2E21⁆ +
      ⁅sl2E12, b₁ • sl2E12 + b₂ • sl2E21 + b₃ • sl2H1⁆ =
      (-2 * b₃) • sl2E12 + (-2 * a₃) • sl2E21 + (a₁ + b₂) • sl2H1 := by
  simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero, zero_add, add_zero,
    lie_sl2E12_sl2E21, lie_sl2H1_sl2E21, lie_sl2E12_sl2H1]
  apply sl2_ext
  · simp [sl2_val_add, sl2_val_neg, sl2_val_smul, sl2E12_val_01, sl2E21_val_01, sl2H1_val_01]; ring
  · simp [sl2_val_add, sl2_val_neg, sl2_val_smul, sl2E12_val_10, sl2E21_val_10, sl2H1_val_10]; ring
  · simp [sl2_val_add, sl2_val_neg, sl2_val_smul, sl2E12_val_00, sl2E21_val_00, sl2H1_val_00]

private lemma sl2_bracket_eh_rhs (a₁ a₂ a₃ c₁ c₂ c₃ : ℂ) :
    ⁅a₁ • sl2E12 + a₂ • sl2E21 + a₃ • sl2H1, sl2H1⁆ +
      ⁅sl2E12, c₁ • sl2E12 + c₂ • sl2E21 + c₃ • sl2H1⁆ =
      (-2 * a₁ - 2 * c₃) • sl2E12 + (2 * a₂) • sl2E21 + c₂ • sl2H1 := by
  simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero, zero_add, add_zero,
    lie_sl2E12_sl2H1, lie_sl2E21_sl2H1, lie_sl2E12_sl2E21]
  apply sl2_ext
  · simp [sl2_val_add, sl2_val_neg, sl2_val_smul, sl2E12_val_01, sl2E21_val_01, sl2H1_val_01]; ring
  · simp [sl2_val_add, sl2_val_neg, sl2_val_smul, sl2E12_val_10, sl2E21_val_10, sl2H1_val_10]; ring
  · simp [sl2_val_add, sl2_val_neg, sl2_val_smul, sl2E12_val_00, sl2E21_val_00, sl2H1_val_00]

private lemma sl2_bracket_fh_rhs (b₁ b₂ b₃ c₁ c₂ c₃ : ℂ) :
    ⁅b₁ • sl2E12 + b₂ • sl2E21 + b₃ • sl2H1, sl2H1⁆ +
      ⁅sl2E21, c₁ • sl2E12 + c₂ • sl2E21 + c₃ • sl2H1⁆ =
      (-2 * b₁) • sl2E12 + (2 * b₂ + 2 * c₃) • sl2E21 + (-c₁) • sl2H1 := by
  simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero, add_zero,
    lie_sl2E12_sl2H1, lie_sl2E21_sl2H1, lie_sl2E21_sl2E12]
  apply sl2_ext
  · simp [sl2_val_add, sl2_val_neg, sl2_val_smul, sl2E12_val_01, sl2E21_val_01, sl2H1_val_01]; ring
  · simp [sl2_val_add, sl2_val_neg, sl2_val_smul, sl2E12_val_10, sl2E21_val_10, sl2H1_val_10]; ring
  · simp [sl2_val_add, sl2_val_neg, sl2_val_smul, sl2E12_val_00, sl2E21_val_00, sl2H1_val_00]

private lemma sl2_eq_inv_smul_iff {q : ℂ} (hq : q ≠ 0) (u v : sl2) :
    u = q⁻¹ • v ↔ q • u = v := by
  constructor
  · intro h
    rw [h, smul_smul, mul_inv_cancel₀ hq, one_smul]
  · intro h
    rw [← h, smul_smul, inv_mul_cancel₀ hq, one_smul]

private lemma sl2_smul_combo (c a b d : ℂ) :
    c • (a • sl2E12 + b • sl2E21 + d • sl2H1) =
      (c * a) • sl2E12 + (c * b) • sl2E21 + (c * d) • sl2H1 := by
  simp only [smul_add, smul_smul]

/-- Characterization of all `q⁻¹`-derivations of `sl₂(ℂ)` for `q ≠ 0` in terms of `sl2ParamMap`
and five polynomial constraints on the coefficients. -/
theorem isDeltaDerivation_inv_sl2_iff {q : ℂ} (hq : q ≠ 0)
    (φ : SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ) :
    LieAlgebra.IsDeltaDerivation q⁻¹ φ ↔
      ∃ k₁ k₂ k₃ k₄ k₅ : ℂ,
        φ = sl2ParamMap q k₁ k₂ k₃ k₄ k₅ ∧
        (q - 1) * (q + 1) * (q - 2) * k₁ = 0 ∧
        (q + 1) * k₂ = 0 ∧
        (q + 1) * k₄ = 0 ∧
        (q ^ 2 - 1) * k₃ = 0 ∧
        (q ^ 2 - 1) * k₅ = 0 := by
  rw [sl2_isDeltaDerivation_iff_basis]
  constructor
  · rintro ⟨hef, heh, hfh⟩
    set a₁ : ℂ := (φ sl2E12).val 0 1
    set a₂ : ℂ := (φ sl2E12).val 1 0
    set a₃ : ℂ := (φ sl2E12).val 0 0
    set b₁ : ℂ := (φ sl2E21).val 0 1
    set b₂ : ℂ := (φ sl2E21).val 1 0
    set b₃ : ℂ := (φ sl2E21).val 0 0
    set c₁ : ℂ := (φ sl2H1).val 0 1
    set c₂ : ℂ := (φ sl2H1).val 1 0
    set c₃ : ℂ := (φ sl2H1).val 0 0
    have hφe : φ sl2E12 = a₁ • sl2E12 + a₂ • sl2E21 + a₃ • sl2H1 := sl2_eq_smul_add (φ sl2E12)
    have hφf : φ sl2E21 = b₁ • sl2E12 + b₂ • sl2E21 + b₃ • sl2H1 := sl2_eq_smul_add (φ sl2E21)
    have hφh : φ sl2H1 = c₁ • sl2E12 + c₂ • sl2E21 + c₃ • sl2H1 := sl2_eq_smul_add (φ sl2H1)
    rw [lie_sl2E12_sl2E21, sl2_eq_inv_smul_iff hq, hφe, hφf, hφh, sl2_smul_combo,
      sl2_bracket_ef_rhs, sl2_combo_eq_iff] at hef
    rw [lie_sl2E12_sl2H1, map_neg, map_smul, sl2_eq_inv_smul_iff hq, hφe, hφh,
      smul_neg, smul_smul, ← neg_smul, sl2_smul_combo, sl2_bracket_eh_rhs,
      sl2_combo_eq_iff] at heh
    rw [lie_sl2E21_sl2H1, map_smul, sl2_eq_inv_smul_iff hq, hφf, hφh,
      smul_smul, sl2_smul_combo, sl2_bracket_fh_rhs, sl2_combo_eq_iff] at hfh
    rcases hef with ⟨hef1, hef2, hef3⟩
    rcases heh with ⟨heh1, heh2, heh3⟩
    rcases hfh with ⟨hfh1, hfh2, hfh3⟩
    have hc3 : c₃ = (q - 1) * a₁ := by linear_combination (1 / 2 : ℂ) * heh1
    have hc2 : c₂ = -2 * q * a₃ := by linear_combination -heh3
    have hc1 : c₁ = -2 * q * b₃ := by linear_combination hfh3
    have hb2 : b₂ = (q ^ 2 - q - 1) * a₁ := by linear_combination -hef3 + q * hc3
    have hk1 : (q - 1) * (q + 1) * (q - 2) * a₁ = 0 := by
      linear_combination (1 / 2 : ℂ) * hfh2 - (q - 1) * hb2 + hc3
    have hk2 : (q + 1) * a₂ = 0 := by linear_combination -(1 / 2 : ℂ) * heh2
    have hk4 : (q + 1) * b₁ = 0 := by linear_combination (1 / 2 : ℂ) * hfh1
    have hk3 : (q ^ 2 - 1) * a₃ = 0 := by
      linear_combination -(1 / 2 : ℂ) * hef2 + (1 / 2 : ℂ) * q * hc2
    have hk5 : (q ^ 2 - 1) * b₃ = 0 := by
      linear_combination -(1 / 2 : ℂ) * hef1 + (1 / 2 : ℂ) * q * hc1
    refine ⟨a₁, a₂, a₃, b₁, b₃, ?_, hk1, hk2, hk4, hk3, hk5⟩
    apply sl2_linearMap_ext
    · rw [sl2ParamMap_e12, hφe]
    · rw [sl2ParamMap_e21, hφf, hb2]
    · rw [sl2ParamMap_h1, hφh, hc1, hc2, hc3]
  · rintro ⟨k₁, k₂, k₃, k₄, k₅, rfl, hk1, hk2, hk4, hk3, hk5⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [lie_sl2E12_sl2E21, sl2_eq_inv_smul_iff hq, sl2ParamMap_e12, sl2ParamMap_e21,
        sl2ParamMap_h1, sl2_smul_combo, sl2_bracket_ef_rhs, sl2_combo_eq_iff]
      refine ⟨?_, ?_, ?_⟩
      · linear_combination -2 * hk5
      · linear_combination -2 * hk3
      · ring
    · rw [lie_sl2E12_sl2H1, map_neg, map_smul, sl2_eq_inv_smul_iff hq, sl2ParamMap_e12,
        sl2ParamMap_h1, smul_neg, smul_smul, ← neg_smul, sl2_smul_combo, sl2_bracket_eh_rhs,
        sl2_combo_eq_iff]
      refine ⟨?_, ?_, ?_⟩
      · ring
      · linear_combination -2 * hk2
      · ring
    · rw [lie_sl2E21_sl2H1, map_smul, sl2_eq_inv_smul_iff hq, sl2ParamMap_e21, sl2ParamMap_h1,
        smul_smul, sl2_smul_combo, sl2_bracket_fh_rhs, sl2_combo_eq_iff]
      refine ⟨?_, ?_, ?_⟩
      · linear_combination 2 * hk4
      · linear_combination 2 * hk1
      · ring

end ParamMapAndEquations

section DeterminantAndInvertibility

/-- The cubic polynomial whose nonvanishing characterizes invertibility of `(-1)`-derivations
of `sl₂(ℂ)`. -/
def sl2NegOneDetPoly (k₁ k₂ k₃ k₄ k₅ : ℂ) : ℂ :=
  -k₁ ^ 3 + k₁ * k₂ * k₄ - 2 * k₁ * k₃ * k₅ + k₄ * k₃ ^ 2 + k₂ * k₅ ^ 2

/-- Definitional unfolding of `sl2NegOneDetPoly`. -/
theorem sl2NegOneDetPoly_def (k₁ k₂ k₃ k₄ k₅ : ℂ) :
    sl2NegOneDetPoly k₁ k₂ k₃ k₄ k₅ =
      -k₁ ^ 3 + k₁ * k₂ * k₄ - 2 * k₁ * k₃ * k₅ + k₄ * k₃ ^ 2 + k₂ * k₅ ^ 2 := by
  unfold sl2NegOneDetPoly
  rfl

private lemma bijective_iff_det_toMatrix_ne_zero (φ : sl2 →ₗ[ℂ] sl2) :
    Function.Bijective φ ↔
      (LinearMap.toMatrix (TauCeti.slFinTwoBasis ℂ) (TauCeti.slFinTwoBasis ℂ) φ).det ≠ 0 := by
  rw [← Module.End.isUnit_iff,
    ← MulEquiv.isUnit_map (LinearMap.toMatrixAlgEquiv (TauCeti.slFinTwoBasis ℂ)).toMulEquiv]
  change IsUnit (LinearMap.toMatrix (TauCeti.slFinTwoBasis ℂ) (TauCeti.slFinTwoBasis ℂ) φ) ↔ _
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

private lemma toMatrix_sl2ParamMap_entries (q k₁ k₂ k₃ k₄ k₅ : ℂ) :
    let M := LinearMap.toMatrix (TauCeti.slFinTwoBasis ℂ) (TauCeti.slFinTwoBasis ℂ)
      (sl2ParamMap q k₁ k₂ k₃ k₄ k₅)
    M 0 0 = k₁ ∧ M 1 0 = k₂ ∧ M 2 0 = k₃ ∧
    M 0 1 = k₄ ∧ M 1 1 = (q ^ 2 - q - 1) * k₁ ∧ M 2 1 = k₅ ∧
    M 0 2 = -2 * q * k₅ ∧ M 1 2 = -2 * q * k₃ ∧ M 2 2 = (q - 1) * k₁ := by
  intro M
  have h0 : sl2ParamMap q k₁ k₂ k₃ k₄ k₅ (TauCeti.slFinTwoBasis ℂ 0) =
      k₁ • sl2E12 + k₂ • sl2E21 + k₃ • sl2H1 := by
    rw [← sl2E12_def, sl2ParamMap_e12]
  have h1 : sl2ParamMap q k₁ k₂ k₃ k₄ k₅ (TauCeti.slFinTwoBasis ℂ 1) =
      k₄ • sl2E12 + ((q ^ 2 - q - 1) * k₁) • sl2E21 + k₅ • sl2H1 := by
    rw [← sl2E21_def, sl2ParamMap_e21]
  have h2 : sl2ParamMap q k₁ k₂ k₃ k₄ k₅ (TauCeti.slFinTwoBasis ℂ 2) =
      (-2 * q * k₅) • sl2E12 + (-2 * q * k₃) • sl2E21 + ((q - 1) * k₁) • sl2H1 := by
    rw [← sl2H1_def, sl2ParamMap_h1]
  have hr0 := sl2_repr_combo k₁ k₂ k₃
  have hr1 := sl2_repr_combo k₄ ((q ^ 2 - q - 1) * k₁) k₅
  have hr2 := sl2_repr_combo (-2 * q * k₅) (-2 * q * k₃) ((q - 1) * k₁)
  simp only [M, LinearMap.toMatrix_apply, h0, h1, h2]
  exact ⟨hr0.1, hr0.2.1, hr0.2.2, hr1.1, hr1.2.1, hr1.2.2, hr2.1, hr2.2.1, hr2.2.2⟩

/-- At `q = 2` with `k₂ = k₃ = k₄ = k₅ = 0`, `sl2ParamMap` is scalar multiplication by `k₁`. -/
theorem sl2ParamMap_two_eq_smul_id (k₁ : ℂ) :
    sl2ParamMap 2 k₁ 0 0 0 0 = k₁ • LinearMap.id := by
  apply sl2_linearMap_ext
  · rw [sl2ParamMap_e12]; simp
  · rw [sl2ParamMap_e21]; norm_num
  · rw [sl2ParamMap_h1]; norm_num

/-- At `q = 1` with `k₂ = k₄ = 0`, `sl2ParamMap` annihilates the element
`k₅ e₁₂ - k₃ e₂₁ + 2⁻¹ k₁ h₁`. -/
theorem sl2ParamMap_one_apply_ker (k₁ k₃ k₅ : ℂ) :
    sl2ParamMap 1 k₁ 0 k₃ 0 k₅ (k₅ • sl2E12 - k₃ • sl2E21 + (2⁻¹ * k₁) • sl2H1) = 0 := by
  simp only [map_add, map_sub, map_smul, sl2ParamMap_e12, sl2ParamMap_e21, sl2ParamMap_h1]
  apply sl2_ext
  · simp [sl2_val_add, sl2_val_sub, sl2_val_smul, sl2E12_val_01, sl2E21_val_01, sl2H1_val_01]
    ring
  · simp [sl2_val_add, sl2_val_sub, sl2_val_smul, sl2E12_val_10, sl2E21_val_10, sl2H1_val_10]
    ring
  · simp [sl2_val_add, sl2_val_sub, sl2_val_smul, sl2E12_val_00, sl2E21_val_00, sl2H1_val_00]
    ring

/-- The matrix determinant of `sl2ParamMap 1 k₁ 0 k₃ 0 k₅` vanishes identically. -/
theorem det_toMatrix_sl2ParamMap_one (k₁ k₃ k₅ : ℂ) :
    (LinearMap.toMatrix (TauCeti.slFinTwoBasis ℂ) (TauCeti.slFinTwoBasis ℂ)
      (sl2ParamMap 1 k₁ 0 k₃ 0 k₅)).det = 0 := by
  rcases toMatrix_sl2ParamMap_entries 1 k₁ 0 k₃ 0 k₅ with
    ⟨h00, h10, h20, h01, h11, h21, h02, h12, h22⟩
  rw [Matrix.det_fin_three, h00, h10, h20, h01, h11, h21, h02, h12, h22]
  ring

/-- No `1`-derivation of `sl₂(ℂ)` of the form `sl2ParamMap 1 k₁ 0 k₃ 0 k₅` is bijective. -/
theorem not_bijective_sl2ParamMap_one (k₁ k₃ k₅ : ℂ) :
    ¬ Function.Bijective (sl2ParamMap 1 k₁ 0 k₃ 0 k₅) := by
  rw [bijective_iff_det_toMatrix_ne_zero, det_toMatrix_sl2ParamMap_one]
  exact not_not.mpr rfl

/-- Determinant formula for `sl2ParamMap (-1)` in the standard basis `{e₁₂, e₂₁, h₁}`:
`det(φ) = 2 * sl2NegOneDetPoly k₁ k₂ k₃ k₄ k₅`. -/
theorem det_toMatrix_sl2ParamMap_neg_one (k₁ k₂ k₃ k₄ k₅ : ℂ) :
    (LinearMap.toMatrix (TauCeti.slFinTwoBasis ℂ) (TauCeti.slFinTwoBasis ℂ)
      (sl2ParamMap (-1) k₁ k₂ k₃ k₄ k₅)).det = 2 * sl2NegOneDetPoly k₁ k₂ k₃ k₄ k₅ := by
  rcases toMatrix_sl2ParamMap_entries (-1) k₁ k₂ k₃ k₄ k₅ with
    ⟨h00, h10, h20, h01, h11, h21, h02, h12, h22⟩
  rw [Matrix.det_fin_three, sl2NegOneDetPoly_def, h00, h10, h20, h01, h11, h21, h02, h12, h22]
  ring

/-- `sl2ParamMap (-1) k₁ k₂ k₃ k₄ k₅` is bijective if and only if
`sl2NegOneDetPoly k₁ k₂ k₃ k₄ k₅ ≠ 0`. -/
theorem bijective_sl2ParamMap_neg_one_iff (k₁ k₂ k₃ k₄ k₅ : ℂ) :
    Function.Bijective (sl2ParamMap (-1) k₁ k₂ k₃ k₄ k₅) ↔
      sl2NegOneDetPoly k₁ k₂ k₃ k₄ k₅ ≠ 0 := by
  rw [bijective_iff_det_toMatrix_ne_zero, det_toMatrix_sl2ParamMap_neg_one, mul_ne_zero_iff]
  simp

/-- An invertible `q⁻¹`-derivation of `sl₂(ℂ)` exists only when `q = 2` or `q = -1`. -/
theorem eq_two_or_neg_one_of_isDeltaDerivation_inv_of_bijective {q : ℂ} (hq : q ≠ 0)
    {φ : SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ}
    (hφ : LieAlgebra.IsDeltaDerivation q⁻¹ φ) (hbij : Function.Bijective φ) :
    q = 2 ∨ q = -1 := by
  rw [isDeltaDerivation_inv_sl2_iff hq] at hφ
  rcases hφ with ⟨k₁, k₂, k₃, k₄, k₅, rfl, hk1, hk2, hk4, hk3, hk5⟩
  by_contra hq'
  push Not at hq'
  rcases hq' with ⟨hq2, hqm1⟩
  have hqp1 : q + 1 ≠ 0 := by
    intro h
    apply hqm1
    linear_combination h
  have hk2' : k₂ = 0 := (mul_eq_zero.mp hk2).resolve_left hqp1
  have hk4' : k₄ = 0 := (mul_eq_zero.mp hk4).resolve_left hqp1
  by_cases hq1 : q = 1
  · subst hq1
    subst hk2'
    subst hk4'
    exact not_bijective_sl2ParamMap_one k₁ k₃ k₅ hbij
  · have hqm1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
    have hqm2' : q - 2 ≠ 0 := sub_ne_zero.mpr hq2
    have hq2m1 : q ^ 2 - 1 ≠ 0 := by
      have hfac : q ^ 2 - 1 = (q - 1) * (q + 1) := by ring
      rw [hfac]
      exact mul_ne_zero hqm1' hqp1
    have hk1' : k₁ = 0 := by
      have hprod : (q - 1) * (q + 1) * (q - 2) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hqm1' hqp1) hqm2'
      exact (mul_eq_zero.mp hk1).resolve_left hprod
    have hk3' : k₃ = 0 := (mul_eq_zero.mp hk3).resolve_left hq2m1
    have hk5' : k₅ = 0 := (mul_eq_zero.mp hk5).resolve_left hq2m1
    subst hk1' hk2' hk3' hk4' hk5'
    have hzero : sl2ParamMap q 0 0 0 0 0 = 0 := by
      apply sl2_linearMap_ext
      · rw [sl2ParamMap_e12]; simp
      · rw [sl2ParamMap_e21]; simp
      · rw [sl2ParamMap_h1]; simp
    rw [hzero] at hbij
    exact sl2E12_ne_zero (hbij.1 (by simp))

/-- Classification of invertible `2⁻¹`-derivations of `sl₂(ℂ)` as nonzero scalar multiples of the
identity. -/
theorem isDeltaDerivation_inv_two_bijective_iff
    (φ : SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ) :
    (LieAlgebra.IsDeltaDerivation (2⁻¹ : ℂ) φ ∧ Function.Bijective φ) ↔
      ∃ k : ℂ, k ≠ 0 ∧ φ = k • LinearMap.id := by
  constructor
  · rintro ⟨hφ, hbij⟩
    rw [isDeltaDerivation_inv_sl2_iff (by norm_num : (2 : ℂ) ≠ 0)] at hφ
    rcases hφ with ⟨k₁, k₂, k₃, k₄, k₅, rfl, _, hk2, hk4, hk3, hk5⟩
    have hk2' : k₂ = 0 := (mul_eq_zero.mp hk2).resolve_left (by norm_num)
    have hk4' : k₄ = 0 := (mul_eq_zero.mp hk4).resolve_left (by norm_num)
    have hk3' : k₃ = 0 := (mul_eq_zero.mp hk3).resolve_left (by norm_num)
    have hk5' : k₅ = 0 := (mul_eq_zero.mp hk5).resolve_left (by norm_num)
    subst hk2' hk4' hk3' hk5'
    rw [sl2ParamMap_two_eq_smul_id] at hbij ⊢
    refine ⟨k₁, ?_, rfl⟩
    intro hk1
    subst hk1
    rw [zero_smul] at hbij
    exact sl2E12_ne_zero (hbij.1 (by simp))
  · rintro ⟨k, hk, rfl⟩
    refine ⟨?_, ?_⟩
    · exact LieAlgebra.IsDeltaDerivation.smul_id_of_two_mul_eq_one (by norm_num) k
    · refine ⟨fun x y h ↦ ?_, fun y ↦ ⟨k⁻¹ • y, ?_⟩⟩
      · simp only [LinearMap.smul_apply, LinearMap.id_apply] at h
        exact smul_right_injective _ hk h
      · simp [smul_smul, inv_mul_cancel₀ hk]

/-- Classification of invertible `(-1)`-derivations of `sl₂(ℂ)` via `sl2ParamMap (-1)` and
nonvanishing of `sl2NegOneDetPoly`. -/
theorem isDeltaDerivation_neg_one_bijective_iff
    (φ : SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ) :
    (LieAlgebra.IsDeltaDerivation (-1 : ℂ) φ ∧ Function.Bijective φ) ↔
      ∃ k₁ k₂ k₃ k₄ k₅ : ℂ,
        φ = sl2ParamMap (-1) k₁ k₂ k₃ k₄ k₅ ∧
        sl2NegOneDetPoly k₁ k₂ k₃ k₄ k₅ ≠ 0 := by
  have hder :
      LieAlgebra.IsDeltaDerivation (-1 : ℂ) φ ↔ LieAlgebra.IsDeltaDerivation (-1 : ℂ)⁻¹ φ := by
    norm_num
  rw [hder, isDeltaDerivation_inv_sl2_iff (by norm_num : (-1 : ℂ) ≠ 0)]
  constructor
  · rintro ⟨⟨k₁, k₂, k₃, k₄, k₅, rfl, _, _, _, _, _⟩, hbij⟩
    exact ⟨k₁, k₂, k₃, k₄, k₅, rfl, (bijective_sl2ParamMap_neg_one_iff k₁ k₂ k₃ k₄ k₅).mp hbij⟩
  · rintro ⟨k₁, k₂, k₃, k₄, k₅, rfl, hdet⟩
    refine ⟨⟨k₁, k₂, k₃, k₄, k₅, rfl, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num⟩, (bijective_sl2ParamMap_neg_one_iff k₁ k₂ k₃ k₄ k₅).mpr hdet⟩

end DeterminantAndInvertibility

end Papers.arxiv_2607_08389
