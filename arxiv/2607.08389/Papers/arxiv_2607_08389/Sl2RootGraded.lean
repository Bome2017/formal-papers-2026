module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengyang Lu, Yanyong Hong, "On $q$-pre-Lie
   algebras", arXiv:2607.08389v3, https://arxiv.org/abs/2607.08389. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_08389/README.md.
-/

public import Papers.arxiv_2607_08389.Constructions
public import Mathlib.Algebra.Lie.CartanSubalgebra
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Weights.Cartan
public import Mathlib.Basic.Complex.Basic
public import TauCeti.Algebra.Lie.Sl2.Basic
public import TauCeti.Algebra.Lie.Sl2.DiagonalCartan
public import TauCeti.Algebra.Lie.Sl2.Standard

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.Lie.Sl2.Classification
import TauCeti.Algebra.Lie.Submodule.Atom

/-!
# Root-Graded Examples and $\mathfrak{sl}_2(\mathbb{C})$ Representation Helpers (Section 4.2)

This module formalizes the root-graded $q$-pre-Lie algebra definition, root-space
characterization lemmas on `TauCeti.slTwoDiagonalCartan ℂ`, the two root-graded $q$-pre-Lie
examples on $\mathfrak{sl}_2(\mathbb{C})$, and the $\mathfrak{sl}_2(\mathbb{C})$
representation-theoretic helpers supporting Section 4.2 of Chengyang Lu and Yanyong Hong,
"On $q$-pre-Lie algebras" (`arXiv:2607.08389v3`), proved over standard Lean axioms.

## Main declarations

* `IsRootGradedQPreLie`: compatible $q$-pre-Lie algebra structure preserving root spaces
  `g_{δ₁} ∘ g_{δ₂} ⊆ g_{δ₁ + δ₂}` relative to a nilpotent (Cartan) subalgebra `H`.
* `sl2E12`, `sl2E21`, `sl2H1`, `sl2_eq_smul_add`, `sl2_ext`: standard basis `{e₁₂, e₂₁, h₁}`,
  bracket relations, and coordinate lemmas on `SpecialLinear.sl (Fin 2) ℂ`.
* `rootSpace_slTwoDiagonalCartan_eq_bot`, `mem_rootSpace_slTwoDiagonalCartan_zero_iff`,
  `mem_rootSpace_slTwoRoot_iff`, `mem_rootSpace_neg_slTwoRoot_iff`,
  `sl2H1_mem_rootSpace_slTwoDiagonalCartan_zero`, `sl2E12_mem_rootSpace_slTwoRoot`,
  `sl2E21_mem_rootSpace_neg_slTwoRoot`: root-space characterization lemmas for
  `TauCeti.slTwoDiagonalCartan ℂ` and `TauCeti.slTwoRoot ℂ`.
* `halfBracketMul`, `sl2NegOneMul`, `isRootGradedQPreLie_two_halfBracketMul`,
  `isRootGradedQPreLie_neg_one_sl2NegOneMul`: the two compatible root-graded structures on
  `sl₂(ℂ)` at `q = 2` (Remark 2.2(5) `\label{trivial}`, Theorem `\ref{thm:classification-sl2}`(a))
  and `q = -1` (Section 4.2 Example, lines 1700–1705, `\cite{LB, BG2}`).
* `sl2_adjoint_isIrreducible`, `sl2_irreducible_iso_sl2Std`, `exists_irreducible_le_of_ne_bot`:
  $\mathfrak{sl}_2(\mathbb{C})$ representation helpers (irreducibility of the adjoint module,
  classification of finite-dimensional irreducible modules via `TauCeti.Sl2Std ℂ m`, and
  existence of irreducible submodules) supporting Proposition
  `\ref{prop:sl2-existence-parametrization}` and Section 4.2.

## Source correspondence

* `q-pre-Lie_algebras-11-13-Final-1.tex` (`arXiv:2607.08389v3`):
  Section 4.2 (lines 1553–1748), Proposition `\ref{prop:sl2-existence-parametrization}`,
  Theorem `\ref{thm:classification-sl2}`(a), and Example (lines 1700–1705, `\cite{LB, BG2}`).
-/

public section

namespace Papers.arxiv_2607_08389

open LieAlgebra LieModule LinearMap Module

section RootGradedDefs

variable {k g : Type*} [CommRing k] [LieRing g] [LieAlgebra k g]

/-- A compatible $q$-pre-Lie algebra structure `(g, mul)` is **root-graded** relative to a
nilpotent (in particular, Cartan) subalgebra `H` if `g_{δ₁} ∘ g_{δ₂} ⊆ g_{δ₁ + δ₂}` for all
`δ₁, δ₂ : H → k`. -/
def IsRootGradedQPreLie (H : LieSubalgebra k g) [LieRing.IsNilpotent H]
    (q : k) (mul : g →ₗ[k] g →ₗ[k] g) : Prop :=
  IsCompatibleQPreLie q mul ∧
    ∀ χ₁ χ₂ : H → k, ∀ x ∈ LieAlgebra.rootSpace H χ₁, ∀ y ∈ LieAlgebra.rootSpace H χ₂,
      mul x y ∈ LieAlgebra.rootSpace H (χ₁ + χ₂)

/-- Definitional unfolding of `IsRootGradedQPreLie`. -/
theorem isRootGradedQPreLie_def (H : LieSubalgebra k g) [LieRing.IsNilpotent H]
    (q : k) (mul : g →ₗ[k] g →ₗ[k] g) :
    IsRootGradedQPreLie H q mul ↔
      IsCompatibleQPreLie q mul ∧
        ∀ χ₁ χ₂ : H → k, ∀ x ∈ LieAlgebra.rootSpace H χ₁, ∀ y ∈ LieAlgebra.rootSpace H χ₂,
          mul x y ∈ LieAlgebra.rootSpace H (χ₁ + χ₂) := by
  unfold IsRootGradedQPreLie
  rfl

/-- Evaluation form of `IsRootGradedQPreLie`. -/
@[simp] theorem isRootGradedQPreLie_iff (H : LieSubalgebra k g) [LieRing.IsNilpotent H]
    (q : k) (mul : g →ₗ[k] g →ₗ[k] g) :
    IsRootGradedQPreLie H q mul ↔
      IsCompatibleQPreLie q mul ∧
        ∀ χ₁ χ₂ : H → k, ∀ x ∈ LieAlgebra.rootSpace H χ₁, ∀ y ∈ LieAlgebra.rootSpace H χ₂,
          mul x y ∈ LieAlgebra.rootSpace H (χ₁ + χ₂) := by
  unfold IsRootGradedQPreLie
  rfl

/-- Extract the underlying `IsCompatibleQPreLie` from `IsRootGradedQPreLie`. -/
theorem IsRootGradedQPreLie.isCompatibleQPreLie {H : LieSubalgebra k g} [LieRing.IsNilpotent H]
    {q : k} {mul : g →ₗ[k] g →ₗ[k] g} (h : IsRootGradedQPreLie H q mul) :
    IsCompatibleQPreLie q mul :=
  h.1

/-- Extract the underlying `IsQPreLie` from `IsRootGradedQPreLie`. -/
theorem IsRootGradedQPreLie.isQPreLie {H : LieSubalgebra k g} [LieRing.IsNilpotent H]
    {q : k} {mul : g →ₗ[k] g →ₗ[k] g} (h : IsRootGradedQPreLie H q mul) :
    IsQPreLie q mul :=
  ((isCompatibleQPreLie_def q mul).mp h.1).1

/-- Extract commutator compatibility `mul x y - mul y x = ⁅x, y⁆` from `IsRootGradedQPreLie`. -/
theorem IsRootGradedQPreLie.mul_sub_mul {H : LieSubalgebra k g} [LieRing.IsNilpotent H]
    {q : k} {mul : g →ₗ[k] g →ₗ[k] g} (h : IsRootGradedQPreLie H q mul) (x y : g) :
    mul x y - mul y x = ⁅x, y⁆ :=
  ((isCompatibleQPreLie_iff q mul).mp h.1).2 x y

/-- Extract commutator compatibility `commBracket mul x y = ⁅x, y⁆` from
`IsRootGradedQPreLie`. -/
theorem IsRootGradedQPreLie.commBracket_eq {H : LieSubalgebra k g} [LieRing.IsNilpotent H]
    {q : k} {mul : g →ₗ[k] g →ₗ[k] g} (h : IsRootGradedQPreLie H q mul) (x y : g) :
    commBracket mul x y = ⁅x, y⁆ :=
  ((isCompatibleQPreLie_def q mul).mp h.1).2 x y

/-- Extract root-space grading closure `g_{χ₁} ∘ g_{χ₂} ⊆ g_{χ₁ + χ₂}` from
`IsRootGradedQPreLie`. -/
theorem IsRootGradedQPreLie.mul_mem_rootSpace {H : LieSubalgebra k g} [LieRing.IsNilpotent H]
    {q : k} {mul : g →ₗ[k] g →ₗ[k] g} (h : IsRootGradedQPreLie H q mul)
    {χ₁ χ₂ : H → k} {x y : g} (hx : x ∈ LieAlgebra.rootSpace H χ₁)
    (hy : y ∈ LieAlgebra.rootSpace H χ₂) :
    mul x y ∈ LieAlgebra.rootSpace H (χ₁ + χ₂) :=
  h.2 χ₁ χ₂ x hx y hy

/-- Over any field `F` with `2 ≠ 0`, `halfBracketMul` is a compatible root-graded `2`-pre-Lie
algebra structure relative to any nilpotent subalgebra `H`. -/
theorem isRootGradedQPreLie_two_halfBracketMul_of {F L : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    [LieRing L] [LieAlgebra F L] (H : LieSubalgebra F L) [LieRing.IsNilpotent H] :
    IsRootGradedQPreLie H (2 : F) (halfBracketMul (k := F) (L := L)) := by
  refine ⟨isCompatibleQPreLie_two_halfBracketMul h2, fun χ₁ χ₂ x hx y hy ↦ ?_⟩
  rw [halfBracketMul_apply]
  exact (LieAlgebra.rootSpace H (χ₁ + χ₂)).smul_mem _
    (LieAlgebra.lie_mem_genWeightSpace_of_mem_genWeightSpace hx hy)

end RootGradedDefs

section Sl2CartanAndRoots

/-- The standard raising element `e₁₂ = E₀₁` of `sl₂(ℂ)`. -/
noncomputable def sl2E12 : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ :=
  TauCeti.slFinTwoBasis ℂ 0

/-- The standard lowering element `e₂₁ = E₁₀` of `sl₂(ℂ)`. -/
noncomputable def sl2E21 : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ :=
  TauCeti.slFinTwoBasis ℂ 1

/-- The standard Cartan element `h₁ = E₀₀ - E₁₁` of `sl₂(ℂ)`. -/
noncomputable def sl2H1 : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ :=
  TauCeti.slFinTwoBasis ℂ 2

/-- Definitional unfolding of `sl2E12`. -/
theorem sl2E12_def : sl2E12 = TauCeti.slFinTwoBasis ℂ 0 := by
  unfold sl2E12
  rfl

/-- Definitional unfolding of `sl2E21`. -/
theorem sl2E21_def : sl2E21 = TauCeti.slFinTwoBasis ℂ 1 := by
  unfold sl2E21
  rfl

/-- Definitional unfolding of `sl2H1`. -/
theorem sl2H1_def : sl2H1 = TauCeti.slFinTwoBasis ℂ 2 := by
  unfold sl2H1
  rfl

/-- `sl2E12` is nonzero. -/
theorem sl2E12_ne_zero : sl2E12 ≠ 0 := by
  rw [sl2E12_def]
  exact (TauCeti.slFinTwoBasis ℂ).ne_zero 0

/-- `sl2E21` is nonzero. -/
theorem sl2E21_ne_zero : sl2E21 ≠ 0 := by
  rw [sl2E21_def]
  exact (TauCeti.slFinTwoBasis ℂ).ne_zero 1

/-- `sl2H1` is nonzero. -/
theorem sl2H1_ne_zero : sl2H1 ≠ 0 := by
  rw [sl2H1_def]
  exact (TauCeti.slFinTwoBasis ℂ).ne_zero 2

/-- Bracket relation `[h₁, e₁₂] = 2 e₁₂`. -/
theorem lie_sl2H1_sl2E12 : ⁅sl2H1, sl2E12⁆ = (2 : ℂ) • sl2E12 := by
  rw [sl2H1_def, sl2E12_def]
  exact TauCeti.lie_slFinTwoBasis_two_zero ℂ

/-- Bracket relation `[e₁₂, h₁] = -2 e₁₂`. -/
theorem lie_sl2E12_sl2H1 : ⁅sl2E12, sl2H1⁆ = -((2 : ℂ) • sl2E12) := by
  rw [← lie_skew, lie_sl2H1_sl2E12]

/-- Bracket relation `[h₁, e₂₁] = -2 e₂₁`. -/
theorem lie_sl2H1_sl2E21 : ⁅sl2H1, sl2E21⁆ = -((2 : ℂ) • sl2E21) := by
  rw [sl2H1_def, sl2E21_def]
  exact TauCeti.lie_slFinTwoBasis_two_one ℂ

/-- Bracket relation `[e₂₁, h₁] = 2 e₂₁`. -/
theorem lie_sl2E21_sl2H1 : ⁅sl2E21, sl2H1⁆ = (2 : ℂ) • sl2E21 := by
  rw [← lie_skew, lie_sl2H1_sl2E21, neg_neg]

/-- Bracket relation `[e₁₂, e₂₁] = h₁`. -/
theorem lie_sl2E12_sl2E21 : ⁅sl2E12, sl2E21⁆ = sl2H1 := by
  rw [sl2E12_def, sl2E21_def, sl2H1_def]
  exact TauCeti.lie_slFinTwoBasis_zero_one ℂ

/-- Bracket relation `[e₂₁, e₁₂] = -h₁`. -/
theorem lie_sl2E21_sl2E12 : ⁅sl2E21, sl2E12⁆ = -sl2H1 := by
  rw [← lie_skew, lie_sl2E12_sl2E21]

/-- Coordinate expansion of any element of `sl₂(ℂ)` in `{e₁₂, e₂₁, h₁}`. -/
theorem sl2_eq_smul_add (x : SpecialLinear.sl (Fin 2) ℂ) :
    x = x.val 0 1 • sl2E12 + x.val 1 0 • sl2E21 + x.val 0 0 • sl2H1 := by
  rw [sl2E12_def, sl2E21_def, sl2H1_def, TauCeti.slFinTwoBasis_zero, TauCeti.slFinTwoBasis_one,
    TauCeti.slFinTwoBasis_two]
  exact TauCeti.eq_smul_single_add_smul_single_add_smul_singleSubSingle x zero_ne_one

/-- Extensionality for elements of `sl₂(ℂ)` in terms of the `(0, 1)`, `(1, 0)`, and `(0, 0)`
coordinates. -/
theorem sl2_ext {x y : SpecialLinear.sl (Fin 2) ℂ}
    (h01 : x.val 0 1 = y.val 0 1) (h10 : x.val 1 0 = y.val 1 0) (h00 : x.val 0 0 = y.val 0 0) :
    x = y := by
  rw [sl2_eq_smul_add x, sl2_eq_smul_add y, h01, h10, h00]

private lemma sl2_val_add (x y : SpecialLinear.sl (Fin 2) ℂ) (i j : Fin 2) :
    (x + y).val i j = x.val i j + y.val i j := rfl

private lemma sl2_val_sub (x y : SpecialLinear.sl (Fin 2) ℂ) (i j : Fin 2) :
    (x - y).val i j = x.val i j - y.val i j := rfl

private lemma sl2_val_smul (c : ℂ) (x : SpecialLinear.sl (Fin 2) ℂ) (i j : Fin 2) :
    (c • x).val i j = c * x.val i j := rfl

private lemma sl2_val_zero (i j : Fin 2) :
    (0 : SpecialLinear.sl (Fin 2) ℂ).val i j = 0 := rfl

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

/-- `sl2H1` belongs to `rootSpace (TauCeti.slTwoDiagonalCartan ℂ) 0`. -/
theorem sl2H1_mem_rootSpace_slTwoDiagonalCartan_zero :
    sl2H1 ∈ LieAlgebra.rootSpace (TauCeti.slTwoDiagonalCartan ℂ) 0 := by
  rw [LieAlgebra.rootSpace_zero_eq, LieSubalgebra.mem_toLieSubmodule, sl2H1_def,
    TauCeti.slFinTwoBasis_two]
  exact TauCeti.singleSubSingle_mem_slTwoDiagonalCartan 1

/-- `sl2E12` belongs to `rootSpace (TauCeti.slTwoDiagonalCartan ℂ) (TauCeti.slTwoRoot ℂ)`. -/
theorem sl2E12_mem_rootSpace_slTwoRoot :
    sl2E12 ∈ LieAlgebra.rootSpace (TauCeti.slTwoDiagonalCartan ℂ) (TauCeti.slTwoRoot ℂ) := by
  rw [sl2E12_def, TauCeti.slFinTwoBasis_zero]
  exact TauCeti.single_zero_one_mem_rootSpace_slTwoRoot 1

/-- `sl2E21` belongs to `rootSpace (TauCeti.slTwoDiagonalCartan ℂ) (-TauCeti.slTwoRoot ℂ)`. -/
theorem sl2E21_mem_rootSpace_neg_slTwoRoot :
    sl2E21 ∈ LieAlgebra.rootSpace (TauCeti.slTwoDiagonalCartan ℂ)
      (-(TauCeti.slTwoRoot ℂ : TauCeti.slTwoDiagonalCartan ℂ → ℂ)) := by
  rw [sl2E21_def, TauCeti.slFinTwoBasis_one, ← LieModule.Weight.coe_neg]
  exact TauCeti.single_one_zero_mem_rootSpace_neg_slTwoRoot 1

/-- Membership in `rootSpace (TauCeti.slTwoDiagonalCartan ℂ) 0` as scalar multiples of `h₁`. -/
theorem mem_rootSpace_slTwoDiagonalCartan_zero_iff (x : SpecialLinear.sl (Fin 2) ℂ) :
    x ∈ LieAlgebra.rootSpace (TauCeti.slTwoDiagonalCartan ℂ) 0 ↔ ∃ c : ℂ, c • sl2H1 = x := by
  rw [LieAlgebra.rootSpace_zero_eq, LieSubalgebra.mem_toLieSubmodule,
    TauCeti.mem_slTwoDiagonalCartan_iff, sl2H1_def, TauCeti.slFinTwoBasis_two]
  exact exists_congr fun _ ↦ eq_comm

/-- Membership in `rootSpace (TauCeti.slTwoDiagonalCartan ℂ) (TauCeti.slTwoRoot ℂ)` as scalar
multiples of `e₁₂`. -/
theorem mem_rootSpace_slTwoRoot_iff (x : SpecialLinear.sl (Fin 2) ℂ) :
    x ∈ LieAlgebra.rootSpace (TauCeti.slTwoDiagonalCartan ℂ) (TauCeti.slTwoRoot ℂ) ↔
      ∃ c : ℂ, c • sl2E12 = x := by
  have hspan :
      (LieAlgebra.rootSpace (TauCeti.slTwoDiagonalCartan ℂ) (TauCeti.slTwoRoot ℂ)).toSubmodule =
        ℂ ∙ sl2E12 :=
    LieAlgebra.IsKilling.toSubmodule_rootSpace_eq_span (TauCeti.slTwoRoot ℂ)
      TauCeti.slTwoRoot_isNonZero sl2E12 sl2E12_ne_zero sl2E12_mem_rootSpace_slTwoRoot
  rw [← LieSubmodule.mem_toSubmodule, hspan, Submodule.mem_span_singleton]

/-- Membership in `rootSpace (TauCeti.slTwoDiagonalCartan ℂ) (-TauCeti.slTwoRoot ℂ)` as scalar
multiples of `e₂₁`. -/
theorem mem_rootSpace_neg_slTwoRoot_iff (x : SpecialLinear.sl (Fin 2) ℂ) :
    x ∈ LieAlgebra.rootSpace (TauCeti.slTwoDiagonalCartan ℂ)
        (-(TauCeti.slTwoRoot ℂ : TauCeti.slTwoDiagonalCartan ℂ → ℂ)) ↔
      ∃ c : ℂ, c • sl2E21 = x := by
  have hspan :
      (LieAlgebra.rootSpace (TauCeti.slTwoDiagonalCartan ℂ)
          (-(TauCeti.slTwoRoot ℂ : TauCeti.slTwoDiagonalCartan ℂ → ℂ))).toSubmodule =
        ℂ ∙ sl2E21 :=
    LieAlgebra.IsKilling.toSubmodule_rootSpace_eq_span (-TauCeti.slTwoRoot ℂ)
      TauCeti.slTwoRoot_isNonZero.neg sl2E21 sl2E21_ne_zero sl2E21_mem_rootSpace_neg_slTwoRoot
  rw [← LieSubmodule.mem_toSubmodule, hspan, Submodule.mem_span_singleton]

/-- Every weight `χ ∉ {0, α, -α}` has trivial root space in `sl₂(ℂ)` with respect to
`TauCeti.slTwoDiagonalCartan ℂ`. -/
theorem rootSpace_slTwoDiagonalCartan_eq_bot {χ : TauCeti.slTwoDiagonalCartan ℂ → ℂ}
    (h0 : χ ≠ 0) (hp : χ ≠ (TauCeti.slTwoRoot ℂ : TauCeti.slTwoDiagonalCartan ℂ → ℂ))
    (hn : χ ≠ -(TauCeti.slTwoRoot ℂ : TauCeti.slTwoDiagonalCartan ℂ → ℂ)) :
    LieAlgebra.rootSpace (TauCeti.slTwoDiagonalCartan ℂ) χ = ⊥ := by
  by_contra hne
  let w : LieModule.Weight ℂ (TauCeti.slTwoDiagonalCartan ℂ) (SpecialLinear.sl (Fin 2) ℂ) :=
    ⟨χ, hne⟩
  have hw : w.IsNonZero := fun hz ↦ h0 hz.eq
  rcases TauCeti.eq_slTwoRoot_or_eq_neg_slTwoRoot hw with h | h
  · exact hp (congrArg (fun u : LieModule.Weight ℂ (TauCeti.slTwoDiagonalCartan ℂ)
      (SpecialLinear.sl (Fin 2) ℂ) ↦ (u : TauCeti.slTwoDiagonalCartan ℂ → ℂ)) h)
  · exact hn (by
      simpa [w, LieModule.Weight.coe_neg] using
        congrArg (fun u : LieModule.Weight ℂ (TauCeti.slTwoDiagonalCartan ℂ)
          (SpecialLinear.sl (Fin 2) ℂ) ↦ (u : TauCeti.slTwoDiagonalCartan ℂ → ℂ)) h)

end Sl2CartanAndRoots

section Examples

/-- Remark `\ref{trivial}` / Theorem `\ref{thm:classification-sl2}`(a) on `sl₂(ℂ)`:
`h₁ ∘ e₁₂ = e₁₂` for `halfBracketMul`. -/
theorem halfBracketMul_sl2H1_sl2E12 : halfBracketMul (k := ℂ) sl2H1 sl2E12 = sl2E12 := by
  rw [halfBracketMul_apply, lie_sl2H1_sl2E12, smul_smul]; norm_num

/-- Remark `\ref{trivial}` / Theorem `\ref{thm:classification-sl2}`(a) on `sl₂(ℂ)`:
`e₁₂ ∘ h₁ = -e₁₂` for `halfBracketMul`. -/
theorem halfBracketMul_sl2E12_sl2H1 : halfBracketMul (k := ℂ) sl2E12 sl2H1 = -sl2E12 := by
  rw [halfBracketMul_apply, lie_sl2E12_sl2H1, smul_neg, smul_smul]; norm_num

/-- Remark `\ref{trivial}` / Theorem `\ref{thm:classification-sl2}`(a) on `sl₂(ℂ)`:
`h₁ ∘ e₂₁ = -e₂₁` for `halfBracketMul`. -/
theorem halfBracketMul_sl2H1_sl2E21 : halfBracketMul (k := ℂ) sl2H1 sl2E21 = -sl2E21 := by
  rw [halfBracketMul_apply, lie_sl2H1_sl2E21, smul_neg, smul_smul]; norm_num

/-- Remark `\ref{trivial}` / Theorem `\ref{thm:classification-sl2}`(a) on `sl₂(ℂ)`:
`e₂₁ ∘ h₁ = e₂₁` for `halfBracketMul`. -/
theorem halfBracketMul_sl2E21_sl2H1 : halfBracketMul (k := ℂ) sl2E21 sl2H1 = sl2E21 := by
  rw [halfBracketMul_apply, lie_sl2E21_sl2H1, smul_smul]; norm_num

/-- Remark `\ref{trivial}` / Theorem `\ref{thm:classification-sl2}`(a) on `sl₂(ℂ)`:
`e₁₂ ∘ e₂₁ = (1/2) h₁` for `halfBracketMul`. -/
theorem halfBracketMul_sl2E12_sl2E21 :
    halfBracketMul (k := ℂ) sl2E12 sl2E21 = (2⁻¹ : ℂ) • sl2H1 := by
  rw [halfBracketMul_apply, lie_sl2E12_sl2E21]

/-- Remark `\ref{trivial}` / Theorem `\ref{thm:classification-sl2}`(a) on `sl₂(ℂ)`:
`e₂₁ ∘ e₁₂ = -(1/2) h₁` for `halfBracketMul`. -/
theorem halfBracketMul_sl2E21_sl2E12 :
    halfBracketMul (k := ℂ) sl2E21 sl2E12 = -(2⁻¹ : ℂ) • sl2H1 := by
  rw [halfBracketMul_apply, lie_sl2E21_sl2E12, smul_neg, neg_smul]

/-- Remark `\ref{trivial}` / Theorem `\ref{thm:classification-sl2}`(a) on `sl₂(ℂ)`:
`h₁ ∘ h₁ = 0` for `halfBracketMul`. -/
theorem halfBracketMul_sl2H1_sl2H1 : halfBracketMul (k := ℂ) sl2H1 sl2H1 = 0 := by
  rw [halfBracketMul_apply, lie_self, smul_zero]

/-- Remark `\ref{trivial}` / Theorem `\ref{thm:classification-sl2}`(a) on `sl₂(ℂ)`:
`e₁₂ ∘ e₁₂ = 0` for `halfBracketMul`. -/
theorem halfBracketMul_sl2E12_sl2E12 : halfBracketMul (k := ℂ) sl2E12 sl2E12 = 0 := by
  rw [halfBracketMul_apply, lie_self, smul_zero]

/-- Remark `\ref{trivial}` / Theorem `\ref{thm:classification-sl2}`(a) on `sl₂(ℂ)`:
`e₂₁ ∘ e₂₁ = 0` for `halfBracketMul`. -/
theorem halfBracketMul_sl2E21_sl2E21 : halfBracketMul (k := ℂ) sl2E21 sl2E21 = 0 := by
  rw [halfBracketMul_apply, lie_self, smul_zero]

/-- Remark `\ref{trivial}` / Theorem `\ref{thm:classification-sl2}`(a): `(sl₂(ℂ), halfBracketMul)`
is a compatible root-graded `2`-pre-Lie algebra structure on `sl₂(ℂ)`. -/
theorem isRootGradedQPreLie_two_halfBracketMul :
    IsRootGradedQPreLie (TauCeti.slTwoDiagonalCartan ℂ) (2 : ℂ) halfBracketMul :=
  isRootGradedQPreLie_two_halfBracketMul_of (by norm_num) (TauCeti.slTwoDiagonalCartan ℂ)

/-- Section 4.2 Example (`\cite{LB, BG2}`): the compatible root-graded `(-1)`-pre-Lie algebra
multiplication on `sl₂(ℂ)`. -/
noncomputable def sl2NegOneMul :
    SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ]
      SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ]
      SpecialLinear.sl (Fin 2) ℂ :=
  (TauCeti.slFinTwoBasis ℂ).constr ℂ fun i ↦
    (TauCeti.slFinTwoBasis ℂ).constr ℂ fun j ↦
      ![ ![0, (2⁻¹ : ℂ) • sl2H1, (-4 : ℂ) • sl2E12],
         ![(-(2⁻¹ : ℂ)) • sl2H1, 0, (4 : ℂ) • sl2E21],
         ![(-2 : ℂ) • sl2E12, (2 : ℂ) • sl2E21, 0] ] i j

/-- `sl2NegOneMul` on basis vectors `TauCeti.slFinTwoBasis ℂ i` and
`TauCeti.slFinTwoBasis ℂ j`. -/
theorem sl2NegOneMul_basis (i j : Fin 3) :
    sl2NegOneMul (TauCeti.slFinTwoBasis ℂ i) (TauCeti.slFinTwoBasis ℂ j) =
      ![ ![0, (2⁻¹ : ℂ) • sl2H1, (-4 : ℂ) • sl2E12],
         ![(-(2⁻¹ : ℂ)) • sl2H1, 0, (4 : ℂ) • sl2E21],
         ![(-2 : ℂ) • sl2E12, (2 : ℂ) • sl2E21, 0] ] i j := by
  unfold sl2NegOneMul
  rw [Basis.constr_basis, Basis.constr_basis]

/-- `h₁ ∘ e₁₂ = -2 e₁₂` for `sl2NegOneMul`. -/
@[simp] theorem sl2NegOneMul_h1_e12 : sl2NegOneMul sl2H1 sl2E12 = (-2 : ℂ) • sl2E12 := by
  rw [sl2H1_def, sl2E12_def, sl2NegOneMul_basis 2 0]; rfl

/-- `e₁₂ ∘ h₁ = -4 e₁₂` for `sl2NegOneMul`. -/
@[simp] theorem sl2NegOneMul_e12_h1 : sl2NegOneMul sl2E12 sl2H1 = (-4 : ℂ) • sl2E12 := by
  rw [sl2E12_def, sl2H1_def, sl2NegOneMul_basis 0 2]; rfl

/-- `h₁ ∘ e₂₁ = 2 e₂₁` for `sl2NegOneMul`. -/
@[simp] theorem sl2NegOneMul_h1_e21 : sl2NegOneMul sl2H1 sl2E21 = (2 : ℂ) • sl2E21 := by
  rw [sl2H1_def, sl2E21_def, sl2NegOneMul_basis 2 1]; rfl

/-- `e₂₁ ∘ h₁ = 4 e₂₁` for `sl2NegOneMul`. -/
@[simp] theorem sl2NegOneMul_e21_h1 : sl2NegOneMul sl2E21 sl2H1 = (4 : ℂ) • sl2E21 := by
  rw [sl2E21_def, sl2H1_def, sl2NegOneMul_basis 1 2]; rfl

/-- `e₁₂ ∘ e₂₁ = (1/2) h₁` for `sl2NegOneMul`. -/
@[simp] theorem sl2NegOneMul_e12_e21 : sl2NegOneMul sl2E12 sl2E21 = (2⁻¹ : ℂ) • sl2H1 := by
  rw [sl2E12_def, sl2E21_def, sl2NegOneMul_basis 0 1]; rfl

/-- `e₂₁ ∘ e₁₂ = -(1/2) h₁` for `sl2NegOneMul`. -/
@[simp] theorem sl2NegOneMul_e21_e12 :
    sl2NegOneMul sl2E21 sl2E12 = (-(2⁻¹ : ℂ)) • sl2H1 := by
  rw [sl2E21_def, sl2E12_def, sl2NegOneMul_basis 1 0]; rfl

/-- `h₁ ∘ h₁ = 0` for `sl2NegOneMul`. -/
@[simp] theorem sl2NegOneMul_h1_h1 : sl2NegOneMul sl2H1 sl2H1 = 0 := by
  rw [sl2H1_def, sl2NegOneMul_basis 2 2]; rfl

/-- `e₁₂ ∘ e₁₂ = 0` for `sl2NegOneMul`. -/
@[simp] theorem sl2NegOneMul_e12_e12 : sl2NegOneMul sl2E12 sl2E12 = 0 := by
  rw [sl2E12_def, sl2NegOneMul_basis 0 0]; rfl

/-- `e₂₁ ∘ e₂₁ = 0` for `sl2NegOneMul`. -/
@[simp] theorem sl2NegOneMul_e21_e21 : sl2NegOneMul sl2E21 sl2E21 = 0 := by
  rw [sl2E21_def, sl2NegOneMul_basis 1 1]; rfl

private lemma sl2NegOneMul_coord (a b : SpecialLinear.sl (Fin 2) ℂ) :
    sl2NegOneMul a b =
      (-4 * a.val 0 1 * b.val 0 0 - 2 * a.val 0 0 * b.val 0 1) • sl2E12 +
      (4 * a.val 1 0 * b.val 0 0 + 2 * a.val 0 0 * b.val 1 0) • sl2E21 +
      (2⁻¹ * (a.val 0 1 * b.val 1 0 - a.val 1 0 * b.val 0 1)) • sl2H1 := by
  conv_lhs => rw [sl2_eq_smul_add a, sl2_eq_smul_add b]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    sl2NegOneMul_e12_e12, sl2NegOneMul_e12_e21, sl2NegOneMul_e12_h1,
    sl2NegOneMul_e21_e12, sl2NegOneMul_e21_e21, sl2NegOneMul_e21_h1,
    sl2NegOneMul_h1_e12, sl2NegOneMul_h1_e21, sl2NegOneMul_h1_h1]
  module

private lemma sl2_bracket_coord (a b : SpecialLinear.sl (Fin 2) ℂ) :
    ⁅a, b⁆ =
      (2 * a.val 0 0 * b.val 0 1 - 2 * a.val 0 1 * b.val 0 0) • sl2E12 +
      (2 * a.val 1 0 * b.val 0 0 - 2 * a.val 0 0 * b.val 1 0) • sl2E21 +
      (a.val 0 1 * b.val 1 0 - a.val 1 0 * b.val 0 1) • sl2H1 := by
  conv_lhs => rw [sl2_eq_smul_add a, sl2_eq_smul_add b]
  simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self,
    lie_sl2E12_sl2E21, lie_sl2E21_sl2E12, lie_sl2E12_sl2H1, lie_sl2H1_sl2E12,
    lie_sl2E21_sl2H1, lie_sl2H1_sl2E21]
  module

private lemma sl2NegOneMul_val_01 (a b : SpecialLinear.sl (Fin 2) ℂ) :
    (sl2NegOneMul a b).val 0 1 = -4 * a.val 0 1 * b.val 0 0 - 2 * a.val 0 0 * b.val 0 1 := by
  rw [sl2NegOneMul_coord]
  simp [sl2_val_add, sl2_val_smul, sl2E12_val_01, sl2E21_val_01, sl2H1_val_01]

private lemma sl2NegOneMul_val_10 (a b : SpecialLinear.sl (Fin 2) ℂ) :
    (sl2NegOneMul a b).val 1 0 = 4 * a.val 1 0 * b.val 0 0 + 2 * a.val 0 0 * b.val 1 0 := by
  rw [sl2NegOneMul_coord]
  simp [sl2_val_add, sl2_val_smul, sl2E12_val_10, sl2E21_val_10, sl2H1_val_10]

private lemma sl2NegOneMul_val_00 (a b : SpecialLinear.sl (Fin 2) ℂ) :
    (sl2NegOneMul a b).val 0 0 = 2⁻¹ * (a.val 0 1 * b.val 1 0 - a.val 1 0 * b.val 0 1) := by
  rw [sl2NegOneMul_coord]
  simp [sl2_val_add, sl2_val_smul, sl2E12_val_00, sl2E21_val_00, sl2H1_val_00]

private lemma sl2_bracket_val_01 (a b : SpecialLinear.sl (Fin 2) ℂ) :
    ⁅a, b⁆.val 0 1 = 2 * a.val 0 0 * b.val 0 1 - 2 * a.val 0 1 * b.val 0 0 := by
  rw [sl2_bracket_coord]
  simp [sl2_val_add, sl2_val_smul, sl2E12_val_01, sl2E21_val_01, sl2H1_val_01]

private lemma sl2_bracket_val_10 (a b : SpecialLinear.sl (Fin 2) ℂ) :
    ⁅a, b⁆.val 1 0 = 2 * a.val 1 0 * b.val 0 0 - 2 * a.val 0 0 * b.val 1 0 := by
  rw [sl2_bracket_coord]
  simp [sl2_val_add, sl2_val_smul, sl2E12_val_10, sl2E21_val_10, sl2H1_val_10]

private lemma sl2_bracket_val_00 (a b : SpecialLinear.sl (Fin 2) ℂ) :
    ⁅a, b⁆.val 0 0 = a.val 0 1 * b.val 1 0 - a.val 1 0 * b.val 0 1 := by
  rw [sl2_bracket_coord]
  simp [sl2_val_add, sl2_val_smul, sl2E12_val_00, sl2E21_val_00, sl2H1_val_00]

/-- Section 4.2 Example (`\cite{LB, BG2}`): `(sl₂(ℂ), sl2NegOneMul)` is a compatible root-graded
`(-1)`-pre-Lie algebra structure on `sl₂(ℂ)`. -/
theorem isRootGradedQPreLie_neg_one_sl2NegOneMul :
    IsRootGradedQPreLie (TauCeti.slTwoDiagonalCartan ℂ) (-1 : ℂ) sl2NegOneMul := by
  have hcomm : ∀ x y : SpecialLinear.sl (Fin 2) ℂ,
      commBracket sl2NegOneMul x y = ⁅x, y⁆ := by
    intro x y
    apply sl2_ext <;>
      simp only [commBracket_apply, sl2_val_sub, sl2NegOneMul_val_01, sl2NegOneMul_val_10,
        sl2NegOneMul_val_00, sl2_bracket_val_01, sl2_bracket_val_10, sl2_bracket_val_00] <;>
      ring
  have h1 : ∀ a b c : SpecialLinear.sl (Fin 2) ℂ,
      (-1 : ℂ) • (sl2NegOneMul a (sl2NegOneMul b c) - sl2NegOneMul b (sl2NegOneMul a c)) =
        sl2NegOneMul (commBracket sl2NegOneMul a b) c := by
    intro a b c
    rw [hcomm a b]
    apply sl2_ext <;>
      simp only [sl2_val_smul, sl2_val_sub, sl2NegOneMul_val_01, sl2NegOneMul_val_10,
        sl2NegOneMul_val_00, sl2_bracket_val_01, sl2_bracket_val_10, sl2_bracket_val_00] <;>
      ring
  have h2 : ∀ a b c : SpecialLinear.sl (Fin 2) ℂ,
      ((-1 : ℂ) - 1) • (sl2NegOneMul (commBracket sl2NegOneMul a b) c +
        sl2NegOneMul (commBracket sl2NegOneMul b c) a +
        sl2NegOneMul (commBracket sl2NegOneMul c a) b) = 0 := by
    intro a b c
    rw [hcomm a b, hcomm b c, hcomm c a]
    apply sl2_ext <;>
      simp only [sl2_val_smul, sl2_val_add, sl2_val_zero, sl2NegOneMul_val_01,
        sl2NegOneMul_val_10, sl2NegOneMul_val_00, sl2_bracket_val_01, sl2_bracket_val_10,
        sl2_bracket_val_00] <;>
      ring
  have hcompat : IsCompatibleQPreLie (-1 : ℂ) sl2NegOneMul :=
    (isCompatibleQPreLie_def (-1 : ℂ) sl2NegOneMul).mpr
      ⟨(isQPreLie_def (-1 : ℂ) sl2NegOneMul).mpr ⟨neg_ne_zero.mpr one_ne_zero, h1, h2⟩, hcomm⟩
  refine (isRootGradedQPreLie_def (TauCeti.slTwoDiagonalCartan ℂ) (-1 : ℂ) sl2NegOneMul).mpr
    ⟨hcompat, fun χ₁ χ₂ x hx y hy ↦ ?_⟩
  by_cases hχ₁ : χ₁ = 0 ∨
      χ₁ = (TauCeti.slTwoRoot ℂ : TauCeti.slTwoDiagonalCartan ℂ → ℂ) ∨
      χ₁ = -(TauCeti.slTwoRoot ℂ : TauCeti.slTwoDiagonalCartan ℂ → ℂ)
  swap
  · push Not at hχ₁
    rw [rootSpace_slTwoDiagonalCartan_eq_bot hχ₁.1 hχ₁.2.1 hχ₁.2.2, LieSubmodule.mem_bot] at hx
    rw [hx, map_zero, LinearMap.zero_apply]
    exact (LieAlgebra.rootSpace (TauCeti.slTwoDiagonalCartan ℂ) (χ₁ + χ₂)).zero_mem
  by_cases hχ₂ : χ₂ = 0 ∨
      χ₂ = (TauCeti.slTwoRoot ℂ : TauCeti.slTwoDiagonalCartan ℂ → ℂ) ∨
      χ₂ = -(TauCeti.slTwoRoot ℂ : TauCeti.slTwoDiagonalCartan ℂ → ℂ)
  swap
  · push Not at hχ₂
    rw [rootSpace_slTwoDiagonalCartan_eq_bot hχ₂.1 hχ₂.2.1 hχ₂.2.2, LieSubmodule.mem_bot] at hy
    rw [hy, map_zero]
    exact (LieAlgebra.rootSpace (TauCeti.slTwoDiagonalCartan ℂ) (χ₁ + χ₂)).zero_mem
  rcases hχ₁ with rfl | rfl | rfl <;> rcases hχ₂ with rfl | rfl | rfl
  · rw [mem_rootSpace_slTwoDiagonalCartan_zero_iff] at hx hy
    obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
    simp only [map_smul, LinearMap.smul_apply, sl2NegOneMul_h1_h1, smul_zero]
    exact (LieAlgebra.rootSpace (TauCeti.slTwoDiagonalCartan ℂ) (0 + 0)).zero_mem
  · rw [mem_rootSpace_slTwoDiagonalCartan_zero_iff] at hx
    rw [mem_rootSpace_slTwoRoot_iff] at hy
    obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
    rw [zero_add]; simp only [map_smul, LinearMap.smul_apply, sl2NegOneMul_h1_e12]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      sl2E12_mem_rootSpace_slTwoRoot))
  · rw [mem_rootSpace_slTwoDiagonalCartan_zero_iff] at hx
    rw [mem_rootSpace_neg_slTwoRoot_iff] at hy
    obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
    rw [zero_add]; simp only [map_smul, LinearMap.smul_apply, sl2NegOneMul_h1_e21]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      sl2E21_mem_rootSpace_neg_slTwoRoot))
  · rw [mem_rootSpace_slTwoRoot_iff] at hx
    rw [mem_rootSpace_slTwoDiagonalCartan_zero_iff] at hy
    obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
    rw [add_zero]; simp only [map_smul, LinearMap.smul_apply, sl2NegOneMul_e12_h1]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      sl2E12_mem_rootSpace_slTwoRoot))
  · rw [mem_rootSpace_slTwoRoot_iff] at hx hy
    obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
    simp only [map_smul, LinearMap.smul_apply, sl2NegOneMul_e12_e12, smul_zero]
    exact (LieAlgebra.rootSpace (TauCeti.slTwoDiagonalCartan ℂ)
      ((TauCeti.slTwoRoot ℂ : TauCeti.slTwoDiagonalCartan ℂ → ℂ) +
        (TauCeti.slTwoRoot ℂ : TauCeti.slTwoDiagonalCartan ℂ → ℂ))).zero_mem
  · rw [mem_rootSpace_slTwoRoot_iff] at hx
    rw [mem_rootSpace_neg_slTwoRoot_iff] at hy
    obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
    rw [add_neg_cancel]; simp only [map_smul, LinearMap.smul_apply, sl2NegOneMul_e12_e21]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      sl2H1_mem_rootSpace_slTwoDiagonalCartan_zero))
  · rw [mem_rootSpace_neg_slTwoRoot_iff] at hx
    rw [mem_rootSpace_slTwoDiagonalCartan_zero_iff] at hy
    obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
    rw [add_zero]; simp only [map_smul, LinearMap.smul_apply, sl2NegOneMul_e21_h1]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      sl2E21_mem_rootSpace_neg_slTwoRoot))
  · rw [mem_rootSpace_neg_slTwoRoot_iff] at hx
    rw [mem_rootSpace_slTwoRoot_iff] at hy
    obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
    rw [neg_add_cancel]; simp only [map_smul, LinearMap.smul_apply, sl2NegOneMul_e21_e12]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      sl2H1_mem_rootSpace_slTwoDiagonalCartan_zero))
  · rw [mem_rootSpace_neg_slTwoRoot_iff] at hx hy
    obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
    simp only [map_smul, LinearMap.smul_apply, sl2NegOneMul_e21_e21, smul_zero]
    exact (LieAlgebra.rootSpace (TauCeti.slTwoDiagonalCartan ℂ)
      (-(TauCeti.slTwoRoot ℂ : TauCeti.slTwoDiagonalCartan ℂ → ℂ) +
        -(TauCeti.slTwoRoot ℂ : TauCeti.slTwoDiagonalCartan ℂ → ℂ))).zero_mem

end Examples

section RepresentationTheory

/-- The adjoint representation of `sl₂(ℂ)` on itself is irreducible (Section 4.2, supporting
Proposition `\ref{prop:sl2-existence-parametrization}` and Schur's lemma). -/
theorem sl2_adjoint_isIrreducible :
    LieModule.IsIrreducible ℂ (SpecialLinear.sl (Fin 2) ℂ) (SpecialLinear.sl (Fin 2) ℂ) := by
  have : Nontrivial (SpecialLinear.sl (Fin 2) ℂ) := ⟨⟨sl2H1, 0, sl2H1_ne_zero⟩⟩
  refine LieModule.IsIrreducible.mk fun N hN ↦ ?_
  have htop_of_h1 : sl2H1 ∈ N → N = ⊤ := by
    intro hh1
    have he12_smul : -((2 : ℂ) • sl2E12) ∈ N := by
      rw [← lie_sl2E12_sl2H1]
      exact N.lie_mem hh1
    have he12 : sl2E12 ∈ N := by
      have hs := N.smul_mem (-(2⁻¹ : ℂ)) he12_smul
      simpa [smul_neg, neg_smul, smul_smul] using hs
    have he21_smul : (2 : ℂ) • sl2E21 ∈ N := by
      rw [← lie_sl2E21_sl2H1]
      exact N.lie_mem hh1
    have he21 : sl2E21 ∈ N := by
      have hs := N.smul_mem (2⁻¹ : ℂ) he21_smul
      simpa [smul_smul] using hs
    refine eq_top_iff.mpr fun y _ ↦ ?_
    rw [sl2_eq_smul_add y]
    exact N.add_mem (N.add_mem (N.smul_mem _ he12) (N.smul_mem _ he21)) (N.smul_mem _ hh1)
  have htop_of_e12 : sl2E12 ∈ N → N = ⊤ := by
    intro he12
    have hh1_neg : -sl2H1 ∈ N := by
      rw [← lie_sl2E21_sl2E12]
      exact N.lie_mem he12
    exact htop_of_h1 (by simpa using N.neg_mem hh1_neg)
  have htop_of_e21 : sl2E21 ∈ N → N = ⊤ := by
    intro he21
    have hh1 : sl2H1 ∈ N := by
      rw [← lie_sl2E12_sl2E21]
      exact N.lie_mem he21
    exact htop_of_h1 hh1
  obtain ⟨x, hxN, hx0⟩ : ∃ x ∈ N, x ≠ 0 := by
    by_contra! hcon
    exact hN (le_antisymm (fun y hy ↦ (LieSubmodule.mem_bot _).mpr (hcon y hy)) bot_le)
  by_cases ha : x.val 0 1 ≠ 0
  · have hbr1 : ⁅sl2E21, x⁆ = (-x.val 0 1) • sl2H1 + (2 * x.val 0 0) • sl2E21 := by
      conv_lhs => rw [sl2_eq_smul_add x]
      simp only [lie_add, lie_smul, lie_sl2E21_sl2E12, lie_self, lie_sl2E21_sl2H1,
        smul_zero, add_zero]
      module
    have hbr2 : ⁅sl2E21, ⁅sl2E21, x⁆⁆ = (-2 * x.val 0 1) • sl2E21 := by
      rw [hbr1, lie_add, lie_smul, lie_smul, lie_sl2E21_sl2H1, lie_self, smul_zero, add_zero]
      module
    have hmem : (-2 * x.val 0 1) • sl2E21 ∈ N := by
      rw [← hbr2]
      exact N.lie_mem (N.lie_mem hxN)
    have hne : (-2 * x.val 0 1 : ℂ) ≠ 0 := mul_ne_zero (by norm_num) ha
    have he21 : sl2E21 ∈ N := by
      have hs := N.smul_mem (-2 * x.val 0 1)⁻¹ hmem
      rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hs
    exact htop_of_e21 he21
  · push Not at ha
    by_cases hb : x.val 1 0 ≠ 0
    · have hbr1 : ⁅sl2E12, x⁆ = x.val 1 0 • sl2H1 - (2 * x.val 0 0) • sl2E12 := by
        conv_lhs => rw [sl2_eq_smul_add x]
        simp only [lie_add, lie_smul, lie_self, lie_sl2E12_sl2E21, lie_sl2E12_sl2H1,
          smul_zero, zero_add]
        module
      have hbr2 : ⁅sl2E12, ⁅sl2E12, x⁆⁆ = (-2 * x.val 1 0) • sl2E12 := by
        rw [hbr1, lie_sub, lie_smul, lie_smul, lie_sl2E12_sl2H1, lie_self, smul_zero, sub_zero]
        module
      have hmem : (-2 * x.val 1 0) • sl2E12 ∈ N := by
        rw [← hbr2]
        exact N.lie_mem (N.lie_mem hxN)
      have hne : (-2 * x.val 1 0 : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hb
      have he12 : sl2E12 ∈ N := by
        have hs := N.smul_mem (-2 * x.val 1 0)⁻¹ hmem
        rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hs
      exact htop_of_e12 he12
    · push Not at hb
      have hc : x.val 0 0 ≠ 0 := by
        intro hc0
        apply hx0
        rw [sl2_eq_smul_add x, ha, hb, hc0, zero_smul, zero_smul, zero_smul, add_zero, add_zero]
      have hx_eq : x = x.val 0 0 • sl2H1 := by
        conv_lhs => rw [sl2_eq_smul_add x, ha, hb, zero_smul, zero_smul, zero_add, zero_add]
      have hh1 : sl2H1 ∈ N := by
        have hs := N.smul_mem (x.val 0 0)⁻¹ (hx_eq ▸ hxN)
        rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hs
      exact htop_of_h1 hh1

/-- Irreducible classification (supporting Proposition `\ref{prop:sl2-existence-parametrization}`):
any `(m + 1)`-dimensional irreducible representation of `sl₂(ℂ)` is isomorphic to
`TauCeti.Sl2Std ℂ m`. -/
theorem sl2_irreducible_iso_sl2Std {V : Type*} [AddCommGroup V] [Module ℂ V]
    [LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V]
    [LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V]
    [FiniteDimensional ℂ V]
    [LieModule.IsIrreducible ℂ (SpecialLinear.sl (Fin 2) ℂ) V]
    {m : ℕ} (hdim : Module.finrank ℂ V = m + 1) :
    Nonempty (V ≃ₗ⁅ℂ, SpecialLinear.sl (Fin 2) ℂ⁆ TauCeti.Sl2Std ℂ m) := by
  obtain ⟨n, ⟨φ⟩, -⟩ :=
    TauCeti.Sl2Std.existsUnique_nonempty_lieModuleEquiv (K := ℂ) (M := V)
  have hrank : Module.finrank ℂ V = n + 1 := by
    rw [φ.toLinearEquiv.finrank_eq, TauCeti.Sl2Std.finrank_eq (K := ℂ) (n := n)]
  have hnm : n = m := by omega
  subst hnm
  exact ⟨φ⟩

/-- Every nonzero Lie submodule `N` of a finite-dimensional `sl₂(ℂ)`-representation contains an
irreducible Lie submodule `W ≤ N`. -/
theorem exists_irreducible_le_of_ne_bot {V : Type*} [AddCommGroup V] [Module ℂ V]
    [LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V]
    [FiniteDimensional ℂ V]
    {N : LieSubmodule ℂ (SpecialLinear.sl (Fin 2) ℂ) V} (hN : N ≠ ⊥) :
    ∃ W : LieSubmodule ℂ (SpecialLinear.sl (Fin 2) ℂ) V,
      W ≤ N ∧ LieModule.IsIrreducible ℂ (SpecialLinear.sl (Fin 2) ℂ) W := by
  classical
  have hex : ∃ d : ℕ, ∃ W : LieSubmodule ℂ (SpecialLinear.sl (Fin 2) ℂ) V,
      W ≠ ⊥ ∧ W ≤ N ∧ Module.finrank ℂ W.toSubmodule = d :=
    ⟨Module.finrank ℂ N.toSubmodule, N, hN, le_rfl, rfl⟩
  obtain ⟨W, hWne, hWle, hWd⟩ := Nat.find_spec hex
  have hmin : ∀ W' : LieSubmodule ℂ (SpecialLinear.sl (Fin 2) ℂ) V,
      W' < W → W' = ⊥ := by
    intro W' hlt
    by_contra hW'ne
    have hflt : Module.finrank ℂ W'.toSubmodule < Nat.find hex := by
      rw [← hWd]
      have hne_sub : W'.toSubmodule ≠ W.toSubmodule := fun h ↦
        hlt.ne (SetLike.ext fun x ↦ by simp only [← LieSubmodule.mem_toSubmodule, h])
      exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hlt.le hne_sub)
    exact Nat.find_min hex hflt ⟨W', hW'ne, hlt.le.trans hWle, rfl⟩
  exact ⟨W, hWle, (TauCeti.isIrreducible_iff_isAtom W).mpr ⟨hWne, hmin⟩⟩

end RepresentationTheory

end Papers.arxiv_2607_08389
