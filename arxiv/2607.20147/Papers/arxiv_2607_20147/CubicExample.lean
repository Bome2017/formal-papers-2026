module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Math Dicker, "The Significance of
   Proposition II in Galois' Mémoire, The Origin of Galois Automorphisms", arXiv:2607.20147
   (v1), https://arxiv.org/abs/2607.20147v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.FieldTheory.SplittingField.IsSplittingField
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Papers.arxiv_2607_20147.PermutationsAndSubstitutions
public import Papers.arxiv_2607_20147.PrimitiveElementAndTheta
public import Papers.arxiv_2607_20147.PropositionII

import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Data.Fin.VecNotation
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.FieldTheory.Separable
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.GaloisGroups.Cubic

/-!
# Concrete Cubic Example: Splitting Field, Galois Table, and Separating Linear Form

Formalizes the first part of Section 8 (`\label{sec:voorbeeld}`, L829–918) of Math Dicker's
paper (`arXiv:2607.20147v1`) under standard Lean axioms, setting up Proposition II on the
splitting field `L` of `X ^ 3 - 2 : ℚ[X]`:

1. Existence of roots `α, ω : L` with `α ^ 3 = 2` and `ω ^ 2 + ω + 1 = 0`, injectivity of
   `cubicRoots α ω = ![α, ω * α, ω ^ 2 * α]`, splitting of `X ^ 3 - 2`, `[L : ℚ] = 6`, and
   `Gal(L/ℚ) ≃* Equiv.Perm (Fin 3)` via `TauCeti.irreducible_X_pow_three_sub_two` and
   `TauCeti.natCard_gal_X_pow_three_sub_two`.
2. Complete 6-row Galois subgroup–fixed-field correspondence and degrees:
   `S₃ ↔ ⊥` (1), `A₃ ↔ ℚ⟮ω⟯ = ℚ⟮1 + 2 * ω⟯` (2), `⟨(23)⟩ ↔ ℚ⟮α⟯` (3),
   `⟨(13)⟩ ↔ ℚ⟮ω * α⟯` (3), `⟨(12)⟩ ↔ ℚ⟮ω ^ 2 * α⟯` (3), `{e} ↔ ⊤ = ℚ⟮α, ω⟯` (6).
3. Separating linear form `V₁ = x₁ + 3 x₂ + 5 x₃` (`cubicCoeffs := ![1, 3, 5]`), exact
   evaluation at all 6 permutations, pairwise distinctness (`linearFormVal_cubicCoeffs_injective`),
   and primitivity (`adjoin_cubicBaseLinearForm_eq_top`).

Coset factorizations, `minpoly ℚ V₁ = X ^ 6 + 6912`, and the concrete splitting field witness
are formalized in `CubicCosetFactorizations`.

## Main declarations

* `cubicPoly`, `cubicRoots`, `exists_cubic_root_and_omega`, `cubicGalPermEquiv`.
* `galPermSubgroup_bot`, `galPermSubgroup_adjoin_omega`, `galPermSubgroup_adjoin_alpha`,
  `galPermSubgroup_adjoin_omega_alpha`, `galPermSubgroup_adjoin_omega_sq_alpha`,
  `galPermSubgroup_top_cubic`, and the matching `fixedField_*` and `finrank_*` theorems.
* `cubicCoeffs`, `linearFormVal_cubic_123`, `linearFormVal_cubic_132`, `linearFormVal_cubic_231`,
  `linearFormVal_cubic_213`, `linearFormVal_cubic_312`, `linearFormVal_cubic_321`,
  `linearFormVal_cubicCoeffs_injective`, `adjoin_cubicBaseLinearForm_eq_top`.

## Source correspondence

Formalizes Section 8 (`\label{sec:voorbeeld}`, L829–918) of `arXiv:2607.20147v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_20147

open Polynomial
open scoped IntermediateField Pointwise

section CubicSetup

/-- The cubic polynomial `X ^ 3 - 2 : ℚ[X]`. -/
noncomputable def cubicPoly : ℚ[X] := X ^ 3 - 2

theorem cubicPoly_def : cubicPoly = X ^ 3 - 2 := by rfl

/-- `cubicPoly` is nonzero over `ℚ`. -/
theorem cubicPoly_ne_zero : cubicPoly ≠ 0 := by
  rw [cubicPoly_def]
  intro h
  have := congrArg (fun p : ℚ[X] ↦ p.eval 0) h
  norm_num at this

/-- `cubicPoly` is monic. -/
theorem cubicPoly_monic : cubicPoly.Monic := by
  rw [cubicPoly_def]
  monicity!

/-- `cubicPoly` has degree `3`. -/
theorem cubicPoly_natDegree : cubicPoly.natDegree = 3 := by
  rw [cubicPoly_def]
  compute_degree!

/-- `cubicPoly` has leading coefficient `1`. -/
theorem cubicPoly_leadingCoeff : cubicPoly.leadingCoeff = 1 :=
  cubicPoly_monic.leadingCoeff

/-- `cubicPoly = X ^ 3 - 2` is irreducible over `ℚ`. -/
theorem cubicPoly_irreducible : Irreducible cubicPoly := by
  simpa [cubicPoly_def] using TauCeti.irreducible_X_pow_three_sub_two

/-- `cubicPoly` is separable over `ℚ`. -/
theorem cubicPoly_separable : cubicPoly.Separable :=
  cubicPoly_irreducible.separable

/-- The ordered triple of roots `(α, ω α, ω^2 α)` of `X ^ 3 - 2`. -/
def cubicRoots {L : Type*} [CommRing L] (α ω : L) : Fin 3 → L :=
  ![α, ω * α, ω ^ 2 * α]

theorem cubicRoots_def {L : Type*} [CommRing L] (α ω : L) :
    cubicRoots α ω = ![α, ω * α, ω ^ 2 * α] := by rfl

@[simp]
theorem cubicRoots_zero {L : Type*} [CommRing L] (α ω : L) : cubicRoots α ω 0 = α := by rfl

@[simp]
theorem cubicRoots_one {L : Type*} [CommRing L] (α ω : L) :
    cubicRoots α ω 1 = ω * α := by rfl

@[simp]
theorem cubicRoots_two {L : Type*} [CommRing L] (α ω : L) :
    cubicRoots α ω 2 = ω ^ 2 * α := by rfl

section FieldOnly

variable {L : Type*} [Field L]

/-- Any primitive cube root of unity `ω` satisfying `ω ^ 2 + ω + 1 = 0` obeys `ω ^ 3 = 1`. -/
theorem omega_cube {ω : L} (hω : ω ^ 2 + ω + 1 = 0) : ω ^ 3 = 1 := by
  linear_combination (ω - 1) * hω

/-- Any root `ω` of `ω ^ 2 + ω + 1 = 0` in a field is nonzero. -/
theorem omega_ne_zero {ω : L} (hω : ω ^ 2 + ω + 1 = 0) : ω ≠ 0 := by
  intro h
  rw [h] at hω
  norm_num at hω

end FieldOnly

section FieldAlgebra

variable {L : Type*} [Field L] [Algebra ℚ L]

/-- In a `ℚ`-algebra field, `ω ^ 2 + ω + 1 = 0` implies `ω ≠ 1`. -/
theorem omega_ne_one {ω : L} (hω : ω ^ 2 + ω + 1 = 0) : ω ≠ 1 := by
  intro h
  rw [h] at hω
  have h3 : algebraMap ℚ L 3 = algebraMap ℚ L 0 := by
    rw [map_ofNat, map_zero]
    linear_combination hω
  exact (algebraMap ℚ L).injective.ne (by norm_num) h3

/-- In a `ℚ`-algebra field, `ω ^ 2 + ω + 1 = 0` implies `ω ^ 2 ≠ 1`. -/
theorem omega_sq_ne_one {ω : L} (hω : ω ^ 2 + ω + 1 = 0) : ω ^ 2 ≠ 1 := by
  intro h
  have h1 : ω + 2 = 0 := by linear_combination hω - h
  have h2 : ω = -2 := by linear_combination h1
  have h3 := omega_cube hω
  rw [h2] at h3
  have h9 : algebraMap ℚ L (-8) = algebraMap ℚ L 1 := by
    rw [map_neg, map_ofNat, map_one]
    linear_combination h3
  exact (algebraMap ℚ L).injective.ne (by norm_num) h9

/-- In a `ℚ`-algebra field, `ω ^ 2 + ω + 1 = 0` implies `ω ^ 2 ≠ ω`. -/
theorem omega_sq_ne_omega {ω : L} (hω : ω ^ 2 + ω + 1 = 0) : ω ^ 2 ≠ ω := by
  intro h
  have h1 : (ω - 1) * ω = 0 := by linear_combination h
  rcases mul_eq_zero.mp h1 with hne | h0
  · exact omega_ne_one hω (sub_eq_zero.mp hne)
  · exact omega_ne_zero hω h0

/-- Any cube root `α` of `2` in a `ℚ`-algebra field is nonzero. -/
theorem alpha_ne_zero {α : L} (hα : α ^ 3 = 2) : α ≠ 0 := by
  intro h
  rw [h] at hα
  have h2 : algebraMap ℚ L 0 = algebraMap ℚ L 2 := by
    rw [map_zero, map_ofNat]
    linear_combination hα
  exact (algebraMap ℚ L).injective.ne (by norm_num) h2

/-- The three roots `α, ω α, ω ^ 2 α` of `X ^ 3 - 2` are pairwise distinct. -/
theorem cubicRoots_injective {α ω : L} (hα : α ^ 3 = 2) (hω : ω ^ 2 + ω + 1 = 0) :
    Function.Injective (cubicRoots α ω) := by
  have ha := alpha_ne_zero hα
  have h1 := omega_ne_one hω
  have h2 := omega_sq_ne_one hω
  have h3 := omega_sq_ne_omega hω
  intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp [cubicRoots] at hij
  · rfl
  · exact False.elim (h1 (mul_right_cancel₀ ha (by linear_combination hij.symm)))
  · exact False.elim (h2 (mul_right_cancel₀ ha (by linear_combination hij.symm)))
  · exact False.elim (h1 (mul_right_cancel₀ ha (by linear_combination hij)))
  · rfl
  · exact False.elim (h3 (mul_right_cancel₀ ha (by linear_combination hij.symm)))
  · exact False.elim (h2 (mul_right_cancel₀ ha (by linear_combination hij)))
  · exact False.elim (h3 (mul_right_cancel₀ ha (by linear_combination hij)))
  · rfl

/-- Splitting factorization of `X ^ 3 - 2` over `L` in terms of `cubicRoots α ω`. -/
theorem cubicPoly_map_eq_prod {α ω : L} (hα : α ^ 3 = 2) (hω : ω ^ 2 + ω + 1 = 0) :
    cubicPoly.map (algebraMap ℚ L) =
      C (algebraMap ℚ L cubicPoly.leadingCoeff) * ∏ i : Fin 3, (X - C (cubicRoots α ω i)) := by
  rw [cubicPoly_leadingCoeff, map_one, map_one, one_mul, cubicPoly_def,
    Fin.prod_univ_three, cubicRoots_zero, cubicRoots_one, cubicRoots_two]
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]
  have hc : ω ^ 3 = 1 := omega_cube hω
  have hs1 : α + ω * α + ω ^ 2 * α = 0 := by linear_combination α * hω
  have hs2 : α * (ω * α) + α * (ω ^ 2 * α) + (ω * α) * (ω ^ 2 * α) = 0 := by
    linear_combination α ^ 2 * hω + α ^ 2 * hc
  have hs3 : α * (ω * α) * (ω ^ 2 * α) = 2 := by
    calc
      α * (ω * α) * (ω ^ 2 * α) = α ^ 3 * ω ^ 3 := by ring
      _ = 2 * 1 := by rw [hα, hc]
      _ = 2 := mul_one 2
  have h2 : (2 : L[X]) = C (2 : L) := (map_ofNat C 2).symm
  have hpoly : (X - C α) * (X - C (ω * α)) * (X - C (ω ^ 2 * α)) =
      X ^ 3 - C (α + ω * α + ω ^ 2 * α) * X ^ 2 +
        C (α * (ω * α) + α * (ω ^ 2 * α) + (ω * α) * (ω ^ 2 * α)) * X -
        C (α * (ω * α) * (ω ^ 2 * α)) := by
    simp only [map_add, map_mul]
    ring
  rw [hpoly, hs1, hs2, hs3, h2]
  simp

/-- Any splitting field `L` of `X ^ 3 - 2` over `ℚ` contains `α` and `ω` with `α ^ 3 = 2` and
`ω ^ 2 + ω + 1 = 0`. -/
theorem exists_cubic_root_and_omega [IsSplittingField ℚ L cubicPoly] :
    ∃ α ω : L, α ^ 3 = 2 ∧ ω ^ 2 + ω + 1 = 0 := by
  have hsplit : (cubicPoly.map (algebraMap ℚ L)).Splits :=
    IsSplittingField.splits L cubicPoly
  have hmap_deg : (cubicPoly.map (algebraMap ℚ L)).natDegree = 3 := by
    rw [cubicPoly_monic.natDegree_map, cubicPoly_natDegree]
  have hmap_deg_ne : (cubicPoly.map (algebraMap ℚ L)).degree ≠ 0 :=
    degree_ne_of_natDegree_ne (by rw [hmap_deg]; decide)
  obtain ⟨α, hα_root⟩ := hsplit.exists_eval_eq_zero hmap_deg_ne
  have hα : α ^ 3 = 2 := by
    rw [cubicPoly_def] at hα_root
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat,
      eval_sub, eval_pow, eval_X, eval_ofNat] at hα_root
    exact sub_eq_zero.mp hα_root
  have ha : α ≠ 0 := alpha_ne_zero hα
  let q : L[X] := X ^ 2 + C α * X + C (α ^ 2)
  have hfac : cubicPoly.map (algebraMap ℚ L) = (X - C α) * q := by
    rw [cubicPoly_def]
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat, q]
    have h2 : (2 : L[X]) = C (α ^ 3) := by
      rw [hα]
      exact (map_ofNat C 2).symm
    rw [h2]
    simp only [map_pow]
    ring
  have hq_split : q.Splits := by
    have hne : cubicPoly.map (algebraMap ℚ L) ≠ 0 := by
      intro h0
      rw [h0, natDegree_zero] at hmap_deg
      omega
    exact hsplit.of_dvd hne ⟨X - C α, by rw [hfac, mul_comm]⟩
  have hq_deg : q.natDegree = 2 := by
    dsimp only [q]
    compute_degree!
  have hq_deg_ne : q.degree ≠ 0 :=
    degree_ne_of_natDegree_ne (by rw [hq_deg]; decide)
  obtain ⟨β, hβ_root⟩ := hq_split.exists_eval_eq_zero hq_deg_ne
  have hβ : β ^ 2 + α * β + α ^ 2 = 0 := by
    simpa [q, eval_add, eval_mul, eval_pow, eval_X, eval_C] using hβ_root
  refine ⟨α, β / α, hα, ?_⟩
  field_simp [ha]
  linear_combination hβ

/-- The three roots `cubicRoots α ω` generate the splitting field `L` over `ℚ`. -/
theorem adjoin_cubicRoots_eq_top [IsSplittingField ℚ L cubicPoly] {α ω : L}
    (hα : α ^ 3 = 2) (hω : ω ^ 2 + ω + 1 = 0) :
    IntermediateField.adjoin ℚ (Set.range (cubicRoots α ω)) = ⊤ :=
  adjoin_range_eq_top_of_isSplittingField cubicPoly cubicPoly_ne_zero (cubicRoots α ω)
    (cubicPoly_map_eq_prod hα hω)

/-- The elements `α` and `ω` generate the splitting field `L` over `ℚ`. -/
theorem adjoin_alpha_omega_eq_top [IsSplittingField ℚ L cubicPoly] {α ω : L}
    (hα : α ^ 3 = 2) (hω : ω ^ 2 + ω + 1 = 0) :
    IntermediateField.adjoin ℚ ({α, ω} : Set L) = ⊤ := by
  refine le_antisymm le_top ?_
  rw [← adjoin_cubicRoots_eq_top hα hω, IntermediateField.adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  have ha : α ∈ IntermediateField.adjoin ℚ ({α, ω} : Set L) :=
    IntermediateField.subset_adjoin ℚ _ (Set.mem_insert α {ω})
  have hw : ω ∈ IntermediateField.adjoin ℚ ({α, ω} : Set L) :=
    IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem α (Set.mem_singleton ω))
  fin_cases i
  · exact ha
  · exact mul_mem hw ha
  · exact mul_mem (pow_mem hw 2) ha

/-- Any splitting field `L` of `X ^ 3 - 2` over `ℚ` is Galois over `ℚ`. -/
theorem isGalois_cubic [IsSplittingField ℚ L cubicPoly] : IsGalois ℚ L :=
  IsGalois.of_separable_splitting_field cubicPoly_separable

/-- Any splitting field `L` of `X ^ 3 - 2` over `ℚ` is finite dimensional over `ℚ`. -/
theorem finiteDimensional_cubic [IsSplittingField ℚ L cubicPoly] : FiniteDimensional ℚ L :=
  IsSplittingField.finiteDimensional L cubicPoly

/-- Any splitting field `L` of `X ^ 3 - 2` over `ℚ` has degree `[L : ℚ] = 6`. -/
theorem finrank_cubic_splittingField [IsSplittingField ℚ L cubicPoly] :
    Module.finrank ℚ L = 6 := by
  let e : L ≃ₐ[ℚ] cubicPoly.SplittingField := IsSplittingField.algEquiv L cubicPoly
  have hfin : Module.finrank ℚ L = Module.finrank ℚ cubicPoly.SplittingField :=
    e.toLinearEquiv.finrank_eq
  rw [hfin, ← Polynomial.Gal.card_of_separable cubicPoly_separable, cubicPoly_def]
  exact TauCeti.natCard_gal_X_pow_three_sub_two

/-- The Galois group `Gal(L/ℚ)` of the splitting field of `X ^ 3 - 2` has cardinality `6`. -/
theorem natCard_gal_cubic [IsSplittingField ℚ L cubicPoly] : Nat.card Gal(L/ℚ) = 6 := by
  have := finiteDimensional_cubic (L := L)
  have := isGalois_cubic (L := L)
  rw [IsGalois.card_aut_eq_finrank, finrank_cubic_splittingField]

end FieldAlgebra

end CubicSetup

section PermFinThree

/-- The 3-cycle `(1 2 3)` in 1-based notation, sending `0 ↦ 1 ↦ 2 ↦ 0`. -/
def perm231 : Equiv.Perm (Fin 3) :=
  Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2

/-- The 3-cycle `(1 3 2)` in 1-based notation, sending `0 ↦ 2 ↦ 1 ↦ 0`. -/
def perm312 : Equiv.Perm (Fin 3) :=
  Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1

theorem perm231_def : perm231 = Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 := by rfl

theorem perm312_def : perm312 = Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 := by rfl

@[simp] theorem perm231_zero : perm231 0 = 1 := by decide
@[simp] theorem perm231_one : perm231 1 = 2 := by decide
@[simp] theorem perm231_two : perm231 2 = 0 := by decide

@[simp] theorem perm312_zero : perm312 0 = 2 := by decide
@[simp] theorem perm312_one : perm312 1 = 0 := by decide
@[simp] theorem perm312_two : perm312 2 = 1 := by decide

/-- Inverse of `perm231` is `perm312`. -/
theorem perm231_inv : perm231⁻¹ = perm312 := by
  ext i
  fin_cases i <;> decide

/-- Inverse of `perm312` is `perm231`. -/
theorem perm312_inv : perm312⁻¹ = perm231 := by
  ext i
  fin_cases i <;> decide

/-- Product `perm231 * perm312 = 1`. -/
theorem perm231_mul_perm312 : perm231 * perm312 = 1 := by
  ext i
  fin_cases i <;> decide

/-- Product `perm312 * perm231 = 1`. -/
theorem perm312_mul_perm231 : perm312 * perm231 = 1 := by
  ext i
  fin_cases i <;> decide

/-- Square `perm231 * perm231 = perm312`. -/
theorem perm231_sq : perm231 * perm231 = perm312 := by
  ext i
  fin_cases i <;> decide

/-- Square `perm312 * perm312 = perm231`. -/
theorem perm312_sq : perm312 * perm312 = perm231 := by
  ext i
  fin_cases i <;> decide

/-- Exhaustive case enumeration of all 6 elements of `Equiv.Perm (Fin 3)`. -/
theorem perm_fin3_cases (σ : Equiv.Perm (Fin 3)) :
    σ = 1 ∨ σ = Equiv.swap 1 2 ∨ σ = perm231 ∨ σ = Equiv.swap 0 1 ∨
      σ = perm312 ∨ σ = Equiv.swap 0 2 := by
  have h0 : σ 0 = 0 ∨ σ 0 = 1 ∨ σ 0 = 2 := by omega
  have h1 : σ 1 = 0 ∨ σ 1 = 1 ∨ σ 1 = 2 := by omega
  have h2 : σ 2 = 0 ∨ σ 2 = 1 ∨ σ 2 = 2 := by omega
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  rcases h0 with ha | ha | ha <;> rcases h1 with hb | hb | hb <;>
    rcases h2 with hc | hc | hc
  all_goals
    try exact False.elim (h01 (ha.trans hb.symm))
    try exact False.elim (h02 (ha.trans hc.symm))
    try exact False.elim (h12 (hb.trans hc.symm))
  · left; apply Equiv.ext; intro i
    fin_cases i <;>
      [exact ha.trans (by decide); exact hb.trans (by decide); exact hc.trans (by decide)]
  · right; left; apply Equiv.ext; intro i
    fin_cases i <;>
      [exact ha.trans (by decide); exact hb.trans (by decide); exact hc.trans (by decide)]
  · right; right; right; left; apply Equiv.ext; intro i
    fin_cases i <;>
      [exact ha.trans (by decide); exact hb.trans (by decide); exact hc.trans (by decide)]
  · right; right; left; apply Equiv.ext; intro i
    fin_cases i <;>
      [exact ha.trans (by decide); exact hb.trans (by decide); exact hc.trans (by decide)]
  · right; right; right; right; left; apply Equiv.ext; intro i
    fin_cases i <;>
      [exact ha.trans (by decide); exact hb.trans (by decide); exact hc.trans (by decide)]
  · right; right; right; right; right; apply Equiv.ext; intro i
    fin_cases i <;>
      [exact ha.trans (by decide); exact hb.trans (by decide); exact hc.trans (by decide)]

/-- The subgroup `⟨(23)⟩ = {123, 132}` fixing `0` (`x₁ = α`). -/
def subgroup23 : Subgroup (Equiv.Perm (Fin 3)) :=
  Subgroup.zpowers (Equiv.swap (1 : Fin 3) 2)

/-- The subgroup `⟨(13)⟩ = {123, 321}` fixing `1` (`x₂ = ω α`). -/
def subgroup13 : Subgroup (Equiv.Perm (Fin 3)) :=
  Subgroup.zpowers (Equiv.swap (0 : Fin 3) 2)

/-- The subgroup `⟨(12)⟩ = {123, 213}` fixing `2` (`x₃ = ω ^ 2 α`). -/
def subgroup12 : Subgroup (Equiv.Perm (Fin 3)) :=
  Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)

theorem subgroup23_def : subgroup23 = Subgroup.zpowers (Equiv.swap (1 : Fin 3) 2) := by rfl
theorem subgroup13_def : subgroup13 = Subgroup.zpowers (Equiv.swap (0 : Fin 3) 2) := by rfl
theorem subgroup12_def : subgroup12 = Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) := by rfl

private theorem mem_zpowers_swap_iff {a b : Fin 3} (σ : Equiv.Perm (Fin 3)) :
    σ ∈ Subgroup.zpowers (Equiv.swap a b) ↔ σ = 1 ∨ σ = Equiv.swap a b := by
  constructor
  · intro hσ
    obtain ⟨k, hk0⟩ := Subgroup.mem_zpowers_iff.mp hσ
    rw [← hk0]
    have hsq : Equiv.swap a b ^ (2 : ℤ) = 1 := by
      rw [zpow_two, Equiv.swap_mul_self]
    have hdiv : 2 * (k / 2) + k % 2 = k := by omega
    have hrem : k % 2 = 0 ∨ k % 2 = 1 := by omega
    have hk : Equiv.swap a b ^ k = Equiv.swap a b ^ (2 * (k / 2) + k % 2) := by rw [hdiv]
    rw [hk, zpow_add, zpow_mul, hsq, one_zpow, one_mul]
    rcases hrem with h0 | h1
    · left; simp [h0]
    · right; simp [h1]
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers _

@[simp]
theorem mem_subgroup23_iff (σ : Equiv.Perm (Fin 3)) :
    σ ∈ subgroup23 ↔ σ = 1 ∨ σ = Equiv.swap 1 2 :=
  mem_zpowers_swap_iff σ

@[simp]
theorem mem_subgroup13_iff (σ : Equiv.Perm (Fin 3)) :
    σ ∈ subgroup13 ↔ σ = 1 ∨ σ = Equiv.swap 0 2 :=
  mem_zpowers_swap_iff σ

@[simp]
theorem mem_subgroup12_iff (σ : Equiv.Perm (Fin 3)) :
    σ ∈ subgroup12 ↔ σ = 1 ∨ σ = Equiv.swap 0 1 :=
  mem_zpowers_swap_iff σ

theorem mem_subgroup23_iff_apply_zero (σ : Equiv.Perm (Fin 3)) :
    σ ∈ subgroup23 ↔ σ 0 = 0 := by
  rw [mem_subgroup23_iff]
  rcases perm_fin3_cases σ with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem mem_subgroup13_iff_apply_one (σ : Equiv.Perm (Fin 3)) :
    σ ∈ subgroup13 ↔ σ 1 = 1 := by
  rw [mem_subgroup13_iff]
  rcases perm_fin3_cases σ with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem mem_subgroup12_iff_apply_two (σ : Equiv.Perm (Fin 3)) :
    σ ∈ subgroup12 ↔ σ 2 = 2 := by
  rw [mem_subgroup12_iff]
  rcases perm_fin3_cases σ with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem mem_alternatingGroup_fin3_iff (σ : Equiv.Perm (Fin 3)) :
    σ ∈ alternatingGroup (Fin 3) ↔ σ = 1 ∨ σ = perm231 ∨ σ = perm312 := by
  rw [Equiv.Perm.mem_alternatingGroup]
  have hs12 : Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) = -1 := Equiv.Perm.sign_swap (by decide)
  have hs02 : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 2) = -1 := Equiv.Perm.sign_swap (by decide)
  have hs01 : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 := Equiv.Perm.sign_swap (by decide)
  have h231 : Equiv.Perm.sign perm231 = 1 := by
    rw [perm231_def, map_mul, hs01, hs12]; decide
  have h312 : Equiv.Perm.sign perm312 = 1 := by
    rw [perm312_def, map_mul, hs12, hs01]; decide
  rcases perm_fin3_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
  · simp
  · rw [hs12]; decide
  · simp [h231]
  · rw [hs01]; decide
  · simp [h312]
  · rw [hs02]; decide

/-- Conjugating `subgroup23` by `perm231` yields `subgroup13`. -/
theorem conj_perm231_subgroup23 : MulAut.conj perm231 • subgroup23 = subgroup13 := by
  ext σ
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, ← map_inv,
    MulAut.conj_apply, inv_inv, mem_subgroup23_iff, mem_subgroup13_iff]
  rcases perm_fin3_cases σ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [mul_one, perm231_inv] <;> decide

/-- Conjugating `subgroup23` by `perm312` yields `subgroup12`. -/
theorem conj_perm312_subgroup23 : MulAut.conj perm312 • subgroup23 = subgroup12 := by
  ext σ
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, ← map_inv,
    MulAut.conj_apply, inv_inv, mem_subgroup23_iff, mem_subgroup12_iff]
  rcases perm_fin3_cases σ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [mul_one, perm312_inv] <;> decide

private theorem natCard_zpowers_swap {a b : Fin 3} (hab : a ≠ b) :
    Nat.card (Subgroup.zpowers (Equiv.swap a b)) = 2 := by
  have hne : Equiv.swap a b ≠ 1 := Equiv.swap_eq_refl_iff.not.mpr hab
  have heq : (Subgroup.zpowers (Equiv.swap a b) : Set (Equiv.Perm (Fin 3))) =
      ({1, Equiv.swap a b} : Finset (Equiv.Perm (Fin 3))) := by
    ext σ
    simp [mem_zpowers_swap_iff σ]
  rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq, heq, Set.ncard_coe_finset,
    Finset.card_pair hne.symm]

/-- Cardinality of `subgroup23` is `2`. -/
theorem natCard_subgroup23 : Nat.card subgroup23 = 2 :=
  natCard_zpowers_swap (by decide)

/-- Cardinality of `subgroup13` is `2`. -/
theorem natCard_subgroup13 : Nat.card subgroup13 = 2 :=
  natCard_zpowers_swap (by decide)

/-- Cardinality of `subgroup12` is `2`. -/
theorem natCard_subgroup12 : Nat.card subgroup12 = 2 :=
  natCard_zpowers_swap (by decide)

private theorem natCard_alternatingGroup_fin3 : Nat.card (alternatingGroup (Fin 3)) = 3 := by
  rw [nat_card_alternatingGroup, Nat.card_fin]
  decide

end PermFinThree

section GaloisCorrespondenceTable

variable {L : Type*} [Field L] [Algebra ℚ L] [IsSplittingField ℚ L cubicPoly]
variable {α ω : L} (hα : α ^ 3 = 2) (hω : ω ^ 2 + ω + 1 = 0)
include hα hω

/-- Full Galois group `galPermGroup` equals `⊤` (`Equiv.Perm (Fin 3)`). -/
theorem cubicGalPermGroup_eq_top :
    galPermGroup cubicPoly cubicPoly_ne_zero (cubicRoots α ω)
        (cubicRoots_injective hα hω) (cubicPoly_map_eq_prod hα hω) = ⊤ := by
  have := finiteDimensional_cubic (L := L)
  let e := galPermEquiv cubicPoly cubicPoly_ne_zero (cubicRoots α ω)
    (cubicRoots_injective hα hω) (cubicPoly_map_eq_prod hα hω)
    (adjoin_cubicRoots_eq_top hα hω)
  refine Subgroup.eq_top_of_card_eq _ ?_
  rw [← Nat.card_congr e.toEquiv, natCard_gal_cubic, Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]
  decide

/-- Explicit isomorphism `Gal(L/ℚ) ≃* Equiv.Perm (Fin 3)` induced by the roots
`cubicRoots α ω`. -/
noncomputable def cubicGalPermEquiv : Gal(L/ℚ) ≃* Equiv.Perm (Fin 3) :=
  (galPermEquiv cubicPoly cubicPoly_ne_zero (cubicRoots α ω)
    (cubicRoots_injective hα hω) (cubicPoly_map_eq_prod hα hω)
    (adjoin_cubicRoots_eq_top hα hω)).trans
    ((MulEquiv.subgroupCongr (cubicGalPermGroup_eq_top hα hω)).trans Subgroup.topEquiv)

/-- Evaluation of `cubicGalPermEquiv` agrees with `galPermHom`. -/
theorem cubicGalPermEquiv_apply (γ : Gal(L/ℚ)) :
    cubicGalPermEquiv hα hω γ =
      galPermHom cubicPoly cubicPoly_ne_zero (cubicRoots α ω)
        (cubicRoots_injective hα hω) (cubicPoly_map_eq_prod hα hω) γ := by
  simp [cubicGalPermEquiv]

private theorem natCard_comap_galPermHom (H : Subgroup (Equiv.Perm (Fin 3))) :
    Nat.card (H.comap (galPermHom cubicPoly cubicPoly_ne_zero (cubicRoots α ω)
      (cubicRoots_injective hα hω) (cubicPoly_map_eq_prod hα hω))) = Nat.card H := by
  let e := cubicGalPermEquiv hα hω
  refine Nat.card_congr
    ⟨fun x ↦ ⟨e x.1, by
       change cubicGalPermEquiv hα hω x.1 ∈ H
       rw [cubicGalPermEquiv_apply]
       exact x.2⟩,
     fun y ↦ ⟨e.symm y.1, by
       rw [Subgroup.mem_comap, ← cubicGalPermEquiv_apply hα hω,
         show cubicGalPermEquiv hα hω (e.symm y.1) = y.1 from e.apply_symm_apply y.1]
       exact y.2⟩,
     fun x ↦ Subtype.ext (e.symm_apply_apply x.1),
     fun y ↦ Subtype.ext (e.apply_symm_apply y.1)⟩

private theorem fixedField_eq_of_fixingSubgroup_eq_comap
    (M : IntermediateField ℚ L) (H : Subgroup (Equiv.Perm (Fin 3)))
    (hfix : M.fixingSubgroup = H.comap (galPermHom cubicPoly cubicPoly_ne_zero
      (cubicRoots α ω) (cubicRoots_injective hα hω) (cubicPoly_map_eq_prod hα hω))) :
    galPermSubgroup cubicPoly cubicPoly_ne_zero (cubicRoots α ω)
        (cubicRoots_injective hα hω) (cubicPoly_map_eq_prod hα hω) M.fixingSubgroup = H ∧
      IntermediateField.fixedField (H.comap (galPermHom cubicPoly cubicPoly_ne_zero
        (cubicRoots α ω) (cubicRoots_injective hα hω) (cubicPoly_map_eq_prod hα hω))) = M := by
  have := finiteDimensional_cubic (L := L)
  have := isGalois_cubic (L := L)
  refine ⟨?_, ?_⟩
  · rw [hfix]
    exact galPermSubgroup_comap_eq_self cubicPoly cubicPoly_ne_zero (cubicRoots α ω)
      (cubicRoots_injective hα hω) (cubicPoly_map_eq_prod hα hω)
      ((cubicGalPermGroup_eq_top hα hω).symm ▸ le_top)
  · rw [← hfix]
    exact IsGalois.fixedField_fixingSubgroup M

private theorem finrank_of_fixingSubgroup_eq_comap
    (M : IntermediateField ℚ L) (H : Subgroup (Equiv.Perm (Fin 3)))
    (hfix : M.fixingSubgroup = H.comap (galPermHom cubicPoly cubicPoly_ne_zero
      (cubicRoots α ω) (cubicRoots_injective hα hω) (cubicPoly_map_eq_prod hα hω))) :
    Module.finrank ℚ M * Nat.card H = 6 := by
  have := finiteDimensional_cubic (L := L)
  have hM := (fixedField_eq_of_fixingSubgroup_eq_comap hα hω M H hfix).2
  have htower := Module.finrank_mul_finrank ℚ M L
  rw [finrank_cubic_splittingField] at htower
  have hdeg : Module.finrank M L = Nat.card H := by
    conv_lhs => rw [← hM]
    rw [IntermediateField.finrank_fixedField_eq_card, natCard_comap_galPermHom hα hω]
  rwa [hdeg] at htower

/-- Galois subgroup image of `⊥.fixingSubgroup` is `⊤` (`S₃`), corresponding to degree `1`. -/
theorem galPermSubgroup_bot :
    galPermSubgroup cubicPoly cubicPoly_ne_zero (cubicRoots α ω)
        (cubicRoots_injective hα hω) (cubicPoly_map_eq_prod hα hω)
        (⊥ : IntermediateField ℚ L).fixingSubgroup = ⊤ := by
  rw [IntermediateField.fixingSubgroup_bot, galPermSubgroup_top, cubicGalPermGroup_eq_top hα hω]

/-- Fixed field of the full Galois group `S₃` equals `⊥` (`ℚ`). -/
theorem fixedField_top_cubic :
    IntermediateField.fixedField ((⊤ : Subgroup (Equiv.Perm (Fin 3))).comap
      (galPermHom cubicPoly cubicPoly_ne_zero (cubicRoots α ω)
        (cubicRoots_injective hα hω) (cubicPoly_map_eq_prod hα hω))) = ⊥ := by
  have := finiteDimensional_cubic (L := L)
  have := isGalois_cubic (L := L)
  rw [Subgroup.comap_top, IsGalois.fixedField_top]

omit [IsSplittingField ℚ L cubicPoly] hα hω in
/-- Extension degree of the base field `⊥` over `ℚ` is `1`. -/
theorem finrank_bot_cubic : Module.finrank ℚ (⊥ : IntermediateField ℚ L) = 1 :=
  IntermediateField.finrank_bot

omit [IsSplittingField ℚ L cubicPoly] in
/-- Galois subgroup image of `⊤.fixingSubgroup` is `⊥` (`{e}`), corresponding to degree `6`. -/
theorem galPermSubgroup_top_cubic :
    galPermSubgroup cubicPoly cubicPoly_ne_zero (cubicRoots α ω)
        (cubicRoots_injective hα hω) (cubicPoly_map_eq_prod hα hω)
        (⊤ : IntermediateField ℚ L).fixingSubgroup = ⊥ := by
  rw [IntermediateField.fixingSubgroup_top, galPermSubgroup_def, Subgroup.map_bot]

/-- Fixed field of the trivial Galois subgroup `{e}` equals `⊤` (`L`). -/
theorem fixedField_bot_cubic :
    IntermediateField.fixedField ((⊥ : Subgroup (Equiv.Perm (Fin 3))).comap
      (galPermHom cubicPoly cubicPoly_ne_zero (cubicRoots α ω)
        (cubicRoots_injective hα hω) (cubicPoly_map_eq_prod hα hω))) = ⊤ := by
  have hinj : Function.Injective (galPermHom cubicPoly cubicPoly_ne_zero (cubicRoots α ω)
      (cubicRoots_injective hα hω) (cubicPoly_map_eq_prod hα hω)) :=
    galPermHom_injective cubicPoly cubicPoly_ne_zero (cubicRoots α ω)
      (cubicRoots_injective hα hω) (cubicPoly_map_eq_prod hα hω)
      (adjoin_cubicRoots_eq_top hα hω)
  have hker : (⊥ : Subgroup (Equiv.Perm (Fin 3))).comap (galPermHom cubicPoly cubicPoly_ne_zero
      (cubicRoots α ω) (cubicRoots_injective hα hω) (cubicPoly_map_eq_prod hα hω)) = ⊥ :=
    (MonoidHom.ker_eq_bot_iff _).mpr hinj
  rw [hker, IntermediateField.fixedField_bot]

omit hα hω in
/-- Extension degree of `⊤` (`L`) over `ℚ` is `6`. -/
theorem finrank_top_cubic : Module.finrank ℚ (⊤ : IntermediateField ℚ L) = 6 := by
  rw [IntermediateField.finrank_top', finrank_cubic_splittingField]

omit [IsSplittingField ℚ L cubicPoly] in
private theorem fixingSubgroup_adjoin_root {i : Fin 3} (H : Subgroup (Equiv.Perm (Fin 3)))
    (hH : ∀ σ : Equiv.Perm (Fin 3), σ ∈ H ↔ σ i = i) :
    ℚ⟮cubicRoots α ω i⟯.fixingSubgroup = H.comap (galPermHom cubicPoly cubicPoly_ne_zero
      (cubicRoots α ω) (cubicRoots_injective hα hω) (cubicPoly_map_eq_prod hα hω)) := by
  ext γ
  rw [IntermediateField.mem_fixingSubgroup_iff, Subgroup.mem_comap, hH]
  constructor
  · intro h
    apply cubicRoots_injective hα hω
    rw [x_galPermHom_apply (f := cubicPoly) (hf := cubicPoly_ne_zero)
      (x := cubicRoots α ω) (hx := cubicRoots_injective hα hω)
      (hsplit := cubicPoly_map_eq_prod hα hω)]
    exact h (cubicRoots α ω i) (IntermediateField.mem_adjoin_simple_self ℚ _)
  · intro hi y hy
    have hy' : y ∈ ℚ⟮cubicRoots α ω i⟯ := hy
    have hfix : ℚ⟮cubicRoots α ω i⟯ ≤ IntermediateField.fixedField (Subgroup.zpowers γ) := by
      rw [IntermediateField.adjoin_simple_le_iff, IntermediateField.mem_fixedField_iff]
      intro δ hδ
      rcases Subgroup.mem_zpowers_iff.mp hδ with ⟨k, rfl⟩
      have hγ : γ (cubicRoots α ω i) = cubicRoots α ω i := by
        rw [← x_galPermHom_apply (f := cubicPoly) (hf := cubicPoly_ne_zero)
          (x := cubicRoots α ω) (hx := cubicRoots_injective hα hω)
          (hsplit := cubicPoly_map_eq_prod hα hω) γ i, hi]
      clear hδ
      induction k using Int.induction_on with
      | zero => simp
      | succ n ih => rw [zpow_add, zpow_one, AlgEquiv.mul_apply, hγ, ih]
      | pred n ih =>
        have hγ_inv : γ⁻¹ (cubicRoots α ω i) = cubicRoots α ω i :=
          γ.injective (by change γ (γ.symm _) = _; rw [AlgEquiv.apply_symm_apply, hγ])
        rw [sub_eq_add_neg, zpow_add, zpow_neg_one, AlgEquiv.mul_apply, hγ_inv, ih]
    have hy_fix := hfix hy'
    rw [IntermediateField.mem_fixedField_iff] at hy_fix
    exact hy_fix γ (Subgroup.mem_zpowers γ)

omit [IsSplittingField ℚ L cubicPoly] in
/-- Fixing subgroup of `ℚ⟮α⟯` corresponds to `subgroup23` (`⟨(23)⟩`). -/
theorem fixingSubgroup_adjoin_alpha :
    ℚ⟮α⟯.fixingSubgroup = subgroup23.comap (galPermHom cubicPoly cubicPoly_ne_zero
      (cubicRoots α ω) (cubicRoots_injective hα hω) (cubicPoly_map_eq_prod hα hω)) :=
  fixingSubgroup_adjoin_root hα hω (i := 0) subgroup23 mem_subgroup23_iff_apply_zero

/-- Galois subgroup image of `ℚ⟮α⟯.fixingSubgroup` equals `subgroup23` (`⟨(23)⟩`). -/
theorem galPermSubgroup_adjoin_alpha :
    galPermSubgroup cubicPoly cubicPoly_ne_zero (cubicRoots α ω)
      (cubicRoots_injective hα hω) (cubicPoly_map_eq_prod hα hω) ℚ⟮α⟯.fixingSubgroup =
      subgroup23 :=
  (fixedField_eq_of_fixingSubgroup_eq_comap hα hω ℚ⟮α⟯ subgroup23
    (fixingSubgroup_adjoin_alpha hα hω)).1

/-- Fixed field corresponding to `subgroup23` (`⟨(23)⟩`) equals `ℚ⟮α⟯`. -/
theorem fixedField_subgroup23 :
    IntermediateField.fixedField (subgroup23.comap (galPermHom cubicPoly cubicPoly_ne_zero
      (cubicRoots α ω) (cubicRoots_injective hα hω) (cubicPoly_map_eq_prod hα hω))) = ℚ⟮α⟯ :=
  (fixedField_eq_of_fixingSubgroup_eq_comap hα hω ℚ⟮α⟯ subgroup23
    (fixingSubgroup_adjoin_alpha hα hω)).2

/-- Extension degree `[ℚ⟮α⟯ : ℚ]` equals `3`. -/
theorem finrank_adjoin_alpha : Module.finrank ℚ ℚ⟮α⟯ = 3 := by
  have hm := finrank_of_fixingSubgroup_eq_comap hα hω ℚ⟮α⟯ subgroup23
    (fixingSubgroup_adjoin_alpha hα hω)
  rw [natCard_subgroup23] at hm
  omega

omit [IsSplittingField ℚ L cubicPoly] in
/-- Fixing subgroup of `ℚ⟮ω * α⟯` corresponds to `subgroup13` (`⟨(13)⟩`). -/
theorem fixingSubgroup_adjoin_omega_alpha :
    ℚ⟮ω * α⟯.fixingSubgroup = subgroup13.comap (galPermHom cubicPoly cubicPoly_ne_zero
      (cubicRoots α ω) (cubicRoots_injective hα hω) (cubicPoly_map_eq_prod hα hω)) :=
  fixingSubgroup_adjoin_root hα hω (i := 1) subgroup13 mem_subgroup13_iff_apply_one

/-- Galois subgroup image of `ℚ⟮ω * α⟯.fixingSubgroup` equals `subgroup13` (`⟨(13)⟩`). -/
theorem galPermSubgroup_adjoin_omega_alpha :
    galPermSubgroup cubicPoly cubicPoly_ne_zero (cubicRoots α ω)
      (cubicRoots_injective hα hω) (cubicPoly_map_eq_prod hα hω) ℚ⟮ω * α⟯.fixingSubgroup =
      subgroup13 :=
  (fixedField_eq_of_fixingSubgroup_eq_comap hα hω ℚ⟮ω * α⟯ subgroup13
    (fixingSubgroup_adjoin_omega_alpha hα hω)).1

/-- Fixed field corresponding to `subgroup13` (`⟨(13)⟩`) equals `ℚ⟮ω * α⟯`. -/
theorem fixedField_subgroup13 :
    IntermediateField.fixedField (subgroup13.comap (galPermHom cubicPoly cubicPoly_ne_zero
      (cubicRoots α ω) (cubicRoots_injective hα hω) (cubicPoly_map_eq_prod hα hω))) =
      ℚ⟮ω * α⟯ :=
  (fixedField_eq_of_fixingSubgroup_eq_comap hα hω ℚ⟮ω * α⟯ subgroup13
    (fixingSubgroup_adjoin_omega_alpha hα hω)).2

/-- Extension degree `[ℚ⟮ω * α⟯ : ℚ]` equals `3`. -/
theorem finrank_adjoin_omega_alpha : Module.finrank ℚ ℚ⟮ω * α⟯ = 3 := by
  have hm := finrank_of_fixingSubgroup_eq_comap hα hω ℚ⟮ω * α⟯ subgroup13
    (fixingSubgroup_adjoin_omega_alpha hα hω)
  rw [natCard_subgroup13] at hm
  omega

omit [IsSplittingField ℚ L cubicPoly] in
/-- Fixing subgroup of `ℚ⟮ω ^ 2 * α⟯` corresponds to `subgroup12` (`⟨(12)⟩`). -/
theorem fixingSubgroup_adjoin_omega_sq_alpha :
    ℚ⟮ω ^ 2 * α⟯.fixingSubgroup = subgroup12.comap (galPermHom cubicPoly cubicPoly_ne_zero
      (cubicRoots α ω) (cubicRoots_injective hα hω) (cubicPoly_map_eq_prod hα hω)) :=
  fixingSubgroup_adjoin_root hα hω (i := 2) subgroup12 mem_subgroup12_iff_apply_two

/-- Galois subgroup image of `ℚ⟮ω ^ 2 * α⟯.fixingSubgroup` equals `subgroup12` (`⟨(12)⟩`). -/
theorem galPermSubgroup_adjoin_omega_sq_alpha :
    galPermSubgroup cubicPoly cubicPoly_ne_zero (cubicRoots α ω)
      (cubicRoots_injective hα hω) (cubicPoly_map_eq_prod hα hω) ℚ⟮ω ^ 2 * α⟯.fixingSubgroup =
      subgroup12 :=
  (fixedField_eq_of_fixingSubgroup_eq_comap hα hω ℚ⟮ω ^ 2 * α⟯ subgroup12
    (fixingSubgroup_adjoin_omega_sq_alpha hα hω)).1

/-- Fixed field corresponding to `subgroup12` (`⟨(12)⟩`) equals `ℚ⟮ω ^ 2 * α⟯`. -/
theorem fixedField_subgroup12 :
    IntermediateField.fixedField (subgroup12.comap (galPermHom cubicPoly cubicPoly_ne_zero
      (cubicRoots α ω) (cubicRoots_injective hα hω) (cubicPoly_map_eq_prod hα hω))) =
      ℚ⟮ω ^ 2 * α⟯ :=
  (fixedField_eq_of_fixingSubgroup_eq_comap hα hω ℚ⟮ω ^ 2 * α⟯ subgroup12
    (fixingSubgroup_adjoin_omega_sq_alpha hα hω)).2

/-- Extension degree `[ℚ⟮ω ^ 2 * α⟯ : ℚ]` equals `3`. -/
theorem finrank_adjoin_omega_sq_alpha : Module.finrank ℚ ℚ⟮ω ^ 2 * α⟯ = 3 := by
  have hm := finrank_of_fixingSubgroup_eq_comap hα hω ℚ⟮ω ^ 2 * α⟯ subgroup12
    (fixingSubgroup_adjoin_omega_sq_alpha hα hω)
  rw [natCard_subgroup12] at hm
  omega

omit [Algebra ℚ L] [IsSplittingField ℚ L cubicPoly] hα in
/-- `1 + 2 * ω` satisfies `(1 + 2 * ω) ^ 2 = -3` and generates `ℚ⟮ω⟯`. -/
theorem one_add_two_mul_omega_sq : (1 + 2 * ω) ^ 2 = -3 := by
  linear_combination 4 * hω

omit [IsSplittingField ℚ L cubicPoly] hα hω in
/-- The intermediate fields `ℚ⟮ω⟯` and `ℚ⟮1 + 2 * ω⟯` coincide. -/
theorem adjoin_omega_eq_adjoin_sqrtNeg3 : ℚ⟮ω⟯ = ℚ⟮1 + 2 * ω⟯ := by
  refine le_antisymm ?_ ?_
  · rw [IntermediateField.adjoin_simple_le_iff]
    have hmem : 1 + 2 * ω ∈ ℚ⟮1 + 2 * ω⟯ := IntermediateField.mem_adjoin_simple_self ℚ _
    have h1 : (1 : L) ∈ ℚ⟮1 + 2 * ω⟯ := one_mem _
    have h2 : (2 : L) ∈ ℚ⟮1 + 2 * ω⟯ := ofNat_mem _ 2
    have h2_ne : (2 : L) ≠ 0 := by
      intro h0
      have h2' : algebraMap ℚ L 2 = algebraMap ℚ L 0 := by rw [map_ofNat, map_zero, h0]
      exact (algebraMap ℚ L).injective.ne (by norm_num) h2'
    have heq : ω = (1 + 2 * ω - 1) / 2 := by
      field_simp [h2_ne]
      ring
    have hres : (1 + 2 * ω - 1) / 2 ∈ ℚ⟮1 + 2 * ω⟯ := div_mem (sub_mem hmem h1) h2
    rwa [← heq] at hres
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact add_mem (one_mem _)
      (mul_mem (ofNat_mem _ 2) (IntermediateField.mem_adjoin_simple_self ℚ _))

omit [IsSplittingField ℚ L cubicPoly] in
private theorem gal_apply_omega_eq_iff (γ : Gal(L/ℚ)) :
    γ ω = ω ↔
      galPermHom cubicPoly cubicPoly_ne_zero (cubicRoots α ω)
        (cubicRoots_injective hα hω) (cubicPoly_map_eq_prod hα hω) γ ∈
          alternatingGroup (Fin 3) := by
  set σ := galPermHom cubicPoly cubicPoly_ne_zero (cubicRoots α ω)
    (cubicRoots_injective hα hω) (cubicPoly_map_eq_prod hα hω) γ
  have ha := alpha_ne_zero hα
  have hc := omega_cube hω
  have hne := omega_sq_ne_omega hω
  have hω_eq : ω = cubicRoots α ω 1 / cubicRoots α ω 0 := by
    simp only [cubicRoots_one, cubicRoots_zero]
    field_simp [ha]
  have hγ_ω : γ ω = cubicRoots α ω (σ 1) / cubicRoots α ω (σ 0) := by
    conv_lhs => rw [hω_eq, map_div₀]
    rw [← x_galPermHom_apply (f := cubicPoly) (hf := cubicPoly_ne_zero)
      (x := cubicRoots α ω) (hx := cubicRoots_injective hα hω)
      (hsplit := cubicPoly_map_eq_prod hα hω) γ 1,
      ← x_galPermHom_apply (f := cubicPoly) (hf := cubicPoly_ne_zero)
        (x := cubicRoots α ω) (hx := cubicRoots_injective hα hω)
        (hsplit := cubicPoly_map_eq_prod hα hω) γ 0]
  rw [hγ_ω, mem_alternatingGroup_fin3_iff]
  rcases perm_fin3_cases σ with h | h | h | h | h | h <;> rw [h]
  · simp [ha]
  · have h0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
    have h1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
    rw [h0, h1]
    simp only [cubicRoots_two, cubicRoots_zero]
    have hdiv : ω ^ 2 * α / α = ω ^ 2 := by
      field_simp [ha]
    rw [hdiv]
    refine ⟨fun hEq ↦ False.elim (hne hEq), fun hDisj ↦ ?_⟩
    exfalso; revert hDisj; decide
  · simp only [perm231_one, perm231_zero, cubicRoots_two, cubicRoots_one]
    have hdiv : ω ^ 2 * α / (ω * α) = ω := by
      field_simp [ha, omega_ne_zero hω]
    simp [hdiv]
  · have h0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := by decide
    have h1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
    rw [h0, h1]
    simp only [cubicRoots_zero, cubicRoots_one]
    have hdiv : α / (ω * α) = ω ^ 2 := by
      field_simp [ha, omega_ne_zero hω]
      rw [← hc]
    rw [hdiv]
    refine ⟨fun hEq ↦ False.elim (hne hEq), fun hDisj ↦ ?_⟩
    exfalso; revert hDisj; decide
  · simp only [perm312_one, perm312_zero, cubicRoots_zero, cubicRoots_two]
    have hdiv : α / (ω ^ 2 * α) = ω := by
      field_simp [ha, omega_ne_zero hω]
      rw [← hc]
    simp [hdiv]
  · have h0 : Equiv.swap (0 : Fin 3) 2 0 = 2 := by decide
    have h1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
    rw [h0, h1]
    simp only [cubicRoots_one, cubicRoots_two]
    have hdiv : ω * α / (ω ^ 2 * α) = ω ^ 2 := by
      field_simp [ha, omega_ne_zero hω]
      rw [← hc]
    rw [hdiv]
    refine ⟨fun hEq ↦ False.elim (hne hEq), fun hDisj ↦ ?_⟩
    exfalso; revert hDisj; decide

omit [IsSplittingField ℚ L cubicPoly] in
/-- Fixing subgroup of `ℚ⟮ω⟯` corresponds to `alternatingGroup (Fin 3)` (`A₃`). -/
theorem fixingSubgroup_adjoin_omega :
    ℚ⟮ω⟯.fixingSubgroup = (alternatingGroup (Fin 3)).comap (galPermHom cubicPoly cubicPoly_ne_zero
      (cubicRoots α ω) (cubicRoots_injective hα hω) (cubicPoly_map_eq_prod hα hω)) := by
  ext γ
  rw [IntermediateField.mem_fixingSubgroup_iff, Subgroup.mem_comap,
    ← gal_apply_omega_eq_iff hα hω]
  constructor
  · intro h
    exact h ω (IntermediateField.mem_adjoin_simple_self ℚ ω)
  · intro hω_fix y hy
    have hfix : ℚ⟮ω⟯ ≤ IntermediateField.fixedField (Subgroup.zpowers γ) := by
      rw [IntermediateField.adjoin_simple_le_iff, IntermediateField.mem_fixedField_iff]
      intro δ hδ
      rcases Subgroup.mem_zpowers_iff.mp hδ with ⟨k, rfl⟩
      clear hδ
      induction k using Int.induction_on with
      | zero => simp
      | succ n ih => rw [zpow_add, zpow_one, AlgEquiv.mul_apply, hω_fix, ih]
      | pred n ih =>
        have hω_inv : γ⁻¹ ω = ω :=
          γ.injective (by change γ (γ.symm _) = _; rw [AlgEquiv.apply_symm_apply, hω_fix])
        rw [sub_eq_add_neg, zpow_add, zpow_neg_one, AlgEquiv.mul_apply, hω_inv, ih]
    have hy_fix := hfix hy
    rw [IntermediateField.mem_fixedField_iff] at hy_fix
    exact hy_fix γ (Subgroup.mem_zpowers γ)

/-- Galois subgroup image of `ℚ⟮ω⟯.fixingSubgroup` equals `alternatingGroup (Fin 3)`. -/
theorem galPermSubgroup_adjoin_omega :
    galPermSubgroup cubicPoly cubicPoly_ne_zero (cubicRoots α ω)
      (cubicRoots_injective hα hω) (cubicPoly_map_eq_prod hα hω) ℚ⟮ω⟯.fixingSubgroup =
      alternatingGroup (Fin 3) :=
  (fixedField_eq_of_fixingSubgroup_eq_comap hα hω ℚ⟮ω⟯ (alternatingGroup (Fin 3))
    (fixingSubgroup_adjoin_omega hα hω)).1

/-- Fixed field corresponding to `alternatingGroup (Fin 3)` equals `ℚ⟮ω⟯`. -/
theorem fixedField_alternatingGroup :
    IntermediateField.fixedField ((alternatingGroup (Fin 3)).comap
      (galPermHom cubicPoly cubicPoly_ne_zero (cubicRoots α ω)
        (cubicRoots_injective hα hω) (cubicPoly_map_eq_prod hα hω))) = ℚ⟮ω⟯ :=
  (fixedField_eq_of_fixingSubgroup_eq_comap hα hω ℚ⟮ω⟯ (alternatingGroup (Fin 3))
    (fixingSubgroup_adjoin_omega hα hω)).2

/-- Extension degree `[ℚ⟮ω⟯ : ℚ]` equals `2`. -/
theorem finrank_adjoin_omega : Module.finrank ℚ ℚ⟮ω⟯ = 2 := by
  have hm := finrank_of_fixingSubgroup_eq_comap hα hω ℚ⟮ω⟯ (alternatingGroup (Fin 3))
    (fixingSubgroup_adjoin_omega hα hω)
  rw [natCard_alternatingGroup_fin3] at hm
  omega

end GaloisCorrespondenceTable

section LinearFormV1

/-- Coefficients `c = (1, 3, 5)` defining `V₁ = x₁ + 3 x₂ + 5 x₃`. -/
def cubicCoeffs : Fin 3 → ℚ := ![1, 3, 5]

theorem cubicCoeffs_def : cubicCoeffs = ![1, 3, 5] := by rfl

@[simp] theorem cubicCoeffs_zero : cubicCoeffs 0 = 1 := by rfl
@[simp] theorem cubicCoeffs_one : cubicCoeffs 1 = 3 := by rfl
@[simp] theorem cubicCoeffs_two : cubicCoeffs 2 = 5 := by rfl

variable {L : Type*} [Field L] [Algebra ℚ L]

private theorem linearFormVal_cubicCoeffs_expand (α ω : L) (σ : Equiv.Perm (Fin 3)) :
    linearFormVal cubicCoeffs (cubicRoots α ω) σ =
      cubicRoots α ω (σ 0) + 3 * cubicRoots α ω (σ 1) + 5 * cubicRoots α ω (σ 2) := by
  rw [linearFormVal_apply, Fin.sum_univ_three]
  simp only [cubicCoeffs_zero, cubicCoeffs_one, cubicCoeffs_two, map_one, one_mul,
    map_ofNat]

/-- Evaluation of `V₁` at the identity permutation `123`. -/
theorem linearFormVal_cubic_123 {α ω : L} (hω : ω ^ 2 + ω + 1 = 0) :
    linearFormVal cubicCoeffs (cubicRoots α ω) 1 = (-4 - 2 * ω) * α := by
  rw [linearFormVal_cubicCoeffs_expand]
  simp only [Equiv.Perm.one_apply, cubicRoots_zero, cubicRoots_one, cubicRoots_two]
  linear_combination 5 * α * hω

/-- Evaluation of `V₁` at `(23)` (`132`). -/
theorem linearFormVal_cubic_132 {α ω : L} (hω : ω ^ 2 + ω + 1 = 0) :
    linearFormVal cubicCoeffs (cubicRoots α ω) (Equiv.swap 1 2) = (-2 + 2 * ω) * α := by
  have h0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  have h1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
  have h2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
  rw [linearFormVal_cubicCoeffs_expand, h0, h1, h2]
  simp only [cubicRoots_zero, cubicRoots_one, cubicRoots_two]
  linear_combination 3 * α * hω

/-- Evaluation of `V₁` at `perm231` (`231`). -/
theorem linearFormVal_cubic_231 {α ω : L} (hω : ω ^ 2 + ω + 1 = 0) :
    linearFormVal cubicCoeffs (cubicRoots α ω) perm231 = (2 - 2 * ω) * α := by
  rw [linearFormVal_cubicCoeffs_expand]
  simp only [perm231_zero, perm231_one, perm231_two, cubicRoots_zero, cubicRoots_one,
    cubicRoots_two]
  linear_combination 3 * α * hω

/-- Evaluation of `V₁` at `(12)` (`213`). -/
theorem linearFormVal_cubic_213 {α ω : L} (hω : ω ^ 2 + ω + 1 = 0) :
    linearFormVal cubicCoeffs (cubicRoots α ω) (Equiv.swap 0 1) = (-2 - 4 * ω) * α := by
  have h0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := by decide
  have h1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
  have h2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  rw [linearFormVal_cubicCoeffs_expand, h0, h1, h2]
  simp only [cubicRoots_zero, cubicRoots_one, cubicRoots_two]
  linear_combination 5 * α * hω

/-- Evaluation of `V₁` at `perm312` (`312`). -/
theorem linearFormVal_cubic_312 {α ω : L} (hω : ω ^ 2 + ω + 1 = 0) :
    linearFormVal cubicCoeffs (cubicRoots α ω) perm312 = (2 + 4 * ω) * α := by
  rw [linearFormVal_cubicCoeffs_expand]
  simp only [perm312_zero, perm312_one, perm312_two, cubicRoots_zero, cubicRoots_one,
    cubicRoots_two]
  linear_combination α * hω

/-- Evaluation of `V₁` at `(13)` (`321`). -/
theorem linearFormVal_cubic_321 {α ω : L} (hω : ω ^ 2 + ω + 1 = 0) :
    linearFormVal cubicCoeffs (cubicRoots α ω) (Equiv.swap 0 2) = (4 + 2 * ω) * α := by
  have h0 : Equiv.swap (0 : Fin 3) 2 0 = 2 := by decide
  have h1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
  have h2 : Equiv.swap (0 : Fin 3) 2 2 = 0 := by decide
  rw [linearFormVal_cubicCoeffs_expand, h0, h1, h2]
  simp only [cubicRoots_zero, cubicRoots_one, cubicRoots_two]
  linear_combination α * hω

private theorem int_linear_combo_omega_eq_zero {ω : L} (hω : ω ^ 2 + ω + 1 = 0)
    {a b : ℤ} (hab : (a : L) + (b : L) * ω = 0) : a = 0 ∧ b = 0 := by
  have hnorm : ((a ^ 2 - a * b + b ^ 2 : ℤ) : L) = 0 := by
    have hmul : ((a : L) + (b : L) * ω) * (((a - b : ℤ) : L) - (b : L) * ω) = 0 := by
      rw [hab, zero_mul]
    push_cast at hmul ⊢
    linear_combination hmul + (b : L) ^ 2 * hω
  have hq : ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℚ) = 0 :=
    (algebraMap ℚ L).injective (by rw [map_intCast, map_zero, hnorm])
  have hq' : a ^ 2 - a * b + b ^ 2 = 0 := Int.cast_eq_zero.mp hq
  have h1 : 0 ≤ (2 * a - b) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ b ^ 2 := sq_nonneg _
  have h3 : (2 * a - b) ^ 2 + 3 * b ^ 2 = 0 := by linear_combination 4 * hq'
  have hb2 : b ^ 2 = 0 := by omega
  have hb0 : b = 0 := sq_eq_zero_iff.mp hb2
  have ha2 : a ^ 2 = 0 := by rw [hb0] at hq'; linear_combination hq'
  exact ⟨sq_eq_zero_iff.mp ha2, hb0⟩

private def cubicLinearPair (σ : Equiv.Perm (Fin 3)) : ℤ × ℤ :=
  if σ = 1 then (-4, -2)
  else if σ = Equiv.swap 1 2 then (-2, 2)
  else if σ = perm231 then (2, -2)
  else if σ = Equiv.swap 0 1 then (-2, -4)
  else if σ = perm312 then (2, 4)
  else (4, 2)

private theorem cubicLinearPair_injective : Function.Injective cubicLinearPair := by
  decide

private theorem linearFormVal_cubic_eq_pair {α ω : L} (hω : ω ^ 2 + ω + 1 = 0)
    (σ : Equiv.Perm (Fin 3)) :
    linearFormVal cubicCoeffs (cubicRoots α ω) σ =
      (((cubicLinearPair σ).1 : L) + ((cubicLinearPair σ).2 : L) * ω) * α := by
  rcases perm_fin3_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
  · have hp : cubicLinearPair 1 = (-4, -2) := by decide
    rw [linearFormVal_cubic_123 hω, hp]; push_cast; ring
  · have hp : cubicLinearPair (Equiv.swap 1 2) = (-2, 2) := by decide
    rw [linearFormVal_cubic_132 hω, hp]; push_cast; ring
  · have hp : cubicLinearPair perm231 = (2, -2) := by decide
    rw [linearFormVal_cubic_231 hω, hp]; push_cast; ring
  · have hp : cubicLinearPair (Equiv.swap 0 1) = (-2, -4) := by decide
    rw [linearFormVal_cubic_213 hω, hp]; push_cast; ring
  · have hp : cubicLinearPair perm312 = (2, 4) := by decide
    rw [linearFormVal_cubic_312 hω, hp]; push_cast; ring
  · have hp : cubicLinearPair (Equiv.swap 0 2) = (4, 2) := by decide
    rw [linearFormVal_cubic_321 hω, hp]; push_cast; ring

/-- All six permuted linear forms `V_σ = linearFormVal cubicCoeffs (cubicRoots α ω) σ` are
pairwise distinct whenever `α ^ 3 = 2` and `ω ^ 2 + ω + 1 = 0`. -/
theorem linearFormVal_cubicCoeffs_injective {α ω : L} (hα : α ^ 3 = 2)
    (hω : ω ^ 2 + ω + 1 = 0) :
    Function.Injective (linearFormVal cubicCoeffs (cubicRoots α ω)) := by
  intro σ τ hst
  rw [linearFormVal_cubic_eq_pair hω σ, linearFormVal_cubic_eq_pair hω τ] at hst
  have hcoef := mul_right_cancel₀ (alpha_ne_zero hα) hst
  have hzero : (((cubicLinearPair σ).1 - (cubicLinearPair τ).1 : ℤ) : L) +
      (((cubicLinearPair σ).2 - (cubicLinearPair τ).2 : ℤ) : L) * ω = 0 := by
    push_cast
    linear_combination hcoef
  obtain ⟨h1, h2⟩ := int_linear_combo_omega_eq_zero hω hzero
  exact cubicLinearPair_injective (Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2))

/-- The base linear form `V₁ = α + 3 * ω * α + 5 * ω ^ 2 * α` generates `L` over `ℚ`. -/
theorem adjoin_cubicBaseLinearForm_eq_top [IsSplittingField ℚ L cubicPoly] {α ω : L}
    (hα : α ^ 3 = 2) (hω : ω ^ 2 + ω + 1 = 0) :
    IntermediateField.adjoin ℚ {baseLinearForm cubicCoeffs (cubicRoots α ω)} = ⊤ :=
  adjoin_baseLinearForm_eq_top_of_isSplittingField cubicCoeffs cubicPoly cubicPoly_ne_zero
    (cubicRoots α ω) (cubicPoly_map_eq_prod hα hω)
    (linearFormVal_cubicCoeffs_injective hα hω)

end LinearFormV1

end Papers.arxiv_2607_20147
