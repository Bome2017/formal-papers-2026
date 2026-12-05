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

public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2607_20147.PermutationsAndSubstitutions
public import Papers.arxiv_2607_20147.PrimitiveElementAndTheta
public import Papers.arxiv_2607_20147.PropositionII
public import Papers.arxiv_2607_20147.SubstitutionsAndAutomorphisms

import Mathlib.Algebra.Polynomial.Splits
import Mathlib.FieldTheory.Separable
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.GaloisGroups.Quartic.Examples
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Quartic Example (`x^4 - 2`): Dihedral Galois Table and Non-Automorphism Cosets

Formalizes Section 11 end (`L1352–1487`) of `arXiv:2607.20147v1` under standard Lean axioms:
splitting field `L = ℚ(α, i)` of `X ^ 4 - 2`, 8-element `D_4` Galois table,
`DihedralGroup 4 ≃* Gal(L/ℚ)`, non-automorphisms `ζ = 2314` and `η = 3214` with their right
cosets (`8 + 8 + 8 = 24`), and a `quarticPoly.SplittingField` witness.
-/

public section
namespace Papers.arxiv_2607_20147

open Polynomial
open scoped IntermediateField Pointwise

section QuarticSetup
/-- The quartic polynomial `X ^ 4 - 2 : ℚ[X]`. -/
noncomputable def quarticPoly : ℚ[X] := X ^ 4 - 2
/-- `quarticPoly` def. -/ theorem quarticPoly_def : quarticPoly = X ^ 4 - 2 := by rfl
/-- Monic. -/ theorem quarticPoly_monic : quarticPoly.Monic := by rw [quarticPoly_def]; monicity!
/-- Nonzero. -/ theorem quarticPoly_ne_zero : quarticPoly ≠ 0 := quarticPoly_monic.ne_zero
/-- Degree `4`. -/
theorem quarticPoly_natDegree : quarticPoly.natDegree = 4 := by
  rw [quarticPoly_def]; compute_degree!
/-- Leading coefficient `1`. -/
theorem quarticPoly_leadingCoeff : quarticPoly.leadingCoeff = 1 := quarticPoly_monic.leadingCoeff
/-- Irreducible over `ℚ`. -/
theorem quarticPoly_irreducible : Irreducible quarticPoly := by
  simpa [quarticPoly_def] using TauCeti.irreducible_X_pow_four_sub_two
/-- Separable over `ℚ`. -/
theorem quarticPoly_separable : quarticPoly.Separable := quarticPoly_irreducible.separable

/-- Ordered quadruple of roots `(α, -α, i α, -i α)` of `X ^ 4 - 2`. -/
def quarticRoots {L : Type*} [CommRing L] (α i : L) : Fin 4 → L := ![α, -α, i * α, -i * α]
section Roots
variable {L : Type*} [CommRing L] (α i : L)
/-- `quarticRoots` def. -/
theorem quarticRoots_def : quarticRoots α i = ![α, -α, i * α, -i * α] := by rfl
/-- Root `0` is `α`. -/ @[simp] theorem quarticRoots_zero : quarticRoots α i 0 = α := by rfl
/-- Root `1` is `-α`. -/ @[simp] theorem quarticRoots_one : quarticRoots α i 1 = -α := by rfl
/-- Root `2` is `i * α`. -/ @[simp] theorem quarticRoots_two : quarticRoots α i 2 = i * α := by rfl
/-- Root `3` is `-(i * α)`. -/
@[simp] theorem quarticRoots_three : quarticRoots α i 3 = -(i * α) := by
  rw [quarticRoots_def]; simp [neg_mul]
end Roots

/-- Any square root `i` of `-1` in a field `L` is nonzero. -/
theorem i_ne_zero_quartic {L : Type*} [Field L] {i : L} (hi : i ^ 2 + 1 = 0) : i ≠ 0 := fun h ↦ by
  rw [h, zero_pow two_ne_zero, zero_add] at hi; exact one_ne_zero hi

section FieldAlgebra
variable {L : Type*} [Field L] [Algebra ℚ L]
private theorem two_ne_zero_in_L : (2 : L) ≠ 0 := fun h ↦
  (algebraMap ℚ L).injective.ne (by decide : (2 : ℚ) ≠ 0) (by rw [map_ofNat, map_zero, h])
/-- Any fourth root `α` of `2` in a `ℚ`-algebra field `L` is nonzero. -/
theorem alpha_ne_zero_quartic {α : L} (hα : α ^ 4 = 2) : α ≠ 0 := fun h ↦ by
  rw [h, zero_pow (by decide)] at hα; exact two_ne_zero_in_L (L := L) hα.symm

/-- Two roots `x_a` and `x_b` sum to `0` iff they lie in the same `{0, 1}`/`{2, 3}` block and
`a ≠ b`. -/
theorem quarticRoots_add_eq_zero_iff {α i : L} (hα : α ^ 4 = 2) (hi : i ^ 2 + 1 = 0)
    {a b : Fin 4} :
    quarticRoots α i a + quarticRoots α i b = 0 ↔ (a < 2 ↔ b < 2) ∧ a ≠ b := by
  have h2α : (2 : L) * α ^ 2 ≠ 0 :=
    mul_ne_zero (two_ne_zero_in_L (L := L)) (pow_ne_zero 2 (alpha_ne_zero_quartic hα))
  refine ⟨fun hab ↦ ?_, fun ⟨hbl, hne⟩ ↦ ?_⟩
  · have hsq : ∀ k : Fin 4, (k < 2 ∧ quarticRoots α i k ^ 2 = α ^ 2) ∨
        (¬ k < 2 ∧ quarticRoots α i k ^ 2 = -(α ^ 2)) := fun k ↦ by
      fin_cases k <;> dsimp
      · exact Or.inl ⟨by decide, by rw [quarticRoots_zero]⟩
      · exact Or.inl ⟨by decide, by rw [quarticRoots_one, neg_sq]⟩
      · exact Or.inr ⟨by decide, by rw [quarticRoots_two]; linear_combination α ^ 2 * hi⟩
      · exact Or.inr ⟨by decide, by rw [quarticRoots_three]; linear_combination α ^ 2 * hi⟩
    have heq : quarticRoots α i a ^ 2 = quarticRoots α i b ^ 2 := by
      rw [eq_neg_of_add_eq_zero_left hab, neg_sq]
    rcases hsq a with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;> rcases hsq b with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
    · exact ⟨iff_of_true ha1 hb1, fun h ↦ h2α (by
        subst h; linear_combination quarticRoots α i a * hab - 2 * ha2)⟩
    · rw [ha2, hb2] at heq; exact absurd (by linear_combination heq) h2α
    · rw [ha2, hb2] at heq; exact absurd (by linear_combination -heq) h2α
    · exact ⟨iff_of_false ha1 hb1, fun h ↦ h2α (by
        subst h; linear_combination -quarticRoots α i a * hab + 2 * ha2)⟩
  · fin_cases a <;> fin_cases b <;>
      first | exact absurd rfl hne | exact absurd hbl (by decide) | simp

/-- The four roots `quarticRoots α i` are pairwise distinct. -/
theorem quarticRoots_injective {α i : L} (hα : α ^ 4 = 2) (hi : i ^ 2 + 1 = 0) :
    Function.Injective (quarticRoots α i) := fun a b hab ↦ by
  let s : Fin 4 → Fin 4 := ![1, 0, 3, 2]
  have hs : ∀ k : Fin 4, -quarticRoots α i k = quarticRoots α i (s k) := fun k ↦ by
    fin_cases k <;> simp [s]
  exact (by decide : ∀ u v : Fin 4, ((u < 2 ↔ s v < 2) ∧ u ≠ s v) → u = v) a b
    ((quarticRoots_add_eq_zero_iff hα hi).mp
      (by rw [← hs b, hab, add_neg_cancel] : quarticRoots α i a + quarticRoots α i (s b) = 0))

/-- Splitting factorization of `quarticPoly` over `L` in terms of `quarticRoots α i`. -/
theorem quarticPoly_map_eq_prod {α i : L} (hα : α ^ 4 = 2) (hi : i ^ 2 + 1 = 0) :
    quarticPoly.map (algebraMap ℚ L) =
      C (algebraMap ℚ L quarticPoly.leadingCoeff) * ∏ j : Fin 4, (X - C (quarticRoots α i j)) := by
  rw [quarticPoly_leadingCoeff, map_one, map_one, one_mul, quarticPoly_def, Fin.prod_univ_four,
    quarticRoots_zero, quarticRoots_one, quarticRoots_two, quarticRoots_three]
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat,
    map_neg, map_mul]
  have hc : C i ^ 2 + 1 = 0 := by rw [← map_pow, ← map_one C, ← map_add, hi, map_zero]
  have ha4 : C α ^ 4 = 2 := by rw [← map_pow, hα, map_ofNat]
  linear_combination ha4 + (X ^ 2 - C α ^ 2) * C α ^ 2 * hc

/-- Any splitting field `L` of `quarticPoly` contains `α` and `i` with `α ^ 4 = 2` and
`i ^ 2 + 1 = 0`. -/
theorem exists_quartic_root_and_i [IsSplittingField ℚ L quarticPoly] :
    ∃ α i : L, α ^ 4 = 2 ∧ i ^ 2 + 1 = 0 := by
  have hsplit := IsSplittingField.splits L quarticPoly
  have hdeg : (quarticPoly.map (algebraMap ℚ L)).natDegree = 4 := by
    rw [quarticPoly_monic.natDegree_map, quarticPoly_natDegree]
  obtain ⟨α, hα_root⟩ :=
    hsplit.exists_eval_eq_zero (degree_ne_of_natDegree_ne (by rw [hdeg]; decide))
  have hα : α ^ 4 = 2 := by
    simpa [quarticPoly_def, eval_sub, eval_pow, eval_X, eval_ofNat, sub_eq_zero] using hα_root
  let q : L[X] := X ^ 2 + C (α ^ 2)
  have hq_dvd : q ∣ quarticPoly.map (algebraMap ℚ L) := ⟨X ^ 2 - C (α ^ 2), by
    rw [quarticPoly_def, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_ofNat, show (2 : L[X]) = C (α ^ 4) by rw [hα]; exact (map_ofNat C 2).symm]
    simp only [q, map_pow]; ring⟩
  have hq_split := hsplit.of_dvd (fun h0 ↦ by rw [h0, natDegree_zero] at hdeg; omega) hq_dvd
  obtain ⟨β, hβ_root⟩ := hq_split.exists_eval_eq_zero (degree_ne_of_natDegree_ne
    (by rw [show q.natDegree = 2 by dsimp only [q]; compute_degree!]; decide))
  have hβ : β ^ 2 + α ^ 2 = 0 := by simpa [q, eval_add, eval_pow, eval_X, eval_C] using hβ_root
  exact ⟨α, β / α, hα, by
    rw [div_pow, div_add_one (pow_ne_zero 2 (alpha_ne_zero_quartic hα)), hβ, zero_div]⟩

/-- The four roots `quarticRoots α i` generate the splitting field `L` over `ℚ`. -/
theorem adjoin_quarticRoots_eq_top [IsSplittingField ℚ L quarticPoly] {α i : L}
    (hα : α ^ 4 = 2) (hi : i ^ 2 + 1 = 0) :
    IntermediateField.adjoin ℚ (Set.range (quarticRoots α i)) = ⊤ :=
  adjoin_range_eq_top_of_isSplittingField quarticPoly quarticPoly_ne_zero (quarticRoots α i)
    (quarticPoly_map_eq_prod hα hi)

/-- `L` is generated over `ℚ` by `α` and `i`. -/
theorem adjoin_alpha_i_eq_top [IsSplittingField ℚ L quarticPoly] {α i : L}
    (hα : α ^ 4 = 2) (hi : i ^ 2 + 1 = 0) :
    IntermediateField.adjoin ℚ ({α, i} : Set L) = ⊤ := by
  refine le_antisymm le_top ?_
  rw [← adjoin_quarticRoots_eq_top hα hi, IntermediateField.adjoin_le_iff]
  rintro _ ⟨j, rfl⟩
  have ha : α ∈ ℚ⟮α, i⟯ := IntermediateField.subset_adjoin ℚ ({α, i} : Set L) (by simp)
  have hi_m : i ∈ ℚ⟮α, i⟯ := IntermediateField.subset_adjoin ℚ ({α, i} : Set L) (by simp)
  fin_cases j <;> first | exact ha | exact neg_mem ha | exact mul_mem hi_m ha |
    exact quarticRoots_three α i ▸ neg_mem (mul_mem hi_m ha)

/-- Splitting field of `quarticPoly` is Galois over `ℚ`. -/
theorem isGalois_quartic [IsSplittingField ℚ L quarticPoly] : IsGalois ℚ L :=
  IsGalois.of_separable_splitting_field quarticPoly_separable
/-- Splitting field of `quarticPoly` is finite dimensional over `ℚ`. -/
theorem finiteDimensional_quartic [IsSplittingField ℚ L quarticPoly] : FiniteDimensional ℚ L :=
  IsSplittingField.finiteDimensional L quarticPoly
/-- Degree `[L : ℚ]` of any splitting field of `quarticPoly` is `8`. -/
theorem finrank_quartic_splittingField [IsSplittingField ℚ L quarticPoly] :
    Module.finrank ℚ L = 8 := by
  rw [(IsSplittingField.algEquiv L quarticPoly).toLinearEquiv.finrank_eq,
    ← Polynomial.Gal.card_of_separable quarticPoly_separable, quarticPoly_def]
  exact TauCeti.natCard_gal_X_pow_four_sub_two
/-- Cardinality of `Gal(L/ℚ)` is `8`. -/
theorem natCard_gal_quartic [IsSplittingField ℚ L quarticPoly] : Nat.card Gal(L/ℚ) = 8 := by
  have := finiteDimensional_quartic (L := L); have := isGalois_quartic (L := L)
  rw [IsGalois.card_aut_eq_finrank, finrank_quartic_splittingField]
end FieldAlgebra
end QuarticSetup

section PermFinFour
/-- The 4-cycle `σ` (`3421`, `0 ↦ 2 ↦ 1 ↦ 3 ↦ 0`). -/
def permSigma : Equiv.Perm (Fin 4) := Equiv.swap (0 : Fin 4) 2 * Equiv.swap 2 1 * Equiv.swap 1 3
/-- `permSigma` def. -/ theorem permSigma_def :
    permSigma = Equiv.swap (0 : Fin 4) 2 * Equiv.swap 2 1 * Equiv.swap 1 3 := by rfl
/-- The involution `σ^2` (`2143`, `(0 1)(2 3)`). -/
def permSigma2 : Equiv.Perm (Fin 4) := Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3
/-- `permSigma2` def. -/
theorem permSigma2_def : permSigma2 = Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 := by rfl
/-- The 4-cycle `σ^3` (`4312`, `0 ↦ 3 ↦ 1 ↦ 2 ↦ 0`). -/
def permSigma3 : Equiv.Perm (Fin 4) := Equiv.swap (0 : Fin 4) 3 * Equiv.swap 3 1 * Equiv.swap 1 2
/-- `permSigma3` def. -/ theorem permSigma3_def :
    permSigma3 = Equiv.swap (0 : Fin 4) 3 * Equiv.swap 3 1 * Equiv.swap 1 2 := by rfl
/-- The transposition `τ` (`1243`, `(2 3)`). -/
def permTau : Equiv.Perm (Fin 4) := Equiv.swap (2 : Fin 4) 3
/-- `permTau` def. -/ theorem permTau_def : permTau = Equiv.swap (2 : Fin 4) 3 := by rfl
/-- The product `τ * σ` (`4321`, `(0 3)(1 2)`). -/
def permTauSigma : Equiv.Perm (Fin 4) := Equiv.swap (0 : Fin 4) 3 * Equiv.swap 1 2
/-- `permTauSigma` def. -/
theorem permTauSigma_def : permTauSigma = Equiv.swap (0 : Fin 4) 3 * Equiv.swap 1 2 := by rfl
/-- The transposition `τ * σ^2` (`2134`, `(0 1)`). -/
def permTauSigma2 : Equiv.Perm (Fin 4) := Equiv.swap (0 : Fin 4) 1
/-- Unfolding. -/ theorem permTauSigma2_def : permTauSigma2 = Equiv.swap (0 : Fin 4) 1 := by rfl
/-- The product `τ * σ^3` (`3412`, `(0 2)(1 3)`). -/
def permTauSigma3 : Equiv.Perm (Fin 4) := Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3
/-- `permTauSigma3` def. -/
theorem permTauSigma3_def : permTauSigma3 = Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 := by rfl
/-- The non-automorphism substitution `ζ` (`2314`, `(0 1 2)`). -/
def permZeta : Equiv.Perm (Fin 4) := Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2
/-- `permZeta` def. -/
theorem permZeta_def : permZeta = Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2 := by rfl
/-- The non-automorphism substitution `η` (`3214`, `(0 2)`). -/
def permEta : Equiv.Perm (Fin 4) := Equiv.swap (0 : Fin 4) 2
/-- `permEta` def. -/ theorem permEta_def : permEta = Equiv.swap (0 : Fin 4) 2 := by rfl

/-- `permSigma 0 = 2`. -/ @[simp] theorem permSigma_zero : permSigma 0 = 2 := by decide
/-- `permSigma 1 = 3`. -/ @[simp] theorem permSigma_one : permSigma 1 = 3 := by decide
/-- `permSigma 2 = 1`. -/ @[simp] theorem permSigma_two : permSigma 2 = 1 := by decide
/-- `permSigma 3 = 0`. -/ @[simp] theorem permSigma_three : permSigma 3 = 0 := by decide
/-- `permSigma2 0 = 1`. -/ @[simp] theorem permSigma2_zero : permSigma2 0 = 1 := by decide
/-- `permSigma2 1 = 0`. -/ @[simp] theorem permSigma2_one : permSigma2 1 = 0 := by decide
/-- `permSigma2 2 = 3`. -/ @[simp] theorem permSigma2_two : permSigma2 2 = 3 := by decide
/-- `permSigma2 3 = 2`. -/ @[simp] theorem permSigma2_three : permSigma2 3 = 2 := by decide
/-- `permSigma3 0 = 3`. -/ @[simp] theorem permSigma3_zero : permSigma3 0 = 3 := by decide
/-- `permSigma3 1 = 2`. -/ @[simp] theorem permSigma3_one : permSigma3 1 = 2 := by decide
/-- `permSigma3 2 = 0`. -/ @[simp] theorem permSigma3_two : permSigma3 2 = 0 := by decide
/-- `permSigma3 3 = 1`. -/ @[simp] theorem permSigma3_three : permSigma3 3 = 1 := by decide
/-- `permTau 0 = 0`. -/ @[simp] theorem permTau_zero : permTau 0 = 0 := by decide
/-- `permTau 1 = 1`. -/ @[simp] theorem permTau_one : permTau 1 = 1 := by decide
/-- `permTau 2 = 3`. -/ @[simp] theorem permTau_two : permTau 2 = 3 := by decide
/-- `permTau 3 = 2`. -/ @[simp] theorem permTau_three : permTau 3 = 2 := by decide
/-- `permTauSigma 0 = 3`. -/ @[simp] theorem permTauSigma_zero : permTauSigma 0 = 3 := by decide
/-- `permTauSigma 1 = 2`. -/ @[simp] theorem permTauSigma_one : permTauSigma 1 = 2 := by decide
/-- `permTauSigma 2 = 1`. -/ @[simp] theorem permTauSigma_two : permTauSigma 2 = 1 := by decide
/-- `permTauSigma 3 = 0`. -/ @[simp] theorem permTauSigma_three : permTauSigma 3 = 0 := by decide
/-- `permTauSigma2 0 = 1`. -/ @[simp] theorem permTauSigma2_zero : permTauSigma2 0 = 1 := by decide
/-- `permTauSigma2 1 = 0`. -/ @[simp] theorem permTauSigma2_one : permTauSigma2 1 = 0 := by decide
/-- `permTauSigma2 2 = 2`. -/ @[simp] theorem permTauSigma2_two : permTauSigma2 2 = 2 := by decide
/-- `permTauSigma2 3`. -/ @[simp] theorem permTauSigma2_three : permTauSigma2 3 = 3 := by decide
/-- `permTauSigma3 0 = 2`. -/ @[simp] theorem permTauSigma3_zero : permTauSigma3 0 = 2 := by decide
/-- `permTauSigma3 1 = 3`. -/ @[simp] theorem permTauSigma3_one : permTauSigma3 1 = 3 := by decide
/-- `permTauSigma3 2 = 0`. -/ @[simp] theorem permTauSigma3_two : permTauSigma3 2 = 0 := by decide
/-- `permTauSigma3 3`. -/ @[simp] theorem permTauSigma3_three : permTauSigma3 3 = 1 := by decide
/-- `permZeta 0 = 1`. -/ @[simp] theorem permZeta_zero : permZeta 0 = 1 := by decide
/-- `permZeta 1 = 2`. -/ @[simp] theorem permZeta_one : permZeta 1 = 2 := by decide
/-- `permZeta 2 = 0`. -/ @[simp] theorem permZeta_two : permZeta 2 = 0 := by decide
/-- `permZeta 3 = 3`. -/ @[simp] theorem permZeta_three : permZeta 3 = 3 := by decide
/-- `permEta 0 = 2`. -/ @[simp] theorem permEta_zero : permEta 0 = 2 := by decide
/-- `permEta 1 = 1`. -/ @[simp] theorem permEta_one : permEta 1 = 1 := by decide
/-- `permEta 2 = 0`. -/ @[simp] theorem permEta_two : permEta 2 = 0 := by decide
/-- `permEta 3 = 3`. -/ @[simp] theorem permEta_three : permEta 3 = 3 := by decide

/-- `permSigma ^ 2 = permSigma2`. -/ theorem permSigma_sq : permSigma ^ 2 = permSigma2 := by decide
/-- `σ^3 = permSigma3`. -/ theorem permSigma_cube : permSigma ^ 3 = permSigma3 := by decide
/-- `permSigma ^ 4 = 1`. -/ theorem permSigma_pow_four : permSigma ^ 4 = 1 := by decide
/-- `orderOf permSigma = 4`. -/ theorem orderOf_permSigma : orderOf permSigma = 4 := by
  rw [orderOf_eq_iff (by decide)]
  exact ⟨permSigma_pow_four, fun m hm0 hm4 ↦ by interval_cases m <;> decide⟩
/-- `permTau * permTau = 1`. -/ theorem permTau_mul_self : permTau * permTau = 1 := by decide
/-- `τ * σ`. -/ theorem permTau_mul_permSigma : permTau * permSigma = permTauSigma := by decide
/-- `τ * σ^2`. -/ theorem permTau_mul_permSigma2 : permTau * permSigma2 = permTauSigma2 := by decide
/-- `τ * σ^3`. -/ theorem permTau_mul_permSigma3 : permTau * permSigma3 = permTauSigma3 := by decide
/-- `(τ σ)^2`. -/ theorem permTauSigma_mul_self : permTauSigma * permTauSigma = 1 := by decide

/-- The 8-element `Finset` of `D_4` permutations in `Equiv.Perm (Fin 4)`. -/
def quarticD4Finset : Finset (Equiv.Perm (Fin 4)) :=
  {1, permSigma, permSigma2, permSigma3, permTau, permTauSigma, permTauSigma2, permTauSigma3}
/-- `quarticD4Finset` def. -/ theorem quarticD4Finset_def : quarticD4Finset =
    ({1, permSigma, permSigma2, permSigma3, permTau, permTauSigma, permTauSigma2,
      permTauSigma3} : Finset (Equiv.Perm (Fin 4))) := by rfl
/-- `quarticD4Finset` has card `8`. -/ theorem card_quarticD4Finset : quarticD4Finset.card = 8 := by
  decide
/-- The dihedral subgroup `⟨permSigma, permTau⟩ ≤ Equiv.Perm (Fin 4)`. -/
def quarticD4Subgroup : Subgroup (Equiv.Perm (Fin 4)) := Subgroup.closure {permSigma, permTau}
/-- `quarticD4Subgroup` def. -/ theorem quarticD4Subgroup_def :
    quarticD4Subgroup = Subgroup.closure ({permSigma, permTau} : Set (Equiv.Perm (Fin 4))) := by rfl

/-- Membership in `quarticD4Subgroup` equals membership in `quarticD4Finset`. -/
@[simp] theorem mem_quarticD4Subgroup_iff (σ : Equiv.Perm (Fin 4)) :
    σ ∈ quarticD4Subgroup ↔ σ ∈ quarticD4Finset := by
  refine ⟨fun hσ ↦ ?_, fun hσ ↦ ?_⟩
  · rw [quarticD4Subgroup_def] at hσ
    refine Subgroup.closure_induction (fun x hx ↦ ?_) (by decide)
      (fun a b _ _ ha hb ↦ (by decide : ∀ p ∈ quarticD4Finset, ∀ q ∈ quarticD4Finset,
        p * q ∈ quarticD4Finset) a ha b hb)
      (fun a _ ha ↦ (by decide : ∀ p ∈ quarticD4Finset, p⁻¹ ∈ quarticD4Finset) a ha) hσ
    rcases hx with rfl | rfl <;> decide
  · have hs : permSigma ∈ quarticD4Subgroup := Subgroup.subset_closure (by simp)
    have ht : permTau ∈ quarticD4Subgroup := Subgroup.subset_closure (by simp)
    rw [quarticD4Finset_def] at hσ; simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
    rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact quarticD4Subgroup.one_mem | exact hs | exact ht
      | exact permSigma_sq ▸ pow_mem hs 2 | exact permSigma_cube ▸ pow_mem hs 3
      | exact permTau_mul_permSigma ▸ mul_mem ht hs
      | exact permTau_mul_permSigma2 ▸ permSigma_sq ▸ mul_mem ht (pow_mem hs 2)
      | exact permTau_mul_permSigma3 ▸ permSigma_cube ▸ mul_mem ht (pow_mem hs 3)

/-- Block-preservation characterization of `quarticD4Subgroup`. -/
theorem mem_quarticD4Subgroup_iff_block (σ : Equiv.Perm (Fin 4)) :
    σ ∈ quarticD4Subgroup ↔ (σ 0 < 2 ↔ σ 1 < 2) := by
  rw [mem_quarticD4Subgroup_iff]
  exact (by decide : ∀ p : Equiv.Perm (Fin 4), p ∈ quarticD4Finset ↔ (p 0 < 2 ↔ p 1 < 2)) σ

/-- Underlying set of `quarticD4Subgroup`. -/
theorem coe_quarticD4Subgroup : (quarticD4Subgroup : Set (Equiv.Perm (Fin 4))) =
    {1, permSigma, permSigma2, permSigma3, permTau, permTauSigma, permTauSigma2,
      permTauSigma3} := by ext σ; simp [quarticD4Finset_def]

/-- Cardinality of `quarticD4Subgroup` is `8`. -/
theorem natCard_quarticD4Subgroup : Nat.card quarticD4Subgroup = 8 := by
  rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq,
    show (quarticD4Subgroup : Set (Equiv.Perm (Fin 4))) = ↑quarticD4Finset by ext; simp,
    Set.ncard_coe_finset, card_quarticD4Finset]
end PermFinFour

section QuarticGaloisGroupAndTable
variable {L : Type*} [Field L] [Algebra ℚ L] [IsSplittingField ℚ L quarticPoly]
variable {α i : L} (hα : α ^ 4 = 2) (hi : i ^ 2 + 1 = 0)
include hα hi

private noncomputable abbrev qHom :=
  galPermHom quarticPoly quarticPoly_ne_zero (quarticRoots α i)
    (quarticRoots_injective hα hi) (quarticPoly_map_eq_prod hα hi)

private noncomputable abbrev qGrp :=
  galPermGroup quarticPoly quarticPoly_ne_zero (quarticRoots α i)
    (quarticRoots_injective hα hi) (quarticPoly_map_eq_prod hα hi)

/-- The Galois permutation group of `quarticPoly` on `quarticRoots α i` equals
`quarticD4Subgroup`. -/
theorem galPermGroup_quartic_eq :
    galPermGroup quarticPoly quarticPoly_ne_zero (quarticRoots α i)
        (quarticRoots_injective hα hi) (quarticPoly_map_eq_prod hα hi) =
      quarticD4Subgroup := by
  have _ := finiteDimensional_quartic (L := L)
  refine Subgroup.eq_of_le_of_card_ge (fun σ hσ ↦ ?_) ?_
  · obtain ⟨γ, rfl⟩ := mem_galPermGroup_iff.mp hσ
    rw [mem_quarticD4Subgroup_iff_block]
    refine ((quarticRoots_add_eq_zero_iff hα hi).mp ?_).1
    rw [x_galPermHom_apply (x := quarticRoots α i), x_galPermHom_apply (x := quarticRoots α i),
      ← map_add, quarticRoots_zero, quarticRoots_one, add_neg_cancel, map_zero]
  · rw [← Nat.card_congr (galPermEquiv quarticPoly quarticPoly_ne_zero (quarticRoots α i)
      (quarticRoots_injective hα hi) (quarticPoly_map_eq_prod hα hi)
      (adjoin_quarticRoots_eq_top hα hi)).toEquiv, natCard_gal_quartic, natCard_quarticD4Subgroup]

/-- `permSigma` belongs to `galPermGroup`. -/
theorem permSigma_mem_galPermGroup :
    permSigma ∈ galPermGroup quarticPoly quarticPoly_ne_zero (quarticRoots α i)
      (quarticRoots_injective hα hi) (quarticPoly_map_eq_prod hα hi) := by
  rw [galPermGroup_quartic_eq hα hi, mem_quarticD4Subgroup_iff]; decide
/-- `permTau` belongs to `galPermGroup`. -/
theorem permTau_mem_galPermGroup :
    permTau ∈ galPermGroup quarticPoly quarticPoly_ne_zero (quarticRoots α i)
      (quarticRoots_injective hα hi) (quarticPoly_map_eq_prod hα hi) := by
  rw [galPermGroup_quartic_eq hα hi, mem_quarticD4Subgroup_iff]; decide

/-- Order-4 Galois automorphism `σ : Gal(L/ℚ)` corresponding to `permSigma = 3421`. -/
noncomputable def quarticSigma : Gal(L/ℚ) :=
  galAutOfPerm (adjoin_quarticRoots_eq_top hα hi) (permSigma_mem_galPermGroup hα hi)
/-- Order-2 Galois automorphism `τ : Gal(L/ℚ)` corresponding to `permTau = 1243`. -/
noncomputable def quarticTau : Gal(L/ℚ) :=
  galAutOfPerm (adjoin_quarticRoots_eq_top hα hi) (permTau_mem_galPermGroup hα hi)

/-- `galPermHom` sends `quarticSigma` to `permSigma`. -/
@[simp] theorem galPermHom_quarticSigma :
    galPermHom quarticPoly quarticPoly_ne_zero (quarticRoots α i)
      (quarticRoots_injective hα hi) (quarticPoly_map_eq_prod hα hi)
      (quarticSigma hα hi) = permSigma :=
  galPermHom_galAutOfPerm (adjoin_quarticRoots_eq_top hα hi) (permSigma_mem_galPermGroup hα hi)
/-- `galPermHom` sends `quarticTau` to `permTau`. -/
@[simp] theorem galPermHom_quarticTau :
    galPermHom quarticPoly quarticPoly_ne_zero (quarticRoots α i)
      (quarticRoots_injective hα hi) (quarticPoly_map_eq_prod hα hi)
      (quarticTau hα hi) = permTau :=
  galPermHom_galAutOfPerm (adjoin_quarticRoots_eq_top hα hi) (permTau_mem_galPermGroup hα hi)

omit [IsSplittingField ℚ L quarticPoly] in
private theorem gal_root_apply (γ : Gal(L/ℚ)) {p : Equiv.Perm (Fin 4)}
    (hp : qHom hα hi γ = p) (j : Fin 4) : γ (quarticRoots α i j) = quarticRoots α i (p j) := by
  rw [← x_galPermHom_apply (f := quarticPoly) (hf := quarticPoly_ne_zero)
    (x := quarticRoots α i) (hx := quarticRoots_injective hα hi)
    (hsplit := quarticPoly_map_eq_prod hα hi) γ j, hp]

/-- `quarticSigma` sends `α` to `i * α` and fixes `i`. -/
theorem quarticSigma_alpha_i : quarticSigma hα hi α = i * α ∧ quarticSigma hα hi i = i := by
  have ha : quarticSigma hα hi α = i * α := by
    simpa using gal_root_apply hα hi _ (galPermHom_quarticSigma hα hi) 0
  have h2 : quarticSigma hα hi (i * α) = -α := by
    simpa using gal_root_apply hα hi _ (galPermHom_quarticSigma hα hi) 2
  refine ⟨ha, mul_right_cancel₀ (mul_ne_zero (i_ne_zero_quartic hi)
    (alpha_ne_zero_quartic hα)) ?_⟩
  calc quarticSigma hα hi i * (i * α) = quarticSigma hα hi (i * α) := by rw [map_mul, ha]
    _ = i * (i * α) := by rw [h2]; linear_combination -α * hi

/-- `quarticTau` fixes `α` and sends `i` to `-i`. -/
theorem quarticTau_alpha_i : quarticTau hα hi α = α ∧ quarticTau hα hi i = -i := by
  have ha : quarticTau hα hi α = α := by
    simpa using gal_root_apply hα hi _ (galPermHom_quarticTau hα hi) 0
  have h2 : quarticTau hα hi (i * α) = -(i * α) := by
    simpa using gal_root_apply hα hi _ (galPermHom_quarticTau hα hi) 2
  refine ⟨ha, mul_right_cancel₀ (alpha_ne_zero_quartic hα) ?_⟩
  calc quarticTau hα hi i * α = quarticTau hα hi (i * α) := by rw [map_mul, ha]
    _ = -i * α := by rw [h2, neg_mul]

omit [IsSplittingField ℚ L quarticPoly] in
private theorem gal_row_pack (γ : Gal(L/ℚ)) {p : Equiv.Perm (Fin 4)} (hp : qHom hα hi γ = p)
    {a b : L} {v w : Fin 4 → L} (hb : γ i = b) (ha : quarticRoots α i (p 0) = a := by simp)
    (hv : ![quarticRoots α i (p 0), quarticRoots α i (p 1),
      quarticRoots α i (p 2), quarticRoots α i (p 3)] = v := by simp)
    (hw : ![quarticRoots α i (p 0), quarticRoots α i (p 1),
      quarticRoots α i (p 2), quarticRoots α i (p 3)] = w := by simp) :
    qHom hα hi γ = p ∧ γ α = a ∧ γ i = b ∧
      ![γ (quarticRoots α i 0), γ (quarticRoots α i 1),
        γ (quarticRoots α i 2), γ (quarticRoots α i 3)] = v ∧
      ![γ (quarticRoots α i 0), γ (quarticRoots α i 1),
        γ (quarticRoots α i 2), γ (quarticRoots α i 3)] = w := by
  have hx := gal_root_apply hα hi γ hp
  have hr : ![γ (quarticRoots α i 0), γ (quarticRoots α i 1),
      γ (quarticRoots α i 2), γ (quarticRoots α i 3)] =
      ![quarticRoots α i (p 0), quarticRoots α i (p 1),
        quarticRoots α i (p 2), quarticRoots α i (p 3)] := by rw [hx 0, hx 1, hx 2, hx 3]
  exact ⟨hp, ((congrArg γ (quarticRoots_zero α i).symm).trans (hx 0)).trans ha,
    hb, hr.trans hv, hr.trans hw⟩

/-- Full 8-row multiplication and root-action table of `Gal(L/ℚ)` (`1, σ, σ², σ³, τ, τσ, τσ²,
τσ³` matching `{1234, 3421, 2143, 4312, 1243, 4321, 2134, 3412}` and their exact actions on
`α, i` and `x₁..x₄`). -/
theorem quarticGal_table :
    let x := quarticRoots α i
    let φ := galPermHom quarticPoly quarticPoly_ne_zero x
      (quarticRoots_injective hα hi) (quarticPoly_map_eq_prod hα hi)
    let row (γ : Gal(L/ℚ)) := ![γ (x 0), γ (x 1), γ (x 2), γ (x 3)]
    let σ := quarticSigma hα hi; let τ := quarticTau hα hi
    (φ 1 = 1 ∧ (1 : Gal(L/ℚ)) α = α ∧ (1 : Gal(L/ℚ)) i = i ∧
        row 1 = ![α, -α, i * α, -(i * α)]) ∧
      (φ σ = permSigma ∧ σ α = i * α ∧ σ i = i ∧
        row σ = ![x 2, x 3, x 1, x 0] ∧ row σ = ![i * α, -(i * α), -α, α]) ∧
      (φ (σ ^ 2) = permSigma2 ∧ (σ ^ 2) α = -α ∧ (σ ^ 2) i = i ∧
        row (σ ^ 2) = ![x 1, x 0, x 3, x 2] ∧ row (σ ^ 2) = ![-α, α, -(i * α), i * α]) ∧
      (φ (σ ^ 3) = permSigma3 ∧ (σ ^ 3) α = -(i * α) ∧ (σ ^ 3) i = i ∧
        row (σ ^ 3) = ![x 3, x 2, x 0, x 1] ∧ row (σ ^ 3) = ![-(i * α), i * α, α, -α]) ∧
      (φ τ = permTau ∧ τ α = α ∧ τ i = -i ∧
        row τ = ![x 0, x 1, x 3, x 2] ∧ row τ = ![α, -α, -(i * α), i * α]) ∧
      (φ (τ * σ) = permTauSigma ∧ (τ * σ) α = -(i * α) ∧ (τ * σ) i = -i ∧
        row (τ * σ) = ![x 3, x 2, x 1, x 0] ∧ row (τ * σ) = ![-(i * α), i * α, -α, α]) ∧
      (φ (τ * σ ^ 2) = permTauSigma2 ∧ (τ * σ ^ 2) α = -α ∧ (τ * σ ^ 2) i = -i ∧
        row (τ * σ ^ 2) = ![x 1, x 0, x 2, x 3] ∧ row (τ * σ ^ 2) = ![-α, α, i * α, -(i * α)]) ∧
      (φ (τ * σ ^ 3) = permTauSigma3 ∧ (τ * σ ^ 3) α = i * α ∧ (τ * σ ^ 3) i = -i ∧
        row (τ * σ ^ 3) = ![x 2, x 3, x 0, x 1] ∧ row (τ * σ ^ 3) = ![i * α, -(i * α), α, -α]) := by
  have hs := (quarticSigma_alpha_i hα hi).2; have ht := (quarticTau_alpha_i hα hi).2
  dsimp only
  refine ⟨⟨map_one _, rfl, rfl, by simp⟩,
    gal_row_pack hα hi _ (galPermHom_quarticSigma hα hi) hs,
    gal_row_pack hα hi _ (by simp [qHom, permSigma_sq]) (by simp only [sq, AlgEquiv.mul_apply, hs]),
    gal_row_pack hα hi _ (by simp [qHom, permSigma_cube])
      (by simp only [pow_succ, pow_zero, one_mul, AlgEquiv.mul_apply, hs]),
    gal_row_pack hα hi _ (galPermHom_quarticTau hα hi) ht,
    gal_row_pack hα hi _ (by simp [qHom, permTau_mul_permSigma])
      (by simp only [AlgEquiv.mul_apply, hs, ht]),
    gal_row_pack hα hi _ (by simp [qHom, permSigma_sq, permTau_mul_permSigma2])
      (by simp only [sq, AlgEquiv.mul_apply, hs, ht]),
    gal_row_pack hα hi _ (by simp [qHom, permSigma_cube, permTau_mul_permSigma3])
      (by simp only [pow_succ, pow_zero, one_mul, AlgEquiv.mul_apply, hs, ht])⟩

private theorem gal_inj_quartic : Function.Injective (qHom hα hi) :=
  galPermHom_injective quarticPoly quarticPoly_ne_zero (quarticRoots α i)
    (quarticRoots_injective hα hi) (quarticPoly_map_eq_prod hα hi)
    (adjoin_quarticRoots_eq_top hα hi)

/-- Every element of `Gal(L/ℚ)` is one of `{1, σ, σ^2, σ^3, τ, τσ, τσ^2, τσ^3}`. -/
theorem gal_quartic_eq_list (γ : Gal(L/ℚ)) :
    γ = 1 ∨ γ = quarticSigma hα hi ∨ γ = quarticSigma hα hi ^ 2 ∨
      γ = quarticSigma hα hi ^ 3 ∨ γ = quarticTau hα hi ∨
      γ = quarticTau hα hi * quarticSigma hα hi ∨
      γ = quarticTau hα hi * quarticSigma hα hi ^ 2 ∨
      γ = quarticTau hα hi * quarticSigma hα hi ^ 3 := by
  have inj := gal_inj_quartic hα hi
  have hmem : qHom hα hi γ ∈ quarticD4Finset := by
    rw [← mem_quarticD4Subgroup_iff, ← galPermGroup_quartic_eq hα hi]
    exact mem_galPermGroup_iff.mpr ⟨γ, rfl⟩
  rcases quarticGal_table hα hi with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  rw [quarticD4Finset_def] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rw [← h1.1, ← h2.1, ← h3.1, ← h4.1, ← h5.1, ← h6.1, ← h7.1, ← h8.1] at hmem
  simpa only [inj.eq_iff] using hmem

/-- Explicit dihedral group isomorphism `DihedralGroup 4 ≃* Gal(L/ℚ)`. -/
noncomputable def quarticGalDihedralEquiv : DihedralGroup 4 ≃* Gal(L/ℚ) :=
  have hs : quarticTau hα hi * quarticTau hα hi = 1 :=
    gal_inj_quartic hα hi (by rw [map_mul, map_one, galPermHom_quarticTau, permTau_mul_self])
  have hpτσ := (quarticGal_table hα hi).2.2.2.2.2.1.1
  have ht : (quarticTau hα hi * quarticSigma hα hi) *
      (quarticTau hα hi * quarticSigma hα hi) = 1 :=
    gal_inj_quartic hα hi (by rw [map_mul, map_one, hpτσ, permTauSigma_mul_self])
  have hord : orderOf (quarticTau hα hi * (quarticTau hα hi * quarticSigma hα hi)) = 4 := by
    rw [show quarticTau hα hi * (quarticTau hα hi * quarticSigma hα hi) = quarticSigma hα hi by
      rw [← mul_assoc, hs, one_mul], ← orderOf_injective _ (gal_inj_quartic hα hi),
      galPermHom_quarticSigma, orderOf_permSigma]
  have hgen : Subgroup.closure
      ({quarticTau hα hi, quarticTau hα hi * quarticSigma hα hi} : Set Gal(L/ℚ)) = ⊤ := by
    let S := Subgroup.closure
      ({quarticTau hα hi, quarticTau hα hi * quarticSigma hα hi} : Set Gal(L/ℚ))
    have ht_m : quarticTau hα hi ∈ S := Subgroup.subset_closure (by simp)
    have hts_m : quarticTau hα hi * quarticSigma hα hi ∈ S := Subgroup.subset_closure (by simp)
    have hs_m : quarticSigma hα hi ∈ S := by simpa [← mul_assoc, hs] using mul_mem ht_m hts_m
    rw [eq_top_iff]; intro γ _
    rcases gal_quartic_eq_list hα hi γ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact S.one_mem | exact hs_m | exact pow_mem hs_m _
      | exact ht_m | exact hts_m | exact mul_mem ht_m (pow_mem hs_m _)
  TauCeti.dihedralGroupMulEquiv hs ht
    (fun h ↦ (by decide : permTau ≠ 1) (by rw [← galPermHom_quarticTau hα hi, h, map_one]))
    (fun h ↦ (by decide : permTauSigma ≠ 1) (by rw [← hpτσ, h, map_one])) hord hgen

/-- Explicit images of the 8 elements of `DihedralGroup 4` under `quarticGalDihedralEquiv`. -/
theorem quarticGalDihedralEquiv_table :
    quarticGalDihedralEquiv hα hi (.r 0) = 1 ∧
      quarticGalDihedralEquiv hα hi (.r 1) = quarticSigma hα hi ∧
      quarticGalDihedralEquiv hα hi (.r 2) = quarticSigma hα hi ^ 2 ∧
      quarticGalDihedralEquiv hα hi (.r 3) = quarticSigma hα hi ^ 3 ∧
      quarticGalDihedralEquiv hα hi (.sr 0) = quarticTau hα hi ∧
      quarticGalDihedralEquiv hα hi (.sr 1) = quarticTau hα hi * quarticSigma hα hi ∧
      quarticGalDihedralEquiv hα hi (.sr 2) = quarticTau hα hi * quarticSigma hα hi ^ 2 ∧
      quarticGalDihedralEquiv hα hi (.sr 3) = quarticTau hα hi * quarticSigma hα hi ^ 3 := by
  have hs : quarticTau hα hi * quarticTau hα hi = 1 :=
    gal_inj_quartic hα hi (by rw [map_mul, map_one, galPermHom_quarticTau, permTau_mul_self])
  have hst : quarticTau hα hi * (quarticTau hα hi * quarticSigma hα hi) = quarticSigma hα hi := by
    rw [← mul_assoc, hs, one_mul]
  simp only [quarticGalDihedralEquiv, TauCeti.dihedralGroupMulEquiv_apply, TauCeti.dihedralHom_r,
    TauCeti.dihedralHom_sr, hst,
    show (ZMod.cast (0 : ZMod 4) : ℤ) = (0 : ℕ) by decide,
    show (ZMod.cast (1 : ZMod 4) : ℤ) = (1 : ℕ) by decide,
    show (ZMod.cast (2 : ZMod 4) : ℤ) = (2 : ℕ) by decide,
    show (ZMod.cast (3 : ZMod 4) : ℤ) = (3 : ℕ) by decide]
  simp
end QuarticGaloisGroupAndTable

section NonAutomorphismCosets
/-- Sum of the first two roots `x_1 + x_2 = α + (-α) = 0`. -/
theorem quarticRoots_zero_add_one {L : Type*} [CommRing L] (α i : L) :
    quarticRoots α i 0 + quarticRoots α i 1 = 0 := by
  rw [quarticRoots_zero, quarticRoots_one, add_neg_cancel]
/-- Sum of the second and third roots `x_2 + x_3 = -α + i α ≠ 0`. -/
theorem quarticRoots_one_add_two_ne_zero {L : Type*} [Field L] [Algebra ℚ L] {α i : L}
    (hα : α ^ 4 = 2) (hi : i ^ 2 + 1 = 0) :
    quarticRoots α i 1 + quarticRoots α i 2 ≠ 0 := fun h ↦
  absurd ((quarticRoots_add_eq_zero_iff hα hi).mp h).1 (by decide)
/-- The relation `(x_2 + x_3)^4 + 8 = 0` holds at `quarticRoots α i`. -/
theorem quarticRoots_one_add_two_pow_four_add_eight {L : Type*} [Field L] {α i : L}
    (hα : α ^ 4 = 2) (hi : i ^ 2 + 1 = 0) :
    (quarticRoots α i 1 + quarticRoots α i 2) ^ 4 + 8 = 0 := by
  rw [quarticRoots_one, quarticRoots_two]
  linear_combination (i ^ 2 - 4 * i + 5) * α ^ 4 * hi - 4 * hα

variable {L : Type*} [Field L] [Algebra ℚ L] [IsSplittingField ℚ L quarticPoly]
variable {α i : L} (hα : α ^ 4 = 2) (hi : i ^ 2 + 1 = 0)
include hα hi

omit [IsSplittingField ℚ L quarticPoly] in
private theorem nonAut_of_not_preserves {p : Equiv.Perm (Fin 4)}
    (h : ¬ PreservesPolyRelations ℚ (quarticRoots α i) p) :
    ¬ PreservesPolyRelations ℚ (quarticRoots α i) p ∧
      ¬ IsAutomorphismSubst ℚ (quarticRoots α i) p ∧ p ∉ qGrp hα hi :=
  let hna : ¬ IsAutomorphismSubst ℚ (quarticRoots α i) p :=
    fun ha ↦ h (preservesPolyRelations_of_isAutomorphismSubst ha)
  ⟨h, hna, fun hm ↦ hna ((isAutomorphismSubst_iff_mem_galPermGroup quarticPoly quarticPoly_ne_zero
    (quarticRoots α i) (quarticRoots_injective hα hi) (quarticPoly_map_eq_prod hα hi) p).mpr hm)⟩

/-- Every substitution `p` in the right coset `galPermGroup * ζ` violates `x_1 + x_2 = 0`, fails
`PreservesPolyRelations` and `IsAutomorphismSubst`, and lies outside `galPermGroup`. -/
theorem rightCoset_permZeta_nonAutomorphism {p : Equiv.Perm (Fin 4)}
    (hp : p ∈ MulOpposite.op permZeta •
      (galPermGroup quarticPoly quarticPoly_ne_zero (quarticRoots α i)
        (quarticRoots_injective hα hi) (quarticPoly_map_eq_prod hα hi) :
          Set (Equiv.Perm (Fin 4)))) :
    quarticRoots α i (p 0) + quarticRoots α i (p 1) ≠ 0 ∧
      ¬ PreservesPolyRelations ℚ (quarticRoots α i) p ∧
      ¬ IsAutomorphismSubst ℚ (quarticRoots α i) p ∧
      p ∉ galPermGroup quarticPoly quarticPoly_ne_zero (quarticRoots α i)
        (quarticRoots_injective hα hi) (quarticPoly_map_eq_prod hα hi) := by
  have hsum : quarticRoots α i (p 0) + quarticRoots α i (p 1) ≠ 0 := by
    rw [mem_rightCoset_iff, SetLike.mem_coe, galPermGroup_quartic_eq hα hi,
      mem_quarticD4Subgroup_iff] at hp
    obtain ⟨g, hg, rfl⟩ : ∃ g ∈ quarticD4Finset, p = g * permZeta := ⟨p * permZeta⁻¹, hp, by simp⟩
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, permZeta_zero, permZeta_one]
    exact fun h0 ↦ (by decide : ∀ q ∈ quarticD4Finset, ¬ (q 1 < 2 ↔ q 2 < 2)) g hg
      ((quarticRoots_add_eq_zero_iff hα hi).mp h0).1
  refine ⟨hsum, nonAut_of_not_preserves hα hi fun hpres ↦ ?_⟩
  rw [preservesPolyRelations_iff] at hpres
  have hp0 := hpres (MvPolynomial.X 0 + MvPolynomial.X 1) (by
    rw [map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_X, quarticRoots_zero_add_one])
  simp only [map_add, MvPolynomial.aeval_X, Function.comp_apply] at hp0; exact hsum hp0

/-- `permZeta = 2314` violates `x_1 + x_2 = 0`, `PreservesPolyRelations`,
`IsAutomorphismSubst`, and membership in `galPermGroup`. -/
theorem permZeta_nonAutomorphism :
    quarticRoots α i (permZeta 0) + quarticRoots α i (permZeta 1) ≠ 0 ∧
      ¬ PreservesPolyRelations ℚ (quarticRoots α i) permZeta ∧
      ¬ IsAutomorphismSubst ℚ (quarticRoots α i) permZeta ∧
      permZeta ∉ galPermGroup quarticPoly quarticPoly_ne_zero (quarticRoots α i)
        (quarticRoots_injective hα hi) (quarticPoly_map_eq_prod hα hi) :=
  rightCoset_permZeta_nonAutomorphism hα hi (by
    rw [mem_rightCoset_iff, mul_inv_cancel, SetLike.mem_coe]; exact Subgroup.one_mem _)

/-- Every substitution `p` in the right coset `galPermGroup * η` maps `x_2 + x_3 ≠ 0` to `0`,
fails `PreservesPolyRelations` and `IsAutomorphismSubst`, and lies outside `galPermGroup`. -/
theorem rightCoset_permEta_nonAutomorphism {p : Equiv.Perm (Fin 4)}
    (hp : p ∈ MulOpposite.op permEta •
      (galPermGroup quarticPoly quarticPoly_ne_zero (quarticRoots α i)
        (quarticRoots_injective hα hi) (quarticPoly_map_eq_prod hα hi) :
          Set (Equiv.Perm (Fin 4)))) :
    quarticRoots α i (p 1) + quarticRoots α i (p 2) = 0 ∧
      ¬ PreservesPolyRelations ℚ (quarticRoots α i) p ∧
      ¬ IsAutomorphismSubst ℚ (quarticRoots α i) p ∧
      p ∉ galPermGroup quarticPoly quarticPoly_ne_zero (quarticRoots α i)
        (quarticRoots_injective hα hi) (quarticPoly_map_eq_prod hα hi) := by
  have hsum : quarticRoots α i (p 1) + quarticRoots α i (p 2) = 0 := by
    rw [mem_rightCoset_iff, SetLike.mem_coe, galPermGroup_quartic_eq hα hi,
      mem_quarticD4Subgroup_iff_block] at hp
    obtain ⟨g, hg, rfl⟩ : ∃ g : Equiv.Perm (Fin 4), (g 0 < 2 ↔ g 1 < 2) ∧ p = g * permEta :=
      ⟨p * permEta⁻¹, hp, by simp⟩
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, permEta_one, permEta_two]
    exact (quarticRoots_add_eq_zero_iff hα hi).mpr ⟨hg.symm, g.injective.ne (by decide)⟩
  refine ⟨hsum, nonAut_of_not_preserves hα hi fun hpres ↦ ?_⟩
  rw [preservesPolyRelations_iff] at hpres
  have hp0 := hpres ((MvPolynomial.X 1 + MvPolynomial.X 2) ^ 4 + MvPolynomial.C 8) (by
    simpa only [map_add, map_pow, MvPolynomial.aeval_X, map_ofNat] using
      quarticRoots_one_add_two_pow_four_add_eight hα hi)
  simp only [map_add, map_pow, MvPolynomial.aeval_X, map_ofNat, Function.comp_apply,
    hsum, zero_pow (by decide : 4 ≠ 0), zero_add] at hp0
  exact (algebraMap ℚ L).injective.ne (by decide : (8 : ℚ) ≠ 0) (by rw [map_ofNat, map_zero, hp0])

/-- `permEta = 3214` maps `x_2 + x_3 ≠ 0` to `0`, fails `PreservesPolyRelations` and
`IsAutomorphismSubst`, and lies outside `galPermGroup`. -/
theorem permEta_nonAutomorphism :
    quarticRoots α i (permEta 1) + quarticRoots α i (permEta 2) = 0 ∧
      ¬ PreservesPolyRelations ℚ (quarticRoots α i) permEta ∧
      ¬ IsAutomorphismSubst ℚ (quarticRoots α i) permEta ∧
      permEta ∉ galPermGroup quarticPoly quarticPoly_ne_zero (quarticRoots α i)
        (quarticRoots_injective hα hi) (quarticPoly_map_eq_prod hα hi) :=
  rightCoset_permEta_nonAutomorphism hα hi (by
    rw [mem_rightCoset_iff, mul_inv_cancel, SetLike.mem_coe]; exact Subgroup.one_mem _)

/-- `permEta` does not belong to the right coset `galPermGroup * permZeta`. -/
theorem permEta_notMem_rightCoset_permZeta :
    permEta ∉ MulOpposite.op permZeta •
      (galPermGroup quarticPoly quarticPoly_ne_zero (quarticRoots α i)
        (quarticRoots_injective hα hi) (quarticPoly_map_eq_prod hα hi) :
          Set (Equiv.Perm (Fin 4))) := by
  rw [mem_rightCoset_iff, SetLike.mem_coe, galPermGroup_quartic_eq hα hi,
    mem_quarticD4Subgroup_iff]; decide

/-- The right cosets `galPermGroup * ζ` and `galPermGroup * η` are disjoint and each has
cardinality `8`, partitioning `Equiv.Perm (Fin 4)` with `galPermGroup` (`8 + 8 + 8 = 24`). -/
theorem rightCosets_partition_perm_fin4 :
    let G := (galPermGroup quarticPoly quarticPoly_ne_zero (quarticRoots α i)
      (quarticRoots_injective hα hi) (quarticPoly_map_eq_prod hα hi) : Set (Equiv.Perm (Fin 4)))
    let CZ := MulOpposite.op permZeta • G; let CE := MulOpposite.op permEta • G
    Disjoint CZ CE ∧ Nat.card CZ = 8 ∧ Nat.card CE = 8 ∧ G ∪ CZ ∪ CE = Set.univ ∧
      Nat.card (Equiv.Perm (Fin 4)) = Nat.card G + Nat.card CZ + Nat.card CE := by
  let H := qGrp hα hi; let G : Set (Equiv.Perm (Fin 4)) := H
  let CZ : Set (Equiv.Perm (Fin 4)) := MulOpposite.op permZeta • G
  let CE : Set (Equiv.Perm (Fin 4)) := MulOpposite.op permEta • G
  have hH8 : Nat.card H = 8 := by
    rw [show H = quarticD4Subgroup from galPermGroup_quartic_eq hα hi, natCard_quarticD4Subgroup]
  have hCZ8 : Nat.card CZ = 8 :=
    (Nat.card_congr (Subgroup.rightCosetEquivSubgroup permZeta (s := H))).trans hH8
  have hCE8 : Nat.card CE = 8 :=
    (Nat.card_congr (Subgroup.rightCosetEquivSubgroup permEta (s := H))).trans hH8
  refine ⟨Set.disjoint_left.mpr fun p hpZ hpE ↦ ?_, hCZ8, hCE8, ?_, ?_⟩
  · rw [mem_rightCoset_iff, SetLike.mem_coe, galPermGroup_quartic_eq hα hi,
      mem_quarticD4Subgroup_iff] at hpZ hpE
    exact (by decide : ∀ q : Equiv.Perm (Fin 4),
      q * permZeta⁻¹ ∈ quarticD4Finset → q * permEta⁻¹ ∈ quarticD4Finset → False) p hpZ hpE
  · ext p; simp only [Set.mem_union, mem_rightCoset_iff, SetLike.mem_coe, Set.mem_univ,
      iff_true, galPermGroup_quartic_eq hα hi, mem_quarticD4Subgroup_iff]
    exact (by decide : ∀ q : Equiv.Perm (Fin 4), (q ∈ quarticD4Finset ∨
      q * permZeta⁻¹ ∈ quarticD4Finset) ∨ q * permEta⁻¹ ∈ quarticD4Finset) p
  · rw [show Nat.card G = 8 from hH8, hCZ8, hCE8,
      Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
end NonAutomorphismCosets

section ConcreteWitness
/-- Non-vacuous splitting-field witness on `quarticPoly.SplittingField`, exhibiting `α, i`,
degree `8`, dihedral isomorphism `DihedralGroup 4 ≃* Gal(L/ℚ)`, and non-automorphisms `permZeta`
and `permEta`. -/
theorem exists_quartic_splittingField_witness :
    let L := quarticPoly.SplittingField
    ∃ α i : L,
      α ^ 4 = 2 ∧ i ^ 2 + 1 = 0 ∧
      Module.finrank ℚ L = 8 ∧ Nat.card Gal(L/ℚ) = 8 ∧
      Nonempty (DihedralGroup 4 ≃* Gal(L/ℚ)) ∧
      ¬ PreservesPolyRelations ℚ (quarticRoots α i) permZeta ∧
      ¬ IsAutomorphismSubst ℚ (quarticRoots α i) permZeta ∧
      ¬ PreservesPolyRelations ℚ (quarticRoots α i) permEta ∧
      ¬ IsAutomorphismSubst ℚ (quarticRoots α i) permEta := by
  obtain ⟨α, i, hα, hi⟩ := exists_quartic_root_and_i (L := quarticPoly.SplittingField)
  have hz := permZeta_nonAutomorphism hα hi; have he := permEta_nonAutomorphism hα hi
  exact ⟨α, i, hα, hi, finrank_quartic_splittingField, natCard_gal_quartic,
    ⟨quarticGalDihedralEquiv hα hi⟩, hz.2.1, hz.2.2.1, he.2.1, he.2.2.1⟩
end ConcreteWitness

end Papers.arxiv_2607_20147
