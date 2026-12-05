/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reginald Koo, Zhenheng Li, "Enumeration of
   Upper Triangular Symplectic Renner Monoids", arXiv:2610.05396,
   https://arxiv.org/abs/2610.05396. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Data.Fintype.Perm
public import Papers.arxiv_2610_05396.Admissible
public import Papers.arxiv_2610_05396.RookMonoid

import Mathlib.Algebra.Group.Units.Opposite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FinCases

/-!
# Symplectic Renner Monoids and Symplectic Weyl Groups

Formalization of Section 2.1 (lines 228–474) of Reginald Koo and Zhenheng Li,
*Enumeration of Upper Triangular Symplectic Renner Monoids* (`arXiv:2610.05396`,
`Enumeration_of_Upper_Triangular_Symplectic_Monoids_-_Final.tex`).

## Main declarations

All declarations reside in `namespace Papers.arxiv_2610_05396`:

- **Symplectic transformations and Renner monoids**:
  `RookMonoid.IsSymplectic`, `RookMonoid.isSymplectic_def`, `RookMonoid.isSymplectic_iff`,
  `RookMonoid.instDecidablePredIsSymplectic`, `RookMonoid.isSymplectic_one`,
  `RookMonoid.isSymplectic_revElt`, `RookMonoid.isSymplectic_iff_of_isFull`, `exampleH`,
  `not_isSymplectic_exampleH`, `RookMonoid.isSymplectic_iff_of_isProper`,
  `RookMonoid.card_dom_le_of_isProper_of_isSymplectic`,
  `RookMonoid.dom_card_notMem_Icc_of_isProper_of_isSymplectic`,
  `RookMonoid.not_exists_isProper_isSymplectic_of_between`,
  `RookMonoid.IsSymplectic.partialInv`, `RookMonoid.IsSymplectic.mul`,
  `symplecticRennerMonoid`, `mem_symplecticRennerMonoid_iff`,
  `mem_symplecticRennerMonoid_of_isProper_iff`, `partialInv_mem_symplecticRennerMonoid`.
- **Symplectic Weyl group and decompositions**:
  `symplecticWeylSubgroup`, `mem_symplecticWeylSubgroup_iff`,
  `isFull_and_mem_symplecticRennerMonoid_iff`, `mem_units_symplecticRennerMonoid_iff`,
  `unitsSymplecticRennerMonoidMulEquiv`, `coe_symplecticRennerMonoid_eq_union`,
  `disjoint_weyl_properAdmissible`, `mem_symplecticWeylSubgroup_iff_commute`,
  `symplecticWeylSubgroup_eq_centralizer`.
- **Explicit small cases (`\RSp_1`, `W_1`, `W_2`, `\RSp_2`)**:
  `symplecticRennerMonoidOneList`, `symplecticRennerMonoidOneFinset`,
  `mem_symplecticRennerMonoid_one_iff`, `card_symplecticRennerMonoid_one`,
  `map_toMatrixHom_symplecticRennerMonoidOneList`, `exampleF2`, `exampleG2`,
  `toMatrixHom_exampleF2`, `toMatrixHom_exampleG2`, `dom_ran_exampleF2`, `dom_ran_exampleG2`,
  `exampleF2_mem_symplecticRennerMonoid`, `exampleG2_notMem_symplecticRennerMonoid`,
  `symplecticWeylSubgroupOneFinset`, `mem_symplecticWeylSubgroup_one_iff`,
  `card_symplecticWeylSubgroup_one`, `map_toMatrixHom_symplecticWeylSubgroupOne`,
  `weylCycle1243`, `weylCycle1342`, `symplecticWeylSubgroupTwoList`,
  `symplecticWeylSubgroupTwoFinset`, `mem_symplecticWeylSubgroup_two_iff`,
  `card_symplecticWeylSubgroup_two`, `map_toMatrixHom_symplecticWeylSubgroupTwoList`,
  `card_symplecticRennerMonoid_eq`, `card_symplecticRennerMonoid_two`.

## Source correspondence

- Section 2.1 (lines 228–474), `\label{SymWeylGroup}`: `RookMonoid.IsSymplectic`,
  `symplecticRennerMonoid`, `symplecticWeylSubgroup`, unit group and centralizer
  characterizations, and explicit `n = 1, 2` enumerations and matrices.

## Formalization Notes

None.

## Editorial notes

In the prose proof of `\label{SymWeylGroup}` (lines 400–402), the contradiction step invokes
`\label{basicFacts}` part c), which requires `n ≥ 2` (`m ≥ 4`); the theorem statement
`W_n = C_{S_{2n}}(\theta)` holds unconditionally for all `n : ℕ` (including `n = 0, 1`, where
`S_{2n}` is abelian).
-/

@[expose] public section

namespace Papers.arxiv_2610_05396

open scoped Nat RookMonoid

namespace RookMonoid

section Symplectic

/-- A rook monoid element `f : RookMonoid (2 * n)` is *symplectic* if `f.dom` is admissible and
`f` maps every admissible subset
of `f.dom` to an admissible subset. -/
def IsSymplectic {n : ℕ} (f : RookMonoid (2 * n)) : Prop :=
  IsAdmissible f.dom ∧
    ∀ I : Finset (Fin (2 * n)), I ⊆ f.dom → IsAdmissible I → IsAdmissible (f.image I)

/-- Definitional characterization of `RookMonoid.IsSymplectic`. -/
theorem isSymplectic_def {n : ℕ} (f : RookMonoid (2 * n)) :
    f.IsSymplectic =
      (IsAdmissible f.dom ∧
        ∀ I : Finset (Fin (2 * n)), I ⊆ f.dom → IsAdmissible I → IsAdmissible (f.image I)) := rfl

/-- Logical characterization of `RookMonoid.IsSymplectic`. -/
theorem isSymplectic_iff {n : ℕ} {f : RookMonoid (2 * n)} :
    f.IsSymplectic ↔
      IsAdmissible f.dom ∧
        ∀ I : Finset (Fin (2 * n)), I ⊆ f.dom → IsAdmissible I → IsAdmissible (f.image I) := Iff.rfl

/-- Decidability of `RookMonoid.IsSymplectic`. -/
instance instDecidablePredIsSymplectic {n : ℕ} : DecidablePred (@IsSymplectic n) :=
  fun f ↦ decidable_of_iff
    (IsAdmissible f.dom ∧ ∀ I ∈ f.dom.powerset, IsAdmissible I → IsAdmissible (f.image I)) <| by
    simp [isSymplectic_iff, Finset.mem_powerset]

/-- The domain of a symplectic transformation is admissible. -/
theorem IsSymplectic.dom_isAdmissible {n : ℕ} {f : RookMonoid (2 * n)}
    (hf : f.IsSymplectic) : IsAdmissible f.dom := hf.1

/-- A symplectic transformation maps admissible subsets of its domain to admissible subsets. -/
theorem IsSymplectic.image_isAdmissible {n : ℕ} {f : RookMonoid (2 * n)}
    (hf : f.IsSymplectic) {I : Finset (Fin (2 * n))} (hI_sub : I ⊆ f.dom)
    (hI_adm : IsAdmissible I) : IsAdmissible (f.image I) := hf.2 I hI_sub hI_adm

/-- The identity transformation `1 : RookMonoid (2 * n)` is symplectic. -/
@[simp, grind ←]
theorem isSymplectic_one {n : ℕ} : (1 : RookMonoid (2 * n)).IsSymplectic :=
  ⟨by simp, fun _ _ hI ↦ by simpa using hI⟩

/-- The order-reversing transformation `revElt (2 * n)` is symplectic. -/
@[simp, grind ←]
theorem isSymplectic_revElt {n : ℕ} : (revElt (2 * n)).IsSymplectic := by
  refine ⟨by simp [revElt_def], fun I _ hI ↦ ?_⟩
  rw [image_revElt]
  exact hI.rev_image

/-- A full transformation `f` is symplectic iff it preserves all admissible subsets (`l.243`). -/
theorem isSymplectic_iff_of_isFull {n : ℕ} {f : RookMonoid (2 * n)} (hf : f.IsFull) :
    f.IsSymplectic ↔
      ∀ I : Finset (Fin (2 * n)), IsAdmissible I → IsAdmissible (f.image I) := by
  refine ⟨fun hs I hI ↦ hs.image_isAdmissible (by rw [hf]; exact Finset.subset_univ I) hI,
    fun h ↦ ⟨by rw [hf]; exact isAdmissible_univ, fun I _ hI ↦ h I hI⟩⟩

/-- Proper symplectic criterion (`\label{lemma:properSymplectic}` a)): a proper transformation `f`
is symplectic iff both `f.dom` and `f.ran` are admissible. -/
theorem isSymplectic_iff_of_isProper {n : ℕ} {f : RookMonoid (2 * n)} (hf : f.IsProper) :
    f.IsSymplectic ↔ IsAdmissible f.dom ∧ IsAdmissible f.ran := by
  constructor
  · intro hs
    refine ⟨hs.dom_isAdmissible, ?_⟩
    rw [← f.image_dom]
    exact hs.image_isAdmissible Finset.Subset.rfl hs.dom_isAdmissible
  · rintro ⟨hdom, hran⟩
    exact ⟨hdom, fun I _ _ ↦ IsProperAdmissible.isAdmissible_subset
      ⟨hran, isProper_iff_ran_ne_univ.mp hf⟩ (f.image_subset_ran I)⟩

/-- For a proper symplectic transformation `f : RookMonoid (2 * n)`, `IsProperAdmissible f.dom`. -/
theorem IsSymplectic.dom_isProperAdmissible {n : ℕ} {f : RookMonoid (2 * n)}
    (hf : f.IsProper) (hs : f.IsSymplectic) : IsProperAdmissible f.dom :=
  ⟨hs.dom_isAdmissible, hf⟩

/-- For a proper symplectic transformation `f : RookMonoid (2 * n)`, `IsProperAdmissible f.ran`. -/
theorem IsSymplectic.ran_isProperAdmissible {n : ℕ} {f : RookMonoid (2 * n)}
    (hf : f.IsProper) (hs : f.IsSymplectic) : IsProperAdmissible f.ran :=
  ⟨((isSymplectic_iff_of_isProper hf).mp hs).2, isProper_iff_ran_ne_univ.mp hf⟩

/-- For a proper symplectic transformation `f : RookMonoid (2 * n)`, `f.dom.card ≤ n`. -/
theorem card_dom_le_of_isProper_of_isSymplectic {n : ℕ} {f : RookMonoid (2 * n)}
    (hf : f.IsProper) (hs : f.IsSymplectic) : f.dom.card ≤ n := by
  have h := card_le_half_of_isProperAdmissible (even_two_mul n)
    (hs.dom_isProperAdmissible hf)
  omega

/-- No proper symplectic transformation has domain cardinality between `n + 1` and `2 * n - 1`
inclusive (`\label{lemma:properSymplectic}` b)). -/
theorem dom_card_notMem_Icc_of_isProper_of_isSymplectic {n : ℕ} {f : RookMonoid (2 * n)}
    (hf : f.IsProper) (hs : f.IsSymplectic) :
    f.dom.card ∉ Finset.Icc (n + 1) (2 * n - 1) := by
  rw [Finset.mem_Icc]
  intro ⟨h1, _⟩
  have hle := card_dom_le_of_isProper_of_isSymplectic hf hs
  omega

/-- No proper symplectic transformation exists with domain cardinality `r` satisfying
`n + 1 ≤ r` and `r ≤ 2 * n - 1` (`\label{lemma:properSymplectic}` b)). -/
theorem not_exists_isProper_isSymplectic_of_between {n r : ℕ}
    (hr : n + 1 ≤ r ∧ r ≤ 2 * n - 1) :
    ¬ ∃ f : RookMonoid (2 * n), f.IsProper ∧ f.IsSymplectic ∧ f.dom.card = r := by
  rintro ⟨f, hf, hs, hcard⟩
  exact dom_card_notMem_Icc_of_isProper_of_isSymplectic hf hs
    (Finset.mem_Icc.mpr ⟨hcard ▸ hr.1, hcard ▸ hr.2⟩)

private theorem isSymplectic_ofPerm_pow {n : ℕ} {σ : Equiv.Perm (Fin (2 * n))}
    (hσ : (ofPermHom (2 * n) σ).IsSymplectic) :
    ∀ k : ℕ, (ofPermHom (2 * n) (σ ^ k)).IsSymplectic
  | 0 => by rw [pow_zero, map_one]; exact isSymplectic_one
  | k + 1 => by
    have ih := isSymplectic_ofPerm_pow hσ k
    refine ⟨by simp only [dom_ofPermHom, isAdmissible_univ], fun I _ hI ↦ ?_⟩
    rw [pow_succ', map_mul, image_mul]
    exact hσ.image_isAdmissible (by simp only [dom_ofPermHom, Finset.subset_univ])
      (ih.image_isAdmissible (by simp only [dom_ofPermHom, Finset.subset_univ]) hI)

/-- The partial inverse of a symplectic transformation is symplectic (`\label{Rspn}` a)). -/
theorem IsSymplectic.partialInv {n : ℕ} {f : RookMonoid (2 * n)} (hf : f.IsSymplectic) :
    f.partialInv.IsSymplectic := by
  by_cases hprop : f.IsProper
  · rw [isSymplectic_iff_of_isProper (isProper_partialInv_iff.mpr hprop),
      dom_partialInv, ran_partialInv, and_comm]
    exact (isSymplectic_iff_of_isProper hprop).mp hf
  · have hfull : f.IsFull := Decidable.not_not.mp hprop
    obtain ⟨σ, rfl⟩ := isUnit_iff_exists_ofPermHom.mp (isUnit_iff_isFull.mpr hfull)
    obtain ⟨k, hk, hpow⟩ := (isOfFinOrder_of_finite σ).exists_pow_eq_one
    have hinv : σ⁻¹ = σ ^ (k - 1) := by
      apply mul_left_cancel (a := σ)
      rw [mul_inv_cancel, ← pow_succ', Nat.sub_add_cancel hk, hpow]
    rw [partialInv_ofPermHom, hinv]
    exact isSymplectic_ofPerm_pow hf (k - 1)

/-- The product of two symplectic transformations is symplectic (`\label{Rspn}` b)). -/
theorem IsSymplectic.mul {n : ℕ} {g f : RookMonoid (2 * n)}
    (hg : g.IsSymplectic) (hf : f.IsSymplectic) : (g * f).IsSymplectic := by
  by_cases hprop : f.IsProper ∨ g.IsProper
  · have hgf_prop : (g * f).IsProper :=
      hprop.elim (fun h ↦ h.mul_left g) (fun h ↦ h.mul_right f)
    rw [isSymplectic_iff_of_isProper hgf_prop, dom_mul_eq, ran_mul_eq]
    have hfran : IsAdmissible f.ran := by
      rw [← f.image_dom]
      exact hf.image_isAdmissible Finset.Subset.rfl hf.dom_isAdmissible
    have hK_adm : IsAdmissible (f.ran ∩ g.dom) := hfran.inter hg.dom_isAdmissible
    refine ⟨hf.partialInv.image_isAdmissible ?_ hK_adm,
      hg.image_isAdmissible Finset.inter_subset_right hK_adm⟩
    rw [dom_partialInv]
    exact Finset.inter_subset_left
  · push Not at hprop
    obtain ⟨σ, rfl⟩ := isUnit_iff_exists_ofPermHom.mp
      (isUnit_iff_isFull.mpr (Decidable.not_not.mp hprop.1))
    obtain ⟨τ, rfl⟩ := isUnit_iff_exists_ofPermHom.mp
      (isUnit_iff_isFull.mpr (Decidable.not_not.mp hprop.2))
    refine ⟨by rw [← map_mul, dom_ofPermHom]; exact isAdmissible_univ, fun I _ hI ↦ ?_⟩
    rw [image_mul]
    exact hg.image_isAdmissible (by simp only [dom_ofPermHom, Finset.subset_univ])
      (hf.image_isAdmissible (by simp only [dom_ofPermHom, Finset.subset_univ]) hI)

end Symplectic

end RookMonoid

/-- Non-symplectic permutation example `h` (`l.247–254`), swapping `2` and `3` (zero-based). -/
def exampleH : RookMonoid 4 := ofPermHom 4 (Equiv.swap 2 3)

/-- The permutation matrix of `exampleH` matches lines 247–252 of the paper. -/
theorem toMatrixHom_exampleH :
    toMatrixHom 4 ℕ exampleH =
      mat4 (row4 1 0 0 0) (row4 0 1 0 0) (row4 0 0 0 1) (row4 0 0 1 0) := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- `exampleH` is not symplectic because `{1, 3}` is admissible while `exampleH({1, 3}) = {1, 2}`
is not. -/
theorem not_isSymplectic_exampleH : ¬ RookMonoid.IsSymplectic (n := 2) exampleH := by
  intro h
  have hadm : IsAdmissible ({1, 3} : Finset (Fin 4)) := by decide
  have hsub : ({1, 3} : Finset (Fin 4)) ⊆ exampleH.dom := by decide
  have himg : IsAdmissible (exampleH.image {1, 3}) := h.image_isAdmissible hsub hadm
  have hbad : ¬ IsAdmissible (exampleH.image {1, 3}) := by decide
  exact hbad himg

/-- The symplectic Renner monoid `\mathcal{RSp}_n`, consisting of all
symplectic elements of `RookMonoid (2 * n)`. -/
def symplecticRennerMonoid (n : ℕ) : Submonoid (RookMonoid (2 * n)) where
  carrier := {f | f.IsSymplectic}
  one_mem' := RookMonoid.isSymplectic_one
  mul_mem' {_ _} hg hf := hg.mul hf

/-- Membership characterization for `symplecticRennerMonoid n`. -/
@[simp, grind =]
theorem mem_symplecticRennerMonoid_iff {n : ℕ} {f : RookMonoid (2 * n)} :
    f ∈ symplecticRennerMonoid n ↔ f.IsSymplectic := Iff.rfl

/-- Decidability of membership in `symplecticRennerMonoid n`. -/
instance instDecidableMemSymplecticRennerMonoid (n : ℕ) (f : RookMonoid (2 * n)) :
    Decidable (f ∈ symplecticRennerMonoid n) :=
  decidable_of_iff f.IsSymplectic mem_symplecticRennerMonoid_iff.symm

/-- Decidability of membership in the carrier set of `symplecticRennerMonoid n`. -/
instance instDecidableMemCoeSymplecticRennerMonoid (n : ℕ) :
    DecidablePred (· ∈ (symplecticRennerMonoid n : Set (RookMonoid (2 * n)))) :=
  fun f ↦ decidable_of_iff f.IsSymplectic mem_symplecticRennerMonoid_iff.symm

/-- Proper membership characterization for `symplecticRennerMonoid n`. -/
theorem mem_symplecticRennerMonoid_of_isProper_iff {n : ℕ} {f : RookMonoid (2 * n)}
    (hf : f.IsProper) :
    f ∈ symplecticRennerMonoid n ↔ IsProperAdmissible f.dom ∧ IsProperAdmissible f.ran := by
  rw [mem_symplecticRennerMonoid_iff, RookMonoid.isSymplectic_iff_of_isProper hf]
  exact ⟨fun h ↦ ⟨⟨h.1, hf⟩, ⟨h.2, RookMonoid.isProper_iff_ran_ne_univ.mp hf⟩⟩,
    fun h ↦ ⟨h.1.1, h.2.1⟩⟩

/-- `symplecticRennerMonoid n` is closed under partial inversion. -/
theorem partialInv_mem_symplecticRennerMonoid {n : ℕ} {f : RookMonoid (2 * n)}
    (hf : f ∈ symplecticRennerMonoid n) : f.partialInv ∈ symplecticRennerMonoid n :=
  RookMonoid.IsSymplectic.partialInv hf

/-- The symplectic Weyl group `W_n` as a subgroup of `Equiv.Perm (Fin (2 * n))`. -/
def symplecticWeylSubgroup (n : ℕ) : Subgroup (Equiv.Perm (Fin (2 * n))) where
  carrier := {σ | ofPermHom (2 * n) σ ∈ symplecticRennerMonoid n}
  one_mem' := by rw [Set.mem_ofPred_eq, map_one]; exact (symplecticRennerMonoid n).one_mem
  mul_mem' hσ hτ := by
    rw [Set.mem_ofPred_eq, map_mul]
    exact (symplecticRennerMonoid n).mul_mem hσ hτ
  inv_mem' hσ := by
    rw [Set.mem_ofPred_eq, ← partialInv_ofPermHom]
    exact partialInv_mem_symplecticRennerMonoid hσ

/-- Membership characterization for `symplecticWeylSubgroup n`. -/
@[simp, grind =]
theorem mem_symplecticWeylSubgroup_iff {n : ℕ} {σ : Equiv.Perm (Fin (2 * n))} :
    σ ∈ symplecticWeylSubgroup n ↔ (ofPermHom (2 * n) σ).IsSymplectic := Iff.rfl

/-- Decidability of membership in `symplecticWeylSubgroup n`. -/
instance instDecidableMemSymplecticWeylSubgroup (n : ℕ) (σ : Equiv.Perm (Fin (2 * n))) :
    Decidable (σ ∈ symplecticWeylSubgroup n) :=
  decidable_of_iff (ofPermHom (2 * n) σ).IsSymplectic mem_symplecticWeylSubgroup_iff.symm

/-- Decidability of membership in the carrier set of `symplecticWeylSubgroup n`. -/
instance instDecidableMemCoeSymplecticWeylSubgroup (n : ℕ) :
    DecidablePred (· ∈ (symplecticWeylSubgroup n : Set (Equiv.Perm (Fin (2 * n))))) :=
  fun σ ↦ decidable_of_iff (ofPermHom (2 * n) σ).IsSymplectic mem_symplecticWeylSubgroup_iff.symm

/-- Full elements of `symplecticRennerMonoid n` are precisely images of `symplecticWeylSubgroup n`
under `ofPermHom (2 * n)`. -/
theorem isFull_and_mem_symplecticRennerMonoid_iff {n : ℕ} {f : RookMonoid (2 * n)} :
    f.IsFull ∧ f ∈ symplecticRennerMonoid n ↔
      ∃ σ ∈ symplecticWeylSubgroup n, f = ofPermHom (2 * n) σ := by
  constructor
  · rintro ⟨hfull, hf⟩
    obtain ⟨σ, rfl⟩ := RookMonoid.isUnit_iff_exists_ofPermHom.mp
      (RookMonoid.isUnit_iff_isFull.mpr hfull)
    exact ⟨σ, hf, rfl⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨RookMonoid.isFull_ofPermHom σ, hσ⟩

/-- The unit group `(symplecticRennerMonoid n).units` consists precisely of units coming from
`symplecticWeylSubgroup n`. -/
theorem mem_units_symplecticRennerMonoid_iff {n : ℕ} {u : (RookMonoid (2 * n))ˣ} :
    u ∈ (symplecticRennerMonoid n).units ↔
      ∃ σ ∈ symplecticWeylSubgroup n, (u : RookMonoid (2 * n)) = ofPermHom (2 * n) σ := by
  rw [Submonoid.mem_units_iff]
  constructor
  · rintro ⟨hu, _⟩
    obtain ⟨σ, hσ⟩ := RookMonoid.isUnit_iff_exists_ofPermHom.mp u.isUnit
    exact ⟨σ, by simpa [← hσ] using hu, hσ⟩
  · rintro ⟨σ, hσ, hu⟩
    refine ⟨hu ▸ hσ, ?_⟩
    have hinv_u : u⁻¹ = ⟨ofPermHom (2 * n) σ⁻¹, ofPermHom (2 * n) σ,
        by rw [← map_mul, inv_mul_cancel, map_one],
        by rw [← map_mul, mul_inv_cancel, map_one]⟩ :=
      inv_eq_of_mul_eq_one_right (Units.ext (by simp [hu, ← map_mul]))
    rw [congrArg Units.val hinv_u]
    exact (symplecticWeylSubgroup n).inv_mem hσ

/-- Monoid isomorphism `symplecticWeylSubgroup n ≃* (symplecticRennerMonoid n).units`. -/
noncomputable def unitsSymplecticRennerMonoidMulEquiv (n : ℕ) :
    symplecticWeylSubgroup n ≃* (symplecticRennerMonoid n).units where
  toFun σ :=
    ⟨⟨ofPermHom (2 * n) σ.1, ofPermHom (2 * n) σ.1⁻¹,
        by rw [← map_mul, mul_inv_cancel, map_one],
        by rw [← map_mul, inv_mul_cancel, map_one]⟩,
      mem_units_symplecticRennerMonoid_iff.mpr ⟨σ.1, σ.2, rfl⟩⟩
  invFun u :=
    ⟨Classical.choose (mem_units_symplecticRennerMonoid_iff.mp u.2),
      (Classical.choose_spec (mem_units_symplecticRennerMonoid_iff.mp u.2)).1⟩
  left_inv σ := by
    ext1
    exact ofPermHom_injective (2 * n)
      (Classical.choose_spec (mem_units_symplecticRennerMonoid_iff.mp
        (mem_units_symplecticRennerMonoid_iff.mpr ⟨σ.1, σ.2, rfl⟩))).2.symm
  right_inv u := by
    refine Subtype.ext (Units.ext ?_)
    exact (Classical.choose_spec (mem_units_symplecticRennerMonoid_iff.mp u.2)).2.symm
  map_mul' σ τ := by
    refine Subtype.ext (Units.ext ?_)
    simp [map_mul]

/-- Disjoint union decomposition of `symplecticRennerMonoid n` into `W_n` and proper symplectic
transformations (`l.320–325`). -/
theorem coe_symplecticRennerMonoid_eq_union (n : ℕ) :
    (symplecticRennerMonoid n : Set (RookMonoid (2 * n))) =
      {f | ∃ σ ∈ symplecticWeylSubgroup n, f = ofPermHom (2 * n) σ} ∪
        {f | IsProperAdmissible f.dom ∧ IsProperAdmissible f.ran} := by
  ext f
  rw [SetLike.mem_coe, Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  by_cases hfull : f.IsFull
  · refine ⟨fun hf ↦ Or.inl (isFull_and_mem_symplecticRennerMonoid_iff.mp ⟨hfull, hf⟩), ?_⟩
    rintro (h | ⟨⟨_, hne⟩, _⟩)
    · exact (isFull_and_mem_symplecticRennerMonoid_iff.mpr h).2
    · exact False.elim (hne hfull)
  · have hprop : f.IsProper := hfull
    rw [mem_symplecticRennerMonoid_of_isProper_iff hprop]
    refine ⟨Or.inr, ?_⟩
    rintro (⟨σ, _, rfl⟩ | h)
    · exact False.elim (hprop (RookMonoid.isFull_ofPermHom σ))
    · exact h

/-- The Weyl group component and proper-admissible component of `symplecticRennerMonoid n` are
disjoint. -/
theorem disjoint_weyl_properAdmissible (n : ℕ) :
    Disjoint
      {f : RookMonoid (2 * n) | ∃ σ ∈ symplecticWeylSubgroup n, f = ofPermHom (2 * n) σ}
      {f : RookMonoid (2 * n) | IsProperAdmissible f.dom ∧ IsProperAdmissible f.ran} := by
  rw [Set.disjoint_left]
  rintro f ⟨σ, _, rfl⟩ ⟨⟨_, hne⟩, _⟩
  exact hne (dom_ofPermHom σ)

/-- Centralizer characterization of the symplectic Weyl group:
`σ ∈ W_n` iff `σ` commutes with `Fin.revPerm`. -/
theorem mem_symplecticWeylSubgroup_iff_commute {n : ℕ} {σ : Equiv.Perm (Fin (2 * n))} :
    σ ∈ symplecticWeylSubgroup n ↔ Commute σ Fin.revPerm := by
  constructor
  · intro hσ
    by_contra hnc
    have hex : ∃ i : Fin (2 * n), σ (Fin.rev i) ≠ Fin.rev (σ i) := by
      by_contra hall
      push Not at hall
      exact hnc (Equiv.ext fun i ↦ hall i)
    rcases hex with ⟨i, hi⟩
    have h4 : 4 ≤ 2 * n := by
      by_contra hlt
      have hn : n = 0 ∨ n = 1 := by omega
      rcases hn with rfl | rfl
      · exact i.elim0
      · have hpair : ∀ x y : Fin 2, x ≠ Fin.rev y → x = y := by decide
        exact (rev_ne_self_of_even (even_two_mul 1) i) (σ.injective (hpair _ _ hi))
    have hpair_adm : IsAdmissible ({σ i, σ (Fin.rev i)} : Finset (Fin (2 * n))) :=
      isAdmissible_pair_of_even (even_two_mul n) hi
    have hinv_sym : (ofPermHom (2 * n) σ⁻¹).IsSymplectic :=
      (symplecticWeylSubgroup n).inv_mem hσ
    have himg : (ofPermHom (2 * n) σ⁻¹).image {σ i, σ (Fin.rev i)} = {i, Fin.rev i} := by
      ext x; simp [eq_comm]
    have hrev_adm : IsAdmissible ({i, Fin.rev i} : Finset (Fin (2 * n))) := by
      rw [← himg]
      exact hinv_sym.image_isAdmissible (by simp) hpair_adm
    exact not_isAdmissible_pair_rev_of_four_le (even_two_mul n) h4 i hrev_adm
  · intro hcomm
    have hpt : ∀ i : Fin (2 * n), σ (Fin.rev i) = Fin.rev (σ i) := fun i ↦
      congrArg (· i) hcomm.eq
    refine ⟨by simp, fun I _ hI ↦ ?_⟩
    rw [image_ofPermHom]
    rcases hI with rfl | hdisj
    · have huniv : Finset.univ.image σ = (Finset.univ : Finset (Fin (2 * n))) := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        exact ⟨σ⁻¹ x, by simp⟩
      rw [huniv]
      exact isAdmissible_univ
    · refine Or.inr (Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_)
      rcases Finset.mem_image.mp hx₁ with ⟨y, hy, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨j, hj, hji⟩
      have heq : Fin.rev i = j := σ.injective ((hpt i).trans hji.symm)
      exact Finset.disjoint_left.mp hdisj (Finset.mem_image_of_mem Fin.rev hi) (heq ▸ hj)

/-- Subgroup equality `symplecticWeylSubgroup n = Subgroup.centralizer {Fin.revPerm}`. -/
theorem symplecticWeylSubgroup_eq_centralizer (n : ℕ) :
    symplecticWeylSubgroup n = Subgroup.centralizer {Fin.revPerm} := by
  ext σ
  rw [mem_symplecticWeylSubgroup_iff_commute, Subgroup.mem_centralizer_singleton_iff,
    commute_iff_eq]

/-! ### Explicit small cases: `RSp_1`, `fAndg`, `W_1`, `W_2`, and `RSp_2` -/

/-- The 7 elements of `RSp_1` matching lines 331–359 of the paper. -/
def symplecticRennerMonoidOneList : List (RookMonoid 2) :=
  [ RookMonoid.ofPairs [] (by decide) (by decide),
    RookMonoid.ofPairs [(0, 0)] (by decide) (by decide),
    RookMonoid.ofPairs [(0, 1)] (by decide) (by decide),
    RookMonoid.ofPairs [(1, 0)] (by decide) (by decide),
    RookMonoid.ofPairs [(1, 1)] (by decide) (by decide),
    RookMonoid.ofPairs [(0, 0), (1, 1)] (by decide) (by decide),
    RookMonoid.ofPairs [(0, 1), (1, 0)] (by decide) (by decide) ]

/-- Finset of the 7 elements of `RSp_1`. -/
def symplecticRennerMonoidOneFinset : Finset (RookMonoid 2) :=
  symplecticRennerMonoidOneList.toFinset

/-- Explicit membership characterization of `symplecticRennerMonoid 1`. -/
theorem mem_symplecticRennerMonoid_one_iff {f : RookMonoid 2} :
    f ∈ symplecticRennerMonoid 1 ↔ f ∈ symplecticRennerMonoidOneFinset := by
  have hall_adm : ∀ I : Finset (Fin 2), IsAdmissible I := by decide
  refine ⟨fun _ ↦ ?_, fun _ ↦ ⟨hall_adm _, fun _ _ _ ↦ hall_adm _⟩⟩
  have hcov : ∀ a b : Option (Fin 2), (∀ i, a = some i → b = some i → False) →
      ∃ g ∈ symplecticRennerMonoidOneList, g.apply 0 = a ∧ g.apply 1 = b := by decide
  obtain ⟨g, hg, hg0, hg1⟩ := hcov (f.apply 0) (f.apply 1) fun i h0 h1 ↦ by
    have := RookMonoid.apply_inj h0 h1; contradiction
  have hfg : f = g := by ext j; fin_cases j <;> simp [hg0, hg1]
  exact hfg ▸ List.mem_toFinset.mpr hg

/-- Cardinality of `symplecticRennerMonoid 1` is `7`. -/
theorem card_symplecticRennerMonoid_one : Fintype.card (symplecticRennerMonoid 1) = 7 := by
  have he : (symplecticRennerMonoid 1 : Type) ≃ symplecticRennerMonoidOneFinset :=
    Equiv.subtypeEquivRight fun _ ↦ mem_symplecticRennerMonoid_one_iff
  rw [Fintype.card_congr he, Fintype.card_coe]
  decide

/-- The 7 elements of `symplecticRennerMonoidOneList` map to the exact 7 matrices in lines
331–359 of the paper. -/
theorem map_toMatrixHom_symplecticRennerMonoidOneList :
    symplecticRennerMonoidOneList.map (toMatrixHom 2 ℕ) =
      [ mat2 (row2 0 0) (row2 0 0),
        mat2 (row2 1 0) (row2 0 0),
        mat2 (row2 0 1) (row2 0 0),
        mat2 (row2 0 0) (row2 1 0),
        mat2 (row2 0 0) (row2 0 1),
        mat2 (row2 1 0) (row2 0 1),
        mat2 (row2 0 1) (row2 1 0) ] := by decide

/-- Example `f ∈ RSp_2` from `\label{fAndg}` (`l.367–373`). -/
def exampleF2 : RookMonoid 4 := RookMonoid.ofPairs [(0, 0), (2, 1)] (by decide) (by decide)

/-- Example `g ∈ R_4 \ RSp_2` from `\label{fAndg}` (`l.374–379`). -/
def exampleG2 : RookMonoid 4 := RookMonoid.ofPairs [(0, 1), (2, 2)] (by decide) (by decide)

/-- Matrix of `exampleF2` matches lines 367–372 of the paper. -/
theorem toMatrixHom_exampleF2 :
    toMatrixHom 4 ℕ exampleF2 =
      mat4 (row4 1 0 0 0) (row4 0 0 0 0) (row4 0 1 0 0) (row4 0 0 0 0) := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Matrix of `exampleG2` matches lines 374–379 of the paper. -/
theorem toMatrixHom_exampleG2 :
    toMatrixHom 4 ℕ exampleG2 =
      mat4 (row4 0 1 0 0) (row4 0 0 0 0) (row4 0 0 1 0) (row4 0 0 0 0) := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Domain and range of `exampleF2`. -/
theorem dom_ran_exampleF2 : exampleF2.dom = {0, 1} ∧ exampleF2.ran = {0, 2} := by decide

/-- Domain and range of `exampleG2`. -/
theorem dom_ran_exampleG2 : exampleG2.dom = {1, 2} ∧ exampleG2.ran = {0, 2} := by decide

/-- `exampleF2` belongs to `symplecticRennerMonoid 2`. -/
theorem exampleF2_mem_symplecticRennerMonoid :
    (exampleF2 : RookMonoid (2 * 2)) ∈ symplecticRennerMonoid 2 := by
  rw [mem_symplecticRennerMonoid_of_isProper_iff (by decide)]
  decide

/-- `exampleG2` does not belong to `symplecticRennerMonoid 2`. -/
theorem exampleG2_notMem_symplecticRennerMonoid :
    (exampleG2 : RookMonoid (2 * 2)) ∉ symplecticRennerMonoid 2 := by
  rw [mem_symplecticRennerMonoid_of_isProper_iff (by decide)]
  decide

/-- Explicit 2-element finset of `W_1`. -/
def symplecticWeylSubgroupOneFinset : Finset (Equiv.Perm (Fin 2)) := {1, Fin.revPerm}

/-- Membership characterization of `symplecticWeylSubgroup 1`. -/
theorem mem_symplecticWeylSubgroup_one_iff {σ : Equiv.Perm (Fin 2)} :
    σ ∈ symplecticWeylSubgroup 1 ↔ σ ∈ symplecticWeylSubgroupOneFinset := by
  constructor
  · intro _
    have hcov : ∀ a b : Fin 2, a ≠ b →
        ∃ τ ∈ symplecticWeylSubgroupOneFinset, τ 0 = a ∧ τ 1 = b := by decide
    obtain ⟨τ, hτ, h0, h1⟩ := hcov (σ 0) (σ 1) fun h ↦ by
      have := σ.injective h; contradiction
    have hστ : σ = τ := by ext j; fin_cases j <;> simp [h0, h1]
    exact hστ ▸ hτ
  · intro hσ
    have hmem : σ = 1 ∨ σ = Fin.revPerm := by simpa [symplecticWeylSubgroupOneFinset] using hσ
    rcases hmem with rfl | rfl
    · exact (symplecticWeylSubgroup 1).one_mem
    · exact RookMonoid.isSymplectic_revElt

/-- Cardinality of `symplecticWeylSubgroup 1` is `2`. -/
theorem card_symplecticWeylSubgroup_one : Fintype.card (symplecticWeylSubgroup 1) = 2 := by
  have he : (symplecticWeylSubgroup 1 : Type) ≃ symplecticWeylSubgroupOneFinset :=
    Equiv.subtypeEquivRight fun _ ↦ mem_symplecticWeylSubgroup_one_iff
  rw [Fintype.card_congr he, Fintype.card_coe]
  decide

/-- Matrices of `W_1` match lines 406–414 of the paper. -/
theorem map_toMatrixHom_symplecticWeylSubgroupOne :
    [1, Fin.revPerm].map (fun σ ↦ toMatrixHom 2 ℕ (ofPermHom 2 σ)) =
      [mat2 (row2 1 0) (row2 0 1), mat2 (row2 0 1) (row2 1 0)] := by decide

/-- The cycle `(1 2 4 3)` (zero-based `(0 1 3 2)`) in `Equiv.Perm (Fin 4)`. -/
def weylCycle1243 : Equiv.Perm (Fin 4) :=
  Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 3 2

/-- The cycle `(1 3 4 2)` (zero-based `(0 2 3 1)`) in `Equiv.Perm (Fin 4)`. -/
def weylCycle1342 : Equiv.Perm (Fin 4) :=
  Equiv.swap 3 2 * Equiv.swap 1 3 * Equiv.swap 0 1

/-- Explicit list of the 8 elements of `W_2` in the order of lines 418 and 423–471 of the paper. -/
def symplecticWeylSubgroupTwoList : List (Equiv.Perm (Fin 4)) :=
  [ 1, Equiv.swap 0 3, Equiv.swap 1 2, Fin.revPerm,
    Equiv.swap 0 1 * Equiv.swap 2 3, weylCycle1243, weylCycle1342,
    Equiv.swap 0 2 * Equiv.swap 1 3 ]

/-- Explicit finset of the 8 elements of `W_2`. -/
def symplecticWeylSubgroupTwoFinset : Finset (Equiv.Perm (Fin 4)) :=
  symplecticWeylSubgroupTwoList.toFinset

/-- Membership characterization of `symplecticWeylSubgroup 2`. -/
theorem mem_symplecticWeylSubgroup_two_iff {σ : Equiv.Perm (Fin 4)} :
    σ ∈ symplecticWeylSubgroup 2 ↔ σ ∈ symplecticWeylSubgroupTwoFinset := by
  rw [mem_symplecticWeylSubgroup_iff_commute]
  have hcomm_list :
      ∀ τ ∈ symplecticWeylSubgroupTwoList, τ * Fin.revPerm = Fin.revPerm * τ := by
    decide
  constructor
  · intro hcomm
    have hpt : ∀ i : Fin 4, σ (Fin.rev i) = Fin.rev (σ i) := fun i ↦ congrArg (· i) hcomm.eq
    have hcov : ∀ a b : Fin 4, a ≠ b → b ≠ Fin.rev a →
        ∃ τ ∈ symplecticWeylSubgroupTwoList, τ 0 = a ∧ τ 1 = b := by decide
    have h01 : σ 0 ≠ σ 1 := fun h ↦ by have := σ.injective h; contradiction
    have h1rev0 : σ 1 ≠ Fin.rev (σ 0) := fun h ↦ by
      have h03 : σ 1 = σ 3 := h.trans (hpt 0).symm
      have := σ.injective h03; contradiction
    obtain ⟨τ, hτ, h0, h1⟩ := hcov (σ 0) (σ 1) h01 h1rev0
    have hτpt : ∀ i : Fin 4, τ (Fin.rev i) = Fin.rev (τ i) :=
      fun i ↦ congrArg (· i) (hcomm_list τ hτ)
    have h2 : σ 2 = τ 2 := by
      have hs : σ 2 = Fin.rev (σ 1) := by simpa using hpt 1
      have ht : τ 2 = Fin.rev (τ 1) := by simpa using hτpt 1
      rw [hs, ht, h1]
    have h3 : σ 3 = τ 3 := by
      have hs : σ 3 = Fin.rev (σ 0) := by simpa using hpt 0
      have ht : τ 3 = Fin.rev (τ 0) := by simpa using hτpt 0
      rw [hs, ht, h0]
    have hστ : σ = τ := by ext j; fin_cases j <;> simp [h0, h1, h2, h3]
    exact hστ ▸ List.mem_toFinset.mpr hτ
  · intro hmem
    rw [commute_iff_eq]
    exact hcomm_list σ (List.mem_toFinset.mp hmem)

/-- Cardinality of `symplecticWeylSubgroup 2` is `8`. -/
theorem card_symplecticWeylSubgroup_two : Fintype.card (symplecticWeylSubgroup 2) = 8 := by
  have he : (symplecticWeylSubgroup 2 : Type) ≃ symplecticWeylSubgroupTwoFinset :=
    Equiv.subtypeEquivRight fun _ ↦ mem_symplecticWeylSubgroup_two_iff
  rw [Fintype.card_congr he, Fintype.card_coe]
  decide

/-- The 8 elements of `symplecticWeylSubgroupTwoList` map to the exact 8 permutation matrices in
lines 423–471 of the paper. -/
theorem map_toMatrixHom_symplecticWeylSubgroupTwoList :
    symplecticWeylSubgroupTwoList.map (fun σ ↦ toMatrixHom 4 ℕ (ofPermHom 4 σ)) =
      [ mat4 (row4 1 0 0 0) (row4 0 1 0 0) (row4 0 0 1 0) (row4 0 0 0 1),
        mat4 (row4 0 0 0 1) (row4 0 1 0 0) (row4 0 0 1 0) (row4 1 0 0 0),
        mat4 (row4 1 0 0 0) (row4 0 0 1 0) (row4 0 1 0 0) (row4 0 0 0 1),
        mat4 (row4 0 0 0 1) (row4 0 0 1 0) (row4 0 1 0 0) (row4 1 0 0 0),
        mat4 (row4 0 1 0 0) (row4 1 0 0 0) (row4 0 0 0 1) (row4 0 0 1 0),
        mat4 (row4 0 0 1 0) (row4 1 0 0 0) (row4 0 0 0 1) (row4 0 1 0 0),
        mat4 (row4 0 1 0 0) (row4 0 0 0 1) (row4 1 0 0 0) (row4 0 0 1 0),
        mat4 (row4 0 0 1 0) (row4 0 0 0 1) (row4 1 0 0 0) (row4 0 1 0 0) ] := by decide

private def equivDomRan {m : ℕ} (f : RookMonoid m) : f.dom ≃ f.ran where
  toFun j := ⟨(f.apply j.1).get (Finset.mem_filter.mp j.2).2,
    RookMonoid.mem_ran_iff.mpr ⟨j.1, (Option.some_get _).symm⟩⟩
  invFun i := ⟨(f.partialInv.apply i.1).get (Finset.mem_filter.mp i.2).2,
    RookMonoid.mem_dom_iff.mpr ⟨i.1, RookMonoid.apply_partialInv_eq_some_iff.mp
      (Option.some_get _).symm⟩⟩
  left_inv _ := Subtype.ext (Option.some.inj ((Option.some_get _).trans
    (RookMonoid.apply_partialInv_eq_some_iff.mpr (Option.some_get _).symm)))
  right_inv _ := Subtype.ext (Option.some.inj ((Option.some_get _).trans
    (RookMonoid.apply_partialInv_eq_some_iff.mp (Option.some_get _).symm)))

private def rookOfProperEquiv {n : ℕ} (D R : properAdmissibleSubsets n) (e : D.1 ≃ R.1) :
    RookMonoid (2 * n) :=
  MulOpposite.op
    { toPEquiv :=
        { toFun := fun j ↦ if hj : j ∈ D.1 then some (e ⟨j, hj⟩).1 else none
          invFun := fun i ↦ if hi : i ∈ R.1 then some (e.symm ⟨i, hi⟩).1 else none
          inv := fun j i ↦ by
            have h₁ : (if hi : i ∈ R.1 then some (e.symm ⟨i, hi⟩).1 else none) = some j ↔
                ∃ hi : i ∈ R.1, (e.symm ⟨i, hi⟩).1 = j := by
              by_cases hi : i ∈ R.1 <;> simp [hi]
            have h₂ : (if hj : j ∈ D.1 then some (e ⟨j, hj⟩).1 else none) = some i ↔
                ∃ hj : j ∈ D.1, (e ⟨j, hj⟩).1 = i := by
              by_cases hj : j ∈ D.1 <;> simp [hj]
            rw [h₁, h₂]
            constructor
            · rintro ⟨hi, hj_eq⟩
              have hj : j ∈ D.1 := hj_eq ▸ (e.symm ⟨i, hi⟩).2
              have happ : ⟨i, hi⟩ = e ⟨j, hj⟩ :=
                (Equiv.symm_apply_eq e).mp (Subtype.ext hj_eq)
              exact ⟨hj, congrArg Subtype.val happ.symm⟩
            · rintro ⟨hj, hi_eq⟩
              have hi : i ∈ R.1 := hi_eq ▸ (e ⟨j, hj⟩).2
              have happ : ⟨j, hj⟩ = e.symm ⟨i, hi⟩ :=
                (Equiv.eq_symm_apply e).mpr (Subtype.ext hi_eq)
              exact ⟨hi, congrArg Subtype.val happ.symm⟩ } }

private theorem dom_rookOfProperEquiv {n : ℕ} (D R : properAdmissibleSubsets n) (e : D.1 ≃ R.1) :
    (rookOfProperEquiv D R e).dom = D.1 := by
  ext j
  rw [RookMonoid.mem_dom_iff]
  change (∃ i, (if hj : j ∈ D.1 then some (e ⟨j, hj⟩).1 else none) = some i) ↔ j ∈ D.1
  by_cases hj : j ∈ D.1 <;> simp [hj]

private theorem ran_rookOfProperEquiv {n : ℕ} (D R : properAdmissibleSubsets n) (e : D.1 ≃ R.1) :
    (rookOfProperEquiv D R e).ran = R.1 := by
  ext i
  rw [RookMonoid.mem_ran_iff]
  constructor
  · rintro ⟨j, hj⟩
    change (if hj' : j ∈ D.1 then some (e ⟨j, hj'⟩).1 else none) = some i at hj
    by_cases hj' : j ∈ D.1
    · simp only [hj', ↓reduceDIte, Option.some.injEq] at hj
      exact hj ▸ (e ⟨j, hj'⟩).2
    · simp [hj'] at hj
  · intro hi
    refine ⟨(e.symm ⟨i, hi⟩).1, ?_⟩
    change (if hj' : (e.symm ⟨i, hi⟩).1 ∈ D.1 then some (e ⟨_, hj'⟩).1 else none) = some i
    simp [(e.symm ⟨i, hi⟩).2]

private theorem rookOfProperEquiv_mem {n : ℕ} (D R : properAdmissibleSubsets n) (e : D.1 ≃ R.1) :
    rookOfProperEquiv D R e ∈ symplecticRennerMonoid n := by
  have hD := mem_properAdmissibleSubsets.mp D.2
  have hR := mem_properAdmissibleSubsets.mp R.2
  have hprop : (rookOfProperEquiv D R e).IsProper := by
    rw [RookMonoid.isProper_iff, dom_rookOfProperEquiv]
    exact hD.ne_univ
  rw [mem_symplecticRennerMonoid_of_isProper_iff hprop, dom_rookOfProperEquiv,
    ran_rookOfProperEquiv]
  exact ⟨hD, hR⟩

private theorem sigma_equiv_ext {n : ℕ} {D₁ D₂ R₁ R₂ : properAdmissibleSubsets n}
    {e₁ : D₁.1 ≃ R₁.1} {e₂ : D₂.1 ≃ R₂.1} (hD : D₁ = D₂) (hR : R₁ = R₂)
    (he : ∀ (j : Fin (2 * n)) (h₁ : j ∈ D₁.1) (h₂ : j ∈ D₂.1),
      (e₁ ⟨j, h₁⟩).1 = (e₂ ⟨j, h₂⟩).1) :
    (⟨D₁, R₁, e₁⟩ : Σ D R : properAdmissibleSubsets n, D.1 ≃ R.1) = ⟨D₂, R₂, e₂⟩ := by
  subst hD; subst hR; congr 2
  exact Equiv.ext fun (j : D₁.1) ↦ Subtype.ext (he j.1 j.2 j.2)

private noncomputable def symplecticRennerEquivSum (n : ℕ) :
    symplecticRennerMonoid n ≃
      symplecticWeylSubgroup n ⊕
        Σ (D : properAdmissibleSubsets n) (R : properAdmissibleSubsets n), (D.1 ≃ R.1) where
  toFun f :=
    if hf : f.1.IsFull then
      let hex := isFull_and_mem_symplecticRennerMonoid_iff.mp ⟨hf, f.2⟩
      Sum.inl ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩
    else
      have hprop : f.1.IsProper := RookMonoid.isProper_iff_not_isFull.mpr hf
      Sum.inr ⟨⟨f.1.dom, mem_properAdmissibleSubsets.mpr (f.2.dom_isProperAdmissible hprop)⟩,
        ⟨f.1.ran, mem_properAdmissibleSubsets.mpr (f.2.ran_isProperAdmissible hprop)⟩,
        equivDomRan f.1⟩
  invFun
    | Sum.inl σ => ⟨ofPermHom (2 * n) σ.1, σ.2⟩
    | Sum.inr ⟨D, R, e⟩ => ⟨rookOfProperEquiv D R e, rookOfProperEquiv_mem D R e⟩
  left_inv f := by
    by_cases hf : f.1.IsFull
    · simp only [hf, ↓reduceDIte]
      ext1
      exact (Classical.choose_spec (isFull_and_mem_symplecticRennerMonoid_iff.mp ⟨hf, f.2⟩)).2.symm
    · simp only [hf, ↓reduceDIte]
      refine Subtype.ext (RookMonoid.ext fun j ↦ ?_)
      change (if hj : j ∈ f.1.dom then
        some ((f.1.apply j).get (Finset.mem_filter.mp hj).2) else none) = f.1.apply j
      by_cases hj : j ∈ f.1.dom
      · simp [hj]
      · simp only [hj, ↓reduceDIte]
        cases hfj : f.1.apply j with
        | none => rfl
        | some i => exact False.elim (hj (RookMonoid.mem_dom_iff.mpr ⟨i, hfj⟩))
  right_inv
    | Sum.inl σ => by
      have hfull : (ofPermHom (2 * n) σ.1).IsFull := RookMonoid.isFull_ofPermHom σ.1
      simp only [hfull, ↓reduceDIte]
      congr 1; ext1
      exact ofPermHom_injective (2 * n)
        (Classical.choose_spec (isFull_and_mem_symplecticRennerMonoid_iff.mp
          ⟨hfull, σ.2⟩)).2.symm
    | Sum.inr ⟨D, R, e⟩ => by
      have hfull : ¬ (rookOfProperEquiv D R e).IsFull := by
        rw [← RookMonoid.isProper_iff_not_isFull, RookMonoid.isProper_iff, dom_rookOfProperEquiv]
        exact (mem_properAdmissibleSubsets.mp D.2).ne_univ
      simp only [hfull, ↓reduceDIte]
      congr 1
      refine sigma_equiv_ext (Subtype.ext (dom_rookOfProperEquiv D R e))
        (Subtype.ext (ran_rookOfProperEquiv D R e)) fun j hj₁ hj₂ ↦ ?_
      have happ : (rookOfProperEquiv D R e).apply j = some (e ⟨j, hj₂⟩).1 := by
        change (if hj : j ∈ D.1 then some (e ⟨j, hj⟩).1 else none) = some (e ⟨j, hj₂⟩).1
        simp [hj₂]
      exact Option.some.inj ((Option.some_get _).trans happ)

/-- General cardinality formula for `symplecticRennerMonoid n` in terms of
`symplecticWeylSubgroup n` and `properAdmissibleSubsets n`. -/
theorem card_symplecticRennerMonoid_eq (n : ℕ) :
    Fintype.card (symplecticRennerMonoid n) =
      Fintype.card (symplecticWeylSubgroup n) +
        ∑ D ∈ properAdmissibleSubsets n, ∑ R ∈ properAdmissibleSubsets n,
          if D.card = R.card then (D.card)! else 0 := by
  classical
  rw [Fintype.card_congr (symplecticRennerEquivSum n), Fintype.card_sum, Fintype.card_sigma]
  congr 1
  rw [← Finset.sum_coe_sort (properAdmissibleSubsets n)]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  rw [Fintype.card_sigma, ← Finset.sum_coe_sort (properAdmissibleSubsets n)]
  refine Finset.sum_congr rfl fun R _ ↦ ?_
  by_cases hcard : D.1.card = R.1.card
  · simp only [hcard, ↓reduceIte]
    have hfe : Fintype.card D.1 = Fintype.card R.1 := by simpa [Fintype.card_coe] using hcard
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) (Fintype.equivOfCardEq hfe).symm),
      Fintype.card_perm, Fintype.card_coe, hcard]
  · simp only [hcard, ↓reduceIte, Fintype.card_eq_zero_iff]
    exact ⟨fun e ↦ hcard (by simpa [Fintype.card_coe] using Fintype.card_congr e)⟩

/-- Cardinality of `symplecticRennerMonoid 2` is `57`. -/
theorem card_symplecticRennerMonoid_two : Fintype.card (symplecticRennerMonoid 2) = 57 := by
  let L : List (Finset (Fin 4)) := [∅, {0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {1, 3}, {2, 3}]
  have hnd : L.Nodup := by decide
  have hL : properAdmissibleSubsets 2 = L.toFinset := by
    rw [properAdmissibleSubsets_eq_erase, admissibleSubsets_two_eq]; decide
  have hcards : L.map Finset.card = [0, 1, 1, 1, 1, 2, 2, 2, 2] := by decide
  have hsum :
      (∑ D ∈ L.toFinset, ∑ R ∈ L.toFinset, if D.card = R.card then (D.card)! else 0) =
        ((L.map Finset.card).map fun c ↦
          ((L.map Finset.card).map fun d ↦ if c = d then c ! else 0).sum).sum := by
    simp only [← List.sum_toFinset _ hnd, List.map_map, Function.comp_def]
  rw [card_symplecticRennerMonoid_eq, card_symplecticWeylSubgroup_two, hL, hsum, hcards]
  decide

end Papers.arxiv_2610_05396
