module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Bašić, "On uniquely colorable
   Cayley graphs", arXiv:2609.03184 (v1), https://arxiv.org/abs/2609.03184. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Perm.Fin
public import Papers.arxiv_2609_03184.Defs

/-!
# Uniquely Colorable Cayley Graphs over Nonabelian Groups

This module formalizes Section 4 of Milan Bašić, *"On uniquely colorable Cayley graphs"*,
`arXiv:2609.03184v1` (`arXiv:2609.03184`), under standard Lean axioms:

1. **Right-coset multipartite structure**: for any group `Γ` and subgroup `U ≤ Γ`, right cosets
   `rightCosetSet U d = U d` are independent sets in `cayleyComplSubgroup U = Cay(Γ, Γ \ U)`,
   distinct right cosets are completely joined, and `cayleyComplSubgroup U` is isomorphic to the
   complete multipartite graph over `Quotient (QuotientGroup.rightRel U)` (and, for finite `Γ`,
   to `SimpleGraph.completeEquipartiteGraph U.index (Nat.card U)`).
2. **Conjugate left-coset realization**: every right coset `U d` equals the left coset `d U_d` of
   `conjRightSubgroup U d = d⁻¹ U d`, invariant under `d ↦ u * d` (`u ∈ U`), with a right
   transversal representative `d` satisfying `conjRightSubgroup U d ≠ U` whenever `¬ U.Normal`.
3. **Unique colorability and Klotz–Sander Problem 2.4**: for finite `Γ` and non-normal `U ≤ Γ`,
   `cayleyComplSubgroup U` is uniquely `U.index`-colorable, its optimal color classes are
   `Set.range (rightCosetSet U)`, each color class has a unique left-coset subgroup, and `U` and
   some color class `U d` have distinct subgroups, resolving Klotz–Sander (2017) Problem 2.4.
4. **Normalizer characterization, `S_3` witness, and `S_3 × C_2` counterexample**: all pairs of
   distinct optimal color classes have distinct generating subgroups iff
   `Subgroup.normalizer (U : Set Γ) = U`, illustrated positively on `Equiv.Perm (Fin 3)`
   (`K_{2,2,2}`) and negatively on `Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)`.

## Main declarations

* `Papers.«arxiv-2609.03184».rightCosetSet`,
  `Papers.«arxiv-2609.03184».rightCosetSet_eq_op_smul`,
  `Papers.«arxiv-2609.03184».isIndepSet_rightCosetSet`,
  `Papers.«arxiv-2609.03184».cayleyComplSubgroup_adj_of_rightCosetSet_ne`,
  `Papers.«arxiv-2609.03184».cayleyComplSubgroupIsoCompleteMultipartite`,
  `Papers.«arxiv-2609.03184».nonempty_cayleyComplSubgroup_iso_completeEquipartiteGraph`
* `Papers.«arxiv-2609.03184».conjRightSubgroup`,
  `Papers.«arxiv-2609.03184».rightCosetSet_eq_leftCoset_conjRightSubgroup`,
  `Papers.«arxiv-2609.03184».isLeftCosetOf_rightCosetSet`,
  `Papers.«arxiv-2609.03184».conjRightSubgroup_mul_left`,
  `Papers.«arxiv-2609.03184».exists_conjRightSubgroup_ne_self_of_not_normal`
* `Papers.«arxiv-2609.03184».isUniquelyKColorable_cayleyComplSubgroup`,
  `Papers.«arxiv-2609.03184».colorClasses_cayleyComplSubgroup_eq`,
  `Papers.«arxiv-2609.03184».exists_nonabelian_uniquelyColorable_cayley_distinct_subgroups`
* `Papers.«arxiv-2609.03184».
  cayleyComplSubgroup_uniquelyColorable_and_distinct_leftCoset_subgroups`,
  `Papers.«arxiv-2609.03184».
  cayleyComplSubgroup_uniquelyColorable_and_distinct_leftCoset_subgroups_of_card_eq`
* `Papers.«arxiv-2609.03184».abelian_cayleyComplSubgroup_colorClasses_leftCoset_self`,
  `Papers.«arxiv-2609.03184».forall_colorClasses_pairwise_distinct_subgroups_iff_normalizer_eq`,
  `Papers.«arxiv-2609.03184».
  forall_colorClasses_pairwise_distinct_subgroups_of_card_eq_iff_normalizer_eq`,
  `Papers.«arxiv-2609.03184».infinite_nonabelian_uniquelyColorable_cayley_distinct_subgroups`,
  `Papers.«arxiv-2609.03184».forall_normal_of_card_lt_six`,
  `Papers.«arxiv-2609.03184».s3Swap01Subgroup`,
  `Papers.«arxiv-2609.03184».s3_cayleyComplSubgroup_witness`,
  `Papers.«arxiv-2609.03184».s3_smallest_nonabelian_cayley_witness`,
  `Papers.«arxiv-2609.03184».s3ProdZMod2_distinct_colorClasses_same_subgroup`,
  `Papers.«arxiv-2609.03184».not_forall_nonnormal_pairwise_distinct_leftCoset_subgroups`

## Source correspondence

Section 4 of `DML-Template.tex` (`arXiv:2609.03184v1`, lines
434–470): right-coset multipartite structure (`446–455`), conjugate left-coset rewriting
(`457–464`), abelian contrast (`436`), Theorem 4.1, Problem 2.4, and infinite symmetric-group
family (`436–442, 455–466`), and smallest nonabelian `S_3` example (`468`).

## Formalization notes

In `DML-Template.tex:441-442`, the theorem prose states *"its optimal color classes are left
cosets of strictly distinct subgroups"*, whereas the proof concludes (`DML-Template.tex:465`)
that *"at least two color classes (`C_1 = U` and `C_k = d_k U_{d_k}`) are left cosets of strictly
distinct subgroups"*. The existential form holds for every non-normal `U ≤ Γ` and resolves
Problem 2.4; pairwise distinctness across all optimal color classes holds iff
`Subgroup.normalizer (U : Set Γ) = U`, failing on `S_3 × C_2` with `U = ⟨(0 1)⟩ × ⊥`
(`s3ProdZMod2_distinct_colorClasses_same_subgroup`). See `Papers/arxiv-2609.03184/README.md`
under `## Formalization Notes`.
-/

public section

namespace Papers.arxiv_2609_03184

open scoped Pointwise

/-! ### 1. Right-Coset Multipartite Structure of `cayleyComplSubgroup` -/

section RightCosetMultipartite

variable {Γ : Type*} [Group Γ]

/-- The right coset `U d = MulOpposite.op d • (U : Set Γ)` of a subgroup `U ≤ Γ` with
representative `d : Γ`. -/
def rightCosetSet (U : Subgroup Γ) (d : Γ) : Set Γ :=
  MulOpposite.op d • (U : Set Γ)

/-- Definitional equality between `rightCosetSet` and Mathlib's pointwise right-coset
action `MulOpposite.op d • (U : Set Γ)`. -/
theorem rightCosetSet_eq_op_smul (U : Subgroup Γ) (d : Γ) :
    rightCosetSet U d = MulOpposite.op d • (U : Set Γ) := by
  rfl

/-- Expansion of `rightCosetSet` as the right-multiplication image `(· * d) '' U`. -/
theorem rightCosetSet_def (U : Subgroup Γ) (d : Γ) :
    rightCosetSet U d = (fun u : Γ ↦ u * d) '' (U : Set Γ) := by
  ext x
  rw [rightCosetSet_eq_op_smul, mem_rightCoset_iff]
  exact ⟨fun hx ↦ ⟨x * d⁻¹, hx, inv_mul_cancel_right x d⟩,
    fun ⟨u, hu, hux⟩ ↦ by rw [← hux, mul_inv_cancel_right]; exact hu⟩

/-- Membership characterization for `rightCosetSet U d`: `x ∈ U d ↔ x * d⁻¹ ∈ U`. -/
@[simp, grind =]
theorem mem_rightCosetSet_iff {U : Subgroup Γ} {d x : Γ} :
    x ∈ rightCosetSet U d ↔ x * d⁻¹ ∈ U := by
  rw [rightCosetSet_eq_op_smul, mem_rightCoset_iff, SetLike.mem_coe]

/-- Every element `d : Γ` belongs to its own right coset `rightCosetSet U d`. -/
theorem self_mem_rightCosetSet (U : Subgroup Γ) (d : Γ) : d ∈ rightCosetSet U d := by
  simp [U.one_mem]

/-- The right coset of `U` at `1 : Γ` is the underlying set `(U : Set Γ)`. -/
@[simp]
theorem rightCosetSet_one (U : Subgroup Γ) : rightCosetSet U 1 = (U : Set Γ) := by
  rw [rightCosetSet_eq_op_smul, rightCoset_one]

/-- Two right cosets `U d₁` and `U d₂` coincide if and only if `d₁ * d₂⁻¹ ∈ U`. -/
theorem rightCosetSet_eq_iff {U : Subgroup Γ} {d₁ d₂ : Γ} :
    rightCosetSet U d₁ = rightCosetSet U d₂ ↔ d₁ * d₂⁻¹ ∈ U := by
  refine ⟨fun h ↦ mem_rightCosetSet_iff.mp (h ▸ self_mem_rightCosetSet U d₁), fun hd ↦ ?_⟩
  ext x; simp only [mem_rightCosetSet_iff]
  have hmul : x * d₂⁻¹ = (x * d₁⁻¹) * (d₁ * d₂⁻¹) := by simp [mul_assoc]
  rw [hmul, U.mul_mem_cancel_right hd]

/-- Intra-coset independence: every right coset `rightCosetSet U d` is an independent set in
`cayleyComplSubgroup U`. -/
theorem isIndepSet_rightCosetSet (U : Subgroup Γ) (d : Γ) :
    (cayleyComplSubgroup U).IsIndepSet (rightCosetSet U d) := by
  intro x hx y hy _ hadj
  rw [rightCosetSet_def] at hx hy
  rcases hx with ⟨u₁, hu₁, rfl⟩; rcases hy with ⟨u₂, hu₂, rfl⟩
  apply cayleyComplSubgroup_adj.mp hadj
  have hcalc : (u₁ * d) * (u₂ * d)⁻¹ = u₁ * u₂⁻¹ := by
    rw [mul_inv_rev, mul_assoc, mul_inv_cancel_left]
  exact hcalc ▸ U.mul_mem hu₁ (U.inv_mem hu₂)

/-- Inter-coset completeness: every vertex of `rightCosetSet U d₁` is adjacent in
`cayleyComplSubgroup U` to every vertex of any distinct right coset `rightCosetSet U d₂`. -/
theorem cayleyComplSubgroup_adj_of_rightCosetSet_ne {U : Subgroup Γ} {d₁ d₂ : Γ}
    (hne : rightCosetSet U d₁ ≠ rightCosetSet U d₂) :
    ∀ x ∈ rightCosetSet U d₁, ∀ y ∈ rightCosetSet U d₂, (cayleyComplSubgroup U).Adj x y := by
  intro x hx y hy
  rw [cayleyComplSubgroup_adj]; intro hxy
  rw [rightCosetSet_def] at hx hy
  rcases hx with ⟨u₁, hu₁, rfl⟩; rcases hy with ⟨u₂, hu₂, rfl⟩
  have hd : d₁ * d₂⁻¹ = u₁⁻¹ * ((u₁ * d₁) * (u₂ * d₂)⁻¹) * u₂ := by simp [mul_inv_rev, mul_assoc]
  exact hne (rightCosetSet_eq_iff.mpr (hd ▸ U.mul_mem (U.mul_mem (U.inv_mem hu₁) hxy) hu₂))

private theorem quotient_rightRel_eq_iff_rightCosetSet_eq {U : Subgroup Γ} {x y : Γ} :
    Quotient.mk (QuotientGroup.rightRel U) x = Quotient.mk (QuotientGroup.rightRel U) y ↔
      rightCosetSet U x = rightCosetSet U y := by
  rw [Quotient.eq, QuotientGroup.rightRel_apply, rightCosetSet_eq_iff]
  have hinv : (x * y⁻¹)⁻¹ = y * x⁻¹ := by simp [mul_inv_rev]
  rw [← hinv, U.inv_mem_iff]

/-- Canonical graph isomorphism between `cayleyComplSubgroup U` and the complete multipartite
graph indexed by the right-coset quotient `Quotient (QuotientGroup.rightRel U)`. -/
def cayleyComplSubgroupIsoCompleteMultipartite (U : Subgroup Γ) :
    cayleyComplSubgroup U ≃g
      SimpleGraph.completeMultipartiteGraph
        (fun Q : Quotient (QuotientGroup.rightRel U) ↦
          {x : Γ // Quotient.mk (QuotientGroup.rightRel U) x = Q}) where
  toFun x := ⟨Quotient.mk (QuotientGroup.rightRel U) x, ⟨x, rfl⟩⟩
  invFun v := v.2.1
  left_inv _ := rfl
  right_inv := fun ⟨_, ⟨_, hx⟩⟩ ↦ by subst hx; rfl
  map_rel_iff' := by
    intro x y
    change Quotient.mk (QuotientGroup.rightRel U) x ≠ Quotient.mk (QuotientGroup.rightRel U) y ↔
      (cayleyComplSubgroup U).Adj x y
    rw [ne_eq, quotient_rightRel_eq_iff_rightCosetSet_eq]
    exact ⟨fun hne ↦ cayleyComplSubgroup_adj_of_rightCosetSet_ne hne
        x (self_mem_rightCosetSet U x) y (self_mem_rightCosetSet U y),
      fun hadj heq ↦ isIndepSet_rightCosetSet U x (self_mem_rightCosetSet U x)
        (heq ▸ self_mem_rightCosetSet U y) hadj.ne hadj⟩

/-- First projection of `cayleyComplSubgroupIsoCompleteMultipartite`. -/
@[simp]
theorem cayleyComplSubgroupIsoCompleteMultipartite_fst (U : Subgroup Γ) (x : Γ) :
    (cayleyComplSubgroupIsoCompleteMultipartite U x).1 =
      Quotient.mk (QuotientGroup.rightRel U) x := by rfl

private noncomputable def rightCosetFiberEquivSubgroup (U : Subgroup Γ)
    (Q : Quotient (QuotientGroup.rightRel U)) :
    {x : Γ // Quotient.mk (QuotientGroup.rightRel U) x = Q} ≃ U where
  toFun x := ⟨x.1 * Q.out⁻¹, by
    have hQ := x.2.trans (Quotient.out_eq Q).symm
    exact rightCosetSet_eq_iff.mp (quotient_rightRel_eq_iff_rightCosetSet_eq.mp hQ)⟩
  invFun u := ⟨(u : Γ) * Q.out, by
    refine (quotient_rightRel_eq_iff_rightCosetSet_eq.mpr ?_).trans (Quotient.out_eq Q)
    rw [rightCosetSet_eq_iff]; simp [mul_assoc, u.2]⟩
  left_inv x := Subtype.ext (inv_mul_cancel_right x.1 Q.out)
  right_inv u := Subtype.ext (mul_inv_cancel_right (u : Γ) Q.out)

/-- When `Γ` is finite, `cayleyComplSubgroup U` is isomorphic to the complete equipartite graph
`K_{n/k, ..., n/k}` (`SimpleGraph.completeEquipartiteGraph U.index (Nat.card U)`). -/
theorem nonempty_cayleyComplSubgroup_iso_completeEquipartiteGraph [Finite Γ] (U : Subgroup Γ) :
    Nonempty (cayleyComplSubgroup U ≃g
      SimpleGraph.completeEquipartiteGraph U.index (Nat.card U)) := by
  classical
  let _ : Fintype Γ := Fintype.ofFinite Γ
  have hcardQ : Fintype.card (Quotient (QuotientGroup.rightRel U)) = U.index := by
    rw [QuotientGroup.card_quotient_rightRel U]
    exact (Nat.card_eq_fintype_card (α := Γ ⧸ U)).symm
  let eQ : Quotient (QuotientGroup.rightRel U) ≃ Fin U.index := Fintype.equivFinOfCardEq hcardQ
  let eU : U ≃ Fin (Nat.card U) :=
    Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card (α := U)).symm
  let eF := fun Q ↦ (rightCosetFiberEquivSubgroup U Q).trans eU
  let eGraph :
      SimpleGraph.completeMultipartiteGraph
          (fun Q : Quotient (QuotientGroup.rightRel U) ↦
            {x : Γ // Quotient.mk (QuotientGroup.rightRel U) x = Q}) ≃g
        SimpleGraph.completeEquipartiteGraph U.index (Nat.card U) :=
    { toEquiv := ((Equiv.sigmaCongrRight eF).trans (Equiv.sigmaEquivProd _ _)).trans
        (Equiv.prodCongr eQ (Equiv.refl _))
      map_rel_iff' := by intro u v; exact eQ.injective.ne_iff }
  exact ⟨(cayleyComplSubgroupIsoCompleteMultipartite U).trans eGraph⟩

end RightCosetMultipartite

/-! ### 2. Rewriting Right Cosets as Left Cosets of Conjugate Subgroups -/

section ConjugateLeftCosets

variable {Γ : Type*} [Group Γ]

/-- The conjugate subgroup `U_d = d⁻¹ U d` attached to the right coset `U d`. -/
def conjRightSubgroup (U : Subgroup Γ) (d : Γ) : Subgroup Γ :=
  U.map (MulAut.conj d⁻¹).toMonoidHom

/-- Definitional expansion of `conjRightSubgroup`. -/
theorem conjRightSubgroup_def (U : Subgroup Γ) (d : Γ) :
    conjRightSubgroup U d = U.map (MulAut.conj d⁻¹).toMonoidHom := by rfl

/-- Membership characterization for `conjRightSubgroup U d`: `x ∈ d⁻¹ U d ↔ d * x * d⁻¹ ∈ U`. -/
@[simp, grind =]
theorem mem_conjRightSubgroup_iff {U : Subgroup Γ} {d x : Γ} :
    x ∈ conjRightSubgroup U d ↔ d * x * d⁻¹ ∈ U := by
  rw [conjRightSubgroup_def, Subgroup.mem_map]
  exact ⟨fun ⟨u, hu, hux⟩ ↦ hux ▸ by simpa [MulAut.conj_apply, mul_assoc] using hu,
    fun hx ↦ ⟨d * x * d⁻¹, hx, by simp [mul_assoc]⟩⟩

/-- Conjugating `U` by `1 : Γ` returns `U`. -/
@[simp]
theorem conjRightSubgroup_one (U : Subgroup Γ) : conjRightSubgroup U 1 = U := by ext x; simp

/-- Every right coset `U d` equals the left coset `d (d⁻¹ U d)` of `conjRightSubgroup U d`. -/
theorem rightCosetSet_eq_leftCoset_conjRightSubgroup (U : Subgroup Γ) (d : Γ) :
    rightCosetSet U d = (fun h : Γ ↦ d * h) '' (conjRightSubgroup U d : Set Γ) := by
  ext x
  simp only [mem_rightCosetSet_iff, Set.mem_image, SetLike.mem_coe, mem_conjRightSubgroup_iff]
  refine ⟨fun hx ↦ ⟨d⁻¹ * x, ?_, mul_inv_cancel_left d x⟩, fun ⟨h, hh, hdh⟩ ↦ ?_⟩
  · rwa [← mul_assoc, mul_inv_cancel, one_mul]
  · simpa [← hdh, mul_assoc] using hh

/-- Every right coset `rightCosetSet U d` is a left coset of `conjRightSubgroup U d`. -/
theorem isLeftCosetOf_rightCosetSet (U : Subgroup Γ) (d : Γ) :
    IsLeftCosetOf (rightCosetSet U d) (conjRightSubgroup U d) := by
  rw [isLeftCosetOf_iff]; exact ⟨d, rightCosetSet_eq_leftCoset_conjRightSubgroup U d⟩

/-- Every subgroup `U` (viewed as a subset `(U : Set Γ)`) is a left coset of itself. -/
theorem isLeftCosetOf_self (U : Subgroup Γ) : IsLeftCosetOf (U : Set Γ) U := by
  simpa using isLeftCosetOf_rightCosetSet U 1

/-- `rightCosetSet U d` is a left coset of `H` if and only if `H = conjRightSubgroup U d`. -/
theorem isLeftCosetOf_rightCosetSet_iff {U : Subgroup Γ} {d : Γ} {H : Subgroup Γ} :
    IsLeftCosetOf (rightCosetSet U d) H ↔ H = conjRightSubgroup U d :=
  ⟨fun h ↦ eq_of_isLeftCosetOf h (isLeftCosetOf_rightCosetSet U d),
    fun h ↦ h ▸ isLeftCosetOf_rightCosetSet U d⟩

/-- Multiplying the representative `d` on the left by `u ∈ U` preserves `conjRightSubgroup U d`:
`(u d)⁻¹ U (u d) = d⁻¹ (u⁻¹ U u) d = d⁻¹ U d`. -/
theorem conjRightSubgroup_mul_left {U : Subgroup Γ} {u : Γ} (hu : u ∈ U) (d : Γ) :
    conjRightSubgroup U (u * d) = conjRightSubgroup U d := by
  ext x; simp only [mem_conjRightSubgroup_iff]
  have hcalc : (u * d) * x * (u * d)⁻¹ = u * (d * x * d⁻¹) * u⁻¹ := by simp [mul_inv_rev, mul_assoc]
  rw [hcalc, U.mul_mem_cancel_right (U.inv_mem hu), U.mul_mem_cancel_left hu]

/-- Two conjugate subgroups `conjRightSubgroup U d₁` and `conjRightSubgroup U d₂` coincide if and
only if `d₁ * d₂⁻¹ ∈ Subgroup.normalizer (U : Set Γ)`. -/
theorem conjRightSubgroup_eq_iff_mem_normalizer {U : Subgroup Γ} {d₁ d₂ : Γ} :
    conjRightSubgroup U d₁ = conjRightSubgroup U d₂ ↔
      d₁ * d₂⁻¹ ∈ Subgroup.normalizer (U : Set Γ) := by
  rw [Subgroup.ext_iff, Subgroup.mem_normalizer_iff]
  simp only [mem_conjRightSubgroup_iff]
  constructor
  · intro h x
    specialize h (d₂⁻¹ * x * d₂)
    have hd₂ : d₂ * (d₂⁻¹ * x * d₂) * d₂⁻¹ = x := by simp [mul_assoc]
    have hd₁ : d₁ * (d₂⁻¹ * x * d₂) * d₁⁻¹ = (d₁ * d₂⁻¹) * x * (d₁ * d₂⁻¹)⁻¹ := by
      simp [mul_inv_rev, mul_assoc]
    rw [hd₁, hd₂] at h; exact h.symm
  · intro h x
    specialize h (d₂ * x * d₂⁻¹)
    have hd₁ : (d₁ * d₂⁻¹) * (d₂ * x * d₂⁻¹) * (d₁ * d₂⁻¹)⁻¹ = d₁ * x * d₁⁻¹ := by
      simp [mul_inv_rev, mul_assoc]
    rw [hd₁] at h; exact h.symm

/-- If `U` is not a normal subgroup of `Γ`, then `Γ` is nonabelian. -/
theorem exists_mul_ne_of_not_normal {U : Subgroup Γ} (hU : ¬ U.Normal) :
    ∃ a b : Γ, a * b ≠ b * a := by
  by_contra hcomm; push Not at hcomm
  refine hU ⟨fun n hn g ↦ ?_⟩
  have hgn : g * n * g⁻¹ = n := by rw [hcomm g n, mul_assoc, mul_inv_cancel, mul_one]
  rwa [hgn]

/-- If `U` is not a normal subgroup of `Γ`, there exists a right-transversal representative
`d = Q.out` (`Q : Quotient (QuotientGroup.rightRel U)`) such that `conjRightSubgroup U d ≠ U`. -/
theorem exists_conjRightSubgroup_ne_self_of_not_normal {U : Subgroup Γ} (hU : ¬ U.Normal) :
    ∃ d : Γ, conjRightSubgroup U d ≠ U := by
  have hex : ∃ g : Γ, conjRightSubgroup U g ≠ U := by
    by_contra hall; push Not at hall
    exact hU ⟨fun n hn g ↦ mem_conjRightSubgroup_iff.mp ((hall g).symm ▸ hn)⟩
  obtain ⟨g, hg⟩ := hex
  let Q : Quotient (QuotientGroup.rightRel U) := Quotient.mk (QuotientGroup.rightRel U) g
  have hQg : Quotient.mk (QuotientGroup.rightRel U) g =
      Quotient.mk (QuotientGroup.rightRel U) Q.out := (Quotient.out_eq Q).symm
  have hu : g * Q.out⁻¹ ∈ U :=
    rightCosetSet_eq_iff.mp (quotient_rightRel_eq_iff_rightCosetSet_eq.mp hQg)
  refine ⟨Q.out, fun heq ↦ hg ?_⟩
  rw [← inv_mul_cancel_right g Q.out, conjRightSubgroup_mul_left hu Q.out, heq]

end ConjugateLeftCosets

/-! ### 3. Unique Colorability of `cayleyComplSubgroup` and Klotz–Sander Problem 2.4 -/

section UniqueColorabilityAndMainTheorem

variable {Γ : Type*} [Group Γ]

private instance instNonemptyRightCosetFiber (U : Subgroup Γ)
    (Q : Quotient (QuotientGroup.rightRel U)) :
    Nonempty {x : Γ // Quotient.mk (QuotientGroup.rightRel U) x = Q} :=
  ⟨⟨Q.out, Quotient.out_eq Q⟩⟩

/-- For any finite group `Γ` and subgroup `U ≤ Γ`, `cayleyComplSubgroup U` is uniquely
`U.index`-colorable. -/
theorem isUniquelyKColorable_cayleyComplSubgroup [Finite Γ] (U : Subgroup Γ) :
    (cayleyComplSubgroup U).IsUniquelyKColorable U.index := by
  classical
  let _ : Fintype Γ := Fintype.ofFinite Γ
  have hcard : Fintype.card (Quotient (QuotientGroup.rightRel U)) = U.index := by
    rw [QuotientGroup.card_quotient_rightRel U]
    exact (Nat.card_eq_fintype_card (α := Γ ⧸ U)).symm
  rw [(cayleyComplSubgroupIsoCompleteMultipartite U).isUniquelyKColorable_iff, ← hcard]
  exact SimpleGraph.completeMultipartiteGraph.isUniquelyKColorable _

/-- For any finite group `Γ` and subgroup `U ≤ Γ`, `cayleyComplSubgroup U` is uniquely
colorable. -/
theorem isUniquelyColorable_cayleyComplSubgroup [Finite Γ] (U : Subgroup Γ) :
    (cayleyComplSubgroup U).IsUniquelyColorable :=
  (isUniquelyKColorable_cayleyComplSubgroup U).isUniquelyColorable

/-- For any finite group `Γ` and subgroup `U ≤ Γ`, the chromatic number of
`cayleyComplSubgroup U` equals `U.index`. -/
theorem chromaticNumber_cayleyComplSubgroup [Finite Γ] (U : Subgroup Γ) :
    (cayleyComplSubgroup U).chromaticNumber = U.index :=
  (isUniquelyKColorable_cayleyComplSubgroup U).chromaticNumber_eq

/-- For any finite group `Γ`, subgroup `U ≤ Γ`, and finite color type `α` of cardinality
`U.index`, every proper `α`-coloring of `cayleyComplSubgroup U` has the right cosets
`Set.range (rightCosetSet U)` as its color classes. -/
theorem colorClasses_cayleyComplSubgroup_eq_of_card_eq [Finite Γ] (U : Subgroup Γ)
    {α : Type*} [Fintype α] (hα : Fintype.card α = U.index)
    (C : (cayleyComplSubgroup U).Coloring α) :
    C.colorClasses = Set.range (rightCosetSet U) := by
  classical
  let _ : Fintype Γ := Fintype.ofFinite Γ
  let e := cayleyComplSubgroupIsoCompleteMultipartite U
  let C' := C.comap e.symm.toHom
  have hCC' : C'.comap e.toHom = C := RelHom.ext fun x ↦ congrArg C (e.symm_apply_apply x)
  have hcard : Fintype.card (Quotient (QuotientGroup.rightRel U)) = U.index := by
    rw [QuotientGroup.card_quotient_rightRel U]
    exact (Nat.card_eq_fintype_card (α := Γ ⧸ U)).symm
  rw [← hCC', e.colorClasses_comap C',
    SimpleGraph.completeMultipartiteGraph.colorClasses_eq _ (hα.trans hcard.symm) C']
  ext K; simp only [Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨Q, rfl⟩, rfl⟩
    induction Q using Quotient.inductionOn with
    | h d =>
      refine ⟨d, ?_⟩
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred, e,
        cayleyComplSubgroupIsoCompleteMultipartite_fst,
        quotient_rightRel_eq_iff_rightCosetSet_eq, rightCosetSet_eq_iff, mem_rightCosetSet_iff]
  · rintro ⟨d, rfl⟩
    refine ⟨_, ⟨Quotient.mk (QuotientGroup.rightRel U) d, rfl⟩, ?_⟩
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred, e,
      cayleyComplSubgroupIsoCompleteMultipartite_fst,
      quotient_rightRel_eq_iff_rightCosetSet_eq, rightCosetSet_eq_iff, mem_rightCosetSet_iff]

/-- Every optimal `Fin U.index`-coloring of `cayleyComplSubgroup U` has the right cosets
`Set.range (rightCosetSet U)` as its color classes. -/
theorem colorClasses_cayleyComplSubgroup_eq [Finite Γ] (U : Subgroup Γ)
    (C : (cayleyComplSubgroup U).Coloring (Fin U.index)) :
    C.colorClasses = Set.range (rightCosetSet U) :=
  colorClasses_cayleyComplSubgroup_eq_of_card_eq U (Fintype.card_fin U.index) C

/-- For any finite group `Γ` and non-normal subgroup `U ≤ Γ`, `cayleyComplSubgroup U` is
uniquely `U.index`-colorable (and uniquely colorable), every optimal color class is a left coset
of a unique subgroup, `(U : Set Γ)` is an optimal color class with generating subgroup `U`, and
there exists a second optimal color class whose generating left-coset subgroup is strictly
distinct from `U`. -/
theorem cayleyComplSubgroup_uniquelyColorable_and_distinct_leftCoset_subgroups [Finite Γ]
    (U : Subgroup Γ) (hU : ¬ U.Normal) :
    (cayleyComplSubgroup U).IsUniquelyKColorable U.index ∧
      (cayleyComplSubgroup U).IsUniquelyColorable ∧
      ∀ C : (cayleyComplSubgroup U).Coloring (Fin U.index),
        (∀ K ∈ C.colorClasses, ∃! H : Subgroup Γ, IsLeftCosetOf K H) ∧
        (U : Set Γ) ∈ C.colorClasses ∧
        IsLeftCosetOf (U : Set Γ) U ∧
        ∃ K ∈ C.colorClasses, ∃ H : Subgroup Γ, IsLeftCosetOf K H ∧ H ≠ U := by
  refine ⟨isUniquelyKColorable_cayleyComplSubgroup U,
    isUniquelyColorable_cayleyComplSubgroup U, fun C ↦ ?_⟩
  have hclasses : C.colorClasses = Set.range (rightCosetSet U) :=
    colorClasses_cayleyComplSubgroup_eq U C
  refine ⟨?_, ?_, isLeftCosetOf_self U, ?_⟩
  · intro K hK
    rw [hclasses] at hK; rcases hK with ⟨d, rfl⟩
    exact ⟨conjRightSubgroup U d, isLeftCosetOf_rightCosetSet U d,
      fun H hH ↦ isLeftCosetOf_rightCosetSet_iff.mp hH⟩
  · rw [hclasses]; exact ⟨1, rightCosetSet_one U⟩
  · obtain ⟨d, hd⟩ := exists_conjRightSubgroup_ne_self_of_not_normal hU
    refine ⟨rightCosetSet U d, ?_, conjRightSubgroup U d, isLeftCosetOf_rightCosetSet U d, hd⟩
    rw [hclasses]; exact ⟨d, rfl⟩

/-- Arbitrary finite color-type form of the Section 4 theorem: for any finite group `Γ`,
non-normal subgroup `U ≤ Γ`, and optimal coloring `C` of `cayleyComplSubgroup U` by any finite
color type `α` with `Fintype.card α = U.index`, every color class of `C` is a left coset of a
unique subgroup, `(U : Set Γ)` is a color class with subgroup `U`, and some color class has
left-coset subgroup distinct from `U`. -/
theorem cayleyComplSubgroup_uniquelyColorable_and_distinct_leftCoset_subgroups_of_card_eq
    [Finite Γ] (U : Subgroup Γ) (hU : ¬ U.Normal)
    {α : Type*} [Fintype α] (hα : Fintype.card α = U.index)
    (C : (cayleyComplSubgroup U).Coloring α) :
    (∀ K ∈ C.colorClasses, ∃! H : Subgroup Γ, IsLeftCosetOf K H) ∧
    (U : Set Γ) ∈ C.colorClasses ∧
    IsLeftCosetOf (U : Set Γ) U ∧
    ∃ K ∈ C.colorClasses, ∃ H : Subgroup Γ, IsLeftCosetOf K H ∧ H ≠ U := by
  have hclasses : C.colorClasses = Set.range (rightCosetSet U) :=
    colorClasses_cayleyComplSubgroup_eq_of_card_eq U hα C
  refine ⟨?_, ?_, isLeftCosetOf_self U, ?_⟩
  · intro K hK
    rw [hclasses] at hK; rcases hK with ⟨d, rfl⟩
    exact ⟨conjRightSubgroup U d, isLeftCosetOf_rightCosetSet U d,
      fun H hH ↦ isLeftCosetOf_rightCosetSet_iff.mp hH⟩
  · rw [hclasses]; exact ⟨1, rightCosetSet_one U⟩
  · obtain ⟨d, hd⟩ := exists_conjRightSubgroup_ne_self_of_not_normal hU
    refine ⟨rightCosetSet U d, ?_, conjRightSubgroup U d, isLeftCosetOf_rightCosetSet U d, hd⟩
    rw [hclasses]; exact ⟨d, rfl⟩

end UniqueColorabilityAndMainTheorem

/-! ### 4. Abelian Contrast, Normalizer Characterization, `S_3` Witness, and `S_3 × C_2` -/

section NormalizerAndExamples

/-- Abelian contrast (`DML-Template.tex:436`): in any finite abelian group `Γ`, every subgroup
`U ≤ Γ` is normal, every conjugate subgroup `conjRightSubgroup U d` equals `U`, and every
color class of every optimal coloring of `cayleyComplSubgroup U` is a left coset of `U`. -/
theorem abelian_cayleyComplSubgroup_colorClasses_leftCoset_self
    {Γ : Type*} [CommGroup Γ] [Finite Γ] (U : Subgroup Γ) :
    U.Normal ∧ (∀ d : Γ, conjRightSubgroup U d = U) ∧
      ∀ C : (cayleyComplSubgroup U).Coloring (Fin U.index),
        ∀ K ∈ C.colorClasses, IsLeftCosetOf K U := by
  have hconj : ∀ d : Γ, conjRightSubgroup U d = U := by
    intro d
    have h1 : conjRightSubgroup U d = conjRightSubgroup U 1 := by
      rw [conjRightSubgroup_eq_iff_mem_normalizer, CommGroup.normalizer_eq_top]
      exact Subgroup.mem_top _
    exact h1.trans (conjRightSubgroup_one U)
  refine ⟨Subgroup.normal_of_isMulCommutative U, hconj, fun C K hK ↦ ?_⟩
  rw [colorClasses_cayleyComplSubgroup_eq U C] at hK
  rcases hK with ⟨d, rfl⟩
  exact isLeftCosetOf_rightCosetSet_iff.mpr (hconj d).symm

/-- For a finite group `Γ`, subgroup `U ≤ Γ`, and optimal coloring `C` of
`cayleyComplSubgroup U`, every pair of distinct color classes in `C.colorClasses` are left cosets
of distinct subgroups if and only if `Subgroup.normalizer (U : Set Γ) = U`. -/
theorem colorClasses_pairwise_distinct_subgroups_iff_normalizer_eq {Γ : Type*} [Group Γ]
    [Finite Γ] (U : Subgroup Γ) (C : (cayleyComplSubgroup U).Coloring (Fin U.index)) :
    (∀ K₁ ∈ C.colorClasses, ∀ K₂ ∈ C.colorClasses, K₁ ≠ K₂ →
      ∀ H₁ H₂ : Subgroup Γ, IsLeftCosetOf K₁ H₁ → IsLeftCosetOf K₂ H₂ → H₁ ≠ H₂) ↔
      Subgroup.normalizer (U : Set Γ) = U := by
  rw [colorClasses_cayleyComplSubgroup_eq U C]
  constructor
  · intro hpair
    refine le_antisymm (fun g hg ↦ ?_) Subgroup.le_normalizer
    by_contra hgU
    have hK_ne : rightCosetSet U g ≠ rightCosetSet U 1 := by
      rwa [ne_eq, rightCosetSet_eq_iff, inv_one, mul_one]
    have hH_eq : conjRightSubgroup U g = conjRightSubgroup U 1 := by
      rwa [conjRightSubgroup_eq_iff_mem_normalizer, inv_one, mul_one]
    exact hpair (rightCosetSet U g) ⟨g, rfl⟩ (rightCosetSet U 1) ⟨1, rfl⟩ hK_ne
      (conjRightSubgroup U g) (conjRightSubgroup U 1)
      (isLeftCosetOf_rightCosetSet U g) (isLeftCosetOf_rightCosetSet U 1) hH_eq
  · intro hnorm K₁ hK₁ K₂ hK₂ hK_ne H₁ H₂ hH₁ hH₂ hH_eq
    rcases hK₁ with ⟨d₁, rfl⟩; rcases hK₂ with ⟨d₂, rfl⟩
    rw [isLeftCosetOf_rightCosetSet_iff.mp hH₁, isLeftCosetOf_rightCosetSet_iff.mp hH₂] at hH_eq
    have hmem : d₁ * d₂⁻¹ ∈ U := hnorm ▸ conjRightSubgroup_eq_iff_mem_normalizer.mp hH_eq
    exact hK_ne (rightCosetSet_eq_iff.mpr hmem)

/-- Across all optimal `Fin U.index`-colorings of `cayleyComplSubgroup U`, distinct color classes
have distinct left-coset generating subgroups if and only if
`Subgroup.normalizer (U : Set Γ) = U`. -/
theorem forall_colorClasses_pairwise_distinct_subgroups_iff_normalizer_eq {Γ : Type*} [Group Γ]
    [Finite Γ] (U : Subgroup Γ) :
    (∀ C : (cayleyComplSubgroup U).Coloring (Fin U.index),
      ∀ K₁ ∈ C.colorClasses, ∀ K₂ ∈ C.colorClasses, K₁ ≠ K₂ →
        ∀ H₁ H₂ : Subgroup Γ, IsLeftCosetOf K₁ H₁ → IsLeftCosetOf K₂ H₂ → H₁ ≠ H₂) ↔
      Subgroup.normalizer (U : Set Γ) = U := by
  obtain ⟨C₀⟩ := (isUniquelyKColorable_cayleyComplSubgroup U).colorable
  exact ⟨fun h ↦ (colorClasses_pairwise_distinct_subgroups_iff_normalizer_eq U C₀).mp (h C₀),
    fun hnorm C ↦ (colorClasses_pairwise_distinct_subgroups_iff_normalizer_eq U C).mpr hnorm⟩

private theorem colorClasses_pairwise_distinct_subgroups_of_card_eq_iff_normalizer_eq
    {Γ : Type*} [Group Γ] [Finite Γ] (U : Subgroup Γ)
    {α : Type*} [Fintype α] (hα : Fintype.card α = U.index)
    (C : (cayleyComplSubgroup U).Coloring α) :
    (∀ K₁ ∈ C.colorClasses, ∀ K₂ ∈ C.colorClasses, K₁ ≠ K₂ →
      ∀ H₁ H₂ : Subgroup Γ, IsLeftCosetOf K₁ H₁ → IsLeftCosetOf K₂ H₂ → H₁ ≠ H₂) ↔
      Subgroup.normalizer (U : Set Γ) = U := by
  rw [colorClasses_cayleyComplSubgroup_eq_of_card_eq U hα C]
  constructor
  · intro hpair
    refine le_antisymm (fun g hg ↦ ?_) Subgroup.le_normalizer
    by_contra hgU
    have hK_ne : rightCosetSet U g ≠ rightCosetSet U 1 := by
      rwa [ne_eq, rightCosetSet_eq_iff, inv_one, mul_one]
    have hH_eq : conjRightSubgroup U g = conjRightSubgroup U 1 := by
      rwa [conjRightSubgroup_eq_iff_mem_normalizer, inv_one, mul_one]
    exact hpair (rightCosetSet U g) ⟨g, rfl⟩ (rightCosetSet U 1) ⟨1, rfl⟩ hK_ne
      (conjRightSubgroup U g) (conjRightSubgroup U 1)
      (isLeftCosetOf_rightCosetSet U g) (isLeftCosetOf_rightCosetSet U 1) hH_eq
  · intro hnorm K₁ hK₁ K₂ hK₂ hK_ne H₁ H₂ hH₁ hH₂ hH_eq
    rcases hK₁ with ⟨d₁, rfl⟩; rcases hK₂ with ⟨d₂, rfl⟩
    rw [isLeftCosetOf_rightCosetSet_iff.mp hH₁, isLeftCosetOf_rightCosetSet_iff.mp hH₂] at hH_eq
    have hmem : d₁ * d₂⁻¹ ∈ U := hnorm ▸ conjRightSubgroup_eq_iff_mem_normalizer.mp hH_eq
    exact hK_ne (rightCosetSet_eq_iff.mpr hmem)

/-- Across all optimal `α`-colorings of `cayleyComplSubgroup U` for any finite color type `α`
with `Fintype.card α = U.index`, distinct color classes have distinct left-coset generating
subgroups if and only if `Subgroup.normalizer (U : Set Γ) = U`. -/
theorem forall_colorClasses_pairwise_distinct_subgroups_of_card_eq_iff_normalizer_eq
    {Γ : Type*} [Group Γ] [Finite Γ] (U : Subgroup Γ)
    {α : Type*} [Fintype α] (hα : Fintype.card α = U.index) :
    (∀ C : (cayleyComplSubgroup U).Coloring α,
      ∀ K₁ ∈ C.colorClasses, ∀ K₂ ∈ C.colorClasses, K₁ ≠ K₂ →
        ∀ H₁ H₂ : Subgroup Γ, IsLeftCosetOf K₁ H₁ → IsLeftCosetOf K₂ H₂ → H₁ ≠ H₂) ↔
      Subgroup.normalizer (U : Set Γ) = U := by
  obtain ⟨C₀⟩ := (isUniquelyKColorable_cayleyComplSubgroup U).colorable
  let e : α ≃ Fin U.index := Fintype.equivFinOfCardEq hα
  let Cα : (cayleyComplSubgroup U).Coloring α :=
    SimpleGraph.Coloring.mk (fun x ↦ e.symm (C₀ x))
      (fun hadj ↦ e.symm.injective.ne (C₀.valid hadj))
  exact ⟨fun h ↦
      (colorClasses_pairwise_distinct_subgroups_of_card_eq_iff_normalizer_eq U hα Cα).mp (h Cα),
    fun hnorm C ↦
      (colorClasses_pairwise_distinct_subgroups_of_card_eq_iff_normalizer_eq U hα C).mpr hnorm⟩

private theorem mem_closure_singleton_of_mul_self_eq_one {G : Type*} [Group G] {t x : G}
    (ht : t * t = 1) : x ∈ Subgroup.closure ({t} : Set G) ↔ x = 1 ∨ x = t := by
  let H : Subgroup G :=
    { carrier := {1, t}
      one_mem' := Or.inl rfl
      mul_mem' := fun {a b} ha hb ↦ by
        rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb]
        · exact Or.inl (mul_one 1)
        · exact Or.inr (one_mul t)
        · exact Or.inr (mul_one t)
        · exact Or.inl ht
      inv_mem' := fun {a} ha ↦ by
        rcases ha with ha | ha <;> rw [ha]
        · exact Or.inl inv_one
        · exact Or.inr (inv_eq_of_mul_eq_one_right ht) }
  have hle : Subgroup.closure ({t} : Set G) ≤ H :=
    (Subgroup.closure_le H).mpr (Set.singleton_subset_iff.mpr (Or.inr rfl))
  refine ⟨fun hx ↦ hle hx, fun hx ↦ ?_⟩
  rcases hx with hx | hx <;> rw [hx]
  · exact Subgroup.one_mem _
  · exact Subgroup.subset_closure (Set.mem_singleton t)

private theorem not_normal_perm_swap01 (m : ℕ) :
    ¬ (Subgroup.closure
      ({Equiv.swap (⟨0, by omega⟩ : Fin (m + 3)) ⟨1, by omega⟩} :
        Set (Equiv.Perm (Fin (m + 3))))).Normal := by
  intro hN
  let t₀₁ : Equiv.Perm (Fin (m + 3)) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  let t₁₂ : Equiv.Perm (Fin (m + 3)) := Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩
  have hconj := hN.conj_mem t₀₁ (Subgroup.subset_closure (Set.mem_singleton t₀₁)) t₁₂
  rw [mem_closure_singleton_of_mul_self_eq_one (Equiv.swap_mul_self _ _)] at hconj
  have ht₁₂_inv : t₁₂⁻¹ = t₁₂ := Equiv.symm_swap _ _
  have ht₁₂0 : t₁₂ ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
    Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  have ht₀₁0 : t₀₁ ⟨0, by omega⟩ = ⟨1, by omega⟩ := Equiv.swap_apply_left _ _
  have ht₁₂1 : t₁₂ ⟨1, by omega⟩ = ⟨2, by omega⟩ := Equiv.swap_apply_left _ _
  have hval : (t₁₂ * t₀₁ * t₁₂⁻¹) ⟨0, by omega⟩ = ⟨2, by omega⟩ := by
    rw [ht₁₂_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ht₁₂0, ht₀₁0, ht₁₂1]
  rcases hconj with h1 | h2
  · have h0 := congrArg (fun σ : Equiv.Perm (Fin (m + 3)) ↦ σ ⟨0, by omega⟩) h1
    rw [hval, Equiv.Perm.one_apply, Fin.ext_iff] at h0
    dsimp only at h0; omega
  · have h0 := congrArg (fun σ : Equiv.Perm (Fin (m + 3)) ↦ σ ⟨0, by omega⟩) h2
    rw [hval, ht₀₁0, Fin.ext_iff] at h0
    dsimp only at h0; omega

/-- Infinite family of pairwise non-isomorphic uniquely colorable Cayley graphs over finite
nonabelian symmetric groups `S_{m+3} = Equiv.Perm (Fin (m + 3))` (`m : ℕ`) with non-normal
transposition subgroups `U_m = ⟨(0 1)⟩`, where every optimal coloring has left-coset color
classes with at least two strictly distinct generating subgroups. -/
theorem infinite_nonabelian_uniquelyColorable_cayley_distinct_subgroups :
    let U : ∀ m : ℕ, Subgroup (Equiv.Perm (Fin (m + 3))) := fun m ↦
      Subgroup.closure {Equiv.swap (⟨0, by omega⟩ : Fin (m + 3)) ⟨1, by omega⟩}
    (∀ m : ℕ,
      (∃ a b : Equiv.Perm (Fin (m + 3)), a * b ≠ b * a) ∧
      ¬ (U m).Normal ∧
      (cayleyComplSubgroup (U m)).IsUniquelyKColorable (U m).index ∧
      (cayleyComplSubgroup (U m)).IsUniquelyColorable ∧
      ∀ C : (cayleyComplSubgroup (U m)).Coloring (Fin (U m).index),
        (∀ K ∈ C.colorClasses, ∃! H : Subgroup (Equiv.Perm (Fin (m + 3))), IsLeftCosetOf K H) ∧
        ((U m : Set (Equiv.Perm (Fin (m + 3)))) ∈ C.colorClasses) ∧
        IsLeftCosetOf (U m : Set (Equiv.Perm (Fin (m + 3)))) (U m) ∧
        ∃ K ∈ C.colorClasses,
          ∃ H : Subgroup (Equiv.Perm (Fin (m + 3))), IsLeftCosetOf K H ∧ H ≠ U m) ∧
    (∀ m₁ m₂ : ℕ, m₁ ≠ m₂ →
      IsEmpty (cayleyComplSubgroup (U m₁) ≃g cayleyComplSubgroup (U m₂))) := by
  dsimp only
  refine ⟨fun m ↦ ?_, fun m₁ m₂ hne ↦ ?_⟩
  · have hnot_norm := not_normal_perm_swap01 m
    obtain ⟨huk, huc, hmain⟩ :=
      cayleyComplSubgroup_uniquelyColorable_and_distinct_leftCoset_subgroups _ hnot_norm
    exact ⟨exists_mul_ne_of_not_normal hnot_norm, hnot_norm, huk, huc, hmain⟩
  · refine ⟨fun e ↦ hne ?_⟩
    have hcard : Fintype.card (Equiv.Perm (Fin (m₁ + 3))) =
        Fintype.card (Equiv.Perm (Fin (m₂ + 3))) := Fintype.card_congr e.toEquiv
    simp only [Fintype.card_perm, Fintype.card_fin] at hcard
    rcases Nat.lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · exact absurd hcard ((Nat.factorial_lt (by omega : 0 < m₁ + 3)).mpr (by omega)).ne
    · rfl
    · exact absurd hcard.symm ((Nat.factorial_lt (by omega : 0 < m₂ + 3)).mpr (by omega)).ne

private theorem comm_of_card_lt_six {G : Type*} [Group G] [Fintype G]
    (hcard : Fintype.card G < 6) (a b : G) : a * b = b * a := by
  have hpos : 0 < Fintype.card G := Fintype.card_pos
  match hn : Fintype.card G with
  | 0 => omega
  | 1 =>
    have : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact Subsingleton.elim (a * b) (b * a)
  | 2 =>
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : IsCyclic G := isCyclic_of_prime_card (Nat.card_eq_fintype_card.trans hn)
    let _ := IsCyclic.commGroup (α := G)
    exact mul_comm a b
  | 3 =>
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have : IsCyclic G := isCyclic_of_prime_card (Nat.card_eq_fintype_card.trans hn)
    let _ := IsCyclic.commGroup (α := G)
    exact mul_comm a b
  | 4 =>
    by_cases hex4 : ∃ g : G, orderOf g = 4
    · obtain ⟨g, hg⟩ := hex4
      have hcyc : IsCyclic G :=
        isCyclic_iff_exists_orderOf_eq_natCard.mpr ⟨g,
          hg.trans (Nat.card_eq_fintype_card.trans hn).symm⟩
      let _ := IsCyclic.commGroup (α := G)
      exact mul_comm a b
    · have hsq : ∀ g : G, g * g = 1 := by
        intro g
        have hdvd : orderOf g ∣ 4 := hn ▸ orderOf_dvd_card
        have hle : orderOf g ≤ 4 := Nat.le_of_dvd (by decide) hdvd
        match ho : orderOf g with
        | 0 => exact absurd ho (orderOf_pos g).ne'
        | 1 =>
          have hg1 : g = 1 := orderOf_eq_one_iff.mp ho
          simp [hg1]
        | 2 =>
          have hpow : g ^ 2 = 1 := ho ▸ pow_orderOf_eq_one g
          simpa [sq] using hpow
        | 3 =>
          rw [ho] at hdvd
          exact absurd hdvd (by decide)
        | 4 => exact absurd ⟨g, ho⟩ hex4
        | k + 5 => omega
      have hinv : ∀ g : G, g⁻¹ = g := fun g ↦ inv_eq_of_mul_eq_one_right (hsq g)
      calc a * b = (a * b)⁻¹ := (hinv (a * b)).symm
        _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
        _ = b * a := by rw [hinv b, hinv a]
  | 5 =>
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    have : IsCyclic G := isCyclic_of_prime_card (Nat.card_eq_fintype_card.trans hn)
    let _ := IsCyclic.commGroup (α := G)
    exact mul_comm a b
  | k + 6 => omega

/-- Every subgroup of a finite group of order strictly less than `6` is normal (since all groups
of orders `1, 2, 3, 4, 5` are abelian). -/
theorem forall_normal_of_card_lt_six (G : Type*) [Group G] [Fintype G]
    (hcard : Fintype.card G < 6) (H : Subgroup G) : H.Normal := by
  refine ⟨fun n hn g ↦ ?_⟩
  have hgn : g * n * g⁻¹ = n := by
    rw [comm_of_card_lt_six hcard g n, mul_assoc, mul_inv_cancel, mul_one]
  rwa [hgn]

private abbrev s3Swap (i j : Fin 3) : Subgroup (Equiv.Perm (Fin 3)) :=
  Subgroup.closure {Equiv.swap i j}

/-- The order-`2` transposition subgroup `U = ⟨(0 1)⟩ = {1, (0 1)}` of `Equiv.Perm (Fin 3)`. -/
def s3Swap01Subgroup : Subgroup (Equiv.Perm (Fin 3)) := s3Swap 0 1

/-- Definitional expansion of `s3Swap01Subgroup`. -/
theorem s3Swap01Subgroup_def :
    s3Swap01Subgroup = Subgroup.closure {Equiv.swap (0 : Fin 3) 1} := by rfl

/-- Membership in `s3Swap01Subgroup`: `σ ∈ ⟨(0 1)⟩ ↔ σ = 1 ∨ σ = (0 1)`. -/
@[simp, grind =]
theorem mem_s3Swap01Subgroup_iff {σ : Equiv.Perm (Fin 3)} :
    σ ∈ s3Swap01Subgroup ↔ σ = 1 ∨ σ = Equiv.swap (0 : Fin 3) 1 := by
  rw [s3Swap01Subgroup_def]
  exact mem_closure_singleton_of_mul_self_eq_one (Equiv.swap_mul_self 0 1)

private theorem not_normal_s3_swap01 : ¬ (s3Swap 0 1).Normal := by
  intro hN
  have hconj := hN.conj_mem _ (Subgroup.subset_closure (Set.mem_singleton _))
    (Equiv.swap (1 : Fin 3) 2)
  rw [mem_closure_singleton_of_mul_self_eq_one (Equiv.swap_mul_self 0 1)] at hconj
  revert hconj; decide

private theorem normalizer_s3_swap01 :
    Subgroup.normalizer ((s3Swap 0 1 : Subgroup (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3))) =
      s3Swap 0 1 := by
  refine le_antisymm (fun g hg ↦ ?_) Subgroup.le_normalizer
  rw [Subgroup.mem_normalizer_iff] at hg
  have hconj : g * Equiv.swap (0 : Fin 3) 1 * g⁻¹ ∈ s3Swap 0 1 :=
    (hg (Equiv.swap (0 : Fin 3) 1)).mp (Subgroup.subset_closure (Set.mem_singleton _))
  rw [mem_closure_singleton_of_mul_self_eq_one (Equiv.swap_mul_self 0 1)] at hconj ⊢
  clear hg; revert g hconj; decide

private theorem card_and_index_s3_swap01 :
    Nat.card (s3Swap 0 1) = 2 ∧ (s3Swap 0 1).index = 3 := by
  have hne : (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 0 1 := by decide
  let eBool : Bool ≃ s3Swap 0 1 :=
    { toFun := fun b ↦ if b then ⟨Equiv.swap 0 1, Subgroup.subset_closure (Set.mem_singleton _)⟩
        else ⟨1, Subgroup.one_mem _⟩
      invFun := fun u ↦ decide ((u : Equiv.Perm (Fin 3)) = Equiv.swap 0 1)
      left_inv := fun b ↦ by cases b <;> simp [hne]
      right_inv := fun ⟨u, hu⟩ ↦ by
        apply Subtype.ext
        rcases (mem_closure_singleton_of_mul_self_eq_one (Equiv.swap_mul_self 0 1)).mp hu with
          rfl | rfl <;> simp [hne] }
  have hcardU : Nat.card (s3Swap 0 1) = 2 := by rw [Nat.card_congr eBool.symm]; simp
  have hcardS3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by rw [Nat.card_eq_fintype_card]; decide
  have hlag := Subgroup.index_mul_card (s3Swap 0 1)
  rw [hcardU, hcardS3] at hlag; exact ⟨hcardU, by omega⟩

private theorem conjRightSubgroup_s3_eq_closure (d : Equiv.Perm (Fin 3)) :
    conjRightSubgroup (s3Swap 0 1) d = Subgroup.closure {d⁻¹ * Equiv.swap (0 : Fin 3) 1 * d} := by
  have hsq : (d⁻¹ * Equiv.swap (0 : Fin 3) 1 * d) * (d⁻¹ * Equiv.swap (0 : Fin 3) 1 * d) = 1 := by
    calc (d⁻¹ * Equiv.swap (0 : Fin 3) 1 * d) * (d⁻¹ * Equiv.swap (0 : Fin 3) 1 * d)
        = d⁻¹ * (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (0 : Fin 3) 1) * d := by simp [mul_assoc]
      _ = 1 := by simp [Equiv.swap_mul_self]
  ext x
  rw [mem_conjRightSubgroup_iff, mem_closure_singleton_of_mul_self_eq_one (Equiv.swap_mul_self 0 1),
    mem_closure_singleton_of_mul_self_eq_one hsq]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with h1 | h2
    · exact Or.inl (by calc x = d⁻¹ * (d * x * d⁻¹) * d := by simp [mul_assoc]
        _ = 1 := by simp [h1])
    · exact Or.inr (by calc x = d⁻¹ * (d * x * d⁻¹) * d := by simp [mul_assoc]
        _ = d⁻¹ * Equiv.swap (0 : Fin 3) 1 * d := by rw [h2])
  · rcases h with rfl | rfl <;> simp [mul_assoc]

private theorem s3Swap_ne_of_swap_ne {i₁ j₁ i₂ j₂ : Fin 3} (h1 : Equiv.swap i₁ j₁ ≠ 1)
    (h2 : Equiv.swap i₁ j₁ ≠ Equiv.swap i₂ j₂) : s3Swap i₁ j₁ ≠ s3Swap i₂ j₂ := by
  intro heq
  have hmem : Equiv.swap i₁ j₁ ∈ s3Swap i₂ j₂ :=
    heq ▸ Subgroup.subset_closure (Set.mem_singleton _)
  exact ((mem_closure_singleton_of_mul_self_eq_one (Equiv.swap_mul_self i₂ j₂)).mp hmem).elim h1 h2

/-- Resolution of Problem 2.4 of Klotz and Sander (2017): there exists a finite nonabelian group
`Γ`, a loopless inverse-symmetric subset `S ⊆ Γ`, and an optimal coloring `C` of
`SimpleGraph.rightCayley S` such that `SimpleGraph.rightCayley S` is uniquely colorable, every
color class of `C` is a left coset of a unique subgroup, and at least two color classes are left
cosets of strictly distinct subgroups. -/
theorem exists_nonabelian_uniquelyColorable_cayley_distinct_subgroups :
    ∃ (Γ : Type) (_ : Group Γ) (_ : Fintype Γ) (S : Set Γ) (k : ℕ)
      (C : (SimpleGraph.rightCayley S).Coloring (Fin k)),
      (∃ a b : Γ, a * b ≠ b * a) ∧ (1 : Γ) ∉ S ∧ S⁻¹ = S ∧
      (SimpleGraph.rightCayley S).IsUniquelyKColorable k ∧
      (SimpleGraph.rightCayley S).IsUniquelyColorable ∧
      (∀ K ∈ C.colorClasses, ∃! H : Subgroup Γ, IsLeftCosetOf K H) ∧
      ∃ K₁ ∈ C.colorClasses, ∃ K₂ ∈ C.colorClasses, ∃ H₁ H₂ : Subgroup Γ,
        IsLeftCosetOf K₁ H₁ ∧ IsLeftCosetOf K₂ H₂ ∧ H₁ ≠ H₂ := by
  obtain ⟨huk, huc, hmain⟩ := cayleyComplSubgroup_uniquelyColorable_and_distinct_leftCoset_subgroups
    (s3Swap 0 1) not_normal_s3_swap01
  rw [cayleyComplSubgroup_def] at huk huc hmain
  obtain ⟨C₀⟩ := huk.colorable
  obtain ⟨huniq, hU_mem, hU_coset, K₂, hK₂_mem, H₂, hK₂_coset, hH₂_ne⟩ := hmain C₀
  exact ⟨Equiv.Perm (Fin 3), inferInstance, inferInstance, (s3Swap 0 1 : Set (Equiv.Perm (Fin 3)))ᶜ,
    (s3Swap 0 1).index, C₀, exists_mul_ne_of_not_normal not_normal_s3_swap01,
    one_notMem_compl_subgroup (s3Swap 0 1), inv_compl_subgroup (s3Swap 0 1), huk, huc, huniq,
    (s3Swap 0 1 : Set (Equiv.Perm (Fin 3))), hU_mem, K₂, hK₂_mem, s3Swap 0 1, H₂, hU_coset,
    hK₂_coset, hH₂_ne.symm⟩

/-- Complete specialization on `S_3 = Equiv.Perm (Fin 3)` with `U = ⟨(0 1)⟩`:
`U` is non-normal and self-normalizing, `cayleyComplSubgroup U` is isomorphic to `K_{2,2,2}` and
uniquely `3`-colorable, and the generating left-coset subgroups of the three optimal color classes
are pairwise distinct and equal `{⟨(0 1)⟩, ⟨(0 2)⟩, ⟨(1 2)⟩}`. -/
theorem s3_cayleyComplSubgroup_witness :
    let U : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.closure {Equiv.swap (0 : Fin 3) 1}
    let U02 : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.closure {Equiv.swap (0 : Fin 3) 2}
    let U12 : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.closure {Equiv.swap (1 : Fin 3) 2}
    ¬ U.Normal ∧ Subgroup.normalizer (U : Set (Equiv.Perm (Fin 3))) = U ∧
      Nonempty (cayleyComplSubgroup U ≃g SimpleGraph.completeEquipartiteGraph 3 2) ∧
      (cayleyComplSubgroup U).IsUniquelyKColorable 3 ∧ U ≠ U02 ∧ U ≠ U12 ∧ U02 ≠ U12 ∧
      ∀ C : (cayleyComplSubgroup U).Coloring (Fin 3),
        {H : Subgroup (Equiv.Perm (Fin 3)) | ∃ K ∈ C.colorClasses, IsLeftCosetOf K H} =
          {U, U02, U12} := by
  dsimp only; obtain ⟨hcardU, hidxU⟩ := card_and_index_s3_swap01
  have hiso : Nonempty (cayleyComplSubgroup (s3Swap 0 1) ≃g
      SimpleGraph.completeEquipartiteGraph 3 2) := by
    have h := nonempty_cayleyComplSubgroup_iso_completeEquipartiteGraph (s3Swap 0 1)
    rwa [hidxU, hcardU] at h
  have huk3 : (cayleyComplSubgroup (s3Swap 0 1)).IsUniquelyKColorable 3 := by
    have h := isUniquelyKColorable_cayleyComplSubgroup (s3Swap 0 1); rwa [hidxU] at h
  refine ⟨not_normal_s3_swap01, normalizer_s3_swap01, hiso, huk3,
    s3Swap_ne_of_swap_ne (by decide) (by decide), s3Swap_ne_of_swap_ne (by decide) (by decide),
    s3Swap_ne_of_swap_ne (by decide) (by decide), fun C ↦ ?_⟩
  have hclasses := colorClasses_cayleyComplSubgroup_eq_of_card_eq (s3Swap 0 1)
    ((Fintype.card_fin 3).trans hidxU.symm) C
  have hconj_cases : ∀ d : Equiv.Perm (Fin 3),
      d⁻¹ * Equiv.swap (0 : Fin 3) 1 * d = Equiv.swap 0 1 ∨
        d⁻¹ * Equiv.swap (0 : Fin 3) 1 * d = Equiv.swap 0 2 ∨
        d⁻¹ * Equiv.swap (0 : Fin 3) 1 * d = Equiv.swap 1 2 := by decide
  ext H; simp only [Set.mem_ofPred, Set.mem_insert_iff, Set.mem_singleton_iff, hclasses]
  constructor
  · rintro ⟨_, ⟨d, rfl⟩, hH⟩
    rw [isLeftCosetOf_rightCosetSet_iff.mp hH, conjRightSubgroup_s3_eq_closure d]
    rcases hconj_cases d with h01 | h02 | h12
    · exact Or.inl (congrArg (fun t ↦ Subgroup.closure {t}) h01)
    · exact Or.inr (Or.inl (congrArg (fun t ↦ Subgroup.closure {t}) h02))
    · exact Or.inr (Or.inr (congrArg (fun t ↦ Subgroup.closure {t}) h12))
  · rintro (rfl | rfl | rfl)
    · exact ⟨_, ⟨1, rfl⟩, isLeftCosetOf_rightCosetSet_iff.mpr (conjRightSubgroup_one _).symm⟩
    · have hd02 : (Equiv.swap (1 : Fin 3) 2)⁻¹ * Equiv.swap 0 1 * Equiv.swap 1 2 =
          Equiv.swap 0 2 := by decide
      refine ⟨_, ⟨Equiv.swap 1 2, rfl⟩, isLeftCosetOf_rightCosetSet_iff.mpr ?_⟩
      rw [conjRightSubgroup_s3_eq_closure, hd02]
    · have hd12 : (Equiv.swap (0 : Fin 3) 2)⁻¹ * Equiv.swap 0 1 * Equiv.swap 0 2 =
          Equiv.swap 1 2 := by decide
      refine ⟨_, ⟨Equiv.swap 0 2, rfl⟩, isLeftCosetOf_rightCosetSet_iff.mpr ?_⟩
      rw [conjRightSubgroup_s3_eq_closure, hd12]

/-- Minimality of `S_3 = Equiv.Perm (Fin 3)` (`DML-Template.tex:468`): `|S_3| = 6`, every subgroup
of every finite group of order `< 6` is normal, and `S_3` with `U = ⟨(0 1)⟩` realizes the
complete tripartite graph `K_{2,2,2}` with three distinct generating subgroups. -/
theorem s3_smallest_nonabelian_cayley_witness :
    Fintype.card (Equiv.Perm (Fin 3)) = 6 ∧
    (∀ (G : Type*) [Group G] [Fintype G], Fintype.card G < 6 → ∀ H : Subgroup G, H.Normal) ∧
    (let U : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.closure {Equiv.swap (0 : Fin 3) 1}
     let U02 : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.closure {Equiv.swap (0 : Fin 3) 2}
     let U12 : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.closure {Equiv.swap (1 : Fin 3) 2}
     ¬ U.Normal ∧ Subgroup.normalizer (U : Set (Equiv.Perm (Fin 3))) = U ∧
       Nonempty (cayleyComplSubgroup U ≃g SimpleGraph.completeEquipartiteGraph 3 2) ∧
       (cayleyComplSubgroup U).IsUniquelyKColorable 3 ∧ U ≠ U02 ∧ U ≠ U12 ∧ U02 ≠ U12 ∧
       ∀ C : (cayleyComplSubgroup U).Coloring (Fin 3),
         {H : Subgroup (Equiv.Perm (Fin 3)) | ∃ K ∈ C.colorClasses, IsLeftCosetOf K H} =
           {U, U02, U12}) :=
  ⟨by decide, forall_normal_of_card_lt_six, s3_cayleyComplSubgroup_witness⟩

/-- Counterexample to the pairwise-all-distinct reading when `U` is non-normal but not
self-normalizing: on the nonabelian group `Γ = Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)` of
order `12` with `U = ⟨(0 1)⟩ × ⊥`, `¬ U.Normal` holds, yet for every optimal coloring `C` of
`cayleyComplSubgroup U`, the two distinct color classes `(U : Set Γ)` and
`rightCosetSet U (1, Multiplicative.ofAdd 1)` are both left cosets of the same subgroup `U`. -/
theorem s3ProdZMod2_distinct_colorClasses_same_subgroup :
    let Γ := Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)
    let U : Subgroup Γ :=
      (Subgroup.closure ({Equiv.swap (0 : Fin 3) 1} : Set (Equiv.Perm (Fin 3)))).prod ⊥
    Fintype.card Γ = 12 ∧ (∃ a b : Γ, a * b ≠ b * a) ∧
      ¬ U.Normal ∧ Subgroup.normalizer (U : Set Γ) ≠ U ∧
      ∀ C : (cayleyComplSubgroup U).Coloring (Fin U.index),
        let K₁ : Set Γ := (U : Set Γ)
        let K₂ : Set Γ := rightCosetSet U (1, Multiplicative.ofAdd (1 : ZMod 2))
        K₁ ∈ C.colorClasses ∧ K₂ ∈ C.colorClasses ∧ K₁ ≠ K₂ ∧
          IsLeftCosetOf K₁ U ∧ IsLeftCosetOf K₂ U := by
  dsimp only
  let U : Subgroup (Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)) := (s3Swap 0 1).prod ⊥
  have hcard : Fintype.card (Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)) = 12 := by
    have h1 : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide
    have h2 : Fintype.card (Multiplicative (ZMod 2)) = 2 :=
      Fintype.card_congr Multiplicative.toAdd.symm
    rw [Fintype.card_prod, h1, h2]
  have hnot_norm : ¬ U.Normal := by
    intro hN
    have hmem : (Equiv.swap (0 : Fin 3) 1, (1 : Multiplicative (ZMod 2))) ∈ U :=
      Subgroup.mem_prod.mpr ⟨Subgroup.subset_closure (Set.mem_singleton _), Subgroup.one_mem ⊥⟩
    have hfst := (Subgroup.mem_prod.mp
      (hN.conj_mem _ hmem (Equiv.swap (1 : Fin 3) 2, (1 : Multiplicative (ZMod 2))))).1
    change Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 * (Equiv.swap (1 : Fin 3) 2)⁻¹ ∈
      s3Swap 0 1 at hfst
    rw [mem_closure_singleton_of_mul_self_eq_one (Equiv.swap_mul_self 0 1)] at hfst
    revert hfst; decide
  let z : Equiv.Perm (Fin 3) × Multiplicative (ZMod 2) := (1, Multiplicative.ofAdd (1 : ZMod 2))
  have hz_notMem : z ∉ U := fun hz ↦
    one_ne_zero (congrArg Multiplicative.toAdd (Subgroup.mem_bot.mp (Subgroup.mem_prod.mp hz).2))
  have hz_central : ∀ x : Equiv.Perm (Fin 3) × Multiplicative (ZMod 2), z * x * z⁻¹ = x := by
    rintro ⟨σ, w⟩; refine Prod.ext (by simp [z]) ?_
    change Multiplicative.ofAdd (1 : ZMod 2) * w * (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ = w
    rw [mul_comm (Multiplicative.ofAdd (1 : ZMod 2)) w, mul_assoc, mul_inv_cancel, mul_one]
  have hz_norm : z ∈ Subgroup.normalizer (U : Set _) := by
    rw [Subgroup.mem_normalizer_iff]; intro h; rw [hz_central h]
  have hnorm_ne : Subgroup.normalizer (U : Set _) ≠ U := fun heq ↦ hz_notMem (heq ▸ hz_norm)
  have hconj_z : conjRightSubgroup U z = U := by ext x; rw [mem_conjRightSubgroup_iff, hz_central x]
  refine ⟨hcard, exists_mul_ne_of_not_normal hnot_norm, hnot_norm, hnorm_ne, fun C ↦ ?_⟩
  have hclasses : C.colorClasses = Set.range (rightCosetSet U) :=
    colorClasses_cayleyComplSubgroup_eq U C
  refine ⟨?_, ?_, ?_, isLeftCosetOf_self U, isLeftCosetOf_rightCosetSet_iff.mpr hconj_z.symm⟩
  · rw [hclasses]; exact ⟨1, rightCosetSet_one U⟩
  · rw [hclasses]; exact ⟨z, rfl⟩
  · intro heq; have hz_in : z ∈ (U : Set _) := by rw [heq]; exact self_mem_rightCosetSet U z
    exact hz_notMem hz_in

/-- Refutation of the unqualified pairwise-distinct reading of `DML-Template.tex:441-442`:
it is false that for every finite nonabelian group `Γ`, non-normal subgroup `U ≤ Γ`, and optimal
coloring `C` of `cayleyComplSubgroup U`, every pair of distinct color classes are left cosets of
distinct subgroups. -/
theorem not_forall_nonnormal_pairwise_distinct_leftCoset_subgroups :
    ¬ ∀ (Γ : Type) [Group Γ] [Fintype Γ] (U : Subgroup Γ),
      (∃ a b : Γ, a * b ≠ b * a) → ¬ U.Normal →
      ∀ C : (cayleyComplSubgroup U).Coloring (Fin U.index),
        ∀ K₁ ∈ C.colorClasses, ∀ K₂ ∈ C.colorClasses, K₁ ≠ K₂ →
          ∀ H₁ H₂ : Subgroup Γ, IsLeftCosetOf K₁ H₁ → IsLeftCosetOf K₂ H₂ → H₁ ≠ H₂ := by
  intro hall
  obtain ⟨_, hnonab, hnot_norm, _, hcex⟩ := s3ProdZMod2_distinct_colorClasses_same_subgroup
  let Γ := Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)
  let U : Subgroup Γ :=
    (Subgroup.closure ({Equiv.swap (0 : Fin 3) 1} : Set (Equiv.Perm (Fin 3)))).prod ⊥
  obtain ⟨C₀⟩ := (isUniquelyKColorable_cayleyComplSubgroup U).colorable
  obtain ⟨hK₁_mem, hK₂_mem, hK_ne, hK₁_coset, hK₂_coset⟩ := hcex C₀
  exact hall Γ U hnonab hnot_norm C₀ _ hK₁_mem _ hK₂_mem hK_ne U U hK₁_coset hK₂_coset rfl

end NormalizerAndExamples

end Papers.arxiv_2609_03184
