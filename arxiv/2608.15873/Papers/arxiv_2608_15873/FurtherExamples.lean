module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murali Menon, "Two Questions on
   $G$-harmonic Tuples", arXiv:2608.15873, https://arxiv.org/abs/2608.15873. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Papers.arxiv_2608_15873.Preliminaries

import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# Further Counterexamples to $G$-Harmonicity Implying $\mathbb{Z}$-Harmonicity

This module formalizes the further length-`5` counterexamples to Question 1 from Section 5 of
Murali Menon, *Two Questions on $G$-Harmonic Tuples* (`arXiv:2608.15873`), in Lean with standard
axioms. In addition to the two additional `A_5` tuples `(6, 6, 6, 15, 20)` and
`(6, 6, 10, 12, 15)`, it constructs the non-simple group $C_2 \times S_4$ of order `48` both as the
canonical direct product `Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)` and as the explicit
subgroup `c2ProdSymFourInS6 ≤ Equiv.Perm (Fin 6)` representing `⟨(1 2)⟩ × Sym{3, 4, 5, 6}`, proves
their isomorphism and non-simplicity, and establishes that `(4, 6, 6, 6, 6)` and
`(6, 6, 6, 6, 16)` are $G$-harmonic in both realizations while failing to be $\mathbb{Z}$-harmonic.

## Main declarations

- `Papers.arxiv_2608_15873.altFiveDihedralTen`,
  `Papers.arxiv_2608_15873.altFiveKleinFour`,
  `Papers.arxiv_2608_15873.altFiveCyclicThree`,
  `Papers.arxiv_2608_15873.sixSixSixFifteenTwentySubgroup`,
  `Papers.arxiv_2608_15873.sixSixSixFifteenTwentyRep`,
  `Papers.arxiv_2608_15873.isGHarmonic_six_six_six_fifteen_twenty`,
  `Papers.arxiv_2608_15873.not_isZHarmonic_six_six_six_fifteen_twenty`,
  `Papers.arxiv_2608_15873.isGHarmonic_and_not_isZHarmonic_six_six_six_fifteen_twenty`:
  realization of `(6, 6, 6, 15, 20)` in `alternatingGroup (Fin 5)` and non-$\mathbb{Z}$-harmonicity.
- `Papers.arxiv_2608_15873.altFiveSymThreeZeroOne`,
  `Papers.arxiv_2608_15873.altFiveCyclicFive`,
  `Papers.arxiv_2608_15873.altFiveKleinFourFixZero`,
  `Papers.arxiv_2608_15873.sixSixTenTwelveFifteenSubgroup`,
  `Papers.arxiv_2608_15873.sixSixTenTwelveFifteenRep`,
  `Papers.arxiv_2608_15873.isGHarmonic_six_six_ten_twelve_fifteen`,
  `Papers.arxiv_2608_15873.isGHarmonic_and_not_isZHarmonic_six_six_ten_twelve_fifteen`:
  realization of `(6, 6, 10, 12, 15)` in `alternatingGroup (Fin 5)` and
  non-$\mathbb{Z}$-harmonicity.
- `Papers.arxiv_2608_15873.natCard_c2_prod_sym4`,
  `Papers.arxiv_2608_15873.not_isSimpleGroup_c2_prod_sym4`,
  `Papers.arxiv_2608_15873.c2ProdSymFourInS6`,
  `Papers.arxiv_2608_15873.symLastFourInS6`,
  `Papers.arxiv_2608_15873.c2ProdSymFourInS6_eq_sup`,
  `Papers.arxiv_2608_15873.c2ProdSymFourInS6MulEquiv`,
  `Papers.arxiv_2608_15873.natCard_c2ProdSymFourInS6`,
  `Papers.arxiv_2608_15873.not_isSimpleGroup_c2ProdSymFourInS6`:
  the order-`48` non-simple group $C_2 \times S_4$ and its `S_6` realization
  `⟨(1 2)⟩ × Sym{3, 4, 5, 6}` with explicit multiplicative isomorphism.
- `Papers.arxiv_2608_15873.c2SymFourSubgroupA`,
  `Papers.arxiv_2608_15873.c2SymFourSubgroupP`,
  `Papers.arxiv_2608_15873.c2SymFourSubgroupQ`,
  `Papers.arxiv_2608_15873.c2SymFourSubgroupR`,
  `Papers.arxiv_2608_15873.fourSixSixSixSixSubgroup`,
  `Papers.arxiv_2608_15873.fourSixSixSixSixRep`,
  `Papers.arxiv_2608_15873.isGHarmonic_four_six_six_six_six`,
  `Papers.arxiv_2608_15873.not_isZHarmonic_four_six_six_six_six`,
  `Papers.arxiv_2608_15873.isGHarmonic_and_not_isZHarmonic_four_six_six_six_six`,
  `Papers.arxiv_2608_15873.isGHarmonic_and_not_isZHarmonic_four_six_six_six_six_in_s6`:
  realization of `(4, 6, 6, 6, 6)` in $C_2 \times S_4$ and `c2ProdSymFourInS6`, and
  non-$\mathbb{Z}$-harmonicity.
- `Papers.arxiv_2608_15873.c2SymFourSubgroupK1`,
  `Papers.arxiv_2608_15873.c2SymFourSubgroupK2`,
  `Papers.arxiv_2608_15873.c2SymFourSubgroupK3`,
  `Papers.arxiv_2608_15873.c2SymFourSubgroupK4`,
  `Papers.arxiv_2608_15873.c2SymFourSubgroupC`,
  `Papers.arxiv_2608_15873.sixSixSixSixSixteenSubgroup`,
  `Papers.arxiv_2608_15873.sixSixSixSixSixteenRep`,
  `Papers.arxiv_2608_15873.isGHarmonic_six_six_six_six_sixteen`,
  `Papers.arxiv_2608_15873.not_isZHarmonic_six_six_six_six_sixteen`,
  `Papers.arxiv_2608_15873.isGHarmonic_and_not_isZHarmonic_six_six_six_six_sixteen`,
  `Papers.arxiv_2608_15873.isGHarmonic_and_not_isZHarmonic_six_six_six_six_sixteen_in_s6`:
  realization of `(6, 6, 6, 6, 16)` in $C_2 \times S_4$ and `c2ProdSymFourInS6`, and
  non-$\mathbb{Z}$-harmonicity.

## Source correspondence

- `main.tex`, Section 5 ("Further examples for Question 1",
  lines 235–256):
  - Row 2 (`(6, 6, 6, 15, 20)` in `A_5`, lines 245 & 253):
    `altFiveDihedralTen`, `altFiveKleinFour`, `altFiveCyclicThree`,
    `index_altFiveDihedralTen`, `index_altFiveKleinFour`, `index_altFiveCyclicThree`,
    `sixSixSixFifteenTwentySubgroup`, `sixSixSixFifteenTwentyRep`,
    `index_sixSixSixFifteenTwentySubgroup`, `pairwiseDisjoint_sixSixSixFifteenTwenty`,
    `isGHarmonic_six_six_six_fifteen_twenty`, `not_isZHarmonic_six_six_six_fifteen_twenty`,
    `isGHarmonic_and_not_isZHarmonic_six_six_six_fifteen_twenty`.
  - Row 3 (`(6, 6, 10, 12, 15)` in `A_5`, lines 246 & 255–256):
    `altFiveSymThreeZeroOne`, `altFiveCyclicFive`, `altFiveKleinFourFixZero`,
    `index_altFiveSymThreeZeroOne`, `index_altFiveCyclicFive`,
    `index_altFiveKleinFourFixZero`, `sixSixTenTwelveFifteenSubgroup`,
    `sixSixTenTwelveFifteenRep`, `index_sixSixTenTwelveFifteenSubgroup`,
    `pairwiseDisjoint_sixSixTenTwelveFifteen`, `isGHarmonic_six_six_ten_twelve_fifteen`,
    `isGHarmonic_and_not_isZHarmonic_six_six_ten_twelve_fifteen`.
- `main.tex`, Section 5 (lines 247–248 & 257–280):
  - Order-`48` non-simple group $C_2 \times S_4$ and `S_6` embedding (line 257):
    `natCard_c2_prod_sym4`, `not_isSimpleGroup_c2_prod_sym4`, `c2ProdSymFourInS6`,
    `mem_c2ProdSymFourInS6_iff`, `symLastFourInS6`, `mem_symLastFourInS6_iff`,
    `c2ProdSymFourInS6_eq_sup`, `c2ProdSymFourInS6MulEquiv`,
    `natCard_c2ProdSymFourInS6`, `not_isSimpleGroup_c2ProdSymFourInS6`.
  - Row 4 (`(4, 6, 6, 6, 6)` in $C_2 \times S_4$, lines 247 & 258–264):
    `c2SymFourSubgroupA`, `c2SymFourSubgroupP`, `c2SymFourSubgroupQ`, `c2SymFourSubgroupR`,
    `index_c2SymFourSubgroupA`, `index_c2SymFourSubgroupP`, `index_c2SymFourSubgroupQ`,
    `index_c2SymFourSubgroupR`, `fourSixSixSixSixSubgroup`, `fourSixSixSixSixRep`,
    `index_fourSixSixSixSixSubgroup`, `pairwiseDisjoint_fourSixSixSixSix`,
    `isGHarmonic_four_six_six_six_six`, `not_isZHarmonic_four_six_six_six_six`,
    `isGHarmonic_and_not_isZHarmonic_four_six_six_six_six`,
    `isGHarmonic_and_not_isZHarmonic_four_six_six_six_six_in_s6`.
  - Row 5 (`(6, 6, 6, 6, 16)` in $C_2 \times S_4$, lines 248 & 266–280):
    `c2SymFourSubgroupK1`, `c2SymFourSubgroupK2`, `c2SymFourSubgroupK3`,
    `c2SymFourSubgroupK4`, `c2SymFourSubgroupC`, `index_c2SymFourSubgroupK1`,
    `index_c2SymFourSubgroupK2`, `index_c2SymFourSubgroupK3`, `index_c2SymFourSubgroupK4`,
    `index_c2SymFourSubgroupC`, `sixSixSixSixSixteenSubgroup`, `sixSixSixSixSixteenRep`,
    `index_sixSixSixSixSixteenSubgroup`, `pairwiseDisjoint_sixSixSixSixSixteen`,
    `isGHarmonic_six_six_six_six_sixteen`, `not_isZHarmonic_six_six_six_six_sixteen`,
    `isGHarmonic_and_not_isZHarmonic_six_six_six_six_sixteen`,
    `isGHarmonic_and_not_isZHarmonic_six_six_six_six_sixteen_in_s6`.

## Formalization Notes

None.
-/

public section
open scoped Pointwise
namespace Papers.arxiv_2608_15873

/-! ### 1. Finite subgroup-closure and coset-disjointness helpers -/
section FiniteClosureHelpers

private def iterClosure {G : Type*} [Group G] [DecidableEq G] (gens : Finset G) : ℕ → Finset G
  | 0 => {1}
  | k + 1 =>
    let s := iterClosure gens k
    s ∪ s.biUnion fun x ↦ gens.image fun g ↦ x * g

private lemma one_mem_iterClosure {G : Type*} [Group G] [DecidableEq G] (gens : Finset G) :
    ∀ k : ℕ, (1 : G) ∈ iterClosure gens k
  | 0 => Finset.mem_singleton_self 1
  | k + 1 => Finset.mem_union_left _ (one_mem_iterClosure gens k)

private lemma iterClosure_subset_closure {G : Type*} [Group G] [DecidableEq G] (gens : Finset G) :
    ∀ (k : ℕ) {x : G}, x ∈ iterClosure gens k → x ∈ Subgroup.closure (gens : Set G)
  | 0, _, hx => by
    rw [iterClosure, Finset.mem_singleton] at hx
    exact hx ▸ one_mem _
  | k + 1, _, hx => by
    rcases Finset.mem_union.mp hx with h | h
    · exact iterClosure_subset_closure gens k h
    · rcases Finset.mem_biUnion.mp h with ⟨y, hy, himg⟩
      rcases Finset.mem_image.mp himg with ⟨g, hg, rfl⟩
      exact mul_mem (iterClosure_subset_closure gens k hy)
        (Subgroup.subset_closure (Finset.mem_coe.mpr hg))

private lemma mem_closure_iff_mem_iterClosure {G : Type*} [Group G] [DecidableEq G]
    {gens : Finset G} {k : ℕ}
    (hclosed : ∀ g ∈ gens, ∀ x ∈ iterClosure gens k, x * g ∈ iterClosure gens k) (x : G) :
    x ∈ Subgroup.closure (gens : Set G) ↔ x ∈ iterClosure gens k := by
  set s := iterClosure gens k
  refine ⟨fun hx ↦ ?_, fun hx ↦ iterClosure_subset_closure gens k hx⟩
  have hinv : ∀ g ∈ gens, ∀ y ∈ s, y * g⁻¹ ∈ s := by
    intro g hg y hy
    let f : s → s := fun u ↦ ⟨u.1 * g, hclosed g hg u.1 u.2⟩
    have hfinj : Function.Injective f := fun u₁ u₂ heq ↦
      Subtype.ext (mul_right_cancel (Subtype.ext_iff.mp heq))
    obtain ⟨u, hu⟩ := Finite.surjective_of_injective hfinj ⟨y, hy⟩
    have huy : u.1 * g = y := Subtype.ext_iff.mp hu
    rw [← huy, mul_inv_cancel_right]
    exact u.2
  let K : Subgroup G :=
    { carrier := {h : G | (∀ y ∈ s, y * h ∈ s) ∧ (∀ y ∈ s, y * h⁻¹ ∈ s)}
      one_mem' := ⟨fun y hy ↦ by simpa using hy, fun y hy ↦ by simpa using hy⟩
      mul_mem' := fun {a b} ⟨ha, ha'⟩ ⟨hb, hb'⟩ ↦
        ⟨fun y hy ↦ by rw [← mul_assoc]; exact hb _ (ha y hy),
          fun y hy ↦ by rw [mul_inv_rev, ← mul_assoc]; exact ha' _ (hb' y hy)⟩
      inv_mem' := fun {a} ⟨ha, ha'⟩ ↦ ⟨ha', by simpa only [inv_inv] using ha⟩ }
  have hle : Subgroup.closure (gens : Set G) ≤ K :=
    (Subgroup.closure_le K).mpr fun g hg ↦
      ⟨hclosed g (Finset.mem_coe.mp hg), hinv g (Finset.mem_coe.mp hg)⟩
  simpa only [one_mul] using (hle hx).1 1 (one_mem_iterClosure gens k)

private lemma index_eq_of_iterClosure {G : Type*} [Group G] [DecidableEq G] {H : Subgroup G}
    {gens : Finset G} {k nG a : ℕ} (hH : H = Subgroup.closure (gens : Set G))
    (hG : Nat.card G = nG)
    (hclosed : ∀ g ∈ gens, ∀ x ∈ iterClosure gens k, x * g ∈ iterClosure gens k)
    (hpos : 0 < (iterClosure gens k).card)
    (hmul : (iterClosure gens k).card * a = nG) : H.index = a := by
  set s := iterClosure gens k
  have hmem : ∀ x : G, x ∈ H ↔ x ∈ s := fun x ↦
    hH ▸ mem_closure_iff_mem_iterClosure hclosed x
  let e : H ≃ s :=
    { toFun := fun x ↦ ⟨x.1, (hmem x.1).mp x.2⟩
      invFun := fun x ↦ ⟨x.1, (hmem x.1).mpr x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcardH : Nat.card H = s.card := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hidx := H.card_mul_index
  rw [hcardH, hG, ← hmul] at hidx
  exact Nat.eq_of_mul_eq_mul_left hpos hidx

private lemma pairwiseDisjoint_of_iterClosure {G : Type*} [Group G] [DecidableEq G] {m : ℕ}
    {U : Fin m → Subgroup G} {gens : Fin m → Finset G} {rep : Fin m → G} {k : ℕ}
    (hU : ∀ i, U i = Subgroup.closure (gens i : Set G))
    (hclosed : ∀ i, ∀ g ∈ gens i, ∀ x ∈ iterClosure (gens i) k, x * g ∈ iterClosure (gens i) k)
    (hdisj : ∀ i j : Fin m, i ≠ j →
      Disjoint ((iterClosure (gens i) k).image (rep i * ·))
        ((iterClosure (gens j) k).image (rep j * ·))) :
    Set.PairwiseDisjoint Set.univ (fun i ↦ rep i • (U i : Set G)) := by
  intro i _ j _ hij
  refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
  rw [mem_leftCoset_iff, SetLike.mem_coe, hU i,
    mem_closure_iff_mem_iterClosure (hclosed i)] at hxi
  rw [mem_leftCoset_iff, SetLike.mem_coe, hU j,
    mem_closure_iff_mem_iterClosure (hclosed j)] at hxj
  have hci : x ∈ (iterClosure (gens i) k).image (rep i * ·) :=
    Finset.mem_image.mpr ⟨(rep i)⁻¹ * x, hxi, mul_inv_cancel_left (rep i) x⟩
  have hcj : x ∈ (iterClosure (gens j) k).image (rep j * ·) :=
    Finset.mem_image.mpr ⟨(rep j)⁻¹ * x, hxj, mul_inv_cancel_left (rep j) x⟩
  exact Finset.disjoint_left.mp (hdisj i j hij) hci hcj

end FiniteClosureHelpers

/-! ### 2. Realizations `(6, 6, 6, 15, 20)` and `(6, 6, 10, 12, 15)` in $A_5$ -/
section AlternatingFiveExamples

private lemma natCard_alt5 : Nat.card (alternatingGroup (Fin 5)) = 60 := by
  rw [nat_card_alternatingGroup, Nat.card_fin]; decide

private def mkAlt5 (σ : Equiv.Perm (Fin 5)) (hσ : Equiv.Perm.sign σ = 1) :
    alternatingGroup (Fin 5) := ⟨σ, Equiv.Perm.mem_alternatingGroup.mpr hσ⟩

private def alt5DGenSet : Finset (alternatingGroup (Fin 5)) :=
  {mkAlt5 c[0, 1, 4, 2, 3] (by decide), mkAlt5 (Equiv.swap 0 1 * Equiv.swap 3 4) (by decide)}
private def alt5VGenSet : Finset (alternatingGroup (Fin 5)) :=
  {mkAlt5 (Equiv.swap 0 1 * Equiv.swap 2 3) (by decide),
   mkAlt5 (Equiv.swap 0 2 * Equiv.swap 1 3) (by decide)}
private def alt5C3GenSet : Finset (alternatingGroup (Fin 5)) :=
  {mkAlt5 c[0, 1, 2] (by decide)}
private def alt5Sym3GenSet : Finset (alternatingGroup (Fin 5)) :=
  {mkAlt5 c[2, 3, 4] (by decide), mkAlt5 (Equiv.swap 0 1 * Equiv.swap 2 3) (by decide)}
private def alt5C5GenSet : Finset (alternatingGroup (Fin 5)) :=
  {mkAlt5 c[0, 1, 4, 2, 3] (by decide)}
private def alt5VFix0GenSet : Finset (alternatingGroup (Fin 5)) :=
  {mkAlt5 (Equiv.swap 1 2 * Equiv.swap 3 4) (by decide),
   mkAlt5 (Equiv.swap 1 3 * Equiv.swap 2 4) (by decide)}

/-- The dihedral subgroup `D` of order `10` and index `6` in `alternatingGroup (Fin 5)` generated
by `(0 1 4 2 3)` and `(0 1)(3 4)`. -/
def altFiveDihedralTen : Subgroup (alternatingGroup (Fin 5)) :=
  Subgroup.closure
    {⟨c[0, 1, 4, 2, 3], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩,
     ⟨Equiv.swap 0 1 * Equiv.swap 3 4, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩}
/-- The Klein four-subgroup `V` of order `4` and index `15` in `alternatingGroup (Fin 5)` generated
by `(0 1)(2 3)` and `(0 2)(1 3)`. -/
def altFiveKleinFour : Subgroup (alternatingGroup (Fin 5)) :=
  Subgroup.closure
    {⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩,
     ⟨Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩}
/-- The cyclic subgroup `C₃` of order `3` and index `20` in `alternatingGroup (Fin 5)` generated by
`(0 1 2)`. -/
def altFiveCyclicThree : Subgroup (alternatingGroup (Fin 5)) :=
  Subgroup.closure {⟨c[0, 1, 2], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩}

/-- `altFiveDihedralTen` has index `6` in `alternatingGroup (Fin 5)`. -/
@[simp] theorem index_altFiveDihedralTen : altFiveDihedralTen.index = 6 :=
  index_eq_of_iterClosure (gens := alt5DGenSet) (k := 3)
    (by simp [altFiveDihedralTen, alt5DGenSet, mkAlt5])
    natCard_alt5 (by decide) (by decide) (by decide)
/-- `altFiveKleinFour` has index `15` in `alternatingGroup (Fin 5)`. -/
@[simp] theorem index_altFiveKleinFour : altFiveKleinFour.index = 15 :=
  index_eq_of_iterClosure (gens := alt5VGenSet) (k := 2)
    (by simp [altFiveKleinFour, alt5VGenSet, mkAlt5])
    natCard_alt5 (by decide) (by decide) (by decide)
/-- `altFiveCyclicThree` has index `20` in `alternatingGroup (Fin 5)`. -/
@[simp] theorem index_altFiveCyclicThree : altFiveCyclicThree.index = 20 :=
  index_eq_of_iterClosure (gens := alt5C3GenSet) (k := 2)
    (by simp [altFiveCyclicThree, alt5C3GenSet, mkAlt5])
    natCard_alt5 (by decide) (by decide) (by decide)

/-- The `5`-tuple of subgroups `![D, D, D, V, C₃]` of `alternatingGroup (Fin 5)` of indices
`![6, 6, 6, 15, 20]`. -/
def sixSixSixFifteenTwentySubgroup : Fin 5 → Subgroup (alternatingGroup (Fin 5)) :=
  ![altFiveDihedralTen, altFiveDihedralTen, altFiveDihedralTen, altFiveKleinFour,
    altFiveCyclicThree]
/-- Left-coset representatives in `alternatingGroup (Fin 5)` for `sixSixSixFifteenTwentySubgroup`:
`1`, `(2 3 4)`, `(2 4 3)`, `(1 2)(3 4)`, and `(0 2 4 1 3)`. -/
def sixSixSixFifteenTwentyRep : Fin 5 → alternatingGroup (Fin 5) :=
  ![1,
    ⟨c[2, 3, 4], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩,
    ⟨c[2, 4, 3], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩,
    ⟨Equiv.swap 1 2 * Equiv.swap 3 4, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩,
    ⟨c[0, 2, 4, 1, 3], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩]
/-- Each subgroup in `sixSixSixFifteenTwentySubgroup` has the matching index in
`![6, 6, 6, 15, 20]`. -/
@[simp] theorem index_sixSixSixFifteenTwentySubgroup (i : Fin 5) :
    (sixSixSixFifteenTwentySubgroup i).index = (![6, 6, 6, 15, 20] : Fin 5 → ℕ) i := by
  fin_cases i <;> simp [sixSixSixFifteenTwentySubgroup]

/-- The five left cosets of `sixSixSixFifteenTwentySubgroup` with representatives
`sixSixSixFifteenTwentyRep` are pairwise disjoint in `alternatingGroup (Fin 5)`. -/
theorem pairwiseDisjoint_sixSixSixFifteenTwenty :
    Set.PairwiseDisjoint Set.univ fun i ↦
      sixSixSixFifteenTwentyRep i •
        (sixSixSixFifteenTwentySubgroup i : Set (alternatingGroup (Fin 5))) := by
  let gens : Fin 5 → Finset (alternatingGroup (Fin 5)) :=
    ![alt5DGenSet, alt5DGenSet, alt5DGenSet, alt5VGenSet, alt5C3GenSet]
  refine pairwiseDisjoint_of_iterClosure (gens := gens) (k := 3) (fun i ↦ ?_) (by decide)
    (by decide)
  fin_cases i <;> simp [sixSixSixFifteenTwentySubgroup, gens, altFiveDihedralTen, altFiveKleinFour,
    altFiveCyclicThree, alt5DGenSet, alt5VGenSet, alt5C3GenSet, mkAlt5]

/-- The tuple `(6, 6, 6, 15, 20)` is `alternatingGroup (Fin 5)`-harmonic. -/
theorem isGHarmonic_six_six_six_fifteen_twenty :
    IsGHarmonic (alternatingGroup (Fin 5)) ![6, 6, 6, 15, 20] :=
  IsGHarmonic.of_finite sixSixSixFifteenTwentySubgroup sixSixSixFifteenTwentyRep
    index_sixSixSixFifteenTwentySubgroup pairwiseDisjoint_sixSixSixFifteenTwenty
/-- The tuple `(6, 6, 6, 15, 20)` is not $\mathbb{Z}$-harmonic. -/
theorem not_isZHarmonic_six_six_six_fifteen_twenty : ¬ IsZHarmonic ![6, 6, 6, 15, 20] :=
  not_isZHarmonic_of_three_six_gcd_two_gcd_three (i₁ := 0) (i₂ := 1) (i₃ := 2) (ix := 4) (iy := 3)
    (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl
/-- The tuple `(6, 6, 6, 15, 20)` is `alternatingGroup (Fin 5)`-harmonic and not
$\mathbb{Z}$-harmonic. -/
theorem isGHarmonic_and_not_isZHarmonic_six_six_six_fifteen_twenty :
    IsGHarmonic (alternatingGroup (Fin 5)) ![6, 6, 6, 15, 20] ∧
      ¬ IsZHarmonic ![6, 6, 6, 15, 20] :=
  ⟨isGHarmonic_six_six_six_fifteen_twenty, not_isZHarmonic_six_six_six_fifteen_twenty⟩

/-- The subgroup of order `6` and index `10` in `alternatingGroup (Fin 5)` stabilizing `{0, 1}`,
generated by `(2 3 4)` and `(0 1)(2 3)`. -/
def altFiveSymThreeZeroOne : Subgroup (alternatingGroup (Fin 5)) :=
  Subgroup.closure
    {⟨c[2, 3, 4], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩,
     ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩}
/-- The cyclic subgroup of order `5` and index `12` in `alternatingGroup (Fin 5)` generated by
`(0 1 4 2 3)`. -/
def altFiveCyclicFive : Subgroup (alternatingGroup (Fin 5)) :=
  Subgroup.closure {⟨c[0, 1, 4, 2, 3], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩}
/-- The Klein four-subgroup of order `4` and index `15` in `alternatingGroup (Fin 5)` fixing `0`,
generated by `(1 2)(3 4)` and `(1 3)(2 4)`. -/
def altFiveKleinFourFixZero : Subgroup (alternatingGroup (Fin 5)) :=
  Subgroup.closure
    {⟨Equiv.swap 1 2 * Equiv.swap 3 4, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩,
     ⟨Equiv.swap 1 3 * Equiv.swap 2 4, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩}

/-- `altFiveSymThreeZeroOne` has index `10` in `alternatingGroup (Fin 5)`. -/
@[simp] theorem index_altFiveSymThreeZeroOne : altFiveSymThreeZeroOne.index = 10 :=
  index_eq_of_iterClosure (gens := alt5Sym3GenSet) (k := 2)
    (by simp [altFiveSymThreeZeroOne, alt5Sym3GenSet, mkAlt5])
    natCard_alt5 (by decide) (by decide) (by decide)
/-- `altFiveCyclicFive` has index `12` in `alternatingGroup (Fin 5)`. -/
@[simp] theorem index_altFiveCyclicFive : altFiveCyclicFive.index = 12 :=
  index_eq_of_iterClosure (gens := alt5C5GenSet) (k := 4)
    (by simp [altFiveCyclicFive, alt5C5GenSet, mkAlt5])
    natCard_alt5 (by decide) (by decide) (by decide)
/-- `altFiveKleinFourFixZero` has index `15` in `alternatingGroup (Fin 5)`. -/
@[simp] theorem index_altFiveKleinFourFixZero : altFiveKleinFourFixZero.index = 15 :=
  index_eq_of_iterClosure (gens := alt5VFix0GenSet) (k := 2)
    (by simp [altFiveKleinFourFixZero, alt5VFix0GenSet, mkAlt5])
    natCard_alt5 (by decide) (by decide) (by decide)

/-- The `5`-tuple of subgroups of `alternatingGroup (Fin 5)` of indices `![6, 6, 10, 12, 15]`. -/
def sixSixTenTwelveFifteenSubgroup : Fin 5 → Subgroup (alternatingGroup (Fin 5)) :=
  ![altFiveDihedralTen, altFiveDihedralTen, altFiveSymThreeZeroOne, altFiveCyclicFive,
    altFiveKleinFourFixZero]
/-- Left-coset representatives in `alternatingGroup (Fin 5)` for
`sixSixTenTwelveFifteenSubgroup`: `1`, `(2 3 4)`, `(1 2)(3 4)`, `(1 3 4)`, and `(0 1)(2 4)`. -/
def sixSixTenTwelveFifteenRep : Fin 5 → alternatingGroup (Fin 5) :=
  ![1, ⟨c[2, 3, 4], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩,
    ⟨Equiv.swap 1 2 * Equiv.swap 3 4, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩,
    ⟨c[1, 3, 4], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩,
    ⟨Equiv.swap 0 1 * Equiv.swap 2 4, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩]
/-- Each subgroup in `sixSixTenTwelveFifteenSubgroup` has the matching index in
`![6, 6, 10, 12, 15]`. -/
@[simp] theorem index_sixSixTenTwelveFifteenSubgroup (i : Fin 5) :
    (sixSixTenTwelveFifteenSubgroup i).index = (![6, 6, 10, 12, 15] : Fin 5 → ℕ) i := by
  fin_cases i <;> simp [sixSixTenTwelveFifteenSubgroup]

/-- The five left cosets of `sixSixTenTwelveFifteenSubgroup` with representatives
`sixSixTenTwelveFifteenRep` are pairwise disjoint in `alternatingGroup (Fin 5)`. -/
theorem pairwiseDisjoint_sixSixTenTwelveFifteen :
    Set.PairwiseDisjoint Set.univ fun i ↦
      sixSixTenTwelveFifteenRep i •
        (sixSixTenTwelveFifteenSubgroup i : Set (alternatingGroup (Fin 5))) := by
  let gens : Fin 5 → Finset (alternatingGroup (Fin 5)) :=
    ![alt5DGenSet, alt5DGenSet, alt5Sym3GenSet, alt5C5GenSet, alt5VFix0GenSet]
  refine pairwiseDisjoint_of_iterClosure (gens := gens) (k := 4) (fun i ↦ ?_) (by decide)
    (by decide)
  fin_cases i <;> simp [sixSixTenTwelveFifteenSubgroup, gens, altFiveDihedralTen,
    altFiveSymThreeZeroOne, altFiveCyclicFive, altFiveKleinFourFixZero, alt5DGenSet,
    alt5Sym3GenSet, alt5C5GenSet, alt5VFix0GenSet, mkAlt5]

/-- The tuple `(6, 6, 10, 12, 15)` is `alternatingGroup (Fin 5)`-harmonic. -/
theorem isGHarmonic_six_six_ten_twelve_fifteen :
    IsGHarmonic (alternatingGroup (Fin 5)) ![6, 6, 10, 12, 15] :=
  IsGHarmonic.of_finite sixSixTenTwelveFifteenSubgroup sixSixTenTwelveFifteenRep
    index_sixSixTenTwelveFifteenSubgroup pairwiseDisjoint_sixSixTenTwelveFifteen
/-- The tuple `(6, 6, 10, 12, 15)` is `alternatingGroup (Fin 5)`-harmonic and not
$\mathbb{Z}$-harmonic. -/
theorem isGHarmonic_and_not_isZHarmonic_six_six_ten_twelve_fifteen :
    IsGHarmonic (alternatingGroup (Fin 5)) ![6, 6, 10, 12, 15] ∧
      ¬ IsZHarmonic ![6, 6, 10, 12, 15] :=
  ⟨isGHarmonic_six_six_ten_twelve_fifteen, not_isZHarmonic_six_six_ten_twelve_fifteen⟩
end AlternatingFiveExamples

/-! ### 3. The order-`48` non-simple group $C_2 \times S_4$ and its $S_6$ realization -/
section C2ProdSymFour

/-- `Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)` has cardinality `48`. -/
theorem natCard_c2_prod_sym4 :
    Nat.card (Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)) = 48 := by
  rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_perm,
    Fintype.card_fin]
  have hc2 : Fintype.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  rw [hc2]; decide

/-- The direct product `Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)` is not a simple group. -/
theorem not_isSimpleGroup_c2_prod_sym4 :
    ¬ IsSimpleGroup (Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)) := by
  intro hS
  let N := (MonoidHom.fst (Multiplicative (ZMod 2)) (Equiv.Perm (Fin 4))).ker
  rcases hS.eq_bot_or_eq_top_of_normal N with hbot | htop
  · have hmem : ((1 : Multiplicative (ZMod 2)), Equiv.swap (0 : Fin 4) 1) ∈ N := rfl
    rw [hbot, Subgroup.mem_bot, Prod.ext_iff] at hmem
    have h01 : (Equiv.swap (0 : Fin 4) 1) 0 = (1 : Equiv.Perm (Fin 4)) 0 :=
      congrArg (fun σ : Equiv.Perm (Fin 4) ↦ σ 0) hmem.2
    exact absurd h01 (by decide)
  · have hmem : (Multiplicative.ofAdd (1 : ZMod 2), (1 : Equiv.Perm (Fin 4))) ∈ N := by
      rw [htop]; exact Subgroup.mem_top _
    change Multiplicative.ofAdd (1 : ZMod 2) = 1 at hmem
    exact absurd (congrArg Multiplicative.toAdd hmem) (by decide)

/-- The subgroup of `Equiv.Perm (Fin 6)` preserving `{0, 1}` setwise, realizing
`⟨(1 2)⟩ × Sym{3, 4, 5, 6} ≤ S_6` on `0`-indexed `Fin 6`. -/
def c2ProdSymFourInS6 : Subgroup (Equiv.Perm (Fin 6)) where
  carrier := {σ : Equiv.Perm (Fin 6) | ∀ i : Fin 6, (σ i).val < 2 ↔ i.val < 2}
  one_mem' _ := Iff.rfl
  mul_mem' {σ τ} hσ hτ i := (hσ (τ i)).trans (hτ i)
  inv_mem' {σ} hσ i := by
    have h := hσ (σ⁻¹ i)
    have hcancel : σ (σ⁻¹ i) = i := σ.apply_symm_apply i
    rw [hcancel] at h
    exact h.symm

/-- Definitional unfolding of `c2ProdSymFourInS6`. -/
theorem c2ProdSymFourInS6_def :
    c2ProdSymFourInS6 =
      { carrier := {σ : Equiv.Perm (Fin 6) | ∀ i : Fin 6, (σ i).val < 2 ↔ i.val < 2}
        one_mem' := fun _ ↦ Iff.rfl
        mul_mem' := fun {σ τ} hσ hτ i ↦ (hσ (τ i)).trans (hτ i)
        inv_mem' := fun {σ} hσ i ↦ by
          have h := hσ (σ⁻¹ i)
          have hcancel : σ (σ⁻¹ i) = i := σ.apply_symm_apply i
          rw [hcancel] at h
          exact h.symm } := by rfl

/-- Membership in `c2ProdSymFourInS6` holds iff `{0, 1}` is preserved setwise. -/
@[simp, grind =] theorem mem_c2ProdSymFourInS6_iff {σ : Equiv.Perm (Fin 6)} :
    σ ∈ c2ProdSymFourInS6 ↔ ∀ i : Fin 6, (σ i).val < 2 ↔ i.val < 2 := Iff.rfl

/-- The subgroup `Sym{2, 3, 4, 5} ≤ Equiv.Perm (Fin 6)` fixing `0` and `1` pointwise. -/
def symLastFourInS6 : Subgroup (Equiv.Perm (Fin 6)) where
  carrier := {σ : Equiv.Perm (Fin 6) | ∀ i : Fin 6, i.val < 2 → σ i = i}
  one_mem' _ _ := rfl
  mul_mem' {σ τ} hσ hτ i hi := by change σ (τ i) = i; rw [hτ i hi, hσ i hi]
  inv_mem' {σ} hσ i hi := σ.injective ((σ.apply_symm_apply i).trans (hσ i hi).symm)

/-- Definitional unfolding of `symLastFourInS6`. -/
theorem symLastFourInS6_def :
    symLastFourInS6 =
      { carrier := {σ : Equiv.Perm (Fin 6) | ∀ i : Fin 6, i.val < 2 → σ i = i}
        one_mem' := fun _ _ ↦ rfl
        mul_mem' := fun {σ τ} hσ hτ i hi ↦ by change σ (τ i) = i; rw [hτ i hi, hσ i hi]
        inv_mem' := fun {σ} hσ i hi ↦
          σ.injective ((σ.apply_symm_apply i).trans (hσ i hi).symm) } := by rfl

/-- Membership in `symLastFourInS6` holds iff `0` and `1` are fixed. -/
@[simp, grind =] theorem mem_symLastFourInS6_iff {σ : Equiv.Perm (Fin 6)} :
    σ ∈ symLastFourInS6 ↔ ∀ i : Fin 6, i.val < 2 → σ i = i := Iff.rfl

private lemma val_zero_or_one_of_lt_two {i : Fin 6} (hi : i.val < 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨v, hv⟩
  change v < 2 at hi
  have hv01 : v = 0 ∨ v = 1 := by omega
  rcases hv01 with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- `c2ProdSymFourInS6` equals the join `⟨(0 1)⟩ ⊔ Sym{2, 3, 4, 5}` in `Equiv.Perm (Fin 6)`. -/
theorem c2ProdSymFourInS6_eq_sup :
    c2ProdSymFourInS6 = Subgroup.zpowers (Equiv.swap 0 1) ⊔ symLastFourInS6 := by
  have hswap : Equiv.swap (0 : Fin 6) 1 ∈ c2ProdSymFourInS6 := fun i ↦ by fin_cases i <;> decide
  refine le_antisymm (fun σ hσ ↦ ?_) (sup_le (Subgroup.zpowers_le.mpr hswap) fun σ hσ i ↦ ?_)
  · rcases val_zero_or_one_of_lt_two ((hσ 0).mpr (by decide)) with h0 | h0
    · have h1 : σ 1 = 1 := by
        rcases val_zero_or_one_of_lt_two ((hσ 1).mpr (by decide)) with h1 | h1
        · exact absurd (σ.injective (h1.trans h0.symm)) (by decide)
        · exact h1
      refine Subgroup.mem_sup_right fun i hi ↦ ?_
      rcases val_zero_or_one_of_lt_two hi with rfl | rfl
      · exact h0
      · exact h1
    · have hτ_fix0 : (Equiv.swap (0 : Fin 6) 1 * σ) 0 = 0 := by
        change Equiv.swap (0 : Fin 6) 1 (σ 0) = 0; rw [h0]; decide
      have hτ_c2 : Equiv.swap (0 : Fin 6) 1 * σ ∈ c2ProdSymFourInS6 := mul_mem hswap hσ
      have hτ_fix1 : (Equiv.swap (0 : Fin 6) 1 * σ) 1 = 1 := by
        rcases val_zero_or_one_of_lt_two ((hτ_c2 1).mpr (by decide)) with h1 | h1
        · exact absurd ((Equiv.swap (0 : Fin 6) 1 * σ).injective (h1.trans hτ_fix0.symm))
            (by decide)
        · exact h1
      have hτ_sym : Equiv.swap (0 : Fin 6) 1 * σ ∈ symLastFourInS6 := fun i hi ↦ by
        rcases val_zero_or_one_of_lt_two hi with rfl | rfl
        · exact hτ_fix0
        · exact hτ_fix1
      have hdecomp : σ = Equiv.swap (0 : Fin 6) 1 * (Equiv.swap (0 : Fin 6) 1 * σ) := by
        ext x; simp
      rw [hdecomp]
      exact Subgroup.mul_mem_sup (Subgroup.mem_zpowers _) hτ_sym
  · refine ⟨fun hlt ↦ ?_, fun hlt ↦ by rw [hσ i hlt]; exact hlt⟩
    by_contra hge
    exact hge (σ.injective (hσ (σ i) hlt) ▸ hlt)

private lemma not_val_apply_natAdd_lt_two (σ : c2ProdSymFourInS6) (j : Fin 4) :
    ¬ (σ.1 (Fin.natAdd 2 j)).val < 2 := by
  rw [σ.2 (Fin.natAdd 2 j), Fin.val_natAdd]; omega

private def restrictPermFour (σ : c2ProdSymFourInS6) : Equiv.Perm (Fin 4) where
  toFun j := ⟨(σ.1 (Fin.natAdd 2 j)).val - 2, by have := (σ.1 (Fin.natAdd 2 j)).isLt; omega⟩
  invFun j := ⟨(σ.1⁻¹ (Fin.natAdd 2 j)).val - 2, by have := (σ.1⁻¹ (Fin.natAdd 2 j)).isLt; omega⟩
  left_inv j := by
    apply Fin.ext
    have hge := not_val_apply_natAdd_lt_two σ j
    have hlt := (σ.1 (Fin.natAdd 2 j)).isLt
    let k : Fin 4 := ⟨(σ.1 (Fin.natAdd 2 j)).val - 2, by omega⟩
    have heq : Fin.natAdd 2 k = σ.1 (Fin.natAdd 2 j) := by
      apply Fin.ext; rw [Fin.val_natAdd]; dsimp only [k]; omega
    have hcancel : σ.1⁻¹ (σ.1 (Fin.natAdd 2 j)) = Fin.natAdd 2 j :=
      σ.1.symm_apply_apply (Fin.natAdd 2 j)
    change (σ.1⁻¹ (Fin.natAdd 2 k)).val - 2 = j.val
    rw [heq, hcancel, Fin.val_natAdd]; omega
  right_inv j := by
    apply Fin.ext
    have hge : ¬ (σ.1⁻¹ (Fin.natAdd 2 j)).val < 2 := not_val_apply_natAdd_lt_two σ⁻¹ j
    have hlt := (σ.1⁻¹ (Fin.natAdd 2 j)).isLt
    let k : Fin 4 := ⟨(σ.1⁻¹ (Fin.natAdd 2 j)).val - 2, by omega⟩
    have heq : Fin.natAdd 2 k = σ.1⁻¹ (Fin.natAdd 2 j) := by
      apply Fin.ext; rw [Fin.val_natAdd]; dsimp only [k]; omega
    have hcancel : σ.1 (σ.1⁻¹ (Fin.natAdd 2 j)) = Fin.natAdd 2 j :=
      σ.1.apply_symm_apply (Fin.natAdd 2 j)
    change (σ.1 (Fin.natAdd 2 k)).val - 2 = j.val
    rw [heq, hcancel, Fin.val_natAdd]; omega

private def liftPermFun (z : Multiplicative (ZMod 2)) (τ : Equiv.Perm (Fin 4))
    (i : Fin 6) : Fin 6 :=
  if hi : i.val < 2 then
    if Multiplicative.toAdd z = 0 then i else ⟨1 - i.val, by omega⟩
  else
    Fin.natAdd 2 (τ ⟨i.val - 2, by omega⟩)

private lemma liftPermFun_left_inv (z : Multiplicative (ZMod 2)) (τ : Equiv.Perm (Fin 4))
    (i : Fin 6) : liftPermFun z τ⁻¹ (liftPermFun z τ i) = i := by
  dsimp only [liftPermFun]
  split_ifs with hi hz h1 h2
  · rfl
  · apply Fin.ext; dsimp only; omega
  · exfalso; dsimp only at h1; omega
  · exfalso; rw [Fin.val_natAdd] at h2; omega
  · exfalso; rw [Fin.val_natAdd] at h2; omega
  · let k : Fin 4 := ⟨i.val - 2, by omega⟩
    have hsub : (⟨(Fin.natAdd 2 (τ k)).val - 2, by omega⟩ : Fin 4) = τ k := by
      apply Fin.ext; dsimp only; rw [Fin.val_natAdd]; omega
    have hcancel : τ⁻¹ (τ k) = k := τ.symm_apply_apply k
    change Fin.natAdd 2 (τ⁻¹ ⟨(Fin.natAdd 2 (τ k)).val - 2, by omega⟩) = i
    rw [hsub, hcancel]
    apply Fin.ext; rw [Fin.val_natAdd]; dsimp only [k]; omega

private def liftC2ProdSymFour (p : Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)) :
    c2ProdSymFourInS6 :=
  ⟨{ toFun := liftPermFun p.1 p.2
     invFun := liftPermFun p.1 p.2⁻¹
     left_inv := liftPermFun_left_inv p.1 p.2
     right_inv := fun i ↦ by simpa only [inv_inv] using liftPermFun_left_inv p.1 p.2⁻¹ i },
   fun i ↦ by
     change (liftPermFun p.1 p.2 i).val < 2 ↔ i.val < 2
     dsimp only [liftPermFun]
     split_ifs with hi hz
     · exact Iff.rfl
     · dsimp only; omega
     · rw [Fin.val_natAdd]; omega⟩

/-- Explicit multiplicative isomorphism between `c2ProdSymFourInS6 ≤ Equiv.Perm (Fin 6)` and
`Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)`. -/
def c2ProdSymFourInS6MulEquiv :
    c2ProdSymFourInS6 ≃* Multiplicative (ZMod 2) × Equiv.Perm (Fin 4) where
  toFun σ := (Multiplicative.ofAdd ((σ.1 0).val : ZMod 2), restrictPermFour σ)
  invFun := liftC2ProdSymFour
  left_inv σ := by
    ext i
    change (liftPermFun (Multiplicative.ofAdd ((σ.1 0).val : ZMod 2)) (restrictPermFour σ) i).val =
      (σ.1 i).val
    by_cases hi : i.val < 2
    · rcases val_zero_or_one_of_lt_two hi with rfl | rfl
      · rcases val_zero_or_one_of_lt_two ((σ.2 0).mpr (by decide)) with hs0 | hs0 <;>
          simp [liftPermFun, hs0]
      · rcases val_zero_or_one_of_lt_two ((σ.2 0).mpr (by decide)) with hs0 | hs0
        · have hs1 : σ.1 1 = 1 := by
            rcases val_zero_or_one_of_lt_two ((σ.2 1).mpr (by decide)) with h | h
            · exact absurd (σ.1.injective (h.trans hs0.symm)) (by decide)
            · exact h
          simp [liftPermFun, hs0, hs1]
        · have hs1 : σ.1 1 = 0 := by
            rcases val_zero_or_one_of_lt_two ((σ.2 1).mpr (by decide)) with h | h
            · exact h
            · exact absurd (σ.1.injective (h.trans hs0.symm)) (by decide)
          simp [liftPermFun, hs0, hs1]
    · let j : Fin 4 := ⟨i.val - 2, by omega⟩
      have hij : i = Fin.natAdd 2 j := by
        apply Fin.ext; rw [Fin.val_natAdd]; dsimp only [j]; omega
      have hge := not_val_apply_natAdd_lt_two σ j
      dsimp only [liftPermFun]
      split_ifs
      rw [Fin.val_natAdd]
      change 2 + ((σ.1 (Fin.natAdd 2 j)).val - 2) = (σ.1 i).val
      rw [← hij] at hge ⊢; omega
  right_inv p := by
    rcases p with ⟨z, τ⟩
    refine Prod.ext ?_ ?_
    · apply Multiplicative.toAdd.injective
      change ((liftPermFun z τ 0).val : ZMod 2) = Multiplicative.toAdd z
      by_cases hz : Multiplicative.toAdd z = 0
      · simp [liftPermFun, hz]
      · have hlt : (Multiplicative.toAdd z).val < 2 := ZMod.val_lt _
        have hne : (Multiplicative.toAdd z).val ≠ 0 := by rwa [ne_eq, ZMod.val_eq_zero]
        have hz1 : Multiplicative.toAdd z = 1 :=
          ZMod.val_injective 2 (by change (Multiplicative.toAdd z).val = 1; omega)
        simp [liftPermFun, hz1]
    · ext j
      have hout : ¬ (Fin.natAdd 2 j).val < 2 := by rw [Fin.val_natAdd]; omega
      change (liftPermFun z τ (Fin.natAdd 2 j)).val - 2 = (τ j).val
      dsimp only [liftPermFun]
      split_ifs with h1 h2
      · exact absurd h1 hout
      · exact absurd h1 hout
      · have hj : (⟨(Fin.natAdd 2 j).val - 2, by omega⟩ : Fin 4) = j := by
          apply Fin.ext; dsimp only; rw [Fin.val_natAdd]; omega
        change (Fin.natAdd 2 (τ ⟨(Fin.natAdd 2 j).val - 2, by omega⟩)).val - 2 = (τ j).val
        rw [hj, Fin.val_natAdd]; omega
  map_mul' σ τ := by
    refine Prod.ext ?_ ?_
    · apply Multiplicative.toAdd.injective
      simp only [toAdd_ofAdd]
      change ((σ.1 (τ.1 0)).val : ZMod 2) = ((σ.1 0).val : ZMod 2) + ((τ.1 0).val : ZMod 2)
      rcases val_zero_or_one_of_lt_two ((τ.2 0).mpr (by decide)) with ht0 | ht0
      · rw [ht0]; simp
      · rcases val_zero_or_one_of_lt_two ((σ.2 0).mpr (by decide)) with hs0 | hs0
        · have hs1 : σ.1 1 = 1 := by
            rcases val_zero_or_one_of_lt_two ((σ.2 1).mpr (by decide)) with h | h
            · exact absurd (σ.1.injective (h.trans hs0.symm)) (by decide)
            · exact h
          rw [ht0, hs1, hs0]; decide
        · have hs1 : σ.1 1 = 0 := by
            rcases val_zero_or_one_of_lt_two ((σ.2 1).mpr (by decide)) with h | h
            · exact h
            · exact absurd (σ.1.injective (h.trans hs0.symm)) (by decide)
          rw [ht0, hs1, hs0]; decide
    · ext j
      have hge := not_val_apply_natAdd_lt_two τ j
      have heq : (Fin.natAdd 2 (restrictPermFour τ j) : Fin 6) = τ.1 (Fin.natAdd 2 j) := by
        apply Fin.ext
        rw [Fin.val_natAdd]
        change 2 + ((τ.1 (Fin.natAdd 2 j)).val - 2) = (τ.1 (Fin.natAdd 2 j)).val
        omega
      change (σ.1 (τ.1 (Fin.natAdd 2 j))).val - 2 =
        (σ.1 (Fin.natAdd 2 (restrictPermFour τ j))).val - 2
      rw [heq]

/-- `c2ProdSymFourInS6` has cardinality `48`. -/
theorem natCard_c2ProdSymFourInS6 : Nat.card c2ProdSymFourInS6 = 48 := by
  rw [Nat.card_congr c2ProdSymFourInS6MulEquiv.toEquiv, natCard_c2_prod_sym4]

/-- `c2ProdSymFourInS6` is not a simple group. -/
theorem not_isSimpleGroup_c2ProdSymFourInS6 : ¬ IsSimpleGroup c2ProdSymFourInS6 := by
  intro hS
  let φ := (MonoidHom.fst (Multiplicative (ZMod 2)) (Equiv.Perm (Fin 4))).comp
    c2ProdSymFourInS6MulEquiv.toMonoidHom
  rcases hS.eq_bot_or_eq_top_of_normal φ.ker with hbot | htop
  · let x := c2ProdSymFourInS6MulEquiv.symm (1, Equiv.swap (0 : Fin 4) 1)
    have hx : x ∈ φ.ker := by change (c2ProdSymFourInS6MulEquiv x).1 = 1; simp [x]
    rw [hbot, Subgroup.mem_bot] at hx
    have heq := congrArg c2ProdSymFourInS6MulEquiv hx
    simp only [x, MulEquiv.apply_symm_apply, map_one, Prod.ext_iff] at heq
    exact absurd (congrArg (fun σ : Equiv.Perm (Fin 4) ↦ σ 0) heq.2) (by decide)
  · let y := c2ProdSymFourInS6MulEquiv.symm (Multiplicative.ofAdd 1, 1)
    have hy : y ∈ φ.ker := by rw [htop]; exact Subgroup.mem_top _
    change (c2ProdSymFourInS6MulEquiv y).1 = 1 at hy
    simp only [y, MulEquiv.apply_symm_apply] at hy
    exact absurd (congrArg Multiplicative.toAdd hy) (by decide)

end C2ProdSymFour

/-! ### 4. Realizations `(4, 6, 6, 6, 6)` and `(6, 6, 6, 6, 16)` in $C_2 \times S_4$ -/
section C2ProdSymFourExamples

private def c2Gen : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1

private instance instDecidableEqC2 : DecidableEq (Multiplicative (ZMod 2)) :=
  fun a b ↦ decidable_of_iff (Multiplicative.toAdd a = Multiplicative.toAdd b)
    Multiplicative.toAdd.injective.eq_iff

private def c2Sym4AGenSet : Finset (Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)) :=
  {(1, c[0, 1, 2]), (1, c[1, 2, 3])}
private def c2Sym4PGenSet : Finset (Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)) :=
  {(1, Equiv.swap 0 3), (1, Equiv.swap 1 2), (1, Equiv.swap 0 1 * Equiv.swap 2 3)}
private def c2Sym4QGenSet : Finset (Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)) :=
  {(c2Gen, c[0, 1, 2, 3]), (c2Gen, Equiv.swap 0 2)}
private def c2Sym4RGenSet : Finset (Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)) :=
  {(c2Gen, 1), (1, Equiv.swap 0 1 * Equiv.swap 2 3), (1, Equiv.swap 0 2 * Equiv.swap 1 3)}

/-- The subgroup `A` of order `12` and index `4` in
`Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)` generated by `(1, (0 1 2))` and `(1, (1 2 3))`. -/
def c2SymFourSubgroupA : Subgroup (Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)) :=
  Subgroup.closure {(1, c[0, 1, 2]), (1, c[1, 2, 3])}
/-- The subgroup `P` of order `8` and index `6` in
`Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)` generated by `(1, (0 3))`, `(1, (1 2))`, and
`(1, (0 1)(2 3))`. -/
def c2SymFourSubgroupP : Subgroup (Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)) :=
  Subgroup.closure
    {(1, Equiv.swap 0 3), (1, Equiv.swap 1 2), (1, Equiv.swap 0 1 * Equiv.swap 2 3)}
/-- The subgroup `Q` of order `8` and index `6` in
`Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)` generated by `(ofAdd 1, (0 1 2 3))` and
`(ofAdd 1, (0 2))`. -/
def c2SymFourSubgroupQ : Subgroup (Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)) :=
  Subgroup.closure
    {(Multiplicative.ofAdd 1, c[0, 1, 2, 3]), (Multiplicative.ofAdd 1, Equiv.swap 0 2)}
/-- The subgroup `R` of order `8` and index `6` in
`Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)` generated by `(ofAdd 1, 1)`, `(1, (0 1)(2 3))`, and
`(1, (0 2)(1 3))`. -/
def c2SymFourSubgroupR : Subgroup (Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)) :=
  Subgroup.closure
    {(Multiplicative.ofAdd 1, 1), (1, Equiv.swap 0 1 * Equiv.swap 2 3),
     (1, Equiv.swap 0 2 * Equiv.swap 1 3)}

/-- `c2SymFourSubgroupA` has index `4` in `Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)`. -/
@[simp] theorem index_c2SymFourSubgroupA : c2SymFourSubgroupA.index = 4 :=
  index_eq_of_iterClosure (gens := c2Sym4AGenSet) (k := 4)
    (by simp [c2SymFourSubgroupA, c2Sym4AGenSet])
    natCard_c2_prod_sym4 (by decide) (by decide) (by decide)
/-- `c2SymFourSubgroupP` has index `6` in `Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)`. -/
@[simp] theorem index_c2SymFourSubgroupP : c2SymFourSubgroupP.index = 6 :=
  index_eq_of_iterClosure (gens := c2Sym4PGenSet) (k := 3)
    (by simp [c2SymFourSubgroupP, c2Sym4PGenSet])
    natCard_c2_prod_sym4 (by decide) (by decide) (by decide)
/-- `c2SymFourSubgroupQ` has index `6` in `Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)`. -/
@[simp] theorem index_c2SymFourSubgroupQ : c2SymFourSubgroupQ.index = 6 :=
  index_eq_of_iterClosure (gens := c2Sym4QGenSet) (k := 3)
    (by simp [c2SymFourSubgroupQ, c2Sym4QGenSet, c2Gen])
    natCard_c2_prod_sym4 (by decide) (by decide) (by decide)
/-- `c2SymFourSubgroupR` has index `6` in `Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)`. -/
@[simp] theorem index_c2SymFourSubgroupR : c2SymFourSubgroupR.index = 6 :=
  index_eq_of_iterClosure (gens := c2Sym4RGenSet) (k := 3)
    (by simp [c2SymFourSubgroupR, c2Sym4RGenSet, c2Gen])
    natCard_c2_prod_sym4 (by decide) (by decide) (by decide)

/-- The `5`-tuple of subgroups `![A, P, P, Q, R]` of
`Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)` of indices `![4, 6, 6, 6, 6]`. -/
def fourSixSixSixSixSubgroup :
    Fin 5 → Subgroup (Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)) :=
  ![c2SymFourSubgroupA, c2SymFourSubgroupP, c2SymFourSubgroupP, c2SymFourSubgroupQ,
    c2SymFourSubgroupR]
/-- Left-coset representatives in `Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)` for
`fourSixSixSixSixSubgroup`: `(ofAdd 1, 1)`, `(1, 1)`, `(1, (1 2 3))`, `(ofAdd 1, (1 2))`, and
`(ofAdd 1, (0 2 1 3))`. -/
def fourSixSixSixSixRep : Fin 5 → Multiplicative (ZMod 2) × Equiv.Perm (Fin 4) :=
  ![(Multiplicative.ofAdd 1, 1), (1, 1), (1, c[1, 2, 3]),
    (Multiplicative.ofAdd 1, Equiv.swap 1 2), (Multiplicative.ofAdd 1, c[0, 2, 1, 3])]
/-- Each subgroup in `fourSixSixSixSixSubgroup` has the matching index in `![4, 6, 6, 6, 6]`. -/
@[simp] theorem index_fourSixSixSixSixSubgroup (i : Fin 5) :
    (fourSixSixSixSixSubgroup i).index = (![4, 6, 6, 6, 6] : Fin 5 → ℕ) i := by
  fin_cases i <;> simp [fourSixSixSixSixSubgroup]

/-- The five left cosets of `fourSixSixSixSixSubgroup` with representatives `fourSixSixSixSixRep`
are pairwise disjoint in `Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)`. -/
theorem pairwiseDisjoint_fourSixSixSixSix :
    Set.PairwiseDisjoint Set.univ fun i ↦
      fourSixSixSixSixRep i •
        (fourSixSixSixSixSubgroup i : Set (Multiplicative (ZMod 2) × Equiv.Perm (Fin 4))) := by
  let gens : Fin 5 → Finset (Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)) :=
    ![c2Sym4AGenSet, c2Sym4PGenSet, c2Sym4PGenSet, c2Sym4QGenSet, c2Sym4RGenSet]
  refine pairwiseDisjoint_of_iterClosure (gens := gens) (k := 4) (fun i ↦ ?_) (by decide)
    (by decide)
  fin_cases i <;> simp [fourSixSixSixSixSubgroup, gens, c2SymFourSubgroupA, c2SymFourSubgroupP,
    c2SymFourSubgroupQ, c2SymFourSubgroupR, c2Sym4AGenSet, c2Sym4PGenSet, c2Sym4QGenSet,
    c2Sym4RGenSet, c2Gen]

/-- The tuple `(4, 6, 6, 6, 6)` is `(Multiplicative (ZMod 2) × Equiv.Perm (Fin 4))`-harmonic. -/
theorem isGHarmonic_four_six_six_six_six :
    IsGHarmonic (Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)) ![4, 6, 6, 6, 6] :=
  IsGHarmonic.of_finite fourSixSixSixSixSubgroup fourSixSixSixSixRep
    index_fourSixSixSixSixSubgroup pairwiseDisjoint_fourSixSixSixSix
/-- The tuple `(4, 6, 6, 6, 6)` is not $\mathbb{Z}$-harmonic. -/
theorem not_isZHarmonic_four_six_six_six_six : ¬ IsZHarmonic ![4, 6, 6, 6, 6] :=
  not_isZHarmonic_of_four_six_gcd_two (i₁ := 1) (i₂ := 2) (i₃ := 3) (i₄ := 4) (ix := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl
/-- The tuple `(4, 6, 6, 6, 6)` is `(Multiplicative (ZMod 2) × Equiv.Perm (Fin 4))`-harmonic and
not $\mathbb{Z}$-harmonic. -/
theorem isGHarmonic_and_not_isZHarmonic_four_six_six_six_six :
    IsGHarmonic (Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)) ![4, 6, 6, 6, 6] ∧
      ¬ IsZHarmonic ![4, 6, 6, 6, 6] :=
  ⟨isGHarmonic_four_six_six_six_six, not_isZHarmonic_four_six_six_six_six⟩
/-- The tuple `(4, 6, 6, 6, 6)` is `c2ProdSymFourInS6`-harmonic and not $\mathbb{Z}$-harmonic. -/
theorem isGHarmonic_and_not_isZHarmonic_four_six_six_six_six_in_s6 :
    IsGHarmonic c2ProdSymFourInS6 ![4, 6, 6, 6, 6] ∧ ¬ IsZHarmonic ![4, 6, 6, 6, 6] :=
  ⟨(MulEquiv.isGHarmonic_iff c2ProdSymFourInS6MulEquiv).mpr isGHarmonic_four_six_six_six_six,
    not_isZHarmonic_four_six_six_six_six⟩

private def c2Sym4K1GenSet : Finset (Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)) :=
  {(c2Gen, c[0, 3, 1, 2]), (c2Gen, Equiv.swap 0 2 * Equiv.swap 1 3)}
private def c2Sym4K2GenSet : Finset (Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)) :=
  {(1, Equiv.swap 0 3), (1, c[0, 2, 3, 1])}
private def c2Sym4K3GenSet : Finset (Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)) :=
  {(c2Gen, c[0, 3, 1, 2]), (c2Gen, Equiv.swap 0 1)}
private def c2Sym4K4GenSet : Finset (Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)) :=
  {(c2Gen, 1), (c2Gen, Equiv.swap 0 2 * Equiv.swap 1 3),
   (c2Gen, Equiv.swap 0 3 * Equiv.swap 1 2)}
private def c2Sym4CGenSet : Finset (Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)) :=
  {(1, c[1, 3, 2])}

/-- The subgroup `K₁` of order `8` and index `6` in
`Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)` generated by `(ofAdd 1, (0 3 1 2))` and
`(ofAdd 1, (0 2)(1 3))`. -/
def c2SymFourSubgroupK1 : Subgroup (Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)) :=
  Subgroup.closure
    {(Multiplicative.ofAdd 1, c[0, 3, 1, 2]),
     (Multiplicative.ofAdd 1, Equiv.swap 0 2 * Equiv.swap 1 3)}
/-- The subgroup `K₂` of order `8` and index `6` in
`Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)` generated by `(1, (0 3))` and `(1, (0 2 3 1))`. -/
def c2SymFourSubgroupK2 : Subgroup (Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)) :=
  Subgroup.closure {(1, Equiv.swap 0 3), (1, c[0, 2, 3, 1])}
/-- The subgroup `K₃` of order `8` and index `6` in
`Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)` generated by `(ofAdd 1, (0 3 1 2))` and
`(ofAdd 1, (0 1))`. -/
def c2SymFourSubgroupK3 : Subgroup (Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)) :=
  Subgroup.closure
    {(Multiplicative.ofAdd 1, c[0, 3, 1, 2]), (Multiplicative.ofAdd 1, Equiv.swap 0 1)}
/-- The subgroup `K₄` of order `8` and index `6` in
`Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)` generated by `(ofAdd 1, 1)`,
`(ofAdd 1, (0 2)(1 3))`, and `(ofAdd 1, (0 3)(1 2))`. -/
def c2SymFourSubgroupK4 : Subgroup (Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)) :=
  Subgroup.closure
    {(Multiplicative.ofAdd 1, 1), (Multiplicative.ofAdd 1, Equiv.swap 0 2 * Equiv.swap 1 3),
     (Multiplicative.ofAdd 1, Equiv.swap 0 3 * Equiv.swap 1 2)}
/-- The cyclic subgroup `C` of order `3` and index `16` in
`Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)` generated by `(1, (1 3 2))`. -/
def c2SymFourSubgroupC : Subgroup (Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)) :=
  Subgroup.closure {(1, c[1, 3, 2])}

/-- `c2SymFourSubgroupK1` has index `6` in `Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)`. -/
@[simp] theorem index_c2SymFourSubgroupK1 : c2SymFourSubgroupK1.index = 6 :=
  index_eq_of_iterClosure (gens := c2Sym4K1GenSet) (k := 3)
    (by simp [c2SymFourSubgroupK1, c2Sym4K1GenSet, c2Gen])
    natCard_c2_prod_sym4 (by decide) (by decide) (by decide)
/-- `c2SymFourSubgroupK2` has index `6` in `Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)`. -/
@[simp] theorem index_c2SymFourSubgroupK2 : c2SymFourSubgroupK2.index = 6 :=
  index_eq_of_iterClosure (gens := c2Sym4K2GenSet) (k := 3)
    (by simp [c2SymFourSubgroupK2, c2Sym4K2GenSet])
    natCard_c2_prod_sym4 (by decide) (by decide) (by decide)
/-- `c2SymFourSubgroupK3` has index `6` in `Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)`. -/
@[simp] theorem index_c2SymFourSubgroupK3 : c2SymFourSubgroupK3.index = 6 :=
  index_eq_of_iterClosure (gens := c2Sym4K3GenSet) (k := 3)
    (by simp [c2SymFourSubgroupK3, c2Sym4K3GenSet, c2Gen])
    natCard_c2_prod_sym4 (by decide) (by decide) (by decide)
/-- `c2SymFourSubgroupK4` has index `6` in `Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)`. -/
@[simp] theorem index_c2SymFourSubgroupK4 : c2SymFourSubgroupK4.index = 6 :=
  index_eq_of_iterClosure (gens := c2Sym4K4GenSet) (k := 3)
    (by simp [c2SymFourSubgroupK4, c2Sym4K4GenSet, c2Gen])
    natCard_c2_prod_sym4 (by decide) (by decide) (by decide)
/-- `c2SymFourSubgroupC` has index `16` in `Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)`. -/
@[simp] theorem index_c2SymFourSubgroupC : c2SymFourSubgroupC.index = 16 :=
  index_eq_of_iterClosure (gens := c2Sym4CGenSet) (k := 2)
    (by simp [c2SymFourSubgroupC, c2Sym4CGenSet])
    natCard_c2_prod_sym4 (by decide) (by decide) (by decide)

/-- The `5`-tuple of subgroups `![K₁, K₂, K₃, K₄, C]` of
`Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)` of indices `![6, 6, 6, 6, 16]`. -/
def sixSixSixSixSixteenSubgroup :
    Fin 5 → Subgroup (Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)) :=
  ![c2SymFourSubgroupK1, c2SymFourSubgroupK2, c2SymFourSubgroupK3, c2SymFourSubgroupK4,
    c2SymFourSubgroupC]
/-- Left-coset representatives in `Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)` for
`sixSixSixSixSixteenSubgroup`: `(1, 1)`, `(1, (0 1 2 3))`, `(ofAdd 1, (0 2))`,
`(ofAdd 1, (0 3))`, and `(ofAdd 1, 1)`. -/
def sixSixSixSixSixteenRep : Fin 5 → Multiplicative (ZMod 2) × Equiv.Perm (Fin 4) :=
  ![(1, 1), (1, c[0, 1, 2, 3]), (Multiplicative.ofAdd 1, Equiv.swap 0 2),
    (Multiplicative.ofAdd 1, Equiv.swap 0 3), (Multiplicative.ofAdd 1, 1)]
/-- Each subgroup in `sixSixSixSixSixteenSubgroup` has the matching index in `![6, 6, 6, 6, 16]`. -/
@[simp] theorem index_sixSixSixSixSixteenSubgroup (i : Fin 5) :
    (sixSixSixSixSixteenSubgroup i).index = (![6, 6, 6, 6, 16] : Fin 5 → ℕ) i := by
  fin_cases i <;> simp [sixSixSixSixSixteenSubgroup]

/-- The five left cosets of `sixSixSixSixSixteenSubgroup` with representatives
`sixSixSixSixSixteenRep` are pairwise disjoint in `Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)`. -/
theorem pairwiseDisjoint_sixSixSixSixSixteen :
    Set.PairwiseDisjoint Set.univ fun i ↦
      sixSixSixSixSixteenRep i •
        (sixSixSixSixSixteenSubgroup i : Set (Multiplicative (ZMod 2) × Equiv.Perm (Fin 4))) := by
  let gens : Fin 5 → Finset (Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)) :=
    ![c2Sym4K1GenSet, c2Sym4K2GenSet, c2Sym4K3GenSet, c2Sym4K4GenSet, c2Sym4CGenSet]
  refine pairwiseDisjoint_of_iterClosure (gens := gens) (k := 3) (fun i ↦ ?_) (by decide)
    (by decide)
  fin_cases i <;> simp [sixSixSixSixSixteenSubgroup, gens, c2SymFourSubgroupK1,
    c2SymFourSubgroupK2, c2SymFourSubgroupK3, c2SymFourSubgroupK4, c2SymFourSubgroupC,
    c2Sym4K1GenSet, c2Sym4K2GenSet, c2Sym4K3GenSet, c2Sym4K4GenSet, c2Sym4CGenSet, c2Gen]

/-- The tuple `(6, 6, 6, 6, 16)` is `(Multiplicative (ZMod 2) × Equiv.Perm (Fin 4))`-harmonic. -/
theorem isGHarmonic_six_six_six_six_sixteen :
    IsGHarmonic (Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)) ![6, 6, 6, 6, 16] :=
  IsGHarmonic.of_finite sixSixSixSixSixteenSubgroup sixSixSixSixSixteenRep
    index_sixSixSixSixSixteenSubgroup pairwiseDisjoint_sixSixSixSixSixteen
/-- The tuple `(6, 6, 6, 6, 16)` is not $\mathbb{Z}$-harmonic. -/
theorem not_isZHarmonic_six_six_six_six_sixteen : ¬ IsZHarmonic ![6, 6, 6, 6, 16] :=
  not_isZHarmonic_of_four_six_gcd_two (i₁ := 0) (i₂ := 1) (i₃ := 2) (i₄ := 3) (ix := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl
/-- The tuple `(6, 6, 6, 6, 16)` is `(Multiplicative (ZMod 2) × Equiv.Perm (Fin 4))`-harmonic and
not $\mathbb{Z}$-harmonic. -/
theorem isGHarmonic_and_not_isZHarmonic_six_six_six_six_sixteen :
    IsGHarmonic (Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)) ![6, 6, 6, 6, 16] ∧
      ¬ IsZHarmonic ![6, 6, 6, 6, 16] :=
  ⟨isGHarmonic_six_six_six_six_sixteen, not_isZHarmonic_six_six_six_six_sixteen⟩
/-- The tuple `(6, 6, 6, 6, 16)` is `c2ProdSymFourInS6`-harmonic and not $\mathbb{Z}$-harmonic. -/
theorem isGHarmonic_and_not_isZHarmonic_six_six_six_six_sixteen_in_s6 :
    IsGHarmonic c2ProdSymFourInS6 ![6, 6, 6, 6, 16] ∧ ¬ IsZHarmonic ![6, 6, 6, 6, 16] :=
  ⟨(MulEquiv.isGHarmonic_iff c2ProdSymFourInS6MulEquiv).mpr isGHarmonic_six_six_six_six_sixteen,
    not_isZHarmonic_six_six_six_six_sixteen⟩

end C2ProdSymFourExamples
end Papers.arxiv_2608_15873
