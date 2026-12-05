module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sofía Garzón Mora, Christian Haase,
   "Containments of Tensor Network Varieties", arXiv:2601.19805v1,
   https://arxiv.org/abs/2601.19805. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2601_19805.ContainmentExponents
public import Papers.arxiv_2601_19805.HackbuschConjecture

import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Worked Plane-Tree Examples, Statement Discrepancy Counterexamples, and Non-Vacuity

Worked examples, figures, finite-dimensional saturation remarks, infinite-dimensional joint
non-vacuity witnesses on `Polynomial 𝕜`, and statement-discrepancy counterexamples from Sofía
Garzón Mora and Christian Haase, *Containments of Tensor Network Varieties* (`arXiv:2601.19805v1`):

* Six-leaf plane tree `exampleSixLeafPlaneTree` (`fig:ex-label`) and non-sharpness pair
  `nonSharpPlaneTreeA`, `nonSharpPlaneTreeB` (`fig:bound-not-sharp`, Remark 4.8).
* Four-leaf comparison matrix on `Fin 4`: identity-permutation exponent `1` vs. `Equiv.swap 1 2`
  exponent `2` with concrete non-inclusion (`§5.1`).
* Eight-leaf plane tree `exampleEightLeafPlaneTree` (`fig:example8leaves`, Remark 5.1) compared
  with `T𝒯_8`: `posetCoverBound = 2` at `01101`, `3` at `01100`, and tight matching lower bound `3`.
* Compiling `README.md#formalization-notes` counterexamples: non-asymptotic `TriviallyContained` vs.
  `TriviallyContainedBounded`, universal `≤ 2` collapse of `literalPosetExponent`, interior
  singleton DOAD sets of `T𝒯_3`, and the `Equiv.swap 1 2` four-leaf refutation.
* Rank unboundedness of `Polynomial 𝕜`, general matching exponent lower bounds, IP feasibility,
  finite-dimensional ambient saturation, and joint non-vacuity on `Polynomial ℝ`.

## Main declarations

* `Papers.arxiv_2601_19805.natCast_le_rank_polynomial`,
  `Papers.arxiv_2601_19805.le_of_isTensorNetworkExponent_of_leafMatching`,
  `Papers.arxiv_2601_19805.one_le_of_isTensorNetworkExponent`
* `Papers.arxiv_2601_19805.exampleSixLeafPlaneTree`,
  `Papers.arxiv_2601_19805.heights_exampleSixLeafPlaneTree`,
  `Papers.arxiv_2601_19805.nonSharpPlaneTreeA`, `Papers.arxiv_2601_19805.nonSharpPlaneTreeB`,
  `Papers.arxiv_2601_19805.symmetricHeightMax_nonSharpPlaneTreeA`,
  `Papers.arxiv_2601_19805.doadSets_nonSharpB_subset_nonSharpA`,
  `Papers.arxiv_2601_19805.isTensorNetworkExponent_nonSharpA_nonSharpB_one`
* `Papers.arxiv_2601_19805.doadSets_hierarchicalTree_two_eq_trainTrackTree_four`,
  `Papers.arxiv_2601_19805.posetExponent_and_exponent_one_four_leaf_id`,
  `Papers.arxiv_2601_19805.posetExponent_four_leaf_swap_eq_two`,
  `Papers.arxiv_2601_19805.not_tns_four_leaf_swap_subset`,
  `Papers.arxiv_2601_19805.not_isTensorNetworkExponent_four_leaf_swap_one`
* `Papers.arxiv_2601_19805.exampleEightLeafPlaneTree`,
  `Papers.arxiv_2601_19805.posetCoverBound_exampleEightLeaf_leaf3`,
  `Papers.arxiv_2601_19805.posetCoverBound_exampleEightLeaf_leaf2`,
  `Papers.arxiv_2601_19805.posetExponent_exampleEightLeaf_trainTrack`,
  `Papers.arxiv_2601_19805.not_tns_exampleEightLeaf_subset_trainTrack`
* `Papers.arxiv_2601_19805.not_tns_scaleNetwork_subset_containment_counterexample`,
  `Papers.arxiv_2601_19805.literalPosetExponent`,
  `Papers.arxiv_2601_19805.literalPosetExponent_le_two`,
  `Papers.arxiv_2601_19805.not_isTensorNetworkExponent_literalPosetExponent_exampleEightLeaf`,
  `Papers.arxiv_2601_19805.singleton_interior_mem_doadSets_trainTrackTree_three`
* `Papers.arxiv_2601_19805.nonempty_ipSolution_iff_posetExponent_le`,
  `Papers.arxiv_2601_19805.exists_tns_scaleNetwork_eq_univ_of_finite`,
  `Papers.arxiv_2601_19805.joint_nonvacuity_polynomial_real`

## Source correspondence & errata

* Sections 2.4 (`main.tex` 658–670), 3.1 (739–784), 4.1 (805–872), 4.2 (1104–1169), 5.1
  (1218–1291), 5.2 (1361–1395), and 6 (1402–1416).
* Counterexamples for `README.md#formalization-notes` (`main.tex` lines 658–670, 743–755,
  851–856, 870, 1218–1226, and 1284–1290).
-/

public section

namespace Papers.arxiv_2601_19805

open scoped TensorProduct

universe u v w w'

/-! ### 0. Internal Helpers for Plane-Tree Addresses, Subtree Lists, and Matching Bounds -/

private def findLeafCode {α : Type*} [DecidableEq α] : BinaryTreeShape α → α → List Bool
  | .leaf _, _ => []
  | .branch l r, a =>
      if a ∈ l.leafLabels then false :: findLeafCode l a else true :: findLeafCode r a

private theorem subtreeAt_findLeafCode {α : Type*} [DecidableEq α] (t : BinaryTreeShape α)
    {a : α} (ha : a ∈ t.leafLabels) : subtreeAt t (findLeafCode t a) = some (.leaf a) := by
  induction t with
  | leaf x =>
    simp only [BinaryTreeShape.leafLabels_leaf, List.mem_singleton] at ha; simp [findLeafCode, ha]
  | branch l r ihl ihr =>
    rw [BinaryTreeShape.leafLabels_branch, List.mem_append] at ha; dsimp only [findLeafCode]
    split_ifs with hl
    · rw [subtreeAt_branch_false]; exact ihl hl
    · rw [subtreeAt_branch_true]; exact ihr (ha.resolve_left hl)

private theorem planeLeafAddress_eq_findLeafCode {L : Type u} [DecidableEq L]
    (P : BinaryTreeShape L) (hP : IsPlaneTreeOn L P) (ℓ : L) :
    planeLeafAddress P hP ℓ = findLeafCode P ℓ :=
  (planeLeafAddress_eq_iff P hP ℓ _).mpr
    (subtreeAt_findLeafCode P (((isPlaneTreeOn_iff P).mp hP).2 ℓ))

private def rawCodeHeight (code : List Bool) : ℕ :=
  (code.reverse.dropWhile (· == true)).count true

private def rawDualCodeHeight (code : List Bool) : ℕ := rawCodeHeight (code.map (!·))

private theorem planeLeafHeight_eq_rawCodeHeight {L : Type u} [DecidableEq L]
    (P : BinaryTreeShape L) (hP : IsPlaneTreeOn L P) (ℓ : L) :
    planeLeafHeight P hP ℓ = rawCodeHeight (findLeafCode P ℓ) := by
  rw [planeLeafHeight_def, planeLeafAddress_eq_findLeafCode, codeHeight_def, rawCodeHeight]

private theorem planeLeafDualHeight_eq_rawDualCodeHeight {L : Type u} [DecidableEq L]
    (P : BinaryTreeShape L) (hP : IsPlaneTreeOn L P) (ℓ : L) :
    planeLeafDualHeight P hP ℓ = rawDualCodeHeight (findLeafCode P ℓ) := by
  rw [planeLeafDualHeight_def, planeLeafAddress_eq_findLeafCode, dualCodeHeight_def, codeHeight_def,
    rawDualCodeHeight, rawCodeHeight]

private theorem symmetricHeightMax_eq_sup_raw {n : ℕ} (P : BinaryTreeShape (Fin n))
    (hP : IsOrderedPlaneTree n P) :
    symmetricHeightMax n P hP =
      Finset.univ.sup fun i : Fin (n - 1) ↦
        min (rawCodeHeight (findLeafCode P ⟨i.1, by omega⟩))
          (rawDualCodeHeight (findLeafCode P ⟨i.1 + 1, by omega⟩)) := by
  rw [symmetricHeightMax_def]; congr 1; ext i
  rw [planeLeafHeight_eq_rawCodeHeight, planeLeafDualHeight_eq_rawDualCodeHeight]

private def subtreesOf {α : Type u} : BinaryTreeShape α → List (List α)
  | .leaf a => [[a]]
  | .branch l r => (l.leafLabels ++ r.leafLabels) :: (subtreesOf l ++ subtreesOf r)

private theorem mem_subtreesOf_iff {α : Type u} (t : BinaryTreeShape α) (ls : List α) :
    ls ∈ subtreesOf t ↔
      ∃ (p : List Bool) (sub : BinaryTreeShape α),
        subtreeAt t p = some sub ∧ sub.leafLabels = ls := by
  induction t with
  | leaf a =>
    simp only [subtreesOf, List.mem_singleton]
    refine ⟨fun h ↦ ⟨[], .leaf a, subtreeAt_nil _, h.symm⟩, fun ⟨p, sub, hp, hls⟩ ↦ ?_⟩
    cases p with
    | nil => rw [subtreeAt_nil, Option.some.injEq] at hp; subst hp; exact hls.symm
    | cons _ _ => simp at hp
  | branch l r ihl ihr =>
    simp only [subtreesOf, List.mem_cons, List.mem_append, ihl, ihr]
    constructor
    · rintro (rfl | ⟨p, sub, hp, rfl⟩ | ⟨p, sub, hp, rfl⟩)
      · exact ⟨[], .branch l r, subtreeAt_nil _, rfl⟩
      · exact ⟨false :: p, sub, by rwa [subtreeAt_branch_false], rfl⟩
      · exact ⟨true :: p, sub, by rwa [subtreeAt_branch_true], rfl⟩
    · rintro ⟨p, sub, hp, rfl⟩
      cases p with
      | nil => rw [subtreeAt_nil, Option.some.injEq] at hp; subst hp; exact Or.inl rfl
      | cons b bs => cases b <;>
          [exact Or.inr (Or.inl ⟨bs, sub, by simpa using hp, rfl⟩);
           exact Or.inr (Or.inr ⟨bs, sub, by simpa using hp, rfl⟩)]

private theorem mem_doadSets_planeToFullBinaryTree_iff_subtreesOf {L : Type u}
    (P : BinaryTreeShape L) (hP : IsPlaneTreeOn L P) (S : Set L) :
    S ∈ (planeToFullBinaryTree P hP).doadSets ↔
      ∃ ls ∈ subtreesOf P, S = {ℓ : L | ℓ ∈ ls} ∨ S = {ℓ : L | ℓ ∉ ls} := by
  let T := planeToFullBinaryTree P hP; rw [T.mem_doadSets_iff]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨sub, hsub⟩ := Option.isSome_iff_exists.mp (isSome_subtreeAt_planeVertexCode v)
    refine ⟨sub.leafLabels, (mem_subtreesOf_iff P _).mpr ⟨planeVertexCode v, sub, hsub, rfl⟩, ?_⟩
    have hdesc := descendantLeaves_planeToFullBinaryTree_eq v hsub
    exact hv.elim (fun h ↦ Or.inl (h ▸ hdesc))
      (fun h ↦ Or.inr (by rw [h, T.antiDescendantLeaves_def, hdesc]; rfl))
  · rintro ⟨ls, hls, hS⟩
    obtain ⟨p, sub, hp, rfl⟩ := (mem_subtreesOf_iff P ls).mp hls
    obtain ⟨v, hv⟩ := exists_planeVertex_of_subtreeAt P hP p hp
    have hdesc := descendantLeaves_planeToFullBinaryTree_eq v (hv.symm ▸ hp)
    exact hS.elim (fun h ↦ ⟨v, Or.inl (h ▸ hdesc.symm)⟩)
      (fun h ↦ ⟨v, Or.inr (by rw [h, T.antiDescendantLeaves_def, hdesc]; rfl)⟩)

private def listCrossingCount {L : Type u} [DecidableEq L] (M : LeafMatching L)
    (ls : List L) : ℕ :=
  (Finset.univ.filter fun i : Fin M.numPairs ↦ (M.left i ∈ ls ↔ M.right i ∉ ls)).card

private theorem crossingCount_setOf_mem_eq_listCrossingCount {L : Type u} [DecidableEq L]
    (M : LeafMatching L) (ls : List L) :
    M.crossingCount {ℓ : L | ℓ ∈ ls} = listCrossingCount M ls := by
  rw [M.crossingCount_def, listCrossingCount]; rfl

private theorem crossingCount_list_eq {L : Type u} [DecidableEq L] {n : ℕ} (M : LeafMatching L)
    (S : Set L) (ls : List L) (heq : S = {ℓ : L | ℓ ∈ ls})
    (hcut : n ≤ listCrossingCount M ls) : n ≤ M.crossingCount S := by
  rwa [heq, crossingCount_setOf_mem_eq_listCrossingCount]

private theorem crossingCount_descendantLeaves_le_of_subtreesOf {L : Type u} [DecidableEq L]
    (P : BinaryTreeShape L) (hP : IsPlaneTreeOn L P) (M : LeafMatching L) (b : ℕ)
    (hall : ∀ ls ∈ subtreesOf P, listCrossingCount M ls ≤ b)
    (v : (planeToFullBinaryTree P hP).Vertex) :
    M.crossingCount ((planeToFullBinaryTree P hP).descendantLeaves v) ≤ b := by
  obtain ⟨sub, hsub⟩ := Option.isSome_iff_exists.mp (isSome_subtreeAt_planeVertexCode v)
  rw [descendantLeaves_planeToFullBinaryTree_eq v hsub,
    crossingCount_setOf_mem_eq_listCrossingCount]
  exact hall sub.leafLabels ((mem_subtreesOf_iff P _).mpr ⟨planeVertexCode v, sub, hsub, rfl⟩)

private theorem crossingCount_le_of_isDoadCoverable {L : Type u} {T : FullBinaryTree L}
    (M : LeafMatching L) (hM : ∀ v : T.Vertex, M.crossingCount (T.descendantLeaves v) ≤ 1)
    {m : ℕ} {S : Set L} (hcov : T.IsDoadCoverable m S ∨ T.IsDoadCoverable m Sᶜ) :
    M.crossingCount S ≤ m := by
  classical
  have hleft : ∀ U : Set L, T.IsDoadCoverable m U → M.crossingCount U ≤ m := fun U hU ↦ by
    rcases (T.IsDoadCoverable_def m U).mp hU with ⟨k, hkm, A, hdoad, rfl⟩
    have hA_le : ∀ j : Fin k, M.crossingCount (A j) ≤ 1 := fun j ↦ by
      rcases (T.mem_doadSets_iff (A j)).mp (hdoad j) with ⟨v, hv | hv⟩
      · exact hv ▸ hM v
      · rw [hv, T.antiDescendantLeaves_def, M.crossingCount_compl]; exact hM v
    let cross (X : Set L) : Finset (Fin M.numPairs) :=
      Finset.univ.filter fun i ↦ (M.left i ∈ X ↔ M.right i ∉ X)
    have hsub : cross (⋃ j : Fin k, A j) ⊆ Finset.univ.biUnion fun j : Fin k ↦ cross (A j) := by
      intro i hi
      simp only [cross, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_iUnion,
        Finset.mem_biUnion] at hi ⊢
      by_cases hL : ∃ j, M.left i ∈ A j
      · obtain ⟨j, hj⟩ := hL; exact ⟨j, iff_of_true hj fun hjR ↦ (hi.mp ⟨j, hj⟩) ⟨j, hjR⟩⟩
      · obtain ⟨j, hj⟩ := by_contra fun hnR ↦ hL (hi.mpr hnR)
        exact ⟨j, iff_of_false (fun hjL ↦ hL ⟨j, hjL⟩) (not_not.mpr hj)⟩
    have hcard : (cross (⋃ j : Fin k, A j)).card ≤ ∑ j : Fin k, (cross (A j)).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hsum : ∑ j : Fin k, (cross (A j)).card ≤ k :=
      (Finset.sum_le_sum fun j _ ↦ by simpa [cross, M.crossingCount_def] using hA_le j).trans
        (by simp)
    simpa [cross, M.crossingCount_def] using hcard.trans (hsum.trans hkm)
  exact hcov.elim (hleft S) fun hSc ↦ (M.crossingCount_compl S) ▸ hleft Sᶜ hSc

private theorem le_posetCoverBound_of_leafMatching {L : Type u} {T : FullBinaryTree L}
    (M : LeafMatching L) (hM : ∀ v : T.Vertex, M.crossingCount (T.descendantLeaves v) ≤ 1)
    (S : Set L) : M.crossingCount S ≤ posetCoverBound T S :=
  crossingCount_le_of_isDoadCoverable M hM (posetCoverBound_covers T S)

/-! ### 1. Infinite-Dimensional Polynomial Leaf Spaces and Matching Exponent Lower Bounds -/

/-- Over any field `𝕜`, `Polynomial 𝕜` has `𝕜`-dimension at least `(r : Cardinal)` for every
natural number `r`, witnessing arbitrary non-finite-dimensional leaf spaces (`main.tex` lines
338–346, 1402–1405). -/
theorem natCast_le_rank_polynomial (𝕜 : Type v) [Field 𝕜] (r : ℕ) :
    (r : Cardinal) ≤ Module.rank 𝕜 (Polynomial 𝕜) := by
  let f : ULift.{v} (Fin r) → Polynomial 𝕜 := fun i ↦ Polynomial.monomial i.down.1 1
  have hli : LinearIndependent 𝕜 f := Fintype.linearIndependent_iff.mpr fun c hc j ↦ by
    have h0 := congrArg (Polynomial.lcoeff 𝕜 j.down.1) hc
    simp only [f, map_sum, map_smul, map_zero, Polynomial.lcoeff_apply, Polynomial.coeff_monomial,
      smul_eq_mul] at h0
    rw [Finset.sum_eq_single j] at h0
    · simpa using h0
    · intro x _ hxj; simp [show x.down.1 ≠ j.down.1 from fun hv ↦ hxj (ULift.ext (Fin.ext hv))]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  simpa using hli.cardinal_le_rank

private theorem exists_rpow_floor_lt_pow {c : ℝ} {d : ℕ} (hcd : c < (d : ℝ)) (r₀ : ℕ) :
    ∃ r : ℕ, 2 ≤ r ∧ r₀ ≤ r ∧ ⌊(r : ℝ) ^ c⌋₊ ≤ r ^ d - 1 := by
  have hδ : 0 < (d : ℝ) - c := sub_pos.mpr hcd
  let m : ℕ := ⌊1 / ((d : ℝ) - c)⌋₊ + 1
  have hm : 1 ≤ (m : ℝ) * ((d : ℝ) - c) :=
    ((div_lt_iff₀ hδ).mp (by dsimp only [m]; exact_mod_cast Nat.lt_floor_add_one _)).le
  let r : ℕ := max (max 2 r₀) (2 ^ m)
  have hr2 : 2 ≤ r := le_trans (le_max_left 2 r₀) (le_max_left _ _)
  have hr_pos : 0 < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hgt1 : 1 < (r : ℝ) ^ ((d : ℝ) - c) := calc
    (1 : ℝ) < (2 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; norm_num
    _ ≤ (2 : ℝ) ^ ((m : ℝ) * ((d : ℝ) - c)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hm
    _ = ((2 : ℝ) ^ (m : ℝ)) ^ ((d : ℝ) - c) := Real.rpow_mul (by positivity) _ _
    _ ≤ (r : ℝ) ^ ((d : ℝ) - c) := Real.rpow_le_rpow (by positivity)
      (by rw [Real.rpow_natCast]; exact_mod_cast le_max_right (max 2 r₀) (2 ^ m)) hδ.le
  have hrc_pos : 0 < (r : ℝ) ^ c := Real.rpow_pos_of_pos hr_pos c
  have hlt_pow : (r : ℝ) ^ c < ((r ^ d : ℕ) : ℝ) := calc
    (r : ℝ) ^ c = (r : ℝ) ^ c * 1 := (mul_one _).symm
    _ < (r : ℝ) ^ c * (r : ℝ) ^ ((d : ℝ) - c) := mul_lt_mul_of_pos_left hgt1 hrc_pos
    _ = ((r ^ d : ℕ) : ℝ) := by
      rw [← Real.rpow_add hr_pos, add_sub_cancel, Real.rpow_natCast, Nat.cast_pow]
  have hfloor_lt : ⌊(r : ℝ) ^ c⌋₊ < r ^ d := by
    exact_mod_cast lt_of_le_of_lt (Nat.floor_le hrc_pos.le) hlt_pow
  exact ⟨r, hr2, le_trans (le_max_right 2 r₀) (le_max_left _ _), by omega⟩

private theorem unitNetwork_eq_of {𝕜 : Type v} [Field 𝕜] {L : Type u} (T : FullBinaryTree L)
    (V : L → Type w) [∀ ℓ, AddCommGroup (V ℓ)] [∀ ℓ, Module 𝕜 (V ℓ)] :
    (⟨fun _ ↦ 1⟩ : TensorNetwork 𝕜 T V) = unitNetwork 𝕜 T V := by
  rcases hunit : unitNetwork 𝕜 T V with ⟨f⟩
  congr 1; funext v; simpa [hunit] using (unitNetwork_dimensionVec 𝕜 T V v).symm

/-- General leaf-matching lower bound on tensor network exponents: if `M` cuts at most `1` pair at
every vertex of `T` and at least `d` pairs at some vertex of `T'`, then every tensor network
exponent `E` for `T` in `T'` satisfies `(d : ℝ) ≤ E`. -/
theorem le_of_isTensorNetworkExponent_of_leafMatching {𝕜 : Type v} [Field 𝕜] {L : Type u}
    {T T' : FullBinaryTree L} (M : LeafMatching L)
    (hT : ∀ v : T.Vertex, M.crossingCount (T.descendantLeaves v) ≤ 1)
    {d : ℕ} (hT' : ∃ w : T'.Vertex, d ≤ M.crossingCount (T'.descendantLeaves w))
    {E : ℝ} (hE : IsTensorNetworkExponent 𝕜 T T' E) : (d : ℝ) ≤ E := by
  by_contra! hlt
  obtain ⟨c, hEc, hcd⟩ := exists_between hlt
  obtain ⟨r₀, hr₀⟩ := ((isTensorNetworkExponent_iff 𝕜 T T' E).mp hE).2 (fun _ ↦ 1) (fun _ ↦ 1)
    (fun _ ↦ Nat.zero_lt_one) c hEc
  obtain ⟨r, hr2, hrr₀, hfloor⟩ := exists_rpow_floor_lt_pow hcd r₀
  let V : L → Type v := fun _ ↦ Polynomial 𝕜
  have hsub := hr₀ V r hrr₀
  obtain ⟨t, ht, hnt⟩ := exists_mem_tns_notMem_tns_of_leafMatching T T' V V M (Equiv.refl L)
    (fun _ ↦ LinearEquiv.refl 𝕜 _) hr2 (fun _ ↦ natCast_le_rank_polynomial 𝕜 r) hT
    (by simpa using hT')
  dsimp only [Equiv.refl_symm] at hnt
  rw [show (fun x : L ↦ LinearEquiv.refl 𝕜 (V ((Equiv.refl L) x))) =
      fun x : L ↦ LinearEquiv.refl 𝕜 (V x) from rfl,
    PiTensorProduct.braidCongr_refl, LinearEquiv.refl_apply] at hnt
  rw [unitNetwork_eq_of T V, unitNetwork_eq_of T' V] at hsub
  exact hnt (tns_mono
    (fun _ ↦ by simp only [scaleNetwork_dimensionVec, unitNetwork_dimensionVec]; omega)
    (hsub ht))

/-- On any finite leaf type `L` with `2 ≤ Fintype.card L`, every tensor network exponent `E`
satisfies `1 ≤ E`. -/
theorem one_le_of_isTensorNetworkExponent {𝕜 : Type v} [Field 𝕜] {L : Type u} [Fintype L]
    (hL : 2 ≤ Fintype.card L) {T T' : FullBinaryTree L} {E : ℝ}
    (hE : IsTensorNetworkExponent 𝕜 T T' E) : 1 ≤ E := by
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card L)
  let M : LeafMatching L :=
    ⟨1, fun p ↦ if p.2 then b else a, fun ⟨i₁, s₁⟩ ⟨i₂, s₂⟩ h ↦ by
      have hi : i₁ = i₂ := Subsingleton.elim _ _
      subst hi; dsimp only at h
      cases s₁ <;> cases s₂ <;>
        first | rfl | exact False.elim (hab h) | exact False.elim (hab h.symm)⟩
  have hcut_a : 1 ≤ M.crossingCount (T'.descendantLeaves (T'.leafVertex a)) := by
    classical
    rw [T'.descendantLeaves_leafVertex, M.crossingCount_def]
    refine Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, ?_⟩⟩
    have hL0 : M.left 0 = a := rfl; have hR0 : M.right 0 = b := rfl
    rw [hL0, hR0]; simp [hab.symm]
  simpa using le_of_isTensorNetworkExponent_of_leafMatching M
    (fun _ ↦ M.crossingCount_le_numPairs _) ⟨T'.leafVertex a, hcut_a⟩ hE

/-! ### 2. Six-Leaf Tree (`fig:ex-label`) and Non-Sharpness Pair (`fig:bound-not-sharp`) -/

/-- Six-leaf plane binary tree from `fig:ex-label` (`main.tex` lines 805–831) with leaf addresses
`00, 010, 011, 10, 110, 111`. -/
def exampleSixLeafPlaneTree : BinaryTreeShape (Fin 6) :=
  .branch (.branch (.leaf 0) (.branch (.leaf 1) (.leaf 2)))
    (.branch (.leaf 3) (.branch (.leaf 4) (.leaf 5)))

/-- `exampleSixLeafPlaneTree` is an ordered plane tree on `Fin 6`. -/
theorem isOrderedPlaneTree_exampleSixLeafPlaneTree :
    IsOrderedPlaneTree 6 exampleSixLeafPlaneTree := by
  rw [isOrderedPlaneTree_iff]; decide

/-- The leaf heights of `exampleSixLeafPlaneTree` are `[0, 1, 0, 1, 2, 0]` (`main.tex` lines
870–872); note `codeHeight [false, true] = 0` at internal address `01` and leaf `011`. -/
theorem heights_exampleSixLeafPlaneTree :
    (List.ofFn fun ℓ : Fin 6 ↦
      planeLeafHeight exampleSixLeafPlaneTree
        isOrderedPlaneTree_exampleSixLeafPlaneTree.isPlaneTreeOn ℓ) = [0, 1, 0, 1, 2, 0] := by
  simp only [planeLeafHeight_eq_rawCodeHeight]; decide

/-- First six-leaf plane binary tree from `subfig:a` of `fig:bound-not-sharp` (`main.tex` lines
1109–1138) with leaf addresses `00, 0100, 0101, 011, 10, 11`. -/
def nonSharpPlaneTreeA : BinaryTreeShape (Fin 6) :=
  .branch (.branch (.leaf 0) (.branch (.branch (.leaf 1) (.leaf 2)) (.leaf 3)))
    (.branch (.leaf 4) (.leaf 5))

/-- Second six-leaf plane binary tree from `subfig:b` of `fig:bound-not-sharp` (`main.tex` lines
1140–1168) with leaf addresses `000, 00100, 00101, 0011, 01, 1`. -/
def nonSharpPlaneTreeB : BinaryTreeShape (Fin 6) :=
  .branch (.branch (.branch (.leaf 0) (.branch (.branch (.leaf 1) (.leaf 2)) (.leaf 3))) (.leaf 4))
    (.leaf 5)

/-- `nonSharpPlaneTreeA` is an ordered plane tree on `Fin 6`. -/
theorem isOrderedPlaneTree_nonSharpPlaneTreeA : IsOrderedPlaneTree 6 nonSharpPlaneTreeA := by
  rw [isOrderedPlaneTree_iff]; decide

/-- `nonSharpPlaneTreeB` is an ordered plane tree on `Fin 6`. -/
theorem isOrderedPlaneTree_nonSharpPlaneTreeB : IsOrderedPlaneTree 6 nonSharpPlaneTreeB := by
  rw [isOrderedPlaneTree_iff]; decide

/-- Underlying `FullBinaryTree (Fin 6)` of `nonSharpPlaneTreeA`. -/
noncomputable def nonSharpTreeA : FullBinaryTree (Fin 6) :=
  planeToFullBinaryTree nonSharpPlaneTreeA isOrderedPlaneTree_nonSharpPlaneTreeA.isPlaneTreeOn

/-- Underlying `FullBinaryTree (Fin 6)` of `nonSharpPlaneTreeB`. -/
noncomputable def nonSharpTreeB : FullBinaryTree (Fin 6) :=
  planeToFullBinaryTree nonSharpPlaneTreeB isOrderedPlaneTree_nonSharpPlaneTreeB.isPlaneTreeOn

/-- `symmetricHeightMax` on `nonSharpPlaneTreeA` equals `1`, so `2 + 2 * symmetricHeightMax = 4`
(`main.tex` lines 1105–1106). -/
theorem symmetricHeightMax_nonSharpPlaneTreeA :
    symmetricHeightMax 6 nonSharpPlaneTreeA isOrderedPlaneTree_nonSharpPlaneTreeA = 1 := by
  rw [symmetricHeightMax_eq_sup_raw]
  exact le_antisymm (Finset.sup_le fun i _ ↦ by fin_cases i <;> decide)
    (Finset.le_sup_of_le (Finset.mem_univ (1 : Fin (6 - 1))) (by decide))

private def checkSubtreesInDoad {n : ℕ} (B A : BinaryTreeShape (Fin n)) : Bool :=
  (subtreesOf B).all fun ls ↦ (subtreesOf A).any fun as ↦
    decide (∀ x : Fin n, x ∈ ls ↔ x ∈ as) || decide (∀ x : Fin n, x ∈ ls ↔ x ∉ as)

private theorem doadSets_subset_of_checkSubtreesInDoad {n : ℕ} {B A : BinaryTreeShape (Fin n)}
    (hB : IsPlaneTreeOn (Fin n) B) (hA : IsPlaneTreeOn (Fin n) A)
    (hchk : checkSubtreesInDoad B A = true) :
    (planeToFullBinaryTree B hB).doadSets ⊆ (planeToFullBinaryTree A hA).doadSets := by
  intro S hS; rw [mem_doadSets_planeToFullBinaryTree_iff_subtreesOf] at hS ⊢
  obtain ⟨ls, hls, hScase⟩ := hS
  simp only [checkSubtreesInDoad, List.all_eq_true, List.any_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at hchk
  obtain ⟨as, has, heq | hcompl⟩ := hchk ls hls
  · exact ⟨as, has, hScase.elim (fun h ↦ Or.inl (h.trans (Set.ext heq)))
      fun h ↦ Or.inr (h.trans (Set.ext fun x ↦ not_congr (heq x)))⟩
  · exact ⟨as, has, hScase.elim (fun h ↦ Or.inr (h.trans (Set.ext hcompl)))
      fun h ↦ Or.inl (h.trans (Set.ext fun x ↦ by have := hcompl x; tauto))⟩

/-- Every DOAD set of `nonSharpTreeB` is a single DOAD set of `nonSharpTreeA` (`main.tex`
1105–1106). -/
theorem doadSets_nonSharpB_subset_nonSharpA : nonSharpTreeB.doadSets ⊆ nonSharpTreeA.doadSets :=
  doadSets_subset_of_checkSubtreesInDoad _ _ (by decide)

/-- `nonSharpTreeA` and `nonSharpTreeB` share identical DOAD collections
(`DOAD(𝒯_A) = DOAD(𝒯_B)`). -/
theorem doadSets_nonSharpA_eq_nonSharpB : nonSharpTreeA.doadSets = nonSharpTreeB.doadSets :=
  Set.Subset.antisymm (doadSets_subset_of_checkSubtreesInDoad _ _ (by decide))
    doadSets_nonSharpB_subset_nonSharpA

/-- `posetExponent nonSharpTreeA nonSharpTreeB = 1`, strictly improving the plane-tree height
bound `4` (`main.tex` lines 1105–1106). -/
theorem posetExponent_nonSharpA_nonSharpB : posetExponent nonSharpTreeA nonSharpTreeB = 1 :=
  le_antisymm (posetExponent_le_of_doad_covers nonSharpTreeA nonSharpTreeB fun w ↦
    Or.inl (nonSharpTreeA.isDoadCoverable_of_mem_doadSets
      (doadSets_nonSharpB_subset_nonSharpA (nonSharpTreeB.descendantLeaves_mem_doadSets w))
      le_rfl)) (one_le_posetExponent (by decide) nonSharpTreeA nonSharpTreeB)

/-- `1` is a tight tensor network exponent for `nonSharpTreeA` in `nonSharpTreeB` over every field
`𝕜` (`main.tex` lines 1105–1106). -/
theorem isTensorNetworkExponent_nonSharpA_nonSharpB_one (𝕜 : Type v) [Field 𝕜] :
    IsTensorNetworkExponent 𝕜 nonSharpTreeA nonSharpTreeB 1 ∧
      ∀ E : ℝ, IsTensorNetworkExponent 𝕜 nonSharpTreeA nonSharpTreeB E → 1 ≤ E := by
  refine ⟨?_, fun E hE ↦ one_le_of_isTensorNetworkExponent (by decide) hE⟩
  have h := isTensorNetworkExponent_posetExponent 𝕜 (by decide) nonSharpTreeA nonSharpTreeB
  rwa [posetExponent_nonSharpA_nonSharpB, Nat.cast_one] at h

/-! ### 3. Section 5.1 Four-Leaf Comparison Matrix: Identity vs. Swapped Leaf Permutations -/

private def explicitHT2 : BinaryTreeShape (Fin 4) :=
  .branch (.branch (.leaf 0) (.leaf 1)) (.branch (.leaf 2) (.leaf 3))

private theorem hierarchicalPlaneTree_two_eq : hierarchicalPlaneTree 2 = explicitHT2 := by
  simp [hierarchicalPlaneTree_succ, hierarchicalPlaneTree_zero]; rfl

private def explicitTT4 : BinaryTreeShape (Fin 4) :=
  .branch (.branch (.branch (.leaf 0) (.leaf 1)) (.leaf 2)) (.leaf 3)

private theorem trainTrackPlaneTree_four_eq :
    trainTrackPlaneTree 4 (by decide) = explicitTT4 := by
  simp [trainTrackPlaneTree_def, trainTrackPlaneTreeSucc_succ, trainTrackPlaneTreeSucc_zero]; rfl

/-- `hierarchicalTree 2` and `trainTrackTree 4` on `Fin 4` share the exact same DOAD sets (`{0, 1}`
and `{2, 3}` are the only size-`2` DOAD sets in both trees). -/
theorem doadSets_hierarchicalTree_two_eq_trainTrackTree_four :
    (hierarchicalTree 2).doadSets = (trainTrackTree 4 (by decide)).doadSets := by
  rw [hierarchicalTree_def 2, trainTrackTree_def 4 (by decide)]
  refine Set.Subset.antisymm (doadSets_subset_of_checkSubtreesInDoad _ _ ?_)
    (doadSets_subset_of_checkSubtreesInDoad _ _ ?_) <;>
  · rw [hierarchicalPlaneTree_two_eq, trainTrackPlaneTree_four_eq]; decide

/-- Under the identity leaf identification on `Fin 4`, all four tree pairs among
`{hierarchicalTree 2, trainTrackTree 4}` have `posetExponent = 1` and tensor network exponent `1`
(`main.tex` lines 1218–1226). -/
theorem posetExponent_and_exponent_one_four_leaf_id (𝕜 : Type v) [Field 𝕜]
    {T T' : FullBinaryTree (Fin 4)}
    (hT : T = hierarchicalTree 2 ∨ T = trainTrackTree 4 (by decide))
    (hT' : T' = hierarchicalTree 2 ∨ T' = trainTrackTree 4 (by decide)) :
    posetExponent T T' = 1 ∧ IsTensorNetworkExponent 𝕜 T T' 1 := by
  have hdoad : T'.doadSets = T.doadSets := by
    rcases hT with rfl | rfl <;> rcases hT' with rfl | rfl <;>
      first | rfl | exact doadSets_hierarchicalTree_two_eq_trainTrackTree_four |
        exact doadSets_hierarchicalTree_two_eq_trainTrackTree_four.symm
  have hpos : posetExponent T T' = 1 := le_antisymm
    (posetExponent_le_of_doad_covers T T' fun w ↦ Or.inl
      (T.isDoadCoverable_of_mem_doadSets (hdoad ▸ T'.descendantLeaves_mem_doadSets w) le_rfl))
    (one_le_posetExponent (by decide) T T')
  refine ⟨hpos, ?_⟩
  have hexp := isTensorNetworkExponent_posetExponent 𝕜 (by decide) T T'
  rwa [hpos, Nat.cast_one] at hexp

private def fourLeafAlignedMatching : LeafMatching (Fin 4) :=
  ⟨2, fun p ↦ if p.1.1 = 0 then (if p.2 then 1 else 0) else (if p.2 then 3 else 2), by decide⟩

private theorem crossingCount_fourLeafAlignedMatching_le_one
    {T : FullBinaryTree (Fin 4)}
    (hT : T = hierarchicalTree 2 ∨ T = trainTrackTree 4 (by decide)) (v : T.Vertex) :
    fourLeafAlignedMatching.crossingCount (T.descendantLeaves v) ≤ 1 := by
  rcases hT with rfl | rfl
  · revert v; rw [hierarchicalTree_def 2]; intro v
    exact crossingCount_descendantLeaves_le_of_subtreesOf (hierarchicalPlaneTree 2)
      (isOrderedPlaneTree_hierarchicalPlaneTree 2).isPlaneTreeOn fourLeafAlignedMatching 1
      (by rw [hierarchicalPlaneTree_two_eq]; decide) v
  · revert v; rw [trainTrackTree_def 4 (by decide)]; intro v
    exact crossingCount_descendantLeaves_le_of_subtreesOf (trainTrackPlaneTree 4 (by decide))
      (isOrderedPlaneTree_trainTrackPlaneTree 4 (by decide)).isPlaneTreeOn fourLeafAlignedMatching 1
      (by rw [trainTrackPlaneTree_four_eq]; decide) v

private theorem pair01_mem_doadSets_hierarchicalTree_two :
    ({(0 : Fin 4), 1} : Set (Fin 4)) ∈ (hierarchicalTree 2).doadSets := by
  rw [hierarchicalTree_def 2, mem_doadSets_planeToFullBinaryTree_iff_subtreesOf,
    hierarchicalPlaneTree_two_eq]
  exact ⟨[0, 1], by decide, Or.inl (by ext x; fin_cases x <;> decide)⟩

private theorem exists_cut_two_four_leaf_swap {T' : FullBinaryTree (Fin 4)}
    (hT' : T' = hierarchicalTree 2 ∨ T' = trainTrackTree 4 (by decide)) :
    ∃ w : (T'.mapLeaves (Equiv.swap (1 : Fin 4) 2)).Vertex,
      2 ≤ fourLeafAlignedMatching.crossingCount
        ((T'.mapLeaves (Equiv.swap (1 : Fin 4) 2)).descendantLeaves w) := by
  have hmem : ({(0 : Fin 4), 1} : Set (Fin 4)) ∈ T'.doadSets :=
    hT'.elim (fun h ↦ h ▸ pair01_mem_doadSets_hierarchicalTree_two)
      fun h ↦ h ▸ (doadSets_hierarchicalTree_two_eq_trainTrackTree_four ▸
        pair01_mem_doadSets_hierarchicalTree_two)
  have hcut02 : 2 ≤ fourLeafAlignedMatching.crossingCount ({(0 : Fin 4), 2} : Set (Fin 4)) :=
    crossingCount_list_eq fourLeafAlignedMatching _ [0, 2]
      (by ext x; fin_cases x <;> decide) (by decide)
  have himg : Equiv.swap (1 : Fin 4) 2 '' ({(0 : Fin 4), 1} : Set (Fin 4)) = {0, 2} := by
    ext x; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases x <;> decide
  rcases (T'.mem_doadSets_iff _).mp hmem with ⟨w, hw | hw⟩
  · exact ⟨w, by rw [T'.descendantLeaves_mapLeaves, ← hw, himg]; exact hcut02⟩
  · exact ⟨w, by
      rw [T'.descendantLeaves_mapLeaves, ← fourLeafAlignedMatching.crossingCount_compl,
        ← Equiv.image_compl, ← T'.antiDescendantLeaves_def, ← hw, himg]; exact hcut02⟩

/-- Under the leaf transposition `Equiv.swap 1 2 : Fin 4 ≃ Fin 4`, all four tree pairs among
`{hierarchicalTree 2, trainTrackTree 4}` have `posetExponent = 2` rather than `1` (`main.tex` lines
1218–1226; see `README.md#formalization-notes`). -/
theorem posetExponent_four_leaf_swap_eq_two {T T' : FullBinaryTree (Fin 4)}
    (hT : T = hierarchicalTree 2 ∨ T = trainTrackTree 4 (by decide))
    (hT' : T' = hierarchicalTree 2 ∨ T' = trainTrackTree 4 (by decide)) :
    posetExponent T (T'.mapLeaves (Equiv.swap 1 2)) = 2 := by
  let Ts := T'.mapLeaves (Equiv.swap 1 2)
  refine le_antisymm ?_ ?_
  · have htriv := T.trivial_doad_cover Ts
    simpa [Fintype.card_fin] using posetExponent_le_of_doad_covers T Ts htriv
  · obtain ⟨w, hw⟩ := exists_cut_two_four_leaf_swap hT'
    have hw_ne : w ≠ Ts.root := by
      intro hr; rw [hr, Ts.descendantLeaves_root, fourLeafAlignedMatching.crossingCount_univ] at hw
      omega
    have h2 : 2 ≤ posetCoverBound T (Ts.descendantLeaves w) := hw.trans
      (le_posetCoverBound_of_leafMatching fourLeafAlignedMatching
        (crossingCount_fourLeafAlignedMatching_le_one hT) _)
    exact h2.trans (posetCoverBound_le_posetExponent_of_mem_doadSets T Ts
      (Ts.descendantLeaves_mem_doadSets w) (Ts.descendantLeaves_nonempty w)
      (Ts.descendantLeaves_ne_univ_of_ne_root hw_ne))

/-- Concrete tensor non-containment on `Fin 4` under `Equiv.swap 1 2`: for `r ≥ 2` and leaf spaces
of `𝕜`-rank at least `r`, permuting `tns (scaleNetwork r (hierarchicalNetwork 𝕜 2 V))` by
`Equiv.swap 1 2` is not contained in `tns (scaleNetwork (r ^ 2 - 1) (hierarchicalNetwork 𝕜 2 V'))`
(`main.tex` lines 1218–1226; see `README.md#formalization-notes`). -/
theorem not_tns_four_leaf_swap_subset {𝕜 : Type v} [Field 𝕜] {r : ℕ} (hr : 2 ≤ r)
    (V : Fin 4 → Type w) [∀ ℓ, AddCommGroup (V ℓ)] [∀ ℓ, Module 𝕜 (V ℓ)]
    (V' : Fin 4 → Type w') [∀ ℓ', AddCommGroup (V' ℓ')] [∀ ℓ', Module 𝕜 (V' ℓ')]
    (ϕ : ∀ ℓ' : Fin 4, V ((Equiv.swap (1 : Fin 4) 2).symm ℓ') ≃ₗ[𝕜] V' ℓ')
    (hdim : ∀ ℓ, (r : Cardinal) ≤ Module.rank 𝕜 (V ℓ)) :
    ¬ (PiTensorProduct.braidCongr 𝕜 V V' (Equiv.swap (1 : Fin 4) 2).symm ϕ ''
        tns (scaleNetwork r (hierarchicalNetwork 𝕜 2 V)) ⊆
      tns (scaleNetwork (r ^ 2 - 1) (hierarchicalNetwork 𝕜 2 V'))) := by
  intro hsub
  obtain ⟨w, hw⟩ := exists_cut_two_four_leaf_swap (T' := hierarchicalTree 2) (Or.inl rfl)
  let w' : (hierarchicalTree 2).Vertex := w
  have hw' : 2 ≤ fourLeafAlignedMatching.crossingCount
      ((Equiv.swap (1 : Fin 4) 2) ⁻¹' (hierarchicalTree 2).descendantLeaves w') := by
    have hpre : (Equiv.swap (1 : Fin 4) 2) ⁻¹' (hierarchicalTree 2).descendantLeaves w' =
        ((hierarchicalTree 2).mapLeaves (Equiv.swap 1 2)).descendantLeaves w := by
      ext x; rw [Set.mem_preimage]
      exact (FullBinaryTree.mem_descendantLeaves_mapLeaves_iff
        (hierarchicalTree 2) (Equiv.swap 1 2) w x).symm.trans (by simp)
    exact hpre.symm ▸ hw
  obtain ⟨t, ht, hnt⟩ := exists_mem_tns_notMem_tns_of_leafMatching
    (hierarchicalTree 2) (hierarchicalTree 2) V V' fourLeafAlignedMatching (Equiv.swap 1 2)
    ϕ hr hdim (crossingCount_fourLeafAlignedMatching_le_one (Or.inl rfl)) ⟨w', hw'⟩
  rw [← hierarchicalNetwork_def] at ht hnt; exact hnt (hsub ⟨t, ht, rfl⟩)

/-- `1` is not a tensor network exponent for `T` in `T'.mapLeaves (Equiv.swap 1 2)` for any
`T, T' ∈ {hierarchicalTree 2, trainTrackTree 4}`; the minimal exponent is `2` (`main.tex` lines
1218–1226; see `README.md#formalization-notes`). -/
theorem not_isTensorNetworkExponent_four_leaf_swap_one (𝕜 : Type v) [Field 𝕜]
    {T T' : FullBinaryTree (Fin 4)}
    (hT : T = hierarchicalTree 2 ∨ T = trainTrackTree 4 (by decide))
    (hT' : T' = hierarchicalTree 2 ∨ T' = trainTrackTree 4 (by decide)) :
    ¬ IsTensorNetworkExponent 𝕜 T (T'.mapLeaves (Equiv.swap 1 2)) 1 ∧
      IsTensorNetworkExponent 𝕜 T (T'.mapLeaves (Equiv.swap 1 2)) 2 := by
  refine ⟨fun h1 ↦ ?_, ?_⟩
  · have h2 := le_of_isTensorNetworkExponent_of_leafMatching fourLeafAlignedMatching
      (crossingCount_fourLeafAlignedMatching_le_one hT) (exists_cut_two_four_leaf_swap hT') h1
    norm_num at h2
  · simpa using isTensorNetworkExponent_half_card 𝕜 (by decide) T (T'.mapLeaves (Equiv.swap 1 2))

/-! ### 4. Eight-Leaf Plane Tree (`fig:example8leaves`) and Tightness of `posetExponent = 3` -/

/-- Eight-leaf plane binary tree from `fig:example8leaves` (`main.tex` lines 1238–1282) with leaf
addresses `00, 010, 01100, 01101, 0111, 100, 101, 11`. -/
def exampleEightLeafPlaneTree : BinaryTreeShape (Fin 8) :=
  .branch
    (.branch (.leaf 0) (.branch (.leaf 1) (.branch (.branch (.leaf 2) (.leaf 3)) (.leaf 4))))
    (.branch (.branch (.leaf 5) (.leaf 6)) (.leaf 7))

/-- `exampleEightLeafPlaneTree` is an ordered plane tree on `Fin 8`. -/
theorem isOrderedPlaneTree_exampleEightLeafPlaneTree :
    IsOrderedPlaneTree 8 exampleEightLeafPlaneTree := by
  rw [isOrderedPlaneTree_iff]; decide

/-- Underlying `FullBinaryTree (Fin 8)` of `exampleEightLeafPlaneTree`. -/
noncomputable def exampleEightLeafTree : FullBinaryTree (Fin 8) :=
  planeToFullBinaryTree exampleEightLeafPlaneTree
    isOrderedPlaneTree_exampleEightLeafPlaneTree.isPlaneTreeOn

/-- Leaf `3` of `exampleEightLeafPlaneTree` has binary address `01101` (`[false, true, true, false,
true]`), while leaf `2` has binary address `01100` (`[false, true, true, false, false]`). -/
theorem leafAddresses_exampleEightLeafPlaneTree :
    planeLeafAddress exampleEightLeafPlaneTree
      isOrderedPlaneTree_exampleEightLeafPlaneTree.isPlaneTreeOn 3 =
        [false, true, true, false, true] ∧
    planeLeafAddress exampleEightLeafPlaneTree
      isOrderedPlaneTree_exampleEightLeafPlaneTree.isPlaneTreeOn 2 =
        [false, true, true, false, false] := by
  simp only [planeLeafAddress_eq_findLeafCode]; decide

private def eightLeafCutTwoMatching : LeafMatching (Fin 8) :=
  ⟨2, fun p ↦ if p.1.1 = 0 then (if p.2 then 5 else 0) else (if p.2 then 4 else 2), by decide⟩

private def eightLeafCutThreeMatching : LeafMatching (Fin 8) :=
  ⟨3, fun p ↦ if p.1.1 = 0 then (if p.2 then 5 else 0)
    else if p.1.1 = 1 then (if p.2 then 4 else 1) else (if p.2 then 3 else 2), by decide⟩

/-- At leaf `3` (`01101`) of `exampleEightLeafTree`, `posetCoverBound` on `Set.Iic 3 = {0, 1, 2, 3}`
equals `2` rather than `3`, since `(Set.Iic 3)ᶜ = {4, 5, 6, 7}` is covered by the two descendant
sets `↓(0111) = {4}` and `↓1 = {5, 6, 7}` (`main.tex` lines 1284–1285; see
`README.md#formalization-notes`). -/
theorem posetCoverBound_exampleEightLeaf_leaf3 :
    posetCoverBound exampleEightLeafTree (Set.Iic 3) = 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨m, v, hm, hcov⟩ := suffix_covered_by_descendantLeaves_via_dualHeight
      exampleEightLeafPlaneTree isOrderedPlaneTree_exampleEightLeafPlaneTree 4
    have hdual : planeLeafDualHeight exampleEightLeafPlaneTree
        isOrderedPlaneTree_exampleEightLeafPlaneTree.isPlaneTreeOn 4 = 1 := by
      rw [planeLeafDualHeight_eq_rawDualCodeHeight]; decide
    have hcompl : (Set.Iic (3 : Fin 8))ᶜ = Set.Ici 4 := by ext x; fin_cases x <;> decide
    have hdoad : exampleEightLeafTree.IsDoadCoverable 2 (Set.Iic 3)ᶜ :=
      (exampleEightLeafTree.IsDoadCoverable_def 2 _).mpr ⟨m, by omega,
        fun i ↦ exampleEightLeafTree.descendantLeaves (v i),
        fun i ↦ exampleEightLeafTree.descendantLeaves_mem_doadSets (v i), hcompl.trans hcov⟩
    exact posetCoverBound_le_of_isDoadCoverable exampleEightLeafTree ⟨0, by decide⟩
      (fun hu ↦ by have : (7 : Fin 8) ∈ Set.Iic 3 := hu ▸ trivial; revert this; decide)
      (Or.inr hdoad)
  · have hM := crossingCount_descendantLeaves_le_of_subtreesOf exampleEightLeafPlaneTree
      isOrderedPlaneTree_exampleEightLeafPlaneTree.isPlaneTreeOn eightLeafCutTwoMatching 1
      (by decide)
    exact (crossingCount_list_eq eightLeafCutTwoMatching _ [0, 1, 2, 3]
      (by ext x; fin_cases x <;> decide) (by decide)).trans
      (le_posetCoverBound_of_leafMatching eightLeafCutTwoMatching hM _)

/-- At leaf `2` (`01100`) of `exampleEightLeafTree`, `posetCoverBound` on `Set.Iic 2 = {0, 1, 2}`
equals `3` (`main.tex` lines 1284–1285; see `README.md#formalization-notes`). -/
theorem posetCoverBound_exampleEightLeaf_leaf2 :
    posetCoverBound exampleEightLeafTree (Set.Iic 2) = 3 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨m, v, hm, hcov⟩ := prefix_covered_by_descendantLeaves_via_height
      exampleEightLeafPlaneTree isOrderedPlaneTree_exampleEightLeafPlaneTree 2
    have hh : planeLeafHeight exampleEightLeafPlaneTree
        isOrderedPlaneTree_exampleEightLeafPlaneTree.isPlaneTreeOn 2 = 2 := by
      rw [planeLeafHeight_eq_rawCodeHeight]; decide
    have hdoad : exampleEightLeafTree.IsDoadCoverable 3 (Set.Iic 2) :=
      (exampleEightLeafTree.IsDoadCoverable_def 3 _).mpr ⟨m, by omega,
        fun i ↦ exampleEightLeafTree.descendantLeaves (v i),
        fun i ↦ exampleEightLeafTree.descendantLeaves_mem_doadSets (v i), hcov⟩
    exact posetCoverBound_le_of_isDoadCoverable exampleEightLeafTree ⟨0, by decide⟩
      (fun hu ↦ by have : (7 : Fin 8) ∈ Set.Iic 2 := hu ▸ trivial; revert this; decide)
      (Or.inl hdoad)
  · have hM := crossingCount_descendantLeaves_le_of_subtreesOf exampleEightLeafPlaneTree
      isOrderedPlaneTree_exampleEightLeafPlaneTree.isPlaneTreeOn eightLeafCutThreeMatching 1
      (by decide)
    exact (crossingCount_list_eq eightLeafCutThreeMatching _ [0, 1, 2]
      (by ext x; fin_cases x <;> decide) (by decide)).trans
      (le_posetCoverBound_of_leafMatching eightLeafCutThreeMatching hM _)

private theorem exists_cut_three_exampleEightLeaf_trainTrack :
    ∃ w : (trainTrackTree 8 (by decide)).Vertex,
      3 ≤ eightLeafCutThreeMatching.crossingCount
        ((trainTrackTree 8 (by decide)).descendantLeaves w) := by
  obtain ⟨w, hw⟩ := exists_descendantLeaves_trainTrackTree_eq_iic (by decide : 0 < 8) (2 : Fin 8)
  exact ⟨w, hw ▸ crossingCount_list_eq eightLeafCutThreeMatching _ [0, 1, 2]
    (by ext x; fin_cases x <;> decide) (by decide)⟩

/-- `posetExponent` of `exampleEightLeafTree` in `trainTrackTree 8` equals `3` (`main.tex` line
1284). -/
theorem posetExponent_exampleEightLeaf_trainTrack :
    posetExponent exampleEightLeafTree (trainTrackTree 8 (by decide)) = 3 := by
  let TT := trainTrackTree 8 (by decide)
  refine le_antisymm ?_ ?_
  · have hsym : symmetricHeightMax 8 exampleEightLeafPlaneTree
        isOrderedPlaneTree_exampleEightLeafPlaneTree ≤ 2 := by
      rw [symmetricHeightMax_eq_sup_raw]
      exact Finset.sup_le fun i _ ↦ by fin_cases i <;> decide
    refine posetExponent_le_of_doad_covers exampleEightLeafTree TT fun w ↦ ?_
    obtain ⟨m, S, hm, hdoad, hdesc | hanti⟩ := tt_doad_covered_via_symmetric_heights (by decide)
      exampleEightLeafPlaneTree isOrderedPlaneTree_exampleEightLeafPlaneTree w
    · exact Or.inl
        ((exampleEightLeafTree.IsDoadCoverable_def 3 _).mpr ⟨m, by omega, S, hdoad, hdesc⟩)
    · exact Or.inr
        ((exampleEightLeafTree.IsDoadCoverable_def 3 _).mpr ⟨m, by omega, S, hdoad, hanti⟩)
  · rw [← posetCoverBound_exampleEightLeaf_leaf2]
    exact posetCoverBound_le_posetExponent_of_mem_doadSets exampleEightLeafTree TT
      (iic_mem_doadSets_trainTrackTree (by decide) 2) ⟨0, by decide⟩
      (fun hu ↦ by have : (7 : Fin 8) ∈ Set.Iic 2 := hu ▸ trivial; revert this; decide)

/-- Tightness of exponent `3` for `exampleEightLeafTree` in `trainTrackTree 8`: for `r ≥ 2` and
leaf spaces of `𝕜`-rank at least `r`, `tns (scaleNetwork r (unitNetwork 𝕜 exampleEightLeafTree V))`
is not contained in `tns (scaleNetwork (r ^ 3 - 1) (trainTrackNetwork 𝕜 8 _ V))`. -/
theorem not_tns_exampleEightLeaf_subset_trainTrack {𝕜 : Type v} [Field 𝕜] {r : ℕ} (hr : 2 ≤ r)
    (V : Fin 8 → Type w) [∀ ℓ, AddCommGroup (V ℓ)] [∀ ℓ, Module 𝕜 (V ℓ)]
    (hdim : ∀ ℓ, (r : Cardinal) ≤ Module.rank 𝕜 (V ℓ)) :
    ¬ (tns (scaleNetwork r (unitNetwork 𝕜 exampleEightLeafTree V)) ⊆
        tns (scaleNetwork (r ^ 3 - 1) (trainTrackNetwork 𝕜 8 (by decide) V))) := by
  intro hsub
  obtain ⟨t, ht, hnt⟩ := exists_mem_tns_notMem_tns_of_leafMatching
    exampleEightLeafTree (trainTrackTree 8 (by decide)) V V eightLeafCutThreeMatching
    (Equiv.refl _) (fun _ ↦ LinearEquiv.refl 𝕜 _) hr hdim
    (crossingCount_descendantLeaves_le_of_subtreesOf _ _ _ 1 (by decide))
    exists_cut_three_exampleEightLeaf_trainTrack
  have hbraid_id : (PiTensorProduct.braidCongr 𝕜 V V (Equiv.refl (Fin 8)).symm
      fun x ↦ LinearEquiv.refl 𝕜 (V ((Equiv.refl (Fin 8)).symm.symm x))) t = t := by
    dsimp only [Equiv.refl_symm]
    exact congrArg (fun f ↦ f t) (PiTensorProduct.braidCongr_refl (R := 𝕜) (M := V))
  exact hnt (hbraid_id.symm ▸ (by rw [← trainTrackNetwork_def]; exact hsub ht))

/-- Every tensor network exponent `E` for `exampleEightLeafTree` in `trainTrackTree 8` satisfies
`3 ≤ E`. -/
theorem three_le_of_isTensorNetworkExponent_exampleEightLeaf_trainTrack {𝕜 : Type v} [Field 𝕜]
    {E : ℝ} (hE : IsTensorNetworkExponent 𝕜 exampleEightLeafTree (trainTrackTree 8 (by decide)) E) :
    3 ≤ E := by
  simpa using le_of_isTensorNetworkExponent_of_leafMatching eightLeafCutThreeMatching
    (crossingCount_descendantLeaves_le_of_subtreesOf _ _ _ 1 (by decide))
    exists_cut_three_exampleEightLeaf_trainTrack hE

/-! ### 5. Statement-Discrepancy Counterexamples for `README.md#formalization-notes` -/

/-- Source tensor network on `hierarchicalTree 2` with dimension `1` on leaves and `2` on internal
nodes, used to refute the uncoupled literal hypotheses of `lemma:containment` (`main.tex` lines
658–670; see `README.md#formalization-notes`). -/
noncomputable def containmentCounterexampleSource (𝕜 : Type v) [Field 𝕜]
    (V : Fin 4 → Type w) [∀ ℓ, AddCommGroup (V ℓ)] [∀ ℓ, Module 𝕜 (V ℓ)] :
    TensorNetwork 𝕜 (hierarchicalTree 2) V :=
  ⟨fun v ↦ if v ∈ (hierarchicalTree 2).leafVertices then 1 else 2⟩

/-- `containmentCounterexampleSource` has strictly positive vertex dimensions, is
`TriviallyContained` in `unitNetwork 𝕜 (hierarchicalTree 2) V` (via `k`-leaf singleton covers), and
satisfies `1`-DOAD coverability at every vertex (`c = 1`). -/
theorem containmentCounterexample_hypotheses (𝕜 : Type v) [Field 𝕜]
    (V : Fin 4 → Type w) [∀ ℓ, AddCommGroup (V ℓ)] [∀ ℓ, Module 𝕜 (V ℓ)] :
    (∀ v, 0 < (containmentCounterexampleSource 𝕜 V).dimensionVec v) ∧
      TriviallyContained (containmentCounterexampleSource 𝕜 V)
        (unitNetwork 𝕜 (hierarchicalTree 2) V) ∧
      ∀ v' : (hierarchicalTree 2).Vertex,
        (hierarchicalTree 2).IsDoadCoverable 1 ((hierarchicalTree 2).descendantLeaves v') := by
  let T := hierarchicalTree 2
  refine ⟨fun v ↦ by dsimp [containmentCounterexampleSource]; split_ifs <;> decide,
    (triviallyContained_def _ _).mpr fun v' ↦ ?_,
    fun v' ↦ T.isDoadCoverable_of_mem_doadSets (T.descendantLeaves_mem_doadSets v') le_rfl⟩
  classical
  let A : Finset (Fin 4) := Finset.univ.filter (· ∈ T.descendantLeaves v')
  let e : Fin A.card ≃ A := A.equivFin.symm
  refine ⟨A.card, fun i ↦ (hierarchicalTree 2).leafVertex (e i).1, fun _ ↦ true, Or.inl ?_, ?_⟩
  · ext x
    simp only [↓reduceIte, (hierarchicalTree 2).descendantLeaves_leafVertex, Set.mem_iUnion,
      Set.mem_singleton_iff]
    exact ⟨fun hx ↦ ⟨e.symm ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩,
        by simp [Equiv.apply_symm_apply]⟩, fun ⟨i, h⟩ ↦ h ▸ (Finset.mem_filter.mp (e i).2).2⟩
  · have h1 : ∀ i : Fin A.card, (containmentCounterexampleSource 𝕜 V).dimensionVec
        ((hierarchicalTree 2).leafVertex (e i).1) = 1 := fun i ↦ by
      dsimp [containmentCounterexampleSource]
      split_ifs with h <;>
        [rfl; exact False.elim (h ((hierarchicalTree 2).leafVertex_mem_leafVertices _))]
    simp [h1]

private def crossHierarchicalMatching : LeafMatching (Fin 4) :=
  ⟨2, fun p ↦ if p.1.1 = 0 then (if p.2 then 2 else 0) else (if p.2 then 3 else 1), by decide⟩

/-- Counterexample to the literal uncoupled statement of `lemma:containment` (`main.tex` lines
658–670; see `README.md#formalization-notes`): at `c = 1` and `r = 2`, `tns (scaleNetwork 2 N)` is
not contained in
`tns (scaleNetwork (2 ^ 1) N')` whenever each leaf space has `𝕜`-rank at least `2` (for instance
`V = fun _ ↦ Polynomial ℝ`). -/
theorem not_tns_scaleNetwork_subset_containment_counterexample {𝕜 : Type v} [Field 𝕜]
    (V : Fin 4 → Type w) [∀ ℓ, AddCommGroup (V ℓ)] [∀ ℓ, Module 𝕜 (V ℓ)]
    (hdim : ∀ ℓ, (2 : Cardinal) ≤ Module.rank 𝕜 (V ℓ)) :
    ¬ (tns (scaleNetwork 2 (containmentCounterexampleSource 𝕜 V)) ⊆
        tns (scaleNetwork (2 ^ 1) (unitNetwork 𝕜 (hierarchicalTree 2) V))) := by
  intro hsub
  let t := matchingTensor 𝕜 V crossHierarchicalMatching 2 (by decide) hdim
  have ht_mem : t ∈ tns (scaleNetwork 2 (containmentCounterexampleSource 𝕜 V)) := by
    rw [mem_tns_iff_flatteningRank_le]; intro v
    rw [flatteningRank_matchingTensor, scaleNetwork_dimensionVec]
    by_cases hleaf : v ∈ (hierarchicalTree 2).leafVertices
    · obtain ⟨ℓ, rfl⟩ : ∃ ℓ : Fin 4, v = (hierarchicalTree 2).leafVertex ℓ :=
        ⟨(hierarchicalTree 2).leafEquivFinset.symm ⟨v, hleaf⟩, by
          simpa using (hierarchicalTree 2).coe_leafEquivFinset_apply
            ((hierarchicalTree 2).leafEquivFinset.symm ⟨v, hleaf⟩)⟩
      have hdim_leaf : (containmentCounterexampleSource 𝕜 V).dimensionVec
          ((hierarchicalTree 2).leafVertex ℓ) = 1 := by
        dsimp [containmentCounterexampleSource]
        split_ifs with h <;>
          [rfl; exact False.elim (h ((hierarchicalTree 2).leafVertex_mem_leafVertices ℓ))]
      rw [hdim_leaf, mul_one, (hierarchicalTree 2).descendantLeaves_leafVertex]
      exact (Nat.pow_le_pow_right (by decide)
        (crossHierarchicalMatching.crossingCount_singleton_le_one ℓ)).trans (by decide)
    · have hdim_node : (containmentCounterexampleSource 𝕜 V).dimensionVec v = 2 := by
        dsimp [containmentCounterexampleSource]
        split_ifs with h <;> [exact False.elim (hleaf h); rfl]
      rw [hdim_node]
      exact (Nat.pow_le_pow_right (by decide)
        (crossHierarchicalMatching.crossingCount_le_numPairs _)).trans (by decide)
  have hcut01 : crossHierarchicalMatching.crossingCount ({(0 : Fin 4), 1} : Set (Fin 4)) = 2 := by
    have heq : ({(0 : Fin 4), 1} : Set (Fin 4)) =
        {x : Fin 4 | x ∈ ([(0 : Fin 4), 1] : List _)} := by ext x; fin_cases x <;> decide
    rw [heq, crossingCount_setOf_mem_eq_listCrossingCount]; decide
  rcases ((hierarchicalTree 2).mem_doadSets_iff _).mp pair01_mem_doadSets_hierarchicalTree_two with
    ⟨v₀, hv₀⟩
  have hle := flatteningRank_le_of_mem_tns_of_doad (hsub ht_mem) hv₀
  rw [flatteningRank_matchingTensor, hcut01, scaleNetwork_dimensionVec, unitNetwork_dimensionVec]
    at hle
  norm_num at hle

/-- Literal four-way poset expression `min { m(𝒱 \ 𝒯_{≥ S}), m(𝒱 \ 𝒯_{≥ L\S}),
m(𝒯_{≤ ⋁(L\S)} ∩ 𝒯_{≥ S}) + 1, m(𝒯_{≤ ⋁S} ∩ 𝒯_{≥ L\S}) + 1 }` as printed in
`thm:exponents-from-poset` (`main.tex` lines 746–753; see `README.md#formalization-notes`). -/
noncomputable def literalPosetCoverBound {L : Type u} (T : FullBinaryTree L) (S : Set L) : ℕ :=
  min (min (numMaxima (Finset.univ \ T.ancestorsOfLeaves S))
           (numMaxima (Finset.univ \ T.ancestorsOfLeaves Sᶜ)))
      (min (literalPosetTerm3 T S) (literalPosetTerm3 T Sᶜ))

/-- Literal poset exponent expression printed in `thm:exponents-from-poset` (`main.tex` lines
743–755; see `README.md#formalization-notes`). -/
noncomputable def literalPosetExponent {L : Type u} (T T' : FullBinaryTree L) : ℕ :=
  (Finset.univ.filter (· ≠ T'.root)).sup fun v' ↦ literalPosetCoverBound T (T'.descendantLeaves v')

/-- Because `literalPosetTerm3 T S ≤ 2` universally, the literal printed expression
`literalPosetExponent T T'` is at most `2` for every pair of full binary trees `T, T'` (`main.tex`
lines 743–755; see `README.md#formalization-notes`). -/
theorem literalPosetExponent_le_two {L : Type u} (T T' : FullBinaryTree L) :
    literalPosetExponent T T' ≤ 2 := by
  rw [literalPosetExponent, Finset.sup_le_iff]; intro v' _
  exact (min_le_of_right_le (min_le_left _ _)).trans (literalPosetTerm3_le_two T _)

/-- Disproof of the literal printed formula in `thm:exponents-from-poset`: for
`exampleEightLeafTree` and `trainTrackTree 8`, `literalPosetExponent` evaluates to at most `2` and
is **not** a tensor network exponent (`main.tex` lines 743–755; see
`README.md#formalization-notes`). -/
theorem not_isTensorNetworkExponent_literalPosetExponent_exampleEightLeaf (𝕜 : Type v) [Field 𝕜] :
    ¬ IsTensorNetworkExponent 𝕜 exampleEightLeafTree (trainTrackTree 8 (by decide))
        (literalPosetExponent exampleEightLeafTree (trainTrackTree 8 (by decide)) : ℝ) := by
  intro hE
  have hge3 := three_le_of_isTensorNetworkExponent_exampleEightLeaf_trainTrack hE
  have hle2 : (literalPosetExponent exampleEightLeafTree
      (trainTrackTree 8 (by decide)) : ℝ) ≤ 2 := by
    exact_mod_cast literalPosetExponent_le_two exampleEightLeafTree (trainTrackTree 8 (by decide))
  linarith

/-- On `trainTrackTree 3`, the nonempty interior singleton `{(1 : Fin 3)}` (and `{1}ᶜ = {0, 2}`)
belongs to `DOAD(T𝒯_3)`, yet is neither an initial interval `Set.Iic ℓ` nor a terminal interval
`Set.Ici ℓ` (`rk:tt-doad-sets`, `main.tex` lines 851–856; see `README.md#formalization-notes`). -/
theorem singleton_interior_mem_doadSets_trainTrackTree_three :
    ({(1 : Fin 3)} : Set (Fin 3)).Nonempty ∧
      ({(1 : Fin 3)} : Set (Fin 3)) ∈ (trainTrackTree 3 (by decide)).doadSets ∧
      (∀ ℓ : Fin 3, ({(1 : Fin 3)} : Set (Fin 3)) ≠ Set.Iic ℓ) ∧
      (∀ ℓ : Fin 3, ({(1 : Fin 3)} : Set (Fin 3)) ≠ Set.Ici ℓ) := by
  refine ⟨⟨1, rfl⟩, (trainTrackTree 3 (by decide)).singleton_mem_doadSets 1, fun ℓ h ↦ ?_,
    fun ℓ h ↦ ?_⟩
  · have h0 : (0 : Fin 3) ∈ Set.Iic ℓ := Fin.zero_le ℓ
    rw [← h, Set.mem_singleton_iff] at h0; revert h0; decide
  · have h2 : (2 : Fin 3) ∈ Set.Ici ℓ := by fin_cases ℓ <;> decide
    rw [← h, Set.mem_singleton_iff] at h2; revert h2; decide

/-! ### 6. Integer Program Optimality, Finite-Dimensional Saturation, and Joint Non-Vacuity -/

/-- When `3 ≤ Fintype.card L`, `(IP(𝒯, 𝒯'))` is feasible at objective value `c` if and only if
`posetExponent T T' ≤ c` (`main.tex` lines 743–756, 1361–1395). -/
theorem nonempty_ipSolution_iff_posetExponent_le {L : Type u} [Fintype L] (hL : 3 ≤ Fintype.card L)
    (T T' : FullBinaryTree L) (c : ℕ) :
    Nonempty (IPSolution T T' c) ↔ posetExponent T T' ≤ c :=
  (nonempty_ipSolution_iff_of_three_le_card hL T T' c).trans
    ⟨posetExponent_le_of_doad_covers T T', fun hle v' ↦
      (posetExponent_covers T T' v').imp (·.mono hle) (·.mono hle)⟩

/-- Finite-dimensional ambient saturation (`main.tex` lines 1403–1405): when each leaf space
`V ℓ` is finite-dimensional over `𝕜`, `0 < N.dimensionVec T.root`, and
`∏ ℓ ∈ S, Module.finrank 𝕜 (V ℓ) ≤ N.dimensionVec v` whenever `(S : Set L) = T.descendantLeaves v`
for `v ≠ T.root`, the variety `tns N` equals the entire ambient tensor space `Set.univ`. -/
theorem tns_eq_univ_of_prod_finrank_le {𝕜 : Type v} [Field 𝕜] {L : Type u}
    {T : FullBinaryTree L} {V : L → Type w} [∀ ℓ, AddCommGroup (V ℓ)] [∀ ℓ, Module 𝕜 (V ℓ)]
    [∀ ℓ, Module.Finite 𝕜 (V ℓ)] {N : TensorNetwork 𝕜 T V} (hroot : 0 < N.dimensionVec T.root)
    (hbound : ∀ v : T.Vertex, v ≠ T.root → ∀ S : Finset L, (S : Set L) = T.descendantLeaves v →
      (∏ ℓ ∈ S, Module.finrank 𝕜 (V ℓ)) ≤ N.dimensionVec v) :
    tns N = Set.univ := by
  classical
  let _ : Fintype L := Fintype.ofEquiv _ T.leafEquiv.symm
  ext t; simp only [Set.mem_univ, iff_true]
  rw [mem_tns_iff_flatteningRank_le_of_ne_root hroot]; intro v hv
  let Sset := T.descendantLeaves v; let Sfin : Finset L := Finset.univ.filter (· ∈ Sset)
  have hSfin : (Sfin : Set L) = Sset := by ext x; simp [Sfin]
  rw [← flatteningRank_compl, flatteningRank_def]
  let eCC : (Ssetᶜᶜ : Set L) ≃ Sfin :=
    ⟨fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_not.mp x.2⟩⟩,
     fun x ↦ ⟨x.1, not_not.mpr (Finset.mem_filter.mp x.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let bAmb := Basis.piTensorProduct (fun ℓ : (Ssetᶜᶜ : Set L) ↦ Module.finBasis 𝕜 (V ℓ.1))
  have _ : Module.Finite 𝕜 (⨂[𝕜] ℓ : (Ssetᶜᶜ : Set L), V ℓ.1) := Module.Finite.of_basis bAmb
  have hle_amb : Module.finrank 𝕜 (subsetContractionSubspace 𝕜 V Ssetᶜ t) ≤
      Module.finrank 𝕜 (⨂[𝕜] ℓ : (Ssetᶜᶜ : Set L), V ℓ.1) := Submodule.finrank_le _
  have hamb_eq : Module.finrank 𝕜 (⨂[𝕜] ℓ : (Ssetᶜᶜ : Set L), V ℓ.1) =
      ∏ ℓ ∈ Sfin, Module.finrank 𝕜 (V ℓ) := by
    rw [Module.finrank_eq_card_basis bAmb, Fintype.card_pi]; simp only [Fintype.card_fin]
    exact (Fintype.prod_equiv eCC _ (fun x : Sfin ↦ Module.finrank 𝕜 (V x.1)) fun _ ↦ rfl).trans
      (Finset.prod_coe_sort Sfin fun ℓ ↦ Module.finrank 𝕜 (V ℓ))
  exact (hle_amb.trans hamb_eq.le).trans (hbound v hv Sfin hSfin)

/-- For fixed finite-dimensional leaf spaces `V ℓ` and any tensor network `N` with strictly
positive dimension vector, `tns (scaleNetwork r N)` fills the entire ambient tensor space `Set.univ`
for all sufficiently large `r` (`main.tex` lines 1403–1405). -/
theorem exists_tns_scaleNetwork_eq_univ_of_finite {𝕜 : Type v} [Field 𝕜] {L : Type u}
    {T : FullBinaryTree L} {V : L → Type w} [∀ ℓ, AddCommGroup (V ℓ)] [∀ ℓ, Module 𝕜 (V ℓ)]
    [∀ ℓ, Module.Finite 𝕜 (V ℓ)] (N : TensorNetwork 𝕜 T V)
    (hN : ∀ v : T.Vertex, 0 < N.dimensionVec v) :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → tns (scaleNetwork r N) = Set.univ := by
  classical
  let _ : Fintype L := Fintype.ofEquiv _ T.leafEquiv.symm
  let B : ℕ := Finset.univ.sup fun v : T.Vertex ↦
    (Finset.univ.filter (· ∈ T.descendantLeaves v)).prod fun ℓ ↦ Module.finrank 𝕜 (V ℓ)
  refine ⟨max 1 B, fun r hr ↦ tns_eq_univ_of_prod_finrank_le ?_ fun v _ S hS ↦ ?_⟩
  · rw [scaleNetwork_dimensionVec]; exact Nat.mul_pos (le_trans (le_max_left 1 B) hr) (hN T.root)
  · rw [scaleNetwork_dimensionVec]
    have hSeq : S = Finset.univ.filter (· ∈ T.descendantLeaves v) := by ext x; simp [← hS]
    have hvB : (∏ ℓ ∈ S, Module.finrank 𝕜 (V ℓ)) ≤ B := by
      rw [hSeq]; exact Finset.le_sup (f := fun u : T.Vertex ↦
        (Finset.univ.filter (· ∈ T.descendantLeaves u)).prod fun ℓ ↦ Module.finrank 𝕜 (V ℓ))
        (Finset.mem_univ v)
    exact hvB.trans ((le_trans (le_max_right 1 B) hr).trans (Nat.le_mul_of_pos_right r (hN v)))

/-- Joint infinite-dimensional non-vacuity witness on `V = fun _ ↦ Polynomial ℝ`: for every `k ≥ 3`
and `r ≥ 2`, the hierarchical-to-train-track and train-track-to-hierarchical inclusions, their tight
matching-tensor non-inclusions (`r ^ ((k + 1) / 2) - 1` and `r ^ 2 - 1`), `posetExponent`, and the
symmetric plane-tree height exponent all hold simultaneously (`main.tex` lines 338–346, 430–468,
739–784, 1087–1095, 1402–1405). -/
theorem joint_nonvacuity_polynomial_real {k r : ℕ} (hk : 3 ≤ k) (hr : 2 ≤ r) :
    let V : Fin (2 ^ k) → Type := fun _ ↦ Polynomial ℝ
    (tns (scaleNetwork r (hierarchicalNetwork ℝ k V)) ⊆
        tns (scaleNetwork (r ^ ((k + 1) / 2))
          (trainTrackNetwork ℝ (2 ^ k) (Nat.two_pow_pos k) V))) ∧
    ¬ (tns (scaleNetwork r (hierarchicalNetwork ℝ k V)) ⊆
        tns (scaleNetwork (r ^ ((k + 1) / 2) - 1)
          (trainTrackNetwork ℝ (2 ^ k) (Nat.two_pow_pos k) V))) ∧
    (tns (scaleNetwork r (trainTrackNetwork ℝ (2 ^ k) (Nat.two_pow_pos k) V)) ⊆
        tns (scaleNetwork (r ^ 2) (hierarchicalNetwork ℝ k V))) ∧
    ¬ (tns (scaleNetwork r (trainTrackNetwork ℝ (2 ^ k) (Nat.two_pow_pos k) V)) ⊆
        tns (scaleNetwork (r ^ 2 - 1) (hierarchicalNetwork ℝ k V))) ∧
    IsTensorNetworkExponent ℝ (hierarchicalTree k) (trainTrackTree (2 ^ k) (Nat.two_pow_pos k))
      (posetExponent (hierarchicalTree k) (trainTrackTree (2 ^ k) (Nat.two_pow_pos k)) : ℝ) ∧
    IsTensorNetworkExponent ℝ
      (planeToFullBinaryTree (hierarchicalPlaneTree k)
        (isOrderedPlaneTree_hierarchicalPlaneTree k).isPlaneTreeOn)
      (planeToFullBinaryTree (trainTrackPlaneTree (2 ^ k) (Nat.two_pow_pos k))
        (isOrderedPlaneTree_trainTrackPlaneTree (2 ^ k) (Nat.two_pow_pos k)).isPlaneTreeOn)
      ((2 + 2 * symmetricHeightMax (2 ^ k) (hierarchicalPlaneTree k)
        (isOrderedPlaneTree_hierarchicalPlaneTree k) : ℕ) : ℝ) := by
  dsimp only
  have h2 : 2 ≤ Fintype.card (Fin (2 ^ k)) := by
    rw [Fintype.card_fin]
    exact (show 2 ≤ 2 ^ 3 by decide).trans (Nat.pow_le_pow_right (by decide) hk)
  refine ⟨tns_hierarchical_subset_trainTrack ℝ k _ r,
    hackbusch_conjecture_not_subset_id (by omega) hr _ (fun _ ↦ natCast_le_rank_polynomial ℝ r),
    tns_trainTrack_subset_hierarchical ℝ k _ r,
    not_tns_trainTrack_subset_hierarchical_pred_id hk hr _
      (fun _ ↦ natCast_le_rank_polynomial ℝ r),
    isTensorNetworkExponent_posetExponent ℝ h2 _ _,
    isTensorNetworkExponent_two_add_two_mul_symmetricHeightMax ℝ (Nat.two_pow_pos k)
      (isOrderedPlaneTree_hierarchicalPlaneTree k)
      (isOrderedPlaneTree_trainTrackPlaneTree (2 ^ k) (Nat.two_pow_pos k))⟩

end Papers.arxiv_2601_19805
