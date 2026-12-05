/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yvain Bruned, Valentin Clarisse,
   "Kruskal-style algorithm for cubic Schrödinger equation molecule reduction",
   arXiv:2603.23298, https://arxiv.org/abs/2603.23298. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_23298.Defs

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Combinatorics.Graph.Connectivity.Component
import TauCeti.Combinatorics.Graph.Connectivity.EdgeCut

/-!
# Trees, Couples, Oscillatory Integrals, and Molecules

Formalization of Section 2 of *Kruskal-style algorithm for cubic Schrödinger
equation molecule reduction* (`arXiv:2603.23298v1`) inside `namespace Papers.arxiv_2603_23298`:
* Regular tree couples and mini-tree insertions (`Definition \ref{def_tree_couple}`):
  `trivialCouple`, `trivialCouple_isRegular`, `TreeCouple.IsMiniOneInsert.card_nodes`,
  `TreeCouple.IsMiniThreeInsert.card_nodes`, and `exampleFig3Couple` (`Figure 3`).
* Oscillatory integrals (`Definition \ref{decoration}`): `WaveKinetic.treeOscIntegral_leaf` and
  Fubini product factorization `WaveKinetic.coupleOscIntegral_eq_mul_treeOscIntegral`.
* Molecule bond bounds and base molecules: `Molecule.edgeMultiplicity_le_three`,
  `Molecule.ncard_edgeSet_le_two_mul_sub_one`, `Molecule.IsBase.connected`, and
  `Molecule.IsBase.degree_dichotomy`.
* Couple-to-molecule construction (`Definition \ref{molecule2}`): `TreeCouple.isBase_molecule`,
  `TreeCouple.connected_moleculeGraph`, `TreeCouple.inducedBondDecoration`,
  `TreeCouple.inducedBondDecoration_kirchhoff`,
  `TreeCouple.inducedBondDecoration_mem_admissibleDecorations`, and `exampleSixAtomMolecule`.

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2603_23298

open Set MeasureTheory
open scoped BigOperators Graph Sym2

/-! ### 1. Regularity of Trivial Couple, Mini-Tree Counting, and Figure 3 -/
namespace TernaryTree
private theorem image_cons_insert (s : Finset (List (Fin 3))) (i : Fin 3) (p : List (Fin 3)) :
    (insert p s).image (i :: ·) = insert (i :: p) (s.image (i :: ·)) :=
  Finset.image_insert _ _ _
/-- Expanding a leaf `target ∈ T.leafNodes` adds `target` to `T.branchNodes`. -/
theorem branchNodes_expandLeaf (T : TernaryTree) {target : List (Fin 3)}
    (ht : target ∈ T.leafNodes) :
    (T.expandLeaf target).branchNodes = insert target T.branchNodes := by
  induction T generalizing target with
  | leaf => rw [leafNodes_leaf, Finset.mem_singleton] at ht; subst ht; simp [expandLeaf_leaf_nil]
  | branch l m r ihl ihm ihr =>
    rcases target with _ | ⟨i, p⟩
    · simp at ht
    · rw [cons_mem_leafNodes_iff] at ht; rcases ht with ⟨_, _, _, _, hp⟩
      fin_cases i
      · rw [show (⟨0, by omega⟩ : Fin 3) = 0 from rfl, expandLeaf_branch_zero]
        simp only [branchNodes_branch, childSubtree_branch] at hp ⊢
        rw [ihl hp, image_cons_insert, Finset.insert_union, Finset.insert_union, Finset.insert_comm]
      · rw [show (⟨1, by omega⟩ : Fin 3) = 1 from rfl, expandLeaf_branch_one]
        simp only [branchNodes_branch, childSubtree_branch] at hp ⊢
        rw [ihm hp, image_cons_insert, Finset.union_insert, Finset.insert_union, Finset.insert_comm]
      · rw [show (⟨2, by omega⟩ : Fin 3) = 2 from rfl, expandLeaf_branch_two]
        simp only [branchNodes_branch, childSubtree_branch] at hp ⊢
        rw [ihr hp, image_cons_insert, Finset.union_insert, Finset.insert_comm]
/-- Expanding a leaf `target ∈ T.leafNodes` increases the number of branching nodes by `1`. -/
theorem card_branchNodes_expandLeaf (T : TernaryTree) {target : List (Fin 3)}
    (ht : target ∈ T.leafNodes) :
    (T.expandLeaf target).branchNodes.card = T.branchNodes.card + 1 := by
  rw [branchNodes_expandLeaf T ht, Finset.card_insert_of_notMem]
  exact Finset.disjoint_right.mp T.disjoint_branchNodes_leafNodes ht
/-- Expanding a leaf `target ∈ T.leafNodes` increases the number of leaves by `2`. -/
theorem card_leafNodes_expandLeaf (T : TernaryTree) {target : List (Fin 3)}
    (ht : target ∈ T.leafNodes) :
    (T.expandLeaf target).leafNodes.card = T.leafNodes.card + 2 := by
  rw [card_leafNodes, card_branchNodes_expandLeaf T ht, card_leafNodes]; omega
/-- Any leaf `p ≠ target` of `T` remains a leaf after expanding `target`. -/
theorem mem_leafNodes_expandLeaf_of_ne (T : TernaryTree) {target p : List (Fin 3)}
    (ht : target ∈ T.leafNodes) (hp : p ∈ T.leafNodes) (hne : p ≠ target) :
    p ∈ (T.expandLeaf target).leafNodes := by
  induction T generalizing target p with
  | leaf => rw [leafNodes_leaf, Finset.mem_singleton] at ht hp; exact absurd (hp.trans ht.symm) hne
  | branch l m r ihl ihm ihr =>
    rcases target with _ | ⟨j, q⟩
    · simp at ht
    · rcases p with _ | ⟨i, p'⟩
      · simp at hp
      · rw [cons_mem_leafNodes_iff] at ht hp
        rcases ht with ⟨_, _, _, _, hq⟩; rcases hp with ⟨_, _, _, _, hp'⟩
        by_cases hij : i = j
        · subst hij; have hpq : p' ≠ q := fun h ↦ hne (congrArg _ h); fin_cases i
          · simpa [expandLeaf_branch_zero, childSubtree_branch] using ihl hq hp' hpq
          · simpa [expandLeaf_branch_one, childSubtree_branch] using ihm hq hp' hpq
          · simpa [expandLeaf_branch_two, childSubtree_branch] using ihr hq hp' hpq
        · fin_cases j <;> fin_cases i <;> first | exact absurd rfl hij |
            simpa [expandLeaf_branch_zero, expandLeaf_branch_one, expandLeaf_branch_two,
              childSubtree_branch] using hp'

end TernaryTree

/-- The trivial tree couple `(leaf, leaf, swap)` having `0` atoms and `2` paired leaves. -/
def trivialCouple : TreeCouple where
  posTree := .leaf
  negTree := .leaf
  pair := Sum.swap
  pair_involutive x := by cases x <;> rfl
  sign_pair l := by
    rcases l with ⟨p, hp⟩ | ⟨p, hp⟩ <;>
      (rw [TernaryTree.leafNodes_leaf, Finset.mem_singleton] at hp; subst hp; rfl)

/-- The trivial couple is regular (`Definition \ref{def_tree_couple}`). -/
theorem trivialCouple_isRegular : trivialCouple.IsRegular :=
  TreeCouple.IsRegular.trivial trivialCouple rfl rfl

/-- The trivial couple is not nontrivial (it has `0` atoms). -/
theorem trivialCouple_not_isNontrivial : ¬ trivialCouple.IsNontrivial := by
  rintro ⟨a | a⟩ <;> exact Finset.notMem_empty a.1 a.2

namespace TreeCouple

/-- A `(1, 1)`-mini-tree insertion adds `1` atom and `2` leaves. -/
theorem IsMiniOneInsert.card_nodes {Q Q' : TreeCouple} (h : Q.IsMiniOneInsert Q') :
    Fintype.card (CoupleAtom Q') = Fintype.card (CoupleAtom Q) + 1 ∧
      Fintype.card (CoupleLeaf Q'.posTree Q'.negTree) =
        Fintype.card (CoupleLeaf Q.posTree Q.negTree) + 2 := by
  rcases h with ⟨l₀, _, _, _, _, _, _, hpos, hneg, _⟩
  cases l₀ with
  | inl x =>
    dsimp only at hpos hneg; simp only [Fintype.card_sum, Fintype.card_coe, hpos, hneg,
      Q.posTree.card_branchNodes_expandLeaf x.2, Q.posTree.card_leafNodes_expandLeaf x.2]; omega
  | inr x =>
    dsimp only at hpos hneg; simp only [Fintype.card_sum, Fintype.card_coe, hpos, hneg,
      Q.negTree.card_branchNodes_expandLeaf x.2, Q.negTree.card_leafNodes_expandLeaf x.2]; omega

/-- A `(3, 3)`-mini-tree insertion adds `2` atoms and `4` leaves. -/
theorem IsMiniThreeInsert.card_nodes {Q Q' : TreeCouple} (h : Q.IsMiniThreeInsert Q') :
    Fintype.card (CoupleAtom Q') = Fintype.card (CoupleAtom Q) + 2 ∧
      Fintype.card (CoupleLeaf Q'.posTree Q'.negTree) =
        Fintype.card (CoupleLeaf Q.posTree Q.negTree) + 4 := by
  rcases h with ⟨l₀, _, _, hpos, hneg, _, _⟩
  have hne := Q.pair_ne l₀
  rcases hl₀ : l₀ with x | x <;> rcases hpl₀ : Q.pair l₀ with y | y <;>
    (rw [hpl₀, hl₀] at hpos hneg; dsimp only at hpos hneg
     simp only [Bool.false_eq_true, ↓reduceIte] at hpos hneg)
  · have hxy : y.1 ≠ x.1 := fun heq ↦
      hne (by rw [hpl₀, hl₀]; exact congrArg Sum.inl (Subtype.ext heq))
    have hy' := Q.posTree.mem_leafNodes_expandLeaf_of_ne x.2 y.2 hxy
    simp only [Fintype.card_sum, Fintype.card_coe, hpos, hneg,
      (Q.posTree.expandLeaf x.1).card_branchNodes_expandLeaf hy',
      Q.posTree.card_branchNodes_expandLeaf x.2,
      (Q.posTree.expandLeaf x.1).card_leafNodes_expandLeaf hy',
      Q.posTree.card_leafNodes_expandLeaf x.2]; omega
  · simp only [Fintype.card_sum, Fintype.card_coe, hpos, hneg,
      Q.posTree.card_branchNodes_expandLeaf x.2, Q.negTree.card_branchNodes_expandLeaf y.2,
      Q.posTree.card_leafNodes_expandLeaf x.2, Q.negTree.card_leafNodes_expandLeaf y.2]; omega
  · simp only [Fintype.card_sum, Fintype.card_coe, hpos, hneg,
      Q.posTree.card_branchNodes_expandLeaf y.2, Q.negTree.card_branchNodes_expandLeaf x.2,
      Q.posTree.card_leafNodes_expandLeaf y.2, Q.negTree.card_leafNodes_expandLeaf x.2]; omega
  · have hxy : y.1 ≠ x.1 := fun heq ↦
      hne (by rw [hpl₀, hl₀]; exact congrArg Sum.inr (Subtype.ext heq))
    have hy' := Q.negTree.mem_leafNodes_expandLeaf_of_ne x.2 y.2 hxy
    simp only [Fintype.card_sum, Fintype.card_coe, hpos, hneg,
      (Q.negTree.expandLeaf x.1).card_branchNodes_expandLeaf hy',
      Q.negTree.card_branchNodes_expandLeaf x.2,
      (Q.negTree.expandLeaf x.1).card_leafNodes_expandLeaf hy',
      Q.negTree.card_leafNodes_expandLeaf x.2]; omega

end TreeCouple

/-- The ternary tree depicted in `Figure 3`: root `[]` with children `[0]`
and `[1]` expanded into 3-leaf ternary subtrees and `[2]` a leaf. -/
def exampleFig3Tree : TernaryTree :=
  .branch (.branch .leaf .leaf .leaf) (.branch .leaf .leaf .leaf) .leaf

/-- The symmetric tree couple `(T, T, swap)` pairing each leaf of `T` with its mirror leaf. -/
def symmetricSwapCouple (T : TernaryTree) : TreeCouple where
  posTree := T
  negTree := T
  pair := Sum.swap
  pair_involutive x := by cases x <;> rfl
  sign_pair l := by
    have hq : ∀ q : List (Fin 3),
        TernaryTree.nodeSign (-1) q = -TernaryTree.nodeSign 1 q := fun q ↦ by
      induction q using List.reverseRecOn with
      | nil => rfl
      | append_singleton r j ih => simp [TernaryTree.nodeSign_append_singleton, ih]
    rcases l with ⟨p, _⟩ | ⟨p, _⟩ <;> simp [hq]

private theorem symmetricSwapCouple_miniThree {T : TernaryTree} {p : List (Fin 3)}
    (hp : p ∈ T.leafNodes) :
    (symmetricSwapCouple T).IsMiniThreeInsert (symmetricSwapCouple (T.expandLeaf p)) := by
  refine ⟨.inl ⟨p, hp⟩, Equiv.refl (Fin 3), fun k ↦ ?_, rfl, rfl, fun k l' hside haddr ↦ ?_,
    fun z _ _ l' hside haddr ↦ ?_⟩
  · have hq : ∀ q : List (Fin 3),
        TernaryTree.nodeSign (-1) q = -TernaryTree.nodeSign 1 q := fun q ↦ by
      induction q using List.reverseRecOn with
      | nil => rfl
      | append_singleton r j ih => simp [TernaryTree.nodeSign_append_singleton, ih]
    dsimp only [symmetricSwapCouple, Equiv.refl_apply, Sum.swap_inl]
    simp only [coupleLeafSign_inl, coupleLeafSign_inr, hq]
    rcases Int.units_eq_one_or (TernaryTree.nodeSign 1 p) with h1 | h1 <;>
      fin_cases k <;> simp [h1]
  · cases l' with
    | inl _ => exact ⟨Iff.rfl, haddr⟩
    | inr _ => exact False.elim (by simp at hside)
  · cases z <;> cases l' <;> first | exact ⟨Iff.rfl, haddr⟩ | exact False.elim (by simp at hside)

/-- The 6-atom, 14-leaf regular tree couple depicted in `Figure 3`. -/
def exampleFig3Couple : TreeCouple := symmetricSwapCouple exampleFig3Tree
/-- `exampleFig3Couple` is regular, constructed from `trivialCouple` by three `(3, 3)`-mini-tree
insertions at `[]`, `[0]`, and `[1]`. -/
theorem exampleFig3Couple_isRegular : exampleFig3Couple.IsRegular := by
  have h1 : (symmetricSwapCouple .leaf).IsRegular := trivialCouple_isRegular
  have h2 := TreeCouple.IsRegular.miniThree h1
    (symmetricSwapCouple_miniThree (by simp : ([] : List (Fin 3)) ∈ TernaryTree.leaf.leafNodes))
  have h3 := TreeCouple.IsRegular.miniThree h2
    (symmetricSwapCouple_miniThree (by decide : [0] ∈ (TernaryTree.leaf.expandLeaf []).leafNodes))
  exact TreeCouple.IsRegular.miniThree h3
    (symmetricSwapCouple_miniThree
      (by decide : [1] ∈ ((TernaryTree.leaf.expandLeaf []).expandLeaf [0]).leafNodes))

/-! ### 2. Oscillatory Integrals on Leaves and Tree Couples -/
namespace WaveKinetic
/-- On a leaf tree `⟨.leaf, σ₀⟩`, the oscillatory integral evaluates to `1`. -/
theorem treeOscIntegral_leaf (σ₀ : ℤˣ) (t : ℝ) (α : ↥TernaryTree.leaf.branchNodes → ℝ) :
    treeOscIntegral ⟨.leaf, σ₀⟩ t α = 1 := by
  have hdom : treeTimeDomain .leaf t = Set.univ := by
    ext τ; simp only [treeTimeDomain_def, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨fun p ↦ False.elim (Finset.notMem_empty p.1 p.2),
      fun p ↦ False.elim (Finset.notMem_empty p.1 p.2)⟩
  rw [treeOscIntegral_def, hdom, MeasureTheory.setIntegral_univ]
  have hempty : IsEmpty ↥TernaryTree.leaf.branchNodes := ⟨fun p ↦ Finset.notMem_empty p.1 p.2⟩
  have hprod : ∀ (x : ↥({ tree := TernaryTree.leaf, rootSign := σ₀ } :
      SignedTernaryTree).tree.branchNodes → ℝ),
      (∏ p : ↥({ tree := TernaryTree.leaf, rootSign := σ₀ } :
        SignedTernaryTree).tree.branchNodes,
        Complex.exp (Complex.I * Real.pi *
          (({ tree := TernaryTree.leaf, rootSign := σ₀ } : SignedTernaryTree).sign p.1 : ℤ) *
            α p * x p)) = 1 := fun _ ↦
    Finset.prod_eq_one fun p _ ↦ False.elim (Finset.notMem_empty p.1 p.2)
  simp_rw [hprod]
  rw [MeasureTheory.integral_const, MeasureTheory.measureReal_def]
  simp [MeasureTheory.volume_pi]
/-- Fubini product factorization of the couple oscillatory integral (`TeX` line 1312):
`ℬ_𝒬(t⁺, t⁻, α) = 𝒜_{𝒯⁺}(t⁺, α⁺) * 𝒜_{𝒯⁻}(t⁻, α⁻)`. -/
theorem coupleOscIntegral_eq_mul_treeOscIntegral (Q : TreeCouple) (tPos tNeg : ℝ)
    (α : CoupleAtom Q → ℝ) :
    coupleOscIntegral Q tPos tNeg α =
      treeOscIntegral ⟨Q.posTree, 1⟩ tPos (fun p ↦ α (.inl p)) *
        treeOscIntegral ⟨Q.negTree, -1⟩ tNeg (fun p ↦ α (.inr p)) := by
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : CoupleAtom Q ↦ ℝ)
  have hmp : MeasurePreserving e.symm volume volume :=
    MeasureTheory.volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : CoupleAtom Q ↦ ℝ)
  have hpre : e.symm ⁻¹' (coupleTimeDomain Q tPos tNeg) =
      treeTimeDomain Q.posTree tPos ×ˢ treeTimeDomain Q.negTree tNeg := by
    ext ⟨τ₁, τ₂⟩
    simp only [Set.mem_preimage, coupleTimeDomain_def, treeTimeDomain_def, Set.mem_prod,
      Set.mem_ofPred_eq, Sum.forall, e, MeasurableEquiv.coe_sumPiEquivProdPi_symm,
      Equiv.sumPiEquivProdPi_symm_apply]
    exact ⟨fun ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩ ↦
        ⟨⟨fun p ↦ ⟨h1 p, h3 p⟩, h5⟩, ⟨fun p ↦ ⟨h2 p, h4 p⟩, h6⟩⟩,
      fun ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩ ↦ ⟨⟨fun p ↦ (h1 p).1, fun p ↦ (h2 p).1⟩,
        fun p ↦ (h1 p).2, fun p ↦ (h2 p).2, h3, h4⟩⟩
  rw [coupleOscIntegral_def, treeOscIntegral_def, treeOscIntegral_def,
    ← hmp.setIntegral_preimage_emb e.symm.measurableEmbedding, hpre]
  have hint : ∀ z : (↥Q.posTree.branchNodes → ℝ) × (↥Q.negTree.branchNodes → ℝ),
      (∏ a : CoupleAtom Q,
        Complex.exp (Complex.I * Real.pi * (coupleAtomSign a : ℤ) * α a * (e.symm z a))) =
      (∏ a : ↥Q.posTree.branchNodes,
        Complex.exp (Complex.I * Real.pi *
          (({ tree := Q.posTree, rootSign := 1 } : SignedTernaryTree).sign a.1 : ℤ) *
            α (.inl a) * z.1 a)) *
      (∏ a : ↥Q.negTree.branchNodes,
        Complex.exp (Complex.I * Real.pi *
          (({ tree := Q.negTree, rootSign := -1 } : SignedTernaryTree).sign a.1 : ℤ) *
            α (.inr a) * z.2 a)) := by
    intro ⟨τ₁, τ₂⟩; rw [Fintype.prod_sum_type]; rfl
  simp_rw [hint, MeasureTheory.Measure.volume_eq_prod]
  exact MeasureTheory.setIntegral_prod_mul
    (fun z : ↥Q.posTree.branchNodes → ℝ ↦ ∏ a : ↥Q.posTree.branchNodes,
      Complex.exp (Complex.I * Real.pi *
        (({ tree := Q.posTree, rootSign := 1 } : SignedTernaryTree).sign a.1 : ℤ) *
          α (.inl a) * z a))
    (fun z : ↥Q.negTree.branchNodes → ℝ ↦ ∏ a : ↥Q.negTree.branchNodes,
      Complex.exp (Complex.I * Real.pi *
        (({ tree := Q.negTree, rootSign := -1 } : SignedTernaryTree).sign a.1 : ℤ) *
          α (.inr a) * z a))
    _ _
end WaveKinetic

/-! ### 3. Molecule Bond Bound, Base Molecule Dichotomy, and Couple-to-Molecule -/
namespace Molecule
/-- Between two distinct atoms of a molecule, there is at most one triple bond (`Proposition`). -/
theorem edgeMultiplicity_le_three {α β : Type*} (M : Molecule α β) {u w : α} (huw : u ≠ w) :
    M.graph.edgeMultiplicity u w ≤ 3 := by
  by_cases hu : u ∈ V(M.graph)
  · by_cases hw : w ∈ V(M.graph)
    · by_contra hgt
      have hfinE : Finite E(M.graph) := M.edgeSet_finite.to_subtype
      have hge4 : 4 ≤ (M.graph.linkEdgeSet u w).ncard := by
        rw [← Graph.edgeMultiplicity_def]; omega
      have hdeg_bound : ∀ x, (M.graph.incidenceSet x).ncard + (M.graph.loopSet x).ncard ≤ 4 :=
        fun x ↦ by rw [← M.graph.degree_eq_ncard_add_ncard_of_finite x]; exact M.degree_le_four x
      have hinc_eq : ∀ x, M.graph.linkEdgeSet u w ⊆ M.graph.incidenceSet x →
          M.graph.linkEdgeSet u w = M.graph.incidenceSet x ∧ M.graph.degree x = 4 := by
        intro x hsub
        have hfin := M.edgeSet_finite.subset (M.graph.incidenceSet_subset_edgeSet x)
        have hbx := hdeg_bound x
        have heq := Set.eq_of_subset_of_ncard_le hsub (by omega) hfin
        refine ⟨heq, ?_⟩
        have hbd : (M.graph.linkEdgeSet u w).ncard = (Graph.incidenceSet x).ncard :=
          congrArg Set.ncard heq
        rw [← heq] at hbx; rw [M.graph.degree_eq_ncard_add_ncard_of_finite x]; omega
      obtain ⟨hFu_eq, _⟩ := hinc_eq u (M.graph.linkEdgeSet_subset_incidenceSet_left u w)
      obtain ⟨hFw_eq, _⟩ := hinc_eq w (M.graph.linkEdgeSet_subset_incidenceSet_right u w)
      have hcut : M.graph.edgeCut {u, w} = ∅ := by
        ext e
        simp only [Graph.mem_edgeCut_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro x y hxy hx hy
        rcases hx with hx | hx
        · subst x
          have heF : e ∈ M.graph.linkEdgeSet u w := hFu_eq ▸ hxy.inc_left
          rcases ((Graph.mem_linkEdgeSet_iff M.graph u w e).mp heF).eq_and_eq_or_eq_and_eq hxy with
            ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact hy (.inr h2.symm); exact hy (.inl h1.symm)]
        · subst x
          have heF : e ∈ M.graph.linkEdgeSet u w := hFw_eq ▸ hxy.inc_left
          rcases ((Graph.mem_linkEdgeSet_iff M.graph u w e).mp heF).eq_and_eq_or_eq_and_eq hxy with
            ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact hy (.inr h2.symm); exact hy (.inl h1.symm)]
      refine M.not_all_degree_four (M.graph.connectedComponentOf u hu) fun z hz ↦ ?_
      rcases ((M.graph.mem_vertexSet_connectedComponentOf_iff hu).mp hz).mem_of_edgeCut_eq_empty
        hcut (by simp) with rfl | rfl <;> assumption
    · have hemp : M.graph.linkEdgeSet u w = ∅ := Set.eq_empty_of_forall_notMem fun e he ↦
        hw ((Graph.mem_linkEdgeSet_iff M.graph u w e).mp he).right_mem
      rw [Graph.edgeMultiplicity_def, hemp, Set.ncard_empty]; omega
  · have hemp : M.graph.linkEdgeSet u w = ∅ := Set.eq_empty_of_forall_notMem fun e he ↦
      hu ((Graph.mem_linkEdgeSet_iff M.graph u w e).mp he).left_mem
    rw [Graph.edgeMultiplicity_def, hemp, Set.ncard_empty]; omega

/-- A nonempty molecule with `n` atoms has at most `2n - 1` bonds (`Proposition`). -/
theorem ncard_edgeSet_le_two_mul_sub_one {α β : Type*} (M : Molecule α β)
    (hne : V(M.graph).Nonempty) :
    E(M.graph).ncard ≤ 2 * V(M.graph).ncard - 1 := by
  classical
  have hfinV : Finite V(M.graph) := M.vertexSet_finite.to_subtype
  have hfinE : Finite E(M.graph) := M.edgeSet_finite.to_subtype
  let _ : Fintype V(M.graph) := M.vertexSet_finite.fintype
  let Vfin := V(M.graph).toFinset
  have hcardV : Vfin.card = V(M.graph).ncard := by
    rw [← Set.ncard_coe_finset, Set.coe_toFinset]
  obtain ⟨v₀, hv₀⟩ := hne
  obtain ⟨w, hwC, hwne4⟩ :
      ∃ w ∈ V((M.graph.connectedComponentOf v₀ hv₀).1), M.graph.degree w ≠ 4 := by
    by_contra hall; push Not at hall
    exact M.not_all_degree_four (M.graph.connectedComponentOf v₀ hv₀) hall
  have hwVfin : w ∈ Vfin := Set.mem_toFinset.mpr
    ((M.graph.connectedComponentOf v₀ hv₀).property.le.vertexSet_mono hwC)
  have hwle3 : M.graph.degree w ≤ 3 := by have := M.degree_le_four w; omega
  have hhand : ∑ v ∈ Vfin, M.graph.degree v = 2 * E(M.graph).ncard :=
    M.graph.sum_degree_toFinset_vertexSet_eq_two_mul_ncard_edgeSet
  have hsum_le : ∑ v ∈ Vfin, M.graph.degree v ≤ 4 * Vfin.card - 1 := by
    rw [← Finset.add_sum_erase Vfin M.graph.degree hwVfin]
    have herase_le : ∑ v ∈ Vfin.erase w, M.graph.degree v ≤ 4 * (Vfin.erase w).card := by
      calc ∑ v ∈ Vfin.erase w, M.graph.degree v
          ≤ ∑ _v ∈ Vfin.erase w, 4 := Finset.sum_le_sum fun v _ ↦ M.degree_le_four v
        _ = 4 * (Vfin.erase w).card := by simp [Nat.mul_comm]
    have hcard_erase : (Vfin.erase w).card + 1 = Vfin.card := Finset.card_erase_add_one hwVfin
    omega
  omega

private theorem base_sum_deficit {α β : Type*} {M : Molecule α β} (hBase : M.IsBase) :
    ∑ v ∈ (let _ := M.vertexSet_finite.fintype; V(M.graph).toFinset),
      (4 - M.graph.degree v) = 2 := by
  classical
  have hfinV : Finite V(M.graph) := M.vertexSet_finite.to_subtype
  have hfinE : Finite E(M.graph) := M.edgeSet_finite.to_subtype
  let _ : Fintype V(M.graph) := M.vertexSet_finite.fintype
  let Vfin := V(M.graph).toFinset
  change ∑ v ∈ Vfin, (4 - M.graph.degree v) = 2
  have hcardV : Vfin.card = V(M.graph).ncard := by
    rw [← Set.ncard_coe_finset, Set.coe_toFinset]
  have hposV : 1 ≤ Vfin.card := by
    rw [hcardV]; exact hBase.1.ncard_pos M.vertexSet_finite
  have htot : ∑ v ∈ Vfin, (M.graph.degree v + (4 - M.graph.degree v)) = 4 * Vfin.card := by
    have h4 : ∀ v ∈ Vfin, M.graph.degree v + (4 - M.graph.degree v) = 4 := fun v _ ↦ by
      have := M.degree_le_four v; omega
    rw [Finset.sum_congr rfl h4, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hhand : ∑ v ∈ Vfin, M.graph.degree v = 2 * E(M.graph).ncard :=
    M.graph.sum_degree_toFinset_vertexSet_eq_two_mul_ncard_edgeSet
  rw [Finset.sum_add_distrib, hhand, hBase.2, ← hcardV] at htot
  omega

/-- Every base molecule (`V.Nonempty ∧ |E| = 2|V| - 1`) is connected (`Proposition`). -/
theorem IsBase.connected {α β : Type*} {M : Molecule α β} (hBase : M.IsBase) :
    M.graph.Connected := by
  classical
  have hfinV : Finite V(M.graph) := M.vertexSet_finite.to_subtype
  have hfinE : Finite E(M.graph) := M.edgeSet_finite.to_subtype
  let _ : Fintype V(M.graph) := M.vertexSet_finite.fintype
  let Vfin := V(M.graph).toFinset
  let defic : α → ℕ := fun v ↦ 4 - M.graph.degree v
  have hsum_defic : ∑ v ∈ Vfin, defic v = 2 := base_sum_deficit hBase
  have hcomp_defic : ∀ (u : α) (hu : u ∈ V(M.graph)),
      2 ≤ ∑ v ∈ (M.vertexSet_finite.subset
        (M.graph.connectedComponentOf u hu).property.le.vertexSet_mono).toFinset, defic v := by
    intro u hu
    let C := M.graph.connectedComponentOf u hu
    have hCV : V(C.1) ⊆ V(M.graph) := C.property.le.vertexSet_mono
    have hCfin : V(C.1).Finite := M.vertexSet_finite.subset hCV
    let Cfin := hCfin.toFinset
    have hCfin_sub : (Cfin : Set α) ⊆ V(M.graph) := by rwa [Set.Finite.coe_toFinset]
    have hcut : M.graph.edgeCut V(C.1) = ∅ := by
      rw [Graph.edgeCut_eq_empty_iff_forall_reachable]
      intro x y hxy hx
      exact (M.graph.mem_vertexSet_connectedComponentOf_iff hu).mpr
        (((M.graph.mem_vertexSet_connectedComponentOf_iff hu).mp hx).trans hxy)
    have hsub_hand := M.graph.sum_degree_eq_two_mul_ncard_induce_add_ncard_edgeCut hCfin_sub
    rw [Set.Finite.coe_toFinset, hcut, Set.ncard_empty, add_zero] at hsub_hand
    have hCtot : ∑ v ∈ Cfin, (M.graph.degree v + defic v) = 4 * Cfin.card := by
      have h4 : ∀ v ∈ Cfin, M.graph.degree v + defic v = 4 := fun v _ ↦ by
        have := M.degree_le_four v; dsimp [defic]; omega
      rw [Finset.sum_congr rfl h4, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    rw [Finset.sum_add_distrib, hsub_hand] at hCtot
    obtain ⟨w, hwC, hwne4⟩ : ∃ w ∈ V(C.1), M.graph.degree w ≠ 4 := by
      by_contra hall; push Not at hall; exact M.not_all_degree_four C hall
    have hwCfin : w ∈ Cfin := hCfin.mem_toFinset.mpr hwC
    have hwpos : 1 ≤ defic w := by have := M.degree_le_four w; dsimp [defic]; omega
    have hle_sum : defic w ≤ ∑ v ∈ Cfin, defic v :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hwCfin
    simp only [Cfin] at hCtot hle_sum; omega
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨hBase.1, fun u w hu hw ↦ ?_⟩
  by_contra hnreach
  let C₁ := M.graph.connectedComponentOf u hu; let C₂ := M.graph.connectedComponentOf w hw
  have hC₁fin : V(C₁.1).Finite := M.vertexSet_finite.subset C₁.property.le.vertexSet_mono
  have hC₂fin : V(C₂.1).Finite := M.vertexSet_finite.subset C₂.property.le.vertexSet_mono
  let S₁ := hC₁fin.toFinset; let S₂ := hC₂fin.toFinset
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]; intro z hz₁ hz₂
    exact hnreach (((M.graph.mem_vertexSet_connectedComponentOf_iff hu).mp
      (hC₁fin.mem_toFinset.mp hz₁)).trans
      ((M.graph.mem_vertexSet_connectedComponentOf_iff hw).mp (hC₂fin.mem_toFinset.mp hz₂)).symm)
  have hsub : S₁ ∪ S₂ ⊆ Vfin := by
    intro z hz; rcases Finset.mem_union.mp hz with hz₁ | hz₂
    · exact Set.mem_toFinset.mpr (C₁.property.le.vertexSet_mono (hC₁fin.mem_toFinset.mp hz₁))
    · exact Set.mem_toFinset.mpr (C₂.property.le.vertexSet_mono (hC₂fin.mem_toFinset.mp hz₂))
  have hsum_le : ∑ v ∈ S₁ ∪ S₂, defic v ≤ ∑ v ∈ Vfin, defic v :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
  rw [Finset.sum_union hdisj] at hsum_le
  have h1 : 2 ≤ ∑ v ∈ S₁, defic v := hcomp_defic u hu
  have h2 : 2 ≤ ∑ v ∈ S₂, defic v := hcomp_defic w hw
  omega

/-- A base molecule has either two atoms of degree `3` and all others of degree `4`, or one atom
of degree `2` and all others of degree `4` (`Proposition`). -/
theorem IsBase.degree_dichotomy {α β : Type*} {M : Molecule α β} (hBase : M.IsBase) :
    (∃ u w, u ≠ w ∧ u ∈ V(M.graph) ∧ w ∈ V(M.graph) ∧
      M.graph.degree u = 3 ∧ M.graph.degree w = 3 ∧
      ∀ z ∈ V(M.graph), z ≠ u → z ≠ w → M.graph.degree z = 4) ∨
    (∃ u ∈ V(M.graph), M.graph.degree u = 2 ∧
      ∀ z ∈ V(M.graph), z ≠ u → M.graph.degree z = 4) := by
  classical
  have hfinV : Finite V(M.graph) := M.vertexSet_finite.to_subtype
  have hfinE : Finite E(M.graph) := M.edgeSet_finite.to_subtype
  let _ : Fintype V(M.graph) := M.vertexSet_finite.fintype
  let Vfin := V(M.graph).toFinset
  let defic : α → ℕ := fun v ↦ 4 - M.graph.degree v
  have hsum_defic : ∑ v ∈ Vfin, defic v = 2 := base_sum_deficit hBase
  let S := Vfin.filter fun v ↦ defic v ≠ 0
  have hsumS : ∑ v ∈ S, defic v = 2 := by
    rw [← hsum_defic]; exact Finset.sum_subset (Finset.filter_subset _ _) fun v _ hvS ↦ by
      simp only [S, Finset.mem_filter, not_and, not_not] at hvS; exact hvS ‹_›
  have hS_card_le : S.card ≤ 2 := by
    have hle : ∑ _v ∈ S, 1 ≤ ∑ v ∈ S, defic v := Finset.sum_le_sum fun v hv ↦ by
      have hne : defic v ≠ 0 := (Finset.mem_filter.mp hv).2; omega
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hle; omega
  have hS_card_ne0 : S.card ≠ 0 := fun h0 ↦ by
    rw [Finset.card_eq_zero.mp h0, Finset.sum_empty] at hsumS; omega
  have hnotS : ∀ z ∈ V(M.graph), z ∉ S → M.graph.degree z = 4 := by
    intro z hz hzS; have hz0 : defic z = 0 := by_contra fun hne ↦
      hzS (Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr hz, hne⟩)
    have := M.degree_le_four z; dsimp [defic] at hz0; omega
  rcases Nat.eq_or_lt_of_le hS_card_le with h2 | hlt2
  · left; rw [Finset.card_eq_two] at h2; rcases h2 with ⟨u, w, huw, hSuw⟩
    have huS : u ∈ S := hSuw ▸ (by simp : u ∈ ({u, w} : Finset α))
    have hwS : w ∈ S := hSuw ▸ (by simp : w ∈ ({u, w} : Finset α))
    have hdu : defic u ≠ 0 := (Finset.mem_filter.mp huS).2
    have hdw : defic w ≠ 0 := (Finset.mem_filter.mp hwS).2
    rw [hSuw, Finset.sum_pair huw] at hsumS
    refine ⟨u, w, huw, Set.mem_toFinset.mp (Finset.mem_filter.mp huS).1,
      Set.mem_toFinset.mp (Finset.mem_filter.mp hwS).1, by dsimp [defic] at hdu hdw hsumS; omega,
      by dsimp [defic] at hdu hdw hsumS; omega,
      fun z hz hzu hzw ↦ hnotS z hz (by rw [hSuw]; simp [hzu, hzw])⟩
  · right; have h1 : S.card = 1 := by omega
    rw [Finset.card_eq_one] at h1; rcases h1 with ⟨u, hSu⟩
    have huS : u ∈ S := hSu ▸ (by simp : u ∈ ({u} : Finset α))
    have huV : u ∈ V(M.graph) := Set.mem_toFinset.mp (Finset.mem_filter.mp huS).1
    rw [hSu, Finset.sum_singleton] at hsumS
    refine ⟨u, huV, by dsimp [defic] at hsumS; omega,
      fun z hz hzu ↦ hnotS z hz (by rw [hSu]; simp [hzu])⟩

end Molecule

namespace TreeCouple

private theorem card_nonroot_branchNodes (T : TernaryTree) :
    Fintype.card {a : ↥T.branchNodes // a.1 ≠ []} =
      if T.branchNodes.card = 0 then 0 else T.branchNodes.card - 1 := by
  classical
  cases T with
  | leaf => simp
  | branch l m r =>
    have hnil : ([] : List (Fin 3)) ∈ (TernaryTree.branch l m r).branchNodes := by simp
    let B := (TernaryTree.branch l m r).branchNodes
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.card_ne_zero.mpr ⟨[], hnil⟩))]
    have heq : Fintype.card {a : ↥B // a.1 ≠ []} = (B.erase []).card := by
      rw [← Fintype.card_coe]; refine Fintype.card_congr
        ⟨fun a ↦ ⟨a.1.1, Finset.mem_erase.mpr ⟨a.2, a.1.2⟩⟩,
         fun a ↦ ⟨⟨a.1, (Finset.mem_erase.mp a.2).2⟩, (Finset.mem_erase.mp a.2).1⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [heq, Finset.card_erase_of_mem hnil]

private theorem card_neg_leaves (Q : TreeCouple) :
    Fintype.card {l : CoupleLeaf Q.posTree Q.negTree // coupleLeafSign l = -1} =
      Q.posTree.branchNodes.card + Q.negTree.branchNodes.card + 1 := by
  classical
  let L := CoupleLeaf Q.posTree Q.negTree
  let Sneg : Finset L := Finset.univ.filter fun l ↦ coupleLeafSign l = -1
  let Spos : Finset L := Finset.univ.filter fun l ↦ coupleLeafSign l = 1
  have hpart : Sneg.card + Spos.card = Fintype.card L := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext l; simp only [Sneg, Spos, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]; rcases Int.units_eq_one_or (coupleLeafSign l) with h | h <;> simp [h]
    · rw [Finset.disjoint_left]; intro l h1 h2
      simp only [Sneg, Spos, Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
  have hbij : Sneg.card = Spos.card :=
    Finset.card_bij (fun l _ ↦ Q.pair l)
      (fun l hl ↦ by simp only [Sneg, Spos, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
                     simp [Q.sign_pair, hl])
      (fun _ _ _ _ h ↦ Q.pair_involutive.injective h)
      (fun l hl ↦ ⟨Q.pair l, by
        simp only [Sneg, Spos, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
        simp [Q.sign_pair, hl], Q.pair_pair l⟩)
  have hL : Fintype.card L = 2 * (Q.posTree.branchNodes.card + Q.negTree.branchNodes.card) + 2 := by
    simp only [L, Fintype.card_sum, Fintype.card_coe, Q.posTree.card_leafNodes,
      Q.negTree.card_leafNodes]; omega
  have hcard : Sneg.card = Q.posTree.branchNodes.card + Q.negTree.branchNodes.card + 1 := by omega
  exact (Fintype.card_congr (Equiv.subtypeEquivRight fun l ↦ by simp [Sneg, Finset.mem_univ])).trans
    ((Fintype.card_coe Sneg).trans hcard)

private theorem card_coupleBond (Q : TreeCouple) (hQ : Q.IsNontrivial) :
    Fintype.card (CoupleBond Q) =
      2 * (Q.posTree.branchNodes.card + Q.negTree.branchNodes.card) - 1 := by
  classical
  let nPos := Q.posTree.branchNodes.card; let nNeg := Q.negTree.branchNodes.card
  have hnonempty : 1 ≤ nPos + nNeg := by
    rcases hQ with ⟨a | a⟩ <;> [have := Finset.card_pos.mpr ⟨a.1, a.2⟩;
      have := Finset.card_pos.mpr ⟨a.1, a.2⟩] <;> omega
  have hleft : Fintype.card {a : CoupleAtom Q // coupleAtomAddr a ≠ []} =
      (if nPos = 0 then 0 else nPos - 1) + (if nNeg = 0 then 0 else nNeg - 1) := by
    have heq : Fintype.card {a : CoupleAtom Q // coupleAtomAddr a ≠ []} =
        Fintype.card ({a : ↥Q.posTree.branchNodes // a.1 ≠ []} ⊕
          {a : ↥Q.negTree.branchNodes // a.1 ≠ []}) :=
      Fintype.card_congr
        ⟨fun a ↦ match a with | ⟨.inl x, hx⟩ => .inl ⟨x, hx⟩ | ⟨.inr x, hx⟩ => .inr ⟨x, hx⟩,
         fun a ↦ match a with | .inl ⟨x, hx⟩ => ⟨.inl x, hx⟩ | .inr ⟨x, hx⟩ => ⟨.inr x, hx⟩,
         fun a ↦ by rcases a with ⟨_ | _, _⟩ <;> rfl,
         fun a ↦ by rcases a with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl⟩
    rw [heq, Fintype.card_sum, card_nonroot_branchNodes, card_nonroot_branchNodes]
  let NegL := {l : CoupleLeaf Q.posTree Q.negTree // coupleLeafSign l = -1}
  let GoodL := {l : CoupleLeaf Q.posTree Q.negTree //
    coupleLeafSign l = -1 ∧ coupleLeafAddr l ≠ [] ∧ coupleLeafAddr (Q.pair l) ≠ []}
  let SGood : Finset NegL := Finset.univ.filter fun l ↦
    coupleLeafAddr l.1 ≠ [] ∧ coupleLeafAddr (Q.pair l.1) ≠ []
  let SBad1 : Finset NegL := Finset.univ.filter fun l ↦ coupleLeafAddr l.1 = []
  let SBad2 : Finset NegL := Finset.univ.filter fun l ↦ coupleLeafAddr (Q.pair l.1) = []
  have hgood_eq : Fintype.card GoodL = SGood.card := by
    rw [← Fintype.card_coe]; refine Fintype.card_congr
      ⟨fun l ↦ ⟨⟨l.1, l.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.2.2⟩⟩,
       fun l ↦ ⟨l.1.1, l.1.2, (Finset.mem_filter.mp l.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hbad_disj : Disjoint SBad1 SBad2 := by
    rw [Finset.disjoint_left]; intro l h1 h2
    have ha1 := (Finset.mem_filter.mp h1).2; have ha2 := (Finset.mem_filter.mp h2).2
    have hneg0 : nNeg = 0 := by
      cases hl : l.1 with
      | inl x => have hs := l.2; simp only [hl, coupleLeafAddr_inl, coupleLeafSign_inl] at ha1 hs
                 simp [ha1] at hs
      | inr x => simp only [hl, coupleLeafAddr_inr] at ha1
                 have hx := x.2; rw [ha1, TernaryTree.nil_mem_leafNodes_iff] at hx; simp [nNeg, hx]
    have hpos0 : nPos = 0 := by
      cases hpl : Q.pair l.1 with
      | inl x => simp only [hpl, coupleLeafAddr_inl] at ha2
                 have hx := x.2; rw [ha2, TernaryTree.nil_mem_leafNodes_iff] at hx; simp [nPos, hx]
      | inr x => have hs := Q.sign_pair l.1
                 simp only [hpl, coupleLeafAddr_inr, coupleLeafSign_inr, l.2] at ha2 hs
                 simp [ha2] at hs
    omega
  have hunion : SGood ∪ (SBad1 ∪ SBad2) = Finset.univ := by
    ext l; simp only [SGood, SBad1, SBad2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]; tauto
  have hdisj_all : Disjoint SGood (SBad1 ∪ SBad2) := by
    rw [Finset.disjoint_left]; intro l h1 h2
    simp only [SGood, SBad1, SBad2, Finset.mem_union, Finset.mem_filter] at h1 h2; tauto
  have hSGood_sum : SGood.card + SBad1.card + SBad2.card = nPos + nNeg + 1 := by
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj_all, Finset.card_union_of_disjoint hbad_disj,
      Finset.card_univ, card_neg_leaves] at hc; omega
  have hSBad1 : SBad1.card = if nNeg = 0 then 1 else 0 := by
    cases hT : Q.negTree with
    | leaf =>
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by simp [nNeg, hT]) h), Finset.card_eq_one]
      refine ⟨⟨.inr ⟨[], by simp [hT]⟩, rfl⟩, ?_⟩
      ext ⟨l, hl⟩; simp only [SBad1, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      cases l with
      | inl x =>
        refine ⟨fun ha ↦ ?_, fun h ↦ by cases h⟩
        simp only [coupleLeafAddr_inl] at ha; simp [coupleLeafSign_inl, ha] at hl
      | inr x => simp only [coupleLeafAddr_inr]
                 exact ⟨fun ha ↦ Subtype.ext (congrArg Sum.inr (Subtype.ext ha)),
                   fun h ↦ by cases h; rfl⟩
    | branch l m r =>
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by simp [nNeg, hT])), Finset.card_eq_zero]
      ext ⟨l', hl'⟩; simp only [SBad1, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      cases l' with
      | inl x =>
        intro ha; simp only [coupleLeafAddr_inl] at ha; simp [coupleLeafSign_inl, ha] at hl'
      | inr x => intro ha; simp only [coupleLeafAddr_inr] at ha
                 have hx := x.2; rw [ha, hT, TernaryTree.nil_mem_leafNodes_iff] at hx; cases hx
  have hSBad2 : SBad2.card = if nPos = 0 then 1 else 0 := by
    cases hT : Q.posTree with
    | leaf =>
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by simp [nPos, hT]) h), Finset.card_eq_one]
      let r₀ : CoupleLeaf Q.posTree Q.negTree := .inl ⟨[], by simp [hT]⟩
      refine ⟨⟨Q.pair r₀, by rw [Q.sign_pair]; rfl⟩, ?_⟩
      ext l; simp only [SBad2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun ha ↦ Subtype.ext ?_, fun h ↦ by rw [h, Q.pair_pair]; rfl⟩
      have hpr : Q.pair l.1 = r₀ := by
        cases hp : Q.pair l.1 with
        | inl x => rw [hp] at ha; exact congrArg Sum.inl (Subtype.ext ha)
        | inr x => have hs := Q.sign_pair l.1; rw [hp] at ha hs
                   simp only [coupleLeafAddr_inr, coupleLeafSign_inr, l.2] at ha hs; simp [ha] at hs
      dsimp only; rw [← hpr, Q.pair_pair]
    | branch l m r =>
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by simp [nPos, hT])), Finset.card_eq_zero]
      ext l'; simp only [SBad2, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      cases hp : Q.pair l'.1 with
      | inl x => intro ha; simp only [coupleLeafAddr_inl] at ha
                 have hx := x.2; rw [ha, hT, TernaryTree.nil_mem_leafNodes_iff] at hx; cases hx
      | inr x => intro ha; have hs := Q.sign_pair l'.1; rw [hp] at hs
                 simp only [coupleLeafAddr_inr, coupleLeafSign_inr, l'.2] at ha hs; simp [ha] at hs
  change Fintype.card (CoupleBond Q) = 2 * (nPos + nNeg) - 1; rw [Fintype.card_sum, hleft, hgood_eq]
  split_ifs at hleft hSBad1 hSBad2 ⊢ <;> omega

/-- For any nontrivial tree couple `Q`, its associated molecule `Q.molecule hQ` is a base molecule
(`Definition \ref{molecule2}`). -/
theorem isBase_molecule (Q : TreeCouple) (hQ : Q.IsNontrivial) :
    (Q.molecule hQ).IsBase := by
  refine ⟨?_, ?_⟩
  · obtain ⟨a⟩ := hQ; exact ⟨a, Set.mem_univ a⟩
  · change E(Q.moleculeGraph).ncard = 2 * V(Q.moleculeGraph).ncard - 1
    rw [vertexSet_moleculeGraph, edgeSet_moleculeGraph, Set.ncard_univ, Set.ncard_univ,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      card_coupleBond Q hQ, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
/-- The molecule graph of any nontrivial tree couple is connected. -/
theorem connected_moleculeGraph (Q : TreeCouple) (hQ : Q.IsNontrivial) :
    Q.moleculeGraph.Connected := (Q.isBase_molecule hQ).connected

/-! ### 4. Induced Bond Decorations and Concrete 6-Atom Base Molecule -/
/-- The bond decoration `E((Q.molecule hQ).graph) → EuclideanSpace ℝ (Fin d)` induced by a couple
decoration `(kPos, kNeg)` (`Remark`). -/
def inducedBondDecoration (Q : TreeCouple) (hQ : Q.IsNontrivial) {d : ℕ}
    (kPos kNeg : List (Fin 3) → EuclideanSpace ℝ (Fin d)) :
    E((Q.molecule hQ).graph) → EuclideanSpace ℝ (Fin d)
  | ⟨.inl ⟨.inl x, _⟩, _⟩ => kPos x.1 | ⟨.inl ⟨.inr x, _⟩, _⟩ => kNeg x.1
  | ⟨.inr ⟨.inl x, _⟩, _⟩ => kPos x.1 | ⟨.inr ⟨.inr x, _⟩, _⟩ => kNeg x.1
/-- Child branch-node signed momentum contribution at slot `i` of atom `v`. -/
def branchChildTerm {d : ℕ} (Q : TreeCouple) (kPos kNeg : List (Fin 3) → EuclideanSpace ℝ (Fin d))
    (v : CoupleAtom Q) (i : Fin 3) : EuclideanSpace ℝ (Fin d) :=
  if coupleAtomAddr v ++ [i] ∈
      Sum.elim (fun _ ↦ Q.posTree.branchNodes) (fun _ ↦ Q.negTree.branchNodes) v then
    (coupleAtomSign v * TernaryTree.childSignFactor i : ℤ) •
      Sum.elim (fun _ ↦ kPos (coupleAtomAddr v ++ [i]))
        (fun _ ↦ kNeg (coupleAtomAddr v ++ [i])) v
  else 0
/-- Internal leaf-pairing signed momentum contribution at slot `i` of atom `v`. -/
def leafChildTerm {d : ℕ} (Q : TreeCouple) (kPos kNeg : List (Fin 3) → EuclideanSpace ℝ (Fin d))
    (v : CoupleAtom Q) (i : Fin 3) : EuclideanSpace ℝ (Fin d) :=
  if hl : coupleAtomAddr v ++ [i] ∈
      (match v with | .inl _ => Q.posTree.leafNodes | .inr _ => Q.negTree.leafNodes) then
    let l : CoupleLeaf Q.posTree Q.negTree := match v, hl with
      | .inl x, hl => .inl ⟨x.1 ++ [i], hl⟩ | .inr x, hl => .inr ⟨x.1 ++ [i], hl⟩
    if coupleLeafAddr (Q.pair l) = [] then 0 else
      (coupleLeafSign l : ℤ) • (match l with | .inl x => kPos x.1 | .inr x => kNeg x.1)
  else 0
/-- External (root-paired) leaf signed momentum contribution at slot `i` of atom `v`. -/
def extLeafChildTerm {d : ℕ} (Q : TreeCouple) (kPos kNeg : List (Fin 3) → EuclideanSpace ℝ (Fin d))
    (v : CoupleAtom Q) (i : Fin 3) : EuclideanSpace ℝ (Fin d) :=
  if hl : coupleAtomAddr v ++ [i] ∈
      (match v with | .inl _ => Q.posTree.leafNodes | .inr _ => Q.negTree.leafNodes) then
    let l : CoupleLeaf Q.posTree Q.negTree := match v, hl with
      | .inl x, hl => .inl ⟨x.1 ++ [i], hl⟩ | .inr x, hl => .inr ⟨x.1 ++ [i], hl⟩
    if coupleLeafAddr (Q.pair l) = [] then
      (coupleLeafSign l : ℤ) • (match l with | .inl x => kPos x.1 | .inr x => kNeg x.1)
    else 0
  else 0
/-- Total external leaf momentum entering atom `v` from root-paired child leaves. -/
def externalLeafMom {d : ℕ} (Q : TreeCouple) (kPos kNeg : List (Fin 3) → EuclideanSpace ℝ (Fin d))
    (v : CoupleAtom Q) : EuclideanSpace ℝ (Fin d) := ∑ i : Fin 3, extLeafChildTerm Q kPos kNeg v i
/-- Target Kirchhoff momentum vector `c_v` at atom `v` induced by `(kPos, kNeg)`. It vanishes at
every degree-`4` atom. -/
def inducedKirchhoffTarget {d : ℕ} (Q : TreeCouple)
    (kPos kNeg : List (Fin 3) → EuclideanSpace ℝ (Fin d)) (v : CoupleAtom Q) :
    EuclideanSpace ℝ (Fin d) :=
  externalLeafMom Q kPos kNeg v -
    (if coupleAtomAddr v = [] then
      (coupleAtomSign v : ℤ) • Sum.elim (fun x ↦ kPos x.1) (fun x ↦ kNeg x.1) v
    else 0)
/-- Target dispersion scalar `Γ_v` at atom `v` induced by `(kPos, kNeg)` and `β`. -/
noncomputable def inducedDispersionTarget {d : ℕ} (Q : TreeCouple) (β : Fin d → ℝ)
    (kPos kNeg : List (Fin 3) → EuclideanSpace ℝ (Fin d)) (v : CoupleAtom Q) : ℝ :=
  ∑ᶠ e : E(Q.moleculeGraph),
    (@Molecule.signedIncidence _ _ ⟨Q.moleculeGraph, Q.moleculeOrient,
      Q.isMolecule_moleculeGraph ⟨v⟩⟩ (Classical.decEq (CoupleAtom Q)) v e : ℝ) *
      WaveKinetic.twistedNormSq β (Q.inducedBondDecoration ⟨v⟩ kPos kNeg e)
/-- Every bond momentum induced by a couple decoration lies in `ℤ_L^d`. -/
theorem inducedBondDecoration_mem_torusDualLattice {d : ℕ} {L : ℝ} (Q : TreeCouple)
    (hQ : Q.IsNontrivial) {kPos kNeg : List (Fin 3) → EuclideanSpace ℝ (Fin d)}
    (hDec : Q.IsDecoration L kPos kNeg) (e : E((Q.molecule hQ).graph)) :
    Q.inducedBondDecoration hQ kPos kNeg e ∈ WaveKinetic.torusDualLattice d L := by
  rcases e with ⟨⟨⟨x | x, _⟩⟩ | ⟨⟨x | x, _⟩⟩, _⟩
  · exact hDec.1.1 x.1 (Q.posTree.branchNodes_union_leafNodes ▸ Finset.mem_union_left _ x.2)
  · exact hDec.2.1.1 x.1 (Q.negTree.branchNodes_union_leafNodes ▸ Finset.mem_union_left _ x.2)
  · exact hDec.1.1 x.1 (Q.posTree.branchNodes_union_leafNodes ▸ Finset.mem_union_right _ x.2)
  · exact hDec.2.1.1 x.1 (Q.negTree.branchNodes_union_leafNodes ▸ Finset.mem_union_right _ x.2)
private theorem coupleAtomParent_inl_val {Q : TreeCouple} (x : ↥Q.posTree.branchNodes) (ha) :
    (coupleAtomParent (.inl x : CoupleAtom Q) ha : CoupleAtom Q) =
      .inl ⟨x.1.dropLast, TernaryTree.dropLast_mem_branchNodes_of_ne_nil
        (Q.posTree.branchNodes_union_leafNodes ▸ Finset.mem_union_left _ x.2) ha⟩ := rfl
private theorem coupleAtomParent_inr_val {Q : TreeCouple} (x : ↥Q.negTree.branchNodes) (ha) :
    (coupleAtomParent (.inr x : CoupleAtom Q) ha : CoupleAtom Q) =
      .inr ⟨x.1.dropLast, TernaryTree.dropLast_mem_branchNodes_of_ne_nil
        (Q.negTree.branchNodes_union_leafNodes ▸ Finset.mem_union_left _ x.2) ha⟩ := rfl
private theorem coupleLeafParentAtom_inl_val {Q : TreeCouple} (x : ↥Q.posTree.leafNodes) (hl) :
    (coupleLeafParentAtom (.inl x : CoupleLeaf Q.posTree Q.negTree) hl : CoupleAtom Q) =
      .inl ⟨x.1.dropLast, TernaryTree.dropLast_mem_branchNodes_of_ne_nil
        (Q.posTree.branchNodes_union_leafNodes ▸ Finset.mem_union_right _ x.2) hl⟩ := rfl
private theorem coupleLeafParentAtom_inr_val {Q : TreeCouple} (x : ↥Q.negTree.leafNodes) (hl) :
    (coupleLeafParentAtom (.inr x : CoupleLeaf Q.posTree Q.negTree) hl : CoupleAtom Q) =
      .inr ⟨x.1.dropLast, TernaryTree.dropLast_mem_branchNodes_of_ne_nil
        (Q.negTree.branchNodes_union_leafNodes ▸ Finset.mem_union_right _ x.2) hl⟩ := rfl
private theorem sum_pc_bond_flow {M : Type*} [AddCommGroup M] (Q : TreeCouple)
    (hQ : Q.IsNontrivial) (fPos fNeg : List (Fin 3) → M) (v : CoupleAtom Q) :
    let gPC : {a : CoupleAtom Q // coupleAtomAddr a ≠ []} → M :=
      fun b ↦ Sum.elim (fun x ↦ fPos x.1) (fun x ↦ fNeg x.1) b.1
    ∑ b : {a : CoupleAtom Q // coupleAtomAddr a ≠ []},
      (@Molecule.signedIncidence _ _ (Q.molecule hQ) (Classical.decEq (CoupleAtom Q)) v
        ⟨.inl b, Set.mem_univ _⟩) • gPC b =
      (if coupleAtomAddr v = [] then 0 else
        (coupleAtomSign v : ℤ) • Sum.elim (fun x ↦ fPos x.1) (fun x ↦ fNeg x.1) v) -
      ∑ i : Fin 3,
        if coupleAtomAddr v ++ [i] ∈
            Sum.elim (fun _ ↦ Q.posTree.branchNodes) (fun _ ↦ Q.negTree.branchNodes) v then
          (coupleAtomSign v * TernaryTree.childSignFactor i : ℤ) •
            Sum.elim (fun _ ↦ fPos (coupleAtomAddr v ++ [i]))
              (fun _ ↦ fNeg (coupleAtomAddr v ++ [i])) v
        else 0 := by
  classical
  intro gPC
  have hterm : ∀ b : {a : CoupleAtom Q // coupleAtomAddr a ≠ []},
      (@Molecule.signedIncidence _ _ (Q.molecule hQ) (Classical.decEq (CoupleAtom Q)) v
        ⟨.inl b, Set.mem_univ _⟩) • gPC b =
      (if b.1 = v then (coupleAtomSign v : ℤ) •
        Sum.elim (fun x ↦ fPos x.1) (fun x ↦ fNeg x.1) v else 0) -
      (if coupleAtomParent b.1 b.2 = v then
        (coupleAtomSign b.1 : ℤ) •
          Sum.elim (fun x ↦ fPos x.1) (fun x ↦ fNeg x.1) b.1 else 0) := by
    rintro ⟨a, ha⟩
    have hpne : coupleAtomParent a ha ≠ a := by
      intro heq; have hlen := congrArg (fun u ↦ (coupleAtomAddr u).length) heq
      have hpos := List.length_pos_of_ne_nil ha
      cases a <;>
        simp only [coupleAtomParent_inl_val, coupleAtomParent_inr_val, coupleAtomAddr_inl,
          coupleAtomAddr_inr, List.length_dropLast] at hlen hpos <;> omega
    simp only [Molecule.signedIncidence_def, molecule_orient_tail, molecule_orient_head,
      bondTail_def, bondHead_def]
    rcases Int.units_eq_one_or (coupleAtomSign a) with hs | hs
    · simp only [hs, ↓reduceIte, Units.val_one, one_zsmul]; by_cases hav : a = v
      · subst hav; simp [gPC, hs, ite_eq_right_iff.mpr (fun h ↦ absurd h hpne)]
      · by_cases hpv : coupleAtomParent a ha = v
        · have hne_ap : a ≠ coupleAtomParent a ha := hpne.symm; subst hpv; simp [gPC, hne_ap]
        · simp [hav, hpv]
    · simp only [hs, Units.val_neg, Units.val_one, neg_smul, one_zsmul]; by_cases hav : a = v
      · subst hav; simp [gPC, hs, ite_eq_right_iff.mpr (fun h ↦ absurd h hpne), sub_eq_add_neg]
      · by_cases hpv : coupleAtomParent a ha = v
        · have hne_ap : a ≠ coupleAtomParent a ha := hpne.symm
          subst hpv; simp [gPC, hne_ap, sub_eq_add_neg]
        · simp [hav, hpv]
  simp_rw [hterm, Finset.sum_sub_distrib]; congr 1
  · by_cases hv0 : coupleAtomAddr v = []
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hv0 h), Finset.sum_eq_zero]
      rintro ⟨a, ha⟩ _; dsimp only; split_ifs with hav
      · exact absurd ((congrArg coupleAtomAddr hav).trans hv0) ha
      · rfl
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hv0), Finset.sum_eq_single ⟨v, hv0⟩]
      · simp
      · rintro ⟨a, ha⟩ _ hne; rw [ite_eq_right_iff.mpr (fun hav ↦ absurd (Subtype.ext hav) hne)]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · have hfilt : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (p : ι → Prop) [DecidablePred p]
        (g : ι → M), ∑ x : ι, (if p x then g x else 0) = ∑ x ∈ Finset.univ.filter p, g x :=
      fun _ _ _ _ _ g ↦ by rw [← Finset.sum_filter]
    rw [hfilt {a : CoupleAtom Q // coupleAtomAddr a ≠ []}
        (fun b ↦ coupleAtomParent b.1 b.2 = v) _,
      hfilt (Fin 3)
        (fun i ↦ coupleAtomAddr v ++ [i] ∈
          Sum.elim (fun _ ↦ Q.posTree.branchNodes) (fun _ ↦ Q.negTree.branchNodes) v)
        (fun i ↦ (coupleAtomSign v * TernaryTree.childSignFactor i : ℤ) •
          Sum.elim (fun _ ↦ fPos (coupleAtomAddr v ++ [i]))
            (fun _ ↦ fNeg (coupleAtomAddr v ++ [i])) v)]
    refine Finset.sum_bij (fun b _ ↦ (coupleAtomAddr b.1).getLast b.2)
      (fun b hb ↦ ?_) (fun b₁ hb₁ b₂ hb₂ heq ↦ ?_) (fun i hi ↦ ?_) (fun b hb ↦ ?_)
    · have hpv := (Finset.mem_filter.mp hb).2; subst hpv
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      cases b with | mk a ha => cases a with
        | inl val =>
          simp only [coupleAtomParent_inl_val, coupleAtomAddr_inl, Sum.elim_inl]
          rw [List.dropLast_append_getLast]; exact val.2
        | inr val =>
          simp only [coupleAtomParent_inr_val, coupleAtomAddr_inr, Sum.elim_inr]
          rw [List.dropLast_append_getLast]; exact val.2
    · have hpv₁ := (Finset.mem_filter.mp hb₁).2; have hpv₂ := (Finset.mem_filter.mp hb₂).2
      ext; rcases b₁ with ⟨a₁, ha₁⟩; rcases b₂ with ⟨a₂, ha₂⟩
      rcases a₁ with val₁ | val₁ <;> rcases a₂ with val₂ | val₂ <;> cases v <;>
        simp only [coupleAtomParent_inl_val, coupleAtomParent_inr_val, Sum.inl.injEq,
          Sum.inr.injEq, reduceCtorEq] at hpv₁ hpv₂
      · have h1 : val₁.1.dropLast = val₂.1.dropLast :=
          (congrArg Subtype.val hpv₁).trans (congrArg Subtype.val hpv₂).symm
        have hne₁ : val₁.1 ≠ [] := ha₁; have hne₂ : val₂.1 ≠ [] := ha₂
        have hlast : val₁.1.getLast hne₁ = val₂.1.getLast hne₂ := heq
        simp only [Sum.inl.injEq]; apply Subtype.ext
        rw [← List.dropLast_append_getLast hne₁, ← List.dropLast_append_getLast hne₂, h1, hlast]
      · have h1 : val₁.1.dropLast = val₂.1.dropLast :=
          (congrArg Subtype.val hpv₁).trans (congrArg Subtype.val hpv₂).symm
        have hne₁ : val₁.1 ≠ [] := ha₁; have hne₂ : val₂.1 ≠ [] := ha₂
        have hlast : val₁.1.getLast hne₁ = val₂.1.getLast hne₂ := heq
        simp only [Sum.inr.injEq]; apply Subtype.ext
        rw [← List.dropLast_append_getLast hne₁, ← List.dropLast_append_getLast hne₂, h1, hlast]
    · have hiB := (Finset.mem_filter.mp hi).2
      cases v with
      | inl val =>
        refine ⟨⟨.inl ⟨val.1 ++ [i], hiB⟩, by simp [coupleAtomAddr_inl]⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp [coupleAtomAddr_inl]⟩
        simp only [coupleAtomParent_inl_val]; exact congrArg Sum.inl (Subtype.ext (by simp))
      | inr val =>
        refine ⟨⟨.inr ⟨val.1 ++ [i], hiB⟩, by simp [coupleAtomAddr_inr]⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp [coupleAtomAddr_inr]⟩
        simp only [coupleAtomParent_inr_val]; exact congrArg Sum.inr (Subtype.ext (by simp))
    · have hpv := (Finset.mem_filter.mp hb).2; subst hpv
      rcases b with ⟨a, ha⟩; rcases a with val | val
      · have hne : val.1 ≠ [] := ha
        dsimp only [gPC]
        simp only [coupleAtomParent_inl_val, coupleAtomSign_inl, coupleAtomAddr_inl, Sum.elim_inl]
        have hdrop := TernaryTree.nodeSign_append_singleton 1 val.1.dropLast (val.1.getLast hne)
        rw [List.dropLast_append_getLast hne] at hdrop
        rw [hdrop, Units.val_mul, List.dropLast_append_getLast hne]
      · have hne : val.1 ≠ [] := ha
        dsimp only [gPC]
        simp only [coupleAtomParent_inr_val, coupleAtomSign_inr, coupleAtomAddr_inr, Sum.elim_inr]
        have hdrop := TernaryTree.nodeSign_append_singleton (-1) val.1.dropLast (val.1.getLast hne)
        rw [List.dropLast_append_getLast hne] at hdrop
        rw [hdrop, Units.val_mul, List.dropLast_append_getLast hne]
private def mkChildLeaf (Q : TreeCouple) (v : CoupleAtom Q) (i : Fin 3)
    (hl : coupleAtomAddr v ++ [i] ∈
      (match v with | .inl _ => Q.posTree.leafNodes | .inr _ => Q.negTree.leafNodes)) :
    CoupleLeaf Q.posTree Q.negTree :=
  match v, hl with
  | .inl x, hl => .inl ⟨x.1 ++ [i], hl⟩ | .inr x, hl => .inr ⟨x.1 ++ [i], hl⟩
private theorem mkChildLeaf_addr {Q : TreeCouple} (v : CoupleAtom Q) (i : Fin 3) (hl) :
    coupleLeafAddr (mkChildLeaf Q v i hl) = coupleAtomAddr v ++ [i] := by cases v <;> rfl
private theorem leaf_parent_eq_iff {Q : TreeCouple} {r : CoupleLeaf Q.posTree Q.negTree}
    {v : CoupleAtom Q} (hr : coupleLeafAddr r ≠ []) :
    coupleLeafParentAtom r hr = v ↔
      ∃ hl, r = mkChildLeaf Q v ((coupleLeafAddr r).getLast hr) hl := by
  cases r with
  | inl x => cases v with
    | inl y =>
      have hr' : x.1 ≠ [] := hr; simp only [coupleLeafParentAtom_inl_val, Sum.inl.injEq,
        coupleLeafAddr_inl, coupleAtomAddr_inl, mkChildLeaf]
      refine ⟨fun h ↦ ?_, fun ⟨_, h⟩ ↦ ?_⟩
      · subst h; have hx := x.2; rw [← List.dropLast_append_getLast hr'] at hx
        exact ⟨hx, Subtype.ext (List.dropLast_append_getLast hr').symm⟩
      · apply Subtype.ext; have h' := congrArg Subtype.val h; dsimp only at h' ⊢
        rw [h', List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton, List.append_nil]
    | inr y =>
      simp only [coupleLeafParentAtom_inl_val, reduceCtorEq, false_iff, not_exists]
      intro _ h; cases h
  | inr x => cases v with
    | inl y =>
      simp only [coupleLeafParentAtom_inr_val, reduceCtorEq, false_iff, not_exists]
      intro _ h; cases h
    | inr y =>
      have hr' : x.1 ≠ [] := hr; simp only [coupleLeafParentAtom_inr_val, Sum.inr.injEq,
        coupleLeafAddr_inr, coupleAtomAddr_inr, mkChildLeaf]
      refine ⟨fun h ↦ ?_, fun ⟨_, h⟩ ↦ ?_⟩
      · subst h; have hx := x.2; rw [← List.dropLast_append_getLast hr'] at hx
        exact ⟨hx, Subtype.ext (List.dropLast_append_getLast hr').symm⟩
      · apply Subtype.ext; have h' := congrArg Subtype.val h; dsimp only at h' ⊢
        rw [h', List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton, List.append_nil]
private theorem sum_lp_bond_flow {M : Type*} [AddCommGroup M] (Q : TreeCouple)
    (hQ : Q.IsNontrivial) (fPos fNeg : List (Fin 3) → M)
    (hpair : ∀ l : CoupleLeaf Q.posTree Q.negTree,
      (match l with | .inl x => fPos x.1 | .inr x => fNeg x.1) =
        (match Q.pair l with | .inl x => fPos x.1 | .inr x => fNeg x.1))
    (v : CoupleAtom Q) :
    let gLP : {l : CoupleLeaf Q.posTree Q.negTree //
      coupleLeafSign l = -1 ∧ coupleLeafAddr l ≠ [] ∧ coupleLeafAddr (Q.pair l) ≠ []} → M :=
      fun b ↦ Sum.elim (fun x ↦ fPos x.1) (fun x ↦ fNeg x.1) b.1
    ∑ b : {l : CoupleLeaf Q.posTree Q.negTree //
        coupleLeafSign l = -1 ∧ coupleLeafAddr l ≠ [] ∧ coupleLeafAddr (Q.pair l) ≠ []},
      (@Molecule.signedIncidence _ _ (Q.molecule hQ) (Classical.decEq (CoupleAtom Q)) v
        ⟨.inr b, Set.mem_univ _⟩) • gLP b =
      - ∑ i : Fin 3,
        if hl : coupleAtomAddr v ++ [i] ∈
            (match v with | .inl _ => Q.posTree.leafNodes | .inr _ => Q.negTree.leafNodes) then
          let l : CoupleLeaf Q.posTree Q.negTree := match v, hl with
            | .inl x, hl => .inl ⟨x.1 ++ [i], hl⟩ | .inr x, hl => .inr ⟨x.1 ++ [i], hl⟩
          if coupleLeafAddr (Q.pair l) = [] then 0 else
            (coupleLeafSign l : ℤ) • (match l with | .inl x => fPos x.1 | .inr x => fNeg x.1)
        else 0 := by
  classical
  intro gLP
  let leafVal : CoupleLeaf Q.posTree Q.negTree → M :=
    fun l ↦ Sum.elim (fun x ↦ fPos x.1) (fun x ↦ fNeg x.1) l
  let φ : CoupleLeaf Q.posTree Q.negTree → M := fun r ↦
    if hr : coupleLeafAddr r ≠ [] then
      if coupleLeafParentAtom r hr = v ∧ coupleLeafAddr (Q.pair r) ≠ [] then
        -(coupleLeafSign r : ℤ) • leafVal r else 0
    else 0
  let Bnd := {l : CoupleLeaf Q.posTree Q.negTree //
    coupleLeafSign l = -1 ∧ coupleLeafAddr l ≠ [] ∧ coupleLeafAddr (Q.pair l) ≠ []}
  have hterm : ∀ b : Bnd, (@Molecule.signedIncidence _ _ (Q.molecule hQ)
      (Classical.decEq (CoupleAtom Q)) v ⟨.inr b, Set.mem_univ _⟩) • gLP b =
      φ b.1 + φ (Q.pair b.1) := by
    rintro ⟨l, hsign, hne₁, hne₂⟩
    have hpsign : coupleLeafSign (Q.pair l) = 1 := by rw [Q.sign_pair, hsign]; rfl
    have hpp : Q.pair (Q.pair l) = l := Q.pair_pair l
    have hval : Sum.elim (fun x ↦ fPos x.1) (fun x ↦ fNeg x.1) l =
        Sum.elim (fun x ↦ fPos x.1) (fun x ↦ fNeg x.1) (Q.pair l) := by
      have h0 := hpair l
      rcases l with x | x <;> rcases hpl : Q.pair _ with y | y <;>
        simp only [hpl, Sum.elim_inl, Sum.elim_inr] at h0 ⊢ <;> exact h0
    clear hpair
    simp only [Molecule.signedIncidence_def, molecule_orient_tail, molecule_orient_head,
      bondTail_def, bondHead_def, φ, hpp, hsign, hpsign,
      Units.val_neg, Units.val_one, neg_neg, one_zsmul, neg_smul, gLP, leafVal]
    rw [hval]; split_ifs <;> simp_all [sub_eq_add_neg]
  simp_rw [hterm]
  have hsum_pair : ∑ b : Bnd, (φ b.1 + φ (Q.pair b.1)) =
      ∑ r : CoupleLeaf Q.posTree Q.negTree, φ r := by
    let Sneg := (Finset.univ : Finset (CoupleLeaf Q.posTree Q.negTree)).filter fun l ↦
      coupleLeafSign l = -1 ∧ coupleLeafAddr l ≠ [] ∧ coupleLeafAddr (Q.pair l) ≠ []
    let Spos := (Finset.univ : Finset (CoupleLeaf Q.posTree Q.negTree)).filter fun l ↦
      coupleLeafSign l = 1 ∧ coupleLeafAddr l ≠ [] ∧ coupleLeafAddr (Q.pair l) ≠ []
    have h1 : ∑ b : Bnd, φ b.1 = ∑ l ∈ Sneg, φ l :=
      Finset.sum_bij (fun b _ ↦ b.1) (fun b _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun l hl ↦ ⟨⟨l, (Finset.mem_filter.mp hl).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    have h2 : ∑ b : Bnd, φ (Q.pair b.1) = ∑ l ∈ Spos, φ l :=
      Finset.sum_bij (fun b _ ↦ Q.pair b.1)
        (fun b _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [Q.sign_pair, b.2.1]; rfl, b.2.2.2, by rw [Q.pair_pair]; exact b.2.2.1⟩)
        (fun _ _ _ _ h ↦ Subtype.ext (Q.pair_involutive.injective h))
        (fun l hl ↦ by
          have hlp := (Finset.mem_filter.mp hl).2; refine ⟨⟨Q.pair l, by rw [Q.sign_pair, hlp.1],
            hlp.2.2, by rw [Q.pair_pair]; exact hlp.2.1⟩, Finset.mem_univ _, Q.pair_pair l⟩)
        (fun _ _ ↦ rfl)
    rw [Finset.sum_add_distrib, h1, h2, ← Finset.sum_union]
    · refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_
      simp only [Sneg, Spos, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      simp only [φ]; split_ifs with hne₁ hcond <;>
        [rcases Int.units_eq_one_or (coupleLeafSign r) with hs | hs; rfl; rfl]
      · exact absurd ⟨hs, hne₁, hcond.2⟩ (fun h ↦ hr (.inr h))
      · exact absurd ⟨hs, hne₁, hcond.2⟩ (fun h ↦ hr (.inl h))
    · rw [Finset.disjoint_left]; intro l h1' h2'
      simp only [Sneg, Spos, Finset.mem_filter] at h1' h2'; rw [h1'.2.1] at h2'; cases h2'.2.1
  rw [hsum_pair]
  have hzero_out : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (p : ι → Prop) [DecidablePred p]
      (f : ι → M), (∀ x, ¬p x → f x = 0) → ∑ x : ι, f x = ∑ x ∈ Finset.univ.filter p, f x := by
    intro ι _ _ p _ f hf; symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx ↦
      hf x fun hp ↦ hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
  have hLHS_filt := hzero_out (CoupleLeaf Q.posTree Q.negTree)
    (fun r : CoupleLeaf Q.posTree Q.negTree ↦
      ∃ hr : coupleLeafAddr r ≠ [], coupleLeafParentAtom r hr = v ∧ coupleLeafAddr (Q.pair r) ≠ [])
    φ fun r hr ↦ by
      simp only [φ]; split_ifs with hne hcond <;> [exact absurd ⟨hne, hcond⟩ hr; rfl; rfl]
  let rhsTerm : Fin 3 → M := fun i ↦
    if hl : coupleAtomAddr v ++ [i] ∈
        (match v with | .inl _ => Q.posTree.leafNodes | .inr _ => Q.negTree.leafNodes) then
      if coupleLeafAddr (Q.pair (mkChildLeaf Q v i hl)) = [] then 0 else
        -(coupleLeafSign (mkChildLeaf Q v i hl) : ℤ) • leafVal (mkChildLeaf Q v i hl)
    else 0
  trans (∑ i : Fin 3, rhsTerm i)
  swap
  · rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_; cases v <;>
      (dsimp only [rhsTerm, mkChildLeaf, leafVal]
       split_ifs with hl hpair0 <;>
         simp only [↓reduceIte, neg_zero, neg_smul, Sum.elim_inl, Sum.elim_inr, *])
  have hrhs_filt := hzero_out (Fin 3)
    (fun i : Fin 3 ↦ ∃ hl, coupleLeafAddr (Q.pair (mkChildLeaf Q v i hl)) ≠ []) rhsTerm
    fun i hi ↦ by
      simp only [not_exists] at hi; dsimp only [rhsTerm]
      split_ifs with hl hpair0 <;> [rfl; exact absurd hpair0 (hi hl); rfl]
  rw [hLHS_filt, hrhs_filt]
  let childIdx : CoupleLeaf Q.posTree Q.negTree → Fin 3 := fun r ↦
    if hr : coupleLeafAddr r ≠ [] then (coupleLeafAddr r).getLast hr else 0
  have hchildIdx : ∀ (r : CoupleLeaf Q.posTree Q.negTree) (hr : coupleLeafAddr r ≠ []),
      childIdx r = (coupleLeafAddr r).getLast hr := fun r hr ↦ by simp [childIdx, hr]
  refine Finset.sum_nbij childIdx
    (fun r hr ↦ ?_) (fun r₁ hr₁ r₂ hr₂ heq ↦ ?_) (fun i hi ↦ ?_) (fun r hr ↦ ?_)
  · rcases (Finset.mem_filter.mp hr).2 with ⟨hne, hpv, hne2⟩
    obtain ⟨hl, hr_eq⟩ := (leaf_parent_eq_iff hne).mp hpv
    rw [Finset.mem_filter, hchildIdx r hne]; exact ⟨Finset.mem_univ _, hl, hr_eq ▸ hne2⟩
  · rcases (Finset.mem_filter.mp hr₁).2 with ⟨hne₁, hpv₁, _⟩
    rcases (Finset.mem_filter.mp hr₂).2 with ⟨hne₂, hpv₂, _⟩
    rw [hchildIdx r₁ hne₁, hchildIdx r₂ hne₂] at heq
    obtain ⟨_, hr₁_eq⟩ := (leaf_parent_eq_iff hne₁).mp hpv₁
    obtain ⟨_, hr₂_eq⟩ := (leaf_parent_eq_iff hne₂).mp hpv₂; rw [hr₁_eq, hr₂_eq]; simp only [heq]
  · rcases (Finset.mem_filter.mp hi).2 with ⟨hl, hne2⟩; let r := mkChildLeaf Q v i hl
    have hrne : coupleLeafAddr r ≠ [] := by rw [mkChildLeaf_addr]; simp
    have hlast : (coupleLeafAddr r).getLast hrne = i := by
      simp only [r, mkChildLeaf_addr, List.getLast_append_singleton]
    refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrne, ?_, hne2⟩, ?_⟩
    · rw [leaf_parent_eq_iff]; simp only [hlast]; exact ⟨hl, rfl⟩
    · rw [hchildIdx r hrne, hlast]
  · rcases (Finset.mem_filter.mp hr).2 with ⟨hne, hpv, hne2⟩
    obtain ⟨hl, hr_eq⟩ := (leaf_parent_eq_iff hne).mp hpv
    have hphi : φ r = -(coupleLeafSign r : ℤ) • leafVal r := by simp [φ, hne, hpv, hne2]
    have hrhs : rhsTerm (childIdx r) = -(coupleLeafSign r : ℤ) • leafVal r := by
      simp only [rhsTerm, hchildIdx r hne, hl, ↓reduceDIte, ← hr_eq, hne2, ↓reduceIte]
    exact hphi.trans hrhs.symm
private theorem child_terms_add_eq {d : ℕ} (Q : TreeCouple)
    (kPos kNeg : List (Fin 3) → EuclideanSpace ℝ (Fin d)) (v : CoupleAtom Q) (i : Fin 3) :
    branchChildTerm Q kPos kNeg v i + leafChildTerm Q kPos kNeg v i +
      extLeafChildTerm Q kPos kNeg v i =
    (coupleAtomSign v * TernaryTree.childSignFactor i : ℤ) •
      Sum.elim (fun _ ↦ kPos (coupleAtomAddr v ++ [i]))
        (fun _ ↦ kNeg (coupleAtomAddr v ++ [i])) v := by
  cases v with
  | inl x =>
    dsimp only [branchChildTerm, leafChildTerm, extLeafChildTerm, Sum.elim_inl]
    have hall := (Q.posTree.append_singleton_mem_allNodes_iff x.1 i).mpr x.2
    rw [← Q.posTree.branchNodes_union_leafNodes, Finset.mem_union] at hall
    have hdisj := Finset.disjoint_left.mp Q.posTree.disjoint_branchNodes_leafNodes
    rcases hall with hb | hl
    · have hnl : x.1 ++ [i] ∉ Q.posTree.leafNodes := fun hl ↦ hdisj hb hl
      simp only [coupleAtomAddr_inl, hb, ↓reduceIte, hnl, ↓reduceDIte, add_zero,
        coupleAtomSign_inl]
    · have hnb : x.1 ++ [i] ∉ Q.posTree.branchNodes := fun hb ↦ hdisj hb hl
      simp only [coupleAtomAddr_inl, hnb, ↓reduceIte, hl, ↓reduceDIte, zero_add,
        coupleLeafSign_inl, coupleAtomSign_inl, TernaryTree.nodeSign_append_singleton,
        Units.val_mul, mul_smul]
      split_ifs <;> simp only [add_zero, zero_add]
  | inr x =>
    dsimp only [branchChildTerm, leafChildTerm, extLeafChildTerm, Sum.elim_inr]
    have hall := (Q.negTree.append_singleton_mem_allNodes_iff x.1 i).mpr x.2
    rw [← Q.negTree.branchNodes_union_leafNodes, Finset.mem_union] at hall
    have hdisj := Finset.disjoint_left.mp Q.negTree.disjoint_branchNodes_leafNodes
    rcases hall with hb | hl
    · have hnl : x.1 ++ [i] ∉ Q.negTree.leafNodes := fun hl ↦ hdisj hb hl
      simp only [coupleAtomAddr_inr, hb, ↓reduceIte, hnl, ↓reduceDIte, add_zero,
        coupleAtomSign_inr]
    · have hnb : x.1 ++ [i] ∉ Q.negTree.branchNodes := fun hb ↦ hdisj hb hl
      simp only [coupleAtomAddr_inr, hnb, ↓reduceIte, hl, ↓reduceDIte, zero_add,
        coupleLeafSign_inr, coupleAtomSign_inr, TernaryTree.nodeSign_append_singleton,
        Units.val_mul, mul_smul]
      split_ifs <;> simp only [add_zero, zero_add]
/-- Kirchhoff momentum conservation at every atom (`Remark`). -/
theorem inducedBondDecoration_kirchhoff {d : ℕ} {L : ℝ} (Q : TreeCouple) (hQ : Q.IsNontrivial)
    {kPos kNeg : List (Fin 3) → EuclideanSpace ℝ (Fin d)} (hDec : Q.IsDecoration L kPos kNeg)
    (v : CoupleAtom Q) :
    ∑ᶠ e : E((Q.molecule hQ).graph),
      (@Molecule.signedIncidence _ _ (Q.molecule hQ) (Classical.decEq (CoupleAtom Q)) v e) •
        Q.inducedBondDecoration hQ kPos kNeg e =
      Q.inducedKirchhoffTarget kPos kNeg v := by
  classical
  rw [finsum_eq_sum_of_fintype]
  let equivE : E((Q.molecule hQ).graph) ≃ CoupleBond Q :=
    Equiv.ofBijective Subtype.val ⟨Subtype.val_injective, fun b ↦ ⟨⟨b, trivial⟩, rfl⟩⟩
  have hsum_univ : ∑ e : E((Q.molecule hQ).graph),
      (@Molecule.signedIncidence _ _ (Q.molecule hQ) (Classical.decEq (CoupleAtom Q)) v e) •
        Q.inducedBondDecoration hQ kPos kNeg e =
      ∑ b : CoupleBond Q,
        (@Molecule.signedIncidence _ _ (Q.molecule hQ) (Classical.decEq (CoupleAtom Q)) v
          ⟨b, trivial⟩) • Q.inducedBondDecoration hQ kPos kNeg ⟨b, trivial⟩ :=
    Fintype.sum_equiv equivE _ _ fun _ ↦ rfl
  rw [hsum_univ, Fintype.sum_sum_type]
  have hpc1 : ∀ b : {a : CoupleAtom Q // coupleAtomAddr a ≠ []},
      (@Molecule.signedIncidence _ _ (Q.molecule hQ) (Classical.decEq (CoupleAtom Q)) v
        ⟨.inl b, Set.mem_univ _⟩) • Q.inducedBondDecoration hQ kPos kNeg ⟨.inl b, trivial⟩ =
      (@Molecule.signedIncidence _ _ (Q.molecule hQ) (Classical.decEq (CoupleAtom Q)) v
        ⟨.inl b, Set.mem_univ _⟩) •
        Sum.elim (fun x ↦ kPos x.1) (fun x ↦ kNeg x.1) b.1 := by
    rintro ⟨a, _⟩; cases a <;> rfl
  have hlp1 : ∀ b : {l : CoupleLeaf Q.posTree Q.negTree //
      coupleLeafSign l = -1 ∧ coupleLeafAddr l ≠ [] ∧ coupleLeafAddr (Q.pair l) ≠ []},
      (@Molecule.signedIncidence _ _ (Q.molecule hQ) (Classical.decEq (CoupleAtom Q)) v
        ⟨.inr b, Set.mem_univ _⟩) • Q.inducedBondDecoration hQ kPos kNeg ⟨.inr b, trivial⟩ =
      (@Molecule.signedIncidence _ _ (Q.molecule hQ) (Classical.decEq (CoupleAtom Q)) v
        ⟨.inr b, Set.mem_univ _⟩) •
        Sum.elim (fun x ↦ kPos x.1) (fun x ↦ kNeg x.1) b.1 := by
    rintro ⟨l, _⟩; cases l <;> rfl
  simp_rw [hpc1, hlp1]
  rw [sum_pc_bond_flow Q hQ kPos kNeg v, sum_lp_bond_flow Q hQ kPos kNeg hDec.2.2 v]
  have hdec_v : (coupleAtomSign v : ℤ) • Sum.elim (fun x ↦ kPos x.1) (fun x ↦ kNeg x.1) v =
      ∑ i : Fin 3, (coupleAtomSign v * TernaryTree.childSignFactor i : ℤ) •
        Sum.elim (fun _ ↦ kPos (coupleAtomAddr v ++ [i]))
          (fun _ ↦ kNeg (coupleAtomAddr v ++ [i])) v := by
    rw [Fin.sum_univ_three]; cases v with
    | inl x => simpa [SignedTernaryTree.sign_def, add_assoc] using hDec.1.2 x.1 x.2
    | inr x => simpa [SignedTernaryTree.sign_def, add_assoc] using hDec.2.1.2 x.1 x.2
  have hsum_all : (∑ i : Fin 3, branchChildTerm Q kPos kNeg v i) +
      (∑ i : Fin 3, leafChildTerm Q kPos kNeg v i) + externalLeafMom Q kPos kNeg v =
      (coupleAtomSign v : ℤ) • Sum.elim (fun x ↦ kPos x.1) (fun x ↦ kNeg x.1) v := by
    dsimp only [externalLeafMom]; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, hdec_v]
    exact Finset.sum_congr rfl fun i _ ↦ child_terms_add_eq Q kPos kNeg v i
  have hbl : (∑ i : Fin 3, branchChildTerm Q kPos kNeg v i) +
      (∑ i : Fin 3, leafChildTerm Q kPos kNeg v i) =
      (coupleAtomSign v : ℤ) • Sum.elim (fun x ↦ kPos x.1) (fun x ↦ kNeg x.1) v -
        externalLeafMom Q kPos kNeg v := eq_sub_of_add_eq hsum_all
  cases v with
  | inl val =>
    dsimp only [branchChildTerm, leafChildTerm, inducedKirchhoffTarget] at hbl ⊢
    rw [sub_eq_add_neg, add_assoc, ← neg_add, hbl]
    by_cases hv0 : coupleAtomAddr (.inl val) = [] <;> simp only [hv0, ↓reduceIte] <;> abel
  | inr val =>
    dsimp only [branchChildTerm, leafChildTerm, inducedKirchhoffTarget] at hbl ⊢
    rw [sub_eq_add_neg, add_assoc, ← neg_add, hbl]
    by_cases hv0 : coupleAtomAddr (.inr val) = [] <;> simp only [hv0, ↓reduceIte] <;> abel
private theorem atom_child_sign_eq {Q : TreeCouple} {a v : CoupleAtom Q}
    (ha : coupleAtomAddr a ≠ []) (hb : coupleAtomParent a ha = v) :
    coupleAtomSign a =
      coupleAtomSign v * TernaryTree.childSignFactor ((coupleAtomAddr a).getLast ha) ∧
    coupleAtomAddr a = coupleAtomAddr v ++ [(coupleAtomAddr a).getLast ha] ∧
    a.isLeft = v.isLeft := by
  cases a with
  | inl x => cases v with
    | inl y =>
      simp only [coupleAtomParent_inl_val, Sum.inl.injEq] at hb; subst hb; have hne : x.1 ≠ [] := ha
      refine ⟨?_, (List.dropLast_append_getLast hne).symm, rfl⟩
      simp only [coupleAtomSign_inl, coupleAtomAddr_inl]
      conv_lhs => rw [← List.dropLast_append_getLast hne]
      exact TernaryTree.nodeSign_append_singleton 1 _ _
    | inr y => simp only [coupleAtomParent_inl_val, reduceCtorEq] at hb
  | inr x => cases v with
    | inl y => simp only [coupleAtomParent_inr_val, reduceCtorEq] at hb
    | inr y =>
      simp only [coupleAtomParent_inr_val, Sum.inr.injEq] at hb; subst hb; have hne : x.1 ≠ [] := ha
      refine ⟨?_, (List.dropLast_append_getLast hne).symm, rfl⟩
      simp only [coupleAtomSign_inr, coupleAtomAddr_inr]
      conv_lhs => rw [← List.dropLast_append_getLast hne]
      exact TernaryTree.nodeSign_append_singleton (-1) _ _
private theorem leaf_child_sign_eq {Q : TreeCouple} {r : CoupleLeaf Q.posTree Q.negTree}
    {v : CoupleAtom Q} (hr : coupleLeafAddr r ≠ []) (hb : coupleLeafParentAtom r hr = v) :
    coupleLeafSign r =
      coupleAtomSign v * TernaryTree.childSignFactor ((coupleLeafAddr r).getLast hr) ∧
    coupleLeafAddr r = coupleAtomAddr v ++ [(coupleLeafAddr r).getLast hr] ∧
    r.isLeft = v.isLeft := by
  cases r with
  | inl x => cases v with
    | inl y =>
      simp only [coupleLeafParentAtom_inl_val, Sum.inl.injEq] at hb; subst hb
      have hne : x.1 ≠ [] := hr; refine ⟨?_, (List.dropLast_append_getLast hne).symm, rfl⟩
      simp only [coupleLeafSign_inl, coupleLeafAddr_inl, coupleAtomSign_inl]
      conv_lhs => rw [← List.dropLast_append_getLast hne]
      exact TernaryTree.nodeSign_append_singleton 1 _ _
    | inr y => simp only [coupleLeafParentAtom_inl_val, reduceCtorEq] at hb
  | inr x => cases v with
    | inl y => simp only [coupleLeafParentAtom_inr_val, reduceCtorEq] at hb
    | inr y =>
      simp only [coupleLeafParentAtom_inr_val, Sum.inr.injEq] at hb; subst hb
      have hne : x.1 ≠ [] := hr; refine ⟨?_, (List.dropLast_append_getLast hne).symm, rfl⟩
      simp only [coupleLeafSign_inr, coupleLeafAddr_inr, coupleAtomSign_inr]
      conv_lhs => rw [← List.dropLast_append_getLast hne]
      exact TernaryTree.nodeSign_append_singleton (-1) _ _
private theorem childSignFactor_of_mul_eq_one {s c : ℤˣ} (h : (1 : ℤˣ) = s * c) : c = s := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or c with rfl | rfl <;>
    simp at h ⊢
private theorem childSignFactor_of_mul_eq_neg_one {s c : ℤˣ} (h : (-1 : ℤˣ) = s * c) : c = -s := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or c with rfl | rfl <;>
    simp at h ⊢
private theorem extLeafChildTerm_eq_zero {d : ℕ} (Q : TreeCouple)
    (kPos kNeg : List (Fin 3) → EuclideanSpace ℝ (Fin d)) (v : CoupleAtom Q) (i : Fin 3)
    (h : ∀ l : CoupleLeaf Q.posTree Q.negTree, l.isLeft = v.isLeft →
      coupleLeafAddr l = coupleAtomAddr v ++ [i] → coupleLeafAddr (Q.pair l) ≠ []) :
    extLeafChildTerm Q kPos kNeg v i = 0 := by
  dsimp only [extLeafChildTerm]; split_ifs with hl hpair
  · cases v with
    | inl x => exact absurd hpair (h (.inl ⟨x.1 ++ [i], hl⟩) rfl rfl)
    | inr x => exact absurd hpair (h (.inr ⟨x.1 ++ [i], hl⟩) rfl rfl)
  · rfl
  · rfl

/-- At every degree-`4` atom `v`, the induced Kirchhoff target vanishes (`c_v = 0`). -/
theorem inducedKirchhoffTarget_eq_zero_of_degree_eq_four {d : ℕ} (Q : TreeCouple)
    (hQ : Q.IsNontrivial) (kPos kNeg : List (Fin 3) → EuclideanSpace ℝ (Fin d))
    {v : CoupleAtom Q} (hdeg : (Q.molecule hQ).graph.degree v = 4) :
    Q.inducedKirchhoffTarget kPos kNeg v = 0 := by
  classical
  let M := Q.molecule hQ
  have hdegM : M.graph.degree v = 4 := hdeg
  have hio : (inEdgeSet M.orient v).ncard = 2 ∧ (outEdgeSet M.orient v).ncard = 2 := by
    have h1 := M.inEdgeSet_ncard_le v (Set.mem_univ v)
    have h2 := M.outEdgeSet_ncard_le v (Set.mem_univ v)
    have hsum := M.ncard_inEdgeSet_add_outEdgeSet_eq_degree (Set.mem_univ v); omega
  obtain ⟨hin2, hout2⟩ := hio
  let slotIn : CoupleBond Q → Option (Fin 3) := fun b ↦ match b with
    | .inl ⟨a, ha⟩ => if a = v then none else some ((coupleAtomAddr a).getLast ha)
    | .inr ⟨l, hl⟩ => some ((coupleLeafAddr (Q.pair l)).getLast hl.2.2)
  let slotOut : CoupleBond Q → Option (Fin 3) := fun b ↦ match b with
    | .inl ⟨a, ha⟩ => if a = v then none else some ((coupleAtomAddr a).getLast ha)
    | .inr ⟨l, hl⟩ => some ((coupleLeafAddr l).getLast hl.2.1)
  have hne_parent : ∀ (a : CoupleAtom Q) (ha : coupleAtomAddr a ≠ []),
      coupleAtomParent a ha = v → a ≠ v := by
    intro a ha hb; rintro rfl
    have hlen := congrArg (fun u ↦ (coupleAtomAddr u).length) hb
    have hpos := List.length_pos_of_ne_nil ha
    cases a <;>
      simp only [coupleAtomParent_inl_val, coupleAtomParent_inr_val, coupleAtomAddr_inl,
        coupleAtomAddr_inr, List.length_dropLast] at hlen hpos <;> omega
  have hhead_info : ∀ b : CoupleBond Q, Q.bondHead b = v →
      (∃ ha : coupleAtomAddr v ≠ [], b = .inl ⟨v, ha⟩ ∧ coupleAtomSign v = -1 ∧ slotIn b = none) ∨
      (∃ i : Fin 3, slotIn b = some i ∧ TernaryTree.childSignFactor i = coupleAtomSign v ∧
        ((∃ (a : CoupleAtom Q) (ha : coupleAtomAddr a ≠ []), b = .inl ⟨a, ha⟩ ∧
            coupleAtomAddr a = coupleAtomAddr v ++ [i] ∧ a.isLeft = v.isLeft) ∨
         (∃ (l : CoupleLeaf Q.posTree Q.negTree) (hl : _), b = .inr ⟨l, hl⟩ ∧
            coupleLeafAddr (Q.pair l) = coupleAtomAddr v ++ [i] ∧
            (Q.pair l).isLeft = v.isLeft))) := by
    intro b hb; rcases b with ⟨a, ha⟩ | ⟨l, hl⟩
    · simp only [bondHead_def] at hb; split_ifs at hb with hs
      · obtain ⟨hsign, haddr, hside⟩ := atom_child_sign_eq ha hb
        exact .inr ⟨_, by simp [slotIn, hne_parent a ha hb],
          childSignFactor_of_mul_eq_one (hs.symm.trans hsign), .inl ⟨a, ha, rfl, haddr, hside⟩⟩
      · rcases hb with rfl; exact .inl ⟨ha, rfl,
          (Int.units_eq_one_or (coupleAtomSign a)).resolve_left hs, by simp [slotIn]⟩
    · simp only [bondHead_def] at hb
      have hps : coupleLeafSign (Q.pair l) = 1 := by rw [Q.sign_pair, hl.1]; rfl
      obtain ⟨hsign, haddr, hside⟩ := leaf_child_sign_eq hl.2.2 hb
      exact .inr ⟨_, by simp [slotIn],
        childSignFactor_of_mul_eq_one (hps.symm.trans hsign), .inr ⟨l, hl, rfl, haddr, hside⟩⟩
  have htail_info : ∀ b : CoupleBond Q, Q.bondTail b = v →
      (∃ ha : coupleAtomAddr v ≠ [], b = .inl ⟨v, ha⟩ ∧ coupleAtomSign v = 1 ∧ slotOut b = none) ∨
      (∃ i : Fin 3, slotOut b = some i ∧ TernaryTree.childSignFactor i = -coupleAtomSign v ∧
        ((∃ (a : CoupleAtom Q) (ha : coupleAtomAddr a ≠ []), b = .inl ⟨a, ha⟩ ∧
            coupleAtomAddr a = coupleAtomAddr v ++ [i] ∧ a.isLeft = v.isLeft) ∨
         (∃ (l : CoupleLeaf Q.posTree Q.negTree) (hl : _), b = .inr ⟨l, hl⟩ ∧
            coupleLeafAddr l = coupleAtomAddr v ++ [i] ∧ l.isLeft = v.isLeft))) := by
    intro b hb; rcases b with ⟨a, ha⟩ | ⟨l, hl⟩
    · simp only [bondTail_def] at hb; split_ifs at hb with hs
      · rcases hb with rfl; exact .inl ⟨ha, rfl, hs, by simp [slotOut]⟩
      · have haneg : coupleAtomSign a = -1 :=
          (Int.units_eq_one_or (coupleAtomSign a)).resolve_left hs
        obtain ⟨hsign, haddr, hside⟩ := atom_child_sign_eq ha hb
        exact .inr ⟨_, by simp [slotOut, hne_parent a ha hb],
          childSignFactor_of_mul_eq_neg_one (haneg.symm.trans hsign),
          .inl ⟨a, ha, rfl, haddr, hside⟩⟩
    · simp only [bondTail_def] at hb
      obtain ⟨hsign, haddr, hside⟩ := leaf_child_sign_eq hl.2.1 hb
      exact .inr ⟨_, by simp [slotOut],
        childSignFactor_of_mul_eq_neg_one (hl.1.symm.trans hsign), .inr ⟨l, hl, rfl, haddr, hside⟩⟩
  have hdisj_node : ∀ (a : CoupleAtom Q) (l : CoupleLeaf Q.posTree Q.negTree),
      a.isLeft = l.isLeft → coupleAtomAddr a ≠ coupleLeafAddr l := by
    rintro (x | x) (y | y) hside haddr <;> simp at hside
    · exact Finset.disjoint_left.mp Q.posTree.disjoint_branchNodes_leafNodes x.2
        ((show x.1 = y.1 from haddr) ▸ y.2)
    · exact Finset.disjoint_left.mp Q.negTree.disjoint_branchNodes_leafNodes x.2
        ((show x.1 = y.1 from haddr) ▸ y.2)
  have heq_atom : ∀ {a₁ a₂ : CoupleAtom Q},
      a₁.isLeft = a₂.isLeft → coupleAtomAddr a₁ = coupleAtomAddr a₂ → a₁ = a₂ :=
    fun {a₁ a₂} hs ha ↦ by
      cases a₁ <;> cases a₂ <;> simp at hs <;> exact congrArg _ (Subtype.ext ha)
  have heq_leaf : ∀ {l₁ l₂ : CoupleLeaf Q.posTree Q.negTree},
      l₁.isLeft = l₂.isLeft → coupleLeafAddr l₁ = coupleLeafAddr l₂ → l₁ = l₂ :=
    fun {l₁ l₂} hs ha ↦ by
      cases l₁ <;> cases l₂ <;> simp at hs <;> exact congrArg _ (Subtype.ext ha)
  have hinj_in : Set.InjOn (fun e : E(M.graph) ↦ slotIn e.1) (inEdgeSet M.orient v) := by
    rintro ⟨b₁, _⟩ hb₁ ⟨b₂, _⟩ hb₂ heq
    rw [mem_inEdgeSet_iff] at hb₁ hb₂; dsimp only at heq
    rcases hhead_info b₁ hb₁ with ⟨_, rfl, _, hs₁⟩ | ⟨i₁, hs₁, _, c₁⟩ <;>
    rcases hhead_info b₂ hb₂ with ⟨_, rfl, _, hs₂⟩ | ⟨i₂, hs₂, _, c₂⟩ <;>
    (try rw [hs₁, hs₂] at heq) <;> first | rfl | cases heq
    congr 1
    rcases c₁ with ⟨a₁, ha₁, rfl, ha₁a, ha₁s⟩ | ⟨l₁, hl₁, rfl, hl₁a, hl₁s⟩ <;>
    rcases c₂ with ⟨a₂, ha₂, rfl, ha₂a, ha₂s⟩ | ⟨l₂, hl₂, rfl, hl₂a, hl₂s⟩
    · obtain rfl := heq_atom (ha₁s.trans ha₂s.symm) (ha₁a.trans ha₂a.symm); rfl
    · exact absurd (ha₁a.trans hl₂a.symm) (hdisj_node a₁ (Q.pair l₂) (ha₁s.trans hl₂s.symm))
    · exact absurd (ha₂a.trans hl₁a.symm) (hdisj_node a₂ (Q.pair l₁) (ha₂s.trans hl₁s.symm))
    · obtain rfl := Q.pair_involutive.injective
        (heq_leaf (hl₁s.trans hl₂s.symm) (hl₁a.trans hl₂a.symm)); rfl
  have hinj_out : Set.InjOn (fun e : E(M.graph) ↦ slotOut e.1) (outEdgeSet M.orient v) := by
    rintro ⟨b₁, _⟩ hb₁ ⟨b₂, _⟩ hb₂ heq
    rw [mem_outEdgeSet_iff] at hb₁ hb₂; dsimp only at heq
    rcases htail_info b₁ hb₁ with ⟨_, rfl, _, hs₁⟩ | ⟨i₁, hs₁, _, c₁⟩ <;>
    rcases htail_info b₂ hb₂ with ⟨_, rfl, _, hs₂⟩ | ⟨i₂, hs₂, _, c₂⟩ <;>
    (try rw [hs₁, hs₂] at heq) <;> first | rfl | cases heq
    congr 1
    rcases c₁ with ⟨a₁, ha₁, rfl, ha₁a, ha₁s⟩ | ⟨l₁, hl₁, rfl, hl₁a, hl₁s⟩ <;>
    rcases c₂ with ⟨a₂, ha₂, rfl, ha₂a, ha₂s⟩ | ⟨l₂, hl₂, rfl, hl₂a, hl₂s⟩
    · obtain rfl := heq_atom (ha₁s.trans ha₂s.symm) (ha₁a.trans ha₂a.symm); rfl
    · exact absurd (ha₁a.trans hl₂a.symm) (hdisj_node a₁ l₂ (ha₁s.trans hl₂s.symm))
    · exact absurd (ha₂a.trans hl₁a.symm) (hdisj_node a₂ l₁ (ha₂s.trans hl₁s.symm))
    · obtain rfl := heq_leaf (hl₁s.trans hl₂s.symm) (hl₁a.trans hl₂a.symm); rfl
  let Sin : Set (Option (Fin 3)) := {s | match s with
    | none => coupleAtomSign v = -1 | some i => TernaryTree.childSignFactor i = coupleAtomSign v}
  let Sout : Set (Option (Fin 3)) := {s | match s with
    | none => -coupleAtomSign v = -1 | some i => TernaryTree.childSignFactor i = -coupleAtomSign v}
  have hset_char : ∀ (σ : ℤˣ) (S : Set (Option (Fin 3))),
      S = {s | match s with | none => σ = -1 | some i => TernaryTree.childSignFactor i = σ} →
      S.ncard = 2 := by
    intro σ S hS; subst hS; rcases Int.units_eq_one_or σ with rfl | rfl
    · have h1 : ({s : Option (Fin 3) | match s with
          | none => (1 : ℤˣ) = -1 | some i => TernaryTree.childSignFactor i = 1} : Set _) =
          {some 0, some 2} := by ext s; rcases s with _ | i <;> [simp; (fin_cases i <;> simp)]
      rw [h1, Set.ncard_pair (by decide)]
    · have h2 : ({s : Option (Fin 3) | match s with
          | none => (-1 : ℤˣ) = -1 | some i => TernaryTree.childSignFactor i = -1} : Set _) =
          {none, some 1} := by ext s; rcases s with _ | i <;> [simp; (fin_cases i <;> simp)]
      rw [h2, Set.ncard_pair (by decide)]
  have hSin_eq : (fun e : E(M.graph) ↦ slotIn e.1) '' inEdgeSet M.orient v = Sin := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · rintro s ⟨⟨b, _⟩, hb, rfl⟩; rw [mem_inEdgeSet_iff] at hb
      rcases hhead_info b hb with ⟨_, rfl, hneg, hs⟩ | ⟨_, hs, hcs, _⟩ <;>
        [simp [Sin, hs, hneg]; simp [Sin, hs, hcs]]
    · rw [hinj_in.ncard_image, hin2, hset_char (coupleAtomSign v) Sin rfl]
  have hSout_eq : (fun e : E(M.graph) ↦ slotOut e.1) '' outEdgeSet M.orient v = Sout := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · rintro s ⟨⟨b, _⟩, hb, rfl⟩; rw [mem_outEdgeSet_iff] at hb
      rcases htail_info b hb with ⟨_, rfl, hpos, hs⟩ | ⟨_, hs, hcs, _⟩ <;>
        [simp [Sout, hs, hpos]; simp [Sout, hs, hcs]]
    · rw [hinj_out.ncard_image, hout2, hset_char (-coupleAtomSign v) Sout rfl]
  have hall_slots : ∀ s : Option (Fin 3), (s = none → coupleAtomAddr v ≠ []) ∧
      (∀ i : Fin 3, s = some i →
        (∃ a : CoupleAtom Q, coupleAtomAddr a = coupleAtomAddr v ++ [i] ∧ a.isLeft = v.isLeft) ∨
        (∃ l : CoupleLeaf Q.posTree Q.negTree, coupleLeafAddr l = coupleAtomAddr v ++ [i] ∧
          l.isLeft = v.isLeft ∧ coupleLeafAddr (Q.pair l) ≠ [])) := by
    intro s
    have hmem : s ∈ Sin ∨ s ∈ Sout := by
      rcases Int.units_eq_one_or (coupleAtomSign v) with h | h <;> rcases s with _ | i <;>
        [simp [Sin, Sout, h]; (fin_cases i <;> simp [Sin, Sout, h]);
         simp [Sin, Sout, h]; (fin_cases i <;> simp [Sin, Sout, h])]
    rcases hmem with h | h
    · rw [← hSin_eq] at h; rcases h with ⟨⟨b, _⟩, hb, hsb⟩; dsimp only at hsb; subst hsb
      rw [mem_inEdgeSet_iff] at hb; rcases hhead_info b hb with ⟨ha, _, _, hs⟩ | ⟨j, hs, _, c⟩
      · exact ⟨fun _ ↦ ha, fun _ hsi ↦ (by rw [hs] at hsi; cases hsi)⟩
      · refine ⟨fun hsn ↦ (by rw [hs] at hsn; cases hsn), fun i hsi ↦ ?_⟩
        rw [hs] at hsi; obtain rfl := Option.some.inj hsi
        rcases c with ⟨a, _, _, haa, has⟩ | ⟨l', hl', _, hla, hls⟩
        · exact .inl ⟨a, haa, has⟩
        · exact .inr ⟨Q.pair l', hla, hls, by rw [Q.pair_pair]; exact hl'.2.1⟩
    · rw [← hSout_eq] at h; rcases h with ⟨⟨b, _⟩, hb, hsb⟩; dsimp only at hsb; subst hsb
      rw [mem_outEdgeSet_iff] at hb; rcases htail_info b hb with ⟨ha, _, _, hs⟩ | ⟨j, hs, _, c⟩
      · exact ⟨fun _ ↦ ha, fun _ hsi ↦ (by rw [hs] at hsi; cases hsi)⟩
      · refine ⟨fun hsn ↦ (by rw [hs] at hsn; cases hsn), fun i hsi ↦ ?_⟩
        rw [hs] at hsi; obtain rfl := Option.some.inj hsi
        rcases c with ⟨a, _, _, haa, has⟩ | ⟨l', hl', _, hla, hls⟩
        · exact .inl ⟨a, haa, has⟩
        · exact .inr ⟨l', hla, hls, hl'.2.2⟩
  have hv_ne_nil : coupleAtomAddr v ≠ [] := (hall_slots none).1 rfl
  have hexternal_zero : externalLeafMom Q kPos kNeg v = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦
      extLeafChildTerm_eq_zero Q kPos kNeg v i fun l₀ hl₀_side hl₀_addr hpair_nil ↦ ?_
    rcases (hall_slots (some i)).2 i rfl with ⟨a, haa, has⟩ | ⟨l', hla, hls, hpne⟩
    · exact absurd (haa.trans hl₀_addr.symm) (hdisj_node a l₀ (has.trans hl₀_side.symm))
    · obtain rfl := heq_leaf (hls.trans hl₀_side.symm) (hla.trans hl₀_addr.symm)
      exact absurd hpair_nil hpne
  dsimp only [inducedKirchhoffTarget]
  rw [hexternal_zero, ite_eq_right_iff.mpr (fun h ↦ absurd h hv_ne_nil), sub_self]

/-- Dispersion modulus consistency at every atom (`Remark`). -/
theorem inducedBondDecoration_dispersion {d : ℕ} (Q : TreeCouple) (hQ : Q.IsNontrivial)
    (β : Fin d → ℝ) (kPos kNeg : List (Fin 3) → EuclideanSpace ℝ (Fin d)) (v : CoupleAtom Q) :
    ∑ᶠ e : E((Q.molecule hQ).graph),
      ((@Molecule.signedIncidence _ _ (Q.molecule hQ) (Classical.decEq (CoupleAtom Q)) v e : ℝ) *
        WaveKinetic.twistedNormSq β (Q.inducedBondDecoration hQ kPos kNeg e)) =
      Q.inducedDispersionTarget β kPos kNeg v := rfl

/-- A couple decoration `(kPos, kNeg)` induces an admissible bond decoration in
`(Q.molecule hQ).admissibleDecorations B` (`Remark`). -/
theorem inducedBondDecoration_mem_admissibleDecorations {d : ℕ} (Q : TreeCouple)
    (hQ : Q.IsNontrivial) {kPos kNeg : List (Fin 3) → EuclideanSpace ℝ (Fin d)}
    (B : AdmissibleBounds (Q.molecule hQ) d) (hDec : Q.IsDecoration B.scaleL kPos kNeg)
    (hdelta : 0 < B.delta)
    (hcenter : ∀ e, ‖Q.inducedBondDecoration hQ kPos kNeg e - B.center e‖ ≤ 1)
    (hkirch : ∀ v ∈ V((Q.molecule hQ).graph), (Q.molecule hQ).graph.degree v ≠ 0 →
      Q.inducedKirchhoffTarget kPos kNeg v = B.kirchhoffTarget v)
    (hdisp : ∀ v ∈ V((Q.molecule hQ).graph), (Q.molecule hQ).graph.degree v ≠ 0 →
      Q.inducedDispersionTarget B.beta kPos kNeg v = B.dispersionTarget v)
    (hdegen : ∀ v ∈ B.degenSet, v ∈ V((Q.molecule hQ).graph) →
      (Q.molecule hQ).graph.degree v ≠ 0 →
      (∀ e₁ e₂ : E((Q.molecule hQ).graph), (Q.molecule hQ).graph.Inc e₁.1 v →
        (Q.molecule hQ).graph.Inc e₂.1 v →
        Q.inducedBondDecoration hQ kPos kNeg e₁ = Q.inducedBondDecoration hQ kPos kNeg e₂) ∧
      ((Q.molecule hQ).graph.degree v < 4 → ∀ e : E((Q.molecule hQ).graph),
        (Q.molecule hQ).graph.Inc e.1 v → Q.inducedBondDecoration hQ kPos kNeg e = B.fixedVal v))
    (hnondegen : ∀ v ∉ B.degenSet, v ∈ V((Q.molecule hQ).graph) →
      (Q.molecule hQ).graph.degree v ≠ 0 →
      ∀ e₁ e₂ : E((Q.molecule hQ).graph),
        (((Q.molecule hQ).orient.tail e₁ : CoupleAtom Q) = v ∧
          ((Q.molecule hQ).orient.head e₂ : CoupleAtom Q) = v) ∨
        (((Q.molecule hQ).orient.head e₁ : CoupleAtom Q) = v ∧
          ((Q.molecule hQ).orient.tail e₂ : CoupleAtom Q) = v) →
        Q.inducedBondDecoration hQ kPos kNeg e₁ ≠ Q.inducedBondDecoration hQ kPos kNeg e₂) :
    Q.inducedBondDecoration hQ kPos kNeg ∈ (Q.molecule hQ).admissibleDecorations B := by
  classical
  rw [Molecule.mem_admissibleDecorations_iff]
  refine ⟨fun e ↦ ⟨Q.inducedBondDecoration_mem_torusDualLattice hQ hDec e, hcenter e⟩,
    fun v hv hdeg ↦ ⟨?_, ?_⟩, hdegen, hnondegen⟩
  · convert (Q.inducedBondDecoration_kirchhoff hQ hDec v).trans (hkirch v hv hdeg)
  · have h0 := (Q.inducedBondDecoration_dispersion hQ B.beta kPos kNeg v).trans (hdisp v hv hdeg)
    have hdec_eq : Classical.decEq (CoupleAtom Q) = instDecidableEqSum := Subsingleton.elim _ _
    rw [hdec_eq] at h0; rw [h0, sub_self, abs_zero]
    exact div_nonneg zero_le_one (mul_nonneg hdelta.le (sq_nonneg B.scaleL))

end TreeCouple

/-! ### 5. Concrete 6-Atom Couple and Associated Base Molecule -/

/-- The 6-atom tree couple constructed from two copies of `exampleFig3Tree`. -/
def exampleSixAtomCouple : TreeCouple := exampleFig3Couple
/-- Membership of the three branching nodes `[]`, `[0]`, and `[1]` in `exampleFig3Tree`. -/
theorem mem_exampleFig3Tree_branchNodes : ([] : List (Fin 3)) ∈ exampleFig3Tree.branchNodes ∧
    [0] ∈ exampleFig3Tree.branchNodes ∧ [1] ∈ exampleFig3Tree.branchNodes := by
  simp [exampleFig3Tree]
/-- Nontriviality witness for `exampleSixAtomCouple` (its positive root `[]` is an atom). -/
theorem exampleSixAtomCouple_isNontrivial : exampleSixAtomCouple.IsNontrivial :=
  ⟨.inl ⟨[], mem_exampleFig3Tree_branchNodes.1⟩⟩
/-- The 6-atom, 11-bond base molecule associated with `exampleSixAtomCouple`. -/
def exampleSixAtomMolecule :
    Molecule (CoupleAtom exampleSixAtomCouple) (CoupleBond exampleSixAtomCouple) :=
  exampleSixAtomCouple.molecule exampleSixAtomCouple_isNontrivial
/-- `exampleSixAtomMolecule` is a base molecule (`|V| = 6`, `|E| = 11 = 2 * 6 - 1`). -/
theorem exampleSixAtomMolecule_isBase : exampleSixAtomMolecule.IsBase :=
  exampleSixAtomCouple.isBase_molecule exampleSixAtomCouple_isNontrivial
/-- `exampleSixAtomMolecule` has `6` atoms and `11` bonds, with two root atoms of degree `3` and
four non-root atoms of degree `4`. -/
theorem exampleSixAtomMolecule_card_and_degrees :
    V(exampleSixAtomMolecule.graph).ncard = 6 ∧ E(exampleSixAtomMolecule.graph).ncard = 11 ∧
    exampleSixAtomMolecule.graph.degree (.inl ⟨[], mem_exampleFig3Tree_branchNodes.1⟩) = 3 ∧
    exampleSixAtomMolecule.graph.degree (.inr ⟨[], mem_exampleFig3Tree_branchNodes.1⟩) = 3 ∧
    exampleSixAtomMolecule.graph.degree (.inl ⟨[0], mem_exampleFig3Tree_branchNodes.2.1⟩) = 4 ∧
    exampleSixAtomMolecule.graph.degree (.inl ⟨[1], mem_exampleFig3Tree_branchNodes.2.2⟩) = 4 ∧
    exampleSixAtomMolecule.graph.degree (.inr ⟨[0], mem_exampleFig3Tree_branchNodes.2.1⟩) = 4 ∧
    exampleSixAtomMolecule.graph.degree (.inr ⟨[1], mem_exampleFig3Tree_branchNodes.2.2⟩) = 4 := by
  have hV : V(exampleSixAtomMolecule.graph).ncard = 6 := by
    change V(exampleSixAtomCouple.moleculeGraph).ncard = 6
    rw [TreeCouple.vertexSet_moleculeGraph, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
    change exampleFig3Tree.branchNodes.card + exampleFig3Tree.branchNodes.card = 6; decide
  have hE : E(exampleSixAtomMolecule.graph).ncard = 11 := by
    have := exampleSixAtomMolecule_isBase.2; omega
  have hdeg : ∀ v : CoupleAtom exampleSixAtomCouple, exampleSixAtomMolecule.graph.degree v =
      (Finset.univ.filter fun b ↦ exampleSixAtomCouple.bondHead b = v).card +
      (Finset.univ.filter fun b ↦ exampleSixAtomCouple.bondTail b = v).card := fun v ↦ by
    rw [← exampleSixAtomMolecule.ncard_inEdgeSet_add_outEdgeSet_eq_degree (Set.mem_univ v),
      ← Set.ncard_coe_finset, ← Set.ncard_coe_finset]; congr 1 <;>
    (refine Set.ncard_congr (fun e _ ↦ e.1) (fun _ he ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun b hb ↦ ⟨⟨b, trivial⟩, ?_, rfl⟩) <;>
      (simp only [mem_inEdgeSet_iff, mem_outEdgeSet_iff, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and] at *; assumption))
  refine ⟨hV, hE, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [hdeg]; simp only [exampleSixAtomCouple, exampleFig3Couple]; decide)

end arxiv_2603_23298
end Papers
