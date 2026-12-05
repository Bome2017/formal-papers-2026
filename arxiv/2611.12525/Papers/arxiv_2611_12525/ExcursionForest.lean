module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vanessa Dan and Alexis Metz-Donnadieu,
   "Probabilistic counting of labelled trees with prescribed vertical edge profile",
   arXiv:2611.12525 (v1), https://arxiv.org/abs/2611.12525v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2611_12525.TreeCounting
public import Papers.arxiv_2611_12525.TreeMeasure

import Mathlib.Data.List.OfFn

/-!
# Label-Negation Symmetry and Level-`m` Excursion Forest Decomposition

This module provides:
1. Label-negation symmetry (`negateTree`, `flipEta`) exchanging `YPlus` with `YMinus`,
   `posExcLaw` with `negExcLaw`, and `nuPlusPMF` with `nuMinusPMF`.
2. Truncation weight `truncWeight`, grafting/splitting at label `l₀` (`graftAtLabel`,
   `splitAtLabel`), and weight factorization under `treeWeight`.
3. The level-`m` excursion forest fiber cardinality and probability factorization identities.
-/

public section

namespace Papers.arxiv_2611_12525

open Finset
open scoped ENNReal

/-! ### 1. Label-negation symmetry -/

/-- Negate every step in `{-1, 0, 1}`. -/
def negateStep (s : Step) : Step :=
  ⟨-s.1, by rcases s.2 with h | h | h <;> simp [h]⟩

@[simp]
theorem negateStep_val (s : Step) : (negateStep s : ℤ) = -s.1 := by
  rw [negateStep]

@[simp]
theorem negateStep_negateStep (s : Step) : negateStep (negateStep s) = s := by
  ext; simp

@[simp]
theorem negateStep_negOne : negateStep stepNegOne = stepPosOne := by ext; simp

@[simp]
theorem negateStep_zero : negateStep stepZero = stepZero := by ext; simp

@[simp]
theorem negateStep_posOne : negateStep stepPosOne = stepNegOne := by ext; simp

/-- Negating a `Step` is an equivalence `Step ≃ Step`. -/
def negateStepEquiv : Step ≃ Step where
  toFun := negateStep
  invFun := negateStep
  left_inv := negateStep_negateStep
  right_inv := negateStep_negateStep

@[simp]
theorem negateStepEquiv_apply (s : Step) : negateStepEquiv s = negateStep s := by
  rw [negateStepEquiv]; rfl

/-- Flip increment laws `η k` by negating every coordinate step. -/
noncomputable def flipEta (η : ∀ k : ℕ, PMF (Fin k → Step)) :
    ∀ k : ℕ, PMF (Fin k → Step) :=
  fun k ↦ (η k).map (fun w i ↦ negateStep (w i))

theorem flipEta_apply (η : ∀ k : ℕ, PMF (Fin k → Step)) (k : ℕ) (w : Fin k → Step) :
    flipEta η k w = η k (fun i ↦ negateStep (w i)) := by
  rw [flipEta, PMF.map_apply]
  refine (tsum_eq_single (fun i ↦ negateStep (w i)) fun v hv ↦ ?_).trans ?_
  · have hne : w ≠ (fun i ↦ negateStep (v i)) := fun heq ↦ by
      apply hv; ext i; have := congrFun heq i; simp [this]
    split_ifs with hp
    · exact absurd hp hne
    · rfl
  · have heq : w = (fun i ↦ negateStep (negateStep (w i))) := by ext i; simp
    split_ifs with hp
    · rfl
    · exact absurd heq hp

@[simp]
theorem flipEta_flipEta (η : ∀ k : ℕ, PMF (Fin k → Step)) :
    flipEta (flipEta η) = η := by
  funext k; ext w; simp [flipEta_apply]

mutual
  /-- Negate all vertex labels of `t : OrderedTree ℤ`. -/
  def negateTree : OrderedTree ℤ → OrderedTree ℤ
    | .node l cs => .node (-l) (negateTreeList cs)

  /-- Negate all vertex labels across a list of ordered trees. -/
  def negateTreeList : List (OrderedTree ℤ) → List (OrderedTree ℤ)
    | [] => []
    | c :: cs => negateTree c :: negateTreeList cs
end

private theorem negateTreeList_eq_map (cs : List (OrderedTree ℤ)) :
    negateTreeList cs = cs.map negateTree := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [negateTreeList, ih]

@[simp, grind =]
theorem negateTree_node (l : ℤ) (cs : List (OrderedTree ℤ)) :
    negateTree (.node l cs) = .node (-l) (cs.map negateTree) := by
  rw [negateTree, negateTreeList_eq_map]

@[simp]
theorem negateTree_label (t : OrderedTree ℤ) : (negateTree t).label = -t.label := by
  cases t; simp

@[simp]
theorem negateTree_negateTree (t : OrderedTree ℤ) : negateTree (negateTree t) = t := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    simp only [negateTree_node, neg_neg, List.map_map]
    congr 1; exact (List.map_congr_left ih).trans (List.map_id cs)

@[simp]
theorem isWellIncrement_negateTree_iff (t : OrderedTree ℤ) :
    IsWellIncrement (negateTree t) ↔ IsWellIncrement t := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    simp only [negateTree_node, isWellIncrement_node_iff, List.mem_map]
    constructor
    · intro h c hc
      obtain ⟨hinc, hcw⟩ := h (negateTree c) ⟨c, hc, rfl⟩
      rw [negateTree_label] at hinc
      exact ⟨by omega, (ih c hc).mp hcw⟩
    · rintro h _ ⟨c, hc, rfl⟩
      obtain ⟨hinc, hcw⟩ := h c hc
      rw [negateTree_label]
      exact ⟨by omega, (ih c hc).mpr hcw⟩

theorem isWellLabelled_negateTree_iff (x : ℤ) (t : OrderedTree ℤ) :
    IsWellLabelled (-x) (negateTree t) ↔ IsWellLabelled x t := by
  simp [isWellLabelled_iff]

/-- Negating labels gives an equivalence `WellLabelledTree x ≃ WellLabelledTree (-x)`. -/
def negateWellLabelled (x : ℤ) : WellLabelledTree x ≃ WellLabelledTree (-x) where
  toFun t := ⟨negateTree t.1, (isWellLabelled_negateTree_iff x t.1).mpr t.2⟩
  invFun t := ⟨negateTree t.1, by
    have h := (isWellLabelled_negateTree_iff (-x) t.1).mpr t.2; simpa using h⟩
  left_inv t := Subtype.ext (negateTree_negateTree t.1)
  right_inv t := Subtype.ext (negateTree_negateTree t.1)

@[simp]
theorem negateWellLabelled_val (x : ℤ) (t : WellLabelledTree x) :
    (negateWellLabelled x t).1 = negateTree t.1 := by
  rw [negateWellLabelled]; rfl

@[simp]
theorem edgeCount_negateTree (i j : ℤ) (t : OrderedTree ℤ) :
    edgeCount (-i) (-j) (negateTree t) = edgeCount i j t := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    simp only [negateTree_node, edgeCount_node, List.countP_map, List.map_map]
    congr 1
    · congr 1; funext c; simp [Function.comp_apply, negateTree_label]
    · congr 1; exact List.map_congr_left ih

@[simp]
theorem YPlus_negateTree (t : OrderedTree ℤ) (k : ℕ) :
    YPlus (negateTree t) k = YMinus t k := by
  rw [YPlus_def, YMinus_def,
    show (k : ℤ) - 1 = -(-(k : ℤ) + 1) by ring,
    show (k : ℤ) = -(-(k : ℤ)) by ring,
    edgeCount_negateTree]
  rw [show -(-(k : ℤ)) = (k : ℤ) by ring,
    show -(-(k : ℤ) + 1) = (k : ℤ) - 1 by ring]
  rw [← edgeCount_negateTree (-(k : ℤ) + 1) (-(k : ℤ) + 1) t,
    ← edgeCount_negateTree (-(k : ℤ)) (-(k : ℤ) + 1) t]
  congr 2 <;> ring_nf

@[simp]
theorem YMinus_negateTree (t : OrderedTree ℤ) (k : ℕ) :
    YMinus (negateTree t) k = YPlus t k := by
  have h := YPlus_negateTree (negateTree t) k
  rw [negateTree_negateTree] at h; exact h.symm

@[simp]
theorem vertexLabelCount_negateTree (k : ℤ) (t : OrderedTree ℤ) :
    vertexLabelCount (-k) (negateTree t) = vertexLabelCount k t := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    simp only [negateTree_node, vertexLabelCount_node, List.map_map]
    have h1 : (if -l = -k then 1 else 0) = (if l = k then 1 else 0) := by split_ifs <;> omega
    rw [h1]; congr 2; exact List.map_congr_left ih

theorem zeroLabelCount_negateTree (t : OrderedTree ℤ) :
    zeroLabelCount (negateTree t) = zeroLabelCount t := by
  simpa [zeroLabelCount_def] using vertexLabelCount_negateTree 0 t

@[simp]
theorem truncateTree_negateTree (l : ℤ) (t : OrderedTree ℤ) :
    truncateTree (-l) (negateTree t) = negateTree (truncateTree l t) := by
  induction t using OrderedTree.ind with
  | node x cs ih =>
    rw [negateTree_node, truncateTree_node, truncateTree_node]
    split_ifs with h1 h2
    · simp [negateTree_node]
    · omega
    · omega
    · simp only [negateTree_node, List.map_map]
      congr 1; exact List.map_congr_left ih

@[simp]
theorem shiftTree_negateTree (d : ℤ) (t : OrderedTree ℤ) :
    shiftTree (-d) (negateTree t) = negateTree (shiftTree d t) := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    simp only [negateTree_node, shiftTree_node, List.map_map]
    refine congrArg₂ OrderedTree.node (by omega) (List.map_congr_left ih)

@[simp]
theorem allLabels_negateTree {P : ℤ → Prop} (t : OrderedTree ℤ) :
    AllLabels P (negateTree t) ↔ AllLabels (fun x ↦ P (-x)) t := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    simp only [negateTree_node, allLabels_node_iff, List.mem_map]
    constructor
    · rintro ⟨hl, hcs⟩; exact ⟨hl, fun c hc ↦ (ih c hc).mp (hcs _ ⟨c, hc, rfl⟩)⟩
    · rintro ⟨hl, hcs⟩; refine ⟨hl, ?_⟩
      rintro _ ⟨c, hc, rfl⟩; exact (ih c hc).mpr (hcs c hc)

@[simp]
theorem leavesAtLabel_negateTree (l₀ : ℤ) (t : OrderedTree ℤ) :
    LeavesAtLabel (-l₀) (negateTree t) ↔ LeavesAtLabel l₀ t := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    simp only [negateTree_node, leavesAtLabel_node_iff, List.mem_map, List.map_eq_nil_iff]
    constructor
    · rintro ⟨hl, hcs⟩
      exact ⟨fun h ↦ hl (by omega), fun c hc ↦ (ih c hc).mp (hcs _ ⟨c, hc, rfl⟩)⟩
    · rintro ⟨hl, hcs⟩
      refine ⟨fun h ↦ hl (by omega), ?_⟩
      rintro _ ⟨c, hc, rfl⟩; exact (ih c hc).mpr (hcs c hc)

@[simp]
theorem isPosExcursion_negateTree_iff (t : OrderedTree ℤ) :
    IsPosExcursion (negateTree t) ↔ IsNegExcursion t := by
  rw [isPosExcursion_def, isNegExcursion_def,
    show (1 : ℤ) = -(-1) by norm_num, isWellLabelled_negateTree_iff,
    allLabels_negateTree, show (0 : ℤ) = -0 by norm_num, leavesAtLabel_negateTree]
  simp

@[simp]
theorem isNegExcursion_negateTree_iff (t : OrderedTree ℤ) :
    IsNegExcursion (negateTree t) ↔ IsPosExcursion t := by
  have h := isPosExcursion_negateTree_iff (negateTree t)
  rw [negateTree_negateTree] at h; exact h.symm

@[simp]
theorem treeWeight_flipEta_negateTree (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (t : OrderedTree ℤ) :
    treeWeight ξ (flipEta η) (negateTree t) = treeWeight ξ η t := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    by_cases hinc : IsWellIncrement (.node l cs)
    · have hinc' : IsWellIncrement (negateTree (.node l cs)) :=
        (isWellIncrement_negateTree_iff _).mpr hinc
      rw [isWellIncrement_node_iff] at hinc
      have h1 : ∀ i : Fin cs.length,
          (cs[i]).label - l = -1 ∨ (cs[i]).label - l = 0 ∨ (cs[i]).label - l = 1 :=
        fun i ↦ (hinc cs[i] (List.getElem_mem _)).1
      rw [negateTree_node]
      rw [negateTree_node, isWellIncrement_node_iff] at hinc'
      have h2 : ∀ i : Fin (cs.map negateTree).length,
          ((cs.map negateTree)[i]).label - (-l) = -1 ∨
            ((cs.map negateTree)[i]).label - (-l) = 0 ∨
            ((cs.map negateTree)[i]).label - (-l) = 1 :=
        fun i ↦ (hinc' (cs.map negateTree)[i] (List.getElem_mem _)).1
      rw [treeWeight_node ξ (flipEta η) (-l) (cs.map negateTree) h2,
        treeWeight_node ξ η l cs h1]
      have hlen : (cs.map negateTree).length = cs.length := List.length_map _
      have hη :
          flipEta η (cs.map negateTree).length
            (fun i : Fin (cs.map negateTree).length ↦
              ⟨((cs.map negateTree)[i]).label - (-l), h2 i⟩) =
          η cs.length (fun i ↦ ⟨(cs[i]).label - l, h1 i⟩) := by
        have hfn : ∀ (n m : ℕ) (h : n = m) (f : Fin n → Step) (g : Fin m → Step),
            (∀ i : Fin n, f i = g ⟨i.1, h ▸ i.2⟩) →
            flipEta η n f = η m (fun j ↦ negateStep (g j)) :=
          fun n m h f g hf ↦ by
            subst h; rw [flipEta_apply]; congr 1; funext j; exact congrArg negateStep (hf j)
        rw [hfn _ cs.length hlen _ (fun j ↦ negateStep ⟨(cs[j]).label - l, h1 j⟩) fun i ↦ by
          ext; simp [negateTree_label]; omega]
        congr 1; funext j; exact negateStep_negateStep _
      have hprod :
          (∏ i : Fin (cs.map negateTree).length,
              treeWeight ξ (flipEta η) (cs.map negateTree)[i]) =
            ∏ i : Fin cs.length, treeWeight ξ η cs[i] := by
        refine Fintype.prod_equiv (Fin.castOrderIso hlen).toEquiv _ _ fun i ↦ ?_
        simp only [RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply]
        change treeWeight ξ (flipEta η) (cs.map negateTree)[i.1] = treeWeight ξ η cs[i.1]
        rw [List.getElem_map]; exact ih cs[i.1] (List.getElem_mem _)
      rw [hη, hprod, hlen]
    · have hinc' : ¬IsWellIncrement (negateTree (.node l cs)) := by
        rw [isWellIncrement_negateTree_iff]; exact hinc
      rw [treeWeight_eq_zero_of_not_isWellIncrement ξ (flipEta η) hinc',
        treeWeight_eq_zero_of_not_isWellIncrement ξ η hinc]

theorem bgwLaw_flipEta (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1) (x : ℤ) :
    bgwLaw ξ (flipEta η) hξ₁ hξm (-x) =
      (bgwLaw ξ η hξ₁ hξm x).map (negateWellLabelled x) := by
  ext t
  rw [bgwLaw_apply, PMF.map_apply]
  refine Eq.trans ?_ (tsum_eq_single ((negateWellLabelled x).symm t) fun u hu ↦ ?_).symm
  · have hinv : negateWellLabelled x ((negateWellLabelled x).symm t) = t :=
      (negateWellLabelled x).right_inv t
    have htval : t.1 = negateTree ((negateWellLabelled x).symm t).1 := by
      have := congrArg Subtype.val hinv; rw [negateWellLabelled_val] at this; exact this.symm
    split_ifs with hp
    · rw [bgwLaw_apply, htval, treeWeight_flipEta_negateTree]
    · exact absurd hinv.symm hp
  · have hne : t ≠ negateWellLabelled x u := fun heq ↦
      hu (by rw [heq]; exact ((negateWellLabelled x).left_inv u).symm)
    split_ifs with hp
    · exact absurd hp hne
    · rfl

theorem posExcLaw_flipEta (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1) :
    posExcLaw ξ (flipEta η) hξ₁ hξm =
      (negExcLaw ξ η hξ₁ hξm).map negateTree := by
  ext τ
  rw [posExcLaw_def, truncLaw_apply, PMF.map_apply]
  simp_rw [negExcLaw_def, truncLaw_apply]
  let e := negateWellLabelled (-1)
  have h1 : (∑' t : WellLabelledTree 1,
      if τ = truncateTree 0 t.1 then treeWeight ξ (flipEta η) t.1 else 0) =
      ∑' u : WellLabelledTree (-1),
        if τ = truncateTree 0 (negateTree u.1) then treeWeight ξ η u.1 else 0 := by
    have hsw := (Equiv.tsum_eq e fun t : WellLabelledTree 1 ↦
      if τ = truncateTree 0 t.1 then treeWeight ξ (flipEta η) t.1 else 0).symm
    refine hsw.trans (tsum_congr fun u ↦ ?_)
    have hev : (e u).1 = negateTree u.1 := negateWellLabelled_val (-1) u
    rw [hev, treeWeight_flipEta_negateTree]
  rw [h1]
  have h2 : (∑' σ : OrderedTree ℤ,
      if τ = negateTree σ then
        ∑' u : WellLabelledTree (-1),
          if σ = truncateTree 0 u.1 then treeWeight ξ η u.1 else 0
      else 0) =
      ∑' u : WellLabelledTree (-1),
        if τ = negateTree (truncateTree 0 u.1) then treeWeight ξ η u.1 else 0 := by
    have h3 : (∑' σ : OrderedTree ℤ,
        if τ = negateTree σ then
          ∑' u : WellLabelledTree (-1),
            if σ = truncateTree 0 u.1 then treeWeight ξ η u.1 else 0
        else 0) =
        ∑' u : WellLabelledTree (-1),
          if negateTree τ = truncateTree 0 u.1 then treeWeight ξ η u.1 else 0 := by
      refine (tsum_eq_single (negateTree τ) fun σ hσ ↦ ?_).trans ?_
      · have hne : τ ≠ negateTree σ := fun h ↦ hσ (by rw [h, negateTree_negateTree])
        split_ifs with hp
        · exact absurd hp hne
        · rfl
      · simp
    rw [h3]
    refine tsum_congr fun u ↦ ?_
    have hiff : negateTree τ = truncateTree 0 u.1 ↔ τ = negateTree (truncateTree 0 u.1) := by
      constructor <;> intro h
      · rw [← h, negateTree_negateTree]
      · rw [h, negateTree_negateTree]
    split_ifs <;> simp_all
  rw [h2]
  refine tsum_congr fun u ↦ ?_
  have htr : truncateTree 0 (negateTree u.1) = negateTree (truncateTree 0 u.1) := by
    simpa using truncateTree_negateTree 0 u.1
  rw [htr]

theorem negExcLaw_flipEta (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1) :
    negExcLaw ξ (flipEta η) hξ₁ hξm =
      (posExcLaw ξ η hξ₁ hξm).map negateTree := by
  have h := congrArg (PMF.map negateTree) (posExcLaw_flipEta ξ (flipEta η) hξ₁ hξm)
  rw [flipEta_flipEta, PMF.map_comp,
    show negateTree ∘ negateTree = id from funext negateTree_negateTree, PMF.map_id] at h
  exact h.symm

theorem nuPlusPMF_flipEta (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1) :
    nuPlusPMF ξ (flipEta η) hξ₁ hξm = nuMinusPMF ξ η hξ₁ hξm := by
  ext k
  rw [nuPlusPMF_apply, nuMinusPMF_apply, posExcLaw_flipEta]
  have hmap : ∀ τ : OrderedTree ℤ, ((negExcLaw ξ η hξ₁ hξm).map negateTree) τ =
      negExcLaw ξ η hξ₁ hξm (negateTree τ) := fun τ ↦ by
    rw [PMF.map_apply]
    refine (tsum_eq_single (negateTree τ) fun σ hσ ↦ ?_).trans ?_
    · have hne : τ ≠ negateTree σ := fun h ↦ hσ (by rw [h, negateTree_negateTree])
      split_ifs with hp
      · exact absurd hp hne
      · rfl
    · simp
  have heq :
      (∑' τ : OrderedTree ℤ,
        if k = zeroLabelCount τ then ((negExcLaw ξ η hξ₁ hξm).map negateTree) τ else 0) =
      ∑' τ : OrderedTree ℤ,
        if k = zeroLabelCount (negateTree τ) then negExcLaw ξ η hξ₁ hξm τ else 0 := by
    simp_rw [hmap]
    refine (tsum_congr fun τ ↦ ?_).trans (Equiv.tsum_eq
      ⟨negateTree, negateTree, negateTree_negateTree, negateTree_negateTree⟩
      fun τ ↦ if k = zeroLabelCount (negateTree τ) then negExcLaw ξ η hξ₁ hξm τ else 0)
    simp
  rw [heq]; simp_rw [zeroLabelCount_negateTree]

theorem nuMinusPMF_flipEta (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1) :
    nuMinusPMF ξ (flipEta η) hξ₁ hξm = nuPlusPMF ξ η hξ₁ hξm := by
  have h := nuPlusPMF_flipEta ξ (flipEta η) hξ₁ hξm
  rw [flipEta_flipEta] at h; exact h.symm

theorem etaStarPMF_flipEta (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step)) (a b c : ℕ) :
    etaStarPMF ξ (flipEta η) (a, b, c) = etaStarPMF ξ η (c, b, a) := by
  rw [etaStarPMF_apply, etaStarPMF_apply]
  refine tsum_congr fun k ↦ ?_
  congr 1
  let e : (Fin k → Step) ≃ (Fin k → Step) := Equiv.piCongrRight fun _ ↦ negateStepEquiv
  refine (Equiv.tsum_eq e _).symm.trans (tsum_congr fun w ↦ ?_)
  have hflip : flipEta η k (e w) = η k w := by
    rw [flipEta_apply]; congr 1; ext i; simp [e]
  have hf1 : (Finset.univ.filter fun i : Fin k ↦ e w i = stepNegOne) =
      Finset.univ.filter fun i : Fin k ↦ w i = stepPosOne := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, e, Equiv.piCongrRight_apply]
    constructor <;> intro h <;> rw [Subtype.ext_iff] at h ⊢ <;> simp at h ⊢ <;> omega
  have hf2 : (Finset.univ.filter fun i : Fin k ↦ e w i = stepZero) =
      Finset.univ.filter fun i : Fin k ↦ w i = stepZero := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, e, Equiv.piCongrRight_apply]
    constructor <;> intro h <;> rw [Subtype.ext_iff] at h ⊢ <;> simp at h ⊢ <;> omega
  have hf3 : (Finset.univ.filter fun i : Fin k ↦ e w i = stepPosOne) =
      Finset.univ.filter fun i : Fin k ↦ w i = stepNegOne := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, e, Equiv.piCongrRight_apply]
    constructor <;> intro h <;> rw [Subtype.ext_iff] at h ⊢ <;> simp at h ⊢ <;> omega
  rw [hflip, hf1, hf2, hf3]
  by_cases h :
      ((Finset.univ.filter fun i : Fin k ↦ w i = stepPosOne).card,
       (Finset.univ.filter fun i : Fin k ↦ w i = stepZero).card,
       (Finset.univ.filter fun i : Fin k ↦ w i = stepNegOne).card) = (a, b, c)
  · have h' : ((Finset.univ.filter fun i : Fin k ↦ w i = stepNegOne).card,
        (Finset.univ.filter fun i : Fin k ↦ w i = stepZero).card,
        (Finset.univ.filter fun i : Fin k ↦ w i = stepPosOne).card) = (c, b, a) := by
      rcases Prod.mk.inj h with ⟨h1, h23⟩; rcases Prod.mk.inj h23 with ⟨h2, h3⟩
      exact Prod.ext h3 (Prod.ext h2 h1)
    simp [h, h']
  · have h' : ((Finset.univ.filter fun i : Fin k ↦ w i = stepNegOne).card,
        (Finset.univ.filter fun i : Fin k ↦ w i = stepZero).card,
        (Finset.univ.filter fun i : Fin k ↦ w i = stepPosOne).card) ≠ (c, b, a) := by
      intro heq; apply h
      rcases Prod.mk.inj heq with ⟨h1, h23⟩; rcases Prod.mk.inj h23 with ⟨h2, h3⟩
      exact Prod.ext h3 (Prod.ext h2 h1)
    simp [h, h']

/-! ### 2. Level-`l₀` truncation weights, grafting, and splitting -/

/-- Predicate for a valid `m`-truncated tree rooted at `0`: well-labelled with root `0`,
all labels `≤ m`, and every vertex with label `m` is a leaf. -/
def IsTruncatedAt (m : ℤ) (t : OrderedTree ℤ) : Prop :=
  IsWellLabelled 0 t ∧ AllLabels (· ≤ m) t ∧ LeavesAtLabel m t

theorem isTruncatedAt_def (m : ℤ) (t : OrderedTree ℤ) :
    IsTruncatedAt m t ↔ IsWellLabelled 0 t ∧ AllLabels (· ≤ m) t ∧ LeavesAtLabel m t := by
  rw [IsTruncatedAt]

mutual
  /-- Weight of a truncated tree stopping at vertices labelled `l₀` (whose factor is `1`). -/
  noncomputable def truncWeight (l₀ : ℤ) (ξ : PMF ℕ)
      (η : ∀ k : ℕ, PMF (Fin k → Step)) : OrderedTree ℤ → ℝ≥0∞
    | .node l cs =>
      if l = l₀ then 1
      else if h : ∀ i : Fin cs.length,
          (cs[i]).label - l = -1 ∨ (cs[i]).label - l = 0 ∨ (cs[i]).label - l = 1 then
        ξ cs.length * η cs.length (fun i ↦ ⟨(cs[i]).label - l, h i⟩) *
          truncWeightList l₀ ξ η cs
      else 0

  /-- Product of `truncWeight l₀ ξ η` across a list of child subtrees. -/
  noncomputable def truncWeightList (l₀ : ℤ) (ξ : PMF ℕ)
      (η : ∀ k : ℕ, PMF (Fin k → Step)) : List (OrderedTree ℤ) → ℝ≥0∞
    | [] => 1
    | c :: cs => truncWeight l₀ ξ η c * truncWeightList l₀ ξ η cs
end

private theorem truncWeightList_eq_prod (l₀ : ℤ) (ξ : PMF ℕ)
    (η : ∀ k : ℕ, PMF (Fin k → Step)) (cs : List (OrderedTree ℤ)) :
    truncWeightList l₀ ξ η cs = ∏ i : Fin cs.length, truncWeight l₀ ξ η cs[i] := by
  induction cs with
  | nil => simp [truncWeightList]
  | cons c cs ih => simp only [truncWeightList, ih, List.length_cons, Fin.prod_univ_succ]; rfl

theorem truncWeight_zero_eq_excTreeWeight (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    {t : OrderedTree ℤ} (ht : IsWellIncrement t) :
    truncWeight 0 ξ η t = excTreeWeight ξ η t := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    rw [isWellIncrement_node_iff] at ht
    by_cases hl : l = 0
    · subst hl; rw [truncWeight, excTreeWeight_node_zero]; simp
    · have hinc : ∀ i : Fin cs.length,
          (cs[i]).label - l = -1 ∨ (cs[i]).label - l = 0 ∨ (cs[i]).label - l = 1 :=
        fun i ↦ (ht cs[i] (List.getElem_mem _)).1
      rw [truncWeight, ite_eq_right_iff.mpr (fun h ↦ absurd h hl),
        excTreeWeight_node_ne_zero ξ η hl cs hinc]
      split_ifs with h
      · rw [truncWeightList_eq_prod]
        congr 1; refine Finset.prod_congr rfl fun i _ ↦
          ih cs[i] (List.getElem_mem _) (ht _ (List.getElem_mem _)).2
      · exact absurd hinc h

theorem truncWeight_shiftTree (l₀ d : ℤ) (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (t : OrderedTree ℤ) :
    truncWeight (l₀ + d) ξ η (shiftTree d t) = truncWeight l₀ ξ η t := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    rw [shiftTree_node, truncWeight, truncWeight]
    by_cases hl : l = l₀
    · subst hl; simp
    · have hl' : l + d ≠ l₀ + d := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hl'),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hl)]
      by_cases hinc : ∀ i : Fin cs.length,
          (cs[i]).label - l = -1 ∨ (cs[i]).label - l = 0 ∨ (cs[i]).label - l = 1
      · have hinc' : ∀ i : Fin (cs.map (shiftTree d)).length,
            ((cs.map (shiftTree d))[i]).label - (l + d) = -1 ∨
              ((cs.map (shiftTree d))[i]).label - (l + d) = 0 ∨
              ((cs.map (shiftTree d))[i]).label - (l + d) = 1 := fun i ↦ by
          have hi := hinc ⟨i.1, by simpa using i.2⟩
          change (cs.map (shiftTree d))[i.1].label - (l + d) = -1 ∨
            (cs.map (shiftTree d))[i.1].label - (l + d) = 0 ∨
            (cs.map (shiftTree d))[i.1].label - (l + d) = 1
          rw [List.getElem_map, shiftTree_label]
          change cs[i.1].label - l = -1 ∨ cs[i.1].label - l = 0 ∨ cs[i.1].label - l = 1 at hi
          omega
        split_ifs <;> try contradiction
        have hlen : (cs.map (shiftTree d)).length = cs.length := List.length_map _
        have hη : η (cs.map (shiftTree d)).length
            (fun i ↦ ⟨((cs.map (shiftTree d))[i]).label - (l + d), hinc' i⟩) =
            η cs.length (fun i ↦ ⟨(cs[i]).label - l, hinc i⟩) := by
          have hfn : ∀ (n m : ℕ) (h : n = m) (f : Fin n → Step) (g : Fin m → Step),
              (∀ i : Fin n, f i = g ⟨i.1, h ▸ i.2⟩) → η n f = η m g :=
            fun n m h f g hf ↦ by subst h; congr 1; exact funext hf
          exact hfn _ cs.length hlen _ _ fun i ↦ by ext; simp [shiftTree_label]
        have hprod :
            (∏ i : Fin (cs.map (shiftTree d)).length,
                truncWeight (l₀ + d) ξ η (cs.map (shiftTree d))[i]) =
              ∏ i : Fin cs.length, truncWeight l₀ ξ η cs[i] := by
          refine Fintype.prod_equiv (Fin.castOrderIso hlen).toEquiv
            _ _ fun i ↦ ?_
          simp only [RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply]
          change truncWeight (l₀ + d) ξ η (cs.map (shiftTree d))[i.1] =
            truncWeight l₀ ξ η cs[i.1]
          rw [List.getElem_map]; exact ih cs[i.1] (List.getElem_mem _)
        rw [hη, hlen, truncWeightList_eq_prod, truncWeightList_eq_prod, hprod]
      · have hinc' : ¬∀ i : Fin (cs.map (shiftTree d)).length,
            ((cs.map (shiftTree d))[i]).label - (l + d) = -1 ∨
              ((cs.map (shiftTree d))[i]).label - (l + d) = 0 ∨
              ((cs.map (shiftTree d))[i]).label - (l + d) = 1 := fun h ↦ by
          apply hinc; intro i
          have hi := h ⟨i.1, by simp [i.2]⟩
          change (cs.map (shiftTree d))[i.1].label - (l + d) = -1 ∨
            (cs.map (shiftTree d))[i.1].label - (l + d) = 0 ∨
            (cs.map (shiftTree d))[i.1].label - (l + d) = 1 at hi
          rw [List.getElem_map, shiftTree_label] at hi
          change cs[i.1].label - l = -1 ∨ cs[i.1].label - l = 0 ∨ cs[i.1].label - l = 1
          omega
        split_ifs <;> first | contradiction | rfl

private theorem allLabels_shiftTree_le {d b : ℤ} {t : OrderedTree ℤ}
    (ht : AllLabels (· ≤ b) t) : AllLabels (· ≤ b + d) (shiftTree d t) := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    rw [allLabels_node_iff] at ht
    simp only [shiftTree_node, allLabels_node_iff, List.mem_map]
    exact ⟨by omega, fun _ ⟨c, hc, hce⟩ ↦ hce ▸ ih c hc (ht.2 c hc)⟩

private theorem leavesAtLabel_shiftTree_sub {d b : ℤ} {t : OrderedTree ℤ}
    (ht : LeavesAtLabel b t) : LeavesAtLabel (b + d) (shiftTree d t) := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    rw [leavesAtLabel_node_iff] at ht
    simp only [shiftTree_node, leavesAtLabel_node_iff, List.mem_map, List.map_eq_nil_iff]
    exact ⟨fun h ↦ ht.1 (by omega), fun _ ⟨c, hc, hce⟩ ↦ hce ▸ ih c hc (ht.2 c hc)⟩

theorem truncWeight_one_eq_negExcLaw (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1)
    {t : OrderedTree ℤ} (ht : IsTruncatedAt 1 t) :
    truncWeight 1 ξ η t = negExcLaw ξ η hξ₁ hξm (shiftTree (-1) t) := by
  rcases (isTruncatedAt_def 1 t).mp ht with ⟨hwl, hall, hleaves⟩
  have hwl' := (isWellLabelled_iff 0 t).mp hwl
  have hneg : IsNegExcursion (shiftTree (-1) t) := by
    rw [isNegExcursion_def, isWellLabelled_iff]
    refine ⟨⟨by simp [hwl'.1], isWellIncrement_shiftTree (-1) hwl'.2⟩,
      by simpa using allLabels_shiftTree_le (d := -1) (b := 1) hall,
      by simpa using leavesAtLabel_shiftTree_sub (d := -1) (b := 1) hleaves⟩
  rw [negExcLaw_eq_excTreeWeight ξ η hξ₁ hξm hneg,
    ← truncWeight_zero_eq_excTreeWeight ξ η (isWellIncrement_shiftTree (-1) hwl'.2)]
  have h0 : (0 : ℤ) = 1 + (-1) := by norm_num
  rw [h0, truncWeight_shiftTree]

mutual
  /-- Collect subtrees rooted at leaves of `t` labelled `l₀` in DFS order. -/
  def collectAtLabel (l₀ : ℤ) : OrderedTree ℤ → List (OrderedTree ℤ)
    | .node l cs => if l = l₀ then [.node l cs] else collectAtLabelList l₀ cs

  /-- Helper collecting subtrees at label `l₀` across a list of subtrees. -/
  def collectAtLabelList (l₀ : ℤ) : List (OrderedTree ℤ) → List (OrderedTree ℤ)
    | [] => []
    | c :: cs => collectAtLabel l₀ c ++ collectAtLabelList l₀ cs
end

private theorem collectAtLabelList_eq_flatten (l₀ : ℤ) (cs : List (OrderedTree ℤ)) :
    collectAtLabelList l₀ cs = (cs.map (collectAtLabel l₀)).flatten := by
  induction cs with
  | nil => simp [collectAtLabelList]
  | cons c cs ih => simp [collectAtLabelList, ih]

@[simp, grind =]
theorem collectAtLabel_node (l₀ l : ℤ) (cs : List (OrderedTree ℤ)) :
    collectAtLabel l₀ (.node l cs) =
      if l = l₀ then [.node l cs] else (cs.map (collectAtLabel l₀)).flatten := by
  rw [collectAtLabel, collectAtLabelList_eq_flatten]

theorem collectAtLabel_length (l₀ : ℤ) (t : OrderedTree ℤ) :
    (collectAtLabel l₀ t).length = vertexLabelCount l₀ (truncateTree l₀ t) := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    rw [collectAtLabel_node, truncateTree_node]
    split_ifs with h
    · simp [h]
    · simp only [vertexLabelCount_node, h, ↓reduceIte, zero_add, List.length_flatten,
        List.map_map]
      congr 1; exact List.map_congr_left ih

theorem collectAtLabel_wellLabelled (l₀ : ℤ) {t : OrderedTree ℤ} (ht : IsWellIncrement t) :
    ∀ s ∈ collectAtLabel l₀ t, IsWellLabelled l₀ s := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    rw [isWellIncrement_node_iff] at ht; rw [collectAtLabel_node]
    split_ifs with hl
    · intro s hs; simp only [List.mem_singleton] at hs; subst hs
      exact (isWellLabelled_iff l₀ _).mpr ⟨hl, (isWellIncrement_node_iff l cs).mpr ht⟩
    · intro s hs; simp only [List.mem_flatten, List.mem_map] at hs
      rcases hs with ⟨_, ⟨c, hc, rfl⟩, hsc⟩
      exact ih c hc (ht c hc).2 s hsc

mutual
  /-- Graft trees from `subs` onto vertices labelled `l₀` of `t` in left-to-right DFS order. -/
  def graftAtLabel (l₀ : ℤ) : OrderedTree ℤ → List (OrderedTree ℤ) →
      OrderedTree ℤ × List (OrderedTree ℤ)
    | .node l cs, subs =>
      if l = l₀ then
        match subs with
        | [] => (.node l [], [])
        | s :: rest => (s, rest)
      else
        let res := graftAtLabelList l₀ cs subs
        (.node l res.1, res.2)

  /-- Graft across a list of sibling subtrees in DFS order. -/
  def graftAtLabelList (l₀ : ℤ) : List (OrderedTree ℤ) → List (OrderedTree ℤ) →
      List (OrderedTree ℤ) × List (OrderedTree ℤ)
    | [], subs => ([], subs)
    | c :: cs, subs =>
      let res₁ := graftAtLabel l₀ c subs
      let res₂ := graftAtLabelList l₀ cs res₁.2
      (res₁.1 :: res₂.1, res₂.2)
end

private theorem graftAtLabel_roundtrip_aux (l₀ : ℤ) (t : OrderedTree ℤ) :
    ∀ rest : List (OrderedTree ℤ),
      graftAtLabel l₀ (truncateTree l₀ t) (collectAtLabel l₀ t ++ rest) = (t, rest) := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    intro rest
    rw [truncateTree_node, collectAtLabel_node]
    split_ifs with h
    · simp [graftAtLabel, h]
    · simp only [graftAtLabel, h, ↓reduceIte]
      have hlist : ∀ (cs' : List (OrderedTree ℤ)),
          (∀ c ∈ cs', ∀ r,
            graftAtLabel l₀ (truncateTree l₀ c) (collectAtLabel l₀ c ++ r) = (c, r)) →
          ∀ r, graftAtLabelList l₀ (cs'.map (truncateTree l₀))
            ((cs'.map (collectAtLabel l₀)).flatten ++ r) = (cs', r) := by
        intro cs' hcs' r
        induction cs' generalizing r with
        | nil => simp [graftAtLabelList]
        | cons c cs'' ihcs =>
          simp only [List.map_cons, List.flatten_cons, List.append_assoc, graftAtLabelList]
          rw [hcs' c List.mem_cons_self, ihcs (fun d hd ↦ hcs' d (List.mem_cons_of_mem c hd)) r]
      rw [hlist cs ih rest]

theorem graftAtLabel_roundtrip (l₀ : ℤ) (t : OrderedTree ℤ) :
    graftAtLabel l₀ (truncateTree l₀ t) (collectAtLabel l₀ t) = (t, []) := by
  simpa using graftAtLabel_roundtrip_aux l₀ t []

private theorem graftAtLabel_append_aux (l₀ : ℤ) (t₀ : OrderedTree ℤ)
    (hl : LeavesAtLabel l₀ t₀) :
    ∀ (subs rest : List (OrderedTree ℤ)),
      subs.length = vertexLabelCount l₀ t₀ →
      graftAtLabel l₀ t₀ (subs ++ rest) = ((graftAtLabel l₀ t₀ subs).1, rest) ∧
        (graftAtLabel l₀ t₀ subs).2 = [] := by
  induction t₀ using OrderedTree.ind with
  | node l cs ih =>
    intro subs rest hlen
    rw [leavesAtLabel_node_iff] at hl; rw [vertexLabelCount_node] at hlen
    by_cases hll₀ : l = l₀
    · subst hll₀; have hcs : cs = [] := hl.1 rfl; subst hcs
      simp only [ite_true, List.map_nil, List.sum_nil, add_zero] at hlen
      rcases List.length_eq_one_iff.mp hlen with ⟨s, rfl⟩
      simp [graftAtLabel]
    · simp only [hll₀, ↓reduceIte, zero_add] at hlen
      have hlist : ∀ (cs' : List (OrderedTree ℤ)),
          (∀ c ∈ cs', LeavesAtLabel l₀ c) →
          (∀ c ∈ cs', ∀ (s' r' : List (OrderedTree ℤ)),
            s'.length = vertexLabelCount l₀ c →
            graftAtLabel l₀ c (s' ++ r') = ((graftAtLabel l₀ c s').1, r') ∧
              (graftAtLabel l₀ c s').2 = []) →
          ∀ (s' r' : List (OrderedTree ℤ)),
            s'.length = (cs'.map (vertexLabelCount l₀)).sum →
            graftAtLabelList l₀ cs' (s' ++ r') = ((graftAtLabelList l₀ cs' s').1, r') ∧
              (graftAtLabelList l₀ cs' s').2 = [] := by
        intro cs' hcs_leaves hcs_ih
        induction cs' with
        | nil =>
          intro s' r' hs'
          have hs0 : s' = [] := List.length_eq_zero_iff.mp (by simpa using hs')
          subst hs0; simp [graftAtLabelList]
        | cons c cs'' ihcs =>
          intro s' r' hs'
          simp only [List.map_cons, List.sum_cons] at hs'
          let s₁ := s'.take (vertexLabelCount l₀ c)
          let s₂ := s'.drop (vertexLabelCount l₀ c)
          have hs12 : s' = s₁ ++ s₂ := (List.take_append_drop _ _).symm
          have hs1_len : s₁.length = vertexLabelCount l₀ c := by rw [List.length_take]; omega
          have hs2_len : s₂.length = (cs''.map (vertexLabelCount l₀)).sum := by
            rw [List.length_drop]; omega
          have hc1 := hcs_ih c List.mem_cons_self s₁ (s₂ ++ r') hs1_len
          have hc2 := hcs_ih c List.mem_cons_self s₁ s₂ hs1_len
          have hrest1 := ihcs (fun d hd ↦ hcs_leaves d (List.mem_cons_of_mem c hd))
            (fun d hd ↦ hcs_ih d (List.mem_cons_of_mem c hd)) s₂ r' hs2_len
          have hrest2 := ihcs (fun d hd ↦ hcs_leaves d (List.mem_cons_of_mem c hd))
            (fun d hd ↦ hcs_ih d (List.mem_cons_of_mem c hd)) s₂ [] hs2_len
          rw [List.append_nil] at hrest2
          constructor
          · conv_lhs => rw [hs12, List.append_assoc]
            conv_rhs => rw [hs12]
            simp only [graftAtLabelList, hc1.1, hc2.1, hrest1.1]
          · conv_lhs => rw [hs12]
            simp only [graftAtLabelList, hc2.1, hrest2.2]
      have hres := hlist cs hl.2 (fun c hc ↦ ih c hc (hl.2 c hc)) subs rest hlen
      simp only [graftAtLabel, hll₀, ↓reduceIte]
      exact ⟨congrArg (fun p ↦ (OrderedTree.node l p.1, p.2)) hres.1, hres.2⟩

theorem graftAtLabel_props (l₀ : ℤ) (t₀ : OrderedTree ℤ) (hl : LeavesAtLabel l₀ t₀)
    (subs : List (OrderedTree ℤ)) (hlen : subs.length = vertexLabelCount l₀ t₀)
    (hwl : ∀ s ∈ subs, IsWellLabelled l₀ s) :
    truncateTree l₀ (graftAtLabel l₀ t₀ subs).1 = t₀ ∧
      collectAtLabel l₀ (graftAtLabel l₀ t₀ subs).1 = subs ∧
      (IsWellIncrement t₀ → IsWellIncrement (graftAtLabel l₀ t₀ subs).1) ∧
      (∀ (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step)),
        treeWeight ξ η (graftAtLabel l₀ t₀ subs).1 =
          truncWeight l₀ ξ η t₀ * (subs.map (treeWeight ξ η)).prod) := by
  induction t₀ using OrderedTree.ind generalizing subs with
  | node l cs ih =>
    rw [leavesAtLabel_node_iff] at hl; rw [vertexLabelCount_node] at hlen
    by_cases hll₀ : l = l₀
    · subst hll₀; have hcs : cs = [] := hl.1 rfl; subst hcs
      simp only [ite_true, List.map_nil, List.sum_nil, add_zero] at hlen
      rcases List.length_eq_one_iff.mp hlen with ⟨s, rfl⟩
      have hsl := (isWellLabelled_iff l s).mp (hwl s (by simp))
      cases s with | node x ts =>
        rw [OrderedTree.label_node] at hsl
        refine ⟨?_, ?_, fun _ ↦ by simp [graftAtLabel, hsl.2], ?_⟩
        · simp [graftAtLabel, truncateTree_node, hsl.1]
        · simp [graftAtLabel, collectAtLabel_node, hsl.1]
        · simp [graftAtLabel, truncWeight]
    · simp only [hll₀, ↓reduceIte, zero_add] at hlen
      have hlist : ∀ (cs' : List (OrderedTree ℤ)),
          (∀ c ∈ cs', LeavesAtLabel l₀ c) →
          (∀ c ∈ cs', ∀ s' : List (OrderedTree ℤ),
            s'.length = vertexLabelCount l₀ c → (∀ s ∈ s', IsWellLabelled l₀ s) →
            truncateTree l₀ (graftAtLabel l₀ c s').1 = c ∧
              collectAtLabel l₀ (graftAtLabel l₀ c s').1 = s' ∧
              (IsWellIncrement c → IsWellIncrement (graftAtLabel l₀ c s').1) ∧
              (∀ (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step)),
                treeWeight ξ η (graftAtLabel l₀ c s').1 =
                  truncWeight l₀ ξ η c * (s'.map (treeWeight ξ η)).prod)) →
          ∀ s' : List (OrderedTree ℤ),
            s'.length = (cs'.map (vertexLabelCount l₀)).sum →
            (∀ s ∈ s', IsWellLabelled l₀ s) →
            (graftAtLabelList l₀ cs' s').1.map (truncateTree l₀) = cs' ∧
              ((graftAtLabelList l₀ cs' s').1.map (collectAtLabel l₀)).flatten = s' ∧
              ((∀ c ∈ cs', IsWellIncrement c) →
                ∀ c ∈ (graftAtLabelList l₀ cs' s').1, IsWellIncrement c) ∧
              (∀ (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step)),
                ((graftAtLabelList l₀ cs' s').1.map (treeWeight ξ η)).prod =
                  truncWeightList l₀ ξ η cs' * (s'.map (treeWeight ξ η)).prod) := by
        intro cs' hcs_leaves hcs_ih
        induction cs' with
        | nil =>
          intro s' hs' _
          have hs0 : s' = [] := List.length_eq_zero_iff.mp (by simpa using hs')
          subst hs0; simp [graftAtLabelList, truncWeightList]
        | cons c cs'' ihcs =>
          intro s' hs' hw'
          simp only [List.map_cons, List.sum_cons] at hs'
          let s₁ := s'.take (vertexLabelCount l₀ c)
          let s₂ := s'.drop (vertexLabelCount l₀ c)
          have hs12 : s' = s₁ ++ s₂ := (List.take_append_drop _ _).symm
          have hs1_len : s₁.length = vertexLabelCount l₀ c := by rw [List.length_take]; omega
          have hs2_len : s₂.length = (cs''.map (vertexLabelCount l₀)).sum := by
            rw [List.length_drop]; omega
          have hw1 : ∀ s ∈ s₁, IsWellLabelled l₀ s := fun s hs ↦
            hw' s (hs12 ▸ List.mem_append_left _ hs)
          have hw2 : ∀ s ∈ s₂, IsWellLabelled l₀ s := fun s hs ↦
            hw' s (hs12 ▸ List.mem_append_right _ hs)
          have hsplit := graftAtLabel_append_aux l₀ c (hcs_leaves c List.mem_cons_self)
            s₁ s₂ hs1_len
          have hc := hcs_ih c List.mem_cons_self s₁ hs1_len hw1
          have hcs'' := ihcs (fun d hd ↦ hcs_leaves d (List.mem_cons_of_mem c hd))
            (fun d hd ↦ hcs_ih d (List.mem_cons_of_mem c hd)) s₂ hs2_len hw2
          have hgr : (graftAtLabelList l₀ (c :: cs'') s').1 =
              (graftAtLabel l₀ c s₁).1 :: (graftAtLabelList l₀ cs'' s₂).1 := by
            conv_lhs => rw [hs12]
            simp only [graftAtLabelList, hsplit.1]
          rw [hgr]
          refine ⟨by simp [hc.1, hcs''.1],
            by simp only [List.map_cons, List.flatten_cons, hc.2.1, hcs''.2.1, ← hs12], ?_, ?_⟩
          · intro hinc d hd
            rcases List.mem_cons.mp hd with rfl | hd
            · exact hc.2.2.1 (hinc c List.mem_cons_self)
            · exact hcs''.2.2.1 (fun e he ↦ hinc e (List.mem_cons_of_mem c he)) d hd
          · intro ξ η
            simp only [List.map_cons, List.prod_cons, truncWeightList]
            rw [hc.2.2.2, hcs''.2.2.2]
            conv_rhs => rw [hs12, List.map_append, List.prod_append]
            ring
      have hres := hlist cs hl.2 (fun c hc ↦ ih c hc (hl.2 c hc)) subs hlen hwl
      have hsub_len : (graftAtLabelList l₀ cs subs).1.length = cs.length := by
        simpa [List.length_map] using congrArg List.length hres.1
      have hlab_eq : ∀ (i : ℕ) (hi : i < cs.length),
          ((graftAtLabelList l₀ cs subs).1[i]'(by omega)).label = cs[i].label := fun i hi ↦ by
        have ht := congrArg (fun L : List (OrderedTree ℤ) ↦ L[i]?) hres.1
        simp only [List.getElem?_map, List.getElem?_eq_getElem hi,
          List.getElem?_eq_getElem (by omega : i < (graftAtLabelList l₀ cs subs).1.length)] at ht
        have := congrArg (Option.map OrderedTree.label) ht
        simpa [truncateTree_label] using this
      simp only [graftAtLabel, hll₀, ↓reduceIte]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [truncateTree_node, ite_eq_right_iff.mpr (fun h ↦ absurd h hll₀), hres.1]
      · rw [collectAtLabel_node, ite_eq_right_iff.mpr (fun h ↦ absurd h hll₀), hres.2.1]
      · intro hinc; rw [isWellIncrement_node_iff] at hinc ⊢
        intro d hd
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hd
        have hi := hinc cs[j] (List.getElem_mem (by omega))
        refine ⟨by rw [hlab_eq j (by omega)]; exact hi.1,
          hres.2.2.1 (fun e he ↦ (hinc e he).2) _ (List.getElem_mem hj)⟩
      · intro ξ η
        have hlist_prod : ∀ (L : List (OrderedTree ℤ)),
            (∏ i : Fin L.length, treeWeight ξ η L[i]) = (L.map (treeWeight ξ η)).prod := by
          intro L; induction L with
          | nil => simp
          | cons a as iha =>
            change (∏ i : Fin (as.length + 1), treeWeight ξ η (a :: as)[i]) =
              treeWeight ξ η a * (as.map (treeWeight ξ η)).prod
            rw [Fin.prod_univ_succ]; exact congrArg (treeWeight ξ η a * ·) iha
        conv_rhs => rw [truncWeight, ite_eq_right_iff.mpr (fun h ↦ absurd h hll₀)]
        by_cases hinc : ∀ i : Fin cs.length,
            (cs[i]).label - l = -1 ∨ (cs[i]).label - l = 0 ∨ (cs[i]).label - l = 1
        · have hinc' : ∀ i : Fin (graftAtLabelList l₀ cs subs).1.length,
              ((graftAtLabelList l₀ cs subs).1[i]).label - l = -1 ∨
                ((graftAtLabelList l₀ cs subs).1[i]).label - l = 0 ∨
                ((graftAtLabelList l₀ cs subs).1[i]).label - l = 1 := fun i ↦ by
            rw [show ((graftAtLabelList l₀ cs subs).1[i]).label =
                cs[i.1].label from hlab_eq i.1 (by omega)]
            exact hinc ⟨i.1, by omega⟩
          rw [treeWeight_node ξ η l (graftAtLabelList l₀ cs subs).1 hinc']
          split_ifs <;> try contradiction
          have hη : η (graftAtLabelList l₀ cs subs).1.length
              (fun i ↦ ⟨((graftAtLabelList l₀ cs subs).1[i]).label - l, hinc' i⟩) =
              η cs.length (fun i ↦ ⟨(cs[i]).label - l, hinc i⟩) := by
            have hfn : ∀ (n m : ℕ) (h : n = m) (f : Fin n → Step) (g : Fin m → Step),
                (∀ i : Fin n, f i = g ⟨i.1, h ▸ i.2⟩) → η n f = η m g :=
              fun n m h f g hf ↦ by subst h; congr 1; exact funext hf
            exact hfn _ cs.length hsub_len _ _ fun i ↦ by
              ext; simp [hlab_eq i.1 (by omega)]
          rw [hlist_prod, hη, hsub_len, hres.2.2.2]; ring
        · have hnot :
              ¬IsWellIncrement (.node l (graftAtLabelList l₀ cs subs).1) := fun hbad ↦ by
            apply hinc; intro i
            rw [isWellIncrement_node_iff] at hbad
            have := (hbad _ (List.getElem_mem (by omega : i.1 < _))).1
            simpa [hlab_eq i.1 i.2] using this
          rw [treeWeight_eq_zero_of_not_isWellIncrement ξ η hnot]
          split_ifs <;> first | contradiction | simp

end Papers.arxiv_2611_12525
