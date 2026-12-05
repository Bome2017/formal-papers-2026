module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Zhicong Lin, Yongzhou Wen, Sherry H. F. Yan, "Bijective proofs of several conjectures on
   Jacobi permutations", arXiv:2608.11771, https://arxiv.org/abs/2608.11771. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2608_11771.Defs
public import Papers.arxiv_2608_11771.Standardization
public import PaperLib.Combinatorics.RecursiveTree.OrderedTree
public import PaperLib.Combinatorics.RecursiveTree.OrderedForest

/-!
# KPP Bijection and Proof of Conjectures 1 and 2 (`arXiv:2608.11771`, Section 2)

Formalizes the first part of Section 2 of Zhicong Lin, Yongzhou Wen, and Sherry H. F. Yan,
*Bijective proofs of several conjectures on Jacobi permutations*
(`Jacobi-V0804.tex`, lines 451–628): increasing trees, increasing
even trees, the tree bijection `κ` (`lem-kappa`), and the KPP sequence encoding `ω` (`lem-omega`)
under standard Lean axioms.

## Main declarations

- `IsIncreasingTree`, `AllNodesEvenChildren`, `IsEvenIncreasingTree`, `preOrderLeaves`,
  `fleaf`, `sleaf`, `fig1_increasingEvenTree_spec`.
- `insertLeftmost`, `kappa`, `kappaInv`, `kappa_split_min`, `kappaEquivEvenIncreasingTree`,
  `lem_kappa`, `lem_kappa_posRange`.
- `IsZSeq`, `zSeqFinset`, `omega`, `omegaInv`, `omegaEquivZSeq`, `lem_omega`,
  `fig2_omega_example`.

## Source correspondence

Section 2 of `Jacobi-V0804.tex` (lines 451–628):
- Definitions of $\mathcal{T}_S$ and $\mathcal{ET}_S$, Figure 1 (`fig:increasing-even-tree-11`),
  and $\mathsf{fleaf}, \mathsf{sleaf}$: `IsIncreasingTree`, `IsEvenIncreasingTree`, `fleaf`,
  `sleaf`.
- Bijection $\kappa$ and Lemma `lem-kappa` (`eq-kappa`): `kappa`, `kappaEquivEvenIncreasingTree`,
  `lem_kappa`.
- Sequences $\mathcal{Z}_n$, encoding $\omega$, and Lemma `lem-omega` (`eq-omega`): `IsZSeq`,
  `zSeqFinset`, `omega`, `omegaEquivZSeq`, `lem_omega`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_11771

/-! ### 1. Increasing Trees and Increasing Even Trees -/

section IncreasingTrees

/-- An ordered tree `t : OrderedTree ℕ` is an *increasing tree* on `S : Finset ℕ` when all
labels are distinct, `t` is heap-ordered and child-sorted, the root is `0`, and its vertex
finset equals `insert 0 S`. -/
@[expose] def IsIncreasingTree (S : Finset ℕ) (t : OrderedTree ℕ) : Prop :=
  t.IsDistinctLabels ∧ t.IsAugmentedIncreasing ∧ t.label = 0 ∧ t.vertexFinset = insert 0 S

theorem isIncreasingTree_def (S : Finset ℕ) (t : OrderedTree ℕ) :
    IsIncreasingTree S t ↔
      t.IsDistinctLabels ∧ t.IsAugmentedIncreasing ∧ t.label = 0 ∧
        t.vertexFinset = insert 0 S :=
  Iff.rfl

instance instDecidableIsIncreasingTree (S : Finset ℕ) (t : OrderedTree ℕ) :
    Decidable (IsIncreasingTree S t) :=
  inferInstanceAs (Decidable (t.IsDistinctLabels ∧ t.IsAugmentedIncreasing ∧
    t.label = 0 ∧ t.vertexFinset = insert 0 S))

/-- Every node of `t` (including `t` itself) has an even number of children. -/
@[expose] def AllNodesEvenChildren : OrderedTree ℕ → Prop
  | .node _ cs => Even cs.length ∧ ∀ c ∈ cs, AllNodesEvenChildren c

theorem allNodesEvenChildren_def (r : ℕ) (cs : List (OrderedTree ℕ)) :
    AllNodesEvenChildren (.node r cs) ↔ Even cs.length ∧ ∀ c ∈ cs, AllNodesEvenChildren c := by
  rw [AllNodesEvenChildren]

@[simp] theorem allNodesEvenChildren_leaf (r : ℕ) :
    AllNodesEvenChildren (.node r []) := by
  rw [allNodesEvenChildren_def]; simp

mutual
  /-- Computable boolean check for `AllNodesEvenChildren`. -/
  @[expose] def allNodesEvenChildrenBool : OrderedTree ℕ → Bool
    | .node _ cs => decide (Even cs.length) && allNodesEvenChildrenListBool cs

  /-- Auxiliary computable boolean check for `AllNodesEvenChildren` across child lists. -/
  @[expose] def allNodesEvenChildrenListBool : List (OrderedTree ℕ) → Bool
    | [] => true
    | c :: cs => allNodesEvenChildrenBool c && allNodesEvenChildrenListBool cs
end

theorem allNodesEvenChildrenBool_eq_true_iff (t : OrderedTree ℕ) :
    allNodesEvenChildrenBool t = true ↔ AllNodesEvenChildren t := by
  induction t with
  | node r cs ih =>
    rw [allNodesEvenChildrenBool, Bool.and_eq_true, decide_eq_true_eq,
      allNodesEvenChildren_def]
    have hlist : allNodesEvenChildrenListBool cs = true ↔
        ∀ c ∈ cs, AllNodesEvenChildren c := by
      induction cs with
      | nil => simp [allNodesEvenChildrenListBool]
      | cons c cs ihcs =>
        simp only [allNodesEvenChildrenListBool, Bool.and_eq_true, ih c List.mem_cons_self,
          ihcs fun d hd ↦ ih d (List.mem_cons_of_mem c hd)]
        exact ⟨fun ⟨hc, hcs⟩ d hd ↦ (List.mem_cons.mp hd).elim (· ▸ hc) (hcs d),
          fun h ↦ ⟨h c List.mem_cons_self, fun d hd ↦ h d (List.mem_cons_of_mem c hd)⟩⟩
    rw [hlist]

instance instDecidablePredAllNodesEvenChildren : DecidablePred AllNodesEvenChildren :=
  fun t ↦ decidable_of_iff (allNodesEvenChildrenBool t = true)
    (allNodesEvenChildrenBool_eq_true_iff t)

/-- An *increasing even tree* on `S` is an increasing tree on `S` in which every non-root node
has an even number of children. -/
@[expose] def IsEvenIncreasingTree (S : Finset ℕ) (t : OrderedTree ℕ) : Prop :=
  IsIncreasingTree S t ∧ ∀ c ∈ t.children, AllNodesEvenChildren c

theorem isEvenIncreasingTree_def (S : Finset ℕ) (t : OrderedTree ℕ) :
    IsEvenIncreasingTree S t ↔
      IsIncreasingTree S t ∧ ∀ c ∈ t.children, AllNodesEvenChildren c :=
  Iff.rfl

instance instDecidableIsEvenIncreasingTree (S : Finset ℕ) (t : OrderedTree ℕ) :
    Decidable (IsEvenIncreasingTree S t) :=
  inferInstanceAs (Decidable (IsIncreasingTree S t ∧ ∀ c ∈ t.children, AllNodesEvenChildren c))

mutual
  /-- Left-to-right list of leaf labels visited by a depth-first preorder traversal of `t`. -/
  @[expose] def preOrderLeaves {α : Type*} : OrderedTree α → List α
    | .node l [] => [l]
    | .node _ (c :: cs) => preOrderLeaves c ++ preOrderLeavesList cs

  /-- Concatenated preorder leaf labels across a list of child subtrees. -/
  @[expose] def preOrderLeavesList {α : Type*} : List (OrderedTree α) → List α
    | [] => []
    | c :: cs => preOrderLeaves c ++ preOrderLeavesList cs
end

private theorem preOrderLeavesList_eq_flatMap {α : Type*} (cs : List (OrderedTree α)) :
    preOrderLeavesList cs = cs.flatMap preOrderLeaves := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [preOrderLeavesList, List.flatMap_cons, ih]

@[simp, grind =] theorem preOrderLeaves_leaf {α : Type*} (l : α) :
    preOrderLeaves (.node l []) = [l] := rfl

@[simp, grind =] theorem preOrderLeaves_node_of_ne_nil {α : Type*} (l : α)
    {cs : List (OrderedTree α)} (hcs : cs ≠ []) :
    preOrderLeaves (.node l cs) = cs.flatMap preOrderLeaves := by
  cases cs with
  | nil => exact absurd rfl hcs
  | cons c rest =>
    rw [preOrderLeaves, preOrderLeavesList_eq_flatMap, List.flatMap_cons]

theorem preOrderLeaves_ne_nil {α : Type*} (t : OrderedTree α) : preOrderLeaves t ≠ [] := by
  induction t with
  | node l cs ih =>
    cases cs with
    | nil => simp
    | cons c rest =>
      rw [preOrderLeaves_node_of_ne_nil _ (List.cons_ne_nil c rest), List.flatMap_cons]
      exact List.append_ne_nil_of_left_ne_nil (ih c List.mem_cons_self) _

theorem mem_preOrderLeaves_imp_mem_preOrderLabels {α : Type*} {t : OrderedTree α} {x : α}
    (hx : x ∈ preOrderLeaves t) : x ∈ t.preOrderLabels := by
  induction t with
  | node l cs ih =>
    cases cs with
    | nil =>
      simp only [preOrderLeaves_leaf, List.mem_singleton] at hx
      subst hx; simp
    | cons c rest =>
      rw [preOrderLeaves_node_of_ne_nil _ (List.cons_ne_nil c rest), List.mem_flatMap] at hx
      obtain ⟨d, hd, hxd⟩ := hx
      exact OrderedTree.mem_preOrderLabels_node_iff.mpr (Or.inr ⟨d, hd, ih d hd hxd⟩)

/-- First leaf visited in preorder traversal of `t`. -/
@[expose] def fleaf (t : OrderedTree ℕ) : Option ℕ := (preOrderLeaves t).head?

theorem fleaf_def (t : OrderedTree ℕ) : fleaf t = (preOrderLeaves t).head? := rfl

/-- Second leaf visited in preorder traversal of `t`. -/
@[expose] def sleaf (t : OrderedTree ℕ) : Option ℕ := (preOrderLeaves t)[1]?

theorem sleaf_def (t : OrderedTree ℕ) : sleaf t = (preOrderLeaves t)[1]? := rfl

/-- Fig. 1 (`fig:increasing-even-tree-11`) verification: `4 (10) 7 3 1 8 6 5 (11) 9 2` gives an
increasing even tree on `{1, ..., 11}` with `fleaf = some 2` and `sleaf = some 9`. -/
theorem fig1_increasingEvenTree_spec :
    let t : OrderedTree ℕ :=
      .node 0
        [ .node 1 [.node 2 [], .node 5 [.node 9 [], .node 11 []], .node 6 [], .node 8 []]
        , .node 3 []
        , .node 4 [.node 7 [], .node 10 []] ]
    IsEvenIncreasingTree (posRange 11) t ∧ fleaf t = some 2 ∧ sleaf t = some 9 := by
  decide

end IncreasingTrees

/-! ### 2. Bijection `κ` and `lem-kappa` -/

section KappaBijection

/-- Leftmost-path insertion used to build `κ(π)` incrementally from left to right. -/
def insertLeftmost (x : ℕ) : OrderedTree ℕ → OrderedTree ℕ
  | .node r [] => .node r [.node x []]
  | .node r (c :: cs) =>
    if x < c.label then .node r (.node x [] :: c :: cs)
    else .node r (insertLeftmost x c :: cs)

@[simp, grind =] theorem label_insertLeftmost (x : ℕ) (t : OrderedTree ℕ) :
    (insertLeftmost x t).label = t.label := by
  cases t with | node r cs => cases cs with | nil => rfl | cons c rest =>
    dsimp only [insertLeftmost]; split_ifs <;> rfl

theorem children_insertLeftmost_ne_nil (x : ℕ) (t : OrderedTree ℕ) :
    (insertLeftmost x t).children ≠ [] := by
  cases t with | node r cs => cases cs with
    | nil => simp [insertLeftmost]
    | cons c rest => dsimp only [insertLeftmost]; split_ifs <;> simp

private theorem insertLeftmost_node_eq (x r₁ r₂ : ℕ) (cs : List (OrderedTree ℕ)) :
    insertLeftmost x (.node r₁ cs) = .node r₁ (insertLeftmost x (.node r₂ cs)).children := by
  cases cs <;> [rfl; (dsimp only [insertLeftmost]; split_ifs <;> rfl)]

private theorem foldl_insertLeftmost_node_eq (r₁ r₂ : ℕ) :
    ∀ (π : List ℕ) (cs : List (OrderedTree ℕ)),
      π.foldl (fun t x ↦ insertLeftmost x t) (.node r₁ cs) =
        .node r₁ (π.foldl (fun t x ↦ insertLeftmost x t) (.node r₂ cs)).children
  | [], _ => rfl
  | x :: xs, cs => by
    simp only [List.foldl_cons]
    rw [insertLeftmost_node_eq x r₁ r₂ cs]
    have hr := foldl_insertLeftmost_node_eq r₁ r₂ xs (insertLeftmost x (.node r₂ cs)).children
    have hlbl : OrderedTree.node r₂ (insertLeftmost x (.node r₂ cs)).children =
        insertLeftmost x (.node r₂ cs) :=
      OrderedTree.ext (by simp) rfl
    rwa [hlbl] at hr

/-- Bijection `κ : S_S → T_S` mapping a permutation word `π` to its increasing tree. -/
def kappa (π : List ℕ) : OrderedTree ℕ :=
  π.foldl (fun t x ↦ insertLeftmost x t) (.node 0 [])

theorem kappa_def (π : List ℕ) :
    kappa π = π.foldl (fun t x ↦ insertLeftmost x t) (.node 0 []) := by rw [kappa]

@[simp, grind =] theorem kappa_nil : kappa [] = .node 0 [] := by rw [kappa_def]; rfl

@[simp, grind =] theorem label_kappa (π : List ℕ) : (kappa π).label = 0 := by
  rw [kappa_def, foldl_insertLeftmost_node_eq 0 0 π []]; rfl

theorem kappa_append_singleton (π : List ℕ) (x : ℕ) :
    kappa (π ++ [x]) = insertLeftmost x (kappa π) := by simp [kappa_def]

/-- Inverse bijection `κ⁻¹ : T_S → S_S`. -/
def kappaInv : OrderedTree ℕ → List ℕ
  | .node _ [] => []
  | .node r (c :: cs) => kappaInv (.node r cs) ++ [c.label] ++ kappaInv c
termination_by t => t.nodeCount
decreasing_by
  · simp [OrderedTree.nodeCount_node]; have := OrderedTree.nodeCount_pos c; omega
  · exact OrderedTree.nodeCount_child_lt List.mem_cons_self

@[simp, grind =] theorem kappaInv_leaf (r : ℕ) : kappaInv (.node r []) = [] := by rw [kappaInv]

theorem kappaInv_node_cons (r : ℕ) (c : OrderedTree ℕ) (cs : List (OrderedTree ℕ)) :
    kappaInv (.node r (c :: cs)) = kappaInv (.node r cs) ++ [c.label] ++ kappaInv c := by
  rw [kappaInv]

private theorem kappaInv_label_indep (r₁ r₂ : ℕ) (cs : List (OrderedTree ℕ)) :
    kappaInv (.node r₁ cs) = kappaInv (.node r₂ cs) := by
  cases cs with
  | nil => simp
  | cons c rest => rw [kappaInv_node_cons, kappaInv_node_cons, kappaInv_label_indep r₁ r₂ rest]

theorem preOrderLabels_insertLeftmost_perm (x : ℕ) (t : OrderedTree ℕ) :
    (insertLeftmost x t).preOrderLabels.Perm (x :: t.preOrderLabels) := by
  induction t with
  | node r cs ih => cases cs with
    | nil =>
      rw [insertLeftmost]
      simp only [OrderedTree.preOrderLabels_node, List.map_cons, List.map_nil,
        List.flatten_cons, List.flatten_nil, List.append_nil]
      exact List.Perm.swap x r []
    | cons c rest =>
      dsimp only [insertLeftmost]; split_ifs
      · simp only [OrderedTree.preOrderLabels_node, List.map_cons, List.flatten_cons]
        exact List.Perm.swap x r _
      · simp only [OrderedTree.preOrderLabels_node, List.map_cons, List.flatten_cons]
        exact (((ih c List.mem_cons_self).append_right _).cons r).trans (List.Perm.swap x r _)

theorem preOrderLabels_kappa_perm (π : List ℕ) :
    (kappa π).preOrderLabels.Perm (0 :: π) := by
  induction π using List.reverseRecOn with
  | nil => simp
  | append_singleton π x ih =>
    rw [kappa_append_singleton]
    exact (preOrderLabels_insertLeftmost_perm x (kappa π)).trans <| (ih.cons x).trans <|
      (List.Perm.swap 0 x π).trans ((List.perm_append_singleton x π).symm.cons 0)

private theorem mem_children_insertLeftmost {x : ℕ} {t c : OrderedTree ℕ}
    (hc : c ∈ (insertLeftmost x t).children) :
    c.label = x ∨ ∃ d ∈ t.children, c.label = d.label := by
  cases t with | node r cs => cases cs with
    | nil => simp only [insertLeftmost, OrderedTree.children_node, List.mem_singleton] at hc
             subst hc; exact Or.inl rfl
    | cons d ds =>
      dsimp only [insertLeftmost] at hc; split_ifs at hc <;>
        rw [OrderedTree.children_node, List.mem_cons] at hc
      · exact hc.elim (fun h ↦ Or.inl (h ▸ rfl)) (fun h ↦ Or.inr ⟨c, h, rfl⟩)
      · exact hc.elim (fun h ↦ Or.inr ⟨d, List.mem_cons_self, h ▸ label_insertLeftmost x d⟩)
          (fun h ↦ Or.inr ⟨c, List.mem_cons_of_mem d h, rfl⟩)

private theorem mem_children_kappa_mem {π : List ℕ} {c : OrderedTree ℕ}
    (hc : c ∈ (kappa π).children) : c.label ∈ π := by
  induction π using List.reverseRecOn generalizing c with
  | nil => simp at hc
  | append_singleton π x ih =>
    rw [kappa_append_singleton] at hc
    rcases mem_children_insertLeftmost hc with hcx | ⟨d, hd, hcd⟩
    · simp [hcx]
    · simp [hcd, ih hd]

private theorem foldl_insertLeftmost_cons_head (m : ℕ) (rest : List (OrderedTree ℕ)) :
    ∀ (β : List ℕ) (sub : List (OrderedTree ℕ)), (∀ b ∈ β, m < b) →
      β.foldl (fun t x ↦ insertLeftmost x t) (.node 0 (.node m sub :: rest)) =
        .node 0 ((β.foldl (fun t x ↦ insertLeftmost x t) (.node m sub)) :: rest)
  | [], _, _ => rfl
  | b :: bs, sub, hb => by
    have hbm : ¬ b < m := not_lt.mpr (hb b List.mem_cons_self).le
    have hins : insertLeftmost b (.node 0 (.node m sub :: rest)) =
        .node 0 (insertLeftmost b (.node m sub) :: rest) := by
      simp only [insertLeftmost, OrderedTree.label_node, hbm, ↓reduceIte]
    have hnode : OrderedTree.node m (insertLeftmost b (.node m sub)).children =
        insertLeftmost b (.node m sub) := OrderedTree.ext (by simp) rfl
    simp only [List.foldl_cons, hins]
    rw [← hnode]
    exact foldl_insertLeftmost_cons_head m rest bs _ fun y hy ↦ hb y (List.mem_cons_of_mem b hy)

/-- Minimum-split characterization of `κ`. -/
theorem kappa_split_min {α β : List ℕ} {m : ℕ}
    (ha : ∀ a ∈ α, m < a) (hb : ∀ b ∈ β, m < b) :
    kappa (α ++ [m] ++ β) = .node 0 (.node m (kappa β).children :: (kappa α).children) := by
  rw [kappa_def, List.append_assoc, List.singleton_append, List.foldl_append, List.foldl_cons,
    ← kappa_def]
  have hins : insertLeftmost m (kappa α) = .node 0 (.node m [] :: (kappa α).children) := by
    have hlbl : kappa α = .node 0 (kappa α).children := OrderedTree.ext (label_kappa α) rfl
    conv_lhs => rw [hlbl]
    cases hcs : (kappa α).children with
    | nil => rfl
    | cons c rest =>
      have hmc : m < c.label := ha _ (mem_children_kappa_mem (hcs ▸ List.mem_cons_self))
      rw [insertLeftmost]; simp [hmc]
  rw [hins, foldl_insertLeftmost_cons_head m (kappa α).children β [] hb]
  congr 1; congr 1
  rw [foldl_insertLeftmost_node_eq m 0 β [], ← kappa_def,
    ← OrderedTree.node_label_children (kappa β), label_kappa]

/-- Left inverse: `κ⁻¹(κ(π)) = π` for every duplicate-free word `π`. -/
theorem kappaInv_kappa {π : List ℕ} (hnd : π.Nodup) : kappaInv (kappa π) = π := by
  induction hn : π.length using Nat.strong_induction_on generalizing π with
  | ind k ih =>
    subst hn
    by_cases hne : π = []
    · subst hne; simp
    · let p := splitMin π hne
      have happ : π = p.1 ++ [p.2.1] ++ p.2.2 := (splitMin_append π hne).symm
      have ha : ∀ a ∈ p.1, p.2.1 < a := fun a ha ↦ splitMin_lt_left hne ha
      have hb : ∀ b ∈ p.2.2, p.2.1 < b := fun b hb ↦ splitMin_lt_right hne hnd hb
      conv_lhs => rw [happ, kappa_split_min ha hb, kappaInv_node_cons]
      have h1 : OrderedTree.node 0 (kappa p.1).children = kappa p.1 :=
        OrderedTree.ext (by simp) rfl
      have h2 : kappaInv (.node p.2.1 (kappa p.2.2).children) = kappaInv (kappa p.2.2) := by
        rw [kappaInv_label_indep p.2.1 0, ← label_kappa p.2.2, OrderedTree.node_label_children]
      rw [h1, h2, ih p.1.length (splitMin_length_left_lt π hne) (splitMin_nodup_left hne hnd) rfl,
        ih p.2.2.length (splitMin_length_right_lt π hne) (splitMin_nodup_right hne hnd) rfl]
      exact happ.symm

private theorem isAugmentedIncreasing_kappa :
    ∀ (k : ℕ) {S : Finset ℕ}, (∀ x ∈ S, 0 < x) → ∀ {π : List ℕ},
      π.length = k → IsPermOf S π → (kappa π).IsAugmentedIncreasing := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro S hS π hn hπ; subst hn
    by_cases hne : π = []
    · subst hne; simp [OrderedTree.isAugmentedIncreasing_iff]
    · let p := splitMin π hne
      have happ : π = p.1 ++ [p.2.1] ++ p.2.2 := (splitMin_append π hne).symm
      have ha : ∀ a ∈ p.1, p.2.1 < a := fun a ha ↦ splitMin_lt_left hne ha
      have hb : ∀ b ∈ p.2.2, p.2.1 < b := fun b hb ↦ splitMin_lt_right hne hπ.1 hb
      have hm0 : 0 < p.2.1 := hS _ (hπ.splitMin_mem_min hne)
      have hsub : p.1.toFinset ∪ p.2.2.toFinset ⊆ S :=
        (hπ.splitMin_toFinset_union hne).symm ▸ Finset.erase_subset _ _
      have ihA := ih p.1.length (splitMin_length_left_lt π hne)
        (fun x hx ↦ hS x (hsub (Finset.mem_union_left _ hx))) rfl (hπ.splitMin_left hne)
      have ihB := ih p.2.2.length (splitMin_length_right_lt π hne)
        (fun x hx ↦ hS x (hsub (Finset.mem_union_right _ hx))) rfl (hπ.splitMin_right hne)
      rw [OrderedTree.isAugmentedIncreasing_iff] at ihA ihB ⊢
      rw [happ, kappa_split_min ha hb]
      refine ⟨(OrderedTree.isHeapOrdered_node_iff _ _).mpr fun c hc ↦ ?_,
        (OrderedTree.isChildSorted_node_iff _ _).mpr ?_⟩
      · rcases List.mem_cons.mp hc with rfl | hcA
        · refine ⟨hm0, (OrderedTree.isHeapOrdered_node_iff _ _).mpr fun d hd ↦ ?_⟩
          exact ⟨hb _ (mem_children_kappa_mem hd),
            ((OrderedTree.isHeapOrdered_iff _).mp ihB.1 d hd).2⟩
        · have hheapA := (OrderedTree.isHeapOrdered_iff (kappa p.1)).mp ihA.1
          rw [label_kappa] at hheapA; exact hheapA c hcA
      · have hcsA := (OrderedTree.isChildSorted_node_iff 0 (kappa p.1).children).mp
          (by rw [← label_kappa p.1, OrderedTree.node_label_children]; exact ihA.2)
        have hcsB := (OrderedTree.isChildSorted_node_iff 0 (kappa p.2.2).children).mp
          (by rw [← label_kappa p.2.2, OrderedTree.node_label_children]; exact ihB.2)
        refine ⟨List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, hcsA.1⟩, fun c hc ↦ ?_⟩
        · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hy
          exact ha _ (mem_children_kappa_mem hd)
        · exact (List.mem_cons.mp hc).elim (fun e ↦ e ▸ (OrderedTree.isChildSorted_node_iff _ _).mpr
            hcsB) (hcsA.2 c)

/-- For any permutation `π` of a finite set `S` of positive integers, `κ(π)` is an increasing
tree on `S`. -/
theorem isIncreasingTree_kappa {S : Finset ℕ} (hS : ∀ x ∈ S, 0 < x) {π : List ℕ}
    (hπ : IsPermOf S π) : IsIncreasingTree S (kappa π) := by
  have hperm := preOrderLabels_kappa_perm π
  have h0 : 0 ∉ π := fun h ↦ Nat.lt_irrefl 0 (hS 0 ((hπ.mem_iff 0).mp h))
  refine ⟨hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨h0, hπ.1⟩),
    isAugmentedIncreasing_kappa π.length hS rfl hπ, label_kappa π, ?_⟩
  ext x; simp [OrderedTree.mem_vertexFinset_iff, hperm.mem_iff, hπ.mem_iff]

private theorem even_length_iff_even_sum_of_odd :
    ∀ {l : List ℕ}, (∀ a ∈ l, Odd a) → (Even l.length ↔ Even l.sum)
  | [], _ => by simp
  | a :: l, hodd => by
    have ha : ¬ Even a := Nat.not_even_iff_odd.mpr (hodd a List.mem_cons_self)
    have ih := even_length_iff_even_sum_of_odd fun x hx ↦ hodd x (List.mem_cons_of_mem a hx)
    simp only [List.length_cons, List.sum_cons, Nat.even_add_one, Nat.even_add, ha, false_iff,
      ih]

private theorem odd_nodeCount_of_allNodesEvenChildren (t : OrderedTree ℕ)
    (ht : AllNodesEvenChildren t) : Odd t.nodeCount := by
  induction t with | node r cs ih =>
    rw [allNodesEvenChildren_def] at ht
    rw [OrderedTree.nodeCount_node, ← Nat.not_even_iff_odd, Nat.add_comm, Nat.even_add_one,
      not_not]
    refine (even_length_iff_even_sum_of_odd fun n hn ↦ ?_).mp (by simpa using ht.1)
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hn
    exact ih c hc (ht.2 c hc)

private theorem even_length_children_kappa_iff {π : List ℕ}
    (heven : ∀ c ∈ (kappa π).children, AllNodesEvenChildren c) :
    Even (kappa π).children.length ↔ Even π.length := by
  have hnc : (kappa π).nodeCount = π.length + 1 := by
    rw [← OrderedTree.length_preOrderLabels, (preOrderLabels_kappa_perm π).length_eq,
      List.length_cons]
  have hnode : (kappa π).nodeCount = 1 + ((kappa π).children.map OrderedTree.nodeCount).sum := by
    conv_lhs => rw [← OrderedTree.node_label_children (kappa π), OrderedTree.nodeCount_node]
  have hlen : π.length = ((kappa π).children.map OrderedTree.nodeCount).sum := by omega
  rw [hlen, ← List.length_map (f := OrderedTree.nodeCount)]
  refine even_length_iff_even_sum_of_odd fun n hn ↦ ?_
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hn
  exact odd_nodeCount_of_allNodesEvenChildren c (heven c hc)

/-- A permutation `π` of a finite set `S` of positive integers is a Jacobi permutation if and only
if every non-root node of `κ(π)` has an even number of children. -/
theorem isJacobiPerm_iff_kappa_allNodesEvenChildren {S : Finset ℕ} (hS : ∀ x ∈ S, 0 < x) :
    ∀ {π : List ℕ}, IsPermOf S π →
      (IsJacobiPerm π ↔ ∀ c ∈ (kappa π).children, AllNodesEvenChildren c) := by
  intro π hπ
  induction hn : π.length using Nat.strong_induction_on generalizing S π with
  | ind k ih =>
    subst hn
    by_cases hne : π = []
    · subst hne; simp
    · let p := splitMin π hne
      have happ : π = p.1 ++ [p.2.1] ++ p.2.2 := (splitMin_append π hne).symm
      have ha : ∀ a ∈ p.1, p.2.1 < a := fun a ha ↦ splitMin_lt_left hne ha
      have hb : ∀ b ∈ p.2.2, p.2.1 < b := fun b hb ↦ splitMin_lt_right hne hπ.1 hb
      have hsub : p.1.toFinset ∪ p.2.2.toFinset ⊆ S :=
        (hπ.splitMin_toFinset_union hne).symm ▸ Finset.erase_subset _ _
      have ihA := ih p.1.length (splitMin_length_left_lt π hne)
        (fun x hx ↦ hS x (hsub (Finset.mem_union_left _ hx))) (hπ.splitMin_left hne) rfl
      have ihB := ih p.2.2.length (splitMin_length_right_lt π hne)
        (fun x hx ↦ hS x (hsub (Finset.mem_union_right _ hx))) (hπ.splitMin_right hne) rfl
      rw [isJacobiPerm_split_iff hne hπ.1 happ ha hb, ihA, ihB]
      conv_rhs => rw [happ, kappa_split_min ha hb]
      rw [OrderedTree.children_node, List.forall_mem_cons, allNodesEvenChildren_def]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨(even_length_children_kappa_iff h2).mpr h3, h2⟩, h1⟩,
        fun ⟨⟨h3, h2⟩, h1⟩ ↦ ⟨h1, h2, (even_length_children_kappa_iff h2).mp h3⟩⟩

theorem isEvenIncreasingTree_kappa_iff {S : Finset ℕ} (hS : ∀ x ∈ S, 0 < x) {π : List ℕ}
    (hπ : IsPermOf S π) :
    IsEvenIncreasingTree S (kappa π) ↔ IsJacobiPerm π := by
  rw [isEvenIncreasingTree_def]
  simp only [isIncreasingTree_kappa hS hπ, true_and]
  exact (isJacobiPerm_iff_kappa_allNodesEvenChildren hS hπ).symm

private theorem cons_kappaInv_perm_preOrderLabels (t : OrderedTree ℕ) :
    (t.label :: kappaInv t).Perm t.preOrderLabels := by
  induction hn : t.nodeCount using Nat.strong_induction_on generalizing t with
  | ind k ih =>
    subst hn; cases t with | node r cs => cases cs with
      | nil => simp
      | cons c rest =>
        rw [OrderedTree.label_node, kappaInv_node_cons]
        have hc := ih c.nodeCount (OrderedTree.nodeCount_child_lt List.mem_cons_self) c rfl
        have hrest := ih (OrderedTree.node r rest).nodeCount (by
          simp [OrderedTree.nodeCount_node]; have := OrderedTree.nodeCount_pos c; omega)
          (.node r rest) rfl
        rw [OrderedTree.label_node] at hrest
        have hperm1 : (r :: (kappaInv (.node r rest) ++ [c.label] ++ kappaInv c)).Perm
            ((r :: kappaInv (.node r rest)) ++ (c.label :: kappaInv c)) := by
          simp only [List.append_assoc, List.cons_append]
          exact List.Perm.cons r (List.Perm.refl _)
        have hperm2 : ((r :: kappaInv (.node r rest)) ++ (c.label :: kappaInv c)).Perm
            ((OrderedTree.node r rest).preOrderLabels ++ c.preOrderLabels) := hrest.append hc
        refine hperm1.trans (hperm2.trans ?_)
        simp only [OrderedTree.preOrderLabels_node, List.map_cons, List.flatten_cons]
        exact List.Perm.cons r List.perm_append_comm

theorem isPermOf_kappaInv {t : OrderedTree ℕ} (ht : t.IsDistinctLabels) :
    IsPermOf (t.vertexFinset.erase t.label) (kappaInv t) := by
  have hperm := cons_kappaInv_perm_preOrderLabels t
  have hnd : (t.label :: kappaInv t).Nodup := hperm.nodup_iff.mpr ht
  refine ⟨(List.nodup_cons.mp hnd).2, ?_⟩
  ext x
  simp only [List.mem_toFinset, Finset.mem_erase, OrderedTree.mem_vertexFinset_iff,
    ← hperm.mem_iff, List.mem_cons]
  exact ⟨fun hx ↦ ⟨fun h ↦ (List.nodup_cons.mp hnd).1 (h ▸ hx), Or.inr hx⟩,
    fun ⟨hne, h⟩ ↦ h.resolve_left hne⟩

private theorem isIncreasingTree_tail {S : Finset ℕ} (hS : ∀ x ∈ S, 0 < x)
    {c : OrderedTree ℕ} {rest : List (OrderedTree ℕ)}
    (ht : IsIncreasingTree S (.node 0 (c :: rest))) :
    let t1 : OrderedTree ℕ := .node 0 rest
    IsIncreasingTree (t1.vertexFinset.erase 0) t1 ∧
      ∀ x ∈ t1.vertexFinset.erase 0, 0 < x := by
  rcases ht with ⟨hd, haug, _, hv⟩
  rw [OrderedTree.isAugmentedIncreasing_iff] at haug
  have hnd := OrderedTree.isDistinctLabels_node_iff.mp hd
  have hheap := (OrderedTree.isHeapOrdered_node_iff _ _).mp haug.1
  have hsort := (OrderedTree.isChildSorted_node_iff _ _).mp haug.2
  let t1 : OrderedTree ℕ := .node 0 rest
  refine ⟨⟨?_, (OrderedTree.isAugmentedIncreasing_iff t1).mpr ⟨?_, ?_⟩, rfl,
      (Finset.insert_erase (OrderedTree.label_mem_vertexFinset t1)).symm⟩, fun x hx ↦ ?_⟩
  · rw [OrderedTree.isDistinctLabels_node_iff]
    exact ⟨fun d hd' ↦ hnd.1 d (List.mem_cons_of_mem c hd'),
      fun d hd' ↦ hnd.2.1 d (List.mem_cons_of_mem c hd'), (List.pairwise_cons.mp hnd.2.2).2⟩
  · rw [OrderedTree.isHeapOrdered_node_iff]; exact fun d hd' ↦ hheap d (List.mem_cons_of_mem c hd')
  · rw [OrderedTree.isChildSorted_node_iff]
    exact ⟨(List.pairwise_cons.mp hsort.1).2, fun d hd' ↦ hsort.2 d (List.mem_cons_of_mem c hd')⟩
  · have hmem := (Finset.mem_erase.mp hx).2
    have hmem' : x ∈ (OrderedTree.node 0 (c :: rest)).vertexFinset := by
      rw [OrderedTree.vertexFinset_node, Finset.mem_insert] at hmem ⊢
      exact hmem.elim Or.inl fun hbi ↦ Or.inr <| let ⟨d, hd', hxd⟩ := Finset.mem_biUnion.mp hbi
        Finset.mem_biUnion.mpr ⟨d, List.mem_toFinset.mpr (List.mem_cons_of_mem c
          (List.mem_toFinset.mp hd')), hxd⟩
    rw [hv] at hmem'
    exact hS x ((Finset.mem_insert.mp hmem').resolve_left (Finset.mem_erase.mp hx).1)

private theorem isIncreasingTree_child_relabel {S : Finset ℕ} (hS : ∀ x ∈ S, 0 < x)
    {c : OrderedTree ℕ} {rest : List (OrderedTree ℕ)}
    (ht : IsIncreasingTree S (.node 0 (c :: rest))) :
    let t2 : OrderedTree ℕ := .node 0 c.children
    IsIncreasingTree (t2.vertexFinset.erase 0) t2 ∧
      ∀ x ∈ t2.vertexFinset.erase 0, 0 < x := by
  rcases ht with ⟨hd, haug, _, hv⟩
  rw [OrderedTree.isAugmentedIncreasing_iff] at haug
  have hnd := OrderedTree.isDistinctLabels_node_iff.mp hd
  have hheap := (OrderedTree.isHeapOrdered_node_iff _ _).mp haug.1
  have hsort := (OrderedTree.isChildSorted_node_iff _ _).mp haug.2
  have hc_nd := hnd.2.1 c List.mem_cons_self
  have hc_heap := (hheap c List.mem_cons_self).2
  have hc_sort := hsort.2 c List.mem_cons_self
  have h0_c : ∀ d ∈ c.children, 0 ∉ d.preOrderLabels := fun d hd' hx ↦ hnd.1 c List.mem_cons_self
    (by cases c; exact OrderedTree.mem_preOrderLabels_node_iff.mpr (Or.inr ⟨d, hd', hx⟩))
  let t2 : OrderedTree ℕ := .node 0 c.children
  have hS2 : ∀ x ∈ t2.vertexFinset.erase 0, 0 < x := fun x hx ↦ by
    have hxc : x ∈ c.vertexFinset := by
      have hx1 := (Finset.mem_erase.mp hx).2
      cases c with | node cl cds =>
        rw [OrderedTree.vertexFinset_node, Finset.mem_insert] at hx1 ⊢
        exact hx1.elim (fun h ↦ absurd h (Finset.mem_erase.mp hx).1) Or.inr
    have hxS : x ∈ insert 0 S := by
      rw [← hv, OrderedTree.vertexFinset_node, Finset.mem_insert]
      exact Or.inr (Finset.mem_biUnion.mpr ⟨c, List.mem_toFinset.mpr List.mem_cons_self, hxc⟩)
    exact hS x ((Finset.mem_insert.mp hxS).resolve_left (Finset.mem_erase.mp hx).1)
  refine ⟨⟨?_, (OrderedTree.isAugmentedIncreasing_iff t2).mpr ⟨?_, ?_⟩, rfl,
      (Finset.insert_erase (OrderedTree.label_mem_vertexFinset t2)).symm⟩, hS2⟩
  · cases c with | node cl cds =>
      rw [OrderedTree.isDistinctLabels_node_iff] at hc_nd ⊢
      exact ⟨h0_c, hc_nd.2.1, hc_nd.2.2⟩
  · cases c with | node cl cds =>
      rw [OrderedTree.isHeapOrdered_node_iff] at hc_heap ⊢
      intro d hd'
      have hd0 : 0 < d.label := hS2 d.label (Finset.mem_erase.mpr
        ⟨fun h ↦ h0_c d hd' (h ▸ d.label_mem_preOrderLabels),
          OrderedTree.mem_vertexFinset_iff.mpr
            (OrderedTree.label_mem_preOrderLabels_of_mem_children (t := t2) hd')⟩)
      exact ⟨hd0, (hc_heap d hd').2⟩
  · cases c with | node cl cds =>
      rw [OrderedTree.isChildSorted_node_iff] at hc_sort ⊢; exact hc_sort

/-- Right inverse: `κ(κ⁻¹(t)) = t` for every increasing tree `t` on a set `S` of positive
integers. -/
theorem kappa_kappaInv {S : Finset ℕ} (hS : ∀ x ∈ S, 0 < x) {t : OrderedTree ℕ}
    (ht : IsIncreasingTree S t) : kappa (kappaInv t) = t := by
  induction hn : t.nodeCount using Nat.strong_induction_on generalizing S t with
  | ind k ih =>
    subst hn
    cases t with | node r cs =>
      have hl0 : r = 0 := ht.2.2.1; subst hl0
      cases cs with
      | nil => simp
      | cons c rest =>
        rw [kappaInv_node_cons]
        have ⟨hd, haug, _, _⟩ := ht
        rw [OrderedTree.isAugmentedIncreasing_iff] at haug
        have hnd := OrderedTree.isDistinctLabels_node_iff.mp hd
        have hheap := (OrderedTree.isHeapOrdered_node_iff _ _).mp haug.1
        have hsort := (OrderedTree.isChildSorted_node_iff _ _).mp haug.2
        obtain ⟨ht1, hS1⟩ := isIncreasingTree_tail hS ht
        obtain ⟨ht2, hS2⟩ := isIncreasingTree_child_relabel hS ht
        let t1 : OrderedTree ℕ := .node 0 rest
        let t2 : OrderedTree ℕ := .node 0 c.children
        have ha : ∀ a ∈ kappaInv t1, c.label < a := fun a ha ↦ by
          have ha1 := ((isPermOf_kappaInv ht1.1).mem_iff a).mp ha
          have ha2 := (Finset.mem_erase.mp ha1).2
          rw [OrderedTree.vertexFinset_node, Finset.mem_insert] at ha2
          rcases ha2 with rfl | hbi
          · exact absurd rfl (Finset.mem_erase.mp ha1).1
          · obtain ⟨d, hd', had⟩ := Finset.mem_biUnion.mp hbi
            have hdr : d ∈ rest := List.mem_toFinset.mp hd'
            exact lt_of_lt_of_le ((List.pairwise_cons.mp hsort.1).1 d.label
              (List.mem_map.mpr ⟨d, hdr, rfl⟩)) (OrderedTree.label_le_of_isHeapOrdered
                (hheap d (List.mem_cons_of_mem c hdr)).2 a
                  (OrderedTree.mem_vertexFinset_iff.mp had))
        have hb : ∀ b ∈ kappaInv c, c.label < b := fun b hb ↦ by
          have hb1 := ((isPermOf_kappaInv (hnd.2.1 c List.mem_cons_self)).mem_iff b).mp hb
          exact lt_of_le_of_ne (OrderedTree.label_le_of_isHeapOrdered
            (hheap c List.mem_cons_self).2 b (OrderedTree.mem_vertexFinset_iff.mp
              (Finset.mem_erase.mp hb1).2)) (Finset.mem_erase.mp hb1).1.symm
        have ih1 := ih t1.nodeCount (by
          simp [t1, OrderedTree.nodeCount_node]; have := OrderedTree.nodeCount_pos c; omega)
          hS1 ht1 rfl
        have ih2 := ih t2.nodeCount (by
          have hc_lt := OrderedTree.nodeCount_child_lt (l := 0) (cs := c :: rest) List.mem_cons_self
          have : t2.nodeCount = c.nodeCount := by cases c; simp [t2, OrderedTree.nodeCount_node]
          omega) hS2 ht2 rfl
        have hceq : kappaInv c = kappaInv t2 := by
          cases c with | node cl cds => exact kappaInv_label_indep cl 0 cds
        rw [kappa_split_min ha hb, ih1, hceq, ih2]
        congr 1; congr 1; cases c; rfl

/-- Bijection `κ` restricted to `{w // w ∈ jacobiPerms S} ≃ {t // IsEvenIncreasingTree S t}` for
any finite set `S` of positive integers. -/
def kappaEquivEvenIncreasingTree (S : Finset ℕ) (hS : ∀ x ∈ S, 0 < x) :
    { w : List ℕ // w ∈ jacobiPerms S } ≃ { t : OrderedTree ℕ // IsEvenIncreasingTree S t } where
  toFun w := let hw := mem_jacobiPerms_iff.mp w.2
    ⟨kappa w.1, (isEvenIncreasingTree_kappa_iff hS hw.1).mpr hw.2⟩
  invFun t :=
    let ht := t.2
    have h0S : 0 ∉ S := fun h ↦ Nat.lt_irrefl 0 (hS 0 h)
    have hperm : IsPermOf S (kappaInv t.1) := by
      have hp := isPermOf_kappaInv ht.1.1
      rwa [ht.1.2.2.1, ht.1.2.2.2, Finset.erase_insert h0S] at hp
    ⟨kappaInv t.1, mem_jacobiPerms_iff.mpr ⟨hperm, (isEvenIncreasingTree_kappa_iff hS hperm).mp
      ((kappa_kappaInv hS ht.1).symm ▸ ht)⟩⟩
  left_inv w := Subtype.ext <| kappaInv_kappa (mem_jacobiPerms_iff.mp w.2).1.1
  right_inv t := Subtype.ext <| kappa_kappaInv hS t.2.1

@[simp] theorem kappaEquivEvenIncreasingTree_apply_coe (S : Finset ℕ) (hS : ∀ x ∈ S, 0 < x)
    (w : { w : List ℕ // w ∈ jacobiPerms S }) :
    (kappaEquivEvenIncreasingTree S hS w).1 = kappa w.1 := by
  rw [kappaEquivEvenIncreasingTree]; rfl

@[simp] theorem kappaEquivEvenIncreasingTree_symm_apply_coe (S : Finset ℕ) (hS : ∀ x ∈ S, 0 < x)
    (t : { t : OrderedTree ℕ // IsEvenIncreasingTree S t }) :
    ((kappaEquivEvenIncreasingTree S hS).symm t).1 = kappaInv t.1 := by
  rw [kappaEquivEvenIncreasingTree]; rfl

private theorem preOrderLeaves_insertLeftmost_head (x : ℕ) (t : OrderedTree ℕ) :
    (preOrderLeaves (insertLeftmost x t)).head? = some x := by
  induction t with | node r cs ih => cases cs with
    | nil => simp [insertLeftmost]
    | cons c rest =>
      dsimp only [insertLeftmost]; split_ifs
      · simp
      · rw [preOrderLeaves_node_of_ne_nil _ (List.cons_ne_nil _ _), List.flatMap_cons,
          List.head?_append_of_ne_nil _ (preOrderLeaves_ne_nil _)]
        exact ih c List.mem_cons_self

private theorem preOrderLeaves_insertLeftmost_eq_cons (x : ℕ) :
    ∀ (t : OrderedTree ℕ) {y : ℕ}, t.children ≠ [] → fleaf t = some y → x < y →
      preOrderLeaves (insertLeftmost x t) = x :: preOrderLeaves t
  | .node r [], _, hcs, _, _ => absurd rfl hcs
  | .node r (c :: rest), y, _, hf, hxy => by
    dsimp only [insertLeftmost]; split_ifs with hxc
    · rw [preOrderLeaves_node_of_ne_nil _ (List.cons_ne_nil _ _),
        preOrderLeaves_node_of_ne_nil _ (List.cons_ne_nil _ _), List.flatMap_cons,
        List.flatMap_cons, preOrderLeaves_leaf, List.singleton_append]
    · rw [fleaf_def, preOrderLeaves_node_of_ne_nil _ (List.cons_ne_nil c rest),
        List.flatMap_cons, List.head?_append_of_ne_nil _ (preOrderLeaves_ne_nil c)] at hf
      have hc_ne : c.children ≠ [] := fun hce ↦ by
        cases c with | node cl cds =>
          rw [OrderedTree.children_node] at hce; subst hce
          simp only [preOrderLeaves_leaf, List.head?_cons, Option.some.injEq] at hf
          rw [OrderedTree.label_node] at hxc; omega
      rw [preOrderLeaves_node_of_ne_nil _ (List.cons_ne_nil _ _),
        preOrderLeaves_node_of_ne_nil _ (List.cons_ne_nil c rest), List.flatMap_cons,
        List.flatMap_cons, preOrderLeaves_insertLeftmost_eq_cons x c hc_ne hf hxy, List.cons_append]

private theorem idxOf_getElem_of_nodup {α : Type*} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    (i : ℕ) (hi : i < l.length) : l.idxOf l[i] = i := by
  induction i generalizing l with
  | zero => cases l <;> simp_all
  | succ j ih =>
    cases l with | nil => simp at hi | cons a as =>
      have hj : j < as.length := by simpa using hi
      have hne : a ≠ as[j] := fun h ↦ (List.nodup_cons.mp hnd).1 (h ▸ List.getElem_mem hj)
      rw [List.getElem_cons_succ, List.idxOf_cons_ne _ hne, ih (List.nodup_cons.mp hnd).2 hj]

private theorem last_lt_pen_of_isJacobiPerm {w : List ℕ} (hjac : IsJacobiPerm w)
    (hw : 2 ≤ w.length) : w[w.length - 1]'(by omega) < w[w.length - 2]'(by omega) := by
  have hdir := (isJacobiDirect_iff_isJacobiRec w).mpr hjac
  let a := w[w.length - 2]'(by omega)
  let b := w[w.length - 1]'(by omega)
  have hne : a ≠ b := fun h ↦ by have := hdir.1.getElem_inj_iff.mp h; omega
  refine lt_of_le_of_ne (Nat.le_of_not_lt fun hab ↦ ?_) hne.symm
  have hdrop : w.drop (w.idxOf a + 1) = [b] := by
    rw [idxOf_getElem_of_nodup hdir.1 (w.length - 2) (by omega),
      show w.length - 2 + 1 = w.length - 1 by omega]
    exact (List.drop_length_sub_one (List.ne_nil_of_length_pos (by omega))).trans
      (by simp [b, List.getLast_eq_getElem])
  have hr := hdir.2 a (List.getElem_mem (by omega))
  have hdec : decide (a < b) = true := decide_eq_true hab
  rw [rightLargerBlock_of_mem (List.getElem_mem (by omega)), hdrop,
    List.takeWhile_cons, hdec, List.takeWhile_nil] at hr
  simp at hr

/-- Lemma `lem-kappa`: for a finite set `S` of positive integers with `|S| ≥ 2`, `κ` induces
a bijection `J_S ≃ ET_S` sending `last(π)` to `fleaf(κ(π))` and `cpen(|S|, π)` to
`|S| + 1 - sleaf(κ(π))`. -/
theorem lem_kappa {S : Finset ℕ} (hS : ∀ x ∈ S, 0 < x) (hcard : 2 ≤ S.card)
    {w : List ℕ} (hw : w ∈ jacobiPerms S) :
    IsEvenIncreasingTree S (kappa w) ∧
      last? w = fleaf (kappa w) ∧
      cpen? S.card w = (sleaf (kappa w)).map (fun s ↦ S.card + 1 - s) := by
  have hmem := mem_jacobiPerms_iff.mp hw
  have hlen : w.length = S.card := hmem.1.length_eq
  have hw2 : 2 ≤ w.length := hlen ▸ hcard
  have hwne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
  let b := w[w.length - 1]'(by omega)
  let a := w[w.length - 2]'(by omega)
  let w' := w.dropLast
  have hw_eq : w = w' ++ [b] := by
    simpa [List.getLast_eq_getElem] using (List.dropLast_append_getLast hwne).symm
  have hlw' : w'.length = w.length - 1 := List.length_dropLast
  have hw'ne : w' ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hlast_w' : w'.getLast hw'ne = a := by
    rw [List.getLast_eq_getElem]
    simp [a, w', hlw', show w.length - 1 - 1 = w.length - 2 by omega]
  have hw'_eq : w' = w'.dropLast ++ [a] := by
    simpa [hlast_w'] using (List.dropLast_append_getLast hw'ne).symm
  have hf_w' : fleaf (kappa w') = some a := by
    rw [hw'_eq, kappa_append_singleton, fleaf_def]
    exact preOrderLeaves_insertLeftmost_head _ _
  have hleaves : preOrderLeaves (kappa w) = b :: preOrderLeaves (kappa w') := by
    rw [hw_eq, kappa_append_singleton]
    refine preOrderLeaves_insertLeftmost_eq_cons _ (kappa w') ?_ hf_w'
      (last_lt_pen_of_isJacobiPerm hmem.2 hw2)
    rw [hw'_eq, kappa_append_singleton]; exact children_insertLeftmost_ne_nil _ _
  have hf_w : fleaf (kappa w) = some b := by rw [fleaf_def, hleaves]; rfl
  have hs_w : sleaf (kappa w) = some a := by
    rw [sleaf_def, hleaves, List.getElem?_cons_succ, ← List.head?_eq_getElem?]
    exact hf_w'
  refine ⟨(isEvenIncreasingTree_kappa_iff hS hmem.1).mpr hmem.2, ?_, ?_⟩
  · rw [hf_w, last?_def, List.getLast?_eq_some_getLast hwne, List.getLast_eq_getElem]
  · simp only [hs_w, Option.map_some, cpen?_def, hw2, ↓reduceDIte, cpen_def]; rfl

theorem lem_kappa_posRange {n : ℕ} (hn : 2 ≤ n) {w : List ℕ} (hw : w ∈ jacobiPermsN n)
    (hw2 : 2 ≤ w.length) :
    cpen n w hw2 = n + 1 - (sleaf (kappa w)).getD 0 := by
  have hw' : w ∈ jacobiPerms (posRange n) := by rwa [← jacobiPermsN_def]
  have hkap := (lem_kappa (S := posRange n) (fun _ hx ↦ (mem_posRange_iff.mp hx).1)
    (by rw [card_posRange]; exact hn) hw').2.2
  simp only [card_posRange, cpen?_def, hw2, ↓reduceDIte] at hkap
  cases hs : sleaf (kappa w) with
  | none => simp [hs] at hkap
  | some s => simp only [hs, Option.map_some, Option.some.injEq] at hkap; simp [hkap]

end KappaBijection

/-! ### 3. KPP Encoding `Z_n` and `ω` (`lem-omega`) -/

section ZSeqAndOmega

/-- Predicate characterizing KPP sequences `z ∈ Z_n`: length `n`, bounds `1 ≤ z_i ≤ n + 1 - i`,
and alternating inequalities `z_1 ≤ z_2 > z_3 ≤ z_4 > ⋯`. -/
@[expose] def IsZSeq (n : ℕ) (z : List ℕ) : Prop :=
  ∃ hlen : z.length = n,
    (∀ i : Fin n, 1 ≤ z[i.val]'(hlen ▸ i.isLt) ∧
      z[i.val]'(hlen ▸ i.isLt) ≤ n + 1 - (i.val + 1)) ∧
    ∀ i : ℕ, (hi : i + 1 < n) →
      if Even i then z[i]'(hlen ▸ by omega) ≤ z[i + 1]'(hlen ▸ by omega)
      else z[i + 1]'(hlen ▸ by omega) < z[i]'(hlen ▸ by omega)

theorem isZSeq_def (n : ℕ) (z : List ℕ) :
    IsZSeq n z ↔
      ∃ hlen : z.length = n,
        (∀ i : Fin n, 1 ≤ z[i.val]'(hlen ▸ i.isLt) ∧
          z[i.val]'(hlen ▸ i.isLt) ≤ n + 1 - (i.val + 1)) ∧
        ∀ i : ℕ, (hi : i + 1 < n) →
          if Even i then z[i]'(hlen ▸ by omega) ≤ z[i + 1]'(hlen ▸ by omega)
          else z[i + 1]'(hlen ▸ by omega) < z[i]'(hlen ▸ by omega) := Iff.rfl

instance instDecidablePredIsZSeq (n : ℕ) : DecidablePred (IsZSeq n) := fun z ↦
  if hlen : z.length = n then
    decidable_of_iff
      ((∀ i : Fin n, 1 ≤ z[i.val]'(by have := i.isLt; omega) ∧
          z[i.val]'(by have := i.isLt; omega) ≤ n + 1 - (i.val + 1)) ∧
        ∀ i : Fin (n - 1),
          if Even i.val then
            z[i.val]'(by have := i.isLt; omega) ≤ z[i.val + 1]'(by have := i.isLt; omega)
          else
            z[i.val + 1]'(by have := i.isLt; omega) < z[i.val]'(by have := i.isLt; omega))
      (by rw [isZSeq_def]
          exact ⟨fun ⟨hb, ha⟩ ↦ ⟨hlen, hb, fun i hi ↦ ha ⟨i, by omega⟩⟩,
            fun ⟨_, hb, ha⟩ ↦ ⟨hb, fun i ↦ ha i.val (by omega)⟩⟩)
  else isFalse fun ⟨h, _⟩ ↦ hlen h

/-- Finset of sequences of length `n` satisfying `1 ≤ z_i ≤ n + 1 - i`. -/
def zBoundsList : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | k + 1 => (Finset.Icc 1 (k + 1)).biUnion fun a ↦ (zBoundsList k).image (a :: ·)

private theorem mem_zBoundsList_iff : ∀ (n : ℕ) (z : List ℕ),
    z ∈ zBoundsList n ↔
      ∃ hlen : z.length = n, ∀ i : Fin n,
        1 ≤ z[i.val]'(hlen ▸ i.isLt) ∧ z[i.val]'(hlen ▸ i.isLt) ≤ n + 1 - (i.val + 1)
  | 0, z => by
    simp only [zBoundsList, Finset.mem_singleton]
    exact ⟨fun h ↦ ⟨by simp [h], fun i ↦ Fin.elim0 i⟩, fun ⟨h, _⟩ ↦ List.eq_nil_of_length_eq_zero h⟩
  | k + 1, z => by
    simp only [zBoundsList, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨a, ha, t, ht, rfl⟩
      obtain ⟨htlen, htb⟩ := (mem_zBoundsList_iff k t).mp ht
      refine ⟨by simp [htlen], Fin.cases ?_ fun m ↦ ?_⟩
      · simpa using ha
      · simpa using htb m
    · rintro ⟨hzlen, hzb⟩
      cases z with | nil => simp at hzlen | cons a t =>
        have htlen : t.length = k := by simpa using hzlen
        refine ⟨a, by simpa using hzb 0, t, (mem_zBoundsList_iff k t).mpr ⟨htlen, fun i ↦ ?_⟩, rfl⟩
        simpa using hzb i.succ

/-- Finset of all KPP sequences `z ∈ Z_n`. -/
def zSeqFinset (n : ℕ) : Finset (List ℕ) := (zBoundsList n).filter (IsZSeq n)

theorem zSeqFinset_def (n : ℕ) : zSeqFinset n = (zBoundsList n).filter (IsZSeq n) := by
  rw [zSeqFinset]

@[simp, grind =] theorem mem_zSeqFinset_iff {n : ℕ} {z : List ℕ} :
    z ∈ zSeqFinset n ↔ IsZSeq n z := by
  rw [zSeqFinset_def, Finset.mem_filter, mem_zBoundsList_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h.1, h.2.1⟩, h⟩⟩

/-- KPP encoding `ω : Alt_n → Z_n` recording at index `i` the count `1 + |{j > i | σ_j < σ_i}|`. -/
@[expose] def omega : List ℕ → List ℕ
  | [] => []
  | x :: xs => (1 + xs.countP (fun y ↦ decide (y < x))) :: omega xs

@[simp, grind =] theorem omega_nil : omega [] = [] := rfl
@[simp, grind =] theorem omega_cons (x : ℕ) (xs : List ℕ) :
    omega (x :: xs) = (1 + xs.countP (fun y ↦ decide (y < x))) :: omega xs := rfl

@[simp, grind =] theorem length_omega (σ : List ℕ) : (omega σ).length = σ.length := by
  induction σ with | nil => rfl | cons x xs ih => simp [ih]

theorem omega_drop (σ : List ℕ) (i : ℕ) : (omega σ).drop i = omega (σ.drop i) := by
  induction i generalizing σ with
  | zero => simp
  | succ j ih => cases σ with | nil => simp | cons x xs => simp [ih xs]

theorem getElem_omega (σ : List ℕ) (i : ℕ) (hi : i < σ.length) :
    (omega σ)[i]'(by rw [length_omega]; exact hi) =
      1 + (σ.drop (i + 1)).countP (fun y ↦ decide (y < σ[i])) := by
  induction i generalizing σ with
  | zero => cases σ with | nil => simp at hi | cons x xs => simp
  | succ j ih =>
    cases σ with | nil => simp at hi | cons x xs =>
      simpa using ih xs (by simpa using hi)

/-- Inverse KPP encoding `ω⁻¹ : Z_n → Alt_n` picking `z_i`-th smallest unused label from `1..n`. -/
@[expose] def omegaInvAux : List ℕ → List ℕ → List ℕ
  | _, [] => []
  | u, k :: zs =>
    let x := u[k - 1]?.getD 0
    x :: omegaInvAux (u.erase x) zs

/-- Inverse of `ω` specialized to `{1, ..., n}`. -/
@[expose] def omegaInv (n : ℕ) (z : List ℕ) : List ℕ :=
  omegaInvAux (List.range' 1 n) z

theorem omegaInv_def (n : ℕ) (z : List ℕ) :
    omegaInv n z = omegaInvAux (List.range' 1 n) z := rfl

private theorem countP_lt_eq_idxOf_of_pairwise {u : List ℕ} (hu : u.Pairwise (· < ·))
    {x : ℕ} (hx : x ∈ u) : u.countP (fun y ↦ decide (y < x)) = u.idxOf x := by
  induction u with | nil => simp at hx | cons a as ih =>
    have hpw := List.pairwise_cons.mp hu
    rcases List.mem_cons.mp hx with rfl | has
    · have h0 : as.countP (fun y ↦ decide (y < x)) = 0 :=
        List.countP_eq_zero.mpr fun y hy ↦ by simp [Nat.not_lt.mpr (hpw.1 y hy).le]
      simp [h0]
    · have hax : a < x := hpw.1 x has
      rw [List.countP_cons, decide_eq_true hax, List.idxOf_cons_ne _ (ne_of_lt hax)]
      simp [ih hpw.2 has]

private theorem countP_lt_erase_eq_idxOf_of_pairwise {u : List ℕ} (hu : u.Pairwise (· < ·))
    {x : ℕ} (hx : x ∈ u) : (u.erase x).countP (fun y ↦ decide (y < x)) = u.idxOf x := by
  have hp := List.perm_cons_erase hx
  rw [← countP_lt_eq_idxOf_of_pairwise hu hx, hp.countP_eq, List.countP_cons]
  simp

private theorem omegaInvAux_omega :
    ∀ (σ u : List ℕ), u.Pairwise (· < ·) → IsPermOf u.toFinset σ →
      omegaInvAux u (omega σ) = σ
  | [], _, _, _ => rfl
  | x :: xs, u, hu, hσ => by
    have hx_u : x ∈ u := List.mem_toFinset.mp ((hσ.mem_iff x).mp List.mem_cons_self)
    have hnd_xs := (List.nodup_cons.mp hσ.1).2
    have hperm_xs : xs.Perm (u.erase x) := by
      refine (List.perm_ext_iff_of_nodup hnd_xs (hu.nodup.erase x)).mpr fun y ↦ ?_
      rw [hu.nodup.mem_erase_iff]
      have hy := hσ.mem_iff y; simp only [List.mem_cons, List.mem_toFinset] at hy
      exact ⟨fun hyx ↦ ⟨fun h ↦ (List.nodup_cons.mp hσ.1).1 (h ▸ hyx), hy.mp (Or.inr hyx)⟩,
        fun ⟨hne, hyu⟩ ↦ (hy.mpr hyu).resolve_left hne⟩
    have hcnt : xs.countP (fun y ↦ decide (y < x)) = u.idxOf x := by
      rw [hperm_xs.countP_eq, countP_lt_erase_eq_idxOf_of_pairwise hu hx_u]
    have hget : u[(1 + u.idxOf x) - 1]?.getD 0 = x := by
      rw [Nat.add_sub_cancel_left, List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr hx_u),
        Option.getD_some, List.getElem_idxOf]
    simp only [omega_cons, omegaInvAux, hcnt, hget]
    exact congrArg (x :: ·) (omegaInvAux_omega xs (u.erase x) (hu.sublist List.erase_sublist)
      ⟨hnd_xs, by ext y; simp [hperm_xs.mem_iff]⟩)

private theorem isPermOf_and_omega_omegaInvAux :
    ∀ (z u : List ℕ), u.Pairwise (· < ·) → z.length = u.length →
      (∀ i : Fin z.length, 1 ≤ z[i.val] ∧ z[i.val] ≤ z.length - i.val) →
      IsPermOf u.toFinset (omegaInvAux u z) ∧ omega (omegaInvAux u z) = z
  | [], u, _, hlen, _ => by
    have hu : u = [] := List.eq_nil_of_length_eq_zero hlen.symm; subst hu; simp [omegaInvAux]
  | k :: zs, u, hu, hlen, hzb => by
    have hk := hzb ⟨0, Nat.succ_pos zs.length⟩
    simp only [List.length_cons, Nat.sub_zero, List.getElem_cons_zero] at hk
    have hulen : u.length = zs.length + 1 := by simpa using hlen.symm
    have hlt : k - 1 < u.length := by omega
    let x := u[k - 1]
    have hx_u : x ∈ u := List.getElem_mem hlt
    have hx_get : u[k - 1]?.getD 0 = x := by rw [List.getElem?_eq_getElem hlt, Option.getD_some]
    have hu_er_len : (u.erase x).length = zs.length := by
      rw [List.length_erase_of_mem hx_u]; omega
    have hzb' : ∀ i : Fin zs.length, 1 ≤ zs[i.val] ∧ zs[i.val] ≤ zs.length - i.val := fun i ↦ by
      have h := hzb i.succ; simp only [Fin.val_succ, List.getElem_cons_succ, List.length_cons] at h
      exact ⟨h.1, by omega⟩
    have ih := isPermOf_and_omega_omegaInvAux zs (u.erase x) (hu.sublist List.erase_sublist)
      hu_er_len.symm hzb'
    have hperm_er : (omegaInvAux (u.erase x) zs).Perm (u.erase x) :=
      (List.perm_ext_iff_of_nodup ih.1.1 (hu.nodup.erase x)).mpr fun y ↦ by
        rw [← List.mem_toFinset, ih.1.2, List.mem_toFinset]
    have hx_not : x ∉ omegaInvAux (u.erase x) zs := fun hm ↦
      (hu.nodup.mem_erase_iff.mp (hperm_er.mem_iff.mp hm)).1 rfl
    refine ⟨?_, ?_⟩
    · simp only [omegaInvAux, hx_get]
      refine ⟨List.nodup_cons.mpr ⟨hx_not, ih.1.1⟩, ?_⟩
      ext y; simp only [List.mem_toFinset, List.mem_cons, (ih.1.mem_iff y), hu.nodup.mem_erase_iff]
      exact ⟨by rintro (rfl | ⟨_, hy⟩); exacts [hx_u, hy],
        fun hy ↦ by by_cases hyx : y = x; exacts [Or.inl hyx, Or.inr ⟨hyx, hy⟩]⟩
    · simp only [omegaInvAux, hx_get, omega_cons, ih.2, List.cons.injEq, and_true]
      rw [hperm_er.countP_eq, countP_lt_erase_eq_idxOf_of_pairwise hu hx_u,
        show x = u[k - 1] from rfl, idxOf_getElem_of_nodup hu.nodup (k - 1) hlt]
      omega

private theorem omega_step_le_iff {a b : ℕ} {rest : List ℕ} (hab : a ≠ b) :
    (b :: rest).countP (fun y ↦ decide (y < a)) ≤ rest.countP (fun y ↦ decide (y < b)) ↔ a < b := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · simp only [List.countP_cons, decide_eq_false (Nat.not_lt.mpr hlt.le), Bool.false_eq_true,
      ↓reduceIte, Nat.add_zero]
    exact ⟨fun _ ↦ hlt, fun _ ↦ List.countP_mono_left fun y _ hy ↦
      decide_eq_true ((decide_eq_true_eq.mp hy).trans hlt)⟩
  · have hmono : rest.countP (fun y ↦ decide (y < b)) ≤ rest.countP (fun y ↦ decide (y < a)) :=
      List.countP_mono_left fun y _ hy ↦ decide_eq_true ((decide_eq_true_eq.mp hy).trans hgt)
    simp only [List.countP_cons, decide_eq_true hgt, ↓reduceIte]
    omega

private theorem omega_step_lt_iff {a b : ℕ} {rest : List ℕ} (hab : a ≠ b) :
    rest.countP (fun y ↦ decide (y < b)) < (b :: rest).countP (fun y ↦ decide (y < a)) ↔ b < a := by
  rw [← not_le, omega_step_le_iff hab, not_lt]
  exact ⟨fun h ↦ lt_of_le_of_ne h hab.symm, le_of_lt⟩

theorem isAltWord_iff_isZSeq_omega {n : ℕ} {σ : List ℕ} (hnd : σ.Nodup) (hlen : σ.length = n) :
    IsAltWord σ ↔ IsZSeq n (omega σ) := by
  rw [isAltWord_def, isZSeq_def]
  have hlen_om : (omega σ).length = n := by rw [length_omega, hlen]
  have hbounds : ∀ i : Fin n, 1 ≤ (omega σ)[i.val]'(hlen_om ▸ i.isLt) ∧
      (omega σ)[i.val]'(hlen_om ▸ i.isLt) ≤ n + 1 - (i.val + 1) := fun i ↦ by
    rw [getElem_omega σ i.val (hlen ▸ i.isLt)]
    have hle : (σ.drop (i.val + 1)).countP (fun y ↦ decide (y < σ[i.val])) ≤
        (σ.drop (i.val + 1)).length := List.countP_le_length
    have hld : (σ.drop (i.val + 1)).length = n - (i.val + 1) := by rw [List.length_drop, hlen]
    omega
  have hstep : ∀ i : ℕ, (hi : i + 1 < n) →
      (if Even i then σ[i]'(by omega) < σ[i + 1]'(by omega)
        else σ[i + 1]'(by omega) < σ[i]'(by omega)) ↔
      (if Even i then (omega σ)[i]'(hlen_om ▸ by omega) ≤ (omega σ)[i + 1]'(hlen_om ▸ by omega)
        else (omega σ)[i + 1]'(hlen_om ▸ by omega) < (omega σ)[i]'(hlen_om ▸ by omega)) := by
    intro i hi
    have hne : σ[i]'(by omega) ≠ σ[i + 1]'(by omega) := fun e ↦ by
      have := hnd.getElem_inj_iff.mp e; omega
    have h0 : (omega σ)[i]'(hlen_om ▸ by omega) =
        1 + (σ[i + 1]'(by omega) :: σ.drop (i + 2)).countP
          (fun y ↦ decide (y < σ[i]'(by omega))) := by
      rw [getElem_omega σ i (by omega), List.cons_getElem_drop_succ (h := by omega)]
    have h1 : (omega σ)[i + 1]'(hlen_om ▸ by omega) =
        1 + (σ.drop (i + 2)).countP (fun y ↦ decide (y < σ[i + 1]'(by omega))) :=
      getElem_omega σ (i + 1) (by omega)
    rw [h0, h1]
    by_cases hev : Even i <;> simp only [hev, ↓reduceIte]
    · simp only [Nat.add_le_add_iff_left]; exact (omega_step_le_iff hne).symm
    · simp only [Nat.add_lt_add_iff_left]; exact (omega_step_lt_iff hne).symm
  exact ⟨fun halt ↦ ⟨hlen_om, hbounds, fun i hi ↦ (hstep i hi).mp (halt i (hlen ▸ hi))⟩,
    fun ⟨_, _, hz⟩ i hi ↦ (hstep i (hlen ▸ hi)).mpr (hz i (hlen ▸ hi))⟩

private theorem pairwise_lt_range' (a n : ℕ) : (List.range' a n).Pairwise (· < ·) := by
  induction n generalizing a with
  | zero => simp
  | succ m ih =>
    rw [List.range'_succ, List.pairwise_cons]
    exact ⟨fun y hy ↦ by simp only [List.mem_range'] at hy; omega, ih (a + 1)⟩

private theorem toFinset_range'_one (n : ℕ) : (List.range' 1 n).toFinset = posRange n := by
  ext x; simp [List.mem_range'_1, mem_posRange_iff]; omega

private theorem omegaInv_range'_props {n : ℕ} {z : List ℕ} (hz : IsZSeq n z) :
    IsPermOf (posRange n) (omegaInv n z) ∧ omega (omegaInv n z) = z := by
  have hlen : z.length = (List.range' 1 n).length := by rw [hz.1, List.length_range']
  have hbounds : ∀ i : Fin z.length, 1 ≤ z[i.val] ∧ z[i.val] ≤ z.length - i.val := fun i ↦ by
    have hzlen := hz.1
    have hi : i.val < n := by omega
    have hb := hz.2.1 ⟨i.val, hi⟩; dsimp only at hb
    exact ⟨hb.1, by omega⟩
  have hres := isPermOf_and_omega_omegaInvAux z (List.range' 1 n) (pairwise_lt_range' 1 n)
    hlen hbounds
  rw [omegaInv_def, ← toFinset_range'_one n]; exact hres

/-- Explicit bijection `ω : altPerms n ≃ zSeqFinset n`. -/
def omegaEquivZSeq (n : ℕ) :
    { σ : List ℕ // σ ∈ altPerms n } ≃ { z : List ℕ // z ∈ zSeqFinset n } where
  toFun σ := let hσ := mem_altPerms_iff.mp σ.2
    ⟨omega σ.1, mem_zSeqFinset_iff.mpr ((isAltWord_iff_isZSeq_omega hσ.1.1
      (by rw [hσ.1.length_eq, card_posRange])).mp hσ.2)⟩
  invFun z :=
    let hz := mem_zSeqFinset_iff.mp z.2
    have hres := omegaInv_range'_props hz
    ⟨omegaInv n z.1, mem_altPerms_iff.mpr ⟨hres.1, (isAltWord_iff_isZSeq_omega hres.1.1
      (by rw [hres.1.length_eq, card_posRange])).mpr (by rw [hres.2]; exact hz)⟩⟩
  left_inv σ := Subtype.ext <| omegaInvAux_omega σ.1 (List.range' 1 n) (pairwise_lt_range' 1 n)
    (by rw [toFinset_range'_one n]; exact (mem_altPerms_iff.mp σ.2).1)
  right_inv z := Subtype.ext <| (omegaInv_range'_props (mem_zSeqFinset_iff.mp z.2)).2

@[simp] theorem omegaEquivZSeq_apply_coe (n : ℕ) (σ : { σ : List ℕ // σ ∈ altPerms n }) :
    (omegaEquivZSeq n σ).1 = omega σ.1 := by rw [omegaEquivZSeq]; rfl

@[simp] theorem omegaEquivZSeq_symm_apply_coe (n : ℕ) (z : { z : List ℕ // z ∈ zSeqFinset n }) :
    ((omegaEquivZSeq n).symm z).1 = omegaInv n z.1 := by rw [omegaEquivZSeq]; rfl

private theorem perm_range'_one_of_isPermOf {n : ℕ} {σ : List ℕ} (hσ : IsPermOf (posRange n) σ) :
    σ.Perm (List.range' 1 n) :=
  (List.perm_ext_iff_of_nodup hσ.1 List.nodup_range').mpr fun x ↦ by
    rw [hσ.mem_iff, mem_posRange_iff, List.mem_range'_1]; omega

private theorem perm_erase_of_cons_perm {x : ℕ} {l r : List ℕ} (hnd : (x :: l).Nodup)
    (hr : r.Nodup) (hp : (x :: l).Perm r) : l.Perm (r.erase x) :=
  (List.perm_ext_iff_of_nodup (List.nodup_cons.mp hnd).2 (hr.erase x)).mpr fun y ↦ by
    rw [hr.mem_erase_iff, ← hp.mem_iff, List.mem_cons]
    exact ⟨fun hy ↦ ⟨fun h ↦ (List.nodup_cons.mp hnd).1 (h ▸ hy), Or.inr hy⟩,
      fun ⟨hne, h⟩ ↦ h.resolve_left hne⟩

private theorem countP_lt_range'_erase {n a : ℕ} (ha : a ∈ posRange n) :
    ((List.range' 1 n).erase a).countP (fun y ↦ decide (y < a)) = a - 1 := by
  have ha_bounds := mem_posRange_iff.mp ha
  have ha_in : a ∈ List.range' 1 n := by rw [List.mem_range'_1]; omega
  rw [countP_lt_erase_eq_idxOf_of_pairwise (pairwise_lt_range' 1 n) ha_in]
  have hpos : a - 1 < (List.range' 1 n).length := by rw [List.length_range']; omega
  have hget : (List.range' 1 n)[a - 1]'hpos = a := by rw [List.getElem_range']; omega
  conv_lhs => rw [← hget]
  exact idxOf_getElem_of_nodup List.nodup_range' (a - 1) hpos

/-- Lemma `lem-omega`: for `n ≥ 2` and `σ ∈ Alt_n`, `ω(σ) ∈ Z_n` satisfies
`(ω(σ))[0] = σ[0]` and `(ω(σ))[1] = σ[1] - 1`. -/
theorem lem_omega {n : ℕ} (hn : 2 ≤ n) {σ : List ℕ} (hσ : σ ∈ altPerms n) :
    IsZSeq n (omega σ) ∧
      ∃ (hσlen : 2 ≤ σ.length) (hzlen : 2 ≤ (omega σ).length),
        (omega σ)[0] = σ[0] ∧ (omega σ)[1] = σ[1] - 1 := by
  have hm := mem_altPerms_iff.mp hσ
  have hlen : σ.length = n := by rw [hm.1.length_eq, card_posRange]
  have hσ2 : 2 ≤ σ.length := hlen ▸ hn
  have hz2 : 2 ≤ (omega σ).length := by rw [length_omega]; exact hσ2
  refine ⟨(isAltWord_iff_isZSeq_omega hm.1.1 hlen).mp hm.2, hσ2, hz2, ?_⟩
  rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega : 0 < σ.length))
    with ⟨a, r1, ha⟩
  have hr1_ne : r1 ≠ [] := fun h ↦ by rw [ha, h] at hσ2; simp at hσ2
  rcases List.exists_cons_of_ne_nil hr1_ne with ⟨b, r2, hb⟩
  have hab : σ = a :: b :: r2 := ha.trans (congrArg (a :: ·) hb)
  have hperm := perm_range'_one_of_isPermOf hm.1
  have ha_mem : a ∈ posRange n := (hm.1.mem_iff a).mp (by rw [hab]; simp)
  have hb_mem : b ∈ posRange n := (hm.1.mem_iff b).mp (by rw [hab]; simp)
  have hnd : (a :: b :: r2).Nodup := hab ▸ hm.1.1
  have hlt_ab : a < b := by
    have h := hm.2 0 (by omega); simp only [Even.zero, ↓reduceIte, hab] at h; exact h
  have hp1 : (b :: r2).Perm ((List.range' 1 n).erase a) :=
    perm_erase_of_cons_perm hnd List.nodup_range' (hab ▸ hperm)
  have hp2 : (a :: r2).Perm ((List.range' 1 n).erase b) :=
    perm_erase_of_cons_perm ((List.Perm.swap a b r2).nodup_iff.mpr hnd) List.nodup_range'
      ((List.Perm.swap a b r2).trans (hab ▸ hperm))
  have hcnt1 : (b :: r2).countP (fun y ↦ decide (y < a)) = a - 1 := by
    rw [hp1.countP_eq, countP_lt_range'_erase ha_mem]
  have hcnt2 : (a :: r2).countP (fun y ↦ decide (y < b)) = b - 1 := by
    rw [hp2.countP_eq, countP_lt_range'_erase hb_mem]
  simp only [List.countP_cons, decide_eq_true hlt_ab, ↓reduceIte] at hcnt2
  have ha1 : 1 ≤ a := (mem_posRange_iff.mp ha_mem).1
  simp only [hab, omega_cons, List.getElem_cons_zero, List.getElem_cons_succ, hcnt1]
  exact ⟨by omega, by omega⟩

/-- Fig. 2 concrete check: `ω(2 5 4 9 3 7 1 11 8 10 6) = (2, 4, 3, 6, 2, 3, 1, 4, 2, 2, 1)`. -/
theorem fig2_omega_example :
    omega [2, 5, 4, 9, 3, 7, 1, 11, 8, 10, 6] = [2, 4, 3, 6, 2, 3, 1, 4, 2, 2, 1] ∧
      omegaInv 11 [2, 4, 3, 6, 2, 3, 1, 4, 2, 2, 1] = [2, 5, 4, 9, 3, 7, 1, 11, 8, 10, 6] := by
  decide

end ZSeqAndOmega

end Papers.arxiv_2608_11771
