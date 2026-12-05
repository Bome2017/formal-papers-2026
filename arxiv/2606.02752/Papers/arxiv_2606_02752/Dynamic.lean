module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo V. L. Barboza, Robert Sabourin,
   Rafael M. O. Cruz, "Online K-d tree for approximate neighborhood search in data streams",
   arXiv:2606.02752, https://arxiv.org/abs/2606.02752. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2606_02752.KDTree
import Mathlib.Tactic.Linarith

/-!
# Dynamic Operations, Lazy Deletion, and Periodic Rebuilds

Formalizes the dynamic streaming operations (insertion, lazy deletion, and the two periodic
rebuild criteria) from Section 3 of Barboza, Sabourin, and Cruz, *Online K-d tree for approximate
neighborhood search in data streams* (`arXiv:2606.02752`, `main.tex:202-233, 404, 500`).

## Main definitions

* `KDTree.insert`, `KDTree.insertM`, `KDTree.insertSteps`: classic K-d tree insertion with
  `Cslib.Algorithms.Lean.TimeM ℕ` comparison accounting (`main.tex:202`).
* `KDTree.lazyDelete`, `KDTree.lazyDeleteM`, `KDTree.lazyDeleteSteps`: lazy deletion flagging a
  matching active node as inactive without changing tree structure (`main.tex:204`).
* `OnlineKDTree`: dynamic online K-d tree state carrying the underlying `KDTree`, construction
  size `initialSize`, growth threshold `γ`, and deleted-proportion threshold `β`
  (`main.tex:226-233`).
* `OnlineKDTree.shouldRebuildSize`, `OnlineKDTree.shouldRebuildDeleted`: the two rebuild triggers
  (`main.tex:228-231`).
* `OnlineKDTree.rebuild`, `OnlineKDTree.onlineInsert`, `OnlineKDTree.onlineDelete`,
  `OnlineKDTree.WellFormed`: dynamic stream updates and state invariant.
* `OnlineKDTree.potential`: linear potential function certifying constant amortized rebuild work.

## Main results

* `KDTree.isValid_insert`, `KDTree.hasCyclicSplits_insert`, `KDTree.insertSteps_le_height`:
  insertion preserves K-d invariants and cyclic splits in at most `height` comparisons
  (`O(log n)` on balanced trees, `main.tex:202`).
* `KDTree.isValid_lazyDelete`, `KDTree.height_lazyDelete`,
  `KDTree.activeMultiset_lazyDelete_add_of_mem`, `KDTree.lazyDeleteSteps_le_height`: lazy deletion
  preserves K-d invariants and exact topology while removing one copy of any active target in at
  most `height` comparisons (`main.tex:204`).
* `OnlineKDTree.wellFormed_onlineInsert`, `OnlineKDTree.wellFormed_onlineDelete`: both dynamic
  updates preserve `OnlineKDTree.WellFormed` and the exact active multiset.
* `OnlineKDTree.size_le_inv_one_sub_beta_mul_activeSize`, `OnlineKDTree.size_bound_paper_beta`:
  memory-overhead bound `size ≤ (1 - β)⁻¹ * activeSize` (`7 * size ≤ 10 * activeSize` for
  `β = 0.3`, `main.tex:233, 404`).
* `OnlineKDTree.amortized_onlineInsert`, `OnlineKDTree.amortized_onlineDelete`: constant
  amortized rebuild node-work per dynamic update.
* `OnlineKDTree.exists_unbalanced_wellFormed_between_rebuilds`: adversarial insertions between
  rebuilds can increase height linearly even under `γ = 2, β = 0.3`, clarifying why the rebuild
  rules act as a balance heuristic (`main.tex:233, 500`).
-/

public section

namespace Papers.arxiv_2606_02752

open Cslib.Algorithms.Lean

namespace KDTree

variable {d : ℕ} {α : Type*}

/-! ### Insertion (`main.tex:202`) -/

/-- Insert an instance `x` into a K-d tree by descending according to each node's split
dimension `s` (`x[s] < I_t[s]` goes left, `x[s] ≥ I_t[s]` goes right) and inserting an active leaf
with cyclic split dimension `depth % d` (`main.tex:202`). -/
noncomputable def insert [NeZero d] (x : Instance d α) : KDTree d α → (depth : ℕ := 0) → KDTree d α
  | .empty, depth => .node x ⟨depth % d, Nat.mod_lt depth (NeZero.pos d)⟩ true .empty .empty
  | .node inst s act l r, depth =>
      @ite _ (x.features s < inst.features s) (Classical.propDecidable _)
        (.node inst s act (insert x l (depth + 1)) r)
        (.node inst s act l (insert x r (depth + 1)))

/-- Number of node comparisons performed by `KDTree.insert`. -/
noncomputable def insertSteps (x : Instance d α) : KDTree d α → ℕ
  | .empty => 0
  | .node inst s _ l r =>
      1 + @ite _ (x.features s < inst.features s) (Classical.propDecidable _)
        (insertSteps x l) (insertSteps x r)

/-- Monadic insertion instrumented with `Cslib.Algorithms.Lean.TimeM ℕ` counting node comparisons
(`main.tex:202`). -/
noncomputable def insertM [NeZero d] (x : Instance d α) :
    KDTree d α → (depth : ℕ := 0) → TimeM ℕ (KDTree d α)
  | .empty, depth =>
      pure (.node x ⟨depth % d, Nat.mod_lt depth (NeZero.pos d)⟩ true .empty .empty)
  | .node inst s act l r, depth => do
      TimeM.tick 1
      if @decide (x.features s < inst.features s) (Classical.propDecidable _) then
        let l' ← insertM x l (depth + 1)
        pure (.node inst s act l' r)
      else
        let r' ← insertM x r (depth + 1)
        pure (.node inst s act l r')

/-- `insert` on an empty tree creates an active singleton leaf. -/
@[simp]
theorem insert_empty [NeZero d] (x : Instance d α) (depth : ℕ) :
    insert x (.empty : KDTree d α) depth =
      .node x ⟨depth % d, Nat.mod_lt depth (NeZero.pos d)⟩ true .empty .empty := by
  rfl

/-- `insertM` returns the exact tree produced by `insert`. -/
theorem insertM_ret [NeZero d] (x : Instance d α) (t : KDTree d α) (depth : ℕ) :
    (insertM x t depth).ret = insert x t depth := by
  induction t generalizing depth with
  | empty =>
    unfold insertM insert
    simp
  | node inst s act l r ihl ihr =>
    unfold insertM insert
    by_cases h : x.features s < inst.features s
    · simp [h, ihl (depth + 1)]
    · simp [h, ihr (depth + 1)]

/-- `insertM` incurs exact comparison time `insertSteps x t`. -/
theorem insertM_time [NeZero d] (x : Instance d α) (t : KDTree d α) (depth : ℕ) :
    (insertM x t depth).time = insertSteps x t := by
  induction t generalizing depth with
  | empty =>
    unfold insertM insertSteps
    simp
  | node inst s act l r ihl ihr =>
    unfold insertM insertSteps
    by_cases h : x.features s < inst.features s
    · simp [h, ihl (depth + 1)]
    · simp [h, ihr (depth + 1)]

/-- Insertion adds `x` to `toMultiset`. -/
theorem toMultiset_insert [NeZero d] (x : Instance d α) (t : KDTree d α) (depth : ℕ) :
    (insert x t depth).toMultiset = x ::ₘ t.toMultiset := by
  induction t generalizing depth with
  | empty =>
    simp [insert]
  | node inst s act l r ihl ihr =>
    unfold insert
    by_cases h : x.features s < inst.features s
    · simp only [h, ↓reduceIte, toMultiset_node, ihl (depth + 1), Multiset.cons_add]
      exact Multiset.cons_swap inst x _
    · simp only [h, ↓reduceIte, toMultiset_node, ihr (depth + 1), Multiset.add_cons]
      exact Multiset.cons_swap inst x _

/-- Insertion adds `x` to `activeMultiset`. -/
theorem activeMultiset_insert [NeZero d] (x : Instance d α) (t : KDTree d α) (depth : ℕ) :
    (insert x t depth).activeMultiset = x ::ₘ t.activeMultiset := by
  induction t generalizing depth with
  | empty =>
    simp [insert]
  | node inst s act l r ihl ihr =>
    unfold insert
    by_cases h : x.features s < inst.features s
    · cases act
      · simp [h, ihl (depth + 1)]
      · simp only [h, ↓reduceIte, activeMultiset_node, ihl (depth + 1), Multiset.cons_add]
        exact Multiset.cons_swap inst x _
    · cases act
      · simp [h, ihr (depth + 1)]
      · simp only [h, ↓reduceIte, activeMultiset_node, ihr (depth + 1), Multiset.add_cons]
        exact Multiset.cons_swap inst x _

/-- Membership in `(insert x t depth).toList`. -/
theorem mem_toList_insert_iff [NeZero d] (x y : Instance d α) (t : KDTree d α) (depth : ℕ) :
    y ∈ (insert x t depth).toList ↔ y = x ∨ y ∈ t.toList := by
  rw [← mem_toMultiset_iff, toMultiset_insert, Multiset.mem_cons, mem_toMultiset_iff]

/-- Insertion increases total node count by `1`. -/
@[simp]
theorem size_insert [NeZero d] (x : Instance d α) (t : KDTree d α) (depth : ℕ) :
    (insert x t depth).size = t.size + 1 := by
  rw [← card_toMultiset, toMultiset_insert, Multiset.card_cons, card_toMultiset]

/-- Insertion increases active node count by `1`. -/
@[simp]
theorem activeSize_insert [NeZero d] (x : Instance d α) (t : KDTree d α) (depth : ℕ) :
    (insert x t depth).activeSize = t.activeSize + 1 := by
  rw [← card_activeMultiset, activeMultiset_insert, Multiset.card_cons, card_activeMultiset]

/-- Insertion leaves the deleted node count unchanged. -/
@[simp]
theorem deletedSize_insert [NeZero d] (x : Instance d α) (t : KDTree d α) (depth : ℕ) :
    (insert x t depth).deletedSize = t.deletedSize := by
  have h1 := size_eq_activeSize_add_deletedSize (insert x t depth)
  have h2 := size_eq_activeSize_add_deletedSize t
  rw [size_insert, activeSize_insert] at h1
  omega

/-- Insertion preserves the K-d tree node invariants (`main.tex:184-185, 202`). -/
theorem isValid_insert [NeZero d] (x : Instance d α) {t : KDTree d α} (ht : t.IsValid)
    (depth : ℕ) : (insert x t depth).IsValid := by
  induction t generalizing depth with
  | empty =>
    rw [insert_empty, isValid_node_iff]
    simp
  | node inst s act l r ihl ihr =>
    rw [isValid_node_iff] at ht
    obtain ⟨hl_lt, hr_ge, hl_val, hr_val⟩ := ht
    unfold insert
    by_cases h : x.features s < inst.features s
    · simp only [h, ↓reduceIte]
      rw [isValid_node_iff]
      refine ⟨?_, hr_ge, ihl hl_val (depth + 1), hr_val⟩
      intro y hy
      rw [mem_toList_insert_iff] at hy
      rcases hy with rfl | hy
      · exact h
      · exact hl_lt y hy
    · simp only [h, ↓reduceIte]
      rw [isValid_node_iff]
      refine ⟨hl_lt, ?_, hl_val, ihr hr_val (depth + 1)⟩
      intro y hy
      rw [mem_toList_insert_iff] at hy
      rcases hy with rfl | hy
      · exact not_lt.mp h
      · exact hr_ge y hy

/-- Insertion preserves the cyclic split-dimension invariant (`main.tex:194, 202`). -/
theorem hasCyclicSplits_insert [NeZero d] (x : Instance d α) {t : KDTree d α} {depth : ℕ}
    (hc : t.HasCyclicSplits depth) : (insert x t depth).HasCyclicSplits depth := by
  induction t generalizing depth with
  | empty =>
    rw [insert_empty, hasCyclicSplits_node_iff]
    simp
  | node inst s act l r ihl ihr =>
    rw [hasCyclicSplits_node_iff] at hc
    obtain ⟨hs, hcl, hcr⟩ := hc
    unfold insert
    by_cases h : x.features s < inst.features s
    · simp only [h, ↓reduceIte]
      rw [hasCyclicSplits_node_iff]
      exact ⟨hs, ihl hcl, hcr⟩
    · simp only [h, ↓reduceIte]
      rw [hasCyclicSplits_node_iff]
      exact ⟨hs, hcl, ihr hcr⟩

/-- Insertion increases tree height by at most `1`. -/
theorem height_insert_le [NeZero d] (x : Instance d α) (t : KDTree d α) (depth : ℕ) :
    (insert x t depth).height ≤ t.height + 1 := by
  induction t generalizing depth with
  | empty =>
    simp [insert]
  | node inst s act l r ihl ihr =>
    unfold insert
    by_cases h : x.features s < inst.features s
    · simp only [h, ↓reduceIte, height_node]
      have := ihl (depth + 1)
      omega
    · simp only [h, ↓reduceIte, height_node]
      have := ihr (depth + 1)
      omega

/-- Insertion comparison count is bounded by the tree height (`main.tex:202`). -/
theorem insertSteps_le_height (x : Instance d α) (t : KDTree d α) :
    insertSteps x t ≤ t.height := by
  induction t with
  | empty =>
    simp [insertSteps]
  | node inst s act l r ihl ihr =>
    unfold insertSteps
    by_cases h : x.features s < inst.features s
    · simp only [h, ↓reduceIte, height_node]
      omega
    · simp only [h, ↓reduceIte, height_node]
      omega

/-- On any balanced K-d tree with height at most `C * (Nat.log 2 t.size + 1)`, insertion
executes in at most `C * (Nat.log 2 t.size + 1)` comparisons (`O(log n)`, `main.tex:202`). -/
theorem insertM_time_le_of_balanced [NeZero d] (x : Instance d α) {t : KDTree d α} {C : ℕ}
    (hbal : t.height ≤ C * (Nat.log 2 t.size + 1)) (depth : ℕ) :
    (insertM x t depth).time ≤ C * (Nat.log 2 t.size + 1) := by
  rw [insertM_time]
  exact le_trans (insertSteps_le_height x t) hbal

/-! ### Lazy Deletion (`main.tex:204`) -/

/-- Lazy deletion (`main.tex:204`): descends by comparing `x[s]` against `I_t[s]` and flags the
first matching active node as inactive (`active := false`) without modifying tree topology or
node coordinates. -/
noncomputable def lazyDelete (x : Instance d α) : KDTree d α → KDTree d α
  | .empty => .empty
  | .node inst s act l r =>
      @ite _ (act = true ∧ inst = x) (Classical.propDecidable _)
        (.node inst s false l r)
        (@ite _ (x.features s < inst.features s) (Classical.propDecidable _)
          (.node inst s act (lazyDelete x l) r)
          (.node inst s act l (lazyDelete x r)))

/-- Number of node comparisons/visits performed by `KDTree.lazyDelete`. -/
noncomputable def lazyDeleteSteps (x : Instance d α) : KDTree d α → ℕ
  | .empty => 0
  | .node inst s act l r =>
      1 + @ite _ (act = true ∧ inst = x) (Classical.propDecidable _)
        0
        (@ite _ (x.features s < inst.features s) (Classical.propDecidable _)
          (lazyDeleteSteps x l)
          (lazyDeleteSteps x r))

/-- Monadic lazy deletion instrumented with `Cslib.Algorithms.Lean.TimeM ℕ` (`main.tex:204`). -/
noncomputable def lazyDeleteM (x : Instance d α) : KDTree d α → TimeM ℕ (KDTree d α)
  | .empty => pure .empty
  | .node inst s act l r => do
      TimeM.tick 1
      if @decide (act = true ∧ inst = x) (Classical.propDecidable _) then
        pure (.node inst s false l r)
      else if @decide (x.features s < inst.features s) (Classical.propDecidable _) then
        let l' ← lazyDeleteM x l
        pure (.node inst s act l' r)
      else
        let r' ← lazyDeleteM x r
        pure (.node inst s act l r')

/-- `lazyDelete` on an empty tree returns `.empty`. -/
@[simp]
theorem lazyDelete_empty (x : Instance d α) : lazyDelete x (.empty : KDTree d α) = .empty := by
  rfl

/-- `lazyDeleteM` returns the exact tree produced by `lazyDelete`. -/
theorem lazyDeleteM_ret (x : Instance d α) (t : KDTree d α) :
    (lazyDeleteM x t).ret = lazyDelete x t := by
  induction t with
  | empty =>
    unfold lazyDeleteM lazyDelete
    simp
  | node inst s act l r ihl ihr =>
    unfold lazyDeleteM lazyDelete
    by_cases h1 : act = true ∧ inst = x
    · simp [h1]
    · by_cases h2 : x.features s < inst.features s
      · simp [h1, h2, ihl]
      · simp [h1, h2, ihr]

/-- `lazyDeleteM` incurs exact comparison time `lazyDeleteSteps x t`. -/
theorem lazyDeleteM_time (x : Instance d α) (t : KDTree d α) :
    (lazyDeleteM x t).time = lazyDeleteSteps x t := by
  induction t with
  | empty =>
    unfold lazyDeleteM lazyDeleteSteps
    simp
  | node inst s act l r ihl ihr =>
    unfold lazyDeleteM lazyDeleteSteps
    by_cases h1 : act = true ∧ inst = x
    · simp [h1]
    · by_cases h2 : x.features s < inst.features s
      · simp [h1, h2, ihl]
      · simp [h1, h2, ihr]

/-- Lazy deletion leaves `toList` (all stored node coordinates) completely unchanged. -/
@[simp]
theorem toList_lazyDelete (x : Instance d α) (t : KDTree d α) :
    (lazyDelete x t).toList = t.toList := by
  induction t with
  | empty => rfl
  | node inst s act l r ihl ihr =>
    unfold lazyDelete
    by_cases h1 : act = true ∧ inst = x
    · simp [h1]
    · by_cases h2 : x.features s < inst.features s
      · simp [h1, h2, ihl]
      · simp [h1, h2, ihr]

/-- Lazy deletion leaves `toMultiset` completely unchanged. -/
@[simp]
theorem toMultiset_lazyDelete (x : Instance d α) (t : KDTree d α) :
    (lazyDelete x t).toMultiset = t.toMultiset := by
  induction t with
  | empty => rfl
  | node inst s act l r ihl ihr =>
    unfold lazyDelete
    by_cases h1 : act = true ∧ inst = x
    · simp [h1]
    · by_cases h2 : x.features s < inst.features s
      · simp [h1, h2, ihl]
      · simp [h1, h2, ihr]

/-- Lazy deletion preserves total node count (`main.tex:204`). -/
@[simp]
theorem size_lazyDelete (x : Instance d α) (t : KDTree d α) :
    (lazyDelete x t).size = t.size := by
  rw [← length_toList, toList_lazyDelete, length_toList]

/-- Lazy deletion preserves exact tree height (`main.tex:204`). -/
@[simp]
theorem height_lazyDelete (x : Instance d α) (t : KDTree d α) :
    (lazyDelete x t).height = t.height := by
  induction t with
  | empty => rfl
  | node inst s act l r ihl ihr =>
    unfold lazyDelete
    by_cases h1 : act = true ∧ inst = x
    · simp [h1]
    · by_cases h2 : x.features s < inst.features s
      · simp [h1, h2, ihl]
      · simp [h1, h2, ihr]

/-- Lazy deletion unconditionally preserves the K-d tree node invariants (`main.tex:204`). -/
theorem isValid_lazyDelete (x : Instance d α) {t : KDTree d α} (ht : t.IsValid) :
    (lazyDelete x t).IsValid := by
  induction t with
  | empty => exact isValid_empty
  | node inst s act l r ihl ihr =>
    rw [isValid_node_iff] at ht
    obtain ⟨hl_lt, hr_ge, hl_val, hr_val⟩ := ht
    unfold lazyDelete
    by_cases h1 : act = true ∧ inst = x
    · rcases h1 with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      rw [isValid_node_iff]
      exact ⟨hl_lt, hr_ge, hl_val, hr_val⟩
    · by_cases h2 : x.features s < inst.features s
      · simp only [h1, h2, ↓reduceIte]
        rw [isValid_node_iff]
        refine ⟨?_, hr_ge, ihl hl_val, hr_val⟩
        intro y hy
        rw [toList_lazyDelete] at hy
        exact hl_lt y hy
      · simp only [h1, h2, ↓reduceIte]
        rw [isValid_node_iff]
        refine ⟨hl_lt, ?_, hl_val, ihr hr_val⟩
        intro y hy
        rw [toList_lazyDelete] at hy
        exact hr_ge y hy

/-- Lazy deletion preserves the cyclic split-dimension invariant (`main.tex:204`). -/
theorem hasCyclicSplits_lazyDelete [NeZero d] (x : Instance d α) {t : KDTree d α} {depth : ℕ}
    (hc : t.HasCyclicSplits depth) : (lazyDelete x t).HasCyclicSplits depth := by
  induction t generalizing depth with
  | empty => exact hasCyclicSplits_empty depth
  | node inst s act l r ihl ihr =>
    rw [hasCyclicSplits_node_iff] at hc
    obtain ⟨hs, hcl, hcr⟩ := hc
    unfold lazyDelete
    by_cases h1 : act = true ∧ inst = x
    · simp only [h1, and_self, ↓reduceIte]
      rw [hasCyclicSplits_node_iff]
      exact ⟨hs, hcl, hcr⟩
    · by_cases h2 : x.features s < inst.features s
      · simp only [h1, h2, ↓reduceIte]
        rw [hasCyclicSplits_node_iff]
        exact ⟨hs, ihl hcl, hcr⟩
      · simp only [h1, h2, ↓reduceIte]
        rw [hasCyclicSplits_node_iff]
        exact ⟨hs, hcl, ihr hcr⟩

/-- When `t` is valid and `x` is active in `t`, lazy deletion removes exactly one occurrence of
`x` from `activeMultiset` (`main.tex:204`). -/
theorem activeMultiset_lazyDelete_add_of_mem {x : Instance d α} {t : KDTree d α}
    (ht : t.IsValid) (hx : x ∈ t.activeMultiset) :
    (lazyDelete x t).activeMultiset + {x} = t.activeMultiset := by
  induction t with
  | empty => simp at hx
  | node inst s act l r ihl ihr =>
    rw [isValid_node_iff] at ht
    obtain ⟨hl_lt, hr_ge, hl_val, hr_val⟩ := ht
    unfold lazyDelete
    by_cases h1 : act = true ∧ inst = x
    · rcases h1 with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, activeMultiset_node, Bool.false_eq_true]
      rw [add_comm, Multiset.singleton_add]
    · by_cases h2 : x.features s < inst.features s
      · simp only [h1, h2, ↓reduceIte]
        have hnot_r : x ∉ r.activeMultiset := by
          intro hxr
          have hmem : x ∈ r.toList := mem_toList_of_mem_activeList (mem_activeMultiset_iff.mp hxr)
          linarith [hr_ge x hmem]
        have hne_inst : inst ≠ x := by
          intro heq
          subst heq
          exact lt_irrefl _ h2
        have hxl : x ∈ l.activeMultiset := by
          cases act
          · simp only [activeMultiset_node, Bool.false_eq_true, ↓reduceIte, Multiset.mem_add] at hx
            exact hx.resolve_right hnot_r
          · simp only [activeMultiset_node, ↓reduceIte, Multiset.mem_cons, Multiset.mem_add] at hx
            rcases hx with hEq | hlr
            · exact (hne_inst hEq.symm).elim
            · exact hlr.resolve_right hnot_r
        have ih := ihl hl_val hxl
        cases act
        · simp only [activeMultiset_node, Bool.false_eq_true, ↓reduceIte]
          calc
            (lazyDelete x l).activeMultiset + r.activeMultiset + {x}
                = ((lazyDelete x l).activeMultiset + {x}) + r.activeMultiset := by abel
            _ = l.activeMultiset + r.activeMultiset := by rw [ih]
        · simp only [activeMultiset_node, ↓reduceIte]
          rw [Multiset.cons_add]
          congr 1
          calc
            (lazyDelete x l).activeMultiset + r.activeMultiset + {x}
                = ((lazyDelete x l).activeMultiset + {x}) + r.activeMultiset := by abel
            _ = l.activeMultiset + r.activeMultiset := by rw [ih]
      · simp only [h1, h2, ↓reduceIte]
        have hnot_l : x ∉ l.activeMultiset := by
          intro hxl
          have hmem : x ∈ l.toList := mem_toList_of_mem_activeList (mem_activeMultiset_iff.mp hxl)
          linarith [hl_lt x hmem]
        have hxr : x ∈ r.activeMultiset := by
          cases act
          · simp only [activeMultiset_node, Bool.false_eq_true, ↓reduceIte, Multiset.mem_add] at hx
            exact hx.resolve_left hnot_l
          · simp only [activeMultiset_node, ↓reduceIte, Multiset.mem_cons, Multiset.mem_add] at hx
            rcases hx with hEq | hlr
            · exact (h1 ⟨rfl, hEq.symm⟩).elim
            · exact hlr.resolve_left hnot_l
        have ih := ihr hr_val hxr
        cases act
        · simp only [activeMultiset_node, Bool.false_eq_true, ↓reduceIte, add_assoc, ih]
        · simp only [activeMultiset_node, ↓reduceIte, Multiset.cons_add, add_assoc, ih]

/-- When `x` is not active in `t`, lazy deletion leaves `activeMultiset` unchanged. -/
theorem activeMultiset_lazyDelete_of_notMem {x : Instance d α} {t : KDTree d α}
    (hx : x ∉ t.activeMultiset) : (lazyDelete x t).activeMultiset = t.activeMultiset := by
  induction t with
  | empty => rfl
  | node inst s act l r ihl ihr =>
    unfold lazyDelete
    by_cases h1 : act = true ∧ inst = x
    · rcases h1 with ⟨rfl, rfl⟩
      simp only [activeMultiset_node, ↓reduceIte, Multiset.mem_cons, true_or, not_true_eq_false]
        at hx
    · have hxl : x ∉ l.activeMultiset := by
        intro hmem
        apply hx
        cases act <;> simp [hmem]
      have hxr : x ∉ r.activeMultiset := by
        intro hmem
        apply hx
        cases act <;> simp [hmem]
      by_cases h2 : x.features s < inst.features s
      · simp only [h1, h2, ↓reduceIte]
        cases act <;> simp [ihl hxl]
      · simp only [h1, h2, ↓reduceIte]
        cases act <;> simp [ihr hxr]

/-- When `x` is active in a valid tree `t`, lazy deletion decreases `activeSize` by `1`. -/
theorem activeSize_lazyDelete_of_mem {x : Instance d α} {t : KDTree d α}
    (ht : t.IsValid) (hx : x ∈ t.activeMultiset) :
    (lazyDelete x t).activeSize + 1 = t.activeSize := by
  have h := congrArg Multiset.card (activeMultiset_lazyDelete_add_of_mem ht hx)
  simpa using h

/-- When `x` is active in a valid tree `t`, lazy deletion increases `deletedSize` by `1`. -/
theorem deletedSize_lazyDelete_of_mem {x : Instance d α} {t : KDTree d α}
    (ht : t.IsValid) (hx : x ∈ t.activeMultiset) :
    (lazyDelete x t).deletedSize = t.deletedSize + 1 := by
  have h1 := size_eq_activeSize_add_deletedSize (lazyDelete x t)
  have h2 := size_eq_activeSize_add_deletedSize t
  have hact := activeSize_lazyDelete_of_mem ht hx
  rw [size_lazyDelete] at h1
  omega

/-- Lazy deletion increases `deletedSize` by at most `1` (whether or not `x` was active). -/
theorem deletedSize_lazyDelete_le (x : Instance d α) (t : KDTree d α) :
    (lazyDelete x t).deletedSize ≤ t.deletedSize + 1 := by
  induction t with
  | empty => simp
  | node inst s act l r ihl ihr =>
    unfold lazyDelete
    by_cases h1 : act = true ∧ inst = x
    · rcases h1 with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, deletedSize_node, Bool.false_eq_true]
      omega
    · by_cases h2 : x.features s < inst.features s
      · simp only [h1, h2, ↓reduceIte, deletedSize_node]
        omega
      · simp only [h1, h2, ↓reduceIte, deletedSize_node]
        omega

/-- Lazy deletion comparison count is bounded by the tree height (`main.tex:204`). -/
theorem lazyDeleteSteps_le_height (x : Instance d α) (t : KDTree d α) :
    lazyDeleteSteps x t ≤ t.height := by
  induction t with
  | empty => simp [lazyDeleteSteps]
  | node inst s act l r ihl ihr =>
    unfold lazyDeleteSteps
    by_cases h1 : act = true ∧ inst = x
    · simp [h1]
    · by_cases h2 : x.features s < inst.features s
      · simp only [h1, h2, ↓reduceIte, height_node]
        omega
      · simp only [h1, h2, ↓reduceIte, height_node]
        omega

/-- On any balanced K-d tree with height at most `C * (Nat.log 2 t.size + 1)`, lazy deletion
executes in at most `C * (Nat.log 2 t.size + 1)` comparisons (`O(log n)`, `main.tex:204`). -/
theorem lazyDeleteM_time_le_of_balanced (x : Instance d α) {t : KDTree d α} {C : ℕ}
    (hbal : t.height ≤ C * (Nat.log 2 t.size + 1)) :
    (lazyDeleteM x t).time ≤ C * (Nat.log 2 t.size + 1) := by
  rw [lazyDeleteM_time]
  exact le_trans (lazyDeleteSteps_le_height x t) hbal

end KDTree

/-! ### Online K-d Tree with Periodic Rebuilding (`main.tex:226-233, 404`) -/

/-- State of the Online K-d tree (`main.tex:226-233`): stores the underlying K-d tree, the node
count `initialSize` when it was last constructed/rebuilt, the growth rebuild multiplier `γ`, and
the deleted-proportion rebuild threshold `β`. -/
@[ext]
structure OnlineKDTree (d : ℕ) (α : Type*) where
  /-- Current K-d tree storing active and lazy-deleted nodes. -/
  tree : KDTree d α
  /-- Node count at the time of initial construction or most recent rebuild. -/
  initialSize : ℕ
  /-- Size-growth rebuild factor `γ` (paper default: `γ = 2`, `main.tex:229, 404`). -/
  gamma : ℝ
  /-- Deleted-proportion rebuild threshold `β` (paper default: `β = 0.3`, `main.tex:230, 404`). -/
  beta : ℝ

namespace OnlineKDTree

variable {d : ℕ} {α : Type*}

/-- Rebuild Criterion 1 (`main.tex:229`): the tree is nonempty and at least `γ` times as large as
when it was last constructed (`size ≥ γ * initialSize`). -/
def shouldRebuildSize (st : OnlineKDTree d α) : Prop :=
  0 < st.tree.size ∧ st.gamma * (st.initialSize : ℝ) ≤ (st.tree.size : ℝ)

/-- Rebuild Criterion 2 (`main.tex:230`): the proportion of deleted nodes strictly exceeds `β`,
written division-free as `β * size < deletedSize`. -/
def shouldRebuildDeleted (st : OnlineKDTree d α) : Prop :=
  st.beta * (st.tree.size : ℝ) < (st.tree.deletedSize : ℝ)

/-- Equivalence between `shouldRebuildDeleted` and the ratio form `deletedSize / size > β`
guarded by `0 < size` (`main.tex:230`). -/
theorem shouldRebuildDeleted_iff_div {st : OnlineKDTree d α} (hβ : 0 ≤ st.beta) :
    st.shouldRebuildDeleted ↔
      0 < st.tree.size ∧ st.beta < (st.tree.deletedSize : ℝ) / (st.tree.size : ℝ) := by
  unfold shouldRebuildDeleted
  constructor
  · intro h
    have hpos_del : 0 < st.tree.deletedSize := by
      by_contra h0
      have hdel0 : st.tree.deletedSize = 0 := by omega
      rw [hdel0, Nat.cast_zero] at h
      have hnonneg : 0 ≤ st.beta * (st.tree.size : ℝ) := mul_nonneg hβ (Nat.cast_nonneg _)
      linarith
    have hpos : 0 < st.tree.size := lt_of_lt_of_le hpos_del st.tree.deletedSize_le_size
    have hposR : (0 : ℝ) < (st.tree.size : ℝ) := Nat.cast_pos.mpr hpos
    exact ⟨hpos, (lt_div_iff₀ hposR).mpr h⟩
  · rintro ⟨hpos, hdiv⟩
    have hposR : (0 : ℝ) < (st.tree.size : ℝ) := Nat.cast_pos.mpr hpos
    exact (lt_div_iff₀ hposR).mp hdiv

/-- Construct an initial `OnlineKDTree` from a list of streaming instances using median splitting
(`main.tex:194, 226-233`). -/
noncomputable def ofList [NeZero d] (xs : List (Instance d α)) (gamma beta : ℝ) :
    OnlineKDTree d α :=
  ⟨KDTree.build xs 0, xs.length, gamma, beta⟩

/-- Rebuild the K-d tree from scratch using only the currently active (non-deleted) instances,
resetting `initialSize` to `activeSize` (`main.tex:228-231`). -/
noncomputable def rebuild [NeZero d] (st : OnlineKDTree d α) : OnlineKDTree d α :=
  ⟨KDTree.build st.tree.activeList 0, st.tree.activeSize, st.gamma, st.beta⟩

/-- Dynamic online insertion (`main.tex:202, 229`): inserts `x` into `st.tree` and triggers a
rebuild whenever Criterion 1 (`shouldRebuildSize`) holds. -/
noncomputable def onlineInsert [NeZero d] (x : Instance d α) (st : OnlineKDTree d α) :
    OnlineKDTree d α :=
  let st' : OnlineKDTree d α :=
    ⟨st.tree.insert x 0, st.initialSize, st.gamma, st.beta⟩
  @ite _ st'.shouldRebuildSize (Classical.propDecidable _) st'.rebuild st'

/-- Rebuild node-work incurred by `onlineInsert`: `0` when no rebuild is triggered, and the number
of rebuilt active nodes (`st.tree.activeSize + 1`) when Criterion 1 triggers. -/
noncomputable def onlineInsertRebuildCost [NeZero d] (x : Instance d α) (st : OnlineKDTree d α) :
    ℕ :=
  let st' : OnlineKDTree d α :=
    ⟨st.tree.insert x 0, st.initialSize, st.gamma, st.beta⟩
  @ite _ st'.shouldRebuildSize (Classical.propDecidable _) st'.tree.activeSize 0

/-- Dynamic online deletion (`main.tex:204, 230`): lazily deletes `x` from `st.tree` and triggers
a rebuild on active nodes whenever Criterion 2 (`shouldRebuildDeleted`) holds. -/
noncomputable def onlineDelete [NeZero d] (x : Instance d α) (st : OnlineKDTree d α) :
    OnlineKDTree d α :=
  let st' : OnlineKDTree d α :=
    ⟨st.tree.lazyDelete x, st.initialSize, st.gamma, st.beta⟩
  @ite _ st'.shouldRebuildDeleted (Classical.propDecidable _) st'.rebuild st'

/-- Rebuild node-work incurred by `onlineDelete`: `0` when no rebuild is triggered, and the number
of rebuilt active nodes when Criterion 2 triggers. -/
noncomputable def onlineDeleteRebuildCost (x : Instance d α) (st : OnlineKDTree d α) :
    ℕ :=
  let st' : OnlineKDTree d α :=
    ⟨st.tree.lazyDelete x, st.initialSize, st.gamma, st.beta⟩
  @ite _ st'.shouldRebuildDeleted (Classical.propDecidable _) st'.tree.activeSize 0

/-- Complete state invariant of an `OnlineKDTree` (`main.tex:181-194, 226-233`). -/
structure WellFormed [NeZero d] (st : OnlineKDTree d α) : Prop where
  /-- The underlying tree satisfies the K-d tree spatial node invariants. -/
  valid : st.tree.IsValid
  /-- Split dimensions cycle modulo `d` starting from depth `0`. -/
  cyclic : st.tree.HasCyclicSplits 0
  /-- Growth rebuild multiplier exceeds `1`. -/
  gamma_gt_one : 1 < st.gamma
  /-- Deleted-proportion threshold is nonnegative. -/
  beta_nonneg : 0 ≤ st.beta
  /-- Deleted-proportion threshold is strictly below `1`. -/
  beta_lt_one : st.beta < 1
  /-- Total node count never drops below `initialSize` between rebuilds. -/
  initialSize_le_size : st.initialSize ≤ st.tree.size
  /-- Criterion 1 invariant: either empty, or strictly below `γ * initialSize`. -/
  size_bound : st.tree.size = 0 ∨ (st.tree.size : ℝ) < st.gamma * (st.initialSize : ℝ)
  /-- Criterion 2 invariant: deleted count is at most `β * size`. -/
  deleted_bound : (st.tree.deletedSize : ℝ) ≤ st.beta * (st.tree.size : ℝ)

/-- `ofList` stores the tree produced by `KDTree.build xs 0`. -/
@[simp]
theorem tree_ofList [NeZero d] (xs : List (Instance d α)) (gamma beta : ℝ) :
    (ofList xs gamma beta).tree = KDTree.build xs 0 := by
  rfl

/-- `ofList` preserves the exact active multiset. -/
theorem activeMultiset_ofList [NeZero d] (xs : List (Instance d α)) (gamma beta : ℝ) :
    (ofList xs gamma beta).tree.activeMultiset = (xs : Multiset (Instance d α)) :=
  KDTree.activeMultiset_build xs 0

/-- `ofList` produces a `WellFormed` `OnlineKDTree` whenever `1 < γ` and `0 ≤ β < 1`. -/
theorem wellFormed_ofList [NeZero d] (xs : List (Instance d α)) {gamma beta : ℝ}
    (hγ : 1 < gamma) (hβ0 : 0 ≤ beta) (hβ1 : beta < 1) :
    (ofList xs gamma beta).WellFormed where
  valid := KDTree.isValid_build xs 0
  cyclic := KDTree.hasCyclicSplits_build xs 0
  gamma_gt_one := hγ
  beta_nonneg := hβ0
  beta_lt_one := hβ1
  initialSize_le_size := by simp [ofList]
  size_bound := by
    simp only [ofList, KDTree.size_build]
    by_cases h0 : xs.length = 0
    · exact Or.inl h0
    · right
      have hpos : (0 : ℝ) < (xs.length : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
      nlinarith
  deleted_bound := by
    simp only [ofList, KDTree.deletedSize_build, KDTree.size_build, Nat.cast_zero]
    exact mul_nonneg hβ0 (Nat.cast_nonneg _)

/-- Rebuilding preserves the exact active multiset. -/
theorem activeMultiset_rebuild [NeZero d] (st : OnlineKDTree d α) :
    st.rebuild.tree.activeMultiset = st.tree.activeMultiset := by
  unfold rebuild
  rw [KDTree.activeMultiset_build, KDTree.activeMultiset_eq_coe_activeList]

/-- Rebuilding eliminates all lazy-deleted nodes (`deletedSize = 0`). -/
@[simp]
theorem deletedSize_rebuild [NeZero d] (st : OnlineKDTree d α) :
    st.rebuild.tree.deletedSize = 0 :=
  KDTree.deletedSize_build st.tree.activeList 0

/-- Rebuilding resets `initialSize` and `size` to `activeSize`. -/
@[simp]
theorem size_rebuild [NeZero d] (st : OnlineKDTree d α) :
    st.rebuild.tree.size = st.tree.activeSize := by
  simp [rebuild]

/-- Rebuilding produces a `WellFormed` `OnlineKDTree` whenever parameters satisfy `1 < γ` and
`0 ≤ β < 1`. -/
theorem wellFormed_rebuild [NeZero d] {st : OnlineKDTree d α}
    (hγ : 1 < st.gamma) (hβ0 : 0 ≤ st.beta) (hβ1 : st.beta < 1) :
    st.rebuild.WellFormed := by
  simpa [rebuild, ofList, KDTree.length_activeList] using
    wellFormed_ofList st.tree.activeList hγ hβ0 hβ1

/-- `onlineInsert` preserves the growth threshold `γ`. -/
@[simp]
theorem gamma_onlineInsert [NeZero d] (x : Instance d α) (st : OnlineKDTree d α) :
    (st.onlineInsert x).gamma = st.gamma := by
  unfold onlineInsert rebuild
  dsimp only
  split_ifs <;> rfl

/-- `onlineInsert` preserves the deleted-proportion threshold `β`. -/
@[simp]
theorem beta_onlineInsert [NeZero d] (x : Instance d α) (st : OnlineKDTree d α) :
    (st.onlineInsert x).beta = st.beta := by
  unfold onlineInsert rebuild
  dsimp only
  split_ifs <;> rfl

/-- `onlineInsert` adds `x` to the active multiset (whether or not a rebuild triggers). -/
theorem activeMultiset_onlineInsert [NeZero d] (x : Instance d α) (st : OnlineKDTree d α) :
    (st.onlineInsert x).tree.activeMultiset = x ::ₘ st.tree.activeMultiset := by
  unfold onlineInsert
  by_cases h : (⟨st.tree.insert x 0, st.initialSize, st.gamma, st.beta⟩ :
      OnlineKDTree d α).shouldRebuildSize
  · simp only [h, ↓reduceIte]
    rw [activeMultiset_rebuild, KDTree.activeMultiset_insert]
  · simp only [h, ↓reduceIte]
    exact KDTree.activeMultiset_insert x st.tree 0

/-- `onlineInsert` preserves `WellFormed`. -/
theorem wellFormed_onlineInsert [NeZero d] (x : Instance d α) {st : OnlineKDTree d α}
    (hwf : st.WellFormed) : (st.onlineInsert x).WellFormed := by
  unfold onlineInsert
  set st' : OnlineKDTree d α := ⟨st.tree.insert x 0, st.initialSize, st.gamma, st.beta⟩
  by_cases h : st'.shouldRebuildSize
  · simp only [h, ↓reduceIte]
    exact wellFormed_rebuild hwf.gamma_gt_one hwf.beta_nonneg hwf.beta_lt_one
  · simp only [h, ↓reduceIte]
    refine
      { valid := KDTree.isValid_insert x hwf.valid 0
        cyclic := KDTree.hasCyclicSplits_insert x hwf.cyclic
        gamma_gt_one := hwf.gamma_gt_one
        beta_nonneg := hwf.beta_nonneg
        beta_lt_one := hwf.beta_lt_one
        initialSize_le_size := by
          simp only [st', KDTree.size_insert]
          exact le_trans hwf.initialSize_le_size (Nat.le_succ _)
        size_bound := by
          right
          unfold shouldRebuildSize at h
          have hpos : 0 < st'.tree.size := by simp [st']
          push Not at h
          exact h hpos
        deleted_bound := by
          simp only [st', KDTree.deletedSize_insert, KDTree.size_insert, Nat.cast_add,
            Nat.cast_one]
          have hstep : st.beta * (st.tree.size : ℝ) ≤ st.beta * ((st.tree.size : ℝ) + 1) := by
            nlinarith [hwf.beta_nonneg]
          exact le_trans hwf.deleted_bound hstep }

/-- `onlineDelete` preserves the growth threshold `γ`. -/
@[simp]
theorem gamma_onlineDelete [NeZero d] (x : Instance d α) (st : OnlineKDTree d α) :
    (st.onlineDelete x).gamma = st.gamma := by
  unfold onlineDelete rebuild
  dsimp only
  split_ifs <;> rfl

/-- `onlineDelete` preserves the deleted-proportion threshold `β`. -/
@[simp]
theorem beta_onlineDelete [NeZero d] (x : Instance d α) (st : OnlineKDTree d α) :
    (st.onlineDelete x).beta = st.beta := by
  unfold onlineDelete rebuild
  dsimp only
  split_ifs <;> rfl

/-- When `x` is active in a valid `OnlineKDTree`, `onlineDelete` removes one copy of `x` from the
active multiset (whether or not a rebuild triggers). -/
theorem activeMultiset_onlineDelete_add_of_mem [NeZero d] {x : Instance d α}
    {st : OnlineKDTree d α} (hval : st.tree.IsValid) (hx : x ∈ st.tree.activeMultiset) :
    (st.onlineDelete x).tree.activeMultiset + {x} = st.tree.activeMultiset := by
  unfold onlineDelete
  by_cases h : (⟨st.tree.lazyDelete x, st.initialSize, st.gamma, st.beta⟩ :
      OnlineKDTree d α).shouldRebuildDeleted
  · simp only [h, ↓reduceIte]
    rw [activeMultiset_rebuild]
    exact KDTree.activeMultiset_lazyDelete_add_of_mem hval hx
  · simp only [h, ↓reduceIte]
    exact KDTree.activeMultiset_lazyDelete_add_of_mem hval hx

/-- When `x` is not active in `st`, `onlineDelete` leaves the active multiset unchanged. -/
theorem activeMultiset_onlineDelete_of_notMem [NeZero d] {x : Instance d α}
    {st : OnlineKDTree d α} (hx : x ∉ st.tree.activeMultiset) :
    (st.onlineDelete x).tree.activeMultiset = st.tree.activeMultiset := by
  unfold onlineDelete
  by_cases h : (⟨st.tree.lazyDelete x, st.initialSize, st.gamma, st.beta⟩ :
      OnlineKDTree d α).shouldRebuildDeleted
  · simp only [h, ↓reduceIte]
    rw [activeMultiset_rebuild]
    exact KDTree.activeMultiset_lazyDelete_of_notMem hx
  · simp only [h, ↓reduceIte]
    exact KDTree.activeMultiset_lazyDelete_of_notMem hx

/-- `onlineDelete` preserves `WellFormed`. -/
theorem wellFormed_onlineDelete [NeZero d] (x : Instance d α) {st : OnlineKDTree d α}
    (hwf : st.WellFormed) : (st.onlineDelete x).WellFormed := by
  unfold onlineDelete
  set st' : OnlineKDTree d α := ⟨st.tree.lazyDelete x, st.initialSize, st.gamma, st.beta⟩
  by_cases h : st'.shouldRebuildDeleted
  · simp only [h, ↓reduceIte]
    exact wellFormed_rebuild hwf.gamma_gt_one hwf.beta_nonneg hwf.beta_lt_one
  · simp only [h, ↓reduceIte]
    refine
      { valid := KDTree.isValid_lazyDelete x hwf.valid
        cyclic := KDTree.hasCyclicSplits_lazyDelete x hwf.cyclic
        gamma_gt_one := hwf.gamma_gt_one
        beta_nonneg := hwf.beta_nonneg
        beta_lt_one := hwf.beta_lt_one
        initialSize_le_size := by
          simp only [st', KDTree.size_lazyDelete]
          exact hwf.initialSize_le_size
        size_bound := by
          simp only [st', KDTree.size_lazyDelete]
          exact hwf.size_bound
        deleted_bound := by
          unfold shouldRebuildDeleted at h
          exact not_lt.mp h }

/-! ### Memory Overhead Bounds and Amortized Rebuild Potential (`main.tex:228-233, 404`) -/

/-- Memory overhead bound (`main.tex:233`): in any `WellFormed` `OnlineKDTree`, at least a
`(1 - β)` fraction of all stored nodes are active. -/
theorem one_sub_beta_mul_size_le_activeSize [NeZero d] {st : OnlineKDTree d α}
    (hwf : st.WellFormed) :
    (1 - st.beta) * (st.tree.size : ℝ) ≤ (st.tree.activeSize : ℝ) := by
  have hpart : (st.tree.size : ℝ) = (st.tree.activeSize : ℝ) + (st.tree.deletedSize : ℝ) := by
    exact_mod_cast st.tree.size_eq_activeSize_add_deletedSize
  linarith [hwf.deleted_bound]

/-- Memory overhead ratio bound (`main.tex:233`): total node count is bounded by a constant
multiple `(1 - β)⁻¹` of the active node count. -/
theorem size_le_inv_one_sub_beta_mul_activeSize [NeZero d] {st : OnlineKDTree d α}
    (hwf : st.WellFormed) :
    (st.tree.size : ℝ) ≤ (1 - st.beta)⁻¹ * (st.tree.activeSize : ℝ) := by
  have hpos : 0 < 1 - st.beta := sub_pos.mpr hwf.beta_lt_one
  have h1 := one_sub_beta_mul_size_le_activeSize hwf
  rw [← div_eq_inv_mul, le_div_iff₀ hpos]
  linarith

/-- Memory bound instantiated at the paper's threshold `β = 0.3` (`main.tex:404`):
`7 * size ≤ 10 * activeSize`. -/
theorem size_bound_paper_beta [NeZero d] {st : OnlineKDTree d α}
    (hwf : st.WellFormed) (hβ : st.beta = 3 / 10) :
    7 * st.tree.size ≤ 10 * st.tree.activeSize := by
  have h := one_sub_beta_mul_size_le_activeSize hwf
  rw [hβ] at h
  have hR : (7 : ℝ) * (st.tree.size : ℝ) ≤ (10 : ℝ) * (st.tree.activeSize : ℝ) := by linarith
  exact_mod_cast hR

/-- Linear potential function for amortized rebuild analysis: credits `cGamma` per node inserted
beyond `initialSize` and `cBeta` per lazy-deleted node. -/
def potential (cGamma cBeta : ℕ) (st : OnlineKDTree d α) : ℕ :=
  cGamma * (st.tree.size - st.initialSize) + cBeta * st.tree.deletedSize

/-- Rebuilt trees carry zero potential. -/
@[simp]
theorem potential_rebuild [NeZero d] (cGamma cBeta : ℕ) (st : OnlineKDTree d α) :
    potential cGamma cBeta st.rebuild = 0 := by
  simp [potential, rebuild]

/-- Amortized rebuild-node inequality for `onlineInsert`: for any integer credit `cGamma` with
`γ ≤ cGamma * (γ - 1)` (e.g. `cGamma = 2` at `γ = 2`), every insertion pays amortized rebuild
work at most `cGamma`. -/
theorem amortized_onlineInsert [NeZero d] (x : Instance d α) {st : OnlineKDTree d α}
    (hwf : st.WellFormed) {cGamma cBeta : ℕ}
    (hcγ : st.gamma ≤ (cGamma : ℝ) * (st.gamma - 1)) :
    st.onlineInsertRebuildCost x + potential cGamma cBeta (st.onlineInsert x) ≤
      cGamma + potential cGamma cBeta st := by
  unfold onlineInsertRebuildCost onlineInsert
  set st' : OnlineKDTree d α := ⟨st.tree.insert x 0, st.initialSize, st.gamma, st.beta⟩
  by_cases h : st'.shouldRebuildSize
  · simp only [h, ↓reduceIte, potential_rebuild, add_zero]
    have htrig : st.gamma * (st.initialSize : ℝ) ≤ (st.tree.size + 1 : ℕ) := by
      simpa [st', shouldRebuildSize] using h.2
    have hle : st.initialSize ≤ st.tree.size := hwf.initialSize_le_size
    have hact_le : st'.tree.activeSize ≤ st.tree.size + 1 := by
      have := st'.tree.activeSize_le_size
      simpa [st'] using this
    have hgamma_pos : 0 < st.gamma := lt_trans zero_lt_one hwf.gamma_gt_one
    have hdiff : (st.tree.size + 1 : ℝ) ≤
        (cGamma : ℝ) * ((st.tree.size + 1 - st.initialSize : ℕ) : ℝ) := by
      have hcast : ((st.tree.size + 1 - st.initialSize : ℕ) : ℝ) =
          (st.tree.size : ℝ) + 1 - (st.initialSize : ℝ) := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [hcast]
      have hsub : (st.gamma - 1) * ((st.tree.size : ℝ) + 1) ≤
          st.gamma * ((st.tree.size : ℝ) + 1 - (st.initialSize : ℝ)) := by
        have htrig' : st.gamma * (st.initialSize : ℝ) ≤ (st.tree.size : ℝ) + 1 := by
          exact_mod_cast htrig
        nlinarith
      have hmul : st.gamma * ((st.tree.size : ℝ) + 1) ≤
          st.gamma * ((cGamma : ℝ) * ((st.tree.size : ℝ) + 1 - (st.initialSize : ℝ))) := by
        calc
          st.gamma * ((st.tree.size : ℝ) + 1)
              ≤ ((cGamma : ℝ) * (st.gamma - 1)) * ((st.tree.size : ℝ) + 1) := by
                nlinarith
          _ = (cGamma : ℝ) * ((st.gamma - 1) * ((st.tree.size : ℝ) + 1)) := by ring
          _ ≤ (cGamma : ℝ) * (st.gamma * ((st.tree.size : ℝ) + 1 - (st.initialSize : ℝ))) := by
                exact mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _)
          _ = st.gamma * ((cGamma : ℝ) * ((st.tree.size : ℝ) + 1 - (st.initialSize : ℝ))) := by
                ring
      exact le_of_mul_le_mul_left hmul hgamma_pos
    have hdiffNat : st.tree.size + 1 ≤ cGamma * (st.tree.size + 1 - st.initialSize) := by
      exact_mod_cast hdiff
    have hstep : cGamma * (st.tree.size + 1 - st.initialSize) =
        cGamma + cGamma * (st.tree.size - st.initialSize) := by
      have : st.tree.size + 1 - st.initialSize = (st.tree.size - st.initialSize) + 1 := by omega
      rw [this, Nat.mul_add, Nat.mul_one, add_comm]
    unfold potential
    omega
  · simp only [h, ↓reduceIte, zero_add]
    unfold potential
    simp only [st', KDTree.size_insert, KDTree.deletedSize_insert]
    have hle := hwf.initialSize_le_size
    have hsub : st.tree.size + 1 - st.initialSize = (st.tree.size - st.initialSize) + 1 := by omega
    rw [hsub, Nat.mul_add, Nat.mul_one]
    omega

/-- Amortized rebuild-node inequality for `onlineDelete`: for any integer credit `cBeta` with
`1 - β ≤ cBeta * β` (e.g. `cBeta = 3` at `β = 0.3`), every lazy deletion pays amortized active-node
rebuild work at most `cBeta`. -/
theorem amortized_onlineDelete [NeZero d] (x : Instance d α) (st : OnlineKDTree d α)
    {cGamma cBeta : ℕ} (hcβ : 1 - st.beta ≤ (cBeta : ℝ) * st.beta) :
    st.onlineDeleteRebuildCost x + potential cGamma cBeta (st.onlineDelete x) ≤
      cBeta + potential cGamma cBeta st := by
  unfold onlineDeleteRebuildCost onlineDelete
  set st' : OnlineKDTree d α := ⟨st.tree.lazyDelete x, st.initialSize, st.gamma, st.beta⟩
  by_cases h : st'.shouldRebuildDeleted
  · simp only [h, ↓reduceIte, potential_rebuild, add_zero]
    have htrig : st.beta * (st.tree.size : ℝ) < (st'.tree.deletedSize : ℝ) := by
      simpa [st', shouldRebuildDeleted] using h
    have hpart : (st.tree.size : ℝ) =
        (st'.tree.activeSize : ℝ) + (st'.tree.deletedSize : ℝ) := by
      have h1 := st'.tree.size_eq_activeSize_add_deletedSize
      have h2 : st'.tree.size = st.tree.size := KDTree.size_lazyDelete x st.tree
      rw [h2] at h1
      exact_mod_cast h1
    have hact_le_cbeta : (st'.tree.activeSize : ℝ) ≤ (cBeta : ℝ) * (st'.tree.deletedSize : ℝ) := by
      have h1 : (st'.tree.activeSize : ℝ) < (1 - st.beta) * (st.tree.size : ℝ) := by linarith
      have h2 : (1 - st.beta) * (st.tree.size : ℝ) ≤
          (cBeta : ℝ) * (st.beta * (st.tree.size : ℝ)) := by
        have := mul_le_mul_of_nonneg_right hcβ (Nat.cast_nonneg st.tree.size)
        linarith
      have h3 : (cBeta : ℝ) * (st.beta * (st.tree.size : ℝ)) ≤
          (cBeta : ℝ) * (st'.tree.deletedSize : ℝ) :=
        mul_le_mul_of_nonneg_left (le_of_lt htrig) (Nat.cast_nonneg cBeta)
      linarith
    have hactNat : st'.tree.activeSize ≤ cBeta * st'.tree.deletedSize := by
      exact_mod_cast hact_le_cbeta
    have hdel_le : st'.tree.deletedSize ≤ st.tree.deletedSize + 1 :=
      KDTree.deletedSize_lazyDelete_le x st.tree
    have hmul_le : cBeta * st'.tree.deletedSize ≤ cBeta + cBeta * st.tree.deletedSize := by
      calc
        cBeta * st'.tree.deletedSize ≤ cBeta * (st.tree.deletedSize + 1) :=
          Nat.mul_le_mul_left cBeta hdel_le
        _ = cBeta + cBeta * st.tree.deletedSize := by ring
    unfold potential
    omega
  · simp only [h, ↓reduceIte, zero_add]
    unfold potential
    simp only [st', KDTree.size_lazyDelete]
    have hdel_le : (st.tree.lazyDelete x).deletedSize ≤ st.tree.deletedSize + 1 :=
      KDTree.deletedSize_lazyDelete_le x st.tree
    have hmul_le : cBeta * (st.tree.lazyDelete x).deletedSize ≤
        cBeta + cBeta * st.tree.deletedSize := by
      calc
        cBeta * (st.tree.lazyDelete x).deletedSize ≤ cBeta * (st.tree.deletedSize + 1) :=
          Nat.mul_le_mul_left cBeta hdel_le
        _ = cBeta + cBeta * st.tree.deletedSize := by ring
    omega

/-! ### Balance After Rebuild vs. Adversarial Insertions Between Rebuilds (`main.tex:233, 500`) -/

/-- Immediately after any rebuild on active instances with pairwise distinct coordinates, the
K-d tree is logarithmically balanced (`height ≤ Nat.log 2 activeSize + 1`). -/
theorem height_rebuild_le_log [NeZero d] {st : OnlineKDTree d α}
    (hdist : KDTree.DistinctCoords st.tree.activeList) :
    st.rebuild.tree.height ≤
      if st.tree.activeSize = 0 then 0 else Nat.log 2 st.tree.activeSize + 1 := by
  simpa [rebuild, KDTree.length_activeList] using KDTree.height_build_le_log hdist 0

/-- Helper: building a monotone right-spine instance at real value `k` in every coordinate. -/
private noncomputable def constInst (d : ℕ) (r : ℝ) : Instance d Unit :=
  ⟨WithLp.toLp 2 (fun _ : Fin d ↦ r), ()⟩

/-- Measure of the length of the rightmost spine of a K-d tree. -/
private def rightSpine : KDTree d α → ℕ
  | .empty => 0
  | .node _ _ _ _ r => 1 + rightSpine r

private lemma rightSpine_le_height (t : KDTree d α) : rightSpine t ≤ t.height := by
  induction t with
  | empty => simp [rightSpine]
  | node _ _ _ _ _ _ ihr =>
    simp only [rightSpine, KDTree.height_node]
    omega

private lemma rightSpine_insert_of_ge [NeZero d] {t : KDTree d Unit} {v : ℝ} (depth : ℕ)
    (hge : ∀ x ∈ t.toList, ∀ i : Fin d, x.features i ≤ v) :
    rightSpine (t.insert (constInst d v) depth) = rightSpine t + 1 := by
  induction t generalizing depth with
  | empty =>
    simp [KDTree.insert, rightSpine]
  | node inst s act l r _ ihr =>
    unfold KDTree.insert
    have hnotlt : ¬ (constInst d v).features s < inst.features s := by
      have hle := hge inst (by simp) s
      simpa [constInst] using not_lt_of_ge hle
    simp only [hnotlt, ↓reduceIte, rightSpine]
    have hge_r : ∀ x ∈ r.toList, ∀ i : Fin d, x.features i ≤ v := by
      intro x hx i
      exact hge x (by simp [hx]) i
    rw [ihr (depth + 1) hge_r]
    omega

/-- Sequential insertion of `m` strictly increasing instances `constInst d (start + 0), ...,
constInst d (start + m - 1)` into an `OnlineKDTree`. -/
private noncomputable def insertChain [NeZero d] (st : OnlineKDTree d Unit) (start : ℕ) :
    ℕ → OnlineKDTree d Unit
  | 0 => st
  | m + 1 => (insertChain st start m).onlineInsert (constInst d ((start + m : ℕ) : ℝ))

/-- **Precision note on balance between rebuilds (`main.tex:233, 500`)**: for any dimension
`d ≥ 1` and initial size `n₀ ≥ 2` with the paper's exact rebuild thresholds `γ = 2` and
`β = 3 / 10`, starting from a freshly built tree of size `n₀` and performing `n₀ - 1` monotone
online insertions produces a `WellFormed` `OnlineKDTree` that triggers zero rebuilds
(`size = 2 * n₀ - 1 < 2 * n₀`, `deletedSize = 0`) yet has height at least `n₀` (linear in `size`,
not `O(log size)`). This formalizes why the periodic rebuild criteria act as a practical balance
heuristic (`main.tex:500`) rather than a worst-case logarithmic height invariant. -/
theorem exists_unbalanced_wellFormed_between_rebuilds [NeZero d] {n₀ : ℕ} (hn₀ : 2 ≤ n₀) :
    ∃ st : OnlineKDTree d Unit,
      st.WellFormed ∧
      st.gamma = 2 ∧
      st.beta = 3 / 10 ∧
      st.initialSize = n₀ ∧
      st.tree.size = 2 * n₀ - 1 ∧
      st.tree.deletedSize = 0 ∧
      n₀ ≤ st.tree.height := by
  let initList : List (Instance d Unit) := (List.range n₀).map (fun i : ℕ ↦ constInst d (i : ℝ))
  let st₀ : OnlineKDTree d Unit := ofList initList 2 (3 / 10)
  have hwf₀ : st₀.WellFormed := wellFormed_ofList initList (by norm_num) (by norm_num) (by norm_num)
  have hinit_len : initList.length = n₀ := by simp [initList]
  have hinit_bound : ∀ x ∈ initList, ∀ i : Fin d, x.features i < (n₀ : ℝ) := by
    intro x hx i
    rw [List.mem_map] at hx
    rcases hx with ⟨j, hj, rfl⟩
    have hjlt : j < n₀ := List.mem_range.mp hj
    have hjR : (j : ℝ) < (n₀ : ℝ) := (Nat.cast_lt (α := ℝ)).mpr hjlt
    simpa [constInst] using hjR
  have hclaim : ∀ m ≤ n₀ - 1,
      let st := insertChain st₀ n₀ m
      st.WellFormed ∧
      st.gamma = 2 ∧
      st.beta = 3 / 10 ∧
      st.initialSize = n₀ ∧
      st.tree.size = n₀ + m ∧
      st.tree.deletedSize = 0 ∧
      (∀ x ∈ st.tree.toList, ∀ i : Fin d, x.features i < ((n₀ + m : ℕ) : ℝ)) ∧
      rightSpine st₀.tree + m ≤ rightSpine st.tree := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨hwf₀, rfl, rfl, hinit_len, by simp [insertChain, st₀, ofList, hinit_len],
        by simp [insertChain, st₀, ofList], ?_, by simp [insertChain]⟩
      intro x hx i
      have hms : x ∈ st₀.tree.toMultiset := KDTree.mem_toMultiset_iff.mpr hx
      rw [show st₀.tree = KDTree.build initList 0 from rfl, KDTree.toMultiset_build] at hms
      have hmem : x ∈ initList := Multiset.mem_coe.mp hms
      simpa using hinit_bound x hmem i
    | succ m ih =>
      obtain ⟨hwf_m, hγ_m, hβ_m, hinit_m, hsize_m, hdel_m, hbound_m, hspine_m⟩ :=
        ih (by omega)
      set prev := insertChain st₀ n₀ m
      set pt := constInst d ((n₀ + m : ℕ) : ℝ)
      have hwf_next : (prev.onlineInsert pt).WellFormed := wellFormed_onlineInsert pt hwf_m
      have hno_reb : ¬ (⟨prev.tree.insert pt 0, prev.initialSize, prev.gamma, prev.beta⟩ :
          OnlineKDTree d Unit).shouldRebuildSize := by
        unfold shouldRebuildSize
        simp only [KDTree.size_insert, hsize_m, hinit_m, hγ_m, not_and, not_le]
        intro _
        have hlt : n₀ + m + 1 < 2 * n₀ := by omega
        have hltR : ((n₀ + m + 1 : ℕ) : ℝ) < ((2 * n₀ : ℕ) : ℝ) := Nat.cast_lt.mpr hlt
        push_cast at hltR ⊢
        linarith
      have hstep_eq : insertChain st₀ n₀ (m + 1) =
          ⟨prev.tree.insert pt 0, prev.initialSize, prev.gamma, prev.beta⟩ := by
        change prev.onlineInsert pt = _
        unfold onlineInsert
        simp [hno_reb]
      refine ⟨hwf_next, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hstep_eq]; exact hγ_m
      · rw [hstep_eq]; exact hβ_m
      · rw [hstep_eq]; exact hinit_m
      · rw [hstep_eq]; simp [hsize_m]; omega
      · rw [hstep_eq]; simp [hdel_m]
      · rw [hstep_eq]
        intro x hx i
        rw [KDTree.mem_toList_insert_iff] at hx
        rcases hx with rfl | hx
        · simp only [pt, constInst, WithLp.ofLp_toLp]
          exact Nat.cast_lt.mpr (by omega)
        · exact lt_trans (hbound_m x hx i) (Nat.cast_lt.mpr (by omega))
      · rw [hstep_eq]
        have hge : ∀ x ∈ prev.tree.toList, ∀ i : Fin d, x.features i ≤ ((n₀ + m : ℕ) : ℝ) :=
          fun x hx i ↦ le_of_lt (hbound_m x hx i)
        have hsp := rightSpine_insert_of_ge (t := prev.tree) (v := ((n₀ + m : ℕ) : ℝ)) 0 hge
        change rightSpine st₀.tree + (m + 1) ≤ rightSpine (prev.tree.insert pt 0)
        rw [hsp]
        omega
  obtain ⟨hwf, hγ, hβ, hinit, hsize, hdel, _, hspine⟩ := hclaim (n₀ - 1) (le_refl _)
  have hsp0 : 1 ≤ rightSpine st₀.tree := by
    cases htree : st₀.tree with
    | empty =>
      have hsz : st₀.tree.size = n₀ := by simp [st₀, ofList, hinit_len]
      rw [htree, KDTree.size_empty] at hsz
      omega
    | node _ _ _ _ _ =>
      simp [rightSpine]
  refine ⟨insertChain st₀ n₀ (n₀ - 1), hwf, hγ, hβ, hinit, by omega, hdel, ?_⟩
  have hle := rightSpine_le_height (insertChain st₀ n₀ (n₀ - 1)).tree
  omega

end OnlineKDTree

end Papers.arxiv_2606_02752
