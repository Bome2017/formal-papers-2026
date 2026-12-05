module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debanjan Dutta, Anish Chakrabarty, Swagatam
   Das, "Chain-of-Thought Shows the Path to a Tree: Realizing Branching Complexity",
   arXiv:2608.11716, https://arxiv.org/abs/2608.11716. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Enumerative.DyckWord

import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Linarith

/-!
# Ordered Trees, Dyck Path Bijection, Height/Width Identifiability, and Strahler Recurrence

This module formalizes Section 2.2 (`ssec:prelimtrees`), Appendix B (`app:maintextprelim`),
and Observation 2 (`obs:dynamicstrdfs`) of `arXiv:2608.11716`.

## Main definitions

* `OrderedTree`: finite rooted ordered (plane) trees `node (children : List OrderedTree)`.
* `OrderedTree.height`, `OrderedTree.width`, `OrderedTree.strahler`: height, width, and Strahler
  number of an ordered tree.
* `OrderedTree.toDyck` (`φ`) and `dyckToTree` (`ψ`): mutually inverse maps between `OrderedTree`
  and Mathlib's `DyckWord`.
* `dyckOrdinate`, `dyckMaxOrdinate`, `dyckUpStepCount`: lattice-path geometry of a `DyckWord`.
* `strahlerStep`, `strahlerFold`: dynamic Strahler folding along DFS / Dyck paths (Observation 2).

## Main results

* `orderedTreeEquivDyckWord`, `orderedTreeNumNodesEquivDyckWord`: Lemma `lem:bijectionpathtree`
  (`main.tex:478-481`, `650-654`).
* `height_eq_dyckMaxOrdinate`: Proposition `prop:heightpathtree` (`main.tex:485-488`, `656-673`).
* `width_eq_max_dyckUpStepCount`: Proposition `prop:widthpathtree` (`main.tex:490-493`, `675-694`).
* `strahlerFold_fst_eq_listStrahler`: Observation 2 (`obs:dynamicstrdfs`, `main.tex:451-474`).
* `dyck_toList_zero`, `dyck_toList_add`, `dyck_toList_nest`, `dyckWord_count_U_eq_semilength`:
  list-coercion rewrite lemmas for `DyckWord` reused across `PathAlgorithms` and `PathStrahlerDyn`.
-/

public section

namespace Papers.arxiv_2608_11716

theorem dyck_toList_zero : ((0 : DyckWord) : List DyckStep) = [] :=
  DyckWord.toList_eq_nil.mpr rfl

theorem dyck_toList_add (p q : DyckWord) :
    ((p + q : DyckWord) : List DyckStep) = (p : List DyckStep) ++ (q : List DyckStep) :=
  rfl

theorem dyck_toList_nest (p : DyckWord) :
    (p.nest : List DyckStep) = [.U] ++ (p : List DyckStep) ++ [.D] :=
  rfl

theorem dyckWord_count_U_eq_semilength (w : DyckWord) : w.toList.count .U = w.semilength :=
  rfl

/-! ### Section 1: Finite Ordered Trees and Branching Complexity -/

/-- A finite rooted ordered (plane) tree: a root together with an ordered list of child
subtrees. -/
inductive OrderedTree : Type
  | node (children : List OrderedTree) : OrderedTree
  deriving Inhabited

/-- Structural induction principle for `OrderedTree`. -/
theorem OrderedTree.ind {P : OrderedTree → Prop}
    (h : ∀ cs : List OrderedTree, (∀ c ∈ cs, P c) → P (.node cs)) : ∀ t, P t
  | .node cs =>
      h cs fun c hc ↦
        have : sizeOf c < sizeOf (OrderedTree.node cs) := by
          have hmem : sizeOf c < sizeOf cs := List.sizeOf_lt_of_mem hc
          simp only [OrderedTree.node.sizeOf_spec]
          omega
        OrderedTree.ind h c
termination_by t => sizeOf t

/-- Number of vertices of an `OrderedTree`. -/
def OrderedTree.numNodes : OrderedTree → ℕ
  | .node cs => 1 + numNodesList cs
where
  /-- Total vertices in a forest. -/
  numNodesList : List OrderedTree → ℕ
    | [] => 0
    | c :: cs => c.numNodes + numNodesList cs

@[simp]
theorem OrderedTree.numNodes_nil : (OrderedTree.node []).numNodes = 1 := by
  rfl

theorem OrderedTree.numNodes_cons (c : OrderedTree) (cs : List OrderedTree) :
    (OrderedTree.node (c :: cs)).numNodes = c.numNodes + (OrderedTree.node cs).numNodes := by
  simp only [OrderedTree.numNodes, OrderedTree.numNodes.numNodesList]
  omega

theorem OrderedTree.numNodes_pos (t : OrderedTree) : 1 ≤ t.numNodes := by
  cases t with
  | node cs =>
      simp only [OrderedTree.numNodes]
      omega

/-- Height `ht(G_T)` of an `OrderedTree`: maximum number of edges on a root-to-vertex path. -/
def OrderedTree.height : OrderedTree → ℕ
  | .node cs => heightList cs
where
  /-- Maximum `1 + height c` over a list of child subtrees (`0` if empty). -/
  heightList : List OrderedTree → ℕ
    | [] => 0
    | c :: cs => max (c.height + 1) (heightList cs)

@[simp]
theorem OrderedTree.height_nil : (OrderedTree.node []).height = 0 := by
  rfl

theorem OrderedTree.height_cons (c : OrderedTree) (cs : List OrderedTree) :
    (OrderedTree.node (c :: cs)).height = max (c.height + 1) (OrderedTree.node cs).height := by
  rfl

theorem OrderedTree.height_pos_of_two_le_numNodes {t : OrderedTree} (h : 2 ≤ t.numNodes) :
    1 ≤ t.height := by
  cases t with
  | node cs =>
      cases cs with
      | nil => simp at h
      | cons c cs' =>
          rw [OrderedTree.height_cons]
          omega

theorem OrderedTree.height_lt_numNodes (t : OrderedTree) : t.height < t.numNodes := by
  induction t using OrderedTree.ind with
  | h cs ih =>
      induction cs with
      | nil => simp
      | cons c cs' ihs =>
          rw [OrderedTree.height_cons, OrderedTree.numNodes_cons]
          have hc : c.height < c.numNodes := ih c (by simp)
          have hcs : (OrderedTree.node cs').height < (OrderedTree.node cs').numNodes :=
            ihs fun x hx ↦ ih x (by simp [hx])
          have hpos : 1 ≤ (OrderedTree.node cs').numNodes := (OrderedTree.node cs').numNodes_pos
          have hcpos : 1 ≤ c.numNodes := c.numNodes_pos
          omega

/-- Number of vertices at depth `k` in an `OrderedTree`. -/
def OrderedTree.levelCount : OrderedTree → ℕ → ℕ
  | .node _, 0 => 1
  | .node cs, k + 1 => levelCountList cs k
where
  /-- Sum of `levelCount c k` over a forest. -/
  levelCountList : List OrderedTree → ℕ → ℕ
    | [], _ => 0
    | c :: cs, k => c.levelCount k + levelCountList cs k

@[simp]
theorem OrderedTree.levelCount_zero (t : OrderedTree) : t.levelCount 0 = 1 := by
  cases t; rfl

@[simp]
theorem OrderedTree.levelCount_nil_succ (k : ℕ) :
    (OrderedTree.node []).levelCount (k + 1) = 0 := by
  rfl

theorem OrderedTree.levelCount_cons_succ (c : OrderedTree) (cs : List OrderedTree) (k : ℕ) :
    (OrderedTree.node (c :: cs)).levelCount (k + 1) =
      c.levelCount k + (OrderedTree.node cs).levelCount (k + 1) := by
  rfl

theorem OrderedTree.levelCount_eq_zero_of_height_lt (t : OrderedTree) :
    ∀ {k : ℕ}, t.height < k → t.levelCount k = 0 := by
  induction t using OrderedTree.ind with
  | h cs ih =>
      intro k hk
      cases k with
      | zero => omega
      | succ k' =>
          induction cs with
          | nil => rfl
          | cons c cs' ihs =>
              rw [OrderedTree.height_cons] at hk
              rw [OrderedTree.levelCount_cons_succ]
              have h1 : c.levelCount k' = 0 := ih c (by simp) (by omega)
              have h2 : (OrderedTree.node cs').levelCount (k' + 1) = 0 :=
                ihs (fun x hx ↦ ih x (by simp [hx])) (by omega)
              omega

/-- Width `wd(G_T) = max_{k ≥ 0} |{v : depth(v) = k}|` of an `OrderedTree`. -/
def OrderedTree.width (t : OrderedTree) : ℕ :=
  ((List.range (t.height + 1)).map t.levelCount).foldr max 0

theorem foldr_max_le_iff {l : List ℕ} {m : ℕ} :
    l.foldr max 0 ≤ m ↔ ∀ x ∈ l, x ≤ m := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.foldr_cons, max_le_iff, List.mem_cons, forall_eq_or_imp, ih]

theorem le_foldr_max_of_mem {l : List ℕ} {x : ℕ} (hx : x ∈ l) :
    x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
      simp only [List.mem_cons] at hx
      simp only [List.foldr_cons]
      rcases hx with rfl | ht
      · exact le_max_left _ _
      · exact (ih ht).trans (le_max_right _ _)

theorem exists_mem_eq_foldr_max {l : List ℕ} (hl : l ≠ []) :
    ∃ x ∈ l, x = l.foldr max 0 := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a t ih =>
      cases t with
      | nil => exact ⟨a, by simp, by simp⟩
      | cons b t' =>
          obtain ⟨y, hy, hyeq⟩ := ih (by simp)
          set m := (b :: t').foldr max 0
          have hm : (a :: b :: t').foldr max 0 = max a m := rfl
          rw [hm]
          rcases le_total a m with h | h
          · exact ⟨y, List.mem_cons_of_mem a hy, by rw [max_eq_right h, hyeq]⟩
          · exact ⟨a, List.mem_cons_self, by rw [max_eq_left h]⟩

theorem OrderedTree.levelCount_le_width (t : OrderedTree) (k : ℕ) :
    t.levelCount k ≤ t.width := by
  by_cases hk : k ≤ t.height
  · unfold OrderedTree.width
    exact le_foldr_max_of_mem
      (List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩)
  · rw [t.levelCount_eq_zero_of_height_lt (by omega)]
    exact Nat.zero_le _

theorem OrderedTree.width_pos (t : OrderedTree) : 1 ≤ t.width := by
  simpa using t.levelCount_le_width 0

theorem OrderedTree.width_eq_max_pos_levels {t : OrderedTree} (hn : 2 ≤ t.numNodes) :
    t.width = ((List.range t.height).map (fun j ↦ t.levelCount (j + 1))).foldr max 0 := by
  have hht : 1 ≤ t.height := t.height_pos_of_two_le_numNodes hn
  have h1pos : 1 ≤ t.levelCount 1 := by
    cases t with
    | node cs =>
        cases cs with
        | nil => simp at hn
        | cons c cs' =>
            rw [OrderedTree.levelCount_cons_succ, c.levelCount_zero]
            omega
  apply le_antisymm
  · unfold OrderedTree.width
    rw [foldr_max_le_iff]
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    rw [List.mem_range] at hk
    cases k with
    | zero =>
        rw [t.levelCount_zero]
        exact h1pos.trans (le_foldr_max_of_mem
          (List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩))
    | succ j =>
        exact le_foldr_max_of_mem (List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩)
  · rw [foldr_max_le_iff]
    intro x hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    exact t.levelCount_le_width (j + 1)

/-! ### Section 2: Strahler Number and Observation 2 (`obs:dynamicstrdfs`) -/

/-- Recursive Strahler aggregation on a list of child Strahler numbers (`main.tex:443-449`):
`0` for an empty list (leaf), else `M + 1` if at least two entries attain `M = max xs`, else `M`.
-/
def listStrahler (xs : List ℕ) : ℕ :=
  if xs = [] then 0
  else
    let M := xs.foldr max 0
    if 2 ≤ xs.count M then M + 1 else M

/-- Strahler number `st(G_T)` of an `OrderedTree`. -/
def OrderedTree.strahler : OrderedTree → ℕ
  | .node cs => listStrahler (strahlerAux cs)
where
  /-- Map `strahler` over a child list. -/
  strahlerAux : List OrderedTree → List ℕ
    | [] => []
    | c :: cs => c.strahler :: strahlerAux cs

theorem OrderedTree.strahler_node (cs : List OrderedTree) :
    (OrderedTree.node cs).strahler = listStrahler (cs.map OrderedTree.strahler) := by
  have haux : ∀ l : List OrderedTree, OrderedTree.strahler.strahlerAux l =
      l.map OrderedTree.strahler := by
    intro l
    induction l with
    | nil => rfl
    | cons c l ih => simp [OrderedTree.strahler.strahlerAux, ih]
  simp only [OrderedTree.strahler, haux]

@[simp]
theorem OrderedTree.strahler_leaf : (OrderedTree.node []).strahler = 0 := by
  rfl

/-- Binary-tree reduction (`main.tex:450`):
`st(node [t₁, t₂]) = max (min (st t₁) (st t₂) + 1) (max (st t₁) (st t₂))`. -/
theorem OrderedTree.strahler_binary (t₁ t₂ : OrderedTree) :
    (OrderedTree.node [t₁, t₂]).strahler =
      max (min t₁.strahler t₂.strahler + 1) (max t₁.strahler t₂.strahler) := by
  rw [OrderedTree.strahler_node]
  simp only [List.map_cons, List.map_nil, listStrahler, List.cons_ne_nil, ↓reduceIte,
    List.foldr_cons, List.foldr_nil, max_zero]
  generalize t₁.strahler = a
  generalize t₂.strahler = b
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have hmax : max a b = b := max_eq_right hlt.le
    have hmin : min a b = a := min_eq_left hlt.le
    have hne : a ≠ b := hlt.ne
    have hcnt : ([a, b] : List ℕ).count b = 1 := by simp [hne]
    rw [hmax, hmin, hcnt]
    simp only [show ¬ (2 ≤ 1) by omega, ↓reduceIte]
    omega
  · simp only [max_self, min_self]
    have hcnt : ([a, a] : List ℕ).count a = 2 := by simp
    rw [hcnt]
    simp
  · have hmax : max a b = a := max_eq_left hgt.le
    have hmin : min a b = b := min_eq_right hgt.le
    have hne : b ≠ a := hgt.ne
    have hcnt : ([a, b] : List ℕ).count a = 1 := by simp [hne]
    rw [hmax, hmin, hcnt]
    simp only [show ¬ (2 ≤ 1) by omega, ↓reduceIte]
    omega

/-- Single-step dynamic Strahler accumulator update of Observation 2 (`eq:dynamicstrdfs`,
`main.tex:454-473`): folds a newly completed child's Strahler number `s` into `(M, c)`. -/
def strahlerStep (acc : ℕ × ℕ) (s : ℕ) : ℕ × ℕ :=
  let (M, c) := acc
  if s < M then (M, c)
  else if s = M then (M + if 1 ≤ c then 1 else 0, if c = 0 then 1 else 0)
  else (s, 1)

/-- Fold `strahlerStep` over a list of child Strahler numbers starting from `(0, 0)`. -/
def strahlerFold (xs : List ℕ) : ℕ × ℕ :=
  xs.foldl strahlerStep (0, 0)

theorem strahlerFold_eq (xs : List ℕ) : strahlerFold xs = xs.foldl strahlerStep (0, 0) := by
  rfl

theorem strahlerStep_eq (acc : ℕ × ℕ) (s : ℕ) :
    strahlerStep acc s =
      if s < acc.1 then acc
      else if s = acc.1 then (acc.1 + if 1 ≤ acc.2 then 1 else 0, if acc.2 = 0 then 1 else 0)
      else (s, 1) := by
  rcases acc with ⟨M, c⟩; rfl

/-- Exact invariant maintained by `strahlerFold xs = (M, c)`. -/
def StrahlerFoldInv (xs : List ℕ) (acc : ℕ × ℕ) : Prop :=
  acc.2 ≤ 1 ∧
  (acc.2 = 0 → (xs = [] ∧ acc.1 = 0) ∨
    (1 ≤ acc.1 ∧ (∀ x ∈ xs, x < acc.1) ∧ 2 ≤ xs.count (acc.1 - 1))) ∧
  (acc.2 = 1 → (∀ x ∈ xs, x ≤ acc.1) ∧ xs.count acc.1 = 1)

theorem strahlerFoldInv_step {xs : List ℕ} {acc : ℕ × ℕ} (hinv : StrahlerFoldInv xs acc) (s : ℕ) :
    StrahlerFoldInv (xs ++ [s]) (strahlerStep acc s) := by
  rcases acc with ⟨M, c⟩
  rcases hinv with ⟨hc_le, hc0, hc1⟩
  dsimp only at hc_le hc0 hc1
  unfold strahlerStep
  dsimp only
  by_cases hlt : s < M
  · simp only [hlt, ↓reduceIte, StrahlerFoldInv]
    refine ⟨hc_le, fun h0 ↦ ?_, fun h1 ↦ ?_⟩
    · rcases hc0 h0 with ⟨_, rfl⟩ | ⟨hM1, hall, hcnt⟩
      · omega
      · right
        refine ⟨hM1, fun x hx ↦ ?_, ?_⟩
        · simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact hall x hx
          · exact hlt
        · rw [List.count_append]
          omega
    · obtain ⟨hall, hcnt⟩ := hc1 h1
      refine ⟨fun x hx ↦ ?_, ?_⟩
      · simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hall x hx
        · exact hlt.le
      · rw [List.count_append, hcnt, List.count_singleton]
        have hne : s ≠ M := hlt.ne
        simp [hne]
  · by_cases heq : s = M
    · subst heq
      simp only [hlt, ↓reduceIte]
      by_cases hcz : c = 0
      · simp only [hcz, show ¬ (1 ≤ 0) by omega, ↓reduceIte, add_zero, StrahlerFoldInv]
        refine ⟨le_rfl, fun h ↦ by omega, fun _ ↦ ?_⟩
        rcases hc0 hcz with ⟨rfl, rfl⟩ | ⟨_, hall, _⟩
        · simp
        · refine ⟨fun x hx ↦ ?_, ?_⟩
          · simp only [List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · exact (hall x hx).le
            · exact le_rfl
          · rw [List.count_append, List.count_singleton_self]
            have h0 : xs.count s = 0 := List.count_eq_zero.mpr fun hm ↦ (hall s hm).ne rfl
            omega
      · have hc_one : c = 1 := by omega
        simp only [hc_one, le_rfl, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega, StrahlerFoldInv]
        refine ⟨Nat.zero_le 1, fun _ ↦ ?_, fun h ↦ by omega⟩
        obtain ⟨hall, hcnt⟩ := hc1 hc_one
        right
        refine ⟨by omega, fun x hx ↦ ?_, ?_⟩
        · simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact Nat.lt_succ_of_le (hall x hx)
          · exact Nat.lt_succ_self _
        · rw [Nat.add_sub_cancel, List.count_append, List.count_singleton_self, hcnt]
    · have hgt : M < s := by omega
      simp only [hlt, heq, ↓reduceIte, StrahlerFoldInv]
      refine ⟨le_rfl, fun h ↦ by omega, fun _ ↦ ?_⟩
      have hall_le : ∀ x ∈ xs, x ≤ M := by
        intro x hx
        by_cases hcz : c = 0
        · rcases hc0 hcz with ⟨rfl, _⟩ | ⟨_, hall, _⟩
          · simp at hx
          · exact (hall x hx).le
        · exact (hc1 (by omega)).1 x hx
      refine ⟨fun x hx ↦ ?_, ?_⟩
      · simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact (hall_le x hx).trans hgt.le
        · exact le_rfl
      · rw [List.count_append, List.count_singleton_self]
        have h0 : xs.count s = 0 :=
          List.count_eq_zero.mpr fun hm ↦ not_lt_of_ge (hall_le s hm) hgt
        omega

theorem strahlerFold_inv (xs : List ℕ) : StrahlerFoldInv xs (strahlerFold xs) := by
  have hgen : ∀ (pre suf : List ℕ) (acc : ℕ × ℕ),
      StrahlerFoldInv pre acc → StrahlerFoldInv (pre ++ suf) (suf.foldl strahlerStep acc) := by
    intro pre suf
    induction suf generalizing pre with
    | nil => intro acc h; simpa using h
    | cons s suf ih =>
        intro acc h
        simp only [List.foldl_cons]
        have h1 := strahlerFoldInv_step h s
        simpa [List.append_assoc] using ih (pre ++ [s]) (strahlerStep acc s) h1
  have hbase : StrahlerFoldInv [] (0, 0) :=
    ⟨Nat.zero_le 1, fun _ ↦ Or.inl ⟨rfl, rfl⟩, fun h ↦ by omega⟩
  simpa [strahlerFold] using hgen [] xs (0, 0) hbase

/-- Observation 2 (`obs:dynamicstrdfs`, `main.tex:451-474`): the running pair `(M, c)` computed by
`strahlerFold` satisfies `c ∈ {0, 1}`. -/
theorem strahlerFold_snd_le_one (xs : List ℕ) : (strahlerFold xs).2 ≤ 1 :=
  (strahlerFold_inv xs).1

/-- Observation 2 (`obs:dynamicstrdfs`, `main.tex:451-474`): `strahlerFold xs` computes
`listStrahler xs` exactly in its first coordinate (and since `c ≤ 1`,
`M + 1[c ≥ 2] = M = listStrahler xs`). -/
theorem strahlerFold_fst_eq_listStrahler (xs : List ℕ) :
    (strahlerFold xs).1 = listStrahler xs := by
  obtain ⟨hc_le, hc0, hc1⟩ := strahlerFold_inv xs
  set M := (strahlerFold xs).1
  set c := (strahlerFold xs).2
  by_cases hcz : c = 0
  · rcases hc0 hcz with ⟨rfl, hM0⟩ | ⟨hM1, hall, hcnt⟩
    · simp [listStrahler, hM0]
    · have hne : xs ≠ [] := by
        intro hnil; subst hnil; simp at hcnt
      have hmax : xs.foldr max 0 = M - 1 := by
        apply le_antisymm
        · rw [foldr_max_le_iff]
          intro x hx; have := hall x hx; omega
        · have hmem : M - 1 ∈ xs := List.count_pos_iff.mp (by omega)
          exact le_foldr_max_of_mem hmem
      unfold listStrahler
      simp only [hne, ↓reduceIte, hmax, hcnt]
      omega
  · have hc_one : c = 1 := by omega
    obtain ⟨hall, hcnt⟩ := hc1 hc_one
    have hne : xs ≠ [] := by
      intro hnil; subst hnil; simp at hcnt
    have hmax : xs.foldr max 0 = M := by
      apply le_antisymm
      · rw [foldr_max_le_iff]; exact hall
      · exact le_foldr_max_of_mem (List.count_pos_iff.mp (by omega))
    unfold listStrahler
    simp only [hne, ↓reduceIte, hmax, hcnt, show ¬ (2 ≤ 1) by omega]

theorem strahler_eq_strahlerFold_fst (t : OrderedTree) :
    t.strahler = (strahlerFold (match t with | .node cs => cs.map OrderedTree.strahler)).1 := by
  cases t with
  | node cs =>
      rw [strahlerFold_fst_eq_listStrahler, OrderedTree.strahler_node]

/-- Upper bound `st(t) ≤ numNodes t` (used for choosing `λ` in `thm:cotpathstrahler`). -/
theorem OrderedTree.strahler_le_numNodes (t : OrderedTree) : t.strahler ≤ t.numNodes := by
  induction t using OrderedTree.ind with
  | h cs ih =>
      rw [OrderedTree.strahler_node]
      cases cs with
      | nil => simp [listStrahler]
      | cons c cs' =>
          have hne : (c :: cs').map OrderedTree.strahler ≠ [] := by simp
          unfold listStrahler
          simp only [hne, ↓reduceIte]
          set xs := (c :: cs').map OrderedTree.strahler
          obtain ⟨y, hy, hyeq⟩ := exists_mem_eq_foldr_max hne
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
          have hu_le : u.strahler ≤ u.numNodes := ih u hu
          have hsum : ∀ (l : List OrderedTree), ∀ w ∈ l,
              w.numNodes ≤ (OrderedTree.node l).numNodes - 1 := by
            intro l
            induction l with
            | nil => intro w hw; simp at hw
            | cons a l' ihl =>
                intro w hw
                simp only [List.mem_cons] at hw
                rw [OrderedTree.numNodes_cons]
                have hpos := (OrderedTree.node l').numNodes_pos
                have hapos := a.numNodes_pos
                rcases hw with rfl | hw'
                · omega
                · have := ihl w hw'; omega
          have hule : u.numNodes ≤ (OrderedTree.node (c :: cs')).numNodes - 1 := hsum _ u hu
          have hpos := (OrderedTree.node (c :: cs')).numNodes_pos
          rw [← hyeq]
          split_ifs <;> omega

/-! ### Section 3: Bijection Between Ordered Trees and Dyck Words (`lem:bijectionpathtree`) -/

/-- Forward map `φ : OrderedTree → DyckWord` (`main.tex:476, 653`):
`φ(node [t₁, ..., t_k]) = U φ(t₁) D ⋯ U φ(t_k) D`. -/
def OrderedTree.toDyck : OrderedTree → DyckWord
  | .node cs => toDyckList cs
where
  /-- Map a forest of ordered trees to a concatenated `DyckWord`. -/
  toDyckList : List OrderedTree → DyckWord
    | [] => 0
    | c :: cs => c.toDyck.nest + toDyckList cs

@[simp]
theorem OrderedTree.toDyck_nil : (OrderedTree.node []).toDyck = 0 := by
  rfl

theorem OrderedTree.toDyck_cons (c : OrderedTree) (cs : List OrderedTree) :
    (OrderedTree.node (c :: cs)).toDyck = c.toDyck.nest + (OrderedTree.node cs).toDyck := by
  rfl

/-- Inverse forest map `dyckToForest : DyckWord → List OrderedTree`, decomposing a Dyck word
via `insidePart` and `outsidePart`. -/
def dyckToForest (w : DyckWord) : List OrderedTree :=
  if w = 0 then []
  else OrderedTree.node (dyckToForest w.insidePart) :: dyckToForest w.outsidePart
termination_by w.semilength
decreasing_by
  · exact DyckWord.semilength_insidePart_lt ‹_›
  · exact DyckWord.semilength_outsidePart_lt ‹_›

/-- Inverse map `ψ : DyckWord → OrderedTree` (`main.tex:476, 653`). -/
def dyckToTree (w : DyckWord) : OrderedTree :=
  OrderedTree.node (dyckToForest w)

theorem dyckToTree_eq (w : DyckWord) : dyckToTree w = OrderedTree.node (dyckToForest w) := by
  rfl

@[simp]
theorem dyckToForest_zero : dyckToForest 0 = [] := by
  rw [dyckToForest]
  simp

@[simp]
theorem dyckToTree_zero : dyckToTree 0 = OrderedTree.node [] := by
  simp [dyckToTree]

theorem dyckToForest_nest_add (p q : DyckWord) :
    dyckToForest (p.nest + q) = dyckToTree p :: dyckToForest q := by
  have hne : p.nest + q ≠ 0 := by
    intro h0
    have := congrArg DyckWord.semilength h0
    simp at this
  rw [dyckToForest, ite_eq_right hne]
  have hin : (p.nest + q).insidePart = p := by
    rw [DyckWord.insidePart_add DyckWord.nest_ne_zero, DyckWord.insidePart_nest]
  have hout : (p.nest + q).outsidePart = q := by
    rw [DyckWord.outsidePart_add DyckWord.nest_ne_zero, DyckWord.outsidePart_nest, zero_add]
  rw [hin, hout]
  rfl

theorem toDyck_dyckToTree (w : DyckWord) : (dyckToTree w).toDyck = w := by
  by_cases h : w = 0
  · subst h; simp
  · have hdecomp : w.insidePart.nest + w.outsidePart = w :=
      DyckWord.nest_insidePart_add_outsidePart h
    have hin : (dyckToTree w.insidePart).toDyck = w.insidePart :=
      toDyck_dyckToTree w.insidePart
    have hout : (dyckToTree w.outsidePart).toDyck = w.outsidePart :=
      toDyck_dyckToTree w.outsidePart
    calc
      (dyckToTree w).toDyck
          = (dyckToTree (w.insidePart.nest + w.outsidePart)).toDyck := by rw [hdecomp]
      _ = (OrderedTree.node (dyckToTree w.insidePart :: dyckToForest w.outsidePart)).toDyck := by
            simp [dyckToTree, dyckToForest_nest_add]
      _ = (dyckToTree w.insidePart).toDyck.nest + (dyckToTree w.outsidePart).toDyck := rfl
      _ = w.insidePart.nest + w.outsidePart := by rw [hin, hout]
      _ = w := hdecomp
termination_by w.semilength
decreasing_by
  · exact DyckWord.semilength_insidePart_lt h
  · exact DyckWord.semilength_outsidePart_lt h

theorem dyckToTree_toDyck (t : OrderedTree) : dyckToTree t.toDyck = t := by
  induction t using OrderedTree.ind with
  | h cs ih =>
      induction cs with
      | nil => simp
      | cons c cs' ihs =>
          rw [OrderedTree.toDyck_cons]
          have h1 : dyckToTree c.toDyck = c := ih c (by simp)
          have h2 : dyckToTree (OrderedTree.node cs').toDyck = OrderedTree.node cs' :=
            ihs fun x hx ↦ ih x (by simp [hx])
          have h2f : dyckToForest (OrderedTree.node cs').toDyck = cs' := by
            injection h2
          rw [dyckToTree, dyckToForest_nest_add, h1, h2f]

theorem semilength_toDyck (t : OrderedTree) : t.toDyck.semilength + 1 = t.numNodes := by
  induction t using OrderedTree.ind with
  | h cs ih =>
      induction cs with
      | nil => simp
      | cons c cs' ihs =>
          rw [OrderedTree.toDyck_cons, OrderedTree.numNodes_cons, DyckWord.semilength_add,
            DyckWord.semilength_nest]
          have hc := ih c (by simp)
          have hcs := ihs fun x hx ↦ ih x (by simp [hx])
          omega

theorem numNodes_dyckToTree (w : DyckWord) : (dyckToTree w).numNodes = w.semilength + 1 := by
  have h := semilength_toDyck (dyckToTree w)
  rw [toDyck_dyckToTree] at h
  exact h.symm

/-- Global bijection `OrderedTree ≃ DyckWord` (`φ` and `ψ`). -/
def orderedTreeEquivDyckWord : OrderedTree ≃ DyckWord where
  toFun := OrderedTree.toDyck
  invFun := dyckToTree
  left_inv := dyckToTree_toDyck
  right_inv := toDyck_dyckToTree

/-- Lemma 1 (`lem:bijectionpathtree`, `main.tex:478-481`, `650-654`): `φ` and `ψ` restrict to
mutually inverse bijections between `n`-vertex ordered trees and Dyck words of semilength `n - 1`
(length `2(n - 1)`), for all `n ≥ 1`. -/
def orderedTreeNumNodesEquivDyckWord (n : ℕ) (hn : 1 ≤ n) :
    { t : OrderedTree // t.numNodes = n } ≃ { w : DyckWord // w.semilength = n - 1 } :=
  orderedTreeEquivDyckWord.subtypeEquiv fun t ↦ by
    have h := semilength_toDyck t
    change t.numNodes = n ↔ t.toDyck.semilength = n - 1
    omega

theorem dyckToTree_injective : Function.Injective dyckToTree :=
  orderedTreeEquivDyckWord.symm.injective

/-! ### Section 4: Lattice-Path Geometry, Height & Width (`prop:heightpathtree`,
`prop:widthpathtree`) -/

/-- Ordinate `s_i` of the Dyck path after `i` steps: `count U - count D` in `w.take i`. -/
def dyckOrdinate (w : DyckWord) (i : ℕ) : ℕ :=
  (w.toList.take i).count .U - (w.toList.take i).count .D

theorem dyckOrdinate_eq (w : DyckWord) (i : ℕ) :
    dyckOrdinate w i = (w.toList.take i).count .U - (w.toList.take i).count .D := by
  rfl

/-- Signed step value `q ∈ {+1, -1}` of a `DyckStep`. -/
def dyckStepSign : DyckStep → ℝ
  | .U => 1
  | .D => -1

@[simp]
theorem dyckStepSign_U : dyckStepSign .U = 1 := by rfl

@[simp]
theorem dyckStepSign_D : dyckStepSign .D = -1 := by rfl

theorem dyckStepSign_mem (s : DyckStep) : dyckStepSign s = 1 ∨ dyckStepSign s = -1 := by
  cases s <;> simp

@[simp]
theorem dyckOrdinate_zero (w : DyckWord) : dyckOrdinate w 0 = 0 := by
  simp [dyckOrdinate]

theorem dyckOrdinate_length (w : DyckWord) : dyckOrdinate w w.toList.length = 0 := by
  simp [dyckOrdinate, w.count_U_eq_count_D]

theorem dyckOrdinate_le_semilength (w : DyckWord) (i : ℕ) : dyckOrdinate w i ≤ w.semilength := by
  unfold dyckOrdinate DyckWord.semilength
  have hsub : (w.toList.take i).count .U ≤ w.toList.count .U := by
    conv_rhs => rw [← List.take_append_drop i w.toList]
    rw [List.count_append]
    omega
  omega

theorem dyckOrdinate_succ_U {w : DyckWord} {i : ℕ} (hi : i < w.toList.length)
    (hU : w.toList[i] = .U) :
    dyckOrdinate w (i + 1) = dyckOrdinate w i + 1 := by
  unfold dyckOrdinate
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, hU,
    List.count_append, List.count_append]
  have hle := w.count_D_le_count_U i
  simp only [List.count_singleton_self, List.count_singleton, beq_iff_eq, reduceCtorEq, ↓reduceIte]
  omega

theorem dyckOrdinate_succ_D {w : DyckWord} {i : ℕ} (hi : i < w.toList.length)
    (hD : w.toList[i] = .D) :
    1 ≤ dyckOrdinate w i ∧ dyckOrdinate w (i + 1) + 1 = dyckOrdinate w i := by
  unfold dyckOrdinate
  have hle_next := w.count_D_le_count_U (i + 1)
  have hle_cur := w.count_D_le_count_U i
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, hD,
    List.count_append, List.count_append] at hle_next ⊢
  simp only [List.count_singleton_self, List.count_singleton, beq_iff_eq, reduceCtorEq,
    ↓reduceIte] at hle_next ⊢
  omega

theorem dyckOrdinate_add_left (p q : DyckWord) {i : ℕ} (hi : i ≤ p.toList.length) :
    dyckOrdinate (p + q) i = dyckOrdinate p i := by
  have htake : (p + q).toList.take i = p.toList.take i := by
    rw [dyck_toList_add, List.take_append_of_le_length hi]
  simp [dyckOrdinate, htake]

theorem dyckOrdinate_add_right (p q : DyckWord) (j : ℕ) :
    dyckOrdinate (p + q) (p.toList.length + j) = dyckOrdinate q j := by
  have htake : (p + q).toList.take (p.toList.length + j) = p.toList ++ q.toList.take j := by
    rw [dyck_toList_add, List.take_append, List.take_of_length_le (by omega),
      Nat.add_sub_cancel_left]
  unfold dyckOrdinate
  rw [htake, List.count_append, List.count_append, p.count_U_eq_count_D]
  have hle := q.count_D_le_count_U j
  omega

theorem dyckOrdinate_nest_inner (p : DyckWord) {j : ℕ} (hj : j ≤ p.toList.length) :
    dyckOrdinate p.nest (j + 1) = dyckOrdinate p j + 1 := by
  have htake : p.nest.toList.take (j + 1) = .U :: p.toList.take j := by
    rw [dyck_toList_nest, List.singleton_append, List.cons_append, List.take_succ_cons,
      List.take_append_of_le_length hj]
  unfold dyckOrdinate
  rw [htake, List.count_cons_self, List.count_cons_of_ne (by decide)]
  have hle := p.count_D_le_count_U j
  omega

/-- Maximum ordinate `max_{0 ≤ i ≤ 2(n-1)} s_i` of a Dyck path. -/
def dyckMaxOrdinate (w : DyckWord) : ℕ :=
  ((List.range (w.toList.length + 1)).map (dyckOrdinate w)).foldr max 0

@[simp]
theorem dyckMaxOrdinate_zero : dyckMaxOrdinate 0 = 0 := by
  simp [dyckMaxOrdinate, dyck_toList_zero]

theorem dyckMaxOrdinate_add (p q : DyckWord) :
    dyckMaxOrdinate (p + q) = max (dyckMaxOrdinate p) (dyckMaxOrdinate q) := by
  apply le_antisymm
  · unfold dyckMaxOrdinate
    rw [foldr_max_le_iff]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    rw [List.mem_range] at hi
    by_cases hle : i ≤ p.toList.length
    · rw [dyckOrdinate_add_left p q hle]
      exact (le_foldr_max_of_mem (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩)).trans
        (le_max_left _ _)
    · have hi' : i = p.toList.length + (i - p.toList.length) := by omega
      rw [hi', dyckOrdinate_add_right]
      have hlen : (p + q).toList.length = p.toList.length + q.toList.length := List.length_append
      exact (le_foldr_max_of_mem
        (List.mem_map.mpr ⟨i - p.toList.length, List.mem_range.mpr (by omega), rfl⟩)).trans
        (le_max_right _ _)
  · refine max_le ?_ ?_
    · unfold dyckMaxOrdinate
      rw [foldr_max_le_iff]
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      rw [List.mem_range] at hi
      have hlen : (p + q).toList.length = p.toList.length + q.toList.length := List.length_append
      rw [← dyckOrdinate_add_left p q (by omega)]
      exact le_foldr_max_of_mem (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩)
    · unfold dyckMaxOrdinate
      rw [foldr_max_le_iff]
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      rw [List.mem_range] at hj
      have hlen : (p + q).toList.length = p.toList.length + q.toList.length := List.length_append
      rw [← dyckOrdinate_add_right p q j]
      exact le_foldr_max_of_mem
        (List.mem_map.mpr ⟨p.toList.length + j, List.mem_range.mpr (by omega), rfl⟩)

theorem dyckMaxOrdinate_nest (p : DyckWord) :
    dyckMaxOrdinate p.nest = dyckMaxOrdinate p + 1 := by
  have hlen : p.nest.toList.length = p.toList.length + 2 := by
    rw [dyck_toList_nest]; simp
  apply le_antisymm
  · unfold dyckMaxOrdinate
    rw [foldr_max_le_iff]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    rw [List.mem_range] at hi
    cases i with
    | zero => simp
    | succ j =>
        by_cases hj : j ≤ p.toList.length
        · rw [dyckOrdinate_nest_inner p hj]
          exact Nat.add_le_add_right
            (le_foldr_max_of_mem (List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩)) 1
        · have heq : j + 1 = p.nest.toList.length := by omega
          rw [heq, dyckOrdinate_length]
          exact Nat.zero_le _
  · have hne : ((List.range (p.toList.length + 1)).map (dyckOrdinate p)) ≠ [] := by simp
    obtain ⟨m, hm, hmeq⟩ := exists_mem_eq_foldr_max hne
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
    rw [List.mem_range] at hj
    change dyckMaxOrdinate p + 1 ≤ dyckMaxOrdinate p.nest
    unfold dyckMaxOrdinate
    rw [← hmeq, ← dyckOrdinate_nest_inner p (by omega)]
    exact le_foldr_max_of_mem (List.mem_map.mpr ⟨j + 1, List.mem_range.mpr (by omega), rfl⟩)

/-- Proposition 2 (`prop:heightpathtree`, `main.tex:485-488`, `656-673`):
for every finite ordered tree `G_T`, `ht(G_T) = max_{0 ≤ i ≤ 2(n-1)} s_i`. -/
theorem height_eq_dyckMaxOrdinate (t : OrderedTree) :
    t.height = dyckMaxOrdinate t.toDyck := by
  induction t using OrderedTree.ind with
  | h cs ih =>
      induction cs with
      | nil => simp
      | cons c cs' ihs =>
          rw [OrderedTree.height_cons, OrderedTree.toDyck_cons, dyckMaxOrdinate_add,
            dyckMaxOrdinate_nest, ih c (by simp), ihs (fun x hx ↦ ih x (by simp [hx]))]

theorem dyckMaxOrdinate_eq_height_dyckToTree (w : DyckWord) :
    dyckMaxOrdinate w = (dyckToTree w).height := by
  rw [height_eq_dyckMaxOrdinate, toDyck_dyckToTree]

/-- Number of up-steps `i` (0-indexed) reaching ordinate `l`, i.e., `s_{i+1} = l` and
`w[i] = U` (`s_{i+1} - s_i = +1`). -/
def dyckUpStepCount (w : DyckWord) (l : ℕ) : ℕ :=
  ((List.range w.toList.length).filter
    fun i ↦ decide (dyckOrdinate w (i + 1) = l ∧ w.toList[i]? = some .U)).length

theorem dyckUpStepCount_eq (w : DyckWord) (l : ℕ) :
    dyckUpStepCount w l =
      ((List.range w.toList.length).filter
        fun i ↦ decide (dyckOrdinate w (i + 1) = l ∧ w.toList[i]? = some .U)).length := by
  rfl

@[simp]
theorem dyckUpStepCount_zero (l : ℕ) : dyckUpStepCount 0 l = 0 := by
  simp [dyckUpStepCount, dyck_toList_zero]

private theorem length_filter_range_add (a b : ℕ) (P : ℕ → Bool) :
    ((List.range (a + b)).filter P).length =
      ((List.range a).filter P).length + ((List.range b).filter (fun j ↦ P (a + j))).length := by
  rw [List.range_add, List.filter_append, List.length_append, List.filter_map, List.length_map]
  rfl

theorem dyckUpStepCount_add (p q : DyckWord) (l : ℕ) :
    dyckUpStepCount (p + q) l = dyckUpStepCount p l + dyckUpStepCount q l := by
  unfold dyckUpStepCount
  have hlen : (p + q).toList.length = p.toList.length + q.toList.length := List.length_append
  rw [hlen, length_filter_range_add]
  congr 1
  · congr 1
    apply List.filter_congr
    intro i hi
    rw [List.mem_range] at hi
    have h1 : dyckOrdinate (p + q) (i + 1) = dyckOrdinate p (i + 1) :=
      dyckOrdinate_add_left p q (by omega)
    have h2 : (p + q).toList[i]? = p.toList[i]? := List.getElem?_append_left hi
    simp [h1, h2]
  · congr 1
    apply List.filter_congr
    intro j hj
    rw [List.mem_range] at hj
    have h1 : dyckOrdinate (p + q) (p.toList.length + j + 1) = dyckOrdinate q (j + 1) := by
      rw [Nat.add_assoc]
      exact dyckOrdinate_add_right p q (j + 1)
    have h2 : (p + q).toList[p.toList.length + j]? = q.toList[j]? := by
      rw [dyck_toList_add, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    simp [h1, h2]

theorem dyckUpStepCount_nest_one (p : DyckWord) :
    dyckUpStepCount p.nest 1 = 1 := by
  unfold dyckUpStepCount
  have hlen : p.nest.toList.length = 1 + (p.toList.length + 1) := by
    rw [dyck_toList_nest]; simp; omega
  rw [hlen, length_filter_range_add]
  have hhead : ((List.range 1).filter
      fun i ↦ decide (dyckOrdinate p.nest (i + 1) = 1 ∧
        p.nest.toList[i]? = some .U)).length = 1 := by
    have hord : dyckOrdinate p.nest 1 = 1 := by
      simpa using dyckOrdinate_nest_inner p (Nat.zero_le _)
    have hget : p.nest.toList[0]? = some .U := rfl
    simp [List.range_one, hord, hget]
  have htail : ((List.range (p.toList.length + 1)).filter
      fun j ↦ decide (dyckOrdinate p.nest (1 + j + 1) = 1 ∧
        p.nest.toList[1 + j]? = some .U)).length = 0 := by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro j hj
    rw [List.mem_range] at hj
    simp only [decide_eq_true_eq, not_and]
    intro hord hget
    by_cases hjlt : j < p.toList.length
    · have hpget : p.toList[j] = .U := by
        have h1 : p.nest.toList[1 + j]? = p.toList[j]? := by
          rw [dyck_toList_nest, List.singleton_append, List.cons_append, Nat.add_comm 1 j,
            List.getElem?_cons_succ, List.getElem?_append_left hjlt]
        rw [h1, List.getElem?_eq_getElem hjlt] at hget
        exact Option.some.inj hget
      have hord_p := dyckOrdinate_succ_U hjlt hpget
      have hord_n : dyckOrdinate p.nest (1 + j + 1) = dyckOrdinate p (j + 1) + 1 := by
        rw [show 1 + j + 1 = (j + 1) + 1 by omega]
        exact dyckOrdinate_nest_inner p (by omega)
      omega
    · have hjeq : j = p.toList.length := by omega
      have hD : p.nest.toList[1 + j]? = some .D := by
        rw [dyck_toList_nest, List.singleton_append, List.cons_append, Nat.add_comm 1 j,
          List.getElem?_cons_succ, hjeq, List.getElem?_append_right le_rfl, Nat.sub_self]
        rfl
      rw [hD] at hget
      exact DyckStep.noConfusion (Option.some.inj hget)
  rw [hhead, htail]

theorem dyckUpStepCount_nest_succ (p : DyckWord) {l : ℕ} (hl : 1 ≤ l) :
    dyckUpStepCount p.nest (l + 1) = dyckUpStepCount p l := by
  unfold dyckUpStepCount
  have hlen : p.nest.toList.length = 1 + (p.toList.length + 1) := by
    rw [dyck_toList_nest]; simp; omega
  rw [hlen, length_filter_range_add]
  have hhead : ((List.range 1).filter
      fun i ↦ decide (dyckOrdinate p.nest (i + 1) = l + 1 ∧
        p.nest.toList[i]? = some .U)).length = 0 := by
    have hord : dyckOrdinate p.nest 1 = 1 := by
      simpa using dyckOrdinate_nest_inner p (Nat.zero_le _)
    have hne : (1 : ℕ) ≠ l + 1 := by omega
    simp only [List.range_one, List.filter_cons, List.filter_nil, zero_add, hord, hne,
      false_and, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_nil]
  rw [hhead, zero_add, length_filter_range_add]
  have hlast : ((List.range 1).filter
      fun k ↦ decide (dyckOrdinate p.nest (1 + (p.toList.length + k) + 1) = l + 1 ∧
        p.nest.toList[1 + (p.toList.length + k)]? = some .U)).length = 0 := by
    have hord : dyckOrdinate p.nest (1 + (p.toList.length + 0) + 1) = 0 := by
      have heq : 1 + (p.toList.length + 0) + 1 = p.nest.toList.length := by omega
      rw [heq, dyckOrdinate_length]
    have hne : (0 : ℕ) ≠ l + 1 := by omega
    simp only [List.range_one, List.filter_cons, List.filter_nil, hord, hne,
      false_and, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_nil]
  rw [hlast, add_zero]
  congr 1
  apply List.filter_congr
  intro j hj
  rw [List.mem_range] at hj
  have hord : dyckOrdinate p.nest (1 + j + 1) = dyckOrdinate p (j + 1) + 1 := by
    rw [show 1 + j + 1 = (j + 1) + 1 by omega]
    exact dyckOrdinate_nest_inner p (by omega)
  have hget : p.nest.toList[1 + j]? = p.toList[j]? := by
    rw [dyck_toList_nest, List.singleton_append, List.cons_append, Nat.add_comm 1 j,
      List.getElem?_cons_succ, List.getElem?_append_left hj]
  simp [hord, hget]

theorem dyckUpStepCount_toDyck (t : OrderedTree) :
    ∀ {l : ℕ}, 1 ≤ l → dyckUpStepCount t.toDyck l = t.levelCount l := by
  induction t using OrderedTree.ind with
  | h cs ih =>
      intro l hl
      cases l with
      | zero => omega
      | succ l' =>
          induction cs with
          | nil => simp
          | cons c cs' ihs =>
              rw [OrderedTree.toDyck_cons, dyckUpStepCount_add, OrderedTree.levelCount_cons_succ]
              have hcs := ihs fun x hx ↦ ih x (by simp [hx])
              cases l' with
              | zero =>
                  rw [dyckUpStepCount_nest_one, c.levelCount_zero, hcs]
              | succ l'' =>
                  rw [dyckUpStepCount_nest_succ c.toDyck (by omega),
                    ih c (by simp) (by omega), hcs]

/-- Proposition 3 (`prop:widthpathtree`, `main.tex:490-493`, `675-694`):
for every ordered tree `G_T` with `n ≥ 2` vertices,
`wd(G_T) = max_{0 < l ≤ ht(G_T)} |{i : s_{i+1} = l ∧ s_{i+1} - s_i = 1}|`. -/
theorem width_eq_max_dyckUpStepCount (t : OrderedTree) (hn : 2 ≤ t.numNodes) :
    t.width =
      ((List.range t.height).map (fun j ↦ dyckUpStepCount t.toDyck (j + 1))).foldr max 0 := by
  rw [t.width_eq_max_pos_levels hn]
  congr 1
  apply List.map_congr_left
  intro j _
  exact (dyckUpStepCount_toDyck t (by omega)).symm

/-- Corollary of Proposition 3 for `ψ(w)` on any Dyck word `w`:
`wd(ψ(w)) = max_{0 ≤ j ≤ w.semilength} (if j = 0 then 1 else dyckUpStepCount w j)`. -/
theorem width_dyckToTree_eq_max_all_levels (w : DyckWord) :
    (dyckToTree w).width =
      ((List.range (w.semilength + 1)).map
        (fun j ↦ if j = 0 then 1 else dyckUpStepCount w j)).foldr max 0 := by
  set t := dyckToTree w
  have hw : t.toDyck = w := toDyck_dyckToTree w
  have hht : t.height ≤ w.semilength := by
    have hlt := t.height_lt_numNodes
    have hnn : t.numNodes = w.semilength + 1 := numNodes_dyckToTree w
    omega
  apply le_antisymm
  · unfold OrderedTree.width
    rw [foldr_max_le_iff]
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    rw [List.mem_range] at hk
    have hmem : (if k = 0 then 1 else dyckUpStepCount w k) ∈
        (List.range (w.semilength + 1)).map
          (fun j ↦ if j = 0 then 1 else dyckUpStepCount w j) :=
      List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩
    have hle := le_foldr_max_of_mem hmem
    cases k with
    | zero => simpa using hle
    | succ k' =>
        have hup : dyckUpStepCount w (k' + 1) = t.levelCount (k' + 1) := by
          rw [← hw]; exact dyckUpStepCount_toDyck t (by omega)
        simpa [hup] using hle
  · rw [foldr_max_le_iff]
    intro x hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    cases k with
    | zero => simpa using t.width_pos
    | succ k' =>
        have hup : dyckUpStepCount w (k' + 1) = t.levelCount (k' + 1) := by
          rw [← hw]; exact dyckUpStepCount_toDyck t (by omega)
        simpa [hup] using t.levelCount_le_width (k' + 1)

end Papers.arxiv_2608_11716
