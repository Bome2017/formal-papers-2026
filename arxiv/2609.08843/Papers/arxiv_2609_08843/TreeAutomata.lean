module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cyril Pujol, "Graph-based automata",
   arXiv:2609.08843 (v1), https://arxiv.org/abs/2609.08843. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Finite.Lattice
public import Papers.arxiv_2609_08843.Defs

/-!
# Graph-Based Tree Languages and Tree Automata

Formalizes Section 2.3 ("Generalisation to trees") of Cyril Pujol, *Graph-based automata*
(`arXiv:2609.08843v1`): rooted decorated trees (`RootedTree`), tree operations (`single`, `join`,
`double`, `branchTree`, `depth`, `numVertices`, `maxRootDegree`, `maxDegree`, `toDecoratedGraph`,
`IsRootedSubtree`, `IsSubtree`, `properSubtrees`), tree acceptance (`AcceptsRootedTreeAt`), root
images $\Lambda_{(T, t) \to G}$ (`rootImages`), graph-based tree languages $L^{\mathrm{tree}}(G)$
(`treeLanguage`), homomorphism equivalence (`acceptsRootedTreeAt_iff_exists_hom`,
`mem_treeLanguage_iff_nonempty_hom`), Nerode regularity (`treeQuotient`, `treeNerodeSetoid`,
`IsRegularTreeLanguage`), Proposition 9 (`isRegularTreeLanguage_treeLanguage`), Proposition 10
(`treeLanguage_of_isSubtree`, `treeLanguage_disjointUnion`, `treeLanguage_tensorProd`,
`Hom.IsCoveringMap.treeLanguage_eq`), Proposition 11
(`treeLanguage_eq_univ_iff_hasBiRegularSubgraph`), Definition 12 (`BottomUpTreeAutomaton`), and
Lemma 13 (`minimalOutsideTrees`, `maxDegree_le_card_of_mem_minimalOutsideTrees`,
`isRegularTreeLanguage_minimalOutsideTrees`).
-/

@[expose] public section

namespace Papers.arxiv_2609_08843

namespace DirArrow
/-- Equivalence between `DirArrow C` and `C ⊕ C`. -/
def equivSum (C : Type*) : DirArrow C ≃ C ⊕ C where
  toFun | .fwd c => .inl c | .bwd c => .inr c
  invFun | .inl c => .fwd c | .inr c => .bwd c
  left_inv a := by cases a <;> rfl
  right_inv x := by cases x <;> rfl
instance instFintype {C : Type*} [Fintype C] : Fintype (DirArrow C) :=
  Fintype.ofEquiv (C ⊕ C) (equivSum C).symm
instance instFinite {C : Type*} [Finite C] : Finite (DirArrow C) := by
  cases nonempty_fintype C; infer_instance
end DirArrow

/-! ### Rooted Decorated Trees and Tree Operations -/

/-- A rooted oriented `C`-edge-colored tree, represented by its root branches. -/
inductive RootedTree (C : Type*) : Type _
  | node (branches : List (DirArrow C × RootedTree C)) : RootedTree C

namespace RootedTree
variable {C : Type*}
/-- The list of directed branches attached to the root of `T`. -/
def branches : RootedTree C → List (DirArrow C × RootedTree C) | .node b => b
@[simp] theorem branches_node (b : List (DirArrow C × RootedTree C)) :
    (RootedTree.node b).branches = b := rfl
@[simp] theorem node_branches (T : RootedTree C) : RootedTree.node T.branches = T := by
  cases T; rfl
/-- Structural induction on `RootedTree C` unfolding the branch list one branch at a time. -/
theorem cons_ind {motive : RootedTree C → Prop} (nil : motive (.node []))
    (cons : ∀ (a : DirArrow C) (T : RootedTree C) (rest : List (DirArrow C × RootedTree C)),
      motive T → motive (.node rest) → motive (.node ((a, T) :: rest))) :
    (T : RootedTree C) → motive T | .node branches => go nil cons branches
where
  go {motive : RootedTree C → Prop} (nil : motive (.node []))
      (cons : ∀ (a : DirArrow C) (T : RootedTree C) (rest : List (DirArrow C × RootedTree C)),
        motive T → motive (.node rest) → motive (.node ((a, T) :: rest))) :
      (branches : List (DirArrow C × RootedTree C)) → motive (.node branches)
    | [] => nil | (a, S) :: rest => cons a S rest (cons_ind nil cons S) (go nil cons rest)
/-- Structural induction on `RootedTree C` assuming the motive for all child trees in `branches`. -/
theorem ind {motive : RootedTree C → Prop}
    (node : ∀ b : List (DirArrow C × RootedTree C), (∀ p ∈ b, motive p.2) → motive (.node b))
    (T : RootedTree C) : motive T := by
  suffices motive T ∧ ∀ p ∈ T.branches, motive p.2 from this.1
  induction T using cons_ind with
  | nil => exact ⟨node [] (by simp), by simp⟩
  | cons a S rest ihS ihrest =>
    have hall : ∀ p ∈ (a, S) :: rest, motive p.2 := fun p hp ↦ by
      rcases List.mem_cons.mp hp with rfl | hp'; · exact ihS.1
      · exact ihrest.2 p hp'
    exact ⟨node ((a, S) :: rest) hall, hall⟩
/-- The 1-vertex rooted tree with no branches. -/
def single (C : Type*) : RootedTree C := .node []
@[simp] theorem branches_single (C : Type*) : (single C).branches = [] := rfl
/-- Root-joining $T \stackrel{t,s}{\Join} S$ of two rooted trees by identifying their roots. -/
def join : RootedTree C → RootedTree C → RootedTree C | .node b₁, .node b₂ => .node (b₁ ++ b₂)
@[simp] theorem join_node (b₁ b₂ : List (DirArrow C × RootedTree C)) :
    (RootedTree.node b₁).join (.node b₂) = .node (b₁ ++ b₂) := rfl
@[simp] theorem branches_join (T S : RootedTree C) :
    (T.join S).branches = T.branches ++ S.branches := by cases T; cases S; rfl
@[simp] theorem single_join (T : RootedTree C) : (single C).join T = T := by cases T; rfl
@[simp] theorem node_nil_join (T : RootedTree C) :
    (RootedTree.node ([] : List (DirArrow C × RootedTree C))).join T = T := by cases T; rfl
@[simp] theorem join_single (T : RootedTree C) : T.join (single C) = T := by cases T; simp [single]
@[simp] theorem join_node_nil (T : RootedTree C) :
    T.join (RootedTree.node ([] : List (DirArrow C × RootedTree C))) = T := by cases T; simp
theorem join_assoc (T₁ T₂ T₃ : RootedTree C) : (T₁.join T₂).join T₃ = T₁.join (T₂.join T₃) := by
  cases T₁; cases T₂; cases T₃; simp [List.append_assoc]
/-- Root-doubling $T \stackrel{t}{\Join} T$ of a rooted tree at its root. -/
def double (T : RootedTree C) : RootedTree C := T.join T
theorem double_def (T : RootedTree C) : T.double = T.join T := rfl
/-- The rooted tree $T_{s \angle t}$ attaching a new root connected via `a` to the root of `T`. -/
def branchTree (a : DirArrow C) (T : RootedTree C) : RootedTree C := .node [(a, T)]
@[simp] theorem branches_branchTree (a : DirArrow C) (T : RootedTree C) :
    (branchTree a T).branches = [(a, T)] := rfl
@[simp] theorem branchTree_join_node (a : DirArrow C) (T : RootedTree C)
    (rest : List (DirArrow C × RootedTree C)) :
    (branchTree a T).join (.node rest) = .node ((a, T) :: rest) := rfl
/-- Depth (height) of a rooted tree. -/
def depth : RootedTree C → ℕ | .node branches => go branches
where
  /-- Auxiliary recursion computing the maximum branch depth across a list of branches. -/
  go : List (DirArrow C × RootedTree C) → ℕ
    | [] => 0 | (_, T) :: rest => max (T.depth + 1) (go rest)
@[simp] theorem depth_single (C : Type*) : (single C).depth = 0 := rfl
@[simp] theorem depth_cons (a : DirArrow C) (T : RootedTree C)
    (rest : List (DirArrow C × RootedTree C)) :
    (RootedTree.node ((a, T) :: rest)).depth = max (T.depth + 1) (RootedTree.node rest).depth := rfl
/-- Number of vertices of a rooted tree. -/
def numVertices : RootedTree C → ℕ | .node branches => go branches
where
  /-- Auxiliary recursion summing vertex counts across a list of branches. -/
  go : List (DirArrow C × RootedTree C) → ℕ | [] => 1 | (_, T) :: rest => T.numVertices + go rest
@[simp] theorem numVertices_single (C : Type*) : (single C).numVertices = 1 := rfl
@[simp] theorem numVertices_cons (a : DirArrow C) (T : RootedTree C)
    (rest : List (DirArrow C × RootedTree C)) : (RootedTree.node ((a, T) :: rest)).numVertices =
      T.numVertices + (RootedTree.node rest).numVertices := rfl
theorem numVertices_pos (T : RootedTree C) : 0 < T.numVertices := by
  induction T using cons_ind with
  | nil => exact Nat.zero_lt_one | cons _ _ _ _ ih => exact Nat.add_pos_right _ ih
/-- Degree of the root vertex of `T` (number of branches attached to the root). -/
def maxRootDegree : RootedTree C → ℕ | .node branches => branches.length
@[simp] theorem maxRootDegree_node (branches : List (DirArrow C × RootedTree C)) :
    (RootedTree.node branches).maxRootDegree = branches.length := rfl
/-- Maximum branching degree across all nodes of `T`. -/
def maxDegree : RootedTree C → ℕ | .node branches => go branches
where
  /-- Auxiliary recursion computing the maximum branching degree across a list of branches. -/
  go : List (DirArrow C × RootedTree C) → ℕ
    | [] => 0 | (a, T) :: rest => max (((a, T) :: rest).length) (max T.maxDegree (go rest))
@[simp] theorem maxDegree_single (C : Type*) : (single C).maxDegree = 0 := rfl
@[simp] theorem maxDegree_cons (a : DirArrow C) (T : RootedTree C)
    (rest : List (DirArrow C × RootedTree C)) : (RootedTree.node ((a, T) :: rest)).maxDegree =
      max (rest.length + 1) (max T.maxDegree (RootedTree.node rest).maxDegree) := rfl
theorem maxRootDegree_le_maxDegree (T : RootedTree C) : T.maxRootDegree ≤ T.maxDegree := by
  cases T with | node b => cases b with | nil => exact le_rfl | cons _ r => exact le_max_left _ _
/-- Maximum true graph vertex degree across all vertices of `T` (counting `branches.length` at the
root and `1 + child.maxRootDegree` at every non-root vertex, including its parent edge). -/
def maxGraphDegree : RootedTree C → ℕ | .node branches => go branches
where
  /-- Auxiliary recursion computing the maximum true graph vertex degree across a branch list. -/
  go : List (DirArrow C × RootedTree C) → ℕ
    | [] => 0
    | (a, R) :: rest =>
      max (((a, R) :: rest).length) (max (R.maxRootDegree + 1) (max R.maxGraphDegree (go rest)))
@[simp] theorem maxGraphDegree_single (C : Type*) : (single C).maxGraphDegree = 0 := rfl
@[simp] theorem maxGraphDegree_cons (a : DirArrow C) (R : RootedTree C)
    (rest : List (DirArrow C × RootedTree C)) :
    (RootedTree.node ((a, R) :: rest)).maxGraphDegree =
      max (rest.length + 1)
        (max (R.maxRootDegree + 1) (max R.maxGraphDegree (RootedTree.node rest).maxGraphDegree)) :=
  rfl
theorem maxRootDegree_le_maxGraphDegree (T : RootedTree C) :
    T.maxRootDegree ≤ T.maxGraphDegree := by
  cases T with | node b => cases b with | nil => exact le_rfl | cons _ _ => exact le_max_left _ _
theorem maxDegree_le_maxGraphDegree (T : RootedTree C) : T.maxDegree ≤ T.maxGraphDegree := by
  induction T using cons_ind with
  | nil => exact le_rfl
  | cons a R rest ihR ihrest =>
    rw [maxDegree_cons, maxGraphDegree_cons]
    exact max_le (le_max_left _ _) (max_le
      (ihR.trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
      (ihrest.trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))

/-! ### Explicit Graph Realization and Subtree Relations -/

/-- The vertex type of the decorated graph associated with a rooted tree `T`. -/
def Vertex : RootedTree C → Type | .node branches => go branches
where
  /-- Auxiliary recursion constructing the vertex type for a list of root branches. -/
  go : List (DirArrow C × RootedTree C) → Type | [] => Unit | (_, T) :: rest => T.Vertex ⊕ go rest
/-- The designated root vertex of `T.toDecoratedGraph`. -/
def root : (T : RootedTree C) → T.Vertex | .node branches => go branches
where
  /-- Auxiliary recursion selecting the root vertex in `Vertex.go b`. -/
  go : (b : List (DirArrow C × RootedTree C)) → Vertex.go b | [] => () | _ :: r => .inr (go r)
/-- The decorated graph `T.toDecoratedGraph` realized by a rooted tree `T`. -/
def toDecoratedGraph : (T : RootedTree C) → DecoratedGraph T.Vertex C | .node b => go b
where
  /-- Auxiliary recursion constructing the decorated graph for a list of root branches. -/
  go : (branches : List (DirArrow C × RootedTree C)) → DecoratedGraph (Vertex.go branches) C
    | [] => { adj := fun _ _ _ ↦ False }
    | (a, T) :: rest =>
      let G₁ := T.toDecoratedGraph; let G₂ := go rest; let r₁ := T.root; let r₂ := root.go rest
      { adj := fun x y c ↦ (G₁ ⊔dg G₂).adj x y c ∨
          (a = .fwd c ∧ x = .inr r₂ ∧ y = .inl r₁) ∨ (a = .bwd c ∧ x = .inl r₁ ∧ y = .inr r₂) }
/-- Inclusion homomorphism of the head branch `T` into `(.node ((a, T) :: rest)).toDecoratedGraph`.
-/
def headBranchHom (a : DirArrow C) (T : RootedTree C) (rest : List (DirArrow C × RootedTree C)) :
    T.toDecoratedGraph →dg (RootedTree.node ((a, T) :: rest)).toDecoratedGraph := ⟨Sum.inl, Or.inl⟩
/-- Inclusion homomorphism of `.node rest` into `(.node ((a, T) :: rest)).toDecoratedGraph`. -/
def tailBranchesHom (a : DirArrow C) (T : RootedTree C) (rest : List (DirArrow C × RootedTree C)) :
    (RootedTree.node rest).toDecoratedGraph →dg
      (RootedTree.node ((a, T) :: rest)).toDecoratedGraph := ⟨Sum.inr, Or.inl⟩
theorem root_step_headBranch (a : DirArrow C) (T : RootedTree C)
    (rest : List (DirArrow C × RootedTree C)) :
    (Sum.inl T.root : (RootedTree.node ((a, T) :: rest)).Vertex) ∈
      (RootedTree.node ((a, T) :: rest)).toDecoratedGraph.toNFA.step
        (RootedTree.node ((a, T) :: rest)).root a := by
  cases a with
  | fwd c => exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩) | bwd c => exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
/-- `S.IsRootedSubtree T` means `S` embeds as a genuine rooted subtree of `T` preserving the root:
each branch of `S` matches a distinct branch of `T` with the same arrow label and recursively
embeds as a rooted subtree. -/
def IsRootedSubtree (S T : RootedTree C) : Prop :=
  match S, T with | .node b₁, .node b₂ => go b₁ b₂
where
  /-- Auxiliary recursion matching each branch of `b₁` to a distinct branch of `b₂`. -/
  go : List (DirArrow C × RootedTree C) → List (DirArrow C × RootedTree C) → Prop
    | [], _ => True
    | (a, S) :: rest, b₂ =>
        ∃ (l₁ l₂ : List (DirArrow C × RootedTree C)) (q : DirArrow C × RootedTree C),
          b₂ = l₁ ++ q :: l₂ ∧ a = q.1 ∧ S.IsRootedSubtree q.2 ∧ go rest (l₁ ++ l₂)
@[simp] theorem isRootedSubtree_cons_iff (a : DirArrow C) (S : RootedTree C)
    (rest b₂ : List (DirArrow C × RootedTree C)) :
    (RootedTree.node ((a, S) :: rest)).IsRootedSubtree (.node b₂) ↔
      ∃ (l₁ l₂ : List (DirArrow C × RootedTree C)) (q : DirArrow C × RootedTree C),
        b₂ = l₁ ++ q :: l₂ ∧ a = q.1 ∧ S.IsRootedSubtree q.2 ∧
          (RootedTree.node rest).IsRootedSubtree (.node (l₁ ++ l₂)) := Iff.rfl
private theorem isRootedSubtree_go_of_perm_right {b₁ b₂ b₂' : List (DirArrow C × RootedTree C)}
    (hp : b₂.Perm b₂') (h : IsRootedSubtree.go b₁ b₂) : IsRootedSubtree.go b₁ b₂' := by
  induction b₁ generalizing b₂ b₂' with
  | nil => trivial
  | cons p rest ih =>
    rcases p with ⟨a, S⟩; rcases h with ⟨l₁, l₂, q, rfl, ha, hS, hrest⟩
    have hq_mem : q ∈ b₂' := hp.mem_iff.mp (by simp)
    obtain ⟨m₁, m₂, rfl⟩ := List.append_of_mem hq_mem
    have hperm' : (l₁ ++ l₂).Perm (m₁ ++ m₂) :=
      (List.perm_middle.symm.trans (hp.trans List.perm_middle)).cons_inv
    exact ⟨m₁, m₂, q, rfl, ha, hS, ih hperm' hrest⟩
theorem IsRootedSubtree.of_perm_right {b₁ b₂ b₂' : List (DirArrow C × RootedTree C)}
    (h : (RootedTree.node b₁).IsRootedSubtree (.node b₂)) (hp : b₂.Perm b₂') :
    (RootedTree.node b₁).IsRootedSubtree (.node b₂') :=
  isRootedSubtree_go_of_perm_right hp h
private theorem isRootedSubtree_go_of_perm_left {b₁ b₁' b₂ : List (DirArrow C × RootedTree C)}
    (hp : b₁.Perm b₁') (h : IsRootedSubtree.go b₁ b₂) : IsRootedSubtree.go b₁' b₂ := by
  induction hp generalizing b₂ with
  | nil => trivial
  | cons p _ ih =>
    rcases p with ⟨a, S⟩; rcases h with ⟨l₁, l₂, q, rfl, ha, hS, hrest⟩
    exact ⟨l₁, l₂, q, rfl, ha, hS, ih hrest⟩
  | swap p₂ p₁ rest =>
    rcases p₁ with ⟨a₁, S₁⟩; rcases p₂ with ⟨a₂, S₂⟩
    rcases h with ⟨l₁, l₂, q₁, rfl, ha₁, hS₁, ⟨m₁, m₂, q₂, hEq, ha₂, hS₂, hrest⟩⟩
    have hperm : (q₂ :: q₁ :: (m₁ ++ m₂)).Perm (l₁ ++ q₁ :: l₂) := by
      refine (List.Perm.swap q₁ q₂ (m₁ ++ m₂)).trans ?_
      exact ((List.perm_middle.symm.trans (hEq ▸ List.Perm.refl _)).cons q₁).trans
        List.perm_middle.symm
    exact isRootedSubtree_go_of_perm_right hperm
      ⟨[], q₁ :: (m₁ ++ m₂), q₂, rfl, ha₂, hS₂, ⟨[], m₁ ++ m₂, q₁, rfl, ha₁, hS₁, hrest⟩⟩
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ h)
theorem IsRootedSubtree.of_perm_left {b₁ b₁' b₂ : List (DirArrow C × RootedTree C)}
    (hp : b₁.Perm b₁') (h : (RootedTree.node b₁).IsRootedSubtree (.node b₂)) :
    (RootedTree.node b₁').IsRootedSubtree (.node b₂) :=
  isRootedSubtree_go_of_perm_left hp h
theorem isRootedSubtree_go_exists_mem {b₁ b₂ : List (DirArrow C × RootedTree C)}
    (h : (RootedTree.node b₁).IsRootedSubtree (.node b₂)) :
    ∀ p ∈ b₁, ∃ q ∈ b₂, p.1 = q.1 ∧ p.2.IsRootedSubtree q.2 := by
  induction b₁ generalizing b₂ with
  | nil => intro p hp; cases hp
  | cons p rest ih =>
    rcases p with ⟨a, S⟩; rcases h with ⟨l₁, l₂, q, rfl, ha, hS, hrest⟩
    intro r hr; rcases List.mem_cons.mp hr with rfl | hr'
    · exact ⟨q, by simp, ha, hS⟩
    · obtain ⟨q', hq', heq, hsub⟩ := ih hrest r hr'
      refine ⟨q', ?_, heq, hsub⟩
      rcases List.mem_append.mp hq' with h₁ | h₂
      · exact List.mem_append_left _ h₁
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h₂)
@[refl] theorem IsRootedSubtree.refl (T : RootedTree C) : T.IsRootedSubtree T := by
  induction T using cons_ind with
  | nil => trivial
  | cons a S rest ihS ihrest => exact ⟨[], rest, (a, S), rfl, rfl, ihS, ihrest⟩
theorem IsRootedSubtree.of_perm {b₁ b₂ : List (DirArrow C × RootedTree C)} (hp : b₁.Perm b₂) :
    (RootedTree.node b₁).IsRootedSubtree (.node b₂) :=
  (IsRootedSubtree.refl (.node b₁)).of_perm_right hp
theorem IsRootedSubtree.trans {R S T : RootedTree C}
    (h₁ : R.IsRootedSubtree S) (h₂ : S.IsRootedSubtree T) : R.IsRootedSubtree T := by
  induction R using cons_ind generalizing S T with
  | nil => cases T; trivial
  | cons a S₁ rest ihS₁ ihrest =>
    cases S with | node b₂ => cases T with | node b₃ =>
    rw [isRootedSubtree_cons_iff] at h₁
    rcases h₁ with ⟨l₁, l₂, q, rfl, ha, hS₁, hrest⟩
    have h₂' : (RootedTree.node (q :: (l₁ ++ l₂))).IsRootedSubtree (.node b₃) :=
      h₂.of_perm_left List.perm_middle
    rw [isRootedSubtree_cons_iff] at h₂'
    rcases h₂' with ⟨m₁, m₂, r, rfl, hqr, hq_sub, hrest₂⟩
    exact ⟨m₁, m₂, r, rfl, ha.trans hqr, ihS₁ hS₁ hq_sub, ihrest hrest hrest₂⟩
@[simp] theorem single_isRootedSubtree (T : RootedTree C) : (single C).IsRootedSubtree T := by
  cases T; trivial
theorem isRootedSubtree_join_left (T S : RootedTree C) : T.IsRootedSubtree (T.join S) := by
  cases S with | node b₂ =>
  induction T using cons_ind with
  | nil => trivial
  | cons a R rest _ ihrest =>
    exact ⟨[], rest ++ b₂, (a, R), rfl, rfl, .refl R, ihrest⟩
theorem isRootedSubtree_join_right (T S : RootedTree C) : S.IsRootedSubtree (T.join S) := by
  cases T with | node b₁ => cases S with | node b₂ =>
  exact (isRootedSubtree_join_left (.node b₂) (.node b₁)).of_perm_right (List.perm_append_comm)
theorem isRootedSubtree_join_comm (T S : RootedTree C) : (T.join S).IsRootedSubtree (S.join T) := by
  cases T with | node b₁ => cases S with | node b₂ =>
  exact .of_perm List.perm_append_comm
theorem IsRootedSubtree.join {S₁ S₂ T₁ T₂ : RootedTree C}
    (h₁ : S₁.IsRootedSubtree T₁) (h₂ : S₂.IsRootedSubtree T₂) :
    (S₁.join S₂).IsRootedSubtree (T₁.join T₂) := by
  induction S₁ using cons_ind generalizing T₁ with
  | nil => rw [node_nil_join]; exact h₂.trans (isRootedSubtree_join_right T₁ T₂)
  | cons a R rest _ ihrest =>
    cases T₁ with | node c₁ => cases S₂ with | node b₂ => cases T₂ with | node c₂ =>
    rw [isRootedSubtree_cons_iff] at h₁
    rcases h₁ with ⟨l₁, l₂, q, rfl, ha, hR, hrest⟩
    rw [join_node, List.cons_append, join_node, isRootedSubtree_cons_iff]
    refine ⟨l₁, l₂ ++ c₂, q, by simp [List.append_assoc], ha, hR, ?_⟩
    simpa [List.append_assoc] using ihrest hrest
theorem IsRootedSubtree.branchTree (a : DirArrow C) {S T : RootedTree C}
    (h : S.IsRootedSubtree T) : (branchTree a S).IsRootedSubtree (branchTree a T) :=
  ⟨[], [], (a, T), rfl, rfl, h, trivial⟩
theorem maxRootDegree_le_of_isRootedSubtree {S T : RootedTree C} (h : S.IsRootedSubtree T) :
    S.maxRootDegree ≤ T.maxRootDegree := by
  induction S using cons_ind generalizing T with
  | nil => exact Nat.zero_le _
  | cons a R rest _ ihrest =>
    cases T with | node b₂ =>
    rw [isRootedSubtree_cons_iff] at h
    rcases h with ⟨l₁, l₂, q, rfl, _, _, hrest⟩
    have hle := ihrest hrest
    simp only [maxRootDegree_node, List.length_cons, List.length_append] at hle ⊢
    omega
private theorem numVertices_go_append (l₁ l₂ : List (DirArrow C × RootedTree C)) :
    numVertices.go (l₁ ++ l₂) + 1 = numVertices.go l₁ + numVertices.go l₂ := by
  induction l₁ with
  | nil => simp [numVertices.go, Nat.add_comm]
  | cons p rest ih =>
    rcases p with ⟨a, R⟩; simp only [List.cons_append, numVertices.go]; omega
theorem numVertices_le_of_isRootedSubtree {S T : RootedTree C} (h : S.IsRootedSubtree T) :
    S.numVertices ≤ T.numVertices := by
  induction S using cons_ind generalizing T with
  | nil => exact T.numVertices_pos
  | cons a R rest ihR ihrest =>
    cases T with | node b₂ =>
    rw [isRootedSubtree_cons_iff] at h
    rcases h with ⟨l₁, l₂, q, rfl, _, hR, hrest⟩
    have h1 := ihR hR; have h2 := ihrest hrest
    have happ₁ := numVertices_go_append l₁ (q :: l₂)
    have happ₂ := numVertices_go_append l₁ l₂
    simp only [numVertices, numVertices.go] at h1 h2 happ₁ happ₂ ⊢
    omega
/-- `S.IsSubtree T` means `S` is a rooted subtree of `T` or of a subtree inside some branch of `T`.
-/
inductive IsSubtree : (S T : RootedTree C) → Prop
  | of_isRootedSubtree {S T : RootedTree C} (h : S.IsRootedSubtree T) : IsSubtree S T
  | branch {S : RootedTree C} {branches : List (DirArrow C × RootedTree C)}
      (p : DirArrow C × RootedTree C) (hp : p ∈ branches) (h : IsSubtree S p.2) :
      IsSubtree S (.node branches)
@[refl] theorem IsSubtree.refl (T : RootedTree C) : T.IsSubtree T := .of_isRootedSubtree (.refl T)
theorem IsSubtree.trans_isRootedSubtree {R S T : RootedTree C}
    (h₁ : R.IsSubtree S) (h₂ : S.IsRootedSubtree T) : R.IsSubtree T := by
  induction h₁ generalizing T with
  | of_isRootedSubtree h => exact .of_isRootedSubtree (h.trans h₂)
  | branch p hp _ ih =>
    cases T with | node b₂ =>
    obtain ⟨q, hq, _, hsub⟩ := isRootedSubtree_go_exists_mem h₂ p hp
    exact .branch q hq (ih hsub)
theorem IsSubtree.trans {R S T : RootedTree C}
    (h₁ : R.IsSubtree S) (h₂ : S.IsSubtree T) : R.IsSubtree T := by
  induction h₂ with
  | of_isRootedSubtree h => exact h₁.trans_isRootedSubtree h
  | branch q hq _ ih => exact .branch q hq ih
private theorem numVertices_le_of_mem_branches {p : DirArrow C × RootedTree C}
    {branches : List (DirArrow C × RootedTree C)} (hp : p ∈ branches) :
    p.2.numVertices ≤ (RootedTree.node branches).numVertices := by
  induction branches with
  | nil => cases hp
  | cons q rest ih =>
    rcases q with ⟨a, R⟩; rcases List.mem_cons.mp hp with rfl | hp'
    · rw [numVertices_cons]; exact Nat.le_add_right _ _
    · rw [numVertices_cons]; exact (ih hp').trans (Nat.le_add_left _ _)
theorem numVertices_le_of_isSubtree {S T : RootedTree C} (h : S.IsSubtree T) :
    S.numVertices ≤ T.numVertices := by
  induction h with
  | of_isRootedSubtree h => exact numVertices_le_of_isRootedSubtree h
  | branch p hp _ ih => exact ih.trans (numVertices_le_of_mem_branches hp)
/-- Doubling a non-trivial tree strictly increases its vertex count, so `T.double` is NOT a
subtree of `T` (confirming that the doubling closure in Theorem 19 and Lemma 20 is genuinely
independent of subtree closure). -/
theorem not_double_isSubtree_branchTree (a : DirArrow C) :
    ¬(branchTree a (.single C)).double.IsSubtree (branchTree a (.single C)) := by
  intro h
  have hle := numVertices_le_of_isSubtree h
  simp [branchTree, double] at hle
/-- One-step proper rooted subtree reduction on `RootedTree C`: either dropping a branch at the
root or recursively reducing inside one branch. -/
inductive IsProperSubtree : (S T : RootedTree C) → Prop
  | drop_head (p : DirArrow C × RootedTree C) (rest : List (DirArrow C × RootedTree C)) :
      IsProperSubtree (.node rest) (.node (p :: rest))
  | shrink_head {R R' : RootedTree C} (a : DirArrow C) (rest : List (DirArrow C × RootedTree C))
      (h : IsProperSubtree R' R) :
      IsProperSubtree (.node ((a, R') :: rest)) (.node ((a, R) :: rest))
  | tail {rest rest' : List (DirArrow C × RootedTree C)} (p : DirArrow C × RootedTree C)
      (h : IsProperSubtree (.node rest') (.node rest)) :
      IsProperSubtree (.node (p :: rest')) (.node (p :: rest))
/-- The set of proper subtrees of `T` obtained by removing a branch or reducing inside a branch. -/
def properSubtrees (T : RootedTree C) : Set (RootedTree C) := {T' | T'.IsProperSubtree T}
@[simp] theorem mem_properSubtrees {T' T : RootedTree C} :
    T' ∈ T.properSubtrees ↔ T'.IsProperSubtree T := Iff.rfl
@[simp] theorem not_isProperSubtree_single (T : RootedTree C) : ¬T.IsProperSubtree (.single C) :=
  fun h ↦ by cases h
@[simp] theorem not_isProperSubtree_node_nil (T : RootedTree C) : ¬T.IsProperSubtree (.node []) :=
  fun h ↦ by cases h
@[simp] theorem properSubtrees_single (C : Type*) : (single C).properSubtrees = ∅ := by ext T; simp
theorem IsProperSubtree.isRootedSubtree {S T : RootedTree C} (h : S.IsProperSubtree T) :
    S.IsRootedSubtree T := by
  induction h with
  | drop_head p rest => exact isRootedSubtree_join_right (.node [p]) (.node rest)
  | shrink_head a rest _ ih =>
    exact ⟨[], rest, (a, _), rfl, rfl, ih, IsRootedSubtree.refl (.node rest)⟩
  | tail p _ ih =>
    rcases p with ⟨a, R⟩; exact ⟨[], _, (a, R), rfl, rfl, .refl R, ih⟩
/-- Decomposition of proper subtrees across `T.join S` (lines 408–410). -/
theorem isProperSubtree_join_iff {T S R : RootedTree C} :
    R.IsProperSubtree (T.join S) ↔
      (∃ T' : RootedTree C, T'.IsProperSubtree T ∧ R = T'.join S) ∨
        (∃ S' : RootedTree C, S'.IsProperSubtree S ∧ R = T.join S') := by
  cases T with | node b₁ => cases S with | node b₂ =>
  induction b₁ generalizing R with
  | nil => simp
  | cons p rest ih =>
    refine ⟨fun h ↦ ?_, ?_⟩
    · cases R with | node r =>
      cases h with
      | drop_head => exact Or.inl ⟨RootedTree.node rest, .drop_head p rest, rfl⟩
      | shrink_head a _ hR =>
        exact Or.inl ⟨RootedTree.node ((a, _) :: rest), .shrink_head a rest hR, rfl⟩
      | tail _ htail =>
        rcases ih.mp htail with ⟨⟨t₁⟩, ht₁, hEq⟩ | ⟨⟨s₁⟩, hs₁, hEq⟩
        · cases hEq; exact Or.inl ⟨RootedTree.node (p :: t₁), .tail p ht₁, rfl⟩
        · cases hEq; exact Or.inr ⟨RootedTree.node s₁, hs₁, rfl⟩
    · rintro (⟨⟨t₁⟩, ht₁, rfl⟩ | ⟨⟨s₁⟩, hs₁, rfl⟩)
      · cases ht₁ with
        | drop_head => exact .drop_head p (rest ++ b₂)
        | shrink_head a _ hR => exact .shrink_head a (rest ++ b₂) hR
        | tail _ htail => exact .tail p (ih.mpr (Or.inl ⟨RootedTree.node _, htail, rfl⟩))
      · exact .tail p (ih.mpr (Or.inr ⟨RootedTree.node s₁, hs₁, rfl⟩))
end RootedTree

/-! ### Tree Acceptance, Root Images, Quotients, and Regularity -/

/-- The quotient $L / (T, t) = \{S \mid T \stackrel{t,s}{\Join} S \in L\}$ (line 324). -/
def treeQuotient {C : Type*} (L : Set (RootedTree C)) (T : RootedTree C) : Set (RootedTree C) :=
  {S | T.join S ∈ L}
@[simp] theorem mem_treeQuotient {C : Type*} (L : Set (RootedTree C)) (T S : RootedTree C) :
    S ∈ treeQuotient L T ↔ T.join S ∈ L := Iff.rfl
/-- The Myhill-Nerode equivalence relation $\sim_L$ on rooted trees (line 325). -/
def treeNerodeSetoid {C : Type*} (L : Set (RootedTree C)) : Setoid (RootedTree C) where
  r T S := treeQuotient L T = treeQuotient L S
  iseqv := ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩
theorem treeNerodeSetoid_rel {C : Type*} (L : Set (RootedTree C)) (T S : RootedTree C) :
    (treeNerodeSetoid L).r T S ↔ treeQuotient L T = treeQuotient L S := Iff.rfl
/-- A set of decorated trees `L` is *regular* if $\sim_L$ has finitely many classes (line 325). -/
def IsRegularTreeLanguage {C : Type*} (L : Set (RootedTree C)) : Prop :=
  Finite (Quotient (treeNerodeSetoid L))
/-- If `treeQuotient L` factors through a map into a finite type `α`, then `L` is regular. -/
theorem IsRegularTreeLanguage.of_factor {C α : Type*} [Finite α] {L : Set (RootedTree C)}
    (f : RootedTree C → α) (hf : ∀ T S, f T = f S → treeQuotient L T = treeQuotient L S) :
    IsRegularTreeLanguage L := by
  refine Finite.of_injective (fun q : Quotient (treeNerodeSetoid L) ↦ f q.out) fun q₁ q₂ h ↦ ?_
  rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]; exact Quotient.sound (hf q₁.out q₂.out h)
/-- The set $M$ of minimal trees outside a tree language `L` (Lemma 13, line 400): `T ∉ L`, every
proper rooted subtree `T' ∈ T.properSubtrees` lies in `L` (removing a non-root vertex/leaf,
lines 405–410), and every root-deleted branch component `p.2` (`p ∈ T.branches`) lies in `L`
(removing the root vertex, line 411). -/
def minimalOutsideTrees {C : Type*} (L : Set (RootedTree C)) : Set (RootedTree C) :=
  {T | T ∉ L ∧ (∀ T' ∈ T.properSubtrees, T' ∈ L) ∧ ∀ p ∈ T.branches, p.2 ∈ L}
@[simp] theorem mem_minimalOutsideTrees_iff {C : Type*} (L : Set (RootedTree C))
    (T : RootedTree C) :
    T ∈ minimalOutsideTrees L ↔
      T ∉ L ∧ (∀ T' ∈ T.properSubtrees, T' ∈ L) ∧ ∀ p ∈ T.branches, p.2 ∈ L := Iff.rfl
theorem join_mem_minimalOutsideTrees_iff {C : Type*} (L : Set (RootedTree C)) (T S : RootedTree C) :
    T.join S ∈ minimalOutsideTrees L ↔
      T.join S ∉ L ∧ (∀ T' ∈ T.properSubtrees, T'.join S ∈ L) ∧
        (∀ S' ∈ S.properSubtrees, T.join S' ∈ L) ∧
        (∀ p ∈ T.branches, p.2 ∈ L) ∧ (∀ p ∈ S.branches, p.2 ∈ L) := by
  simp only [mem_minimalOutsideTrees_iff, RootedTree.mem_properSubtrees, RootedTree.branches_join,
    List.mem_append]
  refine ⟨fun ⟨hnot, hall, hbr⟩ ↦ ⟨hnot,
    fun T' h ↦ hall _ (RootedTree.isProperSubtree_join_iff.mpr (.inl ⟨T', h, rfl⟩)),
    fun S' h ↦ hall _ (RootedTree.isProperSubtree_join_iff.mpr (.inr ⟨S', h, rfl⟩)),
    fun p hp ↦ hbr p (Or.inl hp), fun p hp ↦ hbr p (Or.inr hp)⟩,
    fun ⟨hnot, hT, hS, hbT, hbS⟩ ↦ ⟨hnot, fun R hR ↦ ?_, fun p hp ↦ hp.elim (hbT p) (hbS p)⟩⟩
  rcases RootedTree.isProperSubtree_join_iff.mp hR with ⟨T', h, rfl⟩ | ⟨S', h, rfl⟩
  · exact hT T' h
  · exact hS S' h

/-! ### Definition 12: Bottom-Up Decorated Tree Automaton -/

/-- **Definition 12**: A bottom-up decorated tree automaton $A = (Q, \Gamma, F)$ over edge-color
set `C` and state type `Q`, with star transition rules `rules` and accepting states `accept`. -/
structure BottomUpTreeAutomaton (C Q : Type*) where
  /-- Star transition rules `(star, p)` representing $S(q_1, \dots, q_n) \to p$. -/
  rules : Set (List (DirArrow C × Q) × Q)
  /-- Accepting root states $F \subseteq Q$. -/
  accept : Set Q

namespace BottomUpTreeAutomaton
variable {C Q : Type*}
/-- Inductive bottom-up acceptance of a rooted tree `T` at state `p : Q`. -/
inductive AcceptsAt (A : BottomUpTreeAutomaton C Q) : (T : RootedTree C) → (p : Q) → Prop
  | node (branches : List (DirArrow C × RootedTree C)) (q : Fin branches.length → Q) (p : Q)
      (hrule : (List.ofFn (fun i : Fin branches.length ↦ ((branches.get i).1, q i)), p) ∈ A.rules)
      (hchildren : ∀ i : Fin branches.length, AcceptsAt A (branches.get i).2 (q i)) :
      AcceptsAt A (.node branches) p
/-- The tree language $L(A)$ accepted by a bottom-up decorated tree automaton `A`. -/
def language (A : BottomUpTreeAutomaton C Q) : Set (RootedTree C) :=
  {T | ∃ q ∈ A.accept, A.AcceptsAt T q}
@[simp] theorem mem_language_iff (A : BottomUpTreeAutomaton C Q) (T : RootedTree C) :
    T ∈ A.language ↔ ∃ q ∈ A.accept, A.AcceptsAt T q := Iff.rfl
end BottomUpTreeAutomaton

/-! ### Graph-Based Tree Languages: Propositions 9, 10, 11 and Lemma 13 -/

namespace DecoratedGraph
variable {V V₁ V₂ C : Type*}
/-- Recursive acceptance of a rooted tree `T` in a decorated graph `G` starting at vertex `u : V`.
-/
def AcceptsRootedTreeAt (G : DecoratedGraph V C) (T : RootedTree C) (u : V) : Prop :=
  match T with | .node branches => go G branches u
where
  /-- Auxiliary recursion checking tree acceptance across a list of branches at vertex `u`. -/
  go (G : DecoratedGraph V C) : List (DirArrow C × RootedTree C) → V → Prop
    | [], _ => True
    | (a, T) :: rest, u => (∃ v ∈ G.toNFA.step u a, G.AcceptsRootedTreeAt T v) ∧ go G rest u
@[simp] theorem acceptsRootedTreeAt_single (G : DecoratedGraph V C) (u : V) :
    G.AcceptsRootedTreeAt (.single C) u := trivial
@[simp] theorem acceptsRootedTreeAt_node_nil (G : DecoratedGraph V C) (u : V) :
    G.AcceptsRootedTreeAt (.node []) u := trivial
@[simp] theorem acceptsRootedTreeAt_cons (G : DecoratedGraph V C) (a : DirArrow C)
    (T : RootedTree C) (rest : List (DirArrow C × RootedTree C)) (u : V) :
    G.AcceptsRootedTreeAt (.node ((a, T) :: rest)) u ↔
      (∃ v ∈ G.toNFA.step u a, G.AcceptsRootedTreeAt T v) ∧
        G.AcceptsRootedTreeAt (.node rest) u := Iff.rfl
theorem acceptsRootedTreeAt_node (G : DecoratedGraph V C)
    (branches : List (DirArrow C × RootedTree C)) (u : V) :
    G.AcceptsRootedTreeAt (.node branches) u ↔
      ∀ p ∈ branches, ∃ v ∈ G.toNFA.step u p.1, G.AcceptsRootedTreeAt p.2 v := by
  induction branches with
  | nil => simp
  | cons p rest ih => rcases p with ⟨a, T⟩; rw [acceptsRootedTreeAt_cons, ih, List.forall_mem_cons]
@[simp] theorem acceptsRootedTreeAt_join (G : DecoratedGraph V C) (T S : RootedTree C) (u : V) :
    G.AcceptsRootedTreeAt (T.join S) u ↔
      G.AcceptsRootedTreeAt T u ∧ G.AcceptsRootedTreeAt S u := by
  cases T with | node b₁ => cases S with | node b₂ =>
  simp [RootedTree.join, acceptsRootedTreeAt_node, or_imp, forall_and]
@[simp] theorem acceptsRootedTreeAt_double (G : DecoratedGraph V C) (T : RootedTree C) (u : V) :
    G.AcceptsRootedTreeAt T.double u ↔ G.AcceptsRootedTreeAt T u := by simp [RootedTree.double]
@[simp] theorem acceptsRootedTreeAt_branchTree (G : DecoratedGraph V C) (a : DirArrow C)
    (T : RootedTree C) (u : V) : G.AcceptsRootedTreeAt (.branchTree a T) u ↔
      ∃ v ∈ G.toNFA.step u a, G.AcceptsRootedTreeAt T v := by simp [RootedTree.branchTree]
/-- A decorated graph homomorphism `f : G →dg H` maps a tree accepted at `u` to `f u`. -/
theorem Hom.acceptsRootedTreeAt {G : DecoratedGraph V₁ C} {H : DecoratedGraph V₂ C}
    (f : G →dg H) {T : RootedTree C} {u : V₁} (h : G.AcceptsRootedTreeAt T u) :
    H.AcceptsRootedTreeAt T (f u) := by
  induction T using RootedTree.cons_ind generalizing u with
  | nil => trivial
  | cons a S rest ihS ihrest =>
    obtain ⟨⟨v, hv, hS⟩, hrest⟩ := h; refine ⟨⟨f v, ?_, ihS hS⟩, ihrest hrest⟩
    cases a <;> exact f.map_adj hv
/-- Every rooted tree `T` is accepted by its own decorated graph `T.toDecoratedGraph` at `T.root`.
-/
theorem acceptsRootedTreeAt_toDecoratedGraph_root (T : RootedTree C) :
    T.toDecoratedGraph.AcceptsRootedTreeAt T T.root := by
  induction T using RootedTree.cons_ind with
  | nil => trivial
  | cons a S rest ihS ihrest =>
    exact ⟨⟨.inl S.root, RootedTree.root_step_headBranch a S rest,
      (RootedTree.headBranchHom a S rest).acceptsRootedTreeAt ihS⟩,
      (RootedTree.tailBranchesHom a S rest).acceptsRootedTreeAt ihrest⟩
/-- `G` accepts `T` at `u` iff there is a homomorphism `f : T.toDecoratedGraph →dg G` with
`f T.root = u`. -/
theorem acceptsRootedTreeAt_iff_exists_hom (G : DecoratedGraph V C) (T : RootedTree C) (u : V) :
    G.AcceptsRootedTreeAt T u ↔ ∃ f : T.toDecoratedGraph →dg G, f T.root = u := by
  refine ⟨fun h ↦ ?_, fun ⟨f, hf⟩ ↦ hf ▸ f.acceptsRootedTreeAt
    (acceptsRootedTreeAt_toDecoratedGraph_root T)⟩
  induction T using RootedTree.cons_ind generalizing u with
  | nil => exact ⟨⟨fun _ ↦ u, False.elim⟩, rfl⟩
  | cons a S rest ihS ihrest =>
    obtain ⟨⟨v, hv, hS⟩, hrest⟩ := h
    obtain ⟨f₁, hf₁⟩ := ihS v hS; obtain ⟨f₂, hf₂⟩ := ihrest u hrest
    refine ⟨⟨Sum.elim f₁ f₂, fun {x y c} hadj ↦ ?_⟩, hf₂⟩
    rcases hadj with hsum | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · cases x <;> cases y
      · exact f₁.map_adj hsum
      · exact False.elim hsum
      · exact False.elim hsum
      · exact f₂.map_adj hsum
    · change G.adj (f₂ (RootedTree.node rest).root) (f₁ S.root) c; rw [hf₁, hf₂]; exact hv
    · change G.adj (f₁ S.root) (f₂ (RootedTree.node rest).root) c; rw [hf₁, hf₂]; exact hv
/-- The set $\Lambda_{(T, t) \to G}$ of possible images of the root of `T` in `G` (line 333). -/
def rootImages (G : DecoratedGraph V C) (T : RootedTree C) : Set V :=
  {u : V | G.AcceptsRootedTreeAt T u}
@[simp] theorem mem_rootImages (G : DecoratedGraph V C) (T : RootedTree C) (u : V) :
    u ∈ G.rootImages T ↔ G.AcceptsRootedTreeAt T u := Iff.rfl
@[simp] theorem rootImages_single (G : DecoratedGraph V C) :
    G.rootImages (.single C) = Set.univ := by ext u; simp
@[simp] theorem rootImages_join (G : DecoratedGraph V C) (T S : RootedTree C) :
    G.rootImages (T.join S) = G.rootImages T ∩ G.rootImages S := by ext u; simp
@[simp] theorem rootImages_double (G : DecoratedGraph V C) (T : RootedTree C) :
    G.rootImages T.double = G.rootImages T := by ext u; simp
@[simp] theorem rootImages_branchTree (G : DecoratedGraph V C) (a : DirArrow C) (T : RootedTree C) :
    G.rootImages (.branchTree a T) = {u | ∃ v ∈ G.toNFA.step u a, v ∈ G.rootImages T} := by
  ext u; simp
@[simp] theorem rootImages_cons (G : DecoratedGraph V C) (a : DirArrow C) (T : RootedTree C)
    (rest : List (DirArrow C × RootedTree C)) : G.rootImages (.node ((a, T) :: rest)) =
      G.rootImages (.branchTree a T) ∩ G.rootImages (.node rest) := by ext u; simp
/-- The graph-based tree language $L^{\mathrm{tree}}(G)$ of trees mapping to `G` (line 331). -/
def treeLanguage (G : DecoratedGraph V C) : Set (RootedTree C) := {T | (G.rootImages T).Nonempty}
theorem mem_treeLanguage_iff (G : DecoratedGraph V C) {T : RootedTree C} :
    T ∈ G.treeLanguage ↔ (G.rootImages T).Nonempty := Iff.rfl
/-- `T ∈ G.treeLanguage` if and only if there is a decorated graph homomorphism $T \to G$. -/
theorem mem_treeLanguage_iff_nonempty_hom (G : DecoratedGraph V C) {T : RootedTree C} :
    T ∈ G.treeLanguage ↔ Nonempty (T.toDecoratedGraph →dg G) := by
  rw [mem_treeLanguage_iff]; refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨f⟩ ↦ ?_⟩
  · obtain ⟨f, _⟩ := (G.acceptsRootedTreeAt_iff_exists_hom T u).mp hu; exact ⟨f⟩
  · exact ⟨f T.root, (G.acceptsRootedTreeAt_iff_exists_hom T (f T.root)).mpr ⟨f, rfl⟩⟩
@[simp] theorem single_mem_treeLanguage_iff (G : DecoratedGraph V C) :
    RootedTree.single C ∈ G.treeLanguage ↔ Nonempty V := by simp [treeLanguage, Set.Nonempty]
/-- Root-joining in $L^{\mathrm{tree}}(G)$ (line 335). -/
theorem join_mem_treeLanguage_iff (G : DecoratedGraph V C) {T S : RootedTree C} :
    T.join S ∈ G.treeLanguage ↔ (G.rootImages T ∩ G.rootImages S).Nonempty := by
  rw [mem_treeLanguage_iff, rootImages_join]
@[simp] theorem double_mem_treeLanguage_iff (G : DecoratedGraph V C) {T : RootedTree C} :
    T.double ∈ G.treeLanguage ↔ T ∈ G.treeLanguage := by simp [mem_treeLanguage_iff]
theorem self_mem_treeLanguage (T : RootedTree C) : T ∈ T.toDecoratedGraph.treeLanguage :=
  ⟨T.root, acceptsRootedTreeAt_toDecoratedGraph_root T⟩
/-- If `S` is a rooted subtree of `T`, any vertex of `G` accepting `T` also accepts `S`. -/
theorem acceptsRootedTreeAt_of_isRootedSubtree (G : DecoratedGraph V C) {S T : RootedTree C}
    (hsub : S.IsRootedSubtree T) {u : V} (hT : G.AcceptsRootedTreeAt T u) :
    G.AcceptsRootedTreeAt S u := by
  induction S using RootedTree.ind generalizing T u with
  | node b₁ ih =>
    cases T with | node b₂ =>
    have hmem := RootedTree.isRootedSubtree_go_exists_mem hsub
    rw [acceptsRootedTreeAt_node] at hT ⊢
    intro p hp; obtain ⟨q, hq, heq, hsub'⟩ := hmem p hp; obtain ⟨v, hv, hq_acc⟩ := hT q hq
    exact ⟨v, heq ▸ hv, ih p hp hsub' hq_acc⟩
/-- If `S.IsRootedSubtree T`, then $\Lambda_{(T, t) \to G} \subseteq \Lambda_{(S, s) \to G}$. -/
theorem rootImages_subset_of_isRootedSubtree (G : DecoratedGraph V C) {S T : RootedTree C}
    (hsub : S.IsRootedSubtree T) : G.rootImages T ⊆ G.rootImages S :=
  fun _ hu ↦ G.acceptsRootedTreeAt_of_isRootedSubtree hsub hu
/-- **Proposition 10(1) (`prop:basic-prop-tree`)**: $L^{\mathrm{tree}}(G)$ is closed under
subtrees. -/
theorem treeLanguage_of_isSubtree (G : DecoratedGraph V C) {S T : RootedTree C}
    (hsub : S.IsSubtree T) (hT : T ∈ G.treeLanguage) : S ∈ G.treeLanguage := by
  induction hsub with
  | of_isRootedSubtree h =>
    obtain ⟨u, hu⟩ := hT; exact ⟨u, G.rootImages_subset_of_isRootedSubtree h hu⟩
  | branch p hp _ ih =>
    obtain ⟨u, hu⟩ := hT; rw [mem_rootImages, acceptsRootedTreeAt_node] at hu
    obtain ⟨v, _, hv⟩ := hu p hp; exact ih ⟨v, hv⟩
/-- Equal root-image sets induce equal tree quotients (line 335). -/
theorem treeQuotient_treeLanguage_eq_of_rootImages_eq (G : DecoratedGraph V C)
    {T S : RootedTree C} (h : G.rootImages T = G.rootImages S) :
    treeQuotient G.treeLanguage T = treeQuotient G.treeLanguage S := by
  ext R; simp [treeQuotient, join_mem_treeLanguage_iff, h]
/-- **Proposition 9 (`prop:tree-mapping-regular`)**: For any finite decorated graph `G`, the set
$L^{\mathrm{tree}}(G)$ of decorated trees mapping to `G` is regular. -/
theorem isRegularTreeLanguage_treeLanguage [Finite V] (G : DecoratedGraph V C) :
    IsRegularTreeLanguage G.treeLanguage :=
  IsRegularTreeLanguage.of_factor G.rootImages
    (fun _ _ h ↦ G.treeQuotient_treeLanguage_eq_of_rootImages_eq h)
/-- Explicit upper bound $2^{|V|}$ on the number of Nerode classes of $L^{\mathrm{tree}}(G)$. -/
theorem card_treeNerodeQuotient_le [Fintype V] (G : DecoratedGraph V C) :
    Nat.card (Quotient (treeNerodeSetoid G.treeLanguage)) ≤ 2 ^ Fintype.card V := by
  classical
  have hinj : Function.Injective
      (fun q : Quotient (treeNerodeSetoid G.treeLanguage) ↦ (G.rootImages q.out).toFinset) := by
    intro q₁ q₂ h; rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]; apply Quotient.sound
    apply G.treeQuotient_treeLanguage_eq_of_rootImages_eq; ext u; simpa using Finset.ext_iff.mp h u
  calc Nat.card (Quotient (treeNerodeSetoid G.treeLanguage))
      ≤ Nat.card (Finset V) := Nat.card_le_card_of_injective _ hinj
    _ = 2 ^ Fintype.card V := by simp [Nat.card_eq_fintype_card]
@[simp] theorem acceptsRootedTreeAt_disjointUnion_inl (G : DecoratedGraph V₁ C)
    (H : DecoratedGraph V₂ C) (T : RootedTree C) (u : V₁) :
    (G ⊔dg H).AcceptsRootedTreeAt T (.inl u) ↔ G.AcceptsRootedTreeAt T u := by
  refine ⟨fun h ↦ ?_, (inlHom G H).acceptsRootedTreeAt⟩
  induction T using RootedTree.cons_ind generalizing u with
  | nil => trivial
  | cons a S rest ihS ihrest =>
    obtain ⟨⟨w, hw, hS⟩, hrest⟩ := h; refine ⟨?_, ihrest u hrest⟩
    cases w with
    | inl v => refine ⟨v, ?_, ihS v hS⟩; cases a <;> exact hw
    | inr v => cases a <;> exact False.elim hw
@[simp] theorem acceptsRootedTreeAt_disjointUnion_inr (G : DecoratedGraph V₁ C)
    (H : DecoratedGraph V₂ C) (T : RootedTree C) (v : V₂) :
    (G ⊔dg H).AcceptsRootedTreeAt T (.inr v) ↔ H.AcceptsRootedTreeAt T v := by
  refine ⟨fun h ↦ ?_, (inrHom G H).acceptsRootedTreeAt⟩
  induction T using RootedTree.cons_ind generalizing v with
  | nil => trivial
  | cons a S rest ihS ihrest =>
    obtain ⟨⟨w, hw, hS⟩, hrest⟩ := h; refine ⟨?_, ihrest v hrest⟩
    cases w with
    | inl u => cases a <;> exact False.elim hw
    | inr v' => refine ⟨v', ?_, ihS v' hS⟩; cases a <;> exact hw
/-- **Proposition 10(2) (`prop:basic-prop-tree`)**:
$L^{\mathrm{tree}}(G \sqcup H) = L^{\mathrm{tree}}(G) \cup L^{\mathrm{tree}}(H)$. -/
@[simp] theorem treeLanguage_disjointUnion (G : DecoratedGraph V₁ C) (H : DecoratedGraph V₂ C) :
    (G ⊔dg H).treeLanguage = G.treeLanguage ∪ H.treeLanguage := by
  ext T; simp only [mem_treeLanguage_iff, Set.Nonempty, mem_rootImages, Sum.exists,
    acceptsRootedTreeAt_disjointUnion_inl, acceptsRootedTreeAt_disjointUnion_inr, Set.mem_union]
@[simp] theorem acceptsRootedTreeAt_tensorProd (G : DecoratedGraph V₁ C) (H : DecoratedGraph V₂ C)
    (T : RootedTree C) (x : V₁ × V₂) : (G ×dg H).AcceptsRootedTreeAt T x ↔
      G.AcceptsRootedTreeAt T x.1 ∧ H.AcceptsRootedTreeAt T x.2 := by
  refine ⟨fun h ↦ ⟨(fstHom G H).acceptsRootedTreeAt h, (sndHom G H).acceptsRootedTreeAt h⟩, ?_⟩
  rintro ⟨hG, hH⟩; induction T using RootedTree.cons_ind generalizing x with
  | nil => trivial
  | cons a S rest ihS ihrest =>
    obtain ⟨⟨u', hu', hSG⟩, hrestG⟩ := hG; obtain ⟨⟨v', hv', hSH⟩, hrestH⟩ := hH
    refine ⟨⟨(u', v'), ?_, ihS (u', v') hSG hSH⟩, ihrest x hrestG hrestH⟩
    cases a <;> exact ⟨hu', hv'⟩
/-- **Proposition 10(3) (`prop:basic-prop-tree`)**:
$L^{\mathrm{tree}}(G \times H) = L^{\mathrm{tree}}(G) \cap L^{\mathrm{tree}}(H)$. -/
@[simp] theorem treeLanguage_tensorProd (G : DecoratedGraph V₁ C) (H : DecoratedGraph V₂ C) :
    (G ×dg H).treeLanguage = G.treeLanguage ∩ H.treeLanguage := by
  ext T; simp only [mem_treeLanguage_iff, Set.Nonempty, mem_rootImages, Prod.exists,
    acceptsRootedTreeAt_tensorProd, exists_and_left, exists_and_right, Set.mem_inter_iff]
/-- A homomorphism `f : G →dg H` induces $L^{\mathrm{tree}}(G) \subseteq L^{\mathrm{tree}}(H)$. -/
theorem Hom.treeLanguage_subset {G : DecoratedGraph V₁ C} {H : DecoratedGraph V₂ C}
    (f : G →dg H) : G.treeLanguage ⊆ H.treeLanguage :=
  fun _ ⟨u, hu⟩ ↦ ⟨f u, f.acceptsRootedTreeAt hu⟩
/-- A covering map `f : G →dg H` reflects and preserves tree acceptance at every vertex. -/
theorem Hom.IsCoveringMap.acceptsRootedTreeAt_iff {G : DecoratedGraph V₁ C}
    {H : DecoratedGraph V₂ C} {f : G →dg H} (hf : f.IsCoveringMap) (T : RootedTree C) (u : V₁) :
    H.AcceptsRootedTreeAt T (f u) ↔ G.AcceptsRootedTreeAt T u := by
  refine ⟨fun h ↦ ?_, f.acceptsRootedTreeAt⟩
  induction T using RootedTree.cons_ind generalizing u with
  | nil => trivial
  | cons a S rest ihS ihrest =>
    obtain ⟨⟨w', hw', hS⟩, hrest⟩ := h; refine ⟨?_, ihrest u hrest⟩
    cases a with
    | fwd c => obtain ⟨w, ⟨huw, rfl⟩, _⟩ := hf.existsUnique_out u hw'; exact ⟨w, huw, ihS w hS⟩
    | bwd c => obtain ⟨w, ⟨hwu, rfl⟩, _⟩ := hf.existsUnique_in u hw'; exact ⟨w, hwu, ihS w hS⟩
/-- **Proposition 10(4) (`prop:basic-prop-tree`)**: A covering map preserves $L^{\mathrm{tree}}$. -/
theorem Hom.IsCoveringMap.treeLanguage_eq {G : DecoratedGraph V₁ C} {H : DecoratedGraph V₂ C}
    {f : G →dg H} (hf : f.IsCoveringMap) : G.treeLanguage = H.treeLanguage := by
  refine Set.Subset.antisymm f.treeLanguage_subset fun T ⟨u', hu'⟩ ↦ ?_
  obtain ⟨u, rfl⟩ := hf.surjective u'; exact ⟨u, (hf.acceptsRootedTreeAt_iff T u).mp hu'⟩
/-- **Proposition 10(4) (`prop:basic-prop-tree`)**: If `G` covers `H`, then
$L^{\mathrm{tree}}(G) = L^{\mathrm{tree}}(H)$. -/
theorem IsCover.treeLanguage_eq {G : DecoratedGraph V₁ C} {H : DecoratedGraph V₂ C}
    (h : G.IsCover H) : G.treeLanguage = H.treeLanguage := by
  obtain ⟨f, hf⟩ := h; exact hf.treeLanguage_eq
/-- `G` contains a non-empty subgraph in which every vertex has in-degree and out-degree at least 1
in every color `c : C`. -/
def HasBiRegularSubgraph (G : DecoratedGraph V C) : Prop :=
  ∃ S : Set V, S.Nonempty ∧ ∀ u ∈ S, ∀ a : DirArrow C, ∃ v ∈ S, v ∈ G.toNFA.step u a
/-- The full `arrows`-branching rooted tree of depth `k`. -/
def fullTree (arrows : List (DirArrow C)) : ℕ → RootedTree C
  | 0 => .single C | k + 1 => .node (arrows.map fun a ↦ (a, fullTree arrows k))
theorem fullTree_isRootedSubtree_succ (arrows : List (DirArrow C)) (k : ℕ) :
    (fullTree arrows k).IsRootedSubtree (fullTree arrows (k + 1)) := by
  induction k with
  | zero => exact RootedTree.single_isRootedSubtree _
  | succ k ih =>
    have hmap : ∀ l : List (DirArrow C),
        (RootedTree.node (l.map fun a ↦ (a, fullTree arrows k))).IsRootedSubtree
          (.node (l.map fun a ↦ (a, fullTree arrows (k + 1)))) := fun l ↦ by
      induction l with
      | nil => trivial
      | cons a rest ihrest =>
        exact ⟨[], rest.map fun b ↦ (b, fullTree arrows (k + 1)),
          (a, fullTree arrows (k + 1)), rfl, rfl, ih, ihrest⟩
    exact hmap arrows
theorem mem_rootImages_fullTree_succ (G : DecoratedGraph V C) (arrows : List (DirArrow C))
    (k : ℕ) (u : V) : u ∈ G.rootImages (fullTree arrows (k + 1)) ↔
      ∀ a ∈ arrows, ∃ v ∈ G.rootImages (fullTree arrows k), v ∈ G.toNFA.step u a := by
  rw [fullTree, mem_rootImages, acceptsRootedTreeAt_node, List.forall_mem_map]
  exact forall₂_congr fun a _ ↦ ⟨fun ⟨v, hv₁, hv₂⟩ ↦ ⟨v, hv₂, hv₁⟩,
    fun ⟨v, hv₂, hv₁⟩ ↦ ⟨v, hv₁, hv₂⟩⟩
private theorem exists_eq_succ_of_antitone [Finite V] (S : ℕ → Set V) (hanti : Antitone S) :
    ∃ m : ℕ, S (m + 1) = S m := by
  suffices ∀ n k : ℕ, (S k).ncard ≤ n → ∃ m : ℕ, S (m + 1) = S m from this (S 0).ncard 0 le_rfl
  intro n; induction n with
  | zero =>
    intro k hk; refine ⟨k, Set.Subset.antisymm (hanti (Nat.le_add_right k 1)) ?_⟩
    rw [(Set.ncard_eq_zero (Set.toFinite _)).mp (Nat.le_zero.mp hk)]; exact Set.empty_subset _
  | succ n ih =>
    intro k hk; by_cases h : S (k + 1) = S k; · exact ⟨k, h⟩
    · have hssub : S (k + 1) ⊂ S k := lt_of_le_of_ne (hanti (Nat.le_add_right k 1)) h
      have hlt : (S (k + 1)).ncard < (S k).ncard := Set.ncard_lt_ncard hssub (Set.toFinite _)
      exact ih (k + 1) (Nat.le_of_lt_succ (lt_of_lt_of_le hlt hk))
/-- **Proposition 11 (`prop:regular-graph-necessary`)**: For a finite decorated graph `G` over a
finite color set `C`, $L^{\mathrm{tree}}(G) = \mathbb{F}$ iff `G` has a bi-regular subgraph. -/
theorem treeLanguage_eq_univ_iff_hasBiRegularSubgraph [Finite V] [Finite C]
    (G : DecoratedGraph V C) : G.treeLanguage = Set.univ ↔ G.HasBiRegularSubgraph := by
  constructor
  · intro huniv; cases nonempty_fintype (DirArrow C)
    let arrows : List (DirArrow C) := Finset.univ.toList
    have harrows : ∀ a : DirArrow C, a ∈ arrows := fun a ↦ Finset.mem_toList.mpr (Finset.mem_univ a)
    let S : ℕ → Set V := fun k ↦ G.rootImages (fullTree arrows k)
    have hanti : Antitone S := antitone_nat_of_succ_le fun k ↦
      G.rootImages_subset_of_isRootedSubtree (fullTree_isRootedSubtree_succ arrows k)
    obtain ⟨m, hstab⟩ := exists_eq_succ_of_antitone S hanti
    refine ⟨S m, ?_, fun u hu a ↦ ?_⟩
    · rw [← mem_treeLanguage_iff, huniv]; exact Set.mem_univ _
    · rw [← hstab] at hu; exact (G.mem_rootImages_fullTree_succ arrows m u).mp hu a (harrows a)
  · rintro ⟨S, ⟨u₀, hu₀⟩, hS⟩
    have hacc : ∀ (T : RootedTree C), ∀ u ∈ S, G.AcceptsRootedTreeAt T u := fun T ↦ by
      induction T using RootedTree.ind with
      | node branches ih =>
        intro u hu; rw [acceptsRootedTreeAt_node]; intro p hp
        obtain ⟨v, hvS, hstep⟩ := hS u hu p.1; exact ⟨v, hstep, ih p hp v hvS⟩
    ext T; simp only [Set.mem_univ, iff_true, mem_treeLanguage_iff]; exact ⟨u₀, hacc T u₀ hu₀⟩
/-- The canonical bottom-up tree automaton associated with a decorated graph `G`. -/
def toBottomUpTreeAutomaton (G : DecoratedGraph V C) : BottomUpTreeAutomaton C V where
  rules := {r | ∀ s ∈ r.1, s.2 ∈ G.toNFA.step r.2 s.1}
  accept := Set.univ
@[simp] theorem toBottomUpTreeAutomaton_accept (G : DecoratedGraph V C) :
    G.toBottomUpTreeAutomaton.accept = Set.univ := rfl
theorem acceptsAt_toBottomUpTreeAutomaton_iff (G : DecoratedGraph V C) (T : RootedTree C) (u : V) :
    G.toBottomUpTreeAutomaton.AcceptsAt T u ↔ G.AcceptsRootedTreeAt T u := by
  constructor
  · intro h; induction h with
    | node branches q u hrule _ ih =>
      rw [acceptsRootedTreeAt_node]; intro p hp; obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
      exact ⟨q i, hrule ((branches.get i).1, q i) (List.mem_ofFn.mpr ⟨i, rfl⟩), ih i⟩
  · intro h; induction T using RootedTree.ind generalizing u with
    | node branches ih =>
      rw [acceptsRootedTreeAt_node] at h
      choose q hstep hacc using fun i : Fin branches.length ↦
        h (branches.get i) (List.get_mem branches i)
      refine ⟨branches, q, u, ?_,
        fun i ↦ ih (branches.get i) (List.get_mem branches i) (q i) (hacc i)⟩
      intro s hs; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hs; exact hstep i
@[simp] theorem language_toBottomUpTreeAutomaton (G : DecoratedGraph V C) :
    G.toBottomUpTreeAutomaton.language = G.treeLanguage := by
  ext T; simp [BottomUpTreeAutomaton.language, acceptsAt_toBottomUpTreeAutomaton_iff,
    mem_treeLanguage_iff, Set.Nonempty]
/-- Relativized minimality outside $L^{\mathrm{tree}}(G)$ over a candidate root-image set `W`. -/
def IsMinimalOutsideOn (G : DecoratedGraph V C) (W : Set V) (T : RootedTree C) : Prop :=
  (∀ w ∈ W, w ∉ G.rootImages T) ∧
    (∀ T' ∈ T.properSubtrees, ∃ w ∈ W, w ∈ G.rootImages T') ∧
    ∀ p ∈ T.branches, p.2 ∈ G.treeLanguage
theorem isMinimalOutsideOn_univ_iff (G : DecoratedGraph V C) (T : RootedTree C) :
    G.IsMinimalOutsideOn Set.univ T ↔ T ∈ minimalOutsideTrees G.treeLanguage := by
  simp [IsMinimalOutsideOn, minimalOutsideTrees, mem_treeLanguage_iff, Set.Nonempty]
theorem IsMinimalOutsideOn.tail (G : DecoratedGraph V C) {W : Set V}
    {p : DirArrow C × RootedTree C} {rest : List (DirArrow C × RootedTree C)}
    (h : G.IsMinimalOutsideOn W (.node (p :: rest))) :
    G.IsMinimalOutsideOn (W ∩ G.rootImages (.branchTree p.1 p.2)) (.node rest) := by
  refine ⟨fun w ⟨hwW, hwp⟩ hwrest ↦ h.1 w hwW ?_, fun T' hT' ↦ ?_,
    fun q hq ↦ h.2.2 q (List.mem_cons_of_mem p hq)⟩
  · rw [← p.eta, rootImages_cons]; exact ⟨hwp, hwrest⟩
  · cases T' with | node rest' =>
    obtain ⟨w, hwW, hw⟩ := h.2.1 (.node (p :: rest')) (.tail p hT')
    rw [← p.eta, rootImages_cons] at hw; exact ⟨w, ⟨hwW, hw.1⟩, hw.2⟩
theorem IsMinimalOutsideOn.head_branch (G : DecoratedGraph V C) {W : Set V}
    {a : DirArrow C} {R : RootedTree C} {rest : List (DirArrow C × RootedTree C)}
    (h : G.IsMinimalOutsideOn W (.node ((a, R) :: rest))) :
    G.IsMinimalOutsideOn
      {v : V | ∃ w ∈ W ∩ G.rootImages (.node rest), v ∈ G.toNFA.step w a} R := by
  have hR : R ∈ G.treeLanguage := h.2.2 (a, R) List.mem_cons_self
  refine ⟨fun v ⟨w, ⟨hwW, hwrest⟩, hstep⟩ hvR ↦ h.1 w hwW ?_, fun R' hR' ↦ ?_, fun q hq ↦ ?_⟩
  · rw [rootImages_cons, rootImages_branchTree]; exact ⟨⟨v, hstep, hvR⟩, hwrest⟩
  · obtain ⟨w, hwW, hw⟩ := h.2.1 (.node ((a, R') :: rest)) (.shrink_head a rest hR')
    rw [rootImages_cons, rootImages_branchTree] at hw
    obtain ⟨⟨v, hstep, hvR'⟩, hwrest⟩ := hw; exact ⟨v, ⟨w, ⟨hwW, hwrest⟩, hstep⟩, hvR'⟩
  · cases R with | node bR =>
    exact G.treeLanguage_of_isSubtree (RootedTree.IsSubtree.branch q hq (.refl q.2)) hR
theorem IsMinimalOutsideOn.length_le_ncard [Finite V] (G : DecoratedGraph V C) {W : Set V}
    {branches : List (DirArrow C × RootedTree C)}
    (h : G.IsMinimalOutsideOn W (.node branches)) : branches.length ≤ W.ncard := by
  induction branches generalizing W with
  | nil => exact Nat.zero_le _
  | cons p rest ih =>
    obtain ⟨v₀, hv₀W, hv₀rest⟩ := h.2.1 (.node rest) (.drop_head p rest)
    have hv₀_not : v₀ ∉ G.rootImages (.branchTree p.1 p.2) := fun hv₀p ↦ by
      apply h.1 v₀ hv₀W; rw [← p.eta, rootImages_cons]; exact ⟨hv₀p, hv₀rest⟩
    let W' := W ∩ G.rootImages (.branchTree p.1 p.2)
    have hssub : W' ⊂ W := ⟨Set.inter_subset_left, fun hsub ↦ hv₀_not (hsub hv₀W).2⟩
    have hlt : W'.ncard < W.ncard := Set.ncard_lt_ncard hssub (Set.toFinite W)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (h.tail G)) hlt)
theorem IsMinimalOutsideOn.maxRootDegree_le_card [Fintype V] (G : DecoratedGraph V C) {W : Set V}
    {T : RootedTree C} (h : G.IsMinimalOutsideOn W T) : T.maxRootDegree ≤ Fintype.card V := by
  cases T with | node branches =>
  exact (h.length_le_ncard G).trans ((Set.ncard_le_ncard (Set.subset_univ W)).trans
    (by simp [Set.ncard_univ, Nat.card_eq_fintype_card]))
theorem IsMinimalOutsideOn.head_maxRootDegree_succ_le_card [Fintype V] (G : DecoratedGraph V C)
    {W : Set V} {a : DirArrow C} {R : RootedTree C} {rest : List (DirArrow C × RootedTree C)}
    (h : G.IsMinimalOutsideOn W (.node ((a, R) :: rest))) :
    R.maxRootDegree + 1 ≤ Fintype.card V := by
  let WR : Set V := {v : V | ∃ w ∈ W ∩ G.rootImages (.node rest), v ∈ G.toNFA.step w a}
  have hWR : G.IsMinimalOutsideOn WR R := h.head_branch G
  obtain ⟨v₀, hv₀⟩ := h.2.2 (a, R) List.mem_cons_self
  have hv₀_not : v₀ ∉ WR := fun hv₀WR ↦ hWR.1 v₀ hv₀WR hv₀
  have hssub : WR ⊂ (Set.univ : Set V) :=
    ⟨Set.subset_univ WR, fun hsub ↦ hv₀_not (hsub (Set.mem_univ v₀))⟩
  have hlt : WR.ncard < Fintype.card V := by
    have h1 := Set.ncard_lt_ncard hssub (Set.toFinite Set.univ)
    simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using h1
  have hle : R.maxRootDegree ≤ WR.ncard := by
    cases R with | node bR => exact hWR.length_le_ncard G
  exact Nat.succ_le_of_lt (lt_of_le_of_lt hle hlt)
theorem IsMinimalOutsideOn.maxGraphDegree_le_card [Fintype V] (G : DecoratedGraph V C) {W : Set V}
    {T : RootedTree C} (h : G.IsMinimalOutsideOn W T) : T.maxGraphDegree ≤ Fintype.card V := by
  induction T using RootedTree.cons_ind generalizing W with
  | nil => exact Nat.zero_le _
  | cons a R rest ihR ihrest =>
    rw [RootedTree.maxGraphDegree_cons]
    exact max_le (h.maxRootDegree_le_card G)
      (max_le (h.head_maxRootDegree_succ_le_card G)
        (max_le (ihR (h.head_branch G)) (ihrest (h.tail G))))
theorem IsMinimalOutsideOn.maxDegree_le_card [Fintype V] (G : DecoratedGraph V C) {W : Set V}
    {T : RootedTree C} (h : G.IsMinimalOutsideOn W T) : T.maxDegree ≤ Fintype.card V :=
  (RootedTree.maxDegree_le_maxGraphDegree T).trans (h.maxGraphDegree_le_card G)
/-- **Lemma 13(1) (`lem:min-outside-L`)**: Every minimal tree outside $L^{\mathrm{tree}}(G)$ has
root degree at most $|V|$. -/
theorem maxRootDegree_le_card_of_mem_minimalOutsideTrees [Fintype V] (G : DecoratedGraph V C)
    {T : RootedTree C} (hT : T ∈ minimalOutsideTrees G.treeLanguage) :
    T.maxRootDegree ≤ Fintype.card V :=
  ((G.isMinimalOutsideOn_univ_iff T).mpr hT).maxRootDegree_le_card G
/-- **Lemma 13(1) (`lem:min-outside-L`)**: Every minimal tree outside $L^{\mathrm{tree}}(G)$ has
true maximum vertex degree (including parent edges at non-root vertices) at most $|V|$ (line 417).
-/
theorem maxGraphDegree_le_card_of_mem_minimalOutsideTrees [Fintype V] (G : DecoratedGraph V C)
    {T : RootedTree C} (hT : T ∈ minimalOutsideTrees G.treeLanguage) :
    T.maxGraphDegree ≤ Fintype.card V :=
  ((G.isMinimalOutsideOn_univ_iff T).mpr hT).maxGraphDegree_le_card G
/-- **Lemma 13(1) (`lem:min-outside-L`)**: Every minimal tree outside $L^{\mathrm{tree}}(G)$ has
maximum branching arity at most $|V|$ (line 417). -/
theorem maxDegree_le_card_of_mem_minimalOutsideTrees [Fintype V] (G : DecoratedGraph V C)
    {T : RootedTree C} (hT : T ∈ minimalOutsideTrees G.treeLanguage) :
    T.maxDegree ≤ Fintype.card V :=
  ((G.isMinimalOutsideOn_univ_iff T).mpr hT).maxDegree_le_card G
/-- The triple $(\Lambda_{(T, t) \to G}, \Lambda_{(T-1, t) \to G}, \text{branches} \subseteq L)$
uniquely determines $M / (T, t)$ (lines 405–414). -/
theorem treeQuotient_minimalOutsideTrees_eq_of_rootImages_pair_eq (G : DecoratedGraph V C)
    {T₁ T₂ : RootedTree C} (h₀ : G.rootImages T₁ = G.rootImages T₂)
    (h₁ : G.rootImages '' T₁.properSubtrees = G.rootImages '' T₂.properSubtrees)
    (h₂ : (∀ p ∈ T₁.branches, p.2 ∈ G.treeLanguage) ↔
      (∀ p ∈ T₂.branches, p.2 ∈ G.treeLanguage)) :
    treeQuotient (minimalOutsideTrees G.treeLanguage) T₁ =
      treeQuotient (minimalOutsideTrees G.treeLanguage) T₂ := by
  ext S; simp only [mem_treeQuotient, join_mem_minimalOutsideTrees_iff, join_mem_treeLanguage_iff]
  have haux : ∀ T : RootedTree C,
      (∀ T' ∈ T.properSubtrees, (G.rootImages T' ∩ G.rootImages S).Nonempty) ↔
        ∀ A ∈ G.rootImages '' T.properSubtrees, (A ∩ G.rootImages S).Nonempty :=
    fun _ ↦ ⟨fun h _ ⟨T', hT', hEq⟩ ↦ hEq ▸ h T' hT',
      fun h T' hT' ↦ h (G.rootImages T') (Set.mem_image_of_mem G.rootImages hT')⟩
  rw [haux T₁, haux T₂, h₀, h₁, h₂]
/-- **Lemma 13(2) (`lem:min-outside-L`)**: For any finite decorated graph `G`, the set of minimal
trees outside $L^{\mathrm{tree}}(G)$ is a regular tree language. -/
theorem isRegularTreeLanguage_minimalOutsideTrees [Finite V] (G : DecoratedGraph V C) :
    IsRegularTreeLanguage (minimalOutsideTrees G.treeLanguage) :=
  IsRegularTreeLanguage.of_factor
    (fun T ↦ (G.rootImages T,
      (G.rootImages '' T.properSubtrees, ∀ p ∈ T.branches, p.2 ∈ G.treeLanguage)))
    (fun _ _ h ↦ G.treeQuotient_minimalOutsideTrees_eq_of_rootImages_pair_eq
      (Prod.ext_iff.mp h).1 (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).1
      (iff_of_eq (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2))
end DecoratedGraph

namespace RootedTree
variable {C : Type*}
/-- If `S.IsRootedSubtree T`, there is a root-preserving decorated graph homomorphism
`S.toDecoratedGraph →dg T.toDecoratedGraph`. -/
theorem IsRootedSubtree.exists_hom_root {S T : RootedTree C} (h : S.IsRootedSubtree T) :
    ∃ f : S.toDecoratedGraph →dg T.toDecoratedGraph, f S.root = T.root :=
  (T.toDecoratedGraph.acceptsRootedTreeAt_iff_exists_hom S T.root).mp
    (T.toDecoratedGraph.acceptsRootedTreeAt_of_isRootedSubtree h
      (DecoratedGraph.acceptsRootedTreeAt_toDecoratedGraph_root T))
/-- If `S.IsSubtree T`, there exists a decorated graph homomorphism
`S.toDecoratedGraph →dg T.toDecoratedGraph`. -/
theorem IsSubtree.nonempty_hom {S T : RootedTree C} (h : S.IsSubtree T) :
    Nonempty (S.toDecoratedGraph →dg T.toDecoratedGraph) :=
  (T.toDecoratedGraph.mem_treeLanguage_iff_nonempty_hom).mp
    (T.toDecoratedGraph.treeLanguage_of_isSubtree h (DecoratedGraph.self_mem_treeLanguage T))
end RootedTree

end Papers.arxiv_2609_08843
