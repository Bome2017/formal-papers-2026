module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cyril Pujol, "Graph-based automata",
   arXiv:2609.08843 (v1), https://arxiv.org/abs/2609.08843. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Zorn
public import Papers.arxiv_2609_08843.TreeAutomata

/-!
# Characterisation of Graph-Based Tree Languages and Minimal Tree Automata

Formalizes Section 3.2 ("Tree languages", lines 515–652) of Cyril Pujol, *Graph-based automata*
(`arXiv:2609.08843v1`):

- **Lemma 18 (`lem:infinite_automata_tree`)**: Downward closures $[T, t]\downarrow$
  (`treeDownwardClosure`) and $[L_u]\downarrow$ (`DecoratedGraph.vertexTreeDownwardClosure`),
  vertex equivalence (`DecoratedGraph.treeVertexEquiv`), preservation of tree languages under
  quotienting by `treeVertexEquiv` (`DecoratedGraph.quotient_treeVertexEquiv_treeLanguage_eq`), and
  finiteness of the quotient when $L^{\mathrm{tree}}(G)$ is regular
  (`DecoratedGraph.finite_quotient_treeVertexEquiv`).
- **Lemma 20 (`lem:tree-language`) and Theorem 19 (`thm:tree-language-characterisation`)**:
  Rerooting steps (`RootedTree.IsRerootStep`), subtree-doubling-rerooting closure
  (`SubtreeDoubleClosure`), explicit vertex rerooting with context (`RootedTree.rerootedWithCtx`),
  the exact characterisation $L^{\mathrm{tree}}(T) = \mathrm{SubtreeDoubleClosure}(T)$
  (`treeLanguage_toDecoratedGraph_eq_subtreeDoubleClosure`), and the characterisation of
  graph-based tree languages (`IsGraphBasedTreeLanguage`, `isGraphBasedTreeLanguage_iff`).
- **Lemma 21 (`lem:max_simplices`)**: Downward-closed families of finite subsets
  (`IsDownwardClosedSimplex`), simplex cliques (`IsSimplexClique`), maximal simplices
  (`maxSimplices`), Zorn existence (`mem_iff_exists_maxSimplices`), and minimality among finite
  clique covers (`maxSimplices_subset_of_finite_cover`).
- **Theorem 22 (`thm:minimal-tree-automata`)**: Compatible finite sets of rooted trees
  (`compatibleTreeFinsets`), the canonical minimal decorated graph (`minimalTreeGraph`),
  recognition of $L$ (`minimalTreeGraph_acceptsRootedTreeAt_iff`,
  `minimalTreeGraph_treeLanguage_eq`), and vertex-count minimality and uniqueness up to
  bijection of vertex languages (`minimalTreeGraph_card_le`,
  `bijective_vertexTreeLanguage_of_card_eq`).
-/

@[expose] public section

namespace Papers.arxiv_2609_08843

/-! ### Lemma 18: Vertex Identification on Infinite Tree Automata -/

/-- The downward closure $[T, t]\downarrow = \{S \mid \forall X, X \Join T \in L \Rightarrow
X \Join S \in L\}$ of a rooted tree `T` with respect to a tree language `L` (line 522). -/
def treeDownwardClosure {C : Type*} (L : Set (RootedTree C)) (T : RootedTree C) :
    Set (RootedTree C) :=
  {S | ∀ X : RootedTree C, X.join T ∈ L → X.join S ∈ L}

@[simp] theorem mem_treeDownwardClosure {C : Type*} (L : Set (RootedTree C))
    (T S : RootedTree C) :
    S ∈ treeDownwardClosure L T ↔ ∀ X : RootedTree C, X.join T ∈ L → X.join S ∈ L := Iff.rfl

theorem self_mem_treeDownwardClosure {C : Type*} (L : Set (RootedTree C)) (T : RootedTree C) :
    T ∈ treeDownwardClosure L T := fun _ h ↦ h

namespace DecoratedGraph

variable {V C : Type*}

/-- Symmetry of root-joining in $L^{\mathrm{tree}}(G)$: $X \Join T \in L^{\mathrm{tree}}(G) \iff
T \Join X \in L^{\mathrm{tree}}(G)$. -/
theorem join_comm_mem_treeLanguage_iff (G : DecoratedGraph V C) (X T : RootedTree C) :
    X.join T ∈ G.treeLanguage ↔ T.join X ∈ G.treeLanguage := by
  rw [join_mem_treeLanguage_iff, join_mem_treeLanguage_iff, Set.inter_comm]

/-- The language $L_u$ of rooted trees accepted by `G` starting at vertex `u` (line 523). -/
def vertexTreeLanguage (G : DecoratedGraph V C) (u : V) : Set (RootedTree C) :=
  {T | G.AcceptsRootedTreeAt T u}

@[simp] theorem mem_vertexTreeLanguage (G : DecoratedGraph V C) (u : V) (T : RootedTree C) :
    T ∈ G.vertexTreeLanguage u ↔ G.AcceptsRootedTreeAt T u := Iff.rfl

/-- The downward closure $[L_u]\downarrow = \bigcup_{T \in L_u} [T, u]\downarrow$ of the vertex tree
language at `u` (line 523). -/
def vertexTreeDownwardClosure (G : DecoratedGraph V C) (u : V) : Set (RootedTree C) :=
  ⋃ T ∈ G.vertexTreeLanguage u, treeDownwardClosure G.treeLanguage T

@[simp] theorem mem_vertexTreeDownwardClosure (G : DecoratedGraph V C) (u : V)
    (S : RootedTree C) : S ∈ G.vertexTreeDownwardClosure u ↔
      ∃ T ∈ G.vertexTreeLanguage u, S ∈ treeDownwardClosure G.treeLanguage T := by
  simp [vertexTreeDownwardClosure]

theorem vertexTreeLanguage_subset_vertexTreeDownwardClosure (G : DecoratedGraph V C) (u : V) :
    G.vertexTreeLanguage u ⊆ G.vertexTreeDownwardClosure u :=
  fun T hT ↦ G.mem_vertexTreeDownwardClosure u T |>.mpr ⟨T, hT, self_mem_treeDownwardClosure _ T⟩

/-- Vertex equivalence relation on `G` identifying vertices with equal $[L_u]\downarrow$
(line 524). -/
def treeVertexEquiv (G : DecoratedGraph V C) (u v : V) : Prop :=
  G.vertexTreeDownwardClosure u = G.vertexTreeDownwardClosure v

theorem treeVertexEquiv_def (G : DecoratedGraph V C) (u v : V) :
    G.treeVertexEquiv u v ↔ G.vertexTreeDownwardClosure u = G.vertexTreeDownwardClosure v :=
  Iff.rfl

theorem vertexTreeDownwardClosure_eq_of_quot_mk_eq (G : DecoratedGraph V C) {u v : V}
    (h : Quot.mk G.treeVertexEquiv u = Quot.mk G.treeVertexEquiv v) :
    G.vertexTreeDownwardClosure u = G.vertexTreeDownwardClosure v :=
  congrArg (Quot.lift G.vertexTreeDownwardClosure (fun _ _ hrel ↦ hrel)) h

/-- Every tree in $[L_u]\downarrow$ belongs to $L^{\mathrm{tree}}(G)$ (taking $X$ to be the
1-vertex tree). -/
theorem mem_treeLanguage_of_mem_vertexTreeDownwardClosure (G : DecoratedGraph V C) {u : V}
    {S : RootedTree C} (hS : S ∈ G.vertexTreeDownwardClosure u) : S ∈ G.treeLanguage := by
  obtain ⟨T, hTu, hST⟩ := (G.mem_vertexTreeDownwardClosure u S).mp hS
  have hT : (RootedTree.single C).join T ∈ G.treeLanguage := by
    rw [RootedTree.single_join]; exact ⟨u, hTu⟩
  simpa using hST (.single C) hT

/-- Stepping along an edge $v \in \mathrm{step}(u, a)$ maps $S \in [L_v]\downarrow$ to
$\mathrm{branchTree}(a, S) \in [L_u]\downarrow$. -/
theorem branchTree_mem_vertexTreeDownwardClosure (G : DecoratedGraph V C) {u v : V}
    {a : DirArrow C} {S : RootedTree C} (hstep : v ∈ G.toNFA.step u a)
    (hS : S ∈ G.vertexTreeDownwardClosure v) :
    RootedTree.branchTree a S ∈ G.vertexTreeDownwardClosure u := by
  obtain ⟨T, hTv, hST⟩ := (G.mem_vertexTreeDownwardClosure v S).mp hS
  rw [mem_vertexTreeDownwardClosure]
  refine ⟨RootedTree.branchTree a T, ?_, fun X hX ↦ ?_⟩
  · rw [mem_vertexTreeLanguage, acceptsRootedTreeAt_branchTree]; exact ⟨v, hstep, hTv⟩
  · have hiff : ∀ Z : RootedTree C,
        X.join (RootedTree.branchTree a Z) ∈ G.treeLanguage ↔
          (RootedTree.branchTree a.inv X).join Z ∈ G.treeLanguage := fun Z ↦ by
      simp only [join_mem_treeLanguage_iff, Set.Nonempty, Set.mem_inter_iff, mem_rootImages,
        acceptsRootedTreeAt_branchTree]
      refine ⟨fun ⟨w, hXw, z, hwz, hZz⟩ ↦ ⟨z, ⟨w, (G.mem_toNFA_step_inv w z a).mpr hwz, hXw⟩, hZz⟩,
        fun ⟨z, ⟨w, hzw, hXw⟩, hZz⟩ ↦ ⟨w, hXw, z, (G.mem_toNFA_step_inv w z a).mp hzw, hZz⟩⟩
    exact (hiff S).mpr (hST (RootedTree.branchTree a.inv X) ((hiff T).mp hX))

/-- $[L_u]\downarrow$ is closed under root-joining. -/
theorem join_mem_vertexTreeDownwardClosure (G : DecoratedGraph V C) {u : V}
    {S₁ S₂ : RootedTree C} (h₁ : S₁ ∈ G.vertexTreeDownwardClosure u)
    (h₂ : S₂ ∈ G.vertexTreeDownwardClosure u) :
    S₁.join S₂ ∈ G.vertexTreeDownwardClosure u := by
  obtain ⟨T₁, hT₁, hS₁⟩ := (G.mem_vertexTreeDownwardClosure u S₁).mp h₁
  obtain ⟨T₂, hT₂, hS₂⟩ := (G.mem_vertexTreeDownwardClosure u S₂).mp h₂
  rw [mem_vertexTreeDownwardClosure]
  refine ⟨T₁.join T₂, (G.acceptsRootedTreeAt_join T₁ T₂ u).mpr ⟨hT₁, hT₂⟩, fun X hX ↦ ?_⟩
  have h1 : (X.join T₂).join T₁ ∈ G.treeLanguage := by
    rw [join_mem_treeLanguage_iff, rootImages_join] at hX ⊢
    rwa [← Set.inter_assoc, Set.inter_right_comm] at hX
  have h2 : (X.join T₂).join S₁ ∈ G.treeLanguage := hS₁ (X.join T₂) h1
  have h3 : (X.join S₁).join T₂ ∈ G.treeLanguage := by
    rw [join_mem_treeLanguage_iff, rootImages_join] at h2 ⊢; rwa [Set.inter_right_comm]
  have h4 : (X.join S₁).join S₂ ∈ G.treeLanguage := hS₂ (X.join S₁) h3
  rwa [RootedTree.join_assoc] at h4

/-- Any tree accepted by `G.quotient G.treeVertexEquiv` at `[u]` lies in $[L_u]\downarrow$. -/
theorem mem_vertexTreeDownwardClosure_of_quotient_acceptsRootedTreeAt (G : DecoratedGraph V C)
    {T : RootedTree C} {u : V}
    (h : (G.quotient G.treeVertexEquiv).AcceptsRootedTreeAt T (Quot.mk G.treeVertexEquiv u)) :
    T ∈ G.vertexTreeDownwardClosure u := by
  induction T using RootedTree.cons_ind generalizing u with
  | nil =>
    exact G.vertexTreeLanguage_subset_vertexTreeDownwardClosure u (by simp [vertexTreeLanguage])
  | cons a S rest ihS ihrest =>
    obtain ⟨⟨q, hq, hS⟩, hrest⟩ := h
    have hbranch : RootedTree.branchTree a S ∈ G.vertexTreeDownwardClosure u := by
      cases a with
      | fwd c =>
        obtain ⟨u', v', hu', rfl, hadj⟩ := hq
        rw [← G.vertexTreeDownwardClosure_eq_of_quot_mk_eq hu']
        exact G.branchTree_mem_vertexTreeDownwardClosure hadj (ihS hS)
      | bwd c =>
        obtain ⟨v', u', rfl, hu', hadj⟩ := hq
        rw [← G.vertexTreeDownwardClosure_eq_of_quot_mk_eq hu']
        exact G.branchTree_mem_vertexTreeDownwardClosure hadj (ihS hS)
    simpa using G.join_mem_vertexTreeDownwardClosure hbranch (ihrest hrest)

/-- **Lemma 18 (`lem:infinite_automata_tree`, part 1)**: Identifying vertices with the same
downward closure $[L_u]\downarrow$ preserves the recognized tree language. -/
@[simp] theorem quotient_treeVertexEquiv_treeLanguage_eq (G : DecoratedGraph V C) :
    (G.quotient G.treeVertexEquiv).treeLanguage = G.treeLanguage := by
  refine Set.Subset.antisymm ?_ (G.quotientHom G.treeVertexEquiv).treeLanguage_subset
  rintro T ⟨q, hq⟩; obtain ⟨u, rfl⟩ := Quot.exists_rep q
  exact G.mem_treeLanguage_of_mem_vertexTreeDownwardClosure
    (G.mem_vertexTreeDownwardClosure_of_quotient_acceptsRootedTreeAt hq)

/-- **Lemma 18 (`lem:infinite_automata_tree`, part 2)**: If $L^{\mathrm{tree}}(G)$ is regular,
then the quotient vertex type `Quot G.treeVertexEquiv` is finite. -/
theorem finite_quotient_treeVertexEquiv (G : DecoratedGraph V C)
    (hreg : IsRegularTreeLanguage G.treeLanguage) : Finite (Quot G.treeVertexEquiv) := by
  have : Finite (Quotient (treeNerodeSetoid G.treeLanguage)) := hreg
  let f : Quot G.treeVertexEquiv → Set (Quotient (treeNerodeSetoid G.treeLanguage)) :=
    Quot.lift (fun u ↦ Quotient.mk (treeNerodeSetoid G.treeLanguage) ''
      G.vertexTreeDownwardClosure u) (fun _ _ h ↦ by rw [h])
  refine Finite.of_injective f fun q₁ q₂ hfq ↦ ?_
  obtain ⟨u, rfl⟩ := Quot.exists_rep q₁; obtain ⟨v, rfl⟩ := Quot.exists_rep q₂
  apply Quot.sound
  have hsat : ∀ (w : V) {S₁ S₂ : RootedTree C},
      treeQuotient G.treeLanguage S₁ = treeQuotient G.treeLanguage S₂ →
      S₁ ∈ G.vertexTreeDownwardClosure w → S₂ ∈ G.vertexTreeDownwardClosure w := by
    intro w S₁ S₂ hq hS₁_mem
    obtain ⟨T, hTw, hS₁⟩ := (G.mem_vertexTreeDownwardClosure w S₁).mp hS₁_mem
    refine (G.mem_vertexTreeDownwardClosure w S₂).mpr ⟨T, hTw, fun X hXT ↦ ?_⟩
    rw [G.join_comm_mem_treeLanguage_iff]; change X ∈ treeQuotient G.treeLanguage S₂
    rw [← hq]; change S₁.join X ∈ G.treeLanguage
    rw [← G.join_comm_mem_treeLanguage_iff]; exact hS₁ X hXT
  ext S; refine ⟨fun hSu ↦ ?_, fun hSv ↦ ?_⟩
  · have hmem : Quotient.mk (treeNerodeSetoid G.treeLanguage) S ∈
        f (Quot.mk G.treeVertexEquiv u) := ⟨S, hSu, rfl⟩
    rw [hfq] at hmem; obtain ⟨S', hS'v, hEq⟩ := hmem; exact hsat v (Quotient.exact hEq) hS'v
  · have hmem : Quotient.mk (treeNerodeSetoid G.treeLanguage) S ∈
        f (Quot.mk G.treeVertexEquiv v) := ⟨S, hSv, rfl⟩
    rw [← hfq] at hmem; obtain ⟨S', hS'u, hEq⟩ := hmem; exact hsat u (Quotient.exact hEq) hS'u

end DecoratedGraph

/-! ### Lemma 20 and Theorem 19: Characterisation of Graph-Based Tree Languages -/

namespace RootedTree

variable {C : Type*}

@[simp] theorem branchTree_isRootedSubtree_branchTree_iff (a : DirArrow C) {S T : RootedTree C} :
    (branchTree a S).IsRootedSubtree (branchTree a T) ↔ S.IsRootedSubtree T := by
  refine ⟨fun h ↦ ?_, .branchTree a⟩
  rcases h with ⟨l₁, l₂, q, hEq, _, hS, _⟩
  cases l₁ with
  | nil => cases hEq; exact hS
  | cons x l₁' =>
    cases l₁' <;> simp at hEq

private theorem isRootedSubtree_join_left_comm (A B C : RootedTree C) :
    (A.join (B.join C)).IsRootedSubtree (B.join (A.join C)) := by
  cases A with | node a => cases B with | node b => cases C with | node c =>
  exact .of_perm (by
    simpa [List.append_assoc] using (List.perm_append_comm (l₁ := a) (l₂ := b)).append_right c)

/-- A single-edge rerooting step between two rooted trees representing the same unrooted decorated
tree with adjacent root vertices:
`T₁ = (branchTree a S).join R` and `T₂ = S.join (branchTree a.inv R)`. -/
def IsRerootStep (T₁ T₂ : RootedTree C) : Prop :=
  ∃ (a : DirArrow C) (S R : RootedTree C),
    T₁ = (RootedTree.branchTree a S).join R ∧ T₂ = S.join (RootedTree.branchTree a.inv R)

/-- Rerooting a tree across an edge preserves membership in $L^{\mathrm{tree}}(G)$ for every
decorated graph `G`. -/
theorem IsRerootStep.mem_treeLanguage_iff {V : Type*} (G : DecoratedGraph V C)
    {T₁ T₂ : RootedTree C} (h : T₁.IsRerootStep T₂) :
    T₁ ∈ G.treeLanguage ↔ T₂ ∈ G.treeLanguage := by
  rcases h with ⟨a, S, R, rfl, rfl⟩
  simp only [DecoratedGraph.join_mem_treeLanguage_iff, Set.Nonempty, Set.mem_inter_iff,
    DecoratedGraph.mem_rootImages, DecoratedGraph.acceptsRootedTreeAt_branchTree]
  refine ⟨fun ⟨u, ⟨v, huv, hSv⟩, hRu⟩ ↦ ⟨v, hSv, u, (G.mem_toNFA_step_inv u v a).mpr huv, hRu⟩,
    fun ⟨v, hSv, u, hvu, hRu⟩ ↦ ⟨u, ⟨v, (G.mem_toNFA_step_inv u v a).mp hvu, hSv⟩, hRu⟩⟩

/-- Rerooting `T` at an arbitrary vertex `v : T.Vertex` while attaching a context tree `ctx` at
the original root `T.root`. -/
def rerootedWithCtx : (T : RootedTree C) → (ctx : RootedTree C) → T.Vertex → RootedTree C
  | .node [] => fun ctx _ ↦ ctx
  | .node ((a₀, S₀) :: rest) => fun ctx v ↦
      match v with
      | .inl v₁ => rerootedWithCtx S₀ (branchTree a₀.inv ((RootedTree.node rest).join ctx)) v₁
      | .inr v₂ => rerootedWithCtx (.node rest) ((branchTree a₀ S₀).join ctx) v₂

@[simp] theorem rerootedWithCtx_nil (ctx : RootedTree C) (v : (RootedTree.node []).Vertex) :
    (RootedTree.node []).rerootedWithCtx ctx v = ctx := by rw [rerootedWithCtx]

@[simp] theorem rerootedWithCtx_cons_inl (a₀ : DirArrow C) (S₀ : RootedTree C)
    (rest : List (DirArrow C × RootedTree C)) (ctx : RootedTree C) (v₁ : S₀.Vertex) :
    (RootedTree.node ((a₀, S₀) :: rest)).rerootedWithCtx ctx (.inl v₁) =
      S₀.rerootedWithCtx (branchTree a₀.inv ((RootedTree.node rest).join ctx)) v₁ := by
  rw [rerootedWithCtx]

@[simp] theorem rerootedWithCtx_cons_inr (a₀ : DirArrow C) (S₀ : RootedTree C)
    (rest : List (DirArrow C × RootedTree C)) (ctx : RootedTree C)
    (v₂ : (RootedTree.node rest).Vertex) :
    (RootedTree.node ((a₀, S₀) :: rest)).rerootedWithCtx ctx (.inr v₂) =
      (RootedTree.node rest).rerootedWithCtx ((branchTree a₀ S₀).join ctx) v₂ := by
  rw [rerootedWithCtx]

@[simp] theorem root_cons (a₀ : DirArrow C) (S₀ : RootedTree C)
    (rest : List (DirArrow C × RootedTree C)) :
    (RootedTree.node ((a₀, S₀) :: rest)).root = .inr (RootedTree.node rest).root := rfl

/-- At `T.root`, `T.rerootedWithCtx ctx T.root` and `T.join ctx` are mutual rooted subtrees. -/
theorem rerootedWithCtx_root_isRootedSubtree (T ctx : RootedTree C) :
    (T.rerootedWithCtx ctx T.root).IsRootedSubtree (T.join ctx) ∧
      (T.join ctx).IsRootedSubtree (T.rerootedWithCtx ctx T.root) := by
  induction T using cons_ind generalizing ctx with
  | nil => simp [IsRootedSubtree.refl]
  | cons a₀ S₀ rest _ ihrest =>
    rw [root_cons, rerootedWithCtx_cons_inr]
    obtain ⟨h₁, h₂⟩ := ihrest ((branchTree a₀ S₀).join ctx)
    have hsub₁ : ((RootedTree.node rest).join ((branchTree a₀ S₀).join ctx)).IsRootedSubtree
        ((RootedTree.node ((a₀, S₀) :: rest)).join ctx) := by
      rw [← branchTree_join_node, join_assoc]
      exact isRootedSubtree_join_left_comm _ _ _
    have hsub₂ : ((RootedTree.node ((a₀, S₀) :: rest)).join ctx).IsRootedSubtree
        ((RootedTree.node rest).join ((branchTree a₀ S₀).join ctx)) := by
      rw [← branchTree_join_node, join_assoc]
      exact isRootedSubtree_join_left_comm _ _ _
    exact ⟨h₁.trans hsub₁, hsub₂.trans h₂⟩

/-- Every edge `w ∈ T.toDecoratedGraph.toNFA.step v a` decomposes `T.rerootedWithCtx ctx v` and
`T.rerootedWithCtx ctx w` into mutual rooted subtrees of a reroot pair
`((branchTree a A).join B, A.join (branchTree a.inv B))`. -/
theorem rerootedWithCtx_step (T ctx : RootedTree C) {v w : T.Vertex} {a : DirArrow C}
    (hstep : w ∈ T.toDecoratedGraph.toNFA.step v a) :
    ∃ A B : RootedTree C,
      (T.rerootedWithCtx ctx v).IsRootedSubtree ((branchTree a A).join B) ∧
      ((branchTree a A).join B).IsRootedSubtree (T.rerootedWithCtx ctx v) ∧
      (T.rerootedWithCtx ctx w).IsRootedSubtree (A.join (branchTree a.inv B)) ∧
      (A.join (branchTree a.inv B)).IsRootedSubtree (T.rerootedWithCtx ctx w) := by
  induction T using cons_ind generalizing ctx with
  | nil => cases a <;> exact False.elim hstep
  | cons a₀ S₀ rest ihS₀ ihrest =>
    have hcases : (∃ v₁ w₁ : S₀.Vertex, v = .inl v₁ ∧ w = .inl w₁ ∧
        w₁ ∈ S₀.toDecoratedGraph.toNFA.step v₁ a) ∨
      (∃ v₂ w₂ : (RootedTree.node rest).Vertex, v = .inr v₂ ∧ w = .inr w₂ ∧
        w₂ ∈ (RootedTree.node rest).toDecoratedGraph.toNFA.step v₂ a) ∨
      (a = a₀ ∧ v = .inr (RootedTree.node rest).root ∧ w = .inl S₀.root) ∨
      (a = a₀.inv ∧ v = .inl S₀.root ∧ w = .inr (RootedTree.node rest).root) := by
      cases a with
      | fwd c =>
        rcases hstep with hsum | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · cases v with
          | inl v₁ => cases w with
            | inl w₁ => exact Or.inl ⟨v₁, w₁, rfl, rfl, hsum⟩
            | inr w₂ => exact False.elim hsum
          | inr v₂ => cases w with
            | inl w₁ => exact False.elim hsum
            | inr w₂ => exact Or.inr (Or.inl ⟨v₂, w₂, rfl, rfl, hsum⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
      | bwd c =>
        rcases hstep with hsum | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · cases v with
          | inl v₁ => cases w with
            | inl w₁ => exact Or.inl ⟨v₁, w₁, rfl, rfl, hsum⟩
            | inr w₂ => exact False.elim hsum
          | inr v₂ => cases w with
            | inl w₁ => exact False.elim hsum
            | inr w₂ => exact Or.inr (Or.inl ⟨v₂, w₂, rfl, rfl, hsum⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    rcases hcases with ⟨v₁, w₁, rfl, rfl, h₁⟩ | ⟨v₂, w₂, rfl, rfl, h₂⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simpa using ihS₀ (branchTree a₀.inv ((RootedTree.node rest).join ctx)) h₁
    · simpa using ihrest ((branchTree a₀ S₀).join ctx) h₂
    · rw [rerootedWithCtx_cons_inr, rerootedWithCtx_cons_inl]
      obtain ⟨h₁, h₂⟩ := rerootedWithCtx_root_isRootedSubtree (.node rest)
        ((branchTree a S₀).join ctx)
      obtain ⟨h₃, h₄⟩ := rerootedWithCtx_root_isRootedSubtree S₀
        (branchTree a.inv ((RootedTree.node rest).join ctx))
      exact ⟨S₀, (RootedTree.node rest).join ctx,
        h₁.trans (isRootedSubtree_join_left_comm _ _ _),
        (isRootedSubtree_join_left_comm _ _ _).trans h₂, h₃, h₄⟩
    · rw [rerootedWithCtx_cons_inl, rerootedWithCtx_cons_inr, DirArrow.inv_inv]
      obtain ⟨h₁, h₂⟩ := rerootedWithCtx_root_isRootedSubtree S₀
        (branchTree a₀.inv ((RootedTree.node rest).join ctx))
      obtain ⟨h₃, h₄⟩ := rerootedWithCtx_root_isRootedSubtree (.node rest)
        ((branchTree a₀ S₀).join ctx)
      refine ⟨(RootedTree.node rest).join ctx, S₀,
        h₁.trans (isRootedSubtree_join_comm _ _),
        (isRootedSubtree_join_comm _ _).trans h₂,
        h₃.trans ?_, IsRootedSubtree.trans ?_ h₄⟩
      · cases ctx with | node c =>
        exact .of_perm (by
          simpa [branchTree, List.append_assoc] using
            ((List.perm_append_comm (l₁ := [(a₀, S₀)]) (l₂ := c)).append_left rest))
      · cases ctx with | node c =>
        exact .of_perm (by
          simpa [branchTree, List.append_assoc] using
            ((List.perm_append_comm (l₁ := c) (l₂ := [(a₀, S₀)])).append_left rest))

end RootedTree

/-- Inductive predicate generating `SubtreeDoubleClosure T` via subtrees (`IsSubtree`),
root-doubling (`RootedTree.double`), and single-edge rerooting (`RootedTree.IsRerootStep`). -/
inductive SubtreeDoubleClosurePred {C : Type*} (T : RootedTree C) : RootedTree C → Prop
  | base : SubtreeDoubleClosurePred T T
  | subtree {R S : RootedTree C} :
      SubtreeDoubleClosurePred T R → S.IsSubtree R → SubtreeDoubleClosurePred T S
  | double {R : RootedTree C} :
      SubtreeDoubleClosurePred T R → SubtreeDoubleClosurePred T R.double
  | reroot {R₁ R₂ : RootedTree C} :
      SubtreeDoubleClosurePred T R₁ → R₁.IsRerootStep R₂ → SubtreeDoubleClosurePred T R₂

/-- Inductive closure of a rooted tree `T` under subtrees (`IsSubtree`), root-doubling
(`RootedTree.double`), and single-edge rerooting (`RootedTree.IsRerootStep`) (Lemma 20,
line 576). -/
def SubtreeDoubleClosure {C : Type*} (T : RootedTree C) : Set (RootedTree C) :=
  {S | SubtreeDoubleClosurePred T S}

namespace SubtreeDoubleClosure
variable {C : Type*} {T : RootedTree C}
theorem base : T ∈ SubtreeDoubleClosure T := SubtreeDoubleClosurePred.base
theorem subtree {R S : RootedTree C} (hR : R ∈ SubtreeDoubleClosure T) (hsub : S.IsSubtree R) :
    S ∈ SubtreeDoubleClosure T := SubtreeDoubleClosurePred.subtree hR hsub
theorem double {R : RootedTree C} (hR : R ∈ SubtreeDoubleClosure T) :
    R.double ∈ SubtreeDoubleClosure T := SubtreeDoubleClosurePred.double hR
theorem reroot {R₁ R₂ : RootedTree C} (hR₁ : R₁ ∈ SubtreeDoubleClosure T)
    (hstep : R₁.IsRerootStep R₂) : R₂ ∈ SubtreeDoubleClosure T :=
  SubtreeDoubleClosurePred.reroot hR₁ hstep
theorem of_isRootedSubtree {R S : RootedTree C} (hR : R ∈ SubtreeDoubleClosure T)
    (hsub : S.IsRootedSubtree R) : S ∈ SubtreeDoubleClosure T :=
  subtree hR (.of_isRootedSubtree hsub)
end SubtreeDoubleClosure

/-- Every vertex rerooting `T.rerootedWithCtx ctx v` belongs to `SubtreeDoubleClosure T₀` whenever
`T.join ctx ∈ SubtreeDoubleClosure T₀`. -/
theorem rerootedWithCtx_mem_subtreeDoubleClosure {C : Type*} (T ctx T₀ : RootedTree C)
    (h : T.join ctx ∈ SubtreeDoubleClosure T₀) (v : T.Vertex) :
    T.rerootedWithCtx ctx v ∈ SubtreeDoubleClosure T₀ := by
  induction T using RootedTree.cons_ind generalizing ctx with
  | nil => simpa using h
  | cons a₀ S₀ rest ihS₀ ihrest =>
    cases v with
    | inl v₁ =>
      rw [RootedTree.rerootedWithCtx_cons_inl]
      refine ihS₀ _ (SubtreeDoubleClosure.reroot h
        ⟨a₀, S₀, (RootedTree.node rest).join ctx, ?_, rfl⟩) v₁
      rw [← RootedTree.branchTree_join_node, RootedTree.join_assoc]
    | inr v₂ =>
      rw [RootedTree.rerootedWithCtx_cons_inr a₀ S₀ rest ctx v₂]
      refine ihrest _ (SubtreeDoubleClosure.of_isRootedSubtree h ?_) v₂
      rw [← RootedTree.branchTree_join_node, RootedTree.join_assoc]
      exact RootedTree.isRootedSubtree_join_left_comm _ _ _

/-- If `T.toDecoratedGraph` accepts `S` at vertex `v`, then adjoining `S` to any context `Y` at `v`
stays inside `SubtreeDoubleClosure T`, genuinely using root-doubling (`SubtreeDoubleClosure.double`)
at each branching step. -/
private theorem acceptsRootedTreeAt_join_rerootedWithCtx_mem {C : Type*} (T S : RootedTree C) :
    ∀ (v : T.Vertex) (Y : RootedTree C), T.toDecoratedGraph.AcceptsRootedTreeAt S v →
      Y.join (T.rerootedWithCtx (.single C) v) ∈ SubtreeDoubleClosure T →
      (S.join Y).join (T.rerootedWithCtx (.single C) v) ∈ SubtreeDoubleClosure T := by
  induction S using RootedTree.cons_ind with
  | nil => intro v Y _ hY; simpa using hY
  | cons a S₁ rest ihS₁ ihrest =>
    intro v Y ⟨⟨w, hstep, hS₁⟩, hrest⟩ hY
    obtain ⟨A, B, hWv₁, hWv₂, hWw₁, hWw₂⟩ := T.rerootedWithCtx_step (.single C) hstep
    let Wv := T.rerootedWithCtx (.single C) v
    let Ww := T.rerootedWithCtx (.single C) w
    -- Step 1: Double `Y.join Wv` at `v` to separate `((branchTree a A).join B)` from `Y.join Wv`.
    have hY2 : (Y.join Wv).join (Y.join Wv) ∈ SubtreeDoubleClosure T :=
      SubtreeDoubleClosure.double hY
    have hpre : (RootedTree.branchTree a A).join (B.join (Y.join Wv)) ∈ SubtreeDoubleClosure T := by
      refine SubtreeDoubleClosure.of_isRootedSubtree hY2 ?_
      rw [← RootedTree.join_assoc]
      exact (hWv₂.trans (RootedTree.isRootedSubtree_join_right Y Wv)).join (.refl _)
    -- Step 2: Reroot across `a` from `v` to `w`, then double at `w` to separate `Y'` and `Ww`.
    have hreroot₁ : A.join (RootedTree.branchTree a.inv (B.join (Y.join Wv))) ∈
        SubtreeDoubleClosure T :=
      SubtreeDoubleClosure.reroot hpre ⟨a, A, B.join (Y.join Wv), rfl, rfl⟩
    have hreroot₁_2 :
        (A.join (RootedTree.branchTree a.inv (B.join (Y.join Wv)))).join
          (A.join (RootedTree.branchTree a.inv (B.join (Y.join Wv)))) ∈
          SubtreeDoubleClosure T :=
      SubtreeDoubleClosure.double hreroot₁
    let Y' := RootedTree.branchTree a.inv (Y.join Wv)
    have hY' : Y'.join Ww ∈ SubtreeDoubleClosure T := by
      refine SubtreeDoubleClosure.of_isRootedSubtree hreroot₁_2 ?_
      refine RootedTree.IsRootedSubtree.join ?_ ?_
      · exact (RootedTree.IsRootedSubtree.branchTree a.inv
          (RootedTree.isRootedSubtree_join_right B (Y.join Wv))).trans
          (RootedTree.isRootedSubtree_join_right A _)
      · exact hWw₁.trans ((RootedTree.IsRootedSubtree.refl A).join
          (RootedTree.IsRootedSubtree.branchTree a.inv
            (RootedTree.isRootedSubtree_join_left B (Y.join Wv))))
    -- Step 3: Induct on `S₁` at `w`, drop `Ww`, and reroot back across `a.inv` to `v`.
    have hS₁' : (S₁.join Y').join Ww ∈ SubtreeDoubleClosure T := ihS₁ w Y' hS₁ hY'
    have hmid : (RootedTree.branchTree a.inv (Y.join Wv)).join S₁ ∈ SubtreeDoubleClosure T :=
      SubtreeDoubleClosure.of_isRootedSubtree hS₁'
        ((RootedTree.isRootedSubtree_join_comm Y' S₁).trans
          (RootedTree.isRootedSubtree_join_left _ _))
    have hreroot₂ : (Y.join Wv).join (RootedTree.branchTree a S₁) ∈ SubtreeDoubleClosure T :=
      SubtreeDoubleClosure.reroot hmid
        ⟨a.inv, Y.join Wv, S₁, rfl, by rw [DirArrow.inv_inv]⟩
    have hbranchY : ((RootedTree.branchTree a S₁).join Y).join Wv ∈ SubtreeDoubleClosure T := by
      refine SubtreeDoubleClosure.of_isRootedSubtree hreroot₂ ?_
      rw [RootedTree.join_assoc]
      exact RootedTree.isRootedSubtree_join_comm _ _
    -- Step 4: Induct on `rest` at `v` and reassociate branches.
    refine SubtreeDoubleClosure.of_isRootedSubtree
      (ihrest v ((RootedTree.branchTree a S₁).join Y) hrest hbranchY) ?_
    rw [← RootedTree.branchTree_join_node, RootedTree.join_assoc (RootedTree.branchTree a S₁)]
    exact (RootedTree.isRootedSubtree_join_left_comm _ _ _).join (.refl _)

/-- **Lemma 20 (`lem:tree-language`)**: For any rooted tree `T`, the tree language
$L^{\mathrm{tree}}(T)$ recognized by `T.toDecoratedGraph` is exactly `SubtreeDoubleClosure T`. -/
theorem treeLanguage_toDecoratedGraph_eq_subtreeDoubleClosure {C : Type*} (T : RootedTree C) :
    T.toDecoratedGraph.treeLanguage = SubtreeDoubleClosure T := by
  ext S; refine ⟨fun ⟨v, hv⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hbase : (RootedTree.single C).join (T.rerootedWithCtx (.single C) v) ∈
        SubtreeDoubleClosure T := by
      rw [RootedTree.single_join]
      exact rerootedWithCtx_mem_subtreeDoubleClosure T (.single C) T
        (by simpa using SubtreeDoubleClosure.base) v
    exact SubtreeDoubleClosure.of_isRootedSubtree
      (acceptsRootedTreeAt_join_rerootedWithCtx_mem T S v (.single C) hv hbase)
      ((RootedTree.isRootedSubtree_join_left S (.single C)).trans
        (RootedTree.isRootedSubtree_join_left _ _))
  · induction h with
    | base => exact DecoratedGraph.self_mem_treeLanguage T
    | subtree _ hsub ih => exact T.toDecoratedGraph.treeLanguage_of_isSubtree hsub ih
    | double _ ih => exact T.toDecoratedGraph.double_mem_treeLanguage_iff.mpr ih
    | reroot _ hstep ih => exact (hstep.mem_treeLanguage_iff T.toDecoratedGraph).mp ih

/-- A tree language `L` is *graph-based* if $L = L^{\mathrm{tree}}(G)$ for some finite decorated
graph `G` (Theorem 19, line 565). -/
def IsGraphBasedTreeLanguage {C : Type*} (L : Set (RootedTree C)) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : DecoratedGraph V C), G.treeLanguage = L

/-- **Theorem 19 (`thm:tree-language-characterisation`)**: A tree language `L` is a graph-based
tree language if and only if `L` is regular and closed under subtrees, root-doubling, and
rerooting. -/
theorem isGraphBasedTreeLanguage_iff {C : Type*} (L : Set (RootedTree C)) :
    IsGraphBasedTreeLanguage L ↔
      IsRegularTreeLanguage L ∧
      (∀ T ∈ L, ∀ S, S.IsSubtree T → S ∈ L) ∧
      (∀ T ∈ L, T.double ∈ L) ∧
      (∀ T₁ ∈ L, ∀ T₂, T₁.IsRerootStep T₂ → T₂ ∈ L) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨V, hfin, G, rfl⟩
    exact ⟨G.isRegularTreeLanguage_treeLanguage,
      fun T hT S hsub ↦ G.treeLanguage_of_isSubtree hsub hT,
      fun T hT ↦ G.double_mem_treeLanguage_iff.mpr hT,
      fun T₁ hT₁ T₂ hstep ↦ (hstep.mem_treeLanguage_iff G).mp hT₁⟩
  · rintro ⟨hreg, hsub, hdouble, hreroot⟩
    let G_inf : DecoratedGraph (Σ T : L, T.1.Vertex) C :=
      { adj := fun x y c ↦ ∃ h : x.1 = y.1, y.1.1.toDecoratedGraph.adj (h ▸ x.2) y.2 c }
    have hacc_iff : ∀ (S : RootedTree C) (T : L) (v : T.1.Vertex),
        G_inf.AcceptsRootedTreeAt S ⟨T, v⟩ ↔ T.1.toDecoratedGraph.AcceptsRootedTreeAt S v := by
      intro S; induction S using RootedTree.cons_ind with
      | nil => intros; simp
      | cons a S₁ rest ihS₁ ihrest =>
        intro T v
        rw [DecoratedGraph.acceptsRootedTreeAt_cons, DecoratedGraph.acceptsRootedTreeAt_cons]
        refine and_congr ?_ (ihrest T v)
        refine ⟨fun ⟨⟨T', w⟩, hstep, hS₁⟩ ↦ ?_, fun ⟨w, hstep, hS₁⟩ ↦ ?_⟩
        · cases a <;> { obtain ⟨hEq, hadj⟩ := hstep; cases hEq; exact ⟨w, hadj, (ihS₁ T w).mp hS₁⟩ }
        · refine ⟨⟨T, w⟩, ?_, (ihS₁ T w).mpr hS₁⟩; cases a <;> exact ⟨rfl, hstep⟩
    have hclosed : ∀ {T S : RootedTree C}, T ∈ L → S ∈ SubtreeDoubleClosure T → S ∈ L := by
      intro T S hTL hmem; induction hmem with
      | base => exact hTL
      | subtree _ hs ih => exact hsub _ ih _ hs
      | double _ ih => exact hdouble _ ih
      | reroot _ hr ih => exact hreroot _ ih _ hr
    have hlang_inf : G_inf.treeLanguage = L := by
      ext S
      simp only [DecoratedGraph.mem_treeLanguage_iff, Set.Nonempty, DecoratedGraph.mem_rootImages,
        Sigma.exists, Subtype.exists, hacc_iff]
      refine ⟨fun ⟨T, hTL, v, hv⟩ ↦ hclosed hTL ?_, fun hSL ↦ ⟨S, hSL, S.root,
        DecoratedGraph.acceptsRootedTreeAt_toDecoratedGraph_root S⟩⟩
      rw [← treeLanguage_toDecoratedGraph_eq_subtreeDoubleClosure]; exact ⟨v, hv⟩
    have : Finite (Quot G_inf.treeVertexEquiv) :=
      G_inf.finite_quotient_treeVertexEquiv (hlang_inf.symm ▸ hreg)
    cases nonempty_fintype (Quot G_inf.treeVertexEquiv)
    let e := Fintype.equivFin (Quot G_inf.treeVertexEquiv)
    let G_fin : DecoratedGraph (Fin (Fintype.card (Quot G_inf.treeVertexEquiv))) C :=
      { adj := fun i j c ↦ (G_inf.quotient G_inf.treeVertexEquiv).adj (e.symm i) (e.symm j) c }
    have hiso : (G_inf.quotient G_inf.treeVertexEquiv) ≃dg G_fin :=
      { toEquiv := e, map_adj_iff' := by simp [G_fin] }
    have hlang_fin : G_fin.treeLanguage = (G_inf.quotient G_inf.treeVertexEquiv).treeLanguage :=
      Set.Subset.antisymm hiso.symm.toHom.treeLanguage_subset hiso.toHom.treeLanguage_subset
    exact ⟨Fin (Fintype.card (Quot G_inf.treeVertexEquiv)), inferInstance, G_fin,
      hlang_fin.trans (G_inf.quotient_treeVertexEquiv_treeLanguage_eq.trans hlang_inf)⟩

/-! ### Lemma 21: Maximal Simplices of Downward-Closed Families -/

/-- A family `C` of finite subsets of `α` is downward-closed (a simplicial complex) if
$A \in C \wedge B \subseteq A \Rightarrow B \in C$ (Lemma 21, line 602). -/
def IsDownwardClosedSimplex {α : Type*} (C : Set (Finset α)) : Prop :=
  ∀ A ∈ C, ∀ B ⊆ A, B ∈ C

/-- A subset $K \subseteq \alpha$ is a simplex clique of `C` if every finite subset of `K` belongs
to `C` (Lemma 21, line 602). -/
def IsSimplexClique {α : Type*} (C : Set (Finset α)) (K : Set α) : Prop :=
  ∀ A : Finset α, (A : Set α) ⊆ K → A ∈ C

/-- The family $\mathcal{M}$ of maximal simplex cliques of `C` (Lemma 21, line 602). -/
def maxSimplices {α : Type*} (C : Set (Finset α)) : Set (Set α) :=
  {K | Maximal (IsSimplexClique C) K}

private theorem finset_subset_mem_of_subset_sUnion_chain {α : Type*} {c : Set (Set α)}
    (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty) (B : Finset α) (hB : (B : Set α) ⊆ ⋃₀ c) :
    ∃ M ∈ c, (B : Set α) ⊆ M := by
  classical
  induction B using Finset.induction_on with
  | empty => obtain ⟨M, hM⟩ := hne; exact ⟨M, hM, by simp⟩
  | insert x B' _ ih =>
    rw [Finset.coe_insert, Set.insert_subset_iff] at hB
    obtain ⟨M₁, hM₁, hxM₁⟩ := hB.1; obtain ⟨M₂, hM₂, hB'M₂⟩ := ih hB.2
    rcases hc.total hM₁ hM₂ with h₁₂ | h₂₁
    · exact ⟨M₂, hM₂, by rw [Finset.coe_insert, Set.insert_subset_iff]; exact ⟨h₁₂ hxM₁, hB'M₂⟩⟩
    · exact ⟨M₁, hM₁,
        by rw [Finset.coe_insert, Set.insert_subset_iff]; exact ⟨hxM₁, hB'M₂.trans h₂₁⟩⟩

/-- **Lemma 21 (`lem:max_simplices`, part 1)**: Every downward-closed family `C` of finite subsets
is the union of the finite subsets of its maximal simplices `maxSimplices C`. -/
theorem mem_iff_exists_maxSimplices {α : Type*} {C : Set (Finset α)}
    (hC : IsDownwardClosedSimplex C) (A : Finset α) :
    A ∈ C ↔ ∃ K ∈ maxSimplices C, (A : Set α) ⊆ K := by
  refine ⟨fun hA ↦ ?_, fun ⟨K, hK, hAK⟩ ↦ hK.prop A hAK⟩
  obtain ⟨K, hAK, hKmax⟩ := zorn_subset_nonempty {K : Set α | IsSimplexClique C K}
    (fun c hcSub hcChain hcNe ↦ ⟨⋃₀ c, fun B hB ↦ by
      obtain ⟨M, hMc, hBM⟩ := finset_subset_mem_of_subset_sUnion_chain hcChain hcNe B hB
      exact hcSub hMc B hBM, fun M hM ↦ Set.subset_sUnion_of_mem hM⟩) (A : Set α)
    (fun B hBA ↦ hC A hA B (Finset.coe_subset.mp hBA))
  exact ⟨K, hKmax, hAK⟩

/-- **Lemma 21 (`lem:max_simplices`, part 2)**: Any finite family `M'` of simplex cliques covering a
downward-closed family `C` contains `maxSimplices C`, so `maxSimplices C` has the unique minimum
cardinality among finite covers. -/
theorem maxSimplices_subset_of_finite_cover {α : Type*} {C : Set (Finset α)}
    (_hC : IsDownwardClosedSimplex C) {M' : Set (Set α)} (hfin : M'.Finite)
    (hclique : ∀ M ∈ M', IsSimplexClique C M)
    (hcover : ∀ A ∈ C, ∃ M ∈ M', (A : Set α) ⊆ M) :
    maxSimplices C ⊆ M' ∧ (maxSimplices C).ncard ≤ M'.ncard := by
  classical
  have hsub : maxSimplices C ⊆ M' := by
    intro K hK; by_contra hKnot
    have hnot_sub : ∀ M ∈ M', ¬(K ⊆ M) := fun M hM hKM ↦
      hKnot ((Set.Subset.antisymm hKM (hK.le_of_ge (hclique M hM) hKM)) ▸ hM)
    choose f hfK hfnot using fun M : hfin.toFinset ↦
      Set.not_subset.mp (hnot_sub M.1 (hfin.mem_toFinset.mp M.2))
    let A : Finset α := hfin.toFinset.attach.image f
    have hAK : (A : Set α) ⊆ K := by
      rintro x hx; rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨M, _, rfl⟩
      exact hfK M
    obtain ⟨M, hM, hAM⟩ := hcover A (hK.prop A hAK)
    have hM_fin : M ∈ hfin.toFinset := hfin.mem_toFinset.mpr hM
    exact hfnot ⟨M, hM_fin⟩
      (hAM (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨M, hM_fin⟩, Finset.mem_attach _ _, rfl⟩)))
  exact ⟨hsub, Set.ncard_le_ncard hsub hfin⟩

/-! ### Theorem 22: Unique Minimal Graph-Based Tree Automaton -/

/-- The family of compatible finite sets of rooted trees for a tree language `L` (line 619). -/
def compatibleTreeFinsets {C : Type*} (L : Set (RootedTree C)) : Set (Finset (RootedTree C)) :=
  {A | ∃ T ∈ L, ∀ S ∈ A, S.IsRootedSubtree T}

theorem isDownwardClosedSimplex_compatibleTreeFinsets {C : Type*} (L : Set (RootedTree C)) :
    IsDownwardClosedSimplex (compatibleTreeFinsets L) :=
  fun _ ⟨T, hTL, hAT⟩ _ hBA ↦ ⟨T, hTL, fun S hS ↦ hAT S (hBA hS)⟩

/-- The canonical minimal decorated graph $\Gamma(L)$ whose vertices are the maximal compatible
tree sets `maxSimplices (compatibleTreeFinsets L)` (lines 621–622). -/
def minimalTreeGraph {C : Type*} (L : Set (RootedTree C)) :
    DecoratedGraph (maxSimplices (compatibleTreeFinsets L)) C where
  adj K K' c :=
    (∀ T' ∈ K'.1, RootedTree.branchTree (.fwd c) T' ∈ K.1) ∧
    (∀ T ∈ K.1, RootedTree.branchTree (.bwd c) T ∈ K'.1)

theorem minimalTreeGraph_toNFA_step_iff {C : Type*} (L : Set (RootedTree C))
    (K K' : maxSimplices (compatibleTreeFinsets L)) (a : DirArrow C) :
    K' ∈ (minimalTreeGraph L).toNFA.step K a ↔
      (∀ T' ∈ K'.1, RootedTree.branchTree a T' ∈ K.1) ∧
      (∀ T ∈ K.1, RootedTree.branchTree a.inv T ∈ K'.1) := by
  cases a with | fwd c => rfl | bwd c => exact and_comm

private def joinList {C : Type*} : List (RootedTree C) → RootedTree C
  | [] => .single C
  | T :: rest => T.join (joinList rest)

private theorem isRootedSubtree_joinList {C : Type*} {S : RootedTree C}
    {l : List (RootedTree C)} (h : S ∈ l) : S.IsRootedSubtree (joinList l) := by
  induction l with
  | nil => contradiction
  | cons T rest ih =>
    rcases List.mem_cons.mp h with rfl | hrest
    · exact RootedTree.isRootedSubtree_join_left S (joinList rest)
    · exact (ih hrest).trans (RootedTree.isRootedSubtree_join_right T (joinList rest))

private theorem acceptsRootedTreeAt_joinList {V C : Type*} (G : DecoratedGraph V C) (u : V)
    {l : List (RootedTree C)} (h : ∀ S ∈ l, G.AcceptsRootedTreeAt S u) :
    G.AcceptsRootedTreeAt (joinList l) u := by
  induction l with
  | nil => exact G.acceptsRootedTreeAt_single u
  | cons T rest ih =>
    rw [joinList, G.acceptsRootedTreeAt_join]
    exact ⟨h T List.mem_cons_self, ih fun S hS ↦ h S (List.mem_cons_of_mem T hS)⟩

/-- For any decorated graph `G` with `G.treeLanguage = L` and vertex `u : V`, the vertex tree
language `G.vertexTreeLanguage u` is a simplex clique of `compatibleTreeFinsets L`. -/
theorem DecoratedGraph.isSimplexClique_vertexTreeLanguage {V C : Type*}
    (G : DecoratedGraph V C) {L : Set (RootedTree C)} (hL : G.treeLanguage = L) (u : V) :
    IsSimplexClique (compatibleTreeFinsets L) (G.vertexTreeLanguage u) := by
  classical
  intro A hAu
  refine ⟨joinList A.toList, ?_, fun S hS ↦ isRootedSubtree_joinList (Finset.mem_toList.mpr hS)⟩
  rw [← hL]; exact ⟨u, acceptsRootedTreeAt_joinList G u fun S hS ↦ hAu (Finset.mem_toList.mp hS)⟩

/-- For any decorated graph `G` with `G.treeLanguage = L`, the vertex tree languages of `G` cover
`compatibleTreeFinsets L`. -/
theorem DecoratedGraph.mem_compatibleTreeFinsets_iff_subset_vertexTreeLanguage {V C : Type*}
    (G : DecoratedGraph V C) {L : Set (RootedTree C)} (hL : G.treeLanguage = L)
    (A : Finset (RootedTree C)) :
    A ∈ compatibleTreeFinsets L ↔ ∃ u : V, (A : Set (RootedTree C)) ⊆ G.vertexTreeLanguage u := by
  refine ⟨fun ⟨T, hTL, hAT⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ G.isSimplexClique_vertexTreeLanguage hL u A hu⟩
  rw [← hL] at hTL; obtain ⟨u, hu⟩ := hTL
  exact ⟨u, fun S hS ↦ G.acceptsRootedTreeAt_of_isRootedSubtree (hAT S hS) hu⟩

/-- **Theorem 22 (`thm:minimal-tree-automata`, part 1)**: For any finite decorated graph `G`
recognizing `L`, every maximal compatible simplex `K ∈ maxSimplices (compatibleTreeFinsets L)` is
equal to `G.vertexTreeLanguage u` for some vertex `u : V`. -/
theorem maxSimplices_compatibleTreeFinsets_subset_range_vertexTreeLanguage {V C : Type*}
    [Finite V] (G : DecoratedGraph V C) {L : Set (RootedTree C)} (hL : G.treeLanguage = L) :
    maxSimplices (compatibleTreeFinsets L) ⊆ Set.range G.vertexTreeLanguage := by
  refine (maxSimplices_subset_of_finite_cover
    (isDownwardClosedSimplex_compatibleTreeFinsets L)
    (Set.finite_range G.vertexTreeLanguage) ?_ ?_).1
  · rintro _ ⟨u, rfl⟩; exact G.isSimplexClique_vertexTreeLanguage hL u
  · intro A hA
    obtain ⟨u, hu⟩ := (G.mem_compatibleTreeFinsets_iff_subset_vertexTreeLanguage hL A).mp hA
    exact ⟨G.vertexTreeLanguage u, ⟨u, rfl⟩, hu⟩

/-- Symmetry of the adjacency condition of `minimalTreeGraph L` (line 622): if
`∀ T ∈ K.1, branchTree a.inv T ∈ K'.1`, then `∀ T' ∈ K'.1, branchTree a T' ∈ K.1`. -/
private theorem minimalTreeGraph_step_symm {V C : Type*} [Finite V] (G : DecoratedGraph V C)
    {L : Set (RootedTree C)} (hL : G.treeLanguage = L)
    (K K' : maxSimplices (compatibleTreeFinsets L)) (a : DirArrow C)
    (h : ∀ T ∈ K.1, RootedTree.branchTree a.inv T ∈ K'.1) :
    ∀ T' ∈ K'.1, RootedTree.branchTree a T' ∈ K.1 := by
  classical
  obtain ⟨u, hu⟩ :=
    maxSimplices_compatibleTreeFinsets_subset_range_vertexTreeLanguage G hL K.2
  obtain ⟨w, hw⟩ :=
    maxSimplices_compatibleTreeFinsets_subset_range_vertexTreeLanguage G hL K'.2
  intro T' hT'
  have hclique : IsSimplexClique (compatibleTreeFinsets L)
      (insert (RootedTree.branchTree a T') K.1) := by
    intro A hA
    let B := A.erase (RootedTree.branchTree a T')
    have hBK : (B : Set (RootedTree C)) ⊆ K.1 := fun S hS ↦ by
      rcases hA (Finset.mem_of_mem_erase hS) with rfl | hSK
      · exact False.elim ((Finset.notMem_erase _ A) hS)
      · exact hSK
    have hjoinB : joinList B.toList ∈ K.1 := by
      rw [← hu] at hBK ⊢
      exact acceptsRootedTreeAt_joinList G u fun S hS ↦ hBK (Finset.mem_toList.mp hS)
    have hbranchB : RootedTree.branchTree a.inv (joinList B.toList) ∈ K'.1 :=
      h (joinList B.toList) hjoinB
    have hjoinW : T'.join (RootedTree.branchTree a.inv (joinList B.toList)) ∈ L := by
      rw [← hw] at hT' hbranchB; rw [← hL]
      exact ⟨w, (G.acceptsRootedTreeAt_join _ _ w).mpr ⟨hT', hbranchB⟩⟩
    have hreroot : (RootedTree.branchTree a T').join (joinList B.toList) ∈ L := by
      rw [← hL] at hjoinW ⊢
      exact (RootedTree.IsRerootStep.mem_treeLanguage_iff G
        ⟨a, T', joinList B.toList, rfl, rfl⟩).mpr hjoinW
    refine ⟨(RootedTree.branchTree a T').join (joinList B.toList), hreroot, fun S hS ↦ ?_⟩
    by_cases hEq : S = RootedTree.branchTree a T'
    · subst hEq; exact RootedTree.isRootedSubtree_join_left _ _
    · exact (isRootedSubtree_joinList
        (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hEq, hS⟩))).trans
        (RootedTree.isRootedSubtree_join_right _ _)
  exact K.2.le_of_ge hclique (Set.subset_insert _ _) (Set.mem_insert _ _)

/-- **Theorem 22 (`thm:minimal-tree-automata`, part 2a)**: In `minimalTreeGraph L`, the trees
accepted starting from a maximal simplex `K` are exactly the elements of `K` (lines 627–647). -/
theorem minimalTreeGraph_acceptsRootedTreeAt_iff {V C : Type*} [Finite V]
    (G : DecoratedGraph V C) {L : Set (RootedTree C)} (hL : G.treeLanguage = L)
    (K : maxSimplices (compatibleTreeFinsets L)) (T : RootedTree C) :
    (minimalTreeGraph L).AcceptsRootedTreeAt T K ↔ T ∈ K.1 := by
  induction T using RootedTree.cons_ind generalizing K with
  | nil =>
    obtain ⟨u, hu⟩ :=
      maxSimplices_compatibleTreeFinsets_subset_range_vertexTreeLanguage G hL K.2
    simp [← hu, DecoratedGraph.vertexTreeLanguage]
  | cons a S rest ihS ihrest =>
    obtain ⟨u, hu⟩ :=
      maxSimplices_compatibleTreeFinsets_subset_range_vertexTreeLanguage G hL K.2
    rw [DecoratedGraph.acceptsRootedTreeAt_cons, ihrest K]
    refine ⟨fun ⟨⟨K', hstep, hSK'⟩, hrestK⟩ ↦ ?_, fun hTK ↦ ?_⟩
    · have hbranch_mem : RootedTree.branchTree a S ∈ K.1 :=
        ((minimalTreeGraph_toNFA_step_iff L K K' a).mp hstep).1 S ((ihS K').mp hSK')
      rw [← hu] at hbranch_mem hrestK ⊢
      exact ⟨(G.acceptsRootedTreeAt_branchTree a S u).mp hbranch_mem, hrestK⟩
    · rw [← hu] at hTK; obtain ⟨⟨v, hstep_uv, hSv⟩, hrest_u⟩ := hTK
      refine ⟨?_, hu ▸ hrest_u⟩
      obtain ⟨K'_set, hK'_sub, hK'_max⟩ := zorn_subset_nonempty
        {M : Set (RootedTree C) | IsSimplexClique (compatibleTreeFinsets L) M}
        (fun c hcSub hcChain hcNe ↦ ⟨⋃₀ c, fun B hB ↦ by
          obtain ⟨M, hMc, hBM⟩ := finset_subset_mem_of_subset_sUnion_chain hcChain hcNe B hB
          exact hcSub hMc B hBM, fun M hM ↦ Set.subset_sUnion_of_mem hM⟩)
        (G.vertexTreeLanguage v) (G.isSimplexClique_vertexTreeLanguage hL v)
      let K' : maxSimplices (compatibleTreeFinsets L) := ⟨K'_set, hK'_max⟩
      have hfwd : ∀ R ∈ K.1, RootedTree.branchTree a.inv R ∈ K'.1 := fun R hR ↦ by
        apply hK'_sub; rw [← hu] at hR
        rw [DecoratedGraph.mem_vertexTreeLanguage, DecoratedGraph.acceptsRootedTreeAt_branchTree]
        exact ⟨u, (G.mem_toNFA_step_inv u v a).mpr hstep_uv, hR⟩
      exact ⟨K', (minimalTreeGraph_toNFA_step_iff L K K' a).mpr
        ⟨minimalTreeGraph_step_symm G hL K K' a hfwd, hfwd⟩, (ihS K').mpr (hK'_sub hSv)⟩

/-- **Theorem 22 (`thm:minimal-tree-automata`, part 2b)**: The canonical minimal graph
`minimalTreeGraph L` recognizes `L`: $L^{\mathrm{tree}}(\Gamma(L)) = L$ (line 624). -/
theorem minimalTreeGraph_treeLanguage_eq {V C : Type*} [Finite V]
    (G : DecoratedGraph V C) {L : Set (RootedTree C)} (hL : G.treeLanguage = L) :
    (minimalTreeGraph L).treeLanguage = L := by
  ext T
  simp only [DecoratedGraph.mem_treeLanguage_iff, Set.Nonempty, DecoratedGraph.mem_rootImages,
    Subtype.exists, minimalTreeGraph_acceptsRootedTreeAt_iff G hL]
  refine ⟨fun ⟨K, hK, hTK⟩ ↦ ?_, fun hTL ↦ ?_⟩
  · obtain ⟨u, hu⟩ :=
      maxSimplices_compatibleTreeFinsets_subset_range_vertexTreeLanguage G hL hK
    rw [← hu] at hTK; rw [← hL]; exact ⟨u, hTK⟩
  · have hmem : ({T} : Finset (RootedTree C)) ∈ compatibleTreeFinsets L :=
      ⟨T, hTL, fun S hS ↦ (Finset.mem_singleton.mp hS) ▸ RootedTree.IsRootedSubtree.refl T⟩
    obtain ⟨K, hK, hTK⟩ :=
      (mem_iff_exists_maxSimplices (isDownwardClosedSimplex_compatibleTreeFinsets L) {T}).mp hmem
    exact ⟨K, hK, hTK (Finset.mem_coe.mpr (Finset.mem_singleton_self T))⟩

private theorem ncard_range_le_card {α β : Type*} [Fintype α] (f : α → β) :
    (Set.range f).ncard ≤ Fintype.card α := by
  classical
  calc (Set.range f).ncard
      = (Finset.univ.image f).card := by
        rw [← Set.ncard_coe_finset, Finset.coe_image, Finset.coe_univ, Set.image_univ]
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = Fintype.card α := Finset.card_univ

/-- **Theorem 22 (`thm:minimal-tree-automata`, part 3a)**: Every finite decorated graph `G`
recognizing `L` has at least as many vertices as `minimalTreeGraph L` (line 650). -/
theorem minimalTreeGraph_card_le {V C : Type*} [Fintype V]
    (G : DecoratedGraph V C) {L : Set (RootedTree C)} (hL : G.treeLanguage = L) :
    Nat.card (maxSimplices (compatibleTreeFinsets L)) ≤ Fintype.card V := by
  have hsub := maxSimplices_compatibleTreeFinsets_subset_range_vertexTreeLanguage G hL
  rw [Nat.card_coe_set_eq]
  exact (Set.ncard_le_ncard hsub (Set.finite_range G.vertexTreeLanguage)).trans
    (ncard_range_le_card G.vertexTreeLanguage)

/-- **Theorem 22 (`thm:minimal-tree-automata`, part 3b)**: If `G` is a finite decorated graph
recognizing `L` with the minimum number of vertices
`Nat.card (maxSimplices (compatibleTreeFinsets L)) = Fintype.card V`, then
`u ↦ G.vertexTreeLanguage u` is a bijection from `V` onto
`maxSimplices (compatibleTreeFinsets L)` (line 650). -/
theorem bijective_vertexTreeLanguage_of_card_eq {V C : Type*} [Fintype V]
    (G : DecoratedGraph V C) {L : Set (RootedTree C)} (hL : G.treeLanguage = L)
    (hcard : Nat.card (maxSimplices (compatibleTreeFinsets L)) = Fintype.card V) :
    Set.BijOn G.vertexTreeLanguage Set.univ (maxSimplices (compatibleTreeFinsets L)) := by
  have hsub := maxSimplices_compatibleTreeFinsets_subset_range_vertexTreeLanguage G hL
  have hfin : (Set.range G.vertexTreeLanguage).Finite := Set.finite_range G.vertexTreeLanguage
  rw [Nat.card_coe_set_eq] at hcard
  have hrange_le : (Set.range G.vertexTreeLanguage).ncard ≤ Fintype.card V :=
    ncard_range_le_card G.vertexTreeLanguage
  have hEq : maxSimplices (compatibleTreeFinsets L) = Set.range G.vertexTreeLanguage :=
    Set.eq_of_subset_of_ncard_le hsub (hcard.symm ▸ hrange_le) hfin
  have hinjOn : Set.InjOn G.vertexTreeLanguage Set.univ := by
    have hcard_range : (Set.range G.vertexTreeLanguage).ncard = Fintype.card V :=
      le_antisymm hrange_le (hEq ▸ hcard.ge)
    classical
    have hfinset : ((Finset.univ : Finset V).image G.vertexTreeLanguage).card =
        (Finset.univ : Finset V).card := by
      rw [← Set.ncard_coe_finset, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Finset.card_univ, hcard_range]
    simpa using Finset.card_image_iff.mp hfinset
  refine ⟨fun u _ ↦ hEq ▸ Set.mem_range_self u, hinjOn, ?_⟩
  rw [Set.SurjOn, Set.image_univ, hEq]

/-- **Theorem 22 (`thm:minimal-tree-automata`, part 3c)**: Any finite decorated graph `G`
recognizing `L` with the minimum number of vertices
`Nat.card (maxSimplices (compatibleTreeFinsets L)) = Fintype.card V` is isomorphic to the canonical
minimal decorated graph `minimalTreeGraph L` ($G \cong \Gamma$, line 650). -/
theorem nonempty_iso_minimalTreeGraph_of_card_eq {V C : Type*} [Fintype V]
    (G : DecoratedGraph V C) {L : Set (RootedTree C)} (hL : G.treeLanguage = L)
    (hcard : Nat.card (maxSimplices (compatibleTreeFinsets L)) = Fintype.card V) :
    Nonempty (G ≃dg minimalTreeGraph L) := by
  classical
  have hBij := bijective_vertexTreeLanguage_of_card_eq G hL hcard
  have hmem : ∀ u : V, G.vertexTreeLanguage u ∈ maxSimplices (compatibleTreeFinsets L) :=
    fun u ↦ hBij.1 (Set.mem_univ u)
  have hinj : Function.Injective G.vertexTreeLanguage :=
    fun u v h ↦ hBij.2.1 (Set.mem_univ u) (Set.mem_univ v) h
  let toMax : V → maxSimplices (compatibleTreeFinsets L) :=
    fun u ↦ ⟨G.vertexTreeLanguage u, hmem u⟩
  have hbij : Function.Bijective toMax := by
    refine ⟨fun u v h ↦ hinj (congrArg Subtype.val h), fun K ↦ ?_⟩
    obtain ⟨u, _, hu⟩ := hBij.2.2 K.2
    exact ⟨u, Subtype.ext hu⟩
  let e : V ≃ maxSimplices (compatibleTreeFinsets L) := Equiv.ofBijective toMax hbij
  have he : ∀ u : V, (e u).1 = G.vertexTreeLanguage u := fun _ ↦ rfl
  refine ⟨⟨e, fun {u v c} ↦ ?_⟩⟩
  change ((∀ T' ∈ (e v).1, RootedTree.branchTree (.fwd c) T' ∈ (e u).1) ∧
    (∀ T ∈ (e u).1, RootedTree.branchTree (.bwd c) T ∈ (e v).1)) ↔ G.adj u v c
  rw [he u, he v]
  refine ⟨fun ⟨hfwd, _⟩ ↦ ?_, fun hadj ↦ ⟨fun T' hT' ↦ ?_, fun T hT ↦ ?_⟩⟩
  · have hchoose : ∀ w : V, ∃ Tw : RootedTree C,
        Tw ∈ G.vertexTreeLanguage v ∧ (w ≠ v → Tw ∉ G.vertexTreeLanguage w) := fun w ↦ by
      by_cases hwv : w = v
      · exact ⟨.single C, G.acceptsRootedTreeAt_single v, fun hne ↦ False.elim (hne hwv)⟩
      · have hnot_sub : ¬(G.vertexTreeLanguage v ⊆ G.vertexTreeLanguage w) := fun hsub ↦
          hwv (hinj (Set.Subset.antisymm hsub ((hmem v).le_of_ge (hmem w).1 hsub)).symm)
        obtain ⟨Tw, hTwv, hTww⟩ := Set.not_subset.mp hnot_sub
        exact ⟨Tw, hTwv, fun _ ↦ hTww⟩
    choose T_fn hT_v hT_ne using hchoose
    let T_star := joinList ((Finset.univ : Finset V).toList.map T_fn)
    have hT_star_v : T_star ∈ G.vertexTreeLanguage v := by
      apply acceptsRootedTreeAt_joinList G v
      intro S hS; obtain ⟨w, _, rfl⟩ := List.mem_map.mp hS; exact hT_v w
    have hbranch_u : RootedTree.branchTree (.fwd c) T_star ∈ G.vertexTreeLanguage u :=
      hfwd T_star hT_star_v
    obtain ⟨w, huw, hw_star⟩ := (G.acceptsRootedTreeAt_branchTree (.fwd c) T_star u).mp hbranch_u
    have hsub_w : (T_fn w).IsRootedSubtree T_star :=
      isRootedSubtree_joinList
        (List.mem_map.mpr ⟨w, Finset.mem_toList.mpr (Finset.mem_univ w), rfl⟩)
    have hTw_w : T_fn w ∈ G.vertexTreeLanguage w :=
      G.acceptsRootedTreeAt_of_isRootedSubtree hsub_w hw_star
    have hw_eq : w = v := by_contra fun hne ↦ hT_ne w hne hTw_w
    exact hw_eq ▸ huw
  · rw [DecoratedGraph.mem_vertexTreeLanguage, DecoratedGraph.acceptsRootedTreeAt_branchTree]
    exact ⟨v, hadj, hT'⟩
  · rw [DecoratedGraph.mem_vertexTreeLanguage, DecoratedGraph.acceptsRootedTreeAt_branchTree]
    exact ⟨u, hadj, hT⟩

end Papers.arxiv_2609_08843
