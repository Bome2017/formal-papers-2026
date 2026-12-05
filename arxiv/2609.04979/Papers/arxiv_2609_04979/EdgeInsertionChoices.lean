module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Yu, Louxin Zhang, "A Short
   Combinatorial Proof of the Pons-Batle Identity for Counting Tree-Child Networks",
   arXiv:2609.04979, https://arxiv.org/abs/2609.04979v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_04979.RootSplit
public import Papers.arxiv_2609_04979.KernelCombinatorics

/-!
# Canonical Insertion Choices, Merged Vertices, and Chain Adjacency

Formalizes the insertion parameter spaces and vertex infrastructure for Section 3 of Yu and Zhang
(`arXiv:2609.04979`): `TreeEdges`, `FreeTreeNodes`, `TargetChoice` decoding (`tcNodes`,
`tcOrder`, `tcTargetChild`, `tcTargetEdge`), `MergeVert`, source/target embeddings, and
subdivided path relation `InChain`.
-/

public section

namespace Papers.arxiv_2609_04979

open Digraph Finset Function Relation
open BinaryPhylogeneticNetwork (isLeaf_iff isTreeNode_iff isReticNode_iff isTreeChild_def
  isFreeNode_iff isReticEdge_iff isTreeEdge_iff reticCount_def freeTreeNodeCount_def
  treeEdgeCount_def isSink_iff_isLeaf isSource_iff_eq_root relabel_digraph relabel_leafOf)

/-! ### 1. Source Tree Edges, Target Free Tree Nodes, and `TargetChoice` Decoding -/
section CanonicalChoices
variable {V L : Type*} [Fintype V] [Fintype L]

/-- The type of directed tree edges `(u, v)` of a binary phylogenetic network `N`. -/
abbrev TreeEdges (N : BinaryPhylogeneticNetwork V L) : Type _ :=
  {e : V × V // N.IsTreeEdge e.1 e.2}
noncomputable instance instFintypeTreeEdges (N : BinaryPhylogeneticNetwork V L) :
    Fintype (TreeEdges N) := by classical exact Subtype.fintype _
theorem card_treeEdges_eq (N : BinaryPhylogeneticNetwork V L) :
    Fintype.card (TreeEdges N) = 2 * Fintype.card L + N.reticCount - 1 := by
  classical rw [← N.card_treeEdges, treeEdgeCount_def, Fintype.card_subtype]
/-- The unique tree edge leaving the root of `N`. -/
noncomputable def rootTreeEdge (N : BinaryPhylogeneticNetwork V L) : TreeEdges N :=
  ⟨(N.root, rootChild N), isTreeEdge_iff.mpr ⟨adj_rootChild N, not_isReticNode_rootChild N⟩⟩
@[simp] theorem rootTreeEdge_val (N : BinaryPhylogeneticNetwork V L) :
    (rootTreeEdge N).1 = (N.root, rootChild N) := by rfl
/-- The type of free tree nodes of a binary phylogenetic network `N`. -/
abbrev FreeTreeNodes (N : BinaryPhylogeneticNetwork V L) : Type _ :=
  {u : V // N.IsTreeNode u ∧ N.IsFreeNode u}
noncomputable instance instFintypeFreeTreeNodes (N : BinaryPhylogeneticNetwork V L) :
    Fintype (FreeTreeNodes N) := by classical exact Subtype.fintype _
theorem card_freeTreeNodes_eq {N : BinaryPhylogeneticNetwork V L} (hTC : N.IsTreeChild) :
    Fintype.card (FreeTreeNodes N) = Fintype.card L - N.reticCount - 1 := by
  classical rw [← N.card_freeTreeNodes hTC, freeTreeNodeCount_def, Fintype.card_subtype]
  convert rfl
/-- Bijection from `Bool` to the two children of a free tree node `u`. -/
noncomputable def freeTreeChildEquiv (N : BinaryPhylogeneticNetwork V L) (u : FreeTreeNodes N) :
    Bool ≃ {v : V // N.digraph.Adj u.1 v} := by
  classical exact Fintype.equivOfCardEq (by
    rw [Fintype.card_bool, Fintype.card_subtype, ← Digraph.outDegree_eq_card_filter,
      (isTreeNode_iff.mp u.2.1).2])
theorem freeTreeChildEquiv_adj (N : BinaryPhylogeneticNetwork V L) (u : FreeTreeNodes N)
    (b : Bool) : N.digraph.Adj u.1 (freeTreeChildEquiv N u b).1 := (freeTreeChildEquiv N u b).2
theorem freeTreeChildEquiv_not_isRetic (N : BinaryPhylogeneticNetwork V L) (u : FreeTreeNodes N)
    (b : Bool) : ¬ N.IsReticNode (freeTreeChildEquiv N u b).1 :=
  (isFreeNode_iff.mp u.2.2).2 _ (freeTreeChildEquiv_adj N u b)
theorem freeTreeChildEquiv_ne_of_ne (N : BinaryPhylogeneticNetwork V L) (u : FreeTreeNodes N)
    {b₁ b₂ : Bool} (hne : b₁ ≠ b₂) :
    (freeTreeChildEquiv N u b₁).1 ≠ (freeTreeChildEquiv N u b₂).1 :=
  fun h ↦ hne ((freeTreeChildEquiv N u).injective (Subtype.ext h))

section TargetChoiceDecoding
variable {V₂ L₂ : Type*} [Fintype V₂] [Fintype L₂] [DecidableEq V₂]
omit [DecidableEq V₂] in
private lemma root_notMem_map_freeTree (A_tgt : BinaryPhylogeneticNetwork V₂ L₂)
    (S : Finset (FreeTreeNodes A_tgt)) :
    A_tgt.root ∉ S.map ⟨Subtype.val, Subtype.val_injective⟩ := by
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
  rintro ⟨u, _, hu⟩; exact A_tgt.root_ne_of_isTreeNode u.2.1 hu

section ExplicitTC
variable (A_tgt : BinaryPhylogeneticNetwork V₂ L₂) {c : ℕ}
  (tc : TargetChoice (FreeTreeNodes A_tgt) c)
/-- The `Finset` of `c` chosen free vertices in `A_tgt` encoded by `tc`. -/
def tcNodes : Finset V₂ := match tc with
  | .inl x => x.1.1.map ⟨Subtype.val, Subtype.val_injective⟩
  | .inr x => insert A_tgt.root (x.1.1.map ⟨Subtype.val, Subtype.val_injective⟩)
lemma tcNodes_def : tcNodes A_tgt tc = match tc with
    | .inl x => x.1.1.map ⟨Subtype.val, Subtype.val_injective⟩
    | .inr x => insert A_tgt.root (x.1.1.map ⟨Subtype.val, Subtype.val_injective⟩) := by rfl
theorem card_tcNodes : (tcNodes A_tgt tc).card = c := by
  cases tc with
  | inl x => rw [tcNodes_def, Finset.card_map, x.1.2]
  | inr x =>
    rw [tcNodes_def, Finset.card_insert_of_notMem (root_notMem_map_freeTree A_tgt x.1.1),
      Finset.card_map, x.1.2.2]; have := x.1.2.1; omega
theorem mem_tcNodes_root_iff : A_tgt.root ∈ tcNodes A_tgt tc ↔ ∃ r, tc = Sum.inr r := by
  cases tc with
  | inl x => simpa [tcNodes_def] using root_notMem_map_freeTree A_tgt x.1.1
  | inr _ => simp [tcNodes_def]
theorem mem_tcNodes_freeTree_iff (u : FreeTreeNodes A_tgt) :
    u.1 ∈ tcNodes A_tgt tc ↔ u ∈ Sum.elim (fun x ↦ x.1.1) (fun x ↦ x.1.1) tc := by
  cases tc <;> simp [tcNodes_def, or_iff_right (A_tgt.root_ne_of_isTreeNode u.2.1)]
theorem mem_tcNodes_iff (u : V₂) :
    u ∈ tcNodes A_tgt tc ↔ (u = A_tgt.root ∧ ∃ r, tc = Sum.inr r) ∨
      ∃ hft : A_tgt.IsTreeNode u ∧ A_tgt.IsFreeNode u,
        ⟨u, hft⟩ ∈ Sum.elim (fun x ↦ x.1.1) (fun x ↦ x.1.1) tc := by
  cases tc <;> simp only [tcNodes_def, Finset.mem_insert, Finset.mem_map,
    Function.Embedding.coeFn_mk, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, exists_false,
    and_false, false_or, Sum.inr.injEq, exists_eq', and_true]
  exacts [⟨fun ⟨u', hu', h⟩ ↦ h ▸ ⟨u'.2, hu'⟩, fun ⟨hft, hu⟩ ↦ ⟨⟨u, hft⟩, hu, rfl⟩⟩,
    or_congr_right ⟨fun ⟨u', hu', h⟩ ↦ h ▸ ⟨u'.2, hu'⟩, fun ⟨hft, hu⟩ ↦ ⟨⟨u, hft⟩, hu, rfl⟩⟩]
/-- Canonical linear ordering `Fin c ≃ {u : V₂ // u ∈ tcNodes A_tgt tc}` of chosen vertices. -/
noncomputable def tcOrder : Fin c ≃ {u : V₂ // u ∈ tcNodes A_tgt tc} :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, card_tcNodes])).symm
/-- The chosen child of `u` encoded by `tc` (returning `A_tgt.root` off `tcNodes`). -/
noncomputable def tcTargetChild (u : V₂) : V₂ :=
  if u = A_tgt.root then rootChild A_tgt
  else @dite _ (∃ hft : A_tgt.IsTreeNode u ∧ A_tgt.IsFreeNode u,
      ⟨u, hft⟩ ∈ Sum.elim (fun x ↦ x.1.1) (fun x ↦ x.1.1) tc) (Classical.propDecidable _)
    (fun h ↦ match tc with
      | .inl ⟨_, f⟩ => (freeTreeChildEquiv A_tgt ⟨u, h.1⟩ (f ⟨⟨u, h.1⟩, h.2⟩)).1
      | .inr ⟨_, f⟩ => (freeTreeChildEquiv A_tgt ⟨u, h.1⟩ (f ⟨⟨u, h.1⟩, h.2⟩)).1)
    (fun _ ↦ A_tgt.root)
@[simp] theorem tcTargetChild_root : tcTargetChild A_tgt tc A_tgt.root = rootChild A_tgt := by
  simp [tcTargetChild]
/-- The `r`-th chosen target free edge `(u, v)` of `A_tgt` encoded by `tc`. -/
noncomputable def tcTargetEdge (r : Fin c) : V₂ × V₂ :=
  ((tcOrder A_tgt tc r).1, tcTargetChild A_tgt tc (tcOrder A_tgt tc r).1)
theorem tcTargetEdge_fst_mem_tcNodes (r : Fin c) :
    (tcTargetEdge A_tgt tc r).1 ∈ tcNodes A_tgt tc := (tcOrder A_tgt tc r).2
theorem tcTargetEdge_snd_eq (r : Fin c) :
    (tcTargetEdge A_tgt tc r).2 = tcTargetChild A_tgt tc (tcTargetEdge A_tgt tc r).1 := by rfl
theorem mem_tcNodes_iff_exists_tcTargetEdge (u : V₂) :
    u ∈ tcNodes A_tgt tc ↔ ∃ r : Fin c, (tcTargetEdge A_tgt tc r).1 = u :=
  ⟨fun hu ↦ ⟨(tcOrder A_tgt tc).symm ⟨u, hu⟩,
      congrArg Subtype.val ((tcOrder A_tgt tc).apply_symm_apply ⟨u, hu⟩)⟩,
   fun ⟨r, hr⟩ ↦ hr ▸ tcTargetEdge_fst_mem_tcNodes A_tgt tc r⟩
theorem tcTargetEdge_fst_inj : Function.Injective (fun r ↦ (tcTargetEdge A_tgt tc r).1) :=
  fun _ _ h ↦ (tcOrder A_tgt tc).injective (Subtype.ext h)
theorem exists_tcTargetEdge_root_iff :
    (∃ r : Fin c, (tcTargetEdge A_tgt tc r).1 = A_tgt.root) ↔ ∃ s, tc = Sum.inr s := by
  rw [← mem_tcNodes_iff_exists_tcTargetEdge, mem_tcNodes_root_iff]
end ExplicitTC

@[simp] theorem tcNodes_inl (A_tgt : BinaryPhylogeneticNetwork V₂ L₂) {c : ℕ}
    (x : TargetChoiceT (FreeTreeNodes A_tgt) c) :
    tcNodes A_tgt (Sum.inl x) = x.1.1.map ⟨Subtype.val, Subtype.val_injective⟩ := by rfl
@[simp] theorem tcNodes_inr (A_tgt : BinaryPhylogeneticNetwork V₂ L₂) {c : ℕ}
    (x : TargetChoiceR (FreeTreeNodes A_tgt) c) : tcNodes A_tgt (Sum.inr x) =
      insert A_tgt.root (x.1.1.map ⟨Subtype.val, Subtype.val_injective⟩) := by rfl
theorem isFreeNode_of_mem_tcNodes {A_tgt : BinaryPhylogeneticNetwork V₂ L₂} {c : ℕ}
    {tc : TargetChoice (FreeTreeNodes A_tgt) c} {u : V₂} (hu : u ∈ tcNodes A_tgt tc) :
    A_tgt.IsFreeNode u :=
  ((mem_tcNodes_iff A_tgt tc u).mp hu).elim (fun ⟨h, _⟩ ↦ h ▸ A_tgt.isFreeNode_root) (·.1.2)
theorem tcTargetChild_inl (A_tgt : BinaryPhylogeneticNetwork V₂ L₂) {c : ℕ}
    (x : TargetChoiceT (FreeTreeNodes A_tgt) c) {u : FreeTreeNodes A_tgt} (hu : u ∈ x.1.1) :
    tcTargetChild A_tgt (Sum.inl x) u.1 = (freeTreeChildEquiv A_tgt u (x.2 ⟨u, hu⟩)).1 := by
  have h : ∃ hft, ⟨u.1, hft⟩ ∈ Sum.elim (fun y : TargetChoiceT _ c ↦ y.1.1)
      (fun y : TargetChoiceR _ c ↦ y.1.1) (.inl x) := ⟨u.2, hu⟩
  simp only [tcTargetChild, A_tgt.root_ne_of_isTreeNode u.2.1, ↓reduceIte, h, ↓reduceDIte]
theorem tcTargetChild_inr (A_tgt : BinaryPhylogeneticNetwork V₂ L₂) {c : ℕ}
    (x : TargetChoiceR (FreeTreeNodes A_tgt) c) {u : FreeTreeNodes A_tgt} (hu : u ∈ x.1.1) :
    tcTargetChild A_tgt (Sum.inr x) u.1 = (freeTreeChildEquiv A_tgt u (x.2 ⟨u, hu⟩)).1 := by
  have h : ∃ hft, ⟨u.1, hft⟩ ∈ Sum.elim (fun y : TargetChoiceT _ c ↦ y.1.1)
      (fun y : TargetChoiceR _ c ↦ y.1.1) (.inr x) := ⟨u.2, hu⟩
  simp only [tcTargetChild, A_tgt.root_ne_of_isTreeNode u.2.1, ↓reduceIte, h, ↓reduceDIte]
theorem tcTargetChild_adj {A_tgt : BinaryPhylogeneticNetwork V₂ L₂} {c : ℕ}
    {tc : TargetChoice (FreeTreeNodes A_tgt) c} {u : V₂} (hu : u ∈ tcNodes A_tgt tc) :
    A_tgt.digraph.Adj u (tcTargetChild A_tgt tc u) := by
  rcases (mem_tcNodes_iff A_tgt tc u).mp hu with ⟨rfl, _⟩ | ⟨hft, hum⟩
  · rw [tcTargetChild_root]; exact adj_rootChild A_tgt
  · cases tc with
    | inl x => rw [tcTargetChild_inl A_tgt x hum]; exact freeTreeChildEquiv_adj A_tgt ⟨u, hft⟩ _
    | inr x => rw [tcTargetChild_inr A_tgt x hum]; exact freeTreeChildEquiv_adj A_tgt ⟨u, hft⟩ _
theorem tcTargetChild_not_isRetic {A_tgt : BinaryPhylogeneticNetwork V₂ L₂} {c : ℕ}
    {tc : TargetChoice (FreeTreeNodes A_tgt) c} {u : V₂} (hu : u ∈ tcNodes A_tgt tc) :
    ¬ A_tgt.IsReticNode (tcTargetChild A_tgt tc u) :=
  (isFreeNode_iff.mp (isFreeNode_of_mem_tcNodes hu)).2 _ (tcTargetChild_adj hu)
theorem tcTargetEdge_adj (A_tgt : BinaryPhylogeneticNetwork V₂ L₂) {c : ℕ}
    (tc : TargetChoice (FreeTreeNodes A_tgt) c) (r : Fin c) :
    A_tgt.digraph.Adj (tcTargetEdge A_tgt tc r).1 (tcTargetEdge A_tgt tc r).2 :=
  tcTargetChild_adj (tcTargetEdge_fst_mem_tcNodes A_tgt tc r)
theorem tcTargetEdge_not_isRetic_snd (A_tgt : BinaryPhylogeneticNetwork V₂ L₂) {c : ℕ}
    (tc : TargetChoice (FreeTreeNodes A_tgt) c) (r : Fin c) :
    ¬ A_tgt.IsReticNode (tcTargetEdge A_tgt tc r).2 :=
  tcTargetChild_not_isRetic (tcTargetEdge_fst_mem_tcNodes A_tgt tc r)
theorem tcTargetEdge_other_child {A_tgt : BinaryPhylogeneticNetwork V₂ L₂} {c : ℕ}
    {tc : TargetChoice (FreeTreeNodes A_tgt) c} {u v' : V₂} (hu : u ∈ tcNodes A_tgt tc)
    (_ : A_tgt.IsTreeNode u) (huv' : A_tgt.digraph.Adj u v')
    (hne : v' ≠ tcTargetChild A_tgt tc u) :
    ¬ A_tgt.IsReticNode v' ∧ ∀ r : Fin c, (u, v') ≠ tcTargetEdge A_tgt tc r :=
  ⟨(isFreeNode_iff.mp (isFreeNode_of_mem_tcNodes hu)).2 v' huv', fun r heq ↦
    hne ((congrArg Prod.snd heq).trans ((tcTargetEdge_snd_eq A_tgt tc r).trans
      (congrArg (tcTargetChild A_tgt tc) (congrArg Prod.fst heq)).symm))⟩
theorem tc_eq_of_nodes_and_child_eq {A_tgt : BinaryPhylogeneticNetwork V₂ L₂} {c : ℕ}
    {tc₁ tc₂ : TargetChoice (FreeTreeNodes A_tgt) c}
    (hnodes : tcNodes A_tgt tc₁ = tcNodes A_tgt tc₂)
    (hchild : ∀ u ∈ tcNodes A_tgt tc₁, tcTargetChild A_tgt tc₁ u = tcTargetChild A_tgt tc₂ u) :
    tc₁ = tc₂ := by
  have hroot : (∃ r, tc₁ = .inr r) ↔ ∃ r, tc₂ = .inr r := by
    simp only [← mem_tcNodes_root_iff, hnodes]
  cases tc₁ <;> cases tc₂ <;> try (simp at hroot; done)
  · rename_i x₁ x₂; rcases x₁ with ⟨⟨S₁, _⟩, f₁⟩; rcases x₂ with ⟨⟨S₂, _⟩, f₂⟩
    have hS : S₁ = S₂ := Finset.ext fun u ↦ by
      simpa [← mem_tcNodes_freeTree_iff] using congrArg (u.1 ∈ ·) hnodes
    subst hS; congr 2; funext ⟨u, hu⟩
    have heq := hchild u.1 ((mem_tcNodes_freeTree_iff A_tgt (.inl ⟨⟨S₁, ‹_›⟩, f₁⟩) u).mpr hu)
    rw [tcTargetChild_inl A_tgt _ hu, tcTargetChild_inl A_tgt _ hu] at heq
    exact (freeTreeChildEquiv A_tgt u).injective (Subtype.ext heq)
  · rename_i x₁ x₂; rcases x₁ with ⟨⟨S₁, _, _⟩, f₁⟩; rcases x₂ with ⟨⟨S₂, _, _⟩, f₂⟩
    have hS : S₁ = S₂ := Finset.ext fun u ↦ by
      simpa only [mem_tcNodes_freeTree_iff, Sum.elim_inr] using
        iff_of_eq (congrArg (u.1 ∈ ·) hnodes)
    subst hS; congr 2; funext ⟨u, hu⟩
    have heq := hchild u.1 ((mem_tcNodes_freeTree_iff A_tgt (.inr ⟨⟨S₁, ‹_›, ‹_›⟩, f₁⟩) u).mpr hu)
    rw [tcTargetChild_inr A_tgt _ hu, tcTargetChild_inr A_tgt _ hu] at heq
    exact (freeTreeChildEquiv A_tgt u).injective (Subtype.ext heq)
end TargetChoiceDecoding
end CanonicalChoices

/-! ### 2. Merged Vertex Type, Embeddings, and Chain Adjacency -/
section MergeInfra
/-- Vertex type of the merged network obtained by merging the roots into `w`, subdividing source
tree edges at `subSrc r`, and subdividing target free edges at `subTgt r`. -/
inductive MergeVert (V₁' V₂' : Type*) (c : ℕ) : Type _
  | root | w | src (v : V₁') | tgt (v : V₂') | subSrc (r : Fin c) | subTgt (r : Fin c)
  deriving DecidableEq
/-- Explicit equivalence from `MergeVert V₁' V₂' c` to a finite sum type. -/
def mergeVertEquiv (V₁' V₂' : Type*) (c : ℕ) :
    MergeVert V₁' V₂' c ≃ Bool ⊕ (V₁' ⊕ V₂') ⊕ (Fin c ⊕ Fin c) where
  toFun
    | .root => .inl false | .w => .inl true | .src v => .inr (.inl (.inl v))
    | .tgt v => .inr (.inl (.inr v)) | .subSrc r => .inr (.inr (.inl r))
    | .subTgt r => .inr (.inr (.inr r))
  invFun
    | .inl false => .root | .inl true => .w | .inr (.inl (.inl v)) => .src v
    | .inr (.inl (.inr v)) => .tgt v | .inr (.inr (.inl r)) => .subSrc r
    | .inr (.inr (.inr r)) => .subTgt r
  left_inv z := by cases z <;> rfl
  right_inv z := by rcases z with b | v | r <;> [cases b; cases v; cases r] <;> rfl
instance instFintypeMergeVert {V₁' V₂' : Type*} [Fintype V₁'] [Fintype V₂'] (c : ℕ) :
    Fintype (MergeVert V₁' V₂' c) := Fintype.ofEquiv _ (mergeVertEquiv V₁' V₂' c).symm

section Embeddings
variable {V₁ L₁ V₂ L₂ : Type*} [Fintype V₁] [Fintype L₁] [Fintype V₂] [Fintype L₂]
/-- Embed a vertex of `A_src` into `MergeVert`, sending `A_src.root` to `.w`. -/
def toMergeSrc [DecidableEq V₁] (A_src : BinaryPhylogeneticNetwork V₁ L₁)
    (A_tgt : BinaryPhylogeneticNetwork V₂ L₂) (c : ℕ) (v : V₁) :
    MergeVert {x : V₁ // x ≠ A_src.root} {x : V₂ // x ≠ A_tgt.root} c :=
  if h : v = A_src.root then .w else .src ⟨v, h⟩
/-- Embed a vertex of `A_tgt` into `MergeVert`, sending `A_tgt.root` to `.w`. -/
def toMergeTgt [DecidableEq V₂] (A_src : BinaryPhylogeneticNetwork V₁ L₁)
    (A_tgt : BinaryPhylogeneticNetwork V₂ L₂) (c : ℕ) (v : V₂) :
    MergeVert {x : V₁ // x ≠ A_src.root} {x : V₂ // x ≠ A_tgt.root} c :=
  if h : v = A_tgt.root then .w else .tgt ⟨v, h⟩

section SrcEmbAPI
variable [DecidableEq V₁] (A_src : BinaryPhylogeneticNetwork V₁ L₁)
  (A_tgt : BinaryPhylogeneticNetwork V₂ L₂) (c : ℕ)
lemma toMergeSrc_def (v : V₁) : toMergeSrc A_src A_tgt c v =
    if h : v = A_src.root then .w else .src ⟨v, h⟩ := by rfl
@[simp] theorem toMergeSrc_root :
    toMergeSrc A_src A_tgt c A_src.root = .w := by simp [toMergeSrc_def]
theorem toMergeSrc_of_ne {v : V₁} (hv : v ≠ A_src.root) :
    toMergeSrc A_src A_tgt c v = .src ⟨v, hv⟩ := by simp [toMergeSrc_def, hv]
theorem toMergeSrc_injective : Function.Injective (toMergeSrc A_src A_tgt c) := fun u v h ↦ by
  by_cases hu : u = A_src.root <;> by_cases hv : v = A_src.root <;>
    simp only [toMergeSrc_def, hu, hv, ↓reduceDIte] at h
  · exact hu.trans hv.symm
  · cases h
  · cases h
  · exact congrArg Subtype.val (MergeVert.src.inj h)
@[simp] theorem toMergeSrc_inj {u v : V₁} : toMergeSrc A_src A_tgt c u =
    toMergeSrc A_src A_tgt c v ↔ u = v := (toMergeSrc_injective A_src A_tgt c).eq_iff
@[simp] theorem toMergeSrc_eq_w_iff {v : V₁} : toMergeSrc A_src A_tgt c v = .w ↔
    v = A_src.root := by by_cases hv : v = A_src.root <;> simp [toMergeSrc_def, hv]
@[simp] theorem toMergeSrc_eq_src_iff {u : V₁} {v : {x : V₁ // x ≠ A_src.root}} :
    toMergeSrc A_src A_tgt c u = .src v ↔ u = v.1 := by
  by_cases hu : u = A_src.root <;> simp [toMergeSrc_def, hu, Ne.symm v.2, Subtype.ext_iff]
@[simp] theorem toMergeSrc_ne_root (v : V₁) : toMergeSrc A_src A_tgt c v ≠ .root := by
  by_cases hv : v = A_src.root <;> simp [toMergeSrc_def, hv]
@[simp] theorem toMergeSrc_ne_tgt (v : V₁) (u : {x : V₂ // x ≠ A_tgt.root}) :
    toMergeSrc A_src A_tgt c v ≠ .tgt u := by
  by_cases hv : v = A_src.root <;> simp [toMergeSrc_def, hv]
@[simp] theorem toMergeSrc_ne_subSrc (v : V₁) (r : Fin c) :
    toMergeSrc A_src A_tgt c v ≠ .subSrc r := by
  by_cases hv : v = A_src.root <;> simp [toMergeSrc_def, hv]
@[simp] theorem toMergeSrc_ne_subTgt (v : V₁) (r : Fin c) :
    toMergeSrc A_src A_tgt c v ≠ .subTgt r := by
  by_cases hv : v = A_src.root <;> simp [toMergeSrc_def, hv]
@[simp] theorem toMergeSrc_leafOf (a : L₁) : toMergeSrc A_src A_tgt c (A_src.leafOf a) =
    .src ⟨A_src.leafOf a, A_src.root_ne_of_isLeaf (A_src.isLeaf_leafOf a)⟩ :=
  toMergeSrc_of_ne A_src A_tgt c (A_src.root_ne_of_isLeaf (A_src.isLeaf_leafOf a))
end SrcEmbAPI

section TgtEmbAPI
variable [DecidableEq V₂] (A_src : BinaryPhylogeneticNetwork V₁ L₁)
  (A_tgt : BinaryPhylogeneticNetwork V₂ L₂) (c : ℕ)
lemma toMergeTgt_def (v : V₂) : toMergeTgt A_src A_tgt c v =
    if h : v = A_tgt.root then .w else .tgt ⟨v, h⟩ := by rfl
@[simp] theorem toMergeTgt_root :
    toMergeTgt A_src A_tgt c A_tgt.root = .w := by simp [toMergeTgt_def]
theorem toMergeTgt_of_ne {v : V₂} (hv : v ≠ A_tgt.root) :
    toMergeTgt A_src A_tgt c v = .tgt ⟨v, hv⟩ := by simp [toMergeTgt_def, hv]
theorem toMergeTgt_injective : Function.Injective (toMergeTgt A_src A_tgt c) := fun u v h ↦ by
  by_cases hu : u = A_tgt.root <;> by_cases hv : v = A_tgt.root <;>
    simp only [toMergeTgt_def, hu, hv, ↓reduceDIte] at h
  · exact hu.trans hv.symm
  · cases h
  · cases h
  · exact congrArg Subtype.val (MergeVert.tgt.inj h)
@[simp] theorem toMergeTgt_inj {u v : V₂} : toMergeTgt A_src A_tgt c u =
    toMergeTgt A_src A_tgt c v ↔ u = v := (toMergeTgt_injective A_src A_tgt c).eq_iff
@[simp] theorem toMergeTgt_eq_w_iff {v : V₂} : toMergeTgt A_src A_tgt c v = .w ↔
    v = A_tgt.root := by by_cases hv : v = A_tgt.root <;> simp [toMergeTgt_def, hv]
@[simp] theorem toMergeTgt_eq_tgt_iff {u : V₂} {v : {x : V₂ // x ≠ A_tgt.root}} :
    toMergeTgt A_src A_tgt c u = .tgt v ↔ u = v.1 := by
  by_cases hu : u = A_tgt.root <;> simp [toMergeTgt_def, hu, Ne.symm v.2, Subtype.ext_iff]
@[simp] theorem toMergeTgt_ne_root (v : V₂) : toMergeTgt A_src A_tgt c v ≠ .root := by
  by_cases hv : v = A_tgt.root <;> simp [toMergeTgt_def, hv]
@[simp] theorem toMergeTgt_ne_src (v : V₂) (u : {x : V₁ // x ≠ A_src.root}) :
    toMergeTgt A_src A_tgt c v ≠ .src u := by
  by_cases hv : v = A_tgt.root <;> simp [toMergeTgt_def, hv]
@[simp] theorem toMergeTgt_ne_subSrc (v : V₂) (r : Fin c) :
    toMergeTgt A_src A_tgt c v ≠ .subSrc r := by
  by_cases hv : v = A_tgt.root <;> simp [toMergeTgt_def, hv]
@[simp] theorem toMergeTgt_ne_subTgt (v : V₂) (r : Fin c) :
    toMergeTgt A_src A_tgt c v ≠ .subTgt r := by
  by_cases hv : v = A_tgt.root <;> simp [toMergeTgt_def, hv]
@[simp] theorem toMergeTgt_leafOf (a : L₂) : toMergeTgt A_src A_tgt c (A_tgt.leafOf a) =
    .tgt ⟨A_tgt.leafOf a, A_tgt.root_ne_of_isLeaf (A_tgt.isLeaf_leafOf a)⟩ :=
  toMergeTgt_of_ne A_src A_tgt c (A_tgt.root_ne_of_isLeaf (A_tgt.isLeaf_leafOf a))
end TgtEmbAPI

@[simp] theorem toMergeSrc_eq_toMergeTgt_iff [DecidableEq V₁] [DecidableEq V₂]
    (A_src : BinaryPhylogeneticNetwork V₁ L₁) (A_tgt : BinaryPhylogeneticNetwork V₂ L₂)
    (c : ℕ) {u : V₁} {v : V₂} : toMergeSrc A_src A_tgt c u = toMergeTgt A_src A_tgt c v ↔
      u = A_src.root ∧ v = A_tgt.root := by
  by_cases hu : u = A_src.root <;> by_cases hv : v = A_tgt.root <;>
    simp [toMergeSrc_def, toMergeTgt_def, hu, hv]
end Embeddings

section ChainAdjacency
/-- Directed edge relation of the subdivided path `u → m₀ → ... → m_{k-1} → v`. -/
def InChain {X : Type*} (u v : X) : List X → X → X → Prop
  | [], x, y => x = u ∧ y = v
  | m :: ms, x, y => (x = u ∧ y = m) ∨ InChain m v ms x y
@[simp] theorem InChain_nil {X : Type*} (u v x y : X) :
    InChain u v [] x y ↔ x = u ∧ y = v := Iff.rfl
@[simp] theorem InChain_cons {X : Type*} (u v m : X) (ms : List X) (x y : X) :
    InChain u v (m :: ms) x y ↔ (x = u ∧ y = m) ∨ InChain m v ms x y := Iff.rfl
/-- Last internal vertex (or `u` if empty) in a subdivided chain starting at `u`. -/
def chainLast {X : Type*} (u : X) : List X → X | [] => u | m :: ms => chainLast m ms
@[simp] theorem chainLast_nil {X : Type*} (u : X) : chainLast u [] = u := by rfl
@[simp] theorem chainLast_cons {X : Type*} (u m : X) (ms : List X) :
    chainLast u (m :: ms) = chainLast m ms := by rfl
theorem chainLast_map {α X : Type*} (f : α → X) (u : X) : ∀ ms : List α,
    chainLast u (ms.map f) = match ms.getLast? with | none => u | some a => f a
  | [] => rfl | [_] => rfl
  | _ :: b :: ms => by
    obtain ⟨_, ha⟩ := Option.ne_none_iff_exists'.mp (by simp : (b :: ms).getLast? ≠ none)
    simpa [ha] using chainLast_map f (f b) (b :: ms)
theorem InChain.fst_mem {X : Type*} {u v : X} :
    ∀ {ms : List X} {x y : X}, InChain u v ms x y → x = u ∨ x ∈ ms
  | [], _, _, h => .inl h.1 | _ :: _, _, _, .inl h => .inl h.1
  | m :: _, _, _, .inr h => (InChain.fst_mem h).elim (fun hm ↦ .inr (hm ▸ List.mem_cons_self))
      fun hm ↦ .inr (List.mem_cons_of_mem m hm)
theorem InChain.snd_mem {X : Type*} {u v : X} :
    ∀ {ms : List X} {x y : X}, InChain u v ms x y → y = v ∨ y ∈ ms
  | [], _, _, h => .inl h.2 | _ :: _, _, _, .inl h => .inr (h.2 ▸ List.mem_cons_self)
  | m :: _, _, _, .inr h => (InChain.snd_mem h).elim .inl
      fun hm ↦ .inr (List.mem_cons_of_mem m hm)
theorem InChain_start_iff {X : Type*} {u v : X} :
    ∀ {ms : List X} (_ : u ∉ ms) {y : X}, InChain u v ms u y ↔ y = ms.headD v
  | [], _, _ => by simp
  | m :: _, hu, _ => by
    simp only [InChain_cons, true_and, List.headD_cons]
    exact or_iff_left fun h' ↦ hu ((InChain.fst_mem h').elim
      (fun hm ↦ hm ▸ List.mem_cons_self) (fun hm ↦ List.mem_cons_of_mem m hm))
theorem InChain_end_iff {X : Type*} {u v : X} :
    ∀ {ms : List X} (_ : v ∉ ms) {x : X}, InChain u v ms x v ↔ x = chainLast u ms
  | [], _, _ => by simp
  | m :: _, hv, _ => (or_iff_right fun ⟨_, h⟩ ↦ hv (h ▸ List.mem_cons_self)).trans
      (InChain_end_iff fun h ↦ hv (List.mem_cons_of_mem m h))
theorem InChain_append_mid {X : Type*} {u v m : X} : ∀ (l₁ l₂ : List X) {x y : X},
    InChain u v (l₁ ++ m :: l₂) x y ↔ InChain u m l₁ x y ∨ InChain m v l₂ x y
  | [], _, _, _ => by simp
  | _ :: l₁, l₂, _, _ => by
    rw [List.cons_append, InChain_cons, InChain_cons, InChain_append_mid l₁ l₂, or_assoc]
theorem InChain_eq_of_eq_fst {X : Type*} {u v : X} : ∀ {ms : List X} (_ : ms.Nodup) (_ : u ∉ ms)
    {x y₁ y₂ : X}, InChain u v ms x y₁ → InChain u v ms x y₂ → y₁ = y₂
  | [], _, _, _, _, _, h₁, h₂ => h₁.2.trans h₂.2.symm
  | m :: ms, hnd, hu, _, _, _, h₁, h₂ => by
    obtain ⟨hm, hnd'⟩ := List.nodup_cons.mp hnd
    have hmem : ∀ {z}, InChain m v ms u z → False := fun h ↦ hu ((InChain.fst_mem h).elim
      (fun h' ↦ h' ▸ List.mem_cons_self) (fun h' ↦ List.mem_cons_of_mem m h'))
    rcases h₁ with ⟨rfl, hy₁⟩ | h₁' <;> rcases h₂ with ⟨hxu, hy₂⟩ | h₂'
    exacts [hy₁.trans hy₂.symm, (hmem h₂').elim, (hmem (hxu ▸ h₁')).elim,
      InChain_eq_of_eq_fst hnd' hm h₁' h₂']
theorem InChain_eq_of_eq_snd {X : Type*} {u v : X} : ∀ {ms : List X} (_ : ms.Nodup) (_ : v ∉ ms)
    {x₁ x₂ y : X}, InChain u v ms x₁ y → InChain u v ms x₂ y → x₁ = x₂
  | [], _, _, _, _, _, h₁, h₂ => h₁.1.trans h₂.1.symm
  | m :: ms, hnd, hv, _, _, _, h₁, h₂ => by
    obtain ⟨hm, hnd'⟩ := List.nodup_cons.mp hnd
    have hmem : ∀ {z}, InChain m v ms z m → False :=
      fun h ↦ (InChain.snd_mem h).elim (fun h' ↦ hv (h' ▸ List.mem_cons_self)) hm
    rcases h₁ with ⟨hx₁, hm₁⟩ | h₁' <;> rcases h₂ with ⟨hx₂, hm₂⟩ | h₂'
    exacts [hx₁.trans hx₂.symm, (hmem (hm₁ ▸ h₂')).elim, (hmem (hm₂ ▸ h₁')).elim,
      InChain_eq_of_eq_snd hnd' (fun h ↦ hv (List.mem_cons_of_mem m h)) h₁' h₂']
theorem exists_inChain_fst_of_mem {X : Type*} {u v : X} :
    ∀ {ms : List X} {m : X}, m ∈ ms → ∃ x : X, InChain u v ms x m
  | [], _, h => by cases h
  | _ :: _, _, h => (List.mem_cons.mp h).elim (fun hm ↦ ⟨u, .inl ⟨rfl, hm⟩⟩)
      fun hm ↦ let ⟨x, hx⟩ := exists_inChain_fst_of_mem hm; ⟨x, .inr hx⟩
theorem exists_inChain_snd_of_mem {X : Type*} {u v : X} :
    ∀ {ms : List X} {m : X}, m ∈ ms → ∃ y : X, InChain u v ms m y
  | [], _, h => by cases h
  | _ :: ms, _, h => (List.mem_cons.mp h).elim (fun hm ↦ match ms with
      | [] => ⟨v, .inr ⟨hm, rfl⟩⟩ | b :: _ => ⟨b, .inr (.inl ⟨hm, rfl⟩)⟩)
      fun hm ↦ let ⟨y, hy⟩ := exists_inChain_snd_of_mem hm; ⟨y, .inr hy⟩
theorem InChain_reflTransGen_end {X : Type*} {u v : X} :
    ∀ {ms : List X} {x : X}, (x = u ∨ x ∈ ms) → ReflTransGen (InChain u v ms) x v
  | [], _, h => h.elim (fun hx ↦ hx ▸ ReflTransGen.single (by simp)) (fun hx ↦ by cases hx)
  | m :: ms, x, h => by
    have hr : ReflTransGen (InChain u v (m :: ms)) m v :=
      ReflTransGen.mono (fun _ _ ↦ .inr) m v (InChain_reflTransGen_end (.inl rfl))
    rcases h with rfl | hx
    · exact hr.head (by simp)
    · exact (List.mem_cons.mp hx).elim (· ▸ hr) fun hx' ↦
        ReflTransGen.mono (fun _ _ ↦ .inr) x v (InChain_reflTransGen_end (.inr hx'))
theorem InChain_reflTransGen_start {X : Type*} {u v : X} :
    ∀ {ms : List X} {y : X}, (y = v ∨ y ∈ ms) → ReflTransGen (InChain u v ms) u y
  | [], _, h => h.elim (fun hy ↦ hy ▸ ReflTransGen.single (by simp)) (fun hy ↦ by cases hy)
  | m :: ms, y, h => by
    have hs := ReflTransGen.single (r := InChain u v (m :: ms)) (.inl ⟨rfl, rfl⟩)
    rcases h with rfl | hy
    · exact hs.trans (ReflTransGen.mono (fun _ _ ↦ .inr) m _
        (InChain_reflTransGen_start (.inl rfl)))
    · exact (List.mem_cons.mp hy).elim (· ▸ hs) fun hy' ↦
        hs.trans (ReflTransGen.mono (fun _ _ ↦ .inr) m y (InChain_reflTransGen_start (.inr hy')))
theorem InChain_cases {X : Type*} {u v : X} : ∀ {ms : List X} {x y : X}, InChain u v ms x y →
    (ms = [] ∧ x = u ∧ y = v) ∨ (∃ m ms', ms = m :: ms' ∧ x = u ∧ y = m) ∨
    (∃ l₁ l₂ m₁ m₂, ms = l₁ ++ m₁ :: m₂ :: l₂ ∧ x = m₁ ∧ y = m₂) ∨
    (∃ l₁ m, ms = l₁ ++ [m] ∧ x = m ∧ y = v)
  | [], _, _, h => .inl ⟨rfl, h.1, h.2⟩
  | m :: ms, _, _, .inl ⟨hx, hy⟩ => .inr (.inl ⟨m, ms, rfl, hx, hy⟩)
  | m :: _, _, _, .inr h' => by
    rcases InChain_cases h' with ⟨hms, hx, hy⟩ | ⟨m₂, l₂, hms, hx, hy⟩ |
        ⟨l₁, l₂, m₁, m₂, hms, hx, hy⟩ | ⟨l₁, m', hms, hx, hy⟩
    exacts [.inr (.inr (.inr ⟨[], m, by simp [hms], hx, hy⟩)),
      .inr (.inr (.inl ⟨[], l₂, m, m₂, by simp [hms], hx, hy⟩)),
      .inr (.inr (.inl ⟨m :: l₁, l₂, m₁, m₂, by simp [hms], hx, hy⟩)),
      .inr (.inr (.inr ⟨m :: l₁, m', by simp [hms], hx, hy⟩))]
end ChainAdjacency
end MergeInfra

end Papers.arxiv_2609_04979
