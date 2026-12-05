module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nur Mohammad Sanfui, Supriyo Dutta,
   "Quantum State Routing and Perfect State Transfer on Signed Graphs under Environmental
   Noise", arXiv:2609.39890 (v1), https://arxiv.org/abs/2609.39890v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Papers.arxiv_2609_39890.StateTransfer

/-!
# Rooted Glued Signed Trees and Deterministic Quantum Routing

Construction of leaf-identified rooted glued signed trees, half-tree graph embeddings, the
copy-swap automorphism, and Perfect State Transfer between the two roots for uniform-depth rooted
signed trees with level-uniform alternating edge signs (`arXiv:2609.39890v1`, Section 4).

## Main declarations

- `Papers.arxiv_2609_39890.IsRootedLeaf`, `Papers.arxiv_2609_39890.GluedTreeVertex`,
  `Papers.arxiv_2609_39890.gluedLeftRoot`, `Papers.arxiv_2609_39890.gluedRightRoot`,
  `Papers.arxiv_2609_39890.gluedTree`, `Papers.arxiv_2609_39890.gluedSignedTree`,
  `Papers.arxiv_2609_39890.embedLeft`, `Papers.arxiv_2609_39890.embedRight`,
  `Papers.arxiv_2609_39890.gluedSwapIso`: leaf-identified glued signed tree carrier and
  involutive copy-swap automorphism.
- `Papers.arxiv_2609_39890.IsAlternatingUniformSignedTree`,
  `Papers.arxiv_2609_39890.gluedSignedTree_subtree_transfer`,
  `Papers.arxiv_2609_39890.gluedSignedTree_szegedyWalk_pow_two_mul_leftRoot`,
  `Papers.arxiv_2609_39890.gluedSignedTree_szegedyWalk_pow_two_mul_rightRoot`,
  `Papers.arxiv_2609_39890.gluedSignedTree_hasPST_roots`,
  `Papers.arxiv_2609_39890.gluedSignedTree_hasPST_roots_periodic`,
  `Papers.arxiv_2609_39890.gluedSignedTree_admitsPST_roots`,
  `Papers.arxiv_2609_39890.gluedSignedTree_admitsPST_of_alternating_levels`,
  `Papers.arxiv_2609_39890.gluedTree_dist_roots`: Perfect State Transfer between roots of
  alternating uniform glued signed trees.
- `Papers.arxiv_2609_39890.gluedTreeQuantumRouter`,
  `Papers.arxiv_2609_39890.gluedTreeQuantumRouter_forwardsWithPhase`,
  `Papers.arxiv_2609_39890.gluedTreeQuantumRouter_isDeterministic`: deterministic `QuantumRouter`
  realization.

## Source correspondence

Corresponds to `Glued_Tree.tex` (`arXiv:2609.39890v1`), Section 4:
- `Glued_Tree.tex:379–391` (Definition 3, rooted glued signed tree): `IsRootedLeaf`,
  `GluedTreeVertex`, `gluedTree`, `gluedSignedTree`, `embedLeft`, `embedRight`, `gluedSwapIso`.
- `Glued_Tree.tex:393–401` (Claim 1): `IsAlternatingUniformSignedTree`, `gluedTree_dist_roots`,
  `gluedSignedTree_hasPST_roots`, `gluedSignedTree_hasPST_roots_periodic`,
  `gluedSignedTree_admitsPST_roots`, `gluedSignedTree_admitsPST_of_alternating_levels`.
- `Glued_Tree.tex:844–855` (Glued-tree quantum router): `gluedTreeQuantumRouter`,
  `gluedTreeQuantumRouter_forwardsWithPhase`, `gluedTreeQuantumRouter_isDeterministic`.

## Formalization Notes

None in this module (see `Papers/arxiv_2609_39890/GluedTreeExamples.lean` for Section 4 numerical
observations).
-/

public section

noncomputable section

namespace Papers.arxiv_2609_39890

open Matrix SimpleGraph
open scoped InnerProductSpace

/-! ### Rooted Leaves and Leaf-Identified Glued Signed Trees -/

section GluedCarrier

variable {V : Type*}

/-- A vertex `v` of `(G, r)` is a rooted leaf if `v ≠ r` and `v` has a unique neighbor in `G`. -/
def IsRootedLeaf (G : SimpleGraph V) (r v : V) : Prop := v ≠ r ∧ G.IsTerminalVertex v

theorem isRootedLeaf_def (G : SimpleGraph V) (r v : V) :
    IsRootedLeaf G r v = (v ≠ r ∧ G.IsTerminalVertex v) := by rfl

@[simp] theorem isRootedLeaf_iff {G : SimpleGraph V} {r v : V} :
    IsRootedLeaf G r v ↔ v ≠ r ∧ G.IsTerminalVertex v := by rfl

theorem not_isRootedLeaf_root (G : SimpleGraph V) (r : V) : ¬ IsRootedLeaf G r r :=
  fun h ↦ h.1 rfl

/-- On a finite graph, `IsRootedLeaf G r v` holds iff `v ≠ r` and `G.degree v = 1`. -/
theorem isRootedLeaf_iff_degree_eq_one [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r v : V} : IsRootedLeaf G r v ↔ v ≠ r ∧ G.degree v = 1 := by
  classical
  rw [isRootedLeaf_iff, and_congr_right_iff]; intro _
  rw [isTerminalVertex_def, ← G.card_neighborFinset_eq_degree, Finset.card_eq_one]
  refine ⟨fun ⟨u, hu, huniq⟩ ↦ ⟨u, Finset.ext fun w ↦ ?_⟩, fun ⟨u, heq⟩ ↦ ?_⟩
  · rw [mem_neighborFinset, Finset.mem_singleton]
    exact ⟨fun hw ↦ huniq w hw, fun hw ↦ hw ▸ hu⟩
  · have hu : G.Adj v u := (mem_neighborFinset G v u).mp (heq ▸ Finset.mem_singleton_self u)
    exact ⟨u, hu, fun w hw ↦ Finset.mem_singleton.mp (heq ▸ (mem_neighborFinset G v w).mpr hw)⟩

/-- Decidability of `IsRootedLeaf G r` on finite graphs. -/
instance instDecidablePredIsRootedLeaf [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : V) : DecidablePred (IsRootedLeaf G r) :=
  fun v ↦ decidable_of_iff (v ≠ r ∧ G.degree v = 1) isRootedLeaf_iff_degree_eq_one.symm

theorem not_isChild_of_isRootedLeaf {G : SimpleGraph V} (hT : G.IsTree) {r l w : V}
    (hl : IsRootedLeaf G r l) : ¬ hT.IsChild r l w := by
  intro hc
  have hpar := hT.isChild_treeParent hl.1
  rcases hl.2 with ⟨u, _, huniq⟩
  have h1 := hc.vertexLength_eq; have h2 := hpar.vertexLength_eq
  rw [huniq w hc.adj, ← huniq (hT.treeParent r l) hpar.adj.symm] at h1; omega

theorem isRootedLeaf_iff_children_eq_empty {G : SimpleGraph V} (hT : G.IsTree) {r v : V} :
    IsRootedLeaf G r v ↔ v ≠ r ∧ hT.children r v = ∅ := by
  rw [isRootedLeaf_iff]
  refine and_congr_right fun hv ↦ ⟨fun hterm ↦ ?_, fun hemp ↦ ?_⟩
  · ext w; simpa using not_isChild_of_isRootedLeaf hT ⟨hv, hterm⟩
  · have hpar := hT.isChild_treeParent hv
    refine ⟨hT.treeParent r v, hpar.adj.symm, fun w hw ↦ ?_⟩
    rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hw with hchild | hup
    · exact False.elim (Set.eq_empty_iff_forall_notMem.mp hemp w hchild)
    · exact hup.unique_parent hpar

theorem not_isRootedLeaf_treeParent {G : SimpleGraph V} (hT : G.IsTree) {r l : V}
    (hl : IsRootedLeaf G r l) : ¬ IsRootedLeaf G r (hT.treeParent r l) :=
  fun hp ↦ not_isChild_of_isRootedLeaf hT hp (hT.isChild_treeParent hl.1)

/-- Vertex carrier of the rooted glued tree obtained by identifying rooted leaves across two copies
of `(G, r)`. -/
abbrev GluedTreeVertex (G : SimpleGraph V) (r : V) : Type _ :=
  {v : V // ¬ IsRootedLeaf G r v} ⊕ V

/-- Left root `r₁` of `GluedTreeVertex G r`. -/
def gluedLeftRoot (G : SimpleGraph V) (r : V) : GluedTreeVertex G r :=
  Sum.inl ⟨r, not_isRootedLeaf_root G r⟩

theorem gluedLeftRoot_def (G : SimpleGraph V) (r : V) :
    gluedLeftRoot G r = Sum.inl ⟨r, not_isRootedLeaf_root G r⟩ := by rfl

/-- Right root `r₂` of `GluedTreeVertex G r`. -/
def gluedRightRoot (G : SimpleGraph V) (r : V) : GluedTreeVertex G r := Sum.inr r

theorem gluedRightRoot_def (G : SimpleGraph V) (r : V) : gluedRightRoot G r = Sum.inr r := by rfl

theorem gluedLeftRoot_ne_gluedRightRoot (G : SimpleGraph V) (r : V) :
    gluedLeftRoot G r ≠ gluedRightRoot G r := by simp [gluedLeftRoot_def, gluedRightRoot_def]

/-- Canonical projection folding both halves of `GluedTreeVertex G r` onto `V`. -/
def gluedProj {G : SimpleGraph V} {r : V} : GluedTreeVertex G r → V
  | .inl u => u.1
  | .inr v => v

@[simp] theorem gluedProj_inl {G : SimpleGraph V} {r : V} (u : {v : V // ¬ IsRootedLeaf G r v}) :
    gluedProj (G := G) (r := r) (.inl u) = u.1 := by rfl

@[simp] theorem gluedProj_inr {G : SimpleGraph V} {r : V} (v : V) :
    gluedProj (G := G) (r := r) (.inr v) = v := by rfl

@[simp] theorem gluedProj_leftRoot (G : SimpleGraph V) (r : V) :
    gluedProj (gluedLeftRoot G r) = r := by rfl

@[simp] theorem gluedProj_rightRoot (G : SimpleGraph V) (r : V) :
    gluedProj (gluedRightRoot G r) = r := by rfl

/-- Membership of `x : GluedTreeVertex G r` in the left copy of `G` as vertex `v : V`. -/
def InLeftTree {G : SimpleGraph V} {r : V} : GluedTreeVertex G r → V → Prop
  | .inl u, v => u.1 = v
  | .inr w, v => IsRootedLeaf G r w ∧ w = v

@[simp] theorem inLeftTree_inl {G : SimpleGraph V} {r : V}
    (u : {v : V // ¬ IsRootedLeaf G r v}) (v : V) : InLeftTree (.inl u) v ↔ u.1 = v := by rfl

@[simp] theorem inLeftTree_inr {G : SimpleGraph V} {r : V} (w v : V) :
    InLeftTree (G := G) (r := r) (.inr w) v ↔ IsRootedLeaf G r w ∧ w = v := by rfl

/-- Membership of `x : GluedTreeVertex G r` in the right copy of `G` as vertex `v : V`. -/
def InRightTree {G : SimpleGraph V} {r : V} : GluedTreeVertex G r → V → Prop
  | .inl _, _ => False
  | .inr w, v => w = v

@[simp] theorem inRightTree_inl {G : SimpleGraph V} {r : V}
    (u : {v : V // ¬ IsRootedLeaf G r v}) (v : V) : InRightTree (.inl u) v ↔ False := by rfl

@[simp] theorem inRightTree_inr {G : SimpleGraph V} {r : V} (w v : V) :
    InRightTree (G := G) (r := r) (.inr w) v ↔ w = v := by rfl

private theorem inLeftTree_gluedProj_eq {G : SimpleGraph V} {r : V} {x : GluedTreeVertex G r}
    {v : V} (hx : InLeftTree x v) : gluedProj x = v := by cases x <;> [exact hx; exact hx.2]

private theorem inRightTree_gluedProj_eq {G : SimpleGraph V} {r : V} {x : GluedTreeVertex G r}
    {v : V} (hx : InRightTree x v) : gluedProj x = v := by
  cases x <;> [exact False.elim hx; exact hx]

/-- Rooted glued graph obtained by leaf identification of two copies of `(G, r)`. -/
def gluedTree (G : SimpleGraph V) (r : V) : SimpleGraph (GluedTreeVertex G r) where
  Adj x y :=
    (∃ u v, InLeftTree x u ∧ InLeftTree y v ∧ G.Adj u v) ∨
      (∃ u v, InRightTree x u ∧ InRightTree y v ∧ G.Adj u v)
  symm := ⟨fun _ _ h ↦ h.imp
    (fun ⟨u, v, hx, hy, hadj⟩ ↦ ⟨v, u, hy, hx, hadj.symm⟩)
    (fun ⟨u, v, hx, hy, hadj⟩ ↦ ⟨v, u, hy, hx, hadj.symm⟩)⟩
  loopless := ⟨fun x h ↦ by
    rcases h with ⟨u, v, hx, hy, hadj⟩ | ⟨u, v, hx, hy, hadj⟩
    · rw [← inLeftTree_gluedProj_eq hx, ← inLeftTree_gluedProj_eq hy] at hadj
      exact G.loopless.irrefl _ hadj
    · rw [← inRightTree_gluedProj_eq hx, ← inRightTree_gluedProj_eq hy] at hadj
      exact G.loopless.irrefl _ hadj⟩

theorem gluedTree_adj_def (G : SimpleGraph V) (r : V) (x y : GluedTreeVertex G r) :
    (gluedTree G r).Adj x y ↔
      (∃ u v, InLeftTree x u ∧ InLeftTree y v ∧ G.Adj u v) ∨
        (∃ u v, InRightTree x u ∧ InRightTree y v ∧ G.Adj u v) := by rfl

theorem gluedTree_adj_iff_gluedProj {G : SimpleGraph V} {r : V} (x y : GluedTreeVertex G r) :
    (gluedTree G r).Adj x y ↔
      ((InLeftTree x (gluedProj x) ∧ InLeftTree y (gluedProj y)) ∨
        (InRightTree x (gluedProj x) ∧ InRightTree y (gluedProj y))) ∧
      G.Adj (gluedProj x) (gluedProj y) := by
  rw [gluedTree_adj_def]
  refine ⟨?_, fun ⟨h, hadj⟩ ↦ h.elim (fun ⟨hx, hy⟩ ↦ Or.inl ⟨_, _, hx, hy, hadj⟩)
    (fun ⟨hx, hy⟩ ↦ Or.inr ⟨_, _, hx, hy, hadj⟩)⟩
  rintro (⟨u, v, hx, hy, hadj⟩ | ⟨u, v, hx, hy, hadj⟩)
  · have hux := inLeftTree_gluedProj_eq hx; have hvy := inLeftTree_gluedProj_eq hy
    subst hux; subst hvy; exact ⟨Or.inl ⟨hx, hy⟩, hadj⟩
  · have hux := inRightTree_gluedProj_eq hx; have hvy := inRightTree_gluedProj_eq hy
    subst hux; subst hvy; exact ⟨Or.inr ⟨hx, hy⟩, hadj⟩

/-- `gluedProj` as a graph homomorphism `gluedTree G r →g G`. -/
def gluedProjHom (G : SimpleGraph V) (r : V) : gluedTree G r →g G where
  toFun := gluedProj
  map_rel' h := (gluedTree_adj_iff_gluedProj _ _).mp h |>.2

@[simp] theorem gluedProjHom_apply (G : SimpleGraph V) (r : V) (x : GluedTreeVertex G r) :
    gluedProjHom G r x = gluedProj x := by rfl

/-- Decidability of adjacency in `gluedTree G r` on finite graphs. -/
instance instDecidableRelGluedTreeAdj [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : V) : DecidableRel (gluedTree G r).Adj := fun x y ↦ by
  let _ : ∀ z : GluedTreeVertex G r, Decidable (InLeftTree z (gluedProj z)) := fun
    | .inl _ => isTrue (by simp)
    | .inr w => decidable_of_iff (IsRootedLeaf G r w)
        (by simp only [gluedProj_inr, inLeftTree_inr, and_true])
  let _ : ∀ z : GluedTreeVertex G r, Decidable (InRightTree z (gluedProj z)) := fun
    | .inl _ => isFalse (by simp)
    | .inr _ => isTrue (by simp)
  exact decidable_of_iff _ (gluedTree_adj_iff_gluedProj x y).symm

/-- Rooted glued signed graph obtained by leaf identification of two copies of `(S, r)`. -/
def gluedSignedTree (S : SignedSimpleGraph V) (r : V) :
    SignedSimpleGraph (GluedTreeVertex S.graph r) where
  graph := gluedTree S.graph r
  sign e := S.sign (e.map gluedProj)

theorem gluedSignedTree_def (S : SignedSimpleGraph V) (r : V) :
    gluedSignedTree S r = ⟨gluedTree S.graph r, fun e ↦ S.sign (e.map gluedProj)⟩ := by rfl

@[simp] theorem gluedSignedTree_graph (S : SignedSimpleGraph V) (r : V) :
    (gluedSignedTree S r).graph = gluedTree S.graph r := by rfl

@[simp] theorem gluedSignedTree_sign (S : SignedSimpleGraph V) (r : V)
    (e : Sym2 (GluedTreeVertex S.graph r)) :
    (gluedSignedTree S r).sign e = S.sign (e.map gluedProj) := by rfl

/-- Decidability of adjacency in `(gluedSignedTree S r).graph`. -/
instance instDecidableRelGluedSignedTreeAdj [Fintype V] [DecidableEq V] (S : SignedSimpleGraph V)
    [DecidableRel S.graph.Adj] (r : V) : DecidableRel (gluedSignedTree S r).graph.Adj :=
  fun x y ↦ decidable_of_iff ((gluedTree S.graph r).Adj x y) (by rw [gluedSignedTree_graph])

/-- Graph embedding of the right copy of `G` into `gluedTree G r`. -/
def embedRight (G : SimpleGraph V) (r : V) : G ↪g gluedTree G r where
  toFun := Sum.inr
  inj' := Sum.inr_injective
  map_rel_iff' := by simp [gluedTree_adj_iff_gluedProj]

@[simp] theorem embedRight_apply (G : SimpleGraph V) (r v : V) :
    embedRight G r v = Sum.inr v := by rfl

theorem embedRight_root (G : SimpleGraph V) (r : V) :
    embedRight G r r = gluedRightRoot G r := by rfl

theorem gluedProj_embedRight (G : SimpleGraph V) (r v : V) :
    gluedProj (embedRight G r v) = v := by rfl

/-- Graph embedding of the left copy of `G` into `gluedTree G r`, identifying rooted leaves with
their right-copy counterparts. -/
def embedLeft (G : SimpleGraph V) (r : V) [DecidablePred (IsRootedLeaf G r)] :
    G ↪g gluedTree G r :=
  let f : V → GluedTreeVertex G r := fun v ↦
    if hv : IsRootedLeaf G r v then Sum.inr v else Sum.inl ⟨v, hv⟩
  have hp : ∀ v, gluedProj (f v) = v := fun v ↦ by dsimp [f]; split_ifs <;> simp
  have hL : ∀ v, InLeftTree (f v) v := fun v ↦ by
    dsimp [f]; split_ifs with hv
    · exact (inLeftTree_inr v v).mpr ⟨hv, rfl⟩
    · exact (inLeftTree_inl ⟨v, hv⟩ v).mpr rfl
  { toFun := f
    inj' := Function.LeftInverse.injective hp
    map_rel_iff' {u v} := by
      change (gluedTree G r).Adj (f u) (f v) ↔ G.Adj u v
      rw [gluedTree_adj_iff_gluedProj, hp u, hp v]
      exact ⟨fun h ↦ h.2, fun hadj ↦ ⟨Or.inl ⟨hL u, hL v⟩, hadj⟩⟩ }

theorem embedLeft_apply (G : SimpleGraph V) (r : V) [DecidablePred (IsRootedLeaf G r)] (v : V) :
    embedLeft G r v = if hv : IsRootedLeaf G r v then Sum.inr v else Sum.inl ⟨v, hv⟩ := by rfl

@[simp] theorem gluedProj_embedLeft (G : SimpleGraph V) (r : V) [DecidablePred (IsRootedLeaf G r)]
    (v : V) : gluedProj (embedLeft G r v) = v := by rw [embedLeft_apply]; split_ifs <;> simp

@[simp] theorem embedLeft_root (G : SimpleGraph V) (r : V) [DecidablePred (IsRootedLeaf G r)] :
    embedLeft G r r = gluedLeftRoot G r := by
  have hnr := not_isRootedLeaf_root G r
  simp only [embedLeft_apply, hnr, ↓reduceDIte, gluedLeftRoot_def]

theorem embedLeft_eq_embedRight_of_isRootedLeaf {G : SimpleGraph V} {r : V}
    [DecidablePred (IsRootedLeaf G r)] {v : V} (hv : IsRootedLeaf G r v) :
    embedLeft G r v = embedRight G r v := by
  simp only [embedLeft_apply, hv, ↓reduceDIte, embedRight_apply]

theorem embedLeft_of_not_isRootedLeaf {G : SimpleGraph V} {r : V}
    [DecidablePred (IsRootedLeaf G r)] {v : V} (hv : ¬ IsRootedLeaf G r v) :
    embedLeft G r v = Sum.inl ⟨v, hv⟩ := by simp only [embedLeft_apply, hv, ↓reduceDIte]

theorem gluedSignedTree_sign_embedLeft (S : SignedSimpleGraph V) (r : V)
    [DecidablePred (IsRootedLeaf S.graph r)] (u v : V) :
    (gluedSignedTree S r).sign s(embedLeft S.graph r u, embedLeft S.graph r v) =
      S.sign s(u, v) := by simp

theorem gluedSignedTree_sign_embedRight (S : SignedSimpleGraph V) (r : V) (u v : V) :
    (gluedSignedTree S r).sign s(embedRight S.graph r u, embedRight S.graph r v) =
      S.sign s(u, v) := by simp

/-- Involutive map swapping left and right copies of `(G, r)` while fixing shared rooted leaves. -/
def gluedSwap (G : SimpleGraph V) (r : V) [DecidablePred (IsRootedLeaf G r)] :
    GluedTreeVertex G r → GluedTreeVertex G r
  | .inl u => .inr u.1
  | .inr v => embedLeft G r v

@[simp] theorem gluedSwap_leftRoot (G : SimpleGraph V) (r : V)
    [DecidablePred (IsRootedLeaf G r)] :
    gluedSwap G r (gluedLeftRoot G r) = gluedRightRoot G r := by rfl

@[simp] theorem gluedSwap_rightRoot (G : SimpleGraph V) (r : V)
    [DecidablePred (IsRootedLeaf G r)] :
    gluedSwap G r (gluedRightRoot G r) = gluedLeftRoot G r := by
  simp [gluedSwap, gluedRightRoot_def]

@[simp] theorem gluedSwap_gluedSwap (G : SimpleGraph V) (r : V) [DecidablePred (IsRootedLeaf G r)]
    (x : GluedTreeVertex G r) : gluedSwap G r (gluedSwap G r x) = x := by
  cases x with
  | inl u => simp only [gluedSwap, embedLeft_of_not_isRootedLeaf u.2]
  | inr v =>
    by_cases hv : IsRootedLeaf G r v
    · simp only [gluedSwap, embedLeft_eq_embedRight_of_isRootedLeaf hv, embedRight_apply]
    · simp only [gluedSwap, embedLeft_of_not_isRootedLeaf hv]

@[simp] theorem gluedProj_gluedSwap (G : SimpleGraph V) (r : V) [DecidablePred (IsRootedLeaf G r)]
    (x : GluedTreeVertex G r) : gluedProj (gluedSwap G r x) = gluedProj x := by
  cases x <;> simp [gluedSwap]

private theorem inLeftTree_gluedSwap_iff {G : SimpleGraph V} {r : V}
    [DecidablePred (IsRootedLeaf G r)] (x : GluedTreeVertex G r) (v : V) :
    InLeftTree (gluedSwap G r x) v ↔ InRightTree x v := by
  cases x with
  | inl u => simp only [gluedSwap, inLeftTree_inr, u.2, false_and, inRightTree_inl]
  | inr w =>
    by_cases hw : IsRootedLeaf G r w
    · simp only [gluedSwap, embedLeft_eq_embedRight_of_isRootedLeaf hw, embedRight_apply,
        inLeftTree_inr, hw, true_and, inRightTree_inr]
    · simp only [gluedSwap, embedLeft_of_not_isRootedLeaf hw, inLeftTree_inl, inRightTree_inr]

/-- Copy-swap graph automorphism of `gluedTree G r` exchanging left and right trees. -/
def gluedSwapIso (G : SimpleGraph V) (r : V) [DecidablePred (IsRootedLeaf G r)] :
    gluedTree G r ≃g gluedTree G r where
  toFun := gluedSwap G r
  invFun := gluedSwap G r
  left_inv := gluedSwap_gluedSwap G r
  right_inv := gluedSwap_gluedSwap G r
  map_rel_iff' {x y} := by
    have hR : ∀ z w, InRightTree (gluedSwap G r z) w ↔ InLeftTree z w := fun z w ↦ by
      rw [← inLeftTree_gluedSwap_iff, gluedSwap_gluedSwap]
    change (gluedTree G r).Adj (gluedSwap G r x) (gluedSwap G r y) ↔ (gluedTree G r).Adj x y
    rw [gluedTree_adj_iff_gluedProj, gluedTree_adj_iff_gluedProj]
    simp only [gluedProj_gluedSwap, inLeftTree_gluedSwap_iff, hR, or_comm]

@[simp] theorem gluedSwapIso_apply (G : SimpleGraph V) (r : V) [DecidablePred (IsRootedLeaf G r)]
    (x : GluedTreeVertex G r) : gluedSwapIso G r x = gluedSwap G r x := by rfl

theorem gluedSwapIso_leftRoot (G : SimpleGraph V) (r : V)
    [DecidablePred (IsRootedLeaf G r)] :
    gluedSwapIso G r (gluedLeftRoot G r) = gluedRightRoot G r := by rfl

theorem gluedSwapIso_rightRoot (G : SimpleGraph V) (r : V)
    [DecidablePred (IsRootedLeaf G r)] :
    gluedSwapIso G r (gluedRightRoot G r) = gluedLeftRoot G r := by
  simp [gluedSwapIso_apply]

theorem gluedSignedTree_sign_gluedSwapIso (S : SignedSimpleGraph V) (r : V)
    [DecidablePred (IsRootedLeaf S.graph r)] (x y : GluedTreeVertex S.graph r) :
    (gluedSignedTree S r).sign s(gluedSwapIso S.graph r x, gluedSwapIso S.graph r y) =
      (gluedSignedTree S r).sign s(x, y) := by simp

end GluedCarrier

/-! ### Sign-Preserving Isomorphism Equivariance and Localized Coin Reflection -/

section SignedIsoAndCoin

/-- Dart equivalence induced by a graph isomorphism `φ : G₁ ≃g G₂`. -/
def isoDartEquiv {W₁ W₂ : Type*} {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂} (φ : G₁ ≃g G₂) :
    G₁.Dart ≃ G₂.Dart where
  toFun e := ⟨(φ e.fst, φ e.snd), φ.map_adj_iff.mpr e.adj⟩
  invFun f := ⟨(φ.symm f.fst, φ.symm f.snd), φ.symm.map_adj_iff.mpr f.adj⟩
  left_inv e := by ext : 1; exact Prod.ext (φ.symm_apply_apply _) (φ.symm_apply_apply _)
  right_inv f := by ext : 1; exact Prod.ext (φ.apply_symm_apply _) (φ.apply_symm_apply _)

@[simp] theorem isoDartEquiv_fst {W₁ W₂ : Type*} {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂}
    (φ : G₁ ≃g G₂) (e : G₁.Dart) : (isoDartEquiv φ e).fst = φ e.fst := by rfl

@[simp] theorem isoDartEquiv_snd {W₁ W₂ : Type*} {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂}
    (φ : G₁ ≃g G₂) (e : G₁.Dart) : (isoDartEquiv φ e).snd = φ e.snd := by rfl

@[simp] theorem isoDartEquiv_symm_dart {W₁ W₂ : Type*} {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂}
    (φ : G₁ ≃g G₂) (e : G₁.Dart) : (isoDartEquiv φ e).symm = isoDartEquiv φ e.symm := by rfl

/-- Sign-preserving graph isomorphisms intertwine `szegedyWalk` powers. -/
theorem szegedyWalk_pow_mulVec_comp_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] {S₁ : SignedSimpleGraph V₁} {S₂ : SignedSimpleGraph V₂}
    [DecidableRel S₁.graph.Adj] [DecidableRel S₂.graph.Adj] (φ : S₁.graph ≃g S₂.graph)
    (hsign : ∀ u v : V₁, S₁.graph.Adj u v → S₂.sign s(φ u, φ v) = S₁.sign s(u, v))
    (α : ℝ) (t : ℕ) (ψ : S₁.graph.Dart → ℂ) (f : S₁.graph.Dart) :
    ((S₂.szegedyWalk α ^ t).mulVec (ψ ∘ (isoDartEquiv φ).symm)) (isoDartEquiv φ f) =
      ((S₁.szegedyWalk α ^ t).mulVec ψ) f := by
  have hdeg_s : ∀ (u : V₁) (s : Graph.Sign),
      (Finset.univ.filter fun w ↦ S₂.graph.Adj (φ u) w ∧ S₂.sign s(φ u, w) = s).card =
        (Finset.univ.filter fun v ↦ S₁.graph.Adj u v ∧ S₁.sign s(u, v) = s).card := fun u s ↦
    (Finset.card_bij (fun v _ ↦ φ v)
      (fun v hv ↦ by
        obtain ⟨ha, hs⟩ := (Finset.mem_filter.mp hv).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, φ.map_adj_iff.mpr ha,
          (hsign u v ha).trans hs⟩)
      (fun _ _ _ _ h ↦ φ.injective h)
      (fun w hw ↦ by
        obtain ⟨ha, hs⟩ := (Finset.mem_filter.mp hw).2
        have ha' : S₁.graph.Adj u (φ.symm w) := φ.map_adj_iff.mp (by simpa using ha)
        exact ⟨φ.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha',
          (hsign u _ ha').symm.trans (by simpa using hs)⟩, φ.apply_symm_apply w⟩)).symm
  have hprob : ∀ e : S₁.graph.Dart, S₂.arcProb α (isoDartEquiv φ e) = S₁.arcProb α e := fun e ↦ by
    rcases e with ⟨⟨u, v⟩, hadj⟩
    simp only [SignedSimpleGraph.arcProb_def, isoDartEquiv_fst,
      S₂.negOutDeg_eq_card_filter, S₁.negOutDeg_eq_card_filter,
      S₂.posOutDeg_eq_card_filter, S₁.posOutDeg_eq_card_filter, hdeg_s,
      SignedSimpleGraph.dartSign_def]
    rw [show (isoDartEquiv φ ⟨(u, v), hadj⟩).edge = s(φ u, φ v) from rfl, hsign u v hadj]; rfl
  have hU : ∀ g e : S₁.graph.Dart,
      S₂.szegedyWalk α (isoDartEquiv φ g) (isoDartEquiv φ e) = S₁.szegedyWalk α g e := fun g e ↦ by
    rw [S₂.szegedyWalk_apply, S₁.szegedyWalk_apply]
    simp only [isoDartEquiv_snd, isoDartEquiv_fst, φ.injective.eq_iff, isoDartEquiv_symm_dart,
      (isoDartEquiv φ).injective.eq_iff, hprob]
  induction t generalizing ψ f with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, pow_succ, ← Matrix.mulVec_mulVec]
    have hstep : (S₂.szegedyWalk α).mulVec (ψ ∘ (isoDartEquiv φ).symm) =
        ((S₁.szegedyWalk α).mulVec ψ) ∘ (isoDartEquiv φ).symm := by
      ext g'; obtain ⟨g, rfl⟩ := (isoDartEquiv φ).surjective g'
      simp only [Function.comp_apply, Equiv.symm_apply_apply, Matrix.mulVec, dotProduct,
        ← (isoDartEquiv φ).sum_comp]
      exact Finset.sum_congr rfl fun e _ ↦ by simp [hU g e]
    rw [hstep, ih]

theorem vertexState_comp_isoDartEquiv_symm {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] {S₁ : SignedSimpleGraph V₁} {S₂ : SignedSimpleGraph V₂}
    [DecidableRel S₁.graph.Adj] [DecidableRel S₂.graph.Adj] (φ : S₁.graph ≃g S₂.graph) (u : V₁) :
    S₁.vertexState u ∘ (isoDartEquiv φ).symm = S₂.vertexState (φ u) := by
  have hdeg : S₂.graph.degree (φ u) = S₁.graph.degree u := by
    rw [← S₂.graph.card_neighborFinset_eq_degree, ← S₁.graph.card_neighborFinset_eq_degree]
    exact (Finset.card_bij (fun v _ ↦ φ v)
      (fun v hv ↦ (mem_neighborFinset _ _ _).mpr
        (φ.map_adj_iff.mpr ((mem_neighborFinset _ _ _).mp hv)))
      (fun _ _ _ _ h ↦ φ.injective h)
      (fun w hw ↦ ⟨φ.symm w, (mem_neighborFinset _ _ _).mpr
        (φ.map_adj_iff.mp (by simpa using (mem_neighborFinset _ _ _).mp hw)),
        φ.apply_symm_apply w⟩)).symm
  ext g'; obtain ⟨g, rfl⟩ := (isoDartEquiv φ).surjective g'
  simp [SignedSimpleGraph.vertexState_apply, isoDartEquiv_fst, φ.injective.eq_iff, hdeg]

/-- Action of `S₀.shiftMatrix` on a single dart basis state `Pi.single e 1`. -/
theorem SignedSimpleGraph.shiftMatrix_mulVec_single {W : Type*} [Fintype W] [DecidableEq W]
    (S₀ : SignedSimpleGraph W) [DecidableRel S₀.graph.Adj] (e : S₀.graph.Dart) :
    S₀.shiftMatrix.mulVec (Pi.single e 1) = Pi.single e.symm 1 := by
  ext f; rw [Matrix.mulVec_single_one, Matrix.col_apply, S₀.shiftMatrix_apply, Pi.single_apply]

/-- Localized Householder reflection formula: on any vector `ψ` supported on outgoing arcs of `x`,
`(S₀.coinMatrix α).mulVec ψ = (2 * ⟨a_x | ψ⟩) • a_x - ψ`. -/
theorem SignedSimpleGraph.coinMatrix_mulVec_of_support {W : Type*} [Fintype W] [DecidableEq W]
    (S₀ : SignedSimpleGraph W) [DecidableRel S₀.graph.Adj] (α : ℝ) (x : W)
    {ψ : S₀.graph.Dart → ℂ} (hsupp : ∀ e : S₀.graph.Dart, e.fst ≠ x → ψ e = 0) :
    (S₀.coinMatrix α).mulVec ψ = ((2 : ℂ) * (star (S₀.incidenceVec α x) ⬝ᵥ ψ)) •
      S₀.incidenceVec α x - ψ := by
  ext f
  simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply]
  by_cases hfx : f.fst = x
  · have hterm : ∀ e : S₀.graph.Dart, S₀.coinMatrix α f e * ψ e =
        (2 : ℂ) * S₀.incidenceVec α x f * (star (S₀.incidenceVec α x e) * ψ e) -
          if f = e then ψ e else 0 := fun e ↦ by
      rw [S₀.coinMatrix_apply_eq]
      by_cases hex : e.fst = x
      · have hfe : f.fst = e.fst := hfx.trans hex.symm
        simp only [hfe, hex, S₀.incidenceVec_apply, ↓reduceIte, Complex.star_def,
          Complex.conj_ofReal]
        by_cases h : f = e <;> simp [h] <;> ring
      · simp only [hfx.trans_ne (Ne.symm hex), hsupp e hex, S₀.incidenceVec_apply, hex, ↓reduceIte,
          star_zero, mul_zero, sub_zero, ite_self]
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [Finset.sum_ite_eq Finset.univ f]
    simp only [Finset.mem_univ, ↓reduceIte]; ring
  · have h0 : ∀ e : S₀.graph.Dart, S₀.coinMatrix α f e * ψ e = 0 := fun e ↦ by
      by_cases hex : e.fst = x
      · rw [S₀.coinMatrix_apply_eq]; simp only [hex ▸ hfx, ↓reduceIte, zero_mul]
      · simp [hsupp e hex]
    rw [Finset.sum_eq_zero fun e _ ↦ h0 e]
    simp [hfx, hsupp f hfx]

end SignedIsoAndCoin

/-! ### Neighborhood Structure and Uniform-Depth Level-Alternating Trees -/

section GluedTreeNeighbors

variable {V : Type*} {G : SimpleGraph V} {r : V}

theorem gluedTree_adj_inl_iff [DecidablePred (IsRootedLeaf G r)]
    (u : {v : V // ¬ IsRootedLeaf G r v}) (y : GluedTreeVertex G r) :
    (gluedTree G r).Adj (.inl u) y ↔ ∃ v : V, G.Adj u.1 v ∧ y = embedLeft G r v := by
  rw [gluedTree_adj_iff_gluedProj]
  cases y with
  | inl w =>
    simp only [gluedProj_inl, inLeftTree_inl, inRightTree_inl, and_self, or_false, true_and]
    refine ⟨fun hadj ↦ ⟨w.1, hadj, (embedLeft_of_not_isRootedLeaf w.2).symm⟩, ?_⟩
    rintro ⟨v, hadj, heq⟩
    by_cases hv : IsRootedLeaf G r v
    · rw [embedLeft_eq_embedRight_of_isRootedLeaf hv] at heq; exact False.elim (Sum.inl_ne_inr heq)
    · rw [embedLeft_of_not_isRootedLeaf hv, Sum.inl.injEq, Subtype.ext_iff] at heq
      exact heq ▸ hadj
  | inr w =>
    simp only [gluedProj_inl, gluedProj_inr, inLeftTree_inl, inLeftTree_inr, and_true, true_and,
      inRightTree_inl, false_and, or_false]
    refine ⟨fun ⟨hw, hadj⟩ ↦ ⟨w, hadj, (embedLeft_eq_embedRight_of_isRootedLeaf hw).symm⟩, ?_⟩
    rintro ⟨v, hadj, heq⟩
    by_cases hv : IsRootedLeaf G r v
    · rw [embedLeft_eq_embedRight_of_isRootedLeaf hv, embedRight_apply, Sum.inr.injEq] at heq
      exact heq ▸ ⟨hv, hadj⟩
    · rw [embedLeft_of_not_isRootedLeaf hv] at heq; exact False.elim (Sum.inr_ne_inl heq)

theorem gluedTree_adj_inr_of_not_isRootedLeaf {u : V} (hu : ¬ IsRootedLeaf G r u)
    (y : GluedTreeVertex G r) :
    (gluedTree G r).Adj (.inr u) y ↔ ∃ v : V, G.Adj u v ∧ y = embedRight G r v := by
  rw [gluedTree_adj_iff_gluedProj]
  cases y with
  | inl _ =>
    simp only [gluedProj_inr, inLeftTree_inr, hu, false_and, inRightTree_inl, and_false, or_self,
      embedRight_apply, false_iff]
    rintro ⟨_, _, h⟩; exact Sum.inl_ne_inr h
  | inr w =>
    simp only [gluedProj_inr, inLeftTree_inr, hu, false_and, inRightTree_inr, and_self, or_true,
      true_and, embedRight_apply, Sum.inr.injEq]
    exact ⟨fun hadj ↦ ⟨w, hadj, rfl⟩, fun ⟨_, hadj, hw⟩ ↦ hw ▸ hadj⟩

theorem gluedTree_neighborSet_inr_of_isRootedLeaf [DecidablePred (IsRootedLeaf G r)]
    (hT : G.IsTree) {l : V} (hl : IsRootedLeaf G r l) :
    (gluedTree G r).neighborSet (.inr l) =
      {embedLeft G r (hT.treeParent r l), embedRight G r (hT.treeParent r l)} := by
  set p := hT.treeParent r l
  have hadj_lp : G.Adj l p := (hT.adj_treeParent hl.1).symm
  rcases hl.2 with ⟨u₀, _, huniq⟩
  have hpu₀ : p = u₀ := huniq p hadj_lp
  ext y
  rw [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff, gluedTree_adj_iff_gluedProj,
    embedLeft_of_not_isRootedLeaf (not_isRootedLeaf_treeParent hT hl), embedRight_apply]
  cases y with
  | inl w =>
    simp only [gluedProj_inr, gluedProj_inl, inLeftTree_inr, hl, and_self, inLeftTree_inl,
      inRightTree_inr, inRightTree_inl, or_false, true_and, Sum.inl.injEq, Subtype.ext_iff,
      Sum.inl_ne_inr]
    exact ⟨fun hw ↦ (huniq w.1 hw).trans hpu₀.symm, fun hw ↦ hw ▸ hadj_lp⟩
  | inr w =>
    simp only [gluedProj_inr, inLeftTree_inr, hl, and_self, inRightTree_inr, true_and, or_true,
      Sum.inr_ne_inl, Sum.inr.injEq, false_or]
    exact ⟨fun hw ↦ (huniq w hw).trans hpu₀.symm, fun hw ↦ hw ▸ hadj_lp⟩

/-- Every shared rooted leaf `.inr l` in the glued tree of a finite tree has degree `2`. -/
theorem gluedTree_degree_inr_of_isRootedLeaf [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hT : G.IsTree) {l : V} (hl : IsRootedLeaf G r l) :
    (gluedTree G r).degree (.inr l) = 2 := by
  have hne : embedLeft G r (hT.treeParent r l) ≠ embedRight G r (hT.treeParent r l) := by
    rw [embedLeft_of_not_isRootedLeaf (not_isRootedLeaf_treeParent hT hl), embedRight_apply]
    exact Sum.inl_ne_inr
  have hfin : (gluedTree G r).neighborFinset (.inr l) =
      {embedLeft G r (hT.treeParent r l), embedRight G r (hT.treeParent r l)} := by
    ext y
    rw [mem_neighborFinset, ← mem_neighborSet, gluedTree_neighborSet_inr_of_isRootedLeaf hT hl]
    simp
  rw [← (gluedTree G r).card_neighborFinset_eq_degree, hfin, Finset.card_pair hne]

end GluedTreeNeighbors

/-- Rooted signed tree `(S, r)` of positive leaf depth `d` in which all rooted leaves lie at
distance `d` from `r`, edges at each child depth `k` share a common sign `levelSign k`, and
consecutive levels alternate sign. -/
structure IsAlternatingUniformSignedTree {V : Type*} (S : SignedSimpleGraph V) (r : V) (d : ℕ)
    (levelSign : ℕ → Graph.Sign) : Prop where
  /-- The underlying graph `S.graph` is a tree. -/
  isTree : S.graph.IsTree
  /-- Positive root-to-leaf depth `0 < d`. -/
  depth_pos : 0 < d
  /-- Existence of at least one rooted leaf. -/
  exists_rootedLeaf : ∃ l : V, IsRootedLeaf S.graph r l
  /-- Every rooted leaf has distance `d` from `r`. -/
  dist_eq_of_isRootedLeaf : ∀ v : V, IsRootedLeaf S.graph r v → S.graph.dist r v = d
  /-- Every parent-to-child edge `s(u, v)` has sign `levelSign (S.graph.dist r v)`. -/
  sign_eq_levelSign :
    ∀ u v : V, isTree.IsChild r u v → S.sign s(u, v) = levelSign (S.graph.dist r v)
  /-- Successive edge levels alternate sign for `1 ≤ k < d`. -/
  levelSign_ne : ∀ k : ℕ, 1 ≤ k → k < d → levelSign (k + 1) ≠ levelSign k

section RootDistanceAndFiniteTree

variable {V : Type*} {S : SignedSimpleGraph V} {r : V} {d : ℕ} {levelSign : ℕ → Graph.Sign}

private theorem exists_rootedLeaf_mem_support_of_walk {x y : GluedTreeVertex S.graph r}
    (hx : InLeftTree x (gluedProj x)) (hy : ¬ InLeftTree y (gluedProj y))
    (p : (gluedTree S.graph r).Walk x y) :
    ∃ l : V, IsRootedLeaf S.graph r l ∧ Sum.inr l ∈ p.support := by
  induction p with
  | nil => exact False.elim (hy hx)
  | @cons a b _ hadj tail ih =>
    by_cases hb : InLeftTree b (gluedProj b)
    · obtain ⟨l, hl, hmem⟩ := ih hb hy
      exact ⟨l, hl, Walk.support_subset_support_cons tail hadj hmem⟩
    · rcases (gluedTree_adj_iff_gluedProj a b).mp hadj with ⟨⟨_, hLb⟩ | ⟨hRa, _⟩, _⟩
      · exact False.elim (hb hLb)
      · cases a with
        | inl _ => exact False.elim hRa
        | inr l => exact ⟨l, (inLeftTree_inr l l).mp hx |>.1, Walk.start_mem_support _⟩

/-- The graph distance between the left and right roots of `gluedTree S.graph r` is `2 * d`. -/
theorem gluedTree_dist_roots (h : IsAlternatingUniformSignedTree S r d levelSign) :
    (gluedTree S.graph r).dist (gluedLeftRoot S.graph r) (gluedRightRoot S.graph r) = 2 * d := by
  classical
  set r₁ := gluedLeftRoot S.graph r
  set r₂ := gluedRightRoot S.graph r
  obtain ⟨l₀, hl₀⟩ := h.exists_rootedLeaf
  let pL := (h.isTree.uniquePath r l₀).map (embedLeft S.graph r).toHom
  let pR := (h.isTree.uniquePath l₀ r).map (embedRight S.graph r).toHom
  have hlenL : pL.length = d := by
    rw [Walk.length_map, h.isTree.uniquePath_length_eq_dist, h.dist_eq_of_isRootedLeaf l₀ hl₀]
  have hlenR : pR.length = d := by
    rw [Walk.length_map, h.isTree.uniquePath_length_eq_dist, SimpleGraph.dist_comm,
      h.dist_eq_of_isRootedLeaf l₀ hl₀]
  let pFull : (gluedTree S.graph r).Walk r₁ r₂ :=
    (pL.copy (embedLeft_root S.graph r) (embedLeft_eq_embedRight_of_isRootedLeaf hl₀)).append
      (pR.copy rfl (embedRight_root S.graph r))
  have hle : (gluedTree S.graph r).dist r₁ r₂ ≤ 2 * d :=
    (dist_le pFull).trans_eq (by simp [pFull, hlenL, hlenR]; omega)
  obtain ⟨w, hw_len⟩ := pFull.reachable.exists_walk_length_eq_dist
  obtain ⟨l, hl, hl_mem⟩ := exists_rootedLeaf_mem_support_of_walk
    (by simp [r₁, gluedLeftRoot_def]) (by simp [r₂, gluedRightRoot_def]) w
  let w₁ := w.takeUntil (.inr l) hl_mem
  let w₂ := w.dropUntil (.inr l) hl_mem
  have hw_split : w₁.length + w₂.length = w.length := by
    rw [← Walk.length_append, Walk.take_spec]
  have hw₁_ge : d ≤ w₁.length := (h.dist_eq_of_isRootedLeaf l hl).symm.trans_le
    ((dist_le ((w₁.map (gluedProjHom S.graph r)).copy (by simp [r₁]) rfl)).trans_eq
      (by rw [Walk.length_copy, Walk.length_map]))
  have hw₂_ge : d ≤ w₂.length := by
    have hlr : d = S.graph.dist l r := by
      rw [SimpleGraph.dist_comm, h.dist_eq_of_isRootedLeaf l hl]
    exact hlr.trans_le ((dist_le ((w₂.map (gluedProjHom S.graph r)).copy rfl
      (by simp [r₂]))).trans_eq (by rw [Walk.length_copy, Walk.length_map]))
  exact le_antisymm hle (by omega)

theorem neighbor_iff_parent_or_child {G : SimpleGraph V} [G.LocallyFinite]
    (hT : G.IsTree) {r u w : V} (hu : u ≠ r) :
    G.Adj u w ↔ w = hT.treeParent r u ∨ w ∈ hT.childrenFinset r u := by
  rw [hT.adj_iff_isChild_or_isChild (o := r), hT.mem_childrenFinset_iff]
  exact or_comm.trans (or_congr_left ⟨fun h ↦ ((hT.treeParent_eq_iff hu).mpr h).symm,
    fun h ↦ h ▸ hT.isChild_treeParent hu⟩)

theorem treeParent_notMem_childrenFinset {G : SimpleGraph V} [G.LocallyFinite]
    (hT : G.IsTree) {r u : V} (hu : u ≠ r) : hT.treeParent r u ∉ hT.childrenFinset r u := by
  rw [hT.mem_childrenFinset_iff]; intro hc
  have h1 := hc.vertexLength_eq; have h2 := (hT.isChild_treeParent hu).vertexLength_eq; omega

/-- Every vertex `u` in a finite `IsAlternatingUniformSignedTree` has a rooted-leaf descendant. -/
theorem IsAlternatingUniformSignedTree.exists_rootedLeaf_in_sector [Finite V]
    (h : IsAlternatingUniformSignedTree S r d levelSign) (u : V) :
    ∃ l : V, h.isTree.IsAncestor r u l ∧ IsRootedLeaf S.graph r l := by
  classical
  cases nonempty_fintype V
  let sec : Finset V := Finset.univ.filter fun w : V ↦ h.isTree.IsAncestor r u w
  obtain ⟨l, hl_mem, hl_max⟩ := sec.exists_max_image (fun w ↦ S.graph.dist r w)
    ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, h.isTree.isAncestor_refl r u⟩⟩
  have hul : h.isTree.IsAncestor r u l := (Finset.mem_filter.mp hl_mem).2
  have hno_child : h.isTree.children r l = ∅ := by
    ext w; simp only [IsTree.mem_children_iff, Set.mem_empty_iff_false, iff_false]; intro hc
    have hle := hl_max w (Finset.mem_filter.mpr ⟨Finset.mem_univ w,
      h.isTree.isAncestor_trans hul hc.isAncestor⟩)
    have hlen := (h.isTree.isChild_iff_adj_and_dist_eq.mp hc).2; omega
  have hl_ne_r : l ≠ r := by
    rintro rfl
    obtain ⟨l₀, hl₀⟩ := h.exists_rootedLeaf
    obtain ⟨c, ⟨hrc, -⟩, -⟩ := (h.isTree.mem_sector_ne_iff_existsUnique_child (o := l) (u := l)
      (v := l₀)).mp ⟨h.isTree.isAncestor_root l l₀, hl₀.1⟩
    exact Set.eq_empty_iff_forall_notMem.mp hno_child c hrc
  exact ⟨l, hul, (isRootedLeaf_iff_children_eq_empty h.isTree).mpr ⟨hl_ne_r, hno_child⟩⟩

theorem IsAlternatingUniformSignedTree.dist_le_depth [Finite V]
    (h : IsAlternatingUniformSignedTree S r d levelSign) (u : V) : S.graph.dist r u ≤ d := by
  obtain ⟨l, hul, hl⟩ := h.exists_rootedLeaf_in_sector u
  have hle := h.isTree.vertexLength_le_of_isAncestor hul
  rwa [vertexLength_def, vertexLength_def, h.dist_eq_of_isRootedLeaf l hl] at hle

theorem IsAlternatingUniformSignedTree.isRootedLeaf_iff_dist_eq [Finite V]
    (h : IsAlternatingUniformSignedTree S r d levelSign) (u : V) :
    IsRootedLeaf S.graph r u ↔ S.graph.dist r u = d := by
  refine ⟨h.dist_eq_of_isRootedLeaf u, fun hdu ↦ ?_⟩
  obtain ⟨l, hul, hl⟩ := h.exists_rootedLeaf_in_sector u
  have hadd := h.isTree.isAncestor_iff_dist_add_dist_eq.mp hul
  rw [hdu, h.dist_eq_of_isRootedLeaf l hl] at hadd
  exact h.isTree.connected.dist_eq_zero_iff.mp (by omega : S.graph.dist u l = 0) ▸ hl

theorem IsAlternatingUniformSignedTree.not_isRootedLeaf_iff_dist_lt [Finite V]
    (h : IsAlternatingUniformSignedTree S r d levelSign) (u : V) :
    ¬ IsRootedLeaf S.graph r u ↔ S.graph.dist r u < d := by
  rw [h.isRootedLeaf_iff_dist_eq]; have := h.dist_le_depth u; omega

theorem IsAlternatingUniformSignedTree.childrenFinset_nonempty_of_dist_lt [Finite V]
    [S.graph.LocallyFinite] (h : IsAlternatingUniformSignedTree S r d levelSign) {u : V}
    (hu : S.graph.dist r u < d) : (h.isTree.childrenFinset r u).Nonempty := by
  obtain ⟨l, hul, hl⟩ := h.exists_rootedLeaf_in_sector u
  have hne : l ≠ u := by
    rintro rfl; rw [h.dist_eq_of_isRootedLeaf l hl] at hu; exact Nat.lt_irrefl d hu
  obtain ⟨c, ⟨huc, -⟩, -⟩ :=
    (h.isTree.mem_sector_ne_iff_existsUnique_child (o := r) (u := u) (v := l)).mp ⟨hul, hne⟩
  exact ⟨c, h.isTree.mem_childrenFinset_iff.mpr huc⟩

end RootDistanceAndFiniteTree

/-! ### Subtree Wave-Packet Transfer, Claim 1 PST, and Quantum Router -/

section SubtreeDarts

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Incoming dart `(embedLeft u, embedLeft (treeParent r u))` entering `u`'s left subtree. -/
def leftSubtreeInDart (S : SignedSimpleGraph V) [DecidableRel S.graph.Adj] (r : V)
    (hT : S.graph.IsTree) {u : V} (hu : u ≠ r) : (gluedSignedTree S r).graph.Dart :=
  ⟨(embedLeft S.graph r u, embedLeft S.graph r (hT.treeParent r u)),
    (embedLeft S.graph r).map_adj_iff.mpr (hT.adj_treeParent hu).symm⟩

@[simp]
theorem leftSubtreeInDart_fst (S : SignedSimpleGraph V) [DecidableRel S.graph.Adj] (r : V)
    (hT : S.graph.IsTree) {u : V} (hu : u ≠ r) :
    (leftSubtreeInDart S r hT hu).fst = embedLeft S.graph r u := by rfl

@[simp]
theorem leftSubtreeInDart_snd (S : SignedSimpleGraph V) [DecidableRel S.graph.Adj] (r : V)
    (hT : S.graph.IsTree) {u : V} (hu : u ≠ r) :
    (leftSubtreeInDart S r hT hu).snd = embedLeft S.graph r (hT.treeParent r u) := by rfl

/-- Outgoing dart `(embedRight (treeParent r u), embedRight u)` exiting `u`'s right subtree. -/
def rightSubtreeOutDart (S : SignedSimpleGraph V) (r : V) (hT : S.graph.IsTree) {u : V}
    (hu : u ≠ r) : (gluedSignedTree S r).graph.Dart :=
  ⟨(embedRight S.graph r (hT.treeParent r u), embedRight S.graph r u),
    (embedRight S.graph r).map_adj_iff.mpr (hT.adj_treeParent hu)⟩

omit [Fintype V] [DecidableEq V] in
@[simp]
theorem rightSubtreeOutDart_fst (S : SignedSimpleGraph V) (r : V) (hT : S.graph.IsTree) {u : V}
    (hu : u ≠ r) :
    (rightSubtreeOutDart S r hT hu).fst = embedRight S.graph r (hT.treeParent r u) := by rfl

omit [Fintype V] [DecidableEq V] in
@[simp]
theorem rightSubtreeOutDart_snd (S : SignedSimpleGraph V) (r : V) (hT : S.graph.IsTree) {u : V}
    (hu : u ≠ r) :
    (rightSubtreeOutDart S r hT hu).snd = embedRight S.graph r u := by rfl

end SubtreeDarts

section SubtreeAndPST

variable {V : Type*} [Fintype V] [DecidableEq V] {S : SignedSimpleGraph V}
  [DecidableRel S.graph.Adj] {r : V} {d : ℕ} {levelSign : ℕ → Graph.Sign}

private theorem coinMatrix_half_split_and_recombine {W : Type*} [Fintype W] [DecidableEq W]
    (S₀ : SignedSimpleGraph W) [DecidableRel S₀.graph.Adj] (e₀ : S₀.graph.Dart)
    (hp₀ : S₀.arcProb (1 / 2) e₀ = 1 / 2) :
    let D := (S₀.outgoingDarts e₀.fst).erase e₀
    0 < D.card → (∀ e ∈ D, S₀.arcProb (1 / 2) e = 1 / (2 * (D.card : ℝ))) →
      (S₀.coinMatrix (1 / 2)).mulVec (Pi.single e₀ 1) =
          (((Real.sqrt (D.card : ℝ))⁻¹ : ℝ) : ℂ) • ∑ e ∈ D, Pi.single e 1 ∧
        (S₀.coinMatrix (1 / 2)).mulVec
            ((((Real.sqrt (D.card : ℝ))⁻¹ : ℝ) : ℂ) • ∑ e ∈ D, Pi.single e 1) =
          Pi.single e₀ 1 := by
  intro D hD hpD
  have hsplit : (S₀.coinMatrix (1 / 2)).mulVec (Pi.single e₀ 1) =
      (((Real.sqrt (D.card : ℝ))⁻¹ : ℝ) : ℂ) • ∑ e ∈ D, Pi.single e 1 := by
    ext f
    rw [Matrix.mulVec_single_one, Matrix.col_apply, S₀.coinMatrix_apply_eq]
    simp only [Pi.smul_apply, Finset.sum_apply, Pi.single_apply, smul_eq_mul]
    by_cases hf : f.fst = e₀.fst
    · simp only [hf, ↓reduceIte, hp₀]
      by_cases hfe : f = e₀
      · subst hfe
        have h0 : (∑ x ∈ D, if f = x then (1 : ℂ) else 0) = 0 :=
          Finset.sum_eq_zero fun x hx ↦ by simp [(Finset.ne_of_mem_erase hx).symm]
        simp only [↓reduceIte, h0, mul_zero, hp₀]
        rw [mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
      · have hfD : f ∈ D := Finset.mem_erase.mpr ⟨hfe, S₀.mem_outgoingDarts_iff.mpr hf⟩
        have h1 : (∑ x ∈ D, if f = x then (1 : ℂ) else 0) = 1 := by
          rw [Finset.sum_eq_single f]; · simp
          · intro x _ hx; simp [hx.symm]
          · intro hm; exact False.elim (hm hfD)
        simp only [hfe, ↓reduceIte, sub_zero, hpD f hfD, h1, mul_one]
        have hr : 2 * Real.sqrt (1 / (2 * (D.card : ℝ))) * Real.sqrt (1 / 2) =
            (Real.sqrt (D.card : ℝ))⁻¹ := by
          rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
          have hp : 1 / (2 * (D.card : ℝ)) * (1 / 2) = (2 * Real.sqrt (D.card : ℝ))⁻¹ ^ 2 := by
            rw [inv_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
          rw [hp, Real.sqrt_sq (by positivity), mul_inv]; ring
        exact_mod_cast hr
    · simp only [hf, ↓reduceIte]; symm; rw [mul_eq_zero]
      refine Or.inr (Finset.sum_eq_zero fun x hx ↦ ?_)
      have hne : f ≠ x := fun h' ↦
        hf (h' ▸ S₀.mem_outgoingDarts_iff.mp (Finset.mem_of_mem_erase hx))
      simp [hne]
  exact ⟨hsplit, by rw [← hsplit, Matrix.mulVec_mulVec,
    S₀.coinMatrix_mul_self (by norm_num) (by norm_num), Matrix.one_mulVec]⟩

theorem internal_coin_action (h : IsAlternatingUniformSignedTree S r d levelSign) {u : V}
    (hu_ne : u ≠ r) (hu_lt : S.graph.dist r u < d)
    (emb : S.graph ↪g (gluedSignedTree S r).graph)
    (hnb : ∀ y, (gluedSignedTree S r).graph.Adj (emb u) y ↔ ∃ w, S.graph.Adj u w ∧ y = emb w)
    (hsign : ∀ w, (gluedSignedTree S r).sign s(emb u, emb w) = S.sign s(u, w)) :
    let C := h.isTree.childrenFinset r u
    let e₀ : (gluedSignedTree S r).graph.Dart :=
      ⟨(emb u, emb (h.isTree.treeParent r u)),
        emb.map_adj_iff.mpr (h.isTree.adj_treeParent hu_ne).symm⟩
    let childSum : (gluedSignedTree S r).graph.Dart → ℂ :=
      (((Real.sqrt (C.card : ℝ))⁻¹ : ℝ) : ℂ) • ∑ v ∈ C.attach,
        Pi.single (⟨(emb u, emb v.1), emb.map_adj_iff.mpr
          (h.isTree.mem_childrenFinset_iff.mp v.2).adj⟩ : (gluedSignedTree S r).graph.Dart) 1
    ((gluedSignedTree S r).coinMatrix (1 / 2)).mulVec (Pi.single e₀ 1) = childSum ∧
      ((gluedSignedTree S r).coinMatrix (1 / 2)).mulVec childSum = Pi.single e₀ 1 := by
  intro C e₀ childSum
  let p := h.isTree.treeParent r u
  let D := ((gluedSignedTree S r).outgoingDarts (emb u)).erase e₀
  let k := S.graph.dist r u
  have hk1 : 1 ≤ k := h.isTree.connected.pos_dist_of_ne hu_ne.symm
  have hC_pos : 0 < C.card := Finset.card_pos.mpr (h.childrenFinset_nonempty_of_dist_lt hu_lt)
  let mkChild : {x // x ∈ C} → (gluedSignedTree S r).graph.Dart := fun v ↦
    ⟨(emb u, emb v.1), emb.map_adj_iff.mpr (h.isTree.mem_childrenFinset_iff.mp v.2).adj⟩
  have hinj : Function.Injective mkChild := fun _ _ h' ↦
    Subtype.ext (emb.injective (congrArg (fun d : (gluedSignedTree S r).graph.Dart ↦ d.snd) h'))
  have hD_eq : D = C.attach.image mkChild := by
    ext f; rw [Finset.mem_erase, SignedSimpleGraph.mem_outgoingDarts_iff, Finset.mem_image]
    constructor
    · rintro ⟨hf_ne, hf_fst⟩
      obtain ⟨w, hadj, hfw⟩ := (hnb f.snd).mp (hf_fst ▸ f.adj)
      rcases (neighbor_iff_parent_or_child h.isTree hu_ne).mp hadj with rfl | hwC
      · exact False.elim (hf_ne (by ext : 1; exact Prod.ext hf_fst hfw))
      · exact ⟨⟨w, hwC⟩, Finset.mem_attach _ _, by ext : 1; exact Prod.ext hf_fst.symm hfw.symm⟩
    · rintro ⟨⟨w, hwC⟩, -, rfl⟩
      refine ⟨fun heq ↦ ?_, rfl⟩
      have hsnd : w = p :=
        emb.injective (congrArg (fun d : (gluedSignedTree S r).graph.Dart ↦ d.snd) heq)
      rw [hsnd] at hwC
      exact treeParent_notMem_childrenFinset h.isTree hu_ne hwC
  have hD_card : D.card = C.card := by
    rw [hD_eq, Finset.card_image_of_injective _ hinj, Finset.card_attach]
  have hp_sign : (gluedSignedTree S r).sign s(emb u, emb p) = levelSign k := by
    rw [hsign p, Sym2.eq_swap]; exact h.sign_eq_levelSign p u (h.isTree.isChild_treeParent hu_ne)
  have hc_sign : ∀ v ∈ C, (gluedSignedTree S r).sign s(emb u, emb v) = levelSign (k + 1) :=
    fun v hv ↦ by
      have hcv := h.isTree.mem_childrenFinset_iff.mp hv
      rw [hsign v, h.sign_eq_levelSign u v hcv, (h.isTree.isChild_iff_adj_and_dist_eq.mp hcv).2]
  have hne_s : levelSign (k + 1) ≠ levelSign k := h.levelSign_ne k hk1 hu_lt
  have hcard_s : ∀ s : Graph.Sign,
      (Finset.univ.filter fun y ↦
        (gluedSignedTree S r).graph.Adj (emb u) y ∧
          (gluedSignedTree S r).sign s(emb u, y) = s).card =
        if s = levelSign k then 1 else C.card := fun s ↦ by
    have hset : (Finset.univ.filter fun y ↦
        (gluedSignedTree S r).graph.Adj (emb u) y ∧ (gluedSignedTree S r).sign s(emb u, y) = s) =
        if s = levelSign k then {emb p} else C.image emb := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hnb]
      split_ifs with hs
      · subst hs; simp only [Finset.mem_singleton]
        refine ⟨fun ⟨⟨w, hadj, hy⟩, hsy⟩ ↦ ?_,
          fun hy ↦ hy ▸ ⟨⟨p, (h.isTree.adj_treeParent hu_ne).symm, rfl⟩, hp_sign⟩⟩
        subst hy
        rcases (neighbor_iff_parent_or_child h.isTree hu_ne).mp hadj with rfl | hwC
        · rfl
        · exact False.elim (hne_s ((hc_sign w hwC).symm.trans hsy))
      · have hs' : s = levelSign (k + 1) := by
          cases s <;> cases h1 : levelSign k <;> cases h2 : levelSign (k + 1) <;> simp_all
        subst hs'; simp only [Finset.mem_image]
        refine ⟨fun ⟨⟨w, hadj, hy⟩, hsy⟩ ↦ ?_, fun ⟨w, hwC, hy⟩ ↦
          hy ▸ ⟨⟨w, (h.isTree.mem_childrenFinset_iff.mp hwC).adj, rfl⟩, hc_sign w hwC⟩⟩
        subst hy
        rcases (neighbor_iff_parent_or_child h.isTree hu_ne).mp hadj with rfl | hwC
        · exact False.elim (hs (hp_sign.symm.trans hsy).symm)
        · exact ⟨w, hwC, rfl⟩
    rw [hset]; split_ifs; · simp
    · exact Finset.card_image_of_injective C emb.injective
  have hpos_d : (gluedSignedTree S r).posOutDeg (emb u) =
      if Graph.Sign.pos = levelSign k then 1 else C.card := by
    rw [(gluedSignedTree S r).posOutDeg_eq_card_filter, hcard_s]
  have hneg_d : (gluedSignedTree S r).negOutDeg (emb u) =
      if Graph.Sign.neg = levelSign k then 1 else C.card := by
    rw [(gluedSignedTree S r).negOutDeg_eq_card_filter, hcard_s]
  have hp_ne : (gluedSignedTree S r).posOutDeg (emb u) ≠ 0 := by rw [hpos_d]; split_ifs <;> omega
  have hn_ne : (gluedSignedTree S r).negOutDeg (emb u) ≠ 0 := by rw [hneg_d]; split_ifs <;> omega
  have hp₀ : (gluedSignedTree S r).arcProb (1 / 2) e₀ = 1 / 2 := by
    have hfst : e₀.fst = emb u := rfl
    have hds : (gluedSignedTree S r).dartSign e₀ = levelSign k :=
      ((gluedSignedTree S r).dartSign_mk _).trans hp_sign
    rw [(gluedSignedTree S r).arcProb_def, hfst, hds]
    simp only [hn_ne, hp_ne, ↓reduceIte]
    rw [hpos_d, hneg_d]
    cases levelSign k
    · simp
    · simp; norm_num
  have hpD : ∀ e ∈ D, (gluedSignedTree S r).arcProb (1 / 2) e = 1 / (2 * (D.card : ℝ)) := by
    intro e he; rw [hD_eq, Finset.mem_image] at he
    rcases he with ⟨⟨v, hvC⟩, -, rfl⟩
    have hfst : (mkChild ⟨v, hvC⟩).fst = emb u := rfl
    have hds : (gluedSignedTree S r).dartSign (mkChild ⟨v, hvC⟩) = levelSign (k + 1) :=
      ((gluedSignedTree S r).dartSign_mk _).trans (hc_sign v hvC)
    rw [(gluedSignedTree S r).arcProb_def, hD_card, hfst, hds]
    simp only [hn_ne, hp_ne, ↓reduceIte]
    rw [hpos_d, hneg_d]
    cases h1 : levelSign k <;> cases h2 : levelSign (k + 1)
    · exact False.elim (hne_s (h2.trans h1.symm))
    · simp only [reduceCtorEq, ↓reduceIte]; ring
    · simp only [reduceCtorEq, ↓reduceIte]; ring
    · exact False.elim (hne_s (h2.trans h1.symm))
  have hsr := coinMatrix_half_split_and_recombine (gluedSignedTree S r) e₀ hp₀
    (by change 0 < D.card; rw [hD_card]; exact hC_pos) hpD
  have hsum_eq : (((Real.sqrt (D.card : ℝ))⁻¹ : ℝ) : ℂ) • ∑ e ∈ D, Pi.single e (1 : ℂ) =
      childSum := by
    dsimp [childSum]; rw [hD_card, hD_eq, Finset.sum_image (fun _ _ _ _ h' ↦ hinj h')]
  change _ ∧ _; rwa [hsum_eq] at hsr

/-- Subtree wave-packet transfer lemma: for every non-root vertex `u ≠ r`, a unit wave-packet
entering `u`'s left subtree along `leftSubtreeInDart S r h.isTree hu` exits `u`'s right subtree
along `rightSubtreeOutDart S r h.isTree hu` after `2 * (d - S.graph.dist r u) + 1` steps. -/
theorem gluedSignedTree_subtree_transfer (h : IsAlternatingUniformSignedTree S r d levelSign) :
    ∀ {u : V} (hu : u ≠ r),
      (((gluedSignedTree S r).szegedyWalk (1 / 2)) ^ (2 * (d - S.graph.dist r u) + 1)).mulVec
          (Pi.single (leftSubtreeInDart S r h.isTree hu) 1) =
        Pi.single (rightSubtreeOutDart S r h.isTree hu) 1 := by
  suffices hind : ∀ (m : ℕ) {u : V} (hu : u ≠ r), d - S.graph.dist r u = m →
      (((gluedSignedTree S r).szegedyWalk (1 / 2)) ^ (2 * m + 1)).mulVec
          (Pi.single (leftSubtreeInDart S r h.isTree hu) 1) =
        Pi.single (rightSubtreeOutDart S r h.isTree hu) 1 from
    fun {u} hu ↦ hind (d - S.graph.dist r u) hu rfl
  intro m; induction m with
  | zero =>
    intro u hu hm
    have hdu : S.graph.dist r u = d := by have := h.dist_le_depth u; omega
    have hleaf : IsRootedLeaf S.graph r u := (h.isRootedLeaf_iff_dist_eq u).mpr hdu
    set p := h.isTree.treeParent r u
    have hdeg2 : (gluedSignedTree S r).graph.degree (.inr u) = 2 :=
      gluedTree_degree_inr_of_isRootedLeaf h.isTree hleaf
    have hemb : embedLeft S.graph r u = .inr u := embedLeft_eq_embedRight_of_isRootedLeaf hleaf
    have hne_p : embedRight S.graph r p ≠ embedLeft S.graph r p := by
      rw [embedRight_apply,
        embedLeft_of_not_isRootedLeaf (not_isRootedLeaf_treeParent h.isTree hleaf)]
      exact Sum.inr_ne_inl
    have hadj_R : (gluedSignedTree S r).graph.Adj (.inr u) (embedRight S.graph r p) :=
      (embedRight S.graph r).map_adj_iff.mpr (h.isTree.adj_treeParent hu).symm
    have hadj_L : (gluedSignedTree S r).graph.Adj (.inr u) (embedLeft S.graph r p) :=
      hemb ▸ (embedLeft S.graph r).map_adj_iff.mpr (h.isTree.adj_treeParent hu).symm
    have hin : leftSubtreeInDart S r h.isTree hu = ⟨(.inr u, embedLeft S.graph r p), hadj_L⟩ := by
      ext : 1; exact Prod.ext hemb rfl
    simp only [Nat.mul_zero, Nat.zero_add, pow_one, hin]
    exact (gluedSignedTree S r).szegedyWalk_half_mulVec_single_of_degree_eq_two hdeg2 hadj_R
      hadj_L hne_p
  | succ m ih =>
    intro u hu hm
    have hu_lt : S.graph.dist r u < d := by omega
    have hu_nl : ¬ IsRootedLeaf S.graph r u := (h.not_isRootedLeaf_iff_dist_lt u).mpr hu_lt
    let C := h.isTree.childrenFinset r u
    have hsplitL := (internal_coin_action h hu hu_lt (embedLeft S.graph r)
      (fun y ↦ by
        change (gluedTree S.graph r).Adj (embedLeft S.graph r u) y ↔ _
        rw [embedLeft_of_not_isRootedLeaf hu_nl]
        exact gluedTree_adj_inl_iff ⟨u, hu_nl⟩ y)
      (gluedSignedTree_sign_embedLeft S r u)).1
    have hrecombR := (internal_coin_action h hu hu_lt (embedRight S.graph r)
      (fun y ↦ by
        change (gluedTree S.graph r).Adj (.inr u) y ↔ _
        exact gluedTree_adj_inr_of_not_isRootedLeaf hu_nl y)
      (gluedSignedTree_sign_embedRight S r u)).2
    have hstep1 : ((gluedSignedTree S r).szegedyWalk (1 / 2)).mulVec
        (Pi.single (leftSubtreeInDart S r h.isTree hu) 1) =
        (((Real.sqrt (C.card : ℝ))⁻¹ : ℝ) : ℂ) • ∑ v ∈ C.attach,
          Pi.single (leftSubtreeInDart S r h.isTree
            (h.isTree.mem_childrenFinset_iff.mp v.2).ne_root) 1 := by
      rw [(gluedSignedTree S r).szegedyWalk_def, ← Matrix.mulVec_mulVec]
      have hcoinL : ((gluedSignedTree S r).coinMatrix (1 / 2)).mulVec
          (Pi.single (leftSubtreeInDart S r h.isTree hu) 1) =
          (((Real.sqrt (C.card : ℝ))⁻¹ : ℝ) : ℂ) • ∑ v ∈ C.attach,
            Pi.single (⟨(embedLeft S.graph r u, embedLeft S.graph r v.1),
              (embedLeft S.graph r).map_adj_iff.mpr
                (h.isTree.mem_childrenFinset_iff.mp v.2).adj⟩ :
              (gluedSignedTree S r).graph.Dart) 1 := hsplitL
      rw [hcoinL, Matrix.mulVec_smul, Matrix.mulVec_sum]
      congr 1; refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [(gluedSignedTree S r).shiftMatrix_mulVec_single]
      have hpar :=
        h.isTree.isAncestor_treeParent_of_isChild (h.isTree.mem_childrenFinset_iff.mp v.2)
      congr 1; ext : 1; simp [leftSubtreeInDart, hpar]
    have hexp : 2 * (m + 1) + 1 = 1 + (2 * m + 1) + 1 := by omega
    rw [hexp, pow_add, pow_one, ← Matrix.mulVec_mulVec, hstep1, pow_add, pow_one,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_smul, Matrix.mulVec_sum]
    have hih_sum : (∑ v ∈ C.attach,
        (((gluedSignedTree S r).szegedyWalk (1 / 2)) ^ (2 * m + 1)).mulVec
          (Pi.single (leftSubtreeInDart S r h.isTree
            (h.isTree.mem_childrenFinset_iff.mp v.2).ne_root) 1)) =
        ∑ v ∈ C.attach, Pi.single (⟨(embedRight S.graph r u, embedRight S.graph r v.1),
          (embedRight S.graph r).map_adj_iff.mpr
            (h.isTree.mem_childrenFinset_iff.mp v.2).adj⟩ :
          (gluedSignedTree S r).graph.Dart) 1 := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hcv := h.isTree.mem_childrenFinset_iff.mp v.2
      have hmv : d - S.graph.dist r v.1 = m := by
        have := (h.isTree.isChild_iff_adj_and_dist_eq.mp hcv).2; omega
      rw [ih hcv.ne_root hmv]
      have hpar := h.isTree.isAncestor_treeParent_of_isChild hcv
      congr 1; ext : 1; simp [rightSubtreeOutDart, hpar]
    rw [hih_sum, (gluedSignedTree S r).szegedyWalk_def, ← Matrix.mulVec_mulVec]
    have hcoinR : ((gluedSignedTree S r).coinMatrix (1 / 2)).mulVec
        ((((Real.sqrt (C.card : ℝ))⁻¹ : ℝ) : ℂ) • ∑ v ∈ C.attach,
          Pi.single (⟨(embedRight S.graph r u, embedRight S.graph r v.1),
            (embedRight S.graph r).map_adj_iff.mpr
              (h.isTree.mem_childrenFinset_iff.mp v.2).adj⟩ :
            (gluedSignedTree S r).graph.Dart) 1) =
        Pi.single (⟨(embedRight S.graph r u, embedRight S.graph r (h.isTree.treeParent r u)),
          (embedRight S.graph r).map_adj_iff.mpr (h.isTree.adj_treeParent hu).symm⟩ :
          (gluedSignedTree S r).graph.Dart) 1 := hrecombR
    rw [hcoinR, (gluedSignedTree S r).shiftMatrix_mulVec_single]; rfl

private theorem root_outgoingDarts_and_vertexState
    (h : IsAlternatingUniformSignedTree S r d levelSign)
    (emb : S.graph ↪g (gluedSignedTree S r).graph)
    (hnb : ∀ y, (gluedSignedTree S r).graph.Adj (emb r) y ↔ ∃ w, S.graph.Adj r w ∧ y = emb w) :
    let C₀ := h.isTree.childrenFinset r r
    (gluedSignedTree S r).graph.degree (emb r) = C₀.card ∧
      (gluedSignedTree S r).vertexState (emb r) =
        (((Real.sqrt (C₀.card : ℝ))⁻¹ : ℝ) : ℂ) • ∑ u ∈ C₀.attach,
          Pi.single (⟨(emb r, emb u.1),
            emb.map_adj_iff.mpr (h.isTree.mem_childrenFinset_iff.mp u.2).adj⟩ :
            (gluedSignedTree S r).graph.Dart) 1 := by
  intro C₀
  have hnb_r : ∀ w : V, S.graph.Adj r w ↔ w ∈ C₀ := fun w ↦ by
    rw [h.isTree.adj_iff_isChild_or_isChild (o := r), h.isTree.mem_childrenFinset_iff]
    exact ⟨fun h' ↦ h'.elim id fun hc ↦ False.elim (hc.ne_root rfl), Or.inl⟩
  let mkDart : {x // x ∈ C₀} → (gluedSignedTree S r).graph.Dart := fun u ↦
    ⟨(emb r, emb u.1), emb.map_adj_iff.mpr (h.isTree.mem_childrenFinset_iff.mp u.2).adj⟩
  have hinj : Function.Injective mkDart := fun _ _ h' ↦
    Subtype.ext (emb.injective (congrArg (fun d : (gluedSignedTree S r).graph.Dart ↦ d.snd) h'))
  have hout : (gluedSignedTree S r).outgoingDarts (emb r) = C₀.attach.image mkDart := by
    ext e; rw [SignedSimpleGraph.mem_outgoingDarts_iff, Finset.mem_image]
    refine ⟨fun he ↦ ?_, fun ⟨u, _, hu⟩ ↦ hu ▸ rfl⟩
    obtain ⟨w, hadj, hsw⟩ := (hnb e.snd).mp (he ▸ e.adj)
    exact ⟨⟨w, (hnb_r w).mp hadj⟩, Finset.mem_attach _ _,
      by ext : 1; exact Prod.ext he.symm hsw.symm⟩
  have hdeg : (gluedSignedTree S r).graph.degree (emb r) = C₀.card := by
    rw [← (gluedSignedTree S r).card_outgoingDarts, hout, Finset.card_image_of_injective _ hinj,
      Finset.card_attach]
  refine ⟨hdeg, ?_⟩
  ext f
  rw [SignedSimpleGraph.vertexState_apply, (gluedSignedTree S r).card_outgoingDarts, hdeg]
  simp only [Pi.smul_apply, Finset.sum_apply, Pi.single_apply, smul_eq_mul]
  rw [← Finset.sum_image (f := fun e : (gluedSignedTree S r).graph.Dart ↦
    if f = e then (1 : ℂ) else 0) (fun _ _ _ _ h' ↦ hinj h'), ← hout]
  by_cases hf : f.fst = emb r
  · rw [Finset.sum_eq_single f (fun _ _ hx ↦ by simp [hx.symm])
      (fun hm ↦ False.elim (hm ((gluedSignedTree S r).mem_outgoingDarts_iff.mpr hf)))]
    simp [hf]
  · rw [Finset.sum_eq_zero fun e he ↦ by
      have hne : f ≠ e := fun h' ↦ hf (h' ▸ (gluedSignedTree S r).mem_outgoingDarts_iff.mp he)
      simp [hne]]
    simp [hf]

/-- First-step evolution at the left root `r₁`: since all incident edges at `r₁` share
`levelSign 1`, `U_α |r₁⟩` distributes uniformly across all incoming level-`1` subtree darts. -/
theorem gluedSignedTree_szegedyWalk_leftRoot (h : IsAlternatingUniformSignedTree S r d levelSign)
    (α : ℝ) :
    let C₀ := h.isTree.childrenFinset r r
    ((gluedSignedTree S r).szegedyWalk α).mulVec
        ((gluedSignedTree S r).vertexState (gluedLeftRoot S.graph r)) =
      (((Real.sqrt (C₀.card : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ u ∈ C₀.attach,
          Pi.single (leftSubtreeInDart S r h.isTree
            (h.isTree.mem_childrenFinset_iff.mp u.2).ne_root) 1 := by
  intro C₀
  have hC₀_pos : 0 < C₀.card := Finset.card_pos.mpr
    (h.childrenFinset_nonempty_of_dist_lt (by rw [SimpleGraph.dist_self]; exact h.depth_pos))
  set r₁ := embedLeft S.graph r r
  have hnbL : ∀ y, (gluedSignedTree S r).graph.Adj r₁ y ↔
      ∃ w, S.graph.Adj r w ∧ y = embedLeft S.graph r w := fun y ↦ by
    change (gluedTree S.graph r).Adj (embedLeft S.graph r r) y ↔ _
    rw [embedLeft_root, gluedLeftRoot_def]
    exact gluedTree_adj_inl_iff ⟨r, not_isRootedLeaf_root S.graph r⟩ y
  obtain ⟨hdegL_raw, hvL_raw⟩ := root_outgoingDarts_and_vertexState h (embedLeft S.graph r) hnbL
  have hdegL : (gluedSignedTree S r).graph.degree r₁ = C₀.card := hdegL_raw
  have hvL : (gluedSignedTree S r).vertexState r₁ =
      (((Real.sqrt (C₀.card : ℝ))⁻¹ : ℝ) : ℂ) • ∑ u ∈ C₀.attach,
        Pi.single (⟨(r₁, embedLeft S.graph r u.1),
          (embedLeft S.graph r).map_adj_iff.mpr
            (h.isTree.mem_childrenFinset_iff.mp u.2).adj⟩ :
          (gluedSignedTree S r).graph.Dart) 1 := hvL_raw
  have hr₁_eq : r₁ = gluedLeftRoot S.graph r := embedLeft_root S.graph r
  have hdeg_pos : 0 < (gluedSignedTree S r).graph.degree r₁ := hdegL ▸ hC₀_pos
  have hsign_r₁ : ∀ f : (gluedSignedTree S r).graph.Dart, f.fst = r₁ →
      (gluedSignedTree S r).dartSign f = levelSign 1 := fun f hf ↦ by
    obtain ⟨w, hadj, hsw⟩ := (hnbL f.snd).mp (hf ▸ f.adj)
    have hcw : h.isTree.IsChild r r w := (h.isTree.adj_iff_isChild_or_isChild (o := r)).mp hadj
      |>.elim id fun hc ↦ False.elim (hc.ne_root rfl)
    have hdw : S.graph.dist r w = 1 := by
      rw [(h.isTree.isChild_iff_adj_and_dist_eq.mp hcw).2, SimpleGraph.dist_self]
    have hedge : f.edge = s(embedLeft S.graph r r, embedLeft S.graph r w) := by
      rcases f with ⟨⟨x, y⟩, _⟩; dsimp only at hf hsw; subst hf; subst hsw; rfl
    rw [SignedSimpleGraph.dartSign_def, hedge, gluedSignedTree_sign_embedLeft,
      h.sign_eq_levelSign r w hcw, hdw]
  have hinc : (gluedSignedTree S r).incidenceVec α r₁ = (gluedSignedTree S r).vertexState r₁ := by
    ext e
    rw [SignedSimpleGraph.incidenceVec_apply, SignedSimpleGraph.vertexState_apply,
      (gluedSignedTree S r).card_outgoingDarts, hdegL]
    by_cases he : e.fst = r₁
    · simp only [he, ↓reduceIte]
      have hp : (gluedSignedTree S r).arcProb α e = (C₀.card : ℝ)⁻¹ := by
        cases hs : levelSign 1 with
        | pos =>
          have hn0 : (gluedSignedTree S r).negOutDeg r₁ = 0 := by
            rw [SignedSimpleGraph.negOutDeg_def, Finset.card_eq_zero,
              Finset.eq_empty_iff_forall_notMem]
            exact fun f hf ↦ Graph.Sign.pos_ne_neg
              ((hs ▸ hsign_r₁ f ((gluedSignedTree S r).mem_negOutgoingDarts_iff.mp hf).1).symm.trans
                ((gluedSignedTree S r).mem_negOutgoingDarts_iff.mp hf).2)
          have hp_eq : (gluedSignedTree S r).posOutDeg r₁ = C₀.card := by
            have := (gluedSignedTree S r).posOutDeg_add_negOutDeg r₁; omega
          rw [(gluedSignedTree S r).arcProb_def, he]; simp [hn0, hp_eq]
        | neg =>
          have hp0 : (gluedSignedTree S r).posOutDeg r₁ = 0 := by
            rw [SignedSimpleGraph.posOutDeg_def, Finset.card_eq_zero,
              Finset.eq_empty_iff_forall_notMem]
            exact fun f hf ↦ Graph.Sign.neg_ne_pos
              ((hs ▸ hsign_r₁ f ((gluedSignedTree S r).mem_posOutgoingDarts_iff.mp hf).1).symm.trans
                ((gluedSignedTree S r).mem_posOutgoingDarts_iff.mp hf).2)
          have hn_eq : (gluedSignedTree S r).negOutDeg r₁ = C₀.card := by
            have := (gluedSignedTree S r).posOutDeg_add_negOutDeg r₁; omega
          rw [(gluedSignedTree S r).arcProb_def, he]; simp [hp0, hn_eq, hC₀_pos.ne']
      rw [hp, Real.sqrt_inv]
    · simp [he]
  have hcoin : ((gluedSignedTree S r).coinMatrix α).mulVec
      ((gluedSignedTree S r).vertexState r₁) = (gluedSignedTree S r).vertexState r₁ := by
    rw [(gluedSignedTree S r).coinMatrix_mulVec_of_support α r₁
      (fun e he ↦ by simp [SignedSimpleGraph.vertexState_apply, he]),
      hinc, (gluedSignedTree S r).dotProduct_star_vertexState_self hdeg_pos, mul_one, two_smul,
      add_sub_cancel_right]
  rw [← hr₁_eq, (gluedSignedTree S r).szegedyWalk_def, ← Matrix.mulVec_mulVec, hcoin, hvL,
    Matrix.mulVec_smul, Matrix.mulVec_sum]
  congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [(gluedSignedTree S r).shiftMatrix_mulVec_single]
  have hpar := h.isTree.isAncestor_treeParent_of_isChild (h.isTree.mem_childrenFinset_iff.mp u.2)
  congr 1; ext : 1; simp [leftSubtreeInDart, hpar, r₁]

/-- Forward root-to-root state transfer `(U_{1/2})^{2d} |r₁⟩ = |r₂⟩`. -/
theorem gluedSignedTree_szegedyWalk_pow_two_mul_leftRoot
    (h : IsAlternatingUniformSignedTree S r d levelSign) :
    (((gluedSignedTree S r).szegedyWalk (1 / 2)) ^ (2 * d)).mulVec
        ((gluedSignedTree S r).vertexState (gluedLeftRoot S.graph r)) =
      (gluedSignedTree S r).vertexState (gluedRightRoot S.graph r) := by
  have hd_pos := h.depth_pos
  have hexp : 2 * d = (2 * (d - 1) + 1) + 1 := by omega
  rw [hexp, pow_add, pow_one, ← Matrix.mulVec_mulVec,
    gluedSignedTree_szegedyWalk_leftRoot h (1 / 2), Matrix.mulVec_smul, Matrix.mulVec_sum]
  obtain ⟨-, hvR⟩ := root_outgoingDarts_and_vertexState h (embedRight S.graph r) fun y ↦ by
    change (gluedTree S.graph r).Adj (.inr r) y ↔ _
    exact gluedTree_adj_inr_of_not_isRootedLeaf (not_isRootedLeaf_root S.graph r) y
  have hvR' : (gluedSignedTree S r).vertexState (gluedRightRoot S.graph r) =
      (((Real.sqrt ((h.isTree.childrenFinset r r).card : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ u ∈ (h.isTree.childrenFinset r r).attach,
          Pi.single (⟨(embedRight S.graph r r, embedRight S.graph r u.1),
            (embedRight S.graph r).map_adj_iff.mpr
              (h.isTree.mem_childrenFinset_iff.mp u.2).adj⟩ :
            (gluedSignedTree S r).graph.Dart) 1 := by
    rw [← embedRight_root S.graph r]; exact hvR
  rw [hvR']
  congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hcu := h.isTree.mem_childrenFinset_iff.mp u.2
  have hexp_u : 2 * (d - 1) + 1 = 2 * (d - S.graph.dist r u.1) + 1 := by
    rw [(h.isTree.isChild_iff_adj_and_dist_eq.mp hcu).2, SimpleGraph.dist_self]
  have hpar := h.isTree.isAncestor_treeParent_of_isChild hcu
  rw [hexp_u, gluedSignedTree_subtree_transfer h hcu.ne_root]
  congr 1; ext : 1; simp [rightSubtreeOutDart, hpar]

/-- Reverse root-to-root state transfer `(U_{1/2})^{2d} |r₂⟩ = |r₁⟩` by copy-swap symmetry. -/
theorem gluedSignedTree_szegedyWalk_pow_two_mul_rightRoot
    (h : IsAlternatingUniformSignedTree S r d levelSign) :
    (((gluedSignedTree S r).szegedyWalk (1 / 2)) ^ (2 * d)).mulVec
        ((gluedSignedTree S r).vertexState (gluedRightRoot S.graph r)) =
      (gluedSignedTree S r).vertexState (gluedLeftRoot S.graph r) := by
  let φ : (gluedSignedTree S r).graph ≃g (gluedSignedTree S r).graph := gluedSwapIso S.graph r
  have hsign : ∀ x y, (gluedSignedTree S r).graph.Adj x y →
      (gluedSignedTree S r).sign s(φ x, φ y) = (gluedSignedTree S r).sign s(x, y) :=
    fun x y _ ↦ gluedSignedTree_sign_gluedSwapIso S r x y
  have hv_eq : (gluedSignedTree S r).vertexState (gluedRightRoot S.graph r) =
      (gluedSignedTree S r).vertexState (gluedLeftRoot S.graph r) ∘ (isoDartEquiv φ).symm := by
    rw [vertexState_comp_isoDartEquiv_symm φ]; rfl
  have hl_eq : (gluedSignedTree S r).vertexState (gluedLeftRoot S.graph r) =
      (gluedSignedTree S r).vertexState (gluedRightRoot S.graph r) ∘ (isoDartEquiv φ).symm := by
    rw [vertexState_comp_isoDartEquiv_symm φ]
    exact congrArg (gluedSignedTree S r).vertexState (gluedSwapIso_rightRoot S.graph r).symm
  ext g; obtain ⟨f, rfl⟩ := (isoDartEquiv φ).surjective g
  rw [hv_eq, szegedyWalk_pow_mulVec_comp_iso φ hsign (1 / 2) (2 * d),
    gluedSignedTree_szegedyWalk_pow_two_mul_leftRoot h, hl_eq]
  simp

/-- Period-`4d` state revival at `r₁`: `(U_{1/2})^{4d} |r₁⟩ = |r₁⟩`. -/
theorem gluedSignedTree_szegedyWalk_pow_four_mul_leftRoot
    (h : IsAlternatingUniformSignedTree S r d levelSign) :
    (((gluedSignedTree S r).szegedyWalk (1 / 2)) ^ (4 * d)).mulVec
        ((gluedSignedTree S r).vertexState (gluedLeftRoot S.graph r)) =
      (gluedSignedTree S r).vertexState (gluedLeftRoot S.graph r) := by
  have hexp : 4 * d = 2 * d + 2 * d := by omega
  rw [hexp, pow_add, ← Matrix.mulVec_mulVec,
    gluedSignedTree_szegedyWalk_pow_two_mul_leftRoot h,
    gluedSignedTree_szegedyWalk_pow_two_mul_rightRoot h]

/-- Both roots of `gluedSignedTree S r` have positive degree. -/
theorem gluedSignedTree_degree_roots_pos (h : IsAlternatingUniformSignedTree S r d levelSign) :
    0 < (gluedSignedTree S r).graph.degree (gluedLeftRoot S.graph r) ∧
      0 < (gluedSignedTree S r).graph.degree (gluedRightRoot S.graph r) := by
  obtain ⟨c, hc⟩ := h.childrenFinset_nonempty_of_dist_lt
    (u := r) (by rw [SimpleGraph.dist_self]; exact h.depth_pos)
  have hadj : S.graph.Adj r c := (h.isTree.mem_childrenFinset_iff.mp hc).adj
  refine ⟨?_, ?_⟩
  · rw [← (gluedSignedTree S r).graph.card_neighborFinset_eq_degree, Finset.card_pos]
    refine ⟨embedLeft S.graph r c, (mem_neighborFinset _ _ _).mpr ?_⟩
    rw [gluedSignedTree_graph, ← embedLeft_root]
    exact (embedLeft S.graph r).map_adj_iff.mpr hadj
  · rw [← (gluedSignedTree S r).graph.card_neighborFinset_eq_degree, Finset.card_pos]
    refine ⟨embedRight S.graph r c, (mem_neighborFinset _ _ _).mpr ?_⟩
    rw [gluedSignedTree_graph, ← embedRight_root]
    exact (embedRight S.graph r).map_adj_iff.mpr hadj

/-- `gluedSignedTree S r` exhibits Perfect State Transfer between `r₁` and `r₂` at `α = 1 / 2` and
arrival time `t = 2 * d`. -/
theorem gluedSignedTree_hasPST_roots (h : IsAlternatingUniformSignedTree S r d levelSign) :
    (gluedSignedTree S r).HasPST (1 / 2) (gluedLeftRoot S.graph r) (gluedRightRoot S.graph r)
      (2 * d) := by
  obtain ⟨hdegL, hdegR⟩ := gluedSignedTree_degree_roots_pos h
  rw [SignedSimpleGraph.hasPST_iff]
  exact ⟨hdegL, hdegR, 1, norm_one, by
    rw [one_smul]; exact gluedSignedTree_szegedyWalk_pow_two_mul_leftRoot h⟩

/-- Periodic Perfect State Transfer between `r₁` and `r₂` at all times `(4 * k + 2) * d`. -/
theorem gluedSignedTree_hasPST_roots_periodic (h : IsAlternatingUniformSignedTree S r d levelSign)
    (k : ℕ) :
    (gluedSignedTree S r).HasPST (1 / 2) (gluedLeftRoot S.graph r) (gluedRightRoot S.graph r)
      ((4 * k + 2) * d) := by
  obtain ⟨hdegL, hdegR⟩ := gluedSignedTree_degree_roots_pos h
  have hpow : (((gluedSignedTree S r).szegedyWalk (1 / 2)) ^ ((4 * k + 2) * d)).mulVec
      ((gluedSignedTree S r).vertexState (gluedLeftRoot S.graph r)) =
      (gluedSignedTree S r).vertexState (gluedRightRoot S.graph r) := by
    induction k with
    | zero => simpa using gluedSignedTree_szegedyWalk_pow_two_mul_leftRoot h
    | succ k ih =>
      have hexp : (4 * (k + 1) + 2) * d = (4 * k + 2) * d + 4 * d := by ring
      rw [hexp, pow_add, ← Matrix.mulVec_mulVec,
        gluedSignedTree_szegedyWalk_pow_four_mul_leftRoot h, ih]
  rw [SignedSimpleGraph.hasPST_iff]
  exact ⟨hdegL, hdegR, 1, norm_one, by rwa [one_smul]⟩

/-- Existential Perfect State Transfer corollary: `gluedSignedTree S r` admits PST between its
roots at `α = 1 / 2`. -/
theorem gluedSignedTree_admitsPST_roots (h : IsAlternatingUniformSignedTree S r d levelSign) :
    (gluedSignedTree S r).AdmitsPST (1 / 2) (gluedLeftRoot S.graph r)
      (gluedRightRoot S.graph r) :=
  ((gluedSignedTree S r).admitsPST_iff).mpr ⟨2 * d, gluedSignedTree_hasPST_roots h⟩

end SubtreeAndPST

section IntrinsicPST

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Intrinsic Perfect State Transfer theorem directly in terms of the three tree hypotheses without
an auxiliary `levelSign` function parameter: on any nontrivial finite rooted signed tree `(S, r)`
where (1) all rooted leaves have equal distance from `r`, (2) edges at the same child depth share
the same sign, and (3) consecutive parent-child edges have opposite signs, `gluedSignedTree S r`
admits Perfect State Transfer between its roots at `α = 1 / 2`. -/
theorem gluedSignedTree_admitsPST_of_alternating_levels (S : SignedSimpleGraph V)
    [DecidableRel S.graph.Adj] (r : V) [Nontrivial V] (hT : S.graph.IsTree)
    (heq_dist : ∀ l₁ l₂ : V, IsRootedLeaf S.graph r l₁ → IsRootedLeaf S.graph r l₂ →
      S.graph.dist r l₁ = S.graph.dist r l₂)
    (hsame_level : ∀ u₁ v₁ u₂ v₂ : V, hT.IsChild r u₁ v₁ → hT.IsChild r u₂ v₂ →
      S.graph.dist r v₁ = S.graph.dist r v₂ → S.sign s(u₁, v₁) = S.sign s(u₂, v₂))
    (halt_level : ∀ u v w : V, hT.IsChild r u v → hT.IsChild r v w →
      S.sign s(v, w) ≠ S.sign s(u, v)) :
    (gluedSignedTree S r).AdmitsPST (1 / 2) (gluedLeftRoot S.graph r)
      (gluedRightRoot S.graph r) := by
  classical
  obtain ⟨v₀, hv₀⟩ := exists_ne r
  obtain ⟨l₀, hl₀_mem, hl₀_max⟩ := (Finset.univ : Finset V).exists_max_image
    (fun w ↦ S.graph.dist r w) ⟨v₀, Finset.mem_univ v₀⟩
  have hl₀_ne : l₀ ≠ r := by
    rintro rfl
    have hpos : 0 < S.graph.dist l₀ v₀ := hT.connected.pos_dist_of_ne hv₀.symm
    have hle := hl₀_max v₀ (Finset.mem_univ v₀)
    rw [SimpleGraph.dist_self] at hle; omega
  have hl₀_leaf : IsRootedLeaf S.graph r l₀ := by
    rw [isRootedLeaf_iff_children_eq_empty hT]
    refine ⟨hl₀_ne, ?_⟩
    ext w; simp only [IsTree.mem_children_iff, Set.mem_empty_iff_false, iff_false]; intro hc
    have hle := hl₀_max w (Finset.mem_univ w)
    have hlen := (hT.isChild_iff_adj_and_dist_eq.mp hc).2; omega
  set d := S.graph.dist r l₀
  have hd_pos : 0 < d := hT.connected.pos_dist_of_ne hl₀_ne.symm
  let levelSign : ℕ → Graph.Sign := fun k ↦
    if h : ∃ u v : V, hT.IsChild r u v ∧ S.graph.dist r v = k then
      S.sign s(h.choose, h.choose_spec.choose)
    else .pos
  have hex_level : ∀ k : ℕ, 1 ≤ k → k ≤ d →
      ∃ u v : V, hT.IsChild r u v ∧ S.graph.dist r v = k := by
    intro k hk1 hkd
    have hback : ∀ m : ℕ, m ≤ d → ∃ v : V, hT.IsAncestor r v l₀ ∧ S.graph.dist r v = d - m := by
      intro m hm
      induction m with
      | zero => exact ⟨l₀, hT.isAncestor_refl r l₀, by omega⟩
      | succ m ih =>
        obtain ⟨v, hvl₀, hdv⟩ := ih (by omega)
        have hv_ne : v ≠ r := by rintro rfl; rw [SimpleGraph.dist_self] at hdv; omega
        have hp := hT.isChild_treeParent hv_ne
        refine ⟨hT.treeParent r v, hT.isAncestor_trans hp.isAncestor hvl₀, ?_⟩
        have hlen := (hT.isChild_iff_adj_and_dist_eq.mp hp).2; omega
    obtain ⟨v, _, hdv⟩ := hback (d - k) (by omega)
    have hv_ne : v ≠ r := by rintro rfl; rw [SimpleGraph.dist_self] at hdv; omega
    exact ⟨hT.treeParent r v, v, hT.isChild_treeParent hv_ne, by omega⟩
  have hbundle : IsAlternatingUniformSignedTree S r d levelSign :=
    { isTree := hT
      depth_pos := hd_pos
      exists_rootedLeaf := ⟨l₀, hl₀_leaf⟩
      dist_eq_of_isRootedLeaf := fun v hv ↦ heq_dist v l₀ hv hl₀_leaf
      sign_eq_levelSign := fun u v hcv ↦ by
        have hex : ∃ u' v' : V, hT.IsChild r u' v' ∧ S.graph.dist r v' = S.graph.dist r v :=
          ⟨u, v, hcv, rfl⟩
        simp only [levelSign, hex, ↓reduceDIte]
        exact hsame_level u v hex.choose hex.choose_spec.choose hcv
          hex.choose_spec.choose_spec.1 hex.choose_spec.choose_spec.2.symm
      levelSign_ne := fun k hk1 hkd ↦ by
        obtain ⟨v, w, hvw, hdw⟩ := hex_level (k + 1) (by omega) (by omega)
        have hv_ne : v ≠ r := by
          rintro rfl
          rw [(hT.isChild_iff_adj_and_dist_eq.mp hvw).2, SimpleGraph.dist_self] at hdw; omega
        have hpv := hT.isChild_treeParent hv_ne
        have hdv : S.graph.dist r v = k := by
          have := (hT.isChild_iff_adj_and_dist_eq.mp hvw).2; omega
        have hs1 : S.sign s(hT.treeParent r v, v) = levelSign k := by
          have hex : ∃ u' v' : V, hT.IsChild r u' v' ∧ S.graph.dist r v' = k :=
            ⟨hT.treeParent r v, v, hpv, hdv⟩
          simp only [levelSign, hex, ↓reduceDIte]
          exact hsame_level _ v hex.choose hex.choose_spec.choose hpv
            hex.choose_spec.choose_spec.1 (hdv.trans hex.choose_spec.choose_spec.2.symm)
        have hs2 : S.sign s(v, w) = levelSign (k + 1) := by
          have hex : ∃ u' v' : V, hT.IsChild r u' v' ∧ S.graph.dist r v' = k + 1 :=
            ⟨v, w, hvw, hdw⟩
          simp only [levelSign, hex, ↓reduceDIte]
          exact hsame_level v w hex.choose hex.choose_spec.choose hvw
            hex.choose_spec.choose_spec.1 (hdw.trans hex.choose_spec.choose_spec.2.symm)
        rw [← hs2, ← hs1]
        exact halt_level (hT.treeParent r v) v w hpv hvw }
  exact gluedSignedTree_admitsPST_roots hbundle

end IntrinsicPST

section Router

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} {levelSign : ℕ → Graph.Sign}

/-- Canonical single-destination `QuantumRouter` built from the coined Szegedy walk at `α = 1 / 2`
on `gluedSignedTree S r`, routing from `r₁` to `r₂`. -/
def gluedTreeQuantumRouter (S : SignedSimpleGraph V) [DecidableRel S.graph.Adj] (r : V)
    (h : IsAlternatingUniformSignedTree S r d levelSign) :
    QuantumRouter (EuclideanSpace ℂ (gluedSignedTree S r).graph.Dart) Unit Unit where
  source := WithLp.toLp 2 ((gluedSignedTree S r).vertexState (gluedLeftRoot S.graph r))
  norm_source :=
    (gluedSignedTree S r).norm_toLp_vertexState (gluedSignedTree_degree_roots_pos h).1
  dest _ := WithLp.toLp 2 ((gluedSignedTree S r).vertexState (gluedRightRoot S.graph r))
  orthonormal_dest :=
    ⟨fun _ ↦ (gluedSignedTree S r).norm_toLp_vertexState (gluedSignedTree_degree_roots_pos h).2,
      fun i j hij ↦ False.elim (hij (Subsingleton.elim i j))⟩
  evol _ := (gluedSignedTree S r).szegedyWalkEquiv (1 / 2) (by norm_num) (by norm_num)

/-- `gluedTreeQuantumRouter` forwards `r₁` to `r₂` at `t = 2 * d` with zero global phase `θ = 0`. -/
theorem gluedTreeQuantumRouter_forwardsWithPhase (S : SignedSimpleGraph V)
    [DecidableRel S.graph.Adj] (r : V) (h : IsAlternatingUniformSignedTree S r d levelSign) :
    (gluedTreeQuantumRouter S r h).ForwardsWithPhase () () (2 * d) 0 := by
  rw [QuantumRouter.forwardsWithPhase_iff, QuantumRouter.evolvedSource_def]
  ext e
  have hpow := (gluedSignedTree S r).szegedyWalkEquiv_pow_ofLp (1 / 2) (by norm_num)
    (by norm_num) (2 * d) (gluedTreeQuantumRouter S r h).source
  change ((((gluedTreeQuantumRouter S r h).evol ()).toLinearMap ^ (2 * d))
      (gluedTreeQuantumRouter S r h).source).ofLp e =
    (Complex.exp (Complex.I * (0 : ℂ)) • (gluedTreeQuantumRouter S r h).dest ()).ofLp e
  rw [show (gluedTreeQuantumRouter S r h).evol () =
    (gluedSignedTree S r).szegedyWalkEquiv (1 / 2) (by norm_num) (by norm_num) from rfl, hpow]
  change (((gluedSignedTree S r).szegedyWalk (1 / 2) ^ (2 * d)).mulVec
      ((gluedSignedTree S r).vertexState (gluedLeftRoot S.graph r))) e = _
  rw [gluedSignedTree_szegedyWalk_pow_two_mul_leftRoot h]
  simp [gluedTreeQuantumRouter]

/-- `gluedTreeQuantumRouter` satisfies all three deterministic quantum routing axioms. -/
theorem gluedTreeQuantumRouter_isDeterministic (S : SignedSimpleGraph V)
    [DecidableRel S.graph.Adj] (r : V) (h : IsAlternatingUniformSignedTree S r d levelSign) :
    (gluedTreeQuantumRouter S r h).IsDeterministic := by
  rw [QuantumRouter.isDeterministic_iff_forall_forwardsTo]
  exact fun _ ↦ ⟨(), 2 * d,
    (QuantumRouter.forwardsTo_iff).mpr ⟨0, gluedTreeQuantumRouter_forwardsWithPhase S r h⟩⟩

end Router

end Papers.arxiv_2609_39890
