module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Bhore, Hsien-Chih Chang, Jonathan
   Conroy, Arnold Filtser, Eunjin Oh, Nicole Wein, Da Wei Zheng, "DAG Covers for Structured
   Graphs: The Steiner Point Effect", arXiv:2604.04186, https://arxiv.org/abs/2604.04186.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04186.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Balanced Separator Centroid Decomposition Tree

Builds a balanced-separator centroid decomposition tree `CentroidTree V` for any finite simple
graph `G` of treewidth `tw` via a direct Helly-property balanced-separator theorem on a tree
decomposition from `PaperLib.Combinatorics.GraphMinor.Treewidth`.

Provides:
- logarithmic height `≤ Nat.log 2 n + 1`,
- unique home-bag assignment and vertex depth strictly increasing down the tree,
- walk-splitting at the highest separator bag intersecting a walk,
- contiguous DFS preorder permutation `σ : V ≃ Fin n` (for Theorem 3 pathwidth), and
- ancestor-bag tree decomposition of width `≤ height * (tw + 1) - 1` (for the Remark on Theorem 2).

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2604_04186

universe u

/-- A finite rooted tree whose nodes carry vertex separator bags `bag : Finset V`. -/
inductive CentroidTree (V : Type u) : Type u
  | node (bag : Finset V) (k : ℕ) (children : Fin k → CentroidTree V) : CentroidTree V

namespace CentroidTree

variable {V : Type u}

/-- The root bag of a centroid tree. -/
def rootBag : CentroidTree V → Finset V
  | .node bag _ _ => bag

@[simp]
lemma rootBag_node (bag : Finset V) (k : ℕ) (children : Fin k → CentroidTree V) :
    (CentroidTree.node bag k children).rootBag = bag := by
  unfold rootBag; rfl

/-- All vertices appearing in any bag of the centroid tree. -/
noncomputable def verts : CentroidTree V → Finset V
  | .node bag _ children => by
      classical
      exact bag ∪ Finset.univ.biUnion fun j ↦ (children j).verts

/-- Number of levels in the centroid tree (a leaf has height `1`). -/
def height : CentroidTree V → ℕ
  | .node _ _ children => 1 + Finset.univ.sup fun j ↦ (children j).height

/-- Depth-first preorder listing of vertices (root bag followed by children in order). -/
noncomputable def preorder : CentroidTree V → List V
  | .node bag k children =>
      bag.toList ++ (List.finRange k).flatMap fun j ↦ (children j).preorder

/-- Node addresses in a `CentroidTree V`. -/
inductive Node : CentroidTree V → Type u
  | root {T : CentroidTree V} : Node T
  | child {bag k children} (j : Fin k) (p : Node (children j)) : Node (.node bag k children)

namespace Node

/-- Subtree rooted at node `p`. -/
def subtree : {T : CentroidTree V} → Node T → CentroidTree V
  | T, .root => T
  | .node _ _ _, .child _ p => p.subtree

/-- Separator bag at node `p`. -/
def bag {T : CentroidTree V} (p : Node T) : Finset V := p.subtree.rootBag

/-- Vertex set of the subtree rooted at `p`. -/
noncomputable def verts {T : CentroidTree V} (p : Node T) : Finset V := p.subtree.verts

@[simp]
lemma bag_root {bag : Finset V} {k : ℕ} {children : Fin k → CentroidTree V} :
    (Node.root (T := .node bag k children)).bag = bag := by
  unfold Node.bag Node.subtree rootBag; rfl

@[simp]
lemma bag_child {bag : Finset V} {k : ℕ} {children : Fin k → CentroidTree V}
    (j : Fin k) (p : Node (children j)) :
    (Node.child (bag := bag) j p).bag = p.bag := by
  simp only [Node.bag, Node.subtree]

@[simp]
lemma verts_root {T : CentroidTree V} :
    (Node.root (T := T)).verts = T.verts := by
  simp only [Node.verts, Node.subtree]

@[simp]
lemma verts_child {bag : Finset V} {k : ℕ} {children : Fin k → CentroidTree V}
    (j : Fin k) (p : Node (children j)) :
    (Node.child (bag := bag) j p).verts = p.verts := by
  simp only [Node.verts, Node.subtree]

/-- Depth of node `p` (`root` has depth `0`). -/
def depth : {T : CentroidTree V} → Node T → ℕ
  | _, .root => 0
  | _, .child _ p => p.depth + 1

/-- Union of all separator bags on the root-to-`p` path in `T`. -/
noncomputable def ancBag : {T : CentroidTree V} → Node T → Finset V
  | T, .root => T.rootBag
  | .node bag _ _, .child _ p => by
      classical
      exact bag ∪ p.ancBag

lemma ancBag_root {T : CentroidTree V} : (Node.root (T := T)).ancBag = T.rootBag := by
  unfold ancBag; rfl

lemma finite_node (T : CentroidTree V) : Finite (Node T) := by
  induction T with
  | node bag k children ih =>
    let f : Unit ⊕ (Σ j : Fin k, Node (children j)) → Node (.node bag k children)
      | .inl () => .root
      | .inr ⟨j, p⟩ => .child j p
    have hf : Function.Surjective f := by
      intro p
      cases p with
      | root => exact ⟨.inl (), rfl⟩
      | child j q => exact ⟨.inr ⟨j, q⟩, rfl⟩
    have : ∀ j : Fin k, Finite (Node (children j)) := ih
    exact Finite.of_surjective f hf

lemma depth_lt_height {T : CentroidTree V} (p : Node T) : p.depth < T.height := by
  induction p with
  | @root T =>
    cases T
    unfold depth height; omega
  | @child bag k children j q ih =>
    change q.depth + 1 < 1 + Finset.univ.sup fun i : Fin k ↦ (children i).height
    have hle : (children j).height ≤ Finset.univ.sup fun i : Fin k ↦ (children i).height :=
      Finset.le_sup (f := fun i : Fin k ↦ (children i).height) (Finset.mem_univ j)
    omega

lemma bag_subset_ancBag {T : CentroidTree V} (p : Node T) : p.bag ⊆ p.ancBag := by
  classical
  induction p with
  | @root T =>
    rw [ancBag_root]
    unfold bag subtree
    exact Finset.Subset.refl _
  | child _ q ih =>
    change q.bag ⊆ _ ∪ q.ancBag
    exact ih.trans Finset.subset_union_right

lemma bag_subset_verts {T : CentroidTree V} (p : Node T) : p.bag ⊆ p.verts := by
  classical
  cases h : p.subtree with
  | node b k ch =>
    unfold bag verts CentroidTree.rootBag CentroidTree.verts
    rw [h]
    exact Finset.subset_union_left

lemma card_ancBag_le {T : CentroidTree V} {tw : ℕ} (p : Node T)
    (hbag : ∀ q : Node T, q.bag.card ≤ tw + 1) :
    p.ancBag.card ≤ (p.depth + 1) * (tw + 1) := by
  classical
  induction p with
  | @root T =>
    rw [ancBag_root]
    have h0 := hbag .root
    unfold bag subtree at h0
    unfold depth
    omega
  | @child b k ch j q ih =>
    have hroot : b.card ≤ tw + 1 := by simpa using hbag .root
    have hsub : q.ancBag.card ≤ (q.depth + 1) * (tw + 1) :=
      ih fun r ↦ hbag (.child j r)
    have hu : (b ∪ q.ancBag).card ≤ b.card + q.ancBag.card := Finset.card_union_le _ _
    change (b ∪ q.ancBag).card ≤ (q.depth + 1 + 1) * (tw + 1)
    nlinarith

/-- Underlying undirected tree graph on `Node T` connecting each node to its children. -/
def treeAdj : {T : CentroidTree V} → Node T → Node T → Prop
  | .node _ _ _, .root, .child _ p => p = .root
  | .node _ _ _, .child _ p, .root => p = .root
  | .node _ _ _, .child j₁ p₁, .child j₂ p₂ => ∃ h : j₁ = j₂, treeAdj p₁ (h ▸ p₂)
  | _, _, _ => False

lemma treeAdj_symm {T : CentroidTree V} {p q : Node T} (h : treeAdj p q) : treeAdj q p := by
  induction T with
  | node bag k children ih =>
    cases p with
    | root => cases q with
      | root => exact h
      | child j r => exact h
    | child j₁ p₁ => cases q with
      | root => exact h
      | child j₂ p₂ =>
        rcases h with ⟨rfl, h'⟩
        exact ⟨rfl, ih j₁ h'⟩

lemma treeAdj_irrefl {T : CentroidTree V} (p : Node T) : ¬ treeAdj p p := by
  induction T with
  | node bag k children ih =>
    cases p with
    | root => intro h; exact h
    | child j q => rintro ⟨_, h⟩; exact ih j q h

/-- Simple graph structure on `Node T`. -/
def treeGraph (T : CentroidTree V) : SimpleGraph (Node T) where
  Adj := treeAdj
  symm := ⟨fun _ _ h ↦ treeAdj_symm h⟩
  loopless := ⟨treeAdj_irrefl⟩

lemma treeGraph_connected (T : CentroidTree V) : (treeGraph T).Connected := by
  induction T with
  | node bag k children ih =>
    have hreach_root : ∀ p : Node (.node bag k children),
        (treeGraph (.node bag k children)).Reachable .root p := by
      intro p
      cases p with
      | root => exact .refl _
      | child j q =>
        have hstep : (treeGraph (.node bag k children)).Adj .root (.child j .root) := rfl
        have hsub : (treeGraph (children j)).Reachable .root q := (ih j).preconnected .root q
        have hmap : ∀ {a b : Node (children j)},
            (treeGraph (children j)).Reachable a b →
            (treeGraph (.node bag k children)).Reachable (.child j a) (.child j b) := by
          intro a b hab
          let f : treeGraph (children j) →g treeGraph (.node bag k children) :=
            { toFun := Node.child j
              map_rel' := fun h ↦ ⟨rfl, h⟩ }
          exact hab.map f
        exact hstep.reachable.trans (hmap hsub)
    have : Nonempty (Node (.node bag k children)) := ⟨.root⟩
    exact ⟨fun p q ↦ (hreach_root p).symm.trans (hreach_root q)⟩

lemma treeGraph_isTree (T : CentroidTree V) : (treeGraph T).IsTree := by
  classical
  induction T with
  | node bag k children ih =>
    refine ⟨treeGraph_connected _, ?_⟩
    intro v c hc
    have havoid : ∀ {x y : Node (.node bag k children)}
        (w : (treeGraph (.node bag k children)).Walk x y),
        Node.root ∉ w.support →
        ∀ {j₁ j₂ : Fin k} {a : Node (children j₁)} {b : Node (children j₂)},
          x = .child j₁ a → y = .child j₂ b →
          ∃ (hjj : j₁ = j₂) (w' : (treeGraph (children j₁)).Walk a (hjj ▸ b)),
            w'.length = w.length ∧
            w'.support.map (Node.child j₁) = w.support ∧
            w'.edges.map (Sym2.map (Node.child j₁)) = w.edges := by
      intro x y w
      induction w with
      | nil =>
        intro _ j₁ j₂ a b hx hy
        rw [hx] at hy
        cases hy
        exact ⟨rfl, .nil, rfl, by simp [hx], by simp⟩
      | @cons x₁ x₂ x₃ h₁₂ w' ihw =>
        intro hnot j₁ j₂ a b hx hy
        subst hx
        have hx₂_ne : x₂ ≠ .root := fun h ↦ hnot (by
          rw [SimpleGraph.Walk.support_cons, List.mem_cons]
          exact Or.inr (h ▸ w'.start_mem_support))
        cases x₂ with
        | root => exact (hx₂_ne rfl).elim
        | child j' a' =>
          rcases h₁₂ with ⟨rfl, hadj'⟩
          have hadj'' : (treeGraph (children j₁)).Adj a a' := hadj'
          have hnot' : Node.root ∉ w'.support := fun h ↦
            hnot (List.mem_cons_of_mem _ h)
          obtain ⟨rfl, wsub, hlen, hsup, hedg⟩ := ihw hnot' rfl hy
          refine ⟨rfl, .cons hadj'' wsub, ?_, ?_, ?_⟩
          · rw [SimpleGraph.Walk.length_cons, hlen]; rfl
          · rw [SimpleGraph.Walk.support_cons, List.map_cons, hsup]; rfl
          · rw [SimpleGraph.Walk.edges_cons, List.map_cons, hedg]; rfl
    by_cases hroot : Node.root ∈ c.support
    · have hc' : (c.rotate .root hroot).IsCycle := hc.rotate hroot
      generalize c.rotate .root hroot = c' at hc'
      have hlen3 : 3 ≤ c'.length := hc'.three_le_length
      cases c' with
      | nil => simp at hlen3
      | @cons _ x₁ _ hrx₁ rest =>
        cases x₁ with
        | root => exact treeAdj_irrefl .root hrx₁
        | child j₁ q₁ =>
          have hq₁ : q₁ = .root := hrx₁
          subst hq₁
          have hrest_len : 2 ≤ rest.length := by
            rw [SimpleGraph.Walk.length_cons] at hlen3; omega
          cases hrev : rest.reverse with
          | @cons _ x₂ _ hrx₂ tail =>
            cases x₂ with
            | root => exact treeAdj_irrefl .root hrx₂
            | child j₂ q₂ =>
              have hq₂ : q₂ = .root := hrx₂
              subst hq₂
              have hnd : rest.support.Nodup := by
                simpa [SimpleGraph.Walk.support_cons] using hc'.support_nodup
              have htail_no_root : Node.root ∉ tail.support := by
                have hrev_sup : rest.reverse.support = rest.support.reverse :=
                  SimpleGraph.Walk.support_reverse rest
                rw [hrev] at hrev_sup
                have hnd_rev : rest.support.reverse.Nodup := List.nodup_reverse.mpr hnd
                rw [← hrev_sup, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd_rev
                exact hnd_rev.1
              obtain ⟨rfl, _, _, _, _⟩ := havoid tail htail_no_root rfl rfl
              have htail_len : 1 ≤ tail.length := by
                have h1 := congrArg SimpleGraph.Walk.length hrev
                simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at h1
                omega
              have htail_nodup : tail.support.Nodup := by
                have hrev_sup := SimpleGraph.Walk.support_reverse rest
                rw [hrev] at hrev_sup
                have hnd_rev : rest.support.reverse.Nodup := List.nodup_reverse.mpr hnd
                rw [← hrev_sup, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd_rev
                exact hnd_rev.2
              cases tail with
              | nil => simp at htail_len
              | cons _ tail' =>
                rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at htail_nodup
                exact htail_nodup.1 tail'.end_mem_support
    · cases v with
      | root => exact hroot c.start_mem_support
      | child j a =>
        obtain ⟨_, wsub, hlen_w, hsup_w, hedg_w⟩ := havoid c hroot rfl rfl
        have hwsub_cycle : wsub.IsCycle := by
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · refine ⟨?_⟩
            have hed := hc.edges_nodup
            rw [← hedg_w] at hed
            exact hed.of_map _
          · intro hnil
            have : wsub.length = 0 := by cases hnil; rfl
            have := hc.three_le_length
            omega
          · have htail_map : wsub.support.tail.map (Node.child j) = c.support.tail := by
              rw [← hsup_w, List.map_tail]
            exact (htail_map ▸ hc.support_nodup).of_map _
        exact (ih j).isAcyclic wsub hwsub_cycle

end Node

/-- Validity of a centroid decomposition tree `T` for simple graph `G` with bag bound `tw + 1`
covering vertex set `A`. -/
def IsValid (G : SimpleGraph V) (tw : ℕ) : CentroidTree V → Finset V → Prop
  | .node bag k children, A =>
      bag ⊆ A ∧
      bag.card ≤ tw + 1 ∧
      (∀ j : Fin k, (children j).verts.Nonempty ∧
        (children j).verts ⊆ A ∧
        Disjoint bag (children j).verts ∧
        2 * (children j).verts.card ≤ A.card ∧
        IsValid G tw (children j) (children j).verts) ∧
      (∀ i j : Fin k, i ≠ j → Disjoint (children i).verts (children j).verts) ∧
      (∀ v : V, v ∈ A ↔ v ∈ bag ∨ ∃ j : Fin k, v ∈ (children j).verts) ∧
      (∀ i j : Fin k, i ≠ j → ∀ u ∈ (children i).verts, ∀ w ∈ (children j).verts, ¬ G.Adj u w)

lemma IsValid.verts_eq {G : SimpleGraph V} {tw : ℕ} {T : CentroidTree V} {A : Finset V}
    (h : T.IsValid G tw A) : T.verts = A := by
  classical
  cases T with
  | node bag k children =>
    rcases h with ⟨_, _, _, _, hcov, _⟩
    ext v
    simp only [verts, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact (hcov v).symm

lemma IsValid.node_verts_subset {G : SimpleGraph V} {tw : ℕ} {T : CentroidTree V} {A : Finset V}
    (h : T.IsValid G tw A) (p : T.Node) : p.verts ⊆ A := by
  induction p generalizing A with
  | root => rw [Node.verts_root, h.verts_eq]
  | child j q ih =>
    rcases h with ⟨_, _, hch, _, _, _⟩
    exact (ih (hch j).2.2.2.2).trans (hch j).2.1

lemma IsValid.node_bag_subset {G : SimpleGraph V} {tw : ℕ} {T : CentroidTree V} {A : Finset V}
    (h : T.IsValid G tw A) (p : T.Node) : p.bag ⊆ A :=
  (Node.bag_subset_verts p).trans (h.node_verts_subset p)

lemma IsValid.bag_card_le {G : SimpleGraph V} {tw : ℕ} {T : CentroidTree V} {A : Finset V}
    (h : T.IsValid G tw A) (p : T.Node) : p.bag.card ≤ tw + 1 := by
  induction p generalizing A with
  | @root T =>
    cases T with
    | node bag k children =>
      rcases h with ⟨_, hb, _, _, _, _⟩
      simpa using hb
  | child j q ih =>
    rcases h with ⟨_, _, hch, _, _, _⟩
    exact ih (hch j).2.2.2.2

lemma IsValid.height_le {G : SimpleGraph V} {tw : ℕ} {T : CentroidTree V} {A : Finset V}
    (h : T.IsValid G tw A) (hA : A.Nonempty) : T.height ≤ Nat.log 2 A.card + 1 := by
  induction T generalizing A with
  | node bag k children ih =>
    rcases h with ⟨_, _, hch, _, _, _⟩
    unfold height
    have hsup : (Finset.univ.sup fun j : Fin k ↦ (children j).height) ≤ Nat.log 2 A.card := by
      rw [Finset.sup_le_iff]
      intro j _
      obtain ⟨hne, _, _, hhalf, hval⟩ := hch j
      have hsub := ih j hval hne
      have hpos_j : 0 < (children j).verts.card := hne.card_pos
      have hlog : Nat.log 2 (children j).verts.card + 1 ≤ Nat.log 2 A.card := by
        have h1 : 2 ^ (Nat.log 2 (children j).verts.card + 1) ≤ A.card := by
          rw [pow_succ']
          have hpow := Nat.pow_log_le_self 2 (Nat.ne_of_gt hpos_j)
          omega
        exact Nat.le_log_of_pow_le (by norm_num) h1
      omega
    omega

lemma IsValid.bag_disjoint_child {G : SimpleGraph V} {tw : ℕ}
    {bag : Finset V} {k : ℕ} {children : Fin k → CentroidTree V} {A : Finset V}
    (h : (CentroidTree.node bag k children).IsValid G tw A) (j : Fin k) :
    Disjoint bag (children j).verts :=
  (h.2.2.1 j).2.2.1

lemma IsValid.preorder_nodup_and_mem {G : SimpleGraph V} {tw : ℕ} {T : CentroidTree V}
    {A : Finset V} (h : T.IsValid G tw A) :
    T.preorder.Nodup ∧ ∀ v : V, v ∈ T.preorder ↔ v ∈ A := by
  induction T generalizing A with
  | node bag k children ih =>
    rcases h with ⟨hsub, _, hch, hdisj, hcov, _⟩
    have hch_ih : ∀ j : Fin k,
        (children j).preorder.Nodup ∧ ∀ v : V, v ∈ (children j).preorder ↔ v ∈ (children j).verts :=
      fun j ↦ ih j (hch j).2.2.2.2
    have hmem : ∀ v : V, v ∈ (CentroidTree.node bag k children).preorder ↔ v ∈ A := by
      intro v
      simp only [preorder, List.mem_append, Finset.mem_toList, List.mem_flatMap,
        List.mem_finRange, true_and]
      constructor
      · rintro (hb | ⟨j, hj⟩)
        · exact (hcov v).mpr (Or.inl hb)
        · exact (hcov v).mpr (Or.inr ⟨j, (hch_ih j).2 v |>.mp hj⟩)
      · intro hv
        rcases (hcov v).mp hv with hb | ⟨j, hj⟩
        · exact Or.inl hb
        · exact Or.inr ⟨j, (hch_ih j).2 v |>.mpr hj⟩
    refine ⟨?_, hmem⟩
    unfold preorder
    rw [List.nodup_append]
    refine ⟨bag.nodup_toList, ?_, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun j _ ↦ (hch_ih j).1, ?_⟩
      refine (List.nodup_finRange k).imp_of_mem ?_
      intro i j _ _ hij
      dsimp only [Function.onFun]
      rw [List.disjoint_iff_ne]
      intro a ha b hb hab
      subst hab
      have ha' := (hch_ih i).2 a |>.mp ha
      have hb' := (hch_ih j).2 a |>.mp hb
      exact Finset.disjoint_left.mp (hdisj i j hij) ha' hb'
    · intro a ha b hb hab
      subst hab
      rw [Finset.mem_toList] at ha
      rw [List.mem_flatMap] at hb
      obtain ⟨j, _, hj⟩ := hb
      have hj' := (hch_ih j).2 a |>.mp hj
      exact Finset.disjoint_left.mp (hch j).2.2.1 ha hj'

lemma IsValid.length_preorder {G : SimpleGraph V} {tw : ℕ} {T : CentroidTree V} {A : Finset V}
    (h : T.IsValid G tw A) : T.preorder.length = A.card := by
  classical
  obtain ⟨hnd, hmem⟩ := h.preorder_nodup_and_mem
  have h1 : T.preorder.toFinset = A := by
    ext v; simp [List.mem_toFinset, hmem]
  rw [← h1, List.toFinset_card_of_nodup hnd]

/-- Preorder bijection `V ≃ Fin (Fintype.card V)` induced by a valid centroid tree on `Finset.univ`.
-/
noncomputable def IsValid.preorderEquiv [Fintype V] {G : SimpleGraph V} {tw : ℕ}
    {T : CentroidTree V} (h : T.IsValid G tw Finset.univ) : V ≃ Fin (Fintype.card V) := by
  classical
  have hlen : T.preorder.length = Fintype.card V := by simpa using h.length_preorder
  obtain ⟨hnd, hmem⟩ := h.preorder_nodup_and_mem
  let toF : V → Fin (Fintype.card V) := fun v ↦
    ⟨T.preorder.idxOf v, by
      have := List.idxOf_lt_length_of_mem ((hmem v).mpr (Finset.mem_univ v)); omega⟩
  let invF : Fin (Fintype.card V) → V := fun i ↦ T.preorder[i.1]'(by omega)
  exact
    { toFun := toF
      invFun := invF
      left_inv := fun v ↦ List.getElem_idxOf _
      right_inv := fun i ↦ Fin.ext (hnd.idxOf_getElem i.1 (by omega)) }

lemma IsValid.preorderEquiv_symm_apply [Fintype V] {G : SimpleGraph V} {tw : ℕ}
    {T : CentroidTree V} (h : T.IsValid G tw Finset.univ) (i : Fin (Fintype.card V)) :
    h.preorderEquiv.symm i =
      T.preorder[i.1]'(by rw [h.length_preorder, Finset.card_univ]; exact i.2) := by
  unfold preorderEquiv; rfl

/-- Every node `p : T.Node` has its subtree vertex set `p.verts` forming a contiguous interval
`[l, l + p.verts.card)` in `T.preorder` (Section 4, Path Decomposition of Theorem 3). -/
theorem IsValid.exists_contiguous_interval {G : SimpleGraph V} {tw : ℕ}
    {T : CentroidTree V} {A : Finset V} (h : T.IsValid G tw A) (p : T.Node) :
    ∃ l : ℕ, l + p.verts.card ≤ T.preorder.length ∧
      ∀ (i : ℕ) (hi : i < T.preorder.length),
        T.preorder[i]'hi ∈ p.verts ↔ l ≤ i ∧ i < l + p.verts.card := by
  classical
  induction p generalizing A with
  | @root T =>
    refine ⟨0, by rw [Node.verts_root, h.verts_eq, h.length_preorder]; omega, ?_⟩
    intro i hi
    rw [Node.verts_root, h.verts_eq]
    have hmem := (h.preorder_nodup_and_mem.2 (T.preorder[i]'hi)).mp (List.getElem_mem hi)
    rw [h.length_preorder] at hi
    simp [hmem, hi]
  | @child bag k children j q ih =>
    rcases h with ⟨hsub, hcard, hch, hdisj, hcov, hadj⟩
    obtain ⟨lq, hlq_le, hlq_iff⟩ := ih (hch j).2.2.2.2
    have hsplit : (List.finRange k).flatMap (fun j' ↦ (children j').preorder) =
        ((List.finRange k).take j.1).flatMap (fun j' ↦ (children j').preorder) ++
        (children j).preorder ++
        ((List.finRange k).drop (j.1 + 1)).flatMap (fun j' ↦ (children j').preorder) := by
      have hfr : List.finRange k =
          (List.finRange k).take j.1 ++ [j] ++ (List.finRange k).drop (j.1 + 1) := by
        have h1 := List.take_append_drop j.1 (List.finRange k)
        have h2 : (List.finRange k).drop j.1 = j :: (List.finRange k).drop (j.1 + 1) := by
          rw [List.drop_eq_getElem_cons (by simp [j.2])]
          simp
        calc List.finRange k
            = (List.finRange k).take j.1 ++ (List.finRange k).drop j.1 := h1.symm
          _ = (List.finRange k).take j.1 ++ (j :: (List.finRange k).drop (j.1 + 1)) := by rw [h2]
          _ = (List.finRange k).take j.1 ++ [j] ++ (List.finRange k).drop (j.1 + 1) := by
              simp [List.append_assoc]
      conv_lhs => rw [hfr]
      simp [List.flatMap_append]
    let L₁ : List V := bag.toList ++
      ((List.finRange k).take j.1).flatMap (fun j' ↦ (children j').preorder)
    let L₂ : List V := (children j).preorder
    let L₃ : List V := ((List.finRange k).drop (j.1 + 1)).flatMap (fun j' ↦ (children j').preorder)
    have hpre_eq : (CentroidTree.node bag k children).preorder = L₁ ++ L₂ ++ L₃ := by
      simp only [preorder, hsplit, L₁, L₂, L₃, List.append_assoc]
    have hq_sub : q.verts ⊆ (children j).verts := (hch j).2.2.2.2.node_verts_subset q
    have hdisj_L₁ : ∀ v ∈ L₁, v ∉ q.verts := by
      intro v hv hvq
      have hvj : v ∈ (children j).verts := hq_sub hvq
      simp only [L₁, List.mem_append, Finset.mem_toList, List.mem_flatMap] at hv
      rcases hv with hb | ⟨j', hj'mem, hvj'⟩
      · exact Finset.disjoint_left.mp (hch j).2.2.1 hb hvj
      · have hj'lt : j'.1 < j.1 := by
          obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hj'mem
          rw [List.length_take] at hidx
          rw [List.getElem_take, List.getElem_finRange] at hget
          have : j'.1 = idx := by simpa using congrArg Fin.val hget.symm
          omega
        have hne : j' ≠ j := fun heq ↦ by rw [heq] at hj'lt; omega
        have hvj'' := ((hch j').2.2.2.2.preorder_nodup_and_mem.2 v).mp hvj'
        exact Finset.disjoint_left.mp (hdisj j' j hne) hvj'' hvj
    have hdisj_L₃ : ∀ v ∈ L₃, v ∉ q.verts := by
      intro v hv hvq
      have hvj : v ∈ (children j).verts := hq_sub hvq
      simp only [L₃, List.mem_flatMap] at hv
      obtain ⟨j', hj'mem, hvj'⟩ := hv
      have hj'gt : j.1 + 1 ≤ j'.1 := by
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hj'mem
        rw [List.length_drop] at hidx
        rw [List.getElem_drop, List.getElem_finRange] at hget
        have : j'.1 = j.1 + 1 + idx := by simpa using congrArg Fin.val hget.symm
        omega
      have hne : j' ≠ j := fun heq ↦ by rw [heq] at hj'gt; omega
      have hvj'' := ((hch j').2.2.2.2.preorder_nodup_and_mem.2 v).mp hvj'
      exact Finset.disjoint_left.mp (hdisj j' j hne) hvj'' hvj
    have hL₂_len : L₂.length = (children j).preorder.length := rfl
    refine ⟨L₁.length + lq, ?_, ?_⟩
    · rw [Node.verts_child, hpre_eq]
      have hlen_app : (L₁ ++ L₂ ++ L₃).length = L₁.length + L₂.length + L₃.length := by
        simp [List.length_append, add_assoc]
      rw [hlen_app]
      omega
    · intro i hi
      have hi' : i < (L₁ ++ L₂ ++ L₃).length := by rwa [← hpre_eq]
      have hget_eq : (CentroidTree.node bag k children).preorder[i]'hi =
          (L₁ ++ L₂ ++ L₃)[i]'hi' := by
        congr 1
      rw [hget_eq, Node.verts_child]
      by_cases hi1 : i < L₁.length
      · have helem : (L₁ ++ L₂ ++ L₃)[i]'hi' = L₁[i]'hi1 := by
          have hi12 : i < (L₁ ++ L₂).length := by rw [List.length_append]; omega
          rw [List.getElem_append_left hi12, List.getElem_append_left hi1]
        rw [helem]
        have hnot : L₁[i]'hi1 ∉ q.verts := hdisj_L₁ _ (List.getElem_mem hi1)
        constructor
        · intro hmem; exact (hnot hmem).elim
        · intro ⟨hle, _⟩; omega
      · push Not at hi1
        by_cases hi2 : i < L₁.length + L₂.length
        · have hi2' : i - L₁.length < L₂.length := by omega
          have helem : (L₁ ++ L₂ ++ L₃)[i]'hi' = L₂[i - L₁.length]'hi2' := by
            rw [List.getElem_append_left (by rw [List.length_append]; exact hi2),
              List.getElem_append_right hi1]
          rw [helem, hlq_iff (i - L₁.length) hi2']
          omega
        · push Not at hi2
          have hi3 : i - (L₁.length + L₂.length) < L₃.length := by
            rw [List.length_append, List.length_append] at hi'; omega
          have helem : (L₁ ++ L₂ ++ L₃)[i]'hi' = L₃[i - (L₁.length + L₂.length)]'hi3 := by
            rw [List.getElem_append_right (by rw [List.length_append]; exact hi2)]
            simp [List.length_append]
          rw [helem]
          have hnot : L₃[i - (L₁.length + L₂.length)]'hi3 ∉ q.verts :=
            hdisj_L₃ _ (List.getElem_mem hi3)
          constructor
          · intro hmem; exact (hnot hmem).elim
          · intro ⟨_, hlt⟩; omega

/-- Every vertex `v ∈ A` belongs to a unique node's bag in a valid centroid tree. -/
theorem IsValid.existsUnique_homeNode {G : SimpleGraph V} {tw : ℕ}
    {T : CentroidTree V} {A : Finset V} (h : T.IsValid G tw A) {v : V} (hv : v ∈ A) :
    ∃! p : T.Node, v ∈ p.bag := by
  induction T generalizing A with
  | node bag k children ih =>
    rcases h with ⟨hsub, hcard, hch, hdisj, hcov, hadj⟩
    rcases (hcov v).mp hv with hbag | ⟨j, hj⟩
    · refine ⟨.root, by simpa using hbag, ?_⟩
      intro q hq
      cases q with
      | root => rfl
      | child j' q' =>
        exfalso
        have hvj' : v ∈ (children j').verts := (hch j').2.2.2.2.node_bag_subset q' hq
        exact Finset.disjoint_left.mp (hch j').2.2.1 hbag hvj'
    · obtain ⟨p, hp, huniq⟩ := ih j (hch j).2.2.2.2 hj
      refine ⟨.child j p, hp, ?_⟩
      intro q hq
      cases q with
      | root =>
        have hq' : v ∈ bag := by simpa using hq
        exact (Finset.disjoint_left.mp (hch j).2.2.1 hq' hj).elim
      | child j' q' =>
        have hvj' : v ∈ (children j').verts := (hch j').2.2.2.2.node_bag_subset q' hq
        have hjj : j' = j := by
          by_contra hne
          exact Finset.disjoint_left.mp (hdisj j' j hne) hvj' hj
        subst hjj
        exact congrArg (Node.child j') (huniq q' hq)

/-- Depth of the unique home node of `v` in `T`. -/
noncomputable def IsValid.vertexDepth {G : SimpleGraph V} {tw : ℕ}
    {T : CentroidTree V} {A : Finset V} (h : T.IsValid G tw A) (v : V) : ℕ := by
  classical
  exact if hv : v ∈ A then (h.existsUnique_homeNode hv).choose.depth else 0

lemma IsValid.vertexDepth_eq_of_mem_bag {G : SimpleGraph V} {tw : ℕ}
    {T : CentroidTree V} {A : Finset V} (h : T.IsValid G tw A) {p : T.Node} {v : V}
    (hv : v ∈ p.bag) : h.vertexDepth v = p.depth := by
  classical
  have hvA : v ∈ A := h.node_bag_subset p hv
  unfold vertexDepth
  simp only [hvA, ↓reduceDIte]
  have huniq := (h.existsUnique_homeNode hvA).choose_spec.2 p hv
  rw [huniq]

/-- For every node `p`, every `z ∈ p.bag`, and every `v ∈ p.verts \ p.bag`,
`vertexDepth z < vertexDepth v` (strictly increasing down the centroid tree). -/
theorem IsValid.vertexDepth_lt_of_mem_verts_sdiff_bag {G : SimpleGraph V} {tw : ℕ}
    {T : CentroidTree V} {A : Finset V} (h : T.IsValid G tw A) {p : T.Node} {z v : V}
    (hz : z ∈ p.bag) (hv : v ∈ p.verts) (hv_not : v ∉ p.bag) :
    h.vertexDepth z < h.vertexDepth v := by
  rw [h.vertexDepth_eq_of_mem_bag hz]
  have hbelow : ∀ {T' : CentroidTree V} {A' : Finset V} (hT' : T'.IsValid G tw A')
      (r : T'.Node), v ∈ r.verts → v ∉ r.bag →
      ∃ q : T'.Node, v ∈ q.bag ∧ r.depth < q.depth := by
    intro T' A' hT' r
    induction r generalizing A' with
    | @root T' =>
      intro hv_v hv_nb
      cases T' with
      | node bag k children =>
        rw [Node.verts_root, hT'.verts_eq] at hv_v
        rw [Node.bag_root] at hv_nb
        rcases (hT'.2.2.2.2.1 v).mp hv_v with hbag | ⟨j, hj⟩
        · exact (hv_nb hbag).elim
        · obtain ⟨q, hq, _⟩ := (hT'.2.2.1 j).2.2.2.2.existsUnique_homeNode hj
          exact ⟨.child j q, hq, by simp [Node.depth]⟩
    | child j r' ihr' =>
      intro hv_v hv_nb
      obtain ⟨q, hq, hlt⟩ := ihr' (hT'.2.2.1 j).2.2.2.2 hv_v hv_nb
      exact ⟨.child j q, hq, by simp [Node.depth]; omega⟩
  obtain ⟨q, hq_bag, hlt⟩ := hbelow h p hv hv_not
  rw [h.vertexDepth_eq_of_mem_bag hq_bag]
  exact hlt

/-- Number of nodes `p : T.Node` whose subtree contains `v` is at most `T.height`. -/
theorem IsValid.card_nodes_containing_le {G : SimpleGraph V} {tw : ℕ}
    {T : CentroidTree V} {A : Finset V} (h : T.IsValid G tw A) (v : V) :
    ({p : T.Node | v ∈ p.verts}).ncard ≤ T.height := by
  classical
  induction T generalizing A with
  | node bag k children ih =>
    have hTvalid : (CentroidTree.node bag k children).IsValid G tw A := h
    rcases h with ⟨hsub, hcard, hch, hdisj, hcov, hadj⟩
    by_cases hv : v ∈ A
    · rcases (hcov v).mp hv with hbag | ⟨j, hj⟩
      · have hsub_set : {p : Node (.node bag k children) | v ∈ p.verts} ⊆ {.root} := by
          intro p hp
          cases p with
          | root => exact Set.mem_singleton _
          | child j' q' =>
            exfalso
            have hvj' : v ∈ (children j').verts := (hch j').2.2.2.2.node_verts_subset q' hp
            exact Finset.disjoint_left.mp (hch j').2.2.1 hbag hvj'
        have hle1 : ({p : Node (.node bag k children) | v ∈ p.verts}).ncard ≤ 1 := by
          calc ({p : Node (.node bag k children) | v ∈ p.verts}).ncard
              ≤ ({Node.root} : Set _).ncard := Set.ncard_le_ncard hsub_set (Set.finite_singleton _)
            _ = 1 := Set.ncard_singleton _
        unfold height; omega
      · have hsub_set : {p : Node (.node bag k children) | v ∈ p.verts} ⊆
            insert .root (Node.child j '' {q : Node (children j) | v ∈ q.verts}) := by
          intro p hp
          cases p with
          | root => exact Set.mem_insert _ _
          | child j' q' =>
            have hvj' : v ∈ (children j').verts := (hch j').2.2.2.2.node_verts_subset q' hp
            have hjj : j' = j := by
              by_contra hne
              exact Finset.disjoint_left.mp (hdisj j' j hne) hvj' hj
            subst hjj
            exact Set.mem_insert_of_mem _ ⟨q', hp, rfl⟩
        have hfin_j : Finite (Node (children j)) := Node.finite_node _
        have hcard_j := ih j (hch j).2.2.2.2
        have hle : ({p : Node (.node bag k children) | v ∈ p.verts}).ncard ≤
            1 + ({q : Node (children j) | v ∈ q.verts}).ncard := by
          calc ({p : Node (.node bag k children) | v ∈ p.verts}).ncard
              ≤ (insert Node.root (Node.child j '' {q : Node (children j) | v ∈ q.verts})).ncard :=
                Set.ncard_le_ncard hsub_set ((Set.toFinite _).image _ |>.insert _)
            _ ≤ (Node.child j '' {q : Node (children j) | v ∈ q.verts}).ncard + 1 :=
                Set.ncard_insert_le _ _
            _ ≤ ({q : Node (children j) | v ∈ q.verts}).ncard + 1 :=
                Nat.add_le_add_right (Set.ncard_image_le (Set.toFinite _)) 1
            _ = 1 + ({q : Node (children j) | v ∈ q.verts}).ncard := Nat.add_comm _ _
        have hsup : (children j).height ≤ Finset.univ.sup fun i : Fin k ↦ (children i).height :=
          Finset.le_sup (f := fun i : Fin k ↦ (children i).height) (Finset.mem_univ j)
        unfold height
        omega
    · have hempty : {p : Node (.node bag k children) | v ∈ p.verts} = ∅ := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hp
        exact hv (hTvalid.node_verts_subset p hp)
      rw [hempty, Set.ncard_empty]
      exact Nat.zero_le _

/-- Walk-splitting lemma: for any walk `w` in `G` staying in `A`, there exists a node `p : T.Node`
whose subtree contains all vertices of `w` and whose separator bag `p.bag` intersects `w.support`.
-/
theorem IsValid.exists_separator_node_of_walk {G : SimpleGraph V} {tw : ℕ}
    {T : CentroidTree V} {A : Finset V} (h : T.IsValid G tw A)
    {x y : V} (w : G.Walk x y) (hw : ∀ z ∈ w.support, z ∈ A) :
    ∃ p : T.Node, (∀ z ∈ w.support, z ∈ p.verts) ∧ ∃ z ∈ w.support, z ∈ p.bag := by
  induction T generalizing A with
  | node bag k children ih =>
    have hTvalid : (CentroidTree.node bag k children).IsValid G tw A := h
    rcases h with ⟨hsub, hcard, hch, hdisj, hcov, hadj⟩
    by_cases hhit : ∃ z ∈ w.support, z ∈ bag
    · refine ⟨.root, ?_, by simpa using hhit⟩
      intro z hz
      rw [Node.verts_root, hTvalid.verts_eq]
      exact hw z hz
    · push Not at hhit
      have hxA : x ∈ A := hw x w.start_mem_support
      rcases (hcov x).mp hxA with hxbag | ⟨j, hxj⟩
      · exact (hhit x w.start_mem_support hxbag).elim
      · have hstay : ∀ {a b : V} (q : G.Walk a b),
            (∀ z ∈ q.support, z ∈ A) → (∀ z ∈ q.support, z ∉ bag) →
            a ∈ (children j).verts → ∀ z ∈ q.support, z ∈ (children j).verts := by
          intro a b q
          induction q with
          | nil =>
            intro _ _ ha z hz
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
            exact hz ▸ ha
          | @cons a₁ a₂ a₃ h₁₂ q' ihq =>
            intro hqA hqnb ha₁ z hz
            have ha₂A : a₂ ∈ A := hqA a₂ (List.mem_cons_of_mem _ q'.start_mem_support)
            have ha₂nb : a₂ ∉ bag := hqnb a₂ (List.mem_cons_of_mem _ q'.start_mem_support)
            rcases (hcov a₂).mp ha₂A with h1 | ⟨j', ha₂j'⟩
            · exact (ha₂nb h1).elim
            · have hjj : j' = j := by
                by_contra hne
                exact hadj j j' (Ne.symm hne) a₁ ha₁ a₂ ha₂j' h₁₂
              subst hjj
              simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
              rcases hz with rfl | hz'
              · exact ha₁
              · exact ihq (fun u hu ↦ hqA u (List.mem_cons_of_mem _ hu))
                  (fun u hu ↦ hqnb u (List.mem_cons_of_mem _ hu)) ha₂j' z hz'
        have hwj : ∀ z ∈ w.support, z ∈ (children j).verts := hstay w hw hhit hxj
        obtain ⟨p, hpv, hpb⟩ := ih j (hch j).2.2.2.2 hwj
        exact ⟨.child j p, hpv, hpb⟩

/-- Ancestor-bag treewidth theorem (proves the Remark on Theorem 2):
if `T` is a valid centroid tree on `Finset.univ` and every edge of a simple graph `H` on `V`
connects some `u ∈ p.bag` to `v ∈ p.verts` for some node `p : T.Node`, then
`H.treewidth ≤ T.height * (tw + 1) - 1`. -/
theorem IsValid.treewidth_le_of_adj_ancestor [Fintype V] {G H : SimpleGraph V} {tw : ℕ}
    {T : CentroidTree V} (h : T.IsValid G tw Finset.univ)
    (hH : ∀ ⦃u v : V⦄, H.Adj u v →
      ∃ p : T.Node, (u ∈ p.bag ∧ v ∈ p.verts) ∨ (v ∈ p.bag ∧ u ∈ p.verts)) :
    H.treewidth ≤ T.height * (tw + 1) - 1 := by
  classical
  have : Finite T.Node := Node.finite_node T
  rw [SimpleGraph.treewidth_le_iff]
  refine SimpleGraph.HasTreewidthLe.of_finite (I := T.Node) (T := Node.treeGraph T)
    (X := fun p : T.Node ↦ (p.ancBag : Set V)) ?_
  rw [SimpleGraph.isTreeDecompositionOfWidthLe_iff]
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.isTreeDecomposition_iff]
    refine ⟨Node.treeGraph_isTree T, ?_, ?_, ?_⟩
    · -- Every vertex appears in `ancBag` of its home node.
      ext v
      simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_univ, iff_true]
      obtain ⟨p, hp, _⟩ := h.existsUnique_homeNode (Finset.mem_univ v)
      exact ⟨p, Node.bag_subset_ancBag p hp⟩
    · -- Every edge `(u, v)` of `H` is covered by the home node of the deeper endpoint.
      intro u v huv
      -- Helper: if `u ∈ p.bag` and `v ∈ p.verts`, then there is a node `q` with `u, v ∈ q.ancBag`.
      have hcov_pair : ∀ (a b : V) (p : T.Node), a ∈ p.bag → b ∈ p.verts →
          ∃ q : T.Node, a ∈ q.ancBag ∧ b ∈ q.ancBag := by
        intro a b p ha hb
        have hrec : ∀ {T' : CentroidTree V} {A' : Finset V} (hT' : T'.IsValid G tw A')
            (r : T'.Node), a ∈ r.bag → b ∈ r.verts →
            ∃ q : T'.Node, a ∈ q.ancBag ∧ b ∈ q.ancBag := by
          intro T' A' hT' r
          induction r generalizing A' with
          | @root T' =>
            intro ha_r hb_r
            cases T' with
            | node bag k children =>
              rw [Node.verts_root, hT'.verts_eq] at hb_r
              rw [Node.bag_root] at ha_r
              rcases (hT'.2.2.2.2.1 b).mp hb_r with hb_bag | ⟨j, hbj⟩
              · exact ⟨.root, by simpa [Node.ancBag_root] using ha_r,
                  by simpa [Node.ancBag_root] using hb_bag⟩
              · obtain ⟨q, hq, _⟩ := (hT'.2.2.1 j).2.2.2.2.existsUnique_homeNode hbj
                refine ⟨.child j q, ?_, ?_⟩
                · exact Finset.mem_union_left _ ha_r
                · exact Finset.mem_union_right _ (Node.bag_subset_ancBag q hq)
          | child j r' ihr' =>
            intro ha_r hb_r
            obtain ⟨q, hqa, hqb⟩ := ihr' (hT'.2.2.1 j).2.2.2.2 ha_r hb_r
            exact ⟨.child j q, Finset.mem_union_right _ hqa, Finset.mem_union_right _ hqb⟩
        exact hrec h p ha hb
      rcases hH huv with ⟨p, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩
      · obtain ⟨q, hqu, hqv⟩ := hcov_pair u v p hu hv
        exact ⟨q, hqu, hqv⟩
      · obtain ⟨q, hqv, hqu⟩ := hcov_pair v u p hv hu
        exact ⟨q, hqu, hqv⟩
    · -- For every `v`, `{p : T.Node | v ∈ p.ancBag}` is connected in `treeGraph T`.
      intro v
      have hconn_fib : ∀ {T' : CentroidTree V} {A' : Finset V} (hT' : T'.IsValid G tw A'),
          ((Node.treeGraph T').induce {p : T'.Node | v ∈ p.ancBag}).Preconnected := by
        intro T' A' hT'
        induction T' generalizing A' with
        | node bag k children ih =>
          by_cases hvb : v ∈ bag
          · -- `v ∈ bag`: `v ∈ p.ancBag` for EVERY `p : Node T'`!
            intro p₁ p₂
            have hreach := (Node.treeGraph_connected (.node bag k children)).preconnected p₁.1 p₂.1
            obtain ⟨w⟩ := hreach
            refine ⟨w.induce {p : Node (.node bag k children) | v ∈ p.ancBag} fun z _ ↦ ?_⟩
            cases z with
            | root => simpa [Node.ancBag_root] using hvb
            | child _ _ => exact Finset.mem_union_left _ hvb
          · -- `v ∉ bag`: all nodes with `v ∈ p.ancBag` lie inside one unique child `children j`!
            intro p₁ p₂
            cases hp₁ : p₁.1 with
            | root =>
              have : v ∈ bag := by simpa [hp₁, Node.ancBag_root] using p₁.2
              exact (hvb this).elim
            | child j₁ q₁ =>
              cases hp₂ : p₂.1 with
              | root =>
                have : v ∈ bag := by simpa [hp₂, Node.ancBag_root] using p₂.2
                exact (hvb this).elim
              | child j₂ q₂ =>
                have hq₁ : v ∈ q₁.ancBag := by
                  have hmem : v ∈ bag ∪ q₁.ancBag := by simpa [hp₁, Node.ancBag] using p₁.2
                  exact (Finset.mem_union.mp hmem).resolve_left hvb
                have hq₂ : v ∈ q₂.ancBag := by
                  have hmem : v ∈ bag ∪ q₂.ancBag := by simpa [hp₂, Node.ancBag] using p₂.2
                  exact (Finset.mem_union.mp hmem).resolve_left hvb
                -- Every element of `q.ancBag` belongs to `T'.verts`.
                have hanc_sub : ∀ {T'' : CentroidTree V} {A'' : Finset V},
                    T''.IsValid G tw A'' → ∀ r : T''.Node, r.ancBag ⊆ A'' := by
                  intro T'' A'' hT'' r
                  induction r generalizing A'' with
                  | @root T'' =>
                    cases T'' with
                    | node b'' _ _ => simpa [Node.ancBag_root] using hT''.1
                  | child j' r' ihr' =>
                    change _ ∪ r'.ancBag ⊆ A''
                    exact Finset.union_subset hT''.1
                      ((ihr' (hT''.2.2.1 j').2.2.2.2).trans (hT''.2.2.1 j').2.1)
                have hv₁ : v ∈ (children j₁).verts := hanc_sub (hT'.2.2.1 j₁).2.2.2.2 q₁ hq₁
                have hv₂ : v ∈ (children j₂).verts := hanc_sub (hT'.2.2.1 j₂).2.2.2.2 q₂ hq₂
                have hjj : j₁ = j₂ := by
                  by_contra hne
                  exact Finset.disjoint_left.mp (hT'.2.2.2.1 j₁ j₂ hne) hv₁ hv₂
                subst hjj
                have hreach := ih j₁ (hT'.2.2.1 j₁).2.2.2.2 ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩
                let f : ((Node.treeGraph (children j₁)).induce
                    {q : Node (children j₁) | v ∈ q.ancBag}) →g
                    ((Node.treeGraph (.node bag k children)).induce
                    {p : Node (.node bag k children) | v ∈ p.ancBag}) :=
                  { toFun := fun q ↦ ⟨.child j₁ q.1, Finset.mem_union_right _ q.2⟩
                    map_rel' := fun hadj ↦ ⟨rfl, hadj⟩ }
                have hmapped := hreach.map f
                have h1 : f ⟨q₁, hq₁⟩ = p₁ := Subtype.ext hp₁.symm
                have h2 : f ⟨q₂, hq₂⟩ = p₂ := Subtype.ext hp₂.symm
                rwa [h1, h2] at hmapped
      exact hconn_fib h
  · -- Width bound: every `ancBag` has cardinality `≤ T.height * (tw + 1)`.
    intro p
    refine ⟨Finset.finite_toSet _, ?_⟩
    rw [Set.ncard_coe_finset]
    have hcard := Node.card_ancBag_le p (h.bag_card_le)
    have hlt := Node.depth_lt_height p
    have hpos : 1 ≤ T.height * (tw + 1) := by
      have : 1 ≤ T.height := by cases T; unfold height; omega
      exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have hle : (p.depth + 1) * (tw + 1) ≤ T.height * (tw + 1) :=
      Nat.mul_le_mul_right _ hlt
    omega

/-- Every finite simple graph `G` admits a balanced separator of size at most `G.treewidth + 1`
leaving every connected component of `G \ B` with at most `|V| / 2` vertices. Proved directly via
the Helly property of connected subtrees on an optimal tree decomposition. -/
private lemma exists_balanced_separator_le_treewidth_add_one [Fintype V] (G : SimpleGraph V) :
    ∃ B : Set V, B.ncard ≤ G.treewidth + 1 ∧
      ∀ C : (G.induce Bᶜ).ConnectedComponent,
        2 * ((Subtype.val : ↥Bᶜ → V) '' C.supp).ncard ≤ Fintype.card V := by
  classical
  obtain ⟨m, T, X, hTD, hcard⟩ := G.hasTreewidthLe_treewidth
  by_contra hno
  push Not at hno
  have hex : ∀ t : Fin m, ∃ C : (G.induce (X t)ᶜ).ConnectedComponent,
      Fintype.card V < 2 * ((Subtype.val : ↥(X t)ᶜ → V) '' C.supp).ncard :=
    fun t ↦ hno (X t) (hcard t).2
  choose C hC using hex
  let S (t : Fin m) : Set V := (Subtype.val : ↥(X t)ᶜ → V) '' (C t).supp
  have hS_preconn : ∀ t : Fin m, (G.induce (S t)).Preconnected := by
    intro t ⟨u, hu⟩ ⟨v, hv⟩
    rcases hu with ⟨x, hx, rfl⟩
    rcases hv with ⟨y, hy, rfl⟩
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx hy
    obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.eq.mp (hx.trans hy.symm)
    have hmem : ∀ z ∈ w.support, z ∈ (C t).supp := by
      intro z hz
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
      have hrz : (G.induce (X t)ᶜ).Reachable x z := (w.takeUntil z hz).reachable
      exact (SimpleGraph.ConnectedComponent.eq.mpr hrz.symm).trans hx
    have hlift : ∀ {a b : ↥(X t)ᶜ} (p : (G.induce (X t)ᶜ).Walk a b),
        (∀ z ∈ p.support, z ∈ (C t).supp) →
        ∀ (ha : a.1 ∈ S t) (hb : b.1 ∈ S t),
          (G.induce (S t)).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
      intro a b p
      induction p with
      | nil => intro _ ha hb; exact SimpleGraph.Reachable.refl _
      | @cons a b c hadj p' ih =>
        intro hp ha hc
        have hb : b.1 ∈ S t := ⟨b, hp b (by simp), rfl⟩
        have hstep : (G.induce (S t)).Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩ := hadj
        exact hstep.reachable.trans (ih (fun z hz ↦ hp z (by simp [hz])) hb hc)
    exact hlift w hmem ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  have hS_inter : ∀ t₁ t₂ : Fin m, (S t₁ ∩ S t₂).Nonempty := by
    intro t₁ t₂
    by_contra hdisj
    rw [Set.not_nonempty_iff_eq_empty] at hdisj
    have h1 : Fintype.card V < 2 * (S t₁).ncard := hC t₁
    have h2 : Fintype.card V < 2 * (S t₂).ncard := hC t₂
    have hcard_union : (S t₁ ∪ S t₂).ncard = (S t₁).ncard + (S t₂).ncard :=
      Set.ncard_union_eq (Set.disjoint_iff_inter_eq_empty.mpr hdisj)
        (Set.toFinite _) (Set.toFinite _)
    have hle : (S t₁ ∪ S t₂).ncard ≤ Fintype.card V := by
      calc (S t₁ ∪ S t₂).ncard ≤ (Set.univ : Set V).ncard :=
            Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
        _ = Fintype.card V := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    omega
  have hF_preconn : ∀ t : Fin m, (T.induce (SimpleGraph.bagFiber X (S t))).Preconnected :=
    fun t ↦ hTD.preconnected_bagFiber (hS_preconn t)
  have hF_inter : ∀ t₁ t₂ : Fin m,
      (SimpleGraph.bagFiber X (S t₁) ∩ SimpleGraph.bagFiber X (S t₂)).Nonempty :=
    fun t₁ t₂ ↦ hTD.bagFiber_inter_nonempty (Or.inl (hS_inter t₁ t₂))
  obtain ⟨t₀, ht₀⟩ := hTD.isTree.iInter_nonempty_of_preconnected hF_preconn hF_inter
  have ht₀_self : t₀ ∈ SimpleGraph.bagFiber X (S t₀) := Set.mem_iInter.mp ht₀ t₀
  rcases ht₀_self with ⟨v, hvX, ⟨x, _, rfl⟩⟩
  exact x.2 hvX

/-- **Existence of a valid centroid decomposition tree** for any finite simple graph `G` and
nonempty vertex subset `A ⊆ V`, using `PaperLib.Combinatorics.GraphMinor.Treewidth`. -/
theorem exists_valid_centroidTree [Finite V] (G : SimpleGraph V) (A : Finset V)
    (hA : A.Nonempty) :
    ∃ T : CentroidTree V, T.IsValid G G.treewidth A := by
  classical
  have : Fintype V := Fintype.ofFinite V
  suffices h : ∀ (m : ℕ) (S : Finset V), S.card ≤ m → S.Nonempty →
      ∃ T : CentroidTree V, T.IsValid G G.treewidth S from h A.card A le_rfl hA
  intro m
  induction m with
  | zero =>
    intro S hcard hne
    have := hne.card_pos; omega
  | succ m' ih =>
    intro S hcard hne
    let GS : SimpleGraph S := G.induce (S : Set V)
    have htwS : GS.treewidth ≤ G.treewidth :=
      SimpleGraph.IsMinor.treewidth_le
        (SimpleGraph.IsMinor.of_injective_of_adj Subtype.val_injective (fun _ _ h ↦ h))
    obtain ⟨Bsub, hBcard, hBsep⟩ := exists_balanced_separator_le_treewidth_add_one GS
    let bag : Finset V := (Set.toFinite (Subtype.val '' Bsub)).toFinset
    have hbag_sub : bag ⊆ S := by
      intro v hv
      simp only [bag, Set.Finite.mem_toFinset, Set.mem_image] at hv
      obtain ⟨x, _, rfl⟩ := hv
      exact x.2
    have hbag_card : bag.card ≤ G.treewidth + 1 := by
      have h1 : bag.card = (Subtype.val '' Bsub).ncard :=
        (Set.ncard_eq_toFinset_card (Subtype.val '' Bsub) (Set.toFinite _)).symm
      rw [h1, Set.ncard_image_of_injective _ Subtype.val_injective]
      exact hBcard.trans (Nat.add_le_add_right htwS 1)
    -- Enumerate connected components of `GS.induce Bsubᶜ`.
    let Comps := (GS.induce Bsubᶜ).ConnectedComponent
    have : Finite Comps := by
      have : Finite {x : S // x ∈ Bsubᶜ} := inferInstance
      exact Finite.of_surjective (GS.induce Bsubᶜ).connectedComponentMk
        (fun C ↦ C.exists_rep)
    let _ : Fintype Comps := Fintype.ofFinite Comps
    let k := Fintype.card Comps
    let eC : Fin k ≃ Comps := (Fintype.equivFin Comps).symm
    let compSet (j : Fin k) : Finset V :=
      (Set.toFinite ((Subtype.val : S → V) '' ((Subtype.val : ↥Bsubᶜ → S) '' (eC j).supp))).toFinset
    have hcomp_ne : ∀ j : Fin k, (compSet j).Nonempty := by
      intro j
      obtain ⟨x, hx⟩ := (eC j).nonempty_supp
      refine ⟨x.1.1, ?_⟩
      simp only [compSet, Set.Finite.mem_toFinset, Set.mem_image]
      exact ⟨x.1, ⟨x, hx, rfl⟩, rfl⟩
    have hcomp_sub : ∀ j : Fin k, compSet j ⊆ S := by
      intro j v hv
      simp only [compSet, Set.Finite.mem_toFinset, Set.mem_image] at hv
      obtain ⟨x, ⟨y, _, rfl⟩, rfl⟩ := hv
      exact y.1.2
    have hcomp_disj : ∀ j : Fin k, Disjoint bag (compSet j) := by
      intro j
      rw [Finset.disjoint_left]
      intro v hvb hv
      simp only [compSet, Set.Finite.mem_toFinset, Set.mem_image] at hv
      obtain ⟨x, ⟨y, _, rfl⟩, rfl⟩ := hv
      simp only [bag, Set.Finite.mem_toFinset, Set.mem_image] at hvb
      obtain ⟨z, hzB, hzeq⟩ := hvb
      have : y.1 = z := Subtype.ext hzeq.symm
      exact y.2 (this ▸ hzB)
    have hcomp_half : ∀ j : Fin k, 2 * (compSet j).card ≤ S.card := by
      intro j
      have hwt := hBsep (eC j)
      rw [Fintype.card_coe] at hwt
      have h1 : (compSet j).card =
          ((Subtype.val : S → V) '' ((Subtype.val : ↥Bsubᶜ → S) '' (eC j).supp)).ncard :=
        (Set.ncard_eq_toFinset_card _ (Set.toFinite _)).symm
      rw [h1, Set.ncard_image_of_injective _ Subtype.val_injective]
      exact hwt
    have hcomp_lt : ∀ j : Fin k, (compSet j).card ≤ m' := by
      intro j
      have hhalf := hcomp_half j
      have hpos := (hcomp_ne j).card_pos
      omega
    -- Recursively build valid centroid trees on each component.
    have hex_ch : ∀ j : Fin k, ∃ T : CentroidTree V, T.IsValid G G.treewidth (compSet j) :=
      fun j ↦ ih (compSet j) (hcomp_lt j) (hcomp_ne j)
    choose children hch_valid using hex_ch
    have hch_verts : ∀ j : Fin k, (children j).verts = compSet j :=
      fun j ↦ (hch_valid j).verts_eq
    refine ⟨CentroidTree.node bag k children, hbag_sub, hbag_card, ?_, ?_, ?_, ?_⟩
    · intro j
      rw [hch_verts j]
      exact ⟨hcomp_ne j, hcomp_sub j, hcomp_disj j, hcomp_half j, hch_valid j⟩
    · intro i j hij
      rw [hch_verts i, hch_verts j, Finset.disjoint_left]
      intro v hvi hvj
      simp only [compSet, Set.Finite.mem_toFinset, Set.mem_image] at hvi hvj
      obtain ⟨x₁, ⟨y₁, hy₁, rfl⟩, rfl⟩ := hvi
      obtain ⟨x₂, ⟨y₂, hy₂, rfl⟩, heq⟩ := hvj
      have hy_eq : y₁ = y₂ := Subtype.ext (Subtype.ext heq.symm)
      subst hy_eq
      have hC_eq : eC i = eC j := by
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hy₁ hy₂
        exact hy₁.symm.trans hy₂
      exact hij (eC.injective hC_eq)
    · intro v
      constructor
      · intro hvS
        by_cases hvb : v ∈ bag
        · exact Or.inl hvb
        · right
          have hvnotB : (⟨v, hvS⟩ : S) ∈ Bsubᶜ := by
            intro hmem
            apply hvb
            simp only [bag, Set.Finite.mem_toFinset, Set.mem_image]
            exact ⟨⟨v, hvS⟩, hmem, rfl⟩
          let C := (GS.induce Bsubᶜ).connectedComponentMk ⟨⟨v, hvS⟩, hvnotB⟩
          refine ⟨eC.symm C, ?_⟩
          rw [hch_verts]
          simp only [compSet, Set.Finite.mem_toFinset, Set.mem_image]
          refine ⟨⟨v, hvS⟩, ⟨⟨⟨v, hvS⟩, hvnotB⟩, ?_, rfl⟩, rfl⟩
          simp [C]
      · rintro (hvb | ⟨j, hvj⟩)
        · exact hbag_sub hvb
        · rw [hch_verts j] at hvj
          exact hcomp_sub j hvj
    · intro i j hij u hu w hw hadj_uw
      rw [hch_verts i] at hu
      rw [hch_verts j] at hw
      simp only [compSet, Set.Finite.mem_toFinset, Set.mem_image] at hu hw
      obtain ⟨x₁, ⟨y₁, hy₁, rfl⟩, rfl⟩ := hu
      obtain ⟨x₂, ⟨y₂, hy₂, rfl⟩, rfl⟩ := hw
      have hadj_sub : (GS.induce Bsubᶜ).Adj y₁ y₂ := hadj_uw
      have hreach : (GS.induce Bsubᶜ).Reachable y₁ y₂ := hadj_sub.reachable
      have hC_eq : eC i = eC j := by
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hy₁ hy₂
        rw [← hy₁, ← hy₂]
        exact SimpleGraph.ConnectedComponent.eq.mpr hreach
      exact hij (eC.injective hC_eq)

end CentroidTree

end Papers.arxiv_2604_04186
