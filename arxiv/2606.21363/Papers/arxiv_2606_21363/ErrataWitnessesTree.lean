module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicent Ribas, "Zombie Compositions in
   Assembly Algebras and an Upper Bound on the Size of Chemical Space", arXiv:2606.21363,
   https://arxiv.org/abs/2606.21363. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
import Mathlib.Tactic

/-!
# Errata Witnesses: Centroid Assembly-Depth Bound (Witness 4)

Stand-alone compiling counterexamples on canonical Mathlib finite simple graphs and trees
demonstrating the centroid assembly-depth bound discrepancy in `arXiv:2606.21363v3`
(`zombie_compositions_arxiv.tex`, Theorem 6 and Corollary 7).

## Main declarations

* `BSub`, `BVert`, `bGraph`, `embedB`: inductive ternary tree family `B_n` with
  `(3^(n+1) - 1) / 2` edges and maximum degree `≤ 4`.
* `EdgeAssemblyTree`, `bGraph_exact_depth`, `witness4_centroid_bound_fails`, and
  `witness4_molecular_c2_counterexample`: proof that the exact binary edge-assembly depth of `B_n`
  is `2 * n`, falsifying the claimed `⌈log₂ |E|⌉ + C` upper bound for all `C` and specifically
  at `B_9` (`29,524` edges, `18 > 15 + 2 = 17`).
* `witness4_cycle_not_vertex_identified`: proof that `C₃` cannot be written as an edge-disjoint
  union of two connected nonempty subgraphs meeting at a single vertex.

## Source correspondence

Counterexamples target Theorem 6 and Corollary 7 in `zombie_compositions_arxiv.tex`
(`arXiv:2606.21363v3`).
-/

@[expose] public section

namespace Papers.arxiv_2606_21363

open Set Function Filter

/-! ### 4. Centroid Assembly-Depth Bound on Max-Degree-4 Trees -/

section Witness4

/-- Subtree vertex type for the rooted ternary tree of depth `n` (`|BSub n| = (3^(n+1) - 1)/2`). -/
inductive BSub : ℕ → Type
  | node {n : ℕ} : BSub n
  | child {n : ℕ} (i : Fin 3) (v : BSub n) : BSub (n + 1)

/-- Equivalence `BSub 0 ≃ Unit`. -/
def bSubZeroEquiv : BSub 0 ≃ Unit where
  toFun _ := (); invFun _ := .node
  left_inv x := by cases x; rfl
  right_inv _ := rfl

/-- Equivalence `BSub (n + 1) ≃ Unit ⊕ (Fin 3 × BSub n)`. -/
def bSubSuccEquiv (n : ℕ) : BSub (n + 1) ≃ Unit ⊕ (Fin 3 × BSub n) where
  toFun | .node => Sum.inl () | .child i v => Sum.inr (i, v)
  invFun | Sum.inl _ => .node | Sum.inr (i, v) => .child i v
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | ⟨i, v⟩ <;> rfl

instance instFintypeBSub : ∀ n : ℕ, Fintype (BSub n)
  | 0 => Fintype.ofEquiv Unit bSubZeroEquiv.symm
  | n + 1 =>
    let _ := instFintypeBSub n
    Fintype.ofEquiv (Unit ⊕ (Fin 3 × BSub n)) (bSubSuccEquiv n).symm

instance instDecidableEqBSub : ∀ n : ℕ, DecidableEq (BSub n)
  | 0 => fun a b ↦ isTrue (by cases a; cases b; rfl)
  | n + 1 => let _ := instDecidableEqBSub n; (bSubSuccEquiv n).decidableEq

private lemma card_bSub (n : ℕ) : Fintype.card (BSub n) * 2 + 1 = 3 ^ (n + 1) := by
  induction n with
  | zero => rw [Fintype.card_congr bSubZeroEquiv]; decide
  | succ n ih =>
    rw [Fintype.card_congr (bSubSuccEquiv n), Fintype.card_sum, Fintype.card_unit,
      Fintype.card_prod, Fintype.card_fin, pow_succ']; omega

/-- Vertex type of `bGraph n`, adjoining root `none` (`top`) to `BSub n`. -/
abbrev BVert (n : ℕ) : Type := Option (BSub n)

/-- Adjacency relation on `BSub n` used by `bGraph n`. -/
def bSubAdj : ∀ {n : ℕ}, BSub n → BSub n → Prop
  | 0, _, _ => False
  | _ + 1, .node, .node => False
  | _ + 1, .node, .child _ w => w = .node
  | _ + 1, .child _ u, .node => u = .node
  | _ + 1, .child i u, .child j v => i = j ∧ bSubAdj u v

lemma bSubAdj_symm : ∀ {n : ℕ} {u v : BSub n}, bSubAdj u v → bSubAdj v u
  | 0, .node, .node, h => False.elim h
  | _ + 1, .node, .node, h => h | _ + 1, .node, .child _ _, h => h
  | _ + 1, .child _ _, .node, h => h
  | _ + 1, .child _ _, .child _ _, h => ⟨h.1.symm, bSubAdj_symm h.2⟩

lemma bSubAdj_irrefl : ∀ {n : ℕ} (u : BSub n), ¬ bSubAdj u u
  | 0, .node => id
  | _ + 1, .node => id
  | _ + 1, .child _ u => fun h ↦ bSubAdj_irrefl u h.2

@[simp] private lemma bSubAdj_zero (u v : BSub 0) : bSubAdj u v ↔ False := by
  cases u; cases v; rfl

@[simp] private lemma bSubAdj_node_node {n : ℕ} :
    bSubAdj (.node : BSub (n + 1)) .node ↔ False := Iff.rfl

@[simp] private lemma bSubAdj_node_child {n : ℕ} (i : Fin 3) (w : BSub n) :
    bSubAdj (.node : BSub (n + 1)) (.child i w) ↔ w = .node := Iff.rfl

@[simp] private lemma bSubAdj_child_node {n : ℕ} (i : Fin 3) (u : BSub n) :
    bSubAdj (.child i u) (.node : BSub (n + 1)) ↔ u = .node := Iff.rfl

@[simp] private lemma bSubAdj_child_child {n : ℕ} (i j : Fin 3) (u v : BSub n) :
    bSubAdj (.child i u) (.child j v) ↔ i = j ∧ bSubAdj u v := Iff.rfl

/-- Inductive tree `B_n` of maximum degree `≤ 4` with `(3^(n+1) - 1) / 2` edges. -/
def bGraph (n : ℕ) : SimpleGraph (BVert n) where
  Adj a b := match a, b with
    | none, none => False | none, some w => w = .node
    | some u, none => u = .node | some u, some v => bSubAdj u v
  symm := ⟨fun a b h ↦ by
    rcases a with _ | u <;> rcases b with _ | v <;> first | exact h | exact bSubAdj_symm h⟩
  loopless := ⟨fun a h ↦ by
    rcases a with _ | u <;> first | exact h | exact bSubAdj_irrefl u h⟩

@[simp] private lemma bGraph_adj_none_some {n : ℕ} {w : BSub n} :
    (bGraph n).Adj none (some w) ↔ w = .node := Iff.rfl

@[simp] private lemma bGraph_adj_some_none {n : ℕ} {u : BSub n} :
    (bGraph n).Adj (some u) none ↔ u = .node := Iff.rfl

@[simp] private lemma bGraph_adj_some_some {n : ℕ} {u v : BSub n} :
    (bGraph n).Adj (some u) (some v) ↔ bSubAdj u v := Iff.rfl

/-- Graph embedding of `bGraph n` into branch `i : Fin 3` of `bGraph (n + 1)`. -/
def embedB (n : ℕ) (i : Fin 3) : bGraph n ↪g bGraph (n + 1) where
  toFun | none => some .node | some u => some (.child i u)
  inj' a b h := by rcases a with _ | u <;> rcases b with _ | v <;> simp_all
  map_rel_iff' {a b} := by
    rcases a with _ | u <;> rcases b with _ | v <;> first | exact Iff.rfl | exact and_iff_right rfl

private def bWalkToRoot : ∀ {n : ℕ} (v : BVert n), (bGraph n).Walk v none
  | _, none => .nil
  | 0, some .node => .cons (bGraph_adj_some_none.mpr rfl) .nil
  | _ + 1, some .node => .cons (bGraph_adj_some_none.mpr rfl) .nil
  | n + 1, some (.child i w) =>
    ((bWalkToRoot (some w)).map (embedB n i).toHom).append
      (.cons (bGraph_adj_some_none.mpr rfl) .nil)

private lemma bGraph_connected (n : ℕ) : (bGraph n).Connected :=
  SimpleGraph.Connected.mk fun u v ↦ ⟨(bWalkToRoot u).append (bWalkToRoot v).reverse⟩

private lemma walk_prop_iff {V : Type*} {G : SimpleGraph V} {P : V → Prop}
    (hstep : ∀ u v, G.Adj u v → (P u ↔ P v)) {u v : V} (w : G.Walk u v) : P u ↔ P v := by
  induction w with | nil => exact Iff.rfl | cons hadj _ ih => exact (hstep _ _ hadj).trans ih

private def bSubDepth : ∀ {n : ℕ}, BSub n → ℕ
  | 0, .node => 0 | _ + 1, .node => 0 | _ + 1, .child _ u => 1 + bSubDepth u

@[simp] private lemma bSubDepth_node {n : ℕ} : bSubDepth (.node : BSub n) = 0 := by
  cases n <;> rfl

@[simp] private lemma bSubDepth_child {n : ℕ} (i : Fin 3) (u : BSub n) :
    bSubDepth (.child i u) = 1 + bSubDepth u := rfl

private def bDepth {n : ℕ} : BVert n → ℕ
  | none => 0 | some u => 1 + bSubDepth u

private lemma bSubAdj_depth_diff :
    ∀ {n : ℕ} {u v : BSub n}, bSubAdj u v → bSubDepth u ≠ bSubDepth v
  | 0, .node, .node, h => False.elim h
  | _ + 1, .node, .node, h => False.elim h
  | _ + 1, .node, .child _ _, _ => by simp; omega
  | _ + 1, .child _ _, .node, _ => by simp
  | _ + 1, .child _ u, .child _ v, h => by
    simp only [bSubDepth_child, ne_eq, add_right_inj]
    exact bSubAdj_depth_diff h.2

private lemma bSubAdj_depth_uniq :
    ∀ {n : ℕ} {u v w : BSub n}, bSubAdj u v → bSubAdj u w →
      bSubDepth v < bSubDepth u → bSubDepth w < bSubDepth u → v = w
  | 0, .node, .node, .node, _, _, _, _ => rfl
  | _ + 1, .node, _, _, _, _, h1, _ => by simp at h1
  | _ + 1, .child _ _, .node, .node, _, _, _, _ => rfl
  | _ + 1, .child _ u, .node, .child _ _, h1, _, _, hw => by
    simp only [bSubAdj_child_node] at h1; subst h1; simp at hw
  | _ + 1, .child _ u, .child _ _, .node, _, h2, hv, _ => by
    simp only [bSubAdj_child_node] at h2; subst h2; simp at hv
  | _ + 1, .child _ u, .child _ v, .child _ w, h1, h2, hv, hw => by
    rcases h1 with ⟨rfl, hv_adj⟩; rcases h2 with ⟨rfl, hw_adj⟩
    simp only [bSubDepth_child, add_lt_add_iff_left] at hv hw
    rw [bSubAdj_depth_uniq hv_adj hw_adj hv hw]

private lemma bGraph_isAcyclic (n : ℕ) : (bGraph n).IsAcyclic := by
  classical
  intro v c hc
  have hne_fin : c.support.toFinset.Nonempty := by
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ c.support_ne_nil
    exact ⟨x, List.mem_toFinset.mpr hx⟩
  obtain ⟨m, hm, hm_max⟩ := c.support.toFinset.exists_max_image (bDepth (n := n)) hne_fin
  have hm_sup : m ∈ c.support := List.mem_toFinset.mp hm
  let c' := c.rotate m hm_sup
  have hc' : c'.IsCycle := hc.rotate hm_sup
  have hmem_c : ∀ x ∈ c'.support, x ∈ c.support := fun x hx ↦
    (c.mem_support_rotate_iff m hm_sup).mp hx
  have hdiff : ∀ {u w}, (bGraph n).Adj u w → bDepth u ≠ bDepth w := by
    intro u w huw; rcases u with _ | u <;> rcases w with _ | w
    · simp [bGraph] at huw
    · simp [bDepth]; omega
    · simp [bDepth]
    · simp only [bDepth, ne_eq, add_right_inj]; exact bSubAdj_depth_diff huw
  have hlt_snd : bDepth c'.snd < bDepth m := lt_of_le_of_ne
    (hm_max c'.snd (List.mem_toFinset.mpr (hmem_c _
      (List.mem_of_mem_tail (c'.snd_mem_tail_support hc'.not_nil)))))
    (hdiff (c'.adj_snd hc'.not_nil)).symm
  have hlt_pen : bDepth c'.penultimate < bDepth m := lt_of_le_of_ne
    (hm_max c'.penultimate (List.mem_toFinset.mpr (hmem_c _
      (List.mem_of_mem_dropLast (c'.penultimate_mem_dropLast_support hc'.not_nil)))))
    (hdiff (c'.adj_penultimate hc'.not_nil).symm).symm
  have huniq : ∀ {u w₁ w₂ : BVert n}, (bGraph n).Adj u w₁ → (bGraph n).Adj u w₂ →
      bDepth w₁ < bDepth u → bDepth w₂ < bDepth u → w₁ = w₂ := by
    intro u w₁ w₂ h₁ h₂ hw₁ hw₂; rcases u with _ | u
    · simp [bDepth] at hw₁
    · rcases w₁ with _ | w₁ <;> rcases w₂ with _ | w₂
      · rfl
      · dsimp only [bGraph] at h₁ h₂; subst h₁
        rcases w₂ with _ | ⟨_, _⟩
        · exact absurd h₂ (bSubAdj_irrefl _)
        · simp [bDepth, bSubDepth] at hw₂
      · dsimp only [bGraph] at h₁ h₂; subst h₂
        rcases w₁ with _ | ⟨_, _⟩
        · exact absurd h₁ (bSubAdj_irrefl _)
        · simp [bDepth, bSubDepth] at hw₁
      · simp only [bDepth, add_lt_add_iff_left] at hw₁ hw₂
        exact congrArg some (bSubAdj_depth_uniq h₁ h₂ hw₁ hw₂)
  exact hc'.snd_ne_penultimate
    (huniq (c'.adj_snd hc'.not_nil) (c'.adj_penultimate hc'.not_nil).symm hlt_snd hlt_pen)

/-- `bGraph n` is a tree for every `n : ℕ`. -/
theorem bGraph_isTree (n : ℕ) : (bGraph n).IsTree :=
  ⟨bGraph_connected n, bGraph_isAcyclic n⟩

/-- Exact edge count of `bGraph n`: `#(bGraph n).edgeFinset = (3 ^ (n + 1) - 1) / 2`. -/
theorem bGraph_edge_card (n : ℕ) :
    let _ := Classical.decRel (bGraph n).Adj
    Finset.card (bGraph n).edgeFinset = (3 ^ (n + 1) - 1) / 2 := by
  classical
  have htree := (bGraph_isTree n).card_edgeFinset
  have hvert : Fintype.card (BVert n) = Fintype.card (BSub n) + 1 := Fintype.card_option
  have hsub := card_bSub n; omega

/-- Every vertex of `bGraph n` has degree at most `4`. -/
theorem bGraph_degree_le_four (n : ℕ) (v : BVert n) :
    let _ := Classical.decRel (bGraph n).Adj
    (bGraph n).degree v ≤ 4 := by
  classical
  induction n with
  | zero =>
    have hlt := (bGraph 0).degree_lt_card_verts v
    have hcard : Fintype.card (BVert 0) = 2 := by
      rw [Fintype.card_option, Fintype.card_congr bSubZeroEquiv, Fintype.card_unit]
    omega
  | succ n ih =>
    rcases v with _ | x
    · have hsub : (bGraph (n + 1)).neighborFinset none ⊆ {some (.node : BSub (n + 1))} := by
        intro y hy; rw [SimpleGraph.mem_neighborFinset] at hy
        rcases y with _ | w
        · simp [bGraph] at hy
        · simp only [bGraph_adj_none_some] at hy; subst hy; simp
      exact (Finset.card_le_card hsub).trans (by simp)
    · rcases x with _ | ⟨i, u⟩
      · have hsub : (bGraph (n + 1)).neighborFinset (some .node) ⊆
            {none, some (.child 0 .node), some (.child 1 .node), some (.child 2 .node)} := by
          intro y hy; rw [SimpleGraph.mem_neighborFinset] at hy
          rcases y with _ | y'
          · simp
          · rcases y' with _ | ⟨j, w⟩
            · simp [bGraph] at hy
            · rw [bGraph_adj_some_some] at hy; have hw : w = .node := hy; subst hw
              fin_cases j <;> simp
        exact (Finset.card_le_card hsub).trans (by
          refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
          refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
          exact (Finset.card_insert_le _ _).trans (by simp))
      · have hinj : (bGraph (n + 1)).neighborFinset (some (.child i u)) ⊆
            Finset.image (embedB n i) ((bGraph n).neighborFinset (some u)) := by
          intro y hy; rw [SimpleGraph.mem_neighborFinset] at hy; rw [Finset.mem_image]
          rcases y with _ | y'
          · simp [bGraph] at hy
          · rcases y' with _ | ⟨j, w⟩
            · rw [bGraph_adj_some_some] at hy; have hu : u = .node := hy; subst hu
              exact ⟨none, by simp [bGraph_adj_some_none], rfl⟩
            · rcases hy with ⟨rfl, hadj⟩; exact ⟨some w, by simpa using hadj, rfl⟩
        calc (bGraph (n + 1)).degree (some (.child i u))
            ≤ Finset.card (Finset.image (embedB n i) ((bGraph n).neighborFinset (some u))) :=
              Finset.card_le_card hinj
          _ ≤ Finset.card ((bGraph n).neighborFinset (some u)) := Finset.card_image_le
          _ ≤ 4 := ih (some u)

/-- Binary edge-assembly decomposition tree of depth `d` for a connected subgraph `H` of `G`. -/
inductive EdgeAssemblyTree {V : Type*} (G : SimpleGraph V) : G.Subgraph → ℕ → Prop
  | leaf {u v : V} (h : G.Adj u v) : EdgeAssemblyTree G (G.subgraphOfAdj h) 0
  | node {H₁ H₂ : G.Subgraph} {d₁ d₂ : ℕ}
      (hc₁ : H₁.Connected) (hc₂ : H₂.Connected)
      (hdisj : Disjoint H₁.edgeSet H₂.edgeSet)
      (hinter : (H₁.verts ∩ H₂.verts).Nonempty)
      (ht₁ : EdgeAssemblyTree G H₁ d₁) (ht₂ : EdgeAssemblyTree G H₂ d₂) :
      EdgeAssemblyTree G (H₁ ⊔ H₂) (max d₁ d₂ + 1)

private def edgeSpanSubgraph {V : Type*} (G : SimpleGraph V) (S : Set (Sym2 V)) :
    G.Subgraph where
  verts := { x | ∃ y, G.Adj x y ∧ s(x, y) ∈ S }
  Adj x y := G.Adj x y ∧ s(x, y) ∈ S
  adj_sub h := h.1
  edge_vert h := ⟨_, h⟩
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Sym2.eq_swap ▸ h.2⟩⟩

private lemma edgeSpanSubgraph_edgeSet {V : Type*} (G : SimpleGraph V) (S : Set (Sym2 V)) :
    (edgeSpanSubgraph G S).edgeSet = G.edgeSet ∩ S := by
  ext e; refine Sym2.ind (fun _ _ ↦ ?_) e; simp [edgeSpanSubgraph]

private lemma edgeSpanSubgraph_eq_of_edgeSpanned {V : Type*} {G : SimpleGraph V}
    {K : G.Subgraph} (hsp : ∀ v ∈ K.verts, ∃ w, K.Adj v w) :
    edgeSpanSubgraph G K.edgeSet = K := by
  ext v w
  · exact ⟨fun ⟨_, _, he⟩ ↦ K.edge_vert he, fun hv ↦
      let ⟨w, hw⟩ := hsp v hv; ⟨w, K.adj_sub hw, K.mem_edgeSet.mpr hw⟩⟩
  · exact ⟨fun ⟨_, he⟩ ↦ K.mem_edgeSet.mp he, fun hadj ↦ ⟨K.adj_sub hadj, K.mem_edgeSet.mpr hadj⟩⟩

private lemma reachable_of_walk_edges_subset {V : Type*} {G : SimpleGraph V}
    {R : G.Subgraph} {u v : V} (p : G.Walk u v) (hp : ∀ e ∈ p.edges, e ∈ R.edgeSet)
    (hu : u ∈ R.verts) : ∃ hv : v ∈ R.verts, R.coe.Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  induction p with
  | nil => exact ⟨hu, SimpleGraph.Reachable.refl _⟩
  | cons _ _ ih =>
    have hadjR : R.Adj _ _ := R.mem_edgeSet.mp (hp _ List.mem_cons_self)
    obtain ⟨hv, hq⟩ := ih (fun e heq ↦ hp e (List.mem_cons_of_mem _ heq)) hadjR.snd_mem
    exact ⟨hv, (SimpleGraph.Adj.reachable (show R.coe.Adj ⟨_, hu⟩ ⟨_, hadjR.snd_mem⟩ from
      hadjR)).trans hq⟩

private lemma edgeSpanSubgraph_connected_inter {V : Type*} {G : SimpleGraph V}
    (hacyc : G.IsAcyclic) {M K : G.Subgraph} (hM : M.Connected) (hK : K.Connected)
    (hne : (M.edgeSet ∩ K.edgeSet).Nonempty) :
    (edgeSpanSubgraph G (M.edgeSet ∩ K.edgeSet)).Connected := by
  classical
  let R := edgeSpanSubgraph G (M.edgeSet ∩ K.edgeSet)
  obtain ⟨e₀, he₀M, he₀K⟩ := hne
  have : Nonempty R.verts := by
    induction e₀ using Sym2.ind with | _ u₀ v₀ =>
    exact ⟨⟨u₀, v₀, M.adj_sub (M.mem_edgeSet.mp he₀M), he₀M, he₀K⟩⟩
  refine ⟨SimpleGraph.Connected.mk (V := R.verts) ?_⟩
  rintro ⟨u, hu⟩ ⟨v, hv⟩
  obtain ⟨_, _, he₁M, he₁K⟩ := id hu; obtain ⟨_, _, he₂M, he₂K⟩ := id hv
  obtain ⟨pM⟩ := hM ⟨u, M.edge_vert (M.mem_edgeSet.mp he₁M)⟩
    ⟨v, M.edge_vert (M.mem_edgeSet.mp he₂M)⟩
  obtain ⟨pK⟩ := hK ⟨u, K.edge_vert (K.mem_edgeSet.mp he₁K)⟩
    ⟨v, K.edge_vert (K.mem_edgeSet.mp he₂K)⟩
  let pM' := pM.toPath; let pK' := pK.toPath
  have hp_eq : pM'.1.map M.hom = pK'.1.map K.hom :=
    congrArg Subtype.val ((hacyc.subsingleton_path u v).elim
      ⟨_, pM'.2.map M.hom_injective⟩ ⟨_, pK'.2.map K.hom_injective⟩)
  have he_edges_eq : (pM'.1.map M.hom).edges = (pK'.1.map K.hom).edges :=
    congrArg SimpleGraph.Walk.edges hp_eq
  have hp_edges : ∀ e ∈ (pM'.1.map M.hom).edges, e ∈ R.edgeSet := by
    intro e he; rw [SimpleGraph.Walk.edges_map, List.mem_map] at he
    obtain ⟨eM, heM_mem, rfl⟩ := he
    have heG : Sym2.map M.hom eM ∈ G.edgeSet := (pM'.1.map M.hom).edges_subset_edgeSet
      (by rw [SimpleGraph.Walk.edges_map]; exact List.mem_map_of_mem heM_mem)
    have heM_set : Sym2.map M.hom eM ∈ M.edgeSet := by
      refine Sym2.ind (fun ⟨_, _⟩ ⟨_, _⟩ hm ↦ M.mem_edgeSet.mpr (pM'.1.adj_of_mem_edges hm))
        eM heM_mem
    have heK_mem : Sym2.map M.hom eM ∈ (pK'.1.map K.hom).edges := by
      rw [← he_edges_eq, SimpleGraph.Walk.edges_map]; exact List.mem_map_of_mem heM_mem
    rw [SimpleGraph.Walk.edges_map, List.mem_map] at heK_mem
    obtain ⟨eK, heK_m, heK_eq⟩ := heK_mem
    have heK_set : Sym2.map M.hom eM ∈ K.edgeSet := by
      rw [← heK_eq]; refine Sym2.ind
        (fun ⟨_, _⟩ ⟨_, _⟩ hm ↦ K.mem_edgeSet.mpr (pK'.1.adj_of_mem_edges hm)) eK heK_m
    rw [edgeSpanSubgraph_edgeSet]; exact ⟨heG, heM_set, heK_set⟩
  exact (reachable_of_walk_edges_subset (pM'.1.map M.hom) hp_edges hu).2

private lemma edgeAssemblyTree_props {V : Type*} {G : SimpleGraph V} {H : G.Subgraph} {d : ℕ}
    (ht : EdgeAssemblyTree G H d) :
    H.Connected ∧ H.edgeSet.Nonempty ∧ (∀ v ∈ H.verts, ∃ w, H.Adj v w) := by
  induction ht with
  | @leaf u v h =>
    refine ⟨SimpleGraph.Subgraph.subgraphOfAdj_connected h, ⟨s(u, v), by simp⟩, fun x hx ↦ ?_⟩
    simp only [SimpleGraph.subgraphOfAdj_verts, mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨v, by rw [SimpleGraph.subgraphOfAdj_adj, Sym2.eq_iff]; exact Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨u, by rw [SimpleGraph.subgraphOfAdj_adj, Sym2.eq_iff]; exact Or.inr ⟨rfl, rfl⟩⟩
  | node hc₁ hc₂ _ hinter _ _ ih₁ ih₂ =>
    refine ⟨SimpleGraph.Subgraph.connected_sup hc₁.preconnected hc₂.preconnected hinter,
      ?_, fun v hv ↦ ?_⟩
    · obtain ⟨e, he⟩ := ih₁.2.1
      exact ⟨e, by rw [SimpleGraph.Subgraph.edgeSet_sup]; exact Or.inl he⟩
    · rcases hv with hv₁ | hv₂
      · obtain ⟨w, hw⟩ := ih₁.2.2 v hv₁; exact ⟨w, Or.inl hw⟩
      · obtain ⟨w, hw⟩ := ih₂.2.2 v hv₂; exact ⟨w, Or.inr hw⟩

private lemma edgeAssemblyTree_mono_subgraph {V : Type*} {G : SimpleGraph V}
    (hacyc : G.IsAcyclic) {H K : G.Subgraph} {d : ℕ}
    (ht : EdgeAssemblyTree G H d) (hKc : K.Connected) (hKne : K.edgeSet.Nonempty)
    (hKsp : ∀ v ∈ K.verts, ∃ w, K.Adj v w) (hsub : K.edgeSet ⊆ H.edgeSet) :
    ∃ d' ≤ d, EdgeAssemblyTree G K d' := by
  induction ht generalizing K with
  | @leaf u v h =>
    obtain ⟨e, heK⟩ := hKne
    have heuv : s(u, v) ∈ K.edgeSet := (by simpa using hsub heK : e = s(u, v)) ▸ heK
    have hKeq : K = G.subgraphOfAdj h := by
      have hes : K.edgeSet = {s(u, v)} := Set.Subset.antisymm
        (fun x hx ↦ by simpa using hsub hx) (fun x hx ↦ (mem_singleton_iff.mp hx) ▸ heuv)
      rw [← edgeSpanSubgraph_eq_of_edgeSpanned hKsp, hes]; ext a b
      · simp only [edgeSpanSubgraph, mem_ofPred_eq, SimpleGraph.subgraphOfAdj_verts,
          mem_insert_iff, mem_singleton_iff]
        refine ⟨fun ⟨_, _, hw⟩ ↦ ?_, ?_⟩
        · rw [Sym2.eq_iff] at hw; rcases hw with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
        · rintro (rfl | rfl) <;> [exact ⟨v, h, rfl⟩; exact ⟨u, h.symm, Sym2.eq_swap⟩]
      · simp only [edgeSpanSubgraph, SimpleGraph.subgraphOfAdj_adj, mem_singleton_iff]
        refine ⟨fun ⟨_, he⟩ ↦ he.symm, fun he ↦ ⟨?_, he.symm⟩⟩
        rw [Sym2.eq_iff] at he
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h
        · exact h.symm
    exact ⟨0, le_rfl, hKeq ▸ EdgeAssemblyTree.leaf h⟩
  | @node H₁ H₂ _ _ hc₁ hc₂ hdisj _ ht₁ ht₂ ih₁ ih₂ =>
    rw [SimpleGraph.Subgraph.edgeSet_sup] at hsub
    by_cases h1 : (H₁.edgeSet ∩ K.edgeSet).Nonempty
    · by_cases h2 : (H₂.edgeSet ∩ K.edgeSet).Nonempty
      · let R₁ := edgeSpanSubgraph G (H₁.edgeSet ∩ K.edgeSet)
        let R₂ := edgeSpanSubgraph G (H₂.edgeSet ∩ K.edgeSet)
        have hR₁c := edgeSpanSubgraph_connected_inter hacyc hc₁ hKc h1
        have hR₂c := edgeSpanSubgraph_connected_inter hacyc hc₂ hKc h2
        have hR₁ne : R₁.edgeSet.Nonempty := let ⟨e, he1, heK⟩ := h1;
          ⟨e, by rw [edgeSpanSubgraph_edgeSet]; exact ⟨K.edgeSet_subset heK, he1, heK⟩⟩
        have hR₂ne : R₂.edgeSet.Nonempty := let ⟨e, he2, heK⟩ := h2;
          ⟨e, by rw [edgeSpanSubgraph_edgeSet]; exact ⟨K.edgeSet_subset heK, he2, heK⟩⟩
        have hR₁sub : R₁.edgeSet ⊆ H₁.edgeSet := fun _ h ↦ by
          rw [edgeSpanSubgraph_edgeSet] at h; exact h.2.1
        have hR₂sub : R₂.edgeSet ⊆ H₂.edgeSet := fun _ h ↦ by
          rw [edgeSpanSubgraph_edgeSet] at h; exact h.2.1
        obtain ⟨d₁', hd₁', ht₁'⟩ := ih₁ hR₁c hR₁ne (fun _ ⟨w, hw⟩ ↦ ⟨w, hw⟩) hR₁sub
        obtain ⟨d₂', hd₂', ht₂'⟩ := ih₂ hR₂c hR₂ne (fun _ ⟨w, hw⟩ ↦ ⟨w, hw⟩) hR₂sub
        have hR_sup_edge : (R₁ ⊔ R₂).edgeSet = K.edgeSet := by
          rw [SimpleGraph.Subgraph.edgeSet_sup, edgeSpanSubgraph_edgeSet, edgeSpanSubgraph_edgeSet]
          ext e; refine ⟨fun h ↦ h.elim (fun x ↦ x.2.2) (fun x ↦ x.2.2), fun heK ↦ ?_⟩
          rcases hsub heK with he1 | he2
          · exact Or.inl ⟨K.edgeSet_subset heK, he1, heK⟩
          · exact Or.inr ⟨K.edgeSet_subset heK, he2, heK⟩
        have hR_sup_verts : (R₁ ⊔ R₂).verts = K.verts := by
          ext v; refine ⟨fun h ↦ h.elim (fun ⟨_, _, _, heK⟩ ↦ K.edge_vert heK)
            (fun ⟨_, _, _, heK⟩ ↦ K.edge_vert heK), fun hv ↦ ?_⟩
          obtain ⟨w, hw⟩ := hKsp v hv; have heK := K.mem_edgeSet.mpr hw
          rcases hsub heK with he1 | he2
          · exact Or.inl ⟨w, K.adj_sub hw, he1, heK⟩
          · exact Or.inr ⟨w, K.adj_sub hw, he2, heK⟩
        have hinter' : (R₁.verts ∩ R₂.verts).Nonempty := by
          by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
          obtain ⟨v₁, hv₁⟩ := hR₁c.nonempty; obtain ⟨v₂, hv₂⟩ := hR₂c.nonempty
          obtain ⟨p⟩ := hKc ⟨v₁, hR_sup_verts ▸ Or.inl hv₁⟩ ⟨v₂, hR_sup_verts ▸ Or.inr hv₂⟩
          have hstay : ∀ x y : K.verts, K.coe.Adj x y → (x.1 ∈ R₁.verts ↔ y.1 ∈ R₁.verts) := by
            intro ⟨x, _⟩ ⟨y, _⟩ hxy; have heK := K.mem_edgeSet.mpr hxy
            rcases hsub heK with he1 | he2
            · simp [show x ∈ R₁.verts from ⟨y, K.adj_sub hxy, he1, heK⟩,
                show y ∈ R₁.verts from ⟨x, (K.adj_sub hxy).symm, Sym2.eq_swap ▸ he1,
                  Sym2.eq_swap ▸ heK⟩]
            · have hx1 : x ∉ R₁.verts := fun h ↦
                Set.eq_empty_iff_forall_notMem.mp hempty x ⟨h, ⟨y, K.adj_sub hxy, he2, heK⟩⟩
              have hy1 : y ∉ R₁.verts := fun h ↦ Set.eq_empty_iff_forall_notMem.mp hempty y
                ⟨h, ⟨x, (K.adj_sub hxy).symm, Sym2.eq_swap ▸ he2, Sym2.eq_swap ▸ heK⟩⟩
              simp [hx1, hy1]
          exact Set.eq_empty_iff_forall_notMem.mp hempty v₂ ⟨(walk_prop_iff hstay p).mp hv₁, hv₂⟩
        have hKeq : R₁ ⊔ R₂ = K := by
          have hsp_sup : ∀ v ∈ (R₁ ⊔ R₂).verts, ∃ w, (R₁ ⊔ R₂).Adj v w := fun _ h ↦
            h.elim (fun ⟨w, hw⟩ ↦ ⟨w, Or.inl hw⟩) (fun ⟨w, hw⟩ ↦ ⟨w, Or.inr hw⟩)
          rw [← edgeSpanSubgraph_eq_of_edgeSpanned hsp_sup, hR_sup_edge,
            edgeSpanSubgraph_eq_of_edgeSpanned hKsp]
        exact ⟨max d₁' d₂' + 1, by omega,
          hKeq ▸ EdgeAssemblyTree.node hR₁c hR₂c (hdisj.mono hR₁sub hR₂sub) hinter' ht₁' ht₂'⟩
      · obtain ⟨d', hd', ht'⟩ := ih₁ hKc hKne hKsp (fun e heK ↦
          (hsub heK).elim id fun he2 ↦ False.elim (h2 ⟨e, he2, heK⟩))
        exact ⟨d', hd'.trans (le_trans (le_max_left _ _) (Nat.le_succ _)), ht'⟩
    · obtain ⟨d', hd', ht'⟩ := ih₂ hKc hKne hKsp (fun e heK ↦
        (hsub heK).elim (fun he1 ↦ False.elim (h1 ⟨e, he1, heK⟩)) id)
      exact ⟨d', hd'.trans (le_trans (le_max_right _ _) (Nat.le_succ _)), ht'⟩

private lemma subgraph_map_connected {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G →g G') {K : G.Subgraph} (hK : K.Connected) : (K.map f).Connected := by
  let φ : K.coe →g (K.map f).coe :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨f v, ⟨v, hv, rfl⟩⟩, map_rel' := fun h ↦ ⟨_, _, h, rfl, rfl⟩ }
  have : Nonempty (K.map f).verts := let ⟨u, hu⟩ := hK.nonempty; ⟨⟨f u, u, hu, rfl⟩⟩
  refine ⟨SimpleGraph.Connected.mk fun ⟨_, u, hu, rfl⟩ ⟨_, v, hv, rfl⟩ ↦
    (hK ⟨u, hu⟩ ⟨v, hv⟩).map φ⟩

private lemma edgeAssemblyTree_map {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G ↪g G') {H : G.Subgraph} {d : ℕ} (ht : EdgeAssemblyTree G H d) :
    EdgeAssemblyTree G' (H.map f.toHom) d := by
  induction ht with
  | leaf h => rw [SimpleGraph.map_subgraphOfAdj]; exact EdgeAssemblyTree.leaf (f.map_rel_iff.mpr h)
  | @node H₁ H₂ _ _ hc₁ hc₂ hdisj hinter _ _ ih₁ ih₂ =>
    have hdisj' : Disjoint (H₁.map f.toHom).edgeSet (H₂.map f.toHom).edgeSet := by
      rw [Set.disjoint_left]; intro e he₁ he₂
      induction e using Sym2.ind with | _ a b =>
      obtain ⟨u₁, v₁, hu₁v₁, ha₁, hb₁⟩ := (H₁.map f.toHom).mem_edgeSet.mp he₁
      obtain ⟨u₂, v₂, hu₂v₂, ha₂, hb₂⟩ := (H₂.map f.toHom).mem_edgeSet.mp he₂
      have hu := f.injective (ha₁.trans ha₂.symm); have hv := f.injective (hb₁.trans hb₂.symm)
      subst hu; subst hv
      exact Set.disjoint_left.mp hdisj (H₁.mem_edgeSet.mpr hu₁v₁) (H₂.mem_edgeSet.mpr hu₂v₂)
    have hinter' : ((H₁.map f.toHom).verts ∩ (H₂.map f.toHom).verts).Nonempty :=
      let ⟨v, hv₁, hv₂⟩ := hinter; ⟨f v, ⟨v, hv₁, rfl⟩, ⟨v, hv₂, rfl⟩⟩
    rw [SimpleGraph.Subgraph.map_sup]
    exact EdgeAssemblyTree.node (subgraph_map_connected f.toHom hc₁)
      (subgraph_map_connected f.toHom hc₂) hdisj' hinter' ih₁ ih₂

private lemma edgeAssemblyTree_pullback {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G ↪g G') {H : G'.Subgraph} {d : ℕ}
    (hsub : H.edgeSet ⊆ (SimpleGraph.Subgraph.map f.toHom ⊤).edgeSet)
    (ht : EdgeAssemblyTree G' H d) :
    ∃ K : G.Subgraph, K.map f.toHom = H ∧ EdgeAssemblyTree G K d := by
  induction ht with
  | @leaf a b hadj =>
    have hm : s(a, b) ∈ (SimpleGraph.Subgraph.map f.toHom ⊤).edgeSet := hsub (by simp)
    rw [SimpleGraph.Subgraph.mem_edgeSet, SimpleGraph.Subgraph.map_adj] at hm
    obtain ⟨u, v, _, rfl, rfl⟩ := hm
    refine ⟨G.subgraphOfAdj (f.map_rel_iff.mp hadj), ?_, EdgeAssemblyTree.leaf _⟩
    rw [SimpleGraph.map_subgraphOfAdj]
  | @node H₁ H₂ _ _ _ _ hdisj hinter _ _ ih₁ ih₂ =>
    obtain ⟨K₁, hK₁eq, htK₁⟩ := ih₁ (fun e he ↦
      hsub (by rw [SimpleGraph.Subgraph.edgeSet_sup]; exact Or.inl he))
    obtain ⟨K₂, hK₂eq, htK₂⟩ := ih₂ (fun e he ↦
      hsub (by rw [SimpleGraph.Subgraph.edgeSet_sup]; exact Or.inr he))
    have hdisj' : Disjoint K₁.edgeSet K₂.edgeSet := by
      rw [Set.disjoint_left]; intro e he₁ he₂
      induction e using Sym2.ind with | _ u v =>
      exact Set.disjoint_left.mp hdisj
        (hK₁eq ▸ (K₁.map f.toHom).mem_edgeSet.mpr ⟨u, v, K₁.mem_edgeSet.mp he₁, rfl, rfl⟩)
        (hK₂eq ▸ (K₂.map f.toHom).mem_edgeSet.mpr ⟨u, v, K₂.mem_edgeSet.mp he₂, rfl, rfl⟩)
    have hinter' : (K₁.verts ∩ K₂.verts).Nonempty := by
      obtain ⟨w, hw₁, hw₂⟩ := hinter; rw [← hK₁eq] at hw₁; rw [← hK₂eq] at hw₂
      obtain ⟨v₁, hv₁, rfl⟩ := hw₁; obtain ⟨v₂, hv₂, hv_eq⟩ := hw₂
      exact ⟨v₁, hv₁, f.injective hv_eq.symm ▸ hv₂⟩
    refine ⟨K₁ ⊔ K₂, ?_, EdgeAssemblyTree.node (edgeAssemblyTree_props htK₁).1
      (edgeAssemblyTree_props htK₂).1 hdisj' hinter' htK₁ htK₂⟩
    rw [SimpleGraph.Subgraph.map_sup, hK₁eq, hK₂eq]

private lemma bGraph_edgeAssemblyTree_upper (n : ℕ) :
    EdgeAssemblyTree (bGraph n) ⊤ (2 * n) := by
  induction n with
  | zero =>
    have htop : (⊤ : (bGraph 0).Subgraph) = (bGraph 0).subgraphOfAdj
        (bGraph_adj_none_some.mpr rfl : (bGraph 0).Adj none (some .node)) := by
      ext v w
      · change True ↔ _ ; simp only [SimpleGraph.subgraphOfAdj_verts, mem_insert_iff,
          mem_singleton_iff, true_iff]
        rcases v with _ | x
        · exact Or.inl rfl
        · cases x; exact Or.inr rfl
      · rw [SimpleGraph.subgraphOfAdj_adj, Sym2.eq_iff, SimpleGraph.Subgraph.top_adj]
        rcases v with _ | x <;> rcases w with _ | y
        · simp [bGraph]
        · cases y; simp [bGraph]
        · cases x; simp [bGraph]
        · cases x; cases y; simp [bGraph]
    rw [htop]; exact EdgeAssemblyTree.leaf _
  | succ n ih =>
    let e_top := (bGraph (n + 1)).subgraphOfAdj
      (bGraph_adj_none_some.mpr rfl : (bGraph (n + 1)).Adj none (some .node))
    let C (i : Fin 3) := (⊤ : (bGraph n).Subgraph).map (embedB n i).toHom
    have hC_tree (i : Fin 3) : EdgeAssemblyTree (bGraph (n + 1)) (C i) (2 * n) :=
      edgeAssemblyTree_map (embedB n i) ih
    have hC_conn (i : Fin 3) : (C i).Connected := (edgeAssemblyTree_props (hC_tree i)).1
    have disj_top_C (i : Fin 3) : Disjoint e_top.edgeSet (C i).edgeSet := by
      rw [Set.disjoint_left]; intro e he1 he2
      have heq : e = s(none, some .node) := by simpa [e_top] using he1
      subst heq; obtain ⟨u, _, _, hu, _⟩ := (C i).mem_edgeSet.mp he2
      rcases u with _ | _ <;> simp [embedB] at hu
    have disj_CC {i j : Fin 3} (hij : i ≠ j) : Disjoint (C i).edgeSet (C j).edgeSet := by
      rw [Set.disjoint_left]; intro e he1 he2
      induction e using Sym2.ind with | _ a b =>
      obtain ⟨u₁, v₁, huv₁, ha₁, hb₁⟩ := (C i).mem_edgeSet.mp he1
      obtain ⟨u₂, v₂, huv₂, ha₂, hb₂⟩ := (C j).mem_edgeSet.mp he2
      simp only [SimpleGraph.Subgraph.top_adj] at huv₁ huv₂
      have hne₁ : a ≠ b := by
        rw [← ha₁, ← hb₁]; exact (embedB n i).injective.ne ((bGraph n).ne_of_adj huv₁)
      have hbranch : ∀ {k : Fin 3} {u : BVert n} {x : BVert (n + 1)},
          (embedB n k).toHom u = x → x = some .node ∨ ∃ w, x = some (.child k w) := by
        rintro k (_ | w) x rfl <;> [exact Or.inl rfl; exact Or.inr ⟨w, rfl⟩]
      rcases hbranch ha₁ with rfl | ⟨w, rfl⟩
      · rcases hbranch hb₁ with hbot | ⟨w, rfl⟩
        · exact hne₁ hbot.symm
        · rcases hbranch ha₂ with _ | ⟨w', h⟩ <;> rcases hbranch hb₂ with hbot | ⟨w', h⟩
          · simp at hbot
          · simp [hij] at h
          · simp at h
          · simp [hij] at h
      · rcases hbranch ha₂ with h | ⟨w', h⟩
        · simp at h
        · simp [hij] at h
    have hleft : EdgeAssemblyTree (bGraph (n + 1)) (e_top ⊔ C 0) (2 * n + 1) := by
      simpa using EdgeAssemblyTree.node (SimpleGraph.Subgraph.subgraphOfAdj_connected _)
        (hC_conn 0) (disj_top_C 0) ⟨some .node, by simp, ⟨none, trivial, rfl⟩⟩
        (EdgeAssemblyTree.leaf _) (hC_tree 0)
    have hright : EdgeAssemblyTree (bGraph (n + 1)) (C 1 ⊔ C 2) (2 * n + 1) := by
      simpa using EdgeAssemblyTree.node (hC_conn 1) (hC_conn 2) (disj_CC (by decide))
        ⟨some .node, ⟨none, trivial, rfl⟩, ⟨none, trivial, rfl⟩⟩ (hC_tree 1) (hC_tree 2)
    have hdisj_lr : Disjoint (e_top ⊔ C 0).edgeSet (C 1 ⊔ C 2).edgeSet := by
      rw [SimpleGraph.Subgraph.edgeSet_sup, SimpleGraph.Subgraph.edgeSet_sup,
        Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
      exact ⟨⟨disj_top_C 1, disj_top_C 2⟩, ⟨disj_CC (by decide), disj_CC (by decide)⟩⟩
    have htop : (e_top ⊔ C 0) ⊔ (C 1 ⊔ C 2) = ⊤ := by
      ext a b
      · change a ∈ (e_top ⊔ C 0).verts ∪ (C 1 ⊔ C 2).verts ↔ a ∈ univ
        simp only [mem_union, mem_univ, iff_true]
        rcases a with _ | x
        · exact Or.inl (Or.inl (by simp [e_top]))
        · rcases x with _ | ⟨i, w⟩
          · exact Or.inl (Or.inl (by simp [e_top]))
          · fin_cases i
            · exact Or.inl (Or.inr ⟨some w, trivial, rfl⟩)
            · exact Or.inr (Or.inl ⟨some w, trivial, rfl⟩)
            · exact Or.inr (Or.inr ⟨some w, trivial, rfl⟩)
      · simp only [SimpleGraph.Subgraph.sup_adj, SimpleGraph.Subgraph.top_adj]
        refine ⟨fun h ↦ ?_, fun hab ↦ ?_⟩
        · rcases h with (h | h) | (h | h)
          · exact e_top.adj_sub h
          · exact (C 0).adj_sub h
          · exact (C 1).adj_sub h
          · exact (C 2).adj_sub h
        · rcases a with _ | a' <;> rcases b with _ | b'
          · simp [bGraph] at hab
          · simp only [bGraph_adj_none_some] at hab; subst hab
            exact Or.inl (Or.inl (by simp [e_top]))
          · simp only [bGraph_adj_some_none] at hab; subst hab
            exact Or.inl (Or.inl (by simp [e_top]))
          · rcases a' with _ | ⟨ia, ua⟩ <;> rcases b' with _ | ⟨ib, ub⟩
            · simp [bGraph] at hab
            · rw [bGraph_adj_some_some] at hab; have : ub = .node := hab; subst this; fin_cases ib
              · exact Or.inl (Or.inr ⟨none, some .node, bGraph_adj_none_some.mpr rfl, rfl, rfl⟩)
              · exact Or.inr (Or.inl ⟨none, some .node, bGraph_adj_none_some.mpr rfl, rfl, rfl⟩)
              · exact Or.inr (Or.inr ⟨none, some .node, bGraph_adj_none_some.mpr rfl, rfl, rfl⟩)
            · rw [bGraph_adj_some_some] at hab; have : ua = .node := hab; subst this; fin_cases ia
              · exact Or.inl (Or.inr ⟨some .node, none, bGraph_adj_some_none.mpr rfl, rfl, rfl⟩)
              · exact Or.inr (Or.inl ⟨some .node, none, bGraph_adj_some_none.mpr rfl, rfl, rfl⟩)
              · exact Or.inr (Or.inr ⟨some .node, none, bGraph_adj_some_none.mpr rfl, rfl, rfl⟩)
            · rcases hab with ⟨rfl, hadj⟩; fin_cases ia
              · exact Or.inl (Or.inr ⟨some ua, some ub, bGraph_adj_some_some.mpr hadj, rfl, rfl⟩)
              · exact Or.inr (Or.inl ⟨some ua, some ub, bGraph_adj_some_some.mpr hadj, rfl, rfl⟩)
              · exact Or.inr (Or.inr ⟨some ua, some ub, bGraph_adj_some_some.mpr hadj, rfl, rfl⟩)
    rw [← htop]
    have hnode := EdgeAssemblyTree.node (edgeAssemblyTree_props hleft).1
      (edgeAssemblyTree_props hright).1 hdisj_lr
      ⟨some .node, Or.inr ⟨none, trivial, rfl⟩, Or.inl ⟨none, trivial, rfl⟩⟩ hleft hright
    rwa [show max (2 * n + 1) (2 * n + 1) + 1 = 2 * (n + 1) by omega] at hnode

private lemma bGraph_depth_ge : ∀ n : ℕ, ∀ d, EdgeAssemblyTree (bGraph n) ⊤ d → 2 * n ≤ d := by
  intro n; induction n with
  | zero => intro _ _; exact Nat.zero_le _
  | succ n ih =>
    let branch (i : Fin 3) : (bGraph (n + 1)).Subgraph :=
      (⊤ : (bGraph n).Subgraph).map (embedB n i).toHom
    have hbranch_depth : ∀ (i : Fin 3) {H : (bGraph (n + 1)).Subgraph} {d : ℕ},
        EdgeAssemblyTree (bGraph (n + 1)) H d → (branch i).edgeSet ⊆ H.edgeSet → 2 * n ≤ d := by
      intro i H d ht hsub
      have hb_props := edgeAssemblyTree_props (edgeAssemblyTree_map (embedB n i)
        (bGraph_edgeAssemblyTree_upper n))
      obtain ⟨d', hd', ht'⟩ := edgeAssemblyTree_mono_subgraph (bGraph_isAcyclic (n + 1))
        ht hb_props.1 hb_props.2.1 hb_props.2.2 hsub
      obtain ⟨K, hKeq, htK⟩ := edgeAssemblyTree_pullback (embedB n i) Subset.rfl ht'
      have hK_top : K = ⊤ := by
        ext v w
        · change v ∈ K.verts ↔ True; simp only [iff_true]
          have hv : (embedB n i) v ∈ (branch i).verts := ⟨v, trivial, rfl⟩
          dsimp only [branch] at hv
          rw [← hKeq] at hv; obtain ⟨v', hv', heqv⟩ := hv
          exact (embedB n i).injective heqv ▸ hv'
        · refine ⟨fun h ↦ K.adj_sub h, fun h ↦ ?_⟩
          have he : (branch i).Adj (embedB n i v) (embedB n i w) := ⟨v, w, h, rfl, rfl⟩
          dsimp only [branch] at he
          rw [← hKeq] at he; obtain ⟨v', w', hv'w', heqv, heqw⟩ := he
          rwa [← (embedB n i).injective heqv, ← (embedB n i).injective heqw]
      exact (ih d' (hK_top ▸ htK)).trans hd'
    have h_avoid_branch : ∀ {H_a H_b : (bGraph (n + 1)).Subgraph} {i : Fin 3},
        (branch i).edgeSet ⊆ (H_a ⊔ H_b).edgeSet → Disjoint H_a.edgeSet H_b.edgeSet →
        H_b.Connected → some (.node : BSub (n + 1)) ∈ H_b.verts →
        s(some (.node : BSub (n + 1)), some (.child i .node)) ∈ H_a.edgeSet →
        (branch i).edgeSet ⊆ H_a.edgeSet := by
      intro H_a H_b i hcover hdisj hconn hstem he_i e he_img
      by_contra he_not_a
      have he_in_b : e ∈ H_b.edgeSet := by
        have := hcover he_img; rw [SimpleGraph.Subgraph.edgeSet_sup] at this
        exact this.resolve_left he_not_a
      induction e using Sym2.ind with | _ a b =>
      obtain ⟨u, v, huv, rfl, rfl⟩ := (branch i).mem_edgeSet.mp he_img
      simp only [SimpleGraph.Subgraph.top_adj] at huv
      have hex_in_branch : ∃ w : BSub n, some (.child i w) ∈ H_b.verts := by
        rcases u with _ | w
        · rcases v with _ | w
          · exact absurd rfl ((bGraph n).ne_of_adj huv)
          · exact ⟨w, H_b.edge_vert (Sym2.eq_swap ▸ he_in_b)⟩
        · exact ⟨w, H_b.edge_vert he_in_b⟩
      obtain ⟨w₀, hw₀⟩ := hex_in_branch
      obtain ⟨q⟩ := hconn ⟨some (.child i w₀), hw₀⟩ ⟨some .node, hstem⟩
      have h_must_cross : ∀ {x dst : BVert (n + 1)} (r : (bGraph (n + 1)).Walk x dst),
          dst = some .node → (∃ w : BSub n, x = some (.child i w)) →
          s(some (.node : BSub (n + 1)), some (.child i .node)) ∈ r.edges := by
        intro x dst r hdst hx; induction r with
        | nil => subst hdst; obtain ⟨w, h⟩ := hx; simp at h
        | @cons x y z hadj _ ih_r =>
          obtain ⟨w, rfl⟩ := hx; rcases y with _ | y'
          · simp [bGraph] at hadj
          · rcases y' with _ | ⟨j, w'⟩
            · have hw : w = .node := hadj; subst hw
              exact Sym2.eq_swap ▸ List.mem_cons_self
            · rcases hadj with ⟨rfl, _⟩; exact List.mem_cons_of_mem _ (ih_r hdst ⟨w', rfl⟩)
      have hcross := h_must_cross (q.map H_b.hom) rfl ⟨w₀, rfl⟩
      rw [SimpleGraph.Walk.edges_map H_b.hom q, List.mem_map] at hcross
      obtain ⟨e_b, he_b_mem, he_b_eq⟩ := hcross
      have he_b_set : Sym2.map H_b.hom e_b ∈ H_b.edgeSet := by
        refine Sym2.ind (fun ⟨_, _⟩ ⟨_, _⟩ hm ↦ H_b.mem_edgeSet.mpr (q.adj_of_mem_edges hm))
          e_b he_b_mem
      exact Set.disjoint_left.mp hdisj he_i (he_b_eq ▸ he_b_set)
    have h_avoid_stem : ∀ {H_a H_b : (bGraph (n + 1)).Subgraph},
        (∀ j : Fin 3, (branch j).edgeSet ⊆ (H_a ⊔ H_b).edgeSet) →
        H_b.Connected → H_b.edgeSet.Nonempty →
        some (.node : BSub (n + 1)) ∉ H_b.verts →
        ∃ i₀ : Fin 3, ∀ j : Fin 3, j ≠ i₀ → (branch j).edgeSet ⊆ H_a.edgeSet := by
      intro H_a H_b hcover hconn hne hns
      obtain ⟨e₂, he₂⟩ := hne
      induction e₂ using Sym2.ind with | _ a₂ b₂ =>
      have hadj₂ := H_b.adj_sub (H_b.mem_edgeSet.mp he₂)
      have ha₂_ne : a₂ ≠ some .node := fun h ↦ hns (h ▸ H_b.edge_vert he₂)
      have hb₂_ne : b₂ ≠ some .node := fun h ↦ hns (h ▸ H_b.edge_vert (Sym2.eq_swap ▸ he₂))
      obtain ⟨i₀, w₀, ha_eq⟩ : ∃ i₀ w₀, a₂ = some (.child i₀ w₀) := by
        rcases a₂ with _ | x
        · rcases b₂ with _ | y
          · simp [bGraph] at hadj₂
          · simp only [bGraph_adj_none_some] at hadj₂; subst hadj₂; exact absurd rfl hb₂_ne
        · rcases x with _ | ⟨i₀, w₀⟩
          · exact absurd rfl ha₂_ne
          · exact ⟨i₀, w₀, rfl⟩
      refine ⟨i₀, fun j hj e he_img ↦ ?_⟩
      by_contra he_not_a
      have he_in_b : e ∈ H_b.edgeSet := by
        have := hcover j he_img; rw [SimpleGraph.Subgraph.edgeSet_sup] at this
        exact this.resolve_left he_not_a
      induction e using Sym2.ind with | _ a b =>
      obtain ⟨u, v, huv, rfl, rfl⟩ := (branch j).mem_edgeSet.mp he_img
      simp only [SimpleGraph.Subgraph.top_adj] at huv
      have hex_b : ∃ w, some (.child j w) ∈ H_b.verts := by
        rcases u with _ | w
        · rcases v with _ | w
          · exact absurd rfl ((bGraph n).ne_of_adj huv)
          · exact ⟨w, H_b.edge_vert (Sym2.eq_swap ▸ he_in_b)⟩
        · exact ⟨w, H_b.edge_vert he_in_b⟩
      obtain ⟨w, hw⟩ := hex_b
      obtain ⟨q⟩ := hconn ⟨a₂, H_b.edge_vert he₂⟩ ⟨some (.child j w), hw⟩
      have h_stay : ∀ x y : H_b.verts, H_b.coe.Adj x y →
          ((∃ w', x.1 = some (.child i₀ w')) ↔ (∃ w', y.1 = some (.child i₀ w'))) := by
        intro ⟨x, hx⟩ ⟨y, hy⟩ hxy; have hxyG := H_b.adj_sub hxy
        rcases x with _ | x' <;> rcases y with _ | y'
        · simp [bGraph] at hxyG
        · simp only [bGraph_adj_none_some] at hxyG; subst hxyG; exact absurd hy hns
        · simp only [bGraph_adj_some_none] at hxyG; subst hxyG; exact absurd hx hns
        · rcases x' with _ | ⟨_, _⟩ <;> rcases y' with _ | ⟨_, _⟩
          · simp [bGraph] at hxyG
          · exact absurd hx hns
          · exact absurd hy hns
          · rcases hxyG with ⟨rfl, _⟩; simp
      obtain ⟨_, h_eq⟩ := (walk_prop_iff h_stay q).mp ⟨w₀, ha_eq⟩
      simp [hj] at h_eq
    have htwo : ∀ {H : (bGraph (n + 1)).Subgraph} {d : ℕ} {i₁ i₂ : Fin 3},
        i₁ ≠ i₂ → EdgeAssemblyTree (bGraph (n + 1)) H d →
        (branch i₁).edgeSet ⊆ H.edgeSet → (branch i₂).edgeSet ⊆ H.edgeSet → 2 * n + 1 ≤ d := by
      intro H d i₁ i₂ hne ht hsub₁ hsub₂
      generalize hHeq : H = H₀ at ht
      cases ht with
      | leaf h =>
        exfalso
        have he1 : s(some (.node : BSub (n + 1)), some (.child i₁ .node)) ∈ H.edgeSet :=
          hsub₁ ⟨none, some .node, bGraph_adj_none_some.mpr rfl, rfl, rfl⟩
        have he2 : s(some (.node : BSub (n + 1)), some (.child i₂ .node)) ∈ H.edgeSet :=
          hsub₂ ⟨none, some .node, bGraph_adj_none_some.mpr rfl, rfl, rfl⟩
        rw [hHeq, SimpleGraph.edgeSet_subgraphOfAdj, mem_singleton_iff] at he1 he2
        have heq := he1.trans he2.symm
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h⟩ | ⟨h, _⟩ <;> simp_all
      | @node K₁ K₂ d₁ d₂ hc₁ hc₂ hdisj _ ht₁ ht₂ =>
        have hsub₁' : (branch i₁).edgeSet ⊆ (K₁ ⊔ K₂).edgeSet := hHeq ▸ hsub₁
        have hsub₂' : (branch i₂).edgeSet ⊆ (K₁ ⊔ K₂).edgeSet := hHeq ▸ hsub₂
        have hstep : 2 * n ≤ d₁ ∨ 2 * n ≤ d₂ := by
          by_cases hk1 : some (.node : BSub (n + 1)) ∈ K₁.verts
          · by_cases hk2 : some (.node : BSub (n + 1)) ∈ K₂.verts
            · have he1 :
                  s(some (.node : BSub (n + 1)), some (.child i₁ .node)) ∈ (K₁ ⊔ K₂).edgeSet :=
                hsub₁' ⟨none, some .node, bGraph_adj_none_some.mpr rfl, rfl, rfl⟩
              rw [SimpleGraph.Subgraph.edgeSet_sup] at he1
              rcases he1 with he1 | he1
              · exact Or.inl (hbranch_depth i₁ ht₁ (h_avoid_branch hsub₁' hdisj hc₂ hk2 he1))
              · exact Or.inr (hbranch_depth i₁ ht₂
                  (h_avoid_branch (by rw [sup_comm]; exact hsub₁') hdisj.symm hc₁ hk1 he1))
            · have h_sub : (branch i₁).edgeSet ⊆ K₁.edgeSet ∨ (branch i₂).edgeSet ⊆ K₁.edgeSet := by
                by_contra hnot; push Not at hnot
                obtain ⟨e₁, he₁_br, he₁_n⟩ := not_subset.mp hnot.1
                obtain ⟨e₂, he₂_br, he₂_n⟩ := not_subset.mp hnot.2
                have he₁_2 : e₁ ∈ K₂.edgeSet := by
                  have hmem := hsub₁' he₁_br
                  rw [SimpleGraph.Subgraph.edgeSet_sup] at hmem
                  exact hmem.resolve_left he₁_n
                have he₂_2 : e₂ ∈ K₂.edgeSet := by
                  have hmem := hsub₂' he₂_br
                  rw [SimpleGraph.Subgraph.edgeSet_sup] at hmem
                  exact hmem.resolve_left he₂_n
                induction e₁ using Sym2.ind with | _ a₁ b₁ =>
                induction e₂ using Sym2.ind with | _ a₂ b₂ =>
                obtain ⟨u₁, v₁, huv₁, rfl, rfl⟩ := (branch i₁).mem_edgeSet.mp he₁_br
                obtain ⟨u₂, v₂, huv₂, rfl, rfl⟩ := (branch i₂).mem_edgeSet.mp he₂_br
                simp only [SimpleGraph.Subgraph.top_adj] at huv₁ huv₂
                obtain ⟨w₁, hw₁⟩ : ∃ w₁, some (.child i₁ w₁) ∈ K₂.verts := by
                  rcases u₁ with _ | w <;> rcases v₁ with _ | w
                  · exact absurd rfl ((bGraph n).ne_of_adj huv₁)
                  · exact ⟨w, K₂.edge_vert (Sym2.eq_swap ▸ he₁_2)⟩
                  · exact ⟨_, K₂.edge_vert he₁_2⟩
                  · exact ⟨_, K₂.edge_vert he₁_2⟩
                obtain ⟨w₂, hw₂⟩ : ∃ w₂, some (.child i₂ w₂) ∈ K₂.verts := by
                  rcases u₂ with _ | w <;> rcases v₂ with _ | w
                  · exact absurd rfl ((bGraph n).ne_of_adj huv₂)
                  · exact ⟨w, K₂.edge_vert (Sym2.eq_swap ▸ he₂_2)⟩
                  · exact ⟨_, K₂.edge_vert he₂_2⟩
                  · exact ⟨_, K₂.edge_vert he₂_2⟩
                obtain ⟨q⟩ := hc₂ ⟨some (.child i₁ w₁), hw₁⟩ ⟨some (.child i₂ w₂), hw₂⟩
                have h_stay : ∀ x y : K₂.verts, K₂.coe.Adj x y →
                    ((∃ w', x.1 = some (.child i₁ w')) ↔ (∃ w', y.1 = some (.child i₁ w'))) := by
                  intro ⟨x, hx⟩ ⟨y, hy⟩ hxy; have hxyG := K₂.adj_sub hxy
                  rcases x with _ | x' <;> rcases y with _ | y'
                  · simp [bGraph] at hxyG
                  · simp only [bGraph_adj_none_some] at hxyG; subst hxyG; exact absurd hy hk2
                  · simp only [bGraph_adj_some_none] at hxyG; subst hxyG; exact absurd hx hk2
                  · rcases x' with _ | ⟨_, _⟩ <;> rcases y' with _ | ⟨_, _⟩
                    · simp [bGraph] at hxyG
                    · exact absurd hx hk2
                    · exact absurd hy hk2
                    · rcases hxyG with ⟨rfl, _⟩; simp
                obtain ⟨_, h_eq⟩ := (walk_prop_iff h_stay q).mp ⟨w₁, rfl⟩
                simp only [Option.some.injEq, BSub.child.injEq] at h_eq
                exact hne h_eq.1.symm
              rcases h_sub with h | h
              · exact Or.inl (hbranch_depth i₁ ht₁ h)
              · exact Or.inl (hbranch_depth i₂ ht₁ h)
          · have h_sub : (branch i₁).edgeSet ⊆ K₂.edgeSet ∨ (branch i₂).edgeSet ⊆ K₂.edgeSet := by
              by_contra hnot; push Not at hnot
              obtain ⟨e₁, he₁_br, he₁_n⟩ := not_subset.mp hnot.1
              obtain ⟨e₂, he₂_br, he₂_n⟩ := not_subset.mp hnot.2
              have he₁_1 : e₁ ∈ K₁.edgeSet := by
                have hmem := hsub₁' he₁_br
                rw [SimpleGraph.Subgraph.edgeSet_sup] at hmem
                exact hmem.resolve_right he₁_n
              have he₂_1 : e₂ ∈ K₁.edgeSet := by
                have hmem := hsub₂' he₂_br
                rw [SimpleGraph.Subgraph.edgeSet_sup] at hmem
                exact hmem.resolve_right he₂_n
              induction e₁ using Sym2.ind with | _ a₁ b₁ =>
              induction e₂ using Sym2.ind with | _ a₂ b₂ =>
              obtain ⟨u₁, v₁, huv₁, rfl, rfl⟩ := (branch i₁).mem_edgeSet.mp he₁_br
              obtain ⟨u₂, v₂, huv₂, rfl, rfl⟩ := (branch i₂).mem_edgeSet.mp he₂_br
              simp only [SimpleGraph.Subgraph.top_adj] at huv₁ huv₂
              obtain ⟨w₁, hw₁⟩ : ∃ w₁, some (.child i₁ w₁) ∈ K₁.verts := by
                rcases u₁ with _ | w <;> rcases v₁ with _ | w
                · exact absurd rfl ((bGraph n).ne_of_adj huv₁)
                · exact ⟨w, K₁.edge_vert (Sym2.eq_swap ▸ he₁_1)⟩
                · exact ⟨_, K₁.edge_vert he₁_1⟩
                · exact ⟨_, K₁.edge_vert he₁_1⟩
              obtain ⟨w₂, hw₂⟩ : ∃ w₂, some (.child i₂ w₂) ∈ K₁.verts := by
                rcases u₂ with _ | w <;> rcases v₂ with _ | w
                · exact absurd rfl ((bGraph n).ne_of_adj huv₂)
                · exact ⟨w, K₁.edge_vert (Sym2.eq_swap ▸ he₂_1)⟩
                · exact ⟨_, K₁.edge_vert he₂_1⟩
                · exact ⟨_, K₁.edge_vert he₂_1⟩
              obtain ⟨q⟩ := hc₁ ⟨some (.child i₁ w₁), hw₁⟩ ⟨some (.child i₂ w₂), hw₂⟩
              have h_stay : ∀ x y : K₁.verts, K₁.coe.Adj x y →
                  ((∃ w', x.1 = some (.child i₁ w')) ↔ (∃ w', y.1 = some (.child i₁ w'))) := by
                intro ⟨x, hx⟩ ⟨y, hy⟩ hxy; have hxyG := K₁.adj_sub hxy
                rcases x with _ | x' <;> rcases y with _ | y'
                · simp [bGraph] at hxyG
                · simp only [bGraph_adj_none_some] at hxyG; subst hxyG; exact absurd hy hk1
                · simp only [bGraph_adj_some_none] at hxyG; subst hxyG; exact absurd hx hk1
                · rcases x' with _ | ⟨_, _⟩ <;> rcases y' with _ | ⟨_, _⟩
                  · simp [bGraph] at hxyG
                  · exact absurd hx hk1
                  · exact absurd hy hk1
                  · rcases hxyG with ⟨rfl, _⟩; simp
              obtain ⟨_, h_eq⟩ := (walk_prop_iff h_stay q).mp ⟨w₁, rfl⟩
              simp only [Option.some.injEq, BSub.child.injEq] at h_eq
              exact hne h_eq.1.symm
            rcases h_sub with h | h
            · exact Or.inr (hbranch_depth i₁ ht₂ h)
            · exact Or.inr (hbranch_depth i₂ ht₂ h)
        omega
    intro d ht
    generalize htop_eq : (⊤ : (bGraph (n + 1)).Subgraph) = H₀ at ht
    cases ht with
    | leaf h =>
      exfalso
      have he1 :
          s(none, some (.node : BSub (n + 1))) ∈ (⊤ : (bGraph (n + 1)).Subgraph).edgeSet :=
        (⊤ : (bGraph (n + 1)).Subgraph).mem_edgeSet.mpr (SimpleGraph.Subgraph.top_adj.mpr
          (bGraph_adj_none_some.mpr rfl))
      have he2 : s(some (.node : BSub (n + 1)), some (.child 0 .node)) ∈
          (⊤ : (bGraph (n + 1)).Subgraph).edgeSet :=
        (⊤ : (bGraph (n + 1)).Subgraph).mem_edgeSet.mpr (SimpleGraph.Subgraph.top_adj.mpr
          (bGraph_adj_some_some.mpr (by simp)))
      rw [htop_eq, SimpleGraph.edgeSet_subgraphOfAdj] at he1 he2
      simp only [mem_singleton_iff, Sym2.eq_iff] at he1 he2
      rcases he1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases he2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
      · exact absurd (h1a.trans h2a.symm) (by simp)
      · exact absurd (h1a.trans h2b.symm) (by simp)
      · exact absurd (h1a.trans h2b.symm) (by simp)
      · exact absurd (h1b.trans h2b.symm) (by simp)
    | @node H₁ H₂ d₁ d₂ hc₁ hc₂ hdisj _ ht₁ ht₂ =>
      have hp₁ := edgeAssemblyTree_props ht₁; have hp₂ := edgeAssemblyTree_props ht₂
      have hcov : ∀ j : Fin 3, (branch j).edgeSet ⊆ (H₁ ⊔ H₂).edgeSet := fun j e he ↦
        htop_eq ▸ SimpleGraph.Subgraph.edgeSet_mono le_top he
      by_cases hs1 : some (.node : BSub (n + 1)) ∈ H₁.verts
      · by_cases hs2 : some (.node : BSub (n + 1)) ∈ H₂.verts
        · have hbr : ∀ i : Fin 3,
              (branch i).edgeSet ⊆ H₁.edgeSet ∨ (branch i).edgeSet ⊆ H₂.edgeSet := fun i ↦ by
            have he_i : s(some (.node : BSub (n + 1)), some (.child i .node)) ∈ (H₁ ⊔ H₂).edgeSet :=
              hcov i ⟨none, some .node, bGraph_adj_none_some.mpr rfl, rfl, rfl⟩
            rw [SimpleGraph.Subgraph.edgeSet_sup] at he_i
            rcases he_i with hi1 | hi2
            · exact Or.inl (h_avoid_branch (hcov i) hdisj hc₂ hs2 hi1)
            · exact Or.inr (h_avoid_branch (by rw [sup_comm]; exact hcov i) hdisj.symm hc₁ hs1 hi2)
          rcases hbr 0 with h0 | h0 <;> rcases hbr 1 with h1 | h1 <;> rcases hbr 2 with h2 | h2
          · have := htwo (by decide : (0 : Fin 3) ≠ 1) ht₁ h0 h1; omega
          · have := htwo (by decide : (0 : Fin 3) ≠ 1) ht₁ h0 h1; omega
          · have := htwo (by decide : (0 : Fin 3) ≠ 2) ht₁ h0 h2; omega
          · have := htwo (by decide : (1 : Fin 3) ≠ 2) ht₂ h1 h2; omega
          · have := htwo (by decide : (1 : Fin 3) ≠ 2) ht₁ h1 h2; omega
          · have := htwo (by decide : (0 : Fin 3) ≠ 2) ht₂ h0 h2; omega
          · have := htwo (by decide : (0 : Fin 3) ≠ 1) ht₂ h0 h1; omega
          · have := htwo (by decide : (0 : Fin 3) ≠ 1) ht₂ h0 h1; omega
        · obtain ⟨i₀, hi₀⟩ := h_avoid_stem hcov hc₂ hp₂.2.1 hs2
          have : ∃ i₁ i₂ : Fin 3, i₁ ≠ i₂ ∧ i₁ ≠ i₀ ∧ i₂ ≠ i₀ := by
            fin_cases i₀
            · exact ⟨1, 2, by decide, by decide, by decide⟩
            · exact ⟨0, 2, by decide, by decide, by decide⟩
            · exact ⟨0, 1, by decide, by decide, by decide⟩
          obtain ⟨i₁, i₂, hne, h1ne, h2ne⟩ := this
          have := htwo hne ht₁ (hi₀ i₁ h1ne) (hi₀ i₂ h2ne); omega
      · obtain ⟨i₀, hi₀⟩ :=
          h_avoid_stem (fun j ↦ by rw [sup_comm]; exact hcov j) hc₁ hp₁.2.1 hs1
        have : ∃ i₁ i₂ : Fin 3, i₁ ≠ i₂ ∧ i₁ ≠ i₀ ∧ i₂ ≠ i₀ := by
          fin_cases i₀
          · exact ⟨1, 2, by decide, by decide, by decide⟩
          · exact ⟨0, 2, by decide, by decide, by decide⟩
          · exact ⟨0, 1, by decide, by decide, by decide⟩
        obtain ⟨i₁, i₂, hne, h1ne, h2ne⟩ := this
        have := htwo hne ht₂ (hi₀ i₁ h1ne) (hi₀ i₂ h2ne); omega

/-- For every `k : ℕ`, `bGraph k` has exact edge-assembly depth `2 * k`. -/
theorem bGraph_exact_depth (k : ℕ) :
    EdgeAssemblyTree (bGraph k) ⊤ (2 * k) ∧ ∀ d, EdgeAssemblyTree (bGraph k) ⊤ d → 2 * k ≤ d :=
  ⟨bGraph_edgeAssemblyTree_upper k, bGraph_depth_ge k⟩

/-- For every constant `C : ℕ`, `T := bGraph (4 * (C + 2))` is a max-degree-4 tree whose
binary edge-assembly depth strictly exceeds `⌈log₂ S⌉ + C`. -/
theorem witness4_centroid_bound_fails (C : ℕ) :
    let k := 4 * (C + 2)
    let T := bGraph k
    let _ := Classical.decRel T.Adj
    T.IsTree ∧ (∀ v, T.degree v ≤ 4) ∧
      Finset.card T.edgeFinset = (3 ^ (k + 1) - 1) / 2 ∧
      (∀ d, EdgeAssemblyTree T ⊤ d → Nat.clog 2 (Finset.card T.edgeFinset) + C < d) := by
  intro k T _
  have hpow : 3 ^ (4 * C + 9) ≤ 2 ^ (7 * C + 15) := by
    induction C with
    | zero => norm_num
    | succ C ih =>
      calc 3 ^ (4 * (C + 1) + 9) = 3 ^ (4 * C + 9) * 81 := by ring
        _ ≤ 2 ^ (7 * C + 15) * 128 := Nat.mul_le_mul ih (by decide)
        _ = 2 ^ (7 * (C + 1) + 15) := by ring
  refine ⟨bGraph_isTree k, bGraph_degree_le_four k, bGraph_edge_card k, fun d hd ↦ ?_⟩
  have hcard : Finset.card T.edgeFinset ≤ 2 ^ (7 * C + 15) := by
    rw [bGraph_edge_card k]
    have hk : k + 1 = 4 * C + 9 := by omega
    rw [hk]
    exact (Nat.div_le_self _ 2).trans ((Nat.sub_le _ 1).trans hpow)
  have hclog : Nat.clog 2 (Finset.card T.edgeFinset) ≤ 7 * C + 15 :=
    Nat.clog_le_iff_le_pow (by decide) |>.mpr hcard
  have hdepth : 2 * k ≤ d := bGraph_depth_ge k d hd
  omega

/-- Concrete molecular-degree counterexample for `C = 2`: `bGraph 9` is a max-degree-4 tree
with `29,524` edges (`⌈log₂ 29524⌉ + 2 = 17`) yet requires assembly depth `≥ 18`. -/
theorem witness4_molecular_c2_counterexample :
    let T := bGraph 9
    let _ := Classical.decRel T.Adj
    T.IsTree ∧ (∀ v, T.degree v ≤ 4) ∧ Finset.card T.edgeFinset = 29524 ∧
      (∀ d, EdgeAssemblyTree T ⊤ d → Nat.clog 2 (Finset.card T.edgeFinset) + 2 < d) := by
  intro T _
  have hc : Finset.card T.edgeFinset = 29524 := by rw [bGraph_edge_card 9]; norm_num
  have hclog : Nat.clog 2 29524 = 15 := by
    refine le_antisymm (Nat.clog_le_iff_le_pow (by decide) |>.mpr (by norm_num)) ?_
    exact Nat.lt_clog_iff_pow_lt (by decide) |>.mpr (by norm_num)
  refine ⟨bGraph_isTree 9, bGraph_degree_le_four 9, hc, fun d hd ↦ ?_⟩
  have hdepth := bGraph_depth_ge 9 d hd
  rw [hc, hclog]
  omega

/-- The triangle `C₃` (`⊤ : SimpleGraph (Fin 3)`) cannot be written as an edge-disjoint union
of two connected nonempty subgraphs meeting in a single vertex (`n₁ + n₂ - 1 = n` fails). -/
theorem witness4_cycle_not_vertex_identified :
    let C3 : SimpleGraph (Fin 3) := ⊤
    ¬ ∃ H₁ H₂ : C3.Subgraph,
        H₁ ⊔ H₂ = ⊤ ∧ Disjoint H₁.edgeSet H₂.edgeSet ∧
        H₁.Connected ∧ H₂.Connected ∧ H₁.edgeSet.Nonempty ∧ H₂.edgeSet.Nonempty ∧
        (H₁.verts ∩ H₂.verts).ncard = 1 := by
  intro C3 ⟨H₁, H₂, hsup, hdisj, hc₁, hc₂, he₁, he₂, hcard⟩
  have hsub_two : ∀ {A B : C3.Subgraph}, A ⊔ B = ⊤ → Disjoint A.edgeSet B.edgeSet →
      B.edgeSet.Nonempty → (∃ u v : Fin 3, u ≠ v ∧ s(u, v) ∈ B.edgeSet) →
      (A.edgeSet.ncard ≥ 2 → (A.verts ∩ B.verts).ncard ≠ 1) := by
    intro A B _ _ _ ⟨u, v, huv, huvB⟩ hA2
    have huB : u ∈ B.verts := B.edge_vert huvB
    have hvB : v ∈ B.verts := B.edge_vert (Sym2.eq_swap ▸ huvB)
    have hverts_all : A.verts = univ := by
      ext x; refine ⟨fun _ ↦ mem_univ _, fun _ ↦ ?_⟩
      by_contra hxn
      have hsubA :
          A.edgeSet ⊆ { s(a, b) | (a : Fin 3) (b : Fin 3) (_ : a ≠ x) (_ : b ≠ x) } := by
        intro e he; induction e using Sym2.ind with | _ a b =>
        exact ⟨a, b, fun h ↦ hxn (h ▸ A.edge_vert he),
          fun h ↦ hxn (h ▸ A.edge_vert (Sym2.eq_swap ▸ he)), rfl⟩
      have hcard1 : A.edgeSet.ncard ≤ 1 := by
        obtain ⟨y, z, hyx, hzx, hyz⟩ : ∃ y z : Fin 3, y ≠ x ∧ z ≠ x ∧ y ≠ z := by
          fin_cases x <;> [exact ⟨1, 2, by decide, by decide, by decide⟩;
            exact ⟨0, 2, by decide, by decide, by decide⟩;
            exact ⟨0, 1, by decide, by decide, by decide⟩]
        have hsub1 : A.edgeSet ⊆ {s(y, z)} := by
          intro e he; obtain ⟨a, b, hax, hbx, rfl⟩ := hsubA he
          have hab : A.Adj a b := A.mem_edgeSet.mp he
          have hne : a ≠ b := C3.ne_of_adj (A.adj_sub hab)
          have hpair : ∀ a b x y z : Fin 3,
              a ≠ x → b ≠ x → a ≠ b → y ≠ x → z ≠ x → y ≠ z →
              (a = y ∧ b = z) ∨ (a = z ∧ b = y) := by decide
          rcases hpair a b x y z hax hbx hne hyx hzx hyz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            simp [Sym2.eq_swap]
        exact (Set.ncard_le_ncard hsub1 (finite_singleton _)).trans (by simp)
      omega
    have hpair : ({u, v} : Set (Fin 3)) ⊆ A.verts ∩ B.verts := fun w hw ↦
      ⟨hverts_all ▸ mem_univ _, hw.elim (· ▸ huB) (· ▸ hvB)⟩
    have hge2 : 2 ≤ (A.verts ∩ B.verts).ncard := by
      simpa [Set.ncard_pair huv] using Set.ncard_le_ncard hpair (Set.toFinite _)
    omega
  have htot : H₁.edgeSet.ncard + H₂.edgeSet.ncard = 3 := by
    have hU : H₁.edgeSet ∪ H₂.edgeSet = C3.edgeSet := by
      rw [← SimpleGraph.Subgraph.edgeSet_sup, hsup]; simp
    have hnc := Set.ncard_union_eq hdisj (Set.toFinite H₁.edgeSet) (Set.toFinite H₂.edgeSet)
    rw [hU] at hnc
    have hc3 : C3.edgeSet.ncard = 3 := by
      have hfin : C3.edgeSet = (({s(0, 1), s(0, 2), s(1, 2)} : Finset (Sym2 (Fin 3))) :
          Set (Sym2 (Fin 3))) := by
        ext e; induction e using Sym2.ind with | _ a b =>
        fin_cases a <;> fin_cases b <;> simp [C3, Sym2.eq_swap]
      rw [hfin, Set.ncard_coe_finset]; decide
    omega
  obtain ⟨e₁, he₁m⟩ := id he₁; obtain ⟨e₂, he₂m⟩ := id he₂
  induction e₁ using Sym2.ind with | _ u₁ v₁ =>
  induction e₂ using Sym2.ind with | _ u₂ v₂ =>
  have huv₁ : u₁ ≠ v₁ := C3.ne_of_adj (H₁.adj_sub (H₁.mem_edgeSet.mp he₁m))
  have huv₂ : u₂ ≠ v₂ := C3.ne_of_adj (H₂.adj_sub (H₂.mem_edgeSet.mp he₂m))
  rcases le_or_gt 2 H₁.edgeSet.ncard with h1ge | h1lt
  · exact hsub_two hsup hdisj he₂ ⟨u₂, v₂, huv₂, he₂m⟩ h1ge hcard
  · have h2ge : 2 ≤ H₂.edgeSet.ncard := by omega
    rw [inter_comm] at hcard
    exact hsub_two ((sup_comm (a := H₂) (b := H₁)).trans hsup) hdisj.symm
      he₁ ⟨u₁, v₁, huv₁, he₁m⟩ h2ge hcard

end Witness4


end Papers.arxiv_2606_21363
