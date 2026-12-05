module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpan Sadhukhan, Suraj Kumar Sahoo, "Sharp
   quadratic χ-binding functions for powers of bipartite graphs", arXiv:2608.27396,
   https://arxiv.org/abs/2608.27396. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DistancePower
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Quadratic Upper Bounds for Chromatic Numbers of Powers of Bipartite Graphs

This module formalizes the quadratic upper bounds for the chromatic number of distance powers of
finite graphs and bipartite graphs:

1. **Closed distance balls and clique bounds**: closed balls $B_G(v, s)$ in a finite simple graph
   $G$, the clique property of $B_G(v, s)$ in $G^r$ whenever $2s \le r$, the doubling inclusion
   $B_G(v, 2s) \subseteq \bigcup_{x \in B_G(v, s)} B_G(x, s)$, and the quadratic ball bound
   $|B_G(v, 2s)| \le \omega(G^r)^2$.
2. **Greedy vertex coloring**: every finite graph with maximum degree at most $k$ is
   $(k + 1)$-colorable, and every finite graph whose closed neighborhoods have cardinality at most
   $m$ is $m$-colorable.
3. **Even-power upper bound**: for any finite graph $G$ and $s \ge 1$,
   $\chi(G^{2s}) \le \omega(G^{2s})^2$.
4. **Bipartite walk parity and odd-power upper bound**: walks between vertices in the same partite
   set of a bipartite graph have even length, whence for any finite bipartite graph $G$ and
   $s \ge 1$, $\chi(G^{2s+1}) \le 2\,\omega(G^{2s+1})^2$.
5. **Combined upper bounds**: $\chi(G^r) \le 2\,\omega(G^r)^2$ for every finite bipartite graph
   $G$ and $r \ge 2$, and $\chi(G^1) \le 2$ for every bipartite graph $G$.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2608_27396

variable {V : Type*}

/-! ### 1. Closed Distance Balls and Clique Bounds -/

/-- The closed ball $B_G(v, s)$ of radius $s$ centered at $v$ in a finite simple graph $G$,
consisting of all vertices at extended graph distance at most $s$ from $v$. -/
noncomputable def closedBall [Fintype V] (G : SimpleGraph V) (v : V) (s : ℕ) : Finset V := by
  classical exact Finset.univ.filter (fun x ↦ G.edist v x ≤ s)

/-- Coercion of `closedBall` to a set of vertices. -/
theorem coe_closedBall [Fintype V] (G : SimpleGraph V) (v : V) (s : ℕ) :
    (closedBall G v s : Set V) = {x : V | G.edist v x ≤ s} := by
  classical
  ext x
  simp [closedBall]

/-- Membership characterization for closed distance balls in a finite simple graph. -/
@[simp]
theorem mem_closedBall_iff [Fintype V] {G : SimpleGraph V} {v x : V} {s : ℕ} :
    x ∈ closedBall G v s ↔ G.edist v x ≤ s := by
  classical
  simp [closedBall]

/-- Every vertex lies in its own closed ball of any radius. -/
theorem mem_closedBall_self [Fintype V] (G : SimpleGraph V) (v : V) (s : ℕ) :
    v ∈ closedBall G v s := by
  simp

/-- The closed ball $B_G(v, s)$ is a clique in the distance power $G^r$ whenever $2s \le r$. -/
theorem isClique_closedBall_graphPower [Fintype V] {G : SimpleGraph V} {r s : ℕ}
    (hrs : 2 * s ≤ r) (v : V) :
    (G.graphPower r).IsClique (closedBall G v s : Set V) := by
  intro x hx y hy hxy
  rw [Finset.mem_coe, mem_closedBall_iff] at hx hy
  rw [SimpleGraph.graphPower_adj]
  refine ⟨hxy, ?_⟩
  calc
    G.edist x y ≤ G.edist x v + G.edist v y := SimpleGraph.edist_triangle
    _ = G.edist v x + G.edist v y := by rw [SimpleGraph.edist_comm]
    _ ≤ (s : ℕ∞) + (s : ℕ∞) := add_le_add hx hy
    _ = ((2 * s : ℕ) : ℕ∞) := by push_cast; ring
    _ ≤ (r : ℕ∞) := Nat.cast_le.mpr hrs

/-- The cardinality of $B_G(v, s)$ is bounded by the clique number $\omega(G^r)$ when
$2s \le r$. -/
theorem card_closedBall_le_cliqueNum [Fintype V] {G : SimpleGraph V} {r s : ℕ}
    (hrs : 2 * s ≤ r) (v : V) :
    (closedBall G v s).card ≤ (G.graphPower r).cliqueNum :=
  (isClique_closedBall_graphPower hrs v).card_le_cliqueNum

private lemma exists_midpoint_of_walk {G : SimpleGraph V} {u v : V}
    (w : G.Walk v u) (s : ℕ) (hs : s ≤ w.length) :
    ∃ x : V, G.edist v x ≤ s ∧ G.edist x u ≤ (w.length - s : ℕ) := by
  induction w generalizing s with
  | @nil a =>
    have hs0 : s = 0 := by simpa using hs
    subst hs0
    exact ⟨a, by simp, by simp⟩
  | @cons a b c hab w ih =>
    cases s with
    | zero =>
      refine ⟨a, by simp, ?_⟩
      simpa using SimpleGraph.edist_le (SimpleGraph.Walk.cons hab w)
    | succ s =>
      have hs' : s ≤ w.length := by simpa using hs
      rcases ih s hs' with ⟨x, hbx, hxc⟩
      refine ⟨x, ?_, ?_⟩
      · have hab_edist : G.edist a b = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr hab
        calc
          G.edist a x ≤ G.edist a b + G.edist b x := SimpleGraph.edist_triangle
          _ ≤ 1 + (s : ℕ∞) := add_le_add (le_of_eq hab_edist) hbx
          _ = ((s + 1 : ℕ) : ℕ∞) := by push_cast; ring
      · simpa [Nat.succ_sub_succ] using hxc

/-- Doubling inclusion for closed distance balls:
$B_G(v, 2s) \subseteq \bigcup_{x \in B_G(v, s)} B_G(x, s)$. -/
theorem closedBall_two_mul_subset [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v : V)
    (s : ℕ) :
    closedBall G v (2 * s) ⊆ (closedBall G v s).biUnion (fun x ↦ closedBall G x s) := by
  intro u hu
  rw [mem_closedBall_iff] at hu
  rw [Finset.mem_biUnion]
  by_cases hus : G.edist v u ≤ s
  · exact ⟨u, mem_closedBall_iff.mpr hus, mem_closedBall_self G u s⟩
  · have hne_top : G.edist v u ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top (2 * s)) hu
    obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne_top
    have hw_le : w.length ≤ 2 * s := by
      have hcast : (w.length : ℕ∞) ≤ ((2 * s : ℕ) : ℕ∞) := hw ▸ hu
      exact Nat.cast_le.mp hcast
    have hs_le : s ≤ w.length := by
      by_contra hlt
      push Not at hlt
      apply hus
      calc
        G.edist v u = (w.length : ℕ∞) := hw.symm
        _ ≤ (s : ℕ∞) := Nat.cast_le.mpr (le_of_lt hlt)
    obtain ⟨x, hvx, hxu⟩ := exists_midpoint_of_walk w s hs_le
    refine ⟨x, mem_closedBall_iff.mpr hvx, mem_closedBall_iff.mpr ?_⟩
    exact hxu.trans (Nat.cast_le.mpr (by omega))

/-- Every closed ball of radius $2s$ has cardinality at most $\omega(G^r)^2$ whenever
$2s \le r$. -/
theorem card_closedBall_two_mul_le [Fintype V] {G : SimpleGraph V} {r s : ℕ}
    (hrs : 2 * s ≤ r) (v : V) :
    (closedBall G v (2 * s)).card ≤ (G.graphPower r).cliqueNum ^ 2 := by
  classical
  calc
    (closedBall G v (2 * s)).card
        ≤ ((closedBall G v s).biUnion (fun x ↦ closedBall G x s)).card :=
          Finset.card_le_card (closedBall_two_mul_subset G v s)
    _ ≤ ∑ x ∈ closedBall G v s, (closedBall G x s).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ closedBall G v s, (G.graphPower r).cliqueNum :=
          Finset.sum_le_sum fun x _ ↦ card_closedBall_le_cliqueNum hrs x
    _ = (closedBall G v s).card * (G.graphPower r).cliqueNum := by simp
    _ ≤ (G.graphPower r).cliqueNum * (G.graphPower r).cliqueNum :=
          Nat.mul_le_mul_right _ (card_closedBall_le_cliqueNum hrs v)
    _ = (G.graphPower r).cliqueNum ^ 2 := (sq _).symm

/-- The closed neighborhood of a vertex $v$ in the distance power $G^r$ coincides with the closed
ball $B_G(v, r)$. -/
theorem closedNeighborhood_graphPower_eq_closedBall [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : ℕ) [DecidableRel (G.graphPower r).Adj] (v : V) :
    ({v} ∪ (G.graphPower r).neighborFinset v) = closedBall G v r := by
  ext x
  simp only [Finset.mem_union, Finset.mem_singleton, SimpleGraph.mem_neighborFinset,
    SimpleGraph.graphPower_adj, mem_closedBall_iff]
  constructor
  · rintro (rfl | ⟨-, h⟩)
    · simp
    · exact h
  · intro h
    by_cases hxv : x = v
    · exact Or.inl hxv
    · exact Or.inr ⟨Ne.symm hxv, h⟩

/-! ### 2. Greedy Vertex Coloring Bound -/

private lemma exists_coloring_on_finset [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hdeg : ∀ v, G.degree v ≤ k) (s : Finset V) :
    ∃ f : V → Fin (k + 1), ∀ u ∈ s, ∀ v ∈ s, G.Adj u v → f u ≠ f v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ ↦ ⟨0, Nat.succ_pos k⟩, by simp⟩
  | @insert v s hv ih =>
    rcases ih with ⟨f, hf⟩
    let used : Finset (Fin (k + 1)) := (G.neighborFinset v).image f
    have hcard : used.card < (Finset.univ : Finset (Fin (k + 1))).card := by
      calc
        used.card ≤ (G.neighborFinset v).card := Finset.card_image_le
        _ = G.degree v := G.card_neighborFinset_eq_degree (v := v)
        _ ≤ k := hdeg v
        _ < k + 1 := Nat.lt_succ_self k
        _ = (Finset.univ : Finset (Fin (k + 1))).card := by simp
    obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    refine ⟨Function.update f v c, fun x hx y hy hxy ↦ ?_⟩
    simp only [Finset.mem_insert] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · rw [hx, hy] at hxy
      exact (G.ne_of_adj hxy rfl).elim
    · rw [hx] at hxy ⊢
      have hyv : y ≠ v := fun h ↦ hv (h ▸ hy)
      rw [Function.update_self, Function.update_of_ne hyv]
      intro heq
      apply hc
      exact Finset.mem_image.mpr ⟨y, (G.mem_neighborFinset v y).mpr hxy, heq.symm⟩
    · rw [hy] at hxy ⊢
      have hxv : x ≠ v := fun h ↦ hv (h ▸ hx)
      rw [Function.update_of_ne hxv, Function.update_self]
      intro heq
      apply hc
      exact Finset.mem_image.mpr ⟨x, (G.mem_neighborFinset v x).mpr hxy.symm, heq⟩
    · have hxv : x ≠ v := fun h ↦ hv (h ▸ hx)
      have hyv : y ≠ v := fun h ↦ hv (h ▸ hy)
      rw [Function.update_of_ne hxv, Function.update_of_ne hyv]
      exact hf x hx y hy hxy

/-- Greedy coloring bound: every finite simple graph with all vertex degrees at most $k$ is
$(k + 1)$-colorable. -/
theorem colorable_of_forall_degree_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hdeg : ∀ v, G.degree v ≤ k) :
    G.Colorable (k + 1) := by
  obtain ⟨f, hf⟩ := exists_coloring_on_finset hdeg Finset.univ
  exact ⟨SimpleGraph.Coloring.mk f fun {u v} huv ↦
    hf u (Finset.mem_univ u) v (Finset.mem_univ v) huv⟩

/-- Greedy chromatic number bound: every finite simple graph with all vertex degrees at most $k$
has chromatic number at most $k + 1$. -/
theorem chromaticNumber_le_of_forall_degree_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hdeg : ∀ v, G.degree v ≤ k) :
    G.chromaticNumber ≤ (k + 1 : ℕ) :=
  (colorable_of_forall_degree_le hdeg).chromaticNumber_le

/-- Greedy coloring bound in terms of maximum degree: every finite simple graph $G$ is
$(\Delta(G) + 1)$-colorable. -/
theorem colorable_maxDegree_add_one [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.Colorable (G.maxDegree + 1) :=
  colorable_of_forall_degree_le fun v ↦ G.degree_le_maxDegree v

/-- Greedy chromatic number bound in terms of maximum degree: every finite simple graph $G$
satisfies $\chi(G) \le \Delta(G) + 1$. -/
theorem chromaticNumber_le_maxDegree_add_one [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.chromaticNumber ≤ (G.maxDegree + 1 : ℕ) :=
  (colorable_maxDegree_add_one G).chromaticNumber_le

/-- Every finite simple graph whose closed neighborhoods all have cardinality at most $m$ is
$m$-colorable (including the empty-graph case $m = 0$). -/
theorem colorable_of_card_closedBall_le [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ}
    (h : ∀ v, ({v} ∪ G.neighborFinset v).card ≤ m) :
    G.Colorable m := by
  by_cases hV : IsEmpty V
  · exact ⟨SimpleGraph.Coloring.mk isEmptyElim fun {v} ↦ isEmptyElim v⟩
  · rw [not_isEmpty_iff] at hV
    obtain ⟨v₀⟩ := hV
    have hm_pos : 1 ≤ m := by
      have hmem : v₀ ∈ ({v₀} ∪ G.neighborFinset v₀) := Finset.mem_union_left _ (by simp)
      exact (Finset.one_le_card.mpr ⟨v₀, hmem⟩).trans (h v₀)
    have hdeg : ∀ v, G.degree v ≤ m - 1 := by
      intro v
      have hv_not : v ∉ G.neighborFinset v := by
        simp [SimpleGraph.mem_neighborFinset]
      have hcard : ({v} ∪ G.neighborFinset v).card = G.degree v + 1 := by
        rw [Finset.singleton_union, Finset.card_insert_of_notMem hv_not,
          G.card_neighborFinset_eq_degree (v := v)]
      have hle : G.degree v + 1 ≤ m := hcard ▸ h v
      omega
    have hcol : G.Colorable (m - 1 + 1) := colorable_of_forall_degree_le hdeg
    simpa [Nat.sub_add_cancel hm_pos] using hcol

/-! ### 3. Even-Power Quadratic Upper Bound -/

/-- Even-power colorability bound: for any finite simple graph $G$ and $s \in \mathbb{N}$, the even
distance power $G^{2s}$ is $\omega(G^{2s})^2$-colorable. -/
theorem colorable_graphPower_even [Finite V] (G : SimpleGraph V) (s : ℕ) :
    (G.graphPower (2 * s)).Colorable ((G.graphPower (2 * s)).cliqueNum ^ 2) := by
  have := Fintype.ofFinite V
  classical
  refine colorable_of_card_closedBall_le fun v ↦ ?_
  rw [closedNeighborhood_graphPower_eq_closedBall G (2 * s) v]
  exact card_closedBall_two_mul_le le_rfl v

/-- Even-power chromatic number bound: for any finite simple graph $G$ and $s \in \mathbb{N}$,
$\chi(G^{2s}) \le \omega(G^{2s})^2$. -/
theorem chromaticNumber_graphPower_even_le [Finite V] (G : SimpleGraph V) (s : ℕ) :
    (G.graphPower (2 * s)).chromaticNumber ≤
      (((G.graphPower (2 * s)).cliqueNum ^ 2 : ℕ) : ℕ∞) :=
  (colorable_graphPower_even G s).chromaticNumber_le

/-! ### 4. Bipartite Walk Parity -/

private lemma isBipartiteWith_walk_parity {G : SimpleGraph V} {A B : Set V}
    (hG : G.IsBipartiteWith A B) {u v : V} (w : G.Walk u v) :
    (u ∈ A → (v ∈ A → Even w.length) ∧ (v ∈ B → Odd w.length)) ∧
    (u ∈ B → (v ∈ B → Even w.length) ∧ (v ∈ A → Odd w.length)) := by
  induction w with
  | nil =>
    refine ⟨fun hu ↦ ⟨fun _ ↦ ⟨0, rfl⟩, fun huB ↦ False.elim ?_⟩,
      fun hu ↦ ⟨fun _ ↦ ⟨0, rfl⟩, fun huA ↦ False.elim ?_⟩⟩
    · exact Set.disjoint_left.mp hG.disjoint hu huB
    · exact Set.disjoint_right.mp hG.disjoint hu huA
  | @cons a b c hab w ih =>
    refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
    · have hb : b ∈ B := hG.mem_of_mem_adj ha hab
      obtain ⟨hB, hA⟩ := ih.2 hb
      exact ⟨fun hc ↦ (hA hc).add_one, fun hc ↦ (hB hc).add_one⟩
    · have hb : b ∈ A := hG.mem_of_mem_adj' ha hab.symm
      obtain ⟨hA, hB⟩ := ih.1 hb
      exact ⟨fun hc ↦ (hB hc).add_one, fun hc ↦ (hA hc).add_one⟩

/-- In a graph with bipartition $(A, B)$, every walk whose endpoints both lie in $A$ has even
length. -/
theorem isBipartiteWith_walk_even_of_mem_left {G : SimpleGraph V} {A B : Set V}
    (hG : G.IsBipartiteWith A B) {u v : V} (hu : u ∈ A) (hv : v ∈ A) (w : G.Walk u v) :
    Even w.length :=
  ((isBipartiteWith_walk_parity hG w).1 hu).1 hv

/-- In a graph with bipartition $(A, B)$, any two vertices in $A$ at distance at most $2s + 1$
actually lie at distance at most $2s$. -/
theorem isBipartiteWith_edist_le_two_mul_of_le_two_mul_add_one {G : SimpleGraph V} {A B : Set V}
    (hG : G.IsBipartiteWith A B) {u v : V} (hu : u ∈ A) (hv : v ∈ A) {s : ℕ}
    (h : G.edist u v ≤ (2 * s + 1 : ℕ)) :
    G.edist u v ≤ (2 * s : ℕ) := by
  have hne_top : G.edist u v ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top (2 * s + 1)) h
  obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne_top
  have hw_le : w.length ≤ 2 * s + 1 := by
    have hcast : (w.length : ℕ∞) ≤ ((2 * s + 1 : ℕ) : ℕ∞) := hw ▸ h
    exact Nat.cast_le.mp hcast
  obtain ⟨k, hk⟩ := isBipartiteWith_walk_even_of_mem_left hG hu hv w
  have hw_even_le : w.length ≤ 2 * s := by omega
  calc
    G.edist u v = (w.length : ℕ∞) := hw.symm
    _ ≤ ((2 * s : ℕ) : ℕ∞) := Nat.cast_le.mpr hw_even_le

/-! ### 5. Odd-Power Quadratic Upper Bound for Bipartite Graphs -/

private lemma colorable_induce_left_graphPower_odd [Finite V] {G : SimpleGraph V}
    {A B : Set V} (hAB : G.IsBipartiteWith A B) (s : ℕ) :
    ((G.graphPower (2 * s + 1)).induce A).Colorable
      ((G.graphPower (2 * s + 1)).cliqueNum ^ 2) := by
  have := Fintype.ofFinite V
  classical
  refine colorable_of_card_closedBall_le fun v ↦ ?_
  have hsub :
      ({v} ∪ ((G.graphPower (2 * s + 1)).induce A).neighborFinset v).image Subtype.val ⊆
        closedBall G v.1 (2 * s) := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
    rw [mem_closedBall_iff]
    simp only [Finset.mem_union, Finset.mem_singleton, SimpleGraph.mem_neighborFinset,
      SimpleGraph.induce_adj, SimpleGraph.graphPower_adj] at hw
    rcases hw with rfl | ⟨-, hdist⟩
    · simp
    · exact isBipartiteWith_edist_le_two_mul_of_le_two_mul_add_one hAB v.2 w.2 hdist
  calc
    ({v} ∪ ((G.graphPower (2 * s + 1)).induce A).neighborFinset v).card
        = (({v} ∪ ((G.graphPower (2 * s + 1)).induce A).neighborFinset v).image
            Subtype.val).card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ (closedBall G v.1 (2 * s)).card := Finset.card_le_card hsub
    _ ≤ (G.graphPower (2 * s + 1)).cliqueNum ^ 2 :=
          card_closedBall_two_mul_le (Nat.le_succ (2 * s)) v.1

/-- Odd-power colorability bound for bipartite graphs: for any finite bipartite graph $G$ and
$s \in \mathbb{N}$, the odd distance power $G^{2s+1}$ is $(2\,\omega(G^{2s+1})^2)$-colorable. -/
theorem colorable_graphPower_odd [Finite V] {G : SimpleGraph V} (hG : G.IsBipartite) (s : ℕ) :
    (G.graphPower (2 * s + 1)).Colorable (2 * (G.graphPower (2 * s + 1)).cliqueNum ^ 2) := by
  classical
  obtain ⟨c⟩ := hG
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun ⟨n, hn⟩ ↦ by
    match n with
    | 0 => exact Or.inl rfl
    | 1 => exact Or.inr rfl
  let A : Set V := {v | c v = 0}
  let B : Set V := {v | c v = 1}
  have hAB : G.IsBipartiteWith A B := by
    refine ⟨Set.disjoint_left.mpr fun v hvA hvB ↦ ?_, fun {u v} huv ↦ ?_⟩
    · have h01 : (0 : Fin 2) = 1 := hvA.symm.trans hvB
      exact Fin.zero_ne_one h01
    · have hne : c u ≠ c v := c.valid huv
      rcases hfin2 (c u) with hu0 | hu1 <;> rcases hfin2 (c v) with hv0 | hv1
      · exact False.elim (hne (hu0.trans hv0.symm))
      · exact Or.inl ⟨hu0, hv1⟩
      · exact Or.inr ⟨hu1, hv0⟩
      · exact False.elim (hne (hu1.trans hv1.symm))
  have hcover : ∀ v : V, v ∈ A ∨ v ∈ B := fun v ↦ hfin2 (c v)
  let d : ℕ := (G.graphPower (2 * s + 1)).cliqueNum
  obtain ⟨fA⟩ := colorable_induce_left_graphPower_odd hAB s
  obtain ⟨fB⟩ := colorable_induce_left_graphPower_odd hAB.symm s
  let f : V → Fin (d ^ 2) ⊕ Fin (d ^ 2) := fun v ↦
    if hv : v ∈ A then Sum.inl (fA ⟨v, hv⟩)
    else Sum.inr (fB ⟨v, (hcover v).resolve_left hv⟩)
  have hf : ∀ {u v : V}, (G.graphPower (2 * s + 1)).Adj u v → f u ≠ f v := by
    intro u v huv
    dsimp only [f]
    split_ifs with hu hv hv
    · intro heq
      exact fA.valid (v := ⟨u, hu⟩) (w := ⟨v, hv⟩) huv (Sum.inl.inj heq)
    · exact Sum.inl_ne_inr
    · exact Sum.inr_ne_inl
    · intro heq
      exact fB.valid (v := ⟨u, (hcover u).resolve_left hu⟩)
        (w := ⟨v, (hcover v).resolve_left hv⟩) huv (Sum.inr.inj heq)
  have hcard : Fintype.card (Fin (d ^ 2) ⊕ Fin (d ^ 2)) = 2 * d ^ 2 := by
    simp [two_mul]
  let e := Fintype.equivFinOfCardEq hcard
  exact ⟨SimpleGraph.Coloring.mk (fun v ↦ e (f v)) fun huv ↦ e.injective.ne (hf huv)⟩

/-- Odd-power chromatic number bound for bipartite graphs: for any finite bipartite graph $G$ and
$s \in \mathbb{N}$, $\chi(G^{2s+1}) \le 2\,\omega(G^{2s+1})^2$. -/
theorem chromaticNumber_graphPower_odd_le [Finite V] {G : SimpleGraph V} (hG : G.IsBipartite)
    (s : ℕ) :
    (G.graphPower (2 * s + 1)).chromaticNumber ≤
      ((2 * (G.graphPower (2 * s + 1)).cliqueNum ^ 2 : ℕ) : ℕ∞) :=
  (colorable_graphPower_odd hG s).chromaticNumber_le

/-! ### 6. Combined Corollaries -/

/-- Unified quadratic upper bound: for any finite bipartite graph $G$ and every $r \in \mathbb{N}$,
$\chi(G^r) \le 2\,\omega(G^r)^2$. -/
theorem chromaticNumber_graphPower_le_two_mul_cliqueNum_sq [Finite V] {G : SimpleGraph V}
    (hG : G.IsBipartite) (r : ℕ) :
    (G.graphPower r).chromaticNumber ≤
      ((2 * (G.graphPower r).cliqueNum ^ 2 : ℕ) : ℕ∞) := by
  rcases Nat.even_or_odd r with ⟨s, rfl⟩ | ⟨s, rfl⟩
  · rw [← two_mul]
    refine (chromaticNumber_graphPower_even_le G s).trans ?_
    exact Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (by decide))
  · exact chromaticNumber_graphPower_odd_le hG s

/-- First-power chromatic number bound: for any bipartite graph $G$, $\chi(G^1) \le 2$. -/
theorem chromaticNumber_graphPower_one_le_two {G : SimpleGraph V} (hG : G.IsBipartite) :
    (G.graphPower 1).chromaticNumber ≤ 2 := by
  rw [SimpleGraph.graphPower_one]
  exact SimpleGraph.chromaticNumber_le_two_iff_isBipartite.mpr hG

end Papers.arxiv_2608_27396
