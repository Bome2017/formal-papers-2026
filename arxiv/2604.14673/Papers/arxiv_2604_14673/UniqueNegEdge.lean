module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiting Cai, Hongying Lin, Bo Zhou,
   "Unbalanced signed bipartite graphs containing no negative $C_4$ with maximum spectral
   radius", arXiv:2604.14673, https://arxiv.org/abs/2604.14673. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_14673.SignedCycleClaims

/-!
# Four-Cycle Exclusion and Cycle-Unique Negative Edge

Formalization of Claims 3.6–3.7 of `arXiv:2604.14673`, under standard Lean axioms:
for a spectral-radius maximizer $\Gamma^* \in \mathbf{\Gamma}_{r,s}$ ($3 \le r \le s$,
$4 \le s$) with nonnegative unit eigenvector $\mathbf{x}$ and shortest chordless negative
cycle $C$, no negative edge outside $C$ lies on any $C_4$, and $C$ contains a unique negative edge.

## Main declarations

* `not_mem_four_cycle_of_isNegEdge_outside_cycle`: Claim 3.6, no negative edge
  outside $C$ lies on any 4-cycle.
* `unique_negEdge_on_cycle`: Claim 3.7, $C$ contains a unique negative edge.

## Source correspondence

Corresponds to `signedbi-8.tex` Section 3 (lines 694–763):
* Claim 3.6 (`\label{nout}`, lines 694–708): `not_mem_four_cycle_of_isNegEdge_outside_cycle`.
* Claim 3.7 (`\label{one}`, lines 717–763): `unique_negEdge_on_cycle`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2604_14673

section Claims6to8Helpers

variable {V : Type*}

private lemma walk_sign_mapLe {Γ Γ' : SignedSimpleGraph V} (hG : Γ.graph ≤ Γ'.graph)
    (hS : ∀ ⦃a b : V⦄ (h : Γ.graph.Adj a b), Γ.edgeSign h = Γ'.edgeSign (hG h)) :
    ∀ {u v : V} (w : Γ.graph.Walk u v), (w.mapLe hG).sign Γ'.sign = w.sign Γ.sign
  | _, _, .nil => rfl
  | _, _, .cons hadj q => by
    rw [SimpleGraph.Walk.mapLe, SimpleGraph.Walk.map_cons, SimpleGraph.Walk.sign_cons,
      SimpleGraph.Walk.sign_cons, walk_sign_mapLe hG hS q]
    change Γ'.edgeSign (hG hadj) * _ = Γ.edgeSign hadj * q.sign Γ.sign
    rw [← hS hadj]

private lemma walk_sign_toDeleteEdges (Γ : SignedSimpleGraph V) (E' : Set (Sym2 V))
    {u v : V} (w : Γ.graph.Walk u v) (hw : ∀ e, e ∈ w.edges → e ∉ E') :
    (w.toDeleteEdges E' hw).sign (Γ.deleteEdges E').sign = w.sign Γ.sign := by
  have h1 := walk_sign_mapLe (Γ := Γ.deleteEdges E') (Γ' := Γ) (Γ.graph.deleteEdges_le E')
    (fun _ _ _ ↦ rfl) (w.toDeleteEdges E' hw)
  change ((w.toDeleteEdges E' hw).mapLe _).sign Γ.sign = _ at h1
  rw [SimpleGraph.Walk.mapLe_toDeleteEdges_eq] at h1
  exact h1.symm

private lemma walk_sign_toDeleteEdge (Γ : SignedSimpleGraph V) (a b : V)
    {u v : V} (w : Γ.graph.Walk u v) (hw : s(a, b) ∉ w.edges) :
    (w.toDeleteEdge s(a, b) hw).sign (Γ.deleteEdge a b).sign = w.sign Γ.sign :=
  walk_sign_toDeleteEdges Γ {s(a, b)} w _

private lemma walk_sign_flipEdges (Γ : SignedSimpleGraph V) (E' : Set (Sym2 V))
    [DecidablePred (· ∈ E')] :
    ∀ {u v : V} (w : Γ.graph.Walk u v),
      w.sign (Γ.flipEdges E').sign =
        w.sign Γ.sign * (-1 : ℤˣ) ^ (w.edges.countP fun e ↦ decide (e ∈ E'))
  | _, _, .nil => rfl
  | x, _, .cons (v := z) hadj q => by
    have ih := walk_sign_flipEdges Γ E' q
    change (Γ.flipEdges E').edgeSign hadj * q.sign (Γ.flipEdges E').sign =
      (Γ.edgeSign hadj * q.sign Γ.sign) *
        (-1 : ℤˣ) ^ ((SimpleGraph.Walk.cons hadj q).edges.countP _)
    rw [ih, SimpleGraph.Walk.edges_cons, List.countP_cons, SignedSimpleGraph.edgeSign_flipEdges]
    by_cases hmem : s(x, z) ∈ E'
    · split_ifs
      · rw [pow_succ, neg_eq_neg_one_mul]; ac_rfl
      · simp_all
    · split_ifs
      · simp_all
      · rw [add_zero]; ac_rfl

private lemma walk_sign_addPosEdge (Γ : SignedSimpleGraph V) (a b : V)
    {u v : V} (w : Γ.graph.Walk u v) :
    (w.mapLe (le_sup_left : Γ.graph ≤ (Γ.addPosEdge a b).graph)).sign
      (Γ.addPosEdge a b).sign = w.sign Γ.sign := by
  refine walk_sign_mapLe (Γ := Γ) (Γ' := Γ.addPosEdge a b) le_sup_left (fun x y h ↦ ?_) w
  exact (SignedSimpleGraph.edgeSign_addPosEdges_of_adj Γ {s(a, b)} h
    ((le_sup_left : Γ.graph ≤ (Γ.addPosEdge a b).graph) h)).symm

private lemma isUnbalanced_of_closedWalk_neg {Γ : SignedSimpleGraph V} {u : V}
    (w : Γ.graph.Walk u u) (hw : w.sign Γ.sign = -1) : Γ.IsUnbalanced := by
  rw [SignedSimpleGraph.isUnbalanced_iff_not_isBalanced]
  intro hbal
  have h1 := hbal.closedWalk_sign_eq_one w
  rw [h1] at hw
  exact absurd hw (by decide)

private lemma isBipartiteWith_deleteEdges {G : SimpleGraph V} {X Y : Set V}
    (hbip : G.IsBipartiteWith X Y) (E' : Set (Sym2 V)) :
    (G.deleteEdges E').IsBipartiteWith X Y :=
  ⟨hbip.disjoint, fun _ _ hadj ↦ hbip.mem_of_adj (G.deleteEdges_le E' hadj)⟩

private lemma hasBipartiteSizes_deleteEdges {Γ : SignedSimpleGraph V} {r s : ℕ}
    (h : Γ.HasBipartiteSizes r s) (E' : Set (Sym2 V)) :
    (Γ.deleteEdges E').HasBipartiteSizes r s := by
  obtain ⟨X, Y, hdisj, huniv, hX, hY, hbip⟩ := h
  exact ⟨X, Y, hdisj, huniv, hX, hY, isBipartiteWith_deleteEdges hbip E'⟩

private lemma isNegC4Free_deleteEdges {Γ : SignedSimpleGraph V} (h : Γ.IsNegC4Free)
    (E' : Set (Sym2 V)) : (Γ.deleteEdges E').IsNegC4Free := by
  have len_mapLe : ∀ {G G' : SimpleGraph V} (hle : G ≤ G') {a b : V} (w : G.Walk a b),
      (w.mapLe hle).length = w.length := by
    intro G G' hle a b w
    induction w with
    | nil => rfl
    | cons _ _ ih => simp [SimpleGraph.Walk.mapLe, ih]
  intro ⟨u, c, ⟨hc_cyc, hc_sign⟩, hlen⟩
  let c' := c.mapLe (Γ.graph.deleteEdges_le E')
  have hsign' : c'.sign Γ.sign = -1 := by
    simpa [c'] using (walk_sign_mapLe (Γ := Γ.deleteEdges E') (Γ' := Γ)
      (Γ.graph.deleteEdges_le E') (fun _ _ _ ↦ rfl) c).trans hc_sign
  exact h ⟨u, c', ⟨hc_cyc.mapLe _, hsign'⟩, (len_mapLe _ c).trans hlen⟩

private lemma isNegC4Free_deleteEdge {Γ : SignedSimpleGraph V} (h : Γ.IsNegC4Free)
    (a b : V) : (Γ.deleteEdge a b).IsNegC4Free :=
  isNegC4Free_deleteEdges h {s(a, b)}

private lemma isBipartiteWith_addPosEdge {G : SimpleGraph V} {X Y : Set V}
    (hbip : G.IsBipartiteWith X Y) {a b : V} (ha : a ∈ X) (hb : b ∈ Y) :
    (G ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).IsBipartiteWith X Y := by
  refine ⟨hbip.disjoint, fun u v hadj ↦ ?_⟩
  rcases hadj with hadj | hadj
  · exact hbip.mem_of_adj hadj
  · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hadj
    rcases hadj.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨hb, ha⟩

private lemma hasBipartiteSizes_addPosEdge {Γ : SignedSimpleGraph V} {r s : ℕ}
    {X Y : Finset V} (hdisj : Disjoint X Y)
    (huniv : (X : Set V) ∪ (Y : Set V) = Set.univ)
    (hX : X.card = r) (hY : Y.card = s)
    (hbip : Γ.graph.IsBipartiteWith (X : Set V) (Y : Set V))
    {a b : V} (ha : a ∈ X) (hb : b ∈ Y) :
    (Γ.addPosEdge a b).HasBipartiteSizes r s :=
  ⟨X, Y, hdisj, huniv, hX, hY, isBipartiteWith_addPosEdge hbip ha hb⟩

private lemma hasBipartiteSizes_deleteEdge_addPosEdge {Γ : SignedSimpleGraph V} {r s : ℕ}
    {X Y : Finset V} (hdisj : Disjoint X Y)
    (huniv : (X : Set V) ∪ (Y : Set V) = Set.univ)
    (hX : X.card = r) (hY : Y.card = s)
    (hbip : Γ.graph.IsBipartiteWith (X : Set V) (Y : Set V))
    (d₁ d₂ : V) {a b : V} (ha : a ∈ X) (hb : b ∈ Y) :
    ((Γ.deleteEdge d₁ d₂).addPosEdge a b).HasBipartiteSizes r s :=
  hasBipartiteSizes_addPosEdge hdisj huniv hX hY
    (isBipartiteWith_deleteEdges hbip {s(d₁, d₂)}) ha hb

private lemma four_cycle_prod_eq_one_of_isNegC4Free {Γ : SignedSimpleGraph V}
    (hc4 : Γ.IsNegC4Free) {a b c d : V}
    (hab : Γ.graph.Adj a b) (hbc : Γ.graph.Adj b c) (hcd : Γ.graph.Adj c d)
    (hda : Γ.graph.Adj d a) (hac : a ≠ c) (hbd : b ≠ d) :
    Γ.edgeSign hab * Γ.edgeSign hbc * Γ.edgeSign hcd * Γ.edgeSign hda = 1 := by
  have hne : Γ.edgeSign hab * Γ.edgeSign hbc * Γ.edgeSign hcd * Γ.edgeSign hda ≠ -1 := by
    intro hneg
    exact hc4 ((SignedSimpleGraph.hasNegCycleOfLength_four_iff Γ).mpr
      ⟨a, b, c, d, hab, hbc, hcd, hda, hac, hbd, hneg⟩)
  rcases Int.units_eq_one_or
      (Γ.edgeSign hab * Γ.edgeSign hbc * Γ.edgeSign hcd * Γ.edgeSign hda) with h1 | h1
  · exact h1
  · exact absurd h1 hne

private lemma rotate_cycle_to_edge_head {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) {a b : V} (hadj : G.Adj a b)
    (he : s(a, b) ∈ c.edges) :
    ∃ (p : G.Walk b a),
      (SimpleGraph.Walk.cons hadj p).IsCycle ∧
      (SimpleGraph.Walk.cons hadj p).length = c.length ∧
      (SimpleGraph.Walk.cons hadj p).edges.Perm c.edges := by
  classical
  have ha : a ∈ c.support := c.fst_mem_support_of_mem_edges he
  let c₁ := c.rotate a ha
  have hc₁ : c₁.IsCycle := hc.rotate ha
  have hc₁_len : c₁.length = c.length := c.length_rotate a ha
  have hc₁_perm : c₁.edges.Perm c.edges := (c.rotate_edges a ha).perm
  have he₁ : s(a, b) ∈ c₁.edges := hc₁_perm.mem_iff.mpr he
  rcases SimpleGraph.Walk.IsPath.eq_snd_or_eq_penultimate_of_start_mem_edges
      hc₁.isPath_dropLast he₁ with h1 | h2
  · cases hc₁_eq : c₁ with
    | nil => exact (hc₁.ne_nil hc₁_eq).elim
    | @cons _ v _ h' q =>
      rw [hc₁_eq, SimpleGraph.Walk.snd_cons] at h1
      have hv : v = b := h1.symm
      subst hv
      exact ⟨q, hc₁_eq ▸ hc₁, hc₁_eq ▸ hc₁_len, hc₁_eq ▸ hc₁_perm⟩
  · cases hrev : c₁.reverse with
    | nil =>
      exfalso
      have hlen0 := congrArg SimpleGraph.Walk.length hrev
      simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_nil] at hlen0
      have := hc₁.three_le_length
      omega
    | @cons _ v _ _ q =>
      have hsnd : c₁.reverse.snd = c₁.penultimate := SimpleGraph.Walk.snd_reverse c₁
      rw [hrev, SimpleGraph.Walk.snd_cons] at hsnd
      have hv : v = b := hsnd.trans h2.symm
      subst hv
      refine ⟨q, hrev ▸ hc₁.reverse, ?_, ?_⟩
      · rw [← hrev, SimpleGraph.Walk.length_reverse, hc₁_len]
      · rw [← hrev, SimpleGraph.Walk.edges_reverse]
        exact (List.reverse_perm _).trans hc₁_perm

private lemma walk_sign_of_edges_perm {Γ : SignedSimpleGraph V}
    {u₁ v₁ : V} {c₁ : Γ.graph.Walk u₁ u₁} {c₂ : Γ.graph.Walk v₁ v₁}
    (hperm : c₁.edges.Perm c₂.edges) : c₁.sign Γ.sign = c₂.sign Γ.sign := by
  classical
  let g : V → V → ℤˣ := fun x y ↦ if h : Γ.graph.Adj x y then Γ.edgeSign h else 1
  have hg : ∀ x y : V, g x y = g y x := fun x y ↦ by
    by_cases h : Γ.graph.Adj x y
    · have h' : Γ.graph.Adj y x := h.symm
      dsimp only [g]
      split_ifs
      exact (Γ.edgeSign_symm h).symm
    · have h' : ¬ Γ.graph.Adj y x := fun h0 ↦ h h0.symm
      dsimp only [g]
      split_ifs
      rfl
  let f : Sym2 V → ℤˣ := Sym2.lift ⟨g, hg⟩
  have hwalk : ∀ {a b : V} (w : Γ.graph.Walk a b), w.sign Γ.sign = (w.edges.map f).prod := by
    intro a b w
    induction w with
    | nil => simp
    | @cons x y z hxy q ih =>
      rw [SimpleGraph.Walk.sign_cons, SimpleGraph.Walk.edges_cons, List.map_cons, List.prod_cons,
        ih, ← SignedSimpleGraph.edgeSign_def]
      congr 1
      simp only [f, Sym2.lift_mk, g]
      split_ifs
      rfl
  rw [hwalk c₁, hwalk c₂]
  exact (hperm.map _).prod_eq

private lemma isNegEdge_of_walk_sign_neg {Γ : SignedSimpleGraph V} :
    ∀ {u v : V} (w : Γ.graph.Walk u v), w.sign Γ.sign = -1 →
      ∃ a b : V, s(a, b) ∈ w.edges ∧ Γ.IsNegEdge a b
  | _, _, .nil, hw => by simp at hw
  | x, _, .cons (v := z) hadj q, hw => by
    rw [SimpleGraph.Walk.sign_cons, ← SignedSimpleGraph.edgeSign_def] at hw
    rcases Γ.edgeSign_eq_one_or_neg_one hadj with h1 | h1
    · rw [h1, one_mul] at hw
      obtain ⟨a, b, hm, hn⟩ := isNegEdge_of_walk_sign_neg q hw
      exact ⟨a, b, by simp [hm], hn⟩
    · exact ⟨x, z, by simp, ⟨hadj, h1⟩⟩

private lemma exists_negEdge_mem_edges_of_isNegCycle {Γ : SignedSimpleGraph V} {u : V}
    {c : Γ.graph.Walk u u} (hc : Γ.IsNegCycle c) :
    ∃ a b : V, s(a, b) ∈ c.edges ∧ Γ.IsNegEdge a b :=
  isNegEdge_of_walk_sign_neg c hc.2

private lemma countP_eq_two_of_nodup_mem {α : Type*} [DecidableEq α] {l : List α}
    (hnd : l.Nodup) {x y : α} (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) :
    l.countP (fun e ↦ decide (e ∈ ({x, y} : Set α))) = 2 := by
  classical
  have h1 : ∀ z, z ∈ l.filter (fun e ↦ decide (e ∈ ({x, y} : Set α))) ↔ z ∈ [x, y] := by
    intro z
    simp only [List.mem_filter, decide_eq_true_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
  have hperm := (List.perm_ext_iff_of_nodup (hnd.filter _) (by simp [hne])).mpr h1
  rw [List.countP_eq_length_filter]
  simpa using hperm.length_eq

private lemma isUnbalanced_deleteEdge_of_neg_cycle_and_path {Γ : SignedSimpleGraph V}
    {u : V} {C : Γ.graph.Walk u u} (hC : Γ.IsNegCycle C)
    {a b : V} (hab_C : s(a, b) ∈ C.edges) (hneg : Γ.IsNegEdge a b)
    {p : Γ.graph.Walk a b} (hp_sign : p.sign Γ.sign = -1) (hp_no : s(a, b) ∉ p.edges) :
    (Γ.deleteEdge a b).IsUnbalanced := by
  classical
  obtain ⟨q, hq_cyc, _, hq_perm⟩ := rotate_cycle_to_edge_head hC.1 hneg.adj hab_C
  have hq_neg : (SimpleGraph.Walk.cons hneg.adj q).sign Γ.sign = -1 := by
    rw [walk_sign_of_edges_perm hq_perm]; exact hC.2
  rw [SimpleGraph.Walk.sign_cons, ← SignedSimpleGraph.edgeSign_def, hneg.edgeSign_eq] at hq_neg
  have hq_sign : q.sign Γ.sign = 1 := by
    rcases Int.units_eq_one_or (q.sign Γ.sign) with h1 | h1
    · exact h1
    · rw [h1] at hq_neg; exact absurd hq_neg (by decide)
  have hq_no : s(a, b) ∉ q.edges := ((SimpleGraph.Walk.cons_isCycle_iff q hneg.adj).mp hq_cyc).2
  let w : Γ.graph.Walk b b := q.append p
  have hw_sign : w.sign Γ.sign = -1 := by
    simp only [w, SimpleGraph.Walk.sign_append, hq_sign, hp_sign, one_mul]
  have hw_no : ∀ e ∈ w.edges, e ∉ ({s(a, b)} : Set (Sym2 V)) := fun e he ↦ by
    simp only [w, SimpleGraph.Walk.edges_append, List.mem_append] at he
    rcases he with he | he
    · exact fun h ↦ hq_no (h ▸ he)
    · exact fun h ↦ hp_no (h ▸ he)
  let w' := w.toDeleteEdges {s(a, b)} hw_no
  have hw'_sign : w'.sign (Γ.deleteEdge a b).sign = -1 :=
    (walk_sign_toDeleteEdge Γ a b w (fun h ↦ hw_no _ h (Set.mem_singleton _))).trans hw_sign
  exact isUnbalanced_of_closedWalk_neg w' hw'_sign

private lemma path_three_of_four_cycle_neg_edge {Γ : SignedSimpleGraph V}
    {w₀ w₁ w₂ w₃ : V}
    (ha01 : Γ.graph.Adj w₀ w₁) (ha12 : Γ.graph.Adj w₁ w₂)
    (ha23 : Γ.graph.Adj w₂ w₃) (ha30 : Γ.graph.Adj w₃ w₀)
    (hw02 : w₀ ≠ w₂) (hw13 : w₁ ≠ w₃)
    (hp : Γ.edgeSign ha01 * Γ.edgeSign ha12 * Γ.edgeSign ha23 * Γ.edgeSign ha30 = 1)
    (hneg01 : Γ.edgeSign ha01 = -1) :
    ∃ p : Γ.graph.Walk w₀ w₁, p.sign Γ.sign = -1 ∧ s(w₀, w₁) ∉ p.edges ∧
      p.edges = [s(w₀, w₃), s(w₃, w₂), s(w₂, w₁)] := by
  let p : Γ.graph.Walk w₀ w₁ := .cons ha30.symm (.cons ha23.symm (.cons ha12.symm .nil))
  have hp_sign : p.sign Γ.sign = -1 := by
    simp only [p, SimpleGraph.Walk.sign_cons, SimpleGraph.Walk.sign_nil, mul_one,
      ← SignedSimpleGraph.edgeSign_def]
    rw [Γ.edgeSign_symm ha30, Γ.edgeSign_symm ha23, Γ.edgeSign_symm ha12]
    rw [hneg01] at hp
    rcases Int.units_eq_one_or (Γ.edgeSign ha12) with h2 | h2 <;>
      rcases Int.units_eq_one_or (Γ.edgeSign ha23) with h3 | h3 <;>
      rcases Int.units_eq_one_or (Γ.edgeSign ha30) with h4 | h4 <;>
      rw [h2, h3, h4] at hp ⊢ <;>
      first | exact absurd hp (by decide) | decide
  have hnot : s(w₀, w₁) ∉ p.edges := by
    have hw01_ne := Γ.graph.ne_of_adj ha01
    have hw12_ne := Γ.graph.ne_of_adj ha12
    have hw23_ne := Γ.graph.ne_of_adj ha23
    have hw30_ne := Γ.graph.ne_of_adj ha30
    simp only [p, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false, not_or]
    refine ⟨?_, ?_, ?_⟩
    · intro h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hw13 h2
      · exact hw30_ne h1.symm
    · intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hw30_ne h1.symm
      · exact hw02 h1
    · intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hw02 h1
      · exact hw01_ne h1
  exact ⟨p, hp_sign, hnot, rfl⟩

private lemma exists_path_three_of_four_cycle_with_negEdge {Γ : SignedSimpleGraph V}
    {v₀ v₁ v₂ v₃ : V} (h₀₁ : Γ.graph.Adj v₀ v₁) (h₁₂ : Γ.graph.Adj v₁ v₂)
    (h₂₃ : Γ.graph.Adj v₂ v₃) (h₃₀ : Γ.graph.Adj v₃ v₀)
    (hv₀₂ : v₀ ≠ v₂) (hv₁₃ : v₁ ≠ v₃)
    (hprod : Γ.edgeSign h₀₁ * Γ.edgeSign h₁₂ * Γ.edgeSign h₂₃ * Γ.edgeSign h₃₀ = 1)
    {c d : V} (hneg_cd : Γ.IsNegEdge c d)
    (hcd_in : s(c, d) = s(v₀, v₁) ∨ s(c, d) = s(v₁, v₂) ∨
      s(c, d) = s(v₂, v₃) ∨ s(c, d) = s(v₃, v₀)) :
    ∃ p : Γ.graph.Walk c d, p.sign Γ.sign = -1 ∧ s(c, d) ∉ p.edges ∧
      (∀ e ∈ p.edges, e = s(v₀, v₁) ∨ e = s(v₁, v₂) ∨ e = s(v₂, v₃) ∨ e = s(v₃, v₀)) := by
  have symm_prod : ∀ {x y : V} (h : Γ.graph.Adj x y), Γ.edgeSign h.symm = Γ.edgeSign h :=
    fun h ↦ Γ.edgeSign_symm h
  have rot1 : Γ.edgeSign h₁₂ * Γ.edgeSign h₂₃ * Γ.edgeSign h₃₀ * Γ.edgeSign h₀₁ = 1 := by
    calc Γ.edgeSign h₁₂ * Γ.edgeSign h₂₃ * Γ.edgeSign h₃₀ * Γ.edgeSign h₀₁
        = Γ.edgeSign h₀₁ * Γ.edgeSign h₁₂ * Γ.edgeSign h₂₃ * Γ.edgeSign h₃₀ := by ac_rfl
      _ = 1 := hprod
  have rot2 : Γ.edgeSign h₂₃ * Γ.edgeSign h₃₀ * Γ.edgeSign h₀₁ * Γ.edgeSign h₁₂ = 1 := by
    calc Γ.edgeSign h₂₃ * Γ.edgeSign h₃₀ * Γ.edgeSign h₀₁ * Γ.edgeSign h₁₂
        = Γ.edgeSign h₀₁ * Γ.edgeSign h₁₂ * Γ.edgeSign h₂₃ * Γ.edgeSign h₃₀ := by ac_rfl
      _ = 1 := hprod
  have rot3 : Γ.edgeSign h₃₀ * Γ.edgeSign h₀₁ * Γ.edgeSign h₁₂ * Γ.edgeSign h₂₃ = 1 := by
    calc Γ.edgeSign h₃₀ * Γ.edgeSign h₀₁ * Γ.edgeSign h₁₂ * Γ.edgeSign h₂₃
        = Γ.edgeSign h₀₁ * Γ.edgeSign h₁₂ * Γ.edgeSign h₂₃ * Γ.edgeSign h₃₀ := by ac_rfl
      _ = 1 := hprod
  have hrot0r : Γ.edgeSign h₀₁.symm * Γ.edgeSign h₃₀.symm * Γ.edgeSign h₂₃.symm *
      Γ.edgeSign h₁₂.symm = 1 := by
    rw [symm_prod h₀₁, symm_prod h₃₀, symm_prod h₂₃, symm_prod h₁₂]
    calc Γ.edgeSign h₀₁ * Γ.edgeSign h₃₀ * Γ.edgeSign h₂₃ * Γ.edgeSign h₁₂
        = Γ.edgeSign h₀₁ * Γ.edgeSign h₁₂ * Γ.edgeSign h₂₃ * Γ.edgeSign h₃₀ := by ac_rfl
      _ = 1 := hprod
  have hrot1r : Γ.edgeSign h₁₂.symm * Γ.edgeSign h₀₁.symm * Γ.edgeSign h₃₀.symm *
      Γ.edgeSign h₂₃.symm = 1 := by
    rw [symm_prod h₁₂, symm_prod h₀₁, symm_prod h₃₀, symm_prod h₂₃]
    calc Γ.edgeSign h₁₂ * Γ.edgeSign h₀₁ * Γ.edgeSign h₃₀ * Γ.edgeSign h₂₃
        = Γ.edgeSign h₀₁ * Γ.edgeSign h₁₂ * Γ.edgeSign h₂₃ * Γ.edgeSign h₃₀ := by ac_rfl
      _ = 1 := hprod
  have hrot2r : Γ.edgeSign h₂₃.symm * Γ.edgeSign h₁₂.symm * Γ.edgeSign h₀₁.symm *
      Γ.edgeSign h₃₀.symm = 1 := by
    rw [symm_prod h₂₃, symm_prod h₁₂, symm_prod h₀₁, symm_prod h₃₀]
    calc Γ.edgeSign h₂₃ * Γ.edgeSign h₁₂ * Γ.edgeSign h₀₁ * Γ.edgeSign h₃₀
        = Γ.edgeSign h₀₁ * Γ.edgeSign h₁₂ * Γ.edgeSign h₂₃ * Γ.edgeSign h₃₀ := by ac_rfl
      _ = 1 := hprod
  have hrot3r : Γ.edgeSign h₃₀.symm * Γ.edgeSign h₂₃.symm * Γ.edgeSign h₁₂.symm *
      Γ.edgeSign h₀₁.symm = 1 := by
    rw [symm_prod h₃₀, symm_prod h₂₃, symm_prod h₁₂, symm_prod h₀₁]
    calc Γ.edgeSign h₃₀ * Γ.edgeSign h₂₃ * Γ.edgeSign h₁₂ * Γ.edgeSign h₀₁
        = Γ.edgeSign h₀₁ * Γ.edgeSign h₁₂ * Γ.edgeSign h₂₃ * Γ.edgeSign h₃₀ := by ac_rfl
      _ = 1 := hprod
  rcases hcd_in with h | h | h | h <;> rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨p, hp1, hp2, hp3⟩ := path_three_of_four_cycle_neg_edge h₀₁ h₁₂ h₂₃ h₃₀ hv₀₂ hv₁₃ hprod
      (hneg_cd.edgeSign_eq h₀₁)
    refine ⟨p, hp1, hp2, fun e he ↦ ?_⟩
    rw [hp3] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr Sym2.eq_swap))
    · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
    · exact Or.inr (Or.inl Sym2.eq_swap)
  · obtain ⟨p, hp1, hp2, hp3⟩ := path_three_of_four_cycle_neg_edge h₀₁.symm h₃₀.symm h₂₃.symm
      h₁₂.symm hv₁₃ hv₀₂ hrot0r (hneg_cd.edgeSign_eq h₀₁.symm)
    refine ⟨p, hp1, hp2, fun e he ↦ ?_⟩
    rw [hp3] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · obtain ⟨p, hp1, hp2, hp3⟩ := path_three_of_four_cycle_neg_edge h₁₂ h₂₃ h₃₀ h₀₁ hv₁₃ hv₀₂.symm
      rot1 (hneg_cd.edgeSign_eq h₁₂)
    refine ⟨p, hp1, hp2, fun e he ↦ ?_⟩
    rw [hp3] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact Or.inl Sym2.eq_swap
    · exact Or.inr (Or.inr (Or.inr Sym2.eq_swap))
    · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
  · obtain ⟨p, hp1, hp2, hp3⟩ := path_three_of_four_cycle_neg_edge h₁₂.symm h₀₁.symm h₃₀.symm
      h₂₃.symm hv₀₂.symm hv₁₃ hrot1r (hneg_cd.edgeSign_eq h₁₂.symm)
    refine ⟨p, hp1, hp2, fun e he ↦ ?_⟩
    rw [hp3] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inl rfl
  · obtain ⟨p, hp1, hp2, hp3⟩ := path_three_of_four_cycle_neg_edge h₂₃ h₃₀ h₀₁ h₁₂ hv₀₂.symm
      hv₁₃.symm rot2 (hneg_cd.edgeSign_eq h₂₃)
    refine ⟨p, hp1, hp2, fun e he ↦ ?_⟩
    rw [hp3] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact Or.inr (Or.inl Sym2.eq_swap)
    · exact Or.inl Sym2.eq_swap
    · exact Or.inr (Or.inr (Or.inr Sym2.eq_swap))
  · obtain ⟨p, hp1, hp2, hp3⟩ := path_three_of_four_cycle_neg_edge h₂₃.symm h₁₂.symm h₀₁.symm
      h₃₀.symm hv₁₃.symm hv₀₂.symm hrot2r (hneg_cd.edgeSign_eq h₂₃.symm)
    refine ⟨p, hp1, hp2, fun e he ↦ ?_⟩
    rw [hp3] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · obtain ⟨p, hp1, hp2, hp3⟩ := path_three_of_four_cycle_neg_edge h₃₀ h₀₁ h₁₂ h₂₃ hv₁₃.symm
      hv₀₂ rot3 (hneg_cd.edgeSign_eq h₃₀)
    refine ⟨p, hp1, hp2, fun e he ↦ ?_⟩
    rw [hp3] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
    · exact Or.inr (Or.inl Sym2.eq_swap)
    · exact Or.inl Sym2.eq_swap
  · obtain ⟨p, hp1, hp2, hp3⟩ := path_three_of_four_cycle_neg_edge h₃₀.symm h₂₃.symm h₁₂.symm
      h₀₁.symm hv₀₂ hv₁₃.symm hrot3r (hneg_cd.edgeSign_eq h₃₀.symm)
    refine ⟨p, hp1, hp2, fun e he ↦ ?_⟩
    rw [hp3] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))

private lemma neg_edges_on_pos_four_cycle_at_least_two {Γ : SignedSimpleGraph V}
    {v₀ v₁ v₂ v₃ : V} (h₀₁ : Γ.graph.Adj v₀ v₁) (h₁₂ : Γ.graph.Adj v₁ v₂)
    (h₂₃ : Γ.graph.Adj v₂ v₃) (h₃₀ : Γ.graph.Adj v₃ v₀) (hv₀₂ : v₀ ≠ v₂) (hv₁₃ : v₁ ≠ v₃)
    (hprod : Γ.edgeSign h₀₁ * Γ.edgeSign h₁₂ * Γ.edgeSign h₂₃ * Γ.edgeSign h₃₀ = 1)
    {a b : V} (hneg : Γ.IsNegEdge a b)
    (hin : s(a, b) = s(v₀, v₁) ∨ s(a, b) = s(v₁, v₂) ∨ s(a, b) = s(v₂, v₃) ∨ s(a, b) = s(v₃, v₀)) :
    ∃ c d : V, (s(c, d) = s(v₀, v₁) ∨ s(c, d) = s(v₁, v₂) ∨
      s(c, d) = s(v₂, v₃) ∨ s(c, d) = s(v₃, v₀)) ∧ s(c, d) ≠ s(a, b) ∧ Γ.IsNegEdge c d := by
  have hneg_of_eq : ∀ {x y : V} (hxy : Γ.graph.Adj x y), s(a, b) = s(x, y) →
      Γ.edgeSign hxy = -1 := fun {x y} hxy h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hneg.edgeSign_eq hxy
    · exact (Γ.edgeSign_symm hxy).symm.trans (hneg.edgeSign_eq hxy.symm)
  have one_neg : ∀ {w₀ w₁ w₂ w₃ : V}
      (ha01 : Γ.graph.Adj w₀ w₁) (ha12 : Γ.graph.Adj w₁ w₂)
      (ha23 : Γ.graph.Adj w₂ w₃) (ha30 : Γ.graph.Adj w₃ w₀)
      (hw02 : w₀ ≠ w₂) (hw13 : w₁ ≠ w₃),
      Γ.edgeSign ha01 * Γ.edgeSign ha12 * Γ.edgeSign ha23 * Γ.edgeSign ha30 = 1 →
      Γ.edgeSign ha01 = -1 →
      ∃ c d : V, (s(c, d) = s(w₁, w₂) ∨ s(c, d) = s(w₂, w₃) ∨ s(c, d) = s(w₃, w₀)) ∧
        s(c, d) ≠ s(w₀, w₁) ∧ Γ.IsNegEdge c d := by
    intro w₀ w₁ w₂ w₃ ha01 ha12 ha23 ha30 hw02 hw13 hp h01
    have hw01_ne := Γ.graph.ne_of_adj ha01
    have hwa12_ne := Γ.graph.ne_of_adj ha12
    have hwa23_ne := Γ.graph.ne_of_adj ha23
    have hwa30_ne := Γ.graph.ne_of_adj ha30
    rw [h01] at hp
    rcases Int.units_eq_one_or (Γ.edgeSign ha12) with h2 | h2
    · rcases Int.units_eq_one_or (Γ.edgeSign ha23) with h3 | h3
      · rcases Int.units_eq_one_or (Γ.edgeSign ha30) with h4 | h4
        · rw [h2, h3, h4] at hp; exact absurd hp (by decide)
        · refine ⟨w₃, w₀, Or.inr (Or.inr rfl), fun h ↦ ?_, ⟨ha30, h4⟩⟩
          rcases Sym2.eq_iff.mp h with ⟨hA, _⟩ | ⟨hA, _⟩
          · exact hwa30_ne hA
          · exact hw13 hA.symm
      · refine ⟨w₂, w₃, Or.inr (Or.inl rfl), fun h ↦ ?_, ⟨ha23, h3⟩⟩
        rcases Sym2.eq_iff.mp h with ⟨hA, _⟩ | ⟨_, hB⟩
        · exact hw02 hA.symm
        · exact hwa30_ne hB
    · refine ⟨w₁, w₂, Or.inl rfl, fun h ↦ ?_, ⟨ha12, h2⟩⟩
      rcases Sym2.eq_iff.mp h with ⟨hA, _⟩ | ⟨_, hB⟩
      · exact hw01_ne hA.symm
      · exact hw02 hB.symm
  rcases hin with h | h | h | h
  · obtain ⟨c, d, h1, h2, h3⟩ := one_neg h₀₁ h₁₂ h₂₃ h₃₀ hv₀₂ hv₁₃ hprod (hneg_of_eq h₀₁ h)
    refine ⟨c, d, ?_, h.symm ▸ h2, h3⟩
    rcases h1 with h1 | h1 | h1
    exacts [Or.inr (Or.inl h1), Or.inr (Or.inr (Or.inl h1)), Or.inr (Or.inr (Or.inr h1))]
  · obtain ⟨c, d, h1, h2, h3⟩ := one_neg h₁₂ h₂₃ h₃₀ h₀₁ hv₁₃ hv₀₂.symm
      (by calc Γ.edgeSign h₁₂ * Γ.edgeSign h₂₃ * Γ.edgeSign h₃₀ * Γ.edgeSign h₀₁
          = Γ.edgeSign h₀₁ * Γ.edgeSign h₁₂ * Γ.edgeSign h₂₃ * Γ.edgeSign h₃₀ := by ac_rfl
        _ = 1 := hprod) (hneg_of_eq h₁₂ h)
    refine ⟨c, d, ?_, h.symm ▸ h2, h3⟩
    rcases h1 with h1 | h1 | h1
    exacts [Or.inr (Or.inr (Or.inl h1)), Or.inr (Or.inr (Or.inr h1)), Or.inl h1]
  · obtain ⟨c, d, h1, h2, h3⟩ := one_neg h₂₃ h₃₀ h₀₁ h₁₂ hv₀₂.symm hv₁₃.symm
      (by calc Γ.edgeSign h₂₃ * Γ.edgeSign h₃₀ * Γ.edgeSign h₀₁ * Γ.edgeSign h₁₂
          = Γ.edgeSign h₀₁ * Γ.edgeSign h₁₂ * Γ.edgeSign h₂₃ * Γ.edgeSign h₃₀ := by ac_rfl
        _ = 1 := hprod) (hneg_of_eq h₂₃ h)
    refine ⟨c, d, ?_, h.symm ▸ h2, h3⟩
    rcases h1 with h1 | h1 | h1
    exacts [Or.inr (Or.inr (Or.inr h1)), Or.inl h1, Or.inr (Or.inl h1)]
  · obtain ⟨c, d, h1, h2, h3⟩ := one_neg h₃₀ h₀₁ h₁₂ h₂₃ hv₁₃.symm hv₀₂
      (by calc Γ.edgeSign h₃₀ * Γ.edgeSign h₀₁ * Γ.edgeSign h₁₂ * Γ.edgeSign h₂₃
          = Γ.edgeSign h₀₁ * Γ.edgeSign h₁₂ * Γ.edgeSign h₂₃ * Γ.edgeSign h₃₀ := by ac_rfl
        _ = 1 := hprod) (hneg_of_eq h₃₀ h)
    refine ⟨c, d, ?_, h.symm ▸ h2, h3⟩
    rcases h1 with h1 | h1 | h1
    exacts [Or.inl h1, Or.inr (Or.inl h1), Or.inr (Or.inr (Or.inl h1))]

end Claims6to8Helpers

section Claims6to8

variable {V : Type*} [Fintype V] {Γstar : SignedSimpleGraph V} {r s : ℕ}

/-- If `a ~ b` is a negative edge of `Γstar` lying outside a chordless negative cycle `C` in a
maximizer `Γstar` in `InExtremalClass r s` (`r ≤ s`, `4 ≤ s`), then `s(a, b)` does not lie on any
4-cycle of `Γstar`. -/
theorem not_mem_four_cycle_of_isNegEdge_outside_cycle
    (hrs : r ≤ s) (hs4 : 4 ≤ s)
    (hcls : Γstar.InExtremalClass r s)
    (hmax : ∀ Γ' : SignedSimpleGraph V, Γ'.InExtremalClass r s → Γ'.index ≤ Γstar.index)
    {X Y : Finset V} (hdisj : Disjoint X Y)
    (huniv : (X : Set V) ∪ (Y : Set V) = Set.univ)
    (hX : X.card = r) (hY : Y.card = s)
    (hbip : Γstar.graph.IsBipartiteWith (X : Set V) (Y : Set V))
    {x : V → ℝ} (hx_nn : ∀ v, 0 ≤ x v) (hx1 : x ⬝ᵥ x = 1)
    (hx_eig : Γstar.adjMatrix *ᵥ x = Γstar.index • x)
    {v₁ : V} (hv₁X : v₁ ∈ X) {C : Γstar.graph.Walk v₁ v₁}
    (hC_neg : Γstar.IsNegCycle C) (hC_chord : C.IsChordless)
    {a b : V} (hneg : Γstar.IsNegEdge a b) (hout : s(a, b) ∉ C.edges)
    {v₀ v₁' v₂ v₃ : V} (h₀₁ : Γstar.graph.Adj v₀ v₁') (h₁₂ : Γstar.graph.Adj v₁' v₂)
    (h₂₃ : Γstar.graph.Adj v₂ v₃) (h₃₀ : Γstar.graph.Adj v₃ v₀)
    (hv₀₂ : v₀ ≠ v₂) (hv₁₃ : v₁' ≠ v₃) :
    s(a, b) ≠ s(v₀, v₁') ∧ s(a, b) ≠ s(v₁', v₂) ∧
    s(a, b) ≠ s(v₂, v₃) ∧ s(a, b) ≠ s(v₃, v₀) := by
  classical
  have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx1
  obtain ⟨ha0, hb0⟩ := zero_of_isNegEdge_outside_cycle hcls hmax hx_nn hx1 hx_eig hC_neg hneg hout
  have hbad : ∀ hin : s(a, b) = s(v₀, v₁') ∨ s(a, b) = s(v₁', v₂) ∨
      s(a, b) = s(v₂, v₃) ∨ s(a, b) = s(v₃, v₀), False := by
    intro hin
    have hs := four_cycle_prod_eq_one_of_isNegC4Free hcls.isNegC4Free h₀₁ h₁₂ h₂₃ h₃₀ hv₀₂ hv₁₃
    obtain ⟨c, d, hcd_in, hcd_ne, hcneg⟩ :=
      neg_edges_on_pos_four_cycle_at_least_two h₀₁ h₁₂ h₂₃ h₃₀ hv₀₂ hv₁₃ hs hneg hin
    have hcd_C : s(c, d) ∈ C.edges := by
      by_contra hcd_out
      exact hcd_ne (at_most_one_negEdge_outside_cycle hrs hs4 hcls hmax hdisj huniv hX hY hbip
        hx_nn hx1 hx_eig hv₁X hC_neg hC_chord hcneg hcd_out hneg hout)
    obtain ⟨p, hp_sign, hp_no, -⟩ :=
      exists_path_three_of_four_cycle_with_negEdge h₀₁ h₁₂ h₂₃ h₃₀ hv₀₂ hv₁₃ hs hcneg hcd_in
    have hunb' : (Γstar.deleteEdge c d).IsUnbalanced :=
      isUnbalanced_deleteEdge_of_neg_cycle_and_path hC_neg hcd_C hcneg hp_sign hp_no
    have hcls' : (Γstar.deleteEdge c d).InExtremalClass r s :=
      ⟨hunb', hasBipartiteSizes_deleteEdges hcls.hasBipartiteSizes {s(c, d)},
        isNegC4Free_deleteEdge hcls.isNegC4Free c d⟩
    have hcd_ne_v : c ≠ d := Γstar.graph.ne_of_adj hcneg.adj
    have hnz : x c ≠ 0 ∨ x d ≠ 0 := by
      by_contra hboth
      push Not at hboth
      have hcd_eq := eq_or_eq_of_three_zero hrs hs4 hcls hmax hdisj huniv hX hY hbip
        hx_nn hx1 hx_eig hv₁X hC_neg hC_chord ha0 hb0 hboth.1
      have hcd_eq2 := eq_or_eq_of_three_zero hrs hs4 hcls hmax hdisj huniv hX hY hbip
        hx_nn hx1 hx_eig hv₁X hC_neg hC_chord ha0 hb0 hboth.2
      have hab_ne := Γstar.graph.ne_of_adj hneg.adj
      have hsub : ({c, d} : Set V) ⊆ ({a, b} : Set V) := fun z hz ↦ by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
        rcases hz with rfl | rfl
        · rcases hcd_eq with h | h | h
          · exact absurd h hab_ne
          · exact Or.inl h.symm
          · exact Or.inr h.symm
        · rcases hcd_eq2 with h | h | h
          · exact absurd h hab_ne
          · exact Or.inl h.symm
          · exact Or.inr h.symm
      have hpair : ({c, d} : Set V) = ({a, b} : Set V) := Set.eq_of_subset_of_ncard_le hsub
        (by rw [Set.ncard_pair hcd_ne_v, Set.ncard_pair hab_ne]) (Set.toFinite _)
      have hca : a ∈ ({c, d} : Set V) := hpair ▸ by simp
      have hcb : b ∈ ({c, d} : Set V) := hpair ▸ by simp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hca hcb
      rcases hca with h1 | h1 <;> rcases hcb with h2 | h2
      · exact hab_ne (h1.trans h2.symm)
      · exact hcd_ne (by rw [← h1, ← h2])
      · exact hcd_ne (by rw [← h1, ← h2, Sym2.eq_swap])
      · exact hab_ne (h1.trans h2.symm)
    have hlt := SignedSimpleGraph.index_lt_deleteEdge_of_isNegEdge hx_ne hx_eig
      (mul_nonneg (hx_nn c) (hx_nn d)) hnz hcneg
    linarith [hmax _ hcls']
  exact ⟨fun h ↦ hbad (Or.inl h), fun h ↦ hbad (Or.inr (Or.inl h)),
    fun h ↦ hbad (Or.inr (Or.inr (Or.inl h))),
    fun h ↦ hbad (Or.inr (Or.inr (Or.inr h)))⟩

private lemma flipTwo_diff_apply {V' : Type*} {Γstar : SignedSimpleGraph V'} (a b c d : V')
    {p q : V'} :
    (Γstar.flipEdges ({s(a, b), s(c, d)} : Set (Sym2 V'))).adjMatrix p q - Γstar.adjMatrix p q =
      by classical exact
        if s(p, q) ∈ ({s(a, b), s(c, d)} : Set (Sym2 V')) then -2 * Γstar.adjMatrix p q else 0 := by
  classical
  let E' : Set (Sym2 V') := {s(a, b), s(c, d)}
  let Γ' := Γstar.flipEdges E'
  by_cases hpq : Γstar.graph.Adj p q
  · have hadj' : Γ'.graph.Adj p q := hpq
    rw [Γ'.adjMatrix_apply_of_adj hadj', Γstar.adjMatrix_apply_of_adj hpq]
    change ((Γstar.flipEdges E').edgeSign hpq : ℝ) - (Γstar.edgeSign hpq : ℝ) = _
    rw [SignedSimpleGraph.edgeSign_flipEdges]
    split_ifs with hmem
    · simp; ring
    · simp
  · have hnadj' : ¬ Γ'.graph.Adj p q := hpq
    rw [Γ'.adjMatrix_apply_of_not_adj hnadj', Γstar.adjMatrix_apply_of_not_adj hpq, sub_zero]
    split_ifs
    · simp
    · rfl

private lemma flipTwo_mulVec_row {Γstar : SignedSimpleGraph V} {x : V → ℝ}
    {a b c d : V} (hneg₁ : Γstar.IsNegEdge a b) (hneg₂ : Γstar.IsNegEdge c d)
    (hne : s(c, d) ≠ s(a, b)) (p : V) :
    (((Γstar.flipEdges ({s(a, b), s(c, d)} : Set (Sym2 V))).adjMatrix - Γstar.adjMatrix) *ᵥ x) p =
      by classical exact
        (if p = a then 2 * x b else if p = b then 2 * x a else 0) +
        (if p = c then 2 * x d else if p = d then 2 * x c else 0) := by
  classical
  let E' : Set (Sym2 V) := {s(a, b), s(c, d)}
  have hab_ne := Γstar.graph.ne_of_adj hneg₁.adj
  have hcd_ne := Γstar.graph.ne_of_adj hneg₂.adj
  have hterm : ∀ q : V,
      ((Γstar.flipEdges E').adjMatrix p q - Γstar.adjMatrix p q) * x q =
        (if s(p, q) = s(a, b) then 2 * x q else 0) +
        (if s(p, q) = s(c, d) then 2 * x q else 0) := fun q ↦ by
    have hdiff := flipTwo_diff_apply (Γstar := Γstar) a b c d (p := p) (q := q)
    change _ = (if s(p, q) ∈ E' then -2 * Γstar.adjMatrix p q else 0) at hdiff
    rw [hdiff]
    by_cases h1 : s(p, q) = s(a, b)
    · have hne2 : s(p, q) ≠ s(c, d) := fun h2 ↦ hne (h2.symm.trans h1)
      have hmem : s(p, q) ∈ E' := Or.inl h1
      have hneg_pq : Γstar.IsNegEdge p q := by
        rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hneg₁
        · exact hneg₁.symm
      have hmat : Γstar.adjMatrix p q = -1 := Γstar.adjMatrix_apply_of_isNegEdge hneg_pq
      rw [ite_eq_left_iff.mpr fun h ↦ (h hmem).elim,
        ite_eq_left_iff.mpr fun h ↦ (h h1).elim,
        ite_eq_right_iff.mpr fun h ↦ (hne2 h).elim, hmat]
      ring
    · by_cases h2 : s(p, q) = s(c, d)
      · have hmem : s(p, q) ∈ E' := Or.inr h2
        have hneg_pq : Γstar.IsNegEdge p q := by
          rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hneg₂
          · exact hneg₂.symm
        have hmat : Γstar.adjMatrix p q = -1 := Γstar.adjMatrix_apply_of_isNegEdge hneg_pq
        rw [ite_eq_left_iff.mpr fun h ↦ (h hmem).elim,
          ite_eq_right_iff.mpr fun h ↦ (h1 h).elim,
          ite_eq_left_iff.mpr fun h ↦ (h h2).elim, hmat]
        ring
      · have hnot : s(p, q) ∉ E' := by simp [E', h1, h2]
        rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim,
          ite_eq_right_iff.mpr fun h ↦ (h1 h).elim,
          ite_eq_right_iff.mpr fun h ↦ (h2 h).elim]
        ring
  have hsingle : ∀ (u₀ v₀ : V), u₀ ≠ v₀ →
      (∑ q : V, if s(p, q) = s(u₀, v₀) then 2 * x q else 0) =
        if p = u₀ then 2 * x v₀ else if p = v₀ then 2 * x u₀ else 0 := fun u₀ v₀ huv ↦ by
    by_cases hpu : p = u₀
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hpu).elim), hpu, Finset.sum_eq_single v₀]
      · simp
      · intro q _ hqv
        have hs : s(u₀, q) ≠ s(u₀, v₀) := by
          intro h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hqv h2
          · exact huv h1
        exact ite_eq_right_iff.mpr fun h ↦ (hs h).elim
      · intro h; exact absurd (Finset.mem_univ v₀) h
    · by_cases hpv : p = v₀
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hpu h).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h hpv).elim), hpv, Finset.sum_eq_single u₀]
        · simp [Sym2.eq_swap]
        · intro q _ hqu
          have hs : s(v₀, q) ≠ s(u₀, v₀) := by
            intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact huv h1.symm
            · exact hqu h2
          exact ite_eq_right_iff.mpr fun h ↦ (hs h).elim
        · intro h; exact absurd (Finset.mem_univ u₀) h
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hpu h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hpv h).elim)]
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        have hs : s(p, q) ≠ s(u₀, v₀) := by
          intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hpu rfl
          · exact hpv rfl
        exact ite_eq_right_iff.mpr fun h ↦ (hs h).elim
  simp only [Matrix.mulVec, dotProduct]
  change (∑ q : V, (((Γstar.flipEdges E').adjMatrix p q - Γstar.adjMatrix p q) * x q)) = _
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [hsingle a b hab_ne, hsingle c d hcd_ne]

private lemma flipTwo_quad {Γstar : SignedSimpleGraph V} {x : V → ℝ}
    {a b c d : V} (hneg₁ : Γstar.IsNegEdge a b) (hneg₂ : Γstar.IsNegEdge c d)
    (hne : s(c, d) ≠ s(a, b)) :
    x ⬝ᵥ (((Γstar.flipEdges ({s(a, b), s(c, d)} : Set (Sym2 V))).adjMatrix -
        Γstar.adjMatrix) *ᵥ x) =
      4 * (x a * x b + x c * x d) := by
  classical
  have hab_ne := Γstar.graph.ne_of_adj hneg₁.adj
  have hcd_ne := Γstar.graph.ne_of_adj hneg₂.adj
  simp only [dotProduct]
  have hrow : ∀ p : V, (((Γstar.flipEdges ({s(a, b), s(c, d)} : Set (Sym2 V))).adjMatrix -
      Γstar.adjMatrix) *ᵥ x) p =
        (if p = a then 2 * x b else if p = b then 2 * x a else 0) +
        (if p = c then 2 * x d else if p = d then 2 * x c else 0) :=
    fun p ↦ flipTwo_mulVec_row hneg₁ hneg₂ hne p
  simp_rw [hrow, mul_add, Finset.sum_add_distrib]
  have hpair : ∀ (u₀ v₀ : V), u₀ ≠ v₀ →
      (∑ p : V, x p * if p = u₀ then 2 * x v₀ else if p = v₀ then 2 * x u₀ else 0) =
        4 * (x u₀ * x v₀) := fun u₀ v₀ huv ↦ by
    have hp_simp : ∀ p : V,
        (x p * if p = u₀ then 2 * x v₀ else if p = v₀ then 2 * x u₀ else 0) =
          (if p = u₀ then 2 * (x u₀ * x v₀) else 0) +
          (if p = v₀ then 2 * (x u₀ * x v₀) else 0) := by
      intro p
      by_cases h1 : p = u₀
      · have h2 : p ≠ v₀ := fun h ↦ huv (h1.symm.trans h)
        rw [ite_eq_left_iff.mpr fun h ↦ (h h1).elim,
          ite_eq_left_iff.mpr fun h ↦ (h h1).elim,
          ite_eq_right_iff.mpr fun h ↦ (h2 h).elim, h1]
        ring
      · by_cases h2 : p = v₀
        · rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim,
            ite_eq_left_iff.mpr fun h ↦ (h h2).elim,
            ite_eq_right_iff.mpr fun h ↦ (h1 h).elim,
            ite_eq_left_iff.mpr fun h ↦ (h h2).elim, h2]
          ring
        · rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim,
            ite_eq_right_iff.mpr fun h ↦ (h2 h).elim,
            ite_eq_right_iff.mpr fun h ↦ (h1 h).elim,
            ite_eq_right_iff.mpr fun h ↦ (h2 h).elim]
          ring
    simp_rw [hp_simp, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp [Finset.mem_univ]; ring
  rw [hpair a b hab_ne, hpair c d hcd_ne]

/-- Every chordless negative cycle `C` based in `X` in a maximizer `Γstar` in `InExtremalClass r s`
(`r ≤ s`, `4 ≤ s`) contains a unique negative edge. -/
theorem unique_negEdge_on_cycle
    (hrs : r ≤ s) (hs4 : 4 ≤ s)
    (hcls : Γstar.InExtremalClass r s)
    (hmax : ∀ Γ' : SignedSimpleGraph V, Γ'.InExtremalClass r s → Γ'.index ≤ Γstar.index)
    {X Y : Finset V} (hdisj : Disjoint X Y)
    (huniv : (X : Set V) ∪ (Y : Set V) = Set.univ)
    (hX : X.card = r) (hY : Y.card = s)
    (hbip : Γstar.graph.IsBipartiteWith (X : Set V) (Y : Set V))
    {x : V → ℝ} (hx_nn : ∀ v, 0 ≤ x v) (hx1 : x ⬝ᵥ x = 1)
    (hx_eig : Γstar.adjMatrix *ᵥ x = Γstar.index • x)
    {v₁ : V} (hv₁X : v₁ ∈ X) {C : Γstar.graph.Walk v₁ v₁}
    (hC_neg : Γstar.IsNegCycle C) (hC_chord : C.IsChordless) :
    ∃ (a b : V), s(a, b) ∈ C.edges ∧ Γstar.IsNegEdge a b ∧
      ∀ (c d : V), s(c, d) ∈ C.edges → Γstar.IsNegEdge c d → s(c, d) = s(a, b) := by
  classical
  obtain ⟨a, b, hab_C, hneg₁⟩ := exists_negEdge_mem_edges_of_isNegCycle hC_neg
  refine ⟨a, b, hab_C, hneg₁, fun c d hcd_C hneg₂ ↦ ?_⟩
  by_contra hne
  let E' : Set (Sym2 V) := {s(a, b), s(c, d)}
  let Γ' := Γstar.flipEdges E'
  have hC_unb' : Γ'.IsUnbalanced := by
    let C' : Γ'.graph.Walk v₁ v₁ := C
    have hsign' : C'.sign Γ'.sign = -1 := by
      change C.sign Γ'.sign = -1
      rw [walk_sign_flipEdges Γstar E' C, hC_neg.2,
        countP_eq_two_of_nodup_mem hC_neg.1.edges_nodup hab_C hcd_C (Ne.symm hne)]
      decide
    exact isUnbalanced_of_closedWalk_neg C' hsign'
  have hc4' : Γ'.IsNegC4Free := by
    intro ⟨w₀, c4, ⟨hc4_cyc, hc4_sign⟩, hc4_len⟩
    obtain ⟨v₀, v₁', v₂, v₃, h₀₁, h₁₂, h₂₃, h₃₀, hv₀₂, hv₁₃, hprod'⟩ :=
      (SignedSimpleGraph.hasNegCycleOfLength_four_iff Γ').mp ⟨w₀, c4, ⟨hc4_cyc, hc4_sign⟩, hc4_len⟩
    change Γstar.graph.Adj v₀ v₁' at h₀₁
    change Γstar.graph.Adj v₁' v₂ at h₁₂
    change Γstar.graph.Adj v₂ v₃ at h₂₃
    change Γstar.graph.Adj v₃ v₀ at h₃₀
    have hprod_orig := four_cycle_prod_eq_one_of_isNegC4Free hcls.isNegC4Free
      h₀₁ h₁₂ h₂₃ h₃₀ hv₀₂ hv₁₃
    have hflip_edge : ∀ {u' v' : V} (h : Γstar.graph.Adj u' v'),
        Γ'.edgeSign h = if s(u', v') ∈ E' then -Γstar.edgeSign h else Γstar.edgeSign h :=
      fun h ↦ SignedSimpleGraph.edgeSign_flipEdges Γstar E' h
    rw [hflip_edge h₀₁, hflip_edge h₁₂, hflip_edge h₂₃, hflip_edge h₃₀] at hprod'
    have not_outside : ∀ u' v' : V, Γstar.IsNegEdge u' v' → s(u', v') ∉ C.edges →
        s(u', v') ≠ s(v₀, v₁') ∧ s(u', v') ≠ s(v₁', v₂) ∧
        s(u', v') ≠ s(v₂, v₃) ∧ s(u', v') ≠ s(v₃, v₀) := fun u' v' hn hout ↦
      not_mem_four_cycle_of_isNegEdge_outside_cycle hrs hs4 hcls hmax hdisj huniv hX hY hbip
        hx_nn hx1 hx_eig hv₁X hC_neg hC_chord hn hout h₀₁ h₁₂ h₂₃ h₃₀ hv₀₂ hv₁₃
    have hex_one : ∃ u₁ u₂ : V, s(u₁, u₂) ∈ E' ∧
        (s(u₁, u₂) = s(v₀, v₁') ∨ s(u₁, u₂) = s(v₁', v₂) ∨
          s(u₁, u₂) = s(v₂, v₃) ∨ s(u₁, u₂) = s(v₃, v₀)) := by
      by_contra hnone
      push Not at hnone
      have hm01 : s(v₀, v₁') ∉ E' := fun h ↦ (hnone v₀ v₁' h).1 rfl
      have hm12 : s(v₁', v₂) ∉ E' := fun h ↦ (hnone v₁' v₂ h).2.1 rfl
      have hm23 : s(v₂, v₃) ∉ E' := fun h ↦ (hnone v₂ v₃ h).2.2.1 rfl
      have hm30 : s(v₃, v₀) ∉ E' := fun h ↦ (hnone v₃ v₀ h).2.2.2 rfl
      rw [ite_eq_right_iff.mpr fun h ↦ (hm01 h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hm12 h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hm23 h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hm30 h).elim] at hprod'
      exact absurd (hprod_orig.symm.trans hprod') (by decide)
    obtain ⟨u₁, u₂, hu_mem, hu_c4⟩ := hex_one
    have hu_neg : Γstar.IsNegEdge u₁ u₂ := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, E'] at hu_mem
      rcases hu_mem with h | h <;> rw [Sym2.eq_iff] at h <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hneg₁
      · exact hneg₁.symm
      · exact hneg₂
      · exact hneg₂.symm
    obtain ⟨w₁, w₂, hw_c4, hw_ne, hw_neg⟩ := neg_edges_on_pos_four_cycle_at_least_two
      h₀₁ h₁₂ h₂₃ h₃₀ hv₀₂ hv₁₃ hprod_orig hu_neg hu_c4
    have hu_C : s(u₁, u₂) ∈ C.edges := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, E'] at hu_mem
      rcases hu_mem with h | h
      · exact h.symm ▸ hab_C
      · exact h.symm ▸ hcd_C
    have hw_C : s(w₁, w₂) ∈ C.edges := by
      by_contra hw_out
      rcases not_outside w₁ w₂ hw_neg hw_out with ⟨h1, h2, h3, h4⟩
      rcases hw_c4 with h | h | h | h; exacts [h1 h, h2 h, h3 h, h4 h]
    have del_zero : ∀ z₁ z₂ : V, s(z₁, z₂) ∈ C.edges → Γstar.IsNegEdge z₁ z₂ →
        (s(z₁, z₂) = s(v₀, v₁') ∨ s(z₁, z₂) = s(v₁', v₂) ∨
          s(z₁, z₂) = s(v₂, v₃) ∨ s(z₁, z₂) = s(v₃, v₀)) →
        x z₁ = 0 ∧ x z₂ = 0 := fun z₁ z₂ hzC hzneg hzc4 ↦ by
      obtain ⟨pz, hpz_sign, hpz_no, -⟩ :=
        exists_path_three_of_four_cycle_with_negEdge h₀₁ h₁₂ h₂₃ h₃₀ hv₀₂ hv₁₃
          hprod_orig hzneg hzc4
      have hunb_z : (Γstar.deleteEdge z₁ z₂).IsUnbalanced :=
        isUnbalanced_deleteEdge_of_neg_cycle_and_path hC_neg hzC hzneg hpz_sign hpz_no
      have hcls_z : (Γstar.deleteEdge z₁ z₂).InExtremalClass r s :=
        ⟨hunb_z, hasBipartiteSizes_deleteEdges hcls.hasBipartiteSizes {s(z₁, z₂)},
          isNegC4Free_deleteEdge hcls.isNegC4Free z₁ z₂⟩
      by_contra hnz
      have hnz' : x z₁ ≠ 0 ∨ x z₂ ≠ 0 := by tauto
      have hlt := SignedSimpleGraph.index_lt_deleteEdge_of_isNegEdge
        (fun h0 ↦ by simp [h0] at hx1) hx_eig
        (mul_nonneg (hx_nn z₁) (hx_nn z₂)) hnz' hzneg
      linarith [hmax _ hcls_z]
    obtain ⟨hu1_0, hu2_0⟩ := del_zero u₁ u₂ hu_C hu_neg hu_c4
    obtain ⟨hw1_0, hw2_0⟩ := del_zero w₁ w₂ hw_C hw_neg hw_c4
    have hu12 : u₁ ≠ u₂ := Γstar.graph.ne_of_adj hu_neg.adj
    have hw12 : w₁ ≠ w₂ := Γstar.graph.ne_of_adj hw_neg.adj
    have hw_not_both : w₁ ∉ ({u₁, u₂} : Set V) ∨ w₂ ∉ ({u₁, u₂} : Set V) := by
      by_contra hboth
      push Not at hboth
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hboth
      rcases hboth.1 with rfl | rfl <;> rcases hboth.2 with rfl | rfl
      · exact hw12 rfl
      · exact hw_ne rfl
      · exact hw_ne Sym2.eq_swap
      · exact hw12 rfl
    rcases hw_not_both with hw1_not | hw2_not
    · rcases eq_or_eq_of_three_zero hrs hs4 hcls hmax hdisj huniv hX hY hbip
          hx_nn hx1 hx_eig hv₁X hC_neg hC_chord hu1_0 hu2_0 hw1_0 with h | h | h
      · exact hu12 h
      · exact hw1_not (Or.inl h.symm)
      · exact hw1_not (Or.inr h.symm)
    · rcases eq_or_eq_of_three_zero hrs hs4 hcls hmax hdisj huniv hX hY hbip
          hx_nn hx1 hx_eig hv₁X hC_neg hC_chord hu1_0 hu2_0 hw2_0 with h | h | h
      · exact hu12 h
      · exact hw2_not (Or.inl h.symm)
      · exact hw2_not (Or.inr h.symm)
  have hcls' : Γ'.InExtremalClass r s := ⟨hC_unb', hcls.hasBipartiteSizes, hc4'⟩
  have hle' : Γ'.index ≤ Γstar.index := hmax Γ' hcls'
  have hab_ne := Γstar.graph.ne_of_adj hneg₁.adj
  have hcd_ne := Γstar.graph.ne_of_adj hneg₂.adj
  have hquad_pos : 0 ≤ x ⬝ᵥ ((Γ'.adjMatrix - Γstar.adjMatrix) *ᵥ x) := by
    rw [flipTwo_quad hneg₁ hneg₂ hne]
    exact mul_nonneg (by norm_num)
      (add_nonneg (mul_nonneg (hx_nn a) (hx_nn b)) (mul_nonneg (hx_nn c) (hx_nn d)))
  obtain ⟨-, -, -, hdiff_eig⟩ :=
    SignedSimpleGraph.rayleigh_eq_and_eigenvector_of_index_le hx1 hx_eig hle' hquad_pos
  have h_all_zero : x a = 0 ∧ x b = 0 ∧ x c = 0 ∧ x d = 0 := by
    have hrow_a : ((Γ'.adjMatrix - Γstar.adjMatrix) *ᵥ x) a = 0 := congrFun hdiff_eig a
    have hrow_b : ((Γ'.adjMatrix - Γstar.adjMatrix) *ᵥ x) b = 0 := congrFun hdiff_eig b
    have hrow_c : ((Γ'.adjMatrix - Γstar.adjMatrix) *ᵥ x) c = 0 := congrFun hdiff_eig c
    have hrow_d : ((Γ'.adjMatrix - Γstar.adjMatrix) *ᵥ x) d = 0 := congrFun hdiff_eig d
    rw [flipTwo_mulVec_row hneg₁ hneg₂ hne a] at hrow_a
    rw [flipTwo_mulVec_row hneg₁ hneg₂ hne b] at hrow_b
    rw [flipTwo_mulVec_row hneg₁ hneg₂ hne c] at hrow_c
    rw [flipTwo_mulVec_row hneg₁ hneg₂ hne d] at hrow_d
    have h1_ab : 0 ≤ (if a = c then 2 * x d else if a = d then 2 * x c else 0) := by
      split_ifs <;> linarith [hx_nn c, hx_nn d]
    have h2_ab : 0 ≤ (if b = c then 2 * x d else if b = d then 2 * x c else 0) := by
      split_ifs <;> linarith [hx_nn c, hx_nn d]
    have h1_cd : 0 ≤ (if c = a then 2 * x b else if c = b then 2 * x a else 0) := by
      split_ifs <;> linarith [hx_nn a, hx_nn b]
    have h2_cd : 0 ≤ (if d = a then 2 * x b else if d = b then 2 * x a else 0) := by
      split_ifs <;> linarith [hx_nn a, hx_nn b]
    rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)] at hrow_a
    rw [ite_eq_right_iff.mpr (fun h ↦ (hab_ne.symm h).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)] at hrow_b
    rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)] at hrow_c
    rw [ite_eq_right_iff.mpr (fun h ↦ (hcd_ne.symm h).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)] at hrow_d
    refine ⟨by linarith [hx_nn a], by linarith [hx_nn b],
      by linarith [hx_nn c], by linarith [hx_nn d]⟩
  obtain ⟨ha0, hb0, hc0, hd0⟩ := h_all_zero
  by_cases hca : c = a
  · subst hca
    have hdc : d ≠ b := fun h ↦ hne (by subst h; rfl)
    rcases eq_or_eq_of_three_zero hrs hs4 hcls hmax hdisj huniv hX hY hbip
        hx_nn hx1 hx_eig hv₁X hC_neg hC_chord ha0 hb0 hd0 with h | h | h
    · exact hab_ne h
    · exact hcd_ne h
    · exact hdc h.symm
  · by_cases hcb : c = b
    · subst hcb
      have hdc : d ≠ a := fun h ↦ hne (by subst h; exact Sym2.eq_swap)
      rcases eq_or_eq_of_three_zero hrs hs4 hcls hmax hdisj huniv hX hY hbip
          hx_nn hx1 hx_eig hv₁X hC_neg hC_chord ha0 hb0 hd0 with h | h | h
      · exact hab_ne h
      · exact hdc h.symm
      · exact hcd_ne h
    · rcases eq_or_eq_of_three_zero hrs hs4 hcls hmax hdisj huniv hX hY hbip
          hx_nn hx1 hx_eig hv₁X hC_neg hC_chord ha0 hb0 hc0 with h | h | h
      · exact hab_ne h
      · exact hca h.symm
      · exact hcb h.symm

end Claims6to8

end Papers.arxiv_2604_14673
