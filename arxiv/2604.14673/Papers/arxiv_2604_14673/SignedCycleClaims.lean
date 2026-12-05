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

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2604_14673.ExtremalFormula
public import Papers.arxiv_2604_14673.Spectrum

/-!
# Spectral-Radius Maximizer Cycle Structure, Zero Set, and Connectivity

Structure of a shortest chordless negative cycle $C$ and vanishing/connectivity properties of a
nonnegative unit eigenvector for the index of a spectral-radius maximizer
$\Gamma^* \in \mathbf{\Gamma}_{r,s}$ ($3 \le r \le s$, $4 \le s$) in `arXiv:2604.14673`, proved
under standard Lean axioms.

## Main declarations

* `extremalBound_le_index_of_max`, `sqrt_lt_index_of_max`: spectral-radius lower bounds for a
  maximizer via $\Gamma_{r,s}$.
* `zero_of_isNegEdge_outside_cycle`: any negative edge outside $C$ has both endpoints vanishing.
* `exists_three_zero_verts_edge_bound`: edge-count upper bound after deleting three zero vertices.
* `ncard_zero_le_two`, `eq_or_eq_of_three_zero`: at most two vertices have zero eigenvector entry.
* `at_most_one_negEdge_outside_cycle`: at most one negative edge lies outside $C$.
* `connected_of_maximizer`: the underlying simple graph of a maximizer is connected.

## Source correspondence

Corresponds to `signedbi-8.tex` Section 3 (lines 597–684):
* Lower bound from $\Gamma_{r,s}$: lines 601–604.
* Claim 3.1 (`\label{nz}`, lines 608–614): `zero_of_isNegEdge_outside_cycle`.
* Claim 3.2 (`\label{x2-0}`, lines 621–644): `exists_three_zero_verts_edge_bound`.
* Claim 3.3 (`\label{x2}`, lines 646–662): `ncard_zero_le_two`, `eq_or_eq_of_three_zero`.
* Claim 3.4 (`\label{zjia}`, lines 664–670): `at_most_one_negEdge_outside_cycle`.
* Claim 3.5 (`\label{con}`, lines 674–683): `connected_of_maximizer`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2604_14673

section Helpers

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

private lemma not_adj_of_mem_bipartite_left {G : SimpleGraph V} {X Y : Set V}
    (hbip : G.IsBipartiteWith X Y) {u v : V} (hu : u ∈ X) (hv : v ∈ X) : ¬ G.Adj u v := by
  intro hadj
  exact Set.disjoint_left.mp hbip.disjoint hv (hbip.mem_of_mem_adj hu hadj)

private lemma not_adj_of_mem_bipartite_right {G : SimpleGraph V} {X Y : Set V}
    (hbip : G.IsBipartiteWith X Y) {u v : V} (hu : u ∈ Y) (hv : v ∈ Y) : ¬ G.Adj u v :=
  not_adj_of_mem_bipartite_left hbip.symm hu hv

private lemma ne_of_mem_bipartite {X Y : Finset V} (hdisj : Disjoint X Y)
    {u v : V} (hu : u ∈ X) (hv : v ∈ Y) : u ≠ v :=
  fun h ↦ Finset.disjoint_left.mp hdisj hu (h ▸ hv)

private lemma getVert_mem_bipartite_cycle {G : SimpleGraph V} {X Y : Set V}
    (hbip : G.IsBipartiteWith X Y) {u : V} (c : G.Walk u u) (hu : u ∈ X) :
    ∀ k ≤ c.length, (Even k → c.getVert k ∈ X) ∧ (Odd k → c.getVert k ∈ Y) := by
  intro k hk
  induction k with
  | zero => simp [hu]
  | succ m ih =>
    have hm_lt : m < c.length := hk
    have hadj := c.adj_getVert_succ hm_lt
    obtain ⟨ihE, ihO⟩ := ih (Nat.le_of_lt hm_lt)
    refine ⟨fun hev ↦ hbip.symm.mem_of_mem_adj
      (ihO (by rwa [Nat.even_add_one, Nat.not_even_iff_odd] at hev)) hadj,
      fun hodd ↦ hbip.mem_of_mem_adj (ihE ?_) hadj⟩
    rwa [← Nat.not_even_iff_odd, Nat.even_add_one, not_not] at hodd

private lemma mem_left_or_right_of_univ {X Y : Finset V}
    (huniv : (X : Set V) ∪ (Y : Set V) = Set.univ) (v : V) : v ∈ X ∨ v ∈ Y := by
  have hv : v ∈ (X : Set V) ∪ (Y : Set V) := huniv ▸ Set.mem_univ v
  simpa only [Set.mem_union, Finset.mem_coe] using hv

private lemma walk_sign_eq_prod_edges {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) :
    ∀ {u v : V} (w : G.Walk u v),
      w.sign σ = ∏ i : Fin w.length, σ.get (w.getVert i.val) (w.getVert (i.val + 1))
        (w.adj_getVert_succ i.isLt)
  | _, _, .nil => rfl
  | u, _, .cons (v := w) huw q => by
    rw [SimpleGraph.Walk.sign_cons, walk_sign_eq_prod_edges σ q]
    change σ.get u w huw * _ = ∏ i : Fin (q.length + 1), _
    rw [Fin.prod_univ_succ]
    refine congrArg₂ (· * ·) (by simp) (Finset.prod_congr rfl fun i _ ↦ ?_)
    simp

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

private lemma isPath_dropUntil_of_isCycle [DecidableEq V] {G : SimpleGraph V} {u v : V}
    {c : G.Walk u u} (hc : c.IsCycle) (hv : v ∈ c.support) (huv : u ≠ v) :
    (c.dropUntil v hv).IsPath := by
  have h1 : (c.takeUntil v hv).append (c.dropUntil v hv) = c := c.take_spec hv
  have hnil : ¬ (c.takeUntil v hv).Nil := by
    rw [SimpleGraph.Walk.nil_takeUntil]; exact huv
  exact SimpleGraph.Walk.IsCycle.isPath_of_append_right hnil (h1.symm ▸ hc)

private lemma four_cycle_has_other_negEdge {Γ : SignedSimpleGraph V} {a b c d : V}
    (hneg : Γ.IsNegEdge a b) (hbc : Γ.graph.Adj b c) (hcd : Γ.graph.Adj c d)
    (hda : Γ.graph.Adj d a) (hprod : Γ.edgeSign hneg.adj * Γ.edgeSign hbc *
      Γ.edgeSign hcd * Γ.edgeSign hda = 1) :
    Γ.IsNegEdge b c ∨ Γ.IsNegEdge c d ∨ Γ.IsNegEdge d a := by
  by_contra hnone
  push Not at hnone
  have h1 := ((Γ.isPosEdge_iff_adj_and_not_isNegEdge b c).mpr ⟨hbc, hnone.1⟩).edgeSign_eq hbc
  have h2 := ((Γ.isPosEdge_iff_adj_and_not_isNegEdge c d).mpr ⟨hcd, hnone.2.1⟩).edgeSign_eq hcd
  have h3 := ((Γ.isPosEdge_iff_adj_and_not_isNegEdge d a).mpr ⟨hda, hnone.2.2⟩).edgeSign_eq hda
  rw [hneg.edgeSign_eq hneg.adj, h1, h2, h3] at hprod
  exact absurd hprod (by decide)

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

end Helpers

section Claims1to5

variable {V : Type*} [Fintype V] {Γstar : SignedSimpleGraph V} {r s : ℕ}

/-- Lower bound on the index of a maximizer `Γstar` in `InExtremalClass r s`
via `extremalGraph r s`. -/
theorem extremalBound_le_index_of_max (hr : 3 ≤ r) (hs : 3 ≤ s)
    (hcls : Γstar.InExtremalClass r s)
    (hmax : ∀ Γ' : SignedSimpleGraph V, Γ'.InExtremalClass r s → Γ'.index ≤ Γstar.index) :
    extremalBound r s ≤ Γstar.index := by
  have hcard : Fintype.card (Fin r ⊕ Fin s) = Fintype.card V := by
    rw [hcls.hasBipartiteSizes.card_eq_add, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  let e : Fin r ⊕ Fin s ≃ V := Fintype.equivOfCardEq hcard
  let Γext : SignedSimpleGraph V := (extremalGraph r s).mapEquiv e
  have hiso : (extremalGraph r s).IsSwitchingIso Γext :=
    SignedSimpleGraph.IsIso.isSwitchingIso ⟨e, rfl⟩
  have hmem : Γext.InExtremalClass r s :=
    (hiso.inExtremalClass_iff r s).mp (inExtremalClass_extremalGraph hr hs)
  calc
    extremalBound r s = (extremalGraph r s).index := (index_extremalGraph hr hs).symm
    _ = Γext.index := (SignedSimpleGraph.index_mapEquiv (extremalGraph r s) e).symm
    _ ≤ Γstar.index := hmax Γext hmem

/-- Lower bound `√((r - 1)(s - 2)) < Γstar.index` for a maximizer `Γstar` in
`InExtremalClass r s` with `3 ≤ r` and `4 ≤ s`. -/
theorem sqrt_lt_index_of_max (hr : 3 ≤ r) (hs4 : 4 ≤ s)
    (hcls : Γstar.InExtremalClass r s)
    (hmax : ∀ Γ' : SignedSimpleGraph V, Γ'.InExtremalClass r s → Γ'.index ≤ Γstar.index) :
    Real.sqrt (((r : ℝ) - 1) * ((s : ℝ) - 2)) < Γstar.index :=
  (sqrt_lt_extremalBound hr hs4).trans_le
    (extremalBound_le_index_of_max hr (by omega) hcls hmax)

/-- If `a ~ b` is a negative edge of `Γstar` not belonging to the negative cycle `C`, then any
nonnegative unit eigenvector `x` of `Γstar` for `Γstar.index` vanishes at both `a` and `b`. -/
theorem zero_of_isNegEdge_outside_cycle
    (hcls : Γstar.InExtremalClass r s)
    (hmax : ∀ Γ' : SignedSimpleGraph V, Γ'.InExtremalClass r s → Γ'.index ≤ Γstar.index)
    {x : V → ℝ} (hx_nn : ∀ v, 0 ≤ x v) (hx1 : x ⬝ᵥ x = 1)
    (hx_eig : Γstar.adjMatrix *ᵥ x = Γstar.index • x)
    {v₁ : V} {C : Γstar.graph.Walk v₁ v₁} (hC_neg : Γstar.IsNegCycle C)
    {a b : V} (hneg : Γstar.IsNegEdge a b) (hout : s(a, b) ∉ C.edges) :
    x a = 0 ∧ x b = 0 := by
  have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx1
  have hdel_unb : (Γstar.deleteEdge a b).IsUnbalanced := by
    let C' := C.toDeleteEdge s(a, b) hout
    have hsign' : C'.sign (Γstar.deleteEdge a b).sign = -1 :=
      (walk_sign_toDeleteEdge Γstar a b C hout).trans hC_neg.2
    exact isUnbalanced_of_closedWalk_neg C' hsign'
  have hdel_cls : (Γstar.deleteEdge a b).InExtremalClass r s :=
    ⟨hdel_unb, hasBipartiteSizes_deleteEdges hcls.hasBipartiteSizes {s(a, b)},
      isNegC4Free_deleteEdge hcls.isNegC4Free a b⟩
  have hle : (Γstar.deleteEdge a b).index ≤ Γstar.index := hmax _ hdel_cls
  have hboth : ¬ (x a ≠ 0 ∨ x b ≠ 0) := by
    intro hnz
    have hlt := SignedSimpleGraph.index_lt_deleteEdge_of_isNegEdge hx_ne hx_eig
      (mul_nonneg (hx_nn a) (hx_nn b)) hnz hneg
    linarith
  push Not at hboth
  exact hboth

private lemma card_edgeFinset_deleteVerts_eq_sum_bipartite
    (G : SimpleGraph V) [DecidableRel G.Adj] {X Y : Finset V}
    (hdisj : Disjoint X Y) (huniv : (X : Set V) ∪ (Y : Set V) = Set.univ)
    (hbip : G.IsBipartiteWith (X : Set V) (Y : Set V)) (U : Set V) [DecidablePred (· ∈ U)]
    [DecidableRel (G.induce Uᶜ).Adj] :
    (G.induce Uᶜ).edgeFinset.card =
      ∑ v ∈ (X.filter (· ∉ U)),
        (Y.filter (fun w ↦ w ∉ U ∧ G.Adj v w)).card := by
  classical
  let X' : Finset {x : V // x ∉ U} :=
    (X.filter (· ∉ U)).subtype (· ∉ U)
  let Y' : Finset {x : V // x ∉ U} :=
    (Y.filter (· ∉ U)).subtype (· ∉ U)
  have hdisj' : Disjoint X' Y' := Finset.disjoint_left.mpr fun z hzX hzY ↦ by
    simp only [X', Y', Finset.mem_subtype, Finset.mem_filter] at hzX hzY
    exact Finset.disjoint_left.mp hdisj hzX.1 hzY.1
  have hbip' : (G.induce Uᶜ).IsBipartiteWith (X' : Set {x : V // x ∉ U})
      (Y' : Set {x : V // x ∉ U}) := by
    refine ⟨Finset.disjoint_coe.mpr hdisj', fun u v hadj ↦ ?_⟩
    rcases hbip.mem_of_adj hadj with ⟨huX, hvY⟩ | ⟨huY, hvX⟩
    · exact Or.inl ⟨Finset.mem_coe.mpr (Finset.mem_subtype.mpr
          (Finset.mem_filter.mpr ⟨huX, u.2⟩)),
        Finset.mem_coe.mpr (Finset.mem_subtype.mpr (Finset.mem_filter.mpr ⟨hvY, v.2⟩))⟩
    · exact Or.inr ⟨Finset.mem_coe.mpr (Finset.mem_subtype.mpr
          (Finset.mem_filter.mpr ⟨huY, u.2⟩)),
        Finset.mem_coe.mpr (Finset.mem_subtype.mpr (Finset.mem_filter.mpr ⟨hvX, v.2⟩))⟩
  have hsum_step :
      ∑ v ∈ X', (G.induce Uᶜ).degree v =
        ∑ v ∈ (X.filter (· ∉ U)).attach,
          (Y.filter (fun w ↦ w ∉ U ∧ G.Adj v.1 w)).card := by
    refine Finset.sum_bij (fun z hz ↦ ⟨z.1, Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp (Finset.mem_subtype.mp hz)).1, z.2⟩⟩)
      (fun _ _ ↦ Finset.mem_attach _ _)
      (fun a _ b _ h ↦ Subtype.ext (congrArg (fun x ↦ x.1) h))
      (fun z _ ↦ ⟨⟨z.1, (Finset.mem_filter.mp z.2).2⟩,
        Finset.mem_subtype.mpr z.2, Subtype.ext rfl⟩)
      (fun z hz ↦ ?_)
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ ↦ w.1)
      (fun w hw ↦ by
        rw [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj] at hw
        have hwY : w.1 ∈ Y := by
          rcases mem_left_or_right_of_univ huniv w.1 with hwX | hwY
          · exact (not_adj_of_mem_bipartite_left hbip
              (Finset.mem_filter.mp (Finset.mem_subtype.mp hz)).1 hwX hw).elim
          · exact hwY
        exact Finset.mem_filter.mpr ⟨hwY, w.2, hw⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun w hw ↦ ⟨⟨w, (Finset.mem_filter.mp hw).2.1⟩, by
        rw [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj]
        exact (Finset.mem_filter.mp hw).2.2, rfl⟩)
  refine (SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges hbip').symm.trans
    (hsum_step.trans (Finset.sum_attach (X.filter (· ∉ U))
      (fun v ↦ (Y.filter (fun w ↦ w ∉ U ∧ G.Adj v w)).card)))

private lemma card_edgeFinset_deleteVerts_le_mul
    (G : SimpleGraph V) {X Y : Finset V}
    (hdisj : Disjoint X Y) (huniv : (X : Set V) ∪ (Y : Set V) = Set.univ)
    (hbip : G.IsBipartiteWith (X : Set V) (Y : Set V)) (U : Set V) [DecidablePred (· ∈ U)]
    [DecidableRel (G.induce Uᶜ).Adj] :
    (G.induce Uᶜ).edgeFinset.card ≤
      (X.filter (· ∉ U)).card * (Y.filter (· ∉ U)).card := by
  classical
  rw [card_edgeFinset_deleteVerts_eq_sum_bipartite G hdisj huniv hbip U]
  calc
    ∑ v ∈ X.filter (· ∉ U), (Y.filter (fun w ↦ w ∉ U ∧ G.Adj v w)).card
        ≤ ∑ _v ∈ X.filter (· ∉ U), (Y.filter (· ∉ U)).card :=
          Finset.sum_le_sum fun _ _ ↦ Finset.card_le_card fun _ hw ↦ by
            simp only [Finset.mem_filter] at hw ⊢; exact ⟨hw.1, hw.2.1⟩
    _ = (X.filter (· ∉ U)).card * (Y.filter (· ∉ U)).card := by
          rw [Finset.sum_const, smul_eq_mul]

private lemma card_filter_not_mem_finset {W : Type*} [DecidableEq W] (A U : Finset W) :
    (A.filter (· ∉ (U : Set W))).card = A.card - (A ∩ U).card := by
  have h1 : A.filter (· ∉ (U : Set W)) = A \ U := by
    ext x; simp [Finset.mem_sdiff, Finset.mem_filter]
  rw [h1, Finset.card_sdiff, Finset.inter_comm]

omit [Fintype V] in
private lemma exists_sign_neg_pair_on_even_cycle {G : SimpleGraph V}
    (σ : G.EdgeLabeling ℤˣ) {v₁ : V} {C : G.Walk v₁ v₁}
    (hC_neg : C.sign σ = -1) (hC_len : Even C.length) :
    ∃ j : ℕ, ∃ (_ : j < C.length / 2),
      σ.get (C.getVert (2 * j)) (C.getVert (2 * j + 1))
        (C.adj_getVert_succ (by omega)) *
      σ.get (C.getVert (2 * j + 1)) (C.getVert (2 * j + 2))
        (C.adj_getVert_succ (by omega)) = -1 := by
  obtain ⟨m, hm⟩ := hC_len
  have hlen : C.length = 2 * m := by omega
  have hprod :
      C.sign σ = ∏ j : Fin m,
        (σ.get (C.getVert (2 * j.val)) (C.getVert (2 * j.val + 1))
          (C.adj_getVert_succ (by omega)) *
        σ.get (C.getVert (2 * j.val + 1)) (C.getVert (2 * j.val + 2))
          (C.adj_getVert_succ (by omega))) := by
    rw [walk_sign_eq_prod_edges σ C]
    let e : Fin (2 * m) ≃ Fin m × Fin 2 :=
      { toFun := fun i ↦ (⟨i.val / 2, by omega⟩, ⟨i.val % 2, by omega⟩)
        invFun := fun p ↦ ⟨2 * p.1.val + p.2.val, by omega⟩
        left_inv := fun ⟨i, hi⟩ ↦ Fin.ext (by dsimp; omega)
        right_inv := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ by ext <;> dsimp <;> omega }
    have hre :
        ∏ i : Fin C.length,
          σ.get (C.getVert i.val) (C.getVert (i.val + 1)) (C.adj_getVert_succ i.isLt) =
        ∏ i : Fin (2 * m),
          σ.get (C.getVert i.val) (C.getVert (i.val + 1)) (C.adj_getVert_succ (by omega)) :=
      Fintype.prod_equiv (finCongr hlen) _ _ fun _ ↦ rfl
    rw [hre]
    rw [Fintype.prod_equiv e _ (fun p : Fin m × Fin 2 ↦
      σ.get (C.getVert (2 * p.1.val + p.2.val)) (C.getVert (2 * p.1.val + p.2.val + 1))
        (C.adj_getVert_succ (by omega)))]
    · rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Fin.prod_univ_two]
      rfl
    · intro i
      have hidx : 2 * (i.val / 2) + i.val % 2 = i.val := by omega
      simp only [e, Equiv.coe_fn_mk]
      congr 1 <;> rw [hidx]
  by_contra hnone
  push Not at hnone
  have hall : ∀ j : Fin m,
      σ.get (C.getVert (2 * j.val)) (C.getVert (2 * j.val + 1))
        (C.adj_getVert_succ (by omega)) *
      σ.get (C.getVert (2 * j.val + 1)) (C.getVert (2 * j.val + 2))
        (C.adj_getVert_succ (by omega)) = 1 := by
    intro j
    have hne := hnone j.val (by omega)
    rcases Int.units_eq_one_or
      (σ.get (C.getVert (2 * j.val)) (C.getVert (2 * j.val + 1))
        (C.adj_getVert_succ (by omega)) *
      σ.get (C.getVert (2 * j.val + 1)) (C.getVert (2 * j.val + 2))
        (C.adj_getVert_succ (by omega))) with h1 | h1
    · exact h1
    · exact absurd h1 hne
  rw [hprod] at hC_neg
  simp only [hall, Finset.prod_const_one] at hC_neg
  exact absurd hC_neg (by decide)

/-- If `x` has at least three zero entries, there exist three pairwise distinct zero
vertices `u₁, u₂, u₃` whose deletion leaves at most `(r - 1) * (s - 2)` edges. -/
theorem exists_three_zero_verts_edge_bound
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
    (hS : 3 ≤ Set.ncard {v : V | x v = 0}) :
    ∃ u₁ u₂ u₃ : V,
      u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ ∧
      x u₁ = 0 ∧ x u₂ = 0 ∧ x u₃ = 0 ∧
      Nat.card (Γstar.deleteVerts ({u₁, u₂, u₃} : Set V)).graph.edgeSet ≤
        (r - 1) * (s - 2) := by
  classical
  have hr : 3 ≤ r := hcls.three_le_left
  let S : Finset V := Finset.univ.filter (fun v ↦ x v = 0)
  have hS_coe : (S : Set V) = {v : V | x v = 0} := by
    ext v; simp [S]
  have hS_card : 3 ≤ S.card := by
    rw [← Set.ncard_coe_finset S, hS_coe]; exact hS
  by_cases hSX : (S ∩ X).Nonempty
  · obtain ⟨u₁, hu₁⟩ := hSX
    rw [Finset.mem_inter] at hu₁
    have hS_erase : 2 ≤ (S.erase u₁).card := by
      rw [Finset.card_erase_of_mem hu₁.1]; omega
    obtain ⟨u₂, hu₂⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase u₁).card)
    have hS_erase2 : 1 ≤ ((S.erase u₁).erase u₂).card := by
      rw [Finset.card_erase_of_mem hu₂]; omega
    obtain ⟨u₃, hu₃⟩ := Finset.card_pos.mp (by omega : 0 < ((S.erase u₁).erase u₂).card)
    rw [Finset.mem_erase] at hu₂ hu₃
    rw [Finset.mem_erase] at hu₃
    have h12 : u₁ ≠ u₂ := hu₂.1.symm
    have h13 : u₁ ≠ u₃ := hu₃.2.1.symm
    have h23 : u₂ ≠ u₃ := hu₃.1.symm
    let U : Finset V := {u₁, u₂, u₃}
    have hU_coe : (U : Set V) = ({u₁, u₂, u₃} : Set V) := by simp [U]
    have hU_card : U.card = 3 := by
      simp [U, Finset.card_insert_of_notMem, h12, h13, h23]
    have hU_sub : U ⊆ X ∪ Y := fun v _ ↦ by
      rcases mem_left_or_right_of_univ huniv v with h | h <;> simp [h]
    have hU_split : (X ∩ U).card + (Y ∩ U).card = 3 := by
      have hdisj_int : Disjoint (X ∩ U) (Y ∩ U) :=
        Finset.disjoint_of_subset_left Finset.inter_subset_left
          (Finset.disjoint_of_subset_right Finset.inter_subset_left hdisj)
      rw [← Finset.card_union_of_disjoint hdisj_int,
        ← Finset.union_inter_distrib_right, Finset.inter_eq_right.mpr hU_sub, hU_card]
    have hxU : 1 ≤ (X ∩ U).card := Finset.card_pos.mpr
      ⟨u₁, Finset.mem_inter.mpr ⟨hu₁.2, by simp [U]⟩⟩
    have hle := card_edgeFinset_deleteVerts_le_mul Γstar.graph hdisj huniv hbip
      ({u₁, u₂, u₃} : Set V)
    simp_rw [← hU_coe] at hle
    rw [card_filter_not_mem_finset X U, card_filter_not_mem_finset Y U, hX, hY] at hle
    have hbound : (r - (X ∩ U).card) * (s - (Y ∩ U).card) ≤ (r - 1) * (s - 2) := by
      set a := (X ∩ U).card
      set b := (Y ∩ U).card
      rcases (by omega : a = 1 ∧ b = 2 ∨ a = 2 ∧ b = 1 ∨ a = 3 ∧ b = 0) with
        ⟨ha1, hb2⟩ | ⟨ha2, hb1⟩ | ⟨ha3, hb0⟩
      · rw [ha1, hb2]
      · rw [ha2, hb1]
        zify [show 2 ≤ r by omega, show 1 ≤ r by omega,
          show 2 ≤ s by omega, show 1 ≤ s by omega]
        nlinarith
      · rw [ha3, hb0, Nat.sub_zero]
        zify [show 3 ≤ r by omega, show 1 ≤ r by omega, show 2 ≤ s by omega]
        nlinarith
    have hnat : Nat.card (Γstar.deleteVerts ({u₁, u₂, u₃} : Set V)).graph.edgeSet =
        (Γstar.graph.induce ({u₁, u₂, u₃} : Set V)ᶜ).edgeFinset.card := by
      rw [SignedSimpleGraph.graph_deleteVerts, Nat.card_eq_fintype_card,
        SimpleGraph.card_edgeSet]
    exact ⟨u₁, u₂, u₃, h12, h13, h23,
      (Finset.mem_filter.mp hu₁.1).2, (Finset.mem_filter.mp hu₂.2).2,
      (Finset.mem_filter.mp hu₃.2.2).2, hnat ▸ hle.trans hbound⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hSX
    have hS_sub_Y : S ⊆ Y := fun v hv ↦ by
      rcases mem_left_or_right_of_univ huniv v with hvX | hvY
      · exfalso
        have : v ∈ S ∩ X := Finset.mem_inter.mpr ⟨hv, hvX⟩
        rw [hSX] at this; exact absurd this (Finset.notMem_empty v)
      · exact hvY
    have hno_neg_out : ∀ a b : V, Γstar.IsNegEdge a b → s(a, b) ∈ C.edges := by
      intro a b hneg
      by_contra hout
      obtain ⟨ha0, hb0⟩ := zero_of_isNegEdge_outside_cycle hcls hmax hx_nn hx1 hx_eig
        hC_neg hneg hout
      have haS : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha0⟩
      have hbS : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb0⟩
      rcases hbip.mem_of_adj hneg.adj with ⟨haX, _⟩ | ⟨_, hbX⟩
      · exact absurd (Finset.mem_inter.mpr ⟨haS, haX⟩) (by rw [hSX]; exact Finset.notMem_empty _)
      · exact absurd (Finset.mem_inter.mpr ⟨hbS, hbX⟩) (by rw [hSX]; exact Finset.notMem_empty _)
    obtain ⟨hC_even, hC_ge6⟩ := SignedSimpleGraph.six_le_length_of_bipartite_negC4Free_isNegCycle
      hbip.isBipartite hcls.isNegC4Free hC_neg
    obtain ⟨j, hj, hpair⟩ := exists_sign_neg_pair_on_even_cycle Γstar.sign hC_neg.2 hC_even
    let a₁ := C.getVert (2 * j)
    let y₀ := C.getVert (2 * j + 1)
    let a₂ := C.getVert (2 * j + 2)
    have ha₁X : a₁ ∈ X := (getVert_mem_bipartite_cycle hbip C hv₁X (2 * j) (by omega)).1
      ⟨j, by omega⟩
    have ha₂X : a₂ ∈ X := by
      rcases eq_or_lt_of_le (show 2 * j + 2 ≤ C.length by omega) with hEq | hLt
      · simp only [a₂, hEq, SimpleGraph.Walk.getVert_length]; exact hv₁X
      · exact (getVert_mem_bipartite_cycle hbip C hv₁X (2 * j + 2) (by omega)).1
          ⟨j + 1, by omega⟩
    have ha₁_ne_a₂ : a₁ ≠ a₂ := by
      intro heq
      rcases eq_or_lt_of_le (show 2 * j + 2 ≤ C.length by omega) with hEq | hLt
      · simp only [a₂, hEq, SimpleGraph.Walk.getVert_length] at heq
        have hj0 := (hC_neg.1.getVert_endpoint_iff (by omega)).mp heq
        omega
      · have hinj := hC_neg.1.getVert_injOn' (by change 2 * j ≤ C.length - 1; omega)
          (by change 2 * j + 2 ≤ C.length - 1; omega) heq
        omega
    have hadj₁ : Γstar.graph.Adj a₁ y₀ := C.adj_getVert_succ (by omega)
    have hadj₂ : Γstar.graph.Adj y₀ a₂ := C.adj_getVert_succ (by omega)
    have hno_common : ∀ w : V, w ≠ y₀ → Γstar.graph.Adj a₁ w → Γstar.graph.Adj w a₂ → False := by
      intro w hwy₀ haw hwa₂
      have hs₁_pos : Γstar.edgeSign haw = 1 ∨ s(a₁, w) ∈ C.edges := by
        rcases Γstar.edgeSign_eq_one_or_neg_one haw with h | h
        · exact Or.inl h
        · exact Or.inr (hno_neg_out a₁ w ⟨haw, h⟩)
      have hs₂_pos : Γstar.edgeSign hwa₂ = 1 ∨ s(w, a₂) ∈ C.edges := by
        rcases Γstar.edgeSign_eq_one_or_neg_one hwa₂ with h | h
        · exact Or.inl h
        · exact Or.inr (hno_neg_out w a₂ ⟨hwa₂, h⟩)
      have hnot_supp : w ∉ C.support := by
        intro hwC
        have hchord := SimpleGraph.Walk.isChordless_iff_forall_mem_edges.mp hC_chord
        have hm₁ : s(a₁, w) ∈ C.edges := hchord (C.getVert_mem_support _) hwC haw
        have hm₂ : s(w, a₂) ∈ C.edges := hchord hwC (C.getVert_mem_support _) hwa₂
        have hm₁' : w = C.getVert (2 * j + 1) ∨
            (if 2 * j = 0 then w = C.getVert (C.length - 1) else w = C.getVert (2 * j - 1)) := by
          obtain ⟨i, hi_lt, hi_eq⟩ := (SimpleGraph.Walk.mk_mem_edges_iff_exists C).mp hm₁
          rw [Sym2.eq_iff] at hi_eq
          rcases hi_eq with ⟨hA, hB⟩ | ⟨hA, hB⟩
          · have hi_idx : i = 2 * j :=
              hC_neg.1.getVert_injOn' (by change i ≤ C.length - 1; omega)
                (by change 2 * j ≤ C.length - 1; omega) hA
            subst hi_idx; exact Or.inl hB.symm
          · have hi1_eq : i + 1 = 2 * j ∨ (i + 1 = C.length ∧ 2 * j = 0) := by
              by_cases h0 : i + 1 = C.length
              · rw [h0, SimpleGraph.Walk.getVert_length] at hB
                rcases (hC_neg.1.getVert_endpoint_iff (by omega)).mp hB.symm with h2j0 | h2jl
                · exact Or.inr ⟨h0, h2j0⟩
                · omega
              · exact Or.inl (hC_neg.1.getVert_injOn' (by change i + 1 ≤ C.length - 1; omega)
                  (by change 2 * j ≤ C.length - 1; omega) hB)
            rcases hi1_eq with hi1 | ⟨hi1, h2j0⟩
            · split_ifs with h0
              · omega
              · exact Or.inr (by rw [← hA, show i = 2 * j - 1 by omega])
            · split_ifs
              exact Or.inr (by rw [← hA, show i = C.length - 1 by omega])
        have hm₂' : w = C.getVert (2 * j + 1) ∨
            (if 2 * j + 2 = C.length then w = C.getVert 1 else w = C.getVert (2 * j + 3)) := by
          obtain ⟨i, hi_lt, hi_eq⟩ := (SimpleGraph.Walk.mk_mem_edges_iff_exists C).mp hm₂
          rw [Sym2.eq_iff] at hi_eq
          rcases hi_eq with ⟨hA, hB⟩ | ⟨hA, hB⟩
          · by_cases hlen2 : 2 * j + 2 = C.length
            · by_cases hi1 : i + 1 = C.length
              · exact Or.inl (by rw [← hA, show i = 2 * j + 1 by omega])
              · exfalso
                change C.getVert (i + 1) = C.getVert (2 * j + 2) at hB
                rw [hlen2, SimpleGraph.Walk.getVert_length] at hB
                rcases (hC_neg.1.getVert_endpoint_iff (by omega)).mp hB with hi0 | hil
                · omega
                · exact hi1 hil
            · by_cases hi1 : i + 1 = C.length
              · exfalso
                change C.getVert (i + 1) = C.getVert (2 * j + 2) at hB
                rw [hi1, SimpleGraph.Walk.getVert_length] at hB
                rcases (hC_neg.1.getVert_endpoint_iff (by omega)).mp hB.symm with h0 | hl
                · omega
                · exact hlen2 hl
              · have hi1_eq : i + 1 = 2 * j + 2 := hC_neg.1.getVert_injOn'
                  (by change i + 1 ≤ C.length - 1; omega)
                  (by change 2 * j + 2 ≤ C.length - 1; omega) hB
                exact Or.inl (by rw [← hA, show i = 2 * j + 1 by omega])
          · by_cases hlen2 : 2 * j + 2 = C.length
            · change C.getVert i = C.getVert (2 * j + 2) at hA
              rw [hlen2, SimpleGraph.Walk.getVert_length] at hA
              rcases (hC_neg.1.getVert_endpoint_iff (by omega)).mp hA with hi0 | hil
              · split_ifs
                exact Or.inr (by rw [← hB, hi0])
              · omega
            · have hi_eq : i = 2 * j + 2 := hC_neg.1.getVert_injOn'
                (by change i ≤ C.length - 1; omega)
                (by change 2 * j + 2 ≤ C.length - 1; omega) hA
              split_ifs
              exact Or.inr (by rw [← hB, show i + 1 = 2 * j + 3 by omega])
        rcases hm₁' with h1 | h1 <;> rcases hm₂' with h2 | h2
        · exact hwy₀ h1
        · exact hwy₀ h1
        · exact hwy₀ h2
        · split_ifs at h1 h2 with h2j0 h2j2
          · omega
          · have hlt3 : 2 * j + 3 ≤ C.length - 1 := by rcases hC_even with ⟨m, hm⟩; omega
            have hidx := hC_neg.1.getVert_injOn' (by change C.length - 1 ≤ C.length - 1; omega)
              hlt3 (h1.symm.trans h2)
            omega
          · have hidx := hC_neg.1.getVert_injOn' (by change 2 * j - 1 ≤ C.length - 1; omega)
              (by change 1 ≤ C.length - 1; omega) (h1.symm.trans h2)
            omega
          · have hlt3 : 2 * j + 3 ≤ C.length - 1 := by rcases hC_even with ⟨m, hm⟩; omega
            have hidx := hC_neg.1.getVert_injOn' (by change 2 * j - 1 ≤ C.length - 1; omega)
              hlt3 (h1.symm.trans h2)
            omega
      have hs₁ : Γstar.edgeSign haw = 1 := hs₁_pos.resolve_right fun hm ↦
        hnot_supp (C.snd_mem_support_of_mem_edges hm)
      have hs₂ : Γstar.edgeSign hwa₂ = 1 := hs₂_pos.resolve_right fun hm ↦
        hnot_supp (C.fst_mem_support_of_mem_edges hm)
      have h4 := four_cycle_prod_eq_one_of_isNegC4Free hcls.isNegC4Free
        hadj₁ hadj₂ hwa₂.symm haw.symm ha₁_ne_a₂ hwy₀.symm
      rw [Γstar.edgeSign_symm hwa₂, Γstar.edgeSign_symm haw, hs₁, hs₂,
        SignedSimpleGraph.edgeSign_def, SignedSimpleGraph.edgeSign_def] at h4
      change (Γstar.sign.get (C.getVert (2 * j)) (C.getVert (2 * j + 1)) _ *
        Γstar.sign.get (C.getVert (2 * j + 1)) (C.getVert (2 * j + 2)) _) * 1 * 1 = 1 at h4
      rw [hpair] at h4
      exact absurd h4 (by decide)
    obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hS1 : 2 ≤ (S.erase u₁).card := by rw [Finset.card_erase_of_mem hu₁]; omega
    obtain ⟨u₂, hu₂⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase u₁).card)
    have hS2 : 1 ≤ ((S.erase u₁).erase u₂).card := by rw [Finset.card_erase_of_mem hu₂]; omega
    obtain ⟨u₃, hu₃⟩ := Finset.card_pos.mp (by omega : 0 < ((S.erase u₁).erase u₂).card)
    rw [Finset.mem_erase] at hu₂ hu₃
    rw [Finset.mem_erase] at hu₃
    have h12 : u₁ ≠ u₂ := hu₂.1.symm
    have h13 : u₁ ≠ u₃ := hu₃.2.1.symm
    have h23 : u₂ ≠ u₃ := hu₃.1.symm
    let U : Finset V := {u₁, u₂, u₃}
    have hU_sub_Y : U ⊆ Y := fun v hv ↦ by
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact hS_sub_Y hu₁
      · exact hS_sub_Y hu₂.2
      · exact hS_sub_Y hu₃.2.2
    have hU_card : U.card = 3 := by simp [U, Finset.card_insert_of_notMem, h12, h13, h23]
    have hU_coe : (U : Set V) = ({u₁, u₂, u₃} : Set V) := by simp [U]
    have hY_rem : (Y.filter (· ∉ (U : Set V))).card = s - 3 := by
      rw [card_filter_not_mem_finset Y U, Finset.inter_eq_right.mpr hU_sub_Y, hY, hU_card]
    have hX_rem : X.filter (· ∉ (U : Set V)) = X := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_coe, and_iff_left_iff_imp]
      intro hvX hvU
      exact Finset.disjoint_left.mp hdisj hvX (hU_sub_Y hvU)
    have hsum_eq := card_edgeFinset_deleteVerts_eq_sum_bipartite Γstar.graph hdisj huniv hbip
      ({u₁, u₂, u₃} : Set V)
    simp_rw [← hU_coe, hX_rem] at hsum_eq
    let f : V → ℕ := fun v ↦ (Y.filter (fun w ↦ w ∉ (U : Set V) ∧ Γstar.graph.Adj v w)).card
    have hf_le : ∀ v : V, f v ≤ s - 3 := fun v ↦ by
      dsimp only [f]
      rw [← hY_rem]
      exact Finset.card_le_card fun w hw ↦ by
        simp only [Finset.mem_filter] at hw ⊢; exact ⟨hw.1, hw.2.1⟩
    have hf_pair : f a₁ + f a₂ ≤ s - 2 := by
      let A₁ := Y.filter (fun w ↦ w ∉ (U : Set V) ∧ Γstar.graph.Adj a₁ w)
      let A₂ := Y.filter (fun w ↦ w ∉ (U : Set V) ∧ Γstar.graph.Adj a₂ w)
      have hinter : A₁ ∩ A₂ ⊆ {y₀} := fun w hw ↦ by
        rw [Finset.mem_inter] at hw
        simp only [A₁, A₂, Finset.mem_filter] at hw
        rw [Finset.mem_singleton]
        by_contra hne
        exact hno_common w hne hw.1.2.2 hw.2.2.2.symm
      have hunion_sub : A₁ ∪ A₂ ⊆ Y.filter (· ∉ (U : Set V)) := fun w hw ↦ by
        simp only [A₁, A₂, Finset.mem_union, Finset.mem_filter] at hw ⊢
        rcases hw with h | h <;> exact ⟨h.1, h.2.1⟩
      have hcard_union : (A₁ ∪ A₂).card ≤ s - 3 := by
        rw [← hY_rem]; exact Finset.card_le_card hunion_sub
      have hcard_inter : (A₁ ∩ A₂).card ≤ 1 :=
        (Finset.card_le_card hinter).trans (by simp)
      have hadd := Finset.card_union_add_card_inter A₁ A₂
      have hc₁ : f a₁ = A₁.card := rfl
      have hc₂ : f a₂ = A₂.card := rfl
      omega
    have hsum_split :
        ∑ v ∈ X, f v = f a₁ + f a₂ + ∑ v ∈ (X.erase a₁).erase a₂, f v := by
      rw [← Finset.add_sum_erase X f ha₁X,
        ← Finset.add_sum_erase (X.erase a₁) f (Finset.mem_erase.mpr ⟨ha₁_ne_a₂.symm, ha₂X⟩)]
      ring
    have hrest_le : ∑ v ∈ (X.erase a₁).erase a₂, f v ≤ (r - 2) * (s - 3) := by
      calc
        ∑ v ∈ (X.erase a₁).erase a₂, f v
            ≤ ∑ _v ∈ (X.erase a₁).erase a₂, (s - 3) :=
              Finset.sum_le_sum fun v _ ↦ hf_le v
        _ = ((X.erase a₁).erase a₂).card * (s - 3) := by rw [Finset.sum_const, smul_eq_mul]
        _ = (r - 2) * (s - 3) := by
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha₁_ne_a₂.symm, ha₂X⟩),
                Finset.card_erase_of_mem ha₁X, hX]
              simp only [Nat.sub_sub]
    have htotal : (Γstar.graph.induce ({u₁, u₂, u₃} : Set V)ᶜ).edgeFinset.card ≤
        (s - 2) + (r - 2) * (s - 3) := by
      rw [hsum_eq]; change ∑ v ∈ X, f v ≤ _; rw [hsum_split]; omega
    have hcmp : (s - 2) + (r - 2) * (s - 3) ≤ (r - 1) * (s - 2) := by
      zify [show 2 ≤ r by omega, show 1 ≤ r by omega, show 3 ≤ s by omega, show 2 ≤ s by omega]
      nlinarith
    have hnat : Nat.card (Γstar.deleteVerts ({u₁, u₂, u₃} : Set V)).graph.edgeSet =
        (Γstar.graph.induce ({u₁, u₂, u₃} : Set V)ᶜ).edgeFinset.card := by
      rw [SignedSimpleGraph.graph_deleteVerts, Nat.card_eq_fintype_card,
        SimpleGraph.card_edgeSet]
    exact ⟨u₁, u₂, u₃, h12, h13, h23,
      (Finset.mem_filter.mp hu₁).2, (Finset.mem_filter.mp hu₂.2).2,
      (Finset.mem_filter.mp hu₃.2.2).2, hnat ▸ htotal.trans hcmp⟩

/-- At most two vertices have zero entry in any nonnegative unit eigenvector `x` of a
maximizer `Γstar`. -/
theorem ncard_zero_le_two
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
    Set.ncard {v : V | x v = 0} ≤ 2 := by
  classical
  have hr : 3 ≤ r := hcls.three_le_left
  by_contra hgt
  have hge3 : 3 ≤ Set.ncard {v : V | x v = 0} := by omega
  obtain ⟨u₁, u₂, u₃, -, -, -, hx1_0, hx2_0, hx3_0, hle_edges⟩ :=
    exists_three_zero_verts_edge_bound hrs hs4 hcls hmax hdisj huniv hX hY hbip
      hx_nn hx1 hx_eig hv₁X hC_neg hC_chord hge3
  have hU : ∀ v ∈ ({u₁, u₂, u₃} : Set V), x v = 0 := by
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  have hnosal := SignedSimpleGraph.index_le_sqrt_card_edgeFinset_deleteVerts_of_eq_zero
    hx1 hx_eig ({u₁, u₂, u₃} : Set V) hU hbip.isBipartite
  have hcard_eq : (Γstar.deleteVerts ({u₁, u₂, u₃} : Set V)).graph.edgeFinset.card =
      Nat.card (Γstar.deleteVerts ({u₁, u₂, u₃} : Set V)).graph.edgeSet :=
    SimpleGraph.card_edgeSet.symm.trans Nat.card_eq_fintype_card.symm
  have hle_real : ((Γstar.deleteVerts ({u₁, u₂, u₃} : Set V)).graph.edgeFinset.card : ℝ) ≤
      ((r : ℝ) - 1) * ((s : ℝ) - 2) := by
    have hnat : ((Γstar.deleteVerts ({u₁, u₂, u₃} : Set V)).graph.edgeFinset.card : ℝ) ≤
        (((r - 1) * (s - 2) : ℕ) : ℝ) := by
      exact_mod_cast hcard_eq.symm ▸ hle_edges
    have hr1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    have hs2 : ((s - 2 : ℕ) : ℝ) = (s : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [Nat.cast_mul, hr1, hs2] at hnat
    exact hnat
  have hlt := sqrt_lt_index_of_max hr hs4 hcls hmax
  linarith [hnosal.trans (Real.sqrt_le_sqrt hle_real)]

/-- Any three zero entries of the nonnegative unit eigenvector `x` of `Γstar` must include two
equal vertices. -/
theorem eq_or_eq_of_three_zero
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
    {a b c : V} (ha : x a = 0) (hb : x b = 0) (hc : x c = 0) :
    a = b ∨ a = c ∨ b = c := by
  by_contra hne
  push Not at hne
  have hle2 := ncard_zero_le_two hrs hs4 hcls hmax hdisj huniv hX hY hbip
    hx_nn hx1 hx_eig hv₁X hC_neg hC_chord
  have hsub : ({a, b, c} : Set V) ⊆ {v : V | x v = 0} := by
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  have h3 : ({a, b, c} : Set V).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hne.1, hne.2.1]), Set.ncard_pair hne.2.2]
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  omega

/-- There is at most one negative edge of `Γstar` lying outside the negative cycle `C`. -/
theorem at_most_one_negEdge_outside_cycle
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
    {a₁ b₁ a₂ b₂ : V}
    (hneg₁ : Γstar.IsNegEdge a₁ b₁) (hout₁ : s(a₁, b₁) ∉ C.edges)
    (hneg₂ : Γstar.IsNegEdge a₂ b₂) (hout₂ : s(a₂, b₂) ∉ C.edges) :
    s(a₁, b₁) = s(a₂, b₂) := by
  obtain ⟨ha₁, hb₁⟩ := zero_of_isNegEdge_outside_cycle hcls hmax hx_nn hx1 hx_eig hC_neg
    hneg₁ hout₁
  obtain ⟨ha₂, hb₂⟩ := zero_of_isNegEdge_outside_cycle hcls hmax hx_nn hx1 hx_eig hC_neg
    hneg₂ hout₂
  have h1 := Γstar.graph.ne_of_adj hneg₁.adj
  have h2 := Γstar.graph.ne_of_adj hneg₂.adj
  have ha₂_eq := eq_or_eq_of_three_zero hrs hs4 hcls hmax hdisj huniv hX hY hbip
    hx_nn hx1 hx_eig hv₁X hC_neg hC_chord ha₁ hb₁ ha₂
  have hb₂_eq := eq_or_eq_of_three_zero hrs hs4 hcls hmax hdisj huniv hX hY hbip
    hx_nn hx1 hx_eig hv₁X hC_neg hC_chord ha₁ hb₁ hb₂
  have hset : ({a₂, b₂} : Set V) ⊆ ({a₁, b₁} : Set V) := fun z hz ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
    rcases hz with rfl | rfl
    · rcases ha₂_eq with h | h | h
      · exact absurd h h1
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    · rcases hb₂_eq with h | h | h
      · exact absurd h h1
      · exact Or.inl h.symm
      · exact Or.inr h.symm
  have hpair_eq : ({a₂, b₂} : Set V) = ({a₁, b₁} : Set V) := by
    have hcard_le : ({a₂, b₂} : Set V).ncard = ({a₁, b₁} : Set V).ncard := by
      rw [Set.ncard_pair h2, Set.ncard_pair h1]
    exact Set.eq_of_subset_of_ncard_le hset hcard_le.ge (Set.toFinite _)
  have hmem_a : a₁ ∈ ({a₂, b₂} : Set V) := hpair_eq ▸ by simp
  have hmem_b : b₁ ∈ ({a₂, b₂} : Set V) := hpair_eq ▸ by simp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem_a hmem_b
  rcases hmem_a with rfl | rfl <;> rcases hmem_b with h | h
  · exact absurd rfl (h ▸ h1)
  · rw [h]
  · rw [h, Sym2.eq_swap]
  · exact absurd rfl (h ▸ h1)

private lemma walk_in_addPosEdge_bridge_edges {W : Type*} {G : SimpleGraph W} {u z : W}
    {a b : W} (c : (G ⊔ SimpleGraph.fromEdgeSet {s(u, z)}).Walk a b)
    (hno : s(u, z) ∉ c.edges) :
    ∃ c' : G.Walk a b, c'.edges = c.edges ∧ c'.support = c.support := by
  induction c with
  | nil => exact ⟨.nil, rfl, rfl⟩
  | @cons x y w hxy q ih =>
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hno
    have hxyG : G.Adj x y := by
      rcases hxy with h | h
      · exact h
      · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at h
        exact absurd h.1.symm hno.1
    obtain ⟨q', hq'e, hq's⟩ := ih hno.2
    exact ⟨.cons hxyG q', by simp [hq'e], by simp [hq's]⟩

private lemma cycle_avoids_bridge_of_not_reachable {W : Type*} {G : SimpleGraph W} {u z : W}
    (hnr : ¬ G.Reachable u z) {v : W} {c : (G ⊔ SimpleGraph.fromEdgeSet {s(u, z)}).Walk v v}
    (hc : c.IsCycle) : s(u, z) ∉ c.edges := by
  classical
  intro hmem
  have huz : (G ⊔ SimpleGraph.fromEdgeSet {s(u, z)}).Adj u z :=
    Or.inr ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨rfl, fun h ↦ hnr (h ▸ .rfl)⟩)
  obtain ⟨p, hp_cyc, _, _⟩ := rotate_cycle_to_edge_head hc huz hmem
  have hnot_uz : s(u, z) ∉ p.edges := ((SimpleGraph.Walk.cons_isCycle_iff p huz).mp hp_cyc).2
  obtain ⟨pG, -, -⟩ := walk_in_addPosEdge_bridge_edges p hnot_uz
  exact hnr ⟨pG.reverse⟩

/-- The underlying graph of a maximizer `Γstar` in `InExtremalClass r s` is connected. -/
theorem connected_of_maximizer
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
    Γstar.graph.Connected := by
  classical
  have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx1
  obtain ⟨_, hC_ge6⟩ := SignedSimpleGraph.six_le_length_of_bipartite_negC4Free_isNegCycle
    hbip.isBipartite hcls.isNegC4Free hC_neg
  have h02 : C.getVert 0 ≠ C.getVert 2 := fun h ↦ by
    have := hC_neg.1.getVert_injOn' (by change 0 ≤ C.length - 1; omega)
      (by change 2 ≤ C.length - 1; omega) h
    omega
  have h04 : C.getVert 0 ≠ C.getVert 4 := fun h ↦ by
    have := hC_neg.1.getVert_injOn' (by change 0 ≤ C.length - 1; omega)
      (by change 4 ≤ C.length - 1; omega) h
    omega
  have h24 : C.getVert 2 ≠ C.getVert 4 := fun h ↦ by
    have := hC_neg.1.getVert_injOn' (by change 2 ≤ C.length - 1; omega)
      (by change 4 ≤ C.length - 1; omega) h
    omega
  have h13 : C.getVert 1 ≠ C.getVert 3 := fun h ↦ by
    have := hC_neg.1.getVert_injOn' (by change 1 ≤ C.length - 1; omega)
      (by change 3 ≤ C.length - 1; omega) h
    omega
  have h15 : C.getVert 1 ≠ C.getVert 5 := fun h ↦ by
    have := hC_neg.1.getVert_injOn' (by change 1 ≤ C.length - 1; omega)
      (by change 5 ≤ C.length - 1; omega) h
    omega
  have h35 : C.getVert 3 ≠ C.getVert 5 := fun h ↦ by
    have := hC_neg.1.getVert_injOn' (by change 3 ≤ C.length - 1; omega)
      (by change 5 ≤ C.length - 1; omega) h
    omega
  have ex_uX : ∃ uX ∈ C.support, uX ∈ X ∧ 0 < x uX := by
    by_contra hnone; push Not at hnone
    have h0_0 : x (C.getVert 0) = 0 := le_antisymm
      (hnone _ (C.getVert_mem_support 0) (by simp [hv₁X])) (hx_nn _)
    have h2_0 : x (C.getVert 2) = 0 := le_antisymm
      (hnone _ (C.getVert_mem_support 2) ((getVert_mem_bipartite_cycle hbip C hv₁X 2
        (by omega)).1 ⟨1, rfl⟩)) (hx_nn _)
    have h4_0 : x (C.getVert 4) = 0 := le_antisymm
      (hnone _ (C.getVert_mem_support 4) ((getVert_mem_bipartite_cycle hbip C hv₁X 4
        (by omega)).1 ⟨2, rfl⟩)) (hx_nn _)
    rcases eq_or_eq_of_three_zero hrs hs4 hcls hmax hdisj huniv hX hY hbip
      hx_nn hx1 hx_eig hv₁X hC_neg hC_chord h0_0 h2_0 h4_0 with h | h | h
    · exact h02 h
    · exact h04 h
    · exact h24 h
  have ex_uY : ∃ uY ∈ C.support, uY ∈ Y ∧ 0 < x uY := by
    by_contra hnone; push Not at hnone
    have h1_0 : x (C.getVert 1) = 0 := le_antisymm
      (hnone _ (C.getVert_mem_support 1) ((getVert_mem_bipartite_cycle hbip C hv₁X 1
        (by omega)).2 ⟨0, rfl⟩)) (hx_nn _)
    have h3_0 : x (C.getVert 3) = 0 := le_antisymm
      (hnone _ (C.getVert_mem_support 3) ((getVert_mem_bipartite_cycle hbip C hv₁X 3
        (by omega)).2 ⟨1, rfl⟩)) (hx_nn _)
    have h5_0 : x (C.getVert 5) = 0 := le_antisymm
      (hnone _ (C.getVert_mem_support 5) ((getVert_mem_bipartite_cycle hbip C hv₁X 5
        (by omega)).2 ⟨2, rfl⟩)) (hx_nn _)
    rcases eq_or_eq_of_three_zero hrs hs4 hcls hmax hdisj huniv hX hY hbip
      hx_nn hx1 hx_eig hv₁X hC_neg hC_chord h1_0 h3_0 h5_0 with h | h | h
    · exact h13 h
    · exact h15 h
    · exact h35 h
  obtain ⟨uX, huX_supp, huX_X, huX_pos⟩ := ex_uX
  obtain ⟨uY, huY_supp, huY_Y, huY_pos⟩ := ex_uY
  have hconn_helper : ∀ {u z : V}, 0 < x u →
      ((u ∈ X ∧ z ∈ Y) ∨ (u ∈ Y ∧ z ∈ X)) → Γstar.graph.Reachable u z := by
    intro u z hu_pos hpart
    by_contra hnr
    have hne : u ≠ z := fun h ↦ hnr (h ▸ .rfl)
    have hnadj : ¬ Γstar.graph.Adj u z := fun hadj ↦ hnr hadj.reachable
    let Γ' := Γstar.addPosEdge u z
    have hbip' : Γ'.HasBipartiteSizes r s := by
      rcases hpart with ⟨huX, hzY⟩ | ⟨huY, hzX⟩
      · exact hasBipartiteSizes_addPosEdge hdisj huniv hX hY hbip huX hzY
      · exact (hasBipartiteSizes_addPosEdge hdisj.symm
          (Set.union_comm (Y : Set V) (X : Set V) ▸ huniv) hY hX hbip.symm huY hzX).symm
    have hunb' : Γ'.IsUnbalanced := by
      let C' := C.mapLe (le_sup_left : Γstar.graph ≤ Γ'.graph)
      have hsign' : C'.sign Γ'.sign = -1 :=
        (walk_sign_addPosEdge Γstar u z C).trans hC_neg.2
      exact isUnbalanced_of_closedWalk_neg C' hsign'
    have hc4' : Γ'.IsNegC4Free := by
      intro ⟨w, c, ⟨hc_cyc, hc_sign⟩, hlen⟩
      change (Γstar.graph ⊔ SimpleGraph.fromEdgeSet {s(u, z)}).Walk w w at c
      have hno := cycle_avoids_bridge_of_not_reachable hnr hc_cyc
      obtain ⟨cG, hcG_edges, hcG_supp⟩ := walk_in_addPosEdge_bridge_edges c hno
      have hcG_cyc : cG.IsCycle := by
        rw [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def, hcG_edges, hcG_supp]
        refine ⟨hc_cyc.edges_nodup, ?_, hc_cyc.support_nodup⟩
        intro hnil
        have he : c.edges = [] := hcG_edges.symm.trans (by simp [hnil])
        exact hc_cyc.ne_nil ((SimpleGraph.Walk.eq_nil_iff_nil).mpr
          (SimpleGraph.Walk.edges_eq_nil.mp he))
      have hsignG : cG.sign Γstar.sign = -1 := by
        have hmap := walk_sign_addPosEdge Γstar u z cG
        have hsupp_eq :
            (cG.mapLe (le_sup_left : Γstar.graph ≤ Γ'.graph)).support = c.support := by
          rw [SimpleGraph.Walk.support_mapLe_eq_support]; exact hcG_supp
        have heq_w : cG.mapLe (le_sup_left : Γstar.graph ≤ Γ'.graph) = c :=
          SimpleGraph.Walk.ext_support hsupp_eq
        rw [heq_w] at hmap
        exact hmap.symm.trans hc_sign
      have hlenG : cG.length = 4 := by
        have hlen_edges := congrArg List.length hcG_edges
        rw [SimpleGraph.Walk.length_edges, SimpleGraph.Walk.length_edges] at hlen_edges
        exact hlen_edges.trans hlen
      exact hcls.isNegC4Free ⟨w, cG, ⟨hcG_cyc, hsignG⟩, hlenG⟩
    have hlt := SignedSimpleGraph.index_lt_addPosEdge hx_ne hx_eig
      (mul_nonneg (hx_nn u) (hx_nn z)) (Or.inl hu_pos.ne') hne hnadj
    have hle := hmax Γ' ⟨hunb', hbip', hc4'⟩
    linarith
  have hreach_C : ∀ w ∈ C.support, Γstar.graph.Reachable v₁ w := fun w hw ↦
    ⟨C.takeUntil w hw⟩
  have hpre : Γstar.graph.Preconnected := by
    intro a b
    have ha : Γstar.graph.Reachable v₁ a := by
      rcases mem_left_or_right_of_univ huniv a with haX | haY
      · exact (hreach_C uY huY_supp).trans (hconn_helper huY_pos (Or.inr ⟨huY_Y, haX⟩))
      · exact (hreach_C uX huX_supp).trans (hconn_helper huX_pos (Or.inl ⟨huX_X, haY⟩))
    have hb : Γstar.graph.Reachable v₁ b := by
      rcases mem_left_or_right_of_univ huniv b with hbX | hbY
      · exact (hreach_C uY huY_supp).trans (hconn_helper huY_pos (Or.inr ⟨huY_Y, hbX⟩))
      · exact (hreach_C uX huX_supp).trans (hconn_helper huX_pos (Or.inl ⟨huX_X, hbY⟩))
    exact ha.symm.trans hb
  let _ : Nonempty V := ⟨v₁⟩
  exact ⟨hpre⟩

end Claims1to5

end Papers.arxiv_2604_14673
