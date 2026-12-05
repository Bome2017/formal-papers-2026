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

public import Papers.arxiv_2604_14673.UniqueNegEdge

/-!
# Walk Slicing and Edge-Swap Perturbation Helpers for Claim 3.8

Auxiliary walk-slicing, edge-swap Rayleigh rigidity, negative-$C_4$-freedom preservation, and
shorter-cycle contradiction lemmas supporting Claim 3.8 of `arXiv:2604.14673`
under standard Lean axioms.

## Main declarations

* `walkSlice` and slicing invariants (`walkSlice_length`, `walkSlice_support_subset`,
  `walkSlice_edges_subset`, `walkSlice_isPath`, `walkSlice_not_mem_zero`).
* `contra_swapEdge_of_inExtremalClass`, `exists_neg_pos_pos_of_not_isNegC4Free_addPosEdge`,
  `isNegC4Free_deleteEdge_addPosEdge_unique`, `contra_c4_unique_edge`.
* `case1_short_cycle_b_back`, `case1_short_cycle_b_fwd`.

## Source correspondence

Supports the proof of Claim 3.8 (`\label{non}`, lines 770–867) in
`signedbi-8.tex`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2604_14673

section WalkHelpers

/-- Subwalk of `p` from vertex index `i` to vertex index `j` (`i ≤ j`). -/
@[expose] noncomputable def walkSlice {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (i j : ℕ) (hij : i ≤ j) : G.Walk (p.getVert i) (p.getVert j) :=
  ((p.drop i).take (j - i)).copy rfl
    (by rw [SimpleGraph.Walk.drop_getVert, Nat.add_sub_cancel' hij])

/-- Length of `walkSlice p i j` when `j ≤ p.length`. -/
lemma walkSlice_length {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (i j : ℕ) (hij : i ≤ j) (hj : j ≤ p.length) :
    (walkSlice p i j hij).length = j - i := by
  rw [walkSlice, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.take_length,
    SimpleGraph.Walk.drop_length]
  omega

/-- Vertex support of `walkSlice p i j` is contained in `p.support`. -/
lemma walkSlice_support_subset {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (i j : ℕ) (hij : i ≤ j) : (walkSlice p i j hij).support ⊆ p.support := by
  intro x hx
  rw [walkSlice, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_take,
    SimpleGraph.Walk.drop_support_eq_support_drop_min] at hx
  exact List.mem_of_mem_drop (List.mem_of_mem_take hx)

/-- Edge list of `walkSlice p i j` is contained in `p.edges`. -/
lemma walkSlice_edges_subset {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (i j : ℕ) (hij : i ≤ j) : (walkSlice p i j hij).edges ⊆ p.edges := by
  intro e he
  rw [walkSlice, SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_take,
    SimpleGraph.Walk.edges_drop] at he
  exact List.mem_of_mem_drop (List.mem_of_mem_take he)

/-- Every slice of a simple path is a path. -/
lemma walkSlice_isPath {V : Type*} {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) (i j : ℕ) (hij : i ≤ j) : (walkSlice p i j hij).IsPath := by
  rw [walkSlice, SimpleGraph.Walk.isPath_copy]
  exact (hp.drop i).take (j - i)

/-- The starting vertex `p.getVert 0` is outside `walkSlice p i j` when `1 ≤ i`. -/
lemma walkSlice_not_mem_zero {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ p.length) :
    p.getVert 0 ∉ (walkSlice p i j hij).support := by
  intro hm
  obtain ⟨k, hvk, hk⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hm
  have hk_len : k ≤ j - i := (walkSlice_length p i j hij hj) ▸ hk
  have hget : (walkSlice p i j hij).getVert k = p.getVert (i + k) := by
    rw [walkSlice, SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.take_getVert,
      SimpleGraph.Walk.drop_getVert, Nat.min_eq_right hk_len]
  rw [hget] at hvk
  have hik : i + k ≤ p.length := by
    calc i + k ≤ i + (j - i) := Nat.add_le_add_left hk_len i
      _ = j := Nat.add_sub_cancel' hij
      _ ≤ p.length := hj
  have hinj := hp.getVert_injOn (Nat.zero_le p.length) hik hvk.symm
  omega

/-- Preserving walk signs under graph inclusion when edge signs agree. -/
lemma walk_sign_mapLe {V : Type*} {Γ Γ' : SignedSimpleGraph V} (hG : Γ.graph ≤ Γ'.graph)
    (hS : ∀ ⦃a b : V⦄ (h : Γ.graph.Adj a b), Γ.edgeSign h = Γ'.edgeSign (hG h)) :
    ∀ {u v : V} (w : Γ.graph.Walk u v), (w.mapLe hG).sign Γ'.sign = w.sign Γ.sign
  | _, _, .nil => rfl
  | _, _, .cons hadj q => by
    rw [SimpleGraph.Walk.mapLe, SimpleGraph.Walk.map_cons, SimpleGraph.Walk.sign_cons,
      SimpleGraph.Walk.sign_cons, walk_sign_mapLe hG hS q]
    change Γ'.edgeSign (hG hadj) * _ = Γ.edgeSign hadj * q.sign Γ.sign
    rw [← hS hadj]

/-- Walk sign is preserved when removing a single unused edge `s(a, b)`. -/
lemma walk_sign_toDeleteEdge {V : Type*} (Γ : SignedSimpleGraph V) (a b : V)
    {u v : V} (w : Γ.graph.Walk u v) (hw : s(a, b) ∉ w.edges) :
    (w.toDeleteEdge s(a, b) hw).sign (Γ.deleteEdge a b).sign = w.sign Γ.sign := by
  have h1 := walk_sign_mapLe (Γ := Γ.deleteEdge a b) (Γ' := Γ) (Γ.graph.deleteEdges_le {s(a, b)})
    (fun _ _ _ ↦ rfl) (w.toDeleteEdge s(a, b) hw)
  change ((w.toDeleteEdge s(a, b) hw).mapLe _).sign Γ.sign = _ at h1
  rw [SimpleGraph.Walk.mapLe_toDeleteEdges_eq] at h1
  exact h1.symm

/-- Walk sign is preserved under positive-edge addition `addPosEdge`. -/
lemma walk_sign_addPosEdge {V : Type*} (Γ : SignedSimpleGraph V) (a b : V)
    {u v : V} (w : Γ.graph.Walk u v) :
    (w.mapLe (le_sup_left : Γ.graph ≤ (Γ.addPosEdge a b).graph)).sign
      (Γ.addPosEdge a b).sign = w.sign Γ.sign := by
  refine walk_sign_mapLe (Γ := Γ) (Γ' := Γ.addPosEdge a b) le_sup_left (fun x y h ↦ ?_) w
  exact (SignedSimpleGraph.edgeSign_addPosEdges_of_adj Γ {s(a, b)} h
    ((le_sup_left : Γ.graph ≤ (Γ.addPosEdge a b).graph) h)).symm

/-- A walk containing no negative edge has sign `1`. -/
lemma walk_sign_eq_one_of_not_isNegEdge {V : Type*} {Γ : SignedSimpleGraph V} :
    ∀ {u v : V} (w : Γ.graph.Walk u v), (∀ x y : V, Γ.IsNegEdge x y → s(x, y) ∉ w.edges) →
      w.sign Γ.sign = 1
  | _, _, .nil, _ => rfl
  | x, _, .cons hadj q, hno => by
      rw [SimpleGraph.Walk.sign_cons, ← SignedSimpleGraph.edgeSign_def]
      have hpos : Γ.edgeSign hadj = 1 := by
        rcases Γ.edgeSign_eq_one_or_neg_one hadj with h1 | h1
        · exact h1
        · exact absurd (by simp : s(x, _) ∈ (SimpleGraph.Walk.cons hadj q).edges)
            (hno x _ ⟨hadj, h1⟩)
      have hq : q.sign Γ.sign = 1 := walk_sign_eq_one_of_not_isNegEdge q fun a b hn hm ↦
        hno a b hn (by simp [hm])
      rw [hpos, hq, one_mul]

/-- A closed walk with sign `-1` implies `Γ.IsUnbalanced`. -/
lemma isUnbalanced_of_closedWalk_neg {V : Type*} {Γ : SignedSimpleGraph V} {u : V}
    (w : Γ.graph.Walk u u) (hw : w.sign Γ.sign = -1) : Γ.IsUnbalanced := by
  rw [SignedSimpleGraph.isUnbalanced_iff_not_isBalanced]
  intro hbal
  have h1 := hbal.closedWalk_sign_eq_one w
  rw [h1] at hw
  exact absurd hw (by decide)

/-- Deleting any edge set preserves `HasBipartiteSizes`. -/
lemma hasBipartiteSizes_deleteEdges {V : Type*} {Γ : SignedSimpleGraph V} {r s : ℕ}
    (h : Γ.HasBipartiteSizes r s) (E' : Set (Sym2 V)) :
    (Γ.deleteEdges E').HasBipartiteSizes r s := by
  obtain ⟨X, Y, hdisj, huniv, hX, hY, hbip⟩ := h
  exact ⟨X, Y, hdisj, huniv, hX, hY,
    ⟨hbip.disjoint, fun _ _ hadj ↦ hbip.mem_of_adj (Γ.graph.deleteEdges_le E' hadj)⟩⟩

/-- Deleting any edge set preserves `IsNegC4Free`. -/
lemma isNegC4Free_deleteEdges {V : Type*} {Γ : SignedSimpleGraph V} (h : Γ.IsNegC4Free)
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

/-- Adding a positive edge between `X` and `Y` preserves `HasBipartiteSizes r s`. -/
lemma hasBipartiteSizes_addPosEdge {V : Type*} {Γ : SignedSimpleGraph V} {r s : ℕ}
    {X Y : Finset V} (hdisj : Disjoint X Y)
    (huniv : (X : Set V) ∪ (Y : Set V) = Set.univ)
    (hX : X.card = r) (hY : Y.card = s)
    (hbip : Γ.graph.IsBipartiteWith (X : Set V) (Y : Set V))
    {a b : V} (ha : a ∈ X) (hb : b ∈ Y) :
    (Γ.addPosEdge a b).HasBipartiteSizes r s := by
  refine ⟨X, Y, hdisj, huniv, hX, hY, ⟨hbip.disjoint, fun u v hadj ↦ ?_⟩⟩
  rcases hadj with hadj | hadj
  · exact hbip.mem_of_adj hadj
  · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hadj
    rcases hadj.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨hb, ha⟩

/-- Deleting `(d₁, d₂)` and adding `(a, b)` between `X` and `Y` preserves `HasBipartiteSizes`. -/
lemma hasBipartiteSizes_deleteEdge_addPosEdge {V : Type*} {Γ : SignedSimpleGraph V}
    {r s : ℕ} {X Y : Finset V} (hdisj : Disjoint X Y)
    (huniv : (X : Set V) ∪ (Y : Set V) = Set.univ)
    (hX : X.card = r) (hY : Y.card = s)
    (hbip : Γ.graph.IsBipartiteWith (X : Set V) (Y : Set V))
    (d₁ d₂ : V) {a b : V} (ha : a ∈ X) (hb : b ∈ Y) :
    ((Γ.deleteEdge d₁ d₂).addPosEdge a b).HasBipartiteSizes r s :=
  hasBipartiteSizes_addPosEdge hdisj huniv hX hY
    ⟨hbip.disjoint, fun _ _ hadj ↦ hbip.mem_of_adj (Γ.graph.deleteEdges_le {s(d₁, d₂)} hadj)⟩
    ha hb

/-- Appending a single negative edge `w ~ u` to a shorter all-positive path `q` contradicts
cycle length minimality `hmin`. -/
lemma contra_shorter_negCycle_append_edge {V : Type*} {Γ : SignedSimpleGraph V}
    {u w : V} {len : ℕ} {q : Γ.graph.Walk u w} (hq : q.IsPath) (hq_len : q.length + 1 < len)
    (hmin : ∀ ⦃z : V⦄ (C' : Γ.graph.Walk z z), Γ.IsNegCycle C' → len ≤ C'.length)
    (hadj : Γ.graph.Adj w u) (hneg : Γ.IsNegEdge w u)
    (hq_pos : ∀ x y : V, Γ.IsNegEdge x y → s(x, y) ∉ q.edges) : False := by
  let c : Γ.graph.Walk w w := .cons hadj q
  have hc_cyc : c.IsCycle :=
    (SimpleGraph.Walk.cons_isCycle_iff q hadj).mpr ⟨hq, fun he ↦ hq_pos w u hneg he⟩
  have hc_sign : c.sign Γ.sign = -1 := by
    rw [SimpleGraph.Walk.sign_cons, ← SignedSimpleGraph.edgeSign_def, hneg.edgeSign_eq,
      walk_sign_eq_one_of_not_isNegEdge q hq_pos, mul_one]
  have hle := hmin c ⟨hc_cyc, hc_sign⟩
  change len ≤ q.length + 1 at hle
  omega

/-- Removing an edge off a negative cycle `c` and adding a positive edge preserves
unbalancedness. -/
lemma isUnbalanced_deleteEdge_addPosEdge_of_walk {V : Type*} {Γ : SignedSimpleGraph V}
    {a b u v w₀ : V} {c : Γ.graph.Walk w₀ w₀} (hc : Γ.IsNegCycle c)
    (hout : s(a, b) ∉ c.edges) :
    ((Γ.deleteEdge a b).addPosEdge u v).IsUnbalanced := by
  let c₁ := c.toDeleteEdge s(a, b) hout
  have hs := (walk_sign_addPosEdge (Γ.deleteEdge a b) u v c₁).trans
    ((walk_sign_toDeleteEdge Γ a b c hout).trans hc.2)
  exact isUnbalanced_of_closedWalk_neg _ hs

/-- Adding any positive edge preserves unbalancedness if a negative cycle `c` exists. -/
lemma isUnbalanced_addPosEdge_of_walk {V : Type*} {Γ : SignedSimpleGraph V}
    {u v w₀ : V} {c : Γ.graph.Walk w₀ w₀} (hc : Γ.IsNegCycle c) :
    (Γ.addPosEdge u v).IsUnbalanced := by
  have hs := (walk_sign_addPosEdge Γ u v c).trans hc.2
  exact isUnbalanced_of_closedWalk_neg _ hs

/-- Rayleigh rigidity contradiction for swapping a negative edge `a ~ b` (with `x a = x b = 0`)
for a positive edge `u ~ b` (`0 < x u`) inside `InExtremalClass r s`. -/
lemma contra_swapEdge_of_inExtremalClass {V : Type*} [Fintype V]
    {Γstar : SignedSimpleGraph V} {r s : ℕ}
    (hmax : ∀ Γ' : SignedSimpleGraph V, Γ'.InExtremalClass r s → Γ'.index ≤ Γstar.index)
    {x : V → ℝ} (hx1 : x ⬝ᵥ x = 1) (hx_eig : Γstar.adjMatrix *ᵥ x = Γstar.index • x)
    {a b u : V} (hneg : Γstar.IsNegEdge a b) (ha0 : x a = 0) (hb0 : x b = 0)
    (hu_pos : 0 < x u) (hua : u ≠ a) (hub : u ≠ b) (hnadj : ¬ Γstar.graph.Adj u b)
    (hcls' : ((Γstar.deleteEdge a b).addPosEdge u b).InExtremalClass r s) : False := by
  classical
  let Γ' := (Γstar.deleteEdge a b).addPosEdge u b
  have hab_ne : a ≠ b := Γstar.graph.ne_of_adj hneg.adj
  have hsab_sub : s(a, b) ≠ s(u, b) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hua h1.symm
    · exact hab_ne h1
  have hΔ : ∀ p q : V, Γ'.adjMatrix p q - Γstar.adjMatrix p q =
      (if s(p, q) = s(a, b) then 1 else 0) + (if s(p, q) = s(u, b) then 1 else 0) := fun p q ↦ by
    change ((Γstar.deleteEdge a b).addPosEdges {s(u, b)}).adjMatrix p q - Γstar.adjMatrix p q = _
    rw [SignedSimpleGraph.adjMatrix_addPosEdges_apply, SignedSimpleGraph.deleteEdge_def,
      SignedSimpleGraph.adjMatrix_deleteEdges_apply]
    simp only [SignedSimpleGraph.graph_deleteEdges, SimpleGraph.deleteEdges_adj,
      Set.mem_singleton_iff]
    by_cases h1 : s(p, q) = s(a, b)
    · have hne2 : s(p, q) ≠ s(u, b) := fun h ↦ hsab_sub (h1.symm.trans h)
      have hneg_pq : Γstar.IsNegEdge p q := by
        rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hneg, hneg.symm]
      rw [ite_eq_right_iff.mpr fun h ↦ (h.2 h1).elim,
        ite_eq_right_iff.mpr fun h ↦ (hne2 h.1).elim,
        ite_eq_left_iff.mpr fun h ↦ (h h1).elim,
        ite_eq_right_iff.mpr fun h ↦ (hne2 h).elim,
        Γstar.adjMatrix_apply_of_isNegEdge hneg_pq]
      norm_num
    · by_cases h2 : s(p, q) = s(u, b)
      · have hnG : ¬ Γstar.graph.Adj p q := by
          rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hnadj
          · exact fun h ↦ hnadj h.symm
        have hpq_ne : p ≠ q := by
          rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hub
          · exact hub.symm
        rw [ite_eq_right_iff.mpr fun h ↦ (hnG h.1).elim,
          ite_eq_left_iff.mpr fun h ↦ (h ⟨h2, hpq_ne⟩).elim,
          ite_eq_right_iff.mpr fun h ↦ (h1 h).elim,
          ite_eq_left_iff.mpr fun h ↦ (h h2).elim,
          Γstar.adjMatrix_apply_of_not_adj hnG]
        norm_num
      · by_cases hpq : Γstar.graph.Adj p q
        · rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hpq, h1⟩).elim,
            ite_eq_right_iff.mpr fun h ↦ (h1 h).elim,
            ite_eq_right_iff.mpr fun h ↦ (h1 h).elim,
            ite_eq_right_iff.mpr fun h ↦ (h2 h).elim]
          ring
        · rw [ite_eq_right_iff.mpr fun h ↦ (hpq h.1).elim,
            ite_eq_right_iff.mpr fun h ↦ (h2 h.1).elim,
            ite_eq_right_iff.mpr fun h ↦ (h1 h).elim,
            ite_eq_right_iff.mpr fun h ↦ (h2 h).elim,
            Γstar.adjMatrix_apply_of_not_adj hpq]
          ring
  have hsingle : ∀ (u₀ v₀ : V), u₀ ≠ v₀ → ∀ p : V,
      (∑ q : V, (if s(p, q) = s(u₀, v₀) then (1 : ℝ) else 0) * x q) =
        if p = u₀ then x v₀ else if p = v₀ then x u₀ else 0 := fun u₀ v₀ huv p ↦ by
    by_cases hpu : p = u₀
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hpu).elim, hpu, Finset.sum_eq_single v₀]
      · simp
      · intro q _ hqv
        have hs : s(u₀, q) ≠ s(u₀, v₀) := by
          intro h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hqv h2
          · exact huv h1
        rw [ite_eq_right_iff.mpr fun h ↦ (hs h).elim, zero_mul]
      · intro h; exact absurd (Finset.mem_univ v₀) h
    · by_cases hpv : p = v₀
      · rw [ite_eq_right_iff.mpr fun h ↦ (hpu h).elim,
          ite_eq_left_iff.mpr fun h ↦ (h hpv).elim, hpv, Finset.sum_eq_single u₀]
        · simp [Sym2.eq_swap]
        · intro q _ hqu
          have hs : s(v₀, q) ≠ s(u₀, v₀) := by
            intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact huv h1.symm
            · exact hqu h2
          rw [ite_eq_right_iff.mpr fun h ↦ (hs h).elim, zero_mul]
        · intro h; exact absurd (Finset.mem_univ u₀) h
      · rw [ite_eq_right_iff.mpr fun h ↦ (hpu h).elim,
          ite_eq_right_iff.mpr fun h ↦ (hpv h).elim]
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        have hs : s(p, q) ≠ s(u₀, v₀) := by
          intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hpu rfl
          · exact hpv rfl
        rw [ite_eq_right_iff.mpr fun h ↦ (hs h).elim, zero_mul]
  have hrow : ∀ p : V, ((Γ'.adjMatrix - Γstar.adjMatrix) *ᵥ x) p =
      (if p = a then x b else if p = b then x a else 0) +
      (if p = u then x b else if p = b then x u else 0) := fun p ↦ by
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, hΔ, add_mul, Finset.sum_add_distrib]
    rw [hsingle a b hab_ne p, hsingle u b hub p]
  have hrow_simp : ∀ p : V, ((Γ'.adjMatrix - Γstar.adjMatrix) *ᵥ x) p =
      if p = b then x u else 0 := fun p ↦ by
    rw [hrow p]
    by_cases hpb : p = b
    · subst hpb; simp [hab_ne.symm, hub.symm, ha0]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hpb h).elim]
      split_ifs <;> simp [hb0]
  have hquad : x ⬝ᵥ ((Γ'.adjMatrix - Γstar.adjMatrix) *ᵥ x) = 0 := by
    simp only [dotProduct, hrow_simp]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    split_ifs with hpb
    · subst hpb; simp [hb0]
    · simp
  obtain ⟨-, -, -, hvec⟩ := SignedSimpleGraph.rayleigh_eq_and_eigenvector_of_index_le
    hx1 hx_eig (hmax Γ' hcls') (by rw [hquad])
  have hbu := congrFun hvec b
  rw [hrow_simp b, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim] at hbu
  exact hu_pos.ne' hbu

/-- If adding positive edge `(u, v)` to a $C_4^-$-free signed graph with at most two negative
edges `e₁, s(a, b)` creates a negative $C_4$, that 4-cycle has `{v ~ w₂ ~ w₃ ~ u}` with
exactly one negative edge among the three original edges. -/
lemma exists_neg_pos_pos_of_not_isNegC4Free_addPosEdge {V : Type*}
    {Γ : SignedSimpleGraph V} (hc4 : Γ.IsNegC4Free) {e₁ : Sym2 V} {a b : V}
    (honly : ∀ x y : V, Γ.IsNegEdge x y → s(x, y) = e₁ ∨ s(x, y) = s(a, b))
    {u v : V} (huv : u ≠ v) (hnadj : ¬ Γ.graph.Adj u v)
    (hnot : ¬ (Γ.addPosEdge u v).IsNegC4Free) :
    ∃ w₂ w₃ : V, w₂ ≠ u ∧ w₃ ≠ v ∧ w₂ ≠ w₃ ∧
      Γ.graph.Adj v w₂ ∧ Γ.graph.Adj w₂ w₃ ∧ Γ.graph.Adj w₃ u ∧
      ((Γ.IsNegEdge v w₂ ∧ Γ.IsPosEdge w₂ w₃ ∧ Γ.IsPosEdge w₃ u) ∨
       (Γ.IsPosEdge v w₂ ∧ Γ.IsNegEdge w₂ w₃ ∧ Γ.IsPosEdge w₃ u) ∨
       (Γ.IsPosEdge v w₂ ∧ Γ.IsPosEdge w₂ w₃ ∧ Γ.IsNegEdge w₃ u)) := by
  classical
  rw [SignedSimpleGraph.isNegC4Free_def, not_not, SignedSimpleGraph.hasNegCycleOfLength_four_iff]
    at hnot
  obtain ⟨x₀, x₁, x₂, x₃, h₀₁, h₁₂, h₂₃, h₃₀, hx₀₂, hx₁₃, hprod⟩ := hnot
  have he_add : ∀ {p q : V}, (Γ.addPosEdge u v).graph.Adj p q →
      (Γ.graph.Adj p q ∧ s(p, q) ≠ s(u, v)) ∨ s(p, q) = s(u, v) := by
    intro p q hpq
    by_cases hs : s(p, q) = s(u, v)
    · exact Or.inr hs
    · rw [SignedSimpleGraph.graph_addPosEdge, SimpleGraph.sup_adj,
        SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hpq
      rcases hpq with hG | ⟨h', _⟩
      · exact Or.inl ⟨hG, hs⟩
      · exact absurd h' hs
  have hex_new : s(x₀, x₁) = s(u, v) ∨ s(x₁, x₂) = s(u, v) ∨
      s(x₂, x₃) = s(u, v) ∨ s(x₃, x₀) = s(u, v) := by
    by_contra hnone; push Not at hnone
    rcases he_add h₀₁ with ⟨g₀₁, _⟩ | h
    · rcases he_add h₁₂ with ⟨g₁₂, _⟩ | h
      · rcases he_add h₂₃ with ⟨g₂₃, _⟩ | h
        · rcases he_add h₃₀ with ⟨g₃₀, _⟩ | h
          · have hs_eq : ∀ {p q : V} (hpq : Γ.graph.Adj p q)
                (h' : (Γ.addPosEdge u v).graph.Adj p q),
                (Γ.addPosEdge u v).edgeSign h' = Γ.edgeSign hpq := fun hpq h' ↦
              SignedSimpleGraph.edgeSign_addPosEdges_of_adj Γ {s(u, v)} hpq h'
            rw [hs_eq g₀₁ h₀₁, hs_eq g₁₂ h₁₂, hs_eq g₂₃ h₂₃, hs_eq g₃₀ h₃₀] at hprod
            exact hc4 ((SignedSimpleGraph.hasNegCycleOfLength_four_iff Γ).mpr
              ⟨x₀, x₁, x₂, x₃, g₀₁, g₁₂, g₂₃, g₃₀, hx₀₂, hx₁₃, hprod⟩)
          · exact hnone.2.2.2 h
        · exact hnone.2.2.1 h
      · exact hnone.2.1 h
    · exact hnone.1 h
  have extract_rot : ∀ {p₀ p₁ p₂ p₃ : V}
      (a₀₁ : (Γ.addPosEdge u v).graph.Adj p₀ p₁)
      (a₁₂ : (Γ.addPosEdge u v).graph.Adj p₁ p₂)
      (a₂₃ : (Γ.addPosEdge u v).graph.Adj p₂ p₃)
      (a₃₀ : (Γ.addPosEdge u v).graph.Adj p₃ p₀),
      p₀ ≠ p₂ → p₁ ≠ p₃ →
      (Γ.addPosEdge u v).edgeSign a₀₁ * (Γ.addPosEdge u v).edgeSign a₁₂ *
        (Γ.addPosEdge u v).edgeSign a₂₃ * (Γ.addPosEdge u v).edgeSign a₃₀ = -1 →
      s(p₀, p₁) = s(u, v) →
      ∃ w₂ w₃ : V, w₂ ≠ u ∧ w₃ ≠ v ∧ w₂ ≠ w₃ ∧
        Γ.graph.Adj v w₂ ∧ Γ.graph.Adj w₂ w₃ ∧ Γ.graph.Adj w₃ u ∧
        ((Γ.IsNegEdge v w₂ ∧ Γ.IsPosEdge w₂ w₃ ∧ Γ.IsPosEdge w₃ u) ∨
         (Γ.IsPosEdge v w₂ ∧ Γ.IsNegEdge w₂ w₃ ∧ Γ.IsPosEdge w₃ u) ∨
         (Γ.IsPosEdge v w₂ ∧ Γ.IsPosEdge w₂ w₃ ∧ Γ.IsNegEdge w₃ u)) := by
    intro p₀ p₁ p₂ p₃ a₀₁ a₁₂ a₂₃ a₃₀ hp02 hp13 hpr hs
    have orient : ∀ {q₂ q₃ : V}
        (b₀₁ : (Γ.addPosEdge u v).graph.Adj u v)
        (b₁₂ : (Γ.addPosEdge u v).graph.Adj v q₂)
        (b₂₃ : (Γ.addPosEdge u v).graph.Adj q₂ q₃)
        (b₃₀ : (Γ.addPosEdge u v).graph.Adj q₃ u),
        u ≠ q₂ → v ≠ q₃ →
        (Γ.addPosEdge u v).edgeSign b₀₁ * (Γ.addPosEdge u v).edgeSign b₁₂ *
          (Γ.addPosEdge u v).edgeSign b₂₃ * (Γ.addPosEdge u v).edgeSign b₃₀ = -1 →
        ∃ w₂ w₃ : V, w₂ ≠ u ∧ w₃ ≠ v ∧ w₂ ≠ w₃ ∧
          Γ.graph.Adj v w₂ ∧ Γ.graph.Adj w₂ w₃ ∧ Γ.graph.Adj w₃ u ∧
          ((Γ.IsNegEdge v w₂ ∧ Γ.IsPosEdge w₂ w₃ ∧ Γ.IsPosEdge w₃ u) ∨
           (Γ.IsPosEdge v w₂ ∧ Γ.IsNegEdge w₂ w₃ ∧ Γ.IsPosEdge w₃ u) ∨
           (Γ.IsPosEdge v w₂ ∧ Γ.IsPosEdge w₂ w₃ ∧ Γ.IsNegEdge w₃ u)) := by
      intro q₂ q₃ b₀₁ b₁₂ b₂₃ b₃₀ hq₂ hq₃ hpr'
      have hb₀₁ : (Γ.addPosEdge u v).edgeSign b₀₁ = 1 :=
        SignedSimpleGraph.edgeSign_addPosEdges_of_not_adj Γ {s(u, v)} hnadj b₀₁
      have hn12 : s(v, q₂) ≠ s(u, v) := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact huv h1.symm
        · exact hq₂ h2.symm
      have hn23 : s(q₂, q₃) ≠ s(u, v) := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hq₂ h1.symm
        · exact (Γ.addPosEdge u v).graph.ne_of_adj b₃₀ h2
      have hn30 : s(q₃, u) ≠ s(u, v) := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact huv h2
        · exact hq₃ h1.symm
      have g₁₂ : Γ.graph.Adj v q₂ := ((he_add b₁₂).resolve_right hn12).1
      have g₂₃ : Γ.graph.Adj q₂ q₃ := ((he_add b₂₃).resolve_right hn23).1
      have g₃₀ : Γ.graph.Adj q₃ u := ((he_add b₃₀).resolve_right hn30).1
      rw [hb₀₁, one_mul] at hpr'
      have hs_eq' : ∀ {p q : V} (hpq : Γ.graph.Adj p q) (h' : (Γ.addPosEdge u v).graph.Adj p q),
          (Γ.addPosEdge u v).edgeSign h' = Γ.edgeSign hpq := fun hpq h' ↦
        SignedSimpleGraph.edgeSign_addPosEdges_of_adj Γ {s(u, v)} hpq h'
      rw [hs_eq' g₁₂ b₁₂, hs_eq' g₂₃ b₂₃, hs_eq' g₃₀ b₃₀] at hpr'
      have hs12_23 : s(v, q₂) ≠ s(q₂, q₃) := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Γ.graph.ne_of_adj g₁₂ h1
        · exact hq₃ h1
      have hs12_30 : s(v, q₂) ≠ s(q₃, u) := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hq₃ h1
        · exact huv h1.symm
      have hs23_30 : s(q₂, q₃) ≠ s(q₃, u) := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Γ.graph.ne_of_adj g₂₃ h1
        · exact hq₂ h1.symm
      have not_all_three : ¬ (Γ.IsNegEdge v q₂ ∧ Γ.IsNegEdge q₂ q₃ ∧ Γ.IsNegEdge q₃ u) := by
        rintro ⟨n1, n2, n3⟩
        rcases honly _ _ n1 with c1 | c1 <;>
          rcases honly _ _ n2 with c2 | c2 <;>
          rcases honly _ _ n3 with c3 | c3 <;>
          first
          | exact hs12_23 (c1.trans c2.symm)
          | exact hs12_30 (c1.trans c3.symm)
          | exact hs23_30 (c2.trans c3.symm)
      refine ⟨q₂, q₃, hq₂.symm, hq₃.symm, Γ.graph.ne_of_adj g₂₃, g₁₂, g₂₃, g₃₀, ?_⟩
      rcases Γ.edgeSign_eq_one_or_neg_one g₁₂ with s1 | s1 <;>
        rcases Γ.edgeSign_eq_one_or_neg_one g₂₃ with s2 | s2 <;>
        rcases Γ.edgeSign_eq_one_or_neg_one g₃₀ with s3 | s3
      · rw [s1, s2, s3] at hpr'; exact absurd hpr' (by decide)
      · exact Or.inr (Or.inr ⟨⟨g₁₂, s1⟩, ⟨g₂₃, s2⟩, ⟨g₃₀, s3⟩⟩)
      · exact Or.inr (Or.inl ⟨⟨g₁₂, s1⟩, ⟨g₂₃, s2⟩, ⟨g₃₀, s3⟩⟩)
      · rw [s1, s2, s3] at hpr'; exact absurd hpr' (by decide)
      · exact Or.inl ⟨⟨g₁₂, s1⟩, ⟨g₂₃, s2⟩, ⟨g₃₀, s3⟩⟩
      · rw [s1, s2, s3] at hpr'; exact absurd hpr' (by decide)
      · rw [s1, s2, s3] at hpr'; exact absurd hpr' (by decide)
      · exact (not_all_three ⟨⟨g₁₂, s1⟩, ⟨g₂₃, s2⟩, ⟨g₃₀, s3⟩⟩).elim
    rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1; subst h2
      exact orient a₀₁ a₁₂ a₂₃ a₃₀ hp02 hp13 hpr
    · subst h1; subst h2
      refine orient a₀₁.symm a₃₀.symm a₂₃.symm a₁₂.symm hp13 hp02 ?_
      rw [(Γ.addPosEdge p₁ p₀).edgeSign_symm a₀₁, (Γ.addPosEdge p₁ p₀).edgeSign_symm a₃₀,
        (Γ.addPosEdge p₁ p₀).edgeSign_symm a₂₃, (Γ.addPosEdge p₁ p₀).edgeSign_symm a₁₂]
      calc (Γ.addPosEdge p₁ p₀).edgeSign a₀₁ * (Γ.addPosEdge p₁ p₀).edgeSign a₃₀ *
            (Γ.addPosEdge p₁ p₀).edgeSign a₂₃ * (Γ.addPosEdge p₁ p₀).edgeSign a₁₂
          = (Γ.addPosEdge p₁ p₀).edgeSign a₀₁ * (Γ.addPosEdge p₁ p₀).edgeSign a₁₂ *
            (Γ.addPosEdge p₁ p₀).edgeSign a₂₃ * (Γ.addPosEdge p₁ p₀).edgeSign a₃₀ := by ac_rfl
        _ = -1 := hpr
  rcases hex_new with hs | hs | hs | hs
  · exact extract_rot h₀₁ h₁₂ h₂₃ h₃₀ hx₀₂ hx₁₃ hprod hs
  · refine extract_rot h₁₂ h₂₃ h₃₀ h₀₁ hx₁₃ hx₀₂.symm ?_ hs
    calc (Γ.addPosEdge u v).edgeSign h₁₂ * (Γ.addPosEdge u v).edgeSign h₂₃ *
          (Γ.addPosEdge u v).edgeSign h₃₀ * (Γ.addPosEdge u v).edgeSign h₀₁
        = (Γ.addPosEdge u v).edgeSign h₀₁ * (Γ.addPosEdge u v).edgeSign h₁₂ *
          (Γ.addPosEdge u v).edgeSign h₂₃ * (Γ.addPosEdge u v).edgeSign h₃₀ := by ac_rfl
      _ = -1 := hprod
  · refine extract_rot h₂₃ h₃₀ h₀₁ h₁₂ hx₀₂.symm hx₁₃.symm ?_ hs
    calc (Γ.addPosEdge u v).edgeSign h₂₃ * (Γ.addPosEdge u v).edgeSign h₃₀ *
          (Γ.addPosEdge u v).edgeSign h₀₁ * (Γ.addPosEdge u v).edgeSign h₁₂
        = (Γ.addPosEdge u v).edgeSign h₀₁ * (Γ.addPosEdge u v).edgeSign h₁₂ *
          (Γ.addPosEdge u v).edgeSign h₂₃ * (Γ.addPosEdge u v).edgeSign h₃₀ := by ac_rfl
      _ = -1 := hprod
  · refine extract_rot h₃₀ h₀₁ h₁₂ h₂₃ hx₁₃.symm hx₀₂ ?_ hs
    calc (Γ.addPosEdge u v).edgeSign h₃₀ * (Γ.addPosEdge u v).edgeSign h₀₁ *
          (Γ.addPosEdge u v).edgeSign h₁₂ * (Γ.addPosEdge u v).edgeSign h₂₃
        = (Γ.addPosEdge u v).edgeSign h₀₁ * (Γ.addPosEdge u v).edgeSign h₁₂ *
          (Γ.addPosEdge u v).edgeSign h₂₃ * (Γ.addPosEdge u v).edgeSign h₃₀ := by ac_rfl
      _ = -1 := hprod

/-- If `s(v₁, v₂)` becomes the unique negative edge of `(Γstar.deleteEdge a b).addPosEdge u v`,
then blocking alternating paths `v₁ - w - z - v₂` ensures `IsNegC4Free`. -/
lemma isNegC4Free_deleteEdge_addPosEdge_unique {V : Type*}
    {Γstar : SignedSimpleGraph V} {v₁ v₂ a b u v : V}
    (hneg₁₂ : Γstar.IsNegEdge v₁ v₂)
    (honly : ∀ x y : V, Γstar.IsNegEdge x y → s(x, y) = s(v₁, v₂) ∨ s(x, y) = s(a, b))
    (hne_e : s(v₁, v₂) ≠ s(a, b))
    (hno : ∀ w z : V, w ≠ v₂ → z ≠ v₁ →
      ((Γstar.deleteEdge a b).addPosEdge u v).graph.Adj v₁ w →
      ((Γstar.deleteEdge a b).addPosEdge u v).graph.Adj v₂ z →
      ¬ ((Γstar.deleteEdge a b).addPosEdge u v).graph.Adj w z) :
    ((Γstar.deleteEdge a b).addPosEdge u v).IsNegC4Free := by
  let Γ' := (Γstar.deleteEdge a b).addPosEdge u v
  have hneg' : ∀ p q : V, Γ'.IsNegEdge p q ↔ s(p, q) = s(v₁, v₂) := fun p q ↦ by
    simp only [Γ', SignedSimpleGraph.isNegEdge_addPosEdge_iff,
      SignedSimpleGraph.isNegEdge_deleteEdge_iff]
    refine ⟨fun ⟨hpq, hne⟩ ↦ (honly p q hpq).resolve_right hne, fun hs ↦ ?_⟩
    have h12 : Γstar.IsNegEdge p q := by
      rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hneg₁₂, hneg₁₂.symm]
    exact ⟨h12, hs.symm ▸ hne_e⟩
  rw [SignedSimpleGraph.isNegC4Free_def, SignedSimpleGraph.hasNegCycleOfLength_four_iff]
  rintro ⟨x₀, x₁, x₂, x₃, h₀₁, h₁₂, h₂₃, h₃₀, hx₀₂, hx₁₃, hprod⟩
  have hhas_neg :
      Γ'.IsNegEdge x₀ x₁ ∨ Γ'.IsNegEdge x₁ x₂ ∨ Γ'.IsNegEdge x₂ x₃ ∨ Γ'.IsNegEdge x₃ x₀ := by
    by_contra hnone; push Not at hnone
    have hs₁ := ((Γ'.isPosEdge_iff_adj_and_not_isNegEdge x₀ x₁).mpr ⟨h₀₁, hnone.1⟩).2
    have hs₂ := ((Γ'.isPosEdge_iff_adj_and_not_isNegEdge x₁ x₂).mpr ⟨h₁₂, hnone.2.1⟩).2
    have hs₃ := ((Γ'.isPosEdge_iff_adj_and_not_isNegEdge x₂ x₃).mpr ⟨h₂₃, hnone.2.2.1⟩).2
    have hs₄ := ((Γ'.isPosEdge_iff_adj_and_not_isNegEdge x₃ x₀).mpr ⟨h₃₀, hnone.2.2.2⟩).2
    rw [hs₁, hs₂, hs₃, hs₄] at hprod; exact absurd hprod (by decide)
  have check_rot : ∀ {p q r' s' : V},
      Γ'.IsNegEdge p q → Γ'.graph.Adj q r' → Γ'.graph.Adj r' s' → Γ'.graph.Adj s' p →
      p ≠ r' → q ≠ s' → False := fun {p q r' s'} hpq hqr hrs hsp hpr hqs ↦ by
    rcases Sym2.eq_iff.mp ((hneg' p q).mp hpq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hno s' r' hqs.symm hpr.symm hsp.symm hqr hrs.symm,
      hno r' s' hpr.symm hqs.symm hqr hsp.symm hrs]
  rcases hhas_neg with h | h | h | h
  exacts [check_rot h h₁₂ h₂₃ h₃₀ hx₀₂ hx₁₃, check_rot h h₂₃ h₃₀ h₀₁ hx₁₃ hx₀₂.symm,
    check_rot h h₃₀ h₀₁ h₁₂ hx₀₂.symm hx₁₃.symm, check_rot h h₀₁ h₁₂ h₂₃ hx₁₃.symm hx₀₂]

/-- Unwrapping an edge of `(Γ.deleteEdge a b).addPosEdge u v` distinct from `s(u, v)`. -/
lemma adj_of_adj_deleteEdge_addPosEdge_ne {V : Type*} {Γ : SignedSimpleGraph V}
    {a b u v p q : V} (h : ((Γ.deleteEdge a b).addPosEdge u v).graph.Adj p q)
    (hne : s(p, q) ≠ s(u, v)) : Γ.graph.Adj p q ∧ s(p, q) ≠ s(a, b) := by
  rw [SignedSimpleGraph.graph_addPosEdge, SimpleGraph.sup_adj,
    SignedSimpleGraph.graph_deleteEdge, SimpleGraph.deleteEdges_adj,
    SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at h
  exact h.resolve_right fun ⟨hs, _⟩ ↦ hne hs

/-- In a $C_4^-$-free signed graph whose only negative edges are `s(v₁, v₂)` and `s(a, b)` where
`s(a, b)` lies on no 4-cycle, a 4-cycle `v₁ - v₂ - z - w - v₁` yields a contradiction. -/
lemma contra_c4_unique_edge {V : Type*} {Γ : SignedSimpleGraph V}
    (hc4 : Γ.IsNegC4Free) {v₁ v₂ a b w z : V}
    (hneg₁₂ : Γ.IsNegEdge v₁ v₂)
    (honly : ∀ x y : V, Γ.IsNegEdge x y → s(x, y) = s(v₁, v₂) ∨ s(x, y) = s(a, b))
    (hno_c4 : ∀ {v₀ v₁' v₂' v₃ : V}, Γ.graph.Adj v₀ v₁' → Γ.graph.Adj v₁' v₂' →
      Γ.graph.Adj v₂' v₃ → Γ.graph.Adj v₃ v₀ → v₀ ≠ v₂' → v₁' ≠ v₃ →
      s(a, b) ≠ s(v₀, v₁') ∧ s(a, b) ≠ s(v₁', v₂') ∧
      s(a, b) ≠ s(v₂', v₃) ∧ s(a, b) ≠ s(v₃, v₀))
    (hw₂ : w ≠ v₂) (hz₁ : z ≠ v₁)
    (h₁w : Γ.graph.Adj v₁ w) (h₂z : Γ.graph.Adj v₂ z) (hwz : Γ.graph.Adj w z) : False := by
  have h₁₂_adj := hneg₁₂.adj
  have hne_c4 := hno_c4 h₁₂_adj h₂z hwz.symm h₁w.symm hz₁.symm hw₂.symm
  have hpos_of : ∀ {p q : V} (hpq : Γ.graph.Adj p q),
      s(p, q) ≠ s(v₁, v₂) → s(p, q) ≠ s(a, b) → Γ.edgeSign hpq = 1 := fun hpq h1 h2 ↦ by
    rcases Γ.edgeSign_eq_one_or_neg_one hpq with s1 | s1
    · exact s1
    · exfalso
      rcases honly _ _ ⟨hpq, s1⟩ with h | h
      · exact h1 h
      · exact h2 h
  have hv₁₂_ne := Γ.graph.ne_of_adj h₁₂_adj
  have hv₂z_ne := Γ.graph.ne_of_adj h₂z
  have hs₂z_ne : s(v₂, z) ≠ s(v₁, v₂) := fun h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hv₁₂_ne h1.symm
    · exact hz₁ h2
  have hszw_ne : s(z, w) ≠ s(v₁, v₂) := fun h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hz₁ h1
    · exact hv₂z_ne h1.symm
  have hsw₁_ne : s(w, v₁) ≠ s(v₁, v₂) := fun h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hv₁₂_ne h2
    · exact hw₂ h1
  have hs₂z := hpos_of h₂z hs₂z_ne hne_c4.2.1.symm
  have hszw := hpos_of hwz.symm hszw_ne (by simpa [Sym2.eq_swap] using hne_c4.2.2.1.symm)
  have hsw₁ := hpos_of h₁w.symm hsw₁_ne (by simpa [Sym2.eq_swap] using hne_c4.2.2.2.symm)
  apply (SignedSimpleGraph.isNegC4Free_def Γ).mp hc4
  rw [SignedSimpleGraph.hasNegCycleOfLength_four_iff]
  refine ⟨v₁, v₂, z, w, h₁₂_adj, h₂z, hwz.symm, h₁w.symm, hz₁.symm, hw₂.symm, ?_⟩
  rw [hneg₁₂.edgeSign_eq h₁₂_adj, hs₂z, hszw, hsw₁]
  decide

end WalkHelpers

section CycleCaseHelpers

/-- Adding a positive edge with endpoints in opposite parts preserves `HasBipartiteSizes r s`,
assuming only `(A = X ∧ B = Y) ∨ (A = Y ∧ B = X)`. -/
lemma hasBipartiteSizes_addPosEdge_sym {V : Type*} {Γ : SignedSimpleGraph V} {r s : ℕ}
    {X Y A B : Finset V} (hdisj : Disjoint X Y)
    (huniv : (X : Set V) ∪ (Y : Set V) = Set.univ)
    (hX : X.card = r) (hY : Y.card = s)
    (hbip : Γ.graph.IsBipartiteWith (X : Set V) (Y : Set V))
    (hAB : (A = X ∧ B = Y) ∨ (A = Y ∧ B = X))
    {u v : V} (huv : (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) :
    (Γ.addPosEdge u v).HasBipartiteSizes r s := by
  have hXY : (u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X) := by
    rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact huv
    · exact huv.symm
  rcases hXY with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact hasBipartiteSizes_addPosEdge hdisj huniv hX hY hbip hu hv
  · rw [SignedSimpleGraph.addPosEdge_comm]
    exact hasBipartiteSizes_addPosEdge hdisj huniv hX hY hbip hv hu

/-- Symmetric bipartition preservation for deleting `s(d₁, d₂)` and adding `s(u, v)`. -/
lemma hasBipartiteSizes_deleteEdge_addPosEdge_sym {V : Type*}
    {Γ : SignedSimpleGraph V} {r s : ℕ}
    {X Y A B : Finset V} (hdisj : Disjoint X Y)
    (huniv : (X : Set V) ∪ (Y : Set V) = Set.univ)
    (hX : X.card = r) (hY : Y.card = s)
    (hbip : Γ.graph.IsBipartiteWith (X : Set V) (Y : Set V))
    (hAB : (A = X ∧ B = Y) ∨ (A = Y ∧ B = X))
    (d₁ d₂ : V) {u v : V} (huv : (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) :
    ((Γ.deleteEdge d₁ d₂).addPosEdge u v).HasBipartiteSizes r s :=
  hasBipartiteSizes_addPosEdge_sym hdisj huniv hX hY
    ⟨hbip.disjoint, fun _ _ hadj ↦ hbip.mem_of_adj (Γ.graph.deleteEdges_le {s(d₁, d₂)} hadj)⟩
    hAB huv

/-- Bipartite parity tracking along any walk `w`. -/
lemma getVert_mem_bipartite {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) :
    ∀ {u v : V} (w : G.Walk u v), u ∈ A → ∀ i : ℕ, i ≤ w.length →
      (Even i → w.getVert i ∈ A) ∧ (Odd i → w.getVert i ∈ B)
  | _, _, .nil, hu, i, hi => by
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    exact ⟨fun _ ↦ hu, fun h ↦ absurd h (by decide)⟩
  | _, _, .cons hadj q, hu, 0, _ =>
    ⟨fun _ ↦ hu, fun h ↦ absurd h (by decide)⟩
  | _, _, .cons hadj q, hu, i + 1, hi => by
    have hq_len : i ≤ q.length := by simpa using hi
    have hvB := hbip.mem_of_mem_adj hu hadj
    have ih := getVert_mem_bipartite hbip.symm q hvB i hq_len
    rw [SimpleGraph.Walk.getVert_cons_succ]
    refine ⟨fun hev ↦ ih.2 (by rwa [Nat.even_add_one, Nat.not_even_iff_odd] at hev),
      fun hodd ↦ ih.1 (by rwa [← Nat.not_even_iff_odd, Nat.even_add_one, not_not] at hodd)⟩

/-- If `s(v₁, v₂)` is the unique negative edge on cycle `cons h₁₂ p`, then `p` has no negative
edges. -/
lemma not_mem_edges_tail_of_unique_cycle_negEdge {V : Type*} {Γ : SignedSimpleGraph V}
    {v₁ v₂ : V} {h₁₂ : Γ.graph.Adj v₁ v₂} {p : Γ.graph.Walk v₂ v₁}
    (hcyc : (SimpleGraph.Walk.cons h₁₂ p).IsCycle)
    (honly_C : ∀ c d : V, s(c, d) ∈ (SimpleGraph.Walk.cons h₁₂ p).edges →
      Γ.IsNegEdge c d → s(c, d) = s(v₁, v₂)) :
    ∀ x y : V, Γ.IsNegEdge x y → s(x, y) ∉ p.edges := by
  intro x y hneg hmem
  have hnodup : (SimpleGraph.Walk.cons h₁₂ p).edges.Nodup := hcyc.isTrail.edges_nodup
  rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
  have hmem_C : s(x, y) ∈ (SimpleGraph.Walk.cons h₁₂ p).edges := by simp [hmem]
  have heq := honly_C x y hmem_C hneg
  exact hnodup.1 (heq ▸ hmem)

/-- Any neighbor of `v₁` on a chordless cycle `cons h₁₂ p` is `v₂` or the penultimate vertex. -/
lemma adj_v₁_mem_support_of_isChordless {V : Type*} {G : SimpleGraph V}
    {v₁ v₂ : V} {h₁₂ : G.Adj v₁ v₂} {p : G.Walk v₂ v₁}
    (hcyc : (SimpleGraph.Walk.cons h₁₂ p).IsCycle)
    (hchord : (SimpleGraph.Walk.cons h₁₂ p).IsChordless)
    {u : V} (hu : u ∈ (SimpleGraph.Walk.cons h₁₂ p).support) (hadj : G.Adj v₁ u) :
    u = v₂ ∨ u = p.getVert (p.length - 1) := by
  have he : s(v₁, u) ∈ (SimpleGraph.Walk.cons h₁₂ p).edges :=
    hchord.mem_edges (SimpleGraph.Walk.start_mem_support _) hu hadj
  rcases SimpleGraph.Walk.IsPath.eq_snd_or_eq_penultimate_of_start_mem_edges
      hcyc.isPath_dropLast he with h1 | h2
  · exact Or.inl (by simpa [SimpleGraph.Walk.snd_cons] using h1)
  · right
    cases hp : p with
    | nil =>
      subst hp
      exact absurd rfl (G.ne_of_adj h₁₂)
    | cons _ q =>
      rw [h2, SimpleGraph.Walk.penultimate, hp, SimpleGraph.Walk.length_cons,
        SimpleGraph.Walk.length_cons, Nat.add_sub_cancel,
        SimpleGraph.Walk.getVert_cons_succ]
      simp

/-- Any neighbor of `v₂` on a chordless cycle `cons h₁₂ p` (`2 ≤ p.length`) is `v₁` or
`p.getVert 1`. -/
lemma adj_v₂_mem_support_of_isChordless {V : Type*} {G : SimpleGraph V}
    {v₁ v₂ : V} {h₁₂ : G.Adj v₁ v₂} {p : G.Walk v₂ v₁}
    (hcyc : (SimpleGraph.Walk.cons h₁₂ p).IsCycle)
    (hchord : (SimpleGraph.Walk.cons h₁₂ p).IsChordless)
    (hp_len : 2 ≤ p.length)
    {u : V} (hu : u ∈ (SimpleGraph.Walk.cons h₁₂ p).support) (hadj : G.Adj v₂ u) :
    u = v₁ ∨ u = p.getVert 1 := by
  have hv₂_mem : v₂ ∈ (SimpleGraph.Walk.cons h₁₂ p).support := by
    rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons.mpr (Or.inr p.start_mem_support)
  have he : s(v₂, u) ∈ (SimpleGraph.Walk.cons h₁₂ p).edges :=
    hchord.mem_edges hv₂_mem hu hadj
  rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
  rcases he with h1 | h2
  · left
    rcases Sym2.eq_iff.mp h1 with ⟨h', _⟩ | ⟨_, h'⟩
    · exact absurd h' (G.ne_of_adj h₁₂).symm
    · exact h'
  · right
    have hp_path : p.IsPath := ((SimpleGraph.Walk.cons_isCycle_iff p h₁₂).mp hcyc).1
    cases hp_eq : p with
    | nil => simp [hp_eq] at hp_len
    | cons h₂₃ q =>
      subst hp_eq
      rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at h2
      rcases h2 with h21 | h22
      · rcases Sym2.eq_iff.mp h21 with ⟨_, rfl⟩ | ⟨h', _⟩
        · simp [SimpleGraph.Walk.getVert_cons_succ]
        · exact absurd h' (G.ne_of_adj h₂₃)
      · exfalso
        have hnot : v₂ ∉ q.support := ((SimpleGraph.Walk.cons_isPath_iff h₂₃ q).mp hp_path).2
        exact hnot (SimpleGraph.Walk.fst_mem_support_of_mem_edges q h22)

/-- An edge incident to `x ∉ C.support` and distinct from `s(a, b)` cannot be negative when
`s(v₁, v₂)` and `s(a, b)` are the only negative edges. -/
lemma contra_unique_negEdge_outside_cycle {V : Type*} {Γ : SignedSimpleGraph V}
    {v₁ v₂ a b x y : V} (h₁₂ : Γ.graph.Adj v₁ v₂) {p : Γ.graph.Walk v₂ v₁}
    (honly_all : ∀ c d : V, Γ.IsNegEdge c d → s(c, d) = s(v₁, v₂) ∨ s(c, d) = s(a, b))
    (hx_not : x ∉ (SimpleGraph.Walk.cons h₁₂ p).support)
    (hxy_ne : s(x, y) ≠ s(a, b)) :
    ¬ Γ.IsNegEdge x y := by
  intro hneg
  rcases honly_all x y hneg with h1 | h2
  · have hv₁_mem : v₁ ∈ (SimpleGraph.Walk.cons h₁₂ p).support :=
      SimpleGraph.Walk.start_mem_support _
    have hv₂_mem : v₂ ∈ (SimpleGraph.Walk.cons h₁₂ p).support := by
      rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons.mpr (Or.inr p.start_mem_support)
    rcases Sym2.eq_iff.mp h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩
    exacts [hx_not hv₁_mem, hx_not hv₂_mem]
  · exact hxy_ne h2

/-- Short backward cycle `b - p.getVert i - ... - p.getVert j (= a) - b` contradicts cycle
length minimality. -/
lemma case1_short_cycle_b_back {V : Type*} {Γ : SignedSimpleGraph V}
    {v₁ v₂ a b : V} {h₁₂ : Γ.graph.Adj v₁ v₂} {p : Γ.graph.Walk v₂ v₁}
    (hp_path : p.IsPath)
    (honly_C : ∀ c d : V, s(c, d) ∈ (SimpleGraph.Walk.cons h₁₂ p).edges →
      Γ.IsNegEdge c d → s(c, d) = s(v₁, v₂))
    (honly_all : ∀ c d : V, Γ.IsNegEdge c d → s(c, d) = s(v₁, v₂) ∨ s(c, d) = s(a, b))
    (hcyc : (SimpleGraph.Walk.cons h₁₂ p).IsCycle)
    (hneg_ab : Γ.IsNegEdge a b) (hb_not : b ∉ (SimpleGraph.Walk.cons h₁₂ p).support)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length)
    (ha_eq : p.getVert j = a) (hbi : Γ.graph.Adj b (p.getVert i))
    (hbi_pos : s(b, p.getVert i) ≠ s(a, b))
    (hlen : j - i + 2 < (SimpleGraph.Walk.cons h₁₂ p).length)
    (hmin : ∀ ⦃w : V⦄ (C' : Γ.graph.Walk w w),
      Γ.IsNegCycle C' → (SimpleGraph.Walk.cons h₁₂ p).length ≤ C'.length) : False := by
  have hp_pos := not_mem_edges_tail_of_unique_cycle_negEdge hcyc honly_C
  let q := walkSlice p i j hij
  have hq_path : q.IsPath := walkSlice_isPath hp_path i j hij
  have hq_sub : q.support ⊆ p.support := walkSlice_support_subset p i j hij
  have hq_edges : q.edges ⊆ p.edges := walkSlice_edges_subset p i j hij
  have hb_not_p : b ∉ p.support := fun hm ↦
    hb_not (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons.mpr (Or.inr hm))
  have hb_not_q : b ∉ q.support := fun hm ↦ hb_not_p (hq_sub hm)
  have hneg_walk : Γ.IsNegEdge (p.getVert j) b := ha_eq ▸ hneg_ab
  let q₁ : Γ.graph.Walk b (p.getVert j) := .cons hbi q
  have hq₁_path : q₁.IsPath := (SimpleGraph.Walk.cons_isPath_iff hbi q).mpr ⟨hq_path, hb_not_q⟩
  have hq₁_len : q₁.length + 1 < (SimpleGraph.Walk.cons h₁₂ p).length := by
    change q.length + 1 + 1 < _
    rw [walkSlice_length p i j hij hj]
    exact hlen
  have hq₁_pos : ∀ x y : V, Γ.IsNegEdge x y → s(x, y) ∉ q₁.edges := by
    intro x y hneg hmem
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
    rcases hmem with h1 | h2
    · have hb_neg : Γ.IsNegEdge b (p.getVert i) := by
        rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [hneg, hneg.symm]
      exact contra_unique_negEdge_outside_cycle h₁₂ honly_all hb_not hbi_pos hb_neg
    · exact hp_pos x y hneg (hq_edges h2)
  exact contra_shorter_negCycle_append_edge hq₁_path hq₁_len hmin hneg_walk.adj hneg_walk hq₁_pos

/-- Short forward cycle `b - p.getVert k - ... - p.getVert j (= a) - b` contradicts cycle
length minimality. -/
lemma case1_short_cycle_b_fwd {V : Type*} {Γ : SignedSimpleGraph V}
    {v₁ v₂ a b : V} {h₁₂ : Γ.graph.Adj v₁ v₂} {p : Γ.graph.Walk v₂ v₁}
    (hp_path : p.IsPath)
    (honly_C : ∀ c d : V, s(c, d) ∈ (SimpleGraph.Walk.cons h₁₂ p).edges →
      Γ.IsNegEdge c d → s(c, d) = s(v₁, v₂))
    (honly_all : ∀ c d : V, Γ.IsNegEdge c d → s(c, d) = s(v₁, v₂) ∨ s(c, d) = s(a, b))
    (hcyc : (SimpleGraph.Walk.cons h₁₂ p).IsCycle)
    (hneg_ab : Γ.IsNegEdge a b) (hb_not : b ∉ (SimpleGraph.Walk.cons h₁₂ p).support)
    {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ p.length)
    (ha_eq : p.getVert j = a) (hbk : Γ.graph.Adj b (p.getVert k))
    (hbk_pos : s(b, p.getVert k) ≠ s(a, b))
    (hlen : k - j + 2 < (SimpleGraph.Walk.cons h₁₂ p).length)
    (hmin : ∀ ⦃w : V⦄ (C' : Γ.graph.Walk w w),
      Γ.IsNegCycle C' → (SimpleGraph.Walk.cons h₁₂ p).length ≤ C'.length) : False := by
  have hp_pos := not_mem_edges_tail_of_unique_cycle_negEdge hcyc honly_C
  let q := (walkSlice p j k hjk).reverse
  have hq_path : q.IsPath := (walkSlice_isPath hp_path j k hjk).reverse
  have hq_sub : q.support ⊆ p.support := fun x hx ↦ by
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx
    exact walkSlice_support_subset p j k hjk hx
  have hq_edges : q.edges ⊆ p.edges := fun e he ↦ by
    rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he
    exact walkSlice_edges_subset p j k hjk he
  have hb_not_p : b ∉ p.support := fun hm ↦
    hb_not (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons.mpr (Or.inr hm))
  have hb_not_q : b ∉ q.support := fun hm ↦ hb_not_p (hq_sub hm)
  have hneg_walk : Γ.IsNegEdge (p.getVert j) b := ha_eq ▸ hneg_ab
  let q₁ : Γ.graph.Walk b (p.getVert j) := .cons hbk q
  have hq₁_path : q₁.IsPath := (SimpleGraph.Walk.cons_isPath_iff hbk q).mpr ⟨hq_path, hb_not_q⟩
  have hq₁_len : q₁.length + 1 < (SimpleGraph.Walk.cons h₁₂ p).length := by
    change (walkSlice p j k hjk).reverse.length + 1 + 1 < _
    rw [SimpleGraph.Walk.length_reverse, walkSlice_length p j k hjk hk]
    exact hlen
  have hq₁_pos : ∀ x y : V, Γ.IsNegEdge x y → s(x, y) ∉ q₁.edges := by
    intro x y hneg hmem
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
    rcases hmem with h1 | h2
    · have hb_neg : Γ.IsNegEdge b (p.getVert k) := by
        rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [hneg, hneg.symm]
      exact contra_unique_negEdge_outside_cycle h₁₂ honly_all hb_not hbk_pos hb_neg
    · exact hp_pos x y hneg (hq_edges h2)
  exact contra_shorter_negCycle_append_edge hq₁_path hq₁_len hmin hneg_walk.adj hneg_walk hq₁_pos

/-- Edge-set invariance when reversing `cons h₁₂ p` to `cons h₁₂.symm p.reverse`. -/
lemma sym2_mem_edges_rotate_iff {V : Type*} {G : SimpleGraph V} {v₁ v₂ : V}
    (h₁₂ : G.Adj v₁ v₂) (p : G.Walk v₂ v₁) (e : Sym2 V) :
    e ∈ (SimpleGraph.Walk.cons h₁₂.symm p.reverse).edges ↔
      e ∈ (SimpleGraph.Walk.cons h₁₂ p).edges := by
  simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, SimpleGraph.Walk.edges_reverse,
    List.mem_reverse, Sym2.eq_swap]

/-- Support invariance when reversing `cons h₁₂ p` to `cons h₁₂.symm p.reverse`. -/
lemma mem_support_rotate_rev_iff {V : Type*} {G : SimpleGraph V} {v₁ v₂ : V}
    (h₁₂ : G.Adj v₁ v₂) (p : G.Walk v₂ v₁) (x : V) :
    x ∈ (SimpleGraph.Walk.cons h₁₂.symm p.reverse).support ↔
      x ∈ (SimpleGraph.Walk.cons h₁₂ p).support := by
  simp only [SimpleGraph.Walk.support_cons, List.mem_cons, SimpleGraph.Walk.support_reverse,
    List.mem_reverse]
  constructor
  · rintro (rfl | hx)
    · exact Or.inr p.start_mem_support
    · exact Or.inr hx
  · rintro (rfl | hx)
    · exact Or.inr p.end_mem_support
    · exact Or.inr hx

/-- Sym2 equality between `(a, b)` and `(c, d)` in the same bipartite orientation. -/
lemma sym2_eq_bipartite_same {V : Type*} {X Y : Finset V} (hdisj : Disjoint X Y)
    {a b c d : V} (ha : a ∈ X) (_ : b ∈ Y) (_ : c ∈ X) (hd : d ∈ Y)
    (h : s(a, b) = s(c, d)) : a = c ∧ b = d := by
  rcases Sym2.eq_iff.mp h with h1 | ⟨rfl, -⟩
  · exact h1
  · exact (Finset.disjoint_left.mp hdisj ha hd).elim

/-- Sym2 equality between `(a, b)` and `(c, d)` in swapped bipartite orientations. -/
lemma sym2_eq_bipartite_swap {V : Type*} {X Y : Finset V} (hdisj : Disjoint X Y)
    {a b c d : V} (ha : a ∈ X) (_ : b ∈ Y) (hc : c ∈ Y) (_ : d ∈ X)
    (h : s(a, b) = s(c, d)) : a = d ∧ b = c := by
  rcases Sym2.eq_iff.mp h with ⟨rfl, -⟩ | ⟨h1, h2⟩
  · exact (Finset.disjoint_left.mp hdisj ha hc).elim
  · exact ⟨h1, h2⟩

end CycleCaseHelpers

end Papers.arxiv_2604_14673
