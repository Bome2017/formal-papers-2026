module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elfarouk Harb, "Improved Integrality Gap
   for Multicommodity Flow on Trees", arXiv:2609.07949 (v1), https://arxiv.org/abs/2609.07949.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_07949.Defs

/-!
# Private-Leaf Enlarged Tree and Extended Capacities

This module constructs Harb's private-leaf enlarged tree `enlargedTree` and extended integer
edge capacities `enlargedCap`, proved under standard Lean axioms.

For each labeled request `f ∈ F` with endpoints `s f` and `t f` in a tree `T = (V, E)`, two
distinct private leaves `.inr (f, false)` and `.inr (f, true)` are attached to `.inl (s f)` and
`.inl (t f)`, respectively, with unscaled edge capacity `1` on both private edges. Even when
`s f = t f`, the extended request traverses a nonempty two-edge leaf-to-leaf path
(`uniquePath_enlargedTree_inr_edges`).

## Main declarations

- `Papers.arxiv_2609_07949.enlargedTree`, `Papers.arxiv_2609_07949.enlargedCap`: enlarged
  tree attaching two capacity-one private leaves per request and its extended edge capacities.
- `Papers.arxiv_2609_07949.mem_edgeSet_enlargedTree_iff`: edge-set characterization of
  `enlargedTree T F s t`.
- `Papers.arxiv_2609_07949.isTree_enlargedTree`,
  `Papers.arxiv_2609_07949.card_verts_enlargedTree`,
  `Papers.arxiv_2609_07949.card_edges_enlargedTree`,
  `Papers.arxiv_2609_07949.degree_enlargedTree_inr`,
  `Papers.arxiv_2609_07949.inr_mem_leaves_enlargedTree`,
  `Papers.arxiv_2609_07949.one_le_enlargedCap`,
  `Papers.arxiv_2609_07949.uniquePath_enlargedTree_inr_edges`: structural, cardinality, leaf,
  capacity-positivity, and unique-path edge-list theorems for `enlargedTree`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.07949v1`),
`sec:rounding` (`fig:private`, lines 148--188) and `sec:algorithm` (lines 273--279).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_07949

open SimpleGraph

/-! ### Private-Leaf Enlarged Tree and Extended Capacities -/

section EnlargedTree

variable {V ι : Type*}

private def privateLeafAnchor {F : Finset ι} (s t : ι → V) (p : F × Bool) : V :=
  match p.2 with
  | false => s p.1.1
  | true => t p.1.1

/-- The enlarged tree obtained by attaching two distinct private leaves `(f, false)` (anchored at
`s f.1`) and `(f, true)` (anchored at `t f.1`) for every labeled request `f ∈ F`. -/
def enlargedTree (T : SimpleGraph V) (F : Finset ι) (s t : ι → V) :
    SimpleGraph (V ⊕ (F × Bool)) where
  Adj x y := match x, y with
    | .inl u, .inl v => T.Adj u v
    | .inr p, .inl u => u = match p.2 with | false => s p.1.1 | true => t p.1.1
    | .inl u, .inr p => u = match p.2 with | false => s p.1.1 | true => t p.1.1
    | .inr _, .inr _ => False
  symm := ⟨fun x y h ↦ by
    cases x with
    | inl _ =>
      cases y with
      | inl _ => exact h.symm
      | inr _ => exact h
    | inr _ =>
      cases y with
      | inl _ => exact h
      | inr _ => exact h⟩
  loopless := ⟨fun x h ↦ by
    cases x with
    | inl u => exact T.loopless.irrefl u h
    | inr _ => exact h⟩

/-- Explicit adjacency characterization of `enlargedTree T F s t`. -/
theorem enlargedTree_adj_def (T : SimpleGraph V) (F : Finset ι) (s t : ι → V)
    (x y : V ⊕ (F × Bool)) :
    (enlargedTree T F s t).Adj x y ↔
      match x, y with
      | .inl u, .inl v => T.Adj u v
      | .inr p, .inl u => u = match p.2 with | false => s p.1.1 | true => t p.1.1
      | .inl u, .inr p => u = match p.2 with | false => s p.1.1 | true => t p.1.1
      | .inr _, .inr _ => False := by rfl

@[simp, grind =]
theorem enlargedTree_adj_inl_inl (T : SimpleGraph V) (F : Finset ι) (s t : ι → V) (u v : V) :
    (enlargedTree T F s t).Adj (.inl u) (.inl v) ↔ T.Adj u v := by rfl

@[simp, grind =]
theorem enlargedTree_adj_inr_false_inl (T : SimpleGraph V) (F : Finset ι) (s t : ι → V)
    (f : F) (u : V) :
    (enlargedTree T F s t).Adj (.inr (f, false)) (.inl u) ↔ u = s f.1 := by rfl

@[simp, grind =]
theorem enlargedTree_adj_inl_inr_false (T : SimpleGraph V) (F : Finset ι) (s t : ι → V)
    (u : V) (f : F) :
    (enlargedTree T F s t).Adj (.inl u) (.inr (f, false)) ↔ u = s f.1 := by rfl

@[simp, grind =]
theorem enlargedTree_adj_inr_true_inl (T : SimpleGraph V) (F : Finset ι) (s t : ι → V)
    (f : F) (u : V) :
    (enlargedTree T F s t).Adj (.inr (f, true)) (.inl u) ↔ u = t f.1 := by rfl

@[simp, grind =]
theorem enlargedTree_adj_inl_inr_true (T : SimpleGraph V) (F : Finset ι) (s t : ι → V)
    (u : V) (f : F) :
    (enlargedTree T F s t).Adj (.inl u) (.inr (f, true)) ↔ u = t f.1 := by rfl

@[simp]
theorem not_enlargedTree_adj_inr_inr (T : SimpleGraph V) (F : Finset ι) (s t : ι → V)
    (p q : F × Bool) : ¬(enlargedTree T F s t).Adj (.inr p) (.inr q) := by
  rw [enlargedTree_adj_def]
  exact not_false

@[grind =]
theorem enlargedTree_adj_inr_inr_iff (T : SimpleGraph V) (F : Finset ι) (s t : ι → V)
    (p q : F × Bool) : (enlargedTree T F s t).Adj (.inr p) (.inr q) ↔ False := by
  simp

instance instDecidableRelEnlargedTreeAdj (T : SimpleGraph V) [DecidableEq V]
    [DecidableRel T.Adj] (F : Finset ι) (s t : ι → V) :
    DecidableRel (enlargedTree T F s t).Adj := fun x y ↦
  match x, y with
  | .inl u, .inl v =>
    decidable_of_iff (T.Adj u v) (enlargedTree_adj_inl_inl T F s t u v).symm
  | .inr (f, false), .inl u =>
    decidable_of_iff (u = s f.1) (enlargedTree_adj_inr_false_inl T F s t f u).symm
  | .inr (f, true), .inl u =>
    decidable_of_iff (u = t f.1) (enlargedTree_adj_inr_true_inl T F s t f u).symm
  | .inl u, .inr (f, false) =>
    decidable_of_iff (u = s f.1) (enlargedTree_adj_inl_inr_false T F s t u f).symm
  | .inl u, .inr (f, true) =>
    decidable_of_iff (u = t f.1) (enlargedTree_adj_inl_inr_true T F s t u f).symm
  | .inr p, .inr q =>
    decidable_of_iff False (enlargedTree_adj_inr_inr_iff T F s t p q).symm

private theorem enlargedTree_adj_inr_iff (T : SimpleGraph V) (F : Finset ι) (s t : ι → V)
    (p : F × Bool) (y : V ⊕ (F × Bool)) :
    (enlargedTree T F s t).Adj (.inr p) y ↔ y = .inl (privateLeafAnchor s t p) := by
  cases y with
  | inl u =>
    rcases p with ⟨f, _ | _⟩ <;> simp [privateLeafAnchor]
  | inr q =>
    simp

/-- Edge-set membership characterization for `enlargedTree T F s t`: every edge is either a
lifted edge `s(.inl a, .inl b)` of `T` or one of the two private leaf edges of some `g ∈ F`. -/
theorem mem_edgeSet_enlargedTree_iff {T : SimpleGraph V} {F : Finset ι} {s t : ι → V}
    {e : Sym2 (V ⊕ (F × Bool))} :
    e ∈ (enlargedTree T F s t).edgeSet ↔
      (∃ a b : V, s(a, b) ∈ T.edgeSet ∧ e = s(.inl a, .inl b)) ∨
      (∃ g : F, e = s(.inr (g, false), .inl (s g.1))) ∨
      (∃ g : F, e = s(.inl (t g.1), .inr (g, true))) := by
  induction e using Sym2.ind with
  | _ x y =>
    rw [mem_edgeSet]
    constructor
    · intro hadj
      cases x with
      | inl a =>
        cases y with
        | inl b =>
          rw [enlargedTree_adj_inl_inl] at hadj
          exact Or.inl ⟨a, b, T.mem_edgeSet.mpr hadj, rfl⟩
        | inr q =>
          rcases q with ⟨g, _ | _⟩
          · rw [enlargedTree_adj_inl_inr_false] at hadj
            subst hadj
            exact Or.inr (Or.inl ⟨g, Sym2.eq_swap⟩)
          · rw [enlargedTree_adj_inl_inr_true] at hadj
            subst hadj
            exact Or.inr (Or.inr ⟨g, rfl⟩)
      | inr q =>
        cases y with
        | inl b =>
          rcases q with ⟨g, _ | _⟩
          · rw [enlargedTree_adj_inr_false_inl] at hadj
            subst hadj
            exact Or.inr (Or.inl ⟨g, rfl⟩)
          · rw [enlargedTree_adj_inr_true_inl] at hadj
            subst hadj
            exact Or.inr (Or.inr ⟨g, Sym2.eq_swap⟩)
        | inr q' =>
          exact (not_enlargedTree_adj_inr_inr T F s t q q' hadj).elim
    · rintro (⟨a, b, hab, heq⟩ | ⟨g, heq⟩ | ⟨g, heq⟩)
      · rw [← mem_edgeSet, heq]
        exact hab
      · rw [← mem_edgeSet, heq, mem_edgeSet, enlargedTree_adj_inr_false_inl]
      · rw [← mem_edgeSet, heq, mem_edgeSet, enlargedTree_adj_inl_inr_true]

/-- Attaching private leaves to any tree `T` produces a tree. -/
theorem isTree_enlargedTree {T : SimpleGraph V} (hT : T.IsTree) (F : Finset ι) (s t : ι → V) :
    (enlargedTree T F s t).IsTree := by
  let G := enlargedTree T F s t
  let inlHom : T →g G := ⟨Sum.inl, fun h ↦ (enlargedTree_adj_inl_inl T F s t _ _).mpr h⟩
  have hconn : G.Connected := by
    obtain ⟨r⟩ := hT.connected.nonempty
    refine (connected_iff G).mpr ⟨fun x y ↦ ?_, ⟨.inl r⟩⟩
    have hreach_inl : ∀ v : V, G.Reachable (.inl r) (.inl v) := fun v ↦
      ⟨(hT.uniquePath r v).map inlHom⟩
    have hreach_any : ∀ z : V ⊕ (F × Bool), G.Reachable (.inl r) z := fun z ↦ by
      cases z with
      | inl v => exact hreach_inl v
      | inr p =>
        have hadj : G.Adj (.inl (privateLeafAnchor s t p)) (.inr p) :=
          ((enlargedTree_adj_inr_iff T F s t p _).mpr rfl).symm
        exact (hreach_inl _).trans hadj.reachable
    exact (hreach_any x).symm.trans (hreach_any y)
  refine ⟨hconn, isAcyclic_iff_forall_adj_isBridge.mpr fun x y hxy ↦ ?_⟩
  rw [isBridge_iff]
  have hiso_inr : ∀ (p : F × Bool) {a z : V ⊕ (F × Bool)},
      (G.deleteEdges {s(.inr p, .inl (privateLeafAnchor s t p))}).Walk a z →
      a = .inr p → z = .inr p := by
    intro p a z w ha
    induction w with
    | nil => exact ha
    | @cons a₁ a₂ _ hadj _ _ =>
      subst ha
      rw [deleteEdges_adj] at hadj
      have ha₂ : a₂ = .inl (privateLeafAnchor s t p) :=
        (enlargedTree_adj_inr_iff T F s t p a₂).mp hadj.1
      exact (hadj.2 (by simp [ha₂])).elim
  let ret : V ⊕ (F × Bool) → V := fun z ↦ match z with
    | .inl v => v
    | .inr p => privateLeafAnchor s t p
  cases x with
  | inl u =>
    cases y with
    | inl v =>
      rintro ⟨w⟩
      have huv : T.Adj u v := (enlargedTree_adj_inl_inl T F s t u v).mp hxy
      have hproj : ∀ {z₁ z₂ : V ⊕ (F × Bool)},
          (G.deleteEdges {s(.inl u, .inl v)}).Walk z₁ z₂ →
          (T.deleteEdges {s(u, v)}).Reachable (ret z₁) (ret z₂) := by
        intro z₁ z₂ q
        induction q with
        | nil => exact Reachable.rfl
        | @cons a₁ a₂ _ hadj _ ih =>
          rw [deleteEdges_adj] at hadj
          cases a₁ with
          | inl u₁ =>
            cases a₂ with
            | inl u₂ =>
              have hadj₁₂ : T.Adj u₁ u₂ := (enlargedTree_adj_inl_inl T F s t u₁ u₂).mp hadj.1
              have hne_e : s(u₁, u₂) ≠ s(u, v) := fun heq ↦
                hadj.2 (Set.mem_singleton_iff.mpr (congrArg (Sym2.map Sum.inl) heq))
              have hadj_del : (T.deleteEdges {s(u, v)}).Adj u₁ u₂ :=
                deleteEdges_adj.mpr ⟨hadj₁₂, Set.mem_singleton_iff.not.mpr hne_e⟩
              exact hadj_del.reachable.trans ih
            | inr p₂ =>
              have hu₁ : u₁ = privateLeafAnchor s t p₂ :=
                Sum.inl_injective ((enlargedTree_adj_inr_iff T F s t p₂ _).mp hadj.1.symm)
              simpa [ret, hu₁] using ih
          | inr p₁ =>
            have ha₂ : a₂ = .inl (privateLeafAnchor s t p₁) :=
              (enlargedTree_adj_inr_iff T F s t p₁ a₂).mp hadj.1
            subst ha₂
            exact ih
      exact (isBridge_iff.mp (hT.isBridge_of_adj huv)) (hproj w)
    | inr p =>
      rintro hr
      have hu : u = privateLeafAnchor s t p :=
        Sum.inl_injective ((enlargedTree_adj_inr_iff T F s t p _).mp hxy.symm)
      subst hu
      have hsym : G.deleteEdges {s(.inl (privateLeafAnchor s t p), .inr p)} =
          G.deleteEdges {s(.inr p, .inl (privateLeafAnchor s t p))} := by
        rw [Sym2.eq_swap]
      rw [hsym] at hr
      obtain ⟨w⟩ := hr.symm
      exact Sum.inl_ne_inr (hiso_inr p w rfl)
  | inr p =>
    rintro ⟨w⟩
    have hy : y = .inl (privateLeafAnchor s t p) :=
      (enlargedTree_adj_inr_iff T F s t p y).mp hxy
    subst hy
    exact Sum.inl_ne_inr (hiso_inr p w rfl)

/-- Vertex count of `enlargedTree T F s t`: `|V| + 2 * |F|`. -/
theorem card_verts_enlargedTree [Fintype V] (F : Finset ι) :
    Fintype.card (V ⊕ (F × Bool)) = Fintype.card V + 2 * F.card := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, mul_comm 2]

/-- Edge count of `enlargedTree T F s t`: `|E(T)| + 2 * |F|`. -/
theorem card_edges_enlargedTree [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (F : Finset ι) (s t : ι → V) :
    (enlargedTree T F s t).edgeFinset.card = T.edgeFinset.card + 2 * F.card := by
  have hv_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hT.connected.nonempty
  have he1 := hT.card_edgeFinset
  have he2 := (isTree_enlargedTree hT F s t).card_edgeFinset
  have hv2 := card_verts_enlargedTree (V := V) F
  omega

/-- Every private vertex `.inr p` has degree `1` in `enlargedTree T F s t`. -/
theorem degree_enlargedTree_inr [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (F : Finset ι) (s t : ι → V) (p : F × Bool) :
    (enlargedTree T F s t).degree (.inr p) = 1 := by
  rw [degree_eq_one_iff_existsUnique_adj]
  exact ⟨.inl (privateLeafAnchor s t p),
    (enlargedTree_adj_inr_iff T F s t p _).mpr rfl,
    fun y hy ↦ (enlargedTree_adj_inr_iff T F s t p y).mp hy⟩

/-- Every private vertex `.inr p` is a leaf of `enlargedTree T F s t`. -/
theorem inr_mem_leaves_enlargedTree [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (F : Finset ι) (s t : ι → V) (p : F × Bool) :
    Sum.inr p ∈ (enlargedTree T F s t).leaves :=
  (enlargedTree T F s t).mem_leaves_iff.mpr (degree_enlargedTree_inr T F s t p)

/-- Extended integer edge capacities on `enlargedTree T F s t`, retaining `u s(a, b)` on original
edges `s(.inl a, .inl b)` and assigning capacity `1` to all private leaf edges. -/
def enlargedCap {F : Finset ι} (u : Sym2 V → ℕ) : Sym2 (V ⊕ (F × Bool)) → ℕ :=
  Sym2.lift ⟨fun x y ↦ match x, y with
      | .inl a, .inl b => u s(a, b)
      | _, _ => 1,
    fun x y ↦ by
      cases x with
      | inl a =>
        cases y with
        | inl b => exact congrArg u Sym2.eq_swap
        | inr _ => rfl
      | inr _ =>
        cases y <;> rfl⟩

/-- Explicit `Sym2.lift` definition of `enlargedCap`. -/
theorem enlargedCap_def {F : Finset ι} (u : Sym2 V → ℕ) (e : Sym2 (V ⊕ (F × Bool))) :
    enlargedCap u e =
      Sym2.lift ⟨fun x y ↦ match x, y with
          | .inl a, .inl b => u s(a, b)
          | _, _ => 1,
        fun x y ↦ by
          cases x with
          | inl a =>
            cases y with
            | inl b => exact congrArg u Sym2.eq_swap
            | inr _ => rfl
          | inr _ =>
            cases y <;> rfl⟩ e := by rfl

@[simp, grind =]
theorem enlargedCap_inl_inl {F : Finset ι} (u : Sym2 V → ℕ) (a b : V) :
    enlargedCap (F := F) u s(.inl a, .inl b) = u s(a, b) := by rfl

@[simp, grind =]
theorem enlargedCap_inr_left {F : Finset ι} (u : Sym2 V → ℕ) (p : F × Bool)
    (y : V ⊕ (F × Bool)) : enlargedCap u s(.inr p, y) = 1 := by rfl

@[simp, grind =]
theorem enlargedCap_inr_right {F : Finset ι} (u : Sym2 V → ℕ) (x : V ⊕ (F × Bool))
    (p : F × Bool) : enlargedCap u s(x, .inr p) = 1 := by
  rw [enlargedCap_def]
  cases x <;> rfl

/-- If every edge of `T` has capacity at least `1`, then every edge of `enlargedTree T F s t`
has extended capacity `enlargedCap u e ≥ 1`. -/
theorem one_le_enlargedCap {T : SimpleGraph V} {F : Finset ι} {s t : ι → V} {u : Sym2 V → ℕ}
    (hu : ∀ e ∈ T.edgeSet, 1 ≤ u e) {e : Sym2 (V ⊕ (F × Bool))}
    (he : e ∈ (enlargedTree T F s t).edgeSet) : 1 ≤ enlargedCap u e := by
  rcases mem_edgeSet_enlargedTree_iff.mp he with ⟨a, b, hab, rfl⟩ | ⟨g, rfl⟩ | ⟨g, rfl⟩
  · rw [enlargedCap_inl_inl]
    exact hu s(a, b) hab
  · simp
  · simp

/-- Exact edge list of the unique path between `.inr (f, false)` and `.inr (f, true)` in
`enlargedTree T F s t`: the two private capacity-one edges framing the lifted original path. -/
theorem uniquePath_enlargedTree_inr_edges {T : SimpleGraph V} (hT : T.IsTree) (F : Finset ι)
    (s t : ι → V) (f : F) :
    ((isTree_enlargedTree hT F s t).uniquePath (.inr (f, false)) (.inr (f, true))).edges =
      s(.inr (f, false), .inl (s f.1)) ::
        (((hT.uniquePath (s f.1) (t f.1)).edges.map (Sym2.map Sum.inl)) ++
          [s(.inl (t f.1), .inr (f, true))]) := by
  let inlHom : T →g enlargedTree T F s t :=
    ⟨Sum.inl, fun h ↦ (enlargedTree_adj_inl_inl T F s t _ _).mpr h⟩
  have hinl_coe : (inlHom : V → V ⊕ (F × Bool)) = Sum.inl := rfl
  have hadj_s : (enlargedTree T F s t).Adj (.inr (f, false)) (.inl (s f.1)) :=
    (enlargedTree_adj_inr_false_inl T F s t f (s f.1)).mpr rfl
  have hadj_t : (enlargedTree T F s t).Adj (.inl (t f.1)) (.inr (f, true)) :=
    (enlargedTree_adj_inl_inr_true T F s t (t f.1) f).mpr rfl
  let mid := (hT.uniquePath (s f.1) (t f.1)).map inlHom
  let tail := mid.concat hadj_t
  let full := Walk.cons hadj_s tail
  have hnodup_mid : mid.support.Nodup := by
    rw [Walk.support_map, hinl_coe]
    exact (List.nodup_map_iff Sum.inl_injective).mpr (hT.uniquePath_isPath _ _).support_nodup
  have hnot_true_mid : Sum.inr (f, true) ∉ mid.support := by
    rw [Walk.support_map, hinl_coe]
    simp
  have hnodup_tail : tail.support.Nodup := by
    rw [Walk.support_concat, List.nodup_append]
    refine ⟨hnodup_mid, List.nodup_singleton _, fun z hz₁ w hw ↦ ?_⟩
    rcases List.mem_singleton.mp hw with rfl
    rintro rfl
    exact hnot_true_mid hz₁
  have hnot_false_tail : Sum.inr (f, false) ∉ tail.support := by
    rw [Walk.support_concat, List.mem_append, Walk.support_map, hinl_coe]
    simp
  have hpath_full : full.IsPath := by
    rw [Walk.isPath_def, Walk.support_cons]
    exact List.nodup_cons.mpr ⟨hnot_false_tail, hnodup_tail⟩
  rw [← (isTree_enlargedTree hT F s t).uniquePath_eq_of_isPath hpath_full]
  simp [full, tail, mid, Walk.edges_concat, Walk.edges_map, hinl_coe]

end EnlargedTree

end Papers.arxiv_2609_07949
