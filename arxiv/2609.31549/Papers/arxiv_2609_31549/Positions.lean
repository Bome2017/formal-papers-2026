module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zak Smith, "2-colouring shift-chains",
   arXiv:2609.31549, https://arxiv.org/abs/2609.31549v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_31549.Switches

/-!
# Edge-Wall Containment, Positions, and Well-Spread Colorings

This module develops edge-wall containment and strict ordering relations, edge switch sets and
switch counts, `k`-well-spread colorings, monochromatic hyperedges, wall positions `(1, 2)`,
`(2, 3)`, and `(3, 4)` inside `4`-edges, and `(i, i + 1)`-edges on ordered vertices `Fin n`.

## Main declarations

- **Edge-wall containment and strict orderings**:
  - `Papers.arxiv_2609_31549.EdgeContainsWall`, `Papers.arxiv_2609_31549.WallLtEdge`,
    `Papers.arxiv_2609_31549.EdgeLtWall`: edge-wall containment, strict left/right orderings,
    endpoint characterizations via `orderEmbOfFin`, trichotomy, interiority, and intervals.
- **Edge switches, `k`-well-spread colorings, and monochromatic hyperedges**:
  - `Papers.arxiv_2609_31549.edgeSwitches`, `Papers.arxiv_2609_31549.switchCount`,
    `Papers.arxiv_2609_31549.IsWellSpread`, `Papers.arxiv_2609_31549.IsMonochromatic`,
    `Papers.arxiv_2609_31549.monochromaticEdges`: switches inside an edge, switch counts,
    `k`-well-spread colorings, monochromatic hyperedges, and proper-coloring equivalence.
- **Positions `(1, 2)`, `(2, 3)`, `(3, 4)` and `(i, i + 1)`-edges**:
  - `Papers.arxiv_2609_31549.HasPosition`, `Papers.arxiv_2609_31549.posSwitches`,
    `Papers.arxiv_2609_31549.isMonochromatic_iff_forall_even_posSwitches`,
    `Papers.arxiv_2609_31549.IsPosEdge`,
    `Papers.arxiv_2609_31549.isPosEdge_iff_switchCount_eq_two`,
    `Papers.arxiv_2609_31549.existsUnique_isPosEdge_of_isWellSpread_three`: wall positions
    `Fin 3` in a `4`-edge, parity characterization of monochromatic `4`-edges, `(i, i + 1)`-edges,
    and unique position classification in `3`-well-spread colorings.

## Source correspondence

Coverage of `main.tex`:
- Edge-wall relations $e_1 < x < e_4$, $x < \vec{e}$, $\vec{e} < x$, and interval of walls in an
  edge: `Papers.arxiv_2609_31549.EdgeContainsWall`, `Papers.arxiv_2609_31549.WallLtEdge`,
  `Papers.arxiv_2609_31549.EdgeLtWall`,
  `Papers.arxiv_2609_31549.edgeContainsWall_iff_orderEmbOfFin`,
  `Papers.arxiv_2609_31549.wallLtEdge_or_edgeContainsWall_or_edgeLtWall`,
  `Papers.arxiv_2609_31549.isInterval_edgeContainsWall`.
- Positions $(i, i + 1)$ in a $4$-edge, switch set $S_c(\vec{e})$, switch count $|S_c(\vec{e})|$,
  and parity characterization of monochromatic $4$-edges:
  `Papers.arxiv_2609_31549.HasPosition`, `Papers.arxiv_2609_31549.edgeSwitches`,
  `Papers.arxiv_2609_31549.switchCount`, `Papers.arxiv_2609_31549.posSwitches`,
  `Papers.arxiv_2609_31549.edgeContainsWall_iff_existsUnique_hasPosition`,
  `Papers.arxiv_2609_31549.switchCount_eq_sum_card_posSwitches`,
  `Papers.arxiv_2609_31549.isMonochromatic_iff_forall_even_posSwitches`.
- $k$-well-spread colorings, monochromatic edge set $M(c)$, $(i, i + 1)$-edges, and classification
  of monochromatic edges in $3$-well-spread colorings:
  `Papers.arxiv_2609_31549.IsWellSpread`, `Papers.arxiv_2609_31549.IsMonochromatic`,
  `Papers.arxiv_2609_31549.monochromaticEdges`,
  `Papers.arxiv_2609_31549.isProperColoring_iff_monochromaticEdges_eq_empty`,
  `Papers.arxiv_2609_31549.IsPosEdge`,
  `Papers.arxiv_2609_31549.isPosEdge_iff_switchCount_eq_two`,
  `Papers.arxiv_2609_31549.existsUnique_isPosEdge_of_isWellSpread_three`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2609_31549

/-! ### Edge-wall containment, positions `(i, i + 1)`, `k`-well-spread, and `(i, i + 1)`-edges -/

section EdgeWalls

variable {n : ℕ}

/-- A hyperedge `e : Finset (Fin n)` *contains* a wall `x : Wall n` if `e` has both a vertex
strictly to the left of `x` and a vertex strictly to the right of `x`. -/
@[expose]
def EdgeContainsWall (e : Finset (Fin n)) (x : Wall n) : Prop :=
  (∃ u ∈ e, VertexLtWall u x) ∧ (∃ v ∈ e, WallLtVertex x v)

/-- Strict comparison `x < e` meaning `e` is nonempty and every vertex of `e` lies strictly right
of `x`. -/
@[expose]
def WallLtEdge (x : Wall n) (e : Finset (Fin n)) : Prop :=
  e.Nonempty ∧ ∀ v ∈ e, WallLtVertex x v

/-- Strict comparison `e < x` meaning `e` is nonempty and every vertex of `e` lies strictly left
of `x`. -/
@[expose]
def EdgeLtWall (e : Finset (Fin n)) (x : Wall n) : Prop :=
  e.Nonempty ∧ ∀ v ∈ e, VertexLtWall v x

lemma edgeContainsWall_def (e : Finset (Fin n)) (x : Wall n) :
    EdgeContainsWall e x ↔ (∃ u ∈ e, VertexLtWall u x) ∧ (∃ v ∈ e, WallLtVertex x v) := Iff.rfl

lemma wallLtEdge_def (x : Wall n) (e : Finset (Fin n)) :
    WallLtEdge x e ↔ e.Nonempty ∧ ∀ v ∈ e, WallLtVertex x v := Iff.rfl

lemma edgeLtWall_def (e : Finset (Fin n)) (x : Wall n) :
    EdgeLtWall e x ↔ e.Nonempty ∧ ∀ v ∈ e, VertexLtWall v x := Iff.rfl

/-- Decidability of `EdgeContainsWall e`. -/
instance instDecidablePredEdgeContainsWall (e : Finset (Fin n)) :
    DecidablePred (EdgeContainsWall e) := fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- Decidability of `WallLtEdge`. -/
instance instDecidableRelWallLtEdge (n : ℕ) : DecidableRel (WallLtEdge (n := n)) :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- Decidability of `EdgeLtWall`. -/
instance instDecidableRelEdgeLtWall (n : ℕ) : DecidableRel (EdgeLtWall (n := n)) :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

theorem edgeContainsWall_iff_min'_max' {e : Finset (Fin n)} (he : e.Nonempty) {x : Wall n} :
    EdgeContainsWall e x ↔ VertexLtWall (e.min' he) x ∧ WallLtVertex x (e.max' he) :=
  ⟨fun ⟨⟨u, hu, hux⟩, ⟨v, hv, hxv⟩⟩ ↦
      ⟨hux.of_le_left (e.min'_le u hu), hxv.trans_le (e.le_max' v hv)⟩,
    fun ⟨hmin, hmax⟩ ↦ ⟨⟨e.min' he, e.min'_mem he, hmin⟩, ⟨e.max' he, e.max'_mem he, hmax⟩⟩⟩

theorem wallLtEdge_iff_min' {e : Finset (Fin n)} (he : e.Nonempty) {x : Wall n} :
    WallLtEdge x e ↔ WallLtVertex x (e.min' he) :=
  ⟨fun h ↦ h.2 _ (e.min'_mem he), fun h ↦ ⟨he, fun v hv ↦ h.trans_le (e.min'_le v hv)⟩⟩

theorem edgeLtWall_iff_max' {e : Finset (Fin n)} (he : e.Nonempty) {x : Wall n} :
    EdgeLtWall e x ↔ VertexLtWall (e.max' he) x :=
  ⟨fun h ↦ h.2 _ (e.max'_mem he), fun h ↦ ⟨he, fun v hv ↦ h.of_le_left (e.le_max' v hv)⟩⟩

/-- Endpoint characterization of `EdgeContainsWall` using `e.orderEmbOfFin`. -/
theorem edgeContainsWall_iff_orderEmbOfFin {r : ℕ} {e : Finset (Fin n)} (he : #e = r)
    (hr : 1 ≤ r) {x : Wall n} :
    EdgeContainsWall e x ↔ VertexLtWall (e.orderEmbOfFin he ⟨0, hr⟩) x ∧
      WallLtVertex x (e.orderEmbOfFin he ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩) := by
  have hne : e.Nonempty := Finset.card_pos.mp (he ▸ hr)
  rw [edgeContainsWall_iff_min'_max' hne, Finset.orderEmbOfFin_zero he hr,
    Finset.orderEmbOfFin_last he hr]

/-- Endpoint characterization of `WallLtEdge` using `e.orderEmbOfFin`. -/
theorem wallLtEdge_iff_orderEmbOfFin {r : ℕ} {e : Finset (Fin n)} (he : #e = r) (hr : 1 ≤ r)
    {x : Wall n} : WallLtEdge x e ↔ WallLtVertex x (e.orderEmbOfFin he ⟨0, hr⟩) := by
  have hne : e.Nonempty := Finset.card_pos.mp (he ▸ hr)
  rw [wallLtEdge_iff_min' hne, Finset.orderEmbOfFin_zero he hr]

/-- Endpoint characterization of `EdgeLtWall` using `e.orderEmbOfFin`. -/
theorem edgeLtWall_iff_orderEmbOfFin {r : ℕ} {e : Finset (Fin n)} (he : #e = r) (hr : 1 ≤ r)
    {x : Wall n} :
    EdgeLtWall e x ↔ VertexLtWall (e.orderEmbOfFin he ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩) x := by
  have hne : e.Nonempty := Finset.card_pos.mp (he ▸ hr)
  rw [edgeLtWall_iff_max' hne, Finset.orderEmbOfFin_last he hr]

theorem edgeContainsWall_iff_four {e : Finset (Fin n)} (he : #e = 4) {x : Wall n} :
    EdgeContainsWall e x ↔
      VertexLtWall (e.orderEmbOfFin he 0) x ∧ WallLtVertex x (e.orderEmbOfFin he 3) :=
  edgeContainsWall_iff_orderEmbOfFin he (by decide)

theorem wallLtEdge_iff_four {e : Finset (Fin n)} (he : #e = 4) {x : Wall n} :
    WallLtEdge x e ↔ WallLtVertex x (e.orderEmbOfFin he 0) :=
  wallLtEdge_iff_orderEmbOfFin he (by decide)

theorem edgeLtWall_iff_four {e : Finset (Fin n)} (he : #e = 4) {x : Wall n} :
    EdgeLtWall e x ↔ VertexLtWall (e.orderEmbOfFin he 3) x :=
  edgeLtWall_iff_orderEmbOfFin he (by decide)

/-- `WallLtEdge x e` and `EdgeContainsWall e x` are mutually exclusive. -/
theorem WallLtEdge.not_edgeContainsWall {x : Wall n} {e : Finset (Fin n)}
    (h : WallLtEdge x e) : ¬ EdgeContainsWall e x :=
  fun ⟨⟨u, hu, hux⟩, _⟩ ↦ not_vertexLtWall.mpr (h.2 u hu) hux

/-- `WallLtEdge x e` and `EdgeLtWall e x` are mutually exclusive. -/
theorem WallLtEdge.not_edgeLtWall {x : Wall n} {e : Finset (Fin n)} (h : WallLtEdge x e) :
    ¬ EdgeLtWall e x :=
  fun ⟨⟨u, hu⟩, hlt⟩ ↦ not_vertexLtWall.mpr (h.2 u hu) (hlt u hu)

/-- `EdgeContainsWall e x` and `WallLtEdge x e` are mutually exclusive. -/
theorem EdgeContainsWall.not_wallLtEdge {e : Finset (Fin n)} {x : Wall n}
    (h : EdgeContainsWall e x) : ¬ WallLtEdge x e := fun h' ↦ h'.not_edgeContainsWall h

/-- `EdgeContainsWall e x` and `EdgeLtWall e x` are mutually exclusive. -/
theorem EdgeContainsWall.not_edgeLtWall {e : Finset (Fin n)} {x : Wall n}
    (h : EdgeContainsWall e x) : ¬ EdgeLtWall e x :=
  fun ⟨_, hlt⟩ ↦ let ⟨_, v, hv, hxv⟩ := h; not_vertexLtWall.mpr hxv (hlt v hv)

/-- `EdgeLtWall e x` and `WallLtEdge x e` are mutually exclusive. -/
theorem EdgeLtWall.not_wallLtEdge {e : Finset (Fin n)} {x : Wall n} (h : EdgeLtWall e x) :
    ¬ WallLtEdge x e := fun h' ↦ h'.not_edgeLtWall h

/-- `EdgeLtWall e x` and `EdgeContainsWall e x` are mutually exclusive. -/
theorem EdgeLtWall.not_edgeContainsWall {e : Finset (Fin n)} {x : Wall n}
    (h : EdgeLtWall e x) : ¬ EdgeContainsWall e x := fun h' ↦ h'.not_edgeLtWall h

/-- **Edge-wall trichotomy.** Relative to any nonempty edge `e`, every wall `x` satisfies
`WallLtEdge x e`, `EdgeContainsWall e x`, or `EdgeLtWall e x`. -/
theorem wallLtEdge_or_edgeContainsWall_or_edgeLtWall {e : Finset (Fin n)} (he : e.Nonempty)
    (x : Wall n) : WallLtEdge x e ∨ EdgeContainsWall e x ∨ EdgeLtWall e x := by
  rcases vertexLtWall_or_wallLtVertex (e.min' he) x with hmin | hmin
  · rcases vertexLtWall_or_wallLtVertex (e.max' he) x with hmax | hmax
    · exact Or.inr (Or.inr ((edgeLtWall_iff_max' he).mpr hmax))
    · exact Or.inr (Or.inl ((edgeContainsWall_iff_min'_max' he).mpr ⟨hmin, hmax⟩))
  · exact Or.inl ((wallLtEdge_iff_min' he).mpr hmin)

theorem not_edgeContainsWall_iff {e : Finset (Fin n)} (he : e.Nonempty) {x : Wall n} :
    ¬ EdgeContainsWall e x ↔ WallLtEdge x e ∨ EdgeLtWall e x := by
  refine ⟨fun hnot ↦ ?_, fun h ↦ h.elim WallLtEdge.not_edgeContainsWall
    EdgeLtWall.not_edgeContainsWall⟩
  rcases wallLtEdge_or_edgeContainsWall_or_edgeLtWall he x with h | h | h
  · exact Or.inl h
  · exact (hnot h).elim
  · exact Or.inr h

/-- Every wall contained in a hyperedge is an interior wall. -/
theorem EdgeContainsWall.isInterior {e : Finset (Fin n)} {x : Wall n}
    (h : EdgeContainsWall e x) : x.IsInterior :=
  let ⟨⟨u, _, hux⟩, ⟨v, _, hxv⟩⟩ := h
  ⟨(bot_lt_wallAfter u).trans_le (vertexLtWall_iff_wallAfter_le.mp hux),
    (wallLtVertex_iff_le_wallBefore.mp hxv).trans_lt (wallBefore_lt_top v)⟩

/-- Order-convexity of `EdgeContainsWall e`: if `e` contains `x` and `z` and `x ≤ y ≤ z`, then `e`
contains `y`. -/
theorem edgeContainsWall_of_le_of_le {e : Finset (Fin n)} {x y z : Wall n}
    (hx : EdgeContainsWall e x) (hz : EdgeContainsWall e z) (hxy : x ≤ y) (hyz : y ≤ z) :
    EdgeContainsWall e y :=
  let ⟨⟨u, hu, hux⟩, _⟩ := hx; let ⟨_, ⟨v, hv, hzv⟩⟩ := hz
  ⟨⟨u, hu, hux.trans_le hxy⟩, ⟨v, hv, hzv.of_le_left hyz⟩⟩

/-- For any edge `e` of cardinality at least `2`, the set of walls contained in `e` forms a
nonempty closed wall interval. -/
theorem isInterval_edgeContainsWall {e : Finset (Fin n)} (he : 2 ≤ #e) :
    Wall.IsInterval {x : Wall n | EdgeContainsWall e x} := by
  have hne : e.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card_iff_nontrivial.mp (by omega : 1 < #e)
  have hlt : e.min' hne < e.max' hne := by
    rcases lt_trichotomy a b with h | rfl | h
    · exact (e.min'_le a ha).trans_lt (h.trans_le (e.le_max' b hb))
    · exact (hab rfl).elim
    · exact (e.min'_le b hb).trans_lt (h.trans_le (e.le_max' a ha))
  refine ⟨wallAfter (e.min' hne), wallBefore (e.max' hne),
    wallAfter_le_wallBefore_iff.mpr hlt, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, edgeContainsWall_iff_min'_max' hne, vertexLtWall_iff_wallAfter_le,
    wallLtVertex_iff_le_wallBefore, Set.mem_Icc]

/-- The *switch set* `S_c(e)` of `e : Finset (Fin n)` in `c`: switches of `c` contained in `e`. -/
@[expose]
def edgeSwitches (c : Fin n → Bool) (e : Finset (Fin n)) : Finset (Wall n) :=
  (switchesOfColoring c).filter (EdgeContainsWall e)

lemma edgeSwitches_def (c : Fin n → Bool) (e : Finset (Fin n)) :
    edgeSwitches c e = (switchesOfColoring c).filter (EdgeContainsWall e) := rfl

@[simp, grind =]
theorem mem_edgeSwitches_iff {c : Fin n → Bool} {e : Finset (Fin n)} {x : Wall n} :
    x ∈ edgeSwitches c e ↔ x ∈ switchesOfColoring c ∧ EdgeContainsWall e x := Finset.mem_filter

@[simp]
theorem edgeSwitches_coloringOfSwitches (S : Finset (Wall n)) (e : Finset (Fin n)) :
    edgeSwitches (coloringOfSwitches S) e = S.filter (EdgeContainsWall e) := by
  ext x
  simp only [mem_edgeSwitches_iff, switchesOfColoring_coloringOfSwitches,
    ← filter_isInterior_eq_sdiff, Finset.mem_filter]
  exact ⟨fun ⟨⟨hxS, _⟩, hxe⟩ ↦ ⟨hxS, hxe⟩, fun ⟨hxS, hxe⟩ ↦ ⟨⟨hxS, hxe.isInterior⟩, hxe⟩⟩

/-- The *switch count* `|S_c(e)|` of `e : Finset (Fin n)` in `c`. -/
@[expose]
def switchCount (c : Fin n → Bool) (e : Finset (Fin n)) : ℕ := #(edgeSwitches c e)

lemma switchCount_def (c : Fin n → Bool) (e : Finset (Fin n)) :
    switchCount c e = #(edgeSwitches c e) := rfl

@[simp]
theorem switchCount_coloringOfSwitches (S : Finset (Wall n)) (e : Finset (Fin n)) :
    switchCount (coloringOfSwitches S) e = #(S.filter (EdgeContainsWall e)) := by
  rw [switchCount_def, edgeSwitches_coloringOfSwitches]

/-- A finset `e : Finset (Fin n)` is *monochromatic* under `c : Fin n → Bool` if `c` assigns the
same color to all vertices of `e`. -/
@[expose]
def IsMonochromatic (c : Fin n → Bool) (e : Finset (Fin n)) : Prop :=
  ∀ u ∈ e, ∀ v ∈ e, c u = c v

lemma isMonochromatic_def (c : Fin n → Bool) (e : Finset (Fin n)) :
    IsMonochromatic c e ↔ ∀ u ∈ e, ∀ v ∈ e, c u = c v := Iff.rfl

/-- Decidability of `IsMonochromatic c`. -/
instance instDecidablePredIsMonochromatic (c : Fin n → Bool) :
    DecidablePred (IsMonochromatic c) := fun _ ↦ inferInstanceAs (Decidable (∀ _ ∈ _, _))

theorem not_isMonochromatic_iff {c : Fin n → Bool} {e : Finset (Fin n)} :
    ¬ IsMonochromatic c e ↔ ∃ u ∈ e, ∃ v ∈ e, c u ≠ c v := by
  rw [isMonochromatic_def]; push Not; rfl

end EdgeWalls

/-- A two-coloring `c : Fin n → Bool` is *`k`-well-spread* on `H` if every edge `e ∈ H.edges` has
at least `1` and at most `k` switches in `c`. -/
@[expose]
def IsWellSpread {r n : ℕ} (H : TauCeti.UniformHypergraph r (Fin n)) (c : Fin n → Bool)
    (k : ℕ) : Prop := ∀ e ∈ H.edges, 1 ≤ switchCount c e ∧ switchCount c e ≤ k

lemma isWellSpread_def {r n : ℕ} (H : TauCeti.UniformHypergraph r (Fin n)) (c : Fin n → Bool)
    (k : ℕ) : IsWellSpread H c k ↔ ∀ e ∈ H.edges, 1 ≤ switchCount c e ∧ switchCount c e ≤ k :=
  Iff.rfl

/-- Upper-bound monotonicity of `IsWellSpread`: if `k ≤ k'`, any `k`-well-spread coloring is
`k'`-well-spread. -/
theorem IsWellSpread.mono {r n k k' : ℕ} {H : TauCeti.UniformHypergraph r (Fin n)}
    {c : Fin n → Bool} (hkk' : k ≤ k') (h : IsWellSpread H c k) : IsWellSpread H c k' :=
  fun e he ↦ ⟨(h e he).1, (h e he).2.trans hkk'⟩

/-- The finset `M(c)` of all hyperedges of `H` that are monochromatic under `c`. -/
@[expose]
def monochromaticEdges {r n : ℕ} (H : TauCeti.UniformHypergraph r (Fin n))
    (c : Fin n → Bool) : Finset (Finset (Fin n)) := H.edges.filter (IsMonochromatic c)

lemma monochromaticEdges_def {r n : ℕ} (H : TauCeti.UniformHypergraph r (Fin n))
    (c : Fin n → Bool) : monochromaticEdges H c = H.edges.filter (IsMonochromatic c) := rfl

@[simp, grind =]
theorem mem_monochromaticEdges_iff {r n : ℕ} {H : TauCeti.UniformHypergraph r (Fin n)}
    {c : Fin n → Bool} {e : Finset (Fin n)} :
    e ∈ monochromaticEdges H c ↔ e ∈ H.edges ∧ IsMonochromatic c e := Finset.mem_filter

theorem isProperColoring_iff_forall_not_isMonochromatic {r n : ℕ}
    {H : TauCeti.UniformHypergraph r (Fin n)} {c : Fin n → Bool} :
    H.toHypergraph.IsProperColoring c ↔ ∀ e ∈ H.edges, ¬ IsMonochromatic c e := by
  rw [Hypergraph.isProperColoring_def, TauCeti.UniformHypergraph.toHypergraph_edgeSet]
  constructor
  · intro h e he; rw [not_isMonochromatic_iff]; simpa using h (e : Set (Fin n)) ⟨e, he, rfl⟩
  · rintro h _ ⟨e, he, rfl⟩; simpa [not_isMonochromatic_iff] using h e he

/-- `c` is a proper coloring of `H.toHypergraph` if and only if `monochromaticEdges H c = ∅`. -/
theorem isProperColoring_iff_monochromaticEdges_eq_empty {r n : ℕ}
    {H : TauCeti.UniformHypergraph r (Fin n)} {c : Fin n → Bool} :
    H.toHypergraph.IsProperColoring c ↔ monochromaticEdges H c = ∅ := by
  rw [isProperColoring_iff_forall_not_isMonochromatic, monochromaticEdges_def,
    Finset.filter_eq_empty_iff]

section FourEdges

variable {n : ℕ}

/-- A wall `x : Wall n` has *position `p : Fin 3`* (`(1, 2)`, `(2, 3)`, or `(3, 4)`) in a `4`-edge
`e` (`he : #e = 4`) if `e_p < x < e_{p + 1}` under `e.orderEmbOfFin he`. -/
@[expose]
def HasPosition (e : Finset (Fin n)) (he : #e = 4) (p : Fin 3) (x : Wall n) : Prop :=
  VertexLtWall (e.orderEmbOfFin he p.castSucc) x ∧ WallLtVertex x (e.orderEmbOfFin he p.succ)

lemma hasPosition_def (e : Finset (Fin n)) (he : #e = 4) (p : Fin 3) (x : Wall n) :
    HasPosition e he p x ↔ VertexLtWall (e.orderEmbOfFin he p.castSucc) x ∧
      WallLtVertex x (e.orderEmbOfFin he p.succ) := Iff.rfl

/-- Decidability of `HasPosition e he p`. -/
instance instDecidablePredHasPosition (e : Finset (Fin n)) (he : #e = 4) (p : Fin 3) :
    DecidablePred (HasPosition e he p) := fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- Every wall having some position `p : Fin 3` in `e` is contained in `e`. -/
theorem HasPosition.edgeContainsWall {e : Finset (Fin n)} {he : #e = 4} {p : Fin 3}
    {x : Wall n} (h : HasPosition e he p x) : EdgeContainsWall e x :=
  ⟨⟨_, e.orderEmbOfFin_mem he p.castSucc, h.1⟩, ⟨_, e.orderEmbOfFin_mem he p.succ, h.2⟩⟩

/-- Positions `p : Fin 3` of a wall `x` in a `4`-edge `e` are pairwise disjoint. -/
theorem HasPosition.eq_of_hasPosition {e : Finset (Fin n)} {he : #e = 4} {p q : Fin 3}
    {x : Wall n} (hp : HasPosition e he p x) (hq : HasPosition e he q x) : p = q := by
  rcases lt_trichotomy p q with hlt | rfl | hlt
  · exact absurd (hq.1.lt_of_wallLtVertex hp.2)
      (not_lt.mpr ((e.orderEmbOfFin he).monotone (hlt : p.succ ≤ q.castSucc)))
  · rfl
  · exact absurd (hp.1.lt_of_wallLtVertex hq.2)
      (not_lt.mpr ((e.orderEmbOfFin he).monotone (hlt : q.succ ≤ p.castSucc)))

@[simp]
theorem hasPosition_wallBefore_succ {e : Finset (Fin n)} (he : #e = 4) (p : Fin 3) :
    HasPosition e he p (wallBefore (e.orderEmbOfFin he p.succ)) :=
  ⟨by rw [← wallBefore_lt_iff_vertexLtWall, wallBefore_lt_wallBefore]
      exact (e.orderEmbOfFin he).strictMono Fin.castSucc_lt_succ, wallLtVertex_wallBefore _⟩

@[simp]
theorem hasPosition_wallAfter_castSucc {e : Finset (Fin n)} (he : #e = 4) (p : Fin 3) :
    HasPosition e he p (wallAfter (e.orderEmbOfFin he p.castSucc)) :=
  ⟨vertexLtWall_wallAfter _, by rw [← lt_wallAfter_iff_wallLtVertex, wallAfter_lt_wallAfter]
                                exact (e.orderEmbOfFin he).strictMono Fin.castSucc_lt_succ⟩

/-- **Partition of `EdgeContainsWall` into unique positions.** In a `4`-edge `e` (`he : #e = 4`),
a wall `x` is contained in `e` if and only if `x` has a unique position `p : Fin 3` in `e`. -/
theorem edgeContainsWall_iff_existsUnique_hasPosition {e : Finset (Fin n)} (he : #e = 4)
    {x : Wall n} : EdgeContainsWall e x ↔ ∃! p : Fin 3, HasPosition e he p x := by
  refine ⟨fun hx ↦ ?_, fun ⟨_, hp, _⟩ ↦ hp.edgeContainsWall⟩
  rw [edgeContainsWall_iff_four he] at hx
  rcases vertexLtWall_or_wallLtVertex (e.orderEmbOfFin he 1) x with h1 | h1
  · rcases vertexLtWall_or_wallLtVertex (e.orderEmbOfFin he 2) x with h2 | h2
    · exact ⟨2, ⟨h2, hx.2⟩, fun q hq ↦ hq.eq_of_hasPosition ⟨h2, hx.2⟩⟩
    · exact ⟨1, ⟨h1, h2⟩, fun q hq ↦ hq.eq_of_hasPosition ⟨h1, h2⟩⟩
  · exact ⟨0, ⟨hx.1, h1⟩, fun q hq ↦ hq.eq_of_hasPosition ⟨hx.1, h1⟩⟩

/-- Switches of `c` having position `p : Fin 3` in the `4`-edge `e`. -/
@[expose]
def posSwitches (c : Fin n → Bool) (e : Finset (Fin n)) (he : #e = 4) (p : Fin 3) :
    Finset (Wall n) := (switchesOfColoring c).filter (HasPosition e he p)

lemma posSwitches_def (c : Fin n → Bool) (e : Finset (Fin n)) (he : #e = 4) (p : Fin 3) :
    posSwitches c e he p = (switchesOfColoring c).filter (HasPosition e he p) := rfl

@[simp, grind =]
theorem mem_posSwitches_iff {c : Fin n → Bool} {e : Finset (Fin n)} {he : #e = 4} {p : Fin 3}
    {x : Wall n} : x ∈ posSwitches c e he p ↔ x ∈ switchesOfColoring c ∧ HasPosition e he p x :=
  Finset.mem_filter

/-- `posSwitches c e he p` coincides with filtering `edgeSwitches c e` by `HasPosition e he p`. -/
theorem posSwitches_eq_filter_edgeSwitches (c : Fin n → Bool) (e : Finset (Fin n)) (he : #e = 4)
    (p : Fin 3) : posSwitches c e he p = (edgeSwitches c e).filter (HasPosition e he p) := by
  ext x; simp only [mem_posSwitches_iff, Finset.mem_filter, mem_edgeSwitches_iff]
  exact ⟨fun ⟨hs, hp⟩ ↦ ⟨⟨hs, hp.edgeContainsWall⟩, hp⟩, fun ⟨⟨hs, _⟩, hp⟩ ↦ ⟨hs, hp⟩⟩

@[simp]
theorem posSwitches_coloringOfSwitches (S : Finset (Wall n)) (e : Finset (Fin n)) (he : #e = 4)
    (p : Fin 3) : posSwitches (coloringOfSwitches S) e he p = S.filter (HasPosition e he p) := by
  rw [posSwitches_eq_filter_edgeSwitches, edgeSwitches_coloringOfSwitches, Finset.filter_filter]
  ext x; simp only [Finset.mem_filter]
  exact ⟨fun ⟨hxS, _, hp⟩ ↦ ⟨hxS, hp⟩, fun ⟨hxS, hp⟩ ↦ ⟨hxS, hp.edgeContainsWall, hp⟩⟩

/-- The switch count of a `4`-edge `e` decomposes as the sum of `#(posSwitches c e he p)` across
all three positions `p : Fin 3`. -/
theorem switchCount_eq_sum_card_posSwitches (c : Fin n → Bool) (e : Finset (Fin n))
    (he : #e = 4) : switchCount c e = ∑ p : Fin 3, #(posSwitches c e he p) := by
  have hdisj : ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint
      (posSwitches c e he) := fun p _ q _ hpq ↦ Finset.disjoint_left.mpr fun x hxp hxq ↦
    hpq ((mem_posSwitches_iff.mp hxp).2.eq_of_hasPosition (mem_posSwitches_iff.mp hxq).2)
  have hunion : Finset.univ.biUnion (posSwitches c e he) = edgeSwitches c e := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_posSwitches_iff,
      mem_edgeSwitches_iff]
    exact ⟨fun ⟨_, hs, hp⟩ ↦ ⟨hs, hp.edgeContainsWall⟩, fun ⟨hs, hx⟩ ↦
      let ⟨p, hp, _⟩ := (edgeContainsWall_iff_existsUnique_hasPosition he).mp hx; ⟨p, hs, hp⟩⟩
  rw [switchCount_def, ← hunion, Finset.card_biUnion hdisj]

/-- **Parity characterization of monochromatic `4`-edges.** A `4`-edge `e` (`he : #e = 4`) is
monochromatic under `c` if and only if `#(posSwitches c e he p)` is even for every position
`p : Fin 3`. -/
theorem isMonochromatic_iff_forall_even_posSwitches (c : Fin n → Bool) {e : Finset (Fin n)}
    (he : #e = 4) : IsMonochromatic c e ↔ ∀ p : Fin 3, Even #(posSwitches c e he p) := by
  let f : Fin 4 ↪o Fin n := e.orderEmbOfFin he
  have hmono_f : IsMonochromatic c e ↔ ∀ i j : Fin 4, c (f i) = c (f j) := by
    rw [isMonochromatic_def]
    refine ⟨fun h i j ↦ h _ (e.orderEmbOfFin_mem he i) _ (e.orderEmbOfFin_mem he j),
      fun h u hu v hv ↦ ?_⟩
    rw [← Finset.image_orderEmbOfFin_univ e he] at hu hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv; exact h i j
  have hadj : (∀ i j : Fin 4, c (f i) = c (f j)) ↔
      ∀ p : Fin 3, c (f p.castSucc) = c (f p.succ) := by
    refine ⟨fun h p ↦ h p.castSucc p.succ, fun h i j ↦ ?_⟩
    have h01 := h 0; have h12 := h 1; have h23 := h 2
    fin_cases i <;> fin_cases j <;> simp_all
  rw [hmono_f, hadj]
  exact forall_congr' fun p ↦ coloring_eq_iff_even_switches c (f.monotone p.castSucc_le_succ)

/-- An edge `e` of a `4`-uniform hypergraph `H` is an *`(i, i + 1)`-edge* (`p : Fin 3`) in `c` if
`e ∈ H.edges` is monochromatic under `c` and has exactly two switches in `c`, both at position
`p`. -/
@[expose]
def IsPosEdge (H : TauCeti.UniformHypergraph 4 (Fin n)) (c : Fin n → Bool) (p : Fin 3)
    (e : Finset (Fin n)) : Prop :=
  ∃ he : e ∈ H.edges, IsMonochromatic c e ∧ switchCount c e = 2 ∧
    ∀ x ∈ edgeSwitches c e, HasPosition e (H.edge_card e he) p x

lemma isPosEdge_def (H : TauCeti.UniformHypergraph 4 (Fin n)) (c : Fin n → Bool) (p : Fin 3)
    (e : Finset (Fin n)) : IsPosEdge H c p e ↔ ∃ he : e ∈ H.edges,
      IsMonochromatic c e ∧ switchCount c e = 2 ∧
        ∀ x ∈ edgeSwitches c e, HasPosition e (H.edge_card e he) p x := Iff.rfl

/-- Decidability of `IsPosEdge H c p`. -/
instance instDecidablePredIsPosEdge (H : TauCeti.UniformHypergraph 4 (Fin n)) (c : Fin n → Bool)
    (p : Fin 3) : DecidablePred (IsPosEdge H c p) := fun e ↦
  if he : e ∈ H.edges then
    decidable_of_iff (IsMonochromatic c e ∧ switchCount c e = 2 ∧
      ∀ x ∈ edgeSwitches c e, HasPosition e (H.edge_card e he) p x)
      ⟨fun h ↦ ⟨he, h⟩, fun ⟨_, h⟩ ↦ h⟩
  else isFalse fun ⟨he', _⟩ ↦ he he'

/-- Every `(i, i + 1)`-edge belongs to `H.edges`. -/
theorem IsPosEdge.mem_edges {H : TauCeti.UniformHypergraph 4 (Fin n)} {c : Fin n → Bool}
    {p : Fin 3} {e : Finset (Fin n)} (h : IsPosEdge H c p e) : e ∈ H.edges := h.1

/-- Every `(i, i + 1)`-edge is monochromatic. -/
theorem IsPosEdge.isMonochromatic {H : TauCeti.UniformHypergraph 4 (Fin n)} {c : Fin n → Bool}
    {p : Fin 3} {e : Finset (Fin n)} (h : IsPosEdge H c p e) : IsMonochromatic c e := h.2.1

/-- Every `(i, i + 1)`-edge belongs to `monochromaticEdges H c`. -/
theorem IsPosEdge.mem_monochromaticEdges {H : TauCeti.UniformHypergraph 4 (Fin n)}
    {c : Fin n → Bool} {p : Fin 3} {e : Finset (Fin n)} (h : IsPosEdge H c p e) :
    e ∈ monochromaticEdges H c := mem_monochromaticEdges_iff.mpr ⟨h.mem_edges, h.isMonochromatic⟩

/-- Every `(i, i + 1)`-edge has switch count `2`. -/
theorem IsPosEdge.switchCount_eq_two {H : TauCeti.UniformHypergraph 4 (Fin n)} {c : Fin n → Bool}
    {p : Fin 3} {e : Finset (Fin n)} (h : IsPosEdge H c p e) : switchCount c e = 2 := h.2.2.1

/-- Every switch inside an `(i, i + 1)`-edge has position `p`. -/
theorem IsPosEdge.hasPosition_of_mem {H : TauCeti.UniformHypergraph 4 (Fin n)} {c : Fin n → Bool}
    {p : Fin 3} {e : Finset (Fin n)} (h : IsPosEdge H c p e) {x : Wall n}
    (hx : x ∈ edgeSwitches c e) : HasPosition e (H.edge_card e h.mem_edges) p x :=
  h.2.2.2 x hx

/-- The position `p : Fin 3` of an `(i, i + 1)`-edge is unique. -/
theorem IsPosEdge.eq_of_isPosEdge {H : TauCeti.UniformHypergraph 4 (Fin n)} {c : Fin n → Bool}
    {p q : Fin 3} {e : Finset (Fin n)} (hp : IsPosEdge H c p e) (hq : IsPosEdge H c q e) :
    p = q := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [← switchCount_def, hp.switchCount_eq_two]; decide)
  exact (hp.hasPosition_of_mem hx).eq_of_hasPosition (hq.hasPosition_of_mem hx)

/-- **Redundancy of `IsMonochromatic` in `IsPosEdge`.** An edge `e ∈ H.edges` with two switches in
`c`, both at position `p : Fin 3`, automatically has even switch counts `(2, 0, 0)` across all
three positions and is therefore monochromatic. -/
theorem isPosEdge_iff_switchCount_eq_two {H : TauCeti.UniformHypergraph 4 (Fin n)}
    {c : Fin n → Bool} {p : Fin 3} {e : Finset (Fin n)} :
    IsPosEdge H c p e ↔ ∃ he : e ∈ H.edges, switchCount c e = 2 ∧
      ∀ x ∈ edgeSwitches c e, HasPosition e (H.edge_card e he) p x := by
  rw [isPosEdge_def]
  refine exists_congr fun he ↦ ⟨fun ⟨_, h2, hp⟩ ↦ ⟨h2, hp⟩, fun ⟨h2, hp⟩ ↦ ?_⟩
  let hc4 := H.edge_card e he
  refine ⟨(isMonochromatic_iff_forall_even_posSwitches c hc4).mpr fun q ↦ ?_, h2, hp⟩
  by_cases hqp : q = p
  · subst hqp
    have heq : posSwitches c e hc4 q = edgeSwitches c e := by
      rw [posSwitches_eq_filter_edgeSwitches, Finset.filter_true_of_mem hp]
    rw [heq, ← switchCount_def, h2]; decide
  · have hemp : posSwitches c e hc4 q = ∅ := by
      rw [posSwitches_eq_filter_edgeSwitches, Finset.filter_eq_empty_iff]
      exact fun x hx hxq ↦ hqp (hxq.eq_of_hasPosition (hp x hx))
    rw [hemp, Finset.card_empty]; decide

/-- **Classification of monochromatic edges in `3`-well-spread colorings.** If `c` is
`3`-well-spread on a `4`-uniform hypergraph `H`, then every monochromatic edge
`e ∈ monochromaticEdges H c` is an `(i, i + 1)`-edge for a unique position `p : Fin 3`. -/
theorem existsUnique_isPosEdge_of_isWellSpread_three {H : TauCeti.UniformHypergraph 4 (Fin n)}
    {c : Fin n → Bool} (hws : IsWellSpread H c 3) {e : Finset (Fin n)}
    (he : e ∈ monochromaticEdges H c) : ∃! p : Fin 3, IsPosEdge H c p e := by
  obtain ⟨heH, hmono⟩ := mem_monochromaticEdges_iff.mp he
  let hc4 := H.edge_card e heH
  obtain ⟨hge, hle⟩ := hws e heH
  have heven := (isMonochromatic_iff_forall_even_posSwitches c hc4).mp hmono
  obtain ⟨k0, hk0⟩ := heven 0; obtain ⟨k1, hk1⟩ := heven 1; obtain ⟨k2, hk2⟩ := heven 2
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by ext p; fin_cases p <;> simp
  have hsum : switchCount c e =
      #(posSwitches c e hc4 0) + #(posSwitches c e hc4 1) + #(posSwitches c e hc4 2) := by
    rw [switchCount_eq_sum_card_posSwitches c e hc4, huniv, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]; omega
  have hsc2 : switchCount c e = 2 := by omega
  have hp_ex : ∃ p : Fin 3, #(posSwitches c e hc4 p) = 2 := by
    by_cases h0 : k0 = 1
    · exact ⟨0, by omega⟩
    · by_cases h1 : k1 = 1
      · exact ⟨1, by omega⟩
      · exact ⟨2, by omega⟩
  obtain ⟨p, hp2⟩ := hp_ex
  have hsub : posSwitches c e hc4 p ⊆ edgeSwitches c e := by
    rw [posSwitches_eq_filter_edgeSwitches]; exact Finset.filter_subset _ _
  have heq_set : posSwitches c e hc4 p = edgeSwitches c e :=
    Finset.eq_of_subset_of_card_le hsub (by rw [← switchCount_def, hsc2, hp2])
  have hp : IsPosEdge H c p e :=
    ⟨heH, hmono, hsc2, fun x hx ↦ (mem_posSwitches_iff.mp (heq_set ▸ hx)).2⟩
  exact ⟨p, hp, fun q hq ↦ hq.eq_of_isPosEdge hp⟩

theorem mem_monochromaticEdges_iff_exists_isPosEdge {H : TauCeti.UniformHypergraph 4 (Fin n)}
    {c : Fin n → Bool} (hws : IsWellSpread H c 3) {e : Finset (Fin n)} :
    e ∈ monochromaticEdges H c ↔ ∃ p : Fin 3, IsPosEdge H c p e :=
  ⟨fun he ↦ ⟨_, (existsUnique_isPosEdge_of_isWellSpread_three hws he).exists.choose_spec⟩,
    fun ⟨_, hp⟩ ↦ hp.mem_monochromaticEdges⟩

end FourEdges

/-- Concrete intended-domain witness on `Fin 7`: on the three-edge `4`-uniform hypergraph
`{{0, 1, 2, 3}, {0, 1, 2, 6}, {3, 4, 5, 6}}`, the two-switch coloring
`coloringOfSwitches {wallBefore 3, wallBefore 6}` is `2`-well-spread and makes `{0, 1, 2, 6}` a
`(3, 4)`-edge (`p = 2`). -/
theorem exists_isWellSpread_two_and_isPosEdge_fin_seven :
    ∃ (H : TauCeti.UniformHypergraph 4 (Fin 7)) (c : Fin 7 → Bool) (f : Finset (Fin 7)),
      IsWellSpread H c 2 ∧ IsPosEdge H c 2 f := by
  let f : Finset (Fin 7) := {0, 1, 2, 6}
  let H : TauCeti.UniformHypergraph 4 (Fin 7) :=
    { edges := {{0, 1, 2, 3}, f, {3, 4, 5, 6}}
      edge_card := by
        simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
        refine ⟨by decide, by decide, by decide⟩ }
  let c : Fin 7 → Bool := coloringOfSwitches {wallBefore 3, wallBefore 6}
  have hws : IsWellSpread H c 2 := by
    rw [isWellSpread_def]
    simp only [H, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    refine ⟨by decide, by decide, by decide⟩
  have hf : f ∈ H.edges := by simp [H]
  have hc4 : #f = 4 := H.edge_card f hf
  let g : Fin 4 → Fin 7 := fun | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 6
  have huniq : g = f.orderEmbOfFin hc4 := Finset.orderEmbOfFin_unique hc4
    (fun i ↦ by fin_cases i <;> simp [g, f])
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [g] at hij ⊢)
  refine ⟨H, c, f, hws, hf, by decide, by decide, fun x hx ↦ ?_⟩
  rw [hasPosition_def]
  change VertexLtWall (f.orderEmbOfFin hc4 2) x ∧ WallLtVertex x (f.orderEmbOfFin hc4 3)
  rw [← huniq]; revert x hx; decide

end Papers.arxiv_2609_31549
