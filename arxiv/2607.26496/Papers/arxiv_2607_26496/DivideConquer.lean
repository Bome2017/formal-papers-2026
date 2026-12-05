module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Alex Dumitrescu, Paul Flavian Diac,
   "An Efficient Algorithm for Computing Mountain Prominence in Almost Linear Time",
   arXiv:2607.26496, https://arxiv.org/abs/2607.26496, DOI:
   https://doi.org/10.1109/INISTA62901.2024.10683840. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Kruskal.Basic
public import CslibFrontier.Algorithms.Lean.Kruskal.SimpleGraph
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2607_26496.Defs
public import Papers.arxiv_2607_26496.EdgeList
public import Papers.arxiv_2607_26496.TileMerge
import Mathlib.Tactic.Linarith

/-!
# Divide-and-Conquer Algorithm on Seamless Tiled DEMs (Section V.B, Algorithm 1)

This module formalizes Section V.B and Algorithm 1 (`DQ`) of Dumitrescu and Diac, *An Efficient
Algorithm for Computing Mountain Prominence in Almost Linear Time* (`arXiv:2607.26496`,
`main.tex`):

- `TiledDEM`: seamless rectangular `numRows × numCols` grid of overlapping
  `(tileH + 1) × (tileW + 1)` 8-neighbor DEM tiles sharing boundary rows/columns along all internal
  seams (Section V.A, line 193; Section V.B, line 207).
- `TiledDEM.rectMask`, `TiledDEM.rectBoundary`, `TiledDEM.rectEdges`: cell support, outer boundary,
  and induced 8-neighbor edges of any rectangular sub-block `[r₁, r₂] × [c₁, c₂]` of tiles.
- `TiledDEM.rect_validRegion`, `TiledDEM.rect_gluingSpec_vert`, `TiledDEM.rect_gluingSpec_horiz`:
  proofs that every tile subrectangle is a `ValidRegion` and that splitting along any horizontal or
  vertical seam satisfies `GluingSpec` without losing any 8-neighbor diagonal edge across the seam.
- `dqSummary`: executable Lean implementation matching all four recursive branches of Algorithm 1
  (`DQ`, lines 213–245): single-tile base case, 4-way split, horizontal 2-way split, and vertical
  2-way split.
- `dqSummary_valid`: inductive proof that `dqSummary` produces a `ValidSummary` on every tile
  subrectangle.
- `dqProminence`, `dqProminence_exact`: top-level prominence finder (Algorithm 1 followed by root
  finalization) proved to match exact global prominence on the full 8-neighbor king grid for every
  cell.
-/

public section

namespace Papers.arxiv_2607_26496

open SimpleGraph Cslib.Algorithms.Lean.Kruskal

/-! ### Transporting `ValidSummary` Across Equivalent Edge Lists -/

private theorem walkMinWeight_congr {V : Type*} {G₁ G₂ : SimpleGraph V} (hG : G₁ = G₂)
    (h : V → ℤ) {w₁ w₂ : Sym2 V → ℤ}
    (hw : ∀ ⦃a b : V⦄, G₁.Adj a b → w₁ s(a, b) = w₂ s(a, b)) {u v : V} (p : G₁.Walk u v) :
    walkMinWeight h w₁ p = walkMinWeight h w₂ (p.map (Hom.ofLE (le_of_eq hG))) := by
  induction p with
  | nil => simp [walkMinWeight_nil]
  | @cons a b c hab r ih =>
    simp only [Walk.map_cons, walkMinWeight_cons, Hom.ofLE_apply, hw hab, ih]

/-- Superlevel reachability is invariant under graph equality and edge-weight agreement on edges. -/
theorem superlevelReach_congr {V : Type*} {G₁ G₂ : SimpleGraph V} (hG : G₁ = G₂)
    (h : V → ℤ) {w₁ w₂ : Sym2 V → ℤ}
    (hw : ∀ ⦃a b : V⦄, G₁.Adj a b → w₁ s(a, b) = w₂ s(a, b)) (t : ℤ) (u v : V) :
    SuperlevelReach G₁ h w₁ t u v ↔ SuperlevelReach G₂ h w₂ t u v := by
  rw [superlevelReach_iff, superlevelReach_iff]
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨p.map (Hom.ofLE (le_of_eq hG)), ?_⟩
    rwa [← walkMinWeight_congr hG h hw p]
  · rintro ⟨p, hp⟩
    refine ⟨p.map (Hom.ofLE (le_of_eq hG.symm)), ?_⟩
    have hw' : ∀ ⦃a b : V⦄, G₂.Adj a b → w₂ s(a, b) = w₁ s(a, b) := fun a b hab ↦
      (hw (hG ▸ hab)).symm
    rwa [← walkMinWeight_congr hG.symm h hw' p]

private theorem prominence_congr {V : Type*} [Fintype V] [LinearOrder V]
    {G₁ G₂ : SimpleGraph V} (hG : G₁ = G₂) (h : V → ℤ) {w₁ w₂ : Sym2 V → ℤ}
    (hw : ∀ ⦃a b : V⦄, G₁.Adj a b → w₁ s(a, b) = w₂ s(a, b))
    (hconn₁ : G₁.Connected) (hconn₂ : G₂.Connected) (u : V) :
    prominence G₁ h w₁ hconn₁ u = prominence G₂ h w₂ hconn₂ u := by
  by_cases hhigher : ∃ v, DomLt h u v
  · have hkc : keyCol G₁ h w₁ hconn₁ u = keyCol G₂ h w₂ hconn₂ u := by
      apply le_antisymm
      · rw [le_keyCol_iff G₂ h w₂ hconn₂ hhigher]
        obtain ⟨v, hv, hr⟩ := (le_keyCol_iff G₁ h w₁ hconn₁ hhigher _).mp le_rfl
        exact ⟨v, hv, (superlevelReach_congr hG h hw _ u v).mp hr⟩
      · rw [le_keyCol_iff G₁ h w₁ hconn₁ hhigher]
        obtain ⟨v, hv, hr⟩ := (le_keyCol_iff G₂ h w₂ hconn₂ hhigher _).mp le_rfl
        exact ⟨v, hv, (superlevelReach_congr hG h hw _ u v).mpr hr⟩
    rw [prominence_eq, prominence_eq, hkc]
  · have hmax : ∀ v, ¬ DomLt h u v := fun v hv ↦ hhigher ⟨v, hv⟩
    rw [prominence_eq_height_of_globalMax G₁ h w₁ hconn₁ hmax,
      prominence_eq_height_of_globalMax G₂ h w₂ hconn₂ hmax]

private theorem toSimpleGraph_eq_of_mem_iff {n : ℕ} {es₁ es₂ : List (WeightedEdge n ℤ)}
    (hmem : ∀ e, e ∈ es₁ ↔ e ∈ es₂) :
    toSimpleGraph es₁ = toSimpleGraph es₂ := by
  ext u v
  rw [toSimpleGraph_adj, toSimpleGraph_adj]
  simp only [List.mem_map, hmem]

private theorem maxEdgeWeight_adj_eq_of_mem_iff {n : ℕ} {es₁ es₂ : List (WeightedEdge n ℤ)}
    (hmem : ∀ e, e ∈ es₁ ↔ e ∈ es₂) {u v : Fin n} (hadj : (toSimpleGraph es₁).Adj u v) :
    maxEdgeWeight es₁ s(u, v) = maxEdgeWeight es₂ s(u, v) := by
  have hadj2 : (toSimpleGraph es₂).Adj u v := (toSimpleGraph_eq_of_mem_iff hmem) ▸ hadj
  apply le_antisymm
  · obtain ⟨e, he, hsym, hwe⟩ := exists_mem_eq_maxEdgeWeight hadj
    rw [← hwe, ← hsym]
    exact weight_le_maxEdgeWeight ((hmem e).mp he)
  · obtain ⟨e, he, hsym, hwe⟩ := exists_mem_eq_maxEdgeWeight hadj2
    rw [← hwe, ← hsym]
    exact weight_le_maxEdgeWeight ((hmem e).mpr he)

/-- Transport a `ValidSummary` across two vertex masks and edge lists representing the exact same
region and weighted graph. -/
theorem ValidSummary.congr {n : ℕ} {h : Fin n → ℤ}
    {V₁ V₂ B : Fin n → Bool} {es₁ es₂ : List (WeightedEdge n ℤ)} {sum : TileSummary n}
    (hs : ValidSummary h V₁ B es₁ sum)
    (hV : ∀ x, V₁ x = V₂ x) (hmem : ∀ e, e ∈ es₁ ↔ e ∈ es₂) :
    ValidSummary h V₂ B es₂ sum := by
  have hG : toSimpleGraph es₁ = toSimpleGraph es₂ := toSimpleGraph_eq_of_mem_iff hmem
  have hw : ∀ ⦃a b : Fin n⦄, (toSimpleGraph es₁).Adj a b →
      maxEdgeWeight es₁ s(a, b) = maxEdgeWeight es₂ s(a, b) :=
    fun _ _ hab ↦ maxEdgeWeight_adj_eq_of_mem_iff hmem hab
  have hsr_iff : ∀ t u v,
      SuperlevelReach (toSimpleGraph es₁) h (maxEdgeWeight es₁) t u v ↔
        SuperlevelReach (toSimpleGraph es₂) h (maxEdgeWeight es₂) t u v :=
    fun t u v ↦ superlevelReach_congr hG h hw t u v
  exact
    { nodes_sub := fun x hx ↦ hV x ▸ hs.nodes_sub x hx
      boundary_sub := hs.boundary_sub
      edges_valid := hs.edges_valid
      edges_acyclic := hs.edges_acyclic
      tree_superlevel_iff := fun u v hu hv t ↦
        (hs.tree_superlevel_iff u v hu hv t).trans (hsr_iff t u v)
      outside_sufficient := fun x w hxV hx hw' t hsr ↦ by
        obtain ⟨y, hy, hxy, hry⟩ :=
          hs.outside_sufficient x w (hV x ▸ hxV) hx hw' t ((hsr_iff t x w).mpr hsr)
        exact ⟨y, hy, hxy, (hsr_iff t y w).mp hry⟩
      finalized_in := fun x s hfin ↦ hV x ▸ hs.finalized_in x s hfin
      treeNode_not_finalized := hs.treeNode_not_finalized
      non_treeNode_finalized := fun x hxV hx ↦ hs.non_treeNode_finalized x (hV x ▸ hxV) hx
      finalized_spec := fun x s hfin ↦ by
        have hspec := hs.finalized_spec x s hfin
        obtain ⟨y, hyV, hxy, hsr⟩ := hspec.1
        refine ⟨⟨y, hV y ▸ hyV, hxy, (hsr_iff s x y).mp hsr⟩, ?_, ?_⟩
        · intro t hst z hrz
          exact hspec.2.1 t hst z ((hsr_iff t x z).mpr hrz)
        · intro t hst b hb hrb
          exact hspec.2.2 t hst b hb ((hsr_iff t x b).mpr hrb) }

/-! ### Seamless Tiled Digital Elevation Model (Section V.A, line 193) -/

/-- A seamless rectangular grid of `numRows × numCols` overlapping DEM tiles (Section V.A,
line 193; Section V.B, line 207). Each tile covers `(tileH + 1) × (tileW + 1)` cells, and adjacent
tiles share their overlapping boundary row or column (e.g., `tileH = tileW = 1200` for `1201 × 1201`
SRTM tiles). -/
@[ext]
structure TiledDEM where
  /-- Number of tile rows along latitude (`≥ 1`). -/
  numRows : ℕ
  /-- Number of tile columns along longitude (`≥ 1`). -/
  numCols : ℕ
  /-- Row stride between consecutive tile seams (`≥ 1`). -/
  tileH : ℕ
  /-- Column stride between consecutive tile seams (`≥ 1`). -/
  tileW : ℕ
  /-- At least one tile row. -/
  hR : 0 < numRows
  /-- At least one tile column. -/
  hC : 0 < numCols
  /-- Positive vertical tile stride. -/
  hH : 0 < tileH
  /-- Positive horizontal tile stride. -/
  hW : 0 < tileW
  /-- Elevation of every grid cell in the combined
  `(numRows * tileH + 1) × (numCols * tileW + 1)` DEM. -/
  height : Fin ((numRows * tileH + 1) * (numCols * tileW + 1)) → ℤ

namespace TiledDEM

/-- Total number of cell rows in the combined DEM (`numRows * tileH + 1`). -/
abbrev totalRows (d : TiledDEM) : ℕ := d.numRows * d.tileH + 1

/-- Total number of cell columns in the combined DEM (`numCols * tileW + 1`). -/
abbrev totalCols (d : TiledDEM) : ℕ := d.numCols * d.tileW + 1

/-- Total number of grid cells in the combined DEM. -/
abbrev totalCells (d : TiledDEM) : ℕ := d.totalRows * d.totalCols

/-- Encode a `(row, col)` grid coordinate as a linear cell index in `Fin d.totalCells`. -/
def cell (d : TiledDEM) (i : Fin d.totalRows) (j : Fin d.totalCols) : Fin d.totalCells :=
  finProdFinEquiv (i, j)

/-- Row coordinate of cell `x`. -/
def rowOf (d : TiledDEM) (x : Fin d.totalCells) : ℕ :=
  (finProdFinEquiv.symm x).1.val

/-- Column coordinate of cell `x`. -/
def colOf (d : TiledDEM) (x : Fin d.totalCells) : ℕ :=
  (finProdFinEquiv.symm x).2.val

/-- `rowOf` equals the first component of `finProdFinEquiv.symm x`. -/
theorem rowOf_eq_fst (d : TiledDEM) (x : Fin d.totalCells) :
    d.rowOf x = (finProdFinEquiv.symm x).1.val := by
  rfl

/-- `colOf` equals the second component of `finProdFinEquiv.symm x`. -/
theorem colOf_eq_snd (d : TiledDEM) (x : Fin d.totalCells) :
    d.colOf x = (finProdFinEquiv.symm x).2.val := by
  rfl

/-- `rowOf (d.cell i j) = i.val`. -/
@[simp] theorem rowOf_cell (d : TiledDEM) (i : Fin d.totalRows) (j : Fin d.totalCols) :
    d.rowOf (d.cell i j) = i.val := by
  simp [rowOf, cell]

/-- `colOf (d.cell i j) = j.val`. -/
@[simp] theorem colOf_cell (d : TiledDEM) (i : Fin d.totalRows) (j : Fin d.totalCols) :
    d.colOf (d.cell i j) = j.val := by
  simp [colOf, cell]

/-- Every cell's row index is strictly less than `d.totalRows`. -/
theorem rowOf_lt (d : TiledDEM) (x : Fin d.totalCells) : d.rowOf x < d.totalRows :=
  (finProdFinEquiv.symm x).1.isLt

/-- Every cell's column index is strictly less than `d.totalCols`. -/
theorem colOf_lt (d : TiledDEM) (x : Fin d.totalCells) : d.colOf x < d.totalCols :=
  (finProdFinEquiv.symm x).2.isLt

/-- Reconstruction of `x` from its row and column coordinates. -/
theorem cell_rowOf_colOf (d : TiledDEM) (x : Fin d.totalCells) :
    d.cell ⟨d.rowOf x, d.rowOf_lt x⟩ ⟨d.colOf x, d.colOf_lt x⟩ = x := by
  dsimp only [cell, rowOf, colOf]
  exact Equiv.apply_symm_apply _ x

/-- Global 8-neighbor king grid on `Fin d.totalCells`, transported from `kingGrid` via
`finProdFinEquiv`. -/
def globalGraph (d : TiledDEM) : SimpleGraph (Fin d.totalCells) :=
  SimpleGraph.comap finProdFinEquiv.symm (kingGrid d.totalRows d.totalCols)

/-- Decidable adjacency on `d.globalGraph`. -/
instance instDecidableRelGlobalGraphAdj (d : TiledDEM) : DecidableRel d.globalGraph.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable ((kingGrid d.totalRows d.totalCols).Adj
      (finProdFinEquiv.symm u) (finProdFinEquiv.symm v)))

/-- Coordinate characterization of 8-neighbor adjacency in `d.globalGraph`. -/
theorem globalGraph_adj_iff (d : TiledDEM) (u v : Fin d.totalCells) :
    d.globalGraph.Adj u v ↔
      u ≠ v ∧ (d.rowOf u ≤ d.rowOf v + 1 ∧ d.rowOf v ≤ d.rowOf u + 1) ∧
        (d.colOf u ≤ d.colOf v + 1 ∧ d.colOf v ≤ d.colOf u + 1) := by
  change (kingGrid d.totalRows d.totalCols).Adj (finProdFinEquiv.symm u)
    (finProdFinEquiv.symm v) ↔ _
  rw [kingGrid_adj_iff, pathGraph_adj, pathGraph_adj]
  simp only [ne_eq, Equiv.apply_eq_iff_eq, Fin.ext_iff, rowOf, colOf]
  constructor
  · rintro ⟨hne, hr, hc⟩
    exact ⟨hne, by rcases hr with h | h | h <;> omega, by rcases hc with h | h | h <;> omega⟩
  · rintro ⟨hne, hr, hc⟩
    exact ⟨hne, by omega, by omega⟩

/-- The global 8-neighbor king grid of any `TiledDEM` is connected. -/
theorem globalGraph_connected (d : TiledDEM) : d.globalGraph.Connected := by
  have hk := kingGrid_connected (r := d.totalRows) (c := d.totalCols)
    (Nat.succ_pos _) (Nat.succ_pos _)
  have hne : Nonempty (Fin d.totalCells) :=
    ⟨d.cell ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨p⟩ := hk (finProdFinEquiv.symm u) (finProdFinEquiv.symm v)
  let f : kingGrid d.totalRows d.totalCols →g d.globalGraph :=
    ⟨finProdFinEquiv, fun {a b} hab ↦ by
      change (kingGrid d.totalRows d.totalCols).Adj _ _
      simpa using hab⟩
  exact ⟨(p.map f).copy (Equiv.apply_symm_apply _ u) (Equiv.apply_symm_apply _ v)⟩

/-- Indicator of grid cells belonging to the rectangular tile block `[r₁, r₂] × [c₁, c₂]`. -/
def rectMask (d : TiledDEM) (r₁ r₂ c₁ c₂ : ℕ) (x : Fin d.totalCells) : Bool :=
  decide (r₁ * d.tileH ≤ d.rowOf x ∧ d.rowOf x ≤ (r₂ + 1) * d.tileH ∧
    c₁ * d.tileW ≤ d.colOf x ∧ d.colOf x ≤ (c₂ + 1) * d.tileW)

/-- Indicator of grid cells on the outer boundary of the rectangular tile block
`[r₁, r₂] × [c₁, c₂]`. -/
def rectBoundary (d : TiledDEM) (r₁ r₂ c₁ c₂ : ℕ) (x : Fin d.totalCells) : Bool :=
  d.rectMask r₁ r₂ c₁ c₂ x &&
    decide (d.rowOf x = r₁ * d.tileH ∨ d.rowOf x = (r₂ + 1) * d.tileH ∨
      d.colOf x = c₁ * d.tileW ∨ d.colOf x = (c₂ + 1) * d.tileW)

/-- All 8-neighbor surface-weighted edges of `d.globalGraph` with both endpoints in the tile block
`[r₁, r₂] × [c₁, c₂]`. -/
def rectEdges (d : TiledDEM) (r₁ r₂ c₁ c₂ : ℕ) : List (WeightedEdge d.totalCells ℤ) :=
  (graphEdges d.globalGraph (surfaceWeight d.height)).filter fun e ↦
    d.rectMask r₁ r₂ c₁ c₂ e.u && d.rectMask r₁ r₂ c₁ c₂ e.v

/-- Membership predicate for `d.rectMask`. -/
theorem rectMask_eq_true (d : TiledDEM) (r₁ r₂ c₁ c₂ : ℕ) (x : Fin d.totalCells) :
    d.rectMask r₁ r₂ c₁ c₂ x = true ↔
      r₁ * d.tileH ≤ d.rowOf x ∧ d.rowOf x ≤ (r₂ + 1) * d.tileH ∧
        c₁ * d.tileW ≤ d.colOf x ∧ d.colOf x ≤ (c₂ + 1) * d.tileW := by
  simp [rectMask]

/-- Membership predicate for `d.rectBoundary`. -/
theorem rectBoundary_eq_true (d : TiledDEM) (r₁ r₂ c₁ c₂ : ℕ) (x : Fin d.totalCells) :
    d.rectBoundary r₁ r₂ c₁ c₂ x = true ↔
      d.rectMask r₁ r₂ c₁ c₂ x = true ∧
        (d.rowOf x = r₁ * d.tileH ∨ d.rowOf x = (r₂ + 1) * d.tileH ∨
          d.colOf x = c₁ * d.tileW ∨ d.colOf x = (c₂ + 1) * d.tileW) := by
  simp [rectBoundary]

/-- Membership predicate for `d.rectEdges`. -/
theorem mem_rectEdges (d : TiledDEM) (r₁ r₂ c₁ c₂ : ℕ) (e : WeightedEdge d.totalCells ℤ) :
    e ∈ d.rectEdges r₁ r₂ c₁ c₂ ↔
      e ∈ graphEdges d.globalGraph (surfaceWeight d.height) ∧
        d.rectMask r₁ r₂ c₁ c₂ e.u = true ∧ d.rectMask r₁ r₂ c₁ c₂ e.v = true := by
  simp [rectEdges]

/-- Every edge of `d.globalGraph` whose endpoints lie in `rectMask` is adjacent in
`toSimpleGraph (d.rectEdges r₁ r₂ c₁ c₂)`. -/
private theorem rectEdges_adj_of_globalGraph (d : TiledDEM) {r₁ r₂ c₁ c₂ : ℕ}
    {u v : Fin d.totalCells} (hadj : d.globalGraph.Adj u v)
    (hu : d.rectMask r₁ r₂ c₁ c₂ u = true) (hv : d.rectMask r₁ r₂ c₁ c₂ v = true) :
    (toSimpleGraph (d.rectEdges r₁ r₂ c₁ c₂)).Adj u v := by
  have hadj' : (toSimpleGraph (graphEdges d.globalGraph (surfaceWeight d.height))).Adj u v := by
    rwa [toSimpleGraph_graphEdges]
  obtain ⟨e, he, hsym, _⟩ := exists_mem_eq_maxEdgeWeight hadj'
  have he_in : e ∈ d.rectEdges r₁ r₂ c₁ c₂ := by
    rw [rectEdges, List.mem_filter]
    refine ⟨he, ?_⟩
    rw [WeightedEdge.sym2_eq, Sym2.eq_iff] at hsym
    rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [h1, h2, hu, hv]
    · simp [h1, h2, hu, hv]
  exact (toSimpleGraph_adj _ u v).mpr ⟨List.mem_map.mpr ⟨e, he_in, hsym⟩, hadj.ne⟩

/-- Every valid rectangular tile block `[r₁, r₂] × [c₁, c₂]` forms a `ValidRegion`. -/
theorem rect_validRegion (d : TiledDEM) {r₁ r₂ c₁ c₂ : ℕ}
    (hr : r₁ ≤ r₂) (hr₂ : r₂ < d.numRows) (hc : c₁ ≤ c₂) (hc₂ : c₂ < d.numCols) :
    ValidRegion d.height (d.rectMask r₁ r₂ c₁ c₂) (d.rectBoundary r₁ r₂ c₁ c₂)
      (d.rectEdges r₁ r₂ c₁ c₂) := by
  have hr_bound : (r₂ + 1) * d.tileH < d.totalRows := by
    change (r₂ + 1) * d.tileH < d.numRows * d.tileH + 1
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_right d.tileH hr₂)
  have hc_bound : (c₂ + 1) * d.tileW < d.totalCols := by
    change (c₂ + 1) * d.tileW < d.numCols * d.tileW + 1
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_right d.tileW hc₂)
  have hr₁_bound : r₁ * d.tileH < d.totalRows :=
    lt_of_le_of_lt (Nat.mul_le_mul_right d.tileH (by omega)) hr_bound
  have hc₁_bound : c₁ * d.tileW < d.totalCols :=
    lt_of_le_of_lt (Nat.mul_le_mul_right d.tileW (by omega)) hc_bound
  refine
    { hb := fun e he ↦ by
        rw [rectEdges, List.mem_filter] at he
        have hw := ((mem_graphEdges d.globalGraph (surfaceWeight d.height) e).mp he.1).2.2
        rw [hw, surfaceWeight_mk]
      edges_in := fun e he ↦ by
        rw [rectEdges, List.mem_filter, Bool.and_eq_true] at he
        exact he.2
      boundary_in := fun x hx ↦ ((d.rectBoundary_eq_true r₁ r₂ c₁ c₂ x).mp hx).1
      boundary_nonempty := by
        refine ⟨d.cell ⟨r₁ * d.tileH, hr₁_bound⟩ ⟨c₁ * d.tileW, hc₁_bound⟩, ?_⟩
        rw [rectBoundary_eq_true, rectMask_eq_true]
        simp only [rowOf_cell, colOf_cell, le_refl, true_and, true_or, and_true]
        exact ⟨Nat.mul_le_mul_right _ (by omega), Nat.mul_le_mul_right _ (by omega)⟩
      connected := fun u v hu hv ↦ by
        have hmu := (d.rectMask_eq_true r₁ r₂ c₁ c₂ u).mp hu
        have hmv := (d.rectMask_eq_true r₁ r₂ c₁ c₂ v).mp hv
        -- Horizontal reachability along a fixed row inside the rectangle.
        have hhoriz : ∀ (i : Fin d.totalRows),
            r₁ * d.tileH ≤ i.val → i.val ≤ (r₂ + 1) * d.tileH →
            ∀ (k : ℕ) (j₁ j₂ : Fin d.totalCols),
              c₁ * d.tileW ≤ j₁.val → j₂.val ≤ (c₂ + 1) * d.tileW →
              j₁.val + k = j₂.val →
              (toSimpleGraph (d.rectEdges r₁ r₂ c₁ c₂)).Reachable (d.cell i j₁) (d.cell i j₂) := by
          intro i hi₁ hi₂ k
          induction k with
          | zero =>
            intro j₁ j₂ _ _ hjk
            have : j₁ = j₂ := Fin.ext (by omega)
            subst this; exact Reachable.refl _
          | succ k ih =>
            intro j₁ j₂ hj₁ hj₂ hjk
            let j' : Fin d.totalCols := ⟨j₁.val + 1, by omega⟩
            have hadj : d.globalGraph.Adj (d.cell i j₁) (d.cell i j') := by
              rw [globalGraph_adj_iff]
              refine ⟨fun h ↦ ?_, ⟨by simp, by simp⟩,
                ⟨by simp [j']; omega, by simp [j']⟩⟩
              have := congrArg d.colOf h
              simp [j'] at this
            have h1 : d.rectMask r₁ r₂ c₁ c₂ (d.cell i j₁) = true := by
              rw [rectMask_eq_true]; simp only [rowOf_cell, colOf_cell]
              exact ⟨hi₁, hi₂, hj₁, by omega⟩
            have h2 : d.rectMask r₁ r₂ c₁ c₂ (d.cell i j') = true := by
              rw [rectMask_eq_true]; simp only [rowOf_cell, colOf_cell]
              exact ⟨hi₁, hi₂, by simp [j']; omega, by simp [j']; omega⟩
            exact (Adj.reachable (d.rectEdges_adj_of_globalGraph hadj h1 h2)).trans
              (ih j' j₂ (by simp [j']; omega) hj₂ (by simp [j']; omega))
        -- Vertical reachability along a fixed column inside the rectangle.
        have hvert : ∀ (j : Fin d.totalCols),
            c₁ * d.tileW ≤ j.val → j.val ≤ (c₂ + 1) * d.tileW →
            ∀ (k : ℕ) (i₁ i₂ : Fin d.totalRows),
              r₁ * d.tileH ≤ i₁.val → i₂.val ≤ (r₂ + 1) * d.tileH →
              i₁.val + k = i₂.val →
              (toSimpleGraph (d.rectEdges r₁ r₂ c₁ c₂)).Reachable (d.cell i₁ j) (d.cell i₂ j) := by
          intro j hj₁ hj₂ k
          induction k with
          | zero =>
            intro i₁ i₂ _ _ hik
            have : i₁ = i₂ := Fin.ext (by omega)
            subst this; exact Reachable.refl _
          | succ k ih =>
            intro i₁ i₂ hi₁ hi₂ hik
            let i' : Fin d.totalRows := ⟨i₁.val + 1, by omega⟩
            have hadj : d.globalGraph.Adj (d.cell i₁ j) (d.cell i' j) := by
              rw [globalGraph_adj_iff]
              refine ⟨fun h ↦ ?_, ⟨by simp [i']; omega, by simp [i']⟩,
                ⟨by simp, by simp⟩⟩
              have := congrArg d.rowOf h
              simp [i'] at this
            have h1 : d.rectMask r₁ r₂ c₁ c₂ (d.cell i₁ j) = true := by
              rw [rectMask_eq_true]; simp only [rowOf_cell, colOf_cell]
              exact ⟨hi₁, by omega, hj₁, hj₂⟩
            have h2 : d.rectMask r₁ r₂ c₁ c₂ (d.cell i' j) = true := by
              rw [rectMask_eq_true]; simp only [rowOf_cell, colOf_cell]
              exact ⟨by simp [i']; omega, by simp [i']; omega, hj₁, hj₂⟩
            exact (Adj.reachable (d.rectEdges_adj_of_globalGraph hadj h1 h2)).trans
              (ih i' i₂ (by simp [i']; omega) hi₂ (by simp [i']; omega))
        let iu : Fin d.totalRows := ⟨d.rowOf u, d.rowOf_lt u⟩
        let ju : Fin d.totalCols := ⟨d.colOf u, d.colOf_lt u⟩
        let iv : Fin d.totalRows := ⟨d.rowOf v, d.rowOf_lt v⟩
        let jv : Fin d.totalCols := ⟨d.colOf v, d.colOf_lt v⟩
        have hstep1 : (toSimpleGraph (d.rectEdges r₁ r₂ c₁ c₂)).Reachable
            (d.cell iu ju) (d.cell iu jv) := by
          rcases le_total ju.val jv.val with hle | hle
          · exact hhoriz iu hmu.1 hmu.2.1 (jv.val - ju.val) ju jv hmu.2.2.1 hmv.2.2.2 (by omega)
          · exact (hhoriz iu hmu.1 hmu.2.1 (ju.val - jv.val) jv ju hmv.2.2.1 hmu.2.2.2
              (by omega)).symm
        have hstep2 : (toSimpleGraph (d.rectEdges r₁ r₂ c₁ c₂)).Reachable
            (d.cell iu jv) (d.cell iv jv) := by
          rcases le_total iu.val iv.val with hle | hle
          · exact hvert jv hmv.2.2.1 hmv.2.2.2 (iv.val - iu.val) iu iv hmu.1 hmv.2.1 (by omega)
          · exact (hvert jv hmv.2.2.1 hmv.2.2.2 (iu.val - iv.val) iv iu hmv.1 hmu.2.1
              (by omega)).symm
        rw [← d.cell_rowOf_colOf u, ← d.cell_rowOf_colOf v]
        exact hstep1.trans hstep2 }

/-! ### Vertical and Horizontal Seam Gluing Lemmas -/

/-- Vertical merge (gluing upper block `[r₁, mLat] × [c₁, c₂]` and lower block
`[mLat + 1, r₂] × [c₁, c₂]` along the shared row `(mLat + 1) * tileH`) satisfies `GluingSpec`. -/
theorem rect_gluingSpec_vert (d : TiledDEM) {r₁ mLat r₂ c₁ c₂ : ℕ}
    (hr₁ : r₁ ≤ mLat) (hm : mLat < r₂) (hr₂ : r₂ < d.numRows)
    (hc : c₁ ≤ c₂) (hc₂ : c₂ < d.numCols) :
    GluingSpec d.height
      (d.rectMask r₁ mLat c₁ c₂) (d.rectBoundary r₁ mLat c₁ c₂) (d.rectEdges r₁ mLat c₁ c₂)
      (d.rectMask (mLat + 1) r₂ c₁ c₂) (d.rectBoundary (mLat + 1) r₂ c₁ c₂)
      (d.rectEdges (mLat + 1) r₂ c₁ c₂)
      (d.rectBoundary r₁ r₂ c₁ c₂) := by
  have reg₁ := d.rect_validRegion hr₁ (by omega) hc hc₂
  have reg₂ := d.rect_validRegion (r₁ := mLat + 1) (by omega) hr₂ hc hc₂
  have reg₁₂ := d.rect_validRegion (r₁ := r₁) (by omega) hr₂ hc hc₂
  have hm_bound : (mLat + 1) * d.tileH < d.totalRows := by
    change (mLat + 1) * d.tileH < d.numRows * d.tileH + 1
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_right d.tileH (by omega))
  have hc₁_bound : c₁ * d.tileW < d.totalCols := by
    change c₁ * d.tileW < d.numCols * d.tileW + 1
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_right d.tileW (by omega))
  refine
    { reg₁ := reg₁
      reg₂ := reg₂
      seam_in_B₁ := fun x hx1 hx2 ↦ by
        rw [rectBoundary_eq_true]
        have h1 := (d.rectMask_eq_true r₁ mLat c₁ c₂ x).mp hx1
        have h2 := (d.rectMask_eq_true (mLat + 1) r₂ c₁ c₂ x).mp hx2
        exact ⟨hx1, Or.inr (Or.inl (le_antisymm h1.2.1 h2.1))⟩
      seam_in_B₂ := fun x hx1 hx2 ↦ by
        rw [rectBoundary_eq_true]
        have h1 := (d.rectMask_eq_true r₁ mLat c₁ c₂ x).mp hx1
        have h2 := (d.rectMask_eq_true (mLat + 1) r₂ c₁ c₂ x).mp hx2
        exact ⟨hx2, Or.inl (le_antisymm h1.2.1 h2.1)⟩
      seam_nonempty := by
        refine ⟨d.cell ⟨(mLat + 1) * d.tileH, hm_bound⟩ ⟨c₁ * d.tileW, hc₁_bound⟩, ?_, ?_⟩
        · rw [rectMask_eq_true]; simp only [rowOf_cell, colOf_cell]
          exact ⟨Nat.mul_le_mul_right _ (by omega), le_rfl, le_rfl,
            Nat.mul_le_mul_right _ (by omega)⟩
        · rw [rectMask_eq_true]; simp only [rowOf_cell, colOf_cell]
          exact ⟨le_rfl, Nat.mul_le_mul_right _ (by omega), le_rfl,
            Nat.mul_le_mul_right _ (by omega)⟩
      outer_sub := fun x hx ↦ by
        obtain ⟨hm12, hbd⟩ := (d.rectBoundary_eq_true r₁ r₂ c₁ c₂ x).mp hx
        have hm12' := (d.rectMask_eq_true r₁ r₂ c₁ c₂ x).mp hm12
        by_cases hrow : d.rowOf x ≤ (mLat + 1) * d.tileH
        · have hx1 : d.rectMask r₁ mLat c₁ c₂ x = true :=
            (d.rectMask_eq_true _ _ _ _ x).mpr ⟨hm12'.1, hrow, hm12'.2.2.1, hm12'.2.2.2⟩
          rcases hbd with htop | hbot | hleft | hright
          · exact Or.inl ((d.rectBoundary_eq_true _ _ _ _ x).mpr ⟨hx1, Or.inl htop⟩)
          · have hlt : (mLat + 1) * d.tileH < (r₂ + 1) * d.tileH :=
              Nat.mul_lt_mul_of_pos_right (by omega) d.hH
            omega
          · exact Or.inl ((d.rectBoundary_eq_true _ _ _ _ x).mpr
              ⟨hx1, Or.inr (Or.inr (Or.inl hleft))⟩)
          · exact Or.inl ((d.rectBoundary_eq_true _ _ _ _ x).mpr
              ⟨hx1, Or.inr (Or.inr (Or.inr hright))⟩)
        · have hrow2 : (mLat + 1) * d.tileH ≤ d.rowOf x := by omega
          have hx2 : d.rectMask (mLat + 1) r₂ c₁ c₂ x = true :=
            (d.rectMask_eq_true _ _ _ _ x).mpr ⟨hrow2, hm12'.2.1, hm12'.2.2.1, hm12'.2.2.2⟩
          rcases hbd with htop | hbot | hleft | hright
          · have hlt : r₁ * d.tileH < (mLat + 1) * d.tileH :=
              Nat.mul_lt_mul_of_pos_right (by omega) d.hH
            omega
          · exact Or.inr ((d.rectBoundary_eq_true _ _ _ _ x).mpr ⟨hx2, Or.inr (Or.inl hbot)⟩)
          · exact Or.inr ((d.rectBoundary_eq_true _ _ _ _ x).mpr
              ⟨hx2, Or.inr (Or.inr (Or.inl hleft))⟩)
          · exact Or.inr ((d.rectBoundary_eq_true _ _ _ _ x).mpr
              ⟨hx2, Or.inr (Or.inr (Or.inr hright))⟩)
      outer_nonempty := reg₁₂.boundary_nonempty }

/-- Horizontal merge (gluing left block `[r₁, r₂] × [c₁, mLon]` and right block
`[r₁, r₂] × [mLon + 1, c₂]` along the shared column `(mLon + 1) * tileW`) satisfies
`GluingSpec`. -/
theorem rect_gluingSpec_horiz (d : TiledDEM) {r₁ r₂ c₁ mLon c₂ : ℕ}
    (hr : r₁ ≤ r₂) (hr₂ : r₂ < d.numRows)
    (hc₁ : c₁ ≤ mLon) (hm : mLon < c₂) (hc₂ : c₂ < d.numCols) :
    GluingSpec d.height
      (d.rectMask r₁ r₂ c₁ mLon) (d.rectBoundary r₁ r₂ c₁ mLon) (d.rectEdges r₁ r₂ c₁ mLon)
      (d.rectMask r₁ r₂ (mLon + 1) c₂) (d.rectBoundary r₁ r₂ (mLon + 1) c₂)
      (d.rectEdges r₁ r₂ (mLon + 1) c₂)
      (d.rectBoundary r₁ r₂ c₁ c₂) := by
  have reg₁ := d.rect_validRegion hr hr₂ hc₁ (by omega)
  have reg₂ := d.rect_validRegion hr hr₂ (c₁ := mLon + 1) (by omega) hc₂
  have reg₁₂ := d.rect_validRegion hr hr₂ (c₁ := c₁) (by omega) hc₂
  have hr₁_bound : r₁ * d.tileH < d.totalRows := by
    change r₁ * d.tileH < d.numRows * d.tileH + 1
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_right d.tileH (by omega))
  have hm_bound : (mLon + 1) * d.tileW < d.totalCols := by
    change (mLon + 1) * d.tileW < d.numCols * d.tileW + 1
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_right d.tileW (by omega))
  refine
    { reg₁ := reg₁
      reg₂ := reg₂
      seam_in_B₁ := fun x hx1 hx2 ↦ by
        rw [rectBoundary_eq_true]
        have h1 := (d.rectMask_eq_true r₁ r₂ c₁ mLon x).mp hx1
        have h2 := (d.rectMask_eq_true r₁ r₂ (mLon + 1) c₂ x).mp hx2
        exact ⟨hx1, Or.inr (Or.inr (Or.inr (le_antisymm h1.2.2.2 h2.2.2.1)))⟩
      seam_in_B₂ := fun x hx1 hx2 ↦ by
        rw [rectBoundary_eq_true]
        have h1 := (d.rectMask_eq_true r₁ r₂ c₁ mLon x).mp hx1
        have h2 := (d.rectMask_eq_true r₁ r₂ (mLon + 1) c₂ x).mp hx2
        exact ⟨hx2, Or.inr (Or.inr (Or.inl (le_antisymm h1.2.2.2 h2.2.2.1)))⟩
      seam_nonempty := by
        refine ⟨d.cell ⟨r₁ * d.tileH, hr₁_bound⟩ ⟨(mLon + 1) * d.tileW, hm_bound⟩, ?_, ?_⟩
        · rw [rectMask_eq_true]; simp only [rowOf_cell, colOf_cell]
          exact ⟨le_rfl, Nat.mul_le_mul_right _ (by omega),
            Nat.mul_le_mul_right _ (by omega), le_rfl⟩
        · rw [rectMask_eq_true]; simp only [rowOf_cell, colOf_cell]
          exact ⟨le_rfl, Nat.mul_le_mul_right _ (by omega), le_rfl,
            Nat.mul_le_mul_right _ (by omega)⟩
      outer_sub := fun x hx ↦ by
        obtain ⟨hm12, hbd⟩ := (d.rectBoundary_eq_true r₁ r₂ c₁ c₂ x).mp hx
        have hm12' := (d.rectMask_eq_true r₁ r₂ c₁ c₂ x).mp hm12
        by_cases hcol : d.colOf x ≤ (mLon + 1) * d.tileW
        · have hx1 : d.rectMask r₁ r₂ c₁ mLon x = true :=
            (d.rectMask_eq_true _ _ _ _ x).mpr ⟨hm12'.1, hm12'.2.1, hm12'.2.2.1, hcol⟩
          rcases hbd with htop | hbot | hleft | hright
          · exact Or.inl ((d.rectBoundary_eq_true _ _ _ _ x).mpr ⟨hx1, Or.inl htop⟩)
          · exact Or.inl ((d.rectBoundary_eq_true _ _ _ _ x).mpr ⟨hx1, Or.inr (Or.inl hbot)⟩)
          · exact Or.inl ((d.rectBoundary_eq_true _ _ _ _ x).mpr
              ⟨hx1, Or.inr (Or.inr (Or.inl hleft))⟩)
          · have hlt : (mLon + 1) * d.tileW < (c₂ + 1) * d.tileW :=
              Nat.mul_lt_mul_of_pos_right (by omega) d.hW
            omega
        · have hcol2 : (mLon + 1) * d.tileW ≤ d.colOf x := by omega
          have hx2 : d.rectMask r₁ r₂ (mLon + 1) c₂ x = true :=
            (d.rectMask_eq_true _ _ _ _ x).mpr ⟨hm12'.1, hm12'.2.1, hcol2, hm12'.2.2.2⟩
          rcases hbd with htop | hbot | hleft | hright
          · exact Or.inr ((d.rectBoundary_eq_true _ _ _ _ x).mpr ⟨hx2, Or.inl htop⟩)
          · exact Or.inr ((d.rectBoundary_eq_true _ _ _ _ x).mpr ⟨hx2, Or.inr (Or.inl hbot)⟩)
          · have hlt : c₁ * d.tileW < (mLon + 1) * d.tileW :=
              Nat.mul_lt_mul_of_pos_right (by omega) d.hW
            omega
          · exact Or.inr ((d.rectBoundary_eq_true _ _ _ _ x).mpr
              ⟨hx2, Or.inr (Or.inr (Or.inr hright))⟩)
      outer_nonempty := reg₁₂.boundary_nonempty }

/-- Vertices of `[r₁, mLat] × [c₁, c₂]` and `[mLat + 1, r₂] × [c₁, c₂]` cover `[r₁, r₂] × [c₁, c₂]`
exactly. -/
theorem rectMask_union_vert (d : TiledDEM) {r₁ mLat r₂ c₁ c₂ : ℕ}
    (hr₁ : r₁ ≤ mLat) (hm : mLat < r₂) (x : Fin d.totalCells) :
    (d.rectMask r₁ mLat c₁ c₂ x || d.rectMask (mLat + 1) r₂ c₁ c₂ x) =
      d.rectMask r₁ r₂ c₁ c₂ x := by
  have hle1 : r₁ * d.tileH ≤ (mLat + 1) * d.tileH := Nat.mul_le_mul_right _ (by omega)
  have hle2 : (mLat + 1) * d.tileH ≤ (r₂ + 1) * d.tileH := Nat.mul_le_mul_right _ (by omega)
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, rectMask_eq_true]
  constructor
  · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
    · exact ⟨h1, h2.trans hle2, h3, h4⟩
    · exact ⟨hle1.trans h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    rcases le_total (d.rowOf x) ((mLat + 1) * d.tileH) with h | h
    · exact Or.inl ⟨h1, h, h3, h4⟩
    · exact Or.inr ⟨h, h2, h3, h4⟩

/-- Every 8-neighbor edge in `[r₁, r₂] × [c₁, c₂]` lies wholly inside the upper or lower half
(8-neighbor steps change the row by at most `1`, so no edge can jump strictly across the shared seam
row `(mLat + 1) * tileH`). -/
theorem rectEdges_append_vert_mem_iff (d : TiledDEM) {r₁ mLat r₂ c₁ c₂ : ℕ}
    (hr₁ : r₁ ≤ mLat) (hm : mLat < r₂) (e : WeightedEdge d.totalCells ℤ) :
    e ∈ d.rectEdges r₁ mLat c₁ c₂ ++ d.rectEdges (mLat + 1) r₂ c₁ c₂ ↔
      e ∈ d.rectEdges r₁ r₂ c₁ c₂ := by
  have hle1 : r₁ * d.tileH ≤ (mLat + 1) * d.tileH := Nat.mul_le_mul_right _ (by omega)
  have hle2 : (mLat + 1) * d.tileH ≤ (r₂ + 1) * d.tileH := Nat.mul_le_mul_right _ (by omega)
  simp only [List.mem_append, rectEdges, List.mem_filter, Bool.and_eq_true, rectMask_eq_true]
  constructor
  · rintro (⟨he, ⟨h1, h2, h3, h4⟩, ⟨k1, k2, k3, k4⟩⟩ | ⟨he, ⟨h1, h2, h3, h4⟩, ⟨k1, k2, k3, k4⟩⟩)
    · exact ⟨he, ⟨h1, h2.trans hle2, h3, h4⟩, ⟨k1, k2.trans hle2, k3, k4⟩⟩
    · exact ⟨he, ⟨hle1.trans h1, h2, h3, h4⟩, ⟨hle1.trans k1, k2, k3, k4⟩⟩
  · rintro ⟨he, ⟨h1, h2, h3, h4⟩, ⟨k1, k2, k3, k4⟩⟩
    have hadj := ((mem_graphEdges d.globalGraph (surfaceWeight d.height) e).mp he).2.1
    have hstep := ((d.globalGraph_adj_iff e.u e.v).mp hadj).2.1
    by_cases h : d.rowOf e.u ≤ (mLat + 1) * d.tileH ∧ d.rowOf e.v ≤ (mLat + 1) * d.tileH
    · exact Or.inl ⟨he, ⟨h1, h.1, h3, h4⟩, ⟨k1, h.2, k3, k4⟩⟩
    · exact Or.inr ⟨he, ⟨by omega, h2, h3, h4⟩, ⟨by omega, k2, k3, k4⟩⟩

/-- Vertices of `[r₁, r₂] × [c₁, mLon]` and `[r₁, r₂] × [mLon + 1, c₂]` cover `[r₁, r₂] × [c₁, c₂]`
exactly. -/
theorem rectMask_union_horiz (d : TiledDEM) {r₁ r₂ c₁ mLon c₂ : ℕ}
    (hc₁ : c₁ ≤ mLon) (hm : mLon < c₂) (x : Fin d.totalCells) :
    (d.rectMask r₁ r₂ c₁ mLon x || d.rectMask r₁ r₂ (mLon + 1) c₂ x) =
      d.rectMask r₁ r₂ c₁ c₂ x := by
  have hle1 : c₁ * d.tileW ≤ (mLon + 1) * d.tileW := Nat.mul_le_mul_right _ (by omega)
  have hle2 : (mLon + 1) * d.tileW ≤ (c₂ + 1) * d.tileW := Nat.mul_le_mul_right _ (by omega)
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, rectMask_eq_true]
  constructor
  · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
    · exact ⟨h1, h2, h3, h4.trans hle2⟩
    · exact ⟨h1, h2, hle1.trans h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    rcases le_total (d.colOf x) ((mLon + 1) * d.tileW) with h | h
    · exact Or.inl ⟨h1, h2, h3, h⟩
    · exact Or.inr ⟨h1, h2, h, h4⟩

/-- Every 8-neighbor edge in `[r₁, r₂] × [c₁, c₂]` lies wholly inside the left or right half
(no 8-neighbor edge can jump strictly across the shared seam column `(mLon + 1) * tileW`). -/
theorem rectEdges_append_horiz_mem_iff (d : TiledDEM) {r₁ r₂ c₁ mLon c₂ : ℕ}
    (hc₁ : c₁ ≤ mLon) (hm : mLon < c₂) (e : WeightedEdge d.totalCells ℤ) :
    e ∈ d.rectEdges r₁ r₂ c₁ mLon ++ d.rectEdges r₁ r₂ (mLon + 1) c₂ ↔
      e ∈ d.rectEdges r₁ r₂ c₁ c₂ := by
  have hle1 : c₁ * d.tileW ≤ (mLon + 1) * d.tileW := Nat.mul_le_mul_right _ (by omega)
  have hle2 : (mLon + 1) * d.tileW ≤ (c₂ + 1) * d.tileW := Nat.mul_le_mul_right _ (by omega)
  simp only [List.mem_append, rectEdges, List.mem_filter, Bool.and_eq_true, rectMask_eq_true]
  constructor
  · rintro (⟨he, ⟨h1, h2, h3, h4⟩, ⟨k1, k2, k3, k4⟩⟩ | ⟨he, ⟨h1, h2, h3, h4⟩, ⟨k1, k2, k3, k4⟩⟩)
    · exact ⟨he, ⟨h1, h2, h3, h4.trans hle2⟩, ⟨k1, k2, k3, k4.trans hle2⟩⟩
    · exact ⟨he, ⟨h1, h2, hle1.trans h3, h4⟩, ⟨k1, k2, hle1.trans k3, k4⟩⟩
  · rintro ⟨he, ⟨h1, h2, h3, h4⟩, ⟨k1, k2, k3, k4⟩⟩
    have hadj := ((mem_graphEdges d.globalGraph (surfaceWeight d.height) e).mp he).2.1
    have hstep := ((d.globalGraph_adj_iff e.u e.v).mp hadj).2.2
    by_cases h : d.colOf e.u ≤ (mLon + 1) * d.tileW ∧ d.colOf e.v ≤ (mLon + 1) * d.tileW
    · exact Or.inl ⟨he, ⟨h1, h2, h3, h.1⟩, ⟨k1, k2, k3, h.2⟩⟩
    · exact Or.inr ⟨he, ⟨h1, h2, by omega, h4⟩, ⟨k1, k2, by omega, k4⟩⟩

end TiledDEM

/-! ### Algorithm 1 (`DQ`): Divide-and-Conquer Prominence Finder (Section V.B, lines 213–245) -/

/-- **Algorithm 1 (`DQ`)**: Divide-and-Conquer prominence finder on a seamless rectangular tiled
DEM (Section V.B, lines 213–245). Recursively partitions `[minLat, maxLat] × [minLon, maxLon]`
into four sub-rectangles (or two along latitude/longitude when one dimension has width 1), computes
single-tile summaries at leaves via the water sweep, and merges neighboring tile trees along shared
seams. -/
def dqSummary (d : TiledDEM) (minLat maxLat minLon maxLon : ℕ) : TileSummary d.totalCells :=
  if _hlat : minLat < maxLat then
    if _hlon : minLon < maxLon then
      let mLat := (minLat + maxLat) / 2
      let mLon := (minLon + maxLon) / 2
      let uL := dqSummary d minLat mLat minLon mLon
      let uR := dqSummary d minLat mLat (mLon + 1) maxLon
      let up := mergeSummaries d.height (d.rectBoundary minLat mLat minLon maxLon) uL uR
      let dL := dqSummary d (mLat + 1) maxLat minLon mLon
      let dR := dqSummary d (mLat + 1) maxLat (mLon + 1) maxLon
      let down := mergeSummaries d.height (d.rectBoundary (mLat + 1) maxLat minLon maxLon) dL dR
      mergeSummaries d.height (d.rectBoundary minLat maxLat minLon maxLon) up down
    else
      let mLat := (minLat + maxLat) / 2
      let up := dqSummary d minLat mLat minLon maxLon
      let down := dqSummary d (mLat + 1) maxLat minLon maxLon
      mergeSummaries d.height (d.rectBoundary minLat maxLat minLon maxLon) up down
  else if _hlon : minLon < maxLon then
    let mLon := (minLon + maxLon) / 2
    let left := dqSummary d minLat maxLat minLon mLon
    let right := dqSummary d minLat maxLat (mLon + 1) maxLon
    mergeSummaries d.height (d.rectBoundary minLat maxLat minLon maxLon) left right
  else
    buildTileSummary d.height (d.rectBoundary minLat maxLat minLon maxLon)
      (d.rectEdges minLat maxLat minLon maxLon)
termination_by (maxLat - minLat) + (maxLon - minLon)
decreasing_by all_goals omega

/-- 4-way split equation for `dqSummary` when `minLat < maxLat` and `minLon < maxLon`. -/
theorem dqSummary_quad (d : TiledDEM) {minLat maxLat minLon maxLon : ℕ}
    (hlat : minLat < maxLat) (hlon : minLon < maxLon) :
    dqSummary d minLat maxLat minLon maxLon =
      let mLat := (minLat + maxLat) / 2
      let mLon := (minLon + maxLon) / 2
      let up := mergeSummaries d.height (d.rectBoundary minLat mLat minLon maxLon)
        (dqSummary d minLat mLat minLon mLon) (dqSummary d minLat mLat (mLon + 1) maxLon)
      let down := mergeSummaries d.height (d.rectBoundary (mLat + 1) maxLat minLon maxLon)
        (dqSummary d (mLat + 1) maxLat minLon mLon)
        (dqSummary d (mLat + 1) maxLat (mLon + 1) maxLon)
      mergeSummaries d.height (d.rectBoundary minLat maxLat minLon maxLon) up down := by
  conv_lhs => unfold dqSummary
  simp only [hlat, hlon, ↓reduceDIte]

/-- Vertical 2-way split equation for `dqSummary` when `minLat < maxLat` and `¬ minLon < maxLon`.
-/
theorem dqSummary_vert (d : TiledDEM) {minLat maxLat minLon maxLon : ℕ}
    (hlat : minLat < maxLat) (hlon : ¬ minLon < maxLon) :
    dqSummary d minLat maxLat minLon maxLon =
      let mLat := (minLat + maxLat) / 2
      mergeSummaries d.height (d.rectBoundary minLat maxLat minLon maxLon)
        (dqSummary d minLat mLat minLon maxLon) (dqSummary d (mLat + 1) maxLat minLon maxLon) := by
  conv_lhs => unfold dqSummary
  simp only [hlat, hlon, ↓reduceDIte]

/-- Horizontal 2-way split equation for `dqSummary` when `¬ minLat < maxLat` and `minLon < maxLon`.
-/
theorem dqSummary_horiz (d : TiledDEM) {minLat maxLat minLon maxLon : ℕ}
    (hlat : ¬ minLat < maxLat) (hlon : minLon < maxLon) :
    dqSummary d minLat maxLat minLon maxLon =
      let mLon := (minLon + maxLon) / 2
      mergeSummaries d.height (d.rectBoundary minLat maxLat minLon maxLon)
        (dqSummary d minLat maxLat minLon mLon) (dqSummary d minLat maxLat (mLon + 1) maxLon) := by
  conv_lhs => unfold dqSummary
  simp only [hlat, hlon, ↓reduceDIte]

/-- Base-case equation for `dqSummary` on a single tile (`¬ minLat < maxLat`, `¬ minLon < maxLon`).
-/
theorem dqSummary_base (d : TiledDEM) {minLat maxLat minLon maxLon : ℕ}
    (hlat : ¬ minLat < maxLat) (hlon : ¬ minLon < maxLon) :
    dqSummary d minLat maxLat minLon maxLon =
      buildTileSummary d.height (d.rectBoundary minLat maxLat minLon maxLon)
        (d.rectEdges minLat maxLat minLon maxLon) := by
  conv_lhs => unfold dqSummary
  simp only [hlat, hlon, ↓reduceDIte]

/-- **Section V.B Inductive Correctness of Algorithm 1**:
For every valid tile rectangle `[minLat, maxLat] × [minLon, maxLon]`, `dqSummary` returns a
`ValidSummary` preserving exact minimax paths across all outside peaks and outer boundary cells and
exact finalized key cols for all eliminated inside peaks. -/
theorem dqSummary_valid (d : TiledDEM) (minLat maxLat minLon maxLon : ℕ)
    (hr : minLat ≤ maxLat) (hr₂ : maxLat < d.numRows)
    (hc : minLon ≤ maxLon) (hc₂ : maxLon < d.numCols) :
    ValidSummary d.height
      (d.rectMask minLat maxLat minLon maxLon)
      (d.rectBoundary minLat maxLat minLon maxLon)
      (d.rectEdges minLat maxLat minLon maxLon)
      (dqSummary d minLat maxLat minLon maxLon) := by
  unfold dqSummary
  split_ifs with hlat hlon hlon'
  · -- 4-way split (`minLat < maxLat ∧ minLon < maxLon`).
    let mLat := (minLat + maxLat) / 2
    let mLon := (minLon + maxLon) / 2
    have h1 : minLat ≤ mLat := by omega
    have h2 : mLat < maxLat := by omega
    have h3 : minLon ≤ mLon := by omega
    have h4 : mLon < maxLon := by omega
    have huL := dqSummary_valid d minLat mLat minLon mLon h1 (by omega) h3 (by omega)
    have huR := dqSummary_valid d minLat mLat (mLon + 1) maxLon h1 (by omega) (by omega) hc₂
    have hup := (validSummary_mergeSummaries
      (d.rect_gluingSpec_horiz h1 (by omega) h3 h4 hc₂) huL huR).congr
      (d.rectMask_union_horiz h3 h4) (d.rectEdges_append_horiz_mem_iff h3 h4)
    have hdL := dqSummary_valid d (mLat + 1) maxLat minLon mLon (by omega) hr₂ h3 (by omega)
    have hdR := dqSummary_valid d (mLat + 1) maxLat (mLon + 1) maxLon (by omega) hr₂ (by omega) hc₂
    have hdown := (validSummary_mergeSummaries
      (d.rect_gluingSpec_horiz (by omega) hr₂ h3 h4 hc₂) hdL hdR).congr
      (d.rectMask_union_horiz h3 h4) (d.rectEdges_append_horiz_mem_iff h3 h4)
    exact (validSummary_mergeSummaries
      (d.rect_gluingSpec_vert h1 h2 hr₂ hc hc₂) hup hdown).congr
      (d.rectMask_union_vert h1 h2) (d.rectEdges_append_vert_mem_iff h1 h2)
  · -- Vertical 2-way split (`minLat < maxLat ∧ minLon = maxLon`).
    let mLat := (minLat + maxLat) / 2
    have h1 : minLat ≤ mLat := by omega
    have h2 : mLat < maxLat := by omega
    have hup := dqSummary_valid d minLat mLat minLon maxLon h1 (by omega) hc hc₂
    have hdown := dqSummary_valid d (mLat + 1) maxLat minLon maxLon (by omega) hr₂ hc hc₂
    exact (validSummary_mergeSummaries
      (d.rect_gluingSpec_vert h1 h2 hr₂ hc hc₂) hup hdown).congr
      (d.rectMask_union_vert h1 h2) (d.rectEdges_append_vert_mem_iff h1 h2)
  · -- Horizontal 2-way split (`minLat = maxLat ∧ minLon < maxLon`).
    let mLon := (minLon + maxLon) / 2
    have h3 : minLon ≤ mLon := by omega
    have h4 : mLon < maxLon := by omega
    have hL := dqSummary_valid d minLat maxLat minLon mLon hr hr₂ h3 (by omega)
    have hR := dqSummary_valid d minLat maxLat (mLon + 1) maxLon hr hr₂ (by omega) hc₂
    exact (validSummary_mergeSummaries
      (d.rect_gluingSpec_horiz hr hr₂ h3 h4 hc₂) hL hR).congr
      (d.rectMask_union_horiz h3 h4) (d.rectEdges_append_horiz_mem_iff h3 h4)
  · -- Base case (`minLat = maxLat ∧ minLon = maxLon`): single tile.
    exact validSummary_buildTileSummary (d.rect_validRegion hr hr₂ hc hc₂)
termination_by (maxLat - minLat) + (maxLon - minLon)
decreasing_by all_goals omega

/-- Complete Divide-and-Conquer prominence computation for every cell of `d`: execute Algorithm 1
over the full tile grid `[0, numRows - 1] × [0, numCols - 1]` and finalize the root summary. -/
def dqProminence (d : TiledDEM) : Fin d.totalCells → ℤ :=
  finalizeRootProminence d.height (dqSummary d 0 (d.numRows - 1) 0 (d.numCols - 1))

/-- **Main Theorem (Section V.B Global Correctness of Algorithm 1)**:
For every seamless tiled DEM `d` and every grid cell `x : Fin d.totalCells`, the Divide-and-Conquer
tile-merging algorithm `dqProminence d x` computes the exact global mountain prominence of `x` on
the full 8-neighbor king grid `d.globalGraph`. -/
theorem dqProminence_exact (d : TiledDEM) (x : Fin d.totalCells) :
    dqProminence d x =
      prominence d.globalGraph d.height (surfaceWeight d.height) d.globalGraph_connected x := by
  have hR := d.hR
  have hC := d.hC
  have hmask_full : ∀ z : Fin d.totalCells,
      d.rectMask 0 (d.numRows - 1) 0 (d.numCols - 1) z = true := by
    intro z
    rw [TiledDEM.rectMask_eq_true]
    have hr := d.rowOf_lt z
    have hc := d.colOf_lt z
    change d.rowOf z < d.numRows * d.tileH + 1 at hr
    change d.colOf z < d.numCols * d.tileW + 1 at hc
    have hr' : d.numRows - 1 + 1 = d.numRows := by omega
    have hc' : d.numCols - 1 + 1 = d.numCols := by omega
    rw [hr', hc']
    exact ⟨by simp, by omega, by simp, by omega⟩
  have hedges_full : ∀ e : WeightedEdge d.totalCells ℤ,
      e ∈ d.rectEdges 0 (d.numRows - 1) 0 (d.numCols - 1) ↔
        e ∈ graphEdges d.globalGraph (surfaceWeight d.height) := by
    intro e
    simp [TiledDEM.rectEdges, hmask_full]
  have hvalid := (dqSummary_valid d 0 (d.numRows - 1) 0 (d.numCols - 1)
    (Nat.zero_le _) (by omega) (Nat.zero_le _) (by omega)).congr hmask_full hedges_full
  have hb_all :
      EdgeListHeightBounded d.height (graphEdges d.globalGraph (surfaceWeight d.height)) := by
    intro e he
    have hw := ((mem_graphEdges d.globalGraph (surfaceWeight d.height) e).mp he).2.2
    rw [hw, surfaceWeight_mk]
  have hG_all :
      toSimpleGraph (graphEdges d.globalGraph (surfaceWeight d.height)) = d.globalGraph :=
    toSimpleGraph_graphEdges d.globalGraph (surfaceWeight d.height)
  have hconn_all :
      (toSimpleGraph (graphEdges d.globalGraph (surfaceWeight d.height))).Connected := by
    rw [hG_all]; exact d.globalGraph_connected
  have hexact := finalizeRootProminence_exact hb_all hconn_all hvalid x
  have hw_eq : ∀ ⦃a b : Fin d.totalCells⦄,
      (toSimpleGraph (graphEdges d.globalGraph (surfaceWeight d.height))).Adj a b →
      maxEdgeWeight (graphEdges d.globalGraph (surfaceWeight d.height)) s(a, b) =
        surfaceWeight d.height s(a, b) := fun a b hab ↦
    maxEdgeWeight_graphEdges d.globalGraph (surfaceWeight d.height) (hG_all ▸ hab)
  exact hexact.trans
    (prominence_congr hG_all d.height hw_eq hconn_all d.globalGraph_connected x)

end Papers.arxiv_2607_26496
