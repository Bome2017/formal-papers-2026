module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Megha Pandey, Pavjeet Singh, Saurabh Kumar
   Katiyar, Tanmoy Som, "Generalized multivariate Fractal Interpolation Function and
   $\alpha$-Fractal Function", arXiv:2608.17991v1, https://arxiv.org/abs/2608.17991. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_17991/README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson
public import PaperLib.Dynamics.IteratedFunctionSystem.WeightedSkewProd
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.UnitInterval

/-!
# Multivariate Grids, Subinterval Contractions, and Graph Metric Spaces

This module formalizes the geometric, topological, and metric foundations in Lean with standard
axioms for multivariate fractal interpolation functions and $\alpha$-fractal functions on the
$q$-dimensional unit hypercube $I^q = [0, 1]^q$ from Pandey, Singh, Katiyar, and Som
(`arXiv:2608.17991v1`):

1. **Unit hypercube $I^q$ and uniform continuous-function metric $d_{\mathcal{C}}$**: the compact
   product cube `UnitCube q`, its topological boundary `cubeBoundary q`, the uniform distance
   characterization `dist_continuousMap_unitCube_eq_iSup`, and maximum attainment
   `exists_mem_dist_eq_abs_sub`.
2. **Rectangular grid $\Delta$, index types, and endpoint shift $\eta$**: strict partitions
   `IsGridPartition`, cell/node/corner index types (`CellIndex`, `NodeIndex`, `CornerIndex`),
   grid nodes `gridPoint`, cube corners `cornerPoint`, the grid net `gridNet`, and the endpoint
   index maps `cellEndpointNode` and `etaInt`.
3. **Subintervals, subcells, and contractive subinterval homeomorphisms**: coordinate subintervals
   `subInterval`, closed subcells `subCell` covering $I^q$, overlap and grid-vertex incidence
   lemmas, general contractive subinterval homeomorphism systems `IsSubintervalSystem`, coordinate
   cell maps `cellMap` and `cellInvMap`, and the canonical affine subinterval system
   `isSubintervalSystem_affine`.
4. **Euclidean graph space $(X, \mathcal{D}_0)$ and weighted graph space
   $(X, \mathcal{D}_\theta)$**: complete metric wrappers `EuclidGraphSpace q` and
   `WeightedGraphSpace q θ`, explicit Euclidean and weighted $\ell^1$ distance formulas,
   bi-Lipschitz homeomorphisms, induced Hausdorff hyperspace homeomorphism
   `weightedEuclidCompactsHomeomorph`, and Polish Borel structure on `WeightedGraphSpace q θ`.
5. **Interpolation function spaces $\mathcal{C}^*(I^q)$ and $\mathcal{C}^{**}(I^q)$**:
   corner-matching and full-grid-interpolating closed subsets `cornerInterpSet` and `gridInterpSet`
   of `C(UnitCube q, ℝ)`, completeness, and explicit multilinear and tensor-Lagrange nonemptiness
   proofs.

## Main declarations

- `Papers.arxiv_2608_17991.UnitCube`, `Papers.arxiv_2608_17991.cubeBoundary`,
  `Papers.arxiv_2608_17991.dist_continuousMap_unitCube_eq_iSup`,
  `Papers.arxiv_2608_17991.exists_mem_dist_eq_abs_sub`
- `Papers.arxiv_2608_17991.IsGridPartition`, `Papers.arxiv_2608_17991.CellIndex`,
  `Papers.arxiv_2608_17991.NodeIndex`, `Papers.arxiv_2608_17991.CornerIndex`,
  `Papers.arxiv_2608_17991.gridPoint`, `Papers.arxiv_2608_17991.cornerPoint`,
  `Papers.arxiv_2608_17991.gridNet`, `Papers.arxiv_2608_17991.cellEndpointNode`,
  `Papers.arxiv_2608_17991.etaInt`
- `Papers.arxiv_2608_17991.subInterval`, `Papers.arxiv_2608_17991.subCell`,
  `Papers.arxiv_2608_17991.IsSubintervalSystem`, `Papers.arxiv_2608_17991.cellMap`,
  `Papers.arxiv_2608_17991.cellInvMap`,
  `Papers.arxiv_2608_17991.isSubintervalSystem_affine`
- `Papers.arxiv_2608_17991.EuclidGraphSpace`, `Papers.arxiv_2608_17991.WeightedGraphSpace`,
  `Papers.arxiv_2608_17991.weightedEuclidHomeomorph`,
  `Papers.arxiv_2608_17991.weightedEuclidCompactsHomeomorph`
- `Papers.arxiv_2608_17991.cornerInterpSet`, `Papers.arxiv_2608_17991.gridInterpSet`,
  `Papers.arxiv_2608_17991.nonempty_cornerInterpSet`,
  `Papers.arxiv_2608_17991.IsGridPartition.nonempty_gridInterpSet`

## Source correspondence

- Notations ($I^q$, $\mathcal{C}(I^q)$, $d_{\mathcal{C}}$): `UnitCube`, `cubeBoundary`,
  `dist_continuousMap_unitCube_eq_iSup`, `exists_mem_dist_eq_abs_sub`
- Rectangular grid $\Delta$, index sets $\Sigma_N, \Sigma_{N,0}, \partial\Sigma_{N,0}$, and shift
  $\eta$: `IsGridPartition`, `CellIndex`, `NodeIndex`, `CornerIndex`, `cornerToNode`, `gridPoint`,
  `cornerPoint`, `gridNet`, `cellEndpointNode`, `etaInt`
- Equation `affine` (contractive subinterval homeomorphisms $u_{k, i_k} : I_k \to I_{k, i_k}$):
  `subInterval`, `subCell`, `IsSubintervalSystem`, `cellMap`, `cellInvMap`, `affineSubMap`,
  `affineSubInvMap`, `affineSubScale`, `isSubintervalSystem_affine`
- Euclidean metric $\mathcal{D}_0$ and weighted metric $\mathcal{D}_\theta$ on
  $X = I^q \times \mathbb{R}$: `EuclidGraphSpace`, `dist_euclidGraphSpace_eq`,
  `WeightedGraphSpace`, `dist_weightedGraphSpace_eq`, `weightedEuclidHomeomorph`,
  `weightedEuclidCompactsHomeomorph`
- Interpolation spaces $\mathcal{C}^*(I^q)$ and $\mathcal{C}^{**}(I^q)$: `cornerInterpSet`,
  `gridInterpSet`, `isClosed_cornerInterpSet`, `isClosed_gridInterpSet`,
  `nonempty_cornerInterpSet`, `IsGridPartition.nonempty_gridInterpSet`

## Formalization Notes

None in the grid and metric definitions; in dimensions $q \ge 2$, corner matching alone does not
imply boundary-face matching across adjacent subcells (formalized via `cubeBoundary` vs
`CornerIndex` and `mem_cubeBoundary_dim_one_iff` in dimension $q = 1$).
-/

public section

namespace Papers.arxiv_2608_17991

open Set TopologicalSpace Metric MeasureTheory
open scoped NNReal ENNReal unitInterval

/-! ### 1. Unit hypercube $I^q$ and uniform continuous-function metric $d_{\mathcal{C}}$ -/

section UnitHypercube

/-- The $q$-dimensional unit hypercube $I^q = [0, 1]^q$, represented as functions
`Fin q → unitInterval`. -/
abbrev UnitCube (q : ℕ) : Type := Fin q → unitInterval

/-- The topological boundary $\partial I^q$ of the unit hypercube, consisting of points with at
least one coordinate equal to $0$ or $1$. -/
def cubeBoundary (q : ℕ) : Set (UnitCube q) :=
  {x | ∃ k : Fin q, (x k : ℝ) = 0 ∨ (x k : ℝ) = 1}

/-- Definitional unfolding of `cubeBoundary`. -/
lemma cubeBoundary_def (q : ℕ) :
    cubeBoundary q = {x | ∃ k : Fin q, (x k : ℝ) = 0 ∨ (x k : ℝ) = 1} := by rfl

/-- Membership characterization for `cubeBoundary q`. -/
@[simp, grind =]
lemma mem_cubeBoundary_iff {q : ℕ} {x : UnitCube q} :
    x ∈ cubeBoundary q ↔ ∃ k : Fin q, (x k : ℝ) = 0 ∨ (x k : ℝ) = 1 := by rfl

/-- Characterization of `cubeBoundary q` in terms of `unitInterval` endpoints `0` and `1`. -/
lemma mem_cubeBoundary_iff_eq_zero_or_one {q : ℕ} {x : UnitCube q} :
    x ∈ cubeBoundary q ↔ ∃ k : Fin q, x k = 0 ∨ x k = 1 := by
  simp only [mem_cubeBoundary_iff, Subtype.ext_iff, Icc.coe_zero, Icc.coe_one]

/-- The boundary `cubeBoundary q` is a closed subset of `UnitCube q`. -/
theorem isClosed_cubeBoundary (q : ℕ) : IsClosed (cubeBoundary q) := by
  have h_eq : cubeBoundary q =
      ⋃ k : Fin q, {x : UnitCube q | (x k : ℝ) = 0} ∪ {x : UnitCube q | (x k : ℝ) = 1} := by
    ext x; simp only [mem_cubeBoundary_iff, mem_iUnion, mem_union, mem_ofPred_eq]
  rw [h_eq]
  refine isClosed_iUnion_of_finite fun k ↦ IsClosed.union ?_ ?_
  · exact isClosed_eq (continuous_subtype_val.comp (continuous_apply k)) continuous_const
  · exact isClosed_eq (continuous_subtype_val.comp (continuous_apply k)) continuous_const

/-- Pointwise bound $|g(x) - h(x)| \le \mathrm{dist}(g, h)$ for continuous functions on
`UnitCube q`. -/
theorem abs_sub_apply_le_dist {q : ℕ} (g h : C(UnitCube q, ℝ)) (x : UnitCube q) :
    |g x - h x| ≤ dist g h := by
  simpa only [Real.dist_eq] using ContinuousMap.dist_apply_le_dist x (f := g) (g := h)

/-- Uniform distance formula $d_{\mathcal{C}}(g, h) = \sup_{x \in I^q} |g(x) - h(x)|$ on
`C(UnitCube q, ℝ)`. -/
theorem dist_continuousMap_unitCube_eq_iSup {q : ℕ} (g h : C(UnitCube q, ℝ)) :
    dist g h = ⨆ x : UnitCube q, |g x - h x| := by
  simpa only [Real.dist_eq] using ContinuousMap.dist_eq_iSup (f := g) (g := h)

/-- On the compact nonempty hypercube `UnitCube q`, there exists a point $x \in I^q$ attaining
the uniform distance $\mathrm{dist}(g, h) = |g(x) - h(x)|$. -/
theorem exists_mem_dist_eq_abs_sub {q : ℕ} (g h : C(UnitCube q, ℝ)) :
    ∃ x : UnitCube q, dist g h = |g x - h x| := by
  have hcont : Continuous (fun x : UnitCube q ↦ |g x - h x|) :=
    continuous_abs.comp (g.continuous.sub h.continuous)
  obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hcont.continuousOn
  refine ⟨x₀, le_antisymm ?_ (abs_sub_apply_le_dist g h x₀)⟩
  rw [ContinuousMap.dist_le (abs_nonneg (g x₀ - h x₀))]
  exact fun x ↦ Real.dist_eq (g x) (h x) ▸ isMaxOn_iff.mp hx₀ x (mem_univ x)

end UnitHypercube

/-! ### 2. Rectangular grid $\Delta$, index sets, and endpoint shift $\eta$ -/

section RectangularGrid

/-- A rectangular grid partition of $I^q$ with subdivision counts
$N : \mathrm{Fin}\,q \to \mathbb{N}$ and strictly increasing coordinate nodes
$0 = x_{k, 0} < \dots < x_{k, N_k} = 1$ with $N_k > 1$ for every coordinate $k$. -/
def IsGridPartition {q : ℕ} (N : Fin q → ℕ)
    (xNode : ∀ k : Fin q, Fin (N k + 1) → unitInterval) : Prop :=
  (∀ k, 1 < N k) ∧ (∀ k, (xNode k 0 : ℝ) = 0) ∧
  (∀ k, (xNode k (Fin.last (N k)) : ℝ) = 1) ∧ (∀ k, StrictMono (xNode k))

/-- Multi-index type $\prod_{k=1}^q \Sigma_{N_k}$ indexing the subcells of the rectangular grid. -/
abbrev CellIndex {q : ℕ} (N : Fin q → ℕ) : Type := ∀ k : Fin q, Fin (N k)

/-- Multi-index type $\prod_{k=1}^q \Sigma_{N_k, 0}$ indexing all grid nodes of $\Delta$. -/
abbrev NodeIndex {q : ℕ} (N : Fin q → ℕ) : Type := ∀ k : Fin q, Fin (N k + 1)

/-- Boolean multi-index type $\prod_{k=1}^q \partial \Sigma_{N_k, 0} \cong \{0, 1\}^q$ indexing
the $2^q$ corners of the hypercube. -/
abbrev CornerIndex (q : ℕ) : Type := Fin q → Bool

/-- Embed a corner multi-index `ε : CornerIndex q` into `NodeIndex N` by sending `false` to `0`
and `true` to `Fin.last (N k)` in each coordinate. -/
def cornerToNode {q : ℕ} (N : Fin q → ℕ) (ε : CornerIndex q) (k : Fin q) : Fin (N k + 1) :=
  if ε k then Fin.last (N k) else 0

/-- The grid node $(x_{1, m_1}, \dots, x_{q, m_q}) \in I^q$ associated with `m : NodeIndex N`. -/
def gridPoint {q : ℕ} {N : Fin q → ℕ} (xNode : ∀ k, Fin (N k + 1) → unitInterval)
    (m : NodeIndex N) : UnitCube q :=
  fun k ↦ xNode k (m k)

/-- The corner vertex of $I^q$ indexed by `ε : CornerIndex q`, with $k$-th coordinate $1$ when
`ε k = true` and $0$ when `ε k = false`. -/
def cornerPoint {q : ℕ} (ε : CornerIndex q) : UnitCube q :=
  fun k ↦ if ε k then 1 else 0

/-- The rectangular grid net $\Delta \subseteq I^q$, defined as the range of `gridPoint xNode`. -/
def gridNet {q : ℕ} {N : Fin q → ℕ} (xNode : ∀ k, Fin (N k + 1) → unitInterval) :
    Set (UnitCube q) :=
  Set.range (gridPoint xNode)

/-- Map sending a subcell index `idx : CellIndex N` and a corner `ε : CornerIndex q` to the
corresponding endpoint node index of that subcell (`idx k + 1` when `ε k = true`, and `idx k`
when `ε k = false`). -/
def cellEndpointNode {q : ℕ} {N : Fin q → ℕ} (idx : CellIndex N) (ε : CornerIndex q) :
    NodeIndex N :=
  fun k ↦ if ε k then (idx k).succ else (idx k).castSucc

/-- The paper's integer endpoint index shift $\eta(i, m)$, sending $m = 0$ to $i - 1$ and any
non-zero $m$ (in particular $m = N_k > 1$) to $i$. -/
def etaInt (i m : ℤ) : ℤ :=
  if m = 0 then i - 1 else i

section GridAPI

variable {q : ℕ} {N : Fin q → ℕ} {xNode : ∀ k : Fin q, Fin (N k + 1) → unitInterval}

/-- Definitional unfolding of `IsGridPartition`. -/
lemma isGridPartition_def (N : Fin q → ℕ) (xNode : ∀ k : Fin q, Fin (N k + 1) → unitInterval) :
    IsGridPartition N xNode =
      ((∀ k, 1 < N k) ∧ (∀ k, (xNode k 0 : ℝ) = 0) ∧
       (∀ k, (xNode k (Fin.last (N k)) : ℝ) = 1) ∧ (∀ k, StrictMono (xNode k))) := by rfl

/-- Simp characterization of `IsGridPartition`. -/
@[grind =]
lemma isGridPartition_iff :
    IsGridPartition N xNode ↔
      (∀ k, 1 < N k) ∧ (∀ k, (xNode k 0 : ℝ) = 0) ∧
      (∀ k, (xNode k (Fin.last (N k)) : ℝ) = 1) ∧ (∀ k, StrictMono (xNode k)) := by rfl

/-- Every coordinate subdivision count satisfies $1 < N_k$. -/
lemma IsGridPartition.one_lt (hG : IsGridPartition N xNode) (k : Fin q) : 1 < N k := by
  exact hG.1 k

/-- Every coordinate subdivision count is strictly positive ($0 < N_k$). -/
lemma IsGridPartition.pos (hG : IsGridPartition N xNode) (k : Fin q) : 0 < N k :=
  Nat.zero_lt_of_lt (hG.one_lt k)

/-- The initial node in coordinate $k$ coerces to $0 \in \mathbb{R}$. -/
lemma IsGridPartition.node_zero_coe (hG : IsGridPartition N xNode) (k : Fin q) :
    (xNode k 0 : ℝ) = 0 := by exact hG.2.1 k

/-- The initial node in coordinate $k$ equals `0 : unitInterval`. -/
lemma IsGridPartition.node_zero (hG : IsGridPartition N xNode) (k : Fin q) : xNode k 0 = 0 :=
  Subtype.ext (hG.node_zero_coe k)

/-- The terminal node in coordinate $k$ coerces to $1 \in \mathbb{R}$. -/
lemma IsGridPartition.node_last_coe (hG : IsGridPartition N xNode) (k : Fin q) :
    (xNode k (Fin.last (N k)) : ℝ) = 1 := by exact hG.2.2.1 k

/-- The terminal node in coordinate $k$ equals `1 : unitInterval`. -/
lemma IsGridPartition.node_last (hG : IsGridPartition N xNode) (k : Fin q) :
    xNode k (Fin.last (N k)) = 1 := Subtype.ext (hG.node_last_coe k)

/-- The coordinate node sequence `xNode k` is strictly monotone. -/
lemma IsGridPartition.strictMono (hG : IsGridPartition N xNode) (k : Fin q) :
    StrictMono (xNode k) := by exact hG.2.2.2 k

/-- Real-valued strict monotonicity of the coordinate node sequence `xNode k`. -/
lemma IsGridPartition.strictMono_coe (hG : IsGridPartition N xNode) (k : Fin q) :
    StrictMono (fun j ↦ (xNode k j : ℝ)) :=
  fun _ _ hij ↦ Subtype.coe_lt_coe.mpr (hG.strictMono k hij)

/-- Injectivity of `xNode k` under `IsGridPartition`. -/
lemma IsGridPartition.injective (hG : IsGridPartition N xNode) (k : Fin q) :
    Function.Injective (xNode k) := (hG.strictMono k).injective

/-- Under `IsGridPartition N xNode`, the subcell index set `CellIndex N` is nonempty. -/
lemma IsGridPartition.nonempty_cellIndex (hG : IsGridPartition N xNode) : Nonempty (CellIndex N) :=
  ⟨fun k ↦ ⟨0, hG.pos k⟩⟩

/-- Definitional unfolding of `cornerToNode`. -/
lemma cornerToNode_def (N : Fin q → ℕ) (ε : CornerIndex q) :
    cornerToNode N ε = fun k ↦ if ε k then Fin.last (N k) else 0 := by rfl

/-- Coordinatewise evaluation of `cornerToNode`. -/
@[simp, grind =]
lemma cornerToNode_apply (N : Fin q → ℕ) (ε : CornerIndex q) (k : Fin q) :
    cornerToNode N ε k = if ε k then Fin.last (N k) else 0 := by rfl

/-- Under `IsGridPartition`, `cornerToNode N` is injective. -/
lemma IsGridPartition.cornerToNode_injective (hG : IsGridPartition N xNode) :
    Function.Injective (cornerToNode N) := by
  intro ε₁ ε₂ h; ext k
  have hk := congrFun h k; simp only [cornerToNode_apply] at hk
  have hne : (Fin.last (N k) : Fin (N k + 1)) ≠ 0 :=
    fun h0 ↦ Nat.ne_of_gt (hG.pos k) (congrArg Fin.val h0)
  cases h1 : ε₁ k <;> cases h2 : ε₂ k <;> simp_all

/-- Definitional unfolding of `gridPoint`. -/
lemma gridPoint_def (xNode : ∀ k, Fin (N k + 1) → unitInterval) (m : NodeIndex N) :
    gridPoint xNode m = fun k ↦ xNode k (m k) := by rfl

/-- Coordinatewise evaluation of `gridPoint`. -/
@[simp, grind =]
lemma gridPoint_apply (xNode : ∀ k, Fin (N k + 1) → unitInterval)
    (m : NodeIndex N) (k : Fin q) : gridPoint xNode m k = xNode k (m k) := by rfl

/-- Under `IsGridPartition`, distinct node multi-indices determine distinct points of $I^q$. -/
theorem gridPoint_injective (hG : IsGridPartition N xNode) :
    Function.Injective (gridPoint xNode) :=
  fun _ _ hm ↦ funext fun k ↦ hG.injective k (congrFun hm k)

/-- Definitional unfolding of `cornerPoint`. -/
lemma cornerPoint_def (ε : CornerIndex q) : cornerPoint ε = fun k ↦ if ε k then 1 else 0 := by rfl

/-- Coordinatewise evaluation of `cornerPoint`. -/
@[simp, grind =]
lemma cornerPoint_apply (ε : CornerIndex q) (k : Fin q) :
    cornerPoint ε k = if ε k then 1 else 0 := by rfl

/-- Under `IsGridPartition`, evaluating `gridPoint xNode` at `cornerToNode N ε` yields
`cornerPoint ε`. -/
@[simp]
theorem IsGridPartition.gridPoint_cornerToNode (hG : IsGridPartition N xNode)
    (ε : CornerIndex q) : gridPoint xNode (cornerToNode N ε) = cornerPoint ε := by
  ext k; simp only [gridPoint_apply, cornerToNode_apply, cornerPoint_apply]
  cases ε k <;> simp [hG.node_zero_coe k, hG.node_last_coe k]

/-- The map `cornerPoint : CornerIndex q → UnitCube q` is injective. -/
theorem cornerPoint_injective (q : ℕ) : Function.Injective (cornerPoint (q := q)) := by
  intro ε₁ ε₂ h; ext k
  have hk : ((cornerPoint ε₁ k : unitInterval) : ℝ) = (cornerPoint ε₂ k : ℝ) :=
    congrArg Subtype.val (congrFun h k)
  simp only [cornerPoint_apply] at hk
  cases h1 : ε₁ k <;> cases h2 : ε₂ k <;> simp_all

/-- When $0 < q$, every corner point belongs to `cubeBoundary q`. -/
theorem cornerPoint_mem_cubeBoundary (hq : 0 < q) (ε : CornerIndex q) :
    cornerPoint ε ∈ cubeBoundary q := by
  refine ⟨⟨0, hq⟩, ?_⟩
  simp only [cornerPoint_apply]; cases ε ⟨0, hq⟩ <;> simp

/-- In dimension $q = 1$, a point of `UnitCube 1` lies in `cubeBoundary 1` if and only if it is
one of the two corner points `cornerPoint ε`. -/
theorem mem_cubeBoundary_dim_one_iff (x : UnitCube 1) :
    x ∈ cubeBoundary 1 ↔ ∃ ε : CornerIndex 1, x = cornerPoint ε := by
  constructor
  · rintro ⟨k, hk0 | hk1⟩
    · exact ⟨fun _ ↦ false, by ext j; rw [Subsingleton.elim j k]; simp [hk0]⟩
    · exact ⟨fun _ ↦ true, by ext j; rw [Subsingleton.elim j k]; simp [hk1]⟩
  · rintro ⟨ε, rfl⟩; exact cornerPoint_mem_cubeBoundary Nat.one_pos ε

/-- Definitional unfolding of `gridNet`. -/
lemma gridNet_def (xNode : ∀ k, Fin (N k + 1) → unitInterval) :
    gridNet xNode = Set.range (gridPoint xNode) := by rfl

/-- Membership characterization for `gridNet`. -/
@[simp, grind =]
lemma mem_gridNet_iff {x : UnitCube q} :
    x ∈ gridNet xNode ↔ ∃ m : NodeIndex N, gridPoint xNode m = x := by rfl

/-- Definitional unfolding of `cellEndpointNode`. -/
lemma cellEndpointNode_def (idx : CellIndex N) (ε : CornerIndex q) :
    cellEndpointNode idx ε = fun k ↦ if ε k then (idx k).succ else (idx k).castSucc := by rfl

/-- Coordinatewise evaluation of `cellEndpointNode`. -/
@[simp, grind =]
lemma cellEndpointNode_apply (idx : CellIndex N) (ε : CornerIndex q) (k : Fin q) :
    cellEndpointNode idx ε k = if ε k then (idx k).succ else (idx k).castSucc := by rfl

/-- Definitional unfolding of `etaInt`. -/
lemma etaInt_def (i m : ℤ) : etaInt i m = if m = 0 then i - 1 else i := by rfl

/-- Left-endpoint shift `etaInt i 0 = i - 1`. -/
@[simp, grind =]
lemma etaInt_zero (i : ℤ) : etaInt i 0 = i - 1 := by rfl

/-- For any non-zero integer $m$, `etaInt i m = i`. -/
lemma etaInt_of_ne_zero (i : ℤ) {m : ℤ} (hm : m ≠ 0) : etaInt i m = i := by
  exact ite_eq_right hm

/-- When $1 < n$, `etaInt i (n : ℤ) = i`. -/
@[simp]
lemma etaInt_natCast_of_one_lt (i : ℤ) {n : ℕ} (hn : 1 < n) : etaInt i (n : ℤ) = i :=
  etaInt_of_ne_zero i (Int.natCast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt hn)))

/-- Exact correspondence between the 1-indexed shift $\eta(i_k + 1, k_k)$ in the paper and the
0-indexed subcell endpoint map `cellEndpointNode idx ε k` under `1 < N k`. -/
theorem cellEndpointNode_val_eq_etaInt (hN : ∀ k, 1 < N k) (idx : CellIndex N)
    (ε : CornerIndex q) (k : Fin q) :
    ((cellEndpointNode idx ε k : ℕ) : ℤ) =
      etaInt ((idx k : ℤ) + 1) ((cornerToNode N ε k : ℕ) : ℤ) := by
  simp only [cellEndpointNode_apply, cornerToNode_apply]
  cases ε k
  · simp [Fin.val_castSucc]
  · simp [etaInt_natCast_of_one_lt _ (hN k)]

end GridAPI

end RectangularGrid

/-! ### 3. Subintervals $I_{k, i_k}$, subcells, and contractive subinterval homeomorphisms -/

section SubintervalsAndSubcells

/-- The $i$-th closed subinterval $I_{k, i} = [x_{k, i}, x_{k, i+1}] \subseteq I$ along coordinate
$k$. -/
def subInterval {q : ℕ} {N : Fin q → ℕ} (xNode : ∀ k, Fin (N k + 1) → unitInterval)
    (k : Fin q) (i : Fin (N k)) : Set unitInterval :=
  Set.Icc (xNode k i.castSucc) (xNode k i.succ)

/-- The rectangular closed subcell $\prod_{k=1}^q I_{k, \mathrm{idx}_k} \subseteq I^q$. -/
def subCell {q : ℕ} {N : Fin q → ℕ} (xNode : ∀ k, Fin (N k + 1) → unitInterval)
    (idx : CellIndex N) : Set (UnitCube q) :=
  {x | ∀ k, x k ∈ subInterval xNode k (idx k)}

section SubcellTopology

variable {q : ℕ} {N : Fin q → ℕ} {xNode : ∀ k, Fin (N k + 1) → unitInterval}

/-- Definitional unfolding of `subInterval`. -/
lemma subInterval_def (xNode : ∀ k, Fin (N k + 1) → unitInterval) (k : Fin q) (i : Fin (N k)) :
    subInterval xNode k i = Set.Icc (xNode k i.castSucc) (xNode k i.succ) := by rfl

/-- Membership characterization for `subInterval`. -/
@[simp, grind =]
lemma mem_subInterval_iff {k : Fin q} {i : Fin (N k)} {t : unitInterval} :
    t ∈ subInterval xNode k i ↔ xNode k i.castSucc ≤ t ∧ t ≤ xNode k i.succ := by rfl

/-- Real-valued membership characterization for `subInterval`. -/
lemma mem_subInterval_iff_coe {k : Fin q} {i : Fin (N k)} {t : unitInterval} :
    t ∈ subInterval xNode k i ↔
      (xNode k i.castSucc : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) ≤ (xNode k i.succ : ℝ) := by rfl

/-- Definitional unfolding of `subCell`. -/
lemma subCell_def (xNode : ∀ k, Fin (N k + 1) → unitInterval) (idx : CellIndex N) :
    subCell xNode idx = {x | ∀ k, x k ∈ subInterval xNode k (idx k)} := by rfl

/-- Membership characterization for `subCell`. -/
@[simp, grind =]
lemma mem_subCell_iff {idx : CellIndex N} {x : UnitCube q} :
    x ∈ subCell xNode idx ↔ ∀ k, x k ∈ subInterval xNode k (idx k) := by rfl

/-- Every coordinate subinterval `subInterval xNode k i` is closed in `unitInterval`. -/
theorem isClosed_subInterval (xNode : ∀ k, Fin (N k + 1) → unitInterval)
    (k : Fin q) (i : Fin (N k)) : IsClosed (subInterval xNode k i) := by
  rw [subInterval_def]; exact isClosed_Icc

/-- Every rectangular subcell `subCell xNode idx` is closed in `UnitCube q`. -/
theorem isClosed_subCell (xNode : ∀ k, Fin (N k + 1) → unitInterval) (idx : CellIndex N) :
    IsClosed (subCell xNode idx) := by
  have h_eq : subCell xNode idx =
      ⋂ k : Fin q, (fun x : UnitCube q ↦ x k) ⁻¹' subInterval xNode k (idx k) := by
    ext x; simp only [mem_subCell_iff, mem_iInter, mem_preimage]
  rw [h_eq]
  exact isClosed_iInter fun k ↦ (isClosed_subInterval xNode k (idx k)).preimage (continuous_apply k)

/-- Every rectangular subcell `subCell xNode idx` is compact. -/
theorem isCompact_subCell (xNode : ∀ k, Fin (N k + 1) → unitInterval) (idx : CellIndex N) :
    IsCompact (subCell xNode idx) := (isClosed_subCell xNode idx).isCompact

/-- Under `IsGridPartition`, the coordinate subintervals cover `unitInterval`. -/
theorem IsGridPartition.iUnion_subInterval_eq_univ (hG : IsGridPartition N xNode) (k : Fin q) :
    (⋃ i : Fin (N k), subInterval xNode k i) = Set.univ := by
  classical
  ext t; simp only [mem_iUnion, mem_univ, iff_true]
  have hpos : 0 < N k := hG.pos k
  have hex : ∃ m : ℕ, ∃ hm : m < N k, t ≤ xNode k (Fin.succ ⟨m, hm⟩) := by
    refine ⟨N k - 1, Nat.sub_lt hpos Nat.one_pos, ?_⟩
    have hlast : (Fin.succ ⟨N k - 1, Nat.sub_lt hpos Nat.one_pos⟩ : Fin (N k + 1)) =
        Fin.last (N k) := by ext; simp only [Fin.val_succ, Fin.val_last]; omega
    rw [hlast, hG.node_last k]; exact t.2.2
  let m₀ := Nat.find hex
  obtain ⟨hm₀, hle_succ⟩ := Nat.find_spec hex
  refine ⟨⟨m₀, hm₀⟩, mem_subInterval_iff.mpr ⟨?_, hle_succ⟩⟩
  rcases Nat.eq_zero_or_pos m₀ with h0 | hm_pos
  · have hcast : (Fin.castSucc ⟨m₀, hm₀⟩ : Fin (N k + 1)) = 0 := by ext; simp [h0]
    rw [hcast, hG.node_zero k]; exact t.2.1
  · have hlt : m₀ - 1 < m₀ := Nat.sub_lt hm_pos Nat.one_pos
    have hmin := Nat.find_min hex hlt; push Not at hmin
    have hm_sub : m₀ - 1 < N k := lt_trans hlt hm₀
    have hcast : (Fin.castSucc ⟨m₀, hm₀⟩ : Fin (N k + 1)) = Fin.succ ⟨m₀ - 1, hm_sub⟩ := by
      ext; simp only [Fin.val_castSucc, Fin.val_succ]; omega
    rw [hcast]; exact (hmin hm_sub).le

/-- Under `IsGridPartition`, every point of `UnitCube q` belongs to at least one `subCell`. -/
lemma IsGridPartition.exists_mem_subCell (hG : IsGridPartition N xNode) (x : UnitCube q) :
    ∃ idx : CellIndex N, x ∈ subCell xNode idx := by
  have hcov : ∀ k : Fin q, ∃ i : Fin (N k), x k ∈ subInterval xNode k i := fun k ↦
    mem_iUnion.mp (hG.iUnion_subInterval_eq_univ k ▸ mem_univ (x k))
  choose idx hidx using hcov; exact ⟨idx, hidx⟩

/-- Under `IsGridPartition`, the rectangular subcells cover `UnitCube q`. -/
theorem IsGridPartition.iUnion_subCell_eq_univ (hG : IsGridPartition N xNode) :
    (⋃ idx : CellIndex N, subCell xNode idx) = Set.univ := by
  ext x; simp only [mem_iUnion, mem_univ, iff_true]; exact hG.exists_mem_subCell x

/-- Under `IsGridPartition`, a coordinate node `xNode k j` lies in `subInterval xNode k i` if and
only if `j` is one of the two endpoints `i.castSucc` or `i.succ`. -/
lemma IsGridPartition.node_mem_subInterval_iff (hG : IsGridPartition N xNode)
    (k : Fin q) (i : Fin (N k)) (j : Fin (N k + 1)) :
    xNode k j ∈ subInterval xNode k i ↔ j = i.castSucc ∨ j = i.succ := by
  rw [mem_subInterval_iff, (hG.strictMono k).le_iff_le, (hG.strictMono k).le_iff_le]
  simp only [Fin.le_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]; omega

/-- Grid-vertex-in-subcell characterization: under `IsGridPartition`, a grid vertex
`gridPoint xNode m` belongs to `subCell xNode idx` if and only if `m = cellEndpointNode idx ε` for
some corner `ε : CornerIndex q`. -/
theorem IsGridPartition.gridPoint_mem_subCell_iff (hG : IsGridPartition N xNode)
    (m : NodeIndex N) (idx : CellIndex N) :
    gridPoint xNode m ∈ subCell xNode idx ↔ ∃ ε : CornerIndex q, m = cellEndpointNode idx ε := by
  constructor
  · intro hm
    refine ⟨fun k ↦ decide (m k = (idx k).succ), funext fun k ↦ ?_⟩
    simp only [cellEndpointNode_apply]
    rcases (hG.node_mem_subInterval_iff k (idx k) (m k)).mp (hm k) with hcast | hsucc
    · rw [hcast]
      have hne : (idx k).castSucc ≠ (idx k).succ := by
        intro h_eq; have hv := congrArg Fin.val h_eq
        simp only [Fin.val_castSucc, Fin.val_succ] at hv; omega
      simp [hne]
    · simp [hsucc]
  · rintro ⟨ε, rfl⟩ k
    rw [gridPoint_apply, hG.node_mem_subInterval_iff, cellEndpointNode_apply]
    cases ε k <;> simp

/-- Subcell-overlap lemma: under `IsGridPartition`, if `x` lies in both `subCell xNode idx₁` and
`subCell xNode idx₂` and `idx₁ k ≠ idx₂ k`, then `x k` coincides with the shared boundary node
between `idx₁ k` and `idx₂ k`. -/
theorem IsGridPartition.subCell_overlap_coord (hG : IsGridPartition N xNode)
    {idx₁ idx₂ : CellIndex N} {x : UnitCube q}
    (hx₁ : x ∈ subCell xNode idx₁) (hx₂ : x ∈ subCell xNode idx₂)
    {k : Fin q} (hne : idx₁ k ≠ idx₂ k) :
    (x k = xNode k (idx₁ k).succ ∧ x k = xNode k (idx₂ k).castSucc) ∨
    (x k = xNode k (idx₁ k).castSucc ∧ x k = xNode k (idx₂ k).succ) := by
  have h1 := mem_subInterval_iff.mp (hx₁ k)
  have h2 := mem_subInterval_iff.mp (hx₂ k)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle_node : xNode k (idx₁ k).succ ≤ xNode k (idx₂ k).castSucc :=
      (hG.strictMono k).monotone (Fin.le_def.mpr (Nat.succ_le_of_lt hlt))
    exact Or.inl ⟨le_antisymm h1.2 (hle_node.trans h2.1),
      le_antisymm (h1.2.trans hle_node) h2.1⟩
  · have hle_node : xNode k (idx₂ k).succ ≤ xNode k (idx₁ k).castSucc :=
      (hG.strictMono k).monotone (Fin.le_def.mpr (Nat.succ_le_of_lt hgt))
    exact Or.inr ⟨le_antisymm (h2.2.trans hle_node) h1.1,
      le_antisymm h2.2 (hle_node.trans h1.1)⟩

end SubcellTopology

/-- System of contractive subinterval homeomorphisms $u_{k, i} : I \to I_{k, i}$ with contraction
factors $0 < \mu_{k, i} < 1$ and continuous inverses $u_{k, i}^{-1}$ on $I_{k, i}$. -/
def IsSubintervalSystem {q : ℕ} {N : Fin q → ℕ}
    (xNode : ∀ k, Fin (N k + 1) → unitInterval)
    (u uInv : ∀ k, Fin (N k) → unitInterval → unitInterval)
    (μ : ∀ k, Fin (N k) → ℝ) : Prop :=
  (∀ k i, u k i 0 = xNode k i.castSucc) ∧
  (∀ k i, u k i 1 = xNode k i.succ) ∧
  (∀ k i, 0 < μ k i ∧ μ k i < 1) ∧
  (∀ k i (x y : unitInterval),
    |(u k i x : ℝ) - (u k i y : ℝ)| ≤ μ k i * |(x : ℝ) - (y : ℝ)|) ∧
  (∀ k i, Set.MapsTo (u k i) Set.univ (subInterval xNode k i)) ∧
  (∀ k i, ContinuousOn (uInv k i) (subInterval xNode k i)) ∧
  (∀ k i (t : unitInterval), uInv k i (u k i t) = t) ∧
  (∀ k i {s : unitInterval}, s ∈ subInterval xNode k i → u k i (uInv k i s) = s)

/-- Coordinatewise subcell contraction $u_{\mathrm{idx}}(x) = (u_{1, \mathrm{idx}_1}(x_1), \dots,
u_{q, \mathrm{idx}_q}(x_q))$ on `UnitCube q`. -/
def cellMap {q : ℕ} {N : Fin q → ℕ}
    (u : ∀ k, Fin (N k) → unitInterval → unitInterval)
    (idx : CellIndex N) (x : UnitCube q) : UnitCube q := fun k ↦ u k (idx k) (x k)

/-- Coordinatewise local inverse $u_{\mathrm{idx}}^{-1}(x) = (u_{1, \mathrm{idx}_1}^{-1}(x_1),
\dots, u_{q, \mathrm{idx}_q}^{-1}(x_q))$ on `UnitCube q`. -/
def cellInvMap {q : ℕ} {N : Fin q → ℕ}
    (uInv : ∀ k, Fin (N k) → unitInterval → unitInterval)
    (idx : CellIndex N) (x : UnitCube q) : UnitCube q := fun k ↦ uInv k (idx k) (x k)

section SubintervalSystemAPI

variable {q : ℕ} {N : Fin q → ℕ} {xNode : ∀ k, Fin (N k + 1) → unitInterval}
  {u uInv : ∀ k, Fin (N k) → unitInterval → unitInterval} {μ : ∀ k, Fin (N k) → ℝ}

/-- Definitional unfolding of `IsSubintervalSystem`. -/
lemma isSubintervalSystem_def (xNode : ∀ k, Fin (N k + 1) → unitInterval)
    (u uInv : ∀ k, Fin (N k) → unitInterval → unitInterval) (μ : ∀ k, Fin (N k) → ℝ) :
    IsSubintervalSystem xNode u uInv μ =
      ((∀ k i, u k i 0 = xNode k i.castSucc) ∧ (∀ k i, u k i 1 = xNode k i.succ) ∧
       (∀ k i, 0 < μ k i ∧ μ k i < 1) ∧
       (∀ k i (x y : unitInterval),
         |(u k i x : ℝ) - (u k i y : ℝ)| ≤ μ k i * |(x : ℝ) - (y : ℝ)|) ∧
       (∀ k i, Set.MapsTo (u k i) Set.univ (subInterval xNode k i)) ∧
       (∀ k i, ContinuousOn (uInv k i) (subInterval xNode k i)) ∧
       (∀ k i (t : unitInterval), uInv k i (u k i t) = t) ∧
       (∀ k i {s : unitInterval}, s ∈ subInterval xNode k i → u k i (uInv k i s) = s)) := by rfl

/-- Simp characterization of `IsSubintervalSystem`. -/
@[grind =]
lemma isSubintervalSystem_iff :
    IsSubintervalSystem xNode u uInv μ ↔
      (∀ k i, u k i 0 = xNode k i.castSucc) ∧ (∀ k i, u k i 1 = xNode k i.succ) ∧
      (∀ k i, 0 < μ k i ∧ μ k i < 1) ∧
      (∀ k i (x y : unitInterval),
        |(u k i x : ℝ) - (u k i y : ℝ)| ≤ μ k i * |(x : ℝ) - (y : ℝ)|) ∧
      (∀ k i, Set.MapsTo (u k i) Set.univ (subInterval xNode k i)) ∧
      (∀ k i, ContinuousOn (uInv k i) (subInterval xNode k i)) ∧
      (∀ k i (t : unitInterval), uInv k i (u k i t) = t) ∧
      (∀ k i {s : unitInterval}, s ∈ subInterval xNode k i → u k i (uInv k i s) = s) := by rfl

/-- Left-endpoint value $u_{k, i}(0) = x_{k, i}$. -/
lemma IsSubintervalSystem.map_zero (hS : IsSubintervalSystem xNode u uInv μ)
    (k : Fin q) (i : Fin (N k)) : u k i 0 = xNode k i.castSucc := by exact hS.1 k i

/-- Right-endpoint value $u_{k, i}(1) = x_{k, i+1}$. -/
lemma IsSubintervalSystem.map_one (hS : IsSubintervalSystem xNode u uInv μ)
    (k : Fin q) (i : Fin (N k)) : u k i 1 = xNode k i.succ := by exact hS.2.1 k i

/-- Strict positivity $0 < \mu_{k, i}$ of each subinterval contraction factor. -/
lemma IsSubintervalSystem.mu_pos (hS : IsSubintervalSystem xNode u uInv μ)
    (k : Fin q) (i : Fin (N k)) : 0 < μ k i := by exact (hS.2.2.1 k i).1

/-- Sub-unit bound $\mu_{k, i} < 1$ of each subinterval contraction factor. -/
lemma IsSubintervalSystem.mu_lt_one (hS : IsSubintervalSystem xNode u uInv μ)
    (k : Fin q) (i : Fin (N k)) : μ k i < 1 := by exact (hS.2.2.1 k i).2

/-- Lipschitz contraction inequality $|u_{k, i}(x) - u_{k, i}(y)| \le \mu_{k, i} |x - y|$. -/
lemma IsSubintervalSystem.abs_sub_le (hS : IsSubintervalSystem xNode u uInv μ)
    (k : Fin q) (i : Fin (N k)) (x y : unitInterval) :
    |(u k i x : ℝ) - (u k i y : ℝ)| ≤ μ k i * |(x : ℝ) - (y : ℝ)| := by exact hS.2.2.2.1 k i x y

/-- Every branch $u_{k, i}$ maps `unitInterval` into `subInterval xNode k i`. -/
lemma IsSubintervalSystem.mapsTo_u (hS : IsSubintervalSystem xNode u uInv μ)
    (k : Fin q) (i : Fin (N k)) : Set.MapsTo (u k i) Set.univ (subInterval xNode k i) := by
  exact hS.2.2.2.2.1 k i

/-- Pointwise membership $u_{k, i}(t) \in I_{k, i}$. -/
lemma IsSubintervalSystem.u_mem_subInterval (hS : IsSubintervalSystem xNode u uInv μ)
    (k : Fin q) (i : Fin (N k)) (t : unitInterval) : u k i t ∈ subInterval xNode k i :=
  hS.mapsTo_u k i (mem_univ t)

/-- Continuity of the local inverse $u_{k, i}^{-1}$ on `subInterval xNode k i`. -/
lemma IsSubintervalSystem.continuousOn_uInv (hS : IsSubintervalSystem xNode u uInv μ)
    (k : Fin q) (i : Fin (N k)) : ContinuousOn (uInv k i) (subInterval xNode k i) := by
  exact hS.2.2.2.2.2.1 k i

/-- Left-inverse identity $u_{k, i}^{-1}(u_{k, i}(t)) = t$ on `unitInterval`. -/
lemma IsSubintervalSystem.uInv_u (hS : IsSubintervalSystem xNode u uInv μ)
    (k : Fin q) (i : Fin (N k)) (t : unitInterval) : uInv k i (u k i t) = t := by
  exact hS.2.2.2.2.2.2.1 k i t

/-- Right-inverse identity $u_{k, i}(u_{k, i}^{-1}(s)) = s$ for $s \in I_{k, i}$. -/
lemma IsSubintervalSystem.u_uInv (hS : IsSubintervalSystem xNode u uInv μ)
    (k : Fin q) (i : Fin (N k)) {s : unitInterval} (hs : s ∈ subInterval xNode k i) :
    u k i (uInv k i s) = s := by exact hS.2.2.2.2.2.2.2 k i hs

/-- Each subinterval map $u_{k, i}$ is Lipschitz with constant $\max(\mu_{k, i}, 0)$. -/
lemma IsSubintervalSystem.lipschitzWith_u (hS : IsSubintervalSystem xNode u uInv μ)
    (k : Fin q) (i : Fin (N k)) : LipschitzWith (Real.toNNReal (μ k i)) (u k i) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.coe_toNNReal _ (hS.mu_pos k i).le]; exact hS.abs_sub_le k i x y

/-- Every subinterval contraction $u_{k, i}$ is continuous. -/
theorem IsSubintervalSystem.continuous_u (hS : IsSubintervalSystem xNode u uInv μ)
    (k : Fin q) (i : Fin (N k)) : Continuous (u k i) := (hS.lipschitzWith_u k i).continuous

/-- Left-endpoint inverse evaluation $u_{k, i}^{-1}(x_{k, i}) = 0$. -/
theorem IsSubintervalSystem.uInv_left_endpoint (hS : IsSubintervalSystem xNode u uInv μ)
    (k : Fin q) (i : Fin (N k)) : uInv k i (xNode k i.castSucc) = 0 := by
  rw [← hS.map_zero k i, hS.uInv_u k i 0]

/-- Right-endpoint inverse evaluation $u_{k, i}^{-1}(x_{k, i+1}) = 1$. -/
theorem IsSubintervalSystem.uInv_right_endpoint (hS : IsSubintervalSystem xNode u uInv μ)
    (k : Fin q) (i : Fin (N k)) : uInv k i (xNode k i.succ) = 1 := by
  rw [← hS.map_one k i, hS.uInv_u k i 1]

/-- Bundled homeomorphism `unitInterval ≃ₜ subInterval xNode k i` induced by an
`IsSubintervalSystem`. -/
def IsSubintervalSystem.homeomorph (hS : IsSubintervalSystem xNode u uInv μ)
    (k : Fin q) (i : Fin (N k)) : unitInterval ≃ₜ subInterval xNode k i where
  toFun t := ⟨u k i t, hS.u_mem_subInterval k i t⟩
  invFun s := uInv k i s.1
  left_inv t := hS.uInv_u k i t
  right_inv s := Subtype.ext (hS.u_uInv k i s.2)
  continuous_toFun := (hS.continuous_u k i).subtype_mk _
  continuous_invFun := (hS.continuousOn_uInv k i).comp_continuous continuous_subtype_val fun s ↦ s.2

/-- Definitional unfolding of `cellMap`. -/
lemma cellMap_def (u : ∀ k, Fin (N k) → unitInterval → unitInterval)
    (idx : CellIndex N) (x : UnitCube q) : cellMap u idx x = fun k ↦ u k (idx k) (x k) := by rfl

/-- Coordinatewise evaluation of `cellMap`. -/
@[simp, grind =]
lemma cellMap_apply (u : ∀ k, Fin (N k) → unitInterval → unitInterval)
    (idx : CellIndex N) (x : UnitCube q) (k : Fin q) :
    cellMap u idx x k = u k (idx k) (x k) := by rfl

/-- Definitional unfolding of `cellInvMap`. -/
lemma cellInvMap_def (uInv : ∀ k, Fin (N k) → unitInterval → unitInterval)
    (idx : CellIndex N) (x : UnitCube q) :
    cellInvMap uInv idx x = fun k ↦ uInv k (idx k) (x k) := by rfl

/-- Coordinatewise evaluation of `cellInvMap`. -/
@[simp, grind =]
lemma cellInvMap_apply (uInv : ∀ k, Fin (N k) → unitInterval → unitInterval)
    (idx : CellIndex N) (x : UnitCube q) (k : Fin q) :
    cellInvMap uInv idx x k = uInv k (idx k) (x k) := by rfl

/-- Under `IsSubintervalSystem`, `cellMap u idx` maps corner `cornerPoint ε` to the subcell corner
`gridPoint xNode (cellEndpointNode idx ε)`. -/
theorem IsSubintervalSystem.cellMap_cornerPoint (hS : IsSubintervalSystem xNode u uInv μ)
    (idx : CellIndex N) (ε : CornerIndex q) :
    cellMap u idx (cornerPoint ε) = gridPoint xNode (cellEndpointNode idx ε) := by
  ext k; simp only [cellMap_apply, cornerPoint_apply, gridPoint_apply, cellEndpointNode_apply]
  cases ε k <;> simp [hS.map_zero k (idx k), hS.map_one k (idx k)]

/-- Under `IsSubintervalSystem`, `cellInvMap uInv idx` maps the subcell corner
`gridPoint xNode (cellEndpointNode idx ε)` back to `cornerPoint ε`. -/
theorem IsSubintervalSystem.cellInvMap_gridPoint_cellEndpointNode
    (hS : IsSubintervalSystem xNode u uInv μ) (idx : CellIndex N) (ε : CornerIndex q) :
    cellInvMap uInv idx (gridPoint xNode (cellEndpointNode idx ε)) = cornerPoint ε := by
  ext k; simp only [cellInvMap_apply, gridPoint_apply, cellEndpointNode_apply, cornerPoint_apply]
  cases ε k <;> simp [hS.uInv_left_endpoint k (idx k), hS.uInv_right_endpoint k (idx k)]

/-- Continuity of `cellMap u idx` on `UnitCube q`. -/
theorem IsSubintervalSystem.continuous_cellMap (hS : IsSubintervalSystem xNode u uInv μ)
    (idx : CellIndex N) : Continuous (cellMap u idx) :=
  continuous_pi fun k ↦ (hS.continuous_u k (idx k)).comp (continuous_apply k)

/-- Continuity of `cellInvMap uInv idx` on `subCell xNode idx`. -/
theorem IsSubintervalSystem.continuousOn_cellInvMap (hS : IsSubintervalSystem xNode u uInv μ)
    (idx : CellIndex N) : ContinuousOn (cellInvMap uInv idx) (subCell xNode idx) :=
  continuousOn_pi.mpr fun k ↦
    (hS.continuousOn_uInv k (idx k)).comp (continuous_apply k).continuousOn fun _ hx ↦ hx k

/-- Left-inverse identity `cellInvMap uInv idx (cellMap u idx x) = x`. -/
theorem IsSubintervalSystem.cellInvMap_cellMap (hS : IsSubintervalSystem xNode u uInv μ)
    (idx : CellIndex N) (x : UnitCube q) : cellInvMap uInv idx (cellMap u idx x) = x :=
  funext fun k ↦ hS.uInv_u k (idx k) (x k)

/-- Right-inverse identity `cellMap u idx (cellInvMap uInv idx x) = x` on `subCell xNode idx`. -/
theorem IsSubintervalSystem.cellMap_cellInvMap_of_mem (hS : IsSubintervalSystem xNode u uInv μ)
    {idx : CellIndex N} {x : UnitCube q} (hx : x ∈ subCell xNode idx) :
    cellMap u idx (cellInvMap uInv idx x) = x :=
  funext fun k ↦ hS.u_uInv k (idx k) (hx k)

/-- Pointwise membership `cellMap u idx x ∈ subCell xNode idx`. -/
lemma IsSubintervalSystem.cellMap_mem_subCell (hS : IsSubintervalSystem xNode u uInv μ)
    (idx : CellIndex N) (x : UnitCube q) : cellMap u idx x ∈ subCell xNode idx :=
  fun k ↦ hS.u_mem_subInterval k (idx k) (x k)

/-- The range of `cellMap u idx` equals `subCell xNode idx`. -/
theorem IsSubintervalSystem.range_cellMap_eq_subCell (hS : IsSubintervalSystem xNode u uInv μ)
    (idx : CellIndex N) : Set.range (cellMap u idx) = subCell xNode idx := by
  ext y
  exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ hS.cellMap_mem_subCell idx x,
    fun hy ↦ ⟨cellInvMap uInv idx y, hS.cellMap_cellInvMap_of_mem hy⟩⟩

/-- If `x` lies in the overlap of two distinct subcells `subCell xNode idx₁` and
`subCell xNode idx₂`, then both `cellInvMap uInv idx₁ x` and `cellInvMap uInv idx₂ x` lie in
`cubeBoundary q`. -/
theorem IsSubintervalSystem.cellInvMap_mem_cubeBoundary_of_overlap
    (hG : IsGridPartition N xNode) (hS : IsSubintervalSystem xNode u uInv μ)
    {idx₁ idx₂ : CellIndex N} {x : UnitCube q}
    (hx₁ : x ∈ subCell xNode idx₁) (hx₂ : x ∈ subCell xNode idx₂) (hne : idx₁ ≠ idx₂) :
    cellInvMap uInv idx₁ x ∈ cubeBoundary q ∧ cellInvMap uInv idx₂ x ∈ cubeBoundary q := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
  rcases hG.subCell_overlap_coord hx₁ hx₂ hk with ⟨heq₁, heq₂⟩ | ⟨heq₁, heq₂⟩
  · exact ⟨⟨k, Or.inr (by simp [cellInvMap_apply, heq₁, hS.uInv_right_endpoint k (idx₁ k)])⟩,
      ⟨k, Or.inl (by simp [cellInvMap_apply, heq₂, hS.uInv_left_endpoint k (idx₂ k)])⟩⟩
  · exact ⟨⟨k, Or.inl (by simp [cellInvMap_apply, heq₁, hS.uInv_left_endpoint k (idx₁ k)])⟩,
      ⟨k, Or.inr (by simp [cellInvMap_apply, heq₂, hS.uInv_right_endpoint k (idx₂ k)])⟩⟩

/-- Under `IsGridPartition` and `IsSubintervalSystem`, if `x ∈ cubeBoundary q` and
`x ∈ subCell xNode idx`, then `cellInvMap uInv idx x ∈ cubeBoundary q`. -/
theorem IsSubintervalSystem.cellInvMap_mem_cubeBoundary_of_mem_cubeBoundary
    (hG : IsGridPartition N xNode) (hS : IsSubintervalSystem xNode u uInv μ)
    {idx : CellIndex N} {x : UnitCube q}
    (hbd : x ∈ cubeBoundary q) (hx : x ∈ subCell xNode idx) :
    cellInvMap uInv idx x ∈ cubeBoundary q := by
  obtain ⟨k, hk0 | hk1⟩ := mem_cubeBoundary_iff_eq_zero_or_one.mp hbd
  · have hcast_eq : x k = xNode k (idx k).castSucc := by
      have hx0 : x k = xNode k 0 := hk0.trans (hG.node_zero k).symm
      exact le_antisymm (hx0 ▸ (hG.strictMono k).monotone (Fin.zero_le _)) (hx k).1
    exact mem_cubeBoundary_iff_eq_zero_or_one.mpr
      ⟨k, Or.inl (by rw [cellInvMap_apply, hcast_eq, hS.uInv_left_endpoint k (idx k)])⟩
  · have hsucc_eq : x k = xNode k (idx k).succ := by
      have hx1 : x k = xNode k (Fin.last (N k)) := hk1.trans (hG.node_last k).symm
      exact le_antisymm (hx k).2 (hx1.symm ▸ (hG.strictMono k).monotone (Fin.le_last _))
    exact mem_cubeBoundary_iff_eq_zero_or_one.mpr
      ⟨k, Or.inr (by rw [cellInvMap_apply, hsucc_eq, hS.uInv_right_endpoint k (idx k)])⟩

end SubintervalSystemAPI

/-- Subinterval length $\mu_{k, i}^{\mathrm{aff}} = x_{k, i+1} - x_{k, i}$ of the canonical
affine subinterval contraction. -/
def affineSubScale {q : ℕ} {N : Fin q → ℕ}
    (xNode : ∀ k, Fin (N k + 1) → unitInterval) (k : Fin q) (i : Fin (N k)) : ℝ :=
  (xNode k i.succ : ℝ) - (xNode k i.castSucc : ℝ)

/-- Canonical affine subinterval contraction $u_{k, i}(t) = x_{k, i} + (x_{k, i+1} - x_{k, i}) t$,
clamped to `[0, 1]` via `Set.projIcc`. -/
noncomputable def affineSubMap {q : ℕ} {N : Fin q → ℕ}
    (xNode : ∀ k, Fin (N k + 1) → unitInterval) (k : Fin q) (i : Fin (N k))
    (t : unitInterval) : unitInterval :=
  Set.projIcc 0 1 zero_le_one ((xNode k i.castSucc : ℝ) + affineSubScale xNode k i * (t : ℝ))

/-- Canonical local inverse $u_{k, i}^{-1}(s) = (s - x_{k, i}) / (x_{k, i+1} - x_{k, i})$,
clamped to `unitInterval` outside `subInterval xNode k i` via `Set.projIcc`. -/
noncomputable def affineSubInvMap {q : ℕ} {N : Fin q → ℕ}
    (xNode : ∀ k, Fin (N k + 1) → unitInterval) (k : Fin q) (i : Fin (N k))
    (s : unitInterval) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (((s : ℝ) - (xNode k i.castSucc : ℝ)) / affineSubScale xNode k i)

section AffineSubintervalAPI

variable {q : ℕ} {N : Fin q → ℕ} {xNode : ∀ k, Fin (N k + 1) → unitInterval}

/-- Definitional unfolding of `affineSubScale`. -/
lemma affineSubScale_def (xNode : ∀ k, Fin (N k + 1) → unitInterval)
    (k : Fin q) (i : Fin (N k)) :
    affineSubScale xNode k i = (xNode k i.succ : ℝ) - (xNode k i.castSucc : ℝ) := by rfl

/-- Evaluation of `affineSubScale`. -/
@[simp, grind =]
lemma affineSubScale_apply (xNode : ∀ k, Fin (N k + 1) → unitInterval)
    (k : Fin q) (i : Fin (N k)) :
    affineSubScale xNode k i = (xNode k i.succ : ℝ) - (xNode k i.castSucc : ℝ) := by rfl

/-- Definitional unfolding of `affineSubMap`. -/
lemma affineSubMap_def (xNode : ∀ k, Fin (N k + 1) → unitInterval)
    (k : Fin q) (i : Fin (N k)) (t : unitInterval) :
    affineSubMap xNode k i t =
      Set.projIcc 0 1 zero_le_one
        ((xNode k i.castSucc : ℝ) + affineSubScale xNode k i * (t : ℝ)) := by rfl

/-- Definitional unfolding of `affineSubInvMap`. -/
lemma affineSubInvMap_def (xNode : ∀ k, Fin (N k + 1) → unitInterval)
    (k : Fin q) (i : Fin (N k)) (s : unitInterval) :
    affineSubInvMap xNode k i s =
      Set.projIcc 0 1 zero_le_one
        (((s : ℝ) - (xNode k i.castSucc : ℝ)) / affineSubScale xNode k i) := by rfl

/-- Under `IsGridPartition`, the real value of `affineSubMap xNode k i t` is
$x_{k, i} + (x_{k, i+1} - x_{k, i}) t$. -/
@[simp]
lemma IsGridPartition.coe_affineSubMap (hG : IsGridPartition N xNode)
    (k : Fin q) (i : Fin (N k)) (t : unitInterval) :
    (affineSubMap xNode k i t : ℝ) =
      (xNode k i.castSucc : ℝ) + affineSubScale xNode k i * (t : ℝ) := by
  rw [affineSubMap_def, Set.coe_projIcc, affineSubScale_apply]
  have hle : (xNode k i.castSucc : ℝ) ≤ (xNode k i.succ : ℝ) :=
    (hG.strictMono_coe k (Fin.castSucc_lt_succ (i := i))).le
  have ha0 := (xNode k i.castSucc).2.1; have hb1 := (xNode k i.succ).2.2
  have ht0 := t.2.1; have ht1 := t.2.2
  rw [min_eq_right (by nlinarith), max_eq_right (by nlinarith)]

/-- Under `IsGridPartition`, every `affineSubScale xNode k i` lies strictly in $(0, 1)$. -/
lemma IsGridPartition.affineSubScale_bounds (hG : IsGridPartition N xNode)
    (k : Fin q) (i : Fin (N k)) :
    0 < affineSubScale xNode k i ∧ affineSubScale xNode k i < 1 := by
  rw [affineSubScale_apply]
  refine ⟨sub_pos.mpr (hG.strictMono_coe k (Fin.castSucc_lt_succ (i := i))), ?_⟩
  rcases eq_or_lt_of_le (Fin.zero_le i.castSucc) with h0 | hpos
  · have hi0 : (i : ℕ) = 0 := by simpa [Fin.val_castSucc] using congrArg Fin.val h0.symm
    have hsucc_lt : i.succ < Fin.last (N k) := by
      simp only [Fin.lt_def, Fin.val_succ, Fin.val_last, hi0]; exact hG.one_lt k
    have hlt1 : (xNode k i.succ : ℝ) < 1 := hG.node_last_coe k ▸ hG.strictMono_coe k hsucc_lt
    have heq0 : (xNode k i.castSucc : ℝ) = 0 := h0 ▸ hG.node_zero_coe k
    linarith
  · have hgt0 : 0 < (xNode k i.castSucc : ℝ) := hG.node_zero_coe k ▸ hG.strictMono_coe k hpos
    linarith [(xNode k i.succ).2.2]

/-- For every `IsGridPartition N xNode`, the canonical affine maps `affineSubMap`,
`affineSubInvMap`, and `affineSubScale` form a valid `IsSubintervalSystem`. -/
theorem isSubintervalSystem_affine (hG : IsGridPartition N xNode) :
    IsSubintervalSystem xNode (affineSubMap xNode) (affineSubInvMap xNode)
      (affineSubScale xNode) := by
  refine ⟨fun k i ↦ Subtype.ext (by simp [hG.coe_affineSubMap k i 0]),
    fun k i ↦ Subtype.ext (by simp [hG.coe_affineSubMap k i 1, affineSubScale_apply]),
    hG.affineSubScale_bounds, ?_, ?_, ?_, ?_, ?_⟩
  · intro k i x y
    have hpos := (hG.affineSubScale_bounds k i).1
    rw [hG.coe_affineSubMap k i x, hG.coe_affineSubMap k i y]
    have hsub : (xNode k i.castSucc : ℝ) + affineSubScale xNode k i * (x : ℝ) -
        ((xNode k i.castSucc : ℝ) + affineSubScale xNode k i * (y : ℝ)) =
        affineSubScale xNode k i * ((x : ℝ) - (y : ℝ)) := by ring
    rw [hsub, abs_mul, abs_of_pos hpos]
  · intro k i t _
    rw [mem_subInterval_iff_coe, hG.coe_affineSubMap k i t, affineSubScale_apply]
    have hle : (xNode k i.castSucc : ℝ) ≤ (xNode k i.succ : ℝ) :=
      (hG.strictMono_coe k (Fin.castSucc_lt_succ (i := i))).le
    have ht0 := t.2.1; have ht1 := t.2.2
    constructor <;> nlinarith
  · intro k i
    have hcont : Continuous (affineSubInvMap xNode k i) := by
      unfold affineSubInvMap
      exact continuous_projIcc.comp ((continuous_subtype_val.sub continuous_const).div_const _)
    exact hcont.continuousOn
  · intro k i t
    have hpos := (hG.affineSubScale_bounds k i).1
    ext; rw [affineSubInvMap_def, Set.coe_projIcc, hG.coe_affineSubMap k i t]
    have hdiv : ((xNode k i.castSucc : ℝ) + affineSubScale xNode k i * (t : ℝ) -
        (xNode k i.castSucc : ℝ)) / affineSubScale xNode k i = (t : ℝ) := by
      field_simp [hpos.ne']; ring
    rw [hdiv, min_eq_right t.2.2, max_eq_right t.2.1]
  · intro k i s hs
    have hpos := (hG.affineSubScale_bounds k i).1
    obtain ⟨hs1, hs2⟩ := mem_subInterval_iff_coe.mp hs
    have h0 : 0 ≤ ((s : ℝ) - (xNode k i.castSucc : ℝ)) / affineSubScale xNode k i :=
      div_nonneg (sub_nonneg.mpr hs1) hpos.le
    have h1 : ((s : ℝ) - (xNode k i.castSucc : ℝ)) / affineSubScale xNode k i ≤ 1 := by
      rw [affineSubScale_apply]; exact (div_le_one hpos).mpr (sub_le_sub_right hs2 _)
    ext; rw [hG.coe_affineSubMap k i _, affineSubInvMap_def, Set.coe_projIcc,
      min_eq_right h1, max_eq_right h0, mul_div_cancel₀ _ hpos.ne', add_sub_cancel]

end AffineSubintervalAPI

end SubintervalsAndSubcells

/-! ### 4. Euclidean and weighted graph spaces $(X, \mathcal{D}_0)$, $(X, \mathcal{D}_\theta)$ -/

section GraphMetricSpaces

/-- The graph ambient space $X = I^q \times \mathbb{R}$ endowed with the Euclidean metric
$\mathcal{D}_0$. -/
@[ext]
structure EuclidGraphSpace (q : ℕ) where
  /-- Construct a point of `EuclidGraphSpace q` from a pair in `UnitCube q × ℝ`. -/
  ofProd ::
  /-- Underlying pair in `UnitCube q × ℝ`. -/
  toProd : UnitCube q × ℝ

/-- Underlying pair of `EuclidGraphSpace.ofProd p`. -/
@[simp]
lemma EuclidGraphSpace.toProd_ofProd {q : ℕ} (p : UnitCube q × ℝ) :
    (EuclidGraphSpace.ofProd p).toProd = p := by rfl

/-- Eta rule for `EuclidGraphSpace`. -/
@[simp, grind =]
lemma EuclidGraphSpace.ofProd_toProd {q : ℕ} (p : EuclidGraphSpace q) :
    EuclidGraphSpace.ofProd p.toProd = p := by rfl

/-- Injectivity of `EuclidGraphSpace.toProd`. -/
lemma EuclidGraphSpace.toProd_injective (q : ℕ) :
    Function.Injective (EuclidGraphSpace.toProd (q := q)) := fun _ _ ↦ EuclidGraphSpace.ext

/-- Injectivity of `EuclidGraphSpace.ofProd`. -/
lemma EuclidGraphSpace.ofProd_injective (q : ℕ) :
    Function.Injective (EuclidGraphSpace.ofProd (q := q)) :=
  fun _ _ h ↦ congrArg EuclidGraphSpace.toProd h

/-- Nonemptiness of `EuclidGraphSpace q`. -/
instance instNonemptyEuclidGraphSpace (q : ℕ) : Nonempty (EuclidGraphSpace q) :=
  ⟨EuclidGraphSpace.ofProd (0, 0)⟩

/-- Default element of `EuclidGraphSpace q`. -/
instance instInhabitedEuclidGraphSpace (q : ℕ) : Inhabited (EuclidGraphSpace q) :=
  ⟨EuclidGraphSpace.ofProd (0, 0)⟩

/-- Canonical bijection from `EuclidGraphSpace q` to
`WithLp 2 (PiLp 2 (fun _ : Fin q ↦ unitInterval) × ℝ)` inducing the Euclidean metric. -/
def EuclidGraphSpace.toLpModel (q : ℕ) (p : EuclidGraphSpace q) :
    WithLp 2 (PiLp 2 (fun _ : Fin q ↦ unitInterval) × ℝ) :=
  WithLp.toLp 2 (WithLp.toLp 2 p.toProd.1, p.toProd.2)

private lemma toLpModel_injective (q : ℕ) :
    Function.Injective (EuclidGraphSpace.toLpModel q) := by
  intro p₁ p₂ h
  obtain ⟨h1, h2⟩ := Prod.mk.inj (WithLp.toLp_injective 2 h)
  exact EuclidGraphSpace.ext (Prod.ext (WithLp.toLp_injective 2 h1) h2)

/-- Euclidean metric space $\mathcal{D}_0$ on `EuclidGraphSpace q`, induced via the bijection to
`WithLp 2 (PiLp 2 (fun _ : Fin q ↦ unitInterval) × ℝ)`. -/
noncomputable instance instMetricSpaceEuclidGraphSpace (q : ℕ) :
    MetricSpace (EuclidGraphSpace q) :=
  MetricSpace.induced (EuclidGraphSpace.toLpModel q) (by exact toLpModel_injective q) inferInstance

private noncomputable def euclidModelIso (q : ℕ) :
    EuclidGraphSpace q ≃ᵢ WithLp 2 (PiLp 2 (fun _ : Fin q ↦ unitInterval) × ℝ) where
  toFun := EuclidGraphSpace.toLpModel q
  invFun u := EuclidGraphSpace.ofProd (WithLp.ofLp (WithLp.ofLp u).1, (WithLp.ofLp u).2)
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun _ _ := rfl

/-- Completeness of `EuclidGraphSpace q` under the Euclidean metric $\mathcal{D}_0$. -/
instance instCompleteSpaceEuclidGraphSpace (q : ℕ) : CompleteSpace (EuclidGraphSpace q) := by
  exact (euclidModelIso q).completeSpace_iff.mpr inferInstance

/-- Explicit Euclidean distance formula on `EuclidGraphSpace q`:
$\mathcal{D}_0(p_1, p_2) = \sqrt{\sum_{k=1}^q |x_k - y_k|^2 + |z_1 - z_2|^2}$. -/
theorem dist_euclidGraphSpace_eq {q : ℕ} (p₁ p₂ : EuclidGraphSpace q) :
    dist p₁ p₂ = Real.sqrt
      ((∑ k : Fin q, |(p₁.toProd.1 k : ℝ) - (p₂.toProd.1 k : ℝ)| ^ 2) +
        |p₁.toProd.2 - p₂.toProd.2| ^ 2) := by
  change dist (EuclidGraphSpace.toLpModel q p₁) (EuclidGraphSpace.toLpModel q p₂) = _
  have hp2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have htoReal : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [WithLp.prod_dist_eq_add hp2, PiLp.dist_eq_sum hp2, htoReal]
  simp only [EuclidGraphSpace.toLpModel, WithLp.toLp_fst, WithLp.toLp_snd]
  have hsum_eq : ∑ k : Fin q, dist (p₁.toProd.1 k) (p₂.toProd.1 k) ^ (2 : ℝ) =
      ∑ k : Fin q, |(p₁.toProd.1 k : ℝ) - (p₂.toProd.1 k : ℝ)| ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ Real.rpow_two _
  have hsum_nn : 0 ≤ ∑ k : Fin q, |(p₁.toProd.1 k : ℝ) - (p₂.toProd.1 k : ℝ)| ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [hsum_eq, ← Real.rpow_mul hsum_nn]
  norm_num [Real.dist_eq, Real.sqrt_eq_rpow]

/-- Homeomorphism between `EuclidGraphSpace q` and the underlying product `UnitCube q × ℝ`. -/
noncomputable def euclidGraphHomeomorphProd (q : ℕ) :
    EuclidGraphSpace q ≃ₜ UnitCube q × ℝ where
  toFun := EuclidGraphSpace.toProd
  invFun := EuclidGraphSpace.ofProd
  left_inv _ := by rfl
  right_inv _ := by rfl
  continuous_toFun := by
    let e := (euclidModelIso q).toHomeomorph.trans
      ((WithLp.homeomorphProd 2 (PiLp 2 (fun _ : Fin q ↦ unitInterval)) ℝ).trans
        ((PiLp.homeomorph 2 (fun _ : Fin q ↦ unitInterval)).prodCongr (Homeomorph.refl ℝ)))
    exact e.continuous
  continuous_invFun := by
    let e := (euclidModelIso q).toHomeomorph.trans
      ((WithLp.homeomorphProd 2 (PiLp 2 (fun _ : Fin q ↦ unitInterval)) ℝ).trans
        ((PiLp.homeomorph 2 (fun _ : Fin q ↦ unitInterval)).prodCongr (Homeomorph.refl ℝ)))
    exact e.symm.continuous

/-- Evaluation of `euclidGraphHomeomorphProd q`. -/
@[simp, grind =]
lemma euclidGraphHomeomorphProd_apply {q : ℕ} (p : EuclidGraphSpace q) :
    euclidGraphHomeomorphProd q p = p.toProd := by rfl

/-- Evaluation of `(euclidGraphHomeomorphProd q).symm`. -/
@[simp, grind =]
lemma euclidGraphHomeomorphProd_symm_apply {q : ℕ} (x : UnitCube q × ℝ) :
    (euclidGraphHomeomorphProd q).symm x = EuclidGraphSpace.ofProd x := by rfl

/-- The graph ambient space $X = I^q \times \mathbb{R}$ endowed with the $\theta$-weighted $\ell^1$
metric $\mathcal{D}_\theta((x, z_1), (y, z_2)) = \sum_{k=1}^q |x_k - y_k| + \theta |z_1 - z_2|$. -/
@[ext]
structure WeightedGraphSpace (q : ℕ) (θ : ℝ) where
  /-- Construct a point of `WeightedGraphSpace q θ` from a pair in `UnitCube q × ℝ`. -/
  ofProd ::
  /-- Underlying pair in `UnitCube q × ℝ`. -/
  toProd : UnitCube q × ℝ

/-- Underlying pair of `WeightedGraphSpace.ofProd p`. -/
@[simp]
lemma WeightedGraphSpace.toProd_ofProd {q : ℕ} {θ : ℝ} (p : UnitCube q × ℝ) :
    (WeightedGraphSpace.ofProd p : WeightedGraphSpace q θ).toProd = p := by rfl

/-- Eta rule for `WeightedGraphSpace`. -/
@[simp, grind =]
lemma WeightedGraphSpace.ofProd_toProd {q : ℕ} {θ : ℝ} (p : WeightedGraphSpace q θ) :
    WeightedGraphSpace.ofProd p.toProd = p := by rfl

/-- Injectivity of `WeightedGraphSpace.toProd`. -/
lemma WeightedGraphSpace.toProd_injective (q : ℕ) (θ : ℝ) :
    Function.Injective (WeightedGraphSpace.toProd (q := q) (θ := θ)) :=
  fun _ _ ↦ WeightedGraphSpace.ext

/-- Injectivity of `WeightedGraphSpace.ofProd`. -/
lemma WeightedGraphSpace.ofProd_injective (q : ℕ) (θ : ℝ) :
    Function.Injective (WeightedGraphSpace.ofProd (q := q) (θ := θ)) :=
  fun _ _ h ↦ congrArg WeightedGraphSpace.toProd h

/-- Nonemptiness of `WeightedGraphSpace q θ`. -/
instance instNonemptyWeightedGraphSpace (q : ℕ) (θ : ℝ) : Nonempty (WeightedGraphSpace q θ) :=
  ⟨WeightedGraphSpace.ofProd (0, 0)⟩

/-- Default element of `WeightedGraphSpace q θ`. -/
instance instInhabitedWeightedGraphSpace (q : ℕ) (θ : ℝ) : Inhabited (WeightedGraphSpace q θ) :=
  ⟨WeightedGraphSpace.ofProd (0, 0)⟩

/-- Canonical bijection from `WeightedGraphSpace q θ` to
`Dynamics.WeightedSkewProd (PiLp 1 (fun _ : Fin q ↦ unitInterval)) ℝ θ`. -/
def WeightedGraphSpace.toSkewModel (q : ℕ) (θ : ℝ) (p : WeightedGraphSpace q θ) :
    Dynamics.WeightedSkewProd (PiLp 1 (fun _ : Fin q ↦ unitInterval)) ℝ θ :=
  Dynamics.WeightedSkewProd.ofProd (WithLp.toLp 1 p.toProd.1, p.toProd.2)

private lemma toSkewModel_injective (q : ℕ) (θ : ℝ) :
    Function.Injective (WeightedGraphSpace.toSkewModel q θ) := by
  intro p₁ p₂ h
  obtain ⟨h1, h2⟩ := Prod.mk.inj (Dynamics.WeightedSkewProd.ofProd_injective h)
  exact WeightedGraphSpace.ext (Prod.ext (WithLp.toLp_injective 1 h1) h2)

/-- Weighted $\ell^1$ metric space $\mathcal{D}_\theta$ on `WeightedGraphSpace q θ` for `0 < θ`,
induced via `Dynamics.WeightedSkewProd (PiLp 1 (fun _ : Fin q ↦ unitInterval)) ℝ θ`. -/
noncomputable instance instMetricSpaceWeightedGraphSpace (q : ℕ) (θ : ℝ) [Fact (0 < θ)] :
    MetricSpace (WeightedGraphSpace q θ) :=
  MetricSpace.induced (WeightedGraphSpace.toSkewModel q θ)
    (by exact toSkewModel_injective q θ) inferInstance

private noncomputable def weightedModelIso (q : ℕ) (θ : ℝ) [Fact (0 < θ)] :
    WeightedGraphSpace q θ ≃ᵢ
      Dynamics.WeightedSkewProd (PiLp 1 (fun _ : Fin q ↦ unitInterval)) ℝ θ where
  toFun := WeightedGraphSpace.toSkewModel q θ
  invFun u := WeightedGraphSpace.ofProd (WithLp.ofLp u.toProd.1, u.toProd.2)
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun _ _ := rfl

/-- Completeness of `WeightedGraphSpace q θ` under $\mathcal{D}_\theta$ when `0 < θ`. -/
instance instCompleteSpaceWeightedGraphSpace (q : ℕ) (θ : ℝ) [Fact (0 < θ)] :
    CompleteSpace (WeightedGraphSpace q θ) := by
  exact (weightedModelIso q θ).completeSpace_iff.mpr inferInstance

/-- Explicit weighted $\ell^1$ distance formula on `WeightedGraphSpace q θ`:
$\mathcal{D}_\theta(p_1, p_2) = \sum_{k=1}^q |x_k - y_k| + \theta |z_1 - z_2|$. -/
theorem dist_weightedGraphSpace_eq {q : ℕ} {θ : ℝ} [Fact (0 < θ)]
    (p₁ p₂ : WeightedGraphSpace q θ) :
    dist p₁ p₂ =
      (∑ k : Fin q, |(p₁.toProd.1 k : ℝ) - (p₂.toProd.1 k : ℝ)|) +
        θ * |p₁.toProd.2 - p₂.toProd.2| := by
  change dist (WeightedGraphSpace.toSkewModel q θ p₁) (WeightedGraphSpace.toSkewModel q θ p₂) = _
  have hp1 : 0 < (1 : ℝ≥0∞).toReal := by norm_num
  rw [WeightedGraphSpace.toSkewModel, WeightedGraphSpace.toSkewModel,
    Dynamics.WeightedSkewProd.dist_ofProd, Dynamics.weightedSkewDist_apply, PiLp.dist_eq_sum hp1]
  norm_num [Real.dist_eq]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- Homeomorphism between `WeightedGraphSpace q θ` and the underlying product `UnitCube q × ℝ`. -/
noncomputable def weightedGraphHomeomorphProd (q : ℕ) (θ : ℝ) [Fact (0 < θ)] :
    WeightedGraphSpace q θ ≃ₜ UnitCube q × ℝ where
  toFun := WeightedGraphSpace.toProd
  invFun := WeightedGraphSpace.ofProd
  left_inv _ := by rfl
  right_inv _ := by rfl
  continuous_toFun := by
    let e := (weightedModelIso q θ).toHomeomorph.trans
      ((Dynamics.WeightedSkewProd.homeomorphProd
          (PiLp 1 (fun _ : Fin q ↦ unitInterval)) ℝ θ).trans
        ((PiLp.homeomorph 1 (fun _ : Fin q ↦ unitInterval)).prodCongr (Homeomorph.refl ℝ)))
    exact e.continuous
  continuous_invFun := by
    let e := (weightedModelIso q θ).toHomeomorph.trans
      ((Dynamics.WeightedSkewProd.homeomorphProd
          (PiLp 1 (fun _ : Fin q ↦ unitInterval)) ℝ θ).trans
        ((PiLp.homeomorph 1 (fun _ : Fin q ↦ unitInterval)).prodCongr (Homeomorph.refl ℝ)))
    exact e.symm.continuous

/-- Evaluation of `weightedGraphHomeomorphProd q θ`. -/
@[simp, grind =]
lemma weightedGraphHomeomorphProd_apply {q : ℕ} {θ : ℝ} [Fact (0 < θ)]
    (p : WeightedGraphSpace q θ) : weightedGraphHomeomorphProd q θ p = p.toProd := by rfl

/-- Evaluation of `(weightedGraphHomeomorphProd q θ).symm`. -/
@[simp, grind =]
lemma weightedGraphHomeomorphProd_symm_apply {q : ℕ} {θ : ℝ} [Fact (0 < θ)]
    (x : UnitCube q × ℝ) :
    (weightedGraphHomeomorphProd q θ).symm x = WeightedGraphSpace.ofProd x := by rfl

/-- Second-countable topology on `WeightedGraphSpace q θ` for `0 < θ`. -/
instance instSecondCountableWeightedGraphSpace (q : ℕ) (θ : ℝ) [Fact (0 < θ)] :
    SecondCountableTopology (WeightedGraphSpace q θ) :=
  (weightedGraphHomeomorphProd q θ).secondCountableTopology

/-- Polish space structure on `WeightedGraphSpace q θ` for `0 < θ`. -/
instance instPolishSpaceWeightedGraphSpace (q : ℕ) (θ : ℝ) [Fact (0 < θ)] :
    PolishSpace (WeightedGraphSpace q θ) :=
  (weightedGraphHomeomorphProd q θ).isClosedEmbedding.polishSpace

/-- Borel measurable space on `WeightedGraphSpace q θ` for `0 < θ`. -/
noncomputable instance instMeasurableSpaceWeightedGraphSpace (q : ℕ) (θ : ℝ) [Fact (0 < θ)] :
    MeasurableSpace (WeightedGraphSpace q θ) :=
  borel (WeightedGraphSpace q θ)

/-- `WeightedGraphSpace q θ` carries the Borel $\sigma$-algebra of its metric topology. -/
instance instBorelSpaceWeightedGraphSpace (q : ℕ) (θ : ℝ) [Fact (0 < θ)] :
    BorelSpace (WeightedGraphSpace q θ) := ⟨by rfl⟩

/-- Pointwise comparison
$\mathcal{D}_0(p_1, p_2) \le \max(1, \theta^{-1}) \mathcal{D}_\theta(p_1, p_2)$
from the weighted $\ell^1$ metric to the Euclidean metric. -/
theorem dist_euclid_le_mul_dist_weighted {q : ℕ} {θ : ℝ} [Fact (0 < θ)]
    (p₁ p₂ : WeightedGraphSpace q θ) :
    dist (EuclidGraphSpace.ofProd p₁.toProd) (EuclidGraphSpace.ofProd p₂.toProd) ≤
      max 1 θ⁻¹ * dist p₁ p₂ := by
  have hθ : 0 < θ := Fact.out
  let a : Fin q → ℝ := fun k ↦ |(p₁.toProd.1 k : ℝ) - (p₂.toProd.1 k : ℝ)|
  let dz : ℝ := |p₁.toProd.2 - p₂.toProd.2|
  have ha_nn : ∀ k, 0 ≤ a k := fun _ ↦ abs_nonneg _
  have hS1_nn : 0 ≤ ∑ k, a k := Finset.sum_nonneg fun k _ ↦ ha_nn k
  have hdz_nn : 0 ≤ dz := abs_nonneg _
  have hsum_sq : ∑ k, a k ^ 2 ≤ (∑ k, a k) ^ 2 := by
    rw [sq]
    calc ∑ k, a k ^ 2 = ∑ k, a k * a k := Finset.sum_congr rfl fun _ _ ↦ sq _
      _ ≤ ∑ k, a k * (∑ j, a j) := Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun j _ ↦ ha_nn j) (Finset.mem_univ k)) (ha_nn k)
      _ = (∑ k, a k) * (∑ j, a j) := (Finset.sum_mul _ _ _).symm
  have hsqrt_le : Real.sqrt ((∑ k, a k ^ 2) + dz ^ 2) ≤ (∑ k, a k) + dz :=
    Real.sqrt_le_iff.mpr ⟨add_nonneg hS1_nn hdz_nn, by nlinarith⟩
  have hterm1 : ∑ k, a k ≤ max 1 θ⁻¹ * ∑ k, a k := by
    have hm1 : 1 ≤ max 1 θ⁻¹ := le_max_left _ _; nlinarith
  have hterm2 : dz ≤ max 1 θ⁻¹ * (θ * dz) :=
    calc dz = θ⁻¹ * (θ * dz) := (inv_mul_cancel_left₀ hθ.ne' dz).symm
      _ ≤ max 1 θ⁻¹ * (θ * dz) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hθ.le hdz_nn)
  rw [dist_euclidGraphSpace_eq, dist_weightedGraphSpace_eq]
  exact hsqrt_le.trans (by change (∑ k, a k) + dz ≤ max 1 θ⁻¹ * ((∑ k, a k) + θ * dz); linarith)

/-- Pointwise comparison $\mathcal{D}_\theta(p_1, p_2) \le (q + \theta) \mathcal{D}_0(p_1, p_2)$
from the Euclidean metric to the weighted $\ell^1$ metric. -/
theorem dist_weighted_le_mul_dist_euclid {q : ℕ} {θ : ℝ} [Fact (0 < θ)]
    (p₁ p₂ : EuclidGraphSpace q) :
    dist (WeightedGraphSpace.ofProd p₁.toProd : WeightedGraphSpace q θ)
      (WeightedGraphSpace.ofProd p₂.toProd) ≤ ((q : ℝ) + θ) * dist p₁ p₂ := by
  have hθ : 0 < θ := Fact.out
  let a : Fin q → ℝ := fun k ↦ |(p₁.toProd.1 k : ℝ) - (p₂.toProd.1 k : ℝ)|
  let dz : ℝ := |p₁.toProd.2 - p₂.toProd.2|
  let D : ℝ := Real.sqrt ((∑ k, a k ^ 2) + dz ^ 2)
  have hak_le : ∀ k : Fin q, a k ≤ D := fun k ↦ by
    have hnn : 0 ≤ a k := abs_nonneg _
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt (by
      have h1 := Finset.single_le_sum (fun j _ ↦ sq_nonneg (a j)) (Finset.mem_univ k)
      linarith [sq_nonneg dz])
  have hS1_le : ∑ k, a k ≤ (q : ℝ) * D := by
    calc ∑ k : Fin q, a k ≤ ∑ _ : Fin q, D := Finset.sum_le_sum fun k _ ↦ hak_le k
      _ = (q : ℝ) * D := by simp
  have hdz_le : dz ≤ D := by
    have hnn : 0 ≤ dz := abs_nonneg _
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt
      (by linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg (a j)])
  rw [dist_weightedGraphSpace_eq, dist_euclidGraphSpace_eq]
  change (∑ k, a k) + θ * dz ≤ ((q : ℝ) + θ) * D
  nlinarith

/-- The identity map on pairs from `WeightedGraphSpace q θ` to `EuclidGraphSpace q` is Lipschitz
with constant `max 1 θ⁻¹`. -/
theorem lipschitzWith_weightedToEuclid (q : ℕ) (θ : ℝ) [Fact (0 < θ)] :
    LipschitzWith ⟨max 1 θ⁻¹, le_trans zero_le_one (le_max_left _ _)⟩
      (fun p : WeightedGraphSpace q θ ↦ EuclidGraphSpace.ofProd p.toProd) :=
  LipschitzWith.of_dist_le_mul dist_euclid_le_mul_dist_weighted

/-- The identity map on pairs from `EuclidGraphSpace q` to `WeightedGraphSpace q θ` is Lipschitz
with constant `q + θ`. -/
theorem lipschitzWith_euclidToWeighted (q : ℕ) (θ : ℝ) [Fact (0 < θ)] :
    LipschitzWith ⟨(q : ℝ) + θ, (add_pos_of_nonneg_of_pos (Nat.cast_nonneg q) Fact.out).le⟩
      (fun p : EuclidGraphSpace q ↦
        (WeightedGraphSpace.ofProd p.toProd : WeightedGraphSpace q θ)) :=
  LipschitzWith.of_dist_le_mul dist_weighted_le_mul_dist_euclid

/-- Bi-Lipschitz homeomorphism between `WeightedGraphSpace q θ` and `EuclidGraphSpace q` when
`0 < θ`. -/
noncomputable def weightedEuclidHomeomorph (q : ℕ) (θ : ℝ) [Fact (0 < θ)] :
    WeightedGraphSpace q θ ≃ₜ EuclidGraphSpace q where
  toFun p := EuclidGraphSpace.ofProd p.toProd
  invFun p := WeightedGraphSpace.ofProd p.toProd
  left_inv _ := by rfl
  right_inv _ := by rfl
  continuous_toFun := (lipschitzWith_weightedToEuclid q θ).continuous
  continuous_invFun := (lipschitzWith_euclidToWeighted q θ).continuous

/-- Evaluation of `weightedEuclidHomeomorph q θ`. -/
@[simp, grind =]
lemma weightedEuclidHomeomorph_apply {q : ℕ} {θ : ℝ} [Fact (0 < θ)]
    (p : WeightedGraphSpace q θ) :
    weightedEuclidHomeomorph q θ p = EuclidGraphSpace.ofProd p.toProd := by rfl

/-- Evaluation of `(weightedEuclidHomeomorph q θ).symm`. -/
@[simp, grind =]
lemma weightedEuclidHomeomorph_symm_apply {q : ℕ} {θ : ℝ} [Fact (0 < θ)]
    (p : EuclidGraphSpace q) :
    (weightedEuclidHomeomorph q θ).symm p = WeightedGraphSpace.ofProd p.toProd := by rfl

/-- `weightedEuclidHomeomorph q θ` is Lipschitz with constant `max 1 θ⁻¹`. -/
theorem lipschitzWith_weightedEuclidHomeomorph (q : ℕ) (θ : ℝ) [Fact (0 < θ)] :
    LipschitzWith ⟨max 1 θ⁻¹, le_trans zero_le_one (le_max_left _ _)⟩
      (weightedEuclidHomeomorph q θ) :=
  lipschitzWith_weightedToEuclid q θ

/-- `(weightedEuclidHomeomorph q θ).symm` is Lipschitz with constant `q + θ`. -/
theorem lipschitzWith_weightedEuclidHomeomorph_symm (q : ℕ) (θ : ℝ) [Fact (0 < θ)] :
    LipschitzWith ⟨(q : ℝ) + θ, (add_pos_of_nonneg_of_pos (Nat.cast_nonneg q) Fact.out).le⟩
      (weightedEuclidHomeomorph q θ).symm :=
  lipschitzWith_euclidToWeighted q θ

/-- Bi-Lipschitz Hausdorff hyperspace homeomorphism between
`NonemptyCompacts (WeightedGraphSpace q θ)` and `NonemptyCompacts (EuclidGraphSpace q)`,
transferring Hausdorff convergence in $\mathcal{H}_{\mathcal{D}_\theta}$ directly to
$\mathcal{H}_{\mathcal{D}_0}$. -/
noncomputable def weightedEuclidCompactsHomeomorph (q : ℕ) (θ : ℝ) [Fact (0 < θ)] :
    NonemptyCompacts (WeightedGraphSpace q θ) ≃ₜ NonemptyCompacts (EuclidGraphSpace q) where
  toFun K := K.map (weightedEuclidHomeomorph q θ) (weightedEuclidHomeomorph q θ).continuous
  invFun K :=
    K.map (weightedEuclidHomeomorph q θ).symm (weightedEuclidHomeomorph q θ).symm.continuous
  left_inv K := by ext p; simp
  right_inv K := by ext p; simp
  continuous_toFun :=
    (NonemptyCompacts.lipschitzWith_map (lipschitzWith_weightedEuclidHomeomorph q θ)).continuous
  continuous_invFun :=
    (NonemptyCompacts.lipschitzWith_map
      (lipschitzWith_weightedEuclidHomeomorph_symm q θ)).continuous

/-- Underlying set of `weightedEuclidCompactsHomeomorph q θ K`. -/
@[simp, grind =]
lemma coe_weightedEuclidCompactsHomeomorph {q : ℕ} {θ : ℝ} [Fact (0 < θ)]
    (K : NonemptyCompacts (WeightedGraphSpace q θ)) :
    (weightedEuclidCompactsHomeomorph q θ K : Set (EuclidGraphSpace q)) =
      weightedEuclidHomeomorph q θ '' (K : Set (WeightedGraphSpace q θ)) := by rfl

/-- Underlying set of `(weightedEuclidCompactsHomeomorph q θ).symm K`. -/
@[simp, grind =]
lemma coe_weightedEuclidCompactsHomeomorph_symm {q : ℕ} {θ : ℝ} [Fact (0 < θ)]
    (K : NonemptyCompacts (EuclidGraphSpace q)) :
    ((weightedEuclidCompactsHomeomorph q θ).symm K : Set (WeightedGraphSpace q θ)) =
      (weightedEuclidHomeomorph q θ).symm '' (K : Set (EuclidGraphSpace q)) := by rfl

end GraphMetricSpaces

/-! ### 5. Interpolation function spaces $\mathcal{C}^*(I^q)$ and $\mathcal{C}^{**}(I^q)$ -/

section InterpolationFunctionSpaces

/-- The corner-interpolating function space $\mathcal{C}^*(I^q) \subseteq \mathcal{C}(I^q)$,
consisting of continuous functions matching `zData` at all $2^q$ cube corners. -/
def cornerInterpSet {q : ℕ} {N : Fin q → ℕ} (zData : NodeIndex N → ℝ) :
    Set C(UnitCube q, ℝ) :=
  {f | ∀ ε : CornerIndex q, f (cornerPoint ε) = zData (cornerToNode N ε)}

/-- The full-grid-interpolating function space $\mathcal{C}^{**}(I^q) \subseteq \mathcal{C}(I^q)$,
consisting of continuous functions matching `zData` at every node of the rectangular net
$\Delta$. -/
def gridInterpSet {q : ℕ} {N : Fin q → ℕ}
    (xNode : ∀ k, Fin (N k + 1) → unitInterval) (zData : NodeIndex N → ℝ) :
    Set C(UnitCube q, ℝ) :=
  {f | ∀ m : NodeIndex N, f (gridPoint xNode m) = zData m}

/-- Definitional unfolding of `cornerInterpSet`. -/
lemma cornerInterpSet_def {q : ℕ} {N : Fin q → ℕ} (zData : NodeIndex N → ℝ) :
    cornerInterpSet zData =
      {f | ∀ ε : CornerIndex q, f (cornerPoint ε) = zData (cornerToNode N ε)} := by rfl

/-- Membership characterization for `cornerInterpSet`. -/
@[simp, grind =]
lemma mem_cornerInterpSet_iff {q : ℕ} {N : Fin q → ℕ} {zData : NodeIndex N → ℝ}
    {f : C(UnitCube q, ℝ)} :
    f ∈ cornerInterpSet zData ↔
      ∀ ε : CornerIndex q, f (cornerPoint ε) = zData (cornerToNode N ε) := by rfl

/-- Definitional unfolding of `gridInterpSet`. -/
lemma gridInterpSet_def {q : ℕ} {N : Fin q → ℕ}
    (xNode : ∀ k, Fin (N k + 1) → unitInterval) (zData : NodeIndex N → ℝ) :
    gridInterpSet xNode zData =
      {f | ∀ m : NodeIndex N, f (gridPoint xNode m) = zData m} := by rfl

/-- Membership characterization for `gridInterpSet`. -/
@[simp, grind =]
lemma mem_gridInterpSet_iff {q : ℕ} {N : Fin q → ℕ}
    {xNode : ∀ k, Fin (N k + 1) → unitInterval} {zData : NodeIndex N → ℝ}
    {f : C(UnitCube q, ℝ)} :
    f ∈ gridInterpSet xNode zData ↔ ∀ m : NodeIndex N, f (gridPoint xNode m) = zData m := by rfl

/-- Under `IsGridPartition`, every function interpolating the full grid $\Delta$ also interpolates
the hypercube corners ($\mathcal{C}^{**}(I^q) \subseteq \mathcal{C}^*(I^q)$). -/
theorem IsGridPartition.gridInterpSet_subset_cornerInterpSet {q : ℕ} {N : Fin q → ℕ}
    {xNode : ∀ k, Fin (N k + 1) → unitInterval} (hG : IsGridPartition N xNode)
    (zData : NodeIndex N → ℝ) :
    gridInterpSet xNode zData ⊆ cornerInterpSet zData :=
  fun _ hf ε ↦ hG.gridPoint_cornerToNode ε ▸ hf (cornerToNode N ε)

/-- `cornerInterpSet zData` is a closed subset of `C(UnitCube q, ℝ)`. -/
theorem isClosed_cornerInterpSet {q : ℕ} {N : Fin q → ℕ} (zData : NodeIndex N → ℝ) :
    IsClosed (cornerInterpSet zData) := by
  have h_eq : cornerInterpSet zData =
      ⋂ ε : CornerIndex q,
        {f : C(UnitCube q, ℝ) | f (cornerPoint ε) = zData (cornerToNode N ε)} := by
    ext f; simp only [mem_cornerInterpSet_iff, mem_iInter, mem_ofPred_eq]
  rw [h_eq]
  exact isClosed_iInter fun _ ↦ isClosed_eq (continuous_eval_const _) continuous_const

/-- `gridInterpSet xNode zData` is a closed subset of `C(UnitCube q, ℝ)`. -/
theorem isClosed_gridInterpSet {q : ℕ} {N : Fin q → ℕ}
    (xNode : ∀ k, Fin (N k + 1) → unitInterval) (zData : NodeIndex N → ℝ) :
    IsClosed (gridInterpSet xNode zData) := by
  have h_eq : gridInterpSet xNode zData =
      ⋂ m : NodeIndex N, {f : C(UnitCube q, ℝ) | f (gridPoint xNode m) = zData m} := by
    ext f; simp only [mem_gridInterpSet_iff, mem_iInter, mem_ofPred_eq]
  rw [h_eq]
  exact isClosed_iInter fun _ ↦ isClosed_eq (continuous_eval_const _) continuous_const

/-- Completeness of `cornerInterpSet zData` under the uniform metric $d_{\mathcal{C}}$. -/
instance instCompleteSpaceCornerInterpSet {q : ℕ} {N : Fin q → ℕ} (zData : NodeIndex N → ℝ) :
    CompleteSpace (cornerInterpSet zData) :=
  (isClosed_cornerInterpSet zData).completeSpace_coe

/-- Completeness of `gridInterpSet xNode zData` under the uniform metric $d_{\mathcal{C}}$. -/
instance instCompleteSpaceGridInterpSet {q : ℕ} {N : Fin q → ℕ}
    (xNode : ∀ k, Fin (N k + 1) → unitInterval) (zData : NodeIndex N → ℝ) :
    CompleteSpace (gridInterpSet xNode zData) :=
  (isClosed_gridInterpSet xNode zData).completeSpace_coe

/-- Explicit multilinear corner interpolant on `UnitCube q` matching `zData (cornerToNode N ε)` at
every corner `cornerPoint ε`. -/
def multilinearCornerInterp {q : ℕ} {N : Fin q → ℕ} (zData : NodeIndex N → ℝ) :
    C(UnitCube q, ℝ) where
  toFun x := ∑ ε : CornerIndex q, zData (cornerToNode N ε) *
    ∏ k : Fin q, if ε k then (x k : ℝ) else 1 - (x k : ℝ)
  continuous_toFun :=
    continuous_finsetSum _ fun ε _ ↦ continuous_const.mul <|
      continuous_finsetProd _ fun k _ ↦ by
        cases ε k
        · exact continuous_const.sub (continuous_subtype_val.comp (continuous_apply k))
        · exact continuous_subtype_val.comp (continuous_apply k)

/-- `multilinearCornerInterp zData` belongs to `cornerInterpSet zData`. -/
theorem multilinearCornerInterp_mem_cornerInterpSet {q : ℕ} {N : Fin q → ℕ}
    (zData : NodeIndex N → ℝ) :
    multilinearCornerInterp zData ∈ cornerInterpSet zData := by
  intro δ
  change (∑ ε : CornerIndex q, zData (cornerToNode N ε) *
    ∏ k : Fin q, if ε k then (cornerPoint δ k : ℝ) else 1 - (cornerPoint δ k : ℝ)) =
    zData (cornerToNode N δ)
  rw [Finset.sum_eq_single δ]
  · have hprod : (∏ k : Fin q,
        if δ k then (cornerPoint δ k : ℝ) else 1 - (cornerPoint δ k : ℝ)) = 1 :=
      Finset.prod_eq_one fun k _ ↦ by simp only [cornerPoint_apply]; cases δ k <;> norm_num
    rw [hprod, mul_one]
  · intro ε _ hne
    obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hne
    have hzero : (∏ k : Fin q,
        if ε k then (cornerPoint δ k : ℝ) else 1 - (cornerPoint δ k : ℝ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k₀) (by
        simp only [cornerPoint_apply]; cases h1 : ε k₀ <;> cases h2 : δ k₀ <;> simp_all)
    rw [hzero, mul_zero]
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ δ))

/-- The corner-interpolating function space `cornerInterpSet zData` is nonempty for all `zData`. -/
theorem nonempty_cornerInterpSet {q : ℕ} {N : Fin q → ℕ} (zData : NodeIndex N → ℝ) :
    (cornerInterpSet zData).Nonempty :=
  ⟨multilinearCornerInterp zData, multilinearCornerInterp_mem_cornerInterpSet zData⟩

private noncomputable def lagrangeBasis1D {q : ℕ} {N : Fin q → ℕ}
    (xNode : ∀ k, Fin (N k + 1) → unitInterval) (k : Fin q) (j : Fin (N k + 1))
    (t : unitInterval) : ℝ :=
  ∏ r ∈ Finset.univ.erase j,
    ((t : ℝ) - (xNode k r : ℝ)) / ((xNode k j : ℝ) - (xNode k r : ℝ))

private lemma continuous_lagrangeBasis1D {q : ℕ} {N : Fin q → ℕ}
    (xNode : ∀ k, Fin (N k + 1) → unitInterval) (k : Fin q) (j : Fin (N k + 1)) :
    Continuous (lagrangeBasis1D xNode k j) :=
  continuous_finsetProd _ fun _ _ ↦ (continuous_subtype_val.sub continuous_const).div_const _

private lemma lagrangeBasis1D_node {q : ℕ} {N : Fin q → ℕ}
    {xNode : ∀ k, Fin (N k + 1) → unitInterval} (hG : IsGridPartition N xNode)
    (k : Fin q) (j m : Fin (N k + 1)) :
    lagrangeBasis1D xNode k j (xNode k m) = if m = j then 1 else 0 := by
  unfold lagrangeBasis1D
  split_ifs with hmj
  · subst hmj
    refine Finset.prod_eq_one fun r hr ↦ div_self (sub_ne_zero.mpr fun heq ↦ ?_)
    exact (Finset.ne_of_mem_erase hr).symm (hG.injective k (Subtype.ext heq))
  · exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hmj, Finset.mem_univ m⟩) (by simp)

/-- Under `IsGridPartition`, the full-grid-interpolating function space
`gridInterpSet xNode zData` is nonempty for any prescribed data `zData`. -/
theorem IsGridPartition.nonempty_gridInterpSet {q : ℕ} {N : Fin q → ℕ}
    {xNode : ∀ k, Fin (N k + 1) → unitInterval} (hG : IsGridPartition N xNode)
    (zData : NodeIndex N → ℝ) :
    (gridInterpSet xNode zData).Nonempty := by
  let f : C(UnitCube q, ℝ) :=
    { toFun := fun x ↦ ∑ m : NodeIndex N, zData m * ∏ k : Fin q, lagrangeBasis1D xNode k (m k) (x k)
      continuous_toFun :=
        continuous_finsetSum _ fun m _ ↦ continuous_const.mul <|
          continuous_finsetProd _ fun k _ ↦
            (continuous_lagrangeBasis1D xNode k (m k)).comp (continuous_apply k) }
  refine ⟨f, fun m₀ ↦ ?_⟩
  change (∑ m : NodeIndex N,
    zData m * ∏ k : Fin q, lagrangeBasis1D xNode k (m k) (xNode k (m₀ k))) = zData m₀
  rw [Finset.sum_eq_single m₀]
  · have hprod : (∏ k : Fin q, lagrangeBasis1D xNode k (m₀ k) (xNode k (m₀ k))) = 1 :=
      Finset.prod_eq_one fun k _ ↦ by rw [lagrangeBasis1D_node hG k (m₀ k) (m₀ k), ite_eq_left rfl]
    rw [hprod, mul_one]
  · intro m _ hne
    obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hne
    have hzero : (∏ k : Fin q, lagrangeBasis1D xNode k (m k) (xNode k (m₀ k))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k₀)
        (by rw [lagrangeBasis1D_node hG k₀ (m k₀) (m₀ k₀), ite_eq_right hk₀.symm])
    rw [hzero, mul_zero]
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ m₀))

end InterpolationFunctionSpaces

end Papers.arxiv_2608_17991
