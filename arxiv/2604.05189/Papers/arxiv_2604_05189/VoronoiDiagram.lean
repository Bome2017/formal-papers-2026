module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bosco Nyandwi, Christian Hägg, Celestin
   Kurujyibwami, Leon Fidele Ruganzu Uwimbabazi, "Voronoi limit measures for iterates of
   constant-coefficient differential operators on rational functions with simple poles",
   arXiv:2604.05189v1, https://arxiv.org/abs/2604.05189. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticGeometry.VoronoiTessellation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Planar Voronoi Diagrams of Finite Pole Sets

For a finite set of distinct poles $S = \{z_1, \dots, z_b\} \subset \mathbb{C}$, this module
formalizes the minimum pole-distance function $\psi_S(z) = \min_{w \in S} |z - w|$, its cocompact
asymptotics as $|z| \to \infty$, its bridge to closed and open Voronoi cells, and the associated
Voronoi edges, Voronoi diagram $V_S$, and Voronoi vertices in the complex plane:

- **Minimum pole distance (`poleDist`)**: defined via `Metric.infDist z (S : Set ℂ)`, with its
  finite-minimum representation `Finset.inf'`, $1$-Lipschitz continuity, attainment of the minimum,
  vanishing characterization on $S$, and cocompact asymptotics $\psi_S(z) = |z| + O(1)$,
  $\psi_S(z) / |z| \to 1$, and $\log \psi_S(z) - \log |z| \to 0$ as $|z| \to \infty$.
- **Closed and open Voronoi cells**: characterization of `Metric.voronoiCell (S : Set ℂ) w` via
  `poleDist S z = ‖z - w‖`, covering of $\mathbb{C}$ by closed cells, openness and pairwise
  disjointness of `Metric.openVoronoiCell (S : Set ℂ) w`, separation from non-center poles, and the
  topological interior identity
  `interior (Metric.voronoiCell (S : Set ℂ) w) = Metric.openVoronoiCell (S : Set ℂ) w`.
- **Voronoi edges, skeleton, and vertices (`voronoiEdge`, `voronoiDiagram`, `voronoiVertices`)**:
  equidistant nearest-site edges $V_{ij} = V_i \cap V_j$, the Voronoi diagram $V_S$ as the locus of
  non-unique nearest poles and as the finite union of edges, unique-nearest-pole characterization of
  $V_S^c = \bigcup_{w \in S} V_w^\circ$, disjointness of $S$ and $V_S$, emptiness when $|S| \le 1$,
  nonemptiness when $|S| \ge 2$, and Voronoi vertices where at least three poles tie for minimum
  distance.
- **Planar Lebesgue nullity and smoothness**: zero planar Lebesgue measure of every Voronoi edge
  between distinct sites, of $V_S$, and of $V_S \cup S$, together with $C^\infty$ smoothness of
  $\psi_S$ on $(V_S \cup S)^c$.

## Main declarations

- `Papers.«arxiv-2604.05189».poleDist`: minimum distance $\psi_S(z)$ from $z \in \mathbb{C}$ to a
  finite pole set $S \subset \mathbb{C}$.
- `Papers.«arxiv-2604.05189».exists_norm_sub_poleDist_le`,
  `Papers.«arxiv-2604.05189».tendsto_poleDist_div_norm_cocompact`,
  `Papers.«arxiv-2604.05189».tendsto_log_poleDist_sub_log_norm_cocompact`: cocompact asymptotics of
  $\psi_S(z)$ as $|z| \to \infty$.
- `Papers.«arxiv-2604.05189».mem_voronoiCell_iff_poleDist_eq`,
  `Papers.«arxiv-2604.05189».biUnion_voronoiCell_eq_univ`,
  `Papers.«arxiv-2604.05189».isOpen_openVoronoiCell_finset`,
  `Papers.«arxiv-2604.05189».self_mem_openVoronoiCell_finset`,
  `Papers.«arxiv-2604.05189».pairwiseDisjoint_openVoronoiCell`,
  `Papers.«arxiv-2604.05189».interior_voronoiCell_eq_openVoronoiCell`: planar specialization and
  interior theorem for closed and open Voronoi cells.
- `Papers.«arxiv-2604.05189».voronoiEdge`, `Papers.«arxiv-2604.05189».voronoiDiagram`,
  `Papers.«arxiv-2604.05189».voronoiVertices`: Voronoi edges, Voronoi skeleton $V_S$, and Voronoi
  vertices of $S$.
- `Papers.«arxiv-2604.05189».compl_voronoiDiagram_eq_biUnion_openVoronoiCell`,
  `Papers.«arxiv-2604.05189».notMem_voronoiDiagram_iff_existsUnique`,
  `Papers.«arxiv-2604.05189».notMem_voronoiDiagram_iff_existsUnique_poleDist`,
  `Papers.«arxiv-2604.05189».voronoiDiagram_nonempty_of_two_le_card`: complement decomposition,
  unique-nearest-pole criteria, and nonemptiness for $|S| \ge 2$.
- `Papers.«arxiv-2604.05189».volume_voronoiEdge_eq_zero`,
  `Papers.«arxiv-2604.05189».volume_voronoiDiagram_eq_zero`,
  `Papers.«arxiv-2604.05189».volume_voronoiDiagram_union_poles_eq_zero`,
  `Papers.«arxiv-2604.05189».contDiffOn_poleDist_compl`: planar Lebesgue nullity of $V_S \cup S$
  and smoothness of $\psi_S$ off $V_S \cup S$.

## Source correspondence

- `\label{sub:sec2}` and `\eqref{psi_def}`: `poleDist`, `poleDist_eq_inf'`,
  `mem_voronoiCell_iff_poleDist_eq`, `biUnion_voronoiCell_eq_univ`,
  `isOpen_openVoronoiCell_finset`, `self_mem_openVoronoiCell_finset`,
  `pairwiseDisjoint_openVoronoiCell`, `mem_openVoronoiCell_imp_ne`,
  `poleDist_eq_of_mem_openVoronoiCell`, `interior_voronoiCell_eq_openVoronoiCell`, `voronoiEdge`,
  `voronoiEdge_eq_inter_voronoiCell`, `voronoiDiagram`, `voronoiDiagram_eq_biUnion_voronoiEdge`,
  `isClosed_voronoiDiagram`, `compl_voronoiDiagram_eq_biUnion_openVoronoiCell`,
  `notMem_voronoiDiagram_iff_existsUnique`, `notMem_voronoiDiagram_iff_existsUnique_poleDist`,
  `disjoint_poles_voronoiDiagram`, `voronoiDiagram_eq_empty_of_card_le_one`,
  `voronoiDiagram_nonempty_of_two_le_card`, `voronoiVertices`,
  `voronoiVertices_subset_voronoiDiagram`, `isClosed_voronoiVertices`, `contDiffOn_poleDist_compl`.
- `\label{sub:sec2_BH}` (cocompact growth $\psi_S(z) = |z| + O(1)$): `exists_norm_sub_poleDist_le`,
  `tendsto_poleDist_div_norm_cocompact`, `tendsto_log_poleDist_sub_log_norm_cocompact`.
- `\label{thr5:mainm}` (planar Lebesgue nullity of $V_S \cup S$): `volume_voronoiEdge_eq_zero`,
  `volume_voronoiDiagram_eq_zero`, `volume_voronoiDiagram_union_poles_eq_zero`.

-/

@[expose] public section

open Filter MeasureTheory Set
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2604_05189

/-! ### Minimum Pole Distance and Cocompact Asymptotics -/

/-- The minimum Euclidean distance $\psi_S(z) = \min_{w \in S} |z - w|$ from $z \in \mathbb{C}$ to
a finite set of poles $S \subset \mathbb{C}$ (defaulting to $0$ when $S = \emptyset$ via
`Metric.infDist`). -/
noncomputable def poleDist (S : Finset ℂ) (z : ℂ) : ℝ :=
  Metric.infDist z (S : Set ℂ)

/-- Definitional equality for `poleDist`. -/
lemma poleDist_def (S : Finset ℂ) (z : ℂ) :
    poleDist S z = Metric.infDist z (S : Set ℂ) :=
  rfl

@[simp, grind =]
lemma poleDist_empty (z : ℂ) : poleDist ∅ z = 0 := by
  simp [poleDist]

@[simp, grind =]
lemma poleDist_singleton (w z : ℂ) : poleDist {w} z = ‖z - w‖ := by
  simp [poleDist, dist_eq_norm]

/-- For a nonempty finite pole set $S$, `poleDist S z` coincides with the finite minimum
$\min_{w \in S} \lVert z - w \rVert$. -/
theorem poleDist_eq_inf' {S : Finset ℂ} (hS : S.Nonempty) (z : ℂ) :
    poleDist S z = S.inf' hS fun w ↦ ‖z - w‖ := by
  apply le_antisymm
  · rw [Finset.le_inf'_iff]
    intro w hw
    simpa only [poleDist, dist_eq_norm] using Metric.infDist_le_dist_of_mem (Finset.mem_coe.2 hw)
  · rw [poleDist, Metric.le_infDist (Finset.coe_nonempty.2 hS)]
    intro w hw
    simpa only [dist_eq_norm] using Finset.inf'_le (fun u ↦ ‖z - u‖) (Finset.mem_coe.1 hw)

/-- The minimum pole-distance function `poleDist S` is $1$-Lipschitz on $\mathbb{C}$. -/
theorem lipschitzWith_one_poleDist (S : Finset ℂ) : LipschitzWith 1 (poleDist S) :=
  Metric.lipschitz_infDist_pt (S : Set ℂ)

/-- The minimum pole-distance function `poleDist S` is continuous on $\mathbb{C}$. -/
@[fun_prop]
theorem continuous_poleDist (S : Finset ℂ) : Continuous (poleDist S) :=
  Metric.continuous_infDist_pt (S : Set ℂ)

/-- The minimum pole distance `poleDist S z` is always nonnegative. -/
theorem poleDist_nonneg (S : Finset ℂ) (z : ℂ) : 0 ≤ poleDist S z :=
  Metric.infDist_nonneg

/-- For every pole $w \in S$, `poleDist S z` is bounded above by $\lVert z - w \rVert$. -/
theorem poleDist_le_norm_sub {S : Finset ℂ} {z w : ℂ} (hw : w ∈ S) :
    poleDist S z ≤ ‖z - w‖ := by
  simpa only [poleDist, dist_eq_norm] using Metric.infDist_le_dist_of_mem (Finset.mem_coe.2 hw)

/-- For a nonempty pole set $S$, a real bound $r$ is at most `poleDist S z` if and only if
$r \le \lVert z - w \rVert$ for every $w \in S$. -/
theorem le_poleDist_iff {S : Finset ℂ} (hS : S.Nonempty) {r : ℝ} {z : ℂ} :
    r ≤ poleDist S z ↔ ∀ w ∈ S, r ≤ ‖z - w‖ := by
  simp only [poleDist, Metric.le_infDist (Finset.coe_nonempty.2 hS), Finset.mem_coe, dist_eq_norm]

/-- For a nonempty pole set $S$, `poleDist S z < r` holds if and only if $\lVert z - w \rVert < r$
for at least one pole $w \in S$. -/
theorem poleDist_lt_iff {S : Finset ℂ} (hS : S.Nonempty) {r : ℝ} {z : ℂ} :
    poleDist S z < r ↔ ∃ w ∈ S, ‖z - w‖ < r := by
  simp only [poleDist, Metric.infDist_lt_iff (Finset.coe_nonempty.2 hS), Finset.mem_coe,
    dist_eq_norm]

/-- Every nonempty finite pole set $S$ contains a pole $w \in S$ attaining `poleDist S z`. -/
theorem exists_mem_norm_sub_eq_poleDist {S : Finset ℂ} (hS : S.Nonempty) (z : ℂ) :
    ∃ w ∈ S, ‖z - w‖ = poleDist S z := by
  obtain ⟨w, hwS, hw⟩ :=
    S.finite_toSet.isCompact.exists_infDist_eq_dist (Finset.coe_nonempty.2 hS) z
  exact ⟨w, Finset.mem_coe.1 hwS, by simpa only [poleDist, dist_eq_norm] using hw.symm⟩

/-- For a nonempty finite pole set $S$, `poleDist S z = 0` holds if and only if $z \in S$. -/
theorem poleDist_eq_zero_iff {S : Finset ℂ} (hS : S.Nonempty) {z : ℂ} :
    poleDist S z = 0 ↔ z ∈ S := by
  rw [poleDist, ← S.finite_toSet.isClosed.mem_iff_infDist_zero (Finset.coe_nonempty.2 hS),
    Finset.mem_coe]

/-- For a nonempty finite pole set $S$, `0 < poleDist S z` holds if and only if $z \notin S$. -/
theorem poleDist_pos_iff {S : Finset ℂ} (hS : S.Nonempty) {z : ℂ} :
    0 < poleDist S z ↔ z ∉ S := by
  rw [poleDist, ← S.finite_toSet.isClosed.notMem_iff_infDist_pos (Finset.coe_nonempty.2 hS),
    Finset.mem_coe]

/-- Global $\psi_S(z) = |z| + O(1)$ bound: for any nonempty finite pole set $S \subset \mathbb{C}$,
there exists $C \ge 0$ with $|\psi_S(z) - \lVert z \rVert| \le C$ for all $z \in \mathbb{C}$. -/
theorem exists_norm_sub_poleDist_le {S : Finset ℂ} (hS : S.Nonempty) :
    ∃ C ≥ 0, ∀ z : ℂ, |poleDist S z - ‖z‖| ≤ C := by
  let C : ℝ := S.sup' hS fun w ↦ ‖w‖
  obtain ⟨w₀, hw₀⟩ := hS.exists_mem
  have hS' : S.Nonempty := ⟨w₀, hw₀⟩
  refine ⟨C, (norm_nonneg w₀).trans (Finset.le_sup' (fun w ↦ ‖w‖) hw₀), fun z ↦ ?_⟩
  rw [abs_le]
  constructor
  · obtain ⟨w, hwS, hw⟩ := exists_mem_norm_sub_eq_poleDist hS' z
    have htri : ‖z‖ ≤ ‖z - w‖ + ‖w‖ := by
      simpa only [sub_add_cancel] using norm_add_le (z - w) w
    have hsup : ‖w‖ ≤ C := Finset.le_sup' (fun u ↦ ‖u‖) hwS
    linarith
  · have hle : poleDist S z ≤ ‖z - w₀‖ := poleDist_le_norm_sub hw₀
    have htri : ‖z - w₀‖ ≤ ‖z‖ + ‖w₀‖ := norm_sub_le z w₀
    have hsup : ‖w₀‖ ≤ C := Finset.le_sup' (fun u ↦ ‖u‖) hw₀
    linarith

/-- Cocompact ratio asymptotic: for a nonempty finite pole set $S \subset \mathbb{C}$,
$\psi_S(z) / \lVert z \rVert \to 1$ as $z \to \infty$. -/
theorem tendsto_poleDist_div_norm_cocompact {S : Finset ℂ} (hS : S.Nonempty) :
    Tendsto (fun z : ℂ ↦ poleDist S z / ‖z‖) (cocompact ℂ) (𝓝 1) := by
  obtain ⟨C, _, hC⟩ := exists_norm_sub_poleDist_le hS
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hzero : Tendsto (fun z : ℂ ↦ C / ‖z‖) (cocompact ℂ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_norm_cocompact_atTop
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop 0] with z hz
  have hzn : ‖z‖ ≠ 0 := hz.ne'
  have hsub : poleDist S z / ‖z‖ - 1 = (poleDist S z - ‖z‖) / ‖z‖ := by
    rw [sub_div, div_self hzn]
  rw [hsub, Real.norm_eq_abs, abs_div, abs_of_pos hz]
  exact div_le_div_of_nonneg_right (hC z) hz.le

/-- Cocompact logarithmic asymptotic: for a nonempty finite pole set $S \subset \mathbb{C}$,
$\log \psi_S(z) - \log \lVert z \rVert \to 0$ as $z \to \infty$. -/
theorem tendsto_log_poleDist_sub_log_norm_cocompact {S : Finset ℂ} (hS : S.Nonempty) :
    Tendsto (fun z : ℂ ↦ Real.log (poleDist S z) - Real.log ‖z‖) (cocompact ℂ) (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := exists_norm_sub_poleDist_le hS
  have hlog : Tendsto (fun z : ℂ ↦ Real.log (poleDist S z / ‖z‖)) (cocompact ℂ) (𝓝 0) := by
    simpa only [Real.log_one, Function.comp_def] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp (tendsto_poleDist_div_norm_cocompact hS)
  refine hlog.congr' ?_
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop (C + 1)] with z hz
  have hzpos : 0 < ‖z‖ := by linarith
  have hppos : 0 < poleDist S z := by
    have hlow := (abs_le.1 (hC z)).1
    linarith
  exact Real.log_div hppos.ne' hzpos.ne'

/-! ### Closed and Open Voronoi Cells in the Complex Plane -/

/-- For a pole $w \in S$, a point $z \in \mathbb{C}$ belongs to the closed Voronoi cell of $w$ if
and only if `poleDist S z = ‖z - w‖`. -/
theorem mem_voronoiCell_iff_poleDist_eq {S : Finset ℂ} {w z : ℂ} (hw : w ∈ S) :
    z ∈ Metric.voronoiCell (S : Set ℂ) w ↔ poleDist S z = ‖z - w‖ := by
  rw [Metric.mem_voronoiCell_iff_dist_eq_infDist (Finset.mem_coe.2 hw), poleDist, dist_eq_norm,
    eq_comm]

/-- For any nonempty finite pole set $S \subset \mathbb{C}$, the closed Voronoi cells indexed by
$S$ cover the entire complex plane. -/
theorem biUnion_voronoiCell_eq_univ {S : Finset ℂ} (hS : S.Nonempty) :
    (⋃ w ∈ S, Metric.voronoiCell (S : Set ℂ) w) = Set.univ := by
  simpa only [Finset.mem_coe] using
    Metric.iUnion_voronoiCell_of_finite S.finite_toSet (Finset.coe_nonempty.2 hS)

/-- Every open Voronoi cell relative to a finite pole set $S \subset \mathbb{C}$ is open. -/
theorem isOpen_openVoronoiCell_finset (S : Finset ℂ) (w : ℂ) :
    IsOpen (Metric.openVoronoiCell (S : Set ℂ) w) :=
  Metric.isOpen_openVoronoiCell_of_finite S.finite_toSet w

/-- Every point $w \in \mathbb{C}$ belongs to its own open Voronoi cell relative to $S$. -/
theorem self_mem_openVoronoiCell_finset (S : Finset ℂ) (w : ℂ) :
    w ∈ Metric.openVoronoiCell (S : Set ℂ) w :=
  Metric.self_mem_openVoronoiCell (S : Set ℂ) w

/-- The open Voronoi cells associated with distinct poles in $S$ are pairwise disjoint. -/
theorem pairwiseDisjoint_openVoronoiCell (S : Finset ℂ) :
    (S : Set ℂ).PairwiseDisjoint (Metric.openVoronoiCell (S : Set ℂ)) :=
  fun _ hw₁ _ hw₂ hne ↦ Metric.disjoint_openVoronoiCell hw₁ hw₂ hne

/-- Any point $z$ in the open Voronoi cell of $w$ avoids every other pole
$w' \in S \setminus \{w\}$. -/
theorem mem_openVoronoiCell_imp_ne {S : Finset ℂ} {w z w' : ℂ}
    (hz : z ∈ Metric.openVoronoiCell (S : Set ℂ) w) (hw' : w' ∈ S) (hne : w' ≠ w) :
    z ≠ w' := by
  rintro rfl
  rw [Metric.mem_openVoronoiCell_iff] at hz
  have hlt : dist z w < dist z z := hz z (Finset.mem_coe.2 hw') hne
  rw [dist_self] at hlt
  exact hlt.not_ge dist_nonneg

/-- If $w \in S$ and $z$ belongs to the open Voronoi cell of $w$, then `poleDist S z = ‖z - w‖`. -/
theorem poleDist_eq_of_mem_openVoronoiCell {S : Finset ℂ} {w z : ℂ} (hw : w ∈ S)
    (hz : z ∈ Metric.openVoronoiCell (S : Set ℂ) w) :
    poleDist S z = ‖z - w‖ :=
  (mem_voronoiCell_iff_poleDist_eq hw).1
    (Metric.openVoronoiCell_subset_voronoiCell (S : Set ℂ) w hz)

private lemma interior_bisectorHalfSpace_eq_openBisectorHalfSpace {w z' : ℂ} (hne : z' ≠ w) :
    interior (Metric.bisectorHalfSpace w z') = Metric.openBisectorHalfSpace w z' := by
  apply Subset.antisymm
  · intro y hy
    rw [Metric.mem_openBisectorHalfSpace_iff]
    rw [mem_interior_iff_mem_nhds] at hy
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hy
    have hv : z' - w ≠ 0 := sub_ne_zero.2 hne
    have hvpos : 0 < ‖z' - w‖ := norm_pos_iff.2 hv
    set δ : ℝ := r / (2 * ‖z' - w‖)
    have hδpos : 0 < δ := div_pos hr (mul_pos two_pos hvpos)
    have hmem_ball : y + δ • (z' - w) ∈ Metric.ball y r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hδpos]
      calc
        δ * ‖z' - w‖ = r / 2 := by
          change r / (2 * ‖z' - w‖) * ‖z' - w‖ = r / 2
          field_simp [hvpos.ne']
        _ < r := half_lt_self hr
    have hle := Metric.mem_bisectorHalfSpace_iff.1 (hball hmem_ball)
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hle
    have hpos : 0 < 2 * (δ * ‖z' - w‖ ^ 2) := by positivity
    linarith
  · exact interior_maximal (Metric.openBisectorHalfSpace_subset_bisectorHalfSpace w z')
      (Metric.isOpen_openBisectorHalfSpace w z')

/-- For any finite site set $S \subset \mathbb{C}$ and any $w \in \mathbb{C}$, the topological
interior of the closed Voronoi cell of $w$ equals its open Voronoi cell. -/
theorem interior_voronoiCell_eq_openVoronoiCell (S : Finset ℂ) (w : ℂ) :
    interior (Metric.voronoiCell (S : Set ℂ) w) = Metric.openVoronoiCell (S : Set ℂ) w := by
  have hcell : Metric.voronoiCell (S : Set ℂ) w =
      ⋂ z' ∈ (S : Set ℂ) \ {w}, Metric.bisectorHalfSpace w z' := by
    rw [Metric.voronoiCell_eq_biInter_bisectorHalfSpace]
    ext y
    simp only [mem_iInter, Set.mem_sdiff, mem_singleton_iff, and_imp]
    refine ⟨fun h z' hz' _ ↦ h z' hz', fun h z' hz' ↦ ?_⟩
    by_cases hzw : z' = w
    · subst hzw
      simp
    · exact h z' hz' hzw
  rw [hcell, (S.finite_toSet.sdiff).interior_biInter,
    Metric.openVoronoiCell_eq_biInter_openBisectorHalfSpace]
  refine iInter₂_congr fun z' hz' ↦ ?_
  exact interior_bisectorHalfSpace_eq_openBisectorHalfSpace hz'.2

/-! ### Voronoi Edges, Voronoi Diagram, and Voronoi Vertices -/

/-- The Voronoi edge between sites $w_1, w_2 \in \mathbb{C}$ relative to $S \subset \mathbb{C}$,
consisting of all points $z \in \mathbb{C}$ equidistant from $w_1$ and $w_2$ at minimum distance
$\psi_S(z)$. -/
def voronoiEdge (S : Finset ℂ) (w₁ w₂ : ℂ) : Set ℂ :=
  {z : ℂ | ‖z - w₁‖ = ‖z - w₂‖ ∧ ‖z - w₁‖ = poleDist S z}

/-- Definitional equality for `voronoiEdge`. -/
lemma voronoiEdge_def (S : Finset ℂ) (w₁ w₂ : ℂ) :
    voronoiEdge S w₁ w₂ = {z : ℂ | ‖z - w₁‖ = ‖z - w₂‖ ∧ ‖z - w₁‖ = poleDist S z} :=
  rfl

@[simp, grind =]
lemma mem_voronoiEdge_iff {S : Finset ℂ} {w₁ w₂ z : ℂ} :
    z ∈ voronoiEdge S w₁ w₂ ↔ ‖z - w₁‖ = ‖z - w₂‖ ∧ ‖z - w₁‖ = poleDist S z :=
  Iff.rfl

/-- Symmetry of Voronoi edges in the two site arguments. -/
theorem voronoiEdge_comm (S : Finset ℂ) (w₁ w₂ : ℂ) :
    voronoiEdge S w₁ w₂ = voronoiEdge S w₂ w₁ := by
  ext z
  simp only [mem_voronoiEdge_iff]
  exact ⟨fun ⟨h₁₂, h₁⟩ ↦ ⟨h₁₂.symm, h₁₂.symm.trans h₁⟩,
    fun ⟨h₂₁, h₂⟩ ↦ ⟨h₂₁.symm, h₂₁.symm.trans h₂⟩⟩

/-- For two poles $w_1, w_2 \in S$, the Voronoi edge `voronoiEdge S w₁ w₂` is the intersection of
their closed Voronoi cells. -/
theorem voronoiEdge_eq_inter_voronoiCell {S : Finset ℂ} {w₁ w₂ : ℂ}
    (hw₁ : w₁ ∈ S) (hw₂ : w₂ ∈ S) :
    voronoiEdge S w₁ w₂ =
      Metric.voronoiCell (S : Set ℂ) w₁ ∩ Metric.voronoiCell (S : Set ℂ) w₂ := by
  ext z
  rw [mem_voronoiEdge_iff, mem_inter_iff, mem_voronoiCell_iff_poleDist_eq hw₁,
    mem_voronoiCell_iff_poleDist_eq hw₂]
  exact ⟨fun ⟨h₁₂, h₁⟩ ↦ ⟨h₁.symm, h₁.symm.trans h₁₂⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨h₁.symm.trans h₂, h₁.symm⟩⟩

/-- Every Voronoi edge is a closed subset of $\mathbb{C}$. -/
theorem isClosed_voronoiEdge (S : Finset ℂ) (w₁ w₂ : ℂ) : IsClosed (voronoiEdge S w₁ w₂) := by
  have heq : voronoiEdge S w₁ w₂ =
      {z : ℂ | ‖z - w₁‖ = ‖z - w₂‖} ∩ {z : ℂ | ‖z - w₁‖ = poleDist S z} := rfl
  rw [heq]
  exact (isClosed_eq (by fun_prop) (by fun_prop)).inter
    (isClosed_eq (by fun_prop) (continuous_poleDist S))

/-- The Voronoi diagram (skeleton) $V_S$ of a finite pole set $S \subset \mathbb{C}$, consisting of
all points $z \in \mathbb{C}$ at which $\psi_S(z)$ is attained by at least two distinct poles in
$S$. -/
def voronoiDiagram (S : Finset ℂ) : Set ℂ :=
  {z : ℂ | ∃ w₁ ∈ S, ∃ w₂ ∈ S, w₁ ≠ w₂ ∧ ‖z - w₁‖ = poleDist S z ∧ ‖z - w₂‖ = poleDist S z}

/-- Definitional equality for `voronoiDiagram`. -/
lemma voronoiDiagram_def (S : Finset ℂ) :
    voronoiDiagram S =
      {z : ℂ | ∃ w₁ ∈ S, ∃ w₂ ∈ S, w₁ ≠ w₂ ∧
        ‖z - w₁‖ = poleDist S z ∧ ‖z - w₂‖ = poleDist S z} :=
  rfl

@[simp, grind =]
lemma mem_voronoiDiagram_iff {S : Finset ℂ} {z : ℂ} :
    z ∈ voronoiDiagram S ↔
      ∃ w₁ ∈ S, ∃ w₂ ∈ S, w₁ ≠ w₂ ∧ ‖z - w₁‖ = poleDist S z ∧ ‖z - w₂‖ = poleDist S z :=
  Iff.rfl

/-- Representation of the Voronoi diagram $V_S$ as the union of all Voronoi edges over distinct
pairs of poles in $S$. -/
theorem voronoiDiagram_eq_biUnion_voronoiEdge (S : Finset ℂ) :
    voronoiDiagram S = ⋃ w₁ ∈ S, ⋃ w₂ ∈ S.erase w₁, voronoiEdge S w₁ w₂ := by
  ext z
  simp only [mem_voronoiDiagram_iff, mem_iUnion, Finset.mem_erase, mem_voronoiEdge_iff]
  constructor
  · rintro ⟨w₁, hw₁, w₂, hw₂, hne, h₁, h₂⟩
    exact ⟨w₁, hw₁, w₂, ⟨hne.symm, hw₂⟩, h₁.trans h₂.symm, h₁⟩
  · rintro ⟨w₁, hw₁, w₂, ⟨hne, hw₂⟩, h₁₂, h₁⟩
    exact ⟨w₁, hw₁, w₂, hw₂, hne.symm, h₁, h₁₂.symm.trans h₁⟩

/-- The Voronoi diagram $V_S$ is a closed subset of $\mathbb{C}$. -/
theorem isClosed_voronoiDiagram (S : Finset ℂ) : IsClosed (voronoiDiagram S) := by
  rw [voronoiDiagram_eq_biUnion_voronoiEdge]
  exact isClosed_biUnion_finset fun w₁ _ ↦
    isClosed_biUnion_finset fun w₂ _ ↦ isClosed_voronoiEdge S w₁ w₂

private lemma mem_openVoronoiCell_iff_notMem_voronoiDiagram {S : Finset ℂ} {w z : ℂ}
    (hw : w ∈ S) :
    z ∈ Metric.openVoronoiCell (S : Set ℂ) w ↔
      ‖z - w‖ = poleDist S z ∧ z ∉ voronoiDiagram S := by
  constructor
  · intro hz
    have hzw : ‖z - w‖ = poleDist S z := (poleDist_eq_of_mem_openVoronoiCell hw hz).symm
    refine ⟨hzw, ?_⟩
    rw [Metric.mem_openVoronoiCell_iff] at hz
    rintro ⟨w₁, hw₁, w₂, hw₂, hne, h₁, h₂⟩
    by_cases hw₁w : w₁ = w
    · subst hw₁w
      have hlt : ‖z - w₁‖ < ‖z - w₂‖ := by
        simpa only [dist_eq_norm] using hz w₂ (Finset.mem_coe.2 hw₂) hne.symm
      linarith
    · have hlt : ‖z - w‖ < ‖z - w₁‖ := by
        simpa only [dist_eq_norm] using hz w₁ (Finset.mem_coe.2 hw₁) hw₁w
      linarith
  · rintro ⟨hzw, hnot⟩
    rw [Metric.mem_openVoronoiCell_iff]
    intro w' hw' hne
    rw [dist_eq_norm, dist_eq_norm]
    have hle : ‖z - w‖ ≤ ‖z - w'‖ := hzw.trans_le (poleDist_le_norm_sub (Finset.mem_coe.1 hw'))
    refine hle.lt_of_ne fun heq ↦ hnot ?_
    exact ⟨w, hw, w', Finset.mem_coe.1 hw', hne.symm, hzw, heq.symm.trans hzw⟩

/-- For any nonempty finite pole set $S \subset \mathbb{C}$, the complement of the Voronoi diagram
$V_S$ is the union of the open Voronoi cells of the poles in $S$. -/
theorem compl_voronoiDiagram_eq_biUnion_openVoronoiCell {S : Finset ℂ} (hS : S.Nonempty) :
    (voronoiDiagram S)ᶜ = ⋃ w ∈ S, Metric.openVoronoiCell (S : Set ℂ) w := by
  ext z
  simp only [mem_compl_iff, mem_iUnion]
  constructor
  · intro hz
    obtain ⟨w, hwS, hzw⟩ := exists_mem_norm_sub_eq_poleDist hS z
    exact ⟨w, hwS, (mem_openVoronoiCell_iff_notMem_voronoiDiagram hwS).2 ⟨hzw, hz⟩⟩
  · rintro ⟨w, hwS, hz⟩
    exact ((mem_openVoronoiCell_iff_notMem_voronoiDiagram hwS).1 hz).2

/-- For a nonempty finite pole set $S \subset \mathbb{C}$, a point $z$ lies outside $V_S$ if and
only if it belongs to the open Voronoi cell of a unique pole $w \in S$. -/
theorem notMem_voronoiDiagram_iff_existsUnique {S : Finset ℂ} (hS : S.Nonempty) {z : ℂ} :
    z ∉ voronoiDiagram S ↔ ∃! w, w ∈ S ∧ z ∈ Metric.openVoronoiCell (S : Set ℂ) w := by
  constructor
  · intro hz
    have hmem : z ∈ (voronoiDiagram S)ᶜ := hz
    rw [compl_voronoiDiagram_eq_biUnion_openVoronoiCell hS, mem_iUnion₂] at hmem
    obtain ⟨w, hwS, hzw⟩ := hmem
    refine ⟨w, ⟨hwS, hzw⟩, fun w' ⟨hw'S, hzw'⟩ ↦ ?_⟩
    by_contra hne
    exact Set.disjoint_left.1
      (pairwiseDisjoint_openVoronoiCell S (Finset.mem_coe.2 hw'S) (Finset.mem_coe.2 hwS) hne)
      hzw' hzw
  · rintro ⟨w, ⟨hwS, hzw⟩, _⟩
    exact ((mem_openVoronoiCell_iff_notMem_voronoiDiagram hwS).1 hzw).2

/-- For a nonempty finite pole set $S \subset \mathbb{C}$, a point $z$ lies outside $V_S$ if and
only if there is a unique pole $w \in S$ attaining $\lVert z - w \rVert = \psi_S(z)$. -/
theorem notMem_voronoiDiagram_iff_existsUnique_poleDist {S : Finset ℂ} (hS : S.Nonempty) {z : ℂ} :
    z ∉ voronoiDiagram S ↔ ∃! w, w ∈ S ∧ ‖z - w‖ = poleDist S z := by
  constructor
  · intro hz
    obtain ⟨w, hwS, hzw⟩ := exists_mem_norm_sub_eq_poleDist hS z
    refine ⟨w, ⟨hwS, hzw⟩, fun w' ⟨hw'S, hzw'⟩ ↦ ?_⟩
    by_contra hne
    exact hz ⟨w', hw'S, w, hwS, hne, hzw', hzw⟩
  · rintro ⟨w, _, huniq⟩ ⟨w₁, hw₁, w₂, hw₂, hne, h₁, h₂⟩
    exact hne ((huniq w₁ ⟨hw₁, h₁⟩).trans (huniq w₂ ⟨hw₂, h₂⟩).symm)

/-- No pole in $S$ belongs to the Voronoi diagram $V_S$. -/
theorem disjoint_poles_voronoiDiagram (S : Finset ℂ) :
    Disjoint (S : Set ℂ) (voronoiDiagram S) := by
  refine Set.disjoint_left.2 fun z hzS ⟨w₁, _, w₂, _, hne, h₁, h₂⟩ ↦ ?_
  have hp0 : poleDist S z = 0 :=
    (poleDist_eq_zero_iff ⟨z, Finset.mem_coe.1 hzS⟩).2 (Finset.mem_coe.1 hzS)
  have hw₁ : z = w₁ := sub_eq_zero.1 (norm_eq_zero.1 (h₁.trans hp0))
  have hw₂ : z = w₂ := sub_eq_zero.1 (norm_eq_zero.1 (h₂.trans hp0))
  exact hne (hw₁.symm.trans hw₂)

/-- When $|S| \le 1$, the Voronoi diagram $V_S$ is empty. -/
theorem voronoiDiagram_eq_empty_of_card_le_one {S : Finset ℂ} (hS : S.card ≤ 1) :
    voronoiDiagram S = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro z ⟨w₁, hw₁, w₂, hw₂, hne, _, _⟩
  exact hne (Finset.card_le_one.1 hS w₁ hw₁ w₂ hw₂)

/-- Whenever $S \subset \mathbb{C}$ contains at least two distinct poles, its Voronoi diagram $V_S$
is nonempty. -/
theorem voronoiDiagram_nonempty_of_two_le_card {S : Finset ℂ} (hS : 2 ≤ S.card) :
    (voronoiDiagram S).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  obtain ⟨w₀, hw₀, w₁, hw₁, hne⟩ := Finset.one_lt_card.1 (Nat.one_lt_two.trans_le hS)
  have hS_ne : S.Nonempty := ⟨w₀, hw₀⟩
  have hcov : (Set.univ : Set ℂ) = ⋃ w ∈ S, Metric.openVoronoiCell (S : Set ℂ) w := by
    simpa only [hemp, compl_empty] using compl_voronoiDiagram_eq_biUnion_openVoronoiCell hS_ne
  set U : Set ℂ := Metric.openVoronoiCell (S : Set ℂ) w₀
  set W : Set ℂ := ⋃ w ∈ S.erase w₀, Metric.openVoronoiCell (S : Set ℂ) w
  have hU_open : IsOpen U := isOpen_openVoronoiCell_finset S w₀
  have hW_open : IsOpen W := isOpen_iUnion fun w ↦ isOpen_iUnion fun _ ↦
    isOpen_openVoronoiCell_finset S w
  have hunion : (Set.univ : Set ℂ) ⊆ U ∪ W := by
    rw [hcov]
    intro z hz
    rw [mem_iUnion₂] at hz
    obtain ⟨w, hwS, hzw⟩ := hz
    by_cases hww₀ : w = w₀
    · subst hww₀
      exact Or.inl hzw
    · exact Or.inr (mem_iUnion₂.2 ⟨w, Finset.mem_erase.2 ⟨hww₀, hwS⟩, hzw⟩)
  have hU_ne : (Set.univ ∩ U).Nonempty := ⟨w₀, mem_univ w₀, self_mem_openVoronoiCell_finset S w₀⟩
  have hw₁erase : w₁ ∈ S.erase w₀ := Finset.mem_erase.2 ⟨hne.symm, hw₁⟩
  have hW_ne : (Set.univ ∩ W).Nonempty :=
    ⟨w₁, mem_univ w₁, mem_iUnion₂.2 ⟨w₁, hw₁erase, self_mem_openVoronoiCell_finset S w₁⟩⟩
  obtain ⟨z, _, hzU, hzW⟩ :=
    isPreconnected_univ U W hU_open hW_open hunion hU_ne hW_ne
  rw [mem_iUnion₂] at hzW
  obtain ⟨w'', hw''erase, hzw''⟩ := hzW
  obtain ⟨hne'', hw''S⟩ := Finset.mem_erase.1 hw''erase
  exact Set.disjoint_left.1
    (pairwiseDisjoint_openVoronoiCell S (Finset.mem_coe.2 hw₀) (Finset.mem_coe.2 hw''S)
      hne''.symm)
    hzU hzw''

/-- The set of Voronoi vertices of $S \subset \mathbb{C}$, consisting of points where at least
three distinct poles of $S$ attain the minimum distance $\psi_S(z)$. -/
def voronoiVertices (S : Finset ℂ) : Set ℂ :=
  {z : ℂ | ∃ T ⊆ S, 3 ≤ T.card ∧ ∀ w ∈ T, ‖z - w‖ = poleDist S z}

/-- Definitional equality for `voronoiVertices`. -/
lemma voronoiVertices_def (S : Finset ℂ) :
    voronoiVertices S = {z : ℂ | ∃ T ⊆ S, 3 ≤ T.card ∧ ∀ w ∈ T, ‖z - w‖ = poleDist S z} :=
  rfl

@[simp, grind =]
lemma mem_voronoiVertices_iff {S : Finset ℂ} {z : ℂ} :
    z ∈ voronoiVertices S ↔ ∃ T ⊆ S, 3 ≤ T.card ∧ ∀ w ∈ T, ‖z - w‖ = poleDist S z :=
  Iff.rfl

/-- Every Voronoi vertex lies on the Voronoi diagram $V_S$. -/
theorem voronoiVertices_subset_voronoiDiagram (S : Finset ℂ) :
    voronoiVertices S ⊆ voronoiDiagram S := by
  rintro z ⟨T, hTS, hcard, hT⟩
  obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := Finset.one_lt_card.1 (by omega : 1 < T.card)
  exact ⟨w₁, hTS hw₁, w₂, hTS hw₂, hne, hT w₁ hw₁, hT w₂ hw₂⟩

/-- The set of Voronoi vertices of $S$ is closed in $\mathbb{C}$. -/
theorem isClosed_voronoiVertices (S : Finset ℂ) : IsClosed (voronoiVertices S) := by
  have heq : voronoiVertices S =
      ⋃ T ∈ S.powerset.filter (fun T ↦ 3 ≤ T.card),
        ⋂ w ∈ T, {z : ℂ | ‖z - w‖ = poleDist S z} := by
    ext z
    simp only [mem_voronoiVertices_iff, mem_iUnion, Finset.mem_filter, Finset.mem_powerset,
      mem_iInter, mem_ofPred_eq, exists_prop]
    exact ⟨fun ⟨T, hTS, hc, h⟩ ↦ ⟨T, ⟨hTS, hc⟩, h⟩,
      fun ⟨T, ⟨hTS, hc⟩, h⟩ ↦ ⟨T, hTS, hc, h⟩⟩
  rw [heq]
  exact isClosed_biUnion_finset fun T _ ↦
    isClosed_biInter fun w _ ↦ isClosed_eq (by fun_prop) (continuous_poleDist S)

/-! ### Planar Lebesgue Nullity and Smoothness Off $S \cup V_S$ -/

private noncomputable def bisectorLinearForm (v : ℂ) : ℂ →ₗ[ℝ] ℝ where
  toFun z := ⟪z, v⟫
  map_add' z₁ z₂ := inner_add_left z₁ z₂ v
  map_smul' r z := by
    rw [real_inner_smul_left, RingHom.id_apply, smul_eq_mul]

/-- Every Voronoi edge between two distinct points $w_1 \ne w_2$ has planar Lebesgue measure zero.
-/
theorem volume_voronoiEdge_eq_zero {S : Finset ℂ} {w₁ w₂ : ℂ} (hne : w₁ ≠ w₂) :
    volume (voronoiEdge S w₁ w₂) = 0 := by
  let v : ℂ := w₂ - w₁
  have hv : v ≠ 0 := sub_ne_zero.2 hne.symm
  let m : ℂ := (2 : ℝ)⁻¹ • (w₁ + w₂)
  let K : Submodule ℝ ℂ := LinearMap.ker (bisectorLinearForm v)
  have hK_ne_top : K ≠ ⊤ := by
    intro htop
    have hvK : v ∈ K := htop.symm ▸ Submodule.mem_top
    have h0 : ⟪v, v⟫ = 0 := hvK
    rw [real_inner_self_eq_norm_mul_norm, mul_self_eq_zero, norm_eq_zero] at h0
    exact hv h0
  have hsub : voronoiEdge S w₁ w₂ ⊆ (fun z : ℂ ↦ z + (-m)) ⁻¹' (K : Set ℂ) := by
    intro z hz
    have hnorm : ‖z - w₁‖ = ‖z - w₂‖ := hz.1
    have hsq : ‖z - w₁‖ ^ 2 = ‖z - w₂‖ ^ 2 := by rw [hnorm]
    rw [norm_sub_sq_real, norm_sub_sq_real] at hsq
    have hinner : 2 * ⟪z, w₂ - w₁⟫ = ‖w₂‖ ^ 2 - ‖w₁‖ ^ 2 := by
      have hsub_in : ⟪z, w₂ - w₁⟫ = ⟪z, w₂⟫ - ⟪z, w₁⟫ := inner_sub_right z w₂ w₁
      linarith
    have hm_inner : 2 * ⟪m, w₂ - w₁⟫ = ‖w₂‖ ^ 2 - ‖w₁‖ ^ 2 := by
      have hm_eq : m = (2 : ℝ)⁻¹ • (w₁ + w₂) := rfl
      rw [hm_eq, real_inner_smul_left, inner_add_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm w₁ w₂]
      ring
    change ⟪z + (-m), w₂ - w₁⟫ = 0
    rw [← sub_eq_add_neg, inner_sub_left]
    linarith
  refine measure_mono_null hsub ?_
  rw [measure_preimage_add_right]
  exact Measure.addHaar_submodule volume K hK_ne_top

/-- The Voronoi diagram $V_S$ of any finite pole set $S \subset \mathbb{C}$ has planar Lebesgue
measure zero. -/
theorem volume_voronoiDiagram_eq_zero (S : Finset ℂ) : volume (voronoiDiagram S) = 0 := by
  rw [voronoiDiagram_eq_biUnion_voronoiEdge]
  refine (measure_biUnion_null_iff S.countable_toSet).2 fun w₁ _ ↦ ?_
  refine (measure_biUnion_null_iff (S.erase w₁).countable_toSet).2 fun w₂ hw₂ ↦ ?_
  exact volume_voronoiEdge_eq_zero (Finset.ne_of_mem_erase hw₂).symm

/-- For any finite pole set $S \subset \mathbb{C}$, the union $V_S \cup S$ has planar Lebesgue
measure zero. -/
theorem volume_voronoiDiagram_union_poles_eq_zero (S : Finset ℂ) :
    volume (voronoiDiagram S ∪ (S : Set ℂ)) = 0 :=
  measure_union_null (volume_voronoiDiagram_eq_zero S) (S.countable_toSet.measure_zero volume)

/-- On the open full-measure complement $(V_S \cup S)^c$, the minimum pole-distance function
`poleDist S` is smooth ($C^\infty$ over $\mathbb{R}$). -/
theorem contDiffOn_poleDist_compl {S : Finset ℂ} (hS : S.Nonempty) :
    ContDiffOn ℝ ⊤ (poleDist S) (voronoiDiagram S ∪ (S : Set ℂ))ᶜ := by
  refine contDiffOn_of_locally_contDiffOn fun z hz ↦ ?_
  rw [mem_compl_iff, mem_union, not_or, Finset.mem_coe] at hz
  obtain ⟨hzV, hzS⟩ := hz
  have hmem : z ∈ (voronoiDiagram S)ᶜ := hzV
  rw [compl_voronoiDiagram_eq_biUnion_openVoronoiCell hS, mem_iUnion₂] at hmem
  obtain ⟨w, hwS, hzw⟩ := hmem
  set U : Set ℂ := Metric.openVoronoiCell (S : Set ℂ) w \ {w}
  have hU_open : IsOpen U := (isOpen_openVoronoiCell_finset S w).sdiff isClosed_singleton
  have hzU : z ∈ U := ⟨hzw, fun h ↦ hzS (h ▸ hwS)⟩
  refine ⟨U, hU_open, hzU, ?_⟩
  have hfun : ContDiffOn ℝ ⊤ (fun u : ℂ ↦ ‖u - w‖) U :=
    (contDiffOn_id.sub contDiffOn_const).norm ℝ fun u hu ↦ sub_ne_zero.2 hu.2
  refine (hfun.mono inter_subset_right).congr fun u hu ↦ ?_
  exact poleDist_eq_of_mem_openVoronoiCell hwS hu.2.1

/-! ### Explicit Planar Benchmark Examples -/

/-- For the two-pole configuration $\{-1, 1\} \subset \mathbb{C}$, the Voronoi diagram is the
imaginary axis $\{z \in \mathbb{C} : \mathrm{Re}(z) = 0\}$. -/
theorem voronoiDiagram_pair_neg_one_one :
    voronoiDiagram ({-1, 1} : Finset ℂ) = {z : ℂ | z.re = 0} := by
  ext z
  have hdist_eq : ‖z - (-1 : ℂ)‖ = ‖z - 1‖ ↔ z.re = 0 := by
    have hsq : ‖z - (-1 : ℂ)‖ = ‖z - 1‖ ↔ ‖z - (-1 : ℂ)‖ ^ 2 = ‖z - 1‖ ^ 2 :=
      ⟨fun h ↦ by rw [h], fun h ↦ by nlinarith [norm_nonneg (z - (-1 : ℂ)), norm_nonneg (z - 1)]⟩
    rw [hsq, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [sub_neg_eq_add, Complex.add_re, Complex.sub_re, Complex.one_re, Complex.add_im,
      Complex.sub_im, Complex.one_im, add_zero, sub_zero]
    constructor <;> intro h <;> nlinarith
  constructor
  · rintro ⟨w₁, hw₁, w₂, hw₂, hne, h₁, h₂⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw₁ hw₂
    rcases hw₁ with rfl | rfl <;> rcases hw₂ with rfl | rfl
    · exact (hne rfl).elim
    · exact hdist_eq.1 (h₁.trans h₂.symm)
    · exact hdist_eq.1 (h₂.trans h₁.symm)
    · exact (hne rfl).elim
  · intro hre
    have heq : ‖z - (-1 : ℂ)‖ = ‖z - 1‖ := hdist_eq.2 hre
    have hp : poleDist ({-1, 1} : Finset ℂ) z = ‖z - (-1 : ℂ)‖ := by
      apply le_antisymm
      · exact poleDist_le_norm_sub (by simp)
      · rw [le_poleDist_iff ⟨-1, by simp⟩]
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact le_rfl
        · exact heq.le
    exact ⟨-1, by simp, 1, by simp, by norm_num, hp.symm, heq.symm.trans hp.symm⟩

/-- For the three-pole configuration $\{1, i, -1\} \subset \mathbb{C}$ on the unit circle, the
origin $0$ is a Voronoi vertex. -/
theorem zero_mem_voronoiVertices_three_unit_poles :
    (0 : ℂ) ∈ voronoiVertices ({1, Complex.I, -1} : Finset ℂ) := by
  let S : Finset ℂ := {1, Complex.I, -1}
  have hcard : S.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [Complex.ext_iff]
    · simp only [Finset.mem_insert, Finset.mem_singleton, Complex.ext_iff, Complex.one_re,
        Complex.I_re, Complex.neg_re, Complex.one_im, Complex.I_im, Complex.neg_im, neg_zero]
      norm_num
  have hnorm : ∀ w ∈ S, ‖(0 : ℂ) - w‖ = 1 := by
    intro w hw
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> simp
  have hp : poleDist S 0 = 1 := by
    apply le_antisymm
    · simpa using poleDist_le_norm_sub (z := 0) (show (1 : ℂ) ∈ S by simp [S])
    · rw [le_poleDist_iff ⟨1, by simp [S]⟩]
      intro w hw
      exact (hnorm w hw).ge
  exact ⟨S, Subset.rfl, hcard.ge, fun w hw ↦ (hnorm w hw).trans hp.symm⟩

end Papers.arxiv_2604_05189

end
