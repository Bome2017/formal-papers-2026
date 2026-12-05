module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Agarwal, "A Power-Diagram Upper Bound
   for Twenty-Six Variable-Radius Disks in a Square", arXiv:2610.13962 (v1),
   https://arxiv.org/abs/2610.13962. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13962.BoundaryRuns
public import Papers.arxiv_2610_13962.GenericDensity
public import Papers.arxiv_2610_13962.LowerBound
public import Papers.arxiv_2610_13962.MultiCornerArea

import Mathlib.Data.Fintype.Sum
import Mathlib.Topology.Order.Basic

/-!
# Global Power-Diagram Upper Bound for Twenty-Six Variable-Radius Disks in a Square

This capstone module assembles the boundary-angle marking scheme, the master Cauchy--Schwarz
reciprocal-cost inequality, the case analysis on corner ownership and open-side transition count
$T \in \{4, 5\} \cup [6, \infty)$, and the topological closure argument removing genericity to
prove $S(\mathcal{D}) \le U = \sqrt{2577 / 2500 + 11 / \sqrt{3}}$ for every 26-disk packing in
$Q = [0, 1]^2$, together with the certified main bracket $L \le S_{26} \le U$.

## Main declarations

- `IsUnitSquareDiskPacking.transitionMarkedOwner`, `IsUnitSquareDiskPacking.markedPolygonVertices`,
  `IsUnitSquareDiskPacking.cellMarkCount`, `IsUnitSquareDiskPacking.sum_cellMarkCount_eq`,
  `IsUnitSquareDiskPacking.sq_radiiSum_le_sum_markedRecipCost`: canonical boundary right-or-obtuse
  exterior-angle marking ($4 + T$ total marks) and master Cauchy--Schwarz bound
  $S(\mathcal{D})^2 \le \sum_i q_{k_i}(m_i)$.
- `IsUnitSquareDiskPacking.sq_radiiSum_le_upperBound26Sq_of_transitionCount_eq_four`,
  `IsUnitSquareDiskPacking.radiiSum_le_upperBound26_of_transitionCount_eq_four`: sharp $T = 4$
  single-corner-per-cell bound $S(\mathcal{D}) \le U$.
- `IsUnitSquareDiskPacking.cellMarkCount_ne_four_of_transitionCount_eq_five`,
  `IsUnitSquareDiskPacking.sum_markedRecipCost_le_fiveTransitionCap`,
  `IsUnitSquareDiskPacking.sq_radiiSum_le_fiveTransitionCap_sub_deltaStar`,
  `IsUnitSquareDiskPacking.sq_radiiSum_lt_of_transitionCount_eq_five`,
  `IsUnitSquareDiskPacking.radiiSum_lt_upperBound26_of_transitionCount_eq_five`: exclusion of
  four-mark cells at $T = 5$, aggregate cap $V_5$, slack saving $\delta_*$, and strict bound
  $S(\mathcal{D})^2 < 7.380565 < U^2$.
- `IsUnitSquareDiskPacking.sq_radiiSum_le_oldPlane_affine`,
  `IsUnitSquareDiskPacking.sq_radiiSum_le_sixTransition_of_six_le`,
  `IsUnitSquareDiskPacking.sq_radiiSum_lt_of_six_le_transitionCount`,
  `IsUnitSquareDiskPacking.radiiSum_lt_upperBound26_of_six_le_transitionCount`: supporting-plane
  affine bound and strict bound $S(\mathcal{D})^2 < 7.368670 < U^2$ for $T \ge 6$.
- `IsUnitSquareDiskPacking.radiiSum_le_upperBound26_of_generic`,
  `IsUnitSquareDiskPacking.radiiSum_le_upperBound26`, `maxRadiiSum_twentySix_le_upperBound26`,
  `upperBound26_mem_Ioo`, `lowerBound26_le_maxRadiiSum_and_le_upperBound26`: generic upper bound,
  unconditional global upper bound via sequential generic density, decimal enclosure of $U$, and
  the main bracket $L \le S_{26} \le U$.

## Source correspondence

- `sections/proof.tex` (`\label{sec:upper-proof}`):
  - Theorem `\label{thm:global-upper-bound}` (lines 12--17 and 704--712):
    `IsUnitSquareDiskPacking.radiiSum_le_upperBound26`, `maxRadiiSum_twentySix_le_upperBound26`,
    `upperBound26_mem_Ioo`.
  - Master Cauchy--Schwarz inequality `\label{eq:master-cauchy}` (lines 120--127):
    `IsUnitSquareDiskPacking.transitionMarkedOwner`,
    `IsUnitSquareDiskPacking.markedPolygonVertices`, `IsUnitSquareDiskPacking.cellMarkCount`,
    `IsUnitSquareDiskPacking.pi_div_two_le_exteriorAngle_of_mem_markedPolygonVertices`,
    `IsUnitSquareDiskPacking.isFeasibleSideMarkPair_cellMarkCount`,
    `IsUnitSquareDiskPacking.isFeasibleSideMarkPair29_cellMarkCount`,
    `IsUnitSquareDiskPacking.cellMarkCount_eq_zero_of_notMem_boundaryCells`,
    `IsUnitSquareDiskPacking.sum_cellMarkCount_eq`,
    `IsUnitSquareDiskPacking.sq_radiiSum_le_sum_markedRecipCost`.
  - Multi-corner dispatch and generic synthesis (lines 345--393 and 654--656):
    `IsUnitSquareDiskPacking.radiiSum_le_upperBound26_of_generic`.
  - Four-transition branch `\label{eq:T4-bound}` (lines 547--580):
    `IsUnitSquareDiskPacking.sq_radiiSum_le_upperBound26Sq_of_transitionCount_eq_four`,
    `IsUnitSquareDiskPacking.radiiSum_le_upperBound26_of_transitionCount_eq_four`.
  - Five-transition branch: Lemma `\label{lem:T5-no-four-marks}`, `\label{eq:V5}`, and
    `\label{eq:T5-bound}` (lines 582--636):
    `IsUnitSquareDiskPacking.cellMarkCount_ne_four_of_transitionCount_eq_five`,
    `IsUnitSquareDiskPacking.cellMarkCount_le_three_of_transitionCount_eq_five`,
    `IsUnitSquareDiskPacking.sum_markedRecipCost_le_fiveTransitionCap`,
    `IsUnitSquareDiskPacking.sq_radiiSum_le_fiveTransitionCap_sub_deltaStar`,
    `IsUnitSquareDiskPacking.sq_radiiSum_lt_of_transitionCount_eq_five`,
    `IsUnitSquareDiskPacking.radiiSum_lt_upperBound26_of_transitionCount_eq_five`.
  - Six-or-more-transitions branch `\label{eq:Tge6-affine}`, `\label{eq:Tge6-bound}`
    (lines 637--653): `IsUnitSquareDiskPacking.sq_radiiSum_le_oldPlane_affine`,
    `IsUnitSquareDiskPacking.sq_radiiSum_le_sixTransition_of_six_le`,
    `IsUnitSquareDiskPacking.sq_radiiSum_lt_of_six_le_transitionCount`,
    `IsUnitSquareDiskPacking.radiiSum_lt_upperBound26_of_six_le_transitionCount`.
- `sections/introduction.tex` (`\label{eq:intro-main-bracket}`, lines 49--56):
  `lowerBound26_le_maxRadiiSum_and_le_upperBound26`.

-/

public section

namespace Papers.arxiv_2610_13962

open EuclideanGeometry Function MeasureTheory Metric Polygon Real Set

/-! ### Section 1: Canonical Boundary Angle Marking and Master Cauchy--Schwarz -/

section BoundaryAngleMarking

variable {n : ℕ} {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}

private lemma exists_marked_owner_of_transition (h : IsUnitSquareDiskPacking z r)
    (hg : IsGenericClippedPowerDiagram z r) (x : boundaryTransitionSet z r) :
    ∃ (i : Fin n) (ji : Fin (h.cellSideCount i)),
      h.cellPolygon i ji = x.1 ∧ Real.pi / 2 ≤ exteriorAngle (h.cellPolygon i) ji := by
  obtain ⟨_, i, j, ji, jj, _, _, _, ⟨hji, _⟩, ⟨hjj, _⟩, _, _, _, _, _, hge⟩ :=
    h.transition_owners_and_angles hg x.2
  exact hge.elim (fun hi ↦ ⟨i, ji, hji, hi⟩) (fun hj ↦ ⟨j, jj, hjj, hj⟩)

/-- Canonical choice of one of the two incident cells at an open-side transition
`x : boundaryTransitionSet z r` whose exterior angle at `x.1` is at least $\pi / 2$. -/
noncomputable def IsUnitSquareDiskPacking.transitionMarkedOwner
    (h : IsUnitSquareDiskPacking z r) (hg : IsGenericClippedPowerDiagram z r)
    (x : boundaryTransitionSet z r) : Fin n :=
  (exists_marked_owner_of_transition h hg x).choose

private lemma transitionMarkedOwner_spec (h : IsUnitSquareDiskPacking z r)
    (hg : IsGenericClippedPowerDiagram z r) (x : boundaryTransitionSet z r) :
    ∃ ji : Fin (h.cellSideCount (h.transitionMarkedOwner hg x)),
      h.cellPolygon (h.transitionMarkedOwner hg x) ji = x.1 ∧
        Real.pi / 2 ≤ exteriorAngle (h.cellPolygon (h.transitionMarkedOwner hg x)) ji :=
  (exists_marked_owner_of_transition h hg x).choose_spec

/-- Finset of marked polygon vertex indices on `h.cellPolygon i`, consisting of all square corners
owned by cell `i` together with all open-side transitions assigned to `i` by
`h.transitionMarkedOwner hg`. -/
noncomputable def IsUnitSquareDiskPacking.markedPolygonVertices
    (h : IsUnitSquareDiskPacking z r) (hg : IsGenericClippedPowerDiagram z r) (hn : 1 ≤ n)
    (i : Fin n) : Finset (Fin (h.cellSideCount i)) := by
  classical exact Finset.univ.filter fun j ↦
    (∃ c : Fin 4, hg.cornerOwner hn c = i ∧ h.cellPolygon i j = unitSquareCorner c) ∨
      ∃ x : boundaryTransitionSet z r, h.cellPolygon i j = x.1 ∧ h.transitionMarkedOwner hg x = i

/-- Definitional unfolding of `IsUnitSquareDiskPacking.markedPolygonVertices`. -/
lemma IsUnitSquareDiskPacking.markedPolygonVertices_def
    (h : IsUnitSquareDiskPacking z r) (hg : IsGenericClippedPowerDiagram z r) (hn : 1 ≤ n)
    (i : Fin n) :
    h.markedPolygonVertices hg hn i = by
      classical exact Finset.univ.filter fun j ↦
        (∃ c : Fin 4, hg.cornerOwner hn c = i ∧ h.cellPolygon i j = unitSquareCorner c) ∨
          ∃ x : boundaryTransitionSet z r,
            h.cellPolygon i j = x.1 ∧ h.transitionMarkedOwner hg x = i := by rfl

/-- Membership characterization for `IsUnitSquareDiskPacking.markedPolygonVertices`. -/
@[simp, grind =]
theorem IsUnitSquareDiskPacking.mem_markedPolygonVertices_iff
    (h : IsUnitSquareDiskPacking z r) (hg : IsGenericClippedPowerDiagram z r) (hn : 1 ≤ n)
    {i : Fin n} {j : Fin (h.cellSideCount i)} :
    j ∈ h.markedPolygonVertices hg hn i ↔
      (∃ c : Fin 4, h.cellPolygon i j = unitSquareCorner c) ∨
        ∃ x : boundaryTransitionSet z r,
          h.cellPolygon i j = x.1 ∧ h.transitionMarkedOwner hg x = i := by
  rw [h.markedPolygonVertices_def]; classical
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact or_congr ⟨fun ⟨c, _, hj⟩ ↦ ⟨c, hj⟩,
    fun ⟨c, hj⟩ ↦ ⟨c, (h.corner_vertex_normals_and_angle hg hn hj).1.symm, hj⟩⟩ Iff.rfl

/-- Number $k_i$ of marked right-or-obtuse boundary vertices on cell `i`. -/
noncomputable def IsUnitSquareDiskPacking.cellMarkCount
    (h : IsUnitSquareDiskPacking z r) (hg : IsGenericClippedPowerDiagram z r) (hn : 1 ≤ n)
    (i : Fin n) : ℕ :=
  (h.markedPolygonVertices hg hn i).card

/-- Definitional unfolding of `IsUnitSquareDiskPacking.cellMarkCount`. -/
lemma IsUnitSquareDiskPacking.cellMarkCount_def
    (h : IsUnitSquareDiskPacking z r) (hg : IsGenericClippedPowerDiagram z r) (hn : 1 ≤ n)
    (i : Fin n) :
    h.cellMarkCount hg hn i = (h.markedPolygonVertices hg hn i).card := by rfl

/-- Every marked vertex of `h.cellPolygon i` has exterior angle at least $\pi / 2$. -/
theorem IsUnitSquareDiskPacking.pi_div_two_le_exteriorAngle_of_mem_markedPolygonVertices
    (h : IsUnitSquareDiskPacking z r) (hg : IsGenericClippedPowerDiagram z r) (hn : 1 ≤ n)
    (i : Fin n) {j : Fin (h.cellSideCount i)} (hj : j ∈ h.markedPolygonVertices hg hn i) :
    Real.pi / 2 ≤ exteriorAngle (h.cellPolygon i) j := by
  rcases (h.mem_markedPolygonVertices_iff hg hn).mp hj with ⟨c, hjc⟩ | ⟨x, hjx, hown⟩
  · exact (h.corner_vertex_normals_and_angle hg hn hjc).2.2.2.ge
  · subst hown; obtain ⟨jx, hjx', hge⟩ := transitionMarkedOwner_spec h hg x
    exact (h.injective_cellPolygon _ (hjx.trans hjx'.symm)) ▸ hge

/-- For every cell `i`, `(h.cellSideCount i, h.cellMarkCount hg hn i)` satisfies
`IsFeasibleSideMarkPair`. -/
theorem IsUnitSquareDiskPacking.isFeasibleSideMarkPair_cellMarkCount
    (h : IsUnitSquareDiskPacking z r) (hg : IsGenericClippedPowerDiagram z r) (hn : 1 ≤ n)
    (i : Fin n) :
    IsFeasibleSideMarkPair (h.cellSideCount i) (h.cellMarkCount hg hn i) := by
  rw [h.cellMarkCount_def]
  exact isFeasibleSideMarkPair_of_markedAngles (h.three_le_cellSideCount i)
    (exteriorAngle_pos (h.isStrictlyPosConvex_cellPolygon i))
    (sum_exteriorAngle (h.isStrictlyPosConvex_cellPolygon i)) (h.markedPolygonVertices hg hn i)
    fun _ hj ↦ h.pi_div_two_le_exteriorAngle_of_mem_markedPolygonVertices hg hn i hj

/-- For a 26-disk packing, `(h.cellSideCount i, h.cellMarkCount hg hn i)` belongs to
$\mathcal{F}_{29}$. -/
theorem IsUnitSquareDiskPacking.isFeasibleSideMarkPair29_cellMarkCount
    {z : Fin 26 → EuclideanSpace ℝ (Fin 2)} {r : Fin 26 → ℝ}
    (h : IsUnitSquareDiskPacking z r) (hg : IsGenericClippedPowerDiagram z r) (hn : 1 ≤ 26)
    (i : Fin 26) :
    IsFeasibleSideMarkPair29 (h.cellSideCount i) (h.cellMarkCount hg hn i) := by
  have hf := isFeasibleSideMarkPair_iff.mp (h.isFeasibleSideMarkPair_cellMarkCount hg hn i)
  exact isFeasibleSideMarkPair29_iff.mpr ⟨hf.1, h.cellSideCount_le_twentyNine i, hf.2.1, hf.2.2⟩

/-- Any non-boundary cell `i ∉ boundaryCells z r` receives zero boundary marks. -/
theorem IsUnitSquareDiskPacking.cellMarkCount_eq_zero_of_notMem_boundaryCells
    (h : IsUnitSquareDiskPacking z r) (hg : IsGenericClippedPowerDiagram z r) (hn : 1 ≤ n)
    {i : Fin n} (hi : i ∉ boundaryCells z r) :
    h.cellMarkCount hg hn i = 0 := by
  rw [h.cellMarkCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro j hj; apply hi; rw [mem_boundaryCells_iff]
  refine ⟨h.cellPolygon i j, h.cellPolygon_mem_clippedPowerCell i j, ?_⟩
  rw [frontier_unitCoordSquare_eq]
  rcases (h.mem_markedPolygonVertices_iff hg hn).mp hj with ⟨c, hjc⟩ | ⟨x, hjx, _⟩
  · exact mem_union_left _ (mem_iUnion.mpr ⟨c, mem_singleton_iff.mpr hjc⟩)
  · obtain ⟨⟨w, hxw⟩, _⟩ := mem_boundaryTransitionSet_iff.mp x.2
    exact mem_union_right _ (mem_iUnion.mpr ⟨w, hjx ▸ hxw⟩)

/-- Across all $n$ cells, the marked boundary vertex counts sum to $4 + T$. -/
theorem IsUnitSquareDiskPacking.sum_cellMarkCount_eq
    (h : IsUnitSquareDiskPacking z r) (hg : IsGenericClippedPowerDiagram z r) (hn : 1 ≤ n) :
    ∑ i : Fin n, h.cellMarkCount hg hn i = 4 + transitionCount z r := by
  classical
  have : Fintype (boundaryTransitionSet z r) := hg.finite_boundaryTransitionSet.fintype
  let M : Finset (Σ i : Fin n, Fin (h.cellSideCount i)) :=
    Finset.univ.sigma fun i ↦ h.markedPolygonVertices hg hn i
  let Φ : Fin 4 ⊕ boundaryTransitionSet z r → Σ i : Fin n, Fin (h.cellSideCount i) :=
    Sum.elim (fun c ↦ ⟨hg.cornerOwner hn c, (h.existsUnique_corner_vertex hg hn c).choose⟩)
      (fun x ↦ ⟨h.transitionMarkedOwner hg x, (transitionMarkedOwner_spec h hg x).choose⟩)
  let pt : (Σ i : Fin n, Fin (h.cellSideCount i)) → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ h.cellPolygon p.1 p.2
  have hpt_Φ : ∀ s, pt (Φ s) = Sum.elim unitSquareCorner Subtype.val s := by
    rintro (c | x)
    · exact (h.existsUnique_corner_vertex hg hn c).choose_spec.1.1
    · exact (transitionMarkedOwner_spec h hg x).choose_spec.1
  have hΦ_inj : Function.Injective Φ := by
    refine Function.Injective.of_comp (f := pt) fun s₁ s₂ heq ↦ ?_
    dsimp only [Function.comp_apply] at heq; rw [hpt_Φ, hpt_Φ] at heq
    rcases s₁ with c₁ | x₁ <;> rcases s₂ with c₂ | x₂ <;>
      dsimp only [Sum.elim_inl, Sum.elim_inr] at heq
    · exact congrArg Sum.inl (injective_unitSquareCorner heq)
    · obtain ⟨⟨w, hxw⟩, _⟩ := mem_boundaryTransitionSet_iff.mp x₂.2
      exact (unitSquareCorner_notMem_openSquareSide c₁ w (heq ▸ hxw)).elim
    · obtain ⟨⟨w, hxw⟩, _⟩ := mem_boundaryTransitionSet_iff.mp x₁.2
      exact (unitSquareCorner_notMem_openSquareSide c₂ w (heq.symm ▸ hxw)).elim
    · exact congrArg Sum.inr (Subtype.ext heq)
  have hM_eq : M = Finset.univ.image Φ := by
    ext ⟨i, j⟩
    simp only [M, Finset.mem_sigma, Finset.mem_univ, true_and,
      h.mem_markedPolygonVertices_iff hg hn, Finset.mem_image]
    refine ⟨?_, ?_⟩
    · rintro (⟨c, hjc⟩ | ⟨x, hjx, hown⟩)
      · obtain rfl := (h.corner_vertex_normals_and_angle hg hn hjc).1
        have hj_eq : j = (h.existsUnique_corner_vertex hg hn c).choose :=
          h.injective_cellPolygon _
            (hjc.trans (h.existsUnique_corner_vertex hg hn c).choose_spec.1.1.symm)
        exact ⟨Sum.inl c, hj_eq ▸ rfl⟩
      · subst hown
        have hj_eq : j = (transitionMarkedOwner_spec h hg x).choose :=
          h.injective_cellPolygon _
            (hjx.trans (transitionMarkedOwner_spec h hg x).choose_spec.1.symm)
        exact ⟨Sum.inr x, hj_eq ▸ rfl⟩
    · rintro ⟨c | x, heq⟩ <;> cases heq
      · exact Or.inl ⟨c, (h.existsUnique_corner_vertex hg hn c).choose_spec.1.1⟩
      · exact Or.inr ⟨x, (transitionMarkedOwner_spec h hg x).choose_spec.1, rfl⟩
  have htr_card : Fintype.card (boundaryTransitionSet z r) = transitionCount z r := by
    rw [transitionCount_def, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  calc
    ∑ i : Fin n, h.cellMarkCount hg hn i = M.card := by
      simp_rw [h.cellMarkCount_def]; exact (Finset.card_sigma _ _).symm
    _ = (Finset.univ.image Φ).card := congrArg Finset.card hM_eq
    _ = (Finset.univ : Finset (Fin 4 ⊕ boundaryTransitionSet z r)).card :=
      Finset.card_image_of_injective _ hΦ_inj
    _ = 4 + transitionCount z r := by
      rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, htr_card]

private lemma sq_radius_le_volume_mul_markedRecipCost
    (h : IsUnitSquareDiskPacking z r) (hg : IsGenericClippedPowerDiagram z r) (hn : 1 ≤ n)
    (i : Fin n) :
    (r i) ^ 2 ≤ volume.real (clippedPowerCell z r i) *
      markedRecipCost (h.cellMarkCount hg hn i) (h.cellSideCount i) := by
  have hb := sq_le_volume_real_hull_mul_markedRecipCost (h.isStrictlyPosConvex_cellPolygon i)
    (h.radius_pos i) (by rw [h.hull_cellPolygon]; exact h.closedBall_subset_clippedPowerCell i)
    (h.markedPolygonVertices hg hn i)
    fun _ hj ↦ h.pi_div_two_le_exteriorAngle_of_mem_markedPolygonVertices hg hn i hj
  rwa [h.hull_cellPolygon, ← h.cellMarkCount_def] at hb

/-- **Master Cauchy--Schwarz inequality**: for any generic clipped power diagram of $n \ge 1$
positive-radius disks in $[0, 1]^2$, $S(\mathcal{D})^2 \le \sum_{i = 1}^n q_{k_i}(m_i)$. -/
theorem IsUnitSquareDiskPacking.sq_radiiSum_le_sum_markedRecipCost
    (h : IsUnitSquareDiskPacking z r) (hg : IsGenericClippedPowerDiagram z r) (hn : 1 ≤ n) :
    (radiiSum r) ^ 2 ≤
      ∑ i : Fin n, markedRecipCost (h.cellMarkCount hg hn i) (h.cellSideCount i) := by
  have hcs := sq_sum_le_sum_mul_sum_of_sq_le_mul Finset.univ (fun i _ ↦ h.radius_nonneg i)
    (fun i _ ↦ (h.volume_real_clippedPowerCell_pos i).le)
    (fun i _ ↦ (markedRecipCost_pos (h.isFeasibleSideMarkPair_cellMarkCount hg hn i)).le)
    fun i _ ↦ sq_radius_le_volume_mul_markedRecipCost h hg hn i
  rwa [← radiiSum_def, h.sum_volume_real_clippedPowerCell hn, one_mul] at hcs

end BoundaryAngleMarking

/-! ### Section 2: Four-Transition Branch ($T = 4$) -/

section FourTransitionsBranch

/-- **Squared four-transition upper bound**: for a generic 26-disk packing whose four square
corners have distinct owners and $T = 4$, $S(\mathcal{D})^2 \le U^2$. -/
theorem IsUnitSquareDiskPacking.sq_radiiSum_le_upperBound26Sq_of_transitionCount_eq_four
    {z : Fin 26 → EuclideanSpace ℝ (Fin 2)} {r : Fin 26 → ℝ}
    (h : IsUnitSquareDiskPacking z r) (hg : IsGenericClippedPowerDiagram z r)
    (hinj : Function.Injective (hg.cornerOwner (by omega))) (hT4 : transitionCount z r = 4) :
    (radiiSum r) ^ 2 ≤ upperBound26Sq := by
  classical
  have hn : 1 ≤ 26 := by omega
  let ic : Fin 4 → Fin 26 := hg.cornerOwner hn
  obtain ⟨_, s, hs_dom, hs_loc, hs_sum⟩ := h.exists_fourTransition_corner_angles hg hn hinj hT4
  let C : Finset (Fin 26) := Finset.univ.image ic
  let U : Finset (Fin 26) := Cᶜ
  have hC_card : C.card = 4 := by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hU_card : Fintype.card U = 22 := by
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hC_card]
  let eU : Fin 22 ≃ U := (Fintype.equivFinOfCardEq hU_card).symm
  let φFun : Fin 4 ⊕ Fin 22 → Fin 26 := Sum.elim ic (fun j ↦ (eU j).1)
  have hφ_inj : Function.Injective φFun := by
    rintro (c₁ | j₁) (c₂ | j₂) heq <;> dsimp only [φFun, Sum.elim_inl, Sum.elim_inr] at heq
    · exact congrArg Sum.inl (hinj heq)
    · exact ((Finset.mem_compl.mp (eU j₂).2)
        (heq ▸ Finset.mem_image_of_mem ic (Finset.mem_univ c₁))).elim
    · exact ((Finset.mem_compl.mp (eU j₁).2)
        (heq.symm ▸ Finset.mem_image_of_mem ic (Finset.mem_univ c₂))).elim
    · exact congrArg Sum.inr (eU.injective (Subtype.ext heq))
  let φ : Fin 4 ⊕ Fin 22 ≃ Fin 26 :=
    Equiv.ofBijective φFun ((Fintype.bijective_iff_injective_and_card φFun).mpr ⟨hφ_inj, by decide⟩)
  let qSum : Fin 4 ⊕ Fin 22 → ℝ :=
    Sum.elim (fun c ↦ cornerMaxRecipCost (h.cellSideCount (ic c)) (s c))
      (fun j ↦ regularRecipCost (h.cellSideCount (eU j).1))
  have hcs := sq_sum_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun x ↦ r (φ x)) (a := fun x ↦ volume.real (clippedPowerCell z r (φ x))) (q := qSum)
    (fun x _ ↦ h.radius_nonneg (φ x)) (fun x _ ↦ (h.volume_real_clippedPowerCell_pos (φ x)).le)
    (by rintro (c | j) _
        · exact cornerMaxRecipCost_nonneg _ _
        · exact (regularRecipCost_pos (h.three_le_cellSideCount _)).le)
    (by rintro (c | j) _
        · exact hs_loc c
        · have hb := sq_le_volume_real_hull_mul_markedRecipCost
            (h.isStrictlyPosConvex_cellPolygon (eU j).1) (h.radius_pos _)
            (by rw [h.hull_cellPolygon]; exact h.closedBall_subset_clippedPowerCell _) ∅ (by simp)
          dsimp only [φ, φFun, qSum, Equiv.ofBijective_apply, Sum.elim_inr]
          simpa [h.hull_cellPolygon] using hb)
  rw [Equiv.sum_comp φ r, ← radiiSum_def,
    Equiv.sum_comp φ (fun i ↦ volume.real (clippedPowerCell z r i)),
    h.sum_volume_real_clippedPowerCell hn, one_mul, Fintype.sum_sum_type] at hcs
  set R : ℕ := ∑ c : Fin 4, min (h.cellSideCount (ic c)) 6
  have hm_c : ∀ c : Fin 4, 3 ≤ h.cellSideCount (ic c) := fun c ↦ h.three_le_cellSideCount (ic c)
  have hR_bounds : 12 ≤ R ∧ R ≤ 24 := by
    dsimp [R]; rw [Fin.sum_univ_four]
    have h0 := hm_c 0; have h1 := hm_c 1; have h2 := hm_c 2; have h3 := hm_c 3; omega
  have hR_le_c : R ≤ ∑ c : Fin 4, h.cellSideCount (ic c) :=
    Finset.sum_le_sum fun c _ ↦ Nat.min_le_left _ _
  have hsum_sides :
      (∑ c : Fin 4, h.cellSideCount (ic c)) + (∑ j : Fin 22, h.cellSideCount (eU j).1) = 150 := by
    have heq := Equiv.sum_comp φ (fun i ↦ h.cellSideCount i)
    rw [Fintype.sum_sum_type, ← h.totalSideCount_def, h.totalSideCount_twentySix_eq hg, hT4] at heq
    exact heq
  have hsum22 : ∑ j : Fin 22, h.cellSideCount (eU j).1 ≤ 150 - R := by omega
  have hcorner_le := sum_cornerMaxRecipCost_le_of_sum_eq_four_pi hm_c hs_dom hs_sum
  rw [← Nat.cast_sum] at hcorner_le
  have hord_le := sum_regularRecipCost_twentyTwo_le_ordinaryBalancedBound hR_bounds.1 hR_bounds.2
    (fun j ↦ h.three_le_cellSideCount (eU j).1) hsum22
  have hbal := fourTransition_balanced_le_upperBound26Sq hR_bounds.1 hR_bounds.2
  dsimp [qSum] at hcs; linarith

/-- **Four-transition upper bound**: for a generic 26-disk packing whose four square corners have
distinct owners and $T = 4$, $S(\mathcal{D}) \le U$. -/
theorem IsUnitSquareDiskPacking.radiiSum_le_upperBound26_of_transitionCount_eq_four
    {z : Fin 26 → EuclideanSpace ℝ (Fin 2)} {r : Fin 26 → ℝ}
    (h : IsUnitSquareDiskPacking z r) (hg : IsGenericClippedPowerDiagram z r)
    (hinj : Function.Injective (hg.cornerOwner (by omega))) (hT4 : transitionCount z r = 4) :
    radiiSum r ≤ upperBound26 := by
  rw [upperBound26_def]
  exact Real.le_sqrt_of_sq_le
    (h.sq_radiiSum_le_upperBound26Sq_of_transitionCount_eq_four hg hinj hT4)

end FourTransitionsBranch

/-! ### Section 3: Five-Transition Branch ($T = 5$) -/

section FiveTransitionsBranch

private lemma incident_transition_subset_range_cellPolygon {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) (hg : IsGenericClippedPowerDiagram z r) (i : Fin n) :
    {x ∈ boundaryTransitionSet z r | x ∈ clippedPowerCell z r i} ⊆
      Set.range (h.cellPolygon i) := by
  rintro x ⟨hx_tr, hxi⟩
  obtain ⟨_, a, b, ja, jb, _, _, hown, ⟨hja, _⟩, ⟨hjb, _⟩, _⟩ :=
    h.transition_owners_and_angles hg hx_tr
  rcases (hown ▸ hxi : i ∈ ({a, b} : Set (Fin n))) with rfl | rfl
  · exact ⟨ja, hja⟩
  · exact ⟨jb, hjb⟩

/-- **Exclusion of four-mark cells at $T = 5$**: if the four square corners have distinct owners
and $T = 5$, then no cell receives four boundary marks. -/
theorem IsUnitSquareDiskPacking.cellMarkCount_ne_four_of_transitionCount_eq_five
    {n : ℕ} {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) (hg : IsGenericClippedPowerDiagram z r) (hn : 1 ≤ n)
    (hinj : Function.Injective (hg.cornerOwner hn)) (hT5 : transitionCount z r = 5) (i : Fin n) :
    h.cellMarkCount hg hn i ≠ 4 := by
  classical
  intro hk4
  have hfeas := isFeasibleSideMarkPair_iff.mp (h.isFeasibleSideMarkPair_cellMarkCount hg hn i)
  have hm4 : h.cellSideCount i = 4 := hfeas.2.2 hk4
  have hM_univ : h.markedPolygonVertices hg hn i = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [← h.cellMarkCount_def, hk4, Fintype.card_fin, hm4])
  set inc : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x ∈ boundaryTransitionSet z r | x ∈ clippedPowerCell z r i}
  have hinc_fin : inc.Finite := hg.finite_boundaryTransitionSet.subset fun _ hx ↦ hx.1
  by_cases hcorner : ∃ c : Fin 4, hg.cornerOwner hn c = i
  · obtain ⟨c₀, rfl⟩ := hcorner; set i₀ := hg.cornerOwner hn c₀
    obtain ⟨jc, ⟨hjc, _⟩, _⟩ := h.existsUnique_corner_vertex hg hn c₀
    let E : Finset (Fin (h.cellSideCount i₀)) := Finset.univ.erase jc
    have hE_card : E.card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ jc), Finset.card_fin, hm4]
    have hE_to_inc : (h.cellPolygon i₀) '' (E : Set _) ⊆ inc := by
      rintro _ ⟨j, hjE, rfl⟩
      have hj_ne : j ≠ jc := (Finset.mem_erase.mp hjE).1
      have hj_mem : j ∈ h.markedPolygonVertices hg hn i₀ := hM_univ.symm ▸ Finset.mem_univ j
      rcases (h.mem_markedPolygonVertices_iff hg hn).mp hj_mem with ⟨c, hjc'⟩ | ⟨x, hjx, _⟩
      · have hcc : c = c₀ := hinj (h.corner_vertex_normals_and_angle hg hn hjc').1.symm
        subst hcc; exact (hj_ne (h.injective_cellPolygon i₀ (hjc'.trans hjc.symm))).elim
      · exact ⟨hjx ▸ x.2, h.cellPolygon_mem_clippedPowerCell i₀ j⟩
    have h3_le : 3 ≤ inc.ncard := by
      have hle := Set.ncard_le_ncard hE_to_inc hinc_fin
      rwa [Set.ncard_image_of_injective _ (h.injective_cellPolygon i₀), Set.ncard_coe_finset,
        hE_card] at hle
    have h4_le : 4 ≤ inc.ncard := by
      have hev := hg.ncard_incident_transitions_eq_two_mul_cellRunCount hn i₀
      change inc.ncard = 2 * hg.cellRunCount hn i₀ at hev; omega
    have hinc_to_E : inc ⊆ (h.cellPolygon i₀) '' (E : Set _) := by
      intro x hx
      obtain ⟨j, hjx⟩ := incident_transition_subset_range_cellPolygon h hg i₀ hx
      refine ⟨j, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun hj_eq ↦ ?_, Finset.mem_univ j⟩), hjx⟩
      obtain ⟨⟨w, hxw⟩, _⟩ := mem_boundaryTransitionSet_iff.mp hx.1
      exact unitSquareCorner_notMem_openSquareSide c₀ w (hjc ▸ hj_eq ▸ hjx ▸ hxw)
    have hle_3 : inc.ncard ≤ 3 := by
      have hle := Set.ncard_le_ncard hinc_to_E ((E.finite_toSet).image _)
      rwa [Set.ncard_image_of_injective _ (h.injective_cellPolygon i₀), Set.ncard_coe_finset,
        hE_card] at hle
    omega
  · have huniv_to_inc : Set.range (h.cellPolygon i) ⊆ inc := by
      rintro _ ⟨j, rfl⟩
      have hj_mem : j ∈ h.markedPolygonVertices hg hn i := hM_univ.symm ▸ Finset.mem_univ j
      rcases (h.mem_markedPolygonVertices_iff hg hn).mp hj_mem with ⟨c, hjc⟩ | ⟨x, hjx, _⟩
      · exact (hcorner ⟨c, (h.corner_vertex_normals_and_angle hg hn hjc).1.symm⟩).elim
      · exact ⟨hjx ▸ x.2, h.cellPolygon_mem_clippedPowerCell i j⟩
    have h4_le : 4 ≤ inc.ncard := by
      have hle := Set.ncard_le_ncard huniv_to_inc hinc_fin
      rwa [Set.ncard_range_of_injective (h.injective_cellPolygon i), Nat.card_fin, hm4] at hle
    have hrun_i : 2 ≤ hg.cellRunCount hn i := by
      have heq := hg.ncard_incident_transitions_eq_two_mul_cellRunCount hn i
      change inc.ncard = 2 * hg.cellRunCount hn i at heq; omega
    let C : Finset (Fin n) := Finset.univ.image (hg.cornerOwner hn)
    have hi_notMem : i ∉ C := fun hiC ↦ by
      obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hiC; exact hcorner ⟨c, hc⟩
    have hC_ge : 4 ≤ ∑ j ∈ C, hg.cellRunCount hn j := by
      calc
        4 = C.card := by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
        _ = ∑ _j ∈ C, 1 := by simp
        _ ≤ ∑ j ∈ C, hg.cellRunCount hn j := Finset.sum_le_sum fun j hj ↦ by
          obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hj
          exact hg.one_le_cellRunCount_of_cornerOwner hn (by omega) c
    have h6_le : 6 ≤ ∑ j ∈ insert i C, hg.cellRunCount hn j := by
      rw [Finset.sum_insert hi_notMem]; omega
    have hle_5 : ∑ j ∈ insert i C, hg.cellRunCount hn j ≤ 5 := by
      calc
        ∑ j ∈ insert i C, hg.cellRunCount hn j ≤ ∑ j : Fin n, hg.cellRunCount hn j :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        _ = transitionCount z r := hg.sum_cellRunCount_eq_transitionCount hn
        _ = 5 := hT5
    omega

/-- When the four square corners have distinct owners and $T = 5$, every cell has at most three
boundary marks ($k_i \le 3$). -/
theorem IsUnitSquareDiskPacking.cellMarkCount_le_three_of_transitionCount_eq_five
    {n : ℕ} {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) (hg : IsGenericClippedPowerDiagram z r) (hn : 1 ≤ n)
    (hinj : Function.Injective (hg.cornerOwner hn)) (hT5 : transitionCount z r = 5) (i : Fin n) :
    h.cellMarkCount hg hn i ≤ 3 := by
  have hle4 : h.cellMarkCount hg hn i ≤ 4 :=
    ((isFeasibleSideMarkPair_iff.mp (h.isFeasibleSideMarkPair_cellMarkCount hg hn i)).2.1).trans
      (min_le_left 4 _)
  have hne4 := h.cellMarkCount_ne_four_of_transitionCount_eq_five hg hn hinj hT5 i; omega

private lemma sum_fivePlane_eq_fiveTransitionCap
    {z : Fin 26 → EuclideanSpace ℝ (Fin 2)} {r : Fin 26 → ℝ}
    (h : IsUnitSquareDiskPacking z r) (hg : IsGenericClippedPowerDiagram z r)
    (hT5 : transitionCount z r = 5) :
    ∑ i : Fin 26, (fivePlaneA5 + fivePlaneB5 * (h.cellSideCount i : ℝ) +
      fivePlaneC5 * (h.cellMarkCount hg (by omega) i : ℝ)) = fiveTransitionCap := by
  have hm_sum : ∑ i : Fin 26, (h.cellSideCount i : ℝ) = 149 := by
    rw [← Nat.cast_sum, ← h.totalSideCount_def, h.totalSideCount_twentySix_eq hg, hT5]; norm_num
  have hk_sum : ∑ i : Fin 26, (h.cellMarkCount hg (by omega) i : ℝ) = 9 := by
    rw [← Nat.cast_sum, h.sum_cellMarkCount_eq hg (by omega), hT5]; norm_num
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, hm_sum, hk_sum, fiveTransitionCap_def]; ring

/-- **Five-transition affine cap**: for a generic 26-disk packing with distinct corner owners and
$T = 5$, $\sum_{i = 1}^{26} q_{k_i}(m_i) \le V_5$. -/
theorem IsUnitSquareDiskPacking.sum_markedRecipCost_le_fiveTransitionCap
    {z : Fin 26 → EuclideanSpace ℝ (Fin 2)} {r : Fin 26 → ℝ}
    (h : IsUnitSquareDiskPacking z r) (hg : IsGenericClippedPowerDiagram z r)
    (hinj : Function.Injective (hg.cornerOwner (by omega))) (hT5 : transitionCount z r = 5) :
    ∑ i : Fin 26, markedRecipCost (h.cellMarkCount hg (by omega) i) (h.cellSideCount i) ≤
      fiveTransitionCap := by
  rw [← sum_fivePlane_eq_fiveTransitionCap h hg hT5]
  exact Finset.sum_le_sum fun i _ ↦ markedRecipCost_le_fivePlane (h.three_le_cellSideCount i)
    (h.cellMarkCount_le_three_of_transitionCount_eq_five hg (by omega) hinj hT5 i)

/-- **Five-transition slack-improved squared bound**: for a generic 26-disk packing with distinct
corner owners and $T = 5$, $S(\mathcal{D})^2 \le V_5 - \delta_*$. -/
theorem IsUnitSquareDiskPacking.sq_radiiSum_le_fiveTransitionCap_sub_deltaStar
    {z : Fin 26 → EuclideanSpace ℝ (Fin 2)} {r : Fin 26 → ℝ}
    (h : IsUnitSquareDiskPacking z r) (hg : IsGenericClippedPowerDiagram z r)
    (hinj : Function.Injective (hg.cornerOwner (by omega))) (hT5 : transitionCount z r = 5) :
    (radiiSum r) ^ 2 ≤ fiveTransitionCap - fivePlaneDeltaStar := by
  classical
  have hn : 1 ≤ 26 := by omega
  let slack : Fin 26 → ℝ := fun i ↦ fivePlaneA5 + fivePlaneB5 * (h.cellSideCount i : ℝ) +
    fivePlaneC5 * (h.cellMarkCount hg hn i : ℝ) -
    markedRecipCost (h.cellMarkCount hg hn i) (h.cellSideCount i)
  have hslack_nn : ∀ i : Fin 26, 0 ≤ slack i := fun i ↦ sub_nonneg.mpr <|
    markedRecipCost_le_fivePlane (h.three_le_cellSideCount i)
      (h.cellMarkCount_le_three_of_transitionCount_eq_five hg hn hinj hT5 i)
  have htot : (∑ i : Fin 26, markedRecipCost (h.cellMarkCount hg hn i) (h.cellSideCount i)) +
      ∑ i : Fin 26, slack i = fiveTransitionCap := by
    dsimp [slack]
    rw [Finset.sum_sub_distrib, add_sub_cancel, sum_fivePlane_eq_fiveTransitionCap h hg hT5]
  have hcs := h.sq_radiiSum_le_sum_markedRecipCost hg hn
  suffices hsave : fivePlaneDeltaStar ≤ ∑ i : Fin 26, slack i by linarith
  by_cases htight : ∀ i : Fin 26, 1 ≤ h.cellMarkCount hg hn i →
      (h.cellSideCount i = 5 ∧ h.cellMarkCount hg hn i = 1) ∨
        (h.cellSideCount i = 5 ∧ h.cellMarkCount hg hn i = 2)
  · let P : Finset (Fin 26) := Finset.univ.filter fun i : Fin 26 ↦ 1 ≤ h.cellMarkCount hg hn i
    have hP_sub : P ⊆ boundaryCells z r := fun i hi ↦ by_contra fun hnot ↦ by
      have hk0 := h.cellMarkCount_eq_zero_of_notMem_boundaryCells hg hn hnot
      have hk1 := (Finset.mem_filter.mp hi).2; omega
    have hP_le5 : P.card ≤ 5 := (Finset.card_le_card hP_sub).trans
      ((h.card_boundaryCells_le_transitionCount hg (by omega)).trans_eq hT5)
    have hPc_zero : ∀ i ∈ Pᶜ, h.cellMarkCount hg hn i = 0 := fun i hi ↦ by
      have hnot : ¬ 1 ≤ h.cellMarkCount hg hn i := by simpa [P] using Finset.mem_compl.mp hi
      omega
    have h9 : 9 = ∑ i ∈ P, h.cellMarkCount hg hn i := by
      have hsum9 : ∑ i : Fin 26, h.cellMarkCount hg hn i = 9 := by
        rw [h.sum_cellMarkCount_eq hg hn, hT5]
      have hsplit := Finset.sum_add_sum_compl P (fun i ↦ h.cellMarkCount hg hn i)
      rw [Finset.sum_eq_zero hPc_zero, add_zero, hsum9] at hsplit; exact hsplit.symm
    have hP_marks_le : ∑ i ∈ P, h.cellMarkCount hg hn i ≤ P.card * 2 := by
      calc
        ∑ i ∈ P, h.cellMarkCount hg hn i ≤ ∑ _i ∈ P, 2 := Finset.sum_le_sum fun i hi ↦ by
          rcases htight i (Finset.mem_filter.mp hi).2 with ⟨_, hk⟩ | ⟨_, hk⟩ <;> omega
        _ = P.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
    have hP_card : P.card = 5 := by omega
    have hPc_card : Pᶜ.card = 21 := by rw [Finset.card_compl, Fintype.card_fin, hP_card]
    have hP_sides : ∑ i ∈ P, h.cellSideCount i = 25 := by
      have h5 : ∀ i ∈ P, h.cellSideCount i = 5 := fun i hi ↦ by
        rcases htight i (Finset.mem_filter.mp hi).2 with ⟨hm, _⟩ | ⟨hm, _⟩ <;> exact hm
      rw [Finset.sum_congr rfl h5, Finset.sum_const, hP_card, smul_eq_mul]
    have hPc_sides : ∑ i ∈ Pᶜ, h.cellSideCount i = 124 := by
      have hsplit := Finset.sum_add_sum_compl P (fun i ↦ h.cellSideCount i)
      rw [hP_sides, ← h.totalSideCount_def, h.totalSideCount_twentySix_eq hg, hT5] at hsplit; omega
    have hPc_save : 2 * fivePlaneDeltaZero ≤ ∑ i ∈ Pᶜ, slack i := by
      have hsum_le :
          ∑ i ∈ Pᶜ, fivePlaneDeltaZero * (6 - (h.cellSideCount i : ℝ)) ≤ ∑ i ∈ Pᶜ, slack i :=
        Finset.sum_le_sum fun i hi ↦ by
          dsimp [slack]; rw [hPc_zero i hi, Nat.cast_zero, mul_zero, add_zero, markedRecipCost_zero]
          exact fivePlane_unmarked_saving (h.three_le_cellSideCount i)
      have hlhs : ∑ i ∈ Pᶜ, fivePlaneDeltaZero * (6 - (h.cellSideCount i : ℝ)) =
          2 * fivePlaneDeltaZero := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, hPc_card, nsmul_eq_mul,
          ← Nat.cast_sum, hPc_sides]; norm_num; ring
      linarith
    have hsub_tot : ∑ i ∈ Pᶜ, slack i ≤ ∑ i : Fin 26, slack i :=
      Finset.sum_le_univ_sum_of_nonneg hslack_nn
    linarith [fivePlaneDeltaStar_lt_two_mul_deltaZero]
  · obtain ⟨i₀, hi₀⟩ := not_forall.mp htight
    rw [not_imp, not_or] at hi₀; obtain ⟨hk1, h51, h52⟩ := hi₀
    have hslack_i₀ : fivePlaneDeltaStar ≤ slack i₀ :=
      fivePlane_marked_slack_ge_deltaStar (h.three_le_cellSideCount i₀) hk1
        (h.cellMarkCount_le_three_of_transitionCount_eq_five hg hn hinj hT5 i₀) h51 h52
    exact hslack_i₀.trans (Finset.single_le_sum (fun i _ ↦ hslack_nn i) (Finset.mem_univ i₀))

/-- **Strict five-transition squared bound**: for a generic 26-disk packing with distinct corner
owners and $T = 5$, $S(\mathcal{D})^2 < 7.380565$ and $S(\mathcal{D})^2 < U^2$. -/
theorem IsUnitSquareDiskPacking.sq_radiiSum_lt_of_transitionCount_eq_five
    {z : Fin 26 → EuclideanSpace ℝ (Fin 2)} {r : Fin 26 → ℝ}
    (h : IsUnitSquareDiskPacking z r) (hg : IsGenericClippedPowerDiagram z r)
    (hinj : Function.Injective (hg.cornerOwner (by omega))) (hT5 : transitionCount z r = 5) :
    (radiiSum r) ^ 2 < 7380565 / 10 ^ 6 ∧ (radiiSum r) ^ 2 < upperBound26Sq := by
  have hlt := (h.sq_radiiSum_le_fiveTransitionCap_sub_deltaStar hg hinj hT5).trans_lt
    fiveTransitionCap_sub_deltaStar_lt
  exact ⟨hlt, by linarith [upperBound26Sq_mem_Ioo.1]⟩

/-- **Strict five-transition upper bound**: for a generic 26-disk packing with distinct corner
owners and $T = 5$, $S(\mathcal{D}) < U$. -/
theorem IsUnitSquareDiskPacking.radiiSum_lt_upperBound26_of_transitionCount_eq_five
    {z : Fin 26 → EuclideanSpace ℝ (Fin 2)} {r : Fin 26 → ℝ}
    (h : IsUnitSquareDiskPacking z r) (hg : IsGenericClippedPowerDiagram z r)
    (hinj : Function.Injective (hg.cornerOwner (by omega))) (hT5 : transitionCount z r = 5) :
    radiiSum r < upperBound26 := by
  have hsq := (h.sq_radiiSum_lt_of_transitionCount_eq_five hg hinj hT5).2
  rw [← sq_upperBound26] at hsq; nlinarith [h.radiiSum_nonneg, upperBound26_pos]

end FiveTransitionsBranch

/-! ### Section 4: Six-or-More-Transitions Branch ($T \ge 6$) -/

section SixOrMoreTransitionsBranch

/-- **Affine supporting-plane bound in $T$**: for any generic 26-disk packing in $[0, 1]^2$,
$S(\mathcal{D})^2 \le 26 A + (154 - T) B + (4 + T) C$. -/
theorem IsUnitSquareDiskPacking.sq_radiiSum_le_oldPlane_affine
    {z : Fin 26 → EuclideanSpace ℝ (Fin 2)} {r : Fin 26 → ℝ}
    (h : IsUnitSquareDiskPacking z r) (hg : IsGenericClippedPowerDiagram z r) :
    (radiiSum r) ^ 2 ≤ 26 * oldPlaneA + (154 - (transitionCount z r : ℝ)) * oldPlaneB +
      (4 + (transitionCount z r : ℝ)) * oldPlaneC := by
  have hn : 1 ≤ 26 := by omega
  have hT_le : transitionCount z r ≤ 154 := (h.transitionCount_twentySix_le hg).trans (by omega)
  have hm_sum : ∑ i : Fin 26, (h.cellSideCount i : ℝ) = 154 - (transitionCount z r : ℝ) := by
    rw [← Nat.cast_sum, ← h.totalSideCount_def, h.totalSideCount_twentySix_eq hg,
      Nat.cast_sub hT_le, Nat.cast_ofNat]
  have hk_sum : ∑ i : Fin 26, (h.cellMarkCount hg hn i : ℝ) = 4 + (transitionCount z r : ℝ) := by
    rw [← Nat.cast_sum, h.sum_cellMarkCount_eq hg hn, Nat.cast_add, Nat.cast_ofNat]
  have hsum_le : ∑ i : Fin 26, markedRecipCost (h.cellMarkCount hg hn i) (h.cellSideCount i) ≤
      ∑ i : Fin 26, (oldPlaneA + oldPlaneB * (h.cellSideCount i : ℝ) +
        oldPlaneC * (h.cellMarkCount hg hn i : ℝ)) :=
    Finset.sum_le_sum fun i _ ↦
      markedRecipCost_le_oldPlane (h.isFeasibleSideMarkPair_cellMarkCount hg hn i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, hm_sum, hk_sum, Nat.cast_ofNat] at hsum_le
  have hrhs : 26 * oldPlaneA + oldPlaneB * (154 - (transitionCount z r : ℝ)) +
      oldPlaneC * (4 + (transitionCount z r : ℝ)) =
      26 * oldPlaneA + (154 - (transitionCount z r : ℝ)) * oldPlaneB +
        (4 + (transitionCount z r : ℝ)) * oldPlaneC := by ring
  linarith [h.sq_radiiSum_le_sum_markedRecipCost hg hn]

/-- **Six-or-more-transitions affine cap**: for any generic 26-disk packing with $T \ge 6$,
$S(\mathcal{D})^2 \le 26 A + 148 B + 10 C$. -/
theorem IsUnitSquareDiskPacking.sq_radiiSum_le_sixTransition_of_six_le
    {z : Fin 26 → EuclideanSpace ℝ (Fin 2)} {r : Fin 26 → ℝ}
    (h : IsUnitSquareDiskPacking z r) (hg : IsGenericClippedPowerDiagram z r)
    (hT6 : 6 ≤ transitionCount z r) :
    (radiiSum r) ^ 2 ≤ 26 * oldPlaneA + 148 * oldPlaneB + 10 * oldPlaneC := by
  have haff := h.sq_radiiSum_le_oldPlane_affine hg
  have hT_r : (6 : ℝ) ≤ (transitionCount z r : ℝ) := by exact_mod_cast hT6
  nlinarith [oldPlaneB_pos, oldPlaneC_neg]

/-- **Strict six-or-more-transitions squared bound**: for any generic 26-disk packing with
$T \ge 6$, $S(\mathcal{D})^2 < 7.368670$ and $S(\mathcal{D})^2 < U^2$. -/
theorem IsUnitSquareDiskPacking.sq_radiiSum_lt_of_six_le_transitionCount
    {z : Fin 26 → EuclideanSpace ℝ (Fin 2)} {r : Fin 26 → ℝ}
    (h : IsUnitSquareDiskPacking z r) (hg : IsGenericClippedPowerDiagram z r)
    (hT6 : 6 ≤ transitionCount z r) :
    (radiiSum r) ^ 2 < 7368670 / 10 ^ 6 ∧ (radiiSum r) ^ 2 < upperBound26Sq := by
  have hlt := (h.sq_radiiSum_le_sixTransition_of_six_le hg hT6).trans_lt sixTransitionAffine_lt
  exact ⟨hlt, by linarith [upperBound26Sq_mem_Ioo.1]⟩

/-- **Strict six-or-more-transitions upper bound**: for any generic 26-disk packing with
$T \ge 6$, $S(\mathcal{D}) < U$. -/
theorem IsUnitSquareDiskPacking.radiiSum_lt_upperBound26_of_six_le_transitionCount
    {z : Fin 26 → EuclideanSpace ℝ (Fin 2)} {r : Fin 26 → ℝ}
    (h : IsUnitSquareDiskPacking z r) (hg : IsGenericClippedPowerDiagram z r)
    (hT6 : 6 ≤ transitionCount z r) :
    radiiSum r < upperBound26 := by
  have hsq := (h.sq_radiiSum_lt_of_six_le_transitionCount hg hT6).2
  rw [← sq_upperBound26] at hsq; nlinarith [h.radiiSum_nonneg, upperBound26_pos]

end SixOrMoreTransitionsBranch

/-! ### Section 5: Generic Synthesis, Removal of Genericity, and Main Bracket -/

section GlobalUpperBound

/-- **Generic 26-disk upper bound**: every generic clipped power diagram of 26 positive-radius
disks in $[0, 1]^2$ satisfies $S(\mathcal{D}) \le U$. -/
theorem IsUnitSquareDiskPacking.radiiSum_le_upperBound26_of_generic
    {z : Fin 26 → EuclideanSpace ℝ (Fin 2)} {r : Fin 26 → ℝ}
    (h : IsUnitSquareDiskPacking z r) (hg : IsGenericClippedPowerDiagram z r) :
    radiiSum r ≤ upperBound26 := by
  have hn : 1 ≤ 26 := by omega
  by_cases hinj : Function.Injective (hg.cornerOwner hn)
  · have hT4_le := hg.four_le_transitionCount_of_injective_cornerOwner hn hinj
    rcases eq_or_lt_of_le hT4_le with h4 | hgt4
    · exact h.radiiSum_le_upperBound26_of_transitionCount_eq_four hg hinj h4.symm
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt4) with h5 | hgt5
      · exact (h.radiiSum_lt_upperBound26_of_transitionCount_eq_five hg hinj h5.symm).le
      · exact (h.radiiSum_lt_upperBound26_of_six_le_transitionCount hg
          (Nat.succ_le_of_lt hgt5)).le
  · obtain ⟨c₁, c₂, hc_eq, hne⟩ :
        ∃ c₁ c₂ : Fin 4, hg.cornerOwner hn c₁ = hg.cornerOwner hn c₂ ∧ c₁ ≠ c₂ := by
      by_contra hnot; exact hinj fun c₁ c₂ heq ↦ by_contra fun hne ↦ hnot ⟨c₁, c₂, heq, hne⟩
    exact (h.radiiSum_lt_upperBound26_of_two_corners_euler hne
      (hg.mem_clippedPowerCell_cornerOwner hn c₁)
      (hc_eq.symm ▸ hg.mem_clippedPowerCell_cornerOwner hn c₂)
      (h.three_le_transitionCount hg (by omega)) (h.totalSideCount_twentySix_eq hg)).le

/-- **Global power-diagram upper bound for $n = 26$**: every packing of 26 positive-radius closed
disks with pairwise disjoint interiors in $[0, 1]^2$ satisfies $S(\mathcal{D}) \le U$. -/
theorem IsUnitSquareDiskPacking.radiiSum_le_upperBound26
    {z : Fin 26 → EuclideanSpace ℝ (Fin 2)} {r : Fin 26 → ℝ}
    (h : IsUnitSquareDiskPacking z r) :
    radiiSum r ≤ upperBound26 := by
  obtain ⟨zSeq, rSeq, hstrict, hgen, _, hr_tendsto⟩ := h.exists_tendsto_strict_generic
  have hsum_tendsto :
      Filter.Tendsto (fun ν : ℕ ↦ radiiSum (rSeq ν)) Filter.atTop (nhds (radiiSum r)) :=
    (continuous_radiiSum 26).continuousAt.tendsto.comp hr_tendsto
  exact le_of_tendsto hsum_tendsto <| Filter.Eventually.of_forall fun ν ↦
    (hstrict ν).isUnitSquareDiskPacking.radiiSum_le_upperBound26_of_generic (hgen ν)

/-- **Supremum upper bound for $n = 26$**: $S_{26} \le U$. -/
theorem maxRadiiSum_twentySix_le_upperBound26 : maxRadiiSum 26 ≤ upperBound26 :=
  maxRadiiSum_le_iff.mpr fun _ _ h ↦ h.radiiSum_le_upperBound26

/-- Nine-decimal certified enclosure $2.716919756 < U < 2.716919757$ of `upperBound26`. -/
theorem upperBound26_mem_Ioo :
    2716919756 / 10 ^ 9 < upperBound26 ∧ upperBound26 < 2716919757 / 10 ^ 9 := by
  have hs_lo : (1732050807568 / 10 ^ 12 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1732050807568 / 10 ^ 12)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs_hi : Real.sqrt 3 < 1732050807569 / 10 ^ 12 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1732050807569 / 10 ^ 12)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hdiv_lo : 11 / (1732050807569 / 10 ^ 12 : ℝ) < 11 / Real.sqrt 3 :=
    div_lt_div_of_pos_left (by norm_num) (Real.sqrt_pos.mpr (by norm_num)) hs_hi
  have hdiv_hi : 11 / Real.sqrt 3 < 11 / (1732050807568 / 10 ^ 12 : ℝ) :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) hs_lo
  have hsq_lo : (2716919756 / 10 ^ 9 : ℝ) ^ 2 < upperBound26Sq := by
    rw [upperBound26Sq_def]; linarith
  have hsq_hi : upperBound26Sq < (2716919757 / 10 ^ 9 : ℝ) ^ 2 := by
    rw [upperBound26Sq_def]; linarith
  rw [upperBound26_def]
  exact ⟨by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2716919756 / 10 ^ 9)]
            exact Real.sqrt_lt_sqrt (by norm_num) hsq_lo,
    by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2716919757 / 10 ^ 9)]
       exact Real.sqrt_lt_sqrt upperBound26Sq_pos.le hsq_hi⟩

/-- **Certified main bracket for $S_{26}$**: $L \le S_{26} \le U$. -/
theorem lowerBound26_le_maxRadiiSum_and_le_upperBound26 :
    lowerBound26 ≤ maxRadiiSum 26 ∧ maxRadiiSum 26 ≤ upperBound26 :=
  ⟨lowerBound26_le_maxRadiiSum, maxRadiiSum_twentySix_le_upperBound26⟩

end GlobalUpperBound

end Papers.arxiv_2610_13962
