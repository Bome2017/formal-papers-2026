module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuerong Bian, Xu Xu, "Combinatorial Calabi
   flows on infinitely triangulated surfaces", arXiv:2610.25745,
   https://arxiv.org/abs/2610.25745. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_25745.Existence
public import Papers.arxiv_2610_25745.Uniqueness

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Hexagonal Planar Grid Triangulation and Non-Stationary Calabi Flow Examples

Constructs the canonical regular degree-$6$ hexagonal triangulation `gridTriangulation` of the
infinite lattice $\mathbb{Z} \times \mathbb{Z}$, proves that it satisfies
`IsInfiniteSurfaceTriangulation gridTriangulation 6`, and exhibits explicit piecewise-linear (PL)
and piecewise-hyperbolic (PH) metrics on `gridTriangulation` with strictly non-stationary
short-time combinatorial Calabi flow solutions under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_25745.gridTriUpper`, `Papers.arxiv_2610_25745.gridTriLower`,
  `Papers.arxiv_2610_25745.gridTriangulation`, `Papers.arxiv_2610_25745.gridOffset`,
  `Papers.arxiv_2610_25745.gridNeighbor`,
  `Papers.arxiv_2610_25745.isInfiniteSurfaceTriangulation_gridTriangulation`: the canonical
  degree-$6$ simplicial triangulation of $\mathbb{Z} \times \mathbb{Z}$ as an infinite
  triangulated surface without boundary.
- `Papers.arxiv_2610_25745.gridUnitMetric`,
  `Papers.arxiv_2610_25745.isPLMetric_gridUnitMetric`,
  `Papers.arxiv_2610_25745.isUniformlyNondegenerate_gridUnitMetric`,
  `Papers.arxiv_2610_25745.discreteCurvature_gridUnitMetric`: the flat equilateral Euclidean PL
  metric of side length $1$ with uniform angle bound $\pi / 3$.
- `Papers.arxiv_2610_25745.gridPerturbFactor`, `Papers.arxiv_2610_25745.gridCurvedPLMetric`,
  `Papers.arxiv_2610_25745.isPLMetric_gridCurvedPLMetric`,
  `Papers.arxiv_2610_25745.isUniformlyNondegenerate_gridCurvedPLMetric`,
  `Papers.arxiv_2610_25745.discreteCurvature_gridCurvedPLMetric_origin_pos`,
  `Papers.arxiv_2610_25745.euclidCurvatureFlowRHS_gridCurvedPLMetric_origin_neg`,
  `Papers.arxiv_2610_25745.existsUnique_nonstationary_euclidCalabiFlow_grid`: conformally
  perturbed $(\pi / 6)$-uniformly nondegenerate PL metric with strictly positive curvature at
  $(0, 0)$ and unique strictly non-stationary short-time Euclidean combinatorial Calabi flow.
- `Papers.arxiv_2610_25745.gridHyperUnitMetric`,
  `Papers.arxiv_2610_25745.isPHMetric_gridHyperUnitMetric`,
  `Papers.arxiv_2610_25745.isPHUniformlyNondegenerate_gridHyperUnitMetric`,
  `Papers.arxiv_2610_25745.hyperCurvature_gridHyperUnitMetric_pos`,
  `Papers.arxiv_2610_25745.hyperCurvatureFlowRHS_gridHyperUnitMetric_neg`,
  `Papers.arxiv_2610_25745.existsUnique_nonstationary_hyperCalabiFlow_grid`: equilateral
  hyperbolic PH metric of side length $1$ with uniform angle bound $\pi / 4$, strictly positive
  hyperbolic curvature at every vertex, and unique strictly non-stationary short-time hyperbolic
  combinatorial Calabi flow.

## Source correspondence

Instantiates the surface hypotheses and main short-time existence and uniqueness theorems
(`thm:vxste` and `thm:VCLBF_uniqueness`) of Yuerong Bian and Xu Xu, *Combinatorial Calabi Flows
on Infinitely Triangulated Surfaces* (`arXiv:2610.25745`, `arXiv:2610.25745v1`), on the canonical
infinite hexagonal lattice triangulation of $\mathbb{Z} \times \mathbb{Z}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_25745

open DiscreteConformal AbstractSimplicialComplex PreAbstractSimplicialComplex
open Filter Metric Set Topology

/-! ### 1. Hexagonal Lattice Triangulation on `ℤ × ℤ` -/

/-- Upper elementary lattice triangle `{(a, b), (a + 1, b), (a, b + 1)}` in `ℤ × ℤ`. -/
def gridTriUpper (a b : ℤ) : Finset (ℤ × ℤ) :=
  {(a, b), (a + 1, b), (a, b + 1)}

/-- Defining equality for `gridTriUpper`. -/
theorem gridTriUpper_def (a b : ℤ) :
    gridTriUpper a b = {(a, b), (a + 1, b), (a, b + 1)} := by rfl

@[simp, grind =]
theorem mem_gridTriUpper_iff {a b : ℤ} {v : ℤ × ℤ} :
    v ∈ gridTriUpper a b ↔ v = (a, b) ∨ v = (a + 1, b) ∨ v = (a, b + 1) := by
  simp [gridTriUpper_def]

/-- Lower elementary lattice triangle `{(a + 1, b + 1), (a + 1, b), (a, b + 1)}` in `ℤ × ℤ`. -/
def gridTriLower (a b : ℤ) : Finset (ℤ × ℤ) :=
  {(a + 1, b + 1), (a + 1, b), (a, b + 1)}

/-- Defining equality for `gridTriLower`. -/
theorem gridTriLower_def (a b : ℤ) :
    gridTriLower a b = {(a + 1, b + 1), (a + 1, b), (a, b + 1)} := by rfl

@[simp, grind =]
theorem mem_gridTriLower_iff {a b : ℤ} {v : ℤ × ℤ} :
    v ∈ gridTriLower a b ↔ v = (a + 1, b + 1) ∨ v = (a + 1, b) ∨ v = (a, b + 1) := by
  simp [gridTriLower_def]

private lemma card_gridTriUpper (a b : ℤ) : (gridTriUpper a b).card = 3 := by
  rw [gridTriUpper_def,
    Finset.card_insert_of_notMem (by simp [Prod.ext_iff]),
    Finset.card_insert_of_notMem (by simp [Prod.ext_iff]),
    Finset.card_singleton]

private lemma card_gridTriLower (a b : ℤ) : (gridTriLower a b).card = 3 := by
  rw [gridTriLower_def,
    Finset.card_insert_of_notMem (by simp [Prod.ext_iff]),
    Finset.card_insert_of_notMem (by simp [Prod.ext_iff]),
    Finset.card_singleton]

/-- Canonical regular degree-$6$ hexagonal triangulation of $\mathbb{Z} \times \mathbb{Z}$,
generated by all faces `gridTriUpper a b` and `gridTriLower a b` for `a, b : ℤ`. -/
def gridTriangulation : AbstractSimplicialComplex (ℤ × ℤ) where
  faces := {σ : Finset (ℤ × ℤ) |
    σ.Nonempty ∧ ∃ a b : ℤ, σ ⊆ gridTriUpper a b ∨ σ ⊆ gridTriLower a b}
  isRelLowerSet_faces := fun {_} ⟨hσ, a, b, hab⟩ ↦
    ⟨hσ, fun {_} hτσ hτ ↦ ⟨hτ, a, b, hab.imp (hτσ.trans ·) (hτσ.trans ·)⟩⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, v.1, v.2,
    Or.inl (Finset.singleton_subset_iff.mpr (by simp))⟩

/-- Defining equality for the faces of `gridTriangulation`. -/
theorem gridTriangulation_def :
    gridTriangulation.faces = {σ : Finset (ℤ × ℤ) |
      σ.Nonempty ∧ ∃ a b : ℤ, σ ⊆ gridTriUpper a b ∨ σ ⊆ gridTriLower a b} := by rfl

@[simp, grind =]
theorem mem_gridTriangulation_iff {σ : Finset (ℤ × ℤ)} :
    σ ∈ gridTriangulation ↔
      σ.Nonempty ∧ ∃ a b : ℤ, σ ⊆ gridTriUpper a b ∨ σ ⊆ gridTriLower a b := by rfl

private lemma gridTriUpper_mem (a b : ℤ) : gridTriUpper a b ∈ gridTriangulation :=
  mem_gridTriangulation_iff.mpr ⟨⟨(a, b), by simp⟩, a, b, Or.inl Finset.Subset.rfl⟩

private lemma gridTriLower_mem (a b : ℤ) : gridTriLower a b ∈ gridTriangulation :=
  mem_gridTriangulation_iff.mpr ⟨⟨(a + 1, b + 1), by simp⟩, a, b, Or.inr Finset.Subset.rfl⟩

/-- The $2$-simplices of `gridTriangulation` are precisely the elementary triangles
`gridTriUpper a b` and `gridTriLower a b`. -/
theorem mem_gridTriangulation_and_card_eq_three_iff {σ : Finset (ℤ × ℤ)} :
    (σ ∈ gridTriangulation ∧ σ.card = 3) ↔
      ∃ a b : ℤ, σ = gridTriUpper a b ∨ σ = gridTriLower a b := by
  constructor
  · rintro ⟨hσ, hcard⟩
    obtain ⟨_, a, b, hsub | hsub⟩ := mem_gridTriangulation_iff.mp hσ
    · exact ⟨a, b, Or.inl (Finset.eq_of_subset_of_card_le hsub
        (by rw [hcard, card_gridTriUpper]))⟩
    · exact ⟨a, b, Or.inr (Finset.eq_of_subset_of_card_le hsub
        (by rw [hcard, card_gridTriLower]))⟩
  · rintro ⟨a, b, rfl | rfl⟩
    · exact ⟨gridTriUpper_mem a b, card_gridTriUpper a b⟩
    · exact ⟨gridTriLower_mem a b, card_gridTriLower a b⟩

/-- `gridTriangulation` is pure of dimension `2`. -/
theorem isPure_gridTriangulation : gridTriangulation.IsPure 2 := by
  refine PreAbstractSimplicialComplex.isPure_iff.mpr fun σ hσ ↦ ?_
  obtain ⟨_, a, b, hsub | hsub⟩ := mem_gridTriangulation_iff.mp hσ
  · exact ⟨gridTriUpper a b, gridTriUpper_mem a b, hsub, card_gridTriUpper a b⟩
  · exact ⟨gridTriLower a b, gridTriLower_mem a b, hsub, card_gridTriLower a b⟩

/-- Six cyclic lattice offsets around a vertex in `gridTriangulation`. -/
def gridOffset : Fin 6 → ℤ × ℤ
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (-1, 1)
  | 3 => (-1, 0)
  | 4 => (0, -1)
  | 5 => (1, -1)

/-- Explicit tuple formula for `gridOffset`. -/
theorem gridOffset_def (r : Fin 6) :
    gridOffset r = ![(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)] r := by
  fin_cases r <;> rfl

/-- Cyclic enumeration of the six $1$-skeleton neighbors of `v` in `gridTriangulation`. -/
def gridNeighbor (v : ℤ × ℤ) (r : Fin 6) : ℤ × ℤ :=
  (v.1 + (gridOffset r).1, v.2 + (gridOffset r).2)

/-- Defining equality for `gridNeighbor`. -/
theorem gridNeighbor_def (v : ℤ × ℤ) :
    gridNeighbor v =
      fun r : Fin 6 ↦ (v.1 + (gridOffset r).1, v.2 + (gridOffset r).2) := by rfl

@[simp, grind =]
theorem gridNeighbor_apply (v : ℤ × ℤ) (r : Fin 6) :
    gridNeighbor v r = (v.1 + (gridOffset r).1, v.2 + (gridOffset r).2) := by rfl

/-- For every `v : ℤ × ℤ`, `gridNeighbor v` is injective on `Fin 6`. -/
theorem gridNeighbor_injective (v : ℤ × ℤ) : Function.Injective (gridNeighbor v) := by
  intro r s hrs
  fin_cases r <;> fin_cases s <;>
    simp only [gridNeighbor_apply, gridOffset, Prod.mk.injEq] at hrs <;>
    first | rfl | omega

private lemma gridNeighbor_ne_self (v : ℤ × ℤ) (r : Fin 6) : gridNeighbor v r ≠ v := by
  fin_cases r <;> simp [gridNeighbor_apply, gridOffset, Prod.ext_iff]

private lemma cycNext_six_eq (r : Fin 6) :
    cycNext (by decide : 0 < 6) r = ![1, 2, 3, 4, 5, 0] r := by
  fin_cases r <;> exact Fin.ext (by simp [cycNext_val])

private lemma cycNext_six_ne_self (r : Fin 6) :
    cycNext (by decide : 0 < 6) r ≠ r := by
  rw [cycNext_six_eq]
  fin_cases r <;> decide

private lemma gridWheel_mem_gridTriangulation (v : ℤ × ℤ) (r : Fin 6) :
    ({v, gridNeighbor v r, gridNeighbor v (cycNext (by decide : 0 < 6) r)} :
      Finset (ℤ × ℤ)) ∈ gridTriangulation := by
  rw [cycNext_six_eq]
  refine mem_gridTriangulation_iff.mpr ⟨Finset.insert_nonempty _ _, ?_⟩
  fin_cases r
  · exact ⟨v.1, v.2, Or.inl (by
      simp [Finset.insert_subset_iff, gridNeighbor_apply, gridOffset, Prod.ext_iff])⟩
  · exact ⟨v.1 - 1, v.2, Or.inr (by
      simp [Finset.insert_subset_iff, gridNeighbor_apply, gridOffset, Prod.ext_iff]; omega)⟩
  · exact ⟨v.1 - 1, v.2, Or.inl (by
      simp [Finset.insert_subset_iff, gridNeighbor_apply, gridOffset, Prod.ext_iff]; omega)⟩
  · exact ⟨v.1 - 1, v.2 - 1, Or.inr (by
      simp [Finset.insert_subset_iff, gridNeighbor_apply, gridOffset, Prod.ext_iff]; omega)⟩
  · exact ⟨v.1, v.2 - 1, Or.inl (by
      simp [Finset.insert_subset_iff, gridNeighbor_apply, gridOffset, Prod.ext_iff]; omega)⟩
  · exact ⟨v.1, v.2 - 1, Or.inr (by
      simp [Finset.insert_subset_iff, gridNeighbor_apply, gridOffset, Prod.ext_iff]; omega)⟩

private lemma exists_wheel_of_mem_gridTriangulation {v : ℤ × ℤ} {σ : Finset (ℤ × ℤ)}
    (hσ : σ ∈ gridTriangulation) (hv : v ∈ σ) :
    ∃ r : Fin 6,
      σ ⊆ {v, gridNeighbor v r, gridNeighbor v (cycNext (by decide : 0 < 6) r)} := by
  obtain ⟨_, a, b, hsub | hsub⟩ := mem_gridTriangulation_iff.mp hσ
  · rcases mem_gridTriUpper_iff.mp (hsub hv) with hv_eq | hv_eq | hv_eq
    · refine ⟨0, hsub.trans fun x hx ↦ ?_⟩
      rw [cycNext_six_eq]
      rcases mem_gridTriUpper_iff.mp hx with rfl | rfl | rfl <;>
        simp [hv_eq, gridNeighbor_apply, gridOffset, Prod.ext_iff]
    · refine ⟨2, hsub.trans fun x hx ↦ ?_⟩
      rw [cycNext_six_eq]
      rcases mem_gridTriUpper_iff.mp hx with rfl | rfl | rfl <;>
        simp [hv_eq, gridNeighbor_apply, gridOffset, Prod.ext_iff]
    · refine ⟨4, hsub.trans fun x hx ↦ ?_⟩
      rw [cycNext_six_eq]
      rcases mem_gridTriUpper_iff.mp hx with rfl | rfl | rfl <;>
        simp [hv_eq, gridNeighbor_apply, gridOffset, Prod.ext_iff]
  · rcases mem_gridTriLower_iff.mp (hsub hv) with hv_eq | hv_eq | hv_eq
    · refine ⟨3, hsub.trans fun x hx ↦ ?_⟩
      rw [cycNext_six_eq]
      rcases mem_gridTriLower_iff.mp hx with rfl | rfl | rfl <;>
        simp [hv_eq, gridNeighbor_apply, gridOffset, Prod.ext_iff]
    · refine ⟨1, hsub.trans fun x hx ↦ ?_⟩
      rw [cycNext_six_eq]
      rcases mem_gridTriLower_iff.mp hx with rfl | rfl | rfl <;>
        simp [hv_eq, gridNeighbor_apply, gridOffset, Prod.ext_iff]
    · refine ⟨5, hsub.trans fun x hx ↦ ?_⟩
      rw [cycNext_six_eq]
      rcases mem_gridTriLower_iff.mp hx with rfl | rfl | rfl <;>
        simp [hv_eq, gridNeighbor_apply, gridOffset, Prod.ext_iff]

/-- The active vertices of `gridTriangulation.vertexLink v` are the six neighbors
`gridNeighbor v r`. -/
theorem vertices_vertexLink_gridTriangulation (v : ℤ × ℤ) :
    (gridTriangulation.vertexLink v).vertices = Set.range (gridNeighbor v) := by
  ext w
  rw [gridTriangulation.mem_vertices_vertexLink_iff, AbstractSimplicialComplex.oneSkeleton_adj]
  constructor
  · rintro ⟨hvw, hw_mem⟩
    obtain ⟨r, hsub⟩ :=
      exists_wheel_of_mem_gridTriangulation hw_mem (Finset.mem_insert_self v {w})
    have hw_in := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
    rcases hw_in with rfl | rfl | rfl
    · exact absurd rfl hvw
    · exact ⟨r, rfl⟩
    · exact ⟨cycNext (by decide : 0 < 6) r, rfl⟩
  · rintro ⟨r, rfl⟩
    refine ⟨(gridNeighbor_ne_self v r).symm, ?_⟩
    exact (gridTriangulation.isRelLowerSet_faces (gridWheel_mem_gridTriangulation v r)).2
      (by simp [Finset.insert_subset_iff]) (Finset.insert_nonempty _ _)

/-- Adjacency in `(gridTriangulation.vertexLink v).oneSkeleton` along `gridNeighbor v` is
cyclic adjacency `cycAdj 6`. -/
theorem vertexLink_gridTriangulation_adj_iff (v : ℤ × ℤ) (r s : Fin 6) :
    (gridTriangulation.vertexLink v).oneSkeleton.Adj (gridNeighbor v r) (gridNeighbor v s) ↔
      cycAdj 6 r s := by
  have hm0 : 0 < 6 := by decide
  rw [gridTriangulation.oneSkeleton_vertexLink_adj_iff, cycAdj_iff_eq_next_or_prev hm0]
  constructor
  · rintro ⟨hrs, _, _, hmem⟩
    obtain ⟨q, hsub⟩ :=
      exists_wheel_of_mem_gridTriangulation hmem (Finset.mem_insert_self v _)
    have hr_in := hsub (Finset.mem_insert_of_mem (Finset.mem_insert_self (gridNeighbor v r) _))
    have hs_in := hsub (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_singleton_self (gridNeighbor v s))))
    have hneq_r : gridNeighbor v r ≠ v := gridNeighbor_ne_self v r
    have hneq_s : gridNeighbor v s ≠ v := gridNeighbor_ne_self v s
    simp only [Finset.mem_insert, Finset.mem_singleton, hneq_r, hneq_s, false_or,
      (gridNeighbor_injective v).eq_iff] at hr_in hs_in
    rcases hr_in with rfl | rfl <;> rcases hs_in with rfl | rfl
    · exact absurd rfl hrs
    · exact Or.inl rfl
    · exact Or.inr (cycPrev_cycNext hm0 s).symm
    · exact absurd rfl hrs
  · rintro (rfl | rfl)
    · exact ⟨(gridNeighbor_injective v).ne (cycNext_six_ne_self r).symm,
        (gridNeighbor_ne_self v r).symm, (gridNeighbor_ne_self v _).symm,
        gridWheel_mem_gridTriangulation v r⟩
    · have hne : gridNeighbor v r ≠ gridNeighbor v (cycPrev hm0 r) := by
        intro heq
        have h' := congrArg (cycNext hm0) ((gridNeighbor_injective v) heq)
        rw [cycNext_cycPrev] at h'
        exact cycNext_six_ne_self r h'
      refine ⟨hne, (gridNeighbor_ne_self v r).symm, (gridNeighbor_ne_self v _).symm, ?_⟩
      have hmem := gridWheel_mem_gridTriangulation v (cycPrev hm0 r)
      rwa [cycNext_cycPrev hm0 r, Finset.pair_comm (gridNeighbor v (cycPrev hm0 r))] at hmem

/-- Every vertex link of `gridTriangulation` is a finite link cycle of length `6`. -/
theorem isLinkCycle_vertexLink_gridTriangulation (v : ℤ × ℤ) :
    (gridTriangulation.vertexLink v).IsLinkCycle := by
  have hpure : (gridTriangulation.vertexLink v).IsPure 1 := by
    rw [AbstractSimplicialComplex.vertexLink_eq_link]
    simpa using isPure_gridTriangulation.link (σ := {v})
  exact isLinkCycle_of_cyclic_enum (by decide : 3 ≤ 6) hpure (gridNeighbor v)
    (gridNeighbor_injective v) (vertices_vertexLink_gridTriangulation v)
    (vertexLink_gridTriangulation_adj_iff v)

/-- Every vertex of `gridTriangulation` has link degree `6`. -/
theorem ncard_vertexLink_gridTriangulation (v : ℤ × ℤ) :
    (gridTriangulation.vertexLink v).vertices.ncard = 6 := by
  rw [vertices_vertexLink_gridTriangulation,
    Set.ncard_range_of_injective (gridNeighbor_injective v), Nat.card_fin]

private lemma grid_adj_horiz (a b : ℤ) :
    gridTriangulation.oneSkeleton.Adj (a, b) (a + 1, b) := by
  have hmem : gridNeighbor (a, b) 0 ∈ (gridTriangulation.vertexLink (a, b)).vertices := by
    rw [vertices_vertexLink_gridTriangulation]
    exact Set.mem_range_self 0
  simpa [gridNeighbor_apply, gridOffset] using
    gridTriangulation.mem_vertices_vertexLink_iff.mp hmem

private lemma grid_adj_vert (a b : ℤ) :
    gridTriangulation.oneSkeleton.Adj (a, b) (a, b + 1) := by
  have hmem : gridNeighbor (a, b) 1 ∈ (gridTriangulation.vertexLink (a, b)).vertices := by
    rw [vertices_vertexLink_gridTriangulation]
    exact Set.mem_range_self 1
  simpa [gridNeighbor_apply, gridOffset] using
    gridTriangulation.mem_vertices_vertexLink_iff.mp hmem

/-- The $1$-skeleton of `gridTriangulation` is connected. -/
theorem connected_oneSkeleton_gridTriangulation : gridTriangulation.oneSkeleton.Connected := by
  have hhoriz_nat : ∀ (b : ℤ) (n : ℕ),
      gridTriangulation.oneSkeleton.Reachable (0, b) ((n : ℤ), b) ∧
        gridTriangulation.oneSkeleton.Reachable (0, b) (-(n : ℤ), b) := by
    intro b n
    induction n with
    | zero => simp
    | succ n ih =>
      refine ⟨ih.1.trans ?_, ih.2.trans ?_⟩
      · rw [Nat.cast_succ]
        exact (grid_adj_horiz (n : ℤ) b).reachable
      · rw [Nat.cast_succ, show -((n : ℤ) + 1) = -(n : ℤ) - 1 by omega]
        have hadj := (grid_adj_horiz (-(n : ℤ) - 1) b).symm.reachable
        rwa [sub_add_cancel] at hadj
  have hvert_nat : ∀ n : ℕ,
      gridTriangulation.oneSkeleton.Reachable (0, 0) (0, (n : ℤ)) ∧
        gridTriangulation.oneSkeleton.Reachable (0, 0) (0, -(n : ℤ)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      refine ⟨ih.1.trans ?_, ih.2.trans ?_⟩
      · rw [Nat.cast_succ]
        exact (grid_adj_vert 0 (n : ℤ)).reachable
      · rw [Nat.cast_succ, show -((n : ℤ) + 1) = -(n : ℤ) - 1 by omega]
        have hadj := (grid_adj_vert 0 (-(n : ℤ) - 1)).symm.reachable
        rwa [sub_add_cancel] at hadj
  have hreach_origin : ∀ v : ℤ × ℤ, gridTriangulation.oneSkeleton.Reachable (0, 0) v := by
    rintro ⟨a, b⟩
    have hb : gridTriangulation.oneSkeleton.Reachable (0, 0) (0, b) := by
      rcases Int.natAbs_eq b with hb_eq | hb_eq <;> rw [hb_eq]
      · exact (hvert_nat b.natAbs).1
      · exact (hvert_nat b.natAbs).2
    have ha : gridTriangulation.oneSkeleton.Reachable (0, b) (a, b) := by
      rcases Int.natAbs_eq a with ha_eq | ha_eq <;> rw [ha_eq]
      · exact (hhoriz_nat b a.natAbs).1
      · exact (hhoriz_nat b a.natAbs).2
    exact hb.trans ha
  exact ⟨fun u v ↦ (hreach_origin u).symm.trans (hreach_origin v)⟩

/-- `gridTriangulation` is an infinitely triangulated connected surface without boundary of
uniform vertex-degree bound `6`. -/
theorem isInfiniteSurfaceTriangulation_gridTriangulation :
    IsInfiniteSurfaceTriangulation gridTriangulation 6 :=
  isInfiniteSurfaceTriangulation_iff.mpr
    ⟨inferInstance, isPure_gridTriangulation, isLinkCycle_vertexLink_gridTriangulation,
      connected_oneSkeleton_gridTriangulation,
      fun v ↦ (ncard_vertexLink_gridTriangulation v).le⟩

/-! ### 2. General Initial-Velocity Non-Stationarity Helper -/

private lemma exists_neg_of_hasDerivWithinAt_neg {f : ℝ → ℝ} {T_end d : ℝ}
    (hT : 0 < T_end) (hf0 : f 0 = 0) (hd : d < 0)
    (hderiv : HasDerivWithinAt f d (Icc 0 T_end) 0) :
    ∃ t ∈ Icc 0 T_end, 0 < t ∧ f t < 0 := by
  have htend := Metric.tendsto_nhdsWithin_nhds.mp (hasDerivWithinAt_iff_tendsto.mp hderiv)
    (-d / 2) (by linarith)
  obtain ⟨δ, hδ, hclose⟩ := htend
  let t := min (T_end / 2) (δ / 2)
  have ht_pos : 0 < t := lt_min (half_pos hT) (half_pos hδ)
  have ht_mem : t ∈ Icc 0 T_end := ⟨ht_pos.le, (min_le_left _ _).trans (by linarith)⟩
  have ht_dist : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact (min_le_right _ _).trans_lt (by linarith)
  have hest := hclose ht_mem ht_dist
  simp only [sub_zero, hf0, Real.dist_eq, smul_eq_mul, Real.norm_eq_abs] at hest
  rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (abs_nonneg t)) (abs_nonneg _)),
    abs_of_pos ht_pos, inv_mul_lt_iff₀ ht_pos] at hest
  have hle : f t - t * d ≤ t * (-d / 2) := (le_abs_self _).trans hest.le
  refine ⟨t, ht_mem, ht_pos, ?_⟩
  nlinarith

/-! ### 3. Flat Unit PL Metric and Curved Perturbed Euclidean Calabi Flow Witness -/

/-- Unit equilateral Euclidean edge-length assignment on `ℤ × ℤ`. -/
def gridUnitMetric : (ℤ × ℤ) → (ℤ × ℤ) → ℝ :=
  fun _ _ ↦ 1

/-- Defining equality for `gridUnitMetric`. -/
theorem gridUnitMetric_def : gridUnitMetric = fun (_ _ : ℤ × ℤ) ↦ (1 : ℝ) := by rfl

@[simp, grind =]
theorem gridUnitMetric_apply (u v : ℤ × ℤ) : gridUnitMetric u v = 1 := by rfl

/-- `gridUnitMetric` is a PL metric on `gridTriangulation`. -/
theorem isPLMetric_gridUnitMetric : IsPLMetric gridTriangulation gridUnitMetric :=
  isPLMetric_iff.mpr
    ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ one_pos, fun _ _ _ _ ↦ by simp⟩

private lemma triAngle_gridUnitMetric (i j k : ℤ × ℤ) :
    triAngle gridUnitMetric i j k = Real.pi / 3 := by
  rw [triAngle_def, triCosAngle_def, gridUnitMetric_apply, gridUnitMetric_apply,
    gridUnitMetric_apply, show ((1 : ℝ) ^ 2 + 1 ^ 2 - 1 ^ 2) / (2 * 1 * 1) = 1 / 2 by norm_num,
    ← Real.cos_pi_div_three,
    Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

/-- `gridUnitMetric` is `(π / 3)`-uniformly nondegenerate on `gridTriangulation`. -/
theorem isUniformlyNondegenerate_gridUnitMetric :
    IsUniformlyNondegenerate gridTriangulation gridUnitMetric (Real.pi / 3) :=
  isUniformlyNondegenerate_iff.mpr
    ⟨div_pos Real.pi_pos (by norm_num), fun i j k _ ↦ (triAngle_gridUnitMetric i j k).ge⟩

/-- Every vertex of `(gridTriangulation, gridUnitMetric)` has zero discrete Gaussian curvature. -/
theorem discreteCurvature_gridUnitMetric (v : ℤ × ℤ) :
    discreteCurvature gridTriangulation gridUnitMetric v = 0 := by
  rw [discreteCurvature_eq_two_pi_sub_sum_cyclic (fun _ _ ↦ rfl) (by decide : 3 ≤ 6)
    (gridNeighbor v) (gridNeighbor_injective v) (vertices_vertexLink_gridTriangulation v)
    (vertexLink_gridTriangulation_adj_iff v)]
  simp only [triAngle_gridUnitMetric, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

/-- Localized conformal perturbation supported at `(0, 0)` with amplitude
`euclidDelta0 (Real.pi / 3)`. -/
noncomputable def gridPerturbFactor (v : ℤ × ℤ) : ℝ :=
  if v = (0, 0) then euclidDelta0 (Real.pi / 3) else 0

/-- Defining equality for `gridPerturbFactor`. -/
theorem gridPerturbFactor_def :
    gridPerturbFactor =
      fun v : ℤ × ℤ ↦ if v = (0, 0) then euclidDelta0 (Real.pi / 3) else 0 := by rfl

@[simp, grind =]
theorem gridPerturbFactor_apply (v : ℤ × ℤ) :
    gridPerturbFactor v = if v = (0, 0) then euclidDelta0 (Real.pi / 3) else 0 := by rfl

/-- Curved Euclidean PL metric on `gridTriangulation` obtained by conformally scaling
`gridUnitMetric` at `(0, 0)` by `gridPerturbFactor`. -/
noncomputable def gridCurvedPLMetric : (ℤ × ℤ) → (ℤ × ℤ) → ℝ :=
  conformalScale gridPerturbFactor gridUnitMetric

/-- Defining equality for `gridCurvedPLMetric`. -/
theorem gridCurvedPLMetric_def :
    gridCurvedPLMetric = conformalScale gridPerturbFactor gridUnitMetric := by rfl

@[simp, grind =]
theorem gridCurvedPLMetric_apply (u v : ℤ × ℤ) :
    gridCurvedPLMetric u v = conformalScale gridPerturbFactor gridUnitMetric u v := by rfl

private lemma abs_gridPerturbFactor_le (v : ℤ × ℤ) :
    |gridPerturbFactor v| ≤ euclidDelta0 (Real.pi / 3) := by
  have hδ : 0 < euclidDelta0 (Real.pi / 3) :=
    euclidDelta0_pos (div_pos Real.pi_pos (by norm_num))
  by_cases hv : v = (0, 0) <;> simp [gridPerturbFactor_apply, hv, abs_of_pos hδ, hδ.le]

/-- `gridCurvedPLMetric` is a PL metric on `gridTriangulation`. -/
theorem isPLMetric_gridCurvedPLMetric : IsPLMetric gridTriangulation gridCurvedPLMetric := by
  rw [gridCurvedPLMetric_def]
  exact (isUniformlyNondegenerate_conformalScale_of_le_euclidDelta0
    isPLMetric_gridUnitMetric isUniformlyNondegenerate_gridUnitMetric abs_gridPerturbFactor_le).1

/-- `gridCurvedPLMetric` is `(π / 6)`-uniformly nondegenerate on `gridTriangulation`. -/
theorem isUniformlyNondegenerate_gridCurvedPLMetric :
    IsUniformlyNondegenerate gridTriangulation gridCurvedPLMetric (Real.pi / 6) := by
  rw [gridCurvedPLMetric_def, show Real.pi / 6 = (Real.pi / 3) / 2 by ring]
  exact (isUniformlyNondegenerate_conformalScale_of_le_euclidDelta0
    isPLMetric_gridUnitMetric isUniformlyNondegenerate_gridUnitMetric abs_gridPerturbFactor_le).2

private lemma triAngle_gridCurvedPLMetric_origin_lt {u w : ℤ × ℤ}
    (hu : u ≠ (0, 0)) (hw : w ≠ (0, 0)) :
    triAngle gridCurvedPLMetric (0, 0) u w < Real.pi / 3 := by
  have hδ : 0 < euclidDelta0 (Real.pi / 3) :=
    euclidDelta0_pos (div_pos Real.pi_pos (by norm_num))
  set a := Real.exp (euclidDelta0 (Real.pi / 3) / 2)
  have ha_gt : 1 < a := Real.one_lt_exp_iff.mpr (half_pos hδ)
  have ha_sq : 1 < a ^ 2 := by nlinarith
  have hlu : gridCurvedPLMetric (0, 0) u = a := by
    simp [gridCurvedPLMetric_apply, conformalScale_apply, gridPerturbFactor_apply, hu, a]
  have hlw : gridCurvedPLMetric (0, 0) w = a := by
    simp [gridCurvedPLMetric_apply, conformalScale_apply, gridPerturbFactor_apply, hw, a]
  have hluw : gridCurvedPLMetric u w = 1 := by
    simp [gridCurvedPLMetric_apply, conformalScale_apply, gridPerturbFactor_apply, hu, hw]
  have hcos : triCosAngle gridCurvedPLMetric (0, 0) u w = (2 * a ^ 2 - 1) / (2 * a ^ 2) := by
    rw [triCosAngle_def, hlu, hlw, hluw]; ring
  have hgt_half : (1 / 2 : ℝ) < (2 * a ^ 2 - 1) / (2 * a ^ 2) := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hle_one : (2 * a ^ 2 - 1) / (2 * a ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  rw [triAngle_def, hcos,
    show Real.pi / 3 = Real.arccos (1 / 2) by
      rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]]
  exact Real.arccos_lt_arccos (by norm_num) hgt_half hle_one

private lemma triAngle_gridCurvedPLMetric_base_bounds {u w : ℤ × ℤ}
    (htri : IsTriangle gridTriangulation (0, 0) u w) :
    Real.pi / 3 < triAngle gridCurvedPLMetric u (0, 0) w ∧
      triAngle gridCurvedPLMetric u (0, 0) w < Real.pi / 2 := by
  have hu : u ≠ (0, 0) := htri.1.symm
  have hw : w ≠ (0, 0) := htri.2.2.1
  have hapex_lt : triAngle gridCurvedPLMetric (0, 0) u w < Real.pi / 3 :=
    triAngle_gridCurvedPLMetric_origin_lt hu hw
  have hapex_pos : 0 < triAngle gridCurvedPLMetric (0, 0) u w :=
    triAngle_pos isPLMetric_gridCurvedPLMetric htri
  have hsum := triAngle_sum_eq_pi isPLMetric_gridCurvedPLMetric htri
  rw [triAngle_swap (isPLMetric_gridCurvedPLMetric.symm w (0, 0))] at hsum
  have hiso : triAngle gridCurvedPLMetric u (0, 0) w =
      triAngle gridCurvedPLMetric w (0, 0) u := by
    rw [triAngle_def, triAngle_def, triCosAngle_def, triCosAngle_def]
    simp only [gridCurvedPLMetric_apply, conformalScale_apply, gridPerturbFactor_apply,
      gridUnitMetric_apply, hu, hw, ↓reduceIte, zero_add, add_zero]
  constructor <;> linarith

private lemma triAngle_gridCurvedPLMetric_away {x y z : ℤ × ℤ}
    (hx : x ≠ (0, 0)) (hy : y ≠ (0, 0)) (hz : z ≠ (0, 0)) :
    triAngle gridCurvedPLMetric x y z = Real.pi / 3 := by
  have h1 : gridCurvedPLMetric x y = 1 := by
    simp [gridCurvedPLMetric_apply, conformalScale_apply, gridPerturbFactor_apply, hx, hy]
  have h2 : gridCurvedPLMetric x z = 1 := by
    simp [gridCurvedPLMetric_apply, conformalScale_apply, gridPerturbFactor_apply, hx, hz]
  have h3 : gridCurvedPLMetric y z = 1 := by
    simp [gridCurvedPLMetric_apply, conformalScale_apply, gridPerturbFactor_apply, hy, hz]
  rw [triAngle_def, triCosAngle_def, h1, h2, h3,
    show ((1 : ℝ) ^ 2 + 1 ^ 2 - 1 ^ 2) / (2 * 1 * 1) = 1 / 2 by norm_num,
    ← Real.cos_pi_div_three,
    Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

/-- `gridCurvedPLMetric` has strictly positive discrete Gaussian curvature at `(0, 0)`. -/
theorem discreteCurvature_gridCurvedPLMetric_origin_pos :
    0 < discreteCurvature gridTriangulation gridCurvedPLMetric (0, 0) := by
  rw [discreteCurvature_eq_two_pi_sub_sum_cyclic isPLMetric_gridCurvedPLMetric.symm
    (by decide : 3 ≤ 6) (gridNeighbor (0, 0)) (gridNeighbor_injective (0, 0))
    (vertices_vertexLink_gridTriangulation (0, 0))
    (vertexLink_gridTriangulation_adj_iff (0, 0))]
  have hsum_lt : (∑ r : Fin 6, triAngle gridCurvedPLMetric (0, 0) (gridNeighbor (0, 0) r)
      (gridNeighbor (0, 0) (cycNext (by decide : 0 < 6) r))) <
      ∑ _r : Fin 6, (Real.pi / 3) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun r _ ↦
      triAngle_gridCurvedPLMetric_origin_lt (gridNeighbor_ne_self (0, 0) r)
        (gridNeighbor_ne_self (0, 0) _)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_lt
  linarith

private lemma discreteCurvature_gridCurvedPLMetric_neighbor_neg {w : ℤ × ℤ}
    (hadj : gridTriangulation.oneSkeleton.Adj (0, 0) w) :
    discreteCurvature gridTriangulation gridCurvedPLMetric w < 0 := by
  have hw_ne : w ≠ (0, 0) := hadj.ne.symm
  have h0_mem : (0, 0) ∈ Set.range (gridNeighbor w) := by
    rw [← vertices_vertexLink_gridTriangulation w, gridTriangulation.mem_vertices_vertexLink_iff]
    exact hadj.symm
  obtain ⟨q₀, hq₀⟩ := h0_mem
  have hm0 : 0 < 6 := by decide
  have htri_w : ∀ q : Fin 6,
      IsTriangle gridTriangulation w (gridNeighbor w q) (gridNeighbor w (cycNext hm0 q)) :=
    fun q ↦ vertexLink_oneSkeleton_adj_iff_isTriangle.mp
      ((vertexLink_gridTriangulation_adj_iff w q _).mpr
        ((cycAdj_iff_eq_next_or_prev hm0 q _).mpr (Or.inl rfl)))
  have hgt_q₀ : Real.pi / 3 < triAngle gridCurvedPLMetric w (gridNeighbor w q₀)
      (gridNeighbor w (cycNext hm0 q₀)) := by
    have htri0 : IsTriangle gridTriangulation (0, 0) w (gridNeighbor w (cycNext hm0 q₀)) := by
      have h := (htri_w q₀).swap_12
      rwa [hq₀] at h
    have hb := (triAngle_gridCurvedPLMetric_base_bounds htri0).1
    rwa [← hq₀] at hb
  have hge : ∀ q : Fin 6,
      Real.pi / 3 ≤ triAngle gridCurvedPLMetric w (gridNeighbor w q)
        (gridNeighbor w (cycNext hm0 q)) := by
    intro q
    by_cases h1 : q = q₀
    · exact h1 ▸ hgt_q₀.le
    · by_cases h2 : cycNext hm0 q = q₀
      · have htri0 : IsTriangle gridTriangulation (0, 0) w (gridNeighbor w q) := by
          have h := (htri_w q).rot'
          rwa [h2, hq₀] at h
        have hb := (triAngle_gridCurvedPLMetric_base_bounds htri0).1
        rw [triAngle_swap (isPLMetric_gridCurvedPLMetric.symm _ _), ← hq₀, ← h2] at hb
        exact hb.le
      · exact (triAngle_gridCurvedPLMetric_away hw_ne
          (fun h ↦ h1 (gridNeighbor_injective w (h.trans hq₀.symm)))
          (fun h ↦ h2 (gridNeighbor_injective w (h.trans hq₀.symm)))).ge
  rw [discreteCurvature_eq_two_pi_sub_sum_cyclic isPLMetric_gridCurvedPLMetric.symm
    (by decide : 3 ≤ 6) (gridNeighbor w) (gridNeighbor_injective w)
    (vertices_vertexLink_gridTriangulation w) (vertexLink_gridTriangulation_adj_iff w)]
  have hsum_gt : (∑ _q : Fin 6, (Real.pi / 3)) <
      ∑ q : Fin 6, triAngle gridCurvedPLMetric w (gridNeighbor w q)
        (gridNeighbor w (cycNext hm0 q)) :=
    Finset.sum_lt_sum (fun q _ ↦ hge q) ⟨q₀, Finset.mem_univ q₀, hgt_q₀⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_gt
  linarith

/-- At `(0, 0)`, the initial Euclidean Calabi flow velocity for `gridCurvedPLMetric` is strictly
negative. -/
theorem euclidCurvatureFlowRHS_gridCurvedPLMetric_origin_neg :
    euclidCurvatureFlowRHS gridTriangulation gridCurvedPLMetric 0 (0, 0) < 0 := by
  classical
  have hT := isInfiniteSurfaceTriangulation_gridTriangulation
  let _ : Fintype {j : ℤ × ℤ // gridTriangulation.oneSkeleton.Adj (0, 0) j} :=
    (hT.adj_finite (0, 0)).fintype
  rw [euclidCurvatureFlowRHS_def, conformalScale_zero, finsum_eq_sum_of_fintype]
  have hne : (Finset.univ :
      Finset {j : ℤ × ℤ // gridTriangulation.oneSkeleton.Adj (0, 0) j}).Nonempty :=
    ⟨⟨(1, 0), grid_adj_horiz 0 0⟩, Finset.mem_univ _⟩
  refine Finset.sum_neg (fun j _ ↦ ?_) hne
  obtain ⟨k₁, k₂, hkne, hopp⟩ := hT.exists_two_opp j.2
  have hcot_pos : 0 < cotanWeight gridTriangulation gridCurvedPLMetric (0, 0) j.1 := by
    rw [cotanWeight_eq_half_add_of_two_opp gridCurvedPLMetric hkne hopp]
    have hk₁ := triAngle_gridCurvedPLMetric_base_bounds ((hopp k₁).mpr (Or.inl rfl)).swap_23
    have hk₂ := triAngle_gridCurvedPLMetric_base_bounds ((hopp k₂).mpr (Or.inr rfl)).swap_23
    have hc1 : 0 < Real.cot (triAngle gridCurvedPLMetric k₁ (0, 0) j.1) :=
      cot_pos_of_pos_lt_pi_div_two (by linarith [Real.pi_pos]) hk₁.2
    have hc2 : 0 < Real.cot (triAngle gridCurvedPLMetric k₂ (0, 0) j.1) :=
      cot_pos_of_pos_lt_pi_div_two (by linarith [Real.pi_pos]) hk₂.2
    positivity
  have hK_diff : discreteCurvature gridTriangulation gridCurvedPLMetric j.1 -
      discreteCurvature gridTriangulation gridCurvedPLMetric (0, 0) < 0 := by
    linarith [discreteCurvature_gridCurvedPLMetric_neighbor_neg j.2,
      discreteCurvature_gridCurvedPLMetric_origin_pos]
  exact mul_neg_of_pos_of_neg hcot_pos hK_diff

/-- Joint short-time existence, uniqueness, $(\pi / 12)$-uniform nondegeneracy, and strict
non-stationarity of the Euclidean combinatorial Calabi flow on `gridTriangulation` starting from
the curved PL metric `gridCurvedPLMetric`. -/
theorem existsUnique_nonstationary_euclidCalabiFlow_grid :
    0 < euclidExistenceTime (Real.pi / 6) 6 ∧
    ∃ u : ℝ → (ℤ × ℤ) → ℝ,
      IsEuclidCalabiFlowSolution gridTriangulation gridCurvedPLMetric u
        (euclidExistenceTime (Real.pi / 6) 6) ∧
      ContinuousInLInf u (euclidExistenceTime (Real.pi / 6) 6) ∧
      (∀ t ∈ Icc 0 (euclidExistenceTime (Real.pi / 6) 6),
        IsUniformlyNondegenerate gridTriangulation
          (conformalScale (u t) gridCurvedPLMetric) (Real.pi / 12)) ∧
      (∃ t ∈ Icc 0 (euclidExistenceTime (Real.pi / 6) 6), u t (0, 0) ≠ 0) ∧
      (∀ v : ℝ → (ℤ × ℤ) → ℝ,
        IsEuclidCalabiFlowSolution gridTriangulation gridCurvedPLMetric v
          (euclidExistenceTime (Real.pi / 6) 6) →
        ContinuousInLInf v (euclidExistenceTime (Real.pi / 6) 6) →
        ∀ t ∈ Icc 0 (euclidExistenceTime (Real.pi / 6) 6), ∀ x : ℤ × ℤ, v t x = u t x) := by
  have hT := isInfiniteSurfaceTriangulation_gridTriangulation
  have hl₀ := isPLMetric_gridCurvedPLMetric
  have hnd := isUniformlyNondegenerate_gridCurvedPLMetric
  have hT₁ : 0 < euclidExistenceTime (Real.pi / 6) 6 :=
    euclidExistenceTime_pos_of_nondegenerate hT hl₀ hnd
  obtain ⟨u, hu_sol, _, _, hu_nd, _, hu_cont⟩ := exists_euclidCalabiFlow_shortTime hT hl₀ hnd
  have hu_deriv0 : HasDerivWithinAt (fun s ↦ u s (0, 0))
      (euclidCurvatureFlowRHS gridTriangulation gridCurvedPLMetric 0 (0, 0))
      (Icc 0 (euclidExistenceTime (Real.pi / 6) 6)) 0 := by
    have hd := hu_sol.hasDerivWithinAt ⟨le_rfl, hT₁.le⟩ (0, 0)
    rwa [show u 0 = 0 from funext hu_sol.init] at hd
  obtain ⟨t₀, ht₀_mem, _, ht₀_neg⟩ := exists_neg_of_hasDerivWithinAt_neg hT₁
    (hu_sol.init (0, 0)) euclidCurvatureFlowRHS_gridCurvedPLMetric_origin_neg hu_deriv0
  refine ⟨hT₁, u, hu_sol, hu_cont, fun t ht ↦ ?_, ⟨t₀, ht₀_mem, ht₀_neg.ne⟩,
    fun v hv hv_cont t ht x ↦
      euclidCalabiFlow_shortTime_unique hT hl₀ hnd hT₁ le_rfl hv hu_sol hv_cont hu_cont t ht x⟩
  simpa only [show (Real.pi / 6) / 2 = Real.pi / 12 by ring] using hu_nd t ht

/-! ### 4. Curved Equilateral Hyperbolic PH Metric and Hyperbolic Calabi Flow Witness -/

/-- Unit equilateral hyperbolic edge-length assignment on `ℤ × ℤ`. -/
def gridHyperUnitMetric : (ℤ × ℤ) → (ℤ × ℤ) → ℝ :=
  fun _ _ ↦ 1

/-- Defining equality for `gridHyperUnitMetric`. -/
theorem gridHyperUnitMetric_def : gridHyperUnitMetric = fun (_ _ : ℤ × ℤ) ↦ (1 : ℝ) := by rfl

@[simp, grind =]
theorem gridHyperUnitMetric_apply (u v : ℤ × ℤ) : gridHyperUnitMetric u v = 1 := by rfl

/-- `gridHyperUnitMetric` is a PH metric on `gridTriangulation`. -/
theorem isPHMetric_gridHyperUnitMetric : IsPHMetric gridTriangulation gridHyperUnitMetric :=
  isPHMetric_iff.mpr
    ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ one_pos, fun _ _ _ _ ↦ by simp⟩

private lemma one_lt_cosh_one_and_lt_two : 1 < Real.cosh 1 ∧ Real.cosh 1 < 2 := by
  have he_gt : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hprod : Real.exp 1 * Real.exp (-1) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h_quarter : (3 / 4 : ℝ) ≤ Real.exp (-1 / 4) := by
    linarith [Real.add_one_le_exp (-1 / 4 : ℝ)]
  have h_pow : (81 / 256 : ℝ) ≤ Real.exp (-1) := by
    have hp := pow_le_pow_left₀ (by norm_num) h_quarter 4
    rw [← Real.exp_nat_mul] at hp
    norm_num at hp
    exact hp
  have he_ub : 81 * Real.exp 1 ≤ 256 := by
    have hmul := mul_le_mul_of_nonneg_left h_pow (by positivity : 0 ≤ 256 * Real.exp 1)
    nlinarith
  rw [Real.cosh_eq]
  constructor
  · have hsq : 0 < (Real.exp 1 - 1) ^ 2 := sq_pos_of_pos (by linarith)
    nlinarith
  · have hquad : 0 ≤ (Real.exp 1 - 1) * (256 - 81 * Real.exp 1) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith

private noncomputable def hyperEquilAngle : ℝ :=
  Real.arccos (Real.cosh 1 / (Real.cosh 1 + 1))

private lemma hyperTriAngle_gridHyperUnitMetric (i j k : ℤ × ℤ) :
    hyperTriAngle gridHyperUnitMetric i j k = hyperEquilAngle := by
  have hc_gt := one_lt_cosh_one_and_lt_two.1
  have hs_ne : Real.sinh 1 ≠ 0 := (Real.sinh_pos_iff.mpr one_pos).ne'
  have hsq : Real.sinh 1 ^ 2 = (Real.cosh 1 - 1) * (Real.cosh 1 + 1) := by
    linarith [Real.cosh_sq_sub_sinh_sq 1]
  rw [hyperTriAngle_def, hyperTriCosAngle_def, gridHyperUnitMetric_apply,
    gridHyperUnitMetric_apply, gridHyperUnitMetric_apply]
  change Real.arccos ((Real.cosh 1 * Real.cosh 1 - Real.cosh 1) /
      (Real.sinh 1 * Real.sinh 1)) = Real.arccos (Real.cosh 1 / (Real.cosh 1 + 1))
  congr 1
  rw [← sq (Real.sinh 1), hsq]
  have hcm1 : Real.cosh 1 - 1 ≠ 0 := by linarith
  have hcp1 : Real.cosh 1 + 1 ≠ 0 := by linarith
  field_simp

private lemma hyperEquilAngle_bounds :
    Real.pi / 4 < hyperEquilAngle ∧ hyperEquilAngle < Real.pi / 3 := by
  obtain ⟨hc1, hc2⟩ := one_lt_cosh_one_and_lt_two
  set x := Real.cosh 1 / (Real.cosh 1 + 1)
  have hx_gt : (1 / 2 : ℝ) < x := by
    rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
  have hx_lt23 : x < 2 / 3 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h23_lt_cos : (2 / 3 : ℝ) < Real.cos (Real.pi / 4) := by
    rw [Real.cos_pi_div_four]
    have hsq : (2 / 3 : ℝ) ^ 2 < (Real.sqrt 2 / 2) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt zero_le_two]
      norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hx_lt_cos : x < Real.cos (Real.pi / 4) := hx_lt23.trans h23_lt_cos
  constructor
  · change Real.pi / 4 < Real.arccos x
    rw [show Real.pi / 4 = Real.arccos (Real.cos (Real.pi / 4)) by
      rw [Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]]
    exact Real.arccos_lt_arccos (by linarith) hx_lt_cos (Real.cos_le_one _)
  · change Real.arccos x < Real.pi / 3
    rw [show Real.pi / 3 = Real.arccos (1 / 2) by
      rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]]
    exact Real.arccos_lt_arccos (by norm_num) hx_gt (by linarith [Real.cos_le_one (Real.pi / 4)])

/-- `gridHyperUnitMetric` is `(π / 4)`-uniformly nondegenerate on `gridTriangulation`. -/
theorem isPHUniformlyNondegenerate_gridHyperUnitMetric :
    IsPHUniformlyNondegenerate gridTriangulation gridHyperUnitMetric (Real.pi / 4) :=
  isPHUniformlyNondegenerate_iff.mpr
    ⟨div_pos Real.pi_pos (by norm_num),
      fun i j k _ ↦ by rw [hyperTriAngle_gridHyperUnitMetric]; exact hyperEquilAngle_bounds.1.le⟩

private lemma hyperCurvature_gridHyperUnitMetric_eq (v : ℤ × ℤ) :
    hyperCurvature gridTriangulation gridHyperUnitMetric v =
      2 * Real.pi - 6 * hyperEquilAngle := by
  classical
  have hT := isInfiniteSurfaceTriangulation_gridTriangulation
  let _ : Fintype {p : (ℤ × ℤ) × (ℤ × ℤ) // IsTriangle gridTriangulation v p.1 p.2} :=
    (hT.tri_finite v).fintype
  have hflat := discreteCurvature_gridUnitMetric v
  rw [discreteCurvature_def, finsum_eq_sum_of_fintype] at hflat
  simp only [triAngle_gridUnitMetric, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hflat
  have hcard : (Fintype.card
      {p : (ℤ × ℤ) × (ℤ × ℤ) // IsTriangle gridTriangulation v p.1 p.2} : ℝ) = 12 := by
    nlinarith [Real.pi_pos]
  rw [hyperCurvature_def, finsum_eq_sum_of_fintype]
  simp only [hyperTriAngle_gridHyperUnitMetric, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, hcard]
  ring

/-- Every vertex of `(gridTriangulation, gridHyperUnitMetric)` has strictly positive hyperbolic
combinatorial curvature. -/
theorem hyperCurvature_gridHyperUnitMetric_pos (v : ℤ × ℤ) :
    0 < hyperCurvature gridTriangulation gridHyperUnitMetric v := by
  rw [hyperCurvature_gridHyperUnitMetric_eq]
  linarith [hyperEquilAngle_bounds.2]

private lemma hyperAreaWeightA_gridHyperUnitMetric_pos (v : ℤ × ℤ) :
    0 < hyperAreaWeightA gridTriangulation gridHyperUnitMetric v := by
  classical
  have hT := isInfiniteSurfaceTriangulation_gridTriangulation
  let _ : Fintype {j : ℤ × ℤ // gridTriangulation.oneSkeleton.Adj v j} :=
    (hT.adj_finite v).fintype
  rw [hyperAreaWeightA_def, finsum_eq_sum_of_fintype]
  have hne : (Finset.univ :
      Finset {j : ℤ × ℤ // gridTriangulation.oneSkeleton.Adj v j}).Nonempty :=
    ⟨⟨(v.1 + 1, v.2), grid_adj_horiz v.1 v.2⟩, Finset.mem_univ _⟩
  have htan_pos : 0 < Real.tan (hyperEquilAngle / 2) := by
    obtain ⟨h1, h2⟩ := hyperEquilAngle_bounds
    exact Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])
  have htanh_pos : 0 < Real.tanh ((1 : ℝ) / 2) ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    have hs : 0 < Real.sinh ((1 : ℝ) / 2) := Real.sinh_pos_iff.mpr (by norm_num)
    have hc : 0 < Real.cosh ((1 : ℝ) / 2) := Real.cosh_pos _
    positivity
  refine Finset.sum_pos (fun j _ ↦ ?_) hne
  let _ : Fintype {k : ℤ × ℤ // IsTriangle gridTriangulation v j.1 k} :=
    (hT.edge_tri_finite v j.1).fintype
  obtain ⟨k₁, _, _, hopp⟩ := hT.exists_two_opp j.2
  have hkne : (Finset.univ :
      Finset {k : ℤ × ℤ // IsTriangle gridTriangulation v j.1 k}).Nonempty :=
    ⟨⟨k₁, (hopp k₁).mpr (Or.inl rfl)⟩, Finset.mem_univ _⟩
  rw [gridHyperUnitMetric_apply, finsum_eq_sum_of_fintype]
  refine mul_pos htanh_pos (Finset.sum_pos (fun k _ ↦ ?_) hkne)
  rw [hyperHalfAngleDiff_def, hyperTriAngle_gridHyperUnitMetric,
    hyperTriAngle_gridHyperUnitMetric, hyperTriAngle_gridHyperUnitMetric,
    show (hyperEquilAngle + hyperEquilAngle - hyperEquilAngle) / 2 = hyperEquilAngle / 2 by ring]
  exact htan_pos

/-- At every vertex `v : ℤ × ℤ`, the initial hyperbolic Calabi flow velocity for
`gridHyperUnitMetric` is strictly negative. -/
theorem hyperCurvatureFlowRHS_gridHyperUnitMetric_neg (v : ℤ × ℤ) :
    hyperCurvatureFlowRHS gridTriangulation gridHyperUnitMetric 0 v < 0 := by
  rw [hyperCurvatureFlowRHS_def, hyperConformalScale_zero]
  have hzero : (∑ᶠ j : {j : ℤ × ℤ // gridTriangulation.oneSkeleton.Adj v j},
      hyperEdgeWeightB gridTriangulation gridHyperUnitMetric v j.1 *
        (hyperCurvature gridTriangulation gridHyperUnitMetric j.1 -
          hyperCurvature gridTriangulation gridHyperUnitMetric v)) = 0 := by
    have hfun : (fun j : {j : ℤ × ℤ // gridTriangulation.oneSkeleton.Adj v j} ↦
        hyperEdgeWeightB gridTriangulation gridHyperUnitMetric v j.1 *
          (hyperCurvature gridTriangulation gridHyperUnitMetric j.1 -
            hyperCurvature gridTriangulation gridHyperUnitMetric v)) = fun _ ↦ 0 := by
      ext j
      rw [hyperCurvature_gridHyperUnitMetric_eq j.1, hyperCurvature_gridHyperUnitMetric_eq v,
        sub_self, mul_zero]
    rw [hfun, finsum_zero]
  rw [hzero, zero_sub, neg_lt_zero]
  exact mul_pos (hyperAreaWeightA_gridHyperUnitMetric_pos v)
    (hyperCurvature_gridHyperUnitMetric_pos v)

/-- Joint short-time existence, uniqueness, $(\pi / 8)$-uniform nondegeneracy, and strict
non-stationarity of the hyperbolic combinatorial Calabi flow on `gridTriangulation` starting from
the curved equilateral PH metric `gridHyperUnitMetric`. -/
theorem existsUnique_nonstationary_hyperCalabiFlow_grid :
    0 < hyperExistenceTime (Real.pi / 4) 6 ∧
    ∃ u : ℝ → (ℤ × ℤ) → ℝ,
      IsHyperCalabiFlowSolution gridTriangulation gridHyperUnitMetric u
        (hyperExistenceTime (Real.pi / 4) 6) ∧
      ContinuousInLInf u (hyperExistenceTime (Real.pi / 4) 6) ∧
      (∀ t ∈ Icc 0 (hyperExistenceTime (Real.pi / 4) 6),
        IsPHUniformlyNondegenerate gridTriangulation
          (hyperConformalScale (u t) gridHyperUnitMetric) (Real.pi / 8)) ∧
      (∃ t ∈ Icc 0 (hyperExistenceTime (Real.pi / 4) 6), u t (0, 0) ≠ 0) ∧
      (∀ x : ℤ × ℤ, ∃ t ∈ Icc 0 (hyperExistenceTime (Real.pi / 4) 6), u t x < 0) ∧
      (∀ v : ℝ → (ℤ × ℤ) → ℝ,
        IsHyperCalabiFlowSolution gridTriangulation gridHyperUnitMetric v
          (hyperExistenceTime (Real.pi / 4) 6) →
        ContinuousInLInf v (hyperExistenceTime (Real.pi / 4) 6) →
        ∀ t ∈ Icc 0 (hyperExistenceTime (Real.pi / 4) 6), ∀ x : ℤ × ℤ, v t x = u t x) := by
  have hT := isInfiniteSurfaceTriangulation_gridTriangulation
  have hd₀ := isPHMetric_gridHyperUnitMetric
  have hnd := isPHUniformlyNondegenerate_gridHyperUnitMetric
  have hT₂ : 0 < hyperExistenceTime (Real.pi / 4) 6 :=
    hyperExistenceTime_pos_of_nondegenerate hT hd₀ hnd
  obtain ⟨u, hu_sol, _, _, hu_nd, _, hu_cont⟩ := exists_hyperCalabiFlow_shortTime hT hd₀ hnd
  have hall_neg : ∀ x : ℤ × ℤ,
      ∃ t ∈ Icc 0 (hyperExistenceTime (Real.pi / 4) 6), u t x < 0 := by
    intro x
    have hu_deriv0 : HasDerivWithinAt (fun s ↦ u s x)
        (hyperCurvatureFlowRHS gridTriangulation gridHyperUnitMetric 0 x)
        (Icc 0 (hyperExistenceTime (Real.pi / 4) 6)) 0 := by
      have hd := hu_sol.hasDerivWithinAt ⟨le_rfl, hT₂.le⟩ x
      rwa [show u 0 = 0 from funext hu_sol.init] at hd
    obtain ⟨t₀, ht₀_mem, _, ht₀_neg⟩ := exists_neg_of_hasDerivWithinAt_neg hT₂
      (hu_sol.init x) (hyperCurvatureFlowRHS_gridHyperUnitMetric_neg x) hu_deriv0
    exact ⟨t₀, ht₀_mem, ht₀_neg⟩
  obtain ⟨t₀, ht₀_mem, ht₀_neg⟩ := hall_neg (0, 0)
  refine ⟨hT₂, u, hu_sol, hu_cont, fun t ht ↦ ?_, ⟨t₀, ht₀_mem, ht₀_neg.ne⟩, hall_neg,
    fun v hv hv_cont t ht x ↦
      hyperCalabiFlow_shortTime_unique hT hd₀ hnd hT₂ le_rfl hv hu_sol hv_cont hu_cont t ht x⟩
  simpa only [show (Real.pi / 4) / 2 = Real.pi / 8 by ring] using hu_nd t ht

end Papers.arxiv_2610_25745
