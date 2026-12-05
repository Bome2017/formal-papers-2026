module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guilherme D. da Fonseca, Fabien Feschet,
   Yan Gerard, "Shadoks Approach to Parallel Reconfiguration of Triangulations",
   arXiv:2603.21293, https://arxiv.org/abs/2603.21293. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21293.CrossingBridge
public import Papers.arxiv_2603_21293.CrossingDecrease
public import Papers.arxiv_2603_21293.CyclePacking
public import Papers.arxiv_2603_21293.SatPruning

/-!
# Concrete Non-Degenerate Intended-Domain Witnesses

This module constructs concrete geometric and combinatorial witnesses in `EuclideanSpace ℝ (Fin 2)`
and over `CrossingSym` demonstrating joint non-vacuity and sharpness for all main structures and
theorems in `Papers.arxiv_2603_21293`:

* The 4-point unit square `unitSquarePts = {(0,0), (1,0), (1,1), (0,1)}` in affine general
  position with its two distinct triangulations `unitSquareTri02` and `unitSquareTri13`, related
  by a unit (and parallel) flip of diagonal `s(p₀, p₂)` to `s(p₁, p₃)`.
* Non-trivial crossing counts (`χ = 1 → 0`), exact flip distance and edge insertion distance
  (`flipDist = 1`, `edgeInsertionDist = 1`), sharp Theorem 2 equality on a strict 2-cycle packing
  (`cyclePackingLength = 2 = 2 * objectiveValue`), satisfiable and unsatisfiable Path SAT, Pruned
  Path SAT, Solution SAT, and Happy Edges SAT instances, and well-formed crossing-string witnesses
  of lengths 2, 3, and 4.

## Main definitions

* `Papers.arxiv_2603_21293.unitSquarePts`, `Papers.arxiv_2603_21293.unitSquareTri02`,
  `Papers.arxiv_2603_21293.unitSquareTri13`: concrete unit-square triangulations in `ℝ²`.
* `Papers.arxiv_2603_21293.unitSquareInstance`,
  `Papers.arxiv_2603_21293.unitSquareSolution`: concrete 2-triangulation reconfiguration
  instance and optimal solution.

## Main results

* `Papers.arxiv_2603_21293.unitSquare_generalPosition`: general position of `unitSquarePts`.
* `Papers.arxiv_2603_21293.unitSquare_isUnitFlip`, `Papers.arxiv_2603_21293.unitSquare_tri_ne`,
  `Papers.arxiv_2603_21293.unitSquare_flipDist_eq_one`.
* `Papers.arxiv_2603_21293.unitSquare_cyclePacking_sharp`: sharp Theorem 2 witness.
* `Papers.arxiv_2603_21293.unitSquare_sat_witnesses`: SAT soundness/completeness witnesses.
* `Papers.arxiv_2603_21293.crossingString_len_four_witness`: length-4 repair witness for
  Corollary 6.
-/

public section

namespace Papers.arxiv_2603_21293

open Cslib.Logic.PL EuclideanGeometry Set

/-! ### Concrete Unit-Square Configuration in `ℝ²` -/

/-- Corner `(0, 0)` of the unit square in `ℝ²`. -/
@[expose] noncomputable def sqP0 : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 0]

/-- Corner `(1, 0)` of the unit square in `ℝ²`. -/
@[expose] noncomputable def sqP1 : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]

/-- Corner `(1, 1)` of the unit square in `ℝ²`. -/
@[expose] noncomputable def sqP2 : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 1]

/-- Corner `(0, 1)` of the unit square in `ℝ²`. -/
@[expose] noncomputable def sqP3 : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 1]

/-- The 4-point unit square `{sqP0, sqP1, sqP2, sqP3} ⊂ ℝ²`. -/
noncomputable def unitSquarePts : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact {sqP0, sqP1, sqP2, sqP3}

private lemma sqP0_ne_sqP1 : sqP0 ≠ sqP1 := by
  intro h; have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h; simp [sqP0, sqP1] at this

private lemma sqP0_ne_sqP2 : sqP0 ≠ sqP2 := by
  intro h; have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h; simp [sqP0, sqP2] at this

private lemma sqP0_ne_sqP3 : sqP0 ≠ sqP3 := by
  intro h; have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h; simp [sqP0, sqP3] at this

private lemma sqP1_ne_sqP2 : sqP1 ≠ sqP2 := by
  intro h; have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h; simp [sqP1, sqP2] at this

private lemma sqP1_ne_sqP3 : sqP1 ≠ sqP3 := by
  intro h; have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h; simp [sqP1, sqP3] at this

private lemma sqP2_ne_sqP3 : sqP2 ≠ sqP3 := by
  intro h; have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h; simp [sqP2, sqP3] at this

private lemma orient_sq_012 : orient sqP0 sqP1 sqP2 = 1 := by
  simp [orient_eq, sqP0, sqP1, sqP2]

private lemma orient_sq_013 : orient sqP0 sqP1 sqP3 = 1 := by
  simp [orient_eq, sqP0, sqP1, sqP3]

private lemma orient_sq_023 : orient sqP0 sqP2 sqP3 = 1 := by
  simp [orient_eq, sqP0, sqP2, sqP3]

private lemma orient_sq_123 : orient sqP1 sqP2 sqP3 = 1 := by
  simp [orient_eq, sqP1, sqP2, sqP3]

/-- The 4 corners of the unit square are in affine general position in `ℝ²`. -/
theorem unitSquare_generalPosition :
    EuclideanSpace.InAffineGeneralPosition (unitSquarePts : Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  rw [inAffineGeneralPosition_iff_orient_ne_zero]
  intro a ha b hb c hc hab hac hbc
  simp only [unitSquarePts, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at ha hb hc
  rcases ha with rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hab
    | exact absurd rfl hac
    | exact absurd rfl hbc
    | simp [orient_eq, sqP0, sqP1, sqP2, sqP3]

private lemma sq_diags_cross : SegmentsCross sqP0 sqP2 sqP1 sqP3 := by
  refine segmentsCross_of_orient ?_ ?_
  · simp [orient_eq, sqP0, sqP1, sqP2, sqP3]
  · simp [orient_eq, sqP0, sqP1, sqP2, sqP3]

/-- First triangulation of `unitSquarePts`, split along diagonal `s(sqP0, sqP2)`. -/
noncomputable def unitSquareTri02 : PlanarTriangulation unitSquarePts := by
  classical
  refine
    { tris := {{sqP0, sqP1, sqP2}, {sqP0, sqP2, sqP3}}
      subset_pts := ?_
      card_eq_three := ?_
      not_collinear := ?_
      empty_tri := ?_
      inter_eq := ?_
      union_eq := ?_ }
  · intro t ht p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;>
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      simp only [unitSquarePts, Finset.mem_insert, Finset.mem_singleton]
      rcases hp with rfl | rfl | rfl <;> simp
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [sqP1_ne_sqP2]
      · simp [sqP0_ne_sqP1, sqP0_ne_sqP2]
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [sqP2_ne_sqP3]
      · simp [sqP0_ne_sqP2, sqP0_ne_sqP3]
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton]
      exact (orient_ne_zero_iff_not_collinear sqP0 sqP1 sqP2).mp (by rw [orient_sq_012]; norm_num)
    · rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton]
      exact (orient_ne_zero_iff_not_collinear sqP0 sqP2 sqP3).mp (by rw [orient_sq_023]; norm_num)
  · intro t ht p hp hphull
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    simp only [unitSquarePts, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases ht with rfl | rfl
    · rcases hp with rfl | rfl | rfl | rfl
      · simp
      · simp
      · simp
      · exfalso
        have h1 : orient sqP0 sqP1 sqP2 ≠ 0 := by rw [orient_sq_012]; norm_num
        rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton,
          mem_convexHull_triple_iff_orient h1] at hphull
        rcases hphull with ⟨_, _, h20, _⟩ | ⟨hneg, _, _, _⟩
        · have : orient sqP2 sqP0 sqP3 = -1 := by simp [orient_eq, sqP0, sqP2, sqP3]
          linarith
        · linarith [orient_sq_012]
    · rcases hp with rfl | rfl | rfl | rfl
      · simp
      · exfalso
        have h1 : orient sqP0 sqP2 sqP3 ≠ 0 := by rw [orient_sq_023]; norm_num
        rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton,
          mem_convexHull_triple_iff_orient h1] at hphull
        rcases hphull with ⟨_, _, _, h02⟩ | ⟨hneg, _, _, _⟩
        · have : orient sqP0 sqP2 sqP1 = -1 := by simp [orient_eq, sqP0, sqP1, sqP2]
          linarith
        · linarith [orient_sq_023]
      · simp
      · simp
  · intro t₁ ht₁ t₂ ht₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht₁ ht₂
    have hside : orient sqP0 sqP2 sqP1 * orient sqP0 sqP2 sqP3 < 0 := by
      simp [orient_eq, sqP0, sqP1, sqP2, sqP3]
    have hinter_set : ({sqP0, sqP1, sqP2} : Finset _) ∩ {sqP0, sqP2, sqP3} = {sqP0, sqP2} := by
      ext p; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, h2⟩
        · exact Or.inl rfl
        · rcases h2 with h | h | h
          · exact absurd h.symm sqP0_ne_sqP1
          · exact absurd h sqP1_ne_sqP2
          · exact absurd h sqP1_ne_sqP3
        · exact Or.inr rfl
      · rintro (rfl | rfl) <;> simp
    have htri1 : ({sqP0, sqP1, sqP2} : Set _) = {sqP0, sqP2, sqP1} := by ext x; simp [or_comm]
    rcases ht₁ with rfl | rfl <;> rcases ht₂ with rfl | rfl
    · simp
    · rw [hinter_set]
      simpa only [Finset.coe_insert, Finset.coe_singleton, htri1] using convexQuad_inter_eq hside
    · rw [Finset.inter_comm, hinter_set, Set.inter_comm]
      simpa only [Finset.coe_insert, Finset.coe_singleton, htri1] using convexQuad_inter_eq hside
    · simp
  · apply Set.Subset.antisymm
    · refine Set.iUnion₂_subset fun t ht ↦ convexHull_mono fun p hp ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;>
      · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hp
        simp only [unitSquarePts, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        rcases hp with rfl | rfl | rfl <;> simp
    · intro p hp
      have hpts : (unitSquarePts : Set _) = {sqP0, sqP1, sqP2, sqP3} := by
        simp [unitSquarePts]
      rw [hpts] at hp
      rcases convexHull_quad_subset_union sq_diags_cross hp with h1 | h2
      · refine Set.mem_iUnion₂.mpr ⟨{sqP0, sqP1, sqP2}, by simp, ?_⟩
        have hs : ({sqP0, sqP2, sqP1} : Set _) = {sqP0, sqP1, sqP2} := by
          ext x; simp [or_comm]
        simpa [hs] using h1
      · refine Set.mem_iUnion₂.mpr ⟨{sqP0, sqP2, sqP3}, by simp, ?_⟩
        simpa using h2

/-- Second triangulation of `unitSquarePts`, obtained from `unitSquareTri02` by flipping
`s(sqP0, sqP2)` to `s(sqP1, sqP3)`. -/
noncomputable def unitSquareTri13 : PlanarTriangulation unitSquarePts := by
  classical
  have h1 : ({sqP0, sqP2, sqP1} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ unitSquareTri02.tris := by
    have heq : ({sqP0, sqP2, sqP1} : Finset _) = {sqP0, sqP1, sqP2} := by
      ext x; simp [or_comm]
    rw [heq]; simp [unitSquareTri02]
  have h2 : ({sqP0, sqP2, sqP3} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ unitSquareTri02.tris := by
    simp [unitSquareTri02]
  exact unitSquareTri02.unitFlip unitSquare_generalPosition h1 h2 sq_diags_cross

/-- `unitSquareTri02` and `unitSquareTri13` are related by a genuine unit flip replacing
`s(sqP0, sqP2)` with `s(sqP1, sqP3)`. -/
theorem unitSquare_isUnitFlip :
    IsUnitFlip unitSquareTri02 unitSquareTri13 s(sqP0, sqP2) s(sqP1, sqP3) := by
  classical
  have h1 : ({sqP0, sqP2, sqP1} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ unitSquareTri02.tris := by
    have heq : ({sqP0, sqP2, sqP1} : Finset _) = {sqP0, sqP1, sqP2} := by
      ext x; simp [or_comm]
    rw [heq]; simp [unitSquareTri02]
  have h2 : ({sqP0, sqP2, sqP3} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ unitSquareTri02.tris := by
    simp [unitSquareTri02]
  have h02_in : s(sqP0, sqP2) ∈ unitSquareTri02.edges :=
    unitSquareTri02.mk_mem_edges_iff.mpr ⟨sqP0_ne_sqP2, _, h2, by simp, by simp⟩
  have hcr : EdgeCrosses s(sqP0, sqP2) s(sqP1, sqP3) := (edgeCrosses_mk ..).mpr sq_diags_cross
  have h13_not : s(sqP1, sqP3) ∉ unitSquareTri02.edges :=
    fun h ↦ unitSquareTri02.edges_noncrossing h02_in h hcr
  refine ⟨h02_in, h13_not, hcr, ?_⟩
  simpa [unitSquareTri13] using
    unitSquareTri02.unitFlip_edges unitSquare_generalPosition h1 h2 sq_diags_cross

/-- `unitSquareTri02` and `unitSquareTri13` are distinct triangulations of `unitSquarePts`. -/
theorem unitSquare_tri_ne : unitSquareTri02 ≠ unitSquareTri13 := by
  intro heq
  obtain ⟨h02, h13_not, _, hed⟩ := unitSquare_isUnitFlip
  have h13_in : s(sqP1, sqP3) ∈ unitSquareTri13.edges := by rw [hed]; simp
  exact h13_not (heq ▸ h13_in)

/-- Exact parallel flip distance `flipDist unitSquareTri02 unitSquareTri13 = 1`. -/
theorem unitSquare_flipDist_eq_one : flipDist unitSquareTri02 unitSquareTri13 = 1 := by
  have hle : flipDist unitSquareTri02 unitSquareTri13 ≤ 1 :=
    flipDist_le (FlipPath.single unitSquare_isUnitFlip.isParallelFlip)
  have hne0 : flipDist unitSquareTri02 unitSquareTri13 ≠ 0 := by
    intro h0
    obtain ⟨P⟩ := exists_shortest_flipPath
      ⟨1, ⟨FlipPath.single unitSquare_isUnitFlip.isParallelFlip⟩⟩
    rw [h0] at P
    exact unitSquare_tri_ne (P.start_eq.symm.trans P.end_eq)
  omega

/-- Exact crossing count `unitSquareTri02.crossingCount s(sqP1, sqP3) = 1` and
`unitSquareTri13.crossingCount s(sqP1, sqP3) = 0`, witnessing Theorem 1 and Theorem 7. -/
theorem unitSquare_crossingCount_witness :
    unitSquareTri02.crossingCount s(sqP1, sqP3) = 1 ∧
      unitSquareTri13.crossingCount s(sqP1, sqP3) = 0 := by
  classical
  obtain ⟨h02_in, _, hcr, hed⟩ := unitSquare_isUnitFlip
  have h13_in : s(sqP1, sqP3) ∈ unitSquareTri13.edges := by rw [hed]; simp
  refine ⟨?_, unitSquareTri13.crossingCount_eq_zero_of_mem_edges h13_in⟩
  rw [PlanarTriangulation.crossingCount_eq_card_crossingEdges]
  have hset : unitSquareTri02.crossingEdges s(sqP1, sqP3) = {s(sqP0, sqP2)} := by
    ext e
    rw [unitSquareTri02.mem_crossingEdges_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨he_in, he_cr⟩
      by_contra hne
      have he_in13 : e ∈ unitSquareTri13.edges := by
        rw [hed]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, he_in⟩)
      exact unitSquareTri13.edges_noncrossing h13_in he_in13 he_cr
    · rintro rfl
      exact ⟨h02_in, hcr.symm⟩
  rw [hset, Finset.card_singleton]

/-- Exact edge insertion distance `edgeInsertionDist unitSquareTri02 s(sqP1, sqP3) = 1`, witnessing
`edgeInsertionDist_ge_clog_two` and `minRewriteLen_crossingString_le_edgeInsertionDist`. -/
theorem unitSquare_edgeInsertionDist_eq_one :
    edgeInsertionDist unitSquareTri02 s(sqP1, sqP3) = 1 := by
  obtain ⟨_, h13_not, _, hed⟩ := unitSquare_isUnitFlip
  have h13_in : s(sqP1, sqP3) ∈ unitSquareTri13.edges := by rw [hed]; simp
  have hle : edgeInsertionDist unitSquareTri02 s(sqP1, sqP3) ≤ 1 :=
    edgeInsertionDist_le h13_in (FlipPath.single unitSquare_isUnitFlip.isParallelFlip)
  have hge : 1 ≤ edgeInsertionDist unitSquareTri02 s(sqP1, sqP3) := by
    have hlog := edgeInsertionDist_ge_clog_two unitSquare_generalPosition (T₀ := unitSquareTri02)
      (a := sqP1) (b := sqP3) (by simp [unitSquarePts]) (by simp [unitSquarePts])
      ⟨1, unitSquareTri13, h13_in, ⟨FlipPath.single unitSquare_isUnitFlip.isParallelFlip⟩⟩
    rw [unitSquare_crossingCount_witness.1] at hlog
    have hclog : Nat.clog 2 2 = 1 := by decide
    rwa [hclog] at hlog
  omega

/-! ### Sharp Theorem 2 (Cycle Packing) and SAT Formulation Witnesses -/

/-- Concrete 2-triangulation CG:SHOP 2026 reconfiguration instance on the unit square. -/
@[expose] noncomputable def unitSquareInstance : ReconfigInstance where
  pts := unitSquarePts
  generalPosition := unitSquare_generalPosition
  numInputs := 2
  inputs := ![unitSquareTri02, unitSquareTri13]

/-- Optimal solution to `unitSquareInstance` with center `unitSquareTri02` and objective `1`. -/
noncomputable def unitSquareSolution : ReconfigSolution unitSquareInstance where
  center := unitSquareTri02
  lengths := ![0, 1]
  paths := fun i ↦
    match i with
    | ⟨0, _⟩ => FlipPath.refl unitSquareTri02
    | ⟨1, _⟩ =>
        (FlipPath.single unitSquare_isUnitFlip.isParallelFlip).symm unitSquare_generalPosition

/-- **Sharp Theorem 2 witness**: on `unitSquareInstance`, the strict 2-cycle packing
`E = {(0, 1), (1, 0)}` has length `2 = 2 * unitSquareSolution.objectiveValue`, certifying
optimality of `unitSquareSolution` over all reconfiguration solutions. -/
theorem unitSquare_cyclePacking_sharp :
    let E : Finset (Fin 2 × Fin 2) := {(0, 1), (1, 0)}
    IsStrictCyclePacking 2 E ∧
    cyclePackingLength unitSquareInstance E = 2 ∧
    unitSquareSolution.objectiveValue = 1 ∧
    ∀ sol' : ReconfigSolution unitSquareInstance,
      unitSquareSolution.objectiveValue ≤ sol'.objectiveValue := by
  intro E
  have hstrict : IsStrictCyclePacking 2 E :=
    isStrictCyclePacking_twoCycle (by decide : (0 : Fin 2) ≠ 1)
  have hlen : cyclePackingLength unitSquareInstance E = 2 := by
    have hne : ((0 : Fin 2), (1 : Fin 2)) ≠ ((1 : Fin 2), (0 : Fin 2)) := by decide
    refine (cyclePackingLength_pair unitSquareInstance (a := ((0 : Fin 2), (1 : Fin 2)))
      (b := ((1 : Fin 2), (0 : Fin 2))) hne).trans ?_
    simp only [unitSquareInstance, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [flipDist_symm unitSquare_generalPosition unitSquareTri13 unitSquareTri02,
      unitSquare_flipDist_eq_one]
  have hobj : unitSquareSolution.objectiveValue = 1 := by
    change ∑ i : Fin 2, ![0, 1] i = 1
    simp [Fin.sum_univ_two]
  refine ⟨hstrict, hlen, hobj, fun sol' ↦ ?_⟩
  exact objectiveValue_le_of_eq_ceil_half_cyclePacking unitSquareSolution hstrict.1
    (by omega) sol'

/-- **Joint satisfiability and unsatisfiability witnesses** for Path SAT (`pathSAT`), Theorem 1
Pruned Path SAT (`prunedPathSAT`), Solution SAT (`solutionSAT`), and Happy Edges SAT
(`happyFullPathSAT`). -/
theorem unitSquare_sat_witnesses :
    (pathSAT unitSquareTri02 unitSquareTri13 1).Satisfiable ∧
    ¬ (pathSAT unitSquareTri02 unitSquareTri13 0).Satisfiable ∧
    (prunedPathSAT unitSquareTri02 unitSquareTri13 1).Satisfiable ∧
    (solutionSAT unitSquareInstance ![0, 1]).Satisfiable ∧
    ¬ (solutionSAT unitSquareInstance ![0, 0]).Satisfiable ∧
    (happyFullPathSAT unitSquareTri02 unitSquareTri13 1).Satisfiable := by
  have hP1 : Nonempty (FlipPath unitSquareTri02 unitSquareTri13 1) :=
    ⟨FlipPath.single unitSquare_isUnitFlip.isParallelFlip⟩
  have hnoP0 : ¬ Nonempty (FlipPath unitSquareTri02 unitSquareTri13 0) := by
    rintro ⟨P⟩
    exact unitSquare_tri_ne (P.start_eq.symm.trans P.end_eq)
  have hpos : 0 < unitSquareInstance.numInputs := by decide
  refine ⟨(pathSAT_satisfiable_iff unitSquare_generalPosition _ _ 1).mpr hP1,
    fun h ↦ hnoP0 ((pathSAT_satisfiable_iff unitSquare_generalPosition _ _ 0).mp h),
    (prunedPathSAT_satisfiable_iff unitSquare_generalPosition _ _ 1).mpr hP1,
    (solutionSAT_satisfiable_iff unitSquareInstance ![0, 1] hpos).mpr
      ⟨unitSquareSolution, rfl⟩,
    ?_, ?_⟩
  · intro hsat
    obtain ⟨sol, hlen⟩ := (solutionSAT_satisfiable_iff unitSquareInstance ![0, 0] hpos).mp hsat
    have h0 : sol.lengths (0 : Fin 2) = 0 := congrFun hlen (0 : Fin 2)
    have h1 : sol.lengths (1 : Fin 2) = 0 := congrFun hlen (1 : Fin 2)
    have hc0 : unitSquareTri02 = sol.center := by
      have P0 := sol.paths (0 : Fin 2)
      rw [h0] at P0
      exact P0.start_eq.symm.trans P0.end_eq
    have hc1 : unitSquareTri13 = sol.center := by
      have P1 := sol.paths (1 : Fin 2)
      rw [h1] at P1
      exact P1.start_eq.symm.trans P1.end_eq
    exact unitSquare_tri_ne (hc0.trans hc1.symm)
  · rw [happyFullPathSAT_satisfiable_iff_monotone unitSquare_generalPosition]
    refine ⟨FlipPath.single unitSquare_isUnitFlip.isParallelFlip, fun i e heℓ h0 ↦ ?_,
      fun i e he0 hnot h1 ↦ ?_⟩
    · fin_cases i; exact heℓ
    · fin_cases i; exact hnot he0

/-! ### Crossing-String Witnesses (Theorem 4, Corollary 5, Corollary 6) -/

/-- Non-degenerate length-4 well-formed crossing string `◁▼▲▷` witnessing the sharp repair of
Corollary 6 (`exists_shortest_first_twoExtreme`). -/
theorem crossingString_len_four_witness :
    let s : List CrossingSym := [.left, .down, .up, .right]
    IsWellFormed s ∧
    4 ≤ s.length ∧
    ∃ s', NonIncTwoExtremeStep s s' ∧ minRewriteLen s = minRewriteLen s' + 1 := by
  intro s
  have hwf : IsWellFormed s := isWellFormed_of_interior (w := [.down, .up]) (by decide)
  have h4 : 4 ≤ s.length := by decide
  exact ⟨hwf, h4, exists_shortest_first_twoExtreme hwf h4⟩

end Papers.arxiv_2603_21293
