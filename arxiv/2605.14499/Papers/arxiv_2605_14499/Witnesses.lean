module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajiv Raman, Siddhartha Sarkar, Jatin
   Yadav, "Hitting Axis-Parallel Segments with Weighted Points", arXiv:2605.14499,
   https://arxiv.org/abs/2605.14499. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14499.Defs
public import Papers.arxiv_2605_14499.DirGeometry
public import Papers.arxiv_2605_14499.Directions
public import Papers.arxiv_2605_14499.GridPlanar
public import Papers.arxiv_2605_14499.PlanarSeparator
public import Papers.arxiv_2605_14499.KRestrictedExchange
public import Papers.arxiv_2605_14499.KRestrictedPTAS
public import Papers.arxiv_2605_14499.APXHardnessDefs
public import Papers.arxiv_2605_14499.ThreeSlopeLineCover

import Mathlib.Tactic.NormNum

/-!
# Non-Degenerate Joint Non-Vacuity Witnesses

Provides unconditional, concrete, non-degenerate (`card ≥ 2`, non-uniform positive weights,
genuine geometric intersections and cubic-graph/SAT incidence structure) witnesses for every
custom instance structure and complexity input carrier defined in `Papers.arxiv_2605_14499`.
-/

public section

namespace Papers.arxiv_2605_14499

/-- Concrete 2×2 crossing grid `AxisParallelInstance` with 4 points, non-uniform positive weights,
2 horizontal segments, and 2 vertical segments; it is 2-restricted. -/
theorem witness_axisParallelInstance :
    ∃ inst : AxisParallelInstance,
      inst.points.card = 4 ∧ inst.horSegs.card = 2 ∧ inst.vertSegs.card = 2 ∧
      IsKRestricted inst 2 := by
  classical
  let h0 : HorSeg := ⟨0, 0, 1, by norm_num⟩
  let h1 : HorSeg := ⟨1, 0, 1, by norm_num⟩
  let v0 : VertSeg := ⟨0, 0, 1, by norm_num⟩
  let v1 : VertSeg := ⟨1, 0, 1, by norm_num⟩
  let P : Finset (ℝ × ℝ) := {(0, 0), (1, 0), (0, 1), (1, 1)}
  let inst : AxisParallelInstance :=
    { points := P
      weight := fun p => 1 + p.1 + 2 * p.2
      weight_nonneg := by
        intro p hp
        simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> norm_num
      horSegs := {h0, h1}
      vertSegs := {v0, v1}
      hor_nonempty := by
        intro s hs
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl
        · exact ⟨(0, 0), by simp [P], ⟨by norm_num [h0], by norm_num [h0], by norm_num [h0]⟩⟩
        · exact ⟨(0, 1), by simp [P], ⟨by norm_num [h1], by norm_num [h1], by norm_num [h1]⟩⟩
      vert_nonempty := by
        intro s hs
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl
        · exact ⟨(0, 0), by simp [P], ⟨by norm_num [v0], by norm_num [v0], by norm_num [v0]⟩⟩
        · exact ⟨(1, 0), by simp [P], ⟨by norm_num [v1], by norm_num [v1], by norm_num [v1]⟩⟩ }
  refine ⟨inst, ?_, ?_, ?_, ?_⟩
  · simp only [inst, P]
    rw [Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num), Finset.card_singleton]
  · simp only [inst]
    rw [Finset.card_insert_of_notMem, Finset.card_singleton]
    intro heq
    have h := congrArg HorSeg.y (Finset.mem_singleton.mp heq)
    norm_num [h0, h1] at h
  · simp only [inst]
    rw [Finset.card_insert_of_notMem, Finset.card_singleton]
    intro heq
    have h := congrArg VertSeg.x (Finset.mem_singleton.mp heq)
    norm_num [v0, v1] at h
  · rw [isKRestricted_iff]
    refine ⟨fun h _ => ⟨{(0 : ℝ), 1}, Finset.card_le_two, fun v hv _ => ?_⟩,
      fun v _ => ⟨{(0 : ℝ), 1}, Finset.card_le_two, fun h hh _ => ?_⟩⟩
    · simp only [inst, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> simp [v0, v1]
    · simp only [inst, Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl <;> simp [h0, h1]

/-- Concrete non-degenerate `HorSegVertLineInstance` with 4 points, 2 horizontal segments, and
2 vertical lines with non-uniform positive weights. -/
theorem witness_horSegVertLineInstance :
    ∃ inst : HorSegVertLineInstance,
      inst.points.card = 4 ∧ inst.horSegs.card = 2 ∧ inst.vertLines.card = 2 := by
  classical
  let h0 : HorSeg := ⟨0, 0, 1, by norm_num⟩
  let h1 : HorSeg := ⟨1, 0, 1, by norm_num⟩
  let l0 : VertLine := ⟨0⟩
  let l1 : VertLine := ⟨1⟩
  let P : Finset (ℝ × ℝ) := {(0, 0), (1, 0), (0, 1), (1, 1)}
  let inst : HorSegVertLineInstance :=
    { points := P
      weight := fun p => 2 + p.1 + 3 * p.2
      weight_nonneg := by
        intro p hp
        simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> norm_num
      horSegs := {h0, h1}
      vertLines := {l0, l1}
      hor_nonempty := by
        intro s hs
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl
        · exact ⟨(0, 0), by simp [P], ⟨by norm_num [h0], by norm_num [h0], by norm_num [h0]⟩⟩
        · exact ⟨(0, 1), by simp [P], ⟨by norm_num [h1], by norm_num [h1], by norm_num [h1]⟩⟩
      vert_nonempty := by
        intro l hl
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl
        · exact ⟨(0, 0), by simp [P], rfl⟩
        · exact ⟨(1, 0), by simp [P], rfl⟩ }
  refine ⟨inst, ?_, ?_, ?_⟩
  · simp only [inst, P]
    rw [Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num), Finset.card_singleton]
  · simp only [inst]
    rw [Finset.card_insert_of_notMem, Finset.card_singleton]
    intro heq
    have h := congrArg HorSeg.y (Finset.mem_singleton.mp heq)
    norm_num [h0, h1] at h
  · simp only [inst]
    rw [Finset.card_insert_of_notMem, Finset.card_singleton]
    intro heq
    have h := congrArg VertLine.x (Finset.mem_singleton.mp heq)
    norm_num [l0, l1] at h

/-- Concrete non-degenerate `DOrientInstance` with `d = 3` pairwise non-parallel orientations
`(1, 0)`, `(0, 1)`, `(1, 1)`, 3 points, and non-empty segment families in every orientation. -/
theorem witness_dOrientInstance :
    ∃ inst : DOrientInstance,
      inst.d = 3 ∧ inst.points.card = 3 ∧ ∀ r : Fin inst.d, (inst.segs r).Nonempty := by
  classical
  let d0 : Dir2D := ⟨1, 0, Or.inl one_ne_zero⟩
  let d1 : Dir2D := ⟨0, 1, Or.inr one_ne_zero⟩
  let d2 : Dir2D := ⟨1, 1, Or.inl one_ne_zero⟩
  let dirs : Fin 3 → Dir2D := ![d0, d1, d2]
  let p0 : ℝ × ℝ := d0.fromFrame 0 0
  let p1 : ℝ × ℝ := d0.fromFrame 1 0
  let p2 : ℝ × ℝ := d0.fromFrame 2 0
  let s0 : DirSeg := ⟨d0, d0.perp p0, d0.para p0, d0.para p0 + 1, by linarith⟩
  let s1 : DirSeg := ⟨d1, d1.perp p1, d1.para p1, d1.para p1 + 1, by linarith⟩
  let s2 : DirSeg := ⟨d2, d2.perp p2, d2.para p2, d2.para p2 + 1, by linarith⟩
  let P : Finset (ℝ × ℝ) := {p0, p1, p2}
  let inst : DOrientInstance :=
    { d := 3
      hd := by omega
      dirs := dirs
      dirs_nonparallel := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp [dirs, d0, d1, d2] at hij ⊢
      points := P
      weight := fun p => 1 + (d0.perp p) ^ 2
      weight_nonneg := fun _ _ => by positivity
      segs := ![{s0}, {s1}, {s2}]
      segs_dir := by
        intro r s hs
        fin_cases r <;> simp [dirs, s0, s1, s2] at hs ⊢ <;> simp [hs]
      segs_nonempty := by
        intro r s hs
        fin_cases r
        · simp only [Fin.zero_eta, Matrix.cons_val_zero, Finset.mem_singleton] at hs
          subst hs
          exact ⟨p0, by simp [P], (DirSeg.contains_iff s0 p0).mpr ⟨rfl, le_rfl, by linarith⟩⟩
        · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
            Finset.mem_singleton] at hs
          subst hs
          exact ⟨p1, by simp [P], (DirSeg.contains_iff s1 p1).mpr ⟨rfl, le_rfl, by linarith⟩⟩
        · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
            Finset.mem_singleton] at hs
          subst hs
          exact ⟨p2, by simp [P], (DirSeg.contains_iff s2 p2).mpr ⟨rfl, le_rfl, by linarith⟩⟩ }
  have hp01 : p0 ≠ p1 := fun h => by
    have := congrArg d0.perp h
    simp [p0, p1, Dir2D.perp_fromFrame] at this
  have hp02 : p0 ≠ p2 := fun h => by
    have := congrArg d0.perp h
    simp [p0, p2, Dir2D.perp_fromFrame] at this
  have hp12 : p1 ≠ p2 := fun h => by
    have := congrArg d0.perp h
    simp [p1, p2, Dir2D.perp_fromFrame] at this
  refine ⟨inst, rfl, ?_, fun r => ?_⟩
  · simp only [inst, P]
    rw [Finset.card_insert_of_notMem (by simp [hp01, hp02]),
      Finset.card_insert_of_notMem (by simp [hp12]), Finset.card_singleton]
  · fin_cases r <;> simp [inst]

/-- Concrete non-degenerate `UnionSegInstance` with `d = 2` orientations, `h = 2` segments per
object, 3 points, and 2 distinct composite objects. -/
theorem witness_unionSegInstance :
    ∃ inst : UnionSegInstance,
      inst.d = 2 ∧ inst.h = 2 ∧ inst.points.card = 3 ∧ inst.objects.card = 2 := by
  classical
  let d0 : Dir2D := ⟨1, 0, Or.inl one_ne_zero⟩
  let d1 : Dir2D := ⟨0, 1, Or.inr one_ne_zero⟩
  let dirs : Fin 2 → Dir2D := ![d0, d1]
  let p0 : ℝ × ℝ := d0.fromFrame 0 0
  let p1 : ℝ × ℝ := d0.fromFrame 1 0
  let p2 : ℝ × ℝ := d0.fromFrame 2 0
  let s0 : DirSeg := ⟨d0, 0, 0, 1, by norm_num⟩
  let s1 : DirSeg := ⟨d1, d1.perp p1, d1.para p1, d1.para p1 + 1, by linarith⟩
  let s2 : DirSeg := ⟨d0, 1, 0, 1, by norm_num⟩
  let O1 : Finset DirSeg := {s0, s1}
  let O2 : Finset DirSeg := {s1, s2}
  let P : Finset (ℝ × ℝ) := {p0, p1, p2}
  let inst : UnionSegInstance :=
    { d := 2
      hd := le_rfl
      h := 2
      hh := by omega
      dirs := dirs
      dirs_nonparallel := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp [dirs, d0, d1] at hij ⊢
      points := P
      weight := fun p => 1 + (d0.perp p) ^ 2
      weight_nonneg := fun _ _ => by positivity
      objects := {O1, O2}
      objects_card := by
        intro O hO
        simp only [Finset.mem_insert, Finset.mem_singleton] at hO
        rcases hO with rfl | rfl <;> exact Finset.card_le_two
      objects_dir := by
        intro O hO s hs
        simp only [Finset.mem_insert, Finset.mem_singleton] at hO
        rcases hO with rfl | rfl
        · simp only [O1, Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
        · simp only [O2, Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl
          · exact ⟨1, rfl⟩
          · exact ⟨0, rfl⟩
      objects_nonempty := by
        intro O hO
        simp only [Finset.mem_insert, Finset.mem_singleton] at hO
        rcases hO with rfl | rfl
        · refine ⟨p0, by simp [P], s0, by simp [O1], ?_⟩
          rw [DirSeg.contains_iff]
          simp [s0, p0, Dir2D.perp_fromFrame, Dir2D.para_fromFrame]
        · refine ⟨p1, by simp [P], s2, by simp [O2], ?_⟩
          rw [DirSeg.contains_iff]
          simp [s2, p1, Dir2D.perp_fromFrame, Dir2D.para_fromFrame] }
  have hp01 : p0 ≠ p1 := fun h => by
    have := congrArg d0.perp h
    simp [p0, p1, Dir2D.perp_fromFrame] at this
  have hp02 : p0 ≠ p2 := fun h => by
    have := congrArg d0.perp h
    simp [p0, p2, Dir2D.perp_fromFrame] at this
  have hp12 : p1 ≠ p2 := fun h => by
    have := congrArg d0.perp h
    simp [p1, p2, Dir2D.perp_fromFrame] at this
  refine ⟨inst, rfl, rfl, ?_, ?_⟩
  · simp only [inst, P]
    rw [Finset.card_insert_of_notMem (by simp [hp01, hp02]),
      Finset.card_insert_of_notMem (by simp [hp12]), Finset.card_singleton]
  · simp only [inst]
    rw [Finset.card_insert_of_notMem, Finset.card_singleton]
    intro heq
    have hmem : s0 ∈ O2 := by
      have : O1 = O2 := Finset.mem_singleton.mp heq
      rw [← this]; simp [O1]
    simp only [O2, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · have hdx := congrArg (fun s : DirSeg => s.dir.dx) h
      norm_num [s0, s1, d0, d1] at hdx
    · have hoff := congrArg DirSeg.offset h
      norm_num [s0, s2] at hoff

/-- Concrete non-degenerate `KRestrictedInput 2` with 4 points, 2 horizontal segments, and
2 vertical segments, witnessing non-vacuity of `kRestrictedHittingSetProblem_PTAS`. -/
theorem witness_kRestrictedInput :
    ∃ a : KRestrictedInput 2,
      a.1.1.length = 4 ∧ a.1.2.1.length = 2 ∧ a.1.2.2.length = 2 := by
  let pts : List DiscretePt := [(0, 0), (1, 0), (0, 1), (1, 1)]
  let hs : List DiscreteHorSeg := [(0, (0, 1)), (1, (0, 1))]
  let vs : List DiscreteVertSeg := [(0, (0, 1)), (1, (0, 1))]
  have hval : ValidKRestricted 2 (pts, (hs, vs)) := by
    refine ⟨by decide, ?_, ?_, ?_, ?_⟩
    · intro h hh
      simp only [hs, List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl
      · exact ⟨by decide, (0, 0), by simp [pts], by decide⟩
      · exact ⟨by decide, (0, 1), by simp [pts], by decide⟩
    · intro v hv
      simp only [vs, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact ⟨by decide, (0, 0), by simp [pts], by decide⟩
      · exact ⟨by decide, (1, 0), by simp [pts], by decide⟩
    · intro _ _
      refine ⟨{0, 1}, by decide, fun v hv _ => ?_⟩
      simp only [vs, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> decide
    · intro _ _
      refine ⟨{0, 1}, by decide, fun h hh _ => ?_⟩
      simp only [hs, List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl <;> decide
  exact ⟨⟨(pts, (hs, vs)), hval⟩, rfl, rfl, rfl⟩

/-- Concrete non-degenerate `Max2SAT3Input` (3 variables, 3 clauses) and its `max2SAT3ToHS` image
as a non-degenerate `HorSegVertLineDiscreteInput`. -/
theorem witness_max2SAT3_and_horSegVertLine :
    ∃ a : Max2SAT3Input,
      a.1.1 = 3 ∧ a.1.2.length = 3 ∧
      2 ≤ (max2SAT3ToHS a).1.1.length ∧
      2 ≤ (max2SAT3ToHS a).1.2.1.length ∧
      2 ≤ (max2SAT3ToHS a).1.2.2.length := by
  let cl : List Clause2 :=
    [((0, true), (1, false)), ((1, true), (2, false)), ((2, true), (0, true))]
  have hval : ValidMax2SAT3 (3, cl) := by
    refine ⟨?_, ?_⟩
    · intro c hc
      simp only [cl, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> decide
    · intro i hi
      interval_cases i <;> decide
  let a : Max2SAT3Input := ⟨(3, cl), hval⟩
  refine ⟨a, rfl, rfl, ?_, ?_, ?_⟩
  · have : (max2SAT3ToHS a).1.1.length = (max2SAT3ToHSRaw (3, cl)).1.length := rfl
    rw [this]; decide
  · have : (max2SAT3ToHS a).1.2.1.length = (max2SAT3ToHSRaw (3, cl)).2.1.length := rfl
    rw [this]; decide
  · have : (max2SAT3ToHS a).1.2.2.length = (max2SAT3ToHSRaw (3, cl)).2.2.length := rfl
    rw [this]; decide

/-- Concrete non-degenerate `Special3SCInput` (the cubic graph `K₄`, 4 vertices and 6 edges) and
its `special3SCTo3SLC` image as a non-degenerate `Discrete3SlopeLineCoverInput`. -/
theorem witness_special3SC_and_3SLC :
    ∃ a : Special3SCInput,
      a.1.1 = 6 ∧ a.1.2.length = 4 ∧
      2 ≤ (special3SCTo3SLC a).1.1.length ∧
      2 ≤ (special3SCTo3SLC a).1.2.length := by
  let verts : List EdgeTriple := [(0, (1, 2)), (0, (3, 4)), (1, (3, 5)), (2, (4, 5))]
  have hval : ValidSpecial3SC (6, verts) := by
    refine ⟨?_, ?_⟩
    · intro tri htri
      simp only [verts, List.mem_cons, List.not_mem_nil, or_false] at htri
      rcases htri with rfl | rfl | rfl | rfl <;> decide
    · intro r hr
      interval_cases r <;> decide
  let a : Special3SCInput := ⟨(6, verts), hval⟩
  refine ⟨a, rfl, rfl, ?_, ?_⟩
  · have : (special3SCTo3SLC a).1.1.length = (special3SCTo3SLCRaw (6, verts)).1.length := rfl
    rw [this]; decide
  · have : (special3SCTo3SLC a).1.2.length = (special3SCTo3SLCRaw (6, verts)).2.length := rfl
    rw [this]; decide

/-- Concrete non-degenerate witness for `exists_weighted_planar_separator` on the 3×3 grid graph
(9 vertices) with non-constant positive weights. -/
theorem witness_weighted_planar_separator :
    ∃ S : Finset (Fin 3 × Fin 3),
      (S.card : ℝ) ≤ 14 * Real.sqrt (Fintype.card (Fin 3 × Fin 3) : ℝ) ∧
      ∀ C : ((gridGraph 3 3).induce ((S : Set (Fin 3 × Fin 3))ᶜ)).ConnectedComponent,
        3 * (∑ v ∈ (Set.toFinite C.supp).toFinset, (v.1.1.val + v.1.2.val + 1)) ≤
          2 * (∑ v : Fin 3 × Fin 3, (v.1.val + v.2.val + 1)) :=
  exists_weighted_planar_separator (gridGraph 3 3) (gridGraph_isWagnerPlanar 3 3)
    (fun v => v.1.val + v.2.val + 1)

end Papers.arxiv_2605_14499
