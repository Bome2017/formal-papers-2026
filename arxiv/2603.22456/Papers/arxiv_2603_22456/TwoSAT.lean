module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Battini, Marko Milenković, "ETH
   Flippers Approach to Parallel Reconfiguration of Triangulations: SAT formulation and
   Heuristics", arXiv:2603.22456, https://arxiv.org/abs/2603.22456. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.TwoSAT
public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.CNF.TwoCNF
public import Papers.arxiv_2603_22456.Flips
public import Papers.arxiv_2603_22456.Geometry
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# 2-SAT Formulation for Distance-at-Most-One Center Triangulations

Formalizes Section 2 of `arXiv:2603.22456` (`main.tex:119-125`):
* General convex-polygon fan triangulations and a concrete 6-point circle hexagon witness
  (`hexPts`, `hexTriFan0`, `hexTriFan1`).
* The literal conflict-only 2-SAT clause family `conflictOnlyTwoSAT`: exact for a single
  triangulation (`m = 1`), together with a concrete compiling counterexample (`m = 2`, `n = 6`)
  showing that conflict-only clauses alone are satisfiable even when no center triangulation
  exists within parallel flip distance `1`.
* The sharp repaired 2-SAT formulation `centerOneStepTwoSAT` (adding linear-size 2-clauses
  linking each triangulation's flip variables to shared center-edge variables), proved to have
  clause width `≤ 2`, size `O(m · |E(T)|)`, exact equivalence with
  `∃ C, ∀ i, ParallelFlipReach hP 1 (T i) C`, membership in `Cslib.Complexity.TwoSAT`, and the
  implication-graph unsatisfiability characterization.

## Main definitions

* `Papers.arxiv_2603_22456.flippableQuads`, `Papers.arxiv_2603_22456.oneStepReachEdges`.
* `Papers.arxiv_2603_22456.fanTriangulation`: fan triangulation of any CCW convex `n`-gon.
* `Papers.arxiv_2603_22456.hexPts`, `Papers.arxiv_2603_22456.hexTriFan0`,
  `Papers.arxiv_2603_22456.hexTriFan1`.
* `Papers.arxiv_2603_22456.conflictOnlyTwoSAT`: literal Section 2 conflict-only 2-CNF.
* `Papers.arxiv_2603_22456.TwoSATVar`, `Papers.arxiv_2603_22456.centerOneStepTwoSAT`:
  complete repaired 2-SAT formulation for common distance-`≤ 1` center triangulations.

## Main results

* `Papers.arxiv_2603_22456.conflictOnlyTwoSAT_hex_counterexample`: concrete `m = 2`, `n = 6`
  counterexample to the literal conflict-only clause set (`main.tex:124`).
* `Papers.arxiv_2603_22456.centerOneStepTwoSAT_width_le_two`,
  `Papers.arxiv_2603_22456.centerOneStepTwoSAT_length_le`.
* `Papers.arxiv_2603_22456.centerOneStepTwoSAT_satisfiable_iff`,
  `Papers.arxiv_2603_22456.centerOneStepTwoSAT_mem_TwoSAT_iff`.
-/

public section

namespace Papers.arxiv_2603_22456

open Finset Cslib.Logic.PL

/-! ### Flippable quadrilaterals and 1-step reachable edges -/

/-- The finite set of all convex empty quadrilaterals flippable in a triangulation `T`. -/
noncomputable def flippableQuads {P : Finset Point2D} (T : Triangulation P) :
    Finset (ConvexEmptyQuad P) :=
  let _ := Classical.decPred (IsFlippableIn T)
  Finset.univ.filter (IsFlippableIn T)

theorem mem_flippableQuads {P : Finset Point2D} {T : Triangulation P} {q : ConvexEmptyQuad P} :
    q ∈ flippableQuads T ↔ IsFlippableIn T q := by
  classical
  simp [flippableQuads]

/-- Every flippable quadrilateral maps injectively to its present diagonal in `T`, so
`|flippableQuads T| ≤ |T.edgeFinset|`. -/
theorem card_flippableQuads_le_card_edgeFinset {P : Finset Point2D} (hP : InGeneralPosition P)
    (T : Triangulation P) : (flippableQuads T).card ≤ T.edgeFinset.card := by
  refine Finset.card_le_card_of_injOn (ConvexEmptyQuad.presentDiag T) ?_ ?_
  · intro q hq
    exact ((mem_flippableQuads.mp hq).presentDiag_spec hP).2
  · intro q₁ hq₁ q₂ hq₂ heq
    exact (mem_flippableQuads.mp hq₁).eq_of_presentDiag_eq hP (mem_flippableQuads.mp hq₂) heq

/-- All edges that can appear in a triangulation reachable from `T` in at most `1` parallel flip. -/
noncomputable def oneStepReachEdges {P : Finset Point2D} (T : Triangulation P) : Finset (Sym2 P) :=
  let _ := Classical.decEq (Sym2 P)
  T.edgeFinset ∪ (flippableQuads T).image (ConvexEmptyQuad.absentDiag T)

theorem card_oneStepReachEdges_le {P : Finset Point2D} (hP : InGeneralPosition P)
    (T : Triangulation P) : (oneStepReachEdges T).card ≤ 2 * T.edgeFinset.card := by
  classical
  calc (oneStepReachEdges T).card
      ≤ T.edgeFinset.card + ((flippableQuads T).image (ConvexEmptyQuad.absentDiag T)).card := by
        unfold oneStepReachEdges
        convert Finset.card_union_le T.edgeFinset
          ((flippableQuads T).image (ConvexEmptyQuad.absentDiag T))
    _ ≤ T.edgeFinset.card + (flippableQuads T).card := by
        gcongr; exact Finset.card_image_le
    _ ≤ T.edgeFinset.card + T.edgeFinset.card := by
        gcongr; exact card_flippableQuads_le_card_edgeFinset hP T
    _ = 2 * T.edgeFinset.card := by omega

theorem applyParallelFlip_edgeFinset_subset_oneStepReachEdges {P : Finset Point2D}
    (hP : InGeneralPosition P) (T : Triangulation P) (F : Finset (ConvexEmptyQuad P))
    (hF : IsValidParallelFlip T F) :
    (applyParallelFlip hP T F hF).edgeFinset ⊆ oneStepReachEdges T := by
  classical
  rw [applyParallelFlip_edgeFinset]
  intro e he
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_image, oneStepReachEdges] at he ⊢
  rcases he with ⟨heT, _⟩ | ⟨q, hqF, rfl⟩
  · exact Or.inl heT
  · exact Or.inr ⟨q, mem_flippableQuads.mpr (hF.flippable hqF), rfl⟩

/-- An edge absent from `T` that properly crosses two distinct edges of `T` cannot appear in any
triangulation at parallel flip distance `≤ 1` from `T`. -/
theorem not_mem_oneStepReachEdges_of_two_crossings {P : Finset Point2D} (hP : InGeneralPosition P)
    {T : Triangulation P} {e e₁ e₂ : Sym2 P} (hnot : e ∉ T.edgeFinset)
    (he₁ : e₁ ∈ T.edgeFinset) (he₂ : e₂ ∈ T.edgeFinset) (hne : e₁ ≠ e₂)
    (hc₁ : PEdgeCross e e₁) (hc₂ : PEdgeCross e e₂) :
    e ∉ oneStepReachEdges T := by
  classical
  simp only [oneStepReachEdges, Finset.mem_union, Finset.mem_image, not_or]
  refine ⟨hnot, ?_⟩
  rintro ⟨q, hq, rfl⟩
  have hqF := mem_flippableQuads.mp hq
  let T' := singleFlip hP T q hqF
  have hCF := (isCrossingFree_iff_not_edgeCross hP).mp T'.crossingFree
  have heT' : q.absentDiag T ∈ T'.edgeFinset := by
    rw [singleFlip_edgeFinset]; exact Finset.mem_insert_self _ _
  have h1_or_2 : e₁ ≠ q.presentDiag T ∨ e₂ ≠ q.presentDiag T := by
    by_contra h; push Not at h; exact hne (h.1.trans h.2.symm)
  rcases h1_or_2 with hne1 | hne2
  · have he₁T' : e₁ ∈ T'.edgeFinset := by
      rw [singleFlip_edgeFinset]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne1, he₁⟩)
    exact hCF _ (T'.mem_edgeFinset.mp heT') _ (T'.mem_edgeFinset.mp he₁T') hc₁
  · have he₂T' : e₂ ∈ T'.edgeFinset := by
      rw [singleFlip_edgeFinset]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne2, he₂⟩)
    exact hCF _ (T'.mem_edgeFinset.mp heT') _ (T'.mem_edgeFinset.mp he₂T') hc₂

/-- Parallel flip reachability in `1` step is equivalent to `ParallelFlipStep`. -/
theorem parallelFlipReach_one_iff {P : Finset Point2D} {hP : InGeneralPosition P}
    {T₁ T₂ : Triangulation P} :
    ParallelFlipReach hP 1 T₁ T₂ ↔ ParallelFlipStep hP T₁ T₂ := by
  constructor
  · intro h
    cases h with
    | step hstep hrest =>
      cases hrest with
      | refl => exact hstep
  · intro hstep
    exact ParallelFlipReach.step hstep (ParallelFlipReach.refl T₂)

/-! ### Fan triangulations of CCW convex polygons and concrete 6-point hexagon -/

/-- Simple graph of the fan triangulation from vertex `v 0` on a CCW-ordered convex `n`-gon
`v : Fin n ≃ P` (all chords from `v 0` plus consecutive boundary edges `(v i, v (i+1))`). -/
def fanSimpleGraph {P : Finset Point2D} {n : ℕ} (v : Fin n ≃ P) : SimpleGraph P where
  Adj x y :=
    x ≠ y ∧
      ((v.symm x).1 = 0 ∨ (v.symm y).1 = 0 ∨
       (v.symm x).1 + 1 = (v.symm y).1 ∨ (v.symm y).1 + 1 = (v.symm x).1)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun x h ↦ h.1 rfl⟩

/-- Every CCW-ordered convex `n`-gon (`n ≥ 3`) admits a fan triangulation from `v 0`. -/
noncomputable def fanTriangulation {P : Finset Point2D} (hP : InGeneralPosition P)
    {n : ℕ} (hn : 3 ≤ n) (v : Fin n ≃ P)
    (hccw : ∀ i j k : Fin n, i < j → j < k → 0 < orient2d (v i).1 (v j).1 (v k).1) :
    Triangulation P := by
  have hconsec_ch : ∀ i j : Fin n, i.1 + 1 = j.1 → IsConvexHullEdge P s(v i, v j) := by
    intro i j hij
    have hne : v i ≠ v j := fun h ↦ by
      have := v.injective h; omega
    rw [isConvexHullEdge_mk_iff]
    refine ⟨hne, Or.inl fun r hri hrj ↦ ?_⟩
    let k := v.symm r
    have hrk : r = v k := (v.apply_symm_apply r).symm
    have hki : k ≠ i := fun h ↦ hri (hrk.trans (congrArg v h))
    have hkj : k ≠ j := fun h ↦ hrj (hrk.trans (congrArg v h))
    rw [hrk]
    rcases lt_or_gt_of_ne (show k.1 ≠ i.1 from fun h ↦ hki (Fin.ext h)) with hlt | hgt
    · rw [← orient2d_cyclic]; exact hccw k i j hlt (by omega)
    · have hjk : j < k := by
        change j.1 < k.1
        have : k.1 ≠ j.1 := fun h ↦ hkj (Fin.ext h)
        omega
      exact hccw i j k (by omega) hjk
  have hCF : IsCrossingFree P (fanSimpleGraph v) := by
    rw [isCrossingFree_iff_not_edgeCross hP]
    intro e₁ he₁ e₂ he₂ hcr
    induction e₁ using Sym2.ind with | _ a b =>
    induction e₂ using Sym2.ind with | _ c d =>
    have hcr' : SegCross a.1 b.1 c.1 d.1 := pEdgeCross_mk_iff.mp hcr
    rcases he₁ with ⟨_, ha0 | hb0 | hab1 | hba1⟩
    · rcases he₂ with ⟨_, hc0 | hd0 | hcd1 | hdc1⟩
      · exact hcr'.ne_ac (congrArg Subtype.val (v.symm.injective (Fin.ext (ha0.trans hc0.symm))))
      · exact hcr'.ne_ad (congrArg Subtype.val (v.symm.injective (Fin.ext (ha0.trans hd0.symm))))
      · have hch := hconsec_ch (v.symm c) (v.symm d) hcd1
        rw [v.apply_symm_apply, v.apply_symm_apply] at hch
        exact hch.not_pEdgeCross (pEdgeCross_symm hcr)
      · have hch := hconsec_ch (v.symm d) (v.symm c) hdc1
        rw [v.apply_symm_apply, v.apply_symm_apply, Sym2.eq_swap] at hch
        exact hch.not_pEdgeCross (pEdgeCross_symm hcr)
    · rcases he₂ with ⟨_, hc0 | hd0 | hcd1 | hdc1⟩
      · exact hcr'.ne_bc (congrArg Subtype.val (v.symm.injective (Fin.ext (hb0.trans hc0.symm))))
      · exact hcr'.ne_bd (congrArg Subtype.val (v.symm.injective (Fin.ext (hb0.trans hd0.symm))))
      · have hch := hconsec_ch (v.symm c) (v.symm d) hcd1
        rw [v.apply_symm_apply, v.apply_symm_apply] at hch
        exact hch.not_pEdgeCross (pEdgeCross_symm hcr)
      · have hch := hconsec_ch (v.symm d) (v.symm c) hdc1
        rw [v.apply_symm_apply, v.apply_symm_apply, Sym2.eq_swap] at hch
        exact hch.not_pEdgeCross (pEdgeCross_symm hcr)
    · have hch := hconsec_ch (v.symm a) (v.symm b) hab1
      rw [v.apply_symm_apply, v.apply_symm_apply] at hch
      exact hch.not_pEdgeCross hcr
    · have hch := hconsec_ch (v.symm b) (v.symm a) hba1
      rw [v.apply_symm_apply, v.apply_symm_apply, Sym2.eq_swap] at hch
      exact hch.not_pEdgeCross hcr
  refine ⟨fanSimpleGraph v, hCF, fun H hGH hHCF ↦ ?_⟩
  ext x y
  constructor
  · intro hxy
    by_contra hnot
    have hne : x ≠ y := H.ne_of_adj hxy
    let i := v.symm x
    let j := v.symm y
    have hij_ne : i ≠ j := fun h ↦ hne (v.symm.injective h)
    have hmain : ∀ a b : Fin n, a < b → H.Adj (v a) (v b) → ¬ (fanSimpleGraph v).Adj (v a) (v b) →
        False := by
      intro a b hab hadj hna
      have h0a : 0 < a.1 := by
        by_contra h; apply hna
        exact ⟨fun heq ↦ ne_of_lt hab (v.injective heq), Or.inl (by simp; omega)⟩
      have hab2 : a.1 + 1 < b.1 := by
        by_contra h; apply hna
        refine ⟨fun heq ↦ ne_of_lt hab (v.injective heq), Or.inr (Or.inr (Or.inl ?_))⟩
        simp; omega
      let z : Fin n := ⟨0, by omega⟩
      let k : Fin n := ⟨a.1 + 1, by omega⟩
      have hzk_adj : (fanSimpleGraph v).Adj (v z) (v k) := by
        refine ⟨fun h ↦ by have := congrArg Fin.val (v.injective h); simp [z, k] at this, Or.inl ?_⟩
        simp [z]
      have hzk_H : s(v z, v k) ∈ H.edgeSet := SimpleGraph.edgeSet_mono hGH hzk_adj
      have hcr : PEdgeCross s(v z, v k) s(v a, v b) := by
        rw [pEdgeCross_mk_iff]
        apply segCross_of_ccw
        · exact hccw z a k (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega))
        · exact hccw a k b (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega))
        · rw [← orient2d_cyclic]
          exact hccw z k b (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega))
        · rw [orient2d_cyclic]
          exact hccw z a b (Fin.mk_lt_mk.mpr (by omega)) hab
      exact (isCrossingFree_iff_not_edgeCross hP).mp hHCF _ hzk_H _ hadj hcr
    rcases lt_or_gt_of_ne hij_ne with hij | hji
    · exact hmain i j hij (by simpa [i, j] using hxy) (by simpa [i, j] using hnot)
    · exact hmain j i hji (by simpa [i, j] using hxy.symm)
        (fun h ↦ hnot (by simpa [i, j] using h.symm))
  · exact fun h ↦ hGH h

theorem mem_fanTriangulation_edgeFinset {P : Finset Point2D} (hP : InGeneralPosition P)
    {n : ℕ} (hn : 3 ≤ n) (v : Fin n ≃ P)
    (hccw : ∀ i j k : Fin n, i < j → j < k → 0 < orient2d (v i).1 (v j).1 (v k).1)
    {x y : P} :
    s(x, y) ∈ (fanTriangulation hP hn v hccw).edgeFinset ↔
      x ≠ y ∧ ((v.symm x).1 = 0 ∨ (v.symm y).1 = 0 ∨
        (v.symm x).1 + 1 = (v.symm y).1 ∨ (v.symm y).1 + 1 = (v.symm x).1) := by
  rw [Triangulation.mem_edgeFinset]
  rfl

/-- Cyclic shift of a CCW-ordered convex `n`-gon by `+1` preserves strict CCW order. -/
theorem ccw_cyclic_shift {P : Finset Point2D} {n : ℕ} [NeZero n] (v : Fin n ≃ P)
    (hccw : ∀ i j k : Fin n, i < j → j < k → 0 < orient2d (v i).1 (v j).1 (v k).1) :
    let rot : Fin n ≃ Fin n :=
      { toFun := fun i ↦ i + 1
        invFun := fun i ↦ i - 1
        left_inv := fun i ↦ add_sub_cancel_right i 1
        right_inv := fun i ↦ sub_add_cancel i 1 }
    ∀ i j k : Fin n, i < j → j < k →
      0 < orient2d (v (rot i)).1 (v (rot j)).1 (v (rot k)).1 := by
  intro rot i j k hij hjk
  have hn : 3 ≤ n := by
    have h1 : i.1 < j.1 := hij
    have h2 : j.1 < k.1 := hjk
    have h3 : k.1 < n := k.2
    omega
  have h1n : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
  have hi : (rot i).1 = i.1 + 1 := by
    change (i.1 + 1 % n) % n = i.1 + 1
    rw [h1n, Nat.mod_eq_of_lt (by omega)]
  have hj : (rot j).1 = j.1 + 1 := by
    change (j.1 + 1 % n) % n = j.1 + 1
    rw [h1n, Nat.mod_eq_of_lt (by omega)]
  by_cases hk_last : k.1 + 1 = n
  · have hk0 : (rot k).1 = 0 := by
      change (k.1 + 1 % n) % n = 0
      rw [h1n, hk_last, Nat.mod_self]
    rw [← orient2d_cyclic]
    exact hccw (rot k) (rot i) (rot j) (by change (rot k).1 < (rot i).1; omega)
      (by change (rot i).1 < (rot j).1; omega)
  · have hk : (rot k).1 = k.1 + 1 := by
      change (k.1 + 1 % n) % n = k.1 + 1
      rw [h1n, Nat.mod_eq_of_lt (by omega)]
    exact hccw (rot i) (rot j) (rot k) (by change (rot i).1 < (rot j).1; omega)
      (by change (rot j).1 < (rot k).1; omega)

/-- Six rational vertices on the unit circle forming a convex hexagon in general position:
`(1,0), (3/5,4/5), (-3/5,4/5), (-1,0), (-3/5,-4/5), (3/5,-4/5)`. -/
noncomputable def hexVertex : Fin 6 → Point2D
  | 0 => mkPoint 1 0
  | 1 => mkPoint (3 / 5) (4 / 5)
  | 2 => mkPoint (-3 / 5) (4 / 5)
  | 3 => mkPoint (-1) 0
  | 4 => mkPoint (-3 / 5) (-4 / 5)
  | 5 => mkPoint (3 / 5) (-4 / 5)

theorem hexVertex_on_unitCircle (k : Fin 6) :
    (hexVertex k 0) ^ 2 + (hexVertex k 1) ^ 2 = 1 := by
  fin_cases k <;> simp [hexVertex] <;> norm_num

theorem hexVertex_injective : Function.Injective hexVertex := by
  intro i j h
  have h0 := congrArg (fun p : Point2D ↦ p 0) h
  have h1 := congrArg (fun p : Point2D ↦ p 1) h
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | (simp only [hexVertex, mkPoint_zero, mkPoint_one] at h0 h1
       first | (norm_num at h0; done) | norm_num at h1)

/-- The 6-point rational circle hexagon. -/
noncomputable def hexPts : Finset Point2D :=
  Finset.univ.image hexVertex

theorem hexPts_inGeneralPosition : InGeneralPosition hexPts := by
  apply inGeneralPosition_of_on_unitCircle
  intro p hp
  rcases Finset.mem_image.mp hp with ⟨k, -, rfl⟩
  exact hexVertex_on_unitCircle k

theorem hexPts_isInConvexPosition : EuclideanGeometry.IsInConvexPosition hexPts := by
  apply isInConvexPosition_of_on_unitCircle
  intro p hp
  rcases Finset.mem_image.mp hp with ⟨k, -, rfl⟩
  exact hexVertex_on_unitCircle k

/-- Equivalence indexing `hexPts` in CCW order `0, 1, 2, 3, 4, 5`. -/
noncomputable def hexEquiv : Fin 6 ≃ hexPts :=
  Equiv.ofBijective (fun k ↦ ⟨hexVertex k, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩)
    ⟨fun _ _ h ↦ hexVertex_injective (congrArg Subtype.val h),
     fun ⟨p, hp⟩ ↦ by
       rcases Finset.mem_image.mp hp with ⟨k, -, rfl⟩
       exact ⟨k, rfl⟩⟩

theorem hexEquiv_ccw : ∀ i j k : Fin 6, i < j → j < k →
    0 < orient2d (hexEquiv i).1 (hexEquiv j).1 (hexEquiv k).1 := by
  intro i j k hij hjk
  change 0 < orient2d (hexVertex i) (hexVertex j) (hexVertex k)
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first
    | (exfalso; revert hij hjk; decide)
    | (simp [orient2d_eq_det, hexVertex]; norm_num)

/-- Fan triangulation `T₁` of `hexPts` from vertex `0` (diagonals `02, 03, 04`). -/
noncomputable def hexTriFan0 : Triangulation hexPts :=
  fanTriangulation hexPts_inGeneralPosition (by norm_num) hexEquiv hexEquiv_ccw

theorem mem_hexTriFan0_edgeFinset {a b : Fin 6} :
    s(hexEquiv a, hexEquiv b) ∈ hexTriFan0.edgeFinset ↔
      a ≠ b ∧ (a.1 = 0 ∨ b.1 = 0 ∨ a.1 + 1 = b.1 ∨ b.1 + 1 = a.1) := by
  rw [hexTriFan0, mem_fanTriangulation_edgeFinset]
  simp [hexEquiv.injective.eq_iff]

/-- Rotated CCW equivalence starting at vertex `1`. -/
noncomputable def hexEquivRot1 : Fin 6 ≃ hexPts :=
  ({ toFun := fun i : Fin 6 ↦ i + 1
     invFun := fun i : Fin 6 ↦ i - 1
     left_inv := fun i ↦ add_sub_cancel_right i 1
     right_inv := fun i ↦ sub_add_cancel i 1 } : Fin 6 ≃ Fin 6).trans hexEquiv

/-- Fan triangulation `T₂` of `hexPts` from vertex `1` (diagonals `13, 14, 15`). -/
noncomputable def hexTriFan1 : Triangulation hexPts :=
  fanTriangulation hexPts_inGeneralPosition (by norm_num) hexEquivRot1
    (ccw_cyclic_shift hexEquiv hexEquiv_ccw)

/-! ### Literal Section 2 conflict-only 2-SAT formulation (`main.tex:124`) -/

/-- The boolean constant `b_q^{(i)}` (`main.tex:124`): `true` iff `refDiag q` is the present
diagonal of `q` in `T`. -/
noncomputable def refDiagState {P : Finset Point2D} (refDiag : ConvexEmptyQuad P → Sym2 P)
    (T : Triangulation P) (q : ConvexEmptyQuad P) : Bool :=
  let _ := Classical.decEq (Sym2 P)
  decide (refDiag q = q.presentDiag T)

/-- Literal Section 2 conflict-only 2-SAT formula (`main.tex:124`): for each triangulation `T i`
and each conflicting pair `(q₁, q₂)` of flippable quadrilaterals in `T i`, adds the clause
`¬(b_{q₁}^{(i)} ⊕ x_{q₁}) ∨ ¬(b_{q₂}^{(i)} ⊕ x_{q₂})`. -/
noncomputable def conflictOnlyTwoSAT {P : Finset Point2D} {m : ℕ}
    (T : Fin m → Triangulation P) (refDiag : ConvexEmptyQuad P → Sym2 P) :
    CNF (ConvexEmptyQuad P) :=
  (List.finRange m).flatMap fun i ↦
    let _ := Classical.decRel (fun (q₁ q₂ : ConvexEmptyQuad P) ↦ QuadsConflictIn (T i) q₁ q₂)
    ((flippableQuads (T i)).toList.flatMap fun q₁ ↦
      (((flippableQuads (T i)).toList.filter fun q₂ ↦
          decide (QuadsConflictIn (T i) q₁ q₂)).map fun q₂ ↦
        [(q₁, refDiagState refDiag (T i) q₁), (q₂, refDiagState refDiag (T i) q₂)]))

theorem conflictOnlyTwoSAT_width_le_two {P : Finset Point2D} {m : ℕ}
    (T : Fin m → Triangulation P) (refDiag : ConvexEmptyQuad P → Sym2 P) :
    ∀ c ∈ conflictOnlyTwoSAT T refDiag, c.length ≤ 2 := by
  classical
  intro c hc
  simp only [conflictOnlyTwoSAT, List.mem_flatMap, List.mem_map] at hc
  rcases hc with ⟨_, -, _, -, _, -, rfl⟩
  simp

/-- For a single triangulation (`m = 1`), the literal conflict-only 2-SAT clauses characterize valid
parallel flips exactly. -/
theorem conflictOnlyTwoSAT_single_exact {P : Finset Point2D}
    (T : Triangulation P) (refDiag : ConvexEmptyQuad P → Sym2 P)
    (σ : ConvexEmptyQuad P → Bool) :
    (conflictOnlyTwoSAT (fun _ : Fin 1 ↦ T) refDiag).eval σ = true ↔
      IsValidParallelFlip T
        ((flippableQuads T).filter fun q ↦ σ q ≠ refDiagState refDiag T q) := by
  classical
  simp only [conflictOnlyTwoSAT, CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff,
    List.mem_finRange, Finset.mem_toList, List.mem_filter, decide_eq_true_eq,
    Clause.eval_eq_true_iff, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    exists_eq_left, isValidParallelFlip_iff, Finset.mem_filter, mem_flippableQuads, true_implies]
  constructor
  · intro h
    refine ⟨fun q hq ↦ hq.1, fun q₁ hq₁ q₂ hq₂ hconf ↦ ?_⟩
    rcases h 0 q₁ hq₁.1 q₂ ⟨hq₂.1, hconf⟩ with h1 | h2
    · exact hq₁.2 h1
    · exact hq₂.2 h2
  · rintro ⟨-, hnc⟩ _ q₁ hq₁ q₂ ⟨hq₂, hconf⟩
    by_cases h1 : σ q₁ = refDiagState refDiag T q₁
    · exact Or.inl h1
    · by_cases h2 : σ q₂ = refDiagState refDiag T q₂
      · exact Or.inr h2
      · exact absurd hconf (hnc q₁ ⟨hq₁, h1⟩ q₂ ⟨hq₂, h2⟩)

/-- Helper: convex empty quad on `hexPts` from 4 distinct vertices in `Fin 6`. -/
private noncomputable def mkHexQuad (a b c d : Fin 6)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ConvexEmptyQuad hexPts := by
  let s : Finset hexPts := {hexEquiv a, hexEquiv b, hexEquiv c, hexEquiv d}
  have hs_card : s.card = 4 := by
    have hinj := hexEquiv.injective
    simp only [s, Finset.card_insert_of_notMem, Finset.card_singleton, Finset.mem_insert,
      Finset.mem_singleton, hinj.eq_iff, hab, hac, had, hbc, hbd, hcd, or_self, not_false_eq_true]
  let pts : Finset Point2D := s.map ⟨Subtype.val, Subtype.val_injective⟩
  have hpts_sub : pts ⊆ hexPts := fun p hp ↦ by
    rcases Finset.mem_map.mp hp with ⟨x, -, rfl⟩; exact x.2
  have hpts_card : pts.card = 4 := by simp [pts, hs_card]
  have hpts_conv := hexPts_isInConvexPosition.subset hpts_sub
  have hpts_isl : EuclideanGeometry.IsIslandIn hexPts pts := by
    rw [EuclideanGeometry.isIslandIn_iff]
    refine ⟨hpts_sub, Set.Subset.antisymm ?_
      (Set.subset_inter (subset_convexHull ℝ _) (Finset.coe_subset.mpr hpts_sub))⟩
    rintro p ⟨hpmem, hpP⟩
    rw [Finset.mem_coe] at hpP ⊢
    by_contra hpnot
    have hsub : (pts : Set Point2D) ⊆ (hexPts : Set Point2D) \ {p} := fun x hx ↦
      ⟨hpts_sub (Finset.mem_coe.mp hx), fun hxp ↦ hpnot (hxp ▸ Finset.mem_coe.mp hx)⟩
    exact (EuclideanGeometry.isInConvexPosition_iff.mp hexPts_isInConvexPosition p hpP)
      (convexHull_mono hsub hpmem)
  exact ⟨s, EuclideanGeometry.isKHoleIn_iff.mpr ⟨hpts_sub, hpts_card, hpts_conv, hpts_isl⟩⟩

/-- **Concrete Case-1 counterexample to the literal Section 2 conflict-only 2-SAT clauses
(`main.tex:124`)**: on the 6-point convex hexagon `hexPts` with `T₀ = hexTriFan0` and
`T₁ = hexTriFan1`, the conflict-only formula `conflictOnlyTwoSAT ![hexTriFan0, hexTriFan1] refDiag`
is **satisfiable** (for every choice of reference diagonals `refDiag`), yet **no** center
triangulation `C` lies at parallel flip distance `≤ 1` from both `hexTriFan0` and `hexTriFan1`. -/
theorem conflictOnlyTwoSAT_hex_counterexample
    (refDiag : ConvexEmptyQuad hexPts → Sym2 hexPts) :
    (conflictOnlyTwoSAT ![hexTriFan0, hexTriFan1] refDiag).Satisfiable ∧
      ¬ ∃ C : Triangulation hexPts,
        ∀ i : Fin 2,
          ParallelFlipReach hexPts_inGeneralPosition 1 (![hexTriFan0, hexTriFan1] i) C := by
  classical
  -- Step 1: Identify the three flippable quads of `hexTriFan0` (`0123`, `0234`, `0345`).
  let q02 := mkHexQuad 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  let q03 := mkHexQuad 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  let q04 := mkHexQuad 0 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  have hq02_ccw : q02.verts = {hexEquiv 0, hexEquiv 1, hexEquiv 2, hexEquiv 3} := rfl
  have hq03_ccw : q03.verts = {hexEquiv 0, hexEquiv 2, hexEquiv 3, hexEquiv 4} := rfl
  have hq04_ccw : q04.verts = {hexEquiv 0, hexEquiv 3, hexEquiv 4, hexEquiv 5} := rfl
  have hq02_bd : q02.diagFinset = {s(hexEquiv 0, hexEquiv 2), s(hexEquiv 1, hexEquiv 3)} ∧
      q02.boundaryEdges = {s(hexEquiv 0, hexEquiv 1), s(hexEquiv 1, hexEquiv 2),
        s(hexEquiv 2, hexEquiv 3), s(hexEquiv 3, hexEquiv 0)} :=
    q02.diagFinset_and_boundaryEdges_of_ccw hq02_ccw
      (hexEquiv_ccw 0 1 2 (by decide) (by decide))
      (hexEquiv_ccw 1 2 3 (by decide) (by decide))
      (by rw [← orient2d_cyclic]; exact hexEquiv_ccw 0 2 3 (by decide) (by decide))
      (by rw [orient2d_cyclic]; exact hexEquiv_ccw 0 1 3 (by decide) (by decide))
  have hq03_bd : q03.diagFinset = {s(hexEquiv 0, hexEquiv 3), s(hexEquiv 2, hexEquiv 4)} ∧
      q03.boundaryEdges = {s(hexEquiv 0, hexEquiv 2), s(hexEquiv 2, hexEquiv 3),
        s(hexEquiv 3, hexEquiv 4), s(hexEquiv 4, hexEquiv 0)} :=
    q03.diagFinset_and_boundaryEdges_of_ccw hq03_ccw
      (hexEquiv_ccw 0 2 3 (by decide) (by decide))
      (hexEquiv_ccw 2 3 4 (by decide) (by decide))
      (by rw [← orient2d_cyclic]; exact hexEquiv_ccw 0 3 4 (by decide) (by decide))
      (by rw [orient2d_cyclic]; exact hexEquiv_ccw 0 2 4 (by decide) (by decide))
  have hq04_bd : q04.diagFinset = {s(hexEquiv 0, hexEquiv 4), s(hexEquiv 3, hexEquiv 5)} ∧
      q04.boundaryEdges = {s(hexEquiv 0, hexEquiv 3), s(hexEquiv 3, hexEquiv 4),
        s(hexEquiv 4, hexEquiv 5), s(hexEquiv 5, hexEquiv 0)} :=
    q04.diagFinset_and_boundaryEdges_of_ccw hq04_ccw
      (hexEquiv_ccw 0 3 4 (by decide) (by decide))
      (hexEquiv_ccw 3 4 5 (by decide) (by decide))
      (by rw [← orient2d_cyclic]; exact hexEquiv_ccw 0 4 5 (by decide) (by decide))
      (by rw [orient2d_cyclic]; exact hexEquiv_ccw 0 3 5 (by decide) (by decide))
  have hfan0_mem : ∀ a b : Fin 6, a ≠ b →
      (a.1 = 0 ∨ b.1 = 0 ∨ a.1 + 1 = b.1 ∨ b.1 + 1 = a.1) →
      s(hexEquiv a, hexEquiv b) ∈ hexTriFan0.edgeFinset := by
    intro a b hab hcond
    rw [hexTriFan0, mem_fanTriangulation_edgeFinset]
    exact ⟨fun h ↦ hab (hexEquiv.injective h), by simpa using hcond⟩
  have hq02_flip : IsFlippableIn hexTriFan0 q02 := isFlippableIn_iff.mpr fun e he ↦ by
    rw [hq02_bd.2] at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> apply hfan0_mem <;> decide
  have hq03_flip : IsFlippableIn hexTriFan0 q03 := isFlippableIn_iff.mpr fun e he ↦ by
    rw [hq03_bd.2] at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> apply hfan0_mem <;> decide
  have hq04_flip : IsFlippableIn hexTriFan0 q04 := isFlippableIn_iff.mpr fun e he ↦ by
    rw [hq04_bd.2] at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> apply hfan0_mem <;> decide
  have hq02_pres : q02.presentDiag hexTriFan0 = s(hexEquiv 0, hexEquiv 2) :=
    hq02_flip.presentDiag_eq hexPts_inGeneralPosition
      (by rw [← q02.mem_diagFinset, hq02_bd.1]; simp) (hfan0_mem 0 2 (by decide) (by decide))
  have hq03_pres : q03.presentDiag hexTriFan0 = s(hexEquiv 0, hexEquiv 3) :=
    hq03_flip.presentDiag_eq hexPts_inGeneralPosition
      (by rw [← q03.mem_diagFinset, hq03_bd.1]; simp) (hfan0_mem 0 3 (by decide) (by decide))
  have hq04_pres : q04.presentDiag hexTriFan0 = s(hexEquiv 0, hexEquiv 4) :=
    hq04_flip.presentDiag_eq hexPts_inGeneralPosition
      (by rw [← q04.mem_diagFinset, hq04_bd.1]; simp) (hfan0_mem 0 4 (by decide) (by decide))
  have h02_not_fan1 : s(hexEquiv 0, hexEquiv 2) ∉ hexTriFan1.edgeFinset := by
    intro hmem
    have h := (mem_fanTriangulation_edgeFinset hexPts_inGeneralPosition (by norm_num)
      hexEquivRot1 (ccw_cyclic_shift hexEquiv hexEquiv_ccw)).mp hmem
    have h0 : (hexEquivRot1.symm (hexEquiv 0)).1 = 5 := by simp [hexEquivRot1]
    have h2 : (hexEquivRot1.symm (hexEquiv 2)).1 = 1 := by simp [hexEquivRot1]
    rcases h with ⟨-, h⟩; omega
  have h03_not_fan1 : s(hexEquiv 0, hexEquiv 3) ∉ hexTriFan1.edgeFinset := by
    intro hmem
    have h := (mem_fanTriangulation_edgeFinset hexPts_inGeneralPosition (by norm_num)
      hexEquivRot1 (ccw_cyclic_shift hexEquiv hexEquiv_ccw)).mp hmem
    have h0 : (hexEquivRot1.symm (hexEquiv 0)).1 = 5 := by simp [hexEquivRot1]
    have h3 : (hexEquivRot1.symm (hexEquiv 3)).1 = 2 := by simp [hexEquivRot1]
    rcases h with ⟨-, h⟩; omega
  -- Every flippable quad in `hexTriFan0` is one of `q02, q03, q04`, none of which is flippable
  -- in `hexTriFan1`.
  have hdisj : ∀ q : ConvexEmptyQuad hexPts,
      IsFlippableIn hexTriFan0 q → ¬ IsFlippableIn hexTriFan1 q := by
    intro q hq0 hq1
    have hp := hq0.presentDiag_spec hexPts_inGeneralPosition
    have hmem : q.presentDiag hexTriFan0 ∈ hexTriFan0.edgeFinset := hp.2
    -- Show `q.presentDiag hexTriFan0` is `02`, `03`, or `04` (boundary edges are never diagonals).
    have hch_edge : ∀ i j : Fin 6, (i.1 + 1 = j.1 ∨ (i = 0 ∧ j = 5)) →
        IsConvexHullEdge hexPts s(hexEquiv i, hexEquiv j) := by
      intro i j hij
      have hne : hexEquiv i ≠ hexEquiv j := fun h ↦ by
        have := hexEquiv.injective h; rcases hij with h1 | ⟨rfl, rfl⟩ <;> omega
      rw [isConvexHullEdge_mk_iff]
      rcases hij with h1 | ⟨rfl, rfl⟩
      · refine ⟨hne, Or.inl fun r hri hrj ↦ ?_⟩
        let k := hexEquiv.symm r
        have hrk : r = hexEquiv k := (hexEquiv.apply_symm_apply r).symm
        have hki : k ≠ i := fun h ↦ hri (hrk.trans (congrArg hexEquiv h))
        have hkj : k ≠ j := fun h ↦ hrj (hrk.trans (congrArg hexEquiv h))
        rw [hrk]
        rcases lt_or_gt_of_ne (show k.1 ≠ i.1 from fun h ↦ hki (Fin.ext h)) with hlt | hgt
        · rw [← orient2d_cyclic]; exact hexEquiv_ccw k i j hlt (by omega)
        · exact hexEquiv_ccw i j k (by omega) (by
            change j.1 < k.1; have : k.1 ≠ j.1 := fun h ↦ hkj (Fin.ext h); omega)
      · refine ⟨hne, Or.inr fun r hr0 hr5 ↦ ?_⟩
        let k := hexEquiv.symm r
        have hrk : r = hexEquiv k := (hexEquiv.apply_symm_apply r).symm
        have hk0 : k ≠ 0 := fun h ↦ hr0 (hrk.trans (congrArg hexEquiv h))
        have hk5 : k ≠ 5 := fun h ↦ hr5 (hrk.trans (congrArg hexEquiv h))
        rw [hrk, orient2d_swap_right]
        have hpos := hexEquiv_ccw 0 k 5 (by change 0 < k.1; omega) (by change k.1 < 5; omega)
        linarith
    have hor_diag : q.presentDiag hexTriFan0 = s(hexEquiv 0, hexEquiv 2) ∨
        q.presentDiag hexTriFan0 = s(hexEquiv 0, hexEquiv 3) ∨
        q.presentDiag hexTriFan0 = s(hexEquiv 0, hexEquiv 4) := by
      generalize hd : q.presentDiag hexTriFan0 = e at hp hmem
      induction e using Sym2.ind with | _ x y =>
      generalize ha : hexEquiv.symm x = a
      generalize hb : hexEquiv.symm y = b
      have hx : x = hexEquiv a := by rw [← ha, hexEquiv.apply_symm_apply]
      have hy : y = hexEquiv b := by rw [← hb, hexEquiv.apply_symm_apply]
      rw [hx, hy] at hp hmem ⊢
      rw [hexTriFan0, mem_fanTriangulation_edgeFinset] at hmem
      rcases hmem with ⟨hne, hcond⟩
      have hab : a ≠ b := fun h ↦ hne (congrArg hexEquiv h)
      have hcond' : a.1 = 0 ∨ b.1 = 0 ∨ a.1 + 1 = b.1 ∨ b.1 + 1 = a.1 := by simpa using hcond
      have hnot_ch : ¬ IsConvexHullEdge hexPts s(hexEquiv a, hexEquiv b) :=
        fun hch ↦ hch.not_isDiag q hp.1
      clear ha hb hx hy
      fin_cases a <;> fin_cases b
      all_goals
        first
        | exact absurd rfl hab
        | exact Or.inl rfl
        | exact Or.inl Sym2.eq_swap
        | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inl Sym2.eq_swap)
        | exact Or.inr (Or.inr rfl)
        | exact Or.inr (Or.inr Sym2.eq_swap)
        | exact absurd (hch_edge _ _ (by decide)) hnot_ch
        | exact absurd (by rw [Sym2.eq_swap]; exact hch_edge _ _ (by decide)) hnot_ch
        | (exfalso; simp at hcond')
    rcases hor_diag with heq | heq | heq
    · have hqq : q = q02 := hq0.eq_of_presentDiag_eq hexPts_inGeneralPosition hq02_flip
        (heq.trans hq02_pres.symm)
      subst hqq
      exact h03_not_fan1 (isFlippableIn_iff.mp hq1 (by rw [hq02_bd.2]; simp [Sym2.eq_swap]))
    · have hqq : q = q03 := hq0.eq_of_presentDiag_eq hexPts_inGeneralPosition hq03_flip
        (heq.trans hq03_pres.symm)
      subst hqq
      exact h02_not_fan1 (isFlippableIn_iff.mp hq1 (by rw [hq03_bd.2]; simp))
    · have hqq : q = q04 := hq0.eq_of_presentDiag_eq hexPts_inGeneralPosition hq04_flip
        (heq.trans hq04_pres.symm)
      subst hqq
      exact h03_not_fan1 (isFlippableIn_iff.mp hq1 (by rw [hq04_bd.2]; simp))
  constructor
  · -- Part 1: Satisfiability of `conflictOnlyTwoSAT` (disjoint flippable quads!).
    let σ : ConvexEmptyQuad hexPts → Bool := fun q ↦
      if IsFlippableIn hexTriFan0 q then refDiagState refDiag hexTriFan0 q
      else refDiagState refDiag hexTriFan1 q
    refine ⟨σ, ?_⟩
    simp only [conflictOnlyTwoSAT, CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff,
      List.mem_finRange, Finset.mem_toList, List.mem_filter, decide_eq_true_eq,
      Clause.eval_eq_true_iff, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, mem_flippableQuads, true_implies]
    intro i q₁ hq₁ q₂ ⟨_, _⟩
    fin_cases i
    · left; simp only [Fin.zero_eta, Matrix.cons_val_zero] at hq₁ ⊢; simp [σ, hq₁]
    · left; simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero] at hq₁ ⊢
      have hnot0 : ¬ IsFlippableIn hexTriFan0 q₁ := fun h0 ↦ hdisj q₁ h0 hq₁
      simp [σ, hnot0]
  · -- Part 2: No center triangulation at distance `≤ 1` from both `hexTriFan0` and `hexTriFan1`.
    rintro ⟨C, hC⟩
    obtain ⟨F₀, hF₀, hC₀⟩ := parallelFlipStep_iff.mp (parallelFlipReach_one_iff.mp (hC 0))
    obtain ⟨F₁, hF₁, hC₁⟩ := parallelFlipStep_iff.mp (parallelFlipReach_one_iff.mp (hC 1))
    have hconf : QuadsConflictIn hexTriFan0 q02 q03 := by
      rw [quadsConflictIn_iff]
      refine ⟨fun h ↦ ?_, by rw [hq02_pres, hq03_bd.2]; simp⟩
      have h13 : hexEquiv 1 ∈ q02.verts := by simp [hq02_ccw]
      rw [h, hq03_ccw] at h13
      simp only [Finset.mem_insert, Finset.mem_singleton, hexEquiv.injective.eq_iff] at h13
      omega
    have hnot_both : q02 ∉ F₀ ∨ q03 ∉ F₀ := by
      by_contra h; push Not at h
      exact hF₀.noConflict h.1 h.2 hconf
    have h02_or_03 : s(hexEquiv 0, hexEquiv 2) ∈ C.edgeFinset ∨
        s(hexEquiv 0, hexEquiv 3) ∈ C.edgeFinset := by
      rw [← hC₀, applyParallelFlip_edgeFinset]
      rcases hnot_both with hnot02 | hnot03
      · left
        rw [Finset.mem_union, Finset.mem_sdiff]
        left
        refine ⟨hfan0_mem 0 2 (by decide) (by decide), ?_⟩
        rw [Finset.mem_image]
        rintro ⟨q, hqF, hqe⟩
        have hqq := (hF₀.flippable hqF).eq_of_presentDiag_eq hexPts_inGeneralPosition hq02_flip
          (hqe.trans hq02_pres.symm)
        exact hnot02 (hqq ▸ hqF)
      · right
        rw [Finset.mem_union, Finset.mem_sdiff]
        left
        refine ⟨hfan0_mem 0 3 (by decide) (by decide), ?_⟩
        rw [Finset.mem_image]
        rintro ⟨q, hqF, hqe⟩
        have hqq := (hF₀.flippable hqF).eq_of_presentDiag_eq hexPts_inGeneralPosition hq03_flip
          (hqe.trans hq03_pres.symm)
        exact hnot03 (hqq ▸ hqF)
    have h13_in : s(hexEquiv 1, hexEquiv 3) ∈ hexTriFan1.edgeFinset := by
      apply (mem_fanTriangulation_edgeFinset hexPts_inGeneralPosition (by norm_num)
        hexEquivRot1 (ccw_cyclic_shift hexEquiv hexEquiv_ccw)).mpr
      exact ⟨fun h ↦ absurd (hexEquiv.injective h) (by decide), Or.inl (by simp [hexEquivRot1])⟩
    have h14_in : s(hexEquiv 1, hexEquiv 4) ∈ hexTriFan1.edgeFinset := by
      apply (mem_fanTriangulation_edgeFinset hexPts_inGeneralPosition (by norm_num)
        hexEquivRot1 (ccw_cyclic_shift hexEquiv hexEquiv_ccw)).mpr
      exact ⟨fun h ↦ absurd (hexEquiv.injective h) (by decide), Or.inl (by simp [hexEquivRot1])⟩
    have h15_in : s(hexEquiv 1, hexEquiv 5) ∈ hexTriFan1.edgeFinset := by
      apply (mem_fanTriangulation_edgeFinset hexPts_inGeneralPosition (by norm_num)
        hexEquivRot1 (ccw_cyclic_shift hexEquiv hexEquiv_ccw)).mpr
      exact ⟨fun h ↦ absurd (hexEquiv.injective h) (by decide), Or.inl (by simp [hexEquivRot1])⟩
    have hC_sub : C.edgeFinset ⊆ oneStepReachEdges hexTriFan1 := by
      rw [← hC₁]
      exact applyParallelFlip_edgeFinset_subset_oneStepReachEdges hexPts_inGeneralPosition
        hexTriFan1 F₁ hF₁
    rcases h02_or_03 with h02C | h03C
    · refine not_mem_oneStepReachEdges_of_two_crossings hexPts_inGeneralPosition h02_not_fan1
        h13_in h14_in (by
          intro h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact absurd (hexEquiv.injective h2) (by decide)
          · exact absurd (hexEquiv.injective h1) (by decide)) ?_ ?_ (hC_sub h02C)
      · rw [pEdgeCross_mk_iff]
        exact segCross_of_ccw (hexEquiv_ccw 0 1 2 (by decide) (by decide))
          (hexEquiv_ccw 1 2 3 (by decide) (by decide))
          (by rw [← orient2d_cyclic]; exact hexEquiv_ccw 0 2 3 (by decide) (by decide))
          (by rw [orient2d_cyclic]; exact hexEquiv_ccw 0 1 3 (by decide) (by decide))
      · rw [pEdgeCross_mk_iff]
        exact segCross_of_ccw (hexEquiv_ccw 0 1 2 (by decide) (by decide))
          (hexEquiv_ccw 1 2 4 (by decide) (by decide))
          (by rw [← orient2d_cyclic]; exact hexEquiv_ccw 0 2 4 (by decide) (by decide))
          (by rw [orient2d_cyclic]; exact hexEquiv_ccw 0 1 4 (by decide) (by decide))
    · refine not_mem_oneStepReachEdges_of_two_crossings hexPts_inGeneralPosition h03_not_fan1
        h14_in h15_in (by
          intro h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact absurd (hexEquiv.injective h2) (by decide)
          · exact absurd (hexEquiv.injective h1) (by decide)) ?_ ?_ (hC_sub h03C)
      · rw [pEdgeCross_mk_iff]
        exact segCross_of_ccw (hexEquiv_ccw 0 1 3 (by decide) (by decide))
          (hexEquiv_ccw 1 3 4 (by decide) (by decide))
          (by rw [← orient2d_cyclic]; exact hexEquiv_ccw 0 3 4 (by decide) (by decide))
          (by rw [orient2d_cyclic]; exact hexEquiv_ccw 0 1 4 (by decide) (by decide))
      · rw [pEdgeCross_mk_iff]
        exact segCross_of_ccw (hexEquiv_ccw 0 1 3 (by decide) (by decide))
          (hexEquiv_ccw 1 3 5 (by decide) (by decide))
          (by rw [← orient2d_cyclic]; exact hexEquiv_ccw 0 3 5 (by decide) (by decide))
          (by rw [orient2d_cyclic]; exact hexEquiv_ccw 0 1 5 (by decide) (by decide))

/-! ### Complete repaired 2-SAT formulation (`centerOneStepTwoSAT`) -/

/-- Variables for the complete distance-`≤ 1` center 2-SAT formulation: per-triangulation flip
indicators `flip i q` and shared center-edge indicators `center e`. -/
inductive TwoSATVar (P : Finset Point2D) (m : ℕ) where
  | flip (i : Fin m) (q : ConvexEmptyQuad P)
  | center (e : Sym2 P)

/-- Complete 2-SAT clauses for triangulation `T i` with respect to reference index `i₀`:
1. Conflict clauses `¬ flip i q₁ ∨ ¬ flip i q₂` for conflicting flippable quads `q₁, q₂`.
2. Center-edge consistency 2-clauses / unit clauses for every `e ∈ oneStepReachEdges (T i)`.
3. Exclusion unit clauses `¬ center e` for `e` in the symmetric difference with `T i₀`. -/
noncomputable def oneStepTriClauses {P : Finset Point2D} {m : ℕ}
    (T : Fin m → Triangulation P) (i₀ i : Fin m) : CNF (TwoSATVar P m) :=
  let _ := Classical.decEq (Sym2 P)
  let _ := Classical.decPred (fun q ↦ q ∈ flippableQuads (T i))
  let _ := Classical.decRel (fun q₁ q₂ ↦ QuadsConflictIn (T i) q₁ q₂)
  let conflictClauses : CNF (TwoSATVar P m) :=
    (flippableQuads (T i)).toList.flatMap fun q₁ ↦
      (((flippableQuads (T i)).toList.filter fun q₂ ↦
          decide (QuadsConflictIn (T i) q₁ q₂)).map fun q₂ ↦
        [(TwoSATVar.flip i q₁, false), (TwoSATVar.flip i q₂, false)])
  let consistencyClauses : CNF (TwoSATVar P m) :=
    (oneStepReachEdges (T i)).toList.flatMap fun e ↦
      if e ∈ (T i).edgeFinset then
        if h : ∃ q ∈ flippableQuads (T i), q.presentDiag (T i) = e then
          [[(TwoSATVar.center e, false), (TwoSATVar.flip i h.choose, false)],
           [(TwoSATVar.center e, true), (TwoSATVar.flip i h.choose, true)]]
        else
          [[(TwoSATVar.center e, true)]]
      else
        if h : ∃ q ∈ flippableQuads (T i), q.absentDiag (T i) = e then
          [[(TwoSATVar.center e, false), (TwoSATVar.flip i h.choose, true)],
           [(TwoSATVar.center e, true), (TwoSATVar.flip i h.choose, false)]]
        else
          []
  let exclLeft : CNF (TwoSATVar P m) :=
    (oneStepReachEdges (T i) \ oneStepReachEdges (T i₀)).toList.map fun e ↦
      [(TwoSATVar.center e, false)]
  let exclRight : CNF (TwoSATVar P m) :=
    (oneStepReachEdges (T i₀) \ oneStepReachEdges (T i)).toList.map fun e ↦
      [(TwoSATVar.center e, false)]
  conflictClauses ++ consistencyClauses ++ exclLeft ++ exclRight

/-- The complete repaired 2-SAT instance searching for a common center triangulation `C` at
parallel flip distance `≤ 1` from every `T i` (`i : Fin m`, `0 < m`). -/
noncomputable def centerOneStepTwoSAT {P : Finset Point2D} {m : ℕ}
    (T : Fin m → Triangulation P) (hm : 0 < m) : CNF (TwoSATVar P m) :=
  (List.finRange m).flatMap fun i ↦ oneStepTriClauses T ⟨0, hm⟩ i

/-- Every clause in `centerOneStepTwoSAT` has length `1` or `2` (so it is a genuine 2-CNF with
no empty clause). -/
theorem centerOneStepTwoSAT_width_le_two {P : Finset Point2D} {m : ℕ}
    (T : Fin m → Triangulation P) (hm : 0 < m) :
    ∀ c ∈ centerOneStepTwoSAT T hm, 1 ≤ c.length ∧ c.length ≤ 2 := by
  classical
  intro c hc
  simp only [centerOneStepTwoSAT, List.mem_flatMap, oneStepTriClauses, List.mem_append] at hc
  rcases hc with ⟨i, -, ((h1 | h2) | h3) | h4⟩
  · rcases h1 with ⟨_, -, h1'⟩
    simp only [List.mem_map] at h1'
    rcases h1' with ⟨_, -, rfl⟩
    simp
  · rcases h2 with ⟨e, -, hce⟩
    split_ifs at hce
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hce
      rcases hce with rfl | rfl <;> simp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hce
      rcases hce with rfl; simp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hce
      rcases hce with rfl | rfl <;> simp
    · simp at hce
  · simp only [List.mem_map] at h3
    rcases h3 with ⟨_, -, rfl⟩; simp
  · simp only [List.mem_map] at h4
    rcases h4 with ⟨_, -, rfl⟩; simp

/-- Helper: each flippable quadrilateral conflicts with at most `4` flippable quadrilaterals. -/
private theorem card_conflicting_le_four {P : Finset Point2D} (hP : InGeneralPosition P)
    (T : Triangulation P) (q₁ : ConvexEmptyQuad P) (hq₁ : IsFlippableIn T q₁)
    [DecidablePred fun q₂ : ConvexEmptyQuad P ↦ QuadsConflictIn T q₁ q₂] :
    ((flippableQuads T).filter fun q₂ ↦ QuadsConflictIn T q₁ q₂).card ≤ 4 := by
  have hsub : ((flippableQuads T).filter fun q₂ ↦ QuadsConflictIn T q₁ q₂).card ≤
      q₁.boundaryEdges.card := by
    refine Finset.card_le_card_of_injOn (ConvexEmptyQuad.presentDiag T) ?_ ?_
    · intro q₂ hq₂
      simp only [Finset.mem_coe, Finset.mem_filter, mem_flippableQuads] at hq₂
      exact (quadsConflictIn_iff.mp (quadsConflictIn_symm hP hq₁ hq₂.1 hq₂.2)).2
    · intro a ha b hb heq
      simp only [Finset.mem_coe, Finset.mem_filter, mem_flippableQuads] at ha hb
      exact ha.1.eq_of_presentDiag_eq hP hb.1 heq
  exact hsub.trans (le_of_eq (q₁.card_boundaryEdges hP))

/-- **Explicit linear clause-count bound (`O(m · |E(T)|)`)** for `centerOneStepTwoSAT`
(`main.tex:124`). -/
theorem centerOneStepTwoSAT_length_le {P : Finset Point2D} (hP : InGeneralPosition P)
    {m : ℕ} (T : Fin m → Triangulation P) (hm : 0 < m) :
    (centerOneStepTwoSAT T hm).length ≤
      ∑ i : Fin m, (10 * (T i).edgeFinset.card + 2 * (T ⟨0, hm⟩).edgeFinset.card) := by
  classical
  have hsingle : ∀ i : Fin m,
      (oneStepTriClauses T ⟨0, hm⟩ i).length ≤
        10 * (T i).edgeFinset.card + 2 * (T ⟨0, hm⟩).edgeFinset.card := by
    intro i
    dsimp only [oneStepTriClauses]
    simp only [List.length_append, List.length_map, Finset.length_toList]
    have hconf :
        ((flippableQuads (T i)).toList.flatMap fun q₁ ↦
          (((flippableQuads (T i)).toList.filter fun q₂ ↦
            @decide (QuadsConflictIn (T i) q₁ q₂) (Classical.propDecidable _)).map fun q₂ ↦
            [(TwoSATVar.flip i q₁, false), (TwoSATVar.flip i q₂, false)])).length ≤
          4 * (T i).edgeFinset.card := by
      rw [List.length_flatMap]
      calc (((flippableQuads (T i)).toList.map fun q₁ ↦
              (((flippableQuads (T i)).toList.filter fun q₂ ↦
                @decide (QuadsConflictIn (T i) q₁ q₂)
                  (Classical.propDecidable _)).map _).length).sum)
          ≤ ((flippableQuads (T i)).toList.map fun _ ↦ 4).sum := by
            apply List.sum_le_sum
            intro q₁ hq₁
            rw [List.length_map]
            have hfilt :
                ((flippableQuads (T i)).toList.filter fun q₂ ↦
                  @decide (QuadsConflictIn (T i) q₁ q₂) (Classical.propDecidable _)).length =
                ((flippableQuads (T i)).filter fun q₂ ↦ QuadsConflictIn (T i) q₁ q₂).card := by
              have hnodup := (flippableQuads (T i)).nodup_toList.filter
                (fun q₂ ↦ @decide (QuadsConflictIn (T i) q₁ q₂) (Classical.propDecidable _))
              rw [← List.toFinset_card_of_nodup hnodup]
              apply congrArg Finset.card
              ext x; simp
            rw [hfilt]
            exact card_conflicting_le_four hP (T i) q₁
              (mem_flippableQuads.mp (Finset.mem_toList.mp hq₁))
        _ = (flippableQuads (T i)).card * 4 := by
            rw [List.map_const', List.sum_replicate, smul_eq_mul, Finset.length_toList]
        _ ≤ (T i).edgeFinset.card * 4 :=
            Nat.mul_le_mul_right 4 (card_flippableQuads_le_card_edgeFinset hP (T i))
        _ = 4 * (T i).edgeFinset.card := Nat.mul_comm _ _
    have hcons_le : ∀ (f : Sym2 P → CNF (TwoSATVar P m)), (∀ e, (f e).length ≤ 2) →
        ((oneStepReachEdges (T i)).toList.flatMap f).length ≤
          2 * (oneStepReachEdges (T i)).card := by
      intro f hf
      rw [List.length_flatMap]
      calc ((oneStepReachEdges (T i)).toList.map fun e ↦ (f e).length).sum
          ≤ ((oneStepReachEdges (T i)).toList.map fun _ ↦ 2).sum :=
            List.sum_le_sum fun e _ ↦ hf e
        _ = (oneStepReachEdges (T i)).card * 2 := by
            rw [List.map_const', List.sum_replicate, smul_eq_mul, Finset.length_toList]
        _ = 2 * (oneStepReachEdges (T i)).card := Nat.mul_comm _ _
    have hR : (oneStepReachEdges (T i)).card ≤ 2 * (T i).edgeFinset.card :=
      card_oneStepReachEdges_le hP (T i)
    have hR0 : (oneStepReachEdges (T ⟨0, hm⟩)).card ≤ 2 * (T ⟨0, hm⟩).edgeFinset.card :=
      card_oneStepReachEdges_le hP (T ⟨0, hm⟩)
    have hex1 : (oneStepReachEdges (T i) \ oneStepReachEdges (T ⟨0, hm⟩)).card ≤
        (oneStepReachEdges (T i)).card := Finset.card_le_card Finset.sdiff_subset
    have hex2 : (oneStepReachEdges (T ⟨0, hm⟩) \ oneStepReachEdges (T i)).card ≤
        (oneStepReachEdges (T ⟨0, hm⟩)).card := Finset.card_le_card Finset.sdiff_subset
    refine le_trans (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add hconf (hcons_le _ fun e ↦ by split_ifs <;> simp))
      (by convert hex1)) (by convert hex2)) ?_
    omega
  rw [centerOneStepTwoSAT, List.length_flatMap, ← Fin.sum_univ_def]
  exact Finset.sum_le_sum fun i _ ↦ hsingle i

/-- **Soundness and completeness of `centerOneStepTwoSAT`**: the 2-SAT instance is satisfiable iff
there exists a central triangulation `C` at parallel flip distance `≤ 1` from every `T i`. -/
theorem centerOneStepTwoSAT_satisfiable_iff {P : Finset Point2D} (hP : InGeneralPosition P)
    {m : ℕ} (T : Fin m → Triangulation P) (hm : 0 < m) :
    (centerOneStepTwoSAT T hm).Satisfiable ↔
      ∃ C : Triangulation P, ∀ i : Fin m, ParallelFlipReach hP 1 (T i) C := by
  classical
  let i₀ : Fin m := ⟨0, hm⟩
  constructor
  · rintro ⟨σ, hσ⟩
    simp only [centerOneStepTwoSAT, CNF.eval_flatMap_eq_true_iff, List.mem_finRange,
      true_implies] at hσ
    -- For each `i`, extract the valid parallel flip `F i` and resulting triangulation `C i`.
    let F : Fin m → Finset (ConvexEmptyQuad P) := fun i ↦
      (flippableQuads (T i)).filter fun q ↦ σ (TwoSATVar.flip i q) = true
    have hF_valid : ∀ i : Fin m, IsValidParallelFlip (T i) (F i) := by
      intro i
      have hi := hσ i
      simp only [oneStepTriClauses, CNF.eval_append, Bool.and_eq_true] at hi
      have hconf := hi.1.1.1
      simp only [CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff, Finset.mem_toList,
        List.mem_filter, decide_eq_true_eq, Clause.eval_eq_true_iff, List.mem_cons,
        List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left] at hconf
      refine isValidParallelFlip_iff.mpr
        ⟨fun q hq ↦ mem_flippableQuads.mp (Finset.mem_filter.mp hq).1,
        fun q₁ hq₁ q₂ hq₂ hc ↦ ?_⟩
      simp only [F, Finset.mem_filter] at hq₁ hq₂
      rcases hconf q₁ hq₁.1 q₂ ⟨hq₂.1, hc⟩ with h1 | h2
      · exact Bool.noConfusion (hq₁.2.symm.trans h1)
      · exact Bool.noConfusion (hq₂.2.symm.trans h2)
    let C : Fin m → Triangulation P := fun i ↦ applyParallelFlip hP (T i) (F i) (hF_valid i)
    -- Show that for every `i` and every `e ∈ oneStepReachEdges (T i)`,
    -- `e ∈ (C i).edgeFinset ↔ σ (center e) = true`.
    have hCi_iff : ∀ (i : Fin m) (e : Sym2 P), e ∈ oneStepReachEdges (T i) →
        (e ∈ (C i).edgeFinset ↔ σ (TwoSATVar.center e) = true) := by
      intro i e heR
      have hi := hσ i
      simp only [oneStepTriClauses, CNF.eval_append, Bool.and_eq_true] at hi
      have hcons := hi.1.1.2
      simp only [CNF.eval_flatMap_eq_true_iff, Finset.mem_toList] at hcons
      have hce := hcons e heR
      have hC_edges : (C i).edgeFinset =
          ((T i).edgeFinset \ (F i).image (ConvexEmptyQuad.presentDiag (T i))) ∪
            (F i).image (ConvexEmptyQuad.absentDiag (T i)) :=
        applyParallelFlip_edgeFinset hP (T i) (F i) (hF_valid i)
      by_cases heT : e ∈ (T i).edgeFinset
      · simp only [heT, ↓reduceIte] at hce
        by_cases hex : ∃ q ∈ flippableQuads (T i), q.presentDiag (T i) = e
        · simp only [hex, ↓reduceDIte, CNF.eval_cons, CNF.eval_nil, Bool.and_true,
            Bool.and_eq_true, Clause.eval_eq_true_iff, List.mem_cons, List.not_mem_nil, or_false,
            exists_eq_or_imp, exists_eq_left] at hce
          let q₀ := hex.choose
          have hq₀_fl : q₀ ∈ flippableQuads (T i) := hex.choose_spec.1
          have hq₀_eq : q₀.presentDiag (T i) = e := hex.choose_spec.2
          have hmem_iff : e ∈ (C i).edgeFinset ↔ σ (TwoSATVar.flip i q₀) = false := by
            rw [hC_edges, Finset.mem_union, Finset.mem_sdiff, Finset.mem_image, Finset.mem_image]
            constructor
            · rintro (⟨_, hnot⟩ | ⟨q, hqF, hqa⟩)
              · by_contra hne
                have htrue : σ (TwoSATVar.flip i q₀) = true := by
                  cases h : σ (TwoSATVar.flip i q₀) <;> simp_all
                exact hnot ⟨q₀, Finset.mem_filter.mpr ⟨hq₀_fl, htrue⟩, hq₀_eq⟩
              · exact absurd (hqa ▸ heT)
                  (((hF_valid i).flippable hqF).absentDiag_spec hP).2.1
            · intro hfalse
              left
              refine ⟨heT, ?_⟩
              rintro ⟨q, hqF, hqp⟩
              have hq_fl : IsFlippableIn (T i) q := (hF_valid i).flippable hqF
              have hqq : q = q₀ :=
                hq_fl.eq_of_presentDiag_eq hP (mem_flippableQuads.mp hq₀_fl) (hqp.trans hq₀_eq.symm)
              rw [hqq] at hqF
              have htrue := (Finset.mem_filter.mp hqF).2
              exact Bool.noConfusion (htrue.symm.trans hfalse)
          rw [hmem_iff]
          cases h1 : σ (TwoSATVar.center e) <;> cases h2 : σ (TwoSATVar.flip i q₀) <;>
            simp_all [q₀]
        · simp only [hex, ↓reduceDIte, CNF.eval_cons, CNF.eval_nil, Bool.and_true,
            Clause.eval_eq_true_iff, List.mem_cons, List.not_mem_nil, or_false,
            exists_eq_left] at hce
          rw [hce]
          simp only [iff_true]
          rw [hC_edges, Finset.mem_union, Finset.mem_sdiff]
          left
          refine ⟨heT, ?_⟩
          rw [Finset.mem_image]
          rintro ⟨q, hqF, hqp⟩
          exact hex ⟨q, (Finset.mem_filter.mp hqF).1, hqp⟩
      · simp only [heT, ↓reduceIte] at hce
        have hex : ∃ q ∈ flippableQuads (T i), q.absentDiag (T i) = e := by
          simp only [oneStepReachEdges, Finset.mem_union, Finset.mem_image] at heR
          exact heR.resolve_left heT
        simp only [hex, ↓reduceDIte, CNF.eval_cons, CNF.eval_nil, Bool.and_true,
          Bool.and_eq_true, Clause.eval_eq_true_iff, List.mem_cons, List.not_mem_nil, or_false,
          exists_eq_or_imp, exists_eq_left] at hce
        let q₀ := hex.choose
        have hq₀_fl : q₀ ∈ flippableQuads (T i) := hex.choose_spec.1
        have hq₀_eq : q₀.absentDiag (T i) = e := hex.choose_spec.2
        have hmem_iff : e ∈ (C i).edgeFinset ↔ σ (TwoSATVar.flip i q₀) = true := by
          rw [hC_edges, Finset.mem_union, Finset.mem_sdiff, Finset.mem_image, Finset.mem_image]
          constructor
          · rintro (⟨heT', _⟩ | ⟨q, hqF, hqa⟩)
            · exact absurd heT' heT
            · have hqq : q = q₀ :=
                ((hF_valid i).flippable hqF).eq_of_absentDiag_eq hP (mem_flippableQuads.mp hq₀_fl)
                  (hqa.trans hq₀_eq.symm)
              rw [hqq] at hqF
              exact (Finset.mem_filter.mp hqF).2
          · intro htrue
            exact Or.inr ⟨q₀, Finset.mem_filter.mpr ⟨hq₀_fl, htrue⟩, hq₀_eq⟩
        rw [hmem_iff]
        cases h1 : σ (TwoSATVar.center e) <;> cases h2 : σ (TwoSATVar.flip i q₀) <;>
          simp_all [q₀]
    -- Show every `C i = C i₀`.
    have hC_eq : ∀ i : Fin m, C i = C i₀ := by
      intro i
      apply Triangulation.edgeFinset_ext
      have hi := hσ i
      simp only [oneStepTriClauses, CNF.eval_append, Bool.and_eq_true] at hi
      have hexL := hi.1.2
      have hexR := hi.2
      simp only [CNF.eval_map_eq_true_iff, Finset.mem_toList, Finset.mem_sdiff,
        Clause.eval_eq_true_iff, List.mem_cons, List.not_mem_nil, or_false, exists_eq_left]
        at hexL hexR
      ext e
      by_cases he_i : e ∈ oneStepReachEdges (T i)
      · by_cases he_0 : e ∈ oneStepReachEdges (T i₀)
        · rw [hCi_iff i e he_i, hCi_iff i₀ e he_0]
        · have hfalse := hexL e ⟨he_i, he_0⟩
          have hnot_i : e ∉ (C i).edgeFinset := by
            rw [hCi_iff i e he_i, hfalse]; simp
          have hnot_0 : e ∉ (C i₀).edgeFinset := fun h ↦
            he_0 (applyParallelFlip_edgeFinset_subset_oneStepReachEdges hP (T i₀) (F i₀)
              (hF_valid i₀) h)
          simp [hnot_i, hnot_0]
      · have hnot_i : e ∉ (C i).edgeFinset := fun h ↦
          he_i (applyParallelFlip_edgeFinset_subset_oneStepReachEdges hP (T i) (F i)
            (hF_valid i) h)
        by_cases he_0 : e ∈ oneStepReachEdges (T i₀)
        · have hfalse := hexR e ⟨he_0, he_i⟩
          have hnot_0 : e ∉ (C i₀).edgeFinset := by
            rw [hCi_iff i₀ e he_0, hfalse]; simp
          simp [hnot_i, hnot_0]
        · have hnot_0 : e ∉ (C i₀).edgeFinset := fun h ↦
            he_0 (applyParallelFlip_edgeFinset_subset_oneStepReachEdges hP (T i₀) (F i₀)
              (hF_valid i₀) h)
          simp [hnot_i, hnot_0]
    exact ⟨C i₀, fun i ↦ parallelFlipReach_one_iff.mpr
      (parallelFlipStep_iff.mpr ⟨F i, hF_valid i, hC_eq i⟩)⟩
  · -- Completeness: given a common center `C`, build the satisfying assignment `σ`.
    rintro ⟨C, hC⟩
    have hsteps : ∀ i : Fin m, ∃ (F : Finset (ConvexEmptyQuad P))
        (hF : IsValidParallelFlip (T i) F), applyParallelFlip hP (T i) F hF = C :=
      fun i ↦ parallelFlipStep_iff.mp (parallelFlipReach_one_iff.mp (hC i))
    let F : Fin m → Finset (ConvexEmptyQuad P) := fun i ↦ (hsteps i).choose
    have hF_valid : ∀ i, IsValidParallelFlip (T i) (F i) := fun i ↦ (hsteps i).choose_spec.choose
    have hF_eq : ∀ i, applyParallelFlip hP (T i) (F i) (hF_valid i) = C :=
      fun i ↦ (hsteps i).choose_spec.choose_spec
    let σ : TwoSATVar P m → Bool
      | TwoSATVar.flip i q => decide (q ∈ F i)
      | TwoSATVar.center e => decide (e ∈ C.edgeFinset)
    refine ⟨σ, ?_⟩
    simp only [centerOneStepTwoSAT, CNF.eval_flatMap_eq_true_iff, List.mem_finRange, true_implies]
    intro i
    have hC_edges : C.edgeFinset =
        ((T i).edgeFinset \ (F i).image (ConvexEmptyQuad.presentDiag (T i))) ∪
          (F i).image (ConvexEmptyQuad.absentDiag (T i)) := by
      rw [← hF_eq i, applyParallelFlip_edgeFinset]
    have hC_sub_i : C.edgeFinset ⊆ oneStepReachEdges (T i) := by
      rw [← hF_eq i]
      exact applyParallelFlip_edgeFinset_subset_oneStepReachEdges hP (T i) (F i) (hF_valid i)
    have hC_sub_0 : C.edgeFinset ⊆ oneStepReachEdges (T i₀) := by
      rw [← hF_eq i₀]
      exact applyParallelFlip_edgeFinset_subset_oneStepReachEdges hP (T i₀) (F i₀) (hF_valid i₀)
    simp only [oneStepTriClauses, CNF.eval_append, Bool.and_eq_true]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · simp only [CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff, Finset.mem_toList,
        List.mem_filter, decide_eq_true_eq, Clause.eval_eq_true_iff, List.mem_cons,
        List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
      intro q₁ _ q₂ ⟨_, hc⟩
      by_cases h1 : q₁ ∈ F i
      · right
        have hnot2 : q₂ ∉ F i := fun h2 ↦ (hF_valid i).noConflict h1 h2 hc
        simp [σ, hnot2]
      · left; simp [σ, h1]
    · simp only [CNF.eval_flatMap_eq_true_iff, Finset.mem_toList]
      intro e heR
      by_cases heT : e ∈ (T i).edgeFinset
      · simp only [heT, ↓reduceIte]
        by_cases hex : ∃ q ∈ flippableQuads (T i), q.presentDiag (T i) = e
        · simp only [hex, ↓reduceDIte, CNF.eval_cons, CNF.eval_nil, Bool.and_true,
            Bool.and_eq_true, Clause.eval_eq_true_iff, List.mem_cons, List.not_mem_nil, or_false,
            exists_eq_or_imp, exists_eq_left]
          let q₀ := hex.choose
          have hq₀_fl : q₀ ∈ flippableQuads (T i) := hex.choose_spec.1
          have hq₀_eq : q₀.presentDiag (T i) = e := hex.choose_spec.2
          have hiff : e ∈ C.edgeFinset ↔ q₀ ∉ F i := by
            rw [hC_edges, Finset.mem_union, Finset.mem_sdiff, Finset.mem_image, Finset.mem_image]
            constructor
            · rintro (⟨_, hnot⟩ | ⟨q, hqF, hqa⟩)
              · intro hq₀F; exact hnot ⟨q₀, hq₀F, hq₀_eq⟩
              · exact absurd (hqa ▸ heT) (((hF_valid i).flippable hqF).absentDiag_spec hP).2.1
            · intro hnot
              left; refine ⟨heT, ?_⟩
              rintro ⟨q, hqF, hqp⟩
              have hqq := ((hF_valid i).flippable hqF).eq_of_presentDiag_eq hP
                (mem_flippableQuads.mp hq₀_fl) (hqp.trans hq₀_eq.symm)
              exact hnot (hqq ▸ hqF)
          by_cases hqF : q₀ ∈ F i
          · have hnotC : e ∉ C.edgeFinset := fun h ↦ hiff.mp h hqF
            exact ⟨Or.inl (by simp [σ, hnotC]), Or.inr (by simp [σ, q₀, hqF])⟩
          · have hCmem : e ∈ C.edgeFinset := hiff.mpr hqF
            exact ⟨Or.inr (by simp [σ, q₀, hqF]), Or.inl (by simp [σ, hCmem])⟩
        · simp only [hex, ↓reduceDIte, CNF.eval_cons, CNF.eval_nil, Bool.and_true,
            Clause.eval_eq_true_iff, List.mem_cons, List.not_mem_nil, or_false, exists_eq_left]
          have hCmem : e ∈ C.edgeFinset := by
            rw [hC_edges, Finset.mem_union, Finset.mem_sdiff]
            left; refine ⟨heT, ?_⟩
            rw [Finset.mem_image]
            rintro ⟨q, hqF, hqp⟩
            exact hex ⟨q, mem_flippableQuads.mpr ((hF_valid i).flippable hqF), hqp⟩
          simp [σ, hCmem]
      · simp only [heT, ↓reduceIte]
        have hex : ∃ q ∈ flippableQuads (T i), q.absentDiag (T i) = e := by
          simp only [oneStepReachEdges, Finset.mem_union, Finset.mem_image] at heR
          exact heR.resolve_left heT
        simp only [hex, ↓reduceDIte, CNF.eval_cons, CNF.eval_nil, Bool.and_true,
          Bool.and_eq_true, Clause.eval_eq_true_iff, List.mem_cons, List.not_mem_nil, or_false,
          exists_eq_or_imp, exists_eq_left]
        let q₀ := hex.choose
        have hq₀_fl : q₀ ∈ flippableQuads (T i) := hex.choose_spec.1
        have hq₀_eq : q₀.absentDiag (T i) = e := hex.choose_spec.2
        have hiff : e ∈ C.edgeFinset ↔ q₀ ∈ F i := by
          rw [hC_edges, Finset.mem_union, Finset.mem_sdiff, Finset.mem_image, Finset.mem_image]
          constructor
          · rintro (⟨heT', _⟩ | ⟨q, hqF, hqa⟩)
            · exact absurd heT' heT
            · have hqq := ((hF_valid i).flippable hqF).eq_of_absentDiag_eq hP
                (mem_flippableQuads.mp hq₀_fl) (hqa.trans hq₀_eq.symm)
              exact hqq ▸ hqF
          · intro hq₀F; exact Or.inr ⟨q₀, hq₀F, hq₀_eq⟩
        by_cases hqF : q₀ ∈ F i
        · have hCmem : e ∈ C.edgeFinset := hiff.mpr hqF
          exact ⟨Or.inr (by simp [σ, q₀, hqF]), Or.inl (by simp [σ, hCmem])⟩
        · have hnotC : e ∉ C.edgeFinset := fun h ↦ hqF (hiff.mp h)
          exact ⟨Or.inl (by simp [σ, hnotC]), Or.inr (by simp [σ, q₀, hqF])⟩
    · simp only [CNF.eval_map_eq_true_iff, Finset.mem_toList, Finset.mem_sdiff,
        Clause.eval_eq_true_iff, List.mem_cons, List.not_mem_nil, or_false, exists_eq_left]
      intro e ⟨_, hnot0⟩
      have hnotC : e ∉ C.edgeFinset := fun h ↦ hnot0 (hC_sub_0 h)
      simp [σ, hnotC]
    · simp only [CNF.eval_map_eq_true_iff, Finset.mem_toList, Finset.mem_sdiff,
        Clause.eval_eq_true_iff, List.mem_cons, List.not_mem_nil, or_false, exists_eq_left]
      intro e ⟨_, hnoti⟩
      have hnotC : e ∉ C.edgeFinset := fun h ↦ hnoti (hC_sub_i h)
      simp [σ, hnotC]

/-- **Membership in `Cslib.Complexity.TwoSAT`**: under any injective variable numbering
`enc : TwoSATVar P m → ℕ`, the relabeled formula belongs to `Cslib.Complexity.TwoSAT` iff a
common center triangulation at distance `≤ 1` exists. -/
theorem centerOneStepTwoSAT_mem_TwoSAT_iff {P : Finset Point2D} (hP : InGeneralPosition P)
    {m : ℕ} (T : Fin m → Triangulation P) (hm : 0 < m)
    {enc : TwoSATVar P m → ℕ} (henc : Function.Injective enc) :
    (centerOneStepTwoSAT T hm).relabel enc ∈ Cslib.Complexity.TwoSAT ↔
      ∃ C : Triangulation P, ∀ i : Fin m, ParallelFlipReach hP 1 (T i) C := by
  rw [Cslib.Complexity.mem_TwoSAT, CNF.satisfiable_relabel henc,
    centerOneStepTwoSAT_satisfiable_iff hP T hm]
  refine and_iff_right ?_
  intro c hc
  simp only [CNF.relabel, List.mem_map] at hc
  rcases hc with ⟨c₀, hc₀, rfl⟩
  simp only [Clause.relabel, List.length_map]
  exact (centerOneStepTwoSAT_width_le_two T hm c₀ hc₀).2

/-- **Implication-graph unsatisfiability characterization** via `CslibFrontier`: no common center
at parallel flip distance `≤ 1` exists iff `centerOneStepTwoSAT` contains a contradictory
implication cycle `v ⇒ ¬v ⇒ v`. -/
theorem centerOneStepTwoSAT_unsat_iff_cycle {P : Finset Point2D} (hP : InGeneralPosition P)
    {m : ℕ} (T : Fin m → Triangulation P) (hm : 0 < m) :
    (¬ ∃ C : Triangulation P, ∀ i : Fin m, ParallelFlipReach hP 1 (T i) C) ↔
      ∃ v : TwoSATVar P m,
        Relation.ReflTransGen (centerOneStepTwoSAT T hm).Implies (v, true) (v, false) ∧
        Relation.ReflTransGen (centerOneStepTwoSAT T hm).Implies (v, false) (v, true) := by
  rw [← centerOneStepTwoSAT_satisfiable_iff hP T hm,
    CNF.not_satisfiable_iff_of_width_le_two
      (fun c hc ↦ (centerOneStepTwoSAT_width_le_two T hm c hc).2)]
  have hnil : [] ∉ centerOneStepTwoSAT T hm := fun h ↦ by
    have := (centerOneStepTwoSAT_width_le_two T hm [] h).1
    simp at this
  simp [hnil]

/-- Non-degenerate joint-hypothesis witness for `centerOneStepTwoSAT`: on the 6-point convex
hexagon `hexPts`, `T = ![hexTriFan0, hexTriFan0]` admits `hexTriFan0` as a common center, so the
2-SAT instance is satisfiable (and `![hexTriFan0, hexTriFan1]` is unsatisfiable!). -/
theorem centerOneStepTwoSAT_hex_witness :
    (centerOneStepTwoSAT ![hexTriFan0, hexTriFan0] (by norm_num)).Satisfiable ∧
      ¬ (centerOneStepTwoSAT ![hexTriFan0, hexTriFan1] (by norm_num)).Satisfiable := by
  rw [centerOneStepTwoSAT_satisfiable_iff hexPts_inGeneralPosition,
    centerOneStepTwoSAT_satisfiable_iff hexPts_inGeneralPosition]
  refine ⟨⟨hexTriFan0, fun i ↦ ?_⟩, ?_⟩
  · fin_cases i <;>
      exact parallelFlipReach_one_iff.mpr
        (parallelFlipStep_refl hexPts_inGeneralPosition hexTriFan0)
  · exact (conflictOnlyTwoSAT_hex_counterexample
      (fun q ↦ (q.diagFinset.toList.head? |>.getD s(hexEquiv 0, hexEquiv 0)))).2

end Papers.arxiv_2603_22456
