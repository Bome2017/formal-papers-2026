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

public import Papers.arxiv_2603_22456.FacialTriangles
public import Papers.arxiv_2603_22456.Vizing
import Papers.arxiv_2603_22456.TwoSAT
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset

/-!
# Parallel-Flip Heuristics, Vizing `1/4`-Guarantee, and Crossing-Count Termination

Formalizes the dual-face conflict graph and crossing-count heuristic machinery in Section 6 of
`arXiv:2603.22456` (`main.tex:394-404`):
* **Dual-face conflict graph & Vizing `≥ 1/4` parallel-flip guarantee (`main.tex:399`)**: for any
  subset `S` of flippable quadrilaterals in a triangulation `T` (in particular the target-
  introducing quadrilaterals `targetIntroQuads T T'`), the dual conflict graph on bounded facial
  triangles of `T` has maximum degree `Δ ≤ 3`. Applying Vizing's theorem (`vizing_edgeColorable`,
  Misra–Gries 1992) produces a `4`-edge-coloring whose largest color class yields a valid parallel
  flip `F ⊆ S` with `S.card ≤ 4 * F.card`.
* **Crossing count and exact parallel-flip delta (`main.tex:396-404`)**: exact formula for the
  change in `crossingCount T T'` under any valid parallel flip `F`, strict crossing reduction for
  target-introducing flips, and general finite termination (`pflipDist ≤ crossingCount`) for any
  strictly crossing-decreasing parallel-flip heuristic.

## Main definitions

* `Papers.arxiv_2603_22456.facialTriangles`, `Papers.arxiv_2603_22456.dualConflictGraph`,
  `Papers.arxiv_2603_22456.targetIntroQuads`.
* `Papers.arxiv_2603_22456.edgeCrossings`, `Papers.arxiv_2603_22456.crossingCount`.

## Main results

* `Papers.arxiv_2603_22456.dualConflictGraph_maxDegree_le_three`.
* `Papers.arxiv_2603_22456.exists_quarter_parallelFlip`,
  `Papers.arxiv_2603_22456.exists_quarter_targetIntro_parallelFlip`.
* `Papers.arxiv_2603_22456.crossingCount_applyParallelFlip`,
  `Papers.arxiv_2603_22456.greedy_crossing_heuristic_terminates`.
-/

public section

namespace Papers.arxiv_2603_22456

open Finset Set SimpleGraph

/-! ### Section 6.1: Dual-Face Conflict Graph and Vizing `≥ 1/4` Guarantee (`main.tex:399`) -/

/-- Bounded facial triangles of a triangulation `T`: empty `3`-element subsets of `P` whose three
edges all belong to `T`. -/
noncomputable def facialTriangles {P : Finset Point2D} (T : Triangulation P) :
    Finset (Finset P) :=
  let _ := Classical.decPred fun t : Finset P ↦
    IsEmptyTriangle P t ∧ ∀ a ∈ t, ∀ b ∈ t, a ≠ b → s(a, b) ∈ T.edgeFinset
  ((Finset.univ : Finset P).powersetCard 3).filter fun t ↦
    IsEmptyTriangle P t ∧ ∀ a ∈ t, ∀ b ∈ t, a ≠ b → s(a, b) ∈ T.edgeFinset

theorem mem_facialTriangles {P : Finset Point2D} {T : Triangulation P} {t : Finset P} :
    t ∈ facialTriangles T ↔
      t.card = 3 ∧ IsEmptyTriangle P t ∧ ∀ a ∈ t, ∀ b ∈ t, a ≠ b → s(a, b) ∈ T.edgeFinset := by
  unfold facialTriangles
  let _ : DecidablePred (fun t : Finset P ↦
    IsEmptyTriangle P t ∧ ∀ a ∈ t, ∀ b ∈ t, a ≠ b → s(a, b) ∈ T.edgeFinset) := Classical.decPred _
  rw [Finset.mem_filter, Finset.mem_powersetCard]
  exact ⟨fun ⟨⟨_, hc⟩, he, h⟩ ↦ ⟨hc, he, h⟩,
    fun ⟨hc, he, h⟩ ↦ ⟨⟨Finset.subset_univ t, hc⟩, he, h⟩⟩

/-- The dual-face conflict graph on `facialTriangles T` induced by a subset `S` of flippable
quadrilaterals (`main.tex:399`): two distinct facial triangles are adjacent when they form the two
halves of some quadrilateral `q ∈ S`. -/
noncomputable def dualConflictGraph {P : Finset Point2D} (T : Triangulation P)
    (S : Finset (ConvexEmptyQuad P)) : SimpleGraph (facialTriangles T) where
  Adj t₁ t₂ := t₁ ≠ t₂ ∧ ∃ q ∈ S, t₁.1 ⊆ q.verts ∧ t₂.1 ⊆ q.verts
  symm := ⟨fun _ _ ⟨hne, q, hq, h1, h2⟩ ↦ ⟨hne.symm, q, hq, h2, h1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Helper: every flippable convex empty quadrilateral `q` in `T` decomposes uniquely into two
distinct facial triangles of `T` whose union is `q.verts` and whose intersection is the pair of
endpoints of `q.presentDiag T`. -/
private theorem flippable_two_facialTriangles {P : Finset Point2D} (hP : InGeneralPosition P)
    {T : Triangulation P} {q : ConvexEmptyQuad P} (hq : IsFlippableIn T q) :
    ∃ (t₁ t₂ : facialTriangles T),
      t₁ ≠ t₂ ∧ t₁.1 ⊆ q.verts ∧ t₂.1 ⊆ q.verts ∧ t₁.1 ∪ t₂.1 = q.verts ∧
      (∀ t : facialTriangles T, t.1 ⊆ q.verts → t = t₁ ∨ t = t₂) ∧
      ∃ a c : P, a ≠ c ∧ q.presentDiag T = s(a, c) ∧ a ∈ t₁.1 ∧ c ∈ t₁.1 ∧
        a ∈ t₂.1 ∧ c ∈ t₂.1 := by
  obtain ⟨u₁, u₂, u₃, u₄, hv, o1, o2, o3, o4⟩ := q.exists_ccw_cycle hP
  obtain ⟨hdf, hbe⟩ := q.diagFinset_and_boundaryEdges_of_ccw hv o1 o2 o3 o4
  have hp_mem : q.presentDiag T ∈ q.diagFinset := q.mem_diagFinset.mpr (hq.presentDiag_spec hP).1
  rw [hdf, Finset.mem_insert, Finset.mem_singleton] at hp_mem
  -- Orient `(a, b, c, d)` CCW so that `q.presentDiag T = s(a, c)`.
  have hex_align : ∃ a b c d : P,
      q.verts = {a, b, c, d} ∧ q.presentDiag T = s(a, c) ∧ q.absentDiag T = s(b, d) ∧
      0 < orient2d a.1 b.1 c.1 ∧ 0 < orient2d b.1 c.1 d.1 ∧
      0 < orient2d c.1 d.1 a.1 ∧ 0 < orient2d d.1 a.1 b.1 := by
    have hdiag_ne := (hq.absentDiag_spec hP).2.2.1
    have ha_mem : q.absentDiag T ∈ q.diagFinset := q.mem_diagFinset.mpr (hq.absentDiag_spec hP).1
    rw [hdf, Finset.mem_insert, Finset.mem_singleton] at ha_mem
    rcases hp_mem with hp | hp
    · refine ⟨u₁, u₂, u₃, u₄, hv, hp, ?_, o1, o2, o3, o4⟩
      rcases ha_mem with ha | ha
      · exact absurd (ha.trans hp.symm) hdiag_ne
      · exact ha
    · refine ⟨u₂, u₃, u₄, u₁, ?_, hp, ?_, o2, o3, o4, o1⟩
      · rw [hv]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
      · rcases ha_mem with ha | ha
        · exact ha.trans Sym2.eq_swap
        · exact absurd (ha.trans hp.symm) hdiag_ne
  obtain ⟨a, b, c, d, hqv, hp_eq, ha_eq, p1, p2, p3, p4⟩ := hex_align
  obtain ⟨_, hqbe⟩ := q.diagFinset_and_boundaryEdges_of_ccw hqv p1 p2 p3 p4
  have hfl := isFlippableIn_iff.mp hq
  have habT : s(a, b) ∈ T.edgeFinset := hfl (by simp [hqbe])
  have hbcT : s(b, c) ∈ T.edgeFinset := hfl (by simp [hqbe])
  have hcdT : s(c, d) ∈ T.edgeFinset := hfl (by simp [hqbe])
  have hdaT : s(d, a) ∈ T.edgeFinset := hfl (by simp [hqbe])
  have hacT : s(a, c) ∈ T.edgeFinset := hp_eq ▸ (hq.presentDiag_spec hP).2
  have hbdNot : s(b, d) ∉ T.edgeFinset := ha_eq ▸ (hq.absentDiag_spec hP).2.1
  have hab_ne : a ≠ b := fun h ↦ by subst h; simp at p1
  have hac_ne : a ≠ c := fun h ↦ by subst h; simp at p1
  have had_ne : a ≠ d := fun h ↦ by subst h; simp at p3
  have hbc_ne : b ≠ c := fun h ↦ by subst h; simp at p1
  have hbd_ne : b ≠ d := fun h ↦ by subst h; simp at p2
  have hcd_ne : c ≠ d := fun h ↦ by subst h; simp at p2
  have hpts_q : q.points = {a.1, b.1, c.1, d.1} := by simp [ConvexEmptyQuad.points_eq, hqv]
  have hisl_q : EuclideanGeometry.IsIslandIn P q.points :=
    q.points_eq.symm ▸ q.isFourHole.isIslandIn
  have hmk_emp : ∀ x y z : P, x ≠ y → x ≠ z → y ≠ z →
      ({x, y, z} : Finset P) ⊆ q.verts → IsEmptyTriangle P {x, y, z} := by
    intro x y z hxy hxz hyz hsub
    rw [isEmptyTriangle_iff]
    let pts : Finset Point2D := ({x, y, z} : Finset P).map ⟨Subtype.val, Subtype.val_injective⟩
    have hpts_eq : pts = {x.1, y.1, z.1} := by simp [pts]
    have hpts_sub_q : pts ⊆ q.points := by
      intro p hp
      rcases Finset.mem_map.mp hp with ⟨w, hw, rfl⟩
      rw [ConvexEmptyQuad.points_eq]
      exact Finset.mem_map.mpr ⟨w, hsub hw, rfl⟩
    have hpts_sub : pts ⊆ P := fun p hp ↦ by
      rcases Finset.mem_map.mp hp with ⟨w, -, rfl⟩; exact w.2
    have hcard : pts.card = 3 := by
      rw [Finset.card_map]
      simp [Finset.card_insert_of_notMem, hxy, hxz, hyz]
    have hconv : EuclideanGeometry.IsInConvexPosition pts :=
      q.isFourHole.isInConvexPosition.subset (by simpa [ConvexEmptyQuad.points_eq] using hpts_sub_q)
    have hisl : EuclideanGeometry.IsIslandIn P pts := by
      rw [EuclideanGeometry.isIslandIn_iff]
      refine ⟨hpts_sub, Set.Subset.antisymm ?_
        (Set.subset_inter (subset_convexHull ℝ _) (Finset.coe_subset.mpr hpts_sub))⟩
      rintro p ⟨hp_ch, hpP⟩
      rw [Finset.mem_coe] at hpP ⊢
      have hpq : p ∈ q.points :=
        hisl_q.mem_of_mem_convexHull hpP
          (convexHull_mono (Finset.coe_subset.mpr hpts_sub_q) hp_ch)
      by_contra hnot
      have hsub_sdiff : (pts : Set Point2D) ⊆ (q.points : Set Point2D) \ {p} := fun w hw ↦
        ⟨hpts_sub_q (Finset.mem_coe.mp hw), fun hwp ↦ hnot (hwp ▸ Finset.mem_coe.mp hw)⟩
      exact (EuclideanGeometry.isInConvexPosition_iff.mp
        (q.points_eq.symm ▸ q.isFourHole.isInConvexPosition) p hpq)
        (convexHull_mono hsub_sdiff hp_ch)
    exact EuclideanGeometry.isKHoleIn_iff.mpr ⟨hpts_sub, hcard, hconv, hisl⟩
  have ht1_mem : ({a, b, c} : Finset P) ∈ facialTriangles T := by
    rw [mem_facialTriangles]
    refine ⟨by simp [Finset.card_insert_of_notMem, hab_ne, hac_ne, hbc_ne],
      hmk_emp a b c hab_ne hac_ne hbc_ne (fun x hx ↦ by
        simp only [hqv, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl <;> simp), ?_⟩
    intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact habT
    · exact hacT
    · rwa [Sym2.eq_swap]
    · exact absurd rfl hxy
    · exact hbcT
    · rwa [Sym2.eq_swap]
    · rwa [Sym2.eq_swap]
    · exact absurd rfl hxy
  have ht2_mem : ({a, c, d} : Finset P) ∈ facialTriangles T := by
    rw [mem_facialTriangles]
    refine ⟨by simp [Finset.card_insert_of_notMem, hac_ne, had_ne, hcd_ne],
      hmk_emp a c d hac_ne had_ne hcd_ne (fun x hx ↦ by
        simp only [hqv, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl <;> simp), ?_⟩
    intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact hacT
    · rwa [Sym2.eq_swap]
    · rwa [Sym2.eq_swap]
    · exact absurd rfl hxy
    · exact hcdT
    · exact hdaT
    · rwa [Sym2.eq_swap]
    · exact absurd rfl hxy
  let t₁ : facialTriangles T := ⟨{a, b, c}, ht1_mem⟩
  let t₂ : facialTriangles T := ⟨{a, c, d}, ht2_mem⟩
  refine ⟨t₁, t₂, ?_, ?_, ?_, ?_, ?_, a, c, hac_ne, hp_eq, by simp [t₁], by simp [t₁],
    by simp [t₂], by simp [t₂]⟩
  · intro heq
    have hb1 : b ∈ t₁.1 := by simp [t₁]
    rw [heq] at hb1
    simp only [t₂, Finset.mem_insert, Finset.mem_singleton] at hb1
    rcases hb1 with h | h | h
    · exact hab_ne h.symm
    · exact hbc_ne h
    · exact hbd_ne h
  · intro x hx; simp only [t₁, hqv, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl <;> simp
  · intro x hx; simp only [t₂, hqv, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl <;> simp
  · ext x; simp only [t₁, t₂, hqv, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  · intro t ht_sub
    obtain ⟨ht_card, -, ht_edges⟩ := mem_facialTriangles.mp t.2
    by_cases hbt : b ∈ t.1
    · left; apply Subtype.ext
      have hdnot : d ∉ t.1 := fun hdt ↦ hbdNot (ht_edges b hbt d hdt hbd_ne)
      have hsub1 : t.1 ⊆ {a, b, c} := fun x hx ↦ by
        have hxq := ht_sub hx
        simp only [hqv, Finset.mem_insert, Finset.mem_singleton] at hxq
        rcases hxq with rfl | rfl | rfl | rfl
        · simp
        · simp
        · simp
        · exact absurd hx hdnot
      exact Finset.eq_of_subset_of_card_le hsub1
        (by rw [ht_card, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_singleton] <;> simp [hab_ne, hac_ne, hbc_ne])
    · right; apply Subtype.ext
      have hsub2 : t.1 ⊆ {a, c, d} := fun x hx ↦ by
        have hxq := ht_sub hx
        simp only [hqv, Finset.mem_insert, Finset.mem_singleton] at hxq
        rcases hxq with rfl | rfl | rfl | rfl
        · simp
        · exact absurd hx hbt
        · simp
        · simp
      exact Finset.eq_of_subset_of_card_le hsub2
        (by rw [ht_card, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_singleton] <;> simp [hac_ne, had_ne, hcd_ne])

/-- **Bounded dual degree (`main.tex:399`)**: since bounded faces are triangles, every facial
triangle of `T` has at most `3` incident edges in `dualConflictGraph T S` (`maxDegree ≤ 3`). -/
theorem dualConflictGraph_maxDegree_le_three {P : Finset Point2D} (hP : InGeneralPosition P)
    (T : Triangulation P) (S : Finset (ConvexEmptyQuad P))
    (hS : ∀ q ∈ S, IsFlippableIn T q)
    [DecidableRel (dualConflictGraph T S).Adj] :
    (dualConflictGraph T S).maxDegree ≤ 3 := by
  classical
  apply SimpleGraph.maxDegree_le_of_forall_degree_le
  intro t
  have ht_card : t.1.card = 3 := (mem_facialTriangles.mp t.2).1
  obtain ⟨x, y, z, hxy, hxz, hyz, ht_eq⟩ := Finset.card_eq_three.mp ht_card
  let triEdges : Finset (Sym2 P) := {s(x, y), s(y, z), s(z, x)}
  have htri_card : triEdges.card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
      (by simp)))
  have hmap : ∀ t' ∈ (dualConflictGraph T S).neighborFinset t,
      ∃ q ∈ S, t.1 ⊆ q.verts ∧ t'.1 ⊆ q.verts ∧ q.presentDiag T ∈ triEdges := by
    intro t' ht'
    have hadj : (dualConflictGraph T S).Adj t t' :=
      (SimpleGraph.mem_neighborFinset _ _ _).mp ht'
    obtain ⟨_, q, hqS, h1, h2⟩ := hadj
    obtain ⟨u₁, u₂, _, _, _, _, hall, a, c, hac, hp, ha1, hc1, ha2, hc2⟩ :=
      flippable_two_facialTriangles hP (hS q hqS)
    have ha_t : a ∈ t.1 := by
      rcases hall t h1 with rfl | rfl <;> assumption
    have hc_t : c ∈ t.1 := by
      rcases hall t h1 with rfl | rfl <;> assumption
    refine ⟨q, hqS, h1, h2, ?_⟩
    rw [hp]
    rw [ht_eq] at ha_t hc_t
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha_t hc_t
    rcases ha_t with rfl | rfl | rfl <;> rcases hc_t with rfl | rfl | rfl
    · exact absurd rfl hac
    · simp [triEdges]
    · simp [triEdges, Sym2.eq_swap]
    · simp [triEdges, Sym2.eq_swap]
    · exact absurd rfl hac
    · simp [triEdges]
    · simp [triEdges]
    · simp [triEdges, Sym2.eq_swap]
    · exact absurd rfl hac
  let f : facialTriangles T → Sym2 P := fun t' ↦
    if h : t' ∈ (dualConflictGraph T S).neighborFinset t then (hmap t' h).choose.presentDiag T
    else s(x, y)
  have hdeg : (dualConflictGraph T S).degree t = ((dualConflictGraph T S).neighborFinset t).card :=
    rfl
  rw [hdeg]
  refine le_trans ?_ htri_card
  refine Finset.card_le_card_of_injOn f (fun t' ht' ↦ ?_) (fun t₁ ht₁ t₂ ht₂ hfeq ↦ ?_)
  · rw [Finset.mem_coe] at ht'
    simp only [f, ht', ↓reduceDIte]
    exact (hmap t' ht').choose_spec.2.2.2
  · rw [Finset.mem_coe] at ht₁ ht₂
    simp only [f, ht₁, ht₂, ↓reduceDIte] at hfeq
    let q₁ := (hmap t₁ ht₁).choose
    let q₂ := (hmap t₂ ht₂).choose
    have hq1 := (hmap t₁ ht₁).choose_spec
    have hq2 := (hmap t₂ ht₂).choose_spec
    have hq_eq : q₁ = q₂ :=
      (hS q₁ hq1.1).eq_of_presentDiag_eq hP (hS q₂ hq2.1) hfeq
    obtain ⟨u₁, u₂, _, _, _, _, hall, -⟩ := flippable_two_facialTriangles hP (hS q₁ hq1.1)
    have hne1 : t ≠ t₁ := ((SimpleGraph.mem_neighborFinset _ _ _).mp ht₁).1
    have hne2 : t ≠ t₂ := ((SimpleGraph.mem_neighborFinset _ _ _).mp ht₂).1
    have ht_in := hall t hq1.2.1
    have ht1_in := hall t₁ hq1.2.2.1
    have ht2_in := hall t₂ (hq_eq ▸ hq2.2.2.1)
    rcases ht_in with rfl | rfl <;> rcases ht1_in with rfl | rfl <;> rcases ht2_in with rfl | rfl
    · exact absurd rfl hne1
    · exact absurd rfl hne1
    · exact absurd rfl hne2
    · rfl
    · rfl
    · exact absurd rfl hne2
    · exact absurd rfl hne1
    · exact absurd rfl hne1

/-- Helper: two conflicting flippable quads in `T` share a common facial triangle of `T`. -/
private theorem conflict_exists_shared_facialTriangle {P : Finset Point2D}
    (hP : InGeneralPosition P) {T : Triangulation P} {q₁ q₂ : ConvexEmptyQuad P}
    (hq₁ : IsFlippableIn T q₁) (hq₂ : IsFlippableIn T q₂) (hconf : QuadsConflictIn T q₁ q₂) :
    ∃ t : facialTriangles T, t.1 ⊆ q₁.verts ∧ t.1 ⊆ q₂.verts := by
  obtain ⟨hne, hmem⟩ := quadsConflictIn_iff.mp hconf
  obtain ⟨u₁, u₂, hu_ne, hu1_sub, hu2_sub, _, _, a, c, hac, hp1, ha1, hc1, ha2, hc2⟩ :=
    flippable_two_facialTriangles hP hq₁
  obtain ⟨v₁, v₂, hv_ne, hv1_sub, hv2_sub, hv_union, _, -⟩ :=
    flippable_two_facialTriangles hP hq₂
  -- `s(a, c) = q₁.presentDiag T ∈ q₂.boundaryEdges`, so `a, c ∈ q₂.verts` and `q₁, q₂` share ≥ 3
  -- vertices, hence one of `u₁, u₂` lies inside `q₂.verts`.
  have hge := (quadsConflictIn_iff_card_inter_ge_three hP hq₁ hq₂ hne).mp hconf
  have hcard1 : u₁.1.card = 3 := (mem_facialTriangles.mp u₁.2).1
  have hcard2 : u₂.1.card = 3 := (mem_facialTriangles.mp u₂.2).1
  have hac_q2 : a ∈ q₂.verts ∧ c ∈ q₂.verts := by
    rw [hp1] at hmem
    have hbd := q₂.isBoundaryEdge_iff.mp (q₂.mem_boundaryEdges.mp hmem)
    exact ⟨hbd.2.1 a (by simp), hbd.2.1 c (by simp)⟩
  -- Since `|q₁.verts ∩ q₂.verts| ≥ 3`, pick a third vertex `x ∈ (q₁.verts ∩ q₂.verts) \ {a, c}`.
  have hex_x : ∃ x ∈ q₁.verts ∩ q₂.verts, x ≠ a ∧ x ≠ c := by
    by_contra hnone; push Not at hnone
    have hsub : q₁.verts ∩ q₂.verts ⊆ {a, c} := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hxa : x = a
      · exact Or.inl hxa
      · exact Or.inr (hnone x hx hxa)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_le_two)
    omega
  obtain ⟨x, hx_inter, hxa, hxc⟩ := hex_x
  have hx1 : x ∈ q₁.verts := (Finset.mem_inter.mp hx_inter).1
  have hx2 : x ∈ q₂.verts := (Finset.mem_inter.mp hx_inter).2
  -- Show `u₁.1 = {a, c, x}` or `u₂.1 = {a, c, x}` (since `u₁ ∪ u₂ = q₁.verts`).
  have hu_union : u₁.1 ∪ u₂.1 = q₁.verts := by
    -- Wait: extract from `u₁.1 ⊆ q₁.verts`, `u₂.1 ⊆ q₁.verts`, `u₁ ≠ u₂`, `q₁.verts.card = 4`.
    have hsub : u₁.1 ∪ u₂.1 ⊆ q₁.verts := Finset.union_subset hu1_sub hu2_sub
    have hlt : 3 < (u₁.1 ∪ u₂.1).card := by
      have hne_val : u₁.1 ≠ u₂.1 := fun h ↦ hu_ne (Subtype.ext h)
      have hss : u₁.1 ⊂ u₁.1 ∪ u₂.1 := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.subset_union_left, fun heq ↦ hne_val ?_⟩
        exact (Finset.eq_of_subset_of_card_le (heq.symm ▸ Finset.subset_union_right)
          (by rw [hcard1, hcard2])).symm
      rw [← hcard1]; exact Finset.card_lt_card hss
    exact Finset.eq_of_subset_of_card_le hsub (by rw [q₁.card_verts]; omega)
  have hx_in : x ∈ u₁.1 ∨ x ∈ u₂.1 := Finset.mem_union.mp (hu_union.symm ▸ hx1)
  have hcard_acx : ({a, c, x} : Finset P).card = 3 := by
    simp [Finset.card_insert_of_notMem, hac, hxa.symm, hxc.symm]
  rcases hx_in with hxu1 | hxu2
  · have hu1_eq : u₁.1 = {a, c, x} := (Finset.eq_of_subset_of_card_le
      (fun w hw ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> assumption)
      (by rw [hcard1, hcard_acx])).symm
    refine ⟨u₁, hu1_sub, fun w hw ↦ ?_⟩
    rw [hu1_eq] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact hac_q2.1
    · exact hac_q2.2
    · exact hx2
  · have hu2_eq : u₂.1 = {a, c, x} := (Finset.eq_of_subset_of_card_le
      (fun w hw ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> assumption)
      (by rw [hcard2, hcard_acx])).symm
    refine ⟨u₂, hu2_sub, fun w hw ↦ ?_⟩
    rw [hu2_eq] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact hac_q2.1
    · exact hac_q2.2
    · exact hx2

/-- **Vizing / Misra–Gries `≥ 1/4` parallel-flip guarantee (`main.tex:399`)**: for any subset
`S ⊆ flippableQuads T`, there exists a valid parallel flip `F ⊆ S` with `S.card ≤ 4 * F.card`. -/
theorem exists_quarter_parallelFlip {P : Finset Point2D} (hP : InGeneralPosition P)
    (T : Triangulation P) (S : Finset (ConvexEmptyQuad P))
    (hS : ∀ q ∈ S, IsFlippableIn T q) :
    ∃ F : Finset (ConvexEmptyQuad P), F ⊆ S ∧ IsValidParallelFlip T F ∧ S.card ≤ 4 * F.card := by
  classical
  let G := dualConflictGraph T S
  have hmax : G.maxDegree ≤ 3 := dualConflictGraph_maxDegree_le_three hP T S hS
  have hcol_d : G.EdgeColorable (G.maxDegree + 1) := vizing_edgeColorable G
  rw [SimpleGraph.edgeColorable_iff_edgeColorableWith] at hcol_d
  obtain ⟨c_raw⟩ := hcol_d
  let c : G.edgeSet → Fin 4 := fun e ↦ Fin.castLE (by omega) (c_raw e)
  have hc_proper : ∀ {e f : G.edgeSet} {x : facialTriangles T},
      e ≠ f → x ∈ e.1 → x ∈ f.1 → c e ≠ c f := by
    intro e f x hef hxe hxf heq
    have hraw : c_raw e = c_raw f := Fin.ext (by simpa [c] using congrArg Fin.val heq)
    exact c_raw.ne_of_mem hef hxe hxf hraw
  -- Map each `q ∈ S` to its edge `s(t₁, t₂) ∈ G.edgeSet`.
  have hpair : ∀ q ∈ S, ∃ (t₁ t₂ : facialTriangles T),
      t₁ ≠ t₂ ∧ t₁.1 ⊆ q.verts ∧ t₂.1 ⊆ q.verts ∧ t₁.1 ∪ t₂.1 = q.verts ∧
      s(t₁, t₂) ∈ G.edgeSet := by
    intro q hq
    obtain ⟨t₁, t₂, hne, h1, h2, hunion, -⟩ := flippable_two_facialTriangles hP (hS q hq)
    exact ⟨t₁, t₂, hne, h1, h2, hunion, ⟨hne, q, hq, h1, h2⟩⟩
  let qEdge : ∀ q ∈ S, G.edgeSet := fun q hq ↦
    ⟨s((hpair q hq).choose, (hpair q hq).choose_spec.choose),
      (hpair q hq).choose_spec.choose_spec.2.2.2.2⟩
  let colorOf : ConvexEmptyQuad P → Fin 4 := fun q ↦
    if hq : q ∈ S then c (qEdge q hq) else 0
  let cls : Fin 4 → Finset (ConvexEmptyQuad P) := fun k ↦ S.filter fun q ↦ colorOf q = k
  have hsum : ∑ k : Fin 4, (cls k).card = S.card := by
    have hpart := Finset.card_eq_sum_card_fiberwise (s := S) (t := Finset.univ)
      (f := colorOf) (fun _ _ ↦ Finset.mem_univ _)
    simpa [cls] using hpart.symm
  have hex_k : ∃ k : Fin 4, S.card ≤ 4 * (cls k).card := by
    by_contra hnone; push Not at hnone
    have hlt : ∑ k : Fin 4, 4 * (cls k).card < ∑ _k : Fin 4, S.card :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty) (fun k _ ↦ hnone k)
    rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at hlt
    omega
  obtain ⟨k, hk⟩ := hex_k
  refine ⟨cls k, Finset.filter_subset _ S, ?_, hk⟩
  rw [isValidParallelFlip_iff]
  refine ⟨fun q hq ↦ hS q (Finset.mem_filter.mp hq).1, fun q₁ hq₁ q₂ hq₂ hconf ↦ ?_⟩
  have hq1S : q₁ ∈ S := (Finset.mem_filter.mp hq₁).1
  have hq2S : q₂ ∈ S := (Finset.mem_filter.mp hq₂).1
  have hc1 : c (qEdge q₁ hq1S) = k := by
    have h := (Finset.mem_filter.mp hq₁).2
    simpa [colorOf, hq1S, ↓reduceDIte] using h
  have hc2 : c (qEdge q₂ hq2S) = k := by
    have h := (Finset.mem_filter.mp hq₂).2
    simpa [colorOf, hq2S, ↓reduceDIte] using h
  obtain ⟨t, ht1, ht2⟩ := conflict_exists_shared_facialTriangle hP (hS q₁ hq1S) (hS q₂ hq2S) hconf
  have hne_q : q₁ ≠ q₂ := (quadsConflictIn_iff.mp hconf).1
  have hne_e : qEdge q₁ hq1S ≠ qEdge q₂ hq2S := by
    intro heq
    have hval : (qEdge q₁ hq1S).1 = (qEdge q₂ hq2S).1 := congrArg Subtype.val heq
    set a₁ := (hpair q₁ hq1S).choose
    set b₁ := (hpair q₁ hq1S).choose_spec.choose
    set a₂ := (hpair q₂ hq2S).choose
    set b₂ := (hpair q₂ hq2S).choose_spec.choose
    have hu1 : a₁.1 ∪ b₁.1 = q₁.verts := (hpair q₁ hq1S).choose_spec.choose_spec.2.2.2.1
    have hu2 : a₂.1 ∪ b₂.1 = q₂.verts := (hpair q₂ hq2S).choose_spec.choose_spec.2.2.2.1
    have hsval : s(a₁, b₁) = s(a₂, b₂) := hval
    apply hne_q; apply ConvexEmptyQuad.ext
    rw [← hu1, ← hu2]
    rcases Sym2.eq_iff.mp hsval with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb]
    · rw [ha, hb, Finset.union_comm]
  have ht_in1 : t ∈ (qEdge q₁ hq1S).1 := by
    obtain ⟨u₁, u₂, _, hu1, hu2, _, hall, -⟩ := flippable_two_facialTriangles hP (hS q₁ hq1S)
    have hspec := (hpair q₁ hq1S).choose_spec.choose_spec
    have h1 := hall _ hspec.2.1
    have h2 := hall _ hspec.2.2.1
    have ht_in := hall t ht1
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hspec.1
    · rcases ht_in with rfl | rfl
      · exact Sym2.mem_iff.mpr (Or.inl h1.symm)
      · exact Sym2.mem_iff.mpr (Or.inr h2.symm)
    · rcases ht_in with rfl | rfl
      · exact Sym2.mem_iff.mpr (Or.inr h2.symm)
      · exact Sym2.mem_iff.mpr (Or.inl h1.symm)
    · exact absurd (h1.trans h2.symm) hspec.1
  have ht_in2 : t ∈ (qEdge q₂ hq2S).1 := by
    obtain ⟨u₁, u₂, _, hu1, hu2, _, hall, -⟩ := flippable_two_facialTriangles hP (hS q₂ hq2S)
    have hspec := (hpair q₂ hq2S).choose_spec.choose_spec
    have h1 := hall _ hspec.2.1
    have h2 := hall _ hspec.2.2.1
    have ht_in := hall t ht2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hspec.1
    · rcases ht_in with rfl | rfl
      · exact Sym2.mem_iff.mpr (Or.inl h1.symm)
      · exact Sym2.mem_iff.mpr (Or.inr h2.symm)
    · rcases ht_in with rfl | rfl
      · exact Sym2.mem_iff.mpr (Or.inr h2.symm)
      · exact Sym2.mem_iff.mpr (Or.inl h1.symm)
    · exact absurd (h1.trans h2.symm) hspec.1
  exact hc_proper hne_e ht_in1 ht_in2 (hc1.trans hc2.symm)

/-! ### Section 6.2: Crossing Counts, Target-Introducing Flips, and Exact Delta (`main.tex:396`) -/

/-- Number of edges in triangulation `T'` properly crossing edge `e` (`main.tex:396`). -/
noncomputable def edgeCrossings {P : Finset Point2D} (e : Sym2 P) (T' : Triangulation P) : ℕ :=
  let _ := Classical.decPred (fun f : Sym2 P ↦ PEdgeCross e f)
  (T'.edgeFinset.filter fun f ↦ PEdgeCross e f).card

/-- Total number of proper edge intersections between triangulations `T` and `T'`
(`main.tex:396`). -/
noncomputable def crossingCount {P : Finset Point2D} (T T' : Triangulation P) : ℕ :=
  ∑ e ∈ T.edgeFinset, edgeCrossings e T'

theorem edgeCrossings_eq_card_filter {P : Finset Point2D} (e : Sym2 P) (T' : Triangulation P)
    [DecidablePred fun f : Sym2 P ↦ PEdgeCross e f] :
    edgeCrossings e T' = (T'.edgeFinset.filter fun f ↦ PEdgeCross e f).card := by
  unfold edgeCrossings
  dsimp only
  congr 1; ext f; simp

theorem edgeCrossings_eq_sum {P : Finset Point2D} (e : Sym2 P) (T' : Triangulation P)
    [DecidablePred fun f : Sym2 P ↦ PEdgeCross e f] :
    edgeCrossings e T' = ∑ f ∈ T'.edgeFinset, if PEdgeCross e f then 1 else 0 := by
  rw [edgeCrossings_eq_card_filter, Finset.card_eq_sum_ones, Finset.sum_filter]

theorem crossingCount_eq_sum {P : Finset Point2D} (T T' : Triangulation P) :
    crossingCount T T' = ∑ e ∈ T.edgeFinset, edgeCrossings e T' := by rfl

theorem crossingCount_symm {P : Finset Point2D} (T T' : Triangulation P) :
    crossingCount T T' = crossingCount T' T := by
  classical
  simp only [crossingCount, edgeCrossings, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases h : PEdgeCross e f
  · simp [h, pEdgeCross_symm h]
  · have h' : ¬ PEdgeCross f e := fun hfe ↦ h (pEdgeCross_symm hfe)
    simp [h, h']

theorem edgeCrossings_eq_zero_of_mem {P : Finset Point2D} (hP : InGeneralPosition P)
    {T' : Triangulation P} {e : Sym2 P} (he : e ∈ T'.edgeFinset) :
    edgeCrossings e T' = 0 := by
  classical
  rw [edgeCrossings, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro f hf hcr
  exact (isCrossingFree_iff_not_edgeCross hP).mp T'.crossingFree e (T'.mem_edgeFinset.mp he)
    f (T'.mem_edgeFinset.mp hf) hcr

theorem edgeCrossings_pos_of_notMem {P : Finset Point2D} (hP : InGeneralPosition P)
    {T' : Triangulation P} {e : Sym2 P} (hnd : ¬ e.IsDiag) (he : e ∉ T'.edgeFinset) :
    0 < edgeCrossings e T' := by
  classical
  obtain ⟨f, hf, hcr⟩ := T'.exists_crossing_of_notMem hP hnd he
  rw [edgeCrossings, Finset.card_pos]
  exact ⟨f, Finset.mem_filter.mpr ⟨hf, hcr⟩⟩

theorem crossingCount_eq_zero_iff {P : Finset Point2D} (hP : InGeneralPosition P)
    {T T' : Triangulation P} :
    crossingCount T T' = 0 ↔ T = T' := by
  constructor
  · intro h0
    apply Triangulation.edgeFinset_ext
    ext e
    have hsub : ∀ A B : Triangulation P, crossingCount A B = 0 → A.edgeFinset ⊆ B.edgeFinset := by
      intro A B hAB x hxA
      by_contra hxB
      have hnd : ¬ x.IsDiag := A.not_isDiag_of_mem hxA
      have hpos : 0 < edgeCrossings x B := edgeCrossings_pos_of_notMem hP hnd hxB
      have hle : edgeCrossings x B ≤ crossingCount A B := by
        rw [crossingCount]
        exact Finset.single_le_sum (f := fun e ↦ edgeCrossings e B) (fun _ _ ↦ Nat.zero_le _) hxA
      omega
    exact ⟨fun hx ↦ hsub T T' h0 hx,
      fun hx ↦ hsub T' T (crossingCount_symm T T' ▸ h0) hx⟩
  · rintro rfl
    rw [crossingCount]
    exact Finset.sum_eq_zero fun e he ↦ edgeCrossings_eq_zero_of_mem hP he

/-- **Exact parallel-flip crossing-count identity (`main.tex:396-404`)**: applying any valid
parallel flip `F` to `T` replaces the crossings of `{q.presentDiag T | q ∈ F}` with the crossings
of `{q.absentDiag T | q ∈ F}`. -/
theorem crossingCount_applyParallelFlip {P : Finset Point2D} (hP : InGeneralPosition P)
    (T T' : Triangulation P) (F : Finset (ConvexEmptyQuad P)) (hF : IsValidParallelFlip T F) :
    crossingCount (applyParallelFlip hP T F hF) T' + ∑ q ∈ F, edgeCrossings (q.presentDiag T) T' =
      crossingCount T T' + ∑ q ∈ F, edgeCrossings (q.absentDiag T) T' := by
  classical
  let Pset := F.image (ConvexEmptyQuad.presentDiag T)
  let Aset := F.image (ConvexEmptyQuad.absentDiag T)
  have hPsub : Pset ⊆ T.edgeFinset := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨q, hq, rfl⟩
    exact ((hF.flippable hq).presentDiag_spec hP).2
  have hdisj : Disjoint (T.edgeFinset \ Pset) Aset := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.mp he2 with ⟨q, hq, rfl⟩
    exact ((hF.flippable hq).absentDiag_spec hP).2.1 (Finset.mem_sdiff.mp he1).1
  have hPinj : Set.InjOn (ConvexEmptyQuad.presentDiag T) F := fun q₁ hq₁ q₂ hq₂ h ↦
    (hF.flippable hq₁).eq_of_presentDiag_eq hP (hF.flippable hq₂) h
  have hAinj : Set.InjOn (ConvexEmptyQuad.absentDiag T) F := fun q₁ hq₁ q₂ hq₂ h ↦
    (hF.flippable hq₁).eq_of_absentDiag_eq hP (hF.flippable hq₂) h
  have hsumP : ∑ e ∈ Pset, edgeCrossings e T' = ∑ q ∈ F, edgeCrossings (q.presentDiag T) T' :=
    Finset.sum_image hPinj
  have hsumA : ∑ e ∈ Aset, edgeCrossings e T' = ∑ q ∈ F, edgeCrossings (q.absentDiag T) T' :=
    Finset.sum_image hAinj
  have hsplit : ∑ e ∈ T.edgeFinset \ Pset, edgeCrossings e T' +
      ∑ e ∈ Pset, edgeCrossings e T' = crossingCount T T' :=
    Finset.sum_sdiff hPsub
  rw [crossingCount, applyParallelFlip_edgeFinset hP T F hF, Finset.sum_union hdisj,
    ← hsumP, hsumA]
  omega

/-- Single-flip specialization of `crossingCount_applyParallelFlip`. -/
theorem crossingCount_singleFlip {P : Finset Point2D} (hP : InGeneralPosition P)
    (T T' : Triangulation P) (q : ConvexEmptyQuad P) (hq : IsFlippableIn T q) :
    crossingCount (singleFlip hP T q hq) T' + edgeCrossings (q.presentDiag T) T' =
      crossingCount T T' + edgeCrossings (q.absentDiag T) T' := by
  classical
  have h := crossingCount_applyParallelFlip hP T T' {q} (isValidParallelFlip_singleton hq)
  rw [applyParallelFlip_singleton hP T q hq] at h
  simpa using h

/-- Strict crossing-count decrease for any nonempty valid parallel flip composed of crossing-
decreasing quadrilaterals (`main.tex:396-401`). -/
theorem crossingCount_applyParallelFlip_add_card_le {P : Finset Point2D}
    (hP : InGeneralPosition P) (T T' : Triangulation P)
    (F : Finset (ConvexEmptyQuad P)) (hF : IsValidParallelFlip T F)
    (hdec : ∀ q ∈ F, edgeCrossings (q.absentDiag T) T' < edgeCrossings (q.presentDiag T) T') :
    crossingCount (applyParallelFlip hP T F hF) T' + F.card ≤ crossingCount T T' := by
  have hsum : ∑ q ∈ F, (edgeCrossings (q.absentDiag T) T' + 1) ≤
      ∑ q ∈ F, edgeCrossings (q.presentDiag T) T' :=
    Finset.sum_le_sum fun q hq ↦ hdec q hq
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hsum
  have heq := crossingCount_applyParallelFlip hP T T' F hF
  omega

/-- Target-introducing flippable quadrilaterals (`main.tex:399`): flippable quads `q` of `T` whose
flip directly introduces an edge present in `T'`. -/
noncomputable def targetIntroQuads {P : Finset Point2D} (T T' : Triangulation P) :
    Finset (ConvexEmptyQuad P) :=
  let _ := Classical.decEq (Sym2 P)
  (flippableQuads T).filter fun q ↦ q.absentDiag T ∈ T'.edgeFinset

theorem mem_targetIntroQuads {P : Finset Point2D} {T T' : Triangulation P}
    {q : ConvexEmptyQuad P} :
    q ∈ targetIntroQuads T T' ↔ IsFlippableIn T q ∧ q.absentDiag T ∈ T'.edgeFinset := by
  classical
  simp [targetIntroQuads, mem_flippableQuads]

/-- Every target-introducing quadrilateral strictly reduces crossings (from `≥ 1` down to `0`). -/
theorem targetIntro_crossing_decrease {P : Finset Point2D} (hP : InGeneralPosition P)
    {T T' : Triangulation P} {q : ConvexEmptyQuad P} (hq : q ∈ targetIntroQuads T T') :
    edgeCrossings (q.absentDiag T) T' = 0 ∧ 1 ≤ edgeCrossings (q.presentDiag T) T' := by
  obtain ⟨hfl, habsT'⟩ := mem_targetIntroQuads.mp hq
  refine ⟨edgeCrossings_eq_zero_of_mem hP habsT', ?_⟩
  have hcr := (hfl.absentDiag_spec hP).2.2.2
  classical
  rw [edgeCrossings]
  exact Finset.card_pos.mpr ⟨q.absentDiag T, Finset.mem_filter.mpr ⟨habsT', hcr⟩⟩

/-- **First phase of Section 6 heuristic (`main.tex:399`)**: there exists a valid parallel flip
`F ⊆ targetIntroQuads T T'` with `(targetIntroQuads T T').card ≤ 4 * F.card` such that applying
`F` reduces `crossingCount T T'` by at least `F.card`. -/
theorem exists_quarter_targetIntro_parallelFlip {P : Finset Point2D}
    (hP : InGeneralPosition P) (T T' : Triangulation P) :
    ∃ (F : Finset (ConvexEmptyQuad P)) (hF : IsValidParallelFlip T F),
      F ⊆ targetIntroQuads T T' ∧
      (targetIntroQuads T T').card ≤ 4 * F.card ∧
      crossingCount (applyParallelFlip hP T F hF) T' + F.card ≤ crossingCount T T' := by
  obtain ⟨F, hsub, hF, hcard⟩ :=
    exists_quarter_parallelFlip hP T (targetIntroQuads T T')
      (fun q hq ↦ (mem_targetIntroQuads.mp hq).1)
  refine ⟨F, hF, hsub, hcard, crossingCount_applyParallelFlip_add_card_le hP T T' F hF ?_⟩
  intro q hq
  obtain ⟨h0, h1⟩ := targetIntro_crossing_decrease hP (hsub hq)
  omega

/-! ### Section 6.3: Crossing-Decreasing Heuristic Termination (`main.tex:396, 404`) -/

/-- **General finite-termination theorem (`main.tex:396, 404`)**: any parallel-flip heuristic that,
whenever `T ≠ T'`, chooses a nonempty valid parallel flip `F` of strictly crossing-decreasing
quadrilaterals transforms `T` into `T'` in at most `crossingCount T T'` parallel flip rounds. -/
theorem greedy_crossing_heuristic_terminates {P : Finset Point2D} (hP : InGeneralPosition P)
    (T' : Triangulation P)
    (hstep : ∀ T : Triangulation P, T ≠ T' →
      ∃ (F : Finset (ConvexEmptyQuad P)) (_ : IsValidParallelFlip T F),
        F.Nonempty ∧
        ∀ q ∈ F, edgeCrossings (q.absentDiag T) T' < edgeCrossings (q.presentDiag T) T') :
    ∀ T : Triangulation P,
      ∃ k ≤ crossingCount T T', ParallelFlipReach hP k T T' := by
  intro T
  -- Strong induction on `n = crossingCount T T'`.
  suffices h : ∀ n : ℕ, ∀ A : Triangulation P, crossingCount A T' ≤ n →
      ∃ k ≤ crossingCount A T', ParallelFlipReach hP k A T' from h (crossingCount T T') T le_rfl
  intro n
  induction n with
  | zero =>
    intro A hA
    have h0 : crossingCount A T' = 0 := Nat.eq_zero_of_le_zero hA
    have heq : A = T' := (crossingCount_eq_zero_iff hP).mp h0
    subst heq
    exact ⟨0, Nat.zero_le _, ParallelFlipReach.refl A⟩
  | succ n ih =>
    intro A hA
    by_cases hAT' : A = T'
    · subst hAT'
      exact ⟨0, Nat.zero_le _, ParallelFlipReach.refl A⟩
    · obtain ⟨F, hF, hne, hdec⟩ := hstep A hAT'
      let A₁ := applyParallelFlip hP A F hF
      have hdrop : crossingCount A₁ T' + F.card ≤ crossingCount A T' :=
        crossingCount_applyParallelFlip_add_card_le hP A T' F hF hdec
      have hpos : 1 ≤ F.card := Finset.card_pos.mpr hne
      obtain ⟨k, hk, hreach⟩ := ih A₁ (by omega)
      refine ⟨k + 1, by omega, ParallelFlipReach.step ?_ hreach⟩
      exact parallelFlipStep_iff.mpr ⟨F, hF, rfl⟩


end Papers.arxiv_2603_22456
