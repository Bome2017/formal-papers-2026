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

public import Mathlib.Data.ENat.Lattice
public import Papers.arxiv_2603_22456.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Single Edge Flips, Parallel Edge Flips, and Parallel Flip Distance

Formalizes single flips, Hurtado–Noy–Urrutia parallel edge flips, involutivity/reversibility,
parallel flip reachability, and the parallel flip metric (`arXiv:2603.22456`, Section 1,
`main.tex:102-104`, Section 5, `main.tex:378`, Section 6, `main.tex:404`).

## Main definitions

* `Papers.arxiv_2603_22456.IsFlippableIn`: boundary-inclusion criterion for flipping a convex
  empty quadrilateral in a triangulation.
* `Papers.arxiv_2603_22456.singleFlip`: single edge flip preserving triangulations.
* `Papers.arxiv_2603_22456.QuadsConflictIn`, `Papers.arxiv_2603_22456.IsValidParallelFlip`:
  triangle-disjoint simultaneous flip sets.
* `Papers.arxiv_2603_22456.applyParallelFlip`: simultaneous parallel edge flip.
* `Papers.arxiv_2603_22456.ParallelFlipStep`, `Papers.arxiv_2603_22456.ParallelFlipReach`,
  `Papers.arxiv_2603_22456.pflipDist`: parallel flip reachability and distance.

## Main results

* `Papers.arxiv_2603_22456.singleFlip_edgeFinset`,
  `Papers.arxiv_2603_22456.singleFlip_singleFlip`.
* `Papers.arxiv_2603_22456.quadsConflictIn_iff_card_inter_ge_three`.
* `Papers.arxiv_2603_22456.applyParallelFlip_edgeFinset`,
  `Papers.arxiv_2603_22456.applyParallelFlip_involutive`.
* `Papers.arxiv_2603_22456.pflipDist_symm`, `Papers.arxiv_2603_22456.pflipDist_triangle`.
-/

public section

namespace Papers.arxiv_2603_22456

open Finset Set

/-! ### Flippable quadrilaterals and single edge flips -/

/-- A convex empty quadrilateral `q` is **flippable** in a triangulation `T` when all four of its
boundary edges belong to `T`. -/
def IsFlippableIn {P : Finset Point2D} (T : Triangulation P) (q : ConvexEmptyQuad P) : Prop :=
  q.boundaryEdges ⊆ T.edgeFinset

theorem isFlippableIn_iff {P : Finset Point2D} {T : Triangulation P} {q : ConvexEmptyQuad P} :
    IsFlippableIn T q ↔ q.boundaryEdges ⊆ T.edgeFinset := Iff.rfl

/-- In general position, a flippable convex empty quadrilateral in a triangulation `T` contains
**exactly one** of its two diagonals in `T`. -/
theorem IsFlippableIn.existsUnique_diag {P : Finset Point2D} (hP : InGeneralPosition P)
    {T : Triangulation P} {q : ConvexEmptyQuad P} (hq : IsFlippableIn T q) :
    ∃! d, q.IsDiag d ∧ d ∈ T.edgeFinset := by
  obtain ⟨a, b, c, d, hv, h1, h2, h3, h4⟩ := q.exists_ccw_cycle hP
  obtain ⟨hdf, -⟩ := q.diagFinset_and_boundaryEdges_of_ccw hv h1 h2 h3 h4
  have hcr_seg : SegCross a.1 c.1 b.1 d.1 := segCross_of_ccw h1 h2 h3 h4
  have hcr : PEdgeCross s(a, c) s(b, d) := pEdgeCross_mk_iff.mpr hcr_seg
  have hd_ac : q.IsDiag s(a, c) := by rw [← q.mem_diagFinset, hdf]; simp
  have hd_bd : q.IsDiag s(b, d) := by rw [← q.mem_diagFinset, hdf]; simp
  have hnot_both : ¬ (s(a, c) ∈ T.edgeFinset ∧ s(b, d) ∈ T.edgeFinset) := by
    rintro ⟨h1', h2'⟩
    exact (isCrossingFree_iff_not_edgeCross hP).mp T.crossingFree s(a, c)
      (T.mem_edgeFinset.mp h1') s(b, d) (T.mem_edgeFinset.mp h2') hcr
  have hat_least_one : s(a, c) ∈ T.edgeFinset ∨ s(b, d) ∈ T.edgeFinset := by
    by_contra hneither
    push Not at hneither
    have hnd : ¬ (s(a, c) : Sym2 P).IsDiag := by
      simpa using (fun h : a = c ↦ hcr_seg.ne_ab (congrArg Subtype.val h))
    obtain ⟨e, heT, hcre⟩ := T.exists_crossing_of_notMem hP hnd hneither.1
    have hother : q.otherDiag s(a, c) = s(b, d) :=
      q.otherDiag_eq_of_mem_ne hP hd_ac hd_bd (fun h ↦ pEdgeCross_irrefl s(a, c) (h ▸ hcr))
    have hne : e ≠ q.otherDiag s(a, c) := by rw [hother]; intro h; exact hneither.2 (h ▸ heT)
    obtain ⟨eb, heb, hceb⟩ := q.cross_boundary_of_cross_diag hP hd_ac (pEdgeCross_symm hcre) hne
    exact (isCrossingFree_iff_not_edgeCross hP).mp T.crossingFree e (T.mem_edgeFinset.mp heT) eb
      (T.mem_edgeFinset.mp (hq heb)) hceb
  rcases hat_least_one with hacT | hbdT
  · refine ⟨s(a, c), ⟨hd_ac, hacT⟩, ?_⟩
    rintro e ⟨heD, heT⟩
    have hm : e = s(a, c) ∨ e = s(b, d) := by
      have := q.mem_diagFinset.mpr heD; rw [hdf] at this; simpa using this
    rcases hm with rfl | rfl
    · rfl
    · exact absurd ⟨hacT, heT⟩ hnot_both
  · refine ⟨s(b, d), ⟨hd_bd, hbdT⟩, ?_⟩
    rintro e ⟨heD, heT⟩
    have hm : e = s(a, c) ∨ e = s(b, d) := by
      have := q.mem_diagFinset.mpr heD; rw [hdf] at this; simpa using this
    rcases hm with rfl | rfl
    · exact absurd ⟨heT, hbdT⟩ hnot_both
    · rfl

/-- The unique diagonal of `q` currently present in `T` (when `q` is flippable in `T`). -/
noncomputable def ConvexEmptyQuad.presentDiag {P : Finset Point2D} (T : Triangulation P)
    (q : ConvexEmptyQuad P) : Sym2 P :=
  let _ : DecidableEq (Sym2 P) := Classical.decEq _
  if h : ∃ d ∈ q.diagFinset, d ∈ T.edgeFinset then h.choose else
    let v0 : P := (Finset.card_pos.mp (by rw [q.card_verts]; norm_num : 0 < q.verts.card)).choose
    s(v0, v0)

/-- The opposite diagonal of `q` (absent from `T` when `q` is flippable in `T`). -/
noncomputable def ConvexEmptyQuad.absentDiag {P : Finset Point2D} (T : Triangulation P)
    (q : ConvexEmptyQuad P) : Sym2 P :=
  q.otherDiag (q.presentDiag T)

theorem IsFlippableIn.presentDiag_spec {P : Finset Point2D} (hP : InGeneralPosition P)
    {T : Triangulation P} {q : ConvexEmptyQuad P} (hq : IsFlippableIn T q) :
    q.IsDiag (q.presentDiag T) ∧ q.presentDiag T ∈ T.edgeFinset := by
  classical
  obtain ⟨d, ⟨hd1, hd2⟩, -⟩ := hq.existsUnique_diag hP
  have hex : ∃ d ∈ q.diagFinset, d ∈ T.edgeFinset := ⟨d, q.mem_diagFinset.mpr hd1, hd2⟩
  have h_eq : q.presentDiag T = hex.choose := by
    unfold ConvexEmptyQuad.presentDiag
    exact dite_eq_left_of_eq_true (eq_true hex)
  rw [h_eq]
  exact ⟨q.mem_diagFinset.mp hex.choose_spec.1, hex.choose_spec.2⟩

theorem IsFlippableIn.presentDiag_eq {P : Finset Point2D} (hP : InGeneralPosition P)
    {T : Triangulation P} {q : ConvexEmptyQuad P} (hq : IsFlippableIn T q)
    {d : Sym2 P} (hd : q.IsDiag d) (hdT : d ∈ T.edgeFinset) :
    q.presentDiag T = d := by
  obtain ⟨d₀, -, huniq⟩ := hq.existsUnique_diag hP
  have hp := hq.presentDiag_spec hP
  rw [huniq (q.presentDiag T) hp, huniq d ⟨hd, hdT⟩]

theorem IsFlippableIn.absentDiag_spec {P : Finset Point2D} (hP : InGeneralPosition P)
    {T : Triangulation P} {q : ConvexEmptyQuad P} (hq : IsFlippableIn T q) :
    q.IsDiag (q.absentDiag T) ∧ q.absentDiag T ∉ T.edgeFinset ∧
      q.absentDiag T ≠ q.presentDiag T ∧ PEdgeCross (q.presentDiag T) (q.absentDiag T) := by
  obtain ⟨hpD, hpT⟩ := hq.presentDiag_spec hP
  obtain ⟨haD, hne⟩ := q.otherDiag_mem hP (q.presentDiag T)
  have hcr : PEdgeCross (q.presentDiag T) (q.absentDiag T) :=
    q.diag_cross_of_ne hP hpD haD hne.symm
  have haNot : q.absentDiag T ∉ T.edgeFinset := by
    intro haT
    exact (isCrossingFree_iff_not_edgeCross hP).mp T.crossingFree _
      (T.mem_edgeFinset.mp hpT) _ (T.mem_edgeFinset.mp haT) hcr
  exact ⟨haD, haNot, hne, hcr⟩

theorem IsFlippableIn.absentDiag_not_isDiag {P : Finset Point2D} (hP : InGeneralPosition P)
    {T : Triangulation P} {q : ConvexEmptyQuad P} (hq : IsFlippableIn T q) :
    ¬ (q.absentDiag T).IsDiag :=
  (hq.absentDiag_spec hP).2.2.2.not_isDiag_right

/-- On each side of an edge `ac` of a triangulation `T`, there is at most one empty triangle of `T`
resting on `ac`. -/
theorem unique_emptyTriangle_on_side {P : Finset Point2D} (hP : InGeneralPosition P)
    {T : Triangulation P} {a c b₁ b₂ : P}
    (hb₁_side : orient2d a.1 c.1 b₁.1 < 0) (hb₂_side : orient2d a.1 c.1 b₂.1 < 0)
    (hab₁ : s(a, b₁) ∈ T.edgeFinset) (hb₁c : s(b₁, c) ∈ T.edgeFinset)
    (hab₂ : s(a, b₂) ∈ T.edgeFinset) (hb₂c : s(b₂, c) ∈ T.edgeFinset)
    (he₁ : b₂.1 ∉ convexHull ℝ ({a.1, b₁.1, c.1} : Set Point2D))
    (he₂ : b₁.1 ∉ convexHull ℝ ({a.1, b₂.1, c.1} : Set Point2D)) :
    b₁ = b₂ := by
  by_contra hne
  have hCF := (isCrossingFree_iff_not_edgeCross hP).mp T.crossingFree
  have hab₁c : 0 < orient2d a.1 b₁.1 c.1 := by
    have := orient2d_swap_right a.1 c.1 b₁.1; linarith
  have hab₂c : 0 < orient2d a.1 b₂.1 c.1 := by
    have := orient2d_swap_right a.1 c.1 b₂.1; linarith
  have hneg1 : orient2d a.1 b₁.1 b₂.1 < 0 ∨ orient2d b₁.1 c.1 b₂.1 < 0 := by
    by_contra hc; push Not at hc
    apply he₁
    rw [mem_convexHull_triple_iff hab₁c.ne']
    refine ⟨?_, ?_, div_nonneg hc.1 hab₁c.le⟩
    · rw [orient2d_cyclic b₂.1 b₁.1 c.1]; exact div_nonneg hc.2 hab₁c.le
    · rw [orient2d_swap_right a.1 c.1 b₂.1]; exact div_nonneg (by linarith) hab₁c.le
  rcases hneg1 with h1 | h2
  · have ha21 : 0 < orient2d a.1 b₂.1 b₁.1 := by rw [orient2d_swap_right]; linarith
    have hb2c1 : orient2d b₂.1 c.1 b₁.1 < 0 := by
      by_contra hge; push Not at hge
      apply he₂
      rw [mem_convexHull_triple_iff hab₂c.ne']
      refine ⟨?_, ?_, div_nonneg ha21.le hab₂c.le⟩
      · rw [orient2d_cyclic b₁.1 b₂.1 c.1]; exact div_nonneg hge hab₂c.le
      · rw [orient2d_swap_right a.1 c.1 b₁.1]; exact div_nonneg (by linarith) hab₂c.le
    have hcr : PEdgeCross s(a, b₁) s(b₂, c) := by
      rw [pEdgeCross_mk_iff, segCross_iff]
      refine ⟨by nlinarith, ?_⟩
      have hb2ca : 0 < orient2d b₂.1 c.1 a.1 := by rw [← orient2d_cyclic]; exact hab₂c
      nlinarith
    exact hCF s(a, b₁) (T.mem_edgeFinset.mp hab₁) s(b₂, c) (T.mem_edgeFinset.mp hb₂c) hcr
  · have hb2c1 : 0 < orient2d b₂.1 c.1 b₁.1 := by
      have : orient2d b₂.1 c.1 b₁.1 = -orient2d b₁.1 c.1 b₂.1 := by
        rw [orient2d_eq_det, orient2d_eq_det]; ring
      linarith
    have ha21 : orient2d a.1 b₂.1 b₁.1 < 0 := by
      by_contra hge; push Not at hge
      apply he₂
      rw [mem_convexHull_triple_iff hab₂c.ne']
      refine ⟨?_, ?_, div_nonneg hge hab₂c.le⟩
      · rw [orient2d_cyclic b₁.1 b₂.1 c.1]; exact div_nonneg hb2c1.le hab₂c.le
      · rw [orient2d_swap_right a.1 c.1 b₁.1]; exact div_nonneg (by linarith) hab₂c.le
    have hcr : PEdgeCross s(b₁, c) s(a, b₂) := by
      rw [pEdgeCross_mk_iff, segCross_iff]
      refine ⟨?_, by nlinarith⟩
      have hb1ca : 0 < orient2d b₁.1 c.1 a.1 := by rw [← orient2d_cyclic]; exact hab₁c
      nlinarith
    exact hCF s(b₁, c) (T.mem_edgeFinset.mp hb₁c) s(a, b₂) (T.mem_edgeFinset.mp hab₂) hcr

/-- Two flippable convex empty quadrilaterals in `T` with the same present diagonal must be
identical. -/
theorem IsFlippableIn.eq_of_presentDiag_eq {P : Finset Point2D} (hP : InGeneralPosition P)
    {T : Triangulation P} {q₁ q₂ : ConvexEmptyQuad P}
    (hq₁ : IsFlippableIn T q₁) (hq₂ : IsFlippableIn T q₂)
    (heq : q₁.presentDiag T = q₂.presentDiag T) : q₁ = q₂ := by
  have hcycle : ∀ q : ConvexEmptyQuad P, IsFlippableIn T q →
      ∃ a b c d : P, q.verts = {a, b, c, d} ∧ q.presentDiag T = s(a, c) ∧
        0 < orient2d a.1 b.1 c.1 ∧ 0 < orient2d b.1 c.1 d.1 ∧
        0 < orient2d c.1 d.1 a.1 ∧ 0 < orient2d d.1 a.1 b.1 := by
    intro q hq
    obtain ⟨a, b, c, d, hv, h1, h2, h3, h4⟩ := q.exists_ccw_cycle hP
    obtain ⟨hdf, -⟩ := q.diagFinset_and_boundaryEdges_of_ccw hv h1 h2 h3 h4
    have hp := (hq.presentDiag_spec hP).1
    have hm : q.presentDiag T = s(a, c) ∨ q.presentDiag T = s(b, d) := by
      have := q.mem_diagFinset.mpr hp; rw [hdf] at this; simpa using this
    rcases hm with h | h
    · exact ⟨a, b, c, d, hv, h, h1, h2, h3, h4⟩
    · refine ⟨b, c, d, a, ?_, h, h2, h3, h4, h1⟩
      rw [hv]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
  obtain ⟨a₁, b₁, c₁, d₁, hv₁, hp₁, o1, o2, o3, o4⟩ := hcycle q₁ hq₁
  obtain ⟨a₂, b₂, c₂, d₂, hv₂, hp₂, p1, p2, p3, p4⟩ := hcycle q₂ hq₂
  obtain ⟨-, hbe₁⟩ := q₁.diagFinset_and_boundaryEdges_of_ccw hv₁ o1 o2 o3 o4
  obtain ⟨-, hbe₂⟩ := q₂.diagFinset_and_boundaryEdges_of_ccw hv₂ p1 p2 p3 p4
  have hpair : s(a₁, c₁) = s(a₂, c₂) := by rw [← hp₁, ← hp₂, heq]
  have hsame : ∀ a b₁ c d₁ b₂ d₂ : P,
      q₁.verts = {a, b₁, c, d₁} → q₂.verts = {a, b₂, c, d₂} →
      0 < orient2d a.1 b₁.1 c.1 → 0 < orient2d c.1 d₁.1 a.1 →
      0 < orient2d a.1 b₂.1 c.1 → 0 < orient2d c.1 d₂.1 a.1 →
      s(a, b₁) ∈ T.edgeFinset → s(b₁, c) ∈ T.edgeFinset →
      s(c, d₁) ∈ T.edgeFinset → s(d₁, a) ∈ T.edgeFinset →
      s(a, b₂) ∈ T.edgeFinset → s(b₂, c) ∈ T.edgeFinset →
      s(c, d₂) ∈ T.edgeFinset → s(d₂, a) ∈ T.edgeFinset → q₁ = q₂ := by
    intro a b₁' c d₁' b₂' d₂' hq1v hq2v u1 u3 v1 v3
      hab1 hbc1 hcd1 hda1 hab2 hbc2 hcd2 hda2
    have hisl1 : EuclideanGeometry.IsIslandIn P q₁.points :=
      q₁.points_eq.symm ▸ q₁.isFourHole.isIslandIn
    have hisl2 : EuclideanGeometry.IsIslandIn P q₂.points :=
      q₂.points_eq.symm ▸ q₂.isFourHole.isIslandIn
    have hb_eq : b₁' = b₂' := by
      by_cases hmem : b₂'.1 ∈ convexHull ℝ ({a.1, b₁'.1, c.1} : Set Point2D)
      · have hpts1 : q₁.points = {a.1, b₁'.1, c.1, d₁'.1} := by
          simp [ConvexEmptyQuad.points_eq, hq1v]
        have hsub : ({a.1, b₁'.1, c.1} : Set Point2D) ⊆ (q₁.points : Set Point2D) := by
          intro x hx; simp only [hpts1, Finset.coe_insert, Finset.coe_singleton,
            Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
          rcases hx with rfl | rfl | rfl <;> simp
        have hbm := hisl1.mem_of_mem_convexHull b₂'.2 (convexHull_mono hsub hmem)
        simp only [hpts1, Finset.mem_insert, Finset.mem_singleton] at hbm
        rcases hbm with h | h | h | h
        · rw [h] at v1; simp at v1
        · exact (Subtype.ext h).symm
        · rw [h] at v1; simp at v1
        · have : orient2d a.1 d₁'.1 c.1 < 0 := by
            rw [orient2d_swap_right, orient2d_cyclic]; linarith
          rw [h] at v1; linarith
      · by_cases hmem2 : b₁'.1 ∈ convexHull ℝ ({a.1, b₂'.1, c.1} : Set Point2D)
        · have hpts2 : q₂.points = {a.1, b₂'.1, c.1, d₂'.1} := by
            simp [ConvexEmptyQuad.points_eq, hq2v]
          have hsub : ({a.1, b₂'.1, c.1} : Set Point2D) ⊆ (q₂.points : Set Point2D) := by
            intro x hx; simp only [hpts2, Finset.coe_insert, Finset.coe_singleton,
              Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
            rcases hx with rfl | rfl | rfl <;> simp
          have hbm := hisl2.mem_of_mem_convexHull b₁'.2 (convexHull_mono hsub hmem2)
          simp only [hpts2, Finset.mem_insert, Finset.mem_singleton] at hbm
          rcases hbm with h | h | h | h
          · rw [h] at u1; simp at u1
          · exact Subtype.ext h
          · rw [h] at u1; simp at u1
          · have : orient2d a.1 d₂'.1 c.1 < 0 := by
              rw [orient2d_swap_right, orient2d_cyclic]; linarith
            rw [h] at u1; linarith
        · exact unique_emptyTriangle_on_side hP
            (by rw [orient2d_swap_right]; linarith) (by rw [orient2d_swap_right]; linarith)
            hab1 hbc1 hab2 hbc2 hmem hmem2
    have hd_eq : d₁' = d₂' := by
      by_cases hmem : d₂'.1 ∈ convexHull ℝ ({c.1, d₁'.1, a.1} : Set Point2D)
      · have hpts1 : q₁.points = {a.1, b₁'.1, c.1, d₁'.1} := by
          simp [ConvexEmptyQuad.points_eq, hq1v]
        have hsub : ({c.1, d₁'.1, a.1} : Set Point2D) ⊆ (q₁.points : Set Point2D) := by
          intro x hx; simp only [hpts1, Finset.coe_insert, Finset.coe_singleton,
            Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
          rcases hx with rfl | rfl | rfl <;> simp
        have hdm := hisl1.mem_of_mem_convexHull d₂'.2 (convexHull_mono hsub hmem)
        simp only [hpts1, Finset.mem_insert, Finset.mem_singleton] at hdm
        rcases hdm with h | h | h | h
        · rw [h] at v3; simp at v3
        · have : orient2d c.1 b₁'.1 a.1 < 0 := by
            rw [orient2d_swap_right, orient2d_cyclic]; linarith
          rw [h] at v3; linarith
        · rw [h] at v3; simp at v3
        · exact (Subtype.ext h).symm
      · by_cases hmem2 : d₁'.1 ∈ convexHull ℝ ({c.1, d₂'.1, a.1} : Set Point2D)
        · have hpts2 : q₂.points = {a.1, b₂'.1, c.1, d₂'.1} := by
            simp [ConvexEmptyQuad.points_eq, hq2v]
          have hsub : ({c.1, d₂'.1, a.1} : Set Point2D) ⊆ (q₂.points : Set Point2D) := by
            intro x hx; simp only [hpts2, Finset.coe_insert, Finset.coe_singleton,
              Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
            rcases hx with rfl | rfl | rfl <;> simp
          have hdm := hisl2.mem_of_mem_convexHull d₁'.2 (convexHull_mono hsub hmem2)
          simp only [hpts2, Finset.mem_insert, Finset.mem_singleton] at hdm
          rcases hdm with h | h | h | h
          · rw [h] at u3; simp at u3
          · have : orient2d c.1 b₂'.1 a.1 < 0 := by
              rw [orient2d_swap_right, orient2d_cyclic]; linarith
            rw [h] at u3; linarith
          · rw [h] at u3; simp at u3
          · exact Subtype.ext h
        · exact unique_emptyTriangle_on_side hP
            (by rw [orient2d_swap_right]; linarith) (by rw [orient2d_swap_right]; linarith)
            hcd1 hda1 hcd2 hda2 hmem hmem2
    ext x; rw [hq1v, hq2v, hb_eq, hd_eq]
  rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hsame a₁ b₁ c₁ d₁ b₂ d₂ hv₁ hv₂ o1 o3 p1 p3
      (hq₁ (by simp [hbe₁])) (hq₁ (by simp [hbe₁])) (hq₁ (by simp [hbe₁])) (hq₁ (by simp [hbe₁]))
      (hq₂ (by simp [hbe₂])) (hq₂ (by simp [hbe₂])) (hq₂ (by simp [hbe₂])) (hq₂ (by simp [hbe₂]))
  · exact hsame a₁ b₁ c₁ d₁ d₂ b₂ hv₁ (by rw [hv₂]; ext x; simp [or_comm, or_left_comm])
      o1 o3 p3 p1
      (hq₁ (by simp [hbe₁])) (hq₁ (by simp [hbe₁])) (hq₁ (by simp [hbe₁])) (hq₁ (by simp [hbe₁]))
      (by simpa [Sym2.eq_swap] using hq₂ (by simp [hbe₂]))
      (by simpa [Sym2.eq_swap] using hq₂ (by simp [hbe₂]))
      (by simpa [Sym2.eq_swap] using hq₂ (by simp [hbe₂]))
      (by simpa [Sym2.eq_swap] using hq₂ (by simp [hbe₂]))

/-- Two flippable convex empty quadrilaterals in `T` with the same absent diagonal must be
identical. -/
theorem IsFlippableIn.eq_of_absentDiag_eq {P : Finset Point2D} (hP : InGeneralPosition P)
    {T : Triangulation P} {q₁ q₂ : ConvexEmptyQuad P}
    (hq₁ : IsFlippableIn T q₁) (hq₂ : IsFlippableIn T q₂)
    (heq : q₁.absentDiag T = q₂.absentDiag T) : q₁ = q₂ := by
  have hp1 := hq₁.presentDiag_spec hP
  have ha1 := hq₁.absentDiag_spec hP
  have hp2 := hq₂.presentDiag_spec hP
  have ha2 := hq₂.absentDiag_spec hP
  have hcr : PEdgeCross (q₁.presentDiag T) (q₂.absentDiag T) := heq ▸ ha1.2.2.2
  have hother2 : q₂.otherDiag (q₂.absentDiag T) = q₂.presentDiag T :=
    q₂.otherDiag_otherDiag hP hp2.1
  by_cases hpeq : q₁.presentDiag T = q₂.presentDiag T
  · exact hq₁.eq_of_presentDiag_eq hP hq₂ hpeq
  · obtain ⟨eb, heb, hceb⟩ :=
      q₂.cross_boundary_of_cross_diag hP ha2.1 hcr (by rw [hother2]; exact hpeq)
    exact absurd hceb ((isCrossingFree_iff_not_edgeCross hP).mp T.crossingFree _
      (T.mem_edgeFinset.mp hp1.2) _ (T.mem_edgeFinset.mp (hq₂ heb)))

/-- Perform a **single edge flip** (`main.tex:102`) on a flippable convex empty quadrilateral `q`
in a triangulation `T`, replacing `q.presentDiag T` with `q.absentDiag T`. -/
noncomputable def singleFlip {P : Finset Point2D} (hP : InGeneralPosition P)
    (T : Triangulation P) (q : ConvexEmptyQuad P) (hq : IsFlippableIn T q) :
    Triangulation P := by
  classical
  let d := q.presentDiag T
  let d' := q.absentDiag T
  let E' : Set (Sym2 P) := (T.graph.edgeSet \ {d}) ∪ {d'}
  let G' : SimpleGraph P := SimpleGraph.fromEdgeSet E'
  have hd_spec := hq.presentDiag_spec hP
  have hd'_spec := hq.absentDiag_spec hP
  have hd'_nd : ¬ d'.IsDiag := hq.absentDiag_not_isDiag hP
  have hE'_eq : G'.edgeSet = E' := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    ext e
    simp only [Set.mem_sdiff]
    constructor
    · exact And.left
    · intro he
      refine ⟨he, ?_⟩
      rcases he with ⟨heT, _⟩ | rfl
      · exact T.graph.not_isDiag_of_mem_edgeSet heT
      · exact hd'_nd
  have hCF : IsCrossingFree P G' := by
    rw [isCrossingFree_iff_not_edgeCross hP, hE'_eq]
    intro e₁ he₁ e₂ he₂ hcr
    rcases he₁ with ⟨he₁T, he₁ne⟩ | rfl <;> rcases he₂ with ⟨he₂T, he₂ne⟩ | rfl
    · exact (isCrossingFree_iff_not_edgeCross hP).mp T.crossingFree e₁ he₁T e₂ he₂T hcr
    · have hne : e₁ ≠ q.otherDiag d' := by
        have hinv : q.otherDiag d' = d := q.otherDiag_otherDiag hP hd_spec.1
        rw [hinv]; exact he₁ne
      obtain ⟨eb, heb, hceb⟩ := q.cross_boundary_of_cross_diag hP hd'_spec.1 hcr hne
      exact (isCrossingFree_iff_not_edgeCross hP).mp T.crossingFree e₁ he₁T eb
        (T.mem_edgeFinset.mp (hq heb)) hceb
    · have hne : e₂ ≠ q.otherDiag d' := by
        have hinv : q.otherDiag d' = d := q.otherDiag_otherDiag hP hd_spec.1
        rw [hinv]; exact he₂ne
      obtain ⟨eb, heb, hceb⟩ :=
        q.cross_boundary_of_cross_diag hP hd'_spec.1 (pEdgeCross_symm hcr) hne
      exact (isCrossingFree_iff_not_edgeCross hP).mp T.crossingFree e₂ he₂T eb
        (T.mem_edgeFinset.mp (hq heb)) hceb
    · exact pEdgeCross_irrefl d' hcr
  refine ⟨G', hCF, fun H hGH hHCF ↦ ?_⟩
  ext u v
  constructor
  · intro huv
    by_contra hnot
    have hnd : ¬ (s(u, v) : Sym2 P).IsDiag := by simpa using H.ne_of_adj huv
    have hnotE' : s(u, v) ∉ E' := by rw [← hE'_eq]; exact hnot
    have hnot_d' : s(u, v) ≠ d' := fun h ↦ hnotE' (Or.inr h)
    by_cases heq_d : s(u, v) = d
    · have hd'H : d' ∈ H.edgeSet := SimpleGraph.edgeSet_mono hGH (hE'_eq ▸ Or.inr rfl)
      have hdH : d ∈ H.edgeSet := heq_d ▸ huv
      exact (isCrossingFree_iff_not_edgeCross hP).mp hHCF d hdH d' hd'H hd'_spec.2.2.2
    · have hnotT : s(u, v) ∉ T.edgeFinset := by
        intro hT
        exact hnotE' (Or.inl ⟨T.mem_edgeFinset.mp hT, heq_d⟩)
      obtain ⟨e, heT, hcre⟩ := T.exists_crossing_of_notMem hP hnd hnotT
      by_cases he_d : e = d
      · have hcre' : PEdgeCross s(u, v) (q.presentDiag T) := by
          change PEdgeCross s(u, v) d; rw [← he_d]; exact hcre
        obtain ⟨eb, heb, hceb⟩ :=
          q.cross_boundary_of_cross_diag hP hd_spec.1 hcre' hnot_d'
        have heb_ne_d : eb ≠ d := by
          intro h
          exact ((q.isBoundaryEdge_iff.mp (q.mem_boundaryEdges.mp heb)).2.2) (h ▸ hd_spec.1)
        have hebH : eb ∈ H.edgeSet :=
          SimpleGraph.edgeSet_mono hGH (hE'_eq ▸ Or.inl ⟨T.mem_edgeFinset.mp (hq heb), heb_ne_d⟩)
        exact (isCrossingFree_iff_not_edgeCross hP).mp hHCF s(u, v) huv eb hebH hceb
      · have heH : e ∈ H.edgeSet :=
          SimpleGraph.edgeSet_mono hGH (hE'_eq ▸ Or.inl ⟨T.mem_edgeFinset.mp heT, he_d⟩)
        exact (isCrossingFree_iff_not_edgeCross hP).mp hHCF s(u, v) huv e heH hcre
  · exact fun h ↦ hGH h

/-- Exact edge set of `singleFlip T q hq`: removes `q.presentDiag T` and inserts
`q.absentDiag T`. -/
theorem singleFlip_edgeFinset {P : Finset Point2D} (hP : InGeneralPosition P)
    (T : Triangulation P) (q : ConvexEmptyQuad P) (hq : IsFlippableIn T q) :
    (singleFlip hP T q hq).edgeFinset =
      insert (q.absentDiag T) (T.edgeFinset.erase (q.presentDiag T)) := by
  classical
  ext e
  rw [Triangulation.mem_edgeFinset]
  simp only [singleFlip, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_union,
    Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨⟨heT, hne⟩ | rfl, -⟩
    · exact Or.inr ⟨hne, T.mem_edgeFinset.mpr heT⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨hne, heT⟩)
    · exact ⟨Or.inr rfl, hq.absentDiag_not_isDiag hP⟩
    · exact ⟨Or.inl ⟨T.mem_edgeFinset.mp heT, hne⟩, T.not_isDiag_of_mem heT⟩

/-- After flipping `q`, `q` remains flippable with its present and absent diagonals swapped. -/
theorem singleFlip_isFlippableIn {P : Finset Point2D} (hP : InGeneralPosition P)
    (T : Triangulation P) (q : ConvexEmptyQuad P) (hq : IsFlippableIn T q) :
    IsFlippableIn (singleFlip hP T q hq) q := by
  intro e he
  rw [singleFlip_edgeFinset hP T q hq, Finset.mem_insert, Finset.mem_erase]
  right
  refine ⟨?_, hq he⟩
  intro h
  exact (q.isBoundaryEdge_iff.mp (q.mem_boundaryEdges.mp he)).2.2 (h ▸ (hq.presentDiag_spec hP).1)

theorem singleFlip_presentDiag {P : Finset Point2D} (hP : InGeneralPosition P)
    (T : Triangulation P) (q : ConvexEmptyQuad P) (hq : IsFlippableIn T q) :
    q.presentDiag (singleFlip hP T q hq) = q.absentDiag T := by
  apply (singleFlip_isFlippableIn hP T q hq).presentDiag_eq hP (hq.absentDiag_spec hP).1
  rw [singleFlip_edgeFinset hP T q hq]
  exact Finset.mem_insert_self _ _

theorem singleFlip_singleFlip {P : Finset Point2D} (hP : InGeneralPosition P)
    (T : Triangulation P) (q : ConvexEmptyQuad P) (hq : IsFlippableIn T q) :
    singleFlip hP (singleFlip hP T q hq) q (singleFlip_isFlippableIn hP T q hq) = T := by
  apply Triangulation.edgeFinset_ext
  have hp := singleFlip_presentDiag hP T q hq
  have ha : q.absentDiag (singleFlip hP T q hq) = q.presentDiag T := by
    rw [ConvexEmptyQuad.absentDiag, hp, ConvexEmptyQuad.absentDiag,
      q.otherDiag_otherDiag hP (hq.presentDiag_spec hP).1]
  rw [singleFlip_edgeFinset, singleFlip_edgeFinset, hp, ha]
  have hmem := (hq.presentDiag_spec hP).2
  have hnot := (hq.absentDiag_spec hP).2.1
  have hne := (hq.absentDiag_spec hP).2.2.1
  ext e
  simp only [Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro (rfl | ⟨hne', rfl | ⟨_, heT⟩⟩)
    · exact hmem
    · exact absurd rfl hne'
    · exact heT
  · intro heT
    by_cases h : e = q.presentDiag T
    · exact Or.inl h
    · right
      refine ⟨fun h' ↦ hnot (h' ▸ heT), Or.inr ⟨h, heT⟩⟩

/-! ### Parallel edge flips (Hurtado–Noy–Urrutia 1998) -/

/-- Two convex empty quadrilaterals `q₁, q₂` **conflict** (share a facial triangle) in `T` when
they are distinct and `q₁`'s present diagonal is a boundary edge of `q₂`. -/
def QuadsConflictIn {P : Finset Point2D} (T : Triangulation P)
    (q₁ q₂ : ConvexEmptyQuad P) : Prop :=
  q₁ ≠ q₂ ∧ q₁.presentDiag T ∈ q₂.boundaryEdges

theorem quadsConflictIn_iff {P : Finset Point2D} {T : Triangulation P}
    {q₁ q₂ : ConvexEmptyQuad P} :
    QuadsConflictIn T q₁ q₂ ↔ q₁ ≠ q₂ ∧ q₁.presentDiag T ∈ q₂.boundaryEdges := Iff.rfl

/-- Two distinct flippable quadrilaterals share a facial triangle of `T` iff they share at least
three vertices iff `q₁.presentDiag T ∈ q₂.boundaryEdges`. -/
theorem quadsConflictIn_iff_card_inter_ge_three {P : Finset Point2D} (hP : InGeneralPosition P)
    {T : Triangulation P} {q₁ q₂ : ConvexEmptyQuad P}
    (hq₁ : IsFlippableIn T q₁) (hq₂ : IsFlippableIn T q₂) (hne : q₁ ≠ q₂) :
    QuadsConflictIn T q₁ q₂ ↔ 3 ≤ (q₁.verts ∩ q₂.verts).card := by
  classical
  have hp1 := hq₁.presentDiag_spec hP
  have ha1 := hq₁.absentDiag_spec hP
  have hp2 := hq₂.presentDiag_spec hP
  have ha2 := hq₂.absentDiag_spec hP
  constructor
  · rintro ⟨-, hmem⟩
    -- Obtain CCW cycle of `q₂` where `q₂.presentDiag T = s(a, c)`.
    obtain ⟨a, b, c, d, hv, o1, o2, o3, o4⟩ := q₂.exists_ccw_cycle hP
    obtain ⟨hdf, hbe⟩ := q₂.diagFinset_and_boundaryEdges_of_ccw hv o1 o2 o3 o4
    -- One of the two triangles of `q₂` along `q₂.presentDiag T` contains `q₁.presentDiag T`,
    -- and its third vertex equals one of the vertices of `q₁` by `unique_emptyTriangle_on_side`.
    -- Even simpler: let `d₁ = q₁.presentDiag T ∈ q₂.boundaryEdges`.
    -- Both endpoints of `d₁` lie in `q₁.verts ∩ q₂.verts`, AND the triangle of `q₂` containing `d₁`
    -- is an empty triangle of `T` on one side of `d₁`, so its 3rd vertex MUST be a vertex of `q₁`!
    have hq1_ccw : ∃ u v w z : P, q₁.verts = {u, v, w, z} ∧ q₁.presentDiag T = s(u, w) ∧
        0 < orient2d u.1 v.1 w.1 ∧ 0 < orient2d v.1 w.1 z.1 ∧
        0 < orient2d w.1 z.1 u.1 ∧ 0 < orient2d z.1 u.1 v.1 := by
      obtain ⟨u, v, w, z, hv1, r1, r2, r3, r4⟩ := q₁.exists_ccw_cycle hP
      obtain ⟨hdf1, -⟩ := q₁.diagFinset_and_boundaryEdges_of_ccw hv1 r1 r2 r3 r4
      have hm : q₁.presentDiag T = s(u, w) ∨ q₁.presentDiag T = s(v, z) := by
        have := q₁.mem_diagFinset.mpr hp1.1; rw [hdf1] at this; simpa using this
      rcases hm with h | h
      · exact ⟨u, v, w, z, hv1, h, r1, r2, r3, r4⟩
      · refine ⟨v, w, z, u, ?_, h, r2, r3, r4, r1⟩
        rw [hv1]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
    obtain ⟨u, v, w, z, hv1, hp1_eq, r1, r2, r3, r4⟩ := hq1_ccw
    obtain ⟨-, hbe1⟩ := q₁.diagFinset_and_boundaryEdges_of_ccw hv1 r1 r2 r3 r4
    -- Extract the facial triangle `{u, w, t}` of `q₂` resting on `s(u, w) ∈ q₂.boundaryEdges`.
    have htri2 : ∃ t ∈ q₂.verts, u ∈ q₂.verts ∧ w ∈ q₂.verts ∧ t ≠ u ∧ t ≠ w ∧
        s(u, t) ∈ T.edgeFinset ∧ s(t, w) ∈ T.edgeFinset ∧
        ({u.1, t.1, w.1} : Set Point2D) ⊆ (q₂.points : Set Point2D) := by
      have hm2 : q₂.presentDiag T = s(a, c) ∨ q₂.presentDiag T = s(b, d) := by
        have := q₂.mem_diagFinset.mpr hp2.1; rw [hdf] at this; simpa using this
      have hmem' : s(u, w) = s(a, b) ∨ s(u, w) = s(b, c) ∨ s(u, w) = s(c, d) ∨
          s(u, w) = s(d, a) := by
        simpa [hp1_eq, hbe] using hmem
      have hab : a ≠ b := fun h ↦ by subst h; simp at o1
      have hbc : b ≠ c := fun h ↦ by subst h; simp at o1
      have hcd : c ≠ d := fun h ↦ by subst h; simp at o2
      have hda : d ≠ a := fun h ↦ by subst h; simp at o3
      have hac : a ≠ c := fun h ↦ by subst h; simp at o1
      have hbd : b ≠ d := fun h ↦ by subst h; simp at o2
      have hsub_pts : ∀ x y t : P, x ∈ q₂.verts → y ∈ q₂.verts → t ∈ q₂.verts →
          ({x.1, t.1, y.1} : Set Point2D) ⊆ (q₂.points : Set Point2D) := by
        intro x y t hx hy ht p hp
        rw [q₂.points_eq]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl | rfl
        · exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
        · exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨t, ht, rfl⟩)
        · exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨y, hy, rfl⟩)
      have ha2 : a ∈ q₂.verts := by simp [hv]
      have hb2 : b ∈ q₂.verts := by simp [hv]
      have hc2 : c ∈ q₂.verts := by simp [hv]
      have hd2 : d ∈ q₂.verts := by simp [hv]
      rcases hm2 with hp2ac | hp2bd
      · have hacT : s(a, c) ∈ T.edgeFinset := hp2ac ▸ hp2.2
        rcases hmem' with h | h | h | h <;> rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨c, hc2, ha2, hb2, hac.symm, hbc.symm, hacT,
            by simpa [Sym2.eq_swap] using hq₂ (by simp [hbe]), hsub_pts _ _ _ ha2 hb2 hc2⟩
        · exact ⟨c, hc2, hb2, ha2, hbc.symm, hac.symm, hq₂ (by simp [hbe]),
            by simpa [Sym2.eq_swap] using hacT, hsub_pts _ _ _ hb2 ha2 hc2⟩
        · exact ⟨a, ha2, hb2, hc2, hab, hac,
            by simpa [Sym2.eq_swap] using hq₂ (by simp [hbe]), hacT, hsub_pts _ _ _ hb2 hc2 ha2⟩
        · exact ⟨a, ha2, hc2, hb2, hac, hab,
            by simpa [Sym2.eq_swap] using hacT, hq₂ (by simp [hbe]), hsub_pts _ _ _ hc2 hb2 ha2⟩
        · exact ⟨a, ha2, hc2, hd2, hac, hda.symm,
            by simpa [Sym2.eq_swap] using hacT,
            by simpa [Sym2.eq_swap] using hq₂ (by simp [hbe]), hsub_pts _ _ _ hc2 hd2 ha2⟩
        · exact ⟨a, ha2, hd2, hc2, hda.symm, hac, hq₂ (by simp [hbe]), hacT,
            hsub_pts _ _ _ hd2 hc2 ha2⟩
        · exact ⟨c, hc2, hd2, ha2, hcd, hac.symm,
            by simpa [Sym2.eq_swap] using hq₂ (by simp [hbe]),
            by simpa [Sym2.eq_swap] using hacT, hsub_pts _ _ _ hd2 ha2 hc2⟩
        · exact ⟨c, hc2, ha2, hd2, hac.symm, hcd, hacT, hq₂ (by simp [hbe]),
            hsub_pts _ _ _ ha2 hd2 hc2⟩
      · have hbdT : s(b, d) ∈ T.edgeFinset := hp2bd ▸ hp2.2
        rcases hmem' with h | h | h | h <;> rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨d, hd2, ha2, hb2, hda, hbd.symm,
            by simpa [Sym2.eq_swap] using hq₂ (by simp [hbe]),
            by simpa [Sym2.eq_swap] using hbdT, hsub_pts _ _ _ ha2 hb2 hd2⟩
        · exact ⟨d, hd2, hb2, ha2, hbd.symm, hda, hbdT, hq₂ (by simp [hbe]),
            hsub_pts _ _ _ hb2 ha2 hd2⟩
        · exact ⟨d, hd2, hb2, hc2, hbd.symm, hcd.symm, hbdT,
            by simpa [Sym2.eq_swap] using hq₂ (by simp [hbe]), hsub_pts _ _ _ hb2 hc2 hd2⟩
        · exact ⟨d, hd2, hc2, hb2, hcd.symm, hbd.symm, hq₂ (by simp [hbe]),
            by simpa [Sym2.eq_swap] using hbdT, hsub_pts _ _ _ hc2 hb2 hd2⟩
        · exact ⟨b, hb2, hc2, hd2, hbc, hbd,
            by simpa [Sym2.eq_swap] using hq₂ (by simp [hbe]), hbdT, hsub_pts _ _ _ hc2 hd2 hb2⟩
        · exact ⟨b, hb2, hd2, hc2, hbd, hbc,
            by simpa [Sym2.eq_swap] using hbdT, hq₂ (by simp [hbe]), hsub_pts _ _ _ hd2 hc2 hb2⟩
        · exact ⟨b, hb2, hd2, ha2, hbd, hab.symm,
            by simpa [Sym2.eq_swap] using hbdT,
            by simpa [Sym2.eq_swap] using hq₂ (by simp [hbe]), hsub_pts _ _ _ hd2 ha2 hb2⟩
        · exact ⟨b, hb2, ha2, hd2, hab.symm, hbd, hq₂ (by simp [hbe]), hbdT,
            hsub_pts _ _ _ ha2 hd2 hb2⟩
    obtain ⟨t, ht2, hu2, hw2, htu, htw, hutT, htwT, hsub2⟩ := htri2
    have huw : u ≠ w := fun h ↦ by subst h; simp at r1
    have hor := inGeneralPosition_iff_orient2d.mp hP
    have hneq0 : orient2d u.1 w.1 t.1 ≠ 0 :=
      hor u.1 u.2 w.1 w.2 t.1 t.2 (fun h ↦ huw (Subtype.ext h))
        (fun h ↦ htu.symm (Subtype.ext h)) (fun h ↦ htw.symm (Subtype.ext h))
    -- `t` lies on either the `v`-side (`< 0`) or `z`-side (`> 0`) of `u w`, forcing `t ∈ {v, z}`.
    have ht1 : t ∈ q₁.verts := by
      have hisl1 : EuclideanGeometry.IsIslandIn P q₁.points :=
        q₁.points_eq.symm ▸ q₁.isFourHole.isIslandIn
      have hisl2 : EuclideanGeometry.IsIslandIn P q₂.points :=
        q₂.points_eq.symm ▸ q₂.isFourHole.isIslandIn
      have hconv2 : EuclideanGeometry.IsInConvexPosition q₂.points :=
        q₂.points_eq.symm ▸ q₂.isFourHole.isInConvexPosition
      have hpts1 : q₁.points = {u.1, v.1, w.1, z.1} := by
        simp [ConvexEmptyQuad.points_eq, hv1]
      rcases lt_or_gt_of_ne hneq0 with hneg | hpos
      · -- `t` is on the `v`-side (`orient2d u w t < 0`), so `t = v`.
        have hv_eq : v = t := by
          by_cases h1 : t.1 ∈ convexHull ℝ ({u.1, v.1, w.1} : Set Point2D)
          · have hsub1 : ({u.1, v.1, w.1} : Set Point2D) ⊆ (q₁.points : Set Point2D) := by
              intro x hx; simp only [hpts1, Finset.coe_insert, Finset.coe_singleton,
                Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
              rcases hx with rfl | rfl | rfl <;> simp
            have htm := hisl1.mem_of_mem_convexHull t.2 (convexHull_mono hsub1 h1)
            simp only [hpts1, Finset.mem_insert, Finset.mem_singleton] at htm
            rcases htm with h | h | h | h
            · exact absurd (Subtype.ext h) htu
            · exact (Subtype.ext h).symm
            · exact absurd (Subtype.ext h) htw
            · have : 0 < orient2d u.1 w.1 z.1 := by rw [orient2d_cyclic]; exact r3
              rw [h] at hneg; linarith
          · by_cases h2 : v.1 ∈ convexHull ℝ ({u.1, t.1, w.1} : Set Point2D)
            · have hvc : v.1 ∈ q₂.points :=
                hisl2.mem_of_mem_convexHull v.2 (convexHull_mono hsub2 h2)
              have hvu : v.1 ≠ u.1 := fun h ↦ by
                have := Subtype.ext h; subst this; simp at r1
              have hvw : v.1 ≠ w.1 := fun h ↦ by
                have := Subtype.ext h; subst this; simp at r1
              by_contra hvt
              have hvt' : v.1 ≠ t.1 := fun h ↦ hvt (Subtype.ext h)
              have hsub' : ({u.1, t.1, w.1} : Set Point2D) ⊆ (q₂.points : Set Point2D) \ {v.1} := by
                intro x hx
                refine ⟨hsub2 hx, ?_⟩
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
                rcases hx with rfl | rfl | rfl
                · exact hvu.symm
                · exact hvt'.symm
                · exact hvw.symm
              exact (EuclideanGeometry.isInConvexPosition_iff.mp hconv2 v.1 hvc)
                (convexHull_mono hsub' h2)
            · exact unique_emptyTriangle_on_side hP
                (by rw [orient2d_swap_right]; linarith) hneg
                (hq₁ (by simp [hbe1])) (hq₁ (by simp [hbe1])) hutT htwT h1 h2
        rw [← hv_eq, hv1]; simp
      · -- `t` is on the `z`-side (`orient2d w u t < 0`), so `t = z`.
        have hz_eq : z = t := by
          by_cases h1 : t.1 ∈ convexHull ℝ ({w.1, z.1, u.1} : Set Point2D)
          · have hsub1 : ({w.1, z.1, u.1} : Set Point2D) ⊆ (q₁.points : Set Point2D) := by
              intro x hx; simp only [hpts1, Finset.coe_insert, Finset.coe_singleton,
                Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
              rcases hx with rfl | rfl | rfl <;> simp
            have htm := hisl1.mem_of_mem_convexHull t.2 (convexHull_mono hsub1 h1)
            simp only [hpts1, Finset.mem_insert, Finset.mem_singleton] at htm
            rcases htm with h | h | h | h
            · exact absurd (Subtype.ext h) htu
            · have : orient2d u.1 w.1 v.1 < 0 := by rw [orient2d_swap_right]; linarith
              rw [h] at hpos; linarith
            · exact absurd (Subtype.ext h) htw
            · exact (Subtype.ext h).symm
          · by_cases h2 : z.1 ∈ convexHull ℝ ({w.1, t.1, u.1} : Set Point2D)
            · have hsub2' : ({w.1, t.1, u.1} : Set Point2D) ⊆ (q₂.points : Set Point2D) := by
                intro x hx; apply hsub2
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
                rcases hx with rfl | rfl | rfl <;> simp
              have hzc : z.1 ∈ q₂.points :=
                hisl2.mem_of_mem_convexHull z.2 (convexHull_mono hsub2' h2)
              have hzu : z.1 ≠ u.1 := fun h ↦ by
                have := Subtype.ext h; subst this; simp at r3
              have hzw : z.1 ≠ w.1 := fun h ↦ by
                have := Subtype.ext h; subst this; simp at r3
              by_contra hzt
              have hzt' : z.1 ≠ t.1 := fun h ↦ hzt (Subtype.ext h)
              have hsub' : ({w.1, t.1, u.1} : Set Point2D) ⊆ (q₂.points : Set Point2D) \ {z.1} := by
                intro x hx
                refine ⟨hsub2' hx, ?_⟩
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
                rcases hx with rfl | rfl | rfl
                · exact hzw.symm
                · exact hzt'.symm
                · exact hzu.symm
              exact (EuclideanGeometry.isInConvexPosition_iff.mp hconv2 z.1 hzc)
                (convexHull_mono hsub' h2)
            · exact unique_emptyTriangle_on_side hP
                (by rw [orient2d_swap_right]; linarith)
                (by rw [orient2d_swap_left]; linarith)
                (hq₁ (by simp [hbe1])) (hq₁ (by simp [hbe1]))
                (by simpa [Sym2.eq_swap] using htwT) (by simpa [Sym2.eq_swap] using hutT) h1 h2
        rw [← hz_eq, hv1]; simp
    have hsub3 : ({u, w, t} : Finset P) ⊆ q₁.verts ∩ q₂.verts := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_inter]
      rcases hx with rfl | rfl | rfl
      · exact ⟨by simp [hv1], hu2⟩
      · exact ⟨by simp [hv1], hw2⟩
      · exact ⟨ht1, ht2⟩
    have hcard3 : ({u, w, t} : Finset P).card = 3 := by
      simp [Finset.card_insert_of_notMem, huw, htu.symm, htw.symm]
    exact hcard3 ▸ Finset.card_le_card hsub3
  · intro hcard
    refine ⟨hne, ?_⟩
    obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hcard
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp ht_card
    have hx1 : x ∈ q₁.verts := (Finset.mem_inter.mp (ht_sub (by simp))).1
    have hy1 : y ∈ q₁.verts := (Finset.mem_inter.mp (ht_sub (by simp))).1
    have hz1 : z ∈ q₁.verts := (Finset.mem_inter.mp (ht_sub (by simp))).1
    have hx2 : x ∈ q₂.verts := (Finset.mem_inter.mp (ht_sub (by simp))).2
    have hy2 : y ∈ q₂.verts := (Finset.mem_inter.mp (ht_sub (by simp))).2
    have hz2 : z ∈ q₂.verts := (Finset.mem_inter.mp (ht_sub (by simp))).2
    -- Every non-diagonal edge among `{x, y, z}` is in `T` (otherwise it would equal both
    -- `q₁.absentDiag T` and `q₂.absentDiag T`, contradicting `q₁ ≠ q₂`).
    have hedge_in_T : ∀ u v : P, u ∈ ({x, y, z} : Finset P) → v ∈ ({x, y, z} : Finset P) →
        u ≠ v → s(u, v) ∈ T.edgeFinset := by
      intro u v hu hv huv
      by_contra hnot
      have h1 : s(u, v) = q₁.absentDiag T := by
        have hu1 : u ∈ q₁.verts := (Finset.mem_inter.mp (ht_sub hu)).1
        have hv1 : v ∈ q₁.verts := (Finset.mem_inter.mp (ht_sub hv)).1
        have hdiag1 : q₁.IsDiag s(u, v) := by
          by_contra hnd1
          have hb1 : s(u, v) ∈ q₁.boundaryEdges := by
            rw [q₁.mem_boundaryEdges, q₁.isBoundaryEdge_iff]
            refine ⟨by simpa using huv, ?_, hnd1⟩
            intro w hw; rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
          exact hnot (hq₁ hb1)
        have hne1 : s(u, v) ≠ q₁.presentDiag T := fun h ↦ hnot (h ▸ hp1.2)
        exact (q₁.otherDiag_eq_of_mem_ne hP hp1.1 hdiag1 hne1).symm
      have h2 : s(u, v) = q₂.absentDiag T := by
        have hu2 : u ∈ q₂.verts := (Finset.mem_inter.mp (ht_sub hu)).2
        have hv2 : v ∈ q₂.verts := (Finset.mem_inter.mp (ht_sub hv)).2
        have hdiag2 : q₂.IsDiag s(u, v) := by
          by_contra hnd2
          have hb2 : s(u, v) ∈ q₂.boundaryEdges := by
            rw [q₂.mem_boundaryEdges, q₂.isBoundaryEdge_iff]
            refine ⟨by simpa using huv, ?_, hnd2⟩
            intro w hw; rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
          exact hnot (hq₂ hb2)
        have hne2 : s(u, v) ≠ q₂.presentDiag T := fun h ↦ hnot (h ▸ hp2.2)
        exact (q₂.otherDiag_eq_of_mem_ne hP hp2.1 hdiag2 hne2).symm
      exact hne (hq₁.eq_of_absentDiag_eq hP hq₂ (h1.symm.trans h2))
    -- In `q₁`, at least one of the three edges of `{x, y, z}` must be `q₁.presentDiag T`.
    have hdiag_in_t : q₁.presentDiag T = s(x, y) ∨ q₁.presentDiag T = s(x, z) ∨
        q₁.presentDiag T = s(y, z) := by
      obtain ⟨a, b, c, d, hv1, o1, o2, o3, o4⟩ := q₁.exists_ccw_cycle hP
      obtain ⟨hdf1, -⟩ := q₁.diagFinset_and_boundaryEdges_of_ccw hv1 o1 o2 o3 o4
      have hcard_t : ({x, y, z} : Finset P).card = 3 := by
        simp [Finset.card_insert_of_notMem, hxy, hxz, hyz]
      have hex_diag : ∀ e : Sym2 P, q₁.IsDiag e → (∀ v ∈ e, v ∈ ({x, y, z} : Finset P)) →
          e = q₁.presentDiag T := by
        intro e heD he_sub
        induction e using Sym2.ind with | _ u v =>
        have huv : u ≠ v := fun h ↦ by
          have := (q₁.diag_cross_of_ne hP heD (q₁.otherDiag_mem hP s(u, v)).1
            (q₁.otherDiag_mem hP s(u, v)).2.symm).not_isDiag_left
          exact this (by simpa using h)
        have heT : s(u, v) ∈ T.edgeFinset :=
          hedge_in_T u v (he_sub u (by simp)) (he_sub v (by simp)) huv
        exact (hq₁.presentDiag_eq hP heD heT).symm
      have hacD : q₁.IsDiag s(a, c) := by rw [← q₁.mem_diagFinset, hdf1]; simp
      have hbdD : q₁.IsDiag s(b, d) := by rw [← q₁.mem_diagFinset, hdf1]; simp
      have hsub_or : (a ∈ ({x, y, z} : Finset P) ∧ c ∈ ({x, y, z} : Finset P)) ∨
          (b ∈ ({x, y, z} : Finset P) ∧ d ∈ ({x, y, z} : Finset P)) := by
        by_contra h
        push Not at h
        have hnot_sub : ¬ ({x, y, z} : Finset P).card ≤ 2 := by omega
        have h1' : a ∉ ({x, y, z} : Finset P) ∨ c ∉ ({x, y, z} : Finset P) := by tauto
        have h2' : b ∉ ({x, y, z} : Finset P) ∨ d ∉ ({x, y, z} : Finset P) := by tauto
        have hsub2 : ({x, y, z} : Finset P) ⊆
            (if a ∈ ({x, y, z} : Finset P) then {a} else {c}) ∪
            (if b ∈ ({x, y, z} : Finset P) then {b} else {d}) := by
          intro p hp
          have hp4 : p = a ∨ p = b ∨ p = c ∨ p = d := by
            have := hv1 ▸ (Finset.mem_inter.mp (ht_sub hp)).1
            simpa using this
          rcases hp4 with rfl | rfl | rfl | rfl
          · simp [hp]
          · simp [hp]
          · rcases h1' with ha | hc
            · simp [ha]
            · exact absurd hp hc
          · rcases h2' with hb | hd
            · simp [hb]
            · exact absurd hp hd
        have hle : ({x, y, z} : Finset P).card ≤ 2 := by
          calc ({x, y, z} : Finset P).card
              ≤ ((if a ∈ ({x, y, z} : Finset P) then ({a} : Finset P) else {c}) ∪
                 (if b ∈ ({x, y, z} : Finset P) then {b} else {d})).card :=
                Finset.card_le_card hsub2
            _ ≤ (if a ∈ ({x, y, z} : Finset P) then ({a} : Finset P) else {c}).card +
                (if b ∈ ({x, y, z} : Finset P) then ({b} : Finset P) else {d}).card :=
                Finset.card_union_le _ _
            _ ≤ 1 + 1 := by split_ifs <;> simp
        exact hnot_sub hle
      rcases hsub_or with ⟨ha, hc⟩ | ⟨hb, hd⟩
      · have heq := hex_diag s(a, c) hacD
          (fun v hv ↦ by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption)
        have hac_ne : a ≠ c := fun h ↦ by subst h; simp at o1
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hc
        rw [← heq]
        rcases ha with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl <;>
          first
          | exact absurd rfl hac_ne
          | exact Or.inl rfl
          | exact Or.inl Sym2.eq_swap
          | exact Or.inr (Or.inl rfl)
          | exact Or.inr (Or.inl Sym2.eq_swap)
          | exact Or.inr (Or.inr rfl)
          | exact Or.inr (Or.inr Sym2.eq_swap)
      · have heq := hex_diag s(b, d) hbdD
          (fun v hv ↦ by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption)
        have hbd_ne : b ≠ d := fun h ↦ by subst h; simp at o2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb hd
        rw [← heq]
        rcases hb with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;>
          first
          | exact absurd rfl hbd_ne
          | exact Or.inl rfl
          | exact Or.inl Sym2.eq_swap
          | exact Or.inr (Or.inl rfl)
          | exact Or.inr (Or.inl Sym2.eq_swap)
          | exact Or.inr (Or.inr rfl)
          | exact Or.inr (Or.inr Sym2.eq_swap)
    rw [q₂.mem_boundaryEdges, q₂.isBoundaryEdge_iff]
    refine ⟨T.not_isDiag_of_mem hp1.2, ?_, ?_⟩
    · intro v hv
      rcases hdiag_in_t with h | h | h <;> rw [h] at hv <;>
        rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption
    · intro hd2
      have heq := (hq₂.presentDiag_eq hP hd2 hp1.2).symm
      exact hne (hq₁.eq_of_presentDiag_eq hP hq₂ heq)

/-- `QuadsConflictIn` is symmetric on flippable quadrilaterals. -/
theorem quadsConflictIn_symm {P : Finset Point2D} (hP : InGeneralPosition P)
    {T : Triangulation P} {q₁ q₂ : ConvexEmptyQuad P}
    (hq₁ : IsFlippableIn T q₁) (hq₂ : IsFlippableIn T q₂)
    (hc : QuadsConflictIn T q₁ q₂) : QuadsConflictIn T q₂ q₁ := by
  have h1 := (quadsConflictIn_iff_card_inter_ge_three hP hq₁ hq₂ hc.1).mp hc
  rw [Finset.inter_comm] at h1
  exact (quadsConflictIn_iff_card_inter_ge_three hP hq₂ hq₁ hc.1.symm).mpr h1

/-- A finite set `F` of convex empty quadrilaterals is a **valid parallel flip** in `T`
(`main.tex:102`, Hurtado–Noy–Urrutia 1998) when every quadrilateral in `F` is flippable in `T`
and no two distinct quadrilaterals in `F` share a facial triangle of `T`. -/
def IsValidParallelFlip {P : Finset Point2D} (T : Triangulation P)
    (F : Finset (ConvexEmptyQuad P)) : Prop :=
  (∀ q ∈ F, IsFlippableIn T q) ∧
    ∀ q₁ ∈ F, ∀ q₂ ∈ F, ¬ QuadsConflictIn T q₁ q₂

theorem isValidParallelFlip_iff {P : Finset Point2D} {T : Triangulation P}
    {F : Finset (ConvexEmptyQuad P)} :
    IsValidParallelFlip T F ↔
      (∀ q ∈ F, IsFlippableIn T q) ∧ ∀ q₁ ∈ F, ∀ q₂ ∈ F, ¬ QuadsConflictIn T q₁ q₂ := Iff.rfl

theorem IsValidParallelFlip.flippable {P : Finset Point2D} {T : Triangulation P}
    {F : Finset (ConvexEmptyQuad P)} (hF : IsValidParallelFlip T F) {q : ConvexEmptyQuad P}
    (hq : q ∈ F) : IsFlippableIn T q := hF.1 q hq

theorem IsValidParallelFlip.noConflict {P : Finset Point2D} {T : Triangulation P}
    {F : Finset (ConvexEmptyQuad P)} (hF : IsValidParallelFlip T F) {q₁ q₂ : ConvexEmptyQuad P}
    (h1 : q₁ ∈ F) (h2 : q₂ ∈ F) : ¬ QuadsConflictIn T q₁ q₂ := hF.2 q₁ h1 q₂ h2

theorem isValidParallelFlip_empty {P : Finset Point2D} (T : Triangulation P) :
    IsValidParallelFlip T ∅ := ⟨by simp, by simp⟩

theorem isValidParallelFlip_singleton {P : Finset Point2D} {T : Triangulation P}
    {q : ConvexEmptyQuad P} (hq : IsFlippableIn T q) :
    IsValidParallelFlip T {q} := by
  refine ⟨by simpa using hq, ?_⟩
  intro q₁ h1 q₂ h2 hc
  simp only [Finset.mem_singleton] at h1 h2
  exact hc.1 (h1.trans h2.symm)

theorem IsValidParallelFlip.subset {P : Finset Point2D} {T : Triangulation P}
    {F F' : Finset (ConvexEmptyQuad P)} (hF : IsValidParallelFlip T F) (hsub : F' ⊆ F) :
    IsValidParallelFlip T F' :=
  ⟨fun q hq ↦ hF.1 q (hsub hq), fun q₁ h1 q₂ h2 ↦ hF.2 q₁ (hsub h1) q₂ (hsub h2)⟩

/-- Helper: applying a list of pairwise non-conflicting flips sequentially yields a triangulation
with the exact simultaneous-flip edge set. -/
private theorem exists_parallelFlip_triangulation {P : Finset Point2D} (hP : InGeneralPosition P)
    (T : Triangulation P) (F : Finset (ConvexEmptyQuad P)) (hF : IsValidParallelFlip T F) :
    ∃ T' : Triangulation P,
      T'.edgeFinset =
        (T.edgeFinset \ F.image (ConvexEmptyQuad.presentDiag T)) ∪
          F.image (ConvexEmptyQuad.absentDiag T) := by
  classical
  induction F using Finset.induction_on generalizing T with
  | empty =>
    exact ⟨T, by simp⟩
  | @insert q S hqS ih =>
    have hq_flip : IsFlippableIn T q := hF.1 q (Finset.mem_insert_self q S)
    let T₁ := singleFlip hP T q hq_flip
    have hT1_edges : T₁.edgeFinset =
        insert (q.absentDiag T) (T.edgeFinset.erase (q.presentDiag T)) :=
      singleFlip_edgeFinset hP T q hq_flip
    have hS_flip_T1 : ∀ s ∈ S, IsFlippableIn T₁ s := by
      intro s hs e he
      rw [hT1_edges, Finset.mem_insert, Finset.mem_erase]
      right
      refine ⟨?_, hF.1 s (Finset.mem_insert_of_mem hs) he⟩
      intro heq
      have hne : q ≠ s := fun h ↦ hqS (h ▸ hs)
      exact hF.2 q (Finset.mem_insert_self q S) s (Finset.mem_insert_of_mem hs)
        ⟨hne, heq ▸ he⟩
    have hS_pres_eq : ∀ s ∈ S, s.presentDiag T₁ = s.presentDiag T := by
      intro s hs
      have hsT := hF.1 s (Finset.mem_insert_of_mem hs)
      have hp := hsT.presentDiag_spec hP
      have hne : s.presentDiag T ≠ q.presentDiag T := by
        intro heq
        have hqs := hsT.eq_of_presentDiag_eq hP hq_flip heq
        exact hqS (hqs ▸ hs)
      apply (hS_flip_T1 s hs).presentDiag_eq hP hp.1
      rw [hT1_edges, Finset.mem_insert, Finset.mem_erase]
      exact Or.inr ⟨hne, hp.2⟩
    have hS_abs_eq : ∀ s ∈ S, s.absentDiag T₁ = s.absentDiag T := by
      intro s hs
      simp only [ConvexEmptyQuad.absentDiag, hS_pres_eq s hs]
    have hS_valid_T1 : IsValidParallelFlip T₁ S := by
      refine ⟨hS_flip_T1, fun s₁ hs₁ s₂ hs₂ hc ↦ ?_⟩
      rw [QuadsConflictIn, hS_pres_eq s₁ hs₁] at hc
      exact hF.2 s₁ (Finset.mem_insert_of_mem hs₁) s₂ (Finset.mem_insert_of_mem hs₂) hc
    obtain ⟨T', hT'⟩ := ih T₁ hS_valid_T1
    refine ⟨T', ?_⟩
    rw [hT']
    have himg_p : S.image (ConvexEmptyQuad.presentDiag T₁) =
        S.image (ConvexEmptyQuad.presentDiag T) :=
      Finset.image_congr hS_pres_eq
    have himg_a : S.image (ConvexEmptyQuad.absentDiag T₁) =
        S.image (ConvexEmptyQuad.absentDiag T) :=
      Finset.image_congr hS_abs_eq
    rw [himg_p, himg_a, hT1_edges]
    ext e
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase,
      Finset.image_insert, Finset.mem_image]
    have hq_abs_not_p : ∀ s ∈ S, s.presentDiag T ≠ q.absentDiag T := by
      intro s hs heq
      have hp := (hF.1 s (Finset.mem_insert_of_mem hs)).presentDiag_spec hP
      exact (hq_flip.absentDiag_spec hP).2.1 (heq ▸ hp.2)
    have hq_pres_not_a : ∀ s ∈ S, s.absentDiag T ≠ q.presentDiag T := by
      intro s hs heq
      have ha := (hF.1 s (Finset.mem_insert_of_mem hs)).absentDiag_spec hP
      exact ha.2.1 (heq ▸ (hq_flip.presentDiag_spec hP).2)
    constructor
    · rintro (⟨rfl | ⟨hne, heT⟩, hnotS⟩ | ⟨s, hs, rfl⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl ⟨heT, fun h ↦ by
          rcases h with rfl | ⟨s, hs, hs_eq⟩
          · exact hne rfl
          · exact hnotS ⟨s, hs, hs_eq⟩⟩
      · exact Or.inr (Or.inr ⟨s, hs, rfl⟩)
    · rintro (⟨heT, hnot⟩ | (rfl | ⟨s, hs, rfl⟩))
      · left
        refine ⟨Or.inr ⟨fun h ↦ hnot (Or.inl h), heT⟩, fun ⟨s, hs, hs_eq⟩ ↦
          hnot (Or.inr ⟨s, hs, hs_eq⟩)⟩
      · left
        exact ⟨Or.inl rfl, fun ⟨s, hs, hs_eq⟩ ↦ hq_abs_not_p s hs hs_eq⟩
      · exact Or.inr ⟨s, hs, rfl⟩

/-- Apply a valid parallel flip `F` simultaneously to a triangulation `T`. -/
noncomputable def applyParallelFlip {P : Finset Point2D} (hP : InGeneralPosition P)
    (T : Triangulation P) (F : Finset (ConvexEmptyQuad P)) (hF : IsValidParallelFlip T F) :
    Triangulation P :=
  (exists_parallelFlip_triangulation hP T F hF).choose

/-- Exact edge set after a parallel flip `F`. -/
theorem applyParallelFlip_edgeFinset {P : Finset Point2D} (hP : InGeneralPosition P)
    (T : Triangulation P) (F : Finset (ConvexEmptyQuad P)) (hF : IsValidParallelFlip T F) :
    (applyParallelFlip hP T F hF).edgeFinset =
      (T.edgeFinset \ F.image (ConvexEmptyQuad.presentDiag T)) ∪
        F.image (ConvexEmptyQuad.absentDiag T) :=
  (exists_parallelFlip_triangulation hP T F hF).choose_spec

@[simp]
theorem applyParallelFlip_empty {P : Finset Point2D} (hP : InGeneralPosition P)
    (T : Triangulation P) :
    applyParallelFlip hP T ∅ (isValidParallelFlip_empty T) = T := by
  apply Triangulation.edgeFinset_ext
  rw [applyParallelFlip_edgeFinset]
  simp

theorem applyParallelFlip_singleton {P : Finset Point2D} (hP : InGeneralPosition P)
    (T : Triangulation P) (q : ConvexEmptyQuad P) (hq : IsFlippableIn T q) :
    applyParallelFlip hP T {q} (isValidParallelFlip_singleton hq) = singleFlip hP T q hq := by
  apply Triangulation.edgeFinset_ext
  rw [applyParallelFlip_edgeFinset, singleFlip_edgeFinset]
  ext e
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.image_singleton, Finset.mem_singleton,
    Finset.mem_insert, Finset.mem_erase]
  tauto

/-- Every quadrilateral in `F` remains flippable after applying `F`, with its present and absent
diagonals swapped, and `F` remains a valid parallel flip in the resulting triangulation. -/
theorem applyParallelFlip_isValid_rev {P : Finset Point2D} (hP : InGeneralPosition P)
    (T : Triangulation P) (F : Finset (ConvexEmptyQuad P)) (hF : IsValidParallelFlip T F) :
    IsValidParallelFlip (applyParallelFlip hP T F hF) F := by
  classical
  let T' := applyParallelFlip hP T F hF
  have hT'_edges : T'.edgeFinset =
      (T.edgeFinset \ F.image (ConvexEmptyQuad.presentDiag T)) ∪
        F.image (ConvexEmptyQuad.absentDiag T) :=
    applyParallelFlip_edgeFinset hP T F hF
  have hflip : ∀ q ∈ F, IsFlippableIn T' q := by
    intro q hq e he
    rw [hT'_edges, Finset.mem_union, Finset.mem_sdiff]
    left
    refine ⟨hF.1 q hq he, ?_⟩
    rw [Finset.mem_image]
    rintro ⟨s, hs, hse⟩
    by_cases hsq : s = q
    · subst hsq
      exact (s.isBoundaryEdge_iff.mp (s.mem_boundaryEdges.mp he)).2.2
        (hse ▸ ((hF.1 s hs).presentDiag_spec hP).1)
    · exact hF.2 s hs q hq ⟨hsq, hse ▸ he⟩
  have hpres : ∀ q ∈ F, q.presentDiag T' = q.absentDiag T := by
    intro q hq
    apply (hflip q hq).presentDiag_eq hP ((hF.1 q hq).absentDiag_spec hP).1
    rw [hT'_edges, Finset.mem_union]
    exact Or.inr (Finset.mem_image_of_mem _ hq)
  refine ⟨hflip, fun q₁ hq₁ q₂ hq₂ hc ↦ ?_⟩
  rw [QuadsConflictIn, hpres q₁ hq₁] at hc
  exact ((hF.1 q₁ hq₁).absentDiag_spec hP).2.1 (hF.1 q₂ hq₂ hc.2)

/-- Parallel flips are **involutive** (reversible): applying the same flip set `F` again restores
the original triangulation `T` (`main.tex:404`). -/
theorem applyParallelFlip_involutive {P : Finset Point2D} (hP : InGeneralPosition P)
    (T : Triangulation P) (F : Finset (ConvexEmptyQuad P)) (hF : IsValidParallelFlip T F) :
    applyParallelFlip hP (applyParallelFlip hP T F hF) F
      (applyParallelFlip_isValid_rev hP T F hF) = T := by
  classical
  let T' := applyParallelFlip hP T F hF
  have hF' := applyParallelFlip_isValid_rev hP T F hF
  have hpres : ∀ q ∈ F, q.presentDiag T' = q.absentDiag T := by
    intro q hq
    apply (hF'.1 q hq).presentDiag_eq hP ((hF.1 q hq).absentDiag_spec hP).1
    rw [applyParallelFlip_edgeFinset]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq)
  have habs : ∀ q ∈ F, q.absentDiag T' = q.presentDiag T := by
    intro q hq
    rw [ConvexEmptyQuad.absentDiag, hpres q hq, ConvexEmptyQuad.absentDiag,
      q.otherDiag_otherDiag hP ((hF.1 q hq).presentDiag_spec hP).1]
  apply Triangulation.edgeFinset_ext
  rw [applyParallelFlip_edgeFinset, applyParallelFlip_edgeFinset,
    Finset.image_congr hpres, Finset.image_congr habs]
  ext e
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_image]
  constructor
  · rintro (⟨⟨heT, _⟩ | ⟨q, hq, rfl⟩, hnotA⟩ | ⟨q, hq, rfl⟩)
    · exact heT
    · exact absurd ⟨q, hq, rfl⟩ hnotA
    · exact ((hF.1 q hq).presentDiag_spec hP).2
  · intro heT
    by_cases h : ∃ q ∈ F, q.presentDiag T = e
    · exact Or.inr h
    · left
      refine ⟨Or.inl ⟨heT, h⟩, ?_⟩
      rintro ⟨q, hq, rfl⟩
      exact ((hF.1 q hq).absentDiag_spec hP).2.1 heT

/-! ### Parallel flip reachability and parallel flip distance -/

/-- One parallel flip round transforms `T₁` into `T₂` (including the identity flip `F = ∅`). -/
def ParallelFlipStep {P : Finset Point2D} (hP : InGeneralPosition P)
    (T₁ T₂ : Triangulation P) : Prop :=
  ∃ (F : Finset (ConvexEmptyQuad P)) (hF : IsValidParallelFlip T₁ F),
    applyParallelFlip hP T₁ F hF = T₂

theorem parallelFlipStep_iff {P : Finset Point2D} {hP : InGeneralPosition P}
    {T₁ T₂ : Triangulation P} :
    ParallelFlipStep hP T₁ T₂ ↔
      ∃ (F : Finset (ConvexEmptyQuad P)) (hF : IsValidParallelFlip T₁ F),
        applyParallelFlip hP T₁ F hF = T₂ := Iff.rfl

theorem parallelFlipStep_refl {P : Finset Point2D} (hP : InGeneralPosition P)
    (T : Triangulation P) : ParallelFlipStep hP T T :=
  ⟨∅, isValidParallelFlip_empty T, applyParallelFlip_empty hP T⟩

theorem parallelFlipStep_symm {P : Finset Point2D} (hP : InGeneralPosition P)
    {T₁ T₂ : Triangulation P} (h : ParallelFlipStep hP T₁ T₂) :
    ParallelFlipStep hP T₂ T₁ := by
  obtain ⟨F, hF, rfl⟩ := h
  exact ⟨F, applyParallelFlip_isValid_rev hP T₁ F hF, applyParallelFlip_involutive hP T₁ F hF⟩

/-- `ParallelFlipReach hP k T₁ T₂` holds when `T₂` can be reached from `T₁` in at most `k`
parallel flip rounds. -/
inductive ParallelFlipReach {P : Finset Point2D} (hP : InGeneralPosition P) :
    ℕ → Triangulation P → Triangulation P → Prop where
  | refl (T : Triangulation P) : ParallelFlipReach hP 0 T T
  | step {k : ℕ} {T₁ T₂ T₃ : Triangulation P} :
      ParallelFlipStep hP T₁ T₂ → ParallelFlipReach hP k T₂ T₃ →
      ParallelFlipReach hP (k + 1) T₁ T₃

theorem ParallelFlipReach.mono {P : Finset Point2D} {hP : InGeneralPosition P}
    {k₁ k₂ : ℕ} {T₁ T₂ : Triangulation P} (hle : k₁ ≤ k₂)
    (h : ParallelFlipReach hP k₁ T₁ T₂) : ParallelFlipReach hP k₂ T₁ T₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => simpa using h
  | succ d ih =>
    rw [← Nat.add_assoc]
    exact ParallelFlipReach.step (parallelFlipStep_refl hP T₁) (ih (Nat.le_add_right k₁ d))

theorem ParallelFlipReach.trans {P : Finset Point2D} {hP : InGeneralPosition P}
    {k₁ k₂ : ℕ} {T₁ T₂ T₃ : Triangulation P}
    (h1 : ParallelFlipReach hP k₁ T₁ T₂) (h2 : ParallelFlipReach hP k₂ T₂ T₃) :
    ParallelFlipReach hP (k₁ + k₂) T₁ T₃ := by
  induction h1 with
  | refl _ => simpa using h2
  | step hstep _ ih =>
    rw [Nat.succ_add]
    exact ParallelFlipReach.step hstep (ih h2)

theorem ParallelFlipReach.symm {P : Finset Point2D} {hP : InGeneralPosition P}
    {k : ℕ} {T₁ T₂ : Triangulation P} (h : ParallelFlipReach hP k T₁ T₂) :
    ParallelFlipReach hP k T₂ T₁ := by
  induction h with
  | refl T => exact ParallelFlipReach.refl T
  | step hstep _ ih =>
    have h1 : ParallelFlipReach hP 1 _ _ :=
      ParallelFlipReach.step (parallelFlipStep_symm hP hstep) (ParallelFlipReach.refl _)
    simpa [Nat.add_comm] using ih.trans h1

/-- Parallel flip distance `pflipDist hP T₁ T₂ : ℕ∞` between two triangulations of `P`:
minimum parallel flip rounds needed to transform `T₁` into `T₂` (`⊤` if unreachable). -/
noncomputable def pflipDist {P : Finset Point2D} (hP : InGeneralPosition P)
    (T₁ T₂ : Triangulation P) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ k : ℕ, n = (k : ℕ∞) ∧ ParallelFlipReach hP k T₁ T₂}

theorem pflipDist_le_iff {P : Finset Point2D} {hP : InGeneralPosition P}
    {T₁ T₂ : Triangulation P} {k : ℕ} :
    pflipDist hP T₁ T₂ ≤ k ↔ ParallelFlipReach hP k T₁ T₂ := by
  constructor
  · intro hle
    by_cases hne : {n : ℕ∞ | ∃ m : ℕ, n = (m : ℕ∞) ∧ ParallelFlipReach hP m T₁ T₂}.Nonempty
    · obtain ⟨m, hm, hreach⟩ := csInf_mem hne
      have hmk : (m : ℕ∞) ≤ k := hm ▸ hle
      exact hreach.mono (Nat.cast_le.mp hmk)
    · rw [pflipDist, Set.not_nonempty_iff_eq_empty.mp hne, sInf_empty] at hle
      exact absurd hle (by simp)
  · intro hreach
    exact sInf_le ⟨k, rfl, hreach⟩

theorem pflipDist_self {P : Finset Point2D} (hP : InGeneralPosition P) (T : Triangulation P) :
    pflipDist hP T T = 0 :=
  le_antisymm (pflipDist_le_iff.mpr (ParallelFlipReach.refl T)) bot_le

theorem pflipDist_symm {P : Finset Point2D} (hP : InGeneralPosition P)
    (T₁ T₂ : Triangulation P) : pflipDist hP T₁ T₂ = pflipDist hP T₂ T₁ := by
  simp only [pflipDist]
  congr 1; ext n; simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨k, hk, hr⟩ ↦ ⟨k, hk, hr.symm⟩, fun ⟨k, hk, hr⟩ ↦ ⟨k, hk, hr.symm⟩⟩

/-- **Triangle inequality** for parallel flip distance (`main.tex:378`). -/
theorem pflipDist_triangle {P : Finset Point2D} (hP : InGeneralPosition P)
    (T₁ T₂ T₃ : Triangulation P) :
    pflipDist hP T₁ T₃ ≤ pflipDist hP T₁ T₂ + pflipDist hP T₂ T₃ := by
  cases h12 : pflipDist hP T₁ T₂ with
  | top => simp
  | coe k₁ =>
    cases h23 : pflipDist hP T₂ T₃ with
    | top => simp
    | coe k₂ =>
      have hr1 := pflipDist_le_iff.mp (le_of_eq h12)
      have hr2 := pflipDist_le_iff.mp (le_of_eq h23)
      exact_mod_cast pflipDist_le_iff.mpr (hr1.trans hr2)

end Papers.arxiv_2603_22456
