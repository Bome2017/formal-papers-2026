module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Marie Favreau, Yan Gerard, Pascal
   Lafourcade, Léo Robert, "Lozenge Tiling by Computing Distances", arXiv:2603.02476,
   https://arxiv.org/abs/2603.02476. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_02476.ThurstonBoundary
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Computing the Lower and Upper Extremal Dicuts (`Step 1` of Advancing Surface)

This module formalizes Step 1 of the Advancing Surface Algorithm (Section 5.3,
`main.tex:1025-1049`) for a finite simply connected region $R$:

- checking whether the boundary cycles of $\partial R$ are balanced via `bellmanFordTimed` on
  `boundaryAdjList R` (in time $O(|\partial R|^2) \subseteq O(|\partial R| \cdot |R|)$);
- computing the upper dicut height $h_{\max}$ and detecting any boundary shortcut via
  $2|\partial R|$ relaxation rounds on $G^+_R$;
- computing the lower dicut height $h_{\min}$ via $2|\partial R|$ relaxation rounds on
  $(G^+_R)^{\mathrm{rev}}$;
- certifying `computeExtremalHeights_isSome_iff` (returns `some E` iff `Tiling(R, ∅, ∅)` is
  feasible) and `computeExtremalHeights_time_bound` ($\le 72 |\partial R| \cdot |R^2|$).

## Main definitions

- `Papers.arxiv_2603_02476.BoundaryVert`, `Papers.arxiv_2603_02476.boundaryAdjList`:
  weighted boundary graph $\partial R$ (out-degree $\le 6$).
- `Papers.arxiv_2603_02476.posAdjList`, `Papers.arxiv_2603_02476.revPosAdjList`:
  positive and reversed-positive adjacency lists on $R^0$ (out-degree $\le 3$).
- `Papers.arxiv_2603_02476.computeExtremalHeights`: timed $O(|\partial R| \cdot |R|)$
  computation of `ExtremalHeights R`.

## Main results

- `Papers.arxiv_2603_02476.computeExtremalHeights_isSome_iff`: exact feasibility equivalence
  with `Nonempty (TilingSolution R ∅ ∅)`.
- `Papers.arxiv_2603_02476.computeExtremalHeights_time_bound`: running time
  $\le 72 |\partial R| \cdot |R^2|$.
-/

public section

namespace Papers.arxiv_2603_02476

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.BellmanFord

/-- Boundary vertex subtype `V(∂R)`. -/
abbrev BoundaryVert (R : Region) : Type := {v : TriVertex // v ∈ R.boundaryVertices}

/-- Adjacency list of the boundary graph `∂R` with weights `+1` forward and `-1` backward
(out-degree `≤ 6`). -/
noncomputable def boundaryAdjList (R : Region) (u : BoundaryVert R) :
    List (BoundaryVert R × ℤ) := by
  classical
  let dirs : List Dir := [.e1, .e2, .e3]
  let fwd : List (BoundaryVert R × ℤ) :=
    dirs.filterMap fun d =>
      let e : PosEdge := ⟨u.1, d⟩
      if he : e ∈ R.boundaryEdges then some (⟨e.tgt, ⟨e, he, Or.inr rfl⟩⟩, 1) else none
  let bwd : List (BoundaryVert R × ℤ) :=
    dirs.filterMap fun d =>
      let e : PosEdge := ⟨u.1.stepBack d, d⟩
      if he : e ∈ R.boundaryEdges then some (⟨e.src, ⟨e, he, Or.inl rfl⟩⟩, -1) else none
  exact fwd ++ bwd

theorem boundaryAdjList_length_le (R : Region) (u : BoundaryVert R) :
    (boundaryAdjList R u).length ≤ 6 := by
  classical
  unfold boundaryAdjList
  simp only [List.length_append]
  calc _ ≤ ([.e1, .e2, .e3] : List Dir).length + ([.e1, .e2, .e3] : List Dir).length :=
        Nat.add_le_add (List.length_filterMap_le _ _) (List.length_filterMap_le _ _)
    _ = 6 := rfl

/-- Adjacency list of the positive graph `G⁺_R` on `RegionVert R` (weight `+1`,
out-degree `≤ 3`). -/
noncomputable def posAdjList (R : Region) (u : RegionVert R) : List (RegionVert R × ℤ) := by
  classical
  exact ([.e1, .e2, .e3] : List Dir).filterMap fun d =>
    let e : PosEdge := ⟨u.1, d⟩
    if he : e ∈ R.edges then some (⟨e.tgt, R.tgt_mem_vertices_of_mem_edges he⟩, 1) else none

/-- Adjacency list of the reversed positive graph `(G⁺_R)^rev` on `RegionVert R` (weight `+1`,
out-degree `≤ 3`). -/
noncomputable def revPosAdjList (R : Region) (u : RegionVert R) : List (RegionVert R × ℤ) := by
  classical
  exact ([.e1, .e2, .e3] : List Dir).filterMap fun d =>
    let e : PosEdge := ⟨u.1.stepBack d, d⟩
    if he : e ∈ R.edges then some (⟨e.src, R.src_mem_vertices_of_mem_edges he⟩, 1) else none

theorem posAdjList_length_le (R : Region) (u : RegionVert R) : (posAdjList R u).length ≤ 3 := by
  classical
  unfold posAdjList
  exact le_trans (List.length_filterMap_le _ _) (by simp)

theorem revPosAdjList_length_le (R : Region) (u : RegionVert R) :
    (revPosAdjList R u).length ≤ 3 := by
  classical
  unfold revPosAdjList
  exact le_trans (List.length_filterMap_le _ _) (by simp)

private theorem mem_boundaryAdjList_iff {R : Region} {u v : BoundaryVert R} {w : ℤ} :
    (v, w) ∈ boundaryAdjList R u ↔
      (∃ e ∈ R.boundaryEdges, u.1 = e.src ∧ v.1 = e.tgt ∧ w = 1) ∨
      (∃ e ∈ R.boundaryEdges, u.1 = e.tgt ∧ v.1 = e.src ∧ w = -1) := by
  classical
  have hdirs : ∀ d : Dir, d ∈ ([.e1, .e2, .e3] : List Dir) := fun d => by cases d <;> simp
  unfold boundaryAdjList
  simp only [List.mem_append, List.mem_filterMap, hdirs, true_and]
  constructor
  · rintro (⟨d, hd⟩ | ⟨d, hd⟩)
    · split_ifs at hd with he
      · injection hd with hp
        exact Or.inl ⟨⟨u.1, d⟩, he, rfl, (congrArg (fun p => p.1.1) hp).symm,
          (congrArg Prod.snd hp).symm⟩
    · split_ifs at hd with he
      · injection hd with hp
        exact Or.inr ⟨⟨u.1.stepBack d, d⟩, he, by simp [PosEdge.tgt_eq_step],
          (congrArg (fun p => p.1.1) hp).symm, (congrArg Prod.snd hp).symm⟩
  · rintro (⟨e, he, hu, hv, rfl⟩ | ⟨e, he, hu, hv, rfl⟩)
    · left; refine ⟨e.dir, ?_⟩
      have he' : PosEdge.mk u.1 e.dir = e := PosEdge.ext hu rfl
      split_ifs with h'
      · congr 1; exact Prod.ext (Subtype.ext (by simpa [he'] using hv.symm)) rfl
      · exact absurd (he' ▸ he) h'
    · right; refine ⟨e.dir, ?_⟩
      have hsrc : u.1.stepBack e.dir = e.src := by
        rw [hu, PosEdge.tgt_eq_step, TriVertex.stepBack_step]
      have he' : PosEdge.mk (u.1.stepBack e.dir) e.dir = e := PosEdge.ext hsrc rfl
      split_ifs with h'
      · congr 1; exact Prod.ext (Subtype.ext (hsrc.trans hv.symm)) rfl
      · exact absurd (he' ▸ he) h'

private theorem mem_posAdjList_iff {R : Region} {u v : RegionVert R} {w : ℤ} :
    (v, w) ∈ posAdjList R u ↔ ∃ e ∈ R.edges, u.1 = e.src ∧ v.1 = e.tgt ∧ w = 1 := by
  classical
  have hdirs : ∀ d : Dir, d ∈ ([.e1, .e2, .e3] : List Dir) := fun d => by cases d <;> simp
  unfold posAdjList
  simp only [List.mem_filterMap, hdirs, true_and]
  constructor
  · rintro ⟨d, hd⟩
    split_ifs at hd with he
    · injection hd with hp
      exact ⟨⟨u.1, d⟩, he, rfl, (congrArg (fun p => p.1.1) hp).symm, (congrArg Prod.snd hp).symm⟩
  · rintro ⟨e, he, hu, hv, rfl⟩
    refine ⟨e.dir, ?_⟩
    have he' : PosEdge.mk u.1 e.dir = e := PosEdge.ext hu rfl
    split_ifs with h'
    · congr 1; exact Prod.ext (Subtype.ext (by simpa [he'] using hv.symm)) rfl
    · exact absurd (he' ▸ he) h'

private theorem mem_revPosAdjList_iff {R : Region} {u v : RegionVert R} {w : ℤ} :
    (v, w) ∈ revPosAdjList R u ↔ ∃ e ∈ R.edges, u.1 = e.tgt ∧ v.1 = e.src ∧ w = 1 := by
  classical
  have hdirs : ∀ d : Dir, d ∈ ([.e1, .e2, .e3] : List Dir) := fun d => by cases d <;> simp
  unfold revPosAdjList
  simp only [List.mem_filterMap, hdirs, true_and]
  constructor
  · rintro ⟨d, hd⟩
    split_ifs at hd with he
    · injection hd with hp
      exact ⟨⟨u.1.stepBack d, d⟩, he, by simp [PosEdge.tgt_eq_step],
        (congrArg (fun p => p.1.1) hp).symm, (congrArg Prod.snd hp).symm⟩
  · rintro ⟨e, he, hu, hv, rfl⟩
    refine ⟨e.dir, ?_⟩
    have hsrc : u.1.stepBack e.dir = e.src := by
      rw [hu, PosEdge.tgt_eq_step, TriVertex.stepBack_step]
    have he' : PosEdge.mk (u.1.stepBack e.dir) e.dir = e := PosEdge.ext hsrc rfl
    split_ifs with h'
    · congr 1; exact Prod.ext (Subtype.ext (hsrc.trans hv.symm)) rfl
    · exact absurd (he' ▸ he) h'

private theorem walk_length_comp {V : Type*} {adj : V → List (V × ℤ)} {a b c : V}
    (p : Walk adj a b) (q : Walk adj b c) :
    (Quiver.Path.comp p q).length = p.length + q.length :=
  Quiver.Path.length_comp p q

private theorem posWalkOfPosAdjWalk {R : Region} {u v : RegionVert R}
    (p : Walk (posAdjList R) u v) :
    ∃ q : PosRegionWalk R u.1 v.1, (q.length : ℤ) = walkWeight p ∧ q.length = p.length := by
  induction p using Walk.induction with
  | nil => exact ⟨.nil u.1, by simp, rfl⟩
  | @snoc b c w p hw ih =>
    obtain ⟨q, hqw, hql⟩ := ih
    obtain ⟨e, he, hb, hc, rfl⟩ := mem_posAdjList_iff.mp hw
    refine ⟨q.append (.cons e he hb.symm hc.symm (.nil c.1)), ?_, ?_⟩
    · simp only [PosRegionWalk.length_append, PosRegionWalk.length_nil, PosRegionWalk.length_cons,
      walkWeight_snoc, Nat.cast_add, Nat.cast_one, hqw]
      omega
    · rw [show Quiver.Path.length (p.snoc hw) = p.length + 1 from rfl]
      simp [hql]

private theorem posAdjWalkOfPosWalk {R : Region} {u v : TriVertex} (p : PosRegionWalk R u v)
    (hu : u ∈ R.vertices) (hv : v ∈ R.vertices) :
    ∃ q : Walk (posAdjList R) ⟨u, hu⟩ ⟨v, hv⟩,
      walkWeight q = (p.length : ℤ) ∧ q.length = p.length := by
  induction p with
  | nil u => exact ⟨.nil, by simp, rfl⟩
  | @cons a b c e he h1 h2 p ih =>
    have hb : b ∈ R.vertices := h2 ▸ R.tgt_mem_vertices_of_mem_edges he
    obtain ⟨q, hqw, hql⟩ := ih hb hv
    have hadj : (⟨b, hb⟩, (1 : ℤ)) ∈ posAdjList R ⟨a, hu⟩ :=
      mem_posAdjList_iff.mpr ⟨e, he, h1.symm, h2.symm, rfl⟩
    let step : Walk (posAdjList R) ⟨a, hu⟩ ⟨b, hb⟩ := Walk.snoc Quiver.Path.nil hadj
    refine ⟨Quiver.Path.comp step q, ?_, ?_⟩
    · rw [walkWeight_comp, hqw]; simp [step]; omega
    · rw [walk_length_comp, hql, show step.length = 1 from rfl]
      simp; omega

private theorem posWalkOfRevPosAdjWalk {R : Region} {u v : RegionVert R}
    (p : Walk (revPosAdjList R) u v) :
    ∃ q : PosRegionWalk R v.1 u.1, (q.length : ℤ) = walkWeight p ∧ q.length = p.length := by
  induction p using Walk.induction with
  | nil => exact ⟨.nil u.1, by simp, rfl⟩
  | @snoc b c w p hw ih =>
    obtain ⟨q, hqw, hql⟩ := ih
    obtain ⟨e, he, hb, hc, rfl⟩ := mem_revPosAdjList_iff.mp hw
    refine ⟨.cons e he hc.symm hb.symm q, ?_, ?_⟩
    · simp only [PosRegionWalk.length_cons, walkWeight_snoc, Nat.cast_add,
      Nat.cast_one, hqw]
    · rw [show Quiver.Path.length (p.snoc hw) = p.length + 1 from rfl]
      simp [hql]

private theorem revPosAdjWalkOfPosWalk {R : Region} {u v : TriVertex} (p : PosRegionWalk R u v)
    (hu : u ∈ R.vertices) (hv : v ∈ R.vertices) :
    ∃ q : Walk (revPosAdjList R) ⟨v, hv⟩ ⟨u, hu⟩,
      walkWeight q = (p.length : ℤ) ∧ q.length = p.length := by
  induction p with
  | nil u => exact ⟨.nil, by simp, rfl⟩
  | @cons a b c e he h1 h2 p ih =>
    have hb : b ∈ R.vertices := h2 ▸ R.tgt_mem_vertices_of_mem_edges he
    obtain ⟨q, hqw, hql⟩ := ih hb hv
    have hadj : (⟨a, hu⟩, (1 : ℤ)) ∈ revPosAdjList R ⟨b, hb⟩ :=
      mem_revPosAdjList_iff.mpr ⟨e, he, h2.symm, h1.symm, rfl⟩
    refine ⟨q.snoc hadj, ?_, ?_⟩
    · rw [walkWeight_snoc, hqw]; simp
    · rw [show Quiver.Path.length (q.snoc hadj) = q.length + 1 from rfl, hql]; rfl

private theorem boundaryWalkOfAdjWalk {R : Region} {u v : BoundaryVert R}
    (p : Walk (boundaryAdjList R) u v) :
    ∃ q : BoundaryWalk R u.1 v.1, q.weight = walkWeight p := by
  induction p using Walk.induction with
  | nil => exact ⟨.nil u.1, by simp⟩
  | @snoc b c w p hw ih =>
    obtain ⟨q, hq⟩ := ih
    rcases mem_boundaryAdjList_iff.mp hw with ⟨e, he, hb, hc, rfl⟩ | ⟨e, he, hb, hc, rfl⟩
    · refine ⟨q.append (.fwd e he hb.symm hc.symm (.nil c.1)), ?_⟩
      simp [walkWeight_snoc, hq]
    · refine ⟨q.append (.bwd e he hb.symm hc.symm (.nil c.1)), ?_⟩
      simp [walkWeight_snoc, hq]

private theorem adjWalkOfBoundaryWalk {R : Region} {u v : TriVertex} (p : BoundaryWalk R u v)
    (hu : u ∈ R.boundaryVertices) (hv : v ∈ R.boundaryVertices) :
    ∃ q : Walk (boundaryAdjList R) ⟨u, hu⟩ ⟨v, hv⟩, walkWeight q = p.weight := by
  induction p with
  | nil u => exact ⟨.nil, by simp⟩
  | @fwd a b c e he h1 h2 p ih =>
    have hb : b ∈ R.boundaryVertices := ⟨e, he, Or.inr h2.symm⟩
    obtain ⟨q, hq⟩ := ih hb hv
    have hadj : (⟨b, hb⟩, (1 : ℤ)) ∈ boundaryAdjList R ⟨a, hu⟩ :=
      mem_boundaryAdjList_iff.mpr (Or.inl ⟨e, he, h1.symm, h2.symm, rfl⟩)
    refine ⟨Quiver.Path.comp (Walk.snoc Quiver.Path.nil hadj) q, ?_⟩
    rw [walkWeight_comp, hq]; simp
  | @bwd a b c e he h1 h2 p ih =>
    have hb : b ∈ R.boundaryVertices := ⟨e, he, Or.inl h2.symm⟩
    obtain ⟨q, hq⟩ := ih hb hv
    have hadj : (⟨b, hb⟩, (-1 : ℤ)) ∈ boundaryAdjList R ⟨a, hu⟩ :=
      mem_boundaryAdjList_iff.mpr (Or.inr ⟨e, he, h1.symm, h2.symm, rfl⟩)
    refine ⟨Quiver.Path.comp (Walk.snoc Quiver.Path.nil hadj) q, ?_⟩
    rw [walkWeight_comp, hq]; simp

/-- **Step 1 of the Advancing Surface Algorithm (`main.tex:1025-1049`)**:
for any finite simply connected region `R`, checks boundary cycle balance via Bellman–Ford on
`∂R`, runs `2 |∂R|` positive relaxation rounds on `G⁺_R` to detect boundary shortcuts and compute
`hMax`, and runs `2 |∂R|` relaxation rounds on `(G⁺_R)^rev` to compute `hMin`. -/
noncomputable def computeExtremalHeights {R : Region} (hfin : R.IsFinite)
    (hR : R.IsSimplyConnected) : TimeM ℕ (Option (ExtremalHeights R)) := by
  classical
  let bFin : Finset PosEdge := (R.boundaryEdges_finite_of_isFinite hfin).toFinset
  let bvFin : Finset TriVertex := (R.boundaryVertices_finite_of_isFinite hfin).toFinset
  let vFin : Finset TriVertex := (Region.vertices_finite_of_isFinite hfin).toFinset
  let bvs : List (BoundaryVert R) :=
    bvFin.attach.toList.map fun x => ⟨x.1, (Set.Finite.mem_toFinset _).mp x.2⟩
  let vs : List (RegionVert R) :=
    vFin.attach.toList.map fun x => ⟨x.1, (Set.Finite.mem_toFinset _).mp x.2⟩
  let b₀_ex := boundaryVertices_nonempty_of_isFinite hfin hR.nonempty
  let b₀ : BoundaryVert R := ⟨b₀_ex.some, b₀_ex.some_mem⟩
  let rounds : ℕ := 2 * bFin.card
  exact bellmanFordTimed (boundaryAdjList R) bvs b₀ >>= fun bRes =>
    match bRes with
    | none => pure none
    | some db =>
      let hB : TriVertex → ℤ := fun v =>
        if hv : v ∈ R.boundaryVertices then b₀.1.baseHeight + (db ⟨v, hv⟩).untopD 0 else 0
      let initMax : RegionVert R → WithTop ℤ := fun v =>
        if v.1 ∈ R.boundaryVertices then (hB v.1 : WithTop ℤ) else ⊤
      let initMin : RegionVert R → WithTop ℤ := fun v =>
        if v.1 ∈ R.boundaryVertices then ((-(hB v.1) : ℤ) : WithTop ℤ) else ⊤
      iterateRoundTimed (posAdjList R) vs rounds initMax >>= fun dMax =>
        TimeM.tick bvs.length >>= fun _ =>
          let ok : Bool := bvs.all fun b =>
            decide (dMax ⟨b.1, R.boundaryVertices_subset_vertices b.2⟩ = (hB b.1 : WithTop ℤ))
          if !ok then
            pure none
          else
            iterateRoundTimed (revPosAdjList R) vs rounds initMin >>= fun dMin =>
              let hMax : TriVertex → ℤ := fun v =>
                if hv : v ∈ R.vertices then (dMax ⟨v, hv⟩).untopD 0 else 0
              let hMin : TriVertex → ℤ := fun v =>
                if hv : v ∈ R.vertices then -((dMin ⟨v, hv⟩).untopD 0) else 0
              if hE :
                  (∀ v ∈ R.vertices, hMin v ≡ v.baseHeight [ZMOD 3]) ∧
                  (∀ v ∈ R.vertices, hMax v ≡ v.baseHeight [ZMOD 3]) ∧
                  IsDCSolution R ∅ ∅ hMin ∧
                  IsDCSolution R ∅ ∅ hMax ∧
                  (∀ v ∈ R.vertices, hMin v ≤ hMax v) ∧
                  (∀ b ∈ R.boundaryVertices, hMin b = hMax b) ∧
                  (∀ v ∈ R.vertices, hMax v - hMin v ≤ 3 * (bFin.card : ℤ)) ∧
                  (∀ h : TriVertex → ℤ, IsDCSolution R ∅ ∅ h →
                    (∀ b ∈ R.boundaryVertices, h b = hMin b) →
                    ∀ v ∈ R.vertices, hMin v ≤ h v ∧ h v ≤ hMax v) then
                pure (some ⟨hMin, hMax, bFin.card, hE.1, hE.2.1, hE.2.2.1, hE.2.2.2.1,
                  hE.2.2.2.2.1, hE.2.2.2.2.2.1, hE.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2⟩)
              else
                pure none

/-- **Correctness of Step 1 (`computeExtremalHeights`, `main.tex:1025-1049`)**:
`computeExtremalHeights` returns `some E` if and only if the unconstrained tiling instance
`Tiling(R, ∅, ∅)` admits a solution. -/
theorem computeExtremalHeights_isSome_iff {R : Region} (hfin : R.IsFinite)
    (hR : R.IsSimplyConnected) :
    (computeExtremalHeights hfin hR).ret.isSome ↔ Nonempty (TilingSolution R ∅ ∅) := by
  classical
  let bFin : Finset PosEdge := (R.boundaryEdges_finite_of_isFinite hfin).toFinset
  let bvFin : Finset TriVertex := (R.boundaryVertices_finite_of_isFinite hfin).toFinset
  let vFin : Finset TriVertex := (Region.vertices_finite_of_isFinite hfin).toFinset
  let bvs : List (BoundaryVert R) :=
    bvFin.attach.toList.map fun x => ⟨x.1, (Set.Finite.mem_toFinset _).mp x.2⟩
  let vs : List (RegionVert R) :=
    vFin.attach.toList.map fun x => ⟨x.1, (Set.Finite.mem_toFinset _).mp x.2⟩
  let b₀_ex := boundaryVertices_nonempty_of_isFinite hfin hR.nonempty
  let b₀ : BoundaryVert R := ⟨b₀_ex.some, b₀_ex.some_mem⟩
  let rounds : ℕ := 2 * bFin.card
  have hbvs : ∀ b : BoundaryVert R, b ∈ bvs := by
    intro ⟨b, hb⟩
    simp only [bvs, List.mem_map, Finset.mem_toList]
    exact ⟨⟨b, (Set.Finite.mem_toFinset _).mpr hb⟩, Finset.mem_attach _ _, rfl⟩
  have hvs : ∀ v : RegionVert R, v ∈ vs := by
    intro ⟨v, hv⟩
    simp only [vs, List.mem_map, Finset.mem_toList]
    exact ⟨⟨v, (Set.Finite.mem_toFinset _).mpr hv⟩, Finset.mem_attach _ _, rfl⟩
  unfold computeExtremalHeights
  simp only [TimeM.ret_bind, bellmanFordTimed_ret]
  cases hbf : bellmanFord (boundaryAdjList R) bvs b₀ with
  | none =>
    simp only [TimeM.ret_pure, Option.isSome_none, Bool.false_eq_true, false_iff]
    rw [tilable_iff_no_neg_cycle hR (Set.empty_subset _) (Set.empty_subset _), not_not]
    obtain ⟨v, -, c, hc⟩ := (bellmanFord_eq_none_iff hbvs).mp hbf
    obtain ⟨bw, hbw⟩ := boundaryWalkOfAdjWalk c
    obtain ⟨dc, hdc⟩ := bw.toDCWalk (X₁ := ∅) (X₂ := ∅)
    exact ⟨v.1, dc, R.boundaryVertices_subset_vertices v.2, by omega⟩
  | some db =>
    have hdb_fin : ∀ b : BoundaryVert R, ∃ bw : BoundaryWalk R b₀.1 b.1,
        db b = (bw.weight : WithTop ℤ) := by
      intro b
      have hsd := isShortestDist_of_bellmanFord_eq_some hbvs hbf b
      obtain ⟨bw0⟩ := boundary_connected_of_isSimplyConnected hfin hR b₀.1 b₀.2 b.1 b.2
      obtain ⟨q0, _⟩ := adjWalkOfBoundaryWalk bw0 b₀.2 b.2
      have hle := hsd.2 (Or.inr ⟨q0, rfl⟩)
      dsimp only at hle
      have hne_top : db b ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hle
      rcases hsd.1 with htop | ⟨q, hq⟩
      · exact absurd htop hne_top
      · obtain ⟨bw, hbw⟩ := boundaryWalkOfAdjWalk q
        dsimp only at hq
        exact ⟨bw, by rw [← hq, hbw]⟩
    let hB : TriVertex → ℤ := fun v =>
      if hv : v ∈ R.boundaryVertices then b₀.1.baseHeight + (db ⟨v, hv⟩).untopD 0 else 0
    have hhB_edge : ∀ e ∈ R.boundaryEdges, hB e.tgt - hB e.src = 1 := by
      intro e he
      have hs : e.src ∈ R.boundaryVertices := ⟨e, he, Or.inl rfl⟩
      have ht : e.tgt ∈ R.boundaryVertices := ⟨e, he, Or.inr rfl⟩
      obtain ⟨bws, hbws⟩ := hdb_fin ⟨e.src, hs⟩
      obtain ⟨bwt, hbwt⟩ := hdb_fin ⟨e.tgt, ht⟩
      have hsd_s := isShortestDist_of_bellmanFord_eq_some hbvs hbf ⟨e.src, hs⟩
      have hsd_t := isShortestDist_of_bellmanFord_eq_some hbvs hbf ⟨e.tgt, ht⟩
      obtain ⟨qs, hqs⟩ := adjWalkOfBoundaryWalk bws b₀.2 hs
      obtain ⟨qt, hqt⟩ := adjWalkOfBoundaryWalk bwt b₀.2 ht
      have hf : (⟨e.tgt, ht⟩, (1 : ℤ)) ∈ boundaryAdjList R ⟨e.src, hs⟩ :=
        mem_boundaryAdjList_iff.mpr (Or.inl ⟨e, he, rfl, rfl, rfl⟩)
      have hb : (⟨e.src, hs⟩, (-1 : ℤ)) ∈ boundaryAdjList R ⟨e.tgt, ht⟩ :=
        mem_boundaryAdjList_iff.mpr (Or.inr ⟨e, he, rfl, rfl, rfl⟩)
      have h1 := hsd_t.2 (Or.inr ⟨qs.snoc hf, rfl⟩)
      have h2 := hsd_s.2 (Or.inr ⟨qt.snoc hb, rfl⟩)
      dsimp only at h1 h2
      rw [hbwt, walkWeight_snoc, hqs, WithTop.coe_le_coe] at h1
      rw [hbws, walkWeight_snoc, hqt, WithTop.coe_le_coe] at h2
      have hhs : hB e.src = b₀.1.baseHeight + bws.weight := by simp [hB, hs, hbws]
      have hht : hB e.tgt = b₀.1.baseHeight + bwt.weight := by simp [hB, ht, hbwt]
      omega
    have hhB_mod : ∀ b ∈ R.boundaryVertices, hB b ≡ b.baseHeight [ZMOD 3] := by
      intro b hb
      obtain ⟨bw, hbw⟩ := hdb_fin ⟨b, hb⟩
      have hhb : hB b = b₀.1.baseHeight + bw.weight := by simp [hB, hb, hbw]
      obtain ⟨dc, hdc⟩ := bw.toDCWalk (X₁ := ∅) (X₂ := ∅)
      have hm := dc.weight_modEq
      dsimp only at hm
      rw [Int.modEq_iff_dvd] at hm ⊢
      obtain ⟨k, hk⟩ := hm
      exact ⟨k, by omega⟩
    have hhB_diff_lt : ∀ b₁ ∈ R.boundaryVertices, ∀ b₂ ∈ R.boundaryVertices,
        |hB b₂ - hB b₁| < (bFin.card : ℤ) := by
      intro b₁ hb₁ b₂ hb₂
      obtain ⟨bw, hbw_len⟩ := exists_short_boundaryWalk hfin hR hb₁ hb₂
      rw [bw.diff_of_boundary_height hhB_edge]
      have habs := bw.weight_abs_le_length
      dsimp only [bFin]
      omega
    let initMax : RegionVert R → WithTop ℤ := fun v =>
      if v.1 ∈ R.boundaryVertices then (hB v.1 : WithTop ℤ) else ⊤
    let initMin : RegionVert R → WithTop ℤ := fun v =>
      if v.1 ∈ R.boundaryVertices then ((-(hB v.1) : ℤ) : WithTop ℤ) else ⊤
    set dMax := (round (posAdjList R) vs)^[rounds] initMax
    set dMin := (round (revPosAdjList R) vs)^[rounds] initMin
    have hret_max : (iterateRoundTimed (posAdjList R) vs rounds initMax).ret = dMax :=
      (iterateRoundTimed_ret_and_time _ _ _ _).1
    have hret_min : (iterateRoundTimed (revPosAdjList R) vs rounds initMin).ret = dMin :=
      (iterateRoundTimed_ret_and_time _ _ _ _).1
    set ok : Bool := bvs.all fun b =>
      decide (dMax ⟨b.1, R.boundaryVertices_subset_vertices b.2⟩ = (hB b.1 : WithTop ℤ))
    have hok_iff : ok = true ↔ Nonempty (TilingSolution R ∅ ∅) := by
      rw [← not_iff_not]
      rw [not_tilable_iff_exists_boundary_shortcut hfin hR hhB_edge]
      simp only [ok, List.all_eq_true, not_forall, decide_eq_true_eq]
      constructor
      · rintro ⟨b, _, hne⟩
        have hle : dMax ⟨b.1, R.boundaryVertices_subset_vertices b.2⟩ ≤ (hB b.1 : WithTop ℤ) := by
          have := iterate_round_le (adj := posAdjList R) (vs := vs) rounds initMax
            ⟨b.1, R.boundaryVertices_subset_vertices b.2⟩
          simpa [dMax, initMax, b.2] using this
        have hlt : dMax ⟨b.1, R.boundaryVertices_subset_vertices b.2⟩ < (hB b.1 : WithTop ℤ) :=
          lt_of_le_of_ne hle hne
        have hne_top : dMax ⟨b.1, R.boundaryVertices_subset_vertices b.2⟩ ≠ ⊤ :=
          ne_top_of_lt hlt
        obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.mp hne_top
        obtain ⟨u, a, hu_init, q, hq⟩ :=
          exists_source_walk_of_iterate_round_eq initMax rounds hx.symm
        have hu_b : u.1 ∈ R.boundaryVertices := by
          by_contra hnb; simp [initMax, hnb] at hu_init
        have ha_eq : a = hB u.1 := by
          simp only [initMax, hu_b, ↓reduceIte, WithTop.coe_inj] at hu_init
          exact hu_init.symm
        obtain ⟨p, hpw, _⟩ := posWalkOfPosAdjWalk q
        rw [← hx, WithTop.coe_lt_coe] at hlt
        exact ⟨u.1, hu_b, b.1, b.2, p, by omega⟩
      · rintro ⟨b₁, hb₁, b₂, hb₂, p, hlt⟩
        have hplen : p.length ≤ rounds := by
          have hd := hhB_diff_lt b₁ hb₁ b₂ hb₂
          rw [abs_lt] at hd
          omega
        obtain ⟨q, hqw, hql⟩ := posAdjWalkOfPosWalk p
          (R.boundaryVertices_subset_vertices hb₁) (R.boundaryVertices_subset_vertices hb₂)
        have hle : dMax ⟨b₂, R.boundaryVertices_subset_vertices hb₂⟩ ≤
            initMax ⟨b₁, R.boundaryVertices_subset_vertices hb₁⟩ + walkWeight q :=
          iterate_round_le_add_walkWeight hvs initMax q rounds (hql ▸ hplen)
        simp only [initMax, hb₁, ↓reduceIte, hqw] at hle
        refine ⟨⟨b₂, hb₂⟩, hbvs ⟨b₂, hb₂⟩, fun heq => ?_⟩
        dsimp only at heq
        rw [heq, ← WithTop.coe_add, WithTop.coe_le_coe] at hle
        omega
    simp only [TimeM.ret_bind]
    have hret_max' : (iterateRoundTimed (posAdjList R) vs rounds initMax).ret = dMax := hret_max
    dsimp only [bFin, bvFin, vFin, bvs, vs, b₀_ex, b₀, rounds, initMax, hB] at hret_max'
    rw [hret_max']
    change (TimeM.ret (if !ok then pure none else _)).isSome = true ↔ _
    cases hok_val : ok with
    | false =>
      simp only [Bool.not_false, ↓reduceIte, TimeM.ret_pure, Option.isSome_none,
        Bool.false_eq_true, false_iff]
      intro hne; exact absurd (hok_iff.mpr hne) (by simp [hok_val])
    | true =>
      have htil : Nonempty (TilingSolution R ∅ ∅) := hok_iff.mp hok_val
      have hno_short : ∀ b₁ ∈ R.boundaryVertices, ∀ b₂ ∈ R.boundaryVertices,
          ∀ p : PosRegionWalk R b₁ b₂, hB b₂ - hB b₁ ≤ (p.length : ℤ) := by
        intro b₁ hb₁ b₂ hb₂ p
        by_contra hlt
        exact ((not_tilable_iff_exists_boundary_shortcut hfin hR hhB_edge).mpr
          ⟨b₁, hb₁, b₂, hb₂, p, by omega⟩) htil
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind]
      have hret_min' : (iterateRoundTimed (revPosAdjList R) vs rounds initMin).ret = dMin :=
        hret_min
      dsimp only [bFin, bvFin, vFin, bvs, vs, b₀_ex, b₀, rounds, initMin, hB] at hret_min'
      rw [hret_min']
      let hMax : TriVertex → ℤ := fun v =>
        if hv : v ∈ R.vertices then (dMax ⟨v, hv⟩).untopD 0 else 0
      let hMin : TriVertex → ℤ := fun v =>
        if hv : v ∈ R.vertices then -((dMin ⟨v, hv⟩).untopD 0) else 0
      have hdMax_fin : ∀ (v : TriVertex) (hv : v ∈ R.vertices),
          ∃ b ∈ R.boundaryVertices, ∃ p : PosRegionWalk R b v,
            dMax ⟨v, hv⟩ = ((hB b + p.length : ℤ) : WithTop ℤ) := by
        intro v hv
        obtain ⟨bL, hbL, bR, hbR, pL, pR, hray⟩ := exists_horizontal_rays_to_boundary hfin hR hv
        obtain ⟨q, hqw, hql⟩ :=
          posAdjWalkOfPosWalk pL (R.boundaryVertices_subset_vertices hbL) hv
        have hqle : q.length ≤ rounds := by dsimp only [rounds, bFin]; omega
        have hle : dMax ⟨v, hv⟩ ≤ initMax ⟨bL, R.boundaryVertices_subset_vertices hbL⟩ +
            walkWeight q :=
          iterate_round_le_add_walkWeight hvs initMax q rounds hqle
        simp only [initMax, hbL, ↓reduceIte, hqw, ← WithTop.coe_add] at hle
        have hne_top : dMax ⟨v, hv⟩ ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hle
        obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.mp hne_top
        obtain ⟨u, a, hu_init, qw, hqw'⟩ :=
          exists_source_walk_of_iterate_round_eq initMax rounds hx.symm
        have hu_b : u.1 ∈ R.boundaryVertices := by
          by_contra hnb; simp [initMax, hnb] at hu_init
        have ha_eq : a = hB u.1 := by
          simp only [initMax, hu_b, ↓reduceIte, WithTop.coe_inj] at hu_init
          exact hu_init.symm
        obtain ⟨pw, hpw, _⟩ := posWalkOfPosAdjWalk qw
        exact ⟨u.1, hu_b, pw, by rw [← hx, ← hqw', ha_eq, hpw]⟩
      have hdMin_fin : ∀ (v : TriVertex) (hv : v ∈ R.vertices),
          ∃ b ∈ R.boundaryVertices, ∃ p : PosRegionWalk R v b,
            dMin ⟨v, hv⟩ = ((-hB b + p.length : ℤ) : WithTop ℤ) := by
        intro v hv
        obtain ⟨bL, hbL, bR, hbR, pL, pR, hray⟩ := exists_horizontal_rays_to_boundary hfin hR hv
        obtain ⟨q, hqw, hql⟩ :=
          revPosAdjWalkOfPosWalk pR hv (R.boundaryVertices_subset_vertices hbR)
        have hqle : q.length ≤ rounds := by dsimp only [rounds, bFin]; omega
        have hle : dMin ⟨v, hv⟩ ≤ initMin ⟨bR, R.boundaryVertices_subset_vertices hbR⟩ +
            walkWeight q :=
          iterate_round_le_add_walkWeight hvs initMin q rounds hqle
        simp only [initMin, hbR, ↓reduceIte, hqw, ← WithTop.coe_add] at hle
        have hne_top : dMin ⟨v, hv⟩ ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hle
        obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.mp hne_top
        obtain ⟨u, a, hu_init, qw, hqw'⟩ :=
          exists_source_walk_of_iterate_round_eq initMin rounds hx.symm
        have hu_b : u.1 ∈ R.boundaryVertices := by
          by_contra hnb; simp [initMin, hnb] at hu_init
        have ha_eq : a = -hB u.1 := by
          simp only [initMin, hu_b, ↓reduceIte, WithTop.coe_inj] at hu_init
          exact hu_init.symm
        obtain ⟨pw, hpw, _⟩ := posWalkOfRevPosAdjWalk qw
        exact ⟨u.1, hu_b, pw, by rw [← hx, ← hqw', ha_eq, hpw]⟩
      have hhMax_opt : ∀ v ∈ R.vertices, ∀ b ∈ R.boundaryVertices, ∀ p : PosRegionWalk R b v,
          hMax v ≤ hB b + p.length := by
        intro v hv b hb p
        by_cases hshort : p.length ≤ rounds
        · obtain ⟨q, hqw, hql⟩ := posAdjWalkOfPosWalk p (R.boundaryVertices_subset_vertices hb) hv
          have hle : dMax ⟨v, hv⟩ ≤ initMax ⟨b, R.boundaryVertices_subset_vertices hb⟩ +
              walkWeight q :=
            iterate_round_le_add_walkWeight hvs initMax q rounds (hql ▸ hshort)
          obtain ⟨b', _, p', hd⟩ := hdMax_fin v hv
          rw [hd] at hle
          simp only [initMax, hb, ↓reduceIte, hqw, ← WithTop.coe_add, WithTop.coe_le_coe] at hle
          have hval : hMax v = hB b' + p'.length := by
            simp only [hMax, hv, hd, ↓reduceDIte, WithTop.untopD_coe]
          omega
        · -- Horizontal ray already gives `hMax v ≤ hB bL + m₀ < hB b + p.length`
          obtain ⟨bL, hbL, bR, hbR, pL, pR, hray⟩ := exists_horizontal_rays_to_boundary hfin hR hv
          obtain ⟨q, hqw, hql⟩ :=
            posAdjWalkOfPosWalk pL (R.boundaryVertices_subset_vertices hbL) hv
          have hqle : q.length ≤ rounds := by dsimp only [rounds, bFin]; omega
          have hle : dMax ⟨v, hv⟩ ≤ initMax ⟨bL, R.boundaryVertices_subset_vertices hbL⟩ +
              walkWeight q :=
            iterate_round_le_add_walkWeight hvs initMax q rounds hqle
          obtain ⟨b', _, p', hd⟩ := hdMax_fin v hv
          rw [hd] at hle
          simp only [initMax, hbL, ↓reduceIte, hqw, ← WithTop.coe_add, WithTop.coe_le_coe] at hle
          have hval : hMax v = hB b' + p'.length := by
            simp only [hMax, hv, hd, ↓reduceDIte, WithTop.untopD_coe]
          have hbd := hhB_diff_lt b hb bL hbL
          rw [abs_lt] at hbd
          dsimp only [rounds, bFin] at hshort hbd
          omega
      have hhMin_opt : ∀ v ∈ R.vertices, ∀ b ∈ R.boundaryVertices, ∀ p : PosRegionWalk R v b,
          hB b - p.length ≤ hMin v := by
        intro v hv b hb p
        by_cases hshort : p.length ≤ rounds
        · obtain ⟨q, hqw, hql⟩ :=
            revPosAdjWalkOfPosWalk p hv (R.boundaryVertices_subset_vertices hb)
          have hle : dMin ⟨v, hv⟩ ≤ initMin ⟨b, R.boundaryVertices_subset_vertices hb⟩ +
              walkWeight q :=
            iterate_round_le_add_walkWeight hvs initMin q rounds (hql ▸ hshort)
          obtain ⟨b', _, p', hd⟩ := hdMin_fin v hv
          rw [hd] at hle
          simp only [initMin, hb, ↓reduceIte, hqw, ← WithTop.coe_add, WithTop.coe_le_coe] at hle
          have hval : hMin v = hB b' - p'.length := by
            simp only [hMin, hv, hd, ↓reduceDIte, WithTop.untopD_coe]; omega
          omega
        · obtain ⟨bL, hbL, bR, hbR, pL, pR, hray⟩ := exists_horizontal_rays_to_boundary hfin hR hv
          obtain ⟨q, hqw, hql⟩ :=
            revPosAdjWalkOfPosWalk pR hv (R.boundaryVertices_subset_vertices hbR)
          have hqle : q.length ≤ rounds := by dsimp only [rounds, bFin]; omega
          have hle : dMin ⟨v, hv⟩ ≤ initMin ⟨bR, R.boundaryVertices_subset_vertices hbR⟩ +
              walkWeight q :=
            iterate_round_le_add_walkWeight hvs initMin q rounds hqle
          obtain ⟨b', _, p', hd⟩ := hdMin_fin v hv
          rw [hd] at hle
          simp only [initMin, hbR, ↓reduceIte, hqw, ← WithTop.coe_add, WithTop.coe_le_coe] at hle
          have hval : hMin v = hB b' - p'.length := by
            simp only [hMin, hv, hd, ↓reduceDIte, WithTop.untopD_coe]; omega
          have hbd := hhB_diff_lt bR hbR b hb
          rw [abs_lt] at hbd
          dsimp only [rounds, bFin] at hshort hbd
          omega
      have hhMax_b : ∀ b ∈ R.boundaryVertices, hMax b = hB b := by
        intro b hb
        have hmem_ok := List.all_eq_true.mp hok_val ⟨b, hb⟩ (hbvs ⟨b, hb⟩)
        rw [decide_eq_true_eq] at hmem_ok
        simp only [hMax, R.boundaryVertices_subset_vertices hb, ↓reduceDIte, hmem_ok,
          WithTop.untopD_coe]
      have hhMin_b : ∀ b ∈ R.boundaryVertices, hMin b = hB b := by
        intro b hb
        have hbR := R.boundaryVertices_subset_vertices hb
        have h1 : hB b ≤ hMin b := by
          simpa using hhMin_opt b hbR b hb (.nil b)
        obtain ⟨b', hb', p', hd⟩ := hdMin_fin b hbR
        have hval : hMin b = hB b' - p'.length := by
          simp only [hMin, hbR, hd, ↓reduceDIte, WithTop.untopD_coe]; omega
        have hns := hno_short b hb b' hb' p'
        omega
      have hE :
          (∀ v ∈ R.vertices, hMin v ≡ v.baseHeight [ZMOD 3]) ∧
          (∀ v ∈ R.vertices, hMax v ≡ v.baseHeight [ZMOD 3]) ∧
          IsDCSolution R ∅ ∅ hMin ∧
          IsDCSolution R ∅ ∅ hMax ∧
          (∀ v ∈ R.vertices, hMin v ≤ hMax v) ∧
          (∀ b ∈ R.boundaryVertices, hMin b = hMax b) ∧
          (∀ v ∈ R.vertices, hMax v - hMin v ≤ 3 * (bFin.card : ℤ)) ∧
          (∀ h : TriVertex → ℤ, IsDCSolution R ∅ ∅ h →
            (∀ b ∈ R.boundaryVertices, h b = hMin b) →
            ∀ v ∈ R.vertices, hMin v ≤ h v ∧ h v ≤ hMax v) := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro v hv
          obtain ⟨b, hb, p, hd⟩ := hdMin_fin v hv
          have hval : hMin v = hB b - p.length := by
            simp only [hMin, hv, hd, ↓reduceDIte, WithTop.untopD_coe]; omega
          have hm1 := hhB_mod b hb
          have hm2 := p.length_modEq
          rw [Int.modEq_iff_dvd] at hm1 hm2 ⊢
          obtain ⟨k1, hk1⟩ := hm1; obtain ⟨k2, hk2⟩ := hm2
          exact ⟨k1 - k2, by omega⟩
        · intro v hv
          obtain ⟨b, hb, p, hd⟩ := hdMax_fin v hv
          have hval : hMax v = hB b + p.length := by
            simp only [hMax, hv, hd, ↓reduceDIte, WithTop.untopD_coe]
          have hm1 := hhB_mod b hb
          have hm2 := p.length_modEq
          rw [Int.modEq_iff_dvd] at hm1 hm2 ⊢
          obtain ⟨k1, hk1⟩ := hm1; obtain ⟨k2, hk2⟩ := hm2
          exact ⟨k1 + k2, by omega⟩
        · intro u v w he
          rcases he with ⟨e, heR, rfl, rfl, rfl⟩ | ⟨e, heX, heR, rfl, rfl, rfl⟩ | ⟨_, he2, _, _, _⟩
          · have hs := R.src_mem_vertices_of_mem_edges heR
            have ht := R.tgt_mem_vertices_of_mem_edges heR
            obtain ⟨b, hb, pt, hd⟩ := hdMin_fin e.tgt ht
            have hvt : hMin e.tgt = hB b - pt.length := by
              simp only [hMin, ht, hd, ↓reduceDIte, WithTop.untopD_coe]; omega
            have hle := hhMin_opt e.src hs b hb (.cons e heR rfl rfl pt)
            simp only [PosRegionWalk.length_cons, Nat.cast_add,
              Nat.cast_one] at hle
            omega
          · have hb_e : e ∈ R.boundaryEdges := by
              rcases heX with (hb | h1) | h2
              · exact hb
              · exact False.elim h1
              · exact False.elim h2
            rw [hhMin_b e.src ⟨e, hb_e, Or.inl rfl⟩, hhMin_b e.tgt ⟨e, hb_e, Or.inr rfl⟩]
            have := hhB_edge e hb_e; omega
          · exact False.elim he2
        · intro u v w he
          rcases he with ⟨e, heR, rfl, rfl, rfl⟩ | ⟨e, heX, heR, rfl, rfl, rfl⟩ | ⟨_, he2, _, _, _⟩
          · have hs := R.src_mem_vertices_of_mem_edges heR
            have ht := R.tgt_mem_vertices_of_mem_edges heR
            obtain ⟨b, hb, ps, hd⟩ := hdMax_fin e.src hs
            have hvs' : hMax e.src = hB b + ps.length := by
              simp only [hMax, hs, hd, ↓reduceDIte, WithTop.untopD_coe]
            have hle := hhMax_opt e.tgt ht b hb (ps.append (.cons e heR rfl rfl (.nil _)))
            simp only [PosRegionWalk.length_append, PosRegionWalk.length_nil,
              PosRegionWalk.length_cons, Nat.cast_add, Nat.cast_one] at hle
            omega
          · have hb_e : e ∈ R.boundaryEdges := by
              rcases heX with (hb | h1) | h2
              · exact hb
              · exact False.elim h1
              · exact False.elim h2
            rw [hhMax_b e.src ⟨e, hb_e, Or.inl rfl⟩, hhMax_b e.tgt ⟨e, hb_e, Or.inr rfl⟩]
            have := hhB_edge e hb_e; omega
          · exact False.elim he2
        · intro v hv
          obtain ⟨b1, hb1, p1, hd1⟩ := hdMax_fin v hv
          obtain ⟨b2, hb2, p2, hd2⟩ := hdMin_fin v hv
          have h1 : hMax v = hB b1 + p1.length := by
            simp only [hMax, hv, hd1, ↓reduceDIte, WithTop.untopD_coe]
          have h2 : hMin v = hB b2 - p2.length := by
            simp only [hMin, hv, hd2, ↓reduceDIte, WithTop.untopD_coe]; omega
          have hns := hno_short b1 hb1 b2 hb2 (p1.append p2)
          simp only [PosRegionWalk.length_append, Nat.cast_add] at hns
          omega
        · intro b hb; rw [hhMin_b b hb, hhMax_b b hb]
        · intro v hv
          obtain ⟨bL, hbL, bR, hbR, pL, pR, hray⟩ := exists_horizontal_rays_to_boundary hfin hR hv
          have h1 := hhMax_opt v hv bL hbL pL
          have h2 := hhMin_opt v hv bR hbR pR
          have hbd := hhB_diff_lt bR hbR bL hbL
          rw [abs_lt] at hbd
          dsimp only [bFin] at hbd ⊢
          omega
        · intro h hdc hagree v hv
          obtain ⟨b1, hb1, p1, hd1⟩ := hdMax_fin v hv
          obtain ⟨b2, hb2, p2, hd2⟩ := hdMin_fin v hv
          have h1 : hMax v = hB b1 + p1.length := by
            simp only [hMax, hv, hd1, ↓reduceDIte, WithTop.untopD_coe]
          have h2 : hMin v = hB b2 - p2.length := by
            simp only [hMin, hv, hd2, ↓reduceDIte, WithTop.untopD_coe]; omega
          have hle1 := p1.height_diff_le_length hdc
          have hle2 := p2.height_diff_le_length hdc
          have ha1 : h b1 = hB b1 := (hagree b1 hb1).trans (hhMin_b b1 hb1)
          have ha2 : h b2 = hB b2 := (hagree b2 hb2).trans (hhMin_b b2 hb2)
          omega
      dsimp only [hMin, hMax, bFin] at hE
      split_ifs
      simp only [TimeM.ret_pure, Option.isSome_some, true_iff]
      exact htil

/-- **Time Complexity of Step 1 (`computeExtremalHeights`, `O(|∂R| · |R|)`)**:
for any finite simply connected region `R`, `computeExtremalHeights` runs in at most
`72 * |∂R| * |R²|` operations. -/
theorem computeExtremalHeights_time_bound {R : Region} (hfin : R.IsFinite)
    (hR : R.IsSimplyConnected) :
    (computeExtremalHeights hfin hR).time ≤
      72 * (R.boundaryEdges_finite_of_isFinite hfin).toFinset.card * hfin.toFinset.card := by
  classical
  let bFin : Finset PosEdge := (R.boundaryEdges_finite_of_isFinite hfin).toFinset
  let bvFin : Finset TriVertex := (R.boundaryVertices_finite_of_isFinite hfin).toFinset
  let vFin : Finset TriVertex := (Region.vertices_finite_of_isFinite hfin).toFinset
  let bvs : List (BoundaryVert R) :=
    bvFin.attach.toList.map fun x => ⟨x.1, (Set.Finite.mem_toFinset _).mp x.2⟩
  let vs : List (RegionVert R) :=
    vFin.attach.toList.map fun x => ⟨x.1, (Set.Finite.mem_toFinset _).mp x.2⟩
  let b₀_ex := boundaryVertices_nonempty_of_isFinite hfin hR.nonempty
  let b₀ : BoundaryVert R := ⟨b₀_ex.some, b₀_ex.some_mem⟩
  let rounds : ℕ := 2 * bFin.card
  have hbvs_len : bvs.length = bvFin.card := by simp [bvs, Finset.length_toList]
  have hvs_len : vs.length = vFin.card := by simp [vs, Finset.length_toList]
  have hbvs_ne : bvs ≠ [] := by
    intro hemp
    have h0 : bvFin.card = 0 := by rw [← hbvs_len, hemp]; rfl
    have hmem : b₀.1 ∈ bvFin := (Set.Finite.mem_toFinset _).mpr b₀.2
    exact absurd (Finset.card_eq_zero.mp h0 ▸ hmem) (Finset.notMem_empty _)
  have hbv_le_b : bvs.length ≤ bFin.card := by
    rw [hbvs_len]; exact card_boundaryVertices_le_card_boundaryEdges hfin
  have hb_le_t : bFin.card ≤ 3 * hfin.toFinset.card :=
    card_boundaryEdges_le_three_mul_triangles hfin
  have hv_le_t : vs.length ≤ 3 * hfin.toFinset.card := by
    rw [hvs_len]; exact card_vertices_le_three_mul_triangles hfin
  have ht_pos : 1 ≤ hfin.toFinset.card := by
    obtain ⟨t, ht⟩ := hR.nonempty
    exact Finset.one_le_card.mpr ⟨t, (Set.Finite.mem_toFinset _).mpr ht⟩
  have hbf_time : (bellmanFordTimed (boundaryAdjList R) bvs b₀).time ≤
      21 * bFin.card * hfin.toFinset.card := by
    rw [bellmanFordTimed_time _ bvs b₀ hbvs_ne]
    have hpass := passCost_le_of_deg_le (boundaryAdjList R) bvs 6
      (fun u _ => boundaryAdjList_length_le R u)
    calc bvs.length * passCost (boundaryAdjList R) bvs
        ≤ bvs.length * (7 * bvs.length) := Nat.mul_le_mul_left _ hpass
      _ = 7 * (bvs.length * bvs.length) := by ring
      _ ≤ 7 * (bFin.card * (3 * hfin.toFinset.card)) :=
          Nat.mul_le_mul_left 7 (Nat.mul_le_mul hbv_le_b (le_trans hbv_le_b hb_le_t))
      _ = 21 * bFin.card * hfin.toFinset.card := by ring
  have hpos_time : ∀ init, (iterateRoundTimed (posAdjList R) vs rounds init).time ≤
      24 * bFin.card * hfin.toFinset.card := by
    intro init
    rw [(iterateRoundTimed_ret_and_time _ _ _ _).2]
    have hpass := passCost_le_of_deg_le (posAdjList R) vs 3 (fun u _ => posAdjList_length_le R u)
    calc rounds * passCost (posAdjList R) vs
        ≤ (2 * bFin.card) * (4 * vs.length) := Nat.mul_le_mul_left _ hpass
      _ ≤ (2 * bFin.card) * (4 * (3 * hfin.toFinset.card)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hv_le_t)
      _ = 24 * bFin.card * hfin.toFinset.card := by ring
  have hrev_time : ∀ init, (iterateRoundTimed (revPosAdjList R) vs rounds init).time ≤
      24 * bFin.card * hfin.toFinset.card := by
    intro init
    rw [(iterateRoundTimed_ret_and_time _ _ _ _).2]
    have hpass := passCost_le_of_deg_le (revPosAdjList R) vs 3
      (fun u _ => revPosAdjList_length_le R u)
    calc rounds * passCost (revPosAdjList R) vs
        ≤ (2 * bFin.card) * (4 * vs.length) := Nat.mul_le_mul_left _ hpass
      _ ≤ (2 * bFin.card) * (4 * (3 * hfin.toFinset.card)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hv_le_t)
      _ = 24 * bFin.card * hfin.toFinset.card := by ring
  have hchk_le : bvs.length ≤ bFin.card * hfin.toFinset.card :=
    le_trans hbv_le_b (Nat.le_mul_of_pos_right _ ht_pos)
  unfold computeExtremalHeights
  dsimp only
  simp only [TimeM.time_bind]
  change (bellmanFordTimed (boundaryAdjList R) bvs b₀).time + _ ≤ _
  cases hres : (bellmanFordTimed (boundaryAdjList R) bvs b₀).ret with
  | none =>
    simp only [TimeM.time_pure, add_zero]
    exact le_trans hbf_time (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
  | some db =>
    simp only [TimeM.time_bind, TimeM.time_tick]
    have h1 := hpos_time (fun v : RegionVert R =>
      if v.1 ∈ R.boundaryVertices then
        ((if hv : v.1 ∈ R.boundaryVertices then
            b₀.1.baseHeight + (db ⟨v.1, hv⟩).untopD 0 else 0 : ℤ) : WithTop ℤ)
      else ⊤)
    have h2 := hrev_time (fun v : RegionVert R =>
      if v.1 ∈ R.boundaryVertices then
        ((-(if hv : v.1 ∈ R.boundaryVertices then
            b₀.1.baseHeight + (db ⟨v.1, hv⟩).untopD 0 else 0) : ℤ) : WithTop ℤ)
      else ⊤)
    have hmul : ∀ c : ℕ, c * bFin.card * hfin.toFinset.card =
        c * (bFin.card * hfin.toFinset.card) := fun c => Nat.mul_assoc c _ _
    rw [hmul 21] at hbf_time
    rw [hmul 24] at h1 h2
    rw [Nat.mul_assoc 72]
    dsimp only [bFin, bvFin, vFin, bvs, vs, b₀_ex, b₀, rounds] at hbf_time h1 h2 hchk_le ⊢
    split_ifs
    · simp only [TimeM.time_pure, add_zero]; omega
    · simp only [TimeM.time_bind]
      split_ifs <;> simp only [TimeM.time_pure, add_zero] <;> omega

/-- Whenever `computeExtremalHeights` returns `some E`, its gap bound equals `|∂R|`. -/
theorem computeExtremalHeights_gapBound {R : Region} (hfin : R.IsFinite)
    (hR : R.IsSimplyConnected) {E : ExtremalHeights R}
    (h : (computeExtremalHeights hfin hR).ret = some E) :
    E.gapBound = (R.boundaryEdges_finite_of_isFinite hfin).toFinset.card := by
  classical
  let bFin : Finset PosEdge := (R.boundaryEdges_finite_of_isFinite hfin).toFinset
  let bvFin : Finset TriVertex := (R.boundaryVertices_finite_of_isFinite hfin).toFinset
  let bvs : List (BoundaryVert R) :=
    bvFin.attach.toList.map fun x => ⟨x.1, (Set.Finite.mem_toFinset _).mp x.2⟩
  let b₀_ex := boundaryVertices_nonempty_of_isFinite hfin hR.nonempty
  let b₀ : BoundaryVert R := ⟨b₀_ex.some, b₀_ex.some_mem⟩
  unfold computeExtremalHeights at h
  dsimp only at h
  simp only [TimeM.ret_bind] at h
  change (match (bellmanFordTimed (boundaryAdjList R) bvs b₀).ret with
    | none => (pure none : TimeM ℕ (Option (ExtremalHeights R)))
    | some _ => _).ret = some E at h
  cases hbf : (bellmanFordTimed (boundaryAdjList R) bvs b₀).ret with
  | none => simp [hbf] at h
  | some db =>
    simp only [hbf, TimeM.ret_bind] at h
    split_ifs at h with hok
    · simp only [TimeM.ret_pure, reduceCtorEq] at h
    · simp only [TimeM.ret_bind] at h
      split_ifs at h with hE
      · simp only [TimeM.ret_pure, Option.some.injEq] at h
        rw [← h]
      · simp only [TimeM.ret_pure, reduceCtorEq] at h

end Papers.arxiv_2603_02476
