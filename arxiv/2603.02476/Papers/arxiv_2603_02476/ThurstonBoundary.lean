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

public import Papers.arxiv_2603_02476.BoundaryConnectedness
public import Papers.arxiv_2603_02476.BellmanFordTiling
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-!
# Thurston's Algorithm Revisited, Boundary Shortcuts, and Extremal Dicuts

This module formalizes Section 5.2 and the first step of Section 5.3 of *Lozenge Tiling by
Computing Distances* (`arXiv:2603.02476`, `main.tex:984-1049`):

- boundary cardinality bounds (`|V(∂R)| ≤ |∂R| ≤ 3 |R²|`) and boundary nonemptiness for finite
  nonempty regions;
- Thurston's boundary-balance condition and **Shortcut Characterization**
  (`not_tilable_iff_exists_boundary_shortcut`, `main.tex:996-1003`): a balanced finite simply
  connected region $R$ fails to be tilable iff there is an interior positive path between two
  boundary vertices strictly shorter than their boundary height difference;
- horizontal-ray bounds (`exists_horizontal_rays_to_boundary`): every vertex $v \in R^0$ lies on
  a horizontal segment between two boundary vertices of total length $< |\partial R|$, yielding
  the vertical gap bound $h_{\max}(v) - h_{\min}(v) \le 2|\partial R|$ (`main.tex:1069-1070`)
  and shortest-path length bound $< 2|\partial R|$;
- `ExtremalHeights R`: the lower and upper dicut height functions $(h_{\min}, h_{\max})$ of
  $\mathcal{H}_R^{\emptyset,\emptyset}$, together with `dicut_sandwich` showing that every dicut
  of $\mathcal{H}_R^{X_1, X_2}$ shifts to lie between them (`main.tex:1035-1045`).

## Main definitions

- `Papers.arxiv_2603_02476.PosRegionWalk`: directed positive-edge walks in $G^+_R$.
- `Papers.arxiv_2603_02476.BoundaryCyclesBalanced`: zero total weight around boundary cycles.
- `Papers.arxiv_2603_02476.ExtremalHeights`: lower and upper dicut heights $(h_{\min}, h_{\max})$
  of $\mathcal{H}_R^{\emptyset,\emptyset}$.

## Main results

- `Papers.arxiv_2603_02476.card_boundaryVertices_le_card_boundaryEdges`: $|V(\partial R)| \le
  |\partial R|$.
- `Papers.arxiv_2603_02476.not_tilable_iff_exists_boundary_shortcut`: Thurston's boundary
  shortcut theorem (`main.tex:996-1003`).
- `Papers.arxiv_2603_02476.ExtremalHeights.dicut_sandwich`: every dicut of
  $\mathcal{H}_R^{X_1, X_2}$ translates between the lower and upper cuts (`main.tex:1035-1045`).
-/

public section

namespace Papers.arxiv_2603_02476

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.BellmanFord

/-! ### Boundary nonemptiness, vertex-degree fan, and cardinality bounds -/

/-- Every finite nonempty region `R` has at least one boundary edge. -/
theorem boundaryEdges_nonempty_of_isFinite {R : Region} (hfin : R.IsFinite)
    (hne : R.triangles.Nonempty) : R.boundaryEdges.Nonempty := by
  let Tfin := hfin.toFinset
  have hne_fin : Tfin.Nonempty := by
    obtain ⟨t, ht⟩ := hne
    exact ⟨t, (Set.Finite.mem_toFinset hfin).mpr ht⟩
  obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image Tfin (fun t => t.base.a + t.base.b) hne_fin
  have htR : t ∈ R.triangles := (Set.Finite.mem_toFinset hfin).mp ht
  rcases t with ⟨⟨a, b⟩, o⟩
  cases o
  · refine ⟨⟨⟨a + 1, b⟩, .e2⟩, Or.inl ?_, ?_⟩
    · simpa using htR
    · intro hint
      have hdn : TriFace.mk ⟨a + 1, b⟩ .down ∈ Tfin :=
        (Set.Finite.mem_toFinset hfin).mpr (by simpa using hint.2)
      have hle := hmax _ hdn
      dsimp only at hle
      omega
  · refine ⟨⟨⟨a, b + 1⟩, .e1⟩, Or.inr ?_, ?_⟩
    · simpa using htR
    · intro hint
      have hup : TriFace.mk ⟨a, b + 1⟩ .up ∈ Tfin :=
        (Set.Finite.mem_toFinset hfin).mpr (by simpa using hint.1)
      have hle := hmax _ hup
      dsimp only at hle
      omega

theorem boundaryVertices_nonempty_of_isFinite {R : Region} (hfin : R.IsFinite)
    (hne : R.triangles.Nonempty) : R.boundaryVertices.Nonempty := by
  obtain ⟨e, he⟩ := boundaryEdges_nonempty_of_isFinite hfin hne
  exact ⟨e.src, e, he, Or.inl rfl⟩

/-- Bound `|∂R| ≤ 3 * |R²|` for any finite region `R`. -/
theorem card_boundaryEdges_le_three_mul_triangles {R : Region} (hfin : R.IsFinite) :
    (R.boundaryEdges_finite_of_isFinite hfin).toFinset.card ≤ 3 * hfin.toFinset.card := by
  have hsub : (R.boundaryEdges_finite_of_isFinite hfin).toFinset ⊆
      hfin.toFinset.biUnion (fun t => t.edges) := by
    intro e he
    rw [Set.Finite.mem_toFinset] at he
    rcases he.1 with hu | hd
    · refine Finset.mem_biUnion.mpr ⟨e.upTriangle, (Set.Finite.mem_toFinset hfin).mpr hu, ?_⟩
      cases hd_dir : e.dir <;>
        simp [TriFace.edges_eq_finset, ← hd_dir, TriFace.upTriangle_edge]
    · refine Finset.mem_biUnion.mpr ⟨e.downTriangle, (Set.Finite.mem_toFinset hfin).mpr hd, ?_⟩
      cases hd_dir : e.dir <;>
        simp [TriFace.edges_eq_finset, ← hd_dir, TriFace.downTriangle_edge]
  calc (R.boundaryEdges_finite_of_isFinite hfin).toFinset.card
      ≤ (hfin.toFinset.biUnion (fun t => t.edges)).card := Finset.card_le_card hsub
    _ ≤ ∑ t ∈ hfin.toFinset, t.edges.card := Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ hfin.toFinset, 3 := by
        refine Finset.sum_le_sum fun t _ => ?_
        simp only [TriFace.edges_eq_finset]
        exact le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
    _ = 3 * hfin.toFinset.card := by simp [Nat.mul_comm]

/-- Counter-clockwise head vertex of a boundary edge `e ∈ ∂R`: `e.tgt` if `e.upTriangle ∈ R²`,
and `e.src` otherwise. -/
private noncomputable def ccwBoundaryHead (R : Region) (e : PosEdge) : TriVertex :=
  by classical exact if e.upTriangle ∈ R.triangles then e.tgt else e.src

/-- The 6-triangle fan lemma around a vertex `v`: if one incident triangle lies in `R²` and
another incident triangle lies outside `R²`, then `v` is the `ccwBoundaryHead` of some
boundary edge `e ∈ ∂R`. -/
private theorem exists_ccwBoundaryHead_eq {R : Region} {v : TriVertex}
    (hin : ∃ t ∈ R.triangles, v ∈ t.vertices)
    (hout : ∃ t ∉ R.triangles, v ∈ t.vertices) :
    ∃ e ∈ R.boundaryEdges, ccwBoundaryHead R e = v := by
  classical
  rcases v with ⟨a, b⟩
  let T : Fin 6 → TriFace := fun i =>
    match i.val with
    | 0 => ⟨⟨a, b⟩, .up⟩
    | 1 => ⟨⟨a, b⟩, .down⟩
    | 2 => ⟨⟨a - 1, b⟩, .up⟩
    | 3 => ⟨⟨a - 1, b - 1⟩, .down⟩
    | 4 => ⟨⟨a - 1, b - 1⟩, .up⟩
    | _ => ⟨⟨a, b - 1⟩, .down⟩
  have hfan : ∀ t : TriFace, TriVertex.mk a b ∈ t.vertices → ∃ i : Fin 6, t = T i := by
    rintro ⟨⟨ta, tb⟩, o⟩ hv
    cases o <;>
      simp only [TriFace.vertices_up, TriFace.vertices_down, TriVertex.step_e1, TriVertex.step_e2,
        Finset.mem_insert, Finset.mem_singleton, TriVertex.mk.injEq] at hv
    · rcases hv with ⟨rfl, rfl⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨0, rfl⟩
      · exact ⟨2, by change TriFace.mk ⟨ta, tb⟩ .up = ⟨⟨a - 1, b⟩, .up⟩; ext <;> dsimp <;> omega⟩
      · exact ⟨4, by
          change TriFace.mk ⟨ta, tb⟩ .up = ⟨⟨a - 1, b - 1⟩, .up⟩; ext <;> dsimp <;> omega⟩
    · rcases hv with ⟨rfl, rfl⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨1, rfl⟩
      · exact ⟨5, by
          change TriFace.mk ⟨ta, tb⟩ .down = ⟨⟨a, b - 1⟩, .down⟩; ext <;> dsimp <;> omega⟩
      · exact ⟨3, by
          change TriFace.mk ⟨ta, tb⟩ .down = ⟨⟨a - 1, b - 1⟩, .down⟩; ext <;> dsimp <;> omega⟩
  obtain ⟨t1, ht1, hv1⟩ := hin
  obtain ⟨t2, ht2, hv2⟩ := hout
  obtain ⟨i1, rfl⟩ := hfan t1 hv1
  obtain ⟨i2, rfl⟩ := hfan t2 hv2
  -- Some cyclic step `i → i + 1` must transition from `∈ R²` to `∉ R²`
  have htrans : ∃ i : Fin 6, T i ∈ R.triangles ∧ T (i + 1) ∉ R.triangles := by
    by_contra hall
    push Not at hall
    have hstep : ∀ k : ℕ, ∀ i : Fin 6, T i ∈ R.triangles →
        T (i + Fin.ofNat 6 k) ∈ R.triangles := by
      intro k
      induction k with
      | zero => intro i hi; simpa using hi
      | succ k ih =>
        intro i hi
        have h1 := hall (i + Fin.ofNat 6 k) (ih i hi)
        have heq : i + Fin.ofNat 6 k + 1 = i + Fin.ofNat 6 (k + 1) := by
          ext; simp [Fin.val_add, Nat.add_assoc]
        rwa [heq] at h1
    have hfin_eq : i1 + Fin.ofNat 6 (i2 - i1).val = i2 := by
      ext
      simp only [Fin.val_add, Fin.val_ofNat, Fin.val_sub]
      omega
    exact ht2 (hfin_eq ▸ hstep (i2 - i1).val i1 ht1)
  obtain ⟨⟨i, hi⟩, hi_in, hi_out⟩ := htrans
  have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases hi_cases with rfl | rfl | rfl | rfl | rfl | rfl
  · -- T 0 ∈ R, T 1 ∉ R: shared edge ⟨(a+1, b+1), .e3⟩
    refine ⟨⟨⟨a + 1, b + 1⟩, .e3⟩,
      ⟨Or.inl (by simpa [T, PosEdge.tgt_eq_step] using hi_in),
       fun h => hi_out (by simpa [T, PosEdge.tgt_eq_step] using h.2)⟩,
      ?_⟩
    have hup : (PosEdge.mk ⟨a + 1, b + 1⟩ .e3).upTriangle ∈ R.triangles := by
      simpa [T, PosEdge.tgt_eq_step] using hi_in
    simp only [ccwBoundaryHead, hup, ↓reduceIte]; simp
  · -- T 1 ∈ R, T 2 ∉ R: shared edge ⟨(a, b), .e2⟩
    refine ⟨⟨⟨a, b⟩, .e2⟩,
      ⟨Or.inr (by simpa [T] using hi_in),
       fun h => hi_out (by simpa [T] using h.1)⟩,
      ?_⟩
    have hnup : (PosEdge.mk ⟨a, b⟩ .e2).upTriangle ∉ R.triangles := by
      simpa [T] using hi_out
    simp only [ccwBoundaryHead, hnup, ↓reduceIte]
  · -- T 2 ∈ R, T 3 ∉ R: shared edge ⟨(a-1, b), .e1⟩
    refine ⟨⟨⟨a - 1, b⟩, .e1⟩,
      ⟨Or.inl (by simpa [T] using hi_in),
       fun h => hi_out (by simpa [T] using h.2)⟩,
      ?_⟩
    have hup : (PosEdge.mk ⟨a - 1, b⟩ .e1).upTriangle ∈ R.triangles := by
      simpa [T] using hi_in
    simp only [ccwBoundaryHead, hup, ↓reduceIte]; simp
  · -- T 3 ∈ R, T 4 ∉ R: shared edge ⟨(a, b), .e3⟩
    refine ⟨⟨⟨a, b⟩, .e3⟩,
      ⟨Or.inr (by simpa [T, PosEdge.tgt_eq_step] using hi_in),
       fun h => hi_out (by simpa [T, PosEdge.tgt_eq_step] using h.1)⟩,
      ?_⟩
    have hnup : (PosEdge.mk ⟨a, b⟩ .e3).upTriangle ∉ R.triangles := by
      simpa [T, PosEdge.tgt_eq_step] using hi_out
    simp only [ccwBoundaryHead, hnup, ↓reduceIte]
  · -- T 4 ∈ R, T 5 ∉ R: shared edge ⟨(a, b-1), .e2⟩
    refine ⟨⟨⟨a, b - 1⟩, .e2⟩,
      ⟨Or.inl (by simpa [T] using hi_in),
       fun h => hi_out (by simpa [T] using h.2)⟩,
      ?_⟩
    have hup : (PosEdge.mk ⟨a, b - 1⟩ .e2).upTriangle ∈ R.triangles := by
      simpa [T] using hi_in
    simp only [ccwBoundaryHead, hup, ↓reduceIte]; simp
  · -- T 5 ∈ R, T 0 ∉ R: shared edge ⟨(a, b), .e1⟩
    refine ⟨⟨⟨a, b⟩, .e1⟩,
      ⟨Or.inr (by simpa [T] using hi_in),
       fun h => hi_out (by simpa [T] using h.1)⟩,
      ?_⟩
    have hnup : (PosEdge.mk ⟨a, b⟩ .e1).upTriangle ∉ R.triangles := by
      simpa [T] using hi_out
    simp only [ccwBoundaryHead, hnup, ↓reduceIte]

/-- If `v ∈ R⁰` is incident to an edge `e ∉ R¹`, then `v ∈ V(∂R)`. -/
theorem mem_boundaryVertices_of_incident_not_mem_edges {R : Region} {v : TriVertex}
    (hv : v ∈ R.vertices) {e : PosEdge} (hinc : v = e.src ∨ v = e.tgt) (he : e ∉ R.edges) :
    v ∈ R.boundaryVertices := by
  have hup_out : e.upTriangle ∉ R.triangles := fun h => he (Or.inl h)
  have hvu : v ∈ e.upTriangle.vertices := by
    rw [TriFace.upTriangle_vertices]
    rcases hinc with rfl | rfl <;> simp
  obtain ⟨e', he', hhead⟩ := exists_ccwBoundaryHead_eq hv ⟨e.upTriangle, hup_out, hvu⟩
  refine ⟨e', he', ?_⟩
  classical
  simp only [ccwBoundaryHead] at hhead
  split_ifs at hhead
  · exact Or.inr hhead.symm
  · exact Or.inl hhead.symm

/-- For every finite region `R`, the number of boundary vertices is at most the number of
boundary edges: `|V(∂R)| ≤ |∂R|`. -/
theorem card_boundaryVertices_le_card_boundaryEdges {R : Region} (hfin : R.IsFinite) :
    (R.boundaryVertices_finite_of_isFinite hfin).toFinset.card ≤
      (R.boundaryEdges_finite_of_isFinite hfin).toFinset.card := by
  classical
  let Bfin := (R.boundaryEdges_finite_of_isFinite hfin).toFinset
  let BVfin := (R.boundaryVertices_finite_of_isFinite hfin).toFinset
  have hsub : BVfin ⊆ Bfin.image (ccwBoundaryHead R) := by
    intro v hv
    rw [Set.Finite.mem_toFinset] at hv
    obtain ⟨e₀, ⟨heR, hni⟩, hinc⟩ := hv
    have hin : ∃ t ∈ R.triangles, v ∈ t.vertices := by
      rcases hinc with rfl | rfl
      · exact R.src_mem_vertices_of_mem_edges heR
      · exact R.tgt_mem_vertices_of_mem_edges heR
    have hout : ∃ t ∉ R.triangles, v ∈ t.vertices := by
      rcases heR with hu | hd
      · refine ⟨e₀.downTriangle, fun hd => hni ⟨hu, hd⟩, ?_⟩
        rw [TriFace.downTriangle_vertices]
        rcases hinc with rfl | rfl <;> simp
      · refine ⟨e₀.upTriangle, fun hu => hni ⟨hu, hd⟩, ?_⟩
        rw [TriFace.upTriangle_vertices]
        rcases hinc with rfl | rfl <;> simp
    obtain ⟨e, he, hhead⟩ := exists_ccwBoundaryHead_eq hin hout
    exact Finset.mem_image.mpr ⟨e, (Set.Finite.mem_toFinset _).mpr he, hhead⟩
  exact le_trans (Finset.card_le_card hsub) Finset.card_image_le

/-! ### Boundary walks, boundary balance, and Thurston's Shortcut Theorem -/

namespace BoundaryWalk

/-- Number of edges traversed by a boundary walk. -/
@[expose] def length {R : Region} {u v : TriVertex} : BoundaryWalk R u v → ℕ
  | .nil _ => 0
  | .fwd _ _ _ _ p => p.length + 1
  | .bwd _ _ _ _ p => p.length + 1

/-- Net signed weight (`+1` along positive orientation, `-1` along negative orientation) of a
boundary walk. -/
@[expose] def weight {R : Region} {u v : TriVertex} : BoundaryWalk R u v → ℤ
  | .nil _ => 0
  | .fwd _ _ _ _ p => 1 + p.weight
  | .bwd _ _ _ _ p => -1 + p.weight

/-- Concatenation of two boundary walks. -/
@[expose] def append {R : Region} {u v w : TriVertex} :
    BoundaryWalk R u v → BoundaryWalk R v w → BoundaryWalk R u w
  | .nil _, q => q
  | .fwd e he h1 h2 p, q => .fwd e he h1 h2 (p.append q)
  | .bwd e he h1 h2 p, q => .bwd e he h1 h2 (p.append q)

/-- Reversal of a boundary walk. -/
@[expose] def reverse {R : Region} {u v : TriVertex} : BoundaryWalk R u v → BoundaryWalk R v u
  | .nil u => .nil u
  | .fwd e he h1 h2 p => p.reverse.append (.bwd e he h2 h1 (.nil _))
  | .bwd e he h1 h2 p => p.reverse.append (.fwd e he h2 h1 (.nil _))

/-- Vertex list visited by a boundary walk. -/
@[expose] def support {R : Region} {u v : TriVertex} : BoundaryWalk R u v → List TriVertex
  | .nil u => [u]
  | .fwd (u := u) _ _ _ _ p => u :: p.support
  | .bwd (u := u) _ _ _ _ p => u :: p.support

@[simp] theorem weight_append {R : Region} {u v w : TriVertex}
    (p : BoundaryWalk R u v) (q : BoundaryWalk R v w) :
    (p.append q).weight = p.weight + q.weight := by
  induction p with
  | nil _ => simp [append, weight]
  | fwd _ _ _ _ _ ih => simp only [append, weight, ih]; omega
  | bwd _ _ _ _ _ ih => simp only [append, weight, ih]; omega

@[simp] theorem weight_reverse {R : Region} {u v : TriVertex} (p : BoundaryWalk R u v) :
    p.reverse.weight = -p.weight := by
  induction p with
  | nil _ => simp [reverse, weight]
  | fwd _ _ _ _ _ ih => simp only [reverse, weight_append, weight, ih]; omega
  | bwd _ _ _ _ _ ih => simp only [reverse, weight_append, weight, ih]; omega

theorem length_support {R : Region} {u v : TriVertex} (p : BoundaryWalk R u v) :
    p.support.length = p.length + 1 := by
  induction p with
  | nil _ => rfl
  | fwd _ _ _ _ _ ih => simp [support, length, ih]
  | bwd _ _ _ _ _ ih => simp [support, length, ih]

theorem mem_support_boundaryVertices {R : Region} {u v : TriVertex} (p : BoundaryWalk R u v)
    (hu : u ∈ R.boundaryVertices) :
    ∀ x ∈ p.support, x ∈ R.boundaryVertices := by
  induction p with
  | nil _ => intro x hx; simp only [support, List.mem_singleton] at hx; rwa [hx]
  | fwd e he h1 h2 p ih =>
    intro x hx
    simp only [support, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hu
    · exact ih ⟨e, he, Or.inr h2.symm⟩ x hx
  | bwd e he h1 h2 p ih =>
    intro x hx
    simp only [support, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hu
    · exact ih ⟨e, he, Or.inl h2.symm⟩ x hx

/-- Any boundary walk can be shortened to a vertex-simple (`Nodup`) boundary walk between the same
endpoints. -/
theorem exists_nodup {R : Region} {u v : TriVertex} (p : BoundaryWalk R u v) :
    ∃ q : BoundaryWalk R u v, q.support.Nodup := by
  -- Helper: extract suffix starting from any vertex in `p.support`.
  have hdrop : ∀ {a b : TriVertex} (r : BoundaryWalk R a b) (x : TriVertex),
      x ∈ r.support → ∃ s : BoundaryWalk R x b, s.support.length ≤ r.support.length ∧
        (r.support.Nodup → s.support.Nodup) := by
    intro a b r
    induction r with
    | nil a =>
      intro x hx
      simp only [support, List.mem_singleton] at hx
      subst hx
      exact ⟨.nil x, le_rfl, id⟩
    | @fwd a c b e he h1 h2 r ih =>
      intro x hx
      simp only [support, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨.fwd e he h1 h2 r, le_rfl, id⟩
      · obtain ⟨s, hlen, hnd⟩ := ih x hx
        exact ⟨s, le_trans hlen (Nat.le_succ _), fun h => hnd (List.nodup_cons.mp h).2⟩
    | @bwd a c b e he h1 h2 r ih =>
      intro x hx
      simp only [support, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨.bwd e he h1 h2 r, le_rfl, id⟩
      · obtain ⟨s, hlen, hnd⟩ := ih x hx
        exact ⟨s, le_trans hlen (Nat.le_succ _), fun h => hnd (List.nodup_cons.mp h).2⟩
  induction p with
  | nil u => exact ⟨.nil u, List.nodup_singleton u⟩
  | @fwd u w v e he h1 h2 p ih =>
    obtain ⟨q, hq⟩ := ih
    by_cases hu : u ∈ q.support
    · obtain ⟨s, _, hs⟩ := hdrop q u hu
      exact ⟨s, hs hq⟩
    · exact ⟨.fwd e he h1 h2 q, List.nodup_cons.mpr ⟨hu, hq⟩⟩
  | @bwd u w v e he h1 h2 p ih =>
    obtain ⟨q, hq⟩ := ih
    by_cases hu : u ∈ q.support
    · obtain ⟨s, _, hs⟩ := hdrop q u hu
      exact ⟨s, hs hq⟩
    · exact ⟨.bwd e he h1 h2 q, List.nodup_cons.mpr ⟨hu, hq⟩⟩

theorem coord_a_diff_le_length {R : Region} {u v : TriVertex} (p : BoundaryWalk R u v) :
    |v.a - u.a| ≤ p.length := by
  induction p with
  | nil _ => simp [length]
  | fwd e _ h1 h2 p ih =>
    subst h1; subst h2
    have hstep : |e.tgt.a - e.src.a| ≤ 1 := by
      rcases e with ⟨⟨a, b⟩, d⟩
      cases d <;> (simp only [PosEdge.tgt_eq_step, TriVertex.step_e1, TriVertex.step_e2,
        TriVertex.step_e3, abs_le]; omega)
    rw [abs_le] at hstep ih ⊢
    simp only [length, Nat.cast_add, Nat.cast_one]
    omega
  | bwd e _ h1 h2 p ih =>
    subst h1; subst h2
    have hstep : |e.src.a - e.tgt.a| ≤ 1 := by
      rcases e with ⟨⟨a, b⟩, d⟩
      cases d <;> (simp only [PosEdge.tgt_eq_step, TriVertex.step_e1, TriVertex.step_e2,
        TriVertex.step_e3, abs_le]; omega)
    rw [abs_le] at hstep ih ⊢
    simp only [length, Nat.cast_add, Nat.cast_one]
    omega

theorem weight_abs_le_length {R : Region} {u v : TriVertex} (p : BoundaryWalk R u v) :
    |p.weight| ≤ p.length := by
  induction p with
  | nil _ => simp [weight, length]
  | fwd _ _ _ _ p ih =>
    rw [abs_le] at ih ⊢; simp only [weight, length, Nat.cast_add, Nat.cast_one]; omega
  | bwd _ _ _ _ p ih =>
    rw [abs_le] at ih ⊢; simp only [weight, length, Nat.cast_add, Nat.cast_one]; omega

theorem diff_of_boundary_height {R : Region} {hB : TriVertex → ℤ}
    (hhB : ∀ e ∈ R.boundaryEdges, hB e.tgt - hB e.src = 1)
    {u v : TriVertex} (p : BoundaryWalk R u v) :
    hB v - hB u = p.weight := by
  induction p with
  | nil _ => simp [weight]
  | fwd e he h1 h2 p ih => subst h1; subst h2; have := hhB e he; simp only [weight]; omega
  | bwd e he h1 h2 p ih => subst h1; subst h2; have := hhB e he; simp only [weight]; omega

/-- Lift a boundary walk into `DCWalk R X₁ X₂` with identical weight. -/
theorem toDCWalk {R : Region} {X₁ X₂ : Set PosEdge} {u v : TriVertex}
    (p : BoundaryWalk R u v) : ∃ q : DCWalk R X₁ X₂ u v, q.weight = p.weight := by
  induction p with
  | nil u => exact ⟨.nil u, by simp [weight]⟩
  | fwd e he h1 h2 p ih =>
    obtain ⟨q, hq⟩ := ih
    have hed : dcEdge R X₁ X₂ _ _ 1 :=
      Or.inl ⟨e, R.boundaryEdges_subset_edges he, h1.symm, h2.symm, rfl⟩
    refine ⟨.cons hed q, ?_⟩
    rw [DCWalk.weight_cons, hq]; rfl
  | bwd e he h1 h2 p ih =>
    obtain ⟨q, hq⟩ := ih
    have hed : dcEdge R X₁ X₂ _ _ (-1) :=
      Or.inr (Or.inl ⟨e, Or.inl (Or.inl he), R.boundaryEdges_subset_edges he,
        h1.symm, h2.symm, rfl⟩)
    refine ⟨.cons hed q, ?_⟩
    rw [DCWalk.weight_cons, hq]; rfl

end BoundaryWalk

/-- Any two boundary vertices of a finite simply connected region `R` are connected by a boundary
walk of length strictly less than `|∂R|`. -/
theorem exists_short_boundaryWalk {R : Region} (hfin : R.IsFinite) (hR : R.IsSimplyConnected)
    {u v : TriVertex} (hu : u ∈ R.boundaryVertices) (hv : v ∈ R.boundaryVertices) :
    ∃ p : BoundaryWalk R u v,
      p.length < (R.boundaryEdges_finite_of_isFinite hfin).toFinset.card := by
  obtain ⟨p0⟩ := boundary_connected_of_isSimplyConnected hfin hR u hu v hv
  obtain ⟨p, hnd⟩ := p0.exists_nodup
  refine ⟨p, ?_⟩
  let BVfin := (R.boundaryVertices_finite_of_isFinite hfin).toFinset
  have hsub : p.support.toFinset ⊆ BVfin := by
    intro x hx
    rw [List.mem_toFinset] at hx
    exact (Set.Finite.mem_toFinset _).mpr (p.mem_support_boundaryVertices hu x hx)
  have hlen : p.support.length ≤ BVfin.card := by
    rw [← List.toFinset_card_of_nodup hnd]
    exact Finset.card_le_card hsub
  have hsup := p.length_support
  have hbv := card_boundaryVertices_le_card_boundaryEdges hfin
  dsimp only [BVfin] at hlen
  omega

/-- All closed walks along `∂R` have zero total weight (`main.tex:990-993`). -/
@[expose] def BoundaryCyclesBalanced (R : Region) : Prop :=
  ∀ (u : TriVertex) (c : BoundaryWalk R u u), c.weight = 0

/-- A directed walk using only positive edges (weight `+1`) of `R¹` (i.e. a walk in `G⁺_R`). -/
inductive PosRegionWalk (R : Region) : TriVertex → TriVertex → Type
  | nil (u : TriVertex) : PosRegionWalk R u u
  | cons {u v w : TriVertex} (e : PosEdge) (he : e ∈ R.edges)
      (h1 : e.src = u) (h2 : e.tgt = v) (p : PosRegionWalk R v w) : PosRegionWalk R u w

namespace PosRegionWalk

/-- Number of positive edges in a `PosRegionWalk`. -/
@[expose] def length {R : Region} {u v : TriVertex} : PosRegionWalk R u v → ℕ
  | .nil _ => 0
  | .cons _ _ _ _ p => p.length + 1

/-- Concatenation of two `PosRegionWalk`s. -/
@[expose] def append {R : Region} {u v w : TriVertex} :
    PosRegionWalk R u v → PosRegionWalk R v w → PosRegionWalk R u w
  | .nil _, q => q
  | .cons e he h1 h2 p, q => .cons e he h1 h2 (p.append q)

@[simp] theorem length_append {R : Region} {u v w : TriVertex}
    (p : PosRegionWalk R u v) (q : PosRegionWalk R v w) :
    (p.append q).length = p.length + q.length := by
  induction p with
  | nil _ => simp [append, length]
  | cons _ _ _ _ _ ih => simp only [append, length, ih]; omega

/-- Lift a positive-edge walk in `R` into `DCWalk R X₁ X₂` with weight equal to its length. -/
theorem toDCWalk {R : Region} {X₁ X₂ : Set PosEdge} {u v : TriVertex}
    (p : PosRegionWalk R u v) : ∃ q : DCWalk R X₁ X₂ u v, q.weight = (p.length : ℤ) := by
  induction p with
  | nil u => exact ⟨.nil u, by simp [length]⟩
  | cons e he h1 h2 p ih =>
    obtain ⟨q, hq⟩ := ih
    have hed : dcEdge R X₁ X₂ _ _ 1 := Or.inl ⟨e, he, h1.symm, h2.symm, rfl⟩
    refine ⟨.cons hed q, ?_⟩
    rw [DCWalk.weight_cons, hq]
    simp only [length, Nat.cast_add, Nat.cast_one]
    omega

theorem height_diff_le_length {R : Region} {X₁ X₂ : Set PosEdge} {h : TriVertex → ℤ}
    (hh : IsDCSolution R X₁ X₂ h) {u v : TriVertex} (p : PosRegionWalk R u v) :
    h v - h u ≤ p.length := by
  obtain ⟨q, hq⟩ := p.toDCWalk (X₁ := X₁) (X₂ := X₂)
  have hle := hh.walk_le q
  omega

theorem length_modEq {R : Region} {u v : TriVertex} (p : PosRegionWalk R u v) :
    (p.length : ℤ) ≡ v.baseHeight - u.baseHeight [ZMOD 3] := by
  obtain ⟨q, hq⟩ := p.toDCWalk (X₁ := ∅) (X₂ := ∅)
  rw [← hq]; exact q.weight_modEq

end PosRegionWalk

/-- **Thurston's Boundary Shortcut Theorem (`main.tex:996-1003`)**:
For a finite simply connected region `R` whose boundary admits a balanced height function `hB`
(`hB e.tgt - hB e.src = 1` on `∂R`), `R` fails to be tilable (`Tiling(R, ∅, ∅)`) if and only if
there exist two boundary vertices `b₁, b₂ ∈ V(∂R)` and a positive walk `p` in `G⁺_R` from `b₁`
to `b₂` with `p.length < hB b₂ - hB b₁`. -/
theorem not_tilable_iff_exists_boundary_shortcut {R : Region} (hfin : R.IsFinite)
    (hR : R.IsSimplyConnected) {hB : TriVertex → ℤ}
    (hhB : ∀ e ∈ R.boundaryEdges, hB e.tgt - hB e.src = 1) :
    ¬ Nonempty (TilingSolution R ∅ ∅) ↔
      ∃ b₁ ∈ R.boundaryVertices, ∃ b₂ ∈ R.boundaryVertices,
        ∃ p : PosRegionWalk R b₁ b₂, (p.length : ℤ) < hB b₂ - hB b₁ := by
  rw [tilable_iff_no_neg_cycle hR (Set.empty_subset _) (Set.empty_subset _), not_not]
  constructor
  · rintro ⟨u₀, c, hu₀, hc⟩
    -- Every negative-weight edge in `DC(R, ∅, ∅)` lies in `∂R`, so `c` visits `∂R`.
    -- Decompose any `DCWalk R ∅ ∅ u v` starting at `u ∈ ∂R` and ending at `v ∈ ∂R` by
    -- tracking maximal positive subwalks between boundary vertices.
    have hsplit : ∀ {u v : TriVertex} (p : DCWalk R ∅ ∅ u v),
        u ∈ R.boundaryVertices → v ∈ R.boundaryVertices → p.weight < hB v - hB u →
        ∃ b₁ ∈ R.boundaryVertices, ∃ b₂ ∈ R.boundaryVertices,
          ∃ q : PosRegionWalk R b₁ b₂, (q.length : ℤ) < hB b₂ - hB b₁ := by
      -- Generalize to an arbitrary prefix positive walk from a boundary vertex `b₀` to `u`
      have hgen : ∀ {u v : TriVertex} (p : DCWalk R ∅ ∅ u v),
          ∀ (b₀ : TriVertex) (_hb₀ : b₀ ∈ R.boundaryVertices) (pref : PosRegionWalk R b₀ u),
          v ∈ R.boundaryVertices →
          (pref.length : ℤ) + p.weight < hB v - hB b₀ →
          ∃ b₁ ∈ R.boundaryVertices, ∃ b₂ ∈ R.boundaryVertices,
            ∃ q : PosRegionWalk R b₁ b₂, (q.length : ℤ) < hB b₂ - hB b₁ := by
        intro u v p
        induction p with
        | nil u =>
          intro b₀ hb₀ pref hu hlt
          simp only [DCWalk.weight_nil, add_zero] at hlt
          exact ⟨b₀, hb₀, u, hu, pref, hlt⟩
        | @cons u w z weight he p ih =>
          intro b₀ hb₀ pref hz hlt
          rw [DCWalk.weight_cons] at hlt
          rcases he with ⟨e, heR, rfl, rfl, rfl⟩ | ⟨e, heX, _, rfl, rfl, rfl⟩ | ⟨_, he2, _, _, _⟩
          · -- Positive edge `e.src → e.tgt`: extend `pref`
            let pref' : PosRegionWalk R b₀ e.tgt :=
              pref.append (.cons e heR rfl rfl (.nil _))
            have hlen' : (pref'.length : ℤ) = (pref.length : ℤ) + 1 := by
              simp [pref', PosRegionWalk.length]
            exact ih b₀ hb₀ pref' hz (by omega)
          · -- Negative boundary edge `e.tgt → e.src` of weight `-1`
            have hb_e : e ∈ R.boundaryEdges := by
              rcases heX with (hb | h1) | h2
              · exact hb
              · exact False.elim h1
              · exact False.elim h2
            have htgt_b : e.tgt ∈ R.boundaryVertices := ⟨e, hb_e, Or.inr rfl⟩
            have hsrc_b : e.src ∈ R.boundaryVertices := ⟨e, hb_e, Or.inl rfl⟩
            have hdiff := hhB e hb_e
            by_cases hshort : (pref.length : ℤ) < hB e.tgt - hB b₀
            · exact ⟨b₀, hb₀, e.tgt, htgt_b, pref, hshort⟩
            · exact ih e.src hsrc_b (.nil e.src) hz (by simp [PosRegionWalk.length]; omega)
          · exact False.elim he2
      intro u v p hu hv hlt
      exact hgen p u hu (.nil u) hv (by simpa [PosRegionWalk.length] using hlt)
    -- Rotate `c` to start at a boundary vertex visited by `c` (must exist since `c.weight < 0`).
    have hfind_b : ∀ {a b : TriVertex} (p : DCWalk R ∅ ∅ a b),
        p.weight < 0 → ∃ w ∈ R.boundaryVertices,
          ∃ (p₁ : DCWalk R ∅ ∅ a w) (p₂ : DCWalk R ∅ ∅ w b),
            p₁.weight + p₂.weight = p.weight := by
      intro a b p
      induction p with
      | nil _ => simp
      | @cons a x b w he p ih =>
        intro hlt
        rw [DCWalk.weight_cons] at hlt
        rcases he with ⟨e, heR, rfl, rfl, rfl⟩ | ⟨e, heX, heR, rfl, rfl, rfl⟩ | ⟨_, he2, _, _, _⟩
        · obtain ⟨v, hv, p₁, p₂, hsum⟩ := ih (by omega)
          have hed : dcEdge R ∅ ∅ e.src e.tgt 1 := Or.inl ⟨e, heR, rfl, rfl, rfl⟩
          refine ⟨v, hv, .cons hed p₁, p₂, ?_⟩
          change 1 + p₁.weight + p₂.weight = 1 + p.weight
          omega
        · have hb_e : e ∈ R.boundaryEdges := by
            rcases heX with (hb | h1) | h2
            · exact hb
            · exact False.elim h1
            · exact False.elim h2
          exact ⟨e.tgt, ⟨e, hb_e, Or.inr rfl⟩, .nil e.tgt,
            .cons (Or.inr (Or.inl ⟨e, heX, heR, rfl, rfl, rfl⟩)) p, by simp⟩
        · exact False.elim he2
    obtain ⟨w, hw, c₁, c₂, hsum⟩ := hfind_b c hc
    have hrot : (c₂.append c₁).weight < hB w - hB w := by
      rw [DCWalk.weight_append]; omega
    exact hsplit (c₂.append c₁) hw hw hrot
  · rintro ⟨b₁, hb₁, b₂, hb₂, p, hlt⟩
    obtain ⟨bw⟩ := boundary_connected_of_isSimplyConnected hfin hR b₂ hb₂ b₁ hb₁
    obtain ⟨qp, hqp⟩ := p.toDCWalk (X₁ := ∅) (X₂ := ∅)
    obtain ⟨qb, hqb⟩ := bw.toDCWalk (X₁ := ∅) (X₂ := ∅)
    have hbd : hB b₁ - hB b₂ = bw.weight := bw.diff_of_boundary_height hhB
    refine ⟨b₁, qp.append qb, R.boundaryVertices_subset_vertices hb₁, ?_⟩
    rw [DCWalk.weight_append, hqp, hqb]
    omega

/-! ### Horizontal-ray distance bound (`m₀ + k₀ < |∂R|`) -/

/-- Build a horizontal `.e1`-ray walk of length `k` inside `R`. -/
private theorem mkHorizRayWalk {R : Region} (a b : ℤ) (k : ℕ)
    (h : ∀ j : ℕ, j < k → PosEdge.mk ⟨a + j, b⟩ .e1 ∈ R.edges) :
    ∃ p : PosRegionWalk R ⟨a, b⟩ ⟨a + k, b⟩, p.length = k := by
  induction k generalizing a with
  | zero =>
    have heq : TriVertex.mk (a + (0 : ℕ)) b = ⟨a, b⟩ := by ext <;> simp
    rw [heq]
    exact ⟨.nil ⟨a, b⟩, rfl⟩
  | succ k ih =>
    have h0 : PosEdge.mk ⟨a, b⟩ .e1 ∈ R.edges := by
      simpa using h 0 (Nat.zero_lt_succ k)
    obtain ⟨p, hp⟩ := ih (a + 1) (fun j hj => by
      have := h (j + 1) (by omega)
      have heq : PosEdge.mk ⟨a + 1 + j, b⟩ .e1 = PosEdge.mk ⟨a + (j + 1 : ℕ), b⟩ .e1 := by
        apply PosEdge.ext; · ext <;> dsimp; omega
        · rfl
      rwa [heq])
    have heq : TriVertex.mk (a + (k + 1 : ℕ)) b = ⟨a + 1 + k, b⟩ := by
      ext <;> dsimp; omega
    rw [heq]
    exact ⟨.cons ⟨⟨a, b⟩, .e1⟩ h0 rfl (by simp [PosEdge.tgt_eq_step]) p,
      by simp [PosRegionWalk.length, hp]⟩

/-- **Horizontal-ray lemma**: for every vertex `v ∈ R⁰` of a finite simply connected region `R`,
there exist boundary vertices `bL, bR ∈ V(∂R)` and positive walks `pL : bL → v` and `pR : v → bR`
in `G⁺_R` whose combined length is strictly less than `|∂R|`. -/
theorem exists_horizontal_rays_to_boundary {R : Region} (hfin : R.IsFinite)
    (hR : R.IsSimplyConnected) {v : TriVertex} (hv : v ∈ R.vertices) :
    ∃ bL ∈ R.boundaryVertices, ∃ bR ∈ R.boundaryVertices,
      ∃ (pL : PosRegionWalk R bL v) (pR : PosRegionWalk R v bR),
        pL.length + pR.length < (R.boundaryEdges_finite_of_isFinite hfin).toFinset.card := by
  classical
  rcases v with ⟨a, b⟩
  let Vfin := (Region.vertices_finite_of_isFinite hfin).toFinset
  let M : ℕ := Vfin.sup (fun u => u.a.natAbs) + a.natAbs + 2
  -- Existence of first `k` where `⟨(a + k, b), .e1⟩ ∉ R.edges`
  have hex_right : ∃ k : ℕ, PosEdge.mk ⟨a + k, b⟩ .e1 ∉ R.edges := by
    refine ⟨M, fun hmem => ?_⟩
    have hvM : TriVertex.mk (a + M) b ∈ Vfin :=
      (Set.Finite.mem_toFinset _).mpr (R.src_mem_vertices_of_mem_edges hmem)
    have hle := Finset.le_sup (f := fun u : TriVertex => u.a.natAbs) hvM
    dsimp only at hle
    omega
  have hex_left : ∃ m : ℕ, PosEdge.mk ⟨a - (m + 1 : ℕ), b⟩ .e1 ∉ R.edges := by
    refine ⟨M, fun hmem => ?_⟩
    have hvM : TriVertex.mk (a - (M + 1 : ℕ)) b ∈ Vfin :=
      (Set.Finite.mem_toFinset _).mpr (R.src_mem_vertices_of_mem_edges hmem)
    have hle := Finset.le_sup (f := fun u : TriVertex => u.a.natAbs) hvM
    dsimp only at hle
    omega
  let k₀ : ℕ := Nat.find hex_right
  let m₀ : ℕ := Nat.find hex_left
  have hk_out : PosEdge.mk ⟨a + k₀, b⟩ .e1 ∉ R.edges := Nat.find_spec hex_right
  have hm_out : PosEdge.mk ⟨a - (m₀ + 1 : ℕ), b⟩ .e1 ∉ R.edges := Nat.find_spec hex_left
  have hk_in : ∀ j < k₀, PosEdge.mk ⟨a + j, b⟩ .e1 ∈ R.edges :=
    fun j hj => by_contra fun h => Nat.find_min hex_right hj h
  have hm_in : ∀ j < m₀, PosEdge.mk ⟨a - m₀ + j, b⟩ .e1 ∈ R.edges := by
    intro j hj
    have hlt : m₀ - 1 - j < m₀ := by omega
    have hmem : PosEdge.mk ⟨a - ((m₀ - 1 - j) + 1 : ℕ), b⟩ .e1 ∈ R.edges :=
      by_contra fun h => Nat.find_min hex_left hlt h
    have heq : PosEdge.mk ⟨a - m₀ + j, b⟩ .e1 =
        PosEdge.mk ⟨a - ((m₀ - 1 - j) + 1 : ℕ), b⟩ .e1 := by
      apply PosEdge.ext; · ext <;> dsimp; omega
      · rfl
    rwa [heq]
  obtain ⟨pR, hpR⟩ := mkHorizRayWalk a b k₀ hk_in
  obtain ⟨pL0, hpL0⟩ := mkHorizRayWalk (a - m₀) b m₀ hm_in
  have hvp_mem : TriVertex.mk (a + k₀) b ∈ R.vertices := by
    cases hk0 : k₀ with
    | zero => simpa using hv
    | succ k' =>
      have he := hk_in k' (by omega)
      have ht := R.tgt_mem_vertices_of_mem_edges he
      have heq : TriVertex.mk (a + (k' + 1 : ℕ)) b = (PosEdge.mk ⟨a + k', b⟩ .e1).tgt := by
        ext <;> simp [PosEdge.tgt_eq_step]; omega
      rwa [heq]
  have hvm_mem : TriVertex.mk (a - m₀) b ∈ R.vertices := by
    cases hm0 : m₀ with
    | zero => simpa using hv
    | succ m' =>
      have he := hm_in 0 (by omega)
      have hs := R.src_mem_vertices_of_mem_edges he
      have heq : TriVertex.mk (a - (m' + 1 : ℕ)) b =
          (PosEdge.mk ⟨a - m₀ + (0 : ℕ), b⟩ .e1).src := by
        ext <;> simp; omega
      rwa [heq]
  have hbR : TriVertex.mk (a + k₀) b ∈ R.boundaryVertices :=
    mem_boundaryVertices_of_incident_not_mem_edges hvp_mem (Or.inl rfl) hk_out
  have hbL : TriVertex.mk (a - m₀) b ∈ R.boundaryVertices :=
    mem_boundaryVertices_of_incident_not_mem_edges hvm_mem
      (Or.inr (by ext <;> simp [PosEdge.tgt_eq_step]; omega)) hm_out
  obtain ⟨bw, hbw_len⟩ := exists_short_boundaryWalk hfin hR hbL hbR
  have hcoord := bw.coord_a_diff_le_length
  dsimp only at hcoord
  rw [abs_le] at hcoord
  have hsum_lt : m₀ + k₀ < (R.boundaryEdges_finite_of_isFinite hfin).toFinset.card := by omega
  have heq_end : TriVertex.mk (a - m₀ + m₀) b = ⟨a, b⟩ := by ext <;> dsimp; omega
  refine ⟨⟨a - m₀, b⟩, hbL, ⟨a + k₀, b⟩, hbR, heq_end ▸ pL0, pR, ?_⟩
  have hlen_m : (heq_end ▸ pL0 : PosRegionWalk R ⟨a - m₀, b⟩ ⟨a, b⟩).length = m₀ := by
    have hrec : ∀ {u v v' : TriVertex} (h : v = v') (p : PosRegionWalk R u v),
        (h ▸ p : PosRegionWalk R u v').length = p.length := fun h _ => by cases h; rfl
    rw [hrec heq_end pL0, hpL0]
  rw [hlen_m, hpR]
  exact hsum_lt

/-! ### Multi-source relaxation lemmas over `Cslib.Algorithms.Lean.BellmanFord.round` -/

section MultiSourceRelax

variable {V : Type*} [DecidableEq V]

private def MultiSound (adj : V → List (V × ℤ)) (d₀ d : V → WithTop ℤ) : Prop :=
  ∀ (v : V) (x : ℤ), d v = x →
    ∃ (u : V) (a : ℤ), d₀ u = a ∧ ∃ p : Walk adj u v, a + walkWeight p = x

private theorem multiSound_relax {adj : V → List (V × ℤ)} {d₀ d : V → WithTop ℤ}
    (hd : MultiSound adj d₀ d) {u v : V} {w : ℤ} (huv : (v, w) ∈ adj u) :
    MultiSound adj d₀ (relax d u v w) := by
  intro x y h
  unfold relax at h
  split_ifs at h with hlt
  · rcases eq_or_ne x v with rfl | hxv
    · rw [Function.update_self] at h
      cases hu : d u with
      | top => simp [hu] at h
      | coe a =>
        obtain ⟨u₀, a₀, hu₀, p, hp⟩ := hd u a hu
        rw [hu, ← WithTop.coe_add, WithTop.coe_eq_coe] at h
        exact ⟨u₀, a₀, hu₀, p.snoc huv, by rw [walkWeight_snoc]; omega⟩
    · exact hd x y (by rwa [Function.update_of_ne hxv] at h)
  · exact hd x y h

private theorem multiSound_round {adj : V → List (V × ℤ)} {vs : List V} {d₀ d : V → WithTop ℤ}
    (hd : MultiSound adj d₀ d) : MultiSound adj d₀ (round adj vs d) := by
  have hinner : ∀ (u : V) (l : List (V × ℤ)) (d' : V → WithTop ℤ),
      (∀ e ∈ l, e ∈ adj u) → MultiSound adj d₀ d' →
      MultiSound adj d₀ (l.foldl (fun d'' e => relax d'' u e.1 e.2) d') := by
    intro u l
    induction l with
    | nil => intro d' _ hd'; exact hd'
    | cons e l ih =>
      intro d' hsub hd'
      exact ih _ (fun e' he' => hsub e' (List.mem_cons_of_mem e he'))
        (multiSound_relax hd' (hsub e List.mem_cons_self))
  unfold round
  induction vs generalizing d with
  | nil => exact hd
  | cons u vs ih =>
    exact ih (hinner u (adj u) d (fun _ h => h) hd)

/-- **Multi-source soundness**: every finite estimate after `k` relaxation rounds equals `a + w(p)`
for some source `u` with `d₀ u = a` and walk `p : u → v`. -/
theorem exists_source_walk_of_iterate_round_eq {adj : V → List (V × ℤ)} {vs : List V}
    (d₀ : V → WithTop ℤ) (k : ℕ) {v : V} {x : ℤ}
    (h : (round adj vs)^[k] d₀ v = (x : WithTop ℤ)) :
    ∃ (u : V) (a : ℤ), d₀ u = (a : WithTop ℤ) ∧ ∃ p : Walk adj u v, a + walkWeight p = x := by
  have hms : ∀ n : ℕ, MultiSound adj d₀ ((round adj vs)^[n] d₀) := by
    intro n
    induction n with
    | zero =>
      intro v x hx
      exact ⟨v, x, hx, .nil, by simp⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact multiSound_round ih
  exact hms k v x h

/-- **Multi-source upper bound**: after `k` relaxation rounds, the estimate at `v` is at most
`d₀ u + w(p)` for every walk `p : u → v` with at most `k` edges. -/
theorem iterate_round_le_add_walkWeight {adj : V → List (V × ℤ)} {vs : List V}
    (hvs : ∀ v, v ∈ vs) (d₀ : V → WithTop ℤ) {u v : V} (p : Walk adj u v) (k : ℕ)
    (hk : p.length ≤ k) :
    (round adj vs)^[k] d₀ v ≤ d₀ u + walkWeight p := by
  induction p using Walk.induction generalizing k with
  | nil =>
    rw [walkWeight_nil, WithTop.coe_zero, add_zero]
    exact iterate_round_le k d₀ u
  | @snoc b c w p hw ih =>
    cases k with
    | zero => exact absurd hk (Nat.not_succ_le_zero _)
    | succ k =>
      rw [Function.iterate_succ_apply', walkWeight_snoc, WithTop.coe_add, ← add_assoc]
      exact (round_apply_le (hvs _) hw _).trans
        (add_le_add (ih k (Nat.le_of_succ_le_succ hk)) le_rfl)

end MultiSourceRelax

/-! ### Extremal Dicuts (`ExtremalHeights R`) and Step 1 of Advancing Surface -/

/-- Lower and upper dicut height functions `(hMin, hMax)` of `ℋ_R^{∅, ∅}` (`main.tex:1030-1049`),
together with their sandwich property for arbitrary dicuts of `ℋ_R^{X₁, X₂}` and a vertical gap
bound `gapBound` (number of cube layers per vertex bounded by `gapBound`). -/
structure ExtremalHeights (R : Region) where
  /-- Height function of the lower cut of `ℋ_R^{∅, ∅}`. -/
  hMin : TriVertex → ℤ
  /-- Height function of the upper cut of `ℋ_R^{∅, ∅}`. -/
  hMax : TriVertex → ℤ
  /-- Upper bound on `(hMax v - hMin v) / 3` across all `v ∈ R⁰`. -/
  gapBound : ℕ
  /-- `hMin` satisfies Thurston's mod-3 lattice height congruence on `R⁰`. -/
  hMin_modEq : ∀ v ∈ R.vertices, hMin v ≡ v.baseHeight [ZMOD 3]
  /-- `hMax` satisfies Thurston's mod-3 lattice height congruence on `R⁰`. -/
  hMax_modEq : ∀ v ∈ R.vertices, hMax v ≡ v.baseHeight [ZMOD 3]
  /-- `hMin` satisfies the unconstrained difference constraints `DC(R, ∅, ∅)`. -/
  hMin_dc : IsDCSolution R ∅ ∅ hMin
  /-- `hMax` satisfies the unconstrained difference constraints `DC(R, ∅, ∅)`. -/
  hMax_dc : IsDCSolution R ∅ ∅ hMax
  /-- Pointwise ordering `hMin ≤ hMax` on `R⁰`. -/
  hMin_le_hMax : ∀ v ∈ R.vertices, hMin v ≤ hMax v
  /-- Agreement on the boundary `V(∂R)`. -/
  h_boundary_eq : ∀ b ∈ R.boundaryVertices, hMin b = hMax b
  /-- Vertical gap bound `hMax v - hMin v ≤ 3 * gapBound` on `R⁰`. -/
  h_gap_le : ∀ v ∈ R.vertices, hMax v - hMin v ≤ 3 * (gapBound : ℤ)
  /-- Sandwich property: every solution `h` of `DC(R, ∅, ∅)` agreeing with `hMin` on `V(∂R)`
  lies pointwise between `hMin` and `hMax`. -/
  sandwich : ∀ h : TriVertex → ℤ, IsDCSolution R ∅ ∅ h →
    (∀ b ∈ R.boundaryVertices, h b = hMin b) →
    ∀ v ∈ R.vertices, hMin v ≤ h v ∧ h v ≤ hMax v

/-- **Dicut Sandwich Lemma (`main.tex:1035-1045`)**: for any finite simply connected region `R`
with extremal heights `E`, every dicut `bot` of `ℋ_R^{X₁, X₂}` can be vertically shifted along
`(k, k, k)` so that it lies between the lower cut `{c | c.height ≤ E.hMin c.proj}` and the upper
cut `{c | c.height ≤ E.hMax c.proj}`. -/
theorem ExtremalHeights.dicut_sandwich {R : Region} (hfin : R.IsFinite)
    (hR : R.IsSimplyConnected) (E : ExtremalHeights R)
    {X₁ X₂ : Set PosEdge} (hX₂ : X₂ ⊆ R.intEdges)
    {bot : Set (RegionCube R)} (hbot : IsDicut (enhancedDigraph R X₁ X₂) bot) :
    ∃ k : ℤ,
      let bot' : Set (RegionCube R) := {c | c.shift (-k) ∈ bot}
      IsDicut (enhancedDigraph R X₁ X₂) bot' ∧
      (∀ c : RegionCube R, c.1.height ≤ E.hMin c.1.proj → c ∈ bot') ∧
      (∀ c : RegionCube R, c ∈ bot' → c.1.height ≤ E.hMax c.1.proj) := by
  have hbot0 : IsDicut (ascendantDigraph R) bot :=
    ⟨hbot.1, hbot.2.1, fun u v hadj => hbot.2.2 u v (Or.inl hadj)⟩
  set h := dicutMaxHeight hR.connected hbot0 with hh_def
  obtain ⟨hpos, hneg0, _⟩ := dicutMaxHeight_constraints hR.connected hX₂ hbot
  have hmod : ∀ v ∈ R.vertices, h v ≡ v.baseHeight [ZMOD 3] :=
    fun v hv => dicutMaxHeight_modEq hR.connected hbot0 hv
  have hdiff_b : ∀ e ∈ R.boundaryEdges, h e.tgt - h e.src = 1 := by
    intro e hb
    have h1 := hpos e (R.boundaryEdges_subset_edges hb)
    have h2 := hneg0 e (Or.inl (Or.inl hb)) (R.boundaryEdges_subset_edges hb)
    rw [← hh_def] at h1 h2
    omega
  have hdiff_E : ∀ e ∈ R.boundaryEdges, E.hMin e.tgt - E.hMin e.src = 1 := by
    intro e hb
    have h1 := E.hMin_dc e.src e.tgt 1 (Or.inl ⟨e, R.boundaryEdges_subset_edges hb, rfl, rfl, rfl⟩)
    have h2 := E.hMin_dc e.tgt e.src (-1)
      (Or.inr (Or.inl ⟨e, Or.inl (Or.inl hb), R.boundaryEdges_subset_edges hb, rfl, rfl, rfl⟩))
    omega
  obtain ⟨b₀, hb₀⟩ := boundaryVertices_nonempty_of_isFinite hfin hR.nonempty
  have hb₀R := R.boundaryVertices_subset_vertices hb₀
  have hmod_diff : E.hMin b₀ - h b₀ ≡ 0 [ZMOD 3] := by
    have hm1 := E.hMin_modEq b₀ hb₀R
    have hm2 := hmod b₀ hb₀R
    rw [Int.modEq_iff_dvd] at hm1 hm2 ⊢
    obtain ⟨k1, hk1⟩ := hm1; obtain ⟨k2, hk2⟩ := hm2
    exact ⟨k1 - k2, by omega⟩
  obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp hmod_diff
  let k : ℤ := -m
  have hk_eq : h b₀ + 3 * k = E.hMin b₀ := by omega
  -- Check `h' v := h v + 3 * k` matches `E.hMin` on all of `V(∂R)` and solves `DC(R, ∅, ∅)`!
  let h' : TriVertex → ℤ := fun v => h v + 3 * k
  have hh'_b : ∀ b ∈ R.boundaryVertices, h' b = E.hMin b := by
    intro b hb
    obtain ⟨bw⟩ := boundary_connected_of_isSimplyConnected hfin hR b₀ hb₀ b hb
    have hd1 := bw.diff_of_boundary_height hdiff_b
    have hd2 := bw.diff_of_boundary_height hdiff_E
    simp only [h']; omega
  have hh'_dc : IsDCSolution R ∅ ∅ h' := by
    intro u v w he
    rcases he with ⟨e, heR, rfl, rfl, rfl⟩ | ⟨e, heX, heR, rfl, rfl, rfl⟩ | ⟨_, he2, _, _, _⟩
    · have := hpos e heR; rw [← hh_def] at this; simp only [h']; omega
    · have hb : e ∈ R.boundaryEdges := by
        rcases heX with (hb | h1) | h2
        · exact hb
        · exact False.elim h1
        · exact False.elim h2
      have := hdiff_b e hb; simp only [h']; omega
    · exact False.elim he2
  have hsand := E.sandwich h' hh'_dc hh'_b
  refine ⟨k, ?_, ?_, ?_⟩
  · -- Shifted dicut `bot'` is still a dicut of `ℋ_R^{X₁, X₂}`
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨c, hc⟩ := hbot.1
      refine ⟨c.shift k, ?_⟩
      simpa [Set.mem_ofPred_eq] using hc
    · obtain ⟨c, hc⟩ := hbot.2.1
      refine ⟨c.shift k, ?_⟩
      simpa [Set.mem_compl_iff, Set.mem_ofPred_eq] using hc
    · intro u v hadj hv
      have hadj' : (enhancedDigraph R X₁ X₂).Adj (u.shift (-k)) (v.shift (-k)) :=
        (enhancedDigraph_periodic R X₁ X₂ u v (-k)).mp hadj
      exact hbot.2.2 _ _ hadj' hv
  · intro c hle
    simp only [Set.mem_ofPred_eq]
    rw [mem_dicut_iff_height_le hR.connected hbot0, ← hh_def]
    have hlo := (hsand c.1.proj c.2).1
    simp only [RegionCube.val_shift, Cube.height_shift, Cube.proj_shift, h'] at hlo ⊢
    omega
  · intro c hc
    simp only [Set.mem_ofPred_eq] at hc
    rw [mem_dicut_iff_height_le hR.connected hbot0, ← hh_def] at hc
    have hhi := (hsand c.1.proj c.2).2
    simp only [RegionCube.val_shift, Cube.height_shift, Cube.proj_shift, h'] at hc hhi
    omega

/-! ### Semantic Constructor Lemmas for Walks -/

@[simp] theorem BoundaryWalk.weight_nil (R : Region) (u : TriVertex) :
    (BoundaryWalk.nil (R := R) u).weight = 0 := rfl

@[simp] theorem BoundaryWalk.weight_fwd {R : Region} {u v w : TriVertex}
    (e : PosEdge) (he : e ∈ R.boundaryEdges) (h1 : e.src = u) (h2 : e.tgt = v)
    (p : BoundaryWalk R v w) :
    (BoundaryWalk.fwd e he h1 h2 p).weight = 1 + p.weight := rfl

@[simp] theorem BoundaryWalk.weight_bwd {R : Region} {u v w : TriVertex}
    (e : PosEdge) (he : e ∈ R.boundaryEdges) (h1 : e.tgt = u) (h2 : e.src = v)
    (p : BoundaryWalk R v w) :
    (BoundaryWalk.bwd e he h1 h2 p).weight = -1 + p.weight := rfl

@[simp] theorem PosRegionWalk.length_nil (R : Region) (u : TriVertex) :
    (PosRegionWalk.nil (R := R) u).length = 0 := rfl

@[simp] theorem PosRegionWalk.length_cons {R : Region} {u v w : TriVertex}
    (e : PosEdge) (he : e ∈ R.edges) (h1 : e.src = u) (h2 : e.tgt = v)
    (p : PosRegionWalk R v w) :
    (PosRegionWalk.cons e he h1 h2 p).length = p.length + 1 := rfl

end Papers.arxiv_2603_02476
