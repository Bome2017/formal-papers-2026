module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Illia E. Rohozhkin, "Invariants of the
   Colored Braid Groupoid", arXiv:2606.20473, https://arxiv.org/abs/2606.20473. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.StrictTriangulation
public import Mathlib.CategoryTheory.Groupoid
public import Papers.arxiv_2606_20473.ColoredBraidGroupoid

import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Sym.Card

/-!
# Strict Delaunay Triangulations with Fixed Points and the Abstract Flip Groupoid

Formalization of Sections 1.3.1--1.3.3 and Section 2 (Definition 2.1) of
`main-en.tex` (`arXiv:2606.20473`):

1. **Example 1.1, stabilization, and Euler edge/triangle counts** (`example11Triangulation`,
   `example11_oneIndexedEdges`, `example11_isStrictDelaunay`, `edges_number_formula`,
   `interior_triangles_count`, `braidStabilizeHom`, `braidStabilizeAddThree`).
2. **Combinatorial flip constructor, canonical triangle basis, and relabeling**
   (`extStrictTriangulation`, `flipStrictTriangulation`, `isFlipPair_flipStrictTriangulation`,
   `quad_eq_or_rot_of_isFlipPair`, `triSortedVerts`, `triCanonCode`, `triBasisEquiv`,
   `mapOrientedTriangle`, `mapStrictTriangulation`).
3. **The abstract flip groupoid** (`FlipTriangulation`, `IsSingleFlip`, `IsPentagonCycle`,
   `IsDisjointFlipSquare`, `AbstractFlipGroupoid`, Relations I--IV, and
   `AbstractFlipGroupoid.liftFunctor`), together with the shared-edge identity `3n + 2` and the
   five-vertex pigeonhole witness `def21_shared_edges_erratum` for `main-en.tex:245`.

## Source correspondence

- `main-en.tex` Sections 1.3.1--1.3.3 (`L148--218`, Example
  `ex:delone_set`, Equation `eq:edges_number`) and Section 2 (`L219--253`, Equation
  `eq:flip_operation`, Definition 2.1, Relations `rel:identity`, `rel:4_cycle`, `rel:5_cycle`,
  `rel:far_commute`).

## Formalization Notes

In `main-en.tex:245` (Definition 2.1), the shared-edge count for a single flip generator
$g^{H_i}_{H_j}$ ($i \neq j$) is printed as $|H_i \cap H_j| = 3n + 1$. Since each strict
triangulation on $n + 3$ vertices has $3n + 3$ edges and a single diagonal flip replaces one edge,
the shared-edge count of a flip pair is $3n + 2$ (`isSingleFlip_card_inter_edges`); for $n = 2$,
`def21_shared_edges_erratum` proves that no two strict triangulations on $5$ vertices share
$3 \cdot 2 + 1 = 7$ edges.
-/

public section

namespace Papers.arxiv_2606_20473

open CategoryTheory EuclideanGeometry PaperLib.EuclideanGeometry

/-! ### 1. Example 1.1, Braid Stabilization, and Edge/Triangle Counts -/

/-- The strict 5-vertex Delaunay triangulation of Example 1.1 (`ex:delone_set`, `main-en.tex`
L168--173), represented on `Fin 5` (`0, …, 4` corresponding to paper labels `1, …, 5`). -/
def example11Triangulation : StrictTriangulation (Fin 5) := fin5Triangulation

/-- The 1-indexed edge set `{{1,2},{1,3},{1,4},{1,5},{2,3},{2,4},{2,5},{3,4},{4,5}}` from
Example 1.1 (`ex:delone_set`, `main-en.tex` L171) matches `example11Triangulation.edges`. -/
theorem example11_oneIndexedEdges :
    example11Triangulation.edges.image (Sym2.map (fun v : Fin 5 ↦ v.1 + 1)) =
      ({s(1, 2), s(1, 3), s(1, 4), s(1, 5), s(2, 3), s(2, 4), s(2, 5), s(3, 4), s(4, 5)} :
        Finset (Sym2 ℕ)) := by
  rw [example11Triangulation, fin5Triangulation_edges, fin5Edges_def]
  decide

/-- `example11Triangulation` is realized as the exact strict Delaunay graph of the generic
enclosed planar configuration `fin5EnclosedConfig` (`def:delone`, `ex:delone_set`). -/
theorem example11_isStrictDelaunay :
    IsDelaunayGeneric fin5EnclosedConfig.siteFinset ∧
      example11Triangulation.edges.image (Sym2.map fin5Pos) =
        delaunayEdges fin5EnclosedConfig.siteFinset :=
  ⟨fin5EnclosedConfig_isDelaunayGeneric, fin5Triangulation_delaunay_edges⟩

/-- Stabilization homomorphism $Br(n) \to Br(m)$ for $n \le m$ (`main-en.tex` Section 1.3.3, L196),
mapping $\sigma_i \mapsto \sigma_i$ and keeping the last $m - n$ strands vertical. -/
def braidStabilizeHom {n m : ℕ} (h : n ≤ m) :
    TauCeti.BraidGroup n →* TauCeti.BraidGroup m :=
  TauCeti.BraidGroup.lift
    (fun i : Fin (n - 1) ↦ TauCeti.BraidGroup.sigma ⟨i.1, by omega⟩)
    (fun {i j} hij ↦ TauCeti.BraidGroup.sigma_mul_sigma_comm (by simpa using hij))
    (fun {i j} hij ↦ TauCeti.BraidGroup.sigma_braid (by simpa using hij))

@[simp] theorem braidStabilizeHom_sigma {n m : ℕ} (h : n ≤ m) (i : Fin (n - 1)) :
    braidStabilizeHom h (TauCeti.BraidGroup.sigma i) =
      TauCeti.BraidGroup.sigma ⟨i.1, by omega⟩ := by
  unfold braidStabilizeHom; exact TauCeti.BraidGroup.lift_sigma _ _ _ i

/-- Stabilization $Br(n) \to Br(n + 3)$ adding three fixed strands
(`main-en.tex` Remark L213--215). -/
def braidStabilizeAddThree (n : ℕ) :
    TauCeti.BraidGroup n →* TauCeti.BraidGroup (n + 3) :=
  braidStabilizeHom (Nat.le_add_right n 3)

/-- Formula (`eq:edges_number`, `main-en.tex` L202): any strict triangulation on `v = n + 3`
vertices has `e = 3v - 6 = 3n + 3` edges. -/
theorem edges_number_formula {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (T : StrictTriangulation V) (hV : Fintype.card V = n + 3) :
    T.edges.card = 3 * Fintype.card V - 6 ∧ T.edges.card = 3 * n + 3 :=
  ⟨T.card_edges, T.card_edges_add_three hV⟩

/-- Formula (`main-en.tex` L314): any strict triangulation on `n + 3` vertices has `2n + 1`
interior triangular faces (`|\mathbf{T}| = 2n + 1`). -/
theorem interior_triangles_count {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (T : StrictTriangulation V) (hV : Fintype.card V = n + 3) :
    T.tris.card = 2 * n + 1 :=
  T.card_tris_add_three hV

/-! ### 2. Combinatorial Flip Constructor and Quadrilateral Uniqueness -/

lemma strictTriangulation_mem_edges_iff {V : Type*} [Fintype V] [DecidableEq V]
    (T : StrictTriangulation V) {e : Sym2 V} :
    e ∈ T.edges ↔ e ∈ T.outerTriangle.edges ∨ ∃ t ∈ T.tris, e ∈ t.edges := by
  refine ⟨fun he ↦ ?_,
    fun h ↦ h.elim (fun hm ↦ T.outer_edges_subset (T.outerTriangle_def ▸ hm))
      (fun ⟨t, ht, het⟩ ↦ T.tri_edges_subset t ht het)⟩
  by_cases hout : e ∈ T.outerTriangle.edges
  · exact Or.inl hout
  · rcases e with ⟨u, v⟩
    have hout' : s(u, v) ∉ (OrientedTriangle.ofVec T.outer T.outer_inj).edges :=
      T.outerTriangle_def ▸ hout
    obtain ⟨t, ht⟩ := Finset.card_pos.mp
      (by rw [((T.interior_edge_count s(u, v) he hout').2 u v rfl).1]; exact Nat.one_pos)
    rcases Finset.mem_filter.mp ht with ⟨ht_tris, hdir⟩
    exact Or.inr ⟨t, ht_tris, (t.mk_mem_edges_iff u v).mpr (Or.inl hdir)⟩

lemma strictTriangulation_directed_edge_unique {V : Type*} [Fintype V] [DecidableEq V]
    (T : StrictTriangulation V) {t₁ t₂ : OrientedTriangle V}
    (h1 : t₁ ∈ T.tris) (h2 : t₂ ∈ T.tris) {u v : V}
    (he1 : t₁.hasDirectedEdge u v) (he2 : t₂.hasDirectedEdge u v) : t₁ = t₂ := by
  have hcard : (T.tris.filter (fun t ↦ t.hasDirectedEdge u v)).card = 1 := by
    have heE := T.tri_edges_subset t₁ h1 ((t₁.mk_mem_edges_iff u v).mpr (Or.inl he1))
    by_cases hout : s(u, v) ∈ T.outerTriangle.edges
    · rw [T.outerTriangle_def, OrientedTriangle.mk_mem_edges_iff,
        OrientedTriangle.hasDirectedEdge_ofVec, OrientedTriangle.hasDirectedEdge_ofVec] at hout
      rcases hout with ⟨i, hi1, hi2⟩ | ⟨i, hi1, hi2⟩
      · subst hi1 hi2; exact (T.outer_edge_count i).1
      · subst hi1 hi2
        have h0 := (T.outer_edge_count i).2
        have hp : 0 < (T.tris.filter
            (fun t ↦ t.hasDirectedEdge (T.outer (i + 1)) (T.outer i))).card :=
          Finset.card_pos.mpr ⟨t₁, Finset.mem_filter.mpr ⟨h1, he1⟩⟩
        omega
    · have hout' : s(u, v) ∉ (OrientedTriangle.ofVec T.outer T.outer_inj).edges :=
        T.outerTriangle_def ▸ hout
      exact ((T.interior_edge_count s(u, v) heE hout').2 u v rfl).1
  rcases Finset.card_eq_one.mp hcard with ⟨t0, ht0⟩
  have hm1 : t₁ ∈ ({t0} : Finset (OrientedTriangle V)) := ht0 ▸ Finset.mem_filter.mpr ⟨h1, he1⟩
  have hm2 : t₂ ∈ ({t0} : Finset (OrientedTriangle V)) := ht0 ▸ Finset.mem_filter.mpr ⟨h2, he2⟩
  exact (Finset.mem_singleton.mp hm1).trans (Finset.mem_singleton.mp hm2).symm

/-- Two `StrictTriangulation`s with the same outer boundary and the same interior triangles are
equal (`main-en.tex` L217, L310). -/
theorem extStrictTriangulation {V : Type*} [Fintype V] [DecidableEq V]
    {T₁ T₂ : StrictTriangulation V} (hout : T₁.outer = T₂.outer) (htris : T₁.tris = T₂.tris) :
    T₁ = T₂ := by
  have hout_tri : T₁.outerTriangle = T₂.outerTriangle := by
    rw [StrictTriangulation.outerTriangle_def, StrictTriangulation.outerTriangle_def]
    cases T₁; cases T₂; dsimp at hout; subst hout; rfl
  have hedges : T₁.edges = T₂.edges := by
    ext e
    rw [strictTriangulation_mem_edges_iff, strictTriangulation_mem_edges_iff, hout_tri, htris]
  cases T₁; cases T₂; dsimp at hout htris hedges; subst hout htris hedges; rfl

private lemma card_filter_insert_of_notMem {α : Type*} [DecidableEq α]
    (P : α → Prop) [DecidablePred P] {a : α} {s : Finset α} (ha : a ∉ s) :
    ((insert a s).filter P).card = (if P a then 1 else 0) + (s.filter P).card := by
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (fun hm ↦ ha (Finset.mem_of_mem_filter _ hm))]; omega
  · omega

private lemma mem_mk_edges_cases {V : Type*} [DecidableEq V] {e : Sym2 V} {x y z : V}
    (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x)
    (hmem : e ∈ (OrientedTriangle.mk x y z hxy hyz hzx).edges) :
    e = s(x, y) ∨ e = s(y, z) ∨ e = s(z, x) := by
  rcases e with ⟨a, b⟩
  simp only [OrientedTriangle.mk_mem_edges_iff, OrientedTriangle.hasDirectedEdge_mk,
    Sym2.eq_iff] at hmem ⊢
  tauto

/-- Construct the flipped `StrictTriangulation` obtained from `T` by replacing interior triangles
`(u, v, w)` and `(u, w, z)` with `(u, v, z)` and `(v, w, z)` whenever `s(v, z) ∉ T.edges`. -/
def flipStrictTriangulation {V : Type*} [Fintype V] [DecidableEq V]
    (T : StrictTriangulation V) (u v w z : V)
    (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u) (hwz : w ≠ z) (hzu : z ≠ u) (hvz : v ≠ z)
    (ht1 : OrientedTriangle.mk u v w huv hvw hwu ∈ T.tris)
    (ht2 : OrientedTriangle.mk u w z hwu.symm hwz hzu ∈ T.tris)
    (hnot : s(v, z) ∉ T.edges) : StrictTriangulation V := by
  let t1 := OrientedTriangle.mk u v w huv hvw hwu
  let t2 := OrientedTriangle.mk u w z hwu.symm hwz hzu
  let t1' := OrientedTriangle.mk u v z huv hvz hzu
  let t2' := OrientedTriangle.mk v w z hvw hwz hvz.symm
  let R := (T.tris.erase t1).erase t2
  let tris' := insert t1' (insert t2' R)
  let edges' := insert s(v, z) (T.edges.erase s(u, w))
  have ht12 : t1 ≠ t2 := fun h ↦ by
    have hd : t2.hasDirectedEdge u v := h ▸ (by simp [t1] : t1.hasDirectedEdge u v)
    simp [t2, hvw, hwu.symm, hzu.symm] at hd
  have ht12' : t1' ≠ t2' := fun h ↦ by
    have hd : t2'.hasDirectedEdge u v := h ▸ (by simp [t1'] : t1'.hasDirectedEdge u v)
    simp [t2', huv, hwu.symm, hzu.symm] at hd
  have ht1'_not : t1' ∉ T.tris := fun hm ↦ hnot (T.tri_edges_subset t1' hm (by simp [t1']))
  have ht2'_not : t2' ∉ T.tris := fun hm ↦ hnot (T.tri_edges_subset t2' hm (by simp [t2']))
  have ht1'_notR : t1' ∉ insert t2' R := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨ht12', fun hm ↦ ht1'_not (Finset.erase_subset _ _ (Finset.erase_subset _ _ hm))⟩
  have ht2'_notR : t2' ∉ R :=
    fun hm ↦ ht2'_not (Finset.erase_subset _ _ (Finset.erase_subset _ _ hm))
  have huw_in : s(u, w) ∈ T.edges := T.tri_edges_subset t2 ht2 (by simp [t2])
  have huw_not_out : s(u, w) ∉ (OrientedTriangle.ofVec T.outer T.outer_inj).edges := fun hm ↦ by
    rw [OrientedTriangle.mk_mem_edges_iff, OrientedTriangle.hasDirectedEdge_ofVec,
      OrientedTriangle.hasDirectedEdge_ofVec] at hm
    rcases hm with ⟨i, hi1, hi2⟩ | ⟨i, hi1, hi2⟩
    · have h0 := (T.outer_edge_count i).2
      have hp : 0 < (T.tris.filter
          (fun t ↦ t.hasDirectedEdge (T.outer (i + 1)) (T.outer i))).card :=
        Finset.card_pos.mpr ⟨t1, Finset.mem_filter.mpr ⟨ht1, by rw [hi1, hi2]; simp [t1]⟩⟩
      omega
    · have h0 := (T.outer_edge_count i).2
      have hp : 0 < (T.tris.filter
          (fun t ↦ t.hasDirectedEdge (T.outer (i + 1)) (T.outer i))).card :=
        Finset.card_pos.mpr ⟨t2, Finset.mem_filter.mpr ⟨ht2, by rw [hi1, hi2]; simp [t2]⟩⟩
      omega
  have hvz_not_out : s(v, z) ∉ (OrientedTriangle.ofVec T.outer T.outer_inj).edges :=
    fun hm ↦ hnot (T.outer_edges_subset hm)
  have hT_decomp : T.tris = insert t1 (insert t2 R) := by
    have ht2_mem : t2 ∈ T.tris.erase t1 := Finset.mem_erase.mpr ⟨ht12.symm, ht2⟩
    rw [Finset.insert_erase ht2_mem, Finset.insert_erase ht1]
  have hcnt_add : ∀ {a b : OrientedTriangle V} (hab : a ∉ insert b R) (hbR : b ∉ R) (x y : V),
      ((insert a (insert b R)).filter (fun t ↦ t.hasDirectedEdge x y)).card =
        (if a.hasDirectedEdge x y then 1 else 0) + (if b.hasDirectedEdge x y then 1 else 0) +
          (R.filter (fun t ↦ t.hasDirectedEdge x y)).card := fun {a b} hab hbR x y ↦ by
    rw [card_filter_insert_of_notMem _ hab, card_filter_insert_of_notMem _ hbR, add_assoc]
  have ht1_not_ins : t1 ∉ insert t2 R := by simp [R, ht12]
  have ht2_not_R : t2 ∉ R := Finset.notMem_erase t2 _
  have hdir_preserve : ∀ {x y : V}, s(x, y) ≠ s(u, w) → s(x, y) ≠ s(v, z) →
      (tris'.filter (fun t ↦ t.hasDirectedEdge x y)).card =
        (T.tris.filter (fun t ↦ t.hasDirectedEdge x y)).card := fun {x y} h1 h2 ↦ by
    have hxy_uw : ¬(x = u ∧ y = w) ∧ ¬(x = w ∧ y = u) :=
      ⟨fun ⟨hx, hy⟩ ↦ h1 (by rw [hx, hy]), fun ⟨hx, hy⟩ ↦ h1 (by rw [hx, hy, Sym2.eq_swap])⟩
    have hxy_vz : ¬(x = v ∧ y = z) ∧ ¬(x = z ∧ y = v) :=
      ⟨fun ⟨hx, hy⟩ ↦ h2 (by rw [hx, hy]), fun ⟨hx, hy⟩ ↦ h2 (by rw [hx, hy, Sym2.eq_swap])⟩
    rw [show tris' = insert t1' (insert t2' R) from rfl, hcnt_add ht1'_notR ht2'_notR x y,
      hT_decomp, hcnt_add ht1_not_ins ht2_not_R x y]
    have hb_eq : (if t1'.hasDirectedEdge x y then 1 else 0) +
        (if t2'.hasDirectedEdge x y then 1 else 0) =
        (if t1.hasDirectedEdge x y then 1 else 0) +
        (if t2.hasDirectedEdge x y then 1 else 0) := by
      have hprop : ∀ (A B C D : Prop) [Decidable A] [Decidable B] [Decidable C] [Decidable D],
          ¬(A ∧ B) → ¬(C ∧ D) → ¬(A ∧ C) → ¬(B ∧ D) →
          (if A ∨ B then 1 else 0) + (if C ∨ D then 1 else 0) =
            (if A ∨ C then 1 else 0) + (if D ∨ B then 1 else 0) := by
        intro A B C D _ _ _ _ h1 h2 h3 h4
        by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;> by_cases hD : D <;> simp_all
      simp only [t1, t2, t1', t2', OrientedTriangle.hasDirectedEdge_mk,
        hxy_uw.1, hxy_uw.2, hxy_vz.1, hxy_vz.2, false_or, or_false]
      exact hprop (x = u ∧ y = v) (x = z ∧ y = u) (x = v ∧ y = w) (x = w ∧ y = z)
        (fun ⟨⟨hx1, _⟩, ⟨hx2, _⟩⟩ ↦ hzu (hx2.symm.trans hx1))
        (fun ⟨⟨hx1, _⟩, ⟨hx2, _⟩⟩ ↦ hvw (hx1.symm.trans hx2))
        (fun ⟨⟨hx1, _⟩, ⟨hx2, _⟩⟩ ↦ huv (hx1.symm.trans hx2))
        (fun ⟨⟨hx1, _⟩, ⟨hx2, _⟩⟩ ↦ hwz (hx2.symm.trans hx1))
    omega
  have hnot_uw : ∀ x y : V, (x ≠ u ∧ x ≠ w) ∨ (y ≠ u ∧ y ≠ w) → s(x, y) ≠ s(u, w) := by
    intro x y hxy heq
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  refine
    { outer := T.outer
      outer_inj := T.outer_inj
      edges := edges'
      tris := tris'
      outer_edges_subset := fun e he ↦ Finset.mem_insert_of_mem <|
        Finset.mem_erase.mpr ⟨fun heq ↦ huw_not_out (heq ▸ he), T.outer_edges_subset he⟩
      tri_edges_subset := fun t ht e het ↦ ?_
      outer_edge_count := fun i ↦ ?_
      interior_edge_count := fun e he hout ↦ ?_
      euler_rel := ?_ }
  · simp only [tris', Finset.mem_insert] at ht
    rcases ht with rfl | rfl | htR
    · rcases mem_mk_edges_cases huv hvz hzu het with rfl | rfl | rfl
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨hnot_uw u v (Or.inr ⟨huv.symm, hvw⟩), T.tri_edges_subset t1 ht1 (by simp [t1])⟩)
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨hnot_uw z u (Or.inl ⟨hzu, hwz.symm⟩), T.tri_edges_subset t2 ht2 (by simp [t2])⟩)
    · rcases mem_mk_edges_cases hvw hwz hvz.symm het with rfl | rfl | rfl
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨hnot_uw v w (Or.inl ⟨huv.symm, hvw⟩), T.tri_edges_subset t1 ht1 (by simp [t1])⟩)
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨hnot_uw w z (Or.inr ⟨hzu, hwz.symm⟩), T.tri_edges_subset t2 ht2 (by simp [t2])⟩)
      · rw [Sym2.eq_swap]; exact Finset.mem_insert_self _ _
    · have ht_in : t ∈ T.tris := Finset.erase_subset _ _ (Finset.erase_subset _ _ htR)
      have he_in : e ∈ T.edges := T.tri_edges_subset t ht_in het
      refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun heq ↦ ?_, he_in⟩)
      subst heq
      rcases (t.mk_mem_edges_iff u w).mp het with hd | hd
      · exact (Finset.mem_erase.mp htR).1
          (strictTriangulation_directed_edge_unique T ht_in ht2 hd (by simp [t2]))
      · exact (Finset.mem_erase.mp (Finset.mem_erase.mp htR).2).1
          (strictTriangulation_directed_edge_unique T ht_in ht1 hd (by simp [t1]))
  · have hm : s(T.outer i, T.outer (i + 1)) ∈ (OrientedTriangle.ofVec T.outer T.outer_inj).edges :=
      ((OrientedTriangle.ofVec T.outer T.outer_inj).mk_mem_edges_iff _ _).mpr
        (Or.inl ((OrientedTriangle.hasDirectedEdge_ofVec T.outer T.outer_inj _ _).mpr
          ⟨i, rfl, rfl⟩))
    have hne1 : s(T.outer i, T.outer (i + 1)) ≠ s(u, w) := fun h ↦ huw_not_out (h ▸ hm)
    have hne2 : s(T.outer i, T.outer (i + 1)) ≠ s(v, z) := fun h ↦ hvz_not_out (h ▸ hm)
    rw [hdir_preserve hne1 hne2,
      hdir_preserve (by rw [Sym2.eq_swap]; exact hne1) (by rw [Sym2.eq_swap]; exact hne2)]
    exact T.outer_edge_count i
  · simp only [edges', Finset.mem_insert, Finset.mem_erase] at he
    rcases he with rfl | ⟨hne_uw, heT⟩
    · refine ⟨by simp [Sym2.mk_isDiag_iff, hvz], fun a b hab ↦ ?_⟩
      have hR0 : ∀ x y : V, s(x, y) = s(v, z) →
          (R.filter (fun t ↦ t.hasDirectedEdge x y)).card = 0 := fun x y hxy ↦
        Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun t htR hd ↦
          hnot (hxy ▸ T.tri_edges_subset t (Finset.erase_subset _ _ (Finset.erase_subset _ _ htR))
            ((t.mk_mem_edges_iff x y).mpr (Or.inl hd))))
      have hcnt_vz : (tris'.filter (fun t ↦ t.hasDirectedEdge v z)).card = 1 ∧
          (tris'.filter (fun t ↦ t.hasDirectedEdge z v)).card = 1 := by
        rw [show tris' = insert t1' (insert t2' R) from rfl,
          hcnt_add ht1'_notR ht2'_notR v z, hcnt_add ht1'_notR ht2'_notR z v,
          hR0 v z rfl, hR0 z v Sym2.eq_swap]
        have hd1 : t1'.hasDirectedEdge v z := by simp [t1']
        have hd2 : ¬ t2'.hasDirectedEdge v z := by simp [t2', hvw, hwz.symm, hvz]
        have hd3 : ¬ t1'.hasDirectedEdge z v := t1'.not_hasDirectedEdge_swap hd1
        have hd4 : t2'.hasDirectedEdge z v := by simp [t2']
        simp [hd1, hd2, hd3, hd4]
      rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hcnt_vz, ⟨hcnt_vz.2, hcnt_vz.1⟩]
    · obtain ⟨hnd, hcnt⟩ := T.interior_edge_count e heT hout
      refine ⟨hnd, fun a b hab ↦ ?_⟩
      have hne_vz : s(a, b) ≠ s(v, z) := fun h ↦ hnot (h ▸ hab ▸ heT)
      have hne_uw' : s(a, b) ≠ s(u, w) := hab ▸ hne_uw
      rw [hdir_preserve hne_uw' hne_vz,
        hdir_preserve (by rw [Sym2.eq_swap]; exact hne_uw')
          (by rw [Sym2.eq_swap]; exact hne_vz)]
      exact hcnt a b hab
  · have hcard_e : edges'.card = T.edges.card := by
      rw [Finset.card_insert_of_notMem (fun hm ↦ hnot (Finset.mem_of_mem_erase hm)),
        Finset.card_erase_of_mem huw_in]
      exact Nat.succ_pred_eq_of_pos (Finset.card_pos.mpr ⟨_, huw_in⟩)
    have hcard_t : tris'.card = T.tris.card := by
      rw [show tris' = insert t1' (insert t2' R) from rfl, Finset.card_insert_of_notMem ht1'_notR,
        Finset.card_insert_of_notMem ht2'_notR, hT_decomp,
        Finset.card_insert_of_notMem ht1_not_ins, Finset.card_insert_of_notMem ht2_not_R]
    rw [hcard_e, hcard_t]; exact T.euler_rel

@[simp] theorem flipStrictTriangulation_outer {V : Type*} [Fintype V] [DecidableEq V]
    (T : StrictTriangulation V) (u v w z : V)
    (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u) (hwz : w ≠ z) (hzu : z ≠ u) (hvz : v ≠ z)
    (ht1 : OrientedTriangle.mk u v w huv hvw hwu ∈ T.tris)
    (ht2 : OrientedTriangle.mk u w z hwu.symm hwz hzu ∈ T.tris)
    (hnot : s(v, z) ∉ T.edges) :
    (flipStrictTriangulation T u v w z huv hvw hwu hwz hzu hvz ht1 ht2 hnot).outer = T.outer := by
  unfold flipStrictTriangulation; rfl

@[simp] theorem flipStrictTriangulation_edges {V : Type*} [Fintype V] [DecidableEq V]
    (T : StrictTriangulation V) (u v w z : V)
    (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u) (hwz : w ≠ z) (hzu : z ≠ u) (hvz : v ≠ z)
    (ht1 : OrientedTriangle.mk u v w huv hvw hwu ∈ T.tris)
    (ht2 : OrientedTriangle.mk u w z hwu.symm hwz hzu ∈ T.tris)
    (hnot : s(v, z) ∉ T.edges) :
    (flipStrictTriangulation T u v w z huv hvw hwu hwz hzu hvz ht1 ht2 hnot).edges =
      insert s(v, z) (T.edges.erase s(u, w)) := by
  unfold flipStrictTriangulation; rfl

@[simp] theorem flipStrictTriangulation_tris {V : Type*} [Fintype V] [DecidableEq V]
    (T : StrictTriangulation V) (u v w z : V)
    (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u) (hwz : w ≠ z) (hzu : z ≠ u) (hvz : v ≠ z)
    (ht1 : OrientedTriangle.mk u v w huv hvw hwu ∈ T.tris)
    (ht2 : OrientedTriangle.mk u w z hwu.symm hwz hzu ∈ T.tris)
    (hnot : s(v, z) ∉ T.edges) :
    (flipStrictTriangulation T u v w z huv hvw hwu hwz hzu hvz ht1 ht2 hnot).tris =
      insert (OrientedTriangle.mk u v z huv hvz hzu)
        (insert (OrientedTriangle.mk v w z hvw hwz hvz.symm)
          ((T.tris.erase (OrientedTriangle.mk u v w huv hvw hwu)).erase
            (OrientedTriangle.mk u w z hwu.symm hwz hzu))) := by
  unfold flipStrictTriangulation; rfl

/-- `flipStrictTriangulation` forms a valid `IsFlipPair` with `T`. -/
theorem isFlipPair_flipStrictTriangulation {V : Type*} [Fintype V] [DecidableEq V]
    (T : StrictTriangulation V) (u v w z : V)
    (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u) (hwz : w ≠ z) (hzu : z ≠ u) (hvz : v ≠ z)
    (ht1 : OrientedTriangle.mk u v w huv hvw hwu ∈ T.tris)
    (ht2 : OrientedTriangle.mk u w z hwu.symm hwz hzu ∈ T.tris)
    (hnot : s(v, z) ∉ T.edges) :
    IsFlipPair T
      (flipStrictTriangulation T u v w z huv hvw hwu hwz hzu hvz ht1 ht2 hnot) u v w z := by
  rw [isFlipPair_iff]
  let t1' := OrientedTriangle.mk u v z huv hvz hzu
  let t2' := OrientedTriangle.mk v w z hvw hwz hvz.symm
  have ht12' : t1' ≠ t2' := fun h ↦ by
    have hd : t2'.hasDirectedEdge u v := h ▸ (by simp [t1'] : t1'.hasDirectedEdge u v)
    simp [t2', huv, hwu.symm, hzu.symm] at hd
  have ht1'_not : t1' ∉ T.tris := fun hm ↦ hnot (T.tri_edges_subset t1' hm (by simp [t1']))
  have ht2'_not : t2' ∉ T.tris := fun hm ↦ hnot (T.tri_edges_subset t2' hm (by simp [t2']))
  refine ⟨huv, hvw, hwu, hwz, hzu, hvz, rfl, ht1, ht2,
    by simp [flipStrictTriangulation_tris],
    by simp [flipStrictTriangulation_tris], ?_⟩
  rw [flipStrictTriangulation_tris]
  let R := (T.tris.erase (OrientedTriangle.mk u v w huv hvw hwu)).erase
    (OrientedTriangle.mk u w z hwu.symm hwz hzu)
  have ht1'_notR : t1' ∉ insert t2' R := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨ht12', fun hm ↦ ht1'_not (Finset.erase_subset _ _ (Finset.erase_subset _ _ hm))⟩
  have ht2'_notR : t2' ∉ R :=
    fun hm ↦ ht2'_not (Finset.erase_subset _ _ (Finset.erase_subset _ _ hm))
  change R = ((insert t1' (insert t2' R)).erase t1').erase t2'
  rw [Finset.erase_insert ht1'_notR, Finset.erase_insert ht2'_notR]

/-- Uniqueness of the flip quadrilateral up to `180°` cyclic rotation
`(u, v, w, z) ↔ (w, z, u, v)`. -/
theorem quad_eq_or_rot_of_isFlipPair {V : Type*} [Fintype V] [DecidableEq V]
    {T₁ T₂ : StrictTriangulation V} {u₁ v₁ w₁ z₁ u₂ v₂ w₂ z₂ : V}
    (h1 : IsFlipPair T₁ T₂ u₁ v₁ w₁ z₁) (h2 : IsFlipPair T₁ T₂ u₂ v₂ w₂ z₂) :
    (u₂ = u₁ ∧ v₂ = v₁ ∧ w₂ = w₁ ∧ z₂ = z₁) ∨
      (u₂ = w₁ ∧ v₂ = z₁ ∧ w₂ = u₁ ∧ z₂ = v₁) := by
  have he1 := h1.inter_edges_eq_erase
  have he2 := h2.inter_edges_eq_erase
  rw [isFlipPair_iff] at h1 h2
  rcases h1 with ⟨huv1, hvw1, hwu1, hwz1, hzu1, hvz1, -, ht1a, ht1b, -, -, -⟩
  rcases h2 with ⟨huv2, hvw2, hwu2, hwz2, hzu2, hvz2, -, ht2a, ht2b, -, -, -⟩
  have huw1_in : s(u₁, w₁) ∈ T₁.edges := T₁.tri_edges_subset _ ht1b (by simp)
  have hdiag : s(u₂, w₂) = s(u₁, w₁) := by
    by_contra hne
    have hm : s(u₁, w₁) ∈ T₁.edges.erase s(u₂, w₂) := Finset.mem_erase.mpr ⟨Ne.symm hne, huw1_in⟩
    rw [← he2, he1] at hm
    exact (Finset.mem_erase.mp hm).1 rfl
  have third_vert : ∀ {a b c d : V} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
      (hbd : b ≠ d) (hda : d ≠ a),
      OrientedTriangle.mk a b c hab hbc hca = OrientedTriangle.mk a b d hab hbd hda →
      c = d := fun {a b c d} hab hbc hca hbd hda heq ↦ by
    have hd : (OrientedTriangle.mk a b d hab hbd hda).hasDirectedEdge b c :=
      heq ▸ (by simp : (OrientedTriangle.mk a b c hab hbc hca).hasDirectedEdge b c)
    simpa [hab.symm, hbd] using hd
  rcases Sym2.eq_iff.mp hdiag with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left; refine ⟨rfl, ?_, rfl, ?_⟩
    · have heq := strictTriangulation_directed_edge_unique T₁ ht2a ht1a
        (u := w₂) (v := u₂) (by simp) (by simp)
      have hc1 := OrientedTriangle.mk_cyclic w₂ u₂ v₂ hwu2 huv2 hvw2
      have hc2 := OrientedTriangle.mk_cyclic w₂ u₂ v₁ hwu1 huv1 hvw1
      exact third_vert hwu2 huv2 hvw2 huv1 hvw1 (hc1.trans (heq.trans hc2.symm))
    · have heq := strictTriangulation_directed_edge_unique T₁ ht2b ht1b
        (u := u₂) (v := w₂) (by simp) (by simp)
      exact third_vert hwu2.symm hwz2 hzu2 hwz1 hzu1 heq
  · right; refine ⟨rfl, ?_, rfl, ?_⟩
    · have heq := strictTriangulation_directed_edge_unique T₁ ht2a ht1b
        (u := w₂) (v := u₂) (by simp) (by simp)
      have hc1 := OrientedTriangle.mk_cyclic w₂ u₂ v₂ hwu2 huv2 hvw2
      exact third_vert hwu2 huv2 hvw2 hwz1 hzu1 (hc1.trans heq)
    · have heq := strictTriangulation_directed_edge_unique T₁ ht2b ht1a
        (u := u₂) (v := w₂) (by simp) (by simp)
      have hc2 := OrientedTriangle.mk_cyclic u₂ w₂ v₁ hwu1 huv1 hvw1
      exact third_vert hwu2.symm hwz2 hzu2 huv1 hvw1 (heq.trans hc2.symm)

/-! ### 3. Relabeling Along Bijections and Canonical Lexicographic Basis -/

/-- Map an `OrientedTriangle` along an equivalence `φ : V₁ ≃ V₂`. -/
noncomputable def mapOrientedTriangle {V₁ V₂ : Type*} (φ : V₁ ≃ V₂)
    (t : OrientedTriangle V₁) : OrientedTriangle V₂ :=
  let h0 := t.exists_mk
  let a := h0.choose
  let b := h0.choose_spec.choose
  let c := h0.choose_spec.choose_spec.choose
  let hab := h0.choose_spec.choose_spec.choose_spec.choose
  let hbc := h0.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let hca := h0.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  OrientedTriangle.mk (φ a) (φ b) (φ c)
    (φ.injective.ne hab) (φ.injective.ne hbc) (φ.injective.ne hca)

@[simp] theorem hasDirectedEdge_mapOrientedTriangle {V₁ V₂ : Type*} (φ : V₁ ≃ V₂)
    (t : OrientedTriangle V₁) (u v : V₂) :
    (mapOrientedTriangle φ t).hasDirectedEdge u v ↔
      t.hasDirectedEdge (φ.symm u) (φ.symm v) := by
  set h0 := t.exists_mk
  set a := h0.choose
  set b := h0.choose_spec.choose
  set c := h0.choose_spec.choose_spec.choose
  set hab := h0.choose_spec.choose_spec.choose_spec.choose
  set hbc := h0.choose_spec.choose_spec.choose_spec.choose_spec.choose
  set hca := h0.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have ht : t = OrientedTriangle.mk a b c hab hbc hca :=
    h0.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  change (OrientedTriangle.mk (φ a) (φ b) (φ c) _ _ _).hasDirectedEdge u v ↔ _
  conv_rhs => rw [ht]
  simp only [OrientedTriangle.hasDirectedEdge_mk, Equiv.symm_apply_eq]

@[simp] theorem mapOrientedTriangle_mk {V₁ V₂ : Type*} (φ : V₁ ≃ V₂) (a b c : V₁)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    mapOrientedTriangle φ (OrientedTriangle.mk a b c hab hbc hca) =
      OrientedTriangle.mk (φ a) (φ b) (φ c)
        (φ.injective.ne hab) (φ.injective.ne hbc) (φ.injective.ne hca) := by
  ext u v
  simp [Equiv.symm_apply_eq]

@[simp] theorem mapOrientedTriangle_ofVec {V₁ V₂ : Type*} (φ : V₁ ≃ V₂)
    (f : Fin 3 → V₁) (hf : Function.Injective f) :
    mapOrientedTriangle φ (OrientedTriangle.ofVec f hf) =
      OrientedTriangle.ofVec (φ ∘ f) (φ.injective.comp hf) := by
  ext u v
  simp only [hasDirectedEdge_mapOrientedTriangle, OrientedTriangle.hasDirectedEdge_ofVec,
    Function.comp_apply, Equiv.eq_symm_apply]

/-- Equivalence `OrientedTriangle V₁ ≃ OrientedTriangle V₂` induced by `φ : V₁ ≃ V₂`. -/
@[expose] noncomputable def mapOrientedTriangleEquiv {V₁ V₂ : Type*} (φ : V₁ ≃ V₂) :
    OrientedTriangle V₁ ≃ OrientedTriangle V₂ where
  toFun := mapOrientedTriangle φ
  invFun := mapOrientedTriangle φ.symm
  left_inv t := by ext u v; simp
  right_inv t := by ext u v; simp

theorem mapOrientedTriangleEquiv_apply {V₁ V₂ : Type*} (φ : V₁ ≃ V₂)
    (t : OrientedTriangle V₁) :
    mapOrientedTriangleEquiv φ t = mapOrientedTriangle φ t := rfl

theorem edges_mapOrientedTriangle {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (φ : V₁ ≃ V₂) (t : OrientedTriangle V₁) :
    (mapOrientedTriangle φ t).edges =
      t.edges.map ⟨Sym2.map φ, Sym2.map.injective φ.injective⟩ := by
  ext e
  rcases e with ⟨u, v⟩
  simp only [OrientedTriangle.mk_mem_edges_iff, hasDirectedEdge_mapOrientedTriangle,
    Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · intro h
    refine ⟨s(φ.symm u, φ.symm v), (t.mk_mem_edges_iff _ _).mpr h, ?_⟩
    simp
  · rintro ⟨⟨a, b⟩, hab, heq⟩
    have hab' := (t.mk_mem_edges_iff a b).mp hab
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa using hab'
    · simpa using hab'.symm

/-- Relabel a `StrictTriangulation` along a vertex bijection `φ : V₁ ≃ V₂`. -/
noncomputable def mapStrictTriangulation {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (φ : V₁ ≃ V₂) (T : StrictTriangulation V₁) :
    StrictTriangulation V₂ := by
  have hfilt : ∀ x y : V₂,
      ((T.tris.map (mapOrientedTriangleEquiv φ).toEmbedding).filter
        (fun t ↦ t.hasDirectedEdge x y)).card =
      (T.tris.filter (fun t ↦ t.hasDirectedEdge (φ.symm x) (φ.symm y))).card := fun x y ↦ by
    rw [Finset.filter_map, Finset.card_map]
    congr 1; ext t
    rw [Finset.mem_filter, Finset.mem_filter]
    simp [mapOrientedTriangleEquiv, Function.comp_apply]
  refine
    { outer := φ ∘ T.outer
      outer_inj := φ.injective.comp T.outer_inj
      edges := T.edges.map ⟨Sym2.map φ, Sym2.map.injective φ.injective⟩
      tris := T.tris.map (mapOrientedTriangleEquiv φ).toEmbedding
      outer_edges_subset := fun e he ↦ ?_
      tri_edges_subset := fun t ht e het ↦ ?_
      outer_edge_count := fun i ↦ ?_
      interior_edge_count := fun e he hout ↦ ?_
      euler_rel := ?_ }
  · rw [← mapOrientedTriangle_ofVec φ T.outer T.outer_inj, edges_mapOrientedTriangle] at he
    exact Finset.map_subset_map.mpr T.outer_edges_subset he
  · rcases Finset.mem_map.mp ht with ⟨t₀, ht₀, rfl⟩
    change e ∈ (mapOrientedTriangle φ t₀).edges at het
    rw [edges_mapOrientedTriangle] at het
    exact Finset.map_subset_map.mpr (T.tri_edges_subset t₀ ht₀) het
  · rw [hfilt, hfilt]
    simpa [Function.comp_apply] using T.outer_edge_count i
  · rcases Finset.mem_map.mp he with ⟨e₀, he₀, rfl⟩
    have hout₀ : e₀ ∉ (OrientedTriangle.ofVec T.outer T.outer_inj).edges := fun hm ↦ by
      apply hout
      rw [← mapOrientedTriangle_ofVec φ T.outer T.outer_inj, edges_mapOrientedTriangle]
      exact Finset.mem_map_of_mem _ hm
    obtain ⟨hnd, hcnt⟩ := T.interior_edge_count e₀ he₀ hout₀
    refine ⟨?_, fun u v huv ↦ ?_⟩
    · rcases e₀ with ⟨a, b⟩
      simp only [Function.Embedding.coeFn_mk, Sym2.map_mk, Sym2.mk_isDiag_iff] at hnd ⊢
      exact φ.injective.ne hnd
    · have he₀_eq : e₀ = s(φ.symm u, φ.symm v) := by
        apply Sym2.map.injective φ.injective
        rw [Sym2.map_mk, φ.apply_symm_apply, φ.apply_symm_apply]
        exact huv
      rw [hfilt, hfilt]
      exact hcnt (φ.symm u) (φ.symm v) he₀_eq
  · rw [Fintype.card_congr φ.symm, Finset.card_map, Finset.card_map]
    exact T.euler_rel

@[simp] theorem mapStrictTriangulation_outer {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (φ : V₁ ≃ V₂) (T : StrictTriangulation V₁) :
    (mapStrictTriangulation φ T).outer = φ ∘ T.outer := by
  unfold mapStrictTriangulation; rfl

@[simp] theorem mapStrictTriangulation_tris {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (φ : V₁ ≃ V₂) (T : StrictTriangulation V₁) :
    (mapStrictTriangulation φ T).tris = T.tris.map (mapOrientedTriangleEquiv φ).toEmbedding := by
  unfold mapStrictTriangulation; rfl

/-- `mapStrictTriangulation` preserves diagonal flip pairs. -/
theorem mapStrictTriangulation_isFlipPair {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (φ : V₁ ≃ V₂) {T₁ T₂ : StrictTriangulation V₁}
    {u v w z : V₁} (h : IsFlipPair T₁ T₂ u v w z) :
    IsFlipPair (mapStrictTriangulation φ T₁) (mapStrictTriangulation φ T₂)
      (φ u) (φ v) (φ w) (φ z) := by
  rw [isFlipPair_iff] at h ⊢
  rcases h with ⟨huv, hvw, hwu, hwz, hzu, hvz, hout, ht1, ht2, ht1', ht2', hrest⟩
  have hmem : ∀ {T : StrictTriangulation V₁} {a b c : V₁} (hab : a ≠ b) (hbc : b ≠ c)
      (hca : c ≠ a), OrientedTriangle.mk a b c hab hbc hca ∈ T.tris →
      OrientedTriangle.mk (φ a) (φ b) (φ c) (φ.injective.ne hab) (φ.injective.ne hbc)
        (φ.injective.ne hca) ∈ (mapStrictTriangulation φ T).tris :=
    fun {T a b c} hab hbc hca hm ↦ by
      rw [mapStrictTriangulation_tris, ← mapOrientedTriangle_mk φ a b c hab hbc hca]
      exact Finset.mem_map.mpr ⟨_, hm, rfl⟩
  refine ⟨φ.injective.ne huv, φ.injective.ne hvw, φ.injective.ne hwu,
    φ.injective.ne hwz, φ.injective.ne hzu, φ.injective.ne hvz,
    by simp [hout], hmem huv hvw hwu ht1, hmem hwu.symm hwz hzu ht2,
    hmem huv hvz hzu ht1', hmem hvw hwz hvz.symm ht2', ?_⟩
  ext t
  have hiff : ∀ {T : StrictTriangulation V₁} (x y : OrientedTriangle V₁),
      t ∈ ((mapStrictTriangulation φ T).tris.erase (mapOrientedTriangle φ x)).erase
        (mapOrientedTriangle φ y) ↔
      mapOrientedTriangle φ.symm t ∈ (T.tris.erase x).erase y := fun {T} x y ↦ by
    simp only [mapStrictTriangulation_tris, Finset.mem_erase, Finset.mem_map,
      Equiv.toEmbedding_apply, mapOrientedTriangleEquiv, Equiv.coe_fn_mk]
    constructor
    · rintro ⟨hne2, hne1, t₀, ht₀, rfl⟩
      have heq0 : mapOrientedTriangle φ.symm (mapOrientedTriangle φ t₀) = t₀ :=
        (mapOrientedTriangleEquiv φ).left_inv t₀
      rw [heq0]
      exact ⟨fun h ↦ hne2 (h ▸ rfl), fun h ↦ hne1 (h ▸ rfl), ht₀⟩
    · rintro ⟨hne2, hne1, ht₀⟩
      have heq1 : mapOrientedTriangle φ (mapOrientedTriangle φ.symm t) = t :=
        (mapOrientedTriangleEquiv φ).right_inv t
      exact ⟨fun h ↦ hne2 ((congrArg (mapOrientedTriangle φ.symm) h).trans
          ((mapOrientedTriangleEquiv φ).left_inv y)),
        fun h ↦ hne1 ((congrArg (mapOrientedTriangle φ.symm) h).trans
          ((mapOrientedTriangleEquiv φ).left_inv x)),
        mapOrientedTriangle φ.symm t, ht₀, heq1⟩
  rw [← mapOrientedTriangle_mk φ u v w huv hvw hwu,
    ← mapOrientedTriangle_mk φ u w z hwu.symm hwz hzu,
    ← mapOrientedTriangle_mk φ u v z huv hvz hzu,
    ← mapOrientedTriangle_mk φ v w z hvw hwz hvz.symm, hiff, hiff, hrest]

/-- The `3`-element vertex set of an `OrientedTriangle`. -/
def triVerts {V : Type*} [Fintype V] [DecidableEq V] (t : OrientedTriangle V) : Finset V :=
  Finset.univ.filter (fun u ↦ ∃ v, t.hasDirectedEdge u v)

@[simp] theorem triVerts_mk {V : Type*} [Fintype V] [DecidableEq V]
    (a b c : V) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    triVerts (OrientedTriangle.mk a b c hab hbc hca) = {a, b, c} := by
  ext u
  simp only [triVerts, Finset.mem_filter, Finset.mem_univ, true_and,
    OrientedTriangle.hasDirectedEdge_mk, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨v, ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ <;> simp
  · rintro (rfl | rfl | rfl)
    exacts [⟨b, Or.inl ⟨rfl, rfl⟩⟩, ⟨c, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩,
      ⟨a, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩]

@[simp] theorem card_triVerts {V : Type*} [Fintype V] [DecidableEq V]
    (t : OrientedTriangle V) : (triVerts t).card = 3 := by
  rcases t.exists_mk with ⟨a, b, c, hab, hbc, hca, rfl⟩
  rw [triVerts_mk, Finset.card_insert_of_notMem (by simp [hab, hca.symm]), Finset.card_pair hbc]

/-- Sorted vertex triple `(i₀, i₁, i₂)` (`i₀ < i₁ < i₂`) of `t : OrientedTriangle (Fin m)`
(`main-en.tex` Remark 2.2, L325--327). -/
def triSortedVerts {m : ℕ} (t : OrientedTriangle (Fin m)) : Fin m × Fin m × Fin m :=
  let S₀ := triVerts t
  have hc0 : S₀.card = 3 := card_triVerts t
  have h0 : S₀.Nonempty := Finset.card_pos.mp (by omega)
  let i₀ := S₀.min' h0
  let S₁ := S₀.erase i₀
  have hc1 : S₁.card = 2 := by rw [Finset.card_erase_of_mem (S₀.min'_mem h0), hc0]
  have h1 : S₁.Nonempty := Finset.card_pos.mp (by omega)
  let i₁ := S₁.min' h1
  let S₂ := S₁.erase i₁
  have hc2 : S₂.card = 1 := by rw [Finset.card_erase_of_mem (S₁.min'_mem h1), hc1]
  have h2 : S₂.Nonempty := Finset.card_pos.mp (by omega)
  (i₀, i₁, S₂.min' h2)

theorem triSortedVerts_spec {m : ℕ} (t : OrientedTriangle (Fin m)) :
    (triSortedVerts t).1 < (triSortedVerts t).2.1 ∧
      (triSortedVerts t).2.1 < (triSortedVerts t).2.2 ∧
      triVerts t = {(triSortedVerts t).1, (triSortedVerts t).2.1, (triSortedVerts t).2.2} := by
  unfold triSortedVerts
  set S₀ := triVerts t
  have hc0 : S₀.card = 3 := card_triVerts t
  have h0 : S₀.Nonempty := Finset.card_pos.mp (by omega)
  set i₀ := S₀.min' h0
  set S₁ := S₀.erase i₀
  have hc1 : S₁.card = 2 := by rw [Finset.card_erase_of_mem (S₀.min'_mem h0), hc0]
  have h1 : S₁.Nonempty := Finset.card_pos.mp (by omega)
  set i₁ := S₁.min' h1
  set S₂ := S₁.erase i₁
  have hc2 : S₂.card = 1 := by rw [Finset.card_erase_of_mem (S₁.min'_mem h1), hc1]
  have h2 : S₂.Nonempty := Finset.card_pos.mp (by omega)
  set i₂ := S₂.min' h2
  have hi1_mem : i₁ ∈ S₁ := S₁.min'_mem h1
  have hi2_mem : i₂ ∈ S₂ := S₂.min'_mem h2
  have h01 : i₀ < i₁ := Finset.min'_lt_of_mem_erase_min' S₀ h0 hi1_mem
  have h12 : i₁ < i₂ := Finset.min'_lt_of_mem_erase_min' S₁ h1 hi2_mem
  have hS2 : S₂ = {i₂} := by
    rcases Finset.card_eq_one.mp hc2 with ⟨x, hx⟩
    have : i₂ = x := Finset.mem_singleton.mp (hx ▸ hi2_mem)
    exact this ▸ hx
  have hS1 : S₁ = {i₁, i₂} := by
    rw [← Finset.insert_erase hi1_mem, show S₁.erase i₁ = S₂ from rfl, hS2]
  have hS0 : S₀ = {i₀, i₁, i₂} := by
    rw [← Finset.insert_erase (S₀.min'_mem h0), show S₀.erase i₀ = S₁ from rfl, hS1]
  exact ⟨h01, h12, hS0⟩

theorem triSortedVerts_of_lt {m : ℕ} {a b c : Fin m} (hab : a < b) (hbc : b < c)
    (t : OrientedTriangle (Fin m)) (ht : triVerts t = {a, b, c}) :
    triSortedVerts t = (a, b, c) := by
  obtain ⟨h01, h12, hset⟩ := triSortedVerts_spec t
  set i₀ := (triSortedVerts t).1
  set i₁ := (triSortedVerts t).2.1
  set i₂ := (triSortedVerts t).2.2
  rw [ht] at hset
  have hmem : ∀ x, x ∈ ({a, b, c} : Finset (Fin m)) ↔ x ∈ ({i₀, i₁, i₂} : Finset (Fin m)) :=
    Finset.ext_iff.mp hset
  have ha := (hmem a).mp (by simp); have hb := (hmem b).mp (by simp)
  have hc := (hmem c).mp (by simp); have hi0 := (hmem i₀).mpr (by simp)
  have hi1 := (hmem i₁).mpr (by simp); have hi2 := (hmem i₂).mpr (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc hi0 hi1 hi2
  have e0 : i₀ = a := by omega
  have e2 : i₂ = c := by omega
  have e1 : i₁ = b := by omega
  exact Prod.ext e0 (Prod.ext e1 e2)

theorem eq_mk_of_triSortedVerts {m : ℕ} (t : OrientedTriangle (Fin m)) :
    t = if t.hasDirectedEdge (triSortedVerts t).1 (triSortedVerts t).2.2 then
      OrientedTriangle.mk (triSortedVerts t).1 (triSortedVerts t).2.2 (triSortedVerts t).2.1
        ((triSortedVerts_spec t).1.trans (triSortedVerts_spec t).2.1).ne
        (triSortedVerts_spec t).2.1.ne' (triSortedVerts_spec t).1.ne'
    else
      OrientedTriangle.mk (triSortedVerts t).1 (triSortedVerts t).2.1 (triSortedVerts t).2.2
        (triSortedVerts_spec t).1.ne (triSortedVerts_spec t).2.1.ne
        ((triSortedVerts_spec t).1.trans (triSortedVerts_spec t).2.1).ne' := by
  have mk_eq : ∀ {x₁ y₁ z₁ x₂ y₂ z₂ : Fin m}
      (h1 : x₁ ≠ y₁) (h2 : y₁ ≠ z₁) (h3 : z₁ ≠ x₁)
      (h4 : x₂ ≠ y₂) (h5 : y₂ ≠ z₂) (h6 : z₂ ≠ x₂),
      x₁ = x₂ → y₁ = y₂ → z₁ = z₂ →
      OrientedTriangle.mk x₁ y₁ z₁ h1 h2 h3 = OrientedTriangle.mk x₂ y₂ z₂ h4 h5 h6 := by
    rintro _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl; rfl
  have step : ∀ {i₀ i₁ i₂ : Fin m} (h01 : i₀ < i₁) (h12 : i₁ < i₂)
      (b c : Fin m) (hab : i₀ ≠ b) (hbc : b ≠ c) (hca : c ≠ i₀)
      (hv : ({i₀, b, c} : Finset (Fin m)) = {i₀, i₁, i₂})
      (t₀ : OrientedTriangle (Fin m)),
      t₀ = OrientedTriangle.mk i₀ b c hab hbc hca →
      t₀ = if t₀.hasDirectedEdge i₀ i₂ then
          OrientedTriangle.mk i₀ i₂ i₁ (h01.trans h12).ne h12.ne' h01.ne'
        else
          OrientedTriangle.mk i₀ i₁ i₂ h01.ne h12.ne (h01.trans h12).ne' := by
    intro i₀ i₁ i₂ h01 h12 b c hab hbc hca hv t₀ ht₀
    subst ht₀
    have hb : b ∈ ({i₀, i₁, i₂} : Finset (Fin m)) := hv ▸ (by simp)
    have hc : c ∈ ({i₀, i₁, i₂} : Finset (Fin m)) := hv ▸ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb hc
    rcases (by omega : (b = i₁ ∧ c = i₂) ∨ (b = i₂ ∧ c = i₁)) with ⟨hb1, hc2⟩ | ⟨hb2, hc1⟩
    · have heq := mk_eq hab hbc hca h01.ne h12.ne (h01.trans h12).ne' rfl hb1 hc2
      rw [heq]
      have hnd : ¬ (OrientedTriangle.mk i₀ i₁ i₂ h01.ne h12.ne
          (h01.trans h12).ne').hasDirectedEdge i₀ i₂ := by
        rw [OrientedTriangle.hasDirectedEdge_mk]
        rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩)
        exacts [h12.ne h.symm, h01.ne h, (h01.trans h12).ne h]
      rw [ite_eq_right_iff.mpr (fun hd ↦ absurd hd hnd)]
    · have heq := mk_eq hab hbc hca (h01.trans h12).ne h12.ne' h01.ne' rfl hb2 hc1
      rw [heq]
      have hd : (OrientedTriangle.mk i₀ i₂ i₁ (h01.trans h12).ne h12.ne'
          h01.ne').hasDirectedEdge i₀ i₂ := by simp
      rw [ite_eq_left_iff.mpr (fun hnd ↦ absurd hd hnd)]
  have h := triSortedVerts_spec t
  rcases t.exists_mk with ⟨a, b, c, hab, hbc, hca, ht⟩
  have hv_set : ({a, b, c} : Finset (Fin m)) =
      {(triSortedVerts t).1, (triSortedVerts t).2.1, (triSortedVerts t).2.2} := by
    rw [← triVerts_mk a b c hab hbc hca, ← ht, h.2.2]
  have hv1 : (triSortedVerts t).1 ∈ ({a, b, c} : Finset (Fin m)) := hv_set.symm ▸ (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
  rcases hv1 with ha | hb | hc
  · exact step h.1 h.2.1 b c (ha ▸ hab) hbc (ha ▸ hca)
      (by rw [ha]; rw [ha] at hv_set; exact hv_set) t
      (ht.trans (mk_eq hab hbc hca (ha ▸ hab) hbc (ha ▸ hca) ha.symm rfl rfl))
  · have ht1 := ht.trans (OrientedTriangle.mk_cyclic a b c hab hbc hca)
    have ht' := ht1.trans (mk_eq hbc hca hab (hb ▸ hbc) hca (hb ▸ hab) hb.symm rfl rfl)
    exact step h.1 h.2.1 c a (hb ▸ hbc) hca (hb ▸ hab)
      (by rw [← triVerts_mk _ c a (hb ▸ hbc) hca (hb ▸ hab), ← ht', h.2.2]) t ht'
  · have ht1 := ht.trans ((OrientedTriangle.mk_cyclic a b c hab hbc hca).trans
      (OrientedTriangle.mk_cyclic b c a hbc hca hab))
    have ht' := ht1.trans (mk_eq hca hab hbc (hc ▸ hca) hab (hc ▸ hbc) hc.symm rfl rfl)
    exact step h.1 h.2.1 a b (hc ▸ hca) hab (hc ▸ hbc)
      (by rw [← triVerts_mk _ a b (hc ▸ hca) hab (hc ▸ hbc), ← ht', h.2.2]) t ht'

/-- Canonical natural-number code of `t : OrientedTriangle (Fin m)`, encoding the sorted triple
`(i₀, i₁, i₂)` lexicographically with a single orientation tie-breaker bit (`main-en.tex`
Remark 2.2). -/
def triCanonCode {m : ℕ} (t : OrientedTriangle (Fin m)) : ℕ :=
  let (i₀, i₁, i₂) := triSortedVerts t
  2 * (m ^ 2 * i₀.1 + m * i₁.1 + i₂.1) + (decide (t.hasDirectedEdge i₀ i₂)).toNat

theorem triCanonCode_injective {m : ℕ} : Function.Injective (@triCanonCode m) := by
  have mk_congr : ∀ {a₁ b₁ c₁ a₂ b₂ c₂ : Fin m}
      (hab1 : a₁ ≠ b₁) (hbc1 : b₁ ≠ c₁) (hca1 : c₁ ≠ a₁)
      (hab2 : a₂ ≠ b₂) (hbc2 : b₂ ≠ c₂) (hca2 : c₂ ≠ a₂),
      a₁ = a₂ → b₁ = b₂ → c₁ = c₂ →
      OrientedTriangle.mk a₁ b₁ c₁ hab1 hbc1 hca1 =
        OrientedTriangle.mk a₂ b₂ c₂ hab2 hbc2 hca2 := by
    rintro _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl; rfl
  have toNat_inj : ∀ x y : Bool, x.toNat = y.toNat → x = y := by decide
  intro t₁ t₂ heq
  set v₁ := triSortedVerts t₁
  set v₂ := triSortedVerts t₂
  set b₁ := decide (t₁.hasDirectedEdge v₁.1 v₁.2.2)
  set b₂ := decide (t₂.hasDirectedEdge v₂.1 v₂.2.2)
  change 2 * (m ^ 2 * v₁.1.1 + m * v₁.2.1.1 + v₁.2.2.1) + b₁.toNat =
    2 * (m ^ 2 * v₂.1.1 + m * v₂.2.1.1 + v₂.2.2.1) + b₂.toNat at heq
  have hb1 : b₁.toNat < 2 := Bool.toNat_lt b₁
  have hb2 : b₂.toNat < 2 := Bool.toNat_lt b₂
  have hsum : m ^ 2 * v₁.1.1 + m * v₁.2.1.1 + v₁.2.2.1 =
      m ^ 2 * v₂.1.1 + m * v₂.2.1.1 + v₂.2.2.1 := by omega
  have hbit : b₁ = b₂ := toNat_inj b₁ b₂ (by omega)
  have hi2 : v₁.2.2 = v₂.2.2 := by
    have hmod := congrArg (· % m) hsum
    have l1 : (m ^ 2 * v₁.1.1 + m * v₁.2.1.1 + v₁.2.2.1) % m = v₁.2.2.1 := by
      rw [show m ^ 2 * v₁.1.1 + m * v₁.2.1.1 + v₁.2.2.1 =
        v₁.2.2.1 + m * (m * v₁.1.1 + v₁.2.1.1) by ring, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt v₁.2.2.2]
    have l2 : (m ^ 2 * v₂.1.1 + m * v₂.2.1.1 + v₂.2.2.1) % m = v₂.2.2.1 := by
      rw [show m ^ 2 * v₂.1.1 + m * v₂.2.1.1 + v₂.2.2.1 =
        v₂.2.2.1 + m * (m * v₂.1.1 + v₂.2.1.1) by ring, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt v₂.2.2.2]
    exact Fin.ext (l1.symm.trans (hmod.trans l2))
  have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) v₁.1.2
  have hsum1 : m * v₁.1.1 + v₁.2.1.1 = m * v₂.1.1 + v₂.2.1.1 := by
    rw [hi2] at hsum; nlinarith
  have hi1 : v₁.2.1 = v₂.2.1 := by
    have hmod := congrArg (· % m) hsum1
    rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt v₁.2.1.2,
      Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt v₂.2.1.2] at hmod
    exact Fin.ext hmod
  have hi0 : v₁.1 = v₂.1 := by
    rw [hi1] at hsum1; exact Fin.ext (by nlinarith)
  have ht1 := eq_mk_of_triSortedVerts t₁
  have ht2 := eq_mk_of_triSortedVerts t₂
  have hdir : t₁.hasDirectedEdge v₁.1 v₁.2.2 ↔ t₂.hasDirectedEdge v₂.1 v₂.2.2 := by
    simpa [b₁, b₂, decide_eq_decide] using hbit
  by_cases hd : t₁.hasDirectedEdge v₁.1 v₁.2.2
  · have hd2 := hdir.mp hd
    rw [ht1, ht2, ite_eq_left_iff.mpr (fun h ↦ absurd hd h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hd2 h)]
    exact mk_congr _ _ _ _ _ _ hi0 hi2 hi1
  · have hd2 : ¬ t₂.hasDirectedEdge v₂.1 v₂.2.2 := fun h ↦ hd (hdir.mpr h)
    rw [ht1, ht2, ite_eq_right_iff.mpr (fun h ↦ absurd h hd),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hd2)]
    exact mk_congr _ _ _ _ _ _ hi0 hi1 hi2

/-- Comparison of `triCanonCode` matches lexicographic order on `(i₀, i₁, i₂)` whenever the
vertex sets differ (`main-en.tex` Remark 2.2, L325--327). -/
theorem triCanonCode_lt_iff_lex {m : ℕ} {t₁ t₂ : OrientedTriangle (Fin m)}
    (hne : triSortedVerts t₁ ≠ triSortedVerts t₂) :
    triCanonCode t₁ < triCanonCode t₂ ↔
      (triSortedVerts t₁).1 < (triSortedVerts t₂).1 ∨
        ((triSortedVerts t₁).1 = (triSortedVerts t₂).1 ∧
          ((triSortedVerts t₁).2.1 < (triSortedVerts t₂).2.1 ∨
            ((triSortedVerts t₁).2.1 = (triSortedVerts t₂).2.1 ∧
              (triSortedVerts t₁).2.2 < (triSortedVerts t₂).2.2))) := by
  set v₁ := triSortedVerts t₁
  set v₂ := triSortedVerts t₂
  set b₁ := (decide (t₁.hasDirectedEdge v₁.1 v₁.2.2)).toNat
  set b₂ := (decide (t₂.hasDirectedEdge v₂.1 v₂.2.2)).toNat
  change 2 * (m ^ 2 * v₁.1.1 + m * v₁.2.1.1 + v₁.2.2.1) + b₁ <
    2 * (m ^ 2 * v₂.1.1 + m * v₂.2.1.1 + v₂.2.2.1) + b₂ ↔ _
  have hb1 : b₁ < 2 := Bool.toNat_lt _
  have hb2 : b₂ < 2 := Bool.toNat_lt _
  have h1a := v₁.2.1.2; have h1b := v₁.2.2.2
  have h2a := v₂.2.1.2; have h2b := v₂.2.2.2
  simp only [Fin.lt_def, Fin.ext_iff]
  rcases lt_trichotomy v₁.1.1 v₂.1.1 with h0 | h0 | h0
  · refine ⟨fun _ ↦ Or.inl h0, fun _ ↦ ?_⟩
    have : m ^ 2 * (v₁.1.1 + 1) ≤ m ^ 2 * v₂.1.1 := Nat.mul_le_mul_left _ h0
    nlinarith
  · rcases lt_trichotomy v₁.2.1.1 v₂.2.1.1 with h1 | h1 | h1
    · refine ⟨fun _ ↦ Or.inr ⟨h0, Or.inl h1⟩, fun _ ↦ ?_⟩
      rw [h0]
      have : m * (v₁.2.1.1 + 1) ≤ m * v₂.2.1.1 := Nat.mul_le_mul_left _ h1
      nlinarith
    · rcases lt_trichotomy v₁.2.2.1 v₂.2.2.1 with h2 | h2 | h2
      · refine ⟨fun _ ↦ Or.inr ⟨h0, Or.inr ⟨h1, h2⟩⟩, fun _ ↦ ?_⟩
        rw [h0, h1]; omega
      · exfalso; exact hne (Prod.ext (Fin.ext h0) (Prod.ext (Fin.ext h1) (Fin.ext h2)))
      · refine ⟨fun h ↦ ?_, fun h ↦ by omega⟩
        rw [h0, h1] at h; omega
    · refine ⟨fun h ↦ ?_, fun h ↦ by omega⟩
      rw [h0] at h
      have : m * (v₂.2.1.1 + 1) ≤ m * v₁.2.1.1 := Nat.mul_le_mul_left _ h1
      nlinarith
  · refine ⟨fun h ↦ ?_, fun h ↦ by omega⟩
    have : m ^ 2 * (v₂.1.1 + 1) ≤ m ^ 2 * v₁.1.1 := Nat.mul_le_mul_left _ h0
    nlinarith

/-! ### 4. Strict Triangulations with Fixed Outer Boundary and Lexicographic Basis -/

/-- The standard outer boundary triangle `(0, 1, 2)` in `Fin (n + 3)`. -/
@[expose] def stdOuter (n : ℕ) : Fin 3 → Fin (n + 3) := fun i ↦ ⟨i.1, by omega⟩

theorem stdOuter_apply (n : ℕ) (i : Fin 3) : stdOuter n i = ⟨i.1, by omega⟩ := rfl

theorem stdOuter_injective (n : ℕ) : Function.Injective (stdOuter n) := fun i j h ↦ by
  simp only [stdOuter, Fin.ext_iff] at h; exact Fin.ext h

/-- A strict triangulation on `Fin (n + 3)` with prescribed outer boundary `outer`
(`main-en.tex` Section 1.3.2 & Section 2). -/
@[ext] structure FlipTriangulation (n : ℕ) (outer : Fin 3 → Fin (n + 3)) where
  /-- The underlying `StrictTriangulation (Fin (n + 3))`. -/
  tri : StrictTriangulation (Fin (n + 3))
  /-- Compatibility with the fixed outer boundary map `outer`. -/
  outer_eq : tri.outer = outer

instance instDecidableEqFlipTriangulation {n : ℕ} {outer : Fin 3 → Fin (n + 3)} :
    DecidableEq (FlipTriangulation n outer) := fun H₁ H₂ ↦
  decidable_of_iff (H₁.tri.tris = H₂.tri.tris)
    ⟨fun h ↦ FlipTriangulation.ext (extStrictTriangulation (H₁.outer_eq.trans H₂.outer_eq.symm) h),
     fun h ↦ congrArg (fun H ↦ H.tri.tris) h⟩

/-- The lexicographically ordered basis `f_H : Fin (2 * n + 1) ≃ H.tri.tris` of interior
triangles (`main-en.tex` Remark 2.2, L325--329). -/
noncomputable def triBasisEquiv {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    (H : FlipTriangulation n outer) : Fin (2 * n + 1) ≃ ↥H.tri.tris := by
  let emb : OrientedTriangle (Fin (n + 3)) ↪ ℕ := ⟨triCanonCode, triCanonCode_injective⟩
  let S : Finset ℕ := H.tri.tris.map emb
  have hS : S.card = 2 * n + 1 := by
    rw [Finset.card_map]
    exact H.tri.card_tris_add_three (Fintype.card_fin (n + 3))
  let oiso := S.orderIsoOfFin hS
  refine oiso.toEquiv.trans
    { toFun := fun x ↦ ⟨(Finset.mem_map.mp x.2).choose, (Finset.mem_map.mp x.2).choose_spec.1⟩
      invFun := fun t ↦ ⟨emb t.1, Finset.mem_map_of_mem emb t.2⟩
      left_inv := fun x ↦ Subtype.ext (Finset.mem_map.mp x.2).choose_spec.2
      right_inv := fun t ↦ Subtype.ext (emb.injective
        (Finset.mem_map.mp (Finset.mem_map_of_mem emb t.2)).choose_spec.2) }

/-- `triBasisEquiv H` strictly orders basis elements by `triCanonCode`. -/
theorem triBasisEquiv_strictMono {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    (H : FlipTriangulation n outer) :
    StrictMono (fun k : Fin (2 * n + 1) ↦ triCanonCode (triBasisEquiv H k).1) := by
  intro a b hab
  unfold triBasisEquiv
  set emb : OrientedTriangle (Fin (n + 3)) ↪ ℕ := ⟨triCanonCode, triCanonCode_injective⟩
  set S : Finset ℕ := H.tri.tris.map emb
  have hS : S.card = 2 * n + 1 :=
    (Finset.card_map _).trans (H.tri.card_tris_add_three (Fintype.card_fin (n + 3)))
  have h1 : emb (Finset.mem_map.mp (S.orderIsoOfFin hS a).2).choose =
      (S.orderIsoOfFin hS a).1 :=
    (Finset.mem_map.mp (S.orderIsoOfFin hS a).2).choose_spec.2
  have h2 : emb (Finset.mem_map.mp (S.orderIsoOfFin hS b).2).choose =
      (S.orderIsoOfFin hS b).1 :=
    (Finset.mem_map.mp (S.orderIsoOfFin hS b).2).choose_spec.2
  change emb (Finset.mem_map.mp (S.orderIsoOfFin hS a).2).choose <
    emb (Finset.mem_map.mp (S.orderIsoOfFin hS b).2).choose
  rw [h1, h2]
  exact (S.orderIsoOfFin hS).strictMono hab

private lemma strictMono_fin_endo_eq_id {m : ℕ} (e : Fin m → Fin m) (he : StrictMono e) :
    ∀ k : Fin m, e k = k := by
  have hge : ∀ i : ℕ, (hi : i < m) → i ≤ (e ⟨i, hi⟩).1 := fun i ↦ by
    induction i with
    | zero => intro _; exact Nat.zero_le _
    | succ i ih =>
      intro hi
      have hlt : e ⟨i, by omega⟩ < e ⟨i + 1, hi⟩ := he (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
      have := ih (by omega)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt this hlt)
  have hle : ∀ d i : ℕ, d = m - 1 - i → (hi : i < m) → (e ⟨i, hi⟩).1 ≤ i := fun d ↦ by
    induction d with
    | zero =>
      intro i hd hi
      have := (e ⟨i, hi⟩).2
      omega
    | succ d ih =>
      intro i hd hi
      have hi1 : i + 1 < m := by omega
      have hlt : (e ⟨i, hi⟩).1 < (e ⟨i + 1, hi1⟩).1 := he (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
      have hnext := ih (i + 1) (by omega) hi1
      omega
  intro ⟨i, hi⟩
  exact Fin.ext (le_antisymm (hle (m - 1 - i) i rfl hi) (hge i hi))

private lemma eq_of_strictMono_comp_fin {m : ℕ} {α : Type*} (g : α → ℕ)
    (B : Fin m ≃ α) (hB : StrictMono (fun k ↦ g (B k)))
    (f : Fin m → α) (hf : StrictMono (fun k ↦ g (f k))) :
    f = ⇑B := by
  let e : Fin m → Fin m := fun k ↦ B.symm (f k)
  have he_mono : StrictMono e := fun a b hab ↦ by
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hlt
    · have hf_eq : f b = f a := B.symm.injective heq
      exact (hf hab).ne (congrArg g hf_eq.symm)
    · have hlt' := hB hlt
      change g (B (B.symm (f b))) < g (B (B.symm (f a))) at hlt'
      rw [B.apply_symm_apply (f b), B.apply_symm_apply (f a)] at hlt'
      exact lt_asymm (hf hab) hlt'
  funext k
  have hk : B.symm (f k) = k := strictMono_fin_endo_eq_id e he_mono k
  exact (B.apply_symm_apply (f k)).symm.trans (congrArg B hk)

/-- Any strictly increasing enumeration `f : Fin (2 * n + 1) → H.tri.tris` wrt `triCanonCode`
coincides identically with `triBasisEquiv H`. -/
theorem eq_triBasisEquiv_of_strictMono {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    (H : FlipTriangulation n outer) (f : Fin (2 * n + 1) → ↥H.tri.tris)
    (hf : StrictMono (fun k ↦ triCanonCode (f k).1)) :
    f = ⇑(triBasisEquiv H) :=
  eq_of_strictMono_comp_fin (fun x : ↥H.tri.tris ↦ triCanonCode x.1)
    (triBasisEquiv H) (triBasisEquiv_strictMono H) f hf

/-! ### 5. The Abstract Flip Groupoid $\overset{abc}{\mathcal{G}}^4_{n+3}$ (Definition 2.1) -/

/-- Single diagonal flip predicate between two `FlipTriangulation`s (`main-en.tex` L224, L244). -/
@[expose] def IsSingleFlip {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    (H₁ H₂ : FlipTriangulation n outer) : Prop :=
  ∃ u v w z : Fin (n + 3), IsFlipPair H₁.tri H₂.tri u v w z

theorem IsSingleFlip.symm {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {H₁ H₂ : FlipTriangulation n outer} (h : IsSingleFlip H₁ H₂) : IsSingleFlip H₂ H₁ := by
  rcases h with ⟨u, v, w, z, hp⟩
  exact ⟨v, w, z, u, hp.symm⟩

/-- Repaired shared-edge count for Definition 2.1 (`main-en.tex:245`): any two triangulations
related by a single diagonal flip on `n + 3` vertices share `3n + 2` edges. -/
theorem isSingleFlip_card_inter_edges {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {H₁ H₂ : FlipTriangulation n outer} (h : IsSingleFlip H₁ H₂) :
    (H₁.tri.edges ∩ H₂.tri.edges).card = 3 * n + 2 := by
  rcases h with ⟨u, v, w, z, hp⟩
  exact hp.card_inter_edges_add_three (Fintype.card_fin (n + 3))

/-- Counterexample to the literal formula `|H_i ∩ H_j| = 3n + 1` in Definition 2.1
(`main-en.tex:245`): for `n = 2` (`Fin 5`), no two strict triangulations share `3 * 2 + 1 = 7`
edges (`|H_i ∩ H_j| ≥ 8` for all pairs, while `fin5_isFlipPair` realizes `3 * 2 + 2 = 8`). -/
theorem def21_shared_edges_erratum :
    (¬ ∃ T₁ T₂ : StrictTriangulation (Fin 5), (T₁.edges ∩ T₂.edges).card = 3 * 2 + 1) ∧
      (fin5Triangulation.edges ∩ fin5FlippedTriangulation.edges).card = 3 * 2 + 2 := by
  refine ⟨?_, fin5_isFlipPair.card_inter_edges_add_three (Fintype.card_fin 5)⟩
  rintro ⟨T₁, T₂, hcard⟩
  let K5 : Finset (Sym2 (Fin 5)) := Finset.univ.filter (fun e ↦ ¬ e.IsDiag)
  have hsub : ∀ T : StrictTriangulation (Fin 5), T.edges ⊆ K5 := fun T e he ↦ by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_⟩
    by_cases hout : e ∈ (OrientedTriangle.ofVec T.outer T.outer_inj).edges
    · exact OrientedTriangle.not_isDiag_of_mem_edges hout
    · exact (T.interior_edge_count e he hout).1
  have hK5 : K5.card = 10 := by decide
  have hu : (T₁.edges ∪ T₂.edges).card ≤ 10 :=
    hK5 ▸ Finset.card_le_card (Finset.union_subset (hsub T₁) (hsub T₂))
  have hc1 : T₁.edges.card = 9 := by simpa using T₁.card_edges
  have hc2 : T₂.edges.card = 9 := by simpa using T₂.card_edges
  have hadd := Finset.card_union_add_card_inter T₁.edges T₂.edges
  omega

/-- Five triangulations `H 0, …, H 4` form a pentagon flip cycle around an injective pentagon
`v : Fin 5 → Fin (n + 3)` (`main-en.tex` Def. 2.1 Relation III, `rel:5_cycle`). -/
@[expose] def IsPentagonCycle {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    (H : Fin 5 → FlipTriangulation n outer) (v : Fin 5 → Fin (n + 3)) : Prop :=
  Function.Injective v ∧
    ∀ s : Fin 5,
      IsFlipPair (H s).tri (H (s + 1)).tri
        (v (3 * s)) (v (3 * s + 1)) (v (3 * s + 2)) (v (3 * s + 3))

/-- Four triangulations `H₀, H₁, H₂, H₃` form a commuting square of flips in disjoint pairs of
triangles (`main-en.tex` Def. 2.1 Relation IV, `rel:far_commute`). -/
@[expose] def IsDisjointFlipSquare {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    (H₀ H₁ H₂ H₃ : FlipTriangulation n outer) : Prop :=
  ∃ (u₁ v₁ w₁ z₁ u₂ v₂ w₂ z₂ : Fin (n + 3))
    (huv1 : u₁ ≠ v₁) (hvw1 : v₁ ≠ w₁) (hwu1 : w₁ ≠ u₁) (hwz1 : w₁ ≠ z₁) (hzu1 : z₁ ≠ u₁)
    (huv2 : u₂ ≠ v₂) (hvw2 : v₂ ≠ w₂) (hwu2 : w₂ ≠ u₂) (hwz2 : w₂ ≠ z₂) (hzu2 : z₂ ≠ u₂),
    Disjoint
      ({OrientedTriangle.mk u₁ v₁ w₁ huv1 hvw1 hwu1,
        OrientedTriangle.mk u₁ w₁ z₁ hwu1.symm hwz1 hzu1} :
        Finset (OrientedTriangle (Fin (n + 3))))
      {OrientedTriangle.mk u₂ v₂ w₂ huv2 hvw2 hwu2,
        OrientedTriangle.mk u₂ w₂ z₂ hwu2.symm hwz2 hzu2} ∧
    IsFlipPair H₀.tri H₁.tri u₁ v₁ w₁ z₁ ∧
    IsFlipPair H₁.tri H₃.tri u₂ v₂ w₂ z₂ ∧
    IsFlipPair H₀.tri H₂.tri u₂ v₂ w₂ z₂ ∧
    IsFlipPair H₂.tri H₃.tri u₁ v₁ w₁ z₁

/-- Composable words of elementary diagonal flips between `FlipTriangulation`s. -/
inductive FlipWord {n : ℕ} {outer : Fin 3 → Fin (n + 3)} :
    FlipTriangulation n outer → FlipTriangulation n outer → Type where
  | nil (H : FlipTriangulation n outer) : FlipWord H H
  | cons {H₁ H₂ H₃ : FlipTriangulation n outer} (h : IsSingleFlip H₁ H₂)
      (w : FlipWord H₂ H₃) : FlipWord H₁ H₃

/-- Concatenation of flip words. -/
@[expose] def FlipWord.append {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {H₁ H₂ H₃ : FlipTriangulation n outer} :
    FlipWord H₁ H₂ → FlipWord H₂ H₃ → FlipWord H₁ H₃
  | .nil _, w₂ => w₂
  | .cons h w₁, w₂ => .cons h (w₁.append w₂)

@[simp] theorem FlipWord.nil_append {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {H₁ H₂ : FlipTriangulation n outer} (w : FlipWord H₁ H₂) :
    (FlipWord.nil H₁).append w = w := rfl

@[simp] theorem FlipWord.append_nil {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {H₁ H₂ : FlipTriangulation n outer} (w : FlipWord H₁ H₂) :
    w.append (.nil H₂) = w := by
  induction w with
  | nil _ => rfl
  | cons h _ ih => exact congrArg (FlipWord.cons h) ih

theorem FlipWord.append_assoc {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {H₁ H₂ H₃ H₄ : FlipTriangulation n outer}
    (w₁ : FlipWord H₁ H₂) (w₂ : FlipWord H₂ H₃) (w₃ : FlipWord H₃ H₄) :
    (w₁.append w₂).append w₃ = w₁.append (w₂.append w₃) := by
  induction w₁ with
  | nil _ => rfl
  | cons h _ ih => exact congrArg (FlipWord.cons h) (ih w₂)

/-- Formal inverse of a `FlipWord` obtained by reversing steps via `IsSingleFlip.symm`. -/
@[expose] def FlipWord.reverse {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {H₁ H₂ : FlipTriangulation n outer} : FlipWord H₁ H₂ → FlipWord H₂ H₁
  | .nil H => .nil H
  | .cons h w => w.reverse.append (.cons h.symm (.nil _))

/-- Congruence generated by Relations II (`rel:4_cycle`), III (`rel:5_cycle`), and IV
(`rel:far_commute`) of Definition 2.1 (`main-en.tex` L248--252). -/
inductive FlipWordRel {n : ℕ} {outer : Fin 3 → Fin (n + 3)} :
    ∀ {H₁ H₂ : FlipTriangulation n outer}, FlipWord H₁ H₂ → FlipWord H₁ H₂ → Prop where
  | refl {H₁ H₂} (w : FlipWord H₁ H₂) : FlipWordRel w w
  | symm {H₁ H₂} {w₁ w₂ : FlipWord H₁ H₂} : FlipWordRel w₁ w₂ → FlipWordRel w₂ w₁
  | trans {H₁ H₂} {w₁ w₂ w₃ : FlipWord H₁ H₂} :
      FlipWordRel w₁ w₂ → FlipWordRel w₂ w₃ → FlipWordRel w₁ w₃
  | congr_append {H₁ H₂ H₃} {u₁ u₂ : FlipWord H₁ H₂} {v₁ v₂ : FlipWord H₂ H₃} :
      FlipWordRel u₁ u₂ → FlipWordRel v₁ v₂ → FlipWordRel (u₁.append v₁) (u₂.append v₂)
  | inv_cancel {H₁ H₂} (h : IsSingleFlip H₁ H₂) :
      FlipWordRel (.cons h (.cons h.symm (.nil H₁))) (.nil H₁)
  | pentagon (H : Fin 5 → FlipTriangulation n outer) (v : Fin 5 → Fin (n + 3))
      (hp : IsPentagonCycle H v) :
      FlipWordRel
        (.cons ⟨_, _, _, _, hp.2 0⟩
          (.cons ⟨_, _, _, _, hp.2 1⟩
            (.cons ⟨_, _, _, _, hp.2 2⟩
              (.cons ⟨_, _, _, _, hp.2 3⟩
                (.cons ⟨_, _, _, _, hp.2 4⟩ (.nil (H 0)))))))
        (.nil (H 0))
  | far_commute {H₀ H₁ H₂ H₃ : FlipTriangulation n outer}
      (h1 : IsSingleFlip H₀ H₁) (h2 : IsSingleFlip H₁ H₃)
      (h3 : IsSingleFlip H₀ H₂) (h4 : IsSingleFlip H₂ H₃)
      (hsq : IsDisjointFlipSquare H₀ H₁ H₂ H₃) :
      FlipWordRel (.cons h1 (.cons h2 (.nil H₃))) (.cons h3 (.cons h4 (.nil H₃)))

/-- Setoid of flip words modulo `FlipWordRel`. -/
@[expose] def flipWordSetoid {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    (H₁ H₂ : FlipTriangulation n outer) : Setoid (FlipWord H₁ H₂) where
  r := FlipWordRel
  iseqv := ⟨FlipWordRel.refl, FlipWordRel.symm, FlipWordRel.trans⟩

theorem FlipWordRel.append_reverse {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {H₁ H₂ : FlipTriangulation n outer} (w : FlipWord H₁ H₂) :
    FlipWordRel (w.append w.reverse) (.nil H₁) := by
  induction w with
  | nil H => exact .refl _
  | cons h w ih =>
    change FlipWordRel (.cons h (w.append (w.reverse.append (.cons h.symm (.nil _))))) (.nil _)
    rw [← FlipWord.append_assoc]
    have step1 : FlipWordRel
        ((FlipWord.cons h (.nil _)).append ((w.append w.reverse).append (.cons h.symm (.nil _))))
        ((FlipWord.cons h (.nil _)).append ((FlipWord.nil _).append (.cons h.symm (.nil _)))) :=
      .congr_append (.refl _) (.congr_append ih (.refl _))
    exact step1.trans (.inv_cancel h)

theorem FlipWordRel.reverse_append {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {H₁ H₂ : FlipTriangulation n outer} (w : FlipWord H₁ H₂) :
    FlipWordRel (w.reverse.append w) (.nil H₂) := by
  induction w with
  | nil H => exact .refl _
  | cons h w ih =>
    change FlipWordRel ((w.reverse.append (.cons h.symm (.nil _))).append (.cons h w)) (.nil _)
    rw [FlipWord.append_assoc]
    change FlipWordRel (w.reverse.append (.cons h.symm (.cons h w))) (.nil _)
    have hh : h.symm.symm = h := Subsingleton.elim _ _
    have hmid : FlipWordRel (.cons h.symm (.cons h w)) w := by
      rw [← hh]
      simpa [FlipWord.append] using
        FlipWordRel.congr_append (FlipWordRel.inv_cancel h.symm) (FlipWordRel.refl w)
    exact (FlipWordRel.congr_append (.refl _) hmid).trans ih

/-- Object type of the abstract flip groupoid $\overset{abc}{\mathcal{G}}^4_{n+3}$
(`main-en.tex` Definition 2.1, L241--252). -/
structure AbstractFlipGroupoid (n : ℕ) (outer : Fin 3 → Fin (n + 3)) where
  /-- Underlying strict triangulation on `Fin (n + 3)` with outer boundary `outer`. -/
  val : FlipTriangulation n outer

namespace AbstractFlipGroupoid

instance instGroupoid {n : ℕ} {outer : Fin 3 → Fin (n + 3)} :
    Groupoid (AbstractFlipGroupoid n outer) where
  Hom X Y := Quotient (flipWordSetoid X.val Y.val)
  id X := ⟦.nil X.val⟧
  comp := Quotient.lift₂ (fun u v ↦ ⟦u.append v⟧)
    (fun _ _ _ _ hu hv ↦ Quotient.sound (FlipWordRel.congr_append hu hv))
  id_comp := Quotient.ind fun _ ↦ rfl
  comp_id := Quotient.ind fun w ↦ congrArg Quotient.mk'' w.append_nil
  assoc := Quotient.ind fun u ↦ Quotient.ind fun v ↦ Quotient.ind fun w ↦
    congrArg Quotient.mk'' (u.append_assoc v w)
  inv := Quotient.lift (fun w ↦ ⟦w.reverse⟧) fun u v (huv : FlipWordRel u v) ↦ by
    have h1 : FlipWordRel (u.reverse.append (u.append v.reverse)) v.reverse := by
      rw [← FlipWord.append_assoc]
      simpa using FlipWordRel.congr_append (FlipWordRel.reverse_append u) (.refl v.reverse)
    have h2 : FlipWordRel (u.reverse.append (v.append v.reverse)) u.reverse := by
      simpa [FlipWord.append_nil] using
        FlipWordRel.congr_append (.refl u.reverse) (FlipWordRel.append_reverse v)
    exact Quotient.sound (h2.symm.trans
      ((FlipWordRel.congr_append (.refl u.reverse)
        (FlipWordRel.congr_append huv.symm (.refl v.reverse))).trans h1))
  inv_comp := Quotient.ind fun w ↦ Quotient.sound (FlipWordRel.reverse_append w)
  comp_inv := Quotient.ind fun w ↦ Quotient.sound (FlipWordRel.append_reverse w)

/-- Projection of a `FlipWord` to a morphism in `AbstractFlipGroupoid n outer`. -/
@[expose] def ofWord {n : ℕ} {outer : Fin 3 → Fin (n + 3)} {H₁ H₂ : FlipTriangulation n outer}
    (w : FlipWord H₁ H₂) : (⟨H₁⟩ : AbstractFlipGroupoid n outer) ⟶ ⟨H₂⟩ := ⟦w⟧

@[simp] theorem ofWord_nil {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    (H : FlipTriangulation n outer) :
    ofWord (.nil H) = 𝟙 (⟨H⟩ : AbstractFlipGroupoid n outer) := rfl

@[simp] theorem ofWord_append {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {H₁ H₂ H₃ : FlipTriangulation n outer} (w₁ : FlipWord H₁ H₂) (w₂ : FlipWord H₂ H₃) :
    ofWord (w₁.append w₂) = ofWord w₁ ≫ ofWord w₂ := rfl

/-- Elementary diagonal flip generator $g^{H_1}_{H_2}$ (`main-en.tex` Def. 2.1). -/
@[expose] def flipGen {n : ℕ} {outer : Fin 3 → Fin (n + 3)} {H₁ H₂ : FlipTriangulation n outer}
    (h : IsSingleFlip H₁ H₂) : (⟨H₁⟩ : AbstractFlipGroupoid n outer) ⟶ ⟨H₂⟩ :=
  ofWord (.cons h (.nil H₂))

@[simp] theorem ofWord_cons {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {H₁ H₂ H₃ : FlipTriangulation n outer} (h : IsSingleFlip H₁ H₂) (w : FlipWord H₂ H₃) :
    ofWord (.cons h w) = flipGen h ≫ ofWord w := rfl

/-- Relation II (`rel:4_cycle`, `main-en.tex` L250):
$g^{H_1}_{H_2} g^{H_2}_{H_1} = g^{H_1}_{H_1}$. -/
@[simp] theorem rel_inv_cancel {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {H₁ H₂ : FlipTriangulation n outer} (h : IsSingleFlip H₁ H₂) :
    flipGen h ≫ flipGen h.symm = 𝟙 (⟨H₁⟩ : AbstractFlipGroupoid n outer) :=
  Quotient.sound (FlipWordRel.inv_cancel h)

@[simp] theorem inv_flipGen {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {H₁ H₂ : FlipTriangulation n outer} (h : IsSingleFlip H₁ H₂) :
    Groupoid.inv (flipGen h) = flipGen h.symm := rfl

/-- Relation III (`rel:5_cycle`, `main-en.tex` L251): pentagon relation around a `5`-cycle. -/
theorem rel_pentagon {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    (H : Fin 5 → FlipTriangulation n outer) (v : Fin 5 → Fin (n + 3))
    (hp : IsPentagonCycle H v) :
    flipGen ⟨_, _, _, _, hp.2 0⟩ ≫ flipGen ⟨_, _, _, _, hp.2 1⟩ ≫
      flipGen ⟨_, _, _, _, hp.2 2⟩ ≫ flipGen ⟨_, _, _, _, hp.2 3⟩ ≫
      flipGen ⟨_, _, _, _, hp.2 4⟩ = 𝟙 (⟨H 0⟩ : AbstractFlipGroupoid n outer) :=
  Quotient.sound (FlipWordRel.pentagon H v hp)

/-- Relation IV (`rel:far_commute`, `main-en.tex` L252): far commutativity in disjoint pairs of
triangles. -/
theorem rel_far_commute {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {H₀ H₁ H₂ H₃ : FlipTriangulation n outer}
    (h1 : IsSingleFlip H₀ H₁) (h2 : IsSingleFlip H₁ H₃)
    (h3 : IsSingleFlip H₀ H₂) (h4 : IsSingleFlip H₂ H₃)
    (hsq : IsDisjointFlipSquare H₀ H₁ H₂ H₃) :
    flipGen h1 ≫ flipGen h2 = flipGen h3 ≫ flipGen h4 :=
  Quotient.sound (FlipWordRel.far_commute h1 h2 h3 h4 hsq)

/-- Evaluate a `FlipWord` in a category `C` given object and generator assignments. -/
@[expose] def evalFlipWord {n : ℕ} {outer : Fin 3 → Fin (n + 3)} {C : Type*} [Category* C]
    (objMap : FlipTriangulation n outer → C)
    (flipMap : ∀ {H₁ H₂ : FlipTriangulation n outer},
      IsSingleFlip H₁ H₂ → (objMap H₁ ⟶ objMap H₂)) :
    ∀ {H₁ H₂ : FlipTriangulation n outer}, FlipWord H₁ H₂ → (objMap H₁ ⟶ objMap H₂)
  | _, _, .nil H => 𝟙 (objMap H)
  | _, _, .cons h w => flipMap h ≫ evalFlipWord objMap flipMap w

theorem evalFlipWord_append {n : ℕ} {outer : Fin 3 → Fin (n + 3)} {C : Type*} [Category* C]
    (objMap : FlipTriangulation n outer → C)
    (flipMap : ∀ {H₁ H₂ : FlipTriangulation n outer},
      IsSingleFlip H₁ H₂ → (objMap H₁ ⟶ objMap H₂))
    {H₁ H₂ H₃ : FlipTriangulation n outer} (w₁ : FlipWord H₁ H₂) (w₂ : FlipWord H₂ H₃) :
    evalFlipWord objMap flipMap (w₁.append w₂) =
      evalFlipWord objMap flipMap w₁ ≫ evalFlipWord objMap flipMap w₂ := by
  induction w₁ with
  | nil _ => simp [evalFlipWord]
  | cons h _ ih => simp [FlipWord.append, evalFlipWord, ih]

theorem evalFlipWord_congr {n : ℕ} {outer : Fin 3 → Fin (n + 3)} {C : Type*} [Category* C]
    (objMap : FlipTriangulation n outer → C)
    (flipMap : ∀ {H₁ H₂ : FlipTriangulation n outer},
      IsSingleFlip H₁ H₂ → (objMap H₁ ⟶ objMap H₂))
    (h_inv : ∀ {H₁ H₂} (h : IsSingleFlip H₁ H₂), flipMap h ≫ flipMap h.symm = 𝟙 (objMap H₁))
    (h_pent : ∀ (H : Fin 5 → FlipTriangulation n outer) (v : Fin 5 → Fin (n + 3))
      (hp : IsPentagonCycle H v),
      flipMap ⟨_, _, _, _, hp.2 0⟩ ≫ flipMap ⟨_, _, _, _, hp.2 1⟩ ≫
        flipMap ⟨_, _, _, _, hp.2 2⟩ ≫ flipMap ⟨_, _, _, _, hp.2 3⟩ ≫
        flipMap ⟨_, _, _, _, hp.2 4⟩ = 𝟙 (objMap (H 0)))
    (h_comm : ∀ {H₀ H₁ H₂ H₃} (h1 : IsSingleFlip H₀ H₁) (h2 : IsSingleFlip H₁ H₃)
      (h3 : IsSingleFlip H₀ H₂) (h4 : IsSingleFlip H₂ H₃),
      IsDisjointFlipSquare H₀ H₁ H₂ H₃ → flipMap h1 ≫ flipMap h2 = flipMap h3 ≫ flipMap h4)
    {H₁ H₂ : FlipTriangulation n outer} (u v : FlipWord H₁ H₂) (huv : FlipWordRel u v) :
    evalFlipWord objMap flipMap u = evalFlipWord objMap flipMap v := by
  induction huv with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | congr_append _ _ ih1 ih2 =>
    rw [evalFlipWord_append, evalFlipWord_append, ih1, ih2]
  | inv_cancel h =>
    simp [evalFlipWord, h_inv h]
  | pentagon H v hp =>
    simpa [evalFlipWord, Category.assoc] using h_pent H v hp
  | far_commute h1 h2 h3 h4 hsq =>
    simpa [evalFlipWord] using h_comm h1 h2 h3 h4 hsq

/-- Universal property of `AbstractFlipGroupoid`: any assignment on objects and single-flip
generators satisfying Relations II--IV defines a unique functor out of `AbstractFlipGroupoid`. -/
@[expose] def liftFunctor {n : ℕ} {outer : Fin 3 → Fin (n + 3)} {C : Type*} [Category* C]
    (objMap : FlipTriangulation n outer → C)
    (flipMap : ∀ {H₁ H₂ : FlipTriangulation n outer},
      IsSingleFlip H₁ H₂ → (objMap H₁ ⟶ objMap H₂))
    (h_inv : ∀ {H₁ H₂} (h : IsSingleFlip H₁ H₂), flipMap h ≫ flipMap h.symm = 𝟙 (objMap H₁))
    (h_pent : ∀ (H : Fin 5 → FlipTriangulation n outer) (v : Fin 5 → Fin (n + 3))
      (hp : IsPentagonCycle H v),
      flipMap ⟨_, _, _, _, hp.2 0⟩ ≫ flipMap ⟨_, _, _, _, hp.2 1⟩ ≫
        flipMap ⟨_, _, _, _, hp.2 2⟩ ≫ flipMap ⟨_, _, _, _, hp.2 3⟩ ≫
        flipMap ⟨_, _, _, _, hp.2 4⟩ = 𝟙 (objMap (H 0)))
    (h_comm : ∀ {H₀ H₁ H₂ H₃} (h1 : IsSingleFlip H₀ H₁) (h2 : IsSingleFlip H₁ H₃)
      (h3 : IsSingleFlip H₀ H₂) (h4 : IsSingleFlip H₂ H₃),
      IsDisjointFlipSquare H₀ H₁ H₂ H₃ → flipMap h1 ≫ flipMap h2 = flipMap h3 ≫ flipMap h4) :
    AbstractFlipGroupoid n outer ⥤ C where
  obj X := objMap X.val
  map := Quotient.lift (evalFlipWord objMap flipMap)
    (evalFlipWord_congr objMap flipMap h_inv h_pent h_comm)
  map_id _ := rfl
  map_comp := Quotient.ind fun u ↦ Quotient.ind fun v ↦ evalFlipWord_append objMap flipMap u v

@[simp] theorem liftFunctor_obj {n : ℕ} {outer : Fin 3 → Fin (n + 3)} {C : Type*} [Category* C]
    (objMap : FlipTriangulation n outer → C)
    (flipMap : ∀ {H₁ H₂ : FlipTriangulation n outer},
      IsSingleFlip H₁ H₂ → (objMap H₁ ⟶ objMap H₂))
    (h_inv) (h_pent) (h_comm) (H : FlipTriangulation n outer) :
    (liftFunctor objMap flipMap h_inv h_pent h_comm).obj ⟨H⟩ = objMap H := rfl

@[simp] theorem liftFunctor_map_flipGen {n : ℕ} {outer : Fin 3 → Fin (n + 3)} {C : Type*}
    [Category* C] (objMap : FlipTriangulation n outer → C)
    (flipMap : ∀ {H₁ H₂ : FlipTriangulation n outer},
      IsSingleFlip H₁ H₂ → (objMap H₁ ⟶ objMap H₂))
    (h_inv) (h_pent) (h_comm) {H₁ H₂ : FlipTriangulation n outer} (h : IsSingleFlip H₁ H₂) :
    (liftFunctor objMap flipMap h_inv h_pent h_comm).map (flipGen h) = flipMap h :=
  Category.comp_id (flipMap h)

theorem liftFunctor_map_ofWord {n : ℕ} {outer : Fin 3 → Fin (n + 3)} {C : Type*} [Category* C]
    (objMap : FlipTriangulation n outer → C)
    (flipMap : ∀ {H₁ H₂ : FlipTriangulation n outer},
      IsSingleFlip H₁ H₂ → (objMap H₁ ⟶ objMap H₂))
    (h_inv) (h_pent) (h_comm) {H₁ H₂ : FlipTriangulation n outer} (w : FlipWord H₁ H₂) :
    (liftFunctor objMap flipMap h_inv h_pent h_comm).map (ofWord w) =
      evalFlipWord objMap flipMap w := rfl

/-- Relabeling functor `AbstractFlipGroupoid n outer₁ ⥤ AbstractFlipGroupoid n outer₂` induced by
a permutation `φ : Fin (n + 3) ≃ Fin (n + 3)` sending `outer₁` to `outer₂`. -/
@[expose] noncomputable def mapPermFunctor {n : ℕ} {outer₁ outer₂ : Fin 3 → Fin (n + 3)}
    (φ : Fin (n + 3) ≃ Fin (n + 3)) (hφ : φ ∘ outer₁ = outer₂) :
    AbstractFlipGroupoid n outer₁ ⥤ AbstractFlipGroupoid n outer₂ :=
  let objMap : FlipTriangulation n outer₁ → FlipTriangulation n outer₂ := fun H ↦
    ⟨mapStrictTriangulation φ H.tri, by rw [mapStrictTriangulation_outer, H.outer_eq, hφ]⟩
  have hflip : ∀ {H₁ H₂ : FlipTriangulation n outer₁},
      IsSingleFlip H₁ H₂ → IsSingleFlip (objMap H₁) (objMap H₂) := fun ⟨u, v, w, z, hp⟩ ↦
    ⟨φ u, φ v, φ w, φ z, mapStrictTriangulation_isFlipPair φ hp⟩
  liftFunctor (fun H ↦ ⟨objMap H⟩) (fun h ↦ flipGen (hflip h))
    (fun h ↦ rel_inv_cancel (hflip h))
    (fun H v hp ↦ rel_pentagon (fun s ↦ objMap (H s)) (φ ∘ v)
      ⟨φ.injective.comp hp.1, fun s ↦ mapStrictTriangulation_isFlipPair φ (hp.2 s)⟩)
    (fun h1 h2 h3 h4 ⟨u₁, v₁, w₁, z₁, u₂, v₂, w₂, z₂,
        huv1, hvw1, hwu1, hwz1, hzu1, huv2, hvw2, hwu2, hwz2, hzu2,
        hdisj, hp1, hp2, hp3, hp4⟩ ↦
      rel_far_commute (hflip h1) (hflip h2) (hflip h3) (hflip h4)
        ⟨φ u₁, φ v₁, φ w₁, φ z₁, φ u₂, φ v₂, φ w₂, φ z₂,
         φ.injective.ne huv1, φ.injective.ne hvw1, φ.injective.ne hwu1,
         φ.injective.ne hwz1, φ.injective.ne hzu1,
         φ.injective.ne huv2, φ.injective.ne hvw2, φ.injective.ne hwu2,
         φ.injective.ne hwz2, φ.injective.ne hzu2,
         by rw [← mapOrientedTriangle_mk φ u₁ v₁ w₁ huv1 hvw1 hwu1,
                ← mapOrientedTriangle_mk φ u₁ w₁ z₁ hwu1.symm hwz1 hzu1,
                ← mapOrientedTriangle_mk φ u₂ v₂ w₂ huv2 hvw2 hwu2,
                ← mapOrientedTriangle_mk φ u₂ w₂ z₂ hwu2.symm hwz2 hzu2]
            rw [Finset.disjoint_iff_ne] at hdisj ⊢
            intro a ha b hb heq
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
              exact hdisj _ (by simp) _ (by simp) ((mapOrientedTriangleEquiv φ).injective heq),
         mapStrictTriangulation_isFlipPair φ hp1, mapStrictTriangulation_isFlipPair φ hp2,
         mapStrictTriangulation_isFlipPair φ hp3, mapStrictTriangulation_isFlipPair φ hp4⟩)

theorem mapPermFunctor_obj {n : ℕ} {outer₁ outer₂ : Fin 3 → Fin (n + 3)}
    (φ : Fin (n + 3) ≃ Fin (n + 3)) (hφ : φ ∘ outer₁ = outer₂)
    (H : FlipTriangulation n outer₁) :
    (mapPermFunctor φ hφ).obj ⟨H⟩ =
      ⟨⟨mapStrictTriangulation φ H.tri,
        by rw [mapStrictTriangulation_outer, H.outer_eq, hφ]⟩⟩ := rfl

theorem mapPermFunctor_map_flipGen {n : ℕ} {outer₁ outer₂ : Fin 3 → Fin (n + 3)}
    (φ : Fin (n + 3) ≃ Fin (n + 3)) (hφ : φ ∘ outer₁ = outer₂)
    {H₁ H₂ : FlipTriangulation n outer₁} (h : IsSingleFlip H₁ H₂)
    (h' : IsSingleFlip ((mapPermFunctor φ hφ).obj ⟨H₁⟩).val
      ((mapPermFunctor φ hφ).obj ⟨H₂⟩).val) :
    (mapPermFunctor φ hφ).map (flipGen h) = flipGen h' := by
  unfold mapPermFunctor
  rw [liftFunctor_map_flipGen]
  exact congrArg flipGen (Subsingleton.elim _ _)

/-- Every injective outer boundary `outer : Fin 3 → Fin (n + 3)` is related to `stdOuter n` by a
permutation `φ : Fin (n + 3) ≃ Fin (n + 3)` with `φ ∘ stdOuter n = outer`. -/
noncomputable def stdOuterToOuterEquiv {n : ℕ} (outer : Fin 3 → Fin (n + 3))
    (h_inj : Function.Injective outer) :
    { φ : Fin (n + 3) ≃ Fin (n + 3) // φ ∘ stdOuter n = outer } := by
  let S₁ : Finset (Fin (n + 3)) := Finset.univ.image (stdOuter n)
  let S₂ : Finset (Fin (n + 3)) := Finset.univ.image outer
  have hc1 : S₁.card = 3 := by
    rw [Finset.card_image_of_injective _ (stdOuter_injective n), Finset.card_fin]
  have hc2 : S₂.card = 3 := by
    rw [Finset.card_image_of_injective _ h_inj, Finset.card_fin]
  let e1 : Fin 3 ≃ { x : Fin (n + 3) // x ∈ S₁ } :=
    (Equiv.ofInjective (stdOuter n) (stdOuter_injective n)).trans
      (Equiv.subtypeEquivRight fun _ ↦ by simp [S₁])
  let e2 : Fin 3 ≃ { y : Fin (n + 3) // y ∈ S₂ } :=
    (Equiv.ofInjective outer h_inj).trans
      (Equiv.subtypeEquivRight fun _ ↦ by simp [S₂])
  have hcc : Fintype.card { x : Fin (n + 3) // x ∉ S₁ } =
      Fintype.card { y : Fin (n + 3) // y ∉ S₂ } := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl,
      Fintype.card_coe S₁, Fintype.card_coe S₂, hc1, hc2]
  let ec := Fintype.equivOfCardEq hcc
  let φ : Fin (n + 3) ≃ Fin (n + 3) :=
    (Equiv.sumCompl (· ∈ S₁)).symm.trans ((Equiv.sumCongr (e1.symm.trans e2) ec).trans
      (Equiv.sumCompl (· ∈ S₂)))
  refine ⟨φ, funext fun i ↦ ?_⟩
  have hm1 : stdOuter n i ∈ S₁ := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have he1_symm : e1.symm ⟨stdOuter n i, hm1⟩ = i :=
    e1.symm_apply_apply i
  simp [φ, Function.comp_apply, Equiv.sumCompl_symm_apply_of_pos hm1, he1_symm, e2]

end AbstractFlipGroupoid

end Papers.arxiv_2606_20473

end
