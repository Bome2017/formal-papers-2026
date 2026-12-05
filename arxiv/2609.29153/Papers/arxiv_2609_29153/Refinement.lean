module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Korotov, "On degeneration of
   tetrahedra under longest-edge n-section refinement", arXiv:2609.29153,
   https://arxiv.org/abs/2609.29153. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_29153.Basic

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Convex.Between
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Edge n-Section Refinement, Algorithms, and Two-Step Stencil

Defines the local longest-edge `n`-section operator `edgeNSection`, proves its geometric,
barycentric, and volumetric properties, formalizes the classical (`def:G`) and conforming (`def:P`)
LE `n`-section algorithms along with infinite LE descendant branches, and verifies the common
two-step refinement stencil (`eq:map`).

## Main declarations

- `subdivPoint`, `subdivPoint_swap`, `dist_sq_lineMap_right`
- `otherVertex0`, `otherVertex1`, `otherVertices_eq_pair`, `otherVertices_eq_of_lt`
- `edgeNSectionChild`, `edgeNSection`, `mem_edgeNSection_iff`, `card_edgeNSection_eq`
- `mem_openSimplex_iff_barycentric`, `mem_closedSimplex_tet_of_edge`,
  `mem_closedSimplex_edgeNSectionChild_iff`, `edgeNSectionChild_closedSimplex_subset`,
  `edgeNSectionChild_openSimplex_subset`, `edgeNSectionChild_openSimplex_disjoint`,
  `edgeNSection_iUnion_closedSimplex`, `edgeNSectionChild_volume`,
  `mapTet_edgeNSectionChild`, `edgeNSectionChild_tetEdges_subset`
- `IsClassicalLERefinementStep`, `IsClassicalLESequence`,
  `isTetrahedralPartition_classicalLESequence`, `card_classicalLESequence`
- `partitionEdges`, `edgePatch`, `IsConformingLERefinementStep`, `IsConformingLESequence`
- `IsLEChild`, `IsUniqueLEChild`, `IsLEDescendantSeq`, `IsUniqueLEDescendantSeq`,
  `isLEChild_mapTet`, `isUniqueLEChild_mapTet`, `isLEChild_reindex_exists`,
  `isUniqueLEChild_reindex_exists`, `exists_classicalLESequence_of_isLEDescendantSeq`
- `twoStepStencil_map`

## Source correspondence

- `LE-n-Section-Tets-ARXIV.tex` (`arXiv:2609.29153`):
  - Section 2.2: local `n`-section `\mathcal{N}_n(T, e)`,
    Definition 3, Definition 4
  - Section 3: common two-step refinement stencil
  - Section 6 (Remark, L565-567): embedding a branch in a classical LE `n`-section tree
  - Section 7 (Stewart identity, L586-589) and Section 8 (`|T_child| = |T|/n`, L626)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_29153

open Filter Topology
open scoped EuclideanGeometry Matrix RealInnerProductSpace

/-! ### 1. Edge Subdivision Points and Stewart's Identity -/

/-- Subdivision point `P_j = (1 - j / n) • u + (j / n) • v` along segment `uv`. -/
@[expose] noncomputable def subdivPoint (u v : Vec3) (n j : ℕ) : Vec3 :=
  AffineMap.lineMap u v ((j : ℝ) / n)

theorem subdivPoint_def (u v : Vec3) (n j : ℕ) :
    subdivPoint u v n j = AffineMap.lineMap u v ((j : ℝ) / n) := rfl

theorem subdivPoint_eq_add (u v : Vec3) (n j : ℕ) :
    subdivPoint u v n j = (1 - (j : ℝ) / n) • u + ((j : ℝ) / n) • v := by
  simp [subdivPoint_def, AffineMap.lineMap_apply_module]

@[simp]
theorem subdivPoint_zero (u v : Vec3) (n : ℕ) : subdivPoint u v n 0 = u := by
  simp [subdivPoint_def]

@[simp]
theorem subdivPoint_self (u v : Vec3) {n : ℕ} (hn : n ≠ 0) :
    subdivPoint u v n n = v := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp [subdivPoint_def, div_self hn']

theorem subdivPoint_swap (u v : Vec3) {n j : ℕ} (hn : n ≠ 0) (hj : j ≤ n) :
    subdivPoint v u n j = subdivPoint u v n (n - j) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  rw [subdivPoint_eq_add, subdivPoint_eq_add, Nat.cast_sub hj]
  have h1 : 1 - ((n : ℝ) - j) / n = (j : ℝ) / n := by field_simp [hn0]; ring
  have h2 : ((n : ℝ) - j) / n = 1 - (j : ℝ) / n := by field_simp [hn0]
  rw [h1, h2, add_comm]

theorem subdivPoint_map_affineIsometry (f : Vec3 ≃ᵃⁱ[ℝ] Vec3) (u v : Vec3) (n j : ℕ) :
    f (subdivPoint u v n j) = subdivPoint (f u) (f v) n j := by
  rw [subdivPoint_def, subdivPoint_def]
  exact f.toAffineMap.apply_lineMap u v ((j : ℝ) / n)

theorem dist_subdivPoint (u v : Vec3) {n : ℕ} (hn : n ≠ 0) (j k : ℕ) :
    dist (subdivPoint u v n j) (subdivPoint u v n k) =
      |(j : ℝ) - (k : ℝ)| / n * dist u v := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [subdivPoint_eq_add, subdivPoint_eq_add, dist_eq_norm]
  have hvec :
      ((1 - (j : ℝ) / n) • u + ((j : ℝ) / n) • v) -
        ((1 - (k : ℝ) / n) • u + ((k : ℝ) / n) • v) =
      (((j : ℝ) - (k : ℝ)) / n) • (v - u) := by
    rw [sub_smul, sub_smul, one_smul]
    simp only [div_eq_mul_inv]
    module
  rw [hvec, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hn_pos, ← dist_eq_norm, dist_comm v u]

/-- **Stewart's identity** for a point `lineMap u v t` relative to any third point `w`. -/
theorem dist_sq_lineMap_right (u v w : Vec3) (t : ℝ) :
    dist (AffineMap.lineMap u v t) w ^ 2 =
      (1 - t) * dist u w ^ 2 + t * dist v w ^ 2 - t * (1 - t) * dist u v ^ 2 := by
  have h1 : (1 - t) • u + t • v - w = (1 - t) • (u - w) + t • (v - w) := by module
  have h2 : u - v = (u - w) - (v - w) := by module
  rw [AffineMap.lineMap_apply_module, dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm,
    h1, h2]
  set a := u - w
  set b := v - w
  have hab : ‖a - b‖ ^ 2 = ‖a‖ ^ 2 - 2 * ⟪a, b⟫ + ‖b‖ ^ 2 := norm_sub_sq_real a b
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, hab]
  ring

/-! ### 2. Complementary Vertices and Local Edge n-Section Children -/

private noncomputable def remIndices (T : Tet) (u v : Vec3) : Finset (Fin 4) :=
  let := Classical.decEq Vec3
  Finset.univ.filter fun k : Fin 4 ↦ T.points k ≠ u ∧ T.points k ≠ v

private lemma mem_remIndices_iff {T : Tet} {u v : Vec3} {k : Fin 4} :
    k ∈ remIndices T u v ↔ T.points k ≠ u ∧ T.points k ≠ v := by
  classical
  simp [remIndices]

private lemma remIndices_card_eq_two {T : Tet} {u v : Vec3} (huv : s(u, v) ∈ tetEdges T) :
    (remIndices T u v).card = 2 := by
  classical
  obtain ⟨i, j, hij, heq⟩ := mem_tetEdges_iff.mp huv
  have hpairs : (T.points i = u ∧ T.points j = v) ∨ (T.points i = v ∧ T.points j = u) :=
    Sym2.eq_iff.mp heq.symm
  have hex : ∃ a b : Fin 4, a ≠ b ∧ T.points a = u ∧ T.points b = v := by
    rcases hpairs with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · exact ⟨i, j, hij, hi, hj⟩
    · exact ⟨j, i, hij.symm, hj, hi⟩
  rcases hex with ⟨a, b, hab, ha, hb⟩
  have hrem : remIndices T u v = Finset.univ \ {a, b} := by
    ext k
    simp only [mem_remIndices_iff, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · rintro ⟨hku, hkv⟩
      exact ⟨fun hka ↦ hku (by subst hka; exact ha), fun hkb ↦ hkv (by subst hkb; exact hb)⟩
    · rintro ⟨hka, hkb⟩
      exact ⟨fun h ↦ hka (T.independent.injective (h.trans ha.symm)),
        fun h ↦ hkb (T.independent.injective (h.trans hb.symm))⟩
  rw [hrem, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp [Finset.card_pair hab]

/-- The first of the two vertices of `T` not belonging to edge `s(u, v)`. -/
noncomputable def otherVertexIdx0 (T : Tet) {u v : Vec3}
    (huv : s(u, v) ∈ tetEdges T) : Fin 4 :=
  (remIndices T u v).orderEmbOfFin (remIndices_card_eq_two huv) 0

/-- The second of the two vertices of `T` not belonging to edge `s(u, v)`. -/
noncomputable def otherVertexIdx1 (T : Tet) {u v : Vec3}
    (huv : s(u, v) ∈ tetEdges T) : Fin 4 :=
  (remIndices T u v).orderEmbOfFin (remIndices_card_eq_two huv) 1

theorem otherVertexIdx0_lt_otherVertexIdx1 (T : Tet) {u v : Vec3}
    (huv : s(u, v) ∈ tetEdges T) :
    otherVertexIdx0 T huv < otherVertexIdx1 T huv :=
  ((remIndices T u v).orderEmbOfFin (remIndices_card_eq_two huv)).strictMono
    (by decide : (0 : Fin 2) < 1)

private lemma otherVertexIdx0_mem (T : Tet) {u v : Vec3} (huv : s(u, v) ∈ tetEdges T) :
    otherVertexIdx0 T huv ∈ remIndices T u v :=
  Finset.orderEmbOfFin_mem _ _ 0

private lemma otherVertexIdx1_mem (T : Tet) {u v : Vec3} (huv : s(u, v) ∈ tetEdges T) :
    otherVertexIdx1 T huv ∈ remIndices T u v :=
  Finset.orderEmbOfFin_mem _ _ 1

/-- First opposite vertex `C` of edge `s(u, v)` in `T`. -/
noncomputable def otherVertex0 (T : Tet) {u v : Vec3}
    (huv : s(u, v) ∈ tetEdges T) : Vec3 :=
  T.points (otherVertexIdx0 T huv)

/-- Second opposite vertex `D` of edge `s(u, v)` in `T`. -/
noncomputable def otherVertex1 (T : Tet) {u v : Vec3}
    (huv : s(u, v) ∈ tetEdges T) : Vec3 :=
  T.points (otherVertexIdx1 T huv)

private lemma edge_vertices_of_mem_tetEdges {T : Tet} {u v : Vec3}
    (huv : s(u, v) ∈ tetEdges T) :
    ∃ a b : Fin 4, a ≠ b ∧ T.points a = u ∧ T.points b = v := by
  obtain ⟨i, j, hij, heq⟩ := mem_tetEdges_iff.mp huv
  rcases Sym2.eq_iff.mp heq.symm with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · exact ⟨i, j, hij, hi, hj⟩
  · exact ⟨j, i, hij.symm, hj, hi⟩

private lemma tet_vertex_equiv_of_edge {T : Tet} {u v : Vec3}
    (huv : s(u, v) ∈ tetEdges T) :
    ∃ σ : Fin 4 ≃ Fin 4,
      T.points (σ.symm 0) = u ∧ T.points (σ.symm 1) = v ∧
      T.points (σ.symm 2) = otherVertex0 T huv ∧
      T.points (σ.symm 3) = otherVertex1 T huv := by
  obtain ⟨a, b, hab, ha, hb⟩ := edge_vertices_of_mem_tetEdges huv
  let k0 := otherVertexIdx0 T huv
  let k1 := otherVertexIdx1 T huv
  have hk0_mem := mem_remIndices_iff.mp (otherVertexIdx0_mem T huv)
  have hk1_mem := mem_remIndices_iff.mp (otherVertexIdx1_mem T huv)
  have hk0a : k0 ≠ a := fun h ↦ hk0_mem.1 (by dsimp [k0] at h; rw [h]; exact ha)
  have hk0b : k0 ≠ b := fun h ↦ hk0_mem.2 (by dsimp [k0] at h; rw [h]; exact hb)
  have hk1a : k1 ≠ a := fun h ↦ hk1_mem.1 (by dsimp [k1] at h; rw [h]; exact ha)
  have hk1b : k1 ≠ b := fun h ↦ hk1_mem.2 (by dsimp [k1] at h; rw [h]; exact hb)
  have hk01 : k0 ≠ k1 := (otherVertexIdx0_lt_otherVertexIdx1 T huv).ne
  let f : Fin 4 → Fin 4 := ![a, b, k0, k1]
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [f] at hij <;>
      first | rfl | exact absurd hij hab | exact absurd hij hab.symm |
        exact absurd hij hk0a | exact absurd hij hk0a.symm |
        exact absurd hij hk0b | exact absurd hij hk0b.symm |
        exact absurd hij hk1a | exact absurd hij hk1a.symm |
        exact absurd hij hk1b | exact absurd hij hk1b.symm |
        exact absurd hij hk01 | exact absurd hij hk01.symm
  let τ : Fin 4 ≃ Fin 4 := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  refine ⟨τ.symm, ?_, ?_, ?_, ?_⟩ <;>
    simp [τ, f, ha, hb, otherVertex0, otherVertex1, k0, k1]

theorem otherVertices_eq_pair {T : Tet} {u v c d : Vec3} (huv : s(u, v) ∈ tetEdges T)
    (hc : c ∈ Set.range T.points) (hd : d ∈ Set.range T.points)
    (hcu : c ≠ u) (hcv : c ≠ v) (hdu : d ≠ u) (hdv : d ≠ v) (hcd : c ≠ d) :
    (otherVertex0 T huv = c ∧ otherVertex1 T huv = d) ∨
      (otherVertex0 T huv = d ∧ otherVertex1 T huv = c) := by
  obtain ⟨ic, hic⟩ := hc
  obtain ⟨id_, hid⟩ := hd
  have hic_rem : ic ∈ remIndices T u v :=
    mem_remIndices_iff.mpr ⟨hic.symm ▸ hcu, hic.symm ▸ hcv⟩
  have hid_rem : id_ ∈ remIndices T u v :=
    mem_remIndices_iff.mpr ⟨hid.symm ▸ hdu, hid.symm ▸ hdv⟩
  have hne_cd : ic ≠ id_ := fun h ↦ hcd (by rw [← hic, ← hid, h])
  have hsub : ({ic, id_} : Finset (Fin 4)) ⊆ remIndices T u v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hset : remIndices T u v = {ic, id_} :=
    (Finset.eq_of_subset_of_card_le hsub
      (by rw [remIndices_card_eq_two huv, Finset.card_pair hne_cd])).symm
  have h0_mem : otherVertexIdx0 T huv ∈ ({ic, id_} : Finset (Fin 4)) :=
    hset ▸ otherVertexIdx0_mem T huv
  have h1_mem : otherVertexIdx1 T huv ∈ ({ic, id_} : Finset (Fin 4)) :=
    hset ▸ otherVertexIdx1_mem T huv
  have hne_01 : otherVertexIdx0 T huv ≠ otherVertexIdx1 T huv :=
    (otherVertexIdx0_lt_otherVertexIdx1 T huv).ne
  simp only [Finset.mem_insert, Finset.mem_singleton] at h0_mem h1_mem
  rcases h0_mem with h0 | h0 <;> rcases h1_mem with h1 | h1
  · exact absurd (h0.trans h1.symm) hne_01
  · left; exact ⟨by rw [otherVertex0, h0, hic], by rw [otherVertex1, h1, hid]⟩
  · right; exact ⟨by rw [otherVertex0, h0, hid], by rw [otherVertex1, h1, hic]⟩
  · exact absurd (h0.trans h1.symm) hne_01

theorem otherVertices_eq_of_lt {T : Tet} {u v : Vec3} (huv : s(u, v) ∈ tetEdges T)
    {i j : Fin 4} (hlt : i < j)
    (hiu : T.points i ≠ u) (hiv : T.points i ≠ v)
    (hju : T.points j ≠ u) (hjv : T.points j ≠ v) :
    otherVertex0 T huv = T.points i ∧ otherVertex1 T huv = T.points j := by
  have hi_rem : i ∈ remIndices T u v := mem_remIndices_iff.mpr ⟨hiu, hiv⟩
  have hj_rem : j ∈ remIndices T u v := mem_remIndices_iff.mpr ⟨hju, hjv⟩
  have hsub : ({i, j} : Finset (Fin 4)) ⊆ remIndices T u v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hset : remIndices T u v = {i, j} :=
    (Finset.eq_of_subset_of_card_le hsub
      (by rw [remIndices_card_eq_two huv, Finset.card_pair hlt.ne])).symm
  have h0_mem : otherVertexIdx0 T huv ∈ ({i, j} : Finset (Fin 4)) :=
    hset ▸ otherVertexIdx0_mem T huv
  have h1_mem : otherVertexIdx1 T huv ∈ ({i, j} : Finset (Fin 4)) :=
    hset ▸ otherVertexIdx1_mem T huv
  have hlt01 : otherVertexIdx0 T huv < otherVertexIdx1 T huv :=
    otherVertexIdx0_lt_otherVertexIdx1 T huv
  simp only [Finset.mem_insert, Finset.mem_singleton] at h0_mem h1_mem
  rcases h0_mem with h0 | h0 <;> rcases h1_mem with h1 | h1
  · exact absurd (h0.trans h1.symm) hlt01.ne
  · exact ⟨by rw [otherVertex0, h0], by rw [otherVertex1, h1]⟩
  · exfalso; rw [h0, h1] at hlt01; exact absurd hlt01 (lt_asymm hlt)
  · exact absurd (h0.trans h1.symm) hlt01.ne

theorem otherVertex0_ne_otherVertex1 (T : Tet) {u v : Vec3} (huv : s(u, v) ∈ tetEdges T) :
    otherVertex0 T huv ≠ otherVertex1 T huv :=
  T.independent.injective.ne (otherVertexIdx0_lt_otherVertexIdx1 T huv).ne

theorem otherVertex0_ne_u (T : Tet) {u v : Vec3} (huv : s(u, v) ∈ tetEdges T) :
    otherVertex0 T huv ≠ u :=
  (mem_remIndices_iff.mp (otherVertexIdx0_mem T huv)).1

theorem otherVertex0_ne_v (T : Tet) {u v : Vec3} (huv : s(u, v) ∈ tetEdges T) :
    otherVertex0 T huv ≠ v :=
  (mem_remIndices_iff.mp (otherVertexIdx0_mem T huv)).2

theorem otherVertex1_ne_u (T : Tet) {u v : Vec3} (huv : s(u, v) ∈ tetEdges T) :
    otherVertex1 T huv ≠ u :=
  (mem_remIndices_iff.mp (otherVertexIdx1_mem T huv)).1

theorem otherVertex1_ne_v (T : Tet) {u v : Vec3} (huv : s(u, v) ∈ tetEdges T) :
    otherVertex1 T huv ≠ v :=
  (mem_remIndices_iff.mp (otherVertexIdx1_mem T huv)).2

theorem otherVertex0_map (T : Tet) (f : Vec3 ≃ᵃⁱ[ℝ] Vec3) {u v : Vec3}
    (huv : s(u, v) ∈ tetEdges T)
    (hfuv : s(f u, f v) ∈ tetEdges (mapTet T f)) :
    otherVertex0 (mapTet T f) hfuv = f (otherVertex0 T huv) := by
  have hrem : remIndices (mapTet T f) (f u) (f v) = remIndices T u v := by
    ext k
    simp [mem_remIndices_iff, mapTet_points, f.injective.eq_iff]
  have hcongr : ∀ {s₁ s₂ : Finset (Fin 4)} (hs₁ : s₁.card = 2) (hs₂ : s₂.card = 2),
      s₁ = s₂ → s₁.orderEmbOfFin hs₁ 0 = s₂.orderEmbOfFin hs₂ 0 := by
    rintro s _ hs₁ hs₂ rfl; rfl
  simp only [otherVertex0, otherVertexIdx0, mapTet_points]
  rw [hcongr _ (remIndices_card_eq_two huv) hrem]

theorem otherVertex1_map (T : Tet) (f : Vec3 ≃ᵃⁱ[ℝ] Vec3) {u v : Vec3}
    (huv : s(u, v) ∈ tetEdges T)
    (hfuv : s(f u, f v) ∈ tetEdges (mapTet T f)) :
    otherVertex1 (mapTet T f) hfuv = f (otherVertex1 T huv) := by
  have hrem : remIndices (mapTet T f) (f u) (f v) = remIndices T u v := by
    ext k
    simp [mem_remIndices_iff, mapTet_points, f.injective.eq_iff]
  have hcongr : ∀ {s₁ s₂ : Finset (Fin 4)} (hs₁ : s₁.card = 2) (hs₂ : s₂.card = 2),
      s₁ = s₂ → s₁.orderEmbOfFin hs₁ 1 = s₂.orderEmbOfFin hs₂ 1 := by
    rintro s _ hs₁ hs₂ rfl; rfl
  simp only [otherVertex1, otherVertexIdx1, mapTet_points]
  rw [hcongr _ (remIndices_card_eq_two huv) hrem]

private lemma affineIndependent_subdiv_child (T : Tet) {n : ℕ} (hn : 2 ≤ n)
    {u v : Vec3} (huv : s(u, v) ∈ tetEdges T) (r : Fin n) :
    AffineIndependent ℝ
      ![subdivPoint u v n r.val, subdivPoint u v n (r.val + 1),
        otherVertex0 T huv, otherVertex1 T huv] := by
  obtain ⟨σ, h0, h1, h2, h3⟩ := tet_vertex_equiv_of_edge huv
  have haffT : AffineIndependent ℝ ![u, v, otherVertex0 T huv, otherVertex1 T huv] := by
    convert (T.reindex σ).independent using 1
    ext i
    fin_cases i <;> simp [Affine.Simplex.reindex_points, h0, h1, h2, h3]
  have hlinT : LinearIndependent ℝ
      ![u - otherVertex0 T huv, v - otherVertex0 T huv,
        otherVertex1 T huv - otherVertex0 T huv] := by
    have hli := (affineIndependent_iff_linearIndependent_vsub ℝ
      ![u, v, otherVertex0 T huv, otherVertex1 T huv] 2).mp haffT
    let e : Fin 3 → {x : Fin 4 // x ≠ 2} :=
      fun i ↦ ⟨![(0 : Fin 4), 1, 3] i, by fin_cases i <;> decide⟩
    have he_inj : Function.Injective e := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp [e] at hab ⊢
    convert hli.comp e he_inj using 1
    ext i j
    fin_cases i <;> simp [e, vsub_eq_sub]
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 2]
  let e3 : Fin 3 ≃ {x : Fin 4 // x ≠ 2} :=
    { toFun := fun i ↦ ⟨![(0 : Fin 4), 1, 3] i, by fin_cases i <;> decide⟩
      invFun := fun x ↦ ![0, 1, 0, 2] x.1
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := by
        rintro ⟨x, hx⟩
        fin_cases x
        · rfl
        · rfl
        · exact absurd rfl hx
        · rfl }
  rw [← linearIndependent_equiv e3]
  refine Fintype.linearIndependent_iff.mpr fun g hg k ↦ ?_
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hvec (j : ℕ) :
      subdivPoint u v n j - otherVertex0 T huv =
        (1 - (j : ℝ) / n) • (u - otherVertex0 T huv) +
          ((j : ℝ) / n) • (v - otherVertex0 T huv) := by
    rw [subdivPoint_eq_add, smul_sub, smul_sub]
    have hsum1 : (1 - (j : ℝ) / n) • otherVertex0 T huv + ((j : ℝ) / n) • otherVertex0 T huv =
        otherVertex0 T huv := by
      rw [← add_smul, sub_add_cancel, one_smul]
    abel_nf
    rw [← hsum1]
    module
  have hsum :
      (g 0 * (1 - (r.val : ℝ) / n) + g 1 * (1 - ((r.val : ℝ) + 1) / n)) •
          (u - otherVertex0 T huv) +
        (g 0 * ((r.val : ℝ) / n) + g 1 * (((r.val : ℝ) + 1) / n)) •
          (v - otherVertex0 T huv) +
        g 2 • (otherVertex1 T huv - otherVertex0 T huv) = 0 := by
    have hg' : g 0 • (subdivPoint u v n r.val - otherVertex0 T huv) +
        g 1 • (subdivPoint u v n (r.val + 1) - otherVertex0 T huv) +
        g 2 • (otherVertex1 T huv - otherVertex0 T huv) = 0 := by
      simpa [Fin.sum_univ_three, e3, vsub_eq_sub] using hg
    rw [hvec r.val, hvec (r.val + 1)] at hg'
    push_cast at hg'
    rw [← hg']
    module
  have hcoeff := Fintype.linearIndependent_iff.mp hlinT
    ![g 0 * (1 - (r.val : ℝ) / n) + g 1 * (1 - ((r.val : ℝ) + 1) / n),
      g 0 * ((r.val : ℝ) / n) + g 1 * (((r.val : ℝ) + 1) / n), g 2]
    (by simpa [Fin.sum_univ_three, add_assoc] using hsum)
  have hc0 : g 0 * (1 - (r.val : ℝ) / n) + g 1 * (1 - ((r.val : ℝ) + 1) / n) = 0 := hcoeff 0
  have hc1 : g 0 * ((r.val : ℝ) / n) + g 1 * (((r.val : ℝ) + 1) / n) = 0 := hcoeff 1
  have hc2 : g 2 = 0 := hcoeff 2
  have hg01 : g 0 + g 1 = 0 := by linarith
  have hg1 : g 1 = 0 := by
    have hmul : g 0 * (r.val : ℝ) + g 1 * ((r.val : ℝ) + 1) = 0 := by
      have := congrArg (· * (n : ℝ)) hc1
      field_simp [hn0] at this
      rw [mul_zero] at this
      exact this
    have hmul2 : g 0 * (r.val : ℝ) + g 1 * ((r.val : ℝ) + 1) = (g 0 + g 1) * (r.val : ℝ) + g 1 := by
      ring
    rw [hg01, zero_mul, zero_add] at hmul2
    linarith
  have hg0 : g 0 = 0 := by linarith
  fin_cases k <;> assumption

/-- The `r`-th child tetrahedron (`0 ≤ r < n`) obtained by subdividing edge `(u, v)` of `T`
into `n` equal segments. -/
noncomputable def edgeNSectionChild (T : Tet) (n : ℕ) (hn : 2 ≤ n) (u v : Vec3)
    (huv : s(u, v) ∈ tetEdges T) (r : Fin n) : Tet where
  points := ![subdivPoint u v n r.val, subdivPoint u v n (r.val + 1),
    otherVertex0 T huv, otherVertex1 T huv]
  independent := affineIndependent_subdiv_child T hn huv r

@[simp]
theorem edgeNSectionChild_points_zero (T : Tet) (n : ℕ) (hn : 2 ≤ n) (u v : Vec3)
    (huv : s(u, v) ∈ tetEdges T) (r : Fin n) :
    (edgeNSectionChild T n hn u v huv r).points 0 = subdivPoint u v n r.val := by
  simp [edgeNSectionChild]

@[simp]
theorem edgeNSectionChild_points_one (T : Tet) (n : ℕ) (hn : 2 ≤ n) (u v : Vec3)
    (huv : s(u, v) ∈ tetEdges T) (r : Fin n) :
    (edgeNSectionChild T n hn u v huv r).points 1 = subdivPoint u v n (r.val + 1) := by
  simp [edgeNSectionChild]

@[simp]
theorem edgeNSectionChild_points_two (T : Tet) (n : ℕ) (hn : 2 ≤ n) (u v : Vec3)
    (huv : s(u, v) ∈ tetEdges T) (r : Fin n) :
    (edgeNSectionChild T n hn u v huv r).points 2 = otherVertex0 T huv := by
  simp [edgeNSectionChild]

@[simp]
theorem edgeNSectionChild_points_three (T : Tet) (n : ℕ) (hn : 2 ≤ n) (u v : Vec3)
    (huv : s(u, v) ∈ tetEdges T) (r : Fin n) :
    (edgeNSectionChild T n hn u v huv r).points 3 = otherVertex1 T huv := by
  simp [edgeNSectionChild]

/-- The local `n`-section `𝒩_n(T, e)` of `T` along oriented edge `(u, v)`. -/
noncomputable def edgeNSection (T : Tet) (n : ℕ) (hn : 2 ≤ n) (u v : Vec3)
    (huv : s(u, v) ∈ tetEdges T) : Finset Tet :=
  let := Classical.decEq Tet
  Finset.univ.image (edgeNSectionChild T n hn u v huv)

theorem mem_edgeNSection_iff {T T' : Tet} {n : ℕ} {hn : 2 ≤ n} {u v : Vec3}
    {huv : s(u, v) ∈ tetEdges T} :
    T' ∈ edgeNSection T n hn u v huv ↔ ∃ r : Fin n, edgeNSectionChild T n hn u v huv r = T' := by
  classical
  simp [edgeNSection]

theorem mapTet_edgeNSectionChild (T : Tet) (n : ℕ) (hn : 2 ≤ n) (f : Vec3 ≃ᵃⁱ[ℝ] Vec3)
    (u v : Vec3) (huv : s(u, v) ∈ tetEdges T) (hfuv : s(f u, f v) ∈ tetEdges (mapTet T f))
    (r : Fin n) :
    mapTet (edgeNSectionChild T n hn u v huv r) f =
      edgeNSectionChild (mapTet T f) n hn (f u) (f v) hfuv r := by
  ext i
  fin_cases i
  · simp [subdivPoint_map_affineIsometry]
  · simp [subdivPoint_map_affineIsometry]
  · simp [otherVertex0_map T f huv hfuv]
  · simp [otherVertex1_map T f huv hfuv]

theorem edgeNSectionChild_tetEdges_subset (T : Tet) (n : ℕ) (hn : 2 ≤ n) (u v : Vec3)
    (huv : s(u, v) ∈ tetEdges T) (r : Fin n) :
    let T' := edgeNSectionChild T n hn u v huv r
    ∀ e ∈ tetEdges T',
      e = s(subdivPoint u v n r.val, subdivPoint u v n (r.val + 1)) ∨
      e = s(subdivPoint u v n r.val, otherVertex0 T huv) ∨
      e = s(subdivPoint u v n r.val, otherVertex1 T huv) ∨
      e = s(subdivPoint u v n (r.val + 1), otherVertex0 T huv) ∨
      e = s(subdivPoint u v n (r.val + 1), otherVertex1 T huv) ∨
      e = s(otherVertex0 T huv, otherVertex1 T huv) := by
  intro T' e he
  obtain ⟨i, j, hij, rfl⟩ := mem_tetEdges_iff.mp he
  fin_cases i <;> fin_cases j <;> simp_all [T', Sym2.eq_swap]

/-! ### 3. Barycentric Coordinates, Disjointness, Union, and Child Volume -/

/-- Strictly positive barycentric coordinate characterization of `T.openSimplex`. -/
theorem mem_openSimplex_iff_barycentric (T : Tet) {x : Vec3} :
    x ∈ T.openSimplex ↔
      ∃ w : Fin 4 → ℝ, (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • T.points i = x := by
  rw [T.mem_openSimplex_iff]
  constructor
  · rintro ⟨α, hpos, hsum, rfl⟩
    let w : Fin 4 → ℝ := Fin.cases (1 - ∑ i : Fin 3, α i) (fun i ↦ α i)
    refine ⟨w, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [w]; linarith
      · exact hpos j
    · simp [w, Fin.sum_univ_succ]
    · rw [T.coordMap_eq_sum_coordBarycentric]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [w]
  · rintro ⟨w, hpos, hsum, rfl⟩
    let α : Vec3 := WithLp.toLp 2 (fun i : Fin 3 ↦ w i.succ)
    refine ⟨α, fun i ↦ hpos i.succ, ?_, ?_⟩
    · have hw0 : 0 < w 0 := hpos 0
      have htot : w 0 + ∑ i : Fin 3, α i = 1 := by
        simpa [α, Fin.sum_univ_succ] using hsum
      linarith
    · rw [T.coordMap_eq_sum_coordBarycentric]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · have htot : w 0 + ∑ j : Fin 3, α j = 1 := by
          simpa [α, Fin.sum_univ_succ] using hsum
        simp [show 1 - ∑ j : Fin 3, α j = w 0 by linarith]
      · simp [α]

private lemma sum_fin31_real (f : Fin (3 + 1) → ℝ) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 := Fin.sum_univ_four f

private lemma sum_fin31_vec (f : Fin (3 + 1) → Vec3) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 := Fin.sum_univ_four f

/-- Barycentric membership characterization of `T.closedSimplex` relative to an edge `s(u, v)` and
its two opposite vertices `otherVertex0 T huv`, `otherVertex1 T huv`. -/
theorem mem_closedSimplex_tet_of_edge (T : Tet) {u v : Vec3} (huv : s(u, v) ∈ tetEdges T)
    {x : Vec3} :
    x ∈ T.closedSimplex ↔
      ∃ a₀ a₁ a₂ a₃ : ℝ,
        0 ≤ a₀ ∧ 0 ≤ a₁ ∧ 0 ≤ a₂ ∧ 0 ≤ a₃ ∧ a₀ + a₁ + a₂ + a₃ = 1 ∧
        a₀ • u + a₁ • v + a₂ • otherVertex0 T huv + a₃ • otherVertex1 T huv = x := by
  obtain ⟨σ, h0, h1, h2, h3⟩ := tet_vertex_equiv_of_edge huv
  rw [← reindexTet_closedSimplex T σ, Affine.Simplex.mem_closedSimplex_iff]
  constructor
  · rintro ⟨w, hw0, hw1, hwx⟩
    rw [sum_fin31_real] at hw1
    rw [sum_fin31_vec] at hwx
    simp only [Affine.Simplex.reindex_points, Function.comp_apply, h0, h1, h2, h3] at hwx
    exact ⟨w 0, w 1, w 2, w 3, hw0 0, hw0 1, hw0 2, hw0 3, hw1, hwx⟩
  · rintro ⟨a₀, a₁, a₂, a₃, ha₀, ha₁, ha₂, ha₃, hsum, hx⟩
    let w : Fin 4 → ℝ := ![a₀, a₁, a₂, a₃]
    have hw_0 : w 0 = a₀ := rfl
    have hw_1 : w 1 = a₁ := rfl
    have hw_2 : w 2 = a₂ := rfl
    have hw_3 : w 3 = a₃ := rfl
    refine ⟨w, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> assumption
    · rw [sum_fin31_real, hw_0, hw_1, hw_2, hw_3]
      exact hsum
    · rw [sum_fin31_vec, hw_0, hw_1, hw_2, hw_3]
      simp only [Affine.Simplex.reindex_points, Function.comp_apply, h0, h1, h2, h3]
      exact hx

/-- Barycentric membership characterization of a child `(edgeNSectionChild T n hn u v huv r)` in
terms of the parent vertices `(u, v, otherVertex0, otherVertex1)`. -/
theorem mem_closedSimplex_edgeNSectionChild_iff (T : Tet) {n : ℕ} (hn : 2 ≤ n)
    (u v : Vec3) (huv : s(u, v) ∈ tetEdges T) (r : Fin n) {x : Vec3} :
    x ∈ (edgeNSectionChild T n hn u v huv r).closedSimplex ↔
      ∃ a₀ a₁ a₂ a₃ : ℝ,
        0 ≤ a₀ ∧ 0 ≤ a₁ ∧ 0 ≤ a₂ ∧ 0 ≤ a₃ ∧ a₀ + a₁ + a₂ + a₃ = 1 ∧
        ((r.val : ℝ) / n) * (a₀ + a₁) ≤ a₁ ∧
        a₁ ≤ (((r.val : ℝ) + 1) / n) * (a₀ + a₁) ∧
        a₀ • u + a₁ • v + a₂ • otherVertex0 T huv + a₃ • otherVertex1 T huv = x := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  rw [Affine.Simplex.mem_closedSimplex_iff]
  constructor
  · rintro ⟨w, hw0, hw1, hwx⟩
    let a₀ := w 0 * (1 - (r.val : ℝ) / n) + w 1 * (1 - ((r.val : ℝ) + 1) / n)
    let a₁ := w 0 * ((r.val : ℝ) / n) + w 1 * (((r.val : ℝ) + 1) / n)
    let a₂ := w 2
    let a₃ := w 3
    have hr1 : ((r.val : ℝ) + 1) ≤ n := by exact_mod_cast Nat.succ_le_of_lt r.isLt
    have ha₀_nn : 0 ≤ a₀ := by
      have hle1 : (r.val : ℝ) / n ≤ 1 := by rw [div_le_one hn_pos]; linarith
      have hle2 : ((r.val : ℝ) + 1) / n ≤ 1 := (div_le_one hn_pos).mpr hr1
      exact add_nonneg (mul_nonneg (hw0 0) (sub_nonneg.mpr hle1))
        (mul_nonneg (hw0 1) (sub_nonneg.mpr hle2))
    have ha₁_nn : 0 ≤ a₁ :=
      add_nonneg (mul_nonneg (hw0 0) (by positivity)) (mul_nonneg (hw0 1) (by positivity))
    have ha_sum : a₀ + a₁ = w 0 + w 1 := by simp only [a₀, a₁]; ring
    have hsum1 : a₀ + a₁ + a₂ + a₃ = 1 := by
      rw [sum_fin31_real] at hw1
      rw [ha_sum]
      linarith
    have hlo : (r.val : ℝ) / n * (a₀ + a₁) ≤ a₁ := by
      rw [ha_sum]
      have hd : a₁ - (r.val : ℝ) / n * (w 0 + w 1) = w 1 / n := by simp only [a₁]; ring
      linarith [show 0 ≤ w 1 / n from div_nonneg (hw0 1) hn_pos.le]
    have hhi : a₁ ≤ ((r.val : ℝ) + 1) / n * (a₀ + a₁) := by
      rw [ha_sum]
      have hd : ((r.val : ℝ) + 1) / n * (w 0 + w 1) - a₁ = w 0 / n := by simp only [a₁]; ring
      linarith [show 0 ≤ w 0 / n from div_nonneg (hw0 0) hn_pos.le]
    have hx_eq : a₀ • u + a₁ • v + a₂ • otherVertex0 T huv + a₃ • otherVertex1 T huv = x := by
      rw [← hwx, sum_fin31_vec]
      simp only [edgeNSectionChild_points_zero, edgeNSectionChild_points_one,
        edgeNSectionChild_points_two, edgeNSectionChild_points_three, subdivPoint_eq_add]
      simp only [a₀, a₁, a₂, a₃]
      push_cast
      module
    exact ⟨a₀, a₁, a₂, a₃, ha₀_nn, ha₁_nn, hw0 2, hw0 3, hsum1, hlo, hhi, hx_eq⟩
  · rintro ⟨a₀, a₁, a₂, a₃, ha₀, ha₁, ha₂, ha₃, hsum, hlo, hhi, hx⟩
    let w₀ := (n : ℝ) * (((r.val : ℝ) + 1) / n * (a₀ + a₁) - a₁)
    let w₁ := (n : ℝ) * (a₁ - (r.val : ℝ) / n * (a₀ + a₁))
    let w : Fin 4 → ℝ := ![w₀, w₁, a₂, a₃]
    have hw_0 : w 0 = w₀ := rfl
    have hw_1 : w 1 = w₁ := rfl
    have hw_2 : w 2 = a₂ := rfl
    have hw_3 : w 3 = a₃ := rfl
    refine ⟨w, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact mul_nonneg hn_pos.le (sub_nonneg.mpr hhi)
      · exact mul_nonneg hn_pos.le (sub_nonneg.mpr hlo)
      · exact ha₂
      · exact ha₃
    · have hw01 : w₀ + w₁ = a₀ + a₁ := by
        dsimp [w₀, w₁]
        field_simp [hn0]
        ring
      rw [sum_fin31_real, hw_0, hw_1, hw_2, hw_3]
      linarith
    · rw [← hx, sum_fin31_vec, hw_0, hw_1, hw_2, hw_3]
      simp only [edgeNSectionChild_points_zero, edgeNSectionChild_points_one,
        edgeNSectionChild_points_two, edgeNSectionChild_points_three, subdivPoint_eq_add]
      push_cast
      have hw_sum : w₀ + w₁ = a₀ + a₁ := by dsimp [w₀, w₁]; field_simp [hn0]; ring
      have hw_v : w₀ * ((r.val : ℝ) / n) + w₁ * (((r.val : ℝ) + 1) / n) = a₁ := by
        dsimp [w₀, w₁]; field_simp [hn0]; ring
      have hw_u : w₀ * (1 - (r.val : ℝ) / n) + w₁ * (1 - ((r.val : ℝ) + 1) / n) = a₀ := by
        linarith
      calc
        w₀ • ((1 - (r.val : ℝ) / n) • u + ((r.val : ℝ) / n) • v) +
            w₁ • ((1 - ((r.val : ℝ) + 1) / n) • u + (((r.val : ℝ) + 1) / n) • v) +
            a₂ • otherVertex0 T huv + a₃ • otherVertex1 T huv
          = (w₀ * (1 - (r.val : ℝ) / n) + w₁ * (1 - ((r.val : ℝ) + 1) / n)) • u +
              (w₀ * ((r.val : ℝ) / n) + w₁ * (((r.val : ℝ) + 1) / n)) • v +
              a₂ • otherVertex0 T huv + a₃ • otherVertex1 T huv := by module
        _ = a₀ • u + a₁ • v + a₂ • otherVertex0 T huv + a₃ • otherVertex1 T huv := by
              rw [hw_u, hw_v]

theorem edgeNSectionChild_closedSimplex_subset (T : Tet) {n : ℕ} (hn : 2 ≤ n)
    (u v : Vec3) (huv : s(u, v) ∈ tetEdges T) (r : Fin n) :
    (edgeNSectionChild T n hn u v huv r).closedSimplex ⊆ T.closedSimplex := by
  intro x hx
  obtain ⟨a₀, a₁, a₂, a₃, ha₀, ha₁, ha₂, ha₃, hsum, _, _, hx_eq⟩ :=
    (mem_closedSimplex_edgeNSectionChild_iff T hn u v huv r).mp hx
  exact (mem_closedSimplex_tet_of_edge T huv).mpr
    ⟨a₀, a₁, a₂, a₃, ha₀, ha₁, ha₂, ha₃, hsum, hx_eq⟩

theorem edgeNSectionChild_openSimplex_subset (T : Tet) {n : ℕ} (hn : 2 ≤ n)
    (u v : Vec3) (huv : s(u, v) ∈ tetEdges T) (r : Fin n) :
    (edgeNSectionChild T n hn u v huv r).openSimplex ⊆ T.openSimplex := by
  rw [Affine.Simplex.openSimplex_def, Affine.Simplex.openSimplex_def]
  exact interior_mono (edgeNSectionChild_closedSimplex_subset T hn u v huv r)

theorem edgeNSectionChild_openSimplex_disjoint (T : Tet) {n : ℕ} (hn : 2 ≤ n)
    (u v : Vec3) (huv : s(u, v) ∈ tetEdges T) {r₁ r₂ : Fin n} (hne : r₁ ≠ r₂) :
    Disjoint (edgeNSectionChild T n hn u v huv r₁).openSimplex
      (edgeNSectionChild T n hn u v huv r₂).openSimplex := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨w₁, hw₁_pos, hw₁_sum, hw₁_x⟩ :=
    (mem_openSimplex_iff_barycentric _).mp hx₁
  obtain ⟨w₂, hw₂_pos, hw₂_sum, hw₂_x⟩ :=
    (mem_openSimplex_iff_barycentric _).mp hx₂
  have hn_pos : (0 : ℝ) < n := by positivity
  obtain ⟨σ, h0, h1, h2, h3⟩ := tet_vertex_equiv_of_edge huv
  let expand (r : Fin n) (w : Fin 4 → ℝ) : Fin 4 → ℝ :=
    ![w 0 * (1 - (r.val : ℝ) / n) + w 1 * (1 - ((r.val : ℝ) + 1) / n),
      w 0 * ((r.val : ℝ) / n) + w 1 * (((r.val : ℝ) + 1) / n),
      w 2, w 3]
  have hexp0 (r : Fin n) (w : Fin 4 → ℝ) :
      expand r w 0 = w 0 * (1 - (r.val : ℝ) / n) + w 1 * (1 - ((r.val : ℝ) + 1) / n) := rfl
  have hexp1 (r : Fin n) (w : Fin 4 → ℝ) :
      expand r w 1 = w 0 * ((r.val : ℝ) / n) + w 1 * (((r.val : ℝ) + 1) / n) := rfl
  have hexp2 (r : Fin n) (w : Fin 4 → ℝ) : expand r w 2 = w 2 := rfl
  have hexp3 (r : Fin n) (w : Fin 4 → ℝ) : expand r w 3 = w 3 := rfl
  have hexp_eq (r : Fin n) (w : Fin 4 → ℝ) (hsum : ∑ i, w i = 1)
      (hxw : ∑ i, w i • (edgeNSectionChild T n hn u v huv r).points i = x) :
      ∑ i, expand r w i = 1 ∧
      ∑ i, expand r w i • (T.reindex σ).points i = x := by
    refine ⟨?_, ?_⟩
    · rw [sum_fin31_real, hexp0, hexp1, hexp2, hexp3]
      rw [Fin.sum_univ_four] at hsum
      linarith
    · rw [← hxw, sum_fin31_vec, Fin.sum_univ_four, hexp0, hexp1, hexp2, hexp3]
      simp only [Affine.Simplex.reindex_points, Function.comp_apply, h0, h1, h2, h3,
        edgeNSectionChild_points_zero, edgeNSectionChild_points_one,
        edgeNSectionChild_points_two, edgeNSectionChild_points_three, subdivPoint_eq_add]
      push_cast
      module
  obtain ⟨hs1, hx1⟩ := hexp_eq r₁ w₁ hw₁_sum hw₁_x
  obtain ⟨hs2, hx2⟩ := hexp_eq r₂ w₂ hw₂_sum hw₂_x
  have hco := (T.reindex σ).barycentric_coords_injective hs1 hs2 (hx1.trans hx2.symm)
  have heq0 : expand r₁ w₁ 0 = expand r₂ w₂ 0 := congrFun hco 0
  have heq1 : expand r₁ w₁ 1 = expand r₂ w₂ 1 := congrFun hco 1
  rw [hexp0, hexp0] at heq0
  rw [hexp1, hexp1] at heq1
  have hw01 : w₁ 0 + w₁ 1 = w₂ 0 + w₂ 1 := by linarith
  have hS_pos : 0 < w₁ 0 + w₁ 1 := add_pos (hw₁_pos 0) (hw₁_pos 1)
  have hlt1 : (r₁.val : ℝ) / n * (w₁ 0 + w₁ 1) <
      w₁ 0 * ((r₁.val : ℝ) / n) + w₁ 1 * (((r₁.val : ℝ) + 1) / n) := by
    have : w₁ 0 * ((r₁.val : ℝ) / n) + w₁ 1 * (((r₁.val : ℝ) + 1) / n) -
        (r₁.val : ℝ) / n * (w₁ 0 + w₁ 1) = w₁ 1 / n := by ring
    linarith [div_pos (hw₁_pos 1) hn_pos]
  have hgt1 : w₁ 0 * ((r₁.val : ℝ) / n) + w₁ 1 * (((r₁.val : ℝ) + 1) / n) <
      ((r₁.val : ℝ) + 1) / n * (w₁ 0 + w₁ 1) := by
    have : ((r₁.val : ℝ) + 1) / n * (w₁ 0 + w₁ 1) -
        (w₁ 0 * ((r₁.val : ℝ) / n) + w₁ 1 * (((r₁.val : ℝ) + 1) / n)) = w₁ 0 / n := by ring
    linarith [div_pos (hw₁_pos 0) hn_pos]
  have hlt2 : (r₂.val : ℝ) / n * (w₂ 0 + w₂ 1) <
      w₂ 0 * ((r₂.val : ℝ) / n) + w₂ 1 * (((r₂.val : ℝ) + 1) / n) := by
    have : w₂ 0 * ((r₂.val : ℝ) / n) + w₂ 1 * (((r₂.val : ℝ) + 1) / n) -
        (r₂.val : ℝ) / n * (w₂ 0 + w₂ 1) = w₂ 1 / n := by ring
    linarith [div_pos (hw₂_pos 1) hn_pos]
  have hgt2 : w₂ 0 * ((r₂.val : ℝ) / n) + w₂ 1 * (((r₂.val : ℝ) + 1) / n) <
      ((r₂.val : ℝ) + 1) / n * (w₂ 0 + w₂ 1) := by
    have : ((r₂.val : ℝ) + 1) / n * (w₂ 0 + w₂ 1) -
        (w₂ 0 * ((r₂.val : ℝ) / n) + w₂ 1 * (((r₂.val : ℝ) + 1) / n)) = w₂ 0 / n := by ring
    linarith [div_pos (hw₂_pos 0) hn_pos]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hle : ((r₁.val : ℝ) + 1) / n ≤ (r₂.val : ℝ) / n := by
      gcongr; exact_mod_cast hlt
    have hm := mul_le_mul_of_nonneg_right hle hS_pos.le
    rw [← hw01] at hlt2
    linarith
  · have hle : ((r₂.val : ℝ) + 1) / n ≤ (r₁.val : ℝ) / n := by
      gcongr; exact_mod_cast hgt
    have hm := mul_le_mul_of_nonneg_right hle hS_pos.le
    rw [← hw01] at hgt2
    linarith

theorem edgeNSectionChild_injective (T : Tet) {n : ℕ} (hn : 2 ≤ n) (u v : Vec3)
    (huv : s(u, v) ∈ tetEdges T) :
    Function.Injective (edgeNSectionChild T n hn u v huv) := by
  intro r₁ r₂ heq
  by_contra hne
  have hdisj := edgeNSectionChild_openSimplex_disjoint T hn u v huv hne
  rw [heq] at hdisj
  obtain ⟨c, hc⟩ := (edgeNSectionChild T n hn u v huv r₂).openSimplex_nonempty
  exact hdisj.notMem_of_mem_left hc hc

theorem card_edgeNSection_eq (T : Tet) {n : ℕ} (hn : 2 ≤ n) (u v : Vec3)
    (huv : s(u, v) ∈ tetEdges T) :
    (edgeNSection T n hn u v huv).card = n := by
  classical
  rw [edgeNSection, Finset.card_image_of_injective _ (edgeNSectionChild_injective T hn u v huv),
    Finset.card_fin]

theorem edgeNSection_iUnion_closedSimplex (T : Tet) {n : ℕ} (hn : 2 ≤ n) (u v : Vec3)
    (huv : s(u, v) ∈ tetEdges T) :
    (⋃ T' ∈ edgeNSection T n hn u v huv, T'.closedSimplex) = T.closedSimplex := by
  refine Set.Subset.antisymm ?_ ?_
  · refine Set.iUnion₂_subset fun T' hT' ↦ ?_
    obtain ⟨r, rfl⟩ := mem_edgeNSection_iff.mp hT'
    exact edgeNSectionChild_closedSimplex_subset T hn u v huv r
  · intro x hx
    obtain ⟨a₀, a₁, a₂, a₃, ha₀, ha₁, ha₂, ha₃, hsum, hx_eq⟩ :=
      (mem_closedSimplex_tet_of_edge T huv).mp hx
    have hn_pos : (0 : ℝ) < n := by positivity
    have hS : 0 ≤ a₀ + a₁ := add_nonneg ha₀ ha₁
    by_cases hS0 : a₀ + a₁ = 0
    · have ha_0 : a₀ = 0 := by linarith
      have ha_1 : a₁ = 0 := by linarith
      refine Set.mem_iUnion₂.mpr ⟨edgeNSectionChild T n hn u v huv ⟨0, by omega⟩,
        mem_edgeNSection_iff.mpr ⟨⟨0, by omega⟩, rfl⟩, ?_⟩
      rw [mem_closedSimplex_edgeNSectionChild_iff]
      refine ⟨a₀, a₁, a₂, a₃, ha₀, ha₁, ha₂, ha₃, hsum, ?_, ?_, hx_eq⟩ <;>
        simp [ha_0, ha_1]
    · have hS_pos : 0 < a₀ + a₁ := lt_of_le_of_ne hS (Ne.symm hS0)
      let t : ℝ := a₁ / (a₀ + a₁)
      have ht0 : 0 ≤ t := div_nonneg ha₁ hS_pos.le
      have ht1 : t ≤ 1 := (div_le_one hS_pos).mpr (by linarith)
      let m : ℕ := min (n - 1) ⌊(n : ℝ) * t⌋₊
      have hm_lt : m < n := by omega
      let r : Fin n := ⟨m, hm_lt⟩
      refine Set.mem_iUnion₂.mpr ⟨edgeNSectionChild T n hn u v huv r,
        mem_edgeNSection_iff.mpr ⟨r, rfl⟩, ?_⟩
      rw [mem_closedSimplex_edgeNSectionChild_iff]
      refine ⟨a₀, a₁, a₂, a₃, ha₀, ha₁, ha₂, ha₃, hsum, ?_, ?_, hx_eq⟩
      · have hm_le_nat : m ≤ ⌊(n : ℝ) * t⌋₊ := min_le_right _ _
        have hm_le : (m : ℝ) ≤ (n : ℝ) * t :=
          (Nat.cast_le.mpr hm_le_nat).trans (Nat.floor_le (mul_nonneg hn_pos.le ht0))
        have hdiv : (m : ℝ) / n ≤ t := by
          rw [div_le_iff₀ hn_pos]; linarith
        simpa [r, t, div_le_iff₀ hS_pos] using (mul_le_mul_of_nonneg_right hdiv hS_pos.le).trans_eq
          (div_mul_cancel₀ a₁ hS_pos.ne')
      · have hm_ge : (n : ℝ) * t ≤ (m : ℝ) + 1 := by
          by_cases hcase : ⌊(n : ℝ) * t⌋₊ ≤ n - 1
          · have hm_eq : m = ⌊(n : ℝ) * t⌋₊ := min_eq_right hcase
            rw [hm_eq]
            exact (Nat.lt_floor_add_one _).le
          · have hm_eq : m = n - 1 := min_eq_left (by omega)
            rw [hm_eq]
            have hn1 : ((n - 1 : ℕ) : ℝ) + 1 = n := by
              rw [Nat.cast_sub (by omega), Nat.cast_one]
              ring
            rw [hn1]
            nlinarith
        have hdiv : t ≤ ((m : ℝ) + 1) / n := by
          rw [le_div_iff₀ hn_pos]; linarith
        simpa [r, t] using (div_mul_cancel₀ a₁ hS_pos.ne').symm.trans_le
          (mul_le_mul_of_nonneg_right hdiv hS_pos.le)

/-- Every child in `edgeNSection T n hn u v huv` has volume `T.volume / n`. -/
theorem edgeNSectionChild_volume (T : Tet) {n : ℕ} (hn : 2 ≤ n) (u v : Vec3)
    (huv : s(u, v) ∈ tetEdges T) (r : Fin n) :
    (edgeNSectionChild T n hn u v huv r).volume = T.volume / n := by
  obtain ⟨σ, h0, h1, h2, h3⟩ := tet_vertex_equiv_of_edge huv
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  let T' := edgeNSectionChild T n hn u v huv r
  have hT_vol : (T.reindex σ).volume = T.volume := T.volume_reindex σ
  rw [← hT_vol, tetVolume_eq_abs_det_div_six T', tetVolume_eq_abs_det_div_six (T.reindex σ)]
  have hdet : |(tetEdgeMatrix T').det| = |(tetEdgeMatrix (T.reindex σ)).det| / n := by
    have hdet_eq : (tetEdgeMatrix T').det = (tetEdgeMatrix (T.reindex σ)).det / n := by
      rw [Matrix.det_fin_three, Matrix.det_fin_three]
      have hc0 (j : Fin 3) : tetEdgeMatrix T' 0 j =
          (1 / n : ℝ) * (tetEdgeMatrix (T.reindex σ) 0 j) := by
        simp [T', tetEdgeMatrix_apply, subdivPoint_eq_add, Affine.Simplex.reindex_points,
          h0, h1, vsub_eq_sub]
        field_simp [hn0]; ring
      have hc1 (j : Fin 3) : tetEdgeMatrix T' 1 j =
          tetEdgeMatrix (T.reindex σ) 1 j -
            ((r.val : ℝ) / n) * tetEdgeMatrix (T.reindex σ) 0 j := by
        simp [T', tetEdgeMatrix_apply, subdivPoint_eq_add, Affine.Simplex.reindex_points,
          h0, h1, h2, vsub_eq_sub]
        field_simp [hn0]; ring
      have hc2 (j : Fin 3) : tetEdgeMatrix T' 2 j =
          tetEdgeMatrix (T.reindex σ) 2 j -
            ((r.val : ℝ) / n) * tetEdgeMatrix (T.reindex σ) 0 j := by
        simp [T', tetEdgeMatrix_apply, subdivPoint_eq_add, Affine.Simplex.reindex_points,
          h0, h1, h3, vsub_eq_sub]
        field_simp [hn0]; ring
      simp_rw [hc0, hc1, hc2]
      field_simp [hn0]
      ring
    rw [hdet_eq, abs_div, abs_of_pos hn_pos]
  rw [hdet]
  ring

/-! ### 4. Classical and Conforming LE n-Section Algorithms & Descendant Sequences -/

/-- One step of the classical LE `n`-section algorithm (`def:G`): every element `T ∈ G` is
independently subdivided along one of its longest edges. -/
@[expose] def IsClassicalLERefinementStep (n : ℕ) (hn : 2 ≤ n) (G G' : Finset Tet) : Prop :=
  let := Classical.decEq Tet
  ∃ edgeChoice : Tet → Vec3 × Vec3,
    (∀ T ∈ G, ∃ _h : s((edgeChoice T).1, (edgeChoice T).2) ∈ tetEdges T,
      IsLongestEdge T s((edgeChoice T).1, (edgeChoice T).2)) ∧
    G' = G.biUnion fun T ↦
      if h : s((edgeChoice T).1, (edgeChoice T).2) ∈ tetEdges T then
        edgeNSection T n hn (edgeChoice T).1 (edgeChoice T).2 h
      else ∅

/-- An infinite sequence of partitions generated by the classical LE `n`-section algorithm. -/
@[expose] def IsClassicalLESequence (n : ℕ) (hn : 2 ≤ n) (Ω : Set Vec3)
    (G : ℕ → Finset Tet) : Prop :=
  IsTetrahedralPartition Ω (G 0) ∧ ∀ k : ℕ, IsClassicalLERefinementStep n hn (G k) (G (k + 1))

theorem isTetrahedralPartition_of_classicalStep {n : ℕ} {hn : 2 ≤ n} {Ω : Set Vec3}
    {G G' : Finset Tet} (hpart : IsTetrahedralPartition Ω G)
    (hstep : IsClassicalLERefinementStep n hn G G') :
    IsTetrahedralPartition Ω G' := by
  classical
  rcases hstep with ⟨choice, hlong, rfl⟩
  constructor
  · intro T₁' h₁' T₂' h₂' hne
    rw [Finset.mem_biUnion] at h₁' h₂'
    rcases h₁' with ⟨T₁, hT₁, h₁'⟩
    rcases h₂' with ⟨T₂, hT₂, h₂'⟩
    have he₁ : s((choice T₁).1, (choice T₁).2) ∈ tetEdges T₁ := (hlong T₁ hT₁).1
    have he₂ : s((choice T₂).1, (choice T₂).2) ∈ tetEdges T₂ := (hlong T₂ hT₂).1
    rw [dite_eq_left he₁] at h₁'
    rw [dite_eq_left he₂] at h₂'
    obtain ⟨r₁, rfl⟩ := mem_edgeNSection_iff.mp h₁'
    obtain ⟨r₂, rfl⟩ := mem_edgeNSection_iff.mp h₂'
    by_cases hTeq : T₁ = T₂
    · subst hTeq
      have hr : r₁ ≠ r₂ := fun h ↦ hne (by subst h; rfl)
      exact edgeNSectionChild_openSimplex_disjoint T₁ hn _ _ he₁ hr
    · have hdisj := hpart.1 T₁ hT₁ T₂ hT₂ hTeq
      exact hdisj.mono (edgeNSectionChild_openSimplex_subset T₁ hn _ _ he₁ r₁)
        (edgeNSectionChild_openSimplex_subset T₂ hn _ _ he₂ r₂)
  · rw [← hpart.2]
    ext x
    simp only [Set.mem_iUnion, Finset.mem_biUnion]
    constructor
    · rintro ⟨T', ⟨T, hT, hT'⟩, hx⟩
      have he : s((choice T).1, (choice T).2) ∈ tetEdges T := (hlong T hT).1
      rw [dite_eq_left he] at hT'
      obtain ⟨r, rfl⟩ := mem_edgeNSection_iff.mp hT'
      exact ⟨T, hT, edgeNSectionChild_closedSimplex_subset T hn _ _ he r hx⟩
    · rintro ⟨T, hT, hx⟩
      have he : s((choice T).1, (choice T).2) ∈ tetEdges T := (hlong T hT).1
      have hcov := edgeNSection_iUnion_closedSimplex T hn (choice T).1 (choice T).2 he
      have hx' : x ∈ ⋃ T' ∈ edgeNSection T n hn (choice T).1 (choice T).2 he,
          T'.closedSimplex := by rwa [hcov]
      rcases Set.mem_iUnion₂.mp hx' with ⟨T', hT', hx''⟩
      refine ⟨T', ⟨T, hT, ?_⟩, hx''⟩
      rwa [dite_eq_left he]

theorem isTetrahedralPartition_classicalLESequence {n : ℕ} {hn : 2 ≤ n} {Ω : Set Vec3}
    {G : ℕ → Finset Tet} (hseq : IsClassicalLESequence n hn Ω G) (k : ℕ) :
    IsTetrahedralPartition Ω (G k) := by
  induction k with
  | zero => exact hseq.1
  | succ k ih => exact isTetrahedralPartition_of_classicalStep ih (hseq.2 k)

theorem card_classicalStep {n : ℕ} {hn : 2 ≤ n} {Ω : Set Vec3} {G G' : Finset Tet}
    (hpart : IsTetrahedralPartition Ω G) (hstep : IsClassicalLERefinementStep n hn G G') :
    G'.card = n * G.card := by
  classical
  rcases hstep with ⟨choice, hlong, rfl⟩
  rw [Finset.card_biUnion]
  · have hsum : ∑ T ∈ G, (if h : s((choice T).1, (choice T).2) ∈ tetEdges T then
        edgeNSection T n hn (choice T).1 (choice T).2 h else ∅).card = ∑ _T ∈ G, n := by
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      have he : s((choice T).1, (choice T).2) ∈ tetEdges T := (hlong T hT).1
      rw [dite_eq_left he, card_edgeNSection_eq]
    rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm]
  · intro T₁ hT₁ T₂ hT₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro T' h₁' h₂'
    have he₁ : s((choice T₁).1, (choice T₁).2) ∈ tetEdges T₁ := (hlong T₁ hT₁).1
    have he₂ : s((choice T₂).1, (choice T₂).2) ∈ tetEdges T₂ := (hlong T₂ hT₂).1
    rw [dite_eq_left he₁] at h₁'
    rw [dite_eq_left he₂] at h₂'
    obtain ⟨r₁, rfl⟩ := mem_edgeNSection_iff.mp h₁'
    obtain ⟨r₂, heq⟩ := mem_edgeNSection_iff.mp h₂'
    have hdisj := (hpart.1 T₁ hT₁ T₂ hT₂ hne).mono
      (edgeNSectionChild_openSimplex_subset T₁ hn _ _ he₁ r₁)
      (edgeNSectionChild_openSimplex_subset T₂ hn _ _ he₂ r₂)
    obtain ⟨c, hc⟩ := (edgeNSectionChild T₁ n hn _ _ he₁ r₁).openSimplex_nonempty
    have hc₂ : c ∈ (edgeNSectionChild T₂ n hn _ _ he₂ r₂).openSimplex := by
      rw [heq]; exact hc
    exact hdisj.notMem_of_mem_left hc hc₂

/-- Exact element-count formulas `#G_{k+1} = n #G_k` and `#G_k = n^k #G_0` (`def:G`). -/
theorem card_classicalLESequence {n : ℕ} {hn : 2 ≤ n} {Ω : Set Vec3} {G : ℕ → Finset Tet}
    (hseq : IsClassicalLESequence n hn Ω G) (k : ℕ) :
    (G (k + 1)).card = n * (G k).card ∧ (G k).card = n ^ k * (G 0).card := by
  have hsucc : ∀ m, (G (m + 1)).card = n * (G m).card := fun m ↦
    card_classicalStep (isTetrahedralPartition_classicalLESequence hseq m) (hseq.2 m)
  refine ⟨hsucc k, ?_⟩
  induction k with
  | zero => simp
  | succ m ih => rw [hsucc m, ih, pow_succ', mul_assoc]

/-- The edge set `ℰ(P)` of a tetrahedral partition `P`. -/
noncomputable def partitionEdges (P : Finset Tet) : Finset (Sym2 Vec3) :=
  let := Classical.decEq (Sym2 Vec3)
  P.biUnion tetEdges

theorem mem_partitionEdges_iff {P : Finset Tet} {e : Sym2 Vec3} :
    e ∈ partitionEdges P ↔ ∃ T ∈ P, e ∈ tetEdges T := by
  classical
  simp [partitionEdges]

/-- The full incident edge patch `ω(e) = {T ∈ P : e is an edge of T}`. -/
noncomputable def edgePatch (P : Finset Tet) (e : Sym2 Vec3) : Finset Tet :=
  let := Classical.decPred (fun T : Tet ↦ e ∈ tetEdges T)
  P.filter (fun T ↦ e ∈ tetEdges T)

theorem mem_edgePatch_iff {P : Finset Tet} {e : Sym2 Vec3} {T : Tet} :
    T ∈ edgePatch P e ↔ T ∈ P ∧ e ∈ tetEdges T := by
  classical
  simp [edgePatch]

theorem edgePatch_subset (P : Finset Tet) (e : Sym2 Vec3) : edgePatch P e ⊆ P := by
  intro T hT
  exact (mem_edgePatch_iff.mp hT).1

theorem edgePatch_nonempty_of_mem_partitionEdges {P : Finset Tet} {e : Sym2 Vec3}
    (he : e ∈ partitionEdges P) : (edgePatch P e).Nonempty := by
  obtain ⟨T, hT, heT⟩ := mem_partitionEdges_iff.mp he
  exact ⟨T, mem_edgePatch_iff.mpr ⟨hT, heT⟩⟩

/-- One step of the conforming LE `n`-section algorithm (`def:P`): choose a globally longest edge
`e_m = s(u, v) ∈ ℰ(P_m)` and refine every tetrahedron in its incident patch `ω_m(e_m)` using the
same subdivision points along `(u, v)`. -/
@[expose] def IsConformingLERefinementStep (n : ℕ) (hn : 2 ≤ n) (P P' : Finset Tet) : Prop :=
  let := Classical.decEq Tet
  ∃ u v : Vec3, s(u, v) ∈ partitionEdges P ∧ edgeLength s(u, v) = meshSize P ∧
    P' = (P \ edgePatch P s(u, v)) ∪
      (edgePatch P s(u, v)).biUnion fun T ↦
        if h : s(u, v) ∈ tetEdges T then edgeNSection T n hn u v h else ∅

/-- An infinite sequence of partitions generated by the conforming LE `n`-section algorithm. -/
@[expose] def IsConformingLESequence (n : ℕ) (hn : 2 ≤ n) (Ω : Set Vec3)
    (P : ℕ → Finset Tet) : Prop :=
  IsConformingPartition Ω (P 0) ∧ ∀ m : ℕ, IsConformingLERefinementStep n hn (P m) (P (m + 1))

/-- `T'` is a longest-edge `n`-section child of `T`. -/
@[expose] def IsLEChild (n : ℕ) (hn : 2 ≤ n) (T T' : Tet) : Prop :=
  ∃ u v : Vec3, ∃ h : s(u, v) ∈ tetEdges T,
    IsLongestEdge T s(u, v) ∧ T' ∈ edgeNSection T n hn u v h

/-- `T'` is a child of `T` obtained by subdividing the unique longest edge of `T`. -/
@[expose] def IsUniqueLEChild (n : ℕ) (hn : 2 ≤ n) (T T' : Tet) : Prop :=
  ∃ u v : Vec3, ∃ h : s(u, v) ∈ tetEdges T,
    IsUniqueLongestEdge T s(u, v) ∧ T' ∈ edgeNSection T n hn u v h

theorem IsUniqueLEChild.isLEChild {n : ℕ} {hn : 2 ≤ n} {T T' : Tet}
    (h : IsUniqueLEChild n hn T T') : IsLEChild n hn T T' := by
  obtain ⟨u, v, huv, huniq, hmem⟩ := h
  exact ⟨u, v, huv, huniq.1, hmem⟩

/-- An infinite nested longest-edge `n`-section descendant sequence of tetrahedra. -/
@[expose] def IsLEDescendantSeq (n : ℕ) (hn : 2 ≤ n) (T : ℕ → Tet) : Prop :=
  ∀ k : ℕ, IsLEChild n hn (T k) (T (k + 1))

/-- An infinite longest-edge `n`-section descendant sequence where the longest edge is unique at
every step. -/
@[expose] def IsUniqueLEDescendantSeq (n : ℕ) (hn : 2 ≤ n) (T : ℕ → Tet) : Prop :=
  ∀ k : ℕ, IsUniqueLEChild n hn (T k) (T (k + 1))

theorem IsUniqueLEDescendantSeq.isLEDescendantSeq {n : ℕ} {hn : 2 ≤ n} {T : ℕ → Tet}
    (h : IsUniqueLEDescendantSeq n hn T) : IsLEDescendantSeq n hn T :=
  fun k ↦ (h k).isLEChild

theorem isLEChild_closedSimplex_subset {n : ℕ} {hn : 2 ≤ n} {T T' : Tet}
    (h : IsLEChild n hn T T') : T'.closedSimplex ⊆ T.closedSimplex := by
  obtain ⟨u, v, huv, _, hmem⟩ := h
  obtain ⟨r, rfl⟩ := mem_edgeNSection_iff.mp hmem
  exact edgeNSectionChild_closedSimplex_subset T hn u v huv r

theorem isLEChild_volume {n : ℕ} {hn : 2 ≤ n} {T T' : Tet}
    (h : IsLEChild n hn T T') : T'.volume = T.volume / n := by
  obtain ⟨u, v, huv, _, hmem⟩ := h
  obtain ⟨r, rfl⟩ := mem_edgeNSection_iff.mp hmem
  exact edgeNSectionChild_volume T hn u v huv r

theorem mapTet_reindex (T : Tet) (f : Vec3 ≃ᵃⁱ[ℝ] Vec3) (σ : Fin 4 ≃ Fin 4) :
    mapTet (T.reindex σ) f = (mapTet T f).reindex σ := by
  ext i
  rfl

theorem isLEChild_mapTet {n : ℕ} {hn : 2 ≤ n} {T T' : Tet} (f : Vec3 ≃ᵃⁱ[ℝ] Vec3)
    (h : IsLEChild n hn T T') : IsLEChild n hn (mapTet T f) (mapTet T' f) := by
  obtain ⟨u, v, huv, hlong, hmem⟩ := h
  obtain ⟨r, rfl⟩ := mem_edgeNSection_iff.mp hmem
  have hlong' : IsLongestEdge (mapTet T f) s(f u, f v) := (mapTet_isLongestEdge T f).mpr hlong
  refine ⟨f u, f v, hlong'.1, hlong', mem_edgeNSection_iff.mpr ⟨r, ?_⟩⟩
  exact (mapTet_edgeNSectionChild T n hn f u v huv hlong'.1 r).symm

theorem isUniqueLEChild_mapTet {n : ℕ} {hn : 2 ≤ n} {T T' : Tet} (f : Vec3 ≃ᵃⁱ[ℝ] Vec3)
    (h : IsUniqueLEChild n hn T T') : IsUniqueLEChild n hn (mapTet T f) (mapTet T' f) := by
  obtain ⟨u, v, huv, huniq, hmem⟩ := h
  obtain ⟨r, rfl⟩ := mem_edgeNSection_iff.mp hmem
  have huniq' : IsUniqueLongestEdge (mapTet T f) s(f u, f v) :=
    (mapTet_isUniqueLongestEdge T f).mpr huniq
  refine ⟨f u, f v, huniq'.1.1, huniq', mem_edgeNSection_iff.mpr ⟨r, ?_⟩⟩
  exact (mapTet_edgeNSectionChild T n hn f u v huv huniq'.1.1 r).symm

private lemma edgeNSectionChild_reindex_exists (T : Tet) (σ : Fin 4 ≃ Fin 4) {n : ℕ}
    (hn : 2 ≤ n) (u v : Vec3) (huv : s(u, v) ∈ tetEdges T) (r : Fin n) :
    ∃ τ : Fin 4 ≃ Fin 4,
      (edgeNSectionChild T n hn u v huv r).reindex τ ∈
        edgeNSection (T.reindex σ) n hn u v ((reindexTet_tetEdges T σ).symm ▸ huv) := by
  let huv' : s(u, v) ∈ tetEdges (T.reindex σ) := (reindexTet_tetEdges T σ).symm ▸ huv
  have hc : otherVertex0 (T.reindex σ) huv' ∈ Set.range T.points := by
    rw [← Affine.Simplex.reindex_range_points T σ]
    exact ⟨_, rfl⟩
  have hd : otherVertex1 (T.reindex σ) huv' ∈ Set.range T.points := by
    rw [← Affine.Simplex.reindex_range_points T σ]
    exact ⟨_, rfl⟩
  rcases otherVertices_eq_pair huv hc hd
      (otherVertex0_ne_u _ huv') (otherVertex0_ne_v _ huv')
      (otherVertex1_ne_u _ huv') (otherVertex1_ne_v _ huv')
      (otherVertex0_ne_otherVertex1 _ huv') with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · refine ⟨Equiv.refl _, mem_edgeNSection_iff.mpr ⟨r, ?_⟩⟩
    ext i
    fin_cases i <;> simp [h0, h1]
  · refine ⟨Equiv.swap 2 3, mem_edgeNSection_iff.mpr ⟨r, ?_⟩⟩
    have hs0 : Equiv.swap (2 : Fin 4) 3 0 = 0 := rfl
    have hs1 : Equiv.swap (2 : Fin 4) 3 1 = 1 := rfl
    have hs2 : Equiv.swap (2 : Fin 4) 3 2 = 3 := rfl
    have hs3 : Equiv.swap (2 : Fin 4) 3 3 = 2 := rfl
    ext i
    fin_cases i <;> simp [Affine.Simplex.reindex_points, Equiv.symm_swap, hs0, hs1, hs2, hs3,
      h0, h1]

theorem isLEChild_reindex_exists {n : ℕ} {hn : 2 ≤ n} {T T' : Tet} (σ : Fin 4 ≃ Fin 4)
    (h : IsLEChild n hn T T') :
    ∃ τ : Fin 4 ≃ Fin 4, IsLEChild n hn (T.reindex σ) (T'.reindex τ) := by
  obtain ⟨u, v, huv, hlong, hmem⟩ := h
  obtain ⟨r, rfl⟩ := mem_edgeNSection_iff.mp hmem
  obtain ⟨τ, hmem'⟩ := edgeNSectionChild_reindex_exists T σ hn u v huv r
  exact ⟨τ, u, v, (reindexTet_tetEdges T σ).symm ▸ huv,
    (reindexTet_isLongestEdge T σ).mpr hlong, hmem'⟩

theorem isUniqueLEChild_reindex_exists {n : ℕ} {hn : 2 ≤ n} {T T' : Tet} (σ : Fin 4 ≃ Fin 4)
    (h : IsUniqueLEChild n hn T T') :
    ∃ τ : Fin 4 ≃ Fin 4, IsUniqueLEChild n hn (T.reindex σ) (T'.reindex τ) := by
  obtain ⟨u, v, huv, huniq, hmem⟩ := h
  obtain ⟨r, rfl⟩ := mem_edgeNSection_iff.mp hmem
  obtain ⟨τ, hmem'⟩ := edgeNSectionChild_reindex_exists T σ hn u v huv r
  exact ⟨τ, u, v, (reindexTet_tetEdges T σ).symm ▸ huv,
    (reindexTet_isUniqueLongestEdge T σ).mpr huniq, hmem'⟩

/-- Any infinite LE `n`-section descendant branch `T` embeds into a full classical LE `n`-section
sequence `G` on `Ω = (T 0).openSimplex` starting from `G 0 = {T 0}` (Section 6 Remark). -/
theorem exists_classicalLESequence_of_isLEDescendantSeq {n : ℕ} (hn : 2 ≤ n)
    {T : ℕ → Tet} (hseq : IsLEDescendantSeq n hn T) :
    ∃ G : ℕ → Finset Tet,
      IsClassicalLESequence n hn (T 0).openSimplex G ∧ G 0 = {T 0} ∧ ∀ k : ℕ, T k ∈ G k := by
  classical
  have hstep_from (k : ℕ) (Gk : Finset Tet) (hTk : T k ∈ Gk) :
      ∃ Gnext : Finset Tet, IsClassicalLERefinementStep n hn Gk Gnext ∧ T (k + 1) ∈ Gnext := by
    obtain ⟨uk, vk, huk, hlongk, hmemk⟩ := hseq k
    have hother (S : Tet) : ∃ p : Vec3 × Vec3,
        s(p.1, p.2) ∈ tetEdges S ∧ IsLongestEdge S s(p.1, p.2) := by
      obtain ⟨e, he, hlen⟩ := exists_mem_tetEdges_edgeLength_eq S
      induction e using Sym2.ind with
      | _ a b => exact ⟨(a, b), he, ⟨he, hlen⟩⟩
    let choice : Tet → Vec3 × Vec3 := fun S ↦
      if S = T k then (uk, vk) else (hother S).choose
    refine ⟨Gk.biUnion fun S ↦
      if h : s((choice S).1, (choice S).2) ∈ tetEdges S then
        edgeNSection S n hn (choice S).1 (choice S).2 h
      else ∅, ⟨choice, ?_, rfl⟩, ?_⟩
    · intro S _
      by_cases hST : S = T k
      · subst hST
        simp only [choice, ↓reduceIte]
        exact ⟨huk, hlongk⟩
      · have hch : choice S = (hother S).choose := by simp [choice, hST]
        rw [hch]
        exact ⟨(hother S).choose_spec.1, (hother S).choose_spec.2⟩
    · refine Finset.mem_biUnion.mpr ⟨T k, hTk, ?_⟩
      simp only [choice, ↓reduceIte, dite_eq_left huk]
      exact hmemk
  let build : (k : ℕ) → { Gk : Finset Tet // T k ∈ Gk } :=
    Nat.rec ⟨{T 0}, Finset.mem_singleton_self _⟩ fun k prev ↦
      ⟨(hstep_from k prev.1 prev.2).choose, (hstep_from k prev.1 prev.2).choose_spec.2⟩
  refine ⟨fun k ↦ (build k).1, ⟨?_, fun k ↦ (hstep_from k (build k).1 (build k).2).choose_spec.1⟩,
    rfl, fun k ↦ (build k).2⟩
  constructor
  · intro S₁ h₁ S₂ h₂ hne
    change S₁ ∈ ({T 0} : Finset Tet) at h₁
    change S₂ ∈ ({T 0} : Finset Tet) at h₂
    rw [Finset.mem_singleton] at h₁ h₂
    exact absurd (h₁.trans h₂.symm) hne
  · change (⋃ T_1 ∈ ({T 0} : Finset Tet), T_1.closedSimplex) = closure (T 0).openSimplex
    simp [(T 0).closure_openSimplex]

/-! ### 5. Common Two-Step Refinement Stencil (Section 3) -/

/-- The common two-step refinement stencil (`eq:map`): subdividing `AD` at `M = (A + (n-1)D)/n`,
then subdividing `BD` at `P = (2B + (n-2)D)/n` and `N = (B + (n-1)D)/n`, and translating
`(M, N, P, C)` by `-N` sends the vertices to `((0, 0, h/n), (0, 0, 0), -D/n, C - ((n-1)/n) D)`. -/
theorem twoStepStencil_map {n : ℕ} (hn : 2 ≤ n) (h cx cy dx dy : ℝ) :
    let A := mkVec3 0 0 h
    let B := mkVec3 0 0 0
    let C := mkVec3 cx cy 0
    let D := mkVec3 dx dy 0
    let M := subdivPoint A D n (n - 1)
    let P := subdivPoint B D n (n - 2)
    let N := subdivPoint B D n (n - 1)
    let t : ℝ := ((n : ℝ) - 1) / n
    M - N = mkVec3 0 0 (h / n) ∧
    N - N = mkVec3 0 0 0 ∧
    P - N = (-((1 : ℝ) / n)) • D ∧
    C - N = C - t • D := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hn2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub hn, Nat.cast_ofNat]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply vec3_ext
    · simp [subdivPoint_eq_add]
    · simp [subdivPoint_eq_add]
    · simp [subdivPoint_eq_add, hn1]; field_simp [hn0]; ring
  · simp
  · apply vec3_ext
    · simp [subdivPoint_eq_add, hn1, hn2]; field_simp [hn0]; ring
    · simp [subdivPoint_eq_add, hn1, hn2]; field_simp [hn0]; ring
    · simp [subdivPoint_eq_add]
  · apply vec3_ext <;> simp [subdivPoint_eq_add, hn1]

end Papers.arxiv_2609_29153
