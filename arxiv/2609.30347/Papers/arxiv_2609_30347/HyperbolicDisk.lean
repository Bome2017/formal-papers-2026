module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Treisman, "Loop content of bond
   percolation on hyperbolic triangulations: an exact identity and a $1/\lambda$ expansion",
   arXiv:2609.30347 (v1), https://arxiv.org/abs/2609.30347v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30347.HyperbolicDiskEdges

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Flag-Complex 3-Clique Equivalence and $\{3, q\}$ `TriangulatedDisk` Instance

Proves that every $3$-clique of `hyperbolicDiskGraph` belongs to `hyperbolicDiskFaces` (no
spurious triangles), proves the combinatorial disk boundary-peeling
property `hyperbolicDisk_exists_unique_face_edge_of_subset`, packages
the finite $\{3, q\}$ ring-disk triangulation as a genuine `TriangulatedDisk` instance
`hyperbolicDisk`, and verifies all six deterministic rows of Table 2:
exact $(V, b, E, F)$ counts and 4-decimal $b/V$ and $1 - 1/\lambda(q)$ enclosures for
$(q, N) \in \{(7, 5), (8, 5), (9, 4), (12, 4), (16, 3), (20, 3)\}$.

## Main declarations

* `hyperbolicDisk_clique_mem_faces`: every $3$-clique in `hyperbolicDiskGraph` is a genuine
  triangular face in `hyperbolicDiskFaces`.
* `hyperbolicDisk_exists_unique_face_edge_of_subset`: every nonempty subset of
  `hyperbolicDiskFaces` has an edge belonging to a unique face in that subset.
* `hyperbolicDisk`: `TriangulatedDisk (HyperbolicDiskVertex q N)` instance for all $q \ge 7$ and
  $N \ge 1$.
* `hyperbolicDisk_q7_ring5_counts`, `hyperbolicDisk_q8_ring5_counts`,
  `hyperbolicDisk_q9_ring4_counts`, `hyperbolicDisk_q12_ring4_counts`,
  `hyperbolicDisk_q16_ring3_counts`, `hyperbolicDisk_q20_ring3_counts`,
  `table_boundary_enclosures`: exact vertex, boundary, edge, and face counts together with
  4-decimal enclosures for $b/V$ and $1 - 1/\lambda(q)$ across all six rows of Table 2.

## Source correspondence

* `curvature-percolation-homology.tex`, Sections 2, 3, and 4.2.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_30347

private lemma ring_cycle_no_triangle {q N : ℕ} (hq : 7 ≤ q) (k : Fin N)
    {i₁ i₂ i₃ : Fin (ringCount q (k.1 + 1))}
    (h12 : (hyperbolicDiskGraph (N := N) hq).Adj (.inr ⟨k, i₁⟩) (.inr ⟨k, i₂⟩))
    (h23 : (hyperbolicDiskGraph (N := N) hq).Adj (.inr ⟨k, i₂⟩) (.inr ⟨k, i₃⟩))
    (h13 : (hyperbolicDiskGraph (N := N) hq).Adj (.inr ⟨k, i₁⟩) (.inr ⟨k, i₃⟩)) : False := by
  have hr7 := ringCount_ge_seven hq k.1
  have hi1 := i₁.2
  have hi2 := i₂.2
  have hi3 := i₃.2
  rw [hyperbolicDiskGraph_adj, hyperbolicDiskAdj_ring_ring] at h12 h23 h13
  simp only [↓reduceDIte, Bool.or_eq_true, beq_iff_eq] at h12 h23 h13
  have hmod : ∀ x : Fin (ringCount q (k.1 + 1)),
      (x.1 + 1) % ringCount q (k.1 + 1) =
        if x.1 + 1 = ringCount q (k.1 + 1) then 0 else x.1 + 1 := by
    intro x
    have hx := x.2
    split_ifs with h
    · simp [h]
    · exact Nat.mod_eq_of_lt (by omega)
  have hm1 := hmod i₁
  have hm2 := hmod i₂
  have hm3 := hmod i₃
  rw [hm1] at h12 h13
  rw [hm2] at h12 h23
  rw [hm3] at h23 h13
  split_ifs at h12 h23 h13
  all_goals rcases h12 with h12 | h21
  all_goals rcases h23 with h23 | h32
  all_goals rcases h13 with h | h
  all_goals omega

private lemma adj_ring_parent_cases {q N : ℕ} (hq : 7 ≤ q) (k : Fin (N - 1))
    (j : Fin (ringCount q (k.1 + 1))) (i : Fin (ringCount q (k.1 + 2)))
    (hadj : (hyperbolicDiskGraph (N := N) hq).Adj
      (.inr ⟨⟨k.1, by omega⟩, j⟩) (.inr ⟨⟨k.1 + 1, by omega⟩, i⟩)) :
    let p : Fin (ringCount q (k.1 + 1)) := ⟨parentIndex q k.1 i.1, parentIndex_lt hq k.1 i.1⟩
    j = p ∨ (i.1 = ringChildOffset q (k.1 + 1) p.1 ∧
      j = cyclicPrev (ringCount_pos hq (k.1 + 1)) p) := by
  have hk_ne : (⟨k.1, by omega⟩ : Fin N) ≠ ⟨k.1 + 1, by omega⟩ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp at hv
    omega
  rw [hyperbolicDiskGraph_adj, hyperbolicDiskAdj_ring_ring] at hadj
  simp only [hk_ne, ↓reduceDIte, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hadj
  rcases hadj with h1 | ⟨h2, h3⟩
  · left; exact Fin.ext h1
  · right; exact ⟨h2, h3⟩

private lemma center_triangle_mem_faces {q N : ℕ} (hq : 7 ≤ q) (hN : 1 ≤ N)
    (x y : HyperbolicDiskVertex q N)
    (hx : (hyperbolicDiskGraph (N := N) hq).Adj (.inl ()) x)
    (hy : (hyperbolicDiskGraph (N := N) hq).Adj (.inl ()) y)
    (hxy : (hyperbolicDiskGraph (N := N) hq).Adj x y) :
    ({.inl (), x, y} : Finset (HyperbolicDiskVertex q N)) ∈
      hyperbolicDiskFaces (N := N) hq hN := by
  rcases x with ⟨⟩ | ⟨k₂, i₂⟩; · simp at hx
  rcases y with ⟨⟩ | ⟨k₃, i₃⟩; · simp at hy
  have hk2 : k₂ = ⟨0, hN⟩ := Fin.ext (by simpa using hx)
  have hk3 : k₃ = ⟨0, hN⟩ := Fin.ext (by simpa using hy)
  subst hk2; subst hk3
  rw [hyperbolicDiskGraph_adj, hyperbolicDiskAdj_ring_ring] at hxy
  simp only [↓reduceDIte, Bool.or_eq_true, beq_iff_eq] at hxy
  rw [hyperbolicDiskFaces_def]
  apply Finset.mem_union_left
  rw [centralDiskFaces_def]
  rcases hxy with h23 | h32
  · have hi3 : i₃ = cyclicNext (ringCount_pos hq 1) i₂ := Fin.ext h23.symm
    subst hi3
    exact Finset.mem_image.mpr ⟨i₂, Finset.mem_univ _, rfl⟩
  · have hi2 : i₂ = cyclicNext (ringCount_pos hq 1) i₃ := Fin.ext h32.symm
    subst hi2
    refine Finset.mem_image.mpr ⟨i₃, Finset.mem_univ _, ?_⟩
    ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma downward_triangle_mem_faces {q N : ℕ} (hq : 7 ≤ q) (hN : 1 ≤ N)
    (k : Fin (N - 1)) (j₁ j₂ : Fin (ringCount q (k.1 + 1)))
    (i : Fin (ringCount q (k.1 + 2)))
    (h12 : (hyperbolicDiskGraph (N := N) hq).Adj (.inr ⟨⟨k.1, by omega⟩, j₁⟩)
      (.inr ⟨⟨k.1, by omega⟩, j₂⟩))
    (h1i : (hyperbolicDiskGraph (N := N) hq).Adj (.inr ⟨⟨k.1, by omega⟩, j₁⟩)
      (.inr ⟨⟨k.1 + 1, by omega⟩, i⟩))
    (h2i : (hyperbolicDiskGraph (N := N) hq).Adj (.inr ⟨⟨k.1, by omega⟩, j₂⟩)
      (.inr ⟨⟨k.1 + 1, by omega⟩, i⟩)) :
    ({Sum.inr ⟨⟨k.1, by omega⟩, j₁⟩, Sum.inr ⟨⟨k.1, by omega⟩, j₂⟩,
      Sum.inr ⟨⟨k.1 + 1, by omega⟩, i⟩} : Finset (HyperbolicDiskVertex q N)) ∈
      hyperbolicDiskFaces (N := N) hq hN := by
  have hr7 := ringCount_ge_seven hq k.1
  let p : Fin (ringCount q (k.1 + 1)) := ⟨parentIndex q k.1 i.1, parentIndex_lt hq k.1 i.1⟩
  have hc1 := adj_ring_parent_cases hq k j₁ i h1i
  have hc2 := adj_ring_parent_cases hq k j₂ i h2i
  rw [hyperbolicDiskGraph_adj, hyperbolicDiskAdj_ring_ring] at h12
  simp only [↓reduceDIte, Bool.or_eq_true, beq_iff_eq] at h12
  have hstep : ∀ (a b : Fin (ringCount q (k.1 + 1))),
      b = cyclicNext (ringCount_pos hq (k.1 + 1)) a →
      (a = p ∨ (i.1 = ringChildOffset q (k.1 + 1) p.1 ∧
        a = cyclicPrev (ringCount_pos hq (k.1 + 1)) p)) →
      (b = p ∨ (i.1 = ringChildOffset q (k.1 + 1) p.1 ∧
        b = cyclicPrev (ringCount_pos hq (k.1 + 1)) p)) →
      ({Sum.inr ⟨⟨k.1, by omega⟩, a⟩, Sum.inr ⟨⟨k.1, by omega⟩, b⟩,
        Sum.inr ⟨⟨k.1 + 1, by omega⟩, i⟩} : Finset (HyperbolicDiskVertex q N)) ∈
        hyperbolicDiskFaces (N := N) hq hN := by
    intro a b hb ha_case hb_case
    rcases ha_case with rfl | ⟨hoff, rfl⟩
    · rcases hb_case with hb_p | ⟨_, hb_prev⟩
      · exact absurd (hb.symm.trans hb_p) (cyclicNext_ne_self (by omega) p)
      · rw [hb] at hb_prev
        exact absurd hb_prev (cyclicNext_ne_cyclicPrev (by omega) p)
    · rcases hb_case with hb_p | ⟨_, hb_prev⟩
      · have hi_fin : i = ⟨ringChildOffset q (k.1 + 1) p.1,
            ringChildOffset_lt_end hq k.1 p.2⟩ := Fin.ext hoff
        rw [hyperbolicDiskFaces_def]
        apply Finset.mem_union_right
        refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_union_left _ ?_⟩
        refine Finset.mem_image.mpr ⟨p, Finset.mem_univ _, ?_⟩
        rw [hb_p, hi_fin]
      · rw [hb] at hb_prev
        exact absurd hb_prev
          (cyclicNext_ne_self (by omega) (cyclicPrev (ringCount_pos hq (k.1 + 1)) p))
  rcases h12 with h12_next | h21_next
  · have hj2 : j₂ = cyclicNext (ringCount_pos hq (k.1 + 1)) j₁ := Fin.ext h12_next.symm
    exact hstep j₁ j₂ hj2 hc1 hc2
  · have hj1 : j₁ = cyclicNext (ringCount_pos hq (k.1 + 1)) j₂ := Fin.ext h21_next.symm
    have heq : ({Sum.inr ⟨⟨k.1, by omega⟩, j₁⟩, Sum.inr ⟨⟨k.1, by omega⟩, j₂⟩,
        Sum.inr ⟨⟨k.1 + 1, by omega⟩, i⟩} : Finset (HyperbolicDiskVertex q N)) =
        {Sum.inr ⟨⟨k.1, by omega⟩, j₂⟩, Sum.inr ⟨⟨k.1, by omega⟩, j₁⟩,
          Sum.inr ⟨⟨k.1 + 1, by omega⟩, i⟩} := by
      ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [heq]
    exact hstep j₂ j₁ hj1 hc2 hc1

private lemma upward_triangle_mem_faces {q N : ℕ} (hq : 7 ≤ q) (hN : 1 ≤ N)
    (k : Fin (N - 1)) (j : Fin (ringCount q (k.1 + 1)))
    (i₁ i₂ : Fin (ringCount q (k.1 + 2)))
    (h12 : (hyperbolicDiskGraph (N := N) hq).Adj (.inr ⟨⟨k.1 + 1, by omega⟩, i₁⟩)
      (.inr ⟨⟨k.1 + 1, by omega⟩, i₂⟩))
    (hj1 : (hyperbolicDiskGraph (N := N) hq).Adj (.inr ⟨⟨k.1, by omega⟩, j⟩)
      (.inr ⟨⟨k.1 + 1, by omega⟩, i₁⟩))
    (hj2 : (hyperbolicDiskGraph (N := N) hq).Adj (.inr ⟨⟨k.1, by omega⟩, j⟩)
      (.inr ⟨⟨k.1 + 1, by omega⟩, i₂⟩)) :
    ({Sum.inr ⟨⟨k.1, by omega⟩, j⟩, Sum.inr ⟨⟨k.1 + 1, by omega⟩, i₁⟩,
      Sum.inr ⟨⟨k.1 + 1, by omega⟩, i₂⟩} : Finset (HyperbolicDiskVertex q N)) ∈
      hyperbolicDiskFaces (N := N) hq hN := by
  have hr1_7 := ringCount_ge_seven hq k.1
  have hr2_7 := ringCount_ge_seven hq (k.1 + 1)
  have hr2_eq : ringCount q (k.1 + 1 + 1) = ringCount q (k.1 + 2) := rfl
  rw [hyperbolicDiskGraph_adj, hyperbolicDiskAdj_ring_ring] at h12
  simp only [↓reduceDIte, Bool.or_eq_true, beq_iff_eq] at h12
  have hstep : ∀ a : Fin (ringCount q (k.1 + 2)),
      (hyperbolicDiskGraph (N := N) hq).Adj (.inr ⟨⟨k.1, by omega⟩, j⟩)
        (.inr ⟨⟨k.1 + 1, by omega⟩, a⟩) →
      (hyperbolicDiskGraph (N := N) hq).Adj (.inr ⟨⟨k.1, by omega⟩, j⟩)
        (.inr ⟨⟨k.1 + 1, by omega⟩, cyclicNext (ringCount_pos hq (k.1 + 2)) a⟩) →
      ({Sum.inr ⟨⟨k.1, by omega⟩, j⟩, Sum.inr ⟨⟨k.1 + 1, by omega⟩, a⟩,
        Sum.inr ⟨⟨k.1 + 1, by omega⟩, cyclicNext (ringCount_pos hq (k.1 + 2)) a⟩} :
        Finset (HyperbolicDiskVertex q N)) ∈ hyperbolicDiskFaces (N := N) hq hN := by
    intro a hja hjna
    let p₁ : Fin (ringCount q (k.1 + 1)) :=
      ⟨parentIndex q k.1 a.1, parentIndex_lt hq k.1 a.1⟩
    let p₂ : Fin (ringCount q (k.1 + 1)) :=
      ⟨parentIndex q k.1 (cyclicNext (ringCount_pos hq (k.1 + 2)) a).1,
        parentIndex_lt hq k.1 _⟩
    have hc1 := adj_ring_parent_cases hq k j a hja
    have hc2 := adj_ring_parent_cases hq k j (cyclicNext _ a) hjna
    have hj_eq_p1 : j = p₁ := by
      rcases hc1 with rfl | ⟨hoff1, hj_prev1⟩
      · rfl
      · exfalso
        dsimp only [p₁] at hoff1
        rcases hc2 with hj_p2 | ⟨hoff2, hj_prev2⟩
        · have hp2_eq : p₂ = cyclicPrev (ringCount_pos hq (k.1 + 1)) p₁ :=
            hj_p2.symm.trans hj_prev1
          by_cases hwrap : a.1 + 1 = ringCount q (k.1 + 2)
          · have hnext0 : (cyclicNext (ringCount_pos hq (k.1 + 2)) a).1 = 0 := by
              simp [cyclicNext_val, hwrap]
            have hp2_0 : p₂.1 = 0 := by
              dsimp only [p₂]
              rw [hnext0]
              exact parentIndex_eq_of_mem hq k.1 0 0 (ringCount_pos hq (k.1 + 1))
                (by simp [ringChildOffset_zero])
                (by have := ringChildOffset_lt_next hq k.1 0
                    rw [ringChildOffset_zero] at this; omega)
            have hp1_lt : parentIndex q k.1 a.1 < ringCount q (k.1 + 1) := parentIndex_lt hq k.1 a.1
            have hval := congrArg Fin.val hp2_eq
            rw [hp2_0] at hval
            simp only [cyclicPrev_val] at hval
            dsimp only [p₁] at hval
            have hp1_le1 : parentIndex q k.1 a.1 ≤ 1 := by
              by_cases hp1_0 : parentIndex q k.1 a.1 = 0
              · omega
              · have hsum : parentIndex q k.1 a.1 + (ringCount q (k.1 + 1) - 1) =
                    ringCount q (k.1 + 1) + (parentIndex q k.1 a.1 - 1) := by omega
                rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hval
                omega
            have hnext_bound := ringChildOffset_lt_next hq k.1 (parentIndex q k.1 a.1)
            have hend_bound := ringChildOffset_mono q (k.1 + 1)
              (show parentIndex q k.1 a.1 + 1 ≤ ringCount q (k.1 + 1) by omega)
            rw [ringChildOffset_end hq k.1] at hend_bound
            omega
          · have ha_lt := a.2
            have hnext_eq : (cyclicNext (ringCount_pos hq (k.1 + 2)) a).1 = a.1 + 1 := by
              simp only [cyclicNext_val]
              exact Nat.mod_eq_of_lt (by omega)
            have hmono : ringChildOffset q (k.1 + 1) p₁.1 ≤
                (cyclicNext (ringCount_pos hq (k.1 + 2)) a).1 := by
              rw [hnext_eq, ← hoff1]
              exact Nat.le_succ _
            have hp2_ge : p₁.1 ≤ p₂.1 := by
              have hpos := ringCount_pos hq (k.1 + 1)
              dsimp only [p₂]
              rw [parentIndex_def]
              simp only [hpos, ↓reduceDIte]
              exact Finset.le_max' _ p₁.1 (Finset.mem_filter.mpr
                ⟨Finset.mem_range.mpr p₁.2, hmono⟩)
            have hval := congrArg Fin.val hp2_eq
            simp only [cyclicPrev_val] at hval
            dsimp only [p₁, p₂] at hval hp2_ge
            have hp1_lt : parentIndex q k.1 a.1 < ringCount q (k.1 + 1) := parentIndex_lt hq k.1 a.1
            have hp2_lt : parentIndex q k.1 (cyclicNext (ringCount_pos hq (k.1 + 2)) a).1 <
                ringCount q (k.1 + 1) := parentIndex_lt hq k.1 _
            by_cases hp1_0 : parentIndex q k.1 a.1 = 0
            · rw [hp1_0, zero_add, Nat.mod_eq_of_lt (by omega)] at hval
              have ha0 : a.1 = 0 := by rw [hoff1, hp1_0, ringChildOffset_zero]
              have h2_le := ringChildOffset_lt_next hq k.1 0
              rw [ringChildOffset_zero] at h2_le
              simp only [zero_add] at h2_le
              have hp2_mono := ringChildOffset_mono q (k.1 + 1) (show 1 ≤
                parentIndex q k.1 (cyclicNext (ringCount_pos hq (k.1 + 2)) a).1 by omega)
              have hp2_le_next : ringChildOffset q (k.1 + 1)
                  (parentIndex q k.1 (cyclicNext (ringCount_pos hq (k.1 + 2)) a).1) ≤
                  (cyclicNext (ringCount_pos hq (k.1 + 2)) a).1 := by
                have hpos := ringCount_pos hq (k.1 + 1)
                rw [parentIndex_def, dite_eq_left hpos]
                exact (Finset.mem_filter.mp (Finset.max'_mem
                  ((Finset.range (ringCount q (k.1 + 1))).filter
                    (fun j ↦ ringChildOffset q (k.1 + 1) j ≤
                      (cyclicNext (ringCount_pos hq (k.1 + 2)) a).1))
                  ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpos,
                    by rw [ringChildOffset_zero]; exact Nat.zero_le _⟩⟩)).2
              omega
            · have hsum : parentIndex q k.1 a.1 + (ringCount q (k.1 + 1) - 1) =
                  ringCount q (k.1 + 1) + (parentIndex q k.1 a.1 - 1) := by omega
              rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hval
              omega
        · have hp_eq : p₁ = p₂ :=
            cyclicPrev_inj (ringCount_pos hq (k.1 + 1)) (hj_prev1.symm.trans hj_prev2)
          have hp_val : parentIndex q k.1 a.1 =
              parentIndex q k.1 (cyclicNext (ringCount_pos hq (k.1 + 2)) a).1 :=
            congrArg Fin.val hp_eq
          have hoff_eq : a.1 = (cyclicNext (ringCount_pos hq (k.1 + 2)) a).1 := by
            rw [hoff1, hoff2]
            exact congrArg (ringChildOffset q (k.1 + 1)) hp_val
          exact cyclicNext_ne_self (by omega) a (Fin.ext hoff_eq.symm)
    rw [hyperbolicDiskFaces_def]
    apply Finset.mem_union_right
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_union_right _ ?_⟩
    refine Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ?_⟩
    rw [hj_eq_p1]
  rcases h12 with h12_next | h21_next
  · have hi2 : i₂ = cyclicNext (ringCount_pos hq (k.1 + 2)) i₁ := Fin.ext h12_next.symm
    rw [hi2] at hj2 ⊢
    exact hstep i₁ hj1 hj2
  · have hi1 : i₁ = cyclicNext (ringCount_pos hq (k.1 + 2)) i₂ := Fin.ext h21_next.symm
    rw [hi1] at hj1 ⊢
    have heq : ({Sum.inr ⟨⟨k.1, by omega⟩, j⟩,
        Sum.inr ⟨⟨k.1 + 1, by omega⟩, cyclicNext (ringCount_pos hq (k.1 + 2)) i₂⟩,
        Sum.inr ⟨⟨k.1 + 1, by omega⟩, i₂⟩} : Finset (HyperbolicDiskVertex q N)) =
        {Sum.inr ⟨⟨k.1, by omega⟩, j⟩, Sum.inr ⟨⟨k.1 + 1, by omega⟩, i₂⟩,
          Sum.inr ⟨⟨k.1 + 1, by omega⟩, cyclicNext (ringCount_pos hq (k.1 + 2)) i₂⟩} := by
      ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [heq]
    exact hstep i₂ hj2 hj1

private lemma ring_adj_level_diff {q N : ℕ} (hq : 7 ≤ q) (a b : Fin N)
    (ia : Fin (ringCount q (a.1 + 1))) (ib : Fin (ringCount q (b.1 + 1)))
    (h : (hyperbolicDiskGraph (N := N) hq).Adj (.inr ⟨a, ia⟩) (.inr ⟨b, ib⟩)) :
    a = b ∨ a.1 + 1 = b.1 ∨ b.1 + 1 = a.1 := by
  rw [hyperbolicDiskGraph_adj, hyperbolicDiskAdj_ring_ring] at h
  by_cases hab : a = b
  · left; exact hab
  · simp only [hab, ↓reduceDIte] at h
    by_cases h1 : a.1 + 1 = b.1
    · right; left; exact h1
    · simp only [h1, ↓reduceDIte] at h
      by_cases h2 : b.1 + 1 = a.1
      · right; right; exact h2
      · simp [h2] at h

private lemma inr_eq_of_val {q N : ℕ} {a b : Fin N} (hab : a.1 = b.1)
    (ia : Fin (ringCount q (a.1 + 1))) (ib : Fin (ringCount q (b.1 + 1))) (hi : ia.1 = ib.1) :
    (Sum.inr ⟨a, ia⟩ : HyperbolicDiskVertex q N) = Sum.inr ⟨b, ib⟩ := by
  have hab' : a = b := Fin.ext hab
  subst hab'
  exact congrArg (fun x : Fin (ringCount q (a.1 + 1)) ↦ (Sum.inr ⟨a, x⟩ : HyperbolicDiskVertex q N))
    (Fin.ext hi)

/-- Every $3$-clique of `hyperbolicDiskGraph` is a genuine triangular face in
`hyperbolicDiskFaces`. -/
theorem hyperbolicDisk_clique_mem_faces {q N : ℕ} (hq : 7 ≤ q) (hN : 1 ≤ N)
    (t : Finset (HyperbolicDiskVertex q N)) (hcard : t.card = 3)
    (hcl : (hyperbolicDiskGraph (N := N) hq).IsClique (t : Set (HyperbolicDiskVertex q N))) :
    t ∈ hyperbolicDiskFaces (N := N) hq hN := by
  rw [Finset.card_eq_three] at hcard
  rcases hcard with ⟨u, v, w, huv, huw, hvw, rfl⟩
  have hadj_uv := hcl (by simp) (by simp) huv
  have hadj_uw := hcl (by simp) (by simp) huw
  have hadj_vw := hcl (by simp) (by simp) hvw
  rcases u with ⟨⟩ | ⟨k₁, i₁⟩
  · exact center_triangle_mem_faces hq hN v w hadj_uv hadj_uw hadj_vw
  rcases v with ⟨⟩ | ⟨k₂, i₂⟩
  · have heq : ({Sum.inr ⟨k₁, i₁⟩, Sum.inl (), w} : Finset (HyperbolicDiskVertex q N)) =
        {.inl (), Sum.inr ⟨k₁, i₁⟩, w} := by
      ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [heq]
    exact center_triangle_mem_faces hq hN _ w hadj_uv.symm hadj_vw hadj_uw
  rcases w with ⟨⟩ | ⟨k₃, i₃⟩
  · have heq : ({Sum.inr ⟨k₁, i₁⟩, Sum.inr ⟨k₂, i₂⟩, Sum.inl ()} :
        Finset (HyperbolicDiskVertex q N)) =
        {.inl (), Sum.inr ⟨k₁, i₁⟩, Sum.inr ⟨k₂, i₂⟩} := by
      ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [heq]
    exact center_triangle_mem_faces hq hN _ _ hadj_uw.symm hadj_vw.symm hadj_uv
  have hd12 := ring_adj_level_diff hq k₁ k₂ i₁ i₂ hadj_uv
  have hd13 := ring_adj_level_diff hq k₁ k₃ i₁ i₃ hadj_uw
  have hd23 := ring_adj_level_diff hq k₂ k₃ i₂ i₃ hadj_vw
  rcases hd12 with rfl | h12 | h21
  · rcases hd13 with rfl | h13 | h31
    · exact absurd (ring_cycle_no_triangle hq k₁ hadj_uv hadj_vw hadj_uw) False.elim
    · let i₃' : Fin (ringCount q (k₁.1 + 1 + 1)) := ⟨i₃.1, by rw [h13]; exact i₃.2⟩
      have hv3 : (Sum.inr ⟨k₃, i₃⟩ : HyperbolicDiskVertex q N) =
          Sum.inr ⟨⟨k₁.1 + 1, by omega⟩, i₃'⟩ :=
        inr_eq_of_val (b := ⟨k₁.1 + 1, by omega⟩) h13.symm i₃ i₃' rfl
      rw [hv3] at hadj_uw hadj_vw ⊢
      exact downward_triangle_mem_faces hq hN ⟨k₁.1, by omega⟩ i₁ i₂ i₃' hadj_uv hadj_uw hadj_vw
    · let i₁' : Fin (ringCount q (k₃.1 + 1 + 1)) := ⟨i₁.1, by rw [h31]; exact i₁.2⟩
      let i₂' : Fin (ringCount q (k₃.1 + 1 + 1)) := ⟨i₂.1, by rw [h31]; exact i₂.2⟩
      have hv1 : (Sum.inr ⟨k₁, i₁⟩ : HyperbolicDiskVertex q N) =
          Sum.inr ⟨⟨k₃.1 + 1, by omega⟩, i₁'⟩ :=
        inr_eq_of_val (b := ⟨k₃.1 + 1, by omega⟩) h31.symm i₁ i₁' rfl
      have hv2 : (Sum.inr ⟨k₁, i₂⟩ : HyperbolicDiskVertex q N) =
          Sum.inr ⟨⟨k₃.1 + 1, by omega⟩, i₂'⟩ :=
        inr_eq_of_val (b := ⟨k₃.1 + 1, by omega⟩) h31.symm i₂ i₂' rfl
      rw [hv1] at hadj_uv hadj_uw ⊢
      rw [hv2] at hadj_uv hadj_vw ⊢
      have heq : ({Sum.inr ⟨⟨k₃.1 + 1, by omega⟩, i₁'⟩, Sum.inr ⟨⟨k₃.1 + 1, by omega⟩, i₂'⟩,
          Sum.inr ⟨k₃, i₃⟩} : Finset (HyperbolicDiskVertex q N)) =
          {Sum.inr ⟨⟨k₃.1, by omega⟩, i₃⟩, Sum.inr ⟨⟨k₃.1 + 1, by omega⟩, i₁'⟩,
            Sum.inr ⟨⟨k₃.1 + 1, by omega⟩, i₂'⟩} := by
        ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [heq]
      exact upward_triangle_mem_faces hq hN ⟨k₃.1, by omega⟩ i₃ i₁' i₂'
        hadj_uv hadj_uw.symm hadj_vw.symm
  · rcases hd13 with rfl | h13 | h31
    · let i₂' : Fin (ringCount q (k₁.1 + 1 + 1)) := ⟨i₂.1, by rw [h12]; exact i₂.2⟩
      have hv2 : (Sum.inr ⟨k₂, i₂⟩ : HyperbolicDiskVertex q N) =
          Sum.inr ⟨⟨k₁.1 + 1, by omega⟩, i₂'⟩ :=
        inr_eq_of_val (b := ⟨k₁.1 + 1, by omega⟩) h12.symm i₂ i₂' rfl
      rw [hv2] at hadj_uv hadj_vw ⊢
      have heq : ({Sum.inr ⟨k₁, i₁⟩, Sum.inr ⟨⟨k₁.1 + 1, by omega⟩, i₂'⟩,
          Sum.inr ⟨k₁, i₃⟩} : Finset (HyperbolicDiskVertex q N)) =
          {Sum.inr ⟨⟨k₁.1, by omega⟩, i₁⟩, Sum.inr ⟨⟨k₁.1, by omega⟩, i₃⟩,
            Sum.inr ⟨⟨k₁.1 + 1, by omega⟩, i₂'⟩} := by
        ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [heq]
      exact downward_triangle_mem_faces hq hN ⟨k₁.1, by omega⟩ i₁ i₃ i₂'
        hadj_uw hadj_uv hadj_vw.symm
    · rcases hd23 with rfl | h23 | h32
      · let i₂' : Fin (ringCount q (k₁.1 + 1 + 1)) := ⟨i₂.1, by rw [h12]; exact i₂.2⟩
        let i₃' : Fin (ringCount q (k₁.1 + 1 + 1)) := ⟨i₃.1, by rw [h13]; exact i₃.2⟩
        have hv2 : (Sum.inr ⟨k₂, i₂⟩ : HyperbolicDiskVertex q N) =
            Sum.inr ⟨⟨k₁.1 + 1, by omega⟩, i₂'⟩ :=
          inr_eq_of_val (b := ⟨k₁.1 + 1, by omega⟩) h12.symm i₂ i₂' rfl
        have hv3 : (Sum.inr ⟨k₂, i₃⟩ : HyperbolicDiskVertex q N) =
            Sum.inr ⟨⟨k₁.1 + 1, by omega⟩, i₃'⟩ :=
          inr_eq_of_val (b := ⟨k₁.1 + 1, by omega⟩) h13.symm i₃ i₃' rfl
        rw [hv2] at hadj_uv hadj_vw ⊢
        rw [hv3] at hadj_uw hadj_vw ⊢
        exact upward_triangle_mem_faces hq hN ⟨k₁.1, by omega⟩ i₁ i₂' i₃'
          hadj_vw hadj_uv hadj_uw
      · omega
      · omega
    · omega
  · rcases hd23 with rfl | h23 | h32
    · let i₁' : Fin (ringCount q (k₂.1 + 1 + 1)) := ⟨i₁.1, by rw [h21]; exact i₁.2⟩
      have hv1 : (Sum.inr ⟨k₁, i₁⟩ : HyperbolicDiskVertex q N) =
          Sum.inr ⟨⟨k₂.1 + 1, by omega⟩, i₁'⟩ :=
        inr_eq_of_val (b := ⟨k₂.1 + 1, by omega⟩) h21.symm i₁ i₁' rfl
      rw [hv1] at hadj_uv hadj_uw ⊢
      have heq : ({Sum.inr ⟨⟨k₂.1 + 1, by omega⟩, i₁'⟩, Sum.inr ⟨k₂, i₂⟩,
          Sum.inr ⟨k₂, i₃⟩} : Finset (HyperbolicDiskVertex q N)) =
          {Sum.inr ⟨⟨k₂.1, by omega⟩, i₂⟩, Sum.inr ⟨⟨k₂.1, by omega⟩, i₃⟩,
            Sum.inr ⟨⟨k₂.1 + 1, by omega⟩, i₁'⟩} := by
        ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [heq]
      exact downward_triangle_mem_faces hq hN ⟨k₂.1, by omega⟩ i₂ i₃ i₁'
        hadj_vw hadj_uv.symm hadj_uw.symm
    · rcases hd13 with rfl | h13 | h31
      · let i₁' : Fin (ringCount q (k₂.1 + 1 + 1)) := ⟨i₁.1, by rw [h21]; exact i₁.2⟩
        let i₃' : Fin (ringCount q (k₂.1 + 1 + 1)) := ⟨i₃.1, by rw [h23]; exact i₃.2⟩
        have hv1 : (Sum.inr ⟨k₁, i₁⟩ : HyperbolicDiskVertex q N) =
            Sum.inr ⟨⟨k₂.1 + 1, by omega⟩, i₁'⟩ :=
          inr_eq_of_val (b := ⟨k₂.1 + 1, by omega⟩) h21.symm i₁ i₁' rfl
        have hv3 : (Sum.inr ⟨k₁, i₃⟩ : HyperbolicDiskVertex q N) =
            Sum.inr ⟨⟨k₂.1 + 1, by omega⟩, i₃'⟩ :=
          inr_eq_of_val (b := ⟨k₂.1 + 1, by omega⟩) h23.symm i₃ i₃' rfl
        rw [hv1] at hadj_uv hadj_uw ⊢
        rw [hv3] at hadj_uw hadj_vw ⊢
        have heq : ({Sum.inr ⟨⟨k₂.1 + 1, by omega⟩, i₁'⟩, Sum.inr ⟨k₂, i₂⟩,
            Sum.inr ⟨⟨k₂.1 + 1, by omega⟩, i₃'⟩} : Finset (HyperbolicDiskVertex q N)) =
            {Sum.inr ⟨⟨k₂.1, by omega⟩, i₂⟩, Sum.inr ⟨⟨k₂.1 + 1, by omega⟩, i₁'⟩,
              Sum.inr ⟨⟨k₂.1 + 1, by omega⟩, i₃'⟩} := by
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        rw [heq]
        exact upward_triangle_mem_faces hq hN ⟨k₂.1, by omega⟩ i₂ i₁' i₃'
          hadj_uw hadj_uv.symm hadj_vw
      · omega
      · omega
    · omega

private def vertexDepth {q N : ℕ} : HyperbolicDiskVertex q N → ℕ
  | .inl () => 0
  | .inr ⟨k, _⟩ => k.1 + 1

private def faceWeight {q N : ℕ} (t : Finset (HyperbolicDiskVertex q N)) : ℕ :=
  ∑ v ∈ t, vertexDepth v

private lemma faceWeight_triple {q N : ℕ} {a b c : HyperbolicDiskVertex q N}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    faceWeight ({a, b, c} : Finset (HyperbolicDiskVertex q N)) =
      vertexDepth a + vertexDepth b + vertexDepth c := by
  dsimp only [faceWeight]
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton]
  omega

private lemma eq_of_pair_mem_cyclic {r : ℕ} (hr : 3 ≤ r) {i i' : Fin r}
    (hi : i = i' ∨ i = cyclicNext (by omega) i')
    (hnext : cyclicNext (by omega) i = i' ∨
      cyclicNext (by omega) i = cyclicNext (by omega) i') :
    i = i' := by
  rcases hi with rfl | rfl
  · rfl
  · rcases hnext with h1 | h2
    · have h1' := congrArg (cyclicPrev (by omega)) h1
      rw [cyclicPrev_cyclicNext] at h1'
      exact absurd h1' (cyclicNext_ne_cyclicPrev hr i')
    · exact cyclicNext_inj (by omega) h2

private lemma mem_centralDiskFaces_depths {q N : ℕ} (hq : 7 ≤ q) (hN : 1 ≤ N)
    {t : Finset (HyperbolicDiskVertex q N)}
    (ht : t ∈ centralDiskFaces (N := N) hq hN) :
    faceWeight t = 2 ∧ ∀ x ∈ t, vertexDepth x ≤ 1 := by
  rw [centralDiskFaces_def] at ht
  rcases Finset.mem_image.mp ht with ⟨i, _, rfl⟩
  have hr7 := ringCount_ge_seven hq 0
  have hr2 : 2 ≤ ringCount q 1 := Nat.le_trans (by decide) hr7
  have hne : (Sum.inr ⟨⟨0, hN⟩, i⟩ : HyperbolicDiskVertex q N) ≠
      Sum.inr ⟨⟨0, hN⟩, cyclicNext (ringCount_pos hq 1) i⟩ := by
    intro h
    have hi : i = cyclicNext (ringCount_pos hq 1) i :=
      eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2
    exact cyclicNext_ne_self hr2 i hi.symm
  refine ⟨?_, ?_⟩
  · rw [faceWeight_triple (by simp) (by simp) hne]
    simp [vertexDepth]
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> dsimp [vertexDepth] <;> omega

private lemma mem_downwardStepFaces_depths {q N : ℕ} (hq : 7 ≤ q) (k : Fin (N - 1))
    {t : Finset (HyperbolicDiskVertex q N)}
    (ht : t ∈ downwardStepFaces (N := N) hq k) :
    faceWeight t = 3 * k.1 + 4 ∧
      (∀ x ∈ t, vertexDepth x = k.1 + 1 ∨ vertexDepth x = k.1 + 2) ∧
      (∀ x ∈ t, ∀ y ∈ t, x ≠ y → vertexDepth x = vertexDepth y →
        vertexDepth x = k.1 + 1) := by
  rcases Finset.mem_image.mp ht with ⟨j, _, rfl⟩
  have hr7 := ringCount_ge_seven hq k.1
  have hr2 : 2 ≤ ringCount q (k.1 + 1) := Nat.le_trans (by decide) hr7
  have h12 : (Sum.inr ⟨⟨k.1, by omega⟩, cyclicPrev (ringCount_pos hq (k.1 + 1)) j⟩ :
      HyperbolicDiskVertex q N) ≠ Sum.inr ⟨⟨k.1, by omega⟩, j⟩ := by
    intro h
    have hj : cyclicPrev (ringCount_pos hq (k.1 + 1)) j = j :=
      eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2
    exact cyclicPrev_ne_self hr2 j hj
  have h13 : (Sum.inr ⟨⟨k.1, by omega⟩, cyclicPrev (ringCount_pos hq (k.1 + 1)) j⟩ :
      HyperbolicDiskVertex q N) ≠
      Sum.inr ⟨⟨k.1 + 1, by omega⟩,
        ⟨ringChildOffset q (k.1 + 1) j.1, ringChildOffset_lt_end hq k.1 j.2⟩⟩ := by
    intro h
    have hk := congrArg Fin.val (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).1
    dsimp at hk
    omega
  have h23 : (Sum.inr ⟨⟨k.1, by omega⟩, j⟩ : HyperbolicDiskVertex q N) ≠
      Sum.inr ⟨⟨k.1 + 1, by omega⟩,
        ⟨ringChildOffset q (k.1 + 1) j.1, ringChildOffset_lt_end hq k.1 j.2⟩⟩ := by
    intro h
    have hk := congrArg Fin.val (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).1
    dsimp at hk
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [faceWeight_triple h12 h13 h23]
    dsimp [vertexDepth]
    omega
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> dsimp [vertexDepth] <;> omega
  · intro x hx y hy hxy hdep
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      dsimp [vertexDepth] at hdep ⊢
    all_goals first | exact absurd rfl hxy | omega

private lemma mem_upwardStepFaces_depths {q N : ℕ} (hq : 7 ≤ q) (k : Fin (N - 1))
    {t : Finset (HyperbolicDiskVertex q N)}
    (ht : t ∈ upwardStepFaces (N := N) hq k) :
    faceWeight t = 3 * k.1 + 5 ∧
      (∀ x ∈ t, vertexDepth x = k.1 + 1 ∨ vertexDepth x = k.1 + 2) ∧
      (∀ x ∈ t, ∀ y ∈ t, x ≠ y → vertexDepth x = vertexDepth y →
        vertexDepth x = k.1 + 2) := by
  rcases Finset.mem_image.mp ht with ⟨i, _, rfl⟩
  have hr7 := ringCount_ge_seven hq (k.1 + 1)
  have hr2 : 2 ≤ ringCount q (k.1 + 2) := Nat.le_trans (by decide) hr7
  have h12 : (Sum.inr ⟨⟨k.1, by omega⟩,
      ⟨parentIndex q k.1 i.1, parentIndex_lt hq k.1 i.1⟩⟩ : HyperbolicDiskVertex q N) ≠
      Sum.inr ⟨⟨k.1 + 1, by omega⟩, i⟩ := by
    intro h
    have hk := congrArg Fin.val (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).1
    dsimp at hk
    omega
  have h13 : (Sum.inr ⟨⟨k.1, by omega⟩,
      ⟨parentIndex q k.1 i.1, parentIndex_lt hq k.1 i.1⟩⟩ : HyperbolicDiskVertex q N) ≠
      Sum.inr ⟨⟨k.1 + 1, by omega⟩, cyclicNext (ringCount_pos hq (k.1 + 2)) i⟩ := by
    intro h
    have hk := congrArg Fin.val (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).1
    dsimp at hk
    omega
  have h23 : (Sum.inr ⟨⟨k.1 + 1, by omega⟩, i⟩ : HyperbolicDiskVertex q N) ≠
      Sum.inr ⟨⟨k.1 + 1, by omega⟩, cyclicNext (ringCount_pos hq (k.1 + 2)) i⟩ := by
    intro h
    have hi : i = cyclicNext (ringCount_pos hq (k.1 + 2)) i :=
      eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2
    exact cyclicNext_ne_self hr2 i hi.symm
  refine ⟨?_, ?_, ?_⟩
  · rw [faceWeight_triple h12 h13 h23]
    dsimp [vertexDepth]
    omega
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> dsimp [vertexDepth] <;> omega
  · intro x hx y hy hxy hdep
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      dsimp [vertexDepth] at hdep ⊢
    all_goals first | exact absurd rfl hxy | omega

/-- Combinatorial disk boundary-peeling property for `hyperbolicDiskFaces`: every nonempty
subset of faces contains an edge belonging to a unique
face in that subset. -/
theorem hyperbolicDisk_exists_unique_face_edge_of_subset {q N : ℕ} (hq : 7 ≤ q) (hN : 1 ≤ N)
    (S : Finset (Finset (HyperbolicDiskVertex q N)))
    (hS : S ⊆ hyperbolicDiskFaces (N := N) hq hN) (hSne : S.Nonempty) :
    ∃ t ∈ S, ∃ u ∈ t, ∃ v ∈ t, u ≠ v ∧ ∀ t' ∈ S, u ∈ t' → v ∈ t' → t' = t := by
  obtain ⟨t, htS, hmax⟩ := S.exists_max_image faceWeight hSne
  have ht : t ∈ hyperbolicDiskFaces (N := N) hq hN := hS htS
  rw [hyperbolicDiskFaces_def] at ht
  rcases Finset.mem_union.mp ht with htc | hts
  · have hwt_val := (mem_centralDiskFaces_depths hq hN htc).1
    rw [centralDiskFaces_def] at htc
    rcases Finset.mem_image.mp htc with ⟨i, _, rfl⟩
    have hr7 := ringCount_ge_seven hq 0
    have hr2 : 2 ≤ ringCount q 1 := Nat.le_trans (by decide) hr7
    have hr3 : 3 ≤ ringCount q 1 := Nat.le_trans (by decide) hr7
    let u : HyperbolicDiskVertex q N := .inr ⟨⟨0, hN⟩, i⟩
    let v : HyperbolicDiskVertex q N := .inr ⟨⟨0, hN⟩, cyclicNext (ringCount_pos hq 1) i⟩
    have huv : u ≠ v := by
      intro h
      have hi : i = cyclicNext (ringCount_pos hq 1) i :=
        eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2
      exact cyclicNext_ne_self hr2 i hi.symm
    refine ⟨_, htS, u, by simp [u], v, by simp [v], huv, fun t' ht'S hu hv ↦ ?_⟩
    have hle := hmax t' ht'S
    have ht' : t' ∈ hyperbolicDiskFaces (N := N) hq hN := hS ht'S
    rw [hyperbolicDiskFaces_def] at ht'
    rcases Finset.mem_union.mp ht' with ht'c | ht's
    · rw [centralDiskFaces_def] at ht'c
      rcases Finset.mem_image.mp ht'c with ⟨i', _, rfl⟩
      simp only [u, v, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, Sum.inr.injEq,
        Sigma.mk.injEq, heq_eq_eq, true_and, false_or] at hu hv
      have hii' : i = i' := eq_of_pair_mem_cyclic hr3 hu hv
      subst hii'
      rfl
    · rcases Finset.mem_biUnion.mp ht's with ⟨k', _, htk'⟩
      rcases Finset.mem_union.mp htk' with ht'd | ht'u
      · have hw' := (mem_downwardStepFaces_depths hq k' ht'd).1
        omega
      · have hw' := (mem_upwardStepFaces_depths hq k' ht'u).1
        omega
  · rcases Finset.mem_biUnion.mp hts with ⟨k, _, htk⟩
    rcases Finset.mem_union.mp htk with htd | htu
    · have hwt_val := (mem_downwardStepFaces_depths hq k htd).1
      rcases Finset.mem_image.mp htd with ⟨j, _, rfl⟩
      let u : HyperbolicDiskVertex q N := .inr ⟨⟨k.1, by omega⟩, j⟩
      let v : HyperbolicDiskVertex q N := .inr ⟨⟨k.1 + 1, by omega⟩,
        ⟨ringChildOffset q (k.1 + 1) j.1, ringChildOffset_lt_end hq k.1 j.2⟩⟩
      have huv : u ≠ v := by
        intro h
        have hk := congrArg Fin.val (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).1
        dsimp at hk
        omega
      have hdu : vertexDepth u = k.1 + 1 := rfl
      have hdv : vertexDepth v = k.1 + 2 := rfl
      refine ⟨_, htS, u, by simp [u], v, by simp [v], huv, fun t' ht'S hu hv ↦ ?_⟩
      have ht' : t' ∈ hyperbolicDiskFaces (N := N) hq hN := hS ht'S
      rw [hyperbolicDiskFaces_def] at ht'
      rcases Finset.mem_union.mp ht' with ht'c | ht's
      · have hvc := (mem_centralDiskFaces_depths hq hN ht'c).2 v hv
        omega
      · rcases Finset.mem_biUnion.mp ht's with ⟨k', _, htk'⟩
        rcases Finset.mem_union.mp htk' with ht'd | ht'u
        · have hmem' := mem_downwardStepFaces_depths hq k' ht'd
          have hdu' := hmem'.2.1 u hu
          have hdv' := hmem'.2.1 v hv
          have hk_eq : k' = k := Fin.ext (by omega)
          rw [hk_eq] at ht'd
          rcases Finset.mem_image.mp ht'd with ⟨j', _, rfl⟩
          simp only [v, Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq,
            Sigma.mk.injEq, Nat.add_eq_left, one_ne_zero, false_and, false_or, true_and,
            heq_eq_eq, Fin.ext_iff] at hv
          have hj_eq : j = j' := Fin.ext (ringChildOffset_inj hq k.1 j.2 j'.2 hv)
          subst hj_eq
          rfl
        · have hmem' := mem_upwardStepFaces_depths hq k' ht'u
          have hdu' := hmem'.2.1 u hu
          have hdv' := hmem'.2.1 v hv
          have hle := hmax t' ht'S
          omega
    · have hwt_val := (mem_upwardStepFaces_depths hq k htu).1
      rcases Finset.mem_image.mp htu with ⟨i, _, rfl⟩
      have hr7 := ringCount_ge_seven hq (k.1 + 1)
      have hr2 : 2 ≤ ringCount q (k.1 + 2) := Nat.le_trans (by decide) hr7
      have hr3 : 3 ≤ ringCount q (k.1 + 2) := Nat.le_trans (by decide) hr7
      let u : HyperbolicDiskVertex q N := .inr ⟨⟨k.1 + 1, by omega⟩, i⟩
      let v : HyperbolicDiskVertex q N :=
        .inr ⟨⟨k.1 + 1, by omega⟩, cyclicNext (ringCount_pos hq (k.1 + 2)) i⟩
      have huv : u ≠ v := by
        intro h
        have hi : i = cyclicNext (ringCount_pos hq (k.1 + 2)) i :=
          eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2
        exact cyclicNext_ne_self hr2 i hi.symm
      have hdu : vertexDepth u = k.1 + 2 := rfl
      have hdv : vertexDepth v = k.1 + 2 := rfl
      refine ⟨_, htS, u, by simp [u], v, by simp [v], huv, fun t' ht'S hu hv ↦ ?_⟩
      have ht' : t' ∈ hyperbolicDiskFaces (N := N) hq hN := hS ht'S
      rw [hyperbolicDiskFaces_def] at ht'
      rcases Finset.mem_union.mp ht' with ht'c | ht's
      · have huc := (mem_centralDiskFaces_depths hq hN ht'c).2 u hu
        omega
      · rcases Finset.mem_biUnion.mp ht's with ⟨k', _, htk'⟩
        rcases Finset.mem_union.mp htk' with ht'd | ht'u
        · have hmem' := mem_downwardStepFaces_depths hq k' ht'd
          have hsame := hmem'.2.2 u hu v hv huv (by omega)
          have hle := hmax t' ht'S
          omega
        · have hmem' := mem_upwardStepFaces_depths hq k' ht'u
          have hsame := hmem'.2.2 u hu v hv huv (by omega)
          have hk_eq : k' = k := Fin.ext (by omega)
          rw [hk_eq] at ht'u
          rcases Finset.mem_image.mp ht'u with ⟨i', _, rfl⟩
          simp only [u, v, Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq,
            Sigma.mk.injEq, Fin.mk.injEq, true_and, heq_eq_eq] at hu hv
          rcases hu with ⟨hk_abs, _⟩ | hu'
          · omega
          rcases hv with ⟨hk_abs, _⟩ | hv'
          · omega
          have hii' : i = i' := eq_of_pair_mem_cyclic hr3 hu' hv'
          subst hii'
          rfl

/-- Explicit `{3, q}` hyperbolic disk triangulation up to ring depth `N ≥ 1` (`q ≥ 7`). -/
@[expose] def hyperbolicDisk (q N : ℕ) (hq : 7 ≤ q) (hN : 1 ≤ N) :
    TriangulatedDisk (HyperbolicDiskVertex q N) where
  G := hyperbolicDiskGraph hq
  faces := hyperbolicDiskFaces hq hN
  boundaryEdges := hyperbolicDiskBoundary hq hN
  face_card_three _ ht := (hyperbolicDiskFaces_spec hq hN ht).1
  face_isClique _ ht := (hyperbolicDiskFaces_spec hq hN ht).2
  clique_mem_faces := hyperbolicDisk_clique_mem_faces hq hN
  boundary_subset_edges := hyperbolicDiskBoundary_subset hq hN
  connected := hyperbolicDiskGraph_connected hq hN
  euler_eq_one := by
    rw [card_hyperbolicDiskVertex, card_hyperbolicDiskEdges hq hN, card_hyperbolicDiskFaces hq hN]
    have h1 : 1 ≤ diskVertexCount q N := by rw [diskVertexCount_def]; omega
    have h2 : ringCount q N ≤ diskVertexCount q N := by
      rw [diskVertexCount_def]
      have hmem : N ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hN, le_rfl⟩
      have hle := Finset.single_le_sum (f := fun n ↦ ringCount q n) (fun _ _ ↦ Nat.zero_le _) hmem
      omega
    omega
  edge_face_incidence := hyperbolicDisk_edge_face_incidence hq hN
  exists_unique_face_edge_of_subset := hyperbolicDisk_exists_unique_face_edge_of_subset hq hN

/-- Concrete verification at $\{3, 7\}$ up to ring 5:
$V = 617$, $b = 385$, $E = 1463$, $F = 847$. -/
theorem hyperbolicDisk_q7_ring5_counts :
    Fintype.card (HyperbolicDiskVertex 7 5) = 617 ∧
      (hyperbolicDisk 7 5 (Nat.le_refl 7)
        (Nat.succ_le_succ (Nat.zero_le 4))).boundaryEdges.card = 385 ∧
      (hyperbolicDiskGraph (N := 5) (Nat.le_refl 7)).edgeFinset.card = 1463 ∧
      (hyperbolicDisk 7 5 (Nat.le_refl 7)
        (Nat.succ_le_succ (Nat.zero_le 4))).faces.card = 847 := by
  have hr1 : ringCount 7 1 = 7 := ringCount_one 7
  have hr2 : ringCount 7 2 = 21 := by rw [ringCount_two]
  have hr3 : ringCount 7 3 = 56 := by rw [ringCount_succ_three, hr2, hr1]
  have hr4 : ringCount 7 4 = 147 := by rw [ringCount_succ_three, hr3, hr2]
  have hr5 : ringCount 7 5 = 385 := by rw [ringCount_succ_three, hr4, hr3]
  have hV : Fintype.card (HyperbolicDiskVertex 7 5) = 617 := by
    rw [card_hyperbolicDiskVertex, diskVertexCount_def]
    have hIcc : Finset.Icc 1 5 = ({1, 2, 3, 4, 5} : Finset ℕ) := by decide
    rw [hIcc]
    simp [hr1, hr2, hr3, hr4, hr5]
  have hb : (hyperbolicDisk 7 5 (Nat.le_refl 7)
      (Nat.succ_le_succ (Nat.zero_le 4))).boundaryEdges.card = 385 := by
    change (hyperbolicDiskBoundary (N := 5) (Nat.le_refl 7)
      (Nat.succ_le_succ (Nat.zero_le 4))).card = 385
    rw [card_hyperbolicDiskBoundary, hr5]
  have hE : (hyperbolicDiskGraph (N := 5) (Nat.le_refl 7)).edgeFinset.card = 1463 := by
    have h := (hyperbolicDisk 7 5 (Nat.le_refl 7)
      (Nat.succ_le_succ (Nat.zero_le 4))).edge_count_eq
    change (hyperbolicDiskGraph (N := 5) (Nat.le_refl 7)).edgeFinset.card =
      3 * Fintype.card (HyperbolicDiskVertex 7 5) - 3 -
        (hyperbolicDisk 7 5 (Nat.le_refl 7)
          (Nat.succ_le_succ (Nat.zero_le 4))).boundaryEdges.card at h
    omega
  have hF := (hyperbolicDisk 7 5 (Nat.le_refl 7)
    (Nat.succ_le_succ (Nat.zero_le 4))).face_count_eq
  omega

private lemma hyperbolicDisk_counts_eq {q N V b : ℕ} (hq : 7 ≤ q) (hN : 1 ≤ N)
    (hV : diskVertexCount q N = V) (hb : ringCount q N = b) :
    Fintype.card (HyperbolicDiskVertex q N) = V ∧
      (hyperbolicDisk q N hq hN).boundaryEdges.card = b ∧
      (hyperbolicDiskGraph (N := N) hq).edgeFinset.card = 3 * V - 3 - b ∧
      (hyperbolicDisk q N hq hN).faces.card = 2 * V - 2 - b := by
  have hVcard : Fintype.card (HyperbolicDiskVertex q N) = V := by
    rw [card_hyperbolicDiskVertex, hV]
  have hbcard : (hyperbolicDisk q N hq hN).boundaryEdges.card = b := by
    change (hyperbolicDiskBoundary hq hN).card = b
    rw [card_hyperbolicDiskBoundary, hb]
  have hE := (hyperbolicDisk q N hq hN).edge_count_eq
  change (hyperbolicDiskGraph (N := N) hq).edgeFinset.card =
    3 * Fintype.card (HyperbolicDiskVertex q N) - 3 -
      (hyperbolicDisk q N hq hN).boundaryEdges.card at hE
  have hF := (hyperbolicDisk q N hq hN).face_count_eq
  change (hyperbolicDisk q N hq hN).faces.card =
    2 * Fintype.card (HyperbolicDiskVertex q N) - 2 -
      (hyperbolicDisk q N hq hN).boundaryEdges.card at hF
  refine ⟨hVcard, hbcard, ?_, ?_⟩ <;> omega

/-- Concrete verification for Table 2 row 2: $\{3, 8\}$ up to ring 5
has $V = 2281$, $b = 1672$, $E = 5168$, $F = 2888$. -/
theorem hyperbolicDisk_q8_ring5_counts :
    Fintype.card (HyperbolicDiskVertex 8 5) = 2281 ∧
      (hyperbolicDisk 8 5 (by decide) (by decide)).boundaryEdges.card = 1672 ∧
      (hyperbolicDiskGraph (N := 5) (by decide : 7 ≤ 8)).edgeFinset.card = 5168 ∧
      (hyperbolicDisk 8 5 (by decide) (by decide)).faces.card = 2888 := by
  have hr1 : ringCount 8 1 = 8 := ringCount_one 8
  have hr2 : ringCount 8 2 = 32 := by rw [ringCount_two]
  have hr3 : ringCount 8 3 = 120 := by rw [ringCount_succ_three, hr2, hr1]
  have hr4 : ringCount 8 4 = 448 := by rw [ringCount_succ_three, hr3, hr2]
  have hr5 : ringCount 8 5 = 1672 := by rw [ringCount_succ_three, hr4, hr3]
  have hV : diskVertexCount 8 5 = 2281 := by
    rw [diskVertexCount_def, show Finset.Icc 1 5 = ({1, 2, 3, 4, 5} : Finset ℕ) by decide]
    simp [hr1, hr2, hr3, hr4, hr5]
  exact hyperbolicDisk_counts_eq (by decide) (by decide) hV hr5

/-- Concrete verification for Table 2 row 3: $\{3, 9\}$ up to ring 4
has $V = 1306$, $b = 1035$, $E = 2880$, $F = 1575$. -/
theorem hyperbolicDisk_q9_ring4_counts :
    Fintype.card (HyperbolicDiskVertex 9 4) = 1306 ∧
      (hyperbolicDisk 9 4 (by decide) (by decide)).boundaryEdges.card = 1035 ∧
      (hyperbolicDiskGraph (N := 4) (by decide : 7 ≤ 9)).edgeFinset.card = 2880 ∧
      (hyperbolicDisk 9 4 (by decide) (by decide)).faces.card = 1575 := by
  have hr1 : ringCount 9 1 = 9 := ringCount_one 9
  have hr2 : ringCount 9 2 = 45 := by rw [ringCount_two]
  have hr3 : ringCount 9 3 = 216 := by rw [ringCount_succ_three, hr2, hr1]
  have hr4 : ringCount 9 4 = 1035 := by rw [ringCount_succ_three, hr3, hr2]
  have hV : diskVertexCount 9 4 = 1306 := by
    rw [diskVertexCount_def, show Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) by decide]
    simp [hr1, hr2, hr3, hr4]
  exact hyperbolicDisk_counts_eq (by decide) (by decide) hV hr4

/-- Concrete verification for Table 2 row 4: $\{3, 12\}$ up to ring 4
has $V = 6817$, $b = 5952$, $E = 14496$, $F = 7680$. -/
theorem hyperbolicDisk_q12_ring4_counts :
    Fintype.card (HyperbolicDiskVertex 12 4) = 6817 ∧
      (hyperbolicDisk 12 4 (by decide) (by decide)).boundaryEdges.card = 5952 ∧
      (hyperbolicDiskGraph (N := 4) (by decide : 7 ≤ 12)).edgeFinset.card = 14496 ∧
      (hyperbolicDisk 12 4 (by decide) (by decide)).faces.card = 7680 := by
  have hr1 : ringCount 12 1 = 12 := ringCount_one 12
  have hr2 : ringCount 12 2 = 96 := by rw [ringCount_two]
  have hr3 : ringCount 12 3 = 756 := by rw [ringCount_succ_three, hr2, hr1]
  have hr4 : ringCount 12 4 = 5952 := by rw [ringCount_succ_three, hr3, hr2]
  have hV : diskVertexCount 12 4 = 6817 := by
    rw [diskVertexCount_def, show Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) by decide]
    simp [hr1, hr2, hr3, hr4]
  exact hyperbolicDisk_counts_eq (by decide) (by decide) hV hr4

/-- Concrete verification for Table 2 row 5: $\{3, 16\}$ up to ring 3
has $V = 2497$, $b = 2288$, $E = 5200$, $F = 2704$. -/
theorem hyperbolicDisk_q16_ring3_counts :
    Fintype.card (HyperbolicDiskVertex 16 3) = 2497 ∧
      (hyperbolicDisk 16 3 (by decide) (by decide)).boundaryEdges.card = 2288 ∧
      (hyperbolicDiskGraph (N := 3) (by decide : 7 ≤ 16)).edgeFinset.card = 5200 ∧
      (hyperbolicDisk 16 3 (by decide) (by decide)).faces.card = 2704 := by
  have hr1 : ringCount 16 1 = 16 := ringCount_one 16
  have hr2 : ringCount 16 2 = 192 := by rw [ringCount_two]
  have hr3 : ringCount 16 3 = 2288 := by rw [ringCount_succ_three, hr2, hr1]
  have hV : diskVertexCount 16 3 = 2497 := by
    rw [diskVertexCount_def, show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide]
    simp [hr1, hr2, hr3]
  exact hyperbolicDisk_counts_eq (by decide) (by decide) hV hr3

/-- Concrete verification for Table 2 row 6: $\{3, 20\}$ up to ring 3
has $V = 5441$, $b = 5100$, $E = 11220$, $F = 5780$. -/
theorem hyperbolicDisk_q20_ring3_counts :
    Fintype.card (HyperbolicDiskVertex 20 3) = 5441 ∧
      (hyperbolicDisk 20 3 (by decide) (by decide)).boundaryEdges.card = 5100 ∧
      (hyperbolicDiskGraph (N := 3) (by decide : 7 ≤ 20)).edgeFinset.card = 11220 ∧
      (hyperbolicDisk 20 3 (by decide) (by decide)).faces.card = 5780 := by
  have hr1 : ringCount 20 1 = 20 := ringCount_one 20
  have hr2 : ringCount 20 2 = 320 := by rw [ringCount_two]
  have hr3 : ringCount 20 3 = 5100 := by rw [ringCount_succ_three, hr2, hr1]
  have hV : diskVertexCount 20 3 = 5441 := by
    rw [diskVertexCount_def, show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide]
    simp [hr1, hr2, hr3]
  exact hyperbolicDisk_counts_eq (by decide) (by decide) hV hr3

/-- Certified 4-decimal enclosures for $b / V$ and $1 - 1 / \lambda(q)$ across all six rows
of Table 2: $(7, 5)$, $(8, 5)$, $(9, 4)$, $(12, 4)$, $(16, 3)$, and
$(20, 3)$. -/
theorem table_boundary_enclosures :
    (62395 / 100000 <
        ((hyperbolicDisk 7 5 (by decide) (by decide)).boundaryEdges.card : ℝ) /
          (Fintype.card (HyperbolicDiskVertex 7 5) : ℝ) ∧
      ((hyperbolicDisk 7 5 (by decide) (by decide)).boundaryEdges.card : ℝ) /
          (Fintype.card (HyperbolicDiskVertex 7 5) : ℝ) < 62405 / 100000 ∧
      61795 / 100000 < 1 - 1 / growthRate 7 ∧ 1 - 1 / growthRate 7 < 61805 / 100000) ∧
    (73295 / 100000 <
        ((hyperbolicDisk 8 5 (by decide) (by decide)).boundaryEdges.card : ℝ) /
          (Fintype.card (HyperbolicDiskVertex 8 5) : ℝ) ∧
      ((hyperbolicDisk 8 5 (by decide) (by decide)).boundaryEdges.card : ℝ) /
          (Fintype.card (HyperbolicDiskVertex 8 5) : ℝ) < 73305 / 100000 ∧
      73205 / 100000 < 1 - 1 / growthRate 8 ∧ 1 - 1 / growthRate 8 < 73215 / 100000) ∧
    (79245 / 100000 <
        ((hyperbolicDisk 9 4 (by decide) (by decide)).boundaryEdges.card : ℝ) /
          (Fintype.card (HyperbolicDiskVertex 9 4) : ℝ) ∧
      ((hyperbolicDisk 9 4 (by decide) (by decide)).boundaryEdges.card : ℝ) /
          (Fintype.card (HyperbolicDiskVertex 9 4) : ℝ) < 79255 / 100000 ∧
      79125 / 100000 < 1 - 1 / growthRate 9 ∧ 1 - 1 / growthRate 9 < 79135 / 100000) ∧
    (87305 / 100000 <
        ((hyperbolicDisk 12 4 (by decide) (by decide)).boundaryEdges.card : ℝ) /
          (Fintype.card (HyperbolicDiskVertex 12 4) : ℝ) ∧
      ((hyperbolicDisk 12 4 (by decide) (by decide)).boundaryEdges.card : ℝ) /
          (Fintype.card (HyperbolicDiskVertex 12 4) : ℝ) < 87315 / 100000 ∧
      87295 / 100000 < 1 - 1 / growthRate 12 ∧ 1 - 1 / growthRate 12 < 87305 / 100000) ∧
    (91625 / 100000 <
        ((hyperbolicDisk 16 3 (by decide) (by decide)).boundaryEdges.card : ℝ) /
          (Fintype.card (HyperbolicDiskVertex 16 3) : ℝ) ∧
      ((hyperbolicDisk 16 3 (by decide) (by decide)).boundaryEdges.card : ℝ) /
          (Fintype.card (HyperbolicDiskVertex 16 3) : ℝ) < 91635 / 100000 ∧
      91605 / 100000 < 1 - 1 / growthRate 16 ∧ 1 - 1 / growthRate 16 < 91615 / 100000) ∧
    (93725 / 100000 <
        ((hyperbolicDisk 20 3 (by decide) (by decide)).boundaryEdges.card : ℝ) /
          (Fintype.card (HyperbolicDiskVertex 20 3) : ℝ) ∧
      ((hyperbolicDisk 20 3 (by decide) (by decide)).boundaryEdges.card : ℝ) /
          (Fintype.card (HyperbolicDiskVertex 20 3) : ℝ) < 93735 / 100000 ∧
      93725 / 100000 < 1 - 1 / growthRate 20 ∧ 1 - 1 / growthRate 20 < 93735 / 100000) := by
  have c7 := hyperbolicDisk_q7_ring5_counts
  have c8 := hyperbolicDisk_q8_ring5_counts
  have c9 := hyperbolicDisk_q9_ring4_counts
  have c12 := hyperbolicDisk_q12_ring4_counts
  have c16 := hyperbolicDisk_q16_ring3_counts
  have c20 := hyperbolicDisk_q20_ring3_counts
  refine ⟨⟨?_, ?_, one_sub_inv_growthRate_seven_bounds.1, one_sub_inv_growthRate_seven_bounds.2⟩,
    ⟨?_, ?_, one_sub_inv_growthRate_eight_bounds.1, one_sub_inv_growthRate_eight_bounds.2⟩,
    ⟨?_, ?_, one_sub_inv_growthRate_nine_bounds.1, one_sub_inv_growthRate_nine_bounds.2⟩,
    ⟨?_, ?_, one_sub_inv_growthRate_twelve_bounds.1, one_sub_inv_growthRate_twelve_bounds.2⟩,
    ⟨?_, ?_, one_sub_inv_growthRate_sixteen_bounds.1, one_sub_inv_growthRate_sixteen_bounds.2⟩,
    ⟨?_, ?_, one_sub_inv_growthRate_twenty_bounds.1, one_sub_inv_growthRate_twenty_bounds.2⟩⟩
  all_goals
    try rw [c7.1, c7.2.1]
    try rw [c8.1, c8.2.1]
    try rw [c9.1, c9.2.1]
    try rw [c12.1, c12.2.1]
    try rw [c16.1, c16.2.1]
    try rw [c20.1, c20.2.1]
    norm_num

end Papers.arxiv_2609_30347
