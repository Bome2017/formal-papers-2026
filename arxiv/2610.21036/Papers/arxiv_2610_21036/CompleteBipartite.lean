module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangxu Kong, "Linear bounds for
   rich-neighbor edge-colorings", arXiv:2610.21036, https://arxiv.org/abs/2610.21036. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21036.Defs
public import PaperLib.Combinatorics.ExtremalGraphTheory.ZarankiewiczBound
public import Mathlib.Data.Real.Basic

import PaperLib.Combinatorics.EdgeColoring.KernelListColoring
import PaperLib.Combinatorics.SimpleGraph.Degeneracy
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith

/-!
# Complete Bipartite Graphs and the Extremal Rich-Neighbor Function for `arXiv:2610.21036`

Formalization of the quadratic strong-chromatic greedy bound, Theorem `a-main-bipartite`, and the
extremal rich-neighbor chromatic index `R(Δ)` with its `2Δ - 1` lower bound and linear slope
obstruction `c ≥ 2` from Sections 1 and 3 of Jiangxu Kong, "Linear bounds for rich-neighbor
edge-colorings" (`arXiv:2610.21036`), under standard Lean axioms:

1. **Quadratic greedy bound**: `strongChromaticIndex_le_two_mul_sq_sub_two_mul_add_one` and
   `richNeighborChromaticIndex_le_two_mul_sq_sub_two_mul_add_one` (`\scind(G) ≤ 2Δ^2 - 2Δ + 1`).
2. **Theorem `a-main-bipartite`**: `richNeighborChromaticIndex_completeBipartiteGraph_fin` and
   `richNeighborChromaticIndex_completeBipartiteGraph` ($\rn(K_{m,n}) = m + n - 1$, except
   $\rn(K_{2,2}) = 4$).
3. **Extremal function $R(\Delta)$ and linear slope lower bound (`\eqref{a-extremal-range}`)**:
   `extremalRichNeighborIndex`, `bddAbove_extremalRichNeighborSet`,
   `two_mul_sub_one_le_extremalRichNeighborIndex`,
   `two_le_of_forall_richNeighborChromaticIndex_le_mul_maxDegree_add`, and
   `two_le_of_forall_richNeighborChromaticIndex_le_mul_chromaticIndex_add`.
-/

public section

namespace Papers.arxiv_2610_21036

open Set

/-! ### 1. Quadratic Greedy Bound on the Square of the Line Graph -/

section QuadraticBound

private lemma eq_or_adj_or_two_step_of_edist_le_two {V : Type*} {G : SimpleGraph V} {u v : V}
    (h : G.edist u v ≤ 2) :
    u = v ∨ G.Adj u v ∨ ∃ w : V, G.Adj u w ∧ G.Adj w v := by
  have hne : G.edist u v ≠ ⊤ := ne_top_of_le_ne_top (by simp) h
  obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top hne
  have hlen : p.length ≤ 2 := by
    have hcoe : (p.length : ℕ∞) ≤ 2 := hp.symm ▸ h
    exact Nat.cast_le.mp hcoe
  cases p with
  | nil => exact Or.inl rfl
  | cons h₁ q =>
    cases q with
    | nil => exact Or.inr (Or.inl h₁)
    | cons h₂ r =>
      cases r with
      | nil => exact Or.inr (Or.inr ⟨_, h₁, h₂⟩)
      | cons _ _ =>
        simp only [SimpleGraph.Walk.length_cons] at hlen
        omega

private lemma mem_neighborFinset_sdiff_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v w : V} [Fintype (G.neighborSet u)] :
    w ∈ G.neighborFinset u \ {v} ↔ G.Adj u w ∧ w ≠ v := by
  simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]

private lemma card_neighborFinset_sdiff_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hΔ : ∀ x : V, G.degree x ≤ Δ)
    {u v : V} (huv : G.Adj u v) :
    (G.neighborFinset u \ {v}).card ≤ Δ - 1 := by
  have hv : v ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u v).mpr huv
  rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hv), Finset.card_singleton,
    SimpleGraph.card_neighborFinset_eq_degree]
  have hdu := hΔ u
  omega

private lemma degree_lineGraph_graphPower_two_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel (G.lineGraph.graphPower 2).Adj]
    {Δ : ℕ} (hΔ : ∀ v : V, G.degree v ≤ Δ) (e : G.edgeSet) :
    (G.lineGraph.graphPower 2).degree e ≤ 2 * Δ ^ 2 - 2 * Δ := by
  let _ : DecidableEq V := Classical.decEq V
  rcases e with ⟨s, hs⟩
  induction s using Sym2.inductionOn with
  | hf u v =>
    have huv : G.Adj u v := (G.mem_edgeSet).mp hs
    let Au : Finset (Sym2 V) := (G.neighborFinset u \ {v}).image (fun w ↦ s(u, w))
    let Av : Finset (Sym2 V) := (G.neighborFinset v \ {u}).image (fun w ↦ s(v, w))
    let Bu : Finset (Sym2 V) := (G.neighborFinset u \ {v}).biUnion fun y ↦
      (G.neighborFinset y \ {u}).image (fun z ↦ s(y, z))
    let Bv : Finset (Sym2 V) := (G.neighborFinset v \ {u}).biUnion fun y ↦
      (G.neighborFinset y \ {v}).image (fun z ↦ s(y, z))
    have hsub :
        ((G.lineGraph.graphPower 2).neighborFinset ⟨s(u, v), hs⟩).image Subtype.val ⊆
          Au ∪ Av ∪ Bu ∪ Bv := by
      intro s' hs'
      rw [Finset.mem_image] at hs'
      obtain ⟨f, hf, rfl⟩ := hs'
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.graphPower_adj] at hf
      rcases hf with ⟨hef, hed⟩
      have hadj_or : ∀ g : G.edgeSet, G.lineGraph.Adj ⟨s(u, v), hs⟩ g →
          g.1 ∈ Au ∪ Av := by
        intro g hg
        obtain ⟨hne, x, hxe, hxg⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hg
        have hxuv : x = u ∨ x = v := by simpa using hxe
        rcases hxuv with rfl | rfl
        · obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hxg
          have hadjw : G.Adj x w := by
            have := g.2
            rw [hw, SimpleGraph.mem_edgeSet] at this
            exact this
          have hne_w : w ≠ v := by
            intro heqw
            apply hne
            apply Subtype.ext
            rw [hw, heqw]
          exact Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨w, mem_neighborFinset_sdiff_iff.mpr ⟨hadjw, hne_w⟩, hw.symm⟩)
        · obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hxg
          have hadjw : G.Adj x w := by
            have := g.2
            rw [hw, SimpleGraph.mem_edgeSet] at this
            exact this
          have hne_w : w ≠ u := by
            intro heqw
            apply hne
            apply Subtype.ext
            dsimp
            rw [hw, heqw, Sym2.eq_swap]
          exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨w, mem_neighborFinset_sdiff_iff.mpr ⟨hadjw, hne_w⟩, hw.symm⟩)
      rcases eq_or_adj_or_two_step_of_edist_le_two hed with rfl | h1 | ⟨g, heg, hgf⟩
      · exact (hef rfl).elim
      · have hm := hadj_or f h1
        exact Finset.mem_union_left _ (Finset.mem_union_left _ hm)
      · obtain ⟨hneg, x, hxe, hxg⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp heg
        obtain ⟨hngf, z, hzg, hzf⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hgf
        have hxuv : x = u ∨ x = v := by simpa using hxe
        rcases hxuv with rfl | rfl
        · obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.mp hxg
          have hadjy : G.Adj x y := by
            have := g.2
            rw [hy, SimpleGraph.mem_edgeSet] at this
            exact this
          have hy_ne : y ≠ v := by
            intro heqy
            apply hneg
            apply Subtype.ext
            rw [hy, heqy]
          have hz_xy : z = x ∨ z = y := by simpa [hy] using hzg
          rcases hz_xy with rfl | rfl
          · obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hzf
            have hadjw : G.Adj z w := by
              have := f.2
              rw [hw, SimpleGraph.mem_edgeSet] at this
              exact this
            have hw_ne : w ≠ v := by
              intro heqw
              apply hef
              apply Subtype.ext
              rw [hw, heqw]
            refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
            exact Finset.mem_image.mpr
              ⟨w, mem_neighborFinset_sdiff_iff.mpr ⟨hadjw, hw_ne⟩, hw.symm⟩
          · obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hzf
            have hadjw : G.Adj z w := by
              have := f.2
              rw [hw, SimpleGraph.mem_edgeSet] at this
              exact this
            have hw_ne : w ≠ x := by
              intro heqw
              apply hngf
              apply Subtype.ext
              rw [hy, hw, heqw, Sym2.eq_swap]
            refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
            exact Finset.mem_biUnion.mpr ⟨z, mem_neighborFinset_sdiff_iff.mpr ⟨hadjy, hy_ne⟩,
              Finset.mem_image.mpr ⟨w, mem_neighborFinset_sdiff_iff.mpr ⟨hadjw, hw_ne⟩, hw.symm⟩⟩
        · obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.mp hxg
          have hadjy : G.Adj x y := by
            have := g.2
            rw [hy, SimpleGraph.mem_edgeSet] at this
            exact this
          have hy_ne : y ≠ u := by
            intro heqy
            apply hneg
            apply Subtype.ext
            dsimp
            rw [hy, heqy, Sym2.eq_swap]
          have hz_xy : z = x ∨ z = y := by simpa [hy] using hzg
          rcases hz_xy with rfl | rfl
          · obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hzf
            have hadjw : G.Adj z w := by
              have := f.2
              rw [hw, SimpleGraph.mem_edgeSet] at this
              exact this
            have hw_ne : w ≠ u := by
              intro heqw
              apply hef
              apply Subtype.ext
              dsimp
              rw [hw, heqw, Sym2.eq_swap]
            refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
            exact Finset.mem_image.mpr
              ⟨w, mem_neighborFinset_sdiff_iff.mpr ⟨hadjw, hw_ne⟩, hw.symm⟩
          · obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hzf
            have hadjw : G.Adj z w := by
              have := f.2
              rw [hw, SimpleGraph.mem_edgeSet] at this
              exact this
            have hw_ne : w ≠ x := by
              intro heqw
              apply hngf
              apply Subtype.ext
              rw [hy, hw, heqw, Sym2.eq_swap]
            refine Finset.mem_union_right _ ?_
            exact Finset.mem_biUnion.mpr ⟨z, mem_neighborFinset_sdiff_iff.mpr ⟨hadjy, hy_ne⟩,
              Finset.mem_image.mpr ⟨w, mem_neighborFinset_sdiff_iff.mpr ⟨hadjw, hw_ne⟩, hw.symm⟩⟩
    have hAu : Au.card ≤ Δ - 1 :=
      Finset.card_image_le.trans (card_neighborFinset_sdiff_le hΔ huv)
    have hAv : Av.card ≤ Δ - 1 :=
      Finset.card_image_le.trans (card_neighborFinset_sdiff_le hΔ huv.symm)
    have hBu : Bu.card ≤ (Δ - 1) * (Δ - 1) := by
      calc Bu.card
          ≤ ∑ y ∈ G.neighborFinset u \ {v},
              ((G.neighborFinset y \ {u}).image (fun z ↦ s(y, z))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ G.neighborFinset u \ {v}, (Δ - 1) := by
            refine Finset.sum_le_sum fun y hy ↦ Finset.card_image_le.trans ?_
            exact card_neighborFinset_sdiff_le hΔ (mem_neighborFinset_sdiff_iff.mp hy).1.symm
        _ = (G.neighborFinset u \ {v}).card * (Δ - 1) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (Δ - 1) * (Δ - 1) :=
            Nat.mul_le_mul_right _ (card_neighborFinset_sdiff_le hΔ huv)
    have hBv : Bv.card ≤ (Δ - 1) * (Δ - 1) := by
      calc Bv.card
          ≤ ∑ y ∈ G.neighborFinset v \ {u},
              ((G.neighborFinset y \ {v}).image (fun z ↦ s(y, z))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ G.neighborFinset v \ {u}, (Δ - 1) := by
            refine Finset.sum_le_sum fun y hy ↦ Finset.card_image_le.trans ?_
            exact card_neighborFinset_sdiff_le hΔ (mem_neighborFinset_sdiff_iff.mp hy).1.symm
        _ = (G.neighborFinset v \ {u}).card * (Δ - 1) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (Δ - 1) * (Δ - 1) :=
            Nat.mul_le_mul_right _ (card_neighborFinset_sdiff_le hΔ huv.symm)
    have hcard :
        (G.lineGraph.graphPower 2).degree ⟨s(u, v), hs⟩ ≤
          Au.card + Av.card + Bu.card + Bv.card := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree,
        ← Finset.card_image_of_injective
          ((G.lineGraph.graphPower 2).neighborFinset ⟨s(u, v), hs⟩) Subtype.val_injective]
      exact (Finset.card_le_card hsub).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
    have harith : 2 * (Δ - 1) + 2 * ((Δ - 1) * (Δ - 1)) = 2 * Δ ^ 2 - 2 * Δ := by
      cases Δ with
      | zero => simp
      | succ k =>
        have hsq : 2 * (k + 1) ^ 2 = 2 * (k + 1) + (2 * k + 2 * (k * k)) := by ring
        simp only [Nat.add_sub_cancel]
        omega
    omega

/-- Greedy strong edge-coloring bound in terms of an explicit degree cap `Δ`:
`\scind(G) ≤ 2 * Δ^2 - 2 * Δ + 1`. -/
theorem strongChromaticIndex_le_two_mul_sq_sub_two_mul_add_one_of_forall_card_le {V : Type*}
    [Finite V] (G : SimpleGraph V) {Δ : ℕ} (hΔ : ∀ v : V, Nat.card (G.neighborSet v) ≤ Δ) :
    G.strongChromaticIndex ≤ ((2 * Δ ^ 2 - 2 * Δ + 1 : ℕ) : ℕ∞) := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have hdeg : ∀ v : V, G.degree v ≤ Δ := fun v ↦ by
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
    exact hΔ v
  have hpow : (G.lineGraph.graphPower 2).maxDegree ≤ 2 * Δ ^ 2 - 2 * Δ :=
    (G.lineGraph.graphPower 2).maxDegree_le_of_forall_degree_le _
      (degree_lineGraph_graphPower_two_le G hdeg)
  rw [SimpleGraph.strongChromaticIndex_def]
  refine (SimpleGraph.chromaticNumber_le_degeneracy_add_one _).trans ?_
  norm_cast
  exact Nat.add_le_add_right ((SimpleGraph.degeneracy_le_maxDegree _).trans hpow) 1

/-- Greedy strong edge-coloring bound:
`\scind(G) ≤ 2 * G.maxDegree^2 - 2 * G.maxDegree + 1`. -/
theorem strongChromaticIndex_le_two_mul_sq_sub_two_mul_add_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.strongChromaticIndex ≤ ((2 * G.maxDegree ^ 2 - 2 * G.maxDegree + 1 : ℕ) : ℕ∞) :=
  strongChromaticIndex_le_two_mul_sq_sub_two_mul_add_one_of_forall_card_le G fun v ↦ by
    rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
    exact G.degree_le_maxDegree v

/-- Quadratic upper bound on `rn(G)` via `rn(G) ≤ \scind(G) ≤ 2 * Δ^2 - 2 * Δ + 1`. -/
theorem richNeighborChromaticIndex_le_two_mul_sq_sub_two_mul_add_one_of_forall_card_le
    {V : Type*} [Finite V] (G : SimpleGraph V) {Δ : ℕ}
    (hΔ : ∀ v : V, Nat.card (G.neighborSet v) ≤ Δ) :
    G.richNeighborChromaticIndex ≤ ((2 * Δ ^ 2 - 2 * Δ + 1 : ℕ) : ℕ∞) :=
  G.richNeighborChromaticIndex_le_strongChromaticIndex.trans
    (strongChromaticIndex_le_two_mul_sq_sub_two_mul_add_one_of_forall_card_le G hΔ)

/-- Quadratic upper bound on `rn(G)` in terms of `G.maxDegree`. -/
theorem richNeighborChromaticIndex_le_two_mul_sq_sub_two_mul_add_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.richNeighborChromaticIndex ≤ ((2 * G.maxDegree ^ 2 - 2 * G.maxDegree + 1 : ℕ) : ℕ∞) :=
  G.richNeighborChromaticIndex_le_strongChromaticIndex.trans
    (strongChromaticIndex_le_two_mul_sq_sub_two_mul_add_one G)

end QuadraticBound

/-! ### 2. Complete Bipartite Graphs and Theorem `a-main-bipartite` -/

section CompleteBipartite

/-- Degree of a left-part vertex in `completeBipartiteGraph (Fin m) (Fin n)`. -/
theorem completeBipartiteGraph_degree_inl {m n : ℕ} (i : Fin m)
    [Fintype ((completeBipartiteGraph (Fin m) (Fin n)).neighborSet (Sum.inl i))] :
    (completeBipartiteGraph (Fin m) (Fin n)).degree (Sum.inl i) = n := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
  have hbij :
      Fin n ≃ ((completeBipartiteGraph (Fin m) (Fin n)).neighborSet (Sum.inl i)) :=
    { toFun := fun j ↦ ⟨Sum.inr j, by simp⟩
      invFun := fun x ↦ match x with
        | ⟨Sum.inr j, _⟩ => j
        | ⟨Sum.inl _, hx⟩ => absurd hx (by simp)
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨x, hx⟩ ↦ by cases x <;> simp at hx ⊢ }
  rw [← Nat.card_congr hbij, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Degree of a right-part vertex in `completeBipartiteGraph (Fin m) (Fin n)`. -/
theorem completeBipartiteGraph_degree_inr {m n : ℕ} (j : Fin n)
    [Fintype ((completeBipartiteGraph (Fin m) (Fin n)).neighborSet (Sum.inr j))] :
    (completeBipartiteGraph (Fin m) (Fin n)).degree (Sum.inr j) = m := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
  have hbij :
      Fin m ≃ ((completeBipartiteGraph (Fin m) (Fin n)).neighborSet (Sum.inr j)) :=
    { toFun := fun i ↦ ⟨Sum.inl i, by simp⟩
      invFun := fun x ↦ match x with
        | ⟨Sum.inl i, _⟩ => i
        | ⟨Sum.inr _, hx⟩ => absurd hx (by simp)
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨x, hx⟩ ↦ by cases x <;> simp at hx ⊢ }
  rw [← Nat.card_congr hbij, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Maximum degree of `completeBipartiteGraph (Fin m) (Fin n)` when `1 ≤ m` and `1 ≤ n`. -/
theorem completeBipartiteGraph_maxDegree {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj] :
    (completeBipartiteGraph (Fin m) (Fin n)).maxDegree = max m n := by
  apply le_antisymm
  · refine (completeBipartiteGraph (Fin m) (Fin n)).maxDegree_le_of_forall_degree_le _ fun v ↦ ?_
    cases v with
    | inl i =>
      rw [completeBipartiteGraph_degree_inl]
      exact le_max_right m n
    | inr j =>
      rw [completeBipartiteGraph_degree_inr]
      exact le_max_left m n
  · refine max_le ?_ ?_
    · exact (completeBipartiteGraph_degree_inr (m := m) (n := n) ⟨0, hn⟩).symm.trans_le
        ((completeBipartiteGraph (Fin m) (Fin n)).degree_le_maxDegree _)
    · exact (completeBipartiteGraph_degree_inl (m := m) (n := n) ⟨0, hm⟩).symm.trans_le
        ((completeBipartiteGraph (Fin m) (Fin n)).degree_le_maxDegree _)

/-- Chromatic index of `K_{m, n}` (`1 ≤ m`, `1 ≤ n`) by König's line-coloring theorem. -/
theorem chromaticNumber_lineGraph_completeBipartiteGraph_fin {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (completeBipartiteGraph (Fin m) (Fin n)).lineGraph.chromaticNumber = max m n := by
  classical
  have hbip := SimpleGraph.IsBipartite.completeBipartiteGraph (Fin m) (Fin n)
  rw [hbip.chromaticNumber_lineGraph_eq_maxDegree, completeBipartiteGraph_maxDegree hm hn]

private lemma exists_properEdgeColoring_completeBipartiteGraph_fin {m k : ℕ} (hm : m ≤ k) :
    ∃ c : (completeBipartiteGraph (Fin m) (Fin k)).EdgeLabeling (Fin k),
      (completeBipartiteGraph (Fin m) (Fin k)).IsProperEdgeColoring c := by
  classical
  by_cases hm0 : m = 0
  · subst hm0
    have : IsEmpty (completeBipartiteGraph (Fin 0) (Fin k)).edgeSet := by
      refine ⟨fun ⟨s, hs⟩ ↦ ?_⟩
      induction s using Sym2.inductionOn with | hf u v =>
      rcases u with i | j <;> rcases v with i' | j'
      · exact i.elim0
      · exact i.elim0
      · exact i'.elim0
      · simp at hs
    let c : (completeBipartiteGraph (Fin 0) (Fin k)).EdgeLabeling (Fin k) :=
      fun e ↦ isEmptyElim e
    refine ⟨c, ?_⟩
    rw [SimpleGraph.isProperEdgeColoring_iff]
    intro e₁ _ _
    exact isEmptyElim e₁
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hk1 : 1 ≤ k := hm1.trans hm
    have hcol : (completeBipartiteGraph (Fin m) (Fin k)).lineGraph.Colorable k := by
      have hmax : (completeBipartiteGraph (Fin m) (Fin k)).maxDegree = k := by
        rw [completeBipartiteGraph_maxDegree hm1 hk1, max_eq_right hm]
      have hbip := SimpleGraph.IsBipartite.completeBipartiteGraph (Fin m) (Fin k)
      simpa [hmax] using hbip.colorable_lineGraph_maxDegree
    exact SimpleGraph.colorable_lineGraph_iff_exists_isProperEdgeColoring.mp hcol

private def bipartiteEdgeLabeling {V W C : Type*} (f : V → W → C) (d : C) :
    (completeBipartiteGraph V W).EdgeLabeling C :=
  fun e ↦ Sym2.lift ⟨fun x y ↦ match x, y with
    | .inl v, .inr w | .inr w, .inl v => f v w
    | _, _ => d, fun x y ↦ by cases x <;> cases y <;> rfl⟩ e.1

private lemma isProperEdgeColoring_bipartiteEdgeLabeling {V W C : Type*} (f : V → W → C) (d : C)
    (hrow : ∀ v : V, ∀ w₁ w₂ : W, f v w₁ = f v w₂ → w₁ = w₂)
    (hcol : ∀ w : W, ∀ v₁ v₂ : V, f v₁ w = f v₂ w → v₁ = v₂) :
    (completeBipartiteGraph V W).IsProperEdgeColoring (bipartiteEdgeLabeling f d) := by
  rw [SimpleGraph.isProperEdgeColoring_iff_forall_adj]
  intro x y₁ y₂ h₁ h₂ heq
  cases x with
  | inl v =>
    cases y₁ with
    | inl _ => simp at h₁
    | inr w₁ =>
      cases y₂ with
      | inl _ => simp at h₂
      | inr w₂ =>
        change f v w₁ = f v w₂ at heq
        exact congrArg Sum.inr (hrow v w₁ w₂ heq)
  | inr w =>
    cases y₁ with
    | inr _ => simp at h₁
    | inl v₁ =>
      cases y₂ with
      | inr _ => simp at h₂
      | inl v₂ =>
        change f v₁ w = f v₂ w at heq
        exact congrArg Sum.inl (hcol w v₁ v₂ heq)

private lemma isRichEdge_bipartiteEdgeLabeling_of {V W C : Type*} {f : V → W → C} {d : C}
    (hprop : (completeBipartiteGraph V W).IsProperEdgeColoring (bipartiteEdgeLabeling f d))
    {v : V} {w : W} (huniq : ∀ v' : V, ∀ w' : W, f v w' = f v' w → v' = v ∧ w' = w) :
    (completeBipartiteGraph V W).IsRichEdge (bipartiteEdgeLabeling f d)
      ⟨s(Sum.inl v, Sum.inr w), by simp⟩ := by
  rw [SimpleGraph.isRichEdge_iff_incidentColorSet_inter hprop rfl]
  ext γ
  simp only [SimpleGraph.EdgeLabeling.mem_incidentColorSet_iff, Set.mem_inter_iff,
    Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨x₁, h₁, hx₁⟩, ⟨x₂, h₂, hx₂⟩⟩
    cases x₁ with
    | inl _ => simp at h₁
    | inr w' =>
      cases x₂ with
      | inr _ => simp at h₂
      | inl v' =>
        have h1' : f v w' = γ := hx₁
        have h2' : f v' w = γ := hx₂
        obtain ⟨rfl, rfl⟩ := huniq v' w' (h1'.trans h2'.symm)
        exact h1'.symm
  · rintro rfl
    exact ⟨⟨Sum.inr w, by simp, rfl⟩, ⟨Sum.inl v, by simp, rfl⟩⟩

private lemma richNeighborChromaticIndex_completeBipartiteGraph_fin_one (n : ℕ) (hn : 1 ≤ n) :
    (completeBipartiteGraph (Fin 1) (Fin n)).richNeighborChromaticIndex = (n : ℕ∞) := by
  let c : (completeBipartiteGraph (Fin 1) (Fin n)).EdgeLabeling (Fin n) :=
    bipartiteEdgeLabeling (fun _ j ↦ j) ⟨0, hn⟩
  have hprop : (completeBipartiteGraph (Fin 1) (Fin n)).IsProperEdgeColoring c :=
    isProperEdgeColoring_bipartiteEdgeLabeling _ _ (fun _ _ _ h ↦ h) fun _ v₁ v₂ _ ↦
      Subsingleton.elim v₁ v₂
  have hrich_all : ∀ (j : Fin n),
      (completeBipartiteGraph (Fin 1) (Fin n)).IsRichEdge c ⟨s(Sum.inl 0, Sum.inr j), by simp⟩ :=
    fun j ↦ isRichEdge_bipartiteEdgeLabeling_of hprop fun v' w' h ↦ ⟨Subsingleton.elim v' 0, h⟩
  have hc : (completeBipartiteGraph (Fin 1) (Fin n)).IsRichNeighborEdgeColoring c := by
    rw [SimpleGraph.isRichNeighborEdgeColoring_iff]
    refine ⟨hprop, fun e ⟨f, hf⟩ ↦ ?_⟩
    rcases f with ⟨s, hs⟩
    induction s using Sym2.inductionOn with
    | hf x y =>
      cases x with
      | inl i =>
        cases y with
        | inl _ => simp at hs
        | inr j =>
          have hi : i = 0 := Subsingleton.elim i 0
          subst hi
          exact ⟨⟨s(Sum.inl 0, Sum.inr j), hs⟩, hf, hrich_all j⟩
      | inr j =>
        cases y with
        | inr _ => simp at hs
        | inl i =>
          have hi : i = 0 := Subsingleton.elim i 0
          subst hi
          exact ⟨⟨s(Sum.inr j, Sum.inl 0), hs⟩, hf, by
            have hsw : (⟨s(Sum.inr j, Sum.inl 0), hs⟩ :
                (completeBipartiteGraph (Fin 1) (Fin n)).edgeSet) =
                ⟨s(Sum.inl 0, Sum.inr j), by simp⟩ := Subtype.ext Sym2.eq_swap
            rw [hsw]
            exact hrich_all j⟩
  refine le_antisymm (SimpleGraph.richNeighborChromaticIndex_le_of_exists ⟨c, hc⟩) ?_
  classical
  have hdeg := (completeBipartiteGraph (Fin 1) (Fin n)).degree_le_chromaticNumber_lineGraph
    (Sum.inl 0)
  rw [completeBipartiteGraph_degree_inl] at hdeg
  exact hdeg.trans (SimpleGraph.chromaticNumber_lineGraph_le_richNeighborChromaticIndex _)

private lemma add_sub_one_le_richNeighborChromaticIndex_completeBipartiteGraph_fin {m n : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ((m + n - 1 : ℕ) : ℕ∞) ≤
      (completeBipartiteGraph (Fin m) (Fin n)).richNeighborChromaticIndex := by
  classical
  let G := completeBipartiteGraph (Fin m) (Fin n)
  rw [SimpleGraph.le_richNeighborChromaticIndex_iff]
  intro k c hc
  rw [Nat.cast_le]
  let i0 : Fin m := ⟨0, by omega⟩
  let j0 : Fin n := ⟨0, by omega⟩
  let j1 : Fin n := ⟨1, by omega⟩
  let e0 : G.edgeSet := ⟨s(Sum.inl i0, Sum.inr j0), by simp [G]⟩
  let e1 : G.edgeSet := ⟨s(Sum.inl i0, Sum.inr j1), by simp [G]⟩
  have hne01 : e0 ≠ e1 := by
    intro heq
    have hs := Sym2.eq_iff.mp (congrArg Subtype.val heq)
    rcases hs with ⟨_, h⟩ | ⟨h, _⟩
    · have := congrArg Fin.val (Sum.inr.inj h)
      dsimp [j0, j1] at this
      omega
    · simp at h
  have hadj01 : G.lineGraph.Adj e0 e1 :=
    SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hne01, Sum.inl i0, by simp [e0], by simp [e1]⟩
  obtain ⟨⟨s, hs⟩, hrich⟩ :=
    exists_richEdge_of_isRichNeighborEdgeColoring_simple hc ⟨e0, e1, hadj01⟩
  induction s using Sym2.inductionOn with
  | hf u v =>
    have hlow := local_lower_simple hc.isProperEdgeColoring (u := u) (v := v) hs hrich
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hlow
    cases u with
    | inl a =>
      cases v with
      | inl _ => simp at hs
      | inr b =>
        rw [completeBipartiteGraph_degree_inl, completeBipartiteGraph_degree_inr] at hlow
        omega
    | inr b =>
      cases v with
      | inr _ => simp at hs
      | inl a =>
        rw [completeBipartiteGraph_degree_inr, completeBipartiteGraph_degree_inl] at hlow
        omega

private lemma richNeighborChromaticIndex_completeBipartiteGraph_fin_lt {m n : ℕ}
    (hm : 2 ≤ m) (hmn : m < n) :
    (completeBipartiteGraph (Fin m) (Fin n)).richNeighborChromaticIndex ≤
      ((m + n - 1 : ℕ) : ℕ∞) := by
  have hn1 : 1 ≤ n := by omega
  have hmn1 : m ≤ n - 1 := by omega
  obtain ⟨c', hc'⟩ := exists_properEdgeColoring_completeBipartiteGraph_fin hmn1
  let g : Fin m → Fin (n - 1) → Fin (n - 1) := fun i j ↦
    c'.get (Sum.inl i) (Sum.inr j) (by simp)
  have hg_row : ∀ i j₁ j₂, g i j₁ = g i j₂ → j₁ = j₂ := fun i j₁ j₂ heq ↦ by
    have := (SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hc') (Sum.inl i)
      (Sum.inr j₁) (Sum.inr j₂) (by simp) (by simp) heq
    exact Sum.inr.inj this
  have hg_col : ∀ j i₁ i₂, g i₁ j = g i₂ j → i₁ = i₂ := fun j i₁ i₂ heq ↦ by
    have heq' :
        c'.get (Sum.inr j) (Sum.inl i₁) (by simp) =
          c'.get (Sum.inr j) (Sum.inl i₂) (by simp) := by
      simp only [SimpleGraph.EdgeLabeling.get_eq, Sym2.eq_swap]
      exact heq
    have := (SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hc') (Sum.inr j)
      (Sum.inl i₁) (Sum.inl i₂) (by simp) (by simp) heq'
    exact Sum.inl.inj this
  let f : Fin m → Fin n → Fin (m + n - 1) := fun i j ↦
    if hj : j.val = 0 then ⟨i.val, by omega⟩
    else ⟨m + (g i ⟨j.val - 1, by omega⟩).val, by omega⟩
  let c : (completeBipartiteGraph (Fin m) (Fin n)).EdgeLabeling (Fin (m + n - 1)) :=
    bipartiteEdgeLabeling f ⟨0, by omega⟩
  have hprop : (completeBipartiteGraph (Fin m) (Fin n)).IsProperEdgeColoring c := by
    refine isProperEdgeColoring_bipartiteEdgeLabeling f _ ?_ ?_
    · intro i j₁ j₂ heq
      by_cases h1 : j₁.val = 0 <;> by_cases h2 : j₂.val = 0 <;>
        have hv := congrArg Fin.val heq <;> simp only [f, h1, h2, ↓reduceDIte] at hv
      · exact Fin.ext (h1.trans h2.symm)
      · omega
      · omega
      · have hj' : (⟨j₁.val - 1, by omega⟩ : Fin (n - 1)) = ⟨j₂.val - 1, by omega⟩ :=
          hg_row i _ _ (Fin.ext (by omega))
        have hjv := congrArg Fin.val hj'
        dsimp at hjv
        exact Fin.ext (by omega)
    · intro j i₁ i₂ heq
      by_cases h1 : j.val = 0 <;>
        have hv := congrArg Fin.val heq <;> simp only [f, h1, ↓reduceDIte] at hv
      · exact Fin.ext hv
      · exact hg_col ⟨j.val - 1, by omega⟩ i₁ i₂ (Fin.ext (by omega))
  let j0 : Fin n := ⟨0, hn1⟩
  have hrich0 : ∀ i : Fin m,
      (completeBipartiteGraph (Fin m) (Fin n)).IsRichEdge c ⟨s(Sum.inl i, Sum.inr j0), by simp⟩ :=
    fun i ↦ isRichEdge_bipartiteEdgeLabeling_of hprop fun i' j' heq ↦ by
      by_cases hj' : j'.val = 0 <;>
        have hv := congrArg Fin.val heq <;> simp only [f, j0, hj', ↓reduceDIte] at hv
      · exact ⟨Fin.ext hv.symm, Fin.ext (by simp [j0, hj'])⟩
      · omega
  have hc : (completeBipartiteGraph (Fin m) (Fin n)).IsRichNeighborEdgeColoring c := by
    rw [SimpleGraph.isRichNeighborEdgeColoring_iff]
    refine ⟨hprop, fun e _ ↦ ?_⟩
    rcases e with ⟨s, hs⟩
    induction s using Sym2.inductionOn with
    | hf x y =>
      cases x with
      | inl i =>
        cases y with
        | inl _ => simp at hs
        | inr j =>
          by_cases hj : j = j0
          · subst hj
            let i' : Fin m := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
            have hi' : i' ≠ i := by
              intro heq
              dsimp [i'] at heq
              split_ifs at heq with h0 <;> have := congrArg Fin.val heq <;> simp_all
            let r : (completeBipartiteGraph (Fin m) (Fin n)).edgeSet :=
              ⟨s(Sum.inl i', Sum.inr j0), by simp⟩
            refine ⟨r, SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨?_, Sum.inr j0, by simp,
              by simp [r]⟩, hrich0 i'⟩
            intro heq
            have hsym := Sym2.eq_iff.mp (congrArg Subtype.val heq)
            rcases hsym with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hi' (Sum.inl.inj h1).symm
            · simp at h1
          · let r : (completeBipartiteGraph (Fin m) (Fin n)).edgeSet :=
              ⟨s(Sum.inl i, Sum.inr j0), by simp⟩
            refine ⟨r, SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨?_, Sum.inl i, by simp,
              by simp [r]⟩, hrich0 i⟩
            intro heq
            have hsym := Sym2.eq_iff.mp (congrArg Subtype.val heq)
            rcases hsym with ⟨_, h2⟩ | ⟨h2, _⟩
            · exact hj (Sum.inr.inj h2)
            · simp at h2
      | inr j =>
        cases y with
        | inr _ => simp at hs
        | inl i =>
          by_cases hj : j = j0
          · subst hj
            let i' : Fin m := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
            have hi' : i' ≠ i := by
              intro heq
              dsimp [i'] at heq
              split_ifs at heq with h0 <;> have := congrArg Fin.val heq <;> simp_all
            let r : (completeBipartiteGraph (Fin m) (Fin n)).edgeSet :=
              ⟨s(Sum.inl i', Sum.inr j0), by simp⟩
            refine ⟨r, SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨?_, Sum.inr j0, by simp,
              by simp [r]⟩, hrich0 i'⟩
            intro heq
            have hsym := Sym2.eq_iff.mp (congrArg Subtype.val heq)
            rcases hsym with ⟨h1, _⟩ | ⟨_, h2⟩
            · simp at h1
            · exact hi' (Sum.inl.inj h2).symm
          · let r : (completeBipartiteGraph (Fin m) (Fin n)).edgeSet :=
              ⟨s(Sum.inl i, Sum.inr j0), by simp⟩
            refine ⟨r, SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨?_, Sum.inl i, by simp,
              by simp [r]⟩, hrich0 i⟩
            intro heq
            have hsym := Sym2.eq_iff.mp (congrArg Subtype.val heq)
            rcases hsym with ⟨h1, _⟩ | ⟨h1, _⟩
            · simp at h1
            · exact hj (Sum.inr.inj h1)
  exact SimpleGraph.richNeighborChromaticIndex_le_of_exists ⟨c, hc⟩

private lemma richNeighborChromaticIndex_completeBipartiteGraph_fin_diag_le {t : ℕ} (ht : 3 ≤ t) :
    (completeBipartiteGraph (Fin t) (Fin t)).richNeighborChromaticIndex ≤
      ((2 * t - 1 : ℕ) : ℕ∞) := by
  obtain ⟨c', hc'⟩ := exists_properEdgeColoring_completeBipartiteGraph_fin (m := t - 1) (k := t - 1)
    le_rfl
  let g : Fin (t - 1) → Fin (t - 1) → Fin (t - 1) := fun i j ↦
    c'.get (Sum.inl i) (Sum.inr j) (by simp)
  have hg_row : ∀ i j₁ j₂, g i j₁ = g i j₂ → j₁ = j₂ := fun i j₁ j₂ heq ↦ by
    have := (SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hc') (Sum.inl i)
      (Sum.inr j₁) (Sum.inr j₂) (by simp) (by simp) heq
    exact Sum.inr.inj this
  have hg_col : ∀ j i₁ i₂, g i₁ j = g i₂ j → i₁ = i₂ := fun j i₁ i₂ heq ↦ by
    have heq' :
        c'.get (Sum.inr j) (Sum.inl i₁) (by simp) =
          c'.get (Sum.inr j) (Sum.inl i₂) (by simp) := by
      simp only [SimpleGraph.EdgeLabeling.get_eq, Sym2.eq_swap]
      exact heq
    have := (SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hc') (Sum.inr j)
      (Sum.inl i₁) (Sum.inl i₂) (by simp) (by simp) heq'
    exact Sum.inl.inj this
  let f : Fin t → Fin t → Fin (2 * t - 1) := fun i j ↦
    if hi : i.val = 0 then ⟨j.val, by omega⟩
    else if hj : j.val = 0 then ⟨i.val, by omega⟩
    else ⟨t + (g ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩).val, by omega⟩
  let c : (completeBipartiteGraph (Fin t) (Fin t)).EdgeLabeling (Fin (2 * t - 1)) :=
    bipartiteEdgeLabeling f ⟨0, by omega⟩
  have hprop : (completeBipartiteGraph (Fin t) (Fin t)).IsProperEdgeColoring c := by
    refine isProperEdgeColoring_bipartiteEdgeLabeling f _ ?_ ?_
    · intro i j₁ j₂ heq
      by_cases hi : i.val = 0
      · have hv := congrArg Fin.val heq
        simp only [f, hi, ↓reduceDIte] at hv
        exact Fin.ext hv
      · by_cases h1 : j₁.val = 0 <;> by_cases h2 : j₂.val = 0 <;>
          have hv := congrArg Fin.val heq <;> simp only [f, hi, h1, h2, ↓reduceDIte] at hv
        · exact Fin.ext (h1.trans h2.symm)
        · omega
        · omega
        · have hj' : (⟨j₁.val - 1, by omega⟩ : Fin (t - 1)) = ⟨j₂.val - 1, by omega⟩ :=
            hg_row ⟨i.val - 1, by omega⟩ _ _ (Fin.ext (by omega))
          have hjv := congrArg Fin.val hj'
          dsimp at hjv
          exact Fin.ext (by omega)
    · intro j i₁ i₂ heq
      have hv := congrArg Fin.val heq
      dsimp [f] at hv
      by_cases hj : j.val = 0
      · by_cases h1 : i₁.val = 0
        · by_cases h2 : i₂.val = 0
          · exact Fin.ext (h1.trans h2.symm)
          · simp [h1, h2, hj] at hv
            omega
        · by_cases h2 : i₂.val = 0
          · simp [h1, h2, hj] at hv
          · exact Fin.ext (by simpa [h1, h2, hj] using hv)
      · by_cases h1 : i₁.val = 0
        · by_cases h2 : i₂.val = 0
          · exact Fin.ext (h1.trans h2.symm)
          · simp [h1, h2, hj] at hv
            omega
        · by_cases h2 : i₂.val = 0
          · simp [h1, h2, hj] at hv
            omega
          · simp [h1, h2, hj] at hv
            have hi' : (⟨i₁.val - 1, by omega⟩ : Fin (t - 1)) = ⟨i₂.val - 1, by omega⟩ :=
              hg_col ⟨j.val - 1, by omega⟩ _ _ (Fin.ext (by omega))
            have hiv := congrArg Fin.val hi'
            dsimp at hiv
            exact Fin.ext (by omega)
  let z0 : Fin t := ⟨0, by omega⟩
  have hrich_row : ∀ (j : Fin t), 0 < j.val →
      (completeBipartiteGraph (Fin t) (Fin t)).IsRichEdge c ⟨s(Sum.inl z0, Sum.inr j), by simp⟩ :=
    fun j hjpos ↦ isRichEdge_bipartiteEdgeLabeling_of hprop fun i' j' heq ↦ by
      have hjne : j.val ≠ 0 := by omega
      have hv := congrArg Fin.val heq
      dsimp [f, z0] at hv
      by_cases hi' : i'.val = 0
      · exact ⟨Fin.ext (by simp [z0, hi']), Fin.ext (by simpa [hi'] using hv)⟩
      · simp [hi', hjne] at hv
        omega
  have hrich_col : ∀ (i : Fin t), 0 < i.val →
      (completeBipartiteGraph (Fin t) (Fin t)).IsRichEdge c ⟨s(Sum.inl i, Sum.inr z0), by simp⟩ :=
    fun i hipos ↦ isRichEdge_bipartiteEdgeLabeling_of hprop fun i' j' heq ↦ by
      have hine : i.val ≠ 0 := by omega
      have hv := congrArg Fin.val heq
      dsimp [f, z0] at hv
      by_cases hj' : j'.val = 0
      · by_cases hi' : i'.val = 0
        · simp [hine, hi', hj'] at hv
        · have hv' : i.val = i'.val := by simpa [hine, hi', hj'] using hv
          exact ⟨Fin.ext hv'.symm, Fin.ext (by simp [z0, hj'])⟩
      · by_cases hi' : i'.val = 0
        · simp [hine, hi', hj'] at hv
          omega
        · simp [hine, hi', hj'] at hv
          omega
  have hc : (completeBipartiteGraph (Fin t) (Fin t)).IsRichNeighborEdgeColoring c := by
    rw [SimpleGraph.isRichNeighborEdgeColoring_iff]
    refine ⟨hprop, fun e _ ↦ ?_⟩
    have hex : ∀ i j : Fin t,
        ∃ r : (completeBipartiteGraph (Fin t) (Fin t)).edgeSet,
          (completeBipartiteGraph (Fin t) (Fin t)).lineGraph.Adj
            ⟨s(Sum.inl i, Sum.inr j), by simp⟩ r ∧
          (completeBipartiteGraph (Fin t) (Fin t)).IsRichEdge c r := by
      intro i j
      by_cases hi0 : i.val = 0
      · have hiz : i = z0 := Fin.ext hi0
        subst hiz
        let j' : Fin t := if j.val = 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩
        have hj'pos : 0 < j'.val := by by_cases h : j.val = 1 <;> simp [j', h]
        have hj'ne : j' ≠ j := by
          intro heq
          dsimp [j'] at heq
          split_ifs at heq with hj1 <;> have := congrArg Fin.val heq <;> simp_all
        let r : (completeBipartiteGraph (Fin t) (Fin t)).edgeSet :=
          ⟨s(Sum.inl z0, Sum.inr j'), by simp⟩
        refine ⟨r, SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨?_, Sum.inl z0, by simp, by simp [r]⟩,
          hrich_row j' hj'pos⟩
        intro heq
        have hsym := Sym2.eq_iff.mp (congrArg Subtype.val heq)
        rcases hsym with ⟨_, h2⟩ | ⟨h2, _⟩
        · exact hj'ne (Sum.inr.inj h2).symm
        · simp at h2
      · have hipos : 0 < i.val := Nat.pos_of_ne_zero hi0
        by_cases hj0 : j.val = 0
        · have hjz : j = z0 := Fin.ext hj0
          subst hjz
          let i' : Fin t := if i.val = 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩
          have hi'pos : 0 < i'.val := by by_cases h : i.val = 1 <;> simp [i', h]
          have hi'ne : i' ≠ i := by
            intro heq
            dsimp [i'] at heq
            split_ifs at heq with hi1 <;> have := congrArg Fin.val heq <;> simp_all
          let r : (completeBipartiteGraph (Fin t) (Fin t)).edgeSet :=
            ⟨s(Sum.inl i', Sum.inr z0), by simp⟩
          refine ⟨r, SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨?_, Sum.inr z0, by simp,
            by simp [r]⟩, hrich_col i' hi'pos⟩
          intro heq
          have hsym := Sym2.eq_iff.mp (congrArg Subtype.val heq)
          rcases hsym with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hi'ne (Sum.inl.inj h1).symm
          · simp at h1
        · have hjz : j ≠ z0 := fun h ↦ hj0 (by simp [h, z0])
          let r : (completeBipartiteGraph (Fin t) (Fin t)).edgeSet :=
            ⟨s(Sum.inl i, Sum.inr z0), by simp⟩
          refine ⟨r, SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨?_, Sum.inl i, by simp, by simp [r]⟩,
            hrich_col i hipos⟩
          intro heq
          have hsym := Sym2.eq_iff.mp (congrArg Subtype.val heq)
          rcases hsym with ⟨_, h2⟩ | ⟨h2, _⟩
          · exact hjz (Sum.inr.inj h2)
          · simp at h2
    rcases e with ⟨s, hs⟩
    induction s using Sym2.inductionOn with
    | hf x y =>
      cases x with
      | inl i =>
        cases y with
        | inl _ => simp at hs
        | inr j => exact hex i j
      | inr j =>
        cases y with
        | inr _ => simp at hs
        | inl i =>
          have hsw : (⟨s(Sum.inr j, Sum.inl i), hs⟩ :
              (completeBipartiteGraph (Fin t) (Fin t)).edgeSet) =
              ⟨s(Sum.inl i, Sum.inr j), by simp⟩ := Subtype.ext Sym2.eq_swap
          rw [hsw]
          exact hex i j
  exact SimpleGraph.richNeighborChromaticIndex_le_of_exists ⟨c, hc⟩

/-- Symmetry of the rich-neighbor chromatic index of `completeBipartiteGraph` under swapping parts
via `SimpleGraph.completeBipartiteGraphSwapIso`. -/
theorem richNeighborChromaticIndex_completeBipartiteGraph_comm (V W : Type*) :
    (completeBipartiteGraph V W).richNeighborChromaticIndex =
      (completeBipartiteGraph W V).richNeighborChromaticIndex :=
  SimpleGraph.richNeighborChromaticIndex_congr (SimpleGraph.completeBipartiteGraphSwapIso V W)

private lemma richNeighborChromaticIndex_completeBipartiteGraph_fin_le {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m ≤ n) :
    (completeBipartiteGraph (Fin m) (Fin n)).richNeighborChromaticIndex =
      if m = 2 ∧ n = 2 then 4 else ((m + n - 1 : ℕ) : ℕ∞) := by
  by_cases hm1 : m = 1
  · subst hm1
    have hne : ¬ (1 = 2 ∧ n = 2) := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim,
      richNeighborChromaticIndex_completeBipartiteGraph_fin_one n hn]
    congr 1
    omega
  · have hm2 : 2 ≤ m := by omega
    have hn2 : 2 ≤ n := by omega
    by_cases h22 : m = 2 ∧ n = 2
    · rcases h22 with ⟨rfl, rfl⟩
      simp [SimpleGraph.richNeighborChromaticIndex_completeBipartiteGraph_fin_two]
    · rw [ite_eq_right_iff.mpr fun h ↦ (h22 h).elim]
      refine le_antisymm ?_
        (add_sub_one_le_richNeighborChromaticIndex_completeBipartiteGraph_fin hm2 hn2)
      rcases lt_or_eq_of_le hmn with hlt | rfl
      · exact richNeighborChromaticIndex_completeBipartiteGraph_fin_lt hm2 hlt
      · have hm3 : 3 ≤ m := by omega
        simpa [two_mul] using richNeighborChromaticIndex_completeBipartiteGraph_fin_diag_le hm3

/-- **Theorem `a-main-bipartite`**: For all positive integers `m, n`,
`\rn(K_{m,n}) = m + n - 1`, except that `\rn(K_{2,2}) = 4`. -/
theorem richNeighborChromaticIndex_completeBipartiteGraph_fin (m n : ℕ)
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (completeBipartiteGraph (Fin m) (Fin n)).richNeighborChromaticIndex =
      if m = 2 ∧ n = 2 then 4 else ((m + n - 1 : ℕ) : ℕ∞) := by
  rcases le_total m n with hmn | hnm
  · exact richNeighborChromaticIndex_completeBipartiteGraph_fin_le hm hn hmn
  · rw [richNeighborChromaticIndex_completeBipartiteGraph_comm,
      richNeighborChromaticIndex_completeBipartiteGraph_fin_le hn hm hnm]
    by_cases h22 : m = 2 ∧ n = 2
    · rcases h22 with ⟨rfl, rfl⟩
      simp
    · have h22' : ¬ (n = 2 ∧ m = 2) := fun ⟨h1, h2⟩ ↦ h22 ⟨h2, h1⟩
      rw [ite_eq_right_iff.mpr fun h ↦ (h22 h).elim,
        ite_eq_right_iff.mpr fun h ↦ (h22' h).elim, add_comm n m]

/-- Theorem `a-main-bipartite` away from `(2, 2)`: `\rn(K_{m,n}) = m + n - 1`. -/
theorem richNeighborChromaticIndex_completeBipartiteGraph_fin_ne {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hne : ¬ (m = 2 ∧ n = 2)) :
    (completeBipartiteGraph (Fin m) (Fin n)).richNeighborChromaticIndex =
      ((m + n - 1 : ℕ) : ℕ∞) := by
  rw [richNeighborChromaticIndex_completeBipartiteGraph_fin m n hm hn,
    ite_eq_right_iff.mpr fun h ↦ (hne h).elim]

/-- Diagonal specialization of Theorem `a-main-bipartite`: for `t ≥ 3`, `\rn(K_{t,t}) = 2t - 1`. -/
theorem richNeighborChromaticIndex_completeBipartiteGraph_fin_diag {t : ℕ} (ht : 3 ≤ t) :
    (completeBipartiteGraph (Fin t) (Fin t)).richNeighborChromaticIndex =
      ((2 * t - 1 : ℕ) : ℕ∞) := by
  rw [richNeighborChromaticIndex_completeBipartiteGraph_fin_ne (by omega) (by omega) (by omega)]
  congr 1
  omega

/-- Arbitrary finite-part formulation of Theorem `a-main-bipartite` via
`SimpleGraph.completeBipartiteGraphCongr`. -/
theorem richNeighborChromaticIndex_completeBipartiteGraph {V W : Type*} [Fintype V] [Fintype W]
    [Nonempty V] [Nonempty W] :
    (completeBipartiteGraph V W).richNeighborChromaticIndex =
      if Fintype.card V = 2 ∧ Fintype.card W = 2 then 4
      else ((Fintype.card V + Fintype.card W - 1 : ℕ) : ℕ∞) := by
  let iso :
      completeBipartiteGraph V W ≃g
        completeBipartiteGraph (Fin (Fintype.card V)) (Fin (Fintype.card W)) :=
    SimpleGraph.completeBipartiteGraphCongr (Fintype.equivFin V) (Fintype.equivFin W)
  rw [SimpleGraph.richNeighborChromaticIndex_congr iso]
  exact richNeighborChromaticIndex_completeBipartiteGraph_fin _ _
    Fintype.card_pos Fintype.card_pos

end CompleteBipartite

/-! ### 3. Extremal Function `R(Δ)` and Linear Slope Lower Bound (`\eqref{a-extremal-range}`) -/

section ExtremalIndex

/-- The set of rich-neighbor chromatic indices of finite simple graphs with maximum degree at
most `Δ`. -/
noncomputable def extremalRichNeighborSet (Δ : ℕ) : Set ℕ :=
  {k : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
    (∀ v : Fin n, Nat.card (G.neighborSet v) ≤ Δ) ∧
      G.richNeighborChromaticIndex = (k : ℕ∞)}

/-- Definitional unfolding of `extremalRichNeighborSet`. -/
theorem extremalRichNeighborSet_def (Δ : ℕ) :
    extremalRichNeighborSet Δ =
      {k : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
        (∀ v : Fin n, Nat.card (G.neighborSet v) ≤ Δ) ∧
          G.richNeighborChromaticIndex = (k : ℕ∞)} := by rfl

/-- Membership characterization of `extremalRichNeighborSet`. -/
@[simp, grind =]
theorem mem_extremalRichNeighborSet_iff {Δ k : ℕ} :
    k ∈ extremalRichNeighborSet Δ ↔
      ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
        (∀ v : Fin n, Nat.card (G.neighborSet v) ≤ Δ) ∧
          G.richNeighborChromaticIndex = (k : ℕ∞) := Iff.rfl

/-- `maxDegree`-based membership characterization of `extremalRichNeighborSet`. -/
theorem mem_extremalRichNeighborSet_iff_maxDegree {Δ k : ℕ} :
    k ∈ extremalRichNeighborSet Δ ↔
      ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        G.maxDegree ≤ Δ ∧ G.richNeighborChromaticIndex = (k : ℕ∞) := by
  refine ⟨fun ⟨n, G, hΔ, hG⟩ ↦ ?_, fun ⟨n, G, hinst, hΔ, hG⟩ ↦ ?_⟩
  · classical
    refine ⟨n, G, inferInstance, G.maxDegree_le_of_forall_degree_le Δ fun v ↦ ?_, hG⟩
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
    exact hΔ v
  · refine ⟨n, G, fun v ↦ ?_, hG⟩
    let _ : DecidableRel G.Adj := hinst
    rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
    exact (G.degree_le_maxDegree v).trans hΔ

/-- `0` belongs to `extremalRichNeighborSet Δ` (witnessed by the empty graph on `Fin 0`). -/
theorem zero_mem_extremalRichNeighborSet (Δ : ℕ) : 0 ∈ extremalRichNeighborSet Δ := by
  refine ⟨0, ⊥, fun v ↦ v.elim0, ?_⟩
  simp

/-- Uniform quadratic upper bound proving that `extremalRichNeighborSet Δ` is bounded above. -/
theorem bddAbove_extremalRichNeighborSet (Δ : ℕ) : BddAbove (extremalRichNeighborSet Δ) := by
  refine ⟨2 * Δ ^ 2 - 2 * Δ + 1, ?_⟩
  rintro k ⟨n, G, hΔ, hG⟩
  have hle := richNeighborChromaticIndex_le_two_mul_sq_sub_two_mul_add_one_of_forall_card_le G hΔ
  rw [hG, Nat.cast_le] at hle
  exact hle

/-- The extremal rich-neighbor chromatic index `R(Δ) = max { rn(G) : Δ(G) ≤ Δ }`. -/
noncomputable def extremalRichNeighborIndex (Δ : ℕ) : ℕ :=
  sSup (extremalRichNeighborSet Δ)

/-- Definitional unfolding of `extremalRichNeighborIndex`. -/
theorem extremalRichNeighborIndex_def (Δ : ℕ) :
    extremalRichNeighborIndex Δ = sSup (extremalRichNeighborSet Δ) := by rfl

/-- Any finite simple graph whose neighborhood cardinalities are at most `Δ` satisfies
`rn(G).toNat ≤ R(Δ)`. -/
theorem le_extremalRichNeighborIndex_of_forall_card_le {V : Type*} [Finite V]
    (G : SimpleGraph V) {Δ : ℕ} (hΔ : ∀ v : V, Nat.card (G.neighborSet v) ≤ Δ) :
    G.richNeighborChromaticIndex.toNat ≤ extremalRichNeighborIndex Δ := by
  let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
  let G' : SimpleGraph (Fin (Nat.card V)) := G.map (⇑e)
  have hiso : G ≃g G' := SimpleGraph.Iso.map e G
  have hG' : ∀ w : Fin (Nat.card V), Nat.card (G'.neighborSet w) ≤ Δ := by
    intro w
    have hbij : G'.neighborSet w ≃ G.neighborSet (hiso.symm w) := by
      refine ⟨fun x ↦ ⟨hiso.symm x.1, ?_⟩, fun y ↦ ⟨hiso y.1, ?_⟩, ?_, ?_⟩
      · exact hiso.symm.map_rel_iff.mpr x.2
      · refine hiso.symm.map_rel_iff.mp ?_
        rw [hiso.symm_apply_apply]
        exact y.2
      · intro x; ext; simp
      · intro y; ext; simp
    rw [Nat.card_congr hbij]
    exact hΔ (hiso.symm w)
  have hfin : G'.richNeighborChromaticIndex ≠ ⊤ := G'.richNeighborChromaticIndex_ne_top
  have hmem : G'.richNeighborChromaticIndex.toNat ∈ extremalRichNeighborSet Δ :=
    ⟨Nat.card V, G', hG', (ENat.natCast_toNat hfin).symm⟩
  rw [SimpleGraph.richNeighborChromaticIndex_congr hiso]
  exact le_csSup (bddAbove_extremalRichNeighborSet Δ) hmem

/-- Any finite simple graph with `G.degree v ≤ Δ` for all `v` satisfies `rn(G).toNat ≤ R(Δ)`. -/
theorem le_extremalRichNeighborIndex_of_forall_degree_le {V : Type*} [Finite V]
    (G : SimpleGraph V) [G.LocallyFinite] {Δ : ℕ} (hΔ : ∀ v : V, G.degree v ≤ Δ) :
    G.richNeighborChromaticIndex.toNat ≤ extremalRichNeighborIndex Δ :=
  le_extremalRichNeighborIndex_of_forall_card_le G fun v ↦ by
    rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
    exact hΔ v

/-- Any finite simple graph with `G.maxDegree ≤ Δ` satisfies `rn(G).toNat ≤ R(Δ)`. -/
theorem le_extremalRichNeighborIndex_of_maxDegree_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : G.maxDegree ≤ Δ) :
    G.richNeighborChromaticIndex.toNat ≤ extremalRichNeighborIndex Δ :=
  le_extremalRichNeighborIndex_of_forall_degree_le G fun v ↦ (G.degree_le_maxDegree v).trans hΔ

/-- ENat upper bound version of `le_extremalRichNeighborIndex_of_maxDegree_le`. -/
theorem richNeighborChromaticIndex_le_extremalRichNeighborIndex {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : G.maxDegree ≤ Δ) :
    G.richNeighborChromaticIndex ≤ (extremalRichNeighborIndex Δ : ℕ∞) := by
  have hne := G.richNeighborChromaticIndex_ne_top
  rw [← ENat.natCast_toNat hne, Nat.cast_le]
  exact le_extremalRichNeighborIndex_of_maxDegree_le G hΔ

/-- Upper-bound characterization of `extremalRichNeighborIndex Δ`. -/
theorem extremalRichNeighborIndex_le_iff {Δ m : ℕ} :
    extremalRichNeighborIndex Δ ≤ m ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.maxDegree ≤ Δ → G.richNeighborChromaticIndex ≤ (m : ℕ∞) := by
  refine ⟨fun hm n G _ hΔ ↦
    (richNeighborChromaticIndex_le_extremalRichNeighborIndex G hΔ).trans (Nat.cast_le.mpr hm),
    fun h ↦ ?_⟩
  refine csSup_le ⟨0, zero_mem_extremalRichNeighborSet Δ⟩ ?_
  rintro k hk
  obtain ⟨n, G, _, hΔ, hG⟩ := mem_extremalRichNeighborSet_iff_maxDegree.mp hk
  have hle := h n G hΔ
  rw [hG, Nat.cast_le] at hle
  exact hle

/-- The maximum defining `R(Δ)` is attained by a finite simple graph of maximum degree at most
`Δ`. -/
theorem exists_simpleGraph_maxDegree_le_richNeighborChromaticIndex_eq (Δ : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.maxDegree ≤ Δ ∧
        G.richNeighborChromaticIndex = (extremalRichNeighborIndex Δ : ℕ∞) := by
  have hmem : extremalRichNeighborIndex Δ ∈ extremalRichNeighborSet Δ :=
    Nat.sSup_mem ⟨0, zero_mem_extremalRichNeighborSet Δ⟩ (bddAbove_extremalRichNeighborSet Δ)
  exact mem_extremalRichNeighborSet_iff_maxDegree.mp hmem

/-- Monotonicity of `R(Δ)` in `Δ`. -/
theorem extremalRichNeighborIndex_mono {Δ₁ Δ₂ : ℕ} (h : Δ₁ ≤ Δ₂) :
    extremalRichNeighborIndex Δ₁ ≤ extremalRichNeighborIndex Δ₂ := by
  obtain ⟨n, G, _, hΔ, hG⟩ := exists_simpleGraph_maxDegree_le_richNeighborChromaticIndex_eq Δ₁
  have hle := le_extremalRichNeighborIndex_of_maxDegree_le G (hΔ.trans h)
  rw [hG, ENat.toNat_natCast] at hle
  exact hle

/-- Uniform quadratic upper bound `R(Δ) ≤ 2Δ^2 - 2Δ + 1`. -/
theorem extremalRichNeighborIndex_le_two_mul_sq_sub_two_mul_add_one (Δ : ℕ) :
    extremalRichNeighborIndex Δ ≤ 2 * Δ ^ 2 - 2 * Δ + 1 :=
  csSup_le ⟨0, zero_mem_extremalRichNeighborSet Δ⟩ fun _ hk ↦ by
    obtain ⟨n, G, hΔ, hG⟩ := hk
    have hle := richNeighborChromaticIndex_le_two_mul_sq_sub_two_mul_add_one_of_forall_card_le G hΔ
    rw [hG, Nat.cast_le] at hle
    exact hle

/-- Lower bound `2Δ - 1 ≤ R(Δ)` (`\eqref{a-extremal-range}`), witnessed by `K_{Δ, Δ}` for
`Δ ≥ 1`. -/
theorem two_mul_sub_one_le_extremalRichNeighborIndex (Δ : ℕ) :
    2 * Δ - 1 ≤ extremalRichNeighborIndex Δ := by
  classical
  cases Δ with
  | zero => simp
  | succ k =>
    let G := completeBipartiteGraph (Fin (k + 1)) (Fin (k + 1))
    have hmax : G.maxDegree ≤ k + 1 := by
      rw [completeBipartiteGraph_maxDegree (by omega) (by omega), max_self]
    have hle := le_extremalRichNeighborIndex_of_maxDegree_le G hmax
    have hval : 2 * (k + 1) - 1 ≤ G.richNeighborChromaticIndex.toNat := by
      by_cases hk1 : k = 1
      · subst hk1
        have hrn : G.richNeighborChromaticIndex = 4 :=
          SimpleGraph.richNeighborChromaticIndex_completeBipartiteGraph_fin_two
        rw [hrn]
        decide
      · have hrn := richNeighborChromaticIndex_completeBipartiteGraph_fin
          (k + 1) (k + 1) (by omega) (by omega)
        have hne : ¬ (k + 1 = 2 ∧ k + 1 = 2) := fun ⟨h, _⟩ ↦ hk1 (by omega)
        rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim] at hrn
        have hval' : G.richNeighborChromaticIndex.toNat = (k + 1) + (k + 1) - 1 := by
          rw [hrn, ENat.toNat_natCast]
        omega
    exact hval.trans hle

/-- Exact value `R(0) = 0`. -/
@[simp]
theorem extremalRichNeighborIndex_zero : extremalRichNeighborIndex 0 = 0 := by
  rw [le_antisymm_iff]
  refine ⟨extremalRichNeighborIndex_le_iff.mpr fun n G _ hΔ ↦ ?_, Nat.zero_le _⟩
  have hbot : G = ⊥ := by
    ext u v
    simp only [SimpleGraph.bot_adj, iff_false]
    intro huv
    have hdeg := G.degree_le_maxDegree u
    have hpos : 0 < G.degree u := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos]
      exact ⟨v, (SimpleGraph.mem_neighborFinset G u v).mpr huv⟩
    omega
  simp [hbot]

/-- Exact value `R(1) = 1`. -/
@[simp]
theorem extremalRichNeighborIndex_one : extremalRichNeighborIndex 1 = 1 := by
  refine le_antisymm ?_ ?_
  · refine extremalRichNeighborIndex_le_iff.mpr fun n G _ hΔ ↦ ?_
    have hline : G.lineGraph = ⊥ := by
      ext e₁ e₂
      simp only [SimpleGraph.bot_adj, iff_false]
      intro hadj
      obtain ⟨hne, v, hv₁, hv₂⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hadj
      rcases e₁ with ⟨s₁, hs₁⟩
      rcases e₂ with ⟨s₂, hs₂⟩
      obtain ⟨w₁, hw₁⟩ := Sym2.mem_iff_exists.mp hv₁
      obtain ⟨w₂, hw₂⟩ := Sym2.mem_iff_exists.mp hv₂
      have hadj₁ : G.Adj v w₁ := by rwa [← SimpleGraph.mem_edgeSet, ← hw₁]
      have hadj₂ : G.Adj v w₂ := by rwa [← SimpleGraph.mem_edgeSet, ← hw₂]
      have hw12 : w₁ ≠ w₂ := fun heq ↦ hne (Subtype.ext (by rw [hw₁, hw₂, heq]))
      have hcard : 2 ≤ G.degree v := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.one_lt_card.mpr ⟨w₁, (SimpleGraph.mem_neighborFinset G v w₁).mpr hadj₁,
          w₂, (SimpleGraph.mem_neighborFinset G v w₂).mpr hadj₂, hw12⟩
      have hle := G.degree_le_maxDegree v
      omega
    let c : G.EdgeLabeling (Fin 1) := fun _ ↦ 0
    have hcol : G.IsProperEdgeColoring c := by
      rw [SimpleGraph.isProperEdgeColoring_iff]
      intro e₁ e₂ hadj
      simp [hline] at hadj
    have hrn : G.IsRichNeighborEdgeColoring c := by
      rw [SimpleGraph.isRichNeighborEdgeColoring_iff]
      refine ⟨hcol, fun e ⟨f, hf⟩ ↦ ?_⟩
      simp [hline] at hf
    exact SimpleGraph.richNeighborChromaticIndex_le_of_exists ⟨c, hrn⟩
  · simpa using two_mul_sub_one_le_extremalRichNeighborIndex 1

/-- Slope lower bound: any bound `rn(G) ≤ c * Δ(G) + C` holding for all finite
simple graphs requires `2 ≤ c`. -/
theorem two_le_of_forall_richNeighborChromaticIndex_le_mul_maxDegree_add {c C : ℝ}
    (h : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (G.richNeighborChromaticIndex.toNat : ℝ) ≤ c * (G.maxDegree : ℝ) + C) :
    2 ≤ c := by
  by_contra hlt
  push Not at hlt
  have hpos : 0 < 2 - c := by linarith
  obtain ⟨Δ, hΔ⟩ := exists_nat_gt (max (3 : ℝ) ((C + 1) / (2 - c)))
  have hΔ3 : 3 ≤ Δ := by
    have : (3 : ℝ) < Δ := lt_of_le_of_lt (le_max_left _ _) hΔ
    exact_mod_cast this.le
  have hΔC : (C + 1) / (2 - c) < (Δ : ℝ) := lt_of_le_of_lt (le_max_right _ _) hΔ
  have hmul : C + 1 < (Δ : ℝ) * (2 - c) := (div_lt_iff₀ hpos).mp hΔC
  classical
  let G := completeBipartiteGraph (Fin Δ) (Fin Δ)
  let G' := G.map (⇑(finSumFinEquiv (m := Δ) (n := Δ)))
  have hbound := h (Δ + Δ) G'
  have hiso : G ≃g G' := SimpleGraph.Iso.map (finSumFinEquiv (m := Δ) (n := Δ)) G
  have hrn : G'.richNeighborChromaticIndex.toNat = 2 * Δ - 1 := by
    rw [← SimpleGraph.richNeighborChromaticIndex_congr hiso,
      richNeighborChromaticIndex_completeBipartiteGraph_fin_diag hΔ3, ENat.toNat_natCast]
  have hdeg : G'.maxDegree = Δ := by
    rw [← hiso.maxDegree_eq, completeBipartiteGraph_maxDegree (by omega) (by omega), max_self]
  rw [hrn, hdeg] at hbound
  have hcast : ((2 * Δ - 1 : ℕ) : ℝ) = 2 * (Δ : ℝ) - 1 := by
    have h1 : 1 ≤ 2 * Δ := by omega
    rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [hcast] at hbound
  linarith

/-- Chromatic-index slope lower bound: any bound `rn(G) ≤ c * χ'(G) + C` holding
for all finite simple graphs requires `2 ≤ c`. -/
theorem two_le_of_forall_richNeighborChromaticIndex_le_mul_chromaticIndex_add {c C : ℝ}
    (h : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (G.richNeighborChromaticIndex.toNat : ℝ) ≤
        c * (G.lineGraph.chromaticNumber.toNat : ℝ) + C) :
    2 ≤ c := by
  by_contra hlt
  push Not at hlt
  have hpos : 0 < 2 - c := by linarith
  obtain ⟨Δ, hΔ⟩ := exists_nat_gt (max (3 : ℝ) ((C + 1) / (2 - c)))
  have hΔ3 : 3 ≤ Δ := by
    have : (3 : ℝ) < Δ := lt_of_le_of_lt (le_max_left _ _) hΔ
    exact_mod_cast this.le
  have hΔC : (C + 1) / (2 - c) < (Δ : ℝ) := lt_of_le_of_lt (le_max_right _ _) hΔ
  have hmul : C + 1 < (Δ : ℝ) * (2 - c) := (div_lt_iff₀ hpos).mp hΔC
  let G := completeBipartiteGraph (Fin Δ) (Fin Δ)
  let G' := G.map (⇑(finSumFinEquiv (m := Δ) (n := Δ)))
  have hbound := h (Δ + Δ) G'
  have hiso : G ≃g G' := SimpleGraph.Iso.map (finSumFinEquiv (m := Δ) (n := Δ)) G
  have hrn : G'.richNeighborChromaticIndex.toNat = 2 * Δ - 1 := by
    rw [← SimpleGraph.richNeighborChromaticIndex_congr hiso,
      richNeighborChromaticIndex_completeBipartiteGraph_fin_diag hΔ3, ENat.toNat_natCast]
  have hchi : G'.lineGraph.chromaticNumber.toNat = Δ := by
    rw [← SimpleGraph.chromaticNumber_congr hiso.lineGraph,
      chromaticNumber_lineGraph_completeBipartiteGraph_fin (by omega) (by omega), max_self,
      ENat.toNat_natCast]
  rw [hrn, hchi] at hbound
  have hcast : ((2 * Δ - 1 : ℕ) : ℝ) = 2 * (Δ : ℝ) - 1 := by
    have h1 : 1 ≤ 2 * Δ := by omega
    rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [hcast] at hbound
  linarith

end ExtremalIndex

end Papers.arxiv_2610_21036
