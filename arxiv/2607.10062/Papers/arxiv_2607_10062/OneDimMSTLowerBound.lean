module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Theodore Fung, Csaba D. Tóth, "Bichromatic
   Geometric Spanners", arXiv:2607.10062 (v2), https://arxiv.org/abs/2607.10062v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_10062.Basic
public import Papers.arxiv_2607_10062.OneDimMST

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Tight `7 - ε` Stretch Lower Bound for the 1D Bichromatic MST

This module formalizes the lower-bound construction from "Bichromatic Geometric Spanners"
(`arXiv:2607.10062v2`, Section 5):

* `oneDim_mst_stretch_lower_bound`: constructs an explicit 16-point 4-block configuration on `ℝ`
  showing that for every `ε > 0`, the minimum bichromatic spanning tree fails to achieve stretch
  `7 - ε`.

## Main declarations

* `Papers.arxiv_2607_10062.oneDim_mst_stretch_lower_bound`

## Source correspondence

* Section 5 (`onedim.tex`): `prop:1D` (16-point 4-block lower bound construction).
-/

public section

namespace Papers.arxiv_2607_10062

section BichromaticMSTLowerBound

private theorem dist_eq_sub_of_le_lb {x y : ℝ} (h : x ≤ y) : dist x y = y - x := by
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]

private theorem dist_eq_sub_of_ge_lb {x y : ℝ} (h : y ≤ x) : dist x y = x - y := by
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h)]

private theorem mem_union_of_bipartite_adj_lb {R B : Finset ℝ} {u v : ℝ}
    (h : (bipartitePointGraph R B).Adj u v) :
    u ∈ (R ∪ B : Set ℝ) ∧ v ∈ (R ∪ B : Set ℝ) := by
  rw [bipartitePointGraph_adj] at h; rcases h.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact ⟨Set.mem_union_left _ hu, Set.mem_union_right _ hv⟩
  · exact ⟨Set.mem_union_right _ hu, Set.mem_union_left _ hv⟩

private theorem walk_mem_union_lb {R B : Finset ℝ} {T : SimpleGraph ℝ}
    (hT : T ≤ bipartitePointGraph R B) {u v : ℝ} (hu : u ∈ (R ∪ B : Set ℝ))
    (p : T.Walk u v) : ∀ z ∈ p.support, z ∈ (R ∪ B : Set ℝ) := by
  induction p with
  | nil => intro z hz; rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hu
  | @cons a b c hadj q ih =>
    intro z hz; rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hu
    · exact ih (mem_union_of_bipartite_adj_lb (hT hadj)).2 z hz

private def liftWalkLB {S : Set ℝ} {T : SimpleGraph ℝ} :
    ∀ {u v : ℝ} (hu : u ∈ S) (hv : v ∈ S) (p : T.Walk u v),
      (∀ z ∈ p.support, z ∈ S) → (T.induce S).Walk ⟨u, hu⟩ ⟨v, hv⟩
  | _, _, _, _, .nil, _ => .nil
  | _, _, _, hv, .cons hadj q, hp =>
    have hb : _ ∈ S := hp _ (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _))
    SimpleGraph.Walk.cons (G := T.induce S) (show (T.induce S).Adj ⟨_, _⟩ ⟨_, hb⟩ from hadj)
      (liftWalkLB hb hv q fun z hz => hp z (List.mem_cons_of_mem _ hz))

private theorem liftWalkLB_support_map {S : Set ℝ} {T : SimpleGraph ℝ}
    {u v : ℝ} (hu : u ∈ S) (hv : v ∈ S) (p : T.Walk u v) (hS : ∀ z ∈ p.support, z ∈ S) :
    (liftWalkLB hu hv p hS).support.map Subtype.val = p.support := by
  induction p with
  | nil => rfl
  | cons hadj q ih =>
    simp only [liftWalkLB, SimpleGraph.Walk.support_cons, List.map_cons]
    exact congrArg (_ :: ·) (ih _ hv (fun z hz => hS z (List.mem_cons_of_mem _ hz)))

private theorem liftWalkLB_isPath {S : Set ℝ} {T : SimpleGraph ℝ}
    {u v : ℝ} (hu : u ∈ S) (hv : v ∈ S) (p : T.Walk u v) (hp : p.IsPath)
    (hS : ∀ z ∈ p.support, z ∈ S) :
    (liftWalkLB hu hv p hS).IsPath := by
  rw [SimpleGraph.Walk.isPath_def]
  have hnodup : ((liftWalkLB hu hv p hS).support.map Subtype.val).Nodup := by
    rw [liftWalkLB_support_map]; exact hp.support_nodup
  exact hnodup.of_map Subtype.val

private theorem liftWalkLB_injective {S : Set ℝ} {T : SimpleGraph ℝ}
    {u v : ℝ} (hu : u ∈ S) (hv : v ∈ S) (w1 w2 : T.Walk u v)
    (hw1 : ∀ z ∈ w1.support, z ∈ S) (hw2 : ∀ z ∈ w2.support, z ∈ S)
    (heq : liftWalkLB hu hv w1 hw1 = liftWalkLB hu hv w2 hw2) : w1 = w2 := by
  apply SimpleGraph.Walk.ext_support
  rw [← liftWalkLB_support_map hu hv w1 hw1, ← liftWalkLB_support_map hu hv w2 hw2, heq]

private theorem exists_path_in_tree_lb {R B : Finset ℝ} {T : SimpleGraph ℝ}
    (hTree : (T.induce (R ∪ B : Set ℝ)).IsTree)
    {u v : ℝ} (hu : u ∈ (R ∪ B : Set ℝ)) (hv : v ∈ (R ∪ B : Set ℝ)) :
    ∃ p : T.Walk u v, p.IsPath := by
  obtain ⟨p⟩ := hTree.connected ⟨u, hu⟩ ⟨v, hv⟩; let q := p.toPath
  exact ⟨q.val.map (SimpleGraph.Embedding.induce (R ∪ B : Set ℝ) (G := T)).toHom,
    q.isPath.map (SimpleGraph.Embedding.induce (R ∪ B : Set ℝ) (G := T)).injective⟩

private theorem exists_edge_crossing_cut_lb {V : Type*} {G : SimpleGraph V}
    (C : V → Prop) {u v : V} (hu : C u) (hv : ¬ C v) (p : G.Walk u v) :
    ∃ x y : V, s(x, y) ∈ p.edges ∧ C x ∧ ¬ C y := by
  induction p with
  | nil => exact absurd hu hv
  | @cons a b c hadj q ih =>
    by_cases hb : C b
    · obtain ⟨x, y, hxy, hx, hy⟩ := ih hb hv; exact ⟨x, y, List.mem_cons_of_mem _ hxy, hx, hy⟩
    · exact ⟨a, b, List.mem_cons_self, hu, hb⟩

private noncomputable def ptsR (δ : ℝ) : Fin 8 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => δ / 4
  | ⟨2, _⟩ => δ / 2
  | ⟨3, _⟩ => δ
  | ⟨4, _⟩ => 2 + 2 * δ
  | ⟨5, _⟩ => 2 + 19 / 8 * δ
  | ⟨6, _⟩ => 2 + 23 / 8 * δ
  | ⟨7, _⟩ => 2 + 3 * δ

private noncomputable def ptsB (δ : ℝ) : Fin 8 → ℝ
  | ⟨0, _⟩ => 1 + δ
  | ⟨1, _⟩ => 1 + 9 / 8 * δ
  | ⟨2, _⟩ => 1 + 13 / 8 * δ
  | ⟨3, _⟩ => 1 + 2 * δ
  | ⟨4, _⟩ => 3 + 3 * δ
  | ⟨5, _⟩ => 3 + 13 / 4 * δ
  | ⟨6, _⟩ => 3 + 7 / 2 * δ
  | ⟨7, _⟩ => 3 + 4 * δ

private theorem ptsR_disjoint_ptsB {δ : ℝ} (hδ : 0 < δ) :
    Disjoint (Finset.univ.image (ptsR δ)) (Finset.univ.image (ptsB δ)) := by
  rw [Finset.disjoint_left]; intro x hxR hxB
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxR
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hxB
  have hRi : ptsR δ i ≤ δ ∨ (2 + 2 * δ ≤ ptsR δ i ∧ ptsR δ i ≤ 2 + 3 * δ) := by
    fin_cases i <;> [left; left; left; left; right; right; right; right] <;> dsimp [ptsR] <;>
      first | linarith | exact ⟨by linarith, by linarith⟩
  have hBj : (1 + δ ≤ ptsB δ j ∧ ptsB δ j ≤ 1 + 2 * δ) ∨ 3 + 3 * δ ≤ ptsB δ j := by
    fin_cases j <;> [left; left; left; left; right; right; right; right] <;> dsimp [ptsB] <;>
      first | exact ⟨by linarith, by linarith⟩ | linarith
  rcases hRi with hi | ⟨hi1, hi2⟩ <;> rcases hBj with ⟨hj1, hj2⟩ | hj <;> linarith

private theorem adj_of_unique_closest {R B : Finset ℝ} {T : SimpleGraph ℝ}
    (hMST : IsMinBichromaticSpanningTree R B T) {u v : ℝ}
    (huv : (bipartitePointGraph R B).Adj u v)
    (hmin : ∀ w : ℝ, (bipartitePointGraph R B).Adj u w → w ≠ v → dist u v < dist u w) :
    T.Adj u v := by
  have huv_union := mem_union_of_bipartite_adj_lb huv
  obtain ⟨p, hp⟩ := exists_path_in_tree_lb hMST.2.1 huv_union.1 huv_union.2
  cases p with
  | nil => exact absurd rfl huv.ne
  | @cons _ w _ hadj q =>
    have hdist := mst_path_max hMST huv hp List.mem_cons_self
    by_cases hwv : w = v
    · rwa [hwv] at hadj
    · exact absurd hdist (not_le_of_gt (hmin w (hMST.1 hadj) hwv))

private theorem adj_of_unique_cut_min {R B : Finset ℝ} {T : SimpleGraph ℝ}
    (hMST : IsMinBichromaticSpanningTree R B T) {u v : ℝ}
    (huv : (bipartitePointGraph R B).Adj u v) (C : ℝ → Prop) (hu : C u) (hv : ¬ C v)
    (hmin : ∀ x y : ℝ, (bipartitePointGraph R B).Adj x y → C x → ¬ C y →
      s(x, y) ≠ s(u, v) → dist u v < dist x y) : T.Adj u v := by
  have huv_union := mem_union_of_bipartite_adj_lb huv
  obtain ⟨p, hp⟩ := exists_path_in_tree_lb hMST.2.1 huv_union.1 huv_union.2
  obtain ⟨x, y, hxy, hx, hy⟩ := exists_edge_crossing_cut_lb C hu hv p
  have hadj : T.Adj x y := SimpleGraph.Walk.adj_of_mem_edges p hxy
  have hdist := mst_path_max hMST huv hp hxy
  by_cases heq : s(x, y) = s(u, v)
  · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hadj; exact hadj.symm]
  · exact absurd hdist (not_le_of_gt (hmin x y (hMST.1 hadj) hx hy heq))

private theorem lt_dist_of_lt_or_ge {u v w : ℝ}
    (h1 : w < u → dist u v < u - w) (h2 : u ≤ w → dist u v < w - u) : dist u v < dist u w := by
  rcases lt_or_ge w u with h | h
  · rw [dist_eq_sub_of_ge_lb h.le]; exact h1 h
  · rw [dist_eq_sub_of_le_lb h]; exact h2 h

private theorem lowerBound_adj_BR {δ : ℝ} (hδ : 0 < δ) {T : SimpleGraph ℝ}
    (hMST : IsMinBichromaticSpanningTree (Finset.univ.image (ptsR δ))
      (Finset.univ.image (ptsB δ)) T)
    (j i₀ : Fin 8) (d : ℝ) (hd : dist (ptsB δ j) (ptsR δ i₀) = d) (hne : ptsB δ j ≠ ptsR δ i₀)
    (hmin : ∀ i : Fin 8, i ≠ i₀ → (ptsR δ i < ptsB δ j → d < ptsB δ j - ptsR δ i) ∧
      (ptsB δ j ≤ ptsR δ i → d < ptsR δ i - ptsB δ j)) : T.Adj (ptsB δ j) (ptsR δ i₀) := by
  classical
  refine adj_of_unique_closest hMST ((bipartitePointGraph_adj _ _ _ _).mpr ⟨hne, Or.inr
    ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j),
      Finset.mem_image_of_mem _ (Finset.mem_univ i₀)⟩⟩) fun w hw hwne => ?_
  rcases (bipartitePointGraph_adj _ _ _ w).mp hw with ⟨_, ⟨hjR, _⟩ | ⟨_, hwR⟩⟩
  · exact absurd hjR (Finset.disjoint_right.mp (ptsR_disjoint_ptsB hδ)
      (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hwR
    have hi : i ≠ i₀ := fun h => hwne (congrArg (ptsR δ) h)
    refine lt_dist_of_lt_or_ge (fun h => ?_) (fun h => ?_) <;> rw [hd]
    · exact (hmin i hi).1 h
    · exact (hmin i hi).2 h

private theorem lowerBound_adj_RB {δ : ℝ} (hδ : 0 < δ) {T : SimpleGraph ℝ}
    (hMST : IsMinBichromaticSpanningTree (Finset.univ.image (ptsR δ))
      (Finset.univ.image (ptsB δ)) T)
    (i j₀ : Fin 8) (d : ℝ) (hd : dist (ptsR δ i) (ptsB δ j₀) = d) (hne : ptsR δ i ≠ ptsB δ j₀)
    (hmin : ∀ j : Fin 8, j ≠ j₀ → (ptsB δ j < ptsR δ i → d < ptsR δ i - ptsB δ j) ∧
      (ptsR δ i ≤ ptsB δ j → d < ptsB δ j - ptsR δ i)) : T.Adj (ptsR δ i) (ptsB δ j₀) := by
  classical
  refine adj_of_unique_closest hMST ((bipartitePointGraph_adj _ _ _ _).mpr ⟨hne, Or.inl
    ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i),
      Finset.mem_image_of_mem _ (Finset.mem_univ j₀)⟩⟩) fun w hw hwne => ?_
  rcases (bipartitePointGraph_adj _ _ _ w).mp hw with ⟨_, ⟨_, hwB⟩ | ⟨hiB, _⟩⟩
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hwB
    have hj : j ≠ j₀ := fun h => hwne (congrArg (ptsB δ) h)
    refine lt_dist_of_lt_or_ge (fun h => ?_) (fun h => ?_) <;> rw [hd]
    · exact (hmin j hj).1 h
    · exact (hmin j hj).2 h
  · exact absurd hiB (Finset.disjoint_left.mp (ptsR_disjoint_ptsB hδ)
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

private theorem lowerBound_mst_edges {δ : ℝ} (hδ : 0 < δ) {T : SimpleGraph ℝ}
    (hMST : IsMinBichromaticSpanningTree (Finset.univ.image (ptsR δ))
      (Finset.univ.image (ptsB δ)) T) :
    T.Adj (ptsB δ 1) (ptsR δ 3) ∧ T.Adj (ptsR δ 3) (ptsB δ 2) ∧
      T.Adj (ptsB δ 2) (ptsR δ 4) ∧ T.Adj (ptsR δ 4) (ptsB δ 3) ∧
      T.Adj (ptsB δ 3) (ptsR δ 5) ∧ T.Adj (ptsR δ 5) (ptsB δ 4) ∧
      T.Adj (ptsB δ 4) (ptsR δ 6) := by
  classical
  let R := Finset.univ.image (ptsR δ); let B := Finset.univ.image (ptsB δ)
  have bip_RB : ∀ i j : Fin 8, ptsR δ i ≠ ptsB δ j →
      (bipartitePointGraph R B).Adj (ptsR δ i) (ptsB δ j) := fun i j hne =>
    (bipartitePointGraph_adj R B _ _).mpr
      ⟨hne, Or.inl ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i),
        Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩⟩
  have h1 : T.Adj (ptsB δ 1) (ptsR δ 3) :=
    lowerBound_adj_BR hδ hMST 1 3 (1 + 1 / 8 * δ)
      (by rw [dist_eq_sub_of_ge_lb (by dsimp [ptsB, ptsR]; linarith)]; dsimp [ptsB, ptsR]; ring)
      (by dsimp [ptsB, ptsR]; linarith) fun i hi => by
        fin_cases i <;> dsimp [ptsB, ptsR] at hi ⊢ <;> constructor <;> intro <;>
          first | exact absurd rfl hi | linarith
  have h2 : T.Adj (ptsR δ 3) (ptsB δ 2) := by
    refine adj_of_unique_cut_min hMST (bip_RB 3 2 (by dsimp [ptsR, ptsB]; linarith))
      (· ≤ ptsB δ 1) (by dsimp [ptsR, ptsB]; linarith) (by dsimp [ptsB]; linarith)
      fun x y hxy hx hy hne => ?_
    have hlt_xy : x < y := lt_of_le_of_lt hx (not_le.mp hy)
    rw [dist_eq_sub_of_le_lb (by dsimp [ptsR, ptsB]; linarith), dist_eq_sub_of_le_lb hlt_xy.le]
    rcases (bipartitePointGraph_adj R B x y).mp hxy with ⟨_, ⟨hxR, hyB⟩ | ⟨hxB, hyR⟩⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxR
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyB
      have hi : ptsR δ i ≤ ptsR δ 3 := by fin_cases i <;> dsimp [ptsR, ptsB] at hx ⊢ <;> linarith
      have hj : ptsB δ 2 ≤ ptsB δ j := by fin_cases j <;> dsimp [ptsB] at hy ⊢ <;> linarith
      rcases eq_or_lt_of_le hi with h1' | h1' <;> rcases eq_or_lt_of_le hj with h2' | h2'
      · exact absurd (by rw [h1', h2']) hne
      all_goals dsimp [ptsR, ptsB] at h1' h2' ⊢; linarith
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxB
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hyR
      have hi : ptsR δ 4 ≤ ptsR δ i := by fin_cases i <;> dsimp [ptsR, ptsB] at hy ⊢ <;> linarith
      dsimp [ptsR, ptsB] at hx hi ⊢; linarith
  have h3 : T.Adj (ptsB δ 2) (ptsR δ 4) :=
    lowerBound_adj_BR hδ hMST 2 4 (1 + 3 / 8 * δ)
      (by rw [dist_eq_sub_of_le_lb (by dsimp [ptsB, ptsR]; linarith)]; dsimp [ptsB, ptsR]; ring)
      (by dsimp [ptsB, ptsR]; linarith) fun i hi => by
        fin_cases i <;> dsimp [ptsB, ptsR] at hi ⊢ <;> constructor <;> intro <;>
          first | exact absurd rfl hi | linarith
  have h4 : T.Adj (ptsR δ 4) (ptsB δ 3) :=
    (lowerBound_adj_BR hδ hMST 3 4 1
      (by rw [dist_eq_sub_of_le_lb (by dsimp [ptsB, ptsR]; linarith)]; dsimp [ptsB, ptsR]; ring)
      (by dsimp [ptsB, ptsR]; linarith) fun i hi => by
        fin_cases i <;> dsimp [ptsB, ptsR] at hi ⊢ <;> constructor <;> intro <;>
          first | exact absurd rfl hi | linarith).symm
  have h5 : T.Adj (ptsB δ 3) (ptsR δ 5) :=
    (lowerBound_adj_RB hδ hMST 5 3 (1 + 3 / 8 * δ)
      (by rw [dist_eq_sub_of_ge_lb (by dsimp [ptsR, ptsB]; linarith)]; dsimp [ptsR, ptsB]; ring)
      (by dsimp [ptsR, ptsB]; linarith) fun j hj => by
        fin_cases j <;> dsimp [ptsR, ptsB] at hj ⊢ <;> constructor <;> intro <;>
          first | exact absurd rfl hj | linarith).symm
  have h6 : T.Adj (ptsR δ 5) (ptsB δ 4) := by
    refine adj_of_unique_cut_min hMST (bip_RB 5 4 (by dsimp [ptsR, ptsB]; linarith))
      (· ≤ ptsR δ 5) le_rfl (by dsimp [ptsB, ptsR]; linarith) fun x y hxy hx hy hne => ?_
    have hlt_xy : x < y := lt_of_le_of_lt hx (not_le.mp hy)
    rw [dist_eq_sub_of_le_lb (by dsimp [ptsR, ptsB]; linarith), dist_eq_sub_of_le_lb hlt_xy.le]
    rcases (bipartitePointGraph_adj R B x y).mp hxy with ⟨_, ⟨hxR, hyB⟩ | ⟨hxB, hyR⟩⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxR
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyB
      have hj : ptsB δ 4 ≤ ptsB δ j := by fin_cases j <;> dsimp [ptsR, ptsB] at hy ⊢ <;> linarith
      rcases eq_or_lt_of_le hx with h1' | h1' <;> rcases eq_or_lt_of_le hj with h2' | h2'
      · exact absurd (by rw [h1', h2']) hne
      all_goals dsimp [ptsR, ptsB] at h1' h2' ⊢; linarith
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxB
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hyR
      have hj : ptsB δ j ≤ ptsB δ 3 := by fin_cases j <;> dsimp [ptsR, ptsB] at hx ⊢ <;> linarith
      have hi : ptsR δ 6 ≤ ptsR δ i := by fin_cases i <;> dsimp [ptsR] at hy ⊢ <;> linarith
      dsimp [ptsR, ptsB] at hj hi ⊢; linarith
  have h7 : T.Adj (ptsB δ 4) (ptsR δ 6) :=
    (lowerBound_adj_RB hδ hMST 6 4 (1 + 1 / 8 * δ)
      (by rw [dist_eq_sub_of_le_lb (by dsimp [ptsR, ptsB]; linarith)]; dsimp [ptsR, ptsB]; ring)
      (by dsimp [ptsR, ptsB]; linarith) fun j hj => by
        fin_cases j <;> dsimp [ptsR, ptsB] at hj ⊢ <;> constructor <;> intro <;>
          first | exact absurd rfl hj | linarith).symm
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- For every `ε > 0`, there exist nonempty disjoint `R, B : Finset ℝ` (the 16-point 4-block
configuration) such that in every minimum bichromatic spanning tree `T`, some bichromatic pair
`(a, b)` has `walkWeight dist p ≥ (7 - ε) * dist a b` for every walk `p : T.Walk a b`, and hence
`T` is not a Euclidean `(7 - ε)`-spanner. -/
theorem oneDim_mst_stretch_lower_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ R B : Finset ℝ, Disjoint R B ∧ R.Nonempty ∧ B.Nonempty ∧
      ∀ T : SimpleGraph ℝ, IsMinBichromaticSpanningTree R B T →
        (∃ a ∈ B, ∃ b ∈ R, (bipartitePointGraph R B).Adj a b ∧
          ∀ p : T.Walk a b, (7 - ε) * dist a b ≤ walkWeight dist p) ∧
        ¬ IsEuclideanSpanner (bipartitePointGraph R B) T (7 - ε) := by
  classical
  let δ : ℝ := min (ε / 14) (1 / 100)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_eps : δ ≤ ε / 14 := min_le_left _ _
  let R : Finset ℝ := Finset.univ.image (ptsR δ); let B : Finset ℝ := Finset.univ.image (ptsB δ)
  have hR_ne : R.Nonempty := ⟨ptsR δ 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  have hB_ne : B.Nonempty := ⟨ptsB δ 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  have hdisj : Disjoint R B := ptsR_disjoint_ptsB hδ
  refine ⟨R, B, hdisj, hR_ne, hB_ne, fun T hMST => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := lowerBound_mst_edges hδ hMST
  have ha1_B : ptsB δ 1 ∈ B := Finset.mem_image_of_mem _ (Finset.mem_univ 1)
  have hb2_R : ptsR δ 6 ∈ R := Finset.mem_image_of_mem _ (Finset.mem_univ 6)
  let P : T.Walk (ptsB δ 1) (ptsR δ 6) :=
    .cons h1 (.cons h2 (.cons h3 (.cons h4 (.cons h5 (.cons h6 (.cons h7 SimpleGraph.Walk.nil))))))
  have hP_path : P.IsPath := by
    dsimp only [P]; rw [SimpleGraph.Walk.isPath_def]
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true,
      and_true]
    dsimp only [ptsR, ptsB]; repeat' constructor
    all_goals intro h; linarith
  have hP_union : ∀ z ∈ P.support, z ∈ (R ∪ B : Set ℝ) :=
    walk_mem_union_lb hMST.1 (Set.mem_union_right _ ha1_B) P
  let PS : (T.induce (R ∪ B : Set ℝ)).Path ⟨ptsB δ 1, Set.mem_union_right _ ha1_B⟩
      ⟨ptsR δ 6, Set.mem_union_left _ hb2_R⟩ :=
    ⟨liftWalkLB (Set.mem_union_right _ ha1_B) (Set.mem_union_left _ hb2_R) P hP_union,
      liftWalkLB_isPath (Set.mem_union_right _ ha1_B) (Set.mem_union_left _ hb2_R)
        P hP_path hP_union⟩
  have hP_weight : walkWeight dist P = 7 + 9 / 4 * δ := by
    dsimp only [P]; simp only [walkWeight_cons, walkWeight_nil, add_zero]
    rw [dist_eq_sub_of_ge_lb (by dsimp [ptsB, ptsR]; linarith),
      dist_eq_sub_of_le_lb (by dsimp [ptsR, ptsB]; linarith),
      dist_eq_sub_of_le_lb (by dsimp [ptsB, ptsR]; linarith),
      dist_eq_sub_of_ge_lb (by dsimp [ptsR, ptsB]; linarith),
      dist_eq_sub_of_le_lb (by dsimp [ptsB, ptsR]; linarith),
      dist_eq_sub_of_le_lb (by dsimp [ptsR, ptsB]; linarith),
      dist_eq_sub_of_ge_lb (by dsimp [ptsB, ptsR]; linarith)]
    dsimp only [ptsR, ptsB]; ring
  have hab_bip : (bipartitePointGraph R B).Adj (ptsB δ 1) (ptsR δ 6) :=
    (bipartitePointGraph_adj R B _ _).mpr ⟨by dsimp [ptsB, ptsR]; linarith, Or.inr ⟨ha1_B, hb2_R⟩⟩
  have hdist_ab : dist (ptsB δ 1) (ptsR δ 6) = 1 + 7 / 4 * δ := by
    rw [dist_eq_sub_of_le_lb (by dsimp [ptsB, ptsR]; linarith)]; dsimp only [ptsB, ptsR]; ring
  have hstretch_le : (7 - ε) * dist (ptsB δ 1) (ptsR δ 6) ≤ 7 := by
    rw [hdist_ab]
    by_cases h7' : 7 ≤ ε
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h7') (by positivity))
        (by norm_num)
    · push Not at h7'; have hpos1 : 0 < 7 - ε := sub_pos.mpr h7'
      have hle2 : 1 + 7 / 4 * δ ≤ 1 + ε / 7 := by linarith
      calc (7 - ε) * (1 + 7 / 4 * δ) ≤ (7 - ε) * (1 + ε / 7) :=
            mul_le_mul_of_nonneg_left hle2 hpos1.le
        _ = 7 - ε ^ 2 / 7 := by ring
        _ ≤ 7 := by linarith [sq_nonneg ε]
  have hwalk_gt : ∀ q : T.Walk (ptsB δ 1) (ptsR δ 6), 7 < walkWeight dist q := by
    intro q; have hle_path := walkWeight_toPath_le dist (fun _ _ => dist_nonneg) q
    have hq_union : ∀ z ∈ q.toPath.val.support, z ∈ (R ∪ B : Set ℝ) :=
      walk_mem_union_lb hMST.1 (Set.mem_union_right _ ha1_B) q.toPath.val
    let qS : (T.induce (R ∪ B : Set ℝ)).Path ⟨ptsB δ 1, Set.mem_union_right _ ha1_B⟩
        ⟨ptsR δ 6, Set.mem_union_left _ hb2_R⟩ :=
      ⟨liftWalkLB (Set.mem_union_right _ ha1_B) (Set.mem_union_left _ hb2_R)
          q.toPath.val hq_union,
        liftWalkLB_isPath (Set.mem_union_right _ ha1_B) (Set.mem_union_left _ hb2_R)
          q.toPath.val q.toPath.isPath hq_union⟩
    have huniq := Subtype.ext_iff.mp
      ((hMST.2.1.isAcyclic.subsingleton_path
        ⟨ptsB δ 1, Set.mem_union_right _ ha1_B⟩ ⟨ptsR δ 6, Set.mem_union_left _ hb2_R⟩).elim qS PS)
    have hval_eq : q.toPath.val = P :=
      liftWalkLB_injective (Set.mem_union_right _ ha1_B) (Set.mem_union_left _ hb2_R)
        q.toPath.val P hq_union hP_union huniq
    rw [hval_eq, hP_weight] at hle_path; linarith
  refine ⟨⟨ptsB δ 1, ha1_B, ptsR δ 6, hb2_R, hab_bip,
    fun q => le_trans hstretch_le (hwalk_gt q).le⟩, fun hsp => ?_⟩
  obtain ⟨q, hq⟩ := hsp.2 hab_bip
  exact absurd (le_trans hq hstretch_le) (not_le_of_gt (hwalk_gt q))

end BichromaticMSTLowerBound

end Papers.arxiv_2607_10062

end
