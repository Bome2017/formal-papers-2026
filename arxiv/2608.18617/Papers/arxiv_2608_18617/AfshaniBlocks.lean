module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryoma Aoshima, Takashi Horiyama, Atsuki
   Nagao, Fumiya Sakamoto, Hibiki Sato, Kazuhisa Seto, Karin Umebayashi, "Hardness of Forcing
   Unique Perfect Matchings in Bipartite Graphs of Maximum Degree 3", arXiv:2608.18617,
   https://arxiv.org/abs/2608.18617. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18617.AfshaniGadget
import CslibFrontier.Computability.Complexity.Problems.Graph.Matching.Positions
import Mathlib.Data.List.GetD

/-!
# Block Dichotomy, Alternating Swaps, and Matching Projection on `chainGraph` (`arXiv:2608.18617`)

Establishes exact neighbor characterizations, inactive-block uniqueness, active-block `K_{2,2}`
alternating swaps, chain link propagation, and perfect-matching projection `projPM` on
`AfshaniGadget.chainGraph`.
-/

public section

namespace Papers.arxiv_2608_18617

open _root_.SimpleGraph PaperLib Cslib.Complexity

namespace AfshaniGadget

private theorem mod8_false {a b : ℕ} (h : a = b) (hne : a % 8 ≠ b % 8) : False :=
  hne (congrArg (· % 8) h)

private theorem ne_of_mod8 {a b : ℕ} (hne : a % 8 ≠ b % 8) : a ≠ b :=
  fun h ↦ hne (congrArg (· % 8) h)

/-! ### Exact neighbor characterizations inside gadget blocks -/

theorem chainGraph_adj_gy1 {G : Graph} {edges : List (ℕ × ℕ)} {r i t : ℕ}
    (hi : i < G.edgeList.length)
    (hm : inMatchingBool edges (G.edgeList.getD i (0, 0)) = false) (ht : t < r)
    {y : { w // w ∈ (chainGraph G edges r).vertices }} :
    (chainGraph G edges r).induced.Adj
        ⟨gy1 (i * r + t), mem_chainGraph_vertices.mpr
          (Or.inr ⟨i, hi, hm, t, ht, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩)⟩ y ↔
      y.val = (if t = 0 then origV (G.edgeList.getD i (0, 0)).1 else gx3 (i * r + (t - 1))) ∨
        y.val = gx1 (i * r + t) := by
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
  dsimp only
  constructor
  · rintro ⟨_, hed | hed⟩
    · obtain ⟨j, _, ⟨_, hp⟩ | ⟨_, ⟨t', _, hcase⟩ | hlast⟩⟩ := mem_chainGraph_edges.mp hed
      · obtain ⟨h1, _⟩ := Prod.mk.inj hp
        exact (mod8_false h1 (by rw [origV_mod, gy1_mod]; omega)).elim
      · rcases hcase with hp | hp | hp | hp | hp | hp | hp <;> obtain ⟨h1, _⟩ := Prod.mk.inj hp
        · split_ifs at h1 <;>
            exact (mod8_false h1 (by simp only [origV_mod, gx3_mod, gy1_mod]; omega)).elim
        all_goals exact (mod8_false h1
          (by simp only [gx1_mod, gx2_mod, gx3_mod, gy1_mod]; omega)).elim
      · obtain ⟨h1, _⟩ := Prod.mk.inj hlast
        exact (mod8_false h1 (by rw [gx3_mod, gy1_mod]; omega)).elim
    · obtain ⟨j, _, ⟨_, hp⟩ | ⟨_, ⟨t', ht', hcase⟩ | hlast⟩⟩ := mem_chainGraph_edges.mp hed
      · obtain ⟨_, h2⟩ := Prod.mk.inj hp
        exact (mod8_false h2 (by rw [origV_mod, gy1_mod]; omega)).elim
      · rcases hcase with hp | hp | hp | hp | hp | hp | hp <;> obtain ⟨h1, h2⟩ := Prod.mk.inj hp
        · have hmul : j * r + t' = i * r + t := gy1_inj h2.symm
          have hj_eq : j = i :=
            (chain_coord_div j ht').1.symm.trans (hmul ▸ (chain_coord_div i ht).1)
          have ht'_eq : t' = t := by subst hj_eq; omega
          subst hj_eq ht'_eq
          exact Or.inl h1
        · exact Or.inr (h1.trans (congrArg gx1 (gy1_inj h2.symm)))
        all_goals exact (mod8_false h2
          (by simp only [gy1_mod, gy2_mod, gy3_mod]; omega)).elim
      · obtain ⟨_, h2⟩ := Prod.mk.inj hlast
        exact (mod8_false h2 (by rw [origV_mod, gy1_mod]; omega)).elim
  · rintro (hy | hy)
    · refine ⟨by
        rw [hy]; by_cases ht0 : t = 0
        · rw [ite_eq_left ht0]; exact ne_of_mod8 (by rw [gy1_mod, origV_mod]; omega)
        · rw [ite_eq_right ht0]; exact ne_of_mod8 (by rw [gy1_mod, gx3_mod]; omega),
        Or.inr (mem_chainGraph_edges.mpr ⟨i, hi, Or.inr ⟨hm, Or.inl ⟨t, ht,
          Or.inl (Prod.ext hy rfl)⟩⟩⟩)⟩
    · exact ⟨by rw [hy]; exact ne_of_mod8 (by rw [gy1_mod, gx1_mod]; omega),
        Or.inr (mem_chainGraph_edges.mpr ⟨i, hi, Or.inr ⟨hm, Or.inl ⟨t, ht,
          Or.inr (Or.inl (Prod.ext hy rfl))⟩⟩⟩)⟩

theorem chainGraph_adj_gy2 {G : Graph} {edges : List (ℕ × ℕ)} {r i t : ℕ}
    (hi : i < G.edgeList.length)
    (hm : inMatchingBool edges (G.edgeList.getD i (0, 0)) = false) (ht : t < r)
    {y : { w // w ∈ (chainGraph G edges r).vertices }} :
    (chainGraph G edges r).induced.Adj
        ⟨gy2 (i * r + t), mem_chainGraph_vertices.mpr
          (Or.inr ⟨i, hi, hm, t, ht, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩)⟩ y ↔
      y.val = gx1 (i * r + t) ∨ y.val = gx2 (i * r + t) := by
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
  dsimp only
  constructor
  · rintro ⟨_, hed | hed⟩
    · obtain ⟨j, _, ⟨_, hp⟩ | ⟨_, ⟨t', _, hcase⟩ | hlast⟩⟩ := mem_chainGraph_edges.mp hed
      · obtain ⟨h1, _⟩ := Prod.mk.inj hp
        exact (mod8_false h1 (by rw [origV_mod, gy2_mod]; omega)).elim
      · rcases hcase with hp | hp | hp | hp | hp | hp | hp <;> obtain ⟨h1, _⟩ := Prod.mk.inj hp
        · split_ifs at h1 <;>
            exact (mod8_false h1 (by simp only [origV_mod, gx3_mod, gy2_mod]; omega)).elim
        all_goals exact (mod8_false h1
          (by simp only [gx1_mod, gx2_mod, gx3_mod, gy2_mod]; omega)).elim
      · obtain ⟨h1, _⟩ := Prod.mk.inj hlast
        exact (mod8_false h1 (by rw [gx3_mod, gy2_mod]; omega)).elim
    · obtain ⟨j, _, ⟨_, hp⟩ | ⟨_, ⟨t', _, hcase⟩ | hlast⟩⟩ := mem_chainGraph_edges.mp hed
      · obtain ⟨_, h2⟩ := Prod.mk.inj hp
        exact (mod8_false h2 (by rw [origV_mod, gy2_mod]; omega)).elim
      · rcases hcase with hp | hp | hp | hp | hp | hp | hp <;> obtain ⟨h1, h2⟩ := Prod.mk.inj hp
        · exact (mod8_false h2 (by rw [gy1_mod, gy2_mod]; omega)).elim
        · exact (mod8_false h2 (by rw [gy1_mod, gy2_mod]; omega)).elim
        · exact Or.inl (h1.trans (congrArg gx1 (gy2_inj h2.symm)))
        · exact (mod8_false h2 (by rw [gy3_mod, gy2_mod]; omega)).elim
        · exact Or.inr (h1.trans (congrArg gx2 (gy2_inj h2.symm)))
        · exact (mod8_false h2 (by rw [gy3_mod, gy2_mod]; omega)).elim
        · exact (mod8_false h2 (by rw [gy3_mod, gy2_mod]; omega)).elim
      · obtain ⟨_, h2⟩ := Prod.mk.inj hlast
        exact (mod8_false h2 (by rw [origV_mod, gy2_mod]; omega)).elim
  · rintro (hy | hy)
    · exact ⟨by rw [hy]; exact ne_of_mod8 (by rw [gy2_mod, gx1_mod]; omega),
        Or.inr (mem_chainGraph_edges.mpr ⟨i, hi, Or.inr ⟨hm, Or.inl ⟨t, ht,
          Or.inr (Or.inr (Or.inl (Prod.ext hy rfl)))⟩⟩⟩)⟩
    · exact ⟨by rw [hy]; exact ne_of_mod8 (by rw [gy2_mod, gx2_mod]; omega),
        Or.inr (mem_chainGraph_edges.mpr ⟨i, hi, Or.inr ⟨hm, Or.inl ⟨t, ht,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Prod.ext hy rfl)))))⟩⟩⟩)⟩

theorem chainGraph_adj_gy3 {G : Graph} {edges : List (ℕ × ℕ)} {r i t : ℕ}
    (hi : i < G.edgeList.length)
    (hm : inMatchingBool edges (G.edgeList.getD i (0, 0)) = false) (ht : t < r)
    {y : { w // w ∈ (chainGraph G edges r).vertices }} :
    (chainGraph G edges r).induced.Adj
        ⟨gy3 (i * r + t), mem_chainGraph_vertices.mpr
          (Or.inr ⟨i, hi, hm, t, ht, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩)⟩ y ↔
      y.val = gx1 (i * r + t) ∨ y.val = gx2 (i * r + t) ∨ y.val = gx3 (i * r + t) := by
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
  dsimp only
  constructor
  · rintro ⟨_, hed | hed⟩
    · obtain ⟨j, _, ⟨_, hp⟩ | ⟨_, ⟨t', _, hcase⟩ | hlast⟩⟩ := mem_chainGraph_edges.mp hed
      · obtain ⟨h1, _⟩ := Prod.mk.inj hp
        exact (mod8_false h1 (by rw [origV_mod, gy3_mod]; omega)).elim
      · rcases hcase with hp | hp | hp | hp | hp | hp | hp <;> obtain ⟨h1, _⟩ := Prod.mk.inj hp
        · split_ifs at h1 <;>
            exact (mod8_false h1 (by simp only [origV_mod, gx3_mod, gy3_mod]; omega)).elim
        all_goals exact (mod8_false h1
          (by simp only [gx1_mod, gx2_mod, gx3_mod, gy3_mod]; omega)).elim
      · obtain ⟨h1, _⟩ := Prod.mk.inj hlast
        exact (mod8_false h1 (by rw [gx3_mod, gy3_mod]; omega)).elim
    · obtain ⟨j, _, ⟨_, hp⟩ | ⟨_, ⟨t', _, hcase⟩ | hlast⟩⟩ := mem_chainGraph_edges.mp hed
      · obtain ⟨_, h2⟩ := Prod.mk.inj hp
        exact (mod8_false h2 (by rw [origV_mod, gy3_mod]; omega)).elim
      · rcases hcase with hp | hp | hp | hp | hp | hp | hp <;> obtain ⟨h1, h2⟩ := Prod.mk.inj hp
        · exact (mod8_false h2 (by rw [gy1_mod, gy3_mod]; omega)).elim
        · exact (mod8_false h2 (by rw [gy1_mod, gy3_mod]; omega)).elim
        · exact (mod8_false h2 (by rw [gy2_mod, gy3_mod]; omega)).elim
        · exact Or.inl (h1.trans (congrArg gx1 (gy3_inj h2.symm)))
        · exact (mod8_false h2 (by rw [gy2_mod, gy3_mod]; omega)).elim
        · exact Or.inr (Or.inl (h1.trans (congrArg gx2 (gy3_inj h2.symm))))
        · exact Or.inr (Or.inr (h1.trans (congrArg gx3 (gy3_inj h2.symm))))
      · obtain ⟨_, h2⟩ := Prod.mk.inj hlast
        exact (mod8_false h2 (by rw [origV_mod, gy3_mod]; omega)).elim
  · rintro (hy | hy | hy)
    · exact ⟨by rw [hy]; exact ne_of_mod8 (by rw [gy3_mod, gx1_mod]; omega),
        Or.inr (mem_chainGraph_edges.mpr ⟨i, hi, Or.inr ⟨hm, Or.inl ⟨t, ht,
          Or.inr (Or.inr (Or.inr (Or.inl (Prod.ext hy rfl))))⟩⟩⟩)⟩
    · exact ⟨by rw [hy]; exact ne_of_mod8 (by rw [gy3_mod, gx2_mod]; omega),
        Or.inr (mem_chainGraph_edges.mpr ⟨i, hi, Or.inr ⟨hm, Or.inl ⟨t, ht,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Prod.ext hy rfl))))))⟩⟩⟩)⟩
    · exact ⟨by rw [hy]; exact ne_of_mod8 (by rw [gy3_mod, gx3_mod]; omega),
        Or.inr (mem_chainGraph_edges.mpr ⟨i, hi, Or.inr ⟨hm, Or.inl ⟨t, ht,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Prod.ext hy rfl))))))⟩⟩⟩)⟩

theorem chainGraph_adj_gx1 {G : Graph} {edges : List (ℕ × ℕ)} {r i t : ℕ}
    (hi : i < G.edgeList.length)
    (hm : inMatchingBool edges (G.edgeList.getD i (0, 0)) = false) (ht : t < r)
    {y : { w // w ∈ (chainGraph G edges r).vertices }} :
    (chainGraph G edges r).induced.Adj
        ⟨gx1 (i * r + t), mem_chainGraph_vertices.mpr
          (Or.inr ⟨i, hi, hm, t, ht, Or.inl rfl⟩)⟩ y ↔
      y.val = gy1 (i * r + t) ∨ y.val = gy2 (i * r + t) ∨ y.val = gy3 (i * r + t) := by
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
  dsimp only
  constructor
  · rintro ⟨_, hed | hed⟩
    · obtain ⟨j, _, ⟨_, hp⟩ | ⟨_, ⟨t', _, hcase⟩ | hlast⟩⟩ := mem_chainGraph_edges.mp hed
      · obtain ⟨h1, _⟩ := Prod.mk.inj hp
        exact (mod8_false h1 (by rw [origV_mod, gx1_mod]; omega)).elim
      · rcases hcase with hp | hp | hp | hp | hp | hp | hp <;> obtain ⟨h1, h2⟩ := Prod.mk.inj hp
        · split_ifs at h1 <;>
            exact (mod8_false h1 (by simp only [origV_mod, gx3_mod, gx1_mod]; omega)).elim
        · exact Or.inl (h2.trans (congrArg gy1 (gx1_inj h1.symm)))
        · exact Or.inr (Or.inl (h2.trans (congrArg gy2 (gx1_inj h1.symm))))
        · exact Or.inr (Or.inr (h2.trans (congrArg gy3 (gx1_inj h1.symm))))
        all_goals exact (mod8_false h1
          (by simp only [gx1_mod, gx2_mod, gx3_mod]; omega)).elim
      · obtain ⟨h1, _⟩ := Prod.mk.inj hlast
        exact (mod8_false h1 (by rw [gx3_mod, gx1_mod]; omega)).elim
    · obtain ⟨j, _, ⟨_, hp⟩ | ⟨_, ⟨t', _, hcase⟩ | hlast⟩⟩ := mem_chainGraph_edges.mp hed
      · obtain ⟨_, h2⟩ := Prod.mk.inj hp
        exact (mod8_false h2 (by rw [origV_mod, gx1_mod]; omega)).elim
      · rcases hcase with hp | hp | hp | hp | hp | hp | hp <;> obtain ⟨_, h2⟩ := Prod.mk.inj hp <;>
          exact (mod8_false h2
            (by simp only [gx1_mod, gy1_mod, gy2_mod, gy3_mod]; omega)).elim
      · obtain ⟨_, h2⟩ := Prod.mk.inj hlast
        exact (mod8_false h2 (by rw [origV_mod, gx1_mod]; omega)).elim
  · rintro (hy | hy | hy)
    · exact ⟨by rw [hy]; exact ne_of_mod8 (by rw [gx1_mod, gy1_mod]; omega),
        Or.inl (mem_chainGraph_edges.mpr ⟨i, hi, Or.inr ⟨hm, Or.inl ⟨t, ht,
          Or.inr (Or.inl (Prod.ext rfl hy))⟩⟩⟩)⟩
    · exact ⟨by rw [hy]; exact ne_of_mod8 (by rw [gx1_mod, gy2_mod]; omega),
        Or.inl (mem_chainGraph_edges.mpr ⟨i, hi, Or.inr ⟨hm, Or.inl ⟨t, ht,
          Or.inr (Or.inr (Or.inl (Prod.ext rfl hy)))⟩⟩⟩)⟩
    · exact ⟨by rw [hy]; exact ne_of_mod8 (by rw [gx1_mod, gy3_mod]; omega),
        Or.inl (mem_chainGraph_edges.mpr ⟨i, hi, Or.inr ⟨hm, Or.inl ⟨t, ht,
          Or.inr (Or.inr (Or.inr (Or.inl (Prod.ext rfl hy))))⟩⟩⟩)⟩

theorem chainGraph_adj_gx2 {G : Graph} {edges : List (ℕ × ℕ)} {r i t : ℕ}
    (hi : i < G.edgeList.length)
    (hm : inMatchingBool edges (G.edgeList.getD i (0, 0)) = false) (ht : t < r)
    {y : { w // w ∈ (chainGraph G edges r).vertices }} :
    (chainGraph G edges r).induced.Adj
        ⟨gx2 (i * r + t), mem_chainGraph_vertices.mpr
          (Or.inr ⟨i, hi, hm, t, ht, Or.inr (Or.inl rfl)⟩)⟩ y ↔
      y.val = gy2 (i * r + t) ∨ y.val = gy3 (i * r + t) := by
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
  dsimp only
  constructor
  · rintro ⟨_, hed | hed⟩
    · obtain ⟨j, _, ⟨_, hp⟩ | ⟨_, ⟨t', _, hcase⟩ | hlast⟩⟩ := mem_chainGraph_edges.mp hed
      · obtain ⟨h1, _⟩ := Prod.mk.inj hp
        exact (mod8_false h1 (by rw [origV_mod, gx2_mod]; omega)).elim
      · rcases hcase with hp | hp | hp | hp | hp | hp | hp <;> obtain ⟨h1, h2⟩ := Prod.mk.inj hp
        · split_ifs at h1 <;>
            exact (mod8_false h1 (by simp only [origV_mod, gx3_mod, gx2_mod]; omega)).elim
        · exact (mod8_false h1 (by rw [gx1_mod, gx2_mod]; omega)).elim
        · exact (mod8_false h1 (by rw [gx1_mod, gx2_mod]; omega)).elim
        · exact (mod8_false h1 (by rw [gx1_mod, gx2_mod]; omega)).elim
        · exact Or.inl (h2.trans (congrArg gy2 (gx2_inj h1.symm)))
        · exact Or.inr (h2.trans (congrArg gy3 (gx2_inj h1.symm)))
        · exact (mod8_false h1 (by rw [gx3_mod, gx2_mod]; omega)).elim
      · obtain ⟨h1, _⟩ := Prod.mk.inj hlast
        exact (mod8_false h1 (by rw [gx3_mod, gx2_mod]; omega)).elim
    · obtain ⟨j, _, ⟨_, hp⟩ | ⟨_, ⟨t', _, hcase⟩ | hlast⟩⟩ := mem_chainGraph_edges.mp hed
      · obtain ⟨_, h2⟩ := Prod.mk.inj hp
        exact (mod8_false h2 (by rw [origV_mod, gx2_mod]; omega)).elim
      · rcases hcase with hp | hp | hp | hp | hp | hp | hp <;> obtain ⟨_, h2⟩ := Prod.mk.inj hp <;>
          exact (mod8_false h2
            (by simp only [gx2_mod, gy1_mod, gy2_mod, gy3_mod]; omega)).elim
      · obtain ⟨_, h2⟩ := Prod.mk.inj hlast
        exact (mod8_false h2 (by rw [origV_mod, gx2_mod]; omega)).elim
  · rintro (hy | hy)
    · exact ⟨by rw [hy]; exact ne_of_mod8 (by rw [gx2_mod, gy2_mod]; omega),
        Or.inl (mem_chainGraph_edges.mpr ⟨i, hi, Or.inr ⟨hm, Or.inl ⟨t, ht,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Prod.ext rfl hy)))))⟩⟩⟩)⟩
    · exact ⟨by rw [hy]; exact ne_of_mod8 (by rw [gx2_mod, gy3_mod]; omega),
        Or.inl (mem_chainGraph_edges.mpr ⟨i, hi, Or.inr ⟨hm, Or.inl ⟨t, ht,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Prod.ext rfl hy))))))⟩⟩⟩)⟩

theorem chainGraph_adj_gx3 {G : Graph} {edges : List (ℕ × ℕ)} {r i t : ℕ}
    (hr : 0 < r) (hi : i < G.edgeList.length)
    (hm : inMatchingBool edges (G.edgeList.getD i (0, 0)) = false) (ht : t < r)
    {y : { w // w ∈ (chainGraph G edges r).vertices }} :
    (chainGraph G edges r).induced.Adj
        ⟨gx3 (i * r + t), mem_chainGraph_vertices.mpr
          (Or.inr ⟨i, hi, hm, t, ht, Or.inr (Or.inr (Or.inl rfl))⟩)⟩ y ↔
      y.val = gy3 (i * r + t) ∨
        y.val = (if t + 1 < r then gy1 (i * r + (t + 1))
          else origV (G.edgeList.getD i (0, 0)).2) := by
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
  dsimp only
  constructor
  · rintro ⟨_, hed | hed⟩
    · obtain ⟨j, _, ⟨_, hp⟩ | ⟨_, ⟨t', ht', hcase⟩ | hlast⟩⟩ := mem_chainGraph_edges.mp hed
      · obtain ⟨h1, _⟩ := Prod.mk.inj hp
        exact (mod8_false h1 (by rw [origV_mod, gx3_mod]; omega)).elim
      · rcases hcase with hp | hp | hp | hp | hp | hp | hp <;> obtain ⟨h1, h2⟩ := Prod.mk.inj hp
        · by_cases ht'0 : t' = 0
          · rw [ite_eq_left ht'0] at h1
            exact (mod8_false h1 (by rw [origV_mod, gx3_mod]; omega)).elim
          · rw [ite_eq_right ht'0] at h1
            have hmul : j * r + (t' - 1) = i * r + t := gx3_inj h1.symm
            have hj_eq : j = i :=
              (chain_coord_div j (by omega : t' - 1 < r)).1.symm.trans
                (hmul ▸ (chain_coord_div i ht).1)
            have ht'_eq : t' = t + 1 := by subst hj_eq; omega
            subst hj_eq ht'_eq
            have hlt : t + 1 < r := ht'
            exact Or.inr (by rw [ite_eq_left hlt]; exact h2)
        · exact (mod8_false h1 (by rw [gx1_mod, gx3_mod]; omega)).elim
        · exact (mod8_false h1 (by rw [gx1_mod, gx3_mod]; omega)).elim
        · exact (mod8_false h1 (by rw [gx1_mod, gx3_mod]; omega)).elim
        · exact (mod8_false h1 (by rw [gx2_mod, gx3_mod]; omega)).elim
        · exact (mod8_false h1 (by rw [gx2_mod, gx3_mod]; omega)).elim
        · exact Or.inl (h2.trans (congrArg gy3 (gx3_inj h1.symm)))
      · obtain ⟨h1, h2⟩ := Prod.mk.inj hlast
        have hmul : j * r + (r - 1) = i * r + t := gx3_inj h1.symm
        have hj_eq : j = i :=
          (chain_coord_div j (by omega : r - 1 < r)).1.symm.trans
            (hmul ▸ (chain_coord_div i ht).1)
        subst hj_eq
        have hnlt : ¬ t + 1 < r := by omega
        exact Or.inr (by rw [ite_eq_right hnlt]; exact h2)
    · obtain ⟨j, _, ⟨_, hp⟩ | ⟨_, ⟨t', _, hcase⟩ | hlast⟩⟩ := mem_chainGraph_edges.mp hed
      · obtain ⟨_, h2⟩ := Prod.mk.inj hp
        exact (mod8_false h2 (by rw [origV_mod, gx3_mod]; omega)).elim
      · rcases hcase with hp | hp | hp | hp | hp | hp | hp <;> obtain ⟨_, h2⟩ := Prod.mk.inj hp <;>
          exact (mod8_false h2
            (by simp only [gx3_mod, gy1_mod, gy2_mod, gy3_mod]; omega)).elim
      · obtain ⟨_, h2⟩ := Prod.mk.inj hlast
        exact (mod8_false h2 (by rw [origV_mod, gx3_mod]; omega)).elim
  · rintro (hy | hy)
    · exact ⟨by rw [hy]; exact ne_of_mod8 (by rw [gx3_mod, gy3_mod]; omega),
        Or.inl (mem_chainGraph_edges.mpr ⟨i, hi, Or.inr ⟨hm, Or.inl ⟨t, ht,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Prod.ext rfl hy))))))⟩⟩⟩)⟩
    · by_cases hlt : t + 1 < r
      · rw [ite_eq_left hlt] at hy
        exact ⟨by rw [hy]; exact ne_of_mod8 (by rw [gx3_mod, gy1_mod]; omega),
          Or.inl (mem_chainGraph_edges.mpr ⟨i, hi, Or.inr ⟨hm, Or.inl ⟨t + 1, hlt,
            Or.inl (Prod.ext (by simp) hy)⟩⟩⟩)⟩
      · rw [ite_eq_right hlt] at hy
        have ht_eq : t = r - 1 := by omega
        exact ⟨by rw [hy]; exact ne_of_mod8 (by rw [gx3_mod, origV_mod]; omega),
          Or.inl (mem_chainGraph_edges.mpr ⟨i, hi, Or.inr ⟨hm, Or.inr
            (Prod.ext (by rw [ht_eq]) hy)⟩⟩)⟩

/-! ### Block dichotomy and `K_{2,2}` alternating swap -/

theorem block_inactive_forced {G : Graph} {edges : List (ℕ × ℕ)} {r i t : ℕ}
    (hr : 0 < r) (hi : i < G.edgeList.length)
    (hm : inMatchingBool edges (G.edgeList.getD i (0, 0)) = false) (ht : t < r)
    {M' : (chainGraph G edges r).induced.Subgraph} (hM' : M'.IsPerfectMatching)
    (vprev : { w // w ∈ (chainGraph G edges r).vertices })
    (hprev : vprev.val = if t = 0 then origV (G.edgeList.getD i (0, 0)).1
      else gx3 (i * r + (t - 1)))
    (vnext : { w // w ∈ (chainGraph G edges r).vertices })
    (hnext : vnext.val = if t + 1 < r then gy1 (i * r + (t + 1))
      else origV (G.edgeList.getD i (0, 0)).2) :
    let vx1 : { w // w ∈ (chainGraph G edges r).vertices } :=
      ⟨gx1 (i * r + t), mem_chainGraph_vertices.mpr (Or.inr ⟨i, hi, hm, t, ht, Or.inl rfl⟩)⟩
    let vx2 : { w // w ∈ (chainGraph G edges r).vertices } :=
      ⟨gx2 (i * r + t), mem_chainGraph_vertices.mpr
        (Or.inr ⟨i, hi, hm, t, ht, Or.inr (Or.inl rfl)⟩)⟩
    let vx3 : { w // w ∈ (chainGraph G edges r).vertices } :=
      ⟨gx3 (i * r + t), mem_chainGraph_vertices.mpr
        (Or.inr ⟨i, hi, hm, t, ht, Or.inr (Or.inr (Or.inl rfl))⟩)⟩
    let vy1 : { w // w ∈ (chainGraph G edges r).vertices } :=
      ⟨gy1 (i * r + t), mem_chainGraph_vertices.mpr
        (Or.inr ⟨i, hi, hm, t, ht, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩)⟩
    let vy2 : { w // w ∈ (chainGraph G edges r).vertices } :=
      ⟨gy2 (i * r + t), mem_chainGraph_vertices.mpr
        (Or.inr ⟨i, hi, hm, t, ht, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩)⟩
    let vy3 : { w // w ∈ (chainGraph G edges r).vertices } :=
      ⟨gy3 (i * r + t), mem_chainGraph_vertices.mpr
        (Or.inr ⟨i, hi, hm, t, ht, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩)⟩
    (M'.Adj vprev vy1 ↔ M'.Adj vx3 vnext) ∧
      (¬ M'.Adj vprev vy1 → M'.Adj vx1 vy1 ∧ M'.Adj vx2 vy2 ∧ M'.Adj vx3 vy3) := by
  intro vx1 vx2 vx3 vy1 vy2 vy3
  have hfwd : ¬ M'.Adj vprev vy1 →
      ¬ M'.Adj vx3 vnext ∧ M'.Adj vx1 vy1 ∧ M'.Adj vx2 vy2 ∧ M'.Adj vx3 vy3 := by
    intro hnin
    obtain ⟨u1, hu1, -⟩ := Subgraph.isPerfectMatching_iff.mp hM' vy1
    have h11 : M'.Adj vx1 vy1 := by
      rcases (chainGraph_adj_gy1 hi hm ht).mp (M'.adj_sub hu1) with hp | hx1
      · have : u1 = vprev := Subtype.ext (hp.trans hprev.symm)
        exact (hnin (M'.adj_symm (this ▸ hu1))).elim
      · have : u1 = vx1 := Subtype.ext hx1
        exact M'.adj_symm (this ▸ hu1)
    obtain ⟨_, -, huniq_x1⟩ := Subgraph.isPerfectMatching_iff.mp hM' vx1
    have hn12 : ¬ M'.Adj vx1 vy2 := fun h ↦ by
      have heq := (huniq_x1 vy2 h).trans (huniq_x1 vy1 h11).symm
      have hv := congrArg Subtype.val heq; dsimp [vy1, vy2] at hv
      exact mod8_false hv (by rw [gy2_mod, gy1_mod]; omega)
    have hn13 : ¬ M'.Adj vx1 vy3 := fun h ↦ by
      have heq := (huniq_x1 vy3 h).trans (huniq_x1 vy1 h11).symm
      have hv := congrArg Subtype.val heq; dsimp [vy1, vy3] at hv
      exact mod8_false hv (by rw [gy3_mod, gy1_mod]; omega)
    obtain ⟨u2, hu2, -⟩ := Subgraph.isPerfectMatching_iff.mp hM' vy2
    have h22 : M'.Adj vx2 vy2 := by
      rcases (chainGraph_adj_gy2 hi hm ht).mp (M'.adj_sub hu2) with hx1 | hx2
      · have : u2 = vx1 := Subtype.ext hx1
        exact (hn12 (M'.adj_symm (this ▸ hu2))).elim
      · have : u2 = vx2 := Subtype.ext hx2
        exact M'.adj_symm (this ▸ hu2)
    obtain ⟨_, -, huniq_x2⟩ := Subgraph.isPerfectMatching_iff.mp hM' vx2
    have hn23 : ¬ M'.Adj vx2 vy3 := fun h ↦ by
      have heq := (huniq_x2 vy3 h).trans (huniq_x2 vy2 h22).symm
      have hv := congrArg Subtype.val heq; dsimp [vy2, vy3] at hv
      exact mod8_false hv (by rw [gy3_mod, gy2_mod]; omega)
    obtain ⟨u3, hu3, -⟩ := Subgraph.isPerfectMatching_iff.mp hM' vy3
    have h33 : M'.Adj vx3 vy3 := by
      rcases (chainGraph_adj_gy3 hi hm ht).mp (M'.adj_sub hu3) with hx1 | hx2 | hx3
      · have : u3 = vx1 := Subtype.ext hx1
        exact (hn13 (M'.adj_symm (this ▸ hu3))).elim
      · have : u3 = vx2 := Subtype.ext hx2
        exact (hn23 (M'.adj_symm (this ▸ hu3))).elim
      · have : u3 = vx3 := Subtype.ext hx3
        exact M'.adj_symm (this ▸ hu3)
    obtain ⟨_, -, huniq_x3⟩ := Subgraph.isPerfectMatching_iff.mp hM' vx3
    have hnout : ¬ M'.Adj vx3 vnext := fun h ↦ by
      have heq := (huniq_x3 vnext h).trans (huniq_x3 vy3 h33).symm
      have hv := congrArg Subtype.val heq
      rw [hnext] at hv
      by_cases hlt : t + 1 < r
      · rw [ite_eq_left hlt] at hv; dsimp [vy3] at hv
        exact mod8_false hv (by rw [gy1_mod, gy3_mod]; omega)
      · rw [ite_eq_right hlt] at hv; dsimp [vy3] at hv
        exact mod8_false hv (by rw [origV_mod, gy3_mod]; omega)
    exact ⟨hnout, h11, h22, h33⟩
  have hbwd : ¬ M'.Adj vx3 vnext → ¬ M'.Adj vprev vy1 := by
    intro hnout
    obtain ⟨w3, hw3, -⟩ := Subgraph.isPerfectMatching_iff.mp hM' vx3
    have h33 : M'.Adj vx3 vy3 := by
      rcases (chainGraph_adj_gx3 hr hi hm ht).mp (M'.adj_sub hw3) with hy3 | hnx
      · have : w3 = vy3 := Subtype.ext hy3
        exact this ▸ hw3
      · have : w3 = vnext := Subtype.ext (hnx.trans hnext.symm)
        exact (hnout (this ▸ hw3)).elim
    obtain ⟨_, -, huniq_y3⟩ := Subgraph.isPerfectMatching_iff.mp hM' vy3
    have hn23 : ¬ M'.Adj vx2 vy3 := fun h ↦ by
      have heq := (huniq_y3 vx2 (M'.adj_symm h)).trans (huniq_y3 vx3 (M'.adj_symm h33)).symm
      have hv := congrArg Subtype.val heq; dsimp [vx2, vx3] at hv
      exact mod8_false hv (by rw [gx2_mod, gx3_mod]; omega)
    have hn13 : ¬ M'.Adj vx1 vy3 := fun h ↦ by
      have heq := (huniq_y3 vx1 (M'.adj_symm h)).trans (huniq_y3 vx3 (M'.adj_symm h33)).symm
      have hv := congrArg Subtype.val heq; dsimp [vx1, vx3] at hv
      exact mod8_false hv (by rw [gx1_mod, gx3_mod]; omega)
    obtain ⟨w2, hw2, -⟩ := Subgraph.isPerfectMatching_iff.mp hM' vx2
    have h22 : M'.Adj vx2 vy2 := by
      rcases (chainGraph_adj_gx2 hi hm ht).mp (M'.adj_sub hw2) with hy2 | hy3
      · have : w2 = vy2 := Subtype.ext hy2
        exact this ▸ hw2
      · have : w2 = vy3 := Subtype.ext hy3
        exact (hn23 (this ▸ hw2)).elim
    obtain ⟨_, -, huniq_y2⟩ := Subgraph.isPerfectMatching_iff.mp hM' vy2
    have hn12 : ¬ M'.Adj vx1 vy2 := fun h ↦ by
      have heq := (huniq_y2 vx1 (M'.adj_symm h)).trans (huniq_y2 vx2 (M'.adj_symm h22)).symm
      have hv := congrArg Subtype.val heq; dsimp [vx1, vx2] at hv
      exact mod8_false hv (by rw [gx1_mod, gx2_mod]; omega)
    obtain ⟨w1, hw1, -⟩ := Subgraph.isPerfectMatching_iff.mp hM' vx1
    have h11 : M'.Adj vx1 vy1 := by
      rcases (chainGraph_adj_gx1 hi hm ht).mp (M'.adj_sub hw1) with hy1 | hy2 | hy3
      · have : w1 = vy1 := Subtype.ext hy1
        exact this ▸ hw1
      · have : w1 = vy2 := Subtype.ext hy2
        exact (hn12 (this ▸ hw1)).elim
      · have : w1 = vy3 := Subtype.ext hy3
        exact (hn13 (this ▸ hw1)).elim
    obtain ⟨_, -, huniq_y1⟩ := Subgraph.isPerfectMatching_iff.mp hM' vy1
    intro hin
    have heq := (huniq_y1 vprev (M'.adj_symm hin)).trans (huniq_y1 vx1 (M'.adj_symm h11)).symm
    have hv := congrArg Subtype.val heq
    rw [hprev] at hv
    by_cases ht0 : t = 0
    · rw [ite_eq_left ht0] at hv; dsimp [vx1] at hv
      exact mod8_false hv (by rw [origV_mod, gx1_mod]; omega)
    · rw [ite_eq_right ht0] at hv; dsimp [vx1] at hv
      exact mod8_false hv (by rw [gx3_mod, gx1_mod]; omega)
  exact ⟨⟨fun h ↦ by_contra fun hn ↦ hbwd hn h, fun h ↦ by_contra fun hn ↦ (hfwd hn).1 h⟩,
    fun hn ↦ (hfwd hn).2⟩

theorem block_active_exists_swap {G : Graph} {edges : List (ℕ × ℕ)} {r i t : ℕ}
    (hr : 0 < r) (hi : i < G.edgeList.length)
    (hm : inMatchingBool edges (G.edgeList.getD i (0, 0)) = false) (ht : t < r)
    {M' : (chainGraph G edges r).induced.Subgraph} (hM' : M'.IsPerfectMatching)
    (vprev : { w // w ∈ (chainGraph G edges r).vertices })
    (hprev : vprev.val = if t = 0 then origV (G.edgeList.getD i (0, 0)).1
      else gx3 (i * r + (t - 1)))
    (vnext : { w // w ∈ (chainGraph G edges r).vertices })
    (hnext : vnext.val = if t + 1 < r then gy1 (i * r + (t + 1))
      else origV (G.edgeList.getD i (0, 0)).2)
    (hin : M'.Adj vprev ⟨gy1 (i * r + t), mem_chainGraph_vertices.mpr
      (Or.inr ⟨i, hi, hm, t, ht, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩)⟩) :
    ∃ M'' : (chainGraph G edges r).induced.Subgraph,
      M''.IsPerfectMatching ∧ M'' ≠ M' ∧
      ∀ u v : { w // w ∈ (chainGraph G edges r).vertices },
        (u.val / 8 ≠ i * r + t ∨ v.val / 8 ≠ i * r + t ∨ u.val % 8 = 0 ∨ v.val % 8 = 0) →
        (M''.Adj u v ↔ M'.Adj u v) := by
  let G' := chainGraph G edges r
  let c := i * r + t
  let vx1 : { w // w ∈ G'.vertices } :=
    ⟨gx1 c, mem_chainGraph_vertices.mpr (Or.inr ⟨i, hi, hm, t, ht, Or.inl rfl⟩)⟩
  let vx2 : { w // w ∈ G'.vertices } :=
    ⟨gx2 c, mem_chainGraph_vertices.mpr (Or.inr ⟨i, hi, hm, t, ht, Or.inr (Or.inl rfl)⟩)⟩
  let vx3 : { w // w ∈ G'.vertices } :=
    ⟨gx3 c, mem_chainGraph_vertices.mpr (Or.inr ⟨i, hi, hm, t, ht, Or.inr (Or.inr (Or.inl rfl))⟩)⟩
  let vy1 : { w // w ∈ G'.vertices } :=
    ⟨gy1 c, mem_chainGraph_vertices.mpr
      (Or.inr ⟨i, hi, hm, t, ht, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩)⟩
  let vy2 : { w // w ∈ G'.vertices } :=
    ⟨gy2 c, mem_chainGraph_vertices.mpr
      (Or.inr ⟨i, hi, hm, t, ht, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩)⟩
  let vy3 : { w // w ∈ G'.vertices } :=
    ⟨gy3 c, mem_chainGraph_vertices.mpr
      (Or.inr ⟨i, hi, hm, t, ht, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩)⟩
  have hout : M'.Adj vx3 vnext :=
    ((block_inactive_forced hr hi hm ht hM' vprev hprev vnext hnext).1).mp hin
  have hn11 : ¬ M'.Adj vx1 vy1 := fun h ↦ by
    obtain ⟨_, -, huniq_y1⟩ := Subgraph.isPerfectMatching_iff.mp hM' vy1
    have heq := (huniq_y1 vx1 (M'.adj_symm h)).trans (huniq_y1 vprev (M'.adj_symm hin)).symm
    have hv := congrArg Subtype.val heq
    rw [hprev] at hv
    by_cases ht0 : t = 0
    · rw [ite_eq_left ht0] at hv; dsimp [vx1] at hv
      exact mod8_false hv (by rw [gx1_mod, origV_mod]; omega)
    · rw [ite_eq_right ht0] at hv; dsimp [vx1] at hv
      exact mod8_false hv (by rw [gx1_mod, gx3_mod]; omega)
  have hn33 : ¬ M'.Adj vx3 vy3 := fun h ↦ by
    obtain ⟨_, -, huniq_x3⟩ := Subgraph.isPerfectMatching_iff.mp hM' vx3
    have heq := (huniq_x3 vy3 h).trans (huniq_x3 vnext hout).symm
    have hv := congrArg Subtype.val heq
    rw [hnext] at hv
    by_cases hlt : t + 1 < r
    · rw [ite_eq_left hlt] at hv; dsimp [vy3] at hv
      exact mod8_false hv (by rw [gy3_mod, gy1_mod]; omega)
    · rw [ite_eq_right hlt] at hv; dsimp [vy3] at hv
      exact mod8_false hv (by rw [gy3_mod, origV_mod]; omega)
  have hadj12 : G'.induced.Adj vx1 vy2 := (chainGraph_adj_gx1 hi hm ht).mpr (Or.inr (Or.inl rfl))
  have hadj13 : G'.induced.Adj vx1 vy3 :=
    (chainGraph_adj_gx1 hi hm ht).mpr (Or.inr (Or.inr rfl))
  have hadj22 : G'.induced.Adj vx2 vy2 := (chainGraph_adj_gx2 hi hm ht).mpr (Or.inl rfl)
  have hadj23 : G'.induced.Adj vx2 vy3 := (chainGraph_adj_gx2 hi hm ht).mpr (Or.inr rfl)
  let inBox : { w // w ∈ G'.vertices } → Prop := fun u ↦
    u = vx1 ∨ u = vx2 ∨ u = vy2 ∨ u = vy3
  classical
  let altPair : { w // w ∈ G'.vertices } → { w // w ∈ G'.vertices } → Prop := fun u v ↦
    if M'.Adj vx1 vy2 then
      (u = vx1 ∧ v = vy3) ∨ (u = vy3 ∧ v = vx1) ∨ (u = vx2 ∧ v = vy2) ∨ (u = vy2 ∧ v = vx2)
    else
      (u = vx1 ∧ v = vy2) ∨ (u = vy2 ∧ v = vx1) ∨ (u = vx2 ∧ v = vy3) ∨ (u = vy3 ∧ v = vx2)
  have hbox_only : ∀ {u v : { w // w ∈ G'.vertices }}, inBox u → M'.Adj u v → inBox v := by
    intro u v hu huv
    rcases hu with rfl | rfl | rfl | rfl
    · rcases (chainGraph_adj_gx1 hi hm ht).mp (M'.adj_sub huv) with hy1 | hy2 | hy3
      · exact (hn11 ((Subtype.ext hy1 : v = vy1) ▸ huv)).elim
      · exact Or.inr (Or.inr (Or.inl (Subtype.ext hy2)))
      · exact Or.inr (Or.inr (Or.inr (Subtype.ext hy3)))
    · rcases (chainGraph_adj_gx2 hi hm ht).mp (M'.adj_sub huv) with hy2 | hy3
      · exact Or.inr (Or.inr (Or.inl (Subtype.ext hy2)))
      · exact Or.inr (Or.inr (Or.inr (Subtype.ext hy3)))
    · rcases (chainGraph_adj_gy2 hi hm ht).mp (M'.adj_sub huv) with hx1 | hx2
      · exact Or.inl (Subtype.ext hx1)
      · exact Or.inr (Or.inl (Subtype.ext hx2))
    · rcases (chainGraph_adj_gy3 hi hm ht).mp (M'.adj_sub huv) with hx1 | hx2 | hx3
      · exact Or.inl (Subtype.ext hx1)
      · exact Or.inr (Or.inl (Subtype.ext hx2))
      · exact (hn33 (M'.adj_symm ((Subtype.ext hx3 : v = vx3) ▸ huv))).elim
  let M'' : G'.induced.Subgraph :=
    { verts := Set.univ
      Adj := fun u v ↦ if inBox u ∨ inBox v then altPair u v else M'.Adj u v
      adj_sub := by
        intro u v h
        by_cases hb : inBox u ∨ inBox v
        · rw [ite_eq_left hb] at h
          dsimp only [altPair] at h
          by_cases hm12 : M'.Adj vx1 vy2
          · rw [ite_eq_left hm12] at h
            rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hadj13
            · exact hadj13.symm
            · exact hadj22
            · exact hadj22.symm
          · rw [ite_eq_right hm12] at h
            rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hadj12
            · exact hadj12.symm
            · exact hadj23
            · exact hadj23.symm
        · rw [ite_eq_right hb] at h
          exact M'.adj_sub h
      edge_vert := fun _ ↦ Set.mem_univ _
      symm := ⟨fun u v h ↦ by
        by_cases hb : inBox u ∨ inBox v
        · have hb' : inBox v ∨ inBox u := hb.symm
          rw [ite_eq_left hb] at h
          rw [ite_eq_left hb']
          dsimp only [altPair] at h ⊢
          by_cases hm12 : M'.Adj vx1 vy2
          · rw [ite_eq_left hm12] at h ⊢
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inr (Or.inl ⟨h2, h1⟩)
            · exact Or.inl ⟨h2, h1⟩
            · exact Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))
            · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))
          · rw [ite_eq_right hm12] at h ⊢
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inr (Or.inl ⟨h2, h1⟩)
            · exact Or.inl ⟨h2, h1⟩
            · exact Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))
            · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))
        · have hb' : ¬ (inBox v ∨ inBox u) := fun h' ↦ hb h'.symm
          rw [ite_eq_right hb] at h
          rw [ite_eq_right hb']
          exact M'.adj_symm h⟩ }
  have hdisj_box : vx1 ≠ vx2 ∧ vx1 ≠ vy2 ∧ vx1 ≠ vy3 ∧ vx2 ≠ vy2 ∧ vx2 ≠ vy3 ∧ vy2 ≠ vy3 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> have hv := congrArg Subtype.val h <;>
      dsimp only [vx1, vx2, vy2, vy3] at hv <;>
      exact mod8_false hv (by simp only [gx1_mod, gx2_mod, gy2_mod, gy3_mod]; omega)
  have halt_box : ∀ {u v}, altPair u v → inBox u ∧ inBox v := by
    intro u v h
    dsimp only [altPair] at h
    by_cases hm12 : M'.Adj vx1 vy2
    · rw [ite_eq_left hm12] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Or.inl rfl, Or.inr (Or.inr (Or.inr rfl))⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), Or.inl rfl⟩
      · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inl rfl)⟩
    · rw [ite_eq_right hm12] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Or.inl rfl, Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), Or.inl rfl⟩
      · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inr rfl))⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), Or.inr (Or.inl rfl)⟩
  have hM''_pm : M''.IsPerfectMatching := by
    rw [Subgraph.isPerfectMatching_iff]
    intro u
    by_cases hbu : inBox u
    · by_cases hm12 : M'.Adj vx1 vy2
      · rcases hbu with rfl | rfl | rfl | rfl
        · refine ⟨vy3, ?_, fun y hy ↦ ?_⟩
          · dsimp only [M'']; rw [ite_eq_left (Or.inl (Or.inl rfl))]
            dsimp only [altPair]; rw [ite_eq_left hm12]; exact Or.inl ⟨rfl, rfl⟩
          · dsimp only [M''] at hy; rw [ite_eq_left (Or.inl (Or.inl rfl))] at hy
            dsimp only [altPair] at hy; rw [ite_eq_left hm12] at hy
            rcases hy with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
            · rfl
            · exact (hdisj_box.2.2.1 h).elim
            · exact (hdisj_box.1 h).elim
            · exact (hdisj_box.2.1 h).elim
        · refine ⟨vy2, ?_, fun y hy ↦ ?_⟩
          · dsimp only [M'']; rw [ite_eq_left (Or.inl (Or.inr (Or.inl rfl)))]
            dsimp only [altPair]; rw [ite_eq_left hm12]; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
          · dsimp only [M''] at hy; rw [ite_eq_left (Or.inl (Or.inr (Or.inl rfl)))] at hy
            dsimp only [altPair] at hy; rw [ite_eq_left hm12] at hy
            rcases hy with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
            · exact (hdisj_box.1 h.symm).elim
            · exact (hdisj_box.2.2.2.2.1 h).elim
            · rfl
            · exact (hdisj_box.2.2.2.1 h).elim
        · refine ⟨vx2, ?_, fun y hy ↦ ?_⟩
          · dsimp only [M'']; rw [ite_eq_left (Or.inl (Or.inr (Or.inr (Or.inl rfl))))]
            dsimp only [altPair]; rw [ite_eq_left hm12]; exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
          · dsimp only [M''] at hy; rw [ite_eq_left (Or.inl (Or.inr (Or.inr (Or.inl rfl))))] at hy
            dsimp only [altPair] at hy; rw [ite_eq_left hm12] at hy
            rcases hy with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
            · exact (hdisj_box.2.1 h.symm).elim
            · exact (hdisj_box.2.2.2.2.2 h).elim
            · exact (hdisj_box.2.2.2.1 h.symm).elim
            · rfl
        · refine ⟨vx1, ?_, fun y hy ↦ ?_⟩
          · dsimp only [M'']; rw [ite_eq_left (Or.inl (Or.inr (Or.inr (Or.inr rfl))))]
            dsimp only [altPair]; rw [ite_eq_left hm12]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · dsimp only [M''] at hy; rw [ite_eq_left (Or.inl (Or.inr (Or.inr (Or.inr rfl))))] at hy
            dsimp only [altPair] at hy; rw [ite_eq_left hm12] at hy
            rcases hy with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
            · exact (hdisj_box.2.2.1 h.symm).elim
            · rfl
            · exact (hdisj_box.2.2.2.2.1 h.symm).elim
            · exact (hdisj_box.2.2.2.2.2 h.symm).elim
      · rcases hbu with rfl | rfl | rfl | rfl
        · refine ⟨vy2, ?_, fun y hy ↦ ?_⟩
          · dsimp only [M'']; rw [ite_eq_left (Or.inl (Or.inl rfl))]
            dsimp only [altPair]; rw [ite_eq_right hm12]; exact Or.inl ⟨rfl, rfl⟩
          · dsimp only [M''] at hy; rw [ite_eq_left (Or.inl (Or.inl rfl))] at hy
            dsimp only [altPair] at hy; rw [ite_eq_right hm12] at hy
            rcases hy with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
            · rfl
            · exact (hdisj_box.2.1 h).elim
            · exact (hdisj_box.1 h).elim
            · exact (hdisj_box.2.2.1 h).elim
        · refine ⟨vy3, ?_, fun y hy ↦ ?_⟩
          · dsimp only [M'']; rw [ite_eq_left (Or.inl (Or.inr (Or.inl rfl)))]
            dsimp only [altPair]; rw [ite_eq_right hm12]; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
          · dsimp only [M''] at hy; rw [ite_eq_left (Or.inl (Or.inr (Or.inl rfl)))] at hy
            dsimp only [altPair] at hy; rw [ite_eq_right hm12] at hy
            rcases hy with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
            · exact (hdisj_box.1 h.symm).elim
            · exact (hdisj_box.2.2.2.1 h).elim
            · rfl
            · exact (hdisj_box.2.2.2.2.1 h).elim
        · refine ⟨vx1, ?_, fun y hy ↦ ?_⟩
          · dsimp only [M'']; rw [ite_eq_left (Or.inl (Or.inr (Or.inr (Or.inl rfl))))]
            dsimp only [altPair]; rw [ite_eq_right hm12]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · dsimp only [M''] at hy; rw [ite_eq_left (Or.inl (Or.inr (Or.inr (Or.inl rfl))))] at hy
            dsimp only [altPair] at hy; rw [ite_eq_right hm12] at hy
            rcases hy with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
            · exact (hdisj_box.2.1 h.symm).elim
            · rfl
            · exact (hdisj_box.2.2.2.1 h.symm).elim
            · exact (hdisj_box.2.2.2.2.2 h).elim
        · refine ⟨vx2, ?_, fun y hy ↦ ?_⟩
          · dsimp only [M'']; rw [ite_eq_left (Or.inl (Or.inr (Or.inr (Or.inr rfl))))]
            dsimp only [altPair]; rw [ite_eq_right hm12]; exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
          · dsimp only [M''] at hy; rw [ite_eq_left (Or.inl (Or.inr (Or.inr (Or.inr rfl))))] at hy
            dsimp only [altPair] at hy; rw [ite_eq_right hm12] at hy
            rcases hy with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
            · exact (hdisj_box.2.2.1 h.symm).elim
            · exact (hdisj_box.2.2.2.2.2 h.symm).elim
            · exact (hdisj_box.2.2.2.2.1 h.symm).elim
            · rfl
    · obtain ⟨v, huv, huniq⟩ := Subgraph.isPerfectMatching_iff.mp hM' u
      have hbv : ¬ inBox v := fun hv ↦ hbu (hbox_only hv (M'.adj_symm huv))
      refine ⟨v, ?_, fun y hy ↦ ?_⟩
      · dsimp only [M'']; rw [ite_eq_right (not_or.mpr ⟨hbu, hbv⟩)]; exact huv
      · dsimp only [M''] at hy
        by_cases hby : inBox y
        · rw [ite_eq_left (Or.inr hby)] at hy
          exact (hbu (halt_box hy).1).elim
        · rw [ite_eq_right (not_or.mpr ⟨hbu, hby⟩)] at hy
          exact huniq y hy
  refine ⟨M'', hM''_pm, ?_, fun u v hout_cond ↦ ?_⟩
  · intro heq
    have hadj_eq : M''.Adj vx1 vy2 ↔ M'.Adj vx1 vy2 := by rw [heq]
    dsimp only [M''] at hadj_eq
    rw [ite_eq_left (Or.inl (Or.inl rfl))] at hadj_eq
    dsimp only [altPair] at hadj_eq
    by_cases hm12 : M'.Adj vx1 vy2
    · rw [ite_eq_left hm12] at hadj_eq
      rcases hadj_eq.mpr hm12 with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact hdisj_box.2.2.2.2.2 h
      · exact hdisj_box.2.2.1 h
      · exact hdisj_box.1 h
      · exact hdisj_box.2.1 h
    · rw [ite_eq_right hm12] at hadj_eq
      exact hm12 (hadj_eq.mp (Or.inl ⟨rfl, rfl⟩))
  · have hbox_code : ∀ {z : { w // w ∈ G'.vertices }}, inBox z →
        z.val / 8 = c ∧ z.val % 8 ≠ 0 := by
      rintro z (rfl | rfl | rfl | rfl)
      · exact ⟨gx1_div c, by rw [gx1_mod]; omega⟩
      · exact ⟨gx2_div c, by rw [gx2_mod]; omega⟩
      · exact ⟨gy2_div c, by rw [gy2_mod]; omega⟩
      · exact ⟨gy3_div c, by rw [gy3_mod]; omega⟩
    have hnot_both : ¬ (inBox u ∧ inBox v) := by
      rintro ⟨hu, hv⟩
      obtain ⟨hdu, hmu⟩ := hbox_code hu
      obtain ⟨hdv, hmv⟩ := hbox_code hv
      rcases hout_cond with h | h | h | h
      · exact h hdu
      · exact h hdv
      · exact hmu h
      · exact hmv h
    by_cases hb : inBox u ∨ inBox v
    · dsimp only [M'']
      rw [ite_eq_left hb]
      refine iff_of_false (fun ha ↦ hnot_both (halt_box ha)) (fun hm' ↦ hnot_both ?_)
      rcases hb with hu | hv
      · exact ⟨hu, hbox_only hu hm'⟩
      · exact ⟨hbox_only hv (M'.adj_symm hm'), hv⟩
    · dsimp only [M'']
      rw [ite_eq_right hb]

/-! ### Chain propagation and perfect-matching projection `projPM` -/

/-- The entry-side predecessor vertex of block `t` along the chain replacing non-matching edge `i`:
the original endpoint `e.1` when `t = 0`, or `x₃` of block `t - 1` when `t > 0`. -/
def blockPrevVert {G : Graph} {edges : List (ℕ × ℕ)} (r : ℕ) {i : ℕ}
    (hi : i < G.edgeList.length)
    (hm : inMatchingBool edges (G.edgeList.getD i (0, 0)) = false) (t : ℕ) (ht : t < r) :
    { w // w ∈ (chainGraph G edges r).vertices } :=
  if ht0 : t = 0 then
    ⟨origV (G.edgeList.getD i (0, 0)).1, mem_chainGraph_vertices.mpr
      (Or.inl ⟨_, (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.2.1, rfl⟩)⟩
  else
    ⟨gx3 (i * r + (t - 1)), mem_chainGraph_vertices.mpr
      (Or.inr ⟨i, hi, hm, t - 1, by omega, Or.inr (Or.inr (Or.inl rfl))⟩)⟩

/-- The exit-side successor vertex of block `t` along the chain replacing non-matching edge `i`:
`y₁` of block `t + 1` when `t + 1 < r`, or the original endpoint `e.2` at the end of the chain. -/
def blockNextVert {G : Graph} {edges : List (ℕ × ℕ)} (r : ℕ) {i : ℕ}
    (hi : i < G.edgeList.length)
    (hm : inMatchingBool edges (G.edgeList.getD i (0, 0)) = false) (t : ℕ) :
    { w // w ∈ (chainGraph G edges r).vertices } :=
  if hlt : t + 1 < r then
    ⟨gy1 (i * r + (t + 1)), mem_chainGraph_vertices.mpr
      (Or.inr ⟨i, hi, hm, t + 1, hlt, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩)⟩
  else
    ⟨origV (G.edgeList.getD i (0, 0)).2, mem_chainGraph_vertices.mpr
      (Or.inl ⟨_, (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.2.2, rfl⟩)⟩

theorem blockPrevVert_val {G : Graph} {edges : List (ℕ × ℕ)} (r : ℕ) {i : ℕ}
    (hi : i < G.edgeList.length)
    (hm : inMatchingBool edges (G.edgeList.getD i (0, 0)) = false) (t : ℕ) (ht : t < r) :
    (blockPrevVert r hi hm t ht).val =
      if t = 0 then origV (G.edgeList.getD i (0, 0)).1 else gx3 (i * r + (t - 1)) := by
  by_cases ht0 : t = 0 <;> simp [blockPrevVert, ht0]

theorem blockNextVert_val {G : Graph} {edges : List (ℕ × ℕ)} (r : ℕ) {i : ℕ}
    (hi : i < G.edgeList.length)
    (hm : inMatchingBool edges (G.edgeList.getD i (0, 0)) = false) (t : ℕ) :
    (blockNextVert r hi hm t).val =
      if t + 1 < r then gy1 (i * r + (t + 1)) else origV (G.edgeList.getD i (0, 0)).2 := by
  by_cases hlt : t + 1 < r <;> simp [blockNextVert, hlt]

theorem chain_active_propagate {G : Graph} {edges : List (ℕ × ℕ)} {r i : ℕ}
    (hr : 0 < r) (hi : i < G.edgeList.length)
    (hm : inMatchingBool edges (G.edgeList.getD i (0, 0)) = false)
    {M' : (chainGraph G edges r).induced.Subgraph} (hM' : M'.IsPerfectMatching) :
    let v0 : { w // w ∈ (chainGraph G edges r).vertices } :=
      ⟨origV (G.edgeList.getD i (0, 0)).1, mem_chainGraph_vertices.mpr
        (Or.inl ⟨_, (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.2.1, rfl⟩)⟩
    let vy1_0 : { w // w ∈ (chainGraph G edges r).vertices } :=
      ⟨gy1 (i * r + 0), mem_chainGraph_vertices.mpr
        (Or.inr ⟨i, hi, hm, 0, hr, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩)⟩
    ∀ (t : ℕ) (ht : t < r),
      (M'.Adj (blockPrevVert r hi hm t ht)
          ⟨gy1 (i * r + t), mem_chainGraph_vertices.mpr
            (Or.inr ⟨i, hi, hm, t, ht, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩)⟩ ↔
        M'.Adj v0 vy1_0) ∧
      (M'.Adj
          ⟨gx3 (i * r + t), mem_chainGraph_vertices.mpr
            (Or.inr ⟨i, hi, hm, t, ht, Or.inr (Or.inr (Or.inl rfl))⟩)⟩
          (blockNextVert r hi hm t) ↔
        M'.Adj v0 vy1_0) := by
  intro v0 vy1_0 t
  induction t with
  | zero =>
    intro ht
    have hp0 : blockPrevVert r hi hm 0 ht = v0 :=
      Subtype.ext (by rw [blockPrevVert_val]; simp [v0])
    have hstep := (block_inactive_forced hr hi hm ht hM'
      (blockPrevVert r hi hm 0 ht) (blockPrevVert_val r hi hm 0 ht)
      (blockNextVert r hi hm 0) (blockNextVert_val r hi hm 0)).1
    exact ⟨by rw [hp0], hstep.symm.trans (by rw [hp0])⟩
  | succ t ih =>
    intro hts
    have ht : t < r := by omega
    have iht := ih ht
    have hprev_eq : blockPrevVert r hi hm (t + 1) hts =
        ⟨gx3 (i * r + t), mem_chainGraph_vertices.mpr
          (Or.inr ⟨i, hi, hm, t, ht, Or.inr (Or.inr (Or.inl rfl))⟩)⟩ :=
      Subtype.ext (by rw [blockPrevVert_val]; simp)
    have hnext_eq : blockNextVert r hi hm t =
        ⟨gy1 (i * r + (t + 1)), mem_chainGraph_vertices.mpr
          (Or.inr ⟨i, hi, hm, t + 1, hts, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩)⟩ :=
      Subtype.ext (by rw [blockNextVert_val, ite_eq_left hts])
    have h1 : M'.Adj (blockPrevVert r hi hm (t + 1) hts)
        ⟨gy1 (i * r + (t + 1)), mem_chainGraph_vertices.mpr
          (Or.inr ⟨i, hi, hm, t + 1, hts, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩)⟩ ↔
        M'.Adj v0 vy1_0 := by
      rw [hprev_eq, ← hnext_eq]
      exact iht.2
    have hstep := (block_inactive_forced hr hi hm hts hM'
      (blockPrevVert r hi hm (t + 1) hts) (blockPrevVert_val r hi hm (t + 1) hts)
      (blockNextVert r hi hm (t + 1)) (blockNextVert_val r hi hm (t + 1))).1
    exact ⟨h1, hstep.symm.trans h1⟩

/-- The unique neighbor of original vertex `origV v` in `chainGraph G edges r` associated with
incident edge index `i`. -/
abbrev origPartner (G : Graph) (edges : List (ℕ × ℕ)) (r v i : ℕ) : ℕ :=
  let e := G.edgeList.getD i (0, 0)
  if inMatchingBool edges e then
    if e.1 = v then origV e.2 else origV e.1
  else
    if e.1 = v then gy1 (i * r + 0) else gx3 (i * r + (r - 1))

theorem origPartner_mem_vertices {G : Graph} {edges : List (ℕ × ℕ)} {r v i : ℕ}
    (hr : 0 < r) (hi : i < G.edgeList.length) :
    origPartner G edges r v i ∈ (chainGraph G edges r).vertices := by
  obtain ⟨_, _, he1, he2⟩ := Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)
  dsimp [origPartner]
  cases hm : inMatchingBool edges (G.edgeList.getD i (0, 0))
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs
    · exact mem_chainGraph_vertices.mpr
        (Or.inr ⟨i, hi, hm, 0, hr, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩)
    · exact mem_chainGraph_vertices.mpr
        (Or.inr ⟨i, hi, hm, r - 1, by omega, Or.inr (Or.inr (Or.inl rfl))⟩)
  · simp only [↓reduceIte]
    split_ifs
    · exact mem_chainGraph_vertices.mpr (Or.inl ⟨_, he2, rfl⟩)
    · exact mem_chainGraph_vertices.mpr (Or.inl ⟨_, he1, rfl⟩)

theorem chainGraph_adj_origV {G : Graph} {edges : List (ℕ × ℕ)} {r v : ℕ}
    (hr : 0 < r) (hv : v ∈ G.vertices)
    {y : { w // w ∈ (chainGraph G edges r).vertices }} :
    (chainGraph G edges r).induced.Adj
        ⟨origV v, mem_chainGraph_vertices.mpr (Or.inl ⟨v, hv, rfl⟩)⟩ y ↔
      ∃ i < G.edgeList.length,
        ((G.edgeList.getD i (0, 0)).1 = v ∨ (G.edgeList.getD i (0, 0)).2 = v) ∧
        y.val = origPartner G edges r v i := by
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
  dsimp only
  constructor
  · rintro ⟨_, hed | hed⟩
    · obtain ⟨j, hj, ⟨hm_j, hp⟩ | ⟨hm_j, ⟨t', _, hcase⟩ | hlast⟩⟩ := mem_chainGraph_edges.mp hed
      · obtain ⟨h1, h2⟩ := Prod.mk.inj hp
        have he1 : (G.edgeList.getD j (0, 0)).1 = v := origV_inj h1.symm
        refine ⟨j, hj, Or.inl he1, ?_⟩
        dsimp [origPartner]; rw [ite_eq_left hm_j, ite_eq_left he1]; exact h2
      · rcases hcase with hp | hp | hp | hp | hp | hp | hp <;> obtain ⟨h1, h2⟩ := Prod.mk.inj hp
        · by_cases ht'0 : t' = 0
          · rw [ite_eq_left ht'0] at h1
            have he1 : (G.edgeList.getD j (0, 0)).1 = v := origV_inj h1.symm
            refine ⟨j, hj, Or.inl he1, ?_⟩
            dsimp [origPartner]
            rw [hm_j]; simp only [Bool.false_eq_true, ↓reduceIte, ite_eq_left he1]
            rw [ht'0] at h2; exact h2
          · rw [ite_eq_right ht'0] at h1
            exact (mod8_false h1 (by rw [gx3_mod, origV_mod]; omega)).elim
        all_goals exact (mod8_false h1
          (by simp only [gx1_mod, gx2_mod, gx3_mod, origV_mod]; omega)).elim
      · obtain ⟨h1, _⟩ := Prod.mk.inj hlast
        exact (mod8_false h1 (by rw [gx3_mod, origV_mod]; omega)).elim
    · obtain ⟨j, hj, ⟨hm_j, hp⟩ | ⟨hm_j, ⟨_, _, hcase⟩ | hlast⟩⟩ := mem_chainGraph_edges.mp hed
      · obtain ⟨h1, h2⟩ := Prod.mk.inj hp
        have hne_j := (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hj)).2.1
        have he2 : (G.edgeList.getD j (0, 0)).2 = v := origV_inj h2.symm
        have hne1 : (G.edgeList.getD j (0, 0)).1 ≠ v := he2 ▸ hne_j
        refine ⟨j, hj, Or.inr he2, ?_⟩
        dsimp [origPartner]; rw [ite_eq_left hm_j, ite_eq_right hne1]; exact h1
      · rcases hcase with hp | hp | hp | hp | hp | hp | hp <;> obtain ⟨_, h2⟩ := Prod.mk.inj hp <;>
          exact (mod8_false h2
            (by simp only [origV_mod, gy1_mod, gy2_mod, gy3_mod]; omega)).elim
      · obtain ⟨h1, h2⟩ := Prod.mk.inj hlast
        have hne_j := (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hj)).2.1
        have he2 : (G.edgeList.getD j (0, 0)).2 = v := origV_inj h2.symm
        have hne1 : (G.edgeList.getD j (0, 0)).1 ≠ v := he2 ▸ hne_j
        refine ⟨j, hj, Or.inr he2, ?_⟩
        dsimp [origPartner]
        rw [hm_j]; simp only [Bool.false_eq_true, ↓reduceIte, ite_eq_right hne1]; exact h1
  · rintro ⟨i, hi, hinc, hy⟩
    have hne_i := (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.1
    dsimp [origPartner] at hy
    cases hm : inMatchingBool edges (G.edgeList.getD i (0, 0))
    · rw [hm] at hy; simp only [Bool.false_eq_true, ↓reduceIte] at hy
      rcases hinc with he1 | he2
      · rw [ite_eq_left he1] at hy
        exact ⟨by rw [hy]; exact ne_of_mod8 (by rw [origV_mod, gy1_mod]; omega),
          Or.inl (mem_chainGraph_edges.mpr ⟨i, hi, Or.inr ⟨hm, Or.inl ⟨0, hr,
            Or.inl (Prod.ext (by rw [ite_eq_left rfl, he1]) hy)⟩⟩⟩)⟩
      · have hne1 : (G.edgeList.getD i (0, 0)).1 ≠ v := he2 ▸ hne_i
        rw [ite_eq_right hne1] at hy
        exact ⟨by rw [hy]; exact ne_of_mod8 (by rw [origV_mod, gx3_mod]; omega),
          Or.inr (mem_chainGraph_edges.mpr ⟨i, hi, Or.inr ⟨hm, Or.inr
            (Prod.ext hy (congrArg origV he2.symm))⟩⟩)⟩
    · rw [hm] at hy; simp only [↓reduceIte] at hy
      rcases hinc with he1 | he2
      · rw [ite_eq_left he1] at hy
        exact ⟨by rw [hy]; intro h; exact hne_i (he1.trans (origV_inj h)),
          Or.inl (mem_chainGraph_edges.mpr ⟨i, hi, Or.inl ⟨hm,
            Prod.ext (congrArg origV he1.symm) hy⟩⟩)⟩
      · have hne1 : (G.edgeList.getD i (0, 0)).1 ≠ v := he2 ▸ hne_i
        rw [ite_eq_right hne1] at hy
        exact ⟨by rw [hy]; intro h; exact hne_i ((origV_inj h).symm.trans he2.symm),
          Or.inr (mem_chainGraph_edges.mpr ⟨i, hi, Or.inl ⟨hm,
            Prod.ext hy (congrArg origV he2.symm)⟩⟩)⟩

theorem origPartner_inj {G : Graph} {edges : List (ℕ × ℕ)} {r v i₁ i₂ : ℕ}
    (hr : 0 < r) (hi₁ : i₁ < G.edgeList.length) (hi₂ : i₂ < G.edgeList.length)
    (hinc₁ : (G.edgeList.getD i₁ (0, 0)).1 = v ∨ (G.edgeList.getD i₁ (0, 0)).2 = v)
    (hinc₂ : (G.edgeList.getD i₂ (0, 0)).1 = v ∨ (G.edgeList.getD i₂ (0, 0)).2 = v)
    (heq : origPartner G edges r v i₁ = origPartner G edges r v i₂) :
    i₁ = i₂ := by
  dsimp [origPartner] at heq
  have hne₁ := (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi₁)).2.1
  have hne₂ := (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi₂)).2.1
  cases hm₁ : inMatchingBool edges (G.edgeList.getD i₁ (0, 0)) <;>
    cases hm₂ : inMatchingBool edges (G.edgeList.getD i₂ (0, 0))
  · rw [hm₁, hm₂] at heq; simp only [Bool.false_eq_true, ↓reduceIte] at heq
    have hdiv₁ : (if (G.edgeList.getD i₁ (0, 0)).1 = v then gy1 (i₁ * r)
        else gx3 (i₁ * r + (r - 1))) / 8 / r = i₁ := by
      split_ifs
      · rw [gy1_div, ← Nat.add_zero (i₁ * r), (chain_coord_div i₁ hr).1]
      · rw [gx3_div, (chain_coord_div i₁ (by omega : r - 1 < r)).1]
    have hdiv₂ : (if (G.edgeList.getD i₂ (0, 0)).1 = v then gy1 (i₂ * r)
        else gx3 (i₂ * r + (r - 1))) / 8 / r = i₂ := by
      split_ifs
      · rw [gy1_div, ← Nat.add_zero (i₂ * r), (chain_coord_div i₂ hr).1]
      · rw [gx3_div, (chain_coord_div i₂ (by omega : r - 1 < r)).1]
    rw [← hdiv₁, heq, hdiv₂]
  · rw [hm₁, hm₂] at heq; simp only [Bool.false_eq_true, ↓reduceIte] at heq
    split_ifs at heq <;>
      exact (mod8_false heq (by simp only [origV_mod, gy1_mod, gx3_mod]; omega)).elim
  · rw [hm₁, hm₂] at heq; simp only [Bool.false_eq_true, ↓reduceIte] at heq
    split_ifs at heq <;>
      exact (mod8_false heq (by simp only [origV_mod, gy1_mod, gx3_mod]; omega)).elim
  · rw [hm₁, hm₂] at heq; simp only [↓reduceIte] at heq
    have hp : G.edgeList.getD i₁ (0, 0) = G.edgeList.getD i₂ (0, 0) ∨
        G.edgeList.getD i₁ (0, 0) = (G.edgeList.getD i₂ (0, 0)).swap := by
      rcases hinc₁ with h1a | h1b <;> rcases hinc₂ with h2a | h2b
      · rw [ite_eq_left h1a, ite_eq_left h2a] at heq
        exact Or.inl (Prod.ext (h1a.trans h2a.symm) (origV_inj heq))
      · have hn2 : (G.edgeList.getD i₂ (0, 0)).1 ≠ v := h2b ▸ hne₂
        rw [ite_eq_left h1a, ite_eq_right hn2] at heq
        exact Or.inr (Prod.ext (by dsimp [Prod.swap]; exact h1a.trans h2b.symm)
          (by dsimp [Prod.swap]; exact origV_inj heq))
      · have hn1 : (G.edgeList.getD i₁ (0, 0)).1 ≠ v := h1b ▸ hne₁
        rw [ite_eq_right hn1, ite_eq_left h2a] at heq
        exact Or.inr (Prod.ext (by dsimp [Prod.swap]; exact origV_inj heq)
          (by dsimp [Prod.swap]; exact h1b.trans h2a.symm))
      · have hn1 : (G.edgeList.getD i₁ (0, 0)).1 ≠ v := h1b ▸ hne₁
        have hn2 : (G.edgeList.getD i₂ (0, 0)).1 ≠ v := h2b ▸ hne₂
        rw [ite_eq_right hn1, ite_eq_right hn2] at heq
        exact Or.inl (Prod.ext (origV_inj heq) (h1b.trans h2b.symm))
    exact Graph.eq_of_getD_edgeList hi₁ hi₂ hp

/-- Whether a perfect matching `M'` of `chainGraph G edges r` selects edge `i` of `G` (directly if
`i ∈ edges`, or via activating its gadget chain if `i ∉ edges`). -/
abbrev edgeSelected {G : Graph} {edges : List (ℕ × ℕ)} {r : ℕ} (hr : 0 < r)
    (M' : (chainGraph G edges r).induced.Subgraph) (i : ℕ) (hi : i < G.edgeList.length) : Prop :=
  let e := G.edgeList.getD i (0, 0)
  M'.Adj ⟨origV e.1, mem_chainGraph_vertices.mpr
    (Or.inl ⟨_, (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.2.1, rfl⟩)⟩
    ⟨origPartner G edges r e.1 i, origPartner_mem_vertices hr hi⟩

theorem adj_origPartner_iff_edgeSelected {G : Graph} {edges : List (ℕ × ℕ)} {r : ℕ}
    (hr : 0 < r) {M' : (chainGraph G edges r).induced.Subgraph} (hM' : M'.IsPerfectMatching)
    {v i : ℕ} (hv : v ∈ G.vertices) (hi : i < G.edgeList.length)
    (hinc : (G.edgeList.getD i (0, 0)).1 = v ∨ (G.edgeList.getD i (0, 0)).2 = v) :
    M'.Adj ⟨origV v, mem_chainGraph_vertices.mpr (Or.inl ⟨v, hv, rfl⟩)⟩
        ⟨origPartner G edges r v i, origPartner_mem_vertices hr hi⟩ ↔
      edgeSelected hr M' i hi := by
  rcases hinc with he1 | he2
  · subst he1; rfl
  · have hne := (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.1
    have hne1 : (G.edgeList.getD i (0, 0)).1 ≠ v := he2 ▸ hne
    unfold edgeSelected
    dsimp only
    cases hm : inMatchingBool edges (G.edgeList.getD i (0, 0))
    · have hp1 : (⟨origPartner G edges r (G.edgeList.getD i (0, 0)).1 i,
          origPartner_mem_vertices hr hi⟩ : { w // w ∈ (chainGraph G edges r).vertices }) =
          ⟨gy1 (i * r + 0), mem_chainGraph_vertices.mpr
            (Or.inr ⟨i, hi, hm, 0, hr, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩)⟩ :=
        Subtype.ext (by
          dsimp only [origPartner]; rw [hm]
          simp only [Bool.false_eq_true, ↓reduceIte])
      have hp2 : (⟨origPartner G edges r v i, origPartner_mem_vertices hr hi⟩ :
          { w // w ∈ (chainGraph G edges r).vertices }) =
          ⟨gx3 (i * r + (r - 1)), mem_chainGraph_vertices.mpr
            (Or.inr ⟨i, hi, hm, r - 1, by omega, Or.inr (Or.inr (Or.inl rfl))⟩)⟩ :=
        Subtype.ext (by
          dsimp only [origPartner]; rw [hm]
          simp only [Bool.false_eq_true, ↓reduceIte, ite_eq_right hne1])
      have hv_eq : (⟨origV v, mem_chainGraph_vertices.mpr (Or.inl ⟨v, hv, rfl⟩)⟩ :
          { w // w ∈ (chainGraph G edges r).vertices }) =
          blockNextVert r hi hm (r - 1) :=
        Subtype.ext (by rw [blockNextVert_val, ite_eq_right (by omega), he2])
      rw [hp1, hp2, hv_eq]
      exact ⟨fun h ↦ ((chain_active_propagate hr hi hm hM' (r - 1) (by omega)).2).mp
          (M'.adj_symm h),
        fun h ↦ M'.adj_symm (((chain_active_propagate hr hi hm hM' (r - 1) (by omega)).2).mpr h)⟩
    · have hp1 : (⟨origPartner G edges r (G.edgeList.getD i (0, 0)).1 i,
          origPartner_mem_vertices hr hi⟩ : { w // w ∈ (chainGraph G edges r).vertices }) =
          ⟨origV v, mem_chainGraph_vertices.mpr (Or.inl ⟨v, hv, rfl⟩)⟩ :=
        Subtype.ext (by
          dsimp only [origPartner]; rw [hm]
          simp only [↓reduceIte, he2])
      have hp2 : (⟨origPartner G edges r v i, origPartner_mem_vertices hr hi⟩ :
          { w // w ∈ (chainGraph G edges r).vertices }) =
          ⟨origV (G.edgeList.getD i (0, 0)).1, mem_chainGraph_vertices.mpr
            (Or.inl ⟨_, (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.2.1, rfl⟩)⟩ :=
        Subtype.ext (by
          dsimp only [origPartner]; rw [hm]
          simp only [↓reduceIte, ite_eq_right hne1])
      rw [hp1, hp2]
      exact ⟨M'.adj_symm, M'.adj_symm⟩

/-- The spanning subgraph of `G.induced` projected from a perfect matching `M'` of
`chainGraph G edges r` by keeping each edge `i` satisfying `edgeSelected hr M' i hi`. -/
def projPM {G : Graph} {edges : List (ℕ × ℕ)} {r : ℕ} (hr : 0 < r)
    (M' : (chainGraph G edges r).induced.Subgraph) : G.induced.Subgraph where
  verts := Set.univ
  Adj u v := ∃ (i : ℕ) (hi : i < G.edgeList.length), edgeSelected hr M' i hi ∧
    (G.edgeList.getD i (0, 0) = (u.val, v.val) ∨ G.edgeList.getD i (0, 0) = (v.val, u.val))
  adj_sub := by
    intro u v ⟨i, hi, _, hpair⟩
    obtain ⟨he_mem, hne, _, _⟩ := Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)
    rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
    rcases hpair with hp | hp
    · have h1 : (G.edgeList.getD i (0, 0)).1 = u.val := congrArg Prod.fst hp
      have h2 : (G.edgeList.getD i (0, 0)).2 = v.val := congrArg Prod.snd hp
      exact ⟨h1 ▸ h2 ▸ hne, Or.inl (hp ▸ he_mem)⟩
    · have h1 : (G.edgeList.getD i (0, 0)).1 = v.val := congrArg Prod.fst hp
      have h2 : (G.edgeList.getD i (0, 0)).2 = u.val := congrArg Prod.snd hp
      exact ⟨(h1 ▸ h2 ▸ hne).symm, Or.inr (hp ▸ he_mem)⟩
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun _ _ ⟨i, hi, hs, hp⟩ ↦ ⟨i, hi, hs, hp.symm⟩⟩

theorem projPM_adj {G : Graph} {edges : List (ℕ × ℕ)} {r : ℕ} (hr : 0 < r)
    {M' : (chainGraph G edges r).induced.Subgraph} {u v : { x // x ∈ G.vertices }} :
    (projPM hr M').Adj u v ↔
      ∃ (i : ℕ) (hi : i < G.edgeList.length), edgeSelected hr M' i hi ∧
        (G.edgeList.getD i (0, 0) = (u.val, v.val) ∨ G.edgeList.getD i (0, 0) = (v.val, u.val)) :=
  by rfl

theorem isPerfectMatching_projPM {G : Graph} {edges : List (ℕ × ℕ)} {r : ℕ} (hr : 0 < r)
    {M' : (chainGraph G edges r).induced.Subgraph} (hM' : M'.IsPerfectMatching) :
    (projPM hr M').IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]
  intro u
  let u' : { w // w ∈ (chainGraph G edges r).vertices } :=
    ⟨origV u.val, mem_chainGraph_vertices.mpr (Or.inl ⟨u.val, u.2, rfl⟩)⟩
  obtain ⟨y, huy, huniq_y⟩ := Subgraph.isPerfectMatching_iff.mp hM' u'
  obtain ⟨i, hi, hinc, hy_eq⟩ := (chainGraph_adj_origV hr u.2).mp (M'.adj_sub huy)
  have hy_sub : y = ⟨origPartner G edges r u.val i, origPartner_mem_vertices hr hi⟩ :=
    Subtype.ext hy_eq
  have hsel : edgeSelected hr M' i hi :=
    (adj_origPartner_iff_edgeSelected hr hM' u.2 hi hinc).mp (hy_sub ▸ huy)
  obtain ⟨_, hne_i, he1, he2⟩ := Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)
  let mate : { v // v ∈ G.vertices } :=
    if (G.edgeList.getD i (0, 0)).1 = u.val then
      ⟨(G.edgeList.getD i (0, 0)).2, he2⟩
    else
      ⟨(G.edgeList.getD i (0, 0)).1, he1⟩
  have hadj_mate : (projPM hr M').Adj u mate := by
    refine ⟨i, hi, hsel, ?_⟩
    rcases hinc with h1 | h2
    · exact Or.inl (Prod.ext h1 (by dsimp [mate]; rw [ite_eq_left h1]))
    · have hn1 : (G.edgeList.getD i (0, 0)).1 ≠ u.val := h2 ▸ hne_i
      exact Or.inr (Prod.ext (by dsimp [mate]; rw [ite_eq_right hn1]) h2)
  refine ⟨mate, hadj_mate, fun v huv ↦ ?_⟩
  obtain ⟨j, hj, hsel_j, hp_j⟩ := huv
  have hinc_j : (G.edgeList.getD j (0, 0)).1 = u.val ∨ (G.edgeList.getD j (0, 0)).2 = u.val := by
    rcases hp_j with hp | hp
    · exact Or.inl (congrArg Prod.fst hp)
    · exact Or.inr (congrArg Prod.snd hp)
  have hadj_j := (adj_origPartner_iff_edgeSelected hr hM' u.2 hj hinc_j).mpr hsel_j
  have hy_j := huniq_y _ hadj_j
  have hij : j = i :=
    origPartner_inj hr hj hi hinc_j hinc (congrArg Subtype.val hy_j |>.trans hy_eq)
  subst hij
  apply Subtype.ext
  rcases hp_j with hp | hp
  · have h1 : (G.edgeList.getD j (0, 0)).1 = u.val := congrArg Prod.fst hp
    have h2 : (G.edgeList.getD j (0, 0)).2 = v.val := congrArg Prod.snd hp
    dsimp [mate]; rw [ite_eq_left h1]; exact h2.symm
  · have h1 : (G.edgeList.getD j (0, 0)).1 = v.val := congrArg Prod.fst hp
    have h2 : (G.edgeList.getD j (0, 0)).2 = u.val := congrArg Prod.snd hp
    have hn1 : (G.edgeList.getD j (0, 0)).1 ≠ u.val := h2 ▸ hne_i
    dsimp [mate]; rw [ite_eq_right hn1]; exact h1.symm

end AfshaniGadget

end Papers.arxiv_2608_18617
