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

public import Papers.arxiv_2608_18617.Defs
import CslibFrontier.Computability.Complexity.Problems.Graph.Matching.Positions
import CslibFrontier.Computability.Complexity.Reduction
import Papers.arxiv_2608_18617.AdamsPillar
import Papers.arxiv_2608_18617.AfshaniBlocks
import Papers.arxiv_2608_18617.NPMembership
import Mathlib.Data.List.GetD
import Mathlib.Data.Set.Card

/-!
# External Literature Pillar 2: Afshani–Hatami–Mahmoodian (2004) (`arXiv:2608.18617`)

Proves unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) the
cited `NP`-completeness theorem of Afshani, Hatami, and Mahmoodian (2004), *On the spectrum of the
forced matching number of graphs*, *Australas. J. Combin.* **30**, 147–160
(`\cite{afshani2009spectrum}`, cited in Section 1 at `arXiv.tex:85` and in the proof of Theorem 4
at `arXiv.tex:536`):

* `Papers.arxiv_2608_18617.ForcingPMBipartiteMaxDeg_five_npComplete`:
  `ForcingPM` restricted to bipartite graphs of maximum degree at most `5` is `NP`-complete.
-/

public section

namespace Papers.arxiv_2608_18617

open _root_.SimpleGraph PaperLib Cslib.Complexity Turing.MultiTapeTM
open AfshaniGadget

/-! ### Perfect-matching lift `liftPM` and round-trip identities -/

private def edgeInM₁ (G : Graph) (M₁ : G.induced.Subgraph) (i : ℕ)
    (hi : i < G.edgeList.length) : Prop :=
  M₁.Adj ⟨(G.edgeList.getD i (0, 0)).1, (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.2.1⟩
    ⟨(G.edgeList.getD i (0, 0)).2, (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.2.2⟩

private def liftDirEdge (G : Graph) (edges : List (ℕ × ℕ)) (r : ℕ)
    (M₁ : G.induced.Subgraph) (a b : ℕ) : Prop :=
  ∃ (i : ℕ) (hi : i < G.edgeList.length),
    let e := G.edgeList.getD i (0, 0)
    (inMatchingBool edges e = true ∧ edgeInM₁ G M₁ i hi ∧ a = origV e.1 ∧ b = origV e.2) ∨
    (inMatchingBool edges e = false ∧ edgeInM₁ G M₁ i hi ∧
      ((∃ t < r,
          let c := i * r + t
          let prev := if t = 0 then origV e.1 else gx3 (i * r + (t - 1))
          (a = prev ∧ b = gy1 c) ∨ (a = gx1 c ∧ b = gy2 c) ∨ (a = gx2 c ∧ b = gy3 c)) ∨
        (a = gx3 (i * r + (r - 1)) ∧ b = origV e.2))) ∨
    (inMatchingBool edges e = false ∧ ¬ edgeInM₁ G M₁ i hi ∧
      ∃ t < r,
        let c := i * r + t
        (a = gx1 c ∧ b = gy1 c) ∨ (a = gx2 c ∧ b = gy2 c) ∨ (a = gx3 c ∧ b = gy3 c))

private theorem liftDirEdge_sub {G : Graph} {edges : List (ℕ × ℕ)} {r : ℕ}
    {M₁ : G.induced.Subgraph} {a b : ℕ}
    (h : liftDirEdge G edges r M₁ a b) :
    a ≠ b ∧ (a, b) ∈ (chainGraph G edges r).edges := by
  obtain ⟨i, hi, ⟨hm, _, rfl, rfl⟩ | ⟨hm, _, ⟨t, ht, hp⟩ | ⟨rfl, rfl⟩⟩ | ⟨hm, _, t, ht, hp⟩⟩ := h
  · have hne := (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.1
    exact ⟨by dsimp [origV]; omega, mem_chainGraph_edges.mpr ⟨i, hi, Or.inl ⟨hm, rfl⟩⟩⟩
  · rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hne : (if t = 0 then origV (G.edgeList.getD i (0, 0)).1
          else gx3 (i * r + (t - 1))) ≠ gy1 (i * r + t) := by
        by_cases ht0 : t = 0
        · rw [ite_eq_left ht0]; dsimp [origV, gy1]; omega
        · rw [ite_eq_right ht0]; dsimp [gx3, gy1]; omega
      exact ⟨hne, mem_chainGraph_edges.mpr ⟨i, hi, Or.inr ⟨hm, Or.inl ⟨t, ht, Or.inl rfl⟩⟩⟩⟩
    · exact ⟨by dsimp [gx1, gy2]; omega, mem_chainGraph_edges.mpr ⟨i, hi, Or.inr ⟨hm,
        Or.inl ⟨t, ht, Or.inr (Or.inr (Or.inl rfl))⟩⟩⟩⟩
    · exact ⟨by dsimp [gx2, gy3]; omega, mem_chainGraph_edges.mpr ⟨i, hi, Or.inr ⟨hm,
        Or.inl ⟨t, ht, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩⟩⟩⟩
  · exact ⟨by dsimp [gx3, origV]; omega,
      mem_chainGraph_edges.mpr ⟨i, hi, Or.inr ⟨hm, Or.inr rfl⟩⟩⟩
  · rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by dsimp [gx1, gy1]; omega, mem_chainGraph_edges.mpr ⟨i, hi, Or.inr ⟨hm,
        Or.inl ⟨t, ht, Or.inr (Or.inl rfl)⟩⟩⟩⟩
    · exact ⟨by dsimp [gx2, gy2]; omega, mem_chainGraph_edges.mpr ⟨i, hi, Or.inr ⟨hm,
        Or.inl ⟨t, ht, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩⟩⟩⟩
    · exact ⟨by dsimp [gx3, gy3]; omega, mem_chainGraph_edges.mpr ⟨i, hi, Or.inr ⟨hm,
        Or.inl ⟨t, ht, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))⟩⟩⟩⟩

private def liftPM (G : Graph) (edges : List (ℕ × ℕ)) (r : ℕ)
    (M₁ : G.induced.Subgraph) : (chainGraph G edges r).induced.Subgraph where
  verts := Set.univ
  Adj u v := liftDirEdge G edges r M₁ u.val v.val ∨ liftDirEdge G edges r M₁ v.val u.val
  adj_sub := by
    intro u v h
    rcases h with hd | hd
    · obtain ⟨hne, hed⟩ := liftDirEdge_sub hd
      exact (Graph.induced_adj.trans Graph.toSimpleGraph_adj).mpr ⟨hne, Or.inl hed⟩
    · obtain ⟨hne, hed⟩ := liftDirEdge_sub hd
      exact (Graph.induced_adj.trans Graph.toSimpleGraph_adj).mpr ⟨hne.symm, Or.inr hed⟩
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun _ _ h ↦ h.symm⟩

private theorem liftPM_adj_origV {G : Graph} {edges : List (ℕ × ℕ)} {r v : ℕ}
    (hr : 0 < r) (hv : v ∈ G.vertices) {M₁ : G.induced.Subgraph}
    {y : { w // w ∈ (chainGraph G edges r).vertices }} :
    (liftPM G edges r M₁).Adj
        ⟨origV v, mem_chainGraph_vertices.mpr (Or.inl ⟨v, hv, rfl⟩)⟩ y ↔
      ∃ (i : ℕ) (hi : i < G.edgeList.length), edgeInM₁ G M₁ i hi ∧
        ((G.edgeList.getD i (0, 0)).1 = v ∨ (G.edgeList.getD i (0, 0)).2 = v) ∧
        y.val = origPartner G edges r v i := by
  dsimp [liftPM]
  constructor
  · rintro (⟨j, hj, ⟨hm, hM, ha, hb⟩ | ⟨hm, hM, ⟨t', _, hp⟩ | ⟨ha, _⟩⟩ | ⟨_, _, _, _, hp⟩⟩ |
        ⟨j, hj, ⟨hm, hM, ha, hb⟩ | ⟨hm, hM, ⟨_, _, hp⟩ | ⟨ha, hb⟩⟩ | ⟨_, _, _, _, hp⟩⟩)
    · have he1 : (G.edgeList.getD j (0, 0)).1 = v := by dsimp [origV] at ha; omega
      refine ⟨j, hj, hM, Or.inl he1, ?_⟩
      dsimp [origPartner]; rw [ite_eq_left hm, ite_eq_left he1]; exact hb
    · rcases hp with ⟨ha, hb⟩ | ⟨ha, _⟩ | ⟨ha, _⟩
      · by_cases ht0 : t' = 0
        · rw [ite_eq_left ht0] at ha
          have he1 : (G.edgeList.getD j (0, 0)).1 = v := by dsimp [origV] at ha; omega
          refine ⟨j, hj, hM, Or.inl he1, ?_⟩
          dsimp [origPartner]; rw [hm]
          simp only [Bool.false_eq_true, ↓reduceIte, ite_eq_left he1]
          rw [ht0] at hb; exact hb
        · rw [ite_eq_right ht0] at ha; dsimp [origV, gx3] at ha; omega
      · dsimp [origV, gx1] at ha; omega
      · dsimp [origV, gx2] at ha; omega
    · dsimp [origV, gx3] at ha; omega
    · rcases hp with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ <;> dsimp [origV, gx1, gx2, gx3] at ha <;> omega
    · have hne_j := (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hj)).2.1
      have he2 : (G.edgeList.getD j (0, 0)).2 = v := by dsimp [origV] at hb; omega
      have hne1 : (G.edgeList.getD j (0, 0)).1 ≠ v := he2 ▸ hne_j
      refine ⟨j, hj, hM, Or.inr he2, ?_⟩
      dsimp [origPartner]; rw [ite_eq_left hm, ite_eq_right hne1]; exact ha
    · rcases hp with ⟨_, hb⟩ | ⟨_, hb⟩ | ⟨_, hb⟩ <;> dsimp [origV, gy1, gy2, gy3] at hb <;> omega
    · have hne_j := (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hj)).2.1
      have he2 : (G.edgeList.getD j (0, 0)).2 = v := by dsimp [origV] at hb; omega
      have hne1 : (G.edgeList.getD j (0, 0)).1 ≠ v := he2 ▸ hne_j
      refine ⟨j, hj, hM, Or.inr he2, ?_⟩
      dsimp [origPartner]; rw [hm]
      simp only [Bool.false_eq_true, ↓reduceIte, ite_eq_right hne1]; exact ha
    · rcases hp with ⟨_, hb⟩ | ⟨_, hb⟩ | ⟨_, hb⟩ <;> dsimp [origV, gy1, gy2, gy3] at hb <;> omega
  · rintro ⟨i, hi, hM, hinc, hy⟩
    have hne_i := (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.1
    dsimp [origPartner] at hy
    cases hm : inMatchingBool edges (G.edgeList.getD i (0, 0))
    · rw [hm] at hy; simp only [Bool.false_eq_true, ↓reduceIte] at hy
      rcases hinc with he1 | he2
      · rw [ite_eq_left he1] at hy
        exact Or.inl ⟨i, hi, Or.inr (Or.inl ⟨hm, hM, Or.inl ⟨0, hr,
          Or.inl ⟨by rw [ite_eq_left rfl, he1], hy⟩⟩⟩)⟩
      · have hne1 : (G.edgeList.getD i (0, 0)).1 ≠ v := he2 ▸ hne_i
        rw [ite_eq_right hne1] at hy
        exact Or.inr ⟨i, hi, Or.inr (Or.inl ⟨hm, hM, Or.inr ⟨hy, congrArg origV he2.symm⟩⟩)⟩
    · rw [hm] at hy; simp only [↓reduceIte] at hy
      rcases hinc with he1 | he2
      · rw [ite_eq_left he1] at hy
        exact Or.inl ⟨i, hi, Or.inl ⟨hm, hM, congrArg origV he1.symm, hy⟩⟩
      · have hne1 : (G.edgeList.getD i (0, 0)).1 ≠ v := he2 ▸ hne_i
        rw [ite_eq_right hne1] at hy
        exact Or.inr ⟨i, hi, Or.inl ⟨hm, hM, hy, congrArg origV he2.symm⟩⟩

private theorem isPerfectMatching_liftPM {G : Graph} {edges : List (ℕ × ℕ)} {r : ℕ}
    (hr : 0 < r) {M₁ : G.induced.Subgraph} (hM₁ : M₁.IsPerfectMatching) :
    (liftPM G edges r M₁).IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]
  intro w
  rcases mem_chainGraph_vertices.mp w.2 with
    ⟨v, hv, hw_orig⟩ | ⟨i, hi, hm_i, t, ht, hw_gad⟩
  · have hw_eq : w = ⟨origV v, mem_chainGraph_vertices.mpr (Or.inl ⟨v, hv, rfl⟩)⟩ :=
      Subtype.ext hw_orig
    rw [hw_eq]
    obtain ⟨u, hvu, huniq_u⟩ := Subgraph.isPerfectMatching_iff.mp hM₁ ⟨v, hv⟩
    obtain ⟨i, hi, hget⟩ := Graph.exists_getD_edgeList_of_adj (M₁.adj_sub hvu)
    obtain ⟨_, _, hi1, hi2⟩ := Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)
    have hM_i : edgeInM₁ G M₁ i hi := by
      unfold edgeInM₁
      rcases hget with hp | hp
      · have h1 : (G.edgeList.getD i (0, 0)).1 = v := congrArg Prod.fst hp
        have h2 : (G.edgeList.getD i (0, 0)).2 = u.val := congrArg Prod.snd hp
        have ha : (⟨(G.edgeList.getD i (0, 0)).1, hi1⟩ : { x // x ∈ G.vertices }) = ⟨v, hv⟩ :=
          Subtype.ext h1
        have hb : (⟨(G.edgeList.getD i (0, 0)).2, hi2⟩ : { x // x ∈ G.vertices }) = u :=
          Subtype.ext h2
        exact ha ▸ hb ▸ hvu
      · have h1 : (G.edgeList.getD i (0, 0)).1 = u.val := congrArg Prod.fst hp
        have h2 : (G.edgeList.getD i (0, 0)).2 = v := congrArg Prod.snd hp
        have ha : (⟨(G.edgeList.getD i (0, 0)).1, hi1⟩ : { x // x ∈ G.vertices }) = u :=
          Subtype.ext h1
        have hb : (⟨(G.edgeList.getD i (0, 0)).2, hi2⟩ : { x // x ∈ G.vertices }) = ⟨v, hv⟩ :=
          Subtype.ext h2
        exact ha ▸ hb ▸ M₁.adj_symm hvu
    have hinc_i : (G.edgeList.getD i (0, 0)).1 = v ∨ (G.edgeList.getD i (0, 0)).2 = v := by
      rcases hget with hp | hp
      · exact Or.inl (congrArg Prod.fst hp)
      · exact Or.inr (congrArg Prod.snd hp)
    refine ⟨⟨origPartner G edges r v i, origPartner_mem_vertices hr hi⟩,
      (liftPM_adj_origV hr hv).mpr ⟨i, hi, hM_i, hinc_i, rfl⟩, fun y hy ↦ ?_⟩
    obtain ⟨j, hj, hM_j, hinc_j, hy_val⟩ := (liftPM_adj_origV hr hv).mp hy
    obtain ⟨_, _, hj1, hj2⟩ := Graph.of_mem_edgeList (Graph.getD_edgeList_mem hj)
    have hp_eq : G.edgeList.getD j (0, 0) = G.edgeList.getD i (0, 0) ∨
        G.edgeList.getD j (0, 0) = (G.edgeList.getD i (0, 0)).swap := by
      rcases hinc_j with h1 | h2
      · have ha : (⟨(G.edgeList.getD j (0, 0)).1, hj1⟩ : { x // x ∈ G.vertices }) = ⟨v, hv⟩ :=
          Subtype.ext h1
        have hu_eq : (⟨(G.edgeList.getD j (0, 0)).2, hj2⟩ : { x // x ∈ G.vertices }) = u :=
          huniq_u _ (ha ▸ hM_j)
        have h2u : (G.edgeList.getD j (0, 0)).2 = u.val := congrArg Subtype.val hu_eq
        rcases hget with hp | hp
        · exact Or.inl ((Prod.ext h1 h2u).trans hp.symm)
        · exact Or.inr ((Prod.ext h1 h2u).trans (congrArg Prod.swap hp).symm)
      · have hb : (⟨(G.edgeList.getD j (0, 0)).2, hj2⟩ : { x // x ∈ G.vertices }) = ⟨v, hv⟩ :=
          Subtype.ext h2
        have hu_eq : (⟨(G.edgeList.getD j (0, 0)).1, hj1⟩ : { x // x ∈ G.vertices }) = u :=
          huniq_u _ (M₁.adj_symm (hb ▸ hM_j))
        have h1u : (G.edgeList.getD j (0, 0)).1 = u.val := congrArg Subtype.val hu_eq
        rcases hget with hp | hp
        · exact Or.inr ((Prod.ext h1u h2).trans (congrArg Prod.swap hp).symm)
        · exact Or.inl ((Prod.ext h1u h2).trans hp.symm)
    have hji : j = i := Graph.eq_of_getD_edgeList hj hi hp_eq
    subst hji
    exact Subtype.ext hy_val
  · let c := i * r + t
    have hno_rev_gx : ∀ {x z : ℕ}, (x = gx1 c ∨ x = gx2 c ∨ x = gx3 c) →
        ¬ liftDirEdge G edges r M₁ z x := by
      rintro x z hx ⟨_, _, ⟨_, _, _, hb⟩ | ⟨_, _, ⟨_, _, hp⟩ | ⟨_, hb⟩⟩ | ⟨_, _, _, _, hp⟩⟩
      · rcases hx with rfl | rfl | rfl <;> dsimp [origV, gx1, gx2, gx3] at hb <;> omega
      · rcases hp with ⟨_, hb⟩ | ⟨_, hb⟩ | ⟨_, hb⟩ <;> rcases hx with rfl | rfl | rfl <;>
          dsimp [gx1, gx2, gx3, gy1, gy2, gy3] at hb <;> omega
      · rcases hx with rfl | rfl | rfl <;> dsimp [origV, gx1, gx2, gx3] at hb <;> omega
      · rcases hp with ⟨_, hb⟩ | ⟨_, hb⟩ | ⟨_, hb⟩ <;> rcases hx with rfl | rfl | rfl <;>
          dsimp [gx1, gx2, gx3, gy1, gy2, gy3] at hb <;> omega
    have hno_fwd_gy : ∀ {x z : ℕ}, (x = gy1 c ∨ x = gy2 c ∨ x = gy3 c) →
        ¬ liftDirEdge G edges r M₁ x z := by
      rintro x z hx ⟨_, _, ⟨_, _, ha, _⟩ | ⟨_, _, ⟨t', _, hp⟩ | ⟨ha, _⟩⟩ | ⟨_, _, _, _, hp⟩⟩
      · rcases hx with rfl | rfl | rfl <;> dsimp [origV, gy1, gy2, gy3] at ha <;> omega
      · rcases hp with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩
        · by_cases ht0 : t' = 0
          · rw [ite_eq_left ht0] at ha
            rcases hx with rfl | rfl | rfl <;> dsimp [origV, gy1, gy2, gy3] at ha <;> omega
          · rw [ite_eq_right ht0] at ha
            rcases hx with rfl | rfl | rfl <;> dsimp [gx3, gy1, gy2, gy3] at ha <;> omega
        · rcases hx with rfl | rfl | rfl <;> dsimp [gx1, gy1, gy2, gy3] at ha <;> omega
        · rcases hx with rfl | rfl | rfl <;> dsimp [gx2, gy1, gy2, gy3] at ha <;> omega
      · rcases hx with rfl | rfl | rfl <;> dsimp [gx3, gy1, gy2, gy3] at ha <;> omega
      · rcases hp with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ <;> rcases hx with rfl | rfl | rfl <;>
          dsimp [gx1, gx2, gx3, gy1, gy2, gy3] at ha <;> omega
    classical
    by_cases hact : edgeInM₁ G M₁ i hi
    · rcases hw_gad with hw | hw | hw | hw | hw | hw
      · refine ⟨⟨gy2 c, mem_chainGraph_vertices.mpr
            (Or.inr ⟨i, hi, hm_i, t, ht, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩)⟩,
          Or.inl ⟨i, hi, Or.inr (Or.inl ⟨hm_i, hact, Or.inl ⟨t, ht, Or.inr (Or.inl ⟨hw, rfl⟩)⟩⟩)⟩,
          fun y hy ↦ Subtype.ext ?_⟩
        rcases hy with hd | hd
        · obtain ⟨j, _, ⟨_, _, ha, _⟩ | ⟨_, _, ⟨t', _, hp⟩ | ⟨ha, _⟩⟩ |
            ⟨_, hnMj, t', ht', hp⟩⟩ := hd
          · rw [hw] at ha; dsimp [origV, gx1] at ha; omega
          · rcases hp with ⟨ha, _⟩ | ⟨ha, hb⟩ | ⟨ha, _⟩
            · by_cases ht0 : t' =
              0 <;> [rw [ite_eq_left ht0] at ha; rw [ite_eq_right ht0] at ha] <;>
                rw [hw] at ha <;> dsimp [origV, gx1, gx3] at ha <;> omega
            · rw [hw] at ha; dsimp [gx1, c] at ha
              exact hb.trans (congrArg gy2 (by dsimp [c]; omega))
            · rw [hw] at ha; dsimp [gx1, gx2] at ha; omega
          · rw [hw] at ha; dsimp [gx1, gx3] at ha; omega
          · rcases hp with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩
            · rw [hw] at ha; dsimp [gx1, c] at ha
              have hmul : j * r + t' = i * r + t := by omega
              have hj_eq : j = i :=
                (chain_coord_div j ht').1.symm.trans (hmul ▸ (chain_coord_div i ht).1)
              subst hj_eq; exact (hnMj hact).elim
            · rw [hw] at ha; dsimp [gx1, gx2] at ha; omega
            · rw [hw] at ha; dsimp [gx1, gx3] at ha; omega
        · exact (hno_rev_gx (Or.inl hw) hd).elim
      · refine ⟨⟨gy3 c, mem_chainGraph_vertices.mpr
            (Or.inr ⟨i, hi, hm_i, t, ht, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩)⟩,
          Or.inl ⟨i, hi, Or.inr (Or.inl ⟨hm_i, hact,
            Or.inl ⟨t, ht, Or.inr (Or.inr ⟨hw, rfl⟩)⟩⟩)⟩,
          fun y hy ↦ Subtype.ext ?_⟩
        rcases hy with hd | hd
        · obtain ⟨j, _, ⟨_, _, ha, _⟩ | ⟨_, _, ⟨t', _, hp⟩ | ⟨ha, _⟩⟩ |
            ⟨_, hnMj, t', ht', hp⟩⟩ := hd
          · rw [hw] at ha; dsimp [origV, gx2] at ha; omega
          · rcases hp with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, hb⟩
            · by_cases ht0 : t' =
              0 <;> [rw [ite_eq_left ht0] at ha; rw [ite_eq_right ht0] at ha] <;>
                rw [hw] at ha <;> dsimp [origV, gx2, gx3] at ha <;> omega
            · rw [hw] at ha; dsimp [gx1, gx2] at ha; omega
            · rw [hw] at ha; dsimp [gx2, c] at ha
              exact hb.trans (congrArg gy3 (by dsimp [c]; omega))
          · rw [hw] at ha; dsimp [gx2, gx3] at ha; omega
          · rcases hp with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩
            · rw [hw] at ha; dsimp [gx1, gx2] at ha; omega
            · rw [hw] at ha; dsimp [gx2, c] at ha
              have hmul : j * r + t' = i * r + t := by omega
              have hj_eq : j = i :=
                (chain_coord_div j ht').1.symm.trans (hmul ▸ (chain_coord_div i ht).1)
              subst hj_eq; exact (hnMj hact).elim
            · rw [hw] at ha; dsimp [gx2, gx3] at ha; omega
        · exact (hno_rev_gx (Or.inr (Or.inl hw)) hd).elim
      · refine ⟨blockNextVert r hi hm_i t, ?_, fun y hy ↦ Subtype.ext ?_⟩
        · by_cases hlt : t + 1 < r
          · exact Or.inl ⟨i, hi, Or.inr (Or.inl ⟨hm_i, hact, Or.inl ⟨t + 1, hlt,
              Or.inl ⟨by simp [hw], by rw [blockNextVert_val, ite_eq_left hlt]⟩⟩⟩)⟩
          · have ht_eq : t = r - 1 := by omega
            exact Or.inl ⟨i, hi, Or.inr (Or.inl ⟨hm_i, hact, Or.inr
              ⟨by simp [hw, ht_eq], by rw [blockNextVert_val, ite_eq_right hlt]⟩⟩)⟩
        · rcases hy with hd | hd
          · obtain ⟨j, _, ⟨_, _, ha, _⟩ | ⟨_, _, ⟨t', ht', hp⟩ | ⟨ha, hb⟩⟩ |
              ⟨_, hnMj, t', ht', hp⟩⟩ := hd
            · rw [hw] at ha; dsimp [origV, gx3] at ha; omega
            · rcases hp with ⟨ha, hb⟩ | ⟨ha, _⟩ | ⟨ha, _⟩
              · by_cases ht0 : t' = 0
                · rw [ite_eq_left ht0, hw] at ha; dsimp [origV, gx3] at ha; omega
                · rw [ite_eq_right ht0, hw] at ha; dsimp [gx3, c] at ha
                  have hmul : j * r + (t' - 1) = i * r + t := by omega
                  have hj_eq : j = i :=
                    (chain_coord_div j (by omega : t' - 1 < r)).1.symm.trans
                      (hmul ▸ (chain_coord_div i ht).1)
                  have ht'_eq : t' = t + 1 := by subst hj_eq; omega
                  subst hj_eq ht'_eq
                  rw [blockNextVert_val, ite_eq_left ht']
                  exact hb
              · rw [hw] at ha; dsimp [gx1, gx3] at ha; omega
              · rw [hw] at ha; dsimp [gx2, gx3] at ha; omega
            · rw [hw] at ha; dsimp [gx3, c] at ha
              have hmul : j * r + (r - 1) = i * r + t := by omega
              have hj_eq : j = i :=
                (chain_coord_div j (by omega : r - 1 < r)).1.symm.trans
                  (hmul ▸ (chain_coord_div i ht).1)
              subst hj_eq
              have hnlt : ¬ t + 1 < r := by omega
              rw [blockNextVert_val, ite_eq_right hnlt]
              exact hb
            · rcases hp with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩
              · rw [hw] at ha; dsimp [gx1, gx3] at ha; omega
              · rw [hw] at ha; dsimp [gx2, gx3] at ha; omega
              · rw [hw] at ha; dsimp [gx3, c] at ha
                have hmul : j * r + t' = i * r + t := by omega
                have hj_eq : j = i :=
                  (chain_coord_div j ht').1.symm.trans (hmul ▸ (chain_coord_div i ht).1)
                subst hj_eq; exact (hnMj hact).elim
          · exact (hno_rev_gx (Or.inr (Or.inr hw)) hd).elim
      · refine ⟨blockPrevVert r hi hm_i t ht,
          Or.inr ⟨i, hi, Or.inr (Or.inl ⟨hm_i, hact,
            Or.inl ⟨t, ht, Or.inl ⟨blockPrevVert_val r hi hm_i t ht, hw⟩⟩⟩)⟩,
          fun y hy ↦ Subtype.ext ?_⟩
        rcases hy with hd | hd
        · exact (hno_fwd_gy (Or.inl hw) hd).elim
        · obtain ⟨j, _, ⟨_, _, _, hb⟩ | ⟨_, _, ⟨t', ht', hp⟩ | ⟨_, hb⟩⟩ |
            ⟨_, hnMj, t', ht', hp⟩⟩ := hd
          · rw [hw] at hb; dsimp [origV, gy1] at hb; omega
          · rcases hp with ⟨ha, hb⟩ | ⟨_, hb⟩ | ⟨_, hb⟩
            · rw [hw] at hb; dsimp [gy1, c] at hb
              have hmul : j * r + t' = i * r + t := by omega
              have hj_eq : j = i :=
                (chain_coord_div j ht').1.symm.trans (hmul ▸ (chain_coord_div i ht).1)
              have ht'_eq : t' = t := by subst hj_eq; omega
              subst hj_eq ht'_eq
              rw [blockPrevVert_val]
              exact ha
            · rw [hw] at hb; dsimp [gy1, gy2] at hb; omega
            · rw [hw] at hb; dsimp [gy1, gy3] at hb; omega
          · rw [hw] at hb; dsimp [origV, gy1] at hb; omega
          · rcases hp with ⟨_, hb⟩ | ⟨_, hb⟩ | ⟨_, hb⟩
            · rw [hw] at hb; dsimp [gy1, c] at hb
              have hmul : j * r + t' = i * r + t := by omega
              have hj_eq : j = i :=
                (chain_coord_div j ht').1.symm.trans (hmul ▸ (chain_coord_div i ht).1)
              subst hj_eq; exact (hnMj hact).elim
            · rw [hw] at hb; dsimp [gy1, gy2] at hb; omega
            · rw [hw] at hb; dsimp [gy1, gy3] at hb; omega
      · refine ⟨⟨gx1 c, mem_chainGraph_vertices.mpr (Or.inr ⟨i, hi, hm_i, t, ht, Or.inl rfl⟩)⟩,
          Or.inr ⟨i, hi, Or.inr (Or.inl ⟨hm_i, hact,
            Or.inl ⟨t, ht, Or.inr (Or.inl ⟨rfl, hw⟩)⟩⟩)⟩,
          fun y hy ↦ Subtype.ext ?_⟩
        rcases hy with hd | hd
        · exact (hno_fwd_gy (Or.inr (Or.inl hw)) hd).elim
        · obtain ⟨j, _, ⟨_, _, _, hb⟩ | ⟨_, _, ⟨t', _, hp⟩ | ⟨_, hb⟩⟩ |
            ⟨_, hnMj, t', ht', hp⟩⟩ := hd
          · rw [hw] at hb; dsimp [origV, gy2] at hb; omega
          · rcases hp with ⟨_, hb⟩ | ⟨ha, hb⟩ | ⟨_, hb⟩
            · rw [hw] at hb; dsimp [gy1, gy2] at hb; omega
            · rw [hw] at hb; dsimp [gy2, c] at hb
              exact ha.trans (congrArg gx1 (by dsimp [c]; omega))
            · rw [hw] at hb; dsimp [gy2, gy3] at hb; omega
          · rw [hw] at hb; dsimp [origV, gy2] at hb; omega
          · rcases hp with ⟨_, hb⟩ | ⟨_, hb⟩ | ⟨_, hb⟩
            · rw [hw] at hb; dsimp [gy1, gy2] at hb; omega
            · rw [hw] at hb; dsimp [gy2, c] at hb
              have hmul : j * r + t' = i * r + t := by omega
              have hj_eq : j = i :=
                (chain_coord_div j ht').1.symm.trans (hmul ▸ (chain_coord_div i ht).1)
              subst hj_eq; exact (hnMj hact).elim
            · rw [hw] at hb; dsimp [gy2, gy3] at hb; omega
      · refine ⟨⟨gx2 c, mem_chainGraph_vertices.mpr
            (Or.inr ⟨i, hi, hm_i, t, ht, Or.inr (Or.inl rfl)⟩)⟩,
          Or.inr ⟨i, hi, Or.inr (Or.inl ⟨hm_i, hact,
            Or.inl ⟨t, ht, Or.inr (Or.inr ⟨rfl, hw⟩)⟩⟩)⟩,
          fun y hy ↦ Subtype.ext ?_⟩
        rcases hy with hd | hd
        · exact (hno_fwd_gy (Or.inr (Or.inr hw)) hd).elim
        · obtain ⟨j, _, ⟨_, _, _, hb⟩ | ⟨_, _, ⟨t', _, hp⟩ | ⟨_, hb⟩⟩ |
            ⟨_, hnMj, t', ht', hp⟩⟩ := hd
          · rw [hw] at hb; dsimp [origV, gy3] at hb; omega
          · rcases hp with ⟨_, hb⟩ | ⟨_, hb⟩ | ⟨ha, hb⟩
            · rw [hw] at hb; dsimp [gy1, gy3] at hb; omega
            · rw [hw] at hb; dsimp [gy2, gy3] at hb; omega
            · rw [hw] at hb; dsimp [gy3, c] at hb
              exact ha.trans (congrArg gx2 (by dsimp [c]; omega))
          · rw [hw] at hb; dsimp [origV, gy3] at hb; omega
          · rcases hp with ⟨_, hb⟩ | ⟨_, hb⟩ | ⟨_, hb⟩
            · rw [hw] at hb; dsimp [gy1, gy3] at hb; omega
            · rw [hw] at hb; dsimp [gy2, gy3] at hb; omega
            · rw [hw] at hb; dsimp [gy3, c] at hb
              have hmul : j * r + t' = i * r + t := by omega
              have hj_eq : j = i :=
                (chain_coord_div j ht').1.symm.trans (hmul ▸ (chain_coord_div i ht).1)
              subst hj_eq; exact (hnMj hact).elim
    · rcases hw_gad with hw | hw | hw | hw | hw | hw
      · refine ⟨⟨gy1 c, mem_chainGraph_vertices.mpr
            (Or.inr ⟨i, hi, hm_i, t, ht, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩)⟩,
          Or.inl ⟨i, hi, Or.inr (Or.inr ⟨hm_i, hact, t, ht, Or.inl ⟨hw, rfl⟩⟩)⟩,
          fun y hy ↦ Subtype.ext ?_⟩
        rcases hy with hd | hd
        · obtain ⟨j, _, ⟨_, _, ha, _⟩ | ⟨_, hMj, ⟨t', ht', hp⟩ | ⟨ha, _⟩⟩ |
            ⟨_, _, t', _, hp⟩⟩ := hd
          · rw [hw] at ha; dsimp [origV, gx1] at ha; omega
          · rcases hp with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩
            · by_cases ht0 : t' =
              0 <;> [rw [ite_eq_left ht0] at ha; rw [ite_eq_right ht0] at ha] <;>
                rw [hw] at ha <;> dsimp [origV, gx1, gx3] at ha <;> omega
            · rw [hw] at ha; dsimp [gx1, c] at ha
              have hmul : j * r + t' = i * r + t := by omega
              have hj_eq : j = i :=
                (chain_coord_div j ht').1.symm.trans (hmul ▸ (chain_coord_div i ht).1)
              subst hj_eq; exact (hact hMj).elim
            · rw [hw] at ha; dsimp [gx1, gx2] at ha; omega
          · rw [hw] at ha; dsimp [gx1, gx3] at ha; omega
          · rcases hp with ⟨ha, hb⟩ | ⟨ha, _⟩ | ⟨ha, _⟩
            · rw [hw] at ha; dsimp [gx1, c] at ha
              exact hb.trans (congrArg gy1 (by dsimp [c]; omega))
            · rw [hw] at ha; dsimp [gx1, gx2] at ha; omega
            · rw [hw] at ha; dsimp [gx1, gx3] at ha; omega
        · exact (hno_rev_gx (Or.inl hw) hd).elim
      · refine ⟨⟨gy2 c, mem_chainGraph_vertices.mpr
            (Or.inr ⟨i, hi, hm_i, t, ht, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩)⟩,
          Or.inl ⟨i, hi, Or.inr (Or.inr ⟨hm_i, hact, t, ht, Or.inr (Or.inl ⟨hw, rfl⟩)⟩)⟩,
          fun y hy ↦ Subtype.ext ?_⟩
        rcases hy with hd | hd
        · obtain ⟨j, _, ⟨_, _, ha, _⟩ | ⟨_, hMj, ⟨t', ht', hp⟩ | ⟨ha, _⟩⟩ |
            ⟨_, _, t', _, hp⟩⟩ := hd
          · rw [hw] at ha; dsimp [origV, gx2] at ha; omega
          · rcases hp with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩
            · by_cases ht0 : t' =
              0 <;> [rw [ite_eq_left ht0] at ha; rw [ite_eq_right ht0] at ha] <;>
                rw [hw] at ha <;> dsimp [origV, gx2, gx3] at ha <;> omega
            · rw [hw] at ha; dsimp [gx1, gx2] at ha; omega
            · rw [hw] at ha; dsimp [gx2, c] at ha
              have hmul : j * r + t' = i * r + t := by omega
              have hj_eq : j = i :=
                (chain_coord_div j ht').1.symm.trans (hmul ▸ (chain_coord_div i ht).1)
              subst hj_eq; exact (hact hMj).elim
          · rw [hw] at ha; dsimp [gx2, gx3] at ha; omega
          · rcases hp with ⟨ha, _⟩ | ⟨ha, hb⟩ | ⟨ha, _⟩
            · rw [hw] at ha; dsimp [gx1, gx2] at ha; omega
            · rw [hw] at ha; dsimp [gx2, c] at ha
              exact hb.trans (congrArg gy2 (by dsimp [c]; omega))
            · rw [hw] at ha; dsimp [gx2, gx3] at ha; omega
        · exact (hno_rev_gx (Or.inr (Or.inl hw)) hd).elim
      · refine ⟨⟨gy3 c, mem_chainGraph_vertices.mpr
            (Or.inr ⟨i, hi, hm_i, t, ht, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩)⟩,
          Or.inl ⟨i, hi, Or.inr (Or.inr ⟨hm_i, hact, t, ht, Or.inr (Or.inr ⟨hw, rfl⟩)⟩)⟩,
          fun y hy ↦ Subtype.ext ?_⟩
        rcases hy with hd | hd
        · obtain ⟨j, _, ⟨_, _, ha, _⟩ | ⟨_, hMj, ⟨t', _, hp⟩ | ⟨ha, _⟩⟩ |
            ⟨_, _, t', _, hp⟩⟩ := hd
          · rw [hw] at ha; dsimp [origV, gx3] at ha; omega
          · rcases hp with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩
            · by_cases ht0 : t' = 0
              · rw [ite_eq_left ht0, hw] at ha; dsimp [origV, gx3] at ha; omega
              · rw [ite_eq_right ht0, hw] at ha; dsimp [gx3, c] at ha
                have hmul : j * r + (t' - 1) = i * r + t := by omega
                have hj_eq : j = i :=
                  (chain_coord_div j (by omega : t' - 1 < r)).1.symm.trans
                    (hmul ▸ (chain_coord_div i ht).1)
                subst hj_eq; exact (hact hMj).elim
            · rw [hw] at ha; dsimp [gx1, gx3] at ha; omega
            · rw [hw] at ha; dsimp [gx2, gx3] at ha; omega
          · rw [hw] at ha; dsimp [gx3, c] at ha
            have hmul : j * r + (r - 1) = i * r + t := by omega
            have hj_eq : j = i :=
              (chain_coord_div j (by omega : r - 1 < r)).1.symm.trans
                (hmul ▸ (chain_coord_div i ht).1)
            subst hj_eq; exact (hact hMj).elim
          · rcases hp with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, hb⟩
            · rw [hw] at ha; dsimp [gx1, gx3] at ha; omega
            · rw [hw] at ha; dsimp [gx2, gx3] at ha; omega
            · rw [hw] at ha; dsimp [gx3, c] at ha
              exact hb.trans (congrArg gy3 (by dsimp [c]; omega))
        · exact (hno_rev_gx (Or.inr (Or.inr hw)) hd).elim
      · refine ⟨⟨gx1 c, mem_chainGraph_vertices.mpr (Or.inr ⟨i, hi, hm_i, t, ht, Or.inl rfl⟩)⟩,
          Or.inr ⟨i, hi, Or.inr (Or.inr ⟨hm_i, hact, t, ht, Or.inl ⟨rfl, hw⟩⟩)⟩,
          fun y hy ↦ Subtype.ext ?_⟩
        rcases hy with hd | hd
        · exact (hno_fwd_gy (Or.inl hw) hd).elim
        · obtain ⟨j, _, ⟨_, _, _, hb⟩ | ⟨_, hMj, ⟨t', ht', hp⟩ | ⟨_, hb⟩⟩ |
            ⟨_, _, t', _, hp⟩⟩ := hd
          · rw [hw] at hb; dsimp [origV, gy1] at hb; omega
          · rcases hp with ⟨_, hb⟩ | ⟨_, hb⟩ | ⟨_, hb⟩
            · rw [hw] at hb; dsimp [gy1, c] at hb
              have hmul : j * r + t' = i * r + t := by omega
              have hj_eq : j = i :=
                (chain_coord_div j ht').1.symm.trans (hmul ▸ (chain_coord_div i ht).1)
              subst hj_eq; exact (hact hMj).elim
            · rw [hw] at hb; dsimp [gy1, gy2] at hb; omega
            · rw [hw] at hb; dsimp [gy1, gy3] at hb; omega
          · rw [hw] at hb; dsimp [origV, gy1] at hb; omega
          · rcases hp with ⟨ha, hb⟩ | ⟨_, hb⟩ | ⟨_, hb⟩
            · rw [hw] at hb; dsimp [gy1, c] at hb
              exact ha.trans (congrArg gx1 (by dsimp [c]; omega))
            · rw [hw] at hb; dsimp [gy1, gy2] at hb; omega
            · rw [hw] at hb; dsimp [gy1, gy3] at hb; omega
      · refine ⟨⟨gx2 c, mem_chainGraph_vertices.mpr
            (Or.inr ⟨i, hi, hm_i, t, ht, Or.inr (Or.inl rfl)⟩)⟩,
          Or.inr ⟨i, hi, Or.inr (Or.inr ⟨hm_i, hact, t, ht, Or.inr (Or.inl ⟨rfl, hw⟩)⟩)⟩,
          fun y hy ↦ Subtype.ext ?_⟩
        rcases hy with hd | hd
        · exact (hno_fwd_gy (Or.inr (Or.inl hw)) hd).elim
        · obtain ⟨j, _, ⟨_, _, _, hb⟩ | ⟨_, hMj, ⟨t', ht', hp⟩ | ⟨_, hb⟩⟩ |
            ⟨_, _, t', _, hp⟩⟩ := hd
          · rw [hw] at hb; dsimp [origV, gy2] at hb; omega
          · rcases hp with ⟨_, hb⟩ | ⟨_, hb⟩ | ⟨_, hb⟩
            · rw [hw] at hb; dsimp [gy1, gy2] at hb; omega
            · rw [hw] at hb; dsimp [gy2, c] at hb
              have hmul : j * r + t' = i * r + t := by omega
              have hj_eq : j = i :=
                (chain_coord_div j ht').1.symm.trans (hmul ▸ (chain_coord_div i ht).1)
              subst hj_eq; exact (hact hMj).elim
            · rw [hw] at hb; dsimp [gy2, gy3] at hb; omega
          · rw [hw] at hb; dsimp [origV, gy2] at hb; omega
          · rcases hp with ⟨_, hb⟩ | ⟨ha, hb⟩ | ⟨_, hb⟩
            · rw [hw] at hb; dsimp [gy1, gy2] at hb; omega
            · rw [hw] at hb; dsimp [gy2, c] at hb
              exact ha.trans (congrArg gx2 (by dsimp [c]; omega))
            · rw [hw] at hb; dsimp [gy2, gy3] at hb; omega
      · refine ⟨⟨gx3 c, mem_chainGraph_vertices.mpr
            (Or.inr ⟨i, hi, hm_i, t, ht, Or.inr (Or.inr (Or.inl rfl))⟩)⟩,
          Or.inr ⟨i, hi, Or.inr (Or.inr ⟨hm_i, hact, t, ht, Or.inr (Or.inr ⟨rfl, hw⟩)⟩)⟩,
          fun y hy ↦ Subtype.ext ?_⟩
        rcases hy with hd | hd
        · exact (hno_fwd_gy (Or.inr (Or.inr hw)) hd).elim
        · obtain ⟨j, _, ⟨_, _, _, hb⟩ | ⟨_, hMj, ⟨t', ht', hp⟩ | ⟨_, hb⟩⟩ |
            ⟨_, _, t', _, hp⟩⟩ := hd
          · rw [hw] at hb; dsimp [origV, gy3] at hb; omega
          · rcases hp with ⟨_, hb⟩ | ⟨_, hb⟩ | ⟨_, hb⟩
            · rw [hw] at hb; dsimp [gy1, gy3] at hb; omega
            · rw [hw] at hb; dsimp [gy2, gy3] at hb; omega
            · rw [hw] at hb; dsimp [gy3, c] at hb
              have hmul : j * r + t' = i * r + t := by omega
              have hj_eq : j = i :=
                (chain_coord_div j ht').1.symm.trans (hmul ▸ (chain_coord_div i ht).1)
              subst hj_eq; exact (hact hMj).elim
          · rw [hw] at hb; dsimp [origV, gy3] at hb; omega
          · rcases hp with ⟨_, hb⟩ | ⟨_, hb⟩ | ⟨ha, hb⟩
            · rw [hw] at hb; dsimp [gy1, gy3] at hb; omega
            · rw [hw] at hb; dsimp [gy2, gy3] at hb; omega
            · rw [hw] at hb; dsimp [gy3, c] at hb
              exact ha.trans (congrArg gx3 (by dsimp [c]; omega))

private theorem projPM_liftPM_eq {G : Graph} {edges : List (ℕ × ℕ)} {r : ℕ} (hr : 0 < r)
    {M₁ : G.induced.Subgraph} (hM₁ : M₁.IsPerfectMatching) :
    projPM hr (liftPM G edges r M₁) = M₁ := by
  refine (PaperLib.SimpleGraph.eq_of_isPerfectMatching_of_edgeSet_subset hM₁
    (isPerfectMatching_projPM hr (isPerfectMatching_liftPM hr hM₁)) ?_).symm
  intro s hs
  induction s using Sym2.ind with
  | _ u v =>
    obtain ⟨i, hi, hget⟩ := Graph.exists_getD_edgeList_of_adj (M₁.adj_sub hs)
    obtain ⟨_, _, hi1, hi2⟩ := Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)
    have hM_i : edgeInM₁ G M₁ i hi := by
      unfold edgeInM₁
      rcases hget with hp | hp
      · have h1 : (G.edgeList.getD i (0, 0)).1 = u.val := congrArg Prod.fst hp
        have h2 : (G.edgeList.getD i (0, 0)).2 = v.val := congrArg Prod.snd hp
        have ha : (⟨(G.edgeList.getD i (0, 0)).1, hi1⟩ : { x // x ∈ G.vertices }) = u :=
          Subtype.ext h1
        have hb : (⟨(G.edgeList.getD i (0, 0)).2, hi2⟩ : { x // x ∈ G.vertices }) = v :=
          Subtype.ext h2
        exact ha ▸ hb ▸ hs
      · have h1 : (G.edgeList.getD i (0, 0)).1 = v.val := congrArg Prod.fst hp
        have h2 : (G.edgeList.getD i (0, 0)).2 = u.val := congrArg Prod.snd hp
        have ha : (⟨(G.edgeList.getD i (0, 0)).1, hi1⟩ : { x // x ∈ G.vertices }) = v :=
          Subtype.ext h1
        have hb : (⟨(G.edgeList.getD i (0, 0)).2, hi2⟩ : { x // x ∈ G.vertices }) = u :=
          Subtype.ext h2
        exact ha ▸ hb ▸ M₁.adj_symm hs
    have hsel : edgeSelected hr (liftPM G edges r M₁) i hi :=
      (liftPM_adj_origV hr hi1).mpr ⟨i, hi, hM_i, Or.inl rfl, rfl⟩
    exact (projPM_adj hr).mpr ⟨i, hi, hsel, hget⟩

private theorem eq_liftPM_of_all_inactive {G : Graph} {edges : List (ℕ × ℕ)} {r : ℕ} (hr : 0 < r)
    (hval : IsValidPerfectMatchingInput G edges)
    {M' : (chainGraph G edges r).induced.Subgraph} (hM' : M'.IsPerfectMatching)
    (hproj : projPM hr M' = matchingSubgraph G edges) :
    M' = liftPM G edges r (matchingSubgraph G edges) := by
  let M₀ := matchingSubgraph G edges
  have hM₀ : M₀.IsPerfectMatching := hval.isPerfectMatching
  have hinact : ∀ (i : ℕ) (hi : i < G.edgeList.length),
      inMatchingBool edges (G.edgeList.getD i (0, 0)) = false → ¬ edgeInM₁ G M₀ i hi := by
    intro i hi hm hM
    rw [edgeInM₁, matchingSubgraph_adj] at hM
    have hbool : inMatchingBool edges (G.edgeList.getD i (0, 0)) = true :=
      decide_eq_true hM.2
    dsimp only [inMatchingBool] at hm hbool
    rw [hm] at hbool; cases hbool
  refine (PaperLib.SimpleGraph.eq_of_isPerfectMatching_of_edgeSet_subset
    (isPerfectMatching_liftPM hr hM₀) hM' ?_).symm
  intro s hs
  induction s using Sym2.ind with
  | _ u v =>
    have hdir : ∀ {x y : { w // w ∈ (chainGraph G edges r).vertices }},
        liftDirEdge G edges r M₀ x.val y.val → M'.Adj x y := by
      rintro x y ⟨i, hi, ⟨hm, hM, hx, hy⟩ | ⟨hm, hM, _⟩ | ⟨hm, _, t, ht, hp⟩⟩
      · have hproj_i : (projPM hr M').Adj
            ⟨(G.edgeList.getD i (0, 0)).1,
              (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.2.1⟩
            ⟨(G.edgeList.getD i (0, 0)).2,
              (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.2.2⟩ := by
          rw [hproj]; exact hM
        obtain ⟨j, hj, hsel_j, hp_j⟩ := (projPM_adj hr).mp hproj_i
        have hji : j = i := Graph.eq_of_getD_edgeList hj hi hp_j
        subst hji
        have hx_eq : x = ⟨origV (G.edgeList.getD j (0, 0)).1, mem_chainGraph_vertices.mpr
            (Or.inl ⟨_, (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hj)).2.2.1, rfl⟩)⟩ :=
          Subtype.ext hx
        have hy_eq : y = ⟨origPartner G edges r (G.edgeList.getD j (0, 0)).1 j,
            origPartner_mem_vertices hr hj⟩ :=
          Subtype.ext (by dsimp [origPartner]; rw [ite_eq_left hm, ite_eq_left rfl]; exact hy)
        exact hx_eq ▸ hy_eq ▸ hsel_j
      · exact (hinact i hi hm hM).elim
      · have hnsel : ¬ edgeSelected hr M' i hi := by
          intro hsel
          have hproj_i : (projPM hr M').Adj
              ⟨(G.edgeList.getD i (0, 0)).1,
                (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.2.1⟩
              ⟨(G.edgeList.getD i (0, 0)).2,
                (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.2.2⟩ :=
            (projPM_adj hr).mpr ⟨i, hi, hsel, Or.inl rfl⟩
          rw [hproj] at hproj_i
          exact hinact i hi hm hproj_i
        have hv0_eq : ¬ M'.Adj
            ⟨origV (G.edgeList.getD i (0, 0)).1, mem_chainGraph_vertices.mpr
              (Or.inl ⟨_, (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.2.1, rfl⟩)⟩
            ⟨gy1 (i * r + 0), mem_chainGraph_vertices.mpr
              (Or.inr ⟨i, hi, hm, 0, hr, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩)⟩ := by
          intro h0
          apply hnsel
          unfold edgeSelected
          dsimp only
          have hp0 : (⟨origPartner G edges r (G.edgeList.getD i (0, 0)).1 i,
              origPartner_mem_vertices hr hi⟩ :
              { w // w ∈ (chainGraph G edges r).vertices }) =
              ⟨gy1 (i * r + 0), mem_chainGraph_vertices.mpr
                (Or.inr ⟨i, hi, hm, 0, hr, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩)⟩ :=
            Subtype.ext (by
              dsimp only [origPartner]; rw [hm]
              simp only [Bool.false_eq_true, ↓reduceIte])
          exact hp0 ▸ h0
        have hnprev : ¬ M'.Adj (blockPrevVert r hi hm t ht)
            ⟨gy1 (i * r + t), mem_chainGraph_vertices.mpr
              (Or.inr ⟨i, hi, hm, t, ht, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩)⟩ :=
          mt ((chain_active_propagate hr hi hm hM' t ht).1).mp hv0_eq
        obtain ⟨h11, h22, h33⟩ := (block_inactive_forced hr hi hm ht hM'
          (blockPrevVert r hi hm t ht) (blockPrevVert_val r hi hm t ht)
          (blockNextVert r hi hm t) (blockNextVert_val r hi hm t)).2 hnprev
        rcases hp with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
        · convert h11 using 2
        · convert h22 using 2
        · convert h33 using 2
    rcases hs with h | h
    · exact hdir h
    · exact M'.adj_symm (hdir h)

/-! ### Main reduction correctness and `NP`-completeness of `ForcingPMBipartiteMaxDeg 5` -/

private theorem ncard_edgeSet_le_distinctVertices {G : Graph} {M : G.induced.Subgraph}
    (hM : M.IsPerfectMatching) :
    M.edgeSet.ncard ≤ G.distinctVertices.length := by
  classical
  let mateEdge : { v // v ∈ G.vertices } → Sym2 { v // v ∈ G.vertices } := fun u ↦
    s(u, Classical.choose (Subgraph.isPerfectMatching_iff.mp hM u))
  have hsub : M.edgeSet ⊆ Set.range mateEdge := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have hspec := Classical.choose_spec (Subgraph.isPerfectMatching_iff.mp hM u)
      exact ⟨u, by dsimp [mateEdge]; rw [← hspec.2 v he]⟩
  have h1 : M.edgeSet.ncard ≤ (Set.range mateEdge).ncard :=
    Set.ncard_le_ncard hsub (Set.toFinite _)
  have h2 : (Set.range mateEdge).ncard ≤
      (Set.univ : Set { v // v ∈ G.vertices }).ncard := by
    rw [← Set.image_univ]
    exact Set.ncard_image_le Set.finite_univ
  have h3 : (Set.univ : Set { v // v ∈ G.vertices }).ncard ≤ G.distinctVertices.length := by
    rw [Set.ncard_univ]
    let toFin : { v // v ∈ G.vertices } → G.distinctVertices.toFinset := fun u ↦
      ⟨u.val, List.mem_toFinset.mpr (Graph.mem_distinctVertices.mpr u.2)⟩
    have hinj : Function.Injective toFin := fun _ _ h ↦
      Subtype.ext (Subtype.mk.inj h)
    have hle := Fintype.card_le_of_injective toFin hinj
    rw [Fintype.card_coe, List.toFinset_card_of_nodup G.nodup_distinctVertices] at hle
    rwa [Nat.card_eq_fintype_card]
  exact (h1.trans h2).trans h3

private theorem fgpm3ToFpm5_mem_iff (x : ForcingGPMInstance) :
    x ∈ ForcingGPMBipartiteMaxDeg 3 ↔ fgpm3ToFpm5 x ∈ ForcingPMBipartiteMaxDeg 5 := by
  rw [fgpm3ToFpm5_eq]
  by_cases hvalid :
      (decideValidPerfectMatching x.graph x.matching && decideMaxDegreeLe 3 x.graph) = true
  · rw [ite_eq_left hvalid]
    obtain ⟨hval_b, hdeg_b⟩ := Bool.and_eq_true_iff.mp hvalid
    have hval : IsValidPerfectMatchingInput x.graph x.matching :=
      (decideValidPerfectMatching_eq_true_iff x.graph x.matching).mp hval_b
    have hdeg3 : x.graph.induced.maxDegree ≤ 3 :=
      (decideMaxDegreeLe_eq_true_iff 3 x.graph).mp hdeg_b
    by_cases hlen : decide (x.graph.distinctVertices.length ≤ x.bound) = true
    · rw [ite_eq_left hlen, mem_ForcingGPMBipartiteMaxDeg_iff, mem_ForcingPMBipartiteMaxDeg_iff]
      have hle_k : x.graph.distinctVertices.length ≤ x.bound := of_decide_eq_true hlen
      have hdeg5 : x.graph.induced.maxDegree ≤ 5 := by omega
      rw [and_iff_left hdeg3, and_iff_left hdeg5]
      refine and_congr_left fun _ ↦ ?_
      rw [mem_ForcingGPM_iff, mem_ForcingPM_iff]
      let M₀ := matchingSubgraph x.graph x.matching
      have hF₀ : IsForcingSet x.graph.induced M₀ M₀.edgeSet :=
        (PaperLib.SimpleGraph.isForcingSet_iff).mpr ⟨hval.isPerfectMatching, Set.Subset.rfl,
          fun M' hM' hsub ↦
            (PaperLib.SimpleGraph.eq_of_isPerfectMatching_of_edgeSet_subset
              hval.isPerfectMatching hM' hsub).symm⟩
      have hcard₀ : M₀.edgeSet.ncard ≤ x.bound :=
        (ncard_edgeSet_le_distinctVertices hval.isPerfectMatching).trans hle_k
      exact iff_of_true ⟨hval, M₀.edgeSet, hF₀, hcard₀⟩ ⟨M₀, M₀.edgeSet, hF₀, hcard₀⟩
    · rw [ite_eq_right hlen, mem_ForcingGPMBipartiteMaxDeg_iff, mem_ForcingPMBipartiteMaxDeg_iff]
      have hlt_k : x.bound < x.graph.distinctVertices.length := by
        simp only [decide_eq_true_eq, not_le] at hlen; exact hlen
      let G := x.graph
      let edges := x.matching
      let k := x.bound
      let r := chainRepeats x
      have hr_eq : r = k + 1 := chainRepeats_eq_succ hlt_k
      have hr : 0 < r := by omega
      let G' := chainGraph G edges r
      have hdeg5 : G'.induced.maxDegree ≤ 5 := chainGraph_maxDegree_le_five hr hdeg3
      rw [and_iff_left hdeg3, and_iff_left hdeg5]
      dsimp only
      rw [chainGraph_isBipartite_iff hr]
      refine and_congr_left fun _ ↦ ?_
      rw [mem_ForcingGPM_iff, mem_ForcingPM_iff, and_iff_right hval]
      let M₀ := matchingSubgraph G edges
      have hM₀ : M₀.IsPerfectMatching := hval.isPerfectMatching
      constructor
      · rintro ⟨F, hF, hFk⟩
        let embedOrig : Sym2 { v // v ∈ G.vertices } → Sym2 { w // w ∈ G'.vertices } :=
          Sym2.map fun u ↦ ⟨origV u.val, mem_chainGraph_vertices.mpr (Or.inl ⟨u.val, u.2, rfl⟩)⟩
        let F' : Set (Sym2 { w // w ∈ G'.vertices }) := embedOrig '' F
        have hF'_card : F'.ncard ≤ k := (Set.ncard_image_le (Set.toFinite F)).trans hFk
        have hF'_sub : F' ⊆ (liftPM G edges r M₀).edgeSet := by
          rintro _ ⟨s, hsF, rfl⟩
          have hsM₀ := hF.subset_edgeSet hsF
          induction s using Sym2.ind with
          | _ u v =>
            obtain ⟨i, hi, hget⟩ := Graph.exists_getD_edgeList_of_adj (M₀.adj_sub hsM₀)
            obtain ⟨_, _, hi1, hi2⟩ := Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)
            have hm_true : inMatchingBool edges (G.edgeList.getD i (0, 0)) = true := by
              rw [Subgraph.mem_edgeSet, matchingSubgraph_adj] at hsM₀
              rcases hget with hp | hp
              · rw [hp]; exact decide_eq_true hsM₀.2
              · rw [hp]; exact decide_eq_true hsM₀.2.symm
            have hM_i : edgeInM₁ G M₀ i hi := by
              unfold edgeInM₁
              rcases hget with hp | hp
              · have ha : (⟨(G.edgeList.getD i (0, 0)).1, hi1⟩ : { y // y ∈ G.vertices }) = u :=
                  Subtype.ext (congrArg Prod.fst hp)
                have hb : (⟨(G.edgeList.getD i (0, 0)).2, hi2⟩ : { y // y ∈ G.vertices }) = v :=
                  Subtype.ext (congrArg Prod.snd hp)
                exact ha ▸ hb ▸ hsM₀
              · have ha : (⟨(G.edgeList.getD i (0, 0)).1, hi1⟩ : { y // y ∈ G.vertices }) = v :=
                  Subtype.ext (congrArg Prod.fst hp)
                have hb : (⟨(G.edgeList.getD i (0, 0)).2, hi2⟩ : { y // y ∈ G.vertices }) = u :=
                  Subtype.ext (congrArg Prod.snd hp)
                exact ha ▸ hb ▸ M₀.adj_symm hsM₀
            rcases hget with hp | hp
            · exact Or.inl ⟨i, hi, Or.inl ⟨hm_true, hM_i,
                congrArg origV (congrArg Prod.fst hp).symm,
                congrArg origV (congrArg Prod.snd hp).symm⟩⟩
            · exact Or.inr ⟨i, hi, Or.inl ⟨hm_true, hM_i,
                congrArg origV (congrArg Prod.fst hp).symm,
                congrArg origV (congrArg Prod.snd hp).symm⟩⟩
        refine ⟨liftPM G edges r M₀, F',
          (PaperLib.SimpleGraph.isForcingSet_iff).mpr
            ⟨isPerfectMatching_liftPM hr hM₀, hF'_sub, fun M' hM' hFM' ↦ ?_⟩,
          hF'_card⟩
        have hF_proj : F ⊆ (projPM hr M').edgeSet := by
          intro s hsF
          have hsM₀ := hF.subset_edgeSet hsF
          have hsM' : embedOrig s ∈ M'.edgeSet := hFM' ⟨s, hsF, rfl⟩
          induction s using Sym2.ind with
          | _ u v =>
            obtain ⟨i, hi, hget⟩ := Graph.exists_getD_edgeList_of_adj (M₀.adj_sub hsM₀)
            have hm_true : inMatchingBool edges (G.edgeList.getD i (0, 0)) = true := by
              rw [Subgraph.mem_edgeSet, matchingSubgraph_adj] at hsM₀
              rcases hget with hp | hp
              · rw [hp]; exact decide_eq_true hsM₀.2
              · rw [hp]; exact decide_eq_true hsM₀.2.symm
            have hsel : edgeSelected hr M' i hi := by
              unfold edgeSelected
              dsimp only
              rcases hget with hp | hp
              · have h1 : (G.edgeList.getD i (0, 0)).1 = u.val := congrArg Prod.fst hp
                have h2 : (G.edgeList.getD i (0, 0)).2 = v.val := congrArg Prod.snd hp
                convert M'.adj_symm (M'.adj_symm hsM') using 2
                · exact congrArg origV h1
                · dsimp [origPartner]; rw [ite_eq_left hm_true, ite_eq_left rfl, h2]
              · have h1 : (G.edgeList.getD i (0, 0)).1 = v.val := congrArg Prod.fst hp
                have h2 : (G.edgeList.getD i (0, 0)).2 = u.val := congrArg Prod.snd hp
                convert M'.adj_symm hsM' using 2
                · exact congrArg origV h1
                · dsimp [origPartner]; rw [ite_eq_left hm_true, ite_eq_left rfl, h2]
            exact (projPM_adj hr).mpr ⟨i, hi, hsel, hget⟩
        have hproj_eq : projPM hr M' = M₀ :=
          hF.eq_of_subset (isPerfectMatching_projPM hr hM') hF_proj
        exact eq_liftPM_of_all_inactive hr hval hM' hproj_eq
      · rintro ⟨M', F', hF', hF'k⟩
        have hM' : M'.IsPerfectMatching := hF'.isPerfectMatching
        have hall_inact : ∀ (i : ℕ) (hi : i < G.edgeList.length),
            inMatchingBool edges (G.edgeList.getD i (0, 0)) = false →
              ¬ edgeSelected hr M' i hi := by
          intro i hi hm hsel
          have hv0 : M'.Adj
              ⟨origV (G.edgeList.getD i (0, 0)).1, mem_chainGraph_vertices.mpr
                (Or.inl ⟨_, (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.2.1, rfl⟩)⟩
              ⟨gy1 (i * r + 0), mem_chainGraph_vertices.mpr
                (Or.inr ⟨i, hi, hm, 0, hr, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩)⟩ := by
            unfold edgeSelected at hsel
            dsimp only at hsel
            have hp0 : (⟨origPartner G edges r (G.edgeList.getD i (0, 0)).1 i,
                origPartner_mem_vertices hr hi⟩ : { w // w ∈ G'.vertices }) =
                ⟨gy1 (i * r + 0), mem_chainGraph_vertices.mpr
                  (Or.inr ⟨i, hi, hm, 0, hr, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩)⟩ :=
              Subtype.ext (by
                dsimp only [origPartner]; rw [hm]
                simp only [Bool.false_eq_true, ↓reduceIte])
            exact hp0 ▸ hsel
          have hex_edge : ∀ t : Fin r, ∃ g ∈ F', ∀ w ∈ g, w.val / 8 = i * r + t.val := by
            intro ⟨t, ht⟩
            have hin_t : M'.Adj (blockPrevVert r hi hm t ht)
                ⟨gy1 (i * r + t), mem_chainGraph_vertices.mpr
                  (Or.inr ⟨i, hi, hm, t, ht, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩)⟩ :=
              ((chain_active_propagate hr hi hm hM' t ht).1).mpr hv0
            obtain ⟨M'', hM'', hne_M'', hout_eq⟩ := block_active_exists_swap hr hi hm ht hM'
              (blockPrevVert r hi hm t ht) (blockPrevVert_val r hi hm t ht)
              (blockNextVert r hi hm t) (blockNextVert_val r hi hm t) hin_t
            have hnot_sub : ¬ F' ⊆ M''.edgeSet := fun hsub ↦
              hne_M'' (hF'.eq_of_subset hM'' hsub)
            rw [Set.not_subset] at hnot_sub
            obtain ⟨g, hgF', hg_not⟩ := hnot_sub
            have hgM' := hF'.subset_edgeSet hgF'
            refine ⟨g, hgF', ?_⟩
            induction g using Sym2.ind with
            | _ u v =>
              have hbox_uv : ¬ (u.val / 8 ≠ i * r + t ∨ v.val / 8 ≠ i * r + t ∨
                  u.val % 8 = 0 ∨ v.val % 8 = 0) :=
                fun hcond ↦ hg_not ((hout_eq u v hcond).mpr hgM')
              push Not at hbox_uv
              intro w hw
              rcases Sym2.mem_iff.mp hw with rfl | rfl
              · exact hbox_uv.1
              · exact hbox_uv.2.1
          classical
          let pickF : Fin r → F' := fun t ↦
            ⟨Classical.choose (hex_edge t), (Classical.choose_spec (hex_edge t)).1⟩
          have hinj : Function.Injective pickF := by
            intro t₁ t₂ heq
            apply Fin.ext
            have hg_eq : (pickF t₁).val = (pickF t₂).val := congrArg Subtype.val heq
            have hspec₁ := (Classical.choose_spec (hex_edge t₁)).2
            have hspec₂ := (Classical.choose_spec (hex_edge t₂)).2
            have hex_w : ∃ w, w ∈ (pickF t₁).val := by
              induction (pickF t₁).val using Sym2.ind with
              | _ w _ => exact ⟨w, Sym2.mem_mk_left _ _⟩
            obtain ⟨w, hw⟩ := hex_w
            have hw₁ := hspec₁ w hw
            rw [hg_eq] at hw
            have hw₂ := hspec₂ w hw
            have hmul : i * r + t₁.val = i * r + t₂.val := hw₁.symm.trans hw₂
            omega
          have : Finite F' := Set.toFinite F'
          have hle := Nat.card_le_card_of_injective pickF hinj
          rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_coe_set_eq] at hle
          dsimp only [r, k] at hr_eq hle hF'k
          omega
        have hproj_eq : projPM hr M' = M₀ := by
          refine PaperLib.SimpleGraph.eq_of_isPerfectMatching_of_edgeSet_subset
            (isPerfectMatching_projPM hr hM') hM₀ ?_
          intro s hs
          induction s using Sym2.ind with
          | _ u v =>
            obtain ⟨i, hi, hsel, hp⟩ := (projPM_adj hr).mp hs
            cases hm : inMatchingBool edges (G.edgeList.getD i (0, 0))
            · exact (hall_inact i hi hm hsel).elim
            · rw [Subgraph.mem_edgeSet, matchingSubgraph_adj]
              refine ⟨(projPM hr M').adj_sub ((projPM_adj hr).mpr ⟨i, hi, hsel, hp⟩), ?_⟩
              have hmem := of_decide_eq_true hm
              rcases hp with h | h
              · rw [h] at hmem; exact hmem
              · rw [h] at hmem; exact hmem.symm
        have hM'_eq : M' = liftPM G edges r M₀ :=
          eq_liftPM_of_all_inactive hr hval hM' hproj_eq
        classical
        let m₀Mate : { v // v ∈ G.vertices } → { v // v ∈ G.vertices } := fun u ↦
          Classical.choose (Subgraph.isPerfectMatching_iff.mp hM₀ u)
        have hm₀Mate_adj : ∀ u, M₀.Adj u (m₀Mate u) := fun u ↦
          (Classical.choose_spec (Subgraph.isPerfectMatching_iff.mp hM₀ u)).1
        have horig_div : ∀ {w : ℕ}, w ∈ G'.vertices → w % 8 = 0 → w / 8 ∈ G.vertices := by
          intro w hw h0
          rcases mem_chainGraph_vertices.mp hw with ⟨v, hv, rfl⟩ | ⟨_, _, _, _, _, htag⟩
          · dsimp [origV] at *
            have hd : 8 * v / 8 = v := by omega
            rwa [hd]
          · rcases htag with rfl | rfl | rfl | rfl | rfl | rfl <;>
              dsimp [gx1, gx2, gx3, gy1, gy2, gy3] at h0 <;> omega
        have hgad_idx : ∀ {w : ℕ}, w ∈ G'.vertices → w % 8 ≠ 0 →
            (w / 8) / r < G.edgeList.length := by
          intro w hw hne0
          rcases mem_chainGraph_vertices.mp hw with ⟨_, _, rfl⟩ | ⟨i, hi, _, t, ht, htag⟩
          · dsimp [origV] at hne0; omega
          · have hdiv : w / 8 = i * r + t := by
              rcases htag with rfl | rfl | rfl | rfl | rfl | rfl <;>
                dsimp [gx1, gx2, gx3, gy1, gy2, gy3] <;> omega
            rw [hdiv, (chain_coord_div i ht).1]; exact hi
        have hinact_M₀ : ∀ (i : ℕ) (hi : i < G.edgeList.length),
            inMatchingBool edges (G.edgeList.getD i (0, 0)) = false → ¬ edgeInM₁ G M₀ i hi := by
          intro i hi hm hM
          rw [edgeInM₁, matchingSubgraph_adj] at hM
          have hb : inMatchingBool edges (G.edgeList.getD i (0, 0)) = true :=
            decide_eq_true hM.2
          dsimp only [inMatchingBool] at hm hb
          rw [hm] at hb; cases hb
        have hex_pair : ∀ g : F', ∃ p : { w // w ∈ G'.vertices } × { w // w ∈ G'.vertices },
            g.val = s(p.1, p.2) := by
          rintro ⟨g, _⟩
          induction g using Sym2.ind with
          | _ a b => exact ⟨(a, b), rfl⟩
        let mapPair : { w // w ∈ G'.vertices } → { w // w ∈ G'.vertices } →
            Sym2 { v // v ∈ G.vertices } := fun a b ↦
          if ha0 : a.val % 8 = 0 then
            if hb0 : b.val % 8 = 0 then
              s(⟨a.val / 8, horig_div a.2 ha0⟩, ⟨b.val / 8, horig_div b.2 hb0⟩)
            else
              let i := (b.val / 8) / r
              let u0 : { v // v ∈ G.vertices } :=
                ⟨(G.edgeList.getD i (0, 0)).1,
                  (Graph.of_mem_edgeList (Graph.getD_edgeList_mem (hgad_idx b.2 hb0))).2.2.1⟩
              s(u0, m₀Mate u0)
          else
            let i := (a.val / 8) / r
            let u0 : { v // v ∈ G.vertices } :=
              ⟨(G.edgeList.getD i (0, 0)).1,
                (Graph.of_mem_edgeList (Graph.getD_edgeList_mem (hgad_idx a.2 ha0))).2.2.1⟩
            s(u0, m₀Mate u0)
        let mapEdge : F' → Sym2 { v // v ∈ G.vertices } := fun z ↦
          let p := Classical.choose (hex_pair z)
          mapPair p.1 p.2
        let F : Set (Sym2 { v // v ∈ G.vertices }) := Set.range mapEdge
        have hF_sub : F ⊆ M₀.edgeSet := by
          rintro _ ⟨z, rfl⟩
          let p := Classical.choose (hex_pair z)
          have hp_eq : z.val = s(p.1, p.2) := Classical.choose_spec (hex_pair z)
          have hgL : s(p.1, p.2) ∈ (liftPM G edges r M₀).edgeSet :=
            hp_eq ▸ hM'_eq ▸ hF'.subset_edgeSet z.2
          let a := p.1
          let b := p.2
          change mapPair a b ∈ M₀.edgeSet
          dsimp only [mapPair]
          by_cases ha0 : a.val % 8 = 0
          · rw [dite_eq_left ha0]
            by_cases hb0 : b.val % 8 = 0
            · rw [dite_eq_left hb0]
              rcases hgL with ⟨i, hi, ⟨_, hM, hx, hy⟩ | ⟨hm, hM, _⟩ | ⟨_, _, _, _, hp⟩⟩ |
                  ⟨i, hi, ⟨_, hM, hy, hx⟩ | ⟨hm, hM, _⟩ | ⟨_, _, _, _, hp⟩⟩
              · have ha_eq : (⟨a.val / 8, horig_div a.2 ha0⟩ : { v // v ∈ G.vertices }) =
                    ⟨(G.edgeList.getD i (0, 0)).1,
                      (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.2.1⟩ :=
                  Subtype.ext (by dsimp only; rw [hx]; dsimp [origV]; omega)
                have hb_eq : (⟨b.val / 8, horig_div b.2 hb0⟩ : { v // v ∈ G.vertices }) =
                    ⟨(G.edgeList.getD i (0, 0)).2,
                      (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.2.2⟩ :=
                  Subtype.ext (by dsimp only; rw [hy]; dsimp [origV]; omega)
                rw [Subgraph.mem_edgeSet, ha_eq, hb_eq]
                exact hM
              · exact (hinact_M₀ i hi hm hM).elim
              · rcases hp with ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ <;>
                  rw [hx] at ha0 <;> dsimp [gx1, gx2, gx3] at ha0 <;> omega
              · have ha_eq : (⟨a.val / 8, horig_div a.2 ha0⟩ : { v // v ∈ G.vertices }) =
                    ⟨(G.edgeList.getD i (0, 0)).2,
                      (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.2.2⟩ :=
                  Subtype.ext (by dsimp only; rw [hx]; dsimp [origV]; omega)
                have hb_eq : (⟨b.val / 8, horig_div b.2 hb0⟩ : { v // v ∈ G.vertices }) =
                    ⟨(G.edgeList.getD i (0, 0)).1,
                      (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.2.1⟩ :=
                  Subtype.ext (by dsimp only; rw [hy]; dsimp [origV]; omega)
                rw [Subgraph.mem_edgeSet, ha_eq, hb_eq]
                exact M₀.adj_symm hM
              · exact (hinact_M₀ i hi hm hM).elim
              · rcases hp with ⟨hy, _⟩ | ⟨hy, _⟩ | ⟨hy, _⟩ <;>
                  rw [hy] at hb0 <;> dsimp [gx1, gx2, gx3] at hb0 <;> omega
            · rw [dite_eq_right hb0]; exact hm₀Mate_adj _
          · rw [dite_eq_right ha0]; exact hm₀Mate_adj _
        have hF_card : F.ncard ≤ k := by
          have : Finite F' := Set.toFinite F'
          have hle : F.ncard ≤ F'.ncard := by
            dsimp [F]
            rw [← Set.image_univ]
            exact (Set.ncard_image_le Set.finite_univ).trans
              (by rw [Set.ncard_univ, Nat.card_coe_set_eq])
          exact hle.trans hF'k
        refine ⟨F, (PaperLib.SimpleGraph.isForcingSet_iff).mpr
          ⟨hM₀, hF_sub, fun M₁ hM₁ hFM₁ ↦ ?_⟩, hF_card⟩
        have hF'_lift : F' ⊆ (liftPM G edges r M₁).edgeSet := by
          intro g hg
          let z : F' := ⟨g, hg⟩
          let p := Classical.choose (hex_pair z)
          have hp_eq : g = s(p.1, p.2) := Classical.choose_spec (hex_pair z)
          let a := p.1
          let b := p.2
          have hgL : s(a, b) ∈ (liftPM G edges r M₀).edgeSet :=
            hp_eq ▸ hM'_eq ▸ hF'.subset_edgeSet hg
          have hmapped : mapPair a b ∈ M₁.edgeSet := hFM₁ ⟨z, rfl⟩
          rw [hp_eq]
          rcases hgL with ⟨i, hi, ⟨hm, _, hx, hy⟩ | ⟨hm, hM, _⟩ | ⟨hm, _, t, ht, hp⟩⟩ |
              ⟨i, hi, ⟨hm, _, hy, hx⟩ | ⟨hm, hM, _⟩ | ⟨hm, _, t, ht, hp⟩⟩
          · have ha0 : a.val % 8 = 0 := by rw [hx]; dsimp [origV]; omega
            have hb0 : b.val % 8 = 0 := by rw [hy]; dsimp [origV]; omega
            dsimp only [mapPair] at hmapped
            rw [dite_eq_left ha0, dite_eq_left hb0] at hmapped
            have ha_eq : (⟨a.val / 8, horig_div a.2 ha0⟩ : { v // v ∈ G.vertices }) =
                ⟨(G.edgeList.getD i (0, 0)).1,
                  (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.2.1⟩ :=
              Subtype.ext (by dsimp only; rw [hx]; dsimp [origV]; omega)
            have hb_eq : (⟨b.val / 8, horig_div b.2 hb0⟩ : { v // v ∈ G.vertices }) =
                ⟨(G.edgeList.getD i (0, 0)).2,
                  (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.2.2⟩ :=
              Subtype.ext (by dsimp only; rw [hy]; dsimp [origV]; omega)
            rw [Subgraph.mem_edgeSet, ha_eq, hb_eq] at hmapped
            exact Or.inl ⟨i, hi, Or.inl ⟨hm, hmapped, hx, hy⟩⟩
          · exact (hinact_M₀ i hi hm hM).elim
          · have ha0 : ¬ a.val % 8 = 0 := by
              rcases hp with ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ <;>
                rw [hx] <;> dsimp [gx1, gx2, gx3] <;> omega
            dsimp only [mapPair] at hmapped
            rw [dite_eq_right ha0] at hmapped
            have hdiv_i : (a.val / 8) / r = i := by
              have hw8 : a.val / 8 = i * r + t := by
                rcases hp with ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ <;>
                  rw [hx] <;> dsimp [gx1, gx2, gx3] <;> omega
              rw [hw8, (chain_coord_div i ht).1]
            let u0 : { v // v ∈ G.vertices } :=
              ⟨(G.edgeList.getD i (0, 0)).1,
                (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.2.1⟩
            have hu0_eq : (⟨(G.edgeList.getD ((a.val / 8) / r) (0, 0)).1,
                (Graph.of_mem_edgeList
                  (Graph.getD_edgeList_mem (hgad_idx a.2 ha0))).2.2.1⟩ :
                { v // v ∈ G.vertices }) = u0 :=
              Subtype.ext (by simp [hdiv_i, u0])
            rw [Subgraph.mem_edgeSet, hu0_eq] at hmapped
            have hnM₁_i : ¬ edgeInM₁ G M₁ i hi := by
              intro hM₁_i
              obtain ⟨_, -, huniq_M₁⟩ := Subgraph.isPerfectMatching_iff.mp hM₁ u0
              have heq_v := (huniq_M₁ _ hM₁_i).trans (huniq_M₁ _ hmapped).symm
              have hm0 := hm₀Mate_adj u0
              rw [← heq_v] at hm0
              exact hinact_M₀ i hi hm hm0
            exact Or.inl ⟨i, hi, Or.inr (Or.inr ⟨hm, hnM₁_i, t, ht, hp⟩)⟩
          · have ha0 : a.val % 8 = 0 := by rw [hx]; dsimp [origV]; omega
            have hb0 : b.val % 8 = 0 := by rw [hy]; dsimp [origV]; omega
            dsimp only [mapPair] at hmapped
            rw [dite_eq_left ha0, dite_eq_left hb0] at hmapped
            have ha_eq : (⟨a.val / 8, horig_div a.2 ha0⟩ : { v // v ∈ G.vertices }) =
                ⟨(G.edgeList.getD i (0, 0)).2,
                  (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.2.2⟩ :=
              Subtype.ext (by dsimp only; rw [hx]; dsimp [origV]; omega)
            have hb_eq : (⟨b.val / 8, horig_div b.2 hb0⟩ : { v // v ∈ G.vertices }) =
                ⟨(G.edgeList.getD i (0, 0)).1,
                  (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.2.1⟩ :=
              Subtype.ext (by dsimp only; rw [hy]; dsimp [origV]; omega)
            rw [Subgraph.mem_edgeSet, ha_eq, hb_eq] at hmapped
            exact Or.inr ⟨i, hi, Or.inl ⟨hm, M₁.adj_symm hmapped, hy, hx⟩⟩
          · exact (hinact_M₀ i hi hm hM).elim
          · have ha0 : ¬ a.val % 8 = 0 := by
              rcases hp with ⟨_, hx⟩ | ⟨_, hx⟩ | ⟨_, hx⟩ <;>
                rw [hx] <;> dsimp [gy1, gy2, gy3] <;> omega
            dsimp only [mapPair] at hmapped
            rw [dite_eq_right ha0] at hmapped
            have hdiv_i : (a.val / 8) / r = i := by
              have hw8 : a.val / 8 = i * r + t := by
                rcases hp with ⟨_, hx⟩ | ⟨_, hx⟩ | ⟨_, hx⟩ <;>
                  rw [hx] <;> dsimp [gy1, gy2, gy3] <;> omega
              rw [hw8, (chain_coord_div i ht).1]
            let u0 : { v // v ∈ G.vertices } :=
              ⟨(G.edgeList.getD i (0, 0)).1,
                (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.2.1⟩
            have hu0_eq : (⟨(G.edgeList.getD ((a.val / 8) / r) (0, 0)).1,
                (Graph.of_mem_edgeList
                  (Graph.getD_edgeList_mem (hgad_idx a.2 ha0))).2.2.1⟩ :
                { v // v ∈ G.vertices }) = u0 :=
              Subtype.ext (by simp [hdiv_i, u0])
            rw [Subgraph.mem_edgeSet, hu0_eq] at hmapped
            have hnM₁_i : ¬ edgeInM₁ G M₁ i hi := by
              intro hM₁_i
              obtain ⟨_, -, huniq_M₁⟩ := Subgraph.isPerfectMatching_iff.mp hM₁ u0
              have heq_v := (huniq_M₁ _ hM₁_i).trans (huniq_M₁ _ hmapped).symm
              have hm0 := hm₀Mate_adj u0
              rw [← heq_v] at hm0
              exact hinact_M₀ i hi hm hm0
            exact Or.inr ⟨i, hi, Or.inr (Or.inr ⟨hm, hnM₁_i, t, ht, hp⟩)⟩
        have hlift_eq : liftPM G edges r M₁ = liftPM G edges r M₀ := by
          have := hF'.eq_of_subset (isPerfectMatching_liftPM hr hM₁) hF'_lift
          rwa [hM'_eq] at this
        have hproj_eq := congrArg (projPM hr) hlift_eq
        rwa [projPM_liftPM_eq hr hM₁, projPM_liftPM_eq hr hM₀] at hproj_eq
  · rw [ite_eq_right hvalid]
    refine iff_of_false ?_ ?_
    · intro hx
      obtain ⟨hfgpm, _, hdeg3⟩ := mem_ForcingGPMBipartiteMaxDeg_iff.mp hx
      have hfgpm' := mem_ForcingGPM_iff.mp hfgpm
      have h1 : decideValidPerfectMatching x.graph x.matching = true :=
        (decideValidPerfectMatching_eq_true_iff x.graph x.matching).mpr hfgpm'.1
      have h2 : decideMaxDegreeLe 3 x.graph = true :=
        (decideMaxDegreeLe_eq_true_iff 3 x.graph).mpr hdeg3
      exact hvalid (Bool.and_eq_true_iff.mpr ⟨h1, h2⟩)
    · intro hy
      obtain ⟨hfpm, _, _⟩ := mem_ForcingPMBipartiteMaxDeg_iff.mp hy
      obtain ⟨M, _, hF, _⟩ := mem_ForcingPM_iff.mp hfpm
      let v0 : { v // v ∈ (Graph.mk [0] []).vertices } := ⟨0, by simp⟩
      obtain ⟨u, hu, -⟩ := Subgraph.isPerfectMatching_iff.mp hF.isPerfectMatching v0
      have hadj := (Graph.induced_adj.trans Graph.toSimpleGraph_adj).mp (M.adj_sub hu)
      rcases hadj.2 with h | h <;> nomatch h

private theorem polyTimeReducible_ForcingGPMBipartiteMaxDeg_three_ForcingPMBipartiteMaxDeg_five :
    PolyTimeReducible encForcingGPMInstance encForcingPMInstance
      (ForcingGPMBipartiteMaxDeg 3) (ForcingPMBipartiteMaxDeg 5) :=
  ⟨fgpm3ToFpm5, computableInPolyTime_fgpm3ToFpm5, fgpm3ToFpm5_mem_iff⟩

/-- `ForcingPM` on bipartite graphs of maximum degree at most `5` is `NP`-hard. -/
theorem ForcingPMBipartiteMaxDeg_five_npHard :
    NPHard encForcingPMInstance (ForcingPMBipartiteMaxDeg 5) :=
  ForcingGPMBipartiteMaxDeg_three_npHard.trans
    polyTimeReducible_ForcingGPMBipartiteMaxDeg_three_ForcingPMBipartiteMaxDeg_five

/-- **Afshani–Hatami–Mahmoodian (2004)** (`\cite{afshani2009spectrum}`, `arXiv.tex:85, 536`):
`ForcingPM` on bipartite graphs of maximum degree at most `5` is `NP`-complete. -/
theorem ForcingPMBipartiteMaxDeg_five_npComplete :
    NPComplete encForcingPMInstance (ForcingPMBipartiteMaxDeg 5) :=
  ⟨ForcingPMBipartiteMaxDeg_mem_NP 5, ForcingPMBipartiteMaxDeg_five_npHard⟩

end Papers.arxiv_2608_18617
