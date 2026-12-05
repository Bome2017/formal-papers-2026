module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Édouard Bonnet, Jadwiga Czyżewska, Tomáš
   Masařík, Marcin Pilipczuk, Paweł Rzążewski, "QPTAS for MWIS and finding large sparse induced
   subgraphs in graphs with few independent long holes", arXiv:2602.18317,
   https://arxiv.org/abs/2602.18317. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18317.LogicAndBlobs

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Treewidth Closure Properties and Weak Hyperfiniteness (`arXiv:2602.18317`, Section 4)

Self-contained proofs on `PaperLib.Combinatorics.GraphMinor.Treewidth` establishing the structural
properties of bounded-treewidth graphs used in the proof of Theorem 2 (`thm:pack`,
`main.tex:883-885`):

* Closure of `treewidth ≤ r` under induced subgraphs and disjoint unions (`G₁ ⊕g G₂`).
* Balanced tree-decomposition bag separator: every finite graph of treewidth at most `r` has a bag
  of size at most `r + 1` whose deletion leaves every connected component of size at most `|V| / 2`.
* **Weak hyperfiniteness of bounded-treewidth graphs** (Nešetřil–Ossona de Mendez, Theorem 16.5):
  the class `{G | G.treewidth ≤ r}` is weakly hyperfinite.

## Main results

* `Papers.arxiv_2602_18317.treewidth_induce_le`: induced subgraphs do not increase treewidth.
* `Papers.arxiv_2602_18317.treewidth_sum_le`: disjoint union preserves `treewidth ≤ r`.
* `Papers.arxiv_2602_18317.exists_balanced_bag_of_treewidthLe`: balanced bag separator.
* `Papers.arxiv_2602_18317.weaklyHyperfinite_treewidthLe`: `{G | G.treewidth ≤ r}` is weakly
  hyperfinite.
-/

public section

namespace Papers.arxiv_2602_18317

open SimpleGraph

/-! ### 1. Induced Subgraph and Disjoint Union Closure of Treewidth -/

section TreewidthClosure

/-- Induced subgraphs do not increase `HasTreewidthLe`. -/
theorem hasTreewidthLe_induce {V : Type*} {G : SimpleGraph V} {r : ℕ} (S : Set V)
    (hG : G.HasTreewidthLe r) : (G.induce S).HasTreewidthLe r := by
  have hm : IsMinor (G.induce S) G :=
    ⟨fun u ↦ {u.1}, (isInducedMinorModel_of_embedding (Embedding.induce S)).isMinorModel⟩
  exact hG.of_isMinor hm

/-- Induced subgraphs do not increase treewidth. -/
theorem treewidth_induce_le {V : Type*} [Finite V] (G : SimpleGraph V) (S : Set V) :
    (G.induce S).treewidth ≤ G.treewidth :=
  (treewidth_le_iff).mpr (hasTreewidthLe_induce S G.hasTreewidthLe_treewidth)

private def bridgeTree {I J : Type*} (T₁ : SimpleGraph I) (T₂ : SimpleGraph J)
    (r₁ : I) (r₂ : J) : SimpleGraph (I ⊕ J) where
  Adj x y :=
    (T₁ ⊕g T₂).Adj x y ∨
      (x = Sum.inl r₁ ∧ y = Sum.inr r₂) ∨ (x = Sum.inr r₂ ∧ y = Sum.inl r₁)
  symm.symm := by
    intro x y h
    rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ((T₁ ⊕g T₂).adj_symm h)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  loopless := ⟨by
    intro x h
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (T₁ ⊕g T₂).loopless.irrefl x h
    · exact Sum.inl_ne_inr (h1.symm.trans h2)
    · exact Sum.inr_ne_inl (h1.symm.trans h2)⟩

private lemma isTree_bridgeTree {I J : Type*} {T₁ : SimpleGraph I} {T₂ : SimpleGraph J}
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (r₁ : I) (r₂ : J) :
    (bridgeTree T₁ T₂ r₁ r₂).IsTree := by
  let T := bridgeTree T₁ T₂ r₁ r₂
  let ι₁ : T₁ →g T := ⟨Sum.inl, fun h ↦ Or.inl (by simpa using h)⟩
  let ι₂ : T₂ →g T := ⟨Sum.inr, fun h ↦ Or.inl (by simpa using h)⟩
  have hbridge : T.Adj (Sum.inl r₁) (Sum.inr r₂) := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have hconn : T.Connected := by
    rw [connected_iff]
    refine ⟨fun a b ↦ ?_, ⟨Sum.inl r₁⟩⟩
    cases a with
    | inl u =>
      cases b with
      | inl v => obtain ⟨p⟩ := hT₁.1 u v; exact ⟨p.map ι₁⟩
      | inr v =>
        obtain ⟨p₁⟩ := hT₁.1 u r₁
        obtain ⟨p₂⟩ := hT₂.1 r₂ v
        have h1 : T.Reachable (Sum.inl u) (Sum.inl r₁) := ⟨p₁.map ι₁⟩
        have h2 : T.Reachable (Sum.inr r₂) (Sum.inr v) := ⟨p₂.map ι₂⟩
        exact h1.trans (hbridge.reachable.trans h2)
    | inr u =>
      cases b with
      | inl v =>
        obtain ⟨p₁⟩ := hT₂.1 u r₂
        obtain ⟨p₂⟩ := hT₁.1 r₁ v
        have h1 : T.Reachable (Sum.inr u) (Sum.inr r₂) := ⟨p₁.map ι₂⟩
        have h2 : T.Reachable (Sum.inl r₁) (Sum.inl v) := ⟨p₂.map ι₁⟩
        exact h1.trans (hbridge.symm.reachable.trans h2)
      | inr v => obtain ⟨p⟩ := hT₂.1 u v; exact ⟨p.map ι₂⟩
  refine ⟨hconn, fun u c hc ↦ ?_⟩
  let bridgeEdge : Sym2 (I ⊕ J) := s(Sum.inl r₁, Sum.inr r₂)
  have hsame_side : ∀ {a b : I ⊕ J} (p : T.Walk a b), bridgeEdge ∉ p.edges →
      (a.isLeft = b.isLeft) := by
    intro a b p
    induction p with
    | nil => intro _; rfl
    | @cons x y z hxy q ih =>
      intro hne
      simp only [Walk.edges_cons, List.mem_cons, not_or] at hne
      have hxy_side : x.isLeft = y.isLeft := by
        rcases hxy with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · cases x <;> cases y <;> simp at h ⊢
        · exact absurd rfl hne.1
        · exact absurd (Sym2.eq_swap) hne.1
      exact hxy_side.trans (ih hne.2)
  have hno_bridge : bridgeEdge ∉ c.edges := by
    intro hmem
    have hnd : c.edges.Nodup := hc.edges_nodup
    have hsplit : ∀ {a b : I ⊕ J} (p : T.Walk a b), p.edges.Nodup → bridgeEdge ∈ p.edges →
        a.isLeft ≠ b.isLeft := by
      intro a b p
      induction p with
      | nil => intro _ hm; simp at hm
      | @cons x y z hxy q ih =>
        intro hnd_p hm
        simp only [Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnd_p hm
        rcases hm with heq | hmq
        · have hnotq : bridgeEdge ∉ q.edges := heq ▸ hnd_p.1
          have hq_same := hsame_side q hnotq
          have hxy_diff : x.isLeft ≠ y.isLeft := by
            rcases hxy with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · cases x <;> cases y <;> simp [bridgeEdge] at h heq
            · simp
            · simp
          rw [hq_same] at hxy_diff; exact hxy_diff
        · have hnotxy : s(x, y) ≠ bridgeEdge := fun h ↦ hnd_p.1 (h ▸ hmq)
          have hxy_same : x.isLeft = y.isLeft := by
            rcases hxy with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · cases x <;> cases y <;> simp at h ⊢
            · exact absurd rfl hnotxy
            · exact absurd Sym2.eq_swap hnotxy
          rw [hxy_same]
          exact ih hnd_p.2 hmq
    exact hsplit c hnd hmem rfl
  have hlift_inl : ∀ {x y : I ⊕ J} (p : T.Walk x y), bridgeEdge ∉ p.edges →
      ∀ {a b : I} (hx : x = Sum.inl a) (hy : y = Sum.inl b),
      ∃ q : T₁.Walk a b, q.map ι₁ = p.copy hx hy := by
    intro x y p
    induction p with
    | @nil x =>
      intro _ a b hx hy
      have hab : a = b := Sum.inl.inj (hx.symm.trans hy)
      subst hab; cases hx; exact ⟨Walk.nil, rfl⟩
    | @cons x₁ y₁ z₁ hxy q ih =>
      intro hne a b hx hy
      subst hx
      simp only [Walk.edges_cons, List.mem_cons, not_or] at hne
      rcases hxy with h | ⟨h1, h2⟩ | ⟨h1, _⟩
      · cases y₁ with
        | inl y₁' =>
          have hT1 : T₁.Adj a y₁' := by simpa using h
          obtain ⟨q', hq'⟩ := ih hne.2 rfl hy
          subst hy
          refine ⟨Walk.cons hT1 q', ?_⟩
          simp only [Walk.copy_rfl_rfl, Walk.map_cons]
          exact congrArg (Walk.cons _) (by simpa using hq')
        | inr y₁' => simp at h
      · cases Sum.inl.inj h1; cases h2; exact absurd rfl hne.1
      · exact absurd h1 Sum.inl_ne_inr
  have hlift_inr : ∀ {x y : I ⊕ J} (p : T.Walk x y), bridgeEdge ∉ p.edges →
      ∀ {a b : J} (hx : x = Sum.inr a) (hy : y = Sum.inr b),
      ∃ q : T₂.Walk a b, q.map ι₂ = p.copy hx hy := by
    intro x y p
    induction p with
    | @nil x =>
      intro _ a b hx hy
      have hab : a = b := Sum.inr.inj (hx.symm.trans hy)
      subst hab; cases hx; exact ⟨Walk.nil, rfl⟩
    | @cons x₁ y₁ z₁ hxy q ih =>
      intro hne a b hx hy
      subst hx
      simp only [Walk.edges_cons, List.mem_cons, not_or] at hne
      rcases hxy with h | ⟨h1, _⟩ | ⟨h1, h2⟩
      · cases y₁ with
        | inl y₁' => simp at h
        | inr y₁' =>
          have hT2 : T₂.Adj a y₁' := by simpa using h
          obtain ⟨q', hq'⟩ := ih hne.2 rfl hy
          subst hy
          refine ⟨Walk.cons hT2 q', ?_⟩
          simp only [Walk.copy_rfl_rfl, Walk.map_cons]
          exact congrArg (Walk.cons _) (by simpa using hq')
      · exact absurd h1 Sum.inr_ne_inl
      · cases Sum.inr.inj h1; cases h2; exact absurd Sym2.eq_swap hne.1
  cases u with
  | inl u₁ =>
    obtain ⟨q, hq⟩ := hlift_inl c hno_bridge rfl rfl
    have hq' : q.map ι₁ = c := by simpa using hq
    have hq_cyc : q.IsCycle := by
      rw [Walk.isCycle_def]
      refine ⟨⟨?_⟩, ?_, ?_⟩
      · have hnd := hc.edges_nodup
        rw [← hq', Walk.edges_map] at hnd
        exact List.Nodup.of_map _ hnd
      · intro hnil; rw [hnil] at hq'; exact hc.ne_nil hq'.symm
      · have hnd := hc.support_nodup
        rw [← hq', Walk.support_map, ← List.map_tail] at hnd
        exact List.Nodup.of_map _ hnd
    exact hT₁.isAcyclic q hq_cyc
  | inr u₂ =>
    obtain ⟨q, hq⟩ := hlift_inr c hno_bridge rfl rfl
    have hq' : q.map ι₂ = c := by simpa using hq
    have hq_cyc : q.IsCycle := by
      rw [Walk.isCycle_def]
      refine ⟨⟨?_⟩, ?_, ?_⟩
      · have hnd := hc.edges_nodup
        rw [← hq', Walk.edges_map] at hnd
        exact List.Nodup.of_map _ hnd
      · intro hnil; rw [hnil] at hq'; exact hc.ne_nil hq'.symm
      · have hnd := hc.support_nodup
        rw [← hq', Walk.support_map, ← List.map_tail] at hnd
        exact List.Nodup.of_map _ hnd
    exact hT₂.isAcyclic q hq_cyc

/-- Disjoint union preserves `HasTreewidthLe r`. -/
theorem hasTreewidthLe_sum {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} {r : ℕ}
    (h₁ : G₁.HasTreewidthLe r) (h₂ : G₂.HasTreewidthLe r) :
    (G₁ ⊕g G₂).HasTreewidthLe r := by
  obtain ⟨n₁, T₁, X₁, hTD₁, hW₁⟩ := hasTreewidthLe_iff.mp h₁
  obtain ⟨n₂, T₂, X₂, hTD₂, hW₂⟩ := hasTreewidthLe_iff.mp h₂
  obtain ⟨r₁⟩ := hTD₁.isTree.1.nonempty
  obtain ⟨r₂⟩ := hTD₂.isTree.1.nonempty
  let T := bridgeTree T₁ T₂ r₁ r₂
  let X : Fin n₁ ⊕ Fin n₂ → Set (V ⊕ W) :=
    Sum.elim (fun t ↦ Sum.inl '' X₁ t) (fun t ↦ Sum.inr '' X₂ t)
  refine HasTreewidthLe.of_finite (T := T) (X := X) (isTreeDecompositionOfWidthLe_iff.mpr ⟨?_, ?_⟩)
  · refine isTreeDecomposition_iff.mpr ⟨isTree_bridgeTree hTD₁.isTree hTD₂.isTree r₁ r₂, ?_, ?_, ?_⟩
    · ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      cases x with
      | inl v =>
        obtain ⟨t, ht⟩ := hTD₁.exists_mem_of_vertex v
        exact ⟨Sum.inl t, v, ht, rfl⟩
      | inr w =>
        obtain ⟨t, ht⟩ := hTD₂.exists_mem_of_vertex w
        exact ⟨Sum.inr t, w, ht, rfl⟩
    · intro x y hxy
      cases x <;> cases y
      · obtain ⟨t, hu, hv⟩ := hTD₁.exists_bag_of_adj (by simpa using hxy)
        exact ⟨Sum.inl t, ⟨_, hu, rfl⟩, ⟨_, hv, rfl⟩⟩
      · simp at hxy
      · simp at hxy
      · obtain ⟨t, hu, hv⟩ := hTD₂.exists_bag_of_adj (by simpa using hxy)
        exact ⟨Sum.inr t, ⟨_, hu, rfl⟩, ⟨_, hv, rfl⟩⟩
    · intro x
      cases x with
      | inl v =>
        have hfib : {t : Fin n₁ ⊕ Fin n₂ | Sum.inl v ∈ X t} =
            Sum.inl '' {t₁ : Fin n₁ | v ∈ X₁ t₁} := by
          ext t; cases t <;> simp [X]
        rw [hfib]
        intro a b
        rcases a.2 with ⟨a₁, ha₁, ha_eq⟩
        rcases b.2 with ⟨b₁, hb₁, hb_eq⟩
        obtain ⟨p⟩ := hTD₁.preconnected_fiber v ⟨a₁, ha₁⟩ ⟨b₁, hb₁⟩
        let ι : T₁.induce {t₁ : Fin n₁ | v ∈ X₁ t₁} →g
            T.induce (Sum.inl '' {t₁ : Fin n₁ | v ∈ X₁ t₁}) :=
          ⟨fun z ↦ ⟨Sum.inl z.1, z.1, z.2, rfl⟩, fun h ↦ Or.inl (by simpa using h)⟩
        have hr : (T.induce (Sum.inl '' {t₁ : Fin n₁ | v ∈ X₁ t₁})).Reachable
            (ι ⟨a₁, ha₁⟩) (ι ⟨b₁, hb₁⟩) := ⟨p.map ι⟩
        convert hr using 1
        · exact Subtype.ext ha_eq.symm
        · exact Subtype.ext hb_eq.symm
      | inr w =>
        have hfib : {t : Fin n₁ ⊕ Fin n₂ | Sum.inr w ∈ X t} =
            Sum.inr '' {t₂ : Fin n₂ | w ∈ X₂ t₂} := by
          ext t; cases t <;> simp [X]
        rw [hfib]
        intro a b
        rcases a.2 with ⟨a₂, ha₂, ha_eq⟩
        rcases b.2 with ⟨b₂, hb₂, hb_eq⟩
        obtain ⟨p⟩ := hTD₂.preconnected_fiber w ⟨a₂, ha₂⟩ ⟨b₂, hb₂⟩
        let ι : T₂.induce {t₂ : Fin n₂ | w ∈ X₂ t₂} →g
            T.induce (Sum.inr '' {t₂ : Fin n₂ | w ∈ X₂ t₂}) :=
          ⟨fun z ↦ ⟨Sum.inr z.1, z.1, z.2, rfl⟩, fun h ↦ Or.inl (by simpa using h)⟩
        have hr : (T.induce (Sum.inr '' {t₂ : Fin n₂ | w ∈ X₂ t₂})).Reachable
            (ι ⟨a₂, ha₂⟩) (ι ⟨b₂, hb₂⟩) := ⟨p.map ι⟩
        convert hr using 1
        · exact Subtype.ext ha_eq.symm
        · exact Subtype.ext hb_eq.symm
  · intro t
    cases t with
    | inl t₁ =>
      refine ⟨(hW₁ t₁).1.image Sum.inl, ?_⟩
      simpa [X, Set.ncard_image_of_injective _ Sum.inl_injective] using (hW₁ t₁).2
    | inr t₂ =>
      refine ⟨(hW₂ t₂).1.image Sum.inr, ?_⟩
      simpa [X, Set.ncard_image_of_injective _ Sum.inr_injective] using (hW₂ t₂).2

/-- Disjoint union preserves `treewidth ≤ r`. -/
theorem treewidth_sum_le {V W : Type*} [Finite V] [Finite W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} {r : ℕ}
    (h₁ : G₁.treewidth ≤ r) (h₂ : G₂.treewidth ≤ r) :
    (G₁ ⊕g G₂).treewidth ≤ r :=
  treewidth_le_iff.mpr (hasTreewidthLe_sum (treewidth_le_iff.mp h₁) (treewidth_le_iff.mp h₂))

end TreewidthClosure

/-! ### 2. Balanced Tree-Decomposition Bag Separator -/

section BalancedBag

private def treeSide {I : Type*} (T : SimpleGraph I) (t s : I) : Set I :=
  {u : I | ∃ p : T.Walk s u, t ∉ p.support}

private lemma mem_treeSide_self {I : Type*} {T : SimpleGraph I} {t s : I} (hts : T.Adj t s) :
    s ∈ treeSide T t s :=
  ⟨Walk.nil, by simp [hts.ne]⟩

private lemma mem_treeSide_of_adj {I : Type*} {T : SimpleGraph I} {t s a b : I}
    (ha : a ∈ treeSide T t s) (hab : T.Adj a b) (hb : b ≠ t) :
    b ∈ treeSide T t s := by
  obtain ⟨p, hp⟩ := ha
  refine ⟨p.append (Walk.cons hab Walk.nil), ?_⟩
  intro hmem
  rw [Walk.support_append] at hmem
  rcases List.mem_append.mp hmem with h1 | h2
  · exact hp h1
  · simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_singleton] at h2
    exact hb h2.symm

private lemma exists_neighbor_mem_treeSide {I : Type*} {T : SimpleGraph I}
    (hT : T.IsTree) {t u : I} (hne : u ≠ t) :
    ∃ s : I, T.Adj t s ∧ u ∈ treeSide T t s := by
  classical
  obtain ⟨q⟩ := hT.1 t u
  let p := q.toPath
  cases hp : p.1 with
  | nil => exact absurd rfl hne
  | @cons _ s _ hts r =>
    refine ⟨s, hts, r, ?_⟩
    have hnd := p.2.support_nodup
    rw [hp, Walk.support_cons, List.nodup_cons] at hnd
    exact hnd.1

private lemma disjoint_treeSide_walks {I : Type*} {T : SimpleGraph I} (hT : T.IsTree)
    {t s u₁ u₂ : I} (hts : T.Adj t s)
    {p₁ : T.Walk s u₁} (hp₁ : p₁.IsPath) (ht₁ : t ∉ p₁.support)
    {p₂ : T.Walk t u₂} (hp₂ : p₂.IsPath) (hs₂ : s ∉ p₂.support) :
    ∀ z, z ∈ p₁.support → z ∈ p₂.support → False := by
  classical
  intro z hz₁ hz₂
  let q₁ : T.Walk t z := Walk.cons hts (p₁.takeUntil z hz₁)
  let q₂ : T.Walk t z := p₂.takeUntil z hz₂
  have hq₁_path : q₁.IsPath := by
    rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
    refine ⟨fun hm ↦ ht₁ (Walk.support_takeUntil_subset_support p₁ hz₁ hm),
      (hp₁.takeUntil hz₁).support_nodup⟩
  have hq₂_path : q₂.IsPath := hp₂.takeUntil hz₂
  have huniq : q₁ = q₂ := by
    obtain ⟨w, -, hU⟩ := hT.existsUnique_path t z
    exact (hU q₁ hq₁_path).trans (hU q₂ hq₂_path).symm
  have hs_in_q₁ : s ∈ q₁.support := by
    simp [q₁, Walk.support_cons, Walk.start_mem_support]
  have hs_in_q₂ : s ∈ q₂.support := huniq ▸ hs_in_q₁
  exact hs₂ (Walk.support_takeUntil_subset_support p₂ hz₂ hs_in_q₂)

/-- Every finite graph of treewidth at most `r` has a vertex set `B` of size at most `r + 1`
such that every connected component of `G - B` has at most `|V| / 2` vertices. -/
theorem exists_balanced_bag_of_treewidthLe {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℕ}
    (hG : G.HasTreewidthLe r) :
    ∃ B : Finset V, B.card ≤ r + 1 ∧
      ∀ C : (G.induce (B : Set V)ᶜ).ConnectedComponent, 2 * C.supp.ncard ≤ Fintype.card V := by
  classical
  obtain ⟨n, T, X, hTD, hW⟩ := hasTreewidthLe_iff.mp hG
  have hT : T.IsTree := hTD.isTree
  let Vside (t s : Fin n) : Finset V :=
    Finset.univ.filter fun v ↦ v ∉ X t ∧ ∃ u ∈ treeSide T t s, v ∈ X u
  have hVside_disj : ∀ {t s : Fin n}, T.Adj t s → Disjoint (Vside t s) (Vside s t) := by
    intro t s hts
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨hvt, u₁, ⟨p₁, ht₁⟩, hvu₁⟩ := (Finset.mem_filter.mp hv1).2
    obtain ⟨hvs, u₂, ⟨p₂, hs₂⟩, hvu₂⟩ := (Finset.mem_filter.mp hv2).2
    let p₁' := p₁.toPath
    let p₂' := p₂.toPath
    have ht₁' : t ∉ p₁'.1.support := fun hm ↦ ht₁ (Walk.support_toPath_subset_support p₁ hm)
    have hs₂' : s ∉ p₂'.1.support := fun hm ↦ hs₂ (Walk.support_toPath_subset_support p₂ hm)
    have hdisj := disjoint_treeSide_walks hT hts p₁'.2 ht₁' p₂'.2 hs₂'
    let full : T.Walk u₁ u₂ := p₁'.1.reverse.append (Walk.cons hts.symm p₂'.1)
    have hfull_path : full.IsPath := by
      rw [Walk.isPath_def]
      have hsupp : full.support = p₁'.1.reverse.support ++ p₂'.1.support := by
        simp [full, Walk.support_append, Walk.support_cons]
      rw [hsupp, List.nodup_append]
      refine ⟨p₁'.2.reverse.support_nodup, p₂'.2.support_nodup, fun a ha b hb heq ↦ ?_⟩
      subst heq
      exact hdisj a (List.mem_reverse.mp (Walk.support_reverse p₁'.1 ▸ ha)) hb
    have ht_mem : t ∈ full.support := by
      have hsupp : full.support = p₁'.1.reverse.support ++ p₂'.1.support := by
        simp [full, Walk.support_append, Walk.support_cons]
      rw [hsupp]
      exact List.mem_append_right _ p₂'.1.start_mem_support
    have hpre := (hT.preconnected_induce_iff_forall_isPath_subset).mp (hTD.preconnected_fiber v)
    exact hvt (hpre hvu₁ hvu₂ hfull_path ht_mem)
  let Heavy (t s : Fin n) : Prop := T.Adj t s ∧ Fintype.card V < 2 * (Vside t s).card
  have hHeavy_asym : ∀ {t s : Fin n}, Heavy t s → ¬ Heavy s t := by
    intro t s ⟨hts, h1⟩ ⟨_, h2⟩
    have hsum : (Vside t s).card + (Vside s t).card ≤ Fintype.card V := by
      rw [← Finset.card_union_of_disjoint (hVside_disj hts)]
      exact Finset.card_le_univ _
    omega
  -- Find a sink `t₀` with no outgoing `Heavy` edge by maximizing `Heavy`-path length.
  let IsHeavyPath {a b : Fin n} (p : T.Walk a b) : Prop :=
    p.IsPath ∧ ∀ i (hi : i < p.length), Heavy (p.getVert i) (p.getVert (i + 1))
  have hex_sink : ∃ t₀ : Fin n, ∀ s : Fin n, ¬ Heavy t₀ s := by
    have hstep : ∀ (k : ℕ) (a b : Fin n) (p : T.Walk a b),
        IsHeavyPath p → n - p.length = k → ∃ t₀ : Fin n, ∀ s : Fin n, ¬ Heavy t₀ s := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro a b p ⟨hp_path, hp_heavy⟩ hk
        by_cases hex : ∃ s : Fin n, Heavy b s
        · obtain ⟨s, hbs⟩ := hex
          have hs_not : s ∉ p.support := by
            intro hmem
            -- If `s ∈ p.support`, appending `b — s` creates a cycle unless `s` is penultimate,
            -- in which case `Heavy s b` contradicts asymmetry.
            let q := p.dropUntil s hmem
            have hq_path : q.IsPath := hp_path.dropUntil hmem
            cases hq : q with
            | nil => exact hbs.1.ne rfl
            | @cons _ w _ hsw q' =>
              cases hq' : q' with
              | nil =>
                have hqlen : q.length = 1 := by simp [hq, hq']
                have hpt := Walk.take_spec p hmem
                have hplen : (p.takeUntil s hmem).length + 1 = p.length := by
                  have := congrArg Walk.length hpt
                  rw [Walk.length_append, hqlen] at this
                  exact this
                have hget1 : p.getVert (p.takeUntil s hmem).length = s := by
                  have h := congrArg
                    (fun w : T.Walk a b ↦ w.getVert (p.takeUntil s hmem).length) hpt
                  rw [Walk.getVert_append] at h
                  simpa using h.symm
                have hget2 : p.getVert ((p.takeUntil s hmem).length + 1) = b := by
                  rw [hplen, Walk.getVert_length]
                have hHsb : Heavy s b := by
                  have h := hp_heavy (p.takeUntil s hmem).length (by omega)
                  rwa [hget1, hget2] at h
                exact hHeavy_asym hbs hHsb
              | @cons _ w'' _ hww' q'' =>
                let cyc : T.Walk b b := Walk.cons hbs.1 q
                have hq_ne_edge : s(b, s) ∉ q.edges := by
                  intro hedge
                  have hlen1 := hq_path.length_eq_one_of_mem_edges (Sym2.eq_swap ▸ hedge)
                  simp [hq, hq'] at hlen1
                have hcyc : cyc.IsCycle := by
                  rw [Walk.isCycle_def]
                  refine ⟨⟨?_⟩, by simp [cyc], ?_⟩
                  · rw [Walk.edges_cons, List.nodup_cons]
                    exact ⟨hq_ne_edge, hq_path.edges_nodup⟩
                  · simp only [cyc, Walk.support_cons, List.tail_cons]
                    exact hq_path.support_nodup
                exact hT.isAcyclic cyc hcyc
          let p' : T.Walk a s := p.append (Walk.cons hbs.1 Walk.nil)
          have hp'_path : p'.IsPath := by
            rw [Walk.isPath_def, Walk.support_append, Walk.support_cons, Walk.support_nil,
              List.tail_cons, List.nodup_append]
            refine ⟨hp_path.support_nodup, List.nodup_singleton s, ?_⟩
            intro x hx y hy heq
            rw [List.mem_singleton] at hy; subst hy; subst heq
            exact hs_not hx
          have hp'_len : p'.length = p.length + 1 := by simp [p', Walk.length_append]
          have hp'_le : p'.length < n := by
            have hcard : p'.support.length ≤ n := by
              have h1 := p'.support.toFinset_card_le
              have h2 : p'.support.toFinset.card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
              rw [List.toFinset_card_of_nodup hp'_path.support_nodup, Fintype.card_fin] at h2
              exact h2
            rw [Walk.length_support] at hcard
            omega
          have hp'_heavy : ∀ i (hi : i < p'.length), Heavy (p'.getVert i) (p'.getVert (i + 1)) := by
            intro i hi
            by_cases hip : i < p.length
            · have h1 : p'.getVert i = p.getVert i := by
                change (p.append (Walk.cons hbs.1 Walk.nil)).getVert i = p.getVert i
                rw [Walk.getVert_append]
                simp [hip]
              have h2 : p'.getVert (i + 1) = p.getVert (i + 1) := by
                change (p.append (Walk.cons hbs.1 Walk.nil)).getVert (i + 1) = p.getVert (i + 1)
                rw [Walk.getVert_append]
                by_cases hlt : i + 1 < p.length
                · simp [hlt]
                · have heq : i + 1 = p.length := by omega
                  simp [heq]
              rw [h1, h2]; exact hp_heavy i hip
            · have hi_eq : i = p.length := by omega
              subst hi_eq
              have h1 : p'.getVert p.length = b := by
                change (p.append (Walk.cons hbs.1 Walk.nil)).getVert p.length = b
                rw [Walk.getVert_append]
                simp
              have h2 : p'.getVert (p.length + 1) = s := by
                rw [← hp'_len, Walk.getVert_length]
              rw [h1, h2]; exact hbs
          exact ih (n - p'.length) (by omega) a s p' ⟨hp'_path, hp'_heavy⟩ rfl
        · push Not at hex
          exact ⟨b, hex⟩
    obtain ⟨t₀⟩ := hT.1.nonempty
    exact hstep (n - 0) t₀ t₀ Walk.nil ⟨Walk.IsPath.nil, fun _ hi ↦ by simp at hi⟩ rfl
  obtain ⟨t₀, ht₀_sink⟩ := hex_sink
  let B : Finset V := (X t₀).toFinset
  have hB_card : B.card ≤ r + 1 := by
    rw [← Set.ncard_coe_finset]
    simpa [B] using (hW t₀).2
  refine ⟨B, hB_card, fun C ↦ ?_⟩
  let S : Set V := Subtype.val '' C.supp
  have hS_sub : S ⊆ (X t₀)ᶜ := by
    rintro v ⟨⟨_, hv⟩, _, rfl⟩
    simpa [B] using hv
  have hS_conn : (G.induce S).Connected := by
    obtain ⟨⟨v₀, hv₀⟩, hC₀⟩ := C.nonempty_supp
    rw [connected_iff]
    refine ⟨?_, ⟨⟨v₀, ⟨⟨v₀, hv₀⟩, hC₀, rfl⟩⟩⟩⟩
    rintro ⟨a, ⟨a', ha', rfl⟩⟩ ⟨b, ⟨b', hb', rfl⟩⟩
    obtain ⟨p⟩ := ConnectedComponent.exact (ha'.trans hb'.symm)
    have hsub : ∀ z ∈ p.support, z.1 ∈ S := by
      intro z hz
      have hreach : (G.induce (B : Set V)ᶜ).Reachable a' z := ⟨p.takeUntil z hz⟩
      exact ⟨z, (ConnectedComponent.eq.mpr hreach).symm.trans ha', rfl⟩
    let q := p.induce C.supp (fun z hz ↦ by
      have hreach : (G.induce (B : Set V)ᶜ).Reachable a' z := ⟨p.takeUntil z hz⟩
      exact (ConnectedComponent.eq.mpr hreach).symm.trans ha')
    let ι : (G.induce (B : Set V)ᶜ).induce C.supp →g G.induce S :=
      ⟨fun z ↦ ⟨z.1.1, z.1, z.2, rfl⟩, fun h ↦ h⟩
    exact ⟨q.map ι⟩
  have hF_conn : (T.induce (bagFiber X S)).Connected := hTD.connected_bagFiber hS_conn
  have ht₀_not : t₀ ∉ bagFiber X S := by
    rintro ⟨v, hvX, hvS⟩
    exact hS_sub hvS hvX
  obtain ⟨⟨u₀, hu₀⟩⟩ := hF_conn.nonempty
  have hu₀_ne : u₀ ≠ t₀ := fun h ↦ ht₀_not (h ▸ hu₀)
  obtain ⟨s, hts, hu₀_side⟩ := exists_neighbor_mem_treeSide hT hu₀_ne
  have hF_side : ∀ u ∈ bagFiber X S, u ∈ treeSide T t₀ s := by
    intro u hu
    obtain ⟨p⟩ := hF_conn ⟨u₀, hu₀⟩ ⟨u, hu⟩
    have hwalk : ∀ {a b : ↥(bagFiber X S)} (q : (T.induce (bagFiber X S)).Walk a b),
        a.1 ∈ treeSide T t₀ s → b.1 ∈ treeSide T t₀ s := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons x y z hxy q' ih =>
        intro hx
        have hy_ne : y.1 ≠ t₀ := fun h ↦ ht₀_not (h ▸ y.2)
        exact ih (mem_treeSide_of_adj hx hxy hy_ne)
    exact hwalk p hu₀_side
  have hS_in_Vside : ∀ v ∈ S, v ∈ Vside t₀ s := by
    intro v hv
    obtain ⟨u, hvu⟩ := hTD.exists_mem_of_vertex v
    have huF : u ∈ bagFiber X S := ⟨v, hvu, hv⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hS_sub hv, u, hF_side u huF, hvu⟩
  have hcard_le : C.supp.ncard ≤ (Vside t₀ s).card := by
    have h1 : C.supp.ncard = S.ncard := (Set.ncard_image_of_injective _ Subtype.val_injective).symm
    rw [h1, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun v hv ↦ Finset.mem_coe.mpr (hS_in_Vside v hv)) (Set.toFinite _)
  have hnot_heavy : ¬ Heavy t₀ s := ht₀_sink s
  have hle_half : 2 * (Vside t₀ s).card ≤ Fintype.card V := by
    by_contra hgt
    exact hnot_heavy ⟨hts, by omega⟩
  omega

end BalancedBag

/-! ### 3. Weak Hyperfiniteness of Bounded-Treewidth Graphs (Nešetřil–Ossona de Mendez Thm 16.5) -/

section WeaklyHyperfinite

private lemma exists_greedy_prefix_split {α : Type*} (w : α → ℕ) (L : List α) {M n : ℕ}
    (hmax : ∀ x ∈ L, 2 * w x ≤ n)
    (hsum : M ≤ (L.map w).sum) :
    ∃ (L₁ L₂ : List α), L = L₁ ++ L₂ ∧ M ≤ (L₁.map w).sum ∧
      2 * (L₁.map w).sum ≤ 2 * M + n := by
  induction L generalizing M with
  | nil =>
    simp only [List.map_nil, List.sum_nil] at hsum
    exact ⟨[], [], rfl, by simpa using hsum, by simp⟩
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons] at hsum
    by_cases ha : M ≤ w a
    · have hwa := hmax a List.mem_cons_self
      exact ⟨[a], as, rfl, by simpa using ha, by simp; omega⟩
    · obtain ⟨A, B, hEq, hA1, hA2⟩ :=
        ih (fun y hy ↦ hmax y (List.mem_cons_of_mem a hy)) (M := M - w a) (by omega)
      refine ⟨a :: A, B, by simp [hEq], ?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons]; omega
      · simp only [List.map_cons, List.sum_cons]; omega

private lemma treewidth_separator_inductive (r M : ℕ) (hMr : r + 1 ≤ M) :
    ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n → G.HasTreewidthLe r →
      ∃ S : Finset V, (S.card : ℝ) ≤ (r + 1 : ℝ) * max 0 ((n : ℝ) / (M : ℝ) - 1) ∧
        ∀ C : (G.induce (S : Set V)ᶜ).ConnectedComponent, C.supp.ncard ≤ 6 * M := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hn htw
    classical
    have hM_pos : 0 < M := by omega
    have hM_rpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
    by_cases hsmall : n ≤ 6 * M
    · refine ⟨∅, ?_, fun C ↦ ?_⟩
      · simp only [Finset.card_empty, Nat.cast_zero]
        exact mul_nonneg (by positivity) (le_max_left 0 _)
      · have hle : C.supp.ncard ≤ Fintype.card ↥((∅ : Finset V) : Set V)ᶜ := by
          calc C.supp.ncard ≤ (Set.univ : Set ↥((∅ : Finset V) : Set V)ᶜ).ncard :=
                Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
            _ = Fintype.card ↥((∅ : Finset V) : Set V)ᶜ := by
                rw [Set.ncard_univ, Nat.card_eq_fintype_card]
        have hcard : Fintype.card ↥((∅ : Finset V) : Set V)ᶜ = n := by
          rw [← hn]; simp
        omega
    · push Not at hsmall
      obtain ⟨B, hB_card, hB_bal⟩ := exists_balanced_bag_of_treewidthLe htw
      let G' := G.induce (B : Set V)ᶜ
      have : Fintype G'.ConnectedComponent := Fintype.ofFinite _
      let compFin (C : G'.ConnectedComponent) : Finset V :=
        Finset.univ.filter fun v ↦ ∃ hv : v ∈ (B : Set V)ᶜ, G'.connectedComponentMk ⟨v, hv⟩ = C
      have hcomp_card : ∀ C : G'.ConnectedComponent, (compFin C).card = C.supp.ncard := by
        intro C
        have heq : (compFin C : Set V) = Subtype.val '' C.supp := by
          ext v
          simp only [compFin, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
            Set.mem_image, ConnectedComponent.mem_supp_iff]
          constructor
          · rintro ⟨hv, hC⟩; exact ⟨⟨v, hv⟩, hC, rfl⟩
          · rintro ⟨⟨v, hv⟩, hC, rfl⟩; exact ⟨hv, hC⟩
        rw [← Set.ncard_coe_finset, heq, Set.ncard_image_of_injective _ Subtype.val_injective]
      have hcomp_disj : Pairwise fun C₁ C₂ : G'.ConnectedComponent ↦
          Disjoint (compFin C₁) (compFin C₂) := by
        intro C₁ C₂ hne
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        rcases (Finset.mem_filter.mp hv1).2 with ⟨_, h1⟩
        rcases (Finset.mem_filter.mp hv2).2 with ⟨_, h2⟩
        exact hne (h1.symm.trans h2)
      have hcomp_union : (Finset.univ : Finset G'.ConnectedComponent).biUnion compFin =
          Finset.univ \ B := by
        ext v
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, compFin, Finset.mem_filter,
          Finset.mem_sdiff, Set.mem_compl_iff, Finset.mem_coe]
        exact ⟨fun ⟨_, hv, _⟩ ↦ hv, fun hv ↦ ⟨G'.connectedComponentMk ⟨v, hv⟩, hv, rfl⟩⟩
      let Cs : List G'.ConnectedComponent := Finset.univ.toList
      have hCs_nd : Cs.Nodup := Finset.nodup_toList _
      have hCs_sum : (Cs.map (fun C ↦ (compFin C).card)).sum = n - B.card := by
        have h1 : (Cs.map (fun C ↦ (compFin C).card)).sum =
            ∑ C : G'.ConnectedComponent, (compFin C).card := by
          have htoFin : Cs.toFinset = (Finset.univ : Finset G'.ConnectedComponent) := by
            ext C; simp [Cs]
          rw [← htoFin, List.sum_toFinset _ hCs_nd]
        rw [h1, ← Finset.card_biUnion (fun C₁ _ C₂ _ hne ↦ hcomp_disj hne), hcomp_union,
          Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, hn]
      have hCs_max : ∀ C ∈ Cs, 2 * (compFin C).card ≤ n := by
        intro C _
        rw [hcomp_card C, ← hn]
        exact hB_bal C
      have hsum_ge_M : M ≤ (Cs.map (fun C ↦ (compFin C).card)).sum := by omega
      obtain ⟨L₁, L₂, hL_eq, hL₁_ge, hL₁_le⟩ :=
        exists_greedy_prefix_split (fun C ↦ (compFin C).card) Cs hCs_max hsum_ge_M
      have hnd_split : L₁.Nodup ∧ L₂.Nodup ∧ ∀ C ∈ L₁, C ∉ L₂ := by
        rw [hL_eq, List.nodup_append] at hCs_nd
        exact ⟨hCs_nd.1, hCs_nd.2.1, fun C h1 h2 ↦ hCs_nd.2.2 C h1 C h2 rfl⟩
      let A₁ : Finset V := L₁.toFinset.biUnion compFin
      let A₂ : Finset V := L₂.toFinset.biUnion compFin
      have hA₁_card : A₁.card = (L₁.map (fun C ↦ (compFin C).card)).sum := by
        rw [Finset.card_biUnion (fun C₁ _ C₂ _ hne ↦ hcomp_disj hne),
          List.sum_toFinset _ hnd_split.1]
      have hA₂_card : A₂.card = (L₂.map (fun C ↦ (compFin C).card)).sum := by
        rw [Finset.card_biUnion (fun C₁ _ C₂ _ hne ↦ hcomp_disj hne),
          List.sum_toFinset _ hnd_split.2.1]
      have hsum_split : A₁.card + A₂.card = n - B.card := by
        rw [hA₁_card, hA₂_card, ← List.sum_append, ← List.map_append, ← hL_eq, hCs_sum]
      have hA₁_ge : M ≤ A₁.card := by omega
      have hA₂_ge : M ≤ A₂.card := by omega
      have hA₁_lt : A₁.card < n := by omega
      have hA₂_lt : A₂.card < n := by omega
      have hA_disj : Disjoint A₁ A₂ := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        rcases Finset.mem_biUnion.mp hv1 with ⟨C₁, hC₁, hvC₁⟩
        rcases Finset.mem_biUnion.mp hv2 with ⟨C₂, hC₂, hvC₂⟩
        have hne : C₁ ≠ C₂ := fun h ↦ hnd_split.2.2 C₁ (List.mem_toFinset.mp hC₁)
          (h ▸ List.mem_toFinset.mp hC₂)
        exact Finset.disjoint_left.mp (hcomp_disj hne) hvC₁ hvC₂
      have hA_cover : ∀ v : V, v ∉ B → v ∈ A₁ ∨ v ∈ A₂ := by
        intro v hv
        have hv' : v ∈ Finset.univ \ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
        rw [← hcomp_union] at hv'
        rcases Finset.mem_biUnion.mp hv' with ⟨C, _, hvC⟩
        have hCmem : C ∈ Cs := Finset.mem_toList.mpr (Finset.mem_univ C)
        rw [hL_eq, List.mem_append] at hCmem
        rcases hCmem with h1 | h2
        · exact Or.inl (Finset.mem_biUnion.mpr ⟨C, List.mem_toFinset.mpr h1, hvC⟩)
        · exact Or.inr (Finset.mem_biUnion.mpr ⟨C, List.mem_toFinset.mpr h2, hvC⟩)
      have hA_noedge : ∀ u ∈ A₁, ∀ v ∈ A₂, ¬ G.Adj u v := by
        intro u hu v hv huv
        rcases Finset.mem_biUnion.mp hu with ⟨C₁, hC₁, huC₁⟩
        rcases Finset.mem_biUnion.mp hv with ⟨C₂, hC₂, hvC₂⟩
        rcases (Finset.mem_filter.mp huC₁).2 with ⟨huB, h1⟩
        rcases (Finset.mem_filter.mp hvC₂).2 with ⟨hvB, h2⟩
        have hreach : G'.Reachable ⟨u, huB⟩ ⟨v, hvB⟩ := Adj.reachable huv
        have hCeq : C₁ = C₂ := h1.symm.trans ((ConnectedComponent.eq.mpr hreach).trans h2)
        exact hnd_split.2.2 C₁ (List.mem_toFinset.mp hC₁) (hCeq ▸ List.mem_toFinset.mp hC₂)
      have hcard1 : Fintype.card ↥(A₁ : Set V) = A₁.card := Fintype.card_coe A₁
      have hcard2 : Fintype.card ↥(A₂ : Set V) = A₂.card := Fintype.card_coe A₂
      obtain ⟨S₁, hS₁_card, hS₁_comp⟩ := ih A₁.card hA₁_lt ↥(A₁ : Set V)
        (G.induce (A₁ : Set V)) hcard1 (hasTreewidthLe_induce (A₁ : Set V) htw)
      obtain ⟨S₂, hS₂_card, hS₂_comp⟩ := ih A₂.card hA₂_lt ↥(A₂ : Set V)
        (G.induce (A₂ : Set V)) hcard2 (hasTreewidthLe_induce (A₂ : Set V) htw)
      let S : Finset V := B ∪ S₁.image Subtype.val ∪ S₂.image Subtype.val
      refine ⟨S, ?_, ?_⟩
      · have hScard_nat : S.card ≤ B.card + S₁.card + S₂.card := by
          calc S.card ≤ (B ∪ S₁.image Subtype.val).card + (S₂.image Subtype.val).card :=
                Finset.card_union_le _ _
            _ ≤ B.card + (S₁.image Subtype.val).card + (S₂.image Subtype.val).card :=
                Nat.add_le_add_right (Finset.card_union_le _ _) _
            _ ≤ B.card + S₁.card + S₂.card := by
                have := Finset.card_image_le (s := S₁) (f := Subtype.val)
                have := Finset.card_image_le (s := S₂) (f := Subtype.val)
                omega
        have hScard_r : (S.card : ℝ) ≤ (B.card : ℝ) + (S₁.card : ℝ) + (S₂.card : ℝ) := by
          exact_mod_cast hScard_nat
        have hB_r : (B.card : ℝ) ≤ (r + 1 : ℝ) := by exact_mod_cast hB_card
        have hm1 : max 0 ((A₁.card : ℝ) / (M : ℝ) - 1) = (A₁.card : ℝ) / (M : ℝ) - 1 := by
          apply max_eq_right
          rw [sub_nonneg, one_le_div hM_rpos]; exact_mod_cast hA₁_ge
        have hm2 : max 0 ((A₂.card : ℝ) / (M : ℝ) - 1) = (A₂.card : ℝ) / (M : ℝ) - 1 := by
          apply max_eq_right
          rw [sub_nonneg, one_le_div hM_rpos]; exact_mod_cast hA₂_ge
        have hmn : max 0 ((n : ℝ) / (M : ℝ) - 1) = (n : ℝ) / (M : ℝ) - 1 := by
          apply max_eq_right
          rw [sub_nonneg, one_le_div hM_rpos]; exact_mod_cast (show M ≤ n by omega)
        rw [hm1] at hS₁_card
        rw [hm2] at hS₂_card
        rw [hmn]
        have hsum_r : (A₁.card : ℝ) + (A₂.card : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (show A₁.card + A₂.card ≤ n by omega)
        have hdiv : ((A₁.card : ℝ) + (A₂.card : ℝ)) / (M : ℝ) ≤ (n : ℝ) / (M : ℝ) :=
          div_le_div_of_nonneg_right hsum_r hM_rpos.le
        have halg : (r + 1 : ℝ) + (r + 1 : ℝ) * ((A₁.card : ℝ) / (M : ℝ) - 1) +
            (r + 1 : ℝ) * ((A₂.card : ℝ) / (M : ℝ) - 1) =
            (r + 1 : ℝ) * (((A₁.card : ℝ) + (A₂.card : ℝ)) / (M : ℝ) - 1) := by
          ring
        have hr_nn : (0 : ℝ) ≤ (r + 1 : ℝ) := by positivity
        nlinarith
      · intro C
        obtain ⟨⟨v₀, hv₀⟩, hC₀⟩ := C.nonempty_supp
        have hv₀_notB : v₀ ∉ B := fun h ↦ hv₀ (Finset.mem_coe.mpr
          (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
        rcases hA_cover v₀ hv₀_notB with hv₀A₁ | hv₀A₂
        · have hallA₁ : ∀ x : ↥(S : Set V)ᶜ, x ∈ C.supp → x.1 ∈ A₁ := by
            intro x hx
            obtain ⟨p⟩ := ConnectedComponent.exact (hC₀.trans hx.symm)
            have hw : ∀ {a b : ↥(S : Set V)ᶜ} (q : (G.induce (S : Set V)ᶜ).Walk a b),
                a.1 ∈ A₁ → b.1 ∈ A₁ := by
              intro a b q
              induction q with
              | nil => exact id
              | @cons y z w hyz q' ihq =>
                intro hyA₁
                have hz_notB : z.1 ∉ B := fun h ↦ z.2 (Finset.mem_coe.mpr
                  (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
                rcases hA_cover z.1 hz_notB with hzA₁ | hzA₂
                · exact ihq hzA₁
                · exact absurd hyz (hA_noedge y.1 hyA₁ z.1 hzA₂)
            exact hw p hv₀A₁
          let G₁' := (G.induce (A₁ : Set V)).induce (S₁ : Set ↥(A₁ : Set V))ᶜ
          have hnotS₁ : ∀ (x : ↥(S : Set V)ᶜ) (hx : x.1 ∈ A₁),
              (⟨x.1, Finset.mem_coe.mpr hx⟩ : ↥(A₁ : Set V)) ∉ S₁ := fun x hx h ↦
            x.2 (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨⟨x.1, Finset.mem_coe.mpr hx⟩, h, rfl⟩))))
          let C₁ : G₁'.ConnectedComponent :=
            G₁'.connectedComponentMk ⟨⟨v₀, Finset.mem_coe.mpr hv₀A₁⟩, hnotS₁ ⟨v₀, hv₀⟩ hv₀A₁⟩
          have hlift₁ : ∀ {a b : ↥(S : Set V)ᶜ} (q : (G.induce (S : Set V)ᶜ).Walk a b)
              (ha : a.1 ∈ A₁) (hb : b.1 ∈ A₁) (hqa : ∀ z ∈ q.support, z.1 ∈ A₁),
              G₁'.Reachable
                ⟨⟨a.1, Finset.mem_coe.mpr ha⟩, hnotS₁ a ha⟩
                ⟨⟨b.1, Finset.mem_coe.mpr hb⟩, hnotS₁ b hb⟩ := by
            intro a b q
            induction q with
            | nil => intro _ _ _; exact Reachable.refl _
            | @cons y z w hyz q' ihq =>
              intro hy hw hq
              have hz : z.1 ∈ A₁ := hq z (by simp)
              have hstep : G₁'.Adj ⟨⟨y.1, Finset.mem_coe.mpr hy⟩, hnotS₁ y hy⟩
                  ⟨⟨z.1, Finset.mem_coe.mpr hz⟩, hnotS₁ z hz⟩ := hyz
              exact hstep.reachable.trans
                (ihq hz hw (fun t ht ↦ hq t (List.mem_cons_of_mem y ht)))
          have hmem₁ : ∀ x : ↥C.supp,
              (⟨⟨x.1.1, Finset.mem_coe.mpr (hallA₁ x.1 x.2)⟩,
                hnotS₁ x.1 (hallA₁ x.1 x.2)⟩ : ↥(S₁ : Set ↥(A₁ : Set V))ᶜ) ∈ C₁.supp := by
            intro x
            obtain ⟨p⟩ := ConnectedComponent.exact (hC₀.trans x.2.symm)
            have hsub : ∀ z ∈ p.support, z.1 ∈ A₁ := fun z hz ↦
              hallA₁ z ((ConnectedComponent.eq.mpr ⟨p.takeUntil z hz⟩).symm.trans hC₀)
            exact (ConnectedComponent.eq.mpr (hlift₁ p hv₀A₁ (hallA₁ x.1 x.2) hsub)).symm
          let f : ↥C.supp → ↥C₁.supp := fun x ↦
            ⟨⟨⟨x.1.1, Finset.mem_coe.mpr (hallA₁ x.1 x.2)⟩, hnotS₁ x.1 (hallA₁ x.1 x.2)⟩, hmem₁ x⟩
          have hf_inj : Function.Injective f := fun x y hxy ↦
            Subtype.ext (Subtype.ext (congrArg (fun z : ↥C₁.supp ↦ z.1.1.1) hxy))
          have hcard_le : C.supp.ncard ≤ C₁.supp.ncard := by
            have h1 := Nat.card_le_card_of_injective f hf_inj
            simpa [Set.ncard_eq_toFinset_card', Nat.card_coe_set_eq] using h1
          exact hcard_le.trans (hS₁_comp C₁)
        · have hallA₂ : ∀ x : ↥(S : Set V)ᶜ, x ∈ C.supp → x.1 ∈ A₂ := by
            intro x hx
            obtain ⟨p⟩ := ConnectedComponent.exact (hC₀.trans hx.symm)
            have hw : ∀ {a b : ↥(S : Set V)ᶜ} (q : (G.induce (S : Set V)ᶜ).Walk a b),
                a.1 ∈ A₂ → b.1 ∈ A₂ := by
              intro a b q
              induction q with
              | nil => exact id
              | @cons y z w hyz q' ihq =>
                intro hyA₂
                have hz_notB : z.1 ∉ B := fun h ↦ z.2 (Finset.mem_coe.mpr
                  (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
                rcases hA_cover z.1 hz_notB with hzA₁ | hzA₂
                · exact absurd hyz.symm (hA_noedge z.1 hzA₁ y.1 hyA₂)
                · exact ihq hzA₂
            exact hw p hv₀A₂
          let G₂' := (G.induce (A₂ : Set V)).induce (S₂ : Set ↥(A₂ : Set V))ᶜ
          have hnotS₂ : ∀ (x : ↥(S : Set V)ᶜ) (hx : x.1 ∈ A₂),
              (⟨x.1, Finset.mem_coe.mpr hx⟩ : ↥(A₂ : Set V)) ∉ S₂ := fun x hx h ↦
            x.2 (Finset.mem_coe.mpr (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨⟨x.1, Finset.mem_coe.mpr hx⟩, h, rfl⟩)))
          let C₂ : G₂'.ConnectedComponent :=
            G₂'.connectedComponentMk ⟨⟨v₀, Finset.mem_coe.mpr hv₀A₂⟩, hnotS₂ ⟨v₀, hv₀⟩ hv₀A₂⟩
          have hlift₂ : ∀ {a b : ↥(S : Set V)ᶜ} (q : (G.induce (S : Set V)ᶜ).Walk a b)
              (ha : a.1 ∈ A₂) (hb : b.1 ∈ A₂) (hqa : ∀ z ∈ q.support, z.1 ∈ A₂),
              G₂'.Reachable
                ⟨⟨a.1, Finset.mem_coe.mpr ha⟩, hnotS₂ a ha⟩
                ⟨⟨b.1, Finset.mem_coe.mpr hb⟩, hnotS₂ b hb⟩ := by
            intro a b q
            induction q with
            | nil => intro _ _ _; exact Reachable.refl _
            | @cons y z w hyz q' ihq =>
              intro hy hw hq
              have hz : z.1 ∈ A₂ := hq z (by simp)
              have hstep : G₂'.Adj ⟨⟨y.1, Finset.mem_coe.mpr hy⟩, hnotS₂ y hy⟩
                  ⟨⟨z.1, Finset.mem_coe.mpr hz⟩, hnotS₂ z hz⟩ := hyz
              exact hstep.reachable.trans
                (ihq hz hw (fun t ht ↦ hq t (List.mem_cons_of_mem y ht)))
          have hmem₂ : ∀ x : ↥C.supp,
              (⟨⟨x.1.1, Finset.mem_coe.mpr (hallA₂ x.1 x.2)⟩,
                hnotS₂ x.1 (hallA₂ x.1 x.2)⟩ : ↥(S₂ : Set ↥(A₂ : Set V))ᶜ) ∈ C₂.supp := by
            intro x
            obtain ⟨p⟩ := ConnectedComponent.exact (hC₀.trans x.2.symm)
            have hsub : ∀ z ∈ p.support, z.1 ∈ A₂ := fun z hz ↦
              hallA₂ z ((ConnectedComponent.eq.mpr ⟨p.takeUntil z hz⟩).symm.trans hC₀)
            exact (ConnectedComponent.eq.mpr (hlift₂ p hv₀A₂ (hallA₂ x.1 x.2) hsub)).symm
          let f : ↥C.supp → ↥C₂.supp := fun x ↦
            ⟨⟨⟨x.1.1, Finset.mem_coe.mpr (hallA₂ x.1 x.2)⟩, hnotS₂ x.1 (hallA₂ x.1 x.2)⟩, hmem₂ x⟩
          have hf_inj : Function.Injective f := fun x y hxy ↦
            Subtype.ext (Subtype.ext (congrArg (fun z : ↥C₂.supp ↦ z.1.1.1) hxy))
          have hcard_le : C.supp.ncard ≤ C₂.supp.ncard := by
            have h1 := Nat.card_le_card_of_injective f hf_inj
            simpa [Set.ncard_eq_toFinset_card', Nat.card_coe_set_eq] using h1
          exact hcard_le.trans (hS₂_comp C₂)

/-- **Nešetřil–Ossona de Mendez, Theorem 16.5 (`main.tex:883`)**:
For every `r : ℕ`, the class of finite graphs of treewidth at most `r` is weakly hyperfinite. -/
theorem weaklyHyperfinite_treewidthLe (r : ℕ) :
    IsWeaklyHyperfinite (fun {_} _ G ↦ G.treewidth ≤ r) := by
  rw [isWeaklyHyperfinite_iff]
  intro δ hδ
  let M : ℕ := max (r + 1) (Nat.ceil ((r + 1 : ℝ) / δ))
  have hMr : r + 1 ≤ M := le_max_left _ _
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hM_div : (r + 1 : ℝ) / (M : ℝ) ≤ δ := by
    have hle_M : Nat.ceil ((r + 1 : ℝ) / δ) ≤ M := le_max_right _ _
    have hceil : (r + 1 : ℝ) / δ ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hle_M)
    rw [div_le_iff₀ hM_pos]
    have h1 := (div_le_iff₀ hδ).mp hceil
    linarith
  refine ⟨6 * M, fun V _ G htw ↦ ?_⟩
  obtain ⟨S, hS_card, hS_comp⟩ :=
    treewidth_separator_inductive r M hMr (Fintype.card V) V G rfl (treewidth_le_iff.mp htw)
  refine ⟨S, ?_, hS_comp⟩
  have hmax_le : max 0 ((Fintype.card V : ℝ) / (M : ℝ) - 1) ≤ (Fintype.card V : ℝ) / (M : ℝ) := by
    apply max_le
    · exact div_nonneg (Nat.cast_nonneg _) hM_pos.le
    · linarith
  calc (S.card : ℝ)
      ≤ (r + 1 : ℝ) * max 0 ((Fintype.card V : ℝ) / (M : ℝ) - 1) := hS_card
    _ ≤ (r + 1 : ℝ) * ((Fintype.card V : ℝ) / (M : ℝ)) :=
        mul_le_mul_of_nonneg_left hmax_le (by positivity)
    _ = ((r + 1 : ℝ) / (M : ℝ)) * (Fintype.card V : ℝ) := by ring
    _ ≤ δ * (Fintype.card V : ℝ) := mul_le_mul_of_nonneg_right hM_div (Nat.cast_nonneg _)

/-- Any subclass of a weakly hyperfinite graph class is weakly hyperfinite. -/
theorem IsWeaklyHyperfinite.mono {ℋ₁ ℋ₂ : GraphClass}
    (hsub : ∀ {V : Type} [Finite V] (G : SimpleGraph V), ℋ₁ G → ℋ₂ G)
    (h₂ : IsWeaklyHyperfinite ℋ₂) : IsWeaklyHyperfinite ℋ₁ := by
  rw [isWeaklyHyperfinite_iff] at h₂ ⊢
  intro δ hδ
  obtain ⟨c, hc⟩ := h₂ δ hδ
  exact ⟨c, fun V _ G hG ↦ hc V G (hsub G hG)⟩

end WeaklyHyperfinite

end Papers.arxiv_2602_18317

end
