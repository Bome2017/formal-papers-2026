module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aidan Dunkelberg, "One and Seven-Eighths
   Divisibility Problems of Propp", arXiv:2609.38493, https://arxiv.org/abs/2609.38493. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatchingEnumeration.Basic

import PaperLib.Combinatorics.WeightedMatching.Basic
import Mathlib.Tactic.Ring

/-!
# Subgraph Peeling and Cut-Vertex Perfect-Matching Lemmas

Subgraph reduction lemmas supporting Section 2 (`Problem30DivThree` and `Problem30Boundary`) of
Dunkelberg's *One and Seven-Eighths Divisibility Problems of Propp* (`arXiv:2609.38493`), including
single-edge deletion (`deleteEdgeGraph`), small-degree neighborhood expansions
(`single_edge_perfectMatchingCount`, `one_neighbor_peel_perfectMatchingCount`,
`two_neighbor_peel_perfectMatchingCount`, `four_neighbor_expand_perfectMatchingCount`,
`four_cycle_perfectMatchingCount`), and cut-vertex decompositions
(`cut_vertex_even_perfectMatchingCount`, `cut_vertex_odd_perfectMatchingCount`).
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2609_38493

private lemma iso_perfectMatchingCount_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.perfectMatchingCount = H.perfectMatchingCount := by
  rw [SimpleGraph.perfectMatchingCount_def, SimpleGraph.perfectMatchingCount_def,
    Fintype.card_congr e.toEquiv]
  split_ifs
  · exact e.edgeMatchingCount_eq _
  · rfl

private lemma matchingGenFun_of_isEmpty {V R : Type*} [Fintype V] [DecidableEq V]
    [CommSemiring R] [IsEmpty V] (w : WeightedGraph.EdgeWeight V R) :
    w.matchingGenFun = 1 := by
  let d : TauCeti.PerfectMatching V :=
    TauCeti.PerfectMatching.ofInvolutive (f := fun x : V ↦ isEmptyElim x)
      (fun x ↦ isEmptyElim x) (fun x ↦ isEmptyElim x)
  have hunique : Unique (TauCeti.PerfectMatching V) :=
    { default := d
      uniq := fun _ ↦ Subtype.ext (Equiv.ext fun x ↦ isEmptyElim x) }
  have hemptyV : IsEmpty (Sym2 V) := ⟨fun e ↦ e.ind isEmptyElim⟩
  rw [WeightedGraph.EdgeWeight.matchingGenFun_def, @Fintype.sum_unique _ _ _ _ hunique,
    WeightedGraph.EdgeWeight.matchingWeight_def]
  have hempty : (@default (TauCeti.PerfectMatching V) hunique.toInhabited).edgeFinset = ∅ :=
    Finset.eq_empty_of_isEmpty _
  rw [hempty, Finset.prod_empty]

private def restrictSubtype {V R : Type*} [CommSemiring R]
    (w : WeightedGraph.EdgeWeight V R) (P : V → Prop) :
    WeightedGraph.EdgeWeight {v : V // P v} R where
  weight u v := w.weight u.1 v.1
  symm u v := w.symm u.1 v.1
  diag v := w.diag v.1

private lemma matchingGenFun_toEdgeWeight_induce {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (P : V → Prop) [DecidablePred P] :
    (restrictSubtype (G.toEdgeWeight ℕ) P).matchingGenFun =
      (G.induce {v : V | P v}).perfectMatchingCount := by
  classical
  have hwt : restrictSubtype (G.toEdgeWeight ℕ) P = (G.induce {v : V | P v}).toEdgeWeight ℕ := by
    ext u v
    simp only [restrictSubtype, SimpleGraph.toEdgeWeight_weight, SimpleGraph.induce_adj]
  rw [hwt, SimpleGraph.matchingGenFun_toEdgeWeight_eq_perfectMatchingCount, Nat.cast_id]

/-- Subgraph obtained from `G` by deleting the single edge `s(u, v)`. -/
def deleteEdgeGraph {V : Type*} (G : SimpleGraph V) (u v : V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ s(x, y) ≠ s(u, v)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

/-- Adjacency characterization for `deleteEdgeGraph`. -/
@[simp]
theorem deleteEdgeGraph_adj {V : Type*} (G : SimpleGraph V) (u v x y : V) :
    (deleteEdgeGraph G u v).Adj x y ↔ G.Adj x y ∧ s(x, y) ≠ s(u, v) :=
  Iff.rfl

/-- Deleting an edge `s(u, v)` whose endpoints include the only possible neighbors of `x`
preserves `perfectMatchingCount`. -/
theorem deleteEdgeGraph_perfectMatchingCount {V : Type*} [Fintype V]
    (G : SimpleGraph V) (x u v : V) (hxu : x ≠ u) (hxv : x ≠ v)
    (hx : ∀ z, z ≠ u → z ≠ v → ¬ G.Adj x z) :
    (deleteEdgeGraph G u v).perfectMatchingCount = G.perfectMatchingCount := by
  classical
  rw [← Nat.cast_id (deleteEdgeGraph G u v).perfectMatchingCount,
    ← Nat.cast_id G.perfectMatchingCount,
    ← SimpleGraph.matchingGenFun_toEdgeWeight_eq_perfectMatchingCount (deleteEdgeGraph G u v),
    ← SimpleGraph.matchingGenFun_toEdgeWeight_eq_perfectMatchingCount G]
  have hwt : (deleteEdgeGraph G u v).toEdgeWeight ℕ = (G.toEdgeWeight ℕ).deleteEdge u v := by
    ext a b
    simp only [SimpleGraph.toEdgeWeight_weight, deleteEdgeGraph_adj,
      WeightedGraph.EdgeWeight.deleteEdge_weight]
    split_ifs with hab hG hG <;> simp_all
  rw [hwt]
  refine WeightedGraph.matchingGenFun_deleteEdge_of_deg_le_two (G.toEdgeWeight ℕ) x u v hxu hxv
    fun z hzu hzv ↦ ?_
  simp [hx z hzu hzv]

private lemma matchingWeight_extend {V R : Type*} [Fintype V] [DecidableEq V] [CommSemiring R]
    (w : WeightedGraph.EdgeWeight V R) {a b : V} (hab : a ≠ b)
    (E : TauCeti.PerfectMatching {x : V // x ≠ a ∧ x ≠ b}) :
    w.matchingWeight (TauCeti.PerfectMatching.extend hab E) =
      w.weight a b * (restrictSubtype w (fun x ↦ x ≠ a ∧ x ≠ b)).matchingWeight E := by
  classical
  let μ := TauCeti.PerfectMatching.extend hab E
  have he : s(a, b) ∈ μ.edgeFinset :=
    (μ.mk_mem_edgeFinset_iff a b).mpr (TauCeti.PerfectMatching.extend_apply_left hab E)
  let emb : {x : V // x ≠ a ∧ x ≠ b} ↪ V := Function.Embedding.subtype _
  have herase : μ.edgeFinset.erase s(a, b) = E.edgeFinset.map emb.sym2Map := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      rw [Finset.mem_erase, μ.mk_mem_edgeFinset_iff, Finset.mem_map]
      constructor
      · rintro ⟨hne, hxy⟩
        have hxa : x ≠ a := by
          rintro rfl
          rw [TauCeti.PerfectMatching.extend_apply_left] at hxy
          exact hne (by rw [hxy])
        have hxb : x ≠ b := by
          rintro rfl
          rw [TauCeti.PerfectMatching.extend_apply_right] at hxy
          exact hne (by rw [hxy, Sym2.eq_swap])
        have hEx : (E.val ⟨x, hxa, hxb⟩ : V) = y := by
          rw [← TauCeti.PerfectMatching.extend_apply_of_mem hab E ⟨hxa, hxb⟩]
          exact hxy
        refine ⟨s(⟨x, hxa, hxb⟩, E.val ⟨x, hxa, hxb⟩), E.self_mem_edgeFinset _, ?_⟩
        simp [emb, hEx]
      · rintro ⟨z, hz, hmap⟩
        obtain ⟨⟨u, hua, hub⟩, rfl⟩ := (E.mem_edgeFinset_iff z).mp hz
        simp only [Function.Embedding.sym2Map_apply, Sym2.map_mk, emb,
          Function.Embedding.coe_subtype] at hmap
        rcases Sym2.eq_iff.mp hmap with ⟨hx_eq, hy_eq⟩ | ⟨hx_eq, hy_eq⟩
        · refine ⟨fun heq ↦ ?_, ?_⟩
          · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hua (hx_eq ▸ h1)
            · exact hub (hx_eq ▸ h1)
          · rw [← hx_eq, ← hy_eq]
            exact TauCeti.PerfectMatching.extend_apply_of_mem hab E ⟨hua, hub⟩
        · refine ⟨fun heq ↦ ?_, ?_⟩
          · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
            · exact hub (hx_eq.trans h2)
            · exact hua (hx_eq.trans h2)
          · rw [← hx_eq, ← hy_eq]
            exact μ.apply_eq_of_apply_eq
              (TauCeti.PerfectMatching.extend_apply_of_mem hab E ⟨hua, hub⟩)
  rw [WeightedGraph.EdgeWeight.matchingWeight_def, ← Finset.mul_prod_erase μ.edgeFinset _ he,
    herase, Finset.prod_map, WeightedGraph.EdgeWeight.evalSym2_mk,
    WeightedGraph.EdgeWeight.matchingWeight_def]
  congr 1
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ x y => rfl

private lemma matchingGenFun_expand_at {V R : Type*} [Fintype V] [DecidableEq V] [CommSemiring R]
    (w : WeightedGraph.EdgeWeight V R) (v₀ : V) (N : Finset V) (hv₀ : v₀ ∉ N)
    (hN : ∀ u ∉ N, w.weight v₀ u = 0) :
    w.matchingGenFun =
      ∑ u ∈ N, w.weight v₀ u *
        (restrictSubtype w (fun x ↦ x ≠ v₀ ∧ x ≠ u)).matchingGenFun := by
  classical
  rw [WeightedGraph.EdgeWeight.matchingGenFun_def,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun μ : TauCeti.PerfectMatching V ↦ μ.val v₀ ∈ N)]
  have hzero : ∑ μ ∈ Finset.univ.filter (fun μ : TauCeti.PerfectMatching V ↦ μ.val v₀ ∉ N),
      w.matchingWeight μ = 0 := by
    refine Finset.sum_eq_zero fun μ hμ ↦ ?_
    exact Finset.prod_eq_zero (μ.self_mem_edgeFinset v₀)
      (by simp [hN (μ.val v₀) (Finset.mem_filter.mp hμ).2])
  rw [hzero, add_zero]
  have hfib : (∑ μ ∈ Finset.univ.filter (fun μ : TauCeti.PerfectMatching V ↦ μ.val v₀ ∈ N),
      w.matchingWeight μ) =
      ∑ u ∈ N, ∑ μ ∈ (Finset.univ.filter (fun μ : TauCeti.PerfectMatching V ↦ μ.val v₀ ∈ N)).filter
        (fun μ : TauCeti.PerfectMatching V ↦ μ.val v₀ = u), w.matchingWeight μ :=
    (Finset.sum_fiberwise_of_maps_to (fun _ hμ ↦ (Finset.mem_filter.mp hμ).2) _).symm
  rw [hfib]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hne : v₀ ≠ u := fun heq ↦ hv₀ (heq ▸ hu)
  let s := (Finset.univ.filter (fun μ : TauCeti.PerfectMatching V ↦ μ.val v₀ ∈ N)).filter
    (fun μ : TauCeti.PerfectMatching V ↦ μ.val v₀ = u)
  let eSub : {μ : TauCeti.PerfectMatching V // μ ∈ s} ≃
      {μ : TauCeti.PerfectMatching V // μ.val v₀ = u} :=
    Equiv.subtypeEquivRight (fun μ ↦ by
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hu, h⟩⟩)
  have hs : ∑ μ ∈ s, w.matchingWeight μ =
      ∑ μ : {μ : TauCeti.PerfectMatching V // μ.val v₀ = u}, w.matchingWeight μ.1 := by
    rw [← Finset.sum_coe_sort s]
    exact Fintype.sum_equiv eSub (fun μ ↦ w.matchingWeight μ.1) (fun μ ↦ w.matchingWeight μ.1)
      (fun _ ↦ rfl)
  rw [hs]
  have hterm : (∑ μ : {μ : TauCeti.PerfectMatching V // μ.val v₀ = u}, w.matchingWeight μ.1) =
      ∑ E : TauCeti.PerfectMatching {x : V // x ≠ v₀ ∧ x ≠ u},
        w.weight v₀ u * (restrictSubtype w (fun x ↦ x ≠ v₀ ∧ x ≠ u)).matchingWeight E := by
    refine Fintype.sum_equiv (TauCeti.PerfectMatching.fiberEquiv hne) _ _ fun μ ↦ ?_
    rw [TauCeti.PerfectMatching.fiberEquiv_apply]
    have hex := TauCeti.PerfectMatching.extend_restrict hne μ.1 μ.2
    have hwt := matchingWeight_extend w hne (μ.1.restrict μ.2)
    rw [hex] at hwt
    exact hwt
  rw [hterm, WeightedGraph.EdgeWeight.matchingGenFun_def, Finset.mul_sum]

private lemma matchingGenFun_of_deg_one {V R : Type*} [Fintype V] [DecidableEq V] [CommSemiring R]
    (w : WeightedGraph.EdgeWeight V R) (v₀ u₁ : V) (h1 : u₁ ≠ v₀)
    (hN : ∀ u, u ≠ u₁ → w.weight v₀ u = 0) :
    w.matchingGenFun =
      w.weight v₀ u₁ * (restrictSubtype w (fun x ↦ x ≠ v₀ ∧ x ≠ u₁)).matchingGenFun := by
  have hv₀ : v₀ ∉ ({u₁} : Finset V) := Finset.notMem_singleton.mpr h1.symm
  rw [matchingGenFun_expand_at w v₀ {u₁} hv₀
      (fun u hu ↦ hN u (Finset.notMem_singleton.mp hu)),
    Finset.sum_singleton]

private lemma matchingGenFun_of_deg_two {V R : Type*} [Fintype V] [DecidableEq V] [CommSemiring R]
    (w : WeightedGraph.EdgeWeight V R) (v₀ u₁ u₂ : V) (h1 : u₁ ≠ v₀) (h2 : u₂ ≠ v₀)
    (h12 : u₁ ≠ u₂) (hN : ∀ u, u ≠ u₁ → u ≠ u₂ → w.weight v₀ u = 0) :
    w.matchingGenFun =
      w.weight v₀ u₁ * (restrictSubtype w (fun x ↦ x ≠ v₀ ∧ x ≠ u₁)).matchingGenFun +
      w.weight v₀ u₂ * (restrictSubtype w (fun x ↦ x ≠ v₀ ∧ x ≠ u₂)).matchingGenFun := by
  have hv₀ : v₀ ∉ ({u₁, u₂} : Finset V) := by
    simp [Finset.mem_insert, Finset.mem_singleton, h1.symm, h2.symm]
  rw [matchingGenFun_expand_at w v₀ {u₁, u₂} hv₀ (fun u hu ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      exact hN u hu.1 hu.2),
    Finset.sum_pair h12]

private def cutLeftCompl {L R : Type*} (l₀ : L)
    (μ : TauCeti.PerfectMatching (L ⊕ Unit ⊕ R))
    (hl₀ : μ.val (.inr (.inl ())) = .inl l₀)
    (hleft : ∀ l ≠ l₀, (μ.val (.inl l)).isLeft) :
    TauCeti.PerfectMatching {l : L // l ≠ l₀} :=
  TauCeti.PerfectMatching.ofInvolutive
    (f := fun x : {l : L // l ≠ l₀} ↦
      ⟨(μ.val (.inl x.1)).getLeft (hleft x.1 x.2), fun heq ↦ by
        have hinl : μ.val (.inl x.1) = (Sum.inl l₀ : L ⊕ Unit ⊕ R) :=
          (Sum.getLeft_eq_iff _).mp heq
        have hback : μ.val (.inl l₀) = (Sum.inl x.1 : L ⊕ Unit ⊕ R) :=
          μ.apply_eq_of_apply_eq hinl
        have hl0' : μ.val (.inl l₀) = (Sum.inr (.inl ()) : L ⊕ Unit ⊕ R) :=
          μ.apply_eq_of_apply_eq hl₀
        exact Sum.inl_ne_inr (hback.symm.trans hl0')⟩)
    (fun ⟨l, hl⟩ ↦ Subtype.ext (by
      rcases hx : μ.val (.inl l) with l' | x
      · have h1 : (μ.val (.inl l)).getLeft (hleft l hl) = l' := (Sum.getLeft_eq_iff _).mpr hx
        have hinl : μ.val (.inl ((μ.val (.inl l)).getLeft (hleft l hl))) = .inl l := by
          rw [h1]
          exact μ.apply_eq_of_apply_eq hx
        exact (Sum.getLeft_eq_iff _).mpr hinl
      · have hL := hleft l hl
        simp [hx] at hL))
    (fun ⟨l, hl⟩ heq ↦
      μ.apply_ne (.inl l)
        ((Sum.getLeft_eq_iff _).mp (congrArg (fun x : {l : L // l ≠ l₀} ↦ x.1) heq)))

private lemma matchingGenFun_cutVertex_even {L R R₀ : Type*}
    [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R] [CommSemiring R₀]
    (w : WeightedGraph.EdgeWeight (L ⊕ Unit ⊕ R) R₀)
    (hLR : ∀ l r, w.weight (.inl l) (.inr (.inr r)) = 0)
    (hL : Even (Fintype.card L)) :
    w.matchingGenFun = w.restrictInl.matchingGenFun * w.restrictInr.matchingGenFun := by
  classical
  let w' : WeightedGraph.EdgeWeight (L ⊕ Unit ⊕ R) R₀ := w.restrictInl.sum w.restrictInr
  have heq : w.matchingGenFun = w'.matchingGenFun := by
    rw [WeightedGraph.EdgeWeight.matchingGenFun_def, WeightedGraph.EdgeWeight.matchingGenFun_def]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    by_cases hcross : ∃ l : L, μ.val (.inr (.inl ())) = .inl l
    · obtain ⟨l₀, hl₀⟩ := hcross
      have h1 : w.matchingWeight μ = 0 := by
        by_cases hleft : ∀ l ≠ l₀, (μ.val (.inl l)).isLeft
        · have hodd : Odd (Fintype.card {l : L // l ≠ l₀}) := by
            rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
            have hpos : 0 < Fintype.card L := Fintype.card_pos_iff.mpr ⟨l₀⟩
            obtain ⟨k, hk⟩ := hL
            exact ⟨k - 1, by omega⟩
          exact False.elim ((TauCeti.isEmpty_perfectMatching_of_not_even
            (Nat.not_even_iff_odd.mpr hodd)).false (cutLeftCompl l₀ μ hl₀ hleft))
        · push Not at hleft
          obtain ⟨l₁, hl₁, hnotl⟩ := hleft
          rcases hx : μ.val (.inl l₁) with l' | (⟨⟩ | r₁)
          · simp [hx] at hnotl
          · have hback : μ.val (.inr (.inl ())) = .inl l₁ := μ.apply_eq_of_apply_eq hx
            exact False.elim (hl₁ (Sum.inl.inj (hback.symm.trans hl₀)))
          · exact Finset.prod_eq_zero (μ.self_mem_edgeFinset (.inl l₁)) (by simp [hx, hLR l₁ r₁])
      have h2 : w'.matchingWeight μ = 0 :=
        Finset.prod_eq_zero (μ.self_mem_edgeFinset (.inr (.inl ()))) (by simp [w', hl₀])
      rw [h1, h2]
    · push Not at hcross
      rw [WeightedGraph.EdgeWeight.matchingWeight_def, WeightedGraph.EdgeWeight.matchingWeight_def]
      refine Finset.prod_congr rfl fun e he ↦ ?_
      obtain ⟨x, rfl⟩ := (μ.mem_edgeFinset_iff e).mp he
      rcases x with l | (⟨⟩ | r)
      · rcases hx : μ.val (.inl l) with l' | (⟨⟩ | r')
        · simp [w']
        · exact False.elim (hcross l (μ.apply_eq_of_apply_eq hx))
        · simp [w', hLR l r']
      · rcases hx : μ.val (.inr (.inl ())) with l | (⟨⟩ | r)
        · exact False.elim (hcross l hx)
        · simp [w']
        · simp [w']
      · rcases hx : μ.val (.inr (.inr r)) with l' | (⟨⟩ | r')
        · have h1 := hLR l' r
          rw [w.weight_symm] at h1
          simp [w', h1]
        · simp [w']
        · simp [w']
  rw [heq, WeightedGraph.matchingGenFun_sum]

private lemma matchingGenFun_cutVertex_odd {L R R₀ : Type*}
    [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R] [CommSemiring R₀]
    (w : WeightedGraph.EdgeWeight ((L ⊕ Unit) ⊕ R) R₀)
    (hLR : ∀ l r, w.weight (.inl (.inl l)) (.inr r) = 0)
    (hL : Odd (Fintype.card L)) :
    w.matchingGenFun = w.restrictInl.matchingGenFun * w.restrictInr.matchingGenFun := by
  classical
  by_cases hR : Even (Fintype.card R)
  · let e : (R ⊕ Unit ⊕ L) ≃ ((L ⊕ Unit) ⊕ R) :=
      { toFun
          | .inl r => .inr r
          | .inr (.inl ()) => .inl (.inr ())
          | .inr (.inr l) => .inl (.inl l)
        invFun
          | .inl (.inl l) => .inr (.inr l)
          | .inl (.inr ()) => .inr (.inl ())
          | .inr r => .inl r
        left_inv := fun x ↦ by rcases x with r | (⟨⟩ | l) <;> rfl
        right_inv := fun x ↦ by rcases x with (l | ⟨⟩) | r <;> rfl }
    have h1 := WeightedGraph.matchingGenFun_congr e.symm w
    rw [Equiv.symm_symm] at h1
    have hcut := matchingGenFun_cutVertex_even (w.comap e) (fun r l ↦ by
      simp [e, w.weight_symm, hLR l r]) hR
    have hLUnit : (w.comap e).restrictInr.matchingGenFun = w.restrictInl.matchingGenFun := by
      let eLU : (Unit ⊕ L) ≃ (L ⊕ Unit) := Equiv.sumComm Unit L
      have h2 := WeightedGraph.matchingGenFun_congr eLU (w.comap e).restrictInr
      have hwt : ((w.comap e).restrictInr.comap eLU.symm) = w.restrictInl := by
        ext x y
        rcases x with l₁ | ⟨⟩ <;> rcases y with l₂ | ⟨⟩ <;> rfl
      rw [← h2, hwt]
    have hReq : (w.comap e).restrictInl.matchingGenFun = w.restrictInr.matchingGenFun := by
      have hwt : (w.comap e).restrictInl = w.restrictInr := by
        ext r₁ r₂
        rfl
      rw [hwt]
    rw [← h1, hcut, hLUnit, hReq, mul_comm]
  · have hRodd : Odd (Fintype.card R) := Nat.not_even_iff_odd.mp hR
    have htot : Odd (Fintype.card ((L ⊕ Unit) ⊕ R)) := by
      simp only [Fintype.card_sum, Fintype.card_unit]
      obtain ⟨a, ha⟩ := hL
      obtain ⟨b, hb⟩ := hRodd
      exact ⟨a + b + 1, by omega⟩
    rw [WeightedGraph.matchingGenFun_eq_zero_of_odd w htot,
      WeightedGraph.matchingGenFun_eq_zero_of_odd w.restrictInr hRodd, mul_zero]

/-- An induced subgraph consisting of two adjacent vertices has `1` perfect matching. -/
theorem single_edge_perfectMatchingCount {V : Type*} [Fintype V]
    (G : SimpleGraph V) (P : V → Prop) [DecidablePred P]
    (a b : V) (hab : a ≠ b) (hadj : G.Adj a b)
    (hP : ∀ x : V, P x ↔ x = a ∨ x = b) :
    (G.induce {x : V | P x}).perfectMatchingCount = 1 := by
  classical
  rw [← matchingGenFun_toEdgeWeight_induce]
  let a' : {x : V // P x} := ⟨a, (hP a).mpr (Or.inl rfl)⟩
  let b' : {x : V // P x} := ⟨b, (hP b).mpr (Or.inr rfl)⟩
  have hba : b' ≠ a' := fun h ↦ hab (congrArg Subtype.val h).symm
  rw [matchingGenFun_of_deg_one (restrictSubtype (G.toEdgeWeight ℕ) P) a' b' hba
    (fun u hu ↦ by
      rcases (hP u.1).mp u.2 with rfl | rfl
      · simp [a']
      · exact False.elim (hu rfl))]
  have hempty : IsEmpty {x : {v : V // P v} // x ≠ a' ∧ x ≠ b'} :=
    ⟨fun ⟨⟨x, hx⟩, h1, h2⟩ ↦ by
      rcases (hP x).mp hx with rfl | rfl
      · exact h1 rfl
      · exact h2 rfl⟩
  rw [@matchingGenFun_of_isEmpty _ _ _ _ _ hempty]
  simp [restrictSubtype, a', b', hadj]

/-- Peeling a degree-1 vertex `v₀` with unique neighbor `u₁` preserves `perfectMatchingCount`. -/
theorem one_neighbor_peel_perfectMatchingCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v₀ u₁ : V) (h1 : u₁ ≠ v₀) (hadj1 : G.Adj v₀ u₁)
    (hv₀ : ∀ z, z ≠ u₁ → ¬ G.Adj v₀ z) :
    G.perfectMatchingCount = (G.induce {x : V | x ≠ v₀ ∧ x ≠ u₁}).perfectMatchingCount := by
  classical
  rw [← Nat.cast_id G.perfectMatchingCount,
    ← SimpleGraph.matchingGenFun_toEdgeWeight_eq_perfectMatchingCount G,
    ← matchingGenFun_toEdgeWeight_induce,
    matchingGenFun_of_deg_one (G.toEdgeWeight ℕ) v₀ u₁ h1 (fun z hz ↦ by simp [hv₀ z hz])]
  simp [hadj1]

/-- Expanding `perfectMatchingCount` at a degree-2 vertex `v₀` with neighbors `u₁`, `u₂`. -/
theorem two_neighbor_peel_perfectMatchingCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v₀ u₁ u₂ : V)
    (h1 : u₁ ≠ v₀) (h2 : u₂ ≠ v₀) (h12 : u₁ ≠ u₂)
    (hadj1 : G.Adj v₀ u₁) (hadj2 : G.Adj v₀ u₂)
    (hv₀ : ∀ z, z ≠ u₁ → z ≠ u₂ → ¬ G.Adj v₀ z) :
    G.perfectMatchingCount =
      (G.induce {x : V | x ≠ v₀ ∧ x ≠ u₁}).perfectMatchingCount +
      (G.induce {x : V | x ≠ v₀ ∧ x ≠ u₂}).perfectMatchingCount := by
  classical
  rw [← Nat.cast_id G.perfectMatchingCount,
    ← SimpleGraph.matchingGenFun_toEdgeWeight_eq_perfectMatchingCount G,
    ← matchingGenFun_toEdgeWeight_induce,
    ← matchingGenFun_toEdgeWeight_induce]
  rw [matchingGenFun_of_deg_two (G.toEdgeWeight ℕ) v₀ u₁ u₂ h1 h2 h12
    (fun z hz1 hz2 ↦ by simp [hv₀ z hz1 hz2])]
  simp [hadj1, hadj2]

/-- Expanding `perfectMatchingCount` at a degree-4 vertex `p` with neighbors `u₁, u₂, u₃, u₄`. -/
theorem four_neighbor_expand_perfectMatchingCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (p u₁ u₂ u₃ u₄ : V)
    (hp1 : p ≠ u₁) (hp2 : p ≠ u₂) (hp3 : p ≠ u₃) (hp4 : p ≠ u₄)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h14 : u₁ ≠ u₄)
    (h23 : u₂ ≠ u₃) (h24 : u₂ ≠ u₄) (h34 : u₃ ≠ u₄)
    (hadj1 : G.Adj p u₁) (hadj2 : G.Adj p u₂) (hadj3 : G.Adj p u₃) (hadj4 : G.Adj p u₄)
    (hp : ∀ z, z ≠ u₁ → z ≠ u₂ → z ≠ u₃ → z ≠ u₄ → ¬ G.Adj p z) :
    G.perfectMatchingCount =
      (G.induce {x : V | x ≠ p ∧ x ≠ u₁}).perfectMatchingCount +
      (G.induce {x : V | x ≠ p ∧ x ≠ u₂}).perfectMatchingCount +
      (G.induce {x : V | x ≠ p ∧ x ≠ u₃}).perfectMatchingCount +
      (G.induce {x : V | x ≠ p ∧ x ≠ u₄}).perfectMatchingCount := by
  classical
  rw [← Nat.cast_id G.perfectMatchingCount,
    ← SimpleGraph.matchingGenFun_toEdgeWeight_eq_perfectMatchingCount G,
    ← matchingGenFun_toEdgeWeight_induce,
    ← matchingGenFun_toEdgeWeight_induce,
    ← matchingGenFun_toEdgeWeight_induce,
    ← matchingGenFun_toEdgeWeight_induce]
  let N : Finset V := {u₁, u₂, u₃, u₄}
  have hpN : p ∉ N := by simp [N, hp1, hp2, hp3, hp4]
  rw [matchingGenFun_expand_at (G.toEdgeWeight ℕ) p N hpN (fun z hz ↦ by
    simp only [N, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    simp [hp z hz.1 hz.2.1 hz.2.2.1 hz.2.2.2])]
  have hu1 : u₁ ∉ ({u₂, u₃, u₄} : Finset V) := by simp [h12, h13, h14]
  have hu2 : u₂ ∉ ({u₃, u₄} : Finset V) := by simp [h23, h24]
  rw [Finset.sum_insert hu1, Finset.sum_insert hu2, Finset.sum_pair h34]
  simp only [SimpleGraph.toEdgeWeight_weight, hadj1, hadj2, hadj3, hadj4, ↓reduceIte, one_mul]
  ring

/-- A 4-vertex induced subgraph where `a` has degree 2 (`b`, `c`) and `b - d - c` is a path has
`2` perfect matchings. -/
theorem four_cycle_perfectMatchingCount {V : Type*} [Fintype V]
    (G : SimpleGraph V) (P : V → Prop) [DecidablePred P]
    (a b c d : V) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hab_adj : G.Adj a b) (hac_adj : G.Adj a c) (hbd_adj : G.Adj b d) (hcd_adj : G.Adj c d)
    (ha : ∀ z, P z → z ≠ b → z ≠ c → ¬ G.Adj a z)
    (hP : ∀ x : V, P x ↔ x = a ∨ x = b ∨ x = c ∨ x = d) :
    (G.induce {x : V | P x}).perfectMatchingCount = 2 := by
  classical
  let G' := G.induce {x : V | P x}
  let a' : {x : V // P x} := ⟨a, (hP a).mpr (Or.inl rfl)⟩
  let b' : {x : V // P x} := ⟨b, (hP b).mpr (Or.inr (Or.inl rfl))⟩
  let c' : {x : V // P x} := ⟨c, (hP c).mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
  have hpeel := two_neighbor_peel_perfectMatchingCount G' a' b' c'
    (fun h ↦ hab (congrArg Subtype.val h).symm)
    (fun h ↦ hac (congrArg Subtype.val h).symm)
    (fun h ↦ hbc (congrArg Subtype.val h))
    hab_adj hac_adj
    (fun z hz1 hz2 ↦ ha z.1 z.2
      (fun h ↦ hz1 (Subtype.ext h)) (fun h ↦ hz2 (Subtype.ext h)))
  have h1 : (G'.induce {x | x ≠ a' ∧ x ≠ b'}).perfectMatchingCount = 1 :=
    single_edge_perfectMatchingCount G' (fun x ↦ x ≠ a' ∧ x ≠ b') c'
      ⟨d, (hP d).mpr (Or.inr (Or.inr (Or.inr rfl)))⟩
      (fun h ↦ hcd (congrArg Subtype.val h)) hcd_adj
      (fun ⟨x, hx⟩ ↦ by
        simp only [ne_eq, Subtype.ext_iff, a', b', c']
        rcases (hP x).mp hx with rfl | rfl | rfl | rfl <;> tauto)
  have h2 : (G'.induce {x | x ≠ a' ∧ x ≠ c'}).perfectMatchingCount = 1 :=
    single_edge_perfectMatchingCount G' (fun x ↦ x ≠ a' ∧ x ≠ c') b'
      ⟨d, (hP d).mpr (Or.inr (Or.inr (Or.inr rfl)))⟩
      (fun h ↦ hbd (congrArg Subtype.val h)) hbd_adj
      (fun ⟨x, hx⟩ ↦ by
        simp only [ne_eq, Subtype.ext_iff, a', b', c']
        rcases (hP x).mp hx with rfl | rfl | rfl | rfl <;> tauto)
  exact hpeel.trans (by convert congrArg₂ (· + ·) h1 h2)

/-- Cut-vertex factorization of `perfectMatchingCount` when the left piece `A` has even size. -/
theorem cut_vertex_even_perfectMatchingCount {V A B : Type*}
    [Fintype V] [Fintype A] [Fintype B]
    (G : SimpleGraph V) (G_A : SimpleGraph A) (G_R : SimpleGraph (Unit ⊕ B))
    (e : V ≃ A ⊕ Unit ⊕ B)
    (hA_adj : ∀ a₁ a₂, G_A.Adj a₁ a₂ ↔ G.Adj (e.symm (.inl a₁)) (e.symm (.inl a₂)))
    (hR_adj : ∀ r₁ r₂, G_R.Adj r₁ r₂ ↔ G.Adj (e.symm (.inr r₁)) (e.symm (.inr r₂)))
    (hcross : ∀ a b, ¬ G.Adj (e.symm (.inl a)) (e.symm (.inr (.inr b))))
    (hA : Even (Fintype.card A)) :
    G.perfectMatchingCount = G_A.perfectMatchingCount * G_R.perfectMatchingCount := by
  classical
  suffices h : (G.toEdgeWeight ℕ).matchingGenFun =
      (G_A.toEdgeWeight ℕ).matchingGenFun * (G_R.toEdgeWeight ℕ).matchingGenFun by
    simpa [SimpleGraph.matchingGenFun_toEdgeWeight_eq_perfectMatchingCount] using h
  let w := (G.toEdgeWeight ℕ).comap e.symm
  have hw := WeightedGraph.matchingGenFun_congr e (G.toEdgeWeight ℕ)
  have hcut := matchingGenFun_cutVertex_even w (fun a b ↦ by simp [w, hcross a b]) hA
  have hAeq : w.restrictInl = G_A.toEdgeWeight ℕ := by
    ext a₁ a₂; simp [w, hA_adj]
  have hReq : w.restrictInr = G_R.toEdgeWeight ℕ := by
    ext r₁ r₂; simp [w, hR_adj]
  rw [← hw, hcut, hAeq, hReq]

/-- Cut-vertex factorization of `perfectMatchingCount` when the left piece `A` has odd size. -/
theorem cut_vertex_odd_perfectMatchingCount {V A B : Type*}
    [Fintype V] [Fintype A] [Fintype B]
    (G : SimpleGraph V) (G_L : SimpleGraph (A ⊕ Unit)) (G_B : SimpleGraph B)
    (e : V ≃ (A ⊕ Unit) ⊕ B)
    (hL_adj : ∀ l₁ l₂, G_L.Adj l₁ l₂ ↔ G.Adj (e.symm (.inl l₁)) (e.symm (.inl l₂)))
    (hB_adj : ∀ b₁ b₂, G_B.Adj b₁ b₂ ↔ G.Adj (e.symm (.inr b₁)) (e.symm (.inr b₂)))
    (hcross : ∀ a b, ¬ G.Adj (e.symm (.inl (.inl a))) (e.symm (.inr b)))
    (hA : Odd (Fintype.card A)) :
    G.perfectMatchingCount = G_L.perfectMatchingCount * G_B.perfectMatchingCount := by
  classical
  suffices h : (G.toEdgeWeight ℕ).matchingGenFun =
      (G_L.toEdgeWeight ℕ).matchingGenFun * (G_B.toEdgeWeight ℕ).matchingGenFun by
    simpa [SimpleGraph.matchingGenFun_toEdgeWeight_eq_perfectMatchingCount] using h
  let w := (G.toEdgeWeight ℕ).comap e.symm
  have hw := WeightedGraph.matchingGenFun_congr e (G.toEdgeWeight ℕ)
  have hcut := matchingGenFun_cutVertex_odd w (fun a b ↦ by simp [w, hcross a b]) hA
  have hLeq : w.restrictInl = G_L.toEdgeWeight ℕ := by
    ext l₁ l₂; simp [w, hL_adj]
  have hBeq : w.restrictInr = G_B.toEdgeWeight ℕ := by
    ext b₁ b₂; simp [w, hB_adj]
  rw [← hw, hcut, hLeq, hBeq]

end Papers.arxiv_2609_38493
