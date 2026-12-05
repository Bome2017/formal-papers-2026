module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Cardinal, Rose McCarty, Yelena
   Yuditsky, "Biclique decompositions from Welzl orders", arXiv:2606.09785,
   https://arxiv.org/abs/2606.09785. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_09785.WelzlOrders
public import PaperLib.Combinatorics.StructuralDecomposition.RankLayout

import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.FieldTheory.Finiteness

/-!
# Bounded Rank-Width Implies Linear Neighborhood Complexity

This module proves unconditionally under standard Lean axioms that every finite graph of rank-width
at most `k` (`SimpleGraph.HasRankwidthLe G k`) has linear neighborhood complexity
`η_G(m) ≤ 21 * 4 ^ k * m`, and hence admits a biclique decomposition of size `O(n log² n)`.

The proof decomposes the Steiner subtree of a target subset `C` inside the subcubic rank layout
into at most `3 |C|` terminal/branch vertices and at most `9 |C|` maximal degree-`2` paths, each
separated from `C` by at most two tree edges of binary cut-rank at most `k`, yielding at most
`2 ^ k` (respectively `4 ^ k`) distinct neighborhood traces per region.
-/

namespace Papers.arxiv_2606_09785

public section

universe u

private lemma card_nbhd_traces_of_cutRank_le {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Set V} [DecidablePred fun v : V ↦ v ∉ S]
    {k : ℕ} (hcut : G.cutRank S ≤ k) (C : Finset V) (hCS : (C : Set V) ⊆ S) :
    ((Finset.univ.filter fun v : V ↦ v ∉ S).image fun v ↦ C.filter (G.Adj v)).card ≤ 2 ^ k := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Fintype (Sᶜ : Set V) := Fintype.ofFinite (Sᶜ : Set V)
  let M : Matrix S (Sᶜ : Set V) (ZMod 2) := G.cutMatrix (ZMod 2) S
  let W : Submodule (ZMod 2) (S → ZMod 2) := Submodule.span (ZMod 2) (Set.range M.col)
  have hrank : Module.finrank (ZMod 2) W ≤ k := by
    have h1 : M.rank = G.cutRank S := by
      rw [SimpleGraph.cutRank_def, SimpleGraph.cutRankOver_eq_matrix_rank]
    rw [← Matrix.rank_eq_finrank_span_cols, h1]
    exact hcut
  let _ : Fintype W := Fintype.ofFinite W
  have hcardW : Fintype.card W ≤ 2 ^ k := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := W), ZMod.card 2]
    exact Nat.pow_le_pow_right (by norm_num) hrank
  let f : W → Finset V := fun w ↦ C.filter fun u ↦ ∃ hu : u ∈ S, w.1 ⟨u, hu⟩ = 1
  have hsub : ((Finset.univ.filter fun v : V ↦ v ∉ S).image fun v ↦ C.filter (G.Adj v)) ⊆
      Finset.univ.image f := by
    intro A hA
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hA
    have hvS : v ∈ (Sᶜ : Set V) := (Finset.mem_filter.mp hv).2
    refine Finset.mem_image.mpr ⟨⟨M.col ⟨v, hvS⟩, Submodule.subset_span ⟨⟨v, hvS⟩, rfl⟩⟩,
      Finset.mem_univ _, ?_⟩
    ext u
    change u ∈ C.filter (fun u ↦ ∃ hu : u ∈ S, M.col ⟨v, hvS⟩ ⟨u, hu⟩ = 1) ↔
      u ∈ C.filter (G.Adj v)
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Matrix.col_apply, M]
    constructor
    · rintro ⟨huC, huS, h1⟩
      refine ⟨huC, ?_⟩
      rw [SimpleGraph.cutMatrix_apply] at h1
      split_ifs at h1 with hadj
      · exact hadj.symm
      · exact absurd h1 zero_ne_one
    · rintro ⟨huC, hadj⟩
      have huS : u ∈ S := hCS huC
      refine ⟨huC, huS, ?_⟩
      rw [SimpleGraph.cutMatrix_apply]
      have hadj' : G.Adj u v := hadj.symm
      simp only [hadj', ↓reduceIte]
  exact (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (by
    simpa only [Finset.card_univ] using hcardW))

private lemma card_nbhd_traces_of_two_cuts_le {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S₁ S₂ : Set V}
    [DecidablePred fun v : V ↦ v ∉ S₁ ∧ v ∉ S₂] {k : ℕ}
    (hcut₁ : G.cutRank S₁ ≤ k) (hcut₂ : G.cutRank S₂ ≤ k)
    (C : Finset V) (hC : (C : Set V) ⊆ S₁ ∪ S₂) :
    ((Finset.univ.filter fun v : V ↦ v ∉ S₁ ∧ v ∉ S₂).image fun v ↦ C.filter (G.Adj v)).card ≤
      4 ^ k := by
  classical
  let C₁ : Finset V := C.filter fun u ↦ u ∈ S₁
  let C₂ : Finset V := C.filter fun u ↦ u ∈ S₂
  let U : Finset V := Finset.univ.filter fun v : V ↦ v ∉ S₁ ∧ v ∉ S₂
  let U₁ : Finset V := Finset.univ.filter fun v : V ↦ v ∉ S₁
  let U₂ : Finset V := Finset.univ.filter fun v : V ↦ v ∉ S₂
  have h1 : (U₁.image fun v ↦ C₁.filter (G.Adj v)).card ≤ 2 ^ k :=
    card_nbhd_traces_of_cutRank_le G hcut₁ C₁ (fun u hu ↦ (Finset.mem_filter.mp hu).2)
  have h2 : (U₂.image fun v ↦ C₂.filter (G.Adj v)).card ≤ 2 ^ k :=
    card_nbhd_traces_of_cutRank_le G hcut₂ C₂ (fun u hu ↦ (Finset.mem_filter.mp hu).2)
  have hsub : (U.image fun v ↦ C.filter (G.Adj v)) ⊆
      ((U₁.image fun v ↦ C₁.filter (G.Adj v)) ×ˢ
        (U₂.image fun v ↦ C₂.filter (G.Adj v))).image fun p ↦ p.1 ∪ p.2 := by
    intro A hA
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨_, hv1, hv2⟩ := Finset.mem_filter.mp hv
    refine Finset.mem_image.mpr ⟨(C₁.filter (G.Adj v), C₂.filter (G.Adj v)),
      Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hv1⟩, rfl⟩, Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv2⟩,
        rfl⟩⟩, ?_⟩
    ext u
    simp only [Finset.mem_union, Finset.mem_filter, C₁, C₂]
    constructor
    · rintro (⟨⟨huC, _⟩, hadj⟩ | ⟨⟨huC, _⟩, hadj⟩) <;> exact ⟨huC, hadj⟩
    · rintro ⟨huC, hadj⟩
      rcases hC huC with hu1 | hu2
      · exact Or.inl ⟨⟨huC, hu1⟩, hadj⟩
      · exact Or.inr ⟨⟨huC, hu2⟩, hadj⟩
  calc (U.image fun v ↦ C.filter (G.Adj v)).card
      ≤ (((U₁.image fun v ↦ C₁.filter (G.Adj v)) ×ˢ
          (U₂.image fun v ↦ C₂.filter (G.Adj v))).image fun p ↦ p.1 ∪ p.2).card :=
        Finset.card_le_card hsub
    _ ≤ ((U₁.image fun v ↦ C₁.filter (G.Adj v)) ×ˢ
          (U₂.image fun v ↦ C₂.filter (G.Adj v))).card := Finset.card_image_le
    _ = (U₁.image fun v ↦ C₁.filter (G.Adj v)).card *
          (U₂.image fun v ↦ C₂.filter (G.Adj v)).card := Finset.card_product _ _
    _ ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul h1 h2
    _ = 4 ^ k := by rw [← mul_pow]; norm_num

private lemma card_edgeFinset_le_of_isAcyclic {α : Type*} [Fintype α]
    (F : SimpleGraph α) [DecidableRel F.Adj] (hF : F.IsAcyclic) :
    F.edgeFinset.card ≤ Fintype.card α := by
  classical
  have hcomp_tree : ∀ C : F.ConnectedComponent, C.toSimpleGraph.IsTree := fun C ↦
    ⟨C.connected_toSimpleGraph, fun _ c hc ↦
      hF (c.map (SimpleGraph.Embedding.induce (G := F) C.supp).toHom)
        (hc.map (SimpleGraph.Embedding.induce (G := F) C.supp).injective)⟩
  have hsum_card : ∑ C : F.ConnectedComponent, Fintype.card C.supp = Fintype.card α := by
    rw [← Fintype.card_sigma]
    refine Fintype.card_congr
      { toFun := fun p ↦ p.2.1
        invFun := fun v ↦ ⟨F.connectedComponentMk v, ⟨v, rfl⟩⟩
        left_inv := fun ⟨C, ⟨v, hv⟩⟩ ↦ by
          have : F.connectedComponentMk v = C := hv
          subst this; rfl
        right_inv := fun _ ↦ rfl }
  have hsum_edges : ∑ C : F.ConnectedComponent, C.toSimpleGraph.edgeFinset.card =
      F.edgeFinset.card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ ↦ Sym2.map Subtype.val p.2) ?_ ?_ ?_
    · intro ⟨C, e⟩ hp
      have he := (Finset.mem_sigma.mp hp).2
      rw [SimpleGraph.mem_edgeFinset] at he ⊢
      induction e using Sym2.ind with
      | _ x y => exact he
    · intro ⟨C₁, e₁⟩ hp₁ ⟨C₂, e₂⟩ hp₂ hEq
      induction e₁ using Sym2.ind with
      | _ x₁ y₁ =>
        induction e₂ using Sym2.ind with
        | _ x₂ y₂ =>
          have hEq' : s(x₁.1, y₁.1) = s(x₂.1, y₂.1) := hEq
          have hC : C₁ = C₂ := by
            rcases Sym2.eq_iff.mp hEq' with ⟨hx, _⟩ | ⟨hx, _⟩
            · exact x₁.2.symm.trans (hx ▸ x₂.2)
            · exact x₁.2.symm.trans (hx ▸ y₂.2)
          subst hC
          congr 1
          rcases Sym2.eq_iff.mp hEq' with ⟨hx, hy⟩ | ⟨hx, hy⟩
          · exact congrArg₂ (fun a b ↦ s(a, b)) (Subtype.ext hx) (Subtype.ext hy)
          · rw [Sym2.eq_swap]
            exact congrArg₂ (fun a b ↦ s(a, b)) (Subtype.ext hy) (Subtype.ext hx)
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ x y =>
        let C := F.connectedComponentMk x
        have hy : y ∈ C.supp := SimpleGraph.ConnectedComponent.eq.mpr he.reachable.symm
        refine ⟨⟨C, s(⟨x, rfl⟩, ⟨y, hy⟩)⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        exact SimpleGraph.mem_edgeFinset.mpr he
  have hle : ∑ C : F.ConnectedComponent, C.toSimpleGraph.edgeFinset.card ≤
      ∑ C : F.ConnectedComponent, Fintype.card C.supp :=
    Finset.sum_le_sum fun C _ ↦ by
      have ht : C.toSimpleGraph.edgeFinset.card + 1 = Fintype.card C.supp :=
        (hcomp_tree C).card_edgeFinset
      omega
  linarith

private lemma mem_treeEdgeSide_of_walk_avoiding {I : Type*} {T : SimpleGraph I}
    {s t x : I} (p : T.Walk s x) (ht : t ∉ p.support) : x ∈ T.treeEdgeSide s t := by
  rw [SimpleGraph.mem_treeEdgeSide_iff, SimpleGraph.reachable_deleteEdges_iff_exists_walk]
  exact ⟨p, fun hmem ↦ ht (p.snd_mem_support_of_mem_edges hmem)⟩

private lemma exists_first_exit_edge {I : Type*} {T : SimpleGraph I} {P : Set I}
    {u v : I} (p : T.Walk u v) (hu : u ∈ P) (hv : v ∉ P) :
    ∃ x y : I, x ∈ P ∧ y ∉ P ∧ T.Adj x y ∧ (p.IsPath → v ∈ T.treeEdgeSide y x) := by
  induction p with
  | nil => exact absurd hu hv
  | @cons a b c hab q ih =>
    by_cases hb : b ∈ P
    · obtain ⟨x, y, hx, hy, hxy, hside⟩ := ih hb hv
      exact ⟨x, y, hx, hy, hxy, fun hp ↦
        hside ((SimpleGraph.Walk.cons_isPath_iff hab q).mp hp).1⟩
    · refine ⟨a, b, hu, hb, hab, fun hp ↦ ?_⟩
      exact mem_treeEdgeSide_of_walk_avoiding q
        ((SimpleGraph.Walk.cons_isPath_iff hab q).mp hp).2

private lemma exists_first_entry {I : Type*} {T : SimpleGraph I} {S : Set I}
    {z s₀ : I} (p : T.Walk z s₀) (hs₀ : s₀ ∈ S) :
    ∃ x ∈ S, (x = z) ∨ (∃ u ∉ S, T.Adj u x ∧ ∃ q : T.Walk z u, ∀ w ∈ q.support, w ∉ S) := by
  induction p with
  | nil => exact ⟨_, hs₀, Or.inl rfl⟩
  | @cons a b c hab q ih =>
    by_cases ha : a ∈ S
    · exact ⟨a, ha, Or.inl rfl⟩
    · by_cases hb : b ∈ S
      · refine ⟨b, hb, Or.inr ⟨a, ha, hab, SimpleGraph.Walk.nil, fun w hw ↦ ?_⟩⟩
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
        exact hw ▸ ha
      · obtain ⟨x, hxS, hEq | ⟨u, huS, hux, q', hq'⟩⟩ := ih hs₀
        · exact absurd (hEq ▸ hxS) hb
        · refine ⟨x, hxS, Or.inr ⟨u, huS, hux, SimpleGraph.Walk.cons hab q', fun w hw ↦ ?_⟩⟩
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact ha
          · exact hq' w hw'

private lemma mem_of_mem_support_map_induce {I : Type*} {T : SimpleGraph I} {s : Set I}
    {a b : s} (w : (T.induce s).Walk a b) {z : I}
    (hz : z ∈ (w.map (SimpleGraph.Embedding.induce (G := T) s).toHom).support) : z ∈ s := by
  induction w with
  | @nil u =>
    simp only [SimpleGraph.Walk.map_nil, SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    exact hz ▸ u.2
  | @cons u v c huv q ih =>
    simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact u.2
    · exact ih hz'

private lemma openNeighborhoodComplexityOn_le_of_rankLayout {V : Type u} [Fintype V]
    (G : SimpleGraph V) {m k : ℕ}
    {T : SimpleGraph (Fin m)} {lam : V → Fin m} (hL : SimpleGraph.IsRankLayout T lam)
    (hcut : ∀ ⦃s t : Fin m⦄, T.Adj s t → G.cutRank (lam ⁻¹' T.treeEdgeSide s t) ≤ k)
    (C : Finset V) (hC : 1 ≤ C.card) :
    openNeighborhoodComplexityOn G C ≤ 21 * 4 ^ k * C.card := by
  classical
  have hT : T.IsTree := hL.1.2.1
  have hdeg3 : ∀ x : Fin m, (T.neighborFinset x).card ≤ 3 := fun x ↦ by
    have h := hL.1.2.2 x
    rwa [SimpleGraph.ncard_neighborSet, ← SimpleGraph.card_neighborFinset_eq_degree] at h
  let A : Finset (Fin m) := C.image lam
  have hA_card : A.card = C.card := Finset.card_image_of_injective C hL.2.1
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨r₀, hr₀A⟩ := hA_ne
  let HasA : Fin m → Fin m → Prop := fun y x ↦ ∃ a ∈ A, a ∈ T.treeEdgeSide y x
  let dA : Fin m → ℕ := fun x ↦ (Finset.univ.filter fun y ↦ T.Adj x y ∧ HasA y x).card
  let S : Finset (Fin m) := Finset.univ.filter fun x ↦ x ∈ A ∨ 2 ≤ dA x
  let B : Finset (Fin m) := Finset.univ.filter fun x ↦ x ∈ A ∨ 3 ≤ dA x
  have hAS : A ⊆ S := fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hx⟩
  have hAB : A ⊆ B := fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hx⟩
  have hBS : B ⊆ S := fun x hx ↦ by
    rcases (Finset.mem_filter.mp hx).2 with h | h
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (by omega)⟩
  have hasA_of_mem_S : ∀ {p q : Fin m}, T.Adj p q → p ∈ S → HasA p q := by
    intro p q hpq hpS
    rcases (Finset.mem_filter.mp hpS).2 with hpA | hd
    · exact ⟨p, hpA, T.self_mem_treeEdgeSide p q⟩
    · have hex : ∃ z, T.Adj p z ∧ HasA z p ∧ z ≠ q := by
        by_contra hno; push Not at hno
        have hsub : (Finset.univ.filter fun z ↦ T.Adj p z ∧ HasA z p) ⊆ {q} := by
          intro z hz
          obtain ⟨_, hpz, hzp⟩ := Finset.mem_filter.mp hz
          exact Finset.mem_singleton.mpr (hno z hpz hzp)
        have hle : dA p ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
        omega
      obtain ⟨z, hpz, ⟨a, haA, haz⟩, hzq⟩ := hex
      exact ⟨a, haA, hT.treeEdgeSide_subset_of_adj hpz.symm hzq haz⟩
  have hedge_S : ∀ {x y : Fin m}, T.Adj x y → (x ∈ S ∧ y ∈ S ↔ HasA x y ∧ HasA y x) := by
    intro x y hxy
    constructor
    · rintro ⟨hxS, hyS⟩; exact ⟨hasA_of_mem_S hxy hxS, hasA_of_mem_S hxy.symm hyS⟩
    · rintro ⟨hxyA, hyxA⟩
      have half : ∀ {p q : Fin m}, T.Adj p q → HasA p q → HasA q p → p ∈ S := by
        intro p q hpq ⟨a, haA, hap⟩ hqpA
        by_cases hpA : p ∈ A
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hpA⟩
        · rw [hT.treeEdgeSide_eq_singleton_union_biUnion hpq] at hap
          rcases hap with rfl | hap
          · exact absurd haA hpA
          · simp only [Set.mem_iUnion, Set.mem_sdiff, SimpleGraph.mem_neighborSet,
              Set.mem_singleton_iff] at hap
            obtain ⟨z, ⟨hpz, hzq⟩, haz⟩ := hap
            have hsub : ({q, z} : Finset (Fin m)) ⊆
                Finset.univ.filter fun w ↦ T.Adj p w ∧ HasA w p := by
              intro w hw
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq, hqpA⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpz, ⟨a, haA, haz⟩⟩
            have h2 : 2 ≤ dA p := by
              have hcard := Finset.card_le_card hsub
              rwa [Finset.card_pair (Ne.symm hzq)] at hcard
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h2⟩
      exact ⟨half hxy hxyA hyxA, half hxy.symm hyxA hxyA⟩
  have hdeg_SA : ∀ x ∈ S, x ∉ A → (S.filter (T.Adj x)).card = dA x := by
    intro x hxS hxA
    congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hyS, hxy⟩
      exact ⟨hxy, ((hedge_S hxy).mp ⟨hxS, hyS⟩).2⟩
    · rintro ⟨hxy, hyxA⟩
      exact ⟨((hedge_S hxy).mpr ⟨hasA_of_mem_S hxy hxS, hyxA⟩).2, hxy⟩
  have hB_card : B.card ≤ 3 * A.card := by
    let TS : SimpleGraph (S : Set (Fin m)) := T.induce (S : Set (Fin m))
    have hTS_acyc : TS.IsAcyclic := fun _ c hc ↦
      hT.isAcyclic (c.map (SimpleGraph.Embedding.induce (G := T) (S : Set (Fin m))).toHom)
        (hc.map (SimpleGraph.Embedding.induce (G := T) (S : Set (Fin m))).injective)
    have hedge_le : TS.edgeFinset.card ≤ S.card := by
      have h1 := card_edgeFinset_le_of_isAcyclic TS hTS_acyc
      have h2 : Fintype.card (S : Set (Fin m)) = S.card := Fintype.card_coe S
      omega
    have hsum_deg : ∑ x : (S : Set (Fin m)), TS.degree x ≤ 2 * S.card := by
      rw [SimpleGraph.sum_degrees_eq_twice_card_edges]; omega
    have hdeg_eq : ∀ x : (S : Set (Fin m)), TS.degree x = (S.filter (T.Adj x.1)).card := by
      intro x
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun y _ ↦ y.1) ?_ ?_ ?_
      · intro y hy
        exact Finset.mem_filter.mpr ⟨y.2, (SimpleGraph.mem_neighborFinset TS x y).mp hy⟩
      · intro y₁ _ y₂ _ h; exact Subtype.ext h
      · intro y hy
        obtain ⟨hyS, hxy⟩ := Finset.mem_filter.mp hy
        exact ⟨⟨y, hyS⟩, (SimpleGraph.mem_neighborFinset TS x ⟨y, hyS⟩).mpr hxy, rfl⟩
    have hsum_S : ∑ x ∈ S, (S.filter (T.Adj x)).card ≤ 2 * S.card := by
      have h1 : ∑ x : (S : Set (Fin m)), TS.degree x =
          ∑ x ∈ S, (S.filter (T.Adj x)).card :=
        (Finset.sum_congr rfl fun x _ ↦ hdeg_eq x).trans
          (Finset.sum_coe_sort S fun x ↦ (S.filter (T.Adj x)).card)
      omega
    have hsum_SA : ∑ x ∈ S \ A, (S.filter (T.Adj x)).card ≤ 2 * S.card :=
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ ↦ Nat.zero_le _).trans
        hsum_S
    have hlower : 2 * (S \ A).card + (B \ A).card ≤ ∑ x ∈ S \ A, (S.filter (T.Adj x)).card := by
      have hsplit : S \ A = (B \ A) ∪ (S \ B) := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · intro ⟨hxS, hxA⟩
          by_cases hxB : x ∈ B
          · exact Or.inl ⟨hxB, hxA⟩
          · exact Or.inr ⟨hxS, hxB⟩
        · rintro (⟨hxB, hxA⟩ | ⟨hxS, hxB⟩)
          · exact ⟨hBS hxB, hxA⟩
          · exact ⟨hxS, fun hxA ↦ hxB (hAB hxA)⟩
      have hdisj : Disjoint (B \ A) (S \ B) := Finset.disjoint_left.mpr fun x h1 h2 ↦
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
      rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.sum_union hdisj]
      have hB_ge : ∑ x ∈ B \ A, (S.filter (T.Adj x)).card ≥ 3 * (B \ A).card := by
        calc 3 * (B \ A).card = ∑ _x ∈ B \ A, 3 := by simp [mul_comm]
          _ ≤ ∑ x ∈ B \ A, (S.filter (T.Adj x)).card := Finset.sum_le_sum fun x hx ↦ by
              obtain ⟨hxB, hxA⟩ := Finset.mem_sdiff.mp hx
              rw [hdeg_SA x (hBS hxB) hxA]
              exact (Finset.mem_filter.mp hxB).2.resolve_left hxA
      have hSB_ge : ∑ x ∈ S \ B, (S.filter (T.Adj x)).card ≥ 2 * (S \ B).card := by
        calc 2 * (S \ B).card = ∑ _x ∈ S \ B, 2 := by simp [mul_comm]
          _ ≤ ∑ x ∈ S \ B, (S.filter (T.Adj x)).card := Finset.sum_le_sum fun x hx ↦ by
              obtain ⟨hxS, hxB⟩ := Finset.mem_sdiff.mp hx
              have hxA : x ∉ A := fun h ↦ hxB (hAB h)
              rw [hdeg_SA x hxS hxA]
              exact (Finset.mem_filter.mp hxS).2.resolve_left hxA
      omega
    have hcard_S : S.card = A.card + (S \ A).card := by
      have := Finset.card_sdiff_add_card_eq_card hAS; omega
    have hcard_B : B.card = A.card + (B \ A).card := by
      have := Finset.card_sdiff_add_card_eq_card hAB; omega
    omega
  let SB : Finset (Fin m) := S \ B
  let TSB : SimpleGraph (SB : Set (Fin m)) := T.induce (SB : Set (Fin m))
  have hdeg_SB_eq_two : ∀ x ∈ SB, (S.filter (T.Adj x)).card = 2 := by
    intro x hx
    obtain ⟨hxS, hxB⟩ := Finset.mem_sdiff.mp hx
    have hxA : x ∉ A := fun h ↦ hxB (hAB h)
    rw [hdeg_SA x hxS hxA]
    have hge2 : 2 ≤ dA x := (Finset.mem_filter.mp hxS).2.resolve_left hxA
    have hlt3 : ¬ 3 ≤ dA x := fun h3 ↦ hxB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h3⟩)
    omega
  let bdry (P : TSB.ConnectedComponent) : Finset (Fin m × Fin m) :=
    (SB ×ˢ B).filter fun p ↦ (∃ hu : p.1 ∈ SB, ⟨p.1, hu⟩ ∈ P.supp) ∧ T.Adj p.1 p.2
  have hbdry_card : ∀ P : TSB.ConnectedComponent, (bdry P).card = 2 := by
    intro P
    have hP_tree : P.toSimpleGraph.IsTree :=
      ⟨P.connected_toSimpleGraph, fun _ c hc ↦
        hT.isAcyclic
          ((c.map (SimpleGraph.Embedding.induce (G := TSB) P.supp).toHom).map
            (SimpleGraph.Embedding.induce (G := T) (SB : Set (Fin m))).toHom)
          ((hc.map (SimpleGraph.Embedding.induce (G := TSB) P.supp).injective).map
            (SimpleGraph.Embedding.induce (G := T) (SB : Set (Fin m))).injective)⟩
    have hP_edges : P.toSimpleGraph.edgeFinset.card + 1 = Fintype.card P.supp :=
      hP_tree.card_edgeFinset
    have hsum_degP : ∑ u : P.supp, P.toSimpleGraph.degree u = 2 * Fintype.card P.supp - 2 := by
      have h1 : ∑ u : P.supp, P.toSimpleGraph.degree u = 2 * P.toSimpleGraph.edgeFinset.card :=
        P.toSimpleGraph.sum_degrees_eq_twice_card_edges
      have hpos : 1 ≤ Fintype.card P.supp := by
        obtain ⟨u, hu⟩ := P.nonempty_supp
        exact Fintype.card_pos_iff.mpr ⟨⟨u, hu⟩⟩
      omega
    have hdeg_split : ∀ u : P.supp,
        P.toSimpleGraph.degree u + (B.filter (T.Adj u.1.1)).card = 2 := by
      intro u
      have h2 := hdeg_SB_eq_two u.1.1 u.1.2
      have hpart : S.filter (T.Adj u.1.1) =
          (SB.filter (T.Adj u.1.1)) ∪ (B.filter (T.Adj u.1.1)) := by
        ext w; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, SB]
        constructor
        · rintro ⟨hwS, huw⟩
          by_cases hwB : w ∈ B
          · exact Or.inr ⟨hwB, huw⟩
          · exact Or.inl ⟨⟨hwS, hwB⟩, huw⟩
        · rintro (⟨⟨hwS, _⟩, huw⟩ | ⟨hwB, huw⟩)
          · exact ⟨hwS, huw⟩
          · exact ⟨hBS hwB, huw⟩
      have hdisj : Disjoint (SB.filter (T.Adj u.1.1)) (B.filter (T.Adj u.1.1)) :=
        Finset.disjoint_left.mpr fun w h1 h2 ↦
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
      have hdegP_eq : P.toSimpleGraph.degree u = (SB.filter (T.Adj u.1.1)).card := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun w _ ↦ w.1.1) ?_ ?_ ?_
        · intro w hw
          exact Finset.mem_filter.mpr
            ⟨w.1.2, (SimpleGraph.mem_neighborFinset P.toSimpleGraph u w).mp hw⟩
        · intro w₁ _ w₂ _ h; exact Subtype.ext (Subtype.ext h)
        · intro w hw
          obtain ⟨hwSB, huw⟩ := Finset.mem_filter.mp hw
          have hwP : ⟨w, hwSB⟩ ∈ P.supp := P.mem_supp_of_adj_mem_supp u.2 huw
          exact ⟨⟨⟨w, hwSB⟩, hwP⟩,
            (SimpleGraph.mem_neighborFinset P.toSimpleGraph u ⟨⟨w, hwSB⟩, hwP⟩).mpr huw, rfl⟩
      rw [hpart, Finset.card_union_of_disjoint hdisj] at h2
      omega
    have hbdry_sum : (bdry P).card = ∑ u : P.supp, (B.filter (T.Adj u.1.1)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p hp ↦ ⟨⟨⟨p.1, (Finset.mem_product.mp
        (Finset.mem_filter.mp hp).1).1⟩, (Finset.mem_filter.mp hp).2.1.choose_spec⟩, p.2⟩) ?_ ?_ ?_
      · intro p hp
        obtain ⟨hprod, ⟨_, _⟩, hadj⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hprod).2, hadj⟩⟩
      · rintro ⟨u₁, b₁⟩ _ ⟨u₂, b₂⟩ _ hEq
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at hEq
        exact Prod.ext (congrArg (fun x ↦ x.1.1) hEq.1) hEq.2
      · intro ⟨u, b⟩ h
        obtain ⟨_, hb⟩ := Finset.mem_sigma.mp h
        obtain ⟨hbB, hadj⟩ := Finset.mem_filter.mp hb
        exact ⟨(u.1.1, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨u.1.2, hbB⟩,
          ⟨u.1.2, u.2⟩, hadj⟩, rfl⟩
    have hsum_both : ∑ u : P.supp, (P.toSimpleGraph.degree u + (B.filter (T.Adj u.1.1)).card) =
        2 * Fintype.card P.supp := by
      calc ∑ u : P.supp, (P.toSimpleGraph.degree u + (B.filter (T.Adj u.1.1)).card)
          = ∑ _u : P.supp, 2 := Finset.sum_congr rfl fun u _ ↦ hdeg_split u
        _ = 2 * Fintype.card P.supp := by simp [mul_comm]
    rw [Finset.sum_add_distrib, hsum_degP, ← hbdry_sum] at hsum_both
    have hpos : 1 ≤ Fintype.card P.supp := by
      obtain ⟨u, hu⟩ := P.nonempty_supp
      exact Fintype.card_pos_iff.mpr ⟨⟨u, hu⟩⟩
    omega
  have hE_out_card : ((Finset.univ ×ˢ B).filter fun p : Fin m × Fin m ↦ T.Adj p.2 p.1).card ≤
      3 * B.card := by
    have hEq : ((Finset.univ ×ˢ B).filter fun p : Fin m × Fin m ↦ T.Adj p.2 p.1).card =
        ∑ b ∈ B, (T.neighborFinset b).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p hp ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_
      · intro p hp
        obtain ⟨hprod, hadj⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_sigma.mpr ⟨(Finset.mem_product.mp hprod).2,
          (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj⟩
      · rintro ⟨u₁, b₁⟩ _ ⟨u₂, b₂⟩ _ h
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        exact Prod.ext h.2 h.1
      · intro ⟨b, u⟩ h
        obtain ⟨hbB, hu⟩ := Finset.mem_sigma.mp h
        exact ⟨(u, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, hbB⟩,
          (SimpleGraph.mem_neighborFinset _ _ _).mp hu⟩, rfl⟩
    rw [hEq]
    calc ∑ b ∈ B, (T.neighborFinset b).card
        ≤ ∑ _b ∈ B, 3 := Finset.sum_le_sum fun b _ ↦ hdeg3 b
      _ = 3 * B.card := by simp [mul_comm]
  have hcomp_card : Fintype.card TSB.ConnectedComponent ≤ 3 * B.card := by
    have hpick : ∀ P : TSB.ConnectedComponent, (bdry P).Nonempty := fun P ↦
      Finset.card_pos.mp (by rw [hbdry_card P]; omega)
    let φ : TSB.ConnectedComponent → Fin m × Fin m := fun P ↦ (hpick P).choose
    have hφ_inj : Function.Injective φ := fun P₁ P₂ hEq ↦ by
      have h1 := (Finset.mem_filter.mp (hpick P₁).choose_spec).2.1
      have h2 := (Finset.mem_filter.mp (hpick P₂).choose_spec).2.1
      have h3 : (⟨(φ P₂).1, h2.choose⟩ : (SB : Set (Fin m))) = ⟨(φ P₁).1, h1.choose⟩ :=
        Subtype.ext (congrArg Prod.fst hEq.symm)
      exact SimpleGraph.ConnectedComponent.eq_of_common_vertex h1.choose_spec (h3 ▸ h2.choose_spec)
    calc Fintype.card TSB.ConnectedComponent
        = (Finset.univ.image φ).card := by
          rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ]
      _ ≤ ((Finset.univ ×ˢ B).filter fun p : Fin m × Fin m ↦ T.Adj p.2 p.1).card :=
          Finset.card_le_card fun _ h ↦ by
            obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp h
            have hspec := Finset.mem_filter.mp (hpick P).choose_spec
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
              (Finset.mem_product.mp hspec.1).2⟩, hspec.2.2.symm⟩
      _ ≤ 3 * B.card := hE_out_card
  -- For each component `P` of `TSB`, extract its two boundary edges `e1 P` and `e2 P`.
  have hbdry_two : ∀ P : TSB.ConnectedComponent,
      ∃ e₁ e₂ : Fin m × Fin m, e₁ ≠ e₂ ∧ bdry P = {e₁, e₂} :=
    fun P ↦ Finset.card_eq_two.mp (hbdry_card P)
  let e1 (P : TSB.ConnectedComponent) : Fin m × Fin m := (hbdry_two P).choose
  let e2 (P : TSB.ConnectedComponent) : Fin m × Fin m := (hbdry_two P).choose_spec.choose
  have hbdry_eq (P : TSB.ConnectedComponent) : bdry P = {e1 P, e2 P} :=
    (hbdry_two P).choose_spec.choose_spec.2
  have he1_mem (P : TSB.ConnectedComponent) : e1 P ∈ bdry P := by
    rw [hbdry_eq P]; exact Finset.mem_insert_self ..
  have he2_mem (P : TSB.ConnectedComponent) : e2 P ∈ bdry P := by
    rw [hbdry_eq P]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  -- Three trace families covering `openNeighborhoodTrace G C`.
  let outPairs : Finset (Fin m × Fin m) :=
    (Finset.univ ×ˢ B).filter fun p ↦ p.1 ∉ S ∧ T.Adj p.1 p.2
  have houtPairs_card : outPairs.card ≤ 3 * B.card :=
    (Finset.card_le_card fun p hp ↦ by
      obtain ⟨hprod, _, hadj⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hprod, hadj.symm⟩).trans hE_out_card
  let traceB : Finset (Finset V) :=
    (Finset.univ.filter fun v : V ↦ lam v ∈ B).image fun v ↦ C.filter (G.Adj v)
  have htraceB : traceB.card ≤ B.card := by
    calc traceB.card
        ≤ (Finset.univ.filter fun v : V ↦ lam v ∈ B).card := Finset.card_image_le
      _ ≤ B.card := by
          rw [← Finset.card_image_of_injective _ hL.2.1]
          exact Finset.card_le_card fun _ hx ↦ by
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
            exact (Finset.mem_filter.mp hv).2
  let traceOut (p : Fin m × Fin m) : Finset (Finset V) :=
    (Finset.univ.filter fun v : V ↦ lam v ∈ T.treeEdgeSide p.1 p.2).image fun v ↦ C.filter (G.Adj v)
  have htraceOut : ∀ p ∈ outPairs, (traceOut p).card ≤ 2 ^ k := by
    intro ⟨u, b⟩ hp
    obtain ⟨hprod, huS, hub⟩ := Finset.mem_filter.mp hp
    have hbS : b ∈ S := hBS (Finset.mem_product.mp hprod).2
    have hCS : (C : Set V) ⊆ lam ⁻¹' T.treeEdgeSide b u := by
      intro c hc
      by_contra hnot
      have hc_side : lam c ∈ T.treeEdgeSide u b := by
        rw [← hT.compl_treeEdgeSide hub.symm]; exact hnot
      have hHas_ub : HasA u b := ⟨lam c, Finset.mem_image.mpr ⟨c, hc, rfl⟩, hc_side⟩
      have hHas_bu : HasA b u := hasA_of_mem_S hub.symm hbS
      exact huS (((hedge_S hub).mpr ⟨hHas_ub, hHas_bu⟩).1)
    have hfilt : (Finset.univ.filter fun v : V ↦ lam v ∈ T.treeEdgeSide u b) =
        Finset.univ.filter fun v : V ↦ v ∉ lam ⁻¹' T.treeEdgeSide b u := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_preimage]
      rw [← Set.mem_compl_iff, hT.compl_treeEdgeSide hub.symm]
    simpa only [traceOut, hfilt] using
      card_nbhd_traces_of_cutRank_le G (hcut hub.symm) C hCS
  let traceComp (P : TSB.ConnectedComponent) : Finset (Finset V) :=
    (Finset.univ.filter fun v : V ↦
      lam v ∉ T.treeEdgeSide (e1 P).2 (e1 P).1 ∧
      lam v ∉ T.treeEdgeSide (e2 P).2 (e2 P).1).image fun v ↦ C.filter (G.Adj v)
  have htraceComp : ∀ P : TSB.ConnectedComponent, (traceComp P).card ≤ 4 ^ k := by
    intro P
    have h1 := Finset.mem_filter.mp (he1_mem P)
    have h2 := Finset.mem_filter.mp (he2_mem P)
    have hCS : (C : Set V) ⊆
        (lam ⁻¹' T.treeEdgeSide (e1 P).2 (e1 P).1) ∪
          (lam ⁻¹' T.treeEdgeSide (e2 P).2 (e2 P).1) := by
      intro c hc
      have hcA : lam c ∈ A := Finset.mem_image.mpr ⟨c, hc, rfl⟩
      let Pset : Set (Fin m) := {z | ∃ hz : z ∈ SB, ⟨z, hz⟩ ∈ P.supp}
      have hu1P : (e1 P).1 ∈ Pset := h1.2.1
      have hcNotP : lam c ∉ Pset := fun ⟨hSB, _⟩ ↦
        (Finset.mem_sdiff.mp hSB).2 (hAB hcA)
      obtain ⟨p, hp⟩ := hT.connected.exists_isPath (e1 P).1 (lam c)
      obtain ⟨x, y, hxP, hyNotP, hxy, hside⟩ := exists_first_exit_edge p hu1P hcNotP
      have hlam_side : lam c ∈ T.treeEdgeSide y x := hside hp
      have hxSB : x ∈ SB := hxP.choose
      have hxS : x ∈ S := (Finset.mem_sdiff.mp hxSB).1
      have hHas_yx : HasA y x := ⟨lam c, hcA, hlam_side⟩
      have hHas_xy : HasA x y := hasA_of_mem_S hxy hxS
      have hyS : y ∈ S := ((hedge_S hxy).mpr ⟨hHas_xy, hHas_yx⟩).2
      have hyB : y ∈ B := by
        by_contra hyNotB
        have hySB : y ∈ SB := Finset.mem_sdiff.mpr ⟨hyS, hyNotB⟩
        exact hyNotP ⟨hySB, P.mem_supp_of_adj_mem_supp hxP.choose_spec hxy⟩
      have hxy_bdry : (x, y) ∈ bdry P :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxSB, hyB⟩, hxP, hxy⟩
      rw [hbdry_eq P, Finset.mem_insert, Finset.mem_singleton] at hxy_bdry
      rcases hxy_bdry with hEq | hEq
      · left
        have hx : x = (e1 P).1 := congrArg Prod.fst hEq
        have hy : y = (e1 P).2 := congrArg Prod.snd hEq
        simpa only [Set.mem_preimage, ← hx, ← hy] using hlam_side
      · right
        have hx : x = (e2 P).1 := congrArg Prod.fst hEq
        have hy : y = (e2 P).2 := congrArg Prod.snd hEq
        simpa only [Set.mem_preimage, ← hx, ← hy] using hlam_side
    exact card_nbhd_traces_of_two_cuts_le G (hcut h1.2.2.symm) (hcut h2.2.2.symm) C hCS
  have hcover : openNeighborhoodTrace G C ⊆
      traceB ∪ (outPairs.biUnion traceOut) ∪ (Finset.univ.biUnion traceComp) := by
    intro X hX
    obtain ⟨v, hv⟩ := (mem_openNeighborhoodTrace G C X).mp hX
    have hXeq : X = C.filter (G.Adj v) := by
      ext u; simp only [hv, Finset.mem_filter]
    subst hXeq
    obtain ⟨p⟩ := hT.connected (lam v) r₀
    obtain ⟨x, hxS, hEq | ⟨u, huS, hux, q, hq⟩⟩ := exists_first_entry p (hAS hr₀A)
    · by_cases hxB : x ∈ B
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq ▸ hxB⟩, rfl⟩))
      · have hxSB : x ∈ SB := Finset.mem_sdiff.mpr ⟨hxS, hxB⟩
        let P : TSB.ConnectedComponent := TSB.connectedComponentMk ⟨x, hxSB⟩
        have hside_not : ∀ e ∈ bdry P, lam v ∉ T.treeEdgeSide e.2 e.1 := by
          intro e he
          have he' := Finset.mem_filter.mp he
          have huP : ⟨e.1, he'.2.1.choose⟩ ∈ P.supp := he'.2.1.choose_spec
          have hreach : TSB.Reachable ⟨x, hxSB⟩ ⟨e.1, he'.2.1.choose⟩ :=
            SimpleGraph.ConnectedComponent.eq.mp huP.symm
          obtain ⟨w⟩ := hreach
          let wT : T.Walk x e.1 :=
            w.map (SimpleGraph.Embedding.induce (G := T) (SB : Set (Fin m))).toHom
          have hbNot : e.2 ∉ wT.reverse.support := by
            intro hmem
            rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hmem
            have hSB : e.2 ∈ (SB : Set (Fin m)) := mem_of_mem_support_map_induce w hmem
            exact (Finset.mem_sdiff.mp hSB).2 (Finset.mem_product.mp he'.1).2
          have hx_in : x ∈ T.treeEdgeSide e.1 e.2 :=
            mem_treeEdgeSide_of_walk_avoiding wT.reverse hbNot
          exact Set.disjoint_left.mp (hT.disjoint_treeEdgeSide he'.2.2) (hEq ▸ hx_in)
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨P, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hside_not _ (he1_mem P), hside_not _ (he2_mem P)⟩, rfl⟩⟩)
    · by_cases hxB : x ∈ B
      · have hpOut : (u, x) ∈ outPairs :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, hxB⟩, huS, hux⟩
        have hvSide : lam v ∈ T.treeEdgeSide u x :=
          mem_treeEdgeSide_of_walk_avoiding q.reverse fun hmem ↦
            hq x (by simpa only [SimpleGraph.Walk.support_reverse, List.mem_reverse] using hmem) hxS
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨(u, x), hpOut, Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hvSide⟩, rfl⟩⟩))
      · have hxSB : x ∈ SB := Finset.mem_sdiff.mpr ⟨hxS, hxB⟩
        let P : TSB.ConnectedComponent := TSB.connectedComponentMk ⟨x, hxSB⟩
        have hside_not : ∀ e ∈ bdry P, lam v ∉ T.treeEdgeSide e.2 e.1 := by
          intro e he
          have he' := Finset.mem_filter.mp he
          have hbB : e.2 ∈ B := (Finset.mem_product.mp he'.1).2
          have hbS : e.2 ∈ S := hBS hbB
          have hreach : TSB.Reachable ⟨x, hxSB⟩ ⟨e.1, he'.2.1.choose⟩ :=
            SimpleGraph.ConnectedComponent.eq.mp he'.2.1.choose_spec.symm
          obtain ⟨w⟩ := hreach
          let wT : T.Walk x e.1 :=
            w.map (SimpleGraph.Embedding.induce (G := T) (SB : Set (Fin m))).toHom
          let fullW : T.Walk (lam v) e.1 := q.append (SimpleGraph.Walk.cons hux wT)
          have hbNot : e.2 ∉ fullW.reverse.support := by
            intro hmem
            rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hmem
            have hmem' := (SimpleGraph.Walk.mem_support_append_iff q
              (SimpleGraph.Walk.cons hux wT)).mp hmem
            rcases hmem' with hq_mem | hw_mem
            · exact hq e.2 hq_mem hbS
            · rcases List.mem_cons.mp hw_mem with hEq_u | hw_mem'
              · exact huS (hEq_u ▸ hbS)
              · have hSB : e.2 ∈ (SB : Set (Fin m)) := mem_of_mem_support_map_induce w hw_mem'
                exact (Finset.mem_sdiff.mp hSB).2 hbB
          have hv_in : lam v ∈ T.treeEdgeSide e.1 e.2 :=
            mem_treeEdgeSide_of_walk_avoiding fullW.reverse hbNot
          exact Set.disjoint_left.mp (hT.disjoint_treeEdgeSide he'.2.2) hv_in
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨P, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hside_not _ (he1_mem P), hside_not _ (he2_mem P)⟩, rfl⟩⟩)
  have h1_le : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by norm_num)
  have h2_le : 2 ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by norm_num) k
  rw [openNeighborhoodComplexityOn_eq_card_trace]
  calc (openNeighborhoodTrace G C).card
      ≤ (traceB ∪ outPairs.biUnion traceOut ∪ Finset.univ.biUnion traceComp).card :=
        Finset.card_le_card hcover
    _ ≤ traceB.card + (outPairs.biUnion traceOut).card + (Finset.univ.biUnion traceComp).card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    _ ≤ B.card + (∑ p ∈ outPairs, (traceOut p).card) +
          ∑ P : TSB.ConnectedComponent, (traceComp P).card :=
        Nat.add_le_add (Nat.add_le_add htraceB Finset.card_biUnion_le) Finset.card_biUnion_le
    _ ≤ B.card + outPairs.card * 2 ^ k + Fintype.card TSB.ConnectedComponent * 4 ^ k := by
        refine Nat.add_le_add (Nat.add_le_add le_rfl ?_) ?_
        · calc ∑ p ∈ outPairs, (traceOut p).card
              ≤ ∑ _p ∈ outPairs, 2 ^ k := Finset.sum_le_sum htraceOut
            _ = outPairs.card * 2 ^ k := by simp
        · calc ∑ P : TSB.ConnectedComponent, (traceComp P).card
              ≤ ∑ _P : TSB.ConnectedComponent, 4 ^ k := Finset.sum_le_sum fun P _ ↦ htraceComp P
            _ = Fintype.card TSB.ConnectedComponent * 4 ^ k := by simp
    _ ≤ B.card * 4 ^ k + (3 * B.card) * 4 ^ k + (3 * B.card) * 4 ^ k := by
        refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
        · exact Nat.le_mul_of_pos_right _ (by omega)
        · exact Nat.mul_le_mul houtPairs_card h2_le
        · exact Nat.mul_le_mul_right _ hcomp_card
    _ = 7 * 4 ^ k * B.card := by ring
    _ ≤ 7 * 4 ^ k * (3 * A.card) := Nat.mul_le_mul_left _ hB_card
    _ = 21 * 4 ^ k * C.card := by rw [hA_card]; ring

/-- **Unconditional linear neighborhood complexity for bounded rank-width**:
every finite simple graph `G` with rank-width at most `k` (`SimpleGraph.HasRankwidthLe G k`) has
linear neighborhood complexity `η_G(m) ≤ 21 * 4 ^ k * m`. -/
theorem hasLinearNeighborhoodComplexity_of_hasRankwidthLe {V : Type u} [Fintype V]
    (G : SimpleGraph V) {k : ℕ} (hrw : G.HasRankwidthLe k) :
    HasLinearNeighborhoodComplexity G (21 * (4 : ℝ) ^ k) := by
  classical
  rw [hasLinearNeighborhoodComplexity_iff]
  intro m hm hmn
  have hnat : openNeighborhoodComplexity G m ≤ 21 * 4 ^ k * m := by
    rw [openNeighborhoodComplexity_le_iff]
    intro C hCm
    have hC1 : 1 ≤ C.card := by omega
    rcases hrw with hsub | ⟨mT, T, lam, hL, hcut⟩
    · have hV1 : Fintype.card V ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
      have htr : openNeighborhoodComplexityOn G C ≤ 1 := by
        rw [openNeighborhoodComplexityOn_eq_card_trace]
        have hsub_tr : openNeighborhoodTrace G C ⊆
            Finset.univ.image fun v : V ↦ C.filter (G.Adj v) := fun X hX ↦ by
          obtain ⟨v, hv⟩ := (mem_openNeighborhoodTrace G C X).mp hX
          refine Finset.mem_image.mpr ⟨v, Finset.mem_univ _, ?_⟩
          ext u; simp only [hv, Finset.mem_filter]
        exact (Finset.card_le_card hsub_tr).trans (Finset.card_image_le.trans (by
          simpa only [Finset.card_univ] using hV1))
      have hpow : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by norm_num)
      nlinarith
    · have hbound := openNeighborhoodComplexityOn_le_of_rankLayout G hL hcut C hC1
      rwa [hCm] at hbound
  exact_mod_cast hnat

/-- **Section 3.3 / Corollary `cor:width` (bounded rank-width, unconditional)**:
for every `k : ℕ`, there exists `C > 0` such that every `n`-vertex graph (`n ≥ 2`) of rank-width
at most `k` admits a biclique decomposition of size at most `C * n * (log n)^2`. -/
theorem exists_bicliqueDecomp_of_hasRankwidthLe (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      2 ≤ Fintype.card V → G.HasRankwidthLe k →
      ∃ ℬ : List (Biclique G), IsBicliqueDecomposition ℬ ∧
        (bicliqueCoverSize ℬ : ℝ) ≤
          C * (Fintype.card V : ℝ) * (Real.log (Fintype.card V : ℝ)) ^ 2 := by
  have hc : (0 : ℝ) < 21 * (4 : ℝ) ^ k := by positivity
  obtain ⟨C, hCpos, hC⟩ := exists_bicliqueDecomp_of_linearNeighborhoodComplexity hc
  refine ⟨C, hCpos, fun G hn hrw ↦ ?_⟩
  obtain ⟨ℬ, hB, _, hsz⟩ := hC G hn (hasLinearNeighborhoodComplexity_of_hasRankwidthLe G hrw)
  exact ⟨ℬ, hB, hsz⟩

end

end Papers.arxiv_2606_09785
