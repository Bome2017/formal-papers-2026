module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Bašić, "Trees with maximum
   $\sigma$-irregularity under a prescribed maximum degree 6", arXiv:2602.01262,
   https://arxiv.org/abs/2602.01262. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_01262.CoreTrees
public import Papers.arxiv_2602_01262.Exclusions

import PaperLib.Combinatorics.Caterpillar.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Subsection 4.2 Counterexamples and Empty-Index Cases

Constructive counterexamples and empty-index theorems for the unamended converse statements of
Lemmas 4.7–4.13 (`\label{lem:TT1opt-delta6}`–`\label{lem:TT3iiopt-delta6}`) in Subsection 4.2 of
Milan Bašić, *Trees with maximum $\sigma$-irregularity under a
prescribed maximum degree 6* (`arXiv:2602.01262`), proved under standard Lean axioms.

## Main declarations

* `lem_TT1_converse_counterexample` ($k = 4, n = 25$): $P(T) = 0$ tree not isomorphic to
  `tt1Opt 4`.
* `lem_TT6_k1_empty` ($k = 1, n = 12$) and `lem_TT6_converse_counterexample` ($k = 3, n = 24$).
* `lem_TT5_k2_empty` ($k = 2, n = 17$) and `lem_TT5_converse_counterexample` ($k = 4, n = 29$).
* `lem_TT2_converse_counterexample` ($k = 4, n = 26$).
* `lem_TT4_converse_counterexample` ($k = 5, n = 34$).
* `lem_TT3i_converse_counterexample` ($k = 6, n = 39$).
* `lem_TT3ii_k2_empty` ($k = 2, n = 15$) and `lem_TT3ii_converse_counterexample`
  ($k = 5, n = 33$).
-/

public section

open scoped Finset Papers.arxiv_2602_01262
open SimpleGraph

namespace Papers.arxiv_2602_01262

/-! ### 1. Leaf-Neighbor Invariant Across Minimizing Families -/

section LeafNeighborInvariant

private lemma ncard_leafNeighbors_eq_card_filter {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    (G.leafNeighbors v).ncard = #((G.neighborFinset v).filter fun w ↦ G.degree w = 1) := by
  classical
  have hset : G.leafNeighbors v =
      ↑((G.neighborFinset v).filter fun w ↦ G.degree w = 1) := by
    ext w
    simp only [SimpleGraph.mem_leafNeighbors_iff, Finset.mem_coe, Finset.mem_filter,
      mem_neighborFinset, SimpleGraph.isLeaf_iff_degree_eq_one]
  rw [hset, Set.ncard_coe_finset]

private lemma ncard_leafNeighbors_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) : (G.leafNeighbors v).ncard = (H.leafNeighbors (e v)).ncard := by
  rw [← e.image_leafNeighbors v, Set.ncard_image_of_injective _ e.injective]

private lemma iso_minLeafNb_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (d : ℕ) :
    (∀ v : V, G.degree v = 6 → d ≤ (G.leafNeighbors v).ncard) ↔
      (∀ w : W, H.degree w = 6 → d ≤ (H.leafNeighbors w).ncard) := by
  refine ⟨fun hG w hw ↦ ?_, fun hH v hv ↦ ?_⟩
  · rw [← e.apply_symm_apply w, ← ncard_leafNeighbors_eq e (e.symm w)]
    exact hG (e.symm w) ((e.symm.degree_eq w).trans hw)
  · rw [ncard_leafNeighbors_eq e v]
    exact hH (e v) ((e.degree_eq v).trans hv)

private lemma tt1Opt_deg_six_odd {k : ℕ} (hk : 1 ≤ k) {z : Tt1Vert k}
    (hz : (tt1Opt k).degree z = 6) :
    ∃ v : Fin (2 * k + 1), z = Sum.inl v ∧ v.1 % 2 = 1 := by
  rcases z with v | p
  · rw [degree_tt1Opt_inl hk v] at hz
    refine ⟨v, rfl, ?_⟩
    by_contra hmod
    split_ifs at hz <;> omega
  · rw [degree_tt1Opt_inr] at hz; omega

private lemma tt1Opt_four_pendant_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (f : Tt1Vert k → V) (hf : Function.Injective f)
    {z : Tt1Vert k} (hz : (tt1Opt k).degree z = 6)
    (hadj : ∀ p : Σ w : Fin (2 * k + 1), Fin (tt1PendantCount k w),
      (tt1Opt k).Adj z (Sum.inr p) → G.Adj (f z) (f (Sum.inr p)))
    (hdeg : ∀ p : Σ w : Fin (2 * k + 1), Fin (tt1PendantCount k w),
      G.degree (f (Sum.inr p)) = 1) :
    4 ≤ (G.leafNeighbors (f z)).ncard := by
  obtain ⟨v, rfl, hv1⟩ := tt1Opt_deg_six_odd hk hz
  have hcnt : tt1PendantCount k v = 4 := by simp [hv1]
  let g : Fin 4 → V := fun j ↦ f (Sum.inr ⟨v, j.cast hcnt.symm⟩)
  have hginj : Function.Injective g := by
    intro a b hab
    have h1 := Sum.inr.inj (hf hab)
    have h2 : a.cast hcnt.symm = b.cast hcnt.symm := eq_of_heq (Sigma.ext_iff.mp h1).2
    exact Fin.ext (by simpa [Fin.ext_iff] using h2)
  rw [ncard_leafNeighbors_eq_card_filter, ← Finset.card_fin 4]
  refine Finset.card_le_card_of_injOn g (fun j _ ↦ ?_) (fun a _ b _ h ↦ hginj h)
  simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_neighborFinset]
  refine ⟨hadj ⟨v, j.cast hcnt.symm⟩ ?_, hdeg ⟨v, j.cast hcnt.symm⟩⟩
  rw [tt1Opt_def, attachPendants_adj_inl_inr]

private theorem minLeafNb_tt1Opt {k : ℕ} (hk : 1 ≤ k) :
    ∀ z : Tt1Vert k, (tt1Opt k).degree z = 6 → 4 ≤ ((tt1Opt k).leafNeighbors z).ncard :=
  fun _ hz ↦ tt1Opt_four_pendant_le hk id Function.injective_id hz (fun _ h ↦ h)
    (fun p ↦ degree_tt1Opt_inr k p)

private theorem minLeafNb_subdivideEdge_tt1Opt {k i : ℕ} (hk : 1 ≤ k)
    (hi : 1 ≤ i ∧ i + 1 ≤ 2 * k + 1) :
    ∀ v, ((tt1Opt k).subdivideEdge
        s(tt1PathVert k i ⟨hi.1, by omega⟩, tt1PathVert k (i + 1) ⟨by omega, hi.2⟩)).degree v =
      6 → 4 ≤ (((tt1Opt k).subdivideEdge
        s(tt1PathVert k i ⟨hi.1, by omega⟩,
          tt1PathVert k (i + 1) ⟨by omega, hi.2⟩)).leafNeighbors v).ncard := by
  let u := tt1PathVert k i ⟨hi.1, by omega⟩
  let v := tt1PathVert k (i + 1) ⟨by omega, hi.2⟩
  have hadj : (tt1Opt k).Adj u v := adj_tt1Opt_tt1PathVert hi
  rintro (z | ⟨⟩) hz
  · rw [degree_subdivideEdge_inl hadj] at hz
    refine tt1Opt_four_pendant_le hk Sum.inl Sum.inl_injective hz (fun p hp ↦ ?_) (fun p ↦ ?_)
    · rw [SimpleGraph.subdivideEdge_adj_inl_inl]
      refine ⟨hp, ?_⟩
      simp only [tt1PathVert_def, ne_eq, Sym2.eq_iff, reduceCtorEq,
        and_false, or_self, not_false_eq_true]
    · rw [degree_subdivideEdge_inl hadj, degree_tt1Opt_inr]
  · rw [degree_subdivideEdge_inr hadj] at hz; omega

private theorem minLeafNb_subdivideAndAttachFour_tt1Opt {k i : ℕ} (hk : 1 ≤ k)
    (hi : 1 ≤ i ∧ i + 1 ≤ 2 * k + 1) :
    ∀ v, (subdivideAndAttachFour (tt1Opt k)
        (tt1PathVert k i ⟨hi.1, by omega⟩) (tt1PathVert k (i + 1) ⟨by omega, hi.2⟩)).degree v =
      6 → 4 ≤ ((subdivideAndAttachFour (tt1Opt k)
        (tt1PathVert k i ⟨hi.1, by omega⟩)
          (tt1PathVert k (i + 1) ⟨by omega, hi.2⟩)).leafNeighbors v).ncard := by
  let u := tt1PathVert k i ⟨hi.1, by omega⟩
  let v := tt1PathVert k (i + 1) ⟨by omega, hi.2⟩
  have hadj : (tt1Opt k).Adj u v := adj_tt1Opt_tt1PathVert hi
  rintro ((z | val) | p) hz
  · rw [degree_subdivideAndAttachFour_inl_inl hadj] at hz
    refine tt1Opt_four_pendant_le hk (fun x ↦ Sum.inl (Sum.inl x))
      (Sum.inl_injective.comp Sum.inl_injective) hz (fun p hp ↦ ?_) (fun p ↦ ?_)
    · rw [subdivideAndAttachFour_adj_inl_inl, SimpleGraph.subdivideEdge_adj_inl_inl]
      refine ⟨hp, ?_⟩
      simp only [tt1PathVert_def, ne_eq, Sym2.eq_iff, reduceCtorEq,
        and_false, or_self, not_false_eq_true]
    · rw [degree_subdivideAndAttachFour_inl_inl hadj, degree_tt1Opt_inr]
  · cases val
    rw [ncard_leafNeighbors_eq_card_filter]
    refine (Finset.card_fin 4).symm.trans_le (Finset.card_le_card_of_injOn
      (fun m : Fin 4 ↦ Sum.inr ⟨Sum.inr (), m⟩) (fun m _ ↦ ?_)
      fun _ _ _ _ h ↦ by injection Sum.inr.inj h)
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_neighborFinset,
      subdivideAndAttachFour_adj_inl_inr, degree_subdivideAndAttachFour_inr, and_self]
  · rw [degree_subdivideAndAttachFour_inr] at hz; omega

private theorem minLeafNb_subdivideAndAttachFour {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (hadj : G.Adj u v)
    {d : ℕ} (hd : d ≤ 5) (hG : ∀ x : V, G.degree x = 6 → d ≤ (G.leafNeighbors x).ncard) :
    ∀ x, (subdivideAndAttachFour G u v).degree x = 6 →
      d - 1 ≤ ((subdivideAndAttachFour G u v).leafNeighbors x).ncard := by
  rintro ((x | val) | p) hdeg
  · rw [degree_subdivideAndAttachFour_inl_inl hadj x] at hdeg
    let S := (G.neighborFinset x).filter fun w ↦ G.degree w = 1
    have hdx : d ≤ #S := by
      have := hG x hdeg
      rwa [ncard_leafNeighbors_eq_card_filter] at this
    let bad : V := if x = u then v else u
    have hcard : d - 1 ≤ #(S.erase bad) := by
      have hpred := Finset.pred_card_le_card_erase (s := S) (a := bad)
      omega
    rw [ncard_leafNeighbors_eq_card_filter]
    refine hcard.trans (Finset.card_le_card_of_injOn (fun w ↦ Sum.inl (Sum.inl w))
      (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ Sum.inl.inj (Sum.inl.inj h)))
    simp only [Finset.coe_erase, Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_coe, S,
      Finset.mem_filter, mem_neighborFinset] at hw
    obtain ⟨⟨hadjxw, hdegw⟩, hne⟩ := hw
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_neighborFinset,
      subdivideAndAttachFour_adj_inl_inl, SimpleGraph.subdivideEdge_adj_inl_inl,
      degree_subdivideAndAttachFour_inl_inl hadj w]
    refine ⟨⟨hadjxw, ?_⟩, hdegw⟩
    intro heq
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne (by simp [bad])
    · exact hne (by simp [bad, hadj.ne.symm])
  · cases val
    refine (by omega : d - 1 ≤ 4).trans ?_
    rw [ncard_leafNeighbors_eq_card_filter]
    refine (Finset.card_fin 4).symm.trans_le (Finset.card_le_card_of_injOn
      (fun m : Fin 4 ↦ Sum.inr ⟨Sum.inr (), m⟩) (fun m _ ↦ ?_)
      fun _ _ _ _ h ↦ by injection Sum.inr.inj h)
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_neighborFinset,
      subdivideAndAttachFour_adj_inl_inr, degree_subdivideAndAttachFour_inr, and_self]
  · rw [degree_subdivideAndAttachFour_inr] at hdeg; omega

private theorem minLeafNb_tt3iiGraph {k i j : ℕ} (h : 3 ≤ i ∧ i < j ∧ j ≤ 2 * k - 1)
    (hi : Odd i) (hj : Odd j) :
    ∀ v, (tt3iiGraph k i j h).degree v = 6 → 4 ≤ ((tt3iiGraph k i j h).leafNeighbors v).ncard := by
  have hk : 1 ≤ k := by omega
  rintro (z | (_ | _)) hz
  · rw [degree_tt3iiGraph_inl h hi hj z] at hz
    refine tt1Opt_four_pendant_le hk Sum.inl Sum.inl_injective hz (fun p hp ↦ ?_) (fun p ↦ ?_)
    · rw [tt3iiGraph_adj]
      refine ⟨hp, ?_, ?_⟩ <;>
        simp only [tt1PathVert_def, ne_eq, Sym2.eq_iff, reduceCtorEq,
          and_false, or_self, not_false_eq_true]
    · rw [degree_tt3iiGraph_inl h hi hj, degree_tt1Opt_inr]
  · rw [degree_tt3iiGraph_inr_false] at hz; omega
  · rw [degree_tt3iiGraph_inr_true] at hz; omega

private theorem minLeafNb_inTT6OptExt {V : Type*} [Fintype V] {k : ℕ} (hk : 1 ≤ k)
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : InTT6OptExt k T) :
    ∀ v : V, T.degree v = 6 → 4 ≤ (T.leafNeighbors v).ncard := by
  rw [inTT6OptExt_def] at hT
  rcases hT with ⟨i, hi, _, ⟨e⟩⟩
  exact (iso_minLeafNb_iff e 4).mpr
    (minLeafNb_subdivideAndAttachFour_tt1Opt hk ⟨hi.1, by omega⟩)

private theorem minLeafNb_inTT6Opt {V : Type*} [Fintype V] {k : ℕ} (hk : 1 ≤ k)
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : InTT6Opt k T) :
    ∀ v : V, T.degree v = 6 → 4 ≤ (T.leafNeighbors v).ncard :=
  minLeafNb_inTT6OptExt hk hT.to_inTT6OptExt

private theorem minLeafNb_inTT5Opt {V : Type*} [Fintype V] {k : ℕ} (hk : 2 ≤ k)
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : InTT5Opt k T) :
    ∀ v : V, T.degree v = 6 → 3 ≤ (T.leafNeighbors v).ncard := by
  rw [inTT5Opt_def] at hT
  rcases hT with ⟨T₆, _, u, v, h6, hadj, ⟨e⟩⟩
  exact (iso_minLeafNb_iff e 3).mpr
    (minLeafNb_subdivideAndAttachFour hadj (by omega) (minLeafNb_inTT6Opt (by omega) h6))

private theorem minLeafNb_inTT4Opt {V : Type*} [Fintype V] {k : ℕ} (hk : 3 ≤ k)
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : InTT4Opt k T) :
    ∀ v : V, T.degree v = 6 → 2 ≤ (T.leafNeighbors v).ncard := by
  rw [inTT4Opt_def] at hT
  rcases hT with ⟨T₅, _, u, v, h5, hadj, ⟨e⟩⟩
  exact (iso_minLeafNb_iff e 2).mpr
    (minLeafNb_subdivideAndAttachFour hadj (by omega) (minLeafNb_inTT5Opt (by omega) h5))

private theorem minLeafNb_inTT3iOpt {V : Type*} [Fintype V] {k : ℕ} (hk : 4 ≤ k)
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : InTT3iOpt k T) :
    ∀ v : V, T.degree v = 6 → 1 ≤ (T.leafNeighbors v).ncard := by
  rw [inTT3iOpt_def] at hT
  rcases hT with ⟨T₄, _, u, v, h4, hadj, ⟨e⟩⟩
  exact (iso_minLeafNb_iff e 1).mpr
    (minLeafNb_subdivideAndAttachFour hadj (by omega) (minLeafNb_inTT4Opt (by omega) h4))

private theorem minLeafNb_inTT2Opt {V : Type*} [Fintype V] {k : ℕ} (hk : 1 ≤ k)
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : InTT2Opt k T) :
    ∀ v : V, T.degree v = 6 → 4 ≤ (T.leafNeighbors v).ncard := by
  rw [inTT2Opt_def] at hT
  rcases hT with ⟨i, hi, _, ⟨e⟩⟩
  exact (iso_minLeafNb_iff e 4).mpr
    (minLeafNb_subdivideEdge_tt1Opt hk ⟨by omega, by omega⟩)

private theorem minLeafNb_inTT3iiOpt {V : Type*} [Fintype V] {k : ℕ}
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : InTT3iiOpt k T) :
    ∀ v : V, T.degree v = 6 → 4 ≤ (T.leafNeighbors v).ncard := by
  rw [inTT3iiOpt_def] at hT
  rcases hT with ⟨i, j, hij, hi, hj, ⟨e⟩⟩
  exact (iso_minLeafNb_iff e 4).mpr (minLeafNb_tt3iiGraph hij hi hj)

end LeafNeighborInvariant

/-! ### 2. Generic Parent-Tree Machinery on `Fin n` -/

section ParentTrees

private def parentGraph (n : ℕ) (p : ℕ → ℕ)
    (hp : ∀ k, 1 ≤ k → k < n → p k < k) : SimpleGraph (Fin n) where
  Adj u v := (1 ≤ v.1 ∧ u.1 = p v.1) ∨ (1 ≤ u.1 ∧ v.1 = p u.1)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun v h ↦ by
    have hv := v.2
    rcases h with ⟨h1, heq⟩ | ⟨h1, heq⟩ <;> have := hp v.1 h1 hv <;> omega⟩

private instance instDecidableRelParentGraph (n : ℕ) (p : ℕ → ℕ)
    (hp : ∀ k, 1 ≤ k → k < n → p k < k) : DecidableRel (parentGraph n p hp).Adj :=
  fun u v ↦ by unfold parentGraph; dsimp only; infer_instance

private theorem isTree_parentGraph {n : ℕ} (hn : 1 ≤ n) (p : ℕ → ℕ)
    (hp : ∀ k, 1 ≤ k → k < n → p k < k) : (parentGraph n p hp).IsTree := by
  let G := parentGraph n p hp
  have hconn : G.Connected := by
    have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    refine Connected.mk fun u v ↦ ?_
    suffices h0 : ∀ k (hk : k < n), G.Reachable ⟨0, hn⟩ ⟨k, hk⟩ from
      (h0 u.1 u.2).symm.trans (h0 v.1 v.2)
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      by_cases hk0 : k = 0
      · subst hk0; exact Reachable.refl _
      · have hlt := hp k (Nat.one_le_iff_ne_zero.mpr hk0) hk
        exact (ih (p k) hlt (hlt.trans hk)).trans
          (Adj.reachable (Or.inl ⟨by dsimp only; omega, rfl⟩))
  have hacyc : G.IsAcyclic := by
    refine SimpleGraph.isAcyclic_of_forall_adj_le_eq (fun x : Fin n ↦ x.1) ?_
    intro v u w huv hvw huv_le hvw_le
    have hpar : ∀ y : Fin n, G.Adj v y → y.1 ≤ v.1 → y.1 = p v.1 := by
      intro y hvy hyv
      rcases hvy with ⟨hy1, hvy'⟩ | ⟨hv1, hvy'⟩
      · have := hp y.1 hy1 y.2; omega
      · exact hvy'
    exact Fin.ext ((hpar u huv huv_le).trans (hpar w hvw hvw_le).symm)
  exact ⟨hconn, hacyc⟩

private def parentEdge (n : ℕ) (p : ℕ → ℕ) (hp : ∀ k, 1 ≤ k → k < n → p k < k)
    (k : Fin (n - 1)) : Sym2 (Fin n) :=
  s(⟨k.1 + 1, by omega⟩, ⟨p (k.1 + 1), by have := hp (k.1 + 1) (by omega) (by omega); omega⟩)

private lemma parentEdge_mem_edgeFinset {n : ℕ} {p : ℕ → ℕ}
    {hp : ∀ k, 1 ≤ k → k < n → p k < k} (k : Fin (n - 1)) :
    parentEdge n p hp k ∈ (parentGraph n p hp).edgeFinset := by
  rw [mem_edgeFinset]
  exact Or.inr ⟨by dsimp only; omega, rfl⟩

private lemma parentEdge_inj {n : ℕ} {p : ℕ → ℕ} {hp : ∀ k, 1 ≤ k → k < n → p k < k} :
    Function.Injective (parentEdge n p hp) := by
  intro k₁ k₂ h
  simp only [parentEdge, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk,
    Fin.ext_iff] at h
  have h1 := hp (k₁.1 + 1) (by omega) (by omega)
  have h2 := hp (k₂.1 + 1) (by omega) (by omega)
  rcases h with ⟨hc, _⟩ | ⟨h12, h21⟩
  · exact Fin.ext (by omega)
  · omega

private lemma exists_parentEdge_of_mem_edgeFinset {n : ℕ} {p : ℕ → ℕ}
    {hp : ∀ k, 1 ≤ k → k < n → p k < k} {e : Sym2 (Fin n)}
    (he : e ∈ (parentGraph n p hp).edgeFinset) :
    ∃ k : Fin (n - 1), parentEdge n p hp k = e := by
  rw [mem_edgeFinset] at he
  induction e using Sym2.ind with | _ u v =>
    have hu_lt := u.2; have hv_lt := v.2
    rcases he with ⟨hv1, huv⟩ | ⟨hu1, hvu⟩
    · have hp_lt := hp v.1 hv1 hv_lt
      refine ⟨⟨v.1 - 1, by omega⟩, ?_⟩
      simp only [parentEdge, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk,
        Fin.ext_iff]
      right; exact ⟨by omega, by rw [Nat.sub_add_cancel hv1, huv]⟩
    · have hp_lt := hp u.1 hu1 hu_lt
      refine ⟨⟨u.1 - 1, by omega⟩, ?_⟩
      simp only [parentEdge, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk,
        Fin.ext_iff]
      left; exact ⟨by omega, by rw [Nat.sub_add_cancel hu1, hvu]⟩

private theorem sigmaIrregularity_parentGraph {n : ℕ} {p : ℕ → ℕ}
    (hp : ∀ k, 1 ≤ k → k < n → p k < k) (d : ℕ → ℕ)
    (hd : ∀ v : Fin n, (parentGraph n p hp).degree v = d v.1) :
    (parentGraph n p hp).sigmaIrregularity =
      ((∑ k : Fin (n - 1), ((d (k.1 + 1) : ℤ) - (d (p (k.1 + 1)) : ℤ)).natAbs ^ 2 : ℕ) :
        ℝ) := by
  rw [sigmaIrregularity_eq_natCast]
  congr 1; symm
  refine Finset.sum_bij (fun k _ ↦ parentEdge n p hp k)
    (fun k _ ↦ parentEdge_mem_edgeFinset k)
    (fun k₁ _ k₂ _ h ↦ parentEdge_inj h)
    (fun e he ↦ let ⟨k, hk⟩ := exists_parentEdge_of_mem_edgeFinset he; ⟨k, Finset.mem_univ k, hk⟩)
    (fun k _ ↦ ?_)
  dsimp only [parentEdge]
  rw [Sym2.lift_mk]; dsimp only; rw [hd, hd]

private theorem edgeDegreeCount_parentGraph {n : ℕ} {p : ℕ → ℕ}
    (hp : ∀ k, 1 ≤ k → k < n → p k < k) (d : ℕ → ℕ)
    (hd : ∀ v : Fin n, (parentGraph n p hp).degree v = d v.1) (a b : ℕ) :
    (parentGraph n p hp).edgeDegreeCount a b =
      #(Finset.univ.filter fun k : Fin (n - 1) ↦
        s(d (k.1 + 1), d (p (k.1 + 1))) = s(a, b)) := by
  rw [SimpleGraph.edgeDegreeCount_def]
  symm
  refine Finset.card_bij (fun k _ ↦ parentEdge n p hp k)
    (fun k hk ↦ ?_) (fun k₁ _ k₂ _ h ↦ parentEdge_inj h) (fun e he ↦ ?_)
  · rw [Finset.mem_filter] at hk ⊢
    refine ⟨parentEdge_mem_edgeFinset k, ?_⟩
    change s((parentGraph n p hp).degree ⟨k.1 + 1, _⟩,
      (parentGraph n p hp).degree ⟨p (k.1 + 1), _⟩) = s(a, b)
    rw [hd, hd]
    exact hk.2
  · rw [Finset.mem_filter] at he
    obtain ⟨k, rfl⟩ := exists_parentEdge_of_mem_edgeFinset he.1
    refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩, rfl⟩
    have hm := he.2
    change s((parentGraph n p hp).degree ⟨k.1 + 1, _⟩,
      (parentGraph n p hp).degree ⟨p (k.1 + 1), _⟩) = s(a, b) at hm
    rwa [hd, hd] at hm

private theorem degreeCount_parentGraph {n : ℕ} {p : ℕ → ℕ}
    (hp : ∀ k, 1 ≤ k → k < n → p k < k) (d : ℕ → ℕ)
    (hd : ∀ v : Fin n, (parentGraph n p hp).degree v = d v.1) (a : ℕ) :
    (parentGraph n p hp).degreeCount a =
      #(Finset.univ.filter fun v : Fin n ↦ d v.1 = a) := by
  rw [SimpleGraph.degreeCount_def]
  congr 1; ext v; simp [hd v]

private theorem isMaxDegSixTree_parentGraph {n : ℕ} (hn : 1 ≤ n) {p : ℕ → ℕ}
    (hp : ∀ k, 1 ≤ k → k < n → p k < k) (d : ℕ → ℕ)
    (hd : ∀ v : Fin n, (parentGraph n p hp).degree v = d v.1)
    (hle : ∀ k, k < n → d k ≤ 6) (hd0 : d 0 = 6) :
    IsMaxDegSixTree (parentGraph n p hp) :=
  isMaxDegSixTree_mk (isTree_parentGraph hn p hp)
    (fun v ↦ by rw [hd v]; exact hle v.1 v.2)
    ⟨⟨0, hn⟩, by rw [hd ⟨0, hn⟩]; exact hd0⟩

private theorem penalty_parentGraph {n : ℕ} {p : ℕ → ℕ}
    {hp : ∀ k, 1 ≤ k → k < n → p k < k} (hT : IsMaxDegSixTree (parentGraph n p hp))
    {s : ℕ} (hs : (parentGraph n p hp).sigmaIrregularity = (s : ℝ)) {c : ℚ}
    (hc : (s : ℚ) = baseConst n - c) :
    penalty (parentGraph n p hp) = c := by
  have hdec := hT.cast_sigmaIrregularity_eq_baseConst_sub_penalty
  rw [hs, Fintype.card_fin] at hdec
  have hq : (s : ℚ) = baseConst n - penalty (parentGraph n p hp) := by exact_mod_cast hdec
  linarith

private theorem not_minLeafNb_zero {n : ℕ} (hn : 1 ≤ n) {p : ℕ → ℕ}
    (hp : ∀ k, 1 ≤ k → k < n → p k < k) (d : ℕ → ℕ)
    (hd : ∀ v : Fin n, (parentGraph n p hp).degree v = d v.1)
    (hd0 : d 0 = 6) {req : ℕ}
    (hlt : #(Finset.univ.filter fun u : Fin n ↦ 1 ≤ u.1 ∧ p u.1 = 0 ∧ d u.1 = 1) < req) :
    ¬ (∀ v : Fin n, (parentGraph n p hp).degree v = 6 →
      req ≤ ((parentGraph n p hp).leafNeighbors v).ncard) := by
  intro hmin
  have h := hmin ⟨0, hn⟩ (by rw [hd ⟨0, hn⟩]; exact hd0)
  have hcnt : ((parentGraph n p hp).leafNeighbors ⟨0, hn⟩).ncard =
      #(Finset.univ.filter fun u : Fin n ↦ 1 ≤ u.1 ∧ p u.1 = 0 ∧ d u.1 = 1) := by
    rw [ncard_leafNeighbors_eq_card_filter]; congr 1; ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_neighborFinset, hd u]
    change ((1 ≤ u.1 ∧ 0 = p u.1) ∨ (1 ≤ 0 ∧ u.1 = p 0)) ∧ d u.1 = 1 ↔ _
    constructor
    · rintro ⟨⟨hu1, hp0⟩ | ⟨h0, _⟩, hdu⟩
      · exact ⟨hu1, hp0.symm, hdu⟩
      · omega
    · rintro ⟨hu1, hp0, hdu⟩
      exact ⟨Or.inl ⟨hu1, hp0.symm⟩, hdu⟩
  omega

end ParentTrees

/-! ### 3. Concrete Counterexamples and Empty-Index Theorems -/

section Counterexamples

private def parentTT1 (k : ℕ) : ℕ :=
  if k ≤ 6 then 0 else if k ≤ 9 then k - 3 else 7 + (k - 10) / 5

private lemma parentTT1_lt (k : ℕ) (h1 : 1 ≤ k) (h2 : k < 25) : parentTT1 k < k := by
  unfold parentTT1; split_ifs <;> omega

private def degTT1 (k : ℕ) : ℕ :=
  if k = 0 ∨ (7 ≤ k ∧ k ≤ 9) then 6 else if 4 ≤ k ∧ k ≤ 6 then 2 else 1

private theorem lem_TT1_deg :
    ∀ v : Fin 25, (parentGraph 25 parentTT1 parentTT1_lt).degree v = degTT1 v.1 := by
  decide

/-- Counterexample for Lemma 4.7 at $k = 4, n = 25$: there exists
$T \in \mathcal{T}_{25}^{(6)}$ with $P(T) = 0$ and $T \not\cong TT^1_{\mathrm{opt}}(4)$. -/
theorem lem_TT1_converse_counterexample :
    ∃ (T : SimpleGraph (Fin 25)) (_ : DecidableRel T.Adj),
      IsMaxDegSixTree T ∧ penalty T = 0 ∧ ¬ Nonempty (T ≃g tt1Opt 4) := by
  let G := parentGraph 25 parentTT1 parentTT1_lt
  have hT := isMaxDegSixTree_parentGraph (by omega) parentTT1_lt degTT1 lem_TT1_deg
    (by decide) (by decide)
  have hsig : G.sigmaIrregularity = ((546 : ℕ) : ℝ) := by
    rw [sigmaIrregularity_parentGraph parentTT1_lt degTT1 lem_TT1_deg]
    exact congrArg Nat.cast (by decide)
  have hpen : penalty G = 0 :=
    penalty_parentGraph hT hsig (by rw [baseConst_def]; norm_num)
  have hnmin : ¬ (∀ v : Fin 25, G.degree v = 6 → 4 ≤ (G.leafNeighbors v).ncard) :=
    not_minLeafNb_zero (by omega) parentTT1_lt degTT1 lem_TT1_deg (by decide) (by decide)
  refine ⟨G, inferInstance, hT, hpen, ?_⟩
  rintro ⟨e⟩
  exact hnmin ((iso_minLeafNb_iff e 4).mpr (minLeafNb_tt1Opt (k := 4) (by omega)))

/-- Empty-index boundary for Lemma 4.8 at $k = 1, n = 12$:
`InTT6Opt 1` is empty, while a tree in $\mathcal{T}_{12}^{(6)}$ with $P(T) = 10$ exists. -/
theorem lem_TT6_k1_empty :
    (¬ ∃ (T : SimpleGraph (Fin 12)), InTT6Opt 1 T) ∧
      (∃ (T : SimpleGraph (Fin 12)) (_ : DecidableRel T.Adj),
        IsMaxDegSixTree T ∧ penalty T = 10) :=
  ⟨by rintro ⟨T, h⟩; rw [inTT6Opt_def] at h; rcases h with ⟨i, hi, _, _⟩; omega,
    exists_tree_penalty_ten (n := 12) (by omega) (by omega)⟩

private def parentSpider (a k : ℕ) : ℕ :=
  if k ≤ 6 then 0 else if k ≤ 8 then k - 2 - a else (7 - a) + (k - 9) / 5

private lemma parentSpider_lt (a : ℕ) (ha1 : 1 ≤ a) (ha4 : a ≤ 4) (k : ℕ) (h1 : 1 ≤ k)
    (h2 : k < 19 + 5 * a) : parentSpider a k < k := by
  unfold parentSpider; split_ifs <;> omega

private def degSpider (a k : ℕ) : ℕ :=
  if k = 0 ∨ (7 - a ≤ k ∧ k ≤ 8) then 6 else if 5 - a ≤ k ∧ k ≤ 6 - a then 2 else 1

private theorem lem_TT6_deg :
    ∀ v : Fin 24,
      (parentGraph 24 (parentSpider 1) (parentSpider_lt 1 (by omega) (by omega))).degree v =
        degSpider 1 v.1 := by
  decide

private theorem lem_TT5_deg :
    ∀ v : Fin 29,
      (parentGraph 29 (parentSpider 2) (parentSpider_lt 2 (by omega) (by omega))).degree v =
        degSpider 2 v.1 := by
  decide

private theorem lem_TT4_deg :
    ∀ v : Fin 34,
      (parentGraph 34 (parentSpider 3) (parentSpider_lt 3 (by omega) (by omega))).degree v =
        degSpider 3 v.1 := by
  decide

private theorem lem_TT3i_deg :
    ∀ v : Fin 39,
      (parentGraph 39 (parentSpider 4) (parentSpider_lt 4 (by omega) (by omega))).degree v =
        degSpider 4 v.1 := by
  decide

/-- Counterexample for Lemma 4.8 at $k = 3, n = 24$:
there exists $T \in \mathcal{T}_{24}^{(6)}$ with $P(T) = 10$ outside both `InTT6Opt 3` and
`InTT6OptExt 3`. -/
theorem lem_TT6_converse_counterexample :
    ∃ (T : SimpleGraph (Fin 24)) (_ : DecidableRel T.Adj),
      IsMaxDegSixTree T ∧ penalty T = 10 ∧ ¬ InTT6Opt 3 T ∧ ¬ InTT6OptExt 3 T := by
  let G := parentGraph 24 (parentSpider 1) (parentSpider_lt 1 (by omega) (by omega))
  have hT := isMaxDegSixTree_parentGraph (by omega) (parentSpider_lt 1 (by omega) (by omega))
    (degSpider 1) lem_TT6_deg (by decide) (by decide)
  have hsig : G.sigmaIrregularity = ((514 : ℕ) : ℝ) := by
    rw [sigmaIrregularity_parentGraph _ (degSpider 1) lem_TT6_deg]
    exact congrArg Nat.cast (by decide)
  have hpen : penalty G = 10 :=
    penalty_parentGraph hT hsig (by rw [baseConst_def]; norm_num)
  have hnmin : ¬ (∀ v : Fin 24, G.degree v = 6 → 4 ≤ (G.leafNeighbors v).ncard) :=
    not_minLeafNb_zero (by omega) _ (degSpider 1) lem_TT6_deg (by decide) (by decide)
  exact ⟨G, inferInstance, hT, hpen,
    fun h ↦ hnmin (minLeafNb_inTT6Opt (by omega) h),
    fun h ↦ hnmin (minLeafNb_inTT6OptExt (by omega) h)⟩

/-- Empty-index boundary for Lemma 4.9 at $k = 2, n = 17$:
`InTT5Opt 2` is empty, while a tree in $\mathcal{T}_{17}^{(6)}$ with $P(T) = 20$ exists. -/
theorem lem_TT5_k2_empty :
    (¬ ∃ (T : SimpleGraph (Fin 17)), InTT5Opt 2 T) ∧
      (∃ (T : SimpleGraph (Fin 17)) (_ : DecidableRel T.Adj),
        IsMaxDegSixTree T ∧ penalty T = 20) := by
  refine ⟨?_, exists_tree_penalty_twenty (n := 17) (by omega) (by omega)⟩
  rintro ⟨T, h⟩; rw [inTT5Opt_def] at h
  rcases h with ⟨T₆, _, u, v, h6, _, _⟩
  rw [inTT6Opt_def] at h6
  rcases h6 with ⟨i, hi, _, _⟩
  omega

/-- Counterexample for Lemma 4.9 at $k = 4, n = 29$: there
exists $T \in \mathcal{T}_{29}^{(6)}$ with $P(T) = 20$ and $\neg \mathrm{InTT5Opt}\ 4\ T$. -/
theorem lem_TT5_converse_counterexample :
    ∃ (T : SimpleGraph (Fin 29)) (_ : DecidableRel T.Adj),
      IsMaxDegSixTree T ∧ penalty T = 20 ∧ ¬ InTT5Opt 4 T := by
  let G := parentGraph 29 (parentSpider 2) (parentSpider_lt 2 (by omega) (by omega))
  have hT := isMaxDegSixTree_parentGraph (by omega) (parentSpider_lt 2 (by omega) (by omega))
    (degSpider 2) lem_TT5_deg (by decide) (by decide)
  have hsig : G.sigmaIrregularity = ((614 : ℕ) : ℝ) := by
    rw [sigmaIrregularity_parentGraph _ (degSpider 2) lem_TT5_deg]
    exact congrArg Nat.cast (by decide)
  have hpen : penalty G = 20 :=
    penalty_parentGraph hT hsig (by rw [baseConst_def]; norm_num)
  have hnmin : ¬ (∀ v : Fin 29, G.degree v = 6 → 3 ≤ (G.leafNeighbors v).ncard) :=
    not_minLeafNb_zero (by omega) _ (degSpider 2) lem_TT5_deg (by decide) (by decide)
  exact ⟨G, inferInstance, hT, hpen, fun h ↦ hnmin (minLeafNb_inTT5Opt (by omega) h)⟩

private def parentTT2 (k : ℕ) : ℕ :=
  if k ≤ 6 then 0 else if k = 7 then 6 else if k ≤ 9 then k - 4
  else if k = 10 then 7 else 8 + (k - 11) / 5

private lemma parentTT2_lt (k : ℕ) (h1 : 1 ≤ k) (h2 : k < 26) : parentTT2 k < k := by
  unfold parentTT2; split_ifs <;> omega

private def degTT2 (k : ℕ) : ℕ :=
  if k = 0 ∨ (8 ≤ k ∧ k ≤ 10) then 6 else if 4 ≤ k ∧ k ≤ 7 then 2 else 1

private theorem lem_TT2_deg :
    ∀ v : Fin 26, (parentGraph 26 parentTT2 parentTT2_lt).degree v = degTT2 v.1 := by
  decide

/-- Counterexample for Lemma 4.10 at $k = 4, n = 26$: there
exists $T \in \mathcal{T}_{26}^{(6)}$ with $P(T) = 22$ and $\neg \mathrm{InTT2Opt}\ 4\ T$. -/
theorem lem_TT2_converse_counterexample :
    ∃ (T : SimpleGraph (Fin 26)) (_ : DecidableRel T.Adj),
      IsMaxDegSixTree T ∧ penalty T = 22 ∧ ¬ InTT2Opt 4 T := by
  let G := parentGraph 26 parentTT2 parentTT2_lt
  have hT := isMaxDegSixTree_parentGraph (by omega) parentTT2_lt degTT2 lem_TT2_deg
    (by decide) (by decide)
  have hsig : G.sigmaIrregularity = ((546 : ℕ) : ℝ) := by
    rw [sigmaIrregularity_parentGraph parentTT2_lt degTT2 lem_TT2_deg]
    exact congrArg Nat.cast (by decide)
  have hpen : penalty G = 22 :=
    penalty_parentGraph hT hsig (by rw [baseConst_def]; norm_num)
  have hnmin : ¬ (∀ v : Fin 26, G.degree v = 6 → 4 ≤ (G.leafNeighbors v).ncard) :=
    not_minLeafNb_zero (by omega) parentTT2_lt degTT2 lem_TT2_deg (by decide) (by decide)
  exact ⟨G, inferInstance, hT, hpen, fun h ↦ hnmin (minLeafNb_inTT2Opt (by omega) h)⟩

/-- Counterexample for Lemma 4.11 at $k = 5, n = 34$: there
exists $T \in \mathcal{T}_{34}^{(6)}$ with $P(T) = 30$ and $\neg \mathrm{InTT4Opt}\ 5\ T$. -/
theorem lem_TT4_converse_counterexample :
    ∃ (T : SimpleGraph (Fin 34)) (_ : DecidableRel T.Adj),
      IsMaxDegSixTree T ∧ penalty T = 30 ∧ ¬ InTT4Opt 5 T := by
  let G := parentGraph 34 (parentSpider 3) (parentSpider_lt 3 (by omega) (by omega))
  have hT := isMaxDegSixTree_parentGraph (by omega) (parentSpider_lt 3 (by omega) (by omega))
    (degSpider 3) lem_TT4_deg (by decide) (by decide)
  have hsig : G.sigmaIrregularity = ((714 : ℕ) : ℝ) := by
    rw [sigmaIrregularity_parentGraph _ (degSpider 3) lem_TT4_deg]
    exact congrArg Nat.cast (by decide)
  have hpen : penalty G = 30 :=
    penalty_parentGraph hT hsig (by rw [baseConst_def]; norm_num)
  have hnmin : ¬ (∀ v : Fin 34, G.degree v = 6 → 2 ≤ (G.leafNeighbors v).ncard) :=
    not_minLeafNb_zero (by omega) _ (degSpider 3) lem_TT4_deg (by decide) (by decide)
  exact ⟨G, inferInstance, hT, hpen, fun h ↦ hnmin (minLeafNb_inTT4Opt (by omega) h)⟩

/-- Counterexample for Lemma 4.12 at $k = 6, n = 39$:
there exists $T \in \mathcal{T}_{39}^{(6)}$ with $P(T) = 40$, $n_3(T) = 0$, and
$\neg \mathrm{InTT3iOpt}\ 6\ T$. -/
theorem lem_TT3i_converse_counterexample :
    ∃ (T : SimpleGraph (Fin 39)) (_ : DecidableRel T.Adj),
      IsMaxDegSixTree T ∧ penalty T = 40 ∧ T.degreeCount 3 = 0 ∧ ¬ InTT3iOpt 6 T := by
  let G := parentGraph 39 (parentSpider 4) (parentSpider_lt 4 (by omega) (by omega))
  have hT := isMaxDegSixTree_parentGraph (by omega) (parentSpider_lt 4 (by omega) (by omega))
    (degSpider 4) lem_TT3i_deg (by decide) (by decide)
  have hsig : G.sigmaIrregularity = ((814 : ℕ) : ℝ) := by
    rw [sigmaIrregularity_parentGraph _ (degSpider 4) lem_TT3i_deg]
    exact congrArg Nat.cast (by decide)
  have hpen : penalty G = 40 :=
    penalty_parentGraph hT hsig (by rw [baseConst_def]; norm_num)
  have hn3 : G.degreeCount 3 = 0 := by
    rw [degreeCount_parentGraph _ (degSpider 4) lem_TT3i_deg]; decide
  have hnmin : ¬ (∀ v : Fin 39, G.degree v = 6 → 1 ≤ (G.leafNeighbors v).ncard) :=
    not_minLeafNb_zero (by omega) _ (degSpider 4) lem_TT3i_deg (by decide) (by decide)
  exact ⟨G, inferInstance, hT, hpen, hn3, fun h ↦ hnmin (minLeafNb_inTT3iOpt (by omega) h)⟩

/-- Empty-index boundary for Lemma 4.13 at $k = 2, n = 15$:
both `InTT3iiOpt 2` and the exceptional pattern `(E1)` are empty on $15$ vertices. -/
theorem lem_TT3ii_k2_empty :
    (¬ ∃ (T : SimpleGraph (Fin 15)), InTT3iiOpt 2 T) ∧
      (¬ ∃ (T : SimpleGraph (Fin 15)) (_ : DecidableRel T.Adj),
        IsMaxDegSixTree T ∧ IsExceptionalPatternE1 T) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨T, h⟩; rw [inTT3iiOpt_def] at h; rcases h with ⟨i, j, hij, _, _, _⟩; omega
  · rintro ⟨T, _, hT, hE⟩
    have h21 := IsExceptionalPatternE1.twentyOne_le_card hE hT
    rw [Fintype.card_fin] at h21; omega

private def parentTT3ii (k : ℕ) : ℕ :=
  if k ≤ 6 then 0 else if k ≤ 8 then 4 else if k ≤ 12 then k - 4 else 9 + (k - 13) / 5

private lemma parentTT3ii_lt (k : ℕ) (h1 : 1 ≤ k) (h2 : k < 33) : parentTT3ii k < k := by
  unfold parentTT3ii; split_ifs <;> omega

private def degTT3ii (k : ℕ) : ℕ :=
  if k = 0 ∨ (9 ≤ k ∧ k ≤ 12) then 6 else if k = 4 then 3 else if 5 ≤ k ∧ k ≤ 8 then 2 else 1

private theorem lem_TT3ii_deg :
    ∀ v : Fin 33, (parentGraph 33 parentTT3ii parentTT3ii_lt).degree v = degTT3ii v.1 := by
  decide

/-- Counterexample for Lemma 4.13 at $k = 5, n = 33$: there
exists $T \in \mathcal{T}_{33}^{(6)}$ satisfying `(E1)` and $\neg \mathrm{InTT3iiOpt}\ 5\ T$. -/
theorem lem_TT3ii_converse_counterexample :
    ∃ (T : SimpleGraph (Fin 33)) (_ : DecidableRel T.Adj),
      IsMaxDegSixTree T ∧ IsExceptionalPatternE1 T ∧ ¬ InTT3iiOpt 5 T := by
  let G := parentGraph 33 parentTT3ii parentTT3ii_lt
  have hT := isMaxDegSixTree_parentGraph (by omega) parentTT3ii_lt degTT3ii lem_TT3ii_deg
    (by decide) (by decide)
  have hsig : G.sigmaIrregularity = ((682 : ℕ) : ℝ) := by
    rw [sigmaIrregularity_parentGraph parentTT3ii_lt degTT3ii lem_TT3ii_deg]
    exact congrArg Nat.cast (by decide)
  have hpen : penalty G = 40 :=
    penalty_parentGraph hT hsig (by rw [baseConst_def]; norm_num)
  have hm_eq := edgeDegreeCount_parentGraph parentTT3ii_lt degTT3ii lem_TT3ii_deg
  have hm23 : G.edgeDegreeCount 2 3 = 2 := by rw [hm_eq]; decide
  have hm36 : G.edgeDegreeCount 3 6 = 1 := by rw [hm_eq]; decide
  have hm13 : G.edgeDegreeCount 1 3 = 0 := by rw [hm_eq]; decide
  have hm33 : G.edgeDegreeCount 3 3 = 0 := by rw [hm_eq]; decide
  have hcheck : ∀ i j : Fin 7, 1 ≤ i.1 → i.1 ≤ j.1 →
      (i.1, j.1) ≠ (1, 6) → (i.1, j.1) ≠ (2, 6) →
      (i.1, j.1) ≠ (2, 3) → (i.1, j.1) ≠ (3, 6) →
      #(Finset.univ.filter fun k : Fin 32 ↦
        s(degTT3ii (k.1 + 1), degTT3ii (parentTT3ii (k.1 + 1))) = s(i.1, j.1)) = 0 := by
    decide
  have hrest : ∀ p ∈ penaltyPairs, p ≠ (2, 3) → p ≠ (3, 6) →
      G.edgeDegreeCount p.1 p.2 = 0 := by
    intro p hp h23 h36
    rw [mem_penaltyPairs] at hp
    rw [hm_eq]
    exact hcheck ⟨p.1, by omega⟩ ⟨p.2, by omega⟩ hp.1 hp.2.1 hp.2.2.2.1 hp.2.2.2.2 h23 h36
  have hE1 : IsExceptionalPatternE1 G := by
    rw [isExceptionalPatternE1_iff]
    exact ⟨hpen, hm23, hm36, hm13, hm33, hrest⟩
  have hnmin : ¬ (∀ v : Fin 33, G.degree v = 6 → 4 ≤ (G.leafNeighbors v).ncard) :=
    not_minLeafNb_zero (by omega) parentTT3ii_lt degTT3ii lem_TT3ii_deg (by decide) (by decide)
  exact ⟨G, inferInstance, hT, hE1, fun h ↦ hnmin (minLeafNb_inTT3iiOpt h)⟩

end Counterexamples

end Papers.arxiv_2602_01262
