module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Fraigniaud, Hovhannes Harutyunyan,
   "Sparse Relaxed Broadcast Graphs", arXiv:2607.07260, https://arxiv.org/abs/2607.07260.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07260.Defs
public import Papers.arxiv_2607_07260.BinomialTree

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper Bound for 1-Relaxed Broadcast Graphs (Section 4)

Formalizes **Theorem 1.5** (`thm:upper-bound-tau-1`, `main.tex:301-304`, Section 4,
`main.tex:618-656`) of Fraigniaud and Harutyunyan, *Sparse Relaxed Broadcast Graphs*
(`arXiv:2607.07260`): for every `n ≥ 1`, there exists an `n`-node graph with broadcast time at most
`⌈log₂ n⌉ + 1` and at most `2 n - 4 log₂ n + O(1)` edges, hence `h(n, 1) ≤ n - 4 log₂ n + O(1)`.

## Main results

- `exists_pruned_binomialTree_set`: bottom-up layer pruning of `B_k` to any `1 ≤ n ≤ 2^k` vertices,
  preserving every complete distance layer whose cumulative size is at most `n`.
- `exists_grigni_peleg_graph`: Grigni–Peleg baseline (`main.tex:619-628`), achieving broadcast time
  `⌈log₂ n⌉ + 1` with at most `2 n - ⌈log₂ n⌉ - 2` edges (`n ≥ 2`).
- `exists_one_relaxed_sparse_large`: 4-way `B_{k-2}` cross-wired construction for `k ≥ 9`
  (`n > 256`), achieving broadcast time `k + 1` with at most `2 n - 4 k + 5` edges.
- `exists_one_relaxed_sparse_graph`: **Theorem 1.5** (`thm:upper-bound-tau-1`) for all `n ≥ 1`.
- `minBroadcastEdges_one_le`, `broadcastOverhead_one_le`: consequences for `B(n, 1)` and `h(n, 1)`.
-/

public section

namespace Papers.arxiv_2607_07260

/-! ### Graph Transport, Single-Hop Broadcast, and Bottom-Up Pruning -/

/-- If `s` is adjacent to `w` in `G` and `w` can broadcast in `t` rounds, then `s` can broadcast
in `t + 1` rounds. -/
theorem canBroadcastFromIn_of_adj {V : Type*} {G : SimpleGraph V} {s w : V} {t : ℕ}
    (hadj : G.Adj s w) (hw : CanBroadcastFromIn G w t) :
    CanBroadcastFromIn G s (t + 1) := by
  have h := canBroadcastFromIn_of_dist_add hadj.reachable hw
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj, Nat.add_comm] at h
  exact h

/-- Transporting a graph across an equivalence preserves `CanBroadcastIn` and edge count. -/
private theorem exists_graph_on_fin_of_equiv {V : Type*} {n : ℕ}
    (G : SimpleGraph V) (e : V ≃ Fin n) :
    ∃ G' : SimpleGraph (Fin n),
      (∀ t : ℕ, CanBroadcastIn G t → CanBroadcastIn G' t) ∧
      G'.edgeSet.ncard = G.edgeSet.ncard := by
  let G' : SimpleGraph (Fin n) := G.comap e.symm
  let eIso : G ≃g G' :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        change G.Adj (e.symm (e a)) (e.symm (e b)) ↔ G.Adj a b
        simp }
  refine ⟨G', fun t h ↦ h.iso eIso, ?_⟩
  have hedge : G'.edgeSet = Sym2.map e '' G.edgeSet := by
    ext z
    induction z using Sym2.ind with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeSet, Set.mem_image, Sym2.exists]
      constructor
      · intro hab
        exact ⟨e.symm a, e.symm b, hab, by simp⟩
      · rintro ⟨x, y, hxy, hEq⟩
        have hmap : Sym2.map e s(x, y) = s(e x, e y) := rfl
        rw [hmap, Sym2.eq_iff] at hEq
        rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact eIso.map_rel_iff.mpr hxy
        · exact (eIso.map_rel_iff.mpr hxy).symm
  rw [hedge, Set.ncard_image_of_injective G.edgeSet (Sym2.map.injective e.injective)]

/-- Every rooted subtree `(binomialTree k).induce U` on `U` has at most `U.card - 1` edges. -/
theorem ncard_edgeSet_induce_rootedSubtree_le {k : ℕ} {U : Finset (Finset (Fin k))}
    (hU : IsRootedSubtreeSet (U : Set (Finset (Fin k)))) :
    ((binomialTree k).induce (U : Set (Finset (Fin k)))).edgeSet.ncard ≤ U.card - 1 := by
  classical
  let T := (binomialTree k).induce (U : Set (Finset (Fin k)))
  let nonRoot := U.erase ∅
  let parentEdge : {S // S ∈ nonRoot} → Sym2 (U : Set (Finset (Fin k))) := fun S ↦
    have hSU : S.1 ∈ U := Finset.mem_of_mem_erase S.2
    have hSne : S.1.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase S.2)
    have hPU : S.1.erase (S.1.min' hSne) ∈ U := hU.erase_min'_mem S.1 hSU hSne
    s(⟨S.1, hSU⟩, ⟨S.1.erase (S.1.min' hSne), hPU⟩)
  have hsub : T.edgeFinset ⊆ nonRoot.attach.image parentEdge := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : (binomialTree k).Adj x.1 y.1 := SimpleGraph.mem_edgeFinset.mp he
      rcases binomialTree_adj_iff.mp hadj with hxy | hyx
      · obtain ⟨hyne, hxpar⟩ := isBinomialParent_iff_erase_min'.mp hxy
        have hy_nr : y.1 ∈ nonRoot := Finset.mem_erase.mpr ⟨hyne.ne_empty, y.2⟩
        refine Finset.mem_image.mpr ⟨⟨y.1, hy_nr⟩, Finset.mem_attach _ _, ?_⟩
        have hxeq : (⟨y.1.erase (y.1.min' hyne),
            hU.erase_min'_mem y.1 y.2 hyne⟩ : (U : Set (Finset (Fin k)))) = x :=
          Subtype.ext hxpar.symm
        simpa only [parentEdge, hxeq] using Sym2.eq_swap
      · obtain ⟨hxne, hypar⟩ := isBinomialParent_iff_erase_min'.mp hyx
        have hx_nr : x.1 ∈ nonRoot := Finset.mem_erase.mpr ⟨hxne.ne_empty, x.2⟩
        refine Finset.mem_image.mpr ⟨⟨x.1, hx_nr⟩, Finset.mem_attach _ _, ?_⟩
        have hyeq : (⟨x.1.erase (x.1.min' hxne),
            hU.erase_min'_mem x.1 x.2 hxne⟩ : (U : Set (Finset (Fin k)))) = y :=
          Subtype.ext hypar.symm
        simp only [parentEdge, hyeq]
  have hncard : T.edgeSet.ncard = T.edgeFinset.card := by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
  rw [hncard]
  calc T.edgeFinset.card
      ≤ (nonRoot.attach.image parentEdge).card := Finset.card_le_card hsub
    _ ≤ nonRoot.attach.card := Finset.card_image_le
    _ = nonRoot.card := Finset.card_attach
    _ = U.card - 1 := Finset.card_erase_of_mem hU.empty_mem

/-- Bottom-up pruning of the `k`-dimensional Binomial tree `B_k` to `n` vertices (`1 ≤ n ≤ 2^k`):
produces a rooted subtree set `U` of cardinality `n` containing every vertex of distance at most
`r` from `∅` whenever `∑_{i=0}^r C(k, i) ≤ n` (`main.tex:620, 649`). -/
theorem exists_pruned_binomialTree_set {k n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 2 ^ k) :
    ∃ U : Finset (Finset (Fin k)),
      U.card = n ∧
      IsRootedSubtreeSet (U : Set (Finset (Fin k))) ∧
      ∀ r : ℕ, ∑ i ∈ Finset.range (r + 1), k.choose i ≤ n →
        ∀ S : Finset (Fin k), S.card ≤ r → S ∈ U := by
  let ball : ℕ → Finset (Finset (Fin k)) := fun d ↦
    Finset.univ.filter (fun S ↦ S.card ≤ d)
  have hball_card : ∀ d : ℕ, (ball d).card = ∑ i ∈ Finset.range (d + 1), k.choose i := by
    intro d
    have hpart : ball d = (Finset.range (d + 1)).biUnion
        (fun i ↦ Finset.powersetCard i (Finset.univ : Finset (Fin k))) := by
      ext S
      simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact ⟨fun h ↦ ⟨S.card, Nat.lt_succ_of_le h, rfl⟩, fun ⟨i, hi, heq⟩ ↦ by omega⟩
    rw [hpart, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro S h1 h2
      exact hij ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
  have hball_mono : ∀ {a b : ℕ}, a ≤ b → ball a ⊆ ball b := fun hab S hS ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hS).2.trans hab⟩
  have hball0 : (ball 0).card = 1 := by simp [hball_card 0]
  have hballk : ball k = Finset.univ := by
    ext S
    simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    calc S.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ S
      _ = k := Fintype.card_fin k
  have hballk_card : (ball k).card = 2 ^ k := by
    rw [hballk, Finset.card_univ, card_binomialTree_vertices]
  let valid := (Finset.range (k + 1)).filter (fun d ↦ (ball d).card ≤ n)
  have h0valid : 0 ∈ valid :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos k), by omega⟩
  let d₀ := valid.max' ⟨0, h0valid⟩
  have hd₀_mem : d₀ ∈ valid := Finset.max'_mem valid ⟨0, h0valid⟩
  have hd₀_le_k : d₀ ≤ k :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hd₀_mem).1)
  have hd₀_card : (ball d₀).card ≤ n := (Finset.mem_filter.mp hd₀_mem).2
  have hlayer_sub : ∀ r : ℕ, ∑ i ∈ Finset.range (r + 1), k.choose i ≤ n → ball r ⊆ ball d₀ := by
    intro r hr
    rw [← hball_card r] at hr
    by_cases hrk : r ≤ k
    · have hrvalid : r ∈ valid :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hrk), hr⟩
      exact hball_mono (Finset.le_max' valid r hrvalid)
    · have hkr : ball k ⊆ ball r := hball_mono (by omega)
      have hk_le : (ball k).card ≤ n := (Finset.card_le_card hkr).trans hr
      have hkvalid : k ∈ valid :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self k), hk_le⟩
      have hd₀_eq : d₀ = k := le_antisymm hd₀_le_k (Finset.le_max' valid k hkvalid)
      rw [hd₀_eq, hballk]
      exact Finset.subset_univ _
  by_cases heq : (ball d₀).card = n
  · refine ⟨ball d₀, heq, ?_, fun r hr S hSr ↦ hlayer_sub r hr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSr⟩)⟩
    exact
      { empty_mem := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
        erase_min'_mem := by
          intro S hS hne
          have hcard : S.card ≤ d₀ := (Finset.mem_filter.mp hS).2
          have her : (S.erase (S.min' hne)).card = S.card - 1 :=
            Finset.card_erase_of_mem (Finset.min'_mem S hne)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩ }
  · have hd₀_lt_k : d₀ < k := by
      by_contra hge
      have hdk : d₀ = k := by omega
      rw [hdk, hballk_card] at heq hd₀_card
      omega
    have hsucc_gt : n < (ball (d₀ + 1)).card := by
      by_contra hle
      push Not at hle
      have hmem : d₀ + 1 ∈ valid :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩
      have hle_max : d₀ + 1 ≤ d₀ := Finset.le_max' valid (d₀ + 1) hmem
      omega
    let layer := Finset.powersetCard (d₀ + 1) (Finset.univ : Finset (Fin k))
    have hball_succ : ball (d₀ + 1) = ball d₀ ∪ layer := by
      ext S
      simp only [ball, layer, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_powersetCard, Finset.subset_univ]
      omega
    have hdisj : Disjoint (ball d₀) layer := by
      rw [Finset.disjoint_left]
      intro S h1 h2
      have c1 : S.card ≤ d₀ := (Finset.mem_filter.mp h1).2
      have c2 : S.card = d₀ + 1 := (Finset.mem_powersetCard.mp h2).2
      omega
    have hcard_succ : (ball (d₀ + 1)).card = (ball d₀).card + layer.card := by
      rw [hball_succ, Finset.card_union_of_disjoint hdisj]
    obtain ⟨A, hAsub, hAcard⟩ :=
      Finset.exists_subset_card_eq (show n - (ball d₀).card ≤ layer.card by omega)
    refine ⟨ball d₀ ∪ A, ?_, ?_, fun r hr S hSr ↦
      Finset.mem_union_left A (hlayer_sub r hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSr⟩))⟩
    · have hdisjA : Disjoint (ball d₀) A := Disjoint.mono_right hAsub hdisj
      rw [Finset.card_union_of_disjoint hdisjA, hAcard]
      omega
    · exact
        { empty_mem := Finset.mem_union_left A (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
          erase_min'_mem := by
            intro S hS hne
            have hScard : S.card ≤ d₀ + 1 := by
              rcases Finset.mem_union.mp hS with h1 | h2
              · have := (Finset.mem_filter.mp h1).2; omega
              · have := (Finset.mem_powersetCard.mp (hAsub h2)).2; omega
            have her : (S.erase (S.min' hne)).card = S.card - 1 :=
              Finset.card_erase_of_mem (Finset.min'_mem S hne)
            exact Finset.mem_union_left A (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩) }

/-! ### Grigni–Peleg Baseline (`main.tex:619-628`) -/

/-- Grigni–Peleg 1-relaxed construction (`main.tex:619-628`): for every `n ≥ 1`, there exists an
`n`-node graph with broadcast time at most `⌈log₂ n⌉ + 1` and at most `2 (n - 1)` edges (in fact
at most `2 n - ⌈log₂ n⌉ - 2` edges for all `n ≥ 2`). -/
theorem exists_grigni_peleg_graph {n : ℕ} (hn : 1 ≤ n) :
    ∃ G : SimpleGraph (Fin n),
      broadcastTime G ≤ ((Nat.clog 2 n + 1 : ℕ) : ℕ∞) ∧
      G.edgeSet.ncard ≤ 2 * (n - 1) ∧
      (2 ≤ n → G.edgeSet.ncard ≤ 2 * n - Nat.clog 2 n - 2) := by
  classical
  let k := Nat.clog 2 n
  have hn_le : n ≤ 2 ^ k := Nat.le_pow_clog (by decide) n
  obtain ⟨U, hU_card, hU_tree, hU_layers⟩ := exists_pruned_binomialTree_set hn hn_le
  let r : (U : Set (Finset (Fin k))) := ⟨∅, hU_tree.empty_mem⟩
  let T : SimpleGraph (U : Set (Finset (Fin k))) :=
    (binomialTree k).induce (U : Set (Finset (Fin k)))
  let ball1 : Finset (Finset (Fin k)) := Finset.univ.filter (fun S ↦ S.card ≤ 1)
  let star : SimpleGraph (U : Set (Finset (Fin k))) :=
    { Adj := fun x y ↦ (x.1 ∉ ball1 ∧ y = r) ∨ (y.1 ∉ ball1 ∧ x = r)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨by
        intro x h
        have hr_mem : (∅ : Finset (Fin k)) ∈ ball1 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
        rcases h with ⟨hnot, hEq⟩ | ⟨hnot, hEq⟩
        · exact hnot (congrArg Subtype.val hEq ▸ hr_mem)
        · exact hnot (congrArg Subtype.val hEq ▸ hr_mem)⟩ }
  let G0 : SimpleGraph (U : Set (Finset (Fin k))) := T ⊔ star
  have hTG : T ≤ G0 := le_sup_left
  have hbc : CanBroadcastIn G0 (k + 1) := by
    rw [canBroadcastIn_iff]
    intro x
    have hroot : CanBroadcastFromIn G0 r k := hU_tree.canBroadcastFromIn_root.mono_graph hTG
    by_cases hx : x = r
    · subst hx
      exact hroot.mono_rounds (Nat.le_succ k)
    · have hadj : G0.Adj x r := by
        by_cases h1 : x.1 ∈ ball1
        · left
          have hcard : x.1.card ≤ 1 := (Finset.mem_filter.mp h1).2
          have hne : x.1.Nonempty :=
            Finset.nonempty_iff_ne_empty.mpr (fun h ↦ hx (Subtype.ext h))
          have hcard1 : x.1.card = 1 := by
            have := Finset.one_le_card.mpr hne; omega
          obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard1
          have hp : IsBinomialParent r.1 x.1 :=
            isBinomialParent_iff.mpr ⟨i, fun _ h ↦ absurd h (Finset.notMem_empty _),
              by simp [r, hi]⟩
          exact binomialTree_adj_iff.mpr (Or.inr hp)
        · right
          exact Or.inl ⟨h1, rfl⟩
      exact canBroadcastFromIn_of_adj hadj hroot
  have hstar_le : star.edgeSet.ncard ≤ (U \ ball1).card := by
    let f : {S // S ∈ U \ ball1} → Sym2 (U : Set (Finset (Fin k))) := fun S ↦
      s(⟨S.1, (Finset.mem_sdiff.mp S.2).1⟩, r)
    have hsub : star.edgeFinset ⊆ (U \ ball1).attach.image f := by
      intro e he
      induction e using Sym2.ind with
      | _ x y =>
        have hadj : star.Adj x y := SimpleGraph.mem_edgeFinset.mp he
        rcases hadj with ⟨hxnot, rfl⟩ | ⟨hynot, rfl⟩
        · exact Finset.mem_image.mpr
            ⟨⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hxnot⟩⟩, Finset.mem_attach _ _, rfl⟩
        · refine Finset.mem_image.mpr
            ⟨⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, hynot⟩⟩, Finset.mem_attach _ _, ?_⟩
          exact Sym2.eq_swap
    have hncard : star.edgeSet.ncard = star.edgeFinset.card := by
      rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
    rw [hncard]
    calc star.edgeFinset.card
        ≤ ((U \ ball1).attach.image f).card := Finset.card_le_card hsub
      _ ≤ (U \ ball1).attach.card := Finset.card_image_le
      _ = (U \ ball1).card := Finset.card_attach
  have hT_le : T.edgeSet.ncard ≤ n - 1 := by
    rw [← hU_card]
    exact ncard_edgeSet_induce_rootedSubtree_le hU_tree
  have hG0_edges : G0.edgeSet.ncard ≤ T.edgeSet.ncard + star.edgeSet.ncard := by
    have hunion : G0.edgeSet = T.edgeSet ∪ star.edgeSet := SimpleGraph.edgeSet_sup T star
    rw [hunion]
    exact Set.ncard_union_le T.edgeSet star.edgeSet
  have hcardU_eq : Fintype.card (U : Set (Finset (Fin k))) = n := by
    simpa only [Finset.coe_sort_coe] using (Fintype.card_coe U).trans hU_card
  let e : (U : Set (Finset (Fin k))) ≃ Fin n := Fintype.equivFinOfCardEq hcardU_eq
  obtain ⟨G, hGbc, hGedges⟩ := exists_graph_on_fin_of_equiv G0 e
  refine ⟨G, broadcastTime_le_coe_iff.mpr (hGbc (k + 1) hbc), ?_, ?_⟩
  · have hsdiff : (U \ ball1).card ≤ n - 1 := by
      have hsub : U \ ball1 ⊆ U.erase ∅ := by
        intro S hS
        obtain ⟨hSU, hnot⟩ := Finset.mem_sdiff.mp hS
        refine Finset.mem_erase.mpr ⟨fun h ↦ hnot ?_, hSU⟩
        rw [h]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
      calc (U \ ball1).card ≤ (U.erase ∅).card := Finset.card_le_card hsub
        _ = U.card - 1 := Finset.card_erase_of_mem hU_tree.empty_mem
        _ = n - 1 := by rw [hU_card]
    rw [hGedges]
    omega
  · intro hn2
    have hk1 : 1 ≤ k := Nat.clog_pos (by decide) hn2
    have hpow_lt : 2 ^ (k - 1) < n := by
      have hk_sub : k - 1 < k := by omega
      exact (Nat.lt_clog_iff_pow_lt (by decide)).mp hk_sub
    have hk_le_pow : k ≤ 2 ^ (k - 1) := by
      have hle : k - 1 < 2 ^ (k - 1) := Nat.lt_two_pow_self
      omega
    have hsum1 : ∑ i ∈ Finset.range 2, k.choose i ≤ n := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
        Nat.choose_one_right]
      omega
    have hball1_sub : ball1 ⊆ U := fun S hS ↦
      hU_layers 1 hsum1 S (Finset.mem_filter.mp hS).2
    have hball1_card : ball1.card = k + 1 := by
      have hpart : ball1 = insert ∅ ((Finset.univ : Finset (Fin k)).image (fun i ↦ {i})) := by
        ext S
        simp only [ball1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_image]
        constructor
        · intro hc
          by_cases hS : S = ∅
          · exact Or.inl hS
          · right
            have hne := Finset.nonempty_iff_ne_empty.mpr hS
            have h1 : S.card = 1 := by have := Finset.one_le_card.mpr hne; omega
            obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
            exact ⟨i, rfl⟩
        · rintro (rfl | ⟨i, rfl⟩) <;> simp
      have hnot_emp : (∅ : Finset (Fin k)) ∉
          (Finset.univ : Finset (Fin k)).image (fun i ↦ {i}) := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro i h
        exact (Finset.singleton_ne_empty i) h
      rw [hpart, Finset.card_insert_of_notMem hnot_emp,
        Finset.card_image_of_injective _ Finset.singleton_injective,
        Finset.card_univ, Fintype.card_fin]
    have hsdiff : (U \ ball1).card = n - (k + 1) := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hball1_sub, hU_card, hball1_card]
    rw [hGedges]
    omega

/-! ### 4-Way `B_{k-2}` Cross-Wired Construction (`k ≥ 9`, `main.tex:638-655`) -/

/-- For every `k ≥ 9`, the first 5 layers of `B_k` (distances `0` through `4`) contain at most
`2 ^ (k - 1)` vertices. -/
private theorem sum_choose_le_four_le_two_pow {k : ℕ} (hk : 9 ≤ k) :
    ∑ i ∈ Finset.range 5, k.choose i ≤ 2 ^ (k - 1) := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    decide
  | succ m hm ih =>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at ih ⊢
    rw [Nat.choose_zero_right, Nat.choose_succ_succ m 0, Nat.choose_succ_succ m 1,
      Nat.choose_succ_succ m 2, Nat.choose_succ_succ m 3]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Nat.choose_zero_right] at ih ⊢
    have hpow : 2 ^ (m + 1 - 1) = 2 * 2 ^ (m - 1) := by
      have hm1 : m + 1 - 1 = (m - 1) + 1 := by omega
      rw [hm1, pow_succ]
      ring
    omega

/-- Generic 3-round startup protocol: if `x — y — a₁ — b₁` and `x — a₂ — b₂` with `y ≠ x` and
`a₁ ≠ a₂`, then a 3-round protocol from `x` informs all four of `a₁, a₂, b₁, b₂`. -/
private theorem exists_threeRound_startup {V : Type*} {G : SimpleGraph V}
    {x y a₁ a₂ b₁ b₂ : V} (hyx : y ≠ x) (ha12 : a₁ ≠ a₂)
    (hxy : G.Adj x y) (hya₁ : G.Adj y a₁) (hxa₂ : G.Adj x a₂)
    (ha₁b₁ : G.Adj a₁ b₁) (ha₂b₂ : G.Adj a₂ b₂) :
    ∃ P : BroadcastProtocol G x,
      a₁ ∈ P.informed 3 ∧ a₂ ∈ P.informed 3 ∧ b₁ ∈ P.informed 3 ∧ b₂ ∈ P.informed 3 := by
  classical
  let P : BroadcastProtocol G x :=
    { call := fun round u ↦
        if round = 0 then if u = x then some y else none
        else if round = 1 then
          if u = y then some a₁ else if u = x then some a₂ else none
        else if round = 2 then
          if u = a₁ then some b₁ else if u = a₂ then some b₂ else none
        else none
      adj_of_call := fun round u v h ↦ by
        split_ifs at h with h0 hu0 h1 hu1 hu1' h2 hu2 hu2'
        · cases h; subst hu0; exact hxy
        · cases h; subst hu1; exact hya₁
        · cases h; subst hu1'; exact hxa₂
        · cases h; subst hu2; exact ha₁b₁
        · cases h; subst hu2'; exact ha₂b₂ }
  have hx0 : x ∈ P.informed 0 := (P.mem_informed_zero_iff).mpr rfl
  have hy1 : y ∈ P.informed 1 := (P.mem_informed_succ_iff).mpr (Or.inr ⟨x, hx0, by simp [P]⟩)
  have hx1 : x ∈ P.informed 1 := P.informed_mono (by omega) hx0
  have ha₁2 : a₁ ∈ P.informed 2 := (P.mem_informed_succ_iff).mpr (Or.inr ⟨y, hy1, by simp [P]⟩)
  have ha₂2 : a₂ ∈ P.informed 2 :=
    (P.mem_informed_succ_iff).mpr (Or.inr ⟨x, hx1, by simp [P, hyx.symm]⟩)
  have hb₁3 : b₁ ∈ P.informed 3 := (P.mem_informed_succ_iff).mpr (Or.inr ⟨a₁, ha₁2, by simp [P]⟩)
  have hb₂3 : b₂ ∈ P.informed 3 :=
    (P.mem_informed_succ_iff).mpr (Or.inr ⟨a₂, ha₂2, by simp [P, ha12.symm]⟩)
  exact ⟨P, P.informed_mono (by omega) ha₁2, P.informed_mono (by omega) ha₂2, hb₁3, hb₂3⟩

/-- Unified 4-quadrant broadcast completion: if a 3-round protocol `P` in a supergraph `G0` of a
rooted subtree `T = (binomialTree k).induce U` informs the four roots `∅`, `{k-2}`, `{k-1}`, and
`{k-2, k-1}`, then `P` extends to a `(k + 1)`-round broadcast of `G0`. -/
private theorem canBroadcastFromIn_of_four_roots {k : ℕ} (hk : 3 ≤ k)
    {U : Finset (Finset (Fin k))} (hU_tree : IsRootedSubtreeSet (U : Set (Finset (Fin k))))
    {G0 : SimpleGraph (U : Set (Finset (Fin k)))}
    (hTG : (binomialTree k).induce (U : Set (Finset (Fin k))) ≤ G0)
    (hrU : (∅ : Finset (Fin k)) ∈ U)
    (hsU : ({⟨k - 2, by omega⟩} : Finset (Fin k)) ∈ U)
    (hr'U : ({⟨k - 1, by omega⟩} : Finset (Fin k)) ∈ U)
    (hs'U : ({⟨k - 2, by omega⟩, ⟨k - 1, by omega⟩} : Finset (Fin k)) ∈ U)
    {x : (U : Set (Finset (Fin k)))} (P : BroadcastProtocol G0 x)
    (hPr : (⟨∅, hrU⟩ : (U : Set (Finset (Fin k)))) ∈ P.informed 3)
    (hPs : (⟨{⟨k - 2, by omega⟩}, hsU⟩ : (U : Set (Finset (Fin k)))) ∈ P.informed 3)
    (hPr' : (⟨{⟨k - 1, by omega⟩}, hr'U⟩ : (U : Set (Finset (Fin k)))) ∈ P.informed 3)
    (hPs' : (⟨{⟨k - 2, by omega⟩, ⟨k - 1, by omega⟩}, hs'U⟩ :
      (U : Set (Finset (Fin k)))) ∈ P.informed 3) :
    CanBroadcastFromIn G0 x (k + 1) := by
  classical
  let V := (U : Set (Finset (Fin k)))
  let a : Fin k := ⟨k - 2, by omega⟩
  let b : Fin k := ⟨k - 1, by omega⟩
  let callQ : ℕ → V → Option V :=
    fun round u ↦
      if round < 3 then P.call round u
      else if h : round - 3 < k - 2 then
        let j : Fin k := ⟨k - 3 - (round - 3), by omega⟩
        if h1 : (∀ i ∈ u.1, j < i) ∧ insert j u.1 ∈ U then some ⟨insert j u.1, h1.2⟩
        else none
      else none
  let Q : BroadcastProtocol G0 x :=
    { call := callQ
      adj_of_call := fun round u v h ↦ by
        simp only [callQ] at h
        split_ifs at h with hlt hrem h1
        · exact P.adj_of_call round u v h
        · cases h
          exact hTG (binomialTree_adj_iff.mpr
            (Or.inl (isBinomialParent_iff.mpr ⟨⟨k - 3 - (round - 3), by omega⟩, h1.1, rfl⟩))) }
  have hQ3 : ∀ m ≤ 3, Q.informed m = P.informed m := by
    intro m hm
    induction m with
    | zero =>
      ext u
      rw [Q.mem_informed_zero_iff, P.mem_informed_zero_iff]
    | succ m ih =>
      ext u
      rw [Q.mem_informed_succ_iff, P.mem_informed_succ_iff, ih (by omega)]
      have hlt : m < 3 := by omega
      have hcall : ∀ w, Q.call m w = P.call m w := fun w ↦ by
        simp only [Q, callQ, hlt, ↓reduceIte]
      simp only [hcall]
  have hinv : ∀ t ≤ k - 2, ∀ u : (U : Set (Finset (Fin k))),
      (∀ i ∈ u.1, i ≠ a → i ≠ b → k - 2 - t ≤ i.val) → u ∈ Q.informed (3 + t) := by
    intro t ht
    induction t with
    | zero =>
      intro u hu
      have hsub_ab : u.1 ⊆ ({a, b} : Finset (Fin k)) := by
        intro i hi
        by_cases hia : i = a
        · exact Finset.mem_insert.mpr (Or.inl hia)
        · by_cases hib : i = b
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hib))
          · have hge := hu i hi hia hib
            have hlt : i.val < k := i.isLt
            have hne1 : i.val ≠ k - 2 := fun h ↦ hia (Fin.ext h)
            have hne2 : i.val ≠ k - 1 := fun h ↦ hib (Fin.ext h)
            omega
      rw [Nat.add_zero, hQ3 3 le_rfl]
      by_cases ha_in : a ∈ u.1 <;> by_cases hb_in : b ∈ u.1
      · have heq : u = ⟨{a, b}, hs'U⟩ := Subtype.ext <| Finset.Subset.antisymm hsub_ab fun i hi ↦ by
          rcases Finset.mem_insert.mp hi with rfl | h2
          · exact ha_in
          · rw [Finset.mem_singleton.mp h2]; exact hb_in
        exact heq ▸ hPs'
      · have heq : u = ⟨{a}, hsU⟩ := Subtype.ext <| by
          ext i
          simp only [Finset.mem_singleton]
          exact ⟨fun hi ↦ by
            rcases Finset.mem_insert.mp (hsub_ab hi) with rfl | h2
            · rfl
            · exact absurd (Finset.mem_singleton.mp h2 ▸ hi) hb_in,
            fun h ↦ h ▸ ha_in⟩
        exact heq ▸ hPs
      · have heq : u = ⟨{b}, hr'U⟩ := Subtype.ext <| by
          ext i
          simp only [Finset.mem_singleton]
          exact ⟨fun hi ↦ by
            rcases Finset.mem_insert.mp (hsub_ab hi) with h1 | h2
            · exact absurd (h1 ▸ hi) ha_in
            · exact Finset.mem_singleton.mp h2,
            fun h ↦ h ▸ hb_in⟩
        exact heq ▸ hPr'
      · have heq : u = ⟨∅, hrU⟩ :=
            Subtype.ext <| Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ by
          rcases Finset.mem_insert.mp (hsub_ab hi) with h1 | h2
          · exact ha_in (h1 ▸ hi)
          · exact hb_in (Finset.mem_singleton.mp h2 ▸ hi)
        exact heq ▸ hPr
    | succ t ih =>
      intro u hu
      let j : Fin k := ⟨k - 3 - t, by omega⟩
      by_cases hj : j ∈ u.1
      · have hne : u.1.Nonempty := ⟨j, hj⟩
        have hmin : u.1.min' hne = j := by
          refine le_antisymm (Finset.min'_le _ _ hj) ?_
          rw [Finset.le_min'_iff]
          intro i hi
          by_cases hia : i = a
          · subst hia; change k - 3 - t ≤ k - 2; omega
          · by_cases hib : i = b
            · subst hib; change k - 3 - t ≤ k - 1; omega
            · have := hu i hi hia hib
              change k - 3 - t ≤ i.val
              omega
        let p := u.1.erase j
        have hpU : p ∈ U :=
          Finset.mem_coe.mp (by simpa only [p, ← hmin] using hU_tree.erase_min'_mem u.1 u.2 hne)
        have hp_gt : ∀ i ∈ p, j < i := by
          intro i hi
          have hiU := Finset.mem_of_mem_erase hi
          have hine := Finset.ne_of_mem_erase hi
          exact lt_of_le_of_ne (hmin ▸ Finset.min'_le _ _ hiU) hine.symm
        have hp_inf : (⟨p, hpU⟩ : V) ∈ Q.informed (3 + t) := by
          refine ih (by omega) ⟨p, hpU⟩ fun i hi hia hib ↦ ?_
          have hlt : j < i := hp_gt i hi
          have hv : k - 3 - t < i.val := hlt
          omega
        have hins : insert j p = u.1 := Finset.insert_erase hj
        rw [show 3 + (t + 1) = (3 + t) + 1 by omega, Q.mem_informed_succ_iff]
        refine Or.inr ⟨⟨p, hpU⟩, hp_inf, ?_⟩
        have hnot3 : ¬ (3 + t < 3) := by omega
        have hrem : 3 + t - 3 < k - 2 := by omega
        have hjeq : (⟨k - 3 - (3 + t - 3), by omega⟩ : Fin k) = j := Fin.ext (by simp [j])
        have hcond : (∀ i ∈ p, (⟨k - 3 - (3 + t - 3), by omega⟩ : Fin k) < i) ∧
            insert (⟨k - 3 - (3 + t - 3), by omega⟩ : Fin k) p ∈ U :=
          ⟨by simpa only [hjeq] using hp_gt, by rw [hjeq, hins]; exact u.2⟩
        change callQ (3 + t) ⟨p, hpU⟩ = some u
        dsimp only [callQ]
        split_ifs
        exact congrArg some (Subtype.ext (by dsimp only; rw [hjeq, hins]))
      · have hu_prev : u ∈ Q.informed (3 + t) := by
          refine ih (by omega) u fun i hi hia hib ↦ ?_
          have hge := hu i hi hia hib
          have hine : i.val ≠ k - 3 - t := fun h ↦ hj (Fin.ext (show i.val = j.val from h) ▸ hi)
          omega
        rw [show 3 + (t + 1) = (3 + t) + 1 by omega, Q.mem_informed_succ_iff]
        exact Or.inl hu_prev
  refine canBroadcastFromIn_iff.mpr ⟨Q, (Q.completesIn_iff).mpr fun u ↦ ?_⟩
  have hfin := hinv (k - 2) le_rfl u (fun _ _ _ _ ↦ by omega)
  rwa [show 3 + (k - 2) = k + 1 by omega] at hfin

/-- Exempt vertex set `({r, s, r', s'} ∪ R ∪ S ∪ R' ∪ S')` omitted from cross-wiring in the
4-way `B_{k-2}` construction (`main.tex:638-644`). -/
private def quadExempt {k : ℕ} (hk : 9 ≤ k) : Finset (Finset (Fin k)) :=
  let a : Fin k := ⟨k - 2, by omega⟩
  let b : Fin k := ⟨k - 1, by omega⟩
  let idxAll : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ i < a)
  let idxPos : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ 0 < i.val ∧ i < a)
  let E00 : Finset (Finset (Fin k)) := insert ∅ (idxAll.image (fun i ↦ ({i} : Finset (Fin k))))
  let E10 : Finset (Finset (Fin k)) := insert {a} (idxPos.image (fun i ↦ ({i, a} : Finset (Fin k))))
  let E01 : Finset (Finset (Fin k)) := insert {b} (idxAll.image (fun i ↦ ({i, b} : Finset (Fin k))))
  let E11 : Finset (Finset (Fin k)) :=
    insert {a, b} (idxPos.image (fun i ↦ ({i, a, b} : Finset (Fin k))))
  (E00 ∪ E10) ∪ (E01 ∪ E11)

/-- Cardinality, size bounds, and 8-way classification of `quadExempt hk`. -/
private theorem quadExempt_spec {k : ℕ} (hk : 9 ≤ k) :
    let a : Fin k := ⟨k - 2, by omega⟩
    let b : Fin k := ⟨k - 1, by omega⟩
    (quadExempt hk).card = 4 * k - 6 ∧
    (∀ x ∈ quadExempt hk, x.card ≤ 3) ∧
    (∀ x ∈ quadExempt hk, b ∉ x → x.card ≤ 2) ∧
    (∀ x ∈ quadExempt hk,
      x = ∅ ∨ x = {a} ∨ x = {b} ∨ x = {a, b} ∨
      (∃ i : Fin k, i < a ∧ x = {i}) ∨
      (∃ i : Fin k, 0 < i.val ∧ i < a ∧ x = {i, a}) ∨
      (∃ i : Fin k, i < a ∧ x = {i, b}) ∨
      (∃ i : Fin k, 0 < i.val ∧ i < a ∧ x = {i, a, b})) := by
  intro a b
  have ha_lt_b : a < b := by change k - 2 < k - 1; omega
  have ha_ne_b : a ≠ b := ha_lt_b.ne
  let idxAll : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ i < a)
  let idxPos : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ 0 < i.val ∧ i < a)
  have hidxAll_card : idxAll.card = k - 2 := by
    have hbij : idxAll = (Finset.range (k - 2)).attach.image
        (fun x ↦ (⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩ : Fin k)) := by
      ext i
      simp only [idxAll, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      exact ⟨fun hi ↦ ⟨i.val, hi, rfl⟩, fun ⟨x, hx, heq⟩ ↦ heq ▸ hx⟩
    rw [hbij, Finset.card_image_of_injective]
    · rw [Finset.card_attach, Finset.card_range]
    · intro x y hxy
      exact Subtype.ext (congrArg Fin.val hxy)
  have hidxPos_card : idxPos.card = k - 3 := by
    have hbij : idxPos = (Finset.range (k - 3)).attach.image
        (fun x ↦ (⟨x.1 + 1, by have := Finset.mem_range.mp x.2; omega⟩ : Fin k)) := by
      ext i
      simp only [idxPos, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      constructor
      · rintro ⟨hi0, hia⟩
        have hlt : i.val < k - 2 := hia
        refine ⟨i.val - 1, by omega, Fin.ext (by change i.val - 1 + 1 = i.val; omega)⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨Nat.succ_pos x, show x + 1 < k - 2 by omega⟩
    rw [hbij, Finset.card_image_of_injective]
    · rw [Finset.card_attach, Finset.card_range]
    · intro x y hxy
      have hv : x.1 + 1 = y.1 + 1 := congrArg Fin.val hxy
      exact Subtype.ext (by omega)
  let R : Finset (Finset (Fin k)) := idxAll.image (fun i ↦ ({i} : Finset (Fin k)))
  let S : Finset (Finset (Fin k)) := idxPos.image (fun i ↦ ({i, a} : Finset (Fin k)))
  let R' : Finset (Finset (Fin k)) := idxAll.image (fun i ↦ ({i, b} : Finset (Fin k)))
  let S' : Finset (Finset (Fin k)) := idxPos.image (fun i ↦ ({i, a, b} : Finset (Fin k)))
  have hR_card : R.card = k - 2 := by
    rw [Finset.card_image_of_injective _ Finset.singleton_injective, hidxAll_card]
  have hS_card : S.card = k - 3 := by
    rw [Finset.card_image_of_injOn, hidxPos_card]
    intro i hi j hj heq
    have heq' : ({i, a} : Finset (Fin k)) = {j, a} := heq
    have hi_lt : i < a := (Finset.mem_filter.mp hi).2.2
    have hmem : i ∈ ({j, a} : Finset (Fin k)) := heq' ▸ Finset.mem_insert_self i {a}
    rcases Finset.mem_insert.mp hmem with rfl | hia
    · rfl
    · exact absurd (Finset.mem_singleton.mp hia) hi_lt.ne
  have hR'_card : R'.card = k - 2 := by
    rw [Finset.card_image_of_injOn, hidxAll_card]
    intro i hi j hj heq
    have heq' : ({i, b} : Finset (Fin k)) = {j, b} := heq
    have hi_lt : i < a := (Finset.mem_filter.mp hi).2
    have hmem : i ∈ ({j, b} : Finset (Fin k)) := heq' ▸ Finset.mem_insert_self i {b}
    rcases Finset.mem_insert.mp hmem with rfl | hib
    · rfl
    · exact absurd (Finset.mem_singleton.mp hib) (lt_trans hi_lt ha_lt_b).ne
  have hS'_card : S'.card = k - 3 := by
    rw [Finset.card_image_of_injOn, hidxPos_card]
    intro i hi j hj heq
    have heq' : ({i, a, b} : Finset (Fin k)) = {j, a, b} := heq
    have hi_lt : i < a := (Finset.mem_filter.mp hi).2.2
    have hmem : i ∈ ({j, a, b} : Finset (Fin k)) := heq' ▸ Finset.mem_insert_self i {a, b}
    rcases Finset.mem_insert.mp hmem with rfl | hrest
    · rfl
    · rcases Finset.mem_insert.mp hrest with hia | hib
      · exact absurd hia hi_lt.ne
      · exact absurd (Finset.mem_singleton.mp hib) (lt_trans hi_lt ha_lt_b).ne
  let E00 : Finset (Finset (Fin k)) := insert ∅ R
  let E10 : Finset (Finset (Fin k)) := insert {a} S
  let E01 : Finset (Finset (Fin k)) := insert {b} R'
  let E11 : Finset (Finset (Fin k)) := insert {a, b} S'
  have hE00_prop : ∀ x ∈ E00, a ∉ x ∧ b ∉ x ∧ x.card ≤ 1 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxR
    · simp
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hxR
      have hia : i < a := (Finset.mem_filter.mp hi).2
      exact ⟨by simp [hia.ne'], by simp [(lt_trans hia ha_lt_b).ne'], by simp⟩
  have hE10_prop : ∀ x ∈ E10, a ∈ x ∧ b ∉ x ∧ x.card ≤ 2 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · simp [ha_ne_b.symm]
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hxS
      have hia : i < a := (Finset.mem_filter.mp hi).2.2
      exact ⟨by simp, by simp [(lt_trans hia ha_lt_b).ne', ha_ne_b.symm], Finset.card_le_two⟩
  have hE01_prop : ∀ x ∈ E01, a ∉ x ∧ b ∈ x ∧ x.card ≤ 2 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxR'
    · simp [ha_ne_b]
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hxR'
      have hia : i < a := (Finset.mem_filter.mp hi).2
      exact ⟨by simp [hia.ne', ha_ne_b], by simp, Finset.card_le_two⟩
  have hE11_prop : ∀ x ∈ E11, a ∈ x ∧ b ∈ x ∧ x.card ≤ 3 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxS'
    · exact ⟨by simp, by simp, by
        calc ({a, b} : Finset (Fin k)).card ≤ 2 := Finset.card_le_two
          _ ≤ 3 := by norm_num⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hxS'
      exact ⟨by simp, by simp, Finset.card_le_three⟩
  have hE00_card : E00.card = k - 1 := by
    rw [Finset.card_insert_of_notMem, hR_card]
    · omega
    · simp only [R, Finset.mem_image, not_exists, not_and]
      intro i _ h
      exact Finset.singleton_ne_empty i h
  have hE10_card : E10.card = k - 2 := by
    rw [Finset.card_insert_of_notMem, hS_card]
    · omega
    · simp only [S, Finset.mem_image, not_exists, not_and]
      intro i hi h
      have h' : ({i, a} : Finset (Fin k)) = {a} := h
      have hia : i < a := (Finset.mem_filter.mp hi).2.2
      have hmem : i ∈ ({a} : Finset (Fin k)) := h' ▸ Finset.mem_insert_self i {a}
      exact hia.ne (Finset.mem_singleton.mp hmem)
  have hE01_card : E01.card = k - 1 := by
    rw [Finset.card_insert_of_notMem, hR'_card]
    · omega
    · simp only [R', Finset.mem_image, not_exists, not_and]
      intro i hi h
      have h' : ({i, b} : Finset (Fin k)) = {b} := h
      have hia : i < a := (Finset.mem_filter.mp hi).2
      have hmem : i ∈ ({b} : Finset (Fin k)) := h' ▸ Finset.mem_insert_self i {b}
      exact (lt_trans hia ha_lt_b).ne (Finset.mem_singleton.mp hmem)
  have hE11_card : E11.card = k - 2 := by
    rw [Finset.card_insert_of_notMem, hS'_card]
    · omega
    · simp only [S', Finset.mem_image, not_exists, not_and]
      intro i hi h
      have h' : ({i, a, b} : Finset (Fin k)) = {a, b} := h
      have hia : i < a := (Finset.mem_filter.mp hi).2.2
      have hmem : i ∈ ({a, b} : Finset (Fin k)) := h' ▸ Finset.mem_insert_self i {a, b}
      rcases Finset.mem_insert.mp hmem with h1 | h2
      · exact hia.ne h1
      · exact (lt_trans hia ha_lt_b).ne (Finset.mem_singleton.mp h2)
  have hdef : quadExempt hk = (E00 ∪ E10) ∪ (E01 ∪ E11) := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hd1 : Disjoint E00 E10 := Finset.disjoint_left.mpr fun x h1 h2 ↦
      (hE00_prop x h1).1 (hE10_prop x h2).1
    have hd2 : Disjoint E01 E11 := Finset.disjoint_left.mpr fun x h1 h2 ↦
      (hE01_prop x h1).1 (hE11_prop x h2).1
    have hd3 : Disjoint (E00 ∪ E10) (E01 ∪ E11) := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      have hbnot : b ∉ x := by
        rcases Finset.mem_union.mp h1 with h | h
        · exact (hE00_prop x h).2.1
        · exact (hE10_prop x h).2.1
      have hbin : b ∈ x := by
        rcases Finset.mem_union.mp h2 with h | h
        · exact (hE01_prop x h).2.1
        · exact (hE11_prop x h).2.1
      exact hbnot hbin
    rw [hdef, Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd1,
      Finset.card_union_of_disjoint hd2, hE00_card, hE10_card, hE01_card, hE11_card]
    omega
  · intro x hx
    rw [hdef] at hx
    rcases Finset.mem_union.mp hx with h1 | h2
    · rcases Finset.mem_union.mp h1 with h | h
      · have := (hE00_prop x h).2.2; omega
      · have := (hE10_prop x h).2.2; omega
    · rcases Finset.mem_union.mp h2 with h | h
      · have := (hE01_prop x h).2.2; omega
      · have := (hE11_prop x h).2.2; omega
  · intro x hx hnb
    rw [hdef] at hx
    rcases Finset.mem_union.mp hx with h1 | h2
    · rcases Finset.mem_union.mp h1 with h | h
      · have := (hE00_prop x h).2.2; omega
      · exact (hE10_prop x h).2.2
    · rcases Finset.mem_union.mp h2 with h | h
      · exact absurd (hE01_prop x h).2.1 hnb
      · exact absurd (hE11_prop x h).2.1 hnb
  · intro x hx
    rw [hdef] at hx
    rcases Finset.mem_union.mp hx with h1 | h2
    · rcases Finset.mem_union.mp h1 with h00 | h10
      · rcases Finset.mem_insert.mp h00 with rfl | hR
        · exact Or.inl rfl
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hR
          exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩
      · rcases Finset.mem_insert.mp h10 with rfl | hS
        · exact Or.inr (Or.inl rfl)
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hS
          obtain ⟨hi0, hia⟩ := (Finset.mem_filter.mp hi).2
          exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨i, hi0, hia, rfl⟩
    · rcases Finset.mem_union.mp h2 with h01 | h11
      · rcases Finset.mem_insert.mp h01 with rfl | hR'
        · exact Or.inr (Or.inr (Or.inl rfl))
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hR'
          exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
            ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩
      · rcases Finset.mem_insert.mp h11 with rfl | hS'
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hS'
          obtain ⟨hi0, hia⟩ := (Finset.mem_filter.mp hi).2
          exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
            ⟨i, hi0, hia, rfl⟩

/-- Explicit 1-relaxed sparse construction for `k ≥ 9` (`2^(k-1) < n ≤ 2^k`, `main.tex:638-655`):
produces an `n`-node graph with broadcast time at most `k + 1` and at most `2 n - 4 k + 5` edges. -/
theorem exists_one_relaxed_sparse_large {k n : ℕ} (hk : 9 ≤ k)
    (hn1 : 2 ^ (k - 1) < n) (hn2 : n ≤ 2 ^ k) :
    ∃ G : SimpleGraph (Fin n),
      broadcastTime G ≤ ((k + 1 : ℕ) : ℕ∞) ∧
      G.edgeSet.ncard ≤ 2 * n - 4 * k + 5 := by
  classical
  have hn_pos : 1 ≤ n := by
    have : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
    omega
  obtain ⟨U, hU_card, hU_tree, hU_layers⟩ := exists_pruned_binomialTree_set hn_pos hn2
  have hball4 : ∀ S : Finset (Fin k), S.card ≤ 4 → S ∈ U :=
    hU_layers 4 ((sum_choose_le_four_le_two_pow hk).trans hn1.le)
  let z₀ : Fin k := ⟨0, by omega⟩
  let a : Fin k := ⟨k - 2, by omega⟩
  let b : Fin k := ⟨k - 1, by omega⟩
  have hz₀_lt_a : z₀ < a := by change 0 < k - 2; omega
  have ha_lt_b : a < b := by change k - 2 < k - 1; omega
  have ha_ne_b : a ≠ b := ha_lt_b.ne
  have hb_eq_last : b = lastFin (by omega : 1 ≤ k) := Fin.ext (lastFin_val _).symm
  have hrU : (∅ : Finset (Fin k)) ∈ U := hball4 ∅ (by simp)
  have hsU : ({a} : Finset (Fin k)) ∈ U := hball4 {a} (by simp)
  have hr'U : ({b} : Finset (Fin k)) ∈ U := hball4 {b} (by simp)
  have hs'U : ({a, b} : Finset (Fin k)) ∈ U := hball4 {a, b} (by
    calc ({a, b} : Finset (Fin k)).card ≤ 2 := Finset.card_le_two
      _ ≤ 4 := by norm_num)
  obtain ⟨hexempt_card, hexempt_le3, hexempt_le2_nb, hexempt_cases⟩ := quadExempt_spec hk
  change ∀ x ∈ quadExempt hk, b ∉ x → x.card ≤ 2 at hexempt_le2_nb
  change ∀ x ∈ quadExempt hk,
    x = ∅ ∨ x = {a} ∨ x = {b} ∨ x = {a, b} ∨
    (∃ i : Fin k, i < a ∧ x = {i}) ∨
    (∃ i : Fin k, 0 < i.val ∧ i < a ∧ x = {i, a}) ∨
    (∃ i : Fin k, i < a ∧ x = {i, b}) ∨
    (∃ i : Fin k, 0 < i.val ∧ i < a ∧ x = {i, a, b}) at hexempt_cases
  have hexempt_sub : quadExempt hk ⊆ U := fun x hx ↦
    hball4 x ((hexempt_le3 x hx).trans (by norm_num))
  -- Construct `G0 = T ⊔ crossGraph` on `U`.
  let V := (U : Set (Finset (Fin k)))
  let T : SimpleGraph V := (binomialTree k).induce (U : Set (Finset (Fin k)))
  let vr : V := ⟨∅, hrU⟩
  let vs : V := ⟨{a}, hsU⟩
  let vr' : V := ⟨{b}, hr'U⟩
  let vs' : V := ⟨{a, b}, hs'U⟩
  let crossGraph : SimpleGraph V :=
    { Adj := fun x y ↦
        ((x.1 ∉ quadExempt hk ∧ b ∉ x.1 ∧ y = vr') ∨
          (y.1 ∉ quadExempt hk ∧ b ∉ y.1 ∧ x = vr')) ∨
        ((x.1 ∉ quadExempt hk ∧ b ∈ x.1 ∧ y = vr) ∨
          (y.1 ∉ quadExempt hk ∧ b ∈ y.1 ∧ x = vr))
      symm := ⟨fun _ _ h ↦ by
        rcases h with (h | h) | (h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)⟩
      loopless := ⟨by
        intro x h
        rcases h with (⟨_, hnb, hEq⟩ | ⟨_, hnb, hEq⟩) | (⟨_, hb, hEq⟩ | ⟨_, hb, hEq⟩)
        · have hv : x.1 = {b} := congrArg Subtype.val hEq
          exact hnb (hv ▸ Finset.mem_singleton_self b)
        · have hv : x.1 = {b} := congrArg Subtype.val hEq
          exact hnb (hv ▸ Finset.mem_singleton_self b)
        · have hv : x.1 = ∅ := congrArg Subtype.val hEq
          exact Finset.notMem_empty b (hv ▸ hb)
        · have hv : x.1 = ∅ := congrArg Subtype.val hEq
          exact Finset.notMem_empty b (hv ▸ hb)⟩ }
  let G0 : SimpleGraph V := T ⊔ crossGraph
  have hTG : T ≤ G0 := le_sup_left
  have hadj_rs : G0.Adj vr vs := hTG <| binomialTree_adj_iff.mpr <| Or.inl <|
    isBinomialParent_iff.mpr ⟨a, fun _ h ↦ absurd h (Finset.notMem_empty _), by simp [vr, vs]⟩
  have hadj_r's' : G0.Adj vr' vs' := hTG <| binomialTree_adj_iff.mpr <| Or.inl <|
    isBinomialParent_iff.mpr ⟨a, fun i hi ↦ by
      rw [Finset.mem_singleton.mp hi]; exact ha_lt_b, rfl⟩
  -- Verify `CanBroadcastIn G0 (k + 1)`.
  have hbc : CanBroadcastIn G0 (k + 1) := by
    rw [canBroadcastIn_iff]
    intro x
    have hbc_r : CanBroadcastFromIn G0 vr k := hU_tree.canBroadcastFromIn_root.mono_graph hTG
    have hbc_r' : CanBroadcastFromIn G0 vr' k := by
      have hlastU : {lastFin (by omega : 1 ≤ k)} ∈ U := hb_eq_last ▸ hr'U
      have h1 := hU_tree.canBroadcastFromIn_singleton_last (by omega : 1 ≤ k) hlastU
      have hveq : (⟨{lastFin (by omega : 1 ≤ k)}, hlastU⟩ : V) = vr' :=
        Subtype.ext (by simp [vr', hb_eq_last])
      rw [hveq] at h1
      exact h1.mono_graph hTG
    by_cases hx_ex : x.1 ∈ quadExempt hk
    · rcases hexempt_cases x.1 hx_ex with
        hxr | hxs | hxr' | hxs' | ⟨i, _, hxi⟩ | ⟨i, hi0, hia, hxi⟩ |
        ⟨i, hia, hxi⟩ | ⟨i, hi0, hia, hxi⟩
      · have hx_eq : x = vr := Subtype.ext hxr
        exact hx_eq ▸ hbc_r.mono_rounds (Nat.le_succ k)
      · have hx_eq : x = vs := Subtype.ext hxs
        exact canBroadcastFromIn_of_adj (hx_eq ▸ hadj_rs.symm) hbc_r
      · have hx_eq : x = vr' := Subtype.ext hxr'
        exact hx_eq ▸ hbc_r'.mono_rounds (Nat.le_succ k)
      · have hx_eq : x = vs' := Subtype.ext hxs'
        exact canBroadcastFromIn_of_adj (hx_eq ▸ hadj_r's'.symm) hbc_r'
      · -- `x = {i} ∈ R`.
        have hadj : G0.Adj x vr := hTG <| binomialTree_adj_iff.mpr <| Or.inr <|
          isBinomialParent_iff.mpr ⟨i, fun _ h ↦ absurd h (Finset.notMem_empty _),
            by simp [vr, hxi]⟩
        exact canBroadcastFromIn_of_adj hadj hbc_r
      · -- `x = {i, a} ∈ S` (`0 < i < a`): 3-round startup via `y = {0, i, a}`.
        have hz₀_lt_i : z₀ < i := hi0
        let yS : Finset (Fin k) := insert z₀ x.1
        have hyU : yS ∈ U := hball4 yS (by
          calc (insert z₀ x.1).card ≤ x.1.card + 1 := Finset.card_insert_le _ _
            _ ≤ 2 + 1 := Nat.add_le_add_right (by rw [hxi]; exact Finset.card_le_two) 1
            _ ≤ 4 := by norm_num)
        let vy : V := ⟨yS, hyU⟩
        have hy_card3 : yS.card = 3 := by
          have hnot_z₀ : z₀ ∉ x.1 := by rw [hxi]; simp [hz₀_lt_i.ne, hz₀_lt_a.ne]
          have hnot_i : i ∉ ({a} : Finset (Fin k)) := by simp [hia.ne]
          rw [show yS = insert z₀ x.1 from rfl, Finset.card_insert_of_notMem hnot_z₀,
            hxi, Finset.card_insert_of_notMem hnot_i, Finset.card_singleton]
        have hy_not_b : b ∉ yS := by
          rw [show yS = insert z₀ x.1 from rfl, hxi]
          simp [(lt_trans hz₀_lt_a ha_lt_b).ne', (lt_trans hia ha_lt_b).ne', ha_ne_b.symm]
        have hy_not_ex : yS ∉ quadExempt hk := fun hmem ↦ by
          have hle := hexempt_le2_nb yS hmem hy_not_b
          rw [hy_card3] at hle
          exact absurd hle (by decide)
        have hadj_xy : G0.Adj x vy := hTG <| binomialTree_adj_iff.mpr <| Or.inl <|
          isBinomialParent_iff.mpr ⟨z₀, fun j hj ↦ by
            change j ∈ x.1 at hj
            rw [hxi] at hj
            rcases Finset.mem_insert.mp hj with rfl | hja
            · exact hz₀_lt_i
            · rw [Finset.mem_singleton.mp hja]; exact hz₀_lt_a, rfl⟩
        have hadj_yr' : G0.Adj vy vr' := Or.inr (Or.inl (Or.inl ⟨hy_not_ex, hy_not_b, rfl⟩))
        have hadj_xs : G0.Adj x vs := hTG <| binomialTree_adj_iff.mpr <| Or.inr <|
          isBinomialParent_iff.mpr ⟨i, fun j hj ↦ by
            change j ∈ ({a} : Finset (Fin k)) at hj
            rw [Finset.mem_singleton.mp hj]; exact hia, hxi⟩
        have hxy_ne : vy ≠ x := fun h ↦ by
          have hc : yS.card = x.1.card := congrArg (fun u : V ↦ u.1.card) h
          have hx2 : x.1.card ≤ 2 := by rw [hxi]; exact Finset.card_le_two
          rw [hy_card3] at hc
          exact absurd (hc ▸ hx2) (by decide)
        have hr's_ne : vr' ≠ vs := fun h ↦ by
          have hv : ({b} : Finset (Fin k)) = {a} := congrArg Subtype.val h
          have hmem : b ∈ ({a} : Finset (Fin k)) := hv ▸ Finset.mem_singleton_self b
          exact ha_ne_b.symm (Finset.mem_singleton.mp hmem)
        obtain ⟨P, hr'3, hs3, hs'3, hr3⟩ :=
          exists_threeRound_startup hxy_ne hr's_ne hadj_xy hadj_yr' hadj_xs hadj_r's' hadj_rs.symm
        exact canBroadcastFromIn_of_four_roots (by omega) hU_tree hTG hrU hsU hr'U hs'U
          P hr3 hs3 hr'3 hs'3
      · -- `x = {i, b} ∈ R'`.
        have hadj : G0.Adj x vr' := hTG <| binomialTree_adj_iff.mpr <| Or.inr <|
          isBinomialParent_iff.mpr ⟨i, fun j hj ↦ by
            change j ∈ ({b} : Finset (Fin k)) at hj
            rw [Finset.mem_singleton.mp hj]; exact lt_trans hia ha_lt_b, hxi⟩
        exact canBroadcastFromIn_of_adj hadj hbc_r'
      · -- `x = {i, a, b} ∈ S'` (`0 < i < a`): 3-round startup via `y = {0, i, a, b}`.
        have hz₀_lt_i : z₀ < i := hi0
        let yS : Finset (Fin k) := insert z₀ x.1
        have hyU : yS ∈ U := hball4 yS (by
          calc (insert z₀ x.1).card ≤ x.1.card + 1 := Finset.card_insert_le _ _
            _ ≤ 3 + 1 := Nat.add_le_add_right (by rw [hxi]; exact Finset.card_le_three) 1
            _ = 4 := by norm_num)
        let vy : V := ⟨yS, hyU⟩
        have hy_card4 : yS.card = 4 := by
          have hnot_z₀ : z₀ ∉ x.1 := by
            rw [hxi]; simp [hz₀_lt_i.ne, hz₀_lt_a.ne, (lt_trans hz₀_lt_a ha_lt_b).ne]
          have hnot_i : i ∉ ({a, b} : Finset (Fin k)) := by
            simp [hia.ne, (lt_trans hia ha_lt_b).ne]
          have hnot_a : a ∉ ({b} : Finset (Fin k)) := by simp [ha_ne_b]
          rw [show yS = insert z₀ x.1 from rfl, Finset.card_insert_of_notMem hnot_z₀,
            hxi, Finset.card_insert_of_notMem hnot_i, Finset.card_insert_of_notMem hnot_a,
            Finset.card_singleton]
        have hy_has_b : b ∈ yS := by
          rw [show yS = insert z₀ x.1 from rfl, hxi]; simp
        have hy_not_ex : yS ∉ quadExempt hk := fun hmem ↦ by
          have hle := hexempt_le3 yS hmem
          rw [hy_card4] at hle
          exact absurd hle (by decide)
        have hadj_xy : G0.Adj x vy := hTG <| binomialTree_adj_iff.mpr <| Or.inl <|
          isBinomialParent_iff.mpr ⟨z₀, fun j hj ↦ by
            change j ∈ x.1 at hj
            rw [hxi] at hj
            rcases Finset.mem_insert.mp hj with rfl | hrest
            · exact hz₀_lt_i
            · rcases Finset.mem_insert.mp hrest with rfl | hjb
              · exact hz₀_lt_a
              · rw [Finset.mem_singleton.mp hjb]; exact lt_trans hz₀_lt_a ha_lt_b, rfl⟩
        have hadj_yr : G0.Adj vy vr := Or.inr (Or.inr (Or.inl ⟨hy_not_ex, hy_has_b, rfl⟩))
        have hadj_xs' : G0.Adj x vs' := hTG <| binomialTree_adj_iff.mpr <| Or.inr <|
          isBinomialParent_iff.mpr ⟨i, fun j hj ↦ by
            change j ∈ ({a, b} : Finset (Fin k)) at hj
            rcases Finset.mem_insert.mp hj with rfl | hjb
            · exact hia
            · rw [Finset.mem_singleton.mp hjb]; exact lt_trans hia ha_lt_b, hxi⟩
        have hxy_ne : vy ≠ x := fun h ↦ by
          have hc : yS.card = x.1.card := congrArg (fun u : V ↦ u.1.card) h
          have hx3 : x.1.card ≤ 3 := by rw [hxi]; exact Finset.card_le_three
          rw [hy_card4] at hc
          exact absurd (hc ▸ hx3) (by decide)
        have hrs'_ne : vr ≠ vs' := fun h ↦ by
          have hv : (∅ : Finset (Fin k)) = {a, b} := congrArg Subtype.val h
          have hmem : a ∈ (∅ : Finset (Fin k)) := hv.symm ▸ Finset.mem_insert_self a {b}
          exact Finset.notMem_empty a hmem
        obtain ⟨P, hr3, hs'3, hs3, hr'3⟩ :=
          exists_threeRound_startup hxy_ne hrs'_ne hadj_xy hadj_yr hadj_xs' hadj_rs hadj_r's'.symm
        exact canBroadcastFromIn_of_four_roots (by omega) hU_tree hTG hrU hsU hr'U hs'U
          P hr3 hs3 hr'3 hs'3
    · -- `x ∉ quadExempt hk`: directly cross-connected to `vr'` or `vr`.
      by_cases hbx : b ∈ x.1
      · exact canBroadcastFromIn_of_adj (Or.inr (Or.inr (Or.inl ⟨hx_ex, hbx, rfl⟩))) hbc_r
      · exact canBroadcastFromIn_of_adj (Or.inr (Or.inl (Or.inl ⟨hx_ex, hbx, rfl⟩))) hbc_r'
  -- Bound edge count of `G0`: `|E(T)| + |E(crossGraph)| ≤ (n - 1) + (n - (4k - 6)) = 2n - 4k + 5`.
  have hcross_le : crossGraph.edgeSet.ncard ≤ (U \ quadExempt hk).card := by
    let f : {S // S ∈ U \ quadExempt hk} → Sym2 V := fun S ↦
      if b ∈ S.1 then s(⟨S.1, (Finset.mem_sdiff.mp S.2).1⟩, vr)
      else s(⟨S.1, (Finset.mem_sdiff.mp S.2).1⟩, vr')
    have hsub : crossGraph.edgeFinset ⊆ (U \ quadExempt hk).attach.image f := by
      intro e he
      induction e using Sym2.ind with
      | _ x y =>
        have hadj : crossGraph.Adj x y := SimpleGraph.mem_edgeFinset.mp he
        rcases hadj with (⟨hx, hnb, rfl⟩ | ⟨hy, hnb, rfl⟩) | (⟨hx, hb, rfl⟩ | ⟨hy, hb, rfl⟩)
        · exact Finset.mem_image.mpr ⟨⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩,
            Finset.mem_attach _ _, by simp [f, hnb]⟩
        · exact Finset.mem_image.mpr ⟨⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, hy⟩⟩,
            Finset.mem_attach _ _, by simp [f, hnb]⟩
        · exact Finset.mem_image.mpr ⟨⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩,
            Finset.mem_attach _ _, by simp [f, hb]⟩
        · exact Finset.mem_image.mpr ⟨⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, hy⟩⟩,
            Finset.mem_attach _ _, by simp [f, hb]⟩
    have hncard : crossGraph.edgeSet.ncard = crossGraph.edgeFinset.card := by
      rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
    rw [hncard]
    calc crossGraph.edgeFinset.card
        ≤ ((U \ quadExempt hk).attach.image f).card := Finset.card_le_card hsub
      _ ≤ (U \ quadExempt hk).attach.card := Finset.card_image_le
      _ = (U \ quadExempt hk).card := Finset.card_attach
  have hT_le : T.edgeSet.ncard ≤ n - 1 := by
    rw [← hU_card]
    exact ncard_edgeSet_induce_rootedSubtree_le hU_tree
  have hsdiff_card : (U \ quadExempt hk).card = n - (4 * k - 6) := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hexempt_sub, hU_card, hexempt_card]
  have hexempt_le_n : 4 * k - 6 ≤ n := by
    rw [← hexempt_card, ← hU_card]
    exact Finset.card_le_card hexempt_sub
  have hG0_edges : G0.edgeSet.ncard ≤ 2 * n - 4 * k + 5 := by
    have hunion : G0.edgeSet = T.edgeSet ∪ crossGraph.edgeSet :=
      SimpleGraph.edgeSet_sup T crossGraph
    have hle := (hunion ▸ Set.ncard_union_le T.edgeSet crossGraph.edgeSet :
      G0.edgeSet.ncard ≤ T.edgeSet.ncard + crossGraph.edgeSet.ncard)
    have hsum : G0.edgeSet.ncard ≤ (n - 1) + (n - (4 * k - 6)) :=
      hle.trans (Nat.add_le_add hT_le (hcross_le.trans hsdiff_card.le))
    clear * - hk hn_pos hexempt_le_n hsum
    omega
  have hcardU_eq : Fintype.card V = n := by
    simpa only [V, Finset.coe_sort_coe] using (Fintype.card_coe U).trans hU_card
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq hcardU_eq
  obtain ⟨G, hGbc, hGedges⟩ := exists_graph_on_fin_of_equiv G0 e
  exact ⟨G, broadcastTime_le_coe_iff.mpr (hGbc (k + 1) hbc), hGedges ▸ hG0_edges⟩

/-! ### Theorem 1.5 and Corollaries for `B(n, 1)` and `h(n, 1)` -/

/-- **Theorem 1.5** (`thm:upper-bound-tau-1`, `main.tex:301-304`): for every `n ≥ 1`, there exists
an `n`-node graph with broadcast time at most `⌈log₂ n⌉ + 1` and at most
`2 n - 4 log₂ n + O(1)` edges (with explicit constant `C = 30`). -/
theorem exists_one_relaxed_sparse_graph :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      ∃ G : SimpleGraph (Fin n),
        broadcastTime G ≤ ((Nat.clog 2 n + 1 : ℕ) : ℕ∞) ∧
        (G.edgeSet.ncard : ℝ) ≤ 2 * (n : ℝ) - 4 * Real.logb 2 (n : ℝ) + C := by
  refine ⟨30, fun n hn ↦ ?_⟩
  by_cases hn_large : 256 < n
  · let k := Nat.clog 2 n
    have hk9 : 9 ≤ k := by
      have h8 : 8 < k := (Nat.lt_clog_iff_pow_lt (by decide)).mpr (by norm_num; omega)
      omega
    have hn_gt : 2 ^ (k - 1) < n :=
      (Nat.lt_clog_iff_pow_lt (by decide)).mp (by omega : k - 1 < k)
    have hn_le : n ≤ 2 ^ k := Nat.le_pow_clog (by decide) n
    obtain ⟨G, hGb, hGe⟩ := exists_one_relaxed_sparse_large hk9 hn_gt hn_le
    refine ⟨G, hGb, ?_⟩
    have hlog_le : Real.logb 2 (n : ℝ) ≤ (k : ℝ) := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity)]
      rw [Real.rpow_natCast]
      exact_mod_cast hn_le
    have h4k_le : 4 * k ≤ 2 * n := by
      have h4k_pow : ∀ m : ℕ, 9 ≤ m → 4 * m ≤ 2 ^ (m - 1) := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => norm_num
        | succ m hm ih =>
          have hpow : 2 ^ (m + 1 - 1) = 2 * 2 ^ (m - 1) := by
            have : m + 1 - 1 = (m - 1) + 1 := by omega
            rw [this, pow_succ]; ring
          omega
      have := h4k_pow k hk9
      omega
    have hGe_real : (G.edgeSet.ncard : ℝ) ≤ 2 * (n : ℝ) - 4 * (k : ℝ) + 5 := by
      have hnat : G.edgeSet.ncard + 4 * k ≤ 2 * n + 5 := by omega
      have hcast : (G.edgeSet.ncard : ℝ) + 4 * (k : ℝ) ≤ 2 * (n : ℝ) + 5 := by exact_mod_cast hnat
      linarith
    linarith
  · obtain ⟨G, hGb, hGe, _⟩ := exists_grigni_peleg_graph hn
    refine ⟨G, hGb, ?_⟩
    have hlog_le8 : Real.logb 2 (n : ℝ) ≤ 8 := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity)]
      have hn_le256 : (n : ℝ) ≤ 256 := by exact_mod_cast (show n ≤ 256 by omega)
      linarith [show (2 : ℝ) ^ (8 : ℝ) = 256 by norm_num]
    have hGe_real : (G.edgeSet.ncard : ℝ) ≤ 2 * (n : ℝ) - 2 := by
      have hnat : G.edgeSet.ncard + 2 ≤ 2 * n := by omega
      have hcast : (G.edgeSet.ncard : ℝ) + 2 ≤ 2 * (n : ℝ) := by exact_mod_cast hnat
      linarith
    linarith

/-- Consequence of **Theorem 1.5**: `B(n, 1) ≤ 2 n - 4 log₂ n + O(1)` for all `n ≥ 1`. -/
theorem minBroadcastEdges_one_le :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      (minBroadcastEdges n 1 : ℝ) ≤ 2 * (n : ℝ) - 4 * Real.logb 2 (n : ℝ) + C := by
  obtain ⟨C, hC⟩ := exists_one_relaxed_sparse_graph
  refine ⟨C, fun n hn ↦ ?_⟩
  obtain ⟨G, hGb, hGe⟩ := hC n hn
  have hle : (minBroadcastEdges n 1 : ℝ) ≤ (G.edgeSet.ncard : ℝ) := by
    exact_mod_cast minBroadcastEdges_le G hGb
  linarith

/-- Consequence of **Theorem 1.5** (`main.tex:666`): the 1-relaxed overhead satisfies
`h(n, 1) ≤ n - 4 log₂ n + O(1)` for all `n ≥ 1`. -/
theorem broadcastOverhead_one_le :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      (broadcastOverhead n 1 : ℝ) ≤ (n : ℝ) - 4 * Real.logb 2 (n : ℝ) + C := by
  obtain ⟨C, hC⟩ := minBroadcastEdges_one_le
  refine ⟨C + 1, fun n hn ↦ ?_⟩
  have h1 := hC n hn
  have hdecomp := minBroadcastEdges_eq_add_overhead hn 1
  have hcast : (minBroadcastEdges n 1 : ℝ) = (n : ℝ) - 1 + (broadcastOverhead n 1 : ℝ) := by
    have h2 : ((minBroadcastEdges n 1 : ℕ) : ℝ) =
        ((n - 1 : ℕ) : ℝ) + (broadcastOverhead n 1 : ℝ) := by exact_mod_cast hdecomp
    rw [Nat.cast_sub hn, Nat.cast_one] at h2
    exact h2
  linarith

end Papers.arxiv_2607_07260
