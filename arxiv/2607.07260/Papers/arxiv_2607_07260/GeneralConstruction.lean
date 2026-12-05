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
public import Papers.arxiv_2607_07260.Asymptotics
public import Papers.arxiv_2607_07260.OneRelaxed

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Relaxed Broadcast Construction, Repaired Section 2 Bounds, and Witnesses

Formalizes the core-plus-truncated-binomial-trees construction of Section 2 (`main.tex:319-460`)
of Fraigniaud and Harutyunyan, *Sparse Relaxed Broadcast Graphs* (`arXiv:2607.07260`), together
with:

1. The sharp repaired general upper bound obtained by combining the Section 2 construction with
   the true asymptotics `F(s) = Θ(φ^s / √s)` from `Asymptotics.lean` (in place of the refuted
   `F(s) = (1 ± o(1)) φ^s` assertion of Lemma 2.1): for every `ε ∈ (0, α)`, `n`-node graphs with
   broadcast time at most `(1 + ε) log₂ n` and
   `n + O(n^{1 - ε / α} (log₂ n)^{1 / (2 (1 - log₂ φ))})` edges.
2. The sharp repaired broadcast-cost upper bound
   `cost(n) ≤ n log₂ n + α n log₂ log₂ n + ((1 + α) / 2) n log₂ log₂ log₂ n + O(n)`,
   in particular `cost(n) ≤ n log₂ n + O(n log log n)` (`main.tex:282`).
3. A small-`n` counterexample (`n = 3`, `ε = 1 / 10 ∈ (0, α)`) showing why `n ≥ N_ε` is needed
   for `b(G) ≤ (1 + ε) log₂ n`.
4. Explicit non-vacuity and sharpness witnesses, including the 8-node subtree of `B_4` with
   exactly 2 leaves (`main.tex:504, 536`).

## Main definitions

- `coreGraph`: the `2^(d-1)`-node core graph (`B_{d-1}` plus star to root `∅`, `main.tex:355-372`).

## Main results

- `ncard_edgeSet_coreGraph_le`, `canBroadcastIn_coreGraph`
- `exists_core_truncated_graph`: general parameterized Section 2 construction (`main.tex:330-458`).
- `exists_sparse_relaxed_graph_repaired`: repaired general upper bound using `F(s) = Θ(φ^s / √s)`.
- `minBroadcastCost_repaired_upper_bound`, `minBroadcastCost_le_n_log_add_O_n_log_log`
- `not_exists_graph_three_broadcastTime_le`
- `exists_nondegenerate_subtree_B4_two_leaves`, `exists_nondegenerate_one_relaxed_witness`
-/

public section

namespace Papers.arxiv_2607_07260

/-! ### Pruned Truncated Binomial Subtrees and Core Graph (`main.tex:355-372`) -/

/-- Transporting a graph across an equivalence preserves `CanBroadcastIn` and edge count. -/
private theorem transport_graph_to_fin {V : Type*} {n : ℕ}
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

/-- Pruning the truncated Binomial tree `B_k^{\le m}` to any size `1 ≤ r ≤ f(k + m, m)` yields
a rooted subtree set `U` of cardinality `r` whose vertices all have distance at most `m` from `∅`
(`main.tex:449-450`). -/
theorem exists_pruned_truncatedBinomialTree_set {k m r : ℕ} (hr1 : 1 ≤ r)
    (hr2 : r ≤ truncBinomCount (k + m) m) :
    ∃ U : Finset (Finset (Fin k)),
      U.card = r ∧
      IsRootedSubtreeSet (U : Set (Finset (Fin k))) ∧
      ∀ S ∈ U, S.card ≤ m := by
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
  have hball0 : (ball 0).card = 1 := by simp [hball_card 0]
  have hballm : (ball m).card = truncBinomCount (k + m) m := by
    rw [hball_card m, truncBinomCount_eq, Nat.add_sub_cancel]
  let valid := (Finset.range (m + 1)).filter (fun d ↦ (ball d).card ≤ r)
  have h0valid : 0 ∈ valid :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos m), by omega⟩
  let d₀ := valid.max' ⟨0, h0valid⟩
  have hd₀_mem : d₀ ∈ valid := Finset.max'_mem valid ⟨0, h0valid⟩
  have hd₀_le_m : d₀ ≤ m :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hd₀_mem).1)
  have hd₀_card : (ball d₀).card ≤ r := (Finset.mem_filter.mp hd₀_mem).2
  by_cases heq : (ball d₀).card = r
  · refine ⟨ball d₀, heq, ?_, fun S hS ↦ (Finset.mem_filter.mp hS).2.trans hd₀_le_m⟩
    exact
      { empty_mem := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
        erase_min'_mem := by
          intro S hS hne
          have hcard : S.card ≤ d₀ := (Finset.mem_filter.mp hS).2
          have her : (S.erase (S.min' hne)).card = S.card - 1 :=
            Finset.card_erase_of_mem (Finset.min'_mem S hne)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩ }
  · have hd₀_lt_m : d₀ < m := by
      by_contra hge
      have hdm : d₀ = m := by omega
      rw [hdm, hballm] at heq hd₀_card
      omega
    have hsucc_gt : r < (ball (d₀ + 1)).card := by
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
      Finset.exists_subset_card_eq (show r - (ball d₀).card ≤ layer.card by omega)
    refine ⟨ball d₀ ∪ A, ?_, ?_, ?_⟩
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
    · intro S hS
      rcases Finset.mem_union.mp hS with h1 | h2
      · have := (Finset.mem_filter.mp h1).2; omega
      · have := (Finset.mem_powersetCard.mp (hAsub h2)).2; omega

/-- The `2^(d-1)`-node core graph `C_d` of Section 2 (`main.tex:355-372`): the Binomial tree
`B_{d-1}` augmented with edges connecting its root `∅` to every other vertex. -/
def coreGraph (d : ℕ) : SimpleGraph (Finset (Fin (d - 1))) :=
  binomialTree (d - 1) ⊔
    { Adj := fun u v ↦ (u ≠ ∅ ∧ v = ∅) ∨ (v ≠ ∅ ∧ u = ∅)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨by
        intro u h
        rcases h with ⟨hne, heq⟩ | ⟨hne, heq⟩ <;> exact hne heq⟩ }

/-- Adjacency characterization for `coreGraph d`. -/
theorem coreGraph_adj_iff {d : ℕ} {u v : Finset (Fin (d - 1))} :
    (coreGraph d).Adj u v ↔
      (binomialTree (d - 1)).Adj u v ∨ (u ≠ ∅ ∧ v = ∅) ∨ (v ≠ ∅ ∧ u = ∅) := by
  rfl

/-- The core graph `C_d` has at most `2 * (2^(d - 1) - 1)` edges (`main.tex:369`). -/
theorem ncard_edgeSet_coreGraph_le (d : ℕ) :
    (coreGraph d).edgeSet.ncard ≤ 2 * (2 ^ (d - 1) - 1) := by
  classical
  let star : SimpleGraph (Finset (Fin (d - 1))) :=
    { Adj := fun u v ↦ (u ≠ ∅ ∧ v = ∅) ∨ (v ≠ ∅ ∧ u = ∅)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨by
        intro u h
        rcases h with ⟨hne, heq⟩ | ⟨hne, heq⟩ <;> exact hne heq⟩ }
  have hB_edges : (binomialTree (d - 1)).edgeSet.ncard ≤ 2 ^ (d - 1) - 1 := by
    have htree := binomialTree_isTree (d - 1)
    have hnc := htree.ncard_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, card_binomialTree_vertices] at hnc
    omega
  have hstar_edges : star.edgeSet.ncard ≤ 2 ^ (d - 1) - 1 := by
    let nonEmpty := (Finset.univ : Finset (Finset (Fin (d - 1)))).erase ∅
    let f : Finset (Fin (d - 1)) → Sym2 (Finset (Fin (d - 1))) := fun u ↦ s(u, ∅)
    have hsub : star.edgeFinset ⊆ nonEmpty.image f := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : star.Adj u v := SimpleGraph.mem_edgeFinset.mp he
        rcases hadj with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
        · exact Finset.mem_image.mpr ⟨u, Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩, rfl⟩
        · exact Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩, Sym2.eq_swap⟩
    have hncard : star.edgeSet.ncard = star.edgeFinset.card := by
      rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
    rw [hncard]
    calc star.edgeFinset.card
        ≤ (nonEmpty.image f).card := Finset.card_le_card hsub
      _ ≤ nonEmpty.card := Finset.card_image_le
      _ = (Finset.univ : Finset (Finset (Fin (d - 1)))).card - 1 :=
          Finset.card_erase_of_mem (Finset.mem_univ _)
      _ = 2 ^ (d - 1) - 1 := by rw [Finset.card_univ, card_binomialTree_vertices]
  have hunion : (coreGraph d).edgeSet = (binomialTree (d - 1)).edgeSet ∪ star.edgeSet :=
    SimpleGraph.edgeSet_sup (binomialTree (d - 1)) star
  have hle := (hunion ▸ Set.ncard_union_le (binomialTree (d - 1)).edgeSet star.edgeSet :
    (coreGraph d).edgeSet.ncard ≤ (binomialTree (d - 1)).edgeSet.ncard + star.edgeSet.ncard)
  omega

/-- The core graph `C_d` (`d ≥ 1`) broadcasts from every vertex in at most `d` rounds
(`main.tex:371`). -/
theorem canBroadcastIn_coreGraph {d : ℕ} (hd : 1 ≤ d) :
    CanBroadcastIn (coreGraph d) d := by
  rw [canBroadcastIn_iff]
  intro u
  have hroot : CanBroadcastFromIn (coreGraph d) ∅ (d - 1) :=
    (canBroadcastFromIn_binomialTree_empty (d - 1)).mono_graph le_sup_left
  by_cases hu : u = ∅
  · subst hu
    exact hroot.mono_rounds (by omega)
  · have hadj : (coreGraph d).Adj u ∅ := Or.inr (Or.inl ⟨hu, rfl⟩)
    have h1 := canBroadcastFromIn_of_adj hadj hroot
    rwa [Nat.sub_add_cancel hd] at h1

/-! ### Core + Pruned Truncated Binomial Trees (`main.tex:330-458`) -/

/-- General Section 2 construction (`main.tex:330-379, 445-458`): for any `d ≥ 1`, `k, m : ℕ`,
and `n` with `2^(d - 1) ≤ n ≤ 2^(d - 1) * f(k + m, m)`, there exists an `n`-node graph with
broadcast time at most `m + d + k` and at most `n + 2^(d - 1) - 2` (in particular `≤ n + 2^d`)
edges. -/
theorem exists_core_truncated_graph {d k m n : ℕ} (hd : 1 ≤ d)
    (hn1 : 2 ^ (d - 1) ≤ n) (hn2 : n ≤ 2 ^ (d - 1) * truncBinomCount (k + m) m) :
    ∃ G : SimpleGraph (Fin n),
      broadcastTime G ≤ ((m + d + k : ℕ) : ℕ∞) ∧
      G.edgeSet.ncard ≤ n + 2 ^ (d - 1) - 2 := by
  classical
  let ν := 2 ^ (d - 1)
  have hν_pos : 0 < ν := Nat.two_pow_pos (d - 1)
  let eCore : Finset (Fin (d - 1)) ≃ Fin ν :=
    Fintype.equivFinOfCardEq (card_binomialTree_vertices (d - 1))
  let q := n / ν
  let rem := n % ν
  have hrem_lt : rem < ν := Nat.mod_lt n hν_pos
  have hdiv_mod : q * ν + rem = n := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod n ν
  have hn2' : n ≤ ν * truncBinomCount (k + m) m := hn2
  let sz : Finset (Fin (d - 1)) → ℕ := fun u ↦ if (eCore u).val < rem then q + 1 else q
  have hsz_ge1 : ∀ u, 1 ≤ sz u := by
    intro u
    have hq1 : 1 ≤ q := Nat.div_pos hn1 hν_pos
    simp only [sz]
    split_ifs <;> omega
  have hsz_le : ∀ u, sz u ≤ truncBinomCount (k + m) m := by
    intro u
    simp only [sz]
    split_ifs with hlt
    · have hrem_pos : 0 < rem := by omega
      have hmul : q * ν < ν * truncBinomCount (k + m) m := by omega
      have hq_lt : q < truncBinomCount (k + m) m := by nlinarith
      omega
    · have hmul : q * ν ≤ ν * truncBinomCount (k + m) m := by omega
      nlinarith
  have hsum_sz : ∑ u : Finset (Fin (d - 1)), sz u = n := by
    have h1 : ∑ u : Finset (Fin (d - 1)), sz u =
        ∑ i : Fin ν, if i.val < rem then q + 1 else q := by
      exact Equiv.sum_comp eCore (fun i : Fin ν ↦ if i.val < rem then q + 1 else q)
    rw [h1, Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
    have hcard_lt : (Finset.univ.filter (fun i : Fin ν ↦ i.val < rem)).card = rem := by
      have hbij : Finset.univ.filter (fun i : Fin ν ↦ i.val < rem) =
          (Finset.range rem).attach.image
            (fun x ↦ (⟨x.1, lt_trans (Finset.mem_range.mp x.2) hrem_lt⟩ : Fin ν)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        exact ⟨fun hi ↦ ⟨i.val, hi, rfl⟩, fun ⟨x, hx, heq⟩ ↦ heq ▸ hx⟩
      rw [hbij, Finset.card_image_of_injective]
      · rw [Finset.card_attach, Finset.card_range]
      · intro a b hab
        exact Subtype.ext (congrArg Fin.val hab)
    have hcard_ge : (Finset.univ.filter (fun i : Fin ν ↦ ¬ i.val < rem)).card = ν - rem := by
      have hadd := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin ν))) (p := fun i : Fin ν ↦ i.val < rem)
      rw [Finset.card_univ, Fintype.card_fin, hcard_lt] at hadd
      omega
    rw [hcard_lt, hcard_ge]
    have hmul : rem * (q + 1) + (ν - rem) * q = q * ν + rem := by
      zify [hrem_lt.le]
      ring
    omega
  -- Choose a pruned truncated Binomial subtree `T u` of size `sz u` for each core vertex `u`.
  let T : Finset (Fin (d - 1)) → Finset (Finset (Fin k)) := fun u ↦
    Classical.choose (exists_pruned_truncatedBinomialTree_set (hsz_ge1 u) (hsz_le u))
  have hT_card : ∀ u, (T u).card = sz u := fun u ↦
    (Classical.choose_spec (exists_pruned_truncatedBinomialTree_set (hsz_ge1 u) (hsz_le u))).1
  have hT_tree : ∀ u, IsRootedSubtreeSet (T u : Set (Finset (Fin k))) := fun u ↦
    (Classical.choose_spec (exists_pruned_truncatedBinomialTree_set (hsz_ge1 u) (hsz_le u))).2.1
  have hT_depth : ∀ u, ∀ S ∈ T u, S.card ≤ m := fun u ↦
    (Classical.choose_spec (exists_pruned_truncatedBinomialTree_set (hsz_ge1 u) (hsz_le u))).2.2
  -- Vertex type `V = Σ u, T u`.
  let V := Σ u : Finset (Fin (d - 1)), (T u : Set (Finset (Fin k)))
  have hcardV : Fintype.card V = n := by
    simp only [V, Fintype.card_sigma, Finset.coe_sort_coe, Fintype.card_coe, hT_card, hsum_sz]
  -- Define `treePart`, `corePart`, and `G0 = treePart ⊔ corePart`.
  let treePart : SimpleGraph V :=
    { Adj := fun x y ↦ x.1 = y.1 ∧ (binomialTree k).Adj x.2.1 y.2.1
      symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
      loopless := ⟨fun _ ⟨_, h2⟩ ↦ (binomialTree k).loopless.irrefl _ h2⟩ }
  let corePart : SimpleGraph V :=
    { Adj := fun x y ↦ x.2.1 = ∅ ∧ y.2.1 = ∅ ∧ (coreGraph d).Adj x.1 y.1
      symm := ⟨fun _ _ ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3.symm⟩⟩
      loopless := ⟨fun _ ⟨_, _, h3⟩ ↦ (coreGraph d).loopless.irrefl _ h3⟩ }
  let G0 : SimpleGraph V := treePart ⊔ corePart
  -- Bound `treePart.edgeSet.ncard ≤ n - ν`.
  have htree_edges : treePart.edgeSet.ncard ≤ n - ν := by
    let nonRootV : Finset V := Finset.univ.filter (fun x : V ↦ x.2.1 ≠ ∅)
    let rootV : Finset V := Finset.univ.filter (fun x : V ↦ x.2.1 = ∅)
    have hroot_card : rootV.card = ν := by
      have hbij : rootV =
          (Finset.univ : Finset (Finset (Fin (d - 1)))).image
            (fun u ↦ (⟨u, ⟨∅, (hT_tree u).empty_mem⟩⟩ : V)) := by
        ext x
        simp only [rootV, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hx0
          exact ⟨x.1, Sigma.ext rfl (heq_of_eq (Subtype.ext hx0.symm))⟩
        · rintro ⟨u, rfl⟩
          rfl
      rw [hbij, Finset.card_image_of_injective]
      · rw [Finset.card_univ, card_binomialTree_vertices]
      · intro u₁ u₂ h
        exact congrArg Sigma.fst h
    have hnonRoot_card : nonRootV.card = n - ν := by
      have hadd := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset V)) (p := fun x : V ↦ x.2.1 = ∅)
      change rootV.card + nonRootV.card = (Finset.univ : Finset V).card at hadd
      rw [Finset.card_univ, hcardV, hroot_card] at hadd
      omega
    let parentEdge : {x : V // x ∈ nonRootV} → Sym2 V := fun x ↦
      have hne : x.1.2.1.Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr (Finset.mem_filter.mp x.2).2
      s(x.1, ⟨x.1.1, ⟨x.1.2.1.erase (x.1.2.1.min' hne),
        (hT_tree x.1.1).erase_min'_mem x.1.2.1 x.1.2.2 hne⟩⟩)
    have hsub : treePart.edgeFinset ⊆ nonRootV.attach.image parentEdge := by
      intro e he
      induction e using Sym2.ind with
      | _ x y =>
        obtain ⟨hu, hadj⟩ : x.1 = y.1 ∧ (binomialTree k).Adj x.2.1 y.2.1 :=
          SimpleGraph.mem_edgeFinset.mp he
        rcases binomialTree_adj_iff.mp hadj with hxy | hyx
        · obtain ⟨hyne, hxpar⟩ := isBinomialParent_iff_erase_min'.mp hxy
          have hy_nr : y ∈ nonRootV :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyne.ne_empty⟩
          refine Finset.mem_image.mpr ⟨⟨y, hy_nr⟩, Finset.mem_attach _ _, ?_⟩
          have hxeq : (⟨y.1, ⟨y.2.1.erase (y.2.1.min' hyne),
              (hT_tree y.1).erase_min'_mem y.2.1 y.2.2 hyne⟩⟩ : V) = x := by
            rcases x with ⟨u₁, ⟨S₁, hS₁⟩⟩
            rcases y with ⟨u₂, ⟨S₂, hS₂⟩⟩
            dsimp only at hu hxpar ⊢
            subst hu
            exact Sigma.ext rfl (heq_of_eq (Subtype.ext hxpar.symm))
          simpa only [parentEdge, hxeq] using Sym2.eq_swap
        · obtain ⟨hxne, hypar⟩ := isBinomialParent_iff_erase_min'.mp hyx
          have hx_nr : x ∈ nonRootV :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxne.ne_empty⟩
          refine Finset.mem_image.mpr ⟨⟨x, hx_nr⟩, Finset.mem_attach _ _, ?_⟩
          have hyeq : (⟨x.1, ⟨x.2.1.erase (x.2.1.min' hxne),
              (hT_tree x.1).erase_min'_mem x.2.1 x.2.2 hxne⟩⟩ : V) = y := by
            rcases x with ⟨u₁, ⟨S₁, hS₁⟩⟩
            rcases y with ⟨u₂, ⟨S₂, hS₂⟩⟩
            dsimp only at hu hypar ⊢
            subst hu
            exact Sigma.ext rfl (heq_of_eq (Subtype.ext hypar.symm))
          simp only [parentEdge, hyeq]
    have hncard : treePart.edgeSet.ncard = treePart.edgeFinset.card := by
      rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
    rw [hncard]
    calc treePart.edgeFinset.card
        ≤ (nonRootV.attach.image parentEdge).card := Finset.card_le_card hsub
      _ ≤ nonRootV.attach.card := Finset.card_image_le
      _ = nonRootV.card := Finset.card_attach
      _ = n - ν := hnonRoot_card
  -- Bound `corePart.edgeSet.ncard ≤ 2 * (ν - 1)`.
  have hcore_edges : corePart.edgeSet.ncard ≤ 2 * (ν - 1) := by
    let liftCore : Finset (Fin (d - 1)) → V := fun u ↦ ⟨u, ⟨∅, (hT_tree u).empty_mem⟩⟩
    have hsub : corePart.edgeFinset ⊆ (coreGraph d).edgeFinset.image (Sym2.map liftCore) := by
      intro e he
      induction e using Sym2.ind with
      | _ x y =>
        obtain ⟨hx0, hy0, hadj⟩ : x.2.1 = ∅ ∧ y.2.1 = ∅ ∧ (coreGraph d).Adj x.1 y.1 :=
          SimpleGraph.mem_edgeFinset.mp he
        refine Finset.mem_image.mpr ⟨s(x.1, y.1), SimpleGraph.mem_edgeFinset.mpr hadj, ?_⟩
        have hx_eq : liftCore x.1 = x := Sigma.ext rfl (heq_of_eq (Subtype.ext hx0.symm))
        have hy_eq : liftCore y.1 = y := Sigma.ext rfl (heq_of_eq (Subtype.ext hy0.symm))
        change s(liftCore x.1, liftCore y.1) = s(x, y)
        rw [hx_eq, hy_eq]
    have hncard : corePart.edgeSet.ncard = corePart.edgeFinset.card := by
      rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
    have hcore_ncard : (coreGraph d).edgeSet.ncard = (coreGraph d).edgeFinset.card := by
      rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
    rw [hncard]
    calc corePart.edgeFinset.card
        ≤ ((coreGraph d).edgeFinset.image (Sym2.map liftCore)).card := Finset.card_le_card hsub
      _ ≤ (coreGraph d).edgeFinset.card := Finset.card_image_le
      _ = (coreGraph d).edgeSet.ncard := hcore_ncard.symm
      _ ≤ 2 * (ν - 1) := ncard_edgeSet_coreGraph_le d
  -- Combine edge bounds: `|E(G0)| ≤ n + ν - 2`.
  have hG0_edges : G0.edgeSet.ncard ≤ n + ν - 2 := by
    have hunion : G0.edgeSet = treePart.edgeSet ∪ corePart.edgeSet :=
      SimpleGraph.edgeSet_sup treePart corePart
    have hle := (hunion ▸ Set.ncard_union_le treePart.edgeSet corePart.edgeSet :
      G0.edgeSet.ncard ≤ treePart.edgeSet.ncard + corePart.edgeSet.ncard)
    omega
  -- Prove `CanBroadcastIn G0 (m + d + k)`.
  have hG0_bc : CanBroadcastIn G0 (m + d + k) := by
    rw [canBroadcastIn_iff]
    intro x₀
    -- Phase 1: parent walk from `x₀` to its core vertex `⟨x₀.1, ∅⟩` of length `x₀.2.1.card ≤ m`.
    have hex_walk : ∀ (u : Finset (Fin (d - 1))) (c : ℕ) (S : (T u : Set (Finset (Fin k)))),
        S.1.card = c →
        ∃ p : G0.Walk ⟨u, S⟩ ⟨u, ⟨∅, (hT_tree u).empty_mem⟩⟩, p.length = c := by
      intro u c
      induction c with
      | zero =>
        intro S hS
        have heq : S = ⟨∅, (hT_tree u).empty_mem⟩ := Subtype.ext (Finset.card_eq_zero.mp hS)
        subst heq
        exact ⟨SimpleGraph.Walk.nil, rfl⟩
      | succ c ih =>
        intro S hS
        have hne : S.1.Nonempty := Finset.card_pos.mp (by omega)
        let pS : (T u : Set (Finset (Fin k))) :=
          ⟨S.1.erase (S.1.min' hne), (hT_tree u).erase_min'_mem S.1 S.2 hne⟩
        have hpcard : pS.1.card = c := by
          have := Finset.card_erase_of_mem (Finset.min'_mem S.1 hne)
          change (S.1.erase (S.1.min' hne)).card = c
          omega
        obtain ⟨q, hq⟩ := ih pS hpcard
        have hadj : G0.Adj ⟨u, S⟩ ⟨u, pS⟩ :=
          Or.inl ⟨rfl, binomialTree_adj_iff.mpr (Or.inr (isBinomialParent_erase_min' hne))⟩
        exact ⟨SimpleGraph.Walk.cons hadj q, by simp [hq]⟩
    obtain ⟨walk1, hwalk1⟩ := hex_walk x₀.1 x₀.2.1.card x₀.2 rfl
    obtain ⟨P₁, hP₁⟩ := exists_protocol_informed_of_walk walk1
    have hP₁_m : (⟨x₀.1, ⟨∅, (hT_tree x₀.1).empty_mem⟩⟩ : V) ∈ P₁.informed m := by
      rw [hwalk1] at hP₁
      exact P₁.informed_mono (hT_depth x₀.1 x₀.2.1 x₀.2.2) hP₁
    -- Phase 2: broadcast across the core in `d` rounds.
    obtain ⟨Pcore, hPcore⟩ :=
      canBroadcastFromIn_iff.mp (canBroadcastIn_iff.mp (canBroadcastIn_coreGraph hd) x₀.1)
    have hPcore' : ∀ u, u ∈ Pcore.informed d := (Pcore.completesIn_iff).mp hPcore
    let P₂ : BroadcastProtocol G0 ⟨x₀.1, ⟨∅, (hT_tree x₀.1).empty_mem⟩⟩ :=
      { call := fun r x ↦
          if x.2.1 = ∅ then
            match Pcore.call r x.1 with
            | none => none
            | some v => some ⟨v, ⟨∅, (hT_tree v).empty_mem⟩⟩
          else none
        adj_of_call := fun r x y h ↦ by
          split_ifs at h with hx0
          cases hc : Pcore.call r x.1 with
          | none => simp [hc] at h
          | some v =>
            simp only [hc] at h
            cases h
            exact Or.inr ⟨hx0, rfl, Pcore.adj_of_call r x.1 v hc⟩ }
    have hP₂_inf : ∀ r u, u ∈ Pcore.informed r →
        (⟨u, ⟨∅, (hT_tree u).empty_mem⟩⟩ : V) ∈ P₂.informed r := by
      intro r
      induction r with
      | zero =>
        intro u hu
        have heq : u = x₀.1 := (Pcore.mem_informed_zero_iff).mp hu
        subst heq
        exact (P₂.mem_informed_zero_iff).mpr rfl
      | succ r ih =>
        intro u hu
        rw [P₂.mem_informed_succ_iff]
        rcases (Pcore.mem_informed_succ_iff).mp hu with hprev | ⟨w, hw, hwu⟩
        · exact Or.inl (ih u hprev)
        · refine Or.inr ⟨⟨w, ⟨∅, (hT_tree w).empty_mem⟩⟩, ih w hw, ?_⟩
          simp [P₂, hwu]
    let P₁₂ := P₁.splice m P₂
    have hcore_inf : ∀ u : Finset (Fin (d - 1)),
        (⟨u, ⟨∅, (hT_tree u).empty_mem⟩⟩ : V) ∈ P₁₂.informed (m + d) := fun u ↦
      P₁.informed_subset_splice hP₁_m P₂ d (hP₂_inf d u (hPcore' u))
    -- Phase 3: broadcast simultaneously in all pending trees `T u` in `k` rounds.
    let callQ : ℕ → V → Option V := fun round x ↦
      if round < m + d then P₁₂.call round x
      else if h : round - (m + d) < k then
        let j : Fin k := ⟨k - 1 - (round - (m + d)), by omega⟩
        if h1 : (∀ i ∈ x.2.1, j < i) ∧ insert j x.2.1 ∈ T x.1 then
          some ⟨x.1, ⟨insert j x.2.1, h1.2⟩⟩
        else none
      else none
    let Q : BroadcastProtocol G0 x₀ :=
      { call := callQ
        adj_of_call := fun round x y h ↦ by
          simp only [callQ] at h
          split_ifs at h with hlt hrem h1
          · exact P₁₂.adj_of_call round x y h
          · cases h
            exact Or.inl ⟨rfl, binomialTree_adj_iff.mpr
              (Or.inl (isBinomialParent_iff.mpr
                ⟨⟨k - 1 - (round - (m + d)), by omega⟩, h1.1, rfl⟩))⟩ }
    have hQ_pre : ∀ r ≤ m + d, Q.informed r = P₁₂.informed r := by
      intro r hr
      induction r with
      | zero =>
        ext x
        rw [Q.mem_informed_zero_iff, P₁₂.mem_informed_zero_iff]
      | succ r ih =>
        ext x
        rw [Q.mem_informed_succ_iff, P₁₂.mem_informed_succ_iff, ih (by omega)]
        have hlt : r < m + d := by omega
        have hcall : ∀ w, Q.call r w = P₁₂.call r w := fun w ↦ by
          simp only [Q, callQ, hlt, ↓reduceIte]
        simp only [hcall]
    have hinv : ∀ t ≤ k, ∀ x : V,
        (∀ i ∈ x.2.1, k - t ≤ i.val) → x ∈ Q.informed (m + d + t) := by
      intro t ht
      induction t with
      | zero =>
        intro x hx
        have hx0 : x.2.1 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ by
          have := hx i hi
          have := i.isLt
          omega
        have heq : x = ⟨x.1, ⟨∅, (hT_tree x.1).empty_mem⟩⟩ :=
          Sigma.ext rfl (heq_of_eq (Subtype.ext hx0))
        rw [Nat.add_zero, hQ_pre (m + d) le_rfl, heq]
        exact hcore_inf x.1
      | succ t ih =>
        intro x hx
        let j : Fin k := ⟨k - 1 - t, by omega⟩
        by_cases hj : j ∈ x.2.1
        · have hne : x.2.1.Nonempty := ⟨j, hj⟩
          have hmin : x.2.1.min' hne = j := by
            refine le_antisymm (Finset.min'_le _ _ hj) ?_
            rw [Finset.le_min'_iff]
            intro i hi
            have := hx i hi
            change k - 1 - t ≤ i.val
            omega
          let p := x.2.1.erase j
          have hpT : p ∈ T x.1 := Finset.mem_coe.mp
            (by simpa only [p, ← hmin] using (hT_tree x.1).erase_min'_mem x.2.1 x.2.2 hne)
          have hp_gt : ∀ i ∈ p, j < i := by
            intro i hi
            have hiS := Finset.mem_of_mem_erase hi
            have hine := Finset.ne_of_mem_erase hi
            exact lt_of_le_of_ne (hmin ▸ Finset.min'_le _ _ hiS) hine.symm
          have hp_inf : (⟨x.1, ⟨p, hpT⟩⟩ : V) ∈ Q.informed (m + d + t) := by
            refine ih (by omega) ⟨x.1, ⟨p, hpT⟩⟩ fun i hi ↦ ?_
            have hlt : j < i := hp_gt i hi
            have hv : k - 1 - t < i.val := hlt
            omega
          have hins : insert j p = x.2.1 := Finset.insert_erase hj
          rw [show m + d + (t + 1) = (m + d + t) + 1 by omega, Q.mem_informed_succ_iff]
          refine Or.inr ⟨⟨x.1, ⟨p, hpT⟩⟩, hp_inf, ?_⟩
          have hnot_pre : ¬ (m + d + t < m + d) := by omega
          have hrem : m + d + t - (m + d) < k := by omega
          have hjeq : (⟨k - 1 - (m + d + t - (m + d)), by omega⟩ : Fin k) = j :=
            Fin.ext (by simp [j])
          have hcond : (∀ i ∈ p, (⟨k - 1 - (m + d + t - (m + d)), by omega⟩ : Fin k) < i) ∧
              insert (⟨k - 1 - (m + d + t - (m + d)), by omega⟩ : Fin k) p ∈ T x.1 :=
            ⟨by simpa only [hjeq] using hp_gt, by rw [hjeq, hins]; exact x.2.2⟩
          change callQ (m + d + t) ⟨x.1, ⟨p, hpT⟩⟩ = some x
          dsimp only [callQ]
          split_ifs
          exact congrArg some
            (Sigma.ext rfl (heq_of_eq (Subtype.ext (by dsimp only; rw [hjeq, hins]))))
        · have hx_prev : x ∈ Q.informed (m + d + t) := by
            refine ih (by omega) x fun i hi ↦ ?_
            have hge := hx i hi
            have hine : i.val ≠ k - 1 - t := fun h ↦ hj (Fin.ext (show i.val = j.val from h) ▸ hi)
            omega
          rw [show m + d + (t + 1) = (m + d + t) + 1 by omega, Q.mem_informed_succ_iff]
          exact Or.inl hx_prev
    exact canBroadcastFromIn_iff.mpr
      ⟨Q, (Q.completesIn_iff).mpr fun x ↦ hinv k le_rfl x (fun _ _ ↦ by omega)⟩
  let eFin : V ≃ Fin n := Fintype.equivFinOfCardEq hcardV
  obtain ⟨G, hGbc, hGedges⟩ := transport_graph_to_fin G0 eFin
  exact ⟨G, broadcastTime_le_coe_iff.mpr (hGbc (m + d + k) hG0_bc), hGedges ▸ hG0_edges⟩

/-! ### Logarithmic Helpers for Repaired Section 2 Bounds -/

/-- For every `δ > 0`, `log₂ x ≤ δ x + B` for a constant `B` and all `x > 0`. -/
private theorem real_logb_two_le_linear {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℝ, ∀ x : ℝ, 0 < x → Real.logb 2 x ≤ δ * x + B := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let a : ℝ := δ * Real.log 2
  have ha : 0 < a := mul_pos hδ hlog2
  refine ⟨(-1 - Real.log a) / Real.log 2, fun x hx ↦ ?_⟩
  have h1 : Real.log (a * x) ≤ a * x - 1 := Real.log_le_sub_one_of_pos (mul_pos ha hx)
  rw [Real.log_mul ha.ne' hx.ne'] at h1
  have h2 : Real.log x ≤ a * x + (-1 - Real.log a) := by linarith
  calc Real.logb 2 x = Real.log x / Real.log 2 := rfl
    _ ≤ (a * x + (-1 - Real.log a)) / Real.log 2 := div_le_div_of_nonneg_right h2 hlog2.le
    _ = δ * x + (-1 - Real.log a) / Real.log 2 := by
        simp only [a]; field_simp [hlog2.ne']

/-- Conversion identity `φ ^ s = 2 ^ (s * log₂ φ)`. -/
private theorem goldenRatio_pow_eq_two_rpow (s : ℕ) :
    Real.goldenRatio ^ s = (2 : ℝ) ^ ((s : ℝ) * Real.logb 2 Real.goldenRatio) := by
  rw [← Real.rpow_natCast, mul_comm, Real.rpow_mul (by norm_num),
    Real.rpow_logb (by norm_num) (by norm_num) Real.goldenRatio_pos]

/-! ### Repaired General Upper Bound and Broadcast Cost Bound -/

/-- Repaired Section 2 general upper bound (incorporating the true asymptotics `F(s) = Θ(φ^s / √s)`
in place of the refuted `F(s) = (1 ± o(1)) φ^s` assertion of Lemma 2.1):
for every `ε ∈ (0, α)`, there exist `C > 0` and `N ≥ 2` such that every `n ≥ N` admits an
`n`-node graph `G` with broadcast time at most `(1 + ε) log₂ n` and at most
`n + C · n^{1 - ε / α} · (log₂ n)^{1 / (2 (1 - log₂ φ))}` edges. -/
theorem exists_sparse_relaxed_graph_repaired {ε : ℝ} (hε0 : 0 < ε) (hεa : ε < goldenAlpha) :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ 2 ≤ N ∧ ∀ n ≥ N,
      ∃ (G : SimpleGraph (Fin n)) (t : ℕ),
        broadcastTime G ≤ (t : ℕ∞) ∧
        (t : ℝ) ≤ (1 + ε) * Real.logb 2 (n : ℝ) ∧
        (G.edgeSet.ncard : ℝ) ≤
          (n : ℝ) + C * (n : ℝ) ^ (1 - ε / goldenAlpha) *
            (Real.logb 2 (n : ℝ)) ^ (1 / (2 * (1 - Real.logb 2 Real.goldenRatio))) := by
  obtain ⟨c₁, hc₁_pos, hF_lower⟩ := maxTruncBinom_lower_bound
  have hlogφ_pos : 0 < Real.logb 2 Real.goldenRatio := logb_two_goldenRatio_pos
  have hlogφ_lt1 : Real.logb 2 Real.goldenRatio < 1 := logb_two_goldenRatio_lt_one
  have h1m_pos : 0 < 1 - Real.logb 2 Real.goldenRatio := by linarith
  have hα_pos : 0 < goldenAlpha := goldenAlpha_pos
  have hexp_pos : 0 < 1 - ε / goldenAlpha := by
    have : ε / goldenAlpha < 1 := (div_lt_one hα_pos).mpr hεa
    linarith
  have hratio_pos : 0 < ε / goldenAlpha := div_pos hε0 hα_pos
  let γ : ℝ := 1 / (2 * (1 - Real.logb 2 Real.goldenRatio))
  have hγ_pos : 0 < γ := by positivity
  let B : ℝ := 1 + Real.logb 2 Real.goldenRatio - Real.logb 2 c₁ +
    (1 / 2 : ℝ) * Real.logb 2 (1 + ε)
  let B' : ℝ := B / (1 - Real.logb 2 Real.goldenRatio)
  -- Bound `γ * log₂ L ≤ (ε / (2 α)) * L + M` for all `L > 0`.
  obtain ⟨M₀, hM₀⟩ := real_logb_two_le_linear (δ := (ε / goldenAlpha) / (2 * γ)) (by positivity)
  let Lmin : ℝ := max 4 (max (2 * (γ * M₀ + |B'| + 3) / (ε / goldenAlpha))
    (max ((|B'| + 2) / (1 - ε / goldenAlpha)) (2 / ε)))
  let N : ℕ := max 16 (2 ^ (Nat.ceil Lmin))
  refine ⟨(2 : ℝ) ^ (B' + 1), N, by positivity, by omega, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 16 ≤ n := le_trans (le_max_left _ _) hn
    positivity
  let L : ℝ := Real.logb 2 (n : ℝ)
  have hL_ge : Lmin ≤ L := by
    have hpow_le : (2 ^ (Nat.ceil Lmin) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_trans (le_max_right _ _) hn
    have h1 : (Nat.ceil Lmin : ℝ) ≤ L := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hn_pos, Real.rpow_natCast]
      exact hpow_le
    exact (Nat.le_ceil Lmin).trans h1
  have hL_ge4 : 4 ≤ L := le_trans (le_max_left _ _) hL_ge
  have hL_pos : 0 < L := by linarith
  have hγ_log_le : γ * Real.logb 2 L ≤ (ε / goldenAlpha) / 2 * L + γ * M₀ := by
    have h := hM₀ L hL_pos
    have hmul := mul_le_mul_of_nonneg_left h hγ_pos.le
    have hsimp : γ * ((ε / goldenAlpha) / (2 * γ) * L + M₀) =
        (ε / goldenAlpha) / 2 * L + γ * M₀ := by
      field_simp [hγ_pos.ne']
    linarith
  let dReal : ℝ := (1 - ε / goldenAlpha) * L + γ * Real.logb 2 L + B'
  have hdReal_ge1 : 1 ≤ dReal := by
    have hlogL_nn : 0 ≤ Real.logb 2 L := Real.logb_nonneg (by norm_num) (by linarith)
    have hL1 : (|B'| + 2) / (1 - ε / goldenAlpha) ≤ L :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL_ge))
    have h1 : |B'| + 2 ≤ (1 - ε / goldenAlpha) * L := by
      have := (div_le_iff₀ hexp_pos).mp hL1
      linarith
    have hB_le : -|B'| ≤ B' := neg_abs_le B'
    nlinarith
  have hdReal_le : dReal + 2 ≤ L := by
    have hL2 : 2 * (γ * M₀ + |B'| + 3) / (ε / goldenAlpha) ≤ L :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL_ge)
    have h2 : γ * M₀ + |B'| + 3 ≤ (ε / goldenAlpha) / 2 * L := by
      have := (div_le_iff₀ hratio_pos).mp hL2
      linarith
    have hB_le : B' ≤ |B'| := le_abs_self B'
    nlinarith
  let t : ℕ := Nat.floor ((1 + ε) * L)
  have ht_le : (t : ℝ) ≤ (1 + ε) * L := Nat.floor_le (by positivity)
  have ht_gt : (1 + ε) * L - 1 < (t : ℝ) := Nat.sub_one_lt_floor _
  let d : ℕ := Nat.ceil dReal
  have hd_ge : dReal ≤ (d : ℝ) := Nat.le_ceil dReal
  have hd_lt : (d : ℝ) < dReal + 1 := Nat.ceil_lt_add_one (by linarith)
  have hd1 : 1 ≤ d := by
    have : (1 : ℝ) ≤ (d : ℝ) := le_trans hdReal_ge1 hd_ge
    exact_mod_cast this
  have hd_le_L : (d : ℝ) ≤ L := by linarith
  have hs_ge1 : 1 ≤ t - d := by
    have hL3 : 2 / ε ≤ L :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL_ge))
    have hεL : 2 ≤ ε * L := by
      have := (div_le_iff₀ hε0).mp hL3
      linarith
    have ht_gt_d : (d : ℝ) + 1 < (t : ℝ) := by linarith
    have hnat : d + 1 ≤ t := by
      have : ((d + 1 : ℕ) : ℝ) < (t : ℝ) := by push_cast; linarith
      exact_mod_cast this.le
    omega
  let s : ℕ := t - d
  have h2d_le_n : 2 ^ (d - 1) ≤ n := by
    have hreal : (2 : ℝ) ^ (d - 1 : ℕ) ≤ (n : ℝ) := by
      rw [← Real.rpow_natCast]
      have hcast : ((d - 1 : ℕ) : ℝ) ≤ L := by
        rw [Nat.cast_sub hd1, Nat.cast_one]
        linarith
      calc (2 : ℝ) ^ ((d - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ L :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hcast
        _ = (n : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) hn_pos
    exact_mod_cast hreal
  -- Verify `n ≤ 2^(d - 1) * maxTruncBinom s`.
  have hn_le_cap : n ≤ 2 ^ (d - 1) * maxTruncBinom s := by
    have hlog_ineq : L ≤ (d - 1 : ℝ) + Real.logb 2 c₁ + (s : ℝ) * Real.logb 2 Real.goldenRatio -
        (1 / 2 : ℝ) * Real.logb 2 ((1 + ε) * L) := by
      have hs_real : (s : ℝ) = (t : ℝ) - (d : ℝ) := by
        rw [Nat.cast_sub (by omega : d ≤ t)]
      have hlog_prod : Real.logb 2 ((1 + ε) * L) = Real.logb 2 (1 + ε) + Real.logb 2 L :=
        Real.logb_mul (by positivity) hL_pos.ne'
      have hmul_d : dReal * (1 - Real.logb 2 Real.goldenRatio) ≤
          (d : ℝ) * (1 - Real.logb 2 Real.goldenRatio) :=
        mul_le_mul_of_nonneg_right hd_ge h1m_pos.le
      have hexp_id : (1 - ε / goldenAlpha) * (1 - Real.logb 2 Real.goldenRatio) =
          1 - (1 + ε) * Real.logb 2 Real.goldenRatio := by
        rw [← exponent_identity ε, div_mul_cancel₀ _ h1m_pos.ne']
      have hγ_id : γ * (1 - Real.logb 2 Real.goldenRatio) = 1 / 2 := by
        simp only [γ]; field_simp [h1m_pos.ne']
      have hB'_id : B' * (1 - Real.logb 2 Real.goldenRatio) = B :=
        div_mul_cancel₀ B h1m_pos.ne'
      have hd_expand : dReal * (1 - Real.logb 2 Real.goldenRatio) =
          (1 - (1 + ε) * Real.logb 2 Real.goldenRatio) * L +
            (1 / 2 : ℝ) * Real.logb 2 L + B := by
        calc dReal * (1 - Real.logb 2 Real.goldenRatio)
            = (1 - ε / goldenAlpha) * (1 - Real.logb 2 Real.goldenRatio) * L +
                γ * (1 - Real.logb 2 Real.goldenRatio) * Real.logb 2 L +
                B' * (1 - Real.logb 2 Real.goldenRatio) := by simp only [dReal]; ring
          _ = (1 - (1 + ε) * Real.logb 2 Real.goldenRatio) * L +
                (1 / 2 : ℝ) * Real.logb 2 L + B := by rw [hexp_id, hγ_id, hB'_id]
      have ht_mul : ((1 + ε) * L - 1) * Real.logb 2 Real.goldenRatio ≤
          (t : ℝ) * Real.logb 2 Real.goldenRatio :=
        mul_le_mul_of_nonneg_right ht_gt.le hlogφ_pos.le
      rw [hs_real, hlog_prod]
      simp only [B] at hd_expand
      linarith
    have hpow_le : (n : ℝ) ≤
        (2 : ℝ) ^ (d - 1 : ℕ) * (c₁ * (Real.goldenRatio ^ s / Real.sqrt ((1 + ε) * L))) := by
      have hlhs : (n : ℝ) = (2 : ℝ) ^ L :=
        (Real.rpow_logb (by norm_num) (by norm_num) hn_pos).symm
      have hrhs : (2 : ℝ) ^ ((d - 1 : ℝ) + Real.logb 2 c₁ +
            (s : ℝ) * Real.logb 2 Real.goldenRatio -
            (1 / 2 : ℝ) * Real.logb 2 ((1 + ε) * L)) =
          (2 : ℝ) ^ (d - 1 : ℕ) * (c₁ * (Real.goldenRatio ^ s / Real.sqrt ((1 + ε) * L))) := by
        rw [Real.rpow_sub (by norm_num), Real.rpow_add (by norm_num), Real.rpow_add (by norm_num),
          ← goldenRatio_pow_eq_two_rpow s,
          Real.rpow_logb (by norm_num) (by norm_num) hc₁_pos,
          show (d - 1 : ℝ) = ((d - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hd1, Nat.cast_one],
          Real.rpow_natCast]
        have hsqrt : (2 : ℝ) ^ ((1 / 2 : ℝ) * Real.logb 2 ((1 + ε) * L)) =
            Real.sqrt ((1 + ε) * L) := by
          rw [mul_comm, Real.rpow_mul (by norm_num),
            Real.rpow_logb (by norm_num) (by norm_num) (by positivity), ← Real.sqrt_eq_rpow]
        rw [hsqrt]
        ring
      rw [hlhs, ← hrhs]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog_ineq
    have hs_le_epsL : (s : ℝ) ≤ (1 + ε) * L := by
      have : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.sub_le t d
      linarith
    have hsqrt_le : Real.sqrt s ≤ Real.sqrt ((1 + ε) * L) := Real.sqrt_le_sqrt hs_le_epsL
    have hsqrt_s_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr (by exact_mod_cast hs_ge1)
    have hF_step : c₁ * (Real.goldenRatio ^ s / Real.sqrt ((1 + ε) * L)) ≤
        (maxTruncBinom s : ℝ) := by
      calc c₁ * (Real.goldenRatio ^ s / Real.sqrt ((1 + ε) * L))
          ≤ c₁ * (Real.goldenRatio ^ s / Real.sqrt s) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (by positivity) hsqrt_s_pos hsqrt_le) hc₁_pos.le
        _ ≤ (maxTruncBinom s : ℝ) := hF_lower s hs_ge1
    have hreal : (n : ℝ) ≤ (2 : ℝ) ^ (d - 1 : ℕ) * (maxTruncBinom s : ℝ) :=
      hpow_le.trans (mul_le_mul_of_nonneg_left hF_step (by positivity))
    exact_mod_cast hreal
  obtain ⟨m, hm_le_s, hm_max⟩ := exists_eq_maxTruncBinom s
  let k := s - m
  have hkm : k + m = s := Nat.sub_add_cancel hm_le_s
  have hmdk : m + d + k = t := by omega
  have hn_le_trunc : n ≤ 2 ^ (d - 1) * truncBinomCount (k + m) m := by
    rw [hkm, hm_max]
    exact hn_le_cap
  obtain ⟨G, hGb, hGe⟩ := exists_core_truncated_graph hd1 h2d_le_n hn_le_trunc
  rw [hmdk] at hGb
  refine ⟨G, t, hGb, ht_le, ?_⟩
  have hGe_le : G.edgeSet.ncard ≤ n + 2 ^ d := by
    have hpow : 2 ^ (d - 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) (Nat.sub_le d 1)
    exact hGe.trans ((Nat.sub_le _ 2).trans (Nat.add_le_add_left hpow n))
  have h2d_ub : (2 : ℝ) ^ (d : ℕ) ≤ (2 : ℝ) ^ (B' + 1) * (n : ℝ) ^ (1 - ε / goldenAlpha) *
      L ^ γ := by
    rw [← Real.rpow_natCast]
    calc (2 : ℝ) ^ (d : ℝ)
        ≤ (2 : ℝ) ^ (dReal + 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hd_lt.le
      _ = (2 : ℝ) ^ ((B' + 1) + (1 - ε / goldenAlpha) * L + γ * Real.logb 2 L) := by
          congr 1; simp only [dReal]; ring
      _ = (2 : ℝ) ^ (B' + 1) * (2 : ℝ) ^ ((1 - ε / goldenAlpha) * L) *
            (2 : ℝ) ^ (γ * Real.logb 2 L) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num)]
      _ = (2 : ℝ) ^ (B' + 1) * (n : ℝ) ^ (1 - ε / goldenAlpha) * L ^ γ := by
          have h1 : (2 : ℝ) ^ ((1 - ε / goldenAlpha) * L) = (n : ℝ) ^ (1 - ε / goldenAlpha) := by
            rw [mul_comm, Real.rpow_mul (by norm_num),
              Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
          have h2 : (2 : ℝ) ^ (γ * Real.logb 2 L) = L ^ γ := by
            rw [mul_comm, Real.rpow_mul (by norm_num),
              Real.rpow_logb (by norm_num) (by norm_num) hL_pos]
          rw [h1, h2]
  have hGe_real : (G.edgeSet.ncard : ℝ) ≤ (n : ℝ) + (2 : ℝ) ^ (d : ℕ) := by exact_mod_cast hGe_le
  linarith

/-- Sharp repaired broadcast-cost upper bound from Section 2 (`F(s) = Θ(φ^s / √s)`):
`cost(n) ≤ n log₂ n + α n log₂ log₂ n + ((1 + α) / 2) n log₂ log₂ log₂ n + O(n)`. -/
theorem minBroadcastCost_repaired_upper_bound :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ 16 ≤ N ∧ ∀ n ≥ N,
      (minBroadcastCost n : ℝ) ≤
        (n : ℝ) * Real.logb 2 (n : ℝ) +
        goldenAlpha * (n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) +
        ((1 + goldenAlpha) / 2) * (n : ℝ) *
          Real.logb 2 (Real.logb 2 (Real.logb 2 (n : ℝ))) +
        C * (n : ℝ) := by
  obtain ⟨c₁, hc₁_pos, hF_lower⟩ := maxTruncBinom_lower_bound
  have hlogφ_pos : 0 < Real.logb 2 Real.goldenRatio := logb_two_goldenRatio_pos
  have hlogφ_lt1 : Real.logb 2 Real.goldenRatio < 1 := logb_two_goldenRatio_lt_one
  have hα_pos : 0 < goldenAlpha := goldenAlpha_pos
  have hα_lt1 : goldenAlpha < 1 := by
    have hgt : (1 / 2 : ℝ) < Real.logb 2 Real.goldenRatio := by
      rw [Real.lt_logb_iff_rpow_lt (by norm_num) Real.goldenRatio_pos, ← Real.sqrt_eq_rpow,
        Real.sqrt_lt' Real.goldenRatio_pos]
      have hsq := Real.goldenRatio_sq
      have hgt1 := Real.one_lt_goldenRatio
      nlinarith
    rw [goldenAlpha_eq]
    have : 1 / Real.logb 2 Real.goldenRatio < 2 := by
      rw [div_lt_iff₀ hlogφ_pos]
      linarith
    linarith
  let C₀ : ℝ := max 1 (4 - Real.logb 2 c₁)
  have hC₀_ge1 : 1 ≤ C₀ := le_max_left _ _
  -- Choose `N` large enough that `L ≥ 16`, `log₂ L ≥ 4`, and `s ≤ 4 * log₂ L`.
  let Lmin : ℝ := max 16 (2 ^ (Nat.ceil (2 * C₀ + 4)))
  let N : ℕ := max 16 (2 ^ (Nat.ceil Lmin))
  let C : ℝ := (1 + goldenAlpha) * C₀ + 10
  refine ⟨C, N, by positivity, le_max_left _ _, fun n hn ↦ ?_⟩
  have hn_ge16 : 16 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let L : ℝ := Real.logb 2 (n : ℝ)
  have hL_ge : Lmin ≤ L := by
    have hpow_le : (2 ^ (Nat.ceil Lmin) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_trans (le_max_right _ _) hn
    have h1 : (Nat.ceil Lmin : ℝ) ≤ L := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hn_pos, Real.rpow_natCast]
      exact hpow_le
    exact (Nat.le_ceil Lmin).trans h1
  have hL_ge16 : 16 ≤ L := le_trans (le_max_left _ _) hL_ge
  have hL_pos : 0 < L := by linarith
  let LL : ℝ := Real.logb 2 L
  have hLL_ge : 2 * C₀ + 4 ≤ LL := by
    have hpow : (2 : ℝ) ^ (Nat.ceil (2 * C₀ + 4) : ℕ) ≤ L :=
      le_trans (le_max_right _ _) hL_ge
    have h1 : (Nat.ceil (2 * C₀ + 4) : ℝ) ≤ LL := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hL_pos, Real.rpow_natCast]
      exact hpow
    exact (Nat.le_ceil _).trans h1
  have hLL_ge4 : 4 ≤ LL := by linarith
  have hLL_pos : 0 < LL := by linarith
  let LLL : ℝ := Real.logb 2 LL
  have hLLL_ge2 : 2 ≤ LLL := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hLL_pos]
    linarith [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
  have hLL_le_L : LL ≤ L / 2 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h := Real.log_le_sub_one_of_pos (show 0 < L / 4 by linarith)
    rw [Real.log_div hL_pos.ne' (by norm_num)] at h
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    have hdiv : Real.log L / Real.log 2 ≤ (L / 4 - 1 + 2 * Real.log 2) / Real.log 2 :=
      div_le_div_of_nonneg_right (by linarith) hlog2.le
    have h1 : (L / 4 - 1 + 2 * Real.log 2) / Real.log 2 =
        L / (4 * Real.log 2) - 1 / Real.log 2 + 2 := by field_simp [hlog2.ne']
    have hlog2_69 : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h4 : L / (4 * Real.log 2) ≤ L * (100 / 276) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    change Real.log L / Real.log 2 ≤ L / 2
    have h5 : (0 : ℝ) < 1 / Real.log 2 := by positivity
    linarith
  have hLLL_le_LL : LLL ≤ LL / 2 := by
    have hLL_ge6 : 6 ≤ LL := by linarith
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_69 : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h := Real.log_le_sub_one_of_pos (show 0 < LL / 4 by linarith)
    rw [Real.log_div hLL_pos.ne' (by norm_num)] at h
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    have hdiv : Real.log LL / Real.log 2 ≤ (LL / 4 - 1 + 2 * Real.log 2) / Real.log 2 :=
      div_le_div_of_nonneg_right (by linarith) hlog2.le
    have h1 : (LL / 4 - 1 + 2 * Real.log 2) / Real.log 2 =
        LL / (4 * Real.log 2) - 1 / Real.log 2 + 2 := by field_simp [hlog2.ne']
    have h4 : LL / (4 * Real.log 2) ≤ LL * (100 / 276) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have h5 : (144 / 100 : ℝ) < 1 / Real.log 2 := by
      rw [lt_div_iff₀ hlog2]
      linarith [Real.log_two_lt_d9]
    change Real.log LL / Real.log 2 ≤ LL / 2
    linarith
  -- Choose `d = ⌊L - LL⌋₊` and `s = ⌈(LL + (1/2) LLL + C₀) / log₂ φ⌉₊`.
  let d : ℕ := Nat.floor (L - LL)
  have hd_le : (d : ℝ) ≤ L - LL := Nat.floor_le (by linarith)
  have hd_gt : L - LL - 1 < (d : ℝ) := Nat.sub_one_lt_floor _
  have hd1 : 1 ≤ d := by
    have : (1 : ℝ) < (d : ℝ) := by linarith
    exact_mod_cast this.le
  let sReal : ℝ := (LL + (1 / 2 : ℝ) * LLL + C₀) / Real.logb 2 Real.goldenRatio
  have hsReal_eq : sReal = (1 + goldenAlpha) * (LL + (1 / 2 : ℝ) * LLL + C₀) := by
    have h1 : sReal = (LL + (1 / 2 : ℝ) * LLL + C₀) * (1 / Real.logb 2 Real.goldenRatio) := by
      simp only [sReal]
      ring
    rw [h1, one_div_logb_goldenRatio]
    ring
  let s : ℕ := Nat.ceil sReal
  have hs_ge : sReal ≤ (s : ℝ) := Nat.le_ceil sReal
  have hs_lt : (s : ℝ) < sReal + 1 := Nat.ceil_lt_add_one (by positivity)
  have hs1 : 1 ≤ s := by
    have : (1 : ℝ) ≤ (s : ℝ) := by nlinarith
    exact_mod_cast this
  have hs_le_4LL : (s : ℝ) ≤ 4 * LL := by
    rw [hsReal_eq] at hs_lt
    nlinarith
  -- Verify `2^(d - 1) ≤ n ≤ 2^(d - 1) * maxTruncBinom s`.
  have h2d_le_n : 2 ^ (d - 1) ≤ n := by
    have hreal : (2 : ℝ) ^ (d - 1 : ℕ) ≤ (n : ℝ) := by
      rw [← Real.rpow_natCast]
      have hcast : ((d - 1 : ℕ) : ℝ) ≤ L := by
        rw [Nat.cast_sub hd1, Nat.cast_one]; linarith
      calc (2 : ℝ) ^ ((d - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ L :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hcast
        _ = (n : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) hn_pos
    exact_mod_cast hreal
  have hn_le_cap : n ≤ 2 ^ (d - 1) * maxTruncBinom s := by
    have hlog_ineq : L ≤ (d - 1 : ℝ) + Real.logb 2 c₁ +
        (s : ℝ) * Real.logb 2 Real.goldenRatio - (1 / 2 : ℝ) * Real.logb 2 (4 * LL) := by
      have hlog4L : Real.logb 2 (4 * LL) = 2 + LLL := by
        rw [Real.logb_mul (by norm_num) hLL_pos.ne']
        have hlog4 : Real.logb 2 4 = 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
            Real.logb_self_eq_one (by norm_num)]
          norm_num
        rw [hlog4]
      have hs_mul : LL + (1 / 2 : ℝ) * LLL + C₀ ≤ (s : ℝ) * Real.logb 2 Real.goldenRatio := by
        have := mul_le_mul_of_nonneg_right hs_ge hlogφ_pos.le
        rwa [show sReal * Real.logb 2 Real.goldenRatio = LL + (1 / 2 : ℝ) * LLL + C₀ from
          div_mul_cancel₀ _ hlogφ_pos.ne'] at this
      have hC₀_ge : 4 - Real.logb 2 c₁ ≤ C₀ := le_max_right _ _
      rw [hlog4L]
      linarith
    have hpow_le : (n : ℝ) ≤
        (2 : ℝ) ^ (d - 1 : ℕ) * (c₁ * (Real.goldenRatio ^ s / Real.sqrt (4 * LL))) := by
      have hlhs : (n : ℝ) = (2 : ℝ) ^ L :=
        (Real.rpow_logb (by norm_num) (by norm_num) hn_pos).symm
      have hrhs : (2 : ℝ) ^ ((d - 1 : ℝ) + Real.logb 2 c₁ +
            (s : ℝ) * Real.logb 2 Real.goldenRatio - (1 / 2 : ℝ) * Real.logb 2 (4 * LL)) =
          (2 : ℝ) ^ (d - 1 : ℕ) * (c₁ * (Real.goldenRatio ^ s / Real.sqrt (4 * LL))) := by
        rw [Real.rpow_sub (by norm_num), Real.rpow_add (by norm_num), Real.rpow_add (by norm_num),
          ← goldenRatio_pow_eq_two_rpow s,
          Real.rpow_logb (by norm_num) (by norm_num) hc₁_pos,
          show (d - 1 : ℝ) = ((d - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hd1, Nat.cast_one],
          Real.rpow_natCast]
        have hsqrt : (2 : ℝ) ^ ((1 / 2 : ℝ) * Real.logb 2 (4 * LL)) = Real.sqrt (4 * LL) := by
          rw [mul_comm, Real.rpow_mul (by norm_num),
            Real.rpow_logb (by norm_num) (by norm_num) (by positivity), ← Real.sqrt_eq_rpow]
        rw [hsqrt]
        ring
      rw [hlhs, ← hrhs]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog_ineq
    have hsqrt_le : Real.sqrt s ≤ Real.sqrt (4 * LL) := Real.sqrt_le_sqrt hs_le_4LL
    have hsqrt_s_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr (by exact_mod_cast hs1)
    have hF_step : c₁ * (Real.goldenRatio ^ s / Real.sqrt (4 * LL)) ≤ (maxTruncBinom s : ℝ) := by
      calc c₁ * (Real.goldenRatio ^ s / Real.sqrt (4 * LL))
          ≤ c₁ * (Real.goldenRatio ^ s / Real.sqrt s) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (by positivity) hsqrt_s_pos hsqrt_le) hc₁_pos.le
        _ ≤ (maxTruncBinom s : ℝ) := hF_lower s hs1
    have hreal : (n : ℝ) ≤ (2 : ℝ) ^ (d - 1 : ℕ) * (maxTruncBinom s : ℝ) :=
      hpow_le.trans (mul_le_mul_of_nonneg_left hF_step (by positivity))
    exact_mod_cast hreal
  -- Instantiate Section 2 graph with `t = d + s`.
  obtain ⟨m, hm_le_s, hm_max⟩ := exists_eq_maxTruncBinom s
  let k := s - m
  have hkm : k + m = s := Nat.sub_add_cancel hm_le_s
  have hmdk : m + d + k = d + s := by omega
  obtain ⟨G, hGb, hGe⟩ := exists_core_truncated_graph hd1 h2d_le_n
    (by rw [hkm, hm_max]; exact hn_le_cap)
  rw [hmdk] at hGb
  have hcost_le : minBroadcastCost n ≤ (d + s) * G.edgeSet.ncard := minBroadcastCost_le G hGb
  have hcost_real : (minBroadcastCost n : ℝ) ≤ ((d + s : ℕ) : ℝ) * (G.edgeSet.ncard : ℝ) := by
    exact_mod_cast hcost_le
  have h2d_le_div : (2 : ℝ) ^ (d - 1 : ℕ) ≤ (n : ℝ) / L := by
    rw [← Real.rpow_natCast]
    have hcast : ((d - 1 : ℕ) : ℝ) ≤ L - LL := by
      rw [Nat.cast_sub hd1, Nat.cast_one]; linarith
    calc (2 : ℝ) ^ ((d - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (L - LL) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hcast
      _ = (2 : ℝ) ^ L / (2 : ℝ) ^ LL := Real.rpow_sub (by norm_num) L LL
      _ = (n : ℝ) / L := by
          rw [Real.rpow_logb (by norm_num) (by norm_num) hn_pos,
            Real.rpow_logb (by norm_num) (by norm_num) hL_pos]
  have hGe_real : (G.edgeSet.ncard : ℝ) ≤ (n : ℝ) + (n : ℝ) / L := by
    have hnat : G.edgeSet.ncard ≤ n + 2 ^ (d - 1) := hGe.trans (Nat.sub_le _ 2)
    have hcast : (G.edgeSet.ncard : ℝ) ≤ (n : ℝ) + (2 : ℝ) ^ (d - 1 : ℕ) := by exact_mod_cast hnat
    linarith
  have hds_ub : ((d + s : ℕ) : ℝ) ≤ L + goldenAlpha * LL + ((1 + goldenAlpha) / 2) * LLL +
      ((1 + goldenAlpha) * C₀ + 1) := by
    rw [Nat.cast_add]
    rw [hsReal_eq] at hs_lt
    linarith
  have hds_le_3L : ((d + s : ℕ) : ℝ) ≤ 3 * L := by
    rw [Nat.cast_add]
    linarith
  have hprod : ((d + s : ℕ) : ℝ) * (G.edgeSet.ncard : ℝ) ≤
      ((d + s : ℕ) : ℝ) * (n : ℝ) + 3 * (n : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hGe_real (by positivity : (0 : ℝ) ≤ ((d + s : ℕ) : ℝ))
    have h2 : ((d + s : ℕ) : ℝ) * ((n : ℝ) / L) ≤ 3 * (n : ℝ) := by
      calc ((d + s : ℕ) : ℝ) * ((n : ℝ) / L)
          ≤ (3 * L) * ((n : ℝ) / L) := mul_le_mul_of_nonneg_right hds_le_3L (by positivity)
        _ = 3 * (n : ℝ) := by field_simp [hL_pos.ne']
    linarith
  have hmain : ((d + s : ℕ) : ℝ) * (n : ℝ) ≤
      (n : ℝ) * L + goldenAlpha * (n : ℝ) * LL + ((1 + goldenAlpha) / 2) * (n : ℝ) * LLL +
        ((1 + goldenAlpha) * C₀ + 1) * (n : ℝ) := by
    have := mul_le_mul_of_nonneg_right hds_ub hn_pos.le
    linarith
  have hC_ge : (1 + goldenAlpha) * C₀ + 4 ≤ C := by simp only [C]; linarith
  have hCn : ((1 + goldenAlpha) * C₀ + 4) * (n : ℝ) ≤ C * (n : ℝ) :=
    mul_le_mul_of_nonneg_right hC_ge hn_pos.le
  linarith

/-- Consequence matching the Introduction bound `cost(n) ≤ n log₂ n + O(n log log n)`
(`main.tex:282`) for all `n ≥ 4`. -/
theorem minBroadcastCost_le_n_log_add_O_n_log_log :
    ∃ C : ℝ, 0 < C ∧ ∀ n ≥ 4,
      (minBroadcastCost n : ℝ) ≤
        (n : ℝ) * Real.logb 2 (n : ℝ) + C * (n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) := by
  obtain ⟨C₀, N, hC₀_pos, hN16, hbound⟩ := minBroadcastCost_repaired_upper_bound
  let Csmall : ℝ := (N : ℝ) ^ 2 + 1
  refine ⟨max (goldenAlpha + (1 + goldenAlpha) / 2 + C₀) Csmall, by positivity, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hL_ge2 : 2 ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hn_pos]
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
  have hLL_ge1 : 1 ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
    linarith [show (2 : ℝ) ^ (1 : ℝ) = 2 by norm_num]
  by_cases hnN : N ≤ n
  · have h1 := hbound n hnN
    have hLLL_le_LL : Real.logb 2 (Real.logb 2 (Real.logb 2 (n : ℝ))) ≤
        Real.logb 2 (Real.logb 2 (n : ℝ)) := by
      have hLL_pos : 0 < Real.logb 2 (Real.logb 2 (n : ℝ)) := by linarith
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hlog2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
      have hsub := Real.log_le_sub_one_of_pos (show 0 < Real.logb 2 (Real.logb 2 (n : ℝ)) / 2 by
        linarith)
      rw [Real.log_div hLL_pos.ne' (by norm_num)] at hsub
      have : Real.log (Real.logb 2 (Real.logb 2 (n : ℝ))) / Real.log 2 ≤
          Real.logb 2 (Real.logb 2 (n : ℝ)) := by
        rw [div_le_iff₀ hlog2]
        nlinarith
      exact this
    have hα_pos : 0 < goldenAlpha := goldenAlpha_pos
    have hcoeff : goldenAlpha + (1 + goldenAlpha) / 2 + C₀ ≤
        max (goldenAlpha + (1 + goldenAlpha) / 2 + C₀) Csmall := le_max_left _ _
    have h3 : ((1 + goldenAlpha) / 2) * (n : ℝ) *
          Real.logb 2 (Real.logb 2 (Real.logb 2 (n : ℝ))) ≤
        ((1 + goldenAlpha) / 2) * (n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hLLL_le_LL (by positivity)
    have h4 : C₀ * (n : ℝ) ≤ C₀ * (n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) := by
      have : C₀ * (n : ℝ) * 1 ≤ C₀ * (n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hLL_ge1 (by positivity)
      linarith
    have h5 : (goldenAlpha + (1 + goldenAlpha) / 2 + C₀) *
          ((n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ))) ≤
        max (goldenAlpha + (1 + goldenAlpha) / 2 + C₀) Csmall *
          ((n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ))) :=
      mul_le_mul_of_nonneg_right hcoeff (by positivity)
    linarith
  · -- Small `4 ≤ n < N`: use `K_n` with broadcast time `⌈log₂ n⌉ ≤ n` and `≤ n^2` edges.
    have htop_bc : broadcastTime (⊤ : SimpleGraph (Fin n)) ≤ ((Nat.clog 2 n : ℕ) : ℕ∞) := by
      rw [broadcastTime_le_coe_iff]
      simpa only [Fintype.card_fin] using canBroadcastIn_top (V := Fin n)
    have hcost_le : minBroadcastCost n ≤ Nat.clog 2 n * (⊤ : SimpleGraph (Fin n)).edgeSet.ncard :=
      minBroadcastCost_le ⊤ htop_bc
    have hclog_le : Nat.clog 2 n ≤ n :=
      (Nat.clog_le_iff_le_pow (by decide)).mpr Nat.lt_two_pow_self.le
    have hedge_le : (⊤ : SimpleGraph (Fin n)).edgeSet.ncard ≤ n * n := by
      classical
      have hnc : (⊤ : SimpleGraph (Fin n)).edgeSet.ncard =
          (⊤ : SimpleGraph (Fin n)).edgeFinset.card := by
        rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
      rw [hnc]
      calc (⊤ : SimpleGraph (Fin n)).edgeFinset.card
          ≤ Fintype.card (Sym2 (Fin n)) := Finset.card_le_univ _
        _ = n * (n + 1) / 2 := by
            rw [Sym2.card, Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm]
        _ ≤ n * n := by
            have : n * (n + 1) ≤ 2 * (n * n) := by nlinarith
            omega
    have hprod_nat : minBroadcastCost n ≤ n * (n * n) :=
      hcost_le.trans (Nat.mul_le_mul hclog_le hedge_le)
    have hprod_real : (minBroadcastCost n : ℝ) ≤ (n : ℝ) * ((n : ℝ) * (n : ℝ)) := by
      exact_mod_cast hprod_nat
    have hn_le_N : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show n ≤ N by omega)
    have hsq_le : (n : ℝ) * (n : ℝ) ≤ Csmall := by
      simp only [Csmall]; nlinarith
    have hC_ge : Csmall ≤ max (goldenAlpha + (1 + goldenAlpha) / 2 + C₀) Csmall := le_max_right _ _
    have hL_nn : 0 ≤ (n : ℝ) * Real.logb 2 (n : ℝ) := by positivity
    have h1 : (n : ℝ) * ((n : ℝ) * (n : ℝ)) ≤ Csmall * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hsq_le hn_pos.le
      linarith
    have h2 : Csmall * (n : ℝ) ≤ Csmall * (n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hLL_ge1 (by positivity : (0 : ℝ) ≤ Csmall * (n : ℝ))
      linarith
    have h3 : Csmall * ((n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ))) ≤
        max (goldenAlpha + (1 + goldenAlpha) / 2 + C₀) Csmall *
          ((n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ))) :=
      mul_le_mul_of_nonneg_right hC_ge (by positivity)
    linarith

/-! ### Small-`n` Counterexample to Literal `"for all n ≥ 1"` in Theorem 1.2 -/

/-- Counterexample showing that for `ε = 1 / 10 ∈ (0, α)` and `n = 3`, no 3-node graph achieves
broadcast time at most `(1 + ε) log₂ 3` (since `(1 + 1/10) log₂ 3 < 2 = ⌈log₂ 3⌉`). -/
theorem not_exists_graph_three_broadcastTime_le :
    (0 : ℝ) < 1 / 10 ∧ (1 / 10 : ℝ) < goldenAlpha ∧
      ¬ ∃ (G : SimpleGraph (Fin 3)) (t : ℕ),
          broadcastTime G ≤ (t : ℕ∞) ∧ (t : ℝ) ≤ (1 + 1 / 10) * Real.logb 2 3 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · -- Prove `1 / 10 < goldenAlpha`, i.e., `log₂ φ < 10 / 11`.
    rw [goldenAlpha_eq]
    have hφ_lt : Real.goldenRatio < 5 / 3 := by
      unfold Real.goldenRatio
      have h5 : Real.sqrt 5 < 7 / 3 := by
        rw [Real.sqrt_lt' (by norm_num)]
        norm_num
      linarith
    have hlog_lt : Real.logb 2 Real.goldenRatio < 10 / 11 := by
      rw [Real.logb_lt_iff_lt_rpow (by norm_num) Real.goldenRatio_pos]
      have h11 : Real.goldenRatio ^ (11 : ℕ) < (2 : ℝ) ^ (10 : ℕ) := by
        calc Real.goldenRatio ^ (11 : ℕ) < (5 / 3 : ℝ) ^ (11 : ℕ) :=
              pow_lt_pow_left₀ hφ_lt Real.goldenRatio_pos.le (by norm_num)
          _ < (2 : ℝ) ^ (10 : ℕ) := by norm_num
      have hrhs : ((2 : ℝ) ^ ((10 : ℝ) / 11)) ^ (11 : ℕ) = (2 : ℝ) ^ (10 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      by_contra hge
      push Not at hge
      have := pow_le_pow_left₀ (by positivity) hge 11
      linarith
    have hinv : 11 / 10 < 1 / Real.logb 2 Real.goldenRatio := by
      rw [lt_div_iff₀ logb_two_goldenRatio_pos]
      linarith
    linarith
  · -- Prove no `G : SimpleGraph (Fin 3)` has `broadcastTime G ≤ t ≤ (11 / 10) log₂ 3 < 2`.
    rintro ⟨G, t, hGb, ht_le⟩
    have hclog : (Nat.clog 2 3 : ℕ∞) ≤ broadcastTime G := by
      simpa only [Fintype.card_fin] using clog_le_broadcastTime (G := G)
    have h2le : 2 ≤ t := by
      have h1 : ((Nat.clog 2 3 : ℕ) : ℕ∞) ≤ (t : ℕ∞) := hclog.trans hGb
      have h2 : Nat.clog 2 3 ≤ t := Nat.cast_le.mp h1
      have h3 : Nat.clog 2 3 = 2 := by decide
      omega
    have ht_ge2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast h2le
    have hlog_lt : (1 + 1 / 10 : ℝ) * Real.logb 2 3 < 2 := by
      have h1 : Real.logb 2 (3 : ℝ) < 20 / 11 := by
        rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
        have h11 : (3 : ℝ) ^ (11 : ℕ) < (2 : ℝ) ^ (20 : ℕ) := by norm_num
        have hrhs : ((2 : ℝ) ^ ((20 : ℝ) / 11)) ^ (11 : ℕ) = (2 : ℝ) ^ (20 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        by_contra hge
        push Not at hge
        have := pow_le_pow_left₀ (by positivity) hge 11
        linarith
      linarith
    linarith

/-! ### Non-Vacuity and Sharpness Witnesses -/

private theorem induce_degree_le {V : Type*} (G : SimpleGraph V) (S : Set V)
    (x : S) [Fintype ((G.induce S).neighborSet x)] [Fintype (G.neighborSet x.1)] :
    (G.induce S).degree x ≤ G.degree x.1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_le_card_of_injOn Subtype.val
    (fun y hy ↦ (SimpleGraph.mem_neighborFinset G x.1 y.1).mpr
      ((SimpleGraph.mem_neighborFinset (G.induce S) x y).mp hy))
    (fun _ _ _ _ h ↦ Subtype.ext h)

private theorem degree_ne_one_of_two_adj {V : Type*} (G : SimpleGraph V)
    {x y₁ y₂ : V} [Fintype (G.neighborSet x)]
    (h1 : G.Adj x y₁) (h2 : G.Adj x y₂) (hne : y₁ ≠ y₂) : G.degree x ≠ 1 := by
  classical
  have hsub : ({y₁, y₂} : Finset V) ⊆ G.neighborFinset x := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rw [SimpleGraph.mem_neighborFinset]
    rcases hy with rfl | rfl <;> assumption
  have h2le : 2 ≤ G.degree x := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_pair hne]
    exact Finset.card_le_card hsub
  omega

private theorem one_le_degree_of_adj {V : Type*} (G : SimpleGraph V)
    {x y : V} [Fintype (G.neighborSet x)] (h : G.Adj x y) : 1 ≤ G.degree x := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨y, (SimpleGraph.mem_neighborFinset G x y).mpr h⟩

/-- Tightness witness for **Lemma 3.1** (`main.tex:504, 536`): `B_4` contains an 8-node rooted
subtree `T` with exactly `2 = 2^3 / 4` vertices of degree `1` in `T`. -/
theorem exists_nondegenerate_subtree_B4_two_leaves :
    ∃ U : Finset (Finset (Fin 4)),
      U.card = 8 ∧
      IsRootedSubtreeSet (U : Set (Finset (Fin 4))) ∧
      ((Finset.univ : Finset (U : Set (Finset (Fin 4)))).filter
        (fun x ↦ ((binomialTree 4).induce (U : Set (Finset (Fin 4)))).degree x = 1)).card = 2 := by
  -- Take two 4-vertex chains from `∅`:
  -- `∅ - {2} - {1, 2} - {0, 1, 2}` and `∅ - {3} - {2, 3} - {1, 2, 3} - {0, 1, 2, 3}`.
  let i0 : Fin 4 := ⟨0, by decide⟩
  let i1 : Fin 4 := ⟨1, by decide⟩
  let i2 : Fin 4 := ⟨2, by decide⟩
  let i3 : Fin 4 := ⟨3, by decide⟩
  let U : Finset (Finset (Fin 4)) :=
    {∅, {i2}, {i1, i2}, {i0, i1, i2}, {i3}, {i2, i3}, {i1, i2, i3}, {i0, i1, i2, i3}}
  have hcard : U.card = 8 := by decide
  have htree : IsRootedSubtreeSet (U : Set (Finset (Fin 4))) :=
    { empty_mem := by simp [U]
      erase_min'_mem := by
        intro S hS hne
        have hS' : S ∈ U := hS
        simp only [U, Finset.mem_insert, Finset.mem_singleton] at hS'
        change S.erase (S.min' hne) ∈ U
        rcases hS' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hne Finset.not_nonempty_empty
        · have hm : ({i2} : Finset (Fin 4)).min' hne = i2 := Finset.min'_singleton i2
          rw [hm]; decide
        · have hm : ({i1, i2} : Finset (Fin 4)).min' hne = i1 :=
            (Finset.min'_eq_iff _ hne _).mpr ⟨by simp, by decide⟩
          rw [hm]; decide
        · have hm : ({i0, i1, i2} : Finset (Fin 4)).min' hne = i0 :=
            (Finset.min'_eq_iff _ hne _).mpr ⟨by simp, by decide⟩
          rw [hm]; decide
        · have hm : ({i3} : Finset (Fin 4)).min' hne = i3 := Finset.min'_singleton i3
          rw [hm]; decide
        · have hm : ({i2, i3} : Finset (Fin 4)).min' hne = i2 :=
            (Finset.min'_eq_iff _ hne _).mpr ⟨by simp, by decide⟩
          rw [hm]; decide
        · have hm : ({i1, i2, i3} : Finset (Fin 4)).min' hne = i1 :=
            (Finset.min'_eq_iff _ hne _).mpr ⟨by simp, by decide⟩
          rw [hm]; decide
        · have hm : ({i0, i1, i2, i3} : Finset (Fin 4)).min' hne = i0 :=
            (Finset.min'_eq_iff _ hne _).mpr ⟨by simp, by decide⟩
          rw [hm]; decide }
  refine ⟨U, hcard, htree, ?_⟩
  let T := (binomialTree 4).induce (U : Set (Finset (Fin 4)))
  let v0 : (U : Set (Finset (Fin 4))) := ⟨∅, by simp [U]⟩
  let v1 : (U : Set (Finset (Fin 4))) := ⟨{i2}, by simp [U]⟩
  let v2 : (U : Set (Finset (Fin 4))) := ⟨{i1, i2}, by simp [U]⟩
  let l1 : (U : Set (Finset (Fin 4))) := ⟨{i0, i1, i2}, by simp [U]⟩
  let v3 : (U : Set (Finset (Fin 4))) := ⟨{i3}, by simp [U]⟩
  let v4 : (U : Set (Finset (Fin 4))) := ⟨{i2, i3}, by simp [U]⟩
  let v5 : (U : Set (Finset (Fin 4))) := ⟨{i1, i2, i3}, by simp [U]⟩
  let l2 : (U : Set (Finset (Fin 4))) := ⟨{i0, i1, i2, i3}, by simp [U]⟩
  have hlne : l1 ≠ l2 := fun h ↦ by
    have : ({i0, i1, i2} : Finset (Fin 4)) = {i0, i1, i2, i3} := congrArg Subtype.val h
    revert this; decide
  have hmkP : ∀ (A B : Finset (Fin 4)) (j : Fin 4),
      (∀ i ∈ A, j < i) → B = insert j A → (binomialTree 4).Adj A B := fun A B j hlt hB ↦
    binomialTree_adj_iff.mpr (Or.inl (isBinomialParent_iff.mpr ⟨j, hlt, hB⟩))
  have he01 : T.Adj v0 v1 := hmkP ∅ {i2} i2 (by simp) rfl
  have he12 : T.Adj v1 v2 := hmkP {i2} {i1, i2} i1 (by decide) rfl
  have he2l1 : T.Adj v2 l1 := hmkP {i1, i2} {i0, i1, i2} i0 (by decide) rfl
  have he03 : T.Adj v0 v3 := hmkP ∅ {i3} i3 (by simp) rfl
  have he34 : T.Adj v3 v4 := hmkP {i3} {i2, i3} i2 (by decide) rfl
  have he45 : T.Adj v4 v5 := hmkP {i2, i3} {i1, i2, i3} i1 (by decide) rfl
  have he5l2 : T.Adj v5 l2 := hmkP {i1, i2, i3} {i0, i1, i2, i3} i0 (by decide) rfl
  have hdeg_l1 : T.degree l1 = 1 := by
    have hge1 : 1 ≤ T.degree l1 := one_le_degree_of_adj T he2l1.symm
    have hle1 : T.degree l1 ≤ 1 := by
      have hne1 : l1.1.Nonempty := ⟨i0, by simp [l1]⟩
      have hmin : l1.1.min' hne1 = i0 :=
        (Finset.min'_eq_iff _ hne1 _).mpr ⟨by simp [l1], by decide⟩
      have horig : (binomialTree 4).degree l1.1 = 1 := by
        rw [binomialTree_degree_nonempty hne1, hmin]
      exact (induce_degree_le (binomialTree 4) (U : Set (Finset (Fin 4))) l1).trans horig.le
    omega
  have hdeg_l2 : T.degree l2 = 1 := by
    have hge1 : 1 ≤ T.degree l2 := one_le_degree_of_adj T he5l2.symm
    have hle1 : T.degree l2 ≤ 1 := by
      have hne2 : l2.1.Nonempty := ⟨i0, by simp [l2]⟩
      have hmin : l2.1.min' hne2 = i0 :=
        (Finset.min'_eq_iff _ hne2 _).mpr ⟨by simp [l2], by decide⟩
      have horig : (binomialTree 4).degree l2.1 = 1 := by
        rw [binomialTree_degree_nonempty hne2, hmin]
      exact (induce_degree_le (binomialTree 4) (U : Set (Finset (Fin 4))) l2).trans horig.le
    omega
  have hfilter : (Finset.univ : Finset (U : Set (Finset (Fin 4)))).filter
      (fun x ↦ T.degree x = 1) = {l1, l2} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hx1
      have hmem : x.1 ∈ U := x.2
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h | h | h | h | h
      · have hxeq : x = v0 := Subtype.ext h
        rw [hxeq] at hx1
        exact absurd hx1 (degree_ne_one_of_two_adj T he01 he03 (fun e ↦ by
          have := congrArg Subtype.val e; revert this; decide))
      · have hxeq : x = v1 := Subtype.ext h
        rw [hxeq] at hx1
        exact absurd hx1 (degree_ne_one_of_two_adj T he01.symm he12 (fun e ↦ by
          have := congrArg Subtype.val e; revert this; decide))
      · have hxeq : x = v2 := Subtype.ext h
        rw [hxeq] at hx1
        exact absurd hx1 (degree_ne_one_of_two_adj T he12.symm he2l1 (fun e ↦ by
          have := congrArg Subtype.val e; revert this; decide))
      · exact Or.inl (Subtype.ext h)
      · have hxeq : x = v3 := Subtype.ext h
        rw [hxeq] at hx1
        exact absurd hx1 (degree_ne_one_of_two_adj T he03.symm he34 (fun e ↦ by
          have := congrArg Subtype.val e; revert this; decide))
      · have hxeq : x = v4 := Subtype.ext h
        rw [hxeq] at hx1
        exact absurd hx1 (degree_ne_one_of_two_adj T he34.symm he45 (fun e ↦ by
          have := congrArg Subtype.val e; revert this; decide))
      · have hxeq : x = v5 := Subtype.ext h
        rw [hxeq] at hx1
        exact absurd hx1 (degree_ne_one_of_two_adj T he45.symm he5l2 (fun e ↦ by
          have := congrArg Subtype.val e; revert this; decide))
      · exact Or.inr (Subtype.ext h)
    · rintro (rfl | rfl)
      · exact hdeg_l1
      · exact hdeg_l2
  rw [hfilter, Finset.card_pair hlne]

/-- Non-degenerate witness (`n = 4`, `k = 2`) satisfying the hypotheses of Theorem 1.4 and
Theorem 1.5 with `broadcastTime G ≤ 3` and `|E(G)| = 4` (the 4-cycle / 1-relaxed graph). -/
theorem exists_nondegenerate_one_relaxed_witness :
    ∃ G : SimpleGraph (Fin 4),
      broadcastTime G ≤ ((Nat.clog 2 4 + 1 : ℕ) : ℕ∞) ∧
      G.edgeSet.ncard = 4 := by
  classical
  -- Construct the 4-cycle `C_4` on `Fin 4`: edges `0-1-2-3-0`.
  let G : SimpleGraph (Fin 4) :=
    { Adj := fun a b ↦ (a.val + 1) % 4 = b.val ∨ (b.val + 1) % 4 = a.val
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨by
        intro a h
        rcases h with h | h <;> omega⟩ }
  refine ⟨G, ?_, ?_⟩
  · have hclog : Nat.clog 2 4 = 2 := by decide
    rw [hclog, broadcastTime_le_coe_iff, canBroadcastIn_iff]
    intro s
    -- From any `s : Fin 4`: round 0 calls `s+1`, round 1 `s` calls `s+3` and `s+1` calls `s+2`.
    let nxt : Fin 4 → Fin 4 := fun a ↦ ⟨(a.val + 1) % 4, Nat.mod_lt _ (by decide)⟩
    let prv : Fin 4 → Fin 4 := fun a ↦ ⟨(a.val + 3) % 4, Nat.mod_lt _ (by decide)⟩
    have hadj_nxt : ∀ a : Fin 4, G.Adj a (nxt a) := fun a ↦ Or.inl rfl
    have hadj_prv : ∀ a : Fin 4, G.Adj a (prv a) := fun a ↦ Or.inr (by simp [prv]; omega)
    let P : BroadcastProtocol G s :=
      { call := fun r u ↦
          if r = 0 then if u = s then some (nxt s) else none
          else if r = 1 then
            if u = s then some (prv s)
            else if u = nxt s then some (nxt (nxt s))
            else none
          else none
        adj_of_call := fun r u v h ↦ by
          split_ifs at h with h0 hu0 h1 hu1 hu2
          · cases h; rw [hu0]; exact hadj_nxt s
          · cases h; rw [hu1]; exact hadj_prv s
          · cases h; rw [hu2]; exact hadj_nxt (nxt s) }
    have hs0 : s ∈ P.informed 0 := (P.mem_informed_zero_iff).mpr rfl
    have h1 : nxt s ∈ P.informed 1 :=
      (P.mem_informed_succ_iff).mpr (Or.inr ⟨s, hs0, by simp [P]⟩)
    have hs1 : s ∈ P.informed 1 := P.informed_mono (by omega) hs0
    have hne : nxt s ≠ s := (hadj_nxt s).ne.symm
    have h2a : prv s ∈ P.informed 2 :=
      (P.mem_informed_succ_iff).mpr (Or.inr ⟨s, hs1, by simp [P]⟩)
    have h2b : nxt (nxt s) ∈ P.informed 2 :=
      (P.mem_informed_succ_iff).mpr (Or.inr ⟨nxt s, h1, by simp [P, hne]⟩)
    refine canBroadcastFromIn_iff.mpr ⟨P, (P.completesIn_iff).mpr fun v ↦ ?_⟩
    have hcov : v = s ∨ v = nxt s ∨ v = nxt (nxt s) ∨ v = prv s := by
      fin_cases s <;> fin_cases v <;> decide
    rcases hcov with hv | hv | hv | hv <;> rw [hv]
    · exact P.informed_mono (by omega) hs0
    · exact P.informed_mono (by omega) h1
    · exact P.informed_mono (by omega) h2b
    · exact P.informed_mono (by omega) h2a
  · have hnc : G.edgeSet.ncard = G.edgeFinset.card := by
      rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
    rw [hnc]
    have hset : G.edgeFinset = {s(0, 1), s(1, 2), s(2, 3), s(3, 0)} := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_insert,
          Finset.mem_singleton, Sym2.eq_iff, G]
        fin_cases a <;> fin_cases b <;> decide
    rw [hset]
    decide

end Papers.arxiv_2607_07260
