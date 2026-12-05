module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Chudnovsky, Julien Codsi,
   Matjaž Krnc, Martin Milanič, "Excluding paths and bicliques", arXiv:2607.13995,
   https://arxiv.org/abs/2607.13995. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13995.Defs
public import Papers.arxiv_2607_13995.DenseBinaryTree

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Section 4: Harnessing Path Decompositions

This module formalizes Section 4 of
`main.tex` (`arXiv:2607.13995`) under standard Lean axioms,
bounding treedepth and path number of `P_s`-free graphs in terms of pathwidth and deriving the
resulting induced-path lower bound and binary-tree tightness observation.

## Main declarations

* `Papers.arxiv_2607_13995.thm_treedepth_le_of_pathGraph_free`: linear treedepth bound
  `G.treedepth ≤ (s - 1) * G.pathwidth` for `P_s`-free graphs with at least one edge (`s ≥ 3`).
* `Papers.arxiv_2607_13995.thm_pathNumber_le_of_pathGraph_free`: exponential path-number bound
  `G.pathNumber ≤ s ^ G.pathwidth - 1` for `P_s`-free graphs with at least one edge (`s ≥ 3`).
* `Papers.arxiv_2607_13995.pwtopn_tight_binary_trees`,
  `Papers.arxiv_2607_13995.pwtopn_tight_binary_trees_shifted`,
  `Papers.arxiv_2607_13995.pwtopn_tight_binary_trees_counterexample`: tightness of the
  exponential pathwidth dependence witnessed by `T^+_k` (`k - 1` and `2 ^ k - 1`) and `T^+_{k+1}`
  (`k` and `2 ^ (k + 1) - 1`), plus a disproof of the unshifted literal formula.
* `Papers.arxiv_2607_13995.rem_inducedPath_of_pathwidth_lt`: induced-path lower bound of order
  at least `(n + 1) ^ (1 / (k - 1)) - 1` when `G.pathwidth < k` and `n ≤ G.pathNumber`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2607.13995`):
* `\label{thm:pwtotd}` — `thm_treedepth_le_of_pathGraph_free`.
* `\label{thm:pwtopn}` — `thm_pathNumber_le_of_pathGraph_free`.
* Tightness observation (`main.tex` lines 460–462, via `\label{prop:dense-trees}`) —
  `pwtopn_tight_binary_trees`, `pwtopn_tight_binary_trees_shifted`,
  `pwtopn_tight_binary_trees_counterexample`.
* `\label{rem:MR4540912}` — `rem_inducedPath_of_pathwidth_lt`.

## Formalization Notes

* `main.tex` lines 460–462 (`arXiv:2607.13995`): The tightness sentence states that
  `pw(T^+_k) = k` and `pn(T^+_k) = 2^{k+1} - 1` for every positive integer `k` while citing
  `\label{prop:dense-trees}`. By `main.tex` line 237 and Proposition 8 (`\label{prop:dense-trees}`,
  lines 298–300), `T^+_k` has depth `k`, pathwidth `k - 1`, and path number `2^k - 1` (e.g., at
  `k = 1`, `pw(T^+_1) = 0 ≠ 1` and `pn(T^+_1) = 1 ≠ 3`). The intended equality holds for
  `T^+_{k+1}` (`pwtopn_tight_binary_trees_shifted`), and `pwtopn_tight_binary_trees` records the
  actual values `k - 1` and `2 ^ k - 1` for `T^+_k` (`pwtopn_tight_binary_trees_counterexample`
  disproves the unshifted literal claim).
-/

public section

namespace Papers.arxiv_2607_13995

open SimpleGraph

/-! ### Shortest Walks, Induced Paths, and Bag-Hitting Paths -/

private lemma exists_walk_to_getVert {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (k : ℕ), k ≤ p.length →
      ∃ w : G.Walk u (p.getVert k), w.length = k
  | _, _, .nil, 0, _ => ⟨.nil, rfl⟩
  | _, _, .nil, k + 1, hk => by simp at hk
  | _, _, .cons _ _, 0, _ => ⟨.nil, rfl⟩
  | _, _, .cons hadj q, k + 1, hk => by
    simp only [Walk.length_cons, Nat.add_le_add_iff_right] at hk
    obtain ⟨w, hw⟩ := exists_walk_to_getVert q k hk
    exact ⟨.cons hadj w, by simp [hw]⟩

private lemma exists_walk_from_getVert {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (k : ℕ), k ≤ p.length →
      ∃ w : G.Walk (p.getVert k) v, w.length = p.length - k
  | _, _, .nil, 0, _ => ⟨.nil, rfl⟩
  | _, _, .nil, k + 1, hk => by simp at hk
  | _, _, .cons hadj q, 0, _ => ⟨.cons hadj q, rfl⟩
  | _, _, .cons _ q, k + 1, hk => by
    simp only [Walk.length_cons, Nat.add_le_add_iff_right] at hk
    obtain ⟨w, hw⟩ := exists_walk_from_getVert q k hk
    exact ⟨w, by change w.length = q.length + 1 - (k + 1); omega⟩

private lemma shortestWalk_adj_getVert_eq_succ {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.length = G.dist u v) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ p.length) (hadj : G.Adj (p.getVert i) (p.getVert j)) :
    i + 1 = j := by
  have hi : i ≤ p.length := hij.trans hj
  obtain ⟨w₁, hw₁⟩ := exists_walk_to_getVert p i hi
  obtain ⟨w₂, hw₂⟩ := exists_walk_from_getVert p j hj
  have hle : p.length ≤ (w₁.append (.cons hadj w₂)).length := hp ▸ G.dist_le _
  rw [Walk.length_append, Walk.length_cons, hw₁, hw₂] at hle
  have hne : i ≠ j := by
    rintro rfl
    exact hadj.ne rfl
  omega

private def shortestWalkEmbedding {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.length = G.dist u v) : pathGraph (p.length + 1) ↪g G where
  toFun i := p.getVert i.val
  inj' := by
    have hpath : p.IsPath := p.isPath_of_length_eq_dist hp
    intro i j hij
    dsimp only at hij
    have hi : i.val ≤ p.length := Nat.lt_succ_iff.mp i.isLt
    have hj : j.val ≤ p.length := Nat.lt_succ_iff.mp j.isLt
    rw [p.getVert_eq_support_getElem hi, p.getVert_eq_support_getElem hj] at hij
    exact Fin.ext (hpath.support_nodup.getElem_inj_iff.mp hij)
  map_rel_iff' := by
    intro i j
    change G.Adj (p.getVert i.val) (p.getVert j.val) ↔ (pathGraph (p.length + 1)).Adj i j
    constructor
    · intro hadj
      rw [pathGraph_adj]
      rcases le_total i.val j.val with hij | hji
      · exact .inl (shortestWalk_adj_getVert_eq_succ hp hij (Nat.lt_succ_iff.mp j.isLt) hadj)
      · exact .inr (shortestWalk_adj_getVert_eq_succ hp hji (Nat.lt_succ_iff.mp i.isLt)
          hadj.symm)
    · intro hadj
      rw [pathGraph_adj] at hadj
      rcases hadj with hij | hji
      · have hilt : i.val < p.length := by omega
        simpa [hij] using p.adj_getVert_succ hilt
      · have hjlt : j.val < p.length := by omega
        exact (hji ▸ p.adj_getVert_succ hjlt).symm

private def pathGraphEmbeddingLE {m n : ℕ} (hmn : m ≤ n) : pathGraph m ↪g pathGraph n where
  toFun := Fin.castLE hmn
  inj' := Fin.castLE_injective hmn
  map_rel_iff' := by
    intro i j
    simp [pathGraph_adj]

private lemma connected_induce_walk_support {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : (G.induce {x : V | x ∈ p.support}).Connected := by
  classical
  let S : Set V := {x : V | x ∈ p.support}
  have _ : Nonempty S := ⟨⟨u, p.start_mem_support⟩⟩
  have toStart : ∀ x : S, (G.induce S).Reachable ⟨u, p.start_mem_support⟩ x := by
    rintro ⟨x, hx⟩
    exact ⟨(p.takeUntil x hx).induce S fun z hz ↦ p.support_takeUntil_subset_support hx hz⟩
  exact Connected.mk fun x y ↦ (toStart x).symm.trans (toStart y)

private lemma exists_shortestPath_hitting_bags {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {s : ℕ} (hs : 1 ≤ s)
    (hfree : G.IsInducedSubgraphFree (pathGraph s)) :
    ∃ S : Set V, S.Nonempty ∧ S.ncard ≤ s - 1 ∧
      (G.induce Sᶜ).pathwidth ≤ G.pathwidth - 1 := by
  classical
  have _ : Nonempty V := hconn.nonempty
  obtain ⟨m, X, hX, hbags⟩ := exists_isPathDecompositionOfWidthLe_bag_nonempty G
  have hm : 1 ≤ m := hX.1.one_le
  let i₀ : Fin m := ⟨0, hm⟩
  let i₁ : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
  obtain ⟨a₁, ha₁⟩ := hbags i₀
  obtain ⟨aₘ, haₘ⟩ := hbags i₁
  obtain ⟨P, hP⟩ := hconn.exists_walk_length_eq_dist a₁ aₘ
  let S : Set V := {x : V | x ∈ P.support}
  have hSne : S.Nonempty := ⟨a₁, P.start_mem_support⟩
  have hP_lt : P.length + 1 < s := by
    by_contra! hge
    let emb : pathGraph s ↪g G := (shortestWalkEmbedding P hP).comp (pathGraphEmbeddingLE hge)
    exact (isInducedSubgraphFree_iff G (pathGraph s)).mp hfree |>.false emb
  have hScard : S.ncard ≤ s - 1 := by
    have hsub : S ⊆ (P.support.toFinset : Set V) := fun x hx ↦ by
      simpa [S] using hx
    have hle1 : S.ncard ≤ P.support.toFinset.card := by
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    have hle2 : P.support.toFinset.card ≤ P.support.length := List.toFinset_card_le _
    rw [Walk.length_support] at hle2
    omega
  have hSconn : (G.induce S).Connected := connected_induce_walk_support P
  obtain ⟨l, k, _, hIcc⟩ := hX.1.exists_icc_bag_inter_nonempty_of_connected hSconn
  have hl0 : l ≤ i₀ := ((hIcc i₀).mp ⟨a₁, ha₁, P.start_mem_support⟩).1
  have hk1 : i₁ ≤ k := ((hIcc i₁).mp ⟨aₘ, haₘ, P.end_mem_support⟩).2
  have hhit : ∀ i : Fin m, (X i ∩ S).Nonempty := fun i ↦ by
    have h0i : i₀ ≤ i := Fin.le_def.mpr (Nat.zero_le _)
    have hi1 : i ≤ i₁ := Fin.le_def.mpr (Nat.le_pred_of_lt i.isLt)
    exact (hIcc i).mpr ⟨hl0.trans h0i, hi1.trans hk1⟩
  exact ⟨S, hSne, hScard, pathwidth_induce_compl_le_sub_one_of_forall_bag_inter_nonempty hX hhit⟩

private lemma natCard_connectedComponent_lt_of_not_connected {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hnc : ¬ G.Connected) (C : G.ConnectedComponent) :
    Nat.card C < Nat.card V := by
  have hne : C.supp ≠ Set.univ := by
    intro huniv
    apply hnc
    refine Connected.mk fun u v ↦ ConnectedComponent.exact ?_
    have hu : G.connectedComponentMk u = C :=
      (ConnectedComponent.mem_supp_iff C u).mp (huniv ▸ Set.mem_univ u)
    have hv : G.connectedComponentMk v = C :=
      (ConnectedComponent.mem_supp_iff C v).mp (huniv ▸ Set.mem_univ v)
    exact hu.trans hv.symm
  have hex : ∃ w : V, w ∉ C.supp := by
    by_contra! hall
    exact hne (Set.eq_univ_of_forall hall)
  obtain ⟨w, hw⟩ := hex
  exact Finite.card_subtype_lt hw

private lemma pathwidth_ge_one_of_ne_bot {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G ≠ ⊥) : 1 ≤ G.pathwidth :=
  Nat.pos_of_ne_zero (mt pathwidth_eq_zero_iff.mp hG)

private lemma nonempty_of_ne_bot {V : Type*} {G : SimpleGraph V} (hG : G ≠ ⊥) : Nonempty V := by
  by_contra! hE
  apply hG
  ext u
  exact isEmptyElim u

private lemma pathNumber_le_sub_one_of_pathwidth_le_one {s : ℕ} (hs : 1 ≤ s)
    {V : Type*} [Finite V] {G : SimpleGraph V} (hpw : G.pathwidth ≤ 1)
    (hfree : G.IsInducedSubgraphFree (pathGraph s)) :
    G.pathNumber ≤ s - 1 := by
  have htw : G.treewidth ≤ 1 := G.treewidth_le_pathwidth.trans hpw
  have hacyc : G.IsAcyclic := treewidth_le_one_iff_isAcyclic.mp htw
  have hlt : G.pathNumber < s := hacyc.pathNumber_lt_of_isInducedSubgraphFree_pathGraph hs hfree
  omega

/-! ### Theorem 11: Linear Treedepth Bound -/

private lemma treedepth_le_of_pathGraph_free_aux.{u} {s : ℕ} (hs : 3 ≤ s) :
    ∀ (n : ℕ) (U : Type u) [Finite U] (G : SimpleGraph U),
      Nat.card U ≤ n → G ≠ ⊥ → G.IsInducedSubgraphFree (pathGraph s) →
      G.treedepth ≤ (s - 1) * G.pathwidth := fun n ↦
  Nat.strongRecOn n fun n ih U _ G hcard hG hfree ↦ by
    have hpw1 : 1 ≤ G.pathwidth := pathwidth_ge_one_of_ne_bot hG
    by_cases hpw_le : G.pathwidth ≤ 1
    · have hpn := pathNumber_le_sub_one_of_pathwidth_le_one (by omega) hpw_le hfree
      have htd : G.treedepth ≤ s - 1 := G.treedepth_le_pathNumber.trans hpn
      have hmul : s - 1 ≤ (s - 1) * G.pathwidth :=
        Nat.le_mul_of_pos_right (s - 1) (by omega)
      exact htd.trans hmul
    · have hpw2 : 2 ≤ G.pathwidth := by omega
      have hNE : Nonempty U := nonempty_of_ne_bot hG
      let ⟨v₀⟩ := hNE
      have _ : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk v₀⟩
      by_cases hconn : G.Connected
      · obtain ⟨S, ⟨v, hvS⟩, hScard, hSpw⟩ :=
          exists_shortestPath_hitting_bags hconn (by omega) hfree
        have hdel : G.treedepth ≤ (G.induce Sᶜ).treedepth + (s - 1) :=
          (G.treedepth_le_induce_compl_add_ncard S).trans (Nat.add_le_add_left hScard _)
        by_cases hbot : G.induce Sᶜ = ⊥
        · have htd1 : (G.induce Sᶜ).treedepth ≤ 1 := treedepth_le_one_iff_eq_bot.mpr hbot
          have hmul : 2 * (s - 1) ≤ (s - 1) * G.pathwidth := by
            rw [Nat.mul_comm 2 (s - 1)]
            exact Nat.mul_le_mul_left (s - 1) hpw2
          omega
        · have hcard_lt : Nat.card ↑(Sᶜ) < n :=
            (Finite.card_subtype_lt (Set.notMem_compl_iff.mpr hvS)).trans_le hcard
          have hih := ih _ hcard_lt ↑(Sᶜ) (G.induce Sᶜ) le_rfl hbot (hfree.induce Sᶜ)
          have hih' : (G.induce Sᶜ).treedepth ≤ (s - 1) * (G.pathwidth - 1) :=
            hih.trans (Nat.mul_le_mul_left (s - 1) hSpw)
          have hstep : (s - 1) * (G.pathwidth - 1) + (s - 1) = (s - 1) * G.pathwidth := by
            rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hpw1]
          omega
      · rw [(fact1_components G).2.1]
        refine ciSup_le fun C ↦ ?_
        by_cases hCbot : C.toSimpleGraph = ⊥
        · have htd1 : C.toSimpleGraph.treedepth ≤ 1 := treedepth_le_one_iff_eq_bot.mpr hCbot
          have hmul : 2 * (s - 1) ≤ (s - 1) * G.pathwidth := by
            rw [Nat.mul_comm 2 (s - 1)]
            exact Nat.mul_le_mul_left (s - 1) hpw2
          omega
        · have hcard_lt : Nat.card C < n :=
            (natCard_connectedComponent_lt_of_not_connected hconn C).trans_le hcard
          have hih := ih _ hcard_lt C C.toSimpleGraph le_rfl hCbot (hfree.induce C.supp)
          exact hih.trans (Nat.mul_le_mul_left (s - 1) (G.pathwidth_induce_le C.supp))

/-- Let `s ≥ 3` and let `G` be a finite `P_s`-free graph with at least one edge (`G ≠ ⊥`). Then
`G.treedepth ≤ (s - 1) * G.pathwidth`. -/
theorem thm_treedepth_le_of_pathGraph_free {s : ℕ} (hs : 3 ≤ s)
    {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G ≠ ⊥) (hfree : G.IsInducedSubgraphFree (pathGraph s)) :
    G.treedepth ≤ (s - 1) * G.pathwidth :=
  treedepth_le_of_pathGraph_free_aux hs (Nat.card V) V G le_rfl hG hfree

/-! ### Exponential Path-Number Bound -/

private lemma pathNumber_le_of_pathGraph_free_aux.{u} {s : ℕ} (hs : 3 ≤ s) :
    ∀ (n : ℕ) (U : Type u) [Finite U] (G : SimpleGraph U),
      Nat.card U ≤ n → G ≠ ⊥ → G.IsInducedSubgraphFree (pathGraph s) →
      G.pathNumber ≤ s ^ G.pathwidth - 1 := fun n ↦
  Nat.strongRecOn n fun n ih U _ G hcard hG hfree ↦ by
    have hpw1 : 1 ≤ G.pathwidth := pathwidth_ge_one_of_ne_bot hG
    by_cases hpw_le : G.pathwidth ≤ 1
    · have hpw_eq : G.pathwidth = 1 := by omega
      have hpn := pathNumber_le_sub_one_of_pathwidth_le_one (by omega) hpw_le hfree
      simpa [hpw_eq] using hpn
    · have hpw2 : 2 ≤ G.pathwidth := by omega
      have hNE : Nonempty U := nonempty_of_ne_bot hG
      let ⟨v₀⟩ := hNE
      have _ : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk v₀⟩
      by_cases hconn : G.Connected
      · obtain ⟨S, ⟨v, hvS⟩, hScard, hSpw⟩ :=
          exists_shortestPath_hitting_bags hconn (by omega) hfree
        have hdel : G.pathNumber ≤ s * (G.induce Sᶜ).pathNumber + (s - 1) := by
          have h := G.pathNumber_le_of_induce_compl (S := S) (k := s - 1) hScard
          rwa [Nat.sub_add_cancel (by omega : 1 ≤ s)] at h
        by_cases hbot : G.induce Sᶜ = ⊥
        · have hpn1 : (G.induce Sᶜ).pathNumber ≤ 1 := pathNumber_le_one_iff_eq_bot.mpr hbot
          have hsi : s * (G.induce Sᶜ).pathNumber ≤ s := by
            simpa using Nat.mul_le_mul_left s hpn1
          have h2s : 2 * s ≤ s ^ 2 := by
            rw [Nat.pow_two]
            exact Nat.mul_le_mul_right s (by omega)
          have hpow : s ^ 2 ≤ s ^ G.pathwidth := Nat.pow_le_pow_right (by omega) hpw2
          omega
        · have hcard_lt : Nat.card ↑(Sᶜ) < n :=
            (Finite.card_subtype_lt (Set.notMem_compl_iff.mpr hvS)).trans_le hcard
          have hih := ih _ hcard_lt ↑(Sᶜ) (G.induce Sᶜ) le_rfl hbot (hfree.induce Sᶜ)
          have hpow_le : s ^ (G.induce Sᶜ).pathwidth ≤ s ^ (G.pathwidth - 1) :=
            Nat.pow_le_pow_right (by omega) hSpw
          have hih' : (G.induce Sᶜ).pathNumber ≤ s ^ (G.pathwidth - 1) - 1 := by omega
          have hp_pos : 1 ≤ s ^ (G.pathwidth - 1) := Nat.one_le_pow _ _ (by omega)
          obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le' hp_pos
          have hpow_eq : s ^ G.pathwidth = s * q + s := by
            calc s ^ G.pathwidth
                = s ^ ((G.pathwidth - 1) + 1) := by rw [Nat.sub_add_cancel hpw1]
              _ = s * s ^ (G.pathwidth - 1) := by rw [Nat.pow_succ']
              _ = s * (q + 1) := by rw [hq]
              _ = s * q + s := by rw [Nat.mul_add, Nat.mul_one]
          have hmul_le : s * (G.induce Sᶜ).pathNumber ≤ s * q := by
            apply Nat.mul_le_mul_left
            omega
          omega
      · rw [(fact1_components G).2.2]
        refine ciSup_le fun C ↦ ?_
        by_cases hCbot : C.toSimpleGraph = ⊥
        · have hpn1 : C.toSimpleGraph.pathNumber ≤ 1 := pathNumber_le_one_iff_eq_bot.mpr hCbot
          have hpow : 3 ^ 2 ≤ s ^ G.pathwidth :=
            (Nat.pow_le_pow_left (by omega : 3 ≤ s) 2).trans
              (Nat.pow_le_pow_right (by omega) hpw2)
          omega
        · have hcard_lt : Nat.card C < n :=
            (natCard_connectedComponent_lt_of_not_connected hconn C).trans_le hcard
          have hih := ih _ hcard_lt C C.toSimpleGraph le_rfl hCbot (hfree.induce C.supp)
          have hpow : s ^ C.toSimpleGraph.pathwidth ≤ s ^ G.pathwidth :=
            Nat.pow_le_pow_right (by omega) (G.pathwidth_induce_le C.supp)
          omega

/-- Let `s ≥ 3` and let `G` be a finite `P_s`-free graph with at least one edge (`G ≠ ⊥`). Then
`G.pathNumber ≤ s ^ G.pathwidth - 1`. -/
theorem thm_pathNumber_le_of_pathGraph_free {s : ℕ} (hs : 3 ≤ s)
    {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G ≠ ⊥) (hfree : G.IsInducedSubgraphFree (pathGraph s)) :
    G.pathNumber ≤ s ^ G.pathwidth - 1 :=
  pathNumber_le_of_pathGraph_free_aux hs (Nat.card V) V G le_rfl hG hfree

/-! ### Tightness Observation and Induced-Path Remark -/

/-- The transitive closures `denseBinaryTree k hk` (`T^+_k`) are `P_4`-free with `pathwidth = k - 1`
and `pathNumber = 2 ^ k - 1`, witnessing that exponential dependence on pathwidth cannot be
avoided. -/
theorem pwtopn_tight_binary_trees {k : ℕ} (hk : 1 ≤ k) :
    (denseBinaryTree k hk).IsInducedSubgraphFree (pathGraph 4) ∧
      (denseBinaryTree k hk).pathwidth = k - 1 ∧
      (denseBinaryTree k hk).pathNumber = 2 ^ k - 1 := by
  refine ⟨(prop8c_path4_biclique22_free hk).1, ?_, (prop8b_traceable_pathNumber hk).2.1⟩
  have hpw := (prop8d_parameters hk).2.1
  omega

/-- With the depth index shifted to `k + 1`, `T^+_{k+1}` is `P_4`-free with `pathwidth = k` and
`pathNumber = 2 ^ (k + 1) - 1`. -/
theorem pwtopn_tight_binary_trees_shifted {k : ℕ} (hk : 1 ≤ k) :
    (denseBinaryTree (k + 1) (by omega)).IsInducedSubgraphFree (pathGraph 4) ∧
      (denseBinaryTree (k + 1) (by omega)).pathwidth = k ∧
      (denseBinaryTree (k + 1) (by omega)).pathNumber = 2 ^ (k + 1) - 1 := by
  have h := pwtopn_tight_binary_trees (k := k + 1) (by omega)
  exact ⟨h.1, by simpa using h.2.1, h.2.2⟩

/-- Counterexample refuting the unshifted tightness equalities `pw(T^+_k) = k` and
`pn(T^+_k) = 2 ^ (k + 1) - 1` for every `k ≥ 1` (witnessed at `k = 1`). -/
theorem pwtopn_tight_binary_trees_counterexample :
    ∃ (k : ℕ) (hk : 1 ≤ k),
      (denseBinaryTree k hk).pathwidth ≠ k ∧
      (denseBinaryTree k hk).pathNumber ≠ 2 ^ (k + 1) - 1 := by
  refine ⟨1, le_rfl, ?_⟩
  have h := pwtopn_tight_binary_trees (k := 1) le_rfl
  omega

/-- For every integer `k ≥ 2`, if `G` is a finite graph with `G.pathwidth < k` and
`n ≤ G.pathNumber` (i.e., `G` contains a path on `n` vertices), then `G` contains an induced path
of order `m` satisfying `((n : ℝ) + 1) ^ (1 / ((k : ℝ) - 1)) - 1 ≤ m`. -/
theorem rem_inducedPath_of_pathwidth_lt {k n : ℕ} (hk : 2 ≤ k)
    {V : Type*} [Finite V] {G : SimpleGraph V}
    (hpw : G.pathwidth < k) (hpn : n ≤ G.pathNumber) :
    ∃ m : ℕ, ((n : ℝ) + 1) ^ ((1 : ℝ) / ((k : ℝ) - 1)) - 1 ≤ (m : ℝ) ∧
      Nonempty (pathGraph m ↪g G) := by
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · obtain rfl : n = 0 := by omega
    refine ⟨0, ?_, ⟨⟨Function.Embedding.ofIsEmpty, fun {i} ↦ Fin.elim0 i⟩⟩⟩
    simp
  · have hNE : Nonempty V := by
      by_contra! hE
      rw [G.pathNumber_of_isEmpty] at hpn
      omega
    obtain ⟨v₀⟩ := hNE
    refine ⟨1, ?_, ⟨⟨⟨fun _ ↦ v₀, fun _ _ _ ↦ Subsingleton.elim _ _⟩, fun {i j} ↦ ?_⟩⟩⟩
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have hexp : (1 : ℝ) / ((k : ℝ) - 1) ≤ 1 := div_le_one_of_le₀ hk1 (by positivity)
      have hpow : ((1 : ℝ) + 1) ^ ((1 : ℝ) / ((k : ℝ) - 1)) ≤ (2 : ℝ) := by
        calc ((1 : ℝ) + 1) ^ ((1 : ℝ) / ((k : ℝ) - 1))
            = (2 : ℝ) ^ ((1 : ℝ) / ((k : ℝ) - 1)) := by norm_num
          _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
          _ = 2 := Real.rpow_one 2
      linarith
    · rw [Subsingleton.elim i j]
      simp
  · have hG : G ≠ ⊥ := by
      intro hbot
      have hle1 : G.pathNumber ≤ 1 := pathNumber_le_one_iff_eq_bot.mpr hbot
      omega
    have hex_adj : ∃ u v : V, G.Adj u v := by
      by_contra! hno
      apply hG
      ext u v
      simp [hno u v]
    obtain ⟨u, v, huv⟩ := hex_adj
    let S : Set ℕ := {j : ℕ | j ≤ Nat.card V ∧ Nonempty (pathGraph j ↪g G)}
    have h2mem : 2 ∈ S := by
      let f : Fin 2 → V := fun i ↦ if i.val = 0 then u else v
      have hfinj : Function.Injective f := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp [f, huv.ne, huv.ne.symm] at hij ⊢
      have hemb : pathGraph 2 ↪g G :=
        { toFun := f
          inj' := hfinj
          map_rel_iff' := fun {i j} ↦ by
            fin_cases i <;> fin_cases j <;> simp [f, pathGraph_adj, huv, huv.symm] }
      have hcard2 : 2 ≤ Nat.card V := by
        simpa using Nat.card_le_card_of_injective f hfinj
      exact ⟨hcard2, ⟨hemb⟩⟩
    have hbdd : BddAbove S := ⟨Nat.card V, fun _ h ↦ h.1⟩
    let m : ℕ := sSup S
    have hm_mem : m ∈ S := Nat.sSup_mem ⟨2, h2mem⟩ hbdd
    have hm2 : 2 ≤ m := le_csSup hbdd h2mem
    have hfree : G.IsInducedSubgraphFree (pathGraph (m + 1)) := by
      rw [isInducedSubgraphFree_iff]
      refine ⟨fun emb ↦ ?_⟩
      have hcardm : m + 1 ≤ Nat.card V := by
        simpa using Nat.card_le_card_of_injective emb emb.injective
      have hm1_le : m + 1 ≤ m := le_csSup hbdd ⟨hcardm, ⟨emb⟩⟩
      omega
    have hbound := thm_pathNumber_le_of_pathGraph_free (s := m + 1) (by omega) hG hfree
    have hpow_le : (m + 1) ^ G.pathwidth ≤ (m + 1) ^ (k - 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hn_nat : n + 1 ≤ (m + 1) ^ (k - 1) := by
      have h1 : 1 ≤ (m + 1) ^ G.pathwidth := Nat.one_le_pow _ _ (by omega)
      omega
    have hk_real : (1 : ℝ) ≤ (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hk_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
    have hn_real : (n : ℝ) + 1 ≤ ((m : ℝ) + 1) ^ ((k : ℝ) - 1) := by
      have hcast : ((n : ℝ) + 1) ≤ ((m : ℝ) + 1) ^ (k - 1) := by exact_mod_cast hn_nat
      rwa [← Real.rpow_natCast ((m : ℝ) + 1) (k - 1), Nat.cast_sub (by omega), Nat.cast_one]
        at hcast
    have hrpow :
        ((n : ℝ) + 1) ^ ((1 : ℝ) / ((k : ℝ) - 1)) ≤ (m : ℝ) + 1 := by
      calc ((n : ℝ) + 1) ^ ((1 : ℝ) / ((k : ℝ) - 1))
          ≤ (((m : ℝ) + 1) ^ ((k : ℝ) - 1)) ^ ((1 : ℝ) / ((k : ℝ) - 1)) :=
            Real.rpow_le_rpow (by positivity) hn_real (by positivity)
        _ = ((m : ℝ) + 1) ^ (((k : ℝ) - 1) * ((1 : ℝ) / ((k : ℝ) - 1))) := by
            rw [← Real.rpow_mul hm_nonneg]
        _ = ((m : ℝ) + 1) ^ (1 : ℝ) := by
            rw [mul_one_div_cancel hk_pos.ne']
        _ = (m : ℝ) + 1 := Real.rpow_one _
    exact ⟨m, by linarith, hm_mem.2⟩

end Papers.arxiv_2607_13995
