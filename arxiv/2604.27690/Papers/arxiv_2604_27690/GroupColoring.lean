module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hirotaka Yoneda, Masataka Yoneda, "Online
   Coloring for Graphs of Large Odd Girth", arXiv:2604.27690, https://arxiv.org/abs/2604.27690.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_27690.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Online Group Coloring (Section 3)

This module formalizes the online group coloring problem and proves Theorem `thm:group-coloring-1`
of H. Yoneda and M. Yoneda, *Online Coloring for Graphs of Large Odd Girth* (`arXiv:2604.27690`,
Section 3, `main.tex:227-251`).

## Main definitions

* `groupNeighborsAt`: the neighborhood of vertex `t`'s group in the group neighbor graph `H` at
  the moment `t` arrives.
* `ValidGroupInstance`: the problem guarantees of Definition 4 (`main.tex:231-235`): no edges
  within any group, and degree at most `Δ` in `H` at the arrival of each vertex.
* `OnlineGroupColoringAlg`: a deterministic, causally online group coloring algorithm.
* `groupColorAlg`: the deterministic algorithm of Theorem `thm:group-coloring-1`
  (`main.tex:241-251`).

## Main results

* `groupColorAlg_valid`: `groupColorAlg` produces a proper coloring on every valid instance.
* `groupColorAlg_numColors_le`: `groupColorAlg` uses at most `⌊Δ⌋₊ ^ 2 + 2` (hence `≤ Δ ^ 2 + 2`)
  colors.
* `thm_group_coloring_1`: Theorem `thm:group-coloring-1` (`main.tex:237-239`).
-/

public section

namespace Papers.arxiv_2604_27690

open SimpleGraph

/-! ### 1. Problem Definition and Online Causality -/

/-- The neighborhood of `grp t` in the group neighbor graph `H` at the arrival of vertex `t`
(consisting of all groups connected by an edge of `G` to `grp t` among vertices `0, …, t`). -/
noncomputable def groupNeighborsAt {n : ℕ} (G : SimpleGraph (Fin n)) (grp : Fin n → ℕ)
    (t : Fin n) : Finset ℕ := by
  classical
  exact (Finset.univ.filter fun u : Fin n ↦
    u.1 ≤ t.1 ∧ ∃ v : Fin n, v.1 ≤ t.1 ∧ grp v = grp t ∧ G.Adj v u).image grp

/-- Membership characterization for `groupNeighborsAt`. -/
theorem mem_groupNeighborsAt {n : ℕ} {G : SimpleGraph (Fin n)} {grp : Fin n → ℕ}
    {t : Fin n} {j : ℕ} :
    j ∈ groupNeighborsAt G grp t ↔
      ∃ u v : Fin n, u.1 ≤ t.1 ∧ v.1 ≤ t.1 ∧ grp v = grp t ∧ grp u = j ∧ G.Adj v u := by
  classical
  simp only [groupNeighborsAt, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, ⟨hu, v, hv, hgv, hadj⟩, hgu⟩
    exact ⟨u, v, hu, hv, hgv, hgu, hadj⟩
  · rintro ⟨u, v, hu, hv, hgv, hgu, hadj⟩
    exact ⟨u, ⟨hu, v, hv, hgv, hadj⟩, hgu⟩

/-- `groupNeighborsAt` depends only on the prefix graph and group labels up to `t`. -/
theorem groupNeighborsAt_prefix {n : ℕ} (G : SimpleGraph (Fin n)) (grp : Fin n → ℕ)
    (t : ℕ) (ht : t < n) :
    groupNeighborsAt (prefixGraph G t ht)
        (fun i : Fin (t + 1) ↦ grp ⟨i.1, lt_of_lt_of_le i.2 (Nat.succ_le_of_lt ht)⟩)
        (Fin.last t) =
      groupNeighborsAt G grp ⟨t, ht⟩ := by
  ext j
  rw [mem_groupNeighborsAt, mem_groupNeighborsAt]
  constructor
  · rintro ⟨u, v, -, -, hgv, hgu, hadj⟩
    rw [prefixGraph_adj] at hadj
    exact ⟨⟨u.1, lt_of_lt_of_le u.2 (Nat.succ_le_of_lt ht)⟩,
      ⟨v.1, lt_of_lt_of_le v.2 (Nat.succ_le_of_lt ht)⟩,
      Nat.lt_succ_iff.mp u.2, Nat.lt_succ_iff.mp v.2, hgv, hgu, hadj⟩
  · rintro ⟨u, v, hu, hv, hgv, hgu, hadj⟩
    refine ⟨⟨u.1, Nat.lt_succ_of_le hu⟩, ⟨v.1, Nat.lt_succ_of_le hv⟩,
      hu, hv, hgv, hgu, ?_⟩
    rw [prefixGraph_adj]
    exact hadj

/-- Definition 4 (`main.tex:231-235`): a valid instance of the online group coloring problem with
parameter `Δ ≥ 0`. -/
structure ValidGroupInstance {n : ℕ} (G : SimpleGraph (Fin n)) (grp : Fin n → ℕ)
    (Δ : ℝ) : Prop where
  /-- No edges connect two vertices in the same group. -/
  no_intra_edge : ∀ u v : Fin n, G.Adj u v → grp u ≠ grp v
  /-- When vertex `t` arrives, its group has degree at most `Δ` in the neighbor graph `H`. -/
  degree_le : ∀ t : Fin n, ((groupNeighborsAt G grp t).card : ℝ) ≤ Δ

/-- A deterministic online group coloring algorithm. At step `t`, it sees only the induced subgraph
and group assignments on `Fin (t + 1)` and outputs a color in `ℕ` for vertex `t`. -/
@[ext]
structure OnlineGroupColoringAlg where
  /-- Color assigned to vertex `Fin.last t` given the prefix graph and group labels on `Fin (t+1)`.
  -/
  color : ∀ t : ℕ, SimpleGraph (Fin (t + 1)) → (Fin (t + 1) → ℕ) → ℕ

namespace OnlineGroupColoringAlg

/-- Run an online group coloring algorithm on `(G, grp)`. -/
def run (A : OnlineGroupColoringAlg) {n : ℕ} (G : SimpleGraph (Fin n))
    (grp : Fin n → ℕ) : Fin n → ℕ :=
  fun i ↦ A.color i.1 (prefixGraph G i.1 i.2)
    (fun j ↦ grp ⟨j.1, lt_of_lt_of_le j.2 (Nat.succ_le_of_lt i.2)⟩)

/-- Evaluation of `OnlineGroupColoringAlg.run` at vertex `i`. -/
theorem run_apply (A : OnlineGroupColoringAlg) {n : ℕ} (G : SimpleGraph (Fin n))
    (grp : Fin n → ℕ) (i : Fin n) :
    A.run G grp i = A.color i.1 (prefixGraph G i.1 i.2)
      (fun j ↦ grp ⟨j.1, lt_of_lt_of_le j.2 (Nat.succ_le_of_lt i.2)⟩) := by
  simp [run]

/-- Properness of the coloring produced by `A` on `(G, grp)`. -/
def ValidOn (A : OnlineGroupColoringAlg) {n : ℕ} (G : SimpleGraph (Fin n))
    (grp : Fin n → ℕ) : Prop :=
  ∀ u v : Fin n, G.Adj u v → A.run G grp u ≠ A.run G grp v

/-- Characterization of `OnlineGroupColoringAlg.ValidOn`. -/
theorem validOn_iff (A : OnlineGroupColoringAlg) {n : ℕ} (G : SimpleGraph (Fin n))
    (grp : Fin n → ℕ) :
    A.ValidOn G grp ↔ ∀ u v : Fin n, G.Adj u v → A.run G grp u ≠ A.run G grp v :=
  Iff.rfl

/-- Number of distinct colors used by `A` on `(G, grp)`. -/
noncomputable def numColors (A : OnlineGroupColoringAlg) {n : ℕ}
    (G : SimpleGraph (Fin n)) (grp : Fin n → ℕ) : ℕ := by
  classical
  exact (Finset.univ.image (A.run G grp)).card

/-- Formula for `OnlineGroupColoringAlg.numColors`. -/
theorem numColors_eq (A : OnlineGroupColoringAlg) {n : ℕ}
    (G : SimpleGraph (Fin n)) (grp : Fin n → ℕ) :
    A.numColors G grp = by classical exact (Finset.univ.image (A.run G grp)).card := by
  simp [numColors]

/-- Online causality: if two instances agree on their first `k` vertices and group labels, `A`
assigns the same colors to those `k` vertices. -/
theorem run_eq_of_prefix_eq (A : OnlineGroupColoringAlg) {n₁ n₂ k : ℕ}
    (hk₁ : k ≤ n₁) (hk₂ : k ≤ n₂)
    (G₁ : SimpleGraph (Fin n₁)) (G₂ : SimpleGraph (Fin n₂))
    (grp₁ : Fin n₁ → ℕ) (grp₂ : Fin n₂ → ℕ)
    (hpref : G₁.comap (Fin.castLEEmb hk₁) = G₂.comap (Fin.castLEEmb hk₂))
    (hgrp : ∀ j : Fin k, grp₁ (Fin.castLE hk₁ j) = grp₂ (Fin.castLE hk₂ j))
    (i : Fin k) :
    A.run G₁ grp₁ (Fin.castLE hk₁ i) = A.run G₂ grp₂ (Fin.castLE hk₂ i) := by
  have hG : prefixGraph G₁ i.1 (lt_of_lt_of_le i.2 hk₁) =
      prefixGraph G₂ i.1 (lt_of_lt_of_le i.2 hk₂) := by
    ext u v
    rw [prefixGraph_adj, prefixGraph_adj]
    have hEq := congrFun (congrFun (congrArg SimpleGraph.Adj hpref)
      ⟨u.1, lt_of_lt_of_le u.2 (Nat.succ_le_of_lt i.2)⟩)
      ⟨v.1, lt_of_lt_of_le v.2 (Nat.succ_le_of_lt i.2)⟩
    simpa [comap_adj, Fin.castLEEmb_apply, Fin.castLE] using hEq
  have hg : (fun j : Fin (i.1 + 1) ↦
      grp₁ ⟨j.1, lt_of_lt_of_le j.2 (Nat.succ_le_of_lt (lt_of_lt_of_le i.2 hk₁))⟩) =
      (fun j : Fin (i.1 + 1) ↦
      grp₂ ⟨j.1, lt_of_lt_of_le j.2 (Nat.succ_le_of_lt (lt_of_lt_of_le i.2 hk₂))⟩) := by
    funext j
    exact hgrp ⟨j.1, lt_of_lt_of_le j.2 (Nat.succ_le_of_lt i.2)⟩
  simp only [run, Fin.val_castLE, hG, hg]

end OnlineGroupColoringAlg

/-! ### 2. The Algorithm of Theorem `thm:group-coloring-1` -/

/-- Internal state of `groupColorAlg`: current color `cur i` and history `used i` for each group.
-/
@[ext]
structure GroupColorState where
  /-- Current active color of each group `i` (initialized to `0`). -/
  cur : ℕ → ℕ
  /-- Set of all colors ever used for group `i` (initialized to `{0}`). -/
  used : ℕ → Finset ℕ

/-- Initial state: every group starts with current color `0` and history `{0}`. -/
def groupColorInit : GroupColorState :=
  ⟨fun _ ↦ 0, fun _ ↦ {0}⟩

/-- Single online step of `groupColorAlg` given the current group `g` and its neighbor groups `N`
in the current neighbor graph `H`. -/
noncomputable def groupColorStep (st : GroupColorState) (g : ℕ) (N : Finset ℕ) :
    GroupColorState × ℕ := by
  classical
  let forbidden : Finset ℕ := N.biUnion st.used
  if st.cur g ∈ forbidden then
    let c := mex forbidden
    exact (⟨Function.update st.cur g c, Function.update st.used g (insert c (st.used g))⟩, c)
  else
    exact (st, st.cur g)

/-- Run `groupColorStep` across prefixes `0, …, t` of `(H, grp)`. -/
noncomputable def groupColorRunPrefix :
    ∀ t : ℕ, SimpleGraph (Fin (t + 1)) → (Fin (t + 1) → ℕ) → GroupColorState × ℕ
  | 0, H, grp =>
    groupColorStep groupColorInit (grp (Fin.last 0)) (groupNeighborsAt H grp (Fin.last 0))
  | t + 1, H, grp =>
    let prev := groupColorRunPrefix t
      (H.comap (Fin.castLEEmb (Nat.le_succ (t + 1))))
      (fun j ↦ grp j.castSucc)
    groupColorStep prev.1 (grp (Fin.last (t + 1))) (groupNeighborsAt H grp (Fin.last (t + 1)))

/-- The deterministic online group coloring algorithm of Theorem `thm:group-coloring-1`
(`main.tex:241-251`). -/
noncomputable def groupColorAlg : OnlineGroupColoringAlg :=
  ⟨fun t H grp ↦ (groupColorRunPrefix t H grp).2⟩

/-- State of `groupColorAlg` after processing the first `k` vertices of `(G, grp)`. -/
noncomputable def groupStateAt {n : ℕ} (G : SimpleGraph (Fin n)) (grp : Fin n → ℕ) :
    ∀ k : ℕ, k ≤ n → GroupColorState
  | 0, _ => groupColorInit
  | k + 1, hk =>
    (groupColorStep (groupStateAt G grp k (Nat.le_of_succ_le hk))
      (grp ⟨k, hk⟩) (groupNeighborsAt G grp ⟨k, hk⟩)).1

private theorem groupColorRunPrefix_eq {n : ℕ} (G : SimpleGraph (Fin n)) (grp : Fin n → ℕ) :
    ∀ (t : ℕ) (ht : t < n),
      groupColorRunPrefix t (prefixGraph G t ht)
          (fun j : Fin (t + 1) ↦ grp ⟨j.1, lt_of_lt_of_le j.2 (Nat.succ_le_of_lt ht)⟩) =
        groupColorStep (groupStateAt G grp t (le_of_lt ht))
          (grp ⟨t, ht⟩) (groupNeighborsAt G grp ⟨t, ht⟩)
  | 0, ht => by
    simp only [groupColorRunPrefix, groupStateAt, Fin.val_last]
    rw [groupNeighborsAt_prefix G grp 0 ht]
  | t + 1, ht => by
    have ih := groupColorRunPrefix_eq G grp t (Nat.lt_of_succ_lt ht)
    simp only [groupColorRunPrefix, prefixGraph_comap_castLE, Fin.val_last]
    have hfun :
        (fun j : Fin (t + 1) ↦
          grp ⟨(j.castSucc : Fin (t + 2)).1,
            lt_of_lt_of_le (j.castSucc : Fin (t + 2)).2 (Nat.succ_le_of_lt ht)⟩) =
        (fun j : Fin (t + 1) ↦
          grp ⟨j.1, lt_of_lt_of_le j.2 (Nat.succ_le_of_lt (Nat.lt_of_succ_lt ht))⟩) := rfl
    rw [hfun, ih, groupNeighborsAt_prefix G grp (t + 1) ht]
    rfl

private theorem groupColorAlg_run_eq {n : ℕ} (G : SimpleGraph (Fin n)) (grp : Fin n → ℕ)
    (i : Fin n) :
    groupColorAlg.run G grp i =
      (groupColorStep (groupStateAt G grp i.1 (le_of_lt i.2))
        (grp i) (groupNeighborsAt G grp i)).2 := by
  simpa [groupColorAlg, OnlineGroupColoringAlg.run] using
    congrArg Prod.snd (groupColorRunPrefix_eq G grp i.1 i.2)

/-! ### 3. Invariant Analysis and Proof of Theorem `thm:group-coloring-1` -/

/-- Ghost history: the neighbor set of group `i` at the most recent arrival in group `i` strictly
before step `k` (or `∅` if no vertex in group `i` has arrived before step `k`). -/
private noncomputable def lastNbrsAt {n : ℕ} (G : SimpleGraph (Fin n)) (grp : Fin n → ℕ) :
    ∀ k : ℕ, k ≤ n → ℕ → Finset ℕ
  | 0, _, _ => ∅
  | k + 1, hk, i =>
    if grp ⟨k, hk⟩ = i then groupNeighborsAt G grp ⟨k, hk⟩
    else lastNbrsAt G grp k (Nat.le_of_succ_le hk) i

private structure GroupInv {n : ℕ} (G : SimpleGraph (Fin n)) (grp : Fin n → ℕ) (D : ℕ)
    (k : ℕ) (hk : k ≤ n) : Prop where
  zero_mem : ∀ i, 0 ∈ (groupStateAt G grp k hk).used i
  cur_mem : ∀ i, (groupStateAt G grp k hk).cur i ∈ (groupStateAt G grp k hk).used i
  used_contains_past : ∀ u : Fin n, u.1 < k →
    groupColorAlg.run G grp u ∈ (groupStateAt G grp k hk).used (grp u)
  cur_disjoint_lastNbrs : ∀ i j, j ∈ lastNbrsAt G grp k hk i →
    (groupStateAt G grp k hk).cur i ∉ (groupStateAt G grp k hk).used j
  lastNbrs_sub : ∀ (i : ℕ) (t : Fin n), k ≤ t.1 → grp t = i →
    lastNbrsAt G grp k hk i ⊆ groupNeighborsAt G grp t
  lastNbrs_symm : ∀ (i : ℕ) (t : Fin n), k ≤ t.1 →
    grp t ∈ lastNbrsAt G grp k hk i → i ∈ groupNeighborsAt G grp t
  card_used_erase_zero : ∀ i,
    ((groupStateAt G grp k hk).used i \ {0}).card ≤ (lastNbrsAt G grp k hk i).card
  card_lastNbrs_le : ∀ i, (lastNbrsAt G grp k hk i).card ≤ D
  used_lt_bound : ∀ i c, c ∈ (groupStateAt G grp k hk).used i → c < D ^ 2 + 2

private theorem groupInv_holds {n : ℕ} {G : SimpleGraph (Fin n)} {grp : Fin n → ℕ} {Δ : ℝ}
    (hinst : ValidGroupInstance G grp Δ) (hΔ : 0 ≤ Δ) :
    ∀ (k : ℕ) (hk : k ≤ n), GroupInv G grp ⌊Δ⌋₊ k hk
  | 0, hk => by
    refine
      { zero_mem := fun _ ↦ by simp [groupStateAt, groupColorInit]
        cur_mem := fun _ ↦ by simp [groupStateAt, groupColorInit]
        used_contains_past := fun _ hu ↦ by omega
        cur_disjoint_lastNbrs := fun _ _ hj ↦ by simp [lastNbrsAt] at hj
        lastNbrs_sub := fun _ _ _ _ ↦ by simp [lastNbrsAt]
        lastNbrs_symm := fun _ _ _ h ↦ by simp [lastNbrsAt] at h
        card_used_erase_zero := fun _ ↦ by simp [groupStateAt, groupColorInit, lastNbrsAt]
        card_lastNbrs_le := fun _ ↦ by simp [lastNbrsAt]
        used_lt_bound := fun _ c hc ↦ by
          simp only [groupStateAt, groupColorInit, Finset.mem_singleton] at hc
          subst hc; omega }
  | k + 1, hk => by
    classical
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    have ih := groupInv_holds hinst hΔ k hk'
    set st := groupStateAt G grp k hk' with hst_def
    set v : Fin n := ⟨k, hk⟩
    set g := grp v
    set N := groupNeighborsAt G grp v
    set forbidden := N.biUnion st.used
    have hg_notMem_N : g ∉ N := by
      intro hmem
      obtain ⟨u, w, -, -, hgw, hgu, hadj⟩ := mem_groupNeighborsAt.mp hmem
      exact hinst.no_intra_edge w u hadj (hgw.trans hgu.symm)
    have hN_card : N.card ≤ ⌊Δ⌋₊ := Nat.le_floor (hinst.degree_le v)
    have hstep_eq : groupStateAt G grp (k + 1) hk = (groupColorStep st g N).1 := rfl
    have hrun_v : groupColorAlg.run G grp v = (groupColorStep st g N).2 :=
      groupColorAlg_run_eq G grp v
    have hlast_sub_k : lastNbrsAt G grp k hk' g ⊆ N := ih.lastNbrs_sub g v le_rfl rfl
    have hlast_new_sub : ∀ (i : ℕ) (t : Fin n), k + 1 ≤ t.1 → grp t = i →
        lastNbrsAt G grp (k + 1) hk i ⊆ groupNeighborsAt G grp t := by
      intro i t ht hgt
      simp only [lastNbrsAt]
      split_ifs with hgi
      · intro j hj
        obtain ⟨u, w, hu, hw, hgw, hgu, hadj⟩ := mem_groupNeighborsAt.mp hj
        dsimp only at hu hw
        rw [mem_groupNeighborsAt]
        exact ⟨u, w, by omega, by omega, hgw.trans (hgi.trans hgt.symm), hgu, hadj⟩
      · exact ih.lastNbrs_sub i t (by omega) hgt
    have hlast_new_symm : ∀ (i : ℕ) (t : Fin n), k + 1 ≤ t.1 →
        grp t ∈ lastNbrsAt G grp (k + 1) hk i → i ∈ groupNeighborsAt G grp t := by
      intro i t ht hmem
      simp only [lastNbrsAt] at hmem
      split_ifs at hmem with hgi
      · obtain ⟨u, w, hu, hw, hgw, hgu, hadj⟩ := mem_groupNeighborsAt.mp hmem
        dsimp only at hu hw
        rw [mem_groupNeighborsAt]
        exact ⟨w, u, by omega, by omega, hgu, hgw.trans hgi, hadj.symm⟩
      · exact ih.lastNbrs_symm i t (by omega) hmem
    have hcard_last : ∀ i, (lastNbrsAt G grp (k + 1) hk i).card ≤ ⌊Δ⌋₊ := by
      intro i
      simp only [lastNbrsAt]
      split_ifs with hgi
      · exact hN_card
      · exact ih.card_lastNbrs_le i
    by_cases hconf : st.cur g ∈ forbidden
    · set c := mex forbidden
      have hst_next : groupStateAt G grp (k + 1) hk =
          ⟨Function.update st.cur g c, Function.update st.used g (insert c (st.used g))⟩ := by
        rw [hstep_eq]
        simp [groupColorStep, forbidden, hconf, c]
      have hrun_v_eq : groupColorAlg.run G grp v = c := by
        rw [hrun_v]
        simp [groupColorStep, forbidden, hconf, c]
      have hc_notMem : c ∉ forbidden := mex_notMem forbidden
      have hforb_sub : forbidden ⊆ insert 0 (N.biUnion fun j ↦ st.used j \ {0}) := by
        intro x hx
        obtain ⟨j, hjN, hxj⟩ := Finset.mem_biUnion.mp hx
        by_cases hx0 : x = 0
        · simp [hx0]
        · exact Finset.mem_insert_of_mem
            (Finset.mem_biUnion.mpr ⟨j, hjN, Finset.mem_sdiff.mpr ⟨hxj, by simp [hx0]⟩⟩)
      have hforb_card : forbidden.card ≤ ⌊Δ⌋₊ ^ 2 + 1 := by
        calc forbidden.card
            ≤ (insert 0 (N.biUnion fun j ↦ st.used j \ {0})).card := Finset.card_le_card hforb_sub
          _ ≤ (N.biUnion fun j ↦ st.used j \ {0}).card + 1 := Finset.card_insert_le _ _
          _ ≤ (∑ j ∈ N, (st.used j \ {0}).card) + 1 :=
              Nat.add_le_add_right Finset.card_biUnion_le 1
          _ ≤ (∑ _j ∈ N, ⌊Δ⌋₊) + 1 := by
              refine Nat.add_le_add_right (Finset.sum_le_sum fun j _ ↦ ?_) 1
              exact (ih.card_used_erase_zero j).trans (ih.card_lastNbrs_le j)
          _ = N.card * ⌊Δ⌋₊ + 1 := by simp
          _ ≤ ⌊Δ⌋₊ * ⌊Δ⌋₊ + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right _ hN_card) 1
          _ = ⌊Δ⌋₊ ^ 2 + 1 := by ring
      have hc_lt : c < ⌊Δ⌋₊ ^ 2 + 2 :=
        Nat.lt_succ_of_le ((mex_le_card forbidden).trans hforb_card)
      have hlast_ssub : lastNbrsAt G grp k hk' g ⊂ N := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨hlast_sub_k, ?_⟩
        intro heq
        obtain ⟨j, hjN, hcur_j⟩ := Finset.mem_biUnion.mp hconf
        exact ih.cur_disjoint_lastNbrs g j (heq ▸ hjN) hcur_j
      refine
        { zero_mem := fun i ↦ by
            rw [hst_next]
            by_cases hig : i = g
            · subst hig
              simp only [Function.update_self]
              exact Finset.mem_insert_of_mem (ih.zero_mem g)
            · simp only [Function.update_of_ne hig]
              exact ih.zero_mem i
          cur_mem := fun i ↦ by
            rw [hst_next]
            by_cases hig : i = g
            · subst hig
              simp only [Function.update_self, Finset.mem_insert, true_or]
            · simp only [Function.update_of_ne hig]
              exact ih.cur_mem i
          used_contains_past := fun u hu ↦ by
            rw [hst_next]
            by_cases huk : u.1 = k
            · have huv : u = v := Fin.ext huk
              subst huv
              simp only [hrun_v_eq, g, Function.update_self, Finset.mem_insert, true_or]
            · have hult : u.1 < k := by omega
              have hmem : groupColorAlg.run G grp u ∈ st.used (grp u) :=
                ih.used_contains_past u hult
              by_cases hug : grp u = g
              · rw [hug]
                simp only [Function.update_self]
                exact Finset.mem_insert_of_mem (hug ▸ hmem)
              · simp only [Function.update_of_ne hug]
                exact hmem
          cur_disjoint_lastNbrs := fun i j hj ↦ by
            rw [hst_next]
            by_cases hig : i = g
            · subst hig
              have hjN : j ∈ N := by
                simp only [lastNbrsAt] at hj
                split_ifs at hj with h
                · exact hj
                · exact absurd rfl h
              have hjne : j ≠ g := fun h ↦ hg_notMem_N (h ▸ hjN)
              simp only [Function.update_self, Function.update_of_ne hjne]
              intro hc_in
              exact hc_notMem (Finset.mem_biUnion.mpr ⟨j, hjN, hc_in⟩)
            · have hjold : j ∈ lastNbrsAt G grp k hk' i := by
                simp only [lastNbrsAt] at hj
                split_ifs at hj with h
                · exact absurd h.symm hig
                · exact hj
              simp only [Function.update_of_ne hig]
              by_cases hjg : j = g
              · subst hjg
                simp only [Function.update_self, Finset.mem_insert, not_or]
                refine ⟨?_, ih.cur_disjoint_lastNbrs i g hjold⟩
                intro heq
                have hiN : i ∈ N := ih.lastNbrs_symm i v le_rfl hjold
                exact hc_notMem (Finset.mem_biUnion.mpr ⟨i, hiN, heq ▸ ih.cur_mem i⟩)
              · simp only [Function.update_of_ne hjg]
                exact ih.cur_disjoint_lastNbrs i j hjold
          lastNbrs_sub := hlast_new_sub
          lastNbrs_symm := hlast_new_symm
          card_used_erase_zero := fun i ↦ by
            rw [hst_next]
            by_cases hig : i = g
            · subst hig
              simp only [Function.update_self, lastNbrsAt]
              split_ifs with h
              · have hsub : insert c (st.used g) \ {0} ⊆ insert c (st.used g \ {0}) := by
                  intro x hx
                  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
                  rcases hx.1 with rfl | hmem
                  · exact Or.inl rfl
                  · exact Or.inr ⟨hmem, hx.2⟩
                calc (insert c (st.used g) \ {0}).card
                    ≤ (insert c (st.used g \ {0})).card := Finset.card_le_card hsub
                  _ ≤ (st.used g \ {0}).card + 1 := Finset.card_insert_le _ _
                  _ ≤ (lastNbrsAt G grp k hk' g).card + 1 :=
                      Nat.add_le_add_right (ih.card_used_erase_zero g) 1
                  _ ≤ N.card := Finset.card_lt_card hlast_ssub
              · exact absurd rfl h
            · simp only [Function.update_of_ne hig, lastNbrsAt]
              split_ifs with h
              · exact absurd h.symm hig
              · exact ih.card_used_erase_zero i
          card_lastNbrs_le := hcard_last
          used_lt_bound := fun i x hx ↦ by
            rw [hst_next] at hx
            by_cases hig : i = g
            · subst hig
              simp only [Function.update_self, Finset.mem_insert] at hx
              rcases hx with rfl | hx'
              · exact hc_lt
              · exact ih.used_lt_bound g x hx'
            · simp only [Function.update_of_ne hig] at hx
              exact ih.used_lt_bound i x hx }
    · have hst_next : groupStateAt G grp (k + 1) hk = st := by
        rw [hstep_eq]
        simp [groupColorStep, forbidden, hconf]
      have hrun_v_eq : groupColorAlg.run G grp v = st.cur g := by
        rw [hrun_v]
        simp [groupColorStep, forbidden, hconf]
      refine
        { zero_mem := fun i ↦ hst_next ▸ ih.zero_mem i
          cur_mem := fun i ↦ hst_next ▸ ih.cur_mem i
          used_contains_past := fun u hu ↦ by
            rw [hst_next]
            by_cases huk : u.1 = k
            · have huv : u = v := Fin.ext huk
              subst huv
              rw [hrun_v_eq]
              exact ih.cur_mem g
            · exact ih.used_contains_past u (by omega)
          cur_disjoint_lastNbrs := fun i j hj ↦ by
            rw [hst_next]
            by_cases hig : i = g
            · subst hig
              have hjN : j ∈ N := by
                simp only [lastNbrsAt] at hj
                split_ifs at hj with h
                · exact hj
                · exact absurd rfl h
              intro hmem
              exact hconf (Finset.mem_biUnion.mpr ⟨j, hjN, hmem⟩)
            · have hjold : j ∈ lastNbrsAt G grp k hk' i := by
                simp only [lastNbrsAt] at hj
                split_ifs at hj with h
                · exact absurd h.symm hig
                · exact hj
              exact ih.cur_disjoint_lastNbrs i j hjold
          lastNbrs_sub := hlast_new_sub
          lastNbrs_symm := hlast_new_symm
          card_used_erase_zero := fun i ↦ by
            rw [hst_next]
            simp only [lastNbrsAt]
            split_ifs with hgi
            · subst hgi
              exact (ih.card_used_erase_zero g).trans (Finset.card_le_card hlast_sub_k)
            · exact ih.card_used_erase_zero i
          card_lastNbrs_le := hcard_last
          used_lt_bound := fun i x hx ↦ by
            rw [hst_next] at hx
            exact ih.used_lt_bound i x hx }

/-- `groupColorAlg` produces a proper coloring on every valid online group coloring instance. -/
theorem groupColorAlg_valid {n : ℕ} {G : SimpleGraph (Fin n)} {grp : Fin n → ℕ} {Δ : ℝ}
    (hΔ : 0 ≤ Δ) (hinst : ValidGroupInstance G grp Δ) :
    groupColorAlg.ValidOn G grp := by
  classical
  intro u v huv
  wlog hlt : u.1 < v.1 generalizing u v
  · have hne : u.1 ≠ v.1 := fun h ↦ G.ne_of_adj huv (Fin.ext h)
    exact (this v u huv.symm (by omega)).symm
  have hinv := groupInv_holds hinst hΔ v.1 (le_of_lt v.2)
  have hu_used : groupColorAlg.run G grp u ∈
      (groupStateAt G grp v.1 (le_of_lt v.2)).used (grp u) :=
    hinv.used_contains_past u hlt
  have hgu_mem : grp u ∈ groupNeighborsAt G grp v := by
    rw [mem_groupNeighborsAt]
    exact ⟨u, v, le_of_lt hlt, le_rfl, rfl, rfl, huv.symm⟩
  have hforb : groupColorAlg.run G grp u ∈
      (groupNeighborsAt G grp v).biUnion (groupStateAt G grp v.1 (le_of_lt v.2)).used :=
    Finset.mem_biUnion.mpr ⟨grp u, hgu_mem, hu_used⟩
  intro heq
  have hv_eq := groupColorAlg_run_eq G grp v
  rw [← heq] at hv_eq
  simp only [groupColorStep] at hv_eq
  split_ifs at hv_eq with hconf
  · rw [hv_eq] at hforb
    exact mex_notMem _ hforb
  · rw [hv_eq] at hforb
    exact hconf hforb

/-- Every color assigned by `groupColorAlg` on a valid instance with parameter `Δ ≥ 0` is strictly
smaller than `⌊Δ⌋₊ ^ 2 + 2`. -/
theorem groupColorAlg_run_lt {n : ℕ} {G : SimpleGraph (Fin n)} {grp : Fin n → ℕ} {Δ : ℝ}
    (hΔ : 0 ≤ Δ) (hinst : ValidGroupInstance G grp Δ) (v : Fin n) :
    groupColorAlg.run G grp v < ⌊Δ⌋₊ ^ 2 + 2 := by
  have hinv := groupInv_holds hinst hΔ n le_rfl
  exact hinv.used_lt_bound (grp v) _ (hinv.used_contains_past v v.2)

/-- `groupColorAlg` uses at most `⌊Δ⌋₊ ^ 2 + 2` colors on every valid instance. -/
theorem groupColorAlg_numColors_le_floor {n : ℕ} {G : SimpleGraph (Fin n)} {grp : Fin n → ℕ}
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (hinst : ValidGroupInstance G grp Δ) :
    groupColorAlg.numColors G grp ≤ ⌊Δ⌋₊ ^ 2 + 2 := by
  classical
  have hsub : Finset.univ.image (groupColorAlg.run G grp) ⊆ Finset.range (⌊Δ⌋₊ ^ 2 + 2) := by
    intro c hc
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_range.mpr (groupColorAlg_run_lt hΔ hinst v)
  simpa [OnlineGroupColoringAlg.numColors] using Finset.card_le_card hsub

/-- `groupColorAlg` uses at most `Δ ^ 2 + 2` colors on every valid instance with `Δ ≥ 0`. -/
theorem groupColorAlg_numColors_le {n : ℕ} {G : SimpleGraph (Fin n)} {grp : Fin n → ℕ}
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (hinst : ValidGroupInstance G grp Δ) :
    (groupColorAlg.numColors G grp : ℝ) ≤ Δ ^ 2 + 2 := by
  have h1 : (groupColorAlg.numColors G grp : ℝ) ≤ ((⌊Δ⌋₊ ^ 2 + 2 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (groupColorAlg_numColors_le_floor hΔ hinst)
  have hfl : (⌊Δ⌋₊ : ℝ) ≤ Δ := Nat.floor_le hΔ
  have hfl0 : (0 : ℝ) ≤ (⌊Δ⌋₊ : ℝ) := Nat.cast_nonneg _
  push_cast at h1
  nlinarith

/-- Theorem `thm:group-coloring-1` (`main.tex:237-239`): there exists a deterministic online group
coloring algorithm that uses at most `Δ ^ 2 + 2` colors. -/
theorem thm_group_coloring_1 :
    ∃ A : OnlineGroupColoringAlg,
      ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (grp : Fin n → ℕ) (Δ : ℝ),
        0 ≤ Δ → ValidGroupInstance G grp Δ →
        A.ValidOn G grp ∧ (A.numColors G grp : ℝ) ≤ Δ ^ 2 + 2 :=
  ⟨groupColorAlg, fun _ _ _ hΔ hinst ↦
    ⟨groupColorAlg_valid hΔ hinst, groupColorAlg_numColors_le hΔ hinst⟩⟩

end Papers.arxiv_2604_27690
