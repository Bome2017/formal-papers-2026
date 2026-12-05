module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kleitos Papadopoulos, "An $O(n^5)$-Time
   Algorithm for Optimal Broadcast Domination", arXiv:2605.20526,
   https://arxiv.org/abs/2605.20526. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20526.Structure
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# General peel-one-ball reduction and correctness of Algorithm 2

Formalization of Section 5 (`lem:candidatefeasible`, `lem:no-singleton-peel`, `lem:optconsidered`,
and abstract correctness of Algorithm 2 `Fast-Optimal-Broadcast`) of Kleitos Papadopoulos,
*An $O(n^5)$-Time Algorithm for Optimal Broadcast Domination* (`arXiv:2605.20526`).

## Main definitions

* `peelSingletonBroadcast`: candidate broadcast for a singleton residual `{y}` (`f(x) = k`,
  `f(y) = 1`).
* `peelExtendBroadcast`: candidate broadcast combining peeled ball `(x, k)` with a residual
  broadcast `g` on `H = G[V \ B_G(x, k)]` capped at `ecc_G(v)`.

## Main results

* `peelEmpty_isDominatingBroadcast`, `peelSingleton_isDominatingBroadcast`,
  `peelExtend_isDominatingBroadcast` (`lem:candidatefeasible`): every candidate broadcast
  considered by Algorithm 2 is a legal dominating broadcast of `G`.
* `residual_card_ne_one_of_efficient` (`lem:no-singleton-peel`): peeling an active ball from an
  efficient dominating broadcast on a connected graph with at least two vertices never leaves a
  one-vertex residual graph.
* `exists_peel_optimal_candidate` (`lem:optconsidered`): Algorithm 2 considers a candidate of
  cost `γ_b(G)` for any optimal path-broadcast solver on connected residual graphs.
-/

public section

namespace Papers.arxiv_2605_20526

open SimpleGraph

section PeelReduction

variable {V : Type*}

/-- Candidate broadcast for the singleton-residual branch of Algorithm 2: assigns power `k` to
the peeled center `x`, power `1` to the unique residual vertex `y`, and `0` elsewhere. -/
def peelSingletonBroadcast [DecidableEq V] (x y : V) (k : ℕ) : V → ℕ :=
  fun v => if v = x then k else if v = y then 1 else 0

/-- Evaluation of `peelSingletonBroadcast` at the peeled center `x`. -/
@[simp] theorem peelSingletonBroadcast_self [DecidableEq V] (x y : V) (k : ℕ) :
    peelSingletonBroadcast x y k x = k := by
  simp [peelSingletonBroadcast]

/-- Evaluation of `peelSingletonBroadcast` at the residual vertex `y ≠ x`. -/
theorem peelSingletonBroadcast_right [DecidableEq V] {x y : V} (hxy : y ≠ x) (k : ℕ) :
    peelSingletonBroadcast x y k y = 1 := by
  simp [peelSingletonBroadcast, hxy]

/-- Evaluation of `peelSingletonBroadcast` away from `x` and `y`. -/
theorem peelSingletonBroadcast_of_ne [DecidableEq V] {x y v : V} (hvx : v ≠ x) (hvy : v ≠ y)
    (k : ℕ) : peelSingletonBroadcast x y k v = 0 := by
  simp [peelSingletonBroadcast, hvx, hvy]

/-- Candidate broadcast for the connected-residual branch of Algorithm 2: assigns power `k` to
`x`, power `min (g v) (ecc_G v)` to each `v ∈ V \ B_G(x, k)`, and `0` elsewhere. -/
noncomputable def peelExtendBroadcast [DecidableEq V] (G : SimpleGraph V) (x : V)
    (k : ℕ) (g : ((closedBall G x k)ᶜ : Set V) → ℕ) : V → ℕ :=
  fun v =>
    let _ := Classical.dec (v ∈ (closedBall G x k)ᶜ)
    if v = x then k
    else if hv : v ∈ (closedBall G x k)ᶜ then min (g ⟨v, hv⟩) (graphEccent G v)
    else 0

/-- Evaluation of `peelExtendBroadcast` at the peeled center `x`. -/
@[simp] theorem peelExtendBroadcast_self [DecidableEq V] (G : SimpleGraph V) (x : V) (k : ℕ)
    (g : ((closedBall G x k)ᶜ : Set V) → ℕ) :
    peelExtendBroadcast G x k g x = k := by
  simp [peelExtendBroadcast]

/-- Evaluation of `peelExtendBroadcast` on a residual vertex `v ∈ (closedBall G x k)ᶜ`. -/
theorem peelExtendBroadcast_of_mem [DecidableEq V] (G : SimpleGraph V) (x : V) (k : ℕ)
    (g : ((closedBall G x k)ᶜ : Set V) → ℕ) {v : V} (hv : v ∈ (closedBall G x k)ᶜ) :
    peelExtendBroadcast G x k g v = min (g ⟨v, hv⟩) (graphEccent G v) := by
  have hvx : v ≠ x := fun h => hv (h ▸ mem_closedBall_self G x k)
  simp [peelExtendBroadcast, hvx, hv]

/-- Evaluation of `peelExtendBroadcast` on a non-center vertex inside `closedBall G x k`. -/
theorem peelExtendBroadcast_of_not_mem [DecidableEq V] (G : SimpleGraph V) (x : V) (k : ℕ)
    (g : ((closedBall G x k)ᶜ : Set V) → ℕ) {v : V} (hvx : v ≠ x)
    (hv : v ∉ (closedBall G x k)ᶜ) :
    peelExtendBroadcast G x k g v = 0 := by
  simp [peelExtendBroadcast, hvx, hv]

/-- Cost of `peelSingletonBroadcast x y k` when `x ≠ y`. -/
theorem broadcastCost_peelSingletonBroadcast [Finite V] [DecidableEq V] {x y : V} (hxy : x ≠ y)
    (k : ℕ) : broadcastCost (peelSingletonBroadcast x y k) = k + 1 := by
  have := Fintype.ofFinite V
  rw [broadcastCost_eq_sum]
  have hsplit : ∑ v : V, peelSingletonBroadcast x y k v =
      (peelSingletonBroadcast x y k x + peelSingletonBroadcast x y k y) +
        ∑ v ∈ ({x, y} : Finset V)ᶜ, peelSingletonBroadcast x y k v := by
    rw [← Finset.sum_pair hxy, Finset.sum_add_sum_compl {x, y}]
  have hrest : ∑ v ∈ ({x, y} : Finset V)ᶜ, peelSingletonBroadcast x y k v = 0 := by
    refine Finset.sum_eq_zero fun v hv => ?_
    have hn : v ∉ ({x, y} : Finset V) := Finset.mem_compl.mp hv
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [peelSingletonBroadcast, hn.1, hn.2]
  rw [hsplit, hrest, Nat.add_zero]
  simp [peelSingletonBroadcast, hxy.symm]

/-- Cost of `peelExtendBroadcast G x k g`. -/
theorem broadcastCost_peelExtendBroadcast [Finite V] [DecidableEq V] (G : SimpleGraph V)
    (x : V) (k : ℕ) (g : ((closedBall G x k)ᶜ : Set V) → ℕ) :
    broadcastCost (peelExtendBroadcast G x k g) =
      k + ∑ᶠ u : ((closedBall G x k)ᶜ : Set V), min (g u) (graphEccent G u.1) := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite ((closedBall G x k)ᶜ : Set V)
  rw [broadcastCost_eq_sum, finsum_eq_sum_of_fintype]
  let S : Set V := (closedBall G x k)ᶜ
  let Sfin : Finset V := Finset.univ.filter (· ∈ S)
  have hx_notin : x ∉ Sfin := by simp [Sfin, S]
  have hsplit : ∑ v : V, peelExtendBroadcast G x k g v =
      (∑ v ∈ Sfin, peelExtendBroadcast G x k g v) +
        ∑ v ∈ Sfinᶜ, peelExtendBroadcast G x k g v :=
    (Finset.sum_add_sum_compl Sfin _).symm
  have hS_eq : ∑ v ∈ Sfin, peelExtendBroadcast G x k g v =
      ∑ u : S, min (g u) (graphEccent G u.1) := by
    rw [Finset.sum_subtype Sfin (p := (· ∈ S)) (fun v => by simp [Sfin])]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hux : u.1 ≠ x := fun h => by
      have hu2 := u.2; rw [h] at hu2; exact hu2 (mem_closedBall_self G x k)
    simp only [peelExtendBroadcast, hux, ↓reduceIte]
    split_ifs with hv
    · rfl
    · exact absurd u.2 hv
  have hSc_eq : ∑ v ∈ Sfinᶜ, peelExtendBroadcast G x k g v = k := by
    rw [Finset.sum_eq_single x]
    · simp [peelExtendBroadcast]
    · intro v hv hvx
      have hvnS : v ∉ S := by
        simp only [Sfin, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact hv
      simp only [peelExtendBroadcast, hvx, ↓reduceIte]
      split_ifs with hv'
      · exact absurd hv' hvnS
      · rfl
    · intro hx; exact absurd (Finset.mem_compl.mpr hx_notin) hx
  rw [hsplit, hS_eq, hSc_eq, add_comm]

/-- **Lemma 5.1 (`lem:candidatefeasible`, empty residual case)**: If `V \ B_G(x, k) = ∅` and
`1 ≤ k ≤ rad(G)`, then `singleBroadcast x k` is a dominating broadcast of `G`. -/
theorem peelEmpty_isDominatingBroadcast [Finite V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) {x : V} {k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ graphRadius G)
    (hempty : (closedBall G x k)ᶜ = ∅) :
    IsDominatingBroadcast G (singleBroadcast x k) := by
  refine ⟨fun v => ?_, fun u => ?_⟩
  · by_cases hvx : v = x
    · rw [hvx, singleBroadcast_self]
      exact hkr.trans (graphRadius_le_diam hG)
    · rw [singleBroadcast_of_ne hvx]
      exact Nat.zero_le _
  · refine ⟨x, by rw [singleBroadcast_self]; omega, ?_⟩
    rw [singleBroadcast_self]
    by_contra hu
    have hmem : u ∈ (closedBall G x k)ᶜ := hu
    rw [hempty] at hmem
    exact hmem

/-- **Lemma 5.1 (`lem:candidatefeasible`, singleton residual case)**: If `V \ B_G(x, k) = {y}`
and `1 ≤ k ≤ rad(G)` on a connected graph with at least two vertices, then
`peelSingletonBroadcast x y k` is a dominating broadcast of `G`. -/
theorem peelSingleton_isDominatingBroadcast [Finite V] [Nontrivial V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {x y : V} {k : ℕ}
    (hk1 : 1 ≤ k) (hkr : k ≤ graphRadius G)
    (hsing : (closedBall G x k)ᶜ = {y}) :
    IsDominatingBroadcast G (peelSingletonBroadcast x y k) := by
  have hy_not : y ∉ closedBall G x k := by
    have : y ∈ (closedBall G x k)ᶜ := by rw [hsing]; exact Set.mem_singleton y
    exact this
  have hxy : x ≠ y := fun h => hy_not (h ▸ mem_closedBall_self G x k)
  have hdiam1 : 1 ≤ G.diam := one_le_diam hG
  refine ⟨fun v => ?_, fun u => ?_⟩
  · by_cases hvx : v = x
    · simp only [peelSingletonBroadcast, hvx, ↓reduceIte]
      exact hkr.trans (graphRadius_le_diam hG)
    · by_cases hvy : v = y
      · simp only [peelSingletonBroadcast, hvy, hxy.symm, ↓reduceIte]
        exact hdiam1
      · simp [peelSingletonBroadcast, hvx, hvy]
  · by_cases hu : u ∈ closedBall G x k
    · refine ⟨x, ?_, ?_⟩
      · simp [peelSingletonBroadcast]; omega
      · simpa [peelSingletonBroadcast] using hu
    · have huy : u = y := by
        have hmem : u ∈ (closedBall G x k)ᶜ := hu
        rw [hsing] at hmem
        exact hmem
      subst huy
      refine ⟨u, ?_, ?_⟩
      · simp [peelSingletonBroadcast, hxy.symm]
      · exact mem_closedBall_self G u _

/-- **Lemma 5.1 (`lem:candidatefeasible`, connected residual case)**: If `H = G[V \ B_G(x, k)]`
is connected, `1 ≤ k ≤ rad(G)`, and `g` is a dominating broadcast of `H`, then
`peelExtendBroadcast G x k g` is a dominating broadcast of `G`. -/
theorem peelExtend_isDominatingBroadcast [Finite V] [Nontrivial V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {x : V} {k : ℕ}
    (hk1 : 1 ≤ k) (hkr : k ≤ graphRadius G)
    (hH : (G.induce (closedBall G x k)ᶜ).Connected)
    {g : ((closedBall G x k)ᶜ : Set V) → ℕ}
    (hg : IsDominatingBroadcast (G.induce (closedBall G x k)ᶜ) g) :
    IsDominatingBroadcast G (peelExtendBroadcast G x k g) := by
  let S : Set V := (closedBall G x k)ᶜ
  let H := G.induce S
  refine ⟨fun v => ?_, fun u => ?_⟩
  · by_cases hvx : v = x
    · simp only [peelExtendBroadcast, hvx, ↓reduceIte]
      exact hkr.trans (graphRadius_le_diam hG)
    · simp only [peelExtendBroadcast, hvx, ↓reduceIte]
      split_ifs with hvS
      · exact (min_le_right _ _).trans (graphEccent_le_diam hG v)
      · exact Nat.zero_le _
  · by_cases huS : u ∈ S
    · obtain ⟨a, ha_pos, hua⟩ := hg.dominates ⟨u, huS⟩
      have hax : a.1 ≠ x := fun h => by
        have ha2 := a.2; rw [h] at ha2; exact ha2 (mem_closedBall_self G x k)
      have hval : peelExtendBroadcast G x k g a.1 = min (g a) (graphEccent G a.1) := by
        simp only [peelExtendBroadcast, hax, ↓reduceIte]
        split_ifs with ha'
        · rfl
        · exact absurd a.2 ha'
      refine ⟨a.1, ?_, ?_⟩
      · rw [hval]
        have hecc := one_le_graphEccent hG a.1
        omega
      · rw [hval, mem_closedBall_iff_dist hG]
        have hd1 : G.dist a.1 u ≤ H.dist a ⟨u, huS⟩ :=
          SimpleGraph.Hom.dist_le (SimpleGraph.Embedding.induce S).toHom (hH a ⟨u, huS⟩)
        have hd2 : H.dist a ⟨u, huS⟩ ≤ g a := (mem_closedBall_iff_dist hH).mp hua
        have hd3 : G.dist a.1 u ≤ graphEccent G a.1 := dist_le_graphEccent hG a.1 u
        exact le_min (hd1.trans hd2) hd3
    · refine ⟨x, ?_, ?_⟩
      · simp [peelExtendBroadcast]; omega
      · simp only [peelExtendBroadcast, ↓reduceIte]
        exact not_not.mp huS

/-- **Lemma 5.2 (`lem:no-singleton-peel`)**: Let `G` be a connected graph with at least two
vertices, and let `f` be an efficient dominating broadcast of `G`. If `0 < f x`, then
`G[V \ B_G(x, f(x))]` is not a one-vertex graph. -/
theorem residual_card_ne_one_of_efficient [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {f : V → ℕ} (hf : IsEfficientBroadcast G f) {x : V} (hx : 0 < f x) :
    Nat.card ((closedBall G x (f x))ᶜ : Set V) ≠ 1 := by
  intro hcard1
  -- Extract the unique vertex `y ∉ B_G(x, f(x))`.
  have := Fintype.ofFinite ((closedBall G x (f x))ᶜ : Set V)
  rw [Nat.card_eq_fintype_card] at hcard1
  obtain ⟨y, hy_uniq⟩ := Fintype.card_eq_one_iff.mp hcard1
  -- `y` is dominated by some active vertex `a ≠ x`; efficiency forces `a = y`.
  obtain ⟨a, ha_pos, hya⟩ := hf.isDominating.dominates y.1
  have hax : a ≠ x := fun h => y.2 (h ▸ hya)
  have ha_notball : a ∉ closedBall G x (f x) := fun hab =>
    Set.disjoint_left.mp (hf.pairwise_disjoint a x ha_pos hx hax)
      (mem_closedBall_self G a (f a)) hab
  have hay : a = y.1 := congrArg Subtype.val (hy_uniq ⟨a, ha_notball⟩)
  subst hay
  -- Since `G` is connected and nontrivial, `y.1` has a neighbor `z`.
  have hex_z : ∃ z : V, G.Adj y.1 z := by
    have hni := SimpleGraph.Preconnected.not_isIsolated hG.preconnected y.1
    by_contra hno
    push Not at hno
    exact hni hno
  obtain ⟨z, hz_adj⟩ := hex_z
  -- Since `y.1` is the only vertex outside `B_G(x, f(x))` and `z ≠ y.1`, `z ∈ B_G(x, f(x))`.
  have hz_ball : z ∈ closedBall G x (f x) := by
    by_contra hz_not
    have hza : z = y.1 := congrArg Subtype.val (hy_uniq ⟨z, hz_not⟩)
    exact hz_adj.ne hza.symm
  -- But `f y.1 ≥ 1` implies `z ∈ B_G(y.1, f(y.1))`, contradicting efficiency.
  have hz_ball_a : z ∈ closedBall G y.1 (f y.1) := by
    rw [mem_closedBall_iff_dist hG, dist_eq_one_iff_adj.mpr hz_adj]
    omega
  exact Set.disjoint_left.mp (hf.pairwise_disjoint y.1 x ha_pos hx hax) hz_ball_a hz_ball

/-- **Lemma 5.3 (`lem:optconsidered`)**: On a connected graph `G` with at least two vertices,
Algorithm 2 visits a pair `(x, k)` with `1 ≤ k ≤ rad(G)` whose candidate broadcast attains the
exact optimum cost `γ_b(G)` for every optimal path-broadcast solution `g` on the residual graph
`H = G[V \ B_G(x, k)]`. -/
theorem exists_peel_optimal_candidate [Finite V] [Nontrivial V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) :
    ∃ (x : V) (k : ℕ), 1 ≤ k ∧ k ≤ graphRadius G ∧
      let S : Set V := (closedBall G x k)ᶜ
      (S = ∅ ∧ broadcastCost (singleBroadcast x k) = broadcastDominationNumber G) ∨
        (2 ≤ Nat.card S ∧ (G.induce S).Connected ∧
          ∀ g : S → ℕ, IsOptimalPathBroadcast (G.induce S) g →
            broadcastCost (peelExtendBroadcast G x k g) = broadcastDominationNumber G) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨f, x, hf, heff, hx_pos, hpeel⟩ := exists_peel_optimal_broadcast hG
  let k : ℕ := f x
  have hk1 : 1 ≤ k := hx_pos
  have hkr : k ≤ graphRadius G := le_graphRadius_of_isOptimalBroadcast hG hf x
  let S : Set V := (closedBall G x k)ᶜ
  have hne1 : Nat.card S ≠ 1 := residual_card_ne_one_of_efficient hG heff hx_pos
  refine ⟨x, k, hk1, hkr, ?_⟩
  rcases hpeel with hempty | ⟨hH_conn, hopt_eq⟩
  · -- Empty residual case: `k = cost(f) = γ_b(G)`.
    left
    refine ⟨hempty, ?_⟩
    rw [broadcastCost_singleBroadcast]
    have hdom := peelEmpty_isDominatingBroadcast hG hk1 hkr hempty
    have hge : broadcastDominationNumber G ≤ k := by
      simpa using broadcastDominationNumber_le_cost hdom
    have hle : k ≤ broadcastDominationNumber G := by
      rw [← hf.cost_eq]
      exact apply_le_broadcastCost f x
    omega
  · -- Connected residual case: `|S| ≥ 2` and `k + γ_path(H) = γ_b(G)`.
    right
    have hS_ne : S.Nonempty := by
      obtain ⟨y⟩ := hH_conn.nonempty
      exact ⟨y.1, y.2⟩
    have hcard_pos : 0 < Nat.card S := by
      have := Fintype.ofFinite S
      rw [Nat.card_eq_fintype_card]
      obtain ⟨y, hy⟩ := hS_ne
      exact Fintype.card_pos_iff.mpr ⟨⟨y, hy⟩⟩
    have hcard_ge2 : 2 ≤ Nat.card S := by omega
    refine ⟨hcard_ge2, hH_conn, fun g hg => ?_⟩
    have hcand_dom : IsDominatingBroadcast G (peelExtendBroadcast G x k g) :=
      peelExtend_isDominatingBroadcast hG hk1 hkr hH_conn
        hg.isPathEfficient.isEfficient.isDominating
    have hge : broadcastDominationNumber G ≤ broadcastCost (peelExtendBroadcast G x k g) :=
      broadcastDominationNumber_le_cost hcand_dom
    -- Prove `k + broadcastCost g ≤ broadcastCost f` via `f` restricted to `S`.
    have hNontrivS : Nontrivial S := by
      have := Fintype.ofFinite S
      rw [Nat.card_eq_fintype_card] at hcard_ge2
      exact Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    let H := G.induce S
    have hcap_le : broadcastCost (peelExtendBroadcast G x k g) ≤ k + broadcastCost g := by
      have := Fintype.ofFinite S
      rw [broadcastCost_peelExtendBroadcast, broadcastCost_eq_sum, finsum_eq_sum_of_fintype]
      refine Nat.add_le_add_left (Finset.sum_le_sum fun u _ => min_le_left _ _) k
    -- Bound `γ_b(H) ≤ broadcastCost f - k` using the restriction `f_H` of `f` to `S`.
    have hγH_le : broadcastDominationNumber H + k ≤ broadcastCost f := by
      -- Restrict `f` to `S`, capping at `H.diam` if needed (preserving domination on `H`).
      let fH : S → ℕ := fun u => min (f u.1) H.diam
      have hfH_dom : IsDominatingBroadcast H fH := by
        refine ⟨fun u => min_le_right _ _, fun z => ?_⟩
        obtain ⟨a, ha_pos, hza⟩ := hf.isDominating.dominates z.1
        have hax : a ≠ x := fun h => by subst h; exact z.2 hza
        have ha_sub : closedBall G a (f a) ⊆ S := fun w hw =>
          Set.disjoint_left.mp (heff.pairwise_disjoint a x ha_pos hx_pos hax) hw
        have haS : a ∈ S := ha_sub (mem_closedBall_self G a (f a))
        have hdiam_pos : 1 ≤ H.diam := one_le_diam hH_conn
        refine ⟨⟨a, haS⟩, by dsimp only [fH]; omega, ?_⟩
        rw [mem_closedBall_iff_dist hH_conn]
        have hzaH : z ∈ closedBall H ⟨a, haS⟩ (f a) :=
          (mem_closedBall_induce_iff (a := ⟨a, haS⟩) (p := f a) ha_sub z).mpr hza
        have hd1 : H.dist ⟨a, haS⟩ z ≤ f a := (mem_closedBall_iff_dist hH_conn).mp hzaH
        have hd2 : H.dist ⟨a, haS⟩ z ≤ H.diam :=
          SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp hH_conn)
        exact le_min hd1 hd2
      have hcost_fH : broadcastCost fH + k ≤ broadcastCost f := by
        have := Fintype.ofFinite S
        rw [broadcastCost_eq_sum, broadcastCost_eq_sum]
        let Sfin : Finset V := Finset.univ.filter (· ∈ S)
        have hx_mem : x ∈ Sfinᶜ := by simp [Sfin, S]
        have hsplit : ∑ v : V, f v = (∑ v ∈ Sfin, f v) + ∑ v ∈ Sfinᶜ, f v :=
          (Finset.sum_add_sum_compl Sfin f).symm
        have hS_le : ∑ u : S, fH u ≤ ∑ v ∈ Sfin, f v := by
          rw [Finset.sum_subtype Sfin (p := (· ∈ S)) (fun v => by simp [Sfin]) f]
          exact Finset.sum_le_sum fun u _ => min_le_left _ _
        have hx_le : k ≤ ∑ v ∈ Sfinᶜ, f v :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx_mem
        omega
      have hle := broadcastDominationNumber_le_cost hfH_dom
      omega
    have hg_eq : broadcastCost g = broadcastDominationNumber H := hg.cost_eq.trans hopt_eq.symm
    have hcost_f : broadcastCost f = broadcastDominationNumber G := hf.cost_eq
    omega

end PeelReduction

end Papers.arxiv_2605_20526
