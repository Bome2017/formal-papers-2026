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

public import Papers.arxiv_2605_20526.GeneralTheory
public import Papers.arxiv_2605_20526.WordRAM.GeneralCore
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Foundations.Data.List.RowMajor
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Algorithm 2 (`Fast-Optimal-Broadcast`): correctness and Theorem 1.2 / Theorem 5.4

Proves full functional correctness of every subroutine in `WordRAM/GeneralResidual.lean` and
`WordRAM/GeneralCore.lean`, transports `IsOptimalPathBroadcast` across the residual graph
isomorphism `H_res ≃g G[V \ B_G(x, k)]`, defines the standalone `fastOptimalBroadcastProg`, and
establishes **Theorem 1.2 / Theorem 5.4 (`thm:general-main`, `thm:general`)** of Kleitos
Papadopoulos, *An $O(n^5)$-Time Algorithm for Optimal Broadcast Domination* (`arXiv:2605.20526`):
a single uniform, width-blind, randomness-free Word-RAM program computing an optimal broadcast
domination of every connected unweighted graph in `O(n^5)` time and `O(n^3)` working space.

## Main definitions

* `fastOptimalBroadcastProg`: standalone Word-RAM implementation of Algorithm 2 on `encodeGraph G`.

## Main results

* `generalCoreProg_spec`: functional correctness of `generalCoreProg` on any connected graph
  `G` on `Fin c.n` (`2 ≤ c.n`).
* `fastOptimalBroadcastProg_realizesBounded`: `Basis.exact` realization of standalone Algorithm 2.
* `exists_fastOptimalBroadcast_program` (`thm:general-main`, `thm:general`): uniform,
  width-blind, randomness-free Word-RAM realization of Algorithm 2 (`Fast-Optimal-Broadcast`) in
  `O(n^5)` time and `O(n^3)` working space.
-/

public section

namespace Papers.arxiv_2605_20526

open SimpleGraph Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

section IsoTransport

private theorem iso_connected_iff {V₁ V₂ : Type*} {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    (e : H₁ ≃g H₂) : H₁.Connected ↔ H₂.Connected := by
  constructor
  · intro h
    exact
      { preconnected := fun u v => by
          obtain ⟨w⟩ := h (e.symm u) (e.symm v)
          exact ⟨(w.map e.toHom).copy (e.apply_symm_apply u) (e.apply_symm_apply v)⟩
        nonempty := ⟨e h.nonempty.some⟩ }
  · intro h
    exact
      { preconnected := fun u v => by
          obtain ⟨w⟩ := h (e u) (e v)
          exact ⟨(w.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply v)⟩
        nonempty := ⟨e.symm h.nonempty.some⟩ }

private theorem iso_edist_le {V₁ V₂ : Type*} {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    (e : H₁ ≃g H₂) (u v : V₁) : H₂.edist (e u) (e v) ≤ H₁.edist u v := by
  by_cases hr : H₁.Reachable u v
  · obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_dist
    rw [← hr.coe_dist_eq_edist, ← hw]
    exact (SimpleGraph.edist_le (w.map e.toHom)).trans (by simp)
  · have htop : H₁.edist u v = ⊤ := by
      by_contra hne; exact hr (edist_ne_top_iff_reachable.mp hne)
    rw [htop]; exact le_top

private theorem iso_edist {V₁ V₂ : Type*} {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    (e : H₁ ≃g H₂) (u v : V₁) : H₂.edist (e u) (e v) = H₁.edist u v := by
  refine le_antisymm (iso_edist_le e u v) ?_
  have h := iso_edist_le e.symm (e u) (e v)
  simp only [RelIso.symm_apply_apply] at h
  exact h

private theorem iso_mem_closedBall {V₁ V₂ : Type*} {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    (e : H₁ ≃g H₂) (u x : V₁) (p : ℕ) :
    e x ∈ closedBall H₂ (e u) p ↔ x ∈ closedBall H₁ u p := by
  simp only [mem_closedBall_iff, iso_edist]

private theorem iso_diam {V₁ V₂ : Type*} {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    (e : H₁ ≃g H₂) : H₂.diam = H₁.diam := by
  have hed : H₂.ediam = H₁.ediam := by
    refine le_antisymm ?_ ?_
    · refine iSup_le fun a => iSup_le fun b => ?_
      rw [← e.apply_symm_apply a, ← e.apply_symm_apply b, iso_edist]
      exact SimpleGraph.edist_le_ediam
    · refine iSup_le fun a => iSup_le fun b => ?_
      rw [← iso_edist e a b]
      exact SimpleGraph.edist_le_ediam
  exact congrArg ENat.toNat hed

private theorem iso_broadcastCost {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂} (e : H₁ ≃g H₂)
    (g : V₁ → ℕ) : broadcastCost (g ∘ e.symm) = broadcastCost g := by
  have := Fintype.ofFinite V₁
  have := Fintype.ofFinite V₂
  rw [broadcastCost_eq_sum, broadcastCost_eq_sum]
  exact Fintype.sum_equiv e.symm.toEquiv _ _ (fun _ => rfl)

private theorem iso_isDominatingBroadcast {V₁ V₂ : Type*} {H₁ : SimpleGraph V₁}
    {H₂ : SimpleGraph V₂} (e : H₁ ≃g H₂) {g : V₁ → ℕ} :
    IsDominatingBroadcast H₁ g ↔ IsDominatingBroadcast H₂ (g ∘ e.symm) := by
  constructor
  · intro hg
    refine ⟨fun v => ?_, fun x => ?_⟩
    · rw [iso_diam e]; exact hg.le_diam (e.symm v)
    · obtain ⟨u, hu, hxu⟩ := hg.dominates (e.symm x)
      refine ⟨e u, by simpa using hu, ?_⟩
      simpa using (iso_mem_closedBall e u (e.symm x) (g u)).mpr hxu
  · intro hg
    refine ⟨fun v => ?_, fun x => ?_⟩
    · rw [← iso_diam e]; simpa using hg.le_diam (e v)
    · obtain ⟨u, hu, hxu⟩ := hg.dominates (e x)
      refine ⟨e.symm u, hu, ?_⟩
      have h1 : e x ∈ closedBall H₂ (e (e.symm u)) (g (e.symm u)) := by simpa using hxu
      exact (iso_mem_closedBall e (e.symm u) x (g (e.symm u))).mp h1

private theorem iso_isEfficientBroadcast {V₁ V₂ : Type*} {H₁ : SimpleGraph V₁}
    {H₂ : SimpleGraph V₂} (e : H₁ ≃g H₂) {g : V₁ → ℕ} :
    IsEfficientBroadcast H₁ g ↔ IsEfficientBroadcast H₂ (g ∘ e.symm) := by
  constructor
  · intro hg
    refine ⟨(iso_isDominatingBroadcast e).mp hg.isDominating, fun u v hu hv huv => ?_⟩
    rw [Set.disjoint_left]
    intro z hzu hzv
    have hne : e.symm u ≠ e.symm v := fun h => huv (e.symm.injective h)
    have hz1 : e.symm z ∈ closedBall H₁ (e.symm u) (g (e.symm u)) :=
      (iso_mem_closedBall e (e.symm u) (e.symm z) _).mp (by simpa using hzu)
    have hz2 : e.symm z ∈ closedBall H₁ (e.symm v) (g (e.symm v)) :=
      (iso_mem_closedBall e (e.symm v) (e.symm z) _).mp (by simpa using hzv)
    exact Set.disjoint_left.mp (hg.pairwise_disjoint _ _ hu hv hne) hz1 hz2
  · intro hg
    refine ⟨(iso_isDominatingBroadcast e).mpr hg.isDominating, fun u v hu hv huv => ?_⟩
    rw [Set.disjoint_left]
    intro z hzu hzv
    have hne : e u ≠ e v := fun h => huv (e.injective h)
    have hz1 : e z ∈ closedBall H₂ (e u) ((g ∘ e.symm) (e u)) := by
      simpa using (iso_mem_closedBall e u z (g u)).mpr hzu
    have hz2 : e z ∈ closedBall H₂ (e v) ((g ∘ e.symm) (e v)) := by
      simpa using (iso_mem_closedBall e v z (g v)).mpr hzv
    exact Set.disjoint_left.mp (hg.pairwise_disjoint (e u) (e v) (by simpa using hu)
      (by simpa using hv) hne) hz1 hz2

private def iso_dominationGraph {V₁ V₂ : Type*} {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    (e : H₁ ≃g H₂) (g : V₁ → ℕ) :
    dominationGraph H₁ g ≃g dominationGraph H₂ (g ∘ e.symm) where
  toFun u := ⟨e u.1, by simpa using u.2⟩
  invFun v := ⟨e.symm v.1, v.2⟩
  left_inv u := Subtype.ext (e.symm_apply_apply u.1)
  right_inv v := Subtype.ext (e.apply_symm_apply v.1)
  map_rel_iff' := by
    intro u v
    simp only [dominationGraph_adj_iff, Function.comp_apply]
    constructor
    · rintro ⟨hne, x, hx, y, hy, hxy⟩
      refine ⟨fun h => hne (Subtype.ext (by rw [h])), e.symm x, ?_, e.symm y, ?_, ?_⟩
      · exact (iso_mem_closedBall e u.1 (e.symm x) (g u.1)).mp (by simpa using hx)
      · exact (iso_mem_closedBall e v.1 (e.symm y) (g v.1)).mp (by simpa using hy)
      · exact e.symm.map_rel_iff.mpr hxy
    · rintro ⟨hne, x, hx, y, hy, hxy⟩
      refine ⟨fun h => hne (Subtype.ext (e.injective (congrArg Subtype.val h))),
        e x, ?_, e y, ?_, e.map_rel_iff.mpr hxy⟩
      · simpa using (iso_mem_closedBall e u.1 x (g u.1)).mpr hx
      · simpa using (iso_mem_closedBall e v.1 y (g v.1)).mpr hy

private theorem iso_isPathEfficientBroadcast {V₁ V₂ : Type*} {H₁ : SimpleGraph V₁}
    {H₂ : SimpleGraph V₂} (e : H₁ ≃g H₂) {g : V₁ → ℕ} :
    IsPathEfficientBroadcast H₁ g ↔ IsPathEfficientBroadcast H₂ (g ∘ e.symm) := by
  have heq := iso_dominationGraph e g
  constructor
  · rintro ⟨heff, hp⟩
    rw [isPathGraph_iff] at hp
    obtain ⟨k, hk, ⟨isoP⟩⟩ := hp
    exact ⟨(iso_isEfficientBroadcast e).mp heff, isPathGraph_iff.mpr ⟨k, hk, ⟨heq.symm.trans isoP⟩⟩⟩
  · rintro ⟨heff, hp⟩
    rw [isPathGraph_iff] at hp
    obtain ⟨k, hk, ⟨isoP⟩⟩ := hp
    exact ⟨(iso_isEfficientBroadcast e).mpr heff, isPathGraph_iff.mpr ⟨k, hk, ⟨heq.trans isoP⟩⟩⟩

private theorem iso_pathBroadcastDominationNumber {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂} (e : H₁ ≃g H₂) (hH₁ : H₁.Connected) :
    pathBroadcastDominationNumber H₂ = pathBroadcastDominationNumber H₁ := by
  have hH₂ : H₂.Connected := (iso_connected_iff e).mp hH₁
  have hcard : Nat.card V₂ = Nat.card V₁ := Nat.card_congr e.toEquiv.symm
  by_cases hc1 : Nat.card V₁ ≤ 1
  · rw [pathBroadcastDominationNumber_of_card_le_one H₂ (hcard ▸ hc1),
      pathBroadcastDominationNumber_of_card_le_one H₁ hc1]
  · have := Fintype.ofFinite V₁
    have := Fintype.ofFinite V₂
    have : Nontrivial V₁ := Fintype.one_lt_card_iff_nontrivial.mp (by
      rw [← Nat.card_eq_fintype_card]; omega)
    have : Nontrivial V₂ := Fintype.one_lt_card_iff_nontrivial.mp (by
      rw [← Nat.card_eq_fintype_card]; omega)
    refine le_antisymm ?_ ?_
    · obtain ⟨g₁, hg₁⟩ := exists_optimalPathBroadcast hH₁
      have hpe : IsPathEfficientBroadcast H₂ (g₁ ∘ e.symm) :=
        (iso_isPathEfficientBroadcast e).mp hg₁.isPathEfficient
      calc pathBroadcastDominationNumber H₂
          ≤ broadcastCost (g₁ ∘ e.symm) := pathBroadcastDominationNumber_le_cost hpe
        _ = broadcastCost g₁ := iso_broadcastCost e g₁
        _ = pathBroadcastDominationNumber H₁ := hg₁.cost_eq
    · obtain ⟨g₂, hg₂⟩ := exists_optimalPathBroadcast hH₂
      have hpe : IsPathEfficientBroadcast H₁ (g₂ ∘ e) :=
        (iso_isPathEfficientBroadcast e.symm).mp hg₂.isPathEfficient
      calc pathBroadcastDominationNumber H₁
          ≤ broadcastCost (g₂ ∘ e) := pathBroadcastDominationNumber_le_cost hpe
        _ = broadcastCost g₂ := iso_broadcastCost e.symm g₂
        _ = pathBroadcastDominationNumber H₂ := hg₂.cost_eq

private theorem iso_isOptimalPathBroadcast {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂} (e : H₁ ≃g H₂) (hH₁ : H₁.Connected) {g : V₁ → ℕ}
    (hg : IsOptimalPathBroadcast H₁ g) : IsOptimalPathBroadcast H₂ (g ∘ e.symm) :=
  ⟨(iso_isPathEfficientBroadcast e).mp hg.isPathEfficient, by
    rw [iso_broadcastCost e g, iso_pathBroadcastDominationNumber e hH₁, hg.cost_eq]⟩

end IsoTransport

section SubSpecs

/-- Memory invariant for the static input/APSP/eccentricity data of `G`. -/
private def HoldsGData {c : GeneralCtx} (G : SimpleGraph (Fin c.n)) [DecidableRel G.Adj]
    (mem : ℕ → ℕ) : Prop :=
  HoldsAdj G c.adjBase mem ∧
  (∀ u v : Fin c.n, mem (c.gDistBase + u.1 * c.n + v.1) = G.dist u v) ∧
  (∀ v : Fin c.n, mem (c.gEccBase + v.1) = graphEccent G v)

private theorem HoldsGData.of_eq_lt {c : GeneralCtx} {G : SimpleGraph (Fin c.n)}
    [DecidableRel G.Adj] {mem mem' : ℕ → ℕ} (hdisj : c.adjBase + c.n * c.n ≤ c.wsBase)
    (h : HoldsGData G mem) (heq : ∀ a < c.bestOutBase, mem' a = mem a) :
    HoldsGData G mem' := by
  have hglay := c.layout_spec
  refine ⟨fun u v => ?_, fun u v => ?_, fun v => ?_⟩
  · have hlt := List.mul_add_lt_sq u.2 v.2
    rw [heq _ (by omega)]; exact h.1 u v
  · have hlt := List.mul_add_lt_sq u.2 v.2
    rw [heq _ (by omega)]; exact h.2.1 u v
  · rw [heq _ (by omega)]; exact h.2.2 v

/-- Specification of `collectResProg`: enumerates `S = (closedBall G x k)ᶜ` in strictly
increasing order in `resVert[0..res-1]`, returning `res = |S|`. -/
private theorem collectResProg_spec {c : GeneralCtx} {G : SimpleGraph (Fin c.n)}
    [DecidableRel G.Adj] (hG : G.Connected) {s : Memory.State} (hg : HoldsGData G s.mem)
    (x : Fin c.n) (k : ℕ) :
    let res := (Memory.spec 0).clientResult s (collectResProg (c, x.1, k))
    let s' := (Memory.spec 0).clientState s (collectResProg (c, x.1, k))
    let S : Set (Fin c.n) := (closedBall G x k)ᶜ
    s'.frontier = s.frontier ∧
    (∀ a, (a < c.resVertBase ∨ c.resVertBase + c.n ≤ a) → s'.mem a = s.mem a) ∧
    res ≤ c.n ∧
    (∀ i < res, s'.mem (c.resVertBase + i) < c.n) ∧
    (∀ i j, i < j → j < res → s'.mem (c.resVertBase + i) < s'.mem (c.resVertBase + j)) ∧
    (∀ i, i < res → ∀ (hlt : s'.mem (c.resVertBase + i) < c.n),
      (⟨s'.mem (c.resVertBase + i), hlt⟩ : Fin c.n) ∈ S) ∧
    (∀ u : Fin c.n, u ∈ S → ∃ i < res, s'.mem (c.resVertBase + i) = u.1) := by
  have hglay := c.layout_spec
  let S : Set (Fin c.n) := (closedBall G x k)ᶜ
  have hinv := iterate_invariant_of collectResStep (c, x.1, k)
    (fun rem (p : ℕ × ℕ) t => p.1 + rem = c.n ∧ p.2 ≤ p.1 ∧ t.frontier = s.frontier ∧
      (∀ a, (a < c.resVertBase ∨ c.resVertBase + p.2 ≤ a) → t.mem a = s.mem a) ∧
      (∀ i < p.2, t.mem (c.resVertBase + i) < p.1) ∧
      (∀ i j, i < j → j < p.2 → t.mem (c.resVertBase + i) < t.mem (c.resVertBase + j)) ∧
      (∀ i < p.2, ∀ u : Fin c.n, t.mem (c.resVertBase + i) = u.1 → u ∈ S) ∧
      (∀ u : Fin c.n, u.1 < p.1 → u ∈ S → ∃ i < p.2, t.mem (c.resVertBase + i) = u.1))
    (fun rem p t ⟨hsum, hle, hfr, hframe, hlt_u, hinc, hmemS, hcov⟩ => by
      have hu : p.1 < c.n := by omega
      let uf : Fin c.n := ⟨p.1, hu⟩
      have hd_eq : t.mem (c.gDistBase + x.1 * c.n + p.1) = G.dist x uf := by
        have hlt := List.mul_add_lt_sq x.2 hu
        rw [hframe _ (Or.inl (by omega))]
        exact hg.2.1 x uf
      have hiffS : k < G.dist x uf ↔ uf ∈ S := by
        simp only [S, Set.mem_compl_iff, mem_closedBall_iff_dist hG]; omega
      have hev := collectResStep_eval c x.1 k p.1 p.2 t
      have hp_eta : (p.1, p.2) = p := rfl
      rw [hp_eta] at hev
      rw [hev.1, hev.2, hd_eq]
      split_ifs with hgt
      · dsimp only
        refine ⟨by omega, by omega, hfr, fun a ha => ?_, fun i hi => ?_, fun i j hij hj => ?_,
          fun i hi u hu_eq => ?_, fun u hu1 huS => ?_⟩
        · rw [Function.update_of_ne (by omega)]; exact hframe a (by omega)
        · rcases eq_or_ne i p.2 with rfl | hne
          · rw [Function.update_self]; omega
          · rw [Function.update_of_ne (by omega)]
            exact (hlt_u i (by omega)).trans (Nat.lt_succ_self _)
        · rcases eq_or_ne j p.2 with rfl | hne
          · rw [Function.update_self, Function.update_of_ne (by omega)]
            exact hlt_u i (by omega)
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            exact hinc i j hij (by omega)
        · rcases eq_or_ne i p.2 with rfl | hne
          · rw [Function.update_self] at hu_eq
            have hue : u = uf := Fin.ext hu_eq.symm
            exact hue ▸ hiffS.mp hgt
          · rw [Function.update_of_ne (by omega)] at hu_eq
            exact hmemS i (by omega) u hu_eq
        · rcases eq_or_ne u.1 p.1 with heq | hne
          · exact ⟨p.2, Nat.lt_succ_self _, by rw [Function.update_self, heq]⟩
          · obtain ⟨i, hi, hiu⟩ := hcov u (by omega) huS
            exact ⟨i, by omega, by rw [Function.update_of_ne (by omega)]; exact hiu⟩
      · refine ⟨by omega, by omega, hfr, hframe,
          fun i hi => (hlt_u i hi).trans (Nat.lt_succ_self _),
          hinc, hmemS, fun u hu1 huS => ?_⟩
        rcases eq_or_ne u.1 p.1 with heq | hne
        · have hu_eq : u = uf := Fin.ext heq
          exact absurd (hiffS.mpr (hu_eq ▸ huS)) hgt
        · exact hcov u (by omega) huS)
    (n := c.n) (a := (0, 0)) (s := s)
    ⟨Nat.zero_add _, le_rfl, rfl, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ h _ _ => absurd h (Nat.not_lt_zero _),
      fun _ h _ => absurd h (Nat.not_lt_zero _)⟩
  have hev := collectResProg_eval c x.1 k s
  dsimp only
  rw [hev.1, hev.2]
  have hp1 : ((Memory.spec 0).clientResult s (iterate collectResStep (c, x.1, k) c.n (0, 0))).1 =
      c.n := by have := hinv.1; omega
  obtain ⟨_, hle, hfr, hframe, hlt_u, hinc, hmemS, hcov⟩ := hinv
  rw [hp1] at hle hlt_u hcov
  exact ⟨hfr, fun a ha => hframe a (by omega), hle, hlt_u, hinc,
    fun i hi hlt => hmemS i hi ⟨_, hlt⟩ rfl, fun u hu => hcov u u.2 hu⟩

/-- Specification of `buildResAdjProg`: constructs `HoldsAdj H_res c.resAdjBase` for the
induced subgraph on `vert : Fin s → Fin c.n`, preserving everything outside
`[c.resAdjBase, c.resAdjBase + c.n * c.n)`. -/
private theorem buildResAdjProg_spec {c : GeneralCtx} {G : SimpleGraph (Fin c.n)}
    [DecidableRel G.Adj] (hdisj : c.adjBase + c.n * c.n ≤ c.wsBase)
    {s : ℕ} (hsn : s ≤ c.n) {st : Memory.State} (hadj : HoldsAdj G c.adjBase st.mem)
    (hVert : ∀ i : Fin s, st.mem (c.resVertBase + i.1) < c.n)
    (H_res : SimpleGraph (Fin s)) [DecidableRel H_res.Adj]
    (hHadj : ∀ i j : Fin s, H_res.Adj i j ↔
      G.Adj ⟨st.mem (c.resVertBase + i.1), hVert i⟩ ⟨st.mem (c.resVertBase + j.1), hVert j⟩) :
    let st' := (Memory.spec 0).clientState st (buildResAdjProg (c, s))
    st'.frontier = st.frontier ∧
    (∀ a, (a < c.resAdjBase ∨ c.resAdjBase + c.n * c.n ≤ a) → st'.mem a = st.mem a) ∧
    HoldsAdj H_res c.resAdjBase st'.mem := by
  have hglay := c.layout_spec
  have hsq : s * s ≤ c.n * c.n := Nat.mul_le_mul hsn hsn
  have hinner : ∀ (i : Fin s) (t : Memory.State),
      HoldsAdj G c.adjBase t.mem →
      (∀ a < c.resAdjBase, t.mem a = st.mem a) →
      let t' := (Memory.spec 0).clientState t (buildResAdjOuter ((c, s), i.1))
      t'.frontier = t.frontier ∧
      (∀ j : Fin s, t'.mem (c.resAdjBase + i.1 * s + j.1) = if H_res.Adj i j then 1 else 0) ∧
      (∀ a, (a < c.resAdjBase + i.1 * s ∨ c.resAdjBase + i.1 * s + s ≤ a) →
        t'.mem a = t.mem a) := by
    intro i t hadj_t hlt_t
    have hinv := iterate_invariant_of buildResAdjInner ((c, s), i.1)
      (fun rem (j : ℕ) u => j + rem = s ∧ u.frontier = t.frontier ∧
        (∀ b : Fin s, b.1 < j → u.mem (c.resAdjBase + i.1 * s + b.1) =
          if H_res.Adj i b then 1 else 0) ∧
        (∀ a, (a < c.resAdjBase + i.1 * s ∨ c.resAdjBase + i.1 * s + j ≤ a) → u.mem a = t.mem a))
      (fun rem j u ⟨hsum, hfr, hrow, hframe⟩ => by
        have hj : j < s := by omega
        let jf : Fin s := ⟨j, hj⟩
        have hui_eq : u.mem (c.resVertBase + i.1) = st.mem (c.resVertBase + i.1) := by
          rw [hframe _ (Or.inl (by omega)), hlt_t _ (by omega)]
        have huj_eq : u.mem (c.resVertBase + j) = st.mem (c.resVertBase + j) := by
          rw [hframe _ (Or.inl (by omega)), hlt_t _ (by omega)]
        have hui_lt : u.mem (c.resVertBase + i.1) < c.n := hui_eq ▸ hVert i
        have huj_lt : u.mem (c.resVertBase + j) < c.n := huj_eq ▸ hVert jf
        have hadj_u : u.mem (c.adjBase + u.mem (c.resVertBase + i.1) * c.n +
            u.mem (c.resVertBase + j)) = if H_res.Adj i jf then 1 else 0 := by
          have hmul := List.mul_add_lt_sq hui_lt huj_lt
          rw [hframe _ (Or.inl (by omega))]
          have h1 := hadj_t ⟨u.mem (c.resVertBase + i.1), hui_lt⟩
            ⟨u.mem (c.resVertBase + j), huj_lt⟩
          dsimp only at h1
          rw [h1]
          have hiff : G.Adj ⟨u.mem (c.resVertBase + i.1), hui_lt⟩
              ⟨u.mem (c.resVertBase + j), huj_lt⟩ ↔ H_res.Adj i jf := by
            rw [hHadj i jf]
            have e1 : (⟨u.mem (c.resVertBase + i.1), hui_lt⟩ : Fin c.n) =
                ⟨st.mem (c.resVertBase + i.1), hVert i⟩ := Fin.ext hui_eq
            have e2 : (⟨u.mem (c.resVertBase + j), huj_lt⟩ : Fin c.n) =
                ⟨st.mem (c.resVertBase + j), hVert jf⟩ := Fin.ext huj_eq
            rw [e1, e2]
          by_cases hA : H_res.Adj i jf
          · simp [hA, hiff.mpr hA]
          · simp [hA, mt hiff.mp hA]
        have hev := buildResAdjInner_eval_lt c s i.1 j u hui_lt huj_lt
        rw [hev.1, hev.2, hadj_u]
        dsimp only
        refine ⟨by omega, hfr, fun b hb => ?_, fun a ha => ?_⟩
        · rcases eq_or_ne b.1 j with heq | hne
          · have hbe : b = jf := Fin.ext heq
            rw [heq, Function.update_self, hbe]
          · rw [Function.update_of_ne (by omega)]; exact hrow b (by omega)
        · rw [Function.update_of_ne (by omega)]; exact hframe a (by omega))
      (n := s) (a := 0) (s := t)
      ⟨Nat.zero_add _, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
    dsimp only
    rw [(buildResAdjOuter_eval c s i.1 t).2]
    exact ⟨hinv.2.1, fun j => hinv.2.2.1 j (by omega), fun a ha => hinv.2.2.2 a (by omega)⟩
  have houter := iterate_invariant_of buildResAdjOuter (c, s)
    (fun rem (i : ℕ) t => i + rem = s ∧ t.frontier = st.frontier ∧
      (∀ a : Fin s, a.1 < i → ∀ b : Fin s,
        t.mem (c.resAdjBase + a.1 * s + b.1) = if H_res.Adj a b then 1 else 0) ∧
      (∀ a, (a < c.resAdjBase ∨ c.resAdjBase + i * s ≤ a) → t.mem a = st.mem a))
    (fun rem i t ⟨hsum, hfr, hrows, hframe⟩ => by
      have hi : i < s := by omega
      have hlt_t : ∀ a < c.resAdjBase, t.mem a = st.mem a := fun a ha => hframe a (Or.inl ha)
      have hadj_t : HoldsAdj G c.adjBase t.mem := fun u v => by
        have hlt := List.mul_add_lt_sq u.2 v.2
        rw [hlt_t _ (by omega)]
        exact hadj u v
      have hst := hinner ⟨i, hi⟩ t hadj_t hlt_t
      dsimp only at hst
      rw [buildResAdjOuter_result]
      refine ⟨by omega, hst.1.trans hfr, fun a ha b => ?_, fun a ha => ?_⟩
      · rcases eq_or_ne a.1 i with heq | hne
        · have hae : a = ⟨i, hi⟩ := Fin.ext heq; rw [hae]; exact hst.2.1 b
        · have halt : a.1 < i := by omega
          have h1 : (a.1 + 1) * s ≤ i * s := Nat.mul_le_mul_right s halt
          rw [Nat.add_mul, Nat.one_mul] at h1
          rw [hst.2.2 _ (Or.inl (by omega))]
          exact hrows a halt b
      · have ha1 : a < c.resAdjBase + i * s ∨ c.resAdjBase + i * s + s ≤ a := by
          rcases ha with h1 | h2
          · exact Or.inl (by omega)
          · right; rw [Nat.add_mul, Nat.one_mul] at h2; omega
        have ha2 : a < c.resAdjBase ∨ c.resAdjBase + i * s ≤ a := by
          rcases ha with h1 | h2
          · exact Or.inl h1
          · right; rw [Nat.add_mul, Nat.one_mul] at h2; omega
        rw [hst.2.2 a ha1]; exact hframe a ha2)
    (n := s) (a := 0) (s := st)
    ⟨Nat.zero_add _, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
  dsimp only
  rw [buildResAdjProg_state]
  have hr : (Memory.spec 0).clientResult st (iterate buildResAdjOuter (c, s) s 0) = s := by
    have := houter.1; omega
  refine ⟨houter.2.1, fun a ha => houter.2.2.2 a (by
    rcases ha with h1 | h2
    · exact Or.inl h1
    · right; rw [hr]; omega), fun u v => houter.2.2.1 u (by omega) v⟩

/-- Specification of `checkConnProg`: does not modify state and returns `1` iff `H_res` is
connected (for `2 ≤ s`). -/
private theorem checkConnProg_spec {c : GeneralCtx} {s : ℕ} (hs2 : 2 ≤ s)
    (H_res : SimpleGraph (Fin s)) {st : Memory.State}
    (hreach : ∀ j : Fin s,
      st.mem ((c.subPathCtx s).distBase + j.1) < s ↔ H_res.Reachable ⟨0, by omega⟩ j) :
    (Memory.spec 0).clientState st (checkConnProg (c, s)) = st ∧
    ((Memory.spec 0).clientResult st (checkConnProg (c, s)) = 1 ↔ H_res.Connected) := by
  have hinv := iterate_invariant_of checkConnStep (c, s)
    (fun rem (p : ℕ × ℕ) t => t = st ∧ p.1 + rem = s ∧
      (p.2 = 1 ↔ ∀ j : Fin s, j.1 < p.1 → H_res.Reachable ⟨0, by omega⟩ j))
    (fun rem p t ⟨ht, hsum, hok⟩ => by
      subst ht
      have hj : p.1 < s := by omega
      let jf : Fin s := ⟨p.1, hj⟩
      have hev := checkConnStep_eval c s p.1 p.2 t
      have hp_eta : (p.1, p.2) = p := rfl
      rw [hp_eta] at hev
      rw [hev.1, hev.2]
      split_ifs with hlt
      · refine ⟨rfl, by omega, ⟨fun h1 j hjl => ?_, fun hall => hok.mpr fun j hjl =>
          hall j (by omega)⟩⟩
        rcases eq_or_ne j.1 p.1 with heq | hne
        · have hje : j = jf := Fin.ext heq
          rw [hje]; exact (hreach jf).mp hlt
        · exact hok.mp h1 j (by omega)
      · refine ⟨rfl, by omega, ⟨False.elim, fun hall => ?_⟩⟩
        exact absurd ((hreach jf).mpr (hall jf (Nat.lt_succ_self _))) hlt)
    (n := s) (a := (0, 1)) (s := st)
    ⟨rfl, Nat.zero_add _, ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ => rfl⟩⟩
  have hev := checkConnProg_eval c s st
  rw [hev.1, hev.2]
  have hp1 : ((Memory.spec 0).clientResult st (iterate checkConnStep (c, s) s (0, 1))).1 = s := by
    have := hinv.2.1; omega
  refine ⟨hinv.1, ?_⟩
  rw [hinv.2.2, hp1]
  constructor
  · intro hall
    exact
      { preconnected := fun u v => (hall u u.2).symm.trans (hall v v.2)
        nonempty := ⟨⟨0, by omega⟩⟩ }
  · intro hconn j _
    exact hconn ⟨0, by omega⟩ j

/-- Specification of `sumCappedProg`: preserves state and returns
`∑ i : Fin s, min g[i] (graphEccent G (vert i))`. -/
private theorem sumCappedProg_spec {c : GeneralCtx} {G : SimpleGraph (Fin c.n)}
    (hG : G.Connected) {s : ℕ} {st : Memory.State}
    (hVert : ∀ i : Fin s, st.mem (c.resVertBase + i.1) < c.n)
    (hecc : ∀ v : Fin c.n, st.mem (c.gEccBase + v.1) = graphEccent G v) :
    (Memory.spec 0).clientState st (sumCappedProg (c, s)) = st ∧
    (Memory.spec 0).clientResult st (sumCappedProg (c, s)) =
      ∑ i : Fin s, min (st.mem ((c.subPathCtx s).outBase + i.1))
        (graphEccent G ⟨st.mem (c.resVertBase + i.1), hVert i⟩) := by
  let f : Fin s → ℕ := fun i =>
    min (st.mem ((c.subPathCtx s).outBase + i.1))
      (graphEccent G ⟨st.mem (c.resVertBase + i.1), hVert i⟩)
  have hinv := iterate_invariant_of sumCappedStep (c, (c.subPathCtx s).outBase)
    (fun rem (p : ℕ × ℕ) t => t = st ∧ p.1 + rem = s ∧
      p.2 = ∑ i : Fin s, if i.1 < p.1 then f i else 0)
    (fun rem p t ⟨ht, hsum, hacc⟩ => by
      subst ht
      have hi : p.1 < s := by omega
      let ifin : Fin s := ⟨p.1, hi⟩
      have hvi : t.mem (c.resVertBase + p.1) < c.n := hVert ifin
      let vf : Fin c.n := ⟨t.mem (c.resVertBase + p.1), hvi⟩
      have hev : t.mem (c.gEccBase + t.mem (c.resVertBase + p.1)) = graphEccent G vf :=
        hecc vf
      have hev_lt : graphEccent G vf < c.n :=
        lt_of_le_of_lt (graphEccent_le_diam hG vf)
          (by simpa [Fintype.card_fin] using diam_lt_card hG)
      have hcap_le : min (t.mem ((c.subPathCtx s).outBase + p.1))
          (t.mem (c.gEccBase + t.mem (c.resVertBase + p.1))) ≤ c.n := by
        rw [hev]; exact (min_le_right _ _).trans (le_of_lt hev_lt)
      have hstep := sumCappedStep_eval c (c.subPathCtx s).outBase p.1 p.2 t hvi hcap_le
      have hp_eta : (p.1, p.2) = p := rfl
      rw [hp_eta] at hstep
      rw [hstep.1, hstep.2, hev]
      refine ⟨rfl, by omega, ?_⟩
      rw [hacc]
      have hsum_step : (∑ i : Fin s, if i.1 < p.1 + 1 then f i else 0) =
          (∑ i : Fin s, if i.1 < p.1 then f i else 0) + f ifin := by
        rw [← Finset.sum_add_sum_compl ({ifin} : Finset (Fin s)),
          ← Finset.sum_add_sum_compl ({ifin} : Finset (Fin s))
            (fun i => if i.1 < p.1 then f i else 0)]
        have h1 : (∑ i ∈ ({ifin} : Finset (Fin s)), if i.1 < p.1 + 1 then f i else 0) = f ifin := by
          simp [ifin]
        have h2 : (∑ i ∈ ({ifin} : Finset (Fin s)), if i.1 < p.1 then f i else 0) = 0 := by
          simp [ifin]
        have h3 : (∑ i ∈ ({ifin} : Finset (Fin s))ᶜ, if i.1 < p.1 + 1 then f i else 0) =
            ∑ i ∈ ({ifin} : Finset (Fin s))ᶜ, if i.1 < p.1 then f i else 0 := by
          refine Finset.sum_congr rfl fun i hi' => ?_
          have hne : i.1 ≠ p.1 := fun h => by
            simp only [Finset.mem_compl, Finset.mem_singleton] at hi'
            exact hi' (Fin.ext h)
          by_cases hlt : i.1 < p.1
          · have hlt' : i.1 < p.1 + 1 := by omega
            simp [hlt, hlt']
          · have hlt' : ¬ i.1 < p.1 + 1 := by omega
            simp [hlt, hlt']
        rw [h1, h2, h3]; omega
      exact hsum_step.symm)
    (n := s) (a := (0, 0)) (s := st) ⟨rfl, Nat.zero_add _, by simp⟩
  have hev := sumCappedProg_eval c s st
  rw [hev.1, hev.2]
  have hp1 : ((Memory.spec 0).clientResult st
      (iterate sumCappedStep (c, (c.subPathCtx s).outBase) s (0, 0))).1 = s := by
    have := hinv.2.1; omega
  refine ⟨hinv.1, ?_⟩
  rw [hinv.2.2, hp1]
  exact Finset.sum_congr rfl fun i _ => by simp [f, i.2]

/-- Specification of `writeCappedProg`: writes `min g[i] (graphEccent G (vert i))` to
`bestOut[vert i]` for every `i : Fin s`, preserving all other cells and `frontier`. -/
private theorem writeCappedProg_spec {c : GeneralCtx} {G : SimpleGraph (Fin c.n)}
    {s : ℕ} (hsn : s ≤ c.n) {st : Memory.State}
    (hVert : ∀ i : Fin s, st.mem (c.resVertBase + i.1) < c.n)
    (hInj : Function.Injective
      (fun i : Fin s => (⟨st.mem (c.resVertBase + i.1), hVert i⟩ : Fin c.n)))
    (hecc : ∀ v : Fin c.n, st.mem (c.gEccBase + v.1) = graphEccent G v) :
    let st' := (Memory.spec 0).clientState st (writeCappedProg (c, s))
    st'.frontier = st.frontier ∧
    (∀ a, (a < c.bestOutBase ∨ c.bestOutBase + c.n ≤ a) → st'.mem a = st.mem a) ∧
    (∀ i : Fin s, st'.mem (c.bestOutBase + st.mem (c.resVertBase + i.1)) =
      min (st.mem ((c.subPathCtx s).outBase + i.1))
        (graphEccent G ⟨st.mem (c.resVertBase + i.1), hVert i⟩)) ∧
    (∀ v : Fin c.n, (∀ i : Fin s, st.mem (c.resVertBase + i.1) ≠ v.1) →
      st'.mem (c.bestOutBase + v.1) = st.mem (c.bestOutBase + v.1)) := by
  have hglay := c.layout_spec
  have hsub := c.subPathCtx_spec s
  have hlay := (c.subPathCtx s).layout_spec
  rw [hsub.1, hsub.2.2] at hlay
  have hinv := iterate_invariant_of writeCappedStep (c, (c.subPathCtx s).outBase)
    (fun rem (idx : ℕ) t => idx + rem = s ∧ t.frontier = st.frontier ∧
      (∀ a, (a < c.bestOutBase ∨ c.bestOutBase + c.n ≤ a) → t.mem a = st.mem a) ∧
      (∀ i : Fin s, i.1 < idx → t.mem (c.bestOutBase + st.mem (c.resVertBase + i.1)) =
        min (st.mem ((c.subPathCtx s).outBase + i.1))
          (graphEccent G ⟨st.mem (c.resVertBase + i.1), hVert i⟩)) ∧
      (∀ v : Fin c.n, (∀ i : Fin s, i.1 < idx → st.mem (c.resVertBase + i.1) ≠ v.1) →
        t.mem (c.bestOutBase + v.1) = st.mem (c.bestOutBase + v.1)))
    (fun rem idx t ⟨hsum, hfr, hframe, hdone, hrest⟩ => by
      have hi : idx < s := by omega
      let ifin : Fin s := ⟨idx, hi⟩
      have hrv : t.mem (c.resVertBase + idx) = st.mem (c.resVertBase + idx) :=
        hframe _ (Or.inr (by omega))
      have hsub_mem : t.mem ((c.subPathCtx s).outBase + idx) =
          st.mem ((c.subPathCtx s).outBase + idx) :=
        hframe _ (Or.inr (by omega))
      have hvi : t.mem (c.resVertBase + idx) < c.n := hrv ▸ hVert ifin
      let vf : Fin c.n := ⟨st.mem (c.resVertBase + idx), hVert ifin⟩
      have hev : t.mem (c.gEccBase + st.mem (c.resVertBase + idx)) = graphEccent G vf := by
        rw [hframe _ (Or.inl (by omega))]; exact hecc vf
      have hstep := writeCappedStep_eval c (c.subPathCtx s).outBase idx t hvi
      rw [hstep.1, hstep.2, hrv, hsub_mem, hev]
      dsimp only
      refine ⟨by omega, hfr, fun a ha => ?_, fun i hil => ?_, fun v hv => ?_⟩
      · rw [Function.update_of_ne (by omega)]; exact hframe a ha
      · rcases eq_or_ne i.1 idx with heq | hne
        · have hie : i = ifin := Fin.ext heq
          rw [hie, Function.update_self]
        · have hne_v : st.mem (c.resVertBase + i.1) ≠ st.mem (c.resVertBase + idx) := fun h =>
            hne (congrArg Fin.val (@hInj i ifin (Fin.ext h)))
          rw [Function.update_of_ne (by omega)]
          exact hdone i (by omega)
      · have hne_v : v.1 ≠ st.mem (c.resVertBase + idx) := (hv ifin (Nat.lt_succ_self _)).symm
        rw [Function.update_of_ne (by omega)]
        exact hrest v fun i hil => hv i (by omega))
    (n := s) (a := 0) (s := st)
    ⟨Nat.zero_add _, rfl, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
  dsimp only
  rw [writeCappedProg_state]
  have hr : (Memory.spec 0).clientResult st
      (iterate writeCappedStep (c, (c.subPathCtx s).outBase) s 0) = s := by
    have := hinv.1; omega
  exact ⟨hinv.2.1, hinv.2.2.1, fun i => hinv.2.2.2.1 i (by omega),
    fun v hv => hinv.2.2.2.2 v fun i _ => hv i⟩

end SubSpecs

section GeneralSpecAndMain

/-- Incumbent invariant maintained throughout the `(x, k)` search of Algorithm 2. -/
private def IncumbentInv {c : GeneralCtx} (G : SimpleGraph (Fin c.n)) [DecidableRel G.Adj]
    (fr₀ bestCost : ℕ) (t : Memory.State) : Prop :=
  t.frontier = fr₀ ∧
  HoldsGData G t.mem ∧
  IsDominatingBroadcast G (fun v : Fin c.n => t.mem (c.bestOutBase + v.1)) ∧
  bestCost = broadcastCost (fun v : Fin c.n => t.mem (c.bestOutBase + v.1))

/-- Single `(x, k)` step preserves `IncumbentInv`, never increases `bestCost`, and achieves
`newBest = broadcastDominationNumber G` when `(x, k)` is an optimal peel pair. -/
private theorem peelKStep_spec {c : GeneralCtx} {G : SimpleGraph (Fin c.n)} [DecidableRel G.Adj]
    (hn2 : 2 ≤ c.n) (hG : G.Connected) (hdisj : c.adjBase + c.n * c.n ≤ c.wsBase)
    {fr₀ : ℕ} (x : Fin c.n) {k bestCost : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ graphRadius G)
    {t : Memory.State} (hinv : IncumbentInv G fr₀ bestCost t) :
    let res := (Memory.spec 0).clientResult t (peelKStep ((c, x.1), (k, bestCost)))
    let t' := (Memory.spec 0).clientState t (peelKStep ((c, x.1), (k, bestCost)))
    let S : Set (Fin c.n) := (closedBall G x k)ᶜ
    res.1 = k + 1 ∧
    res.2 ≤ bestCost ∧
    IncumbentInv G fr₀ res.2 t' ∧
    (((S = ∅ ∧ broadcastCost (singleBroadcast x k) = broadcastDominationNumber G) ∨
      (2 ≤ Nat.card S ∧ (G.induce S).Connected ∧
        ∀ g : S → ℕ, IsOptimalPathBroadcast (G.induce S) g →
          broadcastCost (peelExtendBroadcast G x k g) = broadcastDominationNumber G)) →
      res.2 = broadcastDominationNumber G) := by
  have hglay := c.layout_spec
  have : Nontrivial (Fin c.n) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [Fintype.card_fin]; omega)
  let S : Set (Fin c.n) := (closedBall G x k)ᶜ
  have hcol := collectResProg_spec hG hinv.2.1 x k
  set s := (Memory.spec 0).clientResult t (collectResProg (c, x.1, k))
  set t0 := (Memory.spec 0).clientState t (collectResProg (c, x.1, k))
  have hfr0 : t0.frontier = fr₀ := hcol.1.trans hinv.1
  have hframe0 : ∀ a < c.resVertBase, t0.mem a = t.mem a := fun a ha => hcol.2.1 a (Or.inl ha)
  have hg0 : HoldsGData G t0.mem := hinv.2.1.of_eq_lt hdisj fun a ha => hframe0 a (by omega)
  have hinv0 : IncumbentInv G fr₀ bestCost t0 := by
    have hbo : (fun v : Fin c.n => t0.mem (c.bestOutBase + v.1)) =
        (fun v : Fin c.n => t.mem (c.bestOutBase + v.1)) := by
      funext v; exact hframe0 _ (by omega)
    exact ⟨hfr0, hg0, hbo ▸ hinv.2.2.1, hbo ▸ hinv.2.2.2⟩
  have hsn : s ≤ c.n := hcol.2.2.1
  have hVert : ∀ i : Fin s, t0.mem (c.resVertBase + i.1) < c.n := fun i => hcol.2.2.2.1 i.1 i.2
  have hInj : Function.Injective
      (fun i : Fin s => (⟨t0.mem (c.resVertBase + i.1), hVert i⟩ : Fin c.n)) := by
    intro i j hij
    have hval : t0.mem (c.resVertBase + i.1) = t0.mem (c.resVertBase + j.1) :=
      congrArg Fin.val hij
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · exact absurd hval (ne_of_lt (hcol.2.2.2.2.1 i.1 j.1 hlt j.2))
    · exact Fin.ext heq
    · exact absurd hval.symm (ne_of_lt (hcol.2.2.2.2.1 j.1 i.1 hgt i.2))
  let eS : Fin s ≃ S := Equiv.ofBijective
    (fun i => ⟨⟨t0.mem (c.resVertBase + i.1), hVert i⟩, hcol.2.2.2.2.2.1 i.1 i.2 (hVert i)⟩)
    ⟨fun i j hij => hInj (Fin.ext (congrArg (fun z : S => z.1.1) hij)),
     fun ⟨u, hu⟩ => by
       obtain ⟨i, hi, hiu⟩ := hcol.2.2.2.2.2.2 u hu
       exact ⟨⟨i, hi⟩, Subtype.ext (Fin.ext hiu)⟩⟩
  have hcardS : Nat.card ((closedBall G x k)ᶜ : Set (Fin c.n)) = s := by
    rw [Nat.card_congr eS.symm, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hge_best : broadcastDominationNumber G ≤ bestCost := by
    rw [hinv.2.2.2]; exact broadcastDominationNumber_le_cost hinv.2.2.1
  dsimp only
  by_cases hs0 : s = 0
  · -- Empty residual case (`S = ∅`).
    have hSempty : S = ∅ := by
      ext u; simp only [Set.mem_empty_iff_false, iff_false]
      intro hu; obtain ⟨i, hi, _⟩ := hcol.2.2.2.2.2.2 u hu; omega
    have hke := peelKStep_eval_zero c x.1 k bestCost t hs0
    dsimp only at hke
    rw [hke.1, hke.2]
    by_cases hlt : k < bestCost
    · have hpe := peelEmptyProg_eval_lt c x.1 k bestCost t0 hlt
      dsimp only at hpe
      rw [hpe.1, hpe.2]
      have hfill := fillRangeProg_spec c.bestOutBase 0 c.n t0
      set t1 := (Memory.spec 0).clientState t0 (fillRangeProg ((c.bestOutBase, 0), c.n))
      have hbo : (fun v : Fin c.n =>
          Function.update t1.mem (c.bestOutBase + x.1) k (c.bestOutBase + v.1)) =
          singleBroadcast x k := by
        funext v
        by_cases hvx : v = x
        · subst hvx; rw [singleBroadcast_self, Function.update_self]
        · have hne : c.bestOutBase + v.1 ≠ c.bestOutBase + x.1 := fun h => hvx (Fin.ext (by omega))
          rw [singleBroadcast_of_ne hvx, Function.update_of_ne hne]
          exact hfill.2.1 v.1 v.2
      have hdom : IsDominatingBroadcast G (singleBroadcast x k) :=
        peelEmpty_isDominatingBroadcast hG hk1 hkr hSempty
      have hg' : HoldsGData G (Function.update t1.mem (c.bestOutBase + x.1) k) :=
        hg0.of_eq_lt hdisj fun a ha => by
          rw [Function.update_of_ne (by omega), hfill.2.2 a (Or.inl ha)]
      refine ⟨rfl, le_of_lt hlt, ⟨hfill.1.trans hfr0, hg', hbo ▸ hdom, ?_⟩, ?_⟩
      · rw [hbo, broadcastCost_singleBroadcast]
      · rintro (⟨_, hopt⟩ | ⟨hge2, _, _⟩)
        · rw [← hopt, broadcastCost_singleBroadcast]
        · omega
    · have hpe := peelEmptyProg_eval_ge c x.1 k bestCost t0 hlt
      rw [hpe.1, hpe.2]
      refine ⟨rfl, le_rfl, hinv0, ?_⟩
      rintro (⟨_, hopt⟩ | ⟨hge2, _, _⟩)
      · rw [broadcastCost_singleBroadcast] at hopt; omega
      · omega
  · by_cases hs1 : s = 1
    · -- Singleton residual case (`S = {y}`).
      have h0lt : 0 < s := by omega
      let yf : Fin c.n := ⟨t0.mem c.resVertBase, by simpa using hVert ⟨0, h0lt⟩⟩
      have hSsing : S = {yf} := by
        ext u; constructor
        · intro hu
          obtain ⟨i, hi, hiu⟩ := hcol.2.2.2.2.2.2 u hu
          have hi0 : i = 0 := by omega
          subst hi0; exact Set.mem_singleton_iff.mpr (Fin.ext (by simpa [yf] using hiu.symm))
        · intro hu
          rw [Set.mem_singleton_iff.mp hu]
          have h0 := hcol.2.2.2.2.2.1 0 h0lt (hVert ⟨0, h0lt⟩)
          have heq : (⟨t0.mem (c.resVertBase + 0), hVert ⟨0, h0lt⟩⟩ : Fin c.n) = yf :=
            Fin.ext (by simp [yf])
          exact heq ▸ h0
      have hy_not : yf ∉ closedBall G x k := by
        change yf ∈ S; rw [hSsing]; exact Set.mem_singleton yf
      have hxy : x ≠ yf := fun h => hy_not (h ▸ mem_closedBall_self G x k)
      have hke := peelKStep_eval_one c x.1 k bestCost t hs1
      dsimp only at hke
      rw [hke.1, hke.2]
      have hy_lt : t0.mem c.resVertBase < c.n := yf.2
      by_cases hlt : k + 1 < bestCost
      · have hps := peelSingletonProg_eval_lt c x.1 k bestCost t0 hy_lt hlt
        dsimp only at hps
        rw [hps.1, hps.2]
        have hfill := fillRangeProg_spec c.bestOutBase 0 c.n t0
        set t1 := (Memory.spec 0).clientState t0 (fillRangeProg ((c.bestOutBase, 0), c.n))
        have hbo : (fun v : Fin c.n =>
            Function.update (Function.update t1.mem (c.bestOutBase + x.1) k)
              (c.bestOutBase + t0.mem c.resVertBase) 1 (c.bestOutBase + v.1)) =
            peelSingletonBroadcast x yf k := by
          funext v
          by_cases hvy : v = yf
          · subst hvy
            rw [peelSingletonBroadcast_right hxy.symm k]
            simp only [yf, Function.update_self]
          · have hney : c.bestOutBase + v.1 ≠ c.bestOutBase + t0.mem c.resVertBase := fun h =>
              hvy (Fin.ext (by dsimp only [yf]; omega))
            rw [Function.update_of_ne hney]
            by_cases hvx : v = x
            · subst hvx; rw [peelSingletonBroadcast_self, Function.update_self]
            · have hnex : c.bestOutBase + v.1 ≠ c.bestOutBase + x.1 := fun h =>
                hvx (Fin.ext (by omega))
              rw [peelSingletonBroadcast_of_ne hvx hvy, Function.update_of_ne hnex]
              exact hfill.2.1 v.1 v.2
        have hdom := peelSingleton_isDominatingBroadcast hG hk1 hkr hSsing
        have hg' : HoldsGData G (Function.update (Function.update t1.mem (c.bestOutBase + x.1) k)
            (c.bestOutBase + t0.mem c.resVertBase) 1) :=
          hg0.of_eq_lt hdisj fun a ha => by
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              hfill.2.2 a (Or.inl ha)]
        refine ⟨rfl, le_of_lt hlt, ⟨hfill.1.trans hfr0, hg', hbo ▸ hdom, ?_⟩, ?_⟩
        · rw [hbo, broadcastCost_peelSingletonBroadcast hxy k]
        · rintro (⟨hS0, _⟩ | ⟨hge2, _, _⟩)
          · rw [hS0] at hcardS; simp at hcardS; omega
          · omega
      · have hcond : ¬ (t0.mem c.resVertBase < c.n ∧ k + 1 < bestCost) := fun h => hlt h.2
        have hps := peelSingletonProg_eval_not c x.1 k bestCost t0 hcond
        rw [hps.1, hps.2]
        refine ⟨rfl, le_rfl, hinv0, ?_⟩
        rintro (⟨hS0, _⟩ | ⟨hge2, _, _⟩)
        · rw [hS0] at hcardS; simp at hcardS; omega
        · omega
    · -- Residual with `2 ≤ s ≤ c.n`.
      have hs2 : 2 ≤ s := by omega
      have hsub := c.subPathCtx_spec s
      have hlay := (c.subPathCtx s).layout_spec
      have hke := peelKStep_eval_ge_two c x.1 k bestCost t hs2 hsn
      dsimp only at hke
      rw [hke.1, hke.2]
      let H_res : SimpleGraph (Fin s) :=
        { Adj := fun i j => G.Adj ⟨t0.mem (c.resVertBase + i.1), hVert i⟩
            ⟨t0.mem (c.resVertBase + j.1), hVert j⟩
          symm := ⟨fun _ _ h => G.symm.symm _ _ h⟩
          loopless := ⟨fun _ h => G.loopless.irrefl _ h⟩ }
      let : DecidableRel H_res.Adj := fun i j => inferInstanceAs (Decidable (G.Adj _ _))
      let eG : H_res ≃g G.induce S :=
        { toEquiv := eS
          map_rel_iff' := fun {_ _} => Iff.rfl }
      have hbuild := buildResAdjProg_spec hdisj hsn hg0.1 hVert H_res (fun _ _ => Iff.rfl)
      set t1 := (Memory.spec 0).clientState t0 (buildResAdjProg (c, s))
      have hsub_disj : (c.subPathCtx s).adjBase + (c.subPathCtx s).s * (c.subPathCtx s).s ≤
          (c.subPathCtx s).wsBase := by
        have : s * s ≤ c.n * c.n := Nat.mul_le_mul hsn hsn
        rw [hsub.1, hsub.2.1, hsub.2.2]; omega
      have hfw := floydWarshallProg_spec (c := c.subPathCtx s) H_res hsub_disj hbuild.2.2
      set t2 := (Memory.spec 0).clientState t1 (floydWarshallProg (c.subPathCtx s))
      have hreach : ∀ j : Fin s,
          t2.mem ((c.subPathCtx s).distBase + j.1) < s ↔ H_res.Reachable ⟨0, by omega⟩ j := by
        intro j
        have h0 := (hfw.2.2 ⟨0, by rw [hsub.1]; omega⟩ j).2.1
        simpa [hsub.1] using h0
      have hconn := checkConnProg_spec hs2 H_res hreach
      -- Helper: memory at `< c.resAdjBase` is preserved from `t0` to `t2`.
      have hlt_resAdj_t2 : ∀ a < c.resAdjBase, t2.mem a = t0.mem a := fun a ha => by
        rw [hfw.2.1 a (Or.inl (by omega)), hbuild.2.1 a (Or.inl ha)]
      by_cases hHconn : H_res.Connected
      · have hok1 : (Memory.spec 0).clientResult t2 (checkConnProg (c, s)) = 1 :=
          hconn.2.mpr hHconn
        have hpc := peelConnectedProg_eval_conn c x.1 k s bestCost t0 hok1
        dsimp only at hpc
        rw [hpc.1, hpc.2, hconn.1]
        have hadj2 : HoldsAdj H_res (c.subPathCtx s).adjBase t2.mem := fun u v => by
          have hlt := List.mul_add_lt_sq u.2 v.2
          have hsq : s * s ≤ c.n * c.n := Nat.mul_le_mul hsn hsn
          rw [hfw.2.1 _ (Or.inl (by rw [hsub.1, hsub.2.1] at *; omega))]
          exact hbuild.2.2 u v
        have hpath := pathCoreProg_spec (c := c.subPathCtx s) H_res hs2 hHconn hsub_disj hadj2
        set t3 := (Memory.spec 0).clientState t2 (pathCoreProg (c.subPathCtx s))
        have hlt_resAdj_t3 : ∀ a < c.resAdjBase, t3.mem a = t0.mem a := fun a ha => by
          rw [hpath.2.2.2 a (Or.inl (by omega)), hlt_resAdj_t2 a ha]
        have hVert3 : ∀ i : Fin s, t3.mem (c.resVertBase + i.1) = t0.mem (c.resVertBase + i.1) :=
          fun i => hlt_resAdj_t3 _ (by omega)
        have hVert3_lt : ∀ i : Fin s, t3.mem (c.resVertBase + i.1) < c.n := fun i =>
          (hVert3 i).symm ▸ hVert i
        have hg3 : HoldsGData G t3.mem := hg0.of_eq_lt hdisj fun a ha =>
          hlt_resAdj_t3 a (by omega)
        have hsum := sumCappedProg_spec hG hVert3_lt hg3.2.2
        let g : Fin s → ℕ := fun i => t3.mem ((c.subPathCtx s).outBase + i.1)
        have hg_opt : IsOptimalPathBroadcast H_res g := hpath.2.1
        have hgS_opt : IsOptimalPathBroadcast (G.induce S) (g ∘ eG.symm) :=
          iso_isOptimalPathBroadcast eG hHconn hg_opt
        have hIndConn : (G.induce S).Connected := (iso_connected_iff eG).mp hHconn
        let instFinS : Fintype S := Fintype.ofEquiv (Fin s) eS
        have hsum_eq : (Memory.spec 0).clientResult t3 (sumCappedProg (c, s)) =
            ∑ u : S, min ((g ∘ eG.symm) u) (graphEccent G u.1) := by
          rw [hsum.2]
          refine (Fintype.sum_equiv eS _ _ fun i => ?_)
          have h1 : (⟨t3.mem (c.resVertBase + i.1), hVert3_lt i⟩ : Fin c.n) = (eS i).1 :=
            Fin.ext (hVert3 i)
          have h2 : (g ∘ eG.symm) (eS i) = g i := by
            change g (eG.symm (eG i)) = g i; rw [eG.symm_apply_apply]
          rw [h1, h2]
        have hcand_eq : k + (Memory.spec 0).clientResult t3 (sumCappedProg (c, s)) =
            broadcastCost (peelExtendBroadcast G x k (g ∘ eG.symm)) := by
          rw [broadcastCost_peelExtendBroadcast]
          change k + _ = k + ∑ᶠ u : S, min ((g ∘ eG.symm) u) (graphEccent G u.1)
          rw [finsum_eq_sum_of_fintype, hsum_eq]
        have hfr3 : t3.frontier = fr₀ := hpath.2.2.1.trans (hfw.1.trans (hbuild.1.trans hfr0))
        by_cases hlt : k + (Memory.spec 0).clientResult t3 (sumCappedProg (c, s)) < bestCost
        · have hpu := peelConnectedUpdate_eval_lt c x.1 k s bestCost t2 hlt
          dsimp only at hpu
          rw [hpu.1, hpu.2, hsum.1]
          have hfill := fillRangeProg_spec c.bestOutBase 0 c.n t3
          set t4 := (Memory.spec 0).clientState t3 (fillRangeProg ((c.bestOutBase, 0), c.n))
          set t5 : Memory.State := ⟨Function.update t4.mem (c.bestOutBase + x.1) k, t4.frontier⟩
          have hmem5_out : ∀ a, (a < c.bestOutBase ∨ c.bestOutBase + c.n ≤ a) →
              t5.mem a = t3.mem a := fun a ha => by
            dsimp only [t5]; rw [Function.update_of_ne (by omega)]; exact hfill.2.2 a ha
          have hVert5 : ∀ i : Fin s, t5.mem (c.resVertBase + i.1) = t0.mem (c.resVertBase + i.1) :=
            fun i => (hmem5_out _ (Or.inr (by omega))).trans (hVert3 i)
          have hVert5_lt : ∀ i : Fin s, t5.mem (c.resVertBase + i.1) < c.n := fun i =>
            (hVert5 i).symm ▸ hVert i
          have hInj5 : Function.Injective
              (fun i : Fin s => (⟨t5.mem (c.resVertBase + i.1), hVert5_lt i⟩ : Fin c.n)) :=
            fun i j hij => hInj (Fin.ext (by
              have := congrArg Fin.val hij; dsimp only at this; rw [hVert5 i, hVert5 j] at this
              exact this))
          have hg5 : HoldsGData G t5.mem := hg3.of_eq_lt hdisj fun a ha => hmem5_out a (Or.inl ha)
          have hwr := writeCappedProg_spec hsn hVert5_lt hInj5 hg5.2.2
          set t6 := (Memory.spec 0).clientState t5 (writeCappedProg (c, s))
          have hsub5 : ∀ i : Fin s, t5.mem ((c.subPathCtx s).outBase + i.1) = g i := fun i =>
            hmem5_out _ (Or.inr (by omega))
          have hbo : (fun v : Fin c.n => t6.mem (c.bestOutBase + v.1)) =
              peelExtendBroadcast G x k (g ∘ eG.symm) := by
            funext v
            by_cases hvx : v = x
            · subst v
              rw [peelExtendBroadcast_self]
              rw [hwr.2.2.2 x (fun i hi => by
                rw [hVert5 i] at hi
                have hm := hcol.2.2.2.2.2.1 i.1 i.2 (hVert i)
                have hx_eq : (⟨t0.mem (c.resVertBase + i.1), hVert i⟩ : Fin c.n) = x := Fin.ext hi
                rw [hx_eq] at hm
                exact hm (mem_closedBall_self G x k))]
              dsimp only [t5]; rw [Function.update_self]
            · by_cases hvS : v ∈ S
              · rw [peelExtendBroadcast_of_mem G x k (g ∘ eG.symm) hvS]
                let i := eS.symm ⟨v, hvS⟩
                have hi_eq : t5.mem (c.resVertBase + i.1) = v.1 := by
                  rw [hVert5 i]
                  exact congrArg (fun z : S => z.1.1) (eS.apply_symm_apply ⟨v, hvS⟩)
                have hv_eq : (⟨t5.mem (c.resVertBase + i.1), hVert5_lt i⟩ : Fin c.n) = v :=
                  Fin.ext hi_eq
                have hwr_i := hwr.2.2.1 i
                rw [hv_eq, hi_eq, hsub5 i] at hwr_i
                exact hwr_i
              · rw [peelExtendBroadcast_of_not_mem G x k (g ∘ eG.symm) hvx hvS]
                rw [hwr.2.2.2 v (fun i hi => by
                  rw [hVert5 i] at hi
                  have hm := hcol.2.2.2.2.2.1 i.1 i.2 (hVert i)
                  have hv_eq : (⟨t0.mem (c.resVertBase + i.1), hVert i⟩ : Fin c.n) = v := Fin.ext hi
                  exact hvS (hv_eq ▸ hm))]
                dsimp only [t5]
                rw [Function.update_of_ne (fun h => hvx (Fin.ext (by omega)))]
                exact hfill.2.1 v.1 v.2
          have hdom := peelExtend_isDominatingBroadcast hG hk1 hkr hIndConn
            hgS_opt.isPathEfficient.isEfficient.isDominating
          have hg6 : HoldsGData G t6.mem := hg5.of_eq_lt hdisj fun a ha => hwr.2.1 a (Or.inl ha)
          refine ⟨rfl, le_of_lt hlt, ⟨hwr.1.trans (hfill.1.trans hfr3), hg6, hbo ▸ hdom, ?_⟩, ?_⟩
          · rw [hbo, hcand_eq]
          · rintro (⟨hS0, _⟩ | ⟨_, _, hall⟩)
            · rw [hS0] at hcardS; simp at hcardS; omega
            · rw [hcand_eq]; exact hall _ hgS_opt
        · have hpu := peelConnectedUpdate_eval_ge c x.1 k s bestCost t2 hlt
          dsimp only at hpu
          rw [hpu.1, hpu.2, hsum.1]
          have hinv3 : IncumbentInv G fr₀ bestCost t3 := by
            have hbo : (fun v : Fin c.n => t3.mem (c.bestOutBase + v.1)) =
                (fun v : Fin c.n => t0.mem (c.bestOutBase + v.1)) := by
              funext v; exact hlt_resAdj_t3 _ (by omega)
            exact ⟨hfr3, hg3, hbo ▸ hinv0.2.2.1, hbo ▸ hinv0.2.2.2⟩
          refine ⟨rfl, le_rfl, hinv3, ?_⟩
          rintro (⟨hS0, _⟩ | ⟨_, _, hall⟩)
          · rw [hS0] at hcardS; simp at hcardS; omega
          · have heq := hall _ hgS_opt; rw [← hcand_eq] at heq; omega
      · have hok_ne : (Memory.spec 0).clientResult t2 (checkConnProg (c, s)) ≠ 1 := fun h =>
          hHconn (hconn.2.mp h)
        have hpc := peelConnectedProg_eval_not_conn c x.1 k s bestCost t0 hok_ne
        dsimp only at hpc
        rw [hpc.1, hpc.2, hconn.1]
        have hinv2 : IncumbentInv G fr₀ bestCost t2 := by
          have hbo : (fun v : Fin c.n => t2.mem (c.bestOutBase + v.1)) =
              (fun v : Fin c.n => t0.mem (c.bestOutBase + v.1)) := by
            funext v; exact hlt_resAdj_t2 _ (by omega)
          exact ⟨hfw.1.trans (hbuild.1.trans hfr0),
            hg0.of_eq_lt hdisj fun a ha => hlt_resAdj_t2 a (by omega),
            hbo ▸ hinv0.2.2.1, hbo ▸ hinv0.2.2.2⟩
        refine ⟨rfl, le_rfl, hinv2, ?_⟩
        rintro (⟨hS0, _⟩ | ⟨_, hIndConn, _⟩)
        · rw [hS0] at hcardS; simp at hcardS; omega
        · exact absurd ((iso_connected_iff eG).mpr hIndConn) hHconn

/-- **Full functional specification of `generalCoreProg`**: on any connected graph `G` on
`Fin c.n` (`2 ≤ c.n`), `generalCoreProg c` returns `broadcastDominationNumber G`, writes an
`IsOptimalBroadcast G` at `[c.bestOutBase, c.bestOutBase + c.n)`, and preserves `s.frontier`. -/
theorem generalCoreProg_spec {c : GeneralCtx} (G : SimpleGraph (Fin c.n)) [DecidableRel G.Adj]
    (hn2 : 2 ≤ c.n) (hG : G.Connected) (hdisj : c.adjBase + c.n * c.n ≤ c.wsBase)
    {s : Memory.State} (hadj : HoldsAdj G c.adjBase s.mem) :
    let res := (Memory.spec 0).clientResult s (generalCoreProg c)
    let s' := (Memory.spec 0).clientState s (generalCoreProg c)
    res = broadcastDominationNumber G ∧
    IsOptimalBroadcast G (fun v : Fin c.n => s'.mem (c.bestOutBase + v.1)) ∧
    s'.frontier = s.frontier := by
  have hglay := c.layout_spec
  have htop := c.topPathCtx_spec
  have htlay := c.topPathCtx.layout_spec
  rw [htop.1, htop.2.2] at htlay
  have : Nontrivial (Fin c.n) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [Fintype.card_fin]; omega)
  -- Phase 1: APSP and eccentricities / radius / center of `G`.
  have hfw := floydWarshallProg_spec (c := c.topPathCtx) G hdisj hadj
  set s1 := (Memory.spec 0).clientState s (floydWarshallProg c.topPathCtx)
  have hdist1 : ∀ u v : Fin c.n, s1.mem (c.gDistBase + u.1 * c.n + v.1) = G.dist u v :=
    fun u v => (hfw.2.2 u v).2.2 (hG u v)
  have hecc := eccRadProg_spec (c := c.topPathCtx) G hG hdist1
  set s2 := (Memory.spec 0).clientState s1 (eccRadProg c.topPathCtx)
  set radRes := (Memory.spec 0).clientResult s1 (eccRadProg c.topPathCtx)
  have hrho_eq : radRes.1 = graphRadius G := hecc.2.2.1
  have hrho_lt : radRes.1 < c.n := by
    rw [hrho_eq]; simpa [Fintype.card_fin] using graphRadius_lt_card hG
  obtain ⟨hc0_lt, hc0_ecc, hframe_ecc⟩ := hecc.2.2.2
  have hg2 : HoldsGData G s2.mem := by
    refine ⟨fun u v => ?_, fun u v => ?_, hecc.2.1⟩
    · have hlt := List.mul_add_lt_sq u.2 v.2
      rw [hframe_ecc _ (Or.inl (by omega)), hfw.2.1 _ (Or.inl (by omega))]
      exact hadj u v
    · have hlt := List.mul_add_lt_sq u.2 v.2
      rw [hframe_ecc _ (Or.inl (by omega))]
      exact hdist1 u v
  -- Initialize incumbent to radial broadcast `singleBroadcast c0 rho`.
  have hfill := fillRangeProg_spec c.bestOutBase 0 c.n s2
  set s3 := (Memory.spec 0).clientState s2 (fillRangeProg ((c.bestOutBase, 0), c.n))
  set s4 : Memory.State := ⟨Function.update s3.mem (c.bestOutBase + radRes.2) radRes.1, s3.frontier⟩
  let c0f : Fin c.n := ⟨radRes.2, hc0_lt⟩
  have hbo4 : (fun v : Fin c.n => s4.mem (c.bestOutBase + v.1)) =
      singleBroadcast c0f (graphRadius G) := by
    funext v; dsimp only [s4]
    by_cases hv : v = c0f
    · subst hv; rw [singleBroadcast_self, Function.update_self, hrho_eq]
    · have hne : c.bestOutBase + v.1 ≠ c.bestOutBase + radRes.2 := fun h =>
        hv (Fin.ext (by dsimp only [c0f]; omega))
      rw [singleBroadcast_of_ne hv, Function.update_of_ne hne]
      exact hfill.2.1 v.1 v.2
  have hrad_dom : IsDominatingBroadcast G (singleBroadcast c0f (graphRadius G)) := by
    have hpe := isPathEfficientBroadcast_singleBroadcast (G := G) (c := c0f)
      (one_le_graphRadius hG) (graphRadius_le_diam hG) (fun x => by
        rw [mem_closedBall_iff_dist hG, ← hc0_ecc]; exact dist_le_graphEccent hG c0f x)
    exact hpe.isEfficient.isDominating
  have hinv4 : IncumbentInv G s.frontier radRes.1 s4 := by
    refine ⟨hfill.1.trans (hecc.1.trans hfw.1), hg2.of_eq_lt hdisj fun a ha => ?_,
      hbo4 ▸ hrad_dom, ?_⟩
    · dsimp only [s4]; rw [Function.update_of_ne (by omega)]; exact hfill.2.2 a (Or.inl ha)
    · rw [hbo4, broadcastCost_singleBroadcast, hrho_eq]
  -- Pick the optimal peel witness `(xOpt, kOpt)` from Lemma 5.3.
  obtain ⟨xOpt, kOpt, hkOpt1, hkOptr, hOpt⟩ := exists_peel_optimal_candidate hG
  -- Invariant over the outer `x`-loop (`0 .. c.n - 1`).
  have houter := iterate_invariant_of peelXStep (c, radRes.1)
    (fun rem (p : ℕ × ℕ) t => p.1 + rem = c.n ∧ IncumbentInv G s.frontier p.2 t ∧
      (xOpt.1 < p.1 → p.2 = broadcastDominationNumber G))
    (fun rem p t ⟨hsum, hinv, hhit⟩ => by
      have hx : p.1 < c.n := by omega
      let xf : Fin c.n := ⟨p.1, hx⟩
      have hinner := iterate_invariant_of peelKStep (c, p.1)
        (fun remK (q : ℕ × ℕ) u => 1 ≤ q.1 ∧ q.1 + remK = radRes.1 + 1 ∧
          IncumbentInv G s.frontier q.2 u ∧
          q.2 ≤ p.2 ∧
          (xf = xOpt → kOpt < q.1 → q.2 = broadcastDominationNumber G))
        (fun remK q u ⟨hq1_ge, hsumK, hinvK, hleK, hhitK⟩ => by
          have hkr : q.1 ≤ graphRadius G := by rw [← hrho_eq]; omega
          have hst := peelKStep_spec hn2 hG hdisj xf hq1_ge hkr hinvK
          have hq_eta : (q.1, q.2) = q := rfl
          dsimp only [xf] at hst
          rw [hq_eta] at hst
          refine ⟨by rw [hst.1]; omega, by rw [hst.1]; omega, hst.2.2.1,
            hst.2.1.trans hleK, fun hxf hkl => ?_⟩
          rw [hst.1] at hkl
          rcases eq_or_ne kOpt q.1 with heq | hne
          · have hxf' : xf = xOpt := hxf
            have hOpt' : ((closedBall G xf q.1)ᶜ = ∅ ∧
                broadcastCost (singleBroadcast xf q.1) = broadcastDominationNumber G) ∨
              (2 ≤ Nat.card ((closedBall G xf q.1)ᶜ : Set (Fin c.n)) ∧
                (G.induce (closedBall G xf q.1)ᶜ).Connected ∧
                ∀ g : ((closedBall G xf q.1)ᶜ : Set (Fin c.n)) → ℕ,
                  IsOptimalPathBroadcast (G.induce (closedBall G xf q.1)ᶜ) g →
                  broadcastCost (peelExtendBroadcast G xf q.1 g) =
                    broadcastDominationNumber G) := by
              rw [hxf', ← heq]; exact hOpt
            exact hst.2.2.2 hOpt'
          · have hprev := hhitK hxf (by omega)
            have hge : broadcastDominationNumber G ≤
                ((Memory.spec 0).clientResult u (peelKStep ((c, p.1), q))).2 := by
              rw [hst.2.2.1.2.2.2]; exact broadcastDominationNumber_le_cost hst.2.2.1.2.2.1
            have hle := hst.2.1
            omega)
        (n := radRes.1) (a := (1, p.2)) (s := t)
        ⟨le_rfl, by omega, hinv, le_rfl, fun _ hlt => by omega⟩
      have hpx := peelXStep_eval c radRes.1 p.1 p.2 t
      have hp_eta : (p.1, p.2) = p := rfl
      rw [hp_eta] at hpx
      rw [hpx.1, hpx.2]
      have hq1 : ((Memory.spec 0).clientResult t (iterate peelKStep (c, p.1) radRes.1 (1, p.2))).1 =
          radRes.1 + 1 := by have := hinner.2.1; omega
      refine ⟨by omega, hinner.2.2.1, fun hxl => ?_⟩
      rcases eq_or_ne xOpt.1 p.1 with heq | hne
      · have hxf : xf = xOpt := Fin.ext heq.symm
        exact hinner.2.2.2.2 hxf (by rw [hq1, hrho_eq]; omega)
      · have hopt_prev := hhit (by omega)
        have hge : broadcastDominationNumber G ≤
            ((Memory.spec 0).clientResult t (iterate peelKStep (c, p.1) radRes.1 (1, p.2))).2 := by
          rw [hinner.2.2.1.2.2.2]; exact broadcastDominationNumber_le_cost hinner.2.2.1.2.2.1
        have hle := hinner.2.2.2.1
        omega)
    (n := c.n) (a := (0, radRes.1)) (s := s4)
    ⟨Nat.zero_add _, hinv4, fun h => absurd h (Nat.not_lt_zero _)⟩
  -- Stitch `generalCoreProg` evaluation.
  have hgc := generalCoreProg_eval_ok c s ⟨hrho_lt, hc0_lt⟩
  dsimp only at hgc ⊢
  rw [hgc.1, hgc.2]
  have hp1 : ((Memory.spec 0).clientResult s4
      (iterate peelXStep (c, radRes.1) c.n (0, radRes.1))).1 = c.n := by
    have := houter.1; omega
  have hres_eq : ((Memory.spec 0).clientResult s4
      (iterate peelXStep (c, radRes.1) c.n (0, radRes.1))).2 = broadcastDominationNumber G :=
    houter.2.2 (by rw [hp1]; exact xOpt.2)
  refine ⟨hres_eq, ⟨houter.2.1.2.2.1, ?_⟩, houter.2.1.1⟩
  rw [← houter.2.1.2.2.2, hres_eq]

/-- Standalone Word-RAM implementation of Algorithm 2 (`Fast-Optimal-Broadcast`) on
`encodeGraph G`: allocates `generalScratch n` dirty words (`O(n^3)` space), handles `n ≤ 1` by
writing the zero broadcast and returning `0`, and runs `generalCoreProg` for `2 ≤ n`. -/
@[expose] def fastOptimalBroadcastProg (_ : Unit) : Memory.Prog ℕ := do
  let n ← Memory.read 1
  let wsBase ← Memory.allocDirty (generalScratch n)
  let c : GeneralCtx := ⟨n, 2, wsBase⟩
  if 2 ≤ n then
    generalCoreProg c
  else
    fillRangeProg ((c.bestOutBase, 0), n)
    pure 0

theorem fastOptimalBroadcastProg_realizesBounded :
    RealizesBounded .exact fastOptimalBroadcastProg
      (WordEncoding.encode (α := Unit))
      (WordEncoding.encode (α := ℕ))
      (fun w _ s =>
        2 + s.mem 1 * s.mem 1 ≤ s.frontier ∧
        Fits w (s.frontier + generalScratch (s.mem 1) + 16))
      (fun _ s => generalWork (s.mem 1)) := by
  unfold fastOptimalBroadcastProg
  realize [generalCoreProg_realizesBounded, fillRangeProg_realizesBounded]
  all_goals
    obtain ⟨hfr, hfit⟩ := h
    have hgs := (generalWorkspace_spec (s.mem 1)).2
    have hps := (pathWorkspace_spec (s.mem 1)).2
    have hglay := (GeneralCtx.mk (s.mem 1) 2 s.frontier).layout_spec
    dsimp only at hglay
    first
    | exact ⟨hfr, hfit⟩
    | (apply hfit.of_le; omega)
    | (split_ifs <;> omega)

/-- **Theorem 1.2 / Theorem 5.4 (`thm:general-main`, `thm:general`)**: There exists a single
uniform, width-blind, randomness-free Word-RAM program (`Program .standard R` and structured
`Code .standard R`) implementing Algorithm 2 (`Fast-Optimal-Broadcast`) that, for every
connected unweighted graph `G` on `Fin n` (`1 ≤ n`) and every word width `w` with
`Fits w (generalWorkspace n + 16)`:
* runs in `O(n^5)` time (`steps + 1 ≤ C_time * (n + 1)^5`),
* uses `O(n^3)` working space (`y.regs frontier = generalWorkspace n ≤ C_space * (n + 1)^3`) with
  every load and store strictly below `y.regs frontier` (`ExecBounded`),
* returns `0` with the zero broadcast when `n = 1` (convention `γ_b(K_1) = 0`), and
* returns `broadcastDominationNumber G` with an `IsOptimalBroadcast G` at
  `fun v : Fin n => y.mem (generalOutAddr n v.1)` when `2 ≤ n`. -/
theorem exists_fastOptimalBroadcast_program :
    ∃ (r C_time C_space pc : ℕ) (code : Code .standard r) (prog : Program .standard r)
      (frontier : Fin r) (out : Fin r),
      ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      ∀ (n w : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        1 ≤ n → G.Connected → Fits w (generalWorkspace n + 16) →
        ∃ y steps res,
          ExecBounded w (y.regs frontier) code (Data.init (encodeGraph G)) y steps ∧
          Runs w prog (State.init (encodeGraph G)) ⟨pc, y⟩ steps ∧
          step w prog ⟨pc, y⟩ = .halt res ∧
          y.regs out = res ∧
          y.regs frontier = generalWorkspace n ∧
          y.regs frontier ≤ C_space * (n + 1) ^ 3 ∧
          steps + 1 ≤ C_time * (n + 1) ^ 5 ∧
          (n = 1 → res = 0 ∧ ∀ v : Fin n, y.mem (generalOutAddr n v.1) = 0) ∧
          (2 ≤ n → res = broadcastDominationNumber G ∧
            IsOptimalBroadcast G (fun v : Fin n => y.mem (generalOutAddr n v.1))) := by
  obtain ⟨r, C, pc, code, prog, frontier, out, hnw, hrf, hrun⟩ :=
    exists_bounded_standard_program_of_realizesBounded fastOptimalBroadcastProg_realizesBounded
  refine ⟨r, C * 120 + 1, 20, pc, code, prog, frontier, out, hnw, hrf, ?_⟩
  intro n w G _ hn1 hG hw
  have hgw := generalWorkspace_spec n
  have hglay := (GeneralCtx.mk n 2 (2 + n * n)).layout_spec
  dsimp only at hglay
  set words := encodeGraph G
  set s0 := Memory.State.init words
  have hmem1 : s0.mem 1 = n := init_mem_one_encodeGraph G
  have hfr0 : s0.frontier = 2 + n * n := init_frontier_encodeGraph G
  have hlen : words.length = 1 + n * n := length_encodeGraph G
  have hw_len : Fits w (words.length + 1) := hw.of_le (by omega)
  have hin : InputFits w words := inputFits_encodeGraph G (hw.of_le (by omega))
  have hsafe : 2 + s0.mem 1 * s0.mem 1 ≤ s0.frontier ∧
      Fits w (s0.frontier + generalScratch (s0.mem 1) + 16) := by
    rw [hmem1, hfr0]; exact ⟨le_rfl, hw.of_le (by omega)⟩
  have hwf0 : Memory.WellFormed w s0 := Memory.wellFormed_init hin hw_len
  have hvh : (Memory.spec w).ValidHistory s0
      ((Memory.spec w).clientHistory s0 (fastOptimalBroadcastProg ())) := by
    unfold fastOptimalBroadcastProg; dsimp only
    refine validHistory_read_bind (by rw [hfr0]; omega) ?_
    rw [hmem1]
    refine validHistory_allocDirty_bind (by rw [hfr0]; exact hw.of_le (by omega)) ?_
    rw [hfr0]
    set s1 : Memory.State := ⟨s0.mem, 2 + n * n + generalScratch n⟩
    have hwf1 : Memory.WellFormed w s1 := by
      have h0 := wellFormed_clientState hwf0
        (validHistory_allocDirty (k := generalScratch n) (by rw [hfr0]; exact hw.of_le (by omega)))
      rwa [clientState_allocDirty, hfr0] at h0
    split_ifs with hn2
    · exact validHistory_generalCoreProg hwf1 ⟨le_rfl, hw⟩ le_rfl
    · refine validHistory_bind_step (validHistory_fillRangeProg hwf1 (by
          dsimp only [s1]; omega) (fits_zero w))
        (validHistory_pure _ _ _)
  obtain ⟨y, steps, hexec, hruns, hhalt, hout_reg, hmem_st, hsteps⟩ :=
    hrun w words hw_len hin hsafe hvh
  set s1 : Memory.State := ⟨s0.mem, 2 + n * n + generalScratch n⟩
  have hadj1 : HoldsAdj G 2 s1.mem := holdsAdj_init_encodeGraph G
  set res := (Memory.spec 0).clientResult s0 (fastOptimalBroadcastProg ())
  set sf := (Memory.spec 0).clientState s0 (fastOptimalBroadcastProg ())
  have hcost : memoryCost (fastOptimalBroadcastProg ()) s0 ≤
      46 * n ^ 5 + 33 * n ^ 4 + 19 * n ^ 3 + 6 * n ^ 2 + 2 * n + 3 := by
    unfold fastOptimalBroadcastProg; dsimp only
    rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hmem1,
      memoryCost_bind', memoryCost_allocDirty, clientResult_allocDirty, clientState_allocDirty,
      hfr0]
    split_ifs with hn2
    · have hc := memoryCost_generalCoreProg_le ⟨n, 2, 2 + n * n⟩ s1
      dsimp only [s1] at hc; omega
    · rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]
      have hf := memoryCost_fillRangeProg_le (GeneralCtx.mk n 2 (2 + n * n)).bestOutBase 0 n s1
      dsimp only [s1] at hf; omega
  have hsteps_quint : steps + 1 ≤ (C * 120 + 1) * (n + 1) ^ 5 := by
    have hexp5 : (n + 1) ^ 5 = n ^ 5 + 5 * n ^ 4 + 10 * n ^ 3 + 10 * n ^ 2 + 5 * n + 1 := by ring
    have hexp4 : (n + 1) ^ 4 = n ^ 4 + 4 * n ^ 3 + 6 * n ^ 2 + 4 * n + 1 := by ring
    have hwork_le : memoryCost (fastOptimalBroadcastProg ()) s0 + generalWork (s0.mem 1) + 1 ≤
        120 * (n + 1) ^ 5 := by
      rw [hmem1, generalWork_eq]; omega
    have hmul : C * (memoryCost (fastOptimalBroadcastProg ()) s0 + generalWork (s0.mem 1) + 1) ≤
        C * (120 * (n + 1) ^ 5) := Nat.mul_le_mul_left C hwork_le
    nlinarith
  have hfr_eq : sf.frontier = generalWorkspace n := by
    dsimp only [sf, fastOptimalBroadcastProg]
    rw [clientState_bind_read, hmem1, clientState_bind, clientResult_allocDirty,
      clientState_allocDirty, hfr0]
    split_ifs with hn2
    · exact (generalCoreProg_spec (c := ⟨n, 2, 2 + n * n⟩) (s := s1) G hn2 hG le_rfl hadj1).2.2
    · rw [clientState_bind, clientState_pure]
      exact (fillRangeProg_spec _ _ _ s1).1
  have hy_fr : y.regs frontier = generalWorkspace n := by
    have := congrArg Memory.State.frontier hmem_st
    simpa [memoryState] using this.trans hfr_eq
  have hy_mem : y.mem = sf.mem := by
    have := congrArg Memory.State.mem hmem_st
    simpa [memoryState] using this
  refine ⟨y, steps, res, hexec, hruns, hhalt, hout_reg, hy_fr,
    hy_fr.le.trans (generalWorkspace_le n), hsteps_quint, ?_, ?_⟩
  · intro hn_eq
    have hnot2 : ¬ 2 ≤ n := by omega
    have hres_eq : res = 0 := by
      dsimp only [res, fastOptimalBroadcastProg]
      rw [clientResult_bind_read, hmem1, clientResult_bind, clientResult_allocDirty,
        clientState_allocDirty, hfr0]
      simp only [hnot2, ↓reduceIte, clientResult_bind, clientResult_pure]
    refine ⟨hres_eq, fun v => ?_⟩
    rw [hy_mem]
    dsimp only [sf, fastOptimalBroadcastProg]
    rw [clientState_bind_read, hmem1, clientState_bind, clientResult_allocDirty,
      clientState_allocDirty, hfr0]
    simp only [hnot2, ↓reduceIte]
    rw [clientState_bind, clientState_pure]
    exact (fillRangeProg_spec (GeneralCtx.mk n 2 (2 + n * n)).bestOutBase 0 n s1).2.1 v.1 v.2
  · intro hn2
    have hgc := generalCoreProg_spec (c := ⟨n, 2, 2 + n * n⟩) (s := s1) G hn2 hG le_rfl hadj1
    have hres_eq : res = broadcastDominationNumber G := by
      dsimp only [res, fastOptimalBroadcastProg]
      rw [clientResult_bind_read, hmem1, clientResult_bind, clientResult_allocDirty,
        clientState_allocDirty, hfr0]
      simp only [hn2, ↓reduceIte]
      exact hgc.1
    have hout_eq : (fun v : Fin n => y.mem (generalOutAddr n v.1)) =
        (fun v : Fin n => ((Memory.spec 0).clientState s1
          (generalCoreProg ⟨n, 2, 2 + n * n⟩)).mem
            ((GeneralCtx.mk n 2 (2 + n * n)).bestOutBase + v.1)) := by
      funext v; rw [hy_mem]
      dsimp only [sf, fastOptimalBroadcastProg]
      rw [clientState_bind_read, hmem1, clientState_bind, clientResult_allocDirty,
        clientState_allocDirty, hfr0]
      simp only [hn2, ↓reduceIte]
      rfl
    rw [hout_eq]
    exact ⟨hres_eq, hgc.2.1⟩

end GeneralSpecAndMain

end Papers.arxiv_2605_20526
