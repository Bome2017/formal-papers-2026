module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Scheder, Johannes Tantow, "Solving
   Stackelberg Vertex Cover on trees using split and join", arXiv:2607.16078,
   https://arxiv.org/abs/2607.16078. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16078.SplitJoin
import CslibFrontier.Algorithms.Lean.MaxFlow.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integrality of Optimal Prices and Weight Splits

This module formalizes Lemma `lem:int-prices` (Section 2.3, lines 578–586) of Dominik Scheder
and Johannes Tantow, *Solving Stackelberg Vertex Cover on trees using split and join*
(`arXiv:2607.16078`), together with its integer weight-splitting corollary used in Section 5.

For any finite bipartite graph `G`, natural-number fixed weights `w : V → ℕ`, and arbitrary
commitment `C`, we show that every feasible pricing `p` is dominated by a feasible pricing `p'`
whose finite prices are all natural numbers (`exists_int_feasible_pricing_ge`). The proof uses
bipartite complementary slackness on the witnessing minimum vertex cover `X` followed by two
calls to `Cslib.Algorithms.Lean.MaxFlow.Network.exists_maxFlow_eq_minCut` on the bipartite
cut-edge network `(X, V \ X)`.

## Main results

* `Papers.arxiv_2607_16078.IsIntPricing`: predicate that every price on `P` is `⊤` or a natural
  number.
* `Papers.arxiv_2607_16078.exists_int_feasible_pricing_ge`: every feasible pricing on a
  bipartite graph with integer fixed weights is dominated by a feasible integer-valued pricing.
* `Papers.arxiv_2607_16078.exists_int_opt_pricing` (`lem:int-prices`): whenever the optimum
  is finite (neither `⊥` nor `⊤`), there exists an optimal feasible pricing with integer-or-`⊤`
  prices.
* `Papers.arxiv_2607_16078.optRev_split_at_fixed_price_cut_nat`: for integer weights on a
  bipartite graph splitting at a committed fixed-price vertex `u`, the supremum in
  `col-split-fix` may be restricted to natural-number weight splits.
-/

public section

namespace Papers.arxiv_2607_16078

open scoped ENNReal NNReal BigOperators
open Cslib.Algorithms.Lean.MaxFlow

section IntPricingDefs

variable {V : Type*}

/-- A pricing scheme `p` is *integral* on `P` if every priceable vertex receives either `∞` or
a natural number. -/
def IsIntPricing (P : Finset V) (p : Pricing V) : Prop :=
  ∀ u ∈ P, p u = ⊤ ∨ ∃ n : ℕ, p u = (n : ℝ≥0∞)

theorem isIntPricing_iff {P : Finset V} {p : Pricing V} :
    IsIntPricing P p ↔ ∀ u ∈ P, p u = ⊤ ∨ ∃ n : ℕ, p u = (n : ℝ≥0∞) := by rfl

/-- An integral pricing scheme has natural-number revenue. -/
theorem exists_nat_revenue_of_isIntPricing {P : Finset V} {p : Pricing V}
    (hInt : IsIntPricing P p) : ∃ r : ℕ, revenue P p = (r : ℝ≥0) := by
  classical
  have hterm : ∀ u ∈ P, ∃ n : ℕ, (p u).toNNReal = (n : ℝ≥0) := fun u hu => by
    rcases hInt u hu with htop | ⟨n, hn⟩
    · exact ⟨0, by simp [htop]⟩
    · exact ⟨n, by simp [hn]⟩
  choose f hf using hterm
  refine ⟨∑ u ∈ P.attach, f u.1 u.2, ?_⟩
  rw [revenue_eq_sum, ← Finset.sum_attach P (fun u => (p u).toNNReal), Nat.cast_sum]
  exact Finset.sum_congr rfl fun u _ => hf u.1 u.2

end IntPricingDefs

/-! ### Real Flow–Cut Weak Duality and Incidence Sum Helpers -/

section Helpers

/-- Weak flow–cut inequality for real-valued flows on a `MaxFlow.Network`: the net outflow at
the source is bounded above by the capacity of any `s`-`t` cut `S`. -/
private lemma real_flow_le_cutCapacity {W : Type*} [Fintype W] [DecidableEq W]
    (N : Network W) (g : W → W → ℝ)
    (hg0 : ∀ a b, 0 ≤ g a b) (hgCap : ∀ a b, g a b ≤ (N.cap a b : ℝ))
    (hgCons : ∀ v, v ≠ N.s → v ≠ N.t → ∑ a : W, g a v = ∑ b : W, g v b)
    {S : Finset W} (hS : N.IsCut S) :
    (∑ b : W, g N.s b) - (∑ a : W, g a N.s) ≤ (N.cutCapacity S : ℝ) := by
  have hsumS :
      ∑ v ∈ S, ((∑ b : W, g v b) - (∑ a : W, g a v)) =
        (∑ b : W, g N.s b) - (∑ a : W, g a N.s) := by
    rw [Finset.sum_eq_single N.s]
    · intro v hv hvs
      have hvt : v ≠ N.t := fun h => hS.2 (h ▸ hv)
      linarith [hgCons v hvs hvt]
    · intro hnot
      exact absurd hS.1 hnot
  have hsplit : ∀ v : W,
      (∑ b : W, g v b) = (∑ b ∈ S, g v b) + (∑ b ∈ Finset.univ \ S, g v b) := by
    intro v
    have hdisj : Disjoint S (Finset.univ \ S) := Finset.disjoint_sdiff
    have hunion : S ∪ (Finset.univ \ S) = Finset.univ := by
      ext x; simp
    rw [← Finset.sum_union hdisj, hunion]
  have hsplitIn : ∀ v : W,
      (∑ a : W, g a v) = (∑ a ∈ S, g a v) + (∑ a ∈ Finset.univ \ S, g a v) := by
    intro v
    have hdisj : Disjoint S (Finset.univ \ S) := Finset.disjoint_sdiff
    have hunion : S ∪ (Finset.univ \ S) = Finset.univ := by
      ext x; simp
    rw [← Finset.sum_union hdisj, hunion]
  have hcancel :
      ∑ v ∈ S, ((∑ b : W, g v b) - (∑ a : W, g a v)) =
        (∑ v ∈ S, ∑ b ∈ Finset.univ \ S, g v b) - (∑ v ∈ S, ∑ a ∈ Finset.univ \ S, g a v) := by
    simp_rw [hsplit, hsplitIn, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hcomm : ∑ v ∈ S, ∑ b ∈ S, g v b = ∑ v ∈ S, ∑ a ∈ S, g a v := Finset.sum_comm
    linarith
  have hnonneg : 0 ≤ ∑ v ∈ S, ∑ a ∈ Finset.univ \ S, g a v :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hg0 _ _
  have hcap :
      ∑ v ∈ S, ∑ b ∈ Finset.univ \ S, g v b ≤ (N.cutCapacity S : ℝ) := by
    rw [Network.cutCapacity, Nat.cast_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [Nat.cast_sum]
    exact Finset.sum_le_sum fun b _ => hgCap v b
  linarith

/-- Reindex a sum over `G.incidenceFinset v` as a sum over `G.neighborFinset v`. -/
private lemma sum_incidence_eq_sum_neighbor {V M : Type*} [Fintype V]
    [AddCommMonoid M] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (f : Sym2 V → M) :
    ∑ e ∈ G.incidenceFinset v, f e = ∑ w ∈ G.neighborFinset v, f s(v, w) := by
  classical
  symm
  refine Finset.sum_nbij (fun w => s(v, w)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro w hw
    rw [SimpleGraph.mem_incidenceFinset, SimpleGraph.mk'_mem_incidenceSet_iff]
    exact ⟨(G.mem_neighborFinset v w).mp hw, Or.inl rfl⟩
  · intro w₁ _ w₂ _ h
    rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact h2
    · exact h2.trans h1
  · intro e he
    rw [Finset.mem_coe, SimpleGraph.mem_incidenceFinset] at he
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mk'_mem_incidenceSet_iff] at he
      rcases he.2 with h | h
      · exact ⟨b, Finset.mem_coe.mpr ((G.mem_neighborFinset v b).mpr (h ▸ he.1)), by rw [h]⟩
      · exact ⟨a, Finset.mem_coe.mpr ((G.mem_neighborFinset v a).mpr (h ▸ he.1.symm)),
          by rw [h, Sym2.eq_swap]⟩

end Helpers

/-! ### Integrality via Two-Stage Max-Flow Rounding -/

section MainIntegrality

/-- Vertex set `FlowV V := {s, t} ∪ V` encoded as `Option (Option V)`. -/
private abbrev FlowV (V : Type*) := Option (Option V)

/-- **Dominance by an integral pricing** (core engine of Lemma `lem:int-prices`, Section 2.3):
for any finite bipartite graph `G`, integer fixed-price weights `w : V → ℕ`, arbitrary commitment
`C`, and feasible pricing `p`, there exists an integral feasible pricing `p'` with
`revenue P p ≤ revenue P p'`. -/
theorem exists_int_feasible_pricing_ge {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} (hBip : G.IsBipartite) (P : Finset V) (w : V → ℕ) (C : Commitment V)
    {p : Pricing V} (hp : IsFeasiblePricing G P (fun v => (w v : ℝ≥0)) C p) :
    ∃ p' : Pricing V,
      IsIntPricing P p' ∧
      IsFeasiblePricing G P (fun v => (w v : ℝ≥0)) C p' ∧
      revenue P p ≤ revenue P p' := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨X, hMin, hFin, hSell, hSat⟩ := hp.exists_witness
  -- Step 1: Cap `∞` weights outside `X` at a finite constant `K` and obtain an optimal real dual.
  let c₀ : V → ℝ≥0∞ := combinedWeight P (fun v => (w v : ℝ≥0)) p
  let K : ℝ≥0 := (vcWeight c₀ X).toNNReal + 1
  let c : V → ℝ≥0 := fun v => if c₀ v = ⊤ then K else (c₀ v).toNNReal
  have hc_lt : ∀ v ∈ X, c₀ v < ⊤ := vcWeight_lt_top_iff.mp hFin
  have hc_X : ∀ v ∈ X, (c v : ℝ≥0∞) = c₀ v := fun v hv => by
    simp [c, (hc_lt v hv).ne, ENNReal.coe_toNNReal (hc_lt v hv).ne]
  have hc_notP : ∀ v ∉ P, c v = (w v : ℝ≥0) := fun v hv => by
    have h1 : c₀ v = ((w v : ℝ≥0) : ℝ≥0∞) := combinedWeight_of_notMem hv
    simp [c, h1]
  have hc_memP_X : ∀ v ∈ X, v ∈ P → c v = (p v).toNNReal := fun v hvX hvP => by
    have hlt : p v < ⊤ := by
      have := hc_lt v hvX
      dsimp only [c₀] at this
      rwa [combinedWeight_of_mem hvP] at this
    simp [c, c₀, combinedWeight_of_mem hvP, hlt.ne]
  have hMin_c : IsMinVertexCover G (fun v => (c v : ℝ≥0∞)) X := by
    refine ⟨hMin.isCover, fun Y hY => ?_⟩
    have hXeq : vcWeight (fun v => (c v : ℝ≥0∞)) X = vcWeight c₀ X := by
      rw [vcWeight_eq_sum, vcWeight_eq_sum]
      exact Finset.sum_congr rfl fun v hv => hc_X v hv
    rw [hXeq]
    by_cases hYfin : ∀ v ∈ Y, c₀ v < ⊤
    · have hYeq : vcWeight (fun v => (c v : ℝ≥0∞)) Y = vcWeight c₀ Y := by
        rw [vcWeight_eq_sum, vcWeight_eq_sum]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hlt := hYfin v hv
        simp [c, hlt.ne, ENNReal.coe_toNNReal hlt.ne]
      rw [hYeq]
      exact hMin.min_le Y hY
    · push Not at hYfin
      obtain ⟨v, hvY, hvtop⟩ := hYfin
      have hv_eq : c₀ v = ⊤ := top_unique hvtop
      calc
        vcWeight c₀ X = ((vcWeight c₀ X).toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal hFin.ne).symm
        _ ≤ (K : ℝ≥0∞) := by exact_mod_cast le_self_add
        _ = (c v : ℝ≥0∞) := by simp [c, hv_eq]
        _ ≤ vcWeight (fun x => (c x : ℝ≥0∞)) Y := by
            rw [vcWeight_eq_sum]
            exact Finset.single_le_sum (f := fun x => (c x : ℝ≥0∞)) (fun _ _ => bot_le) hvY
  obtain ⟨y, hyFeas, hyOpt⟩ := exists_optimal_dual_real hBip c
  have hXeqOpt : ∑ e ∈ G.edgeFinset, y e = ∑ v ∈ X, c v := by
    rw [hyOpt, ← ENNReal.coe_inj, coe_vcOptNNReal, ← hMin_c.vcWeight_eq_vcOpt, vcWeight_coe_eq_sum]
  obtain ⟨hTight, hZeroBoth⟩ := complementary_slackness_vc hyFeas hMin_c.isCover hXeqOpt
  -- Express incident sums of `y` using edges crossing `(X, V \ X)`.
  have hy_out_X : ∀ a ∈ X,
      ∑ b : V, (if b ∉ X ∧ G.Adj a b then (y s(a, b) : ℝ) else 0) = (c a : ℝ) := by
    intro a haX
    have h1 := congrArg NNReal.toReal (hTight a haX)
    rw [sum_incidence_eq_sum_neighbor, NNReal.coe_sum] at h1
    rw [← h1, ← Finset.sum_subset (Finset.subset_univ (G.neighborFinset a))]
    · refine Finset.sum_congr rfl fun b hb => ?_
      have hadj : G.Adj a b := (G.mem_neighborFinset a b).mp hb
      by_cases hbX : b ∈ X
      · have h0 : y s(a, b) = 0 := by
          by_contra hne
          rcases hZeroBoth a b hadj (pos_iff_ne_zero.mpr hne) with ⟨_, h⟩ | ⟨h, _⟩
          · exact h hbX
          · exact h haX
        simp [hbX, h0]
      · simp [hbX, hadj]
    · intro b _ hnot
      have hna : ¬G.Adj a b := fun h => hnot ((G.mem_neighborFinset a b).mpr h)
      simp [hna]
  have hy_in_notX : ∀ b ∉ X,
      ∑ a : V, (if a ∈ X ∧ G.Adj a b then (y s(a, b) : ℝ) else 0) =
        ∑ e ∈ G.incidenceFinset b, (y e : ℝ) := by
    intro b hbX
    rw [sum_incidence_eq_sum_neighbor]
    rw [← Finset.sum_subset (Finset.subset_univ (G.neighborFinset b))]
    · refine Finset.sum_congr rfl fun a ha => ?_
      have hadj : G.Adj b a := (G.mem_neighborFinset b a).mp ha
      have haX : a ∈ X := by
        rcases hMin.isCover hadj with h | h
        · exact absurd h hbX
        · exact h
      simp [haX, hadj.symm, Sym2.eq_swap]
    · intro a _ hnot
      have hna : ¬G.Adj a b := fun h => hnot ((G.mem_neighborFinset b a).mpr h.symm)
      simp [hna]
  have hy_in_le_w : ∀ b, b ∉ X → b ∉ P →
      ∑ a : V, (if a ∈ X ∧ G.Adj a b then (y s(a, b) : ℝ) else 0) ≤ (w b : ℝ) := by
    intro b hbX hbP
    rw [hy_in_notX b hbX]
    have hle := hyFeas.vertex_le b
    rw [hc_notP b hbP] at hle
    simpa [NNReal.coe_sum] using (NNReal.coe_le_coe.mpr hle)
  -- Big-M upper bound strictly exceeding total dual weight.
  let M : ℕ := Nat.ceil (∑ e ∈ G.edgeFinset, (y e : ℝ)) + 1
  have hy_le_M : ∀ a b : V, G.Adj a b → (y s(a, b) : ℝ) ≤ (M : ℝ) := by
    intro a b hadj
    have h1 : (y s(a, b) : ℝ) ≤ ∑ e ∈ G.edgeFinset, (y e : ℝ) :=
      Finset.single_le_sum (f := fun e => (y e : ℝ)) (fun _ _ => NNReal.coe_nonneg _)
        (SimpleGraph.mem_edgeFinset.mpr hadj)
    have h2 : ∑ e ∈ G.edgeFinset, (y e : ℝ) ≤ (Nat.ceil (∑ e ∈ G.edgeFinset, (y e : ℝ)) : ℝ) :=
      Nat.le_ceil _
    have h3 : (Nat.ceil (∑ e ∈ G.edgeFinset, (y e : ℝ)) : ℝ) ≤ (M : ℝ) := by
      dsimp only [M]; push_cast; linarith
    linarith
  have hy_inc_le_M : ∀ v : V, ∑ e ∈ G.incidenceFinset v, (y e : ℝ) ≤ (M : ℝ) := by
    intro v
    have h1 : ∑ e ∈ G.incidenceFinset v, (y e : ℝ) ≤ ∑ e ∈ G.edgeFinset, (y e : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (SimpleGraph.incidenceFinset_subset G v)
        (fun _ _ _ => NNReal.coe_nonneg _)
    have h2 : ∑ e ∈ G.edgeFinset, (y e : ℝ) ≤ (M : ℝ) := by
      have := Nat.le_ceil (∑ e ∈ G.edgeFinset, (y e : ℝ))
      dsimp only [M]; push_cast; linarith
    linarith
  -- Step 2: Stage-1 MaxFlow `N₁` saturates all fixed-price vertices in `X \ P`.
  let N₁ : Network (FlowV V) :=
    { s := none
      t := some none
      cap := fun a b =>
        match a, b with
        | none, some (some v) => if v ∈ X ∧ v ∉ P then w v else 0
        | some (some u), some (some v) => if u ∈ X ∧ v ∉ X ∧ G.Adj u v then M else 0
        | some (some v), some none => if v ∉ X then (if v ∉ P then w v else M) else 0
        | _, _ => 0 }
  have hst₁ : N₁.s ≠ N₁.t := by simp [N₁]
  obtain ⟨f₀, S₀, _, hS₀min, hf₀val⟩ := Network.exists_maxFlow_eq_minCut (N := N₁) hst₁
  have hf₀_zero : ∀ a b, N₁.cap a b = 0 → f₀ a b = 0 := fun a b h =>
    Nat.le_zero.mp (h ▸ f₀.le_cap a b)
  -- Real flow `g₀` in `N₁` obtained by restricting `y` to edges incident to `X \ P`.
  let g₀ : FlowV V → FlowV V → ℝ := fun a b =>
    match a, b with
    | none, some (some v) => if v ∈ X ∧ v ∉ P then (w v : ℝ) else 0
    | some (some u), some (some v) =>
        if u ∈ X ∧ u ∉ P ∧ v ∉ X ∧ G.Adj u v then (y s(u, v) : ℝ) else 0
    | some (some v), some none =>
        if v ∉ X then
          ∑ u : V, if u ∈ X ∧ u ∉ P ∧ G.Adj u v then (y s(u, v) : ℝ) else 0
        else 0
    | _, _ => 0
  have hg₀_nonneg : ∀ a b, 0 ≤ g₀ a b := by
    intro a b
    rcases a with _ | _ | u
    · rcases b with _ | _ | v
      · simp [g₀]
      · simp [g₀]
      · dsimp only [g₀]; split_ifs <;> positivity
    · simp [g₀]
    · rcases b with _ | _ | v
      · simp [g₀]
      · dsimp only [g₀]
        by_cases huX : u ∈ X
        · simp [huX]
        · rw [ite_eq_left huX]
          exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
      · dsimp only [g₀]; split_ifs <;> positivity
  have hg₀_cap : ∀ a b, g₀ a b ≤ (N₁.cap a b : ℝ) := by
    intro a b
    rcases a with _ | _ | u
    · rcases b with _ | _ | v
      · simp [g₀, N₁]
      · simp [g₀, N₁]
      · dsimp only [g₀, N₁]; split_ifs <;> simp
    · simp [g₀, N₁]
    · rcases b with _ | _ | v
      · simp [g₀, N₁]
      · dsimp only [g₀, N₁]
        by_cases huX : u ∈ X
        · simp [huX]
        · rw [ite_eq_left huX, ite_eq_left huX]
          have hle_full :
              ∑ a : V, (if a ∈ X ∧ a ∉ P ∧ G.Adj a u then (y s(a, u) : ℝ) else 0) ≤
                ∑ a : V, (if a ∈ X ∧ G.Adj a u then (y s(a, u) : ℝ) else 0) := by
            refine Finset.sum_le_sum fun a _ => ?_
            by_cases ha : a ∈ X ∧ a ∉ P ∧ G.Adj a u
            · rw [ite_eq_left ha, ite_eq_left ⟨ha.1, ha.2.2⟩]
            · rw [ite_eq_right ha]; split_ifs <;> positivity
          by_cases huP : u ∈ P
          · rw [ite_eq_right (not_not.mpr huP)]
            exact hle_full.trans (by rw [hy_in_notX u huX]; exact hy_inc_le_M u)
          · rw [ite_eq_left huP]
            exact hle_full.trans (hy_in_le_w u huX huP)
      · dsimp only [g₀, N₁]
        by_cases h1 : u ∈ X ∧ u ∉ P ∧ v ∉ X ∧ G.Adj u v
        · have h2 : u ∈ X ∧ v ∉ X ∧ G.Adj u v := ⟨h1.1, h1.2.2.1, h1.2.2.2⟩
          rw [ite_eq_left h1, ite_eq_left h2]
          exact hy_le_M u v h1.2.2.2
        · rw [ite_eq_right h1]
          positivity
  have hg₀_cons : ∀ z, z ≠ N₁.s → z ≠ N₁.t → ∑ a : FlowV V, g₀ a z = ∑ b : FlowV V, g₀ z b := by
    intro z hzs hzt
    rcases z with _ | _ | v
    · exact absurd rfl hzs
    · exact absurd rfl hzt
    · rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_option, Fintype.sum_option]
      simp only [g₀, zero_add]
      by_cases hvX : v ∈ X
      · simp only [hvX, not_true_eq_false, false_and, and_false, ↓reduceIte, Finset.sum_const_zero,
          add_zero]
        by_cases hvP : v ∈ P
        · simp [hvP]
        · simp only [hvP, not_false_eq_true, and_self, true_and, ↓reduceIte]
          have h := hy_out_X v hvX
          rw [hc_notP v hvP] at h
          simpa using h.symm
      · simp [hvX]
  have hf₀_ge_sumF :
      ∑ v ∈ X with v ∉ P, w v ≤ f₀.value := by
    have hreal := real_flow_le_cutCapacity N₁ g₀ hg₀_nonneg hg₀_cap hg₀_cons hS₀min.1
    have hsrc : (∑ b : FlowV V, g₀ N₁.s b) - (∑ a : FlowV V, g₀ a N₁.s) =
        ∑ v ∈ X with v ∉ P, (w v : ℝ) := by
      have hin0 : ∑ a : FlowV V, g₀ a none = 0 :=
        Finset.sum_eq_zero fun a _ => by rcases a with _ | _ | u <;> rfl
      rw [show N₁.s = none from rfl, hin0, sub_zero, Fintype.sum_option, Fintype.sum_option]
      simp only [g₀, zero_add, Finset.sum_filter]
      rw [← Finset.sum_subset (Finset.subset_univ X)]
      · refine Finset.sum_congr rfl fun v hv => by simp [hv]
      · intro v _ hvnot; simp [hvnot]
    rw [hsrc] at hreal
    have hnat : ((∑ v ∈ X with v ∉ P, w v : ℕ) : ℝ) ≤ (N₁.cutCapacity S₀ : ℝ) := by
      simpa [Nat.cast_sum] using hreal
    have hle_nat : ∑ v ∈ X with v ∉ P, w v ≤ N₁.cutCapacity S₀ := Nat.cast_le.mp hnat
    have hz : ((∑ v ∈ X with v ∉ P, w v : ℕ) : ℤ) ≤ (N₁.cutCapacity S₀ : ℤ) :=
      Int.ofNat_le.mpr hle_nat
    omega
  -- Hence `f₀` saturates `s → v` for every `v ∈ X \ P`!
  have hf₀_val_eq : f₀.value = ∑ v : V, (f₀ none (some (some v)) : ℤ) := by
    rw [Network.Flow.value, Network.Flow.netOut]
    have hin0 : ∑ a : FlowV V, (f₀ a none : ℤ) = 0 := Finset.sum_eq_zero fun a _ => by
      have h0 : f₀ a none = 0 := hf₀_zero _ _ (by rcases a with _ | _ | u <;> simp [N₁])
      simp [h0]
    change (∑ b : FlowV V, (f₀ none b : ℤ)) - (∑ a : FlowV V, (f₀ a none : ℤ)) = _
    rw [hin0, sub_zero, Fintype.sum_option, Fintype.sum_option]
    have h0 : f₀ none none = 0 := hf₀_zero _ _ (by simp [N₁])
    have h1 : f₀ none (some none) = 0 := hf₀_zero _ _ (by simp [N₁])
    simp [h0, h1]
  have hf₀_sat_F : ∀ v ∈ X, v ∉ P → f₀ none (some (some v)) = w v := by
    have hle_each : ∀ v : V, f₀ none (some (some v)) ≤ if v ∈ X ∧ v ∉ P then w v else 0 :=
      fun v => f₀.le_cap none (some (some v))
    have hsum_eq : ∑ v : V, f₀ none (some (some v)) =
        ∑ v : V, if v ∈ X ∧ v ∉ P then w v else 0 := by
      apply le_antisymm
      · exact Finset.sum_le_sum fun v _ => hle_each v
      · have h2 : ∑ v ∈ X with v ∉ P, w v = ∑ v : V, if v ∈ X ∧ v ∉ P then w v else 0 := by
          rw [Finset.sum_filter, ← Finset.sum_subset (Finset.subset_univ X)]
          · refine Finset.sum_congr rfl fun v hv => by simp [hv]
          · intro v _ hvnot; simp [hvnot]
        rw [← h2]
        have hz : ((∑ v ∈ X with v ∉ P, w v : ℕ) : ℤ) ≤
            ((∑ v : V, f₀ none (some (some v)) : ℕ) : ℤ) := by
          simpa [Nat.cast_sum, ← hf₀_val_eq] using hf₀_ge_sumF
        exact_mod_cast hz
    intro v hvX hvP
    have h := (Finset.sum_eq_sum_iff_of_le (fun u _ => hle_each u)).mp hsum_eq v (Finset.mem_univ v)
    simpa [hvX, hvP] using h
  -- Clean flow-conservation identities for `f₀`.
  have hf₀_cons_X : ∀ a ∈ X,
      ∑ b : V, (if b ∉ X ∧ G.Adj a b then f₀ (some (some a)) (some (some b)) else 0) =
        f₀ none (some (some a)) := by
    intro a haX
    have hc := f₀.conserve (some (some a)) (by simp [N₁]) (by simp [N₁])
    have hin : ∑ z : FlowV V, f₀ z (some (some a)) = f₀ none (some (some a)) := by
      rw [Finset.sum_eq_single none]
      · intro z _ hz
        apply hf₀_zero
        rcases z with _ | _ | u
        · exact absurd rfl hz
        · simp [N₁]
        · simp [N₁, haX]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hout : ∑ z : FlowV V, f₀ (some (some a)) z =
        ∑ b : V, if b ∉ X ∧ G.Adj a b then f₀ (some (some a)) (some (some b)) else 0 := by
      rw [Fintype.sum_option, Fintype.sum_option]
      have h0 : f₀ (some (some a)) none = 0 := hf₀_zero _ _ (by simp [N₁])
      have h1 : f₀ (some (some a)) (some none) = 0 := hf₀_zero _ _ (by simp [N₁, haX])
      rw [h0, h1, zero_add, zero_add]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : b ∉ X ∧ G.Adj a b
      · simp [hb]
      · simp only [hb, ↓reduceIte]
        exact hf₀_zero _ _ (by simp [N₁, haX, hb])
    rw [← hout, ← hc, hin]
  have hf₀_cons_notX : ∀ b ∉ X,
      ∑ a : V, (if a ∈ X ∧ G.Adj a b then f₀ (some (some a)) (some (some b)) else 0) =
        f₀ (some (some b)) (some none) := by
    intro b hbX
    have hc := f₀.conserve (some (some b)) (by simp [N₁]) (by simp [N₁])
    have hout : ∑ z : FlowV V, f₀ (some (some b)) z = f₀ (some (some b)) (some none) := by
      rw [Finset.sum_eq_single (some none)]
      · intro z _ hz
        apply hf₀_zero
        rcases z with _ | _ | v
        · simp [N₁]
        · exact absurd rfl hz
        · simp [N₁, hbX]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hin : ∑ z : FlowV V, f₀ z (some (some b)) =
        ∑ a : V, if a ∈ X ∧ G.Adj a b then f₀ (some (some a)) (some (some b)) else 0 := by
      rw [Fintype.sum_option, Fintype.sum_option]
      have h0 : f₀ none (some (some b)) = 0 := hf₀_zero _ _ (by simp [N₁, hbX])
      have h1 : f₀ (some none) (some (some b)) = 0 := hf₀_zero _ _ (by simp [N₁])
      rw [h0, h1, zero_add, zero_add]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : a ∈ X ∧ G.Adj a b
      · simp [ha]
      · simp only [ha, ↓reduceIte]
        have hcap0 : N₁.cap (some (some a)) (some (some b)) = 0 := by
          simp only [N₁]
          split_ifs with hcond
          · exact absurd ⟨hcond.1, hcond.2.2⟩ ha
          · rfl
        exact hf₀_zero _ _ hcap0
    rw [← hin, hc, hout]
  -- Step 3: Stage-2 residual network `N₂` locking `s ↔ v` (`v ∈ X \ P`) and opening `s → u`
  -- (`u ∈ X ∩ P`).
  let N₂ : Network (FlowV V) :=
    { s := none
      t := some none
      cap := fun a b =>
        match a, b with
        | none, some (some u) => if u ∈ X ∧ u ∈ P then M else 0
        | some (some u), some (some v) =>
            if u ∈ X ∧ v ∉ X ∧ G.Adj u v then M
            else if v ∈ X ∧ u ∉ X ∧ G.Adj v u then f₀ (some (some v)) (some (some u))
            else 0
        | some (some v), some none =>
            if v ∉ X then (if v ∉ P then w v - f₀ (some (some v)) (some none) else M) else 0
        | some none, some (some v) =>
            if v ∉ X then f₀ (some (some v)) (some none) else 0
        | _, _ => 0 }
  have hst₂ : N₂.s ≠ N₂.t := by simp [N₂]
  obtain ⟨f₁, S₁, _, hS₁min, hf₁val⟩ := Network.exists_maxFlow_eq_minCut (N := N₂) hst₂
  have hf₁_zero : ∀ a b, N₂.cap a b = 0 → f₁ a b = 0 := fun a b h =>
    Nat.le_zero.mp (h ▸ f₁.le_cap a b)
  -- Real difference flow `g₁` from `y - f₀` in `N₂`.
  let inY : V → ℝ := fun v =>
    ∑ a : V, if a ∈ X ∧ G.Adj a v then (y s(a, v) : ℝ) else 0
  let g₁ : FlowV V → FlowV V → ℝ := fun a b =>
    match a, b with
    | none, some (some u) => if u ∈ X ∧ u ∈ P then ((p u).toNNReal : ℝ) else 0
    | some (some u), some (some v) =>
        if u ∈ X ∧ v ∉ X ∧ G.Adj u v then
          max ((y s(u, v) : ℝ) - (f₀ (some (some u)) (some (some v)) : ℝ)) 0
        else if v ∈ X ∧ u ∉ X ∧ G.Adj v u then
          max ((f₀ (some (some v)) (some (some u)) : ℝ) - (y s(v, u) : ℝ)) 0
        else 0
    | some (some v), some none =>
        if v ∉ X then max (inY v - (f₀ (some (some v)) (some none) : ℝ)) 0 else 0
    | some none, some (some v) =>
        if v ∉ X then max ((f₀ (some (some v)) (some none) : ℝ) - inY v) 0 else 0
    | _, _ => 0
  have hg₁_nonneg : ∀ a b, 0 ≤ g₁ a b := by
    intro a b
    rcases a with _ | _ | u
    · rcases b with _ | _ | v
      · simp [g₁]
      · simp [g₁]
      · dsimp only [g₁]; split_ifs <;> positivity
    · rcases b with _ | _ | v
      · simp [g₁]
      · simp [g₁]
      · dsimp only [g₁]; by_cases hvX : v ∈ X
        · simp [hvX]
        · rw [ite_eq_left hvX]; exact le_max_right _ _
    · rcases b with _ | _ | v
      · simp [g₁]
      · dsimp only [g₁]; by_cases huX : u ∈ X
        · simp [huX]
        · rw [ite_eq_left huX]; exact le_max_right _ _
      · dsimp only [g₁]
        split_ifs
        · exact le_max_right _ _
        · exact le_max_right _ _
        · exact le_rfl
  have hg₁_cap : ∀ a b, g₁ a b ≤ (N₂.cap a b : ℝ) := by
    intro a b
    rcases a with _ | _ | u
    · rcases b with _ | _ | v
      · simp [g₁, N₂]
      · simp [g₁, N₂]
      · dsimp only [g₁, N₂]
        by_cases h : v ∈ X ∧ v ∈ P
        · rw [ite_eq_left h, ite_eq_left h]
          have h1 : ((p v).toNNReal : ℝ) = (c v : ℝ) := by rw [hc_memP_X v h.1 h.2]
          rw [h1, ← hTight v h.1, NNReal.coe_sum]
          exact hy_inc_le_M v
        · simp [h]
    · rcases b with _ | _ | v
      · simp [g₁, N₂]
      · simp [g₁, N₂]
      · dsimp only [g₁, N₂]
        by_cases hvX : v ∈ X
        · simp [hvX]
        · rw [ite_eq_left hvX, ite_eq_left hvX]
          have hin0 : 0 ≤ inY v := Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
          exact max_le (by linarith) (Nat.cast_nonneg _)
    · rcases b with _ | _ | v
      · simp [g₁, N₂]
      · dsimp only [g₁, N₂]
        by_cases huX : u ∈ X
        · simp [huX]
        · rw [ite_eq_left huX, ite_eq_left huX]
          by_cases huP : u ∈ P
          · rw [ite_eq_right (not_not.mpr huP)]
            have hleM : inY u ≤ (M : ℝ) := by
              dsimp only [inY]; rw [hy_in_notX u huX]; exact hy_inc_le_M u
            exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) (f₀ (some (some u)) (some none))])
              (Nat.cast_nonneg _)
          · rw [ite_eq_left huP]
            have hcap0 : f₀ (some (some u)) (some none) ≤ w u := by
              have := f₀.le_cap (some (some u)) (some none)
              simpa [N₁, huX, huP] using this
            have hsub : ((w u - f₀ (some (some u)) (some none) : ℕ) : ℝ) =
                (w u : ℝ) - (f₀ (some (some u)) (some none) : ℝ) := Nat.cast_sub hcap0
            rw [hsub]
            have hleW : inY u ≤ (w u : ℝ) := hy_in_le_w u huX huP
            exact max_le (by linarith) (by linarith [Nat.cast_le (α := ℝ).mpr hcap0])
      · dsimp only [g₁, N₂]
        by_cases h1 : u ∈ X ∧ v ∉ X ∧ G.Adj u v
        · rw [ite_eq_left h1, ite_eq_left h1]
          exact max_le (by linarith [hy_le_M u v h1.2.2,
            Nat.cast_nonneg (α := ℝ) (f₀ (some (some u)) (some (some v)))]) (Nat.cast_nonneg _)
        · by_cases h2 : v ∈ X ∧ u ∉ X ∧ G.Adj v u
          · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2]
            exact max_le (by linarith [NNReal.coe_nonneg (y s(v, u))]) (Nat.cast_nonneg _)
          · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]
            simp
  have hmax_sub : ∀ x : ℝ, max x 0 - max (-x) 0 = x := fun x => by
    rcases le_total 0 x with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hg₁_cons : ∀ z, z ≠ N₂.s → z ≠ N₂.t → ∑ a : FlowV V, g₁ a z = ∑ b : FlowV V, g₁ z b := by
    intro z hzs hzt
    rcases z with _ | _ | v
    · exact absurd rfl hzs
    · exact absurd rfl hzt
    · -- Prove `(∑ b, g₁ v b) - (∑ a, g₁ a v) = 0`.
      suffices h0 : (∑ b : FlowV V, g₁ (some (some v)) b) -
          (∑ a : FlowV V, g₁ a (some (some v))) = 0 by linarith
      rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_option, Fintype.sum_option]
      simp only [g₁]
      by_cases hvX : v ∈ X
      · -- Vertex `v ∈ X`: net flow to `V \ X` equals `c v - f₀(s, v)`.
        have hpair :
            (∑ w : V, if v ∈ X ∧ w ∉ X ∧ G.Adj v w then
                max ((y s(v, w) : ℝ) - (f₀ (some (some v)) (some (some w)) : ℝ)) 0
              else if w ∈ X ∧ v ∉ X ∧ G.Adj w v then
                max ((f₀ (some (some w)) (some (some v)) : ℝ) - (y s(w, v) : ℝ)) 0 else 0) -
            (∑ w : V, if w ∈ X ∧ v ∉ X ∧ G.Adj w v then
                max ((y s(w, v) : ℝ) - (f₀ (some (some w)) (some (some v)) : ℝ)) 0
              else if v ∈ X ∧ w ∉ X ∧ G.Adj v w then
                max ((f₀ (some (some v)) (some (some w)) : ℝ) - (y s(v, w) : ℝ)) 0 else 0) =
            ∑ w : V, if w ∉ X ∧ G.Adj v w then
              (y s(v, w) : ℝ) - (f₀ (some (some v)) (some (some w)) : ℝ) else 0 := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun w _ => ?_
          by_cases hw : w ∉ X ∧ G.Adj v w
          · have h1 : v ∈ X ∧ w ∉ X ∧ G.Adj v w := ⟨hvX, hw.1, hw.2⟩
            have h2 : ¬(w ∈ X ∧ v ∉ X ∧ G.Adj w v) := fun h => h.2.1 hvX
            rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h1, ite_eq_left hw]
            have := hmax_sub ((y s(v, w) : ℝ) - (f₀ (some (some v)) (some (some w)) : ℝ))
            simpa [neg_sub] using this
          · have h1 : ¬(v ∈ X ∧ w ∉ X ∧ G.Adj v w) := fun h => hw ⟨h.2.1, h.2.2⟩
            have h2 : ¬(w ∈ X ∧ v ∉ X ∧ G.Adj w v) := fun h => h.2.1 hvX
            rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h2, ite_eq_right h1,
              ite_eq_right hw, sub_zero]
        have hdiff_sum :
            ∑ w : V, (if w ∉ X ∧ G.Adj v w then
                (y s(v, w) : ℝ) - (f₀ (some (some v)) (some (some w)) : ℝ) else 0) =
              (c v : ℝ) - (f₀ none (some (some v)) : ℝ) := by
          have hsplit :
              ∑ w : V, (if w ∉ X ∧ G.Adj v w then
                  (y s(v, w) : ℝ) - (f₀ (some (some v)) (some (some w)) : ℝ) else 0) =
              (∑ w : V, if w ∉ X ∧ G.Adj v w then (y s(v, w) : ℝ) else 0) -
              (∑ w : V, if w ∉ X ∧ G.Adj v w then
                (f₀ (some (some v)) (some (some w)) : ℝ) else 0) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun w _ => by split_ifs <;> ring
          rw [hsplit, hy_out_X v hvX]
          have hf0 := congrArg (Nat.cast (R := ℝ)) (hf₀_cons_X v hvX)
          rw [Nat.cast_sum] at hf0
          have hf0' :
              ∑ w : V, (if w ∉ X ∧ G.Adj v w then
                (f₀ (some (some v)) (some (some w)) : ℝ) else 0) =
              (f₀ none (some (some v)) : ℝ) := by
            rw [← hf0]
            refine Finset.sum_congr rfl fun w _ => by split_ifs <;> simp
          rw [hf0']
        have hsrc_diff : (if v ∈ X ∧ v ∈ P then ((p v).toNNReal : ℝ) else 0) =
            (c v : ℝ) - (f₀ none (some (some v)) : ℝ) := by
          by_cases hvP : v ∈ P
          · have hf0_0 : f₀ none (some (some v)) = 0 := hf₀_zero _ _ (by simp [N₁, hvP])
            simp [hvX, hvP, hc_memP_X v hvX hvP, hf0_0]
          · simp [hvX, hvP, hc_notP v hvP, hf₀_sat_F v hvX hvP]
        have hvt1 : (if v ∉ X then max (inY v - (f₀ (some (some v)) (some none) : ℝ)) 0 else 0) =
            0 := by simp [hvX]
        have hvt2 : (if v ∉ X then max ((f₀ (some (some v)) (some none) : ℝ) - inY v) 0 else 0) =
            0 := by simp [hvX]
        rw [hvt1, hvt2]
        linarith
      · -- Vertex `v ∉ X`: net flow to `t` equals `inY v - f₀(v, t)`, cancelling net inflow.
        have ht_diff :
            max (inY v - (f₀ (some (some v)) (some none) : ℝ)) 0 -
            max ((f₀ (some (some v)) (some none) : ℝ) - inY v) 0 =
              inY v - (f₀ (some (some v)) (some none) : ℝ) := by
          simpa [neg_sub] using hmax_sub (inY v - (f₀ (some (some v)) (some none) : ℝ))
        have hpair :
            (∑ w : V, if v ∈ X ∧ w ∉ X ∧ G.Adj v w then
                max ((y s(v, w) : ℝ) - (f₀ (some (some v)) (some (some w)) : ℝ)) 0
              else if w ∈ X ∧ v ∉ X ∧ G.Adj w v then
                max ((f₀ (some (some w)) (some (some v)) : ℝ) - (y s(w, v) : ℝ)) 0 else 0) -
            (∑ w : V, if w ∈ X ∧ v ∉ X ∧ G.Adj w v then
                max ((y s(w, v) : ℝ) - (f₀ (some (some w)) (some (some v)) : ℝ)) 0
              else if v ∈ X ∧ w ∉ X ∧ G.Adj v w then
                max ((f₀ (some (some v)) (some (some w)) : ℝ) - (y s(v, w) : ℝ)) 0 else 0) =
            (f₀ (some (some v)) (some none) : ℝ) - inY v := by
          have h1 :
              (∑ w : V, if v ∈ X ∧ w ∉ X ∧ G.Adj v w then
                  max ((y s(v, w) : ℝ) - (f₀ (some (some v)) (some (some w)) : ℝ)) 0
                else if w ∈ X ∧ v ∉ X ∧ G.Adj w v then
                  max ((f₀ (some (some w)) (some (some v)) : ℝ) - (y s(w, v) : ℝ)) 0 else 0) -
              (∑ w : V, if w ∈ X ∧ v ∉ X ∧ G.Adj w v then
                  max ((y s(w, v) : ℝ) - (f₀ (some (some w)) (some (some v)) : ℝ)) 0
                else if v ∈ X ∧ w ∉ X ∧ G.Adj v w then
                  max ((f₀ (some (some v)) (some (some w)) : ℝ) - (y s(v, w) : ℝ)) 0 else 0) =
              ∑ w : V, if w ∈ X ∧ G.Adj w v then
                (f₀ (some (some w)) (some (some v)) : ℝ) - (y s(w, v) : ℝ) else 0 := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun w _ => ?_
            by_cases hw : w ∈ X ∧ G.Adj w v
            · have h1' : ¬(v ∈ X ∧ w ∉ X ∧ G.Adj v w) := fun h => hvX h.1
              have h2' : w ∈ X ∧ v ∉ X ∧ G.Adj w v := ⟨hw.1, hvX, hw.2⟩
              rw [ite_eq_right h1', ite_eq_left h2', ite_eq_left h2', ite_eq_left hw]
              have := hmax_sub ((f₀ (some (some w)) (some (some v)) : ℝ) - (y s(w, v) : ℝ))
              simpa [neg_sub] using this
            · have h1' : ¬(v ∈ X ∧ w ∉ X ∧ G.Adj v w) := fun h => hvX h.1
              have h2' : ¬(w ∈ X ∧ v ∉ X ∧ G.Adj w v) := fun h => hw ⟨h.1, h.2.2⟩
              rw [ite_eq_right h1', ite_eq_right h2', ite_eq_right h2', ite_eq_right h1',
                ite_eq_right hw, sub_zero]
          rw [h1]
          have hsplit :
              ∑ w : V, (if w ∈ X ∧ G.Adj w v then
                  (f₀ (some (some w)) (some (some v)) : ℝ) - (y s(w, v) : ℝ) else 0) =
              (∑ w : V, if w ∈ X ∧ G.Adj w v then
                (f₀ (some (some w)) (some (some v)) : ℝ) else 0) - inY v := by
            dsimp only [inY]
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun w _ => by split_ifs <;> ring
          rw [hsplit]
          have hf0 := congrArg (Nat.cast (R := ℝ)) (hf₀_cons_notX v hvX)
          rw [Nat.cast_sum] at hf0
          have hf0' :
              ∑ w : V, (if w ∈ X ∧ G.Adj w v then
                (f₀ (some (some w)) (some (some v)) : ℝ) else 0) =
              (f₀ (some (some v)) (some none) : ℝ) := by
            rw [← hf0]
            refine Finset.sum_congr rfl fun w _ => by split_ifs <;> simp
          rw [hf0']
        have hvs : (if v ∈ X ∧ v ∈ P then ((p v).toNNReal : ℝ) else 0) = 0 := by simp [hvX]
        have hvt1 : (if v ∉ X then max (inY v - (f₀ (some (some v)) (some none) : ℝ)) 0 else 0) =
            max (inY v - (f₀ (some (some v)) (some none) : ℝ)) 0 := ite_eq_left hvX
        have hvt2 : (if v ∉ X then max ((f₀ (some (some v)) (some none) : ℝ) - inY v) 0 else 0) =
            max ((f₀ (some (some v)) (some none) : ℝ) - inY v) 0 := ite_eq_left hvX
        rw [hvs, hvt1, hvt2]
        linarith
  have hf₁_ge_rev : (revenue P p : ℝ) ≤ (f₁.value : ℝ) := by
    have hreal := real_flow_le_cutCapacity N₂ g₁ hg₁_nonneg hg₁_cap hg₁_cons hS₁min.1
    have hsrc : (∑ b : FlowV V, g₁ N₂.s b) - (∑ a : FlowV V, g₁ a N₂.s) = (revenue P p : ℝ) := by
      have hin0 : ∑ a : FlowV V, g₁ a none = 0 :=
        Finset.sum_eq_zero fun a _ => by rcases a with _ | _ | u <;> rfl
      rw [show N₂.s = none from rfl, hin0, sub_zero, Fintype.sum_option, Fintype.sum_option]
      simp only [g₁, zero_add]
      rw [revenue_eq_sum, NNReal.coe_sum, ← Finset.sum_subset (Finset.subset_univ P)]
      · refine Finset.sum_congr rfl fun u huP => ?_
        by_cases huX : u ∈ X
        · simp [huX, huP]
        · have htop : p u = ⊤ := by
            by_contra hne
            exact huX (hSell u huP (lt_top_iff_ne_top.mpr hne))
          simp [huX, htop]
      · intro u _ huNotP; simp [huNotP]
    rw [hsrc] at hreal
    have hf1_eq : (f₁.value : ℝ) = (N₂.cutCapacity S₁ : ℝ) := by exact_mod_cast hf₁val
    linarith
  -- Step 4: Combine `f₀` and `f₁` into an integral edge dual `yInt` and integral pricing `p'`.
  let yArc : V → V → ℕ := fun a b =>
    if a ∈ X ∧ b ∉ X ∧ G.Adj a b then
      f₀ (some (some a)) (some (some b)) + f₁ (some (some a)) (some (some b)) -
        f₁ (some (some b)) (some (some a))
    else 0
  have hyArc_int : ∀ a b, a ∈ X → b ∉ X → G.Adj a b →
      (yArc a b : ℤ) =
        (f₀ (some (some a)) (some (some b)) : ℤ) + (f₁ (some (some a)) (some (some b)) : ℤ) -
          (f₁ (some (some b)) (some (some a)) : ℤ) := by
    intro a b haX hbX hadj
    have hback : f₁ (some (some b)) (some (some a)) ≤ f₀ (some (some a)) (some (some b)) := by
      have hcap := f₁.le_cap (some (some b)) (some (some a))
      have h1 : ¬(b ∈ X ∧ a ∉ X ∧ G.Adj b a) := fun h => hbX h.1
      have h2 : a ∈ X ∧ b ∉ X ∧ G.Adj a b := ⟨haX, hbX, hadj⟩
      simpa [N₂, h1, h2] using hcap
    have hcond : a ∈ X ∧ b ∉ X ∧ G.Adj a b := ⟨haX, hbX, hadj⟩
    rw [show yArc a b = f₀ (some (some a)) (some (some b)) + f₁ (some (some a)) (some (some b)) -
        f₁ (some (some b)) (some (some a)) from ite_eq_left hcond]
    omega
  let p' : Pricing V := fun u =>
    if u ∈ X then ((f₁ none (some (some u)) : ℕ) : ℝ≥0∞) else ⊤
  have hp'_int : IsIntPricing P p' := by
    intro u _
    by_cases huX : u ∈ X
    · exact Or.inr ⟨f₁ none (some (some u)), by simp [p', huX]⟩
    · exact Or.inl (by simp [p', huX])
  -- Compute `∑ b, yArc a b` for `a ∈ X` and `∑ a, yArc a b` for `b ∉ X`.
  have hyArc_out_X : ∀ a ∈ X,
      ∑ b : V, yArc a b = if a ∈ P then f₁ none (some (some a)) else w a := by
    intro a haX
    have hc₁ := f₁.conserve (some (some a)) (by simp [N₂]) (by simp [N₂])
    have hc₁_z :
        (∑ z : FlowV V, (f₁ (some (some a)) z : ℤ)) -
        (∑ z : FlowV V, (f₁ z (some (some a)) : ℤ)) = 0 := by
      have : ((∑ z : FlowV V, f₁ z (some (some a)) : ℕ) : ℤ) =
          ((∑ z : FlowV V, f₁ (some (some a)) z : ℕ) : ℤ) := by exact_mod_cast hc₁
      rw [Nat.cast_sum, Nat.cast_sum] at this
      linarith
    have h0_as : f₁ (some (some a)) none = 0 := hf₁_zero _ _ (by simp [N₂])
    have h0_at : f₁ (some (some a)) (some none) = 0 := hf₁_zero _ _ (by simp [N₂, haX])
    have h0_ta : f₁ (some none) (some (some a)) = 0 := hf₁_zero _ _ (by simp [N₂, haX])
    have hsum_f1 :
        ∑ b : V, (if b ∉ X ∧ G.Adj a b then
          (f₁ (some (some a)) (some (some b)) : ℤ) - (f₁ (some (some b)) (some (some a)) : ℤ)
        else 0) = (f₁ none (some (some a)) : ℤ) := by
      rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_option, Fintype.sum_option] at hc₁_z
      simp only [h0_as, h0_at, h0_ta, Nat.cast_zero, zero_add] at hc₁_z
      have hterm :
          (∑ b : V, (f₁ (some (some a)) (some (some b)) : ℤ)) -
          (∑ b : V, (f₁ (some (some b)) (some (some a)) : ℤ)) =
          ∑ b : V, (if b ∉ X ∧ G.Adj a b then
            (f₁ (some (some a)) (some (some b)) : ℤ) - (f₁ (some (some b)) (some (some a)) : ℤ)
          else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hb : b ∉ X ∧ G.Adj a b
        · simp [hb]
        · simp only [hb, ↓reduceIte]
          have h1 : f₁ (some (some a)) (some (some b)) = 0 := by
            apply hf₁_zero
            have ha1 : ¬(a ∈ X ∧ b ∉ X ∧ G.Adj a b) := fun h => hb ⟨h.2.1, h.2.2⟩
            have ha2 : ¬(b ∈ X ∧ a ∉ X ∧ G.Adj b a) := fun h => h.2.1 haX
            simp [N₂, ha1, ha2]
          have h2 : f₁ (some (some b)) (some (some a)) = 0 := by
            apply hf₁_zero
            have hb1 : ¬(b ∈ X ∧ a ∉ X ∧ G.Adj b a) := fun h => h.2.1 haX
            have hb2 : ¬(a ∈ X ∧ b ∉ X ∧ G.Adj a b) := fun h => hb ⟨h.2.1, h.2.2⟩
            simp [N₂, hb1, hb2]
          simp [h1, h2]
      linarith
    have hz : ((∑ b : V, yArc a b : ℕ) : ℤ) =
        ((if a ∈ P then f₁ none (some (some a)) else w a : ℕ) : ℤ) := by
      rw [Nat.cast_sum]
      have hsum_y : ∑ b : V, (yArc a b : ℤ) =
          (∑ b : V, if b ∉ X ∧ G.Adj a b then (f₀ (some (some a)) (some (some b)) : ℤ) else 0) +
          (∑ b : V, if b ∉ X ∧ G.Adj a b then
            (f₁ (some (some a)) (some (some b)) : ℤ) - (f₁ (some (some b)) (some (some a)) : ℤ)
          else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hb : b ∉ X ∧ G.Adj a b
        · rw [ite_eq_left hb, ite_eq_left hb, hyArc_int a b haX hb.1 hb.2]; ring
        · have hna : ¬(a ∈ X ∧ b ∉ X ∧ G.Adj a b) := fun h => hb ⟨h.2.1, h.2.2⟩
          simp [yArc, hb]
      rw [hsum_y, hsum_f1]
      have hf0 := congrArg (Nat.cast (R := ℤ)) (hf₀_cons_X a haX)
      rw [Nat.cast_sum] at hf0
      have hf0' :
          ∑ b : V, (if b ∉ X ∧ G.Adj a b then (f₀ (some (some a)) (some (some b)) : ℤ) else 0) =
            (f₀ none (some (some a)) : ℤ) := by
        rw [← hf0]; refine Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
      rw [hf0']
      by_cases haP : a ∈ P
      · have hf0_0 : f₀ none (some (some a)) = 0 := hf₀_zero _ _ (by simp [N₁, haP])
        simp [haP, hf0_0]
      · have hf1_0 : f₁ none (some (some a)) = 0 := hf₁_zero _ _ (by simp [N₂, haP])
        simp [haP, hf1_0, hf₀_sat_F a haX haP]
    exact_mod_cast hz
  have hyArc_in_notX : ∀ b ∉ X, b ∉ P → ∑ a : V, yArc a b ≤ w b := by
    intro b hbX hbP
    have hc₁ := f₁.conserve (some (some b)) (by simp [N₂]) (by simp [N₂])
    have hc₁_z :
        (∑ z : FlowV V, (f₁ z (some (some b)) : ℤ)) -
        (∑ z : FlowV V, (f₁ (some (some b)) z : ℤ)) = 0 := by
      have : ((∑ z : FlowV V, f₁ z (some (some b)) : ℕ) : ℤ) =
          ((∑ z : FlowV V, f₁ (some (some b)) z : ℕ) : ℤ) := by exact_mod_cast hc₁
      rw [Nat.cast_sum, Nat.cast_sum] at this
      linarith
    have h0_sb : f₁ none (some (some b)) = 0 := hf₁_zero _ _ (by simp [N₂, hbX])
    have h0_bs : f₁ (some (some b)) none = 0 := hf₁_zero _ _ (by simp [N₂])
    have hsum_f1 :
        ∑ a : V, (if a ∈ X ∧ G.Adj a b then
          (f₁ (some (some a)) (some (some b)) : ℤ) - (f₁ (some (some b)) (some (some a)) : ℤ)
        else 0) =
        (f₁ (some (some b)) (some none) : ℤ) - (f₁ (some none) (some (some b)) : ℤ) := by
      rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_option, Fintype.sum_option] at hc₁_z
      simp only [h0_sb, h0_bs, Nat.cast_zero, zero_add] at hc₁_z
      have hterm :
          (∑ a : V, (f₁ (some (some a)) (some (some b)) : ℤ)) -
          (∑ a : V, (f₁ (some (some b)) (some (some a)) : ℤ)) =
          ∑ a : V, (if a ∈ X ∧ G.Adj a b then
            (f₁ (some (some a)) (some (some b)) : ℤ) - (f₁ (some (some b)) (some (some a)) : ℤ)
          else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : a ∈ X ∧ G.Adj a b
        · simp [ha]
        · simp only [ha, ↓reduceIte]
          have h1 : f₁ (some (some a)) (some (some b)) = 0 := by
            apply hf₁_zero
            have ha1 : ¬(a ∈ X ∧ b ∉ X ∧ G.Adj a b) := fun h => ha ⟨h.1, h.2.2⟩
            have ha2 : ¬(b ∈ X ∧ a ∉ X ∧ G.Adj b a) := fun h => hbX h.1
            simp [N₂, ha1, ha2]
          have h2 : f₁ (some (some b)) (some (some a)) = 0 := by
            apply hf₁_zero
            have hb1 : ¬(b ∈ X ∧ a ∉ X ∧ G.Adj b a) := fun h => hbX h.1
            have hb2 : ¬(a ∈ X ∧ b ∉ X ∧ G.Adj a b) := fun h => ha ⟨h.1, h.2.2⟩
            simp [N₂, hb1, hb2]
          simp [h1, h2]
      linarith
    have hz : ((∑ a : V, yArc a b : ℕ) : ℤ) ≤ (w b : ℤ) := by
      rw [Nat.cast_sum]
      have hsum_y : ∑ a : V, (yArc a b : ℤ) =
          (∑ a : V, if a ∈ X ∧ G.Adj a b then (f₀ (some (some a)) (some (some b)) : ℤ) else 0) +
          (∑ a : V, if a ∈ X ∧ G.Adj a b then
            (f₁ (some (some a)) (some (some b)) : ℤ) - (f₁ (some (some b)) (some (some a)) : ℤ)
          else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : a ∈ X ∧ G.Adj a b
        · rw [ite_eq_left ha, ite_eq_left ha, hyArc_int a b ha.1 hbX ha.2]; ring
        · have hna : ¬(a ∈ X ∧ b ∉ X ∧ G.Adj a b) := fun h => ha ⟨h.1, h.2.2⟩
          simp [yArc, ha, hna]
      rw [hsum_y, hsum_f1]
      have hf0 := congrArg (Nat.cast (R := ℤ)) (hf₀_cons_notX b hbX)
      rw [Nat.cast_sum] at hf0
      have hf0' :
          ∑ a : V, (if a ∈ X ∧ G.Adj a b then (f₀ (some (some a)) (some (some b)) : ℤ) else 0) =
            (f₀ (some (some b)) (some none) : ℤ) := by
        rw [← hf0]; refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
      rw [hf0']
      have hcap0 : f₀ (some (some b)) (some none) ≤ w b := by
        have := f₀.le_cap (some (some b)) (some none)
        simpa [N₁, hbX, hbP] using this
      have hcap1 : f₁ (some (some b)) (some none) ≤ w b - f₀ (some (some b)) (some none) := by
        have := f₁.le_cap (some (some b)) (some none)
        simpa [N₂, hbX, hbP] using this
      omega
    exact_mod_cast hz
  -- Verify `IsFeasiblePricing G P w C p'` with witness `X`.
  have hp'_feas : IsFeasiblePricing G P (fun v => (w v : ℝ≥0)) C p' := by
    let cw : V → ℝ≥0∞ := combinedWeight P (fun v => (w v : ℝ≥0)) p'
    have hcw_X : ∀ a ∈ X, cw a = ((∑ b : V, yArc a b : ℕ) : ℝ≥0∞) := by
      intro a haX
      rw [hyArc_out_X a haX]
      by_cases haP : a ∈ P
      · simp [cw, p', haX, haP]
      · simp [cw, haP]
    have hX_wt : vcWeight cw X = ((∑ a ∈ X, ∑ b : V, yArc a b : ℕ) : ℝ≥0∞) := by
      rw [vcWeight_eq_sum, Nat.cast_sum]
      exact Finset.sum_congr rfl fun a haX => hcw_X a haX
    have hMin' : IsMinVertexCover G cw X := by
      refine ⟨hMin.isCover, fun Y hY => ?_⟩
      by_cases hYtop : ∃ v ∈ Y, cw v = ⊤
      · obtain ⟨v, hvY, hvtop⟩ := hYtop
        have htop : vcWeight cw Y = ⊤ := by
          rw [vcWeight_eq_sum, ← Finset.add_sum_erase _ _ hvY, hvtop, top_add]
        rw [htop]; exact le_top
      · push Not at hYtop
        have hY_wt_le : ∀ v ∈ Y,
            ((if v ∈ X then ∑ b : V, yArc v b else ∑ a : V, yArc a v : ℕ) : ℝ≥0∞) ≤ cw v := by
          intro v hvY
          by_cases hvX : v ∈ X
          · simp only [hvX, ↓reduceIte, hcw_X v hvX, le_rfl]
          · simp only [hvX, ↓reduceIte]
            have hvNotP : v ∉ P := by
              intro hvP
              have : cw v = ⊤ := by simp [cw, combinedWeight_of_mem hvP, p', hvX]
              exact hYtop v hvY this
            rw [show cw v = ((w v : ℕ) : ℝ≥0∞) by simp [cw, combinedWeight_of_notMem hvNotP]]
            exact_mod_cast hyArc_in_notX v hvX hvNotP
        -- Every positive `yArc a b` has `a ∈ X, b ∉ X, G.Adj a b`, so `a ∈ Y ∨ b ∈ Y`.
        have hdouble :
            ∑ a ∈ X, ∑ b : V, yArc a b ≤
              ∑ v ∈ Y, (if v ∈ X then ∑ b : V, yArc v b else ∑ a : V, yArc a v) := by
          have hYX : ∑ v ∈ Y, (if v ∈ X then ∑ b : V, yArc v b else ∑ a : V, yArc a v) =
              (∑ a ∈ Y ∩ X, ∑ b : V, yArc a b) + (∑ b ∈ Y \ X, ∑ a : V, yArc a b) := by
            rw [← Finset.sum_filter_add_sum_filter_not Y (· ∈ X)]
            congr 1
            · rw [show Y.filter (· ∈ X) = Y ∩ X by ext x; simp [and_comm]]
              refine Finset.sum_congr rfl fun v hv => by simp [(Finset.mem_inter.mp hv).2]
            · rw [show Y.filter (· ∉ X) = Y \ X by ext x; simp [Finset.mem_sdiff]]
              refine Finset.sum_congr rfl fun v hv => by simp [(Finset.mem_sdiff.mp hv).2]
          rw [hYX]
          have hsplitX : ∑ a ∈ X, ∑ b : V, yArc a b =
              (∑ a ∈ Y ∩ X, ∑ b : V, yArc a b) + (∑ a ∈ X \ Y, ∑ b : V, yArc a b) := by
            have hdisj : Disjoint (Y ∩ X) (X \ Y) := by
              rw [Finset.disjoint_left]; intro x hx1 hx2
              exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).1
            have hunion : (Y ∩ X) ∪ (X \ Y) = X := by
              ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
            rw [← Finset.sum_union hdisj, hunion]
          rw [hsplitX]
          refine Nat.add_le_add_left ?_ _
          calc
            ∑ a ∈ X \ Y, ∑ b : V, yArc a b
                = ∑ a ∈ X \ Y, ∑ b ∈ Y \ X, yArc a b := by
                  refine Finset.sum_congr rfl fun a ha => ?_
                  rw [← Finset.sum_subset (Finset.subset_univ (Y \ X))]
                  intro b _ hbnot
                  by_cases hcond : a ∈ X ∧ b ∉ X ∧ G.Adj a b
                  · exfalso
                    have haNotY : a ∉ Y := (Finset.mem_sdiff.mp ha).2
                    rcases hY hcond.2.2 with haY | hbY
                    · exact haNotY haY
                    · exact hbnot (Finset.mem_sdiff.mpr ⟨hbY, hcond.2.1⟩)
                  · simp [yArc, hcond]
            _ = ∑ b ∈ Y \ X, ∑ a ∈ X \ Y, yArc a b := Finset.sum_comm
            _ ≤ ∑ b ∈ Y \ X, ∑ a : V, yArc a b :=
                Finset.sum_le_sum fun b _ => Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        rw [hX_wt, vcWeight_eq_sum]
        calc
          ((∑ a ∈ X, ∑ b : V, yArc a b : ℕ) : ℝ≥0∞)
              ≤ ((∑ v ∈ Y, (if v ∈ X then ∑ b : V, yArc v b else ∑ a : V, yArc a v) : ℕ) :
                  ℝ≥0∞) := by exact_mod_cast hdouble
          _ = ∑ v ∈ Y, ((if v ∈ X then ∑ b : V, yArc v b else ∑ a : V, yArc a v : ℕ) : ℝ≥0∞) :=
                Nat.cast_sum _ _
          _ ≤ ∑ v ∈ Y, cw v := Finset.sum_le_sum fun v hv => hY_wt_le v hv
    refine isFeasiblePricing_of_witness (X := X) hMin' ?_ ?_ hSat
    · rw [hX_wt]; exact ENNReal.natCast_lt_top _
    · intro u _ hlt
      by_contra huNotX
      simp [p', huNotX] at hlt
  -- Verify `revenue P p ≤ revenue P p'`.
  have hrev_eq : ((revenue P p' : ℝ≥0) : ℝ) = (f₁.value : ℝ) := by
    have hf1_val_eq : f₁.value = ∑ u : V, (f₁ none (some (some u)) : ℤ) := by
      rw [Network.Flow.value, Network.Flow.netOut]
      have hin0 : ∑ a : FlowV V, (f₁ a none : ℤ) = 0 := Finset.sum_eq_zero fun a _ => by
        have h0 : f₁ a none = 0 := hf₁_zero _ _ (by rcases a with _ | _ | u <;> simp [N₂])
        simp [h0]
      change (∑ b : FlowV V, (f₁ none b : ℤ)) - (∑ a : FlowV V, (f₁ a none : ℤ)) = _
      rw [hin0, sub_zero, Fintype.sum_option, Fintype.sum_option]
      have h0 : f₁ none none = 0 := hf₁_zero _ _ (by simp [N₂])
      have h1 : f₁ none (some none) = 0 := hf₁_zero _ _ (by simp [N₂])
      simp [h0, h1]
    have hrev_nat : revenue P p' = ((∑ u : V, f₁ none (some (some u)) : ℕ) : ℝ≥0) := by
      rw [revenue_eq_sum, Nat.cast_sum, ← Finset.sum_subset (Finset.subset_univ P)]
      · refine Finset.sum_congr rfl fun u huP => ?_
        by_cases huX : u ∈ X
        · simp [p', huX]
        · have h0 : f₁ none (some (some u)) = 0 := hf₁_zero _ _ (by simp [N₂, huX])
          simp [p', huX, h0]
      · intro u _ huNotP
        have h0 : f₁ none (some (some u)) = 0 := hf₁_zero _ _ (by simp [N₂, huNotP])
        simp [h0]
    rw [hrev_nat, hf1_val_eq]
    push_cast
    rfl
  have hrev_le : revenue P p ≤ revenue P p' := by
    rw [← NNReal.coe_le_coe, hrev_eq]
    exact hf₁_ge_rev
  exact ⟨p', hp'_int, hp'_feas, hrev_le⟩

/-- **Lemma `lem:int-prices`** (Section 2.3, lines 578–580 of `arXiv:2607.16078`, generalized to
arbitrary commitments `C`): on any finite bipartite graph `G` with integer fixed-price weights
`w : V → ℕ`, whenever `optRev G P w C` is neither `⊥` (infeasible) nor `⊤` (unbounded), there
exists an optimal feasible pricing `p*` whose finite prices are all natural numbers. -/
theorem exists_int_opt_pricing {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} (hBip : G.IsBipartite) (P : Finset V) (w : V → ℕ) (C : Commitment V)
    (hneBot : optRev G P (fun v => (w v : ℝ≥0)) C ≠ ⊥)
    (hneTop : optRev G P (fun v => (w v : ℝ≥0)) C ≠ WithBot.some (⊤ : ℝ≥0∞)) :
    ∃ p : Pricing V,
      IsIntPricing P p ∧
      IsFeasiblePricing G P (fun v => (w v : ℝ≥0)) C p ∧
      optRev G P (fun v => (w v : ℝ≥0)) C = WithBot.some (revenue P p : ℝ≥0∞) := by
  have hEx : ∃ p₀ : Pricing V, IsFeasiblePricing G P (fun v => (w v : ℝ≥0)) C p₀ := by
    by_contra hnot
    exact hneBot (optRev_eq_bot_iff.mpr hnot)
  -- Extract a finite upper bound `B : ℕ` on all feasible revenues.
  cases hopt : optRev G P (fun v => (w v : ℝ≥0)) C with
  | bot => exact absurd hopt hneBot
  | coe r =>
    have hrTop : r ≠ ⊤ := fun h => hneTop (by rw [hopt, h])
    let B : ℕ := Nat.ceil (r.toNNReal : ℝ)
    let S : Set ℕ :=
      {n : ℕ | ∃ p : Pricing V, IsIntPricing P p ∧
        IsFeasiblePricing G P (fun v => (w v : ℝ≥0)) C p ∧ revenue P p = (n : ℝ≥0)}
    have hSne : S.Nonempty := by
      obtain ⟨p₀, hp₀⟩ := hEx
      obtain ⟨p₁, hp₁_int, hp₁_feas, _⟩ := exists_int_feasible_pricing_ge hBip P w C hp₀
      obtain ⟨n₁, hn₁⟩ := exists_nat_revenue_of_isIntPricing hp₁_int
      exact ⟨n₁, p₁, hp₁_int, hp₁_feas, hn₁⟩
    have hSbdd : BddAbove S := by
      refine ⟨B, ?_⟩
      rintro n ⟨p, _, hp_feas, hrev⟩
      have hle := le_optRev_of_isFeasible hp_feas
      rw [hopt, WithBot.coe_le_coe, ← ENNReal.coe_toNNReal hrTop, ENNReal.coe_le_coe, hrev] at hle
      have hreal : (n : ℝ) ≤ (r.toNNReal : ℝ) := by exact_mod_cast hle
      exact Nat.cast_le.mp (hreal.trans (Nat.le_ceil _))
    have hmax_mem : sSup S ∈ S := Nat.sSup_mem hSne hSbdd
    obtain ⟨pOpt, hpOpt_int, hpOpt_feas, hpOpt_rev⟩ := hmax_mem
    refine ⟨pOpt, hpOpt_int, hpOpt_feas, ?_⟩
    rw [← hopt]
    apply le_antisymm
    · rw [optRev_le_iff]
      intro q hq
      obtain ⟨q', hq'_int, hq'_feas, hle⟩ := exists_int_feasible_pricing_ge hBip P w C hq
      obtain ⟨m, hm⟩ := exists_nat_revenue_of_isIntPricing hq'_int
      have hm_le : m ≤ sSup S := le_csSup hSbdd ⟨q', hq'_int, hq'_feas, hm⟩
      have hrev_le : revenue P q ≤ revenue P pOpt := by
        calc
          revenue P q ≤ revenue P q' := hle
          _ = (m : ℝ≥0) := hm
          _ ≤ ((sSup S : ℕ) : ℝ≥0) := Nat.cast_le.mpr hm_le
          _ = revenue P pOpt := hpOpt_rev.symm
      exact WithBot.coe_le_coe.mpr (ENNReal.coe_le_coe.mpr hrev_le)
    · exact le_optRev_of_isFeasible hpOpt_feas

/-- Corollary of Lemma `lem:int-prices` for empty commitments when `P` is an independent set
(verbatim setting of `lem:int-prices` without commitments): there exists an optimal integer
pricing attaining `optRev`. -/
theorem exists_int_opt_pricing_of_isIndepSet {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} (hBip : G.IsBipartite) (P : Finset V) (w : V → ℕ)
    (hInd : G.IsIndepSet (P : Set V)) :
    ∃ p : Pricing V,
      IsIntPricing P p ∧
      IsFeasiblePricing G P (fun v => (w v : ℝ≥0)) Commitment.empty p ∧
      optRev G P (fun v => (w v : ℝ≥0)) Commitment.empty = WithBot.some (revenue P p : ℝ≥0∞) := by
  have := Fintype.ofFinite V
  have hfeas0 := isFeasiblePricing_zero_of_isIndepSet (G := G) (P := P)
    (w := fun v => (w v : ℝ≥0)) (C := Commitment.empty) hInd
    (by simp) (by simp)
  have hneBot : optRev G P (fun v => (w v : ℝ≥0)) Commitment.empty ≠ ⊥ := by
    rw [ne_eq, optRev_eq_bot_iff]; push Not; exact ⟨_, hfeas0⟩
  have hneTop : optRev G P (fun v => (w v : ℝ≥0)) Commitment.empty ≠ WithBot.some (⊤ : ℝ≥0∞) := by
    intro htop
    have hle := optRev_le_sum_fixed_of_isIndepSet (w := fun v => (w v : ℝ≥0))
      (C := Commitment.empty) hInd
    rw [htop, WithBot.coe_le_coe] at hle
    exact (ENNReal.coe_lt_top).not_ge hle
  exact exists_int_opt_pricing hBip P w Commitment.empty hneBot hneTop

/-- **Integer weight-splitting corollary** (Section 2.3, line 576, and Section 5 of
`arXiv:2607.16078`): when `G` is bipartite with integer weights `w : V → ℕ` and splits at a
committed fixed-price vertex `u ∉ P`, the supremum in Corollary `col-split-fix` may be taken
over natural-number weight splits `xs : ι → ℕ` summing to `w u`. -/
theorem optRev_split_at_fixed_price_cut_nat {V ι : Type*} [Finite V] [DecidableEq V] [Fintype ι]
    {G : SimpleGraph V} {u : V} {parts : ι → Finset V} (hBip : G.IsBipartite)
    (hS : IsSplitAt G u parts) (P : Finset V) (w : V → ℕ) (C : Commitment V)
    (huF : u ∉ P) (hCu : C.HasAt u) :
    optRev G P (fun v => (w v : ℝ≥0)) C =
      ⨆ (xs : ι → ℕ) (_ : ∑ i : ι, xs i = w u),
        ∑ i : ι, optRev (inducedSubgraph G (parts i)) (restrictFinset (parts i) P)
          (fun x => ((if x.1 = u then xs i else w x.1 : ℕ) : ℝ≥0)) (C.restrictSub (parts i)) := by
  classical
  apply le_antisymm
  · rw [optRev_le_iff]
    intro p hp
    obtain ⟨p', hp'_int, hp'_feas, hrev_le⟩ := exists_int_feasible_pricing_ge hBip P w C hp
    obtain ⟨ws, ps, hwsSum, _, _, hFeas_i, hrev⟩ :=
      stackelbergSplitting_split_nat hBip hS P w C hCu hp'_int hp'_feas
    let xs : ι → ℕ := fun i => ws i ⟨u, hS.mem_parts i⟩
    have hxs : ∑ i : ι, xs i = w u := by
      simpa [xs, sumOnParts_at_cut hS] using hwsSum u huF
    refine le_iSup₂_of_le xs hxs ?_
    have hFeas_x : ∀ i, IsFeasiblePricing (inducedSubgraph G (parts i))
        (restrictFinset (parts i) P) (fun x => ((if x.1 = u then xs i else w x.1 : ℕ) : ℝ≥0))
        (C.restrictSub (parts i)) (ps i) := by
      intro i
      refine (isFeasiblePricing_congr (fun x hxP => ?_) (fun _ _ => rfl)).mp (hFeas_i i)
      have hxP' : x.1 ∉ P := fun h => hxP (mem_restrictFinset.mpr h)
      by_cases hxu : x.1 = u
      · simp only [hxu, ↓reduceIte, xs]
        exact congrArg (fun z => (ws i z : ℝ≥0)) (Subtype.ext hxu)
      · simp only [hxu, ↓reduceIte]
        have h1 := hwsSum x.1 hxP'
        rw [sumOnParts_of_ne_cut hS ws x.2 hxu] at h1
        exact_mod_cast h1
    calc
      ((revenue P p : ℝ≥0∞) : WithBot ℝ≥0∞)
          ≤ ((revenue P p' : ℝ≥0∞) : WithBot ℝ≥0∞) :=
            WithBot.coe_le_coe.mpr (ENNReal.coe_le_coe.mpr hrev_le)
      _ = WithBot.some (∑ i : ι, (revenue (restrictFinset (parts i) P) (ps i) : ℝ≥0∞)) := by
            rw [hrev]; push_cast; rfl
      _ = ∑ i : ι, ((revenue (restrictFinset (parts i) P) (ps i) : ℝ≥0∞) : WithBot ℝ≥0∞) :=
            WithBot.coe_sum _ _
      _ ≤ ∑ i : ι, optRev (inducedSubgraph G (parts i)) (restrictFinset (parts i) P)
            (fun x => ((if x.1 = u then xs i else w x.1 : ℕ) : ℝ≥0))
            (C.restrictSub (parts i)) :=
            Finset.sum_le_sum fun i _ => le_optRev_of_isFeasible (hFeas_x i)
  · rw [optRev_split_at_fixed_price_cut hBip hS P (fun v => (w v : ℝ≥0)) C huF hCu]
    refine iSup₂_le fun xs hxs => ?_
    refine le_iSup₂_of_le (fun i => (xs i : ℝ≥0))
      (by simpa [Nat.cast_sum] using congrArg (Nat.cast (R := ℝ≥0)) hxs) (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    funext x
    split_ifs <;> rfl

end MainIntegrality

end Papers.arxiv_2607_16078
