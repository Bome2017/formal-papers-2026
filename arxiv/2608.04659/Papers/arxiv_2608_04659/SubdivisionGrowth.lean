module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Munaro, "Subdivided expanders and
   counterexamples to the Tree Product Conjecture", arXiv:2608.04659 (v1),
   https://arxiv.org/abs/2608.04659. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04659.Defs
public import PaperLib.Combinatorics.ExpanderRouting.CubicExpanders
public import PaperLib.Combinatorics.ExpanderRouting.SubdivisionSeparator
public import PaperLib.Combinatorics.SimpleGraph.PolynomialGrowth

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial Growth and Large Separators for Subdivided Cubic Expanders

Formalizes §3 of `arXiv:2608.04659v1`:
- `small_ball` (Lemma `small-ball`, `arxiv_v1.tex:336`): small-radius ball growth
  `|B_{G'}(x, r)| ≤ 7r` for `1 ≤ r < k / 2` in a `k`-subdivision of a subcubic graph.
- `ball_estimate` (Lemma `ball-estimate`, `arxiv_v1.tex:350`): large-radius ball estimate
  `|B_{G'}(x, r)| ≤ 18 k min{n, 2^(⌈r / k⌉ + 1)}` for cubic `G` and `r : ℕ` via the cubic Moore
  bound.
- `expo_poly_comp` (Lemma `expo-poly-comp`, `arxiv_v1.tex:386`): convexity comparison
  `min{n, 2^q} ≤ q^d (n / (log_2 n)^d)` for `d > 1`, `n ≥ N_1(d)`, `q ≥ 1`.
- `poly_growth` (Lemma `poly-growth`, `arxiv_v1.tex:413`): degree-`d` polynomial growth for
  `subdivLength d n`-subdivisions of cubic graphs.
- `expander_subdiv_order` (Lemma `expander-subdiv-order`, `arxiv_v1.tex:435`): two-sided
  asymptotic relation `n = Θ(n_s^(1 - 1/d) log_2 n_s)`.
- `large_sep_poly_growth` (Theorem `large-sep-poly-growth`, `arxiv_v1.tex:491`): infinite family of
  degree-`d` polynomial-growth subdivisions of cubic `(3 / 20)`-expanders requiring
  `(2 / 3)`-balanced separators of size `Ω(n^(1 - 1/d) log_2 n)`.
-/

public section

namespace Papers.arxiv_2608_04659

open Finset
open scoped BigOperators

section MooreAndSubcubicHelpers

private lemma edist_le_length_of_mem_support {V : Type*} {G : SimpleGraph V} {a b x : V}
    (p : G.Walk a b) (hx : x ∈ p.support) : G.edist a x ≤ p.length := by
  induction p with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    simp [hx]
  | @cons a c b hadj q ih =>
    rcases List.mem_cons.mp hx with rfl | hxq
    · simp
    · calc
        G.edist a x ≤ G.edist a c + G.edist c x := G.edist_triangle
        _ ≤ 1 + q.length := add_le_add (SimpleGraph.edist_eq_one_iff_adj.mpr hadj).le (ih hxq)
        _ = (SimpleGraph.Walk.cons hadj q).length := by
            rw [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, add_comm]

private lemma card_incidentEdges_le_sum_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    #(Finset.univ.filter fun e : G.edgeFinset ↦
        G.subdivideSrc e ∈ U ∨ G.subdivideDst e ∈ U) ≤ ∑ u ∈ U, G.degree u := by
  classical
  let EU := Finset.univ.filter fun e : G.edgeFinset ↦
    G.subdivideSrc e ∈ U ∨ G.subdivideDst e ∈ U
  let pick : {e : G.edgeFinset // e ∈ EU} →
      Σ u : {v : V // v ∈ U}, {w : V // G.Adj u.1 w} := fun ⟨e, he⟩ ↦
    if hs : G.subdivideSrc e ∈ U then
      ⟨⟨G.subdivideSrc e, hs⟩, ⟨G.subdivideDst e, G.subdivideSrc_adj_subdivideDst e⟩⟩
    else
      have hd : G.subdivideDst e ∈ U := ((Finset.mem_filter.mp he).2).resolve_left hs
      ⟨⟨G.subdivideDst e, hd⟩, ⟨G.subdivideSrc e, (G.subdivideSrc_adj_subdivideDst e).symm⟩⟩
  have hinj : Function.Injective pick := by
    rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hpeq
    let pairSym : (Σ u : {v : V // v ∈ U}, {w : V // G.Adj u.1 w}) → Sym2 V :=
      fun p ↦ s(p.1.1, p.2.1)
    have hmk : ∀ e (he : e ∈ EU), pairSym (pick ⟨e, he⟩) = e.1 := fun e he ↦ by
      dsimp only [pick]
      by_cases hs : G.subdivideSrc e ∈ U
      · rw [dite_eq_left hs]
        exact G.s_subdivideSrc_subdivideDst e
      · rw [dite_eq_right hs]
        dsimp only [pairSym]
        rw [Sym2.eq_swap]
        exact G.s_subdivideSrc_subdivideDst e
    have hs_eq : pairSym (pick ⟨e₁, he₁⟩) = pairSym (pick ⟨e₂, he₂⟩) := congrArg pairSym hpeq
    exact Subtype.ext (Subtype.ext ((hmk e₁ he₁).symm.trans (hs_eq.trans (hmk e₂ he₂))))
  have hcard : Fintype.card {e : G.edgeFinset // e ∈ EU} ≤
      Fintype.card (Σ u : {v : V // v ∈ U}, {w : V // G.Adj u.1 w}) :=
    Fintype.card_le_of_injective pick hinj
  rw [Fintype.card_coe, Fintype.card_sigma] at hcard
  have hdeg : (∑ u : {v : V // v ∈ U}, Fintype.card {w : V // G.Adj u.1 w}) =
      ∑ u ∈ U, G.degree u := by
    have hterm : ∀ u : {v : V // v ∈ U}, Fintype.card {w : V // G.Adj u.1 w} = G.degree u.1 :=
      fun u ↦ by
        have h1 := G.card_neighborSet_eq_degree (v := u.1)
        have heqv : {w : V // G.Adj u.1 w} ≃ G.neighborSet u.1 :=
          Equiv.subtypeEquivRight fun w ↦ (G.mem_neighborSet (v := u.1) (w := w)).symm
        exact (Fintype.card_congr heqv).trans h1
    simp_rw [hterm]
    exact Finset.sum_coe_sort U (fun v ↦ G.degree v)
  exact hdeg ▸ hcard

private lemma card_closedBallSet_lt_three_mul_two_pow {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hsub : IsSubcubic G) (z : V) (q : ℕ) :
    (G.closedBallSet z q).ncard < 3 * 2 ^ q := by
  classical
  let B : ℕ → Finset V := fun t ↦ Finset.univ.filter fun u ↦ G.edist z u ≤ (t : ℕ∞)
  let S : ℕ → Finset V := fun t ↦ B t \ B (t - 1)
  have hB0 : # (B 0) = 1 := by
    have hEq : B 0 = {z} := by
      ext u
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_zero,
        nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff, Finset.mem_singleton]
      exact eq_comm
    rw [hEq, Finset.card_singleton]
  have hS1 : # (S 1) ≤ 3 := by
    have hsub1 : S 1 ⊆ G.neighborFinset z := fun u hu ↦ by
      dsimp only [S, B] at hu
      rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hu
      have hle1 : G.edist z u ≤ 1 := by simpa using hu.1.2
      have hne0 : G.edist z u ≠ 0 := fun h0 ↦ hu.2 ⟨Finset.mem_univ _, by simp [h0]⟩
      have hed1 : G.edist z u = 1 := by
        cases h : G.edist z u with
        | top => simp [h] at hle1
        | coe n =>
          rw [h] at hle1 hne0
          have hn1 : n ≤ 1 := Nat.cast_le.mp hle1
          have hn0 : n ≠ 0 := fun hz ↦ hne0 (by simp [hz])
          have : n = 1 := by omega
          simp [this]
      rw [SimpleGraph.mem_neighborFinset]
      exact SimpleGraph.edist_eq_one_iff_adj.mp hed1
    exact (Finset.card_le_card hsub1).trans (by rw [G.card_neighborFinset_eq_degree]; exact hsub z)
  have hS_step : ∀ t : ℕ, 1 ≤ t → #(S (t + 1)) ≤ 2 * #(S t) := fun t ht ↦ by
    have hpart : S (t + 1) ⊆ (S t).biUnion fun u ↦ G.neighborFinset u ∩ S (t + 1) := by
      intro w hw
      rw [Finset.mem_sdiff] at hw
      have hw_le : G.edist z w ≤ ((t + 1 : ℕ) : ℕ∞) := (Finset.mem_filter.mp hw.1).2
      have hw_gt : ¬ G.edist z w ≤ (t : ℕ∞) := fun h ↦
        hw.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hreach : G.Reachable z w :=
        SimpleGraph.reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hw_le)
      obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_edist
      have hplen : p.length = t + 1 := by
        have hp_le : p.length ≤ t + 1 := by
          rw [← Nat.cast_le (α := ℕ∞), hp]
          exact hw_le
        have hp_gt : t < p.length := by
          by_contra hle
          push Not at hle
          apply hw_gt
          rw [← hp]
          exact Nat.cast_le.mpr hle
        omega
      cases hrev : p.reverse with
      | nil =>
        have hl := SimpleGraph.Walk.length_reverse p
        rw [hrev, SimpleGraph.Walk.length_nil] at hl
        omega
      | @cons _ u _ hadj q =>
        have hqlen : q.length = t := by
          have hl := SimpleGraph.Walk.length_reverse p
          rw [hrev, SimpleGraph.Walk.length_cons] at hl
          omega
        have hu_le : G.edist z u ≤ (t : ℕ∞) := by
          rw [SimpleGraph.edist_comm, ← hqlen]
          exact q.edist_le
        have hu_gt : ¬ G.edist z u ≤ ((t - 1 : ℕ) : ℕ∞) := by
          intro hu_prev
          apply hw_gt
          calc
            G.edist z w ≤ G.edist z u + G.edist u w := G.edist_triangle
            _ ≤ ((t - 1 : ℕ) : ℕ∞) + 1 :=
                add_le_add hu_prev (SimpleGraph.edist_eq_one_iff_adj.mpr hadj.symm).le
            _ = (t : ℕ∞) := by
                exact_mod_cast (show (t - 1) + 1 = t by omega)
        refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_le⟩,
            fun hmem ↦ hu_gt (Finset.mem_filter.mp hmem).2⟩,
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u w).mpr hadj.symm,
            Finset.mem_sdiff.mpr ⟨hw.1, hw.2⟩⟩⟩
    have hdeg_out : ∀ u ∈ S t, #(G.neighborFinset u ∩ S (t + 1)) ≤ 2 := fun u hu ↦ by
      rw [Finset.mem_sdiff] at hu
      have hu_le : G.edist z u ≤ (t : ℕ∞) := (Finset.mem_filter.mp hu.1).2
      have hu_gt : ¬ G.edist z u ≤ ((t - 1 : ℕ) : ℕ∞) := fun h ↦
        hu.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hreach : G.Reachable z u :=
        SimpleGraph.reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hu_le)
      obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_edist
      have hplen : p.length = t := by
        have hp_le : p.length ≤ t := by
          rw [← Nat.cast_le (α := ℕ∞), hp]
          exact hu_le
        have hp_gt : t - 1 < p.length := by
          by_contra hle
          push Not at hle
          apply hu_gt
          rw [← hp]
          exact Nat.cast_le.mpr hle
        omega
      cases hrev : p.reverse with
      | nil =>
        have hl := SimpleGraph.Walk.length_reverse p
        rw [hrev, SimpleGraph.Walk.length_nil] at hl
        omega
      | @cons _ u' _ hadj q =>
        have hqlen : q.length = t - 1 := by
          have hl := SimpleGraph.Walk.length_reverse p
          rw [hrev, SimpleGraph.Walk.length_cons] at hl
          omega
        have hu'_le : G.edist z u' ≤ ((t - 1 : ℕ) : ℕ∞) := by
          rw [SimpleGraph.edist_comm, ← hqlen]
          exact q.edist_le
        have hu'_not_S : u' ∉ S (t + 1) := fun hmem ↦ by
          have hu'_le_t : G.edist z u' ≤ (t : ℕ∞) :=
            hu'_le.trans (Nat.cast_le.mpr (by omega))
          exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'_le_t⟩)
        have hsub_erase : G.neighborFinset u ∩ S (t + 1) ⊆ (G.neighborFinset u).erase u' := by
          intro w hw
          rw [Finset.mem_inter] at hw
          exact Finset.mem_erase.mpr ⟨fun heq ↦ hu'_not_S (heq ▸ hw.2), hw.1⟩
        have hu'_mem : u' ∈ G.neighborFinset u := (G.mem_neighborFinset u u').mpr hadj
        have hle_deg := (Finset.card_le_card hsub_erase).trans
          (by rw [Finset.card_erase_of_mem hu'_mem, G.card_neighborFinset_eq_degree])
        have hdeg3 := hsub u
        omega
    calc
      #(S (t + 1)) ≤ #((S t).biUnion fun u ↦ G.neighborFinset u ∩ S (t + 1)) :=
          Finset.card_le_card hpart
      _ ≤ ∑ u ∈ S t, #(G.neighborFinset u ∩ S (t + 1)) := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ S t, 2 := Finset.sum_le_sum hdeg_out
      _ = 2 * #(S t) := by simp [mul_comm]
  have hbounds : ∀ t : ℕ, #(B t) ≤ 3 * 2 ^ t - 2 ∧ (1 ≤ t → #(S t) ≤ 3 * 2 ^ (t - 1)) := by
    intro t
    induction t with
    | zero =>
      refine ⟨by omega, fun h ↦ by omega⟩
    | succ t ih =>
      rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | ht_pos
      · refine ⟨?_, fun _ ↦ by simpa using hS1⟩
        have hB1 : B 1 ⊆ B 0 ∪ S 1 := fun u hu ↦ by
          by_cases hu0 : u ∈ B 0
          · exact Finset.mem_union_left _ hu0
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hu, hu0⟩)
        have hc : #(B 1) ≤ #(B 0) + #(S 1) :=
          (Finset.card_le_card hB1).trans (Finset.card_union_le _ _)
        change #(B 1) ≤ 3 * 2 ^ 1 - 2
        omega
      · have ht1 : 1 ≤ t := ht_pos
        have hSt1 : #(S (t + 1)) ≤ 3 * 2 ^ t := by
          have hstep := hS_step t ht1
          have ihS := ih.2 ht1
          calc
            #(S (t + 1)) ≤ 2 * #(S t) := hstep
            _ ≤ 2 * (3 * 2 ^ (t - 1)) := Nat.mul_le_mul_left 2 ihS
            _ = 3 * (2 ^ (t - 1) * 2) := by ring
            _ = 3 * 2 ^ t := by rw [← pow_succ, show t - 1 + 1 = t by omega]
        have hBt1 : #(B (t + 1)) ≤ 3 * 2 ^ (t + 1) - 2 := by
          have hsubB : B (t + 1) ⊆ B t ∪ S (t + 1) := fun u hu ↦ by
            by_cases hut : u ∈ B t
            · exact Finset.mem_union_left _ hut
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hu, hut⟩)
          have hc : #(B (t + 1)) ≤ #(B t) + #(S (t + 1)) :=
            (Finset.card_le_card hsubB).trans (Finset.card_union_le _ _)
          have ihB := ih.1
          have hpow_ge : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by decide)
          have hpow_succ : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ']
          omega
        exact ⟨hBt1, fun _ ↦ hSt1⟩
  have hB_coe : (B q : Set V) = G.closedBallSet z q := by
    ext u
    simp [B, SimpleGraph.mem_closedBallSet]
  have hnc : (G.closedBallSet z q).ncard = #(B q) := by
    rw [← hB_coe, Set.ncard_coe_finset]
  have hpow_pos : 1 ≤ 2 ^ q := Nat.one_le_pow q 2 (by decide)
  have hle := (hbounds q).1
  omega

end MooreAndSubcubicHelpers

section SmallBallAndBallEstimate

private lemma walk_inr_eq_uniform {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {e₁ e₂ : G.edgeFinset} {i₁ i₂ : Fin (k - 1)} :
    ∀ (p : (G.uniformSubdivision k).Walk (Sum.inr ⟨e₁, i₁⟩) (Sum.inr ⟨e₂, i₂⟩)),
      (∀ v : V, Sum.inl v ∉ p.support) →
      e₁ = e₂ ∧ Int.natAbs ((i₁.1 : ℤ) - (i₂.1 : ℤ)) ≤ p.length := by
  rw [SimpleGraph.uniformSubdivision_def]
  exact fun p hno ↦ G.walk_inr_eq_of_mem_support p hno

private lemma walk_from_inl_to_inr_avoid {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) {v : V} {e : G.edgeFinset} {i : Fin (k - 1)} :
    ∀ {x : V ⊕ Σ _ : G.edgeFinset, Fin (k - 1)}
      (p : (G.uniformSubdivision k).Walk x (Sum.inr ⟨e, i⟩)),
      (∀ w : V, Sum.inl w ∈ p.support → w = v) →
      Sum.inl v ∈ p.support →
      ∃ (j₁ : Fin (k - 1))
        (q : (G.uniformSubdivision k).Walk (Sum.inr ⟨e, j₁⟩) (Sum.inr ⟨e, i⟩)),
        (G.uniformSubdivision k).Adj (Sum.inl v) (Sum.inr ⟨e, j₁⟩) ∧
        (∀ w : V, Sum.inl w ∉ q.support) ∧
        q.length + 1 ≤ p.length
  | _, .nil, _, hmem => by
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hmem
    cases hmem
  | a, @SimpleGraph.Walk.cons _ _ _ b _ hadj q, hall, hmem => by
    have hall_q : ∀ w : V, Sum.inl w ∈ q.support → w = v := fun w hw ↦
      hall w (List.mem_cons_of_mem _ hw)
    by_cases hvq : Sum.inl v ∈ q.support
    · obtain ⟨j₁, q', hadj', hno', hlen'⟩ := walk_from_inl_to_inr_avoid hk q hall_q hvq
      exact ⟨j₁, q', hadj', hno', by simp [SimpleGraph.Walk.length_cons]; omega⟩
    · have ha : a = Sum.inl v := by
        rcases List.mem_cons.mp hmem with rfl | hq
        · rfl
        · exact absurd hq hvq
      subst ha
      have hno_q : ∀ w : V, Sum.inl w ∉ q.support := fun w hw ↦
        hvq ((hall_q w hw) ▸ hw)
      rcases b with w | ⟨e₁, j₁⟩
      · exact absurd q.start_mem_support (hno_q w)
      · obtain ⟨he_eq, _⟩ := walk_inr_eq_uniform q hno_q
        subst he_eq
        exact ⟨j₁, q, hadj, hno_q, by simp [SimpleGraph.Walk.length_cons]⟩

/-- **Lemma `small-ball` (`arxiv_v1.tex:336`)**:
Let `G` be a subcubic graph, `k ≥ 1`, and `G' = G.uniformSubdivision k`. For every vertex `x`
of `G'` and integer `r` with `1 ≤ r < k / 2`, we have `|B_{G'}(x, r)| ≤ 7r`. -/
theorem small_ball {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hsub : IsSubcubic G) {k : ℕ} (hk : 1 ≤ k)
    (x : V ⊕ Σ _ : G.edgeFinset, Fin (k - 1)) {r : ℕ} (hr : 1 ≤ r)
    (hrk : (r : ℝ) < (k : ℝ) / 2) :
    (((G.uniformSubdivision k).closedBallSet x r).ncard : ℝ) ≤ 7 * (r : ℝ) := by
  classical
  let G' := G.uniformSubdivision k
  let B := G'.closedBallSet x r
  have h2rk : 2 * r < k := by exact_mod_cast (by linarith : (2 : ℝ) * (r : ℝ) < (k : ℝ))
  have hk3 : 3 ≤ k := by omega
  have hmul_top : (k : ℕ∞) * ⊤ = ⊤ := WithTop.mul_top (Nat.cast_ne_zero.mpr (by omega))
  have hfin : B.Finite := Set.toFinite B
  have hnc : B.ncard = #hfin.toFinset := Set.ncard_eq_toFinset_card _ hfin
  have hbranch_uniq : ∀ u w : V, Sum.inl u ∈ B → Sum.inl w ∈ B → u = w := fun u w hu hw ↦ by
    have hed : G'.edist (Sum.inl u) (Sum.inl w) ≤ ((2 * r : ℕ) : ℕ∞) := by
      calc
        G'.edist (Sum.inl u) (Sum.inl w)
          ≤ G'.edist (Sum.inl u) x + G'.edist x (Sum.inl w) := G'.edist_triangle
        _ = G'.edist x (Sum.inl u) + G'.edist x (Sum.inl w) := by
            rw [SimpleGraph.edist_comm]
        _ ≤ (r : ℕ∞) + (r : ℕ∞) := add_le_add hu hw
        _ = ((2 * r : ℕ) : ℕ∞) := by rw [← Nat.cast_add, two_mul]
    rw [G.edist_uniformSubdivision_inl_inl hk u w] at hed
    have hlt_k : (k : ℕ∞) * G.edist u w < (k : ℕ∞) :=
      hed.trans_lt (Nat.cast_lt.mpr h2rk)
    have h0 : G.edist u w = 0 := by
      cases h : G.edist u w with
      | top =>
        rw [h, hmul_top] at hlt_k
        exact absurd hlt_k (not_lt_of_ge le_top)
      | coe m =>
        rw [h, ← Nat.cast_mul, Nat.cast_lt] at hlt_k
        have hm0 : m = 0 := by nlinarith
        simp [hm0]
    exact SimpleGraph.edist_eq_zero_iff.mp h0
  have hnat_le : B.ncard ≤ 7 * r := by
    rw [hnc]
    by_cases hex : ∃ v : V, Sum.inl v ∈ B
    · obtain ⟨v, hvB⟩ := hex
      let incEdges : Finset G.edgeFinset :=
        Finset.univ.filter fun e ↦ G.subdivideSrc e = v ∨ G.subdivideDst e = v
      have hinc_le : #incEdges ≤ 3 := by
        have h1 := card_incidentEdges_le_sum_degree G {v}
        simp only [Finset.sum_singleton] at h1
        have hEq : incEdges = Finset.univ.filter fun e : G.edgeFinset ↦
            G.subdivideSrc e ∈ ({v} : Finset V) ∨ G.subdivideDst e ∈ ({v} : Finset V) := by
          ext e; simp [incEdges]
        rw [hEq]
        exact h1.trans (hsub v)
      let T : Finset (Option (G.edgeFinset × ℕ)) :=
        insert none ((incEdges ×ˢ Finset.range (2 * r)).image some)
      let g : (V ⊕ Σ _ : G.edgeFinset, Fin (k - 1)) → Option (G.edgeFinset × ℕ) := fun
        | Sum.inl _ => none
        | Sum.inr ⟨e, i⟩ =>
          if G.subdivideSrc e = v then some (e, i.1)
          else some (e, k - 2 - i.1)
      have hmaps : Set.MapsTo g (hfin.toFinset : Set _) (T : Set _) := by
        intro y hy
        rw [Finset.mem_coe, hfin.mem_toFinset] at hy
        rcases y with w | ⟨e, i⟩
        · exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
        · have hed_vy : G'.edist (Sum.inl v) (Sum.inr ⟨e, i⟩) ≤ ((2 * r : ℕ) : ℕ∞) := by
            calc
              G'.edist (Sum.inl v) (Sum.inr ⟨e, i⟩)
                ≤ G'.edist (Sum.inl v) x + G'.edist x (Sum.inr ⟨e, i⟩) := G'.edist_triangle
              _ = G'.edist x (Sum.inl v) + G'.edist x (Sum.inr ⟨e, i⟩) := by
                  rw [SimpleGraph.edist_comm]
              _ ≤ (r : ℕ∞) + (r : ℕ∞) := add_le_add hvB hy
              _ = ((2 * r : ℕ) : ℕ∞) := by rw [← Nat.cast_add, two_mul]
          have hreach_vy : G'.Reachable (Sum.inl v) (Sum.inr ⟨e, i⟩) :=
            SimpleGraph.reachable_of_edist_ne_top
              (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hed_vy)
          obtain ⟨p, hp⟩ := hreach_vy.exists_walk_length_eq_edist
          have hplen : p.length ≤ 2 * r := by
            rw [← Nat.cast_le (α := ℕ∞), hp]
            exact hed_vy
          have hall_v : ∀ w : V, Sum.inl w ∈ p.support → w = v := fun w hw ↦ by
            have hed_vw : G'.edist (Sum.inl v) (Sum.inl w) ≤ ((2 * r : ℕ) : ℕ∞) :=
              (edist_le_length_of_mem_support p hw).trans (Nat.cast_le.mpr hplen)
            rw [G.edist_uniformSubdivision_inl_inl hk v w] at hed_vw
            have hlt_k : (k : ℕ∞) * G.edist v w < (k : ℕ∞) :=
              hed_vw.trans_lt (Nat.cast_lt.mpr h2rk)
            have h0 : G.edist v w = 0 := by
              cases h : G.edist v w with
              | top =>
                rw [h, hmul_top] at hlt_k
                exact absurd hlt_k (not_lt_of_ge le_top)
              | coe m =>
                rw [h, ← Nat.cast_mul, Nat.cast_lt] at hlt_k
                have hm0 : m = 0 := by nlinarith
                simp [hm0]
            exact (SimpleGraph.edist_eq_zero_iff.mp h0).symm
          obtain ⟨j₁, q, hadj1, hno_q, hq_len⟩ :=
            walk_from_inl_to_inr_avoid hk p hall_v p.start_mem_support
          have hdist_ji := (walk_inr_eq_uniform q hno_q).2
          rw [SimpleGraph.uniformSubdivision_def, SimpleGraph.subdivideEdgeFinsetGraph_def,
            SimpleGraph.chainGraph_adj_inl_inr] at hadj1
          dsimp only at hadj1
          have he_inc : e ∈ incEdges := by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            rcases hadj1 with ⟨hsrc, _⟩ | ⟨hdst, _⟩
            · exact Or.inl hsrc.symm
            · exact Or.inr hdst.symm
          have hlt2r : (if G.subdivideSrc e = v then i.1 else k - 2 - i.1) < 2 * r := by
            by_cases hsrc : G.subdivideSrc e = v
            · simp only [hsrc, ↓reduceIte]
              rcases hadj1 with ⟨_, hj0⟩ | ⟨hdst, _⟩
              · rw [hj0] at hdist_ji
                omega
              · exact absurd (hsrc.trans hdst) (G.subdivideSrc_ne_subdivideDst e)
            · simp only [hsrc, ↓reduceIte]
              rcases hadj1 with ⟨hsrc', _⟩ | ⟨_, hj1⟩
              · exact absurd hsrc'.symm hsrc
              · have hi_lt : i.1 < k - 1 := i.2
                omega
          refine Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨(e, if G.subdivideSrc e = v then i.1 else k - 2 - i.1),
              Finset.mem_product.mpr ⟨he_inc, Finset.mem_range.mpr hlt2r⟩, ?_⟩))
          dsimp only [g]
          split_ifs with hsrc <;> rfl
      have hinj : Set.InjOn g (hfin.toFinset : Set _) := by
        intro y₁ hy₁ y₂ hy₂ heq
        rw [Finset.mem_coe, hfin.mem_toFinset] at hy₁ hy₂
        rcases y₁ with w₁ | ⟨e₁, i₁⟩ <;> rcases y₂ with w₂ | ⟨e₂, i₂⟩
        · exact congrArg Sum.inl (hbranch_uniq w₁ w₂ hy₁ hy₂)
        · dsimp only [g] at heq; split_ifs at heq
        · dsimp only [g] at heq; split_ifs at heq
        · dsimp only [g] at heq
          have he_eq : e₁ = e₂ := by
            split_ifs at heq <;> exact (Prod.mk.inj (Option.some.inj heq)).1
          subst he_eq
          by_cases hsrc : G.subdivideSrc e₁ = v
          · simp only [hsrc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at heq
            have hi12 : i₁ = i₂ := Fin.ext heq.2
            exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq hi12))
          · simp only [hsrc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at heq
            have h1 : i₁.1 < k - 1 := i₁.2
            have h2 : i₂.1 < k - 1 := i₂.2
            have hsub_eq : k - 2 - i₁.1 = k - 2 - i₂.1 := heq.2
            have hi12 : i₁ = i₂ := Fin.ext (by omega)
            exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq hi12))
      have hcard_le := Finset.card_le_card_of_injOn g hmaps hinj
      have hT_le : #T ≤ 1 + 3 * (2 * r) := by
        calc
          #T ≤ #((incEdges ×ˢ Finset.range (2 * r)).image some) + 1 :=
              Finset.card_insert_le _ _
          _ ≤ #(incEdges ×ˢ Finset.range (2 * r)) + 1 :=
              Nat.add_le_add_right Finset.card_image_le 1
          _ = #incEdges * (2 * r) + 1 := by
              rw [Finset.card_product, Finset.card_range]
          _ ≤ 3 * (2 * r) + 1 :=
              Nat.add_le_add_right (Nat.mul_le_mul_right _ hinc_le) 1
          _ = 1 + 3 * (2 * r) := add_comm _ _
      omega
    · push Not at hex
      have hxB : x ∈ B := by simp [B, SimpleGraph.mem_closedBallSet]
      rcases hx_cases : x with v | ⟨e₀, i₀⟩
      · exact absurd (hx_cases ▸ hxB) (hex v)
      · let I : Finset ℤ := Finset.Icc ((i₀.1 : ℤ) - (r : ℤ)) ((i₀.1 : ℤ) + (r : ℤ))
        let f : (V ⊕ Σ _ : G.edgeFinset, Fin (k - 1)) → ℤ := fun
          | Sum.inl _ => 0
          | Sum.inr ⟨_, i⟩ => (i.1 : ℤ)
        have hmaps : Set.MapsTo f (hfin.toFinset : Set _) (I : Set _) := by
          intro y hy
          rw [Finset.mem_coe, hfin.mem_toFinset] at hy
          rcases y with v | ⟨e, i⟩
          · exact absurd hy (hex v)
          · have hreach : G'.Reachable x (Sum.inr ⟨e, i⟩) :=
              SimpleGraph.reachable_of_edist_ne_top
                (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hy)
            obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_edist
            have hplen : p.length ≤ r := by
              rw [← Nat.cast_le (α := ℕ∞), hp]
              exact hy
            have hno_p : ∀ v : V, Sum.inl v ∉ p.support := fun v hv ↦ by
              have hed : G'.edist x (Sum.inl v) ≤ (r : ℕ∞) :=
                (edist_le_length_of_mem_support p hv).trans (Nat.cast_le.mpr hplen)
              exact hex v hed
            let pc : G'.Walk (Sum.inr ⟨e₀, i₀⟩) (Sum.inr ⟨e, i⟩) := p.copy hx_cases rfl
            obtain ⟨_, hdist_i⟩ :=
              walk_inr_eq_uniform pc (fun v hv ↦ by
                have hsup : pc.support = p.support := SimpleGraph.Walk.support_copy p hx_cases rfl
                rw [hsup] at hv
                exact hno_p v hv)
            have hlen_c : pc.length ≤ r := by
              have hl : pc.length = p.length := SimpleGraph.Walk.length_copy p hx_cases rfl
              omega
            have hmem : (i.1 : ℤ) ∈ I := by
              rw [Finset.mem_Icc]
              omega
            exact Finset.mem_coe.mpr hmem
        have hinj : Set.InjOn f (hfin.toFinset : Set _) := by
          intro y₁ hy₁ y₂ hy₂ heq
          rw [Finset.mem_coe, hfin.mem_toFinset] at hy₁ hy₂
          rcases y₁ with v₁ | ⟨e₁, i₁⟩ <;> rcases y₂ with v₂ | ⟨e₂, i₂⟩
          · exact absurd hy₁ (hex v₁)
          · exact absurd hy₁ (hex v₁)
          · exact absurd hy₂ (hex v₂)
          · have hget : ∀ (e : G.edgeFinset) (i : Fin (k - 1)),
                Sum.inr ⟨e, i⟩ ∈ B → e = e₀ := fun e i hy ↦ by
              have hreach : G'.Reachable x (Sum.inr ⟨e, i⟩) :=
                SimpleGraph.reachable_of_edist_ne_top
                  (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hy)
              obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_edist
              have hplen : p.length ≤ r := by
                rw [← Nat.cast_le (α := ℕ∞), hp]; exact hy
              have hno_p : ∀ v : V, Sum.inl v ∉ p.support := fun v hv ↦
                hex v ((edist_le_length_of_mem_support p hv).trans (Nat.cast_le.mpr hplen))
              let pc : G'.Walk (Sum.inr ⟨e₀, i₀⟩) (Sum.inr ⟨e, i⟩) := p.copy hx_cases rfl
              exact (walk_inr_eq_uniform pc (fun v hv ↦ by
                have hsup : pc.support = p.support := SimpleGraph.Walk.support_copy p hx_cases rfl
                rw [hsup] at hv; exact hno_p v hv)).1.symm
            have he1 := hget e₁ i₁ hy₁
            have he2 := hget e₂ i₂ hy₂
            dsimp only [f] at heq
            have hi12 : i₁ = i₂ := Fin.ext (Int.ofNat.inj heq)
            subst he1 he2
            exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq hi12))
        have hcard_le := Finset.card_le_card_of_injOn f hmaps hinj
        have hI_card : #I = 2 * r + 1 := by
          rw [Int.card_Icc]
          omega
        omega
  exact_mod_cast hnat_le

/-- **Lemma `ball-estimate` (`arxiv_v1.tex:350`)**:
Let `G` be a cubic graph on `n` vertices, `k ≥ 1`, and `G' = G.uniformSubdivision k`. For every
vertex `x` of `G'` and every `r : ℕ` (in particular `r ≥ 1`),
`|B_{G'}(x, r)| ≤ 18 k min{n, 2^(⌈r / k⌉ + 1)}`. -/
theorem ball_estimate {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) {k : ℕ} (hk : 1 ≤ k)
    (x : V ⊕ Σ _ : G.edgeFinset, Fin (k - 1)) (r : ℕ) :
    (((G.uniformSubdivision k).closedBallSet x r).ncard : ℝ) ≤
      18 * (k : ℝ) *
        min (Fintype.card V : ℝ) ((2 : ℝ) ^ (Nat.ceil ((r : ℝ) / (k : ℝ)) + 1)) := by
  classical
  let G' := G.uniformSubdivision k
  let B := G'.closedBallSet x r
  let q : ℕ := Nat.ceil ((r : ℝ) / (k : ℝ)) + 1
  have hfin : B.Finite := Set.toFinite B
  have hnc : B.ncard = #hfin.toFinset := Set.ncard_eq_toFinset_card _ hfin
  have hk_posR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hexp_bound : (B.ncard : ℝ) ≤ 18 * (k : ℝ) * (2 : ℝ) ^ q := by
    obtain ⟨z, w_xz, hw_xz⟩ := G.exists_branch_walk_length_le_half hk x
    let E_hit : Finset G.edgeFinset :=
      Finset.univ.filter fun e ↦
        G.subdivideSrc e ∈ G.closedBallSet z q ∨ G.subdivideDst e ∈ G.closedBallSet z q
    let pathVerts : G.edgeFinset → Finset (V ⊕ Σ _ : G.edgeFinset, Fin (k - 1)) := fun e ↦
      {Sum.inl (G.subdivideSrc e), Sum.inl (G.subdivideDst e)} ∪
        Finset.univ.image (fun i : Fin (k - 1) ↦ Sum.inr ⟨e, i⟩)
    have hpath_card : ∀ e : G.edgeFinset, #(pathVerts e) ≤ 2 * k := fun e ↦ by
      have h1 : #(pathVerts e) ≤
          #({Sum.inl (G.subdivideSrc e), Sum.inl (G.subdivideDst e)} :
            Finset (V ⊕ Σ _ : G.edgeFinset, Fin (k - 1))) +
          #(Finset.univ.image (fun i : Fin (k - 1) ↦
            (Sum.inr ⟨e, i⟩ : V ⊕ Σ _ : G.edgeFinset, Fin (k - 1)))) :=
        Finset.card_union_le _ _
      have h2 : #({Sum.inl (G.subdivideSrc e), Sum.inl (G.subdivideDst e)} :
            Finset (V ⊕ Σ _ : G.edgeFinset, Fin (k - 1))) ≤ 2 := Finset.card_le_two
      have h3 : #(Finset.univ.image (fun i : Fin (k - 1) ↦
            (Sum.inr ⟨e, i⟩ : V ⊕ Σ _ : G.edgeFinset, Fin (k - 1)))) ≤ k - 1 :=
        Finset.card_image_le.trans (by simp)
      omega
    have hB_sub : hfin.toFinset ⊆ E_hit.biUnion pathVerts := by
      intro u hu
      rw [hfin.mem_toFinset] at hu
      have hreach_end : ∀ (e : G.edgeFinset) (y : V),
          (y = G.subdivideSrc e ∨ y = G.subdivideDst e) →
          G'.edist u (Sum.inl y) ≤ ((k / 2 : ℕ) : ℕ∞) →
          e ∈ E_hit := fun e y hy hed_uy ↦ by
        have hed_zx : G'.edist (Sum.inl z) x ≤ ((k / 2 : ℕ) : ℕ∞) := by
          rw [SimpleGraph.edist_comm]
          exact w_xz.edist_le.trans (Nat.cast_le.mpr (by omega))
        have hed_zy : G'.edist (Sum.inl z) (Sum.inl y) ≤ ((r + k : ℕ) : ℕ∞) := by
          calc
            G'.edist (Sum.inl z) (Sum.inl y)
              ≤ G'.edist (Sum.inl z) x + G'.edist x (Sum.inl y) := G'.edist_triangle
            _ ≤ ((k / 2 : ℕ) : ℕ∞) + (G'.edist x u + G'.edist u (Sum.inl y)) :=
                add_le_add hed_zx G'.edist_triangle
            _ ≤ ((k / 2 : ℕ) : ℕ∞) + ((r : ℕ∞) + ((k / 2 : ℕ) : ℕ∞)) :=
                add_le_add le_rfl (add_le_add hu hed_uy)
            _ = ((k / 2 + (r + k / 2) : ℕ) : ℕ∞) := by push_cast; rfl
            _ ≤ ((r + k : ℕ) : ℕ∞) := Nat.cast_le.mpr (by omega)
        rw [G.edist_uniformSubdivision_inl_inl hk z y] at hed_zy
        have hreach_zy : G.Reachable z y := by
          rw [← SimpleGraph.edist_ne_top_iff_reachable]
          intro htop
          have hmul_top : (k : ℕ∞) * ⊤ = ⊤ :=
            WithTop.mul_top (Nat.cast_ne_zero.mpr (by omega))
          rw [htop, hmul_top] at hed_zy
          exact ENat.top_ne_natCast _ (top_le_iff.mp hed_zy).symm
        rw [← hreach_zy.coe_dist_eq_edist, ← Nat.cast_mul, Nat.cast_le] at hed_zy
        have hdist_le_q : G.dist z y ≤ q := by
          have hk_pos : 0 < k := hk
          have hreal : (G.dist z y : ℝ) ≤ (r : ℝ) / (k : ℝ) + 1 := by
            have hk_le : (k : ℝ) * (G.dist z y : ℝ) ≤ (r : ℝ) + (k : ℝ) := by
              exact_mod_cast hed_zy
            have hdiv : (G.dist z y : ℝ) ≤ ((r : ℝ) + (k : ℝ)) / (k : ℝ) :=
              (le_div_iff₀ hk_posR).mpr (by linarith)
            have hrw : ((r : ℝ) + (k : ℝ)) / (k : ℝ) = (r : ℝ) / (k : ℝ) + 1 := by
              rw [add_div, div_self hk_posR.ne']
            exact hdiv.trans_eq hrw
          have hceil : (r : ℝ) / (k : ℝ) + 1 ≤ (q : ℝ) := by
            dsimp only [q]
            rw [Nat.cast_add, Nat.cast_one]
            exact add_le_add (Nat.le_ceil _) le_rfl
          exact_mod_cast hreal.trans hceil
        have hy_ball : y ∈ G.closedBallSet z q := by
          rw [SimpleGraph.mem_closedBallSet, ← hreach_zy.coe_dist_eq_edist]
          exact Nat.cast_le.mpr hdist_le_q
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rcases hy with rfl | rfl
        · exact Or.inl hy_ball
        · exact Or.inr hy_ball
      rcases u with y | ⟨e, i⟩
      · have hpos_deg : 0 < (G.neighborFinset y).card := by
          rw [G.card_neighborFinset_eq_degree, hreg y]; decide
        obtain ⟨y', hy'⟩ := Finset.card_pos.mp hpos_deg
        have hadj : G.Adj y y' := (G.mem_neighborFinset y y').mp hy'
        let e : G.edgeFinset := ⟨s(y, y'), G.mem_edgeFinset.mpr hadj⟩
        have hy_mem : y ∈ s(G.subdivideSrc e, G.subdivideDst e) := by
          rw [G.s_subdivideSrc_subdivideDst]; exact Sym2.mem_mk_left y y'
        rw [Sym2.mem_iff] at hy_mem
        have he_hit : e ∈ E_hit := hreach_end e y hy_mem (by simp)
        refine Finset.mem_biUnion.mpr ⟨e, he_hit, Finset.mem_union_left _ ?_⟩
        rcases hy_mem with hsrc | hdst
        · simp [hsrc]
        · simp [hdst]
      · obtain ⟨y, hy_end, wy, hwy⟩ := G.exists_endpoint_edist_le_half_inr hk e i
        have he_hit : e ∈ E_hit :=
          hreach_end e y hy_end (wy.edist_le.trans (Nat.cast_le.mpr (by omega)))
        exact Finset.mem_biUnion.mpr ⟨e, he_hit, Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)⟩
    have hE_hit_le : #E_hit ≤ 3 * (G.closedBallSet z q).ncard := by
      let Bz_fin := (Set.toFinite (G.closedBallSet z q)).toFinset
      have hBz_coe : (Bz_fin : Set V) = G.closedBallSet z q :=
        (Set.toFinite (G.closedBallSet z q)).coe_toFinset
      have hBz_ncard : #Bz_fin = (G.closedBallSet z q).ncard :=
        Set.ncard_eq_toFinset_card _ _ |>.symm
      have hE_eq : E_hit = Finset.univ.filter fun e : G.edgeFinset ↦
          G.subdivideSrc e ∈ Bz_fin ∨ G.subdivideDst e ∈ Bz_fin := by
        ext e
        simp [E_hit, Bz_fin]
      rw [hE_eq]
      have hsum := card_incidentEdges_le_sum_degree G Bz_fin
      have hdeg3 : ∑ u ∈ Bz_fin, G.degree u = 3 * #Bz_fin := by
        simp_rw [hreg.degree_eq, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hdeg3, hBz_ncard] at hsum
      exact hsum
    have hmoore : (G.closedBallSet z q).ncard ≤ 3 * 2 ^ q :=
      (card_closedBallSet_lt_three_mul_two_pow G
        (isSubcubic_of_isRegularOfDegree_three hreg) z q).le
    have hnat : B.ncard ≤ 18 * k * 2 ^ q := by
      calc
        B.ncard = #hfin.toFinset := hnc
        _ ≤ #(E_hit.biUnion pathVerts) := Finset.card_le_card hB_sub
        _ ≤ ∑ e ∈ E_hit, #(pathVerts e) := Finset.card_biUnion_le
        _ ≤ ∑ _e ∈ E_hit, (2 * k) := Finset.sum_le_sum fun e _ ↦ hpath_card e
        _ = #E_hit * (2 * k) := by simp
        _ ≤ (3 * (G.closedBallSet z q).ncard) * (2 * k) :=
            Nat.mul_le_mul_right _ hE_hit_le
        _ ≤ (3 * (3 * 2 ^ q)) * (2 * k) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hmoore)
        _ = 18 * k * 2 ^ q := by ring
    exact_mod_cast hnat
  have htriv_bound : (B.ncard : ℝ) ≤ 18 * (k : ℝ) * (Fintype.card V : ℝ) := by
    have hB_univ : B.ncard ≤ Fintype.card (V ⊕ Σ _ : G.edgeFinset, Fin (k - 1)) := by
      rw [hnc]
      exact Finset.card_le_univ _
    have hcard_eq := G.card_uniformSubdivision_of_isRegularOfDegree_three hreg k
    have h2 : 2 * B.ncard ≤ 3 * Fintype.card V * k := by
      calc
        2 * B.ncard ≤ 2 * Fintype.card (V ⊕ Σ _ : G.edgeFinset, Fin (k - 1)) :=
            Nat.mul_le_mul_left 2 hB_univ
        _ = 2 * Fintype.card V + 3 * Fintype.card V * (k - 1) := hcard_eq
        _ ≤ 3 * Fintype.card V * k := by
            have hk1 : Fintype.card V ≤ Fintype.card V * k := Nat.le_mul_of_pos_right _ hk
            have hmul : 3 * Fintype.card V * (k - 1) + 3 * Fintype.card V =
                3 * Fintype.card V * k := by
              calc
                3 * Fintype.card V * (k - 1) + 3 * Fintype.card V
                  = 3 * Fintype.card V * ((k - 1) + 1) := by ring
                _ = 3 * Fintype.card V * k := by rw [Nat.sub_add_cancel hk]
            omega
    have hR : 2 * (B.ncard : ℝ) ≤ 3 * (Fintype.card V : ℝ) * (k : ℝ) := by exact_mod_cast h2
    linarith [show 0 ≤ (k : ℝ) * (Fintype.card V : ℝ) from by positivity]
  rw [mul_min_of_nonneg _ _ (by positivity)]
  exact le_min htriv_bound hexp_bound

end SmallBallAndBallEstimate

section GrowthAndOrder

private lemma logb_two_ge_two_of_four_le {n : ℕ} (hn : 4 ≤ n) : 2 ≤ Real.logb 2 (n : ℝ) := by
  have h4 : (2 : ℝ) ^ (2 : ℕ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 ≤ n)
  have h2pos : (0 : ℝ) < 2 := by norm_num
  calc
    (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]; norm_num
    _ ≤ Real.logb 2 (n : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by positivity) h4

private lemma exists_N1_bound {d : ℝ} (hd : 1 < d) :
    ∃ N₁ : ℕ, 4 ≤ N₁ ∧ ∀ n : ℕ, N₁ ≤ n →
      2 < (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ d := by
  have hd_pos : 0 < d := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C : ℝ := (2 * d / Real.log 2) ^ d
  have hC_pos : 0 < C := by positivity
  let M : ℕ := Nat.ceil ((2 * C) ^ 2) + 1
  refine ⟨max 4 M, le_max_left _ _, fun n hn ↦ ?_⟩
  have hn4 : 4 ≤ n := (le_max_left _ _).trans hn
  have hnM : M ≤ n := (le_max_right _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogb_pos : 0 < Real.logb 2 (n : ℝ) :=
    lt_of_lt_of_le (by norm_num) (logb_two_ge_two_of_four_le hn4)
  have hε : 0 < 1 / (2 * d) := by positivity
  have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / (2 * d)) / (1 / (2 * d)) :=
    Real.log_le_rpow_div hn_pos.le hε
  have hlogb_le : Real.logb 2 (n : ℝ) ≤ (2 * d / Real.log 2) * (n : ℝ) ^ (1 / (2 * d)) := by
    rw [Real.logb]
    calc
      Real.log (n : ℝ) / Real.log 2
        ≤ ((n : ℝ) ^ (1 / (2 * d)) / (1 / (2 * d))) / Real.log 2 :=
            div_le_div_of_nonneg_right hlog_le hlog2_pos.le
      _ = (2 * d / Real.log 2) * (n : ℝ) ^ (1 / (2 * d)) := by
          field_simp [hd_pos.ne', hlog2_pos.ne']
  have hrpow_le : (Real.logb 2 (n : ℝ)) ^ d ≤ C * (n : ℝ) ^ ((1 : ℝ) / 2) := by
    calc
      (Real.logb 2 (n : ℝ)) ^ d
        ≤ ((2 * d / Real.log 2) * (n : ℝ) ^ (1 / (2 * d))) ^ d :=
            Real.rpow_le_rpow hlogb_pos.le hlogb_le hd_pos.le
      _ = C * ((n : ℝ) ^ (1 / (2 * d))) ^ d := by
            rw [Real.mul_rpow (by positivity) (by positivity)]
      _ = C * (n : ℝ) ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_mul hn_pos.le, show (1 / (2 * d)) * d = 1 / 2 by
              field_simp [hd_pos.ne']]
  have h2C_lt : 2 * C < (n : ℝ) ^ ((1 : ℝ) / 2) := by
    have hceil : (2 * C) ^ 2 < (n : ℝ) := by
      have h1 : (2 * C) ^ 2 ≤ (Nat.ceil ((2 * C) ^ 2) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil ((2 * C) ^ 2) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hnM
      linarith
    have hpow := Real.rpow_lt_rpow (by positivity) hceil (by norm_num : (0 : ℝ) < 1 / 2)
    have hlhs : ((2 * C) ^ 2) ^ ((1 : ℝ) / 2) = 2 * C := by
      rw [← Real.rpow_natCast (2 * C) 2, ← Real.rpow_mul (by positivity)]
      norm_num
    exact hlhs ▸ hpow
  have hsqrt_eq : (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_add hn_pos]
    norm_num
  have h2_den : 2 * (Real.logb 2 (n : ℝ)) ^ d < (n : ℝ) := by
    calc
      2 * (Real.logb 2 (n : ℝ)) ^ d
        ≤ 2 * (C * (n : ℝ) ^ ((1 : ℝ) / 2)) := mul_le_mul_of_nonneg_left hrpow_le (by norm_num)
      _ = (2 * C) * (n : ℝ) ^ ((1 : ℝ) / 2) := by ring
      _ < (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) :=
          mul_lt_mul_of_pos_right h2C_lt (by positivity)
      _ = (n : ℝ) := hsqrt_eq.symm
  exact (lt_div_iff₀ (Real.rpow_pos_of_pos hlogb_pos d)).mpr h2_den

/-- **Lemma `expo-poly-comp` (`arxiv_v1.tex:386`)**:
For every real `d > 1`, there exists `N₁ = N₁(d)` such that for every integer `n ≥ N₁` and every
real `q ≥ 1`, `min{n, 2^q} ≤ q^d (n / (log_2 n)^d)`. -/
theorem expo_poly_comp {d : ℝ} (hd : 1 < d) :
    ∃ N₁ : ℕ, ∀ n : ℕ, N₁ ≤ n → ∀ q : ℝ, 1 ≤ q →
      min (n : ℝ) ((2 : ℝ) ^ q) ≤ q ^ d * ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ d) := by
  obtain ⟨N₁, hN₁_4, hN₁⟩ := exists_N1_bound hd
  refine ⟨N₁, fun n hn q hq ↦ ?_⟩
  have hn4 : 4 ≤ n := hN₁_4.trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let L : ℝ := Real.logb 2 (n : ℝ)
  have hL2 : 2 ≤ L := logb_two_ge_two_of_four_le hn4
  have hL_pos : 0 < L := by linarith
  have hgt2 : 2 < (n : ℝ) / L ^ d := hN₁ n hn
  by_cases hqL : L ≤ q
  · have hpow_le : L ^ d ≤ q ^ d := Real.rpow_le_rpow hL_pos.le hqL (by linarith)
    have hn_le : (n : ℝ) ≤ q ^ d * ((n : ℝ) / L ^ d) := by
      calc
        (n : ℝ) = L ^ d * ((n : ℝ) / L ^ d) := by field_simp [(Real.rpow_pos_of_pos hL_pos d).ne']
        _ ≤ q ^ d * ((n : ℝ) / L ^ d) := mul_le_mul_of_nonneg_right hpow_le (by positivity)
    exact (min_le_left _ _).trans hn_le
  · push Not at hqL
    have hq_pos : 0 < q := by linarith
    have h2pow_eq : (2 : ℝ) ^ q = Real.exp (q * Real.log 2) := by
      rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
    have hqpow_eq : q ^ d = Real.exp (d * Real.log q) := by
      rw [Real.rpow_def_of_pos hq_pos, mul_comm]
    have h2L_eq : (2 : ℝ) ^ L = (n : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) hn_pos
    have hL_exp : Real.exp (L * Real.log 2 - d * Real.log L) = (n : ℝ) / L ^ d := by
      have h2L : Real.exp (L * Real.log 2) = (n : ℝ) := by
        rw [← h2L_eq, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
      have hLd : Real.exp (d * Real.log L) = L ^ d := by
        rw [Real.rpow_def_of_pos hL_pos, mul_comm]
      rw [Real.exp_sub, h2L, hLd]
    have hphi_lt : Real.log 2 < L * Real.log 2 - d * Real.log L := by
      have hlog_lt := Real.log_lt_log (by norm_num) hgt2
      rw [← hL_exp, Real.log_exp] at hlog_lt
      exact hlog_lt
    let t : ℝ := (L - q) / (L - 1)
    let u : ℝ := (q - 1) / (L - 1)
    have hLm1_pos : 0 < L - 1 := by linarith
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hLm1_pos.le
    have hu0 : 0 ≤ u := div_nonneg (by linarith) hLm1_pos.le
    have htu : t + u = 1 := by
      dsimp only [t, u]; field_simp [hLm1_pos.ne']; ring
    have hq_comb : t * 1 + u * L = q := by
      dsimp only [t, u]; field_simp [hLm1_pos.ne']; ring
    have hlog_conc : t * Real.log 1 + u * Real.log L ≤ Real.log q := by
      have hc := strictConcaveOn_log_Ioi.concaveOn.2
        (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 1)) (Set.mem_Ioi.mpr hL_pos) ht0 hu0 htu
      simpa only [smul_eq_mul, hq_comb] using hc
    rw [Real.log_one, mul_zero, zero_add] at hlog_conc
    have hphi_le : q * Real.log 2 - d * Real.log q ≤ L * Real.log 2 - d * Real.log L := by
      have hd_pos : 0 < d := by linarith
      calc
        q * Real.log 2 - d * Real.log q
          ≤ (t * 1 + u * L) * Real.log 2 - d * (u * Real.log L) := by
              rw [hq_comb]; linarith [mul_le_mul_of_nonneg_left hlog_conc hd_pos.le]
        _ = t * Real.log 2 + u * (L * Real.log 2 - d * Real.log L) := by ring
        _ ≤ t * (L * Real.log 2 - d * Real.log L) + u * (L * Real.log 2 - d * Real.log L) :=
            add_le_add (mul_le_mul_of_nonneg_left hphi_lt.le ht0) le_rfl
        _ = (t + u) * (L * Real.log 2 - d * Real.log L) := by ring
        _ = L * Real.log 2 - d * Real.log L := by rw [htu, one_mul]
    have hexp_le : (2 : ℝ) ^ q / q ^ d ≤ (n : ℝ) / L ^ d := by
      rw [h2pow_eq, hqpow_eq, ← Real.exp_sub, ← hL_exp]
      exact Real.exp_le_exp.mpr hphi_le
    refine (min_le_right _ _).trans ?_
    rw [← div_le_iff₀' (Real.rpow_pos_of_pos hq_pos d)]
    exact hexp_le

private lemma subdivLength_ge_two {d : ℝ} (hd : 1 < d) {n : ℕ}
    (hgt2 : 2 < (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ d) :
    2 ≤ subdivLength d n := by
  have hd1 : 0 < d - 1 := by linarith
  have hinv_pos : 0 < 1 / (d - 1) := one_div_pos.mpr hd1
  have h1_lt : (1 : ℝ) < ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ d) ^ (1 / (d - 1)) := by
    calc
      (1 : ℝ) = (1 : ℝ) ^ (1 / (d - 1)) := (Real.one_rpow _).symm
      _ < ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ d) ^ (1 / (d - 1)) :=
          Real.rpow_lt_rpow (by norm_num) (by linarith) hinv_pos
  have hlt : 1 < subdivLength d n := by
    rw [subdivLength_def]
    exact Nat.one_lt_cast.mp (h1_lt.trans_le (Nat.le_ceil _))
  omega

/-- **Lemma `poly-growth` (`arxiv_v1.tex:413`)**:
For every real `d > 1`, there exist `C₀ > 0` and `N₂` such that for every `n ≥ N₂` and every
`n`-vertex cubic graph `G`, the `k_n`-subdivision `G.uniformSubdivision (subdivLength d n)` has
degree-`d` polynomial growth with constant `C₀`. -/
theorem poly_growth {d : ℝ} (hd : 1 < d) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ N₂ : ℕ, ∀ {V : Type*} [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      N₂ ≤ Fintype.card V → G.IsRegularOfDegree 3 →
      (G.uniformSubdivision (subdivLength d (Fintype.card V))).HasPolynomialGrowth d C₀ := by
  obtain ⟨N₁, hN₁_4, hN₁⟩ := exists_N1_bound hd
  obtain ⟨N₁', hcomp⟩ := expo_poly_comp hd
  let N₂ := max N₁ N₁'
  let C₀ := max (7 : ℝ) (18 * (5 : ℝ) ^ d)
  have hC₀_pos : 0 < C₀ := by positivity
  refine ⟨C₀, hC₀_pos, N₂, fun {V} _ G _ hN hreg ↦ ?_⟩
  rw [SimpleGraph.hasPolynomialGrowth_iff, SimpleGraph.hasGrowthBound_iff_finite]
  intro x r hr
  let n := Fintype.card V
  let k := subdivLength d n
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans hN
  have hn1' : N₁' ≤ n := (le_max_right _ _).trans hN
  have hk2 : 2 ≤ k := subdivLength_ge_two hd (hN₁ n hn1)
  have hk1 : 1 ≤ k := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  by_cases hsmall : (r : ℝ) < (k : ℝ) / 2
  · have hsb := small_ball (isSubcubic_of_isRegularOfDegree_three hreg) hk1 x hr hsmall
    have hr_le : (r : ℝ) ≤ (r : ℝ) ^ d := by
      calc
        (r : ℝ) = (r : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (r : ℝ) ^ d := Real.rpow_le_rpow_of_exponent_le hr1 hd.le
    calc
      (((G.uniformSubdivision k).closedBallSet x r).ncard : ℝ) ≤ 7 * (r : ℝ) := hsb
      _ ≤ 7 * (r : ℝ) ^ d := mul_le_mul_of_nonneg_left hr_le (by norm_num)
      _ ≤ C₀ * (r : ℝ) ^ d := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · push Not at hsmall
    let q : ℕ := Nat.ceil ((r : ℝ) / (k : ℝ)) + 1
    have hball := ball_estimate hreg hk1 x r
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
    have hcmp := hcomp n hn1' (q : ℝ) hq_ge1
    have hbase_pos : 0 < (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ d := by
      linarith [hN₁ n hn1]
    have hd1 : 0 < d - 1 := by linarith
    have hk_ge_rpow : ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ d) ^ (1 / (d - 1)) ≤ (k : ℝ) :=
      Nat.le_ceil _
    have hk_pow : (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ d ≤ (k : ℝ) ^ (d - 1) := by
      have hpow := Real.rpow_le_rpow (by positivity) hk_ge_rpow hd1.le
      rwa [← Real.rpow_mul hbase_pos.le, one_div_mul_cancel hd1.ne', Real.rpow_one] at hpow
    have hkq_pow : (k : ℝ) * ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ d) ≤ (k : ℝ) ^ d := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
      calc
        (k : ℝ) * ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ d)
          ≤ (k : ℝ) * (k : ℝ) ^ (d - 1) := mul_le_mul_of_nonneg_left hk_pow hk_pos.le
        _ = (k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ (d - 1) := by rw [Real.rpow_one]
        _ = (k : ℝ) ^ d := by
            rw [← Real.rpow_add hk_pos]; congr 1; ring
    have hq_lt : (q : ℝ) < (r : ℝ) / (k : ℝ) + 2 := by
      have hceil_lt := Nat.ceil_lt_add_one (show 0 ≤ (r : ℝ) / (k : ℝ) from by positivity)
      dsimp only [q]; rw [Nat.cast_add, Nat.cast_one]; linarith
    have hkq_le : (k : ℝ) * (q : ℝ) ≤ 5 * (r : ℝ) := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
      calc
        (k : ℝ) * (q : ℝ) ≤ (k : ℝ) * ((r : ℝ) / (k : ℝ) + 2) :=
            mul_le_mul_of_nonneg_left hq_lt.le hk_pos.le
        _ = (r : ℝ) + 2 * (k : ℝ) := by field_simp [hk_pos.ne']
        _ ≤ (r : ℝ) + 4 * (r : ℝ) := by linarith
        _ = 5 * (r : ℝ) := by ring
    have h2q : (2 : ℝ) ^ (q : ℕ) = (2 : ℝ) ^ (q : ℝ) := (Real.rpow_natCast 2 q).symm
    calc
      (((G.uniformSubdivision k).closedBallSet x r).ncard : ℝ)
        ≤ 18 * (k : ℝ) * min (n : ℝ) ((2 : ℝ) ^ q) := hball
      _ = 18 * (k : ℝ) * min (n : ℝ) ((2 : ℝ) ^ (q : ℝ)) := by rw [h2q]
      _ ≤ 18 * (k : ℝ) * ((q : ℝ) ^ d * ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ d)) :=
          mul_le_mul_of_nonneg_left hcmp (by positivity)
      _ = 18 * ((q : ℝ) ^ d * ((k : ℝ) * ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ d))) := by ring
      _ ≤ 18 * ((q : ℝ) ^ d * (k : ℝ) ^ d) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hkq_pow (by positivity)) (by norm_num)
      _ = 18 * ((k : ℝ) * (q : ℝ)) ^ d := by
          rw [← Real.mul_rpow (by positivity) (by positivity), mul_comm (q : ℝ) (k : ℝ)]
      _ ≤ 18 * (5 * (r : ℝ)) ^ d :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) hkq_le (by linarith)) (by norm_num)
      _ = (18 * (5 : ℝ) ^ d) * (r : ℝ) ^ d := by
          rw [Real.mul_rpow (by norm_num) hr_pos.le]; ring
      _ ≤ C₀ * (r : ℝ) ^ d := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- **Lemma `expander-subdiv-order` (`arxiv_v1.tex:435`)**:
For every real `d > 1`, there exist positive constants `C₁, C₂` and `N₃` such that for all
`n ≥ N₃`, writing `n_s = n + (3 * n / 2) * (subdivLength d n - 1)` in `ℝ`, we have
`C₁ n_s^(1 - 1/d) log_2 n_s ≤ n ≤ C₂ n_s^(1 - 1/d) log_2 n_s`. -/
theorem expander_subdiv_order {d : ℝ} (hd : 1 < d) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∃ N₃ : ℕ, ∀ n : ℕ, N₃ ≤ n →
      let n_s : ℝ := (n : ℝ) + 3 * (n : ℝ) / 2 * ((subdivLength d n : ℝ) - 1)
      C₁ * n_s ^ (1 - 1 / d) * Real.logb 2 n_s ≤ (n : ℝ) ∧
      (n : ℝ) ≤ C₂ * n_s ^ (1 - 1 / d) * Real.logb 2 n_s := by
  obtain ⟨N₁, hN₁_4, hN₁⟩ := exists_N1_bound hd
  have hd_pos : 0 < d := by linarith
  have hd1 : 0 < d - 1 := by linarith
  have h1d_pos : 0 < 1 - 1 / d := by
    rw [sub_pos, div_lt_one hd_pos]; exact hd
  have h1d_eq : 1 - 1 / d = (d - 1) / d := by field_simp [hd_pos.ne']
  let C₁ : ℝ := ((d - 1) / (2 * d - 1)) * ((1 / 3 : ℝ) ^ (1 - 1 / d))
  let C₂ : ℝ := (4 / 3 : ℝ) ^ (1 - 1 / d)
  have hC₁_pos : 0 < C₁ := by
    have : 0 < 2 * d - 1 := by linarith
    positivity
  have hC₂_pos : 0 < C₂ := by positivity
  refine ⟨C₁, C₂, hC₁_pos, hC₂_pos, N₁, fun n hn ↦ ?_⟩
  have hn4 : 4 ≤ n := hN₁_4.trans hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  let L : ℝ := Real.logb 2 (n : ℝ)
  have hL2 : 2 ≤ L := logb_two_ge_two_of_four_le hn4
  have hL_pos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  let x_n : ℝ := ((n : ℝ) / L ^ d) ^ (1 / (d - 1))
  let k_n : ℕ := subdivLength d n
  let n_s : ℝ := (n : ℝ) + 3 * (n : ℝ) / 2 * ((k_n : ℝ) - 1)
  have hk_ge2 : 2 ≤ k_n := subdivLength_ge_two hd (hN₁ n hn)
  have hk2R : (2 : ℝ) ≤ (k_n : ℝ) := by exact_mod_cast hk_ge2
  have hbase_gt2 : 2 < (n : ℝ) / L ^ d := hN₁ n hn
  have hx_gt1 : 1 < x_n := by
    have h1 : (1 : ℝ) < ((n : ℝ) / L ^ d) ^ (1 / (d - 1)) := by
      calc
        (1 : ℝ) = (1 : ℝ) ^ (1 / (d - 1)) := (Real.one_rpow _).symm
        _ < ((n : ℝ) / L ^ d) ^ (1 / (d - 1)) :=
            Real.rpow_lt_rpow (by norm_num) (by linarith) (one_div_pos.mpr hd1)
    exact h1
  have hx_le_k : x_n ≤ (k_n : ℝ) := Nat.le_ceil x_n
  have hk_le_2x : (k_n : ℝ) ≤ 2 * x_n := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ x_n from by linarith)
    change (k_n : ℝ) < x_n + 1 at hlt
    linarith
  have hns_R_lo : (3 / 4 : ℝ) * (n : ℝ) * x_n ≤ n_s := by
    have h1 : (3 / 4 : ℝ) * (n : ℝ) * (k_n : ℝ) ≤ n_s := by
      dsimp only [n_s]
      nlinarith [hn_pos, hk2R]
    have h2 : (3 / 4 : ℝ) * (n : ℝ) * x_n ≤ (3 / 4 : ℝ) * (n : ℝ) * (k_n : ℝ) :=
      mul_le_mul_of_nonneg_left hx_le_k (by positivity)
    exact h2.trans h1
  have hns_R_hi : n_s ≤ 3 * (n : ℝ) * x_n := by
    have h1 : n_s ≤ (3 / 2 : ℝ) * (n : ℝ) * (k_n : ℝ) := by
      dsimp only [n_s]
      linarith
    have h2 : (3 / 2 : ℝ) * (n : ℝ) * (k_n : ℝ) ≤ (3 / 2 : ℝ) * (n : ℝ) * (2 * x_n) :=
      mul_le_mul_of_nonneg_left hk_le_2x (by positivity)
    linarith
  have hnx_eq : (n : ℝ) * x_n = ((n : ℝ) / L) ^ (d / (d - 1)) := by
    have hL_ne : L ≠ 0 := hL_pos.ne'
    have hd1_ne : d - 1 ≠ 0 := hd1.ne'
    calc
      (n : ℝ) * x_n
        = (n : ℝ) ^ (1 : ℝ) * ((n : ℝ) ^ (1 / (d - 1)) / (L ^ d) ^ (1 / (d - 1))) := by
            dsimp only [x_n]
            rw [Real.rpow_one, Real.div_rpow hn_pos.le (by positivity)]
      _ = ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 / (d - 1))) / L ^ (d * (1 / (d - 1))) := by
            rw [← Real.rpow_mul hL_pos.le]; ring
      _ = (n : ℝ) ^ (1 + 1 / (d - 1)) / L ^ (d / (d - 1)) := by
            rw [← Real.rpow_add hn_pos]; ring_nf
      _ = ((n : ℝ) / L) ^ (d / (d - 1)) := by
            have hsum : 1 + 1 / (d - 1) = d / (d - 1) := by field_simp [hd1_ne]; ring
            rw [hsum, Real.div_rpow hn_pos.le hL_pos.le]
  have hns_pow_lo : (3 / 4 : ℝ) ^ (1 - 1 / d) * ((n : ℝ) / L) ≤ n_s ^ (1 - 1 / d) := by
    have hle : (3 / 4 : ℝ) * ((n : ℝ) / L) ^ (d / (d - 1)) ≤ n_s := by
      rw [← hnx_eq]; linarith [hns_R_lo]
    have hp := Real.rpow_le_rpow (by positivity) hle h1d_pos.le
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by positivity),
      show d / (d - 1) * (1 - 1 / d) = 1 by field_simp [hd_pos.ne', hd1.ne'],
      Real.rpow_one] at hp
    exact hp
  have hns_nonneg : 0 ≤ n_s := by
    dsimp only [n_s]
    nlinarith [hn_pos, hk2R]
  have hns_pow_hi : n_s ^ (1 - 1 / d) ≤ (3 : ℝ) ^ (1 - 1 / d) * ((n : ℝ) / L) := by
    have hle : n_s ≤ 3 * ((n : ℝ) / L) ^ (d / (d - 1)) := by
      rw [← hnx_eq]; linarith [hns_R_hi]
    have hp := Real.rpow_le_rpow hns_nonneg hle h1d_pos.le
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by positivity),
      show d / (d - 1) * (1 - 1 / d) = 1 by field_simp [hd_pos.ne', hd1.ne'],
      Real.rpow_one] at hp
    exact hp
  have hmid_lo : (1 / 3 : ℝ) ^ (1 - 1 / d) * n_s ^ (1 - 1 / d) * L ≤ (n : ℝ) := by
    have h1 : (1 / 3 : ℝ) ^ (1 - 1 / d) * n_s ^ (1 - 1 / d) ≤ (n : ℝ) / L := by
      have hmul := mul_le_mul_of_nonneg_left hns_pow_hi
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3) (1 - 1 / d))
      calc
        (1 / 3 : ℝ) ^ (1 - 1 / d) * n_s ^ (1 - 1 / d)
          ≤ (1 / 3 : ℝ) ^ (1 - 1 / d) * ((3 : ℝ) ^ (1 - 1 / d) * ((n : ℝ) / L)) := hmul
        _ = ((1 / 3 : ℝ) * (3 : ℝ)) ^ (1 - 1 / d) * ((n : ℝ) / L) := by
            rw [← mul_assoc, ← Real.mul_rpow (by norm_num) (by norm_num)]
        _ = (n : ℝ) / L := by norm_num
    rw [mul_assoc, ← mul_assoc _ (n_s ^ (1 - 1 / d)) L, ← le_div_iff₀ hL_pos]
    exact h1
  have hmid_hi : (n : ℝ) ≤ (4 / 3 : ℝ) ^ (1 - 1 / d) * n_s ^ (1 - 1 / d) * L := by
    have h1 : (n : ℝ) / L ≤ (4 / 3 : ℝ) ^ (1 - 1 / d) * n_s ^ (1 - 1 / d) := by
      have hmul := mul_le_mul_of_nonneg_left hns_pow_lo
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 3) (1 - 1 / d))
      calc
        (n : ℝ) / L
          = ((4 / 3 : ℝ) * (3 / 4 : ℝ)) ^ (1 - 1 / d) * ((n : ℝ) / L) := by norm_num
        _ = (4 / 3 : ℝ) ^ (1 - 1 / d) * ((3 / 4 : ℝ) ^ (1 - 1 / d) * ((n : ℝ) / L)) := by
            rw [Real.mul_rpow (by norm_num) (by norm_num), mul_assoc]
        _ ≤ (4 / 3 : ℝ) ^ (1 - 1 / d) * n_s ^ (1 - 1 / d) := hmul
    rw [div_le_iff₀ hL_pos] at h1
    linarith
  have hn_le_ns : (n : ℝ) ≤ n_s := by
    dsimp only [n_s]
    nlinarith [hn_pos, hk2R]
  have hns_posR : 0 < n_s := by linarith
  have hlog_lo : L ≤ Real.logb 2 n_s :=
    Real.logb_le_logb_of_le (by norm_num) hn_pos hn_le_ns
  have hlog_hi : Real.logb 2 n_s ≤ (1 + d / (d - 1)) * L := by
    have hns_le_3n : n_s ≤ 3 * (n : ℝ) ^ (d / (d - 1)) := by
      have hdiv_le : ((n : ℝ) / L) ^ (d / (d - 1)) ≤ (n : ℝ) ^ (d / (d - 1)) :=
        Real.rpow_le_rpow (by positivity) (div_le_self hn_pos.le hL1) (by positivity)
      calc
        n_s ≤ 3 * (n : ℝ) * x_n := hns_R_hi
        _ = 3 * ((n : ℝ) / L) ^ (d / (d - 1)) := by rw [mul_assoc, hnx_eq]
        _ ≤ 3 * (n : ℝ) ^ (d / (d - 1)) := mul_le_mul_of_nonneg_left hdiv_le (by norm_num)
    have hlog3n := Real.logb_le_logb_of_le (b := 2) (by norm_num) hns_posR hns_le_3n
    rw [Real.logb_mul (by norm_num) (Real.rpow_pos_of_pos hn_pos _).ne',
      Real.logb_rpow_eq_mul_logb_of_pos hn_pos] at hlog3n
    have hlog3_le : Real.logb 2 3 ≤ L :=
      Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n))
    linarith
  have hL_ge_frac : ((d - 1) / (2 * d - 1)) * Real.logb 2 n_s ≤ L := by
    have hcoef : (1 + d / (d - 1)) = (2 * d - 1) / (d - 1) := by field_simp [hd1.ne']; ring
    rw [hcoef] at hlog_hi
    have h2d1 : 0 < 2 * d - 1 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hlog_hi (by positivity : 0 ≤ (d - 1) / (2 * d - 1))
    calc
      ((d - 1) / (2 * d - 1)) * Real.logb 2 n_s
        ≤ ((d - 1) / (2 * d - 1)) * (((2 * d - 1) / (d - 1)) * L) := hmul
      _ = ((d - 1) / (2 * d - 1) * ((2 * d - 1) / (d - 1))) * L := by ring
      _ = L := by rw [div_mul_div_cancel₀ h2d1.ne', div_self hd1.ne', one_mul]
  refine ⟨?_, ?_⟩
  · calc
      C₁ * n_s ^ (1 - 1 / d) * Real.logb 2 n_s
        = (1 / 3 : ℝ) ^ (1 - 1 / d) * n_s ^ (1 - 1 / d) *
            (((d - 1) / (2 * d - 1)) * Real.logb 2 n_s) := by
            dsimp only [C₁]; ring
      _ ≤ (1 / 3 : ℝ) ^ (1 - 1 / d) * n_s ^ (1 - 1 / d) * L :=
            mul_le_mul_of_nonneg_left hL_ge_frac (by positivity)
      _ ≤ (n : ℝ) := hmid_lo
  · calc
      (n : ℝ) ≤ C₂ * n_s ^ (1 - 1 / d) * L := hmid_hi
      _ ≤ C₂ * n_s ^ (1 - 1 / d) * Real.logb 2 n_s :=
            mul_le_mul_of_nonneg_left hlog_lo (by positivity)

private noncomputable def seqOrder (d : ℝ) (N : ℕ) : ℕ → ℕ
  | 0 => 2 * max N 2
  | j + 1 => 2 * max N (subdivOrder (seqOrder d N j) (subdivLength d (seqOrder d N j)) + 1)

private lemma seqOrder_even (d : ℝ) (N j : ℕ) : Even (seqOrder d N j) := by
  cases j with
  | zero => exact ⟨max N 2, by simp [seqOrder, two_mul]⟩
  | succ j =>
    exact ⟨max N (subdivOrder (seqOrder d N j) (subdivLength d (seqOrder d N j)) + 1),
      by simp [seqOrder, two_mul]⟩

private lemma seqOrder_ge (d : ℝ) (N j : ℕ) : N ≤ seqOrder d N j := by
  cases j <;> simp [seqOrder] <;> omega

private lemma seqOrder_gt_prev (d : ℝ) (N j : ℕ) :
    subdivOrder (seqOrder d N j) (subdivLength d (seqOrder d N j)) < seqOrder d N (j + 1) := by
  simp only [seqOrder]
  omega

/-- **Theorem `large-sep-poly-growth` (`arxiv_v1.tex:491`)**:
For every real `d > 1`, there exist constants `C ≥ 1` and `c > 0` and an infinite family
`{G_j}_{j ∈ ℕ}` of finite graphs with strictly increasing vertex counts such that every `G_j`
has degree-`d` polynomial growth with constant `C`, and every `(2 / 3)`-balanced separation `(A, B)`
of `G_j` has order `|A ∩ B| ≥ c |V(G_j)|^(1 - 1/d) log_2 |V(G_j)|`. -/
theorem large_sep_poly_growth {d : ℝ} (hd : 1 < d) :
    ∃ (C c : ℝ), 1 ≤ C ∧ 0 < c ∧
      ∃ (V : ℕ → Type) (_ : ∀ j, Fintype (V j)) (G : ∀ j, SimpleGraph (V j)),
        StrictMono (fun j ↦ Fintype.card (V j)) ∧
        (∀ j : ℕ, (G j).HasPolynomialGrowth d C) ∧
        ∀ (j : ℕ) (A B : Set (V j)),
          (G j).IsBalancedSeparation (2 / 3) A B →
          c * (Fintype.card (V j) : ℝ) ^ (1 - 1 / d) *
            Real.logb 2 (Fintype.card (V j) : ℝ) ≤ ((A ∩ B).ncard : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := SimpleGraph.exists_cubic_three_twentieths_edgeExpander
  obtain ⟨C₀, _, N₂, hpoly⟩ := poly_growth hd
  obtain ⟨C₁, _, hC₁_pos, _, N₃, hord⟩ := expander_subdiv_order hd
  obtain ⟨N₁, hN₁_4, hN₁⟩ := exists_N1_bound hd
  let N := max N₀ (max N₂ (max N₃ N₁))
  let C := max C₀ 1
  let c := C₁ / 126
  have hC_ge1 : 1 ≤ C := le_max_right _ _
  have hc_pos : 0 < c := by positivity
  let nSeq : ℕ → ℕ := seqOrder d N
  have hexp_family : ∀ j : ℕ,
      ∃ (H : SimpleGraph (Fin (nSeq j))) (_ : DecidableRel H.Adj),
        H.IsRegularOfDegree 3 ∧ H.IsEdgeExpander (3 / 20) := fun j ↦
    hN₀ (nSeq j) ((le_max_left _ _).trans (seqOrder_ge d N j)) (seqOrder_even d N j)
  let H : ∀ j : ℕ, SimpleGraph (Fin (nSeq j)) := fun j ↦ (hexp_family j).choose
  let _ : ∀ j : ℕ, DecidableRel (H j).Adj := fun j ↦ (hexp_family j).choose_spec.choose
  have hH_reg : ∀ j : ℕ, (H j).IsRegularOfDegree 3 := fun j ↦
    (hexp_family j).choose_spec.choose_spec.1
  have hH_exp : ∀ j : ℕ, (H j).IsEdgeExpander (3 / 20) := fun j ↦
    (hexp_family j).choose_spec.choose_spec.2
  let k : ℕ → ℕ := fun j ↦ subdivLength d (nSeq j)
  let V : ℕ → Type := fun j ↦ Fin (nSeq j) ⊕ Σ _ : (H j).edgeFinset, Fin (k j - 1)
  let G : ∀ j : ℕ, SimpleGraph (V j) := fun j ↦ (H j).uniformSubdivision (k j)
  have hcardV : ∀ j : ℕ, Fintype.card (V j) = subdivOrder (nSeq j) (k j) := fun j ↦ by
    dsimp only [V]
    rw [card_uniformSubdivision_eq_subdivOrder (hH_reg j) (k j), Fintype.card_fin]
  have hk_ge2 : ∀ j : ℕ, 2 ≤ k j := fun j ↦ by
    have hn1 : N₁ ≤ nSeq j :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans
        (seqOrder_ge d N j)
    exact subdivLength_ge_two hd (hN₁ (nSeq j) hn1)
  have hk_ge1 : ∀ j : ℕ, 1 ≤ k j := fun j ↦ by have := hk_ge2 j; omega
  refine ⟨C, c, hC_ge1, hc_pos, V, fun _ ↦ inferInstance, G, ?_, ?_, ?_⟩
  · refine strictMono_nat_of_lt_succ fun j ↦ ?_
    rw [hcardV j, hcardV (j + 1)]
    have hgt := seqOrder_gt_prev d N j
    have hge : nSeq (j + 1) ≤ subdivOrder (nSeq (j + 1)) (k (j + 1)) := by
      simp only [subdivOrder_def]; omega
    exact lt_of_lt_of_le hgt hge
  · intro j
    have hn2 : N₂ ≤ Fintype.card (Fin (nSeq j)) := by
      rw [Fintype.card_fin]
      exact ((le_max_left _ _).trans (le_max_right _ _)).trans (seqOrder_ge d N j)
    have hpg := hpoly (H j) hn2 (hH_reg j)
    rw [Fintype.card_fin] at hpg
    exact hpg.mono fun r _ ↦ mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · intro j A B hsep
    have hdv := (hH_exp j).balancedSeparation_uniformSubdivision_le
      (by norm_num : (0 : ℝ) < 3 / 20) (hH_reg j) (hk_ge1 j) hsep
    have hden_eq :
        3 * (1 + 3 * ((k j - 1 : ℕ) : ℝ) / 2) * (6 / (3 / 20 : ℝ) + 2) =
          126 * (1 + 3 * ((k j - 1 : ℕ) : ℝ) / 2) := by
      ring
    have hV_cast_subdiv : (Fintype.card (V j) : ℝ) =
        (nSeq j : ℝ) + 3 * (nSeq j : ℝ) / 2 * ((k j : ℝ) - 1) := by
      rw [hcardV j, subdivOrder_cast_eq (seqOrder_even d N j) (hk_ge1 j)]
    have hV_cast : (Fintype.card (V j) : ℝ) =
        (nSeq j : ℝ) * (1 + 3 * ((k j - 1 : ℕ) : ℝ) / 2) := by
      rw [hV_cast_subdiv, Nat.cast_sub (hk_ge1 j)]
      ring
    have hdv_simp : (nSeq j : ℝ) / 126 ≤ ((A ∩ B).ncard : ℝ) := by
      have h1 : (Fintype.card (V j) : ℝ) /
          (3 * (1 + 3 * ((k j - 1 : ℕ) : ℝ) / 2) * (6 / (3 / 20 : ℝ) + 2)) =
          (nSeq j : ℝ) / 126 := by
        rw [hden_eq, hV_cast]
        have hpos : 0 < 1 + 3 * ((k j - 1 : ℕ) : ℝ) / 2 := by positivity
        field_simp [hpos.ne']
      exact h1 ▸ hdv
    have hn3 : N₃ ≤ nSeq j :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans
        (seqOrder_ge d N j)
    have hord_lo :
        C₁ * ((nSeq j : ℝ) + 3 * (nSeq j : ℝ) / 2 * ((k j : ℝ) - 1)) ^ (1 - 1 / d) *
          Real.logb 2 ((nSeq j : ℝ) + 3 * (nSeq j : ℝ) / 2 * ((k j : ℝ) - 1)) ≤ (nSeq j : ℝ) :=
      (hord (nSeq j) hn3).1
    rw [← hV_cast_subdiv] at hord_lo
    calc
      c * (Fintype.card (V j) : ℝ) ^ (1 - 1 / d) * Real.logb 2 (Fintype.card (V j) : ℝ)
        = (C₁ * (Fintype.card (V j) : ℝ) ^ (1 - 1 / d) *
            Real.logb 2 (Fintype.card (V j) : ℝ)) / 126 := by
            dsimp only [c]; ring
      _ ≤ (nSeq j : ℝ) / 126 := div_le_div_of_nonneg_right hord_lo (by norm_num)
      _ ≤ ((A ∩ B).ncard : ℝ) := hdv_simp

end GrowthAndOrder

end Papers.arxiv_2608_04659
