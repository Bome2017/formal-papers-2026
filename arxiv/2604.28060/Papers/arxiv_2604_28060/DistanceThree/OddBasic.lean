module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen He, Nika Salia, Casey Tompkins, Xiutao
   Zhu, "Turán-Type Extremal Results for Distance-$k$ Graphs", arXiv:2604.28060,
   https://arxiv.org/abs/2604.28060. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_28060.DistanceThree.Basic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2604_28060.DistanceThree.EvenCase1
import Papers.arxiv_2604_28060.DistanceThree.EvenCase21
import Papers.arxiv_2604_28060.DistanceThree.EvenCase23

/-!
# Triangle-Free Distance-Three Graphs: Even Assembly and Odd-Order Foundations

Assembles the even-order Turán bound for triangle-free distance-three graphs and develops the
foundational lemmas for odd order `n ≥ 19` under standard Lean axioms:

- `card_edgeFinset_distGraph_three_le_of_even`: combines Cases 1, 2.1, 2.2, and 2.3 to prove
  `#(G.distGraph 3).edgeFinset ≤ (n - 2)² / 4` for all even `n ≥ 18`.
- `max_deg_eq_half_sub_three_of_odd`: via non-adjacent vertex duplication of a maximum-degree
  vertex, proves `2 * Δ = n - 3` for any counterexample of odd order `n ≥ 19`, and derives
  `odd_partition_params` together with the odd edge-counting bounds `claim_2_1_odd_Y` and
  `claim_2_1_odd_X`.
- `claim_odd1`: proves `N_G(w) \ {w'} ⊈ N_G(w')` for all distinct `w, w'` by vertex deletion and
  reduction to the even bound on `n - 1` vertices.
- `claim_odd2`: analyzes any shortest `v`–`u` path `v - w₁ - w₂ - u` and the remaining vertex
  `w₃`, showing `vw₃, uw₃ ∉ E(G)`, exhibiting private neighbors `v' ∈ X` and `u' ∈ Y` adjacent to
  `w₃`, and deducing the `|Xᵢ| = (n - 5) / 2` and `|Yᵢ| = (n - 5) / 2` identifications.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2604_28060

/-! ## Section 1: Even-Order Assembly -/

/-- For every graph `G` on an even number `n ≥ 18` of vertices whose distance-3 graph is
triangle-free, `#(G.distGraph 3).edgeFinset ≤ (n - 2)² / 4`. -/
theorem card_edgeFinset_distGraph_three_le_of_even {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel (G.distGraph 3).Adj] (hn : 18 ≤ Fintype.card V) (heven : Even (Fintype.card V))
    (hcf : (G.distGraph 3).CliqueFree 3) :
    #(G.distGraph 3).edgeFinset ≤ (Fintype.card V - 2) ^ 2 / 4 := by
  let _ := Classical.decEq V
  by_contra hlt
  have he : (Fintype.card V - 2) ^ 2 / 4 + 1 ≤ #(G.distGraph 3).edgeFinset := by omega
  obtain ⟨v, u, v₁, v₂, v₃, hmax, _, huY, _, _, h12, h13, h23, _, hXV, hYV, hcov, hord12, hord23⟩ :=
    exists_distThree_partition G hcf (by omega) he
  by_cases hX3 : 1 ≤ #((G.distGraph 3).neighborFinset v₃ ∩ (G.distGraph 3).neighborFinset u)
  · exact even_case1_contradiction G hcf hn heven he hmax huY h12 h13 h23 hXV hYV hcov
      hord12 hord23 hX3
  · have hX3z : #((G.distGraph 3).neighborFinset v₃ ∩ (G.distGraph 3).neighborFinset u) = 0 := by
      omega
    obtain ⟨hX1pos, hX2pos, h12n⟩ := even_case2_setup G hcf hn heven he hmax huY h12 h13 h23
      hXV hYV hcov hord12 hX3z
    by_cases hY1 : 1 ≤ #((G.distGraph 3).neighborFinset v₁ ∩ (G.distGraph 3).neighborFinset v)
    · by_cases hY2 : 1 ≤ #((G.distGraph 3).neighborFinset v₂ ∩ (G.distGraph 3).neighborFinset v)
      · exact even_case23_contradiction G hcf hn heven he hmax huY h12 h13 h23 hXV hYV hcov
          hord12 hX3z h12n hY1 hY2
      · exact even_case21_symm_contradiction G hcf hn heven he hmax huY h12 h13 h23 hXV hYV hcov
          hX1pos hX3z h12n hY1 (by omega)
    · by_cases hY2 : 1 ≤ #((G.distGraph 3).neighborFinset v₂ ∩ (G.distGraph 3).neighborFinset v)
      · exact even_case21_contradiction G hcf hn heven he hmax huY h12 h13 h23 hXV hYV hcov
          hX2pos hX3z h12n hY2 (by omega)
      · exact even_case22_contradiction G hcf he hmax huY h12 h13 h23 hXV hYV hcov
          h12n (by omega) (by omega)

/-! ## Section 2: Vertex Duplication and Odd-Order Parameters -/

private def dupCollapse {V : Type*} (v : V) : Option V → V := fun x ↦ x.getD v

private def dupGraph {V : Type*} (G : SimpleGraph V) (v : V) : SimpleGraph (Option V) :=
  G.comap (dupCollapse v)

private def dupSwap {V : Type*} [DecidableEq V] (v : V) : Option V → Option V
  | none => some v
  | some a => if a = v then none else some a

private theorem dupCollapse_dupSwap {V : Type*} [DecidableEq V] (v : V) (x : Option V) :
    dupCollapse v (dupSwap v x) = dupCollapse v x := by
  cases x with
  | none => rfl
  | some a =>
    dsimp [dupSwap, dupCollapse]
    split_ifs with h
    · exact h.symm
    · rfl

private theorem edist_le_of_hom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (a b : V) : H.edist (f a) (f b) ≤ G.edist a b := by
  cases h : G.edist a b with
  | top => exact le_top
  | coe n =>
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_eq_coe h
    simpa [hp] using (p.map f).edist_le

private theorem dupGraph_edist_some_some {V : Type*} (G : SimpleGraph V) (v a b : V) :
    (dupGraph G v).edist (some a) (some b) = G.edist a b := by
  let fCol : dupGraph G v →g G := ⟨dupCollapse v, fun h ↦ h⟩
  let fSome : G →g dupGraph G v := ⟨some, fun h ↦ h⟩
  exact le_antisymm (edist_le_of_hom fSome a b) (edist_le_of_hom fCol (some a) (some b))

private theorem dupGraph_edist_none_some {V : Type*} (G : SimpleGraph V)
    {v w : V} (hw : w ≠ v) :
    (dupGraph G v).edist none (some w) = G.edist v w := by
  let _ := Classical.decEq V
  let fSwap : dupGraph G v →g dupGraph G v :=
    ⟨dupSwap v, fun {x y} h ↦ by change G.Adj _ _; rwa [dupCollapse_dupSwap, dupCollapse_dupSwap]⟩
  have hle1 : (dupGraph G v).edist (some v) (some w) ≤ (dupGraph G v).edist none (some w) := by
    have := edist_le_of_hom fSwap none (some w)
    simpa [fSwap, dupSwap, hw] using this
  have hle2 : (dupGraph G v).edist none (some w) ≤ (dupGraph G v).edist (some v) (some w) := by
    have := edist_le_of_hom fSwap (some v) (some w)
    simpa [fSwap, dupSwap, hw] using this
  rw [le_antisymm hle2 hle1, dupGraph_edist_some_some]

private theorem dupGraph_edist_none_some_self_ne_three {V : Type*} (G : SimpleGraph V) (v : V) :
    (dupGraph G v).edist none (some v) ≠ 3 := by
  intro h3
  obtain ⟨x, _, hnx, _, _, _, _, _, _⟩ := exists_path_of_edist_eq_three h3
  have hxv : (dupGraph G v).Adj x (some v) := by
    change G.Adj (dupCollapse v x) v
    exact hnx.symm
  have hle : (dupGraph G v).edist none (some v) ≤ 2 := edist_le_two_of_adj_adj hnx hxv
  rw [h3] at hle
  exact absurd hle (by decide)

private theorem dupGraph_distGraph_three_adj {V : Type*} (G : SimpleGraph V)
    (v : V) (x y : Option V) :
    ((dupGraph G v).distGraph 3).Adj x y ↔
      (G.distGraph 3).Adj (dupCollapse v x) (dupCollapse v y) := by
  cases x with
  | none =>
    cases y with
    | none => simp [dupCollapse]
    | some b =>
      dsimp [dupCollapse]
      by_cases hb : b = v
      · subst hb
        simp [SimpleGraph.distGraph_adj, dupGraph_edist_none_some_self_ne_three G b]
      · simp only [SimpleGraph.distGraph_adj, ne_eq, reduceCtorEq, not_false_eq_true, true_and,
          dupGraph_edist_none_some G hb, Ne.symm hb]
  | some a =>
    cases y with
    | none =>
      dsimp [dupCollapse]
      by_cases ha : a = v
      · subst ha
        simp [SimpleGraph.distGraph_adj, SimpleGraph.edist_comm,
          dupGraph_edist_none_some_self_ne_three G a]
      · simp only [SimpleGraph.distGraph_adj, ne_eq, reduceCtorEq, not_false_eq_true, true_and,
          SimpleGraph.edist_comm (u := some a) (v := none), dupGraph_edist_none_some G ha,
          SimpleGraph.edist_comm (u := a) (v := v), ha]
    | some b =>
      simp [SimpleGraph.distGraph_adj, dupCollapse, dupGraph_edist_some_some]

private theorem dupGraph_distGraph_three_cliqueFree {V : Type*} (G : SimpleGraph V)
    (v : V) (hcf : (G.distGraph 3).CliqueFree 3) :
    ((dupGraph G v).distGraph 3).CliqueFree 3 := by
  let _ := Classical.decEq V
  intro s hs
  refine hcf (s.image (dupCollapse v)) ⟨?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    have hxy : x ≠ y := fun h ↦ hab (congrArg (dupCollapse v) h)
    exact (dupGraph_distGraph_three_adj G v x y).mp (hs.1 hx hy hxy)
  · rw [Finset.card_image_of_injOn, hs.2]
    intro x hx y hy hcol
    by_contra hne
    have hadj := (dupGraph_distGraph_three_adj G v x y).mp (hs.1 hx hy hne)
    rw [hcol] at hadj
    exact hadj.ne rfl

private theorem dupGraph_distGraph_three_card_edges {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel (G.distGraph 3).Adj] (v : V)
    [DecidableRel ((dupGraph G v).distGraph 3).Adj] :
    #((dupGraph G v).distGraph 3).edgeFinset =
      #(G.distGraph 3).edgeFinset + (G.distGraph 3).degree v := by
  let _ := Classical.decEq V
  have hdeg_none : ((dupGraph G v).distGraph 3).degree none = (G.distGraph 3).degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have heq : ((dupGraph G v).distGraph 3).neighborFinset none =
        ((G.distGraph 3).neighborFinset v).image some := by
      ext x
      cases x with
      | none => simp
      | some w =>
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, Option.some.injEq,
          exists_eq_right, dupGraph_distGraph_three_adj, dupCollapse, Option.getD_none,
          Option.getD_some]
    rw [heq, Finset.card_image_of_injective _ (Option.some_injective V)]
  have hdeg_some : ∀ a : V, ((dupGraph G v).distGraph 3).degree (some a) =
      (G.distGraph 3).degree a + if (G.distGraph 3).Adj a v then 1 else 0 := fun a ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    by_cases hav : (G.distGraph 3).Adj a v
    · have heq : ((dupGraph G v).distGraph 3).neighborFinset (some a) =
          insert none (((G.distGraph 3).neighborFinset a).image some) := by
        ext x
        cases x with
        | none =>
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, true_or,
            dupGraph_distGraph_three_adj, dupCollapse, Option.getD_some, Option.getD_none, hav]
        | some w =>
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, reduceCtorEq,
            Finset.mem_image, Option.some.injEq, exists_eq_right, false_or,
            dupGraph_distGraph_three_adj, dupCollapse, Option.getD_some]
      rw [heq, Finset.card_insert_of_notMem (by simp),
        Finset.card_image_of_injective _ (Option.some_injective V),
        ite_eq_left_iff.mpr fun h ↦ absurd hav h]
    · have heq : ((dupGraph G v).distGraph 3).neighborFinset (some a) =
          ((G.distGraph 3).neighborFinset a).image some := by
        ext x
        cases x with
        | none =>
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, reduceCtorEq, and_false,
            exists_false, dupGraph_distGraph_three_adj, dupCollapse, Option.getD_some,
            Option.getD_none, hav]
        | some w =>
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, Option.some.injEq,
            exists_eq_right, dupGraph_distGraph_three_adj, dupCollapse, Option.getD_some]
      rw [heq, Finset.card_image_of_injective _ (Option.some_injective V),
        ite_eq_right_iff.mpr fun h ↦ absurd h hav, add_zero]
  have hsum_v : ∑ a : V, (if (G.distGraph 3).Adj a v then 1 else 0) = (G.distGraph 3).degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_filter]
    congr 1; ext a; simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
  have h2 := SimpleGraph.sum_degrees_eq_twice_card_edges ((dupGraph G v).distGraph 3)
  rw [Fintype.sum_option, hdeg_none] at h2
  simp_rw [hdeg_some, Finset.sum_add_distrib, SimpleGraph.sum_degrees_eq_twice_card_edges, hsum_v]
    at h2
  omega

/-- For any graph `G` on an odd number `n ≥ 19` of vertices whose triangle-free distance-3 graph
has at least `⌊(n - 2)² / 4⌋ + 1` edges, every vertex `v` of maximum degree in `G.distGraph 3`
satisfies `2 * d_{G₃}(v) = n - 3`. -/
theorem max_deg_eq_half_sub_three_of_odd {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel (G.distGraph 3).Adj] (hn : 19 ≤ Fintype.card V) (hodd : Odd (Fintype.card V))
    (hcf : (G.distGraph 3).CliqueFree 3)
    (he : (Fintype.card V - 2) ^ 2 / 4 + 1 ≤ #(G.distGraph 3).edgeFinset)
    {v : V} (hmax : ∀ w, (G.distGraph 3).degree w ≤ (G.distGraph 3).degree v) :
    2 * (G.distGraph 3).degree v = Fintype.card V - 3 := by
  let _ := Classical.decEq V
  let _ : DecidableRel ((dupGraph G v).distGraph 3).Adj :=
    fun x y ↦ decidable_of_iff' _ (dupGraph_distGraph_three_adj G v x y)
  obtain ⟨v', _, hΔlo, _⟩ := exists_max_deg_distGraph_three G (by omega) he
  have hge : Fintype.card V - 3 ≤ 2 * (G.distGraph 3).degree v := hΔlo.trans (by
    have := hmax v'; omega)
  obtain ⟨k, hk⟩ := hodd
  have hcard_opt : Fintype.card (Option V) = 2 * k + 2 := by
    rw [Fintype.card_option]; omega
  have heven_opt : Even (Fintype.card (Option V)) := ⟨k + 1, by omega⟩
  have hle_even := card_edgeFinset_distGraph_three_le_of_even (dupGraph G v)
    (by omega) heven_opt (dupGraph_distGraph_three_cliqueFree G v hcf)
  rw [dupGraph_distGraph_three_card_edges G v, hcard_opt] at hle_even
  have hsq_opt : (2 * k + 2 - 2) ^ 2 / 4 = k ^ 2 := by
    have : (2 * k + 2 - 2) ^ 2 = 4 * k ^ 2 := by rw [show 2 * k + 2 - 2 = 2 * k by omega]; ring
    rw [this, Nat.mul_div_cancel_left _ (by omega)]
  have hsq_odd : (Fintype.card V - 2) ^ 2 / 4 = k * (k - 1) := by
    have : (Fintype.card V - 2) ^ 2 = 4 * (k * (k - 1)) + 1 := by
      zify [show 2 ≤ Fintype.card V by omega, show 1 ≤ k by omega]
      rw [show (Fintype.card V : ℤ) = 2 * k + 1 by omega]; ring
    rw [this]; omega
  rw [hsq_opt] at hle_even
  rw [hsq_odd] at he
  have hk_sq : k * (k - 1) + k = k ^ 2 := by
    zify [show 1 ≤ k by omega]; ring
  omega

/-- Every vertex of a triangle-free distance-3 graph on odd `n ≥ 19` vertices with at least
`⌊(n - 2)² / 4⌋ + 1` edges has degree at most `(n - 3) / 2`. -/
theorem deg_distGraph_three_le_half_sub_three_of_odd {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel (G.distGraph 3).Adj] (hn : 19 ≤ Fintype.card V) (hodd : Odd (Fintype.card V))
    (hcf : (G.distGraph 3).CliqueFree 3)
    (he : (Fintype.card V - 2) ^ 2 / 4 + 1 ≤ #(G.distGraph 3).edgeFinset) (w : V) :
    (G.distGraph 3).degree w ≤ (Fintype.card V - 3) / 2 := by
  obtain ⟨v, hmax, _, _⟩ := exists_max_deg_distGraph_three G (by omega) he
  have hΔ := max_deg_eq_half_sub_three_of_odd G hn hodd hcf he hmax
  have := hmax w
  omega

/-- Canonical odd-order partition parameters for a triangle-free distance-3 graph on odd `n ≥ 19`
vertices with at least `⌊(n - 2)² / 4⌋ + 1` edges: produces `v, u, v₁, v₂, v₃` with
`#X = #Y = (n - 3) / 2`, `#X₁ ≥ #X₂ ≥ #X₃`, and edge surplus at least `(n - 1) / 2`. -/
theorem odd_partition_params {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel (G.distGraph 3).Adj] (hcf : (G.distGraph 3).CliqueFree 3)
    (hn : 19 ≤ Fintype.card V) (hodd : Odd (Fintype.card V))
    (he : (Fintype.card V - 2) ^ 2 / 4 + 1 ≤ #(G.distGraph 3).edgeFinset) :
    ∃ v u v₁ v₂ v₃ : V,
      (∀ w, (G.distGraph 3).degree w ≤ (G.distGraph 3).degree v) ∧
      2 * (G.distGraph 3).degree v = Fintype.card V - 3 ∧
      u ∈ (G.distGraph 3).neighborFinset v ∧
      #((G.distGraph 3).neighborFinset u) = (Fintype.card V - 3) / 2 ∧
      #((G.distGraph 3).neighborFinset v) = (Fintype.card V - 3) / 2 ∧
      (∀ y ∈ (G.distGraph 3).neighborFinset v,
        (G.distGraph 3).degree y ≤ #((G.distGraph 3).neighborFinset u)) ∧
      (∀ x ∈ (G.distGraph 3).neighborFinset u,
        (G.distGraph 3).degree x ≤ #((G.distGraph 3).neighborFinset v)) ∧
      v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
      Disjoint ((G.distGraph 3).neighborFinset u) ((G.distGraph 3).neighborFinset v) ∧
      Disjoint ((G.distGraph 3).neighborFinset u) {v₁, v₂, v₃} ∧
      Disjoint ((G.distGraph 3).neighborFinset v) {v₁, v₂, v₃} ∧
      (G.distGraph 3).neighborFinset u ∪ (G.distGraph 3).neighborFinset v ∪
        {v₁, v₂, v₃} = Finset.univ ∧
      #((G.distGraph 3).neighborFinset v₂ ∩ (G.distGraph 3).neighborFinset u) ≤
        #((G.distGraph 3).neighborFinset v₁ ∩ (G.distGraph 3).neighborFinset u) ∧
      #((G.distGraph 3).neighborFinset v₃ ∩ (G.distGraph 3).neighborFinset u) ≤
        #((G.distGraph 3).neighborFinset v₂ ∩ (G.distGraph 3).neighborFinset u) ∧
      #((G.distGraph 3).neighborFinset v) * #((G.distGraph 3).neighborFinset u) +
        (Fintype.card V - 1) / 2 ≤ #(G.distGraph 3).edgeFinset := by
  obtain ⟨v, u, v₁, v₂, v₃, hmax, _, huY, hXcard, hYdeg, h12, h13, h23, hXY, hXV, hYV, hcov,
    hord12, hord23⟩ := exists_distThree_partition G hcf (by omega) he
  have hΔ := max_deg_eq_half_sub_three_of_odd G hn hodd hcf he hmax
  have hYv : #((G.distGraph 3).neighborFinset v) = (Fintype.card V - 3) / 2 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
  have hXu : #((G.distGraph 3).neighborFinset u) = (Fintype.card V - 3) / 2 := by omega
  have hsurp : #((G.distGraph 3).neighborFinset v) * #((G.distGraph 3).neighborFinset u) +
      (Fintype.card V - 1) / 2 ≤ #(G.distGraph 3).edgeFinset := by
    have hs := surplus_ge_half_pred (n := Fintype.card V) (Δ := (G.distGraph 3).degree v)
      (by omega) hΔ
    rw [← hXcard, ← SimpleGraph.card_neighborFinset_eq_degree] at hs
    exact hs.trans he
  refine ⟨v, u, v₁, v₂, v₃, hmax, hΔ, huY, hXu, hYv, fun y hy ↦ by have := hYdeg y hy; omega,
    fun x _ ↦ by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hmax x,
    h12, h13, h23, hXY, hXV, hYV, hcov, hord12, hord23, hsurp⟩

/-- Odd-order edge-counting inequality summing over `Y` (surplus `(n - 1) / 2`). -/
theorem claim_2_1_odd_Y {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {X Y : Finset V} {v₁ v₂ v₃ : V}
    (hcf : H.CliqueFree 3) (hn : 3 ≤ Fintype.card V) (hodd : Odd (Fintype.card V))
    (he : (Fintype.card V - 2) ^ 2 / 4 + 1 ≤ #H.edgeFinset)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hXY : Disjoint X Y) (hXV : Disjoint X {v₁, v₂, v₃}) (hYV : Disjoint Y {v₁, v₂, v₃})
    (hcov : X ∪ Y ∪ {v₁, v₂, v₃} = Finset.univ)
    (hXind : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ¬ H.Adj x₁ x₂)
    (hYind : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ¬ H.Adj y₁ y₂)
    (hXcard : #X = (Fintype.card V - 3) / 2) (hYcard : #Y = (Fintype.card V - 3) / 2)
    (hYdeg : ∀ y ∈ Y, H.degree y ≤ #X) :
    (((Fintype.card V - 1) / 2 : ℕ) : ℤ) ≤
      (countExact H Y v₁ v₂ v₃ {0, 1, 2} : ℤ) * min (-((#((H.neighborFinset v₁ ∩ X) ∪
        (H.neighborFinset v₂ ∩ X) ∪ (H.neighborFinset v₃ ∩ X)) : ℤ)) + 3) 0 +
      (countExact H Y v₁ v₂ v₃ {0, 1} : ℤ) *
        min (-((#((H.neighborFinset v₁ ∩ X) ∪ (H.neighborFinset v₂ ∩ X)) : ℤ)) + 2) 0 +
      (countExact H Y v₁ v₂ v₃ {0, 2} : ℤ) *
        min (-((#((H.neighborFinset v₁ ∩ X) ∪ (H.neighborFinset v₃ ∩ X)) : ℤ)) + 2) 0 +
      (countExact H Y v₁ v₂ v₃ {1, 2} : ℤ) *
        min (-((#((H.neighborFinset v₂ ∩ X) ∪ (H.neighborFinset v₃ ∩ X)) : ℤ)) + 2) 0 +
      (countExact H Y v₁ v₂ v₃ {0} : ℤ) * min (-((#(H.neighborFinset v₁ ∩ X) : ℤ)) + 1) 0 +
      (countExact H Y v₁ v₂ v₃ {1} : ℤ) * min (-((#(H.neighborFinset v₂ ∩ X) : ℤ)) + 1) 0 +
      (countExact H Y v₁ v₂ v₃ {2} : ℤ) * min (-((#(H.neighborFinset v₃ ∩ X) : ℤ)) + 1) 0 +
      (#(H.neighborFinset v₁ ∩ X) : ℤ) + (#(H.neighborFinset v₂ ∩ X) : ℤ) +
      (#(H.neighborFinset v₃ ∩ X) : ℤ) + (remEdges H v₁ v₂ v₃ : ℤ) := by
  obtain ⟨k, hk⟩ := hodd
  have h2Y : 2 * #Y = Fintype.card V - 3 := by omega
  have hsurp := surplus_ge_half_pred hn h2Y
  rw [show Fintype.card V - #Y - 3 = #X by omega] at hsurp
  have hsurpZ : (#Y : ℤ) * (#X : ℤ) + (((Fintype.card V - 1) / 2 : ℕ) : ℤ) ≤ (#H.edgeFinset : ℤ) :=
    by exact_mod_cast hsurp.trans he
  have h21 := claim_2_1_Y H hcf h12 h13 h23 hXY hXV hYV hcov hXind hYind hYdeg
  linarith

/-- Odd-order edge-counting inequality summing over `X` (surplus `(n - 1) / 2`). -/
theorem claim_2_1_odd_X {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {X Y : Finset V} {v₁ v₂ v₃ : V}
    (hcf : H.CliqueFree 3) (hn : 3 ≤ Fintype.card V) (hodd : Odd (Fintype.card V))
    (he : (Fintype.card V - 2) ^ 2 / 4 + 1 ≤ #H.edgeFinset)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hXY : Disjoint X Y) (hXV : Disjoint X {v₁, v₂, v₃}) (hYV : Disjoint Y {v₁, v₂, v₃})
    (hcov : X ∪ Y ∪ {v₁, v₂, v₃} = Finset.univ)
    (hXind : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ¬ H.Adj x₁ x₂)
    (hYind : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ¬ H.Adj y₁ y₂)
    (hXcard : #X = (Fintype.card V - 3) / 2) (hYcard : #Y = (Fintype.card V - 3) / 2)
    (hXdeg : ∀ x ∈ X, H.degree x ≤ #Y) :
    (((Fintype.card V - 1) / 2 : ℕ) : ℤ) ≤
      (countExact H X v₁ v₂ v₃ {0, 1, 2} : ℤ) * min (-((#((H.neighborFinset v₁ ∩ Y) ∪
        (H.neighborFinset v₂ ∩ Y) ∪ (H.neighborFinset v₃ ∩ Y)) : ℤ)) + 3) 0 +
      (countExact H X v₁ v₂ v₃ {0, 1} : ℤ) *
        min (-((#((H.neighborFinset v₁ ∩ Y) ∪ (H.neighborFinset v₂ ∩ Y)) : ℤ)) + 2) 0 +
      (countExact H X v₁ v₂ v₃ {0, 2} : ℤ) *
        min (-((#((H.neighborFinset v₁ ∩ Y) ∪ (H.neighborFinset v₃ ∩ Y)) : ℤ)) + 2) 0 +
      (countExact H X v₁ v₂ v₃ {1, 2} : ℤ) *
        min (-((#((H.neighborFinset v₂ ∩ Y) ∪ (H.neighborFinset v₃ ∩ Y)) : ℤ)) + 2) 0 +
      (countExact H X v₁ v₂ v₃ {0} : ℤ) * min (-((#(H.neighborFinset v₁ ∩ Y) : ℤ)) + 1) 0 +
      (countExact H X v₁ v₂ v₃ {1} : ℤ) * min (-((#(H.neighborFinset v₂ ∩ Y) : ℤ)) + 1) 0 +
      (countExact H X v₁ v₂ v₃ {2} : ℤ) * min (-((#(H.neighborFinset v₃ ∩ Y) : ℤ)) + 1) 0 +
      (#(H.neighborFinset v₁ ∩ Y) : ℤ) + (#(H.neighborFinset v₂ ∩ Y) : ℤ) +
      (#(H.neighborFinset v₃ ∩ Y) : ℤ) + (remEdges H v₁ v₂ v₃ : ℤ) :=
  claim_2_1_odd_Y H hcf hn hodd he h12 h13 h23 hXY.symm hYV hXV
    (by rwa [Finset.union_comm Y X]) hYind hXind hYcard hXcard hXdeg

/-! ## Section 3: Non-Nested Neighborhoods in `G` (`claim_odd1`) -/

private theorem bypass_walk_edist_le {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {w w' : V} (hne : w ≠ w') (hsub : ∀ z, G.Adj w z → z ≠ w' → G.Adj w' z) :
    let f : V → {x : V // x ≠ w} := fun x ↦ if h : x = w then ⟨w', hne.symm⟩ else ⟨x, h⟩
    ∀ {u v : V} (p : G.Walk u v), (G.induce {x : V | x ≠ w}).edist (f u) (f v) ≤ p.length := by
  intro f
  have hf_adj : ∀ {a b : V}, G.Adj a b →
      f a = f b ∨ (G.induce {x : V | x ≠ w}).Adj (f a) (f b) := fun {a b} hab ↦ by
    by_cases ha : a = w <;> by_cases hb : b = w
    · exact absurd (ha.trans hb.symm) hab.ne
    · by_cases hbw' : b = w'
      · left; simp [f, ha, hbw']
      · right
        change G.Adj (f a).1 (f b).1
        simpa [f, ha, hb] using hsub b (ha ▸ hab) hbw'
    · by_cases haw' : a = w'
      · left; simp [f, hb, haw']
      · right
        change G.Adj (f a).1 (f b).1
        simpa [f, ha, hb] using (hsub a (hb ▸ hab).symm haw').symm
    · right
      change G.Adj (f a).1 (f b).1
      simpa [f, ha, hb] using hab
  intro u v p
  induction p with
  | nil => simp
  | cons hab p' ih =>
    rename_i a b c
    rcases hf_adj hab with heq | hadj
    · rw [heq]
      exact ih.trans (by exact_mod_cast Nat.le_succ p'.length)
    · calc (G.induce {x : V | x ≠ w}).edist (f a) (f c)
          ≤ (G.induce {x : V | x ≠ w}).edist (f a) (f b) +
              (G.induce {x : V | x ≠ w}).edist (f b) (f c) := SimpleGraph.edist_triangle
        _ ≤ 1 + p'.length :=
            add_le_add (by rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]) ih
        _ = (p'.length + 1 : ℕ) := by push_cast; rw [add_comm]

private theorem induce_ne_edist_eq {V : Type*} (G : SimpleGraph V)
    {w w' : V} (hne : w ≠ w') (hsub : ∀ z, G.Adj w z → z ≠ w' → G.Adj w' z)
    (a b : {x : V // x ≠ w}) :
    (G.induce {x : V | x ≠ w}).edist a b = G.edist a.1 b.1 := by
  let _ := Classical.decEq V
  let fVal : G.induce {x : V | x ≠ w} →g G := ⟨Subtype.val, fun h ↦ h⟩
  refine le_antisymm ?_ (edist_le_of_hom fVal a b)
  cases h : G.edist a.1 b.1 with
  | top => exact le_top
  | coe n =>
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_eq_coe h
    have hle := bypass_walk_edist_le G hne hsub p
    dsimp only at hle
    have ha : (if h : a.1 = w then ⟨w', hne.symm⟩ else ⟨a.1, h⟩) = a := by
      simp [a.2]
    have hb : (if h : b.1 = w then ⟨w', hne.symm⟩ else ⟨b.1, h⟩) = b := by
      simp [b.2]
    rw [ha, hb, hp] at hle
    exact hle

private theorem induce_ne_distGraph_three_card_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel (G.distGraph 3).Adj] {w : V}
    (G' : SimpleGraph {x : V // x ≠ w}) [DecidableRel G'.Adj]
    (hadj : ∀ a b : {x : V // x ≠ w}, G'.Adj a b ↔ (G.distGraph 3).Adj a.1 b.1) :
    #G'.edgeFinset + (G.distGraph 3).degree w = #(G.distGraph 3).edgeFinset := by
  have hdeg : ∀ a : {x : V // x ≠ w},
      G'.degree a + (if (G.distGraph 3).Adj a.1 w then 1 else 0) = (G.distGraph 3).degree a.1 := by
    intro a
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have himg : (G'.neighborFinset a).image Subtype.val =
        ((G.distGraph 3).neighborFinset a.1).erase w := by
      ext z
      simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset, Finset.mem_erase,
        Subtype.exists]
      refine ⟨fun ⟨y, hyw, hay, hyz⟩ ↦ ⟨hyz ▸ hyw, hyz ▸ (hadj a ⟨y, hyw⟩).mp hay⟩,
        fun ⟨hzw, haz⟩ ↦ ⟨z, hzw, (hadj a ⟨z, hzw⟩).mpr haz, rfl⟩⟩
    have hcard : #(G'.neighborFinset a) = #(((G.distGraph 3).neighborFinset a.1).erase w) := by
      rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
    rw [hcard]
    by_cases haw : (G.distGraph 3).Adj a.1 w
    · have hwmem : w ∈ (G.distGraph 3).neighborFinset a.1 :=
        ((G.distGraph 3).mem_neighborFinset a.1 w).mpr haw
      have hpos : 1 ≤ #((G.distGraph 3).neighborFinset a.1) := Finset.card_pos.mpr ⟨w, hwmem⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd haw h, Finset.card_erase_of_mem hwmem]; omega
    · have hwmem : w ∉ (G.distGraph 3).neighborFinset a.1 := fun h ↦
        haw (((G.distGraph 3).mem_neighborFinset a.1 w).mp h)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h haw, Finset.erase_eq_of_notMem hwmem, add_zero]
  have hsum_deg : (∑ a : {x : V // x ≠ w}, (G.distGraph 3).degree a.1) +
      (G.distGraph 3).degree w = ∑ x : V, (G.distGraph 3).degree x := by
    have hsplit := Fintype.sum_subtype_add_sum_subtype (fun x : V ↦ x ≠ w)
      (fun x ↦ (G.distGraph 3).degree x)
    have heq : ∑ x : {x : V // ¬ x ≠ w}, (G.distGraph 3).degree x.1 = (G.distGraph 3).degree w := by
      rw [Finset.sum_eq_single ⟨w, by simp⟩]
      · intro x _ hx; exact absurd (Subtype.ext (not_not.mp x.2)) hx
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [heq] at hsplit; exact hsplit
  have hsum_w : ∑ a : {x : V // x ≠ w}, (if (G.distGraph 3).Adj a.1 w then 1 else 0) =
      (G.distGraph 3).degree w := by
    have hsplit := Fintype.sum_subtype_add_sum_subtype (fun x : V ↦ x ≠ w)
      (fun x ↦ if (G.distGraph 3).Adj x w then 1 else 0)
    have hzero : ∑ x : {x : V // ¬ x ≠ w}, (if (G.distGraph 3).Adj x.1 w then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by simp [not_not.mp x.2]
    rw [hzero, add_zero] at hsplit
    rw [hsplit, ← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_filter]
    congr 1; ext x; simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
  have h1 : (∑ a : {x : V // x ≠ w}, G'.degree a) +
      ∑ a : {x : V // x ≠ w}, (if (G.distGraph 3).Adj a.1 w then 1 else 0) =
      ∑ a : {x : V // x ≠ w}, (G.distGraph 3).degree a.1 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ hdeg a
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges, hsum_w] at h1
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges] at hsum_deg
  omega

/-- For any graph `G` on an odd number `n ≥ 19` of vertices whose triangle-free distance-3 graph
has at least `⌊(n - 2)² / 4⌋ + 1` edges, no two distinct vertices `w, w'` satisfy
`N_G(w) \ {w'} ⊆ N_G(w')`. -/
theorem claim_odd1 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel (G.distGraph 3).Adj] (hn : 19 ≤ Fintype.card V) (hodd : Odd (Fintype.card V))
    (hcf : (G.distGraph 3).CliqueFree 3)
    (he : (Fintype.card V - 2) ^ 2 / 4 + 1 ≤ #(G.distGraph 3).edgeFinset)
    {w w' : V} (hne : w ≠ w') :
    ∃ z : V, G.Adj w z ∧ z ≠ w' ∧ ¬ G.Adj w' z := by
  let _ := Classical.decEq V
  by_contra hnot
  push Not at hnot
  let G' : SimpleGraph {x : V // x ≠ w} := G.induce {x : V | x ≠ w}
  have hadj : ∀ a b : {x : V // x ≠ w},
      (G'.distGraph 3).Adj a b ↔ (G.distGraph 3).Adj a.1 b.1 := fun a b ↦ by
    dsimp only [G']
    simp only [SimpleGraph.distGraph_adj, ne_eq, Subtype.ext_iff,
      induce_ne_edist_eq G hne hnot a b]
  let _ : DecidableRel (G'.distGraph 3).Adj := fun a b ↦ decidable_of_iff' _ (hadj a b)
  have hcf' : (G'.distGraph 3).CliqueFree 3 := by
    intro s hs
    refine hcf (s.image Subtype.val) ⟨?_, ?_⟩
    · intro x hx y hy hxy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      exact (hadj a b).mp (hs.1 ha hb fun h ↦ hxy (congrArg Subtype.val h))
    · rw [Finset.card_image_of_injective _ Subtype.val_injective, hs.2]
  have hcard : Fintype.card {x : V // x ≠ w} = Fintype.card V - 1 := by
    have h1 : Fintype.card {x : V // x = w} = 1 := Fintype.card_unique
    rw [Fintype.card_subtype_compl, h1]
  obtain ⟨k, hk⟩ := hodd
  have heven' : Even (Fintype.card {x : V // x ≠ w}) := ⟨k, by omega⟩
  have hle' := card_edgeFinset_distGraph_three_le_of_even G' (by omega) heven' hcf'
  have hedges := induce_ne_distGraph_three_card_edges G (G'.distGraph 3) hadj
  have hdegw := deg_distGraph_three_le_half_sub_three_of_odd G hn ⟨k, hk⟩ hcf he w
  have hsq_even : (Fintype.card {x : V // x ≠ w} - 2) ^ 2 / 4 = (k - 1) ^ 2 := by
    have : (Fintype.card {x : V // x ≠ w} - 2) ^ 2 = 4 * (k - 1) ^ 2 := by
      zify [show 2 ≤ Fintype.card {x : V // x ≠ w} by omega, show 1 ≤ k by omega]
      rw [show (Fintype.card {x : V // x ≠ w} : ℤ) = 2 * k by omega]; ring
    rw [this, Nat.mul_div_cancel_left _ (by omega)]
  have hsq_odd : (Fintype.card V - 2) ^ 2 / 4 = k * (k - 1) := by
    have : (Fintype.card V - 2) ^ 2 = 4 * (k * (k - 1)) + 1 := by
      zify [show 2 ≤ Fintype.card V by omega, show 1 ≤ k by omega]
      rw [show (Fintype.card V : ℤ) = 2 * k + 1 by omega]; ring
    rw [this]; omega
  rw [hsq_even] at hle'
  rw [hsq_odd] at he
  have hident : (k - 1) ^ 2 + (k - 1) = k * (k - 1) := by
    zify [show 1 ≤ k by omega]; ring
  omega

/-! ## Section 4: Shortest `v`–`u` Path and Third-Vertex Structure (`claim_odd2`) -/

/-- Any shortest `v`–`u` path in `G` has both internal vertices inside `{v₁, v₂, v₃}`, determining
a permutation `(w₁, w₂, w₃)` of `{v₁, v₂, v₃}`. -/
theorem exists_shortest_vu_path_in_triple {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel (G.distGraph 3).Adj] {v u v₁ v₂ v₃ : V}
    (huY : u ∈ (G.distGraph 3).neighborFinset v)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hcov : (G.distGraph 3).neighborFinset u ∪ (G.distGraph 3).neighborFinset v ∪
      {v₁, v₂, v₃} = Finset.univ) :
    ∃ w₁ w₂ w₃ : V, G.Adj v w₁ ∧ G.Adj w₁ w₂ ∧ G.Adj w₂ u ∧
      w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₂ ≠ w₃ ∧ ({w₁, w₂, w₃} : Finset V) = {v₁, v₂, v₃} := by
  have hvu : (G.distGraph 3).Adj v u := ((G.distGraph 3).mem_neighborFinset v u).mp huY
  obtain ⟨w₁, w₂, hvw1, hw1w2, hw2u, hvw1d, hvw2d, hw1ud, hw2ud⟩ :=
    exists_path_of_edist_eq_three (SimpleGraph.distGraph_adj.mp hvu).2
  have hin : ∀ w, G.edist v w ≤ 2 → G.edist w u ≤ 2 → w ∈ ({v₁, v₂, v₃} : Finset V) :=
    fun w hvw hwu ↦ by
      have hm : w ∈ (G.distGraph 3).neighborFinset u ∪ (G.distGraph 3).neighborFinset v ∪
          {v₁, v₂, v₃} := hcov ▸ Finset.mem_univ w
      simp only [mem_union] at hm
      rcases hm with (hX | hY) | hV
      · exact absurd (((G.distGraph 3).mem_neighborFinset u w).mp hX)
          (not_adj_distGraph_three_of_edist_le_two (by rw [SimpleGraph.edist_comm]; exact hwu))
      · exact absurd (((G.distGraph 3).mem_neighborFinset v w).mp hY)
          (not_adj_distGraph_three_of_edist_le_two hvw)
      · exact hV
  have hw1V : w₁ ∈ ({v₁, v₂, v₃} : Finset V) := hin w₁ (by rw [hvw1d]; decide) hw1ud.le
  have hw2V : w₂ ∈ ({v₁, v₂, v₃} : Finset V) := hin w₂ hvw2d.le (by rw [hw2ud]; decide)
  simp only [mem_insert, mem_singleton] at hw1V hw2V
  rcases hw1V with rfl | rfl | rfl <;> rcases hw2V with rfl | rfl | rfl
  · exact absurd rfl hw1w2.ne
  · exact ⟨w₁, w₂, v₃, hvw1, hw1w2, hw2u, h12, h13, h23, rfl⟩
  · exact ⟨w₁, w₂, v₂, hvw1, hw1w2, hw2u, h13, h12, h23.symm, by ext z; simp; tauto⟩
  · exact ⟨w₁, w₂, v₃, hvw1, hw1w2, hw2u, h12.symm, h23, h13, by ext z; simp; tauto⟩
  · exact absurd rfl hw1w2.ne
  · exact ⟨w₁, w₂, v₁, hvw1, hw1w2, hw2u, h23, h12.symm, h13.symm, by ext z; simp; tauto⟩
  · exact ⟨w₁, w₂, v₂, hvw1, hw1w2, hw2u, h13.symm, h23.symm, h12, by ext z; simp; tauto⟩
  · exact ⟨w₁, w₂, v₁, hvw1, hw1w2, hw2u, h23.symm, h13.symm, h12.symm, by ext z; simp; tauto⟩
  · exact absurd rfl hw1w2.ne

private theorem not_adj_third_of_odd_path {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel (G.distGraph 3).Adj] {v u w₁ w₂ w₃ : V}
    (hcf : (G.distGraph 3).CliqueFree 3) (hn : 19 ≤ Fintype.card V) (hodd : Odd (Fintype.card V))
    (he : (Fintype.card V - 2) ^ 2 / 4 + 1 ≤ #(G.distGraph 3).edgeFinset)
    (hvu : (G.distGraph 3).Adj v u)
    (hcov : (G.distGraph 3).neighborFinset u ∪ (G.distGraph 3).neighborFinset v ∪
      {w₁, w₂, w₃} = Finset.univ)
    (hvw1 : G.Adj v w₁) (hw2u : G.Adj w₂ u) : ¬ G.Adj v w₃ := by
  intro hvw3
  have hnuw3 : ¬ G.Adj u w₃ := fun huw3 ↦
    not_adj_distGraph_three_of_common_adj hvw3 huw3.symm hvu
  obtain ⟨u', huu', hu'w2, hnw2u'⟩ := claim_odd1 G hn hodd hcf he hw2u.ne.symm
  have hu'Y : u' ∈ (G.distGraph 3).neighborFinset v := by
    have hm : u' ∈ (G.distGraph 3).neighborFinset u ∪ (G.distGraph 3).neighborFinset v ∪
        {w₁, w₂, w₃} := hcov ▸ Finset.mem_univ u'
    simp only [mem_union, mem_insert, mem_singleton] at hm
    rcases hm with (hX | hY) | (rfl | rfl | rfl)
    · exact absurd (((G.distGraph 3).mem_neighborFinset u u').mp hX)
        (not_adj_distGraph_three_of_adj huu')
    · exact hY
    · exact absurd hvu (not_adj_distGraph_three_of_common_adj hvw1 huu'.symm)
    · exact absurd rfl hu'w2
    · exact absurd huu' hnuw3
  obtain ⟨_, q, _, _, hqu', _, hvq2, _, _⟩ := exists_path_of_edist_eq_three
    (SimpleGraph.distGraph_adj.mp (((G.distGraph 3).mem_neighborFinset v u').mp hu'Y)).2
  have hm : q ∈ (G.distGraph 3).neighborFinset u ∪ (G.distGraph 3).neighborFinset v ∪
      {w₁, w₂, w₃} := hcov ▸ Finset.mem_univ q
  simp only [mem_union, mem_insert, mem_singleton] at hm
  rcases hm with (hX | hY) | (rfl | rfl | rfl)
  · exact not_adj_distGraph_three_of_common_adj huu' hqu'.symm
      (((G.distGraph 3).mem_neighborFinset u q).mp hX)
  · exact not_adj_distGraph_three_of_edist_le_two hvq2.le
      (((G.distGraph 3).mem_neighborFinset v q).mp hY)
  · rw [SimpleGraph.edist_eq_one_iff_adj.mpr hvw1] at hvq2; exact absurd hvq2 (by decide)
  · exact hnw2u' hqu'
  · rw [SimpleGraph.edist_eq_one_iff_adj.mpr hvw3] at hvq2; exact absurd hvq2 (by decide)

private theorem exists_private_nbr_adj_third {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel (G.distGraph 3).Adj] {v u w₁ w₂ w₃ : V}
    (hcf : (G.distGraph 3).CliqueFree 3) (hn : 19 ≤ Fintype.card V) (hodd : Odd (Fintype.card V))
    (he : (Fintype.card V - 2) ^ 2 / 4 + 1 ≤ #(G.distGraph 3).edgeFinset)
    (hvu : (G.distGraph 3).Adj v u)
    (hcov : (G.distGraph 3).neighborFinset u ∪ (G.distGraph 3).neighborFinset v ∪
      {w₁, w₂, w₃} = Finset.univ)
    (hvw1 : G.Adj v w₁) (hw2u : G.Adj w₂ u) (hnvw3 : ¬ G.Adj v w₃) :
    ∃ v' ∈ (G.distGraph 3).neighborFinset u,
      G.Adj v v' ∧ v' ≠ w₁ ∧ ¬ G.Adj w₁ v' ∧ G.Adj v' w₃ := by
  obtain ⟨v', hvv', hv'w1, hnw1v'⟩ := claim_odd1 G hn hodd hcf he hvw1.ne
  have hv'X : v' ∈ (G.distGraph 3).neighborFinset u := by
    have hm : v' ∈ (G.distGraph 3).neighborFinset u ∪ (G.distGraph 3).neighborFinset v ∪
        {w₁, w₂, w₃} := hcov ▸ Finset.mem_univ v'
    simp only [mem_union, mem_insert, mem_singleton] at hm
    rcases hm with (hX | hY) | (rfl | rfl | rfl)
    · exact hX
    · exact absurd (((G.distGraph 3).mem_neighborFinset v v').mp hY)
        (not_adj_distGraph_three_of_adj hvv')
    · exact absurd rfl hv'w1
    · exact absurd hvu (not_adj_distGraph_three_of_common_adj hvv' hw2u)
    · exact absurd hvv' hnvw3
  obtain ⟨p, _, hv'p, _, _, _, _, hpu2, _⟩ := exists_path_of_edist_eq_three
    (SimpleGraph.distGraph_adj.mp (((G.distGraph 3).mem_neighborFinset u v').mp hv'X).symm).2
  have hp3 : p = w₃ := by
    have hm : p ∈ (G.distGraph 3).neighborFinset u ∪ (G.distGraph 3).neighborFinset v ∪
        {w₁, w₂, w₃} := hcov ▸ Finset.mem_univ p
    simp only [mem_union, mem_insert, mem_singleton] at hm
    rcases hm with (hX | hY) | (rfl | rfl | rfl)
    · exact absurd (((G.distGraph 3).mem_neighborFinset u p).mp hX)
        (not_adj_distGraph_three_of_edist_le_two (by rw [SimpleGraph.edist_comm, hpu2]))
    · exact absurd (((G.distGraph 3).mem_neighborFinset v p).mp hY)
        (not_adj_distGraph_three_of_common_adj hvv' hv'p)
    · exact absurd hv'p.symm hnw1v'
    · rw [SimpleGraph.edist_eq_one_iff_adj.mpr hw2u] at hpu2; exact absurd hpu2 (by decide)
    · rfl
  exact ⟨v', hv'X, hvv', hv'w1, hnw1v', hp3 ▸ hv'p⟩

private theorem card_inter_le_sub_two_of_two_nonadj {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {S : Finset V} {z a b : V}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (hna : ¬ H.Adj z a) (hnb : ¬ H.Adj z b) :
    #(H.neighborFinset z ∩ S) ≤ #S - 2 := by
  have hsub : H.neighborFinset z ∩ S ⊆ (S.erase a).erase b := fun x hx ↦
    Finset.mem_erase.mpr ⟨fun heq ↦ hnb ((H.mem_neighborFinset z x).mp (mem_inter.mp hx).1 |>
      (heq ▸ ·)),
      Finset.mem_erase.mpr ⟨fun heq ↦ hna ((H.mem_neighborFinset z x).mp (mem_inter.mp hx).1 |>
        (heq ▸ ·)), (mem_inter.mp hx).2⟩⟩
  have hc := Finset.card_le_card hsub
  have hba : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  rw [Finset.card_erase_of_mem hba, Finset.card_erase_of_mem ha] at hc
  omega

/-- Structural properties of any shortest `v`–`u` path `v - w₁ - w₂ - u` and the third remaining
vertex `w₃` in the odd-order canonical partition: `vw₃, uw₃ ∉ E(G)`, private neighbors `v' ∈ X`
and `u' ∈ Y` adjacent to `w₃`, upper bounds `≤ (n - 7) / 2` on `|X_{w₁}|, |X_{w₃}|, |Y_{w₂}|,
|Y_{w₃}|`, and forced identifications for `|X_z| = (n - 5) / 2` (`z = w₂`) and `|Y_z| = (n - 5) / 2`
(`z = w₁`). -/
theorem claim_odd2 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel (G.distGraph 3).Adj] {v u w₁ w₂ w₃ : V}
    (hcf : (G.distGraph 3).CliqueFree 3) (hn : 19 ≤ Fintype.card V) (hodd : Odd (Fintype.card V))
    (he : (Fintype.card V - 2) ^ 2 / 4 + 1 ≤ #(G.distGraph 3).edgeFinset)
    (huY : u ∈ (G.distGraph 3).neighborFinset v)
    (hXcard : #((G.distGraph 3).neighborFinset u) = (Fintype.card V - 3) / 2)
    (hYcard : #((G.distGraph 3).neighborFinset v) = (Fintype.card V - 3) / 2)
    (hcov : (G.distGraph 3).neighborFinset u ∪ (G.distGraph 3).neighborFinset v ∪
      {w₁, w₂, w₃} = Finset.univ)
    (hvw1 : G.Adj v w₁) (hw2u : G.Adj w₂ u) :
    ¬ G.Adj v w₃ ∧ ¬ G.Adj u w₃ ∧
    (∃ v' ∈ (G.distGraph 3).neighborFinset u,
      G.Adj v v' ∧ v' ≠ w₁ ∧ ¬ G.Adj w₁ v' ∧ G.Adj v' w₃) ∧
    (∃ u' ∈ (G.distGraph 3).neighborFinset v,
      G.Adj u u' ∧ u' ≠ w₂ ∧ ¬ G.Adj w₂ u' ∧ G.Adj u' w₃) ∧
    #((G.distGraph 3).neighborFinset w₁ ∩ (G.distGraph 3).neighborFinset u) ≤
      (Fintype.card V - 7) / 2 ∧
    #((G.distGraph 3).neighborFinset w₃ ∩ (G.distGraph 3).neighborFinset u) ≤
      (Fintype.card V - 7) / 2 ∧
    #((G.distGraph 3).neighborFinset w₂ ∩ (G.distGraph 3).neighborFinset v) ≤
      (Fintype.card V - 7) / 2 ∧
    #((G.distGraph 3).neighborFinset w₃ ∩ (G.distGraph 3).neighborFinset v) ≤
      (Fintype.card V - 7) / 2 ∧
    (∀ z ∈ ({w₁, w₂, w₃} : Finset V),
      #((G.distGraph 3).neighborFinset z ∩ (G.distGraph 3).neighborFinset u) =
        (Fintype.card V - 5) / 2 → z = w₂) ∧
    (∀ z ∈ ({w₁, w₂, w₃} : Finset V),
      #((G.distGraph 3).neighborFinset z ∩ (G.distGraph 3).neighborFinset v) =
        (Fintype.card V - 5) / 2 → z = w₁) := by
  have hvu : (G.distGraph 3).Adj v u := ((G.distGraph 3).mem_neighborFinset v u).mp huY
  have hvX : v ∈ (G.distGraph 3).neighborFinset u :=
    ((G.distGraph 3).mem_neighborFinset u v).mpr hvu.symm
  have hcov' : (G.distGraph 3).neighborFinset v ∪ (G.distGraph 3).neighborFinset u ∪
      {w₂, w₁, w₃} = Finset.univ := by
    have hswap : ({w₂, w₁, w₃} : Finset V) = {w₁, w₂, w₃} := by ext z; simp; tauto
    rw [Finset.union_comm ((G.distGraph 3).neighborFinset v), hswap]; exact hcov
  have hnvw3 : ¬ G.Adj v w₃ :=
    not_adj_third_of_odd_path G hcf hn hodd he hvu hcov hvw1 hw2u
  have hnuw3 : ¬ G.Adj u w₃ :=
    not_adj_third_of_odd_path G hcf hn hodd he hvu.symm hcov' hw2u.symm hvw1.symm
  obtain ⟨v', hv'X, hvv', hv'w1, hnw1v', hv'w3⟩ :=
    exists_private_nbr_adj_third G hcf hn hodd he hvu hcov hvw1 hw2u hnvw3
  obtain ⟨u', hu'Y, huu', hu'w2, hnw2u', hu'w3⟩ :=
    exists_private_nbr_adj_third G hcf hn hodd he hvu.symm hcov' hw2u.symm hvw1.symm hnuw3
  have hXw1 : #((G.distGraph 3).neighborFinset w₁ ∩ (G.distGraph 3).neighborFinset u) ≤
      (Fintype.card V - 7) / 2 := by
    have hle := card_inter_le_sub_two_of_two_nonadj (G.distGraph 3) hvX hv'X hvv'.ne
      (not_adj_distGraph_three_of_adj hvw1.symm)
      (not_adj_distGraph_three_of_common_adj hvw1.symm hvv')
    omega
  have hXw3 : #((G.distGraph 3).neighborFinset w₃ ∩ (G.distGraph 3).neighborFinset u) ≤
      (Fintype.card V - 7) / 2 := by
    have hle := card_inter_le_sub_two_of_two_nonadj (G.distGraph 3) hvX hv'X hvv'.ne
      (not_adj_distGraph_three_of_common_adj hv'w3.symm hvv'.symm)
      (not_adj_distGraph_three_of_adj hv'w3.symm)
    omega
  have hYw2 : #((G.distGraph 3).neighborFinset w₂ ∩ (G.distGraph 3).neighborFinset v) ≤
      (Fintype.card V - 7) / 2 := by
    have hle := card_inter_le_sub_two_of_two_nonadj (G.distGraph 3) huY hu'Y huu'.ne
      (not_adj_distGraph_three_of_adj hw2u)
      (not_adj_distGraph_three_of_common_adj hw2u huu')
    omega
  have hYw3 : #((G.distGraph 3).neighborFinset w₃ ∩ (G.distGraph 3).neighborFinset v) ≤
      (Fintype.card V - 7) / 2 := by
    have hle := card_inter_le_sub_two_of_two_nonadj (G.distGraph 3) huY hu'Y huu'.ne
      (not_adj_distGraph_three_of_common_adj hu'w3.symm huu'.symm)
      (not_adj_distGraph_three_of_adj hu'w3.symm)
    omega
  obtain ⟨k, hk⟩ := hodd
  refine ⟨hnvw3, hnuw3, ⟨v', hv'X, hvv', hv'w1, hnw1v', hv'w3⟩,
    ⟨u', hu'Y, huu', hu'w2, hnw2u', hu'w3⟩, hXw1, hXw3, hYw2, hYw3, ?_, ?_⟩
  · intro z hz heq
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · omega
    · rfl
    · omega
  · intro z hz heq
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · rfl
    · omega
    · omega

end Papers.arxiv_2604_28060
