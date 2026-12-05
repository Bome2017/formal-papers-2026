module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Bansal, Arun Jambulapati,
   Thatchaphol Saranurak, "Expander Decomposition with Almost Optimal Overhead",
   arXiv:2602.15015, https://arxiv.org/abs/2602.15015. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_15015.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Product Demand Routing and Flow-Expansion Properties

This module proves Fact 2.1 (`\label{fact:product-demand}`, Appendix A) and core structural
properties of flow expansion from Nikhil Bansal, Arun Jambulapati, and Thatchaphol Saranurak,
*Expander Decomposition with Almost Optimal Overhead* (`arXiv:2602.15015`):

- **Fact 2.1 (`fact_product_demand`)**: if the `A`-product demand `D_A` is routable in `G` with
  congestion `1 / φ`, then `A` is `(φ / 2)`-flow-expanding in `G`.
- **Flow-expansion implies cut-expansion (`IsFlowExpanding.isCutExpanding`,
  `IsFlowExpander.isCutExpander`)** (Section 1).
- **Base-case and degree-restriction lemmas**: support size `≤ 1` is flow-expanding for any
  `φ > 0`, and degree-weighting flow-expansion on an induced subgraph implies the subgraph is a
  `φ`-flow-expander.

## Main results

- `Papers.arxiv_2602_15015.routable_of_productDemand_routable`: two-hop composition routing
  every `A`-respecting demand with congestion `2 * ρ`.
- `Papers.arxiv_2602_15015.fact_product_demand`: Fact 2.1 of `arXiv:2602.15015`.
- `Papers.arxiv_2602_15015.IsFlowExpanding.isCutExpanding`: flow expansion implies cut
  expansion.
- `Papers.arxiv_2602_15015.isFlowExpander_induce_of_degWeight`: degree monotonicity on
  induced subgraphs.
-/

public section

namespace Papers.arxiv_2602_15015

open Finset

/-! ### Helper lemmas for list-sum multi-commodity route composition -/

section ProductDemandHelpers

variable {V : Type*}

/-- Orient a walk whose endpoints equal `{a, b}` so that it starts at `a` and ends at `b`. -/
private noncomputable def orientWalk {G : SimpleGraph V} {u v a b : V} (w : G.Walk u v)
    (h : s(u, v) = s(a, b)) : G.Walk a b := by
  classical
  exact if h1 : u = a ∧ v = b then w.copy h1.1 h1.2
  else
    have h2 : u = b ∧ v = a := by
      rcases Sym2.eq_iff.mp h with h' | h'
      · exact absurd h' h1
      · exact h'
    w.reverse.copy h2.2 h2.1

private lemma orientWalk_edges_count {G : SimpleGraph V} [DecidableEq V] {u v a b : V}
    (w : G.Walk u v) (h : s(u, v) = s(a, b)) (e : Sym2 V) :
    (orientWalk w h).edges.count e = w.edges.count e := by
  classical
  unfold orientWalk
  split_ifs with h1
  · simp
  · simp [SimpleGraph.Walk.edges_reverse]

/-- Routes in `F` connecting unordered pair `{a, b}`. -/
private noncomputable def routesBetween {G : SimpleGraph V} {D : Demand V}
    (F : MulticommodityFlow G D) (a b : V) : List (FlowRoute G) := by
  classical
  exact F.routes.filter fun r => decide (s(r.src, r.dst) = s(a, b))

/-- Edge load of `F` restricted to routes connecting unordered pair `{a, b}`. -/
private noncomputable def pairEdgeLoad {G : SimpleGraph V} {D : Demand V}
    (F : MulticommodityFlow G D) (a b : V) (e : Sym2 V) : ℝ := by
  classical
  exact if a = b then 0 else
    ((routesBetween F a b).map fun r => r.amount * (r.walk.edges.count e : ℝ)).sum

private lemma list_sum_filter_eq_sum_ite {α : Type*} (l : List α) (p : α → Prop)
    [DecidablePred p] (f : α → ℝ) :
    ((l.filter fun x => decide (p x)).map f).sum =
      (l.map fun x => if p x then f x else 0).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases hp : p a
    · simp [hp, ih]
    · simp [hp, ih]

private lemma routesBetween_amount_sum {G : SimpleGraph V} {D : Demand V}
    (F : MulticommodityFlow G D) {a b : V} (hab : a ≠ b) :
    ((routesBetween F a b).map (·.amount)).sum = D.val a b := by
  classical
  rw [← F.routes_demand a b hab]
  unfold routesBetween
  exact list_sum_filter_eq_sum_ite F.routes (fun r => s(r.src, r.dst) = s(a, b)) (·.amount)

private lemma pairEdgeLoad_symm {G : SimpleGraph V} {D : Demand V}
    (F : MulticommodityFlow G D) (a b : V) (e : Sym2 V) :
    pairEdgeLoad F a b e = pairEdgeLoad F b a e := by
  classical
  unfold pairEdgeLoad routesBetween
  by_cases hab : a = b
  · subst hab; simp
  · have hba : b ≠ a := Ne.symm hab
    simp [hab, hba, Sym2.eq_swap]

private lemma pairEdgeLoad_nonneg {G : SimpleGraph V} {D : Demand V}
    (F : MulticommodityFlow G D) (a b : V) (e : Sym2 V) :
    0 ≤ pairEdgeLoad F a b e := by
  classical
  unfold pairEdgeLoad
  split_ifs
  · exact le_rfl
  · exact List.sum_nonneg (by
      intro x hx
      rcases List.mem_map.mp hx with ⟨r, _, rfl⟩
      exact mul_nonneg r.amount_nonneg (Nat.cast_nonneg _))

private lemma list_sum_map_scale {α : Type*} (l : List α) (c : ℝ) (f : α → ℝ) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih, mul_add]

private lemma list_sum_flatMap_map {α β : Type*} (l : List α) (g : α → List β) (f : β → ℝ) :
    ((l.flatMap g).map f).sum = (l.map fun x => ((g x).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

end ProductDemandHelpers

section ProductDemandProof

variable {V : Type*} [Fintype V]

private lemma sum_pairEdgeLoad_le_two_mul {G : SimpleGraph V} {D : Demand V}
    (F : MulticommodityFlow G D) (e : Sym2 V) :
    ∑ a : V, ∑ b : V, pairEdgeLoad F a b e ≤ 2 * F.edgeLoad e := by
  classical
  have hpair :
      ∑ a : V, ∑ b : V, pairEdgeLoad F a b e =
        2 * ∑ p ∈ Finset.univ.filter (fun p : Sym2 V => ¬p.IsDiag),
          Sym2.lift ⟨fun a b => pairEdgeLoad F a b e, fun a b => pairEdgeLoad_symm F a b e⟩ p := by
    have h := unorderedPairSum_eq_sum_sym2 (f := fun a b => pairEdgeLoad F a b e)
      (fun a b => pairEdgeLoad_symm F a b e) (fun a => by simp [pairEdgeLoad])
    rw [unorderedPairSum_eq_half_sum] at h
    linarith
  rw [hpair]
  gcongr
  have hterm : ∀ p ∈ Finset.univ.filter (fun p : Sym2 V => ¬p.IsDiag),
      Sym2.lift ⟨fun a b => pairEdgeLoad F a b e, fun a b => pairEdgeLoad_symm F a b e⟩ p =
        (F.routes.map fun r =>
          if s(r.src, r.dst) = p then r.amount * (r.walk.edges.count e : ℝ) else 0).sum := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    induction p using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp hp
      simp only [Sym2.lift_mk, pairEdgeLoad, hab, ↓reduceIte, routesBetween]
      exact list_sum_filter_eq_sum_ite F.routes (fun r => s(r.src, r.dst) = s(a, b))
        (fun r => r.amount * (r.walk.edges.count e : ℝ))
  rw [Finset.sum_congr rfl hterm, F.edgeLoad_eq_sum]
  induction F.routes with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
    have hhead :
        ∑ p ∈ Finset.univ.filter (fun p : Sym2 V => ¬p.IsDiag),
          (if s(r.src, r.dst) = p then r.amount * (r.walk.edges.count e : ℝ) else 0) ≤
          r.amount * (r.walk.edges.count e : ℝ) := by
      by_cases hmem : s(r.src, r.dst) ∈ Finset.univ.filter (fun p : Sym2 V => ¬p.IsDiag)
      · rw [Finset.sum_ite_eq]
        simp [hmem]
      · rw [Finset.sum_ite_eq]
        simp only [hmem, ↓reduceIte]
        exact mul_nonneg r.amount_nonneg (Nat.cast_nonneg _)
    linarith

/-- Build the scaled routes for a single unordered pair `(x, y)` via intermediate vertex `z`. -/
private noncomputable def twoHopRoutesFor {G : SimpleGraph V} {A : V → ℝ}
    (hA : ∀ v, 0 ≤ A v) (F : MulticommodityFlow G (productDemand A hA))
    (D' : Demand V) (x y z : V) : List (FlowRoute G) := by
  classical
  exact
    if x = y ∨ D'.val x y = 0 ∨ A x = 0 ∨ A y = 0 ∨ A z = 0 then
      []
    else if z = x then
      (routesBetween F x y).map fun r =>
        { src := r.src
          dst := r.dst
          walk := r.walk
          amount := (D'.val x y / A y) * r.amount
          amount_nonneg := mul_nonneg (div_nonneg (D'.nonneg x y) (hA y)) r.amount_nonneg }
    else if z = y then
      (routesBetween F x y).map fun r =>
        { src := r.src
          dst := r.dst
          walk := r.walk
          amount := (D'.val x y / A x) * r.amount
          amount_nonneg := mul_nonneg (div_nonneg (D'.nonneg x y) (hA x)) r.amount_nonneg }
    else
      let d1 := (productDemand A hA).val x z
      let d2 := (productDemand A hA).val z y
      (routesBetween F x z).attach.flatMap fun ⟨r₁, hr₁⟩ =>
        (routesBetween F z y).attach.map fun ⟨r₂, hr₂⟩ =>
          have h1 : s(r₁.src, r₁.dst) = s(x, z) := by
            unfold routesBetween at hr₁
            exact of_decide_eq_true (List.mem_filter.mp hr₁).2
          have h2 : s(r₂.src, r₂.dst) = s(z, y) := by
            unfold routesBetween at hr₂
            exact of_decide_eq_true (List.mem_filter.mp hr₂).2
          let w : G.Walk x y := (orientWalk r₁.walk h1).append (orientWalk r₂.walk h2)
          let amt :=
            (D'.val x y * (A z / totalWeight A)) * (r₁.amount / d1) * (r₂.amount / d2)
          { src := x
            dst := y
            walk := w
            amount := amt
            amount_nonneg := by
              have hd1 : 0 ≤ d1 := (productDemand A hA).nonneg x z
              have hd2 : 0 ≤ d2 := (productDemand A hA).nonneg z y
              exact mul_nonneg
                (mul_nonneg
                  (mul_nonneg (D'.nonneg x y) (div_nonneg (hA z) (totalWeight_nonneg hA)))
                  (div_nonneg r₁.amount_nonneg hd1))
                (div_nonneg r₂.amount_nonneg hd2) }

private lemma twoHopRoutesFor_endpoints {G : SimpleGraph V} {A : V → ℝ}
    (hA : ∀ v, 0 ≤ A v) (F : MulticommodityFlow G (productDemand A hA))
    (D' : Demand V) {x y z : V} {r : FlowRoute G}
    (hr : r ∈ twoHopRoutesFor hA F D' x y z) :
    s(r.src, r.dst) = s(x, y) := by
  classical
  unfold twoHopRoutesFor at hr
  split_ifs at hr with h1 h2 h3
  · simp at hr
  · rcases List.mem_map.mp hr with ⟨r₀, hr₀, rfl⟩
    unfold routesBetween at hr₀
    exact of_decide_eq_true (List.mem_filter.mp hr₀).2
  · rcases List.mem_map.mp hr with ⟨r₀, hr₀, rfl⟩
    unfold routesBetween at hr₀
    exact of_decide_eq_true (List.mem_filter.mp hr₀).2
  · simp only [List.mem_flatMap, List.mem_map] at hr
    rcases hr with ⟨⟨r₁, _⟩, _, ⟨r₂, _⟩, _, rfl⟩
    rfl

private lemma twoHopRoutesFor_amount_sum {G : SimpleGraph V} {A : V → ℝ}
    (hA : ∀ v, 0 ≤ A v) (F : MulticommodityFlow G (productDemand A hA))
    (D' : Demand V) {x y : V} (hxy : x ≠ y) (hDpos : D'.val x y ≠ 0)
    (hAx : A x ≠ 0) (hAy : A y ≠ 0) (z : V) :
    ((twoHopRoutesFor hA F D' x y z).map (·.amount)).sum =
      D'.val x y * (A z / totalWeight A) := by
  classical
  have hAx_pos : 0 < A x := lt_of_le_of_ne (hA x) (Ne.symm hAx)
  have hAy_pos : 0 < A y := lt_of_le_of_ne (hA y) (Ne.symm hAy)
  have htot_pos : 0 < totalWeight A := lt_of_lt_of_le hAx_pos (apply_le_totalWeight hA x)
  by_cases hAz : A z = 0
  · unfold twoHopRoutesFor
    simp [hAz]
  · have hAz_pos : 0 < A z := lt_of_le_of_ne (hA z) (Ne.symm hAz)
    have hcond : ¬(x = y ∨ D'.val x y = 0 ∨ A x = 0 ∨ A y = 0 ∨ A z = 0) := by
      tauto
    unfold twoHopRoutesFor
    simp only [hcond, ↓reduceIte]
    split_ifs with hzx hzy
    · rw [List.map_map]
      have h1 :
          (List.map (fun r : FlowRoute G => (D'.val x y / A y) * r.amount)
            (routesBetween F x y)).sum =
          (D'.val x y / A y) * ((routesBetween F x y).map (·.amount)).sum :=
        list_sum_map_scale _ _ _
      change (List.map (fun r : FlowRoute G => (D'.val x y / A y) * r.amount)
        (routesBetween F x y)).sum = _
      rw [h1, routesBetween_amount_sum F hxy, productDemand_val_of_ne hA hxy, hzx]
      field_simp [hAy_pos.ne', htot_pos.ne']
    · rw [List.map_map]
      have h1 :
          (List.map (fun r : FlowRoute G => (D'.val x y / A x) * r.amount)
            (routesBetween F x y)).sum =
          (D'.val x y / A x) * ((routesBetween F x y).map (·.amount)).sum :=
        list_sum_map_scale _ _ _
      change (List.map (fun r : FlowRoute G => (D'.val x y / A x) * r.amount)
        (routesBetween F x y)).sum = _
      rw [h1, routesBetween_amount_sum F hxy, productDemand_val_of_ne hA hxy, hzy]
      field_simp [hAx_pos.ne', htot_pos.ne']
    · have hxz : x ≠ z := Ne.symm hzx
      have hzy' : z ≠ y := hzy
      have hd1_pos : 0 < (productDemand A hA).val x z := by
        rw [productDemand_val_of_ne hA hxz]
        positivity
      have hd2_pos : 0 < (productDemand A hA).val z y := by
        rw [productDemand_val_of_ne hA hzy']
        positivity
      rw [list_sum_flatMap_map]
      simp only [List.map_map, Function.comp_def]
      have hstep1 : ∀ p : {r // r ∈ routesBetween F x z},
          (List.map (fun q : {r // r ∈ routesBetween F z y} =>
            D'.val x y * (A z / totalWeight A) *
              (p.1.amount / (productDemand A hA).val x z) *
              (q.1.amount / (productDemand A hA).val z y))
            (routesBetween F z y).attach).sum =
            D'.val x y * (A z / totalWeight A) *
              (p.1.amount / (productDemand A hA).val x z) := by
        intro p
        have hEq :
            List.map (fun q : {r // r ∈ routesBetween F z y} =>
              D'.val x y * (A z / totalWeight A) *
                (p.1.amount / (productDemand A hA).val x z) *
                (q.1.amount / (productDemand A hA).val z y))
              (routesBetween F z y).attach =
            List.map (fun q : {r // r ∈ routesBetween F z y} =>
              (D'.val x y * (A z / totalWeight A) *
                (p.1.amount / (productDemand A hA).val x z) / (productDemand A hA).val z y) *
                q.1.amount)
              (routesBetween F z y).attach := by
          congr 1; funext q; ring
        rw [hEq, list_sum_map_scale]
        have hsum2 : (List.map (fun q : {r // r ∈ routesBetween F z y} => q.1.amount)
            (routesBetween F z y).attach).sum = (productDemand A hA).val z y := by
          have := routesBetween_amount_sum F hzy'
          simpa [List.map_attach_eq_pmap] using this
        rw [hsum2]
        field_simp [hd2_pos.ne']
      rw [List.map_congr_left fun p _ => hstep1 p]
      have hEq2 :
          List.map (fun p : {r // r ∈ routesBetween F x z} =>
            D'.val x y * (A z / totalWeight A) * (p.1.amount / (productDemand A hA).val x z))
            (routesBetween F x z).attach =
          List.map (fun p : {r // r ∈ routesBetween F x z} =>
            (D'.val x y * (A z / totalWeight A) / (productDemand A hA).val x z) * p.1.amount)
            (routesBetween F x z).attach := by
        congr 1; funext p; ring
      rw [hEq2, list_sum_map_scale]
      have hsum1 : (List.map (fun p : {r // r ∈ routesBetween F x z} => p.1.amount)
          (routesBetween F x z).attach).sum = (productDemand A hA).val x z := by
        have := routesBetween_amount_sum F hxz
        simpa [List.map_attach_eq_pmap] using this
      rw [hsum1]
      field_simp [hd1_pos.ne']

private lemma twoHopRoutesFor_edgeLoad_le {G : SimpleGraph V} {A : V → ℝ}
    (hA : ∀ v, 0 ≤ A v) (F : MulticommodityFlow G (productDemand A hA))
    (D' : Demand V) (x y z : V) (e : Sym2 V) :
    ((twoHopRoutesFor hA F D' x y z).map
      fun r => by
        classical
        exact r.amount * (r.walk.edges.count e : ℝ)).sum ≤
      (if A x = 0 then 0 else (D'.val x y / A x) * pairEdgeLoad F x z e) +
      (if A y = 0 then 0 else (D'.val x y / A y) * pairEdgeLoad F z y e) := by
  classical
  have hRHS_nonneg :
      0 ≤ (if A x = 0 then 0 else (D'.val x y / A x) * pairEdgeLoad F x z e) +
          (if A y = 0 then 0 else (D'.val x y / A y) * pairEdgeLoad F z y e) := by
    apply add_nonneg
    · split_ifs
      · exact le_rfl
      · exact mul_nonneg (div_nonneg (D'.nonneg x y) (hA x)) (pairEdgeLoad_nonneg F x z e)
    · split_ifs
      · exact le_rfl
      · exact mul_nonneg (div_nonneg (D'.nonneg x y) (hA y)) (pairEdgeLoad_nonneg F z y e)
  unfold twoHopRoutesFor
  by_cases h1 : x = y ∨ D'.val x y = 0 ∨ A x = 0 ∨ A y = 0 ∨ A z = 0
  · simp only [h1, ↓reduceIte, List.map_nil, List.sum_nil]
    exact hRHS_nonneg
  · simp only [h1, ↓reduceIte]
    have hxy : x ≠ y := fun h => h1 (Or.inl h)
    have hAx : A x ≠ 0 := fun h => h1 (Or.inr (Or.inr (Or.inl h)))
    have hAy : A y ≠ 0 := fun h => h1 (Or.inr (Or.inr (Or.inr (Or.inl h))))
    have hAz : A z ≠ 0 := fun h => h1 (Or.inr (Or.inr (Or.inr (Or.inr h))))
    by_cases hzx : z = x
    · simp only [hzx, ↓reduceIte, List.map_map]
      have h1' :
          (List.map (fun r : FlowRoute G =>
            (D'.val x y / A y) * r.amount * (r.walk.edges.count e : ℝ))
            (routesBetween F x y)).sum =
          (D'.val x y / A y) *
            (List.map (fun r : FlowRoute G => r.amount * (r.walk.edges.count e : ℝ))
              (routesBetween F x y)).sum := by
        have := list_sum_map_scale (routesBetween F x y) (D'.val x y / A y)
          (fun r => r.amount * (r.walk.edges.count e : ℝ))
        simpa [mul_assoc] using this
      change (List.map (fun r : FlowRoute G =>
        (D'.val x y / A y) * r.amount * (r.walk.edges.count e : ℝ))
        (routesBetween F x y)).sum ≤ _
      rw [h1']
      simp only [hAx, hAy, ↓reduceIte, pairEdgeLoad, hxy]
      linarith
    · simp only [hzx, ↓reduceIte]
      by_cases hzy : z = y
      · simp only [hzy, ↓reduceIte, List.map_map]
        have h1' :
            (List.map (fun r : FlowRoute G =>
              (D'.val x y / A x) * r.amount * (r.walk.edges.count e : ℝ))
              (routesBetween F x y)).sum =
            (D'.val x y / A x) *
              (List.map (fun r : FlowRoute G => r.amount * (r.walk.edges.count e : ℝ))
                (routesBetween F x y)).sum := by
          have := list_sum_map_scale (routesBetween F x y) (D'.val x y / A x)
            (fun r => r.amount * (r.walk.edges.count e : ℝ))
          simpa [mul_assoc] using this
        change (List.map (fun r : FlowRoute G =>
          (D'.val x y / A x) * r.amount * (r.walk.edges.count e : ℝ))
          (routesBetween F x y)).sum ≤ _
        rw [h1']
        simp only [hAx, hAy, ↓reduceIte, pairEdgeLoad, hxy]
        linarith
      · simp only [hzy, ↓reduceIte]
        have hAx_pos : 0 < A x := lt_of_le_of_ne (hA x) (Ne.symm hAx)
        have hAy_pos : 0 < A y := lt_of_le_of_ne (hA y) (Ne.symm hAy)
        have hAz_pos : 0 < A z := lt_of_le_of_ne (hA z) (Ne.symm hAz)
        have htot_pos : 0 < totalWeight A := lt_of_lt_of_le hAx_pos (apply_le_totalWeight hA x)
        have hxz : x ≠ z := Ne.symm hzx
        have hzy' : z ≠ y := hzy
        have hd1_pos : 0 < (productDemand A hA).val x z := by
          rw [productDemand_val_of_ne hA hxz]; positivity
        have hd2_pos : 0 < (productDemand A hA).val z y := by
          rw [productDemand_val_of_ne hA hzy']; positivity
        rw [list_sum_flatMap_map]
        simp only [List.map_map, Function.comp_def, SimpleGraph.Walk.edges_append,
          List.count_append, Nat.cast_add, orientWalk_edges_count, mul_add]
        have hsplit : ∀ p : {r // r ∈ routesBetween F x z},
            (List.map (fun q : {r // r ∈ routesBetween F z y} =>
              D'.val x y * (A z / totalWeight A) *
                (p.1.amount / (productDemand A hA).val x z) *
                (q.1.amount / (productDemand A hA).val z y) * (p.1.walk.edges.count e : ℝ) +
              D'.val x y * (A z / totalWeight A) *
                (p.1.amount / (productDemand A hA).val x z) *
                (q.1.amount / (productDemand A hA).val z y) * (q.1.walk.edges.count e : ℝ))
              (routesBetween F z y).attach).sum =
            (D'.val x y / A x) * (p.1.amount * (p.1.walk.edges.count e : ℝ)) +
            (D'.val x y / A y) * (p.1.amount / (productDemand A hA).val x z) *
              pairEdgeLoad F z y e := by
          intro p
          have hadd : ∀ (l : List {r // r ∈ routesBetween F z y}) (f g : _ → ℝ),
              (l.map fun q => f q + g q).sum = (l.map f).sum + (l.map g).sum := by
            intro l f g
            induction l with
            | nil => simp
            | cons a t ih => simp [ih]; ring
          rw [hadd]
          have hterm1 :
              (List.map (fun q : {r // r ∈ routesBetween F z y} =>
                D'.val x y * (A z / totalWeight A) *
                  (p.1.amount / (productDemand A hA).val x z) *
                  (q.1.amount / (productDemand A hA).val z y) * (p.1.walk.edges.count e : ℝ))
                (routesBetween F z y).attach).sum =
              (D'.val x y / A x) * (p.1.amount * (p.1.walk.edges.count e : ℝ)) := by
            have hEq :
                List.map (fun q : {r // r ∈ routesBetween F z y} =>
                  D'.val x y * (A z / totalWeight A) *
                    (p.1.amount / (productDemand A hA).val x z) *
                    (q.1.amount / (productDemand A hA).val z y) * (p.1.walk.edges.count e : ℝ))
                  (routesBetween F z y).attach =
                List.map (fun q : {r // r ∈ routesBetween F z y} =>
                  (D'.val x y * (A z / totalWeight A) *
                    (p.1.amount / (productDemand A hA).val x z) * (p.1.walk.edges.count e : ℝ) /
                    (productDemand A hA).val z y) * q.1.amount)
                  (routesBetween F z y).attach := by
              congr 1; funext q; ring
            rw [hEq, list_sum_map_scale]
            have hsum2 : (List.map (fun q : {r // r ∈ routesBetween F z y} => q.1.amount)
                (routesBetween F z y).attach).sum = (productDemand A hA).val z y := by
              have := routesBetween_amount_sum F hzy'
              simpa [List.map_attach_eq_pmap] using this
            rw [hsum2, productDemand_val_of_ne hA hxz]
            field_simp [hd2_pos.ne', hAx_pos.ne', hAz_pos.ne', htot_pos.ne']
          have hterm2 :
              (List.map (fun q : {r // r ∈ routesBetween F z y} =>
                D'.val x y * (A z / totalWeight A) *
                  (p.1.amount / (productDemand A hA).val x z) *
                  (q.1.amount / (productDemand A hA).val z y) * (q.1.walk.edges.count e : ℝ))
                (routesBetween F z y).attach).sum =
              (D'.val x y / A y) * (p.1.amount / (productDemand A hA).val x z) *
                pairEdgeLoad F z y e := by
            have hEq :
                List.map (fun q : {r // r ∈ routesBetween F z y} =>
                  D'.val x y * (A z / totalWeight A) *
                    (p.1.amount / (productDemand A hA).val x z) *
                    (q.1.amount / (productDemand A hA).val z y) * (q.1.walk.edges.count e : ℝ))
                  (routesBetween F z y).attach =
                List.map (fun q : {r // r ∈ routesBetween F z y} =>
                  (D'.val x y * (A z / totalWeight A) *
                    (p.1.amount / (productDemand A hA).val x z) / (productDemand A hA).val z y) *
                    (q.1.amount * (q.1.walk.edges.count e : ℝ)))
                  (routesBetween F z y).attach := by
              congr 1; funext q; ring
            rw [hEq, list_sum_map_scale]
            have hload : (List.map (fun q : {r // r ∈ routesBetween F z y} =>
                q.1.amount * (q.1.walk.edges.count e : ℝ))
                (routesBetween F z y).attach).sum = pairEdgeLoad F z y e := by
              simp [pairEdgeLoad, hzy']
            rw [hload, productDemand_val_of_ne hA hzy']
            field_simp [hAy_pos.ne', hAz_pos.ne', htot_pos.ne']
          rw [hterm1, hterm2]
        rw [List.map_congr_left fun p _ => hsplit p]
        have hadd2 : ∀ (l : List {r // r ∈ routesBetween F x z}) (f g : _ → ℝ),
            (l.map fun p => f p + g p).sum = (l.map f).sum + (l.map g).sum := by
          intro l f g
          induction l with
          | nil => simp
          | cons a t ih => simp [ih]; ring
        rw [hadd2]
        have hpart1 :
            (List.map (fun p : {r // r ∈ routesBetween F x z} =>
              (D'.val x y / A x) * (p.1.amount * (p.1.walk.edges.count e : ℝ)))
              (routesBetween F x z).attach).sum =
            (D'.val x y / A x) * pairEdgeLoad F x z e := by
          rw [list_sum_map_scale]
          congr 1
          simp [pairEdgeLoad, hxz]
        have hpart2 :
            (List.map (fun p : {r // r ∈ routesBetween F x z} =>
              (D'.val x y / A y) * (p.1.amount / (productDemand A hA).val x z) *
                pairEdgeLoad F z y e)
              (routesBetween F x z).attach).sum =
            (D'.val x y / A y) * pairEdgeLoad F z y e := by
          have hEq :
              List.map (fun p : {r // r ∈ routesBetween F x z} =>
                (D'.val x y / A y) * (p.1.amount / (productDemand A hA).val x z) *
                  pairEdgeLoad F z y e)
                (routesBetween F x z).attach =
              List.map (fun p : {r // r ∈ routesBetween F x z} =>
                ((D'.val x y / A y) * pairEdgeLoad F z y e / (productDemand A hA).val x z) *
                  p.1.amount)
                (routesBetween F x z).attach := by
            congr 1; funext p; ring
          rw [hEq, list_sum_map_scale]
          have hsum1 : (List.map (fun p : {r // r ∈ routesBetween F x z} => p.1.amount)
              (routesBetween F x z).attach).sum = (productDemand A hA).val x z := by
            have := routesBetween_amount_sum F hxz
            simpa [List.map_attach_eq_pmap] using this
          rw [hsum1]
          field_simp [hd1_pos.ne']
        rw [hpart1, hpart2]
        simp [hAx, hAy]

/-- Two-hop routing lemma (Appendix A of `arXiv:2602.15015`): if the `A`-product demand `D_A` is
routable in `G` with congestion `ρ`, then every `A`-respecting demand `D'` is routable in `G`
with congestion `2 * ρ`. -/
theorem routable_of_productDemand_routable (G : SimpleGraph V) (A : V → ℝ)
    (hA : ∀ v, 0 ≤ A v) {ρ : ℝ} (hrout : Routable G (productDemand A hA) ρ)
    (D' : Demand V) (hD' : D'.Respects A) :
    Routable G D' (2 * ρ) := by
  classical
  rw [routable_iff] at hrout ⊢
  rcases hrout with ⟨hρ, F, hF⟩
  have h2ρ : 0 ≤ 2 * ρ := by linarith
  let idx : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let allVerts : List V := (List.finRange (Fintype.card V)).map idx.symm
  have hallVerts_nodup : allVerts.Nodup :=
    (List.nodup_finRange _).map idx.symm.injective
  have hmem_allVerts : ∀ v : V, v ∈ allVerts := fun v =>
    List.mem_map.mpr ⟨idx v, List.mem_finRange _, by simp⟩
  have hsum_allVerts : ∀ f : V → ℝ, (allVerts.map f).sum = ∑ v : V, f v := fun f => by
    have hfs : allVerts.toFinset = Finset.univ := by
      ext v; simp [hmem_allVerts v]
    rw [← hfs, List.sum_toFinset _ hallVerts_nodup]
  let pairs : List (V × V) :=
    (allVerts.flatMap fun x => allVerts.map fun y => (x, y)).filter
      fun p => decide (idx p.1 < idx p.2)
  have hpairs_nodup : pairs.Nodup := by
    apply List.Nodup.filter
    rw [List.nodup_flatMap]
    refine ⟨fun x _ => hallVerts_nodup.map (fun a b h => (Prod.mk.inj h).2), ?_⟩
    exact hallVerts_nodup.imp fun {x y} hxy => by
      intro p hp1 hp2
      rcases List.mem_map.mp hp1 with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hp2 with ⟨_, _, h⟩
      exact hxy (Prod.mk.inj h).1.symm
  have hmem_pairs : ∀ x y : V, (x, y) ∈ pairs ↔ idx x < idx y := by
    intro x y
    simp only [pairs, List.mem_filter, List.mem_flatMap, List.mem_map, decide_eq_true_eq]
    constructor
    · rintro ⟨_, hlt⟩; exact hlt
    · intro hlt
      exact ⟨⟨x, hmem_allVerts x, y, hmem_allVerts y, rfl⟩, hlt⟩
  let newRoutes : List (FlowRoute G) :=
    pairs.flatMap fun p => allVerts.flatMap fun z => twoHopRoutesFor hA F D' p.1 p.2 z
  refine ⟨h2ρ, ⟨newRoutes, ?_⟩, ?_⟩
  · intro u v huv
    let a := if idx u < idx v then u else v
    let b := if idx u < idx v then v else u
    have hab_lt : idx a < idx b := by
      have hne : idx u ≠ idx v := fun h => huv (idx.injective h)
      rcases lt_or_gt_of_ne hne with h | h
      · simp [a, b, h]
      · simp [a, b, not_lt_of_gt h, h]
    have hab_ne : a ≠ b := fun h => ne_of_lt hab_lt (congrArg idx h)
    have hsab : s(a, b) = s(u, v) := by
      by_cases h : idx u < idx v
      · simp [a, b, h]
      · simp [a, b, h, Sym2.eq_swap]
    have hDab : D'.val a b = D'.val u v := by
      by_cases h : idx u < idx v
      · simp [a, b, h]
      · simp [a, b, h, D'.symm]
    rw [← hDab]
    dsimp only [newRoutes]
    rw [list_sum_flatMap_map]
    have hother : ∀ p ∈ pairs,
        ((allVerts.flatMap fun z => twoHopRoutesFor hA F D' p.1 p.2 z).map
          fun r => if s(r.src, r.dst) = s(u, v) then r.amount else 0).sum =
        if p = (a, b) then D'.val a b else 0 := by
      intro p hp
      rw [list_sum_flatMap_map]
      by_cases hpab : p = (a, b)
      · subst hpab
        simp only [↓reduceIte]
        have hkeep : ∀ z : V,
            ((twoHopRoutesFor hA F D' a b z).map
              fun r => if s(r.src, r.dst) = s(u, v) then r.amount else 0).sum =
            ((twoHopRoutesFor hA F D' a b z).map (·.amount)).sum := by
          intro z
          congr 1
          apply List.map_congr_left
          intro r hr
          rw [twoHopRoutesFor_endpoints hA F D' hr, hsab]
          simp
        rw [List.map_congr_left fun z _ => hkeep z]
        by_cases hD0 : D'.val a b = 0
        · rw [hD0]
          apply List.sum_eq_zero
          intro t ht
          rcases List.mem_map.mp ht with ⟨z, _, rfl⟩
          simp [twoHopRoutesFor, hD0]
        · have hAa : A a ≠ 0 := by
            intro h0
            have hle := (Demand.respects_iff D' A).mp hD' a
            rw [h0] at hle
            have hsingle : D'.val a b ≤ ∑ y : V, D'.val a y :=
              Finset.single_le_sum (f := fun y => D'.val a y)
                (fun y _ => D'.nonneg a y) (Finset.mem_univ b)
            exact hD0 (le_antisymm (hsingle.trans hle) (D'.nonneg a b))
          have hAb : A b ≠ 0 := by
            intro h0
            have hle := (Demand.respects_iff D' A).mp hD' b
            rw [h0] at hle
            have hsingle : D'.val b a ≤ ∑ y : V, D'.val b y :=
              Finset.single_le_sum (f := fun y => D'.val b y)
                (fun y _ => D'.nonneg b y) (Finset.mem_univ a)
            rw [D'.symm b a] at hsingle
            exact hD0 (le_antisymm (hsingle.trans hle) (D'.nonneg a b))
          have htot_pos : 0 < totalWeight A := by
            have hAa_pos : 0 < A a := lt_of_le_of_ne (hA a) (Ne.symm hAa)
            exact lt_of_lt_of_le hAa_pos (apply_le_totalWeight hA a)
          rw [List.map_congr_left fun z _ =>
            twoHopRoutesFor_amount_sum hA F D' hab_ne hD0 hAa hAb z]
          rw [hsum_allVerts, ← Finset.mul_sum, ← Finset.sum_div, ← totalWeight_eq_sum]
          rw [div_self htot_pos.ne', mul_one]
      · simp only [hpab, ↓reduceIte]
        apply List.sum_eq_zero
        intro t ht
        rcases List.mem_map.mp ht with ⟨z, _, rfl⟩
        apply List.sum_eq_zero
        intro s hs
        rcases List.mem_map.mp hs with ⟨r, hr, rfl⟩
        have hne_sym : s(r.src, r.dst) ≠ s(u, v) := by
          rw [twoHopRoutesFor_endpoints hA F D' hr, ← hsab]
          intro hEq
          have hp_lt : idx p.1 < idx p.2 := (hmem_pairs p.1 p.2).mp hp
          rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hpab (Prod.ext h1 h2)
          · rw [h1, h2] at hp_lt
            exact lt_asymm hab_lt hp_lt
        simp [hne_sym]
    rw [List.map_congr_left hother]
    have hmem_ab : (a, b) ∈ pairs := (hmem_pairs a b).mpr hab_lt
    rw [← List.sum_toFinset _ hpairs_nodup]
    rw [Finset.sum_ite_eq']
    simp [hmem_ab]
  · intro e
    rw [MulticommodityFlow.edgeLoad_eq_sum]
    dsimp only [newRoutes]
    rw [list_sum_flatMap_map]
    have hstep : ∀ p ∈ pairs,
        ((allVerts.flatMap fun z => twoHopRoutesFor hA F D' p.1 p.2 z).map
          fun r => r.amount * (r.walk.edges.count e : ℝ)).sum ≤
        ∑ z : V,
          ((if A p.1 = 0 then 0 else (D'.val p.1 p.2 / A p.1) * pairEdgeLoad F p.1 z e) +
           (if A p.2 = 0 then 0 else (D'.val p.1 p.2 / A p.2) * pairEdgeLoad F z p.2 e)) := by
      intro p _
      rw [list_sum_flatMap_map, ← hsum_allVerts]
      exact List.sum_le_sum fun z _ => twoHopRoutesFor_edgeLoad_le hA F D' p.1 p.2 z e
    have hsum_le :
        (pairs.map fun p =>
          ((allVerts.flatMap fun z => twoHopRoutesFor hA F D' p.1 p.2 z).map
            fun r => r.amount * (r.walk.edges.count e : ℝ)).sum).sum ≤
        ∑ p ∈ pairs.toFinset, ∑ z : V,
          ((if A p.1 = 0 then 0 else (D'.val p.1 p.2 / A p.1) * pairEdgeLoad F p.1 z e) +
           (if A p.2 = 0 then 0 else (D'.val p.1 p.2 / A p.2) * pairEdgeLoad F z p.2 e)) := by
      rw [← List.sum_toFinset _ hpairs_nodup]
      exact Finset.sum_le_sum fun p hp => hstep p (List.mem_toFinset.mp hp)
    let g : V → V → ℝ := fun x y =>
      ∑ z : V,
        ((if A x = 0 then 0 else (D'.val x y / A x) * pairEdgeLoad F x z e) +
         (if A y = 0 then 0 else (D'.val x y / A y) * pairEdgeLoad F z y e))
    have hg_symm : ∀ x y, g x y = g y x := by
      intro x y
      unfold g
      apply Finset.sum_congr rfl
      intro z _
      rw [D'.symm x y, pairEdgeLoad_symm F z y e, pairEdgeLoad_symm F x z e, add_comm]
    have hg_diag : ∀ x, g x x = 0 := by
      intro x
      unfold g
      apply Finset.sum_eq_zero
      intro z _
      simp [D'.diag_zero x]
    have hpairs_sum : ∑ p ∈ pairs.toFinset, g p.1 p.2 = (∑ x : V, ∑ y : V, g x y) / 2 := by
      have h2 : 2 * ∑ p ∈ pairs.toFinset, g p.1 p.2 = ∑ x : V, ∑ y : V, g x y := by
        have hpart :
            ∑ x : V, ∑ y : V, g x y =
              (∑ p ∈ pairs.toFinset, g p.1 p.2) +
              (∑ p ∈ pairs.toFinset, g p.2 p.1) := by
          rw [← Finset.sum_product']
          have hdisj : Disjoint pairs.toFinset (pairs.toFinset.image Prod.swap) := by
            rw [Finset.disjoint_left]
            intro p hp1 hp2
            simp only [Finset.mem_image, List.mem_toFinset] at hp2
            rcases hp2 with ⟨q, hq, rfl⟩
            have h1 := (hmem_pairs q.2 q.1).mp (List.mem_toFinset.mp hp1)
            have h2 := (hmem_pairs q.1 q.2).mp hq
            exact lt_asymm h1 h2
          have hswap :
              ∑ p ∈ pairs.toFinset, g p.2 p.1 =
                ∑ p ∈ pairs.toFinset.image Prod.swap, g p.1 p.2 := by
            rw [Finset.sum_image (fun _ _ _ _ h => Prod.swap_injective h)]
            rfl
          rw [hswap, ← Finset.sum_union hdisj]
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro p _ hp
          simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_image, not_or] at hp
          have h1 : ¬(idx p.1 < idx p.2) := fun h => hp.1 ((hmem_pairs p.1 p.2).mpr h)
          have h2 : ¬(idx p.2 < idx p.1) := fun h =>
            hp.2 ⟨(p.2, p.1), (hmem_pairs p.2 p.1).mpr h, rfl⟩
          have heq : p.1 = p.2 := idx.injective (le_antisymm (not_lt.mp h2) (not_lt.mp h1))
          rw [heq, hg_diag]
        have hsym : ∑ p ∈ pairs.toFinset, g p.2 p.1 = ∑ p ∈ pairs.toFinset, g p.1 p.2 :=
          Finset.sum_congr rfl fun p _ => hg_symm p.2 p.1
        linarith
      linarith
    have hbound_full : (∑ x : V, ∑ y : V, g x y) / 2 ≤ 2 * F.edgeLoad e := by
      have hrewrite :
          ∑ x : V, ∑ y : V, g x y =
            2 * ∑ x : V, ∑ z : V,
              (if A x = 0 then 0 else ((∑ y : V, D'.val x y) / A x) * pairEdgeLoad F x z e) := by
        unfold g
        have h1 :
            ∑ x : V, ∑ y : V, ∑ z : V,
              ((if A x = 0 then 0 else (D'.val x y / A x) * pairEdgeLoad F x z e) +
               (if A y = 0 then 0 else (D'.val x y / A y) * pairEdgeLoad F z y e)) =
            (∑ x : V, ∑ y : V, ∑ z : V,
              (if A x = 0 then 0 else (D'.val x y / A x) * pairEdgeLoad F x z e)) +
            (∑ x : V, ∑ y : V, ∑ z : V,
              (if A y = 0 then 0 else (D'.val x y / A y) * pairEdgeLoad F z y e)) := by
          simp only [Finset.sum_add_distrib]
        rw [h1]
        have htermA :
            ∑ x : V, ∑ y : V, ∑ z : V,
              (if A x = 0 then 0 else (D'.val x y / A x) * pairEdgeLoad F x z e) =
            ∑ x : V, ∑ z : V,
              (if A x = 0 then 0 else ((∑ y : V, D'.val x y) / A x) * pairEdgeLoad F x z e) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro z _
          by_cases hAx : A x = 0
          · simp [hAx]
          · simp only [hAx, ↓reduceIte]
            rw [← Finset.sum_mul, ← Finset.sum_div]
        have htermB :
            ∑ x : V, ∑ y : V, ∑ z : V,
              (if A y = 0 then 0 else (D'.val x y / A y) * pairEdgeLoad F z y e) =
            ∑ x : V, ∑ z : V,
              (if A x = 0 then 0 else ((∑ y : V, D'.val x y) / A x) * pairEdgeLoad F x z e) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro y _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro z _
          by_cases hAy : A y = 0
          · simp [hAy]
          · simp only [hAy, ↓reduceIte]
            rw [pairEdgeLoad_symm F z y e, ← Finset.sum_mul, ← Finset.sum_div]
            have hsym : ∑ x : V, D'.val x y = ∑ x : V, D'.val y x :=
              Finset.sum_congr rfl fun x _ => D'.symm x y
            rw [hsym]
        rw [htermA, htermB]
        ring
      rw [hrewrite]
      have hdiv :
          (2 * ∑ x : V, ∑ z : V,
            (if A x = 0 then 0 else ((∑ y : V, D'.val x y) / A x) * pairEdgeLoad F x z e)) / 2 =
          ∑ x : V, ∑ z : V,
            (if A x = 0 then 0 else ((∑ y : V, D'.val x y) / A x) * pairEdgeLoad F x z e) := by
        ring
      rw [hdiv]
      calc ∑ x : V, ∑ z : V,
            (if A x = 0 then 0 else ((∑ y : V, D'.val x y) / A x) * pairEdgeLoad F x z e)
          ≤ ∑ x : V, ∑ z : V, pairEdgeLoad F x z e := by
            apply Finset.sum_le_sum
            intro x _
            apply Finset.sum_le_sum
            intro z _
            by_cases hAx : A x = 0
            · simp [hAx, pairEdgeLoad_nonneg]
            · simp only [hAx, ↓reduceIte]
              have hAx_pos : 0 < A x := lt_of_le_of_ne (hA x) (Ne.symm hAx)
              have hratio : (∑ y : V, D'.val x y) / A x ≤ 1 :=
                (div_le_one hAx_pos).mpr ((Demand.respects_iff D' A).mp hD' x)
              calc ((∑ y : V, D'.val x y) / A x) * pairEdgeLoad F x z e
                  ≤ 1 * pairEdgeLoad F x z e :=
                    mul_le_mul_of_nonneg_right hratio (pairEdgeLoad_nonneg F x z e)
                _ = pairEdgeLoad F x z e := one_mul _
        _ ≤ 2 * F.edgeLoad e := sum_pairEdgeLoad_le_two_mul F e
    calc (pairs.map fun p =>
            ((allVerts.flatMap fun z => twoHopRoutesFor hA F D' p.1 p.2 z).map
              fun r => r.amount * (r.walk.edges.count e : ℝ)).sum).sum
        ≤ ∑ p ∈ pairs.toFinset, g p.1 p.2 := hsum_le
      _ = (∑ x : V, ∑ y : V, g x y) / 2 := hpairs_sum
      _ ≤ 2 * F.edgeLoad e := hbound_full
      _ ≤ 2 * ρ := by linarith [hF e]

/-- **Fact 2.1 (`\label{fact:product-demand}`, `arXiv:2602.15015` Section 2 & Appendix A)**:
if the `A`-product demand `D_A` is routable in `G` with congestion `1 / φ`, then `A` is
`(φ / 2)`-flow-expanding in `G`. -/
theorem fact_product_demand (G : SimpleGraph V) (A : V → ℝ) (hA : ∀ v, 0 ≤ A v) {φ : ℝ}
    (hrout : Routable G (productDemand A hA) (1 / φ)) :
    IsFlowExpanding G A (φ / 2) := by
  rw [isFlowExpanding_iff]
  intro D' hD'
  have h := routable_of_productDemand_routable G A hA hrout D' hD'
  have hEq : 2 * (1 / φ) = 1 / (φ / 2) := by ring
  rwa [hEq] at h

end ProductDemandProof

/-! ### Flow-expansion implies cut-expansion and structural base cases -/

section FlowExpansionProperties

variable {V : Type*} [Fintype V]

/-- Every walk from a vertex in `S` to a vertex outside `S` uses at least one edge of `δ_G(S)`. -/
private lemma walk_exists_mem_cutEdges {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]
    {S : Finset V} {u v : V} (p : G.Walk u v) (hu : u ∈ S) (hv : v ∉ S) :
    ∃ e ∈ cutEdges G S, e ∈ p.edges := by
  induction p with
  | nil => exact absurd hu hv
  | @cons a b c hab q ih =>
    by_cases hb : b ∈ S
    · obtain ⟨e, heS, heq⟩ := ih hb hv
      exact ⟨e, heS, List.mem_cons_of_mem _ heq⟩
    · refine ⟨s(a, b), ?_, List.mem_cons_self ..⟩
      rw [mem_cutEdges_iff]
      exact ⟨hab, Or.inl ⟨hu, hb⟩⟩

/-- **Flow expansion implies cut expansion** (Section 1 of `arXiv:2602.15015`):
every `φ`-flow-expanding nonnegative node-weighting `A` is `φ`-cut-expanding. -/
theorem IsFlowExpanding.isCutExpanding {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]
    {A : V → ℝ} (hA : ∀ v, 0 ≤ A v) {φ : ℝ} (hφ : 0 < φ)
    (hflow : IsFlowExpanding G A φ) :
    IsCutExpanding G A φ := by
  classical
  rw [isCutExpanding_iff]
  intro S _ _
  set aS := nodeWeightSum A S
  set aSc := nodeWeightSum A Sᶜ
  have haS : 0 ≤ aS := nodeWeightSum_nonneg hA S
  have haSc : 0 ≤ aSc := nodeWeightSum_nonneg hA Sᶜ
  by_cases hmin : min aS aSc = 0
  · rw [hmin, mul_zero]
    exact Nat.cast_nonneg _
  · have hmin_pos : 0 < min aS aSc := lt_of_le_of_ne (le_min haS haSc) (Ne.symm hmin)
    have hmax_pos : 0 < max aS aSc := lt_of_lt_of_le hmin_pos min_le_max
    let M := max aS aSc
    let D : Demand V :=
      { val := fun u v =>
          if (u ∈ S ∧ v ∈ Sᶜ) ∨ (u ∈ Sᶜ ∧ v ∈ S) then A u * A v / M else 0
        nonneg := fun u v => by
          split_ifs
          · exact div_nonneg (mul_nonneg (hA u) (hA v)) hmax_pos.le
          · exact le_rfl
        symm := fun u v => by
          by_cases h1 : (u ∈ S ∧ v ∈ Sᶜ) ∨ (u ∈ Sᶜ ∧ v ∈ S)
          · have h2 : (v ∈ S ∧ u ∈ Sᶜ) ∨ (v ∈ Sᶜ ∧ u ∈ S) := by tauto
            simp only [h1, h2, ↓reduceIte, mul_comm]
          · have h2 : ¬((v ∈ S ∧ u ∈ Sᶜ) ∨ (v ∈ Sᶜ ∧ u ∈ S)) := by tauto
            simp only [h1, h2, ↓reduceIte]
        diag_zero := fun u => by simp }
    have hD_resp : D.Respects A := by
      rw [Demand.respects_iff]
      intro x
      by_cases hx : x ∈ S
      · have hx' : x ∉ Sᶜ := by simpa using hx
        have hsum :
            ∑ y : V, D.val x y = ∑ y ∈ Sᶜ, A x * A y / M := by
          calc ∑ y : V, D.val x y
              = ∑ y : V, if y ∈ Sᶜ then A x * A y / M else 0 := by
                apply Finset.sum_congr rfl
                intro y _
                by_cases hy : y ∈ Sᶜ
                · simp [D, hx, hy]
                · simp [D, hx, hx', hy]
            _ = ∑ y ∈ Sᶜ, A x * A y / M := by
                rw [Finset.sum_ite_mem, Finset.univ_inter]
        rw [hsum, ← Finset.sum_div, ← Finset.mul_sum, ← nodeWeightSum_eq_sum]
        have hle : aSc / M ≤ 1 := (div_le_one hmax_pos).mpr (le_max_right aS aSc)
        calc A x * aSc / M = A x * (aSc / M) := by ring
          _ ≤ A x * 1 := mul_le_mul_of_nonneg_left hle (hA x)
          _ = A x := mul_one _
      · have hx' : x ∈ Sᶜ := by simpa using hx
        have hsum :
            ∑ y : V, D.val x y = ∑ y ∈ S, A x * A y / M := by
          calc ∑ y : V, D.val x y
              = ∑ y : V, if y ∈ S then A x * A y / M else 0 := by
                apply Finset.sum_congr rfl
                intro y _
                by_cases hy : y ∈ S
                · simp [D, hx, hx', hy]
                · simp [D, hx, hx', hy]
            _ = ∑ y ∈ S, A x * A y / M := by simp
        rw [hsum, ← Finset.sum_div, ← Finset.mul_sum, ← nodeWeightSum_eq_sum]
        have hle : aS / M ≤ 1 := (div_le_one hmax_pos).mpr (le_max_left aS aSc)
        calc A x * aS / M = A x * (aS / M) := by ring
          _ ≤ A x * 1 := mul_le_mul_of_nonneg_left hle (hA x)
          _ = A x := mul_one _
    have hrout := (isFlowExpanding_iff G A φ).mp hflow D hD_resp
    obtain ⟨_, F, hF⟩ := (routable_iff G D (1 / φ)).mp hrout
    have hcross_val : D.cutDemand S Sᶜ = min aS aSc := by
      rw [Demand.cutDemand_eq_sum]
      have hterm : ∀ s ∈ S, ∑ t ∈ Sᶜ, D.val s t = A s * aSc / M := by
        intro s hs
        calc ∑ t ∈ Sᶜ, D.val s t
            = ∑ t ∈ Sᶜ, A s * A t / M := by
              apply Finset.sum_congr rfl
              intro t ht
              simp [D, hs, ht]
          _ = A s * aSc / M := by
              rw [← Finset.sum_div, ← Finset.mul_sum, ← nodeWeightSum_eq_sum]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Finset.sum_mul, ← nodeWeightSum_eq_sum]
      change aS * aSc / max aS aSc = min aS aSc
      rcases le_total aS aSc with h | h
      · rw [max_eq_right h, min_eq_left h]
        have hpos : 0 < aSc := lt_of_lt_of_le hmin_pos (min_le_right _ _)
        exact mul_div_cancel_right₀ aS hpos.ne'
      · rw [max_eq_left h, min_eq_right h]
        have hpos : 0 < aS := lt_of_lt_of_le hmin_pos (min_le_left _ _)
        exact mul_div_cancel_left₀ aSc hpos.ne'
    have hdem_le_load : D.cutDemand S Sᶜ ≤ ∑ e ∈ cutEdges G S, F.edgeLoad e := by
      have hroute_cross :
          D.cutDemand S Sᶜ =
            (F.routes.map fun r =>
              if (r.src ∈ S ∧ r.dst ∈ Sᶜ) ∨ (r.dst ∈ S ∧ r.src ∈ Sᶜ)
              then r.amount else 0).sum := by
        rw [Demand.cutDemand_eq_sum]
        have hterm : ∀ s ∈ S, ∀ t ∈ Sᶜ,
            D.val s t = (F.routes.map fun r =>
              if s(r.src, r.dst) = s(s, t) then r.amount else 0).sum := by
          intro s hs t ht
          have hne : s ≠ t := fun h => by
            subst h; simp [hs] at ht
          convert (F.routes_demand s t hne).symm
        calc ∑ s ∈ S, ∑ t ∈ Sᶜ, D.val s t
            = ∑ s ∈ S, ∑ t ∈ Sᶜ,
                (F.routes.map fun r => if s(r.src, r.dst) = s(s, t) then r.amount else 0).sum :=
              Finset.sum_congr rfl fun s hs =>
                Finset.sum_congr rfl fun t ht => hterm s hs t ht
          _ = (F.routes.map fun r =>
                ∑ s ∈ S, ∑ t ∈ Sᶜ,
                  if s(r.src, r.dst) = s(s, t) then r.amount else 0).sum := by
              clear hterm
              induction F.routes with
              | nil => simp
              | cons r rs ih =>
                simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
          _ = (F.routes.map fun r =>
                if (r.src ∈ S ∧ r.dst ∈ Sᶜ) ∨ (r.dst ∈ S ∧ r.src ∈ Sᶜ)
                then r.amount else 0).sum := by
              congr 1
              apply List.map_congr_left
              intro r _
              by_cases h1 : r.src ∈ S ∧ r.dst ∈ Sᶜ
              · have hne : r.src ≠ r.dst := fun h => by
                  rw [h] at h1; simp [h1.1] at h1
                have hinner : ∀ s ∈ S,
                    (∑ t ∈ Sᶜ, if s(r.src, r.dst) = s(s, t) then r.amount else 0) =
                    if s = r.src then r.amount else 0 := by
                  intro s hs
                  by_cases hsr : s = r.src
                  · subst hsr
                    have hEq : ∀ t ∈ Sᶜ,
                        (if s(r.src, r.dst) = s(r.src, t) then r.amount else 0) =
                        if t = r.dst then r.amount else 0 := by
                      intro t _
                      simp [hne, eq_comm]
                    rw [Finset.sum_congr rfl hEq]
                    simp [h1.2]
                  · simp only [hsr, ↓reduceIte]
                    apply Finset.sum_eq_zero
                    intro t ht
                    have hne2 : s(r.src, r.dst) ≠ s(s, t) := by
                      intro hEq
                      rcases Sym2.eq_iff.mp hEq with ⟨h', _⟩ | ⟨_, h''⟩
                      · exact hsr h'.symm
                      · exact Finset.mem_compl.mp h1.2 (h'' ▸ hs)
                    simp [hne2]
                rw [Finset.sum_congr rfl hinner]
                simp [h1]
              · by_cases h2 : r.dst ∈ S ∧ r.src ∈ Sᶜ
                · have hne : r.src ≠ r.dst := fun h => by
                    rw [h] at h2; simp [h2.1] at h2
                  have hinner : ∀ s ∈ S,
                      (∑ t ∈ Sᶜ, if s(r.src, r.dst) = s(s, t) then r.amount else 0) =
                      if s = r.dst then r.amount else 0 := by
                    intro s hs
                    by_cases hsr : s = r.dst
                    · subst hsr
                      have hEq : ∀ t ∈ Sᶜ,
                          (if s(r.src, r.dst) = s(r.dst, t) then r.amount else 0) =
                          if t = r.src then r.amount else 0 := by
                        intro t _
                        simp [hne, eq_comm]
                      rw [Finset.sum_congr rfl hEq]
                      simp [h2.2]
                    · simp only [hsr, ↓reduceIte]
                      apply Finset.sum_eq_zero
                      intro t ht
                      have hne2 : s(r.src, r.dst) ≠ s(s, t) := by
                        intro hEq
                        rcases Sym2.eq_iff.mp hEq with ⟨h', _⟩ | ⟨_, h''⟩
                        · exact Finset.mem_compl.mp h2.2 (h' ▸ hs)
                        · exact hsr h''.symm
                      simp [hne2]
                  rw [Finset.sum_congr rfl hinner]
                  simp [h2]
                · simp only [h1, h2, or_self, ↓reduceIte]
                  apply Finset.sum_eq_zero
                  intro s hs
                  apply Finset.sum_eq_zero
                  intro t ht
                  have hne2 : s(r.src, r.dst) ≠ s(s, t) := by
                    intro hEq
                    rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · exact h1 ⟨hs, ht⟩
                    · exact h2 ⟨hs, ht⟩
                  simp [hne2]
      rw [hroute_cross]
      have hload_sum :
          ∑ e ∈ cutEdges G S, F.edgeLoad e =
            (F.routes.map fun r =>
              ∑ e ∈ cutEdges G S, r.amount * (r.walk.edges.count e : ℝ)).sum := by
        have hcongr : ∀ e ∈ cutEdges G S, F.edgeLoad e =
            (F.routes.map fun r => r.amount * (r.walk.edges.count e : ℝ)).sum :=
          fun e _ => F.edgeLoad_eq_sum e
        rw [Finset.sum_congr rfl hcongr]
        induction F.routes with
        | nil => simp
        | cons r rs ih =>
          simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
      rw [hload_sum]
      apply List.sum_le_sum
      intro r _
      by_cases hcross : (r.src ∈ S ∧ r.dst ∈ Sᶜ) ∨ (r.dst ∈ S ∧ r.src ∈ Sᶜ)
      · simp only [hcross, ↓reduceIte]
        have hex : ∃ e ∈ cutEdges G S, e ∈ r.walk.edges := by
          rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact walk_exists_mem_cutEdges r.walk h1 (Finset.mem_compl.mp h2)
          · obtain ⟨e, heS, her⟩ :=
              walk_exists_mem_cutEdges r.walk.reverse h1 (Finset.mem_compl.mp h2)
            rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at her
            exact ⟨e, heS, her⟩
        rcases hex with ⟨e₀, he₀S, he₀w⟩
        have hcnt : (1 : ℝ) ≤ (r.walk.edges.count e₀ : ℝ) := by
          exact_mod_cast List.count_pos_iff.mpr he₀w
        calc r.amount
            = r.amount * 1 := (mul_one _).symm
          _ ≤ r.amount * (r.walk.edges.count e₀ : ℝ) :=
              mul_le_mul_of_nonneg_left hcnt r.amount_nonneg
          _ ≤ ∑ e ∈ cutEdges G S, r.amount * (r.walk.edges.count e : ℝ) :=
              Finset.single_le_sum
                (f := fun e => r.amount * (r.walk.edges.count e : ℝ))
                (fun e _ => mul_nonneg r.amount_nonneg (Nat.cast_nonneg _)) he₀S
      · simp only [hcross, ↓reduceIte]
        exact Finset.sum_nonneg fun e _ => mul_nonneg r.amount_nonneg (Nat.cast_nonneg _)
    have hload_le_cut : ∑ e ∈ cutEdges G S, F.edgeLoad e ≤ (cutSize G S : ℝ) * (1 / φ) := by
      calc ∑ e ∈ cutEdges G S, F.edgeLoad e
          ≤ ∑ _e ∈ cutEdges G S, (1 / φ) := Finset.sum_le_sum fun e _ => hF e
        _ = (#(cutEdges G S) : ℝ) * (1 / φ) := by simp
        _ = (cutSize G S : ℝ) * (1 / φ) := by rw [card_cutEdges_eq_cutSize]
    have hcomb : min aS aSc ≤ (cutSize G S : ℝ) * (1 / φ) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb hφ.le
    calc φ * min aS aSc
        ≤ φ * ((cutSize G S : ℝ) * (1 / φ)) := hmul
      _ = (cutSize G S : ℝ) := by field_simp [hφ.ne']

/-- Every `φ`-flow-expander is a `φ`-cut-expander (Section 1 of `arXiv:2602.15015`). -/
theorem IsFlowExpander.isCutExpander {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]
    {φ : ℝ} (hφ : 0 < φ) (hflow : IsFlowExpander G φ) :
    IsCutExpander G φ := by
  rw [isCutExpander_iff]
  exact ((isFlowExpander_iff G φ).mp hflow).isCutExpanding
    (fun v => by rw [degWeight_apply]; exact Nat.cast_nonneg _) hφ

/-- If the support of `A` has at most one vertex, then every `A`-respecting demand is zero, so
`A` is `φ`-flow-expanding for every `φ > 0`. -/
theorem isFlowExpanding_of_card_support_le_one (G : SimpleGraph V) {A : V → ℝ}
    (hA : ∀ v, 0 ≤ A v) (hcard : #(weightSupport A) ≤ 1) {φ : ℝ} (hφ : 0 < φ) :
    IsFlowExpanding G A φ := by
  rw [isFlowExpanding_iff]
  intro D hD
  have hzero : D = Demand.zero := by
    ext u v
    by_cases huv : u = v
    · subst huv; simp [D.diag_zero]
    · by_cases hAu : 0 < A u
      · by_cases hAv : 0 < A v
        · have hu : u ∈ weightSupport A := mem_weightSupport_iff.mpr hAu
          have hv : v ∈ weightSupport A := mem_weightSupport_iff.mpr hAv
          have heq : u = v := Finset.card_le_one.mp hcard u hu v hv
          exact absurd heq huv
        · have hAv0 : A v = 0 := le_antisymm (not_lt.mp hAv) (hA v)
          have hle : D.val v u ≤ 0 := by
            have h1 : D.val v u ≤ ∑ y : V, D.val v y :=
              Finset.single_le_sum (fun y _ => D.nonneg v y) (Finset.mem_univ u)
            linarith [(Demand.respects_iff D A).mp hD v]
          rw [D.symm u v, Demand.zero_val]
          exact le_antisymm hle (D.nonneg v u)
      · have hAu0 : A u = 0 := le_antisymm (not_lt.mp hAu) (hA u)
        have hle : D.val u v ≤ 0 := by
          have h1 : D.val u v ≤ ∑ y : V, D.val u y :=
            Finset.single_le_sum (fun y _ => D.nonneg u y) (Finset.mem_univ v)
          linarith [(Demand.respects_iff D A).mp hD u]
        rw [Demand.zero_val]
        exact le_antisymm hle (D.nonneg u v)
  rw [hzero]
  exact routable_zero_demand G (div_nonneg zero_le_one hφ.le)

/-- An integral node-weighting with `|A| ≤ 1` has support of size at most `1`, hence is
`φ`-flow-expanding in any graph `G` for all `φ > 0`. -/
theorem isFlowExpanding_of_natWeight_total_le_one (G : SimpleGraph V) {A : V → ℕ}
    (htot : ∑ v : V, A v ≤ 1) {φ : ℝ} (hφ : 0 < φ) :
    IsFlowExpanding G (natWeight A) φ := by
  apply isFlowExpanding_of_card_support_le_one G (natWeight_nonneg A) _ hφ
  have hsub : #(weightSupport (natWeight A)) ≤ ∑ v : V, A v := by
    calc #(weightSupport (natWeight A))
        = ∑ _v ∈ weightSupport (natWeight A), 1 := by simp
      _ ≤ ∑ v ∈ weightSupport (natWeight A), A v := by
          apply Finset.sum_le_sum
          intro v hv
          rw [mem_weightSupport_iff, natWeight_apply] at hv
          exact_mod_cast hv
      _ ≤ ∑ v : V, A v := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  exact hsub.trans htot

/-- Degree monotonicity on induced subgraphs: if `deg_G|_U` is `φ`-flow-expanding in `G[U]`,
then `G[U]` is a `φ`-flow-expander. This is used in deriving Theorem 1.1 from Theorem 3.1
(`arXiv:2602.15015` Section 3). -/
theorem isFlowExpander_induce_of_degWeight (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Set V) [Fintype U] [DecidableRel (G.induce U).Adj] {φ : ℝ}
    (h : IsFlowExpanding (G.induce U) (fun u : U => degWeight G u.1) φ) :
    IsFlowExpander (G.induce U) φ := by
  classical
  rw [isFlowExpander_iff]
  apply h.mono_weight
  intro u
  rw [degWeight_apply, degWeight_apply]
  norm_cast
  have hcard : #((G.induce U).neighborFinset u) ≤ #(G.neighborFinset u.1) := by
    have hinj : Function.Injective (Subtype.val : U → V) := Subtype.val_injective
    calc #((G.induce U).neighborFinset u)
        = #(((G.induce U).neighborFinset u).image Subtype.val) :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ #(G.neighborFinset u.1) := by
          apply Finset.card_le_card
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨w, hw, rfl⟩
          rw [SimpleGraph.mem_neighborFinset] at hw ⊢
          exact hw
  simpa [SimpleGraph.card_neighborFinset_eq_degree] using hcard

/-- If `G ≤ H` and `A` is `φ`-flow-expanding in `G`, then `A` is `φ`-flow-expanding in `H`. -/
theorem IsFlowExpanding.of_le {G H : SimpleGraph V} (hGH : G ≤ H) {A : V → ℝ} {φ : ℝ}
    (h : IsFlowExpanding G A φ) : IsFlowExpanding H A φ := by
  rw [isFlowExpanding_iff] at h ⊢
  exact fun D hD => (h D hD).of_le hGH

end FlowExpansionProperties

end Papers.arxiv_2602_15015
