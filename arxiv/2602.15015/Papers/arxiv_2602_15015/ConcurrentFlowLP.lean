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
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concurrent Multi-Commodity Flow Linear Program and Strong Duality

This module formalizes the primal/dual Concurrent Multi-Commodity Flow Linear Program from
Section 3.1 of Nikhil Bansal, Arun Jambulapati, and Thatchaphol Saranurak, *Expander Decomposition
with Almost Optimal Overhead* (`arXiv:2602.15015`):

- **Primal LP**: minimize congestion `κ ≥ 0` subject to routing every unordered pair demand
  `D(u, v)` along simple paths with total load on each edge `e ∈ E(G)` at most `κ`.
- **Dual LP**: maximize `∑_{\{u, v\}} D(u, v) dist_ℓ(u, v)` over nonnegative edge lengths
  `ℓ : E(G) → ℝ≥0` with `∑_{e ∈ E(G)} ℓ_e ≤ 1`.

Using finite-dimensional linear programming strong duality
(`Matrix.exists_isGreatest_isLeast_dotProduct_of_nonneg` from `CslibFrontier`), we prove exact
weak and strong duality and the Step 1 dichotomy of Algorithm 1.

## Main results

- `Papers.arxiv_2602_15015.concurrent_flow_weak_duality`: weak duality
  `∑_{\{u,v\}} D(u, v) dist_ℓ(u, v) ≤ κ * ∑_e ℓ_e`.
- `Papers.arxiv_2602_15015.concurrent_flow_strong_duality`: exact strong duality achieving the
  common optimum `κ*` for any demand supported on reachable pairs.
- `Papers.arxiv_2602_15015.concurrent_flow_lp_dichotomy`: Step 1 of Algorithm 1
  (`arXiv:2602.15015` Section 3.1).
-/

public section

namespace Papers.arxiv_2602_15015

open Finset Matrix

section ConcurrentFlowLP

variable {V : Type*} [Fintype V]

private lemma list_map_sum_eq_sum_count [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (ℓ : EdgeLength G) (l : List (Sym2 V)) (hsub : ∀ e ∈ l, e ∈ G.edgeFinset) :
    (l.map ℓ.len).sum = ∑ e ∈ G.edgeFinset, (l.count e : ℝ) * ℓ.len e := by
  induction l with
  | nil => simp
  | cons e₀ es ih =>
    simp only [List.map_cons, List.sum_cons]
    have he₀ : e₀ ∈ G.edgeFinset := hsub e₀ (List.mem_cons_self ..)
    have hsub' : ∀ e ∈ es, e ∈ G.edgeFinset := fun e he => hsub e (List.mem_cons_of_mem _ he)
    rw [ih hsub']
    have hcnt : ∀ e ∈ G.edgeFinset,
        (((e₀ :: es).count e : ℕ) : ℝ) * ℓ.len e =
          (if e = e₀ then ℓ.len e₀ else 0) + (es.count e : ℝ) * ℓ.len e := by
      intro e _
      by_cases h : e = e₀
      · subst h; simp [List.count_cons_self]; ring
      · have hne : (e₀ == e) = false := beq_false_of_ne (Ne.symm h)
        simp [List.count_cons, h, hne]
    rw [Finset.sum_congr rfl hcnt, Finset.sum_add_distrib]
    simp [he₀]

/-- **Weak duality** for the Concurrent Multi-Commodity Flow LP (Section 3.1 of
`arXiv:2602.15015`): for any feasible multi-commodity flow `F` routing `D` with congestion at most
`κ` and any nonnegative edge length `ℓ`,
`∑_{\{u, v\}} D(u, v) dist_ℓ(u, v) ≤ κ * ∑_{e ∈ E(G)} ℓ_e`. -/
theorem concurrent_flow_weak_duality {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : Demand V} (F : MulticommodityFlow G D) {κ : ℝ} (hκ : ∀ e : Sym2 V, F.edgeLoad e ≤ κ)
    (ℓ : EdgeLength G) :
    unorderedPairSum (fun u v => D.val u v * weightedDistReal G ℓ u v) ≤ κ * ℓ.totalLength := by
  classical
  have hwalk_eq : ∀ r : FlowRoute G,
      r.amount * weightedWalkLen ℓ r.walk =
        ∑ e ∈ G.edgeFinset, (r.amount * (r.walk.edges.count e : ℝ)) * ℓ.len e := by
    intro r
    rw [weightedWalkLen_eq_sum]
    have hlist := list_map_sum_eq_sum_count ℓ r.walk.edges fun e he =>
      SimpleGraph.mem_edgeFinset.mpr (r.walk.edges_subset_edgeSet he)
    rw [hlist, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  have hroute_le :
      (F.routes.map fun r => r.amount * weightedDistReal G ℓ r.src r.dst).sum ≤
        κ * ℓ.totalLength := by
    calc (F.routes.map fun r => r.amount * weightedDistReal G ℓ r.src r.dst).sum
        ≤ (F.routes.map fun r => r.amount * weightedWalkLen ℓ r.walk).sum := by
          apply List.sum_le_sum
          intro r _
          exact mul_le_mul_of_nonneg_left (weightedDistReal_le_of_walk ℓ r.walk) r.amount_nonneg
      _ = (F.routes.map fun r =>
            ∑ e ∈ G.edgeFinset, (r.amount * (r.walk.edges.count e : ℝ)) * ℓ.len e).sum := by
          congr 1
          exact List.map_congr_left fun r _ => hwalk_eq r
      _ = ∑ e ∈ G.edgeFinset, F.edgeLoad e * ℓ.len e := by
          have hcomm :
              (F.routes.map fun r =>
                ∑ e ∈ G.edgeFinset, (r.amount * (r.walk.edges.count e : ℝ)) * ℓ.len e).sum =
              ∑ e ∈ G.edgeFinset,
                (F.routes.map fun r => (r.amount * (r.walk.edges.count e : ℝ)) * ℓ.len e).sum := by
            clear hκ hwalk_eq
            induction F.routes with
            | nil => simp
            | cons r rs ih =>
              simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
          rw [hcomm]
          apply Finset.sum_congr rfl
          intro e _
          rw [F.edgeLoad_eq_sum e]
          clear hκ hwalk_eq
          induction F.routes with
          | nil => simp
          | cons r rs ih =>
            simp only [List.map_cons, List.sum_cons, add_mul, ih]
      _ ≤ ∑ e ∈ G.edgeFinset, κ * ℓ.len e := by
          apply Finset.sum_le_sum
          intro e _
          exact mul_le_mul_of_nonneg_right (hκ e) (ℓ.nonneg e)
      _ = κ * ℓ.totalLength := by
          rw [← Finset.mul_sum, ← ℓ.totalLength_eq_sum]
  have hdem_le :
      unorderedPairSum (fun u v => D.val u v * weightedDistReal G ℓ u v) ≤
        (F.routes.map fun r => r.amount * weightedDistReal G ℓ r.src r.dst).sum := by
    have hsym : ∀ u v, D.val u v * weightedDistReal G ℓ u v =
        D.val v u * weightedDistReal G ℓ v u := fun u v => by
      rw [D.symm u v, weightedDistReal_comm]
    have hdiag : ∀ u, D.val u u * weightedDistReal G ℓ u u = 0 := fun u => by
      simp [D.diag_zero]
    rw [unorderedPairSum_eq_sum_sym2 hsym hdiag]
    have hterm : ∀ p ∈ Finset.univ.filter (fun p : Sym2 V => ¬p.IsDiag),
        Sym2.lift ⟨fun u v => D.val u v * weightedDistReal G ℓ u v, hsym⟩ p =
          (F.routes.map fun r =>
            if s(r.src, r.dst) = p then
              r.amount * weightedDistReal G ℓ r.src r.dst
            else 0).sum := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      induction p using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp hp
        simp only [Sym2.lift_mk]
        rw [← F.routes_demand a b hab]
        clear hκ hwalk_eq hroute_le
        induction F.routes with
        | nil => simp
        | cons r rs ih =>
          simp only [List.map_cons, List.sum_cons, add_mul, ih]
          congr 1
          by_cases h : s(r.src, r.dst) = s(a, b)
          · have hdist : weightedDistReal G ℓ r.src r.dst = weightedDistReal G ℓ a b := by
              rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rfl
              · exact weightedDistReal_comm G ℓ _ _
            simp only [h, ↓reduceIte, hdist]
          · simp only [h, ↓reduceIte, zero_mul]
    rw [Finset.sum_congr rfl hterm]
    clear hκ hwalk_eq hroute_le hterm
    induction F.routes with
    | nil => simp
    | cons r rs ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
      have hhead :
          ∑ p ∈ Finset.univ.filter (fun p : Sym2 V => ¬p.IsDiag),
            (if s(r.src, r.dst) = p then r.amount * weightedDistReal G ℓ r.src r.dst else 0) ≤
            r.amount * weightedDistReal G ℓ r.src r.dst := by
        rw [Finset.sum_ite_eq]
        split_ifs
        · exact le_rfl
        · exact mul_nonneg r.amount_nonneg (weightedDistReal_nonneg G ℓ r.src r.dst)
      linarith
  exact hdem_le.trans hroute_le

/-- **Strong duality** for the Concurrent Multi-Commodity Flow LP (Section 3.1 of
`arXiv:2602.15015`): if every pair `{u, v}` with positive demand `D(u, v) > 0` is reachable in `G`,
then there exists a common optimum `κ* ≥ 0` such that:
1. `D` is routable in `G` with congestion `κ*` (and not with any strictly smaller congestion),
2. there exists a nonnegative edge length `ℓ` with `ℓ.totalLength ≤ 1` achieving
   `unorderedPairSum (fun u v => D.val u v * weightedDistReal G ℓ u v) = κ*`. -/
theorem concurrent_flow_strong_duality (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Demand V) (hreach : ∀ u v, 0 < D.val u v → G.Reachable u v) :
    ∃ κ : ℝ, 0 ≤ κ ∧
      Routable G D κ ∧
      (∀ κ', Routable G D κ' → κ ≤ κ') ∧
      ∃ ℓ : EdgeLength G, ℓ.totalLength ≤ 1 ∧
        unorderedPairSum (fun u v => D.val u v * weightedDistReal G ℓ u v) = κ := by
  classical
  -- Index canonical unordered pairs `p = (u, v)` with `idx u < idx v`.
  let idx : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let PairIdx := {p : V × V // idx p.1 < idx p.2}
  let PathVar := Σ p : PairIdx, G.Path p.1.1 p.1.2
  let _ : ∀ p : PairIdx, Fintype (G.Path p.1.1 p.1.2) :=
    fun p => @Fintype.ofFinite _ (finite_path G p.1.1 p.1.2)
  let EdgeIdx := {e : Sym2 V // e ∈ G.edgeFinset}
  -- LP matrix `A : Matrix (Unit ⊕ PathVar) (EdgeIdx ⊕ PairIdx) ℝ`.
  let A : Matrix (Unit ⊕ PathVar) (EdgeIdx ⊕ PairIdx) ℝ := fun row col =>
    match row, col with
    | Sum.inl _, Sum.inl _ => 1
    | Sum.inl _, Sum.inr _ => 0
    | Sum.inr pw, Sum.inl e => -((pw.2.1.edges.count e.1 : ℕ) : ℝ)
    | Sum.inr pw, Sum.inr q => if q = pw.1 then 1 else 0
  let b : Unit ⊕ PathVar → ℝ := fun row =>
    match row with
    | Sum.inl _ => 1
    | Sum.inr _ => 0
  let c : EdgeIdx ⊕ PairIdx → ℝ := fun col =>
    match col with
    | Sum.inl _ => 0
    | Sum.inr p => D.val p.1.1 p.1.2
  -- Dual feasibility: `x = 0` is feasible (`0 ≤ 1`, `0 ≤ 0`).
  have hDualFeas : ∃ x : EdgeIdx ⊕ PairIdx → ℝ, 0 ≤ x ∧ A *ᵥ x ≤ b := by
    refine ⟨0, le_rfl, ?_⟩
    rw [Matrix.mulVec_zero]
    intro row
    cases row with
    | inl u => cases u; simp [b]
    | inr w => simp [b]
  -- Primal feasibility: pick one simple path per pair with positive demand.
  have hPrimalFeas : ∃ y : Unit ⊕ PathVar → ℝ, 0 ≤ y ∧ c ≤ y ᵥ* A := by
    let choosePath : ∀ p : PairIdx, 0 < D.val p.1.1 p.1.2 → G.Path p.1.1 p.1.2 :=
      fun p hp => Classical.choice ((hreach p.1.1 p.1.2 hp).elim_path Nonempty.intro)
    let f : PathVar → ℝ := fun ⟨p, w⟩ =>
      if hp : 0 < D.val p.1.1 p.1.2 then
        if w = choosePath p hp then D.val p.1.1 p.1.2 else 0
      else 0
    have hf_nonneg : ∀ pw : PathVar, 0 ≤ f pw := fun ⟨p, w⟩ => by
      dsimp only [f]
      split_ifs
      · exact D.nonneg _ _
      · exact le_rfl
      · exact le_rfl
    let κ₀ : ℝ := ∑ pw : PathVar, f pw
    let y : Unit ⊕ PathVar → ℝ := fun r => match r with
      | Sum.inl () => κ₀
      | Sum.inr pw => f pw
    refine ⟨y, ?_, ?_⟩
    · intro r
      cases r with
      | inl u => cases u; exact Finset.sum_nonneg fun pw _ => hf_nonneg pw
      | inr pw => exact hf_nonneg pw
    · intro col
      cases col with
      | inl e =>
        change 0 ≤ (y ᵥ* A) (Sum.inl e)
        simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
          A, y, mul_one, mul_neg, Finset.sum_neg_distrib]
        have hle : ∑ pw : PathVar, f pw * (pw.2.1.edges.count e.1 : ℝ) ≤ κ₀ := by
          dsimp only [κ₀]
          apply Finset.sum_le_sum
          intro pw _
          have hcnt : pw.2.1.edges.count e.1 ≤ 1 := pw.2.2.isTrail.count_edges_le_one e.1
          have hcntR : (pw.2.1.edges.count e.1 : ℝ) ≤ 1 := by exact_mod_cast hcnt
          calc f pw * (pw.2.1.edges.count e.1 : ℝ)
              ≤ f pw * 1 := mul_le_mul_of_nonneg_left hcntR (hf_nonneg pw)
            _ = f pw := mul_one _
        linarith
      | inr p =>
        change D.val p.1.1 p.1.2 ≤ (y ᵥ* A) (Sum.inr p)
        simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
          A, y, mul_zero, zero_add]
        by_cases hp : 0 < D.val p.1.1 p.1.2
        · let w₀ : PathVar := ⟨p, choosePath p hp⟩
          have hterm_nonneg : ∀ pw : PathVar,
              0 ≤ f pw * (if p = pw.1 then (1 : ℝ) else 0) := fun pw =>
            mul_nonneg (hf_nonneg pw) (by split_ifs <;> norm_num)
          have hsingle := Finset.single_le_sum (f := fun pw : PathVar =>
            f pw * (if p = pw.1 then (1 : ℝ) else 0)) (fun pw _ => hterm_nonneg pw)
            (Finset.mem_univ w₀)
          have hw0 : f w₀ * (if p = w₀.1 then (1 : ℝ) else 0) = D.val p.1.1 p.1.2 := by
            simp [w₀, f, hp]
          linarith
        · have h0 : D.val p.1.1 p.1.2 = 0 := le_antisymm (not_lt.mp hp) (D.nonneg _ _)
          rw [h0]
          exact Finset.sum_nonneg fun pw _ =>
            mul_nonneg (hf_nonneg pw) (by split_ifs <;> norm_num)
  -- Apply CslibFrontier LP Strong Duality!
  obtain ⟨v, hMax, hMin⟩ :=
    Matrix.exists_isGreatest_isLeast_dotProduct_of_nonneg A b c hDualFeas hPrimalFeas
  obtain ⟨⟨x, ⟨hx_nonneg, hAx_le⟩, hcx_eq⟩, _⟩ := hMax
  obtain ⟨⟨y, ⟨hy_nonneg, hc_le⟩, hyb_eq⟩, _⟩ := hMin
  -- Compute `y ⬝ᵥ b = y (inl ())`.
  have hv_eq_κ : v = y (Sum.inl ()) := by
    rw [← hyb_eq]
    simp [dotProduct, Fintype.sum_sum_type, b]
  have hv_nonneg : 0 ≤ v := hv_eq_κ ▸ hy_nonneg (Sum.inl ())
  -- Extract dual edge lengths `ℓ` and verify `ℓ.totalLength ≤ 1` and dual value `≥ v`.
  let ℓ : EdgeLength G :=
    { len := fun e => if he : e ∈ G.edgeFinset then x (Sum.inl ⟨e, he⟩) else 0
      nonneg := fun e => by
        split_ifs with he
        · exact hx_nonneg (Sum.inl ⟨e, he⟩)
        · exact le_rfl }
  have hℓ_total : ℓ.totalLength ≤ 1 := by
    rw [ℓ.totalLength_eq_sum]
    have hrow := hAx_le (Sum.inl ())
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, A, b, one_mul, zero_mul,
      Finset.sum_const_zero, add_zero] at hrow
    have hsum : ∑ e ∈ G.edgeFinset, ℓ.len e = ∑ e : EdgeIdx, x (Sum.inl e) := by
      rw [← Finset.sum_coe_sort G.edgeFinset (fun e => ℓ.len e)]
      apply Finset.sum_congr rfl
      intro e _
      simp [ℓ, e.2]
    linarith
  have hdual_ge :
      v ≤ unorderedPairSum (fun u v => D.val u v * weightedDistReal G ℓ u v) := by
    have hcx : v = ∑ p : PairIdx, D.val p.1.1 p.1.2 * x (Sum.inr p) := by
      rw [← hcx_eq]
      simp [dotProduct, Fintype.sum_sum_type, c]
    have hpair_sum :
        unorderedPairSum (fun u v => D.val u v * weightedDistReal G ℓ u v) =
          ∑ p : PairIdx, D.val p.1.1 p.1.2 * weightedDistReal G ℓ p.1.1 p.1.2 := by
      rw [unorderedPairSum_eq_half_sum]
      let g : V → V → ℝ := fun u v => D.val u v * weightedDistReal G ℓ u v
      have hg_symm : ∀ u v, g u v = g v u := fun u v => by
        dsimp only [g]; rw [D.symm u v, weightedDistReal_comm]
      have hg_diag : ∀ u, g u u = 0 := fun u => by simp [g, D.diag_zero]
      have h2 : 2 * ∑ p : PairIdx, g p.1.1 p.1.2 = ∑ u : V, ∑ v : V, g u v := by
        let S : Finset (V × V) := Finset.univ.filter fun p : V × V => idx p.1 < idx p.2
        have hS_eq : ∑ p : PairIdx, g p.1.1 p.1.2 = ∑ p ∈ S, g p.1 p.2 := by
          exact (Finset.sum_subtype S (p := fun p : V × V => idx p.1 < idx p.2)
            (fun _ => by simp [S]) (fun q : V × V => g q.1 q.2)).symm
        rw [hS_eq]
        have hdisj : Disjoint S (S.image Prod.swap) := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
          rcases hp2 with ⟨q, hq, rfl⟩
          exact lt_asymm hp1 hq
        have hswap : ∑ p ∈ S.image Prod.swap, g p.1 p.2 = ∑ p ∈ S, g p.1 p.2 := by
          rw [Finset.sum_image (fun _ _ _ _ h => Prod.swap_injective h)]
          exact Finset.sum_congr rfl fun p _ => hg_symm p.2 p.1
        have hunion : ∑ u : V, ∑ v : V, g u v = ∑ p ∈ S ∪ S.image Prod.swap, g p.1 p.2 := by
          rw [← Finset.sum_product']
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro p _ hp
          simp only [Finset.mem_union, S, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_image, not_or] at hp
          have h1 : ¬(idx p.1 < idx p.2) := hp.1
          have h2' : ¬(idx p.2 < idx p.1) := fun h => hp.2 ⟨(p.2, p.1), h, rfl⟩
          have heq : p.1 = p.2 := idx.injective (le_antisymm (not_lt.mp h2') (not_lt.mp h1))
          rw [heq, hg_diag]
        rw [hunion, Finset.sum_union hdisj, hswap]
        ring
      linarith
    rw [hcx, hpair_sum]
    apply Finset.sum_le_sum
    intro p _
    by_cases hp : 0 < D.val p.1.1 p.1.2
    · apply mul_le_mul_of_nonneg_left _ (D.nonneg _ _)
      obtain ⟨w₀, hw₀⟩ := weightedDist_achieved_by_path G ℓ (hreach p.1.1 p.1.2 hp)
      have hrow := hAx_le (Sum.inr ⟨p, w₀⟩)
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, A, b] at hrow
      have hsum_d :
          ∑ q : PairIdx, (if q = p then (1 : ℝ) else 0) * x (Sum.inr q) = x (Sum.inr p) := by
        simp
      have hsum_e :
          ∑ e : EdgeIdx, -((w₀.1.edges.count e.1 : ℕ) : ℝ) * x (Sum.inl e) =
            -weightedWalkLen ℓ w₀.1 := by
        rw [weightedWalkLen_eq_sum]
        have hlist :
            (w₀.1.edges.map ℓ.len).sum =
              ∑ e : EdgeIdx, (w₀.1.edges.count e.1 : ℝ) * x (Sum.inl e) := by
          have hfin := list_map_sum_eq_sum_count ℓ w₀.1.edges fun e he =>
            SimpleGraph.mem_edgeFinset.mpr (w₀.1.edges_subset_edgeSet he)
          rw [hfin, ← Finset.sum_coe_sort G.edgeFinset]
          apply Finset.sum_congr rfl
          intro e _
          simp [ℓ, e.2]
        rw [hlist, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun e _ => by ring
      rw [hsum_d, hsum_e] at hrow
      have hdist_eq : weightedDistReal G ℓ p.1.1 p.1.2 = weightedWalkLen ℓ w₀.1 := by
        rw [weightedDistReal_eq_toReal, ← hw₀,
          ENNReal.toReal_ofReal (weightedWalkLen_nonneg ℓ w₀.1)]
      linarith
    · have h0 : D.val p.1.1 p.1.2 = 0 := le_antisymm (not_lt.mp hp) (D.nonneg _ _)
      simp [h0]
  -- Extract primal flow `F` routing `D` with congestion `≤ v`.
  have hRout : Routable G D v := by
    rw [routable_iff]
    -- For each `p : PairIdx`, let `S_p = ∑_{w : Path p} y (inr ⟨p, w⟩) ≥ D(p)`.
    -- Scale each path `w` by `D(p) / S_p ∈ [0, 1]` so demands hold with exact equality!
    let sumFor : PairIdx → ℝ := fun p => ∑ w : G.Path p.1.1 p.1.2, y (Sum.inr ⟨p, w⟩)
    have hsumFor_ge : ∀ p : PairIdx, D.val p.1.1 p.1.2 ≤ sumFor p := by
      intro p
      have hcol := hc_le (Sum.inr p)
      change D.val p.1.1 p.1.2 ≤ (y ᵥ* A) (Sum.inr p) at hcol
      simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
        A, mul_zero, zero_add] at hcol
      have hsig :
          ∑ pw : PathVar, y (Sum.inr pw) * (if p = pw.1 then (1 : ℝ) else 0) = sumFor p := by
        dsimp only [PathVar]
        rw [Fintype.sum_sigma]
        have hinner : ∀ q : PairIdx,
            (∑ w : G.Path q.1.1 q.1.2, y (Sum.inr ⟨q, w⟩) * (if p = q then (1 : ℝ) else 0)) =
              if p = q then sumFor q else 0 := by
          intro q
          by_cases hpq : p = q
          · subst hpq; simp [sumFor]
          · simp [hpq]
        rw [Finset.sum_congr rfl fun q _ => hinner q]
        simp
      linarith
    let scale : PairIdx → ℝ := fun p =>
      if sumFor p = 0 then 0 else D.val p.1.1 p.1.2 / sumFor p
    have hscale_nonneg : ∀ p : PairIdx, 0 ≤ scale p := fun p => by
      dsimp only [scale]
      split_ifs
      · exact le_rfl
      · exact div_nonneg (D.nonneg _ _) (Finset.sum_nonneg fun w _ => hy_nonneg (Sum.inr ⟨p, w⟩))
    have hscale_le_one : ∀ p : PairIdx, scale p ≤ 1 := fun p => by
      dsimp only [scale]
      split_ifs with h0
      · exact zero_le_one
      · have hpos : 0 < sumFor p :=
          lt_of_le_of_ne (Finset.sum_nonneg fun w _ => hy_nonneg (Sum.inr ⟨p, w⟩)) (Ne.symm h0)
        exact (div_le_one hpos).mpr (hsumFor_ge p)
    let allPathVars : List PathVar := Finset.univ.toList
    have hall_nodup : allPathVars.Nodup := Finset.nodup_toList _
    let routes : List (FlowRoute G) := allPathVars.map fun pw =>
      { src := pw.1.1.1
        dst := pw.1.1.2
        walk := pw.2.1
        amount := scale pw.1 * y (Sum.inr pw)
        amount_nonneg := mul_nonneg (hscale_nonneg pw.1) (hy_nonneg (Sum.inr pw)) }
    refine ⟨hv_nonneg, ⟨routes, ?_⟩, ?_⟩
    · intro u v' huv
      let a := if idx u < idx v' then u else v'
      let b' := if idx u < idx v' then v' else u
      have hab_lt : idx a < idx b' := by
        have hne : idx u ≠ idx v' := fun h => huv (idx.injective h)
        rcases lt_or_gt_of_ne hne with h | h
        · simp [a, b', h]
        · simp [a, b', not_lt_of_gt h, h]
      let p₀ : PairIdx := ⟨(a, b'), hab_lt⟩
      have hsab : s(a, b') = s(u, v') := by
        by_cases h : idx u < idx v'
        · simp [a, b', h]
        · simp [a, b', h, Sym2.eq_swap]
      have hDab : D.val a b' = D.val u v' := by
        by_cases h : idx u < idx v'
        · simp [a, b', h]
        · simp [a, b', h, D.symm]
      rw [← hDab]
      dsimp only [routes]
      rw [List.map_map]
      have hsum_list :
          (allPathVars.map fun pw : PathVar =>
            if s(pw.1.1.1, pw.1.1.2) = s(u, v') then scale pw.1 * y (Sum.inr pw) else 0).sum =
          ∑ pw : PathVar,
            if pw.1 = p₀ then scale pw.1 * y (Sum.inr pw) else 0 := by
        have hfs : allPathVars.toFinset = Finset.univ := by
          ext pw; simp [allPathVars]
        rw [← List.sum_toFinset _ hall_nodup, hfs]
        apply Finset.sum_congr rfl
        intro pw _
        have hiff : s(pw.1.1.1, pw.1.1.2) = s(u, v') ↔ pw.1 = p₀ := by
          rw [← hsab]
          constructor
          · intro hEq
            apply Subtype.ext
            rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Prod.ext h1 h2
            · have hlt := pw.1.2
              rw [h1, h2] at hlt
              exact absurd hlt (lt_asymm hab_lt)
          · intro hEq; rw [hEq]
        simp [hiff]
      dsimp only [Function.comp_def]
      rw [hsum_list]
      dsimp only [PathVar]
      rw [Fintype.sum_sigma]
      have hinner : ∀ q : PairIdx,
          (∑ w : G.Path q.1.1 q.1.2, if q = p₀ then scale q * y (Sum.inr ⟨q, w⟩) else 0) =
            if q = p₀ then scale p₀ * sumFor p₀ else 0 := by
        intro q
        by_cases hq : q = p₀
        · subst hq; simp [sumFor, Finset.mul_sum]
        · simp [hq]
      rw [Finset.sum_congr rfl fun q _ => hinner q]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      dsimp only [scale]
      by_cases h0 : sumFor p₀ = 0
      · simp only [h0, ↓reduceIte, zero_mul]
        have hle := hsumFor_ge p₀
        rw [h0] at hle
        exact (le_antisymm hle (D.nonneg _ _)).symm
      · simp only [h0, ↓reduceIte]
        exact div_mul_cancel₀ _ h0
    · intro e
      by_cases he : e ∈ G.edgeFinset
      · rw [MulticommodityFlow.edgeLoad_eq_sum]
        dsimp only [routes]
        rw [List.map_map]
        have hfs : allPathVars.toFinset = Finset.univ := by
          ext pw; simp [allPathVars]
        have hsum_eq :
            (allPathVars.map fun pw : PathVar =>
              scale pw.1 * y (Sum.inr pw) * (pw.2.1.edges.count e : ℝ)).sum =
            ∑ pw : PathVar, scale pw.1 * y (Sum.inr pw) * (pw.2.1.edges.count e : ℝ) := by
          rw [← List.sum_toFinset _ hall_nodup, hfs]
        change (allPathVars.map fun pw : PathVar =>
          scale pw.1 * y (Sum.inr pw) * (pw.2.1.edges.count e : ℝ)).sum ≤ v
        rw [hsum_eq]
        have hcol := hc_le (Sum.inl ⟨e, he⟩)
        change 0 ≤ (y ᵥ* A) (Sum.inl ⟨e, he⟩) at hcol
        simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
          A, mul_one, mul_neg, Finset.sum_neg_distrib] at hcol
        have hle1 :
            ∑ pw : PathVar, scale pw.1 * y (Sum.inr pw) * (pw.2.1.edges.count e : ℝ) ≤
              ∑ pw : PathVar, y (Sum.inr pw) * (pw.2.1.edges.count e : ℝ) := by
          apply Finset.sum_le_sum
          intro pw _
          have h1 : scale pw.1 * y (Sum.inr pw) ≤ y (Sum.inr pw) := by
            calc scale pw.1 * y (Sum.inr pw)
                ≤ 1 * y (Sum.inr pw) :=
                  mul_le_mul_of_nonneg_right (hscale_le_one pw.1) (hy_nonneg (Sum.inr pw))
              _ = y (Sum.inr pw) := one_mul _
          exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
        linarith
      · have hnot : e ∉ G.edgeSet := fun h => he (SimpleGraph.mem_edgeFinset.mpr h)
        rw [MulticommodityFlow.edgeLoad_eq_zero_of_notMem _ hnot]
        exact hv_nonneg
  -- Combine weak duality (`≤ v`) and `hdual_ge` (`≥ v`) to get exact equality and optimality!
  have hdual_le :
      unorderedPairSum (fun u v => D.val u v * weightedDistReal G ℓ u v) ≤ v := by
    obtain ⟨_, F, hF⟩ := (routable_iff G D v).mp hRout
    have hwd := concurrent_flow_weak_duality F hF ℓ
    have hv1 : v * ℓ.totalLength ≤ v := by
      calc v * ℓ.totalLength ≤ v * 1 := mul_le_mul_of_nonneg_left hℓ_total hv_nonneg
        _ = v := mul_one v
    exact hwd.trans hv1
  have hdual_eq : unorderedPairSum (fun u v => D.val u v * weightedDistReal G ℓ u v) = v :=
    le_antisymm hdual_le hdual_ge
  refine ⟨v, hv_nonneg, hRout, ?_, ℓ, hℓ_total, hdual_eq⟩
  intro κ' hκ'
  obtain ⟨hκ'_nonneg, F', hF'⟩ := (routable_iff G D κ').mp hκ'
  have hwd := concurrent_flow_weak_duality F' hF' ℓ
  rw [hdual_eq] at hwd
  calc v ≤ κ' * ℓ.totalLength := hwd
    _ ≤ κ' * 1 := mul_le_mul_of_nonneg_left hℓ_total hκ'_nonneg
    _ = κ' := mul_one κ'

/-- **Step 1 LP Dichotomy** (Algorithm 1, Step 1 of `arXiv:2602.15015` Section 3.1):
for any connected finite graph `G`, nonnegative node-weighting `A`, and `φ > 0`, either the
`A`-product demand `D_A` is routable in `G` with congestion `< 1 / φ` (hence `≤ 1 / φ`), or there
exists an edge length `ℓ` with `∑_e ℓ_e ≤ 1` and `∑_{\{u, v\}} D_A(u, v) dist_ℓ(u, v) ≥ 1 / φ`. -/
theorem concurrent_flow_lp_dichotomy (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (A : V → ℝ) (hA : ∀ v, 0 ≤ A v) (φ : ℝ) :
    (∃ κ : ℝ, κ < 1 / φ ∧ Routable G (productDemand A hA) κ) ∨
      (∃ ℓ : EdgeLength G, ℓ.totalLength ≤ 1 ∧
        1 / φ ≤ unorderedPairSum (fun u v =>
          (productDemand A hA).val u v * weightedDistReal G ℓ u v)) := by
  obtain ⟨κ, _, hRout, _, ℓ, hℓ_tot, hℓ_eq⟩ :=
    concurrent_flow_strong_duality G (productDemand A hA) (fun u v _ => hconn u v)
  by_cases h : κ < 1 / φ
  · exact Or.inl ⟨κ, h, hRout⟩
  · exact Or.inr ⟨ℓ, hℓ_tot, hℓ_eq.symm ▸ not_lt.mp h⟩

end ConcurrentFlowLP

end Papers.arxiv_2602_15015
