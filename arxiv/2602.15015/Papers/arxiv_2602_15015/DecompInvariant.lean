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

public import Papers.arxiv_2602_15015.ScaleVoting
import Papers.arxiv_2602_15015.ProductDemand
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Graph Restriction and Partition-Refinement Decomposition Invariants

This module provides the ambient-type graph-restriction and partition-refinement invariants shared
between the exact LP analysis of Algorithm 1 (`AlgorithmAnalysis.lean`) and the polynomial-time
algorithmic realization (`PolyTimeED.lean`) of Nikhil Bansal, Arun Jambulapati, and Thatchaphol
Saranurak, *Expander Decomposition with Almost Optimal Overhead* (`arXiv:2602.15015`).

## Main definitions

- `Papers.arxiv_2602_15015.restrictGraph`: subgraph of `G` retaining only edges inside `W`.
- `Papers.arxiv_2602_15015.restrictNat`: restriction of an integral node-weighting `A` to `W`.
- `Papers.arxiv_2602_15015.IsExpanderDecompOn`: inductive component-wise flow-expansion
  invariant on `W ⊆ V`.

## Main results

- `Papers.arxiv_2602_15015.isExpanderDecompOn_of_total_le_one`
- `Papers.arxiv_2602_15015.isExpanderDecompOn_of_routable`
- `Papers.arxiv_2602_15015.isExpanderDecompOn_of_partition`
- `Papers.arxiv_2602_15015.isFlowExpanding_induce_of_isExpanderDecompOn`
-/

public section

namespace Papers.arxiv_2602_15015

open Finset

section RestrictBasic

variable {V : Type*}

/-- Subgraph of `G` on the ambient vertex type `V` retaining only edges with both endpoints in `W`.
-/
def restrictGraph (G : SimpleGraph V) (W : Finset V) : SimpleGraph V where
  Adj u v := u ∈ W ∧ v ∈ W ∧ G.Adj u v
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.2.2⟩

instance restrictGraph_decidableRel [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : Finset V) : DecidableRel (restrictGraph G W).Adj :=
  fun u v => inferInstanceAs (Decidable (u ∈ W ∧ v ∈ W ∧ G.Adj u v))

theorem restrictGraph_adj_iff (G : SimpleGraph V) (W : Finset V) (u v : V) :
    (restrictGraph G W).Adj u v ↔ u ∈ W ∧ v ∈ W ∧ G.Adj u v := by
  unfold restrictGraph; rfl

theorem restrictGraph_le (G : SimpleGraph V) (W : Finset V) : restrictGraph G W ≤ G :=
  fun _ _ h => h.2.2

theorem restrictGraph_univ [Fintype V] (G : SimpleGraph V) : restrictGraph G Finset.univ = G := by
  ext u v; simp [restrictGraph_adj_iff]

/-- Restriction of an integral node-weighting `A : V → ℕ` to a finset `W`. -/
def restrictNat [DecidableEq V] (A : V → ℕ) (W : Finset V) : V → ℕ :=
  fun v => if v ∈ W then A v else 0

theorem restrictNat_apply [DecidableEq V] (A : V → ℕ) (W : Finset V) (v : V) :
    restrictNat A W v = if v ∈ W then A v else 0 := by
  unfold restrictNat; rfl

theorem nodeWeightSum_restrictNat_eq [DecidableEq V] (A : V → ℕ) (W S : Finset V) :
    nodeWeightSum (natWeight (restrictNat A W)) S =
      nodeWeightSum (natWeight A) (W ∩ S) := by
  rw [nodeWeightSum_eq_sum, nodeWeightSum_eq_sum]
  simp_rw [natWeight_apply, restrictNat_apply, Nat.cast_ite, Nat.cast_zero]
  rw [Finset.sum_ite_mem, Finset.inter_comm]

/-- Lift a walk in `H` starting inside a closed union of components `U` to `restrictGraph H U`. -/
private def walkLiftRestrict {H : SimpleGraph V} {U : Finset V}
    (hU_closed : ∀ a b, H.Adj a b → (a ∈ U ↔ b ∈ U)) :
    ∀ {u v : V}, H.Walk u v → u ∈ U → (restrictGraph H U).Walk u v
  | _, _, .nil, _ => .nil
  | _, _, .cons hadj rest, hu =>
    let hb := (hU_closed _ _ hadj).mp hu
    .cons ((restrictGraph_adj_iff H U _ _).mpr ⟨hu, hb, hadj⟩) (walkLiftRestrict hU_closed rest hb)

private lemma walkLiftRestrict_edges {H : SimpleGraph V} {U : Finset V}
    (hU_closed : ∀ a b, H.Adj a b → (a ∈ U ↔ b ∈ U)) :
    ∀ {u v : V} (w : H.Walk u v) (hu : u ∈ U), (walkLiftRestrict hU_closed w hu).edges = w.edges
  | _, _, .nil, _ => rfl
  | _, _, .cons hadj rest, hu => by
    dsimp only [walkLiftRestrict]
    rw [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_cons,
      walkLiftRestrict_edges hU_closed rest ((hU_closed _ _ hadj).mp hu)]

private lemma induce_adj_of {G' : SimpleGraph V} {Uset : Set V} {a b : Uset}
    (h : G'.Adj a.1 b.1) : (G'.induce Uset).Adj a b := h

/-- Project a walk in `restrictGraph G' Ufin` to `G'.induce Uset`. -/
private def walkProjInduce {G' : SimpleGraph V} {Ufin : Finset V} {Uset : Set V}
    (hmem : ∀ w, w ∈ Ufin ↔ w ∈ Uset) :
    ∀ {a b : V}, (restrictGraph G' Ufin).Walk a b →
      (ha : a ∈ Uset) → (hb : b ∈ Uset) → (G'.induce Uset).Walk ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, .nil, _, _ => .nil
  | _, _, .cons hadj rest, ha, hb =>
    let hadj' := (restrictGraph_adj_iff G' Ufin _ _).mp hadj
    let hmid := (hmem _).mp hadj'.2.1
    SimpleGraph.Walk.cons (induce_adj_of (a := ⟨_, ha⟩) (b := ⟨_, hmid⟩) hadj'.2.2)
      (walkProjInduce hmem rest hmid hb)

private lemma walkProjInduce_edges {G' : SimpleGraph V} {Ufin : Finset V} {Uset : Set V}
    (hmem : ∀ w, w ∈ Ufin ↔ w ∈ Uset) :
    ∀ {a b : V} (w : (restrictGraph G' Ufin).Walk a b) (ha : a ∈ Uset) (hb : b ∈ Uset),
      (walkProjInduce hmem w ha hb).edges.map (Sym2.map Subtype.val) = w.edges
  | _, _, .nil, _, _ => rfl
  | _, _, .cons hadj rest, ha, hb => by
    dsimp only [walkProjInduce]
    rw [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_cons, List.map_cons,
      walkProjInduce_edges hmem rest
        ((hmem _).mp ((restrictGraph_adj_iff G' Ufin _ _).mp hadj).2.1) hb]
    rfl

end RestrictBasic

section DecompInvariant

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem restrictNat_univ (A : V → ℕ) : restrictNat A Finset.univ = A := by
  funext v; simp [restrictNat_apply]

theorem totalNatWeight_restrictNat (A : V → ℕ) (W : Finset V) :
    totalNatWeight (restrictNat A W) = ∑ v ∈ W, A v := by
  rw [totalNatWeight_eq_sum]
  simp_rw [restrictNat_apply]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

theorem totalWeight_restrictNat_eq (A : V → ℕ) (W : Finset V) :
    totalWeight (natWeight (restrictNat A W)) = nodeWeightSum (natWeight A) W := by
  rw [totalWeight_natWeight, totalNatWeight_restrictNat, nodeWeightSum_natWeight]

/-- Inductive expander-decomposition invariant on a vertex subset `W ⊆ V`: `C` is a subset of
edges inside `G[W]` such that every connected component `U` of `(G[W]) - C` containing a vertex of
`W` has `A|_U` being `φ`-flow-expanding in `((G[W]) - C)[U]`. -/
def IsExpanderDecompOn (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : V → ℕ) (φ : ℝ) (W : Finset V) (C : Finset (Sym2 V)) : Prop :=
  C ⊆ (restrictGraph G W).edgeFinset ∧
  ∀ v ∈ W,
    let G' := (restrictGraph G W).deleteEdges (C : Set (Sym2 V))
    let U : Finset V := by
      classical
      exact Finset.univ.filter fun w => G'.Reachable v w
    IsFlowExpanding (restrictGraph G' U) (natWeight (restrictNat A U)) φ

/-- Every cut edge set satisfying `IsExpanderDecompOn` is contained in `G[W]`'s edges. -/
theorem IsExpanderDecompOn.subset_edgeFinset {G : SimpleGraph V} [DecidableRel G.Adj]
    {A : V → ℕ} {φ : ℝ} {W : Finset V} {C : Finset (Sym2 V)}
    (h : IsExpanderDecompOn G A φ W C) : C ⊆ (restrictGraph G W).edgeFinset :=
  h.1

omit [DecidableEq V] in
/-- Transfer a flow from `H` to `restrictGraph H U` when `U` is a connected component of `H`
containing the entire support of `D`. -/
private lemma isFlowExpanding_restrict_component (H : SimpleGraph V) (U : Finset V)
    (hU_closed : ∀ a b, H.Adj a b → (a ∈ U ↔ b ∈ U))
    {A : V → ℝ} (hA_zero : ∀ v, v ∉ U → A v = 0) {φ : ℝ}
    (hflow : IsFlowExpanding H A φ) :
    IsFlowExpanding (restrictGraph H U) A φ := by
  classical
  rw [isFlowExpanding_iff] at hflow ⊢
  intro D hD
  obtain ⟨hρ, F, hF⟩ := (routable_iff H D (1 / φ)).mp (hflow D hD)
  let routes' : List (FlowRoute (restrictGraph H U)) :=
    F.routes.filterMap fun r =>
      if hr : r.src ∈ U then
        some ⟨r.src, r.dst, walkLiftRestrict hU_closed r.walk hr, r.amount, r.amount_nonneg⟩
      else none
  have hwalk_U : ∀ {a b : V} (w : H.Walk a b), a ∈ U → b ∈ U := by
    intro a b w
    induction w with
    | nil => intro ha; exact ha
    | cons hadj _ ih => intro ha; exact ih ((hU_closed _ _ hadj).mp ha)
  rw [routable_iff]
  refine ⟨hρ, ⟨routes', ?_⟩, ?_⟩
  · intro u v huv
    by_cases hu : u ∈ U
    · by_cases hv : v ∈ U
      · rw [← F.routes_demand u v huv]
        dsimp only [routes']
        clear hF hρ hflow hD hA_zero
        induction F.routes with
        | nil => simp
        | cons r rs ih =>
          simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
          by_cases hr : r.src ∈ U
          · simp only [hr, ↓reduceDIte, List.map_cons, List.sum_cons, ih]
          · simp only [hr, ↓reduceDIte]
            have hne : s(r.src, r.dst) ≠ s(u, v) := by
              intro heq
              rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hr (h1 ▸ hu)
              · exact hr (h1 ▸ hv)
            simp only [hne, ↓reduceIte, zero_add]
            exact ih
      · have hD0 : D.val u v = 0 := by
          have h1 : D.val v u ≤ ∑ y : V, D.val v y :=
            Finset.single_le_sum (fun y _ => D.nonneg v y) (Finset.mem_univ u)
          have h2 := (Demand.respects_iff D A).mp hD v
          rw [hA_zero v hv] at h2
          rw [D.symm u v]
          exact le_antisymm (h1.trans h2) (D.nonneg v u)
        rw [hD0]
        apply List.sum_eq_zero
        intro x hx
        rcases List.mem_map.mp hx with ⟨r', hr', rfl⟩
        rcases List.mem_filterMap.mp hr' with ⟨r, _, hr_eq⟩
        by_cases hrs : r.src ∈ U
        · simp only [hrs, ↓reduceDIte, Option.some.injEq] at hr_eq
          subst hr_eq
          have hrd : r.dst ∈ U := hwalk_U r.walk hrs
          have hne : s(r.src, r.dst) ≠ s(u, v) := by
            intro heq
            rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact hv (h2 ▸ hrd)
            · exact hv (h1 ▸ hrs)
          simp [hne]
        · simp [hrs] at hr_eq
    · have hD0 : D.val u v = 0 := by
        have h1 : D.val u v ≤ ∑ y : V, D.val u y :=
          Finset.single_le_sum (fun y _ => D.nonneg u y) (Finset.mem_univ v)
        have h2 := (Demand.respects_iff D A).mp hD u
        rw [hA_zero u hu] at h2
        exact le_antisymm (h1.trans h2) (D.nonneg u v)
      rw [hD0]
      apply List.sum_eq_zero
      intro x hx
      rcases List.mem_map.mp hx with ⟨r', hr', rfl⟩
      rcases List.mem_filterMap.mp hr' with ⟨r, _, hr_eq⟩
      by_cases hrs : r.src ∈ U
      · simp only [hrs, ↓reduceDIte, Option.some.injEq] at hr_eq
        subst hr_eq
        have hrd : r.dst ∈ U := hwalk_U r.walk hrs
        have hne : s(r.src, r.dst) ≠ s(u, v) := by
          intro heq
          rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hu (h1 ▸ hrs)
          · exact hu (h2 ▸ hrd)
        simp [hne]
      · simp [hrs] at hr_eq
  · intro e
    refine le_trans ?_ (hF e)
    rw [MulticommodityFlow.edgeLoad_eq_sum, MulticommodityFlow.edgeLoad_eq_sum]
    dsimp only [routes']
    clear hF hρ hflow hD hA_zero
    induction F.routes with
    | nil => simp
    | cons r rs ih =>
      simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
      by_cases hr : r.src ∈ U
      · simp only [hr, ↓reduceDIte, List.map_cons, List.sum_cons,
          walkLiftRestrict_edges hU_closed r.walk hr]
        linarith
      · simp only [hr, ↓reduceDIte]
        have hnn : 0 ≤ r.amount * (r.walk.edges.count e : ℝ) :=
          mul_nonneg r.amount_nonneg (Nat.cast_nonneg _)
        linarith

/-- Base case 1: if `|A|_W| ≤ 1`, then the empty cut `∅` is a valid `φ`-expander decomposition on
`W`. -/
theorem isExpanderDecompOn_of_total_le_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : V → ℕ) {φ : ℝ} (hφ : 0 < φ) (W : Finset V)
    (htot : totalNatWeight (restrictNat A W) ≤ 1) :
    IsExpanderDecompOn G A φ W ∅ := by
  classical
  refine ⟨Finset.empty_subset _, ?_⟩
  intro v hv
  apply isFlowExpanding_of_natWeight_total_le_one _ _ hφ
  let G0 := (restrictGraph G W).deleteEdges ((∅ : Finset (Sym2 V)) : Set (Sym2 V))
  have hsub : Finset.univ.filter (fun w => G0.Reachable v w) ⊆ W := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨walk⟩ := hw
    cases walk with
    | nil => exact hv
    | cons hadj rest =>
      have hlast : ∀ {a b : V} (p : G0.Walk a b), a ∈ W → b ∈ W := by
        intro a b p
        induction p with
        | nil => intro h; exact h
        | cons h1 _ ih => intro _; exact ih h1.1.2.1
      exact hlast rest hadj.1.2.1
  calc ∑ x : V, restrictNat A (Finset.univ.filter fun w => G0.Reachable v w) x
      = ∑ x ∈ Finset.univ.filter (fun w => G0.Reachable v w), A x := by
        simpa [totalNatWeight_eq_sum] using totalNatWeight_restrictNat A _
    _ ≤ ∑ x ∈ W, A x := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
    _ = totalNatWeight (restrictNat A W) := (totalNatWeight_restrictNat A W).symm
    _ ≤ 1 := htot

/-- Base case 2 (Step 1 of Algorithm 1 + Proposition 3.5): if the `A|_W`-product demand is routable
in `G[W]` with congestion `1 / φ`, then the empty cut `∅` is a valid `(φ / 2)`-expander
decomposition on `W`. -/
theorem isExpanderDecompOn_of_routable (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : V → ℕ) {φ : ℝ} (hφ : 0 < φ) (W : Finset V)
    (hrout : Routable (restrictGraph G W)
      (productDemand (natWeight (restrictNat A W)) (natWeight_nonneg _)) (1 / φ)) :
    IsExpanderDecompOn G A (φ / 2) W ∅ := by
  classical
  refine ⟨Finset.empty_subset _, ?_⟩
  intro v hv
  dsimp only
  let H := restrictGraph G W
  have hdel : (restrictGraph G W).deleteEdges ((∅ : Finset (Sym2 V)) : Set (Sym2 V)) = H := by
    ext a b; simp [H]
  let U : Finset V := Finset.univ.filter fun w => H.Reachable v w
  have hU_eq :
      (Finset.univ.filter fun w =>
        ((restrictGraph G W).deleteEdges ((∅ : Finset (Sym2 V)) : Set (Sym2 V))).Reachable v w) =
      U := by
    ext w
    rw [Finset.mem_filter, Finset.mem_filter, hdel]
  have hG_eq :
      restrictGraph ((restrictGraph G W).deleteEdges ((∅ : Finset (Sym2 V)) : Set (Sym2 V)))
        (Finset.univ.filter fun w =>
          ((restrictGraph G W).deleteEdges ((∅ : Finset (Sym2 V)) : Set (Sym2 V))).Reachable v w) =
      restrictGraph H U := by
    rw [hU_eq, hdel]
  rw [hG_eq, hU_eq]
  by_cases hU1 : totalNatWeight (restrictNat A U) ≤ 1
  · rw [totalNatWeight_eq_sum] at hU1
    exact isFlowExpanding_of_natWeight_total_le_one _ hU1 (by positivity)
  · have hU_sub_W : U ⊆ W := by
      intro w hw
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      obtain ⟨p⟩ := hw
      cases p with
      | nil => exact hv
      | cons hadj rest =>
        have hlast : ∀ {a b : V} (q : H.Walk a b), a ∈ W → b ∈ W := by
          intro a b q
          induction q with
          | nil => intro h; exact h
          | cons h1 _ ih => intro _; exact ih h1.2.1
        exact hlast rest hadj.2.1
    have hU_pos : 0 < ∑ x ∈ U, A x := by
      rw [← totalNatWeight_restrictNat]; omega
    obtain ⟨y₀, hy₀U, hy₀_pos⟩ : ∃ y₀ ∈ U, 0 < A y₀ := by
      by_contra hnone
      push Not at hnone
      have : ∑ x ∈ U, A x = 0 :=
        Finset.sum_eq_zero fun x hx => Nat.eq_zero_of_le_zero (hnone x hx)
      omega
    have hW_tot_pos : 0 < totalWeight (natWeight (restrictNat A W)) := by
      rw [totalWeight_restrictNat_eq, nodeWeightSum_natWeight]
      have : 0 < ∑ x ∈ W, A x :=
        lt_of_lt_of_le hU_pos
          (Finset.sum_le_sum_of_subset_of_nonneg hU_sub_W fun _ _ _ => Nat.zero_le _)
      exact_mod_cast this
    have houtside_zero : ∀ x : V, x ∉ U → restrictNat A W x = 0 := by
      intro x hxU
      by_contra hx0
      have hx_pos : 0 < restrictNat A W x := Nat.pos_of_ne_zero hx0
      have hy₀W : y₀ ∈ W := hU_sub_W hy₀U
      have hy₀_pos' : 0 < restrictNat A W y₀ := by simpa [restrictNat_apply, hy₀W] using hy₀_pos
      have hne : x ≠ y₀ := fun heq => hxU (heq ▸ hy₀U)
      obtain ⟨_, F, _⟩ := (routable_iff _ _ _).mp hrout
      have hdem := F.routes_demand x y₀ hne
      have hD_pos :
          0 < (productDemand (natWeight (restrictNat A W)) (natWeight_nonneg _)).val x y₀ := by
        rw [productDemand_val_of_ne _ hne, natWeight_apply, natWeight_apply]
        have hxR : (0 : ℝ) < (restrictNat A W x : ℝ) := by exact_mod_cast hx_pos
        have hyR : (0 : ℝ) < (restrictNat A W y₀ : ℝ) := by exact_mod_cast hy₀_pos'
        exact div_pos (mul_pos hxR hyR) hW_tot_pos
      have hex_r : ∃ r ∈ F.routes, s(r.src, r.dst) = s(x, y₀) := by
        by_contra hnone
        push Not at hnone
        have hsum0 :
            (productDemand (natWeight (restrictNat A W)) (natWeight_nonneg _)).val x y₀ =
              (0 : ℝ) := by
          rw [← hdem]
          apply List.sum_eq_zero
          intro a ha
          rcases List.mem_map.mp ha with ⟨r, hr, rfl⟩
          simp [hnone r hr]
        linarith
      obtain ⟨r, _, hr_eq⟩ := hex_r
      have hreach_xy : H.Reachable y₀ x := by
        rcases Sym2.eq_iff.mp hr_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact (h1 ▸ h2 ▸ r.walk.reachable).symm
        · exact h1 ▸ h2 ▸ r.walk.reachable
      have hv_y₀ : H.Reachable v y₀ := (Finset.mem_filter.mp hy₀U).2
      exact hxU (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hv_y₀.trans hreach_xy⟩)
    have hA_eq : restrictNat A U = restrictNat A W := by
      funext x
      by_cases hxU : x ∈ U
      · simp [restrictNat_apply, hxU, hU_sub_W hxU]
      · have h0 := houtside_zero x hxU
        rw [restrictNat_apply]
        simp only [hxU, ↓reduceIte]
        exact h0.symm
    rw [hA_eq]
    have hflowH : IsFlowExpanding H (natWeight (restrictNat A W)) (φ / 2) :=
      fact_product_demand H (natWeight (restrictNat A W)) (natWeight_nonneg _) hrout
    refine isFlowExpanding_restrict_component H U ?_ ?_ hflowH
    · intro a b hadj
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩
    · intro x hx
      rw [natWeight_apply, houtside_zero x hx, Nat.cast_zero]

/-- **Partition combination lemma**: if `pieces` partitions `W` into pairwise disjoint subsets,
`C_top` contains all edges of `G[W]` crossing between distinct pieces, and each piece `P ∈ pieces`
has a valid decomposition `C_P`, then `C_top ∪ ⋃_{P ∈ pieces} C_P` is a valid decomposition on `W`
(used identically in both the heavy-cut step and the balanced clustering step!). -/
theorem isExpanderDecompOn_of_partition (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : V → ℕ) {φ : ℝ} (W : Finset V) (pieces : Finset (Finset V))
    (hsub : ∀ P ∈ pieces, P ⊆ W)
    (hdisj : Set.PairwiseDisjoint (pieces : Set (Finset V)) id)
    (hcov : ∀ v ∈ W, ∃ P ∈ pieces, v ∈ P)
    (C_top : Finset (Sym2 V))
    (hC_top_sub : C_top ⊆ (restrictGraph G W).edgeFinset)
    (hC_top_cross : ∀ P ∈ pieces, ∀ u ∈ P, ∀ v ∈ W, v ∉ P → G.Adj u v → s(u, v) ∈ C_top)
    (hC_top_no_int : ∀ P ∈ pieces, ∀ u ∈ P, ∀ v ∈ P, s(u, v) ∉ C_top)
    (C_piece : Finset V → Finset (Sym2 V))
    (hpiece : ∀ P ∈ pieces, IsExpanderDecompOn G A φ P (C_piece P)) :
    IsExpanderDecompOn G A φ W (C_top ∪ pieces.biUnion C_piece) := by
  classical
  let C := C_top ∪ pieces.biUnion C_piece
  refine ⟨?_, ?_⟩
  · refine Finset.union_subset hC_top_sub ?_
    refine Finset.biUnion_subset.mpr fun P hP => ?_
    refine (hpiece P hP).1.trans ?_
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset] at he ⊢
      exact ⟨hsub P hP he.1, hsub P hP he.2.1, he.2.2⟩
  · intro v hv
    dsimp only
    obtain ⟨P, hP, hvP⟩ := hcov v hv
    let GW' := (restrictGraph G W).deleteEdges (C : Set (Sym2 V))
    let GP' := (restrictGraph G P).deleteEdges (C_piece P : Set (Sym2 V))
    have hadj_P : ∀ a ∈ P, ∀ b : V, GW'.Adj a b ↔ GP'.Adj a b := by
      intro a ha b
      simp only [GW', GP', SimpleGraph.deleteEdges_adj, restrictGraph_adj_iff, Finset.mem_coe, C,
        Finset.mem_union, Finset.mem_biUnion, not_or, not_exists, not_and]
      constructor
      · rintro ⟨⟨_, hbW, hab⟩, hnotTop, hnotBi⟩
        have hbP : b ∈ P := by
          by_contra hbnot
          exact hnotTop (hC_top_cross P hP a ha b hbW hbnot hab)
        exact ⟨⟨ha, hbP, hab⟩, hnotBi P hP⟩
      · rintro ⟨⟨_, hbP, hab⟩, hnotCP⟩
        refine ⟨⟨hsub P hP ha, hsub P hP hbP, hab⟩, hC_top_no_int P hP a ha b hbP, ?_⟩
        intro Q hQ hmem
        by_cases hQP : Q = P
        · subst hQP; exact hnotCP hmem
        · have heQ := (hpiece Q hQ).1 hmem
          rw [SimpleGraph.mem_edgeFinset] at heQ
          exact Finset.disjoint_left.mp (hdisj hP hQ (Ne.symm hQP)) ha heQ.1
    have hreach_eq : ∀ w : V, GW'.Reachable v w ↔ GP'.Reachable v w := by
      intro w
      constructor
      · intro ⟨p⟩
        have hl : ∀ {a b : V} (q : GW'.Walk a b), a ∈ P → GP'.Reachable a b := by
          intro a b q
          induction q with
          | nil => intro _; exact SimpleGraph.Reachable.refl _
          | cons hadj rest ih =>
            intro ha
            have hadj' : GP'.Adj _ _ := (hadj_P _ ha _).mp hadj
            exact hadj'.reachable.trans (ih hadj'.1.2.1)
        exact hl p hvP
      · intro ⟨p⟩
        have hl : ∀ {a b : V} (q : GP'.Walk a b), a ∈ P → GW'.Reachable a b := by
          intro a b q
          induction q with
          | nil => intro _; exact SimpleGraph.Reachable.refl _
          | cons hadj rest ih =>
            intro ha
            have hadj' : GW'.Adj _ _ := (hadj_P _ ha _).mpr hadj
            exact hadj'.reachable.trans (ih hadj.1.2.1)
        exact hl p hvP
    have hU_eq : (Finset.univ.filter fun w => GW'.Reachable v w) =
        Finset.univ.filter fun w => GP'.Reachable v w := by
      ext w; simp [hreach_eq]
    have hU_sub_P : (Finset.univ.filter fun w => GP'.Reachable v w) ⊆ P := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      obtain ⟨p⟩ := hw
      cases p with
      | nil => exact hvP
      | cons hadj rest =>
        have hlast : ∀ {a b : V} (q : GP'.Walk a b), a ∈ P → b ∈ P := by
          intro a b q
          induction q with
          | nil => intro h; exact h
          | cons h1 _ ih => intro _; exact ih h1.1.2.1
        exact hlast rest hadj.1.2.1
    have hgraph_eq :
        restrictGraph GW' (Finset.univ.filter fun w => GW'.Reachable v w) =
          restrictGraph GP' (Finset.univ.filter fun w => GP'.Reachable v w) := by
      rw [hU_eq]
      ext a b
      simp only [restrictGraph_adj_iff]
      constructor
      · rintro ⟨ha, hb, hab⟩
        exact ⟨ha, hb, (hadj_P a (hU_sub_P ha) b).mp hab⟩
      · rintro ⟨ha, hb, hab⟩
        exact ⟨ha, hb, (hadj_P a (hU_sub_P ha) b).mpr hab⟩
    change IsFlowExpanding (restrictGraph GW' (Finset.univ.filter fun w => GW'.Reachable v w))
      (natWeight (restrictNat A (Finset.univ.filter fun w => GW'.Reachable v w))) φ
    rw [hgraph_eq, hU_eq]
    have hres := (hpiece P hP).2 v hvP
    dsimp only at hres
    convert hres

/-- Bridge from `IsExpanderDecompOn G A φ Finset.univ C` to induced subgraphs on every connected
component `U` of `G - C` (yielding both `(G - C)[U]` and `G[U]`). -/
theorem isFlowExpanding_induce_of_isExpanderDecompOn (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : V → ℕ) {φ : ℝ} {C : Finset (Sym2 V)}
    (hdecomp : IsExpanderDecompOn G A φ Finset.univ C)
    (U : (G.deleteEdges (C : Set (Sym2 V))).ConnectedComponent) :
    let G' := G.deleteEdges (C : Set (Sym2 V))
    IsFlowExpanding (G'.induce U.supp) (fun v : U.supp => (A v.1 : ℝ)) φ ∧
    IsFlowExpanding (G.induce U.supp) (fun v : U.supp => (A v.1 : ℝ)) φ := by
  classical
  intro G'
  obtain ⟨v₀, hv₀⟩ := U.nonempty_supp
  let Ufin : Finset V := Finset.univ.filter fun w => G'.Reachable v₀ w
  have hG'_eq : (restrictGraph G Finset.univ).deleteEdges (C : Set (Sym2 V)) = G' := by
    ext a b; simp [G', restrictGraph_adj_iff]
  have hcomp : IsFlowExpanding (restrictGraph G' Ufin) (natWeight (restrictNat A Ufin)) φ := by
    have h0 := hdecomp.2 v₀ (Finset.mem_univ v₀)
    dsimp only at h0
    have hU_eq :
        (Finset.univ.filter fun w =>
          ((restrictGraph G Finset.univ).deleteEdges (C : Set (Sym2 V))).Reachable v₀ w) =
          Ufin := by
      ext w; simp [Ufin, hG'_eq]
    have hgr_eq :
        restrictGraph ((restrictGraph G Finset.univ).deleteEdges (C : Set (Sym2 V)))
          (Finset.univ.filter fun w =>
            ((restrictGraph G Finset.univ).deleteEdges (C : Set (Sym2 V))).Reachable v₀ w) =
        restrictGraph G' Ufin := by
      rw [hU_eq, hG'_eq]
    rw [← hgr_eq, ← hU_eq]
    exact h0
  have hmem_U : ∀ w : V, w ∈ Ufin ↔ w ∈ U.supp := by
    intro w
    simp only [Ufin, Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.ConnectedComponent.mem_supp_iff]
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hv₀
    rw [← hv₀, SimpleGraph.ConnectedComponent.eq]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  have hG' : IsFlowExpanding (G'.induce U.supp) (fun v : U.supp => (A v.1 : ℝ)) φ := by
    rw [isFlowExpanding_iff] at hcomp ⊢
    intro D hD
    let Dext : Demand V :=
      { val := fun u v =>
          if hu : u ∈ U.supp then if hv : v ∈ U.supp then D.val ⟨u, hu⟩ ⟨v, hv⟩ else 0 else 0
        nonneg := fun u v => by
          split_ifs
          · exact D.nonneg _ _
          · exact le_rfl
          · exact le_rfl
        symm := fun u v => by
          by_cases hu : u ∈ U.supp <;> by_cases hv : v ∈ U.supp <;> simp [hu, hv, D.symm]
        diag_zero := fun u => by
          by_cases hu : u ∈ U.supp <;> simp [hu, D.diag_zero] }
    have hDext_resp : Dext.Respects (natWeight (restrictNat A Ufin)) := by
      rw [Demand.respects_iff]
      intro x
      by_cases hx : x ∈ U.supp
      · have hxfin : x ∈ Ufin := (hmem_U x).mpr hx
        rw [natWeight_apply, restrictNat_apply]
        simp only [hxfin, ↓reduceIte]
        have hsum_eq : ∑ y : V, Dext.val x y = ∑ y : U.supp, D.val ⟨x, hx⟩ y := by
          have h1 : ∑ y : V, Dext.val x y = ∑ y ∈ Ufin, Dext.val x y := by
            symm
            apply Finset.sum_subset (Finset.subset_univ _)
            intro y _ hy
            have hynot : y ∉ U.supp := fun h => hy ((hmem_U y).mpr h)
            simp [Dext, hx, hynot]
          rw [h1]
          refine Finset.sum_bij (fun y hy => ⟨y, (hmem_U y).mp hy⟩) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun y _ => ⟨y.1, (hmem_U y.1).mpr y.2, Subtype.ext rfl⟩) ?_
          intro y hy
          simp [Dext, hx, (hmem_U y).mp hy]
        rw [hsum_eq]
        exact (Demand.respects_iff D _).mp hD ⟨x, hx⟩
      · have hxnot : x ∉ Ufin := fun h => hx ((hmem_U x).mp h)
        rw [natWeight_apply, restrictNat_apply]
        simp only [hxnot, ↓reduceIte, Nat.cast_zero]
        have hsum0 : ∑ y : V, Dext.val x y = 0 :=
          Finset.sum_eq_zero fun y _ => by simp [Dext, hx]
        linarith
    obtain ⟨hρ, F, hF⟩ := (routable_iff _ _ _).mp (hcomp Dext hDext_resp)
    have hwalk_end : ∀ {a b : V} (w : (restrictGraph G' Ufin).Walk a b),
        a ∈ U.supp → b ∈ U.supp := by
      intro a b w
      induction w with
      | nil => intro h; exact h
      | cons hadj _ ih => intro _; exact ih ((hmem_U _).mp hadj.2.1)
    let routes' : List (FlowRoute (G'.induce U.supp)) :=
      F.routes.filterMap fun (r : FlowRoute (restrictGraph G' Ufin)) =>
        if hr : r.src ∈ U.supp then
          let hd : r.dst ∈ U.supp := hwalk_end r.walk hr
          some ⟨⟨r.src, hr⟩, ⟨r.dst, hd⟩, walkProjInduce hmem_U r.walk hr hd,
            r.amount, r.amount_nonneg⟩
        else none
    rw [routable_iff]
    refine ⟨hρ, ⟨routes', ?_⟩, ?_⟩
    · intro u v huv
      have huv' : u.1 ≠ v.1 := fun h => huv (Subtype.ext h)
      have hdem := F.routes_demand u.1 v.1 huv'
      have hDext_eq : Dext.val u.1 v.1 = D.val u v := by simp [Dext, u.2, v.2]
      rw [← hDext_eq, ← hdem]
      dsimp only [routes']
      clear hF hρ hcomp hD hDext_resp
      induction F.routes with
      | nil => simp
      | cons r rs ih =>
        simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
        by_cases hr : r.src ∈ U.supp
        · simp only [hr, ↓reduceDIte, List.map_cons, List.sum_cons, ih]
          congr 1
          have hiff : s((⟨r.src, hr⟩ : U.supp), ⟨r.dst, hwalk_end r.walk hr⟩) = s(u, v) ↔
              s(r.src, r.dst) = s(u.1, v.1) := by
            simp only [Sym2.eq_iff, Subtype.ext_iff]
          by_cases h : s(r.src, r.dst) = s(u.1, v.1)
          · have h' := hiff.mpr h; simp [h, h']
          · have h' : ¬(s((⟨r.src, hr⟩ : U.supp), ⟨r.dst, hwalk_end r.walk hr⟩) = s(u, v)) :=
              fun hx => h (hiff.mp hx)
            simp [h, h']
        · simp only [hr, ↓reduceDIte]
          have hne : s(r.src, r.dst) ≠ s(u.1, v.1) := by
            intro heq
            rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hr (h1 ▸ u.2)
            · exact hr (h1 ▸ v.2)
          simp only [hne, ↓reduceIte, zero_add]
          exact ih
    · intro e
      refine le_trans ?_ (hF (e.map Subtype.val))
      rw [MulticommodityFlow.edgeLoad_eq_sum, MulticommodityFlow.edgeLoad_eq_sum]
      dsimp only [routes']
      clear hF hρ hcomp hD hDext_resp
      induction F.routes with
      | nil => simp
      | cons r rs ih =>
        simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
        by_cases hr : r.src ∈ U.supp
        · simp only [hr, ↓reduceDIte, List.map_cons, List.sum_cons]
          have hcnt :
              (walkProjInduce hmem_U r.walk hr (hwalk_end r.walk hr)).edges.count e =
                r.walk.edges.count (e.map Subtype.val) := by
            rw [← walkProjInduce_edges hmem_U r.walk hr (hwalk_end r.walk hr)]
            exact (List.count_map_of_injective _ (Sym2.map Subtype.val)
              (Sym2.map.injective Subtype.val_injective) e).symm
          rw [hcnt]
          linarith
        · simp only [hr, ↓reduceDIte]
          have hnn : 0 ≤ r.amount * (r.walk.edges.count (e.map Subtype.val) : ℝ) :=
            mul_nonneg r.amount_nonneg (Nat.cast_nonneg _)
          linarith
  have hle : G'.induce U.supp ≤ G.induce U.supp := fun _ _ h => h.1
  exact ⟨hG', hG'.of_le hle⟩

end DecompInvariant

end Papers.arxiv_2602_15015
