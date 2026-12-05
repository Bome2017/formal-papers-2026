module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ciccarelli, Fabio Furini, Christopher
   Hojny, Marco Lübbecke, "Branch-and-price strikes back for the k-vertex cut problem",
   arXiv:2602.04984, https://arxiv.org/abs/2602.04984v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.MatroidPolytope
public import Papers.arxiv_2602_04984.NaturalFormulation

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Spanning Forest Polytope and Bilevel Model for the $k$-VCP

Formalizes Section 2.1.1 and Lemma 1 of Ciccarelli, Furini, Hojny, and
Lübbecke (`arXiv:2602.04984v2`):

- **Bilevel formulation (`\eqref{eq:bilevel}`):** `graphEdges`, `graphOfX`, `phi` ($\Phi(\bx)$),
  `IsBilevelFeasible`, `bilevel_iff_isKVertexCut`, and `bilevel_equiv_kVCP`.
- **Spanning forest polytope LP:** `IsTreeLPFeasible`, `treeLPObj`,
  base-polytope lifting (`basePolytope_lift_isTreeLPFeasible`), upper bound `treeLPObj_le_phi`,
  and exact maximum characterization `lem_treeLP`.

See `ForestDualLP.lean` for the dual LP `\eqref{eq:dualLP}` and LP strong duality.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2602_04984

section BilevelFormulation

variable {V : Type*} [Fintype V]

/-- Finite edge set of `G` as a `Finset (Sym2 V)`. -/
noncomputable def graphEdges (G : SimpleGraph V) : Finset (Sym2 V) :=
  @Finset.filter (Sym2 V) (· ∈ G.edgeSet) (Classical.decPred _) Finset.univ

lemma graphEdges_def (G : SimpleGraph V) :
    graphEdges G = @Finset.filter (Sym2 V) (· ∈ G.edgeSet) (Classical.decPred _) Finset.univ :=
  rfl

@[simp, grind =]
lemma mem_graphEdges_iff {G : SimpleGraph V} {e : Sym2 V} : e ∈ graphEdges G ↔ e ∈ G.edgeSet := by
  classical simp [graphEdges_def]

lemma two_le_card_of_mem_edgeSupersetSubsets [DecidableEq V] {G : SimpleGraph V} {e : Sym2 V}
    (he : e ∈ graphEdges G) {S : Finset V} (hS : S ∈ edgeSupersetSubsets e) :
    2 ≤ S.card := by
  have heG : e ∈ G.edgeSet := mem_graphEdges_iff.mp he
  have hnd : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeSet heG
  induction e using Sym2.inductionOn with | _ u v =>
    have huv : u ≠ v := fun h ↦ hnd (Sym2.mk_isDiag_iff.mpr h)
    have hu : u ∈ S := (mem_edgeSupersetSubsets_iff.mp hS).2 u (Sym2.mem_mk_left u v)
    have hv : v ∈ S := (mem_edgeSupersetSubsets_iff.mp hS).2 v (Sym2.mem_mk_right u v)
    have hsub : ({u, v} : Finset V) ⊆ S := fun w hw ↦ by
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact hu
      · exact (Finset.mem_singleton.mp hw') ▸ hv
    exact (Finset.card_pair huv) ▸ Finset.card_le_card hsub

/-- Reduced induced graph `G(x) = G[V \ {v | x_v = 1}]`. -/
noncomputable abbrev graphOfX (G : SimpleGraph V) (x : V → ℝ) :
    SimpleGraph ↑(((Finset.univ.filter fun v ↦ x v = 1) : Finset V) : Set V)ᶜ :=
  remainingGraph G (Finset.univ.filter fun v ↦ x v = 1)

/-- Maximum number of edges `Φ(x)` in a spanning forest of `G(x)`, defined as the rank of the
graphic matroid of `G(x)`. -/
noncomputable def phi (G : SimpleGraph V) (x : V → ℝ) : ℕ :=
  (graphOfX G x).graphicMatroid.rank

lemma phi_def (G : SimpleGraph V) (x : V → ℝ) :
    phi G x = (graphOfX G x).graphicMatroid.rank := rfl

/-- Cardinality identity `Φ(x) + c(G(x)) + |V₀| = |V|`. -/
theorem phi_add_remainingComponents_eq (G : SimpleGraph V) (x : V → ℝ) :
    let V₀ := Finset.univ.filter fun v ↦ x v = 1
    phi G x + remainingComponents G V₀ + V₀.card = Fintype.card V := by
  classical
  intro V₀
  have h1 := (graphOfX G x).graphicMatroid.finsetRk_univ_eq_rank
  have h2 := (graphOfX G x).finsetRk_graphicMatroid_add_card_connectedComponent Finset.univ
  simp only [Finset.coe_univ, Set.univ_inter, SimpleGraph.fromEdgeSet_edgeSet] at h2
  change (graphOfX G x).graphicMatroid.finsetRk Finset.univ + remainingComponents G V₀ =
      Nat.card ↑((V₀ : Set V)ᶜ) at h2
  have hcompl : Nat.card ↑((V₀ : Set V)ᶜ) + V₀.card = Fintype.card V := by
    have hc : Fintype.card ↑((V₀ : Set V)ᶜ) = V₀ᶜ.card :=
      (Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦
        Finset.mem_compl.symm)).trans (Fintype.card_coe V₀ᶜ)
    rw [Nat.card_eq_fintype_card, hc, Finset.card_compl,
      Nat.sub_add_cancel (Finset.card_le_univ V₀)]
  rw [phi_def, ← h1]
  omega

/-- Exact formula `Φ(x) = |V \ V₀| - c(G[V \ V₀])`. -/
theorem phi_eq_sub_remainingComponents (G : SimpleGraph V) (x : V → ℝ) :
    let V₀ := Finset.univ.filter fun v ↦ x v = 1
    phi G x = (Fintype.card V - V₀.card) - remainingComponents G V₀ := by
  intro V₀
  have h := phi_add_remainingComponents_eq G x
  dsimp only at h
  dsimp only [V₀]
  omega

/-- Feasibility predicate for the bilevel formulation (`\eqref{eq:bilevel}`). -/
def IsBilevelFeasible (G : SimpleGraph V) (k : ℕ) (x : V → ℝ) : Prop :=
  (∀ v : V, x v = 0 ∨ x v = 1) ∧
  (phi G x : ℝ) ≤ (Fintype.card V : ℝ) - (k : ℝ) - ∑ v : V, x v

lemma bilevel_iff_isKVertexCut {G : SimpleGraph V} {k : ℕ} {x : V → ℝ}
    (h01 : ∀ v : V, x v = 0 ∨ x v = 1) :
    IsBilevelFeasible G k x ↔ IsKVertexCut G k (Finset.univ.filter fun v ↦ x v = 1) := by
  classical
  let V₀ : Finset V := Finset.univ.filter fun v ↦ x v = 1
  have hsum_x : ∑ v : V, x v = (V₀.card : ℝ) := by
    have hxV₀ : ∀ v : V, x v = if v ∈ V₀ then 1 else 0 := fun v ↦ by
      by_cases hv : v ∈ V₀
      · simp [(Finset.mem_filter.mp hv).2, hv]
      · have hne : x v ≠ 1 := by simpa [V₀] using hv
        simp [hv, (h01 v).resolve_right hne]
    calc ∑ v : V, x v
        = ∑ v : V, if v ∈ V₀ then (1 : ℝ) else 0 := Finset.sum_congr rfl fun v _ ↦ hxV₀ v
      _ = (V₀.card : ℝ) := by simp
  have hnat := phi_add_remainingComponents_eq G x
  have hreal : (phi G x : ℝ) + (remainingComponents G V₀ : ℝ) + (V₀.card : ℝ) =
      (Fintype.card V : ℝ) := by exact_mod_cast hnat
  constructor
  · rintro ⟨_, hineq⟩
    have hcomp : (k : ℝ) ≤ (remainingComponents G V₀ : ℝ) := by linarith
    exact_mod_cast hcomp
  · intro hcut
    refine ⟨h01, ?_⟩
    have hcomp : (k : ℝ) ≤ (remainingComponents G V₀ : ℝ) := by exact_mod_cast hcut
    linarith

/-- Exact equivalence between `\eqref{eq:bilevel}` and the `k`-VCP (Section 2.1.1). -/
theorem bilevel_equiv_kVCP [DecidableEq V] {G : SimpleGraph V} (c : V → ℝ) {k : ℕ} :
    (∀ x, IsBilevelFeasible G k x →
      IsKVertexCut G k (Finset.univ.filter fun v ↦ x v = 1)) ∧
    (∀ V₀, IsKVertexCut G k V₀ →
      let x : V → ℝ := fun v ↦ if v ∈ V₀ then 1 else 0
      IsBilevelFeasible G k x ∧ cutCost c V₀ = ∑ v : V, c v * x v) ∧
    (∀ x, IsBilevelFeasible G k x →
      ((∀ x', IsBilevelFeasible G k x' → ∑ v : V, c v * x v ≤ ∑ v : V, c v * x' v) ↔
        IsOptKVertexCut G c k (Finset.univ.filter fun v ↦ x v = 1))) := by
  have hobj : ∀ x : V → ℝ, (∀ v, x v = 0 ∨ x v = 1) →
      cutCost c (Finset.univ.filter fun v ↦ x v = 1) = ∑ v : V, c v * x v := fun x hx01 ↦ by
    rw [cutCost_def]
    have hite : ∀ v : V, c v * x v =
        if v ∈ Finset.univ.filter (fun w ↦ x w = 1) then c v else 0 := fun v ↦ by
      rcases hx01 v with h | h <;> simp [h]
    simp_rw [hite]
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext v; simp) fun _ _ ↦ rfl
  have hV₀_eq : ∀ V₀ : Finset V,
      (Finset.univ.filter fun v ↦ (if v ∈ V₀ then (1 : ℝ) else 0) = 1) = V₀ := fun V₀ ↦ by
    ext v; simp
  refine ⟨fun x hx ↦ (bilevel_iff_isKVertexCut hx.1).mp hx, ?_, fun x hx ↦ ?_⟩
  · intro V₀ hcut x
    have hx01 : ∀ v, x v = 0 ∨ x v = 1 := fun v ↦ by dsimp [x]; split_ifs <;> simp
    have hbi : IsBilevelFeasible G k x := (bilevel_iff_isKVertexCut hx01).mpr (by rwa [hV₀_eq V₀])
    have hcost := hobj x hx01
    rw [hV₀_eq] at hcost
    exact ⟨hbi, hcost⟩
  · have hcut : IsKVertexCut G k (Finset.univ.filter fun v ↦ x v = 1) :=
      (bilevel_iff_isKVertexCut hx.1).mp hx
    have hcostx := hobj x hx.1
    constructor
    · intro hmin
      refine ⟨hcut, fun V₀' hcut' ↦ ?_⟩
      let x' : V → ℝ := fun v ↦ if v ∈ V₀' then 1 else 0
      have hx'01 : ∀ v, x' v = 0 ∨ x' v = 1 := fun v ↦ by dsimp [x']; split_ifs <;> simp
      have hbi' : IsBilevelFeasible G k x' :=
        (bilevel_iff_isKVertexCut hx'01).mpr (by rwa [hV₀_eq V₀'])
      have hcostx' := hobj x' hx'01
      rw [hV₀_eq] at hcostx'
      linarith [hmin x' hbi']
    · rintro ⟨_, hmin⟩ x' hx'
      have hcut' := (bilevel_iff_isKVertexCut hx'.1).mp hx'
      have hcostx' := hobj x' hx'.1
      linarith [hmin _ hcut']

end BilevelFormulation

section TreeLP

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma isAcyclic_fromEdgeSet_image_subtype {α : Type*} {S : Set α} {B : Set (Sym2 ↑S)}
    (hB : (SimpleGraph.fromEdgeSet B).IsAcyclic) :
    (SimpleGraph.fromEdgeSet (Sym2.map Subtype.val '' B)).IsAcyclic := by
  intro v c hc
  let H' : SimpleGraph α := SimpleGraph.fromEdgeSet (Sym2.map Subtype.val '' B)
  have hvert : ∀ {a b : α}, H'.Adj a b → a ∈ S ∧ b ∈ S := fun hab ↦ by
    rw [SimpleGraph.fromEdgeSet_adj] at hab
    obtain ⟨e', _, heEq⟩ := hab.1
    induction e' using Sym2.inductionOn with | _ p q =>
      rw [Sym2.map_mk] at heEq
      rcases Sym2.eq_iff.mp heEq.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨p.2, q.2⟩
      · exact ⟨q.2, p.2⟩
  have hsupp : ∀ w ∈ c.support, w ∈ S := by
    have hv_mem : v ∈ S := (hvert (c.adj_snd hc.not_nil)).1
    have hwalk : ∀ {a b : α} (p : H'.Walk a b), a ∈ S → ∀ w ∈ p.support, w ∈ S := by
      intro a b p ha w hw
      induction p with
      | nil => simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw; exact hw ▸ ha
      | @cons a b d hab p ih =>
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
        rcases hw with rfl | hw'
        · exact ha
        · exact ih (hvert hab).2 hw'
    exact hwalk c hv_mem
  let cS : (H'.induce S).Walk ⟨v, hsupp v c.start_mem_support⟩
      ⟨v, hsupp v c.end_mem_support⟩ := c.induce S hsupp
  have hcS_cycle : cS.IsCycle := by
    apply SimpleGraph.Walk.IsCycle.of_map (f := (SimpleGraph.Embedding.induce _).toHom)
    simpa [cS] using hc
  have hle : H'.induce S ≤ SimpleGraph.fromEdgeSet B := fun a b hab ↦ by
    rw [SimpleGraph.induce_adj, SimpleGraph.fromEdgeSet_adj] at hab
    rw [SimpleGraph.fromEdgeSet_adj]
    obtain ⟨⟨e', he'B, heEq⟩, hne⟩ := hab
    refine ⟨?_, fun h ↦ hne (congrArg Subtype.val h)⟩
    have hEq' : Sym2.map Subtype.val e' = Sym2.map Subtype.val s(a, b) := heEq
    rw [Sym2.map.injective Subtype.coe_injective hEq'] at he'B
    exact he'B
  exact hB (cS.mapLe hle) ((SimpleGraph.Walk.isCycle_mapLe hle).mpr hcS_cycle)

/-- Feasibility predicate for the spanning forest LP in Lemma 1. -/
def IsTreeLPFeasible (G : SimpleGraph V) (x : V → ℝ) (y : Sym2 V → ℝ) : Prop :=
  (∀ e ∈ graphEdges G, 0 ≤ y e) ∧
  (∀ e ∈ graphEdges G, ∀ w ∈ e, y e ≤ 1 - x w) ∧
  (∀ S : Finset V, 2 ≤ S.card →
    ∑ e ∈ (graphEdges G).filter (fun e ↦ e.toFinset ⊆ S), y e ≤ (S.card : ℝ) - 1)

lemma isTreeLPFeasible_zero {G : SimpleGraph V} {x : V → ℝ} (hx : ∀ v, x v ≤ 1) :
    IsTreeLPFeasible G x 0 :=
  ⟨fun _ _ ↦ le_rfl, fun _ _ w _ ↦ sub_nonneg.mpr (hx w), fun S hS ↦ by
    simp only [Pi.zero_apply, Finset.sum_const_zero, sub_nonneg]
    exact_mod_cast (by omega : 1 ≤ S.card)⟩

/-- Objective function `∑_{e ∈ E} y_e` of the spanning forest LP. -/
noncomputable def treeLPObj (G : SimpleGraph V) (y : Sym2 V → ℝ) : ℝ :=
  ∑ e ∈ graphEdges G, y e

omit [DecidableEq V] in
lemma treeLPObj_def (G : SimpleGraph V) (y : Sym2 V → ℝ) :
    treeLPObj G y = ∑ e ∈ graphEdges G, y e := rfl

/-- Every edge incident to a removed vertex `x_w = 1` carries zero weight in `IsTreeLPFeasible`. -/
lemma treeLP_zero_of_endpoint_cut {G : SimpleGraph V} {x : V → ℝ} {y : Sym2 V → ℝ}
    (hy : IsTreeLPFeasible G x y) {e : Sym2 V} (he : e ∈ graphEdges G)
    {w : V} (hw : w ∈ e) (hxw : x w = 1) : y e = 0 := by
  have h0 := hy.1 e he
  have h1 := hy.2.1 e he w hw
  linarith

/-- Any vector in the base polytope of `(graphOfX G x).graphicMatroid` lifts to a feasible
solution of `IsTreeLPFeasible` with objective value equal to `phi G x`. -/
theorem basePolytope_lift_isTreeLPFeasible {G : SimpleGraph V} {x : V → ℝ}
    (hx01 : ∀ v : V, x v = 0 ∨ x v = 1)
    {z : Sym2 ↑(((Finset.univ.filter fun v ↦ x v = 1) : Finset V) : Set V)ᶜ → ℝ}
    (hz : z ∈ (graphOfX G x).graphicMatroid.basePolytope) :
    ∃ y : Sym2 V → ℝ, IsTreeLPFeasible G x y ∧ treeLPObj G y = (phi G x : ℝ) := by
  classical
  let V₀ : Finset V := Finset.univ.filter fun v ↦ x v = 1
  let H := graphOfX G x
  let f : Sym2 ↑((V₀ : Set V)ᶜ) → Sym2 V := Sym2.map Subtype.val
  have hfinj : Function.Injective f := Sym2.map.injective Subtype.coe_injective
  obtain ⟨hz_nonneg, hz_tot, hz_rk⟩ := H.graphicMatroid.mem_basePolytope_iff_nonneg_finsetRk.mp hz
  have hsupp : ∀ e', e' ∉ H.edgeSet → z e' = 0 := fun e' he' ↦ by
    have hrk0 : H.graphicMatroid.finsetRk {e'} = 0 := by
      have hnot : ¬ H.graphicMatroid.Indep ({e'} : Set (Sym2 ↑((V₀ : Set V)ᶜ))) := fun hi ↦
        he' ((H.graphicMatroid_indep_iff.mp hi).1 (Set.mem_singleton e'))
      by_contra hne0
      have hpos : 1 ≤ H.graphicMatroid.finsetRk {e'} := Nat.pos_of_ne_zero hne0
      obtain ⟨B, hB⟩ := H.graphicMatroid.exists_isBasis' ({e'} : Set (Sym2 ↑((V₀ : Set V)ᶜ)))
      have hBcard : B.Finite := Set.finite_singleton e' |>.subset hB.subset
      have hB_coe : (hBcard.toFinset : Set _) = B := hBcard.coe_toFinset
      have hB' : H.graphicMatroid.IsBasis' (hBcard.toFinset : Set _)
          (({e'} : Finset _) : Set _) := by
        simpa [hB_coe] using hB
      have hBc : hBcard.toFinset.card = H.graphicMatroid.finsetRk {e'} := hB'.finsetRk_eq_card.symm
      obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (hBc ▸ hpos)
      have he₀eq : e₀ = e' := Finset.mem_singleton.mp (hB'.subset he₀)
      exact hnot (hB'.indep.subset (Set.singleton_subset_iff.mpr (he₀eq ▸ he₀)))
    have hle : ∑ a ∈ ({e'} : Finset _), z a ≤ (H.graphicMatroid.finsetRk {e'} : ℝ) := hz_rk {e'}
    rw [Finset.sum_singleton, hrk0, Nat.cast_zero] at hle
    exact le_antisymm hle (hz_nonneg e')
  let y : Sym2 V → ℝ := Function.extend f z (0 : Sym2 V → ℝ)
  have hy_map : ∀ e', y (f e') = z e' := fun e' ↦ hfinj.extend_apply z (0 : Sym2 V → ℝ) e'
  have hy_zero_of_cut : ∀ e, (∃ w ∈ e, x w = 1) → y e = 0 := fun e ⟨w, hw, hxw⟩ ↦ by
    apply Function.extend_apply' z (0 : Sym2 V → ℝ) e
    rintro ⟨e', he'⟩
    rw [← he', Sym2.mem_map] at hw
    obtain ⟨a, _, rfl⟩ := hw
    have ha : a.1 ∉ V₀ := a.2
    exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxw⟩)
  refine ⟨y, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro e _
    by_cases hex : ∃ e', f e' = e
    · obtain ⟨e', rfl⟩ := hex
      rw [hy_map]
      exact hz_nonneg e'
    · rw [show y e = 0 from Function.extend_apply' z (0 : Sym2 V → ℝ) e hex]
  · intro e _ w hw
    rcases hx01 w with hw0 | hw1
    · rw [hw0, sub_zero]
      by_cases hex : ∃ e', f e' = e
      · obtain ⟨e', rfl⟩ := hex
        rw [hy_map]
        have hle : ∑ a ∈ ({e'} : Finset _), z a ≤ (H.graphicMatroid.finsetRk {e'} : ℝ) :=
          hz_rk {e'}
        have h1 : H.graphicMatroid.finsetRk {e'} ≤ 1 := by
          simp
        have h1' : (H.graphicMatroid.finsetRk {e'} : ℝ) ≤ 1 := by exact_mod_cast h1
        rw [Finset.sum_singleton] at hle
        exact hle.trans h1'
      · rw [show y e = 0 from Function.extend_apply' z (0 : Sym2 V → ℝ) e hex]
        norm_num
    · rw [hw1, sub_self, hy_zero_of_cut e ⟨w, hw, hw1⟩]
  · intro S hS
    let A' : Finset (Sym2 ↑((V₀ : Set V)ᶜ)) :=
      Finset.univ.filter fun e' ↦ e' ∈ H.edgeSet ∧ ∀ a ∈ e', a.1 ∈ S
    let Fsub := (graphEdges G).filter (fun e ↦ e.toFinset ⊆ S)
    let F_act := Fsub.filter fun e ↦ ∀ w ∈ e, x w ≠ 1
    have hFsub_split : ∑ e ∈ Fsub, y e = ∑ e' ∈ A', z e' := by
      have hact : ∑ e ∈ Fsub, y e = ∑ e ∈ F_act, y e := by
        rw [← Finset.sum_filter_add_sum_filter_not Fsub (fun e ↦ ∀ w ∈ e, x w ≠ 1)]
        have hrest : ∑ e ∈ Fsub.filter (fun e ↦ ¬ ∀ w ∈ e, x w ≠ 1), y e = 0 := by
          refine Finset.sum_eq_zero fun e he ↦ ?_
          have hnot := (Finset.mem_filter.mp he).2
          push Not at hnot
          exact hy_zero_of_cut e hnot
        linarith
      rw [hact]
      refine (Finset.sum_bij (fun a _ ↦ f a) ?_ ?_ ?_ ?_).symm
      · intro a ha
        simp only [A', Finset.mem_filter, Finset.mem_univ, true_and] at ha
        simp only [F_act, Fsub, Finset.mem_filter, mem_graphEdges_iff]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · induction a using Sym2.inductionOn with | _ p q => simpa [f, H] using ha.1
        · intro w hw
          rw [Sym2.mem_toFinset, Sym2.mem_map] at hw
          obtain ⟨u, hu, rfl⟩ := hw
          exact ha.2 u hu
        · intro w hw hxw
          rw [Sym2.mem_map] at hw
          obtain ⟨u, _, rfl⟩ := hw
          have hu : u.1 ∉ V₀ := u.2
          exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxw⟩)
      · intro a _ b _ hab; exact hfinj hab
      · intro e he
        simp only [F_act, Fsub, Finset.mem_filter, mem_graphEdges_iff] at he
        induction e using Sym2.inductionOn with | _ u v =>
          have hu : u ∈ (V₀ : Set V)ᶜ := by
            simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
              true_and, V₀]
            exact he.2 u (Sym2.mem_mk_left u v)
          have hv : v ∈ (V₀ : Set V)ᶜ := by
            simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
              true_and, V₀]
            exact he.2 v (Sym2.mem_mk_right u v)
          refine ⟨s(⟨u, hu⟩, ⟨v, hv⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
          · exact he.1.1
          · intro a ha
            rcases Sym2.mem_iff.mp ha with rfl | rfl
            · exact he.1.2 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v))
            · exact he.1.2 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right u v))
      · intro a _; exact (hy_map a).symm
    obtain ⟨B, hB⟩ := H.graphicMatroid.exists_isBasis' (A' : Set (Sym2 ↑((V₀ : Set V)ᶜ)))
    have hBfin : B.Finite := A'.finite_toSet.subset hB.subset
    let B₀ : Finset (Sym2 ↑((V₀ : Set V)ᶜ)) := hBfin.toFinset
    have hB₀_coe : (B₀ : Set (Sym2 ↑((V₀ : Set V)ᶜ))) = B := hBfin.coe_toFinset
    have hBi := H.graphicMatroid_indep_iff.mp hB.indep
    have hB₀_sub : (B₀ : Set _) ⊆ H.edgeSet := hB₀_coe ▸ hBi.1
    have hB₀_acyc : (SimpleGraph.fromEdgeSet (B₀ : Set (Sym2 ↑((V₀ : Set V)ᶜ)))).IsAcyclic :=
      hB₀_coe ▸ hBi.2
    let B_V : Finset (Sym2 V) := B₀.image f
    have hB_V_card : B_V.card = B₀.card := Finset.card_image_of_injective _ hfinj
    have hB_V_acyc : (SimpleGraph.fromEdgeSet (B_V : Set (Sym2 V))).IsAcyclic := by
      have hcoe : (B_V : Set (Sym2 V)) =
          Sym2.map Subtype.val '' (B₀ : Set (Sym2 ↑((V₀ : Set V)ᶜ))) := by
        simp [B_V, f]
      rw [hcoe]
      exact isAcyclic_fromEdgeSet_image_subtype hB₀_acyc
    let fS : Sym2 ↑(S : Set V) → Sym2 V := Sym2.map Subtype.val
    have hfSinj : Function.Injective fS := Sym2.map.injective Subtype.coe_injective
    let B_S : Finset (Sym2 ↑(S : Set V)) := Finset.univ.filter fun e ↦ fS e ∈ B_V
    have hB_S_image : B_S.image fS = B_V := by
      ext e
      simp only [Finset.mem_image, B_S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨e', he', rfl⟩; exact he'
      · intro he
        obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
        have he'A : e' ∈ A' := hB.subset (hBfin.mem_toFinset.mp he')
        have he'S : ∀ a ∈ e', a.1 ∈ S := (Finset.mem_filter.mp he'A).2.2
        induction e' using Sym2.inductionOn with | _ a b =>
          exact ⟨s(⟨a.1, he'S a (Sym2.mem_mk_left a b)⟩,
            ⟨b.1, he'S b (Sym2.mem_mk_right a b)⟩), by simpa [f, fS] using he, rfl⟩
    have hB_S_card : B_S.card = B₀.card := by
      rw [← hB_V_card, ← hB_S_image, Finset.card_image_of_injective _ hfSinj]
    have hB_S_sub : (B_S : Set (Sym2 ↑(S : Set V))) ⊆ (⊤ : SimpleGraph ↑(S : Set V)).edgeSet := by
      intro e he
      have hfS_mem : fS e ∈ B_V := (Finset.mem_filter.mp he).2
      obtain ⟨e', he', heq⟩ := Finset.mem_image.mp hfS_mem
      have hnd : ¬ e'.IsDiag := H.not_isDiag_of_mem_edgeSet (hB₀_sub he')
      induction e using Sym2.inductionOn with | _ a b =>
        rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
        intro hab
        apply hnd
        have heq' : fS s(a, b) = f e' := heq.symm
        rw [hab] at heq'
        have hd : (f e').IsDiag := heq' ▸ Sym2.mk_isDiag_iff.mpr rfl
        induction e' using Sym2.inductionOn with | _ p q =>
          simp only [f, Sym2.map_mk, Sym2.mk_isDiag_iff] at hd
          exact Sym2.mk_isDiag_iff.mpr (Subtype.ext hd)
    have hB_S_acyc : (SimpleGraph.fromEdgeSet (B_S : Set (Sym2 ↑(S : Set V)))).IsAcyclic := by
      let hom : SimpleGraph.fromEdgeSet (B_S : Set (Sym2 ↑(S : Set V))) →g
          SimpleGraph.fromEdgeSet (B_V : Set (Sym2 V)) :=
        ⟨Subtype.val, fun {a b} hab ↦ by
          rw [SimpleGraph.fromEdgeSet_adj] at hab ⊢
          exact ⟨(Finset.mem_filter.mp hab.1).2, fun heq ↦ hab.2 (Subtype.ext heq)⟩⟩
      exact hB_V_acyc.comap hom Subtype.coe_injective
    have hrankS := (⊤ : SimpleGraph ↑(S : Set V)).card_add_card_connectedComponent_of_subset_edgeSet
      hB_S_sub hB_S_acyc
    have hnonemptyS : Nonempty
        (SimpleGraph.fromEdgeSet (B_S : Set (Sym2 ↑(S : Set V)))).ConnectedComponent :=
      let ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      ⟨(SimpleGraph.fromEdgeSet (B_S : Set (Sym2 ↑(S : Set V)))).connectedComponentMk ⟨v, hv⟩⟩
    have hcard_comp_pos : 1 ≤ Nat.card
        (SimpleGraph.fromEdgeSet (B_S : Set (Sym2 ↑(S : Set V)))).ConnectedComponent :=
      Nat.card_pos
    have hcardS_eq : Nat.card ↑(S : Set V) = S.card := by
      rw [Nat.card_eq_fintype_card]; exact Fintype.card_coe S
    have hB₀_le : H.graphicMatroid.finsetRk A' ≤ S.card - 1 := by
      have hB' : H.graphicMatroid.IsBasis' (B₀ : Set _) (A' : Set _) := by
        simpa [hB₀_coe] using hB
      have hrk_eq : H.graphicMatroid.finsetRk A' = B₀.card := hB'.finsetRk_eq_card
      omega
    have hle_rk : ∑ e' ∈ A', z e' ≤ (H.graphicMatroid.finsetRk A' : ℝ) := hz_rk A'
    have hle_S : (H.graphicMatroid.finsetRk A' : ℝ) ≤ (S.card : ℝ) - 1 := by
      have hcast : (H.graphicMatroid.finsetRk A' : ℝ) ≤ ((S.card - 1 : ℕ) : ℝ) := by
        exact_mod_cast hB₀_le
      rwa [Nat.cast_sub (by omega : 1 ≤ S.card), Nat.cast_one] at hcast
    exact (hFsub_split ▸ hle_rk).trans hle_S
  · rw [treeLPObj]
    let E_act := (graphEdges G).filter fun e ↦ ∀ w ∈ e, x w ≠ 1
    have hact : ∑ e ∈ graphEdges G, y e = ∑ e ∈ E_act, y e := by
      rw [← Finset.sum_filter_add_sum_filter_not (graphEdges G) (fun e ↦ ∀ w ∈ e, x w ≠ 1)]
      have hrest : ∑ e ∈ (graphEdges G).filter (fun e ↦ ¬ ∀ w ∈ e, x w ≠ 1), y e = 0 := by
        refine Finset.sum_eq_zero fun e he ↦ ?_
        have hnot := (Finset.mem_filter.mp he).2
        push Not at hnot
        exact hy_zero_of_cut e hnot
      linarith
    let E' : Finset (Sym2 ↑((V₀ : Set V)ᶜ)) := Finset.univ.filter fun e' ↦ e' ∈ H.edgeSet
    have hE_eq : ∑ e ∈ E_act, y e = ∑ e' ∈ E', z e' := by
      refine (Finset.sum_bij (fun e' _ ↦ f e') ?_ ?_ ?_ ?_).symm
      · intro e' he'
        have he'H : e' ∈ H.edgeSet := (Finset.mem_filter.mp he').2
        simp only [E_act, Finset.mem_filter, mem_graphEdges_iff]
        refine ⟨?_, ?_⟩
        · induction e' using Sym2.inductionOn with | _ p q => simpa [f, H] using he'H
        · intro w hw hxw
          rw [Sym2.mem_map] at hw
          obtain ⟨u, _, rfl⟩ := hw
          have hu : u.1 ∉ V₀ := u.2
          exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxw⟩)
      · intro a _ b _ hab; exact hfinj hab
      · intro e he
        simp only [E_act, Finset.mem_filter, mem_graphEdges_iff] at he
        induction e using Sym2.inductionOn with | _ u v =>
          have hu : u ∈ (V₀ : Set V)ᶜ := by
            simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
              true_and, V₀]
            exact he.2 u (Sym2.mem_mk_left u v)
          have hv : v ∈ (V₀ : Set V)ᶜ := by
            simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
              true_and, V₀]
            exact he.2 v (Sym2.mem_mk_right u v)
          exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [H] using he.1⟩, rfl⟩
      · intro a _; exact (hy_map a).symm
    have hfull : ∑ e' ∈ E', z e' = ∑ e' : Sym2 ↑((V₀ : Set V)ᶜ), z e' := by
      refine Finset.sum_subset (Finset.subset_univ E') fun e' _ he'E ↦ ?_
      exact hsupp e' fun he'H ↦ he'E (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'H⟩)
    rw [hact, hE_eq, hfull, hz_tot, phi_def]

/-- Any spanning forest basis of `G(x)` attains objective `Φ(x)` in `IsTreeLPFeasible`. -/
theorem isTreeLP_attained_by_spanningForest {G : SimpleGraph V} {x : V → ℝ}
    (hx01 : ∀ v : V, x v = 0 ∨ x v = 1) :
    ∃ y : Sym2 V → ℝ, IsTreeLPFeasible G x y ∧ treeLPObj G y = (phi G x : ℝ) := by
  obtain ⟨B, hB⟩ := (graphOfX G x).graphicMatroid.exists_isBase
  let z : Sym2 ↑(((Finset.univ.filter fun v ↦ x v = 1) : Finset V) : Set V)ᶜ → ℝ :=
    B.indicator (fun _ ↦ (1 : ℝ))
  have hz : z ∈ (graphOfX G x).graphicMatroid.basePolytope :=
    (graphOfX G x).graphicMatroid.indicator_mem_basePolytope hB
  exact basePolytope_lift_isTreeLPFeasible hx01 hz

/-- Upper bound of Lemma 1: for any `x : V → ℝ`, every feasible vector of
the spanning forest LP has total weight at most `Φ(x)`. -/
theorem treeLPObj_le_phi {G : SimpleGraph V} {x : V → ℝ}
    {y : Sym2 V → ℝ} (hy : IsTreeLPFeasible G x y) :
    treeLPObj G y ≤ (phi G x : ℝ) := by
  classical
  let V₀ : Finset V := Finset.univ.filter fun v ↦ x v = 1
  let H := graphOfX G x
  have hH_fin : Finite H.ConnectedComponent :=
    Finite.of_surjective H.connectedComponentMk fun C ↦ C.exists_rep
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite H.ConnectedComponent
  let E_act := (graphEdges G).filter fun e ↦ ∀ w ∈ e, x w ≠ 1
  have hact : treeLPObj G y = ∑ e ∈ E_act, y e := by
    rw [treeLPObj, ← Finset.sum_filter_add_sum_filter_not (graphEdges G) (fun e ↦ ∀ w ∈ e, x w ≠ 1)]
    have hrest : ∑ e ∈ (graphEdges G).filter (fun e ↦ ¬ ∀ w ∈ e, x w ≠ 1), y e = 0 := by
      refine Finset.sum_eq_zero fun e he ↦ ?_
      have heG := (Finset.mem_filter.mp he).1
      have hnot := (Finset.mem_filter.mp he).2
      push Not at hnot
      obtain ⟨w, hwe, hxw⟩ := hnot
      exact treeLP_zero_of_endpoint_cut hy heG hwe hxw
    linarith
  let compVerts : H.ConnectedComponent → Finset V :=
    fun C ↦ Finset.univ.filter fun v ↦
      ∃ hv : v ∈ (V₀ : Set V)ᶜ, H.connectedComponentMk ⟨v, hv⟩ = C
  let compEdges : H.ConnectedComponent → Finset (Sym2 V) :=
    fun C ↦ (graphEdges G).filter fun e ↦ e.toFinset ⊆ compVerts C
  have hdisj_verts : ∀ C₁ C₂ : H.ConnectedComponent, C₁ ≠ C₂ →
      Disjoint (compVerts C₁) (compVerts C₂) := by
    intro C₁ C₂ hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [compVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
    obtain ⟨_, h1⟩ := hv₁
    obtain ⟨_, h2⟩ := hv₂
    exact hne (h1.symm.trans h2)
  have hdisj_edges :
      (↑(Finset.univ : Finset H.ConnectedComponent) : Set _).PairwiseDisjoint compEdges := by
    intro C₁ _ C₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e he₁ he₂
    have h1 := (Finset.mem_filter.mp he₁).2
    have h2 := (Finset.mem_filter.mp he₂).2
    induction e using Sym2.inductionOn with | _ u v =>
      exact Finset.disjoint_left.mp (hdisj_verts C₁ C₂ hne)
        (h1 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v)))
        (h2 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v)))
  have hpart : E_act = (Finset.univ : Finset H.ConnectedComponent).biUnion compEdges := by
    ext e
    simp only [E_act, compEdges, Finset.mem_filter, mem_graphEdges_iff, Finset.mem_biUnion,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨heG, hno1⟩
      induction e using Sym2.inductionOn with | _ u v =>
        have hu : u ∈ (V₀ : Set V)ᶜ := by
          simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
            true_and, V₀]
          exact hno1 u (Sym2.mem_mk_left u v)
        have hv : v ∈ (V₀ : Set V)ᶜ := by
          simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
            true_and, V₀]
          exact hno1 v (Sym2.mem_mk_right u v)
        have hadjH : H.Adj ⟨u, hu⟩ ⟨v, hv⟩ := heG
        let C := H.connectedComponentMk ⟨u, hu⟩
        have hvC : H.connectedComponentMk ⟨v, hv⟩ = C :=
          (SimpleGraph.ConnectedComponent.eq.mpr hadjH.reachable).symm
        refine ⟨C, heG, fun w hw ↦ ?_⟩
        rw [Sym2.mem_toFinset] at hw
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, rfl⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, hvC⟩
    · rintro ⟨C, heG, hsub⟩
      refine ⟨heG, fun w hw hxw ↦ ?_⟩
      have hwC : w ∈ compVerts C := hsub (Sym2.mem_toFinset.mpr hw)
      obtain ⟨hwcompl, _⟩ := (Finset.mem_filter.mp hwC).2
      exact hwcompl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxw⟩)
  have hboundC : ∀ C : H.ConnectedComponent,
      ∑ e ∈ compEdges C, y e ≤ ((compVerts C).card : ℝ) - 1 := fun C ↦ by
    by_cases h2 : 2 ≤ (compVerts C).card
    · exact hy.2.2 (compVerts C) h2
    · obtain ⟨x₀, hx₀⟩ := C.exists_rep
      have hx₀_mem : x₀.1 ∈ compVerts C :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, x₀.2, hx₀⟩
      have hcard1 : (compVerts C).card = 1 := by
        have hpos : 1 ≤ (compVerts C).card := Finset.card_pos.mpr ⟨x₀.1, hx₀_mem⟩
        omega
      have hempty : compEdges C = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        have heG := (Finset.mem_filter.mp he).1
        have hsub := (Finset.mem_filter.mp he).2
        have hnd : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeSet (mem_graphEdges_iff.mp heG)
        induction e using Sym2.inductionOn with | _ u v =>
          have huv : u ≠ v := fun h ↦ hnd (Sym2.mk_isDiag_iff.mpr h)
          have hu : u ∈ compVerts C := hsub (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v))
          have hv : v ∈ compVerts C := hsub (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right u v))
          have hsub2 : ({u, v} : Finset V) ⊆ compVerts C := fun w hw ↦ by
            rcases Finset.mem_insert.mp hw with hw' | hw'
            · exact hw' ▸ hu
            · exact (Finset.mem_singleton.mp hw') ▸ hv
          have h2le : 2 ≤ (compVerts C).card := by
            simpa [Finset.card_pair huv] using Finset.card_le_card hsub2
          omega
      rw [hempty, Finset.sum_empty, hcard1]
      norm_num
  have hsum_card : ∑ C : H.ConnectedComponent, (compVerts C).card = V₀ᶜ.card := by
    rw [← Finset.card_biUnion (fun C₁ _ C₂ _ hne ↦ hdisj_verts C₁ C₂ hne)]
    congr 1
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, compVerts, Finset.mem_filter,
      Finset.mem_compl]
    exact ⟨fun ⟨_, hv, _⟩ ↦ hv, fun hv ↦ ⟨H.connectedComponentMk ⟨v, hv⟩, hv, rfl⟩⟩
  have hcompl_card : V₀ᶜ.card + V₀.card = Fintype.card V := Finset.card_compl_add_card V₀
  have hrem_card : remainingComponents G V₀ = Fintype.card H.ConnectedComponent := by
    rw [remainingComponents_def, Nat.card_eq_fintype_card]
  have hphi_eq : (phi G x : ℝ) =
      ∑ C : H.ConnectedComponent, (((compVerts C).card : ℝ) - 1) := by
    have h1 : (∑ C : H.ConnectedComponent, (((compVerts C).card : ℝ) - 1)) =
        (∑ C : H.ConnectedComponent, ((compVerts C).card : ℝ)) -
          (Fintype.card H.ConnectedComponent : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have h2 : (∑ C : H.ConnectedComponent, ((compVerts C).card : ℝ)) =
        (Fintype.card V : ℝ) - (V₀.card : ℝ) := by
      have hcast : (∑ C : H.ConnectedComponent, (compVerts C).card : ℝ) = (V₀ᶜ.card : ℝ) := by
        exact_mod_cast hsum_card
      have hcast2 : (V₀ᶜ.card : ℝ) + (V₀.card : ℝ) = (Fintype.card V : ℝ) := by
        exact_mod_cast hcompl_card
      linarith
    have hnat := phi_add_remainingComponents_eq G x
    have hreal : (phi G x : ℝ) + (remainingComponents G V₀ : ℝ) + (V₀.card : ℝ) =
        (Fintype.card V : ℝ) := by exact_mod_cast hnat
    have hrem : (remainingComponents G V₀ : ℝ) = (Fintype.card H.ConnectedComponent : ℝ) := by
      exact_mod_cast hrem_card
    linarith
  rw [hact, hpart, Finset.sum_biUnion hdisj_edges, hphi_eq]
  exact Finset.sum_le_sum fun C _ ↦ hboundC C

/-- **Lemma 1:** For `x ∈ {0,1}^V`, `Φ(x)` equals the optimal value of
the spanning forest LP, and is attained by a feasible solution. -/
theorem lem_treeLP {G : SimpleGraph V} {x : V → ℝ} (hx01 : ∀ v : V, x v = 0 ∨ x v = 1) :
    let S := treeLPObj G '' {y : Sym2 V → ℝ | IsTreeLPFeasible G x y}
    S.Nonempty ∧ BddAbove S ∧ sSup S = (phi G x : ℝ) ∧
      ∃ y : Sym2 V → ℝ, IsTreeLPFeasible G x y ∧ treeLPObj G y = (phi G x : ℝ) := by
  intro S
  obtain ⟨y₀, hy₀_feas, hy₀_obj⟩ := isTreeLP_attained_by_spanningForest hx01
  have hne : S.Nonempty := ⟨treeLPObj G y₀, y₀, hy₀_feas, rfl⟩
  have hbdd : BddAbove S := ⟨(phi G x : ℝ), by
    rintro _ ⟨y, hy, rfl⟩; exact treeLPObj_le_phi hy⟩
  have hgreat : IsGreatest S (phi G x : ℝ) :=
    ⟨⟨y₀, hy₀_feas, hy₀_obj⟩, by rintro _ ⟨y, hy, rfl⟩; exact treeLPObj_le_phi hy⟩
  exact ⟨hne, hbdd, hgreat.csSup_eq, y₀, hy₀_feas, hy₀_obj⟩

end TreeLP

end Papers.arxiv_2602_04984
