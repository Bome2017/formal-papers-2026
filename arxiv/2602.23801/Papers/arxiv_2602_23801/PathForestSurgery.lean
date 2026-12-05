module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinbu Cheng, Xinqi Huang, Hong Liu, Bin
   Wang, Zhifei Yan, "Colour diversity in spanning structures under Dirac-type conditions",
   arXiv:2602.23801 (v1), https://arxiv.org/abs/2602.23801v1. Original paper copyright (c) 2026 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_23801.PathForestReach

import Mathlib.Data.Set.Card

/-!
# Cut-Edge (Bridge) Forest Surgery on Path-Forests

Bridge-cut forest surgery for path-forests in Section 2.1 of `arXiv:2602.23801v1` (*Colour
diversity in spanning structures under Dirac-type conditions* by Xinbu Cheng, Xinqi Huang, Hong
Liu, Bin Wang, and Zhifei Yan), proving that simultaneously replacing predecessor edges
`P.predEdge (xVert ℓ)` by start-to-vertex edges `s(P.startPt (sIdx ℓ), xVert ℓ)` preserves
spanning linear forests, edge counts, and connected-component counts.

## Main declarations

- **Universal spanning isomorphism**: `Papers.arxiv_2602_23801.PathForest.spanningCoeIsoUniv`.
- **Surgery subgraph & edge API**: `Papers.arxiv_2602_23801.PathForest.surgerySubgraph`,
  `Papers.arxiv_2602_23801.PathForest.surgerySubgraph_verts`,
  `Papers.arxiv_2602_23801.PathForest.surgerySubgraph_adj`,
  `Papers.arxiv_2602_23801.PathForest.mem_edgeSet_surgerySubgraph`,
  `Papers.arxiv_2602_23801.PathForest.edgeSet_surgerySubgraph`.
- **Invariants under surgery**:
  `Papers.arxiv_2602_23801.PathForest.isSpanningLinearForest_surgerySubgraph`,
  `Papers.arxiv_2602_23801.PathForest.ncard_edgeSet_surgerySubgraph`,
  `Papers.arxiv_2602_23801.PathForest.card_connectedComponent_surgerySubgraph`,
  `Papers.arxiv_2602_23801.PathForest.untouched_startPt_surgerySubgraph`.

## Source correspondence

- Section 2.1 (backtracking path-forest modification in `\label{lem:keyobs}`):
  `PathForest.surgerySubgraph`, `PathForest.isSpanningLinearForest_surgerySubgraph`,
  `PathForest.card_connectedComponent_surgerySubgraph`,
  `PathForest.untouched_startPt_surgerySubgraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_23801

open SimpleGraph

namespace PathForest

section BridgeSurgery
variable {V : Type*} {G : SimpleGraph V}

/-- Canonical graph isomorphism between `F.coe` and `F.spanningCoe` when `F.verts = Set.univ`. -/
def spanningCoeIsoUniv {F : G.Subgraph} (hF : F.verts = Set.univ) :
    F.coe ≃g F.spanningCoe where
  toFun := Subtype.val
  invFun v := ⟨v, hF.symm ▸ Set.mem_univ v⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl
  map_rel_iff' := by simp [Subgraph.spanningCoe_adj]

lemma spanningCoeIsoUniv_def {F : G.Subgraph} (hF : F.verts = Set.univ) :
    spanningCoeIsoUniv hF =
      { toFun := Subtype.val
        invFun := fun v ↦ ⟨v, hF.symm ▸ Set.mem_univ v⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := by simp [Subgraph.spanningCoe_adj] } := (rfl)

@[simp] theorem spanningCoeIsoUniv_apply {F : G.Subgraph} (hF : F.verts = Set.univ)
    (v : F.verts) : spanningCoeIsoUniv hF v = v.1 := (rfl)

@[simp] theorem spanningCoeIsoUniv_symm_apply {F : G.Subgraph} (hF : F.verts = Set.univ)
    (v : V) : ((spanningCoeIsoUniv hF).symm v : V) = v := (rfl)

private lemma walk_mem_cutSet {H : SimpleGraph V} {U : Set V}
    (hcut : ∀ ⦃a b : V⦄, H.Adj a b → (a ∈ U ↔ b ∈ U)) :
    ∀ {a b : V} (p : H.Walk a b), a ∈ U → ∀ z ∈ p.support, z ∈ U
  | _, _, .nil, ha, z, hz => by rw [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ ha
  | _, _, .cons hadj q, ha, z, hz => by
    rw [Walk.support_cons, List.mem_cons] at hz
    exact hz.elim (fun h ↦ h ▸ ha) (walk_mem_cutSet hcut q ((hcut hadj).mp ha) z)

private lemma not_reachable_of_forall_adj_iff {H : SimpleGraph V} {U : Set V}
    (hcut : ∀ ⦃a b : V⦄, H.Adj a b → (a ∈ U ↔ b ∈ U)) {x y : V} (hx : x ∈ U) (hy : y ∉ U) :
    ¬ H.Reachable x y := fun ⟨p⟩ ↦ hy (walk_mem_cutSet hcut p hx y p.end_mem_support)

private lemma isBridge_of_unique_crossing {H : SimpleGraph V} {u v : V}
    {U : Set V} (hu : u ∉ U) (hv : v ∈ U)
    (hcut : ∀ ⦃a b : V⦄, H.Adj a b → s(a, b) ≠ s(u, v) → (a ∈ U ↔ b ∈ U)) :
    H.IsBridge s(u, v) := by
  rw [isBridge_iff]
  refine fun hr ↦ not_reachable_of_forall_adj_iff (U := U) (fun a b h ↦ ?_) hv hu hr.symm
  rw [deleteEdges_adj, Set.mem_singleton_iff] at h; exact hcut h.1 h.2

variable {t r : ℕ}

/-- Spanning subgraph obtained from `P.toSubgraph` by deleting `{P.predEdge (xVert ℓ) | ℓ}` and
adding `{s(P.startPt (sIdx ℓ), xVert ℓ) | ℓ}`. -/
def surgerySubgraph (P : PathForest G t) (sIdx : Fin r → Fin t) (xVert : Fin r → V)
    (hAdj : ∀ ℓ : Fin r, G.Adj (P.startPt (sIdx ℓ)) (xVert ℓ)) : G.Subgraph where
  verts := Set.univ
  Adj u v :=
    (P.toSubgraph.Adj u v ∧ ∀ ℓ : Fin r, s(u, v) ≠ P.predEdge (xVert ℓ)) ∨
      ∃ ℓ : Fin r, s(u, v) = s(P.startPt (sIdx ℓ), xVert ℓ)
  adj_sub h := h.elim (fun h1 ↦ h1.1.adj_sub) fun ⟨ℓ, hℓ⟩ ↦
    (Sym2.eq_iff.mp hℓ).elim (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ hAdj ℓ)
      (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ (hAdj ℓ).symm)
  edge_vert _ := Set.mem_univ _
  symm.symm u v h := by
    simpa only [Sym2.eq_swap (a := v) (b := u), P.toSubgraph.adj_comm] using h

lemma surgerySubgraph_def (P : PathForest G t) (sIdx : Fin r → Fin t) (xVert : Fin r → V)
    (hAdj : ∀ ℓ : Fin r, G.Adj (P.startPt (sIdx ℓ)) (xVert ℓ)) :
    P.surgerySubgraph sIdx xVert hAdj =
      { verts := Set.univ
        Adj := fun u v ↦
          (P.toSubgraph.Adj u v ∧ ∀ ℓ : Fin r, s(u, v) ≠ P.predEdge (xVert ℓ)) ∨
            ∃ ℓ : Fin r, s(u, v) = s(P.startPt (sIdx ℓ), xVert ℓ)
        adj_sub := fun h ↦ h.elim (fun h1 ↦ h1.1.adj_sub) fun ⟨ℓ, hℓ⟩ ↦
          (Sym2.eq_iff.mp hℓ).elim (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ hAdj ℓ)
            (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ (hAdj ℓ).symm)
        edge_vert := fun _ ↦ Set.mem_univ _
        symm := ⟨fun u v h ↦ by
          simpa only [Sym2.eq_swap (a := v) (b := u), P.toSubgraph.adj_comm] using h⟩ } := (rfl)

@[simp] theorem surgerySubgraph_verts (P : PathForest G t) (sIdx : Fin r → Fin t)
    (xVert : Fin r → V) (hAdj : ∀ ℓ : Fin r, G.Adj (P.startPt (sIdx ℓ)) (xVert ℓ)) :
    (P.surgerySubgraph sIdx xVert hAdj).verts = Set.univ := (rfl)

@[simp, grind =] theorem surgerySubgraph_adj (P : PathForest G t) (sIdx : Fin r → Fin t)
    (xVert : Fin r → V) (hAdj : ∀ ℓ : Fin r, G.Adj (P.startPt (sIdx ℓ)) (xVert ℓ)) (u v : V) :
    (P.surgerySubgraph sIdx xVert hAdj).Adj u v ↔
      (P.toSubgraph.Adj u v ∧ ∀ ℓ : Fin r, s(u, v) ≠ P.predEdge (xVert ℓ)) ∨
        ∃ ℓ : Fin r, s(u, v) = s(P.startPt (sIdx ℓ), xVert ℓ) := Iff.rfl

theorem mem_edgeSet_surgerySubgraph (P : PathForest G t) (sIdx : Fin r → Fin t)
    (xVert : Fin r → V) (hAdj : ∀ ℓ : Fin r, G.Adj (P.startPt (sIdx ℓ)) (xVert ℓ))
    (e : Sym2 V) :
    e ∈ (P.surgerySubgraph sIdx xVert hAdj).edgeSet ↔
      (e ∈ P.toSubgraph.edgeSet ∧ ∀ ℓ : Fin r, e ≠ P.predEdge (xVert ℓ)) ∨
        ∃ ℓ : Fin r, e = s(P.startPt (sIdx ℓ), xVert ℓ) := by
  induction e using Sym2.ind
  exact P.surgerySubgraph_adj sIdx xVert hAdj _ _

theorem edgeSet_surgerySubgraph (P : PathForest G t) (sIdx : Fin r → Fin t) (xVert : Fin r → V)
    (hAdj : ∀ ℓ : Fin r, G.Adj (P.startPt (sIdx ℓ)) (xVert ℓ)) :
    (P.surgerySubgraph sIdx xVert hAdj).edgeSet =
      (P.toSubgraph.edgeSet \ Set.range (fun ℓ ↦ P.predEdge (xVert ℓ))) ∪
        Set.range (fun ℓ ↦ s(P.startPt (sIdx ℓ), xVert ℓ)) := by
  ext e; induction e using Sym2.ind with | h u v =>
  simp only [Subgraph.mem_edgeSet, surgerySubgraph_adj, Set.mem_union, Set.mem_sdiff,
    Set.mem_range, not_exists]; tauto

private noncomputable def cutRootIdx (P : PathForest G t) (xVert : Fin r → V) (w : V) : ℕ := by
  classical
  let S := (Finset.range (P.posIdx w + 1)).filter
    fun k ↦ (P.path (P.pathIdx w)).getVert k ∈ P.startSet ∪ Set.range xVert
  have h0 : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _),
    .inl (by rw [Walk.getVert_zero]; exact P.startPt_mem_startSet _)⟩
  exact S.max' ⟨0, h0⟩

private noncomputable def cutRoot (P : PathForest G t) (xVert : Fin r → V) (w : V) : V :=
  (P.path (P.pathIdx w)).getVert (P.cutRootIdx xVert w)

private lemma cutRoot_eq_self (P : PathForest G t) (xVert : Fin r → V) {w : V}
    (hw : w ∈ P.startSet ∪ Set.range xVert) : P.cutRoot xVert w = w := by
  classical
  let S := (Finset.range (P.posIdx w + 1)).filter
    fun k ↦ (P.path (P.pathIdx w)).getVert k ∈ P.startSet ∪ Set.range xVert
  have h0 : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _),
    .inl (by rw [Walk.getVert_zero]; exact P.startPt_mem_startSet _)⟩
  have hj : P.posIdx w ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), by rwa [P.getVert_posIdx]⟩
  have hle : S.max' ⟨0, h0⟩ ≤ P.posIdx w := Finset.max'_le S ⟨0, h0⟩ (P.posIdx w) fun k hk ↦
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
  have hidx : P.cutRootIdx xVert w = P.posIdx w := le_antisymm hle (Finset.le_max' S _ hj)
  rw [cutRoot, hidx, P.getVert_posIdx]

private lemma getVert_congr_idx (P : PathForest G t) {i₁ i₂ : Fin t} (h : i₁ = i₂) (k : ℕ) :
    (P.path i₁).getVert k = (P.path i₂).getVert k := by subst h; rfl

private lemma cutRoot_eq_of_retained_adj (P : PathForest G t) (xVert : Fin r → V) {a b : V}
    (hadj : P.toSubgraph.Adj a b) (hdel : ∀ ℓ : Fin r, s(a, b) ≠ P.predEdge (xVert ℓ)) :
    P.cutRoot xVert a = P.cutRoot xVert b := by
  classical
  suffices hstep : ∀ {u v : V}, v ∉ P.startSet → P.predVert v = u →
      (∀ ℓ : Fin r, P.predEdge v ≠ P.predEdge (xVert ℓ)) →
      P.cutRoot xVert u = P.cutRoot xVert v by
    rcases P.adj_toSubgraph_iff_predEdge.mp hadj with ⟨hb, rfl⟩ | ⟨ha, rfl⟩
    · exact hstep hb rfl fun ℓ ↦ by rw [predEdge_def]; exact hdel ℓ
    · exact (hstep ha rfl fun ℓ ↦ by
        simpa only [predEdge_def, Sym2.eq_swap] using hdel ℓ).symm
  intro u v hv hpred hne; subst hpred
  have hvpos : 0 < P.posIdx v := P.posIdx_pos_iff.mpr hv
  have hvCut : v ∉ P.startSet ∪ Set.range xVert :=
    fun hc ↦ hc.elim hv fun ⟨ℓ, hℓ⟩ ↦ hne ℓ (hℓ ▸ rfl)
  have hp : P.pathIdx (P.predVert v) = P.pathIdx v := P.pathIdx_predVert v
  have hpos : P.posIdx (P.predVert v) + 1 = P.posIdx v := by rw [P.posIdx_predVert]; omega
  have hF : (Finset.range (P.posIdx (P.predVert v) + 1)).filter
      (fun k ↦ (P.path (P.pathIdx (P.predVert v))).getVert k ∈ P.startSet ∪ Set.range xVert) =
      (Finset.range (P.posIdx v + 1)).filter
      (fun k ↦ (P.path (P.pathIdx v)).getVert k ∈ P.startSet ∪ Set.range xVert) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, ← hpos, getVert_congr_idx P hp k]
    refine ⟨fun ⟨hk, hc⟩ ↦ ⟨by omega, hc⟩, fun ⟨hk, hc⟩ ↦ ⟨?_, hc⟩⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | heq
    · exact hlt
    · rw [heq, hpos, P.getVert_posIdx] at hc; exact (hvCut hc).elim
  have hidx : P.cutRootIdx xVert (P.predVert v) = P.cutRootIdx xVert v := by
    simp only [cutRootIdx]; congr 1
  rw [cutRoot, cutRoot, hidx]; exact getVert_congr_idx P hp _

private lemma isAcyclic_surgerySubgraph (P : PathForest G t) {sIdx : Fin r → Fin t}
    {xVert : Fin r → V} (hxInj : Function.Injective xVert)
    (hxNotStart : ∀ ℓ : Fin r, xVert ℓ ∉ P.startSet)
    (hAdj : ∀ ℓ : Fin r, G.Adj (P.startPt (sIdx ℓ)) (xVert ℓ)) :
    (P.surgerySubgraph sIdx xVert hAdj).coe.IsAcyclic := by
  let F₁ := P.surgerySubgraph sIdx xVert hAdj
  rw [(spanningCoeIsoUniv (P.surgerySubgraph_verts sIdx xVert hAdj)).isAcyclic_iff]
  have hP_acyc : P.toSubgraph.spanningCoe.IsAcyclic :=
    (spanningCoeIsoUniv P.toSubgraph_verts).isAcyclic_iff.mp
      P.isSpanningLinearForest_toSubgraph.isLinearForestSubgraph.isAcyclic
  have hBridge : ∀ ℓ : Fin r,
      F₁.spanningCoe.IsBridge s(P.startPt (sIdx ℓ), xVert ℓ) := fun ℓ ↦ by
    let U : Set V := {w : V | P.cutRoot xVert w = xVert ℓ}
    have hu : P.startPt (sIdx ℓ) ∉ U := by
      change P.cutRoot xVert (P.startPt (sIdx ℓ)) ≠ xVert ℓ
      rw [P.cutRoot_eq_self xVert (.inl (P.startPt_mem_startSet _))]
      exact fun heq ↦ hxNotStart ℓ (heq ▸ P.startPt_mem_startSet _)
    have hv : xVert ℓ ∈ U := P.cutRoot_eq_self xVert (.inr ⟨ℓ, rfl⟩)
    refine isBridge_of_unique_crossing hu hv fun a b hab hne ↦ ?_
    rw [Subgraph.spanningCoe_adj, surgerySubgraph_adj] at hab
    rcases hab with ⟨hsub, hdel⟩ | ⟨ℓ', hℓ'⟩
    · simp only [U, Set.mem_ofPred_eq, P.cutRoot_eq_of_retained_adj xVert hsub hdel]
    · have hneℓ : ℓ' ≠ ℓ := fun hEq ↦ hne (hEq ▸ hℓ')
      have hns : P.cutRoot xVert (P.startPt (sIdx ℓ')) ≠ xVert ℓ := by
        rw [P.cutRoot_eq_self xVert (.inl (P.startPt_mem_startSet _))]
        exact fun heq ↦ hxNotStart ℓ (heq ▸ P.startPt_mem_startSet _)
      have hnx : P.cutRoot xVert (xVert ℓ') ≠ xVert ℓ := by
        rw [P.cutRoot_eq_self xVert (.inr ⟨ℓ', rfl⟩)]; exact hxInj.ne hneℓ
      rcases Sym2.eq_iff.mp hℓ' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨fun h ↦ (hns h).elim, fun h ↦ (hnx h).elim⟩
      · exact ⟨fun h ↦ (hnx h).elim, fun h ↦ (hns h).elim⟩
  intro v c hc
  have hsub : ∀ e ∈ c.edges, e ∈ P.toSubgraph.spanningCoe.edgeSet := fun e he ↦ by
    have heF : e ∈ F₁.spanningCoe.edgeSet := c.edges_subset_edgeSet he
    induction e using Sym2.ind with | h a b =>
    rw [mem_edgeSet, Subgraph.spanningCoe_adj, surgerySubgraph_adj] at heF
    exact heF.elim And.left fun ⟨ℓ, hℓ⟩ ↦
      False.elim ((hBridge ℓ).notMem_edges_of_isCycle hc (hℓ ▸ he))
  exact hP_acyc (c.transfer P.toSubgraph.spanningCoe hsub) (hc.transfer hsub)

private lemma ncard_neighborSet_surgerySubgraph_le_two (P : PathForest G t)
    {sIdx : Fin r → Fin t} {xVert : Fin r → V} (hsInj : Function.Injective sIdx)
    (hxInj : Function.Injective xVert) (hxNotStart : ∀ ℓ : Fin r, xVert ℓ ∉ P.startSet)
    (hAdj : ∀ ℓ : Fin r, G.Adj (P.startPt (sIdx ℓ)) (xVert ℓ)) (w : V) :
    ((P.surgerySubgraph sIdx xVert hAdj).neighborSet w).ncard ≤ 2 := by
  let F₁ := P.surgerySubgraph sIdx xVert hAdj
  let A : Set V := {z : V | ∃ ℓ : Fin r, s(w, z) = s(P.startPt (sIdx ℓ), xVert ℓ)}
  by_cases hwS : w ∈ P.startSet
  · obtain ⟨s, rfl⟩ := P.mem_startSet_iff.mp hwS
    have hSub : F₁.neighborSet (P.startPt s) ⊆ P.toSubgraph.neighborSet (P.startPt s) ∪ A :=
      fun _ hz ↦ hz.elim (fun h ↦ .inl h.1) .inr
    have hA_fin : A.Finite := (Set.finite_range xVert).subset fun _ ⟨ℓ, hℓ⟩ ↦
      (Sym2.eq_iff.mp hℓ).elim (fun ⟨_, hz⟩ ↦ ⟨ℓ, hz.symm⟩)
        (fun ⟨h1, _⟩ ↦ False.elim (hxNotStart ℓ (h1 ▸ P.startPt_mem_startSet s)))
    have hA_le : A.ncard ≤ 1 := (Set.ncard_le_one hA_fin).mpr fun _ ⟨ℓ₁, h₁⟩ _ ⟨ℓ₂, h₂⟩ ↦ by
      rcases Sym2.eq_iff.mp h₁ with ⟨hs₁, rfl⟩ | ⟨hbad, _⟩
      · rcases Sym2.eq_iff.mp h₂ with ⟨hs₂, rfl⟩ | ⟨hbad, _⟩
        · rw [hsInj (P.startPt_injective (hs₁.symm.trans hs₂))]
        · exact (hxNotStart ℓ₂ (hbad ▸ P.startPt_mem_startSet s)).elim
      · exact (hxNotStart ℓ₁ (hbad ▸ P.startPt_mem_startSet s)).elim
    exact ((Set.ncard_le_ncard hSub ((P.finite_neighborSet_toSubgraph _).union hA_fin)).trans
      (Set.ncard_union_le _ _)).trans
      (Nat.add_le_add (P.ncard_neighborSet_toSubgraph_startPt_le_one s) hA_le)
  · by_cases hwX : w ∈ Set.range xVert
    · obtain ⟨ℓ, rfl⟩ := hwX
      have hSub : F₁.neighborSet (xVert ℓ) ⊆
          (P.toSubgraph.neighborSet (xVert ℓ) \ {P.predVert (xVert ℓ)}) ∪ A := fun _ hz ↦
        hz.elim (fun ⟨hP, hdel⟩ ↦ .inl ⟨hP, fun hzEq ↦ hdel ℓ
          (by rw [Set.mem_singleton_iff.mp hzEq, predEdge_def, Sym2.eq_swap])⟩) .inr
      have hB_fin : (P.toSubgraph.neighborSet (xVert ℓ) \ {P.predVert (xVert ℓ)}).Finite :=
        (P.finite_neighborSet_toSubgraph _).sdiff
      have hB_le : (P.toSubgraph.neighborSet (xVert ℓ) \ {P.predVert (xVert ℓ)}).ncard ≤ 1 := by
        have hmem : P.predVert (xVert ℓ) ∈ P.toSubgraph.neighborSet (xVert ℓ) :=
          (P.adj_toSubgraph_predVert (hxNotStart ℓ)).symm
        have hEq := Set.ncard_sdiff_singleton_add_one hmem (P.finite_neighborSet_toSubgraph _)
        have hle2 :=
          P.isSpanningLinearForest_toSubgraph.isLinearForestSubgraph.ncard_neighborSet_le_two
            (xVert ℓ)
        omega
      have hA_sub : A ⊆ {P.startPt (sIdx ℓ)} := fun z ⟨ℓ', hℓ'⟩ ↦ by
        rcases Sym2.eq_iff.mp hℓ' with ⟨hbad, _⟩ | ⟨hxEq, rfl⟩
        · exact (hxNotStart ℓ (hbad ▸ P.startPt_mem_startSet _)).elim
        · rw [Set.mem_singleton_iff, hxInj hxEq]
      have hA_le : A.ncard ≤ 1 :=
        (Set.ncard_le_ncard hA_sub (Set.finite_singleton _)).trans (by simp)
      exact ((Set.ncard_le_ncard hSub (hB_fin.union ((Set.finite_singleton _).subset hA_sub))).trans
        (Set.ncard_union_le _ _)).trans (Nat.add_le_add hB_le hA_le)
    · have hSub : F₁.neighborSet w ⊆ P.toSubgraph.neighborSet w := fun _ hz ↦
        hz.elim And.left fun ⟨ℓ, hℓ⟩ ↦ (Sym2.eq_iff.mp hℓ).elim
          (fun ⟨h1, _⟩ ↦ False.elim (hwS (h1 ▸ P.startPt_mem_startSet _)))
          (fun ⟨h1, _⟩ ↦ False.elim (hwX ⟨ℓ, h1.symm⟩))
      exact (Set.ncard_le_ncard hSub (P.finite_neighborSet_toSubgraph w)).trans
        (P.isSpanningLinearForest_toSubgraph.isLinearForestSubgraph.ncard_neighborSet_le_two w)

/-- **Cut-edge forest-surgery lemma**: replacing `{P.predEdge (xVert ℓ) | ℓ}` by
`{s(P.startPt (sIdx ℓ), xVert ℓ) | ℓ}` for injective `sIdx` and injective non-start `xVert`
preserves being a spanning linear forest. -/
theorem isSpanningLinearForest_surgerySubgraph (P : PathForest G t)
    {sIdx : Fin r → Fin t} {xVert : Fin r → V} (hsInj : Function.Injective sIdx)
    (hxInj : Function.Injective xVert) (hxNotStart : ∀ ℓ : Fin r, xVert ℓ ∉ P.startSet)
    (hAdj : ∀ ℓ : Fin r, G.Adj (P.startPt (sIdx ℓ)) (xVert ℓ)) :
    IsSpanningLinearForest (P.surgerySubgraph sIdx xVert hAdj) :=
  isSpanningLinearForest_iff.mpr ⟨Set.mem_univ, isLinearForestSubgraph_iff_isAcyclic_and_ncard.mpr
    ⟨P.isAcyclic_surgerySubgraph hxInj hxNotStart hAdj,
      P.ncard_neighborSet_surgerySubgraph_le_two hsInj hxInj hxNotStart hAdj⟩⟩

/-- Edge-count preservation under cut-edge forest surgery on a finite vertex set. -/
theorem ncard_edgeSet_surgerySubgraph [Finite V] (P : PathForest G t)
    {sIdx : Fin r → Fin t} {xVert : Fin r → V}
    (hxInj : Function.Injective xVert) (hxNotStart : ∀ ℓ : Fin r, xVert ℓ ∉ P.startSet)
    (hAdj : ∀ ℓ : Fin r, G.Adj (P.startPt (sIdx ℓ)) (xVert ℓ)) :
    (P.surgerySubgraph sIdx xVert hAdj).edgeSet.ncard = P.toSubgraph.edgeSet.ncard := by
  let Del := Set.range (fun ℓ : Fin r ↦ P.predEdge (xVert ℓ))
  let Add := Set.range (fun ℓ : Fin r ↦ s(P.startPt (sIdx ℓ), xVert ℓ))
  have hDelSub : Del ⊆ P.toSubgraph.edgeSet :=
    fun _ ⟨ℓ, h⟩ ↦ h ▸ P.predEdge_mem_edgeSet (hxNotStart ℓ)
  have hDelInj : Function.Injective (fun ℓ : Fin r ↦ P.predEdge (xVert ℓ)) := fun a b h ↦
    hxInj (P.predEdge_eq_imp (hxNotStart a) (hxNotStart b) h)
  have hAddInj : Function.Injective (fun ℓ : Fin r ↦ s(P.startPt (sIdx ℓ), xVert ℓ)) :=
    fun _ b h ↦ (Sym2.eq_iff.mp h).elim (fun ⟨_, hx⟩ ↦ hxInj hx)
      (fun ⟨hbad, _⟩ ↦ False.elim (hxNotStart b (hbad ▸ P.startPt_mem_startSet _)))
  have hDisj : Disjoint (P.toSubgraph.edgeSet \ Del) Add := by
    rw [Set.disjoint_left]; rintro _ ⟨heP, heNotDel⟩ ⟨ℓ, rfl⟩
    exact heNotDel ⟨ℓ, ((P.adj_toSubgraph_startPt_iff _ _).mp heP).2⟩
  have hDelCard : Del.ncard = r := by rw [Set.ncard_range_of_injective hDelInj, Nat.card_fin]
  have hAddCard : Add.ncard = r := by rw [Set.ncard_range_of_injective hAddInj, Nat.card_fin]
  rw [P.edgeSet_surgerySubgraph, Set.ncard_union_eq hDisj (Set.toFinite _) (Set.toFinite _)]
  have hDiff := Set.ncard_sdiff_add_ncard_of_subset hDelSub (Set.toFinite _); omega

/-- Component-count preservation (`= t`) under cut-edge forest surgery on a finite vertex set. -/
theorem card_connectedComponent_surgerySubgraph [Finite V] (P : PathForest G t)
    {sIdx : Fin r → Fin t} {xVert : Fin r → V} (hsInj : Function.Injective sIdx)
    (hxInj : Function.Injective xVert) (hxNotStart : ∀ ℓ : Fin r, xVert ℓ ∉ P.startSet)
    (hAdj : ∀ ℓ : Fin r, G.Adj (P.startPt (sIdx ℓ)) (xVert ℓ)) :
    Nat.card (P.surgerySubgraph sIdx xVert hAdj).coe.ConnectedComponent = t := by
  have h1 := (P.isSpanningLinearForest_surgerySubgraph hsInj hxInj hxNotStart hAdj)
    |>.ncard_edgeSet_add_card_connectedComponent
  have h2 := P.isSpanningLinearForest_toSubgraph.ncard_edgeSet_add_card_connectedComponent
  rw [P.ncard_edgeSet_surgerySubgraph hxInj hxNotStart hAdj] at h1
  rw [P.card_connectedComponent_toSubgraph] at h2; omega

/-- An untouched start vertex `P.startPt q` (`q ∉ Set.range sIdx`) still has at most `1` neighbor
in `P.surgerySubgraph` and is unreachable from any other start vertex `P.startPt q'`. -/
theorem untouched_startPt_surgerySubgraph (P : PathForest G t)
    {sIdx : Fin r → Fin t} {xVert : Fin r → V}
    (hxNotStart : ∀ ℓ : Fin r, xVert ℓ ∉ P.startSet)
    (hAdj : ∀ ℓ : Fin r, G.Adj (P.startPt (sIdx ℓ)) (xVert ℓ))
    {q : Fin t} (hq : ∀ ℓ : Fin r, sIdx ℓ ≠ q) :
    ((P.surgerySubgraph sIdx xVert hAdj).neighborSet (P.startPt q)).ncard ≤ 1 ∧
      ∀ q' : Fin t, q' ≠ q →
        ¬ (P.surgerySubgraph sIdx xVert hAdj).spanningCoe.Reachable
          (P.startPt q') (P.startPt q) := by
  refine ⟨?_, fun q' hq' ↦ ?_⟩
  · have hSub : (P.surgerySubgraph sIdx xVert hAdj).neighborSet (P.startPt q) ⊆
        P.toSubgraph.neighborSet (P.startPt q) := fun _ hz ↦
      hz.elim And.left fun ⟨ℓ, hℓ⟩ ↦ (Sym2.eq_iff.mp hℓ).elim
        (fun ⟨hs, _⟩ ↦ False.elim (hq ℓ (P.startPt_injective hs.symm)))
        (fun ⟨hbad, _⟩ ↦ False.elim (hxNotStart ℓ (hbad.symm ▸ P.startPt_mem_startSet q)))
    exact (Set.ncard_le_ncard hSub (P.finite_neighborSet_toSubgraph _)).trans
      (P.ncard_neighborSet_toSubgraph_startPt_le_one q)
  · let U : Set V := {w : V | P.cutRoot xVert w = P.startPt q}
    have hq_mem : P.startPt q ∈ U := P.cutRoot_eq_self xVert (.inl (P.startPt_mem_startSet q))
    have hq'_not : P.startPt q' ∉ U := fun h ↦ hq' (P.startPt_injective
      ((P.cutRoot_eq_self xVert (.inl (P.startPt_mem_startSet q'))).symm.trans h))
    refine fun hr ↦ not_reachable_of_forall_adj_iff (U := U) (fun a b hab ↦ ?_) hq_mem hq'_not
      hr.symm
    rw [Subgraph.spanningCoe_adj, surgerySubgraph_adj] at hab
    rcases hab with ⟨hsub, hdel⟩ | ⟨ℓ, hℓ⟩
    · simp only [U, Set.mem_ofPred_eq, P.cutRoot_eq_of_retained_adj xVert hsub hdel]
    · have hns : P.cutRoot xVert (P.startPt (sIdx ℓ)) ≠ P.startPt q := by
        rw [P.cutRoot_eq_self xVert (.inl (P.startPt_mem_startSet _))]
        exact P.startPt_injective.ne (hq ℓ)
      have hnx : P.cutRoot xVert (xVert ℓ) ≠ P.startPt q := by
        rw [P.cutRoot_eq_self xVert (.inr ⟨ℓ, rfl⟩)]
        exact fun heq ↦ hxNotStart ℓ (heq ▸ P.startPt_mem_startSet q)
      rcases Sym2.eq_iff.mp hℓ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨fun h ↦ (hns h).elim, fun h ↦ (hnx h).elim⟩
      · exact ⟨fun h ↦ (hnx h).elim, fun h ↦ (hns h).elim⟩

end BridgeSurgery

end PathForest

end Papers.arxiv_2602_23801
