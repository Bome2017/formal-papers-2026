/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zsuzsanna Jankó, Attila Joó, "Well-order
   a flame", arXiv:2602.01184v1, https://arxiv.org/abs/2602.01184. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_01184.Fillable

import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Transfinite Intersection of Fillable Sets and Fillable Closure (arXiv:2602.01184v1, Section 3)

Proves via transfinite recursion over ordinals that any nonempty family of `r`-fillable vertex sets
has an `r`-fillable intersection, and constructs the `⊆`-smallest `r`-fillable superset
(`fillableClosure`) of any root-avoiding vertex set for Jankó–Joó (*Well-order a flame*,
`arXiv:2602.01184v1`, Section 3).

## Main declarations

- **Intersection of fillable sets**: `isFillable_sInter`, `isFillable_iInter`.
- **Fillable closure**: `fillableClosure`, `fillableClosure_def`, `subset_fillableClosure`,
  `fillableClosure_minimal`, `isFillable_fillableClosure`, `isLeast_fillableClosure`,
  `IsFillable.fillableClosure_eq_self`, `fillableClosure_mono`.

## Source correspondence

`Well-order_a_flame.tex` (`arXiv:2602.01184v1`, Section 3,
lines 224–328):
- `\label{lem: intersection of fillable}` (Lemma 3.1, lines 224–319): `isFillable_sInter`,
  `isFillable_iInter`.
- `\label{cor: fillable closure}` (Corollary 3.2, lines 321–328): `fillableClosure`,
  `fillableClosure_def`, `subset_fillableClosure`, `fillableClosure_minimal`,
  `isFillable_fillableClosure`, `isLeast_fillableClosure`,
  `IsFillable.fillableClosure_eq_self`, `fillableClosure_mono`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_01184

open DirectedMultigraph TauCeti TauCeti.ArrowWalk

/-! ### 1. Transfinite Intersection of Fillable Vertex Sets -/

section FillableIntersection

universe u v

private def fillLayer {V : Type u} (r : V) (X : Ordinal.{u} → Set V) (α : Ordinal.{u}) : Set V :=
  {r}ᶜ ∩ ⋂ β < α, X β

private theorem mem_fillLayer {V : Type u} {r : V} {X : Ordinal.{u} → Set V} {α : Ordinal.{u}}
    {x : V} : x ∈ fillLayer r X α ↔ x ≠ r ∧ ∀ β < α, x ∈ X β := by simp [fillLayer]

private theorem root_notMem_fillLayer {V : Type u} (r : V) (X : Ordinal.{u} → Set V)
    (α : Ordinal.{u}) : r ∉ fillLayer r X α := fun h ↦ (mem_fillLayer.mp h).1 rfl

private theorem fillLayer_add_one {V : Type u} (r : V) (X : Ordinal.{u} → Set V)
    (α : Ordinal.{u}) : fillLayer r X (α + 1) = fillLayer r X α ∩ X α := by
  ext x; simp only [mem_fillLayer, Set.mem_inter_iff, Order.lt_add_one_iff]
  exact ⟨fun ⟨hr, h⟩ ↦ ⟨⟨hr, fun β hβ ↦ h β (le_of_lt hβ)⟩, h α le_rfl⟩,
    fun ⟨⟨hr, h⟩, hα⟩ ↦ ⟨hr, fun β hβ ↦ hβ.lt_or_eq.elim (h β) fun heq ↦ heq ▸ hα⟩⟩

private theorem fillLayer_mono {V : Type u} (r : V) (X : Ordinal.{u} → Set V)
    {β α : Ordinal.{u}} (hβα : β ≤ α) : fillLayer r X α ⊆ fillLayer r X β := fun _ hx ↦
  let ⟨hr, h⟩ := mem_fillLayer.mp hx
  mem_fillLayer.mpr ⟨hr, fun γ hγ ↦ h γ (hγ.trans_le hβα)⟩

private theorem fillLayer_limit {V : Type u} (r : V) (X : Ordinal.{u} → Set V)
    {α : Ordinal.{u}} (hα : Order.IsSuccLimit α) :
    fillLayer r X α = ⋂ β < α, fillLayer r X β := by
  ext x; simp only [mem_fillLayer, Set.mem_iInter]
  refine ⟨fun ⟨hr, h⟩ β hβ ↦ ⟨hr, fun γ hγ ↦ h γ (hγ.trans hβ)⟩, fun h ↦
    ⟨(h 0 hα.bot_lt).1, fun γ hγ ↦
      (h (γ + 1) (hα.add_one_lt hγ)).2 γ (Order.lt_add_one_iff.mpr le_rfl)⟩⟩

private lemma succ_inCut_X {V : Type u} {E : Type v} {G : DirectedMultigraph V E}
    {r : V} {X : Ordinal.{u} → Set V} {α : Ordinal.{u}} {e : E}
    (he : e ∈ inCut G Set.univ (fillLayer r X (α + 1)))
    (hne : e ∉ inCut G Set.univ (fillLayer r X α)) :
    G.tgt e ∈ fillLayer r X α ∧ G.src e ∈ fillLayer r X α ∧ e ∈ inCut G Set.univ (X α) := by
  rw [mem_inCut, fillLayer_add_one] at he
  have hsrc : G.src e ∈ fillLayer r X α := by_contra fun hs ↦ hne ⟨Set.mem_univ _, hs, he.2.2.1⟩
  exact ⟨he.2.2.1, hsrc, Set.mem_univ _, fun h ↦ he.2.1 ⟨hsrc, h⟩, he.2.2.2⟩

private noncomputable def succEdge {V : Type u} {E : Type v} (G : DirectedMultigraph V E)
    (r : V) (X : Ordinal.{u} → Set V)
    (P : ∀ β, ∀ e : inCut G Set.univ (X β), ArrowWalk G.ArrowHom r (G.tgt e.1))
    (α : Ordinal.{u}) {e : E} (he : e ∈ inCut G Set.univ (fillLayer r X (α + 1)))
    (hne : e ∉ inCut G Set.univ (fillLayer r X α)) : inCut G Set.univ (fillLayer r X α) :=
  let hinfo := succ_inCut_X he hne
  let hex := exists_last_inCut_edge (P α ⟨e, hinfo.2.2⟩)
    (root_notMem_fillLayer r X α) hinfo.1
  ⟨hex.choose, hex.choose_spec.choose_spec.1⟩

private noncomputable def succTail {V : Type u} {E : Type v} (G : DirectedMultigraph V E)
    (r : V) (X : Ordinal.{u} → Set V)
    (P : ∀ β, ∀ e : inCut G Set.univ (X β), ArrowWalk G.ArrowHom r (G.tgt e.1))
    (α : Ordinal.{u}) {e : E} (he : e ∈ inCut G Set.univ (fillLayer r X (α + 1)))
    (hne : e ∉ inCut G Set.univ (fillLayer r X α)) :
    ArrowWalk G.ArrowHom (G.tgt (succEdge G r X P α he hne).1) (G.tgt e) :=
  let hinfo := succ_inCut_X he hne
  let hex := exists_last_inCut_edge (P α ⟨e, hinfo.2.2⟩)
    (root_notMem_fillLayer r X α) hinfo.1
  (exists_comp_eq_terminalSegment (P α ⟨e, hinfo.2.2⟩)
    hex.choose hex.choose_spec.choose).choose

private lemma succEdge_mem {V : Type u} {E : Type v} {G : DirectedMultigraph V E}
    {r : V} {X : Ordinal.{u} → Set V}
    {P : ∀ β, ∀ e : inCut G Set.univ (X β), ArrowWalk G.ArrowHom r (G.tgt e.1)}
    {α : Ordinal.{u}} {e : E} (he : e ∈ inCut G Set.univ (fillLayer r X (α + 1)))
    (hne : e ∉ inCut G Set.univ (fillLayer r X α)) :
    (succEdge G r X P α he hne).1 ∈ edgeSet (P α ⟨e, (succ_inCut_X he hne).2.2⟩) :=
  (exists_last_inCut_edge (P α ⟨e, (succ_inCut_X he hne).2.2⟩)
    (root_notMem_fillLayer r X α) (succ_inCut_X he hne).1).choose_spec.choose

private lemma succTail_spec {V : Type u} {E : Type v} {G : DirectedMultigraph V E}
    {r : V} {X : Ordinal.{u} → Set V}
    {P : ∀ β, ∀ e : inCut G Set.univ (X β), ArrowWalk G.ArrowHom r (G.tgt e.1)}
    {α : Ordinal.{u}} {e : E} (he : e ∈ inCut G Set.univ (fillLayer r X (α + 1)))
    (hne : e ∉ inCut G Set.univ (fillLayer r X α))
    (hP : (P α ⟨e, (succ_inCut_X he hne).2.2⟩).IsPath)
    (heP : e ∈ edgeSet (P α ⟨e, (succ_inCut_X he hne).2.2⟩)) :
    (succTail G r X P α he hne).IsPath ∧
      edgeSet (succTail G r X P α he hne) ⊆ edgeSet (P α ⟨e, (succ_inCut_X he hne).2.2⟩) ∧
      (succTail G r X P α he hne).vertices ⊆ (P α ⟨e, (succ_inCut_X he hne).2.2⟩).vertices ∧
      (∀ v ∈ (succTail G r X P α he hne).vertices, v ∈ fillLayer r X α) ∧
      e ∈ edgeSet (succTail G r X P α he hne) := by
  let Pe := P α ⟨e, (succ_inCut_X he hne).2.2⟩
  have hfP : (succEdge G r X P α he hne).1 ∈ edgeSet Pe := succEdge_mem he hne
  have hfe : (succEdge G r X P α he hne).1 ≠ e := fun h ↦ hne (h ▸ (succEdge G r X P α he hne).2)
  have hq_eq : terminalSegment Pe (succEdge G r X P α he hne).1 hfP =
      ((nil (G.src (succEdge G r X P α he hne).1)).cons
        ⟨(succEdge G r X P α he hne).1, rfl, rfl⟩).comp (succTail G r X P α he hne) :=
    (exists_comp_eq_terminalSegment _ _ _).choose_spec
  have hterm_path := isPath_terminalSegment hP (succEdge G r X P α he hne).1 hfP
  have hq_sub : edgeSet (succTail G r X P α he hne) ⊆ edgeSet Pe := fun x hx ↦
    terminalSegment_edgeSet_subset Pe _ hfP
      (by rw [hq_eq, edgeSet_comp]; exact Or.inr hx)
  have hq_verts : (succTail G r X P α he hne).vertices ⊆ Pe.vertices := fun v hv ↦ by
    rw [vertices_eq_cons_map_target_arrows] at hv
    rcases List.mem_cons.mp hv with rfl | hm
    · exact tgt_mem_vertices_of_mem_edgeSet hfP
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
      exact a.2.2.2.2 ▸ tgt_mem_vertices_of_mem_edgeSet
        (hq_sub (mem_edgeSet.mpr (mem_arrows_iff_mem_walkEdges.mp ha)))
  have hq_layer : ∀ v ∈ (succTail G r X P α he hne).vertices, v ∈ fillLayer r X α := fun v hv ↦ by
    have hnodup := (isPath_def _).mp hterm_path
    change ((terminalSegment Pe (succEdge G r X P α he hne).1 hfP).vertices).Nodup at hnodup
    rw [hq_eq, vertices_nil_cons_comp] at hnodup
    have hhex := (exists_last_inCut_edge Pe
      (root_notMem_fillLayer r X α) (succ_inCut_X he hne).1).choose_spec.choose_spec.2.1
    change ∀ w ∈ (terminalSegment Pe (succEdge G r X P α he hne).1 hfP).vertices,
      w ≠ G.src (succEdge G r X P α he hne).1 → w ∈ fillLayer r X α at hhex
    exact hhex v (by rw [hq_eq, vertices_nil_cons_comp]; exact .tail _ hv)
      fun h ↦ (List.nodup_cons.mp hnodup).1 (h ▸ hv)
  have he_mem : e ∈ edgeSet (succTail G r X P α he hne) := by
    have ht : e ∈ edgeSet (terminalSegment Pe (succEdge G r X P α he hne).1 hfP) :=
      (mem_terminalSegment_or_symm hP hfP heP hfe).resolve_right fun hf_term ↦ hfe <|
        Set.mem_singleton_iff.mp <| (initialSegment_edgeSet_inter_terminalSegment hP e heP).subset
          ⟨by rwa [initialSegment_self_of_tgt_eq hP heP], hf_term⟩
    rw [hq_eq, edgeSet_comp, edgeSet_cons, edgeSet_nil, Set.mem_union, Set.mem_insert_iff,
      Set.mem_empty_iff_false, or_false] at ht
    exact ht.resolve_left fun h ↦ hfe h.symm
  exact ⟨(hq_eq ▸ hterm_path).of_comp_right, hq_sub, hq_verts, hq_layer, he_mem⟩

private noncomputable def recFillZero {V : Type u} {E : Type v} (G : DirectedMultigraph V E)
    (r : V) (X : Ordinal.{u} → Set V) (e : inCut G Set.univ (fillLayer r X 0)) :
    ArrowWalk G.ArrowHom r (G.tgt e.1) :=
  (nil r).cons ⟨e.1, by_contra fun hne ↦
    e.2.2.1 (mem_fillLayer.mpr ⟨hne, fun _ hβ ↦ (not_lt_bot hβ).elim⟩), rfl⟩

private noncomputable def recFillSucc {V : Type u} {E : Type v} (G : DirectedMultigraph V E)
    (r : V) (X : Ordinal.{u} → Set V)
    (P : ∀ β, ∀ e : inCut G Set.univ (X β), ArrowWalk G.ArrowHom r (G.tgt e.1))
    (α : Ordinal.{u})
    (Q_prev : ∀ e : inCut G Set.univ (fillLayer r X α), ArrowWalk G.ArrowHom r (G.tgt e.1))
    (e : inCut G Set.univ (fillLayer r X (α + 1))) :
    ArrowWalk G.ArrowHom r (G.tgt e.1) := by
  classical
  exact if he : e.1 ∈ inCut G Set.univ (fillLayer r X α) then Q_prev ⟨e.1, he⟩
  else (Q_prev (succEdge G r X P α e.2 he)).comp (succTail G r X P α e.2 he)

private noncomputable def limIdx {V : Type u} {E : Type v} (G : DirectedMultigraph V E)
    (r : V) (X : Ordinal.{u} → Set V) (α : Ordinal.{u}) (e : E) : Ordinal.{u} :=
  sInf {β : Ordinal.{u} | β < α ∧ e ∈ inCut G Set.univ (fillLayer r X β)}

private lemma limIdx_mem {V : Type u} {E : Type v} {G : DirectedMultigraph V E}
    {r : V} {X : Ordinal.{u} → Set V} {α : Ordinal.{u}} (hα : Order.IsSuccLimit α)
    {e : E} (he : e ∈ inCut G Set.univ (fillLayer r X α)) :
    limIdx G r X α e < α ∧ e ∈ inCut G Set.univ (fillLayer r X (limIdx G r X α e)) := by
  have hnon : {β : Ordinal.{u} | β < α ∧ e ∈ inCut G Set.univ (fillLayer r X β)}.Nonempty := by
    have hsrc := he.2.1
    simp only [fillLayer_limit r X hα, Set.mem_iInter, not_forall] at hsrc
    obtain ⟨β, hβ_lt, hs⟩ := hsrc
    exact ⟨β, hβ_lt, Set.mem_univ _, hs, fillLayer_mono r X hβ_lt.le he.2.2⟩
  exact csInf_mem hnon

private noncomputable def recFillLim {V : Type u} {E : Type v} (G : DirectedMultigraph V E)
    (r : V) (X : Ordinal.{u} → Set V) (α : Ordinal.{u}) (hα : Order.IsSuccLimit α)
    (Q_lt : ∀ β < α, ∀ e : inCut G Set.univ (fillLayer r X β), ArrowWalk G.ArrowHom r (G.tgt e.1))
    (e : inCut G Set.univ (fillLayer r X α)) : ArrowWalk G.ArrowHom r (G.tgt e.1) :=
  Q_lt (limIdx G r X α e) (limIdx_mem hα e.2).1 ⟨e.1, (limIdx_mem hα e.2).2⟩

private noncomputable def recFillPath {V : Type u} {E : Type v} (G : DirectedMultigraph V E)
    (r : V) (X : Ordinal.{u} → Set V)
    (P : ∀ β, ∀ e : inCut G Set.univ (X β), ArrowWalk G.ArrowHom r (G.tgt e.1))
    (α : Ordinal.{u}) :
    ∀ e : inCut G Set.univ (fillLayer r X α), ArrowWalk G.ArrowHom r (G.tgt e.1) :=
  Ordinal.limitRecOn α (recFillZero G r X) (fun β Q_prev ↦ recFillSucc G r X P β Q_prev)
    (fun β hβ Q_lt ↦ recFillLim G r X β hβ Q_lt)

private lemma recFillPath_zero {V : Type u} {E : Type v} (G : DirectedMultigraph V E)
    (r : V) (X : Ordinal.{u} → Set V)
    (P : ∀ β, ∀ e : inCut G Set.univ (X β), ArrowWalk G.ArrowHom r (G.tgt e.1))
    (e : inCut G Set.univ (fillLayer r X 0)) :
    recFillPath G r X P 0 e = recFillZero G r X e :=
  congrFun (Ordinal.limitRecOn_zero _ _ _) e

private lemma recFillPath_add_one {V : Type u} {E : Type v} (G : DirectedMultigraph V E)
    (r : V) (X : Ordinal.{u} → Set V)
    (P : ∀ β, ∀ e : inCut G Set.univ (X β), ArrowWalk G.ArrowHom r (G.tgt e.1))
    (α : Ordinal.{u}) (e : inCut G Set.univ (fillLayer r X (α + 1))) :
    recFillPath G r X P (α + 1) e = recFillSucc G r X P α (recFillPath G r X P α) e :=
  congrFun (Ordinal.limitRecOn_add_one _ _ _ _) e

private lemma recFillPath_limit {V : Type u} {E : Type v} (G : DirectedMultigraph V E)
    (r : V) (X : Ordinal.{u} → Set V)
    (P : ∀ β, ∀ e : inCut G Set.univ (X β), ArrowWalk G.ArrowHom r (G.tgt e.1))
    {α : Ordinal.{u}} (hα : Order.IsSuccLimit α) (e : inCut G Set.univ (fillLayer r X α)) :
    recFillPath G r X P α e = recFillLim G r X α hα (fun β _ ↦ recFillPath G r X P β) e :=
  congrFun (Ordinal.limitRecOn_limit _ _ _ _ hα) e

private def FillInv {V : Type u} {E : Type v} (G : DirectedMultigraph V E)
    (r : V) (X : Ordinal.{u} → Set V)
    (P : ∀ β, ∀ e : inCut G Set.univ (X β), ArrowWalk G.ArrowHom r (G.tgt e.1))
    (α : Ordinal.{u}) : Prop :=
  (∀ e : inCut G Set.univ (fillLayer r X α),
    IsSetPath G Set.univ {r} (fillLayer r X α) (recFillPath G r X P α e)) ∧
  Pairwise (fun e₁ e₂ : inCut G Set.univ (fillLayer r X α) ↦
    Disjoint (edgeSet (recFillPath G r X P α e₁)) (edgeSet (recFillPath G r X P α e₂))) ∧
  (∀ e : inCut G Set.univ (fillLayer r X α), e.1 ∈ edgeSet (recFillPath G r X P α e)) ∧
  (∀ γ < α, ∀ e : inCut G Set.univ (fillLayer r X α),
    ∃ (f : inCut G Set.univ (fillLayer r X γ))
      (hf : f.1 ∈ edgeSet (recFillPath G r X P α e)),
      edgeSet (recFillPath G r X P α e) ∩ inCut G Set.univ (fillLayer r X γ) = {f.1} ∧
      initialSegment (recFillPath G r X P α e) f.1 hf = recFillPath G r X P γ f)

private lemma fillInv_zero {V : Type u} {E : Type v} (G : DirectedMultigraph V E)
    (r : V) (X : Ordinal.{u} → Set V)
    (P : ∀ β, ∀ e : inCut G Set.univ (X β), ArrowWalk G.ArrowHom r (G.tgt e.1)) :
    FillInv G r X P 0 := by
  refine ⟨fun e ↦ ?_, fun e₁ e₂ hne ↦ ?_, fun e ↦ ?_, fun γ hγ ↦ (not_lt_bot hγ).elim⟩
  · rw [recFillPath_zero, recFillZero]
    refine ⟨rfl, e.2.2.2, ?_, Set.subset_univ _, fun v hv hvr hvt ↦ ?_⟩
    · rw [isPath_def, vertices_cons, vertices_nil, List.concat_eq_append, List.singleton_append]
      exact List.nodup_cons.mpr ⟨fun h ↦ by
        have hm := e.2.2.2; rw [← List.mem_singleton.mp h] at hm
        exact root_notMem_fillLayer r X 0 hm, List.nodup_singleton _⟩
    · rw [vertices_cons, vertices_nil, List.concat_eq_append, List.mem_append, List.mem_singleton,
        List.mem_singleton] at hv
      exact (hv.elim hvr hvt).elim
  · dsimp only; rw [recFillPath_zero, recFillPath_zero, recFillZero, recFillZero]
    simp only [edgeSet_cons, edgeSet_nil, Set.disjoint_left, Set.mem_insert_iff,
      Set.mem_empty_iff_false, or_false]
    intro x hx₁ hx₂; exact hne (Subtype.ext (hx₁.symm.trans hx₂))
  · rw [recFillPath_zero, recFillZero]; simp

private lemma fillInv_succ_disjoint_tail {V : Type u} {E : Type v} {G : DirectedMultigraph V E}
    {r : V} {X : Ordinal.{u} → Set V}
    {P : ∀ β, ∀ e : inCut G Set.univ (X β), ArrowWalk G.ArrowHom r (G.tgt e.1)}
    (hP_sp : ∀ β e, IsSetPath G Set.univ {r} (X β) (P β e))
    (hP_mem : ∀ β e, e.1 ∈ edgeSet (P β e))
    {α : Ordinal.{u}} (ih : FillInv G r X P α) (h : inCut G Set.univ (fillLayer r X α))
    {e : E} (he : e ∈ inCut G Set.univ (fillLayer r X (α + 1)))
    (hne : e ∉ inCut G Set.univ (fillLayer r X α)) :
    Disjoint (edgeSet (recFillPath G r X P α h)) (edgeSet (succTail G r X P α he hne)) := by
  rw [Set.disjoint_left]; intro g hg₁ hg₂
  have hQ := ih.1 h; have hQp := (isSetPath_iff.mp hQ).2.2.1
  have hnot := ((isSetPath_root_iff (root_notMem_fillLayer r X α) h.2.2.2 _).mp hQ).2 _
    (src_mem_vertices_of_mem_edgeSet hg₁) (src_ne_tgt_of_mem_edgeSet hQp hg₁)
  have hspec := succTail_spec he hne (isSetPath_iff.mp (hP_sp α _)).2.2.1 (hP_mem α _)
  exact hnot (hspec.2.2.2.1 _ (src_mem_vertices_of_mem_edgeSet hg₂))

private lemma succEdge_ne_of_mem_inCut {V : Type u} {E : Type v} {G : DirectedMultigraph V E}
    {r : V} {X : Ordinal.{u} → Set V}
    {P : ∀ β, ∀ e : inCut G Set.univ (X β), ArrowWalk G.ArrowHom r (G.tgt e.1)}
    (hrX : ∀ β, r ∉ X β) (hP_sp : ∀ β e, IsSetPath G Set.univ {r} (X β) (P β e))
    (hP_mem : ∀ β e, e.1 ∈ edgeSet (P β e)) {α : Ordinal.{u}} {e₁ e₂ : E}
    (he₁ : e₁ ∈ inCut G Set.univ (fillLayer r X (α + 1)))
    (he₂ : e₂ ∈ inCut G Set.univ (fillLayer r X (α + 1)))
    (hne₂ : e₂ ∉ inCut G Set.univ (fillLayer r X α)) :
    e₁ ≠ (succEdge G r X P α he₂ hne₂).1 := fun heq ↦ by
  let f₂ := succEdge G r X P α he₂ hne₂
  have htgt_inX : G.tgt f₂.1 ∈ X α := by
    have h := he₁.2.2; rw [fillLayer_add_one] at h; exact heq ▸ h.2
  have hPe₂ := hP_sp α ⟨e₂, (succ_inCut_X he₂ hne₂).2.2⟩
  have hf₂_mem := succEdge_mem (P := P) he₂ hne₂
  have hne_tgt : G.tgt f₂.1 ≠ G.tgt e₂ := fun ht ↦ by
    have hfe := tgt_inj_on_isPath (isSetPath_iff.mp hPe₂).2.2.1 hf₂_mem (hP_mem α _) ht
    have hf₂c : f₂.1 ∈ inCut G Set.univ (fillLayer r X α) := f₂.2
    rw [hfe] at hf₂c; exact hne₂ hf₂c
  exact absurd htgt_inX (((isSetPath_root_iff (hrX α) (succ_inCut_X he₂ hne₂).2.2.2.2 _).mp
    hPe₂).2 _ (tgt_mem_vertices_of_mem_edgeSet hf₂_mem) hne_tgt)

private lemma initialSegment_comp_left_of_path {V : Type u} {E : Type v}
    {G : DirectedMultigraph V E} {s u t : V}
    {p₁ : ArrowWalk G.ArrowHom s u} {p₂ : ArrowWalk G.ArrowHom u t}
    (hp : (p₁.comp p₂).IsPath) {e : E} (he₁ : e ∈ edgeSet p₁)
    (he : e ∈ edgeSet (p₁.comp p₂)) :
    initialSegment (p₁.comp p₂) e he = initialSegment p₁ e he₁ :=
  eq_of_isPath_edgeSet_subset hp (isPath_initialSegment hp e he)
    (isPath_initialSegment hp.of_comp_left e he₁)
    (initialSegment_edgeSet_subset _ e he)
    ((initialSegment_edgeSet_subset _ e he₁).trans (by simp))

private lemma fillInv_add_one {V : Type u} {E : Type v} {G : DirectedMultigraph V E}
    {r : V} {X : Ordinal.{u} → Set V}
    {P : ∀ β, ∀ e : inCut G Set.univ (X β), ArrowWalk G.ArrowHom r (G.tgt e.1)}
    (hrX : ∀ β, r ∉ X β) (hP_sp : ∀ β e, IsSetPath G Set.univ {r} (X β) (P β e))
    (hP_disj : ∀ β, Pairwise fun e₁ e₂ ↦ Disjoint (edgeSet (P β e₁)) (edgeSet (P β e₂)))
    (hP_mem : ∀ β e, e.1 ∈ edgeSet (P β e))
    {α : Ordinal.{u}} (ih : FillInv G r X P α) : FillInv G r X P (α + 1) := by
  classical
  have hsp_succ : ∀ e : inCut G Set.univ (fillLayer r X (α + 1)),
      IsSetPath G Set.univ {r} (fillLayer r X (α + 1)) (recFillPath G r X P (α + 1) e) := by
    intro e; rw [recFillPath_add_one, recFillSucc]
    by_cases heα : e.1 ∈ inCut G Set.univ (fillLayer r X α)
    · simp only [heα, ↓reduceDIte]
      have hQ := (isSetPath_root_iff (root_notMem_fillLayer r X α) heα.2.2 _).mp
        (ih.1 ⟨e.1, heα⟩)
      exact (isSetPath_root_iff (root_notMem_fillLayer r X (α + 1)) e.2.2.2 _).mpr
        ⟨hQ.1, fun v hv hvt hvs ↦
          hQ.2 v hv hvt (fillLayer_mono r X (Order.lt_add_one_iff.mpr le_rfl).le hvs)⟩
    · simp only [heα, ↓reduceDIte]
      let f := succEdge G r X P α e.2 heα; let q := succTail G r X P α e.2 heα
      have hPe := hP_sp α ⟨e.1, (succ_inCut_X e.2 heα).2.2⟩
      have hspec := succTail_spec e.2 heα (isSetPath_iff.mp hPe).2.2.1 (hP_mem α _)
      have hQ := (isSetPath_root_iff (root_notMem_fillLayer r X α) f.2.2.2 _).mp (ih.1 f)
      have hcomp := IsPath.comp_of_inter_eq hQ.1 hspec.1
        fun v hv₁ hv₂ ↦ by_contra fun hne ↦ hQ.2 v hv₁ hne (hspec.2.2.2.1 v hv₂)
      refine (isSetPath_root_iff (root_notMem_fillLayer r X (α + 1)) e.2.2.2 _).mpr
        ⟨hcomp, fun v hv hvt hvs ↦ ?_⟩
      rw [fillLayer_add_one] at hvs
      have hPe_not := (isSetPath_root_iff (hrX α) (succ_inCut_X e.2 heα).2.2.2.2 _).mp hPe
      rcases (mem_vertices_comp_iff _ _).mp hv with hv₁ | hv₂
      · by_cases hvf : v = G.tgt f.1
        · exact hPe_not.2 v
            (hspec.2.2.1 (hvf ▸ @Quiver.Path.start_mem_vertices V ⟨G.ArrowHom⟩ _ _ q)) hvt hvs.2
        · exact hQ.2 v hv₁ hvf hvs.1
      · exact hPe_not.2 v (hspec.2.2.1 hv₂) hvt hvs.2
  refine ⟨hsp_succ, ?_, ?_, ?_⟩
  · intro e₁ e₂ hne; rw [recFillPath_add_one, recFillPath_add_one, recFillSucc, recFillSucc]
    by_cases he₁ : e₁.1 ∈ inCut G Set.univ (fillLayer r X α) <;>
      by_cases he₂ : e₂.1 ∈ inCut G Set.univ (fillLayer r X α)
    · simp only [he₁, he₂, ↓reduceDIte]
      exact @ih.2.1 ⟨e₁.1, he₁⟩ ⟨e₂.1, he₂⟩ fun h ↦
        hne (Subtype.ext (congrArg (fun a : inCut G Set.univ (fillLayer r X α) ↦ a.1) h))
    · simp only [he₁, he₂, ↓reduceDIte, edgeSet_comp, Set.disjoint_union_right]
      exact ⟨@ih.2.1 ⟨e₁.1, he₁⟩ (succEdge G r X P α e₂.2 he₂) fun h ↦
          succEdge_ne_of_mem_inCut hrX hP_sp hP_mem e₁.2 e₂.2 he₂
            (congrArg (fun a : inCut G Set.univ (fillLayer r X α) ↦ a.1) h),
        fillInv_succ_disjoint_tail hP_sp hP_mem ih ⟨e₁.1, he₁⟩ e₂.2 he₂⟩
    · simp only [he₁, he₂, ↓reduceDIte, edgeSet_comp, Set.disjoint_union_left]
      exact ⟨@ih.2.1 (succEdge G r X P α e₁.2 he₁) ⟨e₂.1, he₂⟩ fun h ↦
          succEdge_ne_of_mem_inCut hrX hP_sp hP_mem e₂.2 e₁.2 he₁
            (congrArg (fun a : inCut G Set.univ (fillLayer r X α) ↦ a.1) h.symm),
        (fillInv_succ_disjoint_tail hP_sp hP_mem ih ⟨e₂.1, he₂⟩ e₁.2 he₁).symm⟩
    · simp only [he₁, he₂, ↓reduceDIte]
      have hdisj_P := @hP_disj α ⟨e₁.1, (succ_inCut_X e₁.2 he₁).2.2⟩
        ⟨e₂.1, (succ_inCut_X e₂.2 he₂).2.2⟩ fun h ↦
          hne (Subtype.ext (congrArg (fun a : inCut G Set.univ (X α) ↦ a.1) h))
      have hne_f : succEdge G r X P α e₁.2 he₁ ≠ succEdge G r X P α e₂.2 he₂ := fun h ↦
        Set.disjoint_left.mp hdisj_P (succEdge_mem (P := P) e₁.2 he₁)
          ((congrArg (fun a : inCut G Set.univ (fillLayer r X α) ↦ a.1) h) ▸
            succEdge_mem (P := P) e₂.2 he₂)
      have hsp₁ := succTail_spec e₁.2 he₁ (isSetPath_iff.mp (hP_sp α _)).2.2.1 (hP_mem α _)
      have hsp₂ := succTail_spec e₂.2 he₂ (isSetPath_iff.mp (hP_sp α _)).2.2.1 (hP_mem α _)
      rw [edgeSet_comp, edgeSet_comp,
        Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
      exact ⟨⟨ih.2.1 hne_f, fillInv_succ_disjoint_tail hP_sp hP_mem ih _ e₂.2 he₂⟩,
        ⟨(fillInv_succ_disjoint_tail hP_sp hP_mem ih _ e₁.2 he₁).symm,
          hdisj_P.mono hsp₁.2.1 hsp₂.2.1⟩⟩
  · intro e; rw [recFillPath_add_one, recFillSucc]
    by_cases heα : e.1 ∈ inCut G Set.univ (fillLayer r X α)
    · simp only [heα, ↓reduceDIte]; exact ih.2.2.1 ⟨e.1, heα⟩
    · simp only [heα, ↓reduceDIte, edgeSet_comp]
      exact Or.inr (succTail_spec e.2 heα (isSetPath_iff.mp (hP_sp α _)).2.2.1 (hP_mem α _)).2.2.2.2
  · intro γ hγ e
    have hpath := (isSetPath_iff.mp (hsp_succ e)).2.2.1
    rw [recFillPath_add_one, recFillSucc] at hpath ⊢
    rcases (Order.lt_add_one_iff.mp hγ).lt_or_eq with hlt | hγα
    · by_cases heα : e.1 ∈ inCut G Set.univ (fillLayer r X α)
      · simp only [heα, ↓reduceDIte]; exact ih.2.2.2 γ hlt ⟨e.1, heα⟩
      · simp only [heα, ↓reduceDIte] at hpath ⊢
        let f₀ := succEdge G r X P α e.2 heα; let q := succTail G r X P α e.2 heα
        obtain ⟨fγ, hfγ, hinter, hinit⟩ := ih.2.2.2 γ hlt f₀
        have hsp_q := succTail_spec e.2 heα (isSetPath_iff.mp (hP_sp α _)).2.2.1 (hP_mem α _)
        have hq_disj : ∀ g ∈ edgeSet q, g ∉ inCut G Set.univ (fillLayer r X γ) := fun g hg hcut ↦
          hcut.2.1 (fillLayer_mono r X hlt.le
            (hsp_q.2.2.2.1 _ (src_mem_vertices_of_mem_edgeSet hg)))
        have hfγ_comp : fγ.1 ∈ edgeSet ((recFillPath G r X P α f₀).comp q) := by
          rw [edgeSet_comp]; exact Or.inl hfγ
        refine ⟨fγ, hfγ_comp, ?_, (initialSegment_comp_left_of_path hpath hfγ hfγ_comp).trans hinit⟩
        ext g; simp only [edgeSet_comp, Set.mem_inter_iff, Set.mem_union, Set.mem_singleton_iff]
        exact ⟨fun ⟨hg, hgcut⟩ ↦ hg.elim (fun h ↦ hinter.subset ⟨h, hgcut⟩)
          fun h ↦ (hq_disj g h hgcut).elim, fun h ↦ h ▸ ⟨Or.inl hfγ, fγ.2⟩⟩
    · subst hγα
      by_cases heα : e.1 ∈ inCut G Set.univ (fillLayer r X γ)
      · simp only [heα, ↓reduceDIte]
        let f : inCut G Set.univ (fillLayer r X γ) := ⟨e.1, heα⟩
        have hf_mem := ih.2.2.1 f; have hQ_sp := ih.1 f
        have hQp := (isSetPath_iff.mp hQ_sp).2.2.1
        have hinter := ((isSetPath_root_iff_inter_inCut (root_notMem_fillLayer r X γ)
          f.2.2.2 _).mp hQ_sp).2
        have hlast := lastEdge_eq_of_tgt_eq hQp hf_mem fun h : r = G.tgt f.1 ↦ by
          have hm := f.2.2.2; rw [← h] at hm; exact root_notMem_fillLayer r X γ hm
        rw [hlast] at hinter
        exact ⟨f, hf_mem, hinter, initialSegment_self_of_tgt_eq hQp hf_mem⟩
      · simp only [heα, ↓reduceDIte] at hpath ⊢
        have hf₀_mem := ih.2.2.1 (succEdge G r X P γ e.2 heα)
        have hQ_sp := ih.1 (succEdge G r X P γ e.2 heα)
        have hQp := (isSetPath_iff.mp hQ_sp).2.2.1
        have hf₀_comp : (succEdge G r X P γ e.2 heα).1 ∈
            edgeSet ((recFillPath G r X P γ (succEdge G r X P γ e.2 heα)).comp
              (succTail G r X P γ e.2 heα)) := by
          rw [edgeSet_comp]; exact Or.inl hf₀_mem
        have hinter := ((isSetPath_root_iff_inter_inCut (root_notMem_fillLayer r X γ)
          (succEdge G r X P γ e.2 heα).2.2.2 _).mp hQ_sp).2
        have hlast := lastEdge_eq_of_tgt_eq hQp hf₀_mem
          (fun h : r = G.tgt (succEdge G r X P γ e.2 heα).1 ↦ by
            have hm := (succEdge G r X P γ e.2 heα).2.2.2
            rw [← h] at hm; exact root_notMem_fillLayer r X γ hm)
        rw [hlast] at hinter
        have hsp_q := succTail_spec e.2 heα (isSetPath_iff.mp (hP_sp γ _)).2.2.1 (hP_mem γ _)
        have hq_disj : ∀ g ∈ edgeSet (succTail G r X P γ e.2 heα),
            g ∉ inCut G Set.univ (fillLayer r X γ) := fun g hg hcut ↦
          hcut.2.1 (hsp_q.2.2.2.1 _ (src_mem_vertices_of_mem_edgeSet hg))
        refine ⟨succEdge G r X P γ e.2 heα, hf₀_comp, ?_,
          (initialSegment_comp_left_of_path hpath hf₀_mem hf₀_comp).trans
            (initialSegment_self_of_tgt_eq hQp hf₀_mem)⟩
        ext g; simp only [edgeSet_comp, Set.mem_inter_iff, Set.mem_union, Set.mem_singleton_iff]
        exact ⟨fun ⟨hg, hgcut⟩ ↦ hg.elim (fun h ↦ hinter.subset ⟨h, hgcut⟩)
          fun h ↦ (hq_disj g h hgcut).elim,
          fun h ↦ by subst h; exact ⟨Or.inl hf₀_mem, (succEdge G r X P γ e.2 heα).2⟩⟩

private lemma fillInv_limit_stable {V : Type u} {E : Type v} {G : DirectedMultigraph V E}
    {r : V} {X : Ordinal.{u} → Set V}
    {P : ∀ β, ∀ e : inCut G Set.univ (X β), ArrowWalk G.ArrowHom r (G.tgt e.1)}
    {α : Ordinal.{u}} (hα : Order.IsSuccLimit α) (ih : ∀ β < α, FillInv G r X P β)
    {e : inCut G Set.univ (fillLayer r X α)} {δ : Ordinal.{u}}
    (hβδ : limIdx G r X α e.1 ≤ δ) (hδα : δ < α) :
    ∃ heδ : e.1 ∈ inCut G Set.univ (fillLayer r X δ),
      recFillPath G r X P δ ⟨e.1, heδ⟩ = recFillPath G r X P α e := by
  have hmem := limIdx_mem hα e.2
  have heδ : e.1 ∈ inCut G Set.univ (fillLayer r X δ) :=
    ⟨Set.mem_univ _, fun hs ↦ hmem.2.2.1 (fillLayer_mono r X hβδ hs),
      fillLayer_mono r X hδα.le e.2.2.2⟩
  refine ⟨heδ, ?_⟩
  rw [recFillPath_limit G r X P hα e, recFillLim]
  rcases hβδ.lt_or_eq with hlt | rfl
  · obtain ⟨⟨fval, hfcut⟩, hf, hinter, hinit⟩ :=
      (ih δ hδα).2.2.2 (limIdx G r X α e.1) hlt ⟨e.1, heδ⟩
    have he_mem := (ih δ hδα).2.2.1 ⟨e.1, heδ⟩
    have hfeq : fval = e.1 := (Set.mem_singleton_iff.mp (hinter.subset ⟨he_mem, hmem.2⟩)).symm
    subst hfeq
    exact (initialSegment_self_of_tgt_eq
      (isSetPath_iff.mp ((ih δ hδα).1 _)).2.2.1 he_mem).symm.trans hinit
  · rfl

private lemma fillInv_limit {V : Type u} {E : Type v} {G : DirectedMultigraph V E}
    {r : V} {X : Ordinal.{u} → Set V}
    {P : ∀ β, ∀ e : inCut G Set.univ (X β), ArrowWalk G.ArrowHom r (G.tgt e.1)}
    {α : Ordinal.{u}} (hα : Order.IsSuccLimit α) (ih : ∀ β < α, FillInv G r X P β) :
    FillInv G r X P α := by
  refine ⟨fun e ↦ ?_, fun e₁ e₂ hne ↦ ?_, fun e ↦ ?_, fun γ hγ e ↦ ?_⟩
  · have hmem := limIdx_mem hα e.2
    rw [recFillPath_limit G r X P hα e, recFillLim]
    have hQ := (isSetPath_root_iff (root_notMem_fillLayer r X (limIdx G r X α e.1))
      hmem.2.2.2 _).mp ((ih _ hmem.1).1 ⟨e.1, hmem.2⟩)
    exact (isSetPath_root_iff (root_notMem_fillLayer r X α) e.2.2.2 _).mpr
      ⟨hQ.1, fun v hv hvt hvα ↦ hQ.2 v hv hvt (fillLayer_mono r X hmem.1.le hvα)⟩
  · dsimp only
    let γ := max (limIdx G r X α e₁.1) (limIdx G r X α e₂.1)
    have hγα : γ < α := max_lt (limIdx_mem hα e₁.2).1 (limIdx_mem hα e₂.2).1
    obtain ⟨he₁γ, hq₁⟩ := fillInv_limit_stable hα ih (le_max_left _ _) hγα
    obtain ⟨he₂γ, hq₂⟩ := fillInv_limit_stable hα ih (le_max_right _ _) hγα
    rw [← hq₁, ← hq₂]
    exact @(ih γ hγα).2.1 ⟨e₁.1, he₁γ⟩ ⟨e₂.1, he₂γ⟩ fun h ↦
      hne (Subtype.ext (congrArg (fun a : inCut G Set.univ (fillLayer r X γ) ↦ a.1) h))
  · rw [recFillPath_limit G r X P hα e, recFillLim]
    exact (ih _ (limIdx_mem hα e.2).1).2.2.1 _
  · by_cases hγβ : γ < limIdx G r X α e.1
    · rw [recFillPath_limit G r X P hα e, recFillLim]
      exact (ih _ (limIdx_mem hα e.2).1).2.2.2 γ hγβ _
    · obtain ⟨heγ, hqγ⟩ := fillInv_limit_stable hα ih (not_lt.mp hγβ) hγ
      have hQ_sp := (ih γ hγ).1 ⟨e.1, heγ⟩; have hQp := (isSetPath_iff.mp hQ_sp).2.2.1
      have he_mem := (ih γ hγ).2.2.1 ⟨e.1, heγ⟩
      have hinter := ((isSetPath_root_iff_inter_inCut (root_notMem_fillLayer r X γ)
        heγ.2.2 _).mp hQ_sp).2
      have hlast := lastEdge_eq_of_tgt_eq hQp he_mem fun h : r = G.tgt e.1 ↦ by
        have hm := heγ.2.2; rw [← h] at hm; exact root_notMem_fillLayer r X γ hm
      rw [hlast] at hinter
      have he_α : e.1 ∈ edgeSet (recFillPath G r X P α e) := hqγ ▸ he_mem
      refine ⟨⟨e.1, heγ⟩, he_α, hqγ ▸ hinter, ?_⟩
      exact eq_of_isPath_edgeSet_subset hQp
        (isPath_initialSegment (hqγ ▸ hQp) e.1 he_α) hQp
        ((initialSegment_edgeSet_subset _ e.1 he_α).trans (by rw [← hqγ])) Set.Subset.rfl

/-- The intersection of any nonempty family of `r`-fillable vertex sets in `G` is `r`-fillable. -/
theorem isFillable_sInter {V : Type u} {E : Type v} (G : DirectedMultigraph V E) (r : V)
    {ℱ : Set (Set V)} (hℱ : ℱ.Nonempty) (h : ∀ X ∈ ℱ, IsFillable G r X) :
    IsFillable G r (⋂₀ ℱ) := by
  classical
  let κ : Ordinal.{u} := Ordinal.type (WellOrderingRel : ↥ℱ → ↥ℱ → Prop)
  let X : Ordinal.{u} → Set V :=
    fun β ↦ if hβ : β < κ then (Ordinal.enum WellOrderingRel ⟨β, hβ⟩).1 else {r}ᶜ
  have hX_mem : ∀ β (hβ : β < κ), X β ∈ ℱ := fun β hβ ↦ by
    dsimp only [X]; simp only [hβ, ↓reduceDIte]; exact (Ordinal.enum WellOrderingRel ⟨β, hβ⟩).2
  have hX_fill : ∀ β, IsFillable G r (X β) := fun β ↦ by
    by_cases hβ : β < κ
    · exact h _ (hX_mem β hβ)
    · dsimp only [X]; simp only [hβ, ↓reduceDIte]; exact isFillable_compl_singleton_root G r
  choose P hP_sp hP_disj hP_mem using fun β ↦ (isFillable_iff.mp (hX_fill β)).2
  have hlayer_eq : fillLayer r X κ = ⋂₀ ℱ := by
    ext x; simp only [mem_fillLayer, Set.mem_sInter]
    constructor
    · rintro ⟨_, hx⟩ S hS
      have hβ : Ordinal.typein (WellOrderingRel : ↥ℱ → ↥ℱ → Prop) ⟨S, hS⟩ < κ :=
        Ordinal.typein_lt_type _ _
      have hXβ : X (Ordinal.typein (WellOrderingRel : ↥ℱ → ↥ℱ → Prop) ⟨S, hS⟩) = S := by
        dsimp only [X]; simp only [hβ, ↓reduceDIte]
        exact congrArg Subtype.val (Ordinal.enum_typein WellOrderingRel ⟨S, hS⟩)
      exact hXβ ▸ hx _ hβ
    · intro hx; obtain ⟨S₀, hS₀⟩ := hℱ
      exact ⟨fun hrx ↦ (h S₀ hS₀).root_notMem (hrx ▸ hx S₀ hS₀), fun β hβ ↦ hx _ (hX_mem β hβ)⟩
  have hinv : FillInv G r X P κ := Ordinal.limitRecOn κ (fillInv_zero G r X P)
    (fun _ ih ↦ fillInv_add_one (fun β ↦ (hX_fill β).root_notMem) hP_sp hP_disj hP_mem ih)
    (fun _ hα ih ↦ fillInv_limit hα ih)
  rw [← hlayer_eq]
  exact ⟨root_notMem_fillLayer r X κ, recFillPath G r X P κ, hinv.1, hinv.2.1, hinv.2.2.1⟩

end FillableIntersection

/-! ### 2. Indexed Intersection and Fillable Closure -/

section FillableClosure

variable {V E : Type*}

/-- The intersection of any nonempty indexed family of `r`-fillable vertex sets in `G` is
`r`-fillable. -/
theorem isFillable_iInter (G : DirectedMultigraph V E) (r : V) {ι : Type*} [Nonempty ι]
    {X : ι → Set V} (h : ∀ i, IsFillable G r (X i)) : IsFillable G r (⋂ i, X i) := by
  rw [← Set.sInter_range]
  exact isFillable_sInter G r (Set.range_nonempty X) fun _ ⟨i, hi⟩ ↦ hi ▸ h i

/-- The **fillable closure** of a vertex set `X` in `G` with respect to root `r`, defined as the
intersection of all `r`-fillable supersets of `X`. -/
def fillableClosure (G : DirectedMultigraph V E) (r : V) (X : Set V) : Set V :=
  ⋂₀ {Y : Set V | X ⊆ Y ∧ IsFillable G r Y}

/-- Unfolding lemma expressing `fillableClosure G r X` as the intersection of all `r`-fillable
supersets of `X`. -/
theorem fillableClosure_def (G : DirectedMultigraph V E) (r : V) (X : Set V) :
    fillableClosure G r X = ⋂₀ {Y : Set V | X ⊆ Y ∧ IsFillable G r Y} := rfl

/-- Every vertex set `X` is contained in `fillableClosure G r X`. -/
theorem subset_fillableClosure (G : DirectedMultigraph V E) (r : V) (X : Set V) :
    X ⊆ fillableClosure G r X := fun _ hx _ hY ↦ hY.1 hx

/-- Any `r`-fillable superset `Y` of `X` contains `fillableClosure G r X`. -/
theorem fillableClosure_minimal (G : DirectedMultigraph V E) {r : V} {X Y : Set V}
    (hXY : X ⊆ Y) (hY : IsFillable G r Y) : fillableClosure G r X ⊆ Y :=
  Set.sInter_subset_of_mem ⟨hXY, hY⟩

/-- For every vertex set `X` avoiding `r`, `fillableClosure G r X` is `r`-fillable. -/
theorem isFillable_fillableClosure (G : DirectedMultigraph V E) {r : V} {X : Set V}
    (hrX : r ∉ X) : IsFillable G r (fillableClosure G r X) :=
  isFillable_sInter G r
    ⟨{r}ᶜ, fun _ hx hxr ↦ hrX (hxr ▸ hx), isFillable_compl_singleton_root G r⟩
    fun _ hY ↦ hY.2

/-- For every vertex set `X` avoiding `r`, `fillableClosure G r X` is the `⊆`-smallest
`r`-fillable superset of `X`. -/
theorem isLeast_fillableClosure (G : DirectedMultigraph V E) {r : V} {X : Set V}
    (hrX : r ∉ X) :
    IsLeast {Y : Set V | X ⊆ Y ∧ IsFillable G r Y} (fillableClosure G r X) :=
  ⟨⟨subset_fillableClosure G r X, isFillable_fillableClosure G hrX⟩,
    fun _ hY ↦ fillableClosure_minimal G hY.1 hY.2⟩

/-- Every `r`-fillable vertex set `X` equals its own fillable closure. -/
theorem IsFillable.fillableClosure_eq_self {G : DirectedMultigraph V E} {r : V} {X : Set V}
    (hX : IsFillable G r X) : fillableClosure G r X = X :=
  Set.Subset.antisymm (fillableClosure_minimal G Set.Subset.rfl hX) (subset_fillableClosure G r X)

/-- Fillable closure is monotone with respect to set inclusion. -/
theorem fillableClosure_mono (G : DirectedMultigraph V E) (r : V) {X Y : Set V}
    (hXY : X ⊆ Y) : fillableClosure G r X ⊆ fillableClosure G r Y :=
  Set.sInter_subset_sInter fun _ hZ ↦ ⟨hXY.trans hZ.1, hZ.2⟩

end FillableClosure

end Papers.arxiv_2602_01184
