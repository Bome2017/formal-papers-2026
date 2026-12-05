module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Bhore, Jonathan Conroy, Arnold
   Filtser, "Dynamic Light Spanners in Doubling Metrics", arXiv:2603.23490,
   https://arxiv.org/abs/2603.23490. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_23490.MetricDefs
public import Papers.arxiv_2603_23490.TreeGeometry

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subdivided Spanning Tree and 1-Lipschitz Linear-Interpolation Distance Bridge

This module constructs the `δ₀`-subdivision `(SubVert T δ₀, subTree T δ₀, subWeight δ₀)` of a
finite metric tree `T` together with the extended graph `extGraph T δ₀ H_sub` and its 1-Lipschitz
linear-interpolation distance bridge `geoDist_le_extGraphDist`, used in `GreedySpannerLightness`.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2603_23490

section SubdividedTree

variable {V : Type*} [Fintype V] [MetricSpace V]

/-- First canonical endpoint of an edge of `T`. -/
private noncomputable def edgeEnd1 {T : SimpleGraph V} [DecidableRel T.Adj]
    (e : T.edgeFinset) : V :=
  e.1.out.1

/-- Second canonical endpoint of an edge of `T`. -/
private noncomputable def edgeEnd2 {T : SimpleGraph V} [DecidableRel T.Adj]
    (e : T.edgeFinset) : V :=
  e.1.out.2

omit [MetricSpace V] in
private theorem edgeEnd_mk {T : SimpleGraph V} [DecidableRel T.Adj] (e : T.edgeFinset) :
    s(edgeEnd1 e, edgeEnd2 e) = e.1 :=
  Quot.out_eq e.1

omit [MetricSpace V] in
private theorem edgeEnd_adj {T : SimpleGraph V} [DecidableRel T.Adj] (e : T.edgeFinset) :
    T.Adj (edgeEnd1 e) (edgeEnd2 e) := by
  have hmem : s(edgeEnd1 e, edgeEnd2 e) ∈ T.edgeSet := by
    rw [edgeEnd_mk]; exact SimpleGraph.mem_edgeFinset.mp e.2
  exact T.mem_edgeSet.mp hmem

omit [MetricSpace V] in
private theorem edgeEnd_ne {T : SimpleGraph V} [DecidableRel T.Adj] (e : T.edgeFinset) :
    edgeEnd1 e ≠ edgeEnd2 e :=
  (edgeEnd_adj e).ne

/-- Number of subdivision segments of edge `e` so that each segment has length at most `δ₀`. -/
noncomputable def subDiv {T : SimpleGraph V} [DecidableRel T.Adj] (δ₀ : ℝ)
    (e : T.edgeFinset) : ℕ :=
  max 1 ⌈distWeight e.1 / δ₀⌉₊

theorem one_le_subDiv {T : SimpleGraph V} [DecidableRel T.Adj] (δ₀ : ℝ)
    (e : T.edgeFinset) : 1 ≤ subDiv δ₀ e :=
  le_max_left _ _

theorem segLen_le_delta {T : SimpleGraph V} [DecidableRel T.Adj] {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (e : T.edgeFinset) : distWeight e.1 / (subDiv δ₀ e : ℝ) ≤ δ₀ := by
  have hm_pos : (0 : ℝ) < (subDiv δ₀ e : ℝ) := by
    have := one_le_subDiv δ₀ e; positivity
  rw [div_le_iff₀ hm_pos]
  have h1 : distWeight e.1 / δ₀ ≤ (⌈distWeight e.1 / δ₀⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : (⌈distWeight e.1 / δ₀⌉₊ : ℝ) ≤ (subDiv δ₀ e : ℝ) := by
    exact_mod_cast le_max_right 1 ⌈distWeight e.1 / δ₀⌉₊
  have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) hδ₀.le
  have h4 : δ₀ * (distWeight e.1 / δ₀) = distWeight e.1 := by field_simp
  linarith

/-- Vertex type of the subdivided tree: original vertices plus internal subdivision nodes. -/
abbrev SubVert (T : SimpleGraph V) [DecidableRel T.Adj] (δ₀ : ℝ) : Type _ :=
  V ⊕ (Σ e : T.edgeFinset, Fin (subDiv δ₀ e - 1))

/-- `j`-th vertex along the subdivided edge `e` (`0 ≤ j ≤ subDiv δ₀ e`). -/
private noncomputable def subPt {T : SimpleGraph V} [DecidableRel T.Adj] (δ₀ : ℝ)
    (e : T.edgeFinset) (j : ℕ) : SubVert T δ₀ :=
  if h0 : j = 0 then Sum.inl (edgeEnd1 e)
  else if hj : j < subDiv δ₀ e then Sum.inr ⟨e, ⟨j - 1, by omega⟩⟩
  else Sum.inl (edgeEnd2 e)

private theorem subPt_zero {T : SimpleGraph V} [DecidableRel T.Adj] (δ₀ : ℝ)
    (e : T.edgeFinset) : subPt δ₀ e 0 = Sum.inl (edgeEnd1 e) := by
  simp [subPt]

private theorem subPt_end {T : SimpleGraph V} [DecidableRel T.Adj] (δ₀ : ℝ)
    (e : T.edgeFinset) : subPt δ₀ e (subDiv δ₀ e) = Sum.inl (edgeEnd2 e) := by
  have h1 := one_le_subDiv δ₀ e
  simp [subPt, show subDiv δ₀ e ≠ 0 by omega]

private theorem subPt_inner {T : SimpleGraph V} [DecidableRel T.Adj] (δ₀ : ℝ)
    (e : T.edgeFinset) (k : Fin (subDiv δ₀ e - 1)) :
    subPt δ₀ e (k.1 + 1) = Sum.inr ⟨e, k⟩ := by
  have hk : k.1 + 1 < subDiv δ₀ e := by omega
  simp [subPt, hk]

private theorem subPt_ne_succ {T : SimpleGraph V} [DecidableRel T.Adj] (δ₀ : ℝ)
    (e : T.edgeFinset) {j : ℕ} (hj : j < subDiv δ₀ e) :
    subPt δ₀ e j ≠ subPt δ₀ e (j + 1) := by
  by_cases hj0 : j = 0
  · subst hj0
    rw [subPt_zero]
    by_cases h1 : 1 < subDiv δ₀ e
    · have hnext : subPt δ₀ e 1 = Sum.inr ⟨e, ⟨0, by omega⟩⟩ := subPt_inner δ₀ e ⟨0, by omega⟩
      rw [hnext]; intro h; cases h
    · have hm1 : subDiv δ₀ e = 1 := by omega
      have hnext : subPt δ₀ e 1 = Sum.inl (edgeEnd2 e) :=
        (congrArg (subPt δ₀ e) hm1.symm).trans (subPt_end δ₀ e)
      rw [hnext]; intro h; exact edgeEnd_ne e (Sum.inl.inj h)
  · have ha : subPt δ₀ e j = Sum.inr ⟨e, ⟨j - 1, by omega⟩⟩ := by
      have h1 : j = (j - 1) + 1 := by omega
      exact (congrArg (subPt δ₀ e) h1).trans (subPt_inner δ₀ e ⟨j - 1, by omega⟩)
    rw [ha]
    by_cases hlt : j + 1 < subDiv δ₀ e
    · have hb : subPt δ₀ e (j + 1) = Sum.inr ⟨e, ⟨j, by omega⟩⟩ :=
        subPt_inner δ₀ e ⟨j, by omega⟩
      rw [hb]; intro h
      have hfin := congrArg (fun p : (Σ e' : T.edgeFinset, Fin (subDiv δ₀ e' - 1)) ↦ p.2.1)
        (Sum.inr.inj h)
      dsimp at hfin; omega
    · have hm : j + 1 = subDiv δ₀ e := by omega
      have hb : subPt δ₀ e (j + 1) = Sum.inl (edgeEnd2 e) :=
        (congrArg (subPt δ₀ e) hm).trans (subPt_end δ₀ e)
      rw [hb]; intro h; cases h

/-- The `j`-th segment edge along subdivided edge `e`. -/
private noncomputable def segEdge {T : SimpleGraph V} [DecidableRel T.Adj] (δ₀ : ℝ)
    (p : Σ e : T.edgeFinset, Fin (subDiv δ₀ e)) : Sym2 (SubVert T δ₀) :=
  s(subPt δ₀ p.1 p.2.1, subPt δ₀ p.1 (p.2.1 + 1))

private theorem segEdge_injective {T : SimpleGraph V} [DecidableRel T.Adj] (δ₀ : ℝ) :
    Function.Injective (segEdge (T := T) δ₀) := by
  rintro ⟨e₁, j₁⟩ ⟨e₂, j₂⟩ heq
  unfold segEdge at heq
  dsimp only at heq
  have hcase : ∀ (e : T.edgeFinset) (j : Fin (subDiv δ₀ e)),
      (subDiv δ₀ e = 1 ∧ j.1 = 0 ∧ subPt δ₀ e j.1 = Sum.inl (edgeEnd1 e) ∧
        subPt δ₀ e (j.1 + 1) = Sum.inl (edgeEnd2 e)) ∨
      (∃ h2 : 2 ≤ subDiv δ₀ e, j.1 = 0 ∧ subPt δ₀ e j.1 = Sum.inl (edgeEnd1 e) ∧
        subPt δ₀ e (j.1 + 1) = Sum.inr ⟨e, ⟨0, by omega⟩⟩) ∨
      (∃ h2 : 2 ≤ subDiv δ₀ e, j.1 + 1 = subDiv δ₀ e ∧
        subPt δ₀ e j.1 = Sum.inr ⟨e, ⟨subDiv δ₀ e - 2, by omega⟩⟩ ∧
        subPt δ₀ e (j.1 + 1) = Sum.inl (edgeEnd2 e)) ∨
      (∃ (h2 : 2 ≤ subDiv δ₀ e) (ha : 0 < j.1) (hb : j.1 + 1 < subDiv δ₀ e),
        subPt δ₀ e j.1 = Sum.inr ⟨e, ⟨j.1 - 1, by omega⟩⟩ ∧
        subPt δ₀ e (j.1 + 1) = Sum.inr ⟨e, ⟨j.1, by omega⟩⟩) := by
    intro e j
    have hj_lt := j.2
    by_cases hm1 : subDiv δ₀ e = 1
    · left
      have hj0 : j.1 = 0 := by omega
      refine ⟨hm1, hj0, by rw [hj0, subPt_zero], ?_⟩
      have h1 : j.1 + 1 = subDiv δ₀ e := by omega
      exact (congrArg (subPt δ₀ e) h1).trans (subPt_end δ₀ e)
    · have hm2 : 2 ≤ subDiv δ₀ e := by have := one_le_subDiv δ₀ e; omega
      by_cases hj0 : j.1 = 0
      · right; left
        refine ⟨hm2, hj0, by rw [hj0, subPt_zero], ?_⟩
        have h1 : j.1 + 1 = 0 + 1 := by omega
        exact (congrArg (subPt δ₀ e) h1).trans (subPt_inner δ₀ e ⟨0, by omega⟩)
      · by_cases hje : j.1 + 1 = subDiv δ₀ e
        · right; right; left
          refine ⟨hm2, hje, ?_, (congrArg (subPt δ₀ e) hje).trans (subPt_end δ₀ e)⟩
          have h1 : j.1 = (subDiv δ₀ e - 2) + 1 := by omega
          exact (congrArg (subPt δ₀ e) h1).trans (subPt_inner δ₀ e ⟨subDiv δ₀ e - 2, by omega⟩)
        · right; right; right
          refine ⟨hm2, by omega, by omega, ?_, subPt_inner δ₀ e ⟨j.1, by omega⟩⟩
          have h1 : j.1 = (j.1 - 1) + 1 := by omega
          exact (congrArg (subPt δ₀ e) h1).trans (subPt_inner δ₀ e ⟨j.1 - 1, by omega⟩)
  rcases hcase e₁ j₁ with ⟨hm1, hj1, ha1, hb1⟩ | ⟨hm1, hj1, ha1, hb1⟩ |
      ⟨hm1, hj1, ha1, hb1⟩ | ⟨hm1, hj1a, hj1b, ha1, hb1⟩ <;>
  rcases hcase e₂ j₂ with ⟨hm2, hj2, ha2, hb2⟩ | ⟨hm2, hj2, ha2, hb2⟩ |
      ⟨hm2, hj2, ha2, hb2⟩ | ⟨hm2, hj2a, hj2b, ha2, hb2⟩ <;>
  rw [ha1, hb1, ha2, hb2, Sym2.eq_iff] at heq
  · have hs : s(edgeEnd1 e₁, edgeEnd2 e₁) = s(edgeEnd1 e₂, edgeEnd2 e₂) := by
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [Sum.inl.inj h1, Sum.inl.inj h2]
      · rw [Sum.inl.inj h1, Sum.inl.inj h2, Sym2.eq_swap]
    have he : e₁ = e₂ := Subtype.ext (by rw [← edgeEnd_mk e₁, ← edgeEnd_mk e₂, hs])
    subst he; congr; exact Fin.ext (hj1.trans hj2.symm)
  · rcases heq with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
  · rcases heq with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h
  · rcases heq with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  · rcases heq with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  · rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
    · have he : e₁ = e₂ := congrArg Sigma.fst (Sum.inr.inj h2)
      subst he; congr; exact Fin.ext (hj1.trans hj2.symm)
    · cases h1
  · rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · cases h1
    · have he : e₁ = e₂ := congrArg Sigma.fst (Sum.inr.inj h2)
      subst he
      exact (edgeEnd_ne e₁ (Sum.inl.inj h1)).elim
  · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
  · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
  · rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · cases h1
    · have he : e₁ = e₂ := congrArg Sigma.fst (Sum.inr.inj h1)
      subst he
      exact (edgeEnd_ne e₁ (Sum.inl.inj h2).symm).elim
  · rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
    · have he : e₁ = e₂ := congrArg Sigma.fst (Sum.inr.inj h1)
      subst he; congr; exact Fin.ext (by omega)
    · cases h2
  · rcases heq with ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
  · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
  · rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
    · cases h1
    · cases h2
  · rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
    · cases h2
    · cases h1
  · rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have he : e₁ = e₂ := congrArg Sigma.fst (Sum.inr.inj h1)
      subst he
      have hf := congrArg (fun p : (Σ e' : T.edgeFinset, Fin (subDiv δ₀ e' - 1)) ↦ p.2.1)
        (Sum.inr.inj h2)
      dsimp at hf; congr; exact Fin.ext hf
    · have he : e₁ = e₂ := congrArg Sigma.fst (Sum.inr.inj h1)
      subst he
      have hf1 := congrArg (fun p : (Σ e' : T.edgeFinset, Fin (subDiv δ₀ e' - 1)) ↦ p.2.1)
        (Sum.inr.inj h1)
      have hf2 := congrArg (fun p : (Σ e' : T.edgeFinset, Fin (subDiv δ₀ e' - 1)) ↦ p.2.1)
        (Sum.inr.inj h2)
      dsimp at hf1 hf2; omega

/-- Subdivided tree graph on `SubVert T δ₀`. -/
noncomputable def subTree (T : SimpleGraph V) [DecidableRel T.Adj] (δ₀ : ℝ) :
    SimpleGraph (SubVert T δ₀) where
  Adj x y := ∃ (e : T.edgeFinset) (j : Fin (subDiv δ₀ e)),
    (x = subPt δ₀ e j.1 ∧ y = subPt δ₀ e (j.1 + 1)) ∨
    (y = subPt δ₀ e j.1 ∧ x = subPt δ₀ e (j.1 + 1))
  symm := ⟨fun _ _ ⟨e, j, h⟩ ↦ ⟨e, j, h.symm⟩⟩
  loopless := ⟨fun _ ⟨e, j, h⟩ ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact subPt_ne_succ δ₀ e j.2 (h1.symm.trans h2)
    · exact subPt_ne_succ δ₀ e j.2 (h1.symm.trans h2)⟩

private theorem subTree_mem_edgeSet_iff {T : SimpleGraph V} [DecidableRel T.Adj] (δ₀ : ℝ)
    (f : Sym2 (SubVert T δ₀)) :
    f ∈ (subTree T δ₀).edgeSet ↔ ∃ p, segEdge (T := T) δ₀ p = f := by
  induction f using Sym2.ind with
  | _ x y =>
    rw [SimpleGraph.mem_edgeSet]
    constructor
    · rintro ⟨e, j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨⟨e, j⟩, rfl⟩
      · exact ⟨⟨e, j⟩, Sym2.eq_swap⟩
    · rintro ⟨⟨e, j⟩, heq⟩
      rw [segEdge, Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨e, j, Or.inl ⟨h1.symm, h2.symm⟩⟩
      · exact ⟨e, j, Or.inr ⟨h1.symm, h2.symm⟩⟩

theorem subTree_isTree {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    (δ₀ : ℝ) : (subTree T δ₀).IsTree := by
  classical
  have hseg_reach : ∀ (e : T.edgeFinset) (k : ℕ), k ≤ subDiv δ₀ e →
      (subTree T δ₀).Reachable (Sum.inl (edgeEnd1 e)) (subPt δ₀ e k) := by
    intro e k
    induction k with
    | zero => intro _; rw [subPt_zero]
    | succ k ih =>
      intro hk
      have hadj : (subTree T δ₀).Adj (subPt δ₀ e k) (subPt δ₀ e (k + 1)) :=
        ⟨e, ⟨k, by omega⟩, Or.inl ⟨rfl, rfl⟩⟩
      exact (ih (by omega)).trans hadj.reachable
  have hinl_reach : ∀ u v : V, (subTree T δ₀).Reachable (Sum.inl u) (Sum.inl v) := by
    intro u v
    obtain ⟨p⟩ := hT.connected u v
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b _ hadj _ ih =>
      let e : T.edgeFinset := ⟨s(a, b), SimpleGraph.mem_edgeFinset.mpr (T.mem_edgeSet.mpr hadj)⟩
      have hends : (edgeEnd1 e = a ∧ edgeEnd2 e = b) ∨ (edgeEnd1 e = b ∧ edgeEnd2 e = a) :=
        Sym2.eq_iff.mp (edgeEnd_mk e)
      have hab : (subTree T δ₀).Reachable (Sum.inl a) (Sum.inl b) := by
        have h12 := hseg_reach e (subDiv δ₀ e) le_rfl
        rw [subPt_end] at h12
        rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rwa [h1, h2] at h12
        · rw [h1, h2] at h12; exact h12.symm
      exact hab.trans ih
  have hconn : (subTree T δ₀).Connected := by
    have : Nonempty V := hT.connected.nonempty
    refine SimpleGraph.Connected.mk fun x y ↦ ?_
    have hto_inl : ∀ z : SubVert T δ₀, ∃ v : V, (subTree T δ₀).Reachable (Sum.inl v) z := by
      rintro (v | ⟨e, k⟩)
      · exact ⟨v, SimpleGraph.Reachable.refl _⟩
      · refine ⟨edgeEnd1 e, ?_⟩
        rw [← subPt_inner δ₀ e k]
        exact hseg_reach e (k.1 + 1) (by omega)
    obtain ⟨u, hu⟩ := hto_inl x
    obtain ⟨v, hv⟩ := hto_inl y
    exact hu.symm.trans ((hinl_reach u v).trans hv)
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  have hedge_fin : (subTree T δ₀).edgeFinset =
      Finset.univ.image (segEdge (T := T) δ₀) := by
    ext f
    rw [SimpleGraph.mem_edgeFinset, subTree_mem_edgeSet_iff, Finset.mem_image]
    simp
  have hcard_e : Nat.card (subTree T δ₀).edgeSet = ∑ e : T.edgeFinset, subDiv δ₀ e := by
    have h1 : Nat.card (subTree T δ₀).edgeSet = (subTree T δ₀).edgeFinset.card := by
      rw [← SimpleGraph.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    rw [h1, hedge_fin, Finset.card_image_of_injective _ (segEdge_injective δ₀),
      Finset.card_univ, Fintype.card_sigma]
    simp
  have hcard_v : Nat.card (SubVert T δ₀) =
      Fintype.card V + ∑ e : T.edgeFinset, (subDiv δ₀ e - 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sigma]
    simp
  have hT_card := hT.card_edgeFinset
  have hsum_split : (∑ e : T.edgeFinset, subDiv δ₀ e) =
      (∑ e : T.edgeFinset, (subDiv δ₀ e - 1)) + T.edgeFinset.card := by
    have h1 : ∑ e : T.edgeFinset, subDiv δ₀ e =
        ∑ e : T.edgeFinset, ((subDiv δ₀ e - 1) + 1) :=
      Finset.sum_congr rfl fun e _ ↦ by have := one_le_subDiv δ₀ e; omega
    rw [h1, Finset.sum_add_distrib]
    simp
  omega

/-- Edge weights on the subdivided tree: `distWeight e / subDiv δ₀ e` on each segment of `e`. -/
noncomputable def subWeight {T : SimpleGraph V} [DecidableRel T.Adj] (δ₀ : ℝ)
    (f : Sym2 (SubVert T δ₀)) : ℝ := by
  classical
  exact if h : ∃ p, segEdge (T := T) δ₀ p = f then
    distWeight h.choose.1.1 / (subDiv δ₀ h.choose.1 : ℝ)
  else 0

private theorem subWeight_segEdge {T : SimpleGraph V} [DecidableRel T.Adj] (δ₀ : ℝ)
    (p : Σ e : T.edgeFinset, Fin (subDiv δ₀ e)) :
    subWeight (T := T) δ₀ (segEdge (T := T) δ₀ p) = distWeight p.1.1 / (subDiv δ₀ p.1 : ℝ) := by
  classical
  have hex : ∃ q, segEdge (T := T) δ₀ q = segEdge (T := T) δ₀ p := ⟨p, rfl⟩
  rw [subWeight, dite_eq_left_of_eq_true (eq_true hex)]
  have hq : hex.choose = p := segEdge_injective δ₀ hex.choose_spec
  rw [hq]

theorem subWeight_nonneg {T : SimpleGraph V} [DecidableRel T.Adj] (δ₀ : ℝ)
    (f : Sym2 (SubVert T δ₀)) : 0 ≤ subWeight (T := T) δ₀ f := by
  classical
  unfold subWeight
  split_ifs with h
  · exact div_nonneg (distWeight_nonneg _) (Nat.cast_nonneg _)
  · exact le_rfl

theorem subWeight_le_delta {T : SimpleGraph V} [DecidableRel T.Adj] {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (f : Sym2 (SubVert T δ₀)) : subWeight (T := T) δ₀ f ≤ δ₀ := by
  classical
  unfold subWeight
  split_ifs with h
  · exact segLen_le_delta hδ₀ h.choose.1
  · exact hδ₀.le

theorem treeWeight_subTree_eq {T : SimpleGraph V} [DecidableRel T.Adj] (δ₀ : ℝ) :
    treeWeight (subTree T δ₀) (fun _ ↦ 0) (subWeight (T := T) δ₀) Finset.univ =
      SimpleGraph.edgeWeightSum T distWeight := by
  classical
  rw [treeWeight_eq_sum, Finset.sum_const_zero, zero_add, subEdges_univ]
  have hedge_fin : (subTree T δ₀).edgeFinset = Finset.univ.image (segEdge (T := T) δ₀) := by
    ext f
    rw [SimpleGraph.mem_edgeFinset, subTree_mem_edgeSet_iff, Finset.mem_image]
    simp
  rw [hedge_fin, Finset.sum_image (fun a _ b _ h ↦ segEdge_injective δ₀ h)]
  have hsum1 : ∑ p : (Σ e : T.edgeFinset, Fin (subDiv δ₀ e)),
      subWeight (T := T) δ₀ (segEdge (T := T) δ₀ p) =
      ∑ e : T.edgeFinset, ∑ _j : Fin (subDiv δ₀ e), distWeight e.1 / (subDiv δ₀ e : ℝ) := by
    rw [Fintype.sum_sigma (f := fun p : (Σ e : T.edgeFinset, Fin (subDiv δ₀ e)) ↦
      subWeight (T := T) δ₀ (segEdge (T := T) δ₀ p))]
    refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    exact subWeight_segEdge δ₀ ⟨e, j⟩
  rw [hsum1, SimpleGraph.edgeWeightSum_eq_sum_edgeFinset,
    ← Finset.sum_coe_sort (s := T.edgeFinset) (f := distWeight)]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm_ne : (subDiv δ₀ e : ℝ) ≠ 0 := by
    have := one_le_subDiv δ₀ e; positivity
  field_simp

/-! ### Extended Graph and 1-Lipschitz Linear-Interpolation Distance Bridge -/

/-- Extended graph `T' ⊔ H_sub` on `SubVert T δ₀`. -/
noncomputable def extGraph (T : SimpleGraph V) [DecidableRel T.Adj] (δ₀ : ℝ)
    (H_sub : SimpleGraph V) : SimpleGraph (SubVert T δ₀) :=
  subTree T δ₀ ⊔ H_sub.map Function.Embedding.inl

theorem subTree_le_extGraph {T : SimpleGraph V} [DecidableRel T.Adj] (δ₀ : ℝ)
    (H_sub : SimpleGraph V) : subTree T δ₀ ≤ extGraph T δ₀ H_sub :=
  le_sup_left

theorem extGraph_mono {T : SimpleGraph V} [DecidableRel T.Adj] (δ₀ : ℝ)
    {H₁ H₂ : SimpleGraph V} (h : H₁ ≤ H₂) : extGraph T δ₀ H₁ ≤ extGraph T δ₀ H₂ := by
  refine sup_le_sup_left ?_ _
  rintro x y ⟨hne, a, b, hab, rfl, rfl⟩
  exact ⟨hne, a, b, h hab, rfl, rfl⟩

theorem extGraph_adj_inl {T : SimpleGraph V} [DecidableRel T.Adj] (δ₀ : ℝ)
    {H_sub : SimpleGraph V} {u v : V} (h : H_sub.Adj u v) :
    (extGraph T δ₀ H_sub).Adj (Sum.inl u) (Sum.inl v) :=
  (SimpleGraph.sup_adj _ _ _ _).mpr
    (Or.inr ⟨fun heq ↦ h.ne (Sum.inl.inj heq), u, v, h, rfl, rfl⟩)

/-- Weight function on `extGraph`: `dist u v` between original vertices, `subWeight` otherwise. -/
noncomputable def extWeight {T : SimpleGraph V} [DecidableRel T.Adj] (δ₀ : ℝ) :
    Sym2 (SubVert T δ₀) → ℝ :=
  Sym2.lift
    ⟨fun x y ↦ match x, y with
      | Sum.inl u, Sum.inl v => dist u v
      | _, _ => subWeight (T := T) δ₀ s(x, y),
     fun x y ↦ by
      cases x <;> cases y <;> simp [dist_comm, Sym2.eq_swap]⟩

theorem extWeight_inl_inl {T : SimpleGraph V} [DecidableRel T.Adj] (δ₀ : ℝ) (u v : V) :
    extWeight (T := T) δ₀ s(Sum.inl u, Sum.inl v) = dist u v := by
  rfl

private theorem extWeight_inr_left {T : SimpleGraph V} [DecidableRel T.Adj] (δ₀ : ℝ)
    (a : Σ e : T.edgeFinset, Fin (subDiv δ₀ e - 1)) (y : SubVert T δ₀) :
    extWeight (T := T) δ₀ s(Sum.inr a, y) = subWeight (T := T) δ₀ s(Sum.inr a, y) := by
  cases y <;> rfl

private theorem extWeight_inr_right {T : SimpleGraph V} [DecidableRel T.Adj] (δ₀ : ℝ)
    (x : SubVert T δ₀) (b : Σ e : T.edgeFinset, Fin (subDiv δ₀ e - 1)) :
    extWeight (T := T) δ₀ s(x, Sum.inr b) = subWeight (T := T) δ₀ s(x, Sum.inr b) := by
  cases x <;> rfl

theorem extWeight_nonneg {T : SimpleGraph V} [DecidableRel T.Adj] (δ₀ : ℝ)
    (f : Sym2 (SubVert T δ₀)) : 0 ≤ extWeight (T := T) δ₀ f := by
  induction f using Sym2.ind with
  | _ x y =>
    cases x <;> cases y
    · exact dist_nonneg
    · exact subWeight_nonneg δ₀ _
    · exact subWeight_nonneg δ₀ _
    · exact subWeight_nonneg δ₀ _

theorem extWeight_eq_subWeight_on_subTree {T : SimpleGraph V} [DecidableRel T.Adj]
    (δ₀ : ℝ) {f : Sym2 (SubVert T δ₀)} (hf : f ∈ (subTree T δ₀).edgeSet) :
    extWeight (T := T) δ₀ f = subWeight (T := T) δ₀ f := by
  obtain ⟨⟨e, j⟩, rfl⟩ := (subTree_mem_edgeSet_iff δ₀ f).mp hf
  have hj_lt := j.2
  rw [subWeight_segEdge]
  by_cases hm1 : subDiv δ₀ e = 1
  · have hj0 : j.1 = 0 := by omega
    have ha : subPt δ₀ e j.1 = Sum.inl (edgeEnd1 e) := by rw [hj0, subPt_zero]
    have hb : subPt δ₀ e (j.1 + 1) = Sum.inl (edgeEnd2 e) :=
      (congrArg (subPt δ₀ e) (by omega : j.1 + 1 = subDiv δ₀ e)).trans (subPt_end δ₀ e)
    rw [segEdge, ha, hb, extWeight_inl_inl, hm1, Nat.cast_one, div_one, ← edgeEnd_mk e,
      distWeight_mk]
  · have hm2 : 2 ≤ subDiv δ₀ e := by have := one_le_subDiv δ₀ e; omega
    by_cases hj0 : j.1 = 0
    · have ha : subPt δ₀ e j.1 = Sum.inl (edgeEnd1 e) := by rw [hj0, subPt_zero]
      have hb : subPt δ₀ e (j.1 + 1) = Sum.inr ⟨e, ⟨0, by omega⟩⟩ :=
        (congrArg (subPt δ₀ e) (by omega : j.1 + 1 = 0 + 1)).trans (subPt_inner δ₀ e ⟨0, by omega⟩)
      have hseg : s(Sum.inl (edgeEnd1 e), Sum.inr ⟨e, ⟨0, by omega⟩⟩) =
          segEdge (T := T) δ₀ ⟨e, j⟩ := by rw [segEdge, ha, hb]
      rw [segEdge, ha, hb, extWeight_inr_right, hseg, subWeight_segEdge]
    · have ha : subPt δ₀ e j.1 = Sum.inr ⟨e, ⟨j.1 - 1, by omega⟩⟩ :=
        (congrArg (subPt δ₀ e) (by omega : j.1 = (j.1 - 1) + 1)).trans
          (subPt_inner δ₀ e ⟨j.1 - 1, by omega⟩)
      have hseg : s(Sum.inr ⟨e, ⟨j.1 - 1, by omega⟩⟩, subPt δ₀ e (j.1 + 1)) =
          segEdge (T := T) δ₀ ⟨e, j⟩ := by rw [segEdge, ha]
      rw [segEdge, ha, extWeight_inr_left, hseg, subWeight_segEdge]

/-- **1-Lipschitz Linear-Interpolation Distance Bridge**: for any tree `T` and graph `H_sub` on
`V`, shortest-path distances between original vertices in `extGraph T δ₀ H_sub` are at least
`geoDist (T ⊔ H_sub)`. -/
theorem geoDist_le_extGraphDist {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    (δ₀ : ℝ) (H_sub : SimpleGraph V) (u₀ v₀ : V) :
    geoDist (T ⊔ H_sub) u₀ v₀ ≤
      graphDist (extGraph T δ₀ H_sub) (fun e ↦ ENNReal.ofReal (extWeight (T := T) δ₀ e))
        (Sum.inl u₀) (Sum.inl v₀) := by
  have hfin : ∀ v : V, geoDist (T ⊔ H_sub) u₀ v ≠ ⊤ := fun v ↦ by
    have hlt := (graphDist_lt_top_iff_reachable (G := T ⊔ H_sub)
      (w := fun e ↦ ENNReal.ofReal (distWeight e)) (fun _ _ ↦ ENNReal.ofReal_ne_top)).mpr
      ((hT.connected u₀ v).mono le_sup_left)
    exact hlt.ne
  let φ : SubVert T δ₀ → ℝ := fun x ↦ match x with
    | Sum.inl v => (geoDist (T ⊔ H_sub) u₀ v).toReal
    | Sum.inr ⟨e, k⟩ =>
      let t : ℝ := ((k.1 + 1 : ℕ) : ℝ) / (subDiv δ₀ e : ℝ)
      (1 - t) * (geoDist (T ⊔ H_sub) u₀ (edgeEnd1 e)).toReal +
        t * (geoDist (T ⊔ H_sub) u₀ (edgeEnd2 e)).toReal
  have hφ_subPt : ∀ (e : T.edgeFinset) (j : ℕ), j ≤ subDiv δ₀ e →
      φ (subPt δ₀ e j) =
        (1 - (j : ℝ) / (subDiv δ₀ e : ℝ)) * (geoDist (T ⊔ H_sub) u₀ (edgeEnd1 e)).toReal +
          ((j : ℝ) / (subDiv δ₀ e : ℝ)) * (geoDist (T ⊔ H_sub) u₀ (edgeEnd2 e)).toReal := by
    intro e j hj
    have hm_ne : (subDiv δ₀ e : ℝ) ≠ 0 := by have := one_le_subDiv δ₀ e; positivity
    by_cases hj0 : j = 0
    · subst hj0; simp [φ, subPt_zero]
    · by_cases hlt : j < subDiv δ₀ e
      · have h1 : j = (j - 1) + 1 := by omega
        have hpt := (congrArg (subPt δ₀ e) h1).trans (subPt_inner δ₀ e ⟨j - 1, by omega⟩)
        rw [hpt]
        dsimp [φ]
        have hcast : ((j - 1 + 1 : ℕ) : ℝ) = (j : ℝ) := by exact_mod_cast h1.symm
        rw [hcast]
      · have hjeq : j = subDiv δ₀ e := by omega
        subst hjeq
        rw [subPt_end]
        dsimp [φ]
        rw [div_self hm_ne]
        ring
  have hgeo_lip : ∀ a b : V, (T ⊔ H_sub).Adj a b →
      |(geoDist (T ⊔ H_sub) u₀ b).toReal - (geoDist (T ⊔ H_sub) u₀ a).toReal| ≤ dist a b := by
    intro a b hadj
    have hstep : ∀ x y : V, (T ⊔ H_sub).Adj x y →
        (geoDist (T ⊔ H_sub) u₀ y).toReal - (geoDist (T ⊔ H_sub) u₀ x).toReal ≤ dist x y := by
      intro x y hxy
      have htri : geoDist (T ⊔ H_sub) u₀ y ≤
          geoDist (T ⊔ H_sub) u₀ x + ENNReal.ofReal (dist x y) :=
        (graphDist_triangle _ _ u₀ x y).trans (add_le_add le_rfl (geoDist_adj_le hxy))
      have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin x, ENNReal.ofReal_ne_top⟩) htri
      rw [ENNReal.toReal_add (hfin x) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal dist_nonneg] at htr
      linarith
    exact abs_sub_le_iff.mpr ⟨hstep a b hadj, by rw [dist_comm]; exact hstep b a hadj.symm⟩
  have hφ_lip : ∀ {x y : SubVert T δ₀}, (extGraph T δ₀ H_sub).Adj x y →
      φ y - φ x ≤ extWeight (T := T) δ₀ s(x, y) := by
    intro x y hadj
    rcases (SimpleGraph.sup_adj _ _ x y).mp hadj with hsub | hH
    · rw [extWeight_eq_subWeight_on_subTree δ₀ ((subTree T δ₀).mem_edgeSet.mpr hsub)]
      obtain ⟨e, j, h⟩ := hsub
      have hdiff : |φ (subPt δ₀ e (j.1 + 1)) - φ (subPt δ₀ e j.1)| ≤
          distWeight e.1 / (subDiv δ₀ e : ℝ) := by
        rw [hφ_subPt e (j.1 + 1) (by omega), hφ_subPt e j.1 (by omega)]
        have hm_pos : (0 : ℝ) < (subDiv δ₀ e : ℝ) := by have := one_le_subDiv δ₀ e; positivity
        have hlin : ((1 - ((j.1 + 1 : ℕ) : ℝ) / (subDiv δ₀ e : ℝ)) *
              (geoDist (T ⊔ H_sub) u₀ (edgeEnd1 e)).toReal +
            (((j.1 + 1 : ℕ) : ℝ) / (subDiv δ₀ e : ℝ)) *
              (geoDist (T ⊔ H_sub) u₀ (edgeEnd2 e)).toReal) -
            ((1 - (j.1 : ℝ) / (subDiv δ₀ e : ℝ)) *
              (geoDist (T ⊔ H_sub) u₀ (edgeEnd1 e)).toReal +
            ((j.1 : ℝ) / (subDiv δ₀ e : ℝ)) *
              (geoDist (T ⊔ H_sub) u₀ (edgeEnd2 e)).toReal) =
            ((geoDist (T ⊔ H_sub) u₀ (edgeEnd2 e)).toReal -
              (geoDist (T ⊔ H_sub) u₀ (edgeEnd1 e)).toReal) / (subDiv δ₀ e : ℝ) := by
          push_cast; field_simp; ring
        rw [hlin, abs_div, abs_of_pos hm_pos]
        have hlip := hgeo_lip (edgeEnd1 e) (edgeEnd2 e) (Or.inl (edgeEnd_adj e))
        rw [← edgeEnd_mk e, distWeight_mk]
        exact div_le_div_of_nonneg_right hlip hm_pos.le
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hsw := subWeight_segEdge (T := T) δ₀ ⟨e, j⟩
        rw [segEdge] at hsw; rw [hsw]
        exact (le_abs_self _).trans hdiff
      · have hsw := subWeight_segEdge (T := T) δ₀ ⟨e, j⟩
        rw [segEdge] at hsw; rw [Sym2.eq_swap, hsw]
        have hneg := neg_le_abs (φ (subPt δ₀ e (j.1 + 1)) - φ (subPt δ₀ e j.1))
        linarith
    · rcases hH with ⟨_, a, b, hab, rfl, rfl⟩
      change φ (Sum.inl b) - φ (Sum.inl a) ≤ extWeight (T := T) δ₀ s(Sum.inl a, Sum.inl b)
      rw [extWeight_inl_inl]
      exact (le_abs_self _).trans (hgeo_lip a b (Or.inr hab))
  have hwalk : ∀ {x y : SubVert T δ₀} (p : (extGraph T δ₀ H_sub).Walk x y),
      ENNReal.ofReal (φ y - φ x) ≤
        walkWeightENN (fun e ↦ ENNReal.ofReal (extWeight (T := T) δ₀ e)) p := by
    intro x y p
    induction p with
    | nil => simp
    | @cons a b c hadj _ ih =>
      rw [walkWeightENN_cons]
      have hsplit : φ c - φ a = (φ b - φ a) + (φ c - φ b) := by ring
      rw [hsplit]
      refine (ENNReal.ofReal_add_le).trans (add_le_add ?_ ih)
      exact ENNReal.ofReal_le_ofReal (hφ_lip hadj)
  have hreach : (extGraph T δ₀ H_sub).Reachable (Sum.inl u₀) (Sum.inl v₀) :=
    ((subTree_isTree hT δ₀).connected (Sum.inl u₀) (Sum.inl v₀)).mono le_sup_left
  obtain ⟨p, -, hp_eq⟩ := exists_isPath_walkWeightENN_eq_graphDist
    (P := Finset.univ) (fun _ _ _ ↦ ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
    (fun _ _ _ ↦ extWeight_nonneg δ₀ _) hreach
  have h0 : φ (Sum.inl u₀) = 0 := by simp [φ]
  have hv : ENNReal.ofReal (φ (Sum.inl v₀)) = geoDist (T ⊔ H_sub) u₀ v₀ :=
    ENNReal.ofReal_toReal (hfin v₀)
  rw [← hp_eq]
  simpa [h0, hv] using hwalk p

end SubdividedTree

end Papers.arxiv_2603_23490
