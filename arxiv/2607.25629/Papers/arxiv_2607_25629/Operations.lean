module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lilian Marey, Paul Hilaire, Charlotte
   Laclau, "On the Realizability of Edge-Girth Sequences", arXiv:2607.25629,
   https://arxiv.org/abs/2607.25629. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_25629.Defs

import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Data.Fintype.Sum

/-!
# Vertex Identification and Edge-Girth Sequences

This module formalizes the vertex identification operation (`def:vertex-id`, `prop:concat`) from
`sec:operations` of *On the Realizability of Edge-Girth Sequences*
(`arXiv:2607.25629`), gluing two graphs at chosen vertices `(v₁, v₂)` and establishing its exact
effect on connectivity, edge-girth sequences, and shortest-path distances.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2607_25629.identifyGraph`: vertex identification `G₁ ⊕_{v₁,v₂} G₂` on
  `V₁ ⊕ {b : V₂ // b ≠ v₂}`.
* `Papers.arxiv_2607_25629.identifyGraph_connected`,
  `Papers.arxiv_2607_25629.edgeGirthSeq_identifyGraph`,
  `Papers.arxiv_2607_25629.Realizable.add`, `Papers.arxiv_2607_25629.FiniteRealizable.add`:
  connectivity and multiset-sum edge-girth sequence formula (`prop:concat`(1)).
* `Papers.arxiv_2607_25629.dist_identifyGraph_inl`,
  `Papers.arxiv_2607_25629.dist_identifyGraph_inr`,
  `Papers.arxiv_2607_25629.dist_identifyGraph_inl_inr`: exact distance formulas in
  `identifyGraph` (`prop:concat`(2)).

## Source correspondence

Corresponds to `main.tex` Section 3 (`sec:operations`):
`def:vertex-id` and `prop:concat`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_25629

open SimpleGraph

/-! ### 1. Vertex identification (`def:vertex-id`, `prop:concat`) -/

section VertexIdentification

/-- Vertex type for `identifyGraph`: disjoint union of `V₁` and `V₂ \ {v₂}` (`def:vertex-id`). -/
abbrev IdentifyVert (V₁ V₂ : Type*) (v₂ : V₂) := V₁ ⊕ {b : V₂ // b ≠ v₂}

/-- Map from `V₂` into `IdentifyVert V₁ V₂ v₂` sending `v₂ ↦ Sum.inl v₁` and `b ≠ v₂` to
`Sum.inr ⟨b, _⟩`. -/
def identifyInr {V₁ V₂ : Type*} [DecidableEq V₂] (v₁ : V₁) (v₂ : V₂) (b : V₂) :
    IdentifyVert V₁ V₂ v₂ :=
  if h : b = v₂ then Sum.inl v₁ else Sum.inr ⟨b, h⟩

@[simp] lemma identifyInr_self {V₁ V₂ : Type*} [DecidableEq V₂] (v₁ : V₁) (v₂ : V₂) :
    identifyInr (V₁ := V₁) v₁ v₂ v₂ = Sum.inl v₁ := by
  simp [identifyInr]

lemma identifyInr_of_ne {V₁ V₂ : Type*} [DecidableEq V₂] (v₁ : V₁) {v₂ b : V₂} (hb : b ≠ v₂) :
    identifyInr (V₁ := V₁) v₁ v₂ b = Sum.inr ⟨b, hb⟩ := by
  simp [identifyInr, hb]

lemma identifyInr_injective {V₁ V₂ : Type*} [DecidableEq V₂] (v₁ : V₁) (v₂ : V₂) :
    Function.Injective (identifyInr (V₁ := V₁) v₁ v₂) := by
  intro a b hab
  by_cases ha : a = v₂ <;> by_cases hb : b = v₂
  · rw [ha, hb]
  · simp [identifyInr, ha, hb] at hab
  · simp [identifyInr, ha, hb] at hab
  · simp only [identifyInr, ha, hb, ↓reduceDIte, Sum.inr.injEq, Subtype.mk.injEq] at hab
    exact hab

/-- Vertex identification `G₁ ⊕_{v₁,v₂} G₂` gluing `v₂ ∈ V₂` onto `v₁ ∈ V₁` (`def:vertex-id`). -/
def identifyGraph {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (v₁ : V₁) (v₂ : V₂) : SimpleGraph (IdentifyVert V₁ V₂ v₂) where
  Adj x y := match x, y with
    | Sum.inl a, Sum.inl b => G₁.Adj a b
    | Sum.inl a, Sum.inr b => a = v₁ ∧ G₂.Adj v₂ b.1
    | Sum.inr a, Sum.inl b => b = v₁ ∧ G₂.Adj a.1 v₂
    | Sum.inr a, Sum.inr b => G₂.Adj a.1 b.1
  symm := ⟨by
    intro x y h
    cases x <;> cases y
    · exact G₁.symm.symm _ _ h
    · exact ⟨h.1, G₂.symm.symm _ _ h.2⟩
    · exact ⟨h.1, G₂.symm.symm _ _ h.2⟩
    · exact G₂.symm.symm _ _ h⟩
  loopless := ⟨by
    intro x h
    cases x with
    | inl a => exact G₁.loopless.irrefl a h
    | inr a => exact G₂.loopless.irrefl a.1 h⟩

section IdentifyProps

variable {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {v₁ : V₁} {v₂ : V₂}

@[simp] lemma identifyGraph_adj_inl_inl (a b : V₁) :
    (identifyGraph G₁ G₂ v₁ v₂).Adj (Sum.inl a) (Sum.inl b) ↔ G₁.Adj a b := by
  rfl

@[simp] lemma identifyGraph_adj_inl_inr (a : V₁) (b : {b : V₂ // b ≠ v₂}) :
    (identifyGraph G₁ G₂ v₁ v₂).Adj (Sum.inl a) (Sum.inr b) ↔ a = v₁ ∧ G₂.Adj v₂ b.1 := by
  rfl

@[simp] lemma identifyGraph_adj_inr_inl (a : {a : V₂ // a ≠ v₂}) (b : V₁) :
    (identifyGraph G₁ G₂ v₁ v₂).Adj (Sum.inr a) (Sum.inl b) ↔ b = v₁ ∧ G₂.Adj a.1 v₂ := by
  rfl

@[simp] lemma identifyGraph_adj_inr_inr (a b : {x : V₂ // x ≠ v₂}) :
    (identifyGraph G₁ G₂ v₁ v₂).Adj (Sum.inr a) (Sum.inr b) ↔ G₂.Adj a.1 b.1 := by
  rfl

/-- Canonical embedding of `G₁` into `identifyGraph G₁ G₂ v₁ v₂`. -/
def identifyHom₁ (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂) :
    G₁ →g identifyGraph G₁ G₂ v₁ v₂ where
  toFun := Sum.inl
  map_rel' h := (identifyGraph_adj_inl_inl (G₁ := G₁) (G₂ := G₂) (v₁ := v₁) (v₂ := v₂) _ _).2 h

@[simp] lemma identifyHom₁_apply (a : V₁) : identifyHom₁ G₁ G₂ v₁ v₂ a = Sum.inl a := rfl

/-- Canonical embedding of `G₂` into `identifyGraph G₁ G₂ v₁ v₂`. -/
def identifyHom₂ [DecidableEq V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (v₁ : V₁)
    (v₂ : V₂) : G₂ →g identifyGraph G₁ G₂ v₁ v₂ where
  toFun := identifyInr v₁ v₂
  map_rel' {a b} hab := by
    by_cases ha : a = v₂ <;> by_cases hb : b = v₂
    · subst ha hb; exact absurd hab (G₂.loopless.irrefl _)
    · subst ha; simpa [identifyInr_self, identifyInr_of_ne v₁ hb] using hab
    · subst hb; simpa [identifyInr_self, identifyInr_of_ne v₁ ha] using hab
    · simpa [identifyInr_of_ne v₁ ha, identifyInr_of_ne v₁ hb] using hab

@[simp] lemma identifyHom₂_apply [DecidableEq V₂] (b : V₂) :
    identifyHom₂ G₁ G₂ v₁ v₂ b = identifyInr v₁ v₂ b := rfl

private lemma identifyHom₁_injective : Function.Injective (identifyHom₁ G₁ G₂ v₁ v₂) :=
  Sum.inl_injective

private lemma identifyHom₂_injective [DecidableEq V₂] :
    Function.Injective (identifyHom₂ G₁ G₂ v₁ v₂) :=
  identifyInr_injective v₁ v₂

/-- Vertex identification of two connected graphs is connected (`def:vertex-id`). -/
lemma identifyGraph_connected (h₁ : G₁.Connected) (h₂ : G₂.Connected) :
    (identifyGraph G₁ G₂ v₁ v₂).Connected := by
  classical
  refine (connected_iff_exists_forall_reachable _).2 ⟨Sum.inl v₁, fun x => ?_⟩
  cases x with
  | inl a => exact (h₁.preconnected v₁ a).map (identifyHom₁ G₁ G₂ v₁ v₂)
  | inr b =>
    have hb : (identifyGraph G₁ G₂ v₁ v₂).Reachable (identifyHom₂ G₁ G₂ v₁ v₂ v₂)
        (identifyHom₂ G₁ G₂ v₁ v₂ b.1) :=
      (h₂.preconnected v₂ b.1).map (identifyHom₂ G₁ G₂ v₁ v₂)
    simpa [identifyInr_self, identifyInr_of_ne v₁ b.2] using hb

/-! #### Walk decomposition across the cut vertex `Sum.inl v₁` -/

private lemma mem_support_of_inr_to_inl_aux {x y : IdentifyVert V₁ V₂ v₂}
    (w : (identifyGraph G₁ G₂ v₁ v₂).Walk x y) :
    (∃ a, x = Sum.inr a) → (∃ b, y = Sum.inl b) →
    (Sum.inl v₁ : IdentifyVert V₁ V₂ v₂) ∈ w.support := by
  induction w with
  | nil =>
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    exfalso
    exact Sum.inr_ne_inl (ha.symm.trans hb)
  | @cons x z y hadj w' ih =>
    rintro ⟨a, rfl⟩ ⟨b, rfl⟩
    cases z with
    | inl c =>
      obtain ⟨rfl, _⟩ := (identifyGraph_adj_inr_inl a c).1 hadj
      simp
    | inr c =>
      exact List.mem_cons_of_mem _ (ih ⟨c, rfl⟩ ⟨b, rfl⟩)

private lemma mem_support_of_inr_to_inl {a : {a : V₂ // a ≠ v₂}} {b : V₁}
    (w : (identifyGraph G₁ G₂ v₁ v₂).Walk (Sum.inr a) (Sum.inl b)) :
    (Sum.inl v₁ : IdentifyVert V₁ V₂ v₂) ∈ w.support :=
  mem_support_of_inr_to_inl_aux w ⟨a, rfl⟩ ⟨b, rfl⟩

private lemma mem_support_of_inl_to_inr {a : V₁} {b : {b : V₂ // b ≠ v₂}}
    (w : (identifyGraph G₁ G₂ v₁ v₂).Walk (Sum.inl a) (Sum.inr b)) :
    (Sum.inl v₁ : IdentifyVert V₁ V₂ v₂) ∈ w.support := by
  simpa using mem_support_of_inr_to_inl w.reverse

private lemma mem_support_of_identifyInr_to_inl [DecidableEq V₂] {a : V₂} {c : V₁}
    (w : (identifyGraph G₁ G₂ v₁ v₂).Walk (identifyInr v₁ v₂ a) (Sum.inl c)) :
    (Sum.inl v₁ : IdentifyVert V₁ V₂ v₂) ∈ w.support := by
  by_cases ha : a = v₂
  · subst ha
    have hw : (identifyInr v₁ a a : IdentifyVert V₁ V₂ a) = Sum.inl v₁ := identifyInr_self v₁ a
    rw [← hw]
    exact w.start_mem_support
  · have hw : (identifyInr v₁ v₂ a : IdentifyVert V₁ V₂ v₂) = Sum.inr ⟨a, ha⟩ :=
      identifyInr_of_ne v₁ ha
    have hmem := mem_support_of_inr_to_inl (w.copy hw rfl)
    simpa using hmem

private lemma mem_support_of_inl_to_identifyInr [DecidableEq V₂] {c : V₁} {b : V₂}
    (w : (identifyGraph G₁ G₂ v₁ v₂).Walk (Sum.inl c) (identifyInr v₁ v₂ b)) :
    (Sum.inl v₁ : IdentifyVert V₁ V₂ v₂) ∈ w.support := by
  simpa using mem_support_of_identifyInr_to_inl w.reverse

private lemma isPath_inl_no_inr {a b : V₁}
    {p : (identifyGraph G₁ G₂ v₁ v₂).Walk (Sum.inl a) (Sum.inl b)} (hp : p.IsPath) :
    ∀ z ∈ p.support, ∃ c : V₁, z = Sum.inl c := by
  classical
  intro z hz
  cases z with
  | inl c => exact ⟨c, rfl⟩
  | inr c =>
    exfalso
    have h1 := mem_support_of_inl_to_inr (p.takeUntil (Sum.inr c) hz)
    have h2 := mem_support_of_inr_to_inl (p.dropUntil (Sum.inr c) hz)
    have hnot_eq : (Sum.inl v₁ : IdentifyVert V₁ V₂ v₂) ≠ Sum.inr c := Sum.inl_ne_inr
    have hsplit : p = (p.takeUntil (Sum.inr c) hz).append (p.dropUntil (Sum.inr c) hz) :=
      (p.take_spec hz).symm
    have hnd : p.support.Nodup := hp.support_nodup
    have hsupp : p.support =
        (p.takeUntil (Sum.inr c) hz).support.dropLast ++
          (p.dropUntil (Sum.inr c) hz).support := by
      have hconcat := Walk.dropLast_support_concat (p.takeUntil (Sum.inr c) hz)
      have htail := Walk.cons_tail_support (p.dropUntil (Sum.inr c) hz)
      change [Sum.inr c] ++ (p.dropUntil (Sum.inr c) hz).support.tail =
          (p.dropUntil (Sum.inr c) hz).support at htail
      calc p.support
          = ((p.takeUntil (Sum.inr c) hz).append (p.dropUntil (Sum.inr c) hz)).support :=
              congrArg Walk.support hsplit
        _ = (p.takeUntil (Sum.inr c) hz).support ++
              (p.dropUntil (Sum.inr c) hz).support.tail := Walk.support_append _ _
        _ = ((p.takeUntil (Sum.inr c) hz).support.dropLast ++ [Sum.inr c]) ++
              (p.dropUntil (Sum.inr c) hz).support.tail := by rw [hconcat]
        _ = (p.takeUntil (Sum.inr c) hz).support.dropLast ++
              ([Sum.inr c] ++ (p.dropUntil (Sum.inr c) hz).support.tail) :=
              List.append_assoc _ _ _
        _ = (p.takeUntil (Sum.inr c) hz).support.dropLast ++
              (p.dropUntil (Sum.inr c) hz).support := by rw [htail]
    have hmem1' : (Sum.inl v₁ : IdentifyVert V₁ V₂ v₂) ∈
        (p.takeUntil (Sum.inr c) hz).support.dropLast := by
      have hlast := Walk.dropLast_support_concat (p.takeUntil (Sum.inr c) hz)
      have hin : (Sum.inl v₁ : IdentifyVert V₁ V₂ v₂) ∈ _ ++ [Sum.inr c] := hlast ▸ h1
      exact (List.mem_append.1 hin).resolve_right (by simp [hnot_eq])
    rw [hsupp, List.nodup_append] at hnd
    exact hnd.2.2 _ hmem1' _ h2 rfl

private lemma isPath_inr_no_other_inl [DecidableEq V₂] {a b : V₂}
    {p : (identifyGraph G₁ G₂ v₁ v₂).Walk (identifyInr v₁ v₂ a) (identifyInr v₁ v₂ b)}
    (hp : p.IsPath) :
    ∀ z ∈ p.support, ∃ c : V₂, z = identifyInr v₁ v₂ c := by
  classical
  intro z hz
  cases z with
  | inr c => exact ⟨c.1, (identifyInr_of_ne v₁ c.2).symm⟩
  | inl c =>
    by_cases hc : c = v₁
    · subst hc; exact ⟨v₂, (identifyInr_self c v₂).symm⟩
    · exfalso
      have hne_inl : Sum.inl c ≠ (Sum.inl v₁ : IdentifyVert V₁ V₂ v₂) :=
        fun h => hc (Sum.inl.inj h)
      have h1 := mem_support_of_identifyInr_to_inl (p.takeUntil (Sum.inl c) hz)
      have h2 := mem_support_of_inl_to_identifyInr (p.dropUntil (Sum.inl c) hz)
      have hsplit : p = (p.takeUntil (Sum.inl c) hz).append (p.dropUntil (Sum.inl c) hz) :=
        (p.take_spec hz).symm
      have hnd : p.support.Nodup := hp.support_nodup
      have hsupp : p.support =
          (p.takeUntil (Sum.inl c) hz).support.dropLast ++
            (p.dropUntil (Sum.inl c) hz).support := by
        have hconcat := Walk.dropLast_support_concat (p.takeUntil (Sum.inl c) hz)
        have htail := Walk.cons_tail_support (p.dropUntil (Sum.inl c) hz)
        change [Sum.inl c] ++ (p.dropUntil (Sum.inl c) hz).support.tail =
            (p.dropUntil (Sum.inl c) hz).support at htail
        calc p.support
            = ((p.takeUntil (Sum.inl c) hz).append (p.dropUntil (Sum.inl c) hz)).support :=
                congrArg Walk.support hsplit
          _ = (p.takeUntil (Sum.inl c) hz).support ++
                (p.dropUntil (Sum.inl c) hz).support.tail := Walk.support_append _ _
          _ = ((p.takeUntil (Sum.inl c) hz).support.dropLast ++ [Sum.inl c]) ++
                (p.dropUntil (Sum.inl c) hz).support.tail := by rw [hconcat]
          _ = (p.takeUntil (Sum.inl c) hz).support.dropLast ++
                ([Sum.inl c] ++ (p.dropUntil (Sum.inl c) hz).support.tail) :=
                List.append_assoc _ _ _
          _ = (p.takeUntil (Sum.inl c) hz).support.dropLast ++
                (p.dropUntil (Sum.inl c) hz).support := by rw [htail]
      have hmem1' : (Sum.inl v₁ : IdentifyVert V₁ V₂ v₂) ∈
          (p.takeUntil (Sum.inl c) hz).support.dropLast := by
        have hlast := Walk.dropLast_support_concat (p.takeUntil (Sum.inl c) hz)
        have hin : (Sum.inl v₁ : IdentifyVert V₁ V₂ v₂) ∈ _ ++ [Sum.inl c] := hlast ▸ h1
        exact (List.mem_append.1 hin).resolve_right (by simp [hne_inl.symm])
      rw [hsupp, List.nodup_append] at hnd
      exact hnd.2.2 _ hmem1' _ h2 rfl

private lemma identifyGraph_lift_path_inl_aux {x y : IdentifyVert V₁ V₂ v₂}
    (p : (identifyGraph G₁ G₂ v₁ v₂).Walk x y) :
    ∀ (a b : V₁) (ha : x = Sum.inl a) (hb : y = Sum.inl b),
    (∀ z ∈ p.support, ∃ c : V₁, z = Sum.inl c) →
    ∃ p₁ : G₁.Walk a b, p = (p₁.map (identifyHom₁ G₁ G₂ v₁ v₂)).copy ha.symm hb.symm := by
  induction p with
  | nil =>
    intro a b ha hb _
    have hab : a = b := Sum.inl.inj (ha.symm.trans hb)
    subst hab
    refine ⟨Walk.nil, ?_⟩
    cases ha
    rfl
  | @cons x z y hadj q ih =>
    intro a b ha hb hsub
    obtain ⟨c, rfl⟩ := hsub z (by simp)
    subst ha
    have hac : G₁.Adj a c := (identifyGraph_adj_inl_inl a c).1 hadj
    obtain ⟨q₁, hq₁⟩ := ih c b rfl hb (fun u hu => hsub u (List.mem_cons_of_mem _ hu))
    refine ⟨Walk.cons hac q₁, ?_⟩
    subst hb
    change Walk.cons hadj q = Walk.cons hadj (q₁.map (identifyHom₁ G₁ G₂ v₁ v₂))
    congr 1

/-- Any path between vertices of `V₁` in `identifyGraph` lifts to `G₁`. -/
private lemma identifyGraph_lift_path_inl {a b : V₁}
    {p : (identifyGraph G₁ G₂ v₁ v₂).Walk (Sum.inl a) (Sum.inl b)} (hp : p.IsPath) :
    ∃ p₁ : G₁.Walk a b, p = p₁.map (identifyHom₁ G₁ G₂ v₁ v₂) := by
  obtain ⟨p₁, hp₁⟩ := identifyGraph_lift_path_inl_aux p a b rfl rfl (isPath_inl_no_inr hp)
  exact ⟨p₁, hp₁⟩

/-- Any path between vertices in the image of `identifyInr v₁ v₂` lifts to `G₂`. -/
private lemma identifyGraph_lift_path_inr [DecidableEq V₂] {a b : V₂}
    {p : (identifyGraph G₁ G₂ v₁ v₂).Walk (identifyInr v₁ v₂ a) (identifyInr v₁ v₂ b)}
    (hp : p.IsPath) :
    ∃ p₂ : G₂.Walk a b, p = p₂.map (identifyHom₂ G₁ G₂ v₁ v₂) := by
  have hsub := isPath_inr_no_other_inl hp
  have hgen : ∀ {x y : IdentifyVert V₁ V₂ v₂}
      (q : (identifyGraph G₁ G₂ v₁ v₂).Walk x y) (a b : V₂)
      (ha : x = identifyInr v₁ v₂ a) (hb : y = identifyInr v₁ v₂ b),
      (∀ z ∈ q.support, ∃ c : V₂, z = identifyInr v₁ v₂ c) →
      ∃ p₂ : G₂.Walk a b,
        q = (p₂.map (identifyHom₂ G₁ G₂ v₁ v₂)).copy ha.symm hb.symm := by
    intro x y q
    induction q with
    | nil =>
      intro a b ha hb _
      have hab : a = b := identifyInr_injective v₁ v₂ (ha.symm.trans hb)
      subst hab
      refine ⟨Walk.nil, ?_⟩
      cases ha
      rfl
    | @cons x z y hadj q' ih =>
      intro a b ha hb hsub'
      obtain ⟨c, hc⟩ := hsub' z (by simp)
      have hac : G₂.Adj a c := by
        rw [ha, hc] at hadj
        by_cases ha2 : a = v₂ <;> by_cases hc2 : c = v₂
        · subst ha2 hc2
          rw [identifyInr_self, identifyGraph_adj_inl_inl] at hadj
          exact absurd rfl (G₁.ne_of_adj hadj)
        · subst ha2
          rw [identifyInr_self, identifyInr_of_ne v₁ hc2, identifyGraph_adj_inl_inr] at hadj
          exact hadj.2
        · subst hc2
          rw [identifyInr_of_ne v₁ ha2, identifyInr_self, identifyGraph_adj_inr_inl] at hadj
          exact hadj.2
        · rw [identifyInr_of_ne v₁ ha2, identifyInr_of_ne v₁ hc2,
            identifyGraph_adj_inr_inr] at hadj
          exact hadj
      obtain ⟨p₂, hp₂⟩ := ih c b hc hb (fun u hu => hsub' u (List.mem_cons_of_mem _ hu))
      refine ⟨Walk.cons hac p₂, ?_⟩
      subst ha hb
      change Walk.cons hadj q' =
        Walk.cons ((identifyHom₂ G₁ G₂ v₁ v₂).map_adj hac)
          (p₂.map (identifyHom₂ G₁ G₂ v₁ v₂))
      have hq' : q' = (p₂.map (identifyHom₂ G₁ G₂ v₁ v₂)).copy hc.symm rfl := hp₂
      subst hc
      exact congrArg (Walk.cons hadj) hq'
  obtain ⟨p₂, hp₂⟩ := hgen p a b rfl rfl hsub
  exact ⟨p₂, hp₂⟩

private lemma cycle_getVert_one_or_last {W : Type*} {H : SimpleGraph W} {u v : W}
    {C : H.Walk u u} (hC : C.IsCycle) (he : s(u, v) ∈ C.edges) (huv : u ≠ v) :
    C.getVert 1 = v ∨ C.getVert (C.length - 1) = v := by
  have h3 := hC.three_le_length
  obtain ⟨i, hi, hei⟩ := List.mem_iff_getElem.1 he
  have hi_lt : i < C.length := by simpa using hi
  have hget : C.edges[i]'hi = s(C.getVert i, C.getVert (i + 1)) := by
    simp [Walk.getElem_edges]
  rw [hget] at hei
  have hu_eq : u = C.getVert i ∨ u = C.getVert (i + 1) := by
    have hmem : u ∈ s(C.getVert i, C.getVert (i + 1)) := by
      rw [hei]; exact Sym2.mem_mk_left _ _
    simpa [Sym2.mem_iff] using hmem
  rcases hu_eq with hu_i | hu_i1
  · have hi0 : i = 0 := by
      rcases (hC.getVert_endpoint_iff (by omega : i ≤ C.length)).mp hu_i.symm with rfl | hlen
      · rfl
      · omega
    subst hi0
    rw [Walk.getVert_zero] at hei
    rcases Sym2.eq_iff.mp hei.symm with ⟨_, hb1⟩ | ⟨_, hba⟩
    · exact .inl hb1.symm
    · exact absurd hba.symm huv
  · have hi1 : i + 1 = C.length := by
      rcases (hC.getVert_endpoint_iff (by omega : i + 1 ≤ C.length)).mp hu_i1.symm with h0 | hlen
      · omega
      · exact hlen
    have : i = C.length - 1 := by omega
    subst this
    rw [hi1, Walk.getVert_length] at hei
    rcases Sym2.eq_iff.mp hei.symm with ⟨_, hba⟩ | ⟨_, hb1⟩
    · exact absurd hba.symm huv
    · exact .inr hb1.symm

/-- A cycle in `identifyGraph` containing an edge of `G₁` lifts to a cycle of `G₁` of the same
length containing that edge. -/
private lemma cycle_inl_lift {u : IdentifyVert V₁ V₂ v₂}
    {C : (identifyGraph G₁ G₂ v₁ v₂).Walk u u} (hC : C.IsCycle)
    {e₁ : Sym2 V₁} (he₁ : Sym2.map (identifyHom₁ G₁ G₂ v₁ v₂) e₁ ∈ C.edges) :
    ∃ (a : V₁) (C₁ : G₁.Walk a a), C₁.IsCycle ∧ C₁.length = C.length ∧ e₁ ∈ C₁.edges := by
  classical
  induction e₁ using Sym2.ind with
  | _ a b =>
    have he₁' : s(Sum.inl a, Sum.inl b) ∈ C.edges := by simpa using he₁
    have ha_supp : Sum.inl a ∈ C.support := C.fst_mem_support_of_mem_edges he₁'
    let C' := C.rotate (Sum.inl a) ha_supp
    have hC' : C'.IsCycle := hC.rotate ha_supp
    have heC' : s(Sum.inl a, Sum.inl b) ∈ C'.edges :=
      (C.rotate_edges (Sum.inl a) ha_supp).mem_iff.mpr he₁'
    have hlen' : C'.length = C.length := C.length_rotate (Sum.inl a) ha_supp
    have hadj : (identifyGraph G₁ G₂ v₁ v₂).Adj (Sum.inl a) (Sum.inl b) :=
      C'.adj_of_mem_edges heC'
    have hcases := cycle_getVert_one_or_last hC' heC' hadj.ne
    let C'' := if C'.getVert 1 = Sum.inl b then C' else C'.reverse
    have hC'' : C''.IsCycle := by dsimp [C'']; split_ifs <;> [exact hC'; exact hC'.reverse]
    have hlen'' : C''.length = C.length := by
      rw [← hlen']
      dsimp [C'']
      split_ifs <;> [rfl; exact Walk.length_reverse _]
    have h1'' : C''.getVert 1 = Sum.inl b := by
      dsimp [C'']
      split_ifs with h
      · exact h
      · rw [Walk.getVert_reverse]
        exact hcases.resolve_left h
    cases hCeq : C'' with
    | nil => exact absurd (hCeq ▸ hC''.not_nil) (by simp)
    | @cons _ z _ hadj_z p =>
      rw [hCeq] at h1'' hC'' hlen''
      simp only [Walk.getVert_cons_succ, Walk.getVert_zero] at h1''
      subst h1''
      have hp_path : p.IsPath := ((Walk.cons_isCycle_iff p hadj_z).1 hC'').1
      obtain ⟨p₁, rfl⟩ := identifyGraph_lift_path_inl hp_path
      have hab1 : G₁.Adj a b := (identifyGraph_adj_inl_inl a b).1 hadj_z
      let C₁ : G₁.Walk a a := Walk.cons hab1 p₁
      have hC₁_map : C₁.map (identifyHom₁ G₁ G₂ v₁ v₂) =
          Walk.cons hadj_z (p₁.map (identifyHom₁ G₁ G₂ v₁ v₂)) := rfl
      have hC₁ : C₁.IsCycle :=
        (Walk.isCycle_map_iff_of_injective identifyHom₁_injective).1 (hC₁_map.symm ▸ hC'')
      refine ⟨a, C₁, hC₁, ?_, ?_⟩
      · rw [Walk.length_cons, ← Walk.length_map (identifyHom₁ G₁ G₂ v₁ v₂) p₁]
        exact hlen''
      · simp [C₁]

/-- A cycle in `identifyGraph` containing an edge of `G₂` lifts to a cycle of `G₂` of the same
length containing that edge. -/
private lemma cycle_inr_lift [DecidableEq V₂] {u : IdentifyVert V₁ V₂ v₂}
    {C : (identifyGraph G₁ G₂ v₁ v₂).Walk u u} (hC : C.IsCycle)
    {e₂ : Sym2 V₂} (he₂ : Sym2.map (identifyHom₂ G₁ G₂ v₁ v₂) e₂ ∈ C.edges) :
    ∃ (a : V₂) (C₂ : G₂.Walk a a), C₂.IsCycle ∧ C₂.length = C.length ∧ e₂ ∈ C₂.edges := by
  classical
  induction e₂ using Sym2.ind with
  | _ a b =>
    have he₂' : s(identifyInr v₁ v₂ a, identifyInr v₁ v₂ b) ∈ C.edges := by simpa using he₂
    have ha_supp : identifyInr v₁ v₂ a ∈ C.support := C.fst_mem_support_of_mem_edges he₂'
    let C' := C.rotate (identifyInr v₁ v₂ a) ha_supp
    have hC' : C'.IsCycle := hC.rotate ha_supp
    have heC' : s(identifyInr v₁ v₂ a, identifyInr v₁ v₂ b) ∈ C'.edges :=
      (C.rotate_edges (identifyInr v₁ v₂ a) ha_supp).mem_iff.mpr he₂'
    have hlen' : C'.length = C.length := C.length_rotate (identifyInr v₁ v₂ a) ha_supp
    have hadj : (identifyGraph G₁ G₂ v₁ v₂).Adj (identifyInr v₁ v₂ a) (identifyInr v₁ v₂ b) :=
      C'.adj_of_mem_edges heC'
    have hcases := cycle_getVert_one_or_last hC' heC' hadj.ne
    let C'' := if C'.getVert 1 = identifyInr v₁ v₂ b then C' else C'.reverse
    have hC'' : C''.IsCycle := by dsimp [C'']; split_ifs <;> [exact hC'; exact hC'.reverse]
    have hlen'' : C''.length = C.length := by
      rw [← hlen']
      dsimp [C'']
      split_ifs <;> [rfl; exact Walk.length_reverse _]
    have h1'' : C''.getVert 1 = identifyInr v₁ v₂ b := by
      dsimp [C'']
      split_ifs with h
      · exact h
      · rw [Walk.getVert_reverse]
        exact hcases.resolve_left h
    cases hCeq : C'' with
    | nil => exact absurd (hCeq ▸ hC''.not_nil) (by simp)
    | @cons _ z _ hadj_z p =>
      rw [hCeq] at h1'' hC'' hlen''
      simp only [Walk.getVert_cons_succ, Walk.getVert_zero] at h1''
      subst h1''
      have hp_path : p.IsPath := ((Walk.cons_isCycle_iff p hadj_z).1 hC'').1
      obtain ⟨p₂, rfl⟩ := identifyGraph_lift_path_inr hp_path
      have hab2 : G₂.Adj a b := by
        by_cases ha2 : a = v₂ <;> by_cases hb2 : b = v₂
        · subst ha2 hb2
          rw [identifyInr_self, identifyGraph_adj_inl_inl] at hadj_z
          exact absurd rfl (G₁.ne_of_adj hadj_z)
        · subst ha2
          rw [identifyInr_self, identifyInr_of_ne v₁ hb2, identifyGraph_adj_inl_inr] at hadj_z
          exact hadj_z.2
        · subst hb2
          rw [identifyInr_of_ne v₁ ha2, identifyInr_self, identifyGraph_adj_inr_inl] at hadj_z
          exact hadj_z.2
        · rw [identifyInr_of_ne v₁ ha2, identifyInr_of_ne v₁ hb2,
            identifyGraph_adj_inr_inr] at hadj_z
          exact hadj_z
      let C₂ : G₂.Walk a a := Walk.cons hab2 p₂
      have hC₂_eq : C₂.map (identifyHom₂ G₁ G₂ v₁ v₂) =
          Walk.cons hadj_z (p₂.map (identifyHom₂ G₁ G₂ v₁ v₂)) := rfl
      have hC₂ : C₂.IsCycle :=
        (Walk.isCycle_map_iff_of_injective (identifyHom₂_injective (G₁ := G₁) (G₂ := G₂)
          (v₁ := v₁) (v₂ := v₂))).1 (hC₂_eq.symm ▸ hC'')
      refine ⟨a, C₂, hC₂, ?_, ?_⟩
      · rw [Walk.length_cons, ← Walk.length_map (identifyHom₂ G₁ G₂ v₁ v₂) p₂]
        exact hlen''
      · simp [C₂]

/-- Every edge of `identifyGraph` preserves edge-girth from `G₁` (`prop:concat`(1)). -/
lemma edgeGirth_identifyGraph_inl (e : Sym2 V₁) :
    edgeGirth (identifyGraph G₁ G₂ v₁ v₂) (Sym2.map Sum.inl e) = edgeGirth G₁ e := by
  refine le_antisymm ?_ ?_
  · rw [le_edgeGirth_iff]
    intro u w hw he
    have hmap : (w.map (identifyHom₁ G₁ G₂ v₁ v₂)).IsCycle := hw.map identifyHom₁_injective
    have he' : Sym2.map Sum.inl e ∈ (w.map (identifyHom₁ G₁ G₂ v₁ v₂)).edges := by
      rw [Walk.edges_map]
      exact List.mem_map_of_mem he
    have hle := edgeGirth_le_length hmap he'
    have hlen : (w.map (identifyHom₁ G₁ G₂ v₁ v₂)).length = w.length :=
      Walk.length_map (identifyHom₁ G₁ G₂ v₁ v₂) w
    rw [hlen] at hle
    exact hle
  · rw [le_edgeGirth_iff]
    intro u w hw he
    have he' : Sym2.map (identifyHom₁ G₁ G₂ v₁ v₂) e ∈ w.edges := he
    obtain ⟨a, C₁, hC₁, hlen, he₁⟩ := cycle_inl_lift hw he'
    have hle := edgeGirth_le_length hC₁ he₁
    simpa [hlen] using hle

/-- Every edge of `identifyGraph` preserves edge-girth from `G₂` (`prop:concat`(1)). -/
lemma edgeGirth_identifyGraph_inr [DecidableEq V₂] (e : Sym2 V₂) :
    edgeGirth (identifyGraph G₁ G₂ v₁ v₂) (Sym2.map (identifyInr v₁ v₂) e) = edgeGirth G₂ e := by
  refine le_antisymm ?_ ?_
  · rw [le_edgeGirth_iff]
    intro u w hw he
    have hmap : (w.map (identifyHom₂ G₁ G₂ v₁ v₂)).IsCycle :=
      hw.map (identifyHom₂_injective (G₁ := G₁) (G₂ := G₂) (v₁ := v₁) (v₂ := v₂))
    have he' : Sym2.map (identifyInr v₁ v₂) e ∈
        (w.map (identifyHom₂ G₁ G₂ v₁ v₂)).edges := by
      rw [Walk.edges_map]
      exact List.mem_map_of_mem he
    have hle := edgeGirth_le_length hmap he'
    have hlen : (w.map (identifyHom₂ G₁ G₂ v₁ v₂)).length = w.length :=
      Walk.length_map (identifyHom₂ G₁ G₂ v₁ v₂) w
    rw [hlen] at hle
    exact hle
  · rw [le_edgeGirth_iff]
    intro u w hw he
    have he' : Sym2.map (identifyHom₂ G₁ G₂ v₁ v₂) e ∈ w.edges := he
    obtain ⟨a, C₂, hC₂, hlen, he₂⟩ := cycle_inr_lift hw he'
    have hle := edgeGirth_le_length hC₂ he₂
    simpa [hlen] using hle

/-- Vertex identification adds edge-girth sequences (`prop:concat`):
`edgeGirthSeq (identifyGraph G₁ G₂ v₁ v₂) = edgeGirthSeq G₁ + edgeGirthSeq G₂`. -/
theorem edgeGirthSeq_identifyGraph [Fintype V₁] [Fintype V₂] [DecidableEq V₂] :
    edgeGirthSeq (identifyGraph G₁ G₂ v₁ v₂) = edgeGirthSeq G₁ + edgeGirthSeq G₂ := by
  classical
  have : Fintype G₁.edgeSet := Fintype.ofFinite _
  have : Fintype G₂.edgeSet := Fintype.ofFinite _
  have : Fintype (identifyGraph G₁ G₂ v₁ v₂).edgeSet := Fintype.ofFinite _
  rw [edgeGirthSeq_eq_map (identifyGraph G₁ G₂ v₁ v₂), edgeGirthSeq_eq_map G₁,
    edgeGirthSeq_eq_map G₂]
  let f₁ : Sym2 V₁ ↪ Sym2 (IdentifyVert V₁ V₂ v₂) := Function.Embedding.inl.sym2Map
  let f₂ : Sym2 V₂ ↪ Sym2 (IdentifyVert V₁ V₂ v₂) :=
    ⟨Sym2.map (identifyInr v₁ v₂), Sym2.map.injective (identifyInr_injective v₁ v₂)⟩
  have hmem_map_f₁ {e : Sym2 (IdentifyVert V₁ V₂ v₂)} :
      e ∈ G₁.edgeFinset.map f₁ ↔ ∃ a b, G₁.Adj a b ∧ s(Sum.inl a, Sum.inl b) = e := by
    simp only [Finset.mem_map, mem_edgeFinset, f₁, Function.Embedding.sym2Map_apply,
      Function.Embedding.inl_apply]
    constructor
    · rintro ⟨e₁, he₁, rfl⟩
      induction e₁ using Sym2.ind with
      | _ a b => exact ⟨a, b, he₁, rfl⟩
    · rintro ⟨a, b, hab, rfl⟩
      exact ⟨s(a, b), hab, rfl⟩
  have hmem_map_f₂ {e : Sym2 (IdentifyVert V₁ V₂ v₂)} :
      e ∈ G₂.edgeFinset.map f₂ ↔
        ∃ a b, G₂.Adj a b ∧ s(identifyInr v₁ v₂ a, identifyInr v₁ v₂ b) = e := by
    simp only [Finset.mem_map, mem_edgeFinset, f₂, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨e₂, he₂, rfl⟩
      induction e₂ using Sym2.ind with
      | _ a b => exact ⟨a, b, he₂, rfl⟩
    · rintro ⟨a, b, hab, rfl⟩
      exact ⟨s(a, b), hab, rfl⟩
  have hinr_ne_inl {a b : V₂} (hab : a ≠ b) {c d : V₁} :
      s(identifyInr v₁ v₂ a, identifyInr v₁ v₂ b) ≠ s(Sum.inl c, Sum.inl d) := by
    intro h
    have hin_mem : ∀ z : IdentifyVert V₁ V₂ v₂,
        z ∈ s(identifyInr v₁ v₂ a, identifyInr v₁ v₂ b) → z ∈ s(Sum.inl c, Sum.inl d) := by
      intro z hz; rw [← h]; exact hz
    by_cases ha : a = v₂
    · have hb : b ≠ v₂ := ha ▸ hab.symm
      have hm := hin_mem (Sum.inr ⟨b, hb⟩) (by rw [← identifyInr_of_ne v₁ hb]; simp)
      simp at hm
    · have hm := hin_mem (Sum.inr ⟨a, ha⟩) (by rw [← identifyInr_of_ne v₁ ha]; simp)
      simp at hm
  have hdisj : Disjoint (G₁.edgeFinset.map f₁) (G₂.edgeFinset.map f₂) := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    obtain ⟨c, d, _, rfl⟩ := hmem_map_f₁.1 he₁
    obtain ⟨a, b, hab, heq⟩ := hmem_map_f₂.1 he₂
    exact hinr_ne_inl (G₂.ne_of_adj hab) heq
  have hunion :
      (identifyGraph G₁ G₂ v₁ v₂).edgeFinset =
        G₁.edgeFinset.map f₁ ∪ G₂.edgeFinset.map f₂ := by
    ext e
    rw [Finset.mem_union, hmem_map_f₁, hmem_map_f₂, mem_edgeFinset]
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgeSet]
      cases x with
      | inl a =>
        cases y with
        | inl b =>
          rw [identifyGraph_adj_inl_inl]
          constructor
          · intro hab; exact .inl ⟨a, b, hab, rfl⟩
          · rintro (⟨a', b', ha', heq⟩ | ⟨a', b', ha', heq⟩)
            · rcases Sym2.eq_iff.1 heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
              · obtain rfl := Sum.inl.inj ha; obtain rfl := Sum.inl.inj hb; exact ha'
              · obtain rfl := Sum.inl.inj ha; obtain rfl := Sum.inl.inj hb; exact ha'.symm
            · exact absurd heq (hinr_ne_inl (G₂.ne_of_adj ha'))
        | inr b =>
          rw [identifyGraph_adj_inl_inr]
          constructor
          · rintro ⟨rfl, hb⟩
            exact .inr ⟨v₂, b.1, hb, by
              rw [identifyInr_self, identifyInr_of_ne a b.2]⟩
          · rintro (⟨a', b', _, heq⟩ | ⟨a', b', hadj', heq⟩)
            · rcases Sym2.eq_iff.1 heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2
            · have hinr_eq : ∀ u w : V₂, identifyInr a v₂ u = Sum.inl a →
                  identifyInr a v₂ w = Sum.inr b → u = v₂ ∧ w = b.1 := by
                intro u w hu hw
                by_cases hu2 : u = v₂
                · by_cases hw2 : w = v₂
                  · rw [hw2, identifyInr_self] at hw; simp at hw
                  · rw [identifyInr_of_ne a hw2] at hw
                    exact ⟨hu2, Subtype.ext_iff.1 (Sum.inr.inj hw)⟩
                · rw [identifyInr_of_ne a hu2] at hu; simp at hu
              rcases Sym2.eq_iff.1 heq with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
              · have hsum : Sum.inl a = (Sum.inl v₁ : IdentifyVert V₁ V₂ v₂) := by
                  by_cases ha2 : a' = v₂
                  · rw [ha2, identifyInr_self] at ha'; exact ha'.symm
                  · rw [identifyInr_of_ne v₁ ha2] at ha'; simp at ha'
                obtain rfl := Sum.inl.inj hsum
                obtain ⟨huv, hwb⟩ := hinr_eq a' b' ha' hb'
                rw [huv, hwb] at hadj'
                exact ⟨rfl, hadj'⟩
              · have hsum : Sum.inl a = (Sum.inl v₁ : IdentifyVert V₁ V₂ v₂) := by
                  by_cases hb2 : b' = v₂
                  · rw [hb2, identifyInr_self] at hb'; exact hb'.symm
                  · rw [identifyInr_of_ne v₁ hb2] at hb'; simp at hb'
                obtain rfl := Sum.inl.inj hsum
                obtain ⟨huv, hwa⟩ := hinr_eq b' a' hb' ha'
                rw [huv, hwa] at hadj'
                exact ⟨rfl, hadj'.symm⟩
      | inr a =>
        cases y with
        | inl b =>
          rw [identifyGraph_adj_inr_inl]
          constructor
          · rintro ⟨rfl, ha⟩
            exact .inr ⟨a.1, v₂, ha, by
              rw [identifyInr_self, identifyInr_of_ne b a.2]⟩
          · rintro (⟨a', b', _, heq⟩ | ⟨a', b', hadj', heq⟩)
            · rcases Sym2.eq_iff.1 heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2
            · have hinr_eq : ∀ u w : V₂, identifyInr b v₂ u = Sum.inr a →
                  identifyInr b v₂ w = Sum.inl b → w = v₂ ∧ u = a.1 := by
                intro u w hu hw
                by_cases hw2 : w = v₂
                · by_cases hu2 : u = v₂
                  · rw [hu2, identifyInr_self] at hu; simp at hu
                  · rw [identifyInr_of_ne b hu2] at hu
                    exact ⟨hw2, Subtype.ext_iff.1 (Sum.inr.inj hu)⟩
                · rw [identifyInr_of_ne b hw2] at hw; simp at hw
              rcases Sym2.eq_iff.1 heq with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
              · have hsum : Sum.inl b = (Sum.inl v₁ : IdentifyVert V₁ V₂ v₂) := by
                  by_cases hb2 : b' = v₂
                  · rw [hb2, identifyInr_self] at hb'; exact hb'.symm
                  · rw [identifyInr_of_ne v₁ hb2] at hb'; simp at hb'
                obtain rfl := Sum.inl.inj hsum
                obtain ⟨hwv, hua⟩ := hinr_eq a' b' ha' hb'
                rw [hwv, hua] at hadj'
                exact ⟨rfl, hadj'⟩
              · have hsum : Sum.inl b = (Sum.inl v₁ : IdentifyVert V₁ V₂ v₂) := by
                  by_cases ha2 : a' = v₂
                  · rw [ha2, identifyInr_self] at ha'; exact ha'.symm
                  · rw [identifyInr_of_ne v₁ ha2] at ha'; simp at ha'
                obtain rfl := Sum.inl.inj hsum
                obtain ⟨hwv, hub⟩ := hinr_eq b' a' hb' ha'
                rw [hwv, hub] at hadj'
                exact ⟨rfl, hadj'.symm⟩
        | inr b =>
          rw [identifyGraph_adj_inr_inr]
          constructor
          · intro hab
            exact .inr ⟨a.1, b.1, hab, by
              simp [identifyInr_of_ne v₁ a.2, identifyInr_of_ne v₁ b.2]⟩
          · rintro (⟨a', b', _, heq⟩ | ⟨a', b', hadj', heq⟩)
            · rcases Sym2.eq_iff.1 heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2
            · have hinr_sub : ∀ u : V₂, ∀ x : {y : V₂ // y ≠ v₂},
                  identifyInr v₁ v₂ u = Sum.inr x → u = x.1 := by
                intro u x hu
                by_cases hu2 : u = v₂
                · rw [hu2, identifyInr_self] at hu; simp at hu
                · rw [identifyInr_of_ne v₁ hu2] at hu
                  exact Subtype.ext_iff.1 (Sum.inr.inj hu)
              rcases Sym2.eq_iff.1 heq with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
              · rw [← hinr_sub a' a ha', ← hinr_sub b' b hb']; exact hadj'
              · rw [← hinr_sub b' a hb', ← hinr_sub a' b ha']; exact hadj'.symm
  rw [hunion, ← Finset.disjUnion_eq_union (G₁.edgeFinset.map f₁) (G₂.edgeFinset.map f₂) hdisj]
  have hdisj_val :
      ((G₁.edgeFinset.map f₁).disjUnion (G₂.edgeFinset.map f₂) hdisj).val =
        (G₁.edgeFinset.map f₁).val + (G₂.edgeFinset.map f₂).val :=
    Finset.disjUnion_val _ _ hdisj
  rw [hdisj_val, Multiset.map_add, Finset.map_val, Finset.map_val, Multiset.map_map,
    Multiset.map_map]
  congr 1
  · refine Multiset.map_congr rfl fun e _ => ?_
    simpa [f₁] using edgeGirth_identifyGraph_inl (G₁ := G₁) (G₂ := G₂) (v₁ := v₁) (v₂ := v₂) e
  · refine Multiset.map_congr rfl fun e _ => ?_
    simpa [f₂] using edgeGirth_identifyGraph_inr (G₁ := G₁) (G₂ := G₂) (v₁ := v₁) (v₂ := v₂) e

/-- `Realizable` is closed under multiset sum (`prop:concat`(1)). -/
theorem Realizable.add {S₁ S₂ : Multiset ℕ∞} (h₁ : Realizable S₁) (h₂ : Realizable S₂) :
    Realizable (S₁ + S₂) := by
  classical
  obtain ⟨n₁, G₁, hconn₁, rfl⟩ := h₁
  obtain ⟨n₂, G₂, hconn₂, rfl⟩ := h₂
  obtain ⟨v₁⟩ := hconn₁.nonempty
  obtain ⟨v₂⟩ := hconn₂.nonempty
  rw [← edgeGirthSeq_identifyGraph (G₁ := G₁) (G₂ := G₂) (v₁ := v₁) (v₂ := v₂)]
  exact realizable_of_connected (identifyGraph_connected hconn₁ hconn₂)

/-- `FiniteRealizable` is closed under multiset sum (`prop:concat`(1)). -/
theorem FiniteRealizable.add {S₁ S₂ : Multiset ℕ∞}
    (h₁ : FiniteRealizable S₁) (h₂ : FiniteRealizable S₂) :
    FiniteRealizable (S₁ + S₂) :=
  ⟨h₁.realizable.add h₂.realizable,
    isFiniteAdmissibleSeq_add.mpr ⟨h₁.isFiniteAdmissibleSeq, h₂.isFiniteAdmissibleSeq⟩⟩

/-- Distances in `identifyGraph` between vertices of `G₁` (`prop:concat`). -/
theorem dist_identifyGraph_inl (h₁ : G₁.Connected) (a b : V₁) :
    (identifyGraph G₁ G₂ v₁ v₂).dist (Sum.inl a) (Sum.inl b) = G₁.dist a b := by
  refine le_antisymm ?_ ?_
  · obtain ⟨p, _, hlen⟩ := h₁.exists_path_of_dist a b
    have hmap := dist_le (p.map (identifyHom₁ G₁ G₂ v₁ v₂))
    change (identifyGraph G₁ G₂ v₁ v₂).dist (Sum.inl a) (Sum.inl b) ≤ _ at hmap
    rw [Walk.length_map, hlen] at hmap
    exact hmap
  · have hreach : (identifyGraph G₁ G₂ v₁ v₂).Reachable (Sum.inl a) (Sum.inl b) :=
      (h₁.preconnected a b).map (identifyHom₁ G₁ G₂ v₁ v₂)
    obtain ⟨p, hp, hlen⟩ := hreach.exists_path_of_dist
    obtain ⟨p₁, rfl⟩ := identifyGraph_lift_path_inl hp
    have hle := dist_le p₁
    have hlen' : p₁.length = (identifyGraph G₁ G₂ v₁ v₂).dist (Sum.inl a) (Sum.inl b) := by
      have hm := Walk.length_map (identifyHom₁ G₁ G₂ v₁ v₂) p₁
      exact hm.symm.trans hlen
    omega

/-- Distances in `identifyGraph` between vertices of `G₂` (`prop:concat`). -/
theorem dist_identifyGraph_inr [DecidableEq V₂] (h₂ : G₂.Connected) (a b : V₂) :
    (identifyGraph G₁ G₂ v₁ v₂).dist (identifyInr v₁ v₂ a) (identifyInr v₁ v₂ b) =
      G₂.dist a b := by
  refine le_antisymm ?_ ?_
  · obtain ⟨p, _, hlen⟩ := h₂.exists_path_of_dist a b
    have hmap := dist_le (p.map (identifyHom₂ G₁ G₂ v₁ v₂))
    change (identifyGraph G₁ G₂ v₁ v₂).dist (identifyInr v₁ v₂ a) (identifyInr v₁ v₂ b) ≤ _
      at hmap
    rw [Walk.length_map, hlen] at hmap
    exact hmap
  · have hreach :
        (identifyGraph G₁ G₂ v₁ v₂).Reachable (identifyInr v₁ v₂ a) (identifyInr v₁ v₂ b) :=
      (h₂.preconnected a b).map (identifyHom₂ G₁ G₂ v₁ v₂)
    obtain ⟨p, hp, hlen⟩ := hreach.exists_path_of_dist
    obtain ⟨p₂, rfl⟩ := identifyGraph_lift_path_inr hp
    have hle := dist_le p₂
    have hlen' :
        p₂.length =
          (identifyGraph G₁ G₂ v₁ v₂).dist (identifyInr v₁ v₂ a) (identifyInr v₁ v₂ b) := by
      have hm := Walk.length_map (identifyHom₂ G₁ G₂ v₁ v₂) p₂
      exact hm.symm.trans hlen
    omega

/-- Distances in `identifyGraph` between `a ∈ V₁` and `b ∈ V₂` (`prop:concat`). -/
theorem dist_identifyGraph_inl_inr [DecidableEq V₂] (h₁ : G₁.Connected) (h₂ : G₂.Connected)
    (a : V₁) (b : V₂) :
    (identifyGraph G₁ G₂ v₁ v₂).dist (Sum.inl a) (identifyInr v₁ v₂ b) =
      G₁.dist a v₁ + G₂.dist v₂ b := by
  classical
  have hconn := identifyGraph_connected h₁ h₂ (v₁ := v₁) (v₂ := v₂)
  refine le_antisymm ?_ ?_
  · obtain ⟨p₁, _, hlen₁⟩ := h₁.exists_path_of_dist a v₁
    obtain ⟨p₂, _, hlen₂⟩ := h₂.exists_path_of_dist v₂ b
    let w₁ : (identifyGraph G₁ G₂ v₁ v₂).Walk (Sum.inl a) (Sum.inl v₁) :=
      p₁.map (identifyHom₁ G₁ G₂ v₁ v₂)
    let w₂ : (identifyGraph G₁ G₂ v₁ v₂).Walk (Sum.inl v₁) (identifyInr v₁ v₂ b) :=
      (p₂.map (identifyHom₂ G₁ G₂ v₁ v₂)).copy (identifyInr_self v₁ v₂) rfl
    let w : (identifyGraph G₁ G₂ v₁ v₂).Walk (Sum.inl a) (identifyInr v₁ v₂ b) := w₁.append w₂
    have hw := dist_le w
    have hlen_w : w.length = G₁.dist a v₁ + G₂.dist v₂ b := by
      have happ : w.length = w₁.length + w₂.length := Walk.length_append w₁ w₂
      have hm₁ : w₁.length = p₁.length := Walk.length_map (identifyHom₁ G₁ G₂ v₁ v₂) p₁
      have hc₂ : w₂.length = (p₂.map (identifyHom₂ G₁ G₂ v₁ v₂)).length := Walk.length_copy _ _ _
      have hm₂ : (p₂.map (identifyHom₂ G₁ G₂ v₁ v₂)).length = p₂.length :=
        Walk.length_map (identifyHom₂ G₁ G₂ v₁ v₂) p₂
      omega
    exact hlen_w ▸ hw
  · obtain ⟨p, hp, hlen⟩ := hconn.exists_path_of_dist (Sum.inl a) (identifyInr v₁ v₂ b)
    have hv₁_mem : (Sum.inl v₁ : IdentifyVert V₁ V₂ v₂) ∈ p.support :=
      mem_support_of_inl_to_identifyInr p
    let p_left := p.takeUntil (Sum.inl v₁) hv₁_mem
    let p_right := p.dropUntil (Sum.inl v₁) hv₁_mem
    have hp_split : p = p_left.append p_right := (p.take_spec hv₁_mem).symm
    have hp_left_path : p_left.IsPath := hp.takeUntil hv₁_mem
    have hp_right_path : p_right.IsPath := hp.dropUntil hv₁_mem
    obtain ⟨q₁, hq₁⟩ := identifyGraph_lift_path_inl hp_left_path
    obtain ⟨q₂, hq₂⟩ :=
      identifyGraph_lift_path_inr (p := p_right.copy (identifyInr_self v₁ v₂).symm rfl)
        (by simpa using hp_right_path)
    have hlen_eq : p.length = q₁.length + q₂.length := by
      have hp1 : p.length = p_left.length + p_right.length := by
        conv_lhs => rw [hp_split, Walk.length_append]
      have hl₁ : p_left.length = q₁.length := by
        have h := congrArg Walk.length hq₁
        exact h.trans (Walk.length_map (identifyHom₁ G₁ G₂ v₁ v₂) q₁)
      have hl₂ : p_right.length = q₂.length := by
        have h := congrArg Walk.length hq₂
        have hc : p_right.length = (p_right.copy (identifyInr_self v₁ v₂).symm rfl).length := by
          simp
        exact hc.trans (h.trans (Walk.length_map (identifyHom₂ G₁ G₂ v₁ v₂) q₂))
      omega
    rw [← hlen, hlen_eq]
    exact Nat.add_le_add (dist_le q₁) (dist_le q₂)
end IdentifyProps

end VertexIdentification

end Papers.arxiv_2607_25629
