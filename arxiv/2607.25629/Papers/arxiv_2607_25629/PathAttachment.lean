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
# Path Attachment and Edge-Girth Sequences

This module formalizes the path attachment operation (`def:path-attachment`, `prop:add_path`)
from Section 3.3 of *On the Realizability of Edge-Girth Sequences* (`arXiv:2607.25629`), attaching
a path of `k` edges between vertices `v` and `v'` of a graph `G` and determining its connectivity,
edge-girths, edge-girth sequence, and shortest-path distances.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2607_25629.AttachVert`, `Papers.arxiv_2607_25629.attachPath`,
  `Papers.arxiv_2607_25629.attachHom`: path attachment `Γ^k_{v,v'}(G)` on `V ⊕ Fin (k - 1)`
  (`def:path-attachment`).
* `Papers.arxiv_2607_25629.attachPath_connected`: connectivity of `attachPath G v v' k`.
* `Papers.arxiv_2607_25629.edgeGirth_attachPath_old`,
  `Papers.arxiv_2607_25629.edgeGirth_attachPath_new`,
  `Papers.arxiv_2607_25629.card_new_edges_attachPath`,
  `Papers.arxiv_2607_25629.edgeGirthSeq_attachPath`: preservation of old edge-girths, value
  `k + G.dist v v'` on the `k` new edges, and the edge-girth sequence formula (`prop:add_path`).
* `Papers.arxiv_2607_25629.finiteRealizable_add_replicate_of_dist`: realizability corollary for
  appending `k` copies of `g` from a pair at distance `g - k`.
* `Papers.arxiv_2607_25629.attachPath_dist_le_inl`,
  `Papers.arxiv_2607_25629.attachPath_dist_inl_eq`,
  `Papers.arxiv_2607_25629.attachPath_dist_inr_inl`: distance formulas in `attachPath`.

## Source correspondence

Corresponds to `main.tex` Section 3.3 (`def:path-attachment`,
`prop:add_path`) and distance calculations in Remark `rem:v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_25629

open SimpleGraph

/-! ### 1. Path attachment definition and adjacency API (`def:path-attachment`) -/

section Definition

/-- Vertex type for path attachment `Γ^k_{v,v'}(G)`: disjoint union of `V` and `k - 1` new
internal vertices (`def:path-attachment`). -/
abbrev AttachVert (V : Type*) (k : ℕ) := V ⊕ Fin (k - 1)

/-- Path attachment `Γ^k_{v,v'}(G)` obtained from `G` by attaching a path of `k` new edges
between `v` and `v'` through `k - 1` internal vertices (`def:path-attachment`). When `k = 1`
and `v ≠ v'`, a single edge `s(inl v, inl v')` is added; when `k = 2`, a single internal vertex
`inr 0` joins `inl v` and `inl v'`. -/
def attachPath {V : Type*} (G : SimpleGraph V) (v v' : V) (k : ℕ) :
    SimpleGraph (AttachVert V k) where
  Adj x y := match x, y with
    | Sum.inl a, Sum.inl b =>
        G.Adj a b ∨ (k = 1 ∧ v ≠ v' ∧ ((a = v ∧ b = v') ∨ (a = v' ∧ b = v)))
    | Sum.inl a, Sum.inr i => (i.1 = 0 ∧ a = v) ∨ (i.1 + 1 = k - 1 ∧ a = v')
    | Sum.inr i, Sum.inl a => (i.1 = 0 ∧ a = v) ∨ (i.1 + 1 = k - 1 ∧ a = v')
    | Sum.inr i, Sum.inr j => i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  symm := ⟨by
    intro x y h; cases x <;> cases y
    · rcases h with hadj | ⟨hk, hne, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact .inl hadj.symm
      · exact .inr ⟨hk, hne, .inr ⟨rfl, rfl⟩⟩
      · exact .inr ⟨hk, hne, .inl ⟨rfl, rfl⟩⟩
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    intro x h; cases x with
    | inl a =>
      rcases h with hadj | ⟨_, hne, ⟨rfl, heq⟩ | ⟨rfl, heq⟩⟩
      · exact G.loopless.irrefl a hadj
      · exact hne heq
      · exact hne heq.symm
    | inr i => rcases h with h1 | h1 <;> omega⟩

section AdjAPI

variable {V : Type*} {G : SimpleGraph V} {v v' : V} {k : ℕ}

@[simp]
lemma attachPath_adj_inl_inl (a b : V) :
    (attachPath G v v' k).Adj (Sum.inl a) (Sum.inl b) ↔
      G.Adj a b ∨ (k = 1 ∧ v ≠ v' ∧ ((a = v ∧ b = v') ∨ (a = v' ∧ b = v))) := Iff.rfl

@[simp]
lemma attachPath_adj_inl_inr (a : V) (i : Fin (k - 1)) :
    (attachPath G v v' k).Adj (Sum.inl a) (Sum.inr i) ↔
      (i.1 = 0 ∧ a = v) ∨ (i.1 + 1 = k - 1 ∧ a = v') := Iff.rfl

@[simp]
lemma attachPath_adj_inr_inl (i : Fin (k - 1)) (a : V) :
    (attachPath G v v' k).Adj (Sum.inr i) (Sum.inl a) ↔
      (i.1 = 0 ∧ a = v) ∨ (i.1 + 1 = k - 1 ∧ a = v') := Iff.rfl

@[simp]
lemma attachPath_adj_inr_inr (i j : Fin (k - 1)) :
    (attachPath G v v' k).Adj (Sum.inr i) (Sum.inr j) ↔
      i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := Iff.rfl

/-- Canonical embedding of `G` into `attachPath G v v' k`. -/
@[expose] def attachHom (G : SimpleGraph V) (v v' : V) (k : ℕ) :
    G →g attachPath G v v' k where
  toFun := Sum.inl
  map_rel' h := (attachPath_adj_inl_inl _ _).2 (.inl h)

@[simp]
lemma attachHom_apply (x : V) : attachHom G v v' k x = Sum.inl x := rfl

lemma attachHom_injective : Function.Injective (attachHom G v v' k) := Sum.inl_injective

end AdjAPI

end Definition

/-! ### 2. Edge cases and path-vertex parameterization -/

section EdgeCases

variable {V : Type*} {G : SimpleGraph V}

private lemma fin_eq_mk {n : ℕ} (a : Fin n) (m : ℕ) (h : a.1 = m) :
    a = ⟨m, h ▸ a.isLt⟩ := Fin.ext h

lemma three_le_add_dist_of_maxSeq_le [Fintype V] (hne : edgeGirthSeq G ≠ 0) {v v' : V} {k : ℕ}
    (hk_ge : maxSeq (edgeGirthSeq G) ≤ (k + G.dist v v' : ℕ∞)) : 3 ≤ k + G.dist v v' := by
  have h3 := three_le_maxSeq (isAdmissibleSeq_edgeGirthSeq G) hne
  exact Nat.cast_le.1 (by simpa [Nat.cast_add] using h3.trans hk_ge)

private lemma dist_ge_two_of_attachPath_one {v v' : V} (h3 : 3 ≤ 1 + G.dist v v') :
    2 ≤ G.dist v v' := by omega

lemma ne_and_not_adj_of_attachPath_one {v v' : V} (h3 : 3 ≤ 1 + G.dist v v') :
    v ≠ v' ∧ ¬G.Adj v v' := by
  have hd : 2 ≤ G.dist v v' := dist_ge_two_of_attachPath_one h3
  refine ⟨by rintro rfl; simp at hd, fun hadj => ?_⟩
  have hle : G.dist v v' ≤ 1 := dist_le (Walk.cons hadj Walk.nil); omega

private lemma three_le_of_attachPath_self {v : V} {k : ℕ} (h3 : 3 ≤ k + G.dist v v) : 3 ≤ k := by
  simpa using h3

lemma ne_of_attachPath_two {v v' : V} (h3 : 3 ≤ 2 + G.dist v v') : v ≠ v' := by
  rintro rfl; simp at h3

/-- The `m`-th vertex (`0 ≤ m ≤ k`) along the attached path from `v` to `v'`. -/
def attachPathVert {V : Type*} (v v' : V) (k m : ℕ) : AttachVert V k :=
  if hm0 : m = 0 then Sum.inl v
  else if hm : m < k then Sum.inr ⟨m - 1, by omega⟩
  else Sum.inl v'

lemma attachPathVert_def {V : Type*} (v v' : V) (k m : ℕ) :
    attachPathVert v v' k m =
      if hm0 : m = 0 then Sum.inl v
      else if hm : m < k then Sum.inr ⟨m - 1, by omega⟩
      else Sum.inl v' := by rfl

@[simp]
lemma attachPathVert_zero {V : Type*} (v v' : V) (k : ℕ) :
    attachPathVert v v' k 0 = Sum.inl v := by simp [attachPathVert]

@[simp]
lemma attachPathVert_self {V : Type*} (v v' : V) {k : ℕ} (hk1 : 1 ≤ k) :
    attachPathVert v v' k k = Sum.inl v' := by
  have hk0 : k ≠ 0 := by omega
  simp [attachPathVert, hk0]

lemma attachPathVert_of_pos_lt {V : Type*} (v v' : V) {k m : ℕ} (hm0 : 0 < m) (hmk : m < k) :
    attachPathVert v v' k m = Sum.inr ⟨m - 1, by omega⟩ := by
  have hm_ne : m ≠ 0 := by omega
  simp [attachPathVert, hm_ne, hmk]

private lemma attachPathVert_eq_of_lt {v v' : V} {k p q : ℕ} (hpq : p < q) (hqk : q ≤ k)
    (heq : attachPathVert v v' k p = attachPathVert v v' k q) :
    p = 0 ∧ q = k ∧ v = v' := by
  rcases eq_or_ne p 0 with rfl | hp0
  · rcases eq_or_lt_of_le hqk with rfl | hq_lt
    · refine ⟨rfl, rfl, ?_⟩
      rw [attachPathVert_zero, attachPathVert_self v v' (by omega)] at heq
      exact Sum.inl.inj heq
    · rw [attachPathVert_zero, attachPathVert_of_pos_lt v v' hpq hq_lt] at heq
      exact absurd heq Sum.inl_ne_inr
  · rw [attachPathVert_of_pos_lt v v' (by omega) (by omega)] at heq
    rcases eq_or_lt_of_le hqk with rfl | hq_lt
    · rw [attachPathVert_self v v' (by omega)] at heq; exact absurd heq Sum.inr_ne_inl
    · rw [attachPathVert_of_pos_lt v v' (by omega) hq_lt] at heq
      have hv := Fin.val_eq_of_eq (Sum.inr.inj heq); dsimp at hv; omega

/-- The `m`-th edge (`m : Fin k`) of the attached path. -/
def attachNewEdge {V : Type*} (v v' : V) (k : ℕ) (m : Fin k) : Sym2 (AttachVert V k) :=
  s(attachPathVert v v' k m.1, attachPathVert v v' k (m.1 + 1))

lemma attachNewEdge_def {V : Type*} (v v' : V) (k : ℕ) (m : Fin k) :
    attachNewEdge v v' k m = s(attachPathVert v v' k m.1, attachPathVert v v' k (m.1 + 1)) := by
  rfl

private lemma attachNewEdge_one {v v' : V} (m : Fin 1) :
    attachNewEdge v v' 1 m = s(Sum.inl v, Sum.inl v') := by
  rw [Fin.eq_zero m]; simp [attachNewEdge]

private lemma attachNewEdge_zero_of_two_le {v v' : V} {k : ℕ} (hk2 : 2 ≤ k) :
    attachNewEdge v v' k ⟨0, by omega⟩ = s(Sum.inl v, Sum.inr ⟨0, by omega⟩) := by
  simp [attachNewEdge, attachPathVert_of_pos_lt v v' (by omega : 0 < 1) (by omega : 1 < k)]

private lemma attachNewEdge_last_of_two_le {v v' : V} {k : ℕ} (hk2 : 2 ≤ k) :
    attachNewEdge v v' k ⟨k - 1, by omega⟩ = s(Sum.inr ⟨k - 2, by omega⟩, Sum.inl v') := by
  rw [attachNewEdge_def]; dsimp
  rw [attachPathVert_of_pos_lt v v' (by omega : 0 < k - 1) (by omega : k - 1 < k),
    show k - 1 + 1 = k by omega, attachPathVert_self v v' (by omega : 1 ≤ k)]
  congr 2

private lemma attachNewEdge_mid {v v' : V} {k j : ℕ} (hj0 : 0 < j) (hj1 : j + 1 < k) :
    attachNewEdge v v' k ⟨j, by omega⟩ =
      s(Sum.inr ⟨j - 1, by omega⟩, Sum.inr ⟨j, by omega⟩) := by
  rw [attachNewEdge_def]; dsimp
  rw [attachPathVert_of_pos_lt v v' hj0 (by omega : j < k),
    attachPathVert_of_pos_lt v v' (by omega : 0 < j + 1) hj1]
  congr 2

private lemma attachNewEdge_has_inr {v v' : V} {k : ℕ} (hk2 : 2 ≤ k) (m : Fin k) :
    ∃ i : Fin (k - 1), Sum.inr i ∈ attachNewEdge v v' k m := by
  rcases eq_or_ne m.1 0 with hm0 | hm_pos
  · exact ⟨⟨0, by omega⟩, by
      rw [fin_eq_mk m 0 hm0, attachNewEdge_zero_of_two_le hk2]; simp⟩
  · exact ⟨⟨m.1 - 1, by omega⟩, by
      rw [attachNewEdge_def, attachPathVert_of_pos_lt v v' (by omega : 0 < m.1) m.isLt]
      exact Sym2.mem_mk_left _ _⟩

private lemma attachNewEdge_injective_aux (v v' : V) (k : ℕ) (hk2 : k = 2 → v ≠ v') :
    Function.Injective (attachNewEdge v v' k) := by
  intro a b hab
  have hle : ∀ {x y : Fin k}, attachNewEdge v v' k x = attachNewEdge v v' k y → x.1 ≤ y.1 := by
    intro x y hxy
    have hx := x.isLt; have hy := y.isLt
    by_contra hlt; have hyx : y.1 < x.1 := by omega
    rw [attachNewEdge_def, attachNewEdge_def, Sym2.eq_iff] at hxy
    rcases hxy with ⟨h1, _⟩ | ⟨h1, h2⟩
    · have h := attachPathVert_eq_of_lt hyx (Nat.le_of_lt hx) h1.symm; omega
    · have h2' := attachPathVert_eq_of_lt (by omega : y.1 < x.1 + 1) hx h2.symm
      rcases eq_or_lt_of_le (by omega : y.1 + 1 ≤ x.1) with heq | hlt'
      · exact hk2 (by omega) h2'.2.2
      · have h1' := attachPathVert_eq_of_lt hlt' (Nat.le_of_lt hx) h1.symm; omega
  exact Fin.ext (le_antisymm (hle hab) (hle hab.symm))

lemma attachNewEdge_injective {v v' : V} {k : ℕ} (h3 : 3 ≤ k + G.dist v v') :
    Function.Injective (attachNewEdge v v' k) :=
  attachNewEdge_injective_aux v v' k (fun hk => ne_of_attachPath_two (hk ▸ h3))

lemma attachNewEdge_mem_edgeSet {v v' : V} {k : ℕ} (h3 : 3 ≤ k + G.dist v v') (m : Fin k) :
    attachNewEdge v v' k m ∈ (attachPath G v v' k).edgeSet := by
  have hm := m.isLt
  rcases eq_or_ne k 1 with rfl | hk1
  · rw [attachNewEdge_one m, mem_edgeSet, attachPath_adj_inl_inl]
    exact .inr ⟨rfl, (ne_and_not_adj_of_attachPath_one h3).1, .inl ⟨rfl, rfl⟩⟩
  · have hk2 : 2 ≤ k := by omega
    rcases eq_or_ne m.1 0 with hm0 | hm_pos
    · rw [fin_eq_mk m 0 hm0, attachNewEdge_zero_of_two_le hk2,
        mem_edgeSet, attachPath_adj_inl_inr]
      exact .inl ⟨rfl, rfl⟩
    · rcases eq_or_ne (m.1 + 1) k with hm_end | hm_mid
      · rw [fin_eq_mk m (k - 1) (by omega), attachNewEdge_last_of_two_le hk2,
          mem_edgeSet, attachPath_adj_inr_inl]
        exact .inr ⟨by dsimp; omega, rfl⟩
      · rw [fin_eq_mk m m.1 rfl, attachNewEdge_mid (by omega : 0 < m.1) (by omega : m.1 + 1 < k),
          mem_edgeSet, attachPath_adj_inr_inr]
        exact .inl (by dsimp; omega)

lemma attachNewEdge_not_mem_old {v v' : V} {k : ℕ} (h3 : 3 ≤ k + G.dist v v')
    (m : Fin k) {e' : Sym2 V} (he' : e' ∈ G.edgeSet) :
    Sym2.map Sum.inl e' ≠ attachNewEdge v v' k m := by
  intro heq
  induction e' using Sym2.ind with
  | _ a b =>
    have hab : G.Adj a b := he'
    rcases eq_or_ne k 1 with rfl | hk1
    · rw [attachNewEdge_one m, Sym2.map_mk] at heq
      have hnot := (ne_and_not_adj_of_attachPath_one h3).2
      rcases Sym2.eq_iff.1 heq with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
        rw [Sum.inl.inj ha, Sum.inl.inj hb] at hab
      · exact hnot hab
      · exact hnot hab.symm
    · have hk2 : 2 ≤ k := by have := m.isLt; omega
      obtain ⟨i, hi⟩ := attachNewEdge_has_inr hk2 m (v := v) (v' := v')
      rw [← heq] at hi; simp at hi

private lemma sym2_inr_eq_newEdge {v v' : V} {k : ℕ} {i j : Fin (k - 1)} (hk3 : 3 ≤ k)
    (hij : i.1 + 1 = j.1) :
    s(Sum.inr i, Sum.inr j) = attachNewEdge v v' k ⟨j.1, by have := j.isLt; omega⟩ := by
  have hj_lt := j.isLt
  rw [attachNewEdge_mid (by omega : 0 < j.1) (by omega : j.1 + 1 < k)]
  exact congr_arg₂ (fun x y => s(x, y))
    (congrArg Sum.inr (Fin.ext (by dsimp; omega))) (congrArg Sum.inr (Fin.ext rfl))

private lemma attachPath_adj_iff_old_or_new {v v' : V} {k : ℕ} (hk1 : 1 ≤ k)
    {x y : AttachVert V k} (hadj : (attachPath G v v' k).Adj x y) :
    (∃ a b : V, x = Sum.inl a ∧ y = Sum.inl b ∧ G.Adj a b) ∨
      ∃ m : Fin k, s(x, y) = attachNewEdge v v' k m := by
  cases x <;> cases y
  · rw [attachPath_adj_inl_inl] at hadj
    rcases hadj with hab | ⟨rfl, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact .inl ⟨_, _, rfl, rfl, hab⟩
    · exact .inr ⟨⟨0, hk1⟩, (attachNewEdge_one ⟨0, hk1⟩).symm⟩
    · exact .inr ⟨⟨0, hk1⟩, by rw [attachNewEdge_one ⟨0, hk1⟩, Sym2.eq_swap]⟩
  · rename_i a i; have hi_lt := i.isLt; have hk2 : 2 ≤ k := by omega
    rw [attachPath_adj_inl_inr] at hadj
    rcases hadj with ⟨hi0, rfl⟩ | ⟨hi_end, rfl⟩
    · exact .inr ⟨⟨0, by omega⟩, by rw [fin_eq_mk i 0 hi0, attachNewEdge_zero_of_two_le hk2]⟩
    · exact .inr ⟨⟨k - 1, by omega⟩, by
        rw [attachNewEdge_last_of_two_le hk2, Sym2.eq_swap (a := Sum.inl a)]
        exact congr_arg₂ (fun x y => s(x, y))
          (congrArg Sum.inr (Fin.ext (by dsimp; omega))) rfl⟩
  · rename_i i b; have hi_lt := i.isLt; have hk2 : 2 ≤ k := by omega
    rw [attachPath_adj_inr_inl] at hadj
    rcases hadj with ⟨hi0, rfl⟩ | ⟨hi_end, rfl⟩
    · exact .inr ⟨⟨0, by omega⟩, by
        rw [fin_eq_mk i 0 hi0, attachNewEdge_zero_of_two_le hk2, Sym2.eq_swap]⟩
    · exact .inr ⟨⟨k - 1, by omega⟩, by
        rw [attachNewEdge_last_of_two_le hk2]
        exact congr_arg₂ (fun x y => s(x, y))
          (congrArg Sum.inr (Fin.ext (by dsimp; omega))) rfl⟩
  · rename_i i j; have hi_lt := i.isLt; have hj_lt := j.isLt
    rw [attachPath_adj_inr_inr] at hadj
    have hk3 : 3 ≤ k := by omega
    rcases hadj with hij | hji
    · exact .inr ⟨⟨j.1, by omega⟩, sym2_inr_eq_newEdge hk3 hij⟩
    · exact .inr ⟨⟨i.1, by omega⟩, by rw [Sym2.eq_swap]; exact sym2_inr_eq_newEdge hk3 hji⟩

end EdgeCases

/-! ### 3. Connectivity and edge-partition (`prop:add_path`) -/

section ConnectivityAndEdges

variable {V : Type*} {G : SimpleGraph V}

private lemma walk_copy_cons {W : Type*} {H : SimpleGraph W} {u u' v v' w : W}
    (hu : u = u') (hv : v = v') (h : H.Adj u w) (p : H.Walk w v) :
    (Walk.cons h p).copy hu hv = Walk.cons (hu ▸ h) (p.copy rfl hv) := by subst hu hv; rfl

private def mapAttachWalk {v v' : V} {k : ℕ} {a b : V} (p : G.Walk a b) :
    (attachPath G v v' k).Walk (Sum.inl a) (Sum.inl b) :=
  (p.map (attachHom G v v' k)).copy (attachHom_apply a) (attachHom_apply b)

private lemma mapAttachWalk_cons {v v' : V} {k : ℕ} {a c b : V} (h : G.Adj a c)
    (p : G.Walk c b) :
    mapAttachWalk (v := v) (v' := v') (k := k) (Walk.cons h p) =
      Walk.cons ((attachPath_adj_inl_inl a c).2 (.inl h))
        (mapAttachWalk (v := v) (v' := v') (k := k) p) := by
  rw [mapAttachWalk, Walk.map_cons, walk_copy_cons]; rfl

private lemma mapAttachWalk_length {v v' : V} {k : ℕ} {a b : V} (p : G.Walk a b) :
    (mapAttachWalk (v := v) (v' := v') (k := k) p).length = p.length := by
  rw [mapAttachWalk, Walk.length_copy, Walk.length_map]

private lemma mapAttachWalk_edges {v v' : V} {k : ℕ} {a b : V} (p : G.Walk a b) :
    (mapAttachWalk (v := v) (v' := v') (k := k) p).edges =
      p.edges.map (Sym2.map Sum.inl) := by
  rw [mapAttachWalk, Walk.edges_copy, Walk.edges_map]; rfl

private lemma mapAttachWalk_support {v v' : V} {k : ℕ} {a b : V} (p : G.Walk a b) :
    (mapAttachWalk (v := v) (v' := v') (k := k) p).support = p.support.map Sum.inl := by
  rw [mapAttachWalk, Walk.support_copy, Walk.support_map]; rfl

private lemma mapAttachWalk_isPath_iff {v v' : V} {k : ℕ} {a b : V} (p : G.Walk a b) :
    (mapAttachWalk (v := v) (v' := v') (k := k) p).IsPath ↔ p.IsPath := by
  rw [mapAttachWalk, Walk.isPath_copy, Walk.isPath_map_iff_of_injective attachHom_injective]

private lemma mapAttachWalk_isCycle_iff {v v' : V} {k : ℕ} {a : V} (p : G.Walk a a) :
    (mapAttachWalk (v := v) (v' := v') (k := k) p).IsCycle ↔ p.IsCycle := by
  rw [mapAttachWalk, Walk.isCycle_copy, Walk.isCycle_map_iff_of_injective attachHom_injective]

private def inrWalkPrefix (G : SimpleGraph V) (v v' : V) (k : ℕ) :
    ∀ (m : ℕ) (hm : m < k - 1), (attachPath G v v' k).Walk (Sum.inl v) (Sum.inr ⟨m, hm⟩)
  | 0, hm => Walk.cons ((attachPath_adj_inl_inr v ⟨0, hm⟩).2 (.inl ⟨rfl, rfl⟩)) Walk.nil
  | m + 1, hm =>
    (inrWalkPrefix G v v' k m (by omega)).concat
      ((attachPath_adj_inr_inr ⟨m, by omega⟩ ⟨m + 1, hm⟩).2 (.inl rfl))

private lemma inrWalkPrefix_length (G : SimpleGraph V) (v v' : V) (k : ℕ) :
    ∀ (m : ℕ) (hm : m < k - 1), (inrWalkPrefix G v v' k m hm).length = m + 1
  | 0, _ => rfl
  | m + 1, hm => by
    rw [inrWalkPrefix, Walk.length_concat, inrWalkPrefix_length G v v' k m (by omega)]

/-- Attaching a path preserves connectivity (`def:path-attachment`, `prop:add_path`). -/
theorem attachPath_connected (hconn : G.Connected) (v v' : V) (k : ℕ) :
    (attachPath G v v' k).Connected := by
  refine (connected_iff_exists_forall_reachable _).2 ⟨Sum.inl v, fun x => ?_⟩
  cases x with
  | inl a => exact (hconn.preconnected v a).map (attachHom G v v' k)
  | inr i => exact ⟨inrWalkPrefix G v v' k i.1 i.2⟩

/-- The edge finset of `attachPath G v v' k` decomposes as the disjoint union of the embedded
edges of `G` and the `k` new edges `attachNewEdge v v' k` (`prop:add_path`). -/
theorem attachPath_edgeFinset_eq_disjUnion [Fintype G.edgeSet]
    {v v' : V} {k : ℕ} [Fintype (attachPath G v v' k).edgeSet]
    (hk1 : 1 ≤ k) (h3 : 3 ≤ k + G.dist v v') :
    let fOld : Sym2 V ↪ Sym2 (AttachVert V k) := Function.Embedding.inl.sym2Map
    let fNew : Fin k ↪ Sym2 (AttachVert V k) :=
      ⟨attachNewEdge v v' k, attachNewEdge_injective (G := G) h3⟩
    ∃ hdisj : Disjoint (G.edgeFinset.map fOld) (Finset.univ.map fNew),
      (attachPath G v v' k).edgeFinset =
        (G.edgeFinset.map fOld).disjUnion (Finset.univ.map fNew) hdisj := by
  classical
  intro fOld fNew
  have hdisj : Disjoint (G.edgeFinset.map fOld) (Finset.univ.map fNew) := by
    rw [Finset.disjoint_left]; intro e heOld heNew
    rw [Finset.mem_map] at heOld heNew
    obtain ⟨e', he', rfl⟩ := heOld; obtain ⟨m, _, heq⟩ := heNew
    exact attachNewEdge_not_mem_old h3 m (mem_edgeFinset.1 he') heq.symm
  refine ⟨hdisj, ?_⟩
  ext e
  rw [Finset.disjUnion_eq_union, Finset.mem_union, mem_edgeFinset,
    Finset.mem_map, Finset.mem_map]
  induction e using Sym2.ind with
  | _ x y =>
    rw [mem_edgeSet]; constructor
    · intro he
      rcases attachPath_adj_iff_old_or_new hk1 he with ⟨a, b, rfl, rfl, hab⟩ | ⟨m, hm⟩
      · exact .inl ⟨s(a, b), mem_edgeFinset.2 hab, rfl⟩
      · exact .inr ⟨m, Finset.mem_univ m, hm.symm⟩
    · rintro (⟨e', he', heq⟩ | ⟨m, _, heq⟩)
      · rw [← mem_edgeSet, ← heq]
        exact (attachHom G v v' k).map_mem_edgeSet (mem_edgeFinset.1 he')
      · rw [← mem_edgeSet, ← heq]; exact attachNewEdge_mem_edgeSet h3 m

/-- There are exactly `k` new edges in `attachPath G v v' k` (`prop:add_path`). -/
theorem card_new_edges_attachPath [DecidableEq V] [Fintype G.edgeSet]
    {v v' : V} {k : ℕ} [Fintype (attachPath G v v' k).edgeSet]
    (hk1 : 1 ≤ k) (h3 : 3 ≤ k + G.dist v v') :
    let fOld : Sym2 V ↪ Sym2 (AttachVert V k) := Function.Embedding.inl.sym2Map
    ((attachPath G v v' k).edgeFinset \ G.edgeFinset.map fOld).card = k := by
  intro fOld
  obtain ⟨hdisj, hunion⟩ := attachPath_edgeFinset_eq_disjUnion (G := G) hk1 h3
  rw [hunion, Finset.disjUnion_eq_union, Finset.union_sdiff_cancel_left hdisj,
    Finset.card_map, Finset.card_fin]

end ConnectivityAndEdges

/-! ### 4. Attached-path walks, cycle lifting, and cycle-length lower bound -/

section CycleAnalysis

variable {V : Type*} {G : SimpleGraph V}

private def inrWalkSuffixAux (G : SimpleGraph V) (v v' : V) (k : ℕ) :
    ∀ (d m : ℕ) (h : m + d + 1 = k - 1),
      (attachPath G v v' k).Walk (Sum.inr ⟨m, by omega⟩) (Sum.inl v')
  | 0, m, h =>
    Walk.cons ((attachPath_adj_inr_inl ⟨m, by omega⟩ v').2 (.inr ⟨by omega, rfl⟩)) Walk.nil
  | d + 1, m, h =>
    Walk.cons ((attachPath_adj_inr_inr ⟨m, by omega⟩ ⟨m + 1, by omega⟩).2 (.inl rfl))
      (inrWalkSuffixAux G v v' k d (m + 1) (by omega))

private lemma inrWalkSuffixAux_length (G : SimpleGraph V) (v v' : V) (k : ℕ) :
    ∀ (d m : ℕ) (h : m + d + 1 = k - 1), (inrWalkSuffixAux G v v' k d m h).length = d + 1
  | 0, _, _ => rfl
  | d + 1, m, h => by
    rw [inrWalkSuffixAux, Walk.length_cons,
      inrWalkSuffixAux_length G v v' k d (m + 1) (by omega)]

private lemma inrWalkSuffixAux_support_mem (G : SimpleGraph V) (v v' : V) (k : ℕ) :
    ∀ (d m : ℕ) (h : m + d + 1 = k - 1) {z : AttachVert V k},
      z ∈ (inrWalkSuffixAux G v v' k d m h).support →
      z = Sum.inl v' ∨ ∃ j : Fin (k - 1), m ≤ j.1 ∧ z = Sum.inr j
  | 0, m, h, z, hz => by
    simp only [inrWalkSuffixAux, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact .inr ⟨⟨m, by omega⟩, le_rfl, rfl⟩
    · exact .inl rfl
  | d + 1, m, h, z, hz => by
    rw [inrWalkSuffixAux, Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact .inr ⟨⟨m, by omega⟩, le_rfl, rfl⟩
    · rcases inrWalkSuffixAux_support_mem G v v' k d (m + 1) (by omega) hz' with
        h_inl | ⟨j, hj, hjz⟩
      · exact .inl h_inl
      · exact .inr ⟨j, by omega, hjz⟩

private lemma inrWalkSuffixAux_isPath (G : SimpleGraph V) (v v' : V) (k : ℕ) :
    ∀ (d m : ℕ) (h : m + d + 1 = k - 1), (inrWalkSuffixAux G v v' k d m h).IsPath
  | 0, m, h => Walk.IsPath.cons Walk.IsPath.nil (by simp)
  | d + 1, m, h => by
    refine Walk.IsPath.cons (inrWalkSuffixAux_isPath G v v' k d (m + 1) (by omega)) ?_
    intro hmem
    rcases inrWalkSuffixAux_support_mem G v v' k d (m + 1) (by omega) hmem with
      h_inl | ⟨j, hj, hjz⟩
    · exact Sum.inr_ne_inl h_inl
    · have hv := Fin.val_eq_of_eq (Sum.inr.inj hjz); dsimp at hv; omega

private lemma attachNewEdge_mem_inrWalkSuffixAux (G : SimpleGraph V) (v v' : V) (k : ℕ) :
    ∀ (d m : ℕ) (h : m + d + 1 = k - 1) (j : Fin k),
      m + 1 ≤ j.1 → attachNewEdge v v' k j ∈ (inrWalkSuffixAux G v v' k d m h).edges
  | 0, m, h, j, hj => by
    have hk2 : 2 ≤ k := by omega
    have heq : s(Sum.inr (⟨m, by omega⟩ : Fin (k - 1)), Sum.inl v') = attachNewEdge v v' k j := by
      rw [fin_eq_mk j (k - 1) (by omega), attachNewEdge_last_of_two_le hk2]
      exact congr_arg₂ (fun x y => s(x, y)) (congrArg Sum.inr (Fin.ext (by dsimp; omega))) rfl
    rw [inrWalkSuffixAux, Walk.edges_cons, List.mem_cons]; exact .inl heq.symm
  | d + 1, m, h, j, hj => by
    rw [inrWalkSuffixAux, Walk.edges_cons, List.mem_cons]
    rcases eq_or_lt_of_le hj with hj_eq | hj_gt
    · have hk3 : 3 ≤ k := by omega
      have heq := sym2_inr_eq_newEdge (v := v) (v' := v') (i := ⟨m, by omega⟩)
        (j := ⟨m + 1, by omega⟩) hk3 rfl
      rw [← fin_eq_mk j (m + 1) (by omega)] at heq
      exact .inl heq.symm
    · exact .inr (attachNewEdge_mem_inrWalkSuffixAux G v v' k d (m + 1) (by omega) j hj_gt)

private lemma inrWalkSuffixAux_edges_pos (G : SimpleGraph V) (v v' : V) (k : ℕ) :
    ∀ (d m : ℕ) (h : m + d + 1 = k - 1) {e : Sym2 (AttachVert V k)},
      e ∈ (inrWalkSuffixAux G v v' k d m h).edges →
      ∃ j : Fin k, m + 1 ≤ j.1 ∧ e = attachNewEdge v v' k j
  | 0, m, h, e, he => by
    have hk2 : 2 ≤ k := by omega
    simp only [inrWalkSuffixAux, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false] at he
    subst he
    refine ⟨⟨k - 1, by omega⟩, by dsimp; omega, ?_⟩
    rw [attachNewEdge_last_of_two_le hk2]
    exact congr_arg₂ (fun x y => s(x, y)) (congrArg Sum.inr (Fin.ext (by dsimp; omega))) rfl
  | d + 1, m, h, e, he => by
    have hk3 : 3 ≤ k := by omega
    rw [inrWalkSuffixAux, Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | he'
    · exact ⟨⟨m + 1, by omega⟩, le_rfl, sym2_inr_eq_newEdge hk3 rfl⟩
    · obtain ⟨j, hj, heq⟩ := inrWalkSuffixAux_edges_pos G v v' k d (m + 1) (by omega) he'
      exact ⟨j, by omega, heq⟩

private def attachWalk (G : SimpleGraph V) (v v' : V) (k : ℕ) (hk1 : 1 ≤ k)
    (h1_ne : k = 1 → v ≠ v') : (attachPath G v v' k).Walk (Sum.inl v) (Sum.inl v') :=
  if hk : k = 1 then
    Walk.cons ((attachPath_adj_inl_inl v v').2 (.inr ⟨hk, h1_ne hk, .inl ⟨rfl, rfl⟩⟩)) Walk.nil
  else
    Walk.cons ((attachPath_adj_inl_inr v ⟨0, by omega⟩).2 (.inl ⟨rfl, rfl⟩))
      (inrWalkSuffixAux G v v' k (k - 2) 0 (by omega))

private lemma attachWalk_length (G : SimpleGraph V) (v v' : V) (k : ℕ) (hk1 : 1 ≤ k)
    (h1_ne : k = 1 → v ≠ v') : (attachWalk G v v' k hk1 h1_ne).length = k := by
  rw [attachWalk]; split_ifs with hk
  · simp [hk]
  · rw [Walk.length_cons, inrWalkSuffixAux_length]; omega

private lemma attachNewEdge_mem_attachWalk (G : SimpleGraph V) (v v' : V) (k : ℕ) (hk1 : 1 ≤ k)
    (h1_ne : k = 1 → v ≠ v') (m : Fin k) :
    attachNewEdge v v' k m ∈ (attachWalk G v v' k hk1 h1_ne).edges := by
  rw [attachWalk]; split_ifs with hk
  · subst hk; rw [attachNewEdge_one m]; simp
  · have hk2 : 2 ≤ k := by omega
    rw [Walk.edges_cons, List.mem_cons]
    rcases eq_or_ne m.1 0 with hm0 | hm_pos
    · exact .inl (by rw [fin_eq_mk m 0 hm0, attachNewEdge_zero_of_two_le hk2])
    · exact .inr (attachNewEdge_mem_inrWalkSuffixAux G v v' k (k - 2) 0 (by omega) m (by omega))

private lemma attachWalk_isCycle_of_self (G : SimpleGraph V) (v : V) (k : ℕ) (hk3 : 3 ≤ k) :
    (attachWalk G v v k (by omega) (fun hk => by omega)).IsCycle := by
  have hk_ne : k ≠ 1 := by omega
  simp only [attachWalk, hk_ne, ↓reduceDIte, Walk.cons_isCycle_iff]
  refine ⟨inrWalkSuffixAux_isPath G v v k (k - 2) 0 (by omega), fun hmem => ?_⟩
  obtain ⟨j, hj, heq⟩ := inrWalkSuffixAux_edges_pos G v v k (k - 2) 0 (by omega) hmem
  rw [← attachNewEdge_zero_of_two_le (v := v) (v' := v) (by omega : 2 ≤ k)] at heq
  have hv := Fin.val_eq_of_eq (attachNewEdge_injective_aux v v k (fun h => by omega) heq)
  dsimp at hv; omega

private lemma lift_walk_of_no_newEdge {v v' : V} {k : ℕ} (hk1 : 1 ≤ k) :
    ∀ {x y : AttachVert V k} (W : (attachPath G v v' k).Walk x y)
      (a b : V) (ha : x = Sum.inl a) (hb : y = Sum.inl b),
      (∀ m : Fin k, attachNewEdge v v' k m ∉ W.edges) →
      ∃ WG : G.Walk a b, W.copy ha hb = mapAttachWalk (v := v) (v' := v') (k := k) WG := by
  intro x y W; induction W with
  | nil =>
    intro a b ha hb _; obtain rfl : a = b := Sum.inl.inj (ha.symm.trans hb)
    subst ha; exact ⟨Walk.nil, rfl⟩
  | @cons x z y hadj W' ih =>
    intro a b ha hb hno
    rcases attachPath_adj_iff_old_or_new hk1 hadj with ⟨a', c, hxa', hzc, hadjG⟩ | ⟨m, hm⟩
    · subst ha; obtain rfl : a' = a := Sum.inl.inj hxa'.symm
      have hno' : ∀ m : Fin k, attachNewEdge v v' k m ∉ W'.edges := fun m hm' =>
        hno m (by rw [Walk.edges_cons]; exact List.mem_cons_of_mem _ hm')
      obtain ⟨W'G, hW'G⟩ := ih c b hzc hb hno'
      subst hb hzc; refine ⟨Walk.cons hadjG W'G, ?_⟩
      rw [Walk.copy_rfl_rfl, mapAttachWalk_cons, ← hW'G, Walk.copy_rfl_rfl]
    · exact absurd hm (fun heq =>
        hno m (by rw [Walk.edges_cons, List.mem_cons]; exact .inl heq.symm))

private lemma cycle_getVert_one_or_last {W : Type*} {H : SimpleGraph W} {u v : W}
    {C : H.Walk u u} (hC : C.IsCycle) (he : s(u, v) ∈ C.edges) (huv : u ≠ v) :
    C.getVert 1 = v ∨ C.getVert (C.length - 1) = v := by
  have h3 := hC.three_le_length
  obtain ⟨i, hi, hei⟩ := List.mem_iff_getElem.1 he
  have hi_lt : i < C.length := by simpa using hi
  have hget : C.edges[i]'hi = s(C.getVert i, C.getVert (i + 1)) := by simp [Walk.getElem_edges]
  rw [hget] at hei
  have hu_eq : u = C.getVert i ∨ u = C.getVert (i + 1) := by
    have hmem : u ∈ s(C.getVert i, C.getVert (i + 1)) := hei ▸ Sym2.mem_mk_left _ _
    simpa [Sym2.mem_iff] using hmem
  rcases hu_eq with hu_i | hu_i1
  · have hi0 : i = 0 := by
      rcases (hC.getVert_endpoint_iff (by omega : i ≤ C.length)).mp hu_i.symm with rfl | hlen
      · rfl
      · omega
    subst hi0; rw [Walk.getVert_zero] at hei
    rcases Sym2.eq_iff.mp hei.symm with ⟨_, hb1⟩ | ⟨_, hba⟩
    · exact .inl hb1.symm
    · exact absurd hba.symm huv
  · have hi1 : i + 1 = C.length := by
      rcases (hC.getVert_endpoint_iff (by omega : i + 1 ≤ C.length)).mp hu_i1.symm with h0 | hlen
      · omega
      · exact hlen
    have : i = C.length - 1 := by omega
    subst this; rw [hi1, Walk.getVert_length] at hei
    rcases Sym2.eq_iff.mp hei.symm with ⟨_, hba⟩ | ⟨_, hb1⟩
    · exact absurd hba.symm huv
    · exact .inr hb1.symm

private lemma cycle_orient_from_vertex {W : Type*} {H : SimpleGraph W}
    {u x y : W} {C : H.Walk u u} (hC : C.IsCycle) (hx : x ∈ C.support)
    (he : s(x, y) ∈ C.edges) (hxy : x ≠ y) :
    ∃ C' : H.Walk x x, C'.IsCycle ∧ C'.length = C.length ∧ C'.getVert 1 = y ∧
      (∀ e : Sym2 W, e ∈ C.edges → e ∈ C'.edges) := by
  classical
  let C₁ := C.rotate x hx; have hC₁ : C₁.IsCycle := hC.rotate hx
  have he₁ : s(x, y) ∈ C₁.edges := (C.rotate_edges x hx).mem_iff.mpr he
  have hlen₁ : C₁.length = C.length := C.length_rotate x hx
  have hcases := cycle_getVert_one_or_last hC₁ he₁ hxy
  refine ⟨if C₁.getVert 1 = y then C₁ else C₁.reverse, ?_, ?_, ?_, ?_⟩
  · split_ifs <;> [exact hC₁; exact hC₁.reverse]
  · rw [← hlen₁]; split_ifs <;> [rfl; exact Walk.length_reverse _]
  · split_ifs with h
    · exact h
    · rw [Walk.getVert_reverse]; exact hcases.resolve_left h
  · intro e heC
    have he1 := (C.rotate_edges x hx).mem_iff.mpr heC
    split_ifs <;> [exact he1; simpa using he1]

private def prevVert (V : Type*) (v : V) (k : ℕ) (i : Fin (k - 1)) : AttachVert V k :=
  if i.1 = 0 then Sum.inl v else Sum.inr ⟨i.1 - 1, by have := i.isLt; omega⟩

private def nextVert (V : Type*) (v' : V) (k : ℕ) (i : Fin (k - 1)) : AttachVert V k :=
  if h : i.1 + 1 = k - 1 then Sum.inl v' else Sum.inr ⟨i.1 + 1, by have := i.isLt; omega⟩

private lemma attachPath_adj_inr_iff {v v' : V} {k : ℕ} (i : Fin (k - 1))
    (z : AttachVert V k) :
    (attachPath G v v' k).Adj (Sum.inr i) z ↔
      z = prevVert V v k i ∨ z = nextVert V v' k i := by
  have hi := i.isLt
  cases z with
  | inl x =>
    rw [attachPath_adj_inr_inl]; constructor
    · rintro (⟨hi0, rfl⟩ | ⟨hi_end, rfl⟩)
      · exact .inl (by simp [prevVert, hi0])
      · exact .inr (by simp [nextVert, hi_end])
    · rintro (h | h)
      · rcases eq_or_ne i.1 0 with hi0 | hi0
        · simp only [prevVert, hi0, ↓reduceIte, Sum.inl.injEq] at h; exact .inl ⟨hi0, h⟩
        · simp only [prevVert, hi0, ↓reduceIte] at h; exact absurd h Sum.inl_ne_inr
      · rcases eq_or_ne (i.1 + 1) (k - 1) with hi_end | hi_end
        · simp only [nextVert, hi_end, ↓reduceDIte, Sum.inl.injEq] at h
          exact .inr ⟨hi_end, h⟩
        · simp only [nextVert, hi_end, ↓reduceDIte] at h; exact absurd h Sum.inl_ne_inr
  | inr j =>
    have hj := j.isLt; rw [attachPath_adj_inr_inr]; constructor
    · rintro (hij | hji)
      · refine .inr ?_; have hne : i.1 + 1 ≠ k - 1 := by omega
        simp only [nextVert, hne, ↓reduceDIte, Sum.inr.injEq]; exact Fin.ext (by dsimp; omega)
      · refine .inl ?_; have hne : i.1 ≠ 0 := by omega
        simp only [prevVert, hne, ↓reduceIte, Sum.inr.injEq]; exact Fin.ext (by dsimp; omega)
    · rintro (h | h)
      · rcases eq_or_ne i.1 0 with hi0 | hi0
        · simp only [prevVert, hi0, ↓reduceIte] at h; exact absurd h Sum.inr_ne_inl
        · simp only [prevVert, hi0, ↓reduceIte, Sum.inr.injEq] at h
          have hv := Fin.val_eq_of_eq h; dsimp at hv; exact .inr (by omega)
      · rcases eq_or_ne (i.1 + 1) (k - 1) with hi_end | hi_end
        · simp only [nextVert, hi_end, ↓reduceDIte] at h; exact absurd h Sum.inr_ne_inl
        · simp only [nextVert, hi_end, ↓reduceDIte, Sum.inr.injEq] at h
          have hv := Fin.val_eq_of_eq h; dsimp at hv; exact .inl (by omega)

private lemma s_inr_prevVert {v v' : V} {k : ℕ} (i : Fin (k - 1)) :
    s(Sum.inr i, prevVert V v k i) = attachNewEdge v v' k ⟨i.1, by have := i.isLt; omega⟩ := by
  have hi := i.isLt; have hk2 : 2 ≤ k := by omega
  simp only [prevVert]; split_ifs with hi0
  · have hm' : (⟨i.1, by omega⟩ : Fin k) = ⟨0, by omega⟩ := Fin.ext (by dsimp; exact hi0)
    rw [hm', attachNewEdge_zero_of_two_le hk2, Sym2.eq_swap (a := Sum.inl v)]
    exact congr_arg₂ (fun x y => s(x, y)) (congrArg Sum.inr (Fin.ext (by dsimp; omega))) rfl
  · rw [attachNewEdge_mid (by omega : 0 < i.1) (by omega : i.1 + 1 < k),
      Sym2.eq_swap (a := Sum.inr i)]

private lemma s_inr_nextVert {v v' : V} {k : ℕ} (i : Fin (k - 1)) :
    s(Sum.inr i, nextVert V v' k i) =
      attachNewEdge v v' k ⟨i.1 + 1, by have := i.isLt; omega⟩ := by
  have hi := i.isLt; have hk2 : 2 ≤ k := by omega
  simp only [nextVert]; split_ifs with hi_end
  · have hm' : (⟨i.1 + 1, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hm', attachNewEdge_last_of_two_le hk2]
    exact congr_arg₂ (fun x y => s(x, y)) (congrArg Sum.inr (Fin.ext (by dsimp; omega))) rfl
  · rw [attachNewEdge_mid (by omega : 0 < i.1 + 1) (by omega : i.1 + 1 + 1 < k)]
    exact congr_arg₂ (fun x y => s(x, y)) (congrArg Sum.inr (Fin.ext (by simp))) rfl

private lemma cycle_inr_neighbors_mem {v v' : V} {k : ℕ}
    {u : AttachVert V k} {C : (attachPath G v v' k).Walk u u} (hC : C.IsCycle)
    {i : Fin (k - 1)} (hi : Sum.inr i ∈ C.support) :
    s(Sum.inr i, prevVert V v k i) ∈ C.edges ∧
      s(Sum.inr i, nextVert V v' k i) ∈ C.edges := by
  classical
  let C' := C.rotate (Sum.inr i) hi
  have hC' : C'.IsCycle := hC.rotate hi; have h3 := hC'.three_le_length
  have he1 : s(Sum.inr i, C'.getVert 1) ∈ C'.edges := by
    have hidx : 0 < C'.edges.length := by rw [Walk.length_edges]; omega
    have hget : C'.edges[0]'hidx = s(C'.getVert 0, C'.getVert 1) := by simp [Walk.getElem_edges]
    rw [Walk.getVert_zero] at hget; exact hget ▸ List.getElem_mem hidx
  have he2 : s(Sum.inr i, C'.getVert (C'.length - 1)) ∈ C'.edges := by
    have hidx : C'.length - 1 < C'.edges.length := by rw [Walk.length_edges]; omega
    have hget : C'.edges[C'.length - 1]'hidx =
        s(C'.getVert (C'.length - 1), C'.getVert (C'.length - 1 + 1)) := by
      simp [Walk.getElem_edges]
    rw [show C'.length - 1 + 1 = C'.length by omega, Walk.getVert_length, Sym2.eq_swap] at hget
    exact hget ▸ List.getElem_mem hidx
  have hne : C'.getVert 1 ≠ C'.getVert (C'.length - 1) := by
    intro heq
    have hsupp_len : C'.support.length = C'.length + 1 := Walk.length_support C'
    rw [Walk.getVert_eq_support_getElem C' (by omega : 1 ≤ C'.length),
      Walk.getVert_eq_support_getElem C' (by omega : C'.length - 1 ≤ C'.length)] at heq
    have htail_eq : C'.support.tail[0]'(by simp [hsupp_len]; omega) =
        C'.support.tail[C'.length - 2]'(by simp [hsupp_len]; omega) := by
      simp only [List.getElem_tail, Nat.zero_add]; convert heq using 2; omega
    have := (List.Nodup.getElem_inj_iff hC'.support_nodup).1 htail_eq; omega
  have hadj1 := (attachPath_adj_inr_iff i _).1 (C'.adj_of_mem_edges he1)
  have hadj2 := (attachPath_adj_inr_iff i _).1 (C'.adj_of_mem_edges he2)
  have hrot : ∀ e : Sym2 (AttachVert V k), e ∈ C'.edges → e ∈ C.edges := fun e he =>
    (C.rotate_edges (Sum.inr i) hi).mem_iff.1 he
  rcases hadj1 with h1 | h1 <;> rcases hadj2 with h2 | h2
  · exact absurd (h1.trans h2.symm) hne
  · rw [h1] at he1; rw [h2] at he2; exact ⟨hrot _ he1, hrot _ he2⟩
  · rw [h2] at he2; rw [h1] at he1; exact ⟨hrot _ he2, hrot _ he1⟩
  · exact absurd (h1.trans h2.symm) hne

private lemma cycle_all_newEdges_of_mem {v v' : V} {k : ℕ} (hk2 : 2 ≤ k)
    {u : AttachVert V k} {C : (attachPath G v v' k).Walk u u}
    (hC : C.IsCycle) {m₀ : Fin k} (hm₀ : attachNewEdge v v' k m₀ ∈ C.edges) :
    ∀ m : Fin k, attachNewEdge v v' k m ∈ C.edges := by
  obtain ⟨i₀, hi₀⟩ := attachNewEdge_has_inr hk2 m₀ (v := v) (v' := v')
  have hi₀_mem : Sum.inr i₀ ∈ C.support := C.mem_support_of_mem_edges hm₀ hi₀
  have hdown : ∀ d (hd : d ≤ i₀.1), Sum.inr ⟨i₀.1 - d, by omega⟩ ∈ C.support := by
    intro d; induction d with
    | zero => intro _; simpa using hi₀_mem
    | succ d ih =>
      intro hd
      have hmem := C.snd_mem_support_of_mem_edges (cycle_inr_neighbors_mem hC (ih (by omega))).1
      have hne0 : i₀.1 - d ≠ 0 := by omega
      simp only [prevVert, hne0, ↓reduceIte] at hmem
      rwa [show (⟨i₀.1 - (d + 1), by omega⟩ : Fin (k - 1)) = ⟨i₀.1 - d - 1, by omega⟩ from
        Fin.ext (by dsimp; omega)]
  have hup : ∀ d (hd : i₀.1 + d < k - 1), Sum.inr ⟨i₀.1 + d, hd⟩ ∈ C.support := by
    intro d; induction d with
    | zero => intro _; simpa using hi₀_mem
    | succ d ih =>
      intro hd
      have hmem := C.snd_mem_support_of_mem_edges (cycle_inr_neighbors_mem hC (ih (by omega))).2
      have hne_end : i₀.1 + d + 1 ≠ k - 1 := by omega
      simp only [nextVert, hne_end, ↓reduceDIte] at hmem
      rwa [show (⟨i₀.1 + (d + 1), hd⟩ : Fin (k - 1)) = ⟨i₀.1 + d + 1, by omega⟩ from
        Fin.ext (by dsimp; omega)]
  have hall_inr : ∀ i : Fin (k - 1), Sum.inr i ∈ C.support := fun i => by
    rcases le_or_gt i.1 i₀.1 with hle | hgt
    · rw [fin_eq_mk i (i₀.1 - (i₀.1 - i.1)) (by omega)]
      exact hdown (i₀.1 - i.1) (by omega)
    · rw [fin_eq_mk i (i₀.1 + (i.1 - i₀.1)) (by omega)]
      exact hup (i.1 - i₀.1) (by omega)
  intro m
  rcases eq_or_ne m.1 0 with hm0 | hm_pos
  · have hmem := (cycle_inr_neighbors_mem hC (hall_inr ⟨0, by omega⟩)).1
    rw [s_inr_prevVert (v' := v')] at hmem; rw [fin_eq_mk m 0 hm0]; exact hmem
  · have hmem := (cycle_inr_neighbors_mem hC (hall_inr ⟨m.1 - 1, by omega⟩)).2
    rw [s_inr_nextVert (v := v)] at hmem; rw [fin_eq_mk m (m.1 - 1 + 1) (by omega)]; exact hmem

private lemma cycle_length_ge_of_mem_newEdge {v v' : V} {k : ℕ} (hk1 : 1 ≤ k)
    (h3 : 3 ≤ k + G.dist v v') {u : AttachVert V k} {C : (attachPath G v v' k).Walk u u}
    (hC : C.IsCycle) {m₀ : Fin k} (hm₀ : attachNewEdge v v' k m₀ ∈ C.edges) :
    k + G.dist v v' ≤ C.length := by
  classical
  rcases eq_or_ne k 1 with rfl | hk_ne1
  · rw [attachNewEdge_one m₀] at hm₀
    have hv_supp := C.fst_mem_support_of_mem_edges hm₀
    obtain ⟨C₂, hC₂, hlen₂, h1₂, _⟩ := cycle_orient_from_vertex hC hv_supp hm₀
      (fun h => (ne_and_not_adj_of_attachPath_one h3).1 (Sum.inl.inj h))
    cases hCeq : C₂ with
    | nil => exact absurd (hCeq ▸ hC₂.not_nil) (by simp)
    | @cons _ z _ _ p =>
      rw [hCeq] at h1₂ hC₂ hlen₂
      simp only [Walk.getVert_cons_succ, Walk.getVert_zero] at h1₂; subst h1₂
      have hp_edges : s(Sum.inl v, Sum.inl v') ∉ p.edges := by
        have hnd := hC₂.edges_nodup; rw [Walk.edges_cons, List.nodup_cons] at hnd; exact hnd.1
      have hno : ∀ m : Fin 1, attachNewEdge v v' 1 m ∉ p.edges := fun m hm => by
        rw [attachNewEdge_one m] at hm; exact hp_edges hm
      obtain ⟨pG, hpG⟩ := lift_walk_of_no_newEdge hk1 p v' v rfl rfl hno
      rw [Walk.copy_rfl_rfl] at hpG
      have hlen_pG : pG.length = p.length := by
        rw [← mapAttachWalk_length (v := v) (v' := v') (k := 1) pG, ← hpG]
      have hdist : G.dist v v' ≤ pG.length := by rw [SimpleGraph.dist_comm]; exact dist_le pG
      rw [← hlen₂, Walk.length_cons]; omega
  · have hk2 : 2 ≤ k := by omega
    have hall := cycle_all_newEdges_of_mem hk2 hC hm₀
    have he0 := hall ⟨0, hk1⟩; rw [attachNewEdge_zero_of_two_le hk2] at he0
    obtain ⟨C₂, hC₂, hlen₂, h1₂, hC₂_mem⟩ := cycle_orient_from_vertex hC
      (C.fst_mem_support_of_mem_edges he0) he0 Sum.inl_ne_inr
    have hk_le : k ≤ C₂.length := by
      let fNew : Fin k ↪ Sym2 (AttachVert V k) :=
        ⟨attachNewEdge v v' k, attachNewEdge_injective (G := G) h3⟩
      have hsub : Finset.univ.map fNew ⊆ C₂.edges.toFinset := fun e he => by
        rw [Finset.mem_map] at he; obtain ⟨m, _, rfl⟩ := he
        exact List.mem_toFinset.2 (hC₂_mem _ (hall m))
      have hcard := Finset.card_le_card hsub
      rwa [Finset.card_map, Finset.card_fin,
        List.toFinset_card_of_nodup hC₂.edges_nodup, Walk.length_edges] at hcard
    have hvert : ∀ j ≤ k, C₂.getVert j = attachPathVert v v' k j := by
      intro j; induction j using Nat.strong_induction_on with
      | _ j ih =>
        intro hjk
        rcases eq_or_ne j 0 with rfl | hj0
        · simp [Walk.getVert_zero]
        rcases eq_or_ne j 1 with rfl | hj1
        · rw [h1₂]
          exact (attachPathVert_of_pos_lt v v' (by omega : 0 < 1) (by omega : 1 < k)).symm
        · have h1 := ih (j - 1) (by omega) (by omega)
          have h2 := ih (j - 2) (by omega) (by omega)
          let i : Fin (k - 1) := ⟨j - 2, by omega⟩
          have hj1_eq : C₂.getVert (j - 1) = Sum.inr i := by
            rw [h1, attachPathVert_of_pos_lt v v' (by omega : 0 < j - 1) (by omega : j - 1 < k)]
            congr 2
          have hj2_eq : C₂.getVert (j - 2) = prevVert V v k i := by
            rw [h2]; rcases eq_or_ne (j - 2) 0 with h0 | hpos
            · simp [prevVert, i, h0]
            · simp only [prevVert, i, hpos, ↓reduceIte]
              rw [attachPathVert_of_pos_lt v v' (by omega : 0 < j - 2) (by omega : j - 2 < k)]
          have hadj_j : (attachPath G v v' k).Adj (Sum.inr i) (C₂.getVert j) := by
            rw [← hj1_eq]
            have hidx : j - 1 < C₂.edges.length := by rw [Walk.length_edges]; omega
            have hget : C₂.edges[j - 1]'hidx =
                s(C₂.getVert (j - 1), C₂.getVert (j - 1 + 1)) := by simp [Walk.getElem_edges]
            rw [show j - 1 + 1 = j by omega] at hget
            exact C₂.adj_of_mem_edges (hget ▸ List.getElem_mem hidx)
          rcases (attachPath_adj_inr_iff i _).1 hadj_j with hprev | hnext
          · exfalso
            have hidx1 : j - 2 < C₂.edges.length := by rw [Walk.length_edges]; omega
            have hidx2 : j - 1 < C₂.edges.length := by rw [Walk.length_edges]; omega
            have he1 : C₂.edges[j - 2]'hidx1 = s(C₂.getVert (j - 2), C₂.getVert (j - 1)) := by
              simpa [show j - 2 + 1 = j - 1 by omega] using
                Walk.getElem_edges (p := C₂) (i := j - 2) (h := by omega)
            have he2 : C₂.edges[j - 1]'hidx2 = s(C₂.getVert (j - 1), C₂.getVert j) := by
              simpa [show j - 1 + 1 = j by omega] using
                Walk.getElem_edges (p := C₂) (i := j - 1) (h := by omega)
            have he_eq : C₂.edges[j - 2]'hidx1 = C₂.edges[j - 1]'hidx2 := by
              rw [he1, he2, hprev, hj1_eq, hj2_eq, Sym2.eq_swap]
            have := (List.Nodup.getElem_inj_iff hC₂.edges_nodup).1 he_eq; omega
          · rw [hnext]; simp only [nextVert, i]; split_ifs with h_end
            · rw [show j = k by omega, attachPathVert_self v v' hk1]
            · rw [attachPathVert_of_pos_lt v v' (by omega : 0 < j) (by omega : j < k)]
              exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
    have hvk : C₂.getVert k = Sum.inl v' := by rw [hvert k le_rfl, attachPathVert_self v v' hk1]
    let Pprefix := (C₂.take k).copy rfl hvk
    let Q' := (C₂.drop k).copy hvk rfl
    have hsplit_edges : C₂.edges = Pprefix.edges ++ Q'.edges := by
      have h := congrArg Walk.edges (Walk.append_take_drop_eq C₂ k)
      rw [Walk.edges_append] at h; simpa [Pprefix, Q'] using h.symm
    have htake_edges : ∀ m : Fin k, attachNewEdge v v' k m ∈ Pprefix.edges := fun m => by
      have hm_lt : m.1 < Pprefix.edges.length := by
        simpa [Pprefix, Walk.length_edges, Walk.take_length] using by omega
      have hlen_c : m.1 < C₂.edges.length := by rw [Walk.length_edges]; omega
      have hget_c : C₂.edges[m.1]'hlen_c = s(C₂.getVert m.1, C₂.getVert (m.1 + 1)) := by
        simp [Walk.getElem_edges]
      rw [hvert m.1 (by omega), hvert (m.1 + 1) (by omega), ← attachNewEdge_def] at hget_c
      have hget_p : Pprefix.edges[m.1]'hm_lt = C₂.edges[m.1]'hlen_c := by
        simp only [hsplit_edges, List.getElem_append_left hm_lt]
      rw [← hget_c, ← hget_p]; exact List.getElem_mem hm_lt
    have hno : ∀ m : Fin k, attachNewEdge v v' k m ∉ Q'.edges := fun m hm => by
      have hnd := hC₂.edges_nodup; rw [hsplit_edges, List.nodup_append] at hnd
      exact hnd.2.2 _ (htake_edges m) _ hm rfl
    obtain ⟨QG, hQG⟩ := lift_walk_of_no_newEdge hk1 Q' v' v rfl rfl hno
    rw [Walk.copy_rfl_rfl] at hQG
    have hlen_QG : QG.length = C₂.length - k := by
      rw [← mapAttachWalk_length (v := v) (v' := v') (k := k) QG, ← hQG]
      simp [Q', Walk.drop_length]
    have hdist : G.dist v v' ≤ QG.length := by rw [SimpleGraph.dist_comm]; exact dist_le QG
    rw [← hlen₂]; omega

end CycleAnalysis

/-! ### 5. Edge-girth formulas and `prop:add_path` -/

section EdgeGirthFormulas

variable {V : Type*} {G : SimpleGraph V}

private lemma edgeGirth_attachPath_old_aux {v v' : V} {k : ℕ} (hk1 : 1 ≤ k)
    (h3 : 3 ≤ k + G.dist v v') {e : Sym2 V} (hle : edgeGirth G e ≤ (k + G.dist v v' : ℕ∞)) :
    edgeGirth (attachPath G v v' k) (Sym2.map Sum.inl e) = edgeGirth G e := by
  classical
  refine le_antisymm ?_ ?_
  · rw [le_edgeGirth_iff]; intro u w hw he
    have hmap : (w.map (attachHom G v v' k)).IsCycle := hw.map attachHom_injective
    have he' : Sym2.map Sum.inl e ∈ (w.map (attachHom G v v' k)).edges := by
      rw [Walk.edges_map]; exact List.mem_map_of_mem he
    have hle' := edgeGirth_le_length hmap he'; rwa [Walk.length_map] at hle'
  · rw [le_edgeGirth_iff]; intro u w hw he
    by_cases hhit : ∃ m : Fin k, attachNewEdge v v' k m ∈ w.edges
    · obtain ⟨m, hm⟩ := hhit
      exact hle.trans (Nat.cast_le.2 (cycle_length_ge_of_mem_newEdge hk1 h3 hw hm))
    · push Not at hhit
      induction e using Sym2.ind with
      | _ a b =>
        have he' : s(Sum.inl a, Sum.inl b) ∈ w.edges := by simpa using he
        have ha_supp : Sum.inl a ∈ w.support := w.fst_mem_support_of_mem_edges he'
        let w' := w.rotate (Sum.inl a) ha_supp
        have hw' : w'.IsCycle := hw.rotate ha_supp
        have hew' : s(Sum.inl a, Sum.inl b) ∈ w'.edges :=
          (w.rotate_edges (Sum.inl a) ha_supp).mem_iff.mpr he'
        have hno' : ∀ m : Fin k, attachNewEdge v v' k m ∉ w'.edges := fun m hm =>
          hhit m ((w.rotate_edges (Sum.inl a) ha_supp).mem_iff.1 hm)
        obtain ⟨wG, hwG⟩ := lift_walk_of_no_newEdge hk1 w' a a rfl rfl hno'
        rw [Walk.copy_rfl_rfl] at hwG
        have hwG_cyc : wG.IsCycle := (mapAttachWalk_isCycle_iff wG).1 (hwG ▸ hw')
        have heG : s(a, b) ∈ wG.edges := by
          rw [hwG, mapAttachWalk_edges, List.mem_map] at hew'
          obtain ⟨e₀, he₀, heq⟩ := hew'
          have heq' : Sym2.map Sum.inl e₀ = Sym2.map Sum.inl s(a, b) := heq
          rwa [← Sym2.map.injective Sum.inl_injective heq']
        have hlen_eq : wG.length = w.length := by
          rw [← mapAttachWalk_length (v := v) (v' := v') (k := k) wG, ← hwG,
            w.length_rotate (Sum.inl a) ha_supp]
        simpa [hlen_eq] using edgeGirth_le_length hwG_cyc heG

/-- Every existing edge of `G` keeps its edge-girth in `attachPath G v v' k` (`prop:add_path`). -/
theorem edgeGirth_attachPath_old [Fintype V] (hne : edgeGirthSeq G ≠ 0) {v v' : V} {k : ℕ}
    (hk1 : 1 ≤ k) (hk_ge : maxSeq (edgeGirthSeq G) ≤ (k + G.dist v v' : ℕ∞))
    {e : Sym2 V} (he : e ∈ G.edgeSet) :
    edgeGirth (attachPath G v v' k) (Sym2.map Sum.inl e) = edgeGirth G e := by
  classical
  have : Fintype G.edgeSet := Fintype.ofFinite _
  have h3 := three_le_add_dist_of_maxSeq_le hne hk_ge
  have hmem : edgeGirth G e ∈ edgeGirthSeq G := by
    rw [edgeGirthSeq_eq_map G, Multiset.mem_map]; exact ⟨e, mem_edgeFinset.2 he, rfl⟩
  exact edgeGirth_attachPath_old_aux hk1 h3 ((le_maxSeq hmem).trans hk_ge)

private lemma edgeGirth_attachPath_newEdge (hconn : G.Connected) {v v' : V} {k : ℕ}
    (hk1 : 1 ≤ k) (h3 : 3 ≤ k + G.dist v v') (m : Fin k) :
    edgeGirth (attachPath G v v' k) (attachNewEdge v v' k m) =
      ((k + G.dist v v' : ℕ) : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · rcases eq_or_ne v v' with rfl | hvv'
    · have hk3 : 3 ≤ k := three_le_of_attachPath_self h3
      have hle := edgeGirth_le_length (attachWalk_isCycle_of_self G v k hk3)
        (attachNewEdge_mem_attachWalk G v v k hk1 (fun hk => by omega) m)
      rw [attachWalk_length] at hle; simpa using hle
    · obtain ⟨Q, hQ_path, hQ_len⟩ := hconn.exists_path_of_dist v' v
      let Q' := mapAttachWalk (v := v) (v' := v') (k := k) Q
      have hQ'_path : Q'.IsPath := (mapAttachWalk_isPath_iff Q).2 hQ_path
      have h1_ne : k = 1 → v ≠ v' := fun _ => hvv'
      let C := (attachWalk G v v' k hk1 h1_ne).append Q'
      have hC_cyc : C.IsCycle := by
        dsimp [C, attachWalk]; split_ifs with hk
        · subst hk; rw [Walk.cons_append, Walk.nil_append, Walk.cons_isCycle_iff]
          refine ⟨hQ'_path, fun hmem => ?_⟩
          rw [mapAttachWalk_edges, List.mem_map] at hmem
          obtain ⟨e₀, he₀, heq⟩ := hmem
          have heq' : Sym2.map Sum.inl e₀ = Sym2.map Sum.inl s(v, v') := heq
          rw [Sym2.map.injective Sum.inl_injective heq'] at he₀
          exact (ne_and_not_adj_of_attachPath_one h3).2 (Q.adj_of_mem_edges he₀)
        · have hk2 : 2 ≤ k := by omega
          rw [Walk.cons_append, Walk.cons_isCycle_iff]
          let W := inrWalkSuffixAux G v v' k (k - 2) 0 (by omega)
          have hW_path : W.IsPath := inrWalkSuffixAux_isPath G v v' k (k - 2) 0 (by omega)
          refine ⟨?_, fun hmem => ?_⟩
          · rw [Walk.isPath_def]
            have htail := Walk.cons_tail_support Q'
            change [Sum.inl v'] ++ Q'.support.tail = Q'.support at htail
            have hsupp : (W.append Q').support = W.support.dropLast ++ Q'.support := by
              calc (W.append Q').support
                  = W.support ++ Q'.support.tail := Walk.support_append _ _
                _ = (W.support.dropLast ++ [Sum.inl v']) ++ Q'.support.tail := by
                      rw [Walk.dropLast_support_concat]
                _ = W.support.dropLast ++ Q'.support := by rw [List.append_assoc, htail]
            rw [hsupp, List.nodup_append]
            refine ⟨hW_path.support_nodup.sublist (List.dropLast_sublist _),
              hQ'_path.support_nodup, ?_⟩
            intro z hz1 z' hz2 rfl
            rcases inrWalkSuffixAux_support_mem G v v' k (k - 2) 0 (by omega)
              (List.mem_of_mem_dropLast hz1) with rfl | ⟨j, _, rfl⟩
            · have hnd := hW_path.support_nodup
              rw [← Walk.dropLast_support_concat W, List.nodup_append] at hnd
              exact hnd.2.2 _ hz1 _ (by simp) rfl
            · rw [mapAttachWalk_support, List.mem_map] at hz2
              obtain ⟨_, _, h_eq⟩ := hz2; exact Sum.inl_ne_inr h_eq
          · rw [Walk.edges_append, List.mem_append] at hmem
            rcases hmem with hW_mem | hQ_mem
            · obtain ⟨j, hj, heq⟩ :=
                inrWalkSuffixAux_edges_pos G v v' k (k - 2) 0 (by omega) hW_mem
              rw [← attachNewEdge_zero_of_two_le hk2] at heq
              have hv := Fin.val_eq_of_eq (attachNewEdge_injective (G := G) h3 heq)
              dsimp at hv; omega
            · rw [mapAttachWalk_edges, List.mem_map] at hQ_mem
              obtain ⟨e₀, _, heq⟩ := hQ_mem
              have hinr : (Sum.inr ⟨0, by omega⟩ : AttachVert V k) ∈
                  Sym2.map Sum.inl e₀ := by
                rw [heq]; exact Sym2.mem_mk_right _ _
              induction e₀ using Sym2.ind with | _ a b => simp at hinr
      have hmC : attachNewEdge v v' k m ∈ C.edges :=
        Walk.edges_append _ _ ▸ List.mem_append_left _
          (attachNewEdge_mem_attachWalk G v v' k hk1 h1_ne m)
      have hlen_C : C.length = k + G.dist v v' := by
        change ((attachWalk G v v' k hk1 h1_ne).append Q').length = k + G.dist v v'
        rw [Walk.length_append, attachWalk_length, mapAttachWalk_length, hQ_len,
          SimpleGraph.dist_comm]
      have hle := edgeGirth_le_length hC_cyc hmC; rwa [hlen_C] at hle
  · rw [le_edgeGirth_iff]; intro u w hw he
    exact Nat.cast_le.2 (cycle_length_ge_of_mem_newEdge hk1 h3 hw he)

/-- Every new edge in `attachPath G v v' k` has edge-girth `k + G.dist v v'` (`prop:add_path`). -/
theorem edgeGirth_attachPath_new [Fintype V] [Fintype G.edgeSet]
    {v v' : V} {k : ℕ} [Fintype (attachPath G v v' k).edgeSet]
    (hconn : G.Connected) (hne : edgeGirthSeq G ≠ 0)
    (hk1 : 1 ≤ k) (hk_ge : maxSeq (edgeGirthSeq G) ≤ (k + G.dist v v' : ℕ∞))
    {e : Sym2 (AttachVert V k)} (he : e ∈ (attachPath G v v' k).edgeFinset)
    (hnew : ∀ e' ∈ G.edgeFinset, Sym2.map Sum.inl e' ≠ e) :
    edgeGirth (attachPath G v v' k) e = ((k + G.dist v v' : ℕ) : ℕ∞) := by
  classical
  have h3 := three_le_add_dist_of_maxSeq_le hne hk_ge
  obtain ⟨_, hunion⟩ := attachPath_edgeFinset_eq_disjUnion (G := G) hk1 h3
  rw [hunion, Finset.disjUnion_eq_union, Finset.mem_union, Finset.mem_map, Finset.mem_map] at he
  rcases he with ⟨e', he', heq⟩ | ⟨m, _, rfl⟩
  · exact absurd heq (hnew e' he')
  · exact edgeGirth_attachPath_newEdge hconn hk1 h3 m

/-- Attaching a `k`-edge path between `v` and `v'` with `max(σ(G)) ≤ k + d_G(v, v')` adds `k`
copies of `k + d_G(v, v')` to `edgeGirthSeq G` (`prop:add_path`). -/
theorem edgeGirthSeq_attachPath [Fintype V] (hconn : G.Connected) (hne : edgeGirthSeq G ≠ 0)
    {v v' : V} {k : ℕ} (hk1 : 1 ≤ k) (hk_ge : maxSeq (edgeGirthSeq G) ≤ (k + G.dist v v' : ℕ∞)) :
    edgeGirthSeq (attachPath G v v' k) =
      edgeGirthSeq G + Multiset.replicate k ((k + G.dist v v' : ℕ) : ℕ∞) := by
  classical
  have : Fintype G.edgeSet := Fintype.ofFinite _
  have : Fintype (attachPath G v v' k).edgeSet := Fintype.ofFinite _
  have h3 := three_le_add_dist_of_maxSeq_le hne hk_ge
  obtain ⟨hdisj, hunion⟩ := attachPath_edgeFinset_eq_disjUnion (G := G) hk1 h3
  rw [edgeGirthSeq_eq_map (attachPath G v v' k), edgeGirthSeq_eq_map G, hunion]
  have hval :
      ((G.edgeFinset.map Function.Embedding.inl.sym2Map).disjUnion
        (Finset.univ.map ⟨attachNewEdge v v' k, attachNewEdge_injective (G := G) h3⟩)
        hdisj).val =
      (G.edgeFinset.map Function.Embedding.inl.sym2Map).val +
        (Finset.univ.map ⟨attachNewEdge v v' k, attachNewEdge_injective (G := G) h3⟩).val :=
    Finset.disjUnion_val _ _ hdisj
  rw [hval, Multiset.map_add, Finset.map_val, Finset.map_val, Multiset.map_map, Multiset.map_map]
  congr 1
  · exact Multiset.map_congr rfl fun e he => edgeGirth_attachPath_old hne hk1 hk_ge
      (mem_edgeFinset.1 he)
  · have hconst :
        Multiset.map (edgeGirth (attachPath G v v' k) ∘ attachNewEdge v v' k)
          (Finset.univ : Finset (Fin k)).val =
        Multiset.map (fun _ : Fin k => ((k + G.dist v v' : ℕ) : ℕ∞))
          (Finset.univ : Finset (Fin k)).val :=
      Multiset.map_congr rfl fun m _ => edgeGirth_attachPath_newEdge hconn hk1 h3 m
    change Multiset.map (edgeGirth (attachPath G v v' k) ∘ attachNewEdge v v' k)
        (Finset.univ : Finset (Fin k)).val = _
    rw [hconst, Multiset.map_const', Finset.card_val, Finset.card_fin]

/-- Corollary of `prop:add_path`: if `S = edgeGirthSeq G` is finite admissible and nonempty with
`maxSeq S ≤ g`, `1 ≤ k ≤ g`, and `G.dist v v' = g - k`, then `S + replicate k g` is finitely
realizable. -/
theorem finiteRealizable_add_replicate_of_dist [Fintype V] (hconn : G.Connected)
    {S : Multiset ℕ∞} (hseq : edgeGirthSeq G = S) (hne : S ≠ 0) (hfin : IsFiniteAdmissibleSeq S)
    {g k : ℕ} (hmax : maxSeq S ≤ g) (hk1 : 1 ≤ k) (hkg : k ≤ g) {v v' : V}
    (hdist : G.dist v v' = g - k) :
    FiniteRealizable (S + Multiset.replicate k (g : ℕ∞)) := by
  have hk_sum : k + G.dist v v' = g := by omega
  have hne' : edgeGirthSeq G ≠ 0 := hseq.symm ▸ hne
  have hk_ge : maxSeq (edgeGirthSeq G) ≤ (k + G.dist v v' : ℕ∞) := by
    rw [hseq]; exact_mod_cast hk_sum.symm ▸ hmax
  have hseq' : edgeGirthSeq (attachPath G v v' k) = S + Multiset.replicate k (g : ℕ∞) := by
    rw [edgeGirthSeq_attachPath hconn hne' hk1 hk_ge, hseq, hk_sum]
  refine ⟨hseq' ▸ realizable_of_connected (attachPath_connected hconn v v' k), ?_⟩
  rw [isFiniteAdmissibleSeq_add]
  refine ⟨hfin, fun x hx => ?_⟩
  rw [Multiset.mem_replicate] at hx; rcases hx with ⟨_, rfl⟩
  exact ⟨(three_le_maxSeq hfin.isAdmissibleSeq hne).trans hmax, ENat.natCast_lt_top g⟩

end EdgeGirthFormulas

/-! ### 6. Distance formulas in `attachPath` -/

section Distances

variable {V : Type*} {G : SimpleGraph V}

/-- Embedding `G` into `attachPath G v v' k` does not increase distances. -/
theorem attachPath_dist_le_inl {a b : V} (hreach : G.Reachable a b) (v v' : V) (k : ℕ) :
    (attachPath G v v' k).dist (Sum.inl a) (Sum.inl b) ≤ G.dist a b := by
  obtain ⟨p, _, hlen⟩ := hreach.exists_path_of_dist
  have h := dist_le (p.map (attachHom G v v' k)); rwa [Walk.length_map, hlen] at h

private lemma walk_support_take_drop {W : Type*} {H : SimpleGraph W} [DecidableEq W]
    {a b c : W} (P : H.Walk a b) (hc : c ∈ P.support) :
    P.support = (P.takeUntil c hc).support.dropLast ++ (P.dropUntil c hc).support := by
  have htail := Walk.cons_tail_support (P.dropUntil c hc)
  change [c] ++ (P.dropUntil c hc).support.tail = (P.dropUntil c hc).support at htail
  calc P.support
      = ((P.takeUntil c hc).append (P.dropUntil c hc)).support :=
          congrArg Walk.support (P.take_spec hc).symm
    _ = (P.takeUntil c hc).support ++ (P.dropUntil c hc).support.tail := Walk.support_append _ _
    _ = ((P.takeUntil c hc).support.dropLast ++ [c]) ++ (P.dropUntil c hc).support.tail := by
          rw [Walk.dropLast_support_concat]
    _ = (P.takeUntil c hc).support.dropLast ++ (P.dropUntil c hc).support := by
          rw [List.append_assoc, htail]

private lemma graph_dist_triangle (hconn : G.Connected) (a b c : V) :
    G.dist a c ≤ G.dist a b + G.dist b c := by
  obtain ⟨p₁, _, h₁⟩ := hconn.exists_path_of_dist a b
  obtain ⟨p₂, _, h₂⟩ := hconn.exists_path_of_dist b c
  have hlen : (p₁.append p₂).length = G.dist a b + G.dist b c := by
    rw [Walk.length_append, h₁, h₂]
  exact hlen ▸ dist_le (p₁.append p₂)

private lemma mem_cons_cons_support_dropLast {W : Type*} {H : SimpleGraph W} {x z w y : W}
    (hadj : H.Adj x z) (hadj' : H.Adj z w) (p : H.Walk w y) :
    z ∈ (Walk.cons hadj (Walk.cons hadj' p)).support.dropLast := by
  rw [Walk.support_cons, Walk.support_cons,
    List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _),
    List.dropLast_cons_of_ne_nil (Walk.support_ne_nil _)]; simp

private lemma dropLast_cons_cons_subset {W : Type*} {H : SimpleGraph W} {x z w y : W}
    (hadj : H.Adj x z) (hadj' : H.Adj z w) (p : H.Walk w y)
    {u : W} (hu : u ∈ (Walk.cons hadj' p).support.dropLast) :
    u ∈ (Walk.cons hadj (Walk.cons hadj' p)).support.dropLast := by
  rw [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil _)]
  exact List.mem_cons_of_mem _ hu

private lemma walk_inr_to_inl_bound {v v' : V} {k : ℕ} :
    ∀ {x y₀ : AttachVert V k} {y : V} (W : (attachPath G v v' k).Walk x y₀),
      y₀ = Sum.inl y →
      (∀ z ∈ W.support.dropLast, ∃ j : Fin (k - 1), z = Sum.inr j) →
      ∀ j : Fin (k - 1), x = Sum.inr j →
        (y = v ∧ j.1 + 1 ≤ W.length) ∨ (y = v' ∧ k - (j.1 + 1) ≤ W.length)
  | x, y₀, y, W => by
    induction W with
    | nil => intro hy₀ _ j hx; exact absurd (hx.symm.trans hy₀) Sum.inr_ne_inl
    | @cons x z _ hadj W' ih =>
      intro hy₀ hdrop j hx; subst hx
      cases W' with
      | nil =>
        subst hy₀; rw [attachPath_adj_inr_inl] at hadj; have hj := j.isLt
        rcases hadj with ⟨hj0, rfl⟩ | ⟨hj_end, rfl⟩
        · exact .inl ⟨rfl, by simp [hj0]⟩
        · exact .inr ⟨rfl, by simp; omega⟩
      | @cons _ w _ hadj' W'' =>
        obtain ⟨j', rfl⟩ := hdrop z (mem_cons_cons_support_dropLast hadj hadj' W'')
        have hdrop' : ∀ u ∈ (Walk.cons hadj' W'').support.dropLast,
            ∃ m : Fin (k - 1), u = Sum.inr m := fun u hu =>
          hdrop u (dropLast_cons_cons_subset hadj hadj' W'' hu)
        rw [attachPath_adj_inr_inr] at hadj
        have hj := j.isLt; have hj' := j'.isLt
        rcases ih hy₀ hdrop' j' rfl with ⟨rfl, hlen⟩ | ⟨rfl, hlen⟩
        · exact .inl ⟨rfl, by
            rw [Walk.length_cons] at hlen; rw [Walk.length_cons, Walk.length_cons]; omega⟩
        · exact .inr ⟨rfl, by
            rw [Walk.length_cons] at hlen; rw [Walk.length_cons, Walk.length_cons]; omega⟩

private lemma inr_walk_hits_mid {v v' : V} {k : ℕ} :
    ∀ {x y : AttachVert V k} (W : (attachPath G v v' k).Walk x y)
      (a b : Fin (k - 1)), x = Sum.inr a → y = Sum.inr b →
      (∀ z ∈ W.support, ∃ j : Fin (k - 1), z = Sum.inr j) →
      ∀ (i : Fin (k - 1)), (a.1 ≤ i.1 ∧ i.1 ≤ b.1 ∨ b.1 ≤ i.1 ∧ i.1 ≤ a.1) →
        Sum.inr i ∈ W.support := by
  intro x y W; induction W with
  | nil =>
    intro a b ha hb _ i hi
    have hab : a = b := Fin.ext (Fin.val_eq_of_eq (Sum.inr.inj (ha.symm.trans hb)))
    subst hab; have hia : i = a := Fin.ext (by omega); subst hia; simp [ha]
  | @cons x z y hadj W' ih =>
    intro a b ha hb hsub i hi; subst ha
    obtain ⟨c, rfl⟩ := hsub z (by simp); rw [attachPath_adj_inr_inr] at hadj
    rcases eq_or_ne a i with rfl | hai
    · simp
    · exact List.mem_cons_of_mem _
        (ih c b rfl hb (fun u hu => hsub u (List.mem_cons_of_mem _ hu)) i (by
          have : a.1 ≠ i.1 := fun h => hai (Fin.ext h); omega))

private lemma exists_first_inl_split {v v' : V} {k : ℕ} :
    ∀ {x z₀ : AttachVert V k} {z : V} (W : (attachPath G v v' k).Walk x z₀),
      z₀ = Sum.inl z → ∀ (i : Fin (k - 1)), x = Sum.inr i →
      ∃ (y : V) (W₁ : (attachPath G v v' k).Walk (Sum.inr i) (Sum.inl y))
        (W₂ : (attachPath G v v' k).Walk (Sum.inl y) (Sum.inl z)),
        W.length = W₁.length + W₂.length ∧
        (∀ u ∈ W₁.support.dropLast, ∃ j : Fin (k - 1), u = Sum.inr j) ∧
        (∀ u ∈ W₁.support.dropLast, u ∈ W.support) ∧
        (∀ u ∈ W₂.support, u ∈ W.support) ∧
        (W.IsPath → W₂.IsPath ∧ Sum.inr i ∉ W₂.support) := by
  intro x z₀ z W; induction W with
  | nil => intro hz₀ i hx; exact absurd (hx.symm.trans hz₀) Sum.inr_ne_inl
  | @cons x w _ hadj W' ih =>
    intro hz₀ i hx; subst hx
    cases w with
    | inl y =>
      subst hz₀
      refine ⟨y, Walk.cons hadj Walk.nil, W', ?_, ?_, ?_, fun u hu => List.mem_cons_of_mem _ hu,
        fun hp => ⟨hp.of_cons, ((Walk.cons_isPath_iff hadj W').1 hp).2⟩⟩
      · rw [Walk.length_cons, Walk.length_cons, Walk.length_nil]; omega
      · intro u hu; simp only [Walk.support_cons, Walk.support_nil,
          List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _),
          List.dropLast_singleton, List.mem_singleton] at hu; exact ⟨i, hu⟩
      · intro u hu; simp only [Walk.support_cons, Walk.support_nil,
          List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _),
          List.dropLast_singleton, List.mem_singleton] at hu; subst hu; simp
    | inr j =>
      obtain ⟨y, W₁', W₂, hlen, hdrop, hW1_sub, hW2_sub, hpath⟩ := ih hz₀ j rfl
      refine ⟨y, Walk.cons hadj W₁', W₂,
        (by rw [Walk.length_cons, hlen, Walk.length_cons]; omega),
        ?_, ?_, fun u hu => List.mem_cons_of_mem _ (hW2_sub u hu), fun hp => by
          have hp' := (Walk.cons_isPath_iff hadj W').1 hp
          exact ⟨(hpath hp'.1).1, fun hmem => hp'.2 (hW2_sub _ hmem)⟩⟩
      · intro u hu
        rw [Walk.support_cons, List.dropLast_cons_of_ne_nil W₁'.support_ne_nil,
          List.mem_cons] at hu
        rcases hu with rfl | hu'
        · exact ⟨i, rfl⟩
        · exact hdrop u hu'
      · intro u hu
        rw [Walk.support_cons, List.dropLast_cons_of_ne_nil W₁'.support_ne_nil,
          List.mem_cons] at hu
        rcases hu with rfl | hu'
        · simp
        · exact List.mem_cons_of_mem _ (hW1_sub u hu')

private lemma walk_inr_to_inl_end_inr {v v' : V} {k : ℕ} :
    ∀ {x y₀ : AttachVert V k} {y : V} (W : (attachPath G v v' k).Walk x y₀),
      y₀ = Sum.inl y → ∀ (j : Fin (k - 1)), x = Sum.inr j →
      (∀ u ∈ W.support.dropLast, ∃ m : Fin (k - 1), u = Sum.inr m) →
      ∃ (j' : Fin (k - 1)) (W' : (attachPath G v v' k).Walk (Sum.inr j) (Sum.inr j')),
        (attachPath G v v' k).Adj (Sum.inr j') (Sum.inl y) ∧
        (∀ u ∈ W'.support, ∃ m : Fin (k - 1), u = Sum.inr m) ∧
        (∀ u ∈ W'.support, u ∈ W.support.dropLast) := by
  intro x y₀ y W; induction W with
  | nil => intro hy₀ j hx _; exact absurd (hx.symm.trans hy₀) Sum.inr_ne_inl
  | @cons x z _ hadj W' ih =>
    intro hy₀ j hx hdrop; subst hx
    cases W' with
    | nil =>
      subst hy₀; exact ⟨j, Walk.nil, hadj, fun u hu => ⟨j, by simpa using hu⟩, fun u hu => by
        simp only [Walk.support_nil, List.mem_singleton] at hu; subst hu; simp⟩
    | @cons _ w _ hadj' W'' =>
      obtain ⟨m, rfl⟩ := hdrop z (mem_cons_cons_support_dropLast hadj hadj' W'')
      have hdrop' : ∀ u ∈ (Walk.cons hadj' W'').support.dropLast,
          ∃ q : Fin (k - 1), u = Sum.inr q := fun u hu =>
        hdrop u (dropLast_cons_cons_subset hadj hadj' W'' hu)
      obtain ⟨j', W_inr, hadj_end, hsub_inr, hsub_W⟩ := ih hy₀ m rfl hdrop'
      refine ⟨j', Walk.cons hadj W_inr, hadj_end, ?_, ?_⟩
      · intro u hu; rw [Walk.support_cons, List.mem_cons] at hu
        rcases hu with rfl | hu'
        · exact ⟨j, rfl⟩
        · exact hsub_inr u hu'
      · intro u hu
        rw [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil _),
          List.mem_cons]
        rw [Walk.support_cons, List.mem_cons] at hu
        rcases hu with rfl | hu'
        · exact .inl rfl
        · exact .inr (hsub_W u hu')

private lemma path_inl_no_inr_of_not_mem {v v' : V} {k : ℕ}
    {a b : V} {W : (attachPath G v v' k).Walk (Sum.inl a) (Sum.inl b)}
    (hW : W.IsPath) {i : Fin (k - 1)} (hi : Sum.inr i ∉ W.support) :
    ∀ u ∈ W.support, ∃ c : V, u = Sum.inl c := by
  classical
  intro u hu; cases u with
  | inl c => exact ⟨c, rfl⟩
  | inr j =>
    exfalso
    let A := W.takeUntil (Sum.inr j) hu; let B := W.dropUntil (Sum.inr j) hu
    have hsupp_W := walk_support_take_drop W hu
    obtain ⟨y₁, A₁, A₂, _, hdropA, hA1_sub, hA2_sub, _⟩ :=
      exists_first_inl_split A.reverse rfl j rfl
    obtain ⟨y₂, B₁, B₂, _, hdropB, hB1_sub, hB2_sub, _⟩ :=
      exists_first_inl_split B rfl j rfl
    have hy₁_mem : Sum.inl y₁ ∈ A.support.dropLast := by
      have hm2 : Sum.inl y₁ ∈ A.support := by simpa using hA2_sub _ A₂.start_mem_support
      rw [← Walk.dropLast_support_concat A, List.mem_append] at hm2
      exact hm2.resolve_right (by simp)
    have hy_ne : y₁ ≠ y₂ := fun heq => by
      have hnd := hW.support_nodup; rw [hsupp_W, List.nodup_append] at hnd
      exact hnd.2.2 _ hy₁_mem _ (hB2_sub _ B₂.start_mem_support) (congrArg Sum.inl heq)
    obtain ⟨j₁, A_inr, hadjA, hA_inr_all, hA_inr_sub⟩ :=
      walk_inr_to_inl_end_inr A₁ rfl j rfl hdropA
    obtain ⟨j₂, B_inr, hadjB, hB_inr_all, hB_inr_sub⟩ :=
      walk_inr_to_inl_end_inr B₁ rfl j rfl hdropB
    have hA_in_W : ∀ z ∈ A_inr.support, z ∈ W.support := fun z hz => by
      have h1 : z ∈ A.support := by simpa using hA1_sub z (hA_inr_sub z hz)
      have h2 : W.support = A.support ++ B.support.tail := by
        calc W.support = (A.append B).support := congrArg Walk.support (W.take_spec hu).symm
          _ = A.support ++ B.support.tail := Walk.support_append _ _
      rw [h2, List.mem_append]; exact .inl h1
    have hB_in_W : ∀ z ∈ B_inr.support, z ∈ W.support := fun z hz => by
      rw [hsupp_W, List.mem_append]; exact .inr (hB1_sub z (hB_inr_sub z hz))
    rw [attachPath_adj_inr_inl] at hadjA hadjB
    rcases hadjA with ⟨hj1_0, rfl⟩ | ⟨hj1_end, rfl⟩ <;>
      rcases hadjB with ⟨hj2_0, rfl⟩ | ⟨hj2_end, rfl⟩
    · exact hy_ne rfl
    · rcases le_or_gt i.1 j.1 with hle | hgt
      · exact hi (hA_in_W _ (inr_walk_hits_mid A_inr j j₁ rfl rfl hA_inr_all i (by omega)))
      · exact hi (hB_in_W _ (inr_walk_hits_mid B_inr j j₂ rfl rfl hB_inr_all i (by omega)))
    · rcases le_or_gt i.1 j.1 with hle | hgt
      · exact hi (hB_in_W _ (inr_walk_hits_mid B_inr j j₂ rfl rfl hB_inr_all i (by omega)))
      · exact hi (hA_in_W _ (inr_walk_hits_mid A_inr j j₁ rfl rfl hA_inr_all i (by omega)))
    · exact hy_ne rfl

private lemma path_inr_to_inl_decomp {v v' : V} {k : ℕ}
    {i : Fin (k - 1)} {x : V} {P : (attachPath G v v' k).Walk (Sum.inr i) (Sum.inl x)}
    (hP : P.IsPath) :
    ∃ y : V, Sum.inl y ∈ P.support ∧
      ((y = v ∧ i.1 + 1 + G.dist v x ≤ P.length) ∨
        (y = v' ∧ k - (i.1 + 1) + G.dist v' x ≤ P.length)) := by
  have hi_lt := i.isLt
  have hk1 : 1 ≤ k := by omega
  have hk2 : 2 ≤ k := by omega
  obtain ⟨y, W₁, W₂, hlen, hdrop, _, hW2_sub, hpath⟩ := exists_first_inl_split P rfl i rfl
  obtain ⟨hW2_path, hi_not⟩ := hpath hP
  have hW2_inl := path_inl_no_inr_of_not_mem hW2_path hi_not
  have hW2_no_new : ∀ m : Fin k, attachNewEdge v v' k m ∉ W₂.edges := fun m hm => by
    obtain ⟨q, hq⟩ := attachNewEdge_has_inr hk2 m (v := v) (v' := v')
    obtain ⟨c, hc⟩ := hW2_inl (Sum.inr q) (W₂.mem_support_of_mem_edges hm hq)
    exact Sum.inr_ne_inl hc
  obtain ⟨W₂G, hW2G⟩ := lift_walk_of_no_newEdge hk1 W₂ y x rfl rfl hW2_no_new
  rw [Walk.copy_rfl_rfl] at hW2G
  have hlen2 : W₂G.length = W₂.length := by
    rw [← mapAttachWalk_length (v := v) (v' := v') (k := k) W₂G, ← hW2G]
  have hdist2 : G.dist y x ≤ W₂.length := hlen2 ▸ dist_le W₂G
  refine ⟨y, hW2_sub _ W₂.start_mem_support, ?_⟩
  rcases walk_inr_to_inl_bound W₁ rfl hdrop i rfl with ⟨rfl, h1⟩ | ⟨rfl, h1⟩
  · exact .inl ⟨rfl, by omega⟩
  · exact .inr ⟨rfl, by omega⟩

/-- Exact distance from an internal vertex `Sum.inr i` of the attached path to `Sum.inl x`
(`rem:v1`). -/
theorem attachPath_dist_inr_inl (hconn : G.Connected) (v v' : V) {k : ℕ}
    (i : Fin (k - 1)) (x : V) :
    (attachPath G v v' k).dist (Sum.inr i) (Sum.inl x) =
      min (i.1 + 1 + G.dist v x) (k - (i.1 + 1) + G.dist v' x) := by
  have hi_lt := i.isLt
  refine le_antisymm ?_ ?_
  · rw [le_min_iff]; constructor
    · obtain ⟨pvx, _, hpvx_len⟩ := hconn.exists_path_of_dist v x
      let w1 := (inrWalkPrefix G v v' k i.1 hi_lt).reverse.append
        (mapAttachWalk (v := v) (v' := v') (k := k) pvx)
      have hlen : w1.length = i.1 + 1 + G.dist v x := by
        dsimp only [w1]
        rw [Walk.length_append, Walk.length_reverse, inrWalkPrefix_length,
          mapAttachWalk_length, hpvx_len]
      exact hlen ▸ dist_le w1
    · obtain ⟨pv'x, _, hpv'x_len⟩ := hconn.exists_path_of_dist v' x
      let w2 := (inrWalkSuffixAux G v v' k (k - 2 - i.1) i.1 (by omega)).append
        (mapAttachWalk (v := v) (v' := v') (k := k) pv'x)
      have hlen : w2.length = k - (i.1 + 1) + G.dist v' x := by
        dsimp only [w2]
        rw [Walk.length_append, inrWalkSuffixAux_length, mapAttachWalk_length, hpv'x_len]; omega
      exact hlen ▸ dist_le w2
  · have hreach := (attachPath_connected hconn v v' k).preconnected (Sum.inr i) (Sum.inl x)
    obtain ⟨P, hP, hPlen⟩ := hreach.exists_path_of_dist
    obtain ⟨_, _, hcase⟩ := path_inr_to_inl_decomp hP; rw [← hPlen]
    rcases hcase with ⟨_, hle⟩ | ⟨_, hle⟩
    · exact (min_le_left _ _).trans hle
    · exact (min_le_right _ _).trans hle

/-- Distance preservation between vertices of `G` when the attached path has length
`k ≥ G.dist v v'`. -/
theorem attachPath_dist_inl_eq (hconn : G.Connected) {v v' : V} {k : ℕ}
    (hk1 : 1 ≤ k) (hk_ge : G.dist v v' ≤ k) (a b : V) :
    (attachPath G v v' k).dist (Sum.inl a) (Sum.inl b) = G.dist a b := by
  classical
  refine le_antisymm (attachPath_dist_le_inl (hconn.preconnected a b) v v' k) ?_
  have hreach : (attachPath G v v' k).Reachable (Sum.inl a) (Sum.inl b) :=
    (hconn.preconnected a b).map (attachHom G v v' k)
  obtain ⟨P, hP, hPlen⟩ := hreach.exists_path_of_dist; rw [← hPlen]
  rcases eq_or_ne k 1 with rfl | hk_ne1
  · have hdist_one : ∀ x y : V, x ≠ y → G.dist x y ≤ 1 → G.Adj x y := by
      intro x y hne hle
      have hd1 : G.dist x y = 1 := by
        have hne0 : G.dist x y ≠ 0 := fun hd0 =>
          hne ((hconn.preconnected x y).dist_eq_zero_iff.1 hd0)
        omega
      obtain ⟨q, _, hqlen⟩ := hconn.exists_path_of_dist x y; rw [hd1] at hqlen
      cases q with
      | nil => simp at hqlen
      | @cons _ z _ hadjq q' =>
        cases q' with | nil => exact hadjq | cons _ _ => simp at hqlen
    have hadj1 : ∀ x y : V, (attachPath G v v' 1).Adj (Sum.inl x) (Sum.inl y) → G.Adj x y := by
      intro x y hxy; rw [attachPath_adj_inl_inl] at hxy
      rcases hxy with hG | ⟨_, hne, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact hG
      · exact hdist_one x y hne hk_ge
      · exact hdist_one x y hne.symm
          (by rw [SimpleGraph.dist_comm (u := x) (v := y)]; exact hk_ge)
    have hsub : ∀ {p q : AttachVert V 1} (R : (attachPath G v v' 1).Walk p q)
        (a' b' : V), p = Sum.inl a' → q = Sum.inl b' →
        ∃ RG : G.Walk a' b', RG.length = R.length := by
      intro p q R; induction R with
      | nil =>
        intro a' b' hp hq
        obtain rfl : a' = b' := Sum.inl.inj (hp.symm.trans hq); exact ⟨Walk.nil, rfl⟩
      | @cons p r q hadjR R' ihR =>
        intro a' b' hp hq; subst hp
        cases r with
        | inr j => exact Fin.elim0 j
        | inl c =>
          obtain ⟨R'G, hlen'⟩ := ihR c b' rfl hq
          exact ⟨Walk.cons (hadj1 a' c hadjR) R'G, by simp [hlen']⟩
    obtain ⟨PG, hlen⟩ := hsub P a b rfl rfl; exact hlen ▸ dist_le PG
  · have hk2 : 2 ≤ k := by omega
    by_cases hno : ∀ m : Fin k, attachNewEdge v v' k m ∉ P.edges
    · obtain ⟨PG, hPG⟩ := lift_walk_of_no_newEdge hk1 P a b rfl rfl hno
      rw [Walk.copy_rfl_rfl] at hPG
      have hlen : PG.length = P.length := by
        rw [← mapAttachWalk_length (v := v) (v' := v') (k := k) PG, ← hPG]
      exact hlen ▸ dist_le PG
    · push Not at hno; obtain ⟨m, hm⟩ := hno
      obtain ⟨i, hi⟩ := attachNewEdge_has_inr hk2 m (v := v) (v' := v')
      have hi_mem : Sum.inr i ∈ P.support := P.mem_support_of_mem_edges hm hi
      let P₁ := P.takeUntil (Sum.inr i) hi_mem; let P₂ := P.dropUntil (Sum.inr i) hi_mem
      have hP_supp := walk_support_take_drop P hi_mem
      have hP_len : P.length = P₁.length + P₂.length := by
        conv_lhs => rw [← P.take_spec hi_mem, Walk.length_append]
      have hP₁ : P₁.IsPath := hP.takeUntil hi_mem
      have hP₂ : P₂.IsPath := hP.dropUntil hi_mem
      obtain ⟨y₁, hy₁_mem, hcase₁⟩ := path_inr_to_inl_decomp hP₁.reverse
      obtain ⟨y₂, hy₂_mem, hcase₂⟩ := path_inr_to_inl_decomp hP₂
      have hy₁_dl : Sum.inl y₁ ∈ P₁.support.dropLast := by
        have hm1 : Sum.inl y₁ ∈ P₁.support := by simpa using hy₁_mem
        rw [← Walk.dropLast_support_concat P₁, List.mem_append] at hm1
        exact hm1.resolve_right (by simp)
      have hy_ne : y₁ ≠ y₂ := fun heq => by
        have hnd := hP.support_nodup; rw [hP_supp, List.nodup_append] at hnd
        exact hnd.2.2 _ hy₁_dl _ hy₂_mem (congrArg Sum.inl heq)
      have hlen1 : P₁.reverse.length = P₁.length := Walk.length_reverse P₁
      have hi_le : i.1 + 1 ≤ k := by have := i.isLt; omega
      rcases hcase₁ with ⟨hy1, h1⟩ | ⟨hy1, h1⟩ <;> rcases hcase₂ with ⟨hy2, h2⟩ | ⟨hy2, h2⟩
      · exact absurd (hy1.trans hy2.symm) hy_ne
      · have htri := (graph_dist_triangle hconn a v b).trans
          (Nat.add_le_add_left (graph_dist_triangle hconn v v' b) _)
        rw [SimpleGraph.dist_comm (u := v) (v := a)] at h1; omega
      · have htri := (graph_dist_triangle hconn a v' b).trans
          (Nat.add_le_add_left (graph_dist_triangle hconn v' v b) _)
        rw [SimpleGraph.dist_comm (u := v') (v := a)] at h1
        rw [SimpleGraph.dist_comm (u := v') (v := v)] at htri; omega
      · exact absurd (hy1.trans hy2.symm) hy_ne

end Distances

end Papers.arxiv_2607_25629
