module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chek-Manh Loi, Michael Perk, Malte
   Hoffmann, Sándor Fekete, "Drone Air Traffic Control: Tracking a Set of Moving Objects with
   Minimal Power", arXiv:2603.05286, https://arxiv.org/abs/2603.05286. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_05286.PlanarGadgets
public import CslibFrontier.Computability.Complexity.Problems.Graph.OrthogonalDrawing.Routes
public import CslibFrontier.Computability.Complexity.Problems.SAT.Incidence
public import CslibFrontier.Foundations.Geometry.Orthogonal.Subdivision

import CslibFrontier.Foundations.Geometry.Orthogonal.Reverse
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Planar Macrocell Route Properties and Unit-Distance Isolation

Establishes unit-subdivided route invariants and mutual unit-distance isolation between variable
loops, literal wires, and clause points assembled along a planar orthogonal drawing of the CNF
incidence graph (`SAT.incidenceGraph`).

## Main definitions

- `layoutUnitRoute`: unit-subdivided route from variable vertex to clause vertex for occurrence `i`.
- `listAppendEquiv`, `flatMapSigmaEquiv`: indexing equivalences for concatenated and flattened
  gadget point/center lists.

## Main results

- `route_properties`: endpoint, nodup, unit-step, and support invariants of `layoutUnitRoute`.
- `same_wire_unit_adj`, `varPoint_not_adj_wireCenter`, `wirePoint_not_adj_other_wireCenter`,
  `wirePoint_adj_varCenter_iff`, `clausePoint_adj_wireCenter_only_last`: unit-distance isolation
  across all macrocell gadgets.
-/

namespace Papers.arxiv_2603_05286

public section

open Cslib.Logic.PL Cslib.Complexity Cslib.Orthogonal

/-- Unit-subdivided route oriented from variable vertex to clause vertex for literal occurrence
index `i`, bounded by per-segment budget `B`. -/
@[expose] def layoutUnitRoute (ψ : CNF ℕ) (d : Graph.OrthogonalDrawing) (B : ℕ) (i : ℕ) :
    List (ℤ × ℤ) :=
  subdivideWithin B (Graph.OrthogonalDrawing.sourceRoute (SAT.incidenceGraph ψ) d i).reverse

/-! ### Generic list-indexing equivalences -/

lemma flatMap_length_eq_sum {α β : Type*} (l : List α) (f : α → List β) :
    (l.flatMap f).length = ∑ k : Fin l.length, (f l[k]).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons, List.length_append, ih]
    simp [Fin.sum_univ_succ]

/-- Equivalence between `Fin l₁.length ⊕ Fin l₂.length` and `Fin (l₁ ++ l₂).length`. -/
def listAppendEquiv {α : Type*} (l₁ l₂ : List α) :
    Fin l₁.length ⊕ Fin l₂.length ≃ Fin (l₁ ++ l₂).length :=
  (finSumFinEquiv).trans (finCongr List.length_append.symm)

lemma listAppendEquiv_inl {α : Type*} (l₁ l₂ : List α) (i : Fin l₁.length) :
    (l₁ ++ l₂)[(listAppendEquiv l₁ l₂ (Sum.inl i)).1] = l₁[i.1] := by
  have hval : (listAppendEquiv l₁ l₂ (Sum.inl i)).1 = i.1 := by
    simp [listAppendEquiv]
  simp only [hval]
  exact List.getElem_append_left i.2

lemma listAppendEquiv_inr {α : Type*} (l₁ l₂ : List α) (j : Fin l₂.length) :
    (l₁ ++ l₂)[(listAppendEquiv l₁ l₂ (Sum.inr j)).1] = l₂[j.1] := by
  have hval : (listAppendEquiv l₁ l₂ (Sum.inr j)).1 = l₁.length + j.1 := by
    simp [listAppendEquiv]
  simp only [hval]
  rw [List.getElem_append_right (by omega)]
  simp

/-- Equivalence between sigma indices of `l` and `f l[k]` and indices of `l.flatMap f`. -/
def flatMapSigmaEquiv {α β : Type*} :
    (l : List α) → (f : α → List β) →
      (Σ k : Fin l.length, Fin (f l[k]).length) ≃ Fin (l.flatMap f).length
  | [], _ =>
    { toFun := fun x => Fin.elim0 x.1
      invFun := fun y => Fin.elim0 y
      left_inv := fun x => Fin.elim0 x.1
      right_inv := fun y => Fin.elim0 y }
  | a :: t, f =>
    let eHead : Fin (f a).length ⊕ (Σ k : Fin t.length, Fin (f t[k]).length) ≃
        Σ k : Fin (a :: t).length, Fin (f (a :: t)[k]).length :=
      { toFun := Sum.elim (fun r => ⟨⟨0, by simp⟩, r⟩)
          (fun x => ⟨⟨x.1.1 + 1, by simp⟩, x.2⟩)
        invFun := fun
          | ⟨⟨0, _⟩, r⟩ => Sum.inl r
          | ⟨⟨k + 1, hk⟩, r⟩ => Sum.inr ⟨⟨k, Nat.lt_of_succ_lt_succ hk⟩, r⟩
        left_inv := by
          rintro (r | ⟨⟨k, hk⟩, r⟩) <;> rfl
        right_inv := by
          rintro ⟨⟨k, hk⟩, r⟩
          cases k <;> rfl }
    eHead.symm.trans
      ((Equiv.sumCongr (Equiv.refl _) (flatMapSigmaEquiv t f)).trans
        (listAppendEquiv (f a) (t.flatMap f)))

lemma flatMapSigmaEquiv_getElem {α β : Type*} (l : List α) (f : α → List β)
    (k : Fin l.length) (r : Fin (f l[k]).length) :
    (l.flatMap f)[(flatMapSigmaEquiv l f ⟨k, r⟩).1] = (f l[k])[r.1] := by
  induction l with
  | nil => exact Fin.elim0 k
  | cons a t ih =>
    rcases k with ⟨k, hk⟩
    cases k with
    | zero =>
      change (f a ++ t.flatMap f)[(listAppendEquiv (f a) (t.flatMap f) (Sum.inl r)).1] = _
      exact listAppendEquiv_inl (f a) (t.flatMap f) r
    | succ k =>
      have hk' : k < t.length := by simp at hk; omega
      change (f a ++ t.flatMap f)[(listAppendEquiv (f a) (t.flatMap f)
        (Sum.inr (flatMapSigmaEquiv t f ⟨⟨k, hk'⟩, r⟩))).1] = _
      rw [listAppendEquiv_inr]
      exact ih ⟨k, hk'⟩ r

/-! ### Properties of unit-subdivided incidence routes in a planar drawing -/

lemma route_properties {ψ : CNF ℕ} {d : Graph.OrthogonalDrawing} {B : ℕ}
    (hd : Graph.IsPlanarOrthogonalDrawing (SAT.incidenceGraph ψ) d)
    (hB : ∀ i < (SAT.incidenceGraph ψ).edges.length,
      ∀ e ∈
        (Graph.OrthogonalDrawing.sourceRoute (SAT.incidenceGraph ψ) d i).reverse.consecutivePairs,
        length e.1 e.2 ≤ B)
    {i : ℕ} (hi : i < (occurrences ψ).length) :
    let G := SAT.incidenceGraph ψ
    let o := (occurrences ψ)[i]
    let u := ψ.distinctVars.idxOf o.lit.1
    let j := o.clause
    let ur := layoutUnitRoute ψ d B i
    u < ψ.distinctVars.length ∧ j < ψ.length ∧
    G.edges[i]'(by rw [SAT.length_edges_incidenceGraph, ← length_occurrences]; exact hi) =
      (u, ψ.distinctVars.length + j) ∧
    ur = subdivide (Graph.OrthogonalDrawing.sourceRoute G d i).reverse ∧
    ur.head? = some (Graph.drawingPosition G d u) ∧
    ur.getLast? = some (Graph.drawingPosition G d (ψ.distinctVars.length + j)) ∧
    2 ≤ ur.length ∧
    ur.Nodup ∧
    (∀ e ∈ ur.consecutivePairs, length e.1 e.2 = 1) ∧
    support ur = support (d.2.getD i []) := by
  set G := SAT.incidenceGraph ψ
  set o := (occurrences ψ)[i]
  set u := ψ.distinctVars.idxOf o.lit.1
  set j := o.clause
  have hiE : i < G.edges.length := by
    rw [SAT.length_edges_incidenceGraph, ← length_occurrences]
    exact hi
  have hedge : G.edges[i]'hiE = (u, ψ.distinctVars.length + j) := by
    simp [G, SAT.incidenceGraph, o, u, j]
  have hbip := SAT.incidenceGraph_bipartite (List.getElem_mem hiE)
  rw [hedge] at hbip
  have hu : u < ψ.distinctVars.length := hbip.1
  have hj : j < ψ.length := by omega
  have hreg := Graph.OrthogonalDrawing.sourceRoute_regular hd hiE
  have horth_rev : IsOrthogonal (Graph.OrthogonalDrawing.sourceRoute G d i).reverse :=
    (isOrthogonal_reverse_iff _).mpr hreg.1
  have hsimp_rev : IsSimple (Graph.OrthogonalDrawing.sourceRoute G d i).reverse :=
    (isSimple_reverse_iff _).mpr hreg.2
  have hur_eq : layoutUnitRoute ψ d B i =
      subdivide (Graph.OrthogonalDrawing.sourceRoute G d i).reverse :=
    subdivideWithin_eq_subdivide horth_rev (hB i hiE)
  have hend := Graph.OrthogonalDrawing.sourceRoute_endpoints hd hiE
  have hstart_eq : Graph.OrthogonalDrawing.sourceStart G d i =
      Graph.drawingPosition G d (ψ.distinctVars.length + j) := by
    simp [Graph.OrthogonalDrawing.sourceStart, List.getElem?_eq_getElem hiE, hedge]
  have hfin_eq : Graph.OrthogonalDrawing.sourceFinish G d i =
      Graph.drawingPosition G d u := by
    simp [Graph.OrthogonalDrawing.sourceFinish, List.getElem?_eq_getElem hiE, hedge]
  have hhead : (layoutUnitRoute ψ d B i).head? = some (Graph.drawingPosition G d u) := by
    rw [hur_eq, subdivide_head, List.head?_reverse, hend.2, hfin_eq]
  have hlast : (layoutUnitRoute ψ d B i).getLast? =
      some (Graph.drawingPosition G d (ψ.distinctVars.length + j)) := by
    rw [hur_eq, subdivide_last horth_rev, List.getLast?_reverse, hend.1, hstart_eq]
  have hlen : 2 ≤ (layoutUnitRoute ψ d B i).length := by
    rcases hr : layoutUnitRoute ψ d B i with _ | ⟨a, _ | ⟨b, t⟩⟩
    · rw [hr] at hhead; simp at hhead
    · rw [hr] at hhead hlast
      simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hhead hlast
      have hne := Graph.OrthogonalDrawing.sourceStart_ne_finish hd hiE
      rw [hstart_eq, hfin_eq] at hne
      exact (hne (hlast.symm.trans hhead)).elim
    · simp
  have hnodup : (layoutUnitRoute ψ d B i).Nodup := by
    rw [hur_eq]
    exact subdivide_nodup horth_rev hsimp_rev
  have hunit : ∀ e ∈ (layoutUnitRoute ψ d B i).consecutivePairs, length e.1 e.2 = 1 := by
    rw [hur_eq]
    exact fun e he => subdivide_unit horth_rev he
  have hsupp : support (layoutUnitRoute ψ d B i) = support (d.2.getD i []) := by
    rw [hur_eq, support_subdivide horth_rev, support_reverse,
      Graph.OrthogonalDrawing.support_sourceRoute]
  exact ⟨hu, hj, hedge, hur_eq, hhead, hlast, hlen, hnodup, hunit, hsupp⟩

private lemma wire_vertex_zone (pol : Bool) {q₀ q₁ : ℤ × ℤ} {rest : List (ℤ × ℤ)}
    (hunit : ∀ e ∈ (q₀ :: q₁ :: rest).consecutivePairs, length e.1 e.2 = 1)
    {idx : ℕ} (hidx : idx < 144 + 160 * rest.length) :
    let v := (wireVertices pol (q₀ :: q₁ :: rest))[idx]'(by rw [wireVertices_length]; exact hidx)
    (idx < 33 ∧
      v = shiftGrid q₀ (rotPoint (q₁.1 - q₀.1, q₁.2 - q₀.2) (localWireStep pol idx)) ∧
      (v.1 - 160 * q₀.1).natAbs ≤ 48 ∧ (v.2 - 160 * q₀.2).natAbs ≤ 48) ∨
    (33 ≤ idx ∧ idx < 144 ∧
      v = (160 * q₀.1 + ((16 + idx : ℕ) : ℤ) * (q₁.1 - q₀.1),
           160 * q₀.2 + ((16 + idx : ℕ) : ℤ) * (q₁.2 - q₀.2))) ∨
    (∃ _ : 144 ≤ idx,
      let s := (idx - 144) / 160
      let k := (idx - 144) % 160
      let e := (q₁ :: rest).consecutivePairs[s]'(by simp [List.consecutivePairs]; omega)
      v = (160 * e.1.1 + (k : ℤ) * (e.2.1 - e.1.1),
           160 * e.1.2 + (k : ℤ) * (e.2.2 - e.1.2))) := by
  have hd0 : IsCardinalDir (q₁.1 - q₀.1, q₁.2 - q₀.2) :=
    isCardinalDir_sub_of_length_eq_one (hunit (q₀, q₁) (by simp [List.consecutivePairs]))
  dsimp only
  by_cases h33 : idx < 33
  · left
    have hlt := wireVertices_getElem_lt pol q₀ q₁ rest idx (by omega)
    have hb := localWireStep_lt_33_bounds pol h33
    refine ⟨h33, hlt, ?_, ?_⟩
    · rw [hlt]
      rw [isCardinalDir_iff] at hd0
      rcases hd0 with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
        rcases h with ⟨h1, h2⟩ <;> simp only [shiftGrid_fst, rotPoint_fst, h1, h2] <;> omega
    · rw [hlt]
      rw [isCardinalDir_iff] at hd0
      rcases hd0 with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
        rcases h with ⟨h1, h2⟩ <;> simp only [shiftGrid_snd, rotPoint_snd, h1, h2] <;> omega
  · by_cases h144 : idx < 144
    · right; left
      refine ⟨by omega, h144, ?_⟩
      rw [wireVertices_getElem_lt pol q₀ q₁ rest idx h144,
        localWireStep_ge_33 pol (by omega), rotPoint_axis]
      rfl
    · right; right
      refine ⟨by omega, ?_⟩
      exact wireVertices_getElem_ge pol q₀ q₁ rest idx (by omega) hidx

private lemma mem_support_of_mem_consecutivePairs {r : Route} {e : Point × Point}
    (he : e ∈ r.consecutivePairs) :
    realPoint e.1 ∈ support r ∧ realPoint e.2 ∈ support r := by
  refine ⟨Or.inr ⟨e, he, left_mem_segment ℝ _ _⟩, Or.inr ⟨e, he, right_mem_segment ℝ _ _⟩⟩

private lemma mem_of_mem_consecutivePairs {α : Type*} {l : List α} {e : α × α}
    (he : e ∈ l.consecutivePairs) : e.1 ∈ l ∧ e.2 ∈ l :=
  ⟨(List.of_mem_zip he).1, List.mem_of_mem_tail (List.of_mem_zip he).2⟩

private lemma consecutivePairs_getElem_pair {α : Type*} (l : List α) (s : ℕ)
    (hs : s < l.consecutivePairs.length) :
    l.consecutivePairs[s]'hs =
      (l[s]'(by
          cases l with
          | nil => simp [List.consecutivePairs] at hs
          | cons a t => simp [List.consecutivePairs] at hs; simp; omega),
       l[s + 1]'(by
          cases l with
          | nil => simp [List.consecutivePairs] at hs
          | cons a t => simp [List.consecutivePairs] at hs; simp; omega)) := by
  cases l with
  | nil => simp [List.consecutivePairs] at hs
  | cons a t => simp [List.consecutivePairs]

private lemma distinct_routes_no_shared_unit_segment
    {ψ : CNF ℕ} {d : Graph.OrthogonalDrawing} {B : ℕ}
    (hd : Graph.IsPlanarOrthogonalDrawing (SAT.incidenceGraph ψ) d)
    (hB : ∀ i < (SAT.incidenceGraph ψ).edges.length,
      ∀ e ∈
        (Graph.OrthogonalDrawing.sourceRoute (SAT.incidenceGraph ψ) d i).reverse.consecutivePairs,
        length e.1 e.2 ≤ B)
    {i₁ i₂ : ℕ} (hi₁ : i₁ < (occurrences ψ).length) (hi₂ : i₂ < (occurrences ψ).length)
    (hne : i₁ ≠ i₂)
    {e₁ e₂ : Point × Point}
    (he₁ : e₁ ∈ (layoutUnitRoute ψ d B i₁).consecutivePairs)
    (he₂ : e₂ ∈ (layoutUnitRoute ψ d B i₂).consecutivePairs) :
    ¬ ((e₁.1 = e₂.1 ∧ e₁.2 = e₂.2) ∨ (e₁.1 = e₂.2 ∧ e₁.2 = e₂.1)) := by
  intro hsame
  have hp₁ := route_properties hd hB hi₁
  have hp₂ := route_properties hd hB hi₂
  have hu₁ : length e₁.1 e₁.2 = 1 := hp₁.2.2.2.2.2.2.2.2.1 e₁ he₁
  have hmid := midpoint_mem_segment_and_not_realPoint hu₁
  set m : ℝ × ℝ := (((e₁.1.1 : ℝ) + (e₁.2.1 : ℝ)) / 2, ((e₁.1.2 : ℝ) + (e₁.2.2 : ℝ)) / 2)
  have hm₁ : m ∈ support (d.2.getD i₁ []) := by
    rw [← hp₁.2.2.2.2.2.2.2.2.2]
    exact Or.inr ⟨e₁, he₁, hmid.1⟩
  have hm₂ : m ∈ support (d.2.getD i₂ []) := by
    rw [← hp₂.2.2.2.2.2.2.2.2.2]
    refine Or.inr ⟨e₂, he₂, ?_⟩
    rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]; exact hmid.1
    · rw [← h1, ← h2]
      unfold Cslib.Orthogonal.segment
      rw [segment_symm]
      exact hmid.1
  have hi₁E : i₁ < (SAT.incidenceGraph ψ).edges.length := by
    rw [SAT.length_edges_incidenceGraph, ← length_occurrences]; exact hi₁
  have hi₂E : i₂ < (SAT.incidenceGraph ψ).edges.length := by
    rw [SAT.length_edges_incidenceGraph, ← length_occurrences]; exact hi₂
  obtain ⟨v, _, _, _, hv⟩ := hd.contacts i₁ hi₁E i₂ hi₂E hne m hm₁ hm₂
  exact hmid.2 (Graph.drawingPosition (SAT.incidenceGraph ψ) d v) hv

private lemma distinct_routes_diff_exit_dir
    {ψ : CNF ℕ} {d : Graph.OrthogonalDrawing} {B : ℕ}
    (hd : Graph.IsPlanarOrthogonalDrawing (SAT.incidenceGraph ψ) d)
    (hB : ∀ i < (SAT.incidenceGraph ψ).edges.length,
      ∀ e ∈
        (Graph.OrthogonalDrawing.sourceRoute (SAT.incidenceGraph ψ) d i).reverse.consecutivePairs,
        length e.1 e.2 ≤ B)
    {i₁ i₂ : ℕ} (hi₁ : i₁ < (occurrences ψ).length) (hi₂ : i₂ < (occurrences ψ).length)
    (hne : i₁ ≠ i₂)
    {q₀ q₁ q₁' : ℤ × ℤ} {r₁ r₂ : List (ℤ × ℤ)}
    (hu₁ : layoutUnitRoute ψ d B i₁ = q₀ :: q₁ :: r₁)
    (hu₂ : layoutUnitRoute ψ d B i₂ = q₀ :: q₁' :: r₂) :
    (q₁.1 - q₀.1, q₁.2 - q₀.2) ≠ (q₁'.1 - q₀.1, q₁'.2 - q₀.2) := by
  intro heq
  have hq : q₁ = q₁' := by
    simp only [Prod.mk.injEq] at heq
    ext <;> omega
  subst hq
  have he₁ : (q₀, q₁) ∈ (layoutUnitRoute ψ d B i₁).consecutivePairs := by
    rw [hu₁]; simp [List.consecutivePairs]
  have he₂ : (q₀, q₁) ∈ (layoutUnitRoute ψ d B i₂).consecutivePairs := by
    rw [hu₂]; simp [List.consecutivePairs]
  exact distinct_routes_no_shared_unit_segment hd hB hi₁ hi₂ hne he₁ he₂ (Or.inl ⟨rfl, rfl⟩)

/-! ### Same-wire, cross-wire, variable-loop, and clause-point unit-distance isolation -/

lemma same_wire_unit_adj (pol : Bool) {q₀ q₁ : ℤ × ℤ} {rest : List (ℤ × ℤ)}
    (hnodup : (q₀ :: q₁ :: rest).Nodup)
    (hunit : ∀ e ∈ (q₀ :: q₁ :: rest).consecutivePairs, length e.1 e.2 = 1)
    {a b : ℕ} (ha : a < 144 + 160 * rest.length) (hb : b < 144 + 160 * rest.length)
    (hclose : length
      ((wireVertices pol (q₀ :: q₁ :: rest))[a]'(by rw [wireVertices_length]; exact ha))
      ((wireVertices pol (q₀ :: q₁ :: rest))[b]'(by rw [wireVertices_length]; exact hb)) = 1) :
    b = a + 1 ∨ a = b + 1 := by
  wlog hle : a ≤ b generalizing a b
  · have hsymm : length
        ((wireVertices pol (q₀ :: q₁ :: rest))[b]'(by rw [wireVertices_length]; exact hb))
        ((wireVertices pol (q₀ :: q₁ :: rest))[a]'(by rw [wireVertices_length]; exact ha)) = 1 := by
      unfold length at hclose ⊢; omega
    exact (this hb ha hsymm (by omega)).symm
  have hd0 : IsCardinalDir (q₁.1 - q₀.1, q₁.2 - q₀.2) :=
    isCardinalDir_sub_of_length_eq_one (hunit (q₀, q₁) (by simp [List.consecutivePairs]))
  have hza := wire_vertex_zone pol hunit ha
  have hzb := wire_vertex_zone pol hunit hb
  rcases hza with ⟨ha33, hva, hbox_a1, hbox_a2⟩ | ⟨ha33, ha144, hva⟩ | ⟨ha144, hva⟩
  · -- `a < 33`
    by_cases hb144 : b < 144
    · rw [wireVertices_getElem_lt pol q₀ q₁ rest a (by omega),
        wireVertices_getElem_lt pol q₀ q₁ rest b hb144,
        shiftGrid_length, rotPoint_length hd0] at hclose
      exact (localWireStep_unit_adj_iff pol (by omega) hb144).mp hclose
    · push Not at hb144
      have hvb := wireVertices_getElem_ge pol q₀ q₁ rest b hb144 hb
      let s := (b - 144) / 160
      let k := (b - 144) % 160
      have hs : s < (q₁ :: rest).consecutivePairs.length := by
        simp [s, List.consecutivePairs]; omega
      let e := (q₁ :: rest).consecutivePairs[s]'hs
      have hue : length e.1 e.2 = 1 := hunit e (List.mem_cons_of_mem (q₀, q₁) (List.getElem_mem hs))
      rw [hvb] at hclose
      have hq0 := box49_axis_contact (q := q₀) hue (by omega : (0 : ℤ) ≤ k)
        (by omega : (k : ℤ) ≤ 160) ⟨by omega, by omega⟩ (le_of_eq hclose)
      have he_mems := mem_of_mem_consecutivePairs (List.getElem_mem hs)
      have hq0_not : q₀ ∉ q₁ :: rest := (List.nodup_cons.mp hnodup).1
      rcases hq0 with hq0 | hq0
      · exact (hq0_not (hq0 ▸ he_mems.1)).elim
      · exact (hq0_not (hq0 ▸ he_mems.2)).elim
  · -- `33 ≤ a < 144`
    by_cases hb144 : b < 144
    · rw [wireVertices_getElem_lt pol q₀ q₁ rest a ha144,
        wireVertices_getElem_lt pol q₀ q₁ rest b hb144,
        shiftGrid_length, rotPoint_length hd0] at hclose
      exact (localWireStep_unit_adj_iff pol ha144 hb144).mp hclose
    · push Not at hb144
      have hvb := wireVertices_getElem_ge pol q₀ q₁ rest b hb144 hb
      let s := (b - 144) / 160
      let k := (b - 144) % 160
      have hs : s < (q₁ :: rest).consecutivePairs.length := by
        simp [s, List.consecutivePairs]; omega
      let e := (q₁ :: rest).consecutivePairs[s]'hs
      have hue : length e.1 e.2 = 1 := hunit e (List.mem_cons_of_mem (q₀, q₁) (List.getElem_mem hs))
      have hu0 : length q₀ q₁ = 1 := hunit (q₀, q₁) (by simp [List.consecutivePairs])
      rw [hva, hvb] at hclose
      have hcont := axis_segment_unit_contact hu0 hue (by omega) (by omega) (by omega) (by omega)
        (le_of_eq hclose)
      have hcp := consecutivePairs_getElem_pair (q₁ :: rest) s hs
      have he_mems := mem_of_mem_consecutivePairs (List.getElem_mem hs)
      have hq0_not : q₀ ∉ q₁ :: rest := (List.nodup_cons.mp hnodup).1
      rcases hcont with (⟨h1, _⟩ | ⟨h2, _⟩) | ⟨q, hq1, hq2, hza1, hza2, hzb1, hzb2⟩
      · exact (hq0_not (h1 ▸ he_mems.1)).elim
      · exact (hq0_not (h2 ▸ he_mems.2)).elim
      · rcases hq1 with hq1 | hq1
        · subst hq1
          rcases hq2 with hq2 | hq2
          · exact (hq0_not (hq2 ▸ he_mems.1)).elim
          · exact (hq0_not (hq2 ▸ he_mems.2)).elim
        · -- `q = q₁`
          rw [hq1] at hq2 hza1 hza2 hzb1 hzb2
          have ha143 : a = 143 := by
            rw [isCardinalDir_iff] at hd0
            rcases hd0 with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
              rcases h with ⟨h1, h2⟩ <;> rw [h1] at hza1 <;> rw [h2] at hza2 <;> omega
          have hq1_not : q₁ ∉ rest := (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1
          have hs0 : s = 0 := by
            by_contra hsne
            rcases hq2 with hq2 | hq2
            · have : q₁ = (q₁ :: rest)[s]'(by simp [List.consecutivePairs] at hs; simp; omega) := by
                change q₁ = ((q₁ :: rest).consecutivePairs[s]'hs).1 at hq2
                exact hq2.trans (congrArg Prod.fst hcp)
              have hmem : q₁ ∈ rest := by
                cases hs_eq : s with
                | zero => exact (hsne hs_eq).elim
                | succ s' =>
                  simp only [hs_eq, List.getElem_cons_succ] at this
                  exact this ▸ List.getElem_mem _
              exact hq1_not hmem
            · have : q₁ =
                  (q₁ :: rest)[s + 1]'(by simp [List.consecutivePairs] at hs; simp; omega) := by
                change q₁ = ((q₁ :: rest).consecutivePairs[s]'hs).2 at hq2
                exact hq2.trans (congrArg Prod.snd hcp)
              rw [List.getElem_cons_succ] at this
              exact hq1_not (this ▸ List.getElem_mem _)
          have he1_eq : e.1 = q₁ := by
            change ((q₁ :: rest).consecutivePairs[s]'hs).1 = q₁
            rw [hcp]; simp [hs0]
          have hde : IsCardinalDir (e.2.1 - e.1.1, e.2.2 - e.1.2) :=
            isCardinalDir_sub_of_length_eq_one hue
          have hk_le1 : k ≤ 1 := by
            change (((160 * e.1.1 + (k : ℤ) * (e.2.1 - e.1.1)) - 160 * q₁.1).natAbs ≤ 1) at hzb1
            change (((160 * e.1.2 + (k : ℤ) * (e.2.2 - e.1.2)) - 160 * q₁.2).natAbs ≤ 1) at hzb2
            rw [isCardinalDir_iff] at hde
            rcases hde with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
              rcases h with ⟨h1, h2⟩ <;> rw [h1] at hzb1 <;> rw [h2] at hzb2 <;>
              rw [he1_eq] at hzb1 hzb2 <;> omega
          have hk0 : k = 0 := by
            by_contra hkne
            have hk1 : k = 1 := by omega
            change length
              (160 * q₀.1 + ((16 + a : ℕ) : ℤ) * (q₁.1 - q₀.1),
               160 * q₀.2 + ((16 + a : ℕ) : ℤ) * (q₁.2 - q₀.2))
              (160 * e.1.1 + (k : ℤ) * (e.2.1 - e.1.1),
               160 * e.1.2 + (k : ℤ) * (e.2.2 - e.1.2)) = 1 at hclose
            rw [ha143, hk1, he1_eq] at hclose
            rw [isCardinalDir_iff] at hd0 hde
            unfold length at hclose
            rcases hd0 with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
              rcases h with ⟨h1, h2⟩ <;>
              rcases hde with h' | h' | h' | h' <;> simp only [Prod.mk.injEq] at h' <;>
              rcases h' with ⟨h1', h2'⟩
            all_goals
              rw [he1_eq] at h1' h2'
              rw [h1, h2, h1', h2'] at hclose
              omega
          left; omega
  · -- `144 ≤ a ≤ b`
    have hb144 : 144 ≤ b := by omega
    have hvb := wireVertices_getElem_ge pol q₀ q₁ rest b hb144 hb
    let s₁ := (a - 144) / 160
    let k₁ := (a - 144) % 160
    let s₂ := (b - 144) / 160
    let k₂ := (b - 144) % 160
    have hs₁ : s₁ < (q₁ :: rest).consecutivePairs.length := by
      simp [s₁, List.consecutivePairs]; omega
    have hs₂ : s₂ < (q₁ :: rest).consecutivePairs.length := by
      simp [s₂, List.consecutivePairs]; omega
    let e₁ := (q₁ :: rest).consecutivePairs[s₁]'hs₁
    let e₂ := (q₁ :: rest).consecutivePairs[s₂]'hs₂
    have hu₁ : length e₁.1 e₁.2 = 1 :=
      hunit e₁ (List.mem_cons_of_mem (q₀, q₁) (List.getElem_mem hs₁))
    have hu₂ : length e₂.1 e₂.2 = 1 :=
      hunit e₂ (List.mem_cons_of_mem (q₀, q₁) (List.getElem_mem hs₂))
    have hcp₁ := consecutivePairs_getElem_pair (q₁ :: rest) s₁ hs₁
    have hcp₂ := consecutivePairs_getElem_pair (q₁ :: rest) s₂ hs₂
    have hnd_tail : (q₁ :: rest).Nodup := (List.nodup_cons.mp hnodup).2
    rw [hva, hvb] at hclose
    have hsame_seg : s₁ = s₂ → b = a + 1 ∨ a = b + 1 := by
      intro hseq
      have heeq : e₂ = e₁ := by simp [e₁, e₂, hseq]
      change length
        (160 * e₁.1.1 + (k₁ : ℤ) * (e₁.2.1 - e₁.1.1),
         160 * e₁.1.2 + (k₁ : ℤ) * (e₁.2.2 - e₁.1.2))
        (160 * e₂.1.1 + (k₂ : ℤ) * (e₂.2.1 - e₂.1.1),
         160 * e₂.1.2 + (k₂ : ℤ) * (e₂.2.2 - e₂.1.2)) = 1 at hclose
      rw [heeq] at hclose
      have hde : IsCardinalDir (e₁.2.1 - e₁.1.1, e₁.2.2 - e₁.1.2) :=
        isCardinalDir_sub_of_length_eq_one hu₁
      rw [isCardinalDir_iff] at hde
      unfold length at hclose
      rcases hde with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
        rcases h with ⟨h1, h2⟩ <;> rw [h1, h2] at hclose <;> dsimp only at hclose <;> omega
    have hcont := axis_segment_unit_contact hu₁ hu₂ (by omega) (by omega) (by omega) (by omega)
      (le_of_eq hclose)
    rcases hcont with (⟨h1, _⟩ | ⟨h1, h2⟩) | ⟨q, hq1, hq2, hza1, hza2, hzb1, hzb2⟩
    · have : s₁ = s₂ := by
        change e₁.1 = e₂.1 at h1
        rw [show e₁ = _ from hcp₁, show e₂ = _ from hcp₂] at h1
        exact hnd_tail.getElem_inj_iff.mp h1
      exact hsame_seg this
    · change e₁.1 = e₂.2 at h1
      change e₁.2 = e₂.1 at h2
      rw [show e₁ = _ from hcp₁, show e₂ = _ from hcp₂] at h1 h2
      have := hnd_tail.getElem_inj_iff.mp h1
      have := hnd_tail.getElem_inj_iff.mp h2
      omega
    · by_cases hseq : s₁ = s₂
      · exact hsame_seg hseq
      · have hs_lt : s₁ < s₂ := by omega
        have hidx_eq : s₂ = s₁ + 1 ∧ q = e₁.2 ∧ q = e₂.1 := by
          rcases hq1 with rfl | rfl <;> rcases hq2 with hq2 | hq2
          · rw [show e₁ = _ from hcp₁, show e₂ = _ from hcp₂] at hq2
            have := hnd_tail.getElem_inj_iff.mp hq2; omega
          · rw [show e₁ = _ from hcp₁, show e₂ = _ from hcp₂] at hq2
            have := hnd_tail.getElem_inj_iff.mp hq2; omega
          · rw [show e₁ = _ from hcp₁, show e₂ = _ from hcp₂] at hq2
            have := hnd_tail.getElem_inj_iff.mp hq2
            exact ⟨by omega, rfl, by rw [show e₁ = _ from hcp₁, show e₂ = _ from hcp₂]; exact hq2⟩
          · rw [show e₁ = _ from hcp₁, show e₂ = _ from hcp₂] at hq2
            have := hnd_tail.getElem_inj_iff.mp hq2; omega
        rcases hidx_eq with ⟨hs_succ, rfl, hq_e2⟩
        have hde₁ : IsCardinalDir (e₁.2.1 - e₁.1.1, e₁.2.2 - e₁.1.2) :=
          isCardinalDir_sub_of_length_eq_one hu₁
        have hde₂ : IsCardinalDir (e₂.2.1 - e₂.1.1, e₂.2.2 - e₂.1.2) :=
          isCardinalDir_sub_of_length_eq_one hu₂
        have hk1_159 : k₁ = 159 := by
          rw [isCardinalDir_iff] at hde₁
          rcases hde₁ with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
            rcases h with ⟨h1, h2⟩ <;> rw [h1] at hza1 <;> rw [h2] at hza2 <;> omega
        have hk2_le1 : k₂ ≤ 1 := by
          change (((160 * e₂.1.1 + (k₂ : ℤ) * (e₂.2.1 - e₂.1.1)) - 160 * e₁.2.1).natAbs ≤ 1) at hzb1
          change (((160 * e₂.1.2 + (k₂ : ℤ) * (e₂.2.2 - e₂.1.2)) - 160 * e₁.2.2).natAbs ≤ 1) at hzb2
          rw [isCardinalDir_iff] at hde₂
          rcases hde₂ with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
            rcases h with ⟨h1, h2⟩ <;> rw [h1] at hzb1 <;> rw [h2] at hzb2 <;>
            rw [← hq_e2] at hzb1 hzb2 <;> omega
        have hk2_0 : k₂ = 0 := by
          by_contra hkne
          have hk2_1 : k₂ = 1 := by omega
          change length
            (160 * e₁.1.1 + (k₁ : ℤ) * (e₁.2.1 - e₁.1.1),
             160 * e₁.1.2 + (k₁ : ℤ) * (e₁.2.2 - e₁.1.2))
            (160 * e₂.1.1 + (k₂ : ℤ) * (e₂.2.1 - e₂.1.1),
             160 * e₂.1.2 + (k₂ : ℤ) * (e₂.2.2 - e₂.1.2)) = 1 at hclose
          rw [hk1_159, hk2_1, ← hq_e2] at hclose
          rw [isCardinalDir_iff] at hde₁ hde₂
          unfold length at hclose
          rcases hde₁ with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
            rcases h with ⟨h1, h2⟩ <;>
            rcases hde₂ with h' | h' | h' | h' <;> simp only [Prod.mk.injEq] at h' <;>
            rcases h' with ⟨h1', h2'⟩
          all_goals
            rw [← hq_e2] at h1' h2'
            rw [h1, h2, h1', h2'] at hclose
            omega
        left; omega

private lemma tail_segment_contact {q₀ q₁ : Point} {rest : Route} {q p : Point} {idx : ℕ}
    (hunit : ∀ e ∈ (q₀ :: q₁ :: rest).consecutivePairs, length e.1 e.2 = 1)
    (hge : 144 ≤ idx) (hlt : idx < 144 + 160 * rest.length)
    (hqbox : (p.1 - 160 * q.1).natAbs ≤ 49 ∧ (p.2 - 160 * q.2).natAbs ≤ 49)
    {v : Point}
    (hv : v =
      (160 * ((q₁ :: rest).consecutivePairs[(idx - 144) / 160]'(by
        simp [List.consecutivePairs]; omega)).1.1 +
        (((idx - 144) % 160 : ℕ) : ℤ) *
          (((q₁ :: rest).consecutivePairs[(idx - 144) / 160]'(by
            simp [List.consecutivePairs]; omega)).2.1 -
           ((q₁ :: rest).consecutivePairs[(idx - 144) / 160]'(by
            simp [List.consecutivePairs]; omega)).1.1),
       160 * ((q₁ :: rest).consecutivePairs[(idx - 144) / 160]'(by
        simp [List.consecutivePairs]; omega)).1.2 +
        (((idx - 144) % 160 : ℕ) : ℤ) *
          (((q₁ :: rest).consecutivePairs[(idx - 144) / 160]'(by
            simp [List.consecutivePairs]; omega)).2.2 -
           ((q₁ :: rest).consecutivePairs[(idx - 144) / 160]'(by
            simp [List.consecutivePairs]; omega)).1.2)))
    (hclose : length p v ≤ 1) :
    ∃ (hseg : (idx - 144) / 160 < (q₁ :: rest).consecutivePairs.length),
      let e := (q₁ :: rest).consecutivePairs[(idx - 144) / 160]'hseg
      e ∈ (q₀ :: q₁ :: rest).consecutivePairs ∧ (q = e.1 ∨ q = e.2) ∧ q ∈ q₁ :: rest := by
  have hseg : (idx - 144) / 160 < (q₁ :: rest).consecutivePairs.length := by
    simp [List.consecutivePairs]; omega
  let e := (q₁ :: rest).consecutivePairs[(idx - 144) / 160]'hseg
  have he_mem : e ∈ (q₀ :: q₁ :: rest).consecutivePairs :=
    List.mem_cons_of_mem (q₀, q₁) (List.getElem_mem hseg)
  rw [hv] at hclose
  have hq_hit := box49_axis_contact (q := q) (hunit e he_mem)
    (by omega : (0 : ℤ) ≤ (((idx - 144) % 160 : ℕ) : ℤ))
    (by omega : (((idx - 144) % 160 : ℕ) : ℤ) ≤ 160) hqbox hclose
  have he_mems := mem_of_mem_consecutivePairs (List.getElem_mem hseg)
  refine ⟨hseg, he_mem, hq_hit, ?_⟩
  rcases hq_hit with hq | hq
  · exact hq ▸ he_mems.1
  · exact hq ▸ he_mems.2

lemma varPoint_not_adj_wireCenter
    {ψ : CNF ℕ} {d : Graph.OrthogonalDrawing} {B : ℕ}
    (hd : Graph.IsPlanarOrthogonalDrawing (SAT.incidenceGraph ψ) d)
    (hB : ∀ i < (SAT.incidenceGraph ψ).edges.length,
      ∀ e ∈
        (Graph.OrthogonalDrawing.sourceRoute (SAT.incidenceGraph ψ) d i).reverse.consecutivePairs,
        length e.1 e.2 ≤ B)
    {u r : ℕ} (hu : u < ψ.distinctVars.length) (hr : r < 128)
    {i s : ℕ} (hi : i < (occurrences ψ).length)
    (hs : s < (wireCenters (occurrences ψ)[i].lit.2 (layoutUnitRoute ψ d B i)).length) :
    length
      ((varLoopPoints (Graph.drawingPosition (SAT.incidenceGraph ψ) d u))[r]'(by
        rw [varLoopPoints_length]; exact hr))
      ((wireCenters (occurrences ψ)[i].lit.2 (layoutUnitRoute ψ d B i))[s]'hs) ≠ 1 := by
  intro hclose
  set G := SAT.incidenceGraph ψ
  have hp := route_properties hd hB hi
  rcases hroute : layoutUnitRoute ψ d B i with _ | ⟨q₀, _ | ⟨q₁, rest⟩⟩
  · rw [hroute] at hp; simp at hp
  · rw [hroute] at hp; simp at hp
  · have hq0 : q₀ = Graph.drawingPosition G d (ψ.distinctVars.idxOf (occurrences ψ)[i].lit.1) := by
      have := hp.2.2.2.2.1; rw [hroute] at this; simpa using this
    have hnodup : (q₀ :: q₁ :: rest).Nodup := hroute ▸ hp.2.2.2.2.2.2.2.1
    have hunit : ∀ e ∈ (q₀ :: q₁ :: rest).consecutivePairs, length e.1 e.2 = 1 :=
      hroute ▸ hp.2.2.2.2.2.2.2.2.1
    have hsupp : support (q₀ :: q₁ :: rest) = support (d.2.getD i []) :=
      hroute ▸ hp.2.2.2.2.2.2.2.2.2
    have hs' : s < 72 + 80 * rest.length := by
      rw [hroute, wireCenters_length] at hs; exact hs
    have hctr_eq : (wireCenters (occurrences ψ)[i].lit.2 (layoutUnitRoute ψ d B i))[s]'hs =
        (wireVertices (occurrences ψ)[i].lit.2 (q₀ :: q₁ :: rest))[2 * s + 1]'(by
          rw [wireVertices_length]; omega) := by
      have := wireCenters_getElem_eq (occurrences ψ)[i].lit.2 q₀ q₁ rest s hs'
      simpa [hroute] using this
    rw [hctr_eq, varLoopPoints_getElem _ r hr] at hclose
    change length (shiftGrid (Graph.drawingPosition G d u) (loopStep (2 * r))) _ = 1 at hclose
    have hlb := loopStep_bounds (k := 2 * r) (by omega)
    have hvp1 : ((shiftGrid (Graph.drawingPosition G d u) (loopStep (2 * r))).1 -
        160 * (Graph.drawingPosition G d u).1).natAbs ≤ 49 := by
      rw [shiftGrid_fst]; omega
    have hvp2 : ((shiftGrid (Graph.drawingPosition G d u) (loopStep (2 * r))).2 -
        160 * (Graph.drawingPosition G d u).2).natAbs ≤ 49 := by
      rw [shiftGrid_snd]; omega
    have hpos_u_mem : u ∈ G.vertices := by
      simp only [G, SAT.incidenceGraph, List.mem_range]; omega
    have hiE : i < G.edges.length := by
      rw [SAT.length_edges_incidenceGraph, ← length_occurrences]; exact hi
    have hzone := wire_vertex_zone (occurrences ψ)[i].lit.2 hunit (idx := 2 * s + 1) (by omega)
    rcases hzone with ⟨_, _, hbx1, hbx2⟩ | ⟨_, h144, hv⟩ | ⟨hge144, hv⟩
    · -- `2 * s + 1 < 33`
      have hpos_eq : Graph.drawingPosition G d u = q₀ := by
        by_contra hne
        have h1 : (Graph.drawingPosition G d u).1 ≠ q₀.1 ∨
            (Graph.drawingPosition G d u).2 ≠ q₀.2 := by
          by_contra h; push Not at h; exact hne (Prod.ext h.1 h.2)
        unfold length at hclose
        rw [shiftGrid_fst, shiftGrid_snd] at hclose
        rcases h1 with h1 | h1 <;> omega
      rw [hpos_eq, wireVertices_getElem_lt _ q₀ q₁ rest (2 * s + 1) (by omega),
        shiftGrid_length] at hclose
      have hsymm : length (rotPoint (q₁.1 - q₀.1, q₁.2 - q₀.2)
          (localWireStep (occurrences ψ)[i].lit.2 (2 * s + 1))) (loopStep (2 * r)) = 1 := by
        unfold length at hclose ⊢; omega
      have htap := (localWireStep_tap_contact _ (by omega) (by omega)
        (isCardinalDir_sub_of_length_eq_one
          (hunit (q₀, q₁) (by simp [List.consecutivePairs])))).mp hsymm
      omega
    · -- `33 ≤ 2 * s + 1 < 144`
      rw [hv] at hclose
      have hq_hit := box49_axis_contact (q := Graph.drawingPosition G d u)
        (hunit (q₀, q₁) (by simp [List.consecutivePairs]))
        (by omega : (0 : ℤ) ≤ ((16 + (2 * s + 1) : ℕ) : ℤ))
        (by omega : ((16 + (2 * s + 1) : ℕ) : ℤ) ≤ 160)
        ⟨hvp1, hvp2⟩ (le_of_eq hclose)
      dsimp only at hq_hit
      rcases hq_hit with hpos_eq | hpos_eq
      · rw [hpos_eq] at hclose
        have hd0 : IsCardinalDir (q₁.1 - q₀.1, q₁.2 - q₀.2) :=
          isCardinalDir_sub_of_length_eq_one (hunit (q₀, q₁) (by simp [List.consecutivePairs]))
        rw [isCardinalDir_iff] at hd0
        unfold length at hclose
        rw [shiftGrid_fst, shiftGrid_snd] at hclose
        rcases hd0 with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
          rcases h with ⟨h1, h2⟩ <;> rw [h1, h2] at hclose <;> omega
      · have hmem_supp : realPoint (Graph.drawingPosition G d u) ∈ support (d.2.getD i []) := by
          rw [← hsupp, hpos_eq]
          exact Or.inl ⟨q₁, by simp, rfl⟩
        have hav := hd.avoidsVertices i hiE u hpos_u_mem hmem_supp
        rw [hp.2.2.1] at hav; dsimp only at hav
        rcases hav with rfl | hbad
        · have hq0_eq : q₀ = q₁ := hq0.trans hpos_eq
          exact (List.nodup_cons.mp hnodup).1 (by simp [hq0_eq])
        · omega
    · -- `144 ≤ 2 * s + 1`
      obtain ⟨_, _, _, hmem_tail⟩ := tail_segment_contact hunit hge144 (by omega) ⟨hvp1, hvp2⟩ hv
        (le_of_eq hclose)
      have hmem_supp : realPoint (Graph.drawingPosition G d u) ∈ support (d.2.getD i []) := by
        rw [← hsupp]
        exact Or.inl ⟨_, List.mem_cons_of_mem q₀ hmem_tail, rfl⟩
      have hav := hd.avoidsVertices i hiE u hpos_u_mem hmem_supp
      rw [hp.2.2.1] at hav; dsimp only at hav
      rcases hav with rfl | hbad
      · rw [← hq0] at hmem_tail
        exact (List.nodup_cons.mp hnodup).1 hmem_tail
      · omega

lemma wirePoint_not_adj_other_wireCenter
    {ψ : CNF ℕ} {d : Graph.OrthogonalDrawing} {B : ℕ}
    (hd : Graph.IsPlanarOrthogonalDrawing (SAT.incidenceGraph ψ) d)
    (hB : ∀ i < (SAT.incidenceGraph ψ).edges.length,
      ∀ e ∈
        (Graph.OrthogonalDrawing.sourceRoute (SAT.incidenceGraph ψ) d i).reverse.consecutivePairs,
        length e.1 e.2 ≤ B)
    {i₁ i₂ : ℕ} (hi₁ : i₁ < (occurrences ψ).length) (hi₂ : i₂ < (occurrences ψ).length)
    (hne : i₁ ≠ i₂)
    {r₁ r₂ : ℕ}
    (hr₁ : r₁ < (wirePoints (occurrences ψ)[i₁].lit.2 (layoutUnitRoute ψ d B i₁)).length)
    (hr₂ : r₂ < (wireCenters (occurrences ψ)[i₂].lit.2 (layoutUnitRoute ψ d B i₂)).length) :
    length
      ((wirePoints (occurrences ψ)[i₁].lit.2 (layoutUnitRoute ψ d B i₁))[r₁]'hr₁)
      ((wireCenters (occurrences ψ)[i₂].lit.2 (layoutUnitRoute ψ d B i₂))[r₂]'hr₂) ≠ 1 := by
  intro hclose
  set G := SAT.incidenceGraph ψ
  have hp₁ := route_properties hd hB hi₁
  have hp₂ := route_properties hd hB hi₂
  have hi₁E : i₁ < G.edges.length := by
    rw [SAT.length_edges_incidenceGraph, ← length_occurrences]; exact hi₁
  have hi₂E : i₂ < G.edges.length := by
    rw [SAT.length_edges_incidenceGraph, ← length_occurrences]; exact hi₂
  rcases hu₁ : layoutUnitRoute ψ d B i₁ with _ | ⟨q₀₁, _ | ⟨q₁₁, rest₁⟩⟩
  · rw [hu₁] at hp₁; simp at hp₁
  · rw [hu₁] at hp₁; simp at hp₁
  · rcases hu₂ : layoutUnitRoute ψ d B i₂ with _ | ⟨q₀₂, _ | ⟨q₁₂, rest₂⟩⟩
    · rw [hu₂] at hp₂; simp at hp₂
    · rw [hu₂] at hp₂; simp at hp₂
    · have hq0₁ :
          q₀₁ = Graph.drawingPosition G d (ψ.distinctVars.idxOf (occurrences ψ)[i₁].lit.1) := by
        have := hp₁.2.2.2.2.1; rw [hu₁] at this; simpa using this
      have hq0₂ :
          q₀₂ = Graph.drawingPosition G d (ψ.distinctVars.idxOf (occurrences ψ)[i₂].lit.1) := by
        have := hp₂.2.2.2.2.1; rw [hu₂] at this; simpa using this
      have hqL₁ : (q₀₁ :: q₁₁ :: rest₁).getLast (by simp) =
          Graph.drawingPosition G d (ψ.distinctVars.length + (occurrences ψ)[i₁].clause) := by
        have := hp₁.2.2.2.2.2.1; rw [hu₁, List.getLast?_eq_some_getLast (by simp)] at this
        exact Option.some.inj this
      have hnd₁ : (q₀₁ :: q₁₁ :: rest₁).Nodup := hu₁ ▸ hp₁.2.2.2.2.2.2.2.1
      have hnd₂ : (q₀₂ :: q₁₂ :: rest₂).Nodup := hu₂ ▸ hp₂.2.2.2.2.2.2.2.1
      have hunit₁ : ∀ e ∈ (q₀₁ :: q₁₁ :: rest₁).consecutivePairs, length e.1 e.2 = 1 :=
        hu₁ ▸ hp₁.2.2.2.2.2.2.2.2.1
      have hunit₂ : ∀ e ∈ (q₀₂ :: q₁₂ :: rest₂).consecutivePairs, length e.1 e.2 = 1 :=
        hu₂ ▸ hp₂.2.2.2.2.2.2.2.2.1
      have hsupp₁ : support (q₀₁ :: q₁₁ :: rest₁) = support (d.2.getD i₁ []) :=
        hu₁ ▸ hp₁.2.2.2.2.2.2.2.2.2
      have hsupp₂ : support (q₀₂ :: q₁₂ :: rest₂) = support (d.2.getD i₂ []) :=
        hu₂ ▸ hp₂.2.2.2.2.2.2.2.2.2
      have hr₁' : r₁ < 72 + 80 * rest₁.length := by
        rw [hu₁, wirePoints_length] at hr₁; exact hr₁
      have hr₂' : r₂ < 72 + 80 * rest₂.length := by
        rw [hu₂, wireCenters_length] at hr₂; exact hr₂
      have hv₁_eq : (wirePoints (occurrences ψ)[i₁].lit.2 (layoutUnitRoute ψ d B i₁))[r₁]'hr₁ =
          (wireVertices (occurrences ψ)[i₁].lit.2 (q₀₁ :: q₁₁ :: rest₁))[2 * r₁]'(by
            rw [wireVertices_length]; omega) := by
        simpa [hu₁] using wirePoints_getElem_eq (occurrences ψ)[i₁].lit.2 q₀₁ q₁₁ rest₁ r₁ hr₁'
      have hv₂_eq : (wireCenters (occurrences ψ)[i₂].lit.2 (layoutUnitRoute ψ d B i₂))[r₂]'hr₂ =
          (wireVertices (occurrences ψ)[i₂].lit.2 (q₀₂ :: q₁₂ :: rest₂))[2 * r₂ + 1]'(by
            rw [wireVertices_length]; omega) := by
        simpa [hu₂] using wireCenters_getElem_eq (occurrences ψ)[i₂].lit.2 q₀₂ q₁₂ rest₂ r₂ hr₂'
      rw [hv₁_eq, hv₂_eq] at hclose
      -- Helper: any contact between `v₁` (in `B_48(q₀₁)`) and axis of wire 2 contradicts `diff_dir`
      have hbox1_vs_axis2 : ∀ (e₂ : Point × Point) (t₂ : ℤ),
          e₂ ∈ (q₀₂ :: q₁₂ :: rest₂).consecutivePairs →
          2 * r₁ < 144 →
          (((wireVertices (occurrences ψ)[i₁].lit.2 (q₀₁ :: q₁₁ :: rest₁))[2 * r₁]'(by
              rw [wireVertices_length]; omega)).1 - 160 * q₀₁.1).natAbs ≤ 48 →
          (((wireVertices (occurrences ψ)[i₁].lit.2 (q₀₁ :: q₁₁ :: rest₁))[2 * r₁]'(by
              rw [wireVertices_length]; omega)).2 - 160 * q₀₁.2).natAbs ≤ 48 →
          0 ≤ t₂ → t₂ ≤ 160 →
          (wireVertices (occurrences ψ)[i₂].lit.2 (q₀₂ :: q₁₂ :: rest₂))[2 * r₂ + 1]'(by
              rw [wireVertices_length]; omega) =
            (160 * e₂.1.1 + t₂ * (e₂.2.1 - e₂.1.1), 160 * e₂.1.2 + t₂ * (e₂.2.2 - e₂.1.2)) →
          (2 * r₂ + 1 < 144 ∨ e₂ ∈ (q₁₂ :: rest₂).consecutivePairs) →
          False := by
        intro e₂ t₂ he₂ h2r₁ hbx1 hbx2 ht₂0 ht₂160 hv₂ hcase2
        have hq0₁_hit := box49_axis_contact (q := q₀₁) (hunit₂ e₂ he₂) ht₂0 ht₂160
          ⟨by omega, by omega⟩ (hv₂ ▸ le_of_eq hclose)
        have hmem_supp2 : realPoint q₀₁ ∈ support (d.2.getD i₂ []) := by
          rw [← hsupp₂]
          rcases hq0₁_hit with hq | hq
          · exact hq ▸ (mem_support_of_mem_consecutivePairs he₂).1
          · exact hq ▸ (mem_support_of_mem_consecutivePairs he₂).2
        have hu1_mem : ψ.distinctVars.idxOf (occurrences ψ)[i₁].lit.1 ∈ G.vertices := by
          simp only [G, SAT.incidenceGraph, List.mem_range]; omega
        have hav := hd.avoidsVertices i₂ hi₂E _ hu1_mem (hq0₁ ▸ hmem_supp2)
        rw [hp₂.2.2.1] at hav; dsimp only at hav
        rcases hav with hu_eq | hbad
        · have hq_eq : q₀₁ = q₀₂ := hq0₁.trans (by rw [hu_eq, ← hq0₂])
          rcases hcase2 with h2r₂ | he₂_tail
          · rw [wireVertices_getElem_lt _ q₀₁ q₁₁ rest₁ (2 * r₁) h2r₁,
              wireVertices_getElem_lt _ q₀₂ q₁₂ rest₂ (2 * r₂ + 1) h2r₂, hq_eq,
              shiftGrid_length] at hclose
            have hdiff := distinct_routes_diff_exit_dir hd hB hi₁ hi₂ hne (hq_eq ▸ hu₁) hu₂
            have hgt := localWireStep_diff_dir_disjoint
              (occurrences ψ)[i₁].lit.2 (occurrences ψ)[i₂].lit.2
              (t₁ := 2 * r₁) (t₂ := 2 * r₂ + 1) h2r₁ h2r₂
              (isCardinalDir_sub_of_length_eq_one
                (hq_eq ▸ hunit₁ (q₀₁, q₁₁) (by simp [List.consecutivePairs])))
              (isCardinalDir_sub_of_length_eq_one
                (hunit₂ (q₀₂, q₁₂) (by simp [List.consecutivePairs])))
              hdiff
            dsimp only at hgt
            omega
          · have hq0₂_not : q₀₂ ∉ q₁₂ :: rest₂ := (List.nodup_cons.mp hnd₂).1
            rw [hq_eq] at hq0₁_hit
            rcases hq0₁_hit with hq | hq
            · exact hq0₂_not (hq ▸ (List.of_mem_zip he₂_tail).1)
            · exact hq0₂_not (hq ▸ List.mem_of_mem_tail (List.of_mem_zip he₂_tail).2)
        · omega
      -- Axis-vs-axis helper: handles all `(33 ≤ idx₁, 33 ≤ idx₂)` cases uniformly
      have haxis_vs_axis : ∀ (e₁ e₂ : Point × Point) (t₁ t₂ : ℤ),
          e₁ ∈ (q₀₁ :: q₁₁ :: rest₁).consecutivePairs →
          e₂ ∈ (q₀₂ :: q₁₂ :: rest₂).consecutivePairs →
          0 ≤ t₁ → t₁ ≤ 158 → t₁ % 2 = 0 →
          (e₁ = (q₀₁, q₁₁) → 49 ≤ t₁) →
          0 ≤ t₂ → t₂ ≤ 159 →
          (wireVertices (occurrences ψ)[i₁].lit.2 (q₀₁ :: q₁₁ :: rest₁))[2 * r₁]'(by
              rw [wireVertices_length]; omega) =
            (160 * e₁.1.1 + t₁ * (e₁.2.1 - e₁.1.1), 160 * e₁.1.2 + t₁ * (e₁.2.2 - e₁.1.2)) →
          (wireVertices (occurrences ψ)[i₂].lit.2 (q₀₂ :: q₁₂ :: rest₂))[2 * r₂ + 1]'(by
              rw [wireVertices_length]; omega) =
            (160 * e₂.1.1 + t₂ * (e₂.2.1 - e₂.1.1), 160 * e₂.1.2 + t₂ * (e₂.2.2 - e₂.1.2)) →
          False := by
        intro e₁ e₂ t₁ t₂ he₁ he₂ ht₁0 ht₁158 _ ht₁49 ht₂0 ht₂159 hv₁ hv₂
        rw [hv₁, hv₂] at hclose
        have hcont := axis_segment_unit_contact (hunit₁ e₁ he₁) (hunit₂ e₂ he₂)
          ht₁0 (by omega) ht₂0 (by omega) (le_of_eq hclose)
        rcases hcont with hsame | ⟨q, hq1, hq2, hz1a, hz1b, _, _⟩
        · exact distinct_routes_no_shared_unit_segment hd hB hi₁ hi₂ hne
            (hu₁ ▸ he₁) (hu₂ ▸ he₂) hsame
        · have hqm₁ : realPoint q ∈ support (d.2.getD i₁ []) := by
            rw [← hsupp₁]
            rcases hq1 with rfl | rfl
            · exact (mem_support_of_mem_consecutivePairs he₁).1
            · exact (mem_support_of_mem_consecutivePairs he₁).2
          have hqm₂ : realPoint q ∈ support (d.2.getD i₂ []) := by
            rw [← hsupp₂]
            rcases hq2 with rfl | rfl
            · exact (mem_support_of_mem_consecutivePairs he₂).1
            · exact (mem_support_of_mem_consecutivePairs he₂).2
          obtain ⟨v, _, hv1, _, hqv⟩ := hd.contacts i₁ hi₁E i₂ hi₂E hne (realPoint q) hqm₁ hqm₂
          have hq_pos : q = Graph.drawingPosition G d v := realPoint_injective hqv
          rw [hp₁.2.2.1] at hv1; dsimp only at hv1
          have hde₁ : IsCardinalDir (e₁.2.1 - e₁.1.1, e₁.2.2 - e₁.1.2) :=
            isCardinalDir_sub_of_length_eq_one (hunit₁ e₁ he₁)
          rcases hv1 with rfl | rfl
          · -- `q = q₀₁`
            have hq_eq : q = q₀₁ := hq_pos.trans hq0₁.symm
            have he₁_first : e₁ = (q₀₁, q₁₁) := by
              rcases List.mem_cons.mp he₁ with h | htail
              · exact h
              · have hq0₁_not : q₀₁ ∉ q₁₁ :: rest₁ := (List.nodup_cons.mp hnd₁).1
                rw [hq_eq] at hq1
                rcases hq1 with h1 | h1
                · exact (hq0₁_not (h1 ▸ (List.of_mem_zip htail).1)).elim
                · exact (hq0₁_not (h1 ▸ List.mem_of_mem_tail (List.of_mem_zip htail).2)).elim
            have h49 := ht₁49 he₁_first
            rw [hq_eq, he₁_first] at hz1a hz1b
            rw [he₁_first] at hde₁
            rw [isCardinalDir_iff] at hde₁
            rcases hde₁ with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
              rcases h with ⟨h1, h2⟩ <;> rw [h1] at hz1a <;> rw [h2] at hz1b <;> omega
          · -- `q = qL₁` (clause endpoint of wire 1): forces `q = e₁.2`, contradicting `t₁ ≤ 158`
            have hq_eq : q = (q₀₁ :: q₁₁ :: rest₁).getLast (by simp) := hq_pos.trans hqL₁.symm
            rcases hq1 with hq1 | hq1
            · obtain ⟨s, hs, hcp⟩ := List.getElem_of_mem he₁
              have hpair := consecutivePairs_getElem_pair (q₀₁ :: q₁₁ :: rest₁) s hs
              have hs_len : s + 1 < (q₀₁ :: q₁₁ :: rest₁).length := by
                simp [List.consecutivePairs] at hs; simp; omega
              have he1_eq : e₁.1 = (q₀₁ :: q₁₁ :: rest₁)[s]'(by omega) := by rw [← hcp, hpair]
              have hlast_eq : (q₀₁ :: q₁₁ :: rest₁).getLast (by simp) =
                  (q₀₁ :: q₁₁ :: rest₁)[(q₀₁ :: q₁₁ :: rest₁).length - 1]'(by simp) :=
                List.getLast_eq_getElem _
              rw [hq_eq, hlast_eq, he1_eq] at hq1
              have := hnd₁.getElem_inj_iff.mp hq1
              omega
            · rw [hq1] at hz1a hz1b
              rw [isCardinalDir_iff] at hde₁
              rcases hde₁ with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
                rcases h with ⟨h1, h2⟩ <;> rw [h1] at hz1a <;> rw [h2] at hz1b <;> omega
      -- Now dispatch on the 3 × 3 zones of `2 * r₁` and `2 * r₂ + 1`.
      have hz₁ := wire_vertex_zone (occurrences ψ)[i₁].lit.2 hunit₁ (idx := 2 * r₁) (by omega)
      have hz₂ := wire_vertex_zone (occurrences ψ)[i₂].lit.2 hunit₂ (idx := 2 * r₂ + 1) (by omega)
      rcases hz₁ with ⟨h1_33, _, hbx1a, hbx1b⟩ | ⟨h1_33, h1_144, hv₁⟩ | ⟨h1_144, hv₁⟩
      · rcases hz₂ with ⟨h2_33, _, hbx2a, hbx2b⟩ | ⟨h2_33, h2_144, hv₂⟩ | ⟨h2_144, hv₂⟩
        · -- (J, J)
          have hq_eq : q₀₁ = q₀₂ := by
            by_contra hne_q
            have h1 : q₀₁.1 ≠ q₀₂.1 ∨ q₀₁.2 ≠ q₀₂.2 := by
              by_contra h; push Not at h; exact hne_q (Prod.ext h.1 h.2)
            unfold length at hclose
            rcases h1 with h1 | h1 <;> omega
          rw [wireVertices_getElem_lt _ q₀₁ q₁₁ rest₁ (2 * r₁) (by omega),
            wireVertices_getElem_lt _ q₀₂ q₁₂ rest₂ (2 * r₂ + 1) (by omega), hq_eq,
            shiftGrid_length] at hclose
          have hdiff := distinct_routes_diff_exit_dir hd hB hi₁ hi₂ hne (hq_eq ▸ hu₁) hu₂
          have hgt := localWireStep_diff_dir_disjoint
            (occurrences ψ)[i₁].lit.2 (occurrences ψ)[i₂].lit.2
            (t₁ := 2 * r₁) (t₂ := 2 * r₂ + 1) (by omega) (by omega)
            (isCardinalDir_sub_of_length_eq_one
              (hq_eq ▸ hunit₁ (q₀₁, q₁₁) (by simp [List.consecutivePairs])))
            (isCardinalDir_sub_of_length_eq_one
              (hunit₂ (q₀₂, q₁₂) (by simp [List.consecutivePairs])))
            hdiff
          dsimp only at hgt
          omega
        · exact hbox1_vs_axis2 (q₀₂, q₁₂) ((16 + (2 * r₂ + 1) : ℕ) : ℤ)
            (by simp [List.consecutivePairs]) (by omega) hbx1a hbx1b
            (by omega) (by omega) hv₂ (Or.inl h2_144)
        · let s₂ := (2 * r₂ + 1 - 144) / 160
          let k₂ := (2 * r₂ + 1 - 144) % 160
          have hs₂ : s₂ < (q₁₂ :: rest₂).consecutivePairs.length := by
            simp [s₂, List.consecutivePairs]; omega
          exact hbox1_vs_axis2 ((q₁₂ :: rest₂).consecutivePairs[s₂]'hs₂) (k₂ : ℤ)
            (List.mem_cons_of_mem (q₀₂, q₁₂) (List.getElem_mem hs₂)) (by omega)
            hbx1a hbx1b (by omega) (by omega) hv₂ (Or.inr (List.getElem_mem hs₂))
      · rcases hz₂ with ⟨h2_33, _, hbx2a, hbx2b⟩ | ⟨h2_33, h2_144, hv₂⟩ | ⟨h2_144, hv₂⟩
        · -- (A_pref, J)
          have hclose' : length
              ((wireVertices (occurrences ψ)[i₂].lit.2 (q₀₂ :: q₁₂ :: rest₂))[2 * r₂ + 1]'(by
                rw [wireVertices_length]; omega))
              (160 * q₀₁.1 + ((16 + 2 * r₁ : ℕ) : ℤ) * (q₁₁.1 - q₀₁.1),
               160 * q₀₁.2 + ((16 + 2 * r₁ : ℕ) : ℤ) * (q₁₁.2 - q₀₁.2)) ≤ 1 := by
            rw [hv₁] at hclose
            unfold length at hclose ⊢; omega
          have hq0₂_hit := box49_axis_contact (q := q₀₂)
            (hunit₁ (q₀₁, q₁₁) (by simp [List.consecutivePairs]))
            (by omega) (by omega) ⟨by omega, by omega⟩ hclose'
          have hmem_supp1 : realPoint q₀₂ ∈ support (d.2.getD i₁ []) := by
            rw [← hsupp₁]
            rcases hq0₂_hit with hq | hq
            · exact hq ▸ (mem_support_of_mem_consecutivePairs
                (e := (q₀₁, q₁₁)) (by simp [List.consecutivePairs])).1
            · exact hq ▸ (mem_support_of_mem_consecutivePairs
                (e := (q₀₁, q₁₁)) (by simp [List.consecutivePairs])).2
          have hu2_mem : ψ.distinctVars.idxOf (occurrences ψ)[i₂].lit.1 ∈ G.vertices := by
            simp only [G, SAT.incidenceGraph, List.mem_range]; omega
          have hav := hd.avoidsVertices i₁ hi₁E _ hu2_mem (hq0₂ ▸ hmem_supp1)
          rw [hp₁.2.2.1] at hav; dsimp only at hav
          rcases hav with hu_eq | hbad
          · have hq_eq : q₀₁ = q₀₂ := hq0₁.trans (by rw [← hu_eq, ← hq0₂])
            rw [wireVertices_getElem_lt _ q₀₁ q₁₁ rest₁ (2 * r₁) h1_144,
              wireVertices_getElem_lt _ q₀₂ q₁₂ rest₂ (2 * r₂ + 1) (by omega), hq_eq,
              shiftGrid_length] at hclose
            have hdiff := distinct_routes_diff_exit_dir hd hB hi₁ hi₂ hne (hq_eq ▸ hu₁) hu₂
            have hgt := localWireStep_diff_dir_disjoint
              (occurrences ψ)[i₁].lit.2 (occurrences ψ)[i₂].lit.2
              (t₁ := 2 * r₁) (t₂ := 2 * r₂ + 1) h1_144 (by omega)
              (isCardinalDir_sub_of_length_eq_one
                (hq_eq ▸ hunit₁ (q₀₁, q₁₁) (by simp [List.consecutivePairs])))
              (isCardinalDir_sub_of_length_eq_one
                (hunit₂ (q₀₂, q₁₂) (by simp [List.consecutivePairs])))
              hdiff
            dsimp only at hgt
            omega
          · omega
        · exact haxis_vs_axis (q₀₁, q₁₁) (q₀₂, q₁₂)
            ((16 + 2 * r₁ : ℕ) : ℤ) ((16 + (2 * r₂ + 1) : ℕ) : ℤ)
            (by simp [List.consecutivePairs]) (by simp [List.consecutivePairs])
            (by omega) (by omega) (by omega) (fun _ => by omega) (by omega) (by omega) hv₁ hv₂
        · let s₂ := (2 * r₂ + 1 - 144) / 160
          let k₂ := (2 * r₂ + 1 - 144) % 160
          have hs₂ : s₂ < (q₁₂ :: rest₂).consecutivePairs.length := by
            simp [s₂, List.consecutivePairs]; omega
          exact haxis_vs_axis (q₀₁, q₁₁) ((q₁₂ :: rest₂).consecutivePairs[s₂]'hs₂)
            ((16 + 2 * r₁ : ℕ) : ℤ) (k₂ : ℤ)
            (by simp [List.consecutivePairs])
            (List.mem_cons_of_mem (q₀₂, q₁₂) (List.getElem_mem hs₂))
            (by omega) (by omega) (by omega) (fun _ => by omega) (by omega) (by omega) hv₁ hv₂
      · let s₁ := (2 * r₁ - 144) / 160
        let k₁ := (2 * r₁ - 144) % 160
        have hs₁ : s₁ < (q₁₁ :: rest₁).consecutivePairs.length := by
          simp [s₁, List.consecutivePairs]; omega
        let e₁ := (q₁₁ :: rest₁).consecutivePairs[s₁]'hs₁
        have he₁_not_first : e₁ ≠ (q₀₁, q₁₁) := by
          intro h
          have hq0₁_not : q₀₁ ∉ q₁₁ :: rest₁ := (List.nodup_cons.mp hnd₁).1
          have : q₀₁ = e₁.1 := (congrArg Prod.fst h).symm
          exact hq0₁_not (this ▸ (List.of_mem_zip (List.getElem_mem hs₁)).1)
        rcases hz₂ with ⟨h2_33, _, hbx2a, hbx2b⟩ | ⟨h2_33, h2_144, hv₂⟩ | ⟨h2_144, hv₂⟩
        · have hclose' : length
              ((wireVertices (occurrences ψ)[i₂].lit.2 (q₀₂ :: q₁₂ :: rest₂))[2 * r₂ + 1]'(by
                rw [wireVertices_length]; omega))
              (160 * e₁.1.1 + (k₁ : ℤ) * (e₁.2.1 - e₁.1.1),
               160 * e₁.1.2 + (k₁ : ℤ) * (e₁.2.2 - e₁.1.2)) ≤ 1 := by
            rw [hv₁] at hclose
            dsimp only [e₁, s₁, k₁] at hclose ⊢
            unfold length at hclose ⊢; omega
          have hq0₂_hit := box49_axis_contact (q := q₀₂)
            (hunit₁ e₁ (List.mem_cons_of_mem (q₀₁, q₁₁) (List.getElem_mem hs₁)))
            (by omega) (by omega) ⟨by omega, by omega⟩ hclose'
          have hmem_supp1 : realPoint q₀₂ ∈ support (d.2.getD i₁ []) := by
            rw [← hsupp₁]
            rcases hq0₂_hit with hq | hq
            · exact hq ▸ (mem_support_of_mem_consecutivePairs
                (List.mem_cons_of_mem (q₀₁, q₁₁) (List.getElem_mem hs₁))).1
            · exact hq ▸ (mem_support_of_mem_consecutivePairs
                (List.mem_cons_of_mem (q₀₁, q₁₁) (List.getElem_mem hs₁))).2
          have hu2_mem : ψ.distinctVars.idxOf (occurrences ψ)[i₂].lit.1 ∈ G.vertices := by
            simp only [G, SAT.incidenceGraph, List.mem_range]; omega
          have hav := hd.avoidsVertices i₁ hi₁E _ hu2_mem (hq0₂ ▸ hmem_supp1)
          rw [hp₁.2.2.1] at hav; dsimp only at hav
          rcases hav with hu_eq | hbad
          · have hq_eq : q₀₂ = q₀₁ := hq0₂.trans (by rw [hu_eq, ← hq0₁])
            have hq0₁_not : q₀₁ ∉ q₁₁ :: rest₁ := (List.nodup_cons.mp hnd₁).1
            rw [hq_eq] at hq0₂_hit
            rcases hq0₂_hit with hq | hq
            · exact hq0₁_not (hq ▸ (List.of_mem_zip (List.getElem_mem hs₁)).1)
            · exact hq0₁_not (hq ▸ List.mem_of_mem_tail (List.of_mem_zip (List.getElem_mem hs₁)).2)
          · omega
        · exact haxis_vs_axis e₁ (q₀₂, q₁₂) (k₁ : ℤ) ((16 + (2 * r₂ + 1) : ℕ) : ℤ)
            (List.mem_cons_of_mem (q₀₁, q₁₁) (List.getElem_mem hs₁))
            (by simp [List.consecutivePairs])
            (by omega) (by omega) (by omega) (fun h => (he₁_not_first h).elim)
            (by omega) (by omega) hv₁ hv₂
        · let s₂ := (2 * r₂ + 1 - 144) / 160
          let k₂ := (2 * r₂ + 1 - 144) % 160
          have hs₂ : s₂ < (q₁₂ :: rest₂).consecutivePairs.length := by
            simp [s₂, List.consecutivePairs]; omega
          exact haxis_vs_axis e₁ ((q₁₂ :: rest₂).consecutivePairs[s₂]'hs₂) (k₁ : ℤ) (k₂ : ℤ)
            (List.mem_cons_of_mem (q₀₁, q₁₁) (List.getElem_mem hs₁))
            (List.mem_cons_of_mem (q₀₂, q₁₂) (List.getElem_mem hs₂))
            (by omega) (by omega) (by omega) (fun h => (he₁_not_first h).elim)
            (by omega) (by omega) hv₁ hv₂

lemma wirePoint_adj_varCenter_iff
    {ψ : CNF ℕ} {d : Graph.OrthogonalDrawing} {B : ℕ}
    (hd : Graph.IsPlanarOrthogonalDrawing (SAT.incidenceGraph ψ) d)
    (hB : ∀ i < (SAT.incidenceGraph ψ).edges.length,
      ∀ e ∈
        (Graph.OrthogonalDrawing.sourceRoute (SAT.incidenceGraph ψ) d i).reverse.consecutivePairs,
        length e.1 e.2 ≤ B)
    {i r u c : ℕ} (hi : i < (occurrences ψ).length)
    (hr : r < (wirePoints (occurrences ψ)[i].lit.2 (layoutUnitRoute ψ d B i)).length)
    (hu : u < ψ.distinctVars.length) (hc : c < 128)
    (hclose : length
      ((wirePoints (occurrences ψ)[i].lit.2 (layoutUnitRoute ψ d B i))[r]'hr)
      ((varLoopCenters (Graph.drawingPosition (SAT.incidenceGraph ψ) d u))[c]'(by
        rw [varLoopCenters_length]; exact hc)) = 1) :
    r = 0 ∧ u = ψ.distinctVars.idxOf (occurrences ψ)[i].lit.1 ∧
    ∃ q₀ q₁ rest, layoutUnitRoute ψ d B i = q₀ :: q₁ :: rest ∧
      c = tapIndex (q₁.1 - q₀.1, q₁.2 - q₀.2) (occurrences ψ)[i].lit.2 := by
  set G := SAT.incidenceGraph ψ
  have hp := route_properties hd hB hi
  have hiE : i < G.edges.length := by
    rw [SAT.length_edges_incidenceGraph, ← length_occurrences]; exact hi
  have hu_mem : u ∈ G.vertices := by simp only [G, SAT.incidenceGraph, List.mem_range]; omega
  rcases hroute : layoutUnitRoute ψ d B i with _ | ⟨q₀, _ | ⟨q₁, rest⟩⟩
  · rw [hroute] at hp; simp at hp
  · rw [hroute] at hp; simp at hp
  · have hq0 : q₀ = Graph.drawingPosition G d (ψ.distinctVars.idxOf (occurrences ψ)[i].lit.1) := by
      have := hp.2.2.2.2.1; rw [hroute] at this; simpa using this
    have hnd : (q₀ :: q₁ :: rest).Nodup := hroute ▸ hp.2.2.2.2.2.2.2.1
    have hunit : ∀ e ∈ (q₀ :: q₁ :: rest).consecutivePairs, length e.1 e.2 = 1 :=
      hroute ▸ hp.2.2.2.2.2.2.2.2.1
    have hsupp : support (q₀ :: q₁ :: rest) = support (d.2.getD i []) :=
      hroute ▸ hp.2.2.2.2.2.2.2.2.2
    have hr' : r < 72 + 80 * rest.length := by rw [hroute, wirePoints_length] at hr; exact hr
    have hpt_eq : (wirePoints (occurrences ψ)[i].lit.2 (layoutUnitRoute ψ d B i))[r]'hr =
        (wireVertices (occurrences ψ)[i].lit.2 (q₀ :: q₁ :: rest))[2 * r]'(by
          rw [wireVertices_length]; omega) := by
      simpa [hroute] using wirePoints_getElem_eq (occurrences ψ)[i].lit.2 q₀ q₁ rest r hr'
    rw [hpt_eq, varLoopCenters_getElem _ c hc] at hclose
    change length _ (shiftGrid (Graph.drawingPosition G d u) (loopStep (2 * c + 1))) = 1 at hclose
    have hlb := loopStep_bounds (k := 2 * c + 1) (by omega)
    have hvc1 : ((shiftGrid (Graph.drawingPosition G d u) (loopStep (2 * c + 1))).1 -
        160 * (Graph.drawingPosition G d u).1).natAbs ≤ 49 := by
      rw [shiftGrid_fst]; omega
    have hvc2 : ((shiftGrid (Graph.drawingPosition G d u) (loopStep (2 * c + 1))).2 -
        160 * (Graph.drawingPosition G d u).2).natAbs ≤ 49 := by
      rw [shiftGrid_snd]; omega
    have hzone := wire_vertex_zone (occurrences ψ)[i].lit.2 hunit (idx := 2 * r) (by omega)
    rcases hzone with ⟨h33, _, hbx1, hbx2⟩ | ⟨_, h144, hv⟩ | ⟨hge144, hv⟩
    · have hpos_eq : Graph.drawingPosition G d u = q₀ := by
        by_contra hne
        have h1 : (Graph.drawingPosition G d u).1 ≠ q₀.1 ∨
            (Graph.drawingPosition G d u).2 ≠ q₀.2 := by
          by_contra h; push Not at h; exact hne (Prod.ext h.1 h.2)
        unfold length at hclose
        rw [shiftGrid_fst, shiftGrid_snd] at hclose
        rcases h1 with h1 | h1 <;> omega
      have hu_eq : u = ψ.distinctVars.idxOf (occurrences ψ)[i].lit.1 :=
        Graph.OrthogonalDrawing.drawingPosition_injOn hd hu_mem
          (by simp only [G, SAT.incidenceGraph, List.mem_range]; omega) (hpos_eq.trans hq0)
      rw [hpos_eq, wireVertices_getElem_lt _ q₀ q₁ rest (2 * r) (by omega),
        shiftGrid_length] at hclose
      have htap := (localWireStep_tap_contact _ (by omega) (by omega)
        (isCardinalDir_sub_of_length_eq_one
          (hunit (q₀, q₁) (by simp [List.consecutivePairs])))).mp hclose
      dsimp only at htap
      exact ⟨by omega, hu_eq, q₀, q₁, rest, rfl, by omega⟩
    · have hclose' : length
          (shiftGrid (Graph.drawingPosition G d u) (loopStep (2 * c + 1)))
          (160 * q₀.1 + ((16 + 2 * r : ℕ) : ℤ) * (q₁.1 - q₀.1),
           160 * q₀.2 + ((16 + 2 * r : ℕ) : ℤ) * (q₁.2 - q₀.2)) ≤ 1 := by
        rw [hv] at hclose; unfold length at hclose ⊢; omega
      have hq_hit := box49_axis_contact (q := Graph.drawingPosition G d u)
        (hunit (q₀, q₁) (by simp [List.consecutivePairs]))
        (by omega) (by omega) ⟨hvc1, hvc2⟩ hclose'
      dsimp only at hq_hit
      rcases hq_hit with hpos_eq | hpos_eq
      · rw [hpos_eq] at hclose'
        have hd0 : IsCardinalDir (q₁.1 - q₀.1, q₁.2 - q₀.2) :=
          isCardinalDir_sub_of_length_eq_one (hunit (q₀, q₁) (by simp [List.consecutivePairs]))
        rw [isCardinalDir_iff] at hd0
        unfold length at hclose'
        rw [shiftGrid_fst, shiftGrid_snd] at hclose'
        rcases hd0 with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
          rcases h with ⟨h1, h2⟩ <;> rw [h1, h2] at hclose' <;> omega
      · have hmem_supp : realPoint (Graph.drawingPosition G d u) ∈ support (d.2.getD i []) := by
          rw [← hsupp, hpos_eq]; exact Or.inl ⟨q₁, by simp, rfl⟩
        have hav := hd.avoidsVertices i hiE u hu_mem hmem_supp
        rw [hp.2.2.1] at hav; dsimp only at hav
        rcases hav with rfl | hbad
        · exact ((List.nodup_cons.mp hnd).1 (by simp [hq0.trans hpos_eq])).elim
        · omega
    · have hclose' : length
          (shiftGrid (Graph.drawingPosition G d u) (loopStep (2 * c + 1)))
          ((wireVertices (occurrences ψ)[i].lit.2 (q₀ :: q₁ :: rest))[2 * r]'(by
            rw [wireVertices_length]; omega)) ≤ 1 := by
        unfold length at hclose ⊢; omega
      obtain ⟨_, _, _, hmem_tail⟩ := tail_segment_contact hunit hge144 (by omega) ⟨hvc1, hvc2⟩ hv
        hclose'
      have hmem_supp : realPoint (Graph.drawingPosition G d u) ∈ support (d.2.getD i []) := by
        rw [← hsupp]; exact Or.inl ⟨_, List.mem_cons_of_mem q₀ hmem_tail, rfl⟩
      have hav := hd.avoidsVertices i hiE u hu_mem hmem_supp
      rw [hp.2.2.1] at hav; dsimp only at hav
      rcases hav with rfl | hbad
      · exact ((List.nodup_cons.mp hnd).1 (hq0 ▸ hmem_tail)).elim
      · omega

lemma clausePoint_adj_wireCenter_only_last
    {ψ : CNF ℕ} {d : Graph.OrthogonalDrawing} {B : ℕ}
    (hd : Graph.IsPlanarOrthogonalDrawing (SAT.incidenceGraph ψ) d)
    (hB : ∀ i < (SAT.incidenceGraph ψ).edges.length,
      ∀ e ∈
        (Graph.OrthogonalDrawing.sourceRoute (SAT.incidenceGraph ψ) d i).reverse.consecutivePairs,
        length e.1 e.2 ≤ B)
    {j i s : ℕ} (hj : j < ψ.length) (hi : i < (occurrences ψ).length)
    (hs : s < (wireCenters (occurrences ψ)[i].lit.2 (layoutUnitRoute ψ d B i)).length)
    (hclose : length
      (scaleGrid (Graph.drawingPosition (SAT.incidenceGraph ψ) d (ψ.distinctVars.length + j)))
      ((wireCenters (occurrences ψ)[i].lit.2 (layoutUnitRoute ψ d B i))[s]'hs) = 1) :
    (occurrences ψ)[i].clause = j ∧
    s = (wireCenters (occurrences ψ)[i].lit.2 (layoutUnitRoute ψ d B i)).length - 1 := by
  set G := SAT.incidenceGraph ψ
  have hp := route_properties hd hB hi
  have hiE : i < G.edges.length := by
    rw [SAT.length_edges_incidenceGraph, ← length_occurrences]; exact hi
  have hj_mem : ψ.distinctVars.length + j ∈ G.vertices := by
    simp only [G, SAT.incidenceGraph, List.mem_range]; omega
  set qj := Graph.drawingPosition G d (ψ.distinctVars.length + j)
  rcases hroute : layoutUnitRoute ψ d B i with _ | ⟨q₀, _ | ⟨q₁, rest⟩⟩
  · rw [hroute] at hp; simp at hp
  · rw [hroute] at hp; simp at hp
  · have hq0 : q₀ = Graph.drawingPosition G d (ψ.distinctVars.idxOf (occurrences ψ)[i].lit.1) := by
      have := hp.2.2.2.2.1; rw [hroute] at this; simpa using this
    have hqL : (q₀ :: q₁ :: rest).getLast (by simp) =
        Graph.drawingPosition G d (ψ.distinctVars.length + (occurrences ψ)[i].clause) := by
      have := hp.2.2.2.2.2.1; rw [hroute, List.getLast?_eq_some_getLast (by simp)] at this
      exact Option.some.inj this
    have hnd : (q₀ :: q₁ :: rest).Nodup := hroute ▸ hp.2.2.2.2.2.2.2.1
    have hunit : ∀ e ∈ (q₀ :: q₁ :: rest).consecutivePairs, length e.1 e.2 = 1 :=
      hroute ▸ hp.2.2.2.2.2.2.2.2.1
    have hsupp : support (q₀ :: q₁ :: rest) = support (d.2.getD i []) :=
      hroute ▸ hp.2.2.2.2.2.2.2.2.2
    have hs' : s < 72 + 80 * rest.length := by rw [hroute, wireCenters_length] at hs; exact hs
    have hctr_eq : (wireCenters (occurrences ψ)[i].lit.2 (layoutUnitRoute ψ d B i))[s]'hs =
        (wireVertices (occurrences ψ)[i].lit.2 (q₀ :: q₁ :: rest))[2 * s + 1]'(by
          rw [wireVertices_length]; omega) := by
      simpa [hroute] using wireCenters_getElem_eq (occurrences ψ)[i].lit.2 q₀ q₁ rest s hs'
    rw [hctr_eq] at hclose
    have hqj_box : ((scaleGrid qj).1 - 160 * qj.1).natAbs ≤ 49 ∧
        ((scaleGrid qj).2 - 160 * qj.2).natAbs ≤ 49 := by
      rw [scaleGrid_fst, scaleGrid_snd]; omega
    have hzone := wire_vertex_zone (occurrences ψ)[i].lit.2 hunit (idx := 2 * s + 1) (by omega)
    rcases hzone with ⟨_, _, hbx1, hbx2⟩ | ⟨_, h144, hv⟩ | ⟨hge144, hv⟩
    · have hpos_eq : qj = q₀ := by
        by_contra hne
        have h1 : qj.1 ≠ q₀.1 ∨ qj.2 ≠ q₀.2 := by
          by_contra h; push Not at h; exact hne (Prod.ext h.1 h.2)
        unfold length at hclose
        rw [scaleGrid_fst, scaleGrid_snd] at hclose
        rcases h1 with h1 | h1 <;> omega
      have hbad := Graph.OrthogonalDrawing.drawingPosition_injOn hd hj_mem
        (by simp only [G, SAT.incidenceGraph, List.mem_range]; omega) (hpos_eq.trans hq0)
      omega
    · rw [hv] at hclose
      have hq_hit := box49_axis_contact (q := qj)
        (hunit (q₀, q₁) (by simp [List.consecutivePairs]))
        (by omega) (by omega) hqj_box (le_of_eq hclose)
      dsimp only at hq_hit
      rcases hq_hit with hq_eq | hq_eq
      · have hbad := Graph.OrthogonalDrawing.drawingPosition_injOn hd hj_mem
          (by simp only [G, SAT.incidenceGraph, List.mem_range]; omega) (hq_eq.trans hq0)
        omega
      · have hmem_supp : realPoint qj ∈ support (d.2.getD i []) := by
          rw [← hsupp, hq_eq]; exact Or.inl ⟨q₁, by simp, rfl⟩
        have hav := hd.avoidsVertices i hiE _ hj_mem hmem_supp
        rw [hp.2.2.1] at hav; dsimp only at hav
        rcases hav with hbad | hcl_eq
        · omega
        · have hj_eq : (occurrences ψ)[i].clause = j := by omega
          have hrest_nil : rest = [] := by
            have hlast_eq : (q₀ :: q₁ :: rest).getLast (by simp) = q₁ := by
              rw [hqL, hj_eq]; exact hq_eq
            have hidx_last := List.getLast_eq_getElem (l := q₀ :: q₁ :: rest) (by simp)
            rw [hidx_last] at hlast_eq
            have h1_eq : (q₀ :: q₁ :: rest)[1]'(by simp) = q₁ := rfl
            rw [← h1_eq] at hlast_eq
            have := hnd.getElem_inj_iff.mp hlast_eq
            simp only [List.length_cons, Nat.add_sub_cancel, Nat.add_eq_right,
              List.length_eq_zero_iff] at this
            exact this
          have hd0 : IsCardinalDir (q₁.1 - q₀.1, q₁.2 - q₀.2) :=
            isCardinalDir_sub_of_length_eq_one (hunit (q₀, q₁) (by simp [List.consecutivePairs]))
          rw [hq_eq] at hclose
          unfold length at hclose
          rw [scaleGrid_fst, scaleGrid_snd] at hclose
          rw [isCardinalDir_iff] at hd0
          have hs71 : s = 71 := by
            rcases hd0 with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
              rcases h with ⟨h1, h2⟩ <;> rw [h1, h2] at hclose <;> omega
          refine ⟨hj_eq, ?_⟩
          rw [hrest_nil, wireCenters_length]
          simp [hs71]
    · obtain ⟨hseg, he_mem, hq_hit, hmem_tail⟩ :=
        tail_segment_contact hunit hge144 (by omega) hqj_box hv (le_of_eq hclose)
      let segIdx := (2 * s + 1 - 144) / 160
      let segK := (2 * s + 1 - 144) % 160
      let e := (q₁ :: rest).consecutivePairs[segIdx]'hseg
      have hmem_supp : realPoint qj ∈ support (d.2.getD i []) := by
        rw [← hsupp]; exact Or.inl ⟨_, List.mem_cons_of_mem q₀ hmem_tail, rfl⟩
      have hav := hd.avoidsVertices i hiE _ hj_mem hmem_supp
      rw [hp.2.2.1] at hav; dsimp only at hav
      rcases hav with hbad | hcl_eq
      · omega
      · have hj_eq : (occurrences ψ)[i].clause = j := by omega
        have hqj_last : qj = (q₀ :: q₁ :: rest).getLast (by simp) := by
          rw [hqL, hj_eq]
        have hcp := consecutivePairs_getElem_pair (q₁ :: rest) ((2 * s + 1 - 144) / 160) hseg
        have hlast_eq : (q₀ :: q₁ :: rest).getLast (by simp) =
            (q₁ :: rest)[rest.length]'(by simp) := by
          rw [List.getLast_eq_getElem]
          simp
        have hnd_tail : (q₁ :: rest).Nodup := (List.nodup_cons.mp hnd).2
        rcases hq_hit with hq1 | hq2
        · rw [hqj_last, hlast_eq, hcp] at hq1
          have := hnd_tail.getElem_inj_iff.mp hq1
          simp [List.consecutivePairs] at hseg
          omega
        · have hq2_e : qj = e.2 := hq2
          rw [hqj_last, hlast_eq, hcp] at hq2
          have hseg_last : segIdx + 1 = rest.length := (hnd_tail.getElem_inj_iff.mp hq2).symm
          have hde : IsCardinalDir (e.2.1 - e.1.1, e.2.2 - e.1.2) :=
            isCardinalDir_sub_of_length_eq_one (hunit e he_mem)
          rw [hv] at hclose
          change length (scaleGrid qj)
            (160 * e.1.1 + (segK : ℤ) * (e.2.1 - e.1.1),
             160 * e.1.2 + (segK : ℤ) * (e.2.2 - e.1.2)) = 1 at hclose
          rw [hq2_e] at hclose
          unfold length at hclose
          rw [scaleGrid_fst, scaleGrid_snd] at hclose
          rw [isCardinalDir_iff] at hde
          have hk159 : segK = 159 := by
            rcases hde with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
              rcases h with ⟨h1, h2⟩ <;> rw [h1, h2] at hclose <;> dsimp only at hclose <;> omega
          refine ⟨hj_eq, ?_⟩
          rw [wireCenters_length]
          omega

end

end Papers.arxiv_2603_05286
