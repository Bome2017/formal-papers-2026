module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: SangHyun Park, "Arc-disjoint Hamiltonian
   paths in Cayley digraphs with a normal difference subgroup", arXiv:2610.03763 (v1),
   https://arxiv.org/abs/2610.03763v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_03763.CutBasics
public import Mathlib.GroupTheory.QuotientGroup.Basic

import Mathlib.Data.Finset.Sort

/-!
# Arc Forcing, Terminal Cosets, and Normal Difference Subgroup Reduction

This module formalizes the terminal-coset reduction for arc-disjoint Hamiltonian paths in
two-generator Cayley digraphs:

1. Directed path and cycle arc sets (`pathArcSet`, `cycleArcSet`), spanning directed paths and
   cycles (`IsSpanningDirectedPath`, `AreArcDisjointHamiltonPaths`,
   `AreArcDisjointHamiltonCycles`), and the difference subgroup `diffSubgroup a b`.
2. Arc forcing along nonterminal and terminal left cosets of an arbitrary difference subgroup,
   together with closing distinct terminal cosets into two arc-disjoint Hamiltonian cycles and
   normalizing terminal vertices into `diffSubgroup a b`.
3. Intrinsic normal-difference-subgroup coordinates `(q, g, r, t)` (`coordR`, `coordT`,
   `coordEquiv`) and right-multiplication formulas.

## Main declarations

* `Papers.arxiv_2610_03763.pathArcSet`, `Papers.arxiv_2610_03763.IsSpanningDirectedPath`,
  `Papers.arxiv_2610_03763.AreArcDisjointHamiltonPaths`,
  `Papers.arxiv_2610_03763.HasTwoArcDisjointHamiltonPaths`,
  `Papers.arxiv_2610_03763.cycleArcSet`,
  `Papers.arxiv_2610_03763.AreArcDisjointHamiltonCycles`,
  `Papers.arxiv_2610_03763.diffSubgroup`
* `Papers.arxiv_2610_03763.arc_forcing_step`,
  `Papers.arxiv_2610_03763.arc_forcing_nonterminal_coset`,
  `Papers.arxiv_2610_03763.arc_forcing_terminal_coset`,
  `Papers.arxiv_2610_03763.areArcDisjointHamiltonCycles_of_distinct_terminal_cosets`,
  `Papers.arxiv_2610_03763.exists_terminal_in_diffSubgroup_of_hasTwoArcDisjointHamiltonPaths`
* `Papers.arxiv_2610_03763.coordR`, `Papers.arxiv_2610_03763.coordT`,
  `Papers.arxiv_2610_03763.coordEquiv`, `Papers.arxiv_2610_03763.coordEquiv_mul_a`,
  `Papers.arxiv_2610_03763.coordEquiv_mul_b`

## Source correspondence

`main.tex` (`arXiv:2610.03763v1`):
* `\label{eq:intro-coordinates}`: `coordR`, `coordT`, `pow_coordR_eq_conj_diff`,
  `pow_coordT_eq_pow_index`, `pow_coordR_index_eq_one`, `coordR_sub_one_mul_coordT`,
  `coordEquiv`.
* `\label{lem:forcing}`: `arc_forcing_step`, `arc_forcing_nonterminal_coset`,
  `arc_forcing_terminal_coset`.
* `\label{lem:terminal-cosets}`: `areArcDisjointHamiltonCycles_of_distinct_terminal_cosets`,
  `exists_terminal_in_diffSubgroup_of_hasTwoArcDisjointHamiltonPaths`,
  `exists_same_leftCoset_of_hasTwoArcDisjointHamiltonPaths`.
* `\label{eq:arcs}`: `coordEquiv_mul_a`, `coordEquiv_mul_b`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2610_03763

/-! ### Section 1: Directed Path and Cycle Arc Sets and Arc-Disjoint Pairs -/

section ArcSetsAndPairs

/-- The set of consecutive directed arcs `(u, v)` traversed by a vertex list `P`. -/
def pathArcSet {V : Type*} (P : List V) : Set (V × V) := {e | e ∈ P.zip P.tail}

/-- Definitional unfolding of `pathArcSet`. -/
lemma pathArcSet_def {V : Type*} (P : List V) : pathArcSet P = {e | e ∈ P.zip P.tail} := rfl

/-- Membership characterization for `pathArcSet`. -/
@[simp, grind =] theorem mem_pathArcSet_iff {V : Type*} {P : List V} {e : V × V} :
    e ∈ pathArcSet P ↔ e ∈ P.zip P.tail := .rfl

/-- `(u, v) ∈ pathArcSet P` iff `u = P[k]` and `v = P[k + 1]` for some `k + 1 < P.length`. -/
theorem mem_pathArcSet_iff_exists_getElem {V : Type*} {P : List V} {u v : V} :
    (u, v) ∈ pathArcSet P ↔
      ∃ (k : ℕ) (hk : k + 1 < P.length), P[k]'(Nat.lt_of_succ_lt hk) = u ∧ P[k + 1]'hk = v := by
  rw [mem_pathArcSet_iff, List.mem_iff_getElem]
  have hlen : (P.zip P.tail).length = P.length - 1 := by
    rw [List.length_zip, List.length_tail]; omega
  refine ⟨fun ⟨k, hk, hget⟩ ↦ ?_, fun ⟨k, hk, hu, hv⟩ ↦ ?_⟩
  · have hk' : k + 1 < P.length := by omega
    exact ⟨k, hk', by simpa [List.getElem_zip] using congrArg Prod.fst hget,
      by simpa [List.getElem_zip, List.getElem_tail] using congrArg Prod.snd hget⟩
  · exact ⟨k, by omega, Prod.ext (by simpa [List.getElem_zip] using hu)
      (by simpa [List.getElem_zip, List.getElem_tail] using hv)⟩

/-- Both endpoints of an arc in `pathArcSet P` belong to `P`. -/
theorem mem_of_mem_pathArcSet {V : Type*} {P : List V} {u v : V}
    (h : (u, v) ∈ pathArcSet P) : u ∈ P ∧ v ∈ P := by
  obtain ⟨k, hk, rfl, rfl⟩ := mem_pathArcSet_iff_exists_getElem.mp h
  exact ⟨List.getElem_mem (Nat.lt_of_succ_lt hk), List.getElem_mem hk⟩

/-- Every arc in `pathArcSet P` of a chain `P` is an arc of `D`. -/
theorem adj_of_mem_pathArcSet {V : Type*} {D : Digraph V} {P : List V}
    (hchain : P.IsChain D.Adj) {u v : V} (h : (u, v) ∈ pathArcSet P) : D.Adj u v := by
  obtain ⟨k, hk, rfl, rfl⟩ := mem_pathArcSet_iff_exists_getElem.mp h
  exact List.isChain_iff_getElem.mp hchain k hk

/-- In a duplicate-free list `P`, every vertex has at most one outgoing arc in `pathArcSet P`. -/
theorem eq_of_mem_pathArcSet_left {V : Type*} {P : List V} (hnd : P.Nodup) {x y₁ y₂ : V}
    (h₁ : (x, y₁) ∈ pathArcSet P) (h₂ : (x, y₂) ∈ pathArcSet P) : y₁ = y₂ := by
  obtain ⟨k₁, hk₁, hx₁, rfl⟩ := mem_pathArcSet_iff_exists_getElem.mp h₁
  obtain ⟨k₂, hk₂, hx₂, rfl⟩ := mem_pathArcSet_iff_exists_getElem.mp h₂
  have hk_eq : k₁ = k₂ := Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hnd)
    (a₁ := ⟨k₁, Nat.lt_of_succ_lt hk₁⟩) (a₂ := ⟨k₂, Nat.lt_of_succ_lt hk₂⟩) (hx₁.trans hx₂.symm))
  subst hk_eq; rfl

/-- In a duplicate-free list `P`, every vertex has at most one incoming arc in `pathArcSet P`. -/
theorem eq_of_mem_pathArcSet_right {V : Type*} {P : List V} (hnd : P.Nodup) {x₁ x₂ y : V}
    (h₁ : (x₁, y) ∈ pathArcSet P) (h₂ : (x₂, y) ∈ pathArcSet P) : x₁ = x₂ := by
  obtain ⟨k₁, hk₁, rfl, hy₁⟩ := mem_pathArcSet_iff_exists_getElem.mp h₁
  obtain ⟨k₂, hk₂, rfl, hy₂⟩ := mem_pathArcSet_iff_exists_getElem.mp h₂
  have hk_eq : k₁ = k₂ := Nat.succ.inj (Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hnd)
    (a₁ := ⟨k₁ + 1, hk₁⟩) (a₂ := ⟨k₂ + 1, hk₂⟩) (hy₁.trans hy₂.symm)))
  subst hk_eq; rfl

/-- Every vertex of a nonempty list `P` other than `P.getLast` has an outgoing arc. -/
theorem exists_mem_pathArcSet_of_ne_getLast {V : Type*} {P : List V} (hne : P ≠ []) {x : V}
    (hx : x ∈ P) (hlast : x ≠ P.getLast hne) : ∃ y : V, (x, y) ∈ pathArcSet P := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  have hk1 : k + 1 < P.length := by
    by_contra hge; exact hlast (by rw [List.getLast_eq_getElem]; congr 1; omega)
  exact ⟨P[k + 1], mem_pathArcSet_iff_exists_getElem.mpr ⟨k, hk1, rfl, rfl⟩⟩

/-- In a duplicate-free nonempty list `P`, `P.getLast` has no outgoing arc in `pathArcSet P`. -/
theorem not_mem_pathArcSet_getLast {V : Type*} {P : List V} (hne : P ≠ []) (hnd : P.Nodup)
    (y : V) : (P.getLast hne, y) ∉ pathArcSet P := by
  intro h
  obtain ⟨k, hk, hx, _⟩ := mem_pathArcSet_iff_exists_getElem.mp h
  rw [List.getLast_eq_getElem] at hx
  have := Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨k, Nat.lt_of_succ_lt hk⟩)
    (a₂ := ⟨P.length - 1, Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.one_pos⟩) hx)
  omega

/-- Every vertex of a nonempty list `P` other than `P.head` has an incoming arc. -/
theorem exists_mem_pathArcSet_of_ne_head {V : Type*} {P : List V} (hne : P ≠ []) {y : V}
    (hy : y ∈ P) (hhead : y ≠ P.head hne) : ∃ x : V, (x, y) ∈ pathArcSet P := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
  have hkpos : 0 < k := by
    by_contra h0; exact hhead (by rw [List.head_eq_getElem_zero]; congr 1; omega)
  refine ⟨P[k - 1]'(by omega), mem_pathArcSet_iff_exists_getElem.mpr ⟨k - 1, by omega, rfl, ?_⟩⟩
  congr 1; omega

/-- In a duplicate-free nonempty list `P`, `P.head` has no incoming arc in `pathArcSet P`. -/
theorem not_mem_pathArcSet_head {V : Type*} {P : List V} (hne : P ≠ []) (hnd : P.Nodup)
    (x : V) : (x, P.head hne) ∉ pathArcSet P := by
  intro h
  obtain ⟨k, hk, _, hy⟩ := mem_pathArcSet_iff_exists_getElem.mp h
  rw [List.head_eq_getElem_zero] at hy
  have := Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hnd)
    (a₁ := ⟨k + 1, hk⟩) (a₂ := ⟨0, List.length_pos_iff.mpr hne⟩) hy)
  omega

/-- Mapping a list `P` by `f` maps `pathArcSet P` via `Prod.map f f`. -/
theorem pathArcSet_map {V W : Type*} (f : V → W) (P : List V) :
    pathArcSet (P.map f) = Prod.map f f '' pathArcSet P := by
  ext ⟨u', v'⟩
  simp only [Set.mem_image, Prod.exists, Prod.map_apply]
  refine ⟨fun h ↦ ?_, fun ⟨u, v, huv, hEq⟩ ↦ ?_⟩
  · obtain ⟨k, hk, hu, hv⟩ := mem_pathArcSet_iff_exists_getElem.mp h
    rw [List.length_map] at hk
    exact ⟨P[k]'(Nat.lt_of_succ_lt hk), P[k + 1]'hk,
      mem_pathArcSet_iff_exists_getElem.mpr ⟨k, hk, rfl, rfl⟩,
      Prod.ext (by simpa using hu) (by simpa using hv)⟩
  · obtain ⟨hu, hv⟩ := Prod.mk.inj hEq; subst hu hv
    obtain ⟨k, hk, rfl, rfl⟩ := mem_pathArcSet_iff_exists_getElem.mp huv
    exact mem_pathArcSet_iff_exists_getElem.mpr
      ⟨k, by simpa [List.length_map] using hk, by simp, by simp⟩

/-- The partial successor map along a vertex list `P`. -/
def pathSucc {V : Type*} [DecidableEq V] : List V → V → Option V
  | [], _ => none
  | [_], _ => none
  | a :: b :: t, x => if x = a then some b else pathSucc (b :: t) x

/-- For a duplicate-free list `P`, `pathSucc P x = some y` iff `(x, y) ∈ pathArcSet P`. -/
theorem pathSucc_eq_some_iff {V : Type*} [DecidableEq V] {P : List V} (hnd : P.Nodup)
    (x y : V) : pathSucc P x = some y ↔ (x, y) ∈ pathArcSet P := by
  induction P with
  | nil => simp [pathSucc, pathArcSet]
  | cons a t ih =>
    cases t with
    | nil => simp [pathSucc, pathArcSet]
    | cons b t' =>
      have hnd_t : (b :: t').Nodup := hnd.of_cons
      have ha_not : a ∉ b :: t' := (List.nodup_cons.mp hnd).1
      rw [pathSucc, mem_pathArcSet_iff]
      change (if x = a then some b else pathSucc (b :: t') x) = some y ↔
        (x, y) ∈ (a :: b :: t').zip (a :: b :: t').tail
      rw [List.tail_cons, List.zip_cons_cons, List.mem_cons]
      split_ifs with hxa
      · subst hxa
        simp only [Option.some.injEq, Prod.mk.injEq, true_and]
        exact ⟨fun hy ↦ .inl hy.symm, fun h ↦ h.elim Eq.symm fun hy ↦
          absurd (mem_of_mem_pathArcSet (mem_pathArcSet_iff.mpr hy)).1 ha_not⟩
      · rw [ih hnd_t, mem_pathArcSet_iff]; simp [hxa]

/-- A list `P : List V` is a spanning directed path of `D` if it is a directed path of length
`Fintype.card V`. -/
def IsSpanningDirectedPath {V : Type*} [Fintype V] (D : Digraph V) (P : List V) : Prop :=
  D.IsDirectedPath P ∧ P.length = Fintype.card V

/-- Definitional unfolding of `IsSpanningDirectedPath`. -/
lemma isSpanningDirectedPath_def {V : Type*} [Fintype V] (D : Digraph V) (P : List V) :
    IsSpanningDirectedPath D P = (D.IsDirectedPath P ∧ P.length = Fintype.card V) := rfl

/-- Characterization of `IsSpanningDirectedPath`. -/
@[simp, grind =] theorem isSpanningDirectedPath_iff {V : Type*} [Fintype V] {D : Digraph V}
    {P : List V} :
    IsSpanningDirectedPath D P ↔ D.IsDirectedPath P ∧ P.length = Fintype.card V := .rfl

/-- Length equality for `IsSpanningDirectedPath`. -/
theorem IsSpanningDirectedPath.length_eq {V : Type*} [Fintype V] {D : Digraph V} {P : List V}
    (hP : IsSpanningDirectedPath D P) : P.length = Fintype.card V := hP.2

/-- Nonemptiness of `IsSpanningDirectedPath`. -/
theorem IsSpanningDirectedPath.ne_nil {V : Type*} [Fintype V] {D : Digraph V} {P : List V}
    (hP : IsSpanningDirectedPath D P) : P ≠ [] := hP.1.ne_nil

/-- Duplicate-freeness of `IsSpanningDirectedPath`. -/
theorem IsSpanningDirectedPath.nodup {V : Type*} [Fintype V] {D : Digraph V} {P : List V}
    (hP : IsSpanningDirectedPath D P) : P.Nodup := hP.1.nodup

/-- Chain property of `IsSpanningDirectedPath`. -/
theorem IsSpanningDirectedPath.isChain {V : Type*} [Fintype V] {D : Digraph V} {P : List V}
    (hP : IsSpanningDirectedPath D P) : P.IsChain D.Adj := hP.1.isChain

/-- A spanning directed path visits every vertex of `V`. -/
theorem mem_of_isSpanningDirectedPath {V : Type*} [Fintype V] {D : Digraph V} {P : List V}
    (hP : IsSpanningDirectedPath D P) (v : V) : v ∈ P := by
  classical
  have hcard : P.toFinset.card = (Finset.univ : Finset V).card := by
    rw [List.toFinset_card_of_nodup hP.nodup, hP.length_eq, Finset.card_univ]
  exact List.mem_toFinset.mp ((Finset.eq_univ_of_card P.toFinset hcard) ▸ Finset.mem_univ v)

/-- Every nonterminal vertex in a spanning directed path has a unique successor arc. -/
theorem existsUnique_succ_of_isSpanningDirectedPath {V : Type*} [Fintype V] {D : Digraph V}
    {P : List V} (hP : IsSpanningDirectedPath D P) {x : V} (hx : x ≠ P.getLast hP.ne_nil) :
    ∃! y : V, (x, y) ∈ pathArcSet P := by
  obtain ⟨y, hy⟩ := exists_mem_pathArcSet_of_ne_getLast hP.ne_nil
    (mem_of_isSpanningDirectedPath hP x) hx
  exact ⟨y, hy, fun y' hy' ↦ eq_of_mem_pathArcSet_left hP.nodup hy' hy⟩

/-- Every non-initial vertex in a spanning directed path has a unique predecessor arc. -/
theorem existsUnique_pred_of_isSpanningDirectedPath {V : Type*} [Fintype V] {D : Digraph V}
    {P : List V} (hP : IsSpanningDirectedPath D P) {y : V} (hy : y ≠ P.head hP.ne_nil) :
    ∃! x : V, (x, y) ∈ pathArcSet P := by
  obtain ⟨x, hx⟩ := exists_mem_pathArcSet_of_ne_head hP.ne_nil
    (mem_of_isSpanningDirectedPath hP y) hy
  exact ⟨x, hx, fun x' hx' ↦ eq_of_mem_pathArcSet_right hP.nodup hx' hx⟩

/-- A spanning directed path on `V` has `Fintype.card V - 1` arcs in `pathArcSet P`. -/
theorem ncard_pathArcSet_of_isSpanningDirectedPath {V : Type*} [Fintype V] {D : Digraph V}
    {P : List V} (hP : IsSpanningDirectedPath D P) :
    (pathArcSet P).ncard = Fintype.card V - 1 := by
  classical
  have hnodup : (P.zip P.tail).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ hEq
    have hlen : (P.zip P.tail).length = P.length - 1 := by
      rw [List.length_zip, List.length_tail]; omega
    have hi' : i + 1 < P.length := by omega
    have hj' : j + 1 < P.length := by omega
    have hfst : P[i]'(Nat.lt_of_succ_lt hi') = P[j]'(Nat.lt_of_succ_lt hj') := by
      simpa [List.getElem_zip] using congrArg Prod.fst hEq
    exact Fin.ext (Fin.mk.inj ((@List.nodup_iff_injective_getElem _ P).mp hP.nodup
      (a₁ := ⟨i, Nat.lt_of_succ_lt hi'⟩) (a₂ := ⟨j, Nat.lt_of_succ_lt hj'⟩) hfst))
  have hset : pathArcSet P = ((P.zip P.tail).toFinset : Set (V × V)) := by ext e; simp [pathArcSet]
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup, List.length_zip,
    List.length_tail, hP.length_eq]; omega

/-- Equivalence between `IsSpanningDirectedPath` and `Digraph.HasDirectedHamiltonPath`. -/
theorem exists_isSpanningDirectedPath_iff_hasDirectedHamiltonPath {V : Type*} [Fintype V]
    {D : Digraph V} :
    (∃ P : List V, IsSpanningDirectedPath D P) ↔ D.HasDirectedHamiltonPath := by
  constructor
  · rintro ⟨P, hP⟩
    have hne : Nonempty V := Fintype.card_pos_iff.mp (hP.length_eq ▸ hP.1.length_pos)
    let f : Fin P.length → V := fun i ↦ P[i]
    have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨List.nodup_iff_injective_getElem.mp hP.nodup, by rw [Fintype.card_fin, hP.length_eq]⟩
    rw [Digraph.hasDirectedHamiltonPath_iff]
    refine ⟨hne, (finCongr hP.length_eq.symm).trans (Equiv.ofBijective f hbij), fun i hi ↦ ?_⟩
    simpa [f] using List.isChain_iff_getElem.mp hP.isChain i (hP.length_eq.symm ▸ hi)
  · intro hham
    rw [Digraph.hasDirectedHamiltonPath_iff] at hham
    rcases hham with ⟨⟨v₀⟩, ψ, hψ⟩
    let P : List V := List.ofFn ψ
    have hlen : P.length = Fintype.card V := List.length_ofFn
    exact ⟨P, ⟨List.ne_nil_of_length_pos (hlen ▸ Fintype.card_pos_iff.mpr ⟨v₀⟩),
      List.nodup_ofFn.mpr ψ.injective, List.isChain_iff_getElem.mpr fun i hi ↦ by
        simpa [P, List.getElem_ofFn] using hψ i (hlen ▸ hi)⟩, hlen⟩

/-- Digraph isomorphisms preserve spanning directed paths by list mapping. -/
theorem IsSpanningDirectedPath.map_iso {V W : Type*} [Fintype V] [Fintype W] {D : Digraph V}
    {E : Digraph W} (φ : D.Iso E) {P : List V} (hP : IsSpanningDirectedPath D P) :
    IsSpanningDirectedPath E (P.map φ) :=
  ⟨⟨fun h ↦ hP.ne_nil (List.map_eq_nil_iff.mp h), hP.nodup.map φ.injective,
    by rw [List.isChain_map]; exact hP.isChain.imp fun _ _ h ↦ φ.map_rel_iff.mpr h⟩,
    by rw [List.length_map, hP.length_eq, Fintype.card_congr φ.toEquiv]⟩

/-- Two lists `P₀` and `P₁` form a pair of arc-disjoint Hamiltonian paths in `D`. -/
def AreArcDisjointHamiltonPaths {V : Type*} [Fintype V] (D : Digraph V) (P₀ P₁ : List V) :
    Prop :=
  IsSpanningDirectedPath D P₀ ∧ IsSpanningDirectedPath D P₁ ∧
    Disjoint (pathArcSet P₀) (pathArcSet P₁)

/-- Definitional unfolding of `AreArcDisjointHamiltonPaths`. -/
lemma areArcDisjointHamiltonPaths_def {V : Type*} [Fintype V] (D : Digraph V) (P₀ P₁ : List V) :
    AreArcDisjointHamiltonPaths D P₀ P₁ =
      (IsSpanningDirectedPath D P₀ ∧ IsSpanningDirectedPath D P₁ ∧
        Disjoint (pathArcSet P₀) (pathArcSet P₁)) := rfl

/-- Characterization of `AreArcDisjointHamiltonPaths`. -/
@[simp, grind =] theorem areArcDisjointHamiltonPaths_iff {V : Type*} [Fintype V] {D : Digraph V}
    {P₀ P₁ : List V} :
    AreArcDisjointHamiltonPaths D P₀ P₁ ↔
      IsSpanningDirectedPath D P₀ ∧ IsSpanningDirectedPath D P₁ ∧
        Disjoint (pathArcSet P₀) (pathArcSet P₁) := .rfl

/-- Digraph isomorphisms preserve pairs of arc-disjoint Hamiltonian paths. -/
theorem AreArcDisjointHamiltonPaths.map_iso {V W : Type*} [Fintype V] [Fintype W] {D : Digraph V}
    {E : Digraph W} (φ : D.Iso E) {P₀ P₁ : List V} (h : AreArcDisjointHamiltonPaths D P₀ P₁) :
    AreArcDisjointHamiltonPaths E (P₀.map φ) (P₁.map φ) := by
  refine ⟨h.1.map_iso φ, h.2.1.map_iso φ, ?_⟩
  rw [pathArcSet_map, pathArcSet_map, Set.disjoint_left]
  rintro _ ⟨⟨u, v⟩, huv, rfl⟩ ⟨⟨u', v'⟩, huv', hEq⟩
  have hu : u' = u := φ.injective (congrArg Prod.fst hEq)
  have hv : v' = v := φ.injective (congrArg Prod.snd hEq)
  subst hu hv; exact Set.disjoint_left.mp h.2.2 huv huv'

/-- A finite digraph `D` has two arc-disjoint directed Hamiltonian paths. -/
def HasTwoArcDisjointHamiltonPaths {V : Type*} [Fintype V] (D : Digraph V) : Prop :=
  ∃ P₀ P₁ : List V, AreArcDisjointHamiltonPaths D P₀ P₁

/-- Definitional unfolding of `HasTwoArcDisjointHamiltonPaths`. -/
lemma hasTwoArcDisjointHamiltonPaths_def {V : Type*} [Fintype V] (D : Digraph V) :
    HasTwoArcDisjointHamiltonPaths D =
      ∃ P₀ P₁ : List V, AreArcDisjointHamiltonPaths D P₀ P₁ := rfl

/-- Characterization of `HasTwoArcDisjointHamiltonPaths`. -/
@[simp, grind =] theorem hasTwoArcDisjointHamiltonPaths_iff {V : Type*} [Fintype V]
    {D : Digraph V} :
    HasTwoArcDisjointHamiltonPaths D ↔
      ∃ P₀ P₁ : List V, AreArcDisjointHamiltonPaths D P₀ P₁ := .rfl

/-- Digraph isomorphisms preserve `HasTwoArcDisjointHamiltonPaths`. -/
theorem HasTwoArcDisjointHamiltonPaths.of_iso {V W : Type*} [Fintype V] [Fintype W]
    {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (h : HasTwoArcDisjointHamiltonPaths D) :
    HasTwoArcDisjointHamiltonPaths E :=
  let ⟨P₀, P₁, hP⟩ := h; ⟨P₀.map φ, P₁.map φ, hP.map_iso φ⟩

/-- The set of directed arcs of a cyclic vertex list `C`. -/
def cycleArcSet {V : Type*} (C : List V) : Set (V × V) :=
  if h : C = [] then ∅ else insert (C.getLast h, C.head h) (pathArcSet C)

/-- Definitional unfolding of `cycleArcSet`. -/
lemma cycleArcSet_def {V : Type*} (C : List V) :
    cycleArcSet C =
      if h : C = [] then ∅ else insert (C.getLast h, C.head h) (pathArcSet C) := rfl

/-- Membership characterization for `cycleArcSet` of a nonempty list. -/
theorem mem_cycleArcSet_iff {V : Type*} {C : List V} (h : C ≠ []) {e : V × V} :
    e ∈ cycleArcSet C ↔ e = (C.getLast h, C.head h) ∨ e ∈ pathArcSet C := by
  simp [cycleArcSet, h]

/-- Every path arc of `C` belongs to `cycleArcSet C`. -/
theorem pathArcSet_subset_cycleArcSet {V : Type*} (C : List V) : pathArcSet C ⊆ cycleArcSet C := by
  by_cases h : C = []
  · subst h; simp [pathArcSet]
  · intro e he; exact (mem_cycleArcSet_iff h).mpr (.inr he)

private lemma zip_tail_append_singleton {V : Type*} (C : List V) (h : C ≠ []) (x : V) :
    {e | e ∈ C.zip (C.tail ++ [x])} = insert (C.getLast h, x) (pathArcSet C) := by
  induction C with
  | nil => exact absurd rfl h
  | cons a t ih =>
    cases t with
    | nil => ext e; simp [pathArcSet]
    | cons b t' =>
      have ht : b :: t' ≠ [] := List.cons_ne_nil _ _
      ext e
      simp only [List.tail_cons, List.cons_append, List.zip_cons_cons, List.mem_cons,
        Set.mem_ofPred_eq, Set.mem_insert_iff, List.getLast_cons ht]
      have ih' := Set.ext_iff.mp (ih ht) e
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, List.tail_cons] at ih'
      rw [mem_pathArcSet_iff] at ih' ⊢
      change e = (a, b) ∨ e ∈ (b :: t').zip (t' ++ [x]) ↔
        e = ((b :: t').getLast ht, x) ∨ e ∈ (a :: b :: t').zip (b :: t')
      rw [ih', List.zip_cons_cons, List.mem_cons]; tauto

private theorem cycleArcSet_rotate_one {V : Type*} (C : List V) :
    cycleArcSet (C.rotate 1) = cycleArcSet C := by
  cases C with
  | nil => simp [cycleArcSet]
  | cons a t =>
    cases t with
    | nil => simp [cycleArcSet]
    | cons b t' =>
      have hne₁ : a :: b :: t' ≠ [] := List.cons_ne_nil _ _
      have hne₂ : b :: (t' ++ [a]) ≠ [] := List.cons_ne_nil _ _
      have hrot : (a :: b :: t').rotate 1 = b :: (t' ++ [a]) := by simp [List.rotate_cons_succ]
      rw [hrot, cycleArcSet, dite_eq_right hne₂, cycleArcSet, dite_eq_right hne₁,
        ← zip_tail_append_singleton _ hne₂, ← zip_tail_append_singleton _ hne₁]
      ext e
      simp only [Set.mem_ofPred_eq, List.tail_cons, List.head_cons]
      have hzip₁ : (b :: (t' ++ [a])).zip ((t' ++ [a]) ++ [b]) =
          (b :: t').zip (t' ++ [a]) ++ [(a, b)] := by
        rw [show b :: (t' ++ [a]) = (b :: t') ++ [a] by simp, List.zip_append (by simp)]; rfl
      have hzip₂ : (a :: b :: t').zip ((b :: t') ++ [a]) =
          (a, b) :: (b :: t').zip (t' ++ [a]) := by simp [List.zip_cons_cons]
      simp only [hzip₁, hzip₂, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; tauto

/-- Rotating a list preserves `cycleArcSet`. -/
theorem cycleArcSet_rotate {V : Type*} (C : List V) (k : ℕ) :
    cycleArcSet (C.rotate k) = cycleArcSet C := by
  induction k with
  | zero => simp
  | succ k ih => rw [← List.rotate_rotate, cycleArcSet_rotate_one, ih]

/-- Rotating a directed cycle `C` puts any vertex `v ∈ C` at the end. -/
theorem exists_rotate_getLast_eq_of_isDirectedCycle {V : Type*} {D : Digraph V} {C : List V}
    (hC : D.IsDirectedCycle C) {v : V} (hv : v ∈ C) :
    ∃ C' : List V, D.IsDirectedCycle C' ∧ C'.length = C.length ∧
      cycleArcSet C' = cycleArcSet C ∧ C'.getLast? = some v := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
  let C' := C.rotate (k + 1)
  have hlen : C'.length = C.length := by simp [C']
  have hpos : 0 < C'.length := hlen ▸ hC.isDirectedPath.length_pos
  have hne' : C' ≠ [] := List.ne_nil_of_length_pos hpos
  refine ⟨C', hC.rotate (k + 1), hlen, cycleArcSet_rotate C (k + 1), ?_⟩
  rw [List.getLast?_eq_some_getLast hne', List.getLast_eq_getElem]
  have hget := List.getElem_rotate (l := C) (n := k + 1) (k := C'.length - 1) (by rw [hlen]; omega)
  have hmod : (C.length - 1 + (k + 1)) % C.length = k := by
    rw [show C.length - 1 + (k + 1) = C.length + k by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hk]
  simp [C', hlen, hmod] at hget ⊢

/-- Two lists `C₀` and `C₁` form a pair of arc-disjoint Hamiltonian cycles in `D`. -/
def AreArcDisjointHamiltonCycles {V : Type*} [Fintype V] (D : Digraph V) (C₀ C₁ : List V) :
    Prop :=
  D.IsDirectedCycle C₀ ∧ C₀.length = Fintype.card V ∧
    D.IsDirectedCycle C₁ ∧ C₁.length = Fintype.card V ∧
    Disjoint (cycleArcSet C₀) (cycleArcSet C₁)

/-- Definitional unfolding of `AreArcDisjointHamiltonCycles`. -/
lemma areArcDisjointHamiltonCycles_def {V : Type*} [Fintype V] (D : Digraph V)
    (C₀ C₁ : List V) :
    AreArcDisjointHamiltonCycles D C₀ C₁ =
      (D.IsDirectedCycle C₀ ∧ C₀.length = Fintype.card V ∧
        D.IsDirectedCycle C₁ ∧ C₁.length = Fintype.card V ∧
        Disjoint (cycleArcSet C₀) (cycleArcSet C₁)) := rfl

/-- Characterization of `AreArcDisjointHamiltonCycles`. -/
@[simp, grind =] theorem areArcDisjointHamiltonCycles_iff {V : Type*} [Fintype V] {D : Digraph V}
    {C₀ C₁ : List V} :
    AreArcDisjointHamiltonCycles D C₀ C₁ ↔
      D.IsDirectedCycle C₀ ∧ C₀.length = Fintype.card V ∧
        D.IsDirectedCycle C₁ ∧ C₁.length = Fintype.card V ∧
        Disjoint (cycleArcSet C₀) (cycleArcSet C₁) := .rfl

/-- Hamiltonian cycle witness from `AreArcDisjointHamiltonCycles`. -/
theorem AreArcDisjointHamiltonCycles.hasDirectedHamiltonCycle {V : Type*} [Fintype V]
    {D : Digraph V} {C₀ C₁ : List V} (h : AreArcDisjointHamiltonCycles D C₀ C₁) :
    D.HasDirectedHamiltonCycle := h.1.hasDirectedHamiltonCycle_of_length_eq_card h.2.1

/-- A pair of arc-disjoint Hamiltonian cycles yields a pair of arc-disjoint Hamiltonian paths. -/
theorem AreArcDisjointHamiltonCycles.hasTwoArcDisjointHamiltonPaths {V : Type*} [Fintype V]
    {D : Digraph V} {C₀ C₁ : List V} (h : AreArcDisjointHamiltonCycles D C₀ C₁) :
    HasTwoArcDisjointHamiltonPaths D :=
  ⟨C₀, C₁, ⟨h.1.isDirectedPath, h.2.1⟩, ⟨h.2.2.1.isDirectedPath, h.2.2.2.1⟩,
    h.2.2.2.2.mono (pathArcSet_subset_cycleArcSet C₀) (pathArcSet_subset_cycleArcSet C₁)⟩

/-- The difference subgroup `⟨b * a⁻¹⟩` associated to a pair `(a, b)` of elements of `G`. -/
def diffSubgroup {G : Type*} [Group G] (a b : G) : Subgroup G := Subgroup.zpowers (b * a⁻¹)

/-- Definitional unfolding of `diffSubgroup`. -/
lemma diffSubgroup_def {G : Type*} [Group G] (a b : G) :
    diffSubgroup a b = Subgroup.zpowers (b * a⁻¹) := rfl

/-- Membership characterization for `diffSubgroup`. -/
@[simp, grind =] theorem mem_diffSubgroup_iff {G : Type*} [Group G] {a b x : G} :
    x ∈ diffSubgroup a b ↔ x ∈ Subgroup.zpowers (b * a⁻¹) := .rfl

end ArcSetsAndPairs

/-! ### Section 2: Arc Forcing and Terminal Cosets -/

section ArcForcingAndTerminalCosets

/-- Adjacency in the right Cayley digraph on `{a, b}` holds iff `y = x * a ∨ y = x * b`. -/
theorem cayley_pair_adj {G : Type*} [Group G] (a b x y : G) :
    (Digraph.cayley G {a, b}).Adj x y ↔ y = x * a ∨ y = x * b := by
  rw [Digraph.cayley_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
    inv_mul_eq_iff_eq_mul, inv_mul_eq_iff_eq_mul]

/-- Every arc `(x, y)` in a spanning path of `cayley G {a, b}` has `y = x * a ∨ y = x * b`. -/
theorem mem_pathArcSet_cayley_pair {G : Type*} [Group G] [Fintype G] {a b : G} {P : List G}
    (hP : IsSpanningDirectedPath (Digraph.cayley G {a, b}) P) {x y : G}
    (hxy : (x, y) ∈ pathArcSet P) : y = x * a ∨ y = x * b :=
  (cayley_pair_adj a b x y).mp (adj_of_mem_pathArcSet hP.isChain hxy)

/-- Every nonterminal vertex `x` has outgoing arc `(x, x * a)` or `(x, x * b)`. -/
theorem mem_pathArcSet_cayley_pair_or {G : Type*} [Group G] [Fintype G] {a b : G} {P : List G}
    (hP : IsSpanningDirectedPath (Digraph.cayley G {a, b}) P) {x : G}
    (hx : x ≠ P.getLast hP.ne_nil) :
    (x, x * a) ∈ pathArcSet P ∨ (x, x * b) ∈ pathArcSet P := by
  obtain ⟨y, hy⟩ := exists_mem_pathArcSet_of_ne_getLast hP.ne_nil
    (mem_of_isSpanningDirectedPath hP x) hx
  rcases mem_pathArcSet_cayley_pair hP hy with rfl | rfl <;> [exact .inl hy; exact .inr hy]

/-- When `a ≠ b`, a duplicate-free list cannot contain both `(x, x * a)` and `(x, x * b)`. -/
theorem not_both_mem_pathArcSet_cayley {G : Type*} [Group G] {a b : G} (hab : a ≠ b) {P : List G}
    (hnd : P.Nodup) (x : G) : ¬ ((x, x * a) ∈ pathArcSet P ∧ (x, x * b) ∈ pathArcSet P) :=
  fun ⟨ha, hb⟩ ↦ hab (mul_left_cancel (eq_of_mem_pathArcSet_left hnd ha hb))

/-- **Arc forcing (exclusion step)**: if `(x, x * b) ∈ pathArcSet P` and `a ≠ b`, then
`x * (b * a⁻¹)` cannot use the generator `a` in `P`. -/
theorem arc_forcing_not_mem {G : Type*} [Group G] {a b : G} (hab : a ≠ b) {P : List G}
    (hnd : P.Nodup) {x : G} (hxb : (x, x * b) ∈ pathArcSet P) :
    (x * (b * a⁻¹), (x * (b * a⁻¹)) * a) ∉ pathArcSet P := by
  intro hxa
  have hhead : (x * (b * a⁻¹)) * a = x * b := by rw [mul_assoc, inv_mul_cancel_right]
  rw [hhead] at hxa
  have hx_eq := eq_of_mem_pathArcSet_right hnd hxa hxb
  have heta : b * a⁻¹ = 1 := mul_left_cancel (hx_eq.trans (mul_one x).symm)
  exact hab (eq_of_mul_inv_eq_one heta).symm

/-- **Arc forcing (propagation step)**: if `(x, x * b) ∈ pathArcSet P` and `x * (b * a⁻¹)` is
not the terminal vertex of `P`, then `(x * (b * a⁻¹), (x * (b * a⁻¹)) * b) ∈ pathArcSet P`. -/
theorem arc_forcing_step {G : Type*} [Group G] [Fintype G] {a b : G} (hab : a ≠ b) {P : List G}
    (hP : IsSpanningDirectedPath (Digraph.cayley G {a, b}) P) {x : G}
    (hxb : (x, x * b) ∈ pathArcSet P) (hlast : x * (b * a⁻¹) ≠ P.getLast hP.ne_nil) :
    (x * (b * a⁻¹), (x * (b * a⁻¹)) * b) ∈ pathArcSet P :=
  (mem_pathArcSet_cayley_pair_or hP hlast).resolve_left (arc_forcing_not_mem hab hP.nodup hxb)

private lemma mem_zpowers_iff_exists_nat_pow {G : Type*} [Group G] [Finite G] (η z : G) :
    z ∈ Subgroup.zpowers η ↔ ∃ k : ℕ, η ^ k = z := by
  refine ⟨fun hz ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ Subgroup.npow_mem_zpowers η k⟩
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
  have hqpos : (0 : ℤ) < (orderOf η : ℤ) := Int.natCast_pos.mpr (orderOf_pos η)
  let r : ℤ := n % (orderOf η : ℤ)
  refine ⟨r.toNat, ?_⟩
  rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg n hqpos.ne')]
  have hdiv : (orderOf η : ℤ) * (n / (orderOf η : ℤ)) + r = n := Int.mul_ediv_add_emod n _
  calc η ^ r = (η ^ (orderOf η : ℤ)) ^ (n / (orderOf η : ℤ)) * η ^ r := by
        rw [zpow_natCast, pow_orderOf_eq_one, one_zpow, one_mul]
    _ = η ^ n := by rw [← zpow_mul, ← zpow_add, hdiv]

private lemma arc_forcing_step_pow {G : Type*} [Group G] [Fintype G] {a b : G} (hab : a ≠ b)
    {P : List G} (hP : IsSpanningDirectedPath (Digraph.cayley G {a, b}) P) {x : G}
    (hx : x⁻¹ * P.getLast hP.ne_nil ∉ diffSubgroup a b)
    (hxb : (x, x * b) ∈ pathArcSet P) (k : ℕ) :
    (x * (b * a⁻¹) ^ k, (x * (b * a⁻¹) ^ k) * b) ∈ pathArcSet P := by
  induction k with
  | zero => simpa using hxb
  | succ k ih =>
    have hlast : x * (b * a⁻¹) ^ (k + 1) ≠ P.getLast hP.ne_nil := fun hEq ↦
      hx (by rw [← hEq, inv_mul_cancel_left]; exact Subgroup.npow_mem_zpowers _ _)
    rw [pow_succ, ← mul_assoc] at hlast ⊢
    exact arc_forcing_step hab hP ih hlast

/-- **Arc forcing on nonterminal cosets**: every left coset of `diffSubgroup a b` not containing
the terminal vertex uses a single generator throughout. -/
theorem arc_forcing_nonterminal_coset {G : Type*} [Group G] [Fintype G] {a b : G} (hab : a ≠ b)
    {P : List G} (hP : IsSpanningDirectedPath (Digraph.cayley G {a, b}) P) {x : G}
    (hx : x⁻¹ * P.getLast hP.ne_nil ∉ diffSubgroup a b) :
    (∀ h ∈ diffSubgroup a b, (x * h, (x * h) * a) ∈ pathArcSet P) ∨
      (∀ h ∈ diffSubgroup a b, (x * h, (x * h) * b) ∈ pathArcSet P) := by
  by_cases hex : ∃ h₀ ∈ diffSubgroup a b, (x * h₀, (x * h₀) * b) ∈ pathArcSet P
  · right
    obtain ⟨h₀, hh₀, hxh₀⟩ := hex
    have hx₀ : (x * h₀)⁻¹ * P.getLast hP.ne_nil ∉ diffSubgroup a b := fun hmem ↦
      hx (by simpa [mul_assoc] using (diffSubgroup a b).mul_mem hh₀ hmem)
    intro h hh
    obtain ⟨k, hk⟩ := (mem_zpowers_iff_exists_nat_pow (b * a⁻¹) (h₀⁻¹ * h)).mp
      ((diffSubgroup a b).mul_mem ((diffSubgroup a b).inv_mem hh₀) hh)
    rw [show x * h = (x * h₀) * (b * a⁻¹) ^ k by
      rw [hk, ← mul_assoc, mul_assoc x h₀ h₀⁻¹, mul_inv_cancel, mul_one]]
    exact arc_forcing_step_pow hab hP hx₀ hxh₀ k
  · left; push Not at hex; intro h hh
    have hne : x * h ≠ P.getLast hP.ne_nil := fun hEq ↦
      hx (by rw [← hEq, inv_mul_cancel_left]; exact hh)
    exact (mem_pathArcSet_cayley_pair_or hP hne).resolve_right (hex h hh)

/-- Pointwise left-coset form of `arc_forcing_nonterminal_coset`. -/
theorem arc_forcing_nonterminal_leftCoset {G : Type*} [Group G] [Fintype G] {a b : G} (hab : a ≠ b)
    {P : List G} (hP : IsSpanningDirectedPath (Digraph.cayley G {a, b}) P) {x : G}
    (hx : P.getLast hP.ne_nil ∉ x • (diffSubgroup a b : Set G)) :
    (∀ y ∈ x • (diffSubgroup a b : Set G), (y, y * a) ∈ pathArcSet P) ∨
      (∀ y ∈ x • (diffSubgroup a b : Set G), (y, y * b) ∈ pathArcSet P) := by
  have hx' : x⁻¹ * P.getLast hP.ne_nil ∉ diffSubgroup a b := by
    rwa [← SetLike.mem_coe, ← mem_leftCoset_iff]
  rcases arc_forcing_nonterminal_coset hab hP hx' with ha | hb
  · exact .inl fun y hy ↦ by simpa using ha (x⁻¹ * y) ((mem_leftCoset_iff x).mp hy)
  · exact .inr fun y hy ↦ by simpa using hb (x⁻¹ * y) ((mem_leftCoset_iff x).mp hy)

/-- **Arc forcing on the terminal coset**: along `τ * η, ..., τ * η ^ (q - 1)`, the generator
choices form a block of `a`-choices followed by a block of `b`-choices. -/
theorem arc_forcing_terminal_coset {G : Type*} [Group G] [Fintype G] {a b : G} (hab : a ≠ b)
    {P : List G} (hP : IsSpanningDirectedPath (Digraph.cayley G {a, b}) P) :
    ∃ s : ℕ, 1 ≤ s ∧ s ≤ orderOf (b * a⁻¹) ∧
      (∀ k : ℕ, 1 ≤ k → k < s →
        (P.getLast hP.ne_nil * (b * a⁻¹) ^ k,
          (P.getLast hP.ne_nil * (b * a⁻¹) ^ k) * a) ∈ pathArcSet P) ∧
      (∀ k : ℕ, s ≤ k → k < orderOf (b * a⁻¹) →
        (P.getLast hP.ne_nil * (b * a⁻¹) ^ k,
          (P.getLast hP.ne_nil * (b * a⁻¹) ^ k) * b) ∈ pathArcSet P) := by
  classical
  let η := b * a⁻¹; let q := orderOf η; let τ := P.getLast hP.ne_nil
  have hne_tau : ∀ k : ℕ, 1 ≤ k → k < q → τ * η ^ k ≠ τ := fun k hk1 hkq hEq ↦ by
    have hdvd := orderOf_dvd_of_pow_eq_one
      (mul_left_cancel (hEq.trans (mul_one τ).symm))
    exact absurd (Nat.le_of_dvd hk1 hdvd) (Nat.not_le_of_lt hkq)
  let S : Finset ℕ := (Finset.Ico 1 q).filter fun k ↦ (τ * η ^ k, (τ * η ^ k) * b) ∈ pathArcSet P
  by_cases hS : S.Nonempty
  · have hm := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.min'_mem S hS)).1
    refine ⟨S.min' hS, hm.1, hm.2.le, fun k hk1 hkmin ↦ ?_, fun k hsk hkq ↦ ?_⟩
    · exact (mem_pathArcSet_cayley_pair_or hP (hne_tau k hk1 (lt_of_lt_of_le hkmin hm.2.le)))
        |>.resolve_right fun hb ↦ Nat.not_lt_of_ge (Finset.min'_le S k
          (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hk1, lt_of_lt_of_le hkmin hm.2.le⟩, hb⟩))
          hkmin
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hsk
      induction d with
      | zero => exact (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
      | succ d ih =>
        have hstep := ih (by omega) (by omega)
        have hne' : (τ * η ^ (S.min' hS + d)) * η ≠ τ := by
          rw [mul_assoc, ← pow_succ]; exact hne_tau _ (by omega) hkq
        rw [show S.min' hS + (d + 1) = S.min' hS + d + 1 by omega, pow_succ, ← mul_assoc]
        exact arc_forcing_step hab hP hstep hne'
  · refine ⟨q, orderOf_pos η, le_rfl, fun k hk1 hkq ↦ ?_,
      fun k hqk hkq ↦ by dsimp only [q, η] at hqk; omega⟩
    exact (mem_pathArcSet_cayley_pair_or hP (hne_tau k hk1 hkq)).resolve_right fun hb ↦
      hS ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hk1, hkq⟩, hb⟩⟩

/-- Uniqueness of the terminal-coset cut index `s ∈ [1, orderOf (b * a⁻¹)]` when `a ≠ b`. -/
theorem arc_forcing_terminal_coset_unique {G : Type*} [Group G] [Fintype G] {a b : G}
    (hab : a ≠ b) {P : List G} (hP : IsSpanningDirectedPath (Digraph.cayley G {a, b}) P)
    {s₁ s₂ : ℕ} (hs₁ : 1 ≤ s₁ ∧ s₁ ≤ orderOf (b * a⁻¹)) (hs₂ : 1 ≤ s₂ ∧ s₂ ≤ orderOf (b * a⁻¹))
    (ha₁ : ∀ k : ℕ, 1 ≤ k → k < s₁ →
      (P.getLast hP.ne_nil * (b * a⁻¹) ^ k,
        (P.getLast hP.ne_nil * (b * a⁻¹) ^ k) * a) ∈ pathArcSet P)
    (hb₁ : ∀ k : ℕ, s₁ ≤ k → k < orderOf (b * a⁻¹) →
      (P.getLast hP.ne_nil * (b * a⁻¹) ^ k,
        (P.getLast hP.ne_nil * (b * a⁻¹) ^ k) * b) ∈ pathArcSet P)
    (ha₂ : ∀ k : ℕ, 1 ≤ k → k < s₂ →
      (P.getLast hP.ne_nil * (b * a⁻¹) ^ k,
        (P.getLast hP.ne_nil * (b * a⁻¹) ^ k) * a) ∈ pathArcSet P)
    (hb₂ : ∀ k : ℕ, s₂ ≤ k → k < orderOf (b * a⁻¹) →
      (P.getLast hP.ne_nil * (b * a⁻¹) ^ k,
        (P.getLast hP.ne_nil * (b * a⁻¹) ^ k) * b) ∈ pathArcSet P) :
    s₁ = s₂ := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact not_both_mem_pathArcSet_cayley hab hP.nodup (P.getLast hP.ne_nil * (b * a⁻¹) ^ s₁)
      ⟨ha₂ s₁ hs₁.1 hlt, hb₁ s₁ le_rfl (lt_of_lt_of_le hlt hs₂.2)⟩
  · exact not_both_mem_pathArcSet_cayley hab hP.nodup (P.getLast hP.ne_nil * (b * a⁻¹) ^ s₂)
      ⟨ha₁ s₂ hs₂.1 hgt, hb₂ s₂ le_rfl (lt_of_lt_of_le hgt hs₁.2)⟩

private lemma injective_of_leftCoset_const {G : Type*} [Group G] {a b : G} (hab : a ≠ b)
    (f : G → G) (hchoice : ∀ x : G, f x = x * a ∨ f x = x * b)
    (hcoset : ∀ x y : G, x⁻¹ * y ∈ diffSubgroup a b → (f x = x * a ↔ f y = y * a)) :
    Function.Injective f := by
  intro x y hxy
  rcases hchoice x with hxa | hxb <;> rcases hchoice y with hya | hyb
  · exact mul_right_cancel (hxa.symm.trans (hxy.trans hya))
  · have hyx : y⁻¹ * x = b * a⁻¹ := by
      calc y⁻¹ * x = y⁻¹ * (x * a) * a⁻¹ := by rw [mul_assoc, mul_inv_cancel_right]
      _ = y⁻¹ * (y * b) * a⁻¹ := by rw [← hxa, hxy, hyb]
      _ = b * a⁻¹ := by rw [inv_mul_cancel_left]
    have hya' := (hcoset y x (hyx ▸ Subgroup.mem_zpowers (b * a⁻¹))).mpr hxa
    exact absurd (mul_left_cancel (hya'.symm.trans hyb)) hab
  · have hxy' : x⁻¹ * y = b * a⁻¹ := by
      calc x⁻¹ * y = x⁻¹ * (y * a) * a⁻¹ := by rw [mul_assoc, mul_inv_cancel_right]
      _ = x⁻¹ * (x * b) * a⁻¹ := by rw [← hya, ← hxy, hxb]
      _ = b * a⁻¹ := by rw [inv_mul_cancel_left]
    have hxa' := (hcoset x y (hxy' ▸ Subgroup.mem_zpowers (b * a⁻¹))).mpr hya
    exact absurd (mul_left_cancel (hxa'.symm.trans hxb)) hab
  · exact mul_right_cancel (hxb.symm.trans (hxy.trans hyb))

private lemma exists_closing_generator_aux {G : Type*} [Group G] [Fintype G]
    {a b : G} (hab : a ≠ b) {P₀ P₁ : List G}
    (hP : AreArcDisjointHamiltonPaths (Digraph.cayley G {a, b}) P₀ P₁)
    {c₀ c₁ : G} (hc₀ : c₀ = a ∨ c₀ = b) (hc_ne : c₀ ≠ c₁)
    (hc₁_mem : ∀ h ∈ diffSubgroup a b,
      (P₀.getLast hP.1.ne_nil * h, (P₀.getLast hP.1.ne_nil * h) * c₁) ∈ pathArcSet P₁) :
    (P₀.getLast hP.1.ne_nil) * c₀ = P₀.head hP.1.ne_nil ∧
      (P₀.getLast hP.1.ne_nil, P₀.head hP.1.ne_nil) ∉ pathArcSet P₁ := by
  classical
  set τ₀ := P₀.getLast hP.1.ne_nil
  set H := diffSubgroup a b
  have hc₀_coset : ∀ h ∈ H, τ₀ * h ≠ τ₀ → (τ₀ * h, (τ₀ * h) * c₀) ∈ pathArcSet P₀ := by
    intro h hh hne
    rcases mem_pathArcSet_cayley_pair_or hP.1 hne with ha | hb
    · rcases hc₀ with rfl | rfl
      · exact ha
      · have hdisj := Set.disjoint_left.mp hP.2.2 ha
        have hm := hc₁_mem h hh
        have hc₁_eq : c₁ = a := mul_left_cancel
          ((mem_pathArcSet_cayley_pair hP.2.1 hm).resolve_right
            fun hb ↦ hc_ne.symm (mul_left_cancel hb))
        exact absurd (hc₁_eq ▸ hm) hdisj
    · rcases hc₀ with rfl | rfl
      · have hdisj := Set.disjoint_left.mp hP.2.2 hb
        have hm := hc₁_mem h hh
        have hc₁_eq : c₁ = b := mul_left_cancel ((mem_pathArcSet_cayley_pair hP.2.1 hm).resolve_left
          fun ha ↦ hc_ne.symm (mul_left_cancel ha))
        exact absurd (hc₁_eq ▸ hm) hdisj
      · exact hb
  let σ : G → G := fun x ↦
    if hx : x = τ₀ then τ₀ * c₀
    else (existsUnique_succ_of_isSpanningDirectedPath hP.1 hx).choose
  have hσ_mem : ∀ {x : G} (hx : x ≠ τ₀), (x, σ x) ∈ pathArcSet P₀ := fun {x} hx ↦ by
    dsimp [σ]; rw [dite_eq_right hx]
    exact (existsUnique_succ_of_isSpanningDirectedPath hP.1 hx).choose_spec.1
  have hσ_choice : ∀ x : G, σ x = x * a ∨ σ x = x * b := fun x ↦ by
    by_cases hx : x = τ₀
    · subst hx; simpa [σ] using hc₀
    · exact mem_pathArcSet_cayley_pair hP.1 (hσ_mem hx)
  have hσ_coset : ∀ x y : G, x⁻¹ * y ∈ H → (σ x = x * a ↔ σ y = y * a) := by
    intro x y hxy
    have hsame : ∀ z : G, z⁻¹ * τ₀ ∈ H → σ z = z * c₀ := fun z hz ↦ by
      by_cases hzt : z = τ₀
      · subst hzt; simp [σ]
      · have harc := hc₀_coset (τ₀⁻¹ * z) (by simpa using H.inv_mem hz)
          (by rwa [mul_inv_cancel_left])
        rw [mul_inv_cancel_left] at harc
        exact eq_of_mem_pathArcSet_left hP.1.nodup (hσ_mem hzt) harc
    by_cases hxτ : x⁻¹ * τ₀ ∈ H
    · have hyτ : y⁻¹ * τ₀ ∈ H := by simpa [mul_assoc] using H.mul_mem (H.inv_mem hxy) hxτ
      rw [hsame x hxτ, hsame y hyτ]
      simp
    · have hyτ : y⁻¹ * τ₀ ∉ H := fun h ↦ hxτ (by simpa [mul_assoc] using H.mul_mem hxy h)
      have hxne : x ≠ τ₀ := fun h ↦ hxτ (by subst h; simp [H.one_mem])
      have hyne : y ≠ τ₀ := fun h ↦ hyτ (by subst h; simp [H.one_mem])
      rcases arc_forcing_nonterminal_coset hab hP.1 hxτ with ha | hb
      · have hxa : σ x = x * a :=
          eq_of_mem_pathArcSet_left hP.1.nodup (hσ_mem hxne) (by simpa using ha 1 H.one_mem)
        have hya : σ y = y * a :=
          eq_of_mem_pathArcSet_left hP.1.nodup (hσ_mem hyne)
            (by simpa [mul_inv_cancel_left] using ha (x⁻¹ * y) hxy)
        simp [hxa, hya]
      · have hxb : σ x = x * b :=
          eq_of_mem_pathArcSet_left hP.1.nodup (hσ_mem hxne) (by simpa using hb 1 H.one_mem)
        have hyb : σ y = y * b :=
          eq_of_mem_pathArcSet_left hP.1.nodup (hσ_mem hyne)
            (by simpa [mul_inv_cancel_left] using hb (x⁻¹ * y) hxy)
        have hxa : σ x ≠ x * a := fun h ↦ hab (mul_left_cancel (h.symm.trans hxb))
        have hya : σ y ≠ y * a := fun h ↦ hab (mul_left_cancel (h.symm.trans hyb))
        simp [hxa, hya]
  have hinj := injective_of_leftCoset_const hab σ hσ_choice hσ_coset
  have hhead : τ₀ * c₀ = P₀.head hP.1.ne_nil := by
    by_contra hne
    obtain ⟨x, hx⟩ := exists_mem_pathArcSet_of_ne_head hP.1.ne_nil
      (mem_of_isSpanningDirectedPath hP.1 (τ₀ * c₀)) hne
    have hxτ : x ≠ τ₀ := fun h ↦ by
      subst h; exact not_mem_pathArcSet_getLast hP.1.ne_nil hP.1.nodup _ hx
    exact hxτ (hinj ((eq_of_mem_pathArcSet_left hP.1.nodup (hσ_mem hxτ) hx).trans (by simp [σ])))
  refine ⟨hhead, fun hmem ↦ ?_⟩
  rw [← hhead] at hmem
  exact hc_ne (mul_left_cancel
    (eq_of_mem_pathArcSet_left hP.2.1.nodup hmem (by simpa using hc₁_mem 1 H.one_mem)))

private lemma exists_closing_generator_of_distinct_coset {G : Type*} [Group G] [Fintype G]
    {a b : G} (hab : a ≠ b) {P₀ P₁ : List G}
    (hP : AreArcDisjointHamiltonPaths (Digraph.cayley G {a, b}) P₀ P₁)
    (hdiff : (P₀.getLast hP.1.ne_nil)⁻¹ * P₁.getLast hP.2.1.ne_nil ∉ diffSubgroup a b) :
    ∃ c₀ : G, (c₀ = a ∨ c₀ = b) ∧
      (P₀.getLast hP.1.ne_nil) * c₀ = P₀.head hP.1.ne_nil ∧
      (P₀.getLast hP.1.ne_nil, P₀.head hP.1.ne_nil) ∉ pathArcSet P₁ :=
  (arc_forcing_nonterminal_coset hab hP.2.1 hdiff).elim
    (fun ha ↦ ⟨b, .inr rfl, exists_closing_generator_aux hab hP (.inr rfl) hab.symm ha⟩)
    (fun hb ↦ ⟨a, .inl rfl, exists_closing_generator_aux hab hP (.inl rfl) hab hb⟩)

/-- **Distinct terminal cosets yield two arc-disjoint Hamiltonian cycles**: if two arc-disjoint
Hamiltonian paths in `Digraph.cayley G {a, b}` (`a ≠ b`) terminate in distinct left cosets of
`diffSubgroup a b`, closing them gives two arc-disjoint Hamiltonian cycles. -/
theorem areArcDisjointHamiltonCycles_of_distinct_terminal_cosets {G : Type*} [Group G] [Fintype G]
    {a b : G} (hab : a ≠ b) {P₀ P₁ : List G}
    (hP : AreArcDisjointHamiltonPaths (Digraph.cayley G {a, b}) P₀ P₁)
    (hdiff : (P₀.getLast hP.1.ne_nil)⁻¹ * P₁.getLast hP.2.1.ne_nil ∉ diffSubgroup a b) :
    AreArcDisjointHamiltonCycles (Digraph.cayley G {a, b}) P₀ P₁ := by
  have hdiff' : (P₁.getLast hP.2.1.ne_nil)⁻¹ * P₀.getLast hP.1.ne_nil ∉ diffSubgroup a b :=
    fun hmem ↦ hdiff (by simpa using (diffSubgroup a b).inv_mem hmem)
  obtain ⟨c₀, hc₀, hhead₀, hnot₁⟩ := exists_closing_generator_of_distinct_coset hab hP hdiff
  obtain ⟨c₁, hc₁, hhead₁, hnot₀⟩ :=
    exists_closing_generator_of_distinct_coset hab ⟨hP.2.1, hP.1, hP.2.2.symm⟩ hdiff'
  have hadj₀ : (Digraph.cayley G {a, b}).Adj (P₀.getLast hP.1.ne_nil) (P₀.head hP.1.ne_nil) := by
    rw [cayley_pair_adj, ← hhead₀]; exact hc₀.imp (fun h ↦ by rw [h]) (fun h ↦ by rw [h])
  have hadj₁ :
      (Digraph.cayley G {a, b}).Adj (P₁.getLast hP.2.1.ne_nil) (P₁.head hP.2.1.ne_nil) := by
    rw [cayley_pair_adj, ← hhead₁]; exact hc₁.imp (fun h ↦ by rw [h]) (fun h ↦ by rw [h])
  refine ⟨⟨hP.1.ne_nil, hP.1.nodup, hP.1.isChain, hadj₀⟩, hP.1.length_eq,
    ⟨hP.2.1.ne_nil, hP.2.1.nodup, hP.2.1.isChain, hadj₁⟩, hP.2.1.length_eq, ?_⟩
  rw [Set.disjoint_left]
  intro e he₀ he₁
  rw [mem_cycleArcSet_iff hP.1.ne_nil] at he₀
  rw [mem_cycleArcSet_iff hP.2.1.ne_nil] at he₁
  rcases he₀ with rfl | he₀ <;> rcases he₁ with he₁ | he₁
  · have hτ : P₀.getLast hP.1.ne_nil = P₁.getLast hP.2.1.ne_nil := (Prod.mk.inj he₁).1
    exact hdiff (by rw [hτ, inv_mul_cancel]; exact (diffSubgroup a b).one_mem)
  · exact hnot₁ he₁
  · exact hnot₀ (he₁ ▸ he₀)
  · exact Set.disjoint_left.mp hP.2.2 he₀ he₁

/-- Existence of two arc-disjoint Hamiltonian paths in `Digraph.cayley G {a, b}` (`a ≠ b`)
implies the existence of a pair whose terminal vertices both lie in `diffSubgroup a b`. -/
theorem exists_terminal_in_diffSubgroup_of_hasTwoArcDisjointHamiltonPaths {G : Type*} [Group G]
    [Fintype G] {a b : G} (hab : a ≠ b)
    (h : HasTwoArcDisjointHamiltonPaths (Digraph.cayley G {a, b})) :
    ∃ P₀ P₁ : List G, AreArcDisjointHamiltonPaths (Digraph.cayley G {a, b}) P₀ P₁ ∧
      (∃ y ∈ diffSubgroup a b, P₀.getLast? = some y) ∧
      (∃ y ∈ diffSubgroup a b, P₁.getLast? = some y) := by
  obtain ⟨P₀, P₁, hP⟩ := h
  set τ₀ := P₀.getLast hP.1.ne_nil; set τ₁ := P₁.getLast hP.2.1.ne_nil
  by_cases hsame : τ₀⁻¹ * τ₁ ∈ diffSubgroup a b
  · let φ := Digraph.cayleyLeftMulIso G {a, b} τ₀⁻¹
    refine ⟨P₀.map φ, P₁.map φ, hP.map_iso φ, ⟨1, (diffSubgroup a b).one_mem, ?_⟩,
      ⟨τ₀⁻¹ * τ₁, hsame, ?_⟩⟩
    · rw [List.getLast?_map, List.getLast?_eq_some_getLast hP.1.ne_nil]; simp [φ, τ₀]
    · rw [List.getLast?_map, List.getLast?_eq_some_getLast hP.2.1.ne_nil]; rfl
  · have hcyc := areArcDisjointHamiltonCycles_of_distinct_terminal_cosets hab hP hsame
    obtain ⟨C₀, hC₀, hlen₀, harc₀, hlast₀⟩ := exists_rotate_getLast_eq_of_isDirectedCycle hcyc.1
      (mem_of_isSpanningDirectedPath hP.1 1)
    obtain ⟨C₁, hC₁, hlen₁, harc₁, hlast₁⟩ := exists_rotate_getLast_eq_of_isDirectedCycle
      hcyc.2.2.1 (mem_of_isSpanningDirectedPath hP.2.1 1)
    exact ⟨C₀, C₁, ⟨⟨hC₀.isDirectedPath, hlen₀.trans hP.1.length_eq⟩,
      ⟨hC₁.isDirectedPath, hlen₁.trans hP.2.1.length_eq⟩,
      hcyc.2.2.2.2.mono (harc₀ ▸ pathArcSet_subset_cycleArcSet C₀)
        (harc₁ ▸ pathArcSet_subset_cycleArcSet C₁)⟩,
      ⟨1, (diffSubgroup a b).one_mem, hlast₀⟩, ⟨1, (diffSubgroup a b).one_mem, hlast₁⟩⟩

/-- Existence of two arc-disjoint Hamiltonian paths in `Digraph.cayley G {a, b}` (`a ≠ b`)
implies the existence of a pair whose terminal vertices lie in the same left coset of
`diffSubgroup a b`. -/
theorem exists_same_leftCoset_of_hasTwoArcDisjointHamiltonPaths {G : Type*} [Group G] [Fintype G]
    {a b : G} (hab : a ≠ b) (h : HasTwoArcDisjointHamiltonPaths (Digraph.cayley G {a, b})) :
    ∃ P₀ P₁ : List G, ∃ hP : AreArcDisjointHamiltonPaths (Digraph.cayley G {a, b}) P₀ P₁,
      (P₀.getLast hP.1.ne_nil)⁻¹ * P₁.getLast hP.2.1.ne_nil ∈ diffSubgroup a b := by
  obtain ⟨P₀, P₁, hP, ⟨y₀, hy₀, hlast₀⟩, ⟨y₁, hy₁, hlast₁⟩⟩ :=
    exists_terminal_in_diffSubgroup_of_hasTwoArcDisjointHamiltonPaths hab h
  have h0 : P₀.getLast hP.1.ne_nil = y₀ := by
    rw [List.getLast?_eq_some_getLast hP.1.ne_nil] at hlast₀; exact Option.some.inj hlast₀
  have h1 : P₁.getLast hP.2.1.ne_nil = y₁ := by
    rw [List.getLast?_eq_some_getLast hP.2.1.ne_nil] at hlast₁; exact Option.some.inj hlast₁
  exact ⟨P₀, P₁, hP, h0 ▸ h1 ▸ (diffSubgroup a b).mul_mem ((diffSubgroup a b).inv_mem hy₀) hy₁⟩

end ArcForcingAndTerminalCosets

/-! ### Section 3: Normal Difference Subgroup Coordinates `(q, g, r, t)` -/

section NormalDifferenceCoordinates

/-- The order of `b * a⁻¹` in a finite group `G` is nonzero. -/
scoped instance instNeZeroOrderOfDiff {G : Type*} [Group G] [Finite G] (a b : G) :
    NeZero (orderOf (b * a⁻¹)) := ⟨(orderOf_pos (b * a⁻¹)).ne'⟩

/-- The index of `diffSubgroup a b` in a finite group `G` is nonzero. -/
scoped instance instNeZeroIndexDiffSubgroup {G : Type*} [Group G] [Finite G] (a b : G) :
    NeZero (diffSubgroup a b).index := by
  refine ⟨fun h0 ↦ ?_⟩
  have hmul := (diffSubgroup a b).index_mul_card
  rw [h0, zero_mul] at hmul
  exact Nat.card_pos (α := G).ne' hmul.symm

/-- When `a ≠ b` in a finite group `G`, `2 ≤ orderOf (b * a⁻¹)`. -/
theorem two_le_orderOf_diff {G : Type*} [Group G] [Finite G] {a b : G} (hab : a ≠ b) :
    2 ≤ orderOf (b * a⁻¹) := by
  have hpos := orderOf_pos (b * a⁻¹)
  have hne1 : orderOf (b * a⁻¹) ≠ 1 :=
    fun h1 ↦ hab (eq_of_mul_inv_eq_one (orderOf_eq_one_iff.mp h1)).symm
  omega

/-- Product identity `orderOf (b * a⁻¹) * (diffSubgroup a b).index = Fintype.card G`. -/
theorem orderOf_diff_mul_index {G : Type*} [Group G] [Fintype G] (a b : G) :
    orderOf (b * a⁻¹) * (diffSubgroup a b).index = Fintype.card G := by
  rw [mul_comm, diffSubgroup, ← Nat.card_zpowers (b * a⁻¹), Subgroup.index_mul_card,
    Nat.card_eq_fintype_card]

/-- In `G ⧸ diffSubgroup a b` (when normal), `a` and `b` have the same image. -/
theorem quotientMk_b_eq_a {G : Type*} [Group G] (a b : G) [(diffSubgroup a b).Normal] :
    (QuotientGroup.mk b : G ⧸ diffSubgroup a b) = QuotientGroup.mk a := by
  rw [QuotientGroup.eq]
  have h2 := ‹(diffSubgroup a b).Normal›.conj_mem' (b * a⁻¹) (Subgroup.mem_zpowers (b * a⁻¹)) a
  simpa using (diffSubgroup a b).inv_mem
    (by simpa [mul_assoc] using h2 : a⁻¹ * b ∈ diffSubgroup a b)

/-- When `G = ⟨a, b⟩` and `diffSubgroup a b` is normal, `G ⧸ diffSubgroup a b` is generated by
`QuotientGroup.mk a`. -/
theorem zpowers_quotientMk_a_eq_top {G : Type*} [Group G] {a b : G} [(diffSubgroup a b).Normal]
    (hgen : Subgroup.closure {a, b} = ⊤) :
    Subgroup.zpowers (QuotientGroup.mk a : G ⧸ diffSubgroup a b) = ⊤ := by
  rw [Subgroup.eq_top_iff']; intro q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  have hx : x ∈ Subgroup.closure ({a, b} : Set G) := by rw [hgen]; exact Subgroup.mem_top x
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with rfl | h
    · exact Subgroup.mem_zpowers _
    · rw [Set.mem_singleton_iff] at h; rw [h]
      change (QuotientGroup.mk b : G ⧸ diffSubgroup a b) ∈ _
      rw [quotientMk_b_eq_a]; exact Subgroup.mem_zpowers _
  | one => exact Subgroup.one_mem _
  | mul _ _ _ _ hx₁ hy₁ =>
    change QuotientGroup.mk (_ * _) ∈ _; rw [QuotientGroup.mk_mul]; exact Subgroup.mul_mem _ hx₁ hy₁
  | inv _ _ hx₁ =>
    change QuotientGroup.mk (_⁻¹) ∈ _; rw [QuotientGroup.mk_inv]; exact Subgroup.inv_mem _ hx₁

/-- When `G = ⟨a, b⟩` and `diffSubgroup a b` is normal, `QuotientGroup.mk a` has order
`(diffSubgroup a b).index`. -/
theorem orderOf_quotientMk_a {G : Type*} [Group G] {a b : G}
    [(diffSubgroup a b).Normal] (hgen : Subgroup.closure {a, b} = ⊤) :
    orderOf (QuotientGroup.mk a : G ⧸ diffSubgroup a b) = (diffSubgroup a b).index := by
  rw [← Nat.card_zpowers, zpowers_quotientMk_a_eq_top hgen, Subgroup.card_top,
    Subgroup.index_eq_card]

private lemma pow_natCast_val_eq_pow {G : Type*} [Group G] (η : G) (k : ℕ) :
    η ^ ((k : ZMod (orderOf η)).val) = η ^ k := by
  rw [ZMod.val_natCast, pow_mod_orderOf]

lemma existsUnique_zmod_pow_eq {G : Type*} [Group G] [Finite G] (η : G) {x : G}
    (hx : x ∈ Subgroup.zpowers η) : ∃! z : ZMod (orderOf η), η ^ z.val = x := by
  have : NeZero (orderOf η) := ⟨(orderOf_pos η).ne'⟩
  obtain ⟨k, hk⟩ := (mem_zpowers_iff_exists_nat_pow η x).mp hx
  refine ⟨(k : ZMod (orderOf η)), (pow_natCast_val_eq_pow η k).trans hk, fun z hz ↦ ?_⟩
  have hmod := pow_eq_pow_iff_modEq.mp (hz.trans hk.symm)
  rw [Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt z)] at hmod
  exact ZMod.val_injective (orderOf η) (by rw [hmod, ZMod.val_natCast])

lemma conj_diff_mem {G : Type*} [Group G] (a b : G) [(diffSubgroup a b).Normal] :
    a * (b * a⁻¹) * a⁻¹ ∈ diffSubgroup a b :=
  ‹(diffSubgroup a b).Normal›.conj_mem (b * a⁻¹) (Subgroup.mem_zpowers _) a

lemma pow_index_mem_diff {G : Type*} [Group G] [Finite G] (a b : G) [(diffSubgroup a b).Normal] :
    a ^ (diffSubgroup a b).index ∈ diffSubgroup a b := by
  classical
  let _ := Fintype.ofFinite (G ⧸ diffSubgroup a b)
  have hq : (QuotientGroup.mk a : G ⧸ diffSubgroup a b) ^ (diffSubgroup a b).index = 1 := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]; exact pow_card_eq_one
  change QuotientGroup.mk (a ^ (diffSubgroup a b).index) = 1 at hq
  rwa [QuotientGroup.eq_one_iff] at hq

/-- Conjugation residue `r : ZMod (orderOf (b * a⁻¹))` with `a * η * a⁻¹ = η ^ r.val`. -/
noncomputable def coordR {G : Type*} [Group G] [Fintype G] (a b : G)
    [(diffSubgroup a b).Normal] : ZMod (orderOf (b * a⁻¹)) :=
  (existsUnique_zmod_pow_eq (b * a⁻¹) (conj_diff_mem a b)).choose

/-- Power residue `t : ZMod (orderOf (b * a⁻¹))` with `a ^ g = η ^ t.val`. -/
noncomputable def coordT {G : Type*} [Group G] [Fintype G] (a b : G)
    [(diffSubgroup a b).Normal] : ZMod (orderOf (b * a⁻¹)) :=
  (existsUnique_zmod_pow_eq (b * a⁻¹) (pow_index_mem_diff a b)).choose

/-- Definitional characterization of `coordR`. -/
theorem pow_coordR_eq_conj_diff {G : Type*} [Group G] [Fintype G] (a b : G)
    [(diffSubgroup a b).Normal] : (b * a⁻¹) ^ (coordR a b).val = a * (b * a⁻¹) * a⁻¹ :=
  (existsUnique_zmod_pow_eq (b * a⁻¹) (conj_diff_mem a b)).choose_spec.1

/-- Uniqueness characterization of `coordR`. -/
theorem eq_coordR_of_pow_eq {G : Type*} [Group G] [Fintype G] (a b : G)
    [(diffSubgroup a b).Normal] {r : ZMod (orderOf (b * a⁻¹))}
    (hr : (b * a⁻¹) ^ r.val = a * (b * a⁻¹) * a⁻¹) : r = coordR a b :=
  (existsUnique_zmod_pow_eq (b * a⁻¹) (conj_diff_mem a b)).choose_spec.2 r hr

/-- Definitional characterization of `coordT`. -/
theorem pow_coordT_eq_pow_index {G : Type*} [Group G] [Fintype G] (a b : G)
    [(diffSubgroup a b).Normal] : (b * a⁻¹) ^ (coordT a b).val = a ^ (diffSubgroup a b).index :=
  (existsUnique_zmod_pow_eq (b * a⁻¹) (pow_index_mem_diff a b)).choose_spec.1

/-- Uniqueness characterization of `coordT`. -/
theorem eq_coordT_of_pow_eq {G : Type*} [Group G] [Fintype G] (a b : G)
    [(diffSubgroup a b).Normal] {t : ZMod (orderOf (b * a⁻¹))}
    (ht : (b * a⁻¹) ^ t.val = a ^ (diffSubgroup a b).index) : t = coordT a b :=
  (existsUnique_zmod_pow_eq (b * a⁻¹) (pow_index_mem_diff a b)).choose_spec.2 t ht

/-- Product of `ZMod (orderOf η)` powers of `η`. -/
theorem pow_zmod_add {G : Type*} [Group G] [Finite G] (η : G) (x y : ZMod (orderOf η)) :
    η ^ x.val * η ^ y.val = η ^ (x + y).val := by
  have : NeZero (orderOf η) := ⟨(orderOf_pos η).ne'⟩
  rw [← pow_add, ← pow_natCast_val_eq_pow η (x.val + y.val), Nat.cast_add, ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val]

/-- Iterated `ZMod (orderOf η)` power of `η`. -/
theorem pow_zmod_mul {G : Type*} [Group G] [Finite G] (η : G) (x y : ZMod (orderOf η)) :
    (η ^ x.val) ^ y.val = η ^ (x * y).val := by
  have : NeZero (orderOf η) := ⟨(orderOf_pos η).ne'⟩
  rw [← pow_mul, ← pow_natCast_val_eq_pow η (x.val * y.val), Nat.cast_mul, ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val]

/-- Conjugation by `a ^ j` acts on `η ^ z.val` via multiplication by `(coordR a b) ^ j`. -/
theorem pow_a_mul_pow_diff {G : Type*} [Group G] [Fintype G] (a b : G)
    [(diffSubgroup a b).Normal] (j : ℕ) (z : ZMod (orderOf (b * a⁻¹))) :
    a ^ j * (b * a⁻¹) ^ z.val = (b * a⁻¹) ^ ((coordR a b ^ j * z).val) * a ^ j := by
  induction j generalizing z with
  | zero => simp
  | succ j ih =>
    have hstep1 : a * (b * a⁻¹) ^ z.val = (b * a⁻¹) ^ ((coordR a b * z).val) * a := by
      have hc : a * (b * a⁻¹) ^ z.val * a⁻¹ = (b * a⁻¹) ^ ((coordR a b * z).val) := by
        calc a * (b * a⁻¹) ^ z.val * a⁻¹ = (a * (b * a⁻¹) * a⁻¹) ^ z.val := conj_pow.symm
        _ = ((b * a⁻¹) ^ (coordR a b).val) ^ z.val := by rw [pow_coordR_eq_conj_diff]
        _ = (b * a⁻¹) ^ ((coordR a b * z).val) := pow_zmod_mul _ _ _
      rw [← hc, mul_assoc, mul_assoc, inv_mul_cancel, mul_one]
    calc a ^ (j + 1) * (b * a⁻¹) ^ z.val = a ^ j * (a * (b * a⁻¹) ^ z.val) := by
          rw [pow_succ, mul_assoc]
      _ = (a ^ j * (b * a⁻¹) ^ ((coordR a b * z).val)) * a := by rw [hstep1, ← mul_assoc]
      _ = (b * a⁻¹) ^ ((coordR a b ^ (j + 1) * z).val) * a ^ (j + 1) := by
          rw [ih, mul_assoc, ← pow_succ, show coordR a b ^ j * (coordR a b * z) =
            coordR a b ^ (j + 1) * z by ring]

/-- Coordinate relation `r ^ g = 1` in `ZMod q`. -/
theorem pow_coordR_index_eq_one {G : Type*} [Group G] [Fintype G] (a b : G)
    [(diffSubgroup a b).Normal] : coordR a b ^ (diffSubgroup a b).index = 1 := by
  set η := b * a⁻¹; set q := orderOf η; set g := (diffSubgroup a b).index
  have h1 : η ^ ((coordR a b ^ g).val) * a ^ g = a ^ g * η := by
    simpa [ZMod.val_one_eq_one_mod, pow_natCast_val_eq_pow] using (pow_a_mul_pow_diff a b g 1).symm
  have hcomm : a ^ g * η = η * a ^ g := by
    dsimp only [g, η]
    rw [← pow_coordT_eq_pow_index a b, ← pow_succ, ← pow_succ']
  have hpow : η ^ ((coordR a b ^ g).val) = η ^ (1 : ZMod q).val := by
    rw [← Nat.cast_one (R := ZMod q), pow_natCast_val_eq_pow, pow_one]
    exact mul_right_cancel (h1.trans hcomm)
  have hmod := pow_eq_pow_iff_modEq.mp hpow
  rw [Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)] at hmod
  exact ZMod.val_injective q hmod

/-- Coordinate relation `(r - 1) * t = 0` in `ZMod q`. -/
theorem coordR_sub_one_mul_coordT {G : Type*} [Group G] [Fintype G] (a b : G)
    [(diffSubgroup a b).Normal] : (coordR a b - 1) * coordT a b = 0 := by
  set η := b * a⁻¹; set q := orderOf η
  have hconj : a * η ^ (coordT a b).val * a⁻¹ = η ^ ((coordR a b * coordT a b).val) := by
    have h := pow_a_mul_pow_diff a b 1 (coordT a b)
    rw [pow_one, pow_one] at h; rw [h, mul_assoc, mul_inv_cancel, mul_one]
  have hfix : a * η ^ (coordT a b).val * a⁻¹ = η ^ (coordT a b).val := by
    rw [pow_coordT_eq_pow_index a b, ← pow_succ', pow_succ, mul_assoc, mul_inv_cancel, mul_one]
  have hmod := pow_eq_pow_iff_modEq.mp (hconj.symm.trans hfix)
  rw [Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)] at hmod
  have hrt : coordR a b * coordT a b = coordT a b := ZMod.val_injective q hmod
  calc (coordR a b - 1) * coordT a b = coordR a b * coordT a b - coordT a b := by ring
  _ = 0 := sub_eq_zero.mpr hrt

/-- The canonical coordinate bijection `ZMod q × Fin g ≃ G` given by
`(z, j) ↦ η ^ z.val * a ^ j.val`. -/
noncomputable def coordEquiv {G : Type*} [Group G] [Fintype G] (a b : G)
    [(diffSubgroup a b).Normal] (hgen : Subgroup.closure {a, b} = ⊤) :
    ZMod (orderOf (b * a⁻¹)) × Fin (diffSubgroup a b).index ≃ G := by
  let f : ZMod (orderOf (b * a⁻¹)) × Fin (diffSubgroup a b).index → G :=
    fun p ↦ (b * a⁻¹) ^ p.1.val * a ^ p.2.val
  have hinj : Function.Injective f := by
    rintro ⟨z₁, j₁⟩ ⟨z₂, j₂⟩ hEq
    have hq : (QuotientGroup.mk a : G ⧸ diffSubgroup a b) ^ j₁.val =
        (QuotientGroup.mk a : G ⧸ diffSubgroup a b) ^ j₂.val := by
      have hmk := congrArg (QuotientGroup.mk : G → G ⧸ diffSubgroup a b) hEq
      have hη : ∀ z : ZMod (orderOf (b * a⁻¹)),
          (QuotientGroup.mk ((b * a⁻¹) ^ z.val) : G ⧸ diffSubgroup a b) = 1 := fun z ↦ by
        rw [QuotientGroup.eq_one_iff]; exact Subgroup.npow_mem_zpowers (b * a⁻¹) z.val
      simpa [f, QuotientGroup.mk_mul, QuotientGroup.mk_pow, hη] using hmk
    have hj_mod := pow_eq_pow_iff_modEq.mp hq
    rw [orderOf_quotientMk_a hgen, Nat.ModEq, Nat.mod_eq_of_lt j₁.isLt,
      Nat.mod_eq_of_lt j₂.isLt] at hj_mod
    have hj : j₁ = j₂ := Fin.ext hj_mod; subst hj
    have hz_mod := pow_eq_pow_iff_modEq.mp (mul_right_cancel hEq)
    rw [Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt z₁), Nat.mod_eq_of_lt (ZMod.val_lt z₂)] at hz_mod
    exact Prod.ext (ZMod.val_injective _ hz_mod) rfl
  have hcard : Fintype.card (ZMod (orderOf (b * a⁻¹)) × Fin (diffSubgroup a b).index) =
      Fintype.card G := by
    rw [Fintype.card_prod, ZMod.card, Fintype.card_fin, orderOf_diff_mul_index]
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩)

/-- Evaluation formula for `coordEquiv`. -/
theorem coordEquiv_apply {G : Type*} [Group G] [Fintype G] (a b : G) [(diffSubgroup a b).Normal]
    (hgen : Subgroup.closure {a, b} = ⊤)
    (z : ZMod (orderOf (b * a⁻¹))) (j : Fin (diffSubgroup a b).index) :
    coordEquiv a b hgen (z, j) = (b * a⁻¹) ^ z.val * a ^ j.val := rfl

/-- Coset membership in `diffSubgroup a b` corresponds to `j.val = 0`. -/
theorem coordEquiv_mem_diffSubgroup_iff {G : Type*} [Group G] [Fintype G] (a b : G)
    [(diffSubgroup a b).Normal] (hgen : Subgroup.closure {a, b} = ⊤)
    (z : ZMod (orderOf (b * a⁻¹))) (j : Fin (diffSubgroup a b).index) :
    coordEquiv a b hgen (z, j) ∈ diffSubgroup a b ↔ j.val = 0 := by
  rw [coordEquiv_apply, (diffSubgroup a b).mul_mem_cancel_left (Subgroup.npow_mem_zpowers _ _),
    ← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
  refine ⟨fun h ↦ ?_, fun hj ↦ by rw [hj, pow_zero]⟩
  have hdvd := orderOf_dvd_of_pow_eq_one h
  rw [orderOf_quotientMk_a hgen] at hdvd
  exact Nat.eq_zero_of_dvd_of_lt hdvd j.isLt

/-- Coset membership in `a ^ k • diffSubgroup a b` (`k < g`) corresponds to `j.val = k`. -/
theorem coordEquiv_mem_pow_smul_iff {G : Type*} [Group G] [Fintype G] (a b : G)
    [(diffSubgroup a b).Normal] (hgen : Subgroup.closure {a, b} = ⊤)
    {k : ℕ} (hk : k < (diffSubgroup a b).index)
    (z : ZMod (orderOf (b * a⁻¹))) (j : Fin (diffSubgroup a b).index) :
    coordEquiv a b hgen (z, j) ∈ a ^ k • (diffSubgroup a b : Set G) ↔ j.val = k := by
  rw [mem_leftCoset_iff, SetLike.mem_coe, ← QuotientGroup.eq_one_iff]
  have hmk_η : (QuotientGroup.mk ((b * a⁻¹) ^ z.val) : G ⧸ diffSubgroup a b) = 1 := by
    rw [QuotientGroup.eq_one_iff]; exact Subgroup.npow_mem_zpowers _ _
  rw [coordEquiv_apply]
  change QuotientGroup.mk ((a ^ k)⁻¹ * ((b * a⁻¹) ^ z.val * a ^ j.val)) = 1 ↔ j.val = k
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hmk_η, one_mul,
    inv_mul_eq_one, QuotientGroup.mk_pow, QuotientGroup.mk_pow, eq_comm]
  refine ⟨fun h ↦ ?_, fun hj ↦ by rw [hj]⟩
  have hmod := pow_eq_pow_iff_modEq.mp h
  rw [orderOf_quotientMk_a hgen, Nat.ModEq, Nat.mod_eq_of_lt j.isLt, Nat.mod_eq_of_lt hk] at hmod
  exact hmod

/-- Right multiplication by `a` in normal-difference-subgroup coordinates. -/
theorem coordEquiv_mul_a {G : Type*} [Group G] [Fintype G] (a b : G) [(diffSubgroup a b).Normal]
    (hgen : Subgroup.closure {a, b} = ⊤)
    (z : ZMod (orderOf (b * a⁻¹))) (j : Fin (diffSubgroup a b).index) :
    coordEquiv a b hgen (z, j) * a =
      coordEquiv a b hgen
        (z + (if j.val = (diffSubgroup a b).index - 1 then coordT a b else 0),
          ⟨(j.val + 1) % (diffSubgroup a b).index,
            Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne _))⟩) := by
  rw [coordEquiv_apply, coordEquiv_apply, mul_assoc, ← pow_succ]
  split_ifs with hlast
  · have hj1 : j.val + 1 = (diffSubgroup a b).index := by have := j.isLt; omega
    have hfin :
        (⟨(j.val + 1) % (diffSubgroup a b).index,
          Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne _))⟩ : Fin (diffSubgroup a b).index) =
        ⟨0, Nat.pos_of_ne_zero (NeZero.ne _)⟩ := Fin.ext (by simp [hj1])
    rw [hfin, Fin.val_mk, pow_zero, mul_one, hj1, ← pow_coordT_eq_pow_index a b, pow_zmod_add]
  · have hj1 : j.val + 1 < (diffSubgroup a b).index := by have := j.isLt; omega
    rw [add_zero]; dsimp only; rw [Nat.mod_eq_of_lt hj1]

/-- Right multiplication by `b` in normal-difference-subgroup coordinates. -/
theorem coordEquiv_mul_b {G : Type*} [Group G] [Fintype G] (a b : G) [(diffSubgroup a b).Normal]
    (hgen : Subgroup.closure {a, b} = ⊤)
    (z : ZMod (orderOf (b * a⁻¹))) (j : Fin (diffSubgroup a b).index) :
    coordEquiv a b hgen (z, j) * b =
      coordEquiv a b hgen
        (z + (if j.val = (diffSubgroup a b).index - 1 then coordT a b else 0) +
            coordR a b ^ j.val,
          ⟨(j.val + 1) % (diffSubgroup a b).index,
            Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne _))⟩) := by
  have h1 : coordEquiv a b hgen (z, j) * b = coordEquiv a b hgen (z, j) * ((b * a⁻¹) * a) := by
    rw [inv_mul_cancel_right]
  calc coordEquiv a b hgen (z, j) * b
      = ((b * a⁻¹) ^ z.val * (a ^ j.val * (b * a⁻¹))) * a := by
          rw [h1, coordEquiv_apply]; simp only [mul_assoc]
    _ = ((b * a⁻¹) ^ z.val * ((b * a⁻¹) ^ ((coordR a b ^ j.val * 1).val) * a ^ j.val)) * a := by
        simpa [ZMod.val_one_eq_one_mod, pow_natCast_val_eq_pow] using
          congrArg (fun x ↦ (b * a⁻¹) ^ z.val * x * a) (pow_a_mul_pow_diff a b j.val 1)
    _ = coordEquiv a b hgen (z + coordR a b ^ j.val, j) * a := by
        rw [coordEquiv_apply, mul_one, ← mul_assoc, pow_zmod_add]
    _ = _ := by rw [coordEquiv_mul_a]; congr 2; ring

end NormalDifferenceCoordinates

end Papers.arxiv_2610_03763
