module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hirotaka Yoneda, Masataka Yoneda, "Online
   Coloring for Graphs of Large Odd Girth", arXiv:2604.27690, https://arxiv.org/abs/2604.27690.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_27690.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The `(r*, d*)`-Subroutine and Generalized Parts A and C

This module formalizes the `(r*, d*)`-subroutine (Definition 5, `main.tex:280-289`) and proves the
generalized Part A and Part C lemmas of H. Yoneda and M. Yoneda,
*Online Coloring for Graphs of Large Odd Girth* (`arXiv:2604.27690`, Sections 4.2–4.3 and 5.1):

* Definition 5 (`main.tex:280-289`): `SubroutineEvent`, `ValidSubroutineInput`, `SubroutineAlg`.
* Lemma `lem:general-c` (`main.tex:517-523`): for graphs with odd girth at least `d* + 5`, the
  `(r*, d*)`-subroutine can be solved deterministically using at most `r*` colors.
* Lemma `lem:general-a` (`main.tex:501-507`, Algorithm `alg:reduction`): for any integer `c ≥ 1`,
  online coloring on `n` vertices reduces deterministically to the `(n / c, 2)`-subroutine using
  at most `c` extra colors.

## Main definitions

* `SubroutineEvent`, `revealed`, `basesOf`, `queriedOf`, `ValidSubroutineInput`.
* `SubroutineAlg`, `SubroutineAlg.ValidOn`, `SubroutineAlg.usedColorSet`, `SubroutineAlg.numColors`.
* `subroutineDirectAlg`: the direct solver of Lemma `lem:general-c`.
* `partAReduceAlg`: the online coloring reduction algorithm of Lemma `lem:general-a` /
  Algorithm `alg:reduction`.

## Main results

* `lem_general_c`: Lemma `lem:general-c`.
* `partAReduceAlg_spec`, `lem_general_a`: Lemma `lem:general-a`.
-/

public section

namespace Papers.arxiv_2604_27690

open SimpleGraph

/-! ### 1. Definition of the `(r*, d*)`-Subroutine (Definition 5) -/

/-- Events occurring in an execution of the `(r*, d*)`-subroutine (Definition 5,
`main.tex:280-289`): adding a new base `X ⊆ V`, or issuing a coloring query for vertex `v` in
group `groupIdx`. -/
inductive SubroutineEvent (V : Type*) where
  /-- Add a new base `base ⊆ V` with empty corresponding group. -/
  | baseAdd (base : Finset V)
  /-- Issue a coloring query for vertex `v` in group `groupIdx`. -/
  | query (v : V) (groupIdx : ℕ)

/-- Set of all vertices revealed so far in a sequence of subroutine events. -/
noncomputable def revealed {V : Type*} : List (SubroutineEvent V) → Finset V
  | [] => ∅
  | .baseAdd X :: rest => by classical exact X ∪ revealed rest
  | .query v _ :: rest => by classical exact insert v (revealed rest)

@[simp]
theorem revealed_nil {V : Type*} : revealed ([] : List (SubroutineEvent V)) = ∅ := by
  simp [revealed]

@[simp]
theorem revealed_cons_baseAdd {V : Type*} (X : Finset V) (rest : List (SubroutineEvent V)) :
    revealed (.baseAdd X :: rest) = by classical exact X ∪ revealed rest := by
  simp [revealed]

@[simp]
theorem revealed_cons_query {V : Type*} (v : V) (idx : ℕ) (rest : List (SubroutineEvent V)) :
    revealed (.query v idx :: rest) = by classical exact insert v (revealed rest) := by
  simp [revealed]

/-- Membership in `revealed` of a `baseAdd` cons. -/
theorem mem_revealed_cons_baseAdd {V : Type*} {X : Finset V} {rest : List (SubroutineEvent V)}
    {x : V} : x ∈ revealed (.baseAdd X :: rest) ↔ x ∈ X ∨ x ∈ revealed rest := by
  classical
  simp [revealed]

/-- Membership in `revealed` of a `query` cons. -/
theorem mem_revealed_cons_query {V : Type*} {v : V} {idx : ℕ} {rest : List (SubroutineEvent V)}
    {x : V} : x ∈ revealed (.query v idx :: rest) ↔ x = v ∨ x ∈ revealed rest := by
  classical
  simp [revealed]

/-- Membership in `revealed` of an appended event list. -/
theorem mem_revealed_append {V : Type*} {es₁ es₂ : List (SubroutineEvent V)} {x : V} :
    x ∈ revealed (es₁ ++ es₂) ↔ x ∈ revealed es₁ ∨ x ∈ revealed es₂ := by
  classical
  induction es₁ with
  | nil => simp [revealed]
  | cons e rest ih =>
    cases e with
    | baseAdd X =>
      simp only [List.cons_append, mem_revealed_cons_baseAdd, ih, or_assoc]
    | query v idx =>
      simp only [List.cons_append, mem_revealed_cons_query, ih, or_assoc]

/-- List of bases added by `es`, in chronological order. -/
def basesOf {V : Type*} : List (SubroutineEvent V) → List (Finset V)
  | [] => []
  | .baseAdd X :: rest => X :: basesOf rest
  | .query _ _ :: rest => basesOf rest

@[simp]
theorem basesOf_nil {V : Type*} : basesOf ([] : List (SubroutineEvent V)) = [] := by
  simp [basesOf]

@[simp]
theorem basesOf_cons_baseAdd {V : Type*} (X : Finset V) (rest : List (SubroutineEvent V)) :
    basesOf (.baseAdd X :: rest) = X :: basesOf rest := by
  simp [basesOf]

@[simp]
theorem basesOf_cons_query {V : Type*} (v : V) (idx : ℕ) (rest : List (SubroutineEvent V)) :
    basesOf (.query v idx :: rest) = basesOf rest := by
  simp [basesOf]

@[simp]
theorem basesOf_append {V : Type*} (es₁ es₂ : List (SubroutineEvent V)) :
    basesOf (es₁ ++ es₂) = basesOf es₁ ++ basesOf es₂ := by
  induction es₁ with
  | nil => simp [basesOf]
  | cons e rest ih =>
    cases e <;> simp [ih]

/-- List of vertices queried by `es`, in chronological order. -/
def queriedOf {V : Type*} : List (SubroutineEvent V) → List V
  | [] => []
  | .baseAdd _ :: rest => queriedOf rest
  | .query v _ :: rest => v :: queriedOf rest

@[simp]
theorem queriedOf_nil {V : Type*} : queriedOf ([] : List (SubroutineEvent V)) = [] := by
  simp [queriedOf]

@[simp]
theorem queriedOf_cons_baseAdd {V : Type*} (X : Finset V) (rest : List (SubroutineEvent V)) :
    queriedOf (.baseAdd X :: rest) = queriedOf rest := by
  simp [queriedOf]

@[simp]
theorem queriedOf_cons_query {V : Type*} (v : V) (idx : ℕ) (rest : List (SubroutineEvent V)) :
    queriedOf (.query v idx :: rest) = v :: queriedOf rest := by
  simp [queriedOf]

@[simp]
theorem queriedOf_append {V : Type*} (es₁ es₂ : List (SubroutineEvent V)) :
    queriedOf (es₁ ++ es₂) = queriedOf es₁ ++ queriedOf es₂ := by
  induction es₁ with
  | nil => simp [queriedOf]
  | cons e rest ih =>
    cases e <;> simp [ih]

/-- Every base in `basesOf (es.take k)` appears at the same index in `basesOf es`. -/
theorem basesOf_take_prefix {V : Type*} (es : List (SubroutineEvent V)) (k : ℕ) :
    basesOf (es.take k) <+: basesOf es := by
  have h : es = es.take k ++ es.drop k := (List.take_append_drop k es).symm
  conv_rhs => rw [h, basesOf_append]
  exact List.prefix_append _ _

/-- Every vertex in a base of `es` belongs to `revealed es`. -/
theorem mem_revealed_of_mem_base {V : Type*} {es : List (SubroutineEvent V)} {X : Finset V}
    (hX : X ∈ basesOf es) {x : V} (hx : x ∈ X) : x ∈ revealed es := by
  classical
  induction es with
  | nil => simp at hX
  | cons e rest ih =>
    cases e with
    | baseAdd B =>
      simp only [basesOf_cons_baseAdd, List.mem_cons] at hX
      simp only [revealed_cons_baseAdd, Finset.mem_union]
      rcases hX with rfl | hrest
      · exact Or.inl hx
      · exact Or.inr (ih hrest)
    | query v idx =>
      simp only [basesOf_cons_query] at hX
      simp only [revealed_cons_query, Finset.mem_insert]
      exact Or.inr (ih hX)

/-- Every queried vertex in `es` belongs to `revealed es`. -/
theorem mem_revealed_of_mem_queried {V : Type*} {es : List (SubroutineEvent V)} {v : V}
    (hv : v ∈ queriedOf es) : v ∈ revealed es := by
  classical
  induction es with
  | nil => simp at hv
  | cons e rest ih =>
    cases e with
    | baseAdd B =>
      simp only [queriedOf_cons_baseAdd] at hv
      simp only [revealed_cons_baseAdd, Finset.mem_union]
      exact Or.inr (ih hv)
    | query u idx =>
      simp only [queriedOf_cons_query, List.mem_cons] at hv
      simp only [revealed_cons_query, Finset.mem_insert]
      rcases hv with rfl | hrest
      · exact Or.inl rfl
      · exact Or.inr (ih hrest)

/-- Every vertex appearing in a `.query` entry of `es` belongs to `queriedOf es`. -/
theorem mem_queriedOf_of_getElem {V : Type*} {es : List (SubroutineEvent V)} {k : ℕ}
    (hk : k < es.length) {v : V} {idx : ℕ} (heq : es[k] = .query v idx) :
    v ∈ queriedOf es := by
  induction es generalizing k with
  | nil => simp at hk
  | cons e rest ih =>
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero] at heq
      rw [heq]; simp
    | succ k' =>
      simp only [List.getElem_cons_succ] at heq
      cases e <;> simp [ih (Nat.lt_of_succ_lt_succ hk) heq]

/-- Definition 5 (`main.tex:280-289`): validity of an event sequence `es` for the
`(r*, d*)`-subroutine on host graph `G`. -/
structure ValidSubroutineInput {V : Type*} (G : SimpleGraph V) (rStar : ℝ) (dStar : ℕ)
    (es : List (SubroutineEvent V)) : Prop where
  /-- At most `rStar` bases are added in total. -/
  baseCount_le : ((basesOf es).length : ℝ) ≤ rStar
  /-- Every added base has even-diameter at most `dStar` in `G`. -/
  base_evenDiam : ∀ X ∈ basesOf es, evenDiam G (X : Set V) ≤ (dStar : ℕ∞)
  /-- Each queried vertex is queried at most once (so groups `Y_i` are disjoint). -/
  queried_nodup : (queriedOf es).Nodup
  /-- Every query `(v, idx)` at step `k` refers to an already-added base `X_idx` containing a
  neighbor of `v` in `G`. -/
  query_adj : ∀ (k : ℕ) (hk : k < es.length) (v : V) (idx : ℕ),
    es[k] = .query v idx →
    ∃ hidx : idx < (basesOf (es.take k)).length,
      ∃ x ∈ (basesOf (es.take k))[idx], G.Adj v x

/-- A deterministic, causally online algorithm for the `(r*, d*)`-subroutine. -/
@[ext]
structure SubroutineAlg (V : Type*) where
  /-- Color assigned to vertex `v` in group `groupIdx` given the preceding events `past` and
  host graph `G`. -/
  color : List (SubroutineEvent V) → V → ℕ → SimpleGraph V → ℕ
  /-- Strict online causality: the assigned color depends only on edges of `G` between vertices
  already revealed in `past` together with `v`. -/
  causal : ∀ (past : List (SubroutineEvent V)) (v : V) (groupIdx : ℕ)
    (G₁ G₂ : SimpleGraph V),
    (∀ x, (x = v ∨ x ∈ revealed past) → ∀ y, (y = v ∨ y ∈ revealed past) →
      (G₁.Adj x y ↔ G₂.Adj x y)) →
    color past v groupIdx G₁ = color past v groupIdx G₂

namespace SubroutineAlg

/-- Properness of the coloring produced by `A` on the queried vertices of `es` in `G`. -/
def ValidOn {V : Type*} (A : SubroutineAlg V) (G : SimpleGraph V)
    (es : List (SubroutineEvent V)) : Prop :=
  ∀ (k₁ : ℕ) (hk₁ : k₁ < es.length) (k₂ : ℕ) (hk₂ : k₂ < es.length)
    (v₁ v₂ : V) (i₁ i₂ : ℕ),
    es[k₁] = .query v₁ i₁ → es[k₂] = .query v₂ i₂ → G.Adj v₁ v₂ →
    A.color (es.take k₁) v₁ i₁ G ≠ A.color (es.take k₂) v₂ i₂ G

/-- Characterization of `SubroutineAlg.ValidOn`. -/
theorem validOn_iff {V : Type*} (A : SubroutineAlg V) (G : SimpleGraph V)
    (es : List (SubroutineEvent V)) :
    A.ValidOn G es ↔
      ∀ (k₁ : ℕ) (hk₁ : k₁ < es.length) (k₂ : ℕ) (hk₂ : k₂ < es.length)
        (v₁ v₂ : V) (i₁ i₂ : ℕ),
        es[k₁] = .query v₁ i₁ → es[k₂] = .query v₂ i₂ → G.Adj v₁ v₂ →
        A.color (es.take k₁) v₁ i₁ G ≠ A.color (es.take k₂) v₂ i₂ G :=
  Iff.rfl

/-- Set of distinct colors assigned by `A` across all coloring queries in `es`. -/
noncomputable def usedColorSet {V : Type*} (A : SubroutineAlg V) (G : SimpleGraph V)
    (es : List (SubroutineEvent V)) : Finset ℕ := by
  classical
  exact (Finset.univ : Finset (Fin es.length)).biUnion fun k ↦
    match es[k.1] with
    | .baseAdd _ => ∅
    | .query v idx => {A.color (es.take k.1) v idx G}

/-- Membership characterization for `SubroutineAlg.usedColorSet`. -/
theorem mem_usedColorSet {V : Type*} {A : SubroutineAlg V} {G : SimpleGraph V}
    {es : List (SubroutineEvent V)} {c : ℕ} :
    c ∈ A.usedColorSet G es ↔
      ∃ (k : ℕ) (hk : k < es.length) (v : V) (idx : ℕ),
        es[k] = .query v idx ∧ A.color (es.take k) v idx G = c := by
  classical
  simp only [usedColorSet, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hk⟩
    cases he : es[k.1] with
    | baseAdd _ => simp [he] at hk
    | query v idx =>
      simp only [he, Finset.mem_singleton] at hk
      exact ⟨k.1, k.2, v, idx, he, hk.symm⟩
  · rintro ⟨k, hk, v, idx, he, rfl⟩
    refine ⟨⟨k, hk⟩, ?_⟩
    simp [he]

/-- Number of distinct colors used by `A` on event sequence `es`. -/
noncomputable def numColors {V : Type*} (A : SubroutineAlg V) (G : SimpleGraph V)
    (es : List (SubroutineEvent V)) : ℕ :=
  (A.usedColorSet G es).card

/-- Formula for `SubroutineAlg.numColors`. -/
theorem numColors_eq {V : Type*} (A : SubroutineAlg V) (G : SimpleGraph V)
    (es : List (SubroutineEvent V)) :
    A.numColors G es = (A.usedColorSet G es).card := by
  simp [numColors]

end SubroutineAlg

/-! ### 2. Generalized Part C (Lemma `lem:general-c`) -/

/-- The direct solver for the `(r*, d*)`-subroutine: color every query `(v, idx)` with `idx`. -/
def subroutineDirectAlg (V : Type*) : SubroutineAlg V where
  color := fun _ _ idx _ ↦ idx
  causal := fun _ _ _ _ _ _ ↦ rfl

@[simp]
theorem subroutineDirectAlg_color {V : Type*} (past : List (SubroutineEvent V))
    (v : V) (idx : ℕ) (G : SimpleGraph V) :
    (subroutineDirectAlg V).color past v idx G = idx := by
  simp [subroutineDirectAlg]

/-- Lemma `lem:general-c` (`main.tex:517-523`): for graphs with odd girth at least `d* + 5`,
`subroutineDirectAlg` solves the `(r*, d*)`-subroutine deterministically using at most `r*`
colors. -/
theorem lem_general_c {V : Type*} {G : SimpleGraph V} {rStar : ℝ} {dStar : ℕ}
    (hg : ((dStar + 5 : ℕ) : ℕ∞) ≤ G.eoddGirth)
    {es : List (SubroutineEvent V)} (hvalid : ValidSubroutineInput G rStar dStar es) :
    (subroutineDirectAlg V).ValidOn G es ∧
      ((subroutineDirectAlg V).numColors G es : ℝ) ≤ rStar := by
  constructor
  · rw [SubroutineAlg.validOn_iff]
    intro k₁ hk₁ k₂ hk₂ v₁ v₂ i₁ i₂ he₁ he₂ hadj heq
    simp only [subroutineDirectAlg_color] at heq
    subst heq
    obtain ⟨hi₁, x₁, hx₁, hadj₁⟩ := hvalid.query_adj k₁ hk₁ v₁ i₁ he₁
    obtain ⟨hi₂, x₂, hx₂, hadj₂⟩ := hvalid.query_adj k₂ hk₂ v₂ i₁ he₂
    have hpref₁ := basesOf_take_prefix es k₁
    have hpref₂ := basesOf_take_prefix es k₂
    have hlt_es : i₁ < (basesOf es).length := lt_of_lt_of_le hi₁ hpref₁.length_le
    have hget₁ : (basesOf (es.take k₁))[i₁] = (basesOf es)[i₁] :=
      List.IsPrefix.getElem hpref₁ hi₁
    have hget₂ : (basesOf (es.take k₂))[i₁] = (basesOf es)[i₁] :=
      List.IsPrefix.getElem hpref₂ hi₂
    have hx₁' : x₁ ∈ ((basesOf es)[i₁] : Set V) := by
      rw [← hget₁]; exact Finset.mem_coe.mpr hx₁
    have hx₂' : x₂ ∈ ((basesOf es)[i₁] : Set V) := by
      rw [← hget₂]; exact Finset.mem_coe.mpr hx₂
    have hdiam : evenDiam G ((basesOf es)[i₁] : Set V) ≤ (dStar : ℕ∞) :=
      hvalid.base_evenDiam _ (List.getElem_mem hlt_es)
    exact not_adj_of_evenDiam_le hdiam hg hx₁' hx₂' hadj₁ hadj₂ hadj
  · have hsub : (subroutineDirectAlg V).usedColorSet G es ⊆ Finset.range (basesOf es).length := by
      intro c hc
      obtain ⟨k, hk, v, idx, he, hcol⟩ := SubroutineAlg.mem_usedColorSet.mp hc
      simp only [subroutineDirectAlg_color] at hcol
      subst hcol
      obtain ⟨hidx, _⟩ := hvalid.query_adj k hk v idx he
      exact Finset.mem_range.mpr (lt_of_lt_of_le hidx (basesOf_take_prefix es k).length_le)
    have hcard : (subroutineDirectAlg V).numColors G es ≤ (basesOf es).length := by
      simpa [SubroutineAlg.numColors] using Finset.card_le_card hsub
    exact (Nat.cast_le.mpr hcard).trans hvalid.baseCount_le

/-! ### 3. Generalized Part A (Lemma `lem:general-a` / Algorithm `alg:reduction`) -/

/-- State of the Part A reduction (Algorithm `alg:reduction`, `main.tex:327-344`). -/
@[ext]
structure PartAState (n : ℕ) where
  /-- First-Fit color (`< c`) assigned to vertices handled in Step 1, or `none` if sent to `S₀`. -/
  ffCol : ℕ → Option ℕ
  /-- Sequence of subroutine events emitted to `S₀` so far. -/
  subEvents : List (SubroutineEvent (Fin n))

/-- Initial state of the Part A reduction. -/
def partAInit (n : ℕ) : PartAState n :=
  ⟨fun _ ↦ none, []⟩

/-- Single online step of the Part A reduction (Algorithm `alg:reduction`, `main.tex:333-342`). -/
noncomputable def partAStep (n c : ℕ) (S₀ : SubroutineAlg (Fin n)) (t : ℕ) (st : PartAState n)
    (H : SimpleGraph (Fin (t + 1))) : PartAState n × ℕ := by
  classical
  if ht : t < n then
    let v : Fin n := ⟨t, ht⟩
    let Hpad : SimpleGraph (Fin n) := isolatedPad (Nat.succ_le_of_lt ht) H
    let nbrs : Finset (Fin n) :=
      (Finset.univ.filter fun j : Fin t ↦ H.Adj j.castSucc (Fin.last t)).image
        (fun j : Fin t ↦ ⟨j.1, lt_trans j.2 ht⟩)
    let ffNbrCols : Finset ℕ := nbrs.biUnion fun u ↦
      match st.ffCol u.1 with
      | some col => {col}
      | none => ∅
    let cFF := mex ffNbrCols
    if cFF < c then
      exact (⟨Function.update st.ffCol t (some cFF), st.subEvents⟩, cFF)
    else
      match (basesOf st.subEvents).findIdx? (fun X ↦ decide (X ∩ nbrs).Nonempty) with
      | some idx =>
        let col := S₀.color st.subEvents v idx Hpad
        exact (⟨st.ffCol, st.subEvents ++ [.query v idx]⟩, c + col)
      | none =>
        let idx := (basesOf st.subEvents).length
        let ev' := st.subEvents ++ [.baseAdd nbrs]
        let col := S₀.color ev' v idx Hpad
        exact (⟨st.ffCol, ev' ++ [.query v idx]⟩, c + col)
  else
    exact (st, 0)

/-- Run `partAStep` across prefixes `0, …, t` of `H`. -/
noncomputable def partARunPrefix (n c : ℕ) (S₀ : SubroutineAlg (Fin n)) :
    ∀ t : ℕ, SimpleGraph (Fin (t + 1)) → PartAState n × ℕ
  | 0, H => partAStep n c S₀ 0 (partAInit n) H
  | t + 1, H =>
    let prev := partARunPrefix n c S₀ t (H.comap (Fin.castLEEmb (Nat.le_succ (t + 1))))
    partAStep n c S₀ (t + 1) prev.1 H

/-- The deterministic online coloring algorithm reducing to a subroutine algorithm `S₀` with
`c` First-Fit colors (Lemma `lem:general-a`, Algorithm `alg:reduction`). -/
noncomputable def partAReduceAlg (n c : ℕ) (S₀ : SubroutineAlg (Fin n)) : OnlineColoringAlg :=
  ⟨fun t H ↦ (partARunPrefix n c S₀ t H).2⟩

/-- State of `partAReduceAlg` after processing the first `k` vertices of `G`. -/
noncomputable def partAStateAt (n c : ℕ) (S₀ : SubroutineAlg (Fin n)) (G : SimpleGraph (Fin n)) :
    ∀ k : ℕ, k ≤ n → PartAState n
  | 0, _ => partAInit n
  | k + 1, hk =>
    (partAStep n c S₀ k (partAStateAt n c S₀ G k (Nat.le_of_succ_le hk)) (prefixGraph G k hk)).1

private theorem partARunPrefix_eq (n c : ℕ) (S₀ : SubroutineAlg (Fin n))
    (G : SimpleGraph (Fin n)) :
    ∀ (t : ℕ) (ht : t < n),
      partARunPrefix n c S₀ t (prefixGraph G t ht) =
        partAStep n c S₀ t (partAStateAt n c S₀ G t (le_of_lt ht)) (prefixGraph G t ht)
  | 0, _ => rfl
  | t + 1, ht => by
    have ih := partARunPrefix_eq n c S₀ G t (Nat.lt_of_succ_lt ht)
    simp only [partARunPrefix, prefixGraph_comap_castLE, ih]
    rfl

private theorem partAReduceAlg_run_eq (n c : ℕ) (S₀ : SubroutineAlg (Fin n))
    (G : SimpleGraph (Fin n)) (i : Fin n) :
    (partAReduceAlg n c S₀).run G i =
      (partAStep n c S₀ i.1 (partAStateAt n c S₀ G i.1 (le_of_lt i.2))
        (prefixGraph G i.1 i.2)).2 := by
  rw [OnlineColoringAlg.run_apply]
  exact congrArg Prod.snd (partARunPrefix_eq n c S₀ G i.1 i.2)

private noncomputable def finsetListUnionV {V : Type*} (L : List (Finset V)) : Finset V := by
  classical
  exact L.foldr (· ∪ ·) ∅

private theorem mem_finsetListUnionV {V : Type*} {L : List (Finset V)} {x : V} :
    x ∈ finsetListUnionV L ↔ ∃ X ∈ L, x ∈ X := by
  classical
  induction L with
  | nil => simp [finsetListUnionV]
  | cons Z zs ih =>
    simp only [finsetListUnionV, List.foldr_cons, Finset.mem_union]
    rw [show zs.foldr (· ∪ ·) ∅ = finsetListUnionV zs from rfl, ih]
    constructor
    · rintro (hxZ | ⟨Y, hY, hxY⟩)
      · exact ⟨Z, List.mem_cons_self, hxZ⟩
      · exact ⟨Y, List.mem_cons_of_mem Z hY, hxY⟩
    · rintro ⟨Y, hY, hxY⟩
      rcases List.mem_cons.mp hY with rfl | hY'
      · exact Or.inl hxY
      · exact Or.inr ⟨Y, hY', hxY⟩

private theorem length_mul_le_card_finsetListUnionV {V : Type*} {s : ℕ} {L : List (Finset V)}
    (hpw : L.Pairwise Disjoint) (hsz : ∀ X ∈ L, s ≤ X.card) :
    L.length * s ≤ (finsetListUnionV L).card := by
  classical
  induction L with
  | nil => simp [finsetListUnionV]
  | cons X rest ih =>
    simp only [List.pairwise_cons] at hpw
    have hdisj : Disjoint X (finsetListUnionV rest) := by
      rw [Finset.disjoint_left]
      intro a ha hmem
      obtain ⟨Y, hY, haY⟩ := mem_finsetListUnionV.mp hmem
      exact Finset.disjoint_left.mp (hpw.1 Y hY) ha haY
    have hcard : (finsetListUnionV (X :: rest)).card = X.card + (finsetListUnionV rest).card :=
      Finset.card_union_of_disjoint hdisj
    have hX := hsz X List.mem_cons_self
    have hrest := ih hpw.2 (fun Y hY ↦ hsz Y (List.mem_cons_of_mem X hY))
    simp only [List.length_cons]
    rw [hcard]
    nlinarith

private structure PartAInv (n c : ℕ) (S₀ : SubroutineAlg (Fin n)) (G : SimpleGraph (Fin n))
    (k : ℕ) (hk : k ≤ n) : Prop where
  revealed_lt : ∀ x ∈ revealed (partAStateAt n c S₀ G k hk).subEvents, x.1 < k
  bases_size : ∀ X ∈ basesOf (partAStateAt n c S₀ G k hk).subEvents, c ≤ X.card
  bases_diam : ∀ X ∈ basesOf (partAStateAt n c S₀ G k hk).subEvents,
    evenDiam G (X : Set (Fin n)) ≤ ((2 : ℕ) : ℕ∞)
  bases_disjoint : (basesOf (partAStateAt n c S₀ G k hk).subEvents).Pairwise Disjoint
  queried_nodup : (queriedOf (partAStateAt n c S₀ G k hk).subEvents).Nodup
  queried_lt : ∀ u ∈ queriedOf (partAStateAt n c S₀ G k hk).subEvents, u.1 < k
  query_adj : ∀ (p : ℕ) (hp : p < (partAStateAt n c S₀ G k hk).subEvents.length)
    (v : Fin n) (idx : ℕ),
    (partAStateAt n c S₀ G k hk).subEvents[p] = .query v idx →
    ∃ hidx : idx < (basesOf ((partAStateAt n c S₀ G k hk).subEvents.take p)).length,
      ∃ x ∈ (basesOf ((partAStateAt n c S₀ G k hk).subEvents.take p))[idx], G.Adj v x
  ffCol_none_of_ge : ∀ m, k ≤ m → (partAStateAt n c S₀ G k hk).ffCol m = none
  vertex_account : ∀ u : Fin n, u.1 < k →
    (∃ col, (partAStateAt n c S₀ G k hk).ffCol u.1 = some col ∧ col < c ∧
      (partAReduceAlg n c S₀).run G u = col) ∨
    ((partAStateAt n c S₀ G k hk).ffCol u.1 = none ∧
      ∃ (p : ℕ) (hp : p < (partAStateAt n c S₀ G k hk).subEvents.length) (idx : ℕ),
        (partAStateAt n c S₀ G k hk).subEvents[p] = .query u idx ∧
        (partAReduceAlg n c S₀).run G u =
          c + S₀.color ((partAStateAt n c S₀ G k hk).subEvents.take p) u idx G)

private theorem partAInv_holds {n c : ℕ} (hc : 1 ≤ c) (S₀ : SubroutineAlg (Fin n))
    (G : SimpleGraph (Fin n)) :
    ∀ (k : ℕ) (hk : k ≤ n), PartAInv n c S₀ G k hk
  | 0, hk =>
    { revealed_lt := fun _ hx ↦ by simp [partAStateAt, partAInit] at hx
      bases_size := fun _ hX ↦ by simp [partAStateAt, partAInit] at hX
      bases_diam := fun _ hX ↦ by simp [partAStateAt, partAInit] at hX
      bases_disjoint := by simp [partAStateAt, partAInit]
      queried_nodup := by simp [partAStateAt, partAInit]
      queried_lt := fun _ hu ↦ by simp [partAStateAt, partAInit] at hu
      query_adj := fun _ hp ↦ by simp [partAStateAt, partAInit] at hp
      ffCol_none_of_ge := fun _ _ ↦ rfl
      vertex_account := fun _ hu ↦ by omega }
  | k + 1, hk => by
    classical
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    have ih := partAInv_holds hc S₀ G k hk'
    set st := partAStateAt n c S₀ G k hk'
    set v : Fin n := ⟨k, hk⟩
    set H := prefixGraph G k hk
    set Hpad := isolatedPad (Nat.succ_le_of_lt hk) H
    set nbrs : Finset (Fin n) :=
      (Finset.univ.filter fun j : Fin k ↦ H.Adj j.castSucc (Fin.last k)).image
        (fun j : Fin k ↦ ⟨j.1, lt_trans j.2 hk⟩)
    set ffNbrCols : Finset ℕ := nbrs.biUnion fun u ↦
      match st.ffCol u.1 with
      | some col => {col}
      | none => ∅
    set cFF := mex ffNbrCols
    have hstep_eq : partAStateAt n c S₀ G (k + 1) hk = (partAStep n c S₀ k st H).1 := rfl
    have hrun_v : (partAReduceAlg n c S₀).run G v = (partAStep n c S₀ k st H).2 :=
      partAReduceAlg_run_eq n c S₀ G v
    have hnbrs_spec : ∀ x ∈ nbrs, x.1 < k ∧ G.Adj x v := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      have hadj := (Finset.mem_filter.mp hj).2
      rw [prefixGraph_adj] at hadj
      exact ⟨j.2, hadj⟩
    have hHpad_agree : ∀ x y : Fin n, x.1 ≤ k → y.1 ≤ k → (Hpad.Adj x y ↔ G.Adj x y) := by
      intro x y hx hy
      rw [isolatedPad_adj]
      constructor
      · rintro ⟨hx', hy', hadj⟩
        rw [prefixGraph_adj] at hadj
        exact hadj
      · intro hadj
        refine ⟨Nat.lt_succ_of_le hx, Nat.lt_succ_of_le hy, ?_⟩
        rw [prefixGraph_adj]
        exact hadj
    by_cases hcFF : cFF < c
    · -- Step 1: First-Fit color `< c`
      have hst_next : partAStateAt n c S₀ G (k + 1) hk =
          ⟨Function.update st.ffCol k (some cFF), st.subEvents⟩ := by
        rw [hstep_eq]
        dsimp only [partAStep]
        split_ifs with h
        · rfl
        · exact absurd hk h
      have hv_col : (partAReduceAlg n c S₀).run G v = cFF := by
        rw [hrun_v]
        dsimp only [partAStep]
        split_ifs with h
        · rfl
        · exact absurd hk h
      refine
        { revealed_lt := fun x hx ↦ by
            rw [hst_next] at hx; exact Nat.lt_succ_of_lt (ih.revealed_lt x hx)
          bases_size := fun X hX ↦ by rw [hst_next] at hX; exact ih.bases_size X hX
          bases_diam := fun X hX ↦ by rw [hst_next] at hX; exact ih.bases_diam X hX
          bases_disjoint := by rw [hst_next]; exact ih.bases_disjoint
          queried_nodup := by rw [hst_next]; exact ih.queried_nodup
          queried_lt := fun u hu ↦ by
            rw [hst_next] at hu; exact Nat.lt_succ_of_lt (ih.queried_lt u hu)
          query_adj := fun p hp u idx he ↦ by
            simp only [hst_next] at hp he ⊢
            exact ih.query_adj p hp u idx he
          ffCol_none_of_ge := fun m hm ↦ by
            rw [hst_next]
            simp only [Function.update_of_ne (by omega : m ≠ k)]
            exact ih.ffCol_none_of_ge m (by omega)
          vertex_account := fun u hu ↦ by
            rw [hst_next]
            by_cases huk : u.1 = k
            · have huv : u = v := Fin.ext huk; subst huv
              exact Or.inl ⟨cFF, by simp [v], hcFF, hv_col⟩
            · simp only [Function.update_of_ne huk]
              exact ih.vertex_account u (by omega) }
    · -- Step 2 or Step 3: delegate to `S₀`
      cases hfind : (basesOf st.subEvents).findIdx? (fun X ↦ decide (X ∩ nbrs).Nonempty) with
      | some idx =>
        have hidx_lt : idx < (basesOf st.subEvents).length :=
          (List.findIdx?_eq_some_iff_findIdx_eq.mp hfind).1
        have hidx_inter : ((basesOf st.subEvents)[idx] ∩ nbrs).Nonempty :=
          of_decide_eq_true (List.findIdx?_eq_some_iff_getElem.mp hfind).2.1
        have hst_next : partAStateAt n c S₀ G (k + 1) hk =
            ⟨st.ffCol, st.subEvents ++ [.query v idx]⟩ := by
          rw [hstep_eq]
          dsimp only [partAStep]
          split_ifs with h
          · simp only [nbrs, hfind]; rfl
          · exact absurd hk h
        have hv_causal : S₀.color st.subEvents v idx Hpad = S₀.color st.subEvents v idx G := by
          apply S₀.causal
          intro x hx y hy
          have hxle : x.1 ≤ k := by
            rcases hx with rfl | hmem
            · exact le_rfl
            · exact le_of_lt (ih.revealed_lt x hmem)
          have hyle : y.1 ≤ k := by
            rcases hy with rfl | hmem
            · exact le_rfl
            · exact le_of_lt (ih.revealed_lt y hmem)
          exact hHpad_agree x y hxle hyle
        have hv_col : (partAReduceAlg n c S₀).run G v = c + S₀.color st.subEvents v idx G := by
          rw [hrun_v]
          dsimp only [partAStep]
          split_ifs with h
          · simp only [nbrs, hfind]
            exact congrArg (c + ·) hv_causal
          · exact absurd hk h
        refine
          { revealed_lt := fun x hx ↦ by
              rw [hst_next, mem_revealed_append] at hx
              rcases hx with h1 | h2
              · exact Nat.lt_succ_of_lt (ih.revealed_lt x h1)
              · rw [mem_revealed_cons_query, revealed_nil] at h2
                rcases h2 with rfl | hfalse
                · exact Nat.lt_succ_self k
                · exact absurd hfalse (Finset.notMem_empty x)
            bases_size := fun X hX ↦ by
              rw [hst_next, basesOf_append] at hX
              simp only [basesOf_cons_query, basesOf_nil, List.append_nil] at hX
              exact ih.bases_size X hX
            bases_diam := fun X hX ↦ by
              rw [hst_next, basesOf_append] at hX
              simp only [basesOf_cons_query, basesOf_nil, List.append_nil] at hX
              exact ih.bases_diam X hX
            bases_disjoint := by
              rw [hst_next, basesOf_append]
              simpa using ih.bases_disjoint
            queried_nodup := by
              rw [hst_next, queriedOf_append, List.nodup_append]
              refine ⟨ih.queried_nodup, by simp, fun a ha b hb heq ↦ ?_⟩
              simp only [queriedOf_cons_query, queriedOf_nil, List.mem_singleton] at hb
              have hv_eq : a = v := heq.trans hb
              have := ih.queried_lt a ha
              rw [hv_eq] at this
              exact Nat.lt_irrefl k this
            queried_lt := fun u hu ↦ by
              rw [hst_next, queriedOf_append, List.mem_append] at hu
              rcases hu with h1 | h2
              · exact Nat.lt_succ_of_lt (ih.queried_lt u h1)
              · simp only [queriedOf_cons_query, queriedOf_nil, List.mem_singleton] at h2
                subst h2; exact Nat.lt_succ_self k
            query_adj := fun p hp u i he ↦ by
              simp only [hst_next] at hp he ⊢
              by_cases hplt : p < st.subEvents.length
              · rw [List.getElem_append_left hplt] at he
                simp only [List.take_append_of_le_length (le_of_lt hplt)]
                exact ih.query_adj p hplt u i he
              · have hpeq : p = st.subEvents.length := by
                  simp only [List.length_append, List.length_singleton] at hp; omega
                subst hpeq
                simp only [List.getElem_append_right le_rfl, Nat.sub_self,
                  List.getElem_cons_zero, SubroutineEvent.query.injEq] at he
                rcases he with ⟨rfl, rfl⟩
                simp only [List.take_left]
                obtain ⟨x, hx⟩ := hidx_inter
                obtain ⟨hxX, hxnbr⟩ := Finset.mem_inter.mp hx
                exact ⟨hidx_lt, x, hxX, (hnbrs_spec x hxnbr).2.symm⟩
            ffCol_none_of_ge := fun m hm ↦ by
              rw [hst_next]; exact ih.ffCol_none_of_ge m (by omega)
            vertex_account := fun u hu ↦ by
              rw [hst_next]
              by_cases huk : u.1 = k
              · have huv : u = v := Fin.ext huk; subst huv
                refine Or.inr ⟨ih.ffCol_none_of_ge k le_rfl, st.subEvents.length, by simp, idx,
                  by simp, ?_⟩
                rw [List.take_left]
                exact hv_col
              · rcases ih.vertex_account u (by omega) with hff | ⟨hnone, p, hp, i, he, hcol⟩
                · exact Or.inl hff
                · have hp' : p < st.subEvents.length := hp
                  refine Or.inr ⟨hnone, p, by simp; omega, i, ?_, ?_⟩
                  · rw [List.getElem_append_left hp']; exact he
                  · rw [List.take_append_of_le_length (le_of_lt hp')]; exact hcol }
      | none =>
        set idx := (basesOf st.subEvents).length
        set ev' := st.subEvents ++ [.baseAdd nbrs]
        have hst_next : partAStateAt n c S₀ G (k + 1) hk =
            ⟨st.ffCol, ev' ++ [.query v idx]⟩ := by
          rw [hstep_eq]
          dsimp only [partAStep]
          split_ifs with h
          · simp only [nbrs, hfind]; rfl
          · exact absurd hk h
        have hv_causal : S₀.color ev' v idx Hpad = S₀.color ev' v idx G := by
          apply S₀.causal
          intro x hx y hy
          have hxle : x.1 ≤ k := by
            rcases hx with rfl | hmem
            · exact le_rfl
            · rw [mem_revealed_append] at hmem
              rcases hmem with h1 | h2
              · exact le_of_lt (ih.revealed_lt x h1)
              · rw [mem_revealed_cons_baseAdd, revealed_nil] at h2
                rcases h2 with h2' | hfalse
                · exact le_of_lt (hnbrs_spec x h2').1
                · exact absurd hfalse (Finset.notMem_empty x)
          have hyle : y.1 ≤ k := by
            rcases hy with rfl | hmem
            · exact le_rfl
            · rw [mem_revealed_append] at hmem
              rcases hmem with h1 | h2
              · exact le_of_lt (ih.revealed_lt y h1)
              · rw [mem_revealed_cons_baseAdd, revealed_nil] at h2
                rcases h2 with h2' | hfalse
                · exact le_of_lt (hnbrs_spec y h2').1
                · exact absurd hfalse (Finset.notMem_empty y)
          exact hHpad_agree x y hxle hyle
        have hv_col : (partAReduceAlg n c S₀).run G v = c + S₀.color ev' v idx G := by
          rw [hrun_v]
          dsimp only [partAStep]
          split_ifs with h
          · simp only [nbrs, hfind]
            exact congrArg (c + ·) hv_causal
          · exact absurd hk h
        have hnbrs_card : c ≤ nbrs.card := by
          have hc_le_cFF : c ≤ cFF := Nat.le_of_not_lt hcFF
          have hcard_cols : ffNbrCols.card ≤ nbrs.card := by
            calc ffNbrCols.card
                ≤ ∑ u ∈ nbrs, (match st.ffCol u.1 with
                    | some col => ({col} : Finset ℕ) | none => ∅).card :=
                  Finset.card_biUnion_le
              _ ≤ ∑ _u ∈ nbrs, 1 := by
                  refine Finset.sum_le_sum fun u _ ↦ ?_
                  cases st.ffCol u.1 <;> simp
              _ = nbrs.card := by simp
          exact (hc_le_cFF.trans (mex_le_card ffNbrCols)).trans hcard_cols
        have hnbrs_diam : evenDiam G (nbrs : Set (Fin n)) ≤ ((2 : ℕ) : ℕ∞) := by
          have hsub : (nbrs : Set (Fin n)) ⊆ G.neighborSet v := by
            intro x hx
            exact (hnbrs_spec x (Finset.mem_coe.mp hx)).2.symm
          exact (evenDiam_mono_set G hsub).trans (evenDiam_neighborSet_le_two G v)
        have hnbrs_disj : ∀ X ∈ basesOf st.subEvents, Disjoint X nbrs := by
          intro X hX
          have hfalse : decide (X ∩ nbrs).Nonempty = false :=
            List.findIdx?_eq_none_iff.mp hfind X hX
          exact Finset.disjoint_iff_inter_eq_empty.mpr
            (Finset.not_nonempty_iff_eq_empty.mp (of_decide_eq_false hfalse))
        refine
          { revealed_lt := fun x hx ↦ by
              rw [hst_next, mem_revealed_append, mem_revealed_append] at hx
              rcases hx with (h1 | h2) | h3
              · exact Nat.lt_succ_of_lt (ih.revealed_lt x h1)
              · rw [mem_revealed_cons_baseAdd, revealed_nil] at h2
                rcases h2 with h2' | hfalse
                · exact Nat.lt_succ_of_lt (hnbrs_spec x h2').1
                · exact absurd hfalse (Finset.notMem_empty x)
              · rw [mem_revealed_cons_query, revealed_nil] at h3
                rcases h3 with rfl | hfalse
                · exact Nat.lt_succ_self k
                · exact absurd hfalse (Finset.notMem_empty x)
            bases_size := fun X hX ↦ by
              rw [hst_next, basesOf_append, basesOf_append] at hX
              simp only [basesOf_cons_query, basesOf_cons_baseAdd, basesOf_nil,
                List.append_nil, List.mem_append, List.mem_singleton] at hX
              rcases hX with h1 | rfl
              · exact ih.bases_size X h1
              · exact hnbrs_card
            bases_diam := fun X hX ↦ by
              rw [hst_next, basesOf_append, basesOf_append] at hX
              simp only [basesOf_cons_query, basesOf_cons_baseAdd, basesOf_nil,
                List.append_nil, List.mem_append, List.mem_singleton] at hX
              rcases hX with h1 | rfl
              · exact ih.bases_diam X h1
              · exact hnbrs_diam
            bases_disjoint := by
              rw [hst_next, basesOf_append, basesOf_append]
              simp only [basesOf_cons_query, basesOf_cons_baseAdd, basesOf_nil, List.append_nil]
              rw [List.pairwise_append]
              exact ⟨ih.bases_disjoint, List.pairwise_singleton _ _, fun X hX Y hY ↦ by
                simp only [List.mem_singleton] at hY; subst hY; exact hnbrs_disj X hX⟩
            queried_nodup := by
              rw [hst_next, queriedOf_append, queriedOf_append]
              simp only [queriedOf_cons_baseAdd, queriedOf_cons_query, queriedOf_nil,
                List.append_nil]
              rw [List.nodup_append]
              refine ⟨ih.queried_nodup, by simp, fun a ha b hb heq ↦ ?_⟩
              simp only [List.mem_singleton] at hb
              have hv_eq : a = v := heq.trans hb
              have := ih.queried_lt a ha
              rw [hv_eq] at this
              exact Nat.lt_irrefl k this
            queried_lt := fun u hu ↦ by
              rw [hst_next, queriedOf_append, queriedOf_append] at hu
              simp only [queriedOf_cons_baseAdd, queriedOf_cons_query, queriedOf_nil,
                List.append_nil, List.mem_append, List.mem_singleton] at hu
              rcases hu with h1 | rfl
              · exact Nat.lt_succ_of_lt (ih.queried_lt u h1)
              · exact Nat.lt_succ_self k
            query_adj := fun p hp u i he ↦ by
              simp only [hst_next] at hp he ⊢
              by_cases hplt : p < st.subEvents.length
              · have hle_ev' : p < ev'.length := by simp [ev']; omega
                rw [List.getElem_append_left hle_ev', List.getElem_append_left hplt] at he
                have htake : (ev' ++ [SubroutineEvent.query v idx]).take p =
                    st.subEvents.take p := by
                  rw [List.take_append_of_le_length (le_of_lt hle_ev'),
                    List.take_append_of_le_length (le_of_lt hplt)]
                simp only [htake]
                exact ih.query_adj p hplt u i he
              · have hlen_ev' : ev'.length = st.subEvents.length + 1 := by simp [ev']
                by_cases hpeq1 : p = st.subEvents.length
                · subst hpeq1
                  have hlt1 : st.subEvents.length < ev'.length := by omega
                  rw [List.getElem_append_left hlt1] at he
                  simp [ev'] at he
                · have hpeq2 : p = ev'.length := by
                    simp only [List.length_append, List.length_singleton] at hp; omega
                  subst hpeq2
                  simp only [List.getElem_append_right le_rfl, Nat.sub_self,
                    List.getElem_cons_zero, SubroutineEvent.query.injEq] at he
                  rcases he with ⟨rfl, rfl⟩
                  simp only [List.take_left]
                  have hbases_ev' : basesOf ev' = basesOf st.subEvents ++ [nbrs] := by
                    simp [ev']
                  have hne : nbrs.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le hc hnbrs_card)
                  obtain ⟨x, hx⟩ := hne
                  refine ⟨by rw [hbases_ev']; simp [idx], x, ?_, (hnbrs_spec x hx).2.symm⟩
                  simp only [hbases_ev', idx, List.getElem_append_right le_rfl, Nat.sub_self,
                    List.getElem_cons_zero, hx]
            ffCol_none_of_ge := fun m hm ↦ by
              rw [hst_next]; exact ih.ffCol_none_of_ge m (by omega)
            vertex_account := fun u hu ↦ by
              rw [hst_next]
              by_cases huk : u.1 = k
              · have huv : u = v := Fin.ext huk; subst huv
                refine Or.inr ⟨ih.ffCol_none_of_ge k le_rfl, ev'.length, by simp, idx,
                  by simp, ?_⟩
                rw [List.take_left]
                exact hv_col
              · rcases ih.vertex_account u (by omega) with hff | ⟨hnone, p, hp, i, he, hcol⟩
                · exact Or.inl hff
                · have hp' : p < st.subEvents.length := hp
                  have hlt_ev' : p < ev'.length := by simp [ev']; omega
                  refine Or.inr ⟨hnone, p, by simp; omega, i, ?_, ?_⟩
                  · rw [List.getElem_append_left hlt_ev', List.getElem_append_left hp']; exact he
                  · rw [List.take_append_of_le_length (le_of_lt hlt_ev'),
                      List.take_append_of_le_length (le_of_lt hp')]
                    exact hcol }

/-- Full specification of `partAReduceAlg` (Lemma `lem:general-a`, `main.tex:501-507`):
on any `n`-vertex graph `G` and any `c ≥ 1`, `partAReduceAlg n c S₀` produces a valid
`(n / c, 2)`-subroutine event trace `es`, and whenever `S₀` validly colors `es`,
`partAReduceAlg n c S₀` validly colors `G` using at most `c + S₀.numColors G es` colors. -/
theorem partAReduceAlg_spec {n c : ℕ} (hc : 1 ≤ c) (S₀ : SubroutineAlg (Fin n))
    (G : SimpleGraph (Fin n)) :
    let es := (partAStateAt n c S₀ G n le_rfl).subEvents
    ValidSubroutineInput G ((n : ℝ) / (c : ℝ)) 2 es ∧
      (S₀.ValidOn G es →
        (partAReduceAlg n c S₀).ValidOn G ∧
          (partAReduceAlg n c S₀).numColors G ≤ c + S₀.numColors G es) := by
  classical
  have hinv := partAInv_holds hc S₀ G n le_rfl
  set st := partAStateAt n c S₀ G n le_rfl
  set es := st.subEvents
  have hbase_le : ((basesOf es).length : ℝ) ≤ (n : ℝ) / (c : ℝ) := by
    have hmul : (basesOf es).length * c ≤ (finsetListUnionV (basesOf es)).card :=
      length_mul_le_card_finsetListUnionV hinv.bases_disjoint hinv.bases_size
    have hcard_le : (finsetListUnionV (basesOf es)).card ≤ n := by
      have := Finset.card_le_univ (finsetListUnionV (basesOf es))
      simpa using this
    have hnat : (basesOf es).length * c ≤ n := hmul.trans hcard_le
    have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [le_div_iff₀ hc_pos]
    exact_mod_cast hnat
  have hvalid_es : ValidSubroutineInput G ((n : ℝ) / (c : ℝ)) 2 es :=
    { baseCount_le := hbase_le
      base_evenDiam := hinv.bases_diam
      queried_nodup := hinv.queried_nodup
      query_adj := hinv.query_adj }
  refine ⟨hvalid_es, fun hS0 ↦ ⟨?_, ?_⟩⟩
  · -- Validity of `partAReduceAlg n c S₀` on `G`.
    rw [OnlineColoringAlg.validOn_iff]
    intro u v huv
    rcases hinv.vertex_account u u.2 with ⟨cu, hffu, hcu_lt, hru⟩ | ⟨_, pu, hpu, iu, heu, hru⟩
    · rcases hinv.vertex_account v v.2 with ⟨cv, hffv, hcv_lt, hrv⟩ | ⟨_, pv, hpv, iv, hev, hrv⟩
      · -- Both colored in Step 1 (First-Fit `< c`)
        wlog hlt : u.1 < v.1 generalizing u v cu cv
        · have hne : u.1 ≠ v.1 := fun h ↦ G.ne_of_adj huv (Fin.ext h)
          exact (this v u huv.symm cv hffv hcv_lt hrv cu hffu hcu_lt hru (by omega)).symm
        intro heq
        have hinv_v := partAInv_holds hc S₀ G v.1 (le_of_lt v.2)
        have hu_prev : (partAStateAt n c S₀ G v.1 (le_of_lt v.2)).ffCol u.1 = some cu := by
          rcases hinv_v.vertex_account u hlt with ⟨cu', hff', _, hru'⟩ | ⟨_, _, _, _, _, hru'⟩
          · have : cu' = cu := by omega
            rw [← this]; exact hff'
          · omega
        have hrun_v := partAReduceAlg_run_eq n c S₀ G v
        dsimp only [partAStep] at hrun_v
        split_ifs at hrun_v with hv2 hm
        · set nbrs : Finset (Fin n) :=
            (Finset.univ.filter fun j : Fin v.1 ↦
              (prefixGraph G v.1 v.2).Adj j.castSucc (Fin.last v.1)).image
              (fun j : Fin v.1 ↦ ⟨j.1, lt_trans j.2 v.2⟩)
          set ffNbrCols : Finset ℕ := nbrs.biUnion fun w ↦
            match (partAStateAt n c S₀ G v.1 (le_of_lt v.2)).ffCol w.1 with
            | some col => {col}
            | none => ∅
          have hu_nbr : u ∈ nbrs := by
            refine Finset.mem_image.mpr ⟨⟨u.1, hlt⟩, ?_, Fin.ext rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, prefixGraph_adj]
            exact huv
          have hcu_in : cu ∈ ffNbrCols := by
            refine Finset.mem_biUnion.mpr ⟨u, hu_nbr, ?_⟩
            simp [hu_prev]
          have hcv_eq : cv = mex ffNbrCols := by
            rw [← hrv]; exact hrun_v
          have hcu_eq_cv : cu = cv := by omega
          rw [hcu_eq_cv, hcv_eq] at hcu_in
          exact mex_notMem ffNbrCols hcu_in
        · cases hfind :
            (basesOf (partAStateAt n c S₀ G v.1 (le_of_lt v.2)).subEvents).findIdx? _ with
          | some idx => rw [hfind] at hrun_v; dsimp only at hrun_v; omega
          | none => rw [hfind] at hrun_v; dsimp only at hrun_v; omega
        · exact absurd v.2 hv2
      · omega
    · rcases hinv.vertex_account v v.2 with ⟨cv, _, hcv_lt, hrv⟩ | ⟨_, pv, hpv, iv, hev, hrv⟩
      · omega
      · -- Both colored in `S₀`: apply `hS0`
        rw [hru, hrv]
        intro heq
        have hcol_eq : S₀.color (es.take pu) u iu G = S₀.color (es.take pv) v iv G :=
          Nat.add_left_cancel heq
        exact (SubroutineAlg.validOn_iff S₀ G es).mp hS0 pu hpu pv hpv u v iu iv heu hev huv hcol_eq
  · -- Color bound: every color is either `< c` or in `image (c + ·) (S₀.usedColorSet G es)`.
    have hsub : Finset.univ.image ((partAReduceAlg n c S₀).run G) ⊆
        Finset.range c ∪ (S₀.usedColorSet G es).image (c + ·) := by
      intro col hcol
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hcol
      rcases hinv.vertex_account u u.2 with ⟨cu, _, hcu_lt, hru⟩ | ⟨_, p, hp, idx, he, hru⟩
      · rw [hru]
        exact Finset.mem_union_left _ (Finset.mem_range.mpr hcu_lt)
      · rw [hru]
        refine Finset.mem_union_right _ (Finset.mem_image_of_mem _ ?_)
        exact SubroutineAlg.mem_usedColorSet.mpr ⟨p, hp, u, idx, he, rfl⟩
    rw [OnlineColoringAlg.numColors_eq]
    calc (Finset.univ.image ((partAReduceAlg n c S₀).run G)).card
        ≤ (Finset.range c ∪ (S₀.usedColorSet G es).image (c + ·)).card := Finset.card_le_card hsub
      _ ≤ (Finset.range c).card + ((S₀.usedColorSet G es).image (c + ·)).card :=
          Finset.card_union_le _ _
      _ ≤ c + (S₀.usedColorSet G es).card := by
          rw [Finset.card_range]
          exact Nat.add_le_add_left Finset.card_image_le c

/-- Lemma `lem:general-a` (`main.tex:501-507`): for any integer `c ≥ 1` and any deterministic
algorithm `S₀` solving the `(n / c, 2)`-subroutine on graphs of class `P` with at most `B` colors,
there is a deterministic online coloring algorithm for `n`-vertex graphs in `P` using at most
`c + B` colors. -/
theorem lem_general_a {n c : ℕ} (hc : 1 ≤ c) {P : SimpleGraph (Fin n) → Prop} {B : ℝ}
    (S₀ : SubroutineAlg (Fin n))
    (hS₀ : ∀ (G : SimpleGraph (Fin n)), P G → ∀ es : List (SubroutineEvent (Fin n)),
      ValidSubroutineInput G ((n : ℝ) / (c : ℝ)) 2 es →
      S₀.ValidOn G es ∧ (S₀.numColors G es : ℝ) ≤ B) :
    ∃ A : OnlineColoringAlg, ∀ G : SimpleGraph (Fin n), P G →
      A.ValidOn G ∧ (A.numColors G : ℝ) ≤ (c : ℝ) + B := by
  refine ⟨partAReduceAlg n c S₀, fun G hG ↦ ?_⟩
  obtain ⟨hvalid_es, hred⟩ := partAReduceAlg_spec hc S₀ G
  obtain ⟨hS0_val, hS0_col⟩ := hS₀ G hG _ hvalid_es
  obtain ⟨hA_val, hA_col⟩ := hred hS0_val
  refine ⟨hA_val, ?_⟩
  have hcast : ((partAReduceAlg n c S₀).numColors G : ℝ) ≤
      ((c + S₀.numColors G (partAStateAt n c S₀ G n le_rfl).subEvents : ℕ) : ℝ) :=
    Nat.cast_le.mpr hA_col
  push_cast at hcast
  linarith

end Papers.arxiv_2604_27690
