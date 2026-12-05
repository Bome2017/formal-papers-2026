module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Yu, Louxin Zhang, "A Short
   Combinatorial Proof of the Pons-Batle Identity for Counting Tree-Child Networks",
   arXiv:2609.04979, https://arxiv.org/abs/2609.04979v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_04979.Network

/-!
# Suppression of `(1, 1)`-Nodes in Finite Acyclic Digraphs and Pre-Networks

This module develops general `(1, 1)`-vertex suppression on a finite acyclic digraph
`D : Digraph V` with respect to a suppression predicate `supp : V → Prop`, and lifts a pre-network
with `(1, 1)`-nodes satisfying the non-reticulation child condition into a
`BinaryPhylogeneticNetwork {v : V // ¬ supp v} L`:

1. **General `(1, 1)`-suppression**: `suppressStep`, `suppressChain`, `suppressDigraph`,
   acyclicity preservation (`suppressDigraph_isAcyclic`), unique exit vertices (`suppressExit`),
   and degree preservation (`suppressDigraph_outDegree`, `suppressDigraph_inDegree`, and
   `suppressDigraph_inDegree_one_of_child_supp`) under `hchild`.
2. **Pre-network lifting**: `suppressNetwork`, together with `@[simp]` interface lemmas,
   vertex-classification equivalences, `suppressNetwork_reticCount`, and
   `suppressNetwork_isTreeChild`.

## Main declarations

- `suppressStep`, `suppressChain`, `suppressDigraph`, `suppressDigraph_isAcyclic`
- `existsUnique_suppressExit`, `suppressExit`, `suppressDigraph_adj_iff_exit`
- `not_adj_of_supp_adj`, `suppressExit_injOn_outNeighbors`, `suppressDigraph_outDegree`,
  `suppressDigraph_inDegree`, `suppressDigraph_inDegree_one_of_child_supp`
- `suppressNetwork`, `suppressNetwork_digraph`, `suppressNetwork_root`, `suppressNetwork_leafOf`,
  `suppressNetwork_isLeaf_iff`, `suppressNetwork_isTreeNode_iff`,
  `suppressNetwork_isReticNode_iff`, `suppressNetwork_reticCount`, `suppressNetwork_isTreeChild`

## Source correspondence

- `PB_Proof.tex`, Section 3 (`\label{lem:legal}` (d), suppression of `(1, 1)`-nodes in `P_{src}`
  and `P_{tgt}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_04979

open Digraph Finset Function Relation

/-! ### 1. General `(1, 1)`-Suppression on Acyclic Digraphs -/

section GeneralSuppression

section Definitions
variable {V : Type*}

/-- One step of suppressing a `(1, 1)`-vertex `x` along an arc `D.Adj x y`. -/
def suppressStep (D : Digraph V) (supp : V → Prop) (x y : V) : Prop :=
  supp x ∧ D.Adj x y

lemma suppressStep_def (D : Digraph V) (supp : V → Prop) (x y : V) :
    suppressStep D supp x y = (supp x ∧ D.Adj x y) := by rfl

@[simp, grind =]
theorem suppressStep_iff {D : Digraph V} {supp : V → Prop} {x y : V} :
    suppressStep D supp x y ↔ supp x ∧ D.Adj x y := by rw [suppressStep_def]

/-- A directed chain of zero or more `suppressStep` transitions from `u` to `b`. -/
def suppressChain (D : Digraph V) (supp : V → Prop) (u b : V) : Prop :=
  ReflTransGen (suppressStep D supp) u b

lemma suppressChain_def (D : Digraph V) (supp : V → Prop) (u b : V) :
    suppressChain D supp u b = ReflTransGen (suppressStep D supp) u b := by rfl

theorem suppressChain_iff {D : Digraph V} {supp : V → Prop} {u b : V} :
    suppressChain D supp u b ↔ ReflTransGen (suppressStep D supp) u b := by rw [suppressChain_def]

theorem suppressChain_refl (D : Digraph V) (supp : V → Prop) (u : V) :
    suppressChain D supp u u :=
  suppressChain_iff.mpr .refl

theorem suppressChain.trans {D : Digraph V} {supp : V → Prop} {u v w : V}
    (h₁ : suppressChain D supp u v) (h₂ : suppressChain D supp v w) :
    suppressChain D supp u w :=
  suppressChain_iff.mpr ((suppressChain_iff.mp h₁).trans (suppressChain_iff.mp h₂))

theorem suppressChain.head {D : Digraph V} {supp : V → Prop} {u v w : V}
    (hu : supp u) (huv : D.Adj u v) (hvw : suppressChain D supp v w) :
    suppressChain D supp u w :=
  suppressChain_iff.mpr (ReflTransGen.head (suppressStep_iff.mpr ⟨hu, huv⟩)
    (suppressChain_iff.mp hvw))

theorem suppressChain.tail {D : Digraph V} {supp : V → Prop} {u v w : V}
    (huv : suppressChain D supp u v) (hv : supp v) (hvw : D.Adj v w) :
    suppressChain D supp u w :=
  suppressChain_iff.mpr (ReflTransGen.tail (suppressChain_iff.mp huv)
    (suppressStep_iff.mpr ⟨hv, hvw⟩))

theorem suppressChain_of_not_supp {D : Digraph V} {supp : V → Prop} {u b : V}
    (hu : ¬ supp u) (h : suppressChain D supp u b) : u = b := by
  rw [suppressChain_iff] at h
  cases h using ReflTransGen.head_induction_on with
  | refl => rfl
  | head hstep _ => exact (hu (suppressStep_iff.mp hstep).1).elim

theorem reflTransGen_of_suppressChain {D : Digraph V} {supp : V → Prop} {u b : V}
    (h : suppressChain D supp u b) : ReflTransGen D.Adj u b :=
  ReflTransGen.mono (fun _ _ hs ↦ (suppressStep_iff.mp hs).2) u b (suppressChain_iff.mp h)

/-- The digraph obtained from `D` by suppressing vertices satisfying `supp`. -/
def suppressDigraph (D : Digraph V) (supp : V → Prop) : Digraph {v : V // ¬ supp v} where
  Adj a b := ∃ u : V, D.Adj a.1 u ∧ suppressChain D supp u b.1

lemma suppressDigraph_def (D : Digraph V) (supp : V → Prop) :
    suppressDigraph D supp =
      ⟨fun a b ↦ ∃ u : V, D.Adj a.1 u ∧ suppressChain D supp u b.1⟩ := by rfl

@[simp, grind =]
theorem suppressDigraph_adj_iff {D : Digraph V} {supp : V → Prop}
    {a b : {v : V // ¬ supp v}} :
    (suppressDigraph D supp).Adj a b ↔ ∃ u : V, D.Adj a.1 u ∧ suppressChain D supp u b.1 := by
  rw [suppressDigraph_def]

theorem suppressDigraph_adj_of_not_supp {D : Digraph V} {supp : V → Prop}
    {a b : {v : V // ¬ supp v}} (hab : D.Adj a.1 b.1) : (suppressDigraph D supp).Adj a b :=
  suppressDigraph_adj_iff.mpr ⟨b.1, hab, suppressChain_refl D supp b.1⟩

theorem suppressDigraph_transGen_of_transGen {D : Digraph V} {supp : V → Prop}
    {a b : {v : V // ¬ supp v}} (h : TransGen (suppressDigraph D supp).Adj a b) :
    TransGen D.Adj a.1 b.1 := by
  induction h with
  | single hadj =>
    obtain ⟨u, hau, hub⟩ := suppressDigraph_adj_iff.mp hadj
    exact TransGen.head'_iff.mpr ⟨u, hau, reflTransGen_of_suppressChain hub⟩
  | tail _ hadj ih =>
    obtain ⟨u, hcu, hub⟩ := suppressDigraph_adj_iff.mp hadj
    exact ih.trans (TransGen.head'_iff.mpr ⟨u, hcu, reflTransGen_of_suppressChain hub⟩)

theorem suppressDigraph_isAcyclic {D : Digraph V} {supp : V → Prop}
    (hacyc : D.IsAcyclic) : (suppressDigraph D supp).IsAcyclic :=
  fun a ha ↦ hacyc a.1 (suppressDigraph_transGen_of_transGen ha)

end Definitions

section FiniteAcyclic
variable {V : Type*} [Fintype V]

private theorem eq_of_outDegree_eq_one {D : Digraph V} {x y₁ y₂ : V}
    (hout : D.outDegree x = 1) (h₁ : D.Adj x y₁) (h₂ : D.Adj x y₂) : y₁ = y₂ := by
  classical
  rw [Digraph.outDegree_eq_card_filter, Finset.card_eq_one] at hout
  obtain ⟨z, hz⟩ := hout
  have hz₁ : y₁ ∈ Finset.univ.filter (fun w ↦ D.Adj x w) := by simpa using h₁
  have hz₂ : y₂ ∈ Finset.univ.filter (fun w ↦ D.Adj x w) := by simpa using h₂
  rw [hz, Finset.mem_singleton] at hz₁ hz₂
  exact hz₁.trans hz₂.symm

private theorem eq_of_inDegree_eq_one {D : Digraph V} {x₁ x₂ c : V}
    (hind : D.inDegree c = 1) (h₁ : D.Adj x₁ c) (h₂ : D.Adj x₂ c) : x₁ = x₂ := by
  classical
  rw [Digraph.inDegree_eq_card_filter, Finset.card_eq_one] at hind
  obtain ⟨z, hz⟩ := hind
  have hz₁ : x₁ ∈ Finset.univ.filter (fun w ↦ D.Adj w c) := by simpa using h₁
  have hz₂ : x₂ ∈ Finset.univ.filter (fun w ↦ D.Adj w c) := by simpa using h₂
  rw [hz, Finset.mem_singleton] at hz₁ hz₂
  exact hz₁.trans hz₂.symm

private theorem suppressChain_unique_target {D : Digraph V} {supp : V → Prop}
    (hdeg : ∀ z, supp z → D.inDegree z = 1 ∧ D.outDegree z = 1)
    {u b₁ b₂ : V} (hb₁ : ¬ supp b₁) (hb₂ : ¬ supp b₂)
    (h₁ : suppressChain D supp u b₁) (h₂ : suppressChain D supp u b₂) : b₁ = b₂ := by
  rw [suppressChain_iff] at h₁
  induction h₁ using ReflTransGen.head_induction_on generalizing b₂ with
  | refl => exact suppressChain_of_not_supp hb₁ h₂
  | @head x y hxy hyb ih =>
    rcases suppressStep_iff.mp hxy with ⟨hx, hxy'⟩
    rw [suppressChain_iff] at h₂
    rcases ReflTransGen.cases_head h₂ with rfl | ⟨y', hxy₂, hy'b⟩
    · exact (hb₂ hx).elim
    · rcases suppressStep_iff.mp hxy₂ with ⟨_, hxy₂'⟩
      have hyy' : y = y' := eq_of_outDegree_eq_one (hdeg x hx).2 hxy' hxy₂'
      exact ih hb₂ (suppressChain_iff.mpr (hyy' ▸ hy'b))

/-- Every vertex `u` in a finite acyclic digraph reaches a unique kept exit vertex along
suppressed chains. -/
theorem existsUnique_suppressExit {D : Digraph V} {supp : V → Prop}
    (hacyc : D.IsAcyclic) (hdeg : ∀ z, supp z → D.inDegree z = 1 ∧ D.outDegree z = 1)
    (u : V) : ∃! b : V, ¬ supp b ∧ suppressChain D supp u b := by
  have hwf : WellFounded (TransGen fun a b : V ↦ D.Adj b a) := by
    have : IsTrans V (TransGen fun a b : V ↦ D.Adj b a) := ⟨fun _ _ _ ↦ TransGen.trans⟩
    have : Std.Irrefl (TransGen fun a b : V ↦ D.Adj b a) :=
      ⟨fun x hx ↦ hacyc x (Digraph.transGen_reverse_iff.mp hx)⟩
    exact Finite.wellFounded_of_trans_of_irrefl _
  have hex : ∃ b : V, ¬ supp b ∧ suppressChain D supp u b := by
    induction u using hwf.induction with
    | h x ih =>
      by_cases hx : supp x
      · have hpos : 0 < D.outDegree x := by rw [(hdeg x hx).2]; exact Nat.zero_lt_one
        obtain ⟨v, hxv⟩ := Digraph.outDegree_pos_iff.mp hpos
        obtain ⟨b, hb, hvb⟩ := ih v (TransGen.single hxv)
        exact ⟨b, hb, hvb.head hx hxv⟩
      · exact ⟨x, hx, suppressChain_refl D supp x⟩
  obtain ⟨b, hb, hub⟩ := hex
  exact ⟨b, ⟨hb, hub⟩, fun b' ⟨hb', hub'⟩ ↦
    (suppressChain_unique_target hdeg hb hb' hub hub').symm⟩

/-- The unique kept exit vertex reached from `u` along a chain of suppressed vertices. -/
noncomputable def suppressExit (D : Digraph V) (supp : V → Prop)
    (hacyc : D.IsAcyclic) (hdeg : ∀ z, supp z → D.inDegree z = 1 ∧ D.outDegree z = 1)
    (u : V) : {b : V // ¬ supp b} :=
  let h := (existsUnique_suppressExit hacyc hdeg u).exists
  ⟨Classical.choose h, (Classical.choose_spec h).1⟩

theorem suppressExit_spec {D : Digraph V} {supp : V → Prop}
    (hacyc : D.IsAcyclic) (hdeg : ∀ z, supp z → D.inDegree z = 1 ∧ D.outDegree z = 1)
    (u : V) :
    ¬ supp (suppressExit D supp hacyc hdeg u).1 ∧
      suppressChain D supp u (suppressExit D supp hacyc hdeg u).1 :=
  Classical.choose_spec (existsUnique_suppressExit hacyc hdeg u).exists

theorem suppressChain_suppressExit {D : Digraph V} {supp : V → Prop}
    (hacyc : D.IsAcyclic) (hdeg : ∀ z, supp z → D.inDegree z = 1 ∧ D.outDegree z = 1)
    (u : V) : suppressChain D supp u (suppressExit D supp hacyc hdeg u).1 :=
  (suppressExit_spec hacyc hdeg u).2

theorem reflTransGen_suppressExit {D : Digraph V} {supp : V → Prop}
    (hacyc : D.IsAcyclic) (hdeg : ∀ z, supp z → D.inDegree z = 1 ∧ D.outDegree z = 1)
    (u : V) : ReflTransGen D.Adj u (suppressExit D supp hacyc hdeg u).1 :=
  reflTransGen_of_suppressChain (suppressChain_suppressExit hacyc hdeg u)

theorem suppressExit_eq {D : Digraph V} {supp : V → Prop}
    (hacyc : D.IsAcyclic) (hdeg : ∀ z, supp z → D.inDegree z = 1 ∧ D.outDegree z = 1)
    {u b : V} (hb : ¬ supp b) (hchain : suppressChain D supp u b) :
    suppressExit D supp hacyc hdeg u = ⟨b, hb⟩ := by
  apply Subtype.ext
  exact (existsUnique_suppressExit hacyc hdeg u).unique
    (suppressExit_spec hacyc hdeg u) ⟨hb, hchain⟩

theorem suppressExit_eq_self {D : Digraph V} {supp : V → Prop}
    {hacyc : D.IsAcyclic} {hdeg : ∀ z, supp z → D.inDegree z = 1 ∧ D.outDegree z = 1}
    {u : V} (hu : ¬ supp u) : (suppressExit D supp hacyc hdeg u).1 = u :=
  congrArg Subtype.val (suppressExit_eq hacyc hdeg hu (suppressChain_refl D supp u))

theorem suppressExit_eq_of_adj {D : Digraph V} {supp : V → Prop}
    {hacyc : D.IsAcyclic} {hdeg : ∀ z, supp z → D.inDegree z = 1 ∧ D.outDegree z = 1}
    {u v : V} (hu : supp u) (huv : D.Adj u v) :
    suppressExit D supp hacyc hdeg u = suppressExit D supp hacyc hdeg v :=
  suppressExit_eq hacyc hdeg (suppressExit_spec hacyc hdeg v).1
    ((suppressChain_suppressExit hacyc hdeg v).head hu huv)

theorem suppressDigraph_adj_iff_exit {D : Digraph V} {supp : V → Prop}
    (hacyc : D.IsAcyclic) (hdeg : ∀ z, supp z → D.inDegree z = 1 ∧ D.outDegree z = 1)
    {a b : {v : V // ¬ supp v}} :
    (suppressDigraph D supp).Adj a b ↔
      ∃ u : V, D.Adj a.1 u ∧ suppressExit D supp hacyc hdeg u = b := by
  rw [suppressDigraph_adj_iff]
  constructor
  · rintro ⟨u, hau, hub⟩
    exact ⟨u, hau, (suppressExit_eq hacyc hdeg b.2 hub).trans (Subtype.eta b b.2)⟩
  · rintro ⟨u, hau, rfl⟩
    exact ⟨u, hau, suppressChain_suppressExit hacyc hdeg u⟩

section ChildCondition

theorem not_adj_of_supp_adj {D : Digraph V} {supp : V → Prop}
    (hchild : ∀ z c : V, supp z → D.Adj z c → D.inDegree c = 1)
    {z c a : V} (hz : supp z) (hzc : D.Adj z c) (ha : ¬ supp a) : ¬ D.Adj a c := by
  intro hac
  have heq : a = z := eq_of_inDegree_eq_one (hchild z c hz hzc) hac hzc
  exact ha (heq ▸ hz)

private theorem suppressChain_comparable_of_target_eq {D : Digraph V} {supp : V → Prop}
    (hchild : ∀ z c : V, supp z → D.Adj z c → D.inDegree c = 1)
    {u₁ u₂ v : V} (h₁ : suppressChain D supp u₁ v) (h₂ : suppressChain D supp u₂ v) :
    suppressChain D supp u₁ u₂ ∨ suppressChain D supp u₂ u₁ := by
  rw [suppressChain_iff] at h₁
  induction h₁ generalizing u₂ with
  | refl => exact .inr h₂
  | @tail x y hux hxy ih =>
    rw [suppressChain_iff] at h₂
    rcases ReflTransGen.cases_tail h₂ with rfl | ⟨x', hux', hx'y⟩
    · exact .inl ((suppressChain_iff.mpr hux).tail (suppressStep_iff.mp hxy).1
        (suppressStep_iff.mp hxy).2)
    · rcases suppressStep_iff.mp hxy with ⟨hx, hxy'⟩
      rcases suppressStep_iff.mp hx'y with ⟨_, hx'y'⟩
      have hxx' : x = x' := eq_of_inDegree_eq_one (hchild x y hx hxy') hxy' hx'y'
      exact ih (suppressChain_iff.mpr (hxx' ▸ hux'))

theorem suppressExit_injOn_outNeighbors {D : Digraph V} {supp : V → Prop}
    (hacyc : D.IsAcyclic) (hdeg : ∀ z, supp z → D.inDegree z = 1 ∧ D.outDegree z = 1)
    (hchild : ∀ z c : V, supp z → D.Adj z c → D.inDegree c = 1)
    {a u₁ u₂ : V} (ha : ¬ supp a) (hu₁ : D.Adj a u₁) (hu₂ : D.Adj a u₂)
    (heq : suppressExit D supp hacyc hdeg u₁ = suppressExit D supp hacyc hdeg u₂) :
    u₁ = u₂ := by
  have hc₁ : suppressChain D supp u₁ (suppressExit D supp hacyc hdeg u₁).1 :=
    suppressChain_suppressExit hacyc hdeg u₁
  have hc₂ : suppressChain D supp u₂ (suppressExit D supp hacyc hdeg u₁).1 := by
    rw [heq]; exact suppressChain_suppressExit hacyc hdeg u₂
  rcases suppressChain_comparable_of_target_eq hchild hc₁ hc₂ with h12 | h21
  · rw [suppressChain_iff] at h12
    rcases ReflTransGen.cases_tail h12 with rfl | ⟨z, _, hzu₂⟩
    · rfl
    · rcases suppressStep_iff.mp hzu₂ with ⟨hz, hzu₂'⟩
      exact (not_adj_of_supp_adj hchild hz hzu₂' ha hu₂).elim
  · rw [suppressChain_iff] at h21
    rcases ReflTransGen.cases_tail h21 with rfl | ⟨z, _, hzu₁⟩
    · rfl
    · rcases suppressStep_iff.mp hzu₁ with ⟨hz, hzu₁'⟩
      exact (not_adj_of_supp_adj hchild hz hzu₁' ha hu₁).elim

theorem suppressDigraph_outDegree {D : Digraph V} {supp : V → Prop}
    [Fintype {v : V // ¬ supp v}]
    (hacyc : D.IsAcyclic) (hdeg : ∀ z, supp z → D.inDegree z = 1 ∧ D.outDegree z = 1)
    (hchild : ∀ z c : V, supp z → D.Adj z c → D.inDegree c = 1)
    (a : {v : V // ¬ supp v}) :
    (suppressDigraph D supp).outDegree a = D.outDegree a.1 := by
  classical
  rw [Digraph.outDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
  symm
  refine Finset.card_bij (fun u _ ↦ suppressExit D supp hacyc hdeg u) ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_filter] at hu ⊢
    exact ⟨Finset.mem_univ _, (suppressDigraph_adj_iff_exit hacyc hdeg).mpr ⟨u, hu.2, rfl⟩⟩
  · intro u₁ hu₁ u₂ hu₂ heq
    rw [Finset.mem_filter] at hu₁ hu₂
    exact suppressExit_injOn_outNeighbors hacyc hdeg hchild a.2 hu₁.2 hu₂.2 heq
  · intro b hb
    rw [Finset.mem_filter, suppressDigraph_adj_iff_exit hacyc hdeg] at hb
    obtain ⟨u, hau, rfl⟩ := hb.2
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hau⟩, rfl⟩

private theorem existsUnique_suppressEntry {D : Digraph V} {supp : V → Prop}
    (hacyc : D.IsAcyclic) (hdeg : ∀ z, supp z → D.inDegree z = 1 ∧ D.outDegree z = 1)
    (y : V) :
    ∃! a : {v : V // ¬ supp v},
      (¬ supp y ∧ a.1 = y) ∨ (supp y ∧ ∃ u : V, D.Adj a.1 u ∧ suppressChain D supp u y) := by
  have hwf : WellFounded (TransGen D.Adj) := by
    have : IsTrans V (TransGen D.Adj) := ⟨fun _ _ _ ↦ TransGen.trans⟩
    have : Std.Irrefl (TransGen D.Adj) := ⟨hacyc⟩
    exact Finite.wellFounded_of_trans_of_irrefl _
  have huniq : ∀ y' : V, supp y' →
      ∀ a₁ a₂ : {v : V // ¬ supp v},
        (∃ u₁ : V, D.Adj a₁.1 u₁ ∧ suppressChain D supp u₁ y') →
        (∃ u₂ : V, D.Adj a₂.1 u₂ ∧ suppressChain D supp u₂ y') → a₁ = a₂ := by
    intro y'
    induction y' using hwf.induction with
    | h w ih =>
      intro hw a₁ a₂ ⟨u₁, ha₁, hu₁⟩ ⟨u₂, ha₂, hu₂⟩
      have hind : D.inDegree w = 1 := (hdeg w hw).1
      rw [suppressChain_iff] at hu₁ hu₂
      rcases ReflTransGen.cases_tail hu₁ with rfl | ⟨z₁, hz₁, hz₁w⟩
      · rcases ReflTransGen.cases_tail hu₂ with rfl | ⟨z₂, _, hz₂w⟩
        · exact Subtype.ext (eq_of_inDegree_eq_one hind ha₁ ha₂)
        · rcases suppressStep_iff.mp hz₂w with ⟨hz₂, hz₂w'⟩
          have heq : a₁.1 = z₂ := eq_of_inDegree_eq_one hind ha₁ hz₂w'
          exact (a₁.2 (heq ▸ hz₂)).elim
      · rcases suppressStep_iff.mp hz₁w with ⟨hz₁s, hz₁w'⟩
        rcases ReflTransGen.cases_tail hu₂ with rfl | ⟨z₂, hz₂, hz₂w⟩
        · have heq : z₁ = a₂.1 := eq_of_inDegree_eq_one hind hz₁w' ha₂
          exact (a₂.2 (heq ▸ hz₁s)).elim
        · rcases suppressStep_iff.mp hz₂w with ⟨_, hz₂w'⟩
          have hz_eq : z₁ = z₂ := eq_of_inDegree_eq_one hind hz₁w' hz₂w'
          exact ih z₁ (TransGen.single hz₁w') hz₁s a₁ a₂
            ⟨u₁, ha₁, suppressChain_iff.mpr hz₁⟩
            ⟨u₂, ha₂, suppressChain_iff.mpr (hz_eq ▸ hz₂)⟩
  by_cases hy : supp y
  · have hex : ∃ a : {v : V // ¬ supp v},
        ∃ u : V, D.Adj a.1 u ∧ suppressChain D supp u y := by
      induction y using hwf.induction with
      | h w ih =>
        have hpos : 0 < D.inDegree w := by rw [(hdeg w hy).1]; exact Nat.zero_lt_one
        obtain ⟨x, hxw⟩ := Digraph.inDegree_pos_iff.mp hpos
        by_cases hx : supp x
        · obtain ⟨a, u, hau, hux⟩ := ih x (TransGen.single hxw) hx
          exact ⟨a, u, hau, hux.tail hx hxw⟩
        · exact ⟨⟨x, hx⟩, w, hxw, suppressChain_refl D supp w⟩
    obtain ⟨a, ha⟩ := hex
    refine ⟨a, .inr ⟨hy, ha⟩, fun a' ha' ↦ ?_⟩
    rcases ha' with ⟨hny, _⟩ | ⟨_, ha''⟩
    · exact (hny hy).elim
    · exact (huniq y hy a a' ha ha'').symm
  · refine ⟨⟨y, hy⟩, .inl ⟨hy, rfl⟩, fun a' ha' ↦ ?_⟩
    rcases ha' with ⟨_, ha''⟩ | ⟨hy', _⟩
    · exact Subtype.ext ha''
    · exact (hy hy').elim

private noncomputable def suppressEntry {D : Digraph V} {supp : V → Prop}
    (hacyc : D.IsAcyclic) (hdeg : ∀ z, supp z → D.inDegree z = 1 ∧ D.outDegree z = 1)
    (y : V) : {v : V // ¬ supp v} :=
  Classical.choose (existsUnique_suppressEntry hacyc hdeg y).exists

private theorem suppressEntry_spec {D : Digraph V} {supp : V → Prop}
    (hacyc : D.IsAcyclic) (hdeg : ∀ z, supp z → D.inDegree z = 1 ∧ D.outDegree z = 1)
    (y : V) :
    (¬ supp y ∧ (suppressEntry hacyc hdeg y).1 = y) ∨
      (supp y ∧ ∃ u : V, D.Adj (suppressEntry hacyc hdeg y).1 u ∧ suppressChain D supp u y) :=
  Classical.choose_spec (existsUnique_suppressEntry hacyc hdeg y).exists

private theorem suppressEntry_eq_of_supp {D : Digraph V} {supp : V → Prop}
    (hacyc : D.IsAcyclic) (hdeg : ∀ z, supp z → D.inDegree z = 1 ∧ D.outDegree z = 1)
    {y : V} (hy : supp y) {a : {v : V // ¬ supp v}} {u : V}
    (hau : D.Adj a.1 u) (huy : suppressChain D supp u y) :
    suppressEntry hacyc hdeg y = a :=
  (existsUnique_suppressEntry hacyc hdeg y).unique
    (suppressEntry_spec hacyc hdeg y) (.inr ⟨hy, u, hau, huy⟩)

theorem suppressDigraph_inDegree {D : Digraph V} {supp : V → Prop}
    [Fintype {v : V // ¬ supp v}]
    (hacyc : D.IsAcyclic) (hdeg : ∀ z, supp z → D.inDegree z = 1 ∧ D.outDegree z = 1)
    (hchild : ∀ z c : V, supp z → D.Adj z c → D.inDegree c = 1)
    (b : {v : V // ¬ supp v}) :
    (suppressDigraph D supp).inDegree b = D.inDegree b.1 := by
  classical
  rw [Digraph.inDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]
  symm
  refine Finset.card_bij (fun y _ ↦ suppressEntry hacyc hdeg y) ?_ ?_ ?_
  · intro y hy
    rw [Finset.mem_filter] at hy ⊢
    refine ⟨Finset.mem_univ _, suppressDigraph_adj_iff.mpr ?_⟩
    rcases suppressEntry_spec hacyc hdeg y with ⟨_, heq⟩ | ⟨hys, u, hau, huy⟩
    · exact ⟨b.1, heq.symm ▸ hy.2, suppressChain_refl D supp b.1⟩
    · exact ⟨u, hau, huy.tail hys hy.2⟩
  · intro y₁ hy₁ y₂ hy₂ heq
    rw [Finset.mem_filter] at hy₁ hy₂
    by_cases h₁ : supp y₁
    · exact eq_of_inDegree_eq_one (hchild y₁ b.1 h₁ hy₁.2) hy₁.2 hy₂.2
    · by_cases h₂ : supp y₂
      · exact eq_of_inDegree_eq_one (hchild y₂ b.1 h₂ hy₂.2) hy₁.2 hy₂.2
      · have e₁ : (suppressEntry hacyc hdeg y₁).1 = y₁ := by
          rcases suppressEntry_spec hacyc hdeg y₁ with ⟨_, heq₁⟩ | ⟨h1s, _⟩
          · exact heq₁
          · exact (h₁ h1s).elim
        have e₂ : (suppressEntry hacyc hdeg y₂).1 = y₂ := by
          rcases suppressEntry_spec hacyc hdeg y₂ with ⟨_, heq₂⟩ | ⟨h2s, _⟩
          · exact heq₂
          · exact (h₂ h2s).elim
        exact e₁.symm.trans ((congrArg Subtype.val heq).trans e₂)
  · intro a ha
    rw [Finset.mem_filter, suppressDigraph_adj_iff] at ha
    obtain ⟨u, hau, hub⟩ := ha.2
    rw [suppressChain_iff] at hub
    rcases ReflTransGen.cases_tail hub with rfl | ⟨y, huy, hyb⟩
    · refine ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hau⟩, ?_⟩
      exact (existsUnique_suppressEntry hacyc hdeg a.1).unique
        (suppressEntry_spec hacyc hdeg a.1) (.inl ⟨a.2, rfl⟩)
    · rcases suppressStep_iff.mp hyb with ⟨hys, hyb'⟩
      exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyb'⟩,
        suppressEntry_eq_of_supp hacyc hdeg hys hau (suppressChain_iff.mpr huy)⟩

theorem suppressDigraph_inDegree_one_of_child_supp {D : Digraph V} {supp : V → Prop}
    [Fintype {v : V // ¬ supp v}]
    (hacyc : D.IsAcyclic) (hdeg : ∀ z, supp z → D.inDegree z = 1 ∧ D.outDegree z = 1)
    (hchild : ∀ z c : V, supp z → D.Adj z c → D.inDegree c = 1)
    {u : V} (hu : supp u) :
    (suppressDigraph D supp).inDegree (suppressExit D supp hacyc hdeg u) = 1 := by
  let b := suppressExit D supp hacyc hdeg u
  have hchain : suppressChain D supp u b.1 := suppressChain_suppressExit hacyc hdeg u
  rw [suppressChain_iff] at hchain
  rcases ReflTransGen.cases_tail hchain with heq | ⟨z, _, hzb⟩
  · exact (b.2 (heq ▸ hu)).elim
  · rcases suppressStep_iff.mp hzb with ⟨hz, hzb'⟩
    rw [suppressDigraph_inDegree hacyc hdeg hchild b]
    exact hchild z b.1 hz hzb'

end ChildCondition
end FiniteAcyclic
end GeneralSuppression

/-! ### 2. Lifting Pre-Networks to `BinaryPhylogeneticNetwork` -/

section NetworkSuppression

theorem not_supp_of_outDegree_eq_zero {V : Type*} [Fintype V]
    {D : Digraph V} {supp : V → Prop}
    (hsupp_iff : ∀ v : V, supp v ↔ D.inDegree v = 1 ∧ D.outDegree v = 1)
    {v : V} (hv : D.outDegree v = 0) : ¬ supp v := by
  intro hs
  have h1 := ((hsupp_iff v).mp hs).2
  omega

/-- Lift a finite acyclic pre-network `D` with `(1, 1)`-nodes satisfying `hchild` to a
`BinaryPhylogeneticNetwork` on `{v : V // ¬ supp v}` by suppressing all `supp` vertices. -/
noncomputable def suppressNetwork {V L : Type*} [Fintype V] [Fintype L]
    (D : Digraph V) (hacyc : D.IsAcyclic) (root : V)
    (supp : V → Prop) [Fintype {v : V // ¬ supp v}]
    (hroot_not_supp : ¬ supp root) (hroot_in : D.inDegree root = 0)
    (hroot_out : D.outDegree root = 1)
    (leafEquiv : {v : V // D.outDegree v = 0} ≃ L)
    (hdeg_dich : ∀ v : V,
      v = root ∨
      (D.outDegree v = 0 ∧ D.inDegree v = 1) ∨
      (D.inDegree v = 1 ∧ D.outDegree v = 2) ∨
      (D.inDegree v = 2 ∧ D.outDegree v = 1) ∨
      (D.inDegree v = 1 ∧ D.outDegree v = 1))
    (hsupp_iff : ∀ v : V, supp v ↔ D.inDegree v = 1 ∧ D.outDegree v = 1)
    (hchild : ∀ z c : V, supp z → D.Adj z c → D.inDegree c = 1) :
    BinaryPhylogeneticNetwork {v : V // ¬ supp v} L :=
  have hdeg : ∀ z, supp z → D.inDegree z = 1 ∧ D.outDegree z = 1 :=
    fun z hz ↦ (hsupp_iff z).mp hz
  { digraph := suppressDigraph D supp
    acyclic := suppressDigraph_isAcyclic hacyc
    root := ⟨root, hroot_not_supp⟩
    root_inDegree := by
      rw [suppressDigraph_inDegree hacyc hdeg hchild ⟨root, hroot_not_supp⟩]
      exact hroot_in
    root_outDegree := by
      rw [suppressDigraph_outDegree hacyc hdeg hchild ⟨root, hroot_not_supp⟩]
      exact hroot_out
    leafEquiv :=
      { toFun := fun ⟨v, hv⟩ ↦ leafEquiv ⟨v.1, by
          rwa [← suppressDigraph_outDegree hacyc hdeg hchild v]⟩
        invFun := fun a ↦
          let x := leafEquiv.symm a
          ⟨⟨x.1, not_supp_of_outDegree_eq_zero hsupp_iff x.2⟩, by
            rw [suppressDigraph_outDegree hacyc hdeg hchild]; exact x.2⟩
        left_inv := fun ⟨v, hv⟩ ↦ by
          dsimp only
          apply Subtype.ext
          apply Subtype.ext
          dsimp only
          exact congrArg Subtype.val (leafEquiv.symm_apply_apply _)
        right_inv := fun a ↦ by
          dsimp only
          have hsub : (⟨(leafEquiv.symm a).1, _⟩ : {v : V // D.outDegree v = 0}) =
              leafEquiv.symm a := Subtype.ext rfl
          rw [hsub]
          exact leafEquiv.apply_symm_apply a }
    vertex_deg_dichotomy := fun v ↦ by
      rcases hdeg_dich v.1 with hrt | h0 | h12 | h21 | h11
      · exact .inl (Subtype.ext hrt)
      · rw [← suppressDigraph_outDegree hacyc hdeg hchild v,
            ← suppressDigraph_inDegree hacyc hdeg hchild v] at h0
        exact .inr (.inl h0)
      · rw [← suppressDigraph_inDegree hacyc hdeg hchild v,
            ← suppressDigraph_outDegree hacyc hdeg hchild v] at h12
        exact .inr (.inr (.inl h12))
      · rw [← suppressDigraph_inDegree hacyc hdeg hchild v,
            ← suppressDigraph_outDegree hacyc hdeg hchild v] at h21
        exact .inr (.inr (.inr h21))
      · exact (v.2 ((hsupp_iff v.1).mpr h11)).elim }

section NetworkAPI
variable {V L : Type*} [Fintype V] [Fintype L]
variable {D : Digraph V} {hacyc : D.IsAcyclic} {root : V}
variable {supp : V → Prop} [Fintype {v : V // ¬ supp v}]
variable {hroot_not_supp : ¬ supp root} {hroot_in : D.inDegree root = 0}
variable {hroot_out : D.outDegree root = 1}
variable {leafEquiv : {v : V // D.outDegree v = 0} ≃ L}
variable {hdeg_dich : ∀ v : V,
  v = root ∨
  (D.outDegree v = 0 ∧ D.inDegree v = 1) ∨
  (D.inDegree v = 1 ∧ D.outDegree v = 2) ∨
  (D.inDegree v = 2 ∧ D.outDegree v = 1) ∨
  (D.inDegree v = 1 ∧ D.outDegree v = 1)}
variable {hsupp_iff : ∀ v : V, supp v ↔ D.inDegree v = 1 ∧ D.outDegree v = 1}
variable {hchild : ∀ z c : V, supp z → D.Adj z c → D.inDegree c = 1}

@[simp]
theorem suppressNetwork_digraph :
    (suppressNetwork D hacyc root supp hroot_not_supp hroot_in hroot_out leafEquiv
      hdeg_dich hsupp_iff hchild).digraph = suppressDigraph D supp := by
  rfl

@[simp]
theorem suppressNetwork_root :
    (suppressNetwork D hacyc root supp hroot_not_supp hroot_in hroot_out leafEquiv
      hdeg_dich hsupp_iff hchild).root = ⟨root, hroot_not_supp⟩ := by
  rfl

@[simp]
theorem suppressNetwork_leafOf (a : L) :
    (suppressNetwork D hacyc root supp hroot_not_supp hroot_in hroot_out leafEquiv
      hdeg_dich hsupp_iff hchild).leafOf a =
      ⟨(leafEquiv.symm a).1,
        not_supp_of_outDegree_eq_zero hsupp_iff (leafEquiv.symm a).2⟩ := by
  rw [BinaryPhylogeneticNetwork.leafOf_def]
  rfl

theorem suppressNetwork_isLeaf_iff {v : {v : V // ¬ supp v}} :
    (suppressNetwork D hacyc root supp hroot_not_supp hroot_in hroot_out leafEquiv
      hdeg_dich hsupp_iff hchild).IsLeaf v ↔ D.outDegree v.1 = 0 := by
  have hdeg : ∀ z, supp z → D.inDegree z = 1 ∧ D.outDegree z = 1 :=
    fun z hz ↦ (hsupp_iff z).mp hz
  rw [BinaryPhylogeneticNetwork.isLeaf_iff, suppressNetwork_digraph,
    suppressDigraph_outDegree hacyc hdeg hchild v]

theorem suppressNetwork_isTreeNode_iff {v : {v : V // ¬ supp v}} :
    (suppressNetwork D hacyc root supp hroot_not_supp hroot_in hroot_out leafEquiv
      hdeg_dich hsupp_iff hchild).IsTreeNode v ↔
      D.inDegree v.1 = 1 ∧ D.outDegree v.1 = 2 := by
  have hdeg : ∀ z, supp z → D.inDegree z = 1 ∧ D.outDegree z = 1 :=
    fun z hz ↦ (hsupp_iff z).mp hz
  rw [BinaryPhylogeneticNetwork.isTreeNode_iff, suppressNetwork_digraph,
    suppressDigraph_inDegree hacyc hdeg hchild v,
    suppressDigraph_outDegree hacyc hdeg hchild v]

theorem suppressNetwork_isReticNode_iff {v : {v : V // ¬ supp v}} :
    (suppressNetwork D hacyc root supp hroot_not_supp hroot_in hroot_out leafEquiv
      hdeg_dich hsupp_iff hchild).IsReticNode v ↔
      D.inDegree v.1 = 2 ∧ D.outDegree v.1 = 1 := by
  have hdeg : ∀ z, supp z → D.inDegree z = 1 ∧ D.outDegree z = 1 :=
    fun z hz ↦ (hsupp_iff z).mp hz
  rw [BinaryPhylogeneticNetwork.isReticNode_iff, suppressNetwork_digraph,
    suppressDigraph_inDegree hacyc hdeg hchild v,
    suppressDigraph_outDegree hacyc hdeg hchild v]

theorem suppressNetwork_reticCount :
    (suppressNetwork D hacyc root supp hroot_not_supp hroot_in hroot_out leafEquiv
      hdeg_dich hsupp_iff hchild).reticCount =
      (@Finset.filter V (fun v ↦ D.inDegree v = 2 ∧ D.outDegree v = 1)
        (Classical.decPred _) Finset.univ).card := by
  classical
  let sV : Finset V := Finset.univ.filter (fun v ↦ D.inDegree v = 2 ∧ D.outDegree v = 1)
  have hcongr : (@Finset.filter V (fun v ↦ D.inDegree v = 2 ∧ D.outDegree v = 1)
      (Classical.decPred _) Finset.univ).card = sV.card := by convert rfl
  rw [BinaryPhylogeneticNetwork.reticCount_def, hcongr]
  refine Finset.card_bij (fun v _ ↦ v.1) ?_ ?_ ?_
  · intro v hv
    rw [Finset.mem_filter] at hv ⊢
    exact ⟨Finset.mem_univ _, suppressNetwork_isReticNode_iff.mp hv.2⟩
  · intro _ _ _ _ h
    exact Subtype.ext h
  · intro u hu
    rw [Finset.mem_filter] at hu
    have hnot : ¬ supp u := by
      intro hs
      have h1 := ((hsupp_iff u).mp hs).1
      omega
    refine ⟨⟨u, hnot⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    exact suppressNetwork_isReticNode_iff.mpr hu.2

theorem suppressNetwork_isTreeChild
    (htc : ∀ a : V, ¬ supp a → D.outDegree a ≠ 0 → ∃ u : V, D.Adj a u ∧ D.inDegree u = 1) :
    (suppressNetwork D hacyc root supp hroot_not_supp hroot_in hroot_out leafEquiv
      hdeg_dich hsupp_iff hchild).IsTreeChild := by
  have hdeg : ∀ z, supp z → D.inDegree z = 1 ∧ D.outDegree z = 1 :=
    fun z hz ↦ (hsupp_iff z).mp hz
  rw [BinaryPhylogeneticNetwork.isTreeChild_def]
  intro a ha
  rw [suppressNetwork_isLeaf_iff] at ha
  obtain ⟨u, hau, hu_in⟩ := htc a.1 a.2 ha
  by_cases hu : supp u
  · refine ⟨suppressExit D supp hacyc hdeg u, ?_, ?_⟩
    · rw [suppressNetwork_digraph, suppressDigraph_adj_iff_exit hacyc hdeg]
      exact ⟨u, hau, rfl⟩
    · intro hr
      rw [BinaryPhylogeneticNetwork.isReticNode_iff, suppressNetwork_digraph,
        suppressDigraph_inDegree_one_of_child_supp hacyc hdeg hchild hu] at hr
      omega
  · refine ⟨⟨u, hu⟩, ?_, ?_⟩
    · rw [suppressNetwork_digraph]
      exact suppressDigraph_adj_of_not_supp hau
    · intro hr
      rw [suppressNetwork_isReticNode_iff] at hr
      dsimp only at hr
      omega

end NetworkAPI
end NetworkSuppression

end Papers.arxiv_2609_04979
