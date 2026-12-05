module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Scheder, Johannes Tantow, "Solving
   Stackelberg Vertex Cover on trees using split and join", arXiv:2607.16078,
   https://arxiv.org/abs/2607.16078. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16078.LinearProgram
public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Algorithms.Lean.Simplex.LinearProgram
public import Mathlib.Data.NNRat.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.NNRat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear-Time Tree Min-VC DP and Constant-`|P|` Solver (`lem:opt-time`)

This module formalizes Lemma `lem:opt-time` (Section 3, lines 745–756) of Dominik Scheder and
Johannes Tantow, *Solving Stackelberg Vertex Cover on trees using split and join*
(`arXiv:2607.16078`): computing `opt(T, w, C)` in linear time `O_{|P|}(|V|)` on any tree `T`
with a constant number of priceable vertices, using a linear-time bottom-up tree vertex-cover
dynamic program (`RootedTree.treeMinVC`) and Bland's simplex method
(`Cslib.Algorithms.Lean.Simplex`) instrumented in `Cslib.Algorithms.Lean.TimeM ℕ`.

## Main definitions

* `Papers.arxiv_2607_16078.RootedTree`: inductive rooted tree with `IsRootingOf` bridge to
  `SimpleGraph`.
* `Papers.arxiv_2607_16078.RootedTree.treeMinVC`: linear-time `TimeM ℕ` minimum vertex cover DP.
* `Papers.arxiv_2607_16078.solveConstantPriceable`: executable `TimeM ℕ` solver for constant
  `|P|` on rooted trees.

## Main results

* `Papers.arxiv_2607_16078.RootedTree.treeMinVC_correct` & `treeMinVC_time_le`.
* `Papers.arxiv_2607_16078.solveConstantPriceable_correct` &
  `Papers.arxiv_2607_16078.solveConstantPriceable_time_le` (`lem:opt-time`).
-/

public section

namespace Papers.arxiv_2607_16078

open scoped ENNReal NNReal NNRat BigOperators
open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.Simplex

/-! ### Rooted Trees, Linear-Time Tree Min-VC DP, and Lemma `lem:opt-time` -/

section TreeMinVCAndOptTime

/-- Explicit rooted tree over vertex type `V`, used for executable `TimeM ℕ` bottom-up dynamic
programming (Sections 3 and 5). -/
inductive RootedTree (V : Type*)
  | node (root : V) (children : List (RootedTree V))

namespace RootedTree

variable {V : Type*}

/-- Number of nodes in a `RootedTree`. -/
def size : RootedTree V → ℕ
  | .node _ cs => 1 + sizeList cs
where
  sizeList : List (RootedTree V) → ℕ
  | [] => 0
  | t :: ts => size t + sizeList ts

/-- Preorder list of all vertices in a `RootedTree`. -/
def verts : RootedTree V → List V
  | .node r cs => r :: vertsList cs
where
  vertsList : List (RootedTree V) → List V
  | [] => []
  | t :: ts => verts t ++ vertsList ts

/-- Root vertex of a `RootedTree`. -/
def root : RootedTree V → V
  | .node r _ => r

@[simp] theorem root_node (r : V) (cs : List (RootedTree V)) : (node r cs).root = r := by rfl

theorem verts_node (r : V) (cs : List (RootedTree V)) :
    (node r cs).verts = r :: cs.flatMap RootedTree.verts := by
  change r :: verts.vertsList cs = r :: cs.flatMap RootedTree.verts; congr 1
  induction cs with | nil => rfl | cons d rest ih => simp [verts.vertsList, ih]

theorem size_node (r : V) (cs : List (RootedTree V)) :
    (node r cs).size = 1 + (cs.map RootedTree.size).sum := by
  change 1 + size.sizeList cs = 1 + (cs.map RootedTree.size).sum; congr 1
  induction cs with | nil => rfl | cons d rest ih => simp [size.sizeList, ih]

/-- Structural induction principle for `RootedTree V`. -/
theorem recOn' {P : RootedTree V → Prop}
    (h : ∀ r cs, (∀ c ∈ cs, P c) → P (.node r cs)) : ∀ t, P t
  | .node r cs => h r cs (recList h cs)
where
  recList {P : RootedTree V → Prop}
      (h : ∀ r cs, (∀ c ∈ cs, P c) → P (.node r cs)) :
      ∀ cs : List (RootedTree V), ∀ c ∈ cs, P c
  | [], _, hc => nomatch hc
  | d :: ds, c, hc => by
    rcases List.mem_cons.mp hc with heq | hrest
    · rw [heq]; exact recOn' h d
    · exact recList h ds c hrest

/-- Undirected parent–child adjacency relation of a `RootedTree`. -/
def AdjRel : RootedTree V → V → V → Prop
  | .node r cs, a, b => adjList r cs a b
where
  adjList (r : V) : List (RootedTree V) → V → V → Prop
  | [], _, _ => False
  | t :: ts, a, b =>
      ((a = r ∧ b = t.root) ∨ (a = t.root ∧ b = r)) ∨ AdjRel t a b ∨ adjList r ts a b

theorem adjRel_node_iff (r : V) (cs : List (RootedTree V)) (a b : V) :
    (node r cs).AdjRel a b ↔
      (∃ t ∈ cs, (a = r ∧ b = t.root) ∨ (a = t.root ∧ b = r)) ∨
      (∃ t ∈ cs, t.AdjRel a b) := by
  change AdjRel.adjList r cs a b ↔ _
  induction cs with
  | nil => simp [AdjRel.adjList]
  | cons t ts ih =>
    simp only [AdjRel.adjList, ih, List.mem_cons, or_and_right, exists_or, exists_eq_left]
    constructor
    · rintro (h | h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
    · rintro ((h | h) | (h | h))
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))

theorem length_verts (t : RootedTree V) : t.verts.length = t.size := by
  refine recOn' (P := fun t => t.verts.length = t.size) (fun r cs ih => ?_) t
  simp only [verts, size, List.length_cons]
  suffices h : (verts.vertsList cs).length = size.sizeList cs by omega
  induction cs with
  | nil => rfl
  | cons c rest ihrest =>
    simp only [verts.vertsList, size.sizeList, List.length_append]
    rw [ih c List.mem_cons_self, ihrest fun d hd => ih d (List.mem_cons_of_mem _ hd)]

/-- A `RootedTree V` faithfully roots `T : SimpleGraph V` when its vertices form a duplicate-free
enumeration of `V` and its parent–child relation matches `T.Adj`. -/
structure IsRootingOf (T : SimpleGraph V) (t : RootedTree V) : Prop where
  nodup : t.verts.Nodup
  mem_all : ∀ v : V, v ∈ t.verts
  adj_iff : ∀ a b : V, t.AdjRel a b ↔ T.Adj a b

/-- Every child subtree in a `Nodup` rooted tree has `Nodup` vertices and is disjoint from the
root and from sibling subtrees. -/
private lemma nodup_vertsList_cons {t : RootedTree V} {ts : List (RootedTree V)}
    (h : (verts.vertsList (t :: ts)).Nodup) :
    t.verts.Nodup ∧ (verts.vertsList ts).Nodup ∧
      ∀ v, v ∈ t.verts → v ∉ verts.vertsList ts := by
  simp only [verts.vertsList, List.nodup_append] at h
  exact ⟨h.1, h.2.1, fun v hv hts => h.2.2 v hv v hts rfl⟩

theorem root_mem_verts : ∀ t : RootedTree V, t.root ∈ t.verts
  | .node _ _ => List.mem_cons_self

theorem mem_verts_of_adjRel {t : RootedTree V} {a b : V} (h : t.AdjRel a b) :
    a ∈ t.verts ∧ b ∈ t.verts := by
  refine (recOn' (P := fun t => ∀ a b, t.AdjRel a b → a ∈ t.verts ∧ b ∈ t.verts)
    (fun r cs ih a b h => ?_) t) a b h
  have hsub : ∀ c ∈ cs, ∀ v ∈ c.verts, v ∈ verts.vertsList cs := by
    intro c hc v hv
    clear ih h
    induction cs with
    | nil => cases hc
    | cons d rest ihrest =>
      simp only [verts.vertsList, List.mem_append]
      rcases List.mem_cons.mp hc with rfl | hrest
      · exact Or.inl hv
      · exact Or.inr (ihrest hrest)
  rw [adjRel_node_iff] at h
  rcases h with ⟨c, hc, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨c, hc, hadj⟩
  · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ (hsub c hc _ (root_mem_verts c))⟩
  · exact ⟨List.mem_cons_of_mem _ (hsub c hc _ (root_mem_verts c)), List.mem_cons_self⟩
  · obtain ⟨ha, hb⟩ := ih c hc a b hadj
    exact ⟨List.mem_cons_of_mem _ (hsub c hc _ ha), List.mem_cons_of_mem _ (hsub c hc _ hb)⟩

/-- Executable linear-time bottom-up tree minimum-weight vertex cover DP in `TimeM ℕ`:
for a rooted tree `t` and weight function `c : V → β` (`[AddCommMonoid β] [LinearOrder β]`),
returns `(incCost, excCost)`, the minimum vertex cover weights when the root is included vs.
excluded. -/
def treeMinVC {β : Type*} [AddCommMonoid β] [LinearOrder β]
    (c : V → β) : RootedTree V → TimeM ℕ (β × β)
  | .node r cs => do
    TimeM.tick 1
    let res ← foldChildren cs
    pure (c r + res.1, res.2)
where
  foldChildren : List (RootedTree V) → TimeM ℕ (β × β)
  | [] => pure (0, 0)
  | t :: ts => do
    let resT ← treeMinVC c t
    let resR ← foldChildren ts
    TimeM.tick 1
    pure (min resT.1 resT.2 + resR.1, resT.1 + resR.2)

/-- Time complexity of `treeMinVC`: strictly linear, at most `2 * t.size` steps. -/
theorem treeMinVC_time_le {β : Type*} [AddCommMonoid β] [LinearOrder β]
    (c : V → β) (t : RootedTree V) :
    (treeMinVC c t).time ≤ 2 * t.size := by
  have htight : ∀ t : RootedTree V, (treeMinVC c t).time + 1 ≤ 2 * t.size := by
    refine recOn' (P := fun t => (treeMinVC c t).time + 1 ≤ 2 * t.size) (fun r cs ih => ?_)
    simp only [treeMinVC, size, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
    suffices h : (treeMinVC.foldChildren c cs).time ≤ 2 * size.sizeList cs by omega
    induction cs with
    | nil => simp [treeMinVC.foldChildren, size.sizeList, TimeM.time_pure]
    | cons d rest ihrest =>
      simp only [treeMinVC.foldChildren, size.sizeList, TimeM.time_bind, TimeM.time_tick,
        TimeM.time_pure, add_zero]
      have hd := ih d List.mem_cons_self
      have hr := ihrest fun e he => ih e (List.mem_cons_of_mem _ he)
      omega
  have := htight t
  omega

/-- Helper: lower-bounding the sum of two conditional infima in `ℝ≥0∞`. -/
private lemma le_add_iInf₂ {α β : Type*} {P : α → Prop} {Q : β → Prop}
    {f : α → ℝ≥0∞} {g : β → ℝ≥0∞} {z : ℝ≥0∞}
    (h : ∀ a, P a → ∀ b, Q b → z ≤ f a + g b) :
    z ≤ (⨅ a, ⨅ (_ : P a), f a) + (⨅ b, ⨅ (_ : Q b), g b) := by
  by_cases hP : ∃ a, P a
  · by_cases hQ : ∃ b, Q b
    · obtain ⟨a₀, ha₀⟩ := hP
      obtain ⟨b₀, hb₀⟩ := hQ
      have h1 : (⨅ a, ⨅ (_ : P a), f a) + (⨅ b, ⨅ (_ : Q b), g b) =
          ⨅ a : {a // P a}, ⨅ b : {b // Q b}, (f a.1 + g b.1) := by
        have : Nonempty {a // P a} := ⟨⟨a₀, ha₀⟩⟩
        have : Nonempty {b // Q b} := ⟨⟨b₀, hb₀⟩⟩
        rw [iInf_subtype', iInf_subtype', ENNReal.iInf_add]
        refine iInf_congr fun a => ENNReal.add_iInf
      rw [h1]
      exact le_iInf fun a => le_iInf fun b => h a.1 a.2 b.1 b.2
    · push Not at hQ
      have : (⨅ b, ⨅ (_ : Q b), g b) = ⊤ := by simp [hQ]
      rw [this, add_top]; exact le_top
  · push Not at hP
    have : (⨅ a, ⨅ (_ : P a), f a) = ⊤ := by simp [hP]
    rw [this, top_add]; exact le_top

private lemma mem_vertsList_of_mem {V : Type*} {d : RootedTree V} {ds : List (RootedTree V)}
    (hd : d ∈ ds) {v : V} (hv : v ∈ d.verts) : v ∈ verts.vertsList ds := by
  induction ds with
  | nil => cases hd
  | cons x rest ih =>
    simp only [verts.vertsList, List.mem_append]
    rcases List.mem_cons.mp hd with rfl | hrest
    · exact Or.inl hv
    · exact Or.inr (ih hrest)

/-- Exact specification of `treeMinVC` on `ℝ≥0` weights (via `WithTop ℝ≥0 = ℝ≥0∞`):
the first component equals the minimum vertex-cover weight over covers of `t` containing `root t`,
and the second equals the minimum over covers excluding `root t`. -/
private def IsSubtreeVC (t : RootedTree V) (X : Finset V) : Prop :=
  ∀ a b, t.AdjRel a b → a ∈ X ∨ b ∈ X

private lemma treeMinVC_spec_aux [DecidableEq V] (c : V → ℝ≥0∞) :
    ∀ t : RootedTree V, t.verts.Nodup →
      (treeMinVC c t).ret.1 =
        (⨅ (X : Finset V) (_ : X ⊆ t.verts.toFinset ∧ IsSubtreeVC t X ∧ t.root ∈ X),
          vcWeight c X) ∧
      (treeMinVC c t).ret.2 =
        (⨅ (X : Finset V) (_ : X ⊆ t.verts.toFinset ∧ IsSubtreeVC t X ∧ t.root ∉ X),
          vcWeight c X) := by
  refine recOn' (fun r cs ih hnodup => ?_)
  simp only [verts, List.nodup_cons] at hnodup
  obtain ⟨hrNotCs, hcsNodup⟩ := hnodup
  have hcsIH : ∀ d ∈ cs,
      (treeMinVC c d).ret.1 =
        (⨅ (X : Finset V) (_ : X ⊆ d.verts.toFinset ∧ IsSubtreeVC d X ∧ d.root ∈ X),
          vcWeight c X) ∧
      (treeMinVC c d).ret.2 =
        (⨅ (X : Finset V) (_ : X ⊆ d.verts.toFinset ∧ IsSubtreeVC d X ∧ d.root ∉ X),
          vcWeight c X) := by
    intro d hd
    have hdNodup : d.verts.Nodup := by
      clear hrNotCs ih
      induction cs with
      | nil => cases hd
      | cons x rest ihrest =>
        obtain ⟨hxN, hrestN, _⟩ := nodup_vertsList_cons hcsNodup
        rcases List.mem_cons.mp hd with rfl | hrest
        · exact hxN
        · exact ihrest hrestN hrest
    exact ih d hd hdNodup
  have hfold : ∀ (ds : List (RootedTree V)), (verts.vertsList ds).Nodup →
      (∀ d ∈ ds,
        (treeMinVC c d).ret.1 =
          (⨅ (X : Finset V) (_ : X ⊆ d.verts.toFinset ∧ IsSubtreeVC d X ∧ d.root ∈ X),
            vcWeight c X) ∧
        (treeMinVC c d).ret.2 =
          (⨅ (X : Finset V) (_ : X ⊆ d.verts.toFinset ∧ IsSubtreeVC d X ∧ d.root ∉ X),
            vcWeight c X)) →
      (treeMinVC.foldChildren c ds).ret.1 =
        (⨅ (X : Finset V) (_ : X ⊆ (verts.vertsList ds).toFinset ∧
            ∀ d ∈ ds, IsSubtreeVC d X), vcWeight c X) ∧
      (treeMinVC.foldChildren c ds).ret.2 =
        (⨅ (X : Finset V) (_ : X ⊆ (verts.vertsList ds).toFinset ∧
            (∀ d ∈ ds, IsSubtreeVC d X) ∧ ∀ d ∈ ds, d.root ∈ X), vcWeight c X) := by
    intro ds hdsNodup hdsIH
    induction ds with
    | nil =>
      simp only [treeMinVC.foldChildren, verts.vertsList, List.toFinset_nil,
        Finset.subset_empty, List.not_mem_nil, false_implies, TimeM.ret_pure]
      constructor
      · apply le_antisymm
        · exact le_iInf fun X => le_iInf fun hX => by rw [hX.1]; simp [vcWeight_eq_sum]
        · exact (iInf₂_le (∅ : Finset V) ⟨rfl, fun _ => trivial⟩).trans (by simp [vcWeight_eq_sum])
      · apply le_antisymm
        · exact le_iInf fun X => le_iInf fun hX => by rw [hX.1]; simp [vcWeight_eq_sum]
        · exact (iInf₂_le (∅ : Finset V) ⟨rfl, fun _ => trivial, fun _ => trivial⟩).trans
            (by simp [vcWeight_eq_sum])
    | cons d rest ihrest =>
      obtain ⟨_, hrestNodup, hdisj⟩ := nodup_vertsList_cons hdsNodup
      obtain ⟨hd1, hd2⟩ := hdsIH d List.mem_cons_self
      obtain ⟨hr1, hr2⟩ := ihrest hrestNodup fun x hx => hdsIH x (List.mem_cons_of_mem _ hx)
      simp only [treeMinVC.foldChildren, TimeM.ret_bind, TimeM.ret_pure]
      have hdisjF : Disjoint d.verts.toFinset (verts.vertsList rest).toFinset := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        exact hdisj v (List.mem_toFinset.mp hv1) (List.mem_toFinset.mp hv2)
      have hunionF : (verts.vertsList (d :: rest)).toFinset =
          d.verts.toFinset ∪ (verts.vertsList rest).toFinset := by
        simp [verts.vertsList]
      have hmin_d : min (treeMinVC c d).ret.1 (treeMinVC c d).ret.2 =
          ⨅ (X : Finset V) (_ : X ⊆ d.verts.toFinset ∧ IsSubtreeVC d X), vcWeight c X := by
        rw [hd1, hd2]
        apply le_antisymm
        · refine le_iInf fun X => le_iInf fun ⟨hXsub, hXvc⟩ => ?_
          by_cases hrt : d.root ∈ X
          · exact (min_le_left _ _).trans (iInf₂_le X ⟨hXsub, hXvc, hrt⟩)
          · exact (min_le_right _ _).trans (iInf₂_le X ⟨hXsub, hXvc, hrt⟩)
        · refine le_min ?_ ?_ <;>
            (refine le_iInf fun X => le_iInf fun ⟨hXsub, hXvc, _⟩ => iInf₂_le X ⟨hXsub, hXvc⟩)
      constructor
      · rw [hmin_d, hr1]
        apply le_antisymm
        · refine le_iInf fun X => le_iInf fun ⟨hXsub, hXvc⟩ => ?_
          let X₁ := X ∩ d.verts.toFinset
          let X₂ := X ∩ (verts.vertsList rest).toFinset
          have hXeq : X = X₁ ∪ X₂ := by
            ext v; simp only [X₁, X₂, Finset.mem_union, Finset.mem_inter]
            constructor
            · intro hv
              rcases Finset.mem_union.mp (hunionF ▸ hXsub hv) with h1 | h2
              · exact Or.inl ⟨hv, h1⟩
              · exact Or.inr ⟨hv, h2⟩
            · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
          have hXdisj : Disjoint X₁ X₂ :=
            Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisjF
          have hX₁vc : IsSubtreeVC d X₁ := fun a b hab => by
            obtain ⟨ha, hb⟩ := mem_verts_of_adjRel hab
            rcases hXvc d List.mem_cons_self a b hab with haX | hbX
            · exact Or.inl (Finset.mem_inter.mpr ⟨haX, List.mem_toFinset.mpr ha⟩)
            · exact Or.inr (Finset.mem_inter.mpr ⟨hbX, List.mem_toFinset.mpr hb⟩)
          have hX₂vc : ∀ e ∈ rest, IsSubtreeVC e X₂ := fun e he a b hab => by
            obtain ⟨ha, hb⟩ := mem_verts_of_adjRel hab
            rcases hXvc e (List.mem_cons_of_mem _ he) a b hab with haX | hbX
            · exact Or.inl (Finset.mem_inter.mpr
                ⟨haX, List.mem_toFinset.mpr (mem_vertsList_of_mem he ha)⟩)
            · exact Or.inr (Finset.mem_inter.mpr
                ⟨hbX, List.mem_toFinset.mpr (mem_vertsList_of_mem he hb)⟩)
          have hwt : vcWeight c X = vcWeight c X₁ + vcWeight c X₂ := by
            rw [hXeq, vcWeight_eq_sum, vcWeight_eq_sum, vcWeight_eq_sum,
              Finset.sum_union hXdisj]
          rw [hwt]
          exact add_le_add
            (iInf₂_le X₁ ⟨Finset.inter_subset_right, hX₁vc⟩)
            (iInf₂_le X₂ ⟨Finset.inter_subset_right, hX₂vc⟩)
        · refine le_add_iInf₂ fun X₁ h1 X₂ h2 => ?_
          obtain ⟨h1sub, h1vc⟩ := h1
          obtain ⟨h2sub, h2vc⟩ := h2
          have hXdisj : Disjoint X₁ X₂ := Disjoint.mono h1sub h2sub hdisjF
          have hwt : vcWeight c (X₁ ∪ X₂) = vcWeight c X₁ + vcWeight c X₂ := by
            rw [vcWeight_eq_sum, vcWeight_eq_sum, vcWeight_eq_sum, Finset.sum_union hXdisj]
          rw [← hwt]
          refine iInf₂_le (X₁ ∪ X₂) ⟨by rw [hunionF]; exact Finset.union_subset_union h1sub h2sub,
            fun e he a b hab => ?_⟩
          rcases List.mem_cons.mp he with rfl | hrest
          · exact (h1vc a b hab).imp (Finset.mem_union_left X₂) (Finset.mem_union_left X₂)
          · exact (h2vc e hrest a b hab).imp
              (Finset.mem_union_right X₁) (Finset.mem_union_right X₁)
      · rw [hd1, hr2]
        apply le_antisymm
        · refine le_iInf fun X => le_iInf fun ⟨hXsub, hXvc, hXrt⟩ => ?_
          let X₁ := X ∩ d.verts.toFinset
          let X₂ := X ∩ (verts.vertsList rest).toFinset
          have hXeq : X = X₁ ∪ X₂ := by
            ext v; simp only [X₁, X₂, Finset.mem_union, Finset.mem_inter]
            constructor
            · intro hv
              rcases Finset.mem_union.mp (hunionF ▸ hXsub hv) with h1 | h2
              · exact Or.inl ⟨hv, h1⟩
              · exact Or.inr ⟨hv, h2⟩
            · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
          have hXdisj : Disjoint X₁ X₂ :=
            Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisjF
          have hX₁vc : IsSubtreeVC d X₁ := fun a b hab => by
            obtain ⟨ha, hb⟩ := mem_verts_of_adjRel hab
            rcases hXvc d List.mem_cons_self a b hab with haX | hbX
            · exact Or.inl (Finset.mem_inter.mpr ⟨haX, List.mem_toFinset.mpr ha⟩)
            · exact Or.inr (Finset.mem_inter.mpr ⟨hbX, List.mem_toFinset.mpr hb⟩)
          have hX₁rt : d.root ∈ X₁ :=
            Finset.mem_inter.mpr
              ⟨hXrt d List.mem_cons_self, List.mem_toFinset.mpr (root_mem_verts d)⟩
          have hX₂vc : ∀ e ∈ rest, IsSubtreeVC e X₂ := fun e he a b hab => by
            obtain ⟨ha, hb⟩ := mem_verts_of_adjRel hab
            rcases hXvc e (List.mem_cons_of_mem _ he) a b hab with haX | hbX
            · exact Or.inl (Finset.mem_inter.mpr
                ⟨haX, List.mem_toFinset.mpr (mem_vertsList_of_mem he ha)⟩)
            · exact Or.inr (Finset.mem_inter.mpr
                ⟨hbX, List.mem_toFinset.mpr (mem_vertsList_of_mem he hb)⟩)
          have hX₂rt : ∀ e ∈ rest, e.root ∈ X₂ := fun e he =>
            Finset.mem_inter.mpr ⟨hXrt e (List.mem_cons_of_mem _ he),
              List.mem_toFinset.mpr (mem_vertsList_of_mem he (root_mem_verts e))⟩
          have hwt : vcWeight c X = vcWeight c X₁ + vcWeight c X₂ := by
            rw [hXeq, vcWeight_eq_sum, vcWeight_eq_sum, vcWeight_eq_sum,
              Finset.sum_union hXdisj]
          rw [hwt]
          exact add_le_add
            (iInf₂_le X₁ ⟨Finset.inter_subset_right, hX₁vc, hX₁rt⟩)
            (iInf₂_le X₂ ⟨Finset.inter_subset_right, hX₂vc, hX₂rt⟩)
        · refine le_add_iInf₂ fun X₁ h1 X₂ h2 => ?_
          obtain ⟨h1sub, h1vc, h1rt⟩ := h1
          obtain ⟨h2sub, h2vc, h2rt⟩ := h2
          have hXdisj : Disjoint X₁ X₂ := Disjoint.mono h1sub h2sub hdisjF
          have hwt : vcWeight c (X₁ ∪ X₂) = vcWeight c X₁ + vcWeight c X₂ := by
            rw [vcWeight_eq_sum, vcWeight_eq_sum, vcWeight_eq_sum, Finset.sum_union hXdisj]
          rw [← hwt]
          refine iInf₂_le (X₁ ∪ X₂) ⟨by rw [hunionF]; exact Finset.union_subset_union h1sub h2sub,
            fun e he a b hab => ?_, fun e he => ?_⟩
          · rcases List.mem_cons.mp he with rfl | hrest
            · exact (h1vc a b hab).imp (Finset.mem_union_left X₂) (Finset.mem_union_left X₂)
            · exact (h2vc e hrest a b hab).imp
                (Finset.mem_union_right X₁) (Finset.mem_union_right X₁)
          · rcases List.mem_cons.mp he with rfl | hrest
            · exact Finset.mem_union_left X₂ h1rt
            · exact Finset.mem_union_right X₁ (h2rt e hrest)
  obtain ⟨hfold1, hfold2⟩ := hfold cs hcsNodup hcsIH
  simp only [treeMinVC, TimeM.ret_bind, TimeM.ret_pure, root]
  have hverts_eq : (node r cs).verts.toFinset = insert r (verts.vertsList cs).toFinset := by
    simp [verts]
  have hrNotF : r ∉ (verts.vertsList cs).toFinset := by
    simpa [List.mem_toFinset] using hrNotCs
  constructor
  · rw [hfold1]
    apply le_antisymm
    · refine le_iInf fun X => le_iInf fun ⟨hXsub, hXvc, hrX⟩ => ?_
      let X' := X.erase r
      have hX'sub : X' ⊆ (verts.vertsList cs).toFinset := by
        intro v hv
        have hvX := Finset.mem_of_mem_erase hv
        have hvr := (Finset.mem_erase.mp hv).1
        exact (Finset.mem_insert.mp (hverts_eq ▸ hXsub hvX)).resolve_left hvr
      have hX'vc : ∀ d ∈ cs, IsSubtreeVC d X' := fun d hd a b hab => by
        obtain ⟨ha, hb⟩ := mem_verts_of_adjRel hab
        have har : a ≠ r := fun h => hrNotCs (h ▸ mem_vertsList_of_mem hd ha)
        have hbr : b ≠ r := fun h => hrNotCs (h ▸ mem_vertsList_of_mem hd hb)
        rcases hXvc a b ((adjRel_node_iff r cs a b).mpr (Or.inr ⟨d, hd, hab⟩)) with haX | hbX
        · exact Or.inl (Finset.mem_erase.mpr ⟨har, haX⟩)
        · exact Or.inr (Finset.mem_erase.mpr ⟨hbr, hbX⟩)
      have hwt : vcWeight c X = c r + vcWeight c X' := by
        rw [vcWeight_eq_sum, vcWeight_eq_sum, Finset.add_sum_erase _ _ hrX]
      rw [hwt]
      exact add_le_add le_rfl (iInf₂_le X' ⟨hX'sub, hX'vc⟩)
    · rw [ENNReal.add_iInf]
      refine le_iInf fun X' => ?_
      by_cases hX' : X' ⊆ (verts.vertsList cs).toFinset ∧ ∀ d ∈ cs, IsSubtreeVC d X'
      · rw [iInf_pos hX']
        have hrNotX' : r ∉ X' := fun h => hrNotF (hX'.1 h)
        have hwt : vcWeight c (insert r X') = c r + vcWeight c X' := by
          rw [vcWeight_eq_sum, vcWeight_eq_sum, Finset.sum_insert hrNotX']
        rw [← hwt]
        refine iInf₂_le (insert r X') ⟨by rw [hverts_eq]; exact Finset.insert_subset_insert r hX'.1,
          fun a b hab => ?_, Finset.mem_insert_self r X'⟩
        rw [adjRel_node_iff] at hab
        rcases hab with ⟨d, _, ⟨ha, _⟩ | ⟨_, hb⟩⟩ | ⟨d, hd, hsub⟩
        · exact Or.inl (ha ▸ Finset.mem_insert_self r X')
        · exact Or.inr (hb ▸ Finset.mem_insert_self r X')
        · exact (hX'.2 d hd a b hsub).imp
            (Finset.mem_insert_of_mem) (Finset.mem_insert_of_mem)
      · rw [iInf_neg hX', add_top]; exact le_top
  · rw [hfold2]
    apply le_antisymm
    · refine le_iInf fun X => le_iInf fun ⟨hXsub, hXvc, hrNotX⟩ => ?_
      have hXsub' : X ⊆ (verts.vertsList cs).toFinset := by
        intro v hv
        have hvr : v ≠ r := fun h => hrNotX (h ▸ hv)
        exact (Finset.mem_insert.mp (hverts_eq ▸ hXsub hv)).resolve_left hvr
      have hXvc' : ∀ d ∈ cs, IsSubtreeVC d X := fun d hd a b hab =>
        hXvc a b ((adjRel_node_iff r cs a b).mpr (Or.inr ⟨d, hd, hab⟩))
      have hXrt' : ∀ d ∈ cs, d.root ∈ X := fun d hd => by
        have hadj := (adjRel_node_iff r cs r d.root).mpr (Or.inl ⟨d, hd, Or.inl ⟨rfl, rfl⟩⟩)
        rcases hXvc r d.root hadj with hr | hrt
        · exact absurd hr hrNotX
        · exact hrt
      exact iInf₂_le X ⟨hXsub', hXvc', hXrt'⟩
    · refine le_iInf fun X => le_iInf fun ⟨hXsub, hXvc, hXrt⟩ => ?_
      have hrNotX : r ∉ X := fun h => hrNotF (hXsub h)
      refine iInf₂_le X ⟨hXsub.trans (by rw [hverts_eq]; exact Finset.subset_insert r _),
        fun a b hab => ?_, hrNotX⟩
      rw [adjRel_node_iff] at hab
      rcases hab with ⟨d, hd, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨d, hd, hsub⟩
      · exact Or.inr (hXrt d hd)
      · exact Or.inl (hXrt d hd)
      · exact hXvc d hd a b hsub

/-- `treeMinVC` computes the exact minimum vertex cover weight `vcOpt T c` on any rooted tree `t`
rooting `T`. -/
theorem treeMinVC_correct {T : SimpleGraph V} {t : RootedTree V}
    (ht : t.IsRootingOf T) (c : V → ℝ≥0∞) :
    min (treeMinVC c t).ret.1 (treeMinVC c t).ret.2 = vcOpt T c := by
  classical
  have hFinV : Finite V :=
    Finite.of_surjective (fun i : Fin t.verts.length => t.verts.get i) fun v =>
      List.mem_iff_get.mp (ht.mem_all v)
  obtain ⟨h1, h2⟩ := treeMinVC_spec_aux c t ht.nodup
  have hall : ∀ X : Finset V, X ⊆ t.verts.toFinset := fun X v _ =>
    List.mem_toFinset.mpr (ht.mem_all v)
  have hvc_iff : ∀ X : Finset V, IsSubtreeVC t X ↔ T.IsVertexCover (X : Set V) := fun X => by
    constructor
    · intro h a b hab
      exact h a b ((ht.adj_iff a b).mpr hab)
    · intro h a b hab
      exact h ((ht.adj_iff a b).mp hab)
  rw [h1, h2]
  apply le_antisymm
  · obtain ⟨X, hX⟩ := exists_isMinVertexCover T c
    rw [← hX.vcWeight_eq_vcOpt]
    by_cases hrt : t.root ∈ X
    · exact (min_le_left _ _).trans (iInf₂_le X ⟨hall X, (hvc_iff X).mpr hX.isCover, hrt⟩)
    · exact (min_le_right _ _).trans (iInf₂_le X ⟨hall X, (hvc_iff X).mpr hX.isCover, hrt⟩)
  · refine le_min ?_ ?_ <;>
      (refine le_iInf fun X => le_iInf fun ⟨_, hXvc, _⟩ =>
        vcOpt_le_of_isVertexCover ((hvc_iff X).mp hXvc))

/-- Embedding of `WithTop ℚ≥0` into `ℝ≥0∞`. -/
def coeWithTopNNRat : WithTop ℚ≥0 → ℝ≥0∞
  | some q => ((q : ℝ≥0) : ℝ≥0∞)
  | none => ⊤

private lemma nnrat_coe_le_coe {a b : ℚ≥0} (h : a ≤ b) : (a : ℝ≥0) ≤ (b : ℝ≥0) := by
  rw [← NNReal.coe_le_coe]
  have hq : (a : ℚ) ≤ (b : ℚ) := h
  exact_mod_cast hq

private lemma coeWithTopNNRat_add (x y : WithTop ℚ≥0) :
    coeWithTopNNRat (x + y) = coeWithTopNNRat x + coeWithTopNNRat y := by
  cases x with
  | top => simp [coeWithTopNNRat]
  | coe a =>
    cases y with
    | top => simp [coeWithTopNNRat]
    | coe b =>
      change (((a + b : ℚ≥0) : ℝ≥0) : ℝ≥0∞) = ((a : ℝ≥0) : ℝ≥0∞) + ((b : ℝ≥0) : ℝ≥0∞)
      rw [← ENNReal.coe_add, ENNReal.coe_inj, ← NNReal.coe_inj]
      push_cast
      rfl

private lemma coeWithTopNNRat_min (x y : WithTop ℚ≥0) :
    coeWithTopNNRat (min x y) = min (coeWithTopNNRat x) (coeWithTopNNRat y) := by
  cases x with
  | top => simp [coeWithTopNNRat]
  | coe a =>
    cases y with
    | top => simp [coeWithTopNNRat]
    | coe b =>
      simp only [coeWithTopNNRat]
      rcases le_total a b with hab | hba
      · rw [min_eq_left (WithTop.coe_le_coe.mpr hab),
          min_eq_left (ENNReal.coe_le_coe.mpr (nnrat_coe_le_coe hab))]
      · rw [min_eq_right (WithTop.coe_le_coe.mpr hba),
          min_eq_right (ENNReal.coe_le_coe.mpr (nnrat_coe_le_coe hba))]

/-- `treeMinVC` on computable rational weights `ℚ≥0` commutes with `coeWithTopNNRat`. -/
theorem treeMinVC_map_coeNNRat (c : V → WithTop ℚ≥0) (t : RootedTree V) :
    (coeWithTopNNRat (treeMinVC c t).ret.1, coeWithTopNNRat (treeMinVC c t).ret.2) =
      (treeMinVC (fun v => coeWithTopNNRat (c v)) t).ret := by
  refine recOn' (P := fun t =>
      (coeWithTopNNRat (treeMinVC c t).ret.1, coeWithTopNNRat (treeMinVC c t).ret.2) =
        (treeMinVC (fun v => coeWithTopNNRat (c v)) t).ret) (fun r cs ih => ?_) t
  simp only [treeMinVC, TimeM.ret_bind, TimeM.ret_pure, coeWithTopNNRat_add]
  suffices h :
      (coeWithTopNNRat (treeMinVC.foldChildren c cs).ret.1,
       coeWithTopNNRat (treeMinVC.foldChildren c cs).ret.2) =
      (treeMinVC.foldChildren (fun v => coeWithTopNNRat (c v)) cs).ret by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext (by dsimp only at h1 ⊢; rw [h1]) (by dsimp only at h2 ⊢; exact h2)
  induction cs with
  | nil =>
    simp only [treeMinVC.foldChildren, TimeM.ret_pure]
    have h0 : coeWithTopNNRat (0 : WithTop ℚ≥0) = 0 := by
      change (((0 : ℚ≥0) : ℝ≥0) : ℝ≥0∞) = 0
      simp
    exact Prod.ext h0 h0
  | cons d rest ihrest =>
    simp only [treeMinVC.foldChildren, TimeM.ret_bind, TimeM.ret_pure, coeWithTopNNRat_add,
      coeWithTopNNRat_min]
    have hd := ih d List.mem_cons_self
    have hrest := ihrest fun e he => ih e (List.mem_cons_of_mem _ he)
    have hd1 := congrArg Prod.fst hd
    have hd2 := congrArg Prod.snd hd
    have hr1 := congrArg Prod.fst hrest
    have hr2 := congrArg Prod.snd hrest
    dsimp only at hd1 hd2 hr1 hr2
    exact Prod.ext (by rw [hd1, hd2, hr1]) (by rw [hd1, hr2])

/-- Rational `treeMinVC` computes exact `vcOpt T` on `WithTop ℚ≥0` weights. -/
theorem treeMinVC_nnrat_correct {T : SimpleGraph V} {t : RootedTree V}
    (ht : t.IsRootingOf T) (c : V → WithTop ℚ≥0) :
    coeWithTopNNRat (min (treeMinVC c t).ret.1 (treeMinVC c t).ret.2) =
      vcOpt T (fun v => coeWithTopNNRat (c v)) := by
  rw [coeWithTopNNRat_min]
  have h := treeMinVC_map_coeNNRat c t
  rw [show coeWithTopNNRat (treeMinVC c t).ret.1 =
      (treeMinVC (fun v => coeWithTopNNRat (c v)) t).ret.1 from congrArg Prod.fst h,
    show coeWithTopNNRat (treeMinVC c t).ret.2 =
      (treeMinVC (fun v => coeWithTopNNRat (c v)) t).ret.2 from congrArg Prod.snd h]
  exact treeMinVC_correct ht (fun v => coeWithTopNNRat (c v))

end RootedTree

/-! ### Executable `TimeM ℕ` Solver for Constant `|P|` (`lem:opt-time`) -/

section ConstantPriceableSolver

/-- Executable `TimeM ℕ` wrapper around Bland's simplex method (`Dictionary.run`), charging
`(n + m)^2 + 1` steps per pivot. -/
private def runSimplexTimeM {ι K : Type*} [Fintype ι] [LinearOrder ι]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (D : Dictionary ι K) : ℕ → TimeM ℕ (Outcome ι K)
  | 0 => do
    TimeM.tick (Fintype.card ι * Fintype.card ι + 1)
    match D.blandStep with
    | .optimal => pure (.optimal D)
    | .unbounded s => pure (.unbounded D s)
    | .pivot _ _ => pure (.outOfFuel D)
  | fuel + 1 => do
    TimeM.tick (Fintype.card ι * Fintype.card ι + 1)
    match D.blandStep with
    | .optimal => pure (.optimal D)
    | .unbounded s => pure (.unbounded D s)
    | .pivot r s => runSimplexTimeM (D.pivot r s) fuel

private theorem runSimplexTimeM_ret {ι K : Type*} [Fintype ι] [LinearOrder ι]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (D : Dictionary ι K) (fuel : ℕ) :
    (runSimplexTimeM D fuel).ret = D.run fuel := by
  induction fuel generalizing D with
  | zero =>
    simp only [runSimplexTimeM, Dictionary.run, Dictionary.runWith, TimeM.ret_bind]
    cases D.blandStep <;> rfl
  | succ k ih =>
    simp only [runSimplexTimeM, Dictionary.run, Dictionary.runWith, TimeM.ret_bind]
    cases D.blandStep with
    | optimal => simp [TimeM.ret_pure]
    | unbounded s => simp [TimeM.ret_pure]
    | pivot r s => dsimp only; exact ih (D.pivot r s)

private theorem runSimplexTimeM_time_le {ι K : Type*} [Fintype ι] [LinearOrder ι]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (D : Dictionary ι K) (fuel : ℕ) :
    (runSimplexTimeM D fuel).time ≤ (fuel + 1) * (Fintype.card ι * Fintype.card ι + 1) := by
  induction fuel generalizing D with
  | zero =>
    simp only [runSimplexTimeM, TimeM.time_bind, TimeM.time_tick, zero_add, one_mul]
    cases D.blandStep <;> simp [TimeM.time_pure]
  | succ k ih =>
    simp only [runSimplexTimeM, TimeM.time_bind, TimeM.time_tick]
    cases h : D.blandStep with
    | optimal =>
      simp only [TimeM.time_pure, add_zero]
      exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    | unbounded s =>
      simp only [TimeM.time_pure, add_zero]
      exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    | pivot r s =>
      have hrec := ih (D.pivot r s)
      calc
        (Fintype.card ι * Fintype.card ι + 1) + (runSimplexTimeM (D.pivot r s) k).time
            ≤ (Fintype.card ι * Fintype.card ι + 1) +
                (k + 1) * (Fintype.card ι * Fintype.card ι + 1) := Nat.add_le_add_left hrec _
        _ = (k + 1 + 1) * (Fintype.card ι * Fintype.card ι + 1) := by ring

/-- Computable weight extension `w_Q` returning `WithTop ℚ≥0`. -/
def wQNNRat {V : Type*} [DecidableEq V] (P Q : Finset V) (w : V → ℚ≥0) (u : V) : WithTop ℚ≥0 :=
  if u ∈ Q then some 0 else if u ∈ P then ⊤ else some (w u)

theorem coeWithTopNNRat_wQNNRat {V : Type*} [DecidableEq V] (P Q : Finset V) (w : V → ℚ≥0)
    (u : V) :
    RootedTree.coeWithTopNNRat (wQNNRat P Q w u) = wQ P Q (fun v => (w v : ℝ≥0)) u := by
  by_cases huQ : u ∈ Q
  · rw [wQ_of_mem huQ]; simp [wQNNRat, huQ, RootedTree.coeWithTopNNRat]
  · by_cases huP : u ∈ P
    · rw [wQ_of_mem_sdiff huP huQ]; simp [wQNNRat, huQ, huP, RootedTree.coeWithTopNNRat]
    · rw [wQ_of_notMem huP huQ]; simp [wQNNRat, huQ, huP, RootedTree.coeWithTopNNRat]

/-- Compute `(Q, vc(w_Q))` for a list of subsets `Qs` in `TimeM ℕ`. -/
def evalSubsetVCs {V : Type*} [DecidableEq V] (t : RootedTree V) (P : Finset V) (w : V → ℚ≥0) :
    List (Finset V) → TimeM ℕ (List (Finset V × WithTop ℚ≥0))
  | [] => ⟨[], 0⟩
  | Q :: rest =>
    let res := RootedTree.treeMinVC (wQNNRat P Q w) t
    let tail := evalSubsetVCs t P w rest
    ⟨(Q, min res.ret.1 res.ret.2) :: tail.ret, res.time + tail.time + 1⟩

theorem evalSubsetVCs_time_le {V : Type*} [DecidableEq V] (t : RootedTree V) (P : Finset V)
    (w : V → ℚ≥0) (Qs : List (Finset V)) :
    (evalSubsetVCs t P w Qs).time ≤ Qs.length * (2 * t.size + 1) := by
  induction Qs with
  | nil => simp [evalSubsetVCs]
  | cons Q rest ih =>
    simp only [evalSubsetVCs, List.length_cons]
    have h1 := RootedTree.treeMinVC_time_le (wQNNRat P Q w) t
    calc
      (RootedTree.treeMinVC (wQNNRat P Q w) t).time + (evalSubsetVCs t P w rest).time + 1
          ≤ 2 * t.size + rest.length * (2 * t.size + 1) + 1 := by omega
      _ = (rest.length + 1) * (2 * t.size + 1) := by ring

theorem evalSubsetVCs_ret {V : Type*} [DecidableEq V] (t : RootedTree V) (P : Finset V)
    (w : V → ℚ≥0) (Qs : List (Finset V)) :
    (evalSubsetVCs t P w Qs).ret =
      Qs.map fun Q => (Q, min (RootedTree.treeMinVC (wQNNRat P Q w) t).ret.1
        (RootedTree.treeMinVC (wQNNRat P Q w) t).ret.2) := by
  induction Qs with
  | nil => simp [evalSubsetVCs]
  | cons Q rest ih => simp [evalSubsetVCs, ih]

/-- List of all subsets of a list of vertices `xs`. -/
def listSubsets {V : Type*} [DecidableEq V] : List V → List (Finset V)
  | [] => [∅]
  | x :: xs =>
    let rest := listSubsets xs
    rest ++ rest.map (insert x)

theorem length_listSubsets {V : Type*} [DecidableEq V] (xs : List V) :
    (listSubsets xs).length = 2 ^ xs.length := by
  induction xs with
  | nil => simp [listSubsets]
  | cons x xs ih =>
    simp [listSubsets, ih, pow_succ, mul_two]

theorem mem_listSubsets {V : Type*} [DecidableEq V] {xs : List V} {Q : Finset V} :
    Q ∈ listSubsets xs ↔ Q ⊆ xs.toFinset := by
  induction xs generalizing Q with
  | nil => simp [listSubsets]
  | cons x xs ih =>
    simp only [listSubsets, List.mem_append, List.mem_map, ih, List.toFinset_cons]
    constructor
    · rintro (h | ⟨R, hR, rfl⟩)
      · exact h.trans (Finset.subset_insert x _)
      · exact Finset.insert_subset_insert x hR
    · intro hQ
      by_cases hx : x ∈ Q
      · right
        refine ⟨Q.erase x, ?_, Finset.insert_erase hx⟩
        intro v hv
        exact (Finset.mem_insert.mp (hQ (Finset.mem_of_mem_erase hv))).resolve_left
          (Finset.mem_erase.mp hv).1
      · left
        intro v hv
        exact (Finset.mem_insert.mp (hQ hv)).resolve_left (fun h => hx (h ▸ hv))

/-- Solve the exact-sold LP for a fixed subset `S` (given as a duplicate-free list `Slist`) on a
rooted tree `t` in `TimeM ℕ`, returning `WithBot (WithTop ℚ≥0)`: `⊥` if infeasible, `some ⊤` if
unbounded, or `some (some r)` for the exact optimal rational revenue `r`. -/
def solveExactSoldTree {V : Type*} [DecidableEq V] (t : RootedTree V) (P : Finset V)
    (w : V → ℚ≥0) (Slist : List V) : TimeM ℕ (WithBot (WithTop ℚ≥0)) :=
  let S := Slist.toFinset
  let resS := RootedTree.treeMinVC (wQNNRat P S w) t
  match min resS.ret.1 resS.ret.2 with
  | ⊤ => ⟨⊥, resS.time⟩
  | some d₀ =>
    let allQ := listSubsets Slist
    let evals := evalSubsetVCs t P w allQ
    let finRows : List (Finset V × ℚ≥0) :=
      evals.ret.filterMap fun p => match p.2 with | some q => some (p.1, q) | ⊤ => none
    let m := finRows.length
    let n := Slist.length
    let A : Matrix (Fin m) (Fin n) ℚ := fun i j =>
      if Slist.get j ∈ (finRows.get i).1 then 0 else 1
    let b : Fin m → ℚ := fun i => ((finRows.get i).2 : ℚ) - (d₀ : ℚ)
    let c : Fin n → ℚ := fun _ => 1
    let D₀ := slackDictionary A b c
    let fuel := (n + m).choose m - 1
    let out := runSimplexTimeM D₀ fuel
    let ans : WithBot (WithTop ℚ≥0) :=
      match out.ret with
      | .optimal D =>
        if h : 0 ≤ D.objConst then WithBot.some (some ⟨D.objConst, h⟩)
        else WithBot.some (some 0)
      | .unbounded _ _ => WithBot.some ⊤
      | .outOfFuel _ => ⊥
    ⟨ans, resS.time + evals.time + out.time⟩

/-- Explicit constant-in-`k` per-subset LP solver overhead (`m ≤ 2^k`, `n ≤ k`). -/
def lpStepBound (k : ℕ) : ℕ :=
  ((k + 2 ^ k).choose (2 ^ k) + 1) * ((k + 2 ^ k) * (k + 2 ^ k) + 1)

/-- Time complexity of `solveExactSoldTree`: linear in `t.size` for bounded `|S| = Slist.length`. -/
theorem solveExactSoldTree_time_le {V : Type*} [DecidableEq V] (t : RootedTree V) (P : Finset V)
    (w : V → ℚ≥0) (Slist : List V) :
    (solveExactSoldTree t P w Slist).time ≤
      (2 ^ Slist.length + 1) * (2 * t.size + 1) + lpStepBound Slist.length := by
  dsimp only [solveExactSoldTree]
  have h1 := RootedTree.treeMinVC_time_le (wQNNRat P Slist.toFinset w) t
  cases hmin : min (RootedTree.treeMinVC (wQNNRat P Slist.toFinset w) t).ret.1
      (RootedTree.treeMinVC (wQNNRat P Slist.toFinset w) t).ret.2 with
  | top =>
    calc
      (RootedTree.treeMinVC (wQNNRat P Slist.toFinset w) t).time ≤ 2 * t.size := h1
      _ ≤ 2 * t.size + 1 := Nat.le_succ _
      _ ≤ (2 ^ Slist.length + 1) * (2 * t.size + 1) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      _ ≤ _ := Nat.le_add_right _ _
  | coe d₀ =>
    have h2 := evalSubsetVCs_time_le t P w (listSubsets Slist)
    rw [length_listSubsets] at h2
    set evals := (evalSubsetVCs t P w (listSubsets Slist)).ret
    set finRows := evals.filterMap fun p => match p.2 with | some q => some (p.1, q) | ⊤ => none
    have hm_le : finRows.length ≤ 2 ^ Slist.length := by
      have hlen1 : finRows.length ≤ evals.length := List.length_filterMap_le _ _
      have hlen2 : evals.length = 2 ^ Slist.length := by
        simp [evals, evalSubsetVCs_ret, length_listSubsets]
      omega
    let D₀ := slackDictionary
      (fun (i : Fin finRows.length) (j : Fin Slist.length) =>
        if Slist.get j ∈ (finRows.get i).1 then (0 : ℚ) else 1)
      (fun i => ((finRows.get i).2 : ℚ) - (d₀ : ℚ))
      (fun _ => (1 : ℚ))
    have h3 := runSimplexTimeM_time_le D₀
      ((Slist.length + finRows.length).choose finRows.length - 1)
    have hchoose_le : (Slist.length + finRows.length).choose finRows.length - 1 ≤
        (Slist.length + 2 ^ Slist.length).choose (2 ^ Slist.length) := by
      refine (Nat.sub_le _ _).trans ?_
      calc
        (Slist.length + finRows.length).choose finRows.length
            = (Slist.length + finRows.length).choose Slist.length :=
              Nat.choose_symm_of_eq_add (add_comm _ _)
        _ ≤ (Slist.length + 2 ^ Slist.length).choose Slist.length :=
              Nat.choose_le_choose Slist.length (Nat.add_le_add_left hm_le _)
        _ = (Slist.length + 2 ^ Slist.length).choose (2 ^ Slist.length) :=
              Nat.choose_symm_of_eq_add rfl
    have hcard_le : Slist.length + finRows.length ≤ Slist.length + 2 ^ Slist.length :=
      Nat.add_le_add_left hm_le _
    have hsimplex_le :
        (runSimplexTimeM D₀ ((Slist.length + finRows.length).choose finRows.length - 1)).time ≤
          lpStepBound Slist.length := by
      have hcard : Fintype.card (Fin (Slist.length + finRows.length)) =
          Slist.length + finRows.length := Fintype.card_fin _
      rw [hcard] at h3
      refine h3.trans ?_
      dsimp only [lpStepBound]
      exact Nat.mul_le_mul (Nat.add_le_add_right hchoose_le 1)
        (Nat.add_le_add_right (Nat.mul_le_mul hcard_le hcard_le) 1)
    calc
      (RootedTree.treeMinVC (wQNNRat P Slist.toFinset w) t).time +
          (evalSubsetVCs t P w (listSubsets Slist)).time +
          (runSimplexTimeM D₀ ((Slist.length + finRows.length).choose finRows.length - 1)).time
          ≤ (2 * t.size + 1) + 2 ^ Slist.length * (2 * t.size + 1) + lpStepBound Slist.length := by
            omega
      _ = (2 ^ Slist.length + 1) * (2 * t.size + 1) + lpStepBound Slist.length := by ring

/-- Embedding of `WithBot (WithTop ℚ≥0)` into `WithBot ℝ≥0∞`. -/
def coeWithBotNNRat : WithBot (WithTop ℚ≥0) → WithBot ℝ≥0∞
  | ⊥ => ⊥
  | WithBot.some v => WithBot.some (RootedTree.coeWithTopNNRat v)

/-- Correctness of `solveExactSoldTree`: on any rooted tree `t` rooting `T`, it returns the exact
optimal revenue `optRev T P w (exactSoldCommitment P S)`. -/
theorem solveExactSoldTree_correct {V : Type*} [Finite V] [DecidableEq V]
    {T : SimpleGraph V} {t : RootedTree V} (ht : t.IsRootingOf T)
    (P : Finset V) (w : V → ℚ≥0) (Slist : List V) (hNodup : Slist.Nodup)
    (hSP : Slist.toFinset ⊆ P) :
    coeWithBotNNRat (solveExactSoldTree t P w Slist).ret =
      optRev T P (fun v => (w v : ℝ≥0)) (exactSoldCommitment P Slist.toFinset) := by
  classical
  set S := Slist.toFinset
  set wR : V → ℝ≥0 := fun v => (w v : ℝ≥0)
  have hvc : ∀ Q : Finset V,
      RootedTree.coeWithTopNNRat
        (min (RootedTree.treeMinVC (wQNNRat P Q w) t).ret.1
          (RootedTree.treeMinVC (wQNNRat P Q w) t).ret.2) = vcOpt T (wQ P Q wR) := by
    intro Q
    rw [RootedTree.treeMinVC_nnrat_correct ht]
    congr 1; funext v; exact coeWithTopNNRat_wQNNRat P Q w v
  dsimp only [solveExactSoldTree]
  cases hminS : min (RootedTree.treeMinVC (wQNNRat P S w) t).ret.1
      (RootedTree.treeMinVC (wQNNRat P S w) t).ret.2 with
  | top =>
    simp only [coeWithBotNNRat]
    symm
    rw [optRev_eq_bot_iff]
    rintro ⟨q, hq⟩
    have hq_lt : ∀ u ∈ S, q u < ⊤ := fun u huS =>
      pricing_lt_top_of_mem_yes hq (hSP huS) (by simpa using huS)
    have hq_top : ∀ u ∈ P, u ∉ S → q u = ⊤ := fun u huP huNotS =>
      pricing_eq_top_of_mem_no hq huP (by simpa using Finset.mem_sdiff.mpr ⟨huP, huNotS⟩)
    let qNN : V → ℝ≥0 := fun u => (q u).toNNReal
    have hq_eq : ∀ u ∈ P, q u = (if u ∈ S then (qNN u : ℝ≥0∞) else ⊤) := fun u huP => by
      by_cases huS : u ∈ S
      · simp [qNN, huS, ENNReal.coe_toNNReal (hq_lt u huS).ne]
      · simp [huS, hq_top u huP huS]
    have hLP := isLPFeasibleSold_iff.mp ((isLPFeasibleSold_iff_isFeasiblePricing hSP).mpr
      ((isFeasiblePricing_congr (fun _ _ => rfl) hq_eq).mp hq))
    have htopS : vcOpt T (wQ P S wR) = ⊤ := by
      have h := hvc S; rw [hminS] at h; exact h.symm
    exact lt_irrefl ⊤ (htopS ▸ hLP.1)
  | coe d₀ =>
    simp only [runSimplexTimeM_ret]
    have hd₀_eq : ((d₀ : ℝ≥0) : ℝ≥0∞) = vcOpt T (wQ P S wR) := by
      have h := hvc S; rw [hminS] at h; exact h
    have hfinS : vcOpt T (wQ P S wR) < ⊤ := by rw [← hd₀_eq]; exact ENNReal.coe_lt_top
    set evals := (evalSubsetVCs t P w (listSubsets Slist)).ret
    set finRows := evals.filterMap fun p => match p.2 with | some q => some (p.1, q) | ⊤ => none
    let A : Matrix (Fin finRows.length) (Fin Slist.length) ℚ := fun i j =>
      if Slist.get j ∈ (finRows.get i).1 then 0 else 1
    let b : Fin finRows.length → ℚ := fun i => ((finRows.get i).2 : ℚ) - (d₀ : ℚ)
    let c : Fin Slist.length → ℚ := fun _ => 1
    have hfinRow_spec : ∀ i : Fin finRows.length,
        (finRows.get i).1 ⊆ S ∧
        (((finRows.get i).2 : ℝ≥0) : ℝ≥0∞) = vcOpt T (wQ P (finRows.get i).1 wR) := by
      intro i
      have hmem : finRows.get i ∈ finRows := List.get_mem _ _
      rw [List.mem_filterMap] at hmem
      obtain ⟨⟨Q, v⟩, hQv, hmap⟩ := hmem
      dsimp only [evals] at hQv
      rw [evalSubsetVCs_ret, List.mem_map] at hQv
      obtain ⟨Q', hQ'mem, hQ'eq⟩ := hQv
      cases hQ'eq
      cases hv : min (RootedTree.treeMinVC (wQNNRat P Q w) t).ret.1
          (RootedTree.treeMinVC (wQNNRat P Q w) t).ret.2 with
      | top => simp [hv] at hmap
      | coe q =>
        simp only [hv, Option.some.injEq] at hmap
        rw [← hmap]
        dsimp only
        refine ⟨mem_listSubsets.mp hQ'mem, ?_⟩
        have h := hvc Q
        rw [hv] at h
        exact h
    have hmem_finRows : ∀ Q : Finset V, Q ⊆ S → vcOpt T (wQ P Q wR) < ⊤ →
        ∃ i : Fin finRows.length, (finRows.get i).1 = Q := by
      intro Q hQS hQfin
      have hQmem : Q ∈ listSubsets Slist := mem_listSubsets.mpr hQS
      cases hval : min (RootedTree.treeMinVC (wQNNRat P Q w) t).ret.1
          (RootedTree.treeMinVC (wQNNRat P Q w) t).ret.2 with
      | top =>
        exfalso
        have h := hvc Q; rw [hval] at h; exact lt_irrefl ⊤ (h.symm ▸ hQfin)
      | coe q =>
        have hmem : (Q, q) ∈ finRows := by
          rw [List.mem_filterMap]
          refine ⟨(Q, (q : WithTop ℚ≥0)), ?_, rfl⟩
          dsimp only [evals]
          rw [evalSubsetVCs_ret, List.mem_map]
          exact ⟨Q, hQmem, by simp [hval]⟩
        obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
        exact ⟨i, congrArg Prod.fst hi⟩
    have hb0 : 0 ≤ b := by
      intro i
      obtain ⟨hsub, heq⟩ := hfinRow_spec i
      have hle : ((d₀ : ℝ≥0) : ℝ≥0∞) ≤ (((finRows.get i).2 : ℝ≥0) : ℝ≥0∞) := by
        rw [hd₀_eq, heq]; exact vcOpt_wQ_le_of_subset T hsub wR
      have hle_q : (d₀ : ℚ) ≤ ((finRows.get i).2 : ℚ) := by
        have hnn : (d₀ : ℝ≥0) ≤ ((finRows.get i).2 : ℝ≥0) := ENNReal.coe_le_coe.mp hle
        exact_mod_cast hnn
      change 0 ≤ ((finRows.get i).2 : ℚ) - (d₀ : ℚ)
      linarith
    -- Map between indices `Fin Slist.length` and `u ∈ S`.
    have hget_inj : Function.Injective Slist.get := List.nodup_iff_injective_get.mp hNodup
    have hsum_S_eq : ∀ f : V → ℝ, ∑ u ∈ S, f u = ∑ j : Fin Slist.length, f (Slist.get j) := by
      intro f
      dsimp only [S]
      rw [List.sum_toFinset _ hNodup]
      have hmap : Slist.map f = List.ofFn (fun j : Fin Slist.length => f (Slist.get j)) :=
        List.ext_get (by simp) fun i _ _ => by simp
      rw [hmap, List.sum_ofFn]
    -- Feasibility of a real vector `x : Fin Slist.length → ℝ` corresponds to `IsLPFeasibleSold`.
    have hreal_to_lp : ∀ x : Fin Slist.length → ℝ, (∀ j, 0 ≤ x j) →
        (∀ i, ∑ j : Fin Slist.length, (A i j : ℝ) * x j ≤ (b i : ℝ)) →
        ∃ p : Pricing V, IsFeasiblePricing T P wR (exactSoldCommitment P S) p ∧
          (revenue P p : ℝ) = ∑ j : Fin Slist.length, x j := by
      intro x hx0 hAx
      let pNN : V → ℝ≥0 := fun u =>
        if h : u ∈ Slist then ⟨x ⟨Slist.idxOf u, List.idxOf_lt_length_iff.mpr h⟩, hx0 _⟩ else 0
      have hpNN_get : ∀ j : Fin Slist.length, (pNN (Slist.get j) : ℝ) = x j := by
        intro j
        have hmem : Slist.get j ∈ Slist := List.get_mem _ _
        simp only [pNN, hmem, ↓reduceDIte]
        change x ⟨Slist.idxOf (Slist.get j), List.idxOf_lt_length_iff.mpr hmem⟩ = x j
        congr 1
        apply hget_inj
        exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hmem)
      have hLP : IsLPFeasibleSold T P S wR pNN := by
        rw [isLPFeasibleSold_iff]
        refine ⟨hfinS, fun Q hQS => ?_⟩
        by_cases hQfin : vcOpt T (wQ P Q wR) < ⊤
        · obtain ⟨i, hi⟩ := hmem_finRows Q hQS hQfin
          obtain ⟨_, heq⟩ := hfinRow_spec i
          rw [hi] at heq
          have hrow := hAx i
          have hA_sum : ∑ j : Fin Slist.length, (A i j : ℝ) * x j =
              ∑ u ∈ S \ Q, (pNN u : ℝ) := by
            have h1 : ∑ u ∈ S \ Q, (pNN u : ℝ) =
                ∑ u ∈ S, if u ∈ Q then (0 : ℝ) else (pNN u : ℝ) := by
              rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
              congr 1; ext u; simp [Finset.mem_sdiff]
            rw [h1, hsum_S_eq]
            refine Finset.sum_congr rfl fun j _ => ?_
            dsimp only [A]
            rw [hi]
            by_cases hj : Slist.get j ∈ Q
            · rw [ite_eq_left hj, ite_eq_left hj]; simp
            · rw [ite_eq_right hj, ite_eq_right hj, hpNN_get j]; simp
          rw [hA_sum] at hrow
          have hb_real : (b i : ℝ) = ((finRows.get i).2 : ℝ) - (d₀ : ℝ) := by
            dsimp only [b]; push_cast; rfl
          rw [hb_real] at hrow
          have hsplit : ∑ u ∈ S, (pNN u : ℝ) =
              (∑ u ∈ Q, (pNN u : ℝ)) + ∑ u ∈ S \ Q, (pNN u : ℝ) := by
            rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hQS]
          have hreal : (∑ u ∈ S, (pNN u : ℝ)) + (d₀ : ℝ) ≤
              (∑ u ∈ Q, (pNN u : ℝ)) + ((finRows.get i).2 : ℝ) := by linarith
          have hnn : (∑ u ∈ S, pNN u) + (d₀ : ℝ≥0) ≤
              (∑ u ∈ Q, pNN u) + ((finRows.get i).2 : ℝ≥0) := by
            rw [← NNReal.coe_le_coe]; push_cast; exact hreal
          have henn := ENNReal.coe_le_coe.mpr hnn
          rw [ENNReal.coe_add, ENNReal.coe_add, hd₀_eq, heq] at henn
          push_cast at henn
          exact henn
        · rw [top_unique (le_of_not_gt hQfin), add_top]; exact le_top
      let pExt : Pricing V := fun u => if u ∈ S then (pNN u : ℝ≥0∞) else ⊤
      refine ⟨pExt, (isLPFeasibleSold_iff_isFeasiblePricing hSP).mp hLP, ?_⟩
      have hrev : revenue P pExt = ∑ u ∈ S, pNN u := by
        rw [revenue_eq_sum, ← Finset.sum_subset hSP]
        · refine Finset.sum_congr rfl fun u hu => by simp [pExt, hu]
        · intro u _ huNot; simp [pExt, huNot]
      rw [hrev, NNReal.coe_sum, hsum_S_eq]
      exact Finset.sum_congr rfl fun j _ => hpNN_get j
    have hfeas_to_real : ∀ q : Pricing V,
        IsFeasiblePricing T P wR (exactSoldCommitment P S) q →
        let x : Fin Slist.length → ℝ := fun j => ((q (Slist.get j)).toNNReal : ℝ)
        (∀ j, 0 ≤ x j) ∧
        (∀ i, ∑ j : Fin Slist.length, (A i j : ℝ) * x j ≤ (b i : ℝ)) ∧
        (revenue P q : ℝ) = ∑ j : Fin Slist.length, x j := by
      intro q hq
      have hq_lt : ∀ u ∈ S, q u < ⊤ := fun u huS =>
        pricing_lt_top_of_mem_yes hq (hSP huS) (by simpa using huS)
      have hq_top : ∀ u ∈ P, u ∉ S → q u = ⊤ := fun u huP huNotS =>
        pricing_eq_top_of_mem_no hq huP (by simpa using Finset.mem_sdiff.mpr ⟨huP, huNotS⟩)
      let qNN : V → ℝ≥0 := fun u => (q u).toNNReal
      have hq_eq : ∀ u ∈ P, q u = (if u ∈ S then (qNN u : ℝ≥0∞) else ⊤) := fun u huP => by
        by_cases huS : u ∈ S
        · simp [qNN, huS, ENNReal.coe_toNNReal (hq_lt u huS).ne]
        · simp [huS, hq_top u huP huS]
      have hq_lp := isLPFeasibleSold_iff.mp ((isLPFeasibleSold_iff_isFeasiblePricing hSP).mpr
        ((isFeasiblePricing_congr (fun _ _ => rfl) hq_eq).mp hq))
      refine ⟨fun _ => NNReal.coe_nonneg _, fun i => ?_, ?_⟩
      · obtain ⟨hsub, heq⟩ := hfinRow_spec i
        have hQ := hq_lp.2 (finRows.get i).1 hsub
        rw [← hd₀_eq, ← heq] at hQ
        have hnn : (∑ u ∈ S, qNN u) + (d₀ : ℝ≥0) ≤
            (∑ u ∈ (finRows.get i).1, qNN u) + ((finRows.get i).2 : ℝ≥0) := by
          rw [← ENNReal.coe_le_coe]
          push_cast
          exact hQ
        have hreal : (∑ u ∈ S, (qNN u : ℝ)) + (d₀ : ℝ) ≤
            (∑ u ∈ (finRows.get i).1, (qNN u : ℝ)) + ((finRows.get i).2 : ℝ) := by
          have h := NNReal.coe_le_coe.mpr hnn
          push_cast at h
          exact h
        have hsplit : ∑ u ∈ S, (qNN u : ℝ) =
            (∑ u ∈ (finRows.get i).1, (qNN u : ℝ)) + ∑ u ∈ S \ (finRows.get i).1, (qNN u : ℝ) := by
          rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
        have hA_sum : ∑ j : Fin Slist.length, (A i j : ℝ) * ((q (Slist.get j)).toNNReal : ℝ) =
            ∑ u ∈ S \ (finRows.get i).1, (qNN u : ℝ) := by
          have h1 : ∑ u ∈ S \ (finRows.get i).1, (qNN u : ℝ) =
              ∑ u ∈ S, if u ∈ (finRows.get i).1 then (0 : ℝ) else (qNN u : ℝ) := by
            rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
            congr 1; ext u; simp [Finset.mem_sdiff]
          rw [h1, hsum_S_eq]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [A, qNN]
          by_cases hj : Slist.get j ∈ (finRows.get i).1
          · rw [ite_eq_left hj, ite_eq_left hj]; simp
          · rw [ite_eq_right hj, ite_eq_right hj]; simp
        have hb_real : (b i : ℝ) = ((finRows.get i).2 : ℝ) - (d₀ : ℝ) := by
          dsimp only [b]; push_cast; rfl
        linarith
      · rw [revenue_eq_sum, NNReal.coe_sum, ← Finset.sum_subset hSP, hsum_S_eq]
        · intro u huP huNotS; simp [hq_top u huP huNotS]
    -- Relate `Dictionary.run` with `fuel = (n + m).choose m - 1` to `Dictionary.simplex`.
    have hrun_eq :
        (slackDictionary A b c).run ((Slist.length + finRows.length).choose finRows.length - 1) =
        (slackDictionary A b c).simplex := by
      have hcard_basis : (slackDictionary A b c).basis.card = finRows.length := by
        have hbij : (slackDictionary A b c).basis =
            Finset.univ.map ⟨Fin.natAdd Slist.length, Fin.natAdd_injective _ _⟩ := by
          ext k
          simp only [mem_slackDictionary_basis, Finset.mem_map, Finset.mem_univ, true_and,
            Function.Embedding.coeFn_mk]
          constructor
          · intro hk
            refine ⟨⟨k.val - Slist.length, by omega⟩, Fin.ext (by simp; omega)⟩
          · rintro ⟨i, rfl⟩; simp
        rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      simp only [Dictionary.simplex, Fintype.card_fin, hcard_basis]
    have hrat_sum : ∀ {α : Type} (s : Finset α) (f : α → ℚ),
        ((∑ x ∈ s, f x : ℚ) : ℝ) = ∑ x ∈ s, (f x : ℝ) := fun s f =>
      map_sum (Rat.castHom ℝ) f s
    rw [hrun_eq]
    rcases simplex_slackDictionary_spec A b c hb0 with
      ⟨D, hDrun, hGreat, hx0, hAx, hval⟩ | ⟨⟨D, s, hDrun⟩, hUnbdd⟩
    · rw [hDrun]
      have hobj0 : 0 ≤ D.objConst := by
        have h0mem : (0 : ℚ) ∈ (dotProduct c ·) '' {x | 0 ≤ x ∧ Matrix.mulVec A x ≤ b} :=
          ⟨0, ⟨fun _ => le_rfl, by simpa using hb0⟩, by simp⟩
        exact hGreat.2 h0mem
      simp only [hobj0, ↓reduceDIte, coeWithBotNNRat, RootedTree.coeWithTopNNRat]
      -- Cast primal solution `x_Q` and dual solution `D.slackDual` from `ℚ` to `ℝ`.
      let xQ : Fin Slist.length → ℚ := fun j => D.basicSolution (Fin.castAdd finRows.length j)
      have hxR : ∀ j, 0 ≤ (xQ j : ℝ) := fun j => Rat.cast_nonneg.mpr (hx0 j)
      have hAxR : ∀ i, ∑ j : Fin Slist.length, (A i j : ℝ) * (xQ j : ℝ) ≤ (b i : ℝ) := fun i => by
        have h := hAx i
        change ∑ j : Fin Slist.length, A i j * xQ j ≤ b i at h
        have hR : ((∑ j : Fin Slist.length, A i j * xQ j : ℚ) : ℝ) ≤ (b i : ℝ) :=
          Rat.cast_le.mpr h
        rw [hrat_sum] at hR; simpa only [Rat.cast_mul] using hR
      obtain ⟨pOpt, hpOpt_feas, hpOpt_rev⟩ := hreal_to_lp (fun j => (xQ j : ℝ)) hxR hAxR
      let objQ : ℚ≥0 := ⟨D.objConst, hobj0⟩
      have hrev_eq : (objQ : ℝ≥0) = revenue P pOpt := by
        rw [← NNReal.coe_inj, hpOpt_rev]
        have h1 : (∑ j : Fin Slist.length, (xQ j : ℝ)) = ((dotProduct c xQ : ℚ) : ℝ) := by
          rw [dotProduct]; simp only [c, one_mul]; rw [hrat_sum]
        rw [h1, hval]
        rfl
      apply le_antisymm
      · change WithBot.some ((objQ : ℝ≥0) : ℝ≥0∞) ≤ _
        rw [hrev_eq]
        exact le_optRev_of_isFeasible hpOpt_feas
      · rw [optRev_le_iff]
        intro q hq
        obtain ⟨hxq0, hAxq, hrevq⟩ := hfeas_to_real q hq
        -- Weak duality using rational dual `y = D.slackDual` cast to `ℝ`.
        have hy0 := slackDual_nonneg A b c hb0 hDrun
        have hyA := le_slackDual_vecMul A b c hb0 hDrun
        have hyb := slackDual_dotProduct A b c hb0 hDrun
        have hq_le_obj : (revenue P q : ℝ) ≤ (D.objConst : ℝ) := by
          let xq : Fin Slist.length → ℝ := fun j => ((q (Slist.get j)).toNNReal : ℝ)
          calc
            (revenue P q : ℝ) = ∑ j : Fin Slist.length, (1 : ℝ) * xq j := by
              rw [hrevq]; simp [xq]
            _ ≤ ∑ j : Fin Slist.length,
                  (∑ i : Fin finRows.length, (D.slackDual i : ℝ) * (A i j : ℝ)) * xq j := by
              refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (hxq0 j)
              have hj := hyA j
              change (1 : ℚ) ≤ ∑ i : Fin finRows.length, D.slackDual i * A i j at hj
              have hR : ((1 : ℚ) : ℝ) ≤
                  ((∑ i : Fin finRows.length, D.slackDual i * A i j : ℚ) : ℝ) :=
                Rat.cast_le.mpr hj
              rw [hrat_sum, Rat.cast_one] at hR; simpa only [Rat.cast_mul] using hR
            _ = ∑ i : Fin finRows.length,
                  (D.slackDual i : ℝ) * (∑ j : Fin Slist.length, (A i j : ℝ) * xq j) := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
            _ ≤ ∑ i : Fin finRows.length, (D.slackDual i : ℝ) * (b i : ℝ) :=
              Finset.sum_le_sum fun i _ =>
                mul_le_mul_of_nonneg_left (hAxq i) (Rat.cast_nonneg.mpr (hy0 i))
            _ = (D.objConst : ℝ) := by
              have hR : ((∑ i : Fin finRows.length, D.slackDual i * b i : ℚ) : ℝ) =
                  (D.objConst : ℝ) := congrArg (Rat.cast (K := ℝ)) hyb
              rw [hrat_sum] at hR; simpa only [Rat.cast_mul] using hR
        have hq_le_nn : revenue P q ≤ (objQ : ℝ≥0) := by
          rw [← NNReal.coe_le_coe]; exact hq_le_obj
        exact WithBot.coe_le_coe.mpr (ENNReal.coe_le_coe.mpr hq_le_nn)
    · -- Unbounded case: `optRev = WithBot.some ⊤`.
      rw [hDrun]
      simp only [coeWithBotNNRat, RootedTree.coeWithTopNNRat]
      symm
      cases hopt : optRev T P wR (exactSoldCommitment P S) with
      | bot =>
        exfalso
        obtain ⟨p0, hp0, _⟩ := hreal_to_lp 0 (fun _ => le_rfl) (fun i => by
          simpa using (Rat.cast_nonneg (K := ℝ)).mpr (hb0 i))
        exact absurd (optRev_eq_bot_iff.mp hopt) (not_not.mpr ⟨p0, hp0⟩)
      | coe r =>
        congr 1
        by_contra hrTop
        apply hUnbdd
        refine ⟨(Nat.ceil (r.toNNReal : ℝ) : ℚ), ?_⟩
        rintro val ⟨x, ⟨hx0, hAx⟩, rfl⟩
        have hxR : ∀ j, 0 ≤ (x j : ℝ) := fun j => Rat.cast_nonneg.mpr (hx0 j)
        have hAxR : ∀ i, ∑ j : Fin Slist.length, (A i j : ℝ) * (x j : ℝ) ≤ (b i : ℝ) := fun i => by
          have h := hAx i
          change ∑ j : Fin Slist.length, A i j * x j ≤ b i at h
          have hR : ((∑ j : Fin Slist.length, A i j * x j : ℚ) : ℝ) ≤ (b i : ℝ) :=
            Rat.cast_le.mpr h
          rw [hrat_sum] at hR; simpa only [Rat.cast_mul] using hR
        obtain ⟨p, hp_feas, hp_rev⟩ := hreal_to_lp (fun j => (x j : ℝ)) hxR hAxR
        have hle := le_optRev_of_isFeasible hp_feas
        rw [hopt, WithBot.coe_le_coe, ← ENNReal.coe_toNNReal hrTop, ENNReal.coe_le_coe] at hle
        have hval_eq : ((dotProduct c x : ℚ) : ℝ) = (revenue P p : ℝ) := by
          rw [hp_rev, dotProduct]; simp only [c, one_mul]; rw [hrat_sum]
        have hreal : ((dotProduct c x : ℚ) : ℝ) ≤ (Nat.ceil (r.toNNReal : ℝ) : ℝ) := by
          have h1 : (revenue P p : ℝ) ≤ (r.toNNReal : ℝ) := NNReal.coe_le_coe.mpr hle
          linarith [Nat.le_ceil (r.toNNReal : ℝ)]
        exact Rat.cast_le (K := ℝ).mp (by simpa using hreal)

/-- Combine a list of candidate sold subsets `Slist` in `TimeM ℕ` by taking the maximum of
`solveExactSoldTree` over all consistent subsets. -/
def solveConstantPriceableAux {V : Type*} [DecidableEq V] (t : RootedTree V) (P : Finset V)
    (w : V → ℚ≥0) (C : Commitment V) : List (List V) → TimeM ℕ (WithBot (WithTop ℚ≥0))
  | [] => pure ⊥
  | Slist :: rest => do
    let restVal ← solveConstantPriceableAux t P w C rest
    if C.yes ⊆ Slist.toFinset ∧ Disjoint C.no Slist.toFinset then
      let val ← solveExactSoldTree t P w Slist
      TimeM.tick 1
      pure (max val restVal)
    else
      TimeM.tick 1
      pure restVal

/-- Duplicate-free list of all sublists of a list `xs`. -/
def listSublists {V : Type*} : List V → List (List V)
  | [] => [[]]
  | x :: xs =>
    let rest := listSublists xs
    rest ++ rest.map (x :: ·)

theorem length_listSublists {V : Type*} (xs : List V) :
    (listSublists xs).length = 2 ^ xs.length := by
  induction xs with
  | nil => simp [listSublists]
  | cons x xs ih => simp [listSublists, ih, pow_succ, mul_two]

theorem sublist_of_mem_listSublists {V : Type*} {xs ys : List V} (h : ys ∈ listSublists xs) :
    ys.Sublist xs := by
  induction xs generalizing ys with
  | nil =>
    simp only [listSublists, List.mem_singleton] at h
    rw [h]
  | cons x xs ih =>
    simp only [listSublists, List.mem_append, List.mem_map] at h
    rcases h with h1 | ⟨zs, hzs, rfl⟩
    · exact List.Sublist.cons x (ih h1)
    · exact List.Sublist.cons_cons x (ih hzs)

theorem exists_mem_listSublists_toFinset {V : Type*} [DecidableEq V] {xs : List V} {S : Finset V}
    (hS : S ⊆ xs.toFinset) : ∃ ys ∈ listSublists xs, ys.toFinset = S := by
  induction xs generalizing S with
  | nil =>
    refine ⟨[], List.mem_singleton.mpr rfl, ?_⟩
    exact (Finset.subset_empty.mp (by simpa using hS)).symm
  | cons x xs ih =>
    rw [List.toFinset_cons] at hS
    by_cases hx : x ∈ S
    · have hsub : S.erase x ⊆ xs.toFinset := fun v hv =>
        (Finset.mem_insert.mp (hS (Finset.mem_of_mem_erase hv))).resolve_left
          (Finset.mem_erase.mp hv).1
      obtain ⟨zs, hzs, hzeq⟩ := ih hsub
      refine ⟨x :: zs, ?_, ?_⟩
      · simp only [listSublists, List.mem_append, List.mem_map]
        exact Or.inr ⟨zs, hzs, rfl⟩
      · rw [List.toFinset_cons, hzeq, Finset.insert_erase hx]
    · have hsub : S ⊆ xs.toFinset := fun v hv =>
        (Finset.mem_insert.mp (hS hv)).resolve_left (fun h => hx (h ▸ hv))
      obtain ⟨zs, hzs, hzeq⟩ := ih hsub
      exact ⟨zs, by simp [listSublists, hzs], hzeq⟩

/-- **Executable constant-`|P|` linear-time solver** (`lem:opt-time`, Section 3, lines 745–756 of
`arXiv:2607.16078`): given a rooted tree `t`, a duplicate-free list `Plist` of the priceable
vertices `P`, rational fixed weights `w : V → ℚ≥0`, and a commitment `C` on `P`, computes
`opt(T, w, C)` in `TimeM ℕ`. -/
def solveConstantPriceable {V : Type*} [DecidableEq V] (t : RootedTree V) (Plist : List V)
    (w : V → ℚ≥0) (C : Commitment V) : TimeM ℕ (WithBot (WithTop ℚ≥0)) :=
  solveConstantPriceableAux t Plist.toFinset w C (listSublists Plist)

/-- **Lemma `lem:opt-time` (correctness)** (Section 3, lines 745–756):
`solveConstantPriceable` returns the exact value `optRev T Plist.toFinset w C`. -/
theorem solveConstantPriceable_correct {V : Type*} [Finite V] [DecidableEq V]
    {T : SimpleGraph V} {t : RootedTree V} (ht : t.IsRootingOf T)
    (Plist : List V) (hPnodup : Plist.Nodup) (w : V → ℚ≥0) (C : Commitment V)
    (hYes : C.yes ⊆ Plist.toFinset) (hNo : C.no ⊆ Plist.toFinset) :
    coeWithBotNNRat (solveConstantPriceable t Plist w C).ret =
      optRev T Plist.toFinset (fun v => (w v : ℝ≥0)) C := by
  have hmax : ∀ a b : WithBot (WithTop ℚ≥0),
      coeWithBotNNRat (max a b) = max (coeWithBotNNRat a) (coeWithBotNNRat b) := by
    intro a b
    have hmono : ∀ x y : WithBot (WithTop ℚ≥0), x ≤ y →
        coeWithBotNNRat x ≤ coeWithBotNNRat y := by
      intro x y hxy
      cases x with
      | bot => exact bot_le
      | coe vx =>
        cases y with
        | bot => cases hxy
        | coe vy =>
          apply WithBot.coe_le_coe.mpr
          have hvy := WithBot.coe_le_coe.mp hxy
          cases vx with
          | top =>
            cases vy with
            | top => exact le_rfl
            | coe _ => cases hvy
          | coe qx =>
            cases vy with
            | top => exact le_top
            | coe qy =>
              exact ENNReal.coe_le_coe.mpr (by exact_mod_cast WithTop.coe_le_coe.mp hvy)
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab, max_eq_right (hmono a b hab)]
    · rw [max_eq_left hba, max_eq_left (hmono b a hba)]
  have haux : ∀ L : List (List V), (∀ ys ∈ L, ys.Sublist Plist) →
      coeWithBotNNRat (solveConstantPriceableAux t Plist.toFinset w C L).ret =
        ⨆ (ys : List V) (_ : ys ∈ L ∧ C.yes ⊆ ys.toFinset ∧ Disjoint C.no ys.toFinset),
          optRev T Plist.toFinset (fun v => (w v : ℝ≥0))
            (exactSoldCommitment Plist.toFinset ys.toFinset) := by
    intro L hL
    induction L with
    | nil =>
      simp [solveConstantPriceableAux, TimeM.ret_pure, coeWithBotNNRat]
    | cons ys rest ih =>
      have hsub : ys.Sublist Plist := hL ys List.mem_cons_self
      have hysNodup : ys.Nodup := hPnodup.sublist hsub
      have hysP : ys.toFinset ⊆ Plist.toFinset := fun v hv =>
        List.mem_toFinset.mpr (hsub.subset (List.mem_toFinset.mp hv))
      have ih' := ih fun zs hzs => hL zs (List.mem_cons_of_mem _ hzs)
      simp only [solveConstantPriceableAux, TimeM.ret_bind]
      by_cases hC : C.yes ⊆ ys.toFinset ∧ Disjoint C.no ys.toFinset
      · rw [ite_eq_left hC]
        simp only [TimeM.ret_bind, TimeM.ret_pure, hmax, ih',
          solveExactSoldTree_correct ht Plist.toFinset w ys hysNodup hysP]
        apply le_antisymm
        · refine max_le ?_ (iSup₂_le fun zs ⟨hzs, hCzs⟩ =>
            le_iSup₂ (f := fun (zs : List V)
              (_ : zs ∈ ys :: rest ∧ C.yes ⊆ zs.toFinset ∧ Disjoint C.no zs.toFinset) =>
              optRev T Plist.toFinset (fun v => (w v : ℝ≥0))
                (exactSoldCommitment Plist.toFinset zs.toFinset))
              zs ⟨List.mem_cons_of_mem _ hzs, hCzs⟩)
          exact le_iSup₂ (f := fun (zs : List V)
            (_ : zs ∈ ys :: rest ∧ C.yes ⊆ zs.toFinset ∧ Disjoint C.no zs.toFinset) =>
            optRev T Plist.toFinset (fun v => (w v : ℝ≥0))
              (exactSoldCommitment Plist.toFinset zs.toFinset))
            ys ⟨List.mem_cons_self, hC⟩
        · refine iSup₂_le fun zs ⟨hzs, hCzs⟩ => ?_
          rcases List.mem_cons.mp hzs with rfl | hrest
          · exact le_max_left _ _
          · exact le_trans (le_iSup₂ (f := fun (zs : List V)
              (_ : zs ∈ rest ∧ C.yes ⊆ zs.toFinset ∧ Disjoint C.no zs.toFinset) =>
              optRev T Plist.toFinset (fun v => (w v : ℝ≥0))
                (exactSoldCommitment Plist.toFinset zs.toFinset)) zs ⟨hrest, hCzs⟩)
              (le_max_right _ _)
      · rw [ite_eq_right hC]
        simp only [TimeM.ret_bind, TimeM.ret_pure, ih']
        apply le_antisymm
        · exact iSup₂_le fun zs ⟨hzs, hCzs⟩ =>
            le_iSup₂ (f := fun (zs : List V)
              (_ : zs ∈ ys :: rest ∧ C.yes ⊆ zs.toFinset ∧ Disjoint C.no zs.toFinset) =>
              optRev T Plist.toFinset (fun v => (w v : ℝ≥0))
                (exactSoldCommitment Plist.toFinset zs.toFinset))
              zs ⟨List.mem_cons_of_mem _ hzs, hCzs⟩
        · refine iSup₂_le fun zs ⟨hzs, hCzs⟩ => ?_
          rcases List.mem_cons.mp hzs with rfl | hrest
          · exact absurd hCzs hC
          · exact le_iSup₂ (f := fun (zs : List V)
              (_ : zs ∈ rest ∧ C.yes ⊆ zs.toFinset ∧ Disjoint C.no zs.toFinset) =>
              optRev T Plist.toFinset (fun v => (w v : ℝ≥0))
                (exactSoldCommitment Plist.toFinset zs.toFinset)) zs ⟨hrest, hCzs⟩
  rw [solveConstantPriceable, haux (listSublists Plist) (fun _ h => sublist_of_mem_listSublists h),
    optRev_eq_sup_sold_lp T Plist.toFinset (fun v => (w v : ℝ≥0)) C hYes hNo]
  apply le_antisymm
  · refine iSup₂_le fun ys ⟨hys, hYesY, hNoY⟩ => ?_
    have hsub := sublist_of_mem_listSublists hys
    have hysP : ys.toFinset ⊆ Plist.toFinset := fun v hv =>
      List.mem_toFinset.mpr (hsub.subset (List.mem_toFinset.mp hv))
    exact le_iSup₂ (f := fun (S : Finset V)
      (_ : S ⊆ Plist.toFinset ∧ C.yes ⊆ S ∧ Disjoint C.no S) =>
      optRev T Plist.toFinset (fun v => (w v : ℝ≥0)) (exactSoldCommitment Plist.toFinset S))
      ys.toFinset ⟨hysP, hYesY, hNoY⟩
  · refine iSup₂_le fun S ⟨hSP, hYesS, hNoS⟩ => ?_
    obtain ⟨ys, hys, hyseq⟩ := exists_mem_listSublists_toFinset hSP
    rw [← hyseq]
    exact le_iSup₂ (f := fun (ys : List V)
      (_ : ys ∈ listSublists Plist ∧ C.yes ⊆ ys.toFinset ∧ Disjoint C.no ys.toFinset) =>
      optRev T Plist.toFinset (fun v => (w v : ℝ≥0))
        (exactSoldCommitment Plist.toFinset ys.toFinset))
      ys ⟨hys, hyseq.symm ▸ hYesS, hyseq.symm ▸ hNoS⟩

/-- Explicit constant multiplier `C(k)` for Lemma `lem:opt-time`: depends ONLY on `k = |P|`. -/
def optTimeConst (k : ℕ) : ℕ :=
  2 ^ k * (2 * (2 ^ k + 1) + lpStepBound k + 1)

/-- **Lemma `lem:opt-time` (linear runtime for constant `|P|`)** (Section 3, lines 745–756 of
`arXiv:2607.16078`): the `TimeM ℕ` cost of `solveConstantPriceable` is at most
`optTimeConst Plist.length * (t.size + 1)`, i.e., `O_{|P|}(|V|)`. -/
theorem solveConstantPriceable_time_le {V : Type*} [DecidableEq V] (t : RootedTree V)
    (Plist : List V) (w : V → ℚ≥0) (C : Commitment V) :
    (solveConstantPriceable t Plist w C).time ≤
      optTimeConst Plist.length * (t.size + 1) := by
  have haux : ∀ L : List (List V), (∀ ys ∈ L, ys.length ≤ Plist.length) →
      (solveConstantPriceableAux t Plist.toFinset w C L).time ≤
        L.length * ((2 ^ Plist.length + 1) * (2 * t.size + 1) + lpStepBound Plist.length + 1) := by
    intro L hL
    induction L with
    | nil => simp [solveConstantPriceableAux, TimeM.time_pure]
    | cons ys rest ih =>
      have hylen : ys.length ≤ Plist.length := hL ys List.mem_cons_self
      have ih' := ih fun zs hzs => hL zs (List.mem_cons_of_mem _ hzs)
      simp only [solveConstantPriceableAux, List.length_cons, TimeM.time_bind]
      have hstep : (solveExactSoldTree t Plist.toFinset w ys).time ≤
          (2 ^ Plist.length + 1) * (2 * t.size + 1) + lpStepBound Plist.length := by
        refine (solveExactSoldTree_time_le t Plist.toFinset w ys).trans ?_
        have hpow : 2 ^ ys.length ≤ 2 ^ Plist.length := Nat.pow_le_pow_right (by omega) hylen
        have hlp : lpStepBound ys.length ≤ lpStepBound Plist.length := by
          dsimp only [lpStepBound]
          have hsum : ys.length + 2 ^ ys.length ≤ Plist.length + 2 ^ Plist.length :=
            Nat.add_le_add hylen hpow
          have hch : (ys.length + 2 ^ ys.length).choose (2 ^ ys.length) ≤
              (Plist.length + 2 ^ Plist.length).choose (2 ^ Plist.length) := by
            calc
              (ys.length + 2 ^ ys.length).choose (2 ^ ys.length)
                  = (ys.length + 2 ^ ys.length).choose ys.length :=
                    Nat.choose_symm_of_eq_add (add_comm _ _)
              _ ≤ (ys.length + 2 ^ Plist.length).choose ys.length :=
                    Nat.choose_le_choose _ (Nat.add_le_add_left hpow _)
              _ = (ys.length + 2 ^ Plist.length).choose (2 ^ Plist.length) :=
                    Nat.choose_symm_of_eq_add rfl
              _ ≤ (Plist.length + 2 ^ Plist.length).choose (2 ^ Plist.length) :=
                    Nat.choose_le_choose _ (Nat.add_le_add_right hylen _)
          exact Nat.mul_le_mul (Nat.add_le_add_right hch 1)
            (Nat.add_le_add_right (Nat.mul_le_mul hsum hsum) 1)
        exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add_right hpow 1)) hlp
      split_ifs
      · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
        calc
          (solveConstantPriceableAux t Plist.toFinset w C rest).time +
              ((solveExactSoldTree t Plist.toFinset w ys).time + 1)
              ≤ rest.length * ((2 ^ Plist.length + 1) * (2 * t.size + 1) +
                  lpStepBound Plist.length + 1) +
                ((2 ^ Plist.length + 1) * (2 * t.size + 1) + lpStepBound Plist.length + 1) := by
                  omega
          _ = (rest.length + 1) * ((2 ^ Plist.length + 1) * (2 * t.size + 1) +
                lpStepBound Plist.length + 1) := by ring
      · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
        calc
          (solveConstantPriceableAux t Plist.toFinset w C rest).time + 1
              ≤ rest.length * ((2 ^ Plist.length + 1) * (2 * t.size + 1) +
                  lpStepBound Plist.length + 1) +
                ((2 ^ Plist.length + 1) * (2 * t.size + 1) + lpStepBound Plist.length + 1) := by
                  omega
          _ = (rest.length + 1) * ((2 ^ Plist.length + 1) * (2 * t.size + 1) +
                lpStepBound Plist.length + 1) := by ring
  have h1 := haux (listSublists Plist) fun ys h => (sublist_of_mem_listSublists h).length_le
  rw [length_listSublists] at h1
  refine h1.trans ?_
  dsimp only [optTimeConst]
  have h2 : (2 ^ Plist.length + 1) * (2 * t.size + 1) + lpStepBound Plist.length + 1 ≤
      (2 * (2 ^ Plist.length + 1) + lpStepBound Plist.length + 1) * (t.size + 1) := by
    have hmul : (2 ^ Plist.length + 1) * (2 * t.size + 1) ≤
        2 * (2 ^ Plist.length + 1) * (t.size + 1) := by
      have : 2 * t.size + 1 ≤ 2 * (t.size + 1) := by omega
      calc (2 ^ Plist.length + 1) * (2 * t.size + 1)
          ≤ (2 ^ Plist.length + 1) * (2 * (t.size + 1)) := Nat.mul_le_mul_left _ this
        _ = 2 * (2 ^ Plist.length + 1) * (t.size + 1) := by ring
    have hlp : lpStepBound Plist.length + 1 ≤ (lpStepBound Plist.length + 1) * (t.size + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    calc (2 ^ Plist.length + 1) * (2 * t.size + 1) + lpStepBound Plist.length + 1
        ≤ 2 * (2 ^ Plist.length + 1) * (t.size + 1) +
            (lpStepBound Plist.length + 1) * (t.size + 1) := by omega
      _ = (2 * (2 ^ Plist.length + 1) + lpStepBound Plist.length + 1) * (t.size + 1) := by ring
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ h2

end ConstantPriceableSolver

end TreeMinVCAndOptTime

end Papers.arxiv_2607_16078
