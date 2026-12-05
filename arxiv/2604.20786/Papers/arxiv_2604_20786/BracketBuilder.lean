module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leon Kellerhals, Mitja Krebs, André
   Nichterlein, Stefan Schmid, "Designing Approximate Binary Trees for Trees", arXiv:2604.20786,
   https://arxiv.org/abs/2604.20786. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2604_20786.BinaryTreeGraph
public import Papers.arxiv_2604_20786.LowerBound

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Section 4: `Bracket Builder` and 3-Approximation With Steiner Nodes

This module formalizes Section 4 (`ssec:steiner-approx`, `main.tex:651-760`) and Appendix Table 1
(`tab:bound-ratios`, `main.tex:1008-1066`) of Kellerhals, Krebs, Nichterlein, and Schmid
(*Designing Approximate Binary Trees for Trees*, `arXiv:2604.20786`).

## Main definitions

* `Papers.arxiv_2604_20786.SteinerVertex`: disjoint union of original tree vertices `real v`
  and tagged Steiner nodes `steiner owner path`.
* `Papers.arxiv_2604_20786.RootedChildrenRep`: children-list adjacency representation of a
  rooted tree `(G, hG, r)`.
* `Papers.arxiv_2604_20786.bracketBuilderM`: linear-time `Cslib.Algorithms.Lean.TimeM ℕ`
  implementation of Algorithm `Bracket Builder`.
* `Papers.arxiv_2604_20786.bracketBuilderTree`,
  `Papers.arxiv_2604_20786.bracketBuilderGraph`: the binary tree with Steiner nodes produced by
  `Bracket Builder` and its induced `SimpleGraph`.

## Main results

* `Papers.arxiv_2604_20786.bracketBuilderM_time_le`: linear running time `≤ 5 * |V(G)|`.
* `Papers.arxiv_2604_20786.bracketBuilder_steinerCount_eq`: the number of introduced Steiner
  nodes equals `rootedLeaves G hG r - 1` (hence bounded by the number of leaves in `G` and
  strictly less than `|V(G)|`).
* `Papers.arxiv_2604_20786.bracketBuilder_isBinaryTree`: the output is a rooted binary tree.
* `Papers.arxiv_2604_20786.first_phase_vertexCost_le`: **Lemma `lem:first-phase`**
  (`main.tex:721-727`): `cost_H(v) ≤ c_v * (⌈log₂ c_v⌉ + 1)`.
* `Papers.arxiv_2604_20786.table_bound_ratios_lt_128`: verification of Appendix Table 1
  (`tab:bound-ratios`, `main.tex:1008-1066`) for all `c < 128`.
* `Papers.arxiv_2604_20786.approximation_steiner`: **Lemma `lem:approximation-steiner`**
  (`main.tex:739-760`): `TBT-SN` admits a linear-time `3`-approximation employing `O(n)`
  Steiner nodes.
-/

public section

namespace Papers.arxiv_2604_20786

open SimpleGraph Cslib.Algorithms.Lean

section SteinerTypes

/-- Vertex type for `TBT-SN`: either an original vertex `real v` of `G` or a Steiner node
`steiner owner path` created in the bracket `T'_owner` at binary address `path`. -/
inductive SteinerVertex (V : Type*) where
  | real (v : V)
  | steiner (owner : V) (path : List Bool)
  deriving DecidableEq

/-- Predicate identifying Steiner nodes. -/
@[expose] def SteinerVertex.isSteiner {V : Type*} : SteinerVertex V → Bool
  | .real _ => false
  | .steiner _ _ => true

/-- Canonical embedding `V ↪ SteinerVertex V`. -/
def SteinerVertex.realEmb (V : Type*) : V ↪ SteinerVertex V where
  toFun := SteinerVertex.real
  inj' _ _ h := by cases h; rfl

/-- Number of Steiner nodes occurring in a `BinaryTree (SteinerVertex V)`. -/
@[expose] def steinerCount {V : Type*} : BinaryTree (SteinerVertex V) → ℕ
  | .nil => 0
  | .node (.real _) l r => steinerCount l + steinerCount r
  | .node (.steiner _ _) l r => 1 + steinerCount l + steinerCount r

@[simp]
theorem steinerCount_nil {V : Type*} :
    steinerCount (BinaryTree.nil : BinaryTree (SteinerVertex V)) = 0 := rfl

@[simp]
theorem steinerCount_node_real {V : Type*} (v : V) (l r : BinaryTree (SteinerVertex V)) :
    steinerCount (.node (.real v) l r) = steinerCount l + steinerCount r := rfl

@[simp]
theorem steinerCount_node_steiner {V : Type*} (u : V) (p : List Bool)
    (l r : BinaryTree (SteinerVertex V)) :
    steinerCount (.node (.steiner u p) l r) = 1 + steinerCount l + steinerCount r := rfl

/-- Projection lemmas for `TimeM.pure`, `TimeM.bind`, and `TimeM.tick` (universe-polymorphic). -/
theorem timeM_ret_pure {α : Type*} (a : α) : (TimeM.pure a : TimeM ℕ α).ret = a := rfl

theorem timeM_time_pure {α : Type*} (a : α) : (TimeM.pure a : TimeM ℕ α).time = 0 := rfl

theorem timeM_ret_bind {α β : Type*} (m : TimeM ℕ α) (f : α → TimeM ℕ β) :
    (TimeM.bind m f).ret = (f m.ret).ret := rfl

theorem timeM_time_bind {α β : Type*} (m : TimeM ℕ α) (f : α → TimeM ℕ β) :
    (TimeM.bind m f).time = m.time + (f m.ret).time := rfl

theorem timeM_time_tick (c : ℕ) : (TimeM.tick c : TimeM ℕ Unit).time = c := rfl

/-- Adjacency-list children representation of a rooted tree `(G, hG, r)`. -/
structure RootedChildrenRep {V : Type*} (G : SimpleGraph V) (hG : G.IsTree) (r : V) where
  /-- Distinct list of children of each vertex `u` in `(G, r)`. -/
  children : V → List V
  /-- Every children list is duplicate-free. -/
  nodup : ∀ u : V, (children u).Nodup
  /-- Membership matches the rooted-tree child relation. -/
  mem_iff : ∀ u v : V, v ∈ children u ↔ hG.IsChild r u v

/-- Every finite rooted tree admits a `RootedChildrenRep`. -/
noncomputable def RootedChildrenRep.ofIsTree {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.IsTree) (r : V) : RootedChildrenRep G hG r where
  children u := by
    classical
    exact (hG.childrenFinset r u).toList
  nodup u := by
    classical
    exact Finset.nodup_toList _
  mem_iff u v := by
    classical
    simp [Finset.mem_toList]

theorem RootedChildrenRep.length_children {V : Type*} [Finite V]
    {G : SimpleGraph V} {hG : G.IsTree} {r : V}
    (rep : RootedChildrenRep G hG r) (u : V) :
    (rep.children u).length = numChildren G hG r u := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  rw [numChildren_eq_card_childrenFinset G hG r u]
  have hto : (rep.children u).toFinset = hG.childrenFinset r u := by
    ext v
    rw [List.mem_toFinset, rep.mem_iff, hG.mem_childrenFinset_iff]
  rw [← hto, List.toFinset_card_of_nodup (rep.nodup u)]

end SteinerTypes

section BracketBuilderAlgorithm

variable {V : Type*}

/-- Time-accounted list length charging `1` tick per element plus `1` for `nil`. -/
def listLengthM {α : Type*} : List α → TimeM ℕ ℕ
  | [] => TimeM.bind (TimeM.tick 1 : TimeM ℕ Unit) fun _ ↦ TimeM.pure 0
  | _ :: xs =>
    TimeM.bind (TimeM.tick 1 : TimeM ℕ Unit) fun _ ↦
      TimeM.bind (listLengthM xs) fun n ↦ TimeM.pure (n + 1)

theorem listLengthM_ret {α : Type*} (xs : List α) : (listLengthM xs).ret = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ xs ih =>
    simp [listLengthM, timeM_ret_bind, timeM_ret_pure, ih]

theorem listLengthM_time {α : Type*} (xs : List α) : (listLengthM xs).time = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons _ xs ih =>
    simp [listLengthM, timeM_time_bind, timeM_time_pure, ih]
    omega

/-- Linear-time balanced full binary bracket construction consuming the first `k` children from
`xs` in `2k - 1` elementary steps (plus recursive calls `buildChild`), creating `k - 1` Steiner
nodes all having two children and height `⌈log₂ k⌉`. -/
def buildBracketGo (owner : V)
    (buildChild : V → TimeM ℕ (BinaryTree (SteinerVertex V))) :
    ℕ → List Bool → List V → TimeM ℕ (BinaryTree (SteinerVertex V) × List V)
  | 0, _, xs => TimeM.pure (.nil, xs)
  | 1, _, x :: rest =>
    TimeM.bind (TimeM.tick 1 : TimeM ℕ Unit) fun _ ↦
      TimeM.bind (buildChild x) fun tx ↦ TimeM.pure (tx, rest)
  | 1, _, [] => TimeM.pure (.nil, [])
  | k + 2, path, xs =>
    let k₁ := (k + 2) / 2
    let k₂ := (k + 2) - k₁
    TimeM.bind (buildBracketGo owner buildChild k₁ (false :: path) xs) fun p₁ ↦
      TimeM.bind (buildBracketGo owner buildChild k₂ (true :: path) p₁.2) fun p₂ ↦
        TimeM.bind (TimeM.tick 1 : TimeM ℕ Unit) fun _ ↦
          TimeM.pure (.node (.steiner owner path) p₁.1 p₂.1, p₂.2)
termination_by k _ _ => k
decreasing_by all_goals omega

/-- Fuel-bounded recursive pass of Algorithm `Bracket Builder` (`main.tex:661-720`). -/
def bracketBuilderGo (children : V → List V) :
    ℕ → V → TimeM ℕ (BinaryTree (SteinerVertex V))
  | 0, u => TimeM.pure (.node (.real u) .nil .nil)
  | fuel + 1, u =>
    let cs := children u
    TimeM.bind (listLengthM cs) fun k ↦
      match k with
      | 0 =>
        TimeM.bind (TimeM.tick 1 : TimeM ℕ Unit) fun _ ↦
          TimeM.pure (.node (.real u) .nil .nil)
      | _ + 1 =>
        TimeM.bind (buildBracketGo u (bracketBuilderGo children fuel) k [] cs) fun p ↦
          TimeM.bind (TimeM.tick 1 : TimeM ℕ Unit) fun _ ↦
            TimeM.pure (.node (.real u) p.1 .nil)

/-- Full Algorithm `Bracket Builder` (`main.tex:661-720`) in `TimeM ℕ`, taking a rooted-tree
children representation on `n = Fintype.card V` vertices. -/
def bracketBuilderM [Fintype V] {G : SimpleGraph V} {hG : G.IsTree} {r : V}
    (rep : RootedChildrenRep G hG r) : TimeM ℕ (BinaryTree (SteinerVertex V)) :=
  bracketBuilderGo rep.children (Fintype.card V) r

/-- The `BinaryTree (SteinerVertex V)` constructed by `Bracket Builder`. -/
def bracketBuilderTree [Fintype V] {G : SimpleGraph V} {hG : G.IsTree} {r : V}
    (rep : RootedChildrenRep G hG r) : BinaryTree (SteinerVertex V) :=
  (bracketBuilderM rep).ret

/-- Induced `SimpleGraph` on the vertices (real + Steiner) of `bracketBuilderTree rep`. -/
def bracketBuilderGraph [Fintype V] {G : SimpleGraph V} {hG : G.IsTree} {r : V}
    (rep : RootedChildrenRep G hG r) :
    SimpleGraph {x : SteinerVertex V // x ∈ btNodes (bracketBuilderTree rep)} :=
  btSubgraph (bracketBuilderTree rep)

end BracketBuilderAlgorithm

section BracketProperties

variable {V : Type*}

private lemma clog_two_half_add_one {k : ℕ} (hk : 2 ≤ k) :
    Nat.clog 2 ((k + 1) / 2) + 1 ≤ Nat.clog 2 k := by
  have hpos : 1 ≤ Nat.clog 2 k := by
    rw [Nat.one_le_iff_ne_zero]
    intro h0
    have hle : k ≤ 2 ^ 0 := (Nat.clog_le_iff_le_pow (by norm_num)).mp (by omega)
    omega
  set d := Nat.clog 2 k - 1
  have hd : d + 1 = Nat.clog 2 k := by omega
  rw [← hd, Nat.add_le_add_iff_right, Nat.clog_le_iff_le_pow (by norm_num)]
  have hk_le : k ≤ 2 ^ (d + 1) := by
    rw [hd]
    exact Nat.le_pow_clog (by norm_num) k
  rw [Nat.pow_succ] at hk_le
  omega

private lemma clog_two_div_two_add_one {k : ℕ} (hk : 2 ≤ k) :
    Nat.clog 2 (k / 2) + 1 ≤ Nat.clog 2 k := by
  exact (Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega : k / 2 ≤ (k + 1) / 2)) 1).trans
    (clog_two_half_add_one hk)

/-- Comprehensive structural specification of `buildBracketGo` for `1 ≤ k ≤ xs.length`. -/
private lemma buildBracketGo_spec (owner : V)
    (buildChild : V → TimeM ℕ (BinaryTree (SteinerVertex V))) :
    ∀ (k : ℕ) (path : List Bool) (xs : List V), 1 ≤ k → k ≤ xs.length →
      let res := buildBracketGo owner buildChild k path xs
      res.ret.2 = xs.drop k ∧
      res.time = (2 * k - 1) + ((xs.take k).map fun x ↦ (buildChild x).time).sum ∧
      steinerCount res.ret.1 =
        (k - 1) + ((xs.take k).map fun x ↦ steinerCount (buildChild x).ret).sum ∧
      (∀ z ∈ btNodes res.ret.1,
        (∃ p', z = .steiner owner p' ∧ path <:+ p') ∨
          ∃ x ∈ xs.take k, z ∈ btNodes (buildChild x).ret) ∧
      (∀ x ∈ xs.take k, ∀ z ∈ btNodes (buildChild x).ret, z ∈ btNodes res.ret.1) ∧
      ((∀ x ∈ xs.take k, (buildChild x).ret ≠ .nil) → res.ret.1 ≠ .nil) ∧
      ((∀ x ∈ xs.take k, btNodup (buildChild x).ret) →
        (xs.take k).Nodup →
        (∀ x ∈ xs.take k, ∀ y ∈ xs.take k, x ≠ y →
          List.Disjoint (btNodes (buildChild x).ret) (btNodes (buildChild y).ret)) →
        (∀ x ∈ xs.take k, ∀ p', SteinerVertex.steiner owner p' ∉ btNodes (buildChild x).ret) →
        btNodup res.ret.1) ∧
      (∀ [DecidableEq V],
        (∀ x ∈ xs.take k, btNodup (buildChild x).ret) →
        (xs.take k).Nodup →
        (∀ x ∈ xs.take k, ∀ y ∈ xs.take k, x ≠ y →
          List.Disjoint (btNodes (buildChild x).ret) (btNodes (buildChild y).ret)) →
        (∀ x ∈ xs.take k, ∀ p', SteinerVertex.steiner owner p' ∉ btNodes (buildChild x).ret) →
        ∀ x ∈ xs.take k, ∀ z ∈ btNodes (buildChild x).ret,
          btDepth res.ret.1 z ≤ Nat.clog 2 k + btDepth (buildChild x).ret z)
  | 0, _, _, hk, _ => by omega
  | 1, path, [], _, hlen => by simp at hlen
  | 1, path, x :: rest, _, _ => by
    simp only [buildBracketGo, timeM_ret_bind, timeM_ret_pure, timeM_time_bind, timeM_time_pure,
      timeM_time_tick, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.sub_self,
      Nat.zero_add, Nat.clog_one_right, List.mem_singleton]
    refine ⟨trivial, trivial, trivial, fun z hz ↦ Or.inr ⟨x, rfl, hz⟩,
      fun y hy z hz ↦ hy ▸ hz, fun hne ↦ hne x rfl, fun hnd _ _ _ ↦ hnd x rfl, ?_⟩
    intro _ hnd _ _ _ y hy z _
    subst hy
    omega
  | k + 2, path, xs, _, hlen => by
    set n := k + 2
    set k₁ := n / 2
    set k₂ := n - k₁
    have hk₁_ge : 1 ≤ k₁ := by omega
    have hk₂_ge : 1 ≤ k₂ := by omega
    have hk₁_le : k₁ ≤ xs.length := by omega
    have ih₁ := buildBracketGo_spec owner buildChild k₁ (false :: path) xs hk₁_ge hk₁_le
    obtain ⟨hdrop₁, htime₁, hst₁, hmem₁, hsub₁, hne₁, hnd₁, hdep₁⟩ := ih₁
    have hk₂_le : k₂ ≤ (xs.drop k₁).length := by simp; omega
    have ih₂ := buildBracketGo_spec owner buildChild k₂ (true :: path) (xs.drop k₁) hk₂_ge hk₂_le
    obtain ⟨hdrop₂, htime₂, hst₂, hmem₂, hsub₂, hne₂, hnd₂, hdep₂⟩ := ih₂
    have htake_split : xs.take n = xs.take k₁ ++ (xs.drop k₁).take k₂ := by
      have : k₁ + k₂ = n := by omega
      rw [← this, List.take_add]
    set res₁ := buildBracketGo owner buildChild k₁ (false :: path) xs
    set res₂ := buildBracketGo owner buildChild k₂ (true :: path) res₁.ret.2
    have hres₂_eq : res₂ = buildBracketGo owner buildChild k₂ (true :: path) (xs.drop k₁) := by
      dsimp only [res₂]
      rw [hdrop₁]
    have hret_eq : (buildBracketGo owner buildChild n path xs).ret =
        (.node (.steiner owner path) res₁.ret.1 res₂.ret.1, res₂.ret.2) := by
      change (buildBracketGo owner buildChild (k + 2) path xs).ret = _
      simp [buildBracketGo, timeM_ret_bind, timeM_ret_pure, res₁, res₂, n, k₁, k₂]
    have htime_eq : (buildBracketGo owner buildChild n path xs).time =
        res₁.time + res₂.time + 1 := by
      change (buildBracketGo owner buildChild (k + 2) path xs).time = _
      simp [buildBracketGo, timeM_time_bind, timeM_time_pure, res₁, res₂, n, k₁, k₂]
      omega
    have hdrop_final : res₂.ret.2 = xs.drop n := by
      rw [hres₂_eq, hdrop₂, List.drop_drop]
      congr 1
      omega
    have hst_final : steinerCount (.node (.steiner owner path) res₁.ret.1 res₂.ret.1) =
        (n - 1) + ((xs.take n).map fun x ↦ steinerCount (buildChild x).ret).sum := by
      rw [steinerCount, hst₁, hres₂_eq, hst₂, htake_split, List.map_append, List.sum_append]
      omega
    have htime_final : res₁.time + res₂.time + 1 =
        (2 * n - 1) + ((xs.take n).map fun x ↦ (buildChild x).time).sum := by
      rw [htime₁, hres₂_eq, htime₂, htake_split, List.map_append, List.sum_append]
      omega
    have hmem_final : ∀ z ∈ btNodes (.node (.steiner owner path) res₁.ret.1 res₂.ret.1),
        (∃ p', z = .steiner owner p' ∧ path <:+ p') ∨
          ∃ x ∈ xs.take n, z ∈ btNodes (buildChild x).ret := by
      intro z hz
      rcases mem_btNodes_node.mp hz with rfl | hl | hr
      · exact Or.inl ⟨path, rfl, List.suffix_refl path⟩
      · rcases hmem₁ z hl with ⟨p', rfl, hsuf⟩ | ⟨x, hx, hzx⟩
        · exact Or.inl ⟨p', rfl, (List.suffix_cons false path).trans hsuf⟩
        · exact Or.inr ⟨x, htake_split ▸ List.mem_append_left _ hx, hzx⟩
      · rw [hres₂_eq] at hr
        rcases hmem₂ z hr with ⟨p', rfl, hsuf⟩ | ⟨x, hx, hzx⟩
        · exact Or.inl ⟨p', rfl, (List.suffix_cons true path).trans hsuf⟩
        · exact Or.inr ⟨x, htake_split ▸ List.mem_append_right _ hx, hzx⟩
    have hsub_final : ∀ x ∈ xs.take n, ∀ z ∈ btNodes (buildChild x).ret,
        z ∈ btNodes (.node (.steiner owner path) res₁.ret.1 res₂.ret.1) := by
      intro x hx z hz
      rw [htake_split, List.mem_append] at hx
      rcases hx with hx₁ | hx₂
      · exact mem_btNodes_node.mpr (Or.inr (Or.inl (hsub₁ x hx₁ z hz)))
      · rw [hres₂_eq]
        exact mem_btNodes_node.mpr (Or.inr (Or.inr (hsub₂ x hx₂ z hz)))
    have hnodup_final :
        (∀ x ∈ xs.take n, btNodup (buildChild x).ret) →
        (xs.take n).Nodup →
        (∀ x ∈ xs.take n, ∀ y ∈ xs.take n, x ≠ y →
          List.Disjoint (btNodes (buildChild x).ret) (btNodes (buildChild y).ret)) →
        (∀ x ∈ xs.take n, ∀ p', SteinerVertex.steiner owner p' ∉ btNodes (buildChild x).ret) →
        btNodup (.node (.steiner owner path) res₁.ret.1 res₂.ret.1) := by
      intro hndc hxs_nd hdisjc hnost
      rw [htake_split] at hxs_nd
      have hxs_nd₁ : (xs.take k₁).Nodup := (List.nodup_append.mp hxs_nd).1
      have hxs_nd₂ : ((xs.drop k₁).take k₂).Nodup := (List.nodup_append.mp hxs_nd).2.1
      have hxs_disj : ∀ x ∈ xs.take k₁, ∀ y ∈ (xs.drop k₁).take k₂, x ≠ y :=
        (List.nodup_append.mp hxs_nd).2.2
      have hnd_l : btNodup res₁.ret.1 := hnd₁
        (fun x hx ↦ hndc x (htake_split ▸ List.mem_append_left _ hx)) hxs_nd₁
        (fun x hx y hy hxy ↦ hdisjc x (htake_split ▸ List.mem_append_left _ hx)
          y (htake_split ▸ List.mem_append_left _ hy) hxy)
        (fun x hx ↦ hnost x (htake_split ▸ List.mem_append_left _ hx))
      have hnd_r : btNodup res₂.ret.1 := by
        rw [hres₂_eq]
        exact hnd₂
          (fun x hx ↦ hndc x (htake_split ▸ List.mem_append_right _ hx)) hxs_nd₂
          (fun x hx y hy hxy ↦ hdisjc x (htake_split ▸ List.mem_append_right _ hx)
            y (htake_split ▸ List.mem_append_right _ hy) hxy)
          (fun x hx ↦ hnost x (htake_split ▸ List.mem_append_right _ hx))
      rw [btNodup_node_iff]
      refine ⟨?_, ?_, ?_, hnd_l, hnd_r⟩
      · intro hmem
        rcases hmem₁ _ hmem with ⟨p', hp', hsuf⟩ | ⟨x, hx, hzx⟩
        · injection hp' with _ hp_eq
          have hlen_suf := hsuf.length_le
          rw [← hp_eq, List.length_cons] at hlen_suf
          omega
        · exact hnost x (htake_split ▸ List.mem_append_left _ hx) path hzx
      · intro hmem
        rw [hres₂_eq] at hmem
        rcases hmem₂ _ hmem with ⟨p', hp', hsuf⟩ | ⟨x, hx, hzx⟩
        · injection hp' with _ hp_eq
          have hlen_suf := hsuf.length_le
          rw [← hp_eq, List.length_cons] at hlen_suf
          omega
        · exact hnost x (htake_split ▸ List.mem_append_right _ hx) path hzx
      · intro z hzl hzr
        rw [hres₂_eq] at hzr
        rcases hmem₁ z hzl with ⟨p₁, rfl, hsuf₁⟩ | ⟨x, hx, hzx⟩
        · rcases hmem₂ _ hzr with ⟨p₂, hp₂, hsuf₂⟩ | ⟨y, hy, hzy⟩
          · injection hp₂ with _ hp_eq
            subst hp_eq
            obtain ⟨l₁, hl₁⟩ := hsuf₁
            obtain ⟨l₂, hl₂⟩ := hsuf₂
            have heq : l₁ ++ false :: path = l₂ ++ true :: path := hl₁.trans hl₂.symm
            have hrev : (l₁ ++ false :: path).reverse = (l₂ ++ true :: path).reverse :=
              congrArg List.reverse heq
            simp only [List.reverse_append, List.reverse_cons, List.append_assoc] at hrev
            have hcancel := List.append_cancel_left hrev
            simp at hcancel
          · exact hnost y (htake_split ▸ List.mem_append_right _ hy) p₁ hzy
        · rcases hmem₂ z hzr with ⟨p₂, rfl, _⟩ | ⟨y, hy, hzy⟩
          · exact hnost x (htake_split ▸ List.mem_append_left _ hx) p₂ hzx
          · exact hdisjc x (htake_split ▸ List.mem_append_left _ hx)
              y (htake_split ▸ List.mem_append_right _ hy) (hxs_disj x hx y hy) hzx hzy
    have hdep_final : ∀ [DecidableEq V],
        (∀ x ∈ xs.take n, btNodup (buildChild x).ret) →
        (xs.take n).Nodup →
        (∀ x ∈ xs.take n, ∀ y ∈ xs.take n, x ≠ y →
          List.Disjoint (btNodes (buildChild x).ret) (btNodes (buildChild y).ret)) →
        (∀ x ∈ xs.take n, ∀ p', SteinerVertex.steiner owner p' ∉ btNodes (buildChild x).ret) →
        ∀ x ∈ xs.take n, ∀ z ∈ btNodes (buildChild x).ret,
          btDepth (.node (.steiner owner path) res₁.ret.1 res₂.ret.1) z ≤
            Nat.clog 2 n + btDepth (buildChild x).ret z := by
      intro _ hndc hxs_nd hdisjc hnost x hx z hz
      have hnd_all := hnodup_final hndc hxs_nd hdisjc hnost
      rw [htake_split] at hxs_nd
      have hxs_nd₁ : (xs.take k₁).Nodup := (List.nodup_append.mp hxs_nd).1
      have hxs_nd₂ : ((xs.drop k₁).take k₂).Nodup := (List.nodup_append.mp hxs_nd).2.1
      rw [htake_split, List.mem_append] at hx
      rcases hx with hx₁ | hx₂
      · rw [btDepth_node_left hnd_all (hsub₁ x hx₁ z hz)]
        have h1 := hdep₁
          (fun y hy ↦ hndc y (htake_split ▸ List.mem_append_left _ hy)) hxs_nd₁
          (fun a ha b hb hab ↦ hdisjc a (htake_split ▸ List.mem_append_left _ ha)
            b (htake_split ▸ List.mem_append_left _ hb) hab)
          (fun y hy ↦ hnost y (htake_split ▸ List.mem_append_left _ hy)) x hx₁ z hz
        have hclog := clog_two_div_two_add_one (by omega : 2 ≤ n)
        have hclog_k₁ : Nat.clog 2 k₁ = Nat.clog 2 (n / 2) := rfl
        omega
      · have hzr : z ∈ btNodes res₂.ret.1 := by
          rw [hres₂_eq]
          exact hsub₂ x hx₂ z hz
        rw [btDepth_node_right hnd_all hzr, hres₂_eq]
        have h2 := hdep₂
          (fun y hy ↦ hndc y (htake_split ▸ List.mem_append_right _ hy)) hxs_nd₂
          (fun a ha b hb hab ↦ hdisjc a (htake_split ▸ List.mem_append_right _ ha)
            b (htake_split ▸ List.mem_append_right _ hb) hab)
          (fun y hy ↦ hnost y (htake_split ▸ List.mem_append_right _ hy)) x hx₂ z hz
        have hclog := clog_two_half_add_one (by omega : 2 ≤ n)
        have hclog_k₂ : Nat.clog 2 k₂ = Nat.clog 2 ((n + 1) / 2) := by
          congr 1
          omega
        omega
    dsimp only
    rw [hret_eq, htime_eq]
    exact ⟨hdrop_final, htime_final, hst_final, hmem_final, hsub_final,
      fun _ ↦ by simp, hnodup_final, hdep_final⟩
termination_by k _ _ _ _ => k
decreasing_by all_goals omega

end BracketProperties

section BracketBuilderCorrectness

variable {V : Type*} [Fintype V]

/-- Subtree (sector) of `u` as a `Finset V`. -/
private noncomputable def sectorFinset {G : SimpleGraph V} (hG : G.IsTree) (r u : V) :
    Finset V := by
  classical
  exact Finset.univ.filter fun w : V ↦ hG.IsAncestor r u w

private lemma mem_sectorFinset_iff {G : SimpleGraph V} (hG : G.IsTree) (r u w : V) :
    w ∈ sectorFinset hG r u ↔ hG.IsAncestor r u w := by
  classical
  simp [sectorFinset]

private lemma sectorFinset_eq_insert_biUnion {G : SimpleGraph V} [DecidableEq V]
    [DecidableRel G.Adj] (hG : G.IsTree) (r u : V) :
    sectorFinset hG r u = insert u ((hG.childrenFinset r u).biUnion (sectorFinset hG r)) := by
  ext w
  simp only [mem_sectorFinset_iff, Finset.mem_insert, Finset.mem_biUnion,
    hG.mem_childrenFinset_iff]
  have hsec := congrArg (w ∈ ·) (hG.sector_eq_insert_biUnion_children r u)
  simpa [IsTree.mem_sector_iff] using hsec

private lemma dist_lt_card_of_isTree {G : SimpleGraph V} (hG : G.IsTree) (r u : V) :
    G.dist r u < Fintype.card V := by
  have hlen := (hG.uniquePath_length_eq_dist r u).symm
  have hnd := (hG.uniquePath_isPath r u).support_nodup
  have hcard : (hG.uniquePath r u).support.length ≤ Fintype.card V := hnd.length_le_card
  rw [Walk.length_support] at hcard
  omega

/-- Inductive invariant on `bracketBuilderGo rep.children fuel u` whenever
`Fintype.card V - G.dist r u ≤ fuel`. -/
private lemma bracketBuilderGo_spec {G : SimpleGraph V} {hG : G.IsTree} {r : V}
    (rep : RootedChildrenRep G hG r) :
    ∀ (fuel : ℕ) (u : V), Fintype.card V - G.dist r u ≤ fuel →
      let res := bracketBuilderGo rep.children fuel u
      (∃ leftT, res.ret = .node (.real u) leftT .nil) ∧
      (∀ w : V, .real w ∈ btNodes res.ret ↔ hG.IsAncestor r u w) ∧
      (∀ owner p, .steiner owner p ∈ btNodes res.ret → hG.IsAncestor r u owner) ∧
      btNodup res.ret ∧
      steinerCount res.ret = ∑ w ∈ sectorFinset hG r u, (numChildren G hG r w - 1) ∧
      res.time ≤ ∑ w ∈ sectorFinset hG r u, (3 * numChildren G hG r w + 2) ∧
      (∀ [DecidableEq V], ∀ v : V, hG.IsChild r u v →
        btDepth res.ret (.real v) ≤ Nat.clog 2 (numChildren G hG r u) + 1)
  | 0, u, hfuel => by
    have hlt := dist_lt_card_of_isTree hG r u
    omega
  | fuel + 1, u, hfuel => by
    classical
    let cs := rep.children u
    have hcs_len : cs.length = numChildren G hG r u := rep.length_children u
    have hchild_fuel : ∀ v ∈ cs, Fintype.card V - G.dist r v ≤ fuel := by
      intro v hv
      have hch : hG.IsChild r u v := (rep.mem_iff u v).mp hv
      have hdist : G.dist r v = G.dist r u + 1 := (hG.isChild_iff_adj_and_dist_eq.mp hch).2
      omega
    have hih : ∀ v ∈ cs,
        let res := bracketBuilderGo rep.children fuel v
        (∃ leftT, res.ret = .node (.real v) leftT .nil) ∧
        (∀ w : V, .real w ∈ btNodes res.ret ↔ hG.IsAncestor r v w) ∧
        (∀ owner p, .steiner owner p ∈ btNodes res.ret → hG.IsAncestor r v owner) ∧
        btNodup res.ret ∧
        steinerCount res.ret = ∑ w ∈ sectorFinset hG r v, (numChildren G hG r w - 1) ∧
        res.time ≤ ∑ w ∈ sectorFinset hG r v, (3 * numChildren G hG r w + 2) ∧
        (∀ [DecidableEq V], ∀ w : V, hG.IsChild r v w →
          btDepth res.ret (.real w) ≤ Nat.clog 2 (numChildren G hG r v) + 1) :=
      fun v hv ↦ bracketBuilderGo_spec rep fuel v (hchild_fuel v hv)
    -- Sum decomposition over `sectorFinset hG r u`.
    have hsec_sum : ∀ f : V → ℕ,
        ∑ w ∈ sectorFinset hG r u, f w =
          f u + (cs.map fun v ↦ ∑ w ∈ sectorFinset hG r v, f w).sum := by
      intro f
      have hdisj : Set.PairwiseDisjoint (hG.childrenFinset r u : Set V) (sectorFinset hG r) := by
        intro v₁ hv₁ v₂ hv₂ hne
        change Disjoint (sectorFinset hG r v₁) (sectorFinset hG r v₂)
        rw [Finset.disjoint_left]
        intro w hw₁ hw₂
        rw [mem_sectorFinset_iff] at hw₁ hw₂
        exact Set.disjoint_left.mp
          (hG.disjoint_sector_of_isChild_ne ((hG.mem_childrenFinset_iff).mp hv₁)
            ((hG.mem_childrenFinset_iff).mp hv₂) hne) hw₁ hw₂
      have hu_notMem : u ∉ (hG.childrenFinset r u).biUnion (sectorFinset hG r) := by
        intro hu
        obtain ⟨v, hv, huv⟩ := Finset.mem_biUnion.mp hu
        rw [mem_sectorFinset_iff] at huv
        exact hG.notMem_sector_of_isChild ((hG.mem_childrenFinset_iff).mp hv) huv
      rw [sectorFinset_eq_insert_biUnion hG r u, Finset.sum_insert hu_notMem,
        Finset.sum_biUnion hdisj]
      congr 1
      have hto : cs.toFinset = hG.childrenFinset r u := by
        ext v
        rw [List.mem_toFinset, rep.mem_iff, hG.mem_childrenFinset_iff]
      rw [← hto, ← List.sum_toFinset _ (rep.nodup u)]
    cases hk : cs.length with
    | zero =>
      have hcs_nil : cs = [] := List.eq_nil_of_length_eq_zero hk
      have hc0 : numChildren G hG r u = 0 := hcs_len.symm.trans hk
      have hret : (bracketBuilderGo rep.children (fuel + 1) u).ret = .node (.real u) .nil .nil := by
        simp [bracketBuilderGo, timeM_ret_bind, timeM_ret_pure, listLengthM_ret, cs, hk]
      have htime : (bracketBuilderGo rep.children (fuel + 1) u).time = 2 := by
        simp [bracketBuilderGo, timeM_time_bind, timeM_time_pure, listLengthM_ret,
          listLengthM_time, cs, hk]
      dsimp only
      rw [hret, htime]
      refine ⟨⟨.nil, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro w
        simp only [btNodes_node, btNodes_nil, List.append_nil, List.mem_singleton,
          SteinerVertex.real.injEq]
        constructor
        · rintro rfl
          exact hG.isAncestor_refl r w
        · intro hanc
          by_contra hne
          obtain ⟨c, ⟨huc, _⟩, _⟩ :=
            (hG.mem_sector_ne_iff_existsUnique_child).mp ⟨hanc, hne⟩
          have : c ∈ cs := (rep.mem_iff u c).mpr huc
          rw [hcs_nil] at this
          simp at this
      · intro owner p hmem
        simp at hmem
      · rw [btNodup_node_iff]
        simp [btNodup_nil]
      · rw [hsec_sum, hcs_nil, hc0]
        simp [steinerCount]
      · rw [hsec_sum, hcs_nil, hc0]
        simp
      · intro _ v hv
        have : v ∈ cs := (rep.mem_iff u v).mpr hv
        rw [hcs_nil] at this
        simp at this
    | succ m =>
      have hk_pos : 1 ≤ cs.length := by omega
      have hspec := buildBracketGo_spec u (bracketBuilderGo rep.children fuel) cs.length [] cs
        hk_pos (le_refl _)
      obtain ⟨_, htime_b, hst_b, hmem_b, hsub_b, hne_b, hnd_b, hdep_b⟩ := hspec
      rw [List.take_length] at htime_b hst_b hmem_b hsub_b hne_b hnd_b hdep_b
      set bres := buildBracketGo u (bracketBuilderGo rep.children fuel) cs.length [] cs
      have hret : (bracketBuilderGo rep.children (fuel + 1) u).ret =
          .node (.real u) bres.ret.1 .nil := by
        simp only [bracketBuilderGo, timeM_ret_bind, timeM_ret_pure, listLengthM_ret, cs, hk, bres]
      have htime : (bracketBuilderGo rep.children (fuel + 1) u).time =
          (cs.length + 1) + bres.time + 1 := by
        simp only [bracketBuilderGo, timeM_time_bind, timeM_time_pure, timeM_time_tick,
          listLengthM_ret, listLengthM_time, cs, hk]
        dsimp only [bres, cs]
        rw [hk]
        omega
      have hdisj_children : ∀ x ∈ cs, ∀ y ∈ cs, x ≠ y →
          List.Disjoint (btNodes (bracketBuilderGo rep.children fuel x).ret)
            (btNodes (bracketBuilderGo rep.children fuel y).ret) := by
        intro x hx y hy hxy z hzx hzy
        cases z with
        | real w =>
          have hwx := (hih x hx).2.1 w |>.mp hzx
          have hwy := (hih y hy).2.1 w |>.mp hzy
          exact Set.disjoint_left.mp
            (hG.disjoint_sector_of_isChild_ne ((rep.mem_iff u x).mp hx)
              ((rep.mem_iff u y).mp hy) hxy) hwx hwy
        | steiner ow p =>
          have howx := (hih x hx).2.2.1 ow p hzx
          have howy := (hih y hy).2.2.1 ow p hzy
          exact Set.disjoint_left.mp
            (hG.disjoint_sector_of_isChild_ne ((rep.mem_iff u x).mp hx)
              ((rep.mem_iff u y).mp hy) hxy) howx howy
      have hnost_children : ∀ x ∈ cs, ∀ p',
          SteinerVertex.steiner u p' ∉ btNodes (bracketBuilderGo rep.children fuel x).ret := by
        intro x hx p' hmem
        have hanc := (hih x hx).2.2.1 u p' hmem
        exact hG.notMem_sector_of_isChild ((rep.mem_iff u x).mp hx) hanc
      have hnd_bracket : btNodup bres.ret.1 :=
        hnd_b (fun x hx ↦ (hih x hx).2.2.2.1) (rep.nodup u) hdisj_children hnost_children
      have hu_notMem_b : SteinerVertex.real u ∉ btNodes bres.ret.1 := by
        intro hmem
        rcases hmem_b _ hmem with ⟨p', hp', _⟩ | ⟨x, hx, hux⟩
        · cases hp'
        · have hanc := (hih x hx).2.1 u |>.mp hux
          exact hG.notMem_sector_of_isChild ((rep.mem_iff u x).mp hx) hanc
      have hnd_all : btNodup (.node (.real u) bres.ret.1 .nil) := by
        rw [btNodup_node_iff]
        refine ⟨hu_notMem_b, by simp, fun _ _ h ↦ by simp at h, hnd_bracket, btNodup_nil⟩
      dsimp only
      rw [hret, htime]
      refine ⟨⟨bres.ret.1, rfl⟩, ?_, ?_, hnd_all, ?_, ?_, ?_⟩
      · intro w
        rw [mem_btNodes_node]
        simp only [SteinerVertex.real.injEq, btNodes_nil, List.not_mem_nil, or_false]
        constructor
        · rintro (rfl | hmem)
          · exact hG.isAncestor_refl r w
          · rcases hmem_b _ hmem with ⟨p', hp', _⟩ | ⟨x, hx, hwx⟩
            · cases hp'
            · exact hG.isAncestor_trans ((rep.mem_iff u x).mp hx).isAncestor
                ((hih x hx).2.1 w |>.mp hwx)
        · intro hanc
          by_cases hwu : w = u
          · exact Or.inl hwu
          · obtain ⟨c, ⟨huc, hcw⟩, _⟩ :=
              (hG.mem_sector_ne_iff_existsUnique_child).mp ⟨hanc, hwu⟩
            have hc_mem : c ∈ cs := (rep.mem_iff u c).mpr huc
            exact Or.inr (hsub_b c hc_mem (.real w) ((hih c hc_mem).2.1 w |>.mpr hcw))
      · intro owner p hmem
        rw [mem_btNodes_node] at hmem
        rcases hmem with h | hmem | h
        · cases h
        · rcases hmem_b _ hmem with ⟨p', hp', _⟩ | ⟨x, hx, hmemx⟩
          · cases hp'
            exact hG.isAncestor_refl r u
          · exact hG.isAncestor_trans ((rep.mem_iff u x).mp hx).isAncestor
              ((hih x hx).2.2.1 owner p hmemx)
        · simp at h
      · rw [steinerCount, steinerCount, add_zero, hst_b, hsec_sum, hcs_len]
        congr 1
        refine congrArg List.sum (List.map_congr_left fun x hx ↦ (hih x hx).2.2.2.2.1)
      · rw [htime_b, hsec_sum, hcs_len]
        have hlist_sum_le : ∀ (l : List V),
            (∀ v ∈ l, (bracketBuilderGo rep.children fuel v).time ≤
              ∑ w ∈ sectorFinset hG r v, (3 * numChildren G hG r w + 2)) →
            (l.map fun x ↦ (bracketBuilderGo rep.children fuel x).time).sum ≤
            (l.map fun x ↦ ∑ w ∈ sectorFinset hG r x, (3 * numChildren G hG r w + 2)).sum := by
          intro l
          induction l with
          | nil => intro _; simp
          | cons a t iht =>
            intro hlt
            simp only [List.map_cons, List.sum_cons]
            exact add_le_add (hlt a List.mem_cons_self)
              (iht fun v hv ↦ hlt v (List.mem_cons_of_mem a hv))
        have hsum_le := hlist_sum_le cs fun v hv ↦ (hih v hv).2.2.2.2.2.1
        omega
      · intro _ v hv
        have hv_mem : v ∈ cs := (rep.mem_iff u v).mpr hv
        obtain ⟨leftV, hretV⟩ := (hih v hv_mem).1
        have hv_in_child : SteinerVertex.real v ∈
            btNodes (bracketBuilderGo rep.children fuel v).ret := by
          rw [hretV]
          exact mem_btNodes_node.mpr (Or.inl rfl)
        have hv_in_b : SteinerVertex.real v ∈ btNodes bres.ret.1 :=
          hsub_b v hv_mem (.real v) hv_in_child
        rw [btDepth_node_left hnd_all hv_in_b]
        have hdep_v := hdep_b (fun x hx ↦ (hih x hx).2.2.2.1) (rep.nodup u)
          hdisj_children hnost_children v hv_mem (.real v) hv_in_child
        have hdep_zero : btDepth (bracketBuilderGo rep.children fuel v).ret (.real v) = 0 := by
          rw [hretV, btDepth_root]
        rw [hdep_zero, add_zero, hcs_len] at hdep_v
        omega

/-- Root shape of `bracketBuilderTree rep`: rooted at `.real r` with right child `.nil`. -/
theorem bracketBuilderTree_root {G : SimpleGraph V} {hG : G.IsTree} {r : V}
    (rep : RootedChildrenRep G hG r) :
    ∃ leftT, bracketBuilderTree rep = .node (.real r) leftT .nil := by
  have h := bracketBuilderGo_spec rep (Fintype.card V) r (by simp)
  exact h.1

/-- `bracketBuilderTree rep` has distinct node labels. -/
theorem bracketBuilderTree_btNodup {G : SimpleGraph V} {hG : G.IsTree} {r : V}
    (rep : RootedChildrenRep G hG r) :
    btNodup (bracketBuilderTree rep) :=
  (bracketBuilderGo_spec rep (Fintype.card V) r (by simp)).2.2.2.1

/-- Every vertex `v ∈ V` appears as `.real v` in `bracketBuilderTree rep`. -/
theorem real_mem_bracketBuilderTree {G : SimpleGraph V} {hG : G.IsTree} {r : V}
    (rep : RootedChildrenRep G hG r) (v : V) :
    SteinerVertex.real v ∈ btNodes (bracketBuilderTree rep) :=
  ((bracketBuilderGo_spec rep (Fintype.card V) r (by simp)).2.1 v).mpr (hG.isAncestor_root r v)

/-- Canonical embedding of `V` into the vertices of `bracketBuilderGraph rep`. -/
def bracketBuilderEmb {G : SimpleGraph V} {hG : G.IsTree} {r : V}
    (rep : RootedChildrenRep G hG r) :
    V ↪ {x : SteinerVertex V // x ∈ btNodes (bracketBuilderTree rep)} where
  toFun v := ⟨.real v, real_mem_bracketBuilderTree rep v⟩
  inj' _ _ h := by
    have := congrArg Subtype.val h
    cases this
    rfl

theorem bracketBuilderM_ret {G : SimpleGraph V} {hG : G.IsTree} {r : V}
    (rep : RootedChildrenRep G hG r) :
    (bracketBuilderM rep).ret = bracketBuilderTree rep := by
  rfl

theorem bracketBuilderGraph_eq {G : SimpleGraph V} {hG : G.IsTree} {r : V}
    (rep : RootedChildrenRep G hG r) :
    bracketBuilderGraph rep = btSubgraph (bracketBuilderTree rep) := by
  rfl

theorem bracketBuilderEmb_val {G : SimpleGraph V} {hG : G.IsTree} {r : V}
    (rep : RootedChildrenRep G hG r) (v : V) :
    (bracketBuilderEmb rep v).1 = .real v := by
  rfl

/-- `bracketBuilderGraph rep` is a binary tree (`IsBinaryTree`). -/
theorem bracketBuilder_isBinaryTree {G : SimpleGraph V} {hG : G.IsTree} {r : V}
    (rep : RootedChildrenRep G hG r) :
    IsBinaryTree (bracketBuilderGraph rep) := by
  obtain ⟨leftT, hroot⟩ := bracketBuilderTree_root rep
  have hnd := bracketBuilderTree_btNodup rep
  rw [bracketBuilderGraph, hroot]
  rw [hroot] at hnd
  exact btSubgraph_isBinaryTree hnd

/-- Exact Steiner-node count (`main.tex:758`): `Bracket Builder` introduces exactly
`rootedLeaves G hG r - 1` Steiner nodes (hence at most the number of leaves in `G`, and
strictly less than `|V(G)|`). -/
theorem bracketBuilder_steinerCount_eq {G : SimpleGraph V} {hG : G.IsTree} {r : V}
    (rep : RootedChildrenRep G hG r) :
    steinerCount (bracketBuilderTree rep) = rootedLeaves G hG r - 1 := by
  have h := (bracketBuilderGo_spec rep (Fintype.card V) r (by simp)).2.2.2.2.1
  have hsec : sectorFinset hG r r = Finset.univ := by
    ext w
    simp [mem_sectorFinset_iff]
  rw [hsec, sum_numChildren_sub_one_eq_rootedLeaves_sub_one G hG r] at h
  exact h

/-- `O(n)` Steiner-node bound (`lem:approximation-steiner`, `main.tex:741, 758`). -/
theorem bracketBuilder_steinerCount_le_card {G : SimpleGraph V} {hG : G.IsTree} {r : V}
    (rep : RootedChildrenRep G hG r) :
    steinerCount (bracketBuilderTree rep) ≤ Fintype.card V - 1 := by
  rw [bracketBuilder_steinerCount_eq rep, ← sum_numChildren_sub_one_eq_rootedLeaves_sub_one G hG r,
    ← sum_numChildren_eq G hG r]
  exact Finset.sum_le_sum fun u _ ↦ Nat.sub_le _ _

/-- Linear running time of Algorithm `Bracket Builder` (`lem:approximation-steiner`,
`main.tex:741, 759`): `(bracketBuilderM rep).time ≤ 5 * |V(G)|`. -/
theorem bracketBuilderM_time_le {G : SimpleGraph V} {hG : G.IsTree} {r : V}
    (rep : RootedChildrenRep G hG r) :
    (bracketBuilderM rep).time ≤ 5 * Fintype.card V := by
  have h := (bracketBuilderGo_spec rep (Fintype.card V) r (by simp)).2.2.2.2.2.1
  have hsec : sectorFinset hG r r = Finset.univ := by
    ext w
    simp [mem_sectorFinset_iff]
  rw [hsec] at h
  have hsum : ∑ w : V, (3 * numChildren G hG r w + 2) =
      3 * (Fintype.card V - 1) + 2 * Fintype.card V := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_numChildren_eq G hG r]
    simp [mul_comm]
  rw [hsum] at h
  change (bracketBuilderGo rep.children (Fintype.card V) r).time ≤ 5 * Fintype.card V
  omega

/-- Subtree containment lemma: for every `u ∈ V`, `bracketBuilderGo rep.children fuel u` occurs
as a subtree of `bracketBuilderTree rep` (at the matching fuel). -/
private lemma bracketBuilderGo_isSubtree {G : SimpleGraph V} {hG : G.IsTree} {r : V}
    (rep : RootedChildrenRep G hG r) :
    ∀ (fuel : ℕ) (u v : V), Fintype.card V - G.dist r u ≤ fuel → hG.IsAncestor r u v →
      IsSubtree (bracketBuilderGo rep.children (fuel - G.dist u v) v).ret
        (bracketBuilderGo rep.children fuel u).ret := by
  intro fuel
  induction fuel with
  | zero =>
    intro u _ hfuel _
    have := dist_lt_card_of_isTree hG r u
    omega
  | succ fuel ih =>
    intro u v hfuel hanc
    by_cases huv : v = u
    · subst huv
      simp [SimpleGraph.dist_self, IsSubtree.refl]
    · obtain ⟨c, ⟨huc, hcv⟩, _⟩ := (hG.mem_sector_ne_iff_existsUnique_child).mp ⟨hanc, huv⟩
      have hc_mem : c ∈ rep.children u := (rep.mem_iff u c).mpr huc
      have hlen_pos : 1 ≤ (rep.children u).length :=
        List.length_pos_of_mem hc_mem
      have hfuel_c : Fintype.card V - G.dist r c ≤ fuel := by
        have hdist : G.dist r c = G.dist r u + 1 := (hG.isChild_iff_adj_and_dist_eq.mp huc).2
        omega
      have hdist_uv : G.dist u v = 1 + G.dist c v := by
        have h1 := hG.isAncestor_iff_dist_add_dist_eq.mp hanc
        have h2 := hG.isAncestor_iff_dist_add_dist_eq.mp hcv
        have h3 := (hG.isChild_iff_adj_and_dist_eq.mp huc).2
        omega
      have hsub_cv :
          IsSubtree (bracketBuilderGo rep.children (fuel - G.dist c v) v).ret
            (bracketBuilderGo rep.children fuel c).ret :=
        ih c v hfuel_c hcv
      have hfuel_eq : fuel + 1 - G.dist u v = fuel - G.dist c v := by omega
      rw [hfuel_eq]
      -- Show `bracketBuilderGo rep.children fuel c` is a subtree of the bracket of `u`.
      have hsub_bracket : ∀ (k : ℕ) (path : List Bool) (xs : List V),
          1 ≤ k → k ≤ xs.length → c ∈ xs.take k →
          IsSubtree (bracketBuilderGo rep.children fuel c).ret
            (buildBracketGo u (bracketBuilderGo rep.children fuel) k path xs).ret.1 := by
        intro k
        induction k using Nat.strong_induction_on with
        | ind k ihk =>
          intro path xs hk hlen hc_take
          match k with
          | 0 => omega
          | 1 =>
            cases xs with
            | nil => simp at hlen
            | cons x rest =>
              simp only [List.take_succ_cons, List.take_zero, List.mem_singleton] at hc_take
              subst hc_take
              simp [buildBracketGo, timeM_ret_bind, timeM_ret_pure, IsSubtree.refl]
          | k' + 2 =>
            set k₁ := (k' + 2) / 2
            set k₂ := (k' + 2) - k₁
            have hdrop₁ := (buildBracketGo_spec u (bracketBuilderGo rep.children fuel)
              k₁ (false :: path) xs (by omega) (by omega)).1
            have hsplit : xs.take (k' + 2) = xs.take k₁ ++ (xs.drop k₁).take k₂ := by
              have : k₁ + k₂ = k' + 2 := by omega
              rw [← this, List.take_add]
            rw [hsplit, List.mem_append] at hc_take
            have hstep : (buildBracketGo u (bracketBuilderGo rep.children fuel) (k' + 2)
                path xs).ret.1 =
                .node (.steiner u path)
                  (buildBracketGo u (bracketBuilderGo rep.children fuel) k₁
                    (false :: path) xs).ret.1
                  (buildBracketGo u (bracketBuilderGo rep.children fuel) k₂
                    (true :: path) (xs.drop k₁)).ret.1 := by
              rw [buildBracketGo]
              simp only [timeM_ret_bind, timeM_ret_pure]
              rw [hdrop₁]
            rw [hstep]
            rcases hc_take with hc₁ | hc₂
            · exact IsSubtree.of_left (ihk k₁ (by omega) (false :: path) xs (by omega)
                (by omega) hc₁)
            · exact IsSubtree.of_right (ihk k₂ (by omega) (true :: path) (xs.drop k₁)
                (by omega) (by simp; omega) hc₂)
      have htrans : ∀ {a b t : BinaryTree (SteinerVertex V)},
          IsSubtree a b → IsSubtree b t → IsSubtree a t := by
        intro a b t hab hbt
        induction t with
        | nil =>
          rw [isSubtree_nil_iff.mp hbt] at hab
          exact hab
        | node x l r ihl ihr =>
          rcases isSubtree_node_iff.mp hbt with rfl | hl | hr
          · exact hab
          · exact IsSubtree.of_left (ihl hl)
          · exact IsSubtree.of_right (ihr hr)
      cases hk : (rep.children u).length with
      | zero => omega
      | succ m =>
        have hret_u : (bracketBuilderGo rep.children (fuel + 1) u).ret =
            .node (.real u)
              (buildBracketGo u (bracketBuilderGo rep.children fuel) (rep.children u).length
                [] (rep.children u)).ret.1 .nil := by
          simp only [bracketBuilderGo, timeM_ret_bind, timeM_ret_pure, listLengthM_ret, hk]
        rw [hret_u]
        have h1 := hsub_bracket (rep.children u).length [] (rep.children u)
          (by omega) (le_refl _) (by rwa [List.take_length])
        exact IsSubtree.of_left (htrans hsub_cv h1)

omit [Fintype V] in
private lemma btSubgraph_dist_of_eq {t₁ t₂ : BinaryTree (SteinerVertex V)}
    (heq : t₁ = t₂) {a b : SteinerVertex V}
    (ha₁ : a ∈ btNodes t₁) (hb₁ : b ∈ btNodes t₁)
    (ha₂ : a ∈ btNodes t₂) (hb₂ : b ∈ btNodes t₂) :
    (btSubgraph t₁).dist ⟨a, ha₁⟩ ⟨b, hb₁⟩ = (btSubgraph t₂).dist ⟨a, ha₂⟩ ⟨b, hb₂⟩ := by
  subst heq
  rfl

/-- In `bracketBuilderTree rep`, every vertex `u` is an ancestor of every child `v` in `G`,
and `dist_H(u, v) ≤ ⌈log₂ c_u⌉ + 1` (`main.tex:716-726`). -/
theorem bracketBuilder_dist_child_le {G : SimpleGraph V} {hG : G.IsTree} {r : V}
    (rep : RootedChildrenRep G hG r) {u v : V} (huv : hG.IsChild r u v) :
    btIsAnc (bracketBuilderTree rep) (.real u) (.real v) ∧
      (bracketBuilderGraph rep).dist (bracketBuilderEmb rep u) (bracketBuilderEmb rep v) ≤
        Nat.clog 2 (numChildren G hG r u) + 1 := by
  classical
  have hnd := bracketBuilderTree_btNodup rep
  obtain ⟨leftR, hrootR⟩ := bracketBuilderTree_root rep
  set subU := (bracketBuilderGo rep.children (Fintype.card V - G.dist r u) u).ret
  have hsubU_is : IsSubtree subU (bracketBuilderTree rep) :=
    bracketBuilderGo_isSubtree rep (Fintype.card V) r u (by simp) (hG.isAncestor_root r u)
  have hspecU := bracketBuilderGo_spec rep (Fintype.card V - G.dist r u) u (le_refl _)
  obtain ⟨leftU, hrootU⟩ := hspecU.1
  change subU = .node (.real u) leftU .nil at hrootU
  have hv_memU : SteinerVertex.real v ∈ btNodes subU :=
    (hspecU.2.1 v).mpr huv.isAncestor
  have hanc : btIsAnc (bracketBuilderTree rep) (.real u) (.real v) := by
    rw [hrootU] at hsubU_is hv_memU
    exact IsSubtree.btIsAnc_of_mem hsubU_is hv_memU
  refine ⟨hanc, ?_⟩
  have hdep_sub : btDepth subU (.real v) ≤ Nat.clog 2 (numChildren G hG r u) + 1 :=
    hspecU.2.2.2.2.2.2 v huv
  have hdep_add : btDepth (bracketBuilderTree rep) (.real v) =
      btDepth (bracketBuilderTree rep) (.real u) + btDepth subU (.real v) := by
    rw [hrootU] at hsubU_is hv_memU ⊢
    exact IsSubtree.btDepth_add hsubU_is hnd hv_memU
  have hdist_eq :
      (bracketBuilderGraph rep).dist (bracketBuilderEmb rep u) (bracketBuilderEmb rep v) =
        btDepth (bracketBuilderTree rep) (.real v) -
          btDepth (bracketBuilderTree rep) (.real u) := by
    have hnd' : btNodup (.node (.real r) leftR .nil) := hrootR ▸ hnd
    have hanc' : btIsAnc (.node (.real r) leftR .nil) (.real u) (.real v) := hrootR ▸ hanc
    have h1 := btSubgraph_dist_of_eq hrootR
      (real_mem_bracketBuilderTree rep u) (real_mem_bracketBuilderTree rep v)
      (hrootR ▸ real_mem_bracketBuilderTree rep u) (hrootR ▸ real_mem_bracketBuilderTree rep v)
    have h2 := btSubgraph_dist_of_btIsAnc hnd'
      (x := ⟨.real u, hrootR ▸ real_mem_bracketBuilderTree rep u⟩)
      (y := ⟨.real v, hrootR ▸ real_mem_bracketBuilderTree rep v⟩) hanc'
    calc (bracketBuilderGraph rep).dist (bracketBuilderEmb rep u) (bracketBuilderEmb rep v)
      _ = (btSubgraph (.node (.real r) leftR .nil)).dist
            ⟨.real u, hrootR ▸ real_mem_bracketBuilderTree rep u⟩
            ⟨.real v, hrootR ▸ real_mem_bracketBuilderTree rep v⟩ := h1
      _ = btDepth (.node (.real r) leftR .nil) (.real v) -
            btDepth (.node (.real r) leftR .nil) (.real u) := h2
      _ = btDepth (bracketBuilderTree rep) (.real v) -
            btDepth (bracketBuilderTree rep) (.real u) := by rw [← hrootR]
  rw [hdist_eq, hdep_add]
  omega

/-- **Lemma `lem:first-phase` (With Steiner Nodes)** (`main.tex:721-727`):
for every vertex `v ∈ V(G)`, the binary tree `H` constructed by Algorithm `Bracket Builder`
satisfies `cost_H(v) ≤ c_v * (⌈log₂ c_v⌉ + 1)`. -/
theorem first_phase_vertexCost_le {G : SimpleGraph V} {hG : G.IsTree} {r : V}
    (rep : RootedChildrenRep G hG r) (v : V) :
    vertexCost G hG r (bracketBuilderGraph rep) (bracketBuilderEmb rep) v ≤
      numChildren G hG r v * (Nat.clog 2 (numChildren G hG r v) + 1) := by
  classical
  rw [vertexCost_eq_sum_childrenFinset G hG r]
  calc ∑ w ∈ hG.childrenFinset r v,
        (bracketBuilderGraph rep).dist (bracketBuilderEmb rep v) (bracketBuilderEmb rep w)
    _ ≤ ∑ _w ∈ hG.childrenFinset r v, (Nat.clog 2 (numChildren G hG r v) + 1) := by
      refine Finset.sum_le_sum fun w hw ↦ ?_
      exact (bracketBuilder_dist_child_le rep ((hG.mem_childrenFinset_iff).mp hw)).2
    _ = (hG.childrenFinset r v).card * (Nat.clog 2 (numChildren G hG r v) + 1) := by
      simp
    _ = numChildren G hG r v * (Nat.clog 2 (numChildren G hG r v) + 1) := by
      rw [numChildren_eq_card_childrenFinset G hG r v]

end BracketBuilderCorrectness

section ThreeApproximation

/-- **Appendix Table 1 (`tab:bound-ratios`, `main.tex:1008-1066`)**:
for every `c < 128`, `UB = c * (⌈log₂ c⌉ + 1) ≤ 3 * LB = 3 * (c * h + 3 * h - 3 * (2^h - 1))`
where `h = bestCaseHeight 3 c = 1 + ⌊log₂ ⌈c / 3⌉⌋`. -/
theorem table_bound_ratios_lt_128 :
    ∀ c : Fin 128,
      c.1 * (Nat.clog 2 c.1 + 1) + 9 * (2 ^ bestCaseHeight 3 c.1 - 1) ≤
        3 * (c.1 * bestCaseHeight 3 c.1 + 3 * bestCaseHeight 3 c.1) := by
  decide

/-- Real-valued ceiling bound: for `c ≥ 1`, `(Nat.clog 2 c : ℝ) < Real.logb 2 c + 1`. -/
private lemma clog_two_lt_logb_add_one {c : ℕ} (hc : 1 ≤ c) :
    (Nat.clog 2 c : ℝ) < Real.logb 2 (c : ℝ) + 1 := by
  by_cases hc1 : c = 1
  · subst hc1
    simp
  · have hpos : 1 ≤ Nat.clog 2 c := by
      rw [Nat.one_le_iff_ne_zero]
      intro h0
      have hle := (Nat.clog_le_iff_le_pow (by norm_num)).mp (by omega : Nat.clog 2 c ≤ 0)
      omega
    have hpow_lt : 2 ^ (Nat.clog 2 c - 1) < c := by
      by_contra hge
      push Not at hge
      have hle : Nat.clog 2 c ≤ Nat.clog 2 c - 1 :=
        (Nat.clog_le_iff_le_pow (by norm_num)).mpr hge
      omega
    have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
    have hlt : ((Nat.clog 2 c - 1 : ℕ) : ℝ) < Real.logb 2 (c : ℝ) := by
      rw [Real.lt_logb_iff_rpow_lt (by norm_num) hc_pos, Real.rpow_natCast]
      exact_mod_cast hpow_lt
    rw [Nat.cast_sub hpos, Nat.cast_one] at hlt
    linarith

/-- Per-vertex `3`-approximation inequality combining `lem:first-phase` and `lem:lower-bound`
(`main.tex:747-755`). -/
theorem vertexCost_bracketBuilder_le_three_mul {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {hG : G.IsTree} {r : V} (rep : RootedChildrenRep G hG r)
    (H_opt : SimpleGraph W) [DecidableRel H_opt.Adj] (ι_opt : V ↪ W)
    (hdeg : ∀ w : W, H_opt.degree w ≤ 3)
    (hreach : ∀ u w : V, hG.IsChild r u w → H_opt.Reachable (ι_opt u) (ι_opt w))
    (v : V) :
    vertexCost G hG r (bracketBuilderGraph rep) (bracketBuilderEmb rep) v ≤
      3 * vertexCost G hG r H_opt ι_opt v := by
  set c := numChildren G hG r v
  have hub := first_phase_vertexCost_le rep v
  by_cases h128 : c < 128
  · have htab := table_bound_ratios_lt_128 ⟨c, h128⟩
    have hlb := lower_bound_degree_three_nat G hG r H_opt ι_opt hdeg v (hreach v)
    change c * (Nat.clog 2 c + 1) + 9 * (2 ^ bestCaseHeight 3 c - 1) ≤
      3 * (c * bestCaseHeight 3 c + 3 * bestCaseHeight 3 c) at htab
    change c * bestCaseHeight 3 c + 3 * bestCaseHeight 3 c ≤
      vertexCost G hG r H_opt ι_opt v + 3 * (2 ^ bestCaseHeight 3 c - 1) at hlb
    change vertexCost G hG r (bracketBuilderGraph rep) (bracketBuilderEmb rep) v ≤
      c * (Nat.clog 2 c + 1) at hub
    omega
  · push Not at h128
    have hc_pos : 1 ≤ c := by omega
    have hlog7 : (7 : ℝ) ≤ Real.logb 2 (c : ℝ) := by
      have hcR : (2 : ℝ) ^ (7 : ℝ) ≤ (c : ℝ) := by
        have hpow : (2 : ℝ) ^ (7 : ℝ) = 128 := by norm_num
        rw [hpow]
        exact_mod_cast h128
      exact (Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).mpr hcR
    have hclog := clog_two_lt_logb_add_one hc_pos
    have hlb := lower_bound_degree_three_logb G hG r H_opt ι_opt hdeg v (hreach v) (by omega)
    have hubR : (vertexCost G hG r (bracketBuilderGraph rep) (bracketBuilderEmb rep) v : ℝ) ≤
        (c : ℝ) * ((Nat.clog 2 c : ℝ) + 1) := by
      exact_mod_cast hub
    have h3R : (vertexCost G hG r (bracketBuilderGraph rep) (bracketBuilderEmb rep) v : ℝ) ≤
        3 * (vertexCost G hG r H_opt ι_opt v : ℝ) := by
      have hstep1 : (c : ℝ) * ((Nat.clog 2 c : ℝ) + 1) ≤ (c : ℝ) * (Real.logb 2 (c : ℝ) + 2) := by
        have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
        nlinarith
      have hstep2 : (c : ℝ) * (Real.logb 2 (c : ℝ) + 2) ≤
          3 * ((c : ℝ) * (Real.logb 2 (c : ℝ) - 4)) := by
        have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
        nlinarith
      linarith
    exact_mod_cast h3R

/-- **Lemma `lem:approximation-steiner`** (`main.tex:739-760`):
Algorithm `Bracket Builder` runs in linear time (`≤ 5n`), uses at most `rootedLeaves - 1 ≤ n - 1`
Steiner nodes, produces a binary tree `H` containing `V(G)`, and achieves a `3`-approximation
against every connected supergraph `H_opt` of maximum degree `≤ 3` (in particular every Steiner
binary tree). -/
theorem approximation_steiner {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {hG : G.IsTree} {r : V} (rep : RootedChildrenRep G hG r)
    (H_opt : SimpleGraph W) [DecidableRel H_opt.Adj] (ι_opt : V ↪ W)
    (hdeg : ∀ w : W, H_opt.degree w ≤ 3)
    (hconn : H_opt.Connected) :
    IsBinaryTree (bracketBuilderGraph rep) ∧
    steinerCount (bracketBuilderTree rep) ≤ Fintype.card V - 1 ∧
    (bracketBuilderM rep).time ≤ 5 * Fintype.card V ∧
    edgeCost G (bracketBuilderGraph rep) (bracketBuilderEmb rep) ≤
      3 * edgeCost G H_opt ι_opt := by
  refine ⟨bracketBuilder_isBinaryTree rep, bracketBuilder_steinerCount_le_card rep,
    bracketBuilderM_time_le rep, ?_⟩
  rw [edgeCost_eq_sum_vertexCost G hG r, edgeCost_eq_sum_vertexCost G hG r, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  exact vertexCost_bracketBuilder_le_three_mul rep H_opt ι_opt hdeg
    (fun u w _ ↦ hconn (ι_opt u) (ι_opt w)) v

end ThreeApproximation

section SteinerStructure

/-- Structural Steiner-node invariant used by Phase 2 (`lem:invariants` `(i)` and `(iii)`,
`main.tex:949-955`): every Steiner node `.steiner u p` in `t` has two non-empty children, and
each child is either another Steiner node with the same owner `u` or a real node `.real v`
satisfying `P u v` with empty right child. -/
def SteinerValid {V : Type*} (P : V → V → Prop) (t : BinaryTree (SteinerVertex V)) : Prop :=
  ∀ u p l r', IsSubtree (.node (.steiner u p) l r') t →
    l ≠ .nil ∧ r' ≠ .nil ∧
    ∀ x lx rx, (l = .node x lx rx ∨ r' = .node x lx rx) →
      match x with
      | .real v => P u v ∧ rx = .nil
      | .steiner u' _ => u' = u

theorem steinerValid_iff {V : Type*} (P : V → V → Prop) (t : BinaryTree (SteinerVertex V)) :
    SteinerValid P t ↔
      ∀ u p l r', IsSubtree (.node (.steiner u p) l r') t →
        l ≠ .nil ∧ r' ≠ .nil ∧
        ∀ x lx rx, (l = .node x lx rx ∨ r' = .node x lx rx) →
          match x with
          | .real v => P u v ∧ rx = .nil
          | .steiner u' _ => u' = u :=
  Iff.rfl

private lemma buildBracketGo_steinerValid {V : Type*} (P : V → V → Prop) (owner : V)
    (buildChild : V → TimeM ℕ (BinaryTree (SteinerVertex V))) :
    ∀ (k : ℕ) (path : List Bool) (xs : List V), 1 ≤ k → k ≤ xs.length →
      (∀ x ∈ xs.take k, ∃ lx, (buildChild x).ret = .node (.real x) lx .nil) →
      (∀ x ∈ xs.take k, P owner x) →
      (∀ x ∈ xs.take k, SteinerValid P (buildChild x).ret) →
      let t := (buildBracketGo owner buildChild k path xs).ret.1
      ((∃ p' l r', t = .node (.steiner owner p') l r') ∨
        (∃ x ∈ xs.take k, ∃ lx, t = .node (.real x) lx .nil)) ∧
      SteinerValid P t
  | 0, _, _, hk, _, _, _, _ => by omega
  | 1, _, [], _, hlen, _, _, _ => by simp at hlen
  | 1, path, x :: rest, _, _, hshape, _, hval => by
    have ht : (buildBracketGo owner buildChild 1 path (x :: rest)).ret.1 = (buildChild x).ret := by
      simp [buildBracketGo, timeM_ret_bind, timeM_ret_pure]
    have hx : x ∈ (x :: rest).take 1 := by simp
    dsimp only
    rw [ht]
    exact ⟨Or.inr ⟨x, hx, hshape x hx⟩, hval x hx⟩
  | k + 2, path, xs, _, hlen, hshape, hP, hval => by
    set n := k + 2
    set k₁ := n / 2
    set k₂ := n - k₁
    have hsplit : xs.take n = xs.take k₁ ++ (xs.drop k₁).take k₂ := by
      have : k₁ + k₂ = n := by omega
      rw [← this, List.take_add]
    have hmem₁ : ∀ x ∈ xs.take k₁, x ∈ xs.take n := fun x hx ↦
      hsplit ▸ List.mem_append_left _ hx
    have hmem₂ : ∀ x ∈ (xs.drop k₁).take k₂, x ∈ xs.take n := fun x hx ↦
      hsplit ▸ List.mem_append_right _ hx
    have ih₁ := buildBracketGo_steinerValid P owner buildChild k₁ (false :: path) xs
      (by omega) (by omega)
      (fun x hx ↦ hshape x (hmem₁ x hx))
      (fun x hx ↦ hP x (hmem₁ x hx))
      (fun x hx ↦ hval x (hmem₁ x hx))
    have ih₂ := buildBracketGo_steinerValid P owner buildChild k₂ (true :: path) (xs.drop k₁)
      (by omega) (by simp; omega)
      (fun x hx ↦ hshape x (hmem₂ x hx))
      (fun x hx ↦ hP x (hmem₂ x hx))
      (fun x hx ↦ hval x (hmem₂ x hx))
    have hdrop₁ := (buildBracketGo_spec owner buildChild k₁ (false :: path) xs
      (by omega) (by omega)).1
    set t₁ := (buildBracketGo owner buildChild k₁ (false :: path) xs).ret.1
    set t₂ := (buildBracketGo owner buildChild k₂ (true :: path) (xs.drop k₁)).ret.1
    have ht : (buildBracketGo owner buildChild n path xs).ret.1 =
        .node (.steiner owner path) t₁ t₂ := by
      change (buildBracketGo owner buildChild (k + 2) path xs).ret.1 = _
      rw [buildBracketGo]
      simp only [timeM_ret_bind, timeM_ret_pure]
      change BinaryTree.node (SteinerVertex.steiner owner path) t₁
        (buildBracketGo owner buildChild k₂ (true :: path)
          (buildBracketGo owner buildChild k₁ (false :: path) xs).ret.2).ret.1 =
        BinaryTree.node (SteinerVertex.steiner owner path) t₁ t₂
      rw [hdrop₁]
    dsimp only
    rw [ht]
    refine ⟨Or.inl ⟨path, t₁, t₂, rfl⟩, ?_⟩
    intro u p l r' hsub
    rcases isSubtree_node_iff.mp hsub with heq | hl | hr
    · cases heq
      have hchild : ∀ (t : BinaryTree (SteinerVertex V)),
          ((∃ p' l r', t = .node (.steiner owner p') l r') ∨
            (∃ x ∈ xs.take n, ∃ lx, t = .node (.real x) lx .nil)) →
          t ≠ .nil ∧ ∀ x lx rx, t = .node x lx rx →
            match x with
            | .real v => P owner v ∧ rx = .nil
            | .steiner u' _ => u' = owner := by
        intro t hts
        rcases hts with ⟨p', l', r'', rfl⟩ | ⟨v, hv, lx', rfl⟩
        · refine ⟨by simp, fun x lx rx h ↦ ?_⟩
          cases h
          rfl
        · refine ⟨by simp, fun x lx rx h ↦ ?_⟩
          cases h
          exact ⟨hP v hv, rfl⟩
      have h1 := hchild t₁ (ih₁.1.imp_right fun ⟨v, hv, lx, h⟩ ↦ ⟨v, hmem₁ v hv, lx, h⟩)
      have h2 := hchild t₂ (ih₂.1.imp_right fun ⟨v, hv, lx, h⟩ ↦ ⟨v, hmem₂ v hv, lx, h⟩)
      exact ⟨h1.1, h2.1, fun x lx rx h ↦ h.elim (h1.2 x lx rx) (h2.2 x lx rx)⟩
    · exact ih₁.2 u p l r' hl
    · exact ih₂.2 u p l r' hr

/-- Every Steiner node in `bracketBuilderTree rep` satisfies `SteinerValid (hG.IsChild r)`. -/
theorem bracketBuilderTree_steinerValid {V : Type*} [Fintype V] {G : SimpleGraph V}
    {hG : G.IsTree} {r : V} (rep : RootedChildrenRep G hG r) :
    SteinerValid (hG.IsChild r) (bracketBuilderTree rep) := by
  have hgo : ∀ (fuel : ℕ) (u : V), Fintype.card V - G.dist r u ≤ fuel →
      SteinerValid (hG.IsChild r) (bracketBuilderGo rep.children fuel u).ret := by
    intro fuel
    induction fuel with
    | zero =>
      intro u _ u' p l r' hsub
      simp only [bracketBuilderGo, timeM_ret_pure] at hsub
      rcases isSubtree_node_iff.mp hsub with h | h | h
      · cases h
      · exact absurd (isSubtree_nil_iff.mp h) (by simp)
      · exact absurd (isSubtree_nil_iff.mp h) (by simp)
    | succ fuel ih =>
      intro u hfuel
      set cs := rep.children u
      cases hk : cs.length with
      | zero =>
        have hret : (bracketBuilderGo rep.children (fuel + 1) u).ret =
            .node (.real u) .nil .nil := by
          simp [bracketBuilderGo, timeM_ret_bind, timeM_ret_pure, listLengthM_ret, cs, hk]
        rw [hret]
        intro u' p l r' hsub
        rcases isSubtree_node_iff.mp hsub with h | h | h
        · cases h
        · exact absurd (isSubtree_nil_iff.mp h) (by simp)
        · exact absurd (isSubtree_nil_iff.mp h) (by simp)
      | succ m =>
        have hret : (bracketBuilderGo rep.children (fuel + 1) u).ret =
            .node (.real u)
              (buildBracketGo u (bracketBuilderGo rep.children fuel) cs.length [] cs).ret.1
              .nil := by
          simp only [bracketBuilderGo, timeM_ret_bind, timeM_ret_pure, listLengthM_ret, cs, hk]
        have hchild_fuel : ∀ v ∈ cs, Fintype.card V - G.dist r v ≤ fuel := by
          intro v hv
          have hdist : G.dist r v = G.dist r u + 1 :=
            (hG.isChild_iff_adj_and_dist_eq.mp ((rep.mem_iff u v).mp hv)).2
          omega
        have hval_b := (buildBracketGo_steinerValid (hG.IsChild r) u
          (bracketBuilderGo rep.children fuel) cs.length [] cs (by omega) (le_refl _)
          (fun v hv ↦ by
            rw [List.take_length] at hv
            exact (bracketBuilderGo_spec rep fuel v (hchild_fuel v hv)).1)
          (fun v hv ↦ by
            rw [List.take_length] at hv
            exact (rep.mem_iff u v).mp hv)
          (fun v hv ↦ by
            rw [List.take_length] at hv
            exact ih v (hchild_fuel v hv))).2
        rw [hret]
        intro u' p l r' hsub
        rcases isSubtree_node_iff.mp hsub with h | h | h
        · cases h
        · exact hval_b u' p l r' h
        · exact absurd (isSubtree_nil_iff.mp h) (by simp)
  exact hgo (Fintype.card V) r (by simp)

/-- Predicate stating that every real-labeled node in `t` has empty right child. -/
@[expose] def RealRightNil {V : Type*} : BinaryTree (SteinerVertex V) → Prop
  | .nil => True
  | .node (.real _) l r => r = .nil ∧ RealRightNil l
  | .node (.steiner _ _) l r => RealRightNil l ∧ RealRightNil r

private lemma buildBracketGo_realRightNil {V : Type*} (owner : V)
    (buildChild : V → TimeM ℕ (BinaryTree (SteinerVertex V))) :
    ∀ (k : ℕ) (path : List Bool) (xs : List V), 1 ≤ k → k ≤ xs.length →
      (∀ x ∈ xs.take k, RealRightNil (buildChild x).ret) →
      RealRightNil (buildBracketGo owner buildChild k path xs).ret.1
  | 0, _, _, hk, _, _ => by omega
  | 1, _, [], _, hlen, _ => by simp at hlen
  | 1, path, x :: rest, _, _, hrr => by
    have ht : (buildBracketGo owner buildChild 1 path (x :: rest)).ret.1 = (buildChild x).ret := by
      simp [buildBracketGo, timeM_ret_bind, timeM_ret_pure]
    rw [ht]
    exact hrr x (by simp)
  | k + 2, path, xs, _, hlen, hrr => by
    set n := k + 2
    set k₁ := n / 2
    set k₂ := n - k₁
    have hsplit : xs.take n = xs.take k₁ ++ (xs.drop k₁).take k₂ := by
      have : k₁ + k₂ = n := by omega
      rw [← this, List.take_add]
    have hdrop₁ := (buildBracketGo_spec owner buildChild k₁ (false :: path) xs
      (by omega) (by omega)).1
    have ih₁ := buildBracketGo_realRightNil owner buildChild k₁ (false :: path) xs
      (by omega) (by omega) (fun x hx ↦ hrr x (hsplit ▸ List.mem_append_left _ hx))
    have ih₂ := buildBracketGo_realRightNil owner buildChild k₂ (true :: path) (xs.drop k₁)
      (by omega) (by simp; omega) (fun x hx ↦ hrr x (hsplit ▸ List.mem_append_right _ hx))
    rw [buildBracketGo]
    simp only [timeM_ret_bind, timeM_ret_pure]
    change RealRightNil (.node (.steiner owner path)
      (buildBracketGo owner buildChild k₁ (false :: path) xs).ret.1
      (buildBracketGo owner buildChild k₂ (true :: path)
        (buildBracketGo owner buildChild k₁ (false :: path) xs).ret.2).ret.1)
    rw [hdrop₁]
    exact ⟨ih₁, ih₂⟩

/-- Every real node in `bracketBuilderTree rep` initially has empty right child. -/
theorem bracketBuilderTree_realRightNil {V : Type*} [Fintype V] {G : SimpleGraph V}
    {hG : G.IsTree} {r : V} (rep : RootedChildrenRep G hG r) :
    RealRightNil (bracketBuilderTree rep) := by
  have hgo : ∀ (fuel : ℕ) (u : V), Fintype.card V - G.dist r u ≤ fuel →
      RealRightNil (bracketBuilderGo rep.children fuel u).ret := by
    intro fuel
    induction fuel with
    | zero =>
      intro u _
      simp [bracketBuilderGo, timeM_ret_pure, RealRightNil]
    | succ fuel ih =>
      intro u hfuel
      set cs := rep.children u
      cases hk : cs.length with
      | zero =>
        have hret : (bracketBuilderGo rep.children (fuel + 1) u).ret =
            .node (.real u) .nil .nil := by
          simp [bracketBuilderGo, timeM_ret_bind, timeM_ret_pure, listLengthM_ret, cs, hk]
        rw [hret]
        exact ⟨rfl, trivial⟩
      | succ m =>
        have hret : (bracketBuilderGo rep.children (fuel + 1) u).ret =
            .node (.real u)
              (buildBracketGo u (bracketBuilderGo rep.children fuel) cs.length [] cs).ret.1
              .nil := by
          simp only [bracketBuilderGo, timeM_ret_bind, timeM_ret_pure, listLengthM_ret, cs, hk]
        rw [hret]
        refine ⟨rfl, buildBracketGo_realRightNil u (bracketBuilderGo rep.children fuel)
          cs.length [] cs (by omega) (le_refl _) fun v hv ↦ ?_⟩
        rw [List.take_length] at hv
        have hdist : G.dist r v = G.dist r u + 1 :=
          (hG.isChild_iff_adj_and_dist_eq.mp ((rep.mem_iff u v).mp hv)).2
        exact ih v (by omega)
  exact hgo (Fintype.card V) r (by simp)

end SteinerStructure

end Papers.arxiv_2604_20786
