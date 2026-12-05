module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Júlia Baligács, Bartłomiej Bosek, Yann
   Disser, Andreas Emil Feldmann, Grzegorz Gutowski, Katarzyna Kępińska, Paweł Putra, Anna
   Zych-Pawlewicz, "Online and Incremental Fractional Vertex Cover on Trees", arXiv:2608.24630,
   https://arxiv.org/abs/2608.24630, DOI: https://doi.org/10.4230/LIPIcs.ESA.2026.158. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24630.Defs

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 3.1: `5/3` Lower Bound for Local Integral Algorithms (`prop:integral_lower`)

This module formalizes Proposition `prop:integral_lower` (lines 548–645) and Figures 1–2
(lines 555–677) of `arXiv:2608.24630` ("Online and Incremental Fractional Vertex Cover on Trees"):

- `ancDescVerts`, `AncDescIso`, `LocalRootedIntegralAlg`: formalization of integral incremental
  vertex cover algorithms on rooted trees whose decision upon arrival of edge `e = (u, v)`
  depends only on the ancestor-descendant subtree of `u` and `v`, the relative ordering of its
  edges, and the current cover restricted to that subtree.
- `greedyLocalIntegralAlg`: unconditional non-degenerate inhabitant of `LocalRootedIntegralAlg`.
- `symTree`, `symTreeOrder`: the 11-vertex symmetric tree instance of Figure 1
  (`fig:integral_example`).
- `local_integral_lower_bound`: Proposition `prop:integral_lower` — every local integral
  algorithm for incremental vertex cover on rooted trees has competitive ratio at least `5/3`.
- `exists_asymmetric_three_halves_integral_solution`: Figure 2 (`fig:asymmetric_solution`,
  lines 647–677) — the same 11-vertex instance admits an asymmetric `3/2`-competitive integral
  incremental vertex cover.
-/

public section

namespace Papers.arxiv_2608_24630

open SimpleGraph

/-! ### Ancestor-Descendant Subtrees and Local Integral Algorithms -/

section LocalModel

/-- The vertex set of the subtree consisting of all ancestors and descendants of `u` and `v`
in a rooted tree `(T, hT, r)` (Proposition `prop:integral_lower`, line 551). -/
def ancDescVerts {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r u v : V) : Set V :=
  {w : V | hT.IsAncestor r w u ∨ hT.IsAncestor r w v ∨
    hT.IsAncestor r u w ∨ hT.IsAncestor r v w}

/-- Characterization of membership in `ancDescVerts`. -/
theorem mem_ancDescVerts_iff {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {r u v w : V} :
    w ∈ ancDescVerts hT r u v ↔
      hT.IsAncestor r w u ∨ hT.IsAncestor r w v ∨
      hT.IsAncestor r u w ∨ hT.IsAncestor r v w :=
  Iff.rfl

/-- An isomorphism between the rooted ordered ancestor-descendant subtrees of arriving edges
`e_{t₁} = s(u₁, v₁)` and `e_{t₂} = s(u₂, v₂)` in `(T, hT, r, ord)`. -/
structure AncDescIso {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    {m : ℕ} (ord : EdgeOrder T m) (t₁ t₂ : Fin m)
    (u₁ v₁ u₂ v₂ : V) where
  /-- Edge `t₁` has endpoints `u₁, v₁`. -/
  edge₁ : ord.edge t₁ = s(u₁, v₁)
  /-- Edge `t₂` has endpoints `u₂, v₂`. -/
  edge₂ : ord.edge t₂ = s(u₂, v₂)
  /-- Underlying vertex bijection between the two ancestor-descendant vertex sets. -/
  toEquiv : ancDescVerts hT r u₁ v₁ ≃ ancDescVerts hT r u₂ v₂
  /-- The isomorphism fixes the root `r`. -/
  map_root : ∀ (hr₁ : r ∈ ancDescVerts hT r u₁ v₁), (toEquiv ⟨r, hr₁⟩).val = r
  /-- The isomorphism maps `u₁` to `u₂`. -/
  map_u : ∀ (hu₁ : u₁ ∈ ancDescVerts hT r u₁ v₁), (toEquiv ⟨u₁, hu₁⟩).val = u₂
  /-- The isomorphism maps `v₁` to `v₂`. -/
  map_v : ∀ (hv₁ : v₁ ∈ ancDescVerts hT r u₁ v₁), (toEquiv ⟨v₁, hv₁⟩).val = v₂
  /-- The isomorphism preserves tree adjacency on the ancestor-descendant subtrees. -/
  map_adj : ∀ (x y : ancDescVerts hT r u₁ v₁),
    T.Adj x.val y.val ↔ T.Adj (toEquiv x).val (toEquiv y).val
  /-- The isomorphism preserves the relative arrival ordering of all edges inside the
  ancestor-descendant subtrees. -/
  map_order : ∀ (i j i' j' : Fin m) (x₁ y₁ x₂ y₂ : ancDescVerts hT r u₁ v₁),
    ord.edge i = s(x₁.val, y₁.val) → ord.edge j = s(x₂.val, y₂.val) →
    ord.edge i' = s((toEquiv x₁).val, (toEquiv y₁).val) →
    ord.edge j' = s((toEquiv x₂).val, (toEquiv y₂).val) →
    (i.val < j.val ↔ i'.val < j'.val)

/-- An integral incremental vertex cover algorithm on finite rooted trees whose decision upon
arrival of edge `e_t = (u, v)` adds vertices within the ancestor-descendant subtree of `{u, v}`
and depends only on the rooted ordered ancestor-descendant subtree and the current cover
restricted to it (Proposition `prop:integral_lower`, lines 550–552). -/
structure LocalRootedIntegralAlg where
  /-- Vertices added to the integral vertex cover upon arrival of `ord.edge t`. -/
  added : ∀ (n : ℕ) (T : SimpleGraph (Fin n)), T.IsTree → Fin n →
    ∀ (m : ℕ), EdgeOrder T m → Fin m → Finset (Fin n)
  /-- At step `t` with arriving edge `s(u, v)`, every newly added vertex lies in the
  ancestor-descendant subtree of `u` and `v`. -/
  added_subset_ancDesc : ∀ (n : ℕ) (T : SimpleGraph (Fin n)) (hT : T.IsTree) (r : Fin n)
    (m : ℕ) (ord : EdgeOrder T m) (t : Fin m) (u v : Fin n),
    ord.edge t = s(u, v) →
    ∀ x ∈ added n T hT r m ord t, x ∈ ancDescVerts hT r u v
  /-- The cumulative cover after `t` arrivals covers `ord.prefixGraph t`. -/
  covers : ∀ (n : ℕ) (T : SimpleGraph (Fin n)) (hT : T.IsTree) (r : Fin n)
    (m : ℕ) (ord : EdgeOrder T m) (t : Fin (m + 1)),
    (ord.prefixGraph t.val).IsVertexCover
      (((Finset.univ.filter fun s : Fin m ↦ s.val < t.val).biUnion
        (added n T hT r m ord)) : Set (Fin n))
  /-- Locality / symmetry: if two edges `t₁, t₂` have isomorphic rooted ordered
  ancestor-descendant subtrees and matching current covers on those subtrees, then the
  algorithm adds isomorphic vertex sets at `t₁` and `t₂`. -/
  local_equivariant : ∀ (n : ℕ) (T : SimpleGraph (Fin n)) (hT : T.IsTree) (r : Fin n)
    (m : ℕ) (ord : EdgeOrder T m) (t₁ t₂ : Fin m) (u₁ v₁ u₂ v₂ : Fin n)
    (φ : AncDescIso hT r ord t₁ t₂ u₁ v₁ u₂ v₂),
    (∀ x : ancDescVerts hT r u₁ v₁,
      x.val ∈ (Finset.univ.filter fun s : Fin m ↦ s.val < t₁.val).biUnion
        (added n T hT r m ord) ↔
      (φ.toEquiv x).val ∈ (Finset.univ.filter fun s : Fin m ↦ s.val < t₂.val).biUnion
        (added n T hT r m ord)) →
    ∀ x : ancDescVerts hT r u₁ v₁,
      x.val ∈ added n T hT r m ord t₁ ↔ (φ.toEquiv x).val ∈ added n T hT r m ord t₂

/-- Cumulative integral cover `C_t : Finset (Fin n)` maintained by `A` after `t` steps. -/
def LocalRootedIntegralAlg.coverSet (A : LocalRootedIntegralAlg)
    {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r : Fin n)
    {m : ℕ} (ord : EdgeOrder T m) (t : Fin (m + 1)) : Finset (Fin n) :=
  (Finset.univ.filter fun s : Fin m ↦ s.val < t.val).biUnion (A.added n T hT r m ord)

/-- The indicator fractional vertex cover sequence `f_t : Fin n → ℝ` induced by `A`. -/
def LocalRootedIntegralAlg.toFracCover (A : LocalRootedIntegralAlg)
    {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r : Fin n)
    {m : ℕ} (ord : EdgeOrder T m) (t : Fin (m + 1)) (v : Fin n) : ℝ :=
  if v ∈ A.coverSet hT r ord t then 1 else 0

/-- `A.toFracCover` is a valid integral incremental fractional vertex cover sequence. -/
theorem LocalRootedIntegralAlg.toFracCover_valid (A : LocalRootedIntegralAlg)
    {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r : Fin n)
    {m : ℕ} (ord : EdgeOrder T m) :
    IsIncrementalFracVertexCover ord (A.toFracCover hT r ord) ∧
    IsIntegralCover (A.toFracCover hT r ord) := by
  refine ⟨isIncrementalFracVertexCover_iff.mpr ⟨fun t ↦ ?_, fun s t hst v ↦ ?_⟩,
    isIntegralCover_iff.mpr fun t v ↦ ?_⟩
  · exact isFracVertexCover_indicator_of_isVertexCover (A.covers n T hT r m ord t)
  · dsimp only [LocalRootedIntegralAlg.toFracCover]
    have hsub : A.coverSet hT r ord s ⊆ A.coverSet hT r ord t := by
      intro x hx
      simp only [LocalRootedIntegralAlg.coverSet, Finset.mem_biUnion, Finset.mem_filter,
        Finset.mem_univ, true_and] at hx ⊢
      obtain ⟨k, hks, hxk⟩ := hx
      exact ⟨k, lt_of_lt_of_le hks hst, hxk⟩
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (hsub h1) h2
    · norm_num
    · exact le_rfl
  · dsimp only [LocalRootedIntegralAlg.toFracCover]
    split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]

/-- Total weight of `A.toFracCover` at time `t` equals `(A.coverSet hT r ord t).card`. -/
theorem LocalRootedIntegralAlg.weight_eq_card (A : LocalRootedIntegralAlg)
    {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r : Fin n)
    {m : ℕ} (ord : EdgeOrder T m) (t : Fin (m + 1)) :
    fracVertexCoverWeight (A.toFracCover hT r ord t) = ((A.coverSet hT r ord t).card : ℝ) :=
  fracVertexCoverWeight_indicator (A.coverSet hT r ord t)

/-- Unconditional non-vacuity witness: the greedy endpoint algorithm (adding both endpoints of
each arriving edge) is a valid `LocalRootedIntegralAlg`. -/
def greedyLocalIntegralAlg : LocalRootedIntegralAlg where
  added _ _ _ _ _ ord t := Finset.univ.filter fun x ↦ x ∈ ord.edge t
  added_subset_ancDesc := by
    intro _ _ hT r _ ord t u v he x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, he] at hx
    rw [mem_ancDescVerts_iff]
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact Or.inl (hT.isAncestor_refl r x)
    · exact Or.inr (Or.inl (hT.isAncestor_refl r x))
  covers := by
    intro _ _ _ _ m ord t u v hadj
    rw [ord.prefixGraph_adj_iff] at hadj
    obtain ⟨s, hst, hs⟩ := hadj
    left
    change u ∈ (Finset.univ.filter fun k : Fin m ↦ k.val < t.val).biUnion _
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨s, hst, hs ▸ Sym2.mem_mk_left u v⟩
  local_equivariant := by
    intro _ _ hT r _ ord t₁ t₂ u₁ v₁ u₂ v₂ φ _ x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, φ.edge₁, φ.edge₂]
    have hu₁ : u₁ ∈ ancDescVerts hT r u₁ v₁ := Or.inl (hT.isAncestor_refl r u₁)
    have hv₁ : v₁ ∈ ancDescVerts hT r u₁ v₁ := Or.inr (Or.inl (hT.isAncestor_refl r v₁))
    constructor
    · intro hx
      rcases Sym2.mem_iff.mp hx with hxu | hxv
      · have hx' : x = ⟨u₁, hu₁⟩ := Subtype.ext hxu
        rw [hx', φ.map_u hu₁]; exact Sym2.mem_mk_left u₂ v₂
      · have hx' : x = ⟨v₁, hv₁⟩ := Subtype.ext hxv
        rw [hx', φ.map_v hv₁]; exact Sym2.mem_mk_right u₂ v₂
    · intro hφx
      rcases Sym2.mem_iff.mp hφx with hxu | hxv
      · have h1 : φ.toEquiv x = φ.toEquiv ⟨u₁, hu₁⟩ := Subtype.ext (hxu.trans (φ.map_u hu₁).symm)
        have h2 : x = ⟨u₁, hu₁⟩ := φ.toEquiv.injective h1
        rw [congrArg Subtype.val h2]; exact Sym2.mem_mk_left u₁ v₁
      · have h1 : φ.toEquiv x = φ.toEquiv ⟨v₁, hv₁⟩ := Subtype.ext (hxv.trans (φ.map_v hv₁).symm)
        have h2 : x = ⟨v₁, hv₁⟩ := φ.toEquiv.injective h1
        rw [congrArg Subtype.val h2]; exact Sym2.mem_mk_right u₁ v₁

end LocalModel

/-! ### Ancestor Characterization for `parentTree` -/

section ParentTreeAnc

private def isParentAncFuel {n : ℕ} (p : Fin (n + 1) → Fin (n + 1)) (u : Fin (n + 1)) :
    ℕ → Fin (n + 1) → Bool
  | 0, v => decide (u = v)
  | fuel + 1, v => if u = v then true else if v = 0 then false else isParentAncFuel p u fuel (p v)

private lemma isParentAncFuel_eq_of_ge {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (hlt : ∀ i : Fin (n + 1), i ≠ 0 → p i < i) (u : Fin (n + 1)) :
    ∀ (f₁ f₂ : ℕ) (v : Fin (n + 1)), v.val ≤ f₁ → v.val ≤ f₂ →
      isParentAncFuel p u f₁ v = isParentAncFuel p u f₂ v := by
  intro f₁
  induction f₁ with
  | zero =>
    intro f₂ v hv1 hv2
    have hv0 : v = 0 := Fin.ext (Nat.eq_zero_of_le_zero hv1)
    subst hv0
    cases f₂ with
    | zero => rfl
    | succ f₂ =>
      simp only [isParentAncFuel]
      by_cases huv : u = 0 <;> simp [huv]
  | succ f₁ ih =>
    intro f₂ v hv1 hv2
    cases f₂ with
    | zero =>
      have hv0 : v = 0 := Fin.ext (Nat.eq_zero_of_le_zero hv2)
      subst hv0
      simp only [isParentAncFuel]
      by_cases huv : u = 0 <;> simp [huv]
    | succ f₂ =>
      simp only [isParentAncFuel]
      by_cases huv : u = v
      · simp [huv]
      · by_cases hv0 : v = 0
        · simp [hv0]
        · simp only [huv, hv0, ↓reduceIte]
          have hlt_v : (p v).val < v.val := hlt v hv0
          exact ih f₂ (p v) (by omega) (by omega)

private lemma parentTree_uniquePath_le_and_anc {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (hlt : ∀ i : Fin (n + 1), i ≠ 0 → p i < i) (v : Fin (n + 1)) :
    (∀ w ∈ ((SimpleGraph.parentTree_isTree hlt).uniquePath 0 v).support, w ≤ v) ∧
    (∀ u : Fin (n + 1), (SimpleGraph.parentTree_isTree hlt).IsAncestor 0 u v ↔
      isParentAncFuel p u n v = true) := by
  set hT := SimpleGraph.parentTree_isTree hlt
  induction hk : v.val using Nat.strong_induction_on generalizing v with
  | _ k ih =>
    by_cases hv0 : v = 0
    · subst hv0
      refine ⟨fun w hw ↦ ?_, fun u ↦ ?_⟩
      · rw [hT.uniquePath_self] at hw
        simp only [Walk.support_nil, List.mem_singleton] at hw
        exact hw ▸ le_rfl
      · rw [hT.isAncestor_root_iff, isParentAncFuel_eq_of_ge p hlt u n 0 0 (Nat.zero_le _) le_rfl]
        simp [isParentAncFuel]
    · have hlt_v : p v < v := hlt v hv0
      obtain ⟨ih_le, ih_anc⟩ := ih (p v).val (hk ▸ hlt_v) (p v) rfl
      have hadj : (SimpleGraph.parentTree p).Adj (p v) v :=
        (SimpleGraph.parentTree_adj_self hlt hv0).symm
      have hv_notin : v ∉ (hT.uniquePath 0 (p v)).support := by
        intro hmem
        have hle := ih_le v hmem
        exact not_lt_of_ge hle hlt_v
      have hpath : ((hT.uniquePath 0 (p v)).concat hadj).IsPath :=
        (hT.uniquePath_isPath 0 (p v)).concat hv_notin hadj
      have huniq : hT.uniquePath 0 v = (hT.uniquePath 0 (p v)).concat hadj :=
        (hT.uniquePath_eq_of_isPath hpath).symm
      refine ⟨fun w hw ↦ ?_, fun u ↦ ?_⟩
      · rw [huniq, Walk.support_concat] at hw
        simp only [List.mem_append, List.mem_singleton] at hw
        rcases hw with hw' | rfl
        · exact (ih_le w hw').trans hlt_v.le
        · exact le_rfl
      · rw [hT.isAncestor_def, huniq, Walk.support_concat]
        simp only [List.mem_append, List.mem_singleton]
        have hfuel : isParentAncFuel p u n v = isParentAncFuel p u (n + 1) v :=
          isParentAncFuel_eq_of_ge p hlt u n (n + 1) v (Nat.lt_succ_iff.mp v.isLt) (by omega)
        rw [hfuel]
        simp only [isParentAncFuel]
        by_cases huv : u = v
        · simp [huv]
        · simp only [huv, hv0, ↓reduceIte, or_false]
          exact ih_anc u

end ParentTreeAnc

/-! ### The 11-Vertex Symmetric Tree Instance (Figure 1, `fig:integral_example`) -/

section SymTreeInstance

/-- Parent array for the 11-vertex symmetric tree of Figure 1 (`fig:integral_example`,
lines 555–632): `0=a, 1=b, 2=c, 3=d, 4=e, 5=f, 6=g, 7=h, 8=i, 9=j, 10=k`. -/
def symParent : Fin 11 → Fin 11
  | ⟨0, _⟩  => 0
  | ⟨1, _⟩  => 0
  | ⟨2, _⟩  => 0
  | ⟨3, _⟩  => 1
  | ⟨4, _⟩  => 2
  | ⟨5, _⟩  => 3
  | ⟨6, _⟩  => 4
  | ⟨7, _⟩  => 5
  | ⟨8, _⟩  => 6
  | ⟨9, _⟩  => 1
  | ⟨10, _⟩ => 2

private lemma symParent_lt : ∀ i : Fin 11, i ≠ 0 → symParent i < i := by
  intro i hi
  fin_cases i
  · exact absurd rfl hi
  all_goals decide

/-- The 11-vertex rooted tree of Figure 1 (`fig:integral_example`). -/
def symTree : SimpleGraph (Fin 11) :=
  SimpleGraph.parentTree symParent

/-- `symTree` is a tree. -/
theorem symTree_isTree : symTree.IsTree :=
  SimpleGraph.parentTree_isTree symParent_lt

/-- The edge arrival order `e_1, ..., e_{10}` of Figure 1: edge `t` (0-indexed) joins
`symParent (t + 1)` to `t + 1`. -/
def symTreeOrder : EdgeOrder symTree 10 where
  edge t := s(symParent ⟨t.val + 1, by omega⟩, ⟨t.val + 1, by omega⟩)
  injective := by
    intro i j h
    have hlt_i : (symParent ⟨i.val + 1, by omega⟩).val < i.val + 1 :=
      symParent_lt ⟨i.val + 1, by omega⟩ (fun heq ↦ Nat.succ_ne_zero _ (congrArg Fin.val heq))
    have hlt_j : (symParent ⟨j.val + 1, by omega⟩).val < j.val + 1 :=
      symParent_lt ⟨j.val + 1, by omega⟩ (fun heq ↦ Nat.succ_ne_zero _ (congrArg Fin.val heq))
    rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, h2⟩
    · have := congrArg Fin.val h2; dsimp only at this; exact Fin.ext (by omega)
    · have hv1 := congrArg Fin.val h1
      have hv2 := congrArg Fin.val h2
      dsimp only at hv1 hv2
      omega
  mem_edgeSet := by
    intro t
    have hne : (⟨t.val + 1, by omega⟩ : Fin 11) ≠ 0 :=
      fun h ↦ Nat.succ_ne_zero _ (congrArg Fin.val h)
    exact (SimpleGraph.parentTree_adj_self symParent_lt hne).symm
  surj_edgeSet := by
    intro e he
    rcases e with ⟨u, v⟩
    have hadj : symTree.Adj u v := he
    rw [symTree, SimpleGraph.parentTree_adj symParent_lt] at hadj
    rcases hadj with ⟨hu0, hpu⟩ | ⟨hv0, hpv⟩
    · have hu_pos : 0 < u.val := Nat.pos_of_ne_zero fun h ↦ hu0 (Fin.ext h)
      refine ⟨⟨u.val - 1, by omega⟩, ?_⟩
      have heq : (⟨(⟨u.val - 1, by omega⟩ : Fin 10).val + 1, by omega⟩ : Fin 11) = u :=
        Fin.ext (by dsimp only; omega)
      simp only [heq, hpu, Sym2.eq_swap]
    · have hv_pos : 0 < v.val := Nat.pos_of_ne_zero fun h ↦ hv0 (Fin.ext h)
      refine ⟨⟨v.val - 1, by omega⟩, ?_⟩
      have heq : (⟨(⟨v.val - 1, by omega⟩ : Fin 10).val + 1, by omega⟩ : Fin 11) = v :=
        Fin.ext (by dsimp only; omega)
      simp only [heq, hpv]

/-- Left-right symmetry involution on `symTree` swapping `b↔c, d↔e, f↔g, h↔i, j↔k`
and fixing `a`. -/
def symSwapFun : Fin 11 → Fin 11
  | ⟨0, _⟩  => 0
  | ⟨1, _⟩  => 2
  | ⟨2, _⟩  => 1
  | ⟨3, _⟩  => 4
  | ⟨4, _⟩  => 3
  | ⟨5, _⟩  => 6
  | ⟨6, _⟩  => 5
  | ⟨7, _⟩  => 8
  | ⟨8, _⟩  => 7
  | ⟨9, _⟩  => 10
  | ⟨10, _⟩ => 9

private lemma symSwapFun_involutive : Function.Involutive symSwapFun := by
  intro x; fin_cases x <;> rfl

private lemma mem_ancDesc_left_iff (w : Fin 11) :
    w ∈ ancDescVerts symTree_isTree 0 1 3 ↔
      w = 0 ∨ w = 1 ∨ w = 3 ∨ w = 5 ∨ w = 7 ∨ w = 9 := by
  have hanc := parentTree_uniquePath_le_and_anc symParent symParent_lt
  rw [mem_ancDescVerts_iff]
  change ((SimpleGraph.parentTree_isTree symParent_lt).IsAncestor 0 w 1 ∨
    (SimpleGraph.parentTree_isTree symParent_lt).IsAncestor 0 w 3 ∨
    (SimpleGraph.parentTree_isTree symParent_lt).IsAncestor 0 1 w ∨
    (SimpleGraph.parentTree_isTree symParent_lt).IsAncestor 0 3 w) ↔ _
  rw [(hanc 1).2 w, (hanc 3).2 w, (hanc w).2 1, (hanc w).2 3]
  fin_cases w <;> decide

private lemma mem_ancDesc_right_iff (w : Fin 11) :
    w ∈ ancDescVerts symTree_isTree 0 2 4 ↔
      w = 0 ∨ w = 2 ∨ w = 4 ∨ w = 6 ∨ w = 8 ∨ w = 10 := by
  have hanc := parentTree_uniquePath_le_and_anc symParent symParent_lt
  rw [mem_ancDescVerts_iff]
  change ((SimpleGraph.parentTree_isTree symParent_lt).IsAncestor 0 w 2 ∨
    (SimpleGraph.parentTree_isTree symParent_lt).IsAncestor 0 w 4 ∨
    (SimpleGraph.parentTree_isTree symParent_lt).IsAncestor 0 2 w ∨
    (SimpleGraph.parentTree_isTree symParent_lt).IsAncestor 0 4 w) ↔ _
  rw [(hanc 2).2 w, (hanc 4).2 w, (hanc w).2 2, (hanc w).2 4]
  fin_cases w <;> decide

private lemma symSwapFun_mem_right {w : Fin 11}
    (hw : w ∈ ancDescVerts symTree_isTree 0 1 3) :
    symSwapFun w ∈ ancDescVerts symTree_isTree 0 2 4 := by
  rw [mem_ancDesc_left_iff] at hw
  rw [mem_ancDesc_right_iff]
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma symSwapFun_mem_left {w : Fin 11}
    (hw : w ∈ ancDescVerts symTree_isTree 0 2 4) :
    symSwapFun w ∈ ancDescVerts symTree_isTree 0 1 3 := by
  rw [mem_ancDesc_right_iff] at hw
  rw [mem_ancDesc_left_iff]
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma symTreeOrder_edge_swap_of_left (k k' : Fin 10) (a b : Fin 11)
    (ha : a ∈ ancDescVerts symTree_isTree 0 1 3)
    (hb : b ∈ ancDescVerts symTree_isTree 0 1 3)
    (hk : symTreeOrder.edge k = s(a, b))
    (hk' : symTreeOrder.edge k' = s(symSwapFun a, symSwapFun b)) :
    k'.val = k.val + 1 := by
  -- Every vertex in ancDescVerts 0 1 3 is 0 or odd; hence k+1 must be odd (so k is even)
  have hmem_v : (⟨k.val + 1, by omega⟩ : Fin 11) ∈ ancDescVerts symTree_isTree 0 1 3 := by
    rcases Sym2.eq_iff.mp hk with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact hb
    · exact ha
  rw [mem_ancDesc_left_iff] at hmem_v
  have hk_even : k = 0 ∨ k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 8 := by
    fin_cases k <;> simp at hmem_v ⊢
  have hnext : ∀ (m : Fin 10) (hm : m.val + 1 < 10),
      m = 0 ∨ m = 2 ∨ m = 4 ∨ m = 6 ∨ m = 8 →
      symTreeOrder.edge ⟨m.val + 1, hm⟩ =
        Sym2.map symSwapFun (symTreeOrder.edge m) := by
    intro m hm hmev
    rcases hmev with rfl | rfl | rfl | rfl | rfl <;> rfl
  have hlt10 : k.val + 1 < 10 := by
    rcases hk_even with rfl | rfl | rfl | rfl | rfl <;> decide
  have heq_img : symTreeOrder.edge ⟨k.val + 1, hlt10⟩ = s(symSwapFun a, symSwapFun b) := by
    rw [hnext k hlt10 hk_even, hk]
    rfl
  have hk'_eq : k' = ⟨k.val + 1, hlt10⟩ := symTreeOrder.injective (hk'.trans heq_img.symm)
  exact congrArg Fin.val hk'_eq

private def symAncDescIso :
    AncDescIso symTree_isTree 0 symTreeOrder ⟨2, by omega⟩ ⟨3, by omega⟩ 1 3 2 4 where
  edge₁ := rfl
  edge₂ := rfl
  toEquiv :=
    { toFun := fun x ↦ ⟨symSwapFun x.val, symSwapFun_mem_right x.property⟩
      invFun := fun y ↦ ⟨symSwapFun y.val, symSwapFun_mem_left y.property⟩
      left_inv := fun x ↦ Subtype.ext (symSwapFun_involutive x.val)
      right_inv := fun y ↦ Subtype.ext (symSwapFun_involutive y.val) }
  map_root := fun _ ↦ rfl
  map_u := fun _ ↦ rfl
  map_v := fun _ ↦ rfl
  map_adj := by
    intro ⟨x, hx⟩ ⟨y, hy⟩
    rw [mem_ancDesc_left_iff] at hx hy
    change symTree.Adj x y ↔ symTree.Adj (symSwapFun x) (symSwapFun y)
    simp only [symTree, SimpleGraph.parentTree_adj symParent_lt]
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide
  map_order := by
    intro i j i' j' ⟨x₁, hx₁⟩ ⟨y₁, hy₁⟩ ⟨x₂, hx₂⟩ ⟨y₂, hy₂⟩ hi hj hi' hj'
    have hi_eq := symTreeOrder_edge_swap_of_left i i' x₁ y₁ hx₁ hy₁ hi hi'
    have hj_eq := symTreeOrder_edge_swap_of_left j j' x₂ y₂ hx₂ hy₂ hj hj'
    omega

/-! ### Exact OPT Upper Bounds on `symTreeOrder` at `t = 2, 6, 10` -/

private lemma symTreeOrder_opt2_le : optFrac (symTreeOrder.prefixGraph 2) ≤ 1 := by
  have hcov : (symTreeOrder.prefixGraph 2).IsVertexCover
      (({0} : Finset (Fin 11)) : Set (Fin 11)) := by
    intro u v hadj
    rw [symTreeOrder.prefixGraph_adj_iff] at hadj
    obtain ⟨i, hi, hei⟩ := hadj
    have hi' : i = 0 ∨ i = 1 := by
      fin_cases i <;> simp_all
    rcases hi' with rfl | rfl <;>
      · simp only [symTreeOrder, symParent, Sym2.eq_iff] at hei
        rcases hei with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  have h := optFrac_le_card_of_isVertexCover hcov
  simpa using h

private lemma symTreeOrder_opt6_le : optFrac (symTreeOrder.prefixGraph 6) ≤ 3 := by
  have hcov : (symTreeOrder.prefixGraph 6).IsVertexCover
      (({0, 3, 4} : Finset (Fin 11)) : Set (Fin 11)) := by
    intro u v hadj
    rw [symTreeOrder.prefixGraph_adj_iff] at hadj
    obtain ⟨i, hi, hei⟩ := hadj
    fin_cases i
    all_goals
      dsimp only at hi
      first
      | omega
      | (simp only [symTreeOrder, symParent, Sym2.eq_iff] at hei
         rcases hei with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)
  have h := optFrac_le_card_of_isVertexCover hcov
  simpa using h

private lemma symTreeOrder_opt10_le : optFrac (symTreeOrder.prefixGraph 10) ≤ 4 := by
  have hcov : (symTreeOrder.prefixGraph 10).IsVertexCover
      (({1, 2, 5, 6} : Finset (Fin 11)) : Set (Fin 11)) := by
    intro u v hadj
    rw [symTreeOrder.prefixGraph_adj_iff] at hadj
    obtain ⟨i, _, hei⟩ := hadj
    fin_cases i
    all_goals
      simp only [symTreeOrder, symParent, Sym2.eq_iff] at hei
      rcases hei with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have h := optFrac_le_card_of_isVertexCover hcov
  simpa using h

/-! ### Proposition `prop:integral_lower` (Section 3.1, lines 548–645) -/

/-- **Section 3.1, Proposition `prop:integral_lower` (lines 548–645)**:
Every local integral algorithm for incremental vertex cover on rooted trees has competitive ratio
at least `5/3`. -/
theorem local_integral_lower_bound (A : LocalRootedIntegralAlg) (ρ : ℝ)
    (hcomp : ∀ (n : ℕ) (T : SimpleGraph (Fin n)) (hT : T.IsTree) (r : Fin n)
      (m : ℕ) (ord : EdgeOrder T m),
      IsCompetitive ord (A.toFracCover hT r ord) ρ) :
    5 / 3 ≤ ρ := by
  have hinst := isCompetitive_iff.mp (hcomp 11 symTree symTree_isTree 0 10 symTreeOrder)
  set C : Fin 11 → Finset (Fin 11) := fun t ↦ A.coverSet symTree_isTree 0 symTreeOrder t
  have hcov : ∀ t : Fin 11, (symTreeOrder.prefixGraph t.val).IsVertexCover ((C t) : Set (Fin 11)) :=
    fun t ↦ A.covers 11 symTree symTree_isTree 0 10 symTreeOrder t
  have hmono : ∀ {s t : Fin 11}, s ≤ t → C s ⊆ C t := by
    intro s t hst x hx
    simp only [C, LocalRootedIntegralAlg.coverSet, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_univ, true_and] at hx ⊢
    obtain ⟨k, hks, hxk⟩ := hx
    exact ⟨k, lt_of_lt_of_le hks hst, hxk⟩
  have hbound : ∀ t : Fin 11, 1 ≤ t.val →
      ((C t).card : ℝ) ≤ ρ * optFrac (symTreeOrder.prefixGraph t.val) := by
    intro t ht
    have := hinst t ht
    rwa [A.weight_eq_card symTree_isTree 0 symTreeOrder t] at this
  have hρ_nn : 0 ≤ ρ := by
    have h1 := hbound ⟨2, by omega⟩ (by simp)
    have hopt_pos : 0 < optFrac (symTreeOrder.prefixGraph 2) :=
      symTreeOrder.optFrac_prefixGraph_pos (t := ⟨2, by omega⟩) (by simp)
    have hcard_nn : (0 : ℝ) ≤ ((C ⟨2, by omega⟩).card : ℝ) := Nat.cast_nonneg _
    nlinarith
  -- Helper: edge i is present in prefixGraph t when i < t
  have hadj_of_lt : ∀ (t : Fin 11) (i : Fin 10), i.val < t.val →
      (symTreeOrder.prefixGraph t.val).Adj (symParent ⟨i.val + 1, by omega⟩)
        ⟨i.val + 1, by omega⟩ := by
    intro t i hi
    exact (symTreeOrder.prefixGraph_adj_iff t.val).mpr ⟨i, hi, rfl⟩
  -- Step 1: Analyze C 2 (line 639). If C 2 ≠ {0}, then #(C 2) ≥ 2, so ρ ≥ 2 ≥ 5/3!
  by_cases hC2_ge2 : 2 ≤ (C ⟨2, by omega⟩).card
  · have h2 := hbound ⟨2, by omega⟩ (by simp)
    have hcard : (2 : ℝ) ≤ ((C ⟨2, by omega⟩).card : ℝ) := by exact_mod_cast hC2_ge2
    have hopt2 := symTreeOrder_opt2_le
    nlinarith
  · -- So #(C 2) ≤ 1; since edges (0,1) and (0,2) are covered, C 2 MUST equal {0}!
    have h0_in_C2 : (0 : Fin 11) ∈ C ⟨2, by omega⟩ := by
      by_contra h0
      have h1 : (1 : Fin 11) ∈ C ⟨2, by omega⟩ := by
        rcases hcov ⟨2, by omega⟩ (hadj_of_lt ⟨2, by omega⟩ ⟨0, by omega⟩ (by simp)) with h | h
        · exact absurd h h0
        · exact h
      have h2 : (2 : Fin 11) ∈ C ⟨2, by omega⟩ := by
        rcases hcov ⟨2, by omega⟩ (hadj_of_lt ⟨2, by omega⟩ ⟨1, by omega⟩ (by simp)) with h | h
        · exact absurd h h0
        · exact h
      have hsub : ({1, 2} : Finset (Fin 11)) ⊆ C ⟨2, by omega⟩ := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hle := Finset.card_le_card hsub
      have hcard2 : ({1, 2} : Finset (Fin 11)).card = 2 := by decide
      rw [hcard2] at hle
      omega
    have hC2_eq : C ⟨2, by omega⟩ = {0} := by
      have hsub : ({0} : Finset (Fin 11)) ⊆ C ⟨2, by omega⟩ :=
        Finset.singleton_subset_iff.mpr h0_in_C2
      have hcard_eq : (C ⟨2, by omega⟩).card = 1 := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_singleton] at h1
        omega
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard_eq]; simp)).symm
    -- Step 2: Analyze step t₁ = 2 (edge (1, 3)) and t₂ = 3 (edge (2, 4)) via symmetry!
    set S2 := A.added 11 symTree symTree_isTree 0 10 symTreeOrder ⟨2, by omega⟩
    set S3 := A.added 11 symTree symTree_isTree 0 10 symTreeOrder ⟨3, by omega⟩
    have hC3_eq : C ⟨3, by omega⟩ = C ⟨2, by omega⟩ ∪ S2 := by
      ext x
      simp only [C, S2, LocalRootedIntegralAlg.coverSet, Finset.mem_union, Finset.mem_biUnion,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨s, hs, hxs⟩
        change s.val < 3 at hs
        by_cases h2 : s.val < 2
        · exact Or.inl ⟨s, h2, hxs⟩
        · have hs2 : s = ⟨2, by omega⟩ := Fin.ext (by change s.val = 2; omega)
          exact Or.inr (hs2 ▸ hxs)
      · rintro (⟨s, hs, hxs⟩ | hxs)
        · exact ⟨s, by change s.val < 2 at hs; omega, hxs⟩
        · exact ⟨⟨2, by omega⟩, by dsimp only; omega, hxs⟩
    have hC4_eq : C ⟨4, by omega⟩ = C ⟨3, by omega⟩ ∪ S3 := by
      ext x
      simp only [C, S3, LocalRootedIntegralAlg.coverSet, Finset.mem_union, Finset.mem_biUnion,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨s, hs, hxs⟩
        change s.val < 4 at hs
        by_cases h3 : s.val < 3
        · exact Or.inl ⟨s, h3, hxs⟩
        · have hs3 : s = ⟨3, by omega⟩ := Fin.ext (by change s.val = 3; omega)
          exact Or.inr (hs3 ▸ hxs)
      · rintro (⟨s, hs, hxs⟩ | hxs)
        · exact ⟨s, by change s.val < 3 at hs; omega, hxs⟩
        · exact ⟨⟨3, by omega⟩, by dsimp only; omega, hxs⟩
    -- S2 ⊆ ancDescVerts 0 1 3 = {0, 1, 3, 5, 7, 9}
    have hS2_sub : ∀ x ∈ S2, x ∈ ancDescVerts symTree_isTree 0 1 3 :=
      A.added_subset_ancDesc 11 symTree symTree_isTree 0 10 symTreeOrder ⟨2, by omega⟩ 1 3 rfl
    -- Therefore C 2 on left subtree matches C 3 on right subtree!
    have hmatch : ∀ x : ancDescVerts symTree_isTree 0 1 3,
        x.val ∈ C ⟨2, by omega⟩ ↔ (symAncDescIso.toEquiv x).val ∈ C ⟨3, by omega⟩ := by
      intro ⟨x, hx⟩
      rw [hC3_eq, hC2_eq, Finset.mem_union, Finset.mem_singleton, Finset.mem_singleton]
      change x = 0 ↔ symSwapFun x = 0 ∨ symSwapFun x ∈ S2
      rw [mem_ancDesc_left_iff] at hx
      constructor
      · rintro rfl; exact Or.inl rfl
      · rintro (h0 | hS2)
        · rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [symSwapFun] at h0 ⊢
        · have hmemL := hS2_sub _ hS2
          rw [mem_ancDesc_left_iff] at hmemL
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
          · rfl
          all_goals (simp [symSwapFun] at hmemL)
    have hsym := A.local_equivariant 11 symTree symTree_isTree 0 10 symTreeOrder
      ⟨2, by omega⟩ ⟨3, by omega⟩ 1 3 2 4 symAncDescIso hmatch
    -- Edge (1, 3) is covered by C 3 = {0} ∪ S2, so 1 ∈ S2 ∨ 3 ∈ S2!
    have h13_cov : (1 : Fin 11) ∈ S2 ∨ (3 : Fin 11) ∈ S2 := by
      rcases hcov ⟨3, by omega⟩ (hadj_of_lt ⟨3, by omega⟩ ⟨2, by omega⟩ (by simp)) with h1 | h3
      · change (1 : Fin 11) ∈ ((C ⟨3, by omega⟩) : Set (Fin 11)) at h1
        rw [Finset.mem_coe, hC3_eq, hC2_eq, Finset.mem_union, Finset.mem_singleton] at h1
        exact Or.inl (h1.resolve_left (by decide))
      · change (3 : Fin 11) ∈ ((C ⟨3, by omega⟩) : Set (Fin 11)) at h3
        rw [Finset.mem_coe, hC3_eq, hC2_eq, Finset.mem_union, Finset.mem_singleton] at h3
        exact Or.inr (h3.resolve_left (by decide))
    rcases h13_cov with h1S2 | h3S2
    · -- Case 1: Both parents 1 and 2 are selected (line 641): {0, 1, 2} ⊆ C 4 ⊆ C 6
      have h2S3 : (2 : Fin 11) ∈ S3 :=
        (hsym ⟨1, (mem_ancDesc_left_iff 1).mpr (by decide)⟩).mp h1S2
      have h0_C6 : (0 : Fin 11) ∈ C ⟨6, by omega⟩ :=
        hmono (show (⟨2, by omega⟩ : Fin 11) ≤ ⟨6, by omega⟩ by simp) h0_in_C2
      have h1_C6 : (1 : Fin 11) ∈ C ⟨6, by omega⟩ :=
        hmono (show (⟨3, by omega⟩ : Fin 11) ≤ ⟨6, by omega⟩ by simp)
          (by rw [hC3_eq]; exact Finset.mem_union_right _ h1S2)
      have h2_C6 : (2 : Fin 11) ∈ C ⟨6, by omega⟩ :=
        hmono (show (⟨4, by omega⟩ : Fin 11) ≤ ⟨6, by omega⟩ by simp)
          (by rw [hC4_eq]; exact Finset.mem_union_right _ h2S3)
      -- Edges (3, 5) and (4, 6) are covered by C 6
      have h35 : (3 : Fin 11) ∈ C ⟨6, by omega⟩ ∨ (5 : Fin 11) ∈ C ⟨6, by omega⟩ :=
        hcov ⟨6, by omega⟩ (hadj_of_lt ⟨6, by omega⟩ ⟨4, by omega⟩ (by simp))
      have h46 : (4 : Fin 11) ∈ C ⟨6, by omega⟩ ∨ (6 : Fin 11) ∈ C ⟨6, by omega⟩ :=
        hcov ⟨6, by omega⟩ (hadj_of_lt ⟨6, by omega⟩ ⟨5, by omega⟩ (by simp))
      obtain ⟨x, hx_mem, hx_in⟩ : ∃ x ∈ ({3, 5} : Finset (Fin 11)), x ∈ C ⟨6, by omega⟩ := by
        rcases h35 with h | h <;> [exact ⟨3, by simp, h⟩; exact ⟨5, by simp, h⟩]
      obtain ⟨y, hy_mem, hy_in⟩ : ∃ y ∈ ({4, 6} : Finset (Fin 11)), y ∈ C ⟨6, by omega⟩ := by
        rcases h46 with h | h <;> [exact ⟨4, by simp, h⟩; exact ⟨6, by simp, h⟩]
      have hsub : ({0, 1, 2, x, y} : Finset (Fin 11)) ⊆ C ⟨6, by omega⟩ := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl <;> assumption
      have hcard5 : ({0, 1, 2, x, y} : Finset (Fin 11)).card = 5 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx_mem hy_mem
        rcases hx_mem with rfl | rfl <;> rcases hy_mem with rfl | rfl <;> decide
      have hC6_ge5 : (5 : ℝ) ≤ ((C ⟨6, by omega⟩).card : ℝ) := by
        have := Finset.card_le_card hsub
        rw [hcard5] at this
        exact_mod_cast this
      have h6 := hbound ⟨6, by omega⟩ (by simp)
      have hopt6 := symTreeOrder_opt6_le
      nlinarith
    · -- Case 2: Both children 3 and 4 are selected (lines 642–643): {0, 3, 4} ⊆ C 4 ⊆ C 10
      have h4S3 : (4 : Fin 11) ∈ S3 :=
        (hsym ⟨3, (mem_ancDesc_left_iff 3).mpr (by decide)⟩).mp h3S2
      have h0_C10 : (0 : Fin 11) ∈ C ⟨10, by omega⟩ :=
        hmono (show (⟨2, by omega⟩ : Fin 11) ≤ ⟨10, by omega⟩ by simp) h0_in_C2
      have h3_C10 : (3 : Fin 11) ∈ C ⟨10, by omega⟩ :=
        hmono (show (⟨3, by omega⟩ : Fin 11) ≤ ⟨10, by omega⟩ by simp)
          (by rw [hC3_eq]; exact Finset.mem_union_right _ h3S2)
      have h4_C10 : (4 : Fin 11) ∈ C ⟨10, by omega⟩ :=
        hmono (show (⟨4, by omega⟩ : Fin 11) ≤ ⟨10, by omega⟩ by simp)
          (by rw [hC4_eq]; exact Finset.mem_union_right _ h4S3)
      -- Edges (5, 7), (6, 8), (1, 9), (2, 10) are covered by C 10
      have h57 : (5 : Fin 11) ∈ C ⟨10, by omega⟩ ∨ (7 : Fin 11) ∈ C ⟨10, by omega⟩ :=
        hcov ⟨10, by omega⟩ (hadj_of_lt ⟨10, by omega⟩ ⟨6, by omega⟩ (by simp))
      have h68 : (6 : Fin 11) ∈ C ⟨10, by omega⟩ ∨ (8 : Fin 11) ∈ C ⟨10, by omega⟩ :=
        hcov ⟨10, by omega⟩ (hadj_of_lt ⟨10, by omega⟩ ⟨7, by omega⟩ (by simp))
      have h19 : (1 : Fin 11) ∈ C ⟨10, by omega⟩ ∨ (9 : Fin 11) ∈ C ⟨10, by omega⟩ :=
        hcov ⟨10, by omega⟩ (hadj_of_lt ⟨10, by omega⟩ ⟨8, by omega⟩ (by simp))
      have h210 : (2 : Fin 11) ∈ C ⟨10, by omega⟩ ∨ (10 : Fin 11) ∈ C ⟨10, by omega⟩ :=
        hcov ⟨10, by omega⟩ (hadj_of_lt ⟨10, by omega⟩ ⟨9, by omega⟩ (by simp))
      obtain ⟨w₁, hw₁_m, hw₁_in⟩ : ∃ w ∈ ({5, 7} : Finset (Fin 11)), w ∈ C ⟨10, by omega⟩ := by
        rcases h57 with h | h <;> [exact ⟨5, by simp, h⟩; exact ⟨7, by simp, h⟩]
      obtain ⟨w₂, hw₂_m, hw₂_in⟩ : ∃ w ∈ ({6, 8} : Finset (Fin 11)), w ∈ C ⟨10, by omega⟩ := by
        rcases h68 with h | h <;> [exact ⟨6, by simp, h⟩; exact ⟨8, by simp, h⟩]
      obtain ⟨w₃, hw₃_m, hw₃_in⟩ : ∃ w ∈ ({1, 9} : Finset (Fin 11)), w ∈ C ⟨10, by omega⟩ := by
        rcases h19 with h | h <;> [exact ⟨1, by simp, h⟩; exact ⟨9, by simp, h⟩]
      obtain ⟨w₄, hw₄_m, hw₄_in⟩ : ∃ w ∈ ({2, 10} : Finset (Fin 11)), w ∈ C ⟨10, by omega⟩ := by
        rcases h210 with h | h <;> [exact ⟨2, by simp, h⟩; exact ⟨10, by simp, h⟩]
      have hsub : ({0, 3, 4, w₁, w₂, w₃, w₄} : Finset (Fin 11)) ⊆ C ⟨10, by omega⟩ := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      have hcard7 : ({0, 3, 4, w₁, w₂, w₃, w₄} : Finset (Fin 11)).card = 7 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw₁_m hw₂_m hw₃_m hw₄_m
        rcases hw₁_m with rfl | rfl <;> rcases hw₂_m with rfl | rfl <;>
          rcases hw₃_m with rfl | rfl <;> rcases hw₄_m with rfl | rfl <;> decide
      have hC10_ge7 : (7 : ℝ) ≤ ((C ⟨10, by omega⟩).card : ℝ) := by
        have := Finset.card_le_card hsub
        rw [hcard7] at this
        exact_mod_cast this
      have h10 := hbound ⟨10, by omega⟩ (by simp)
      have hopt10 := symTreeOrder_opt10_le
      nlinarith

/-! ### Asymmetric `3/2`-Competitive Integral Solution (Figure 2, `fig:asymmetric_solution`) -/

private def asymEnterTime : Fin 11 → ℕ
  | ⟨0, _⟩  => 1
  | ⟨2, _⟩  => 4
  | ⟨3, _⟩  => 3
  | ⟨6, _⟩  => 6
  | ⟨7, _⟩  => 7
  | ⟨9, _⟩  => 9
  | _       => 11

private def asymCoverSet (t : Fin 11) : Finset (Fin 11) :=
  Finset.univ.filter fun v ↦ asymEnterTime v ≤ t.val

private lemma asymEnterTime_covers_edge (i : Fin 10) :
    asymEnterTime (symParent ⟨i.val + 1, by omega⟩) ≤ i.val + 1 ∨
    asymEnterTime ⟨i.val + 1, by omega⟩ ≤ i.val + 1 := by
  fin_cases i <;> decide

private lemma optFrac_ge_of_disjoint_edges {t : Fin 11} {es : List (Fin 11 × Fin 11)}
    (hadj : ∀ p ∈ es, (symTreeOrder.prefixGraph t.val).Adj p.1 p.2)
    (hdisj : (es.flatMap fun p ↦ [p.1, p.2]).Nodup) :
    (es.length : ℝ) ≤ optFrac (symTreeOrder.prefixGraph t.val) := by
  rw [le_optFrac_iff]
  intro f hf
  rw [fracVertexCoverWeight_eq_sum]
  let S : Finset (Fin 11) := (es.flatMap fun p ↦ [p.1, p.2]).toFinset
  have hsub : ∑ v ∈ S, f v ≤ ∑ v : Fin 11, f v :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ ↦ hf.nonneg v
  have hsum_list : ∑ v ∈ S, f v = (es.map fun p ↦ f p.1 + f p.2).sum := by
    have h1 : ∑ v ∈ S, f v = ((es.flatMap fun p ↦ [p.1, p.2]).map f).sum :=
      List.sum_toFinset f hdisj
    rw [h1]
    clear h1 hsub S hadj hdisj
    induction es with
    | nil => simp
    | cons p ps ih =>
      simp [List.flatMap_cons, ih, add_assoc]
  have hge_len : (es.length : ℝ) ≤ (es.map fun p ↦ f p.1 + f p.2).sum := by
    clear hsum_list hsub S hdisj
    induction es with
    | nil => simp
    | cons p ps ih =>
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
      have h1 : 1 ≤ f p.1 + f p.2 := hf.cover (hadj p List.mem_cons_self)
      have h2 := ih (fun q hq ↦ hadj q (List.mem_cons_of_mem _ hq))
      linarith
  linarith

/-- **Section 3.1, Figure 2 (`fig:asymmetric_solution`, lines 647–677)**:
The symmetric 11-vertex instance `(symTree, symTreeOrder)` of Proposition `prop:integral_lower`
admits an asymmetric `3/2`-competitive integral incremental vertex cover. -/
theorem exists_asymmetric_three_halves_integral_solution :
    ∃ f : Fin 11 → Fin 11 → ℝ,
      IsIncrementalFracVertexCover symTreeOrder f ∧
      IsIntegralCover f ∧
      IsCompetitive symTreeOrder f (3 / 2) := by
  let f : Fin 11 → Fin 11 → ℝ := fun t v ↦ if v ∈ asymCoverSet t then 1 else 0
  refine ⟨f, isIncrementalFracVertexCover_iff.mpr ⟨fun t ↦ ?_, fun s t hst v ↦ ?_⟩,
    isIntegralCover_iff.mpr fun t v ↦ ?_, isCompetitive_iff.mpr fun t ht ↦ ?_⟩
  · apply isFracVertexCover_indicator_of_isVertexCover
    intro u v hadj
    rw [symTreeOrder.prefixGraph_adj_iff] at hadj
    obtain ⟨i, hi, hei⟩ := hadj
    have hcov_i := asymEnterTime_covers_edge i
    simp only [symTreeOrder, Sym2.eq_iff] at hei
    simp only [Finset.mem_coe, asymCoverSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hei with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hcov_i.imp (fun h ↦ le_trans h hi) (fun h ↦ le_trans h hi)
    · exact hcov_i.symm.imp (fun h ↦ le_trans h hi) (fun h ↦ le_trans h hi)
  · dsimp only [f]
    have hsub : asymCoverSet s ⊆ asymCoverSet t := fun x hx ↦ by
      simp only [asymCoverSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact le_trans hx hst
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (hsub h1) h2
    · norm_num
    · exact le_rfl
  · dsimp only [f]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
  · have hwt : fracVertexCoverWeight (f t) = ((asymCoverSet t).card : ℝ) :=
      fracVertexCoverWeight_indicator (asymCoverSet t)
    rw [hwt]
    have hadj_of_idx : ∀ (i : Fin 10), i.val < t.val →
        (symTreeOrder.prefixGraph t.val).Adj (symParent ⟨i.val + 1, by omega⟩)
          ⟨i.val + 1, by omega⟩ :=
      fun i hi ↦ (symTreeOrder.prefixGraph_adj_iff t.val).mpr ⟨i, hi, rfl⟩
    fin_cases t
    · dsimp only at ht; omega
    · -- t = 1: card = 1, opt ≥ 1
      have hcard : (asymCoverSet ⟨1, by omega⟩).card = 1 := by decide
      have hopt : (1 : ℝ) ≤ optFrac (symTreeOrder.prefixGraph 1) :=
        symTreeOrder.one_le_optFrac_prefixGraph (t := ⟨1, by omega⟩) (by simp)
      rw [hcard]; push_cast; linarith
    · -- t = 2: card = 1, opt ≥ 1
      have hcard : (asymCoverSet ⟨2, by omega⟩).card = 1 := by decide
      have hopt : (1 : ℝ) ≤ optFrac (symTreeOrder.prefixGraph 2) :=
        symTreeOrder.one_le_optFrac_prefixGraph (t := ⟨2, by omega⟩) (by simp)
      rw [hcard]; push_cast; linarith
    · -- t = 3: card = 2, opt ≥ 2 via disjoint edges (0,2), (1,3)
      have hcard : (asymCoverSet ⟨3, by omega⟩).card = 2 := by decide
      have hopt : (2 : ℝ) ≤ optFrac (symTreeOrder.prefixGraph 3) := by
        simpa using optFrac_ge_of_disjoint_edges (t := ⟨3, by omega⟩)
          (es := [(0, 2), (1, 3)])
          (fun p hp ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl
            · exact hadj_of_idx ⟨1, by omega⟩ (by simp)
            · exact hadj_of_idx ⟨2, by omega⟩ (by simp))
          (by decide)
      rw [hcard]; push_cast; linarith
    · -- t = 4: card = 3, opt ≥ 2 via disjoint edges (0,2), (1,3)
      have hcard : (asymCoverSet ⟨4, by omega⟩).card = 3 := by decide
      have hopt : (2 : ℝ) ≤ optFrac (symTreeOrder.prefixGraph 4) := by
        simpa using optFrac_ge_of_disjoint_edges (t := ⟨4, by omega⟩)
          (es := [(0, 2), (1, 3)])
          (fun p hp ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl
            · exact hadj_of_idx ⟨1, by omega⟩ (by simp)
            · exact hadj_of_idx ⟨2, by omega⟩ (by simp))
          (by decide)
      rw [hcard]; push_cast; linarith
    · -- t = 5: card = 3, opt ≥ 2 via disjoint edges (0,2), (1,3)
      have hcard : (asymCoverSet ⟨5, by omega⟩).card = 3 := by decide
      have hopt : (2 : ℝ) ≤ optFrac (symTreeOrder.prefixGraph 5) := by
        simpa using optFrac_ge_of_disjoint_edges (t := ⟨5, by omega⟩)
          (es := [(0, 2), (1, 3)])
          (fun p hp ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl
            · exact hadj_of_idx ⟨1, by omega⟩ (by simp)
            · exact hadj_of_idx ⟨2, by omega⟩ (by simp))
          (by decide)
      rw [hcard]; push_cast; linarith
    · -- t = 6: card = 4, opt ≥ 3 via disjoint edges (0,1), (3,5), (4,6)
      have hcard : (asymCoverSet ⟨6, by omega⟩).card = 4 := by decide
      have hopt : (3 : ℝ) ≤ optFrac (symTreeOrder.prefixGraph 6) := by
        simpa using optFrac_ge_of_disjoint_edges (t := ⟨6, by omega⟩)
          (es := [(0, 1), (3, 5), (4, 6)])
          (fun p hp ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl
            · exact hadj_of_idx ⟨0, by omega⟩ (by simp)
            · exact hadj_of_idx ⟨4, by omega⟩ (by simp)
            · exact hadj_of_idx ⟨5, by omega⟩ (by simp))
          (by decide)
      rw [hcard]; push_cast; linarith
    · -- t = 7: card = 5, opt ≥ 4 via disjoint edges (0,2), (1,3), (4,6), (5,7)
      have hcard : (asymCoverSet ⟨7, by omega⟩).card = 5 := by decide
      have hopt : (4 : ℝ) ≤ optFrac (symTreeOrder.prefixGraph 7) := by
        simpa using optFrac_ge_of_disjoint_edges (t := ⟨7, by omega⟩)
          (es := [(0, 2), (1, 3), (4, 6), (5, 7)])
          (fun p hp ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl
            · exact hadj_of_idx ⟨1, by omega⟩ (by simp)
            · exact hadj_of_idx ⟨2, by omega⟩ (by simp)
            · exact hadj_of_idx ⟨5, by omega⟩ (by simp)
            · exact hadj_of_idx ⟨6, by omega⟩ (by simp))
          (by decide)
      rw [hcard]; push_cast; linarith
    · -- t = 8: card = 5, opt ≥ 4
      have hcard : (asymCoverSet ⟨8, by omega⟩).card = 5 := by decide
      have hopt : (4 : ℝ) ≤ optFrac (symTreeOrder.prefixGraph 8) := by
        simpa using optFrac_ge_of_disjoint_edges (t := ⟨8, by omega⟩)
          (es := [(0, 2), (1, 3), (4, 6), (5, 7)])
          (fun p hp ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl
            · exact hadj_of_idx ⟨1, by omega⟩ (by simp)
            · exact hadj_of_idx ⟨2, by omega⟩ (by simp)
            · exact hadj_of_idx ⟨5, by omega⟩ (by simp)
            · exact hadj_of_idx ⟨6, by omega⟩ (by simp))
          (by decide)
      rw [hcard]; push_cast; linarith
    · -- t = 9: card = 6, opt ≥ 4
      have hcard : (asymCoverSet ⟨9, by omega⟩).card = 6 := by decide
      have hopt : (4 : ℝ) ≤ optFrac (symTreeOrder.prefixGraph 9) := by
        simpa using optFrac_ge_of_disjoint_edges (t := ⟨9, by omega⟩)
          (es := [(0, 2), (1, 3), (4, 6), (5, 7)])
          (fun p hp ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl
            · exact hadj_of_idx ⟨1, by omega⟩ (by simp)
            · exact hadj_of_idx ⟨2, by omega⟩ (by simp)
            · exact hadj_of_idx ⟨5, by omega⟩ (by simp)
            · exact hadj_of_idx ⟨6, by omega⟩ (by simp))
          (by decide)
      rw [hcard]; push_cast; linarith
    · -- t = 10: card = 6, opt ≥ 4
      have hcard : (asymCoverSet ⟨10, by omega⟩).card = 6 := by decide
      have hopt : (4 : ℝ) ≤ optFrac (symTreeOrder.prefixGraph 10) := by
        simpa using optFrac_ge_of_disjoint_edges (t := ⟨10, by omega⟩)
          (es := [(0, 2), (1, 3), (4, 6), (5, 7)])
          (fun p hp ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl
            · exact hadj_of_idx ⟨1, by omega⟩ (by simp)
            · exact hadj_of_idx ⟨2, by omega⟩ (by simp)
            · exact hadj_of_idx ⟨5, by omega⟩ (by simp)
            · exact hadj_of_idx ⟨6, by omega⟩ (by simp))
          (by decide)
      rw [hcard]; push_cast; linarith

end SymTreeInstance

end Papers.arxiv_2608_24630
