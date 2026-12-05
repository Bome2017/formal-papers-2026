module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wankai He, Chengjie Yu, "Faber-Krahn
   inequalities for first Dirichlet eigenvalues of combinatorial $p$-Laplacian on graphs with
   boundary", arXiv:2603.20814, https://arxiv.org/abs/2603.20814. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import PaperLib.Combinatorics.SimpleGraph.TricyclicBase.Defs
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import TauCeti.Combinatorics.SimpleGraph.PathGraph

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fin.Basic

/-!
# Tadpole Graphs and Structural Graph Lemmas

This module defines the tadpole graph `tadpoleGraph n i` (`T_{n,i}`) on `Fin n` matching
`t_1 ~ t_2 ~ ... ~ t_i ~ ... ~ t_n` and `t_1 ~ t_i`, connects it by explicit graph isomorphism to
`SimpleGraph.attachTadpole`, proves degree, connectedness, pendant-vertex, head-flip symmetry, and
edge-sum formulas for `tadpoleGraph` and `SimpleGraph.pathGraph`, and establishes the structural
graph lemmas used in the Faber-Krahn proofs for combinatorial `p`-Laplacians (`arXiv:2603.20814`).
-/

public section

namespace Papers.arxiv_2603_20814

open SimpleGraph

/-! ### 1. Path Graph Edge-Sum, Degree, and Pendant API -/

section PathGraphAPI

private theorem pathGraph_edgeFinset_eq (n : ℕ) :
    (pathGraph n).edgeFinset =
      Finset.univ.image (fun k : Fin (n - 1) ↦
        s((⟨k.1, by omega⟩ : Fin n), ⟨k.1 + 1, by omega⟩)) := by
  ext e
  induction e using Sym2.ind with
  | h u v =>
    simp only [mem_edgeFinset, mem_edgeSet, pathGraph_adj, Finset.mem_image, Finset.mem_univ,
      true_and, Sym2.eq_iff, Fin.ext_iff]
    constructor
    · rintro (h | h)
      · exact ⟨⟨u.1, by omega⟩, Or.inl ⟨rfl, h⟩⟩
      · exact ⟨⟨v.1, by omega⟩, Or.inr ⟨rfl, h⟩⟩
    · rintro ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)

private theorem pathGraph_edge_inj (n : ℕ) :
    Function.Injective (fun k : Fin (n - 1) ↦
      s((⟨k.1, by omega⟩ : Fin n), ⟨k.1 + 1, by omega⟩)) := by
  intro a b h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact Fin.ext (Fin.mk.inj h1)
  · have ha := Fin.mk.inj h1
    have hb := Fin.mk.inj h2
    omega

/-- Edge-sum formula for `SimpleGraph.pathGraph n`. -/
theorem sum_edgeFinset_pathGraph {n : ℕ} {M : Type*} [AddCommMonoid M]
    (g : Fin n → Fin n → M) (hsym : ∀ x y, g x y = g y x) :
    ∑ e ∈ (pathGraph n).edgeFinset, Sym2.lift ⟨g, hsym⟩ e =
      ∑ k : Fin (n - 1), g ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ := by
  rw [pathGraph_edgeFinset_eq, Finset.sum_image (fun a _ b _ h ↦ pathGraph_edge_inj n h)]
  refine Finset.sum_congr rfl fun k _ ↦ rfl

/-- The path graph on `n ≥ 1` vertices has `n - 1` edges. -/
theorem card_edgeFinset_pathGraph {n : ℕ} (_hn : 1 ≤ n) :
    (pathGraph n).edgeFinset.card = n - 1 := by
  rw [pathGraph_edgeFinset_eq, Finset.card_image_of_injective _ (pathGraph_edge_inj n),
    Finset.card_univ, Fintype.card_fin]

/-- Exact degree formula for every vertex of `SimpleGraph.pathGraph n`. -/
theorem degree_pathGraph {n : ℕ} (hn : 2 ≤ n) (v : Fin n) :
    (pathGraph n).degree v = if v.1 = 0 ∨ v.1 = n - 1 then 1 else 2 := by
  classical
  rw [← card_neighborFinset_eq_degree]
  by_cases h0 : v.1 = 0
  · have hv1 : v.1 ≠ n - 1 := by omega
    rw [ite_eq_left (Or.inl h0)]
    have hset : (pathGraph n).neighborFinset v = {⟨1, by omega⟩} := by
      ext w
      simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hset, Finset.card_singleton]
  · by_cases hlast : v.1 = n - 1
    · rw [ite_eq_left (Or.inr hlast)]
      have hset : (pathGraph n).neighborFinset v = {⟨n - 2, by omega⟩} := by
        ext w
        simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hset, Finset.card_singleton]
    · rw [ite_eq_right (fun h ↦ by rcases h with h | h <;> omega)]
      have hne : (⟨v.1 - 1, by omega⟩ : Fin n) ≠ ⟨v.1 + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      have hset : (pathGraph n).neighborFinset v =
          {⟨v.1 - 1, by omega⟩, ⟨v.1 + 1, by omega⟩} := by
        ext w
        simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_insert, Finset.mem_singleton,
          Fin.ext_iff]
        omega
      rw [hset, Finset.card_pair hne]

/-- For `2 ≤ n`, the pendant vertices of `SimpleGraph.pathGraph n` are precisely `0` and
`n - 1`. -/
theorem isPendant_pathGraph_iff {n : ℕ} (hn : 2 ≤ n) (v : Fin n) :
    (pathGraph n).IsPendant v ↔ v.1 = 0 ∨ v.1 = n - 1 := by
  rw [isPendant_iff, degree_pathGraph hn v]
  split_ifs with h <;> simp [h]

end PathGraphAPI

/-! ### 2. Tadpole Graph `tadpoleGraph n i` and Its API -/

section TadpoleGraphAPI

/-- The tadpole graph `T_{n,i}` on `Fin n` (`3 ≤ i < n`), consisting of the path
`0 ~ 1 ~ ... ~ n - 1` together with the cycle-closing edge `0 ~ i - 1`. Here `0` corresponds to
`t_1`, `i - 1` to the neck vertex `t_i`, and `n - 1` to the end vertex `t_n`. -/
@[expose]
def tadpoleGraph (n i : ℕ) : SimpleGraph (Fin n) where
  Adj u v := (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1) ∨
    (3 ≤ i ∧ i < n ∧ ((u.1 = 0 ∧ v.1 = i - 1) ∨ (v.1 = 0 ∧ u.1 = i - 1)))
  symm := ⟨by
    intro u v h
    rcases h with (h | h) | ⟨hi3, hin, h | h⟩
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr ⟨hi3, hin, Or.inr h⟩
    · exact Or.inr ⟨hi3, hin, Or.inl h⟩⟩
  loopless := ⟨by
    intro u h
    rcases h with (h | h) | ⟨hi3, hin, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> omega⟩

theorem tadpoleGraph_def (n i : ℕ) :
    (tadpoleGraph n i).Adj = fun u v ↦ (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1) ∨
      (3 ≤ i ∧ i < n ∧ ((u.1 = 0 ∧ v.1 = i - 1) ∨ (v.1 = 0 ∧ u.1 = i - 1))) := rfl

@[simp, grind =]
theorem tadpoleGraph_adj (n i : ℕ) (u v : Fin n) :
    (tadpoleGraph n i).Adj u v ↔ (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1) ∨
      (3 ≤ i ∧ i < n ∧ ((u.1 = 0 ∧ v.1 = i - 1) ∨ (v.1 = 0 ∧ u.1 = i - 1))) := Iff.rfl

/-- Decidable adjacency on `tadpoleGraph n i`. -/
instance instDecidableRelTadpoleGraph (n i : ℕ) : DecidableRel (tadpoleGraph n i).Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u.1 + 1 = v.1 ∨ v.1 + 1 = u.1) ∨
    (3 ≤ i ∧ i < n ∧ ((u.1 = 0 ∧ v.1 = i - 1) ∨ (v.1 = 0 ∧ u.1 = i - 1)))))

/-- `pathGraph n` is a spanning subgraph of `tadpoleGraph n i`. -/
theorem pathGraph_le_tadpoleGraph (n i : ℕ) : pathGraph n ≤ tadpoleGraph n i :=
  fun _ _ h ↦ Or.inl (pathGraph_adj.mp h)

/-- Canonical graph isomorphism between `tadpoleGraph n i` (`3 ≤ i < n`) and
`(⊥ : SimpleGraph (Fin 1)).attachTadpole 0 (n - i) i`. -/
def tadpoleGraphIsoAttachTadpole {n i : ℕ} (hi3 : 3 ≤ i) (hin : i < n) :
    tadpoleGraph n i ≃g (⊥ : SimpleGraph (Fin 1)).attachTadpole 0 (n - i) i := by
  let toFun : Fin n → Fin 1 ⊕ Fin (n - i + i - 1) := fun v ↦
    if _ : v.1 = n - 1 then Sum.inl 0
    else Sum.inr ⟨n - 2 - v.1, by omega⟩
  let invFun : Fin 1 ⊕ Fin (n - i + i - 1) → Fin n
    | Sum.inl _ => ⟨n - 1, by omega⟩
    | Sum.inr k => ⟨n - 2 - k.1, by omega⟩
  have hleft : Function.LeftInverse invFun toFun := by
    intro v
    dsimp only [toFun]
    split_ifs with h
    · exact Fin.ext h.symm
    · exact Fin.ext (by dsimp only [invFun]; omega)
  have hright : Function.RightInverse invFun toFun := by
    rintro (a | k)
    · fin_cases a; simp [invFun, toFun]
    · have hk : k.1 < n - i + i - 1 := k.2
      simp only [invFun, toFun]
      rw [dite_eq_right (by omega)]
      exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))
  refine { toEquiv := ⟨toFun, invFun, hleft, hright⟩, map_rel_iff' := ?_ }
  intro u v
  dsimp only [Equiv.coe_fn_mk, toFun]
  by_cases hu : u.1 = n - 1 <;> by_cases hv : v.1 = n - 1
  · rw [dite_eq_left hu, dite_eq_left hv, attachTadpole_adj_inl_inl, tadpoleGraph_adj]
    simp [hu, hv]; omega
  · rw [dite_eq_left hu, dite_eq_right hv, attachTadpole_adj_inl_inr, tadpoleGraph_adj]
    simp only [true_and]
    constructor
    · rintro (h | ⟨h0, _⟩)
      · exact Or.inl (Or.inr (by omega))
      · omega
    · rintro ((h | h) | ⟨_, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩) <;> omega
  · rw [dite_eq_right hu, dite_eq_left hv, attachTadpole_adj_inr_inl, tadpoleGraph_adj]
    simp only [true_and]
    constructor
    · rintro (h | ⟨h0, _⟩)
      · exact Or.inl (Or.inl (by omega))
      · omega
    · rintro ((h | h) | ⟨_, _, ⟨_, h2⟩ | ⟨_, h2⟩⟩) <;> omega
  · rw [dite_eq_right hu, dite_eq_right hv, attachTadpole_adj_inr_inr, tadpoleGraph_adj]
    have hL : 0 < n - i := by omega
    have hc : 2 ≤ i := by omega
    simp only [hL, hc, true_and]
    omega

@[simp]
theorem tadpoleGraphIsoAttachTadpole_apply_last {n i : ℕ} (hi3 : 3 ≤ i) (hin : i < n)
    (v : Fin n) (hv : v.1 = n - 1) :
    tadpoleGraphIsoAttachTadpole hi3 hin v = Sum.inl 0 := by
  change (if _ : v.1 = n - 1 then _ else _) = _
  rw [dite_eq_left hv]

@[simp]
theorem tadpoleGraphIsoAttachTadpole_apply_ne_last {n i : ℕ} (hi3 : 3 ≤ i) (hin : i < n)
    (v : Fin n) (hv : v.1 ≠ n - 1) :
    tadpoleGraphIsoAttachTadpole hi3 hin v = Sum.inr ⟨n - 2 - v.1, by omega⟩ := by
  change (if _ : v.1 = n - 1 then _ else _) = _
  rw [dite_eq_right hv]

/-- For `3 ≤ i < n`, `tadpoleGraph n i` is connected. -/
theorem tadpoleGraph_connected {n i : ℕ} (hi3 : 3 ≤ i) (hin : i < n) :
    (tadpoleGraph n i).Connected := by
  rw [(tadpoleGraphIsoAttachTadpole hi3 hin).connected_iff,
    connected_attachTadpole_iff _ _ _ _ hi3]
  exact ⟨fun u v ↦ by fin_cases u; fin_cases v; exact Reachable.refl _⟩

/-- For `3 ≤ i < n`, `tadpoleGraph n i` has exactly `n` edges. -/
theorem card_edgeFinset_tadpoleGraph {n i : ℕ} (hi3 : 3 ≤ i) (hin : i < n) :
    (tadpoleGraph n i).edgeFinset.card = n := by
  classical
  rw [(tadpoleGraphIsoAttachTadpole hi3 hin).card_edgeFinset_eq,
    card_edgeFinset_attachTadpole _ 0 (n - i) i hi3]
  have hbot : ∀ (inst : Fintype (⊥ : SimpleGraph (Fin 1)).edgeSet),
      @Finset.card _ (@SimpleGraph.edgeFinset (Fin 1) ⊥ inst) = 0 := fun inst ↦
    Finset.card_eq_zero.mpr (by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.ind with | h a b => simp at he)
  rw [hbot]; omega

/-- Exact degree formula for every vertex of `tadpoleGraph n i` (`3 ≤ i < n`): `1` at `n - 1`,
`3` at `i - 1`, and `2` elsewhere. -/
theorem degree_tadpoleGraph {n i : ℕ} (hi3 : 3 ≤ i) (hin : i < n) (v : Fin n) :
    (tadpoleGraph n i).degree v =
      if v.1 = n - 1 then 1 else if v.1 = i - 1 then 3 else 2 := by
  classical
  rw [← (tadpoleGraphIsoAttachTadpole hi3 hin).degree_eq v]
  by_cases hv : v.1 = n - 1
  · rw [tadpoleGraphIsoAttachTadpole_apply_last hi3 hin v hv,
      degree_attachTadpole_inl_self _ 0 (n - i) i hi3]
    simp [hv]
    omega
  · rw [tadpoleGraphIsoAttachTadpole_apply_ne_last hi3 hin v hv,
      degree_attachTadpole_inr _ 0 (n - i) i hi3, ite_eq_right hv]
    by_cases hic : v.1 = i - 1
    · rw [ite_eq_left hic, ite_eq_left ⟨by omega, by dsimp only; omega⟩]
    · rw [ite_eq_right hic, ite_eq_right (fun h ↦ hic (by dsimp only at h; omega))]

/-- For `3 ≤ i < n`, the unique pendant vertex of `tadpoleGraph n i` is `n - 1`. -/
theorem isPendant_tadpoleGraph_iff {n i : ℕ} (hi3 : 3 ≤ i) (hin : i < n) (v : Fin n) :
    (tadpoleGraph n i).IsPendant v ↔ v.1 = n - 1 := by
  rw [isPendant_iff, degree_tadpoleGraph hi3 hin v]
  split_ifs with h1 h2 <;> simp [h1]

/-- Head-flip automorphism of `tadpoleGraph n 4` (`4 < n`) swapping vertices `0` and `2` (i.e.,
`t_1` and `t_3`) while fixing `1` and all vertices `k ≥ 3`. -/
@[expose]
def tadpoleHeadFlip (n : ℕ) (hn : 4 < n) : tadpoleGraph n 4 ≃g tadpoleGraph n 4 :=
  let toFun : Fin n → Fin n := fun v ↦
    if v.1 = 0 then ⟨2, by omega⟩ else if v.1 = 2 then ⟨0, by omega⟩ else v
  { toFun := toFun
    invFun := toFun
    left_inv := fun v ↦ by
      dsimp only [toFun]
      by_cases h0 : v.1 = 0 <;> by_cases h2 : v.1 = 2 <;>
        simp [h0, h2, Fin.ext_iff]
    right_inv := fun v ↦ by
      dsimp only [toFun]
      by_cases h0 : v.1 = 0 <;> by_cases h2 : v.1 = 2 <;>
        simp [h0, h2, Fin.ext_iff]
    map_rel_iff' := by
      intro u v
      dsimp only [toFun]
      simp only [tadpoleGraph_adj]
      by_cases hu0 : u.1 = 0 <;> by_cases hu2 : u.1 = 2 <;>
        by_cases hv0 : v.1 = 0 <;> by_cases hv2 : v.1 = 2 <;>
        simp [hu0, hu2, hv0, hv2] <;> omega }

theorem tadpoleHeadFlip_apply (n : ℕ) (hn : 4 < n) (v : Fin n) :
    tadpoleHeadFlip n hn v =
      if v.1 = 0 then ⟨2, by omega⟩ else if v.1 = 2 then ⟨0, by omega⟩ else v := rfl

@[simp]
theorem tadpoleHeadFlip_zero (n : ℕ) (hn : 4 < n) :
    tadpoleHeadFlip n hn ⟨0, by omega⟩ = ⟨2, by omega⟩ := by
  rw [tadpoleHeadFlip_apply]; simp

@[simp]
theorem tadpoleHeadFlip_two (n : ℕ) (hn : 4 < n) :
    tadpoleHeadFlip n hn ⟨2, by omega⟩ = ⟨0, by omega⟩ := by
  rw [tadpoleHeadFlip_apply]; simp

@[simp]
theorem tadpoleHeadFlip_eq_self (n : ℕ) (hn : 4 < n) {v : Fin n} (h0 : v.1 ≠ 0) (h2 : v.1 ≠ 2) :
    tadpoleHeadFlip n hn v = v := by
  rw [tadpoleHeadFlip_apply, ite_eq_right h0, ite_eq_right h2]

/-- Edge-sum formula for `tadpoleGraph n i` (`3 ≤ i < n`). -/
theorem sum_edgeFinset_tadpoleGraph {n i : ℕ} (hi3 : 3 ≤ i) (hin : i < n)
    {M : Type*} [AddCommMonoid M] (g : Fin n → Fin n → M) (hsym : ∀ x y, g x y = g y x) :
    ∑ e ∈ (tadpoleGraph n i).edgeFinset, Sym2.lift ⟨g, hsym⟩ e =
      (∑ k : Fin (n - 1), g ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩) +
        g ⟨0, by omega⟩ ⟨i - 1, by omega⟩ := by
  let e0 : Sym2 (Fin n) := s((⟨0, by omega⟩ : Fin n), ⟨i - 1, by omega⟩)
  have he0_mem : e0 ∈ (tadpoleGraph n i).edgeFinset := by
    rw [mem_edgeFinset, mem_edgeSet, tadpoleGraph_adj]
    exact Or.inr ⟨hi3, hin, Or.inl ⟨rfl, rfl⟩⟩
  have hnot_path : e0 ∉ (pathGraph n).edgeFinset := by
    rw [mem_edgeFinset, mem_edgeSet, pathGraph_adj]
    rintro (h | h) <;> dsimp only at h <;> omega
  have hset : (tadpoleGraph n i).edgeFinset = insert e0 (pathGraph n).edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | h u v =>
      simp only [mem_edgeFinset, mem_edgeSet, tadpoleGraph_adj, Finset.mem_insert,
        pathGraph_adj, Sym2.eq_iff, e0, Fin.ext_iff]
      constructor
      · rintro (h | ⟨_, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
        · exact Or.inr h
        · exact Or.inl (Or.inl ⟨h1, h2⟩)
        · exact Or.inl (Or.inr ⟨h2, h1⟩)
      · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | h)
        · exact Or.inr ⟨hi3, hin, Or.inl ⟨h1, h2⟩⟩
        · exact Or.inr ⟨hi3, hin, Or.inr ⟨h2, h1⟩⟩
        · exact Or.inl h
  rw [hset, Finset.sum_insert hnot_path, add_comm]
  congr 1
  exact sum_edgeFinset_pathGraph g hsym

end TadpoleGraphAPI

end Papers.arxiv_2603_20814
