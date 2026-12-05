module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elie Feinsilber, "Regular Graphs Without
   Isomorphic Bisections", arXiv:2610.35274, https://arxiv.org/abs/2610.35274. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.ZMod.Basic

import Mathlib.Data.Finset.Card

/-!
# Two-Layer Graph of Girth at Least 5 and Subdivided Variant

This module constructs the two-layer `5`-regular graph `twoLayerGraph m` (`B_m` in Lemma
`lem:girth5`) on `ZMod m × Fin 2` and its subdivided variant `twoLayerSubdiv m` (`H` in the `d = 5`
case of Theorem `thm:main`) from Elie Feinsilber's *Regular Graphs Without Isomorphic Bisections*
(`arXiv:2610.35274`).

## Main declarations

* `Papers.«arxiv-2610.35274».twoLayerGraph`: the graph `B_m` on `ZMod m × Fin 2` with layer-`0`
  step `±1`, layer-`1` step `±20`, and cross-layer shifts `t ∈ {0, 5, 12}`.
* `Papers.«arxiv-2610.35274».card_twoLayerVertex`, `twoLayerGraph_connected`,
  `twoLayerGraph_isRegularOfDegree`, `twoLayerGraph_five_le_length_isCycle`,
  `twoLayerGraph_five_le_egirth`, `twoLayerGraph_not_isAcyclic`, `twoLayerGraph_five_le_girth`:
  Lemma `lem:girth5` for `100 ≤ m`.
* `Papers.«arxiv-2610.35274».twoLayerEdgeOne`, `twoLayerEdgeTwo`, `twoLayerSubdiv`: the two
  special layer-`0` edges `e₁`, `e₂` and the graph `H` obtained by replacing `e₁, e₂` with a
  degree-`4` hub `Sum.inr ()`.
* `Papers.«arxiv-2610.35274».twoLayerGraph_three_le_length_walk_between_edges`,
  `twoLayerSubdiv_connected`, `twoLayerSubdiv_degree_inl`, `twoLayerSubdiv_degree_inr`,
  `twoLayerSubdiv_five_le_length_isCycle`, `twoLayerSubdiv_not_isAcyclic`,
  `twoLayerSubdiv_five_le_girth`, `twoLayerSubdiv_cliqueFree_three`,
  `twoLayerSubdiv_isEmpty_cycleGraph_four`: distance-`2` separation, degrees, connectivity, and
  girth `≥ 5` properties of `H`.

## Source correspondence

Corresponds to `main.tex`:
* Lemma `lem:girth5` (L181–200): `twoLayerGraph`, `card_twoLayerVertex`,
  `twoLayerGraph_connected`, `twoLayerGraph_isRegularOfDegree`,
  `twoLayerGraph_five_le_length_isCycle`, `twoLayerGraph_five_le_egirth`,
  `twoLayerGraph_not_isAcyclic`, `twoLayerGraph_five_le_girth`.
* Subdivision `H` in `thm:main` (L229–238): `twoLayerEdgeOne`, `twoLayerEdgeTwo`, `twoLayerSubdiv`,
  `twoLayerGraph_three_le_length_walk_between_edges`, `twoLayerSubdiv_connected`,
  `twoLayerSubdiv_degree_inl`, `twoLayerSubdiv_degree_inr`,
  `twoLayerSubdiv_five_le_length_isCycle`, `twoLayerSubdiv_not_isAcyclic`,
  `twoLayerSubdiv_five_le_girth`, `twoLayerSubdiv_cliqueFree_three`,
  `twoLayerSubdiv_isEmpty_cycleGraph_four`.
-/

public section

namespace Papers.arxiv_2610_35274

open SimpleGraph

section Helpers

private lemma fin_two_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  omega

private lemma intCast_zmod_ne_zero_of_abs_lt {m : ℕ} {k : ℤ}
    (hk0 : k ≠ 0) (hkm : k.natAbs < m) : (k : ZMod m) ≠ 0 := by
  intro h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  have hle : m ≤ k.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hk0) (Int.natCast_dvd.mp h)
  omega

private lemma intCast_zmod_eq_zero_iff_zero {m : ℕ} {k : ℤ} (hkm : k.natAbs < m) :
    (k : ZMod m) = 0 ↔ k = 0 :=
  ⟨fun h ↦ by_contra fun hk0 ↦ intCast_zmod_ne_zero_of_abs_lt hk0 hkm h,
    fun h ↦ by simp [h]⟩

private lemma add_intCast_ne_add_intCast {m : ℕ} (x : ZMod m) {a b : ℤ}
    (hab : a ≠ b) (habs : (a - b).natAbs < m) :
    x + (a : ZMod m) ≠ x + (b : ZMod m) := by
  intro h
  have h0 : ((a - b : ℤ) : ZMod m) = 0 := by
    calc
      ((a - b : ℤ) : ZMod m) = (x + (a : ZMod m)) - (x + (b : ZMod m)) := by
        push_cast
        rw [add_sub_add_left_eq_sub]
      _ = 0 := sub_eq_zero.mpr h
  exact intCast_zmod_ne_zero_of_abs_lt (sub_ne_zero.mpr hab) habs h0

private lemma natCast_zmod_injOn {m a b : ℕ} (ha : a < m) (hb : b < m)
    (h : (a : ZMod m) = (b : ZMod m)) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
  exact h

private lemma natCast_zmod_pair_ne {m a b : ℕ} (ha : a < m) (hb : b < m) (hab : a ≠ b) :
    ((a : ZMod m), (0 : Fin 2)) ≠ ((b : ZMod m), 0) :=
  fun h ↦ hab (natCast_zmod_injOn ha hb (congrArg Prod.fst h))

end Helpers

section TwoLayerGraph

/-- The two-layer graph `B_m` on `ZMod m × Fin 2` with intra-layer steps `±1` on layer `0`, `±20`
on layer `1`, and cross-layer shifts `t ∈ {0, 5, 12}`. -/
@[expose]
def twoLayerGraph (m : ℕ) : SimpleGraph (ZMod m × Fin 2) :=
  SimpleGraph.fromRel fun u v ↦
    (u.2 = 0 ∧ v.2 = 0 ∧ v.1 = u.1 + 1) ∨
    (u.2 = 1 ∧ v.2 = 1 ∧ v.1 = u.1 + 20) ∨
    (u.2 = 0 ∧ v.2 = 1 ∧ (v.1 = u.1 ∨ v.1 = u.1 + 5 ∨ v.1 = u.1 + 12))

/-- Definitional expansion of `twoLayerGraph`. -/
theorem twoLayerGraph_def (m : ℕ) :
    twoLayerGraph m = SimpleGraph.fromRel fun u v ↦
      (u.2 = 0 ∧ v.2 = 0 ∧ v.1 = u.1 + 1) ∨
      (u.2 = 1 ∧ v.2 = 1 ∧ v.1 = u.1 + 20) ∨
      (u.2 = 0 ∧ v.2 = 1 ∧ (v.1 = u.1 ∨ v.1 = u.1 + 5 ∨ v.1 = u.1 + 12)) :=
  rfl

instance instDecidableRelAdjTwoLayerGraph (m : ℕ) : DecidableRel (twoLayerGraph m).Adj :=
  inferInstanceAs <| DecidableRel (SimpleGraph.fromRel _).Adj

/-- Adjacency characterization for `twoLayerGraph m`. -/
@[simp]
theorem twoLayerGraph_adj_iff (m : ℕ) (u v : ZMod m × Fin 2) :
    (twoLayerGraph m).Adj u v ↔
      u ≠ v ∧
        ((u.2 = 0 ∧ v.2 = 0 ∧ (v.1 = u.1 + 1 ∨ u.1 = v.1 + 1)) ∨
         (u.2 = 1 ∧ v.2 = 1 ∧ (v.1 = u.1 + 20 ∨ u.1 = v.1 + 20)) ∨
         (u.2 = 0 ∧ v.2 = 1 ∧ (v.1 = u.1 ∨ v.1 = u.1 + 5 ∨ v.1 = u.1 + 12)) ∨
         (u.2 = 1 ∧ v.2 = 0 ∧ (u.1 = v.1 ∨ u.1 = v.1 + 5 ∨ u.1 = v.1 + 12))) := by
  simp only [twoLayerGraph_def, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, h⟩
    refine ⟨hne, ?_⟩
    rcases h with (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) |
      (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inl ⟨h1, h2, Or.inl h3⟩
    · exact Or.inr (Or.inl ⟨h1, h2, Or.inl h3⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))
    · exact Or.inl ⟨h2, h1, Or.inr h3⟩
    · exact Or.inr (Or.inl ⟨h2, h1, Or.inr h3⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨h2, h1, h3⟩))
  · rintro ⟨hne, h⟩
    refine ⟨hne, ?_⟩
    rcases h with ⟨h1, h2, h3 | h3⟩ | ⟨h1, h2, h3 | h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl (Or.inl ⟨h1, h2, h3⟩)
    · exact Or.inr (Or.inl ⟨h2, h1, h3⟩)
    · exact Or.inl (Or.inr (Or.inl ⟨h1, h2, h3⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h1, h3⟩))
    · exact Or.inl (Or.inr (Or.inr ⟨h1, h2, h3⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h2, h1, h3⟩))

private lemma twoLayerGraph_adj_zero_zero {m : ℕ} (hm : 100 ≤ m) (x y : ZMod m) :
    (twoLayerGraph m).Adj (x, 0) (y, 0) ↔ y = x + 1 ∨ y = x - 1 := by
  rw [twoLayerGraph_adj_iff]
  dsimp only
  constructor
  · rintro ⟨_, ⟨_, _, h | h⟩ | ⟨h0, _⟩ | ⟨_, h0, _⟩ | ⟨h0, _⟩⟩
    · exact Or.inl h
    · exact Or.inr (eq_sub_iff_add_eq.mpr h.symm)
    all_goals exact absurd h0 (by decide)
  · rintro (rfl | rfl)
    · refine ⟨fun h ↦ add_intCast_ne_add_intCast x (a := 0) (b := 1)
          (by decide) (by omega) (by simpa using congrArg Prod.fst h),
        Or.inl ⟨rfl, rfl, Or.inl rfl⟩⟩
    · refine ⟨fun h ↦ add_intCast_ne_add_intCast x (a := 0) (b := -1)
          (by decide) (by omega) (by simpa [sub_eq_add_neg] using congrArg Prod.fst h),
        Or.inl ⟨rfl, rfl, Or.inr (sub_add_cancel x 1).symm⟩⟩

private lemma twoLayerGraph_adj_one_one {m : ℕ} (hm : 100 ≤ m) (x y : ZMod m) :
    (twoLayerGraph m).Adj (x, 1) (y, 1) ↔ y = x + 20 ∨ y = x - 20 := by
  rw [twoLayerGraph_adj_iff]
  dsimp only
  constructor
  · rintro ⟨_, ⟨h0, _⟩ | ⟨_, _, h | h⟩ | ⟨h0, _⟩ | ⟨_, h0, _⟩⟩
    · exact absurd h0 (by decide)
    · exact Or.inl h
    · exact Or.inr (eq_sub_iff_add_eq.mpr h.symm)
    all_goals exact absurd h0 (by decide)
  · rintro (rfl | rfl)
    · refine ⟨fun h ↦ add_intCast_ne_add_intCast x (a := 0) (b := 20)
          (by decide) (by omega) (by simpa using congrArg Prod.fst h),
        Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl⟩)⟩
    · refine ⟨fun h ↦ add_intCast_ne_add_intCast x (a := 0) (b := -20)
          (by decide) (by omega) (by simpa [sub_eq_add_neg] using congrArg Prod.fst h),
        Or.inr (Or.inl ⟨rfl, rfl, Or.inr (sub_add_cancel x 20).symm⟩)⟩

private lemma twoLayerGraph_adj_zero_one {m : ℕ} (x y : ZMod m) :
    (twoLayerGraph m).Adj (x, 0) (y, 1) ↔ y = x ∨ y = x + 5 ∨ y = x + 12 := by
  rw [twoLayerGraph_adj_iff]
  dsimp only
  constructor
  · rintro ⟨_, ⟨_, h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, h⟩ | ⟨h0, _⟩⟩
    · exact absurd h0 (by decide)
    · exact absurd h0 (by decide)
    · exact h
    · exact absurd h0 (by decide)
  · intro h
    exact ⟨by simp, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, h⟩))⟩

private lemma twoLayerGraph_adj_one_zero {m : ℕ} (x y : ZMod m) :
    (twoLayerGraph m).Adj (x, 1) (y, 0) ↔ y = x ∨ y = x - 5 ∨ y = x - 12 := by
  rw [twoLayerGraph_adj_iff]
  dsimp only
  constructor
  · rintro ⟨_, ⟨h0, _⟩ | ⟨_, h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, h | h | h⟩⟩
    · exact absurd h0 (by decide)
    · exact absurd h0 (by decide)
    · exact absurd h0 (by decide)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl (eq_sub_iff_add_eq.mpr h.symm))
    · exact Or.inr (Or.inr (eq_sub_iff_add_eq.mpr h.symm))
  · rintro (rfl | rfl | rfl)
    · exact ⟨by simp, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, Or.inl rfl⟩))⟩
    · exact ⟨by simp,
        Or.inr (Or.inr (Or.inr ⟨rfl, rfl, Or.inr (Or.inl (sub_add_cancel x 5).symm)⟩))⟩
    · exact ⟨by simp,
        Or.inr (Or.inr (Or.inr ⟨rfl, rfl, Or.inr (Or.inr (sub_add_cancel x 12).symm)⟩))⟩

private lemma mem_candidateNeighbors_of_adj {m : ℕ} {u v : ZMod m × Fin 2}
    (hadj : (twoLayerGraph m).Adj u v) :
    v ∈ (if u.2 = 0 then
        {(u.1 + 1, 0), (u.1 - 1, 0), (u.1, 1), (u.1 + 5, 1), (u.1 + 12, 1)}
      else
        {(u.1 + 20, 1), (u.1 - 20, 1), (u.1, 0), (u.1 - 5, 0), (u.1 - 12, 0)} :
      Finset (ZMod m × Fin 2)) := by
  rw [twoLayerGraph_adj_iff] at hadj
  rcases u with ⟨x, i⟩
  rcases v with ⟨y, j⟩
  dsimp only at hadj ⊢
  rcases hadj.2 with ⟨rfl, rfl, rfl | rfl⟩ | ⟨rfl, rfl, rfl | rfl⟩ |
    ⟨rfl, rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl, rfl | rfl | rfl⟩ <;> simp

instance instFintypeNeighborSetTwoLayerGraph (m : ℕ) (v : ZMod m × Fin 2) :
    Fintype ((twoLayerGraph m).neighborSet v) :=
  Fintype.ofFinset
    (((if v.2 = 0 then
        {(v.1 + 1, 0), (v.1 - 1, 0), (v.1, 1), (v.1 + 5, 1), (v.1 + 12, 1)}
      else
        {(v.1 + 20, 1), (v.1 - 20, 1), (v.1, 0), (v.1 - 5, 0), (v.1 - 12, 0)} :
        Finset (ZMod m × Fin 2))).filter fun w ↦ (twoLayerGraph m).Adj v w)
    (fun _ ↦ by
      simp only [Finset.mem_filter, mem_neighborSet, and_iff_right_iff_imp]
      exact mem_candidateNeighbors_of_adj)

/-- For nonzero `m`, `twoLayerGraph m` has order `2 * m`. -/
theorem card_twoLayerVertex (m : ℕ) [NeZero m] : Fintype.card (ZMod m × Fin 2) = 2 * m := by
  rw [Fintype.card_prod, ZMod.card, Fintype.card_fin, Nat.mul_comm]

/-- For `100 ≤ m`, `twoLayerGraph m` is connected. -/
theorem twoLayerGraph_connected {m : ℕ} (hm : 100 ≤ m) : (twoLayerGraph m).Connected := by
  have : NeZero m := ⟨by omega⟩
  rw [connected_iff_exists_forall_reachable]
  refine ⟨((0 : ZMod m), 0), fun v ↦ ?_⟩
  have hlayer0 : ∀ k : ℕ, (twoLayerGraph m).Reachable ((0 : ZMod m), 0) ((k : ZMod m), 0) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      refine ih.trans (Adj.reachable ?_)
      rw [twoLayerGraph_adj_zero_zero hm]
      exact Or.inl (by push_cast; rfl)
  rcases v with ⟨x, i⟩
  obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective x
  rcases fin_two_eq_zero_or_one i with rfl | rfl
  · exact hlayer0 k
  · refine (hlayer0 k).trans (Adj.reachable ?_)
    rw [twoLayerGraph_adj_zero_one]
    exact Or.inl rfl

/-- For `100 ≤ m`, every vertex of `twoLayerGraph m` has degree `5`. -/
theorem twoLayerGraph_isRegularOfDegree {m : ℕ} (hm : 100 ≤ m) :
    (twoLayerGraph m).IsRegularOfDegree 5 := by
  rintro ⟨x, i⟩
  rcases fin_two_eq_zero_or_one i with rfl | rfl
  · rw [← card_neighborFinset_eq_degree]
    rw [show (twoLayerGraph m).neighborFinset (x, 0) =
        {(x + 1, 0), (x - 1, 0), (x, 1), (x + 5, 1), (x + 12, 1)} from by
      ext ⟨y, j⟩
      rw [mem_neighborFinset]
      rcases fin_two_eq_zero_or_one j with rfl | rfl
      · rw [twoLayerGraph_adj_zero_zero hm]
        simp
      · rw [twoLayerGraph_adj_zero_one]
        simp]
    have h12 : (x + 1, (0 : Fin 2)) ∉
        ({(x - 1, 0), (x, 1), (x + 5, 1), (x + 12, 1)} : Finset (ZMod m × Fin 2)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.reduceEq,
        and_false, or_false, and_true]
      exact fun h ↦ add_intCast_ne_add_intCast x (a := 1) (b := -1) (by decide) (by omega)
        (by simpa [sub_eq_add_neg] using h)
    have h23 : (x - 1, (0 : Fin 2)) ∉
        ({(x, 1), (x + 5, 1), (x + 12, 1)} : Finset (ZMod m × Fin 2)) := by simp
    have h34 : (x, (1 : Fin 2)) ∉
        ({(x + 5, 1), (x + 12, 1)} : Finset (ZMod m × Fin 2)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, and_true]
      rintro (h | h)
      · exact add_intCast_ne_add_intCast x (a := 0) (b := 5) (by decide) (by omega)
          (by simpa using h)
      · exact add_intCast_ne_add_intCast x (a := 0) (b := 12) (by decide) (by omega)
          (by simpa using h)
    have h45 : (x + 5, (1 : Fin 2)) ∉ ({(x + 12, 1)} : Finset (ZMod m × Fin 2)) := by
      simp only [Finset.mem_singleton, Prod.mk.injEq, and_true]
      exact fun h ↦ add_intCast_ne_add_intCast x (a := 5) (b := 12) (by decide) (by omega)
        (by simpa using h)
    rw [Finset.card_insert_of_notMem h12, Finset.card_insert_of_notMem h23,
      Finset.card_insert_of_notMem h34, Finset.card_insert_of_notMem h45, Finset.card_singleton]
  · rw [← card_neighborFinset_eq_degree]
    rw [show (twoLayerGraph m).neighborFinset (x, 1) =
        {(x + 20, 1), (x - 20, 1), (x, 0), (x - 5, 0), (x - 12, 0)} from by
      ext ⟨y, j⟩
      rw [mem_neighborFinset]
      rcases fin_two_eq_zero_or_one j with rfl | rfl
      · rw [twoLayerGraph_adj_one_zero]
        simp
      · rw [twoLayerGraph_adj_one_one hm]
        simp]
    have h12 : (x + 20, (1 : Fin 2)) ∉
        ({(x - 20, 1), (x, 0), (x - 5, 0), (x - 12, 0)} : Finset (ZMod m × Fin 2)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.reduceEq,
        and_false, or_false, and_true]
      exact fun h ↦ add_intCast_ne_add_intCast x (a := 20) (b := -20) (by decide) (by omega)
        (by simpa [sub_eq_add_neg] using h)
    have h23 : (x - 20, (1 : Fin 2)) ∉
        ({(x, 0), (x - 5, 0), (x - 12, 0)} : Finset (ZMod m × Fin 2)) := by simp
    have h34 : (x, (0 : Fin 2)) ∉
        ({(x - 5, 0), (x - 12, 0)} : Finset (ZMod m × Fin 2)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, and_true]
      rintro (h | h)
      · exact add_intCast_ne_add_intCast x (a := 0) (b := -5) (by decide) (by omega)
          (by simpa [sub_eq_add_neg] using h)
      · exact add_intCast_ne_add_intCast x (a := 0) (b := -12) (by decide) (by omega)
          (by simpa [sub_eq_add_neg] using h)
    have h45 : (x - 5, (0 : Fin 2)) ∉ ({(x - 12, 0)} : Finset (ZMod m × Fin 2)) := by
      simp only [Finset.mem_singleton, Prod.mk.injEq, and_true]
      exact fun h ↦ add_intCast_ne_add_intCast x (a := -5) (b := -12) (by decide) (by omega)
        (by simpa [sub_eq_add_neg] using h)
    rw [Finset.card_insert_of_notMem h12, Finset.card_insert_of_notMem h23,
      Finset.card_insert_of_notMem h34, Finset.card_insert_of_notMem h45, Finset.card_singleton]

section GirthFive

private abbrev IsTwoLayerStep (i j : Fin 2) (δ : ℤ) : Prop :=
  Nat.casesOn i.1
    (Nat.casesOn j.1 (δ = 1 ∨ δ = -1) (fun _ ↦ δ = 0 ∨ δ = 5 ∨ δ = 12))
    (fun _ ↦ Nat.casesOn j.1 (δ = 0 ∨ δ = -5 ∨ δ = -12) (fun _ ↦ δ = 20 ∨ δ = -20))

private lemma adj_exists_step {m : ℕ} {u w : ZMod m × Fin 2}
    (h : (twoLayerGraph m).Adj u w) :
    ∃ δ : ℤ, w.1 = u.1 + (δ : ZMod m) ∧ IsTwoLayerStep u.2 w.2 δ := by
  rw [twoLayerGraph_adj_iff] at h
  rcases h.2 with ⟨hi, hj, h1 | h1⟩ | ⟨hi, hj, h20 | h20⟩ | ⟨hi, hj, ht⟩ | ⟨hi, hj, ht⟩
  · exact ⟨1, by simpa using h1, by rw [hi, hj]; exact Or.inl rfl⟩
  · exact ⟨-1, by simpa [sub_eq_add_neg] using eq_sub_iff_add_eq.mpr h1.symm,
      by rw [hi, hj]; exact Or.inr rfl⟩
  · exact ⟨20, by simpa using h20, by rw [hi, hj]; exact Or.inl rfl⟩
  · exact ⟨-20, by simpa [sub_eq_add_neg] using eq_sub_iff_add_eq.mpr h20.symm,
      by rw [hi, hj]; exact Or.inr rfl⟩
  · rcases ht with h0 | h5 | h12
    · exact ⟨0, by simpa using h0, by rw [hi, hj]; exact Or.inl rfl⟩
    · exact ⟨5, by simpa using h5, by rw [hi, hj]; exact Or.inr (Or.inl rfl)⟩
    · exact ⟨12, by simpa using h12, by rw [hi, hj]; exact Or.inr (Or.inr rfl)⟩
  · rcases ht with h0 | h5 | h12
    · exact ⟨0, by simpa using h0.symm, by rw [hi, hj]; exact Or.inl rfl⟩
    · exact ⟨-5, by simpa [sub_eq_add_neg] using eq_sub_iff_add_eq.mpr h5.symm,
        by rw [hi, hj]; exact Or.inr (Or.inl rfl)⟩
    · exact ⟨-12, by simpa [sub_eq_add_neg] using eq_sub_iff_add_eq.mpr h12.symm,
        by rw [hi, hj]; exact Or.inr (Or.inr rfl)⟩

private lemma isTwoLayerStep_natAbs_le {i j : Fin 2} {δ : ℤ} (h : IsTwoLayerStep i j δ) :
    δ.natAbs ≤ 20 := by
  rcases fin_two_eq_zero_or_one i with rfl | rfl <;>
    rcases fin_two_eq_zero_or_one j with rfl | rfl <;>
    dsimp [IsTwoLayerStep] at h <;>
    omega

private lemma cross_diff_ne (t1 t2 d : ℤ)
    (h1 : t1 = 0 ∨ t1 = 5 ∨ t1 = 12) (h2 : t2 = 0 ∨ t2 = 5 ∨ t2 = 12)
    (hd : d = 1 ∨ d = -1 ∨ d = 2 ∨ d = -2 ∨ d = 19 ∨ d = -19 ∨
          d = 20 ∨ d = -20 ∨ d = 21 ∨ d = -21 ∨ d = 40 ∨ d = -40)
    (heq : t1 - t2 + d = 0) : False := by
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> omega

private lemma four_layer_shifts_absurd {t1 t2 t3 t4 : ℤ}
    (h1 : t1 = 0 ∨ t1 = 5 ∨ t1 = 12) (h2 : t2 = 0 ∨ t2 = 5 ∨ t2 = 12)
    (h3 : t3 = 0 ∨ t3 = 5 ∨ t3 = 12) (h4 : t4 = 0 ∨ t4 = 5 ∨ t4 = 12)
    (hne12 : t1 ≠ t2) (hne23 : t2 ≠ t3) (hsum : t1 + t3 = t2 + t4) : False := by
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;>
    rcases h3 with rfl | rfl | rfl <;> rcases h4 with rfl | rfl | rfl <;> omega

private lemma three_step_sum_ne_zero {i0 i1 i2 : Fin 2} {δ1 δ2 δ3 : ℤ}
    (h1 : IsTwoLayerStep i0 i1 δ1) (h2 : IsTwoLayerStep i1 i2 δ2)
    (h3 : IsTwoLayerStep i2 i0 δ3) (hsum : δ1 + δ2 + δ3 = 0) : False := by
  rcases fin_two_eq_zero_or_one i0 with rfl | rfl <;>
    rcases fin_two_eq_zero_or_one i1 with rfl | rfl <;>
    rcases fin_two_eq_zero_or_one i2 with rfl | rfl <;>
    dsimp [IsTwoLayerStep] at h1 h2 h3
  · omega
  · exact cross_diff_ne δ2 (-δ3) δ1 h2 (by omega) (by omega) (by omega)
  · exact cross_diff_ne δ1 (-δ2) δ3 h1 (by omega) (by omega) (by omega)
  · exact cross_diff_ne δ1 (-δ3) δ2 h1 (by omega) (by omega) (by omega)
  · exact cross_diff_ne δ3 (-δ1) δ2 h3 (by omega) (by omega) (by omega)
  · exact cross_diff_ne δ2 (-δ1) δ3 h2 (by omega) (by omega) (by omega)
  · exact cross_diff_ne δ3 (-δ2) δ1 h3 (by omega) (by omega) (by omega)
  · omega

private lemma four_step_sum_ne_zero {i0 i1 i2 i3 : Fin 2} {δ1 δ2 δ3 δ4 : ℤ}
    (h1 : IsTwoLayerStep i0 i1 δ1) (h2 : IsTwoLayerStep i1 i2 δ2)
    (h3 : IsTwoLayerStep i2 i3 δ3) (h4 : IsTwoLayerStep i3 i0 δ4)
    (h02 : i0 = i2 → δ1 + δ2 ≠ 0) (h13 : i1 = i3 → δ2 + δ3 ≠ 0)
    (hsum : δ1 + δ2 + δ3 + δ4 = 0) : False := by
  rcases fin_two_eq_zero_or_one i0 with rfl | rfl <;>
    rcases fin_two_eq_zero_or_one i1 with rfl | rfl <;>
    rcases fin_two_eq_zero_or_one i2 with rfl | rfl <;>
    rcases fin_two_eq_zero_or_one i3 with rfl | rfl <;>
    dsimp [IsTwoLayerStep] at h1 h2 h3 h4
  · have := h02 rfl; have := h13 rfl; omega
  · have := h02 rfl
    exact cross_diff_ne δ3 (-δ4) (δ1 + δ2) h3 (by omega)
      (by rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> omega) (by omega)
  · have := h13 rfl
    exact cross_diff_ne δ2 (-δ3) (δ1 + δ4) h2 (by omega)
      (by rcases h4 with rfl | rfl <;> rcases h1 with rfl | rfl <;> omega) (by omega)
  · exact cross_diff_ne δ2 (-δ4) (δ1 + δ3) h2 (by omega)
      (by rcases h1 with rfl | rfl <;> rcases h3 with rfl | rfl <;> omega) (by omega)
  · have := h02 rfl
    exact cross_diff_ne δ1 (-δ2) (δ3 + δ4) h1 (by omega)
      (by rcases h3 with rfl | rfl <;> rcases h4 with rfl | rfl <;> omega) (by omega)
  · exact four_layer_shifts_absurd h1 (show -δ2 = 0 ∨ -δ2 = 5 ∨ -δ2 = 12 by omega)
      h3 (show -δ4 = 0 ∨ -δ4 = 5 ∨ -δ4 = 12 by omega)
      (by have := h02 rfl; omega) (by have := h13 rfl; omega) (by omega)
  · exact cross_diff_ne δ1 (-δ3) (δ2 + δ4) h1 (by omega)
      (by rcases h2 with rfl | rfl <;> rcases h4 with rfl | rfl <;> omega) (by omega)
  · have := h13 rfl
    exact cross_diff_ne δ1 (-δ4) (δ2 + δ3) h1 (by omega)
      (by rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;> omega) (by omega)
  · have := h13 rfl
    exact cross_diff_ne δ4 (-δ1) (δ2 + δ3) h4 (by omega)
      (by rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;> omega) (by omega)
  · exact cross_diff_ne δ3 (-δ1) (δ2 + δ4) h3 (by omega)
      (by rcases h2 with rfl | rfl <;> rcases h4 with rfl | rfl <;> omega) (by omega)
  · exact four_layer_shifts_absurd (show -δ1 = 0 ∨ -δ1 = 5 ∨ -δ1 = 12 by omega)
      h2 (show -δ3 = 0 ∨ -δ3 = 5 ∨ -δ3 = 12 by omega) h4
      (by have := h02 rfl; omega) (by have := h13 rfl; omega) (by omega)
  · have := h02 rfl
    exact cross_diff_ne δ2 (-δ1) (δ3 + δ4) h2 (by omega)
      (by rcases h3 with rfl | rfl <;> rcases h4 with rfl | rfl <;> omega) (by omega)
  · exact cross_diff_ne δ4 (-δ2) (δ1 + δ3) h4 (by omega)
      (by rcases h1 with rfl | rfl <;> rcases h3 with rfl | rfl <;> omega) (by omega)
  · have := h13 rfl
    exact cross_diff_ne δ3 (-δ2) (δ1 + δ4) h3 (by omega)
      (by rcases h4 with rfl | rfl <;> rcases h1 with rfl | rfl <;> omega) (by omega)
  · have := h02 rfl
    exact cross_diff_ne δ4 (-δ3) (δ1 + δ2) h4 (by omega)
      (by rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> omega) (by omega)
  · have := h02 rfl; have := h13 rfl; omega

end GirthFive

/-- For `100 ≤ m`, every cycle in `twoLayerGraph m` has length at least `5`. -/
theorem twoLayerGraph_five_le_length_isCycle {m : ℕ} (hm : 100 ≤ m) {v : ZMod m × Fin 2}
    {c : (twoLayerGraph m).Walk v v} (hc : c.IsCycle) : 5 ≤ c.length := by
  match c with
  | .nil => exact absurd hc Walk.not_isCycle_nil
  | .cons _ .nil => have := hc.three_le_length; simp at this
  | .cons _ (.cons _ .nil) => have := hc.three_le_length; simp at this
  | .cons h01 (.cons h12 (.cons h20 .nil)) =>
    exfalso
    obtain ⟨δ1, hv1, hs1⟩ := adj_exists_step h01
    obtain ⟨δ2, hv2, hs2⟩ := adj_exists_step h12
    obtain ⟨δ3, hv0, hs3⟩ := adj_exists_step h20
    have hmod : ((δ1 + δ2 + δ3 : ℤ) : ZMod m) = 0 := by
      have heq : v.1 + ((δ1 + δ2 + δ3 : ℤ) : ZMod m) = v.1 := by
        calc
          v.1 + ((δ1 + δ2 + δ3 : ℤ) : ZMod m)
              = ((v.1 + (δ1 : ZMod m)) + (δ2 : ZMod m)) + (δ3 : ZMod m) := by
            push_cast; simp only [add_assoc]
          _ = v.1 := by rw [← hv1, ← hv2, ← hv0]
      calc
        ((δ1 + δ2 + δ3 : ℤ) : ZMod m) = (v.1 + ((δ1 + δ2 + δ3 : ℤ) : ZMod m)) - v.1 := by
          rw [add_sub_cancel_left]
        _ = 0 := sub_eq_zero.mpr heq
    have hnat1 := isTwoLayerStep_natAbs_le hs1
    have hnat2 := isTwoLayerStep_natAbs_le hs2
    have hnat3 := isTwoLayerStep_natAbs_le hs3
    have habs : (δ1 + δ2 + δ3).natAbs < m := by omega
    exact three_step_sum_ne_zero hs1 hs2 hs3 ((intCast_zmod_eq_zero_iff_zero habs).mp hmod)
  | .cons h01 (.cons h12 (.cons h23 (.cons h30 .nil))) =>
    exfalso
    rename_i v1 v2 v3
    obtain ⟨δ1, hv1, hs1⟩ := adj_exists_step h01
    obtain ⟨δ2, hv2, hs2⟩ := adj_exists_step h12
    obtain ⟨δ3, hv3, hs3⟩ := adj_exists_step h23
    obtain ⟨δ4, hv0, hs4⟩ := adj_exists_step h30
    have hmod : ((δ1 + δ2 + δ3 + δ4 : ℤ) : ZMod m) = 0 := by
      have heq : v.1 + ((δ1 + δ2 + δ3 + δ4 : ℤ) : ZMod m) = v.1 := by
        calc
          v.1 + ((δ1 + δ2 + δ3 + δ4 : ℤ) : ZMod m)
              = (((v.1 + (δ1 : ZMod m)) + (δ2 : ZMod m)) + (δ3 : ZMod m)) + (δ4 : ZMod m) := by
            push_cast; simp only [add_assoc]
          _ = v.1 := by rw [← hv1, ← hv2, ← hv3, ← hv0]
      calc
        ((δ1 + δ2 + δ3 + δ4 : ℤ) : ZMod m)
            = (v.1 + ((δ1 + δ2 + δ3 + δ4 : ℤ) : ZMod m)) - v.1 := by
          rw [add_sub_cancel_left]
        _ = 0 := sub_eq_zero.mpr heq
    have hnat1 := isTwoLayerStep_natAbs_le hs1
    have hnat2 := isTwoLayerStep_natAbs_le hs2
    have hnat3 := isTwoLayerStep_natAbs_le hs3
    have hnat4 := isTwoLayerStep_natAbs_le hs4
    have habs : (δ1 + δ2 + δ3 + δ4).natAbs < m := by omega
    have hsum : δ1 + δ2 + δ3 + δ4 = 0 := (intCast_zmod_eq_zero_iff_zero habs).mp hmod
    have hnodup := hc.support_nodup
    simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnodup
    have hv02 : v ≠ v2 := Ne.symm hnodup.2.1.2
    have hv13 : v1 ≠ v3 := hnodup.1.2.1
    have h02 : v.2 = v2.2 → δ1 + δ2 ≠ 0 := by
      intro hlay hzero
      apply hv02 (Prod.ext _ hlay)
      calc
        v.1 = v.1 + (((δ1 + δ2 : ℤ) : ZMod m)) := by simp [hzero]
        _ = (v.1 + (δ1 : ZMod m)) + (δ2 : ZMod m) := by push_cast; rw [add_assoc]
        _ = v2.1 := by rw [← hv1, ← hv2]
    have h13 : v1.2 = v3.2 → δ2 + δ3 ≠ 0 := by
      intro hlay hzero
      apply hv13 (Prod.ext _ hlay)
      calc
        v1.1 = v1.1 + (((δ2 + δ3 : ℤ) : ZMod m)) := by simp [hzero]
        _ = (v1.1 + (δ2 : ZMod m)) + (δ3 : ZMod m) := by push_cast; rw [add_assoc]
        _ = v3.1 := by rw [← hv2, ← hv3]
    exact four_step_sum_ne_zero hs1 hs2 hs3 hs4 h02 h13 hsum
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ _)))) => simp

/-- For `100 ≤ m`, the extended girth of `twoLayerGraph m` is at least `5`. -/
theorem twoLayerGraph_five_le_egirth {m : ℕ} (hm : 100 ≤ m) :
    (5 : ℕ∞) ≤ (twoLayerGraph m).egirth :=
  SimpleGraph.le_egirth.mpr fun _ _ hc ↦
    Nat.cast_le.mpr (twoLayerGraph_five_le_length_isCycle hm hc)

private lemma sixCycle_nodup {m : ℕ} (hm : 100 ≤ m) :
    ([(((3 : ℕ) : ZMod m), (0 : Fin 2)), (((4 : ℕ) : ZMod m), 0), (((9 : ℕ) : ZMod m), 1),
      (((9 : ℕ) : ZMod m), 0), (((14 : ℕ) : ZMod m), 1), (((2 : ℕ) : ZMod m), 0)] :
      List (ZMod m × Fin 2)).Nodup := by
  have h0 {a b : ℕ} (ha : a < 100) (hb : b < 100) (hab : a ≠ b) :
      (((a : ℕ) : ZMod m), (0 : Fin 2)) ≠ (((b : ℕ) : ZMod m), 0) :=
    natCast_zmod_pair_ne (by omega) (by omega) hab
  have h1 {a b : ℕ} (ha : a < 100) (hb : b < 100) (hab : a ≠ b) :
      (((a : ℕ) : ZMod m), (1 : Fin 2)) ≠ (((b : ℕ) : ZMod m), 1) :=
    fun h ↦ hab (natCast_zmod_injOn (by omega) (by omega) (congrArg Prod.fst h))
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true]
  refine ⟨⟨h0 (by decide) (by decide) (by decide), by simp,
      h0 (by decide) (by decide) (by decide), by simp,
      h0 (by decide) (by decide) (by decide)⟩,
    ⟨by simp, h0 (by decide) (by decide) (by decide), by simp,
      h0 (by decide) (by decide) (by decide)⟩,
    ⟨by simp, h1 (by decide) (by decide) (by decide), by simp⟩,
    ⟨by simp, h0 (by decide) (by decide) (by decide)⟩,
    by simp⟩

/-- For `100 ≤ m`, `twoLayerGraph m` is not acyclic. -/
theorem twoLayerGraph_not_isAcyclic {m : ℕ} (hm : 100 ≤ m) : ¬ (twoLayerGraph m).IsAcyclic := by
  let u0 : ZMod m × Fin 2 := (((2 : ℕ) : ZMod m), 0)
  let u1 : ZMod m × Fin 2 := (((3 : ℕ) : ZMod m), 0)
  let u2 : ZMod m × Fin 2 := (((4 : ℕ) : ZMod m), 0)
  let u3 : ZMod m × Fin 2 := (((9 : ℕ) : ZMod m), 1)
  let u4 : ZMod m × Fin 2 := (((9 : ℕ) : ZMod m), 0)
  let u5 : ZMod m × Fin 2 := (((14 : ℕ) : ZMod m), 1)
  have h01 : (twoLayerGraph m).Adj u0 u1 :=
    (twoLayerGraph_adj_zero_zero hm _ _).mpr
      (Or.inl (by rw [← Nat.cast_one, ← Nat.cast_add]))
  have h12 : (twoLayerGraph m).Adj u1 u2 :=
    (twoLayerGraph_adj_zero_zero hm _ _).mpr
      (Or.inl (by rw [← Nat.cast_one, ← Nat.cast_add]))
  have h23 : (twoLayerGraph m).Adj u2 u3 :=
    (twoLayerGraph_adj_zero_one _ _).mpr
      (Or.inr (Or.inl (by rw [← Nat.cast_ofNat (R := ZMod m) (n := 5), ← Nat.cast_add])))
  have h34 : (twoLayerGraph m).Adj u3 u4 :=
    (twoLayerGraph_adj_one_zero _ _).mpr (Or.inl rfl)
  have h45 : (twoLayerGraph m).Adj u4 u5 :=
    (twoLayerGraph_adj_zero_one _ _).mpr
      (Or.inr (Or.inl (by rw [← Nat.cast_ofNat (R := ZMod m) (n := 5), ← Nat.cast_add])))
  have h50 : (twoLayerGraph m).Adj u5 u0 :=
    (twoLayerGraph_adj_one_zero _ _).mpr
      (Or.inr (Or.inr (eq_sub_iff_add_eq.mpr
        (by rw [← Nat.cast_ofNat (R := ZMod m) (n := 12), ← Nat.cast_add]))))
  let c : (twoLayerGraph m).Walk u0 u0 :=
    .cons h01 (.cons h12 (.cons h23 (.cons h34 (.cons h45 (.cons h50 .nil)))))
  have hc : c.IsCycle := by
    refine Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨Walk.IsPath.mk' ?_, by simp [c]⟩
    simpa [c, u0, u1, u2, u3, u4, u5] using sixCycle_nodup hm
  exact fun hacyc ↦ hacyc c hc

/-- For `100 ≤ m`, the girth of `twoLayerGraph m` is at least `5`. -/
theorem twoLayerGraph_five_le_girth {m : ℕ} (hm : 100 ≤ m) : 5 ≤ (twoLayerGraph m).girth :=
  ENat.toNat_le_toNat (twoLayerGraph_five_le_egirth hm)
    (egirth_eq_top.not.mpr (twoLayerGraph_not_isAcyclic hm))

end TwoLayerGraph

section SubdividedGraph

/-- First deleted layer-`0` edge `e₁ = {(0, 0), (1, 0)}` in `twoLayerGraph m`. -/
@[expose]
def twoLayerEdgeOne (m : ℕ) : Sym2 (ZMod m × Fin 2) :=
  s(((0 : ZMod m), (0 : Fin 2)), ((1 : ZMod m), (0 : Fin 2)))

/-- Definitional expansion of `twoLayerEdgeOne`. -/
theorem twoLayerEdgeOne_def (m : ℕ) :
    twoLayerEdgeOne m = s(((0 : ZMod m), (0 : Fin 2)), ((1 : ZMod m), (0 : Fin 2))) :=
  rfl

/-- Second deleted layer-`0` edge `e₂ = {(m / 2, 0), (m / 2 + 1, 0)}` in `twoLayerGraph m`. -/
@[expose]
def twoLayerEdgeTwo (m : ℕ) : Sym2 (ZMod m × Fin 2) :=
  s((((m / 2 : ℕ) : ZMod m), (0 : Fin 2)), (((m / 2 + 1 : ℕ) : ZMod m), (0 : Fin 2)))

/-- Definitional expansion of `twoLayerEdgeTwo`. -/
theorem twoLayerEdgeTwo_def (m : ℕ) :
    twoLayerEdgeTwo m =
      s((((m / 2 : ℕ) : ZMod m), (0 : Fin 2)), (((m / 2 + 1 : ℕ) : ZMod m), (0 : Fin 2))) :=
  rfl

/-- The subdivided graph `H` obtained from `twoLayerGraph m` by deleting `twoLayerEdgeOne m` and
`twoLayerEdgeTwo m` and joining their four endpoints to a new hub vertex `Sum.inr ()`. -/
@[expose]
def twoLayerSubdiv (m : ℕ) : SimpleGraph ((ZMod m × Fin 2) ⊕ Unit) where
  Adj x y :=
    match x, y with
    | Sum.inl u, Sum.inl v =>
      (twoLayerGraph m).Adj u v ∧ s(u, v) ≠ twoLayerEdgeOne m ∧ s(u, v) ≠ twoLayerEdgeTwo m
    | Sum.inl u, Sum.inr () =>
      u = ((0 : ZMod m), 0) ∨ u = ((1 : ZMod m), 0) ∨
        u = (((m / 2 : ℕ) : ZMod m), 0) ∨ u = (((m / 2 + 1 : ℕ) : ZMod m), 0)
    | Sum.inr (), Sum.inl v =>
      v = ((0 : ZMod m), 0) ∨ v = ((1 : ZMod m), 0) ∨
        v = (((m / 2 : ℕ) : ZMod m), 0) ∨ v = (((m / 2 + 1 : ℕ) : ZMod m), 0)
    | Sum.inr (), Sum.inr () => False
  symm.symm x y h := by
    cases x with
    | inl u =>
      cases y with
      | inl v => simpa [Sym2.eq_swap, SimpleGraph.adj_comm] using h
      | inr _ => exact h
    | inr _ =>
      cases y with
      | inl v => exact h
      | inr _ => exact h
  loopless := ⟨fun x h ↦ by
    cases x with
    | inl u => exact (twoLayerGraph m).loopless.irrefl u h.1
    | inr _ => exact h⟩

instance instDecidableRelAdjTwoLayerSubdiv (m : ℕ) : DecidableRel (twoLayerSubdiv m).Adj
  | Sum.inl u, Sum.inl v => inferInstanceAs <| Decidable
      ((twoLayerGraph m).Adj u v ∧ s(u, v) ≠ twoLayerEdgeOne m ∧ s(u, v) ≠ twoLayerEdgeTwo m)
  | Sum.inl u, Sum.inr () => inferInstanceAs <| Decidable
      (u = ((0 : ZMod m), 0) ∨ u = ((1 : ZMod m), 0) ∨
        u = (((m / 2 : ℕ) : ZMod m), 0) ∨ u = (((m / 2 + 1 : ℕ) : ZMod m), 0))
  | Sum.inr (), Sum.inl v => inferInstanceAs <| Decidable
      (v = ((0 : ZMod m), 0) ∨ v = ((1 : ZMod m), 0) ∨
        v = (((m / 2 : ℕ) : ZMod m), 0) ∨ v = (((m / 2 + 1 : ℕ) : ZMod m), 0))
  | Sum.inr (), Sum.inr () => inferInstanceAs <| Decidable False

/-- Adjacency characterization for `twoLayerSubdiv m` on `Sum.inl` vertices. -/
@[simp]
theorem twoLayerSubdiv_adj_inl_inl (m : ℕ) (u v : ZMod m × Fin 2) :
    (twoLayerSubdiv m).Adj (Sum.inl u) (Sum.inl v) ↔
      (twoLayerGraph m).Adj u v ∧ s(u, v) ≠ twoLayerEdgeOne m ∧ s(u, v) ≠ twoLayerEdgeTwo m :=
  Iff.rfl

/-- Adjacency characterization for `twoLayerSubdiv m` between `Sum.inl` and `Sum.inr`. -/
@[simp]
theorem twoLayerSubdiv_adj_inl_inr (m : ℕ) (u : ZMod m × Fin 2) (a : Unit) :
    (twoLayerSubdiv m).Adj (Sum.inl u) (Sum.inr a) ↔
      u = ((0 : ZMod m), 0) ∨ u = ((1 : ZMod m), 0) ∨
        u = (((m / 2 : ℕ) : ZMod m), 0) ∨ u = (((m / 2 + 1 : ℕ) : ZMod m), 0) := by
  cases a; rfl

/-- Adjacency characterization for `twoLayerSubdiv m` between `Sum.inr` and `Sum.inl`. -/
@[simp]
theorem twoLayerSubdiv_adj_inr_inl (m : ℕ) (a : Unit) (v : ZMod m × Fin 2) :
    (twoLayerSubdiv m).Adj (Sum.inr a) (Sum.inl v) ↔
      v = ((0 : ZMod m), 0) ∨ v = ((1 : ZMod m), 0) ∨
        v = (((m / 2 : ℕ) : ZMod m), 0) ∨ v = (((m / 2 + 1 : ℕ) : ZMod m), 0) := by
  cases a; rfl

/-- No self-adjacency at `Sum.inr` in `twoLayerSubdiv m`. -/
theorem twoLayerSubdiv_adj_inr_inr (m : ℕ) (a b : Unit) :
    ¬ (twoLayerSubdiv m).Adj (Sum.inr a) (Sum.inr b) := by
  cases a; cases b; exact not_false

/-- General adjacency characterization for `twoLayerSubdiv m`. -/
theorem twoLayerSubdiv_adj_iff (m : ℕ) (x y : (ZMod m × Fin 2) ⊕ Unit) :
    (twoLayerSubdiv m).Adj x y ↔
      (∃ u v, x = Sum.inl u ∧ y = Sum.inl v ∧
        (twoLayerGraph m).Adj u v ∧ s(u, v) ≠ twoLayerEdgeOne m ∧ s(u, v) ≠ twoLayerEdgeTwo m) ∨
      (∃ u, x = Sum.inl u ∧ y = Sum.inr () ∧
        (u = ((0 : ZMod m), 0) ∨ u = ((1 : ZMod m), 0) ∨
          u = (((m / 2 : ℕ) : ZMod m), 0) ∨ u = (((m / 2 + 1 : ℕ) : ZMod m), 0))) ∨
      (∃ v, x = Sum.inr () ∧ y = Sum.inl v ∧
        (v = ((0 : ZMod m), 0) ∨ v = ((1 : ZMod m), 0) ∨
          v = (((m / 2 : ℕ) : ZMod m), 0) ∨ v = (((m / 2 + 1 : ℕ) : ZMod m), 0))) := by
  cases x with
  | inl u => cases y with | inl v => simp | inr a => cases a; simp
  | inr a => cases a; cases y with | inl v => simp | inr b => cases b; simp

instance instFintypeNeighborSetTwoLayerSubdiv (m : ℕ) (x : (ZMod m × Fin 2) ⊕ Unit) :
    Fintype ((twoLayerSubdiv m).neighborSet x) :=
  Fintype.ofFinset
    (((match x with
      | Sum.inl u =>
        ((if u.2 = 0 then
          {(u.1 + 1, 0), (u.1 - 1, 0), (u.1, 1), (u.1 + 5, 1), (u.1 + 12, 1)}
        else
          {(u.1 + 20, 1), (u.1 - 20, 1), (u.1, 0), (u.1 - 5, 0), (u.1 - 12, 0)} :
          Finset (ZMod m × Fin 2))).map ⟨Sum.inl, Sum.inl_injective⟩ ∪ {Sum.inr ()}
      | Sum.inr () =>
        {Sum.inl ((0 : ZMod m), 0), Sum.inl ((1 : ZMod m), 0),
          Sum.inl (((m / 2 : ℕ) : ZMod m), 0), Sum.inl (((m / 2 + 1 : ℕ) : ZMod m), 0)} :
        Finset ((ZMod m × Fin 2) ⊕ Unit))).filter fun y ↦ (twoLayerSubdiv m).Adj x y)
    (by
      intro y
      simp only [Finset.mem_filter, mem_neighborSet, and_iff_right_iff_imp]
      cases x with
      | inl u =>
        cases y with
        | inl v =>
          intro hadj
          exact Finset.mem_union_left _
            (Finset.mem_map.mpr ⟨v, mem_candidateNeighbors_of_adj hadj.1, rfl⟩)
        | inr a =>
          cases a
          intro _
          exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
      | inr a =>
        cases a
        cases y with
        | inl v =>
          intro hadj
          rw [twoLayerSubdiv_adj_inr_inl] at hadj
          simpa using hadj
        | inr b =>
          cases b
          intro hadj
          exact False.elim (twoLayerSubdiv_adj_inr_inr m () () hadj))

private lemma walk_first_coord_shift {m : ℕ} {u v : ZMod m × Fin 2}
    (p : (twoLayerGraph m).Walk u v) :
    ∃ Δ : ℤ, v.1 = u.1 + (Δ : ZMod m) ∧ Δ.natAbs ≤ 20 * p.length := by
  induction p with
  | nil => exact ⟨0, by simp, by simp⟩
  | cons hadj q ih =>
    obtain ⟨δ, hw, hs⟩ := adj_exists_step hadj
    obtain ⟨Δ', hv, hlen⟩ := ih
    have hδ := isTwoLayerStep_natAbs_le hs
    refine ⟨δ + Δ', ?_, ?_⟩
    · calc
        _ = _ := hv
        _ = _ := by rw [hw]; push_cast; simp only [add_assoc]
    · simp only [Walk.length_cons]
      omega

private lemma mod_diff_walk_absurd {m a b : ℕ} {Δ : ℤ} (hm : 100 ≤ m)
    (ha : a ≤ 1) (hb_lo : 50 ≤ b) (hb_hi : b ≤ m - 49)
    (hΔ : Δ.natAbs ≤ 40) (hfst : (b : ZMod m) = (a : ZMod m) + (Δ : ZMod m)) : False := by
  have h0 : (((b : ℤ) - (a : ℤ) - Δ : ℤ) : ZMod m) = 0 := by
    calc
      (((b : ℤ) - (a : ℤ) - Δ : ℤ) : ZMod m)
          = (b : ZMod m) - ((a : ZMod m) + (Δ : ZMod m)) := by
        push_cast; rw [sub_add_eq_sub_sub]
      _ = 0 := sub_eq_zero.mpr hfst
  exact intCast_zmod_ne_zero_of_abs_lt (by omega) (by omega) h0

/-- Distance-`2` separation between `twoLayerEdgeOne m` and `twoLayerEdgeTwo m`: any walk in
`twoLayerGraph m` connecting `{ (0, 0), (1, 0) }` to `{ (m / 2, 0), (m / 2 + 1, 0) }` has
length at least `3`. -/
theorem twoLayerGraph_three_le_length_walk_between_edges {m : ℕ} (hm : 100 ≤ m)
    {u v : ZMod m × Fin 2}
    (hu : u = ((0 : ZMod m), 0) ∨ u = ((1 : ZMod m), 0))
    (hv : v = (((m / 2 : ℕ) : ZMod m), 0) ∨ v = (((m / 2 + 1 : ℕ) : ZMod m), 0))
    (p : (twoLayerGraph m).Walk u v) : 3 ≤ p.length := by
  by_contra hlt
  have hle : p.length ≤ 2 := by omega
  obtain ⟨Δ, hv1, hΔ⟩ := walk_first_coord_shift p
  have hΔ40 : Δ.natAbs ≤ 40 := by omega
  have hm_lo : 50 ≤ m / 2 := by omega
  have hm_hi : m / 2 + 1 ≤ m - 49 := by omega
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact mod_diff_walk_absurd hm (a := 0) (b := m / 2) (by omega) hm_lo (by omega) hΔ40
      (by simpa using hv1)
  · exact mod_diff_walk_absurd hm (a := 0) (b := m / 2 + 1) (by omega) (by omega) hm_hi hΔ40
      (by simpa using hv1)
  · exact mod_diff_walk_absurd hm (a := 1) (b := m / 2) (by omega) hm_lo (by omega) hΔ40
      (by simpa using hv1)
  · exact mod_diff_walk_absurd hm (a := 1) (b := m / 2 + 1) (by omega) (by omega) hm_hi hΔ40
      (by simpa using hv1)

/-- For `100 ≤ m`, the subdivided graph `twoLayerSubdiv m` is connected. -/
theorem twoLayerSubdiv_connected {m : ℕ} (hm : 100 ≤ m) : (twoLayerSubdiv m).Connected := by
  have hadj_reach : ∀ u v : ZMod m × Fin 2,
      (twoLayerGraph m).Adj u v → (twoLayerSubdiv m).Reachable (Sum.inl u) (Sum.inl v) := by
    intro u v huv
    by_cases h1 : s(u, v) = twoLayerEdgeOne m
    · rw [twoLayerEdgeOne_def, Sym2.eq_iff] at h1
      have hu : (twoLayerSubdiv m).Adj (Sum.inl u) (Sum.inr ()) := by
        rw [twoLayerSubdiv_adj_inl_inr]
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      have hv : (twoLayerSubdiv m).Adj (Sum.inr ()) (Sum.inl v) := by
        rw [twoLayerSubdiv_adj_inr_inl]
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
      exact hu.reachable.trans hv.reachable
    · by_cases h2 : s(u, v) = twoLayerEdgeTwo m
      · rw [twoLayerEdgeTwo_def, Sym2.eq_iff] at h2
        have hu : (twoLayerSubdiv m).Adj (Sum.inl u) (Sum.inr ()) := by
          rw [twoLayerSubdiv_adj_inl_inr]
          rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
        have hv : (twoLayerSubdiv m).Adj (Sum.inr ()) (Sum.inl v) := by
          rw [twoLayerSubdiv_adj_inr_inl]
          rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Or.inr (Or.inr rfl))
          · exact Or.inr (Or.inr (Or.inl rfl))
        exact hu.reachable.trans hv.reachable
      · exact Adj.reachable ((twoLayerSubdiv_adj_inl_inl m u v).mpr ⟨huv, h1, h2⟩)
  have hwalk_reach : ∀ {u v : ZMod m × Fin 2},
      (twoLayerGraph m).Walk u v → (twoLayerSubdiv m).Reachable (Sum.inl u) (Sum.inl v) := by
    intro u v p
    induction p with
    | nil => exact Reachable.rfl
    | cons hadj _ ih => exact (hadj_reach _ _ hadj).trans ih
  have hcon := twoLayerGraph_connected hm
  rw [connected_iff_exists_forall_reachable]
  refine ⟨Sum.inr (), fun x ↦ ?_⟩
  have hhub : (twoLayerSubdiv m).Adj (Sum.inr ()) (Sum.inl ((0 : ZMod m), 0)) := by
    rw [twoLayerSubdiv_adj_inr_inl]
    exact Or.inl rfl
  cases x with
  | inl u =>
    obtain ⟨p⟩ := hcon ((0 : ZMod m), 0) u
    exact hhub.reachable.trans (hwalk_reach p)
  | inr a =>
    cases a
    exact Reachable.rfl

private lemma degree_subdiv_special_inl {m : ℕ} {u v₀ : ZMod m × Fin 2}
    (hdeg : (twoLayerGraph m).degree u = 5)
    (hadj0 : (twoLayerGraph m).Adj u v₀)
    (hspec : ∀ v, (twoLayerGraph m).Adj u v →
      (s(u, v) = twoLayerEdgeOne m ∨ s(u, v) = twoLayerEdgeTwo m ↔ v = v₀))
    (hhub : (twoLayerSubdiv m).Adj (Sum.inl u) (Sum.inr ())) :
    (twoLayerSubdiv m).degree (Sum.inl u) = 5 := by
  rw [← card_neighborFinset_eq_degree]
  rw [show (twoLayerSubdiv m).neighborFinset (Sum.inl u) =
      insert (Sum.inr ())
        ((((twoLayerGraph m).neighborFinset u).erase v₀).map
          ⟨Sum.inl, Sum.inl_injective⟩) from by
    ext y
    cases y with
    | inl v =>
      simp only [mem_neighborFinset, twoLayerSubdiv_adj_inl_inl, Finset.mem_insert,
        Finset.mem_map, Finset.mem_erase, Function.Embedding.coeFn_mk, Sum.inl.injEq,
        exists_eq_right, reduceCtorEq, false_or]
      constructor
      · rintro ⟨hadj, h1, h2⟩
        refine ⟨fun hv ↦ ?_, hadj⟩
        rcases (hspec v hadj).mpr hv with h | h <;> contradiction
      · rintro ⟨hv, hadj⟩
        exact ⟨hadj, fun h1 ↦ hv ((hspec v hadj).mp (Or.inl h1)),
          fun h2 ↦ hv ((hspec v hadj).mp (Or.inr h2))⟩
    | inr a =>
      cases a
      simp [hhub]]
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_map,
    Finset.card_erase_of_mem ((mem_neighborFinset _ _ _).mpr hadj0),
    card_neighborFinset_eq_degree, hdeg]

private lemma special_endpoints_ne {m : ℕ} (hm : 100 ≤ m) :
    ((0 : ZMod m), (0 : Fin 2)) ≠ ((1 : ZMod m), 0) ∧
      ((0 : ZMod m), (0 : Fin 2)) ≠ (((m / 2 : ℕ) : ZMod m), 0) ∧
      ((0 : ZMod m), (0 : Fin 2)) ≠ (((m / 2 + 1 : ℕ) : ZMod m), 0) ∧
      ((1 : ZMod m), (0 : Fin 2)) ≠ (((m / 2 : ℕ) : ZMod m), 0) ∧
      ((1 : ZMod m), (0 : Fin 2)) ≠ (((m / 2 + 1 : ℕ) : ZMod m), 0) ∧
      (((m / 2 : ℕ) : ZMod m), (0 : Fin 2)) ≠ (((m / 2 + 1 : ℕ) : ZMod m), 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using natCast_zmod_pair_ne (m := m) (a := 0) (b := 1) (by omega) (by omega) (by decide)
  · simpa using natCast_zmod_pair_ne (m := m) (a := 0) (b := m / 2)
      (by omega) (by omega) (by omega)
  · simpa using natCast_zmod_pair_ne (m := m) (a := 0) (b := m / 2 + 1)
      (by omega) (by omega) (by omega)
  · simpa using natCast_zmod_pair_ne (m := m) (a := 1) (b := m / 2)
      (by omega) (by omega) (by omega)
  · simpa using natCast_zmod_pair_ne (m := m) (a := 1) (b := m / 2 + 1)
      (by omega) (by omega) (by omega)
  · exact natCast_zmod_pair_ne (m := m) (a := m / 2) (b := m / 2 + 1)
      (by omega) (by omega) (by omega)

/-- For `100 ≤ m`, every original vertex `Sum.inl u` has degree `5` in `twoLayerSubdiv m`. -/
theorem twoLayerSubdiv_degree_inl {m : ℕ} (hm : 100 ≤ m) (u : ZMod m × Fin 2) :
    (twoLayerSubdiv m).degree (Sum.inl u) = 5 := by
  have hdeg : (twoLayerGraph m).degree u = 5 := twoLayerGraph_isRegularOfDegree hm u
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := special_endpoints_ne hm
  by_cases hu0 : u = ((0 : ZMod m), 0)
  · subst hu0
    refine degree_subdiv_special_inl (v₀ := ((1 : ZMod m), 0)) hdeg ?_ (fun v _ ↦ ?_) (by simp)
    · rw [twoLayerGraph_adj_zero_zero hm]; exact Or.inl (by simp)
    · refine ⟨?_, fun h ↦ by subst h; simp [twoLayerEdgeOne_def]⟩
      simp only [twoLayerEdgeOne_def, twoLayerEdgeTwo_def, Sym2.eq_iff]
      rintro ((⟨_, rfl⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩))
      · rfl
      · exact absurd h h01
      · exact absurd h h02
      · exact absurd h h03
  · by_cases hu1 : u = ((1 : ZMod m), 0)
    · subst hu1
      refine degree_subdiv_special_inl (v₀ := ((0 : ZMod m), 0)) hdeg ?_ (fun v _ ↦ ?_) (by simp)
      · rw [twoLayerGraph_adj_zero_zero hm]; exact Or.inr (by simp)
      · refine ⟨?_, fun h ↦ by subst h; simp [twoLayerEdgeOne_def]⟩
        simp only [twoLayerEdgeOne_def, twoLayerEdgeTwo_def, Sym2.eq_iff]
        rintro ((⟨h, _⟩ | ⟨_, rfl⟩) | (⟨h, _⟩ | ⟨h, _⟩))
        · exact absurd h h01.symm
        · rfl
        · exact absurd h h12
        · exact absurd h h13
    · by_cases hu2 : u = (((m / 2 : ℕ) : ZMod m), 0)
      · subst hu2
        refine degree_subdiv_special_inl (v₀ := (((m / 2 + 1 : ℕ) : ZMod m), 0))
          hdeg ?_ (fun v _ ↦ ?_) (by simp)
        · rw [twoLayerGraph_adj_zero_zero hm]; exact Or.inl (by push_cast; rfl)
        · refine ⟨?_, fun h ↦ by subst h; simp [twoLayerEdgeTwo_def]⟩
          simp only [twoLayerEdgeOne_def, twoLayerEdgeTwo_def, Sym2.eq_iff]
          rintro ((⟨h, _⟩ | ⟨h, _⟩) | (⟨_, rfl⟩ | ⟨h, _⟩))
          · exact absurd h h02.symm
          · exact absurd h h12.symm
          · rfl
          · exact absurd h h23
      · by_cases hu3 : u = (((m / 2 + 1 : ℕ) : ZMod m), 0)
        · subst hu3
          refine degree_subdiv_special_inl (v₀ := (((m / 2 : ℕ) : ZMod m), 0))
            hdeg ?_ (fun v _ ↦ ?_) (by simp)
          · rw [twoLayerGraph_adj_zero_zero hm]
            exact Or.inr (by push_cast; rw [add_sub_cancel_right])
          · refine ⟨?_, fun h ↦ by subst h; simp [twoLayerEdgeTwo_def]⟩
            simp only [twoLayerEdgeOne_def, twoLayerEdgeTwo_def, Sym2.eq_iff]
            rintro ((⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨_, rfl⟩))
            · exact absurd h h03.symm
            · exact absurd h h13.symm
            · exact absurd h h23.symm
            · rfl
        · rw [← card_neighborFinset_eq_degree]
          rw [show (twoLayerSubdiv m).neighborFinset (Sum.inl u) =
              ((twoLayerGraph m).neighborFinset u).map ⟨Sum.inl, Sum.inl_injective⟩ from by
            ext y
            cases y with
            | inl v =>
              simp only [mem_neighborFinset, twoLayerSubdiv_adj_inl_inl, Finset.mem_map,
                Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right, and_iff_left_iff_imp]
              intro _
              simp only [twoLayerEdgeOne_def, twoLayerEdgeTwo_def, ne_eq, Sym2.eq_iff]
              exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> contradiction,
                by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> contradiction⟩
            | inr a =>
              cases a
              simp only [mem_neighborFinset, twoLayerSubdiv_adj_inl_inr, Finset.mem_map,
                Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, iff_false]
              exact fun h ↦ h.elim hu0 fun h ↦ h.elim hu1 fun h ↦ h.elim hu2 hu3]
          rw [Finset.card_map, card_neighborFinset_eq_degree, hdeg]

/-- For `100 ≤ m`, the hub vertex `Sum.inr ()` has degree `4` in `twoLayerSubdiv m`. -/
theorem twoLayerSubdiv_degree_inr {m : ℕ} (hm : 100 ≤ m) :
    (twoLayerSubdiv m).degree (Sum.inr ()) = 4 := by
  rw [← card_neighborFinset_eq_degree]
  rw [show (twoLayerSubdiv m).neighborFinset (Sum.inr ()) =
      {Sum.inl ((0 : ZMod m), 0), Sum.inl ((1 : ZMod m), 0),
        Sum.inl (((m / 2 : ℕ) : ZMod m), 0), Sum.inl (((m / 2 + 1 : ℕ) : ZMod m), 0)} from by
    ext y
    cases y with
    | inl v =>
      simp only [mem_neighborFinset, twoLayerSubdiv_adj_inr_inl, Finset.mem_insert,
        Finset.mem_singleton, Sum.inl.injEq]
    | inr a => cases a; simp]
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := special_endpoints_ne hm
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simpa [Sum.inl.injEq] using h23
  · simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, not_or]
    exact ⟨h12, h13⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, not_or]
    exact ⟨h01, h02, h03⟩

private abbrev unInl {m : ℕ} : (ZMod m × Fin 2) ⊕ Unit → ZMod m × Fin 2
  | Sum.inl u => u
  | Sum.inr () => (0, 0)

private def liftSubdivWalk {m : ℕ} :
    {x y : (ZMod m × Fin 2) ⊕ Unit} → (w : (twoLayerSubdiv m).Walk x y) →
      Sum.inr () ∉ w.support → (twoLayerGraph m).Walk (unInl x) (unInl y)
  | _, _, .nil, _ => .nil
  | Sum.inl u, _, @Walk.cons _ _ _ (Sum.inl w0) _ hadj w', hnr =>
    .cons (((twoLayerSubdiv_adj_inl_inl m u w0).mp hadj).1)
      (liftSubdivWalk w' (fun hm ↦ hnr (by simp [hm])))
  | Sum.inr (), _, .cons _ _, hnr => False.elim (hnr (by simp))
  | Sum.inl _, _, @Walk.cons _ _ _ (Sum.inr ()) _ _ _, hnr =>
    False.elim (hnr (by simp))

private lemma length_liftSubdivWalk {m : ℕ} :
    ∀ {x y : (ZMod m × Fin 2) ⊕ Unit} (w : (twoLayerSubdiv m).Walk x y)
      (hnr : Sum.inr () ∉ w.support), (liftSubdivWalk w hnr).length = w.length
  | _, _, .nil, _ => rfl
  | Sum.inl _, _, @Walk.cons _ _ _ (Sum.inl _) _ _ w', hnr => by
    rw [liftSubdivWalk, Walk.length_cons, Walk.length_cons,
      length_liftSubdivWalk w' (fun hm ↦ hnr (by simp [hm]))]
  | Sum.inr (), _, .cons _ _, hnr => False.elim (hnr (by simp))
  | Sum.inl _, _, @Walk.cons _ _ _ (Sum.inr ()) _ _ _, hnr =>
    False.elim (hnr (by simp))

private lemma support_liftSubdivWalk_map {m : ℕ} :
    ∀ {x y : (ZMod m × Fin 2) ⊕ Unit} (w : (twoLayerSubdiv m).Walk x y)
      (hnr : Sum.inr () ∉ w.support), (liftSubdivWalk w hnr).support.map Sum.inl = w.support
  | Sum.inl _, _, .nil, _ => rfl
  | Sum.inr (), _, .nil, hnr => False.elim (hnr (by simp))
  | Sum.inl _, _, @Walk.cons _ _ _ (Sum.inl _) _ _ w', hnr => by
    rw [liftSubdivWalk, Walk.support_cons, Walk.support_cons, List.map_cons,
      support_liftSubdivWalk_map w' (fun hm ↦ hnr (by simp [hm]))]
  | Sum.inr (), _, .cons _ _, hnr => False.elim (hnr (by simp))
  | Sum.inl _, _, @Walk.cons _ _ _ (Sum.inr ()) _ _ _, hnr =>
    False.elim (hnr (by simp))

private lemma liftSubdivWalk_edges_ne {m : ℕ} :
    ∀ {x y : (ZMod m × Fin 2) ⊕ Unit} (w : (twoLayerSubdiv m).Walk x y)
      (hnr : Sum.inr () ∉ w.support),
      twoLayerEdgeOne m ∉ (liftSubdivWalk w hnr).edges ∧
        twoLayerEdgeTwo m ∉ (liftSubdivWalk w hnr).edges
  | _, _, .nil, _ => by simp [liftSubdivWalk]
  | Sum.inl u, _, @Walk.cons _ _ _ (Sum.inl w0) _ hadj w', hnr => by
    have hne := (twoLayerSubdiv_adj_inl_inl m u w0).mp hadj
    have hrec := liftSubdivWalk_edges_ne w' (fun hm ↦ hnr (by simp [hm]))
    rw [liftSubdivWalk, Walk.edges_cons]
    simp only [List.mem_cons, not_or]
    exact ⟨⟨Ne.symm hne.2.1, hrec.1⟩, ⟨Ne.symm hne.2.2, hrec.2⟩⟩
  | Sum.inr (), _, .cons _ _, hnr => False.elim (hnr (by simp))
  | Sum.inl _, _, @Walk.cons _ _ _ (Sum.inr ()) _ _ _, hnr =>
    False.elim (hnr (by simp))

private lemma liftSubdivWalk_isPath {m : ℕ} {u v : ZMod m × Fin 2}
    {w : (twoLayerSubdiv m).Walk (Sum.inl u) (Sum.inl v)} (hnr : Sum.inr () ∉ w.support)
    (hp : w.IsPath) : (liftSubdivWalk w hnr).IsPath := by
  rw [Walk.isPath_def]
  have hnodup : ((liftSubdivWalk w hnr).support.map
      (@Sum.inl (ZMod m × Fin 2) Unit)).Nodup := by
    rw [support_liftSubdivWalk_map w hnr]
    exact hp.support_nodup
  exact (List.nodup_map_iff (@Sum.inl_injective (ZMod m × Fin 2) Unit)).mp hnodup

private lemma liftSubdivWalk_isCycle {m : ℕ} {u : ZMod m × Fin 2}
    {w : (twoLayerSubdiv m).Walk (Sum.inl u) (Sum.inl u)} (hnr : Sum.inr () ∉ w.support)
    (hc : w.IsCycle) : (liftSubdivWalk w hnr).IsCycle := by
  refine Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨Walk.IsPath.mk' ?_, ?_⟩
  · have hne : liftSubdivWalk w hnr ≠ .nil := by
      intro hnil
      have hlen := length_liftSubdivWalk w hnr
      rw [hnil, Walk.length_nil] at hlen
      have := hc.three_le_length
      omega
    rw [Walk.support_tail_of_not_nil _ (fun h ↦ hne h.eq_nil)]
    have hmap : ((liftSubdivWalk w hnr).support.tail.map
        (@Sum.inl (ZMod m × Fin 2) Unit)).Nodup := by
      rw [List.map_tail, support_liftSubdivWalk_map w hnr]
      exact hc.support_nodup
    exact (List.nodup_map_iff (@Sum.inl_injective (ZMod m × Fin 2) Unit)).mp hmap
  · rw [length_liftSubdivWalk w hnr]
    exact hc.three_le_length

private lemma twoLayerSubdiv_cycle_at_hub {m : ℕ} (hm : 100 ≤ m)
    {c : (twoLayerSubdiv m).Walk (Sum.inr ()) (Sum.inr ())} (hc : c.IsCycle) : 5 ≤ c.length := by
  cases c with
  | nil => exact absurd hc Walk.not_isCycle_nil
  | cons h0 p =>
    rename_i y0
    have hp : p.IsPath := ((Walk.cons_isCycle_iff p h0).mp hc).1
    have hp_rev : p.reverse.IsPath := hp.reverse
    cases hprev : p.reverse with
    | nil => exact absurd h0 (twoLayerSubdiv_adj_inr_inr m () ())
    | cons h1 q =>
      rw [hprev] at hp_rev
      have hq : q.IsPath := ((Walk.cons_isPath_iff h1 q).mp hp_rev).1
      have hnr : Sum.inr () ∉ q.support := ((Walk.cons_isPath_iff h1 q).mp hp_rev).2
      have hlen_q : (Walk.cons h0 p).length = q.length + 2 := by
        have hp_len : p.length = p.reverse.length := (Walk.length_reverse p).symm
        rw [Walk.length_cons, hp_len, hprev, Walk.length_cons]
      rw [hlen_q]
      rename_i y1
      have hy0_inl : ∃ u0, y0 = Sum.inl u0 := by
        cases y0 with
        | inl u0 => exact ⟨u0, rfl⟩
        | inr a => exact absurd h0 (twoLayerSubdiv_adj_inr_inr m () a)
      have hy1_inl : ∃ u1, y1 = Sum.inl u1 := by
        cases y1 with
        | inl u1 => exact ⟨u1, rfl⟩
        | inr a => exact absurd h1 (twoLayerSubdiv_adj_inr_inr m () a)
      obtain ⟨u0, rfl⟩ := hy0_inl
      obtain ⟨u1, rfl⟩ := hy1_inl
      have hu10 : u1 ≠ u0 := by
        intro h
        subst h
        have hq0 : q.length = 0 := Walk.length_eq_zero_iff.mpr (Walk.isPath_iff_nil.mp hq)
        have := hc.three_le_length
        omega
      let q' : (twoLayerGraph m).Walk u1 u0 := liftSubdivWalk q hnr
      have hq'_len : q'.length = q.length := length_liftSubdivWalk q hnr
      have hq'_path : q'.IsPath := liftSubdivWalk_isPath hnr hq
      have hq'_edges : twoLayerEdgeOne m ∉ q'.edges ∧ twoLayerEdgeTwo m ∉ q'.edges :=
        liftSubdivWalk_edges_ne q hnr
      rw [← hq'_len]
      have hu0 := (twoLayerSubdiv_adj_inr_inl m () u0).mp h0
      have hu1 := (twoLayerSubdiv_adj_inr_inl m () u1).mp h1
      have h01_adj : (twoLayerGraph m).Adj ((0 : ZMod m), 0) ((1 : ZMod m), 0) := by
        rw [twoLayerGraph_adj_zero_zero hm]
        exact Or.inl (by simp)
      have h23_adj : (twoLayerGraph m).Adj
          (((m / 2 : ℕ) : ZMod m), 0) (((m / 2 + 1 : ℕ) : ZMod m), 0) := by
        rw [twoLayerGraph_adj_zero_zero hm]
        exact Or.inl (by push_cast; rfl)
      have hu0' : (u0 = ((0 : ZMod m), 0) ∨ u0 = ((1 : ZMod m), 0)) ∨
          (u0 = (((m / 2 : ℕ) : ZMod m), 0) ∨ u0 = (((m / 2 + 1 : ℕ) : ZMod m), 0)) :=
        hu0.elim (Or.inl ∘ Or.inl) fun h ↦ h.elim (Or.inl ∘ Or.inr) Or.inr
      have hu1' : (u1 = ((0 : ZMod m), 0) ∨ u1 = ((1 : ZMod m), 0)) ∨
          (u1 = (((m / 2 : ℕ) : ZMod m), 0) ∨ u1 = (((m / 2 + 1 : ℕ) : ZMod m), 0)) :=
        hu1.elim (Or.inl ∘ Or.inl) fun h ↦ h.elim (Or.inl ∘ Or.inr) Or.inr
      rcases hu0' with h0e1 | h0e2 <;> rcases hu1' with h1e1 | h1e2
      · rcases h0e1 with rfl | rfl <;> rcases h1e1 with rfl | rfl
        · exact absurd rfl hu10
        · have h5 := twoLayerGraph_five_le_length_isCycle hm
            ((Walk.cons_isCycle_iff q' h01_adj).mpr
              ⟨hq'_path, by simpa [twoLayerEdgeOne_def] using hq'_edges.1⟩)
          simp only [Walk.length_cons] at h5; omega
        · have h5 := twoLayerGraph_five_le_length_isCycle hm
            ((Walk.cons_isCycle_iff q' h01_adj.symm).mpr
              ⟨hq'_path, by simpa [twoLayerEdgeOne_def, Sym2.eq_swap] using hq'_edges.1⟩)
          simp only [Walk.length_cons] at h5; omega
        · exact absurd rfl hu10
      · have := twoLayerGraph_three_le_length_walk_between_edges hm h0e1 h1e2 q'.reverse
        simpa using this
      · have := twoLayerGraph_three_le_length_walk_between_edges hm h1e1 h0e2 q'
        omega
      · rcases h0e2 with rfl | rfl <;> rcases h1e2 with rfl | rfl
        · exact absurd rfl hu10
        · have h5 := twoLayerGraph_five_le_length_isCycle hm
            ((Walk.cons_isCycle_iff q' h23_adj).mpr
              ⟨hq'_path, by simpa [twoLayerEdgeTwo_def] using hq'_edges.2⟩)
          simp only [Walk.length_cons] at h5; omega
        · have h5 := twoLayerGraph_five_le_length_isCycle hm
            ((Walk.cons_isCycle_iff q' h23_adj.symm).mpr
              ⟨hq'_path, by simpa [twoLayerEdgeTwo_def, Sym2.eq_swap] using hq'_edges.2⟩)
          simp only [Walk.length_cons] at h5; omega
        · exact absurd rfl hu10

/-- For `100 ≤ m`, every cycle in `twoLayerSubdiv m` has length at least `5`. -/
theorem twoLayerSubdiv_five_le_length_isCycle {m : ℕ} (hm : 100 ≤ m)
    {v : (ZMod m × Fin 2) ⊕ Unit} {c : (twoLayerSubdiv m).Walk v v} (hc : c.IsCycle) :
    5 ≤ c.length := by
  by_cases hhub : Sum.inr () ∈ c.support
  · rw [← Walk.length_rotate c (Sum.inr ()) hhub]
    exact twoLayerSubdiv_cycle_at_hub hm (hc.rotate hhub)
  · cases v with
    | inl u =>
      rw [← length_liftSubdivWalk c hhub]
      exact twoLayerGraph_five_le_length_isCycle hm (liftSubdivWalk_isCycle hhub hc)
    | inr a =>
      cases a
      exact absurd (Walk.start_mem_support c) hhub

private lemma not_special_edge_of_fst_mem {m a : ℕ} (hm : 100 ≤ m) (ha1 : 2 ≤ a) (ha2 : a ≤ 14)
    {j : Fin 2} {w : ZMod m × Fin 2} :
    s((((a : ℕ) : ZMod m), j), w) ≠ twoLayerEdgeOne m ∧
      s((((a : ℕ) : ZMod m), j), w) ≠ twoLayerEdgeTwo m := by
  have hne : ∀ b : ℕ, (b ≤ 1 ∨ b = m / 2 ∨ b = m / 2 + 1) →
      (((a : ℕ) : ZMod m), j) ≠ (((b : ℕ) : ZMod m), 0) :=
    fun b hb h ↦ by
      have hab := natCast_zmod_injOn (by omega) (by omega) (congrArg Prod.fst h)
      omega
  refine ⟨?_, ?_⟩
  · rw [twoLayerEdgeOne_def, ne_eq, Sym2.eq_iff]
    rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact hne 0 (by omega) (by simpa using h)
    · exact hne 1 (by omega) (by simpa using h)
  · rw [twoLayerEdgeTwo_def, ne_eq, Sym2.eq_iff]
    rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact hne (m / 2) (by omega) h
    · exact hne (m / 2 + 1) (by omega) h

/-- For `100 ≤ m`, `twoLayerSubdiv m` is not acyclic. -/
theorem twoLayerSubdiv_not_isAcyclic {m : ℕ} (hm : 100 ≤ m) :
    ¬ (twoLayerSubdiv m).IsAcyclic := by
  let u0 : ZMod m × Fin 2 := (((2 : ℕ) : ZMod m), 0)
  let u1 : ZMod m × Fin 2 := (((3 : ℕ) : ZMod m), 0)
  let u2 : ZMod m × Fin 2 := (((4 : ℕ) : ZMod m), 0)
  let u3 : ZMod m × Fin 2 := (((9 : ℕ) : ZMod m), 1)
  let u4 : ZMod m × Fin 2 := (((9 : ℕ) : ZMod m), 0)
  let u5 : ZMod m × Fin 2 := (((14 : ℕ) : ZMod m), 1)
  have h01 : (twoLayerSubdiv m).Adj (Sum.inl u0) (Sum.inl u1) :=
    (twoLayerSubdiv_adj_inl_inl m u0 u1).mpr
      ⟨(twoLayerGraph_adj_zero_zero hm _ _).mpr
        (Or.inl (by rw [← Nat.cast_one, ← Nat.cast_add])),
        not_special_edge_of_fst_mem hm (by decide) (by decide)⟩
  have h12 : (twoLayerSubdiv m).Adj (Sum.inl u1) (Sum.inl u2) :=
    (twoLayerSubdiv_adj_inl_inl m u1 u2).mpr
      ⟨(twoLayerGraph_adj_zero_zero hm _ _).mpr
        (Or.inl (by rw [← Nat.cast_one, ← Nat.cast_add])),
        not_special_edge_of_fst_mem hm (by decide) (by decide)⟩
  have h23 : (twoLayerSubdiv m).Adj (Sum.inl u2) (Sum.inl u3) :=
    (twoLayerSubdiv_adj_inl_inl m u2 u3).mpr
      ⟨(twoLayerGraph_adj_zero_one _ _).mpr
        (Or.inr (Or.inl (by rw [← Nat.cast_ofNat (R := ZMod m) (n := 5), ← Nat.cast_add]))),
        not_special_edge_of_fst_mem hm (by decide) (by decide)⟩
  have h34 : (twoLayerSubdiv m).Adj (Sum.inl u3) (Sum.inl u4) :=
    (twoLayerSubdiv_adj_inl_inl m u3 u4).mpr
      ⟨(twoLayerGraph_adj_one_zero _ _).mpr (Or.inl rfl),
        not_special_edge_of_fst_mem hm (by decide) (by decide)⟩
  have h45 : (twoLayerSubdiv m).Adj (Sum.inl u4) (Sum.inl u5) :=
    (twoLayerSubdiv_adj_inl_inl m u4 u5).mpr
      ⟨(twoLayerGraph_adj_zero_one _ _).mpr
        (Or.inr (Or.inl (by rw [← Nat.cast_ofNat (R := ZMod m) (n := 5), ← Nat.cast_add]))),
        not_special_edge_of_fst_mem hm (by decide) (by decide)⟩
  have h50 : (twoLayerSubdiv m).Adj (Sum.inl u5) (Sum.inl u0) :=
    (twoLayerSubdiv_adj_inl_inl m u5 u0).mpr
      ⟨(twoLayerGraph_adj_one_zero _ _).mpr
        (Or.inr (Or.inr (eq_sub_iff_add_eq.mpr
          (by rw [← Nat.cast_ofNat (R := ZMod m) (n := 12), ← Nat.cast_add])))),
        not_special_edge_of_fst_mem hm (by decide) (by decide)⟩
  let c : (twoLayerSubdiv m).Walk (Sum.inl u0) (Sum.inl u0) :=
    .cons h01 (.cons h12 (.cons h23 (.cons h34 (.cons h45 (.cons h50 .nil)))))
  have hc : c.IsCycle := by
    refine Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨Walk.IsPath.mk' ?_, by simp [c]⟩
    have hnodup : ([u1, u2, u3, u4, u5, u0].map (@Sum.inl (ZMod m × Fin 2) Unit)).Nodup :=
      (List.nodup_map_iff (@Sum.inl_injective (ZMod m × Fin 2) Unit)).mpr
        (sixCycle_nodup hm)
    simpa [c] using hnodup
  exact fun hacyc ↦ hacyc c hc

/-- For `100 ≤ m`, the girth of `twoLayerSubdiv m` is at least `5`. -/
theorem twoLayerSubdiv_five_le_girth {m : ℕ} (hm : 100 ≤ m) :
    5 ≤ (twoLayerSubdiv m).girth := by
  have hegirth : (5 : ℕ∞) ≤ (twoLayerSubdiv m).egirth :=
    SimpleGraph.le_egirth.mpr fun _ _ hc ↦
      Nat.cast_le.mpr (twoLayerSubdiv_five_le_length_isCycle hm hc)
  exact ENat.toNat_le_toNat hegirth
    (egirth_eq_top.not.mpr (twoLayerSubdiv_not_isAcyclic hm))

/-- For `100 ≤ m`, `twoLayerSubdiv m` is triangle-free (`CliqueFree 3`). -/
theorem twoLayerSubdiv_cliqueFree_three {m : ℕ} (hm : 100 ≤ m) :
    (twoLayerSubdiv m).CliqueFree 3 := by
  intro s hs
  obtain ⟨u, w, hw, hlen⟩ := is3Clique_iff_exists_cycle_length_three.mp ⟨s, hs⟩
  have h5 := twoLayerSubdiv_five_le_length_isCycle hm hw
  omega

/-- For `100 ≤ m`, `twoLayerSubdiv m` contains no induced `4`-cycle. -/
theorem twoLayerSubdiv_isEmpty_cycleGraph_four {m : ℕ} (hm : 100 ≤ m) :
    IsEmpty (cycleGraph 4 ↪g twoLayerSubdiv m) := by
  refine ⟨fun f ↦ ?_⟩
  obtain ⟨v, p, hp, hlen⟩ := (cycleGraph_isContained_iff (by decide : 2 < 4)).mp ⟨f.toCopy⟩
  have h5 := twoLayerSubdiv_five_le_length_isCycle hm hp
  omega

end SubdividedGraph

end Papers.arxiv_2610_35274
