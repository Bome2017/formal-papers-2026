

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Hatem, Sara Mohamed, Isabel Müller,
   Daoud Siniora, "Cofinality of Regular Tournaments", arXiv:2605.04846,
   https://arxiv.org/abs/2605.04846. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_04846.Preliminaries

/-!
# Cofinality of Regular Tournaments

Formalization of Section 3 of Omar Hatem, Sara Mohamed, Isabel Müller, and Daoud Siniora,
*Cofinality of Regular Tournaments* (`arXiv:2605.04846`), proving that the class of finite regular
tournaments is cofinal in the class of all finite tournaments:

1. **Two-vertex regular extension (`Digraph.extendRegularByTwo`)**: extending a tournament `D` on
   `V` by two vertices `Sum.inr false` and `Sum.inr true` oriented relative to a vertex subset
   `A : Finset V` (`w → false`, `true → w` for `w ∈ A`; `false → w`, `w → true` for `w ∉ A`; and
   `true → false`) preserves the tournament property (`Digraph.IsTournament.extendRegularByTwo`),
   increases every old vertex's indegree and outdegree by `1`, and produces a regular tournament
   whenever `D` is regular and `2 * A.card + 1 = Fintype.card V`
   (`Digraph.IsRegularTournament.extendRegularByTwo`).
2. **Even-step enlargement**: every nonempty regular tournament embeds into a regular tournament
   with `2` more vertices (`Digraph.exists_embedding_regularTournament_card_add_two`), and by
   iteration (together with the circulant regular tournament `Digraph.circulantOddTournament` on
   `Fin m` in the empty-vertex case) every regular tournament of order `n` embeds into a regular
   tournament of any odd order `m ≥ n` (`Digraph.exists_embedding_regularTournament_of_odd_le`).
3. **Cofinality theorem**: by induction on vertex cardinality using deletion of a vertex `v`,
   reduction via arc reversal to `0 ≤ D.charge v`, odd-order enlargement of the subtournament on
   `V \ {v}` via `Digraph.exists_embedding_regularTournament_of_odd_le`, partitioning the complement
   into balancing set `B`, singleton `{s₀}`, and equal-size parts `X`, `Y`, and applying
   `Digraph.extendRegularByTwo`, every finite tournament embeds into a finite regular tournament
   (`Digraph.exists_embedding_regularTournament`).
4. **Concrete witnesses**: explicit `5`-vertex regular extension of `cycTournamentFinThree` and
   explicit embeddings of transitive tournaments `ofLinearOrder` on `Fin k` (including `Fin 3`)
   into `circulantOddTournament (2 * k + 1)`.

## Main declarations

- `Digraph.extendRegularByTwo`, `Digraph.extendRegularByTwoEmbedding`,
  `Digraph.IsTournament.extendRegularByTwo`, `Digraph.IsRegularTournament.extendRegularByTwo`,
  `Digraph.IsRegularTournament.extendRegularByTwo_degrees`
- `Digraph.exists_embedding_regularTournament_card_add_two`
- `Digraph.circulantOddTournament`, `Digraph.isRegularTournament_circulantOddTournament`
- `Digraph.exists_embedding_regularTournament_of_odd_le`
- `Digraph.exists_embedding_regularTournament`
- `Digraph.isRegularTournament_extendRegularByTwo_cycTournamentFinThree`,
  `Digraph.exists_embedding_circulantOddTournament_ofLinearOrder`,
  `Digraph.exists_embedding_circulantOddTournament_fin7_ofLinearOrder_fin3`

## Source correspondence

- `arxiv.tex`:
  - Section 3, two-vertex regular extension Lemma: `Digraph.extendRegularByTwo`,
    `Digraph.IsRegularTournament.extendRegularByTwo`,
    `Digraph.IsRegularTournament.extendRegularByTwo_degrees`,
    `Digraph.exists_embedding_regularTournament_card_add_two`.
  - Section 3, Corollary:
    `Digraph.circulantOddTournament`, `Digraph.isRegularTournament_circulantOddTournament`,
    `Digraph.exists_embedding_regularTournament_of_odd_le`.
  - Section 3, Main Cofinality Theorem: `Digraph.exists_embedding_regularTournament`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function

namespace Digraph

universe u

/-! ### 1. Two-Vertex Regular Extension -/

section ExtendRegularByTwo

variable {V : Type u}

/-- Extend a digraph `D` on `V` to `V ⊕ Bool` using a balancing subset `A : Finset V`: vertices in
`A` point into `Sum.inr false` and receive arcs from `Sum.inr true`, vertices outside `A` receive
arcs from `Sum.inr false` and point into `Sum.inr true`, and `Sum.inr true → Sum.inr false`. -/
def extendRegularByTwo (D : Digraph V) (A : Finset V) : Digraph (V ⊕ Bool) where
  Adj p q := match p, q with
    | .inl x, .inl y => D.Adj x y
    | .inl w, .inr false => w ∈ A
    | .inr false, .inl w => w ∉ A
    | .inr true, .inl w => w ∈ A
    | .inl w, .inr true => w ∉ A
    | .inr true, .inr false => True
    | .inr _, .inr _ => False

/-- Definitional unfolding of `Digraph.extendRegularByTwo`. -/
lemma extendRegularByTwo_def (D : Digraph V) (A : Finset V) :
    extendRegularByTwo D A =
      ⟨fun p q ↦ match p, q with
        | .inl x, .inl y => D.Adj x y
        | .inl w, .inr false => w ∈ A
        | .inr false, .inl w => w ∉ A
        | .inr true, .inl w => w ∈ A
        | .inl w, .inr true => w ∉ A
        | .inr true, .inr false => True
        | .inr _, .inr _ => False⟩ := rfl

/-- Adjacency between two original vertices in `extendRegularByTwo D A` agrees with `D`. -/
@[simp, grind =] theorem extendRegularByTwo_adj_inl_inl (D : Digraph V) (A : Finset V) (x y : V) :
    (extendRegularByTwo D A).Adj (.inl x) (.inl y) ↔ D.Adj x y := .rfl

/-- An original vertex `w` points into `Sum.inr false` iff `w ∈ A`. -/
@[simp, grind =] theorem extendRegularByTwo_adj_inl_inr_false (D : Digraph V) (A : Finset V)
    (w : V) : (extendRegularByTwo D A).Adj (.inl w) (.inr false) ↔ w ∈ A := .rfl

/-- `Sum.inr false` points into an original vertex `w` iff `w ∉ A`. -/
@[simp, grind =] theorem extendRegularByTwo_adj_inr_false_inl (D : Digraph V) (A : Finset V)
    (w : V) : (extendRegularByTwo D A).Adj (.inr false) (.inl w) ↔ w ∉ A := .rfl

/-- `Sum.inr true` points into an original vertex `w` iff `w ∈ A`. -/
@[simp, grind =] theorem extendRegularByTwo_adj_inr_true_inl (D : Digraph V) (A : Finset V)
    (w : V) : (extendRegularByTwo D A).Adj (.inr true) (.inl w) ↔ w ∈ A := .rfl

/-- An original vertex `w` points into `Sum.inr true` iff `w ∉ A`. -/
@[simp, grind =] theorem extendRegularByTwo_adj_inl_inr_true (D : Digraph V) (A : Finset V)
    (w : V) : (extendRegularByTwo D A).Adj (.inl w) (.inr true) ↔ w ∉ A := .rfl

/-- Among the two added vertices, the unique arc is `Sum.inr true → Sum.inr false`. -/
@[simp, grind =] theorem extendRegularByTwo_adj_inr_inr (D : Digraph V) (A : Finset V)
    (b₁ b₂ : Bool) :
    (extendRegularByTwo D A).Adj (.inr b₁) (.inr b₂) ↔ b₁ = true ∧ b₂ = false := by
  cases b₁ <;> cases b₂ <;> simp [extendRegularByTwo_def]

/-- Canonical embedding of `D` into `extendRegularByTwo D A` via `Sum.inl`. -/
def extendRegularByTwoEmbedding (D : Digraph V) (A : Finset V) :
    D.Embedding (extendRegularByTwo D A) where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := .rfl

/-- Evaluation of `extendRegularByTwoEmbedding`. -/
@[simp] theorem extendRegularByTwoEmbedding_apply (D : Digraph V) (A : Finset V) (v : V) :
    extendRegularByTwoEmbedding D A v = Sum.inl v := rfl

/-- Extending a tournament `D` by two vertices via `extendRegularByTwo D A` produces a tournament.
-/
theorem IsTournament.extendRegularByTwo {D : Digraph V} (hD : D.IsTournament) (A : Finset V) :
    (extendRegularByTwo D A).IsTournament := by
  rw [isTournament_iff_irrefl_antisymm_total_distinct]
  refine ⟨?_, ?_, ?_⟩
  · rintro (x | ⟨_ | _⟩) <;> simp [hD.isLoopless.not_adj_self]
  · rintro (x | b₁) (y | b₂) hxy hyx
    · exact hD.isOriented.not_adj_symm hxy hyx
    · cases b₂
      · exact hyx hxy
      · exact hxy hyx
    · cases b₁
      · exact hxy hyx
      · exact hyx hxy
    · rw [extendRegularByTwo_adj_inr_inr] at hxy hyx
      rcases hxy with ⟨rfl, rfl⟩
      exact Bool.false_ne_true hyx.1
  · rintro (x | ⟨_ | _⟩) (y | ⟨_ | _⟩) hne
    · exact hD.adj_or_adj (fun hxy ↦ hne (congrArg Sum.inl hxy))
    · by_cases hx : x ∈ A <;> simp [hx]
    · by_cases hx : x ∈ A <;> simp [hx]
    · by_cases hy : y ∈ A <;> simp [hy]
    · exact False.elim (hne rfl)
    · exact .inr (by simp)
    · by_cases hy : y ∈ A <;> simp [hy]
    · exact .inl (by simp)
    · exact False.elim (hne rfl)

/-- Every original vertex `w` gains exactly `1` incoming arc in `extendRegularByTwo D A`. -/
theorem extendRegularByTwo_inDegree_inl [Fintype V] (D : Digraph V) (A : Finset V) (w : V) :
    (extendRegularByTwo D A).inDegree (.inl w) = D.inDegree w + 1 := by
  classical
  rw [inDegree_eq_card_filter, inDegree_eq_card_filter]
  let b : Bool := decide (w ∈ A)
  have hfilter :
      (univ.filter fun u : V ⊕ Bool ↦ (extendRegularByTwo D A).Adj u (.inl w)) =
        insert (.inr b) ((univ.filter fun x : V ↦ D.Adj x w).map
          ⟨Sum.inl, Sum.inl_injective⟩) := by
    ext (x | ⟨_ | _⟩) <;> by_cases hw : w ∈ A <;> simp [b, hw]
  have hnot : Sum.inr b ∉
      (univ.filter fun x : V ↦ D.Adj x w).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    simp
  rw [hfilter, Finset.card_insert_of_notMem hnot, Finset.card_map]

/-- Every original vertex `w` gains exactly `1` outgoing arc in `extendRegularByTwo D A`. -/
theorem extendRegularByTwo_outDegree_inl [Fintype V] (D : Digraph V) (A : Finset V) (w : V) :
    (extendRegularByTwo D A).outDegree (.inl w) = D.outDegree w + 1 := by
  classical
  rw [outDegree_eq_card_filter, outDegree_eq_card_filter]
  let b : Bool := !decide (w ∈ A)
  have hfilter :
      (univ.filter fun u : V ⊕ Bool ↦ (extendRegularByTwo D A).Adj (.inl w) u) =
        insert (.inr b) ((univ.filter fun y : V ↦ D.Adj w y).map
          ⟨Sum.inl, Sum.inl_injective⟩) := by
    ext (y | ⟨_ | _⟩) <;> by_cases hw : w ∈ A <;> simp [b, hw]
  have hnot : Sum.inr b ∉
      (univ.filter fun y : V ↦ D.Adj w y).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    simp
  rw [hfilter, Finset.card_insert_of_notMem hnot, Finset.card_map]

/-- In `extendRegularByTwo D A`, `Sum.inr false` has indegree `A.card + 1`. -/
theorem extendRegularByTwo_inDegree_inr_false [Fintype V] (D : Digraph V) (A : Finset V) :
    (extendRegularByTwo D A).inDegree (.inr false) = A.card + 1 := by
  classical
  rw [inDegree_eq_card_filter]
  have hfilter :
      (univ.filter fun u : V ⊕ Bool ↦ (extendRegularByTwo D A).Adj u (.inr false)) =
        insert (.inr true) (A.map ⟨Sum.inl, Sum.inl_injective⟩) := by
    ext (w | ⟨_ | _⟩) <;> simp
  have hnot : Sum.inr true ∉ A.map ⟨Sum.inl, Sum.inl_injective⟩ := by simp
  rw [hfilter, Finset.card_insert_of_notMem hnot, Finset.card_map]

/-- In `extendRegularByTwo D A`, `Sum.inr false` has outdegree `Fintype.card V - A.card`. -/
theorem extendRegularByTwo_outDegree_inr_false [Fintype V] (D : Digraph V) (A : Finset V) :
    (extendRegularByTwo D A).outDegree (.inr false) = Fintype.card V - A.card := by
  classical
  rw [outDegree_eq_card_filter]
  have hfilter :
      (univ.filter fun u : V ⊕ Bool ↦ (extendRegularByTwo D A).Adj (.inr false) u) =
        (univ \ A).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext (w | ⟨_ | _⟩) <;> simp
  rw [hfilter, Finset.card_map, Finset.card_sdiff_of_subset (Finset.subset_univ A),
    Finset.card_univ]

/-- In `extendRegularByTwo D A`, `Sum.inr true` has indegree `Fintype.card V - A.card`. -/
theorem extendRegularByTwo_inDegree_inr_true [Fintype V] (D : Digraph V) (A : Finset V) :
    (extendRegularByTwo D A).inDegree (.inr true) = Fintype.card V - A.card := by
  classical
  rw [inDegree_eq_card_filter]
  have hfilter :
      (univ.filter fun u : V ⊕ Bool ↦ (extendRegularByTwo D A).Adj u (.inr true)) =
        (univ \ A).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext (w | ⟨_ | _⟩) <;> simp
  rw [hfilter, Finset.card_map, Finset.card_sdiff_of_subset (Finset.subset_univ A),
    Finset.card_univ]

/-- In `extendRegularByTwo D A`, `Sum.inr true` has outdegree `A.card + 1`. -/
theorem extendRegularByTwo_outDegree_inr_true [Fintype V] (D : Digraph V) (A : Finset V) :
    (extendRegularByTwo D A).outDegree (.inr true) = A.card + 1 := by
  classical
  rw [outDegree_eq_card_filter]
  have hfilter :
      (univ.filter fun u : V ⊕ Bool ↦ (extendRegularByTwo D A).Adj (.inr true) u) =
        insert (.inr false) (A.map ⟨Sum.inl, Sum.inl_injective⟩) := by
    ext (w | ⟨_ | _⟩) <;> simp
  have hnot : Sum.inr false ∉ A.map ⟨Sum.inl, Sum.inl_injective⟩ := by simp
  rw [hfilter, Finset.card_insert_of_notMem hnot, Finset.card_map]

/-- If `D` is a regular tournament on `V` and `2 * A.card + 1 = Fintype.card V`, then
`extendRegularByTwo D A` is a regular tournament on `V ⊕ Bool`. -/
theorem IsRegularTournament.extendRegularByTwo [Fintype V] {D : Digraph V}
    (hD : D.IsRegularTournament) {A : Finset V} (hA : 2 * A.card + 1 = Fintype.card V) :
    (extendRegularByTwo D A).IsRegularTournament := by
  rw [isRegularTournament_iff]
  refine ⟨hD.isTournament.extendRegularByTwo A, fun p ↦ ?_⟩
  rcases p with w | ⟨_ | _⟩
  · rw [extendRegularByTwo_inDegree_inl, extendRegularByTwo_outDegree_inl,
      hD.inDegree_eq_outDegree w]
  · rw [extendRegularByTwo_inDegree_inr_false, extendRegularByTwo_outDegree_inr_false]
    omega
  · rw [extendRegularByTwo_inDegree_inr_true, extendRegularByTwo_outDegree_inr_true]
    omega

/-- In `extendRegularByTwo D A` over a `(2 * k + 1)`-vertex regular tournament with `A.card = k`,
every vertex has both indegree and outdegree equal to `k + 1`. -/
theorem IsRegularTournament.extendRegularByTwo_degrees [Fintype V] {D : Digraph V}
    (hD : D.IsRegularTournament) {A : Finset V} {k : ℕ}
    (hcard : Fintype.card V = 2 * k + 1) (hA : A.card = k) (p : V ⊕ Bool) :
    (Digraph.extendRegularByTwo D A).inDegree p = k + 1 ∧
      (Digraph.extendRegularByTwo D A).outDegree p = k + 1 := by
  rcases p with w | ⟨_ | _⟩
  · have hin : D.inDegree w = k := by
      have hm := hD.two_mul_inDegree w
      omega
    have hout : D.outDegree w = k := by
      have hm := hD.two_mul_outDegree w
      omega
    rw [extendRegularByTwo_inDegree_inl, extendRegularByTwo_outDegree_inl, hin, hout]
    exact ⟨rfl, rfl⟩
  · rw [extendRegularByTwo_inDegree_inr_false, extendRegularByTwo_outDegree_inr_false]
    omega
  · rw [extendRegularByTwo_inDegree_inr_true, extendRegularByTwo_outDegree_inr_true]
    omega

end ExtendRegularByTwo

/-! ### 2. Enlarging Regular Tournaments by Two and to Larger Odd Orders -/

section Enlargement

/-- Every nonempty finite regular tournament embeds into a regular tournament with `2` more
vertices. -/
theorem exists_embedding_regularTournament_card_add_two {V : Type u} [Fintype V] [Nonempty V]
    {D : Digraph V} (hD : D.IsRegularTournament) :
    ∃ (W : Type u) (_ : Fintype W) (R : Digraph W),
      R.IsRegularTournament ∧ Fintype.card W = Fintype.card V + 2 ∧ Nonempty (D.Embedding R) := by
  classical
  obtain ⟨v⟩ := ‹Nonempty V›
  let k : ℕ := D.inDegree v
  have hmul : 2 * k = Fintype.card V - 1 := hD.two_mul_inDegree v
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  have hcard : Fintype.card V = 2 * k + 1 := by omega
  have herase : #(Finset.univ.erase v) = 2 * k := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]
    omega
  obtain ⟨Y, hYsub, hYcard⟩ :=
    Finset.exists_subset_card_eq (s := Finset.univ.erase v) (n := k) (by omega)
  refine ⟨V ⊕ Bool, inferInstance, extendRegularByTwo D Y, ?_, ?_, ?_⟩
  · exact hD.extendRegularByTwo (by omega)
  · simp [Fintype.card_sum, Fintype.card_bool]
  · exact ⟨extendRegularByTwoEmbedding D Y⟩

/-- The circulant regular tournament on `Fin m`: for `m = 2k + 1`, `i → j` when the cyclic step
`(j - i) mod m` lies in `{1, ..., k}`. -/
def circulantOddTournament (m : ℕ) : Digraph (Fin m) where
  Adj i j := 1 ≤ (j.1 + m - i.1) % m ∧ (j.1 + m - i.1) % m ≤ m / 2

/-- Definitional unfolding of `Digraph.circulantOddTournament`. -/
lemma circulantOddTournament_def (m : ℕ) :
    circulantOddTournament m =
      ⟨fun i j ↦ 1 ≤ (j.1 + m - i.1) % m ∧ (j.1 + m - i.1) % m ≤ m / 2⟩ := rfl

/-- Adjacency characterization for `Digraph.circulantOddTournament`. -/
@[simp, grind =] theorem circulantOddTournament_adj (m : ℕ) (i j : Fin m) :
    (circulantOddTournament m).Adj i j ↔
      1 ≤ (j.1 + m - i.1) % m ∧ (j.1 + m - i.1) % m ≤ m / 2 := .rfl

private lemma circulantOddTournament_step_add {m : ℕ} {i j : Fin m} (hne : i ≠ j) :
    (j.1 + m - i.1) % m + (i.1 + m - j.1) % m = m ∧
      1 ≤ (j.1 + m - i.1) % m ∧ 1 ≤ (i.1 + m - j.1) % m := by
  have hval : i.1 ≠ j.1 := fun h ↦ hne (Fin.ext h)
  rcases lt_or_gt_of_ne hval with hij | hji
  · have h1 : (j.1 + m - i.1) % m = j.1 - i.1 := by
      have heq : j.1 + m - i.1 = (j.1 - i.1) + m := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : (i.1 + m - j.1) % m = i.1 + m - j.1 :=
      Nat.mod_eq_of_lt (by omega)
    omega
  · have h1 : (j.1 + m - i.1) % m = j.1 + m - i.1 :=
      Nat.mod_eq_of_lt (by omega)
    have h2 : (i.1 + m - j.1) % m = i.1 - j.1 := by
      have heq : i.1 + m - j.1 = (i.1 - j.1) + m := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

/-- For any odd `m`, `circulantOddTournament m` is a tournament on `Fin m`. -/
theorem isTournament_circulantOddTournament {m : ℕ} (hm : Odd m) :
    (circulantOddTournament m).IsTournament := by
  rcases hm with ⟨k, rfl⟩
  have hhalf : (2 * k + 1) / 2 = k := by omega
  rw [isTournament_iff_irrefl_antisymm_total_distinct]
  refine ⟨?_, ?_, ?_⟩
  · intro i h
    rw [circulantOddTournament_adj] at h
    have hzero : (i.1 + (2 * k + 1) - i.1) % (2 * k + 1) = 0 := by
      have heq : i.1 + (2 * k + 1) - i.1 = 2 * k + 1 := by omega
      rw [heq, Nat.mod_self]
    omega
  · intro i j hij hji
    have hne : i ≠ j := by
      intro heq
      subst heq
      rw [circulantOddTournament_adj] at hij
      have heq' : i.1 + (2 * k + 1) - i.1 = 2 * k + 1 := by omega
      rw [heq', Nat.mod_self] at hij
      omega
    obtain ⟨hsum, _, _⟩ := circulantOddTournament_step_add hne
    rw [circulantOddTournament_adj] at hij hji
    omega
  · intro i j hne
    obtain ⟨hsum, hd1, hd2⟩ := circulantOddTournament_step_add hne
    rw [circulantOddTournament_adj, circulantOddTournament_adj, hhalf]
    omega

private lemma circulantOddTournament_out_step {k : ℕ} (i : Fin (2 * k + 1)) (t : Fin k) :
    (((i.1 + (t.1 + 1)) % (2 * k + 1)) + (2 * k + 1) - i.1) % (2 * k + 1) = t.1 + 1 := by
  have hi := i.isLt
  have ht := t.isLt
  by_cases hwrap : i.1 + (t.1 + 1) < 2 * k + 1
  · rw [Nat.mod_eq_of_lt hwrap]
    have heq : i.1 + (t.1 + 1) + (2 * k + 1) - i.1 = (t.1 + 1) + (2 * k + 1) := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · have hmod1 : (i.1 + (t.1 + 1)) % (2 * k + 1) = i.1 + (t.1 + 1) - (2 * k + 1) := by
      have heq1 : i.1 + (t.1 + 1) = (i.1 + (t.1 + 1) - (2 * k + 1)) + (2 * k + 1) := by omega
      conv_lhs => rw [heq1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod1]
    have heq2 : i.1 + (t.1 + 1) - (2 * k + 1) + (2 * k + 1) - i.1 = t.1 + 1 := by omega
    rw [heq2, Nat.mod_eq_of_lt (by omega)]

/-- Every vertex of `circulantOddTournament m` for odd `m` has outdegree `m / 2`. -/
theorem circulantOddTournament_outDegree {m : ℕ} (hm : Odd m) (i : Fin m) :
    (circulantOddTournament m).outDegree i = m / 2 := by
  classical
  rcases hm with ⟨k, rfl⟩
  have hhalf : (2 * k + 1) / 2 = k := by omega
  rw [outDegree_eq_card_filter, hhalf]
  conv_rhs => rw [← Fintype.card_fin k, ← Finset.card_univ]
  refine (Finset.card_bij
    (fun t _ ↦ ⟨(i.1 + (t.1 + 1)) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩)
    (fun t _ ↦ ?_) (fun t₁ _ t₂ _ h ↦ ?_) (fun j hj ↦ ?_)).symm
  · rw [Finset.mem_filter, circulantOddTournament_adj, hhalf]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [circulantOddTournament_out_step i t]
    exact ⟨Nat.succ_pos _, Nat.succ_le_of_lt t.isLt⟩
  · have h1 := circulantOddTournament_out_step i t₁
    have h2 := circulantOddTournament_out_step i t₂
    have hval : ((i.1 + (t₁.1 + 1)) % (2 * k + 1)) = ((i.1 + (t₂.1 + 1)) % (2 * k + 1)) :=
      congrArg Fin.val h
    rw [hval] at h1
    exact Fin.ext (by omega)
  · rw [Finset.mem_filter, circulantOddTournament_adj, hhalf] at hj
    rcases hj with ⟨_, hlo, hhi⟩
    let d : ℕ := (j.1 + (2 * k + 1) - i.1) % (2 * k + 1)
    refine ⟨⟨d - 1, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
    dsimp only
    have hi := i.isLt
    have hjlt := j.isLt
    have hsub : d - 1 + 1 = d := by omega
    rw [hsub]
    rcases lt_or_ge j.1 i.1 with hji | hij
    · have hd : d = j.1 + (2 * k + 1) - i.1 := Nat.mod_eq_of_lt (by omega)
      rw [hd]
      have heq : i.1 + (j.1 + (2 * k + 1) - i.1) = j.1 + (2 * k + 1) := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hjlt]
    · have hd : d = j.1 - i.1 := by
        have heq : j.1 + (2 * k + 1) - i.1 = (j.1 - i.1) + (2 * k + 1) := by omega
        change (j.1 + (2 * k + 1) - i.1) % (2 * k + 1) = j.1 - i.1
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hd]
      have heq : i.1 + (j.1 - i.1) = j.1 := by omega
      rw [heq, Nat.mod_eq_of_lt hjlt]

/-- Every vertex of `circulantOddTournament m` for odd `m` has indegree `m / 2`. -/
theorem circulantOddTournament_inDegree {m : ℕ} (hm : Odd m) (i : Fin m) :
    (circulantOddTournament m).inDegree i = m / 2 := by
  have hsum := (isTournament_circulantOddTournament hm).outDegree_add_inDegree i
  have hout := circulantOddTournament_outDegree hm i
  rcases hm with ⟨k, rfl⟩
  rw [Fintype.card_fin] at hsum
  omega

/-- For any odd `m`, `circulantOddTournament m` is a regular tournament on `Fin m`. -/
theorem isRegularTournament_circulantOddTournament {m : ℕ} (hm : Odd m) :
    (circulantOddTournament m).IsRegularTournament := by
  rw [isRegularTournament_iff]
  refine ⟨isTournament_circulantOddTournament hm, fun i ↦ ?_⟩
  rw [circulantOddTournament_inDegree hm i, circulantOddTournament_outDegree hm i]

private lemma exists_embedding_regularTournament_card_add_two_mul :
    ∀ (r : ℕ) {V : Type u} [Fintype V] [Nonempty V] {D : Digraph V},
      D.IsRegularTournament →
      ∃ (W : Type u) (_ : Fintype W) (R : Digraph W),
        R.IsRegularTournament ∧ Fintype.card W = Fintype.card V + 2 * r ∧
          Nonempty (D.Embedding R)
  | 0, V, _, _, D, hD =>
    ⟨V, inferInstance, D, hD, by simp, ⟨RelEmbedding.refl D.Adj⟩⟩
  | r + 1, V, _, _, D, hD => by
    obtain ⟨W₁, hF₁, R₁, hR₁, hcard₁, ⟨e₁⟩⟩ :=
      exists_embedding_regularTournament_card_add_two hD
    have hne₁ : Nonempty W₁ := ⟨e₁ (Classical.arbitrary V)⟩
    obtain ⟨W₂, hF₂, R₂, hR₂, hcard₂, ⟨e₂⟩⟩ :=
      exists_embedding_regularTournament_card_add_two_mul r hR₁
    exact ⟨W₂, hF₂, R₂, hR₂, by omega, ⟨e₁.trans e₂⟩⟩

/-- Every finite regular tournament of order `n` embeds into a regular tournament of any odd order
`m ≥ n`. -/
theorem exists_embedding_regularTournament_of_odd_le {V : Type u} [Fintype V] {D : Digraph V}
    (hD : D.IsRegularTournament) {m : ℕ} (hm : Odd m) (hle : Fintype.card V ≤ m) :
    ∃ (W : Type u) (_ : Fintype W) (R : Digraph W),
      R.IsRegularTournament ∧ Fintype.card W = m ∧ Nonempty (D.Embedding R) := by
  by_cases hne : Nonempty V
  · have hoddV : Odd (Fintype.card V) := hD.odd_card
    obtain ⟨k, hk⟩ := hoddV
    obtain ⟨l, hl⟩ := hm
    have hkl : k ≤ l := by omega
    obtain ⟨W, hF, R, hR, hcard, hemb⟩ :=
      exists_embedding_regularTournament_card_add_two_mul (l - k) hD
    exact ⟨W, hF, R, hR, by omega, hemb⟩
  · rw [not_nonempty_iff] at hne
    let e : V ⊕ Fin m ≃ Fin m :=
      { toFun := fun p ↦ match p with
          | .inl x => IsEmpty.elim hne x
          | .inr i => i
        invFun := Sum.inr
        left_inv := fun p ↦ match p with
          | .inl x => IsEmpty.elim hne x
          | .inr _ => rfl
        right_inv := fun _ ↦ rfl }
    let R : Digraph (V ⊕ Fin m) := ⟨fun p q ↦ (circulantOddTournament m).Adj (e p) (e q)⟩
    let φ : R.Iso (circulantOddTournament m) :=
      { toEquiv := e
        map_rel_iff' := .rfl }
    have hR : R.IsRegularTournament :=
      φ.isRegularTournament_iff.mpr (isRegularTournament_circulantOddTournament hm)
    have hcard : Fintype.card (V ⊕ Fin m) = m := by
      simp [Fintype.card_sum, Fintype.card_fin]
    let ι : D.Embedding R :=
      { toFun := Sum.inl
        inj' := Sum.inl_injective
        map_rel_iff' := fun {a} ↦ IsEmpty.elim hne a }
    exact ⟨V ⊕ Fin m, inferInstance, R, hR, hcard, ⟨ι⟩⟩

end Enlargement

/-! ### 3. Cofinality of Regular Tournaments -/

section Cofinality

private lemma exists_embedding_regularTournament_step {n : ℕ}
    (ih : ∀ {U : Type u} [Fintype U] {E : Digraph U},
      Fintype.card U = n → E.IsTournament →
      ∃ (W : Type u) (_ : Fintype W) (R : Digraph W),
        R.IsRegularTournament ∧ Nonempty (E.Embedding R))
    {V : Type u} [Fintype V] {D : Digraph V} (hcard : Fintype.card V = n + 1)
    (hD : D.IsTournament) (v : V) (hch : 0 ≤ D.charge v) :
    ∃ (W : Type u) (_ : Fintype W) (R : Digraph W),
      R.IsRegularTournament ∧ Nonempty (D.Embedding R) := by
  classical
  let m : ℕ := (D.charge v).toNat
  have hm_int : (m : ℤ) = D.charge v := Int.toNat_of_nonneg hch
  have hsum_deg : D.outDegree v + D.inDegree v = n := by
    have hdeg := hD.outDegree_add_inDegree v
    omega
  have hm_eq : (D.inDegree v : ℤ) - (D.outDegree v : ℤ) = (m : ℤ) := by
    rw [← charge_def, hm_int]
  have hin_eq : D.inDegree v = D.outDegree v + m := by omega
  have hn_eq : n = 2 * D.outDegree v + m := by omega
  let P : Set V := {x : V | x ≠ v}
  let D' : Digraph P := D.induce P
  have hD' : D'.IsTournament := hD.induce P
  have hcardP : Fintype.card P = n := by
    change Fintype.card {x : V // x ≠ v} = n
    rw [Fintype.card_subtype (fun x : V ↦ x ≠ v),
      show (univ.filter fun x : V ↦ x ≠ v) = univ.erase v by ext x; simp [and_comm],
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]
    omega
  obtain ⟨W₀, _, R₀, hR₀, ⟨ι₀⟩⟩ := ih hcardP hD'
  let K : ℕ := max (Fintype.card W₀) (n + m)
  let M : ℕ := 2 * K + 1
  have hM_odd : Odd M := ⟨K, rfl⟩
  have hM_le : Fintype.card W₀ ≤ M := by omega
  obtain ⟨W, _, R, hR, hWcard, ⟨ι₁⟩⟩ :=
    exists_embedding_regularTournament_of_odd_le hR₀ hM_odd hM_le
  let ι : D'.Embedding R := ι₀.trans ι₁
  let Win : Finset W := (Finset.univ.filter fun x : P ↦ D.Adj x.1 v).image ι
  let Vimg : Finset W := Finset.univ.image ι
  let S : Finset W := Finset.univ \ Vimg
  have hWin_sub : Win ⊆ Vimg := Finset.image_subset_image (Finset.filter_subset _ _)
  have hVimg_card : Vimg.card = n := by
    rw [Finset.card_image_of_injective _ ι.injective, Finset.card_univ, hcardP]
  have hWin_card : Win.card = D.inDegree v := by
    rw [Finset.card_image_of_injective _ ι.injective, D.inDegree_eq_card_filter v]
    refine Finset.card_bij (fun x _ ↦ x.1) (fun x hx ↦ ?_) (fun x y _ _ h ↦ Subtype.ext h)
      (fun u hu ↦ ?_)
    · rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, hx.2⟩
    · rw [Finset.mem_filter] at hu
      have hne : u ≠ v := hD.isLoopless.ne_of_adj hu.2
      exact ⟨⟨u, hne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.2⟩, rfl⟩
  have hS_card : S.card = M - n := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ Vimg), Finset.card_univ, hWcard,
      hVimg_card]
  have hS_ge_m : m ≤ S.card := by omega
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hS_ge_m
  let k : ℕ := K - (D.outDegree v + m)
  have hSB_card : (S \ B).card = 2 * k + 1 := by
    rw [Finset.card_sdiff_of_subset hBsub]
    omega
  have hSB_ne : (S \ B).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨s₀, hs₀⟩ := hSB_ne
  have hSB_erase : ((S \ B).erase s₀).card = 2 * k := by
    rw [Finset.card_erase_of_mem hs₀]
    omega
  obtain ⟨X, hXsub, hXcard⟩ :=
    Finset.exists_subset_card_eq (s := (S \ B).erase s₀) (n := k) (by omega)
  have hXS : X ⊆ S := hXsub.trans ((Finset.erase_subset _ _).trans Finset.sdiff_subset)
  have hdisj_Win_X : Disjoint Win X := by
    rw [Finset.disjoint_left]
    intro w hwWin hwX
    have hwV : w ∈ Vimg := hWin_sub hwWin
    have hwS : w ∈ S := hXS hwX
    exact (Finset.mem_sdiff.mp hwS).2 hwV
  let A : Finset W := Win ∪ X
  have hA_card : 2 * A.card + 1 = Fintype.card W := by
    rw [Finset.card_union_of_disjoint hdisj_Win_X, hWin_card, hXcard, hWcard]
    omega
  have hR_ext : (extendRegularByTwo R A).IsRegularTournament := hR.extendRegularByTwo hA_card
  have hι_notMem_X : ∀ x : P, ι x ∉ X := by
    intro x hx
    have hxS : ι x ∈ S := hXS hx
    exact (Finset.mem_sdiff.mp hxS).2 (Finset.mem_image_of_mem _ (Finset.mem_univ x))
  have hι_mem_Win_iff : ∀ x : P, ι x ∈ Win ↔ D.Adj x.1 v := by
    intro x
    refine ⟨fun hx ↦ ?_,
      fun hx ↦ Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)⟩
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_filter] at hy
    exact ι.injective hyx ▸ hy.2
  let f : V → W ⊕ Bool := fun x ↦ if hx : x = v then .inr false else .inl (ι ⟨x, hx⟩)
  have hf_v : f v = .inr false := by simp [f]
  have hf_ne : ∀ {x : V} (hx : x ≠ v), f x = .inl (ι ⟨x, hx⟩) := by
    intro x hx
    simp [f, hx]
  have hf_inj : Injective f := by
    intro x y hxy
    by_cases hx : x = v <;> by_cases hy : y = v
    · exact hx.trans hy.symm
    · rw [hx, hf_v, hf_ne hy] at hxy
      exact False.elim (Sum.inr_ne_inl hxy)
    · rw [hy, hf_ne hx, hf_v] at hxy
      exact False.elim (Sum.inl_ne_inr hxy)
    · rw [hf_ne hx, hf_ne hy] at hxy
      exact congrArg Subtype.val (ι.injective (Sum.inl.inj hxy))
  have hf_map : ∀ {x y : V}, (extendRegularByTwo R A).Adj (f x) (f y) ↔ D.Adj x y := by
    intro x y
    by_cases hx : x = v <;> by_cases hy : y = v
    · rw [hx, hy, hf_v, extendRegularByTwo_adj_inr_inr]
      exact iff_of_false (fun h ↦ Bool.false_ne_true h.1) (hD.isLoopless.not_adj_self v)
    · subst hx
      rw [hf_v, hf_ne hy, extendRegularByTwo_adj_inr_false_inl]
      have hmem : ι ⟨y, hy⟩ ∈ A ↔ D.Adj y x := by
        simp only [A, Finset.mem_union, hι_notMem_X, or_false, hι_mem_Win_iff]
      rw [hmem]
      exact (hD.adj_iff_not_adj (Ne.symm hy)).symm
    · subst hy
      rw [hf_ne hx, hf_v, extendRegularByTwo_adj_inl_inr_false]
      simp only [A, Finset.mem_union, hι_notMem_X, or_false, hι_mem_Win_iff]
    · rw [hf_ne hx, hf_ne hy, extendRegularByTwo_adj_inl_inl]
      rw [ι.map_rel_iff]
      exact induce_adj
  let emb : D.Embedding (extendRegularByTwo R A) :=
    { toFun := f
      inj' := hf_inj
      map_rel_iff' := hf_map }
  exact ⟨W ⊕ Bool, inferInstance, extendRegularByTwo R A, hR_ext, ⟨emb⟩⟩

private lemma exists_embedding_regularTournament_of_card (n : ℕ) :
    ∀ {V : Type u} [Fintype V] {D : Digraph V},
      Fintype.card V = n → D.IsTournament →
      ∃ (W : Type u) (_ : Fintype W) (R : Digraph W),
        R.IsRegularTournament ∧ Nonempty (D.Embedding R) := by
  induction n with
  | zero =>
    intro V _ D hcard _
    have hEmpty : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
    have hSub : Subsingleton (V ⊕ Unit) :=
      ⟨fun a b ↦ match a, b with
        | .inl x, _ => IsEmpty.elim hEmpty x
        | _, .inl y => IsEmpty.elim hEmpty y
        | .inr (), .inr () => rfl⟩
    have hTour : (⊥ : Digraph (V ⊕ Unit)).IsTournament := by
      rw [isTournament_iff_isLoopless_and_forall_ne, isLoopless_iff]
      exact ⟨fun p h ↦ h, fun a b hne ↦ False.elim (hne (Subsingleton.elim a b))⟩
    have hReg : (⊥ : Digraph (V ⊕ Unit)).IsRegularTournament := by
      rw [isRegularTournament_iff]
      exact ⟨hTour, fun p ↦ by simp⟩
    let emb : D.Embedding (⊥ : Digraph (V ⊕ Unit)) :=
      { toFun := Sum.inl
        inj' := Sum.inl_injective
        map_rel_iff' := fun {a} ↦ IsEmpty.elim hEmpty a }
    exact ⟨V ⊕ Unit, inferInstance, ⊥, hReg, ⟨emb⟩⟩
  | succ n ih =>
    intro V _ D hcard hD
    obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    by_cases hch : 0 ≤ D.charge v
    · exact exists_embedding_regularTournament_step ih hcard hD v hch
    · have hch_rev : 0 ≤ D.reverse.charge v := by
        rw [charge_reverse]
        omega
      obtain ⟨W, hFW, R, hR, ⟨ι⟩⟩ := exists_embedding_regularTournament_step
        ih hcard (isTournament_reverse_iff.mpr hD) v hch_rev
      have hι' : ∀ {a b : V}, R.reverse.Adj (ι a) (ι b) ↔ D.Adj a b := by
        intro a b
        rw [reverse_adj, ι.map_rel_iff, reverse_adj]
      let ι' : D.Embedding R.reverse :=
        { toFun := ι
          inj' := ι.injective
          map_rel_iff' := hι' }
      exact ⟨W, hFW, R.reverse, isRegularTournament_reverse_iff.mpr hR, ⟨ι'⟩⟩

/-- **Cofinality of regular tournaments**: every tournament on a finite vertex type `[Finite V]`
embeds as an induced subtournament of some finite regular tournament. -/
theorem exists_embedding_regularTournament {V : Type u} [Finite V] {D : Digraph V}
    (hD : D.IsTournament) :
    ∃ (W : Type u) (_ : Fintype W) (R : Digraph W),
      R.IsRegularTournament ∧ Nonempty (D.Embedding R) := by
  cases nonempty_fintype V
  exact exists_embedding_regularTournament_of_card (Fintype.card V) rfl hD

end Cofinality

/-! ### 4. Concrete Witnesses -/

section Witnesses

/-- Extending `cycTournamentFinThree` by two vertices via `extendRegularByTwo` with `{2}` yields
a regular tournament on `5` vertices containing `cycTournamentFinThree`. -/
theorem isRegularTournament_extendRegularByTwo_cycTournamentFinThree :
    (extendRegularByTwo cycTournamentFinThree {2}).IsRegularTournament ∧
      Fintype.card (Fin 3 ⊕ Bool) = 5 ∧
      Nonempty (cycTournamentFinThree.Embedding (extendRegularByTwo cycTournamentFinThree {2})) :=
  ⟨isRegularTournament_cycTournamentFinThree.extendRegularByTwo (by decide),
    by simp [Fintype.card_sum, Fintype.card_bool],
    ⟨extendRegularByTwoEmbedding cycTournamentFinThree {2}⟩⟩

/-- Every finite transitive tournament `ofLinearOrder` on `Fin k` embeds into the regular
`(2 * k + 1)`-vertex circulant tournament `circulantOddTournament (2 * k + 1)`. -/
theorem exists_embedding_circulantOddTournament_ofLinearOrder (k : ℕ) :
    Nonempty ((ofLinearOrder (inferInstance : LinearOrder (Fin k))).Embedding
      (circulantOddTournament (2 * k + 1))) ∧
      (circulantOddTournament (2 * k + 1)).IsRegularTournament := by
  refine ⟨⟨{
    toFun := Fin.castLE (by omega)
    inj' := Fin.castLE_injective _
    map_rel_iff' := ?_ }⟩, isRegularTournament_circulantOddTournament ⟨k, rfl⟩⟩
  intro a b
  rw [circulantOddTournament_adj, ofLinearOrder_adj]
  change (1 ≤ (b.1 + (2 * k + 1) - a.1) % (2 * k + 1) ∧
      (b.1 + (2 * k + 1) - a.1) % (2 * k + 1) ≤ (2 * k + 1) / 2) ↔ a.1 < b.1
  have ha := a.isLt
  have hb := b.isLt
  have hhalf : (2 * k + 1) / 2 = k := by omega
  rw [hhalf]
  rcases lt_trichotomy a.1 b.1 with hab | heq | hba
  · have hmod : (b.1 + (2 * k + 1) - a.1) % (2 * k + 1) = b.1 - a.1 := by
      have heq1 : b.1 + (2 * k + 1) - a.1 = (b.1 - a.1) + (2 * k + 1) := by omega
      rw [heq1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  · have hmod : (b.1 + (2 * k + 1) - a.1) % (2 * k + 1) = 0 := by
      have heq1 : b.1 + (2 * k + 1) - a.1 = 2 * k + 1 := by omega
      rw [heq1, Nat.mod_self]
    rw [hmod]
    exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  · have hmod : (b.1 + (2 * k + 1) - a.1) % (2 * k + 1) = b.1 + (2 * k + 1) - a.1 :=
      Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩

/-- The non-regular transitive `3`-tournament `ofLinearOrder` on `Fin 3` embeds into the
`7`-vertex regular tournament `circulantOddTournament 7`. -/
theorem exists_embedding_circulantOddTournament_fin7_ofLinearOrder_fin3 :
    ¬ (ofLinearOrder (inferInstance : LinearOrder (Fin 3))).IsRegularTournament ∧
      (circulantOddTournament 7).IsRegularTournament ∧
      Nonempty ((ofLinearOrder (inferInstance : LinearOrder (Fin 3))).Embedding
        (circulantOddTournament 7)) :=
  ⟨not_isRegularTournament_ofLinearOrder_fin3,
    (exists_embedding_circulantOddTournament_ofLinearOrder 3).2,
    (exists_embedding_circulantOddTournament_ofLinearOrder 3).1⟩

end Witnesses

end Digraph
