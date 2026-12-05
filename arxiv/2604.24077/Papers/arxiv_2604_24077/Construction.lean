/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongzhang Chen, Jianxi Li, Yongtao Li, Lele
   Liu, Bo Ning, "An exponentially small gap of the Perron vector on independent sets",
   arXiv:2604.24077, https://arxiv.org/abs/2604.24077. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.PerronVector

import Mathlib.Tactic.FinCases

/-!
# Barbell-Path Graph Construction `G(m, ℓ, k)` and Basic Spectral Bounds

This module formalizes the barbell-path graph construction `barbellPathGraph m t k` (with
connecting path of order `t`, specializing at `t = 2 * ℓ` to `barbellGraph m ℓ k` for `G(m, ℓ, k)`
and at `t = 2 * ℓ + ε` to the odd-path variant) from Section 1.2 (`defn-construction`) and
Section 4.3 of Chen–Li–Li–Liu–Ning (arXiv:2604.24077), under standard Lean axioms:

1. **Vertex type (`BarbellVert`)**: four-part vertex type (`sa`, `ya`, `path`, `clique`),
   equivalence with `Fin m ⊕ Fin m ⊕ Fin t ⊕ Fin k`, `Fintype` instance, cardinality `2m + t + k`,
   and sum decomposition `sum_barbellVert`.
2. **Graph definition & adjacency API (`barbellPathGraph`, `barbellGraph`)**: complete bipartite
   `K_{m,m}` between `sa` and `ya`, bridge `(ya 0, path 0)`, path `P_t`, bridge
   `(path (t - 1), clique 0)`, and clique `K_k`, together with `DecidableRel`, `_def`,
   `barbellPathGraph_adj_iff`, and complete `@[simp]` constructor-pair adjacency lemmas.
3. **Neighborhoods, degrees & neighbor sums**: exact `neighborFinset`, `degree`, and
   neighbor-sum formulas for every vertex constructor case (`sa`, `ya 0`, `ya i`, `path 0`,
   interior `path i`, `path (t - 1)`, `clique 0`, `clique j`).
4. **Automorphisms & Perron symmetry**: swap automorphisms `swapSaIso`, `swapYaIso`,
   `swapCliqueIso` and Perron coordinate equalities `perronVector_sa_eq`, `perronVector_ya_eq`,
   `perronVector_clique_eq`.
5. **Global properties & spectral radius bounds**: connectivity, non-regularity, chromatic number
   `χ = k` (`3 ≤ k`), independent set `barbellIndepSet` (`S_A ∪ S_path`), and `m < λ < m + 1`.
-/

public section

namespace Papers.arxiv_2604_24077

open SimpleGraph

/-! ### 1. Vertex Type `BarbellVert` and Cardinality -/

/-- Vertex type for the barbell-path graph `barbellPathGraph m t k` with `m`-vertex parts
`sa` and `ya` of `K_{m,m}`, a `t`-vertex connecting path `path`, and a `k`-vertex clique `clique`.
-/
inductive BarbellVert (m t k : ℕ) : Type
  /-- Vertex in the independent part `S_A` of `K_{m,m}`. -/
  | sa (i : Fin m)
  /-- Vertex in the part `Y_A` of `K_{m,m}` (with `i.val = 0` representing `y^*`). -/
  | ya (i : Fin m)
  /-- Vertex on the connecting path `P_t` (with `i.val = 0` adjacent to `ya 0`). -/
  | path (i : Fin t)
  /-- Vertex in the clique `K_k` (with `j.val = 0` adjacent to `path (t - 1)`). -/
  | clique (j : Fin k)
  deriving DecidableEq, Repr

namespace BarbellVert

/-- Equivalence identifying `BarbellVert m t k` with `Fin m ⊕ Fin m ⊕ Fin t ⊕ Fin k`. -/
def equivSum (m t k : ℕ) : BarbellVert m t k ≃ Fin m ⊕ Fin m ⊕ Fin t ⊕ Fin k where
  toFun
    | .sa i => Sum.inl i
    | .ya i => Sum.inr (Sum.inl i)
    | .path i => Sum.inr (Sum.inr (Sum.inl i))
    | .clique j => Sum.inr (Sum.inr (Sum.inr j))
  invFun
    | .inl i => .sa i
    | .inr (.inl i) => .ya i
    | .inr (.inr (.inl i)) => .path i
    | .inr (.inr (.inr j)) => .clique j
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | _ | _ <;> rfl

@[simp]
theorem equivSum_sa (m t k : ℕ) (i : Fin m) :
    equivSum m t k (.sa i) = Sum.inl i := by
  rfl

@[simp]
theorem equivSum_ya (m t k : ℕ) (i : Fin m) :
    equivSum m t k (.ya i) = Sum.inr (Sum.inl i) := by
  rfl

@[simp]
theorem equivSum_path (m t k : ℕ) (i : Fin t) :
    equivSum m t k (.path i) = Sum.inr (Sum.inr (Sum.inl i)) := by
  rfl

@[simp]
theorem equivSum_clique (m t k : ℕ) (j : Fin k) :
    equivSum m t k (.clique j) = Sum.inr (Sum.inr (Sum.inr j)) := by
  rfl

@[simp]
theorem equivSum_symm_inl (m t k : ℕ) (i : Fin m) :
    (equivSum m t k).symm (Sum.inl i) = .sa i := by
  rfl

@[simp]
theorem equivSum_symm_inr_inl (m t k : ℕ) (i : Fin m) :
    (equivSum m t k).symm (Sum.inr (Sum.inl i)) = .ya i := by
  rfl

@[simp]
theorem equivSum_symm_inr_inr_inl (m t k : ℕ) (i : Fin t) :
    (equivSum m t k).symm (Sum.inr (Sum.inr (Sum.inl i))) = .path i := by
  rfl

@[simp]
theorem equivSum_symm_inr_inr_inr (m t k : ℕ) (j : Fin k) :
    (equivSum m t k).symm (Sum.inr (Sum.inr (Sum.inr j))) = .clique j := by
  rfl

end BarbellVert

/-- Canonical `Fintype` instance on `BarbellVert m t k` transported via `BarbellVert.equivSum`. -/
instance instFintypeBarbellVert (m t k : ℕ) : Fintype (BarbellVert m t k) :=
  Fintype.ofEquiv (Fin m ⊕ Fin m ⊕ Fin t ⊕ Fin k) (BarbellVert.equivSum m t k).symm

/-- Exact vertex count `Fintype.card (BarbellVert m t k) = 2 * m + t + k`. -/
theorem card_barbellVert (m t k : ℕ) :
    Fintype.card (BarbellVert m t k) = 2 * m + t + k := by
  rw [Fintype.card_congr (BarbellVert.equivSum m t k)]
  simp only [Fintype.card_sum, Fintype.card_fin]
  ring

/-- Sum over all vertices of `BarbellVert m t k` decomposed into the four parts. -/
theorem sum_barbellVert {α : Type*} [AddCommMonoid α] (m t k : ℕ)
    (f : BarbellVert m t k → α) :
    ∑ v : BarbellVert m t k, f v =
      (∑ i : Fin m, f (.sa i)) + (∑ i : Fin m, f (.ya i)) +
        (∑ i : Fin t, f (.path i)) + (∑ j : Fin k, f (.clique j)) := by
  rw [Fintype.sum_equiv (BarbellVert.equivSum m t k) f
    (fun x ↦ f ((BarbellVert.equivSum m t k).symm x)) (fun _ ↦ by simp)]
  simp only [Fintype.sum_sum_type, BarbellVert.equivSum_symm_inl,
    BarbellVert.equivSum_symm_inr_inl, BarbellVert.equivSum_symm_inr_inr_inl,
    BarbellVert.equivSum_symm_inr_inr_inr]
  ac_rfl

/-- Whenever `1 ≤ m`, `BarbellVert m t k` is nontrivial (`sa 0 ≠ ya 0`). -/
theorem barbellVert_nontrivial {m t k : ℕ} (hm : 1 ≤ m) :
    Nontrivial (BarbellVert m t k) :=
  ⟨⟨.sa ⟨0, hm⟩, .ya ⟨0, hm⟩, fun h ↦ by cases h⟩⟩

/-! ### 2. Barbell-Path Graph `barbellPathGraph` and `barbellGraph` -/

/-- Barbell-path graph on `BarbellVert m t k` formed by attaching a `t`-vertex path between
vertex `ya 0` of `K_{m,m}` and vertex `clique 0` of `K_k`. -/
def barbellPathGraph (m t k : ℕ) : SimpleGraph (BarbellVert m t k) where
  Adj u v :=
    match u, v with
    | .sa _, .ya _ => True
    | .ya _, .sa _ => True
    | .ya i, .path j => i.val = 0 ∧ j.val = 0
    | .path i, .ya j => i.val = 0 ∧ j.val = 0
    | .path i, .path j => i.val + 1 = j.val ∨ j.val + 1 = i.val
    | .path i, .clique j => i.val + 1 = t ∧ j.val = 0
    | .clique i, .path j => i.val = 0 ∧ j.val + 1 = t
    | .clique i, .clique j => i ≠ j
    | _, _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> simp_all [and_comm, or_comm, ne_comm]⟩
  loopless := ⟨fun u h ↦ by cases u <;> simp_all⟩

/-- Even-path barbell graph `G(m, ℓ, k)` with connecting path of order `2 * ℓ`. -/
abbrev barbellGraph (m ℓ k : ℕ) : SimpleGraph (BarbellVert m (2 * ℓ) k) :=
  barbellPathGraph m (2 * ℓ) k

/-- Definitional unfolding of `barbellPathGraph`. -/
theorem barbellPathGraph_def (m t k : ℕ) :
    barbellPathGraph m t k =
      { Adj := fun u v ↦
          match u, v with
          | .sa _, .ya _ => True
          | .ya _, .sa _ => True
          | .ya i, .path j => i.val = 0 ∧ j.val = 0
          | .path i, .ya j => i.val = 0 ∧ j.val = 0
          | .path i, .path j => i.val + 1 = j.val ∨ j.val + 1 = i.val
          | .path i, .clique j => i.val + 1 = t ∧ j.val = 0
          | .clique i, .path j => i.val = 0 ∧ j.val + 1 = t
          | .clique i, .clique j => i ≠ j
          | _, _ => False
        symm := ⟨fun u v h ↦ by cases u <;> cases v <;> simp_all [and_comm, or_comm, ne_comm]⟩
        loopless := ⟨fun u h ↦ by cases u <;> simp_all⟩ } := by
  rfl

/-- Logical characterization of adjacency in `barbellPathGraph m t k`. -/
theorem barbellPathGraph_adj_iff {m t k : ℕ} (u v : BarbellVert m t k) :
    (barbellPathGraph m t k).Adj u v ↔
      (∃ i j, u = .sa i ∧ v = .ya j) ∨
      (∃ i j, u = .ya i ∧ v = .sa j) ∨
      (∃ i j, u = .ya i ∧ v = .path j ∧ i.val = 0 ∧ j.val = 0) ∨
      (∃ i j, u = .path i ∧ v = .ya j ∧ i.val = 0 ∧ j.val = 0) ∨
      (∃ i j, u = .path i ∧ v = .path j ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)) ∨
      (∃ i j, u = .path i ∧ v = .clique j ∧ i.val + 1 = t ∧ j.val = 0) ∨
      (∃ i j, u = .clique i ∧ v = .path j ∧ i.val = 0 ∧ j.val + 1 = t) ∨
      (∃ i j, u = .clique i ∧ v = .clique j ∧ i ≠ j) := by
  cases u <;> cases v <;> simp [barbellPathGraph_def]

@[simp]
theorem barbellPathGraph_adj_sa_sa {m t k : ℕ} (i j : Fin m) :
    ¬ (barbellPathGraph m t k).Adj (.sa i) (.sa j) := by
  rw [barbellPathGraph_def]; exact id

@[simp]
theorem barbellPathGraph_adj_sa_ya {m t k : ℕ} (i j : Fin m) :
    (barbellPathGraph m t k).Adj (.sa i) (.ya j) := by
  rw [barbellPathGraph_def]; trivial

@[simp]
theorem barbellPathGraph_adj_sa_path {m t k : ℕ} (i : Fin m) (j : Fin t) :
    ¬ (barbellPathGraph m t k).Adj (.sa i) (.path j) := by
  rw [barbellPathGraph_def]; exact id

@[simp]
theorem barbellPathGraph_adj_sa_clique {m t k : ℕ} (i : Fin m) (j : Fin k) :
    ¬ (barbellPathGraph m t k).Adj (.sa i) (.clique j) := by
  rw [barbellPathGraph_def]; exact id

@[simp]
theorem barbellPathGraph_adj_ya_sa {m t k : ℕ} (i j : Fin m) :
    (barbellPathGraph m t k).Adj (.ya i) (.sa j) := by
  rw [barbellPathGraph_def]; trivial

@[simp]
theorem barbellPathGraph_adj_ya_ya {m t k : ℕ} (i j : Fin m) :
    ¬ (barbellPathGraph m t k).Adj (.ya i) (.ya j) := by
  rw [barbellPathGraph_def]; exact id

@[simp]
theorem barbellPathGraph_adj_ya_path {m t k : ℕ} (i : Fin m) (j : Fin t) :
    (barbellPathGraph m t k).Adj (.ya i) (.path j) ↔ i.val = 0 ∧ j.val = 0 := by
  rw [barbellPathGraph_def]

@[simp]
theorem barbellPathGraph_adj_ya_clique {m t k : ℕ} (i : Fin m) (j : Fin k) :
    ¬ (barbellPathGraph m t k).Adj (.ya i) (.clique j) := by
  rw [barbellPathGraph_def]; exact id

@[simp]
theorem barbellPathGraph_adj_path_sa {m t k : ℕ} (i : Fin t) (j : Fin m) :
    ¬ (barbellPathGraph m t k).Adj (.path i) (.sa j) := by
  rw [barbellPathGraph_def]; exact id

@[simp]
theorem barbellPathGraph_adj_path_ya {m t k : ℕ} (i : Fin t) (j : Fin m) :
    (barbellPathGraph m t k).Adj (.path i) (.ya j) ↔ i.val = 0 ∧ j.val = 0 := by
  rw [barbellPathGraph_def]

@[simp]
theorem barbellPathGraph_adj_path_path {m t k : ℕ} (i j : Fin t) :
    (barbellPathGraph m t k).Adj (.path i) (.path j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  rw [barbellPathGraph_def]

@[simp]
theorem barbellPathGraph_adj_path_clique {m t k : ℕ} (i : Fin t) (j : Fin k) :
    (barbellPathGraph m t k).Adj (.path i) (.clique j) ↔ i.val + 1 = t ∧ j.val = 0 := by
  rw [barbellPathGraph_def]

@[simp]
theorem barbellPathGraph_adj_clique_sa {m t k : ℕ} (i : Fin k) (j : Fin m) :
    ¬ (barbellPathGraph m t k).Adj (.clique i) (.sa j) := by
  rw [barbellPathGraph_def]; exact id

@[simp]
theorem barbellPathGraph_adj_clique_ya {m t k : ℕ} (i : Fin k) (j : Fin m) :
    ¬ (barbellPathGraph m t k).Adj (.clique i) (.ya j) := by
  rw [barbellPathGraph_def]; exact id

@[simp]
theorem barbellPathGraph_adj_clique_path {m t k : ℕ} (i : Fin k) (j : Fin t) :
    (barbellPathGraph m t k).Adj (.clique i) (.path j) ↔ i.val = 0 ∧ j.val + 1 = t := by
  rw [barbellPathGraph_def]

@[simp]
theorem barbellPathGraph_adj_clique_clique {m t k : ℕ} (i j : Fin k) :
    (barbellPathGraph m t k).Adj (.clique i) (.clique j) ↔ i ≠ j := by
  rw [barbellPathGraph_def]

/-- Decidable adjacency instance for `barbellPathGraph m t k`. -/
instance instDecidableRelBarbellPathGraph (m t k : ℕ) :
    DecidableRel (barbellPathGraph m t k).Adj
  | .sa _, .ya _ => isTrue (barbellPathGraph_adj_sa_ya _ _)
  | .ya _, .sa _ => isTrue (barbellPathGraph_adj_ya_sa _ _)
  | .ya i, .path j =>
    decidable_of_iff (i.val = 0 ∧ j.val = 0) (barbellPathGraph_adj_ya_path i j).symm
  | .path i, .ya j =>
    decidable_of_iff (i.val = 0 ∧ j.val = 0) (barbellPathGraph_adj_path_ya i j).symm
  | .path i, .path j =>
    decidable_of_iff (i.val + 1 = j.val ∨ j.val + 1 = i.val)
      (barbellPathGraph_adj_path_path i j).symm
  | .path i, .clique j =>
    decidable_of_iff (i.val + 1 = t ∧ j.val = 0) (barbellPathGraph_adj_path_clique i j).symm
  | .clique i, .path j =>
    decidable_of_iff (i.val = 0 ∧ j.val + 1 = t) (barbellPathGraph_adj_clique_path i j).symm
  | .clique i, .clique j =>
    decidable_of_iff (i ≠ j) (barbellPathGraph_adj_clique_clique i j).symm
  | .sa _, .sa _ => isFalse (barbellPathGraph_adj_sa_sa _ _)
  | .sa _, .path _ => isFalse (barbellPathGraph_adj_sa_path _ _)
  | .sa _, .clique _ => isFalse (barbellPathGraph_adj_sa_clique _ _)
  | .ya _, .ya _ => isFalse (barbellPathGraph_adj_ya_ya _ _)
  | .ya _, .clique _ => isFalse (barbellPathGraph_adj_ya_clique _ _)
  | .path _, .sa _ => isFalse (barbellPathGraph_adj_path_sa _ _)
  | .clique _, .sa _ => isFalse (barbellPathGraph_adj_clique_sa _ _)
  | .clique _, .ya _ => isFalse (barbellPathGraph_adj_clique_ya _ _)

/-! ### 3. Neighbor Finsets, Degrees, and Neighbor-Sum APIs -/

private lemma ya_inj {m t k : ℕ} :
    Function.Injective (BarbellVert.ya (m := m) (t := t) (k := k)) :=
  fun _ _ h ↦ by cases h; rfl

private lemma sa_inj {m t k : ℕ} :
    Function.Injective (BarbellVert.sa (m := m) (t := t) (k := k)) :=
  fun _ _ h ↦ by cases h; rfl

private lemma clique_inj {m t k : ℕ} :
    Function.Injective (BarbellVert.clique (m := m) (t := t) (k := k)) :=
  fun _ _ h ↦ by cases h; rfl

/-- Exact neighbor finset of `sa i` in `barbellPathGraph m t k`. -/
theorem neighborFinset_sa {m t k : ℕ} (i : Fin m) :
    (barbellPathGraph m t k).neighborFinset (.sa i) = Finset.univ.image BarbellVert.ya := by
  ext w
  rw [mem_neighborFinset]
  cases w with
  | sa _ => simp
  | ya j => simp
  | path _ => simp
  | clique _ => simp

/-- Degree of `sa i` in `barbellPathGraph m t k` equals `m`. -/
theorem degree_sa {m t k : ℕ} (i : Fin m) :
    (barbellPathGraph m t k).degree (.sa i) = m := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_sa, Finset.card_image_of_injective _ ya_inj,
    Finset.card_univ, Fintype.card_fin]

/-- Neighbor sum at `sa i` in `barbellPathGraph m t k`. -/
theorem sum_neighborFinset_sa {α : Type*} [AddCommMonoid α] {m t k : ℕ}
    (f : BarbellVert m t k → α) (i : Fin m) :
    ∑ w ∈ (barbellPathGraph m t k).neighborFinset (.sa i), f w = ∑ j : Fin m, f (.ya j) := by
  rw [neighborFinset_sa, Finset.sum_image (fun _ _ _ _ h ↦ ya_inj h)]

/-- Exact neighbor finset of `ya i` with `i.val = 0` when `1 ≤ t`. -/
theorem neighborFinset_ya_zero {m t k : ℕ} (ht : 1 ≤ t) {i : Fin m} (hi : i.val = 0) :
    (barbellPathGraph m t k).neighborFinset (.ya i) =
      insert (.path ⟨0, ht⟩) (Finset.univ.image BarbellVert.sa) := by
  ext w
  rw [mem_neighborFinset]
  cases w with
  | sa j => simp
  | ya _ => simp
  | path j => simp [hi, Fin.ext_iff]
  | clique _ => simp

/-- Degree of `ya i` with `i.val = 0` equals `m + 1` when `1 ≤ t`. -/
theorem degree_ya_zero {m t k : ℕ} (ht : 1 ≤ t) {i : Fin m} (hi : i.val = 0) :
    (barbellPathGraph m t k).degree (.ya i) = m + 1 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_ya_zero ht hi, Finset.card_insert_of_notMem,
    Finset.card_image_of_injective _ sa_inj, Finset.card_univ, Fintype.card_fin]
  simp

/-- Neighbor sum at `ya i` with `i.val = 0` when `1 ≤ t`. -/
theorem sum_neighborFinset_ya_zero {α : Type*} [AddCommMonoid α] {m t k : ℕ} (ht : 1 ≤ t)
    (f : BarbellVert m t k → α) {i : Fin m} (hi : i.val = 0) :
    ∑ w ∈ (barbellPathGraph m t k).neighborFinset (.ya i), f w =
      f (.path ⟨0, ht⟩) + ∑ j : Fin m, f (.sa j) := by
  rw [neighborFinset_ya_zero ht hi, Finset.sum_insert (by simp),
    Finset.sum_image (fun _ _ _ _ h ↦ sa_inj h)]

/-- Exact neighbor finset of `ya i` with `i.val ≠ 0`. -/
theorem neighborFinset_ya_ne_zero {m t k : ℕ} {i : Fin m} (hi : i.val ≠ 0) :
    (barbellPathGraph m t k).neighborFinset (.ya i) = Finset.univ.image BarbellVert.sa := by
  ext w
  rw [mem_neighborFinset]
  cases w with
  | sa j => simp
  | ya _ => simp
  | path _ => simp [hi]
  | clique _ => simp

/-- Degree of `ya i` with `i.val ≠ 0` equals `m`. -/
theorem degree_ya_ne_zero {m t k : ℕ} {i : Fin m} (hi : i.val ≠ 0) :
    (barbellPathGraph m t k).degree (.ya i) = m := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_ya_ne_zero hi,
    Finset.card_image_of_injective _ sa_inj, Finset.card_univ, Fintype.card_fin]

/-- Neighbor sum at `ya i` with `i.val ≠ 0`. -/
theorem sum_neighborFinset_ya_ne_zero {α : Type*} [AddCommMonoid α] {m t k : ℕ}
    (f : BarbellVert m t k → α) {i : Fin m} (hi : i.val ≠ 0) :
    ∑ w ∈ (barbellPathGraph m t k).neighborFinset (.ya i), f w = ∑ j : Fin m, f (.sa j) := by
  rw [neighborFinset_ya_ne_zero hi, Finset.sum_image (fun _ _ _ _ h ↦ sa_inj h)]

/-- Exact neighbor finset of `path i` with `i.val = 0` when `1 ≤ m` and `2 ≤ t`. -/
theorem neighborFinset_path_zero {m t k : ℕ} (hm : 1 ≤ m) (ht : 2 ≤ t) {i : Fin t}
    (hi : i.val = 0) :
    (barbellPathGraph m t k).neighborFinset (.path i) =
      {.ya ⟨0, hm⟩, .path ⟨1, ht⟩} := by
  ext w
  rw [mem_neighborFinset]
  cases w with
  | sa _ => simp
  | ya j => simp [hi, Fin.ext_iff]
  | path j => simp [hi, Fin.ext_iff, eq_comm]
  | clique _ => simp; omega

/-- Degree of `path i` with `i.val = 0` equals `2` when `1 ≤ m` and `2 ≤ t`. -/
theorem degree_path_zero {m t k : ℕ} (hm : 1 ≤ m) (ht : 2 ≤ t) {i : Fin t} (hi : i.val = 0) :
    (barbellPathGraph m t k).degree (.path i) = 2 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_path_zero hm ht hi,
    Finset.card_pair (fun h ↦ by cases h)]

/-- Neighbor sum at `path i` with `i.val = 0` when `1 ≤ m` and `2 ≤ t`. -/
theorem sum_neighborFinset_path_zero {α : Type*} [AddCommMonoid α] {m t k : ℕ} (hm : 1 ≤ m)
    (ht : 2 ≤ t) (f : BarbellVert m t k → α) {i : Fin t} (hi : i.val = 0) :
    ∑ w ∈ (barbellPathGraph m t k).neighborFinset (.path i), f w =
      f (.ya ⟨0, hm⟩) + f (.path ⟨1, ht⟩) := by
  rw [neighborFinset_path_zero hm ht hi, Finset.sum_pair (fun h ↦ by cases h)]

/-- Exact neighbor finset of an interior path vertex `path i` (`0 < i.val`, `i.val + 1 < t`). -/
theorem neighborFinset_path_mid {m t k : ℕ} {i : Fin t} (hi0 : 0 < i.val) (hit : i.val + 1 < t) :
    (barbellPathGraph m t k).neighborFinset (.path i) =
      {.path ⟨i.val - 1, by omega⟩, .path ⟨i.val + 1, hit⟩} := by
  ext w
  rw [mem_neighborFinset]
  cases w with
  | sa _ => simp
  | ya _ => simp; omega
  | path j => simp [Fin.ext_iff]; omega
  | clique _ => simp; omega

/-- Degree of an interior path vertex `path i` (`0 < i.val`, `i.val + 1 < t`) equals `2`. -/
theorem degree_path_mid {m t k : ℕ} {i : Fin t} (hi0 : 0 < i.val) (hit : i.val + 1 < t) :
    (barbellPathGraph m t k).degree (.path i) = 2 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_path_mid hi0 hit, Finset.card_pair]
  intro h
  have hv := congrArg (fun v : BarbellVert m t k ↦ match v with | .path x => x.val | _ => 0) h
  dsimp at hv
  omega

/-- Neighbor sum at an interior path vertex `path i` (`0 < i.val`, `i.val + 1 < t`). -/
theorem sum_neighborFinset_path_mid {α : Type*} [AddCommMonoid α] {m t k : ℕ}
    (f : BarbellVert m t k → α) {i : Fin t} (hi0 : 0 < i.val) (hit : i.val + 1 < t) :
    ∑ w ∈ (barbellPathGraph m t k).neighborFinset (.path i), f w =
      f (.path ⟨i.val - 1, by omega⟩) + f (.path ⟨i.val + 1, hit⟩) := by
  rw [neighborFinset_path_mid hi0 hit, Finset.sum_pair]
  intro h
  have hv := congrArg (fun v : BarbellVert m t k ↦ match v with | .path x => x.val | _ => 0) h
  dsimp at hv
  omega

/-- Exact neighbor finset of the last path vertex `path i` (`i.val + 1 = t`) when `2 ≤ t` and
`1 ≤ k`. -/
theorem neighborFinset_path_last {m t k : ℕ} (ht : 2 ≤ t) (hk : 1 ≤ k) {i : Fin t}
    (hi : i.val + 1 = t) :
    (barbellPathGraph m t k).neighborFinset (.path i) =
      {.path ⟨t - 2, by omega⟩, .clique ⟨0, hk⟩} := by
  ext w
  rw [mem_neighborFinset]
  cases w with
  | sa _ => simp
  | ya _ => simp; omega
  | path j => simp [Fin.ext_iff]; omega
  | clique j => simp [hi, Fin.ext_iff]

/-- Degree of the last path vertex `path i` (`i.val + 1 = t`) equals `2` when `2 ≤ t` and
`1 ≤ k`. -/
theorem degree_path_last {m t k : ℕ} (ht : 2 ≤ t) (hk : 1 ≤ k) {i : Fin t}
    (hi : i.val + 1 = t) :
    (barbellPathGraph m t k).degree (.path i) = 2 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_path_last ht hk hi,
    Finset.card_pair (fun h ↦ by cases h)]

/-- Neighbor sum at the last path vertex `path i` (`i.val + 1 = t`) when `2 ≤ t` and `1 ≤ k`. -/
theorem sum_neighborFinset_path_last {α : Type*} [AddCommMonoid α] {m t k : ℕ} (ht : 2 ≤ t)
    (hk : 1 ≤ k) (f : BarbellVert m t k → α) {i : Fin t} (hi : i.val + 1 = t) :
    ∑ w ∈ (barbellPathGraph m t k).neighborFinset (.path i), f w =
      f (.path ⟨t - 2, by omega⟩) + f (.clique ⟨0, hk⟩) := by
  rw [neighborFinset_path_last ht hk hi, Finset.sum_pair (fun h ↦ by cases h)]

/-- Every path vertex has degree at most `2` in `barbellPathGraph m t k` for all `m, t, k`. -/
theorem degree_path_le_two (m t k : ℕ) (i : Fin t) :
    (barbellPathGraph m t k).degree (.path i) ≤ 2 := by
  let leftNbr : Finset (BarbellVert m t k) :=
    if hi0 : 0 < i.val then {.path ⟨i.val - 1, by omega⟩}
    else if hm : 1 ≤ m then {.ya ⟨0, hm⟩} else ∅
  let rightNbr : Finset (BarbellVert m t k) :=
    if hit : i.val + 1 < t then {.path ⟨i.val + 1, hit⟩}
    else if hk : 1 ≤ k then {.clique ⟨0, hk⟩} else ∅
  have hsub : (barbellPathGraph m t k).neighborFinset (.path i) ⊆ leftNbr ∪ rightNbr := by
    intro w hw
    rw [mem_neighborFinset] at hw
    cases w with
    | sa _ => simp at hw
    | ya j =>
      simp only [barbellPathGraph_adj_path_ya] at hw
      have hm : 1 ≤ m := by omega
      have h0 : ¬ 0 < i.val := by omega
      have hj : j = ⟨0, hm⟩ := Fin.ext hw.2
      simp [leftNbr, h0, hm, hj]
    | path j =>
      simp only [barbellPathGraph_adj_path_path] at hw
      rcases hw with hij | hji
      · have hit : i.val + 1 < t := by omega
        have hj : j = ⟨i.val + 1, hit⟩ := Fin.ext hij.symm
        simp [rightNbr, hit, hj]
      · have hi0 : 0 < i.val := by omega
        have hj : j = ⟨i.val - 1, by omega⟩ := Fin.ext (by simp; omega)
        simp [leftNbr, hi0, hj]
    | clique j =>
      simp only [barbellPathGraph_adj_path_clique] at hw
      have hk : 1 ≤ k := by omega
      have hit : ¬ i.val + 1 < t := by omega
      have hj : j = ⟨0, hk⟩ := Fin.ext hw.2
      simp [rightNbr, hit, hk, hj]
  have hcardL : leftNbr.card ≤ 1 := by
    dsimp [leftNbr]; split_ifs <;> simp
  have hcardR : rightNbr.card ≤ 1 := by
    dsimp [rightNbr]; split_ifs <;> simp
  rw [← card_neighborFinset_eq_degree]
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le leftNbr rightNbr).trans (by omega))

/-- Exact neighbor finset of `clique j` with `j.val = 0` when `1 ≤ t`. -/
theorem neighborFinset_clique_zero {m t k : ℕ} (ht : 1 ≤ t) {j : Fin k} (hj : j.val = 0) :
    (barbellPathGraph m t k).neighborFinset (.clique j) =
      insert (.path ⟨t - 1, by omega⟩) ((Finset.univ.erase j).image BarbellVert.clique) := by
  ext w
  rw [mem_neighborFinset]
  cases w with
  | sa _ => simp
  | ya _ => simp
  | path i =>
    simp only [barbellPathGraph_adj_clique_path, hj, true_and, Finset.mem_insert,
      Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · intro hi; left; exact congrArg BarbellVert.path (Fin.ext (by simp; omega))
    · rintro (h | ⟨_, _, h⟩)
      · cases h; simp; omega
      · cases h
  | clique j' =>
    simp only [barbellPathGraph_adj_clique_clique, Finset.mem_insert, Finset.mem_image,
      Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · intro hne; right; exact ⟨j', hne.symm, rfl⟩
    · rintro (h | ⟨j'', hj'', h⟩)
      · cases h
      · cases h; exact hj''.symm

/-- Degree of `clique j` with `j.val = 0` equals `k` when `1 ≤ t`. -/
theorem degree_clique_zero {m t k : ℕ} (ht : 1 ≤ t) {j : Fin k} (hj : j.val = 0) :
    (barbellPathGraph m t k).degree (.clique j) = k := by
  have hpos : 0 < k := Nat.pos_of_ne_zero (fun hk0 ↦ Fin.elim0 (hk0 ▸ j))
  rw [← card_neighborFinset_eq_degree, neighborFinset_clique_zero ht hj,
    Finset.card_insert_of_notMem, Finset.card_image_of_injective _ clique_inj,
    Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  · omega
  · simp

/-- Neighbor sum at `clique j` with `j.val = 0` when `1 ≤ t`. -/
theorem sum_neighborFinset_clique_zero {α : Type*} [AddCommMonoid α] {m t k : ℕ} (ht : 1 ≤ t)
    (f : BarbellVert m t k → α) {j : Fin k} (hj : j.val = 0) :
    ∑ w ∈ (barbellPathGraph m t k).neighborFinset (.clique j), f w =
      f (.path ⟨t - 1, by omega⟩) + ∑ j' ∈ Finset.univ.erase j, f (.clique j') := by
  rw [neighborFinset_clique_zero ht hj, Finset.sum_insert (by simp),
    Finset.sum_image (fun _ _ _ _ h ↦ clique_inj h)]

/-- Exact neighbor finset of `clique j` with `j.val ≠ 0`. -/
theorem neighborFinset_clique_ne_zero {m t k : ℕ} {j : Fin k} (hj : j.val ≠ 0) :
    (barbellPathGraph m t k).neighborFinset (.clique j) =
      (Finset.univ.erase j).image BarbellVert.clique := by
  ext w
  rw [mem_neighborFinset]
  cases w with
  | sa _ => simp
  | ya _ => simp
  | path _ => simp [hj]
  | clique j' =>
    simp only [barbellPathGraph_adj_clique_clique, Finset.mem_image, Finset.mem_erase,
      Finset.mem_univ, and_true]
    exact ⟨fun hne ↦ ⟨j', hne.symm, rfl⟩, fun ⟨j'', hj'', h⟩ ↦ by cases h; exact hj''.symm⟩

/-- Degree of `clique j` with `j.val ≠ 0` equals `k - 1`. -/
theorem degree_clique_ne_zero {m t k : ℕ} {j : Fin k} (hj : j.val ≠ 0) :
    (barbellPathGraph m t k).degree (.clique j) = k - 1 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_clique_ne_zero hj,
    Finset.card_image_of_injective _ clique_inj, Finset.card_erase_of_mem (Finset.mem_univ j),
    Finset.card_univ, Fintype.card_fin]

/-- Neighbor sum at `clique j` with `j.val ≠ 0`. -/
theorem sum_neighborFinset_clique_ne_zero {α : Type*} [AddCommMonoid α] {m t k : ℕ}
    (f : BarbellVert m t k → α) {j : Fin k} (hj : j.val ≠ 0) :
    ∑ w ∈ (barbellPathGraph m t k).neighborFinset (.clique j), f w =
      ∑ j' ∈ Finset.univ.erase j, f (.clique j') := by
  rw [neighborFinset_clique_ne_zero hj, Finset.sum_image (fun _ _ _ _ h ↦ clique_inj h)]

/-- Every clique vertex has degree at most `k` in `barbellPathGraph m t k` for all `m, t, k`. -/
theorem degree_clique_le (m t k : ℕ) (j : Fin k) :
    (barbellPathGraph m t k).degree (.clique j) ≤ k := by
  by_cases hj : j.val = 0
  · by_cases ht : 1 ≤ t
    · rw [degree_clique_zero ht hj]
    · have ht0 : t = 0 := by omega
      subst ht0
      have hsub : (barbellPathGraph m 0 k).neighborFinset (.clique j) =
          (Finset.univ.erase j).image BarbellVert.clique := by
        ext w
        rw [mem_neighborFinset]
        cases w with
        | sa _ => simp
        | ya _ => simp
        | path i => exact Fin.elim0 i
        | clique j' =>
          simp only [barbellPathGraph_adj_clique_clique, Finset.mem_image, Finset.mem_erase,
            Finset.mem_univ, and_true]
          exact ⟨fun h ↦ ⟨j', h.symm, rfl⟩, fun ⟨j'', hj'', h⟩ ↦ by cases h; exact hj''.symm⟩
      rw [← card_neighborFinset_eq_degree, hsub, Finset.card_image_of_injective _ clique_inj,
        Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      omega
  · rw [degree_clique_ne_zero hj]; omega

/-- When `1 ≤ m` and `k ≤ m + 1`, every vertex of `barbellPathGraph m t k` has degree at most
`m + 1`. -/
theorem degree_le_add_one {m t k : ℕ} (hm : 1 ≤ m) (hkm : k ≤ m + 1)
    (v : BarbellVert m t k) :
    (barbellPathGraph m t k).degree v ≤ m + 1 := by
  cases v with
  | sa i => rw [degree_sa]; omega
  | ya i =>
    by_cases hi : i.val = 0
    · by_cases ht : 1 ≤ t
      · rw [degree_ya_zero ht hi]
      · have ht0 : t = 0 := by omega
        subst ht0
        have hsub : (barbellPathGraph m 0 k).neighborFinset (.ya i) =
            Finset.univ.image BarbellVert.sa := by
          ext w
          rw [mem_neighborFinset]
          cases w with
          | sa _ => simp
          | ya _ => simp
          | path p => exact Fin.elim0 p
          | clique _ => simp
        rw [← card_neighborFinset_eq_degree, hsub, Finset.card_image_of_injective _ sa_inj,
          Finset.card_univ, Fintype.card_fin]
        omega
    · rw [degree_ya_ne_zero hi]; omega
  | path i => exact (degree_path_le_two m t k i).trans (by omega)
  | clique j => exact (degree_clique_le m t k j).trans hkm

/-! ### 4. Connectivity, Swap Automorphisms, and Perron Vector Symmetries -/

/-- Whenever `1 ≤ m`, `1 ≤ t`, and `1 ≤ k`, `barbellPathGraph m t k` is connected. -/
theorem barbellPathGraph_connected {m t k : ℕ} (hm : 1 ≤ m) (ht : 1 ≤ t) (hk : 1 ≤ k) :
    (barbellPathGraph m t k).Connected := by
  have : Nonempty (BarbellVert m t k) := ⟨.ya ⟨0, hm⟩⟩
  refine Connected.mk fun u v ↦ ?_
  let root : BarbellVert m t k := .ya ⟨0, hm⟩
  have hpath : ∀ (n : ℕ) (i : Fin t), i.val = n →
      (barbellPathGraph m t k).Reachable root (.path i) := by
    intro n
    induction n with
    | zero =>
      intro i hi
      exact Adj.reachable (by simp [root, hi])
    | succ n ih =>
      intro i hi
      have hn : n < t := by omega
      exact (ih ⟨n, hn⟩ rfl).trans (Adj.reachable (by simp [hi]))
  have hroot : ∀ w : BarbellVert m t k, (barbellPathGraph m t k).Reachable root w := by
    intro w
    cases w with
    | sa i => exact Adj.reachable (by simp [root])
    | ya i =>
      have h1 : (barbellPathGraph m t k).Adj root (.sa ⟨0, hm⟩) := by simp [root]
      have h2 : (barbellPathGraph m t k).Adj (.sa ⟨0, hm⟩) (.ya i) := by simp
      exact (Adj.reachable h1).trans (Adj.reachable h2)
    | path i => exact hpath i.val i rfl
    | clique j =>
      have hp : (barbellPathGraph m t k).Reachable root (.path ⟨t - 1, by omega⟩) :=
        hpath (t - 1) ⟨t - 1, by omega⟩ rfl
      have hc0 : (barbellPathGraph m t k).Reachable root (.clique ⟨0, hk⟩) :=
        hp.trans (Adj.reachable (by simp [Nat.sub_add_cancel ht]))
      by_cases hj : j = ⟨0, hk⟩
      · simpa [hj] using hc0
      · exact hc0.trans (Adj.reachable (by simp [Ne.symm hj]))
  exact (hroot u).symm.trans (hroot v)

private lemma swap_val_eq_zero_iff {n : ℕ} {a b : Fin n} (ha : a.val ≠ 0) (hb : b.val ≠ 0)
    (x : Fin n) :
    (Equiv.swap a b x).val = 0 ↔ x.val = 0 := by
  by_cases hxa : x = a
  · subst hxa; simp [ha, hb]
  · by_cases hxb : x = b
    · subst hxb; simp [ha, hb]
    · simp [Equiv.swap_apply_of_ne_of_ne hxa hxb]

/-- Graph automorphism of `barbellPathGraph m t k` swapping `sa i₁` and `sa i₂`. -/
def swapSaIso (m t k : ℕ) (i₁ i₂ : Fin m) :
    barbellPathGraph m t k ≃g barbellPathGraph m t k where
  toFun
    | .sa i => .sa (Equiv.swap i₁ i₂ i)
    | .ya i => .ya i
    | .path i => .path i
    | .clique j => .clique j
  invFun
    | .sa i => .sa (Equiv.swap i₁ i₂ i)
    | .ya i => .ya i
    | .path i => .path i
    | .clique j => .clique j
  left_inv x := by cases x <;> simp
  right_inv x := by cases x <;> simp
  map_rel_iff' {x y} := by cases x <;> cases y <;> simp

@[simp]
theorem swapSaIso_sa (m t k : ℕ) (i₁ i₂ i : Fin m) :
    swapSaIso m t k i₁ i₂ (.sa i) = .sa (Equiv.swap i₁ i₂ i) := by
  rfl

@[simp]
theorem swapSaIso_ya (m t k : ℕ) (i₁ i₂ i : Fin m) :
    swapSaIso m t k i₁ i₂ (.ya i) = .ya i := by
  rfl

@[simp]
theorem swapSaIso_path (m t k : ℕ) (i₁ i₂ : Fin m) (i : Fin t) :
    swapSaIso m t k i₁ i₂ (.path i) = .path i := by
  rfl

@[simp]
theorem swapSaIso_clique (m t k : ℕ) (i₁ i₂ : Fin m) (j : Fin k) :
    swapSaIso m t k i₁ i₂ (.clique j) = .clique j := by
  rfl

/-- Graph automorphism of `barbellPathGraph m t k` swapping non-bridge vertices `ya i₁` and
`ya i₂` (`i₁.val ≠ 0`, `i₂.val ≠ 0`). -/
def swapYaIso (m t k : ℕ) {i₁ i₂ : Fin m} (h₁ : i₁.val ≠ 0) (h₂ : i₂.val ≠ 0) :
    barbellPathGraph m t k ≃g barbellPathGraph m t k where
  toFun
    | .sa i => .sa i
    | .ya i => .ya (Equiv.swap i₁ i₂ i)
    | .path i => .path i
    | .clique j => .clique j
  invFun
    | .sa i => .sa i
    | .ya i => .ya (Equiv.swap i₁ i₂ i)
    | .path i => .path i
    | .clique j => .clique j
  left_inv x := by cases x <;> simp
  right_inv x := by cases x <;> simp
  map_rel_iff' {x y} := by
    cases x <;> cases y <;> simp [swap_val_eq_zero_iff h₁ h₂]

@[simp]
theorem swapYaIso_sa (m t k : ℕ) {i₁ i₂ : Fin m} (h₁ : i₁.val ≠ 0) (h₂ : i₂.val ≠ 0) (i : Fin m) :
    swapYaIso m t k h₁ h₂ (.sa i) = .sa i := by
  rfl

@[simp]
theorem swapYaIso_ya (m t k : ℕ) {i₁ i₂ : Fin m} (h₁ : i₁.val ≠ 0) (h₂ : i₂.val ≠ 0) (i : Fin m) :
    swapYaIso m t k h₁ h₂ (.ya i) = .ya (Equiv.swap i₁ i₂ i) := by
  rfl

@[simp]
theorem swapYaIso_path (m t k : ℕ) {i₁ i₂ : Fin m} (h₁ : i₁.val ≠ 0) (h₂ : i₂.val ≠ 0)
    (i : Fin t) :
    swapYaIso m t k h₁ h₂ (.path i) = .path i := by
  rfl

@[simp]
theorem swapYaIso_clique (m t k : ℕ) {i₁ i₂ : Fin m} (h₁ : i₁.val ≠ 0) (h₂ : i₂.val ≠ 0)
    (j : Fin k) :
    swapYaIso m t k h₁ h₂ (.clique j) = .clique j := by
  rfl

/-- Graph automorphism of `barbellPathGraph m t k` swapping non-bridge clique vertices
`clique j₁` and `clique j₂` (`j₁.val ≠ 0`, `j₂.val ≠ 0`). -/
def swapCliqueIso (m t k : ℕ) {j₁ j₂ : Fin k} (h₁ : j₁.val ≠ 0) (h₂ : j₂.val ≠ 0) :
    barbellPathGraph m t k ≃g barbellPathGraph m t k where
  toFun
    | .sa i => .sa i
    | .ya i => .ya i
    | .path i => .path i
    | .clique j => .clique (Equiv.swap j₁ j₂ j)
  invFun
    | .sa i => .sa i
    | .ya i => .ya i
    | .path i => .path i
    | .clique j => .clique (Equiv.swap j₁ j₂ j)
  left_inv x := by cases x <;> simp
  right_inv x := by cases x <;> simp
  map_rel_iff' {x y} := by
    cases x <;> cases y <;>
      simp [swap_val_eq_zero_iff h₁ h₂, (Equiv.swap j₁ j₂).injective.ne_iff]

@[simp]
theorem swapCliqueIso_sa (m t k : ℕ) {j₁ j₂ : Fin k} (h₁ : j₁.val ≠ 0) (h₂ : j₂.val ≠ 0)
    (i : Fin m) :
    swapCliqueIso m t k h₁ h₂ (.sa i) = .sa i := by
  rfl

@[simp]
theorem swapCliqueIso_ya (m t k : ℕ) {j₁ j₂ : Fin k} (h₁ : j₁.val ≠ 0) (h₂ : j₂.val ≠ 0)
    (i : Fin m) :
    swapCliqueIso m t k h₁ h₂ (.ya i) = .ya i := by
  rfl

@[simp]
theorem swapCliqueIso_path (m t k : ℕ) {j₁ j₂ : Fin k} (h₁ : j₁.val ≠ 0) (h₂ : j₂.val ≠ 0)
    (i : Fin t) :
    swapCliqueIso m t k h₁ h₂ (.path i) = .path i := by
  rfl

@[simp]
theorem swapCliqueIso_clique (m t k : ℕ) {j₁ j₂ : Fin k} (h₁ : j₁.val ≠ 0) (h₂ : j₂.val ≠ 0)
    (j : Fin k) :
    swapCliqueIso m t k h₁ h₂ (.clique j) = .clique (Equiv.swap j₁ j₂ j) := by
  rfl

/-- All vertices `sa i` share the same Perron vector coordinate. -/
theorem perronVector_sa_eq {m t k : ℕ} (hm : 1 ≤ m) (ht : 1 ≤ t) (hk : 1 ≤ k)
    (i₁ i₂ : Fin m) :
    (barbellPathGraph m t k).perronVector (.sa i₁) =
      (barbellPathGraph m t k).perronVector (.sa i₂) := by
  have hcomp := Connected.Iso.perronVector_comp (barbellPathGraph_connected hm ht hk)
    (swapSaIso m t k i₁ i₂) (.sa i₁)
  simpa using hcomp.symm

/-- All non-bridge vertices `ya i` (`i.val ≠ 0`) share the same Perron vector coordinate. -/
theorem perronVector_ya_eq {m t k : ℕ} (hm : 1 ≤ m) (ht : 1 ≤ t) (hk : 1 ≤ k)
    {i₁ i₂ : Fin m} (h₁ : i₁.val ≠ 0) (h₂ : i₂.val ≠ 0) :
    (barbellPathGraph m t k).perronVector (.ya i₁) =
      (barbellPathGraph m t k).perronVector (.ya i₂) := by
  have hcomp := Connected.Iso.perronVector_comp (barbellPathGraph_connected hm ht hk)
    (swapYaIso m t k h₁ h₂) (.ya i₁)
  simpa using hcomp.symm

/-- All non-bridge clique vertices `clique j` (`j.val ≠ 0`) share the same Perron vector
coordinate. -/
theorem perronVector_clique_eq {m t k : ℕ} (hm : 1 ≤ m) (ht : 1 ≤ t) (hk : 1 ≤ k)
    {j₁ j₂ : Fin k} (h₁ : j₁.val ≠ 0) (h₂ : j₂.val ≠ 0) :
    (barbellPathGraph m t k).perronVector (.clique j₁) =
      (barbellPathGraph m t k).perronVector (.clique j₂) := by
  have hcomp := Connected.Iso.perronVector_comp (barbellPathGraph_connected hm ht hk)
    (swapCliqueIso m t k h₁ h₂) (.clique j₁)
  simpa using hcomp.symm

/-! ### 5. Non-Regularity, Chromatic Number, Independent Set, and Spectral Bounds -/

/-- Whenever `1 ≤ m` and `1 ≤ t`, `barbellPathGraph m t k` is not regular. -/
theorem barbellPathGraph_not_isRegular {m t k : ℕ} (hm : 1 ≤ m) (ht : 1 ≤ t) :
    ¬ (barbellPathGraph m t k).IsRegular := by
  rintro ⟨d, hd⟩
  have hsa := hd (.sa ⟨0, hm⟩)
  have hya := hd (.ya ⟨0, hm⟩)
  rw [degree_sa] at hsa
  rw [degree_ya_zero ht rfl] at hya
  omega

/-- Explicit `k`-coloring of `barbellPathGraph m t k` for `3 ≤ k`. -/
theorem barbellPathGraph_colorable {m t k : ℕ} (hk : 3 ≤ k) :
    (barbellPathGraph m t k).Colorable k := by
  let c0 : Fin k := ⟨0, by omega⟩
  let c1 : Fin k := ⟨1, by omega⟩
  let c2 : Fin k := ⟨2, by omega⟩
  have h01 : c0 ≠ c1 := by simp [c0, c1, Fin.ext_iff]
  have h02 : c0 ≠ c2 := by simp [c0, c2, Fin.ext_iff]
  have h12 : c1 ≠ c2 := by simp [c1, c2, Fin.ext_iff]
  let f : BarbellVert m t k → Fin k
    | .sa _ => c0
    | .ya _ => c1
    | .path i => if Even i.val then c0 else c1
    | .clique j => Equiv.swap c0 c2 j
  refine ⟨Coloring.mk f fun {u v} huv ↦ ?_⟩
  rcases u with _ | _ | i | i <;> rcases v with _ | _ | j | j <;> simp only [f]
  · simp at huv
  · exact h01
  · simp at huv
  · simp at huv
  · exact h01.symm
  · simp at huv
  · simp only [barbellPathGraph_adj_ya_path] at huv
    simp [huv.2, h01.symm]
  · simp at huv
  · simp at huv
  · simp only [barbellPathGraph_adj_path_ya] at huv
    simp [huv.1, h01]
  · simp only [barbellPathGraph_adj_path_path] at huv
    rcases huv with hij | hji
    · by_cases hi : Even i.val
      · have hj : ¬ Even j.val := by
          rw [← hij, Nat.even_add_one]; exact not_not.mpr hi
        simp [hi, hj, h01]
      · have hj : Even j.val := by
          rw [← hij, Nat.even_add_one]; exact hi
        simp [hi, hj, h01.symm]
    · by_cases hj : Even j.val
      · have hi : ¬ Even i.val := by
          rw [← hji, Nat.even_add_one]; exact not_not.mpr hj
        simp [hi, hj, h01.symm]
      · have hi : Even i.val := by
          rw [← hji, Nat.even_add_one]; exact hj
        simp [hi, hj, h01]
  · simp only [barbellPathGraph_adj_path_clique] at huv
    have hj : j = c0 := Fin.ext huv.2
    rw [hj, Equiv.swap_apply_left]
    split_ifs
    · exact h02
    · exact h12
  · simp at huv
  · simp at huv
  · simp only [barbellPathGraph_adj_clique_path] at huv
    have hi : i = c0 := Fin.ext huv.1
    rw [hi, Equiv.swap_apply_left]
    split_ifs
    · exact h02.symm
    · exact h12.symm
  · simp only [barbellPathGraph_adj_clique_clique] at huv
    exact (Equiv.swap c0 c2).injective.ne huv

/-- Whenever `3 ≤ k`, the chromatic number of `barbellPathGraph m t k` equals `k`. -/
theorem barbellPathGraph_chromaticNumber_eq {m t k : ℕ} (hk : 3 ≤ k) :
    (barbellPathGraph m t k).chromaticNumber = k := by
  have hle : (barbellPathGraph m t k).chromaticNumber ≤ k :=
    (barbellPathGraph_colorable (m := m) (t := t) hk).chromaticNumber_le
  let f : (⊤ : SimpleGraph (Fin k)) →g barbellPathGraph m t k :=
    { toFun := BarbellVert.clique
      map_rel' := by
        intro i j hij
        exact (barbellPathGraph_adj_clique_clique i j).mpr hij }
  have hge : (k : ℕ∞) ≤ (barbellPathGraph m t k).chromaticNumber := by
    simpa [chromaticNumber_top] using chromaticNumber_mono_of_hom f
  exact le_antisymm hle hge

/-- Canonical independent set `S = S_A ∪ S_path` in `barbellPathGraph m t k`, where `S_path`
consists of the even-indexed (0-based) path vertices `path 0, path 2, ...`. -/
def barbellIndepSet (m t k : ℕ) : Set (BarbellVert m t k) :=
  {v | (∃ i, v = .sa i) ∨ ∃ i, v = .path i ∧ Even i.val}

/-- Definitional unfolding of `barbellIndepSet`. -/
theorem barbellIndepSet_def (m t k : ℕ) :
    barbellIndepSet m t k = {v | (∃ i, v = .sa i) ∨ ∃ i, v = .path i ∧ Even i.val} := by
  rfl

@[simp]
theorem mem_barbellIndepSet_sa {m t k : ℕ} (i : Fin m) :
    .sa i ∈ barbellIndepSet m t k := by
  rw [barbellIndepSet_def]; exact Or.inl ⟨i, rfl⟩

@[simp]
theorem not_mem_barbellIndepSet_ya {m t k : ℕ} (i : Fin m) :
    .ya i ∉ barbellIndepSet m t k := by
  rw [barbellIndepSet_def]
  rintro (⟨_, h⟩ | ⟨_, h, _⟩) <;> cases h

@[simp]
theorem mem_barbellIndepSet_path {m t k : ℕ} (i : Fin t) :
    .path i ∈ barbellIndepSet m t k ↔ Even i.val := by
  rw [barbellIndepSet_def]
  constructor
  · rintro (⟨_, h⟩ | ⟨j, h, hj⟩)
    · cases h
    · cases h; exact hj
  · intro hi; exact Or.inr ⟨i, rfl, hi⟩

@[simp]
theorem not_mem_barbellIndepSet_clique {m t k : ℕ} (j : Fin k) :
    .clique j ∉ barbellIndepSet m t k := by
  rw [barbellIndepSet_def]
  rintro (⟨_, h⟩ | ⟨_, h, _⟩) <;> cases h

/-- `barbellIndepSet m t k` is an independent set of `barbellPathGraph m t k`. -/
theorem barbellIndepSet_isIndepSet (m t k : ℕ) :
    (barbellPathGraph m t k).IsIndepSet (barbellIndepSet m t k) := by
  intro u hu v hv _ huv
  cases u with
  | sa _ =>
    cases v with
    | sa _ => simp at huv
    | ya j => exact (not_mem_barbellIndepSet_ya j hv).elim
    | path _ => simp at huv
    | clique j => exact (not_mem_barbellIndepSet_clique j hv).elim
  | ya i => exact (not_mem_barbellIndepSet_ya i hu).elim
  | path i =>
    have hi : Even i.val := (mem_barbellIndepSet_path i).mp hu
    cases v with
    | sa _ => simp at huv
    | ya j => exact (not_mem_barbellIndepSet_ya j hv).elim
    | path j =>
      have hj : Even j.val := (mem_barbellIndepSet_path j).mp hv
      simp only [barbellPathGraph_adj_path_path] at huv
      rcases huv with hij | hji
      · rw [← hij, Nat.even_add_one] at hj; exact hj hi
      · rw [← hji, Nat.even_add_one] at hi; exact hi hj
    | clique j => exact (not_mem_barbellIndepSet_clique j hv).elim
  | clique i => exact (not_mem_barbellIndepSet_clique i hu).elim

/-- Expansion of the Perron mass of `barbellIndepSet m t k`. -/
theorem perronMass_barbellIndepSet (m t k : ℕ) :
    (barbellPathGraph m t k).perronMass (barbellIndepSet m t k) =
      (∑ i : Fin m, (barbellPathGraph m t k).perronVector (.sa i) ^ 2) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ Even i.val),
          (barbellPathGraph m t k).perronVector (.path i) ^ 2 := by
  classical
  rw [perronMass_def, sum_barbellVert]
  simp only [mem_barbellIndepSet_sa, ↓reduceIte, not_mem_barbellIndepSet_ya,
    mem_barbellIndepSet_path, not_mem_barbellIndepSet_clique, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_filter]

/-- Upper spectral radius bound `λ < m + 1` for `barbellPathGraph m t k` (`1 ≤ m`, `1 ≤ t`,
`1 ≤ k`, `k ≤ m + 1`). -/
theorem barbellPathGraph_adjSpectralRadius_lt_add_one {m t k : ℕ} (hm : 1 ≤ m) (ht : 1 ≤ t)
    (hk : 1 ≤ k) (hkm : k ≤ m + 1) :
    (barbellPathGraph m t k).adjSpectralRadius < (m : ℝ) + 1 := by
  have hconn := barbellPathGraph_connected (m := m) (t := t) (k := k) hm ht hk
  have hdeg := degree_le_add_one (t := t) hm hkm
  have hnot : ¬ (barbellPathGraph m t k).IsRegularOfDegree (m + 1) := fun hreg ↦
    barbellPathGraph_not_isRegular hm ht ⟨m + 1, hreg⟩
  simpa [Nat.cast_add_one] using
    hconn.adjSpectralRadius_lt_of_forall_degree_le_of_not_isRegular hdeg hnot

/-- Lower spectral radius bound `m < λ` for `barbellPathGraph m t k` (`1 ≤ m`, `1 ≤ t`, `1 ≤ k`).
-/
theorem lt_barbellPathGraph_adjSpectralRadius {m t k : ℕ} (hm : 1 ≤ m) (ht : 1 ≤ t)
    (hk : 1 ≤ k) :
    (m : ℝ) < (barbellPathGraph m t k).adjSpectralRadius := by
  have hconn := barbellPathGraph_connected (m := m) (t := t) (k := k) hm ht hk
  let G := barbellPathGraph m t k
  let x := G.perronVector
  let ρ := G.adjSpectralRadius
  let sA : ℝ := ∑ i : Fin m, x (.sa i)
  let yA : ℝ := ∑ j : Fin m, x (.ya j)
  have hsA_pos : 0 < sA :=
    Finset.sum_pos (fun i _ ↦ hconn.perronVector_pos (.sa i))
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
  have h_sa_eq : ∀ i : Fin m, ρ * x (.sa i) = yA := fun i ↦ by
    simpa [G, x, ρ, yA] using
      (hconn.perronVector_neighbor_sum (.sa i)).symm.trans (sum_neighborFinset_sa x i)
  have h_sum_sa : ρ * sA = (m : ℝ) * yA := by
    calc ρ * sA
        = ∑ i : Fin m, ρ * x (.sa i) := by rw [Finset.mul_sum]
      _ = ∑ _i : Fin m, yA := Finset.sum_congr rfl fun i _ ↦ h_sa_eq i
      _ = (m : ℝ) * yA := by simp [Finset.sum_const, nsmul_eq_mul]
  have h_ya_zero : ρ * x (.ya ⟨0, hm⟩) = x (.path ⟨0, ht⟩) + sA := by
    simpa [G, x, ρ, sA] using
      (hconn.perronVector_neighbor_sum (.ya ⟨0, hm⟩)).symm.trans
        (sum_neighborFinset_ya_zero ht x rfl)
  have h_ya_ne : ∀ j : Fin m, j ≠ ⟨0, hm⟩ → ρ * x (.ya j) = sA := fun j hj ↦ by
    have hj0 : j.val ≠ 0 := fun h0 ↦ hj (Fin.ext h0)
    simpa [G, x, ρ, sA] using
      (hconn.perronVector_neighbor_sum (.ya j)).symm.trans (sum_neighborFinset_ya_ne_zero x hj0)
  have h_sum_ya : ρ * yA = x (.path ⟨0, ht⟩) + (m : ℝ) * sA := by
    rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, hm⟩), h_ya_zero]
    have hrest : ∑ j ∈ Finset.univ.erase ⟨0, hm⟩, ρ * x (.ya j) = ((m - 1 : ℕ) : ℝ) * sA := by
      calc ∑ j ∈ Finset.univ.erase ⟨0, hm⟩, ρ * x (.ya j)
          = ∑ _j ∈ Finset.univ.erase ⟨0, hm⟩, sA :=
            Finset.sum_congr rfl fun j hj ↦ h_ya_ne j (Finset.mem_erase.mp hj).1
        _ = ((m - 1 : ℕ) : ℝ) * sA := by
            have hcard : (Finset.univ.erase (⟨0, hm⟩ : Fin m)).card = m - 1 := by simp
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
    rw [hrest]
    have hm1 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hm
    linear_combination sA * hm1
  have hquad : ρ ^ 2 * sA = (m : ℝ) ^ 2 * sA + (m : ℝ) * x (.path ⟨0, ht⟩) := by
    calc ρ ^ 2 * sA
        = ρ * (ρ * sA) := by ring
      _ = ρ * ((m : ℝ) * yA) := by rw [h_sum_sa]
      _ = (m : ℝ) * (ρ * yA) := by ring
      _ = (m : ℝ) * (x (.path ⟨0, ht⟩) + (m : ℝ) * sA) := by rw [h_sum_ya]
      _ = (m : ℝ) ^ 2 * sA + (m : ℝ) * x (.path ⟨0, ht⟩) := by ring
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hxp_pos : 0 < x (.path ⟨0, ht⟩) := hconn.perronVector_pos (.path ⟨0, ht⟩)
  have hsq_lt : (m : ℝ) ^ 2 * sA < ρ ^ 2 * sA := by
    linarith [mul_pos hm_pos hxp_pos]
  have hsq : (m : ℝ) ^ 2 < ρ ^ 2 := lt_of_mul_lt_mul_right hsq_lt hsA_pos.le
  nlinarith [G.adjSpectralRadius_nonneg]

/-- Combined spectral radius bounds `m < λ < m + 1` for `barbellPathGraph m t k` (`1 ≤ m`,
`1 ≤ t`, `1 ≤ k`, `k ≤ m + 1`). -/
theorem barbellPathGraph_adjSpectralRadius_bounds {m t k : ℕ} (hm : 1 ≤ m) (ht : 1 ≤ t)
    (hk : 1 ≤ k) (hkm : k ≤ m + 1) :
    (m : ℝ) < (barbellPathGraph m t k).adjSpectralRadius ∧
      (barbellPathGraph m t k).adjSpectralRadius < (m : ℝ) + 1 :=
  ⟨lt_barbellPathGraph_adjSpectralRadius hm ht hk,
    barbellPathGraph_adjSpectralRadius_lt_add_one hm ht hk hkm⟩

end Papers.arxiv_2604_24077
