module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario DeFranco, "Multi-point variants of
   the Newton-Raphson-Simpson method arising from organizing a formal zero according to a
   function $ϕ$", arXiv:2608.12384 (v1), https://arxiv.org/abs/2608.12384. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Combinatorics.Tree.ReducedPlanar

import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card

/-!
# Iteration Numbers on Rooted Plane Trees

This module defines the classical Newton-Raphson-Simpson tree iteration number `iter` and its
generalization `iterPhi φ` attached to a function `φ : ℕ → ℕ` (representing `ϕ : ℤ_{≥ 1} → ℤ_{≥ 0}`)
on `TauCeti.ReducedPlanarTree`, together with the child-maximum `maxPhi` / `maxPhiChildren` and
multiplicity `maxMult` / `maxMultChildren` invariants and the characterization of the `L = 1`
case.

## Main declarations

- `Papers.arxiv_2608_12384.iter`: the Newton-Raphson-Simpson iteration number on rooted plane
  trees.
- `Papers.arxiv_2608_12384.iterPhi`: the generalized `φ`-iteration number on rooted plane trees.
- `Papers.arxiv_2608_12384.maxPhiChildren`, `Papers.arxiv_2608_12384.maxMultChildren`,
  `Papers.arxiv_2608_12384.maxPhi`, `Papers.arxiv_2608_12384.maxMult`: maximum child
  `φ`-iteration number and the count of children attaining it.
- `Papers.arxiv_2608_12384.maxPhiChildren_eq_and_maxMultChildren_eq_iff`,
  `Papers.arxiv_2608_12384.filter_eq_of_partition`: partition characterization of
  `(maxPhiChildren, maxMultChildren)` for tree-counting recurrences.
- `Papers.arxiv_2608_12384.iterPhi_congr`, `Papers.arxiv_2608_12384.iterPhi_eq_zero_iff_leaf`:
  invariance under changing `φ 0` and characterization of zero-iteration trees when
  `φ⁻¹({0}) = {1}`.
- `Papers.arxiv_2608_12384.nrsPhi`, `Papers.arxiv_2608_12384.iterPhi_nrsPhi_eq_iter`,
  `Papers.arxiv_2608_12384.unique_phi_of_L_eq_one`: specialization to the Newton-Raphson-Simpson
  function and uniqueness for `L = 1`.

## Source correspondence

Corresponds to `Final_methods.tex` (`arXiv:2608.12384v1`):
- Section 1, Definition (`\label{d iter}`, lines 93–95): `iter`, `iter_leaf`, `iter_node`.
- Section 2, Definition (`\label{d iterphi}`, lines 112–131): `iterPhi`, `maxPhiChildren`,
  `maxMultChildren`, `maxPhi`, `maxMult`, `iterPhi_leaf`, `iterPhi_node`.
- Section 2, Remark (lines 260–266): `nrsPhi`, `iterPhi_nrsPhi_eq_iter`,
  `unique_phi_of_L_eq_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_12384

open TauCeti

section ClassicalIter

/-- The Newton-Raphson-Simpson iteration number `iter(T)` of a rooted plane tree `T`:
`iter(()) = 0`, and for `T = (T_1, ..., T_l)` with `m = max_i iter(T_i)`, `iter(T) = m` if
uniquely one child attains `m` and `iter(T) = m + 1` otherwise. -/
def iter : ReducedPlanarTree → ℕ
  | .leaf => 0
  | .node n children =>
      let m := Finset.univ.sup fun i : Fin (n + 2) ↦ iter (children i)
      if (Finset.univ.filter fun i : Fin (n + 2) ↦ iter (children i) = m).card = 1 then
        m
      else
        m + 1

@[simp]
theorem iter_leaf : iter .leaf = 0 := by rfl

@[simp]
theorem iter_node (n : ℕ) (children : Fin (n + 2) → ReducedPlanarTree) :
    iter (.node n children) =
      let m := Finset.univ.sup fun i : Fin (n + 2) ↦ iter (children i)
      if (Finset.univ.filter fun i : Fin (n + 2) ↦ iter (children i) = m).card = 1 then
        m
      else
        m + 1 := by rfl

end ClassicalIter

section GeneralizedIterPhi

/-- The generalized `φ`-iteration number `iter_φ(T)` of a rooted plane tree `T`:
`iter_φ(()) = 0`, and for `T = (T_1, ..., T_l)` with `m = max_i iter_φ(T_i)` and
`r = #{i : iter_φ(T_i) = m}`, `iter_φ(T) = m + φ(r)`. -/
def iterPhi (φ : ℕ → ℕ) : ReducedPlanarTree → ℕ
  | .leaf => 0
  | .node n children =>
      let m := Finset.univ.sup fun i : Fin (n + 2) ↦ iterPhi φ (children i)
      let r := (Finset.univ.filter fun i : Fin (n + 2) ↦ iterPhi φ (children i) = m).card
      m + φ r

/-- The maximum `φ`-iteration number among the children `children : Fin (n + 2) → ReducedPlanarTree`
of an internal node. -/
def maxPhiChildren (φ : ℕ → ℕ) {n : ℕ} (children : Fin (n + 2) → ReducedPlanarTree) : ℕ :=
  Finset.univ.sup fun i : Fin (n + 2) ↦ iterPhi φ (children i)

theorem maxPhiChildren_def (φ : ℕ → ℕ) {n : ℕ} (children : Fin (n + 2) → ReducedPlanarTree) :
    maxPhiChildren φ children =
      Finset.univ.sup fun i : Fin (n + 2) ↦ iterPhi φ (children i) := by rfl

/-- The number of children attaining the maximum `φ`-iteration number `maxPhiChildren φ children`.
-/
def maxMultChildren (φ : ℕ → ℕ) {n : ℕ} (children : Fin (n + 2) → ReducedPlanarTree) : ℕ :=
  (Finset.univ.filter fun i : Fin (n + 2) ↦
    iterPhi φ (children i) = maxPhiChildren φ children).card

theorem maxMultChildren_def (φ : ℕ → ℕ) {n : ℕ} (children : Fin (n + 2) → ReducedPlanarTree) :
    maxMultChildren φ children =
      (Finset.univ.filter fun i : Fin (n + 2) ↦
        iterPhi φ (children i) = maxPhiChildren φ children).card := by rfl

/-- The maximum child `φ`-iteration number `maxPhi(T)` of a rooted plane tree `T`
(totalized to `0` on a leaf). -/
def maxPhi (φ : ℕ → ℕ) : ReducedPlanarTree → ℕ
  | .leaf => 0
  | .node _ children => maxPhiChildren φ children

/-- The multiplicity `maxMult(T)` of the maximum child `φ`-iteration number of a rooted plane
tree `T` (totalized to `0` on a leaf). -/
def maxMult (φ : ℕ → ℕ) : ReducedPlanarTree → ℕ
  | .leaf => 0
  | .node _ children => maxMultChildren φ children

@[simp]
theorem iterPhi_leaf (φ : ℕ → ℕ) : iterPhi φ .leaf = 0 := by rfl

@[simp]
theorem iterPhi_node (φ : ℕ → ℕ) (n : ℕ) (children : Fin (n + 2) → ReducedPlanarTree) :
    iterPhi φ (.node n children) =
      maxPhiChildren φ children + φ (maxMultChildren φ children) := by rfl

@[simp]
theorem maxPhi_leaf (φ : ℕ → ℕ) : maxPhi φ .leaf = 0 := by rfl

@[simp]
theorem maxPhi_node (φ : ℕ → ℕ) (n : ℕ) (children : Fin (n + 2) → ReducedPlanarTree) :
    maxPhi φ (.node n children) = maxPhiChildren φ children := by rfl

@[simp]
theorem maxMult_leaf (φ : ℕ → ℕ) : maxMult φ .leaf = 0 := by rfl

@[simp]
theorem maxMult_node (φ : ℕ → ℕ) (n : ℕ) (children : Fin (n + 2) → ReducedPlanarTree) :
    maxMult φ (.node n children) = maxMultChildren φ children := by rfl

/-- Every child's `φ`-iteration number is bounded above by `maxPhiChildren φ children`. -/
theorem le_maxPhiChildren (φ : ℕ → ℕ) {n : ℕ} (children : Fin (n + 2) → ReducedPlanarTree)
    (i : Fin (n + 2)) :
    iterPhi φ (children i) ≤ maxPhiChildren φ children := by
  rw [maxPhiChildren_def]
  exact Finset.le_sup (f := fun j : Fin (n + 2) ↦ iterPhi φ (children j)) (Finset.mem_univ i)

/-- Some child attains `maxPhiChildren φ children`. -/
theorem exists_eq_maxPhiChildren (φ : ℕ → ℕ) {n : ℕ}
    (children : Fin (n + 2) → ReducedPlanarTree) :
    ∃ i : Fin (n + 2), iterPhi φ (children i) = maxPhiChildren φ children := by
  rw [maxPhiChildren_def]
  have hne : (Finset.univ : Finset (Fin (n + 2))).Nonempty :=
    ⟨⟨0, Nat.zero_lt_succ (n + 1)⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_mem_eq_sup Finset.univ hne (fun j : Fin (n + 2) ↦ iterPhi φ (children j))
  exact ⟨i, hi.symm⟩

/-- At least one child attains `maxPhiChildren φ children`, so `1 ≤ maxMultChildren φ children`. -/
theorem maxMultChildren_pos (φ : ℕ → ℕ) {n : ℕ} (children : Fin (n + 2) → ReducedPlanarTree) :
    1 ≤ maxMultChildren φ children := by
  rw [maxMultChildren_def]
  obtain ⟨i, hi⟩ := exists_eq_maxPhiChildren φ children
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

/-- At most all `n + 2` children attain `maxPhiChildren φ children`. -/
theorem maxMultChildren_le (φ : ℕ → ℕ) {n : ℕ} (children : Fin (n + 2) → ReducedPlanarTree) :
    maxMultChildren φ children ≤ n + 2 := by
  rw [maxMultChildren_def]
  calc
    (Finset.univ.filter fun i : Fin (n + 2) ↦
        iterPhi φ (children i) = maxPhiChildren φ children).card
      ≤ (Finset.univ : Finset (Fin (n + 2))).card := Finset.card_filter_le _ _
    _ = n + 2 := by rw [Finset.card_univ, Fintype.card_fin]

/-- The `φ`-iteration number of an internal node is at least the maximum over its children. -/
theorem maxPhiChildren_le_iterPhi (φ : ℕ → ℕ) {n : ℕ}
    (children : Fin (n + 2) → ReducedPlanarTree) :
    maxPhiChildren φ children ≤ iterPhi φ (.node n children) := by
  rw [iterPhi_node]
  exact Nat.le_add_right _ _

/-- Two functions `φ₁, φ₂ : ℕ → ℕ` agreeing on all positive integers produce the same
`φ`-iteration number on every rooted plane tree (the value at `0` is never used). -/
theorem iterPhi_congr {φ₁ φ₂ : ℕ → ℕ} (h : ∀ r, 1 ≤ r → φ₁ r = φ₂ r) (T : ReducedPlanarTree) :
    iterPhi φ₁ T = iterPhi φ₂ T := by
  induction T with
  | leaf =>
    rw [iterPhi_leaf, iterPhi_leaf]
  | node n children ih =>
    rw [iterPhi_node, iterPhi_node]
    have hmax : maxPhiChildren φ₁ children = maxPhiChildren φ₂ children := by
      rw [maxPhiChildren_def, maxPhiChildren_def]
      exact Finset.sup_congr rfl fun i _ ↦ ih i
    have hmult : maxMultChildren φ₁ children = maxMultChildren φ₂ children := by
      rw [maxMultChildren_def, maxMultChildren_def, hmax]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ih i]
    rw [hmax, hmult, h _ (maxMultChildren_pos φ₂ children)]

/-- Any subset `S` of child indices on which `iterPhi φ (children i) = m` and outside which
`iterPhi φ (children i) ≤ m - 1` coincides with the maximizing filter set. -/
theorem filter_eq_of_partition {φ : ℕ → ℕ} {n m : ℕ} {children : Fin (n + 2) → ReducedPlanarTree}
    {S : Finset (Fin (n + 2))}
    (h1 : ∀ i ∈ S, iterPhi φ (children i) = m)
    (h2 : ∀ i ∉ S, (iterPhi φ (children i) : ℤ) ≤ (m : ℤ) - 1) :
    Finset.univ.filter (fun i ↦ iterPhi φ (children i) = m) = S := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro heq
    by_contra hi
    have hlt := h2 i hi
    omega
  · exact h1 i

/-- Characterization of `(maxPhiChildren, maxMultChildren) = (m, r)` (for `1 ≤ r`) as the existence
of an `r`-element subset `S` of child indices where `iterPhi` equals `m` and outside which it is
at most `m - 1` (in `ℤ`, so for `m = 0` no indices lie outside `S`). -/
theorem maxPhiChildren_eq_and_maxMultChildren_eq_iff (φ : ℕ → ℕ) {n : ℕ}
    (children : Fin (n + 2) → ReducedPlanarTree) (m r : ℕ) (hr : 1 ≤ r) :
    maxPhiChildren φ children = m ∧ maxMultChildren φ children = r ↔
      ∃ S : Finset (Fin (n + 2)),
        S.card = r ∧
          (∀ i ∈ S, iterPhi φ (children i) = m) ∧
          (∀ i ∉ S, (iterPhi φ (children i) : ℤ) ≤ (m : ℤ) - 1) := by
  constructor
  · rintro ⟨hmax, hmult⟩
    refine ⟨Finset.univ.filter fun i ↦ iterPhi φ (children i) = m, ?_, ?_, ?_⟩
    · rw [← hmult, maxMultChildren_def, hmax]
    · intro i hi
      exact (Finset.mem_filter.mp hi).2
    · intro i hi
      have hle : iterPhi φ (children i) ≤ m := hmax ▸ le_maxPhiChildren φ children i
      have hne : iterPhi φ (children i) ≠ m := fun heq ↦
        hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩)
      omega
  · rintro ⟨S, hcard, h1, h2⟩
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hle_all : ∀ i : Fin (n + 2), iterPhi φ (children i) ≤ m := by
      intro i
      by_cases hi : i ∈ S
      · exact le_of_eq (h1 i hi)
      · have := h2 i hi
        omega
    have hmax : maxPhiChildren φ children = m := by
      apply le_antisymm
      · rw [maxPhiChildren_def]
        exact Finset.sup_le fun i _ ↦ hle_all i
      · obtain ⟨i, hi⟩ := hne
        exact (h1 i hi) ▸ le_maxPhiChildren φ children i
    have hmult : maxMultChildren φ children = r := by
      rw [maxMultChildren_def, hmax, filter_eq_of_partition h1 h2, hcard]
    exact ⟨hmax, hmult⟩

/-- When `φ⁻¹({0}) = {1}` on positive integers, the leaf is the unique rooted plane tree with
`φ`-iteration number `0`. -/
theorem iterPhi_eq_zero_iff_leaf {φ : ℕ → ℕ} (hφ0 : ∀ r, 1 ≤ r → (φ r = 0 ↔ r = 1))
    (T : ReducedPlanarTree) :
    iterPhi φ T = 0 ↔ T = .leaf := by
  cases T with
  | leaf =>
    simp only [iterPhi_leaf]
  | node n children =>
    simp only [reduceCtorEq, iff_false]
    intro hzero
    rw [iterPhi_node] at hzero
    have hmax0 : maxPhiChildren φ children = 0 := Nat.eq_zero_of_add_eq_zero_right hzero
    have hphi0 : φ (maxMultChildren φ children) = 0 := Nat.eq_zero_of_add_eq_zero_left hzero
    have hmult1 : maxMultChildren φ children = 1 :=
      (hφ0 _ (maxMultChildren_pos φ children)).mp hphi0
    have hall : ∀ i : Fin (n + 2), iterPhi φ (children i) = 0 := fun i ↦
      Nat.eq_zero_of_le_zero (hmax0 ▸ le_maxPhiChildren φ children i)
    have hfilter :
        (Finset.univ.filter fun i : Fin (n + 2) ↦
          iterPhi φ (children i) = maxPhiChildren φ children) = Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmax0, hall i]
    have hmult_eq : maxMultChildren φ children = n + 2 := by
      rw [maxMultChildren_def, hfilter, Finset.card_univ, Fintype.card_fin]
    omega

end GeneralizedIterPhi

section NewtonRaphsonSimpson

/-- The Newton-Raphson-Simpson multiplicity function `ϕ(1) = 0`, `ϕ(n) = 1` for `n ≥ 2`. -/
def nrsPhi (n : ℕ) : ℕ :=
  if n = 1 then 0 else 1

theorem nrsPhi_def (n : ℕ) : nrsPhi n = if n = 1 then 0 else 1 := by rfl

@[simp]
theorem nrsPhi_one : nrsPhi 1 = 0 := by
  rw [nrsPhi_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

@[simp]
theorem nrsPhi_of_two_le {n : ℕ} (hn : 2 ≤ n) : nrsPhi n = 1 := by
  rw [nrsPhi_def, ite_eq_right_iff.mpr fun h ↦ by omega]

/-- Specializing `iterPhi` to `nrsPhi` recovers the classical Newton-Raphson-Simpson iteration
number `iter`. -/
theorem iterPhi_nrsPhi_eq_iter (T : ReducedPlanarTree) : iterPhi nrsPhi T = iter T := by
  induction T with
  | leaf =>
    rw [iterPhi_leaf, iter_leaf]
  | node n children ih =>
    rw [iterPhi_node, iter_node, maxPhiChildren_def, maxMultChildren_def, maxPhiChildren_def]
    simp only [ih, nrsPhi_def]
    split_ifs <;> omega

/-- For `L = 1`, `nrsPhi` is the unique function on `ℤ_{≥ 1}` taking values in `[0, 1]` with
`ϕ⁻¹({0}) = {1}`. -/
theorem unique_phi_of_L_eq_one {φ : ℕ → ℕ}
    (hφ_le : ∀ n, 1 ≤ n → φ n ≤ 1)
    (hφ_zero : ∀ n, 1 ≤ n → (φ n = 0 ↔ n = 1))
    {n : ℕ} (hn : 1 ≤ n) :
    φ n = nrsPhi n := by
  by_cases h1 : n = 1
  · subst h1
    rw [nrsPhi_one, (hφ_zero 1 (le_refl 1)).mpr rfl]
  · have h2 : 2 ≤ n := by omega
    rw [nrsPhi_of_two_le h2]
    have hle := hφ_le n hn
    have hne : φ n ≠ 0 := fun h0 ↦ h1 ((hφ_zero n hn).mp h0)
    omega

end NewtonRaphsonSimpson

end Papers.arxiv_2608_12384
