module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gjerrit Meinsma, "Planar Pendulums in
   Complex Coordinates", arXiv:2609.15448, https://arxiv.org/abs/2609.15448. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Planar Pendulum Trees, Connectivity Matrices, and Duality

This module defines planar pendulum trees with `n` arms (`PendulumTree n`), establishes their
graph-theoretic equivalence with trees on `n + 1` vertices (`SimpleGraph.IsTree`) having a unique
arm attached to the pivot, and proves the matrix duality and spectral properties of the
connectivity matrix `S` and force-incidence matrix `B = S⁻ᵀ`.

## Main declarations

* `PendulumTree`: rooted tree structure describing the arm-to-arm attachments of a planar
  pendulum with `n` arms and a unique pivot-attached arm.
* `PendulumTree.toSimpleGraph` / `PendulumTree.isTree_toSimpleGraph`: graph-theoretic
  realization as a `SimpleGraph.IsTree` on `Fin (n + 1)`.
* `PendulumTree.connectivityMatrix` / `PendulumTree.forceIncidenceMatrix`: the `{0, 1}`-valued
  connectivity matrix `S` and `{-1, 0, 1}`-valued force-incidence matrix `B`.
* `PendulumTree.transpose_connectivityMatrix_mul_forceIncidenceMatrix`: `Sᵀ * B = 1`, hence
  `B = (Sᵀ)⁻¹`.
* `PendulumTree.charpoly_connectivityMatrix` / `PendulumTree.charpoly_forceIncidenceMatrix`:
  both `S` and `B` have characteristic polynomial `(X - 1) ^ n` and all eigenvalues equal to `1`.
* `PendulumTree.extendLeaf`: inductive leaf-arm attachment updating `S` and `B` in block form.

## Source correspondence

* Section 2: four-arm pendulum connectivity matrix `S` (`PendulumTree.fourArm`).
* Section 3: pendulum tree axioms, Lemma 3.2 (Duality),
  inductive block extension, and triple pendulum examples (`PendulumTree.standardTriple`,
  `PendulumTree.nonstandardTriple`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_15448

open Matrix Polynomial SimpleGraph

/-- A planar pendulum tree with `n` arms: each arm `k` either attaches at its base to the fixed
pivot (`parent k = none`) or to the tip of a unique parent arm (`parent k = some p`), with no
cycles and a unique arm attached to the pivot. -/
@[ext]
structure PendulumTree (n : ℕ) where
  /-- Parent arm to whose tip arm `k` is attached, or `none` if attached to the pivot. -/
  parent : Fin n → Option (Fin n)
  /-- Acyclicity of the parent-to-child attachment relation. -/
  acyclic : WellFounded (fun a b : Fin n ↦ parent b = some a)
  /-- Exactly one arm is attached at its base to the fixed pivot. -/
  existsUnique_root : ∃! r : Fin n, parent r = none

namespace PendulumTree

section Basic

variable {n : ℕ} (T : PendulumTree n)

/-- The unique arm attached to the fixed pivot `0 ∈ ℂ`. -/
noncomputable def root : Fin n :=
  T.existsUnique_root.choose

theorem parent_root : T.parent T.root = none :=
  T.existsUnique_root.choose_spec.1

theorem eq_root_of_parent_eq_none {k : Fin n} (hk : T.parent k = none) : k = T.root :=
  T.existsUnique_root.choose_spec.2 k hk

theorem parent_eq_none_iff {k : Fin n} : T.parent k = none ↔ k = T.root :=
  ⟨T.eq_root_of_parent_eq_none, fun h ↦ h ▸ T.parent_root⟩

/-- `IsAncestorOrSelf T j k` holds when arm `j` lies on the unique chain from the pivot to the
tip of arm `k` (including `j = k`). -/
def IsAncestorOrSelf (j k : Fin n) : Prop :=
  Relation.ReflTransGen (fun a b : Fin n ↦ T.parent b = some a) j k

@[simp]
theorem isAncestorOrSelf_refl (k : Fin n) : T.IsAncestorOrSelf k k :=
  Relation.ReflTransGen.refl

theorem isAncestorOrSelf_of_parent {p k : Fin n} (hp : T.parent k = some p) :
    T.IsAncestorOrSelf p k :=
  Relation.ReflTransGen.single hp

theorem isAncestorOrSelf_trans {i j k : Fin n}
    (hij : T.IsAncestorOrSelf i j) (hjk : T.IsAncestorOrSelf j k) :
    T.IsAncestorOrSelf i k :=
  hij.trans hjk

theorem isAncestorOrSelf_iff_of_parent_eq_none {j k : Fin n} (hk : T.parent k = none) :
    T.IsAncestorOrSelf j k ↔ j = k := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ .refl⟩
  rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨_, _, hpk⟩
  · rfl
  · simp [hk] at hpk

theorem isAncestorOrSelf_iff_of_parent_eq_some {j k p : Fin n} (hk : T.parent k = some p) :
    T.IsAncestorOrSelf j k ↔ j = k ∨ T.IsAncestorOrSelf j p := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨c, hjc, hck⟩
    · exact Or.inl rfl
    · rw [hk] at hck
      injection hck with hcp
      exact Or.inr (hcp ▸ hjc)
  · rintro (rfl | hjp)
    · exact .refl
    · exact hjp.tail hk

theorem not_isAncestorOrSelf_of_parent {k p : Fin n} (hk : T.parent k = some p) :
    ¬ T.IsAncestorOrSelf k p := by
  intro hkp
  have hcyc : Relation.TransGen (fun a b : Fin n ↦ T.parent b = some a) k k :=
    Relation.TransGen.tail' hkp hk
  exact (WellFounded.transGen T.acyclic).irrefl.irrefl k hcyc

theorem parent_ne_self (k : Fin n) : T.parent k ≠ some k := by
  intro hk
  exact T.not_isAncestorOrSelf_of_parent hk .refl

theorem isAncestorOrSelf_antisymm {j k : Fin n}
    (hjk : T.IsAncestorOrSelf j k) (hkj : T.IsAncestorOrSelf k j) : j = k := by
  by_contra hne
  have h1 : Relation.TransGen (fun a b : Fin n ↦ T.parent b = some a) j k :=
    (Relation.reflTransGen_iff_eq_or_transGen.mp hjk).resolve_left (Ne.symm hne)
  have h2 : Relation.TransGen (fun a b : Fin n ↦ T.parent b = some a) k j :=
    (Relation.reflTransGen_iff_eq_or_transGen.mp hkj).resolve_left hne
  exact (WellFounded.transGen T.acyclic).irrefl.irrefl j (h1.trans h2)

theorem root_isAncestorOrSelf (k : Fin n) : T.IsAncestorOrSelf T.root k := by
  induction k using T.acyclic.induction with
  | h k ih =>
    cases hk : T.parent k with
    | none =>
      rw [T.eq_root_of_parent_eq_none hk]
      exact .refl
    | some p =>
      exact (ih p hk).tail hk

/-- Depth of arm `k` from the pivot (`0` for the pivot arm, `depth p + 1` for a child of `p`). -/
noncomputable def depth : Fin n → ℕ :=
  T.acyclic.fix fun k ih ↦
    match hk : T.parent k with
    | none => 0
    | some p => ih p hk + 1

theorem depth_eq_zero_of_parent_eq_none {k : Fin n} (hk : T.parent k = none) :
    T.depth k = 0 := by
  rw [depth, WellFounded.fix_eq]
  dsimp only
  rw [hk]

theorem depth_eq_succ_of_parent_eq_some {k p : Fin n} (hk : T.parent k = some p) :
    T.depth k = T.depth p + 1 := by
  rw [depth, WellFounded.fix_eq]
  dsimp only
  rw [hk]

theorem depth_le_of_isAncestorOrSelf {j k : Fin n} (hjk : T.IsAncestorOrSelf j k) :
    T.depth j ≤ T.depth k := by
  induction hjk using Relation.ReflTransGen.head_induction_on with
  | refl => exact le_refl _
  | @head a b hab hbc ih =>
    have hb : T.depth b = T.depth a + 1 := T.depth_eq_succ_of_parent_eq_some hab
    omega

theorem depth_lt_of_isAncestorOrSelf_of_ne {j k : Fin n}
    (hjk : T.IsAncestorOrSelf j k) (hne : j ≠ k) : T.depth j < T.depth k := by
  induction hjk using Relation.ReflTransGen.head_induction_on with
  | refl => exact (hne rfl).elim
  | @head a b hab hbc _ =>
    have hb : T.depth b = T.depth a + 1 := T.depth_eq_succ_of_parent_eq_some hab
    have hle : T.depth b ≤ T.depth k := T.depth_le_of_isAncestorOrSelf hbc
    omega

/-- Simple graph on `Fin (n + 1)` where vertex `0` is the pivot and vertex `k.succ` is the tip
of arm `k`. -/
def toSimpleGraph : SimpleGraph (Fin (n + 1)) where
  Adj u v :=
    Fin.cases (motive := fun _ ↦ Prop)
      (Fin.cases (motive := fun _ ↦ Prop) False (fun k ↦ T.parent k = none) v)
      (fun j ↦ Fin.cases (motive := fun _ ↦ Prop) (T.parent j = none)
        (fun k ↦ T.parent k = some j ∨ T.parent j = some k) v)
      u
  symm := ⟨fun u v ↦ by
    refine Fin.cases ?_ (fun j ↦ ?_) u <;> refine Fin.cases ?_ (fun k ↦ ?_) v <;>
      simp [or_comm]⟩
  loopless := ⟨fun u ↦ by
    refine Fin.cases (by simp) (fun k ↦ ?_) u
    simp [T.parent_ne_self k]⟩

@[simp]
theorem toSimpleGraph_adj_zero_succ (k : Fin n) :
    T.toSimpleGraph.Adj 0 k.succ ↔ T.parent k = none :=
  Iff.rfl

@[simp]
theorem toSimpleGraph_adj_succ_zero (k : Fin n) :
    T.toSimpleGraph.Adj k.succ 0 ↔ T.parent k = none :=
  Iff.rfl

@[simp]
theorem toSimpleGraph_adj_succ_succ (j k : Fin n) :
    T.toSimpleGraph.Adj j.succ k.succ ↔ T.parent k = some j ∨ T.parent j = some k :=
  Iff.rfl

/-- Exactly one edge of `T.toSimpleGraph` is incident to the pivot `0`. -/
theorem existsUnique_pivot_neighbor : ∃! k : Fin n, T.toSimpleGraph.Adj 0 k.succ := by
  simpa using T.existsUnique_root

private theorem reachable_zero_succ (k : Fin n) :
    T.toSimpleGraph.Reachable 0 k.succ := by
  induction k using T.acyclic.induction with
  | h k ih =>
    cases hk : T.parent k with
    | none =>
      exact Adj.reachable ((T.toSimpleGraph_adj_zero_succ k).mpr hk)
    | some p =>
      exact (ih p hk).trans
        (Adj.reachable ((T.toSimpleGraph_adj_succ_succ p k).mpr (Or.inl hk)))

private theorem toSimpleGraph_connected : T.toSimpleGraph.Connected where
  preconnected u v := by
    suffices h0 : ∀ w : Fin (n + 1), T.toSimpleGraph.Reachable 0 w from
      (h0 u).symm.trans (h0 v)
    intro w
    refine Fin.cases SimpleGraph.Reachable.rfl (fun k ↦ T.reachable_zero_succ k) w

/-- Every `PendulumTree n` defines a graph-theoretic tree on `Fin (n + 1)`. -/
theorem isTree_toSimpleGraph : T.toSimpleGraph.IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_fin, ← Set.toFinset_card]
  refine ⟨T.toSimpleGraph_connected, ?_⟩
  have hbij :
      (Finset.univ : Finset (Fin n)).biUnion (fun k ↦
        {Option.casesOn (T.parent k) s(0, k.succ) (fun p ↦ s(p.succ, k.succ))}) =
      T.toSimpleGraph.edgeSet.toFinset := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Set.mem_toFinset, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_singleton,
        true_and]
      refine Fin.cases ?_ (fun j ↦ ?_) u <;> refine Fin.cases ?_ (fun k ↦ ?_) v
      · rw [SimpleGraph.mem_edgeSet]
        simp only [SimpleGraph.irrefl, iff_false, not_exists]
        intro m
        cases T.parent m <;> simp [Fin.succ_ne_zero, Ne.symm]
      · rw [SimpleGraph.mem_edgeSet, toSimpleGraph_adj_zero_succ]
        refine ⟨?_, fun hk ↦ ⟨k, by simp [hk]⟩⟩
        rintro ⟨m, hm⟩
        cases hpm : T.parent m with
        | none =>
          rw [hpm] at hm; dsimp only at hm; rw [Sym2.eq_iff] at hm
          rcases hm with ⟨_, h⟩ | ⟨h0, _⟩
          · exact Fin.succ_inj.mp h ▸ hpm
          · exact (Fin.succ_ne_zero _ h0.symm).elim
        | some p =>
          rw [hpm] at hm; dsimp only at hm; rw [Sym2.eq_iff] at hm
          rcases hm with ⟨h0, _⟩ | ⟨h0, _⟩ <;> exact (Fin.succ_ne_zero _ h0.symm).elim
      · rw [SimpleGraph.mem_edgeSet, toSimpleGraph_adj_succ_zero]
        refine ⟨?_, fun hj ↦ ⟨j, by simp [hj, Sym2.eq_swap]⟩⟩
        rintro ⟨m, hm⟩
        cases hpm : T.parent m with
        | none =>
          rw [hpm] at hm; dsimp only at hm; rw [Sym2.eq_iff] at hm
          rcases hm with ⟨h0, _⟩ | ⟨h, _⟩
          · exact (Fin.succ_ne_zero _ h0).elim
          · exact Fin.succ_inj.mp h ▸ hpm
        | some p =>
          rw [hpm] at hm; dsimp only at hm; rw [Sym2.eq_iff] at hm
          rcases hm with ⟨_, h0⟩ | ⟨_, h0⟩ <;> exact (Fin.succ_ne_zero _ h0.symm).elim
      · rw [SimpleGraph.mem_edgeSet, toSimpleGraph_adj_succ_succ]
        refine ⟨?_, ?_⟩
        · rintro ⟨m, hm⟩
          cases hpm : T.parent m with
          | none =>
            rw [hpm] at hm; dsimp only at hm; rw [Sym2.eq_iff] at hm
            rcases hm with ⟨h0, _⟩ | ⟨_, h0⟩ <;> exact (Fin.succ_ne_zero _ h0).elim
          | some p =>
            rw [hpm] at hm; dsimp only at hm; rw [Sym2.eq_iff] at hm
            rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rcases Fin.succ_inj.mp h1 with rfl
              rcases Fin.succ_inj.mp h2 with rfl
              exact Or.inl hpm
            · rcases Fin.succ_inj.mp h1 with rfl
              rcases Fin.succ_inj.mp h2 with rfl
              exact Or.inr hpm
        · rintro (hjk | hkj)
          · exact ⟨k, by simp [hjk]⟩
          · exact ⟨j, by simp [hkj, Sym2.eq_swap]⟩
  rw [← hbij, Finset.card_biUnion]
  · simp
  · intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_singleton]
    intro h
    cases hpa : T.parent a with
    | none =>
      cases hpb : T.parent b with
      | none =>
        rw [hpa, hpb] at h; dsimp only at h; rw [Sym2.eq_iff] at h
        rcases h with ⟨_, h1⟩ | ⟨h0, _⟩
        · exact hab (Fin.succ_inj.mp h1)
        · exact (Fin.succ_ne_zero _ h0.symm).elim
      | some pb =>
        rw [hpa, hpb] at h; dsimp only at h; rw [Sym2.eq_iff] at h
        rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ <;> exact (Fin.succ_ne_zero _ h0.symm).elim
    | some pa =>
      cases hpb : T.parent b with
      | none =>
        rw [hpa, hpb] at h; dsimp only at h; rw [Sym2.eq_iff] at h
        rcases h with ⟨h0, _⟩ | ⟨_, h0⟩ <;> exact (Fin.succ_ne_zero _ h0).elim
      | some pb =>
        rw [hpa, hpb] at h; dsimp only at h; rw [Sym2.eq_iff] at h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases Fin.succ_inj.mp h2 with rfl
          exact hab rfl
        · rcases Fin.succ_inj.mp h1 with rfl
          rcases Fin.succ_inj.mp h2 with rfl
          exact T.not_isAncestorOrSelf_of_parent hpb (T.isAncestorOrSelf_of_parent hpa)

/-- The `n × n` connectivity matrix `S` of a pendulum tree (`\eqref{eq:cm}`):
`S k j = 1` if arm `j` lies on the path from the pivot to tip `k`, and `0` otherwise. -/
noncomputable def connectivityMatrix : Matrix (Fin n) (Fin n) ℝ := by
  classical
  exact Matrix.of fun k j ↦ if T.IsAncestorOrSelf j k then 1 else 0

/-- The `n × n` force-incidence matrix `B` of a pendulum tree (`\eqref{fizzz}`):
`B k j = 1` if `j = k`, `-1` if arm `j` is attached to tip `k`, and `0` otherwise. -/
noncomputable def forceIncidenceMatrix : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k j ↦ if j = k then 1 else if T.parent j = some k then -1 else 0

theorem connectivityMatrix_apply (k j : Fin n) [Decidable (T.IsAncestorOrSelf j k)] :
    T.connectivityMatrix k j = if T.IsAncestorOrSelf j k then 1 else 0 := by
  unfold connectivityMatrix
  simp only [Matrix.of_apply]
  split_ifs <;> rfl

theorem connectivityMatrix_mem_zero_one (k j : Fin n) :
    T.connectivityMatrix k j = 0 ∨ T.connectivityMatrix k j = 1 := by
  classical
  rw [T.connectivityMatrix_apply]
  split_ifs <;> simp

@[simp]
theorem connectivityMatrix_diag (k : Fin n) :
    T.connectivityMatrix k k = 1 := by
  classical
  rw [T.connectivityMatrix_apply]
  simp

theorem connectivityMatrix_nonneg (k j : Fin n) :
    0 ≤ T.connectivityMatrix k j := by
  rcases T.connectivityMatrix_mem_zero_one k j with h | h <;> simp [h]

theorem forceIncidenceMatrix_apply (k j : Fin n) :
    T.forceIncidenceMatrix k j = if j = k then 1 else if T.parent j = some k then -1 else 0 :=
  rfl

theorem forceIncidenceMatrix_mem_neg_one_zero_one (k j : Fin n) :
    T.forceIncidenceMatrix k j = -1 ∨
      T.forceIncidenceMatrix k j = 0 ∨
      T.forceIncidenceMatrix k j = 1 := by
  rw [forceIncidenceMatrix_apply]
  split_ifs <;> simp

/-- **Lemma 3.2 (Duality, matrix identity)**: `Sᵀ * B = 1`. -/
theorem transpose_connectivityMatrix_mul_forceIncidenceMatrix :
    T.connectivityMatrixᵀ * T.forceIncidenceMatrix = 1 := by
  classical
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply]
  cases hb : T.parent b with
  | none =>
    have hsum : ∑ k : Fin n, T.connectivityMatrix k a * T.forceIncidenceMatrix k b =
        T.connectivityMatrix b a := by
      rw [Finset.sum_eq_single b]
      · simp [forceIncidenceMatrix_apply]
      · intro k _ hkb
        simp [forceIncidenceMatrix_apply, Ne.symm hkb, hb]
      · intro hb'
        exact (hb' (Finset.mem_univ b)).elim
    rw [hsum, T.connectivityMatrix_apply, T.isAncestorOrSelf_iff_of_parent_eq_none hb]
    split_ifs <;> rfl
  | some p =>
    have hpb : p ≠ b := fun h ↦ T.parent_ne_self b (h ▸ hb)
    have hsum : ∑ k : Fin n, T.connectivityMatrix k a * T.forceIncidenceMatrix k b =
        T.connectivityMatrix b a - T.connectivityMatrix p a := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b),
        Finset.sum_eq_single p]
      · simp [forceIncidenceMatrix_apply, hpb.symm, hb, sub_eq_add_neg]
      · intro k hk hkp
        have hkb : k ≠ b := (Finset.mem_erase.mp hk).1
        simp [forceIncidenceMatrix_apply, Ne.symm hkb, hb, Ne.symm hkp]
      · intro hp'
        exact False.elim (hp' (Finset.mem_erase.mpr ⟨hpb, Finset.mem_univ p⟩))
    rw [hsum, T.connectivityMatrix_apply, T.connectivityMatrix_apply,
      T.isAncestorOrSelf_iff_of_parent_eq_some hb]
    by_cases hab : a = b
    · subst hab
      have hnot : ¬ T.IsAncestorOrSelf a p := T.not_isAncestorOrSelf_of_parent hb
      simp [hnot]
    · simp [hab]

/-- `B * Sᵀ = 1`. -/
theorem forceIncidenceMatrix_mul_transpose_connectivityMatrix :
    T.forceIncidenceMatrix * T.connectivityMatrixᵀ = 1 :=
  mul_eq_one_comm.mp T.transpose_connectivityMatrix_mul_forceIncidenceMatrix

/-- `S * Bᵀ = 1`. -/
theorem connectivityMatrix_mul_transpose_forceIncidenceMatrix :
    T.connectivityMatrix * T.forceIncidenceMatrixᵀ = 1 := by
  simpa [Matrix.transpose_mul] using
    congrArg Matrix.transpose T.forceIncidenceMatrix_mul_transpose_connectivityMatrix

/-- `Bᵀ * S = 1`. -/
theorem transpose_forceIncidenceMatrix_mul_connectivityMatrix :
    T.forceIncidenceMatrixᵀ * T.connectivityMatrix = 1 :=
  mul_eq_one_comm.mp T.connectivityMatrix_mul_transpose_forceIncidenceMatrix

/-- The connectivity matrix `S` is invertible (`IsUnit S`). -/
theorem isUnit_connectivityMatrix : IsUnit T.connectivityMatrix :=
  isUnit_iff_exists_inv.mpr
    ⟨T.forceIncidenceMatrixᵀ, T.connectivityMatrix_mul_transpose_forceIncidenceMatrix⟩

/-- The force-incidence matrix `B` is invertible (`IsUnit B`). -/
theorem isUnit_forceIncidenceMatrix : IsUnit T.forceIncidenceMatrix :=
  isUnit_iff_exists_inv.mpr
    ⟨T.connectivityMatrixᵀ, T.forceIncidenceMatrix_mul_transpose_connectivityMatrix⟩

/-- **Lemma 3.2 (Duality, inverse formula)**: `B = S⁻ᵀ`. -/
theorem forceIncidenceMatrix_eq_inv_transpose_connectivityMatrix :
    T.forceIncidenceMatrix = (T.connectivityMatrixᵀ)⁻¹ :=
  (Matrix.inv_eq_right_inv T.transpose_connectivityMatrix_mul_forceIncidenceMatrix).symm

/-- `S` is block lower-triangular with respect to arm depth from the pivot. -/
theorem blockTriangular_connectivityMatrix :
    T.connectivityMatrix.BlockTriangular (OrderDual.toDual ∘ T.depth) := by
  classical
  intro i j hij
  rw [T.connectivityMatrix_apply]
  split_ifs with hji
  · exfalso
    have hne : j ≠ i := fun h ↦ by subst h; exact lt_irrefl _ hij
    exact not_lt_of_gt (T.depth_lt_of_isAncestorOrSelf_of_ne hji hne) hij
  · rfl

/-- `B` is block upper-triangular with respect to arm depth from the pivot. -/
theorem blockTriangular_forceIncidenceMatrix :
    T.forceIncidenceMatrix.BlockTriangular T.depth := by
  intro i j hij
  rw [forceIncidenceMatrix_apply]
  split_ifs with hji hpi
  · subst hji; exact (lt_irrefl _ hij).elim
  · exfalso
    rw [T.depth_eq_succ_of_parent_eq_some hpi] at hij
    exact Nat.not_lt_of_le (Nat.le_succ _) hij
  · rfl

/-- Determinant of the connectivity matrix `S` is `1`. -/
theorem det_connectivityMatrix : T.connectivityMatrix.det = 1 := by
  classical
  rw [T.blockTriangular_connectivityMatrix.det]
  refine Finset.prod_eq_one fun d _ ↦ ?_
  have hblock : T.connectivityMatrix.toSquareBlock (OrderDual.toDual ∘ T.depth) d = 1 := by
    refine Matrix.ext fun ⟨i, hi⟩ ⟨j, hj⟩ ↦ ?_
    simp only [Matrix.toSquareBlock, Matrix.toSquareBlockProp, Matrix.toBlock_apply,
      Matrix.one_apply, Subtype.mk.injEq]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ↓reduceIte]
      rw [T.connectivityMatrix_apply]
      split_ifs with hji
      · exfalso
        have hlt := T.depth_lt_of_isAncestorOrSelf_of_ne hji (Ne.symm hij)
        have hdeq : T.depth i = T.depth j := hi.trans hj.symm
        omega
      · rfl
  rw [hblock, Matrix.det_one]

/-- Determinant of the force-incidence matrix `B` is `1`. -/
theorem det_forceIncidenceMatrix : T.forceIncidenceMatrix.det = 1 := by
  have h1 :
      (T.connectivityMatrixᵀ * T.forceIncidenceMatrix).det =
        (1 : Matrix (Fin n) (Fin n) ℝ).det :=
    congrArg Matrix.det T.transpose_connectivityMatrix_mul_forceIncidenceMatrix
  rw [Matrix.det_mul, Matrix.det_transpose, T.det_connectivityMatrix, one_mul, Matrix.det_one] at h1
  exact h1

/-- **Lemma 3.2 (Duality, characteristic polynomial of `S`)**: `charpoly S = (X - 1) ^ n`. -/
theorem charpoly_connectivityMatrix :
    T.connectivityMatrix.charpoly = (X - 1 : ℝ[X]) ^ n := by
  classical
  let M : Matrix (Fin n) (Fin n) ℝ[X] :=
    scalar (Fin n) X - T.connectivityMatrix.map C
  have hbt : M.BlockTriangular (OrderDual.toDual ∘ T.depth) := by
    intro i j hij
    have hne : i ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hij
    simp [M, Matrix.scalar_apply, hne, T.blockTriangular_connectivityMatrix hij]
  have hchar : T.connectivityMatrix.charpoly = M.det := rfl
  have hcard :
      n = ∑ d ∈ Finset.univ.image (OrderDual.toDual ∘ T.depth),
        Finset.card {i ∈ Finset.univ | (OrderDual.toDual ∘ T.depth) i = d} := by
    simpa using Finset.card_eq_sum_card_fiberwise
      (f := OrderDual.toDual ∘ T.depth) (s := Finset.univ)
      (t := Finset.univ.image (OrderDual.toDual ∘ T.depth))
      fun _ _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hpow :
      (X - 1 : ℝ[X]) ^ n =
        ∏ d ∈ Finset.univ.image (OrderDual.toDual ∘ T.depth),
          (X - 1 : ℝ[X]) ^ Finset.card {i ∈ Finset.univ | (OrderDual.toDual ∘ T.depth) i = d} := by
    conv_lhs => rw [hcard]
    rw [Finset.prod_pow_eq_pow_sum]
  rw [hchar, hbt.det, hpow]
  refine Finset.prod_congr rfl fun d _ ↦ ?_
  have hblock :
      M.toSquareBlock (OrderDual.toDual ∘ T.depth) d =
        diagonal (fun _ : {i : Fin n // (OrderDual.toDual ∘ T.depth) i = d} ↦ X - 1) := by
    refine Matrix.ext fun ⟨i, hi⟩ ⟨j, hj⟩ ↦ ?_
    simp only [M, Matrix.toSquareBlock, Matrix.toSquareBlockProp, Matrix.toBlock_apply,
      Matrix.sub_apply, Matrix.scalar_apply, Matrix.map_apply, Matrix.diagonal_apply,
      Subtype.mk.injEq]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ↓reduceIte, zero_sub]
      rw [T.connectivityMatrix_apply]
      split_ifs with hji
      · exfalso
        have hlt := T.depth_lt_of_isAncestorOrSelf_of_ne hji (Ne.symm hij)
        have hdeq : T.depth i = T.depth j := hi.trans hj.symm
        omega
      · simp
  have hsub_card :
      Fintype.card {i : Fin n // (OrderDual.toDual ∘ T.depth) i = d} =
        Finset.card {i ∈ Finset.univ | (OrderDual.toDual ∘ T.depth) i = d} := by
    simp [Fintype.card_subtype]
  rw [hblock, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, hsub_card]

/-- **Lemma 3.2 (Duality, characteristic polynomial of `B`)**: `charpoly B = (X - 1) ^ n`. -/
theorem charpoly_forceIncidenceMatrix :
    T.forceIncidenceMatrix.charpoly = (X - 1 : ℝ[X]) ^ n := by
  classical
  let M : Matrix (Fin n) (Fin n) ℝ[X] :=
    scalar (Fin n) X - T.forceIncidenceMatrix.map C
  have hbt : M.BlockTriangular T.depth := by
    intro i j hij
    have hne : i ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hij
    simp [M, Matrix.scalar_apply, hne, T.blockTriangular_forceIncidenceMatrix hij]
  have hchar : T.forceIncidenceMatrix.charpoly = M.det := rfl
  have hcard :
      n = ∑ d ∈ Finset.univ.image T.depth,
        Finset.card {i ∈ Finset.univ | T.depth i = d} := by
    simpa using Finset.card_eq_sum_card_fiberwise
      (f := T.depth) (s := Finset.univ)
      (t := Finset.univ.image T.depth)
      fun _ _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hpow :
      (X - 1 : ℝ[X]) ^ n =
        ∏ d ∈ Finset.univ.image T.depth,
          (X - 1 : ℝ[X]) ^ Finset.card {i ∈ Finset.univ | T.depth i = d} := by
    conv_lhs => rw [hcard]
    rw [Finset.prod_pow_eq_pow_sum]
  rw [hchar, hbt.det, hpow]
  refine Finset.prod_congr rfl fun d _ ↦ ?_
  have hblock :
      M.toSquareBlock T.depth d =
        diagonal (fun _ : {i : Fin n // T.depth i = d} ↦ X - 1) := by
    refine Matrix.ext fun ⟨i, hi⟩ ⟨j, hj⟩ ↦ ?_
    simp only [M, Matrix.toSquareBlock, Matrix.toSquareBlockProp, Matrix.toBlock_apply,
      Matrix.sub_apply, Matrix.scalar_apply, Matrix.map_apply, Matrix.diagonal_apply,
      Subtype.mk.injEq]
    by_cases hij : i = j
    · subst hij; simp [forceIncidenceMatrix_apply]
    · simp only [hij, ↓reduceIte, zero_sub]
      rw [forceIncidenceMatrix_apply]
      split_ifs with hji hpi
      · exact (hij hji.symm).elim
      · exfalso
        have hlt := T.depth_eq_succ_of_parent_eq_some hpi
        have hdeq : T.depth i = T.depth j := hi.trans hj.symm
        omega
      · simp
  have hsub_card :
      Fintype.card {i : Fin n // T.depth i = d} =
        Finset.card {i ∈ Finset.univ | T.depth i = d} := by
    simp [Fintype.card_subtype]
  rw [hblock, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, hsub_card]

/-- **Lemma 3.2 (Duality, eigenvalues of `S`)**: every eigenvalue of `S` (over any `ℝ`-algebra
field `K`, such as `ℝ` or `ℂ`) is equal to `1`. -/
theorem eigenvalue_connectivityMatrix_eq_one {K : Type*} [Field K] [Algebra ℝ K] {μ : K}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (T.connectivityMatrix.map (algebraMap ℝ K))) μ) :
    μ = 1 := by
  have hroot :
      Polynomial.IsRoot (Matrix.toLin' (T.connectivityMatrix.map (algebraMap ℝ K))).charpoly μ :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly _ μ).mp hμ
  rw [Matrix.charpoly_toLin', Matrix.charpoly_map, T.charpoly_connectivityMatrix,
    Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one] at hroot
  simp only [Polynomial.IsRoot, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_one, pow_eq_zero_iff'] at hroot
  exact sub_eq_zero.mp hroot.1

/-- **Lemma 3.2 (Duality, eigenvalues of `B`)**: every eigenvalue of `B` (over any `ℝ`-algebra
field `K`, such as `ℝ` or `ℂ`) is equal to `1`. -/
theorem eigenvalue_forceIncidenceMatrix_eq_one {K : Type*} [Field K] [Algebra ℝ K] {μ : K}
    (hμ :
      Module.End.HasEigenvalue (Matrix.toLin' (T.forceIncidenceMatrix.map (algebraMap ℝ K))) μ) :
    μ = 1 := by
  have hroot :
      Polynomial.IsRoot (Matrix.toLin' (T.forceIncidenceMatrix.map (algebraMap ℝ K))).charpoly μ :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly _ μ).mp hμ
  rw [Matrix.charpoly_toLin', Matrix.charpoly_map, T.charpoly_forceIncidenceMatrix,
    Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one] at hroot
  simp only [Polynomial.IsRoot, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_one, pow_eq_zero_iff'] at hroot
  exact sub_eq_zero.mp hroot.1

/-- Attach a new leaf arm `Fin.last n` to the tip of an existing arm `k₀ : Fin n` (proof of
Lemma 3.2, `S_{n+1}` and `B_{n+1}`). -/
def extendLeaf (k₀ : Fin n) : PendulumTree (n + 1) where
  parent := Fin.lastCases (some k₀.castSucc) (fun i ↦ (T.parent i).map Fin.castSucc)
  acyclic := ⟨fun i ↦ by
    have hacc_cast : ∀ a : Fin n,
        Acc (fun x y : Fin (n + 1) ↦
          Fin.lastCases (some k₀.castSucc) (fun i ↦ (T.parent i).map Fin.castSucc) y = some x)
          a.castSucc := by
      intro a
      induction a using T.acyclic.induction with
      | h a ih =>
        refine Acc.intro _ fun y hy ↦ ?_
        rw [Fin.lastCases_castSucc] at hy
        rcases Option.map_eq_some_iff.mp hy with ⟨b, hpa, rfl⟩
        exact ih b hpa
    refine Fin.lastCases ?_ hacc_cast i
    refine Acc.intro _ fun y hy ↦ ?_
    rw [Fin.lastCases_last] at hy
    injection hy with h0
    rw [← h0]
    exact hacc_cast k₀⟩
  existsUnique_root := by
    refine ⟨T.root.castSucc, ?_, ?_⟩
    · dsimp only
      rw [Fin.lastCases_castSucc, T.parent_root, Option.map_none]
    · intro y
      refine Fin.lastCases ?_ (fun j ↦ ?_) y
      · intro hy
        rw [Fin.lastCases_last] at hy
        cases hy
      · intro hj
        rw [Fin.lastCases_castSucc, Option.map_eq_none_iff] at hj
        exact congrArg Fin.castSucc (T.eq_root_of_parent_eq_none hj)

/-- Block-matrix formula for `S_{n+1}` upon attaching leaf arm `n + 1` to tip `k₀` (proof of
Lemma 3.2): `S_{n+1} = [S, 0; S_{k₀,*}, 1]`. -/
theorem connectivityMatrix_extendLeaf_reindex (k₀ : Fin n) :
    (T.extendLeaf k₀).connectivityMatrix.submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks T.connectivityMatrix 0
        (Matrix.of fun (_ : Fin 1) (j : Fin n) ↦ T.connectivityMatrix k₀ j) 1 := by
  classical
  have hanc : ∀ a b : Fin n,
      (T.extendLeaf k₀).IsAncestorOrSelf a.castSucc b.castSucc ↔ T.IsAncestorOrSelf a b := by
    intro a b
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · generalize hx : a.castSucc = x, hy : b.castSucc = y at h
      induction h generalizing a b with
      | refl =>
        subst hy
        have hab : a = b := Fin.castSucc_inj.mp hx
        subst hab
        exact .refl
      | @tail u v huv hvy ih =>
        subst hy
        cases u using Fin.lastCases with
        | last =>
          dsimp only [extendLeaf] at hvy
          rw [Fin.lastCases_castSucc] at hvy
          rcases Option.map_eq_some_iff.mp hvy with ⟨d, _, hd⟩
          exact (Fin.ne_of_lt (Fin.castSucc_lt_last d) hd).elim
        | cast c =>
          dsimp only [extendLeaf] at hvy
          rw [Fin.lastCases_castSucc] at hvy
          rcases Option.map_eq_some_iff.mp hvy with ⟨d, hbd, hd⟩
          rcases Fin.castSucc_inj.mp hd with rfl
          exact (ih a d hx rfl).tail hbd
    · induction h with
      | refl => exact .refl
      | @tail u v huv hvy ih =>
        refine ih.tail ?_
        dsimp only [extendLeaf]
        rw [Fin.lastCases_castSucc, hvy, Option.map_some]
  have hcast_eq : ∀ i : Fin n, Fin.castAdd 1 i = i.castSucc := fun _ ↦ rfl
  have hnatAdd_eq : ∀ z : Fin 1, Fin.natAdd n z = Fin.last n :=
    fun _ ↦ Fin.ext (by simp [Fin.val_natAdd, Fin.val_last])
  have hroot : (T.extendLeaf k₀).parent (Fin.last n) = some k₀.castSucc := by
    dsimp only [extendLeaf]
    rw [Fin.lastCases_last]
  ext (i | i) (j | j)
  · simp only [finSumFinEquiv, Equiv.coe_fn_mk, Sum.elim_inl, Matrix.submatrix_apply,
      Matrix.fromBlocks_apply₁₁, hcast_eq]
    rw [(T.extendLeaf k₀).connectivityMatrix_apply, T.connectivityMatrix_apply, hanc]
  · fin_cases j
    simp only [finSumFinEquiv, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr,
      Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, hcast_eq]
    rw [hnatAdd_eq, (T.extendLeaf k₀).connectivityMatrix_apply]
    split_ifs with h
    · exfalso
      rcases Relation.ReflTransGen.cases_head h with heq | ⟨c, hpc, _⟩
      · exact (Fin.ne_of_gt (Fin.castSucc_lt_last i)) heq
      · cases c using Fin.lastCases with
        | last =>
          dsimp only [extendLeaf] at hpc
          rw [Fin.lastCases_last] at hpc
          injection hpc with h0
          exact (Fin.ne_of_lt (Fin.castSucc_lt_last k₀)) h0
        | cast d =>
          dsimp only [extendLeaf] at hpc
          rw [Fin.lastCases_castSucc] at hpc
          rcases Option.map_eq_some_iff.mp hpc with ⟨a, _, ha⟩
          exact (Fin.ne_of_lt (Fin.castSucc_lt_last a)) ha
    · rfl
  · fin_cases i
    simp only [finSumFinEquiv, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr,
      Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.of_apply, hcast_eq]
    rw [hnatAdd_eq, (T.extendLeaf k₀).connectivityMatrix_apply, T.connectivityMatrix_apply,
      (T.extendLeaf k₀).isAncestorOrSelf_iff_of_parent_eq_some hroot]
    have hne : j.castSucc ≠ Fin.last n := Fin.ne_of_lt (Fin.castSucc_lt_last j)
    simp [hne, hanc]
  · fin_cases i; fin_cases j
    simp [finSumFinEquiv, Matrix.fromBlocks_apply₂₂]

/-- Block-matrix formula for `B_{n+1}` upon attaching leaf arm `n + 1` to tip `k₀` (proof of
Lemma 3.2): `B_{n+1} = [B, -e_{k₀}; 0, 1]`. -/
theorem forceIncidenceMatrix_extendLeaf_reindex (k₀ : Fin n) :
    (T.extendLeaf k₀).forceIncidenceMatrix.submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks T.forceIncidenceMatrix
        (Matrix.of fun (i : Fin n) (_ : Fin 1) ↦ if i = k₀ then -1 else 0) 0 1 := by
  have hcast_eq : ∀ i : Fin n, Fin.castAdd 1 i = i.castSucc := fun _ ↦ rfl
  have hnatAdd_eq : ∀ z : Fin 1, Fin.natAdd n z = Fin.last n :=
    fun _ ↦ Fin.ext (by simp [Fin.val_natAdd, Fin.val_last])
  ext (i | i) (j | j)
  · simp [finSumFinEquiv, Matrix.fromBlocks_apply₁₁, forceIncidenceMatrix_apply, extendLeaf,
      Fin.lastCases_castSucc, hcast_eq]
  · fin_cases j
    have hne : Fin.last n ≠ i.castSucc := Fin.ne_of_gt (Fin.castSucc_lt_last i)
    simp only [finSumFinEquiv, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr,
      Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.of_apply, hcast_eq]
    rw [hnatAdd_eq]
    simp [forceIncidenceMatrix_apply, extendLeaf, Fin.lastCases_last, hne, eq_comm]
  · fin_cases i
    have hne : j.castSucc ≠ Fin.last n := Fin.ne_of_lt (Fin.castSucc_lt_last j)
    simp only [finSumFinEquiv, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr,
      Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, hcast_eq]
    rw [hnatAdd_eq]
    simp [forceIncidenceMatrix_apply, extendLeaf, Fin.lastCases_castSucc, hne]
  · fin_cases i; fin_cases j
    simp [finSumFinEquiv, Matrix.fromBlocks_apply₂₂, forceIncidenceMatrix_apply, extendLeaf]

end Basic

section Examples

/-- The single-arm pendulum tree (`n = 1`, Example 3.1 `\label{SP}`). -/
def singleArm : PendulumTree 1 where
  parent _ := none
  acyclic := ⟨fun i ↦ by fin_cases i; exact Acc.intro _ fun y hy ↦ by simp at hy⟩
  existsUnique_root := ⟨0, rfl, fun y _ ↦ by fin_cases y; rfl⟩

@[simp]
theorem singleArm_connectivityMatrix :
    singleArm.connectivityMatrix = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j; fin_cases i; fin_cases j; simp

@[simp]
theorem singleArm_forceIncidenceMatrix :
    singleArm.forceIncidenceMatrix = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j; fin_cases i; fin_cases j; simp [forceIncidenceMatrix_apply, singleArm]

/-- The standard double pendulum tree (`n = 2`, Example 4.1 & Example 5.3). -/
def doublePendulum : PendulumTree 2 :=
  singleArm.extendLeaf 0

theorem doublePendulum_connectivityMatrix :
    doublePendulum.connectivityMatrix = Matrix.of ![![1, 0], ![1, 1]] := by
  have h := singleArm.connectivityMatrix_extendLeaf_reindex 0
  ext i j
  have hij := congrFun (congrFun h (finSumFinEquiv.symm i)) (finSumFinEquiv.symm j)
  simp only [Equiv.apply_symm_apply, Matrix.submatrix_apply] at hij
  dsimp only [doublePendulum]
  rw [hij]
  fin_cases i <;> fin_cases j <;> simp [finSumFinEquiv, Fin.addCases]

/-- The standard chain triple pendulum tree (`n = 3`, Section 3 `tripleA`). -/
def standardTriple : PendulumTree 3 :=
  doublePendulum.extendLeaf 1

theorem standardTriple_connectivityMatrix :
    standardTriple.connectivityMatrix = Matrix.of ![![1, 0, 0], ![1, 1, 0], ![1, 1, 1]] := by
  have h := doublePendulum.connectivityMatrix_extendLeaf_reindex 1
  ext i j
  have hij := congrFun (congrFun h (finSumFinEquiv.symm i)) (finSumFinEquiv.symm j)
  simp only [Equiv.apply_symm_apply, Matrix.submatrix_apply] at hij
  dsimp only [standardTriple]
  rw [hij, doublePendulum_connectivityMatrix]
  fin_cases i <;> fin_cases j <;> simp [finSumFinEquiv, Fin.addCases]

/-- The branched non-standard triple pendulum tree (`n = 3`, Section 3 `tripleB` & Example 5.3),
where arms 2 and 3 both attach to tip 1. -/
def nonstandardTriple : PendulumTree 3 :=
  doublePendulum.extendLeaf 0

theorem nonstandardTriple_connectivityMatrix :
    nonstandardTriple.connectivityMatrix = Matrix.of ![![1, 0, 0], ![1, 1, 0], ![1, 0, 1]] := by
  have h := doublePendulum.connectivityMatrix_extendLeaf_reindex 0
  ext i j
  have hij := congrFun (congrFun h (finSumFinEquiv.symm i)) (finSumFinEquiv.symm j)
  simp only [Equiv.apply_symm_apply, Matrix.submatrix_apply] at hij
  dsimp only [nonstandardTriple]
  rw [hij, doublePendulum_connectivityMatrix]
  fin_cases i <;> fin_cases j <;> simp [finSumFinEquiv, Fin.addCases]

/-- The four-arm pendulum tree of Section 2, where arm 3 attaches to tip 2 and
arm 4 also attaches to tip 2. -/
def fourArm : PendulumTree 4 :=
  standardTriple.extendLeaf 1

theorem fourArm_connectivityMatrix :
    fourArm.connectivityMatrix =
      Matrix.of ![![1, 0, 0, 0], ![1, 1, 0, 0], ![1, 1, 1, 0], ![1, 1, 0, 1]] := by
  have h := standardTriple.connectivityMatrix_extendLeaf_reindex 1
  ext i j
  have hij := congrFun (congrFun h (finSumFinEquiv.symm i)) (finSumFinEquiv.symm j)
  simp only [Equiv.apply_symm_apply, Matrix.submatrix_apply] at hij
  dsimp only [fourArm]
  rw [hij, standardTriple_connectivityMatrix]
  fin_cases i <;> fin_cases j <;> simp [finSumFinEquiv, Fin.addCases] <;> rfl

end Examples

end PendulumTree

end Papers.arxiv_2609_15448
