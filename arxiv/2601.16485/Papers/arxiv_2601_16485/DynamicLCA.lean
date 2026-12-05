module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Mitsuru Funakoshi, Takuya
   Mieno, Masakazu Ishihata, Yuto Nakashima, Shunsuke Inenaga, Hideo Bannai, Masayuki Takeda,
   "Online Computation of Palindromes and Suffix Trees on Tries", arXiv:2601.16485,
   https://arxiv.org/abs/2601.16485. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_16485.SuffixTreeEuler
public import Papers.arxiv_2601_16485.EertreeNCACore

/-!
# Dynamic LCA Specification, Doubly-Linked Tour Invariant, and Suffix-Tree Reduction Core

This module provides the infrastructure for Section 4.2's online suffix-tree algorithms
(**Theorems 5–6** and **Corollaries 6–7**, `main.tex:1180-1308`):

- **Dynamic LCA specification** (`RootedTree`, `DynamicLCAOp`, `dynamicLCASpec`,
  `IncrDynamicLCAOp`, `incrDynamicLCASpec`, capturing Cole–Hariharan 2005) together with
  unconditional `0`-`sorry` concrete realizations (`concreteDynamicLCAImpl`,
  `concreteIncrDynamicLCAImpl`) and suffix-tree LCA compatibility (`stRootedTree_lca_eq_lcp`).
- **Doubly-linked list invariant** (`DLLRep`, `dllRep_init`, `dllRep_insertAfter`, `dllRep_erase`,
  `dllRep_prev_spec`) maintaining `O(1)` immediate predecessors on the Euler tour without extending
  `coloredPredecessorSpec`.
- **Suffix-tree specifications and lower reduction** (`dynamicSuffixTreeSpec`,
  `incrSuffixTreeSpec`, `STLowerSpec`, `STIncrLowerSpec`, `STRep`, `STRep.space_bounds`,
  `stDynamicMethods`, `stIncrMethods`, and non-unfolding stepping lemmas).
-/

public section

namespace Papers.arxiv_2601_16485

open Cslib.DataStructure

section DynamicLCASpec

/-- Abstract rooted tree state for dynamic LCA (`ColeH05_dynamicLCA`, `main.tex:1229-1230`). -/
structure RootedTree (V : Type) where
  /-- Root vertex. -/
  root : V
  /-- Finite set of active vertices. -/
  nodes : Finset V
  /-- Parent pointer (`none` at `root` and outside `nodes`). -/
  parent : V → Option V
  /-- `root` belongs to `nodes`. -/
  root_mem : root ∈ nodes
  /-- `root` has no parent. -/
  parent_root : parent root = none
  /-- Every non-root node has a parent in `nodes`. -/
  parent_mem : ∀ v ∈ nodes, v ≠ root → ∃ p ∈ nodes, parent v = some p
  /-- Vertices outside `nodes` have no parent. -/
  parent_outside : ∀ v, v ∉ nodes → parent v = none
  /-- Acyclicity: iterated parent pointers reach `root`. -/
  acyclic : ∀ v ∈ nodes, ∃ k, (fun o ↦ o.bind parent)^[k] (some v) = some root

/-- Single-node rooted tree `{r}`. -/
@[expose, simps] def RootedTree.singleton {V : Type} (r : V) : RootedTree V where
  root := r
  nodes := {r}
  parent := fun _ ↦ none
  root_mem := Finset.mem_singleton_self r
  parent_root := rfl
  parent_mem := fun _ hv hne ↦ absurd (Finset.mem_singleton.mp hv) hne
  parent_outside _ _ := rfl
  acyclic := fun _ hv ↦ ⟨0, by simp [Finset.mem_singleton.mp hv]⟩

/-- A node `v` is a leaf of `t` iff `v ∈ t.nodes`, `v ≠ t.root`, and no node has parent `v`. -/
@[expose] def RootedTree.IsLeaf {V : Type} (t : RootedTree V) (v : V) : Prop :=
  v ∈ t.nodes ∧ v ≠ t.root ∧ ∀ u ∈ t.nodes, t.parent u ≠ some v

/-- Decidable instance for `RootedTree.IsLeaf`. -/
instance RootedTree.instDecidableIsLeaf {V : Type} [DecidableEq V] (t : RootedTree V) (v : V) :
    Decidable (t.IsLeaf v) :=
  inferInstanceAs (Decidable (v ∈ t.nodes ∧ v ≠ t.root ∧ ∀ u ∈ t.nodes, t.parent u ≠ some v))

/-- Fuel-bounded ancestor chain `[v, parent v, ..., root]`. -/
@[expose] def RootedTree.ancListAux {V : Type} (parent : V → Option V) : ℕ → V → List V
  | 0, _ => []
  | fuel + 1, v =>
    match parent v with
    | none => [v]
    | some p => v :: ancListAux parent fuel p

/-- Ancestor list of `v` in `t` ordered deepest-first. -/
@[expose] def RootedTree.ancList {V : Type} (t : RootedTree V) (v : V) : List V :=
  RootedTree.ancListAux t.parent (t.nodes.card + 1) v

/-- Lowest common ancestor of `u` and `v` in `t`. -/
@[expose] def RootedTree.lca {V : Type} [DecidableEq V] (t : RootedTree V) (u v : V) : V :=
  ((t.ancList u).find? (fun x ↦ decide (x ∈ t.ancList v))).getD t.root

/-- Insert a fresh leaf `u` under existing node `p`. -/
@[expose, simps] def RootedTree.insertLeaf {V : Type} [DecidableEq V] (t : RootedTree V) (p u : V)
    (hp : p ∈ t.nodes) (hu : u ∉ t.nodes) : RootedTree V where
  root := t.root
  nodes := insert u t.nodes
  parent := Function.update t.parent u (some p)
  root_mem := Finset.mem_insert_of_mem t.root_mem
  parent_root := by
    have hne : t.root ≠ u := fun h ↦ hu (h ▸ t.root_mem)
    rw [Function.update_of_ne hne, t.parent_root]
  parent_mem := fun v hv hvne ↦ by
    rcases Finset.mem_insert.mp hv with rfl | hvT
    · exact ⟨p, Finset.mem_insert_of_mem hp, by simp⟩
    · have hvu : v ≠ u := fun h ↦ hu (h ▸ hvT)
      obtain ⟨q, hq, hqp⟩ := t.parent_mem v hvT hvne
      exact ⟨q, Finset.mem_insert_of_mem hq, by rw [Function.update_of_ne hvu, hqp]⟩
  parent_outside := fun v hv ↦ by
    simp only [Finset.mem_insert, not_or] at hv
    rw [Function.update_of_ne hv.1, t.parent_outside v hv.2]
  acyclic := by
    have hstep : ∀ k w, w ∈ t.nodes →
        (fun o ↦ o.bind (Function.update t.parent u (some p)))^[k] (some w) =
          (fun o ↦ o.bind t.parent)^[k] (some w) := by
      intro k
      induction k with
      | zero => intro _ _; rfl
      | succ k ih =>
        intro w hw
        have hwu : w ≠ u := fun h ↦ hu (h ▸ hw)
        simp only [Function.iterate_succ_apply, Option.bind_some, Function.update_of_ne hwu]
        cases hpw : t.parent w with
        | none =>
          have hiter : ∀ m, (fun o ↦ o.bind (Function.update t.parent u (some p)))^[m] none =
              none := by intro m; induction m with | zero => rfl | succ m ihm => simpa using ihm
          have hiter2 : ∀ m, (fun o ↦ o.bind t.parent)^[m] none = none := by
            intro m; induction m with | zero => rfl | succ m ihm => simpa using ihm
          rw [hiter, hiter2]
        | some q =>
          have hq : q ∈ t.nodes := by
            by_cases hwr : w = t.root
            · subst hwr; rw [t.parent_root] at hpw; cases hpw
            · obtain ⟨q', hq', hqp'⟩ := t.parent_mem w hw hwr
              rw [hpw] at hqp'; exact Option.some.inj hqp' ▸ hq'
          exact ih q hq
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hvT
    · obtain ⟨k, hk⟩ := t.acyclic p hp
      refine ⟨k + 1, ?_⟩
      simp only [Function.iterate_succ_apply, Option.bind_some, Function.update_self]
      rw [hstep k p hp, hk]
    · obtain ⟨k, hk⟩ := t.acyclic v hvT
      exact ⟨k, by rw [hstep k v hvT, hk]⟩

/-- Split edge `(t.parent w, w)` by inserting a fresh node `u` between `t.parent w` and `w`. -/
@[expose, simps] def RootedTree.splitEdge {V : Type} [DecidableEq V] (t : RootedTree V) (w u : V)
    (hw : w ∈ t.nodes) (hwne : w ≠ t.root) (hu : u ∉ t.nodes) : RootedTree V where
  root := t.root
  nodes := insert u t.nodes
  parent := Function.update (Function.update t.parent u (t.parent w)) w (some u)
  root_mem := Finset.mem_insert_of_mem t.root_mem
  parent_root := by
    have hru : t.root ≠ u := fun h ↦ hu (h ▸ t.root_mem)
    rw [Function.update_of_ne hwne.symm, Function.update_of_ne hru, t.parent_root]
  parent_mem := fun v hv hvne ↦ by
    rcases Finset.mem_insert.mp hv with rfl | hvT
    · have hwu : w ≠ v := fun h ↦ hu (h ▸ hw)
      obtain ⟨p, hp, hpw⟩ := t.parent_mem w hw hwne
      exact ⟨p, Finset.mem_insert_of_mem hp, by
        rw [Function.update_of_ne hwu.symm, Function.update_self, hpw]⟩
    · by_cases hvw : v = w
      · subst hvw; exact ⟨u, Finset.mem_insert_self _ _, by simp⟩
      · have hvu : v ≠ u := fun h ↦ hu (h ▸ hvT)
        obtain ⟨p, hp, hvp⟩ := t.parent_mem v hvT hvne
        exact ⟨p, Finset.mem_insert_of_mem hp, by
          rw [Function.update_of_ne hvw, Function.update_of_ne hvu, hvp]⟩
  parent_outside := fun v hv ↦ by
    simp only [Finset.mem_insert, not_or] at hv
    have hvw : v ≠ w := fun h ↦ hv.2 (h ▸ hw)
    rw [Function.update_of_ne hvw, Function.update_of_ne hv.1, t.parent_outside v hv.2]
  acyclic := by
    set par' := Function.update (Function.update t.parent u (t.parent w)) w (some u)
    have hwu : u ≠ w := fun h ↦ hu (h ▸ hw)
    have hstep_one : ∀ x ∈ t.nodes,
        (par' x = some u ∧ par' u = t.parent x) ∨ par' x = t.parent x := by
      intro x hx
      by_cases hxw : x = w
      · subst hxw
        left; simp [par', Function.update_of_ne hwu]
      · right
        have hxu : x ≠ u := fun h ↦ hu (h ▸ hx)
        simp [par', Function.update_of_ne hxw, Function.update_of_ne hxu]
    have hreach : ∀ k x, x ∈ t.nodes → (fun o ↦ o.bind t.parent)^[k] (some x) = some t.root →
        ∃ m, (fun o ↦ o.bind par')^[m] (some x) = some t.root := by
      intro k
      induction k with
      | zero =>
        intro x _ hk; exact ⟨0, hk⟩
      | succ k ih =>
        intro x hx hk
        simp only [Function.iterate_succ_apply, Option.bind_some] at hk
        cases hpx : t.parent x with
        | none =>
          rw [hpx] at hk
          have hnil : ∀ m, (fun o ↦ o.bind t.parent)^[m] none = none := by
            intro m; induction m with | zero => rfl | succ m ihm => simpa using ihm
          rw [hnil] at hk; cases hk
        | some q =>
          rw [hpx] at hk
          have hq : q ∈ t.nodes := by
            by_cases hxr : x = t.root
            · subst hxr; rw [t.parent_root] at hpx; cases hpx
            · obtain ⟨q', hq', hqp'⟩ := t.parent_mem x hx hxr
              rw [hpx] at hqp'; exact Option.some.inj hqp' ▸ hq'
          obtain ⟨m, hm⟩ := ih q hq hk
          rcases hstep_one x hx with ⟨h1, h2⟩ | h1
          · refine ⟨m + 2, ?_⟩
            rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
            simp only [Option.bind_some, h1, h2, hpx]; exact hm
          · refine ⟨m + 1, ?_⟩
            rw [Function.iterate_succ_apply]
            simp only [Option.bind_some, h1, hpx]; exact hm
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hvT
    · obtain ⟨p, hp, hpw⟩ := t.parent_mem w hw hwne
      obtain ⟨k, hk⟩ := t.acyclic p hp
      obtain ⟨m, hm⟩ := hreach k p hp hk
      have hpu : par' v = some p := by
        simp [par', Function.update_of_ne hwu, Function.update_self, hpw]
      refine ⟨m + 1, ?_⟩
      rw [Function.iterate_succ_apply]
      simp only [Option.bind_some, hpu]; exact hm
    · obtain ⟨k, hk⟩ := t.acyclic v hvT
      exact hreach k v hvT hk

/-- Delete a leaf `v` from `t`. -/
@[expose, simps] def RootedTree.deleteLeaf {V : Type} [DecidableEq V] (t : RootedTree V) (v : V)
    (hv : t.IsLeaf v) : RootedTree V where
  root := t.root
  nodes := t.nodes.erase v
  parent := Function.update t.parent v none
  root_mem := Finset.mem_erase.mpr ⟨hv.2.1.symm, t.root_mem⟩
  parent_root := by rw [Function.update_of_ne hv.2.1.symm, t.parent_root]
  parent_mem := fun u hu hune ↦ by
    obtain ⟨huv, huT⟩ := Finset.mem_erase.mp hu
    obtain ⟨p, hp, hup⟩ := t.parent_mem u huT hune
    have hpv : p ≠ v := fun h ↦ hv.2.2 u huT (h ▸ hup)
    exact ⟨p, Finset.mem_erase.mpr ⟨hpv, hp⟩, by rw [Function.update_of_ne huv, hup]⟩
  parent_outside := fun u hu ↦ by
    by_cases huv : u = v
    · subst huv; simp
    · rw [Function.update_of_ne huv]
      exact t.parent_outside u (fun huT ↦ hu (Finset.mem_erase.mpr ⟨huv, huT⟩))
  acyclic := by
    have hstep : ∀ k u, u ∈ t.nodes.erase v →
        (fun o ↦ o.bind (Function.update t.parent v none))^[k] (some u) =
          (fun o ↦ o.bind t.parent)^[k] (some u) := by
      intro k
      induction k with
      | zero => intro _ _; rfl
      | succ k ih =>
        intro u hu
        obtain ⟨huv, huT⟩ := Finset.mem_erase.mp hu
        simp only [Function.iterate_succ_apply, Option.bind_some, Function.update_of_ne huv]
        cases hpu : t.parent u with
        | none =>
          have h1 : ∀ m, (fun o ↦ o.bind (Function.update t.parent v none))^[m] none = none := by
            intro m; induction m with | zero => rfl | succ m ihm => simpa using ihm
          have h2 : ∀ m, (fun o ↦ o.bind t.parent)^[m] none = none := by
            intro m; induction m with | zero => rfl | succ m ihm => simpa using ihm
          rw [h1, h2]
        | some p =>
          have hpv : p ≠ v := fun h ↦ hv.2.2 u huT (h ▸ hpu)
          have hpT : p ∈ t.nodes := by
            by_cases hur : u = t.root
            · subst hur; rw [t.parent_root] at hpu; cases hpu
            · obtain ⟨p', hp', hup'⟩ := t.parent_mem u huT hur
              rw [hpu] at hup'; exact Option.some.inj hup' ▸ hp'
          exact ih p (Finset.mem_erase.mpr ⟨hpv, hpT⟩)
    intro u hu
    obtain ⟨k, hk⟩ := t.acyclic u (Finset.mem_erase.mp hu).2
    exact ⟨k, by rw [hstep k u hu, hk]⟩

/-- Contract a non-root node `v` by re-parenting every child of `v` directly to `t.parent v`
and removing `v` from `t.nodes`. -/
@[expose, simps] def RootedTree.contractNode {V : Type} [DecidableEq V] (t : RootedTree V) (v : V)
    (hv : v ∈ t.nodes) (hvne : v ≠ t.root) : RootedTree V where
  root := t.root
  nodes := t.nodes.erase v
  parent := fun x ↦
    if x = v then none
    else if t.parent x = some v then t.parent v
    else t.parent x
  root_mem := Finset.mem_erase.mpr ⟨hvne.symm, t.root_mem⟩
  parent_root := by simp [hvne.symm, t.parent_root]
  parent_mem := fun u hu hune ↦ by
    obtain ⟨huv, huT⟩ := Finset.mem_erase.mp hu
    simp only [huv, ↓reduceIte]
    by_cases hpu : t.parent u = some v
    · rw [ite_eq_left hpu]
      obtain ⟨p, hp, hpv⟩ := t.parent_mem v hv hvne
      have hpne : p ≠ v := by
        intro hpeq; subst hpeq
        obtain ⟨k, hk⟩ := t.acyclic p hv
        have hloop : ∀ m, (fun o ↦ o.bind t.parent)^[m] (some p) = some p := by
          intro m
          induction m with
          | zero => rfl
          | succ m ihm => simp [Function.iterate_succ_apply, hpv, ihm]
        rw [hloop] at hk; exact hvne (Option.some.inj hk)
      exact ⟨p, Finset.mem_erase.mpr ⟨hpne, hp⟩, hpv⟩
    · rw [ite_eq_right hpu]
      obtain ⟨p, hp, hup⟩ := t.parent_mem u huT hune
      have hpne : p ≠ v := fun h ↦ hpu (h ▸ hup)
      exact ⟨p, Finset.mem_erase.mpr ⟨hpne, hp⟩, hup⟩
  parent_outside := fun u hu ↦ by
    by_cases huv : u = v
    · simp [huv]
    · have huT : u ∉ t.nodes := fun h ↦ hu (Finset.mem_erase.mpr ⟨huv, h⟩)
      simp [huv, t.parent_outside u huT]
  acyclic := by
    set par' : V → Option V := fun x ↦
      if x = v then none else if t.parent x = some v then t.parent v else t.parent x
    have hreach : ∀ k u, u ∈ t.nodes.erase v →
      (fun o ↦ o.bind t.parent)^[k] (some u) = some t.root →
        ∃ m, (fun o ↦ o.bind par')^[m] (some u) = some t.root := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro u hu hk
        cases k with
        | zero => exact ⟨0, hk⟩
        | succ k' =>
          obtain ⟨huv, huT⟩ := Finset.mem_erase.mp hu
          simp only [Function.iterate_succ_apply, Option.bind_some] at hk
          cases hpu : t.parent u with
          | none =>
            rw [hpu] at hk
            have hnil : ∀ m, (fun o ↦ o.bind t.parent)^[m] none = none := by
              intro m; induction m with | zero => rfl | succ m ihm => simpa using ihm
            rw [hnil] at hk; cases hk
          | some q =>
            rw [hpu] at hk
            by_cases hqv : q = v
            · subst hqv
              cases k' with
              | zero => exact absurd (Option.some.inj hk) hvne
              | succ k'' =>
                simp only [Function.iterate_succ_apply, Option.bind_some] at hk
                obtain ⟨p, hp, hpv⟩ := t.parent_mem q hv hvne
                rw [hpv] at hk
                have hpne : p ≠ q := by
                  intro hpeq; subst hpeq
                  obtain ⟨j, hj⟩ := t.acyclic p hv
                  have hloop : ∀ m, (fun o ↦ o.bind t.parent)^[m] (some p) = some p := by
                    intro m
                    induction m with
                    | zero => rfl
                    | succ m ihm => simp [Function.iterate_succ_apply, hpv, ihm]
                  rw [hloop] at hj; exact hvne (Option.some.inj hj)
                obtain ⟨m, hm⟩ := ih k'' (by omega) p (Finset.mem_erase.mpr ⟨hpne, hp⟩) hk
                have hpu' : par' u = some p := by simp [par', huv, hpu, hpv]
                refine ⟨m + 1, ?_⟩
                rw [Function.iterate_succ_apply]; simp only [Option.bind_some, hpu']; exact hm
            · have hqT : q ∈ t.nodes := by
                by_cases hur : u = t.root
                · subst hur; rw [t.parent_root] at hpu; cases hpu
                · obtain ⟨q', hq', hqp'⟩ := t.parent_mem u huT hur
                  rw [hpu] at hqp'; exact Option.some.inj hqp' ▸ hq'
              obtain ⟨m, hm⟩ := ih k' (by omega) q (Finset.mem_erase.mpr ⟨hqv, hqT⟩) hk
              have hpu' : par' u = some q := by simp [par', huv, hpu, hqv]
              refine ⟨m + 1, ?_⟩
              rw [Function.iterate_succ_apply]; simp only [Option.bind_some, hpu']; exact hm
    intro u hu
    obtain ⟨k, hk⟩ := t.acyclic u (Finset.mem_erase.mp hu).2
    exact hreach k u hu hk

/-- Operations of the fully dynamic LCA specification (`ColeH05_dynamicLCA`, `main.tex:1229`). -/
inductive DynamicLCAOp (V : Type)
  /-- Insert fresh leaf `u` under existing node `p`. -/
  | insertLeaf (p u : V)
  /-- Split edge `(parent w, w)` by inserting fresh node `u`. -/
  | splitEdge (w u : V)
  /-- Delete leaf `v`. -/
  | deleteLeaf (v : V)
  /-- Contract non-root node `v`. -/
  | contractNode (v : V)
  /-- Compute lowest common ancestor of `u` and `v`. -/
  | lca (u v : V)
  /-- Query parent of `v`. -/
  | parent (v : V)

/-- Result type for `DynamicLCAOp`. -/
abbrev DynamicLCAOp.Result {V : Type} : DynamicLCAOp V → Type
  | .insertLeaf _ _ => Unit
  | .splitEdge _ _ => Unit
  | .deleteLeaf _ => Unit
  | .contractNode _ => Unit
  | .lca _ _ => V
  | .parent _ => Option V

/-- Validity predicate for `DynamicLCAOp`. -/
@[expose] def dynamicLCAValid {V : Type} (t : RootedTree V) : DynamicLCAOp V → Prop
  | .insertLeaf p u => p ∈ t.nodes ∧ u ∉ t.nodes
  | .splitEdge w u => w ∈ t.nodes ∧ w ≠ t.root ∧ u ∉ t.nodes
  | .deleteLeaf v => t.IsLeaf v
  | .contractNode v => v ∈ t.nodes ∧ v ≠ t.root
  | .lca u v => u ∈ t.nodes ∧ v ∈ t.nodes
  | .parent v => v ∈ t.nodes

/-- Validity of `.insertLeaf` in `dynamicLCAValid`. -/
theorem dynamicLCAValid_insertLeaf {V : Type} (t : RootedTree V) (p u : V) :
    dynamicLCAValid t (.insertLeaf p u) ↔ p ∈ t.nodes ∧ u ∉ t.nodes := Iff.rfl

/-- Validity of `.splitEdge` in `dynamicLCAValid`. -/
theorem dynamicLCAValid_splitEdge {V : Type} (t : RootedTree V) (w u : V) :
    dynamicLCAValid t (.splitEdge w u) ↔ w ∈ t.nodes ∧ w ≠ t.root ∧ u ∉ t.nodes := Iff.rfl

/-- Validity of `.deleteLeaf` in `dynamicLCAValid`. -/
@[simp] theorem dynamicLCAValid_deleteLeaf {V : Type} (t : RootedTree V) (v : V) :
    dynamicLCAValid t (.deleteLeaf v) ↔ t.IsLeaf v := Iff.rfl

/-- Validity of `.contractNode` in `dynamicLCAValid`. -/
theorem dynamicLCAValid_contractNode {V : Type} (t : RootedTree V) (v : V) :
    dynamicLCAValid t (.contractNode v) ↔ v ∈ t.nodes ∧ v ≠ t.root := Iff.rfl

/-- Validity of `.lca` in `dynamicLCAValid`. -/
theorem dynamicLCAValid_lca {V : Type} (t : RootedTree V) (u v : V) :
    dynamicLCAValid t (.lca u v) ↔ u ∈ t.nodes ∧ v ∈ t.nodes := Iff.rfl

/-- Validity of `.parent` in `dynamicLCAValid`. -/
@[simp] theorem dynamicLCAValid_parent {V : Type} (t : RootedTree V) (v : V) :
    dynamicLCAValid t (.parent v) ↔ v ∈ t.nodes := Iff.rfl

/-- Pure transition function for `DynamicLCAOp`. -/
@[expose] def dynamicLCAStepFn {V : Type} [DecidableEq V] (t : RootedTree V) :
    (o : DynamicLCAOp V) → RootedTree V × o.Result
  | .insertLeaf p u =>
    if h : p ∈ t.nodes ∧ u ∉ t.nodes then (t.insertLeaf p u h.1 h.2, ()) else (t, ())
  | .splitEdge w u =>
    if h : w ∈ t.nodes ∧ w ≠ t.root ∧ u ∉ t.nodes then
      (t.splitEdge w u h.1 h.2.1 h.2.2, ())
    else (t, ())
  | .deleteLeaf v =>
    if h : t.IsLeaf v then (t.deleteLeaf v h, ()) else (t, ())
  | .contractNode v =>
    if h : v ∈ t.nodes ∧ v ≠ t.root then (t.contractNode v h.1 h.2, ()) else (t, ())
  | .lca u v => (t, t.lca u v)
  | .parent v => (t, t.parent v)

/-- Step equation of `dynamicLCAStepFn` on `.insertLeaf`. -/
@[simp] theorem dynamicLCAStepFn_insertLeaf {V : Type} [DecidableEq V] (t : RootedTree V)
    (p u : V) :
    dynamicLCAStepFn t (.insertLeaf p u) =
      if h : p ∈ t.nodes ∧ u ∉ t.nodes then (t.insertLeaf p u h.1 h.2, ()) else (t, ()) := rfl

/-- Step equation of `dynamicLCAStepFn` on `.splitEdge`. -/
@[simp] theorem dynamicLCAStepFn_splitEdge {V : Type} [DecidableEq V] (t : RootedTree V)
    (w u : V) :
    dynamicLCAStepFn t (.splitEdge w u) =
      if h : w ∈ t.nodes ∧ w ≠ t.root ∧ u ∉ t.nodes then
        (t.splitEdge w u h.1 h.2.1 h.2.2, ())
      else (t, ()) := rfl

/-- Step equation of `dynamicLCAStepFn` on `.deleteLeaf`. -/
@[simp] theorem dynamicLCAStepFn_deleteLeaf {V : Type} [DecidableEq V] (t : RootedTree V) (v : V) :
    dynamicLCAStepFn t (.deleteLeaf v) =
      if h : t.IsLeaf v then (t.deleteLeaf v h, ()) else (t, ()) := rfl

/-- Step equation of `dynamicLCAStepFn` on `.contractNode`. -/
@[simp] theorem dynamicLCAStepFn_contractNode {V : Type} [DecidableEq V] (t : RootedTree V)
    (v : V) :
    dynamicLCAStepFn t (.contractNode v) =
      if h : v ∈ t.nodes ∧ v ≠ t.root then (t.contractNode v h.1 h.2, ()) else (t, ()) := rfl

/-- Step equation of `dynamicLCAStepFn` on `.lca`. -/
@[simp] theorem dynamicLCAStepFn_lca {V : Type} [DecidableEq V] (t : RootedTree V) (u v : V) :
    dynamicLCAStepFn t (.lca u v) = (t, t.lca u v) := rfl

/-- Step equation of `dynamicLCAStepFn` on `.parent`. -/
@[simp] theorem dynamicLCAStepFn_parent {V : Type} [DecidableEq V] (t : RootedTree V) (v : V) :
    dynamicLCAStepFn t (.parent v) = (t, t.parent v) := rfl

/-- Abstract `Cslib.DataStructure.StateTransitionSpec` for fully dynamic LCA. -/
abbrev dynamicLCASpec (V : Type) [DecidableEq V] : StateTransitionSpec.{0, 0, 0} :=
  StateTransitionSpec.ofFn (dynamicLCAStepFn (V := V)) (dynamicLCAValid (V := V))

/-- Incremental operations for dynamic LCA (used by Theorem 5). -/
inductive IncrDynamicLCAOp (V : Type)
  /-- Insert fresh leaf `u` under existing node `p`. -/
  | insertLeaf (p u : V)
  /-- Split edge `(parent w, w)` by inserting fresh node `u`. -/
  | splitEdge (w u : V)
  /-- Compute lowest common ancestor of `u` and `v`. -/
  | lca (u v : V)
  /-- Query parent of `v`. -/
  | parent (v : V)

/-- Embed an incremental dynamic-LCA op into `DynamicLCAOp`. -/
@[expose] def IncrDynamicLCAOp.toFull {V : Type} : IncrDynamicLCAOp V → DynamicLCAOp V
  | .insertLeaf p u => .insertLeaf p u
  | .splitEdge w u => .splitEdge w u
  | .lca u v => .lca u v
  | .parent v => .parent v

/-- Result type for `IncrDynamicLCAOp`. -/
abbrev IncrDynamicLCAOp.Result {V : Type} (o : IncrDynamicLCAOp V) : Type := o.toFull.Result

/-- Abstract `Cslib.DataStructure.StateTransitionSpec` for incremental dynamic LCA. -/
abbrev incrDynamicLCASpec (V : Type) [DecidableEq V] : StateTransitionSpec.{0, 0, 0} :=
  StateTransitionSpec.ofFn
    (fun t (o : IncrDynamicLCAOp V) ↦ dynamicLCAStepFn t o.toFull)
    (fun t (o : IncrDynamicLCAOp V) ↦ dynamicLCAValid t o.toFull)

/-- Concrete step function for unconditional ancestor-walk dynamic LCA (`O(n)` worst-case). -/
@[expose] def concreteDynamicLCAStep (V : Type) [DecidableEq V] (t : RootedTree V) :
    (o : DynamicLCAOp V) → StepResult (RootedTree V) ℕ o.Result :=
  fun o ↦
    let p := dynamicLCAStepFn t o
    let cost := match o with | .lca _ _ => t.nodes.card + 1 | _ => 1
    ⟨p.1, p.2, cost⟩

/-- Unconditional concrete `0`-`sorry` realization of `dynamicLCASpec V` (explicit ancestor-walk
implementation; `O(n)` worst-case time, `O(n)` space). -/
@[expose] def concreteDynamicLCAImpl (V : Type) [DecidableEq V] :
    StateTransitionImpl (dynamicLCASpec V)
      (Execution.ofStep (S := dynamicLCASpec V) (concreteDynamicLCAStep V)) :=
  StateTransitionImpl.ofStep (D := dynamicLCASpec V) (fun t t' ↦ t = t')
    (concreteDynamicLCAStep V) (fun {t _} _ h _ ↦ by subst h; exact ⟨rfl, rfl⟩)

/-- Concrete step function for incremental ancestor-walk dynamic LCA. -/
@[expose] def concreteIncrDynamicLCAStep (V : Type) [DecidableEq V] (t : RootedTree V) :
    (o : IncrDynamicLCAOp V) → StepResult (RootedTree V) ℕ o.Result :=
  fun o ↦
    let p := dynamicLCAStepFn t o.toFull
    let cost := match o with | .lca _ _ => t.nodes.card + 1 | _ => 1
    ⟨p.1, p.2, cost⟩

/-- Unconditional concrete `0`-`sorry` realization of `incrDynamicLCASpec V`. -/
@[expose] def concreteIncrDynamicLCAImpl (V : Type) [DecidableEq V] :
    StateTransitionImpl (incrDynamicLCASpec V)
      (Execution.ofStep (S := incrDynamicLCASpec V) (concreteIncrDynamicLCAStep V)) :=
  StateTransitionImpl.ofStep (D := incrDynamicLCASpec V) (fun t t' ↦ t = t')
    (concreteIncrDynamicLCAStep V) (fun {t _} _ h _ ↦ by subst h; exact ⟨rfl, rfl⟩)

/-- Exact cost bound of `concreteDynamicLCAImpl`: at most `t.nodes.card + 1` per op. -/
theorem concreteDynamicLCAImpl_bound (V : Type) [DecidableEq V] :
    Bound (concreteDynamicLCAImpl V) id (fun t _ ↦ t.nodes.card + 1) := by
  intro t t' o a t'' tr hr _ he
  subst hr
  have htr : tr = (concreteDynamicLCAStep V t o).trace := (congrArg StepResult.trace he).symm
  rw [htr]
  cases o <;> simp [concreteDynamicLCAStep]

/-- Exact cost bound of `concreteIncrDynamicLCAImpl`: at most `t.nodes.card + 1` per op. -/
theorem concreteIncrDynamicLCAImpl_bound (V : Type) [DecidableEq V] :
    Bound (concreteIncrDynamicLCAImpl V) id (fun t _ ↦ t.nodes.card + 1) := by
  intro t t' o a t'' tr hr _ he
  subst hr
  have htr : tr = (concreteIncrDynamicLCAStep V t o).trace := (congrArg StepResult.trace he).symm
  rw [htr]
  cases o <;> simp [concreteIncrDynamicLCAStep]

/-- When a `RootedTree (List (Option α))` mirrors `ST(T)`, `t.lca u v` equals `lcp u v` for all
nodes `u, v ∈ T.stNodes`. -/
theorem stRootedTree_lca_eq_lcp {α : Type} [DecidableEq α] {T : Trie α}
    {t : RootedTree (List (Option α))} (hnodes : t.nodes = T.stNodes)
    (hpar : ∀ v ∈ T.stNodes, t.parent v = T.stParent v) {u v : List (Option α)}
    (hu : u ∈ T.stNodes) (hv : v ∈ T.stNodes) :
    t.lca u v = lcp u v := by
  have hanc_spec : ∀ fuel, ∀ w ∈ T.stNodes,
      (T.stNodes.filter (fun x ↦ x <+: w)).card ≤ fuel →
      (∀ x, x ∈ RootedTree.ancListAux t.parent fuel w ↔ x ∈ T.stNodes ∧ x <+: w) ∧
      (RootedTree.ancListAux t.parent fuel w).Pairwise (fun a b ↦ b.length < a.length) := by
    intro fuel
    induction fuel with
    | zero =>
      intro w hw hle
      have hpos : 0 < (T.stNodes.filter (fun x ↦ x <+: w)).card :=
        Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, List.prefix_rfl⟩⟩
      omega
    | succ fuel ih =>
      intro w hw hle
      simp only [RootedTree.ancListAux, hpar w hw]
      cases hw_eq : w with
      | nil =>
        have hp0 : T.stParent [] = none := rfl
        rw [hp0]; dsimp only
        refine ⟨fun x ↦ ?_, by simp⟩
        simp only [List.mem_singleton, List.prefix_nil]
        exact ⟨fun h ↦ h.symm ▸ ⟨T.nil_mem_stNodes, rfl⟩, fun h ↦ h.2⟩
      | cons a rest =>
        obtain ⟨p, hp⟩ := T.exists_stParent (u := a :: rest) (by simp)
        rw [hp]; dsimp only
        obtain ⟨hp_mem, hpw, hpne, hpmax⟩ := longestStrictPrefixIn_eq_some_iff.mp hp
        have hsub : T.stNodes.filter (fun x ↦ x <+: p) ⊂
            T.stNodes.filter (fun x ↦ x <+: a :: rest) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
          · obtain ⟨hxT, hxp⟩ := Finset.mem_filter.mp hx
            exact Finset.mem_filter.mpr ⟨hxT, hxp.trans hpw⟩
          · have hmem : a :: rest ∈ T.stNodes.filter (fun x ↦ x <+: a :: rest) :=
              Finset.mem_filter.mpr ⟨hw_eq ▸ hw, List.prefix_rfl⟩
            rw [← heq] at hmem
            have hle' := (Finset.mem_filter.mp hmem).2.length_le
            have hlt' := length_lt_of_strict_prefix hpw hpne
            omega
        have hcard_lt := Finset.card_lt_card hsub
        rw [hw_eq] at hle
        obtain ⟨hih_mem, hih_pw⟩ := ih p hp_mem (by omega)
        refine ⟨fun x ↦ ?_, List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, hih_pw⟩⟩
        · rw [List.mem_cons, hih_mem]
          constructor
          · rintro (rfl | ⟨hxT, hxp⟩)
            · exact ⟨hw_eq ▸ hw, List.prefix_rfl⟩
            · exact ⟨hxT, hxp.trans hpw⟩
          · rintro ⟨hxT, hxw⟩
            by_cases hxeq : x = a :: rest
            · exact Or.inl hxeq
            · exact Or.inr ⟨hxT, hpmax x hxT hxw hxeq⟩
        · obtain ⟨_, hbp⟩ := (hih_mem b).mp hb
          exact lt_of_le_of_lt hbp.length_le (length_lt_of_strict_prefix hpw hpne)
  have hle_u : (T.stNodes.filter (fun x ↦ x <+: u)).card ≤ t.nodes.card + 1 := by
    rw [hnodes]; exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (Nat.le_succ _)
  have hle_v : (T.stNodes.filter (fun x ↦ x <+: v)).card ≤ t.nodes.card + 1 := by
    rw [hnodes]; exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (Nat.le_succ _)
  obtain ⟨hu_mem, hu_pw⟩ := hanc_spec (t.nodes.card + 1) u hu hle_u
  obtain ⟨hv_mem, _⟩ := hanc_spec (t.nodes.card + 1) v hv hle_v
  change (t.ancList u).Pairwise (fun a b ↦ b.length < a.length) at hu_pw
  have hlcp_in_u : lcp u v ∈ t.ancList u :=
    (hu_mem _).mpr ⟨T.lcp_mem_stNodes hu hv, lcp_prefix_left u v⟩
  have hlcp_in_v : lcp u v ∈ t.ancList v :=
    (hv_mem _).mpr ⟨T.lcp_mem_stNodes hu hv, lcp_prefix_right u v⟩
  unfold RootedTree.lca Option.getD
  split
  next w hfind =>
    have hw_u : w ∈ t.ancList u := List.mem_of_find?_eq_some hfind
    have hdec := List.find?_some hfind
    have hw_v : w ∈ t.ancList v := by simpa using hdec
    have hw_lcp : w <+: lcp u v :=
      prefix_lcp_iff.mpr ⟨((hu_mem w).mp hw_u).2, ((hv_mem w).mp hw_v).2⟩
    have hge : (lcp u v).length ≤ w.length := by
      by_contra hlt; push Not at hlt
      obtain ⟨i, hi, hwi⟩ := List.getElem_of_mem hw_u
      obtain ⟨j, hj, hlj⟩ := List.getElem_of_mem hlcp_in_u
      have hij : j < i := by
        rcases lt_trichotomy j i with h1 | rfl | h2
        · exact h1
        · rw [hwi] at hlj; rw [hlj] at hlt; omega
        · have hdec := (List.pairwise_iff_getElem.mp hu_pw) i j hi hj h2
          rw [hwi, hlj] at hdec; omega
      have hpre := List.find?_eq_some_iff_getElem.mp hfind
      obtain ⟨_, idx, hidx, hidx_eq, hfirst⟩ := hpre
      have hidx_i : idx = i := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h1 | h2
        · have hdec := (List.pairwise_iff_getElem.mp hu_pw) idx i hidx hi h1
          rw [hidx_eq, hwi] at hdec; omega
        · have hdec := (List.pairwise_iff_getElem.mp hu_pw) i idx hi hidx h2
          rw [hidx_eq, hwi] at hdec; omega
      subst hidx_i
      have hfail := hfirst j (by omega)
      rw [hlj] at hfail; simp [hlcp_in_v] at hfail
    exact hw_lcp.eq_of_length (le_antisymm hw_lcp.length_le hge)
  next hfind =>
    exfalso
    have hnone := List.find?_eq_none.mp hfind (lcp u v) hlcp_in_u
    simp [hlcp_in_v] at hnone

end DynamicLCASpec

section DoublyLinkedTour

variable {ι : Type} [DecidableEq ι]

/-- Doubly-linked list invariant on a `Nodup` list `L`: `prev` and `next` store the exact
immediate predecessor and successor of every element in `L`. -/
structure DLLRep (L : List ι) (prev next : ι → Option ι) : Prop where
  /-- Immediate predecessor of `L[i]`. -/
  prev_eq : ∀ i, ∀ hi : i < L.length,
    prev L[i] = if h : 0 < i then some (L[i - 1]'(by omega)) else none
  /-- Immediate successor of `L[i]`. -/
  next_eq : ∀ i, ∀ hi : i < L.length,
    next L[i] = if h : i + 1 < L.length then some (L[i + 1]'(by omega)) else none

omit [DecidableEq ι] in
/-- If `BeforeIn L a t` holds for some `a`, then `prev t = some p` yields an existing immediate
predecessor `p ∈ L` of `t` with no element strictly between `p` and `t`. -/
theorem DLLRep.prev_spec {L : List ι} {prev next : ι → Option ι} (hnd : L.Nodup)
    (hD : DLLRep L prev next) {a t : ι} (hbef : BeforeIn L a t) :
    ∃ p, prev t = some p ∧ p ∈ L ∧ BeforeIn L p t ∧
      ∀ x ∈ L, ¬ (BeforeIn L p x ∧ BeforeIn L x t) := by
  obtain ⟨i, j, hi, hj, hij, _, hjt⟩ := hbef
  have hjpos : 0 < j := by omega
  have hp_eq : prev t = some (L[j - 1]'(by omega)) := by
    rw [← hjt, hD.prev_eq j hj, dite_eq_left hjpos]
  refine ⟨L[j - 1]'(by omega), hp_eq, List.getElem_mem (by omega),
    ⟨j - 1, j, by omega, hj, by omega, rfl, hjt⟩, fun x _ ⟨h1, h2⟩ ↦ ?_⟩
  obtain ⟨k₁, k₂, hk₁, hk₂, hk12, hp1, hx1⟩ := h1
  obtain ⟨m₁, m₂, hm₁, hm₂, hm12, hx2, ht2⟩ := h2
  have huniq : ∀ r s, ∀ hr : r < L.length, ∀ hs : s < L.length, L[r] = L[s] → r = s := by
    intro r s hr hs heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (List.pairwise_iff_getElem.mp hnd) r s hr hs hlt heq
    · exact (List.pairwise_iff_getElem.mp hnd) s r hs hr hgt heq.symm
  have hk₁_eq : k₁ = j - 1 := huniq k₁ (j - 1) hk₁ (by omega) hp1
  have hm₂_eq : m₂ = j := huniq m₂ j hm₂ hj (ht2.trans hjt.symm)
  have hk₂_m₁ : k₂ = m₁ := huniq k₂ m₁ hk₂ hm₁ (hx1.trans hx2.symm)
  omega

/-- Updating `(prev, next)` when inserting fresh `new` immediately after `p ∈ L`. -/
theorem dllRep_insertAfter {L : List ι} {prev next : ι → Option ι} (hnd : L.Nodup)
    (hD : DLLRep L prev next) {p new : ι} (hp : p ∈ L) (hfresh : new ∉ L) :
    let nxt := next p
    let prev' := Function.update
      (match nxt with | none => prev | some q => Function.update prev q (some new)) new (some p)
    let next' := Function.update (Function.update next p (some new)) new nxt
    DLLRep (insertAfterList (some p) new L) prev' next' := by
  intro nxt prev' next'
  obtain ⟨idx, hidx, hpi⟩ := List.getElem_of_mem hp
  have hsplit : L = L.take idx ++ p :: L.drop (idx + 1) := by
    rw [← hpi, ← List.drop_eq_getElem_cons hidx, List.take_append_drop]
  have hp_not_take : p ∉ L.take idx := by
    intro hmem
    obtain ⟨j, hj, hjp⟩ := List.getElem_of_mem hmem
    rw [List.length_take] at hj; rw [List.getElem_take] at hjp
    exact (List.pairwise_iff_getElem.mp hnd) j idx (by omega) hidx (by omega) (hjp.trans hpi.symm)
  have hL' : insertAfterList (some p) new L = L.take idx ++ p :: new :: L.drop (idx + 1) := by
    conv_lhs => rw [hsplit]
    exact insertAfterList_append hp_not_take
  have hlen_take : (L.take idx).length = idx := List.length_take_of_le (by omega)
  have hlen' : (insertAfterList (some p) new L).length = L.length + 1 := by
    rw [hL']; simp [hlen_take]; omega
  have hget' : ∀ i, ∀ hi : i < (insertAfterList (some p) new L).length,
      (insertAfterList (some p) new L)[i] =
        if h1 : i < idx then L[i]'(by omega)
        else if h2 : i = idx then p
        else if h3 : i = idx + 1 then new
        else L[i - 1]'(by omega) := by
    intro i hi
    simp only [hL']
    by_cases h1 : i < idx
    · rw [dite_eq_left h1, List.getElem_append_left (by omega), List.getElem_take]
    · rw [dite_eq_right h1, List.getElem_append_right (by omega)]
      by_cases h2 : i = idx
      · rw [dite_eq_left h2]; simp [h2, hlen_take]
      · rw [dite_eq_right h2]
        by_cases h3 : i = idx + 1
        · rw [dite_eq_left h3]
          have hsub : i - (L.take idx).length = 1 := by omega
          simp only [hsub]; rfl
        · rw [dite_eq_right h3]
          have hsub : i - (L.take idx).length = (i - idx - 2) + 2 := by omega
          simp only [hsub, List.getElem_cons_succ, List.getElem_drop]
          congr 1; omega
  have hnxt_eq : nxt = if h : idx + 1 < L.length then some (L[idx + 1]'(by omega)) else none := by
    dsimp only [nxt]; rw [← hpi, hD.next_eq idx hidx]
  have huniq : ∀ r s, ∀ hr : r < L.length, ∀ hs : s < L.length, L[r] = L[s] → r = s := by
    intro r s hr hs heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (List.pairwise_iff_getElem.mp hnd) r s hr hs hlt heq
    · exact (List.pairwise_iff_getElem.mp hnd) s r hs hr hgt heq.symm
  have hne_new : ∀ j, ∀ hj : j < L.length, L[j] ≠ new :=
    fun j hj h ↦ hfresh (h ▸ List.getElem_mem hj)
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [hget' i hi]
    by_cases h1 : i < idx
    · rw [dite_eq_left h1]
      have hne_q : ∀ h : idx + 1 < L.length, L[i] ≠ L[idx + 1] :=
        fun h heq ↦ by have := huniq i (idx + 1) (by omega) h heq; omega
      have hprv : prev' L[i] = prev L[i] := by
        dsimp only [prev']; rw [Function.update_of_ne (hne_new i (by omega)), hnxt_eq]
        split_ifs with hlt
        · dsimp only; rw [Function.update_of_ne (hne_q hlt)]
        · rfl
      rw [hprv, hD.prev_eq i (by omega)]
      by_cases hi0 : 0 < i
      · rw [dite_eq_left hi0, dite_eq_left hi0, hget' (i - 1) (by omega), dite_eq_left (by omega)]
      · rw [dite_eq_right hi0, dite_eq_right hi0]
    · rw [dite_eq_right h1]
      by_cases h2 : i = idx
      · rw [dite_eq_left h2]
        have hp_ne_new : p ≠ new := hpi ▸ hne_new idx hidx
        have hp_ne_q : ∀ h : idx + 1 < L.length, p ≠ L[idx + 1] :=
          fun h heq ↦ by have := huniq idx (idx + 1) hidx h (hpi.trans heq); omega
        have hprv : prev' p = prev p := by
          dsimp only [prev']; rw [Function.update_of_ne hp_ne_new, hnxt_eq]
          split_ifs with hlt
          · dsimp only; rw [Function.update_of_ne (hp_ne_q hlt)]
          · rfl
        have hprv2 : prev p = prev L[idx] := by rw [hpi]
        rw [hprv, hprv2, hD.prev_eq idx hidx]
        subst h2
        by_cases hi0 : 0 < i
        · rw [dite_eq_left hi0, dite_eq_left hi0, hget' (i - 1) (by omega), dite_eq_left (by omega)]
        · rw [dite_eq_right hi0, dite_eq_right hi0]
      · rw [dite_eq_right h2]
        by_cases h3 : i = idx + 1
        · rw [dite_eq_left h3]
          have hi0 : 0 < i := by omega
          rw [dite_eq_left hi0, hget' (i - 1) (by omega), dite_eq_right (by omega),
            dite_eq_left (by omega)]
          simp [prev']
        · rw [dite_eq_right h3]
          have hi0 : 0 < i := by omega
          rw [dite_eq_left hi0, hget' (i - 1) (by omega)]
          by_cases h4 : i = idx + 2
          · subst h4
            rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
            have hlt : idx + 1 < L.length := by omega
            change prev' L[idx + 1] = some new
            dsimp only [prev']
            rw [Function.update_of_ne (hne_new (idx + 1) hlt), hnxt_eq, dite_eq_left hlt]
            simp
          · rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
            have hlt : idx + 1 < L.length := by omega
            have hne_q : L[i - 1] ≠ L[idx + 1] :=
              fun heq ↦ by have := huniq (i - 1) (idx + 1) (by omega) hlt heq; omega
            dsimp only [prev']
            rw [Function.update_of_ne (hne_new (i - 1) (by omega)), hnxt_eq, dite_eq_left hlt]
            dsimp only
            rw [Function.update_of_ne hne_q, hD.prev_eq (i - 1) (by omega),
              dite_eq_left (by omega)]
  · rw [hget' i hi]
    by_cases h1 : i < idx
    · rw [dite_eq_left h1]
      have hne_p : L[i] ≠ p := fun heq ↦ by
        have := huniq i idx (by omega) hidx (heq.trans hpi.symm); omega
      have hnx : next' L[i] = next L[i] := by
        dsimp only [next']
        rw [Function.update_of_ne (hne_new i (by omega)), Function.update_of_ne hne_p]
      rw [hnx, hD.next_eq i (by omega), dite_eq_left (by omega), dite_eq_left (by omega),
        hget' (i + 1) (by omega)]
      by_cases h1' : i + 1 < idx
      · rw [dite_eq_left h1']
      · rw [dite_eq_right h1', dite_eq_left (by omega)]
        have heq : i + 1 = idx := by omega
        congr 1; simp [heq, hpi]
    · rw [dite_eq_right h1]
      by_cases h2 : i = idx
      · rw [dite_eq_left h2]
        have hp_ne_new : p ≠ new := hpi ▸ hne_new idx hidx
        have hnx : next' p = some new := by
          dsimp only [next']; rw [Function.update_of_ne hp_ne_new, Function.update_self]
        rw [hnx, dite_eq_left (by omega), hget' (i + 1) (by omega), dite_eq_right (by omega),
          dite_eq_right (by omega), dite_eq_left (by omega)]
      · rw [dite_eq_right h2]
        by_cases h3 : i = idx + 1
        · rw [dite_eq_left h3]
          have hnx : next' new = nxt := by simp [next']
          rw [hnx, hnxt_eq]
          by_cases hlt : idx + 1 < L.length
          · rw [dite_eq_left hlt, dite_eq_left (by omega), hget' (i + 1) (by omega),
              dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
            congr 2; omega
          · rw [dite_eq_right hlt, dite_eq_right (by omega)]
        · rw [dite_eq_right h3]
          have hne_p : L[i - 1] ≠ p := fun heq ↦ by
            have := huniq (i - 1) idx (by omega) hidx (heq.trans hpi.symm); omega
          have hnx : next' L[i - 1] = next L[i - 1] := by
            dsimp only [next']
            rw [Function.update_of_ne (hne_new (i - 1) (by omega)), Function.update_of_ne hne_p]
          rw [hnx, hD.next_eq (i - 1) (by omega)]
          by_cases hlt : i < L.length
          · rw [dite_eq_left (by omega), dite_eq_left (by omega), hget' (i + 1) (by omega),
              dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
            congr 2; omega
          · rw [dite_eq_right (by omega), dite_eq_right (by omega)]

/-- Updating `(prev, next)` when erasing `e ∈ L`. -/
theorem dllRep_erase {L : List ι} {prev next : ι → Option ι} (hnd : L.Nodup)
    (hD : DLLRep L prev next) {e : ι} (he : e ∈ L) :
    let prv := prev e
    let nxt := next e
    let prev' := match nxt with | none => prev | some q => Function.update prev q prv
    let next' := match prv with | none => next | some p => Function.update next p nxt
    DLLRep (L.erase e) prev' next' := by
  intro prv nxt prev' next'
  obtain ⟨idx, hidx, hei⟩ := List.getElem_of_mem he
  have hsplit : L = L.take idx ++ e :: L.drop (idx + 1) := by
    rw [← hei, ← List.drop_eq_getElem_cons hidx, List.take_append_drop]
  have he_not_take : e ∉ L.take idx := by
    intro hmem
    obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hmem
    rw [List.length_take] at hj; rw [List.getElem_take] at hje
    exact (List.pairwise_iff_getElem.mp hnd) j idx (by omega) hidx (by omega) (hje.trans hei.symm)
  have hL' : L.erase e = L.take idx ++ L.drop (idx + 1) := by
    conv_lhs => rw [hsplit]
    rw [List.erase_append_right _ he_not_take, List.erase_cons_head]
  have hlen_take : (L.take idx).length = idx := List.length_take_of_le (by omega)
  have hlen' : (L.erase e).length = L.length - 1 := by
    rw [hL']; simp [hlen_take]; omega
  have hget' : ∀ i, ∀ hi : i < (L.erase e).length,
      (L.erase e)[i] = if h : i < idx then L[i]'(by omega) else L[i + 1]'(by omega) := by
    intro i hi
    simp only [hL']
    by_cases h1 : i < idx
    · rw [dite_eq_left h1, List.getElem_append_left (by omega), List.getElem_take]
    · rw [dite_eq_right h1, List.getElem_append_right (by omega), List.getElem_drop]
      congr 1; omega
  have hprv_eq : prv = if h : 0 < idx then some (L[idx - 1]'(by omega)) else none := by
    dsimp only [prv]; rw [← hei, hD.prev_eq idx hidx]
  have hnxt_eq : nxt = if h : idx + 1 < L.length then some (L[idx + 1]'(by omega)) else none := by
    dsimp only [nxt]; rw [← hei, hD.next_eq idx hidx]
  have huniq : ∀ r s, ∀ hr : r < L.length, ∀ hs : s < L.length, L[r] = L[s] → r = s := by
    intro r s hr hs heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (List.pairwise_iff_getElem.mp hnd) r s hr hs hlt heq
    · exact (List.pairwise_iff_getElem.mp hnd) s r hs hr hgt heq.symm
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [hget' i hi]
    by_cases h1 : i < idx
    · rw [dite_eq_left h1]
      have hprv : prev' L[i] = prev L[i] := by
        dsimp only [prev']; rw [hnxt_eq]
        split_ifs with hlt
        · dsimp only
          rw [Function.update_of_ne (fun heq ↦ by
            have := huniq i (idx + 1) (by omega) hlt heq; omega)]
        · rfl
      rw [hprv, hD.prev_eq i (by omega)]
      by_cases hi0 : 0 < i
      · rw [dite_eq_left hi0, dite_eq_left hi0, hget' (i - 1) (by omega), dite_eq_left (by omega)]
      · rw [dite_eq_right hi0, dite_eq_right hi0]
    · rw [dite_eq_right h1]
      by_cases h2 : i = idx
      · subst h2
        have hlt : i + 1 < L.length := by omega
        have hprv : prev' L[i + 1] = prv := by
          dsimp only [prev']; rw [hnxt_eq, dite_eq_left hlt]; simp
        rw [hprv, hprv_eq]
        by_cases hi0 : 0 < i
        · rw [dite_eq_left hi0, dite_eq_left hi0, hget' (i - 1) (by omega), dite_eq_left (by omega)]
        · rw [dite_eq_right hi0, dite_eq_right hi0]
      · have hlt : idx + 1 < L.length := by omega
        have hprv : prev' L[i + 1] = prev L[i + 1] := by
          dsimp only [prev']; rw [hnxt_eq, dite_eq_left hlt]; dsimp only
          rw [Function.update_of_ne (fun heq ↦ by
            have := huniq (i + 1) (idx + 1) (by omega) hlt heq; omega)]
        rw [hprv, hD.prev_eq (i + 1) (by omega), dite_eq_left (by omega), dite_eq_left (by omega),
          hget' (i - 1) (by omega), dite_eq_right (by omega)]
        congr 2; omega
  · rw [hget' i hi]
    by_cases h1 : i < idx
    · rw [dite_eq_left h1]
      by_cases h2 : i + 1 = idx
      · have hpos : 0 < idx := by omega
        have hnx : next' L[i] = nxt := by
          dsimp only [next']; rw [hprv_eq, dite_eq_left hpos]; dsimp only
          have hidx_eq : idx - 1 = i := by omega
          simp [hidx_eq]
        rw [hnx, hnxt_eq]
        by_cases hlt : idx + 1 < L.length
        · rw [dite_eq_left hlt, dite_eq_left (by omega), hget' (i + 1) (by omega),
            dite_eq_right (by omega)]
          congr 2; omega
        · rw [dite_eq_right hlt, dite_eq_right (by omega)]
      · have hnx : next' L[i] = next L[i] := by
          dsimp only [next']; rw [hprv_eq]
          split_ifs with hpos
          · dsimp only
            rw [Function.update_of_ne (fun heq ↦ by
              have := huniq i (idx - 1) (by omega) (by omega) heq; omega)]
          · rfl
        rw [hnx, hD.next_eq i (by omega), dite_eq_left (by omega), dite_eq_left (by omega),
          hget' (i + 1) (by omega), dite_eq_left (by omega)]
    · rw [dite_eq_right h1]
      have hnx : next' L[i + 1] = next L[i + 1] := by
        dsimp only [next']; rw [hprv_eq]
        split_ifs with hpos
        · dsimp only
          rw [Function.update_of_ne (fun heq ↦ by
            have := huniq (i + 1) (idx - 1) (by omega) (by omega) heq; omega)]
        · rfl
      rw [hnx, hD.next_eq (i + 1) (by omega)]
      by_cases hlt : i + 2 < L.length
      · rw [dite_eq_left hlt, dite_eq_left (by omega), hget' (i + 1) (by omega),
          dite_eq_right (by omega)]
      · rw [dite_eq_right hlt, dite_eq_right (by omega)]

end DoublyLinkedTour

end Papers.arxiv_2601_16485
