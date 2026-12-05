module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slim Barkallah, Luke Bailey, Kaiyue Wen,
   Mohammed Abouzaid, Tengyu Ma, "Pseudo-Formalization for Automatic Proof Verification",
   arXiv:2605.20531, https://arxiv.org/abs/2605.20531. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Computability.Machines.Turing.SingleTape.Deterministic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Relation

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pseudo-Formal Proofs, Good Proofs, and Block-Wise Verifiers

This module formalizes Definitions 1, 2, and 3 of Barkallah et al. (arXiv:2605.20531):

- **Definition 1** (`def:pf-proof`): `ProofModule`, `IsDAG` (over Mathlib's `Digraph`),
  `RootedForest` (with proved acyclicity, bounded depth `< n`, and canonical left-to-right
  depth-first order `dfsOrder`), `PseudoFormalProof`, and `availablePremises`.
- **Definition 2** (`def:good-pf-proof`): `PseudoFormalProof.IsGood`, bounding scope depth by
  `D < n` and premises, conclusion, and proof string lengths by `L`.
- **Definition 3** (`def:block-wise-verifier`): `ModuleContext`, canonical left-to-right DFS
  context extraction `PseudoFormalProof.moduleContext`, lossless serialization `serializeContext`
  over `ContextSymbol α`, the serialized length bound `serializeContext_length_le`, and
  `BlockWiseVerifier` backed by `Cslib.Turing.SingleTapeTM (ContextSymbol α)`.

## Main definitions

- `ProofModule`, `IsDAG`, `RootedForest`, `RootedForest.dfsOrder`, `PseudoFormalProof`.
- `PseudoFormalProof.IsGood`: `(D, L)`-good Pseudo-Formal proof.
- `ModuleContext`, `ContextSymbol`, `serializeContext`, `BlockWiseVerifier`.

## Main results

- `RootedForest.depth_lt_n`: every node in a rooted forest on `Fin n` has depth `< n`.
- `RootedForest.mem_dfsOrder`, `RootedForest.dfsOrder_nodup`: the canonical left-to-right DFS
  traversal visits every vertex of the scope forest exactly once.
- `serializeContext_injective`: the module-context serialization is injective.
- `PseudoFormalProof.IsGood.serializeContext_length_le`: for a `(D, L)`-good proof with `1 ≤ L`,
  every module context serializes to length at most `7 * L * (L + D + 1)`.
-/

public section

namespace Papers.arxiv_2605_20531

open Cslib.Turing

/-- A proof module `(P, c, π)` whose premises `P`, conclusion `c`, and proof `π` are represented as
sequences of characters over a finite alphabet `α` (Definition 1, `def:pf-proof`). -/
@[ext]
structure ProofModule (α : Type) where
  /-- Natural-language premises string `P`. -/
  premises : List α
  /-- Natural-language conclusion string `c`. -/
  conclusion : List α
  /-- Natural-language proof string `π`. -/
  proof : List α

/-- A directed graph `G : Digraph V` is acyclic (a DAG) when its transitive closure is
irreflexive, i.e., no vertex has a non-empty directed cycle back to itself. -/
@[expose] def IsDAG {V : Type*} (G : Digraph V) : Prop :=
  ∀ v : V, ¬ Relation.TransGen G.Adj v v

/-- A rooted scope-inheritance forest `T` on `Fin n` (Definition 1, `def:pf-proof`), specified by
a partial parent map `parent : Fin n → Option (Fin n)` (so no module inherits from two parents)
whose parent relation is acyclic. -/
@[ext]
structure RootedForest (n : ℕ) where
  /-- Immediate scope-inheritance parent of each node (`none` for a root). -/
  parent : Fin n → Option (Fin n)
  /-- Acyclicity of the parent relation (no module is its own proper ancestor). -/
  acyclic : ∀ v : Fin n, ¬ Relation.TransGen (fun a b ↦ parent a = some b) v v

namespace RootedForest

/-- The parent relation `a ↦ b` (`F.parent a = some b`) as a `Digraph (Fin n)`. -/
def toDigraph {n : ℕ} (F : RootedForest n) : Digraph (Fin n) where
  Adj a b := F.parent a = some b

lemma toDigraph_isDAG {n : ℕ} (F : RootedForest n) : IsDAG F.toDigraph :=
  F.acyclic

/-- Iterate the parent pointer `k` times starting from `v`. -/
def parentIter {n : ℕ} (F : RootedForest n) (v : Fin n) : ℕ → Option (Fin n)
  | 0 => some v
  | k + 1 => (F.parentIter v k).bind F.parent

lemma parentIter_zero {n : ℕ} (F : RootedForest n) (v : Fin n) :
    F.parentIter v 0 = some v := by rfl

lemma parentIter_succ {n : ℕ} (F : RootedForest n) (v : Fin n) (k : ℕ) :
    F.parentIter v (k + 1) = (F.parentIter v k).bind F.parent := by rfl

private lemma parentIter_transGen {n : ℕ} (F : RootedForest n) (v : Fin n) :
    ∀ {a b : ℕ} {u w : Fin n}, a < b →
      F.parentIter v a = some u → F.parentIter v b = some w →
      Relation.TransGen (fun x y ↦ F.parent x = some y) u w := by
  intro a b
  induction b with
  | zero => intro _ _ h; omega
  | succ b ih =>
    intro u w hab ha hb
    rw [parentIter_succ] at hb
    cases hprev : F.parentIter v b with
    | none => simp [hprev] at hb
    | some mid =>
      simp only [hprev, Option.bind_some] at hb
      by_cases hEq : a = b
      · subst hEq
        rw [ha] at hprev
        cases Option.some.inj hprev
        exact Relation.TransGen.single hb
      · have hlt : a < b := by omega
        exact Relation.TransGen.tail (ih hlt ha hprev) hb

private lemma parentIter_none_mono {n : ℕ} (F : RootedForest n) (v : Fin n) :
    ∀ {a b : ℕ}, a ≤ b → F.parentIter v a = none → F.parentIter v b = none := by
  intro a b hab ha
  induction b with
  | zero =>
    have h0 : a = 0 := by omega
    subst h0; exact ha
  | succ b ih =>
    by_cases hEq : a = b + 1
    · subst hEq; exact ha
    · rw [parentIter_succ, ih (by omega)]; rfl

/-- In any acyclic rooted forest on `Fin n`, iterating the parent pointer `n` times always exits
the forest (`none`). -/
theorem parentIter_n_eq_none {n : ℕ} (F : RootedForest n) (v : Fin n) :
    F.parentIter v n = none := by
  by_contra hne
  have hall : ∀ k : Fin (n + 1), (F.parentIter v k.val).isSome := by
    intro k
    cases h : F.parentIter v k.val with
    | some _ => rfl
    | none =>
      exact (hne (F.parentIter_none_mono v (Nat.le_of_lt_succ k.isLt) h)).elim
  let f : Fin (n + 1) → Fin n := fun k ↦ (F.parentIter v k.val).get (hall k)
  have hcard : Fintype.card (Fin n) < Fintype.card (Fin (n + 1)) := by simp
  obtain ⟨a, b, hab, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have ha_eq : F.parentIter v a.val = some (f a) := (Option.some_get (hall a)).symm
  have hb_eq : F.parentIter v b.val = some (f b) := (Option.some_get (hall b)).symm
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
  · rw [hfab] at ha_eq
    exact F.acyclic (f b) (F.parentIter_transGen v hlt ha_eq hb_eq)
  · rw [← hfab] at hb_eq
    exact F.acyclic (f a) (F.parentIter_transGen v hgt hb_eq ha_eq)

private lemma parentIter_succ_eq_parent {n : ℕ} (F : RootedForest n) {v p : Fin n}
    (hp : F.parent v = some p) (k : ℕ) :
    F.parentIter v (k + 1) = F.parentIter p k := by
  induction k with
  | zero => simp [parentIter, hp]
  | succ k ih => rw [parentIter_succ, ih, ← parentIter_succ]

/-- The strict ancestors of `v` in `F`: all `u` reachable from `v` via `≥ 1` parent steps. -/
noncomputable def ancestors {n : ℕ} (F : RootedForest n) (v : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun u ↦ Relation.TransGen (fun a b ↦ F.parent a = some b) v u

lemma mem_ancestors {n : ℕ} (F : RootedForest n) {v u : Fin n} :
    u ∈ F.ancestors v ↔ Relation.TransGen (fun a b ↦ F.parent a = some b) v u := by
  classical
  simp [ancestors]

lemma not_mem_ancestors_self {n : ℕ} (F : RootedForest n) (v : Fin n) :
    v ∉ F.ancestors v := by
  rw [mem_ancestors]
  exact F.acyclic v

private lemma transGen_cases_head {α : Type*} {r : α → α → Prop} {a b : α}
    (h : Relation.TransGen r a b) :
    r a b ∨ ∃ c, r a c ∧ Relation.TransGen r c b := by
  induction h with
  | single h1 => exact Or.inl h1
  | tail hprev hlast ih =>
    rcases ih with h1 | ⟨c, h1, h2⟩
    · exact Or.inr ⟨_, h1, Relation.TransGen.single hlast⟩
    · exact Or.inr ⟨c, h1, Relation.TransGen.tail h2 hlast⟩

lemma ancestors_eq_empty_of_parent_none {n : ℕ} (F : RootedForest n) {v : Fin n}
    (h : F.parent v = none) : F.ancestors v = ∅ := by
  ext u
  simp only [mem_ancestors, Finset.notMem_empty, iff_false]
  intro ht
  rcases transGen_cases_head ht with h1 | ⟨_, h1, _⟩ <;> (rw [h] at h1; cases h1)

lemma ancestors_eq_insert_of_parent_some {n : ℕ} (F : RootedForest n) {v p : Fin n}
    (h : F.parent v = some p) : F.ancestors v = insert p (F.ancestors p) := by
  ext u
  simp only [mem_ancestors, Finset.mem_insert]
  constructor
  · intro ht
    rcases transGen_cases_head ht with h1 | ⟨w, h1, h2⟩
    · rw [h] at h1; exact Or.inl (Option.some.inj h1).symm
    · rw [h] at h1; cases Option.some.inj h1; exact Or.inr h2
  · rintro (rfl | h2)
    · exact Relation.TransGen.single h
    · exact Relation.TransGen.head h h2

/-- Depth of a node `v` in `F`, defined as the number of its strict ancestors (`0` for roots). -/
noncomputable def depth {n : ℕ} (F : RootedForest n) (v : Fin n) : ℕ :=
  (F.ancestors v).card

lemma depth_eq_zero_of_parent_none {n : ℕ} (F : RootedForest n) {v : Fin n}
    (h : F.parent v = none) : F.depth v = 0 := by
  simp [depth, F.ancestors_eq_empty_of_parent_none h]

lemma depth_eq_succ_of_parent_some {n : ℕ} (F : RootedForest n) {v p : Fin n}
    (h : F.parent v = some p) : F.depth v = F.depth p + 1 := by
  rw [depth, depth, F.ancestors_eq_insert_of_parent_some h,
    Finset.card_insert_of_notMem (F.not_mem_ancestors_self p)]

/-- Every node in a rooted forest on `Fin n` has strictly fewer than `n` strict ancestors. -/
theorem depth_lt_n {n : ℕ} (F : RootedForest n) (v : Fin n) : F.depth v < n := by
  have hss : F.ancestors v ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_univ _, fun heq ↦ ?_⟩
    have hv : v ∈ F.ancestors v := by rw [heq]; exact Finset.mem_univ v
    exact F.not_mem_ancestors_self v hv
  simpa [depth] using Finset.card_lt_card hss

/-- Fuel-bounded left-to-right DFS pre-order traversal of the subtree rooted at `v`. -/
def dfsSubtree {n : ℕ} (F : RootedForest n) : ℕ → Fin n → List (Fin n)
  | 0, _ => []
  | fuel + 1, v =>
      v :: ((List.finRange n).filter fun u ↦ F.parent u == some v).flatMap (F.dfsSubtree fuel)

/-- Canonical left-to-right depth-first order of all vertices in the scope-inheritance forest `F`
(Definition 3, `def:block-wise-verifier`). -/
def dfsOrder {n : ℕ} (F : RootedForest n) : List (Fin n) :=
  ((List.finRange n).filter fun u ↦ F.parent u == none).flatMap (F.dfsSubtree n)

private lemma mem_dfsSubtree_iff {n : ℕ} (F : RootedForest n) :
    ∀ (fuel : ℕ) (r v : Fin n),
      v ∈ F.dfsSubtree fuel r →
        v = r ∨ Relation.TransGen (fun a b ↦ F.parent a = some b) v r := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; simp [dfsSubtree] at h
  | succ fuel ih =>
    intro r v hv
    simp only [dfsSubtree, List.mem_cons, List.mem_flatMap, List.mem_filter,
      List.mem_finRange, true_and, beq_iff_eq] at hv
    rcases hv with rfl | ⟨c, hc, hvc⟩
    · exact Or.inl rfl
    · rcases ih c v hvc with rfl | htr
      · exact Or.inr (Relation.TransGen.single hc)
      · exact Or.inr (Relation.TransGen.tail htr hc)

private lemma mem_dfsSubtree_of_depth {n : ℕ} (F : RootedForest n) :
    ∀ (d : ℕ) (v : Fin n), F.depth v = d →
      ∃ r : Fin n, F.parent r = none ∧ v ∈ F.dfsSubtree (n - F.depth r) r ∧
        (∀ fuel, F.depth v < fuel + F.depth r → v ∈ F.dfsSubtree fuel r) := by
  intro d
  induction d with
  | zero =>
    intro v hv
    have hnone : F.parent v = none := by
      cases hp : F.parent v with
      | none => rfl
      | some p =>
        have hsucc := F.depth_eq_succ_of_parent_some hp
        omega
    refine ⟨v, hnone, ?_, ?_⟩
    · have hpos : 0 < n - F.depth v := by have := F.depth_lt_n v; omega
      cases h : n - F.depth v with
      | zero => omega
      | succ k => simp [dfsSubtree]
    · intro fuel hfuel
      cases fuel with
      | zero => omega
      | succ k => simp [dfsSubtree]
  | succ d ih =>
    intro v hv
    cases hp : F.parent v with
    | none =>
      have h0 := F.depth_eq_zero_of_parent_none hp
      omega
    | some p =>
      have hdp : F.depth p = d := by
        have hsucc := F.depth_eq_succ_of_parent_some hp
        omega
      obtain ⟨r, hr_none, _, hr_all⟩ := ih p hdp
      have hdr : F.depth r = 0 := F.depth_eq_zero_of_parent_none hr_none
      have hgen : ∀ fuel, F.depth v < fuel + F.depth r → v ∈ F.dfsSubtree fuel r := by
        intro fuel hfuel
        have hstep : ∀ (f : ℕ) (x : Fin n),
            p ∈ F.dfsSubtree f x →
            F.depth p - F.depth x < f - 1 →
            v ∈ F.dfsSubtree f x := by
          intro f
          induction f with
          | zero => intro _ h; simp [dfsSubtree] at h
          | succ f ihf =>
            intro x hpx hrem
            simp only [dfsSubtree, List.mem_cons, List.mem_flatMap, List.mem_filter,
              List.mem_finRange, true_and, beq_iff_eq] at hpx ⊢
            rcases hpx with rfl | ⟨c, hc, hpc⟩
            · right
              refine ⟨v, hp, ?_⟩
              cases f with
              | zero => omega
              | succ f' => simp [dfsSubtree]
            · right
              have hdc : F.depth c = F.depth x + 1 := F.depth_eq_succ_of_parent_some hc
              have hle : F.depth c ≤ F.depth p := by
                rcases F.mem_dfsSubtree_iff f c p hpc with rfl | htr
                · exact le_rfl
                · have hsub : F.ancestors c ⊂ F.ancestors p := by
                    rw [Finset.ssubset_iff_subset_ne]
                    refine ⟨fun z hz ↦ ?_, fun heq ↦ ?_⟩
                    · exact (F.mem_ancestors).mpr
                        (Relation.TransGen.trans htr ((F.mem_ancestors).mp hz))
                    · have hc_mem : c ∈ F.ancestors p := (F.mem_ancestors).mpr htr
                      rw [← heq] at hc_mem
                      exact F.not_mem_ancestors_self c hc_mem
                  exact Nat.le_of_lt (Finset.card_lt_card hsub)
              exact ⟨c, hc, ihf c hpc (by omega)⟩
        have hpx : p ∈ F.dfsSubtree fuel r := hr_all fuel (by omega)
        exact hstep fuel r hpx (by omega)
      refine ⟨r, hr_none, hgen (n - F.depth r) ?_, hgen⟩
      have hlt := F.depth_lt_n v
      omega

/-- Every vertex `v : Fin n` appears in the canonical left-to-right DFS order `F.dfsOrder`. -/
theorem mem_dfsOrder {n : ℕ} (F : RootedForest n) (v : Fin n) : v ∈ F.dfsOrder := by
  obtain ⟨r, hr_none, hmem, _⟩ := F.mem_dfsSubtree_of_depth (F.depth v) v rfl
  have hdr : F.depth r = 0 := F.depth_eq_zero_of_parent_none hr_none
  rw [hdr, Nat.sub_zero] at hmem
  simp only [dfsOrder, List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and, beq_iff_eq]
  exact ⟨r, hr_none, hmem⟩

private lemma disjoint_dfsSubtree_of_ne {n : ℕ} (F : RootedForest n)
    {f₁ f₂ : ℕ} {r₁ r₂ : Fin n} (hne : r₁ ≠ r₂)
    (h1 : F.parent r₁ = F.parent r₂) :
    ∀ v, v ∈ F.dfsSubtree f₁ r₁ → v ∉ F.dfsSubtree f₂ r₂ := by
  intro v hv1 hv2
  have hdesc : ∀ {a b : Fin n},
      Relation.TransGen (fun x y ↦ F.parent x = some y) a b →
      ∃ k : ℕ, 0 < k ∧ F.parentIter a k = some b := by
    intro a b htr
    induction htr with
    | single h => exact ⟨1, by omega, by simp [parentIter, h]⟩
    | tail _ hstep ih =>
      obtain ⟨k, hk, hiter⟩ := ih
      exact ⟨k + 1, by omega, by rw [parentIter_succ, hiter]; exact hstep⟩
  have hr1 : ∃ k₁ : ℕ, F.parentIter v k₁ = some r₁ := by
    rcases F.mem_dfsSubtree_iff f₁ r₁ v hv1 with rfl | htr
    · exact ⟨0, rfl⟩
    · obtain ⟨k, _, hk⟩ := hdesc htr; exact ⟨k, hk⟩
  have hr2 : ∃ k₂ : ℕ, F.parentIter v k₂ = some r₂ := by
    rcases F.mem_dfsSubtree_iff f₂ r₂ v hv2 with rfl | htr
    · exact ⟨0, rfl⟩
    · obtain ⟨k, _, hk⟩ := hdesc htr; exact ⟨k, hk⟩
  obtain ⟨k₁, hk₁⟩ := hr1
  obtain ⟨k₂, hk₂⟩ := hr2
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · have htr := F.parentIter_transGen v hlt hk₁ hk₂
    have hle_depth : F.depth r₂ < F.depth r₁ := by
      have hss : F.ancestors r₂ ⊂ F.ancestors r₁ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun z hz ↦ (F.mem_ancestors).mpr
            (Relation.TransGen.trans htr ((F.mem_ancestors).mp hz)), fun heq ↦ ?_⟩
        have hmem : r₂ ∈ F.ancestors r₁ := (F.mem_ancestors).mpr htr
        rw [← heq] at hmem
        exact F.not_mem_ancestors_self r₂ hmem
      exact Finset.card_lt_card hss
    cases hp : F.parent r₁ with
    | none =>
      have h0 := F.depth_eq_zero_of_parent_none hp
      omega
    | some p =>
      have hp2 : F.parent r₂ = some p := h1.symm.trans hp
      rw [F.depth_eq_succ_of_parent_some hp, F.depth_eq_succ_of_parent_some hp2] at hle_depth
      omega
  · rw [hk₁] at hk₂
    exact hne (Option.some.inj hk₂)
  · have htr := F.parentIter_transGen v hgt hk₂ hk₁
    have hle_depth : F.depth r₁ < F.depth r₂ := by
      have hss : F.ancestors r₁ ⊂ F.ancestors r₂ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun z hz ↦ (F.mem_ancestors).mpr
            (Relation.TransGen.trans htr ((F.mem_ancestors).mp hz)), fun heq ↦ ?_⟩
        have hmem : r₁ ∈ F.ancestors r₂ := (F.mem_ancestors).mpr htr
        rw [← heq] at hmem
        exact F.not_mem_ancestors_self r₁ hmem
      exact Finset.card_lt_card hss
    cases hp : F.parent r₁ with
    | none =>
      have hp2 : F.parent r₂ = none := h1.symm.trans hp
      have h0 := F.depth_eq_zero_of_parent_none hp2
      omega
    | some p =>
      have hp2 : F.parent r₂ = some p := h1.symm.trans hp
      rw [F.depth_eq_succ_of_parent_some hp, F.depth_eq_succ_of_parent_some hp2] at hle_depth
      omega

private lemma dfsSubtree_nodup {n : ℕ} (F : RootedForest n) :
    ∀ (fuel : ℕ) (r : Fin n), (F.dfsSubtree fuel r).Nodup := by
  intro fuel
  induction fuel with
  | zero => intro _; simp [dfsSubtree]
  | succ fuel ih =>
    intro r
    rw [dfsSubtree, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · simp only [List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and, beq_iff_eq,
        not_exists, not_and]
      intro c hc hrc
      rcases F.mem_dfsSubtree_iff fuel c r hrc with rfl | htr
      · exact F.acyclic r (Relation.TransGen.single hc)
      · exact F.acyclic r (Relation.TransGen.tail htr hc)
    · rw [List.nodup_flatMap]
      refine ⟨fun c _ ↦ ih c, ?_⟩
      have hnod : ((List.finRange n).filter fun u ↦ F.parent u == some r).Nodup :=
        (List.nodup_finRange n).filter _
      refine List.Pairwise.imp_of_mem ?_ hnod
      intro a b ha hb hne
      simp only [List.mem_filter, List.mem_finRange, true_and, beq_iff_eq] at ha hb
      exact fun v hv1 hv2 ↦ F.disjoint_dfsSubtree_of_ne hne (ha.trans hb.symm) v hv1 hv2

/-- The canonical left-to-right DFS traversal `F.dfsOrder` has no duplicate vertices. -/
theorem dfsOrder_nodup {n : ℕ} (F : RootedForest n) : F.dfsOrder.Nodup := by
  rw [dfsOrder, List.nodup_flatMap]
  refine ⟨fun r _ ↦ F.dfsSubtree_nodup n r, ?_⟩
  have hnod : ((List.finRange n).filter fun u ↦ F.parent u == none).Nodup :=
    (List.nodup_finRange n).filter _
  refine List.Pairwise.imp_of_mem ?_ hnod
  intro a b ha hb hne
  simp only [List.mem_filter, List.mem_finRange, true_and, beq_iff_eq] at ha hb
  exact fun v hv1 hv2 ↦ F.disjoint_dfsSubtree_of_ne hne (ha.trans hb.symm) v hv1 hv2

end RootedForest

/-- A Pseudo-Formal proof `P = (V, G, T)` on `n` modules over character alphabet `α`
(Definition 1, `def:pf-proof`), consisting of `n` proof modules `(P_i, c_i, π_i)`, an acyclic
invocation-dependency digraph `G`, and a rooted scope-inheritance forest `T`. -/
structure PseudoFormalProof (α : Type) (n : ℕ) where
  /-- The sequence of `n` proof modules `v_i = (P_i, c_i, π_i)`. -/
  modules : Fin n → ProofModule α
  /-- Invocation-dependency directed graph `G`: `(v, u) ∈ E_G` iff `π_v` invokes `c_u`. -/
  depGraph : Digraph (Fin n)
  /-- Acyclicity of `G` (no circular proof invocation). -/
  depGraph_isDAG : IsDAG depGraph
  /-- Scope-inheritance forest `T` on `Fin n`. -/
  scopeForest : RootedForest n
  /-- Because each invoked dependency edge `(v, u) ∈ E_G` corresponds to an explicit invocation
  recorded in the proof text `π_v` (requiring at least one character per invoked lemma), the
  out-degree of every node `v` in `G` is bounded by `|π_v|`. -/
  dep_card_le_proof_length : ∀ v : Fin n,
    by classical exact (Finset.univ.filter fun u ↦ depGraph.Adj v u).card ≤ (modules v).proof.length

namespace PseudoFormalProof

/-- The dependency set `Dep_G(v) = {u ∈ V : (v, u) ∈ E_G}` of module `v`. -/
noncomputable def depSet {α : Type} {n : ℕ} (P : PseudoFormalProof α n) (v : Fin n) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun u ↦ P.depGraph.Adj v u

/-- Ancestors `Anc_T(v)` of module `v` listed in canonical left-to-right DFS order of `T`. -/
noncomputable def ancestorsDFS {α : Type} {n : ℕ} (P : PseudoFormalProof α n) (v : Fin n) :
    List (Fin n) := by
  classical
  exact P.scopeForest.dfsOrder.filter fun u ↦ decide (u ∈ P.scopeForest.ancestors v)

/-- Dependencies `Dep_G(v)` of module `v` listed in canonical left-to-right DFS order of `T`. -/
noncomputable def depsDFS {α : Type} {n : ℕ} (P : PseudoFormalProof α n) (v : Fin n) :
    List (Fin n) := by
  classical
  exact P.scopeForest.dfsOrder.filter fun u ↦ decide (u ∈ P.depSet v)

/-- The premises available to `π_v`, namely `P_v` together with all ancestor premises
`(P_u)_{u ∈ Anc_T(v)}` (Definition 1, `def:pf-proof`). -/
noncomputable def availablePremises {α : Type} {n : ℕ} (P : PseudoFormalProof α n) (v : Fin n) :
    List (List α) :=
  (P.modules v).premises :: (P.ancestorsDFS v).map fun u ↦ (P.modules u).premises

lemma ancestorsDFS_length {α : Type} {n : ℕ} (P : PseudoFormalProof α n) (v : Fin n) :
    (P.ancestorsDFS v).length = P.scopeForest.depth v := by
  classical
  have hnod : (P.ancestorsDFS v).Nodup := P.scopeForest.dfsOrder_nodup.filter _
  rw [← List.toFinset_card_of_nodup hnod]
  congr 1
  ext u
  simp [ancestorsDFS, P.scopeForest.mem_dfsOrder u]

lemma depsDFS_length {α : Type} {n : ℕ} (P : PseudoFormalProof α n) (v : Fin n) :
    (P.depsDFS v).length = (P.depSet v).card := by
  classical
  have hnod : (P.depsDFS v).Nodup := P.scopeForest.dfsOrder_nodup.filter _
  rw [← List.toFinset_card_of_nodup hnod]
  congr 1
  ext u
  simp [depsDFS, P.scopeForest.mem_dfsOrder u]

/-- A `(D, L)`-good Pseudo-Formal proof (Definition 2, `def:good-pf-proof`): the depth of the
scope-inheritance forest `T` is bounded by `D < n`, and every module's premises, conclusion, and
proof have length at most `L`. -/
structure IsGood {α : Type} {n : ℕ} (P : PseudoFormalProof α n) (D L : ℕ) : Prop where
  /-- Scope depth bound `D < n`. -/
  depth_lt : D < n
  /-- Every node's scope depth in `T` is at most `D`. -/
  depth_le : ∀ v : Fin n, P.scopeForest.depth v ≤ D
  /-- Every module's premises string has length at most `L`. -/
  premises_le : ∀ v : Fin n, (P.modules v).premises.length ≤ L
  /-- Every module's conclusion string has length at most `L`. -/
  conclusion_le : ∀ v : Fin n, (P.modules v).conclusion.length ≤ L
  /-- Every module's proof string has length at most `L`. -/
  proof_le : ∀ v : Fin n, (P.modules v).proof.length ≤ L

end PseudoFormalProof

/-- The module context `C_v(P) = ((P_u)_{u ∈ Anc_T(v)}, (c_u)_{u ∈ Dep_G(v)}, P_v, c_v, π_v)`
passed to a block-wise module verifier (Definition 3, `def:block-wise-verifier`). -/
@[ext]
structure ModuleContext (α : Type) where
  /-- Ancestor premises `(P_u)_{u ∈ Anc_T(v)}` in canonical left-to-right DFS order of `T`. -/
  ancestorPremises : List (List α)
  /-- Invoked dependency conclusions `(c_u)_{u ∈ Dep_G(v)}` in canonical left-to-right DFS order. -/
  depConclusions : List (List α)
  /-- Local premises `P_v`. -/
  localPremises : List α
  /-- Local conclusion `c_v`. -/
  localConclusion : List α
  /-- Local proof `π_v`. -/
  localProof : List α

/-- Extract the module context `C_v(P)` of module `v` from Pseudo-Formal proof `P`
(Definition 3, `def:block-wise-verifier`). -/
@[expose] noncomputable def PseudoFormalProof.moduleContext {α : Type} {n : ℕ}
    (P : PseudoFormalProof α n) (v : Fin n) : ModuleContext α where
  ancestorPremises := (P.ancestorsDFS v).map fun u ↦ (P.modules u).premises
  depConclusions := (P.depsDFS v).map fun u ↦ (P.modules u).conclusion
  localPremises := (P.modules v).premises
  localConclusion := (P.modules v).conclusion
  localProof := (P.modules v).proof

/-- Tape alphabet for serializing module contexts and accept/reject verdicts of a block-wise
module verifier Turing machine. -/
inductive ContextSymbol (α : Type) : Type
  | char (a : α)
  | itemSep
  | sectionSep
  | accept
  | reject
  deriving DecidableEq

instance instInhabitedContextSymbol (α : Type) : Inhabited (ContextSymbol α) := ⟨.reject⟩

/-- Canonical equivalence `ContextSymbol α ≃ α ⊕ Fin 4`. -/
def contextSymbolEquiv (α : Type) : ContextSymbol α ≃ α ⊕ Fin 4 where
  toFun
    | .char a => .inl a
    | .itemSep => .inr 0
    | .sectionSep => .inr 1
    | .accept => .inr 2
    | .reject => .inr 3
  invFun
    | .inl a => .char a
    | .inr ⟨0, _⟩ => .itemSep
    | .inr ⟨1, _⟩ => .sectionSep
    | .inr ⟨2, _⟩ => .accept
    | .inr ⟨3, _⟩ => .reject
  left_inv x := by cases x <;> rfl
  right_inv y := by
    rcases y with a | i
    · rfl
    · fin_cases i <;> rfl

instance instFintypeContextSymbol (α : Type) [Fintype α] : Fintype (ContextSymbol α) :=
  Fintype.ofEquiv _ (contextSymbolEquiv α).symm

/-- Serialize a list of character strings by appending `.itemSep` after each item. -/
@[expose] def serializeStringList {α : Type} (xs : List (List α)) : List (ContextSymbol α) :=
  xs.flatMap fun s ↦ s.map .char ++ [.itemSep]

/-- Lossless serialization of a module context `C_v(P)` over `ContextSymbol α`. -/
@[expose] def serializeContext {α : Type} (ctx : ModuleContext α) : List (ContextSymbol α) :=
  serializeStringList ctx.ancestorPremises ++ [.sectionSep] ++
  serializeStringList ctx.depConclusions ++ [.sectionSep] ++
  ctx.localPremises.map .char ++ [.sectionSep] ++
  ctx.localConclusion.map .char ++ [.sectionSep] ++
  ctx.localProof.map .char

private lemma sectionSep_not_mem_map_char {α : Type} (s : List α) :
    ContextSymbol.sectionSep ∉ s.map ContextSymbol.char := by
  simp

private lemma itemSep_not_mem_map_char {α : Type} (s : List α) :
    ContextSymbol.itemSep ∉ s.map ContextSymbol.char := by
  simp

private lemma sectionSep_not_mem_serializeStringList {α : Type} (xs : List (List α)) :
    ContextSymbol.sectionSep ∉ serializeStringList xs := by
  simp [serializeStringList]

private lemma append_sep_inj {β : Type} {sep : β} {a₁ a₂ b₁ b₂ : List β}
    (ha₁ : sep ∉ a₁) (ha₂ : sep ∉ a₂)
    (heq : a₁ ++ sep :: b₁ = a₂ ++ sep :: b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  induction a₁ generalizing a₂ with
  | nil =>
    cases a₂ with
    | nil => exact ⟨rfl, List.cons.inj heq |>.2⟩
    | cons x xs =>
      have hx : sep = x := (List.cons.inj heq).1
      exact (ha₂ (hx ▸ List.mem_cons_self)).elim
  | cons x xs ih =>
    cases a₂ with
    | nil =>
      have hx : x = sep := (List.cons.inj heq).1
      exact (ha₁ (hx ▸ List.mem_cons_self)).elim
    | cons y ys =>
      obtain ⟨rfl, htail⟩ := List.cons.inj heq
      have h1 : sep ∉ xs := fun h ↦ ha₁ (List.mem_cons_of_mem x h)
      have h2 : sep ∉ ys := fun h ↦ ha₂ (List.mem_cons_of_mem x h)
      obtain ⟨hxs, hbs⟩ := ih h1 h2 htail
      exact ⟨congrArg (x :: ·) hxs, hbs⟩

private lemma serializeStringList_injective {α : Type} :
    Function.Injective (serializeStringList (α := α)) := by
  intro xs₁ xs₂ heq
  induction xs₁ generalizing xs₂ with
  | nil =>
    cases xs₂ with
    | nil => rfl
    | cons s ss =>
      have hlen := congrArg List.length heq
      simp [serializeStringList] at hlen
  | cons s₁ ss₁ ih =>
    cases xs₂ with
    | nil =>
      have hlen := congrArg List.length heq
      simp [serializeStringList] at hlen
    | cons s₂ ss₂ =>
      simp only [serializeStringList, List.flatMap_cons, List.append_assoc,
        List.singleton_append] at heq
      obtain ⟨hhead, htail⟩ := append_sep_inj (itemSep_not_mem_map_char s₁)
        (itemSep_not_mem_map_char s₂) heq
      have hs : s₁ = s₂ := List.map_injective_iff.mpr (fun _ _ h ↦ ContextSymbol.char.inj h) hhead
      exact congrArg₂ List.cons hs (ih htail)

/-- The module-context serialization `serializeContext` is injective (lossless). -/
theorem serializeContext_injective {α : Type} :
    Function.Injective (serializeContext (α := α)) := by
  intro c₁ c₂ heq
  simp only [serializeContext, List.append_assoc, List.singleton_append] at heq
  obtain ⟨h1, r1⟩ := append_sep_inj (sectionSep_not_mem_serializeStringList _)
    (sectionSep_not_mem_serializeStringList _) heq
  obtain ⟨h2, r2⟩ := append_sep_inj (sectionSep_not_mem_serializeStringList _)
    (sectionSep_not_mem_serializeStringList _) r1
  obtain ⟨h3, r3⟩ := append_sep_inj (sectionSep_not_mem_map_char _)
    (sectionSep_not_mem_map_char _) r2
  obtain ⟨h4, h5⟩ := append_sep_inj (sectionSep_not_mem_map_char _)
    (sectionSep_not_mem_map_char _) r3
  have hinj : Function.Injective (List.map (ContextSymbol.char (α := α))) :=
    List.map_injective_iff.mpr fun _ _ h ↦ ContextSymbol.char.inj h
  exact ModuleContext.ext
    (serializeStringList_injective h1)
    (serializeStringList_injective h2)
    (hinj h3) (hinj h4) (hinj h5)

/-- A character `ContextSymbol.char a` appears in `serializeContext ctx` iff `a` appears in one of
the ancestor premises, dependency conclusions, or local fields of `ctx`. -/
lemma char_mem_serializeContext_iff {α : Type} (ctx : ModuleContext α) (a : α) :
    ContextSymbol.char a ∈ serializeContext ctx ↔
      (∃ s ∈ ctx.ancestorPremises, a ∈ s) ∨
      (∃ s ∈ ctx.depConclusions, a ∈ s) ∨
      a ∈ ctx.localPremises ∨
      a ∈ ctx.localConclusion ∨
      a ∈ ctx.localProof := by
  simp [serializeContext, serializeStringList]

/-- A character `ContextSymbol.char a` appears in `serializeContext (P.moduleContext v)` iff `a`
appears in an ancestor's premises, a dependency's conclusion, or module `v`'s own fields. -/
lemma char_mem_serializeContext_moduleContext_iff {α : Type} {n : ℕ}
    (P : PseudoFormalProof α n) (v : Fin n) (a : α) :
    ContextSymbol.char a ∈ serializeContext (P.moduleContext v) ↔
      (∃ u ∈ P.ancestorsDFS v, a ∈ (P.modules u).premises) ∨
      (∃ u ∈ P.depsDFS v, a ∈ (P.modules u).conclusion) ∨
      a ∈ (P.modules v).premises ∨
      a ∈ (P.modules v).conclusion ∨
      a ∈ (P.modules v).proof := by
  simp [char_mem_serializeContext_iff, PseudoFormalProof.moduleContext]

private lemma serializeStringList_length_le {α : Type} (xs : List (List α)) (L : ℕ)
    (hL : ∀ s ∈ xs, s.length ≤ L) :
    (serializeStringList xs).length ≤ xs.length * (L + 1) := by
  induction xs with
  | nil => simp [serializeStringList]
  | cons s ss ih =>
    have hs : s.length ≤ L := hL s List.mem_cons_self
    have hss : (serializeStringList ss).length ≤ ss.length * (L + 1) :=
      ih fun t ht ↦ hL t (List.mem_cons_of_mem s ht)
    have hstep : (serializeStringList (s :: ss)).length =
        s.length + 1 + (serializeStringList ss).length := by
      simp [serializeStringList]; omega
    have hmul : (s :: ss).length * (L + 1) = ss.length * (L + 1) + (L + 1) := by
      simp only [List.length_cons]
      ring
    omega

/-- Serialized length bound on a single module context `C_v(P)` of a `(D, L)`-good Pseudo-Formal
proof (Appendix A, `main.tex:968-973`): when `1 ≤ L`, the serialized context length is bounded by
`7 * L * (L + D + 1)`, independent of the number of modules `n`. -/
theorem PseudoFormalProof.IsGood.serializeContext_length_le {α : Type} {n D L : ℕ}
    {P : PseudoFormalProof α n} (hgood : P.IsGood D L) (hL : 1 ≤ L) (v : Fin n) :
    (serializeContext (P.moduleContext v)).length ≤ 7 * L * (L + D + 1) := by
  have hanc_len : (P.moduleContext v).ancestorPremises.length ≤ D := by
    simp only [PseudoFormalProof.moduleContext, List.length_map, P.ancestorsDFS_length v]
    exact hgood.depth_le v
  have hdep_len : (P.moduleContext v).depConclusions.length ≤ L := by
    simp only [PseudoFormalProof.moduleContext, List.length_map, P.depsDFS_length v]
    exact le_trans (P.dep_card_le_proof_length v) (hgood.proof_le v)
  have hanc_ser :
      (serializeStringList (P.moduleContext v).ancestorPremises).length ≤ D * (L + 1) := by
    have h1 := serializeStringList_length_le (P.moduleContext v).ancestorPremises L (by
      intro s hs
      simp only [PseudoFormalProof.moduleContext, List.mem_map] at hs
      obtain ⟨u, _, rfl⟩ := hs
      exact hgood.premises_le u)
    exact h1.trans (Nat.mul_le_mul_right (L + 1) hanc_len)
  have hdep_ser :
      (serializeStringList (P.moduleContext v).depConclusions).length ≤ L * (L + 1) := by
    have h1 := serializeStringList_length_le (P.moduleContext v).depConclusions L (by
      intro s hs
      simp only [PseudoFormalProof.moduleContext, List.mem_map] at hs
      obtain ⟨u, _, rfl⟩ := hs
      exact hgood.conclusion_le u)
    exact h1.trans (Nat.mul_le_mul_right (L + 1) hdep_len)
  have hloc_p : (P.moduleContext v).localPremises.length ≤ L := hgood.premises_le v
  have hloc_c : (P.moduleContext v).localConclusion.length ≤ L := hgood.conclusion_le v
  have hloc_pf : (P.moduleContext v).localProof.length ≤ L := hgood.proof_le v
  have htotal : (serializeContext (P.moduleContext v)).length ≤
      D * (L + 1) + L * (L + 1) + 3 * L + 4 := by
    simp only [serializeContext, List.length_append, List.length_singleton, List.length_map]
    omega
  have hbound : D * (L + 1) + L * (L + 1) + 3 * L + 4 ≤ 7 * L * (L + D + 1) := by
    nlinarith
  exact htotal.trans hbound

/-- A block-wise verification algorithm `A` (Definition 3, `def:block-wise-verifier`), specified
by a fixed deterministic single-tape Turing machine `tm` implementing the module verifier
`V_mod` in linear time in the serialized module-context length. -/
structure BlockWiseVerifier (α : Type) [Fintype α] where
  /-- Fixed single-tape Turing machine `M_mod` implementing `V_mod`. -/
  tm : SingleTapeTM (ContextSymbol α)
  /-- Module verdict function (`true` = accept, `false` = reject). -/
  decide : ModuleContext α → Bool
  /-- Linear runtime slope of `M_mod`. -/
  timeSlope : ℕ
  /-- Additive runtime constant of `M_mod`. -/
  timeOffset : ℕ
  /-- On every serialized module context `ctx`, `tm` halts within
  `timeSlope * |serializeContext ctx| + timeOffset` steps and outputs `[.accept]` iff
  `decide ctx = true` (else `[.reject]`). -/
  verifies_in_linear_time : ∀ ctx : ModuleContext α,
    tm.OutputsWithinTime
      (serializeContext ctx)
      [if decide ctx then ContextSymbol.accept else ContextSymbol.reject]
      (timeSlope * (serializeContext ctx).length + timeOffset)

/-- Run block-wise verifier `A` on Pseudo-Formal proof `P`: accept iff `V_mod(C_v(P)) = accept`
for every module `v : Fin n` (Definition 3, `def:block-wise-verifier`). -/
@[expose] noncomputable def BlockWiseVerifier.accepts {α : Type} [Fintype α]
    (A : BlockWiseVerifier α) {n : ℕ} (P : PseudoFormalProof α n) : Bool :=
  (List.finRange n).all fun v ↦ A.decide (P.moduleContext v)

theorem BlockWiseVerifier.accepts_eq_true_iff {α : Type} [Fintype α]
    (A : BlockWiseVerifier α) {n : ℕ} (P : PseudoFormalProof α n) :
    A.accepts P = true ↔ ∀ v : Fin n, A.decide (P.moduleContext v) = true := by
  simp [BlockWiseVerifier.accepts]

end Papers.arxiv_2605_20531
