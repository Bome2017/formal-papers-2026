module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Deng, Samuel McCauley, Aidin
   Niaparast, Helia Niaparast, Bennett Ptak, Shirel Quintanilla, Shikha Singh, Nathan Vosburg,
   "Incremental Strongly Connected Components with Predictions", arXiv:2604.26062,
   https://arxiv.org/abs/2604.26062. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.DFS.SCC
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Nat.Dist
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Logic.Relation

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-!
# Core Definitions for Incremental Strongly Connected Components with Predictions

This module establishes the foundational mathematical definitions for formalizing
*Incremental Strongly Connected Components with Predictions* (`arXiv:2604.26062`,
Sections 2–4):

- Strongly connected components (`SameSCC`) on Mathlib's `Digraph V`, bridged to
  `Cslib.Algorithms.Lean.DFS.StronglyConnected`.
- Online edge insertion sequences `σ : Fin m → V × V`, edge-order predictions
  `π : Equiv.Perm (Fin m)`, prefix digraphs `prefixDigraph`, per-edge and maximum
  prediction error (`edgeError`, `HasMaxError`, `maxError`), and online prediction
  updates (`shiftToFront`, `updateStep`, `updatedPred`).
- The combining time `combiningTime` ($C_{u,v}(\hat{\sigma})$) of a vertex pair.
-/

public section

namespace Papers.arxiv_2604_26062

/-! ### Strongly connected components on `Digraph` -/

/-- Two vertices `u` and `v` lie in the same strongly connected component (SCC) of a
directed graph `G` iff `u` can reach `v` and `v` can reach `u` along directed paths. -/
def SameSCC {V : Type*} (G : Digraph V) (u v : V) : Prop :=
  Relation.ReflTransGen G.Adj u v ∧ Relation.ReflTransGen G.Adj v u

/-- Constructor for `SameSCC` from mutual reachability. -/
theorem SameSCC.mk {V : Type*} {G : Digraph V} {u v : V}
    (huv : Relation.ReflTransGen G.Adj u v) (hvu : Relation.ReflTransGen G.Adj v u) :
    SameSCC G u v :=
  ⟨huv, hvu⟩

/-- Forward reachability extracted from `SameSCC`. -/
theorem SameSCC.reach {V : Type*} {G : Digraph V} {u v : V} (h : SameSCC G u v) :
    Relation.ReflTransGen G.Adj u v :=
  h.1

/-- Reverse reachability extracted from `SameSCC`. -/
theorem SameSCC.reach_symm {V : Type*} {G : Digraph V} {u v : V} (h : SameSCC G u v) :
    Relation.ReflTransGen G.Adj v u :=
  h.2

/-- `SameSCC G` is reflexive. -/
theorem sameSCC_refl {V : Type*} (G : Digraph V) (u : V) : SameSCC G u u :=
  ⟨.refl, .refl⟩

/-- `SameSCC G` is symmetric. -/
theorem sameSCC_symm {V : Type*} {G : Digraph V} {u v : V} (h : SameSCC G u v) :
    SameSCC G v u :=
  ⟨h.2, h.1⟩

/-- `SameSCC G` is transitive. -/
theorem sameSCC_trans {V : Type*} {G : Digraph V} {u v w : V}
    (huv : SameSCC G u v) (hvw : SameSCC G v w) : SameSCC G u w :=
  ⟨huv.1.trans hvw.1, hvw.2.trans huv.2⟩

/-- `SameSCC` is monotone with respect to the subgraph order on `Digraph`. -/
theorem sameSCC_mono {V : Type*} {G H : Digraph V} (hGH : G ≤ H) {u v : V}
    (h : SameSCC G u v) : SameSCC H u v :=
  ⟨Relation.ReflTransGen.mono (fun _ _ hadj ↦ hGH hadj) u v h.1,
    Relation.ReflTransGen.mono (fun _ _ hadj ↦ hGH hadj) v u h.2⟩

/-- In the empty digraph `⊥`, two vertices are in the same SCC iff they are equal. -/
theorem sameSCC_bot_iff {V : Type*} (u v : V) : SameSCC (⊥ : Digraph V) u v ↔ u = v := by
  constructor
  · rintro ⟨h, _⟩
    cases h with
    | refl => rfl
    | tail _ hadj => exact False.elim hadj
  · rintro rfl
    exact sameSCC_refl ⊥ u

/-- Bridge between `SameSCC` on a `Digraph` and `Cslib.Algorithms.Lean.DFS.StronglyConnected`
when adjacency lists `adj` represent the exact edge relation of `G`. -/
theorem sameSCC_iff_cslib_stronglyConnected {V : Type*} {G : Digraph V} {adj : V → List V}
    (h : ∀ u v, Cslib.Algorithms.Lean.DFS.Edge adj u v ↔ G.Adj u v) (u v : V) :
    SameSCC G u v ↔ Cslib.Algorithms.Lean.DFS.StronglyConnected adj u v := by
  have hrel : Cslib.Algorithms.Lean.DFS.Edge adj = G.Adj :=
    funext fun a ↦ funext fun b ↦ propext (h a b)
  simp only [SameSCC, Cslib.Algorithms.Lean.DFS.StronglyConnected, hrel]

/-! ### Edge sequences, predictions, prefix digraphs, and prediction error -/

/-- The 1-indexed true arrival time $i(e) \in \{1, \dots, m\}$ of edge `e : Fin m` in $\sigma$. -/
@[expose] def truePos {m : ℕ} (e : Fin m) : ℕ := e.val + 1

/-- The 1-indexed predicted arrival time $\hat{i}(e) \in \{1, \dots, m\}$ of edge `e`
under permutation `π : Equiv.Perm (Fin m)`. -/
@[expose] def predPos {m : ℕ} (π : Equiv.Perm (Fin m)) (e : Fin m) : ℕ := (π e).val + 1

/-- Semantic value of `truePos` in terms of `Fin.val`. -/
theorem truePos_eq_val_add_one {m : ℕ} (e : Fin m) : truePos e = e.val + 1 :=
  rfl

/-- Semantic value of `predPos` in terms of `Fin.val`. -/
theorem predPos_eq_val_add_one {m : ℕ} (π : Equiv.Perm (Fin m)) (e : Fin m) :
    predPos π e = (π e).val + 1 :=
  rfl

/-- `truePos` lies in `{1, ..., m}`. -/
theorem truePos_pos {m : ℕ} (e : Fin m) : 1 ≤ truePos e :=
  Nat.succ_le_succ (Nat.zero_le _)

/-- `truePos` is at most `m`. -/
theorem truePos_le {m : ℕ} (e : Fin m) : truePos e ≤ m :=
  e.isLt

/-- `predPos` lies in `{1, ..., m}`. -/
theorem predPos_pos {m : ℕ} (π : Equiv.Perm (Fin m)) (e : Fin m) : 1 ≤ predPos π e :=
  Nat.succ_le_succ (Nat.zero_le _)

/-- `predPos` is at most `m`. -/
theorem predPos_le {m : ℕ} (π : Equiv.Perm (Fin m)) (e : Fin m) : predPos π e ≤ m :=
  (π e).isLt

/-- Under the identity permutation, `predPos` equals `truePos`. -/
@[simp] theorem predPos_one {m : ℕ} (e : Fin m) : predPos (1 : Equiv.Perm (Fin m)) e = truePos e :=
  rfl

/-- `predPos π` is injective across edges. -/
theorem predPos_injective {m : ℕ} (π : Equiv.Perm (Fin m)) : Function.Injective (predPos π) := by
  intro e₁ e₂ h
  apply π.injective
  apply Fin.ext
  exact Nat.succ.inj h

/-- The directed graph $G_k(\hat{\sigma})$ formed by the first `k` edges of the sequence
induced by `σ` and permutation `π`. -/
def prefixDigraph {V : Type*} {m : ℕ} (σ : Fin m → V × V) (π : Equiv.Perm (Fin m)) (k : ℕ) :
    Digraph V where
  Adj u v := ∃ e : Fin m, predPos π e ≤ k ∧ σ e = (u, v)

/-- Adjacency characterization for `prefixDigraph`. -/
theorem prefixDigraph_adj {V : Type*} {m : ℕ} (σ : Fin m → V × V) (π : Equiv.Perm (Fin m))
    (k : ℕ) (u v : V) :
    (prefixDigraph σ π k).Adj u v ↔ ∃ e : Fin m, predPos π e ≤ k ∧ σ e = (u, v) :=
  Iff.rfl

/-- At time `0`, `prefixDigraph` is the empty digraph `⊥`. -/
@[simp] theorem prefixDigraph_zero {V : Type*} {m : ℕ} (σ : Fin m → V × V)
    (π : Equiv.Perm (Fin m)) : prefixDigraph σ π 0 = ⊥ := by
  ext u v
  simp only [prefixDigraph_adj, Digraph.bot_adj, iff_false, not_exists, not_and]
  intro e hle
  have := predPos_pos π e
  omega

/-- `prefixDigraph` is monotone in the prefix length `k`. -/
@[gcongr] theorem prefixDigraph_mono {V : Type*} {m : ℕ} (σ : Fin m → V × V)
    (π : Equiv.Perm (Fin m)) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    prefixDigraph σ π k₁ ≤ prefixDigraph σ π k₂ := by
  intro u v ⟨e, he, hσ⟩
  exact ⟨e, le_trans he hk, hσ⟩

/-- For any `k ≥ m`, `prefixDigraph σ π k` equals the full graph `prefixDigraph σ 1 m`,
independent of the permutation `π`. -/
theorem prefixDigraph_of_ge {V : Type*} {m : ℕ} (σ : Fin m → V × V) (π : Equiv.Perm (Fin m))
    {k : ℕ} (hk : m ≤ k) : prefixDigraph σ π k = prefixDigraph σ 1 m := by
  ext u v
  simp only [prefixDigraph_adj]
  constructor
  · rintro ⟨e, _, hσ⟩
    exact ⟨e, predPos_le 1 e, hσ⟩
  · rintro ⟨e, _, hσ⟩
    exact ⟨e, le_trans (predPos_le π e) hk, hσ⟩

/-- Two permutations that have the same set of edges in positions `≤ k` induce identical
prefix digraphs at time `k`. -/
theorem prefixDigraph_eq_of_predPos_le_iff {V : Type*} {m : ℕ} (σ : Fin m → V × V)
    {π₁ π₂ : Equiv.Perm (Fin m)} {k : ℕ}
    (h : ∀ e : Fin m, predPos π₁ e ≤ k ↔ predPos π₂ e ≤ k) :
    prefixDigraph σ π₁ k = prefixDigraph σ π₂ k := by
  ext u v
  simp only [prefixDigraph_adj, h]

/-- If every edge arriving by `k₁` under `π₁` arrives by `k₂` under `π₂`, then
`prefixDigraph σ π₁ k₁ ≤ prefixDigraph σ π₂ k₂`. -/
theorem prefixDigraph_le_of_predPos_le {V : Type*} {m : ℕ} (σ : Fin m → V × V)
    {π₁ π₂ : Equiv.Perm (Fin m)} {k₁ k₂ : ℕ}
    (h : ∀ e : Fin m, predPos π₁ e ≤ k₁ → predPos π₂ e ≤ k₂) :
    prefixDigraph σ π₁ k₁ ≤ prefixDigraph σ π₂ k₂ := by
  intro u v ⟨e, he, hσ⟩
  exact ⟨e, h e he, hσ⟩

/-- The per-edge prediction error $\eta_e = |i(e) - \hat{i}(e)|$. -/
def edgeError {m : ℕ} (π : Equiv.Perm (Fin m)) (e : Fin m) : ℕ :=
  Nat.dist (truePos e) (predPos π e)

/-- Characterization of `edgeError` as `Nat.dist` of 1-indexed positions. -/
theorem edgeError_eq_dist {m : ℕ} (π : Equiv.Perm (Fin m)) (e : Fin m) :
    edgeError π e = Nat.dist (truePos e) (predPos π e) := by
  unfold edgeError
  rfl

/-- `edgeError` equals the distance between the 0-indexed positions. -/
theorem edgeError_eq_dist_val {m : ℕ} (π : Equiv.Perm (Fin m)) (e : Fin m) :
    edgeError π e = Nat.dist e.val (π e).val :=
  Nat.dist_succ_succ

/-- `edgeError` as an integer absolute value. -/
theorem edgeError_eq_natAbs {m : ℕ} (π : Equiv.Perm (Fin m)) (e : Fin m) :
    edgeError π e = ((truePos e : ℤ) - (predPos π e : ℤ)).natAbs := by
  rw [edgeError, Nat.dist]
  omega

/-- A prediction `π` has maximum error at most `η`. -/
def HasMaxError {m : ℕ} (π : Equiv.Perm (Fin m)) (η : ℕ) : Prop :=
  ∀ e : Fin m, edgeError π e ≤ η

/-- Per-edge error bound extracted from `HasMaxError`. -/
theorem HasMaxError.edgeError_le {m η : ℕ} {π : Equiv.Perm (Fin m)}
    (h : HasMaxError π η) (e : Fin m) : edgeError π e ≤ η :=
  h e

/-- Constructor for `HasMaxError` from a pointwise per-edge error bound. -/
theorem HasMaxError.of_forall {m η : ℕ} {π : Equiv.Perm (Fin m)}
    (h : ∀ e : Fin m, edgeError π e ≤ η) : HasMaxError π η :=
  h

/-- The exact maximum prediction error $\eta = \max_{e \in \sigma} \eta_e$. -/
def maxError {m : ℕ} (π : Equiv.Perm (Fin m)) : ℕ :=
  Finset.univ.sup (edgeError π)

/-- Every prediction satisfies `HasMaxError π (maxError π)`. -/
theorem hasMaxError_maxError {m : ℕ} (π : Equiv.Perm (Fin m)) : HasMaxError π (maxError π) :=
  fun e ↦ Finset.le_sup (f := edgeError π) (Finset.mem_univ e)

/-- Characterization of `maxError π ≤ η`. -/
theorem maxError_le_iff {m : ℕ} (π : Equiv.Perm (Fin m)) (η : ℕ) :
    maxError π ≤ η ↔ HasMaxError π η := by
  simp only [maxError, Finset.sup_le_iff, Finset.mem_univ, true_implies, HasMaxError]

/-- The identity permutation has maximum error `0`. -/
@[simp] theorem maxError_one (m : ℕ) : maxError (1 : Equiv.Perm (Fin m)) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [maxError_le_iff]
  intro e
  simp [edgeError]

/-- Monotonicity of `HasMaxError` in `η`. -/
theorem HasMaxError.mono {m : ℕ} {π : Equiv.Perm (Fin m)} {η₁ η₂ : ℕ}
    (h : HasMaxError π η₁) (hle : η₁ ≤ η₂) : HasMaxError π η₂ :=
  fun e ↦ le_trans (h e) hle

/-! ### Online prediction updates ($\hat{\sigma}_{t-1} \to \hat{\sigma}_t$) -/

/-- Auxiliary forward cyclic shift on `Fin m` for `a ≤ b`: sends `b` to `a`, sends
each `j` with `a ≤ j < b` to `j + 1`, and fixes all other elements. -/
private def shiftToFrontFun {m : ℕ} (a b : Fin m) (j : Fin m) : Fin m :=
  if j = b then a
  else if h : a ≤ j ∧ j < b then ⟨j.val + 1, by omega⟩
  else j

/-- Auxiliary inverse cyclic shift on `Fin m` for `a ≤ b`: sends `a` to `b`, sends
each `j` with `a < j ≤ b` to `j - 1`, and fixes all other elements. -/
private def shiftFromFrontFun {m : ℕ} (a b : Fin m) (j : Fin m) : Fin m :=
  if j = a then b
  else if h : a < j ∧ j ≤ b then ⟨j.val - 1, by omega⟩
  else j

private theorem shiftToFrontFun_self {m : ℕ} (a b : Fin m) : shiftToFrontFun a b b = a := by
  simp [shiftToFrontFun]

private theorem shiftToFrontFun_mid {m : ℕ} {a b j : Fin m} (h1 : a ≤ j) (h2 : j < b) :
    shiftToFrontFun a b j = ⟨j.val + 1, by omega⟩ := by
  have hne : j ≠ b := ne_of_lt h2
  simp [shiftToFrontFun, hne, h1, h2]

private theorem shiftToFrontFun_other {m : ℕ} {a b j : Fin m} (hjb : j ≠ b)
    (hnot : ¬ (a ≤ j ∧ j < b)) : shiftToFrontFun a b j = j := by
  simp [shiftToFrontFun, hjb, hnot]

private theorem shiftFromFrontFun_self {m : ℕ} (a b : Fin m) : shiftFromFrontFun a b a = b := by
  simp [shiftFromFrontFun]

private theorem shiftFromFrontFun_mid {m : ℕ} {a b j : Fin m} (h1 : a < j) (h2 : j ≤ b) :
    shiftFromFrontFun a b j = ⟨j.val - 1, by omega⟩ := by
  have hne : j ≠ a := ne_of_gt h1
  simp [shiftFromFrontFun, hne, h1, h2]

private theorem shiftFromFrontFun_other {m : ℕ} {a b j : Fin m} (hja : j ≠ a)
    (hnot : ¬ (a < j ∧ j ≤ b)) : shiftFromFrontFun a b j = j := by
  simp [shiftFromFrontFun, hja, hnot]

/-- Cyclic shift permutation on `Fin m` for `a ≤ b` that moves position `b` to position `a`
and shifts positions `[a, b)` one step forward to `(a, b]`. -/
def shiftToFront {m : ℕ} (a b : Fin m) (hab : a ≤ b) : Equiv.Perm (Fin m) where
  toFun := shiftToFrontFun a b
  invFun := shiftFromFrontFun a b
  left_inv j := by
    by_cases hjb : j = b
    · subst hjb; rw [shiftToFrontFun_self, shiftFromFrontFun_self]
    · by_cases hmid : a ≤ j ∧ j < b
      · rw [shiftToFrontFun_mid hmid.1 hmid.2]
        have h1 : a < (⟨j.val + 1, by omega⟩ : Fin m) := by
          simp only [Fin.lt_def]; have := hmid.1; omega
        have h2 : (⟨j.val + 1, by omega⟩ : Fin m) ≤ b := by
          simp only [Fin.le_def]; have := hmid.2; omega
        rw [shiftFromFrontFun_mid h1 h2]
        ext; simp
      · rw [shiftToFrontFun_other hjb hmid]
        have hja : j ≠ a := by
          intro hja; subst hja
          exact hmid ⟨le_rfl, lt_of_le_of_ne hab hjb⟩
        have hnot : ¬ (a < j ∧ j ≤ b) := by
          rintro ⟨h1, h2⟩
          exact hmid ⟨le_of_lt h1, lt_of_le_of_ne h2 hjb⟩
        rw [shiftFromFrontFun_other hja hnot]
  right_inv j := by
    by_cases hja : j = a
    · subst hja; rw [shiftFromFrontFun_self, shiftToFrontFun_self]
    · by_cases hmid : a < j ∧ j ≤ b
      · rw [shiftFromFrontFun_mid hmid.1 hmid.2]
        have h1 : a ≤ (⟨j.val - 1, by omega⟩ : Fin m) := by
          simp only [Fin.le_def]; have : a.val < j.val := hmid.1; omega
        have h2 : (⟨j.val - 1, by omega⟩ : Fin m) < b := by
          simp only [Fin.lt_def]
          have : a.val < j.val := hmid.1
          have : j.val ≤ b.val := hmid.2
          omega
        rw [shiftToFrontFun_mid h1 h2]
        ext
        have : a.val < j.val := hmid.1
        simp only
        omega
      · rw [shiftFromFrontFun_other hja hmid]
        have hjb : j ≠ b := by
          intro hjb; subst hjb
          exact hmid ⟨lt_of_le_of_ne hab (Ne.symm hja), le_rfl⟩
        have hnot : ¬ (a ≤ j ∧ j < b) := by
          rintro ⟨h1, h2⟩
          exact hmid ⟨lt_of_le_of_ne h1 (Ne.symm hja), le_of_lt h2⟩
        rw [shiftToFrontFun_other hjb hnot]

/-- Evaluation of `shiftToFront` at `b`. -/
@[simp] theorem shiftToFront_self {m : ℕ} (a b : Fin m) (hab : a ≤ b) :
    shiftToFront a b hab b = a :=
  shiftToFrontFun_self a b

/-- Evaluation of `shiftToFront` on `[a, b)`. -/
theorem shiftToFront_of_mem {m : ℕ} (a b : Fin m) (hab : a ≤ b) {j : Fin m}
    (h1 : a ≤ j) (h2 : j < b) :
    (shiftToFront a b hab j).val = j.val + 1 := by
  change (shiftToFrontFun a b j).val = j.val + 1
  rw [shiftToFrontFun_mid h1 h2]

/-- Evaluation of `shiftToFront` below `a`. -/
theorem shiftToFront_of_lt {m : ℕ} (a b : Fin m) (hab : a ≤ b) {j : Fin m} (hj : j < a) :
    shiftToFront a b hab j = j := by
  change shiftToFrontFun a b j = j
  exact shiftToFrontFun_other (ne_of_lt (lt_of_lt_of_le hj hab)) (fun h ↦ not_le_of_gt hj h.1)

/-- Evaluation of `shiftToFront` above `b`. -/
theorem shiftToFront_of_gt {m : ℕ} (a b : Fin m) (hab : a ≤ b) {j : Fin m} (hj : b < j) :
    shiftToFront a b hab j = j := by
  change shiftToFrontFun a b j = j
  exact shiftToFrontFun_other (ne_of_gt hj) (fun h ↦ not_lt_of_ge (le_of_lt hj) h.2)

/-- When `a = b`, `shiftToFront` is the identity permutation. -/
@[simp] theorem shiftToFront_refl {m : ℕ} (a : Fin m) :
    shiftToFront a a le_rfl = 1 := by
  ext j
  by_cases hja : j = a
  · subst hja; simp
  · rcases lt_or_gt_of_ne hja with h | h
    · simp [shiftToFront_of_lt a a le_rfl h]
    · simp [shiftToFront_of_gt a a le_rfl h]

/-- Single-step online prediction update (Section 3.1): when edge `t : Fin m` arrives,
delete it from its predicted position `π t` (assuming `t ≤ π t`) and insert it at position `t`,
shifting all edges between `t` and `π t` one step later. -/
def updateStep {m : ℕ} (π : Equiv.Perm (Fin m)) (t : Fin m) : Equiv.Perm (Fin m) :=
  if h : t ≤ π t then π.trans (shiftToFront t (π t) h) else π

/-- Evaluation of `updateStep` when `t ≤ π t`. -/
theorem updateStep_apply_of_le {m : ℕ} (π : Equiv.Perm (Fin m)) {t : Fin m} (h : t ≤ π t)
    (e : Fin m) : updateStep π t e = shiftToFront t (π t) h (π e) := by
  simp [updateStep, h]

/-- Iterated online prediction sequence $\hat{\sigma}_t$ after `t` edge insertions
($\hat{\sigma}_0 = \hat{\sigma}$). -/
def updatedPred {m : ℕ} (π₀ : Equiv.Perm (Fin m)) : ℕ → Equiv.Perm (Fin m)
  | 0 => π₀
  | t + 1 =>
    if h : t < m then updateStep (updatedPred π₀ t) ⟨t, h⟩
    else updatedPred π₀ t

/-- Base case: `updatedPred π₀ 0 = π₀`. -/
@[simp] theorem updatedPred_zero {m : ℕ} (π₀ : Equiv.Perm (Fin m)) :
    updatedPred π₀ 0 = π₀ := by
  unfold updatedPred
  rfl

/-- Step equation for `updatedPred` when `t < m`. -/
theorem updatedPred_succ_of_lt {m : ℕ} (π₀ : Equiv.Perm (Fin m)) {t : ℕ} (ht : t < m) :
    updatedPred π₀ (t + 1) = updateStep (updatedPred π₀ t) ⟨t, ht⟩ := by
  simp [updatedPred, ht]

/-- Step equation for `updatedPred` when `m ≤ t`. -/
theorem updatedPred_succ_of_ge {m : ℕ} (π₀ : Equiv.Perm (Fin m)) {t : ℕ} (ht : ¬ t < m) :
    updatedPred π₀ (t + 1) = updatedPred π₀ t := by
  simp [updatedPred, ht]

/-- After `t` steps, `updatedPred π₀ t` agrees with the true arrival order on all
edges `e` with `e.val < t`. -/
theorem updatedPred_agrees_prefix {m : ℕ} (π₀ : Equiv.Perm (Fin m)) :
    ∀ (t : ℕ) (e : Fin m), e.val < t → updatedPred π₀ t e = e
  | 0, _, he => absurd he (Nat.not_lt_zero _)
  | t + 1, e, he => by
    by_cases htm : t < m
    · rw [updatedPred_succ_of_lt π₀ htm]
      set π := updatedPred π₀ t
      have hge : (⟨t, htm⟩ : Fin m) ≤ π ⟨t, htm⟩ := by
        by_contra hlt
        push Not at hlt
        have hfix : π (π ⟨t, htm⟩) = π ⟨t, htm⟩ :=
          updatedPred_agrees_prefix π₀ t (π ⟨t, htm⟩) hlt
        have heq : π ⟨t, htm⟩ = ⟨t, htm⟩ := π.injective hfix
        rw [heq] at hlt
        exact lt_irrefl _ hlt
      simp only [updateStep, hge, ↓reduceDIte, Equiv.trans_apply]
      rcases Nat.lt_succ_iff_lt_or_eq.1 he with hlt | heq
      · have hpe : π e = e := updatedPred_agrees_prefix π₀ t e hlt
        rw [hpe]
        exact shiftToFront_of_lt ⟨t, htm⟩ (π ⟨t, htm⟩) hge hlt
      · have he' : e = ⟨t, htm⟩ := Fin.ext heq
        subst he'
        exact shiftToFront_self ⟨t, htm⟩ (π ⟨t, htm⟩) hge
    · have : e.val < t := by omega
      simp only [updatedPred, htm, ↓reduceDIte]
      exact updatedPred_agrees_prefix π₀ t e this

/-- At step `t < m`, the incoming edge `⟨t, ht⟩` is predicted at a position `≥ t`
in `updatedPred π₀ t`. -/
theorem le_updatedPred_self {m : ℕ} (π₀ : Equiv.Perm (Fin m)) {t : ℕ} (ht : t < m) :
    (⟨t, ht⟩ : Fin m) ≤ updatedPred π₀ t ⟨t, ht⟩ := by
  by_contra hlt
  push Not at hlt
  have hfix := updatedPred_agrees_prefix π₀ t (updatedPred π₀ t ⟨t, ht⟩) hlt
  have heq := (updatedPred π₀ t).injective hfix
  rw [heq] at hlt
  exact lt_irrefl _ hlt

/-- The 1-indexed predicted arrival time $\hat{t}$ of edge `t` in $\hat{\sigma}_{t-1}$
(using 0-indexed `t : Fin m`, i.e., edge `t.val + 1`). -/
def predictedArrival {m : ℕ} (π₀ : Equiv.Perm (Fin m)) (t : Fin m) : ℕ :=
  predPos (updatedPred π₀ t.val) t

/-- Characterization of `predictedArrival` in terms of `predPos` and `updatedPred`. -/
theorem predictedArrival_eq {m : ℕ} (π₀ : Equiv.Perm (Fin m)) (t : Fin m) :
    predictedArrival π₀ t = predPos (updatedPred π₀ t.val) t := by
  unfold predictedArrival
  rfl

/-- The predicted arrival time $\hat{t}$ satisfies `t.val + 1 ≤ predictedArrival π₀ t ≤ m`. -/
theorem truePos_le_predictedArrival {m : ℕ} (π₀ : Equiv.Perm (Fin m)) (t : Fin m) :
    truePos t ≤ predictedArrival π₀ t :=
  Nat.succ_le_succ (le_updatedPred_self π₀ t.isLt)

/-- `predictedArrival` is at most `m`. -/
theorem predictedArrival_le {m : ℕ} (π₀ : Equiv.Perm (Fin m)) (t : Fin m) :
    predictedArrival π₀ t ≤ m :=
  predPos_le _ _

/-- Under `updatedPred π₀ t`, the prefix of the first `t` edges coincides with the true
prefix digraph $G_t$. -/
theorem prefixDigraph_updatedPred_eq_true {V : Type*} {m : ℕ} (σ : Fin m → V × V)
    (π₀ : Equiv.Perm (Fin m)) (t : ℕ) :
    prefixDigraph σ (updatedPred π₀ t) t = prefixDigraph σ 1 t := by
  apply prefixDigraph_eq_of_predPos_le_iff
  intro e
  simp only [predPos, Equiv.Perm.one_apply]
  constructor
  · intro hle
    by_contra hgt
    push Not at hgt
    have hval : (updatedPred π₀ t e).val < t := by omega
    have hfix := updatedPred_agrees_prefix π₀ t (updatedPred π₀ t e) hval
    have heq := (updatedPred π₀ t).injective hfix
    rw [heq] at hval
    omega
  · intro hle
    have hlt : e.val < t := by omega
    rw [updatedPred_agrees_prefix π₀ t e hlt]
    exact hle

/-- Moving from `updatedPred π₀ t` to `updatedPred π₀ (t + 1)` leaves the set of edges in
positions `≤ k` unchanged whenever `k ≤ t` or `predictedArrival π₀ ⟨t, ht⟩ ≤ k`. -/
theorem predPos_updatedPred_succ_le_iff {m : ℕ} (π₀ : Equiv.Perm (Fin m)) {t : ℕ} (ht : t < m)
    {k : ℕ} (hk : k ≤ t ∨ predictedArrival π₀ ⟨t, ht⟩ ≤ k) (e : Fin m) :
    predPos (updatedPred π₀ (t + 1)) e ≤ k ↔ predPos (updatedPred π₀ t) e ≤ k := by
  rw [updatedPred_succ_of_lt π₀ ht]
  set π := updatedPred π₀ t
  have hge : (⟨t, ht⟩ : Fin m) ≤ π ⟨t, ht⟩ := le_updatedPred_self π₀ ht
  simp only [updateStep, hge, ↓reduceDIte, predPos, Equiv.trans_apply]
  by_cases he : π e = π ⟨t, ht⟩
  · rw [he, shiftToFront_self]
    rcases hk with hle | hge'
    · have h1 : ¬ (t + 1 ≤ k) := by omega
      have h2 : ¬ ((π ⟨t, ht⟩).val + 1 ≤ k) := by
        have : t ≤ (π ⟨t, ht⟩).val := hge
        omega
      simp [h1, h2]
    · have h1 : (π ⟨t, ht⟩).val + 1 ≤ k := hge'
      have h2 : t + 1 ≤ k := by
        have : t ≤ (π ⟨t, ht⟩).val := hge
        omega
      simp [h1, h2]
  · by_cases hmid : (⟨t, ht⟩ : Fin m) ≤ π e ∧ π e < π ⟨t, ht⟩
    · rw [shiftToFront_of_mem ⟨t, ht⟩ (π ⟨t, ht⟩) hge hmid.1 hmid.2]
      have hlt1 : t ≤ (π e).val := hmid.1
      have hlt2 : (π e).val < (π ⟨t, ht⟩).val := hmid.2
      rcases hk with hle | hge'
      · omega
      · have : (π ⟨t, ht⟩).val + 1 ≤ k := hge'
        omega
    · rcases lt_or_gt_of_ne he with hlt | hgt
      · have hlt' : π e < ⟨t, ht⟩ := by
          by_contra hnot
          push Not at hnot
          exact hmid ⟨hnot, hlt⟩
        rw [shiftToFront_of_lt ⟨t, ht⟩ (π ⟨t, ht⟩) hge hlt']
      · rw [shiftToFront_of_gt ⟨t, ht⟩ (π ⟨t, ht⟩) hge hgt]

/-- Consequently, `prefixDigraph` at any threshold `k ≤ t` or `k ≥ tHat` is unchanged when
updating $\hat{\sigma}_t \to \hat{\sigma}_{t+1}$. -/
theorem prefixDigraph_updatedPred_succ_eq {V : Type*} {m : ℕ} (σ : Fin m → V × V)
    (π₀ : Equiv.Perm (Fin m)) {t : ℕ} (ht : t < m) {k : ℕ}
    (hk : k ≤ t ∨ predictedArrival π₀ ⟨t, ht⟩ ≤ k) :
    prefixDigraph σ (updatedPred π₀ (t + 1)) k = prefixDigraph σ (updatedPred π₀ t) k :=
  prefixDigraph_eq_of_predPos_le_iff σ (predPos_updatedPred_succ_le_iff π₀ ht hk)

/-- When the prediction for edge `t` is exact (`predictedArrival π₀ ⟨t, ht⟩ = t + 1`),
`updatedPred π₀ (t + 1) = updatedPred π₀ t`. -/
theorem updatedPred_succ_of_exact {m : ℕ} (π₀ : Equiv.Perm (Fin m)) {t : ℕ} (ht : t < m)
    (hex : predictedArrival π₀ ⟨t, ht⟩ = t + 1) :
    updatedPred π₀ (t + 1) = updatedPred π₀ t := by
  rw [updatedPred_succ_of_lt π₀ ht]
  have heq : updatedPred π₀ t ⟨t, ht⟩ = ⟨t, ht⟩ := by
    apply Fin.ext
    simpa [predictedArrival, predPos] using hex
  ext e
  simp [updateStep, heq]

/-! ### Combining time $C_{u,v}(\hat{\sigma})$ -/

/-- The combining time $C_{u,v}(\hat{\sigma})$ (Section 4): the earliest time step
$k \in \{0, \dots, m\}$ at which `u` and `v` lie in the same SCC of $G_k(\hat{\sigma})$,
or `none` if `u` and `v` are never in the same SCC in $G_m$. -/
noncomputable def combiningTime {V : Type*} {m : ℕ} (σ : Fin m → V × V)
    (π : Equiv.Perm (Fin m)) (u v : V) : Option ℕ := by
  classical
  exact if h : ∃ k, SameSCC (prefixDigraph σ π k) u v then some (Nat.find h) else none

/-- `combiningTime σ π u v` is defined (`isSome`) iff `u` and `v` are in the same SCC
in the full graph $G_m$. -/
theorem combiningTime_isSome_iff {V : Type*} {m : ℕ} (σ : Fin m → V × V)
    (π : Equiv.Perm (Fin m)) (u v : V) :
    (combiningTime σ π u v).isSome ↔ SameSCC (prefixDigraph σ 1 m) u v := by
  classical
  unfold combiningTime
  split_ifs with h
  · simp only [Option.isSome_some, true_iff]
    obtain ⟨k, hk⟩ := h
    by_cases hkm : k ≤ m
    · rw [← prefixDigraph_of_ge σ π le_rfl]
      exact sameSCC_mono (prefixDigraph_mono σ π hkm) hk
    · rw [prefixDigraph_of_ge σ π (by omega : m ≤ k)] at hk
      exact hk
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    intro hm
    apply h
    refine ⟨m, ?_⟩
    rwa [prefixDigraph_of_ge σ π le_rfl]

/-- Whether `combiningTime` is defined does not depend on the permutation `π`. -/
theorem combiningTime_isSome_indep_perm {V : Type*} {m : ℕ} (σ : Fin m → V × V)
    (π₁ π₂ : Equiv.Perm (Fin m)) (u v : V) :
    (combiningTime σ π₁ u v).isSome ↔ (combiningTime σ π₂ u v).isSome := by
  rw [combiningTime_isSome_iff, combiningTime_isSome_iff]

/-- Exact characterization of `combiningTime σ π u v = some c`. -/
theorem combiningTime_eq_some_iff {V : Type*} {m : ℕ} (σ : Fin m → V × V)
    (π : Equiv.Perm (Fin m)) (u v : V) (c : ℕ) :
    combiningTime σ π u v = some c ↔
      SameSCC (prefixDigraph σ π c) u v ∧ ∀ k < c, ¬ SameSCC (prefixDigraph σ π k) u v := by
  classical
  unfold combiningTime
  split_ifs with h
  · simp only [Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨Nat.find_spec h, fun k hk ↦ Nat.find_min h hk⟩
    · rintro ⟨hc, hmin⟩
      exact le_antisymm (Nat.find_le hc) (le_of_not_gt fun hlt ↦ hmin _ hlt (Nat.find_spec h))
  · simp only [false_iff, not_and]
    intro hc
    exact absurd ⟨c, hc⟩ h

/-- If `combiningTime σ π u v = some c`, then `c ≤ m`. -/
theorem combiningTime_le_m {V : Type*} {m : ℕ} (σ : Fin m → V × V)
    (π : Equiv.Perm (Fin m)) {u v : V} {c : ℕ} (hc : combiningTime σ π u v = some c) :
    c ≤ m := by
  have hm : SameSCC (prefixDigraph σ π m) u v := by
    rw [prefixDigraph_of_ge σ π le_rfl]
    exact (combiningTime_isSome_iff σ π u v).1 (by simp [hc])
  by_contra hgt
  push Not at hgt
  exact ((combiningTime_eq_some_iff σ π u v c).1 hc).2 m hgt hm

/-- `u` and `v` are in the same SCC at time `k` iff `combiningTime` is defined and `≤ k`. -/
theorem sameSCC_prefixDigraph_iff {V : Type*} {m : ℕ} (σ : Fin m → V × V)
    (π : Equiv.Perm (Fin m)) (k : ℕ) (u v : V) :
    SameSCC (prefixDigraph σ π k) u v ↔
      ∃ c, combiningTime σ π u v = some c ∧ c ≤ k := by
  classical
  constructor
  · intro hk
    have h : ∃ j, SameSCC (prefixDigraph σ π j) u v := ⟨k, hk⟩
    refine ⟨Nat.find h, ?_, Nat.find_le hk⟩
    simp [combiningTime, h]
  · rintro ⟨c, hc, hck⟩
    exact sameSCC_mono (prefixDigraph_mono σ π hck) ((combiningTime_eq_some_iff σ π u v c).1 hc).1

/-- For any vertex `u`, `combiningTime σ π u u = some 0`. -/
@[simp] theorem combiningTime_self {V : Type*} {m : ℕ} (σ : Fin m → V × V)
    (π : Equiv.Perm (Fin m)) (u : V) : combiningTime σ π u u = some 0 := by
  rw [combiningTime_eq_some_iff]
  exact ⟨sameSCC_refl _ u, fun _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩

/-- For distinct vertices `u ≠ v`, any defined combining time is strictly positive. -/
theorem combiningTime_pos_of_ne {V : Type*} {m : ℕ} (σ : Fin m → V × V)
    (π : Equiv.Perm (Fin m)) {u v : V} (hne : u ≠ v) {c : ℕ}
    (hc : combiningTime σ π u v = some c) : 0 < c := by
  by_contra h0
  have hc0 : c = 0 := by omega
  subst hc0
  have h := ((combiningTime_eq_some_iff σ π u v 0).1 hc).1
  rw [prefixDigraph_zero, sameSCC_bot_iff] at h
  exact hne h

/-- `combiningTime` is symmetric in `u` and `v`. -/
theorem combiningTime_symm {V : Type*} {m : ℕ} (σ : Fin m → V × V)
    (π : Equiv.Perm (Fin m)) (u v : V) :
    combiningTime σ π u v = combiningTime σ π v u := by
  cases h : combiningTime σ π u v with
  | none =>
    symm
    rw [Option.eq_none_iff_forall_ne_some]
    intro c hc
    have h' : combiningTime σ π u v = some c := by
      rw [combiningTime_eq_some_iff] at hc ⊢
      exact ⟨sameSCC_symm hc.1, fun k hk hs ↦ hc.2 k hk (sameSCC_symm hs)⟩
    simp [h] at h'
  | some c =>
    symm
    rw [combiningTime_eq_some_iff] at h ⊢
    exact ⟨sameSCC_symm h.1, fun k hk hs ↦ h.2 k hk (sameSCC_symm hs)⟩

end Papers.arxiv_2604_26062
