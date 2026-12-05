module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Schulz, Jakob Ternes, Henning
   Woydt, "Advances in Exact and Approximate Group Closeness Centrality Maximization",
   arXiv:2603.25642, https://arxiv.org/abs/2603.25642. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_25642.GreedyLowerBound

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General-$k$ Flower-Graph Inapproximability of `Greedy`

This module formalizes the general-$k$ flower-graph remark following Theorem 2
(`main.tex:809-811`) in Christian Schulz, Jakob Ternes, and Henning Woydt, *Advances in Exact and
Approximate Group Closeness Centrality Maximization* (`arXiv:2603.25642`):

* `FlowerVertex k r` and `flowerGraph k r`: the $k$-flower graph obtained by attaching $k$ copies
  of a connected component ("flower") of $G_r - c$ to the central vertex $c$ — i.e., $k$ paths of
  length $r - 1$ radiating from $c$, each ending at an endpoint $e_a$ with $r^2$ degree-1 leaves.
* `flower_step1_unique_min`: for every $k \ge 2$ and $r \ge 2$, the central vertex $c$ is the
  unique strict minimizer of singleton group farness $f(\{v\})$.
* `flower_greedy_farness_ge`: by the pigeonhole principle over the $k$ flowers, any $k$-vertex
  subset containing $c$ misses at least one flower and therefore has group farness at least $r^3$.
* `flower_opt_farness_le`: selecting the $k$ endpoints $\{e_1, \dots, e_k\}$ achieves group
  farness at most $2 k r^2$.
* `greedy_no_approximation_guarantee_general_k` and
  `submodularGreedy_no_approximation_guarantee_general_k`: for every fixed $k \ge 2$ and every
  $\alpha > 0$, `Greedy` (under arbitrary tie-breaking or `CslibFrontier`'s `submodularGreedy`)
  fails to achieve an $\alpha$-approximation on `flowerGraph k r` for sufficiently large $r$.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2603_25642

open SimpleGraph
open Cslib.Algorithms.Lean.Submodular (submodularGreedy)

section FlowerFamily

/-- Vertex type of the $k$-flower graph $F_{k, r}$ (`main.tex:809-811`): a central vertex
`center`, together with `k` arms ("flowers"), each consisting of a path of `r - 1` stem vertices
(`step = 0` adjacent to `center`, `step = r - 2` being endpoint $e_a$) and `r^2` leaves attached
to endpoint $e_a$. -/
inductive FlowerVertex (k r : ℕ) where
  | center
  | stem (arm : Fin k) (step : Fin (r - 1))
  | leaf (arm : Fin k) (j : Fin (r ^ 2))
  deriving DecidableEq

/-- Canonical equivalence placing `FlowerVertex k r` in bijection with a finite sum type. -/
def flowerVertexEquiv (k r : ℕ) :
    FlowerVertex k r ≃ Unit ⊕ ((Fin k × Fin (r - 1)) ⊕ (Fin k × Fin (r ^ 2))) where
  toFun
    | .center => .inl ()
    | .stem a i => .inr (.inl (a, i))
    | .leaf a j => .inr (.inr (a, j))
  invFun
    | .inl () => .center
    | .inr (.inl (a, i)) => .stem a i
    | .inr (.inr (a, j)) => .leaf a j
  left_inv v := by cases v <;> rfl
  right_inv x := by rcases x with ⟨⟩ | (⟨a, i⟩ | ⟨a, j⟩) <;> rfl

/-- `Fintype` instance for `FlowerVertex k r`. -/
instance instFintypeFlowerVertex (k r : ℕ) : Fintype (FlowerVertex k r) :=
  Fintype.ofEquiv _ (flowerVertexEquiv k r).symm

/-- Exact vertex count $|V(F_{k, r})| = 1 + k (r - 1) + k r^2$. -/
theorem card_flowerVertex (k r : ℕ) :
    Fintype.card (FlowerVertex k r) = 1 + k * (r - 1) + k * r ^ 2 := by
  rw [Fintype.card_congr (flowerVertexEquiv k r)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]
  omega

/-- Sum splitting over `center`, `stem`s, and `leaf`s of `FlowerVertex k r`. -/
theorem sum_flowerVertex {k r : ℕ} (f : FlowerVertex k r → ℕ) :
    ∑ v : FlowerVertex k r, f v =
      f .center +
      (∑ a : Fin k, ∑ i : Fin (r - 1), f (.stem a i)) +
      (∑ a : Fin k, ∑ j : Fin (r ^ 2), f (.leaf a j)) := by
  rw [Fintype.sum_equiv (flowerVertexEquiv k r) f
    (fun x ↦ f ((flowerVertexEquiv k r).symm x)) (fun v ↦ by simp)]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type,
    flowerVertexEquiv, Equiv.coe_fn_symm_mk]
  omega

/-- The $k$-flower graph $F_{k, r}$ (`main.tex:809-811`). -/
def flowerGraph (k r : ℕ) : SimpleGraph (FlowerVertex k r) where
  Adj u v :=
    match u, v with
    | .center, .stem _ i => i.val = 0
    | .stem _ i, .center => i.val = 0
    | .stem a i, .stem b j => a = b ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)
    | .stem a i, .leaf b _ => a = b ∧ i.val = r - 2
    | .leaf b _, .stem a i => a = b ∧ i.val = r - 2
    | _, _ => False
  symm := ⟨fun u v h ↦ by
    cases u <;> cases v
    all_goals dsimp only at h ⊢
    all_goals first | exact h | exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun u h ↦ by
    cases u with
    | center => exact h
    | stem _ i => dsimp only at h; omega
    | leaf _ _ => exact h⟩

/-- Endpoint $e_a = \mathrm{stem}(a, r - 2)$ of the $a$-th flower ($r \ge 2$). -/
def flowerEndpoint (k r : ℕ) (hr : 2 ≤ r) (a : Fin k) : FlowerVertex k r :=
  .stem a ⟨r - 2, by omega⟩

/-- Closed-form tree distance on `FlowerVertex k r` ($r \ge 2$). -/
private def flowerDist (k r : ℕ) : FlowerVertex k r → FlowerVertex k r → ℕ
  | .center, .center => 0
  | .center, .stem _ i => i.val + 1
  | .stem _ i, .center => i.val + 1
  | .center, .leaf _ _ => r
  | .leaf _ _, .center => r
  | .stem a i, .stem b j => if a = b then Nat.dist i.val j.val else i.val + j.val + 2
  | .stem a i, .leaf b _ => if a = b then r - 1 - i.val else i.val + 1 + r
  | .leaf b _, .stem a i => if a = b then r - 1 - i.val else i.val + 1 + r
  | .leaf a i, .leaf b j => if a = b then (if i = j then 0 else 2) else 2 * r

private theorem stem_to_center_dist_le (k r : ℕ) (a : Fin k) :
    ∀ s : ℕ, ∀ i : Fin (r - 1), i.val = s →
      (flowerGraph k r).Reachable (.stem a i) .center ∧
        (flowerGraph k r).dist (.stem a i) .center ≤ s + 1 := by
  intro s
  induction s with
  | zero =>
    intro i hi
    have hadj : (flowerGraph k r).Adj (.stem a i) .center := hi
    exact ⟨hadj.reachable, (SimpleGraph.dist_eq_one_iff_adj.mpr hadj).le⟩
  | succ m ih =>
    intro i hi
    let i' : Fin (r - 1) := ⟨m, by omega⟩
    have hadj : (flowerGraph k r).Adj (.stem a i) (.stem a i') := ⟨rfl, Or.inr hi.symm⟩
    obtain ⟨hreach', hle'⟩ := ih i' rfl
    refine ⟨hadj.reachable.trans hreach', ?_⟩
    have htri := hadj.reachable.dist_triangle_left .center
    have h1 : (flowerGraph k r).dist (.stem a i) (.stem a i') = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.mpr hadj
    omega

private theorem same_arm_dist_le (k r : ℕ) (a : Fin k) :
    ∀ d : ℕ, ∀ i j : Fin (r - 1), Nat.dist i.val j.val = d →
      (flowerGraph k r).dist (.stem a i) (.stem a j) ≤ d := by
  intro d
  induction d with
  | zero =>
    intro i j hd
    have hij : i = j := Fin.ext (by simp only [Nat.dist] at hd; omega)
    subst hij
    simp
  | succ d ih =>
    intro i j hd
    by_cases hlt : i.val < j.val
    · let i' : Fin (r - 1) := ⟨i.val + 1, by omega⟩
      have hadj : (flowerGraph k r).Adj (.stem a i) (.stem a i') := ⟨rfl, Or.inl rfl⟩
      have hdist' : Nat.dist i'.val j.val = d := by
        simp only [Nat.dist, i'] at hd ⊢; omega
      have hle' := ih i' j hdist'
      have htri := hadj.reachable.dist_triangle_left (.stem a j)
      have h1 : (flowerGraph k r).dist (.stem a i) (.stem a i') = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.mpr hadj
      omega
    · have hlt' : j.val < i.val := by simp only [Nat.dist] at hd; omega
      let j' : Fin (r - 1) := ⟨j.val + 1, by omega⟩
      have hadj : (flowerGraph k r).Adj (.stem a j) (.stem a j') := ⟨rfl, Or.inl rfl⟩
      have hdist' : Nat.dist i.val j'.val = d := by
        simp only [Nat.dist, j'] at hd ⊢; omega
      have hle' := ih i j' hdist'
      have htri := hadj.reachable.symm.dist_triangle_right (.stem a i)
      have h1 : (flowerGraph k r).dist (.stem a j') (.stem a j) = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm
      omega

/-- Every $k$-flower graph $F_{k, r}$ ($r \ge 2$) is connected. -/
theorem flowerGraph_connected {k r : ℕ} (hr : 2 ≤ r) : (flowerGraph k r).Connected := by
  have : Nonempty (FlowerVertex k r) := ⟨.center⟩
  have htoC : ∀ v : FlowerVertex k r, (flowerGraph k r).Reachable v .center := by
    intro v
    cases v with
    | center => exact Reachable.refl _
    | stem a i => exact (stem_to_center_dist_le k r a i.val i rfl).1
    | leaf a j =>
      have hadj : (flowerGraph k r).Adj (.leaf a j) (flowerEndpoint k r hr a) := ⟨rfl, rfl⟩
      exact hadj.reachable.trans (stem_to_center_dist_le k r a _ _ rfl).1
  refine Connected.mk fun u v ↦ (htoC u).trans (htoC v).symm

private theorem flowerDist_lip {k r : ℕ} (hr : 2 ≤ r) {u v : FlowerVertex k r}
    (w : FlowerVertex k r) (hadj : (flowerGraph k r).Adj u v) :
    flowerDist k r u w ≤ flowerDist k r v w + 1 := by
  cases u <;> cases v <;> cases w <;>
    simp only [flowerGraph, flowerDist, Nat.dist] at hadj ⊢
  all_goals
    first
    | (rcases hadj with ⟨rfl, h⟩; split_ifs <;> omega)
    | (split_ifs <;> omega)
    | omega

private theorem flowerDist_le_dist {k r : ℕ} (hr : 2 ≤ r) (u v : FlowerVertex k r) :
    flowerDist k r u v ≤ (flowerGraph k r).dist u v := by
  obtain ⟨p, hp⟩ := (flowerGraph_connected (k := k) hr).exists_walk_length_eq_dist u v
  rw [← hp]
  clear hp
  induction p with
  | nil =>
    rename_i x
    cases x <;> simp [flowerDist, Nat.dist]
  | @cons a b c hadj q ih =>
    have hlip := flowerDist_lip hr c hadj
    simp only [Walk.length_cons]
    omega

private theorem dist_le_flowerDist {k r : ℕ} (hr : 2 ≤ r) (u v : FlowerVertex k r) :
    (flowerGraph k r).dist u v ≤ flowerDist k r u v := by
  have hconn := flowerGraph_connected (k := k) hr
  have hl_end : ∀ (a : Fin k) (j : Fin (r ^ 2)),
      (flowerGraph k r).dist (.leaf a j) (flowerEndpoint k r hr a) = 1 :=
    fun a j ↦ SimpleGraph.dist_eq_one_iff_adj.mpr ⟨rfl, rfl⟩
  have hstem_c : ∀ (a : Fin k) (i : Fin (r - 1)),
      (flowerGraph k r).dist (.stem a i) .center ≤ i.val + 1 :=
    fun a i ↦ (stem_to_center_dist_le k r a i.val i rfl).2
  have hleaf_c : ∀ (a : Fin k) (j : Fin (r ^ 2)),
      (flowerGraph k r).dist (.leaf a j) .center ≤ r := fun a j ↦ by
    have htri := hconn.dist_triangle (u := .leaf a j) (v := flowerEndpoint k r hr a) (w := .center)
    have h1 := hl_end a j
    have h2 := hstem_c a ⟨r - 2, by omega⟩
    simp only [flowerEndpoint] at htri h1 h2
    omega
  cases u with
  | center =>
    cases v with
    | center => simp [flowerDist]
    | stem b j => rw [SimpleGraph.dist_comm]; exact hstem_c b j
    | leaf b j => rw [SimpleGraph.dist_comm]; exact hleaf_c b j
  | stem a i =>
    cases v with
    | center => exact hstem_c a i
    | stem b j =>
      simp only [flowerDist]
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte]; exact same_arm_dist_le k r a _ i j rfl
      · simp only [hab, ↓reduceIte]
        have htri := hconn.dist_triangle (u := .stem a i) (v := .center) (w := .stem b j)
        have h1 := hstem_c a i
        have h2 : (flowerGraph k r).dist .center (.stem b j) ≤ j.val + 1 := by
          rw [SimpleGraph.dist_comm]; exact hstem_c b j
        omega
    | leaf b j =>
      simp only [flowerDist]
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte]
        have htri := hconn.dist_triangle (u := .stem a i) (v := flowerEndpoint k r hr a)
          (w := .leaf a j)
        have h1 : (flowerGraph k r).dist (flowerEndpoint k r hr a) (.leaf a j) = 1 := by
          rw [SimpleGraph.dist_comm]; exact hl_end a j
        have h2 := same_arm_dist_le k r a _ i ⟨r - 2, by omega⟩ rfl
        simp only [flowerEndpoint, Nat.dist] at htri h1 h2
        omega
      · simp only [hab, ↓reduceIte]
        have htri := hconn.dist_triangle (u := .stem a i) (v := .center) (w := .leaf b j)
        have h1 := hstem_c a i
        have h2 : (flowerGraph k r).dist .center (.leaf b j) ≤ r := by
          rw [SimpleGraph.dist_comm]; exact hleaf_c b j
        omega
  | leaf a i =>
    cases v with
    | center => exact hleaf_c a i
    | stem b j =>
      simp only [flowerDist]
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte]
        have htri := hconn.dist_triangle (u := .leaf a i) (v := flowerEndpoint k r hr a)
          (w := .stem a j)
        have h1 := hl_end a i
        have h2 := same_arm_dist_le k r a _ ⟨r - 2, by omega⟩ j rfl
        simp only [flowerEndpoint, Nat.dist] at htri h1 h2
        omega
      · simp only [Ne.symm hab, ↓reduceIte]
        have htri := hconn.dist_triangle (u := .leaf a i) (v := .center) (w := .stem b j)
        have h1 := hleaf_c a i
        have h2 : (flowerGraph k r).dist .center (.stem b j) ≤ j.val + 1 := by
          rw [SimpleGraph.dist_comm]; exact hstem_c b j
        omega
    | leaf b j =>
      simp only [flowerDist]
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte]
        by_cases hij : i = j
        · subst hij; simp [SimpleGraph.dist_self]
        · simp only [hij, ↓reduceIte]
          have htri := hconn.dist_triangle (u := .leaf a i) (v := flowerEndpoint k r hr a)
            (w := .leaf a j)
          have h1 := hl_end a i
          have h2 : (flowerGraph k r).dist (flowerEndpoint k r hr a) (.leaf a j) = 1 := by
            rw [SimpleGraph.dist_comm]; exact hl_end a j
          omega
      · simp only [hab, ↓reduceIte]
        have htri := hconn.dist_triangle (u := .leaf a i) (v := .center) (w := .leaf b j)
        have h1 := hleaf_c a i
        have h2 : (flowerGraph k r).dist .center (.leaf b j) ≤ r := by
          rw [SimpleGraph.dist_comm]; exact hleaf_c b j
        omega

private theorem flowerGraph_dist_eq {k r : ℕ} (hr : 2 ≤ r) (u v : FlowerVertex k r) :
    (flowerGraph k r).dist u v = flowerDist k r u v :=
  le_antisymm (dist_le_flowerDist hr u v) (flowerDist_le_dist hr u v)

/-- Step 1 of `Greedy` on $F_{k, r}$ (`main.tex:810`): for every $k \ge 2$ and $r \ge 2$, the
central vertex `center` is the unique strict minimizer of singleton group farness $f(\{v\})$. -/
theorem flower_step1_unique_min {k r : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r) (v : FlowerVertex k r)
    (hv : v ≠ .center) :
    groupFarness (flowerGraph k r) {.center} < groupFarness (flowerGraph k r) {v} := by
  have hstem_min : ∀ (a₀ : Fin k) (s : Fin (r - 1)),
      groupFarness (flowerGraph k r) {.center} < groupFarness (flowerGraph k r) {.stem a₀ s} := by
    intro a₀ s
    let a₁ : Fin k := ⟨(a₀.val + 1) % k, Nat.mod_lt _ (by omega)⟩
    have ha_ne : a₁ ≠ a₀ := by
      intro h
      have hval : (a₀.val + 1) % k = a₀.val := congrArg Fin.val h
      by_cases hlt : a₀.val + 1 < k
      · rw [Nat.mod_eq_of_lt hlt] at hval; omega
      · have heq : a₀.val + 1 = k := by omega
        rw [heq, Nat.mod_self] at hval; omega
    rw [groupFarness_singleton, groupFarness_singleton, sum_flowerVertex, sum_flowerVertex]
    simp only [flowerGraph_dist_eq hr, flowerDist]
    have hsplit : ∀ f : Fin k → ℕ,
        ∑ a : Fin k, f a = f a₀ + f a₁ + ∑ a ∈ (Finset.univ.erase a₀).erase a₁, f a := by
      intro f
      have ha₁_mem : a₁ ∈ Finset.univ.erase a₀ :=
        Finset.mem_erase.mpr ⟨ha_ne, Finset.mem_univ a₁⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀),
        ← Finset.add_sum_erase _ _ ha₁_mem, add_assoc]
    have hstems :
        ∑ a : Fin k, ∑ i : Fin (r - 1), (i.val + 1) ≤
          ∑ a : Fin k, ∑ i : Fin (r - 1),
            (if a = a₀ then Nat.dist i.val s.val else i.val + s.val + 2) := by
      rw [hsplit, hsplit]
      have hpair :
          (∑ i : Fin (r - 1), (i.val + 1)) + (∑ i : Fin (r - 1), (i.val + 1)) ≤
            (∑ i : Fin (r - 1),
              (if a₀ = a₀ then Nat.dist i.val s.val else i.val + s.val + 2)) +
            (∑ i : Fin (r - 1),
              (if a₁ = a₀ then Nat.dist i.val s.val else i.val + s.val + 2)) := by
        simp only [↓reduceIte, ha_ne, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simp only [Nat.dist]
        omega
      have hrest :
          ∑ a ∈ (Finset.univ.erase a₀).erase a₁, ∑ i : Fin (r - 1), (i.val + 1) ≤
            ∑ a ∈ (Finset.univ.erase a₀).erase a₁, ∑ i : Fin (r - 1),
              (if a = a₀ then Nat.dist i.val s.val else i.val + s.val + 2) := by
        refine Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun i _ ↦ ?_
        have hne : a ≠ a₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
        simp only [hne, ↓reduceIte]
        omega
      omega
    have hleaves :
        ∑ _a : Fin k, ∑ _j : Fin (r ^ 2), r ≤
          ∑ a : Fin k, ∑ _j : Fin (r ^ 2),
            (if a₀ = a then r - 1 - s.val else s.val + 1 + r) := by
      rw [hsplit, hsplit]
      have hpair :
          (∑ _j : Fin (r ^ 2), r) + (∑ _j : Fin (r ^ 2), r) ≤
            (∑ _j : Fin (r ^ 2), (if a₀ = a₀ then r - 1 - s.val else s.val + 1 + r)) +
            (∑ _j : Fin (r ^ 2), (if a₀ = a₁ then r - 1 - s.val else s.val + 1 + r)) := by
        simp only [↓reduceIte, ha_ne.symm, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun _ _ ↦ by omega
      have hrest :
          ∑ _a ∈ (Finset.univ.erase a₀).erase a₁, ∑ _j : Fin (r ^ 2), r ≤
            ∑ a ∈ (Finset.univ.erase a₀).erase a₁, ∑ _j : Fin (r ^ 2),
              (if a₀ = a then r - 1 - s.val else s.val + 1 + r) := by
        refine Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun _ _ ↦ ?_
        have hne : a₀ ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1.symm
        simp only [hne, ↓reduceIte]
        omega
      omega
    omega
  cases v with
  | center => exact absurd rfl hv
  | stem a₀ s => exact hstem_min a₀ s
  | leaf a₀ j₀ =>
    have hend_lt := hstem_min a₀ ⟨r - 2, by omega⟩
    have hleaf_gt :
        groupFarness (flowerGraph k r) {flowerEndpoint k r hr a₀} <
          groupFarness (flowerGraph k r) {.leaf a₀ j₀} := by
      rw [groupFarness_singleton, groupFarness_singleton, sum_flowerVertex, sum_flowerVertex]
      simp only [flowerGraph_dist_eq hr, flowerEndpoint, flowerDist]
      have hstems :
          ∑ a : Fin k, ∑ i : Fin (r - 1),
            (if a = a₀ then Nat.dist i.val (r - 2) else i.val + (r - 2) + 2) ≤
          ∑ a : Fin k, ∑ i : Fin (r - 1),
            (if a = a₀ then r - 1 - i.val else i.val + 1 + r) := by
        refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
        by_cases ha : a = a₀
        · simp only [ha, ↓reduceIte, Nat.dist]; omega
        · simp only [ha, ↓reduceIte]; omega
      have hleaves :
          ∑ a : Fin k, ∑ _j : Fin (r ^ 2),
            (if a₀ = a then r - 1 - (r - 2) else r - 2 + 1 + r) ≤
          ∑ a : Fin k, ∑ j : Fin (r ^ 2),
            (if a = a₀ then if j = j₀ then 0 else 2 else 2 * r) := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        by_cases ha : a = a₀
        · subst ha
          simp only [↓reduceIte]
          have h1eq : r - 1 - (r - 2) = 1 := by omega
          simp only [h1eq]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
          simp only [↓reduceIte, zero_add]
          have hpt : ∀ j ∈ Finset.univ.erase j₀, (if j = j₀ then 0 else 2) = 2 :=
            fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
          rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
          have hr4 : 4 ≤ r ^ 2 := by nlinarith
          simp only [smul_eq_mul]
          omega
        · have ha' : a₀ ≠ a := Ne.symm ha
          simp only [ha, ha', ↓reduceIte]
          exact Finset.sum_le_sum fun _ _ ↦ by omega
      omega
    exact hend_lt.trans hleaf_gt

/-- Every `k`-step greedy run ($k \ge 2$) on $F_{k, r}$ ($r \ge 2$) starts by picking `center`,
for any objective antitone in singleton farness (`main.tex:810`). -/
theorem flower_center_mem_greedy_run {k r : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r)
    {obj : Finset (FlowerVertex k r) → ℝ}
    (h1 : ∀ u v : FlowerVertex k r,
      (obj {u} ≤ obj {v} ↔
        groupFarness (flowerGraph k r) {v} ≤ groupFarness (flowerGraph k r) {u}))
    {m : ℕ} (hm : 1 ≤ m) {S_G : Finset (FlowerVertex k r)} (hrun : IsGreedyRun obj m S_G) :
    FlowerVertex.center ∈ S_G := by
  induction hrun with
  | zero => omega
  | @succ t T x hT hstep ih =>
    cases t with
    | zero =>
      cases hT with
      | zero =>
        have hx : x = .center := by
          by_contra hne
          have hlt := flower_step1_unique_min hk hr x hne
          have hle := (h1 .center x).mp
            (by simpa using (isGreedyStep_iff.mp hstep).2 .center (Finset.notMem_empty _))
          omega
        subst hx
        exact Finset.mem_insert_self _ _
    | succ t' =>
      exact Finset.mem_insert_of_mem (ih (by omega))

/-- Pigeonhole farness lower bound (`main.tex:810`): any `k`-vertex subset of $F_{k, r}$
containing `center` omits at least one flower and therefore has group farness at least $r^3$. -/
theorem flower_farness_ge_of_center_mem {k r : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r)
    {S : Finset (FlowerVertex k r)} (hScard : S.card = k) (hC : .center ∈ S) :
    r ^ 3 ≤ groupFarness (flowerGraph k r) S := by
  let aDefault : Fin k := ⟨0, by omega⟩
  let armOf : FlowerVertex k r → Fin k
    | .center => aDefault
    | .stem a _ => a
    | .leaf a _ => a
  have herase_card : (S.erase .center).card = k - 1 := by
    rw [Finset.card_erase_of_mem hC, hScard]
  have himg_lt : ((S.erase .center).image armOf).card < (Finset.univ : Finset (Fin k)).card := by
    have hle := Finset.card_image_le (s := S.erase .center) (f := armOf)
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨a_miss, -, ha_miss⟩ := Finset.exists_mem_notMem_of_card_lt_card himg_lt
  have hS_ne : S.Nonempty := ⟨.center, hC⟩
  have hleaf_ge : ∀ j : Fin (r ^ 2), r ≤ distToSet (flowerGraph k r) (.leaf a_miss j) S := by
    intro j
    obtain ⟨w, hwS, hdw⟩ := exists_mem_dist_eq_distToSet (G := flowerGraph k r)
      (v := .leaf a_miss j) hS_ne
    rw [← hdw, flowerGraph_dist_eq hr]
    cases w with
    | center => simp [flowerDist]
    | stem b i =>
      have hne : b ≠ a_miss := by
        intro heq
        apply ha_miss
        exact Finset.mem_image.mpr ⟨.stem b i,
          Finset.mem_erase.mpr ⟨by simp, hwS⟩, heq⟩
      simp only [flowerDist, hne, ↓reduceIte]
      omega
    | leaf b l =>
      have hne : b ≠ a_miss := by
        intro heq
        apply ha_miss
        exact Finset.mem_image.mpr ⟨.leaf b l,
          Finset.mem_erase.mpr ⟨by simp, hwS⟩, heq⟩
      simp only [flowerDist, hne.symm, ↓reduceIte]
      omega
  rw [groupFarness_eq_sum, sum_flowerVertex]
  have harm_ge : r ^ 3 ≤ ∑ j : Fin (r ^ 2), distToSet (flowerGraph k r) (.leaf a_miss j) S := by
    calc r ^ 3 = ∑ _j : Fin (r ^ 2), r := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ring
      _ ≤ ∑ j : Fin (r ^ 2), distToSet (flowerGraph k r) (.leaf a_miss j) S :=
          Finset.sum_le_sum fun j _ ↦ hleaf_ge j
  have htot_ge :
      ∑ j : Fin (r ^ 2), distToSet (flowerGraph k r) (.leaf a_miss j) S ≤
        ∑ a : Fin k, ∑ j : Fin (r ^ 2), distToSet (flowerGraph k r) (.leaf a j) S :=
    Finset.single_le_sum (f := fun a : Fin k ↦
      ∑ j : Fin (r ^ 2), distToSet (flowerGraph k r) (.leaf a j) S)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a_miss)
  omega

/-- Benchmark upper bound (`main.tex:811`): selecting the $k$ flower endpoints
$S_e = \{e_a \mid a \in \mathrm{Fin}\,k\}$ achieves group farness at most $2 k r^2$. -/
theorem flower_opt_farness_le {k r : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r) :
    let S_e : Finset (FlowerVertex k r) := Finset.univ.image (flowerEndpoint k r hr)
    S_e.card = k ∧ groupFarness (flowerGraph k r) S_e ≤ 2 * k * r ^ 2 := by
  intro S_e
  have hinj : Function.Injective (flowerEndpoint k r hr) := by
    intro a b h
    simpa [flowerEndpoint] using h
  have hcard : S_e.card = k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  refine ⟨hcard, ?_⟩
  rw [groupFarness_eq_sum, sum_flowerVertex]
  have hcenter : distToSet (flowerGraph k r) .center S_e ≤ r - 1 := by
    let a0 : Fin k := ⟨0, by omega⟩
    have hmem : flowerEndpoint k r hr a0 ∈ S_e :=
      Finset.mem_image.mpr ⟨a0, Finset.mem_univ _, rfl⟩
    calc distToSet (flowerGraph k r) .center S_e
        ≤ (flowerGraph k r).dist .center (flowerEndpoint k r hr a0) :=
          distToSet_le_of_mem hmem
      _ = r - 1 := by
          rw [flowerGraph_dist_eq hr]
          simp only [flowerEndpoint, flowerDist]
          omega
  have hstems :
      ∑ a : Fin k, ∑ i : Fin (r - 1), distToSet (flowerGraph k r) (.stem a i) S_e ≤
        k * ((r - 1) * (r - 2)) := by
    have hpt : ∀ (a : Fin k) (i : Fin (r - 1)),
        distToSet (flowerGraph k r) (.stem a i) S_e ≤ r - 2 := fun a i ↦ by
      have hmem : flowerEndpoint k r hr a ∈ S_e :=
        Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
      calc distToSet (flowerGraph k r) (.stem a i) S_e
          ≤ (flowerGraph k r).dist (.stem a i) (flowerEndpoint k r hr a) :=
            distToSet_le_of_mem hmem
        _ = Nat.dist i.val (r - 2) := by
            rw [flowerGraph_dist_eq hr]
            simp only [flowerEndpoint, flowerDist, ↓reduceIte]
        _ ≤ r - 2 := by simp only [Nat.dist]; omega
    calc ∑ a : Fin k, ∑ i : Fin (r - 1), distToSet (flowerGraph k r) (.stem a i) S_e
        ≤ ∑ _a : Fin k, ∑ _i : Fin (r - 1), (r - 2) :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun i _ ↦ hpt a i
      _ = k * ((r - 1) * (r - 2)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hleaves :
      ∑ a : Fin k, ∑ j : Fin (r ^ 2), distToSet (flowerGraph k r) (.leaf a j) S_e ≤
        k * r ^ 2 := by
    have hpt : ∀ (a : Fin k) (j : Fin (r ^ 2)),
        distToSet (flowerGraph k r) (.leaf a j) S_e ≤ 1 := fun a j ↦ by
      have hmem : flowerEndpoint k r hr a ∈ S_e :=
        Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
      calc distToSet (flowerGraph k r) (.leaf a j) S_e
          ≤ (flowerGraph k r).dist (.leaf a j) (flowerEndpoint k r hr a) :=
            distToSet_le_of_mem hmem
        _ = 1 := by
            rw [flowerGraph_dist_eq hr]
            simp only [flowerEndpoint, flowerDist, ↓reduceIte]
            omega
    calc ∑ a : Fin k, ∑ j : Fin (r ^ 2), distToSet (flowerGraph k r) (.leaf a j) S_e
        ≤ ∑ _a : Fin k, ∑ _j : Fin (r ^ 2), 1 :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun j _ ↦ hpt a j
      _ = k * r ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have halg : (r - 1) + k * ((r - 1) * (r - 2)) ≤ k * r ^ 2 := by
    have h1 : r - 1 ≤ k * (r - 1) := Nat.le_mul_of_pos_left (r - 1) (by omega)
    have h2 : (r - 1) * (r - 2) + (r - 1) ≤ r ^ 2 := by
      have hr2 : r = (r - 2) + 2 := by omega
      have hr1 : r - 1 = (r - 2) + 1 := by omega
      nlinarith
    have h3 : k * ((r - 1) * (r - 2)) + k * (r - 1) =
        k * ((r - 1) * (r - 2) + (r - 1)) := by ring
    have h4 : k * ((r - 1) * (r - 2) + (r - 1)) ≤ k * r ^ 2 :=
      Nat.mul_le_mul_left k h2
    omega
  have htwo : 2 * k * r ^ 2 = k * r ^ 2 + k * r ^ 2 := by ring
  omega

/-- **General-$k$ inapproximability of `Greedy` (`main.tex:809-811`)**: for every fixed integer
$k \ge 2$ and every $\alpha > 0$, there exists $r \ge 2$ such that on the connected $k$-flower
graph $F_{k, r}$, every $k$-step `Greedy` output `S_G` (whether optimizing normalized
`groupCloseness` or constant-numerator `groupClosenessConst` with $x > 0$) satisfies
$c(S_G) < \alpha \cdot c(S^*)$ and $c_x(S_G) < \alpha \cdot c_x(S^*)$ relative to every optimal
solution `S_star`. -/
theorem greedy_no_approximation_guarantee_general_k {k : ℕ} (hk : 2 ≤ k) {α : ℝ} (hα : 0 < α) :
    ∃ (r : ℕ) (_hr : 2 ≤ r),
      (flowerGraph k r).Connected ∧
      (∀ (S_G S_star : Finset (FlowerVertex k r)),
        IsGreedyRun (groupCloseness (flowerGraph k r)) k S_G →
        IsOptimalGCCM (flowerGraph k r) k S_star →
          groupCloseness (flowerGraph k r) S_G <
            α * groupCloseness (flowerGraph k r) S_star) ∧
      (∀ (x : ℝ), 0 < x →
        ∀ (S_G S_star : Finset (FlowerVertex k r)),
          IsGreedyRun (groupClosenessConst (flowerGraph k r) x) k S_G →
          IsOptimalGCCM (flowerGraph k r) k S_star →
            groupClosenessConst (flowerGraph k r) x S_G <
              α * groupClosenessConst (flowerGraph k r) x S_star) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (k : ℝ) / α)
  let r := max 2 N
  have hr : 2 ≤ r := le_max_left 2 N
  have hr_gt : 2 * (k : ℝ) / α < (r : ℝ) :=
    lt_of_lt_of_le hN (by exact_mod_cast le_max_right 2 N)
  have hconn := flowerGraph_connected (k := k) hr
  have hcard : k < Fintype.card (FlowerVertex k r) := by
    rw [card_flowerVertex]
    have hr4 : 4 ≤ r ^ 2 := by nlinarith
    have hkr : 4 * k ≤ k * r ^ 2 := by nlinarith
    omega
  obtain ⟨hSe_card, hSe_le⟩ := flower_opt_farness_le hk hr
  have hratio_of : ∀ {S_G S_star : Finset (FlowerVertex k r)},
      r ^ 3 ≤ groupFarness (flowerGraph k r) S_G →
      groupFarness (flowerGraph k r) S_star ≤ 2 * k * r ^ 2 →
        (groupFarness (flowerGraph k r) S_star : ℝ) <
          α * (groupFarness (flowerGraph k r) S_G : ℝ) := by
    intro S_G S_star hSG_ge hSstar_le
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    have hle_star : (groupFarness (flowerGraph k r) S_star : ℝ) ≤ 2 * (k : ℝ) * (r : ℝ) ^ 2 := by
      exact_mod_cast hSstar_le
    have hge_G : (r : ℝ) ^ 3 ≤ (groupFarness (flowerGraph k r) S_G : ℝ) := by
      exact_mod_cast hSG_ge
    have h2k_lt : 2 * (k : ℝ) < α * (r : ℝ) := by
      linarith [(div_lt_iff₀ hα).mp hr_gt]
    have hmul_r2 : 2 * (k : ℝ) * (r : ℝ) ^ 2 < α * (r : ℝ) ^ 3 := by
      have hr2_pos : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
      have := mul_lt_mul_of_pos_right h2k_lt hr2_pos
      linarith
    nlinarith
  refine ⟨r, hr, hconn, ?_, ?_⟩
  · intro S_G S_star hrun hopt
    have h1 : ∀ u v : FlowerVertex k r,
        (groupCloseness (flowerGraph k r) {u} ≤ groupCloseness (flowerGraph k r) {v} ↔
          groupFarness (flowerGraph k r) {v} ≤ groupFarness (flowerGraph k r) {u}) :=
      fun u v ↦ groupCloseness_le_iff_groupFarness_ge hconn le_rfl (by omega)
        (Finset.card_singleton u) (Finset.card_singleton v)
    have hC : .center ∈ S_G := flower_center_mem_greedy_run hk hr h1 (by omega) hrun
    have hSG_card : S_G.card = k := hrun.card_eq
    have hSstar_card : S_star.card = k := (isOptimalGCCM_iff.mp hopt).1
    have hSG_ge : r ^ 3 ≤ groupFarness (flowerGraph k r) S_G :=
      flower_farness_ge_of_center_mem hk hr hSG_card hC
    have hSstar_le : groupFarness (flowerGraph k r) S_star ≤ 2 * k * r ^ 2 :=
      ((isOptimalGCCM_iff.mp hopt).2 _ hSe_card).trans hSe_le
    have hSG_ne : S_G.Nonempty := Finset.card_pos.mp (by omega)
    have hSstar_ne : S_star.Nonempty := Finset.card_pos.mp (by omega)
    have hSG_lt : S_G.card < Fintype.card (FlowerVertex k r) := by rw [hSG_card]; exact hcard
    have hSstar_lt : S_star.card < Fintype.card (FlowerVertex k r) := by
      rw [hSstar_card]; exact hcard
    have hfSG_pos : (0 : ℝ) < (groupFarness (flowerGraph k r) S_G : ℝ) := by
      exact_mod_cast groupFarness_pos_of_card_lt hconn hSG_ne hSG_lt
    have hfStar_pos : (0 : ℝ) < (groupFarness (flowerGraph k r) S_star : ℝ) := by
      exact_mod_cast groupFarness_pos_of_card_lt hconn hSstar_ne hSstar_lt
    have hratio := hratio_of hSG_ge hSstar_le
    rw [groupCloseness_eq_div _ hSG_ne, groupCloseness_eq_div _ hSstar_ne, hSG_card, hSstar_card,
      mul_div_assoc', div_lt_div_iff₀ hfSG_pos hfStar_pos]
    have hnum_pos : (0 : ℝ) < ((Fintype.card (FlowerVertex k r) - k : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_pos_of_lt hcard
    have hmul := mul_lt_mul_of_pos_left hratio hnum_pos
    linarith
  · intro x hx S_G S_star hrun hopt
    have h1_const : ∀ u v : FlowerVertex k r,
        (groupClosenessConst (flowerGraph k r) x {u} ≤
            groupClosenessConst (flowerGraph k r) x {v} ↔
          groupFarness (flowerGraph k r) {v} ≤ groupFarness (flowerGraph k r) {u}) :=
      fun u v ↦ groupClosenessConst_le_iff_groupFarness_ge hconn hx
        (Finset.singleton_nonempty u) (Finset.singleton_nonempty v) (by simp; omega)
        (by simp; omega)
    have hC : .center ∈ S_G := flower_center_mem_greedy_run hk hr h1_const (by omega) hrun
    have hSG_card : S_G.card = k := hrun.card_eq
    have hSstar_card : S_star.card = k := (isOptimalGCCM_iff.mp hopt).1
    have hSG_ge : r ^ 3 ≤ groupFarness (flowerGraph k r) S_G :=
      flower_farness_ge_of_center_mem hk hr hSG_card hC
    have hSstar_le : groupFarness (flowerGraph k r) S_star ≤ 2 * k * r ^ 2 :=
      ((isOptimalGCCM_iff.mp hopt).2 _ hSe_card).trans hSe_le
    have hSG_ne : S_G.Nonempty := Finset.card_pos.mp (by omega)
    have hSstar_ne : S_star.Nonempty := Finset.card_pos.mp (by omega)
    have hSG_lt : S_G.card < Fintype.card (FlowerVertex k r) := by rw [hSG_card]; exact hcard
    have hSstar_lt : S_star.card < Fintype.card (FlowerVertex k r) := by
      rw [hSstar_card]; exact hcard
    have hfSG_pos : (0 : ℝ) < (groupFarness (flowerGraph k r) S_G : ℝ) := by
      exact_mod_cast groupFarness_pos_of_card_lt hconn hSG_ne hSG_lt
    have hfStar_pos : (0 : ℝ) < (groupFarness (flowerGraph k r) S_star : ℝ) := by
      exact_mod_cast groupFarness_pos_of_card_lt hconn hSstar_ne hSstar_lt
    have hratio := hratio_of hSG_ge hSstar_le
    rw [groupClosenessConst_eq_div x hSG_ne hSG_lt,
      groupClosenessConst_eq_div x hSstar_ne hSstar_lt,
      mul_div_assoc', div_lt_div_iff₀ hfSG_pos hfStar_pos]
    have hmul := mul_lt_mul_of_pos_left hratio hx
    linarith

/-- Instantiation of `greedy_no_approximation_guarantee_general_k` for
`Cslib.Algorithms.Lean.Submodular.submodularGreedy`. -/
theorem submodularGreedy_no_approximation_guarantee_general_k {k : ℕ} (hk : 2 ≤ k)
    {α : ℝ} (hα : 0 < α) :
    ∃ (r : ℕ) (_hr : 2 ≤ r),
      (flowerGraph k r).Connected ∧
      ∀ (xs : List (FlowerVertex k r)), (∀ v, v ∈ xs) →
      ∀ (S_star : Finset (FlowerVertex k r)),
        IsOptimalGCCM (flowerGraph k r) k S_star →
          groupCloseness (flowerGraph k r)
              (submodularGreedy (groupCloseness (flowerGraph k r)) xs k) <
            α * groupCloseness (flowerGraph k r) S_star := by
  obtain ⟨r, hr, hconn, hmain, -⟩ := greedy_no_approximation_guarantee_general_k hk hα
  refine ⟨r, hr, hconn, fun xs hfull S_star hopt ↦ ?_⟩
  have hcard : k ≤ Fintype.card (FlowerVertex k r) := by
    rw [card_flowerVertex]
    have hr4 : 4 ≤ r ^ 2 := by nlinarith
    have hkr : 4 * k ≤ k * r ^ 2 := by nlinarith
    omega
  exact hmain _ S_star (submodularGreedy_isGreedyRun _ xs hfull hcard) hopt

end FlowerFamily

end Papers.arxiv_2603_25642
