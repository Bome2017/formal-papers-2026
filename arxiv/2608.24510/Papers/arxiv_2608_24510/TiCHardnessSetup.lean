module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leon Kullmann, Phuoc Lucky Trinh, Leon
   Kellerhals, Mitja Krebs, André Nichterlein, Stefan Schmid, "Designing Caterpillars for
   Graphs: Approximation and Hardness", arXiv:2608.24510, https://arxiv.org/abs/2608.24510.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24510.Defs
public import Papers.arxiv_2608_24510.Caterpillar
public import Papers.arxiv_2608_24510.StructuralLemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tree-in-Caterpillar Hardness Construction and Forward Direction

This module formalizes the Section 3 reduction tree `T` (`main.tex:1073-1104`), its parameters
`λ, κ₀, κ₁, κ₂, Δ, W`, its tree structure, exact edge-cost decomposition, exact vertex degrees,
intended host caterpillar `C`, and **Lemma `lm:Tree-into-Caterpillar_=>`** (`main.tex:1280-1560`).

## Main definitions

* `Papers.arxiv_2608_24510.ticLambda`, `ticK0`, `ticK1`, `ticK2`, `ticDelta`, `ticScale`,
  `ticNumVerts`, `ticNumEdges`, `ticTargetW`: Section 3 reduction parameters.
* `Papers.arxiv_2608_24510.TiCV`, `Papers.arxiv_2608_24510.ticTree`: the constructed tree `T`.
* `Papers.arxiv_2608_24510.ticIntendedLayout`: the intended `Δ`-legged caterpillar layout.

## Main results

* `Papers.arxiv_2608_24510.ticTree_isTree`: `ticTree hn a B` is a tree on `ticNumVerts n B`
  vertices.
* `Papers.arxiv_2608_24510.graphCost_ticTree`: exact 6-family decomposition of
  `graphCost (ticTree hn a B) C`.
* `Papers.arxiv_2608_24510.tic_forward_core` (**Lemma `lm:Tree-into-Caterpillar_=>`**): any
  3-partition induces a `Δ`-legged (and `(Δ + 2)`-degree) caterpillar of exact cost `W`. -/

public section

namespace Papers.arxiv_2608_24510

/-! ### Section 3 reduction parameters (`main.tex:1079-1091, 1284-1285`) -/

/-- Excess stretch `λ(n) = 3 (σ(n) + n - 1)` from edges `β_1 α_i` (`main.tex:1084`). -/
def ticLambda (n : ℕ) : ℕ := 3 * (sigma n + n - 1)

/-- Total item sum `κ₀ = n B` (`main.tex:1088`). -/
def ticK0 (n B : ℕ) : ℕ := n * B

/-- Number of auxiliary high-degree stars `κ₁ = 2 ((κ₀ - 3n) + λ(n) + 1) + 1` (`main.tex:1089`). -/
def ticK1 (n B : ℕ) : ℕ := 2 * ((ticK0 n B - 3 * n) + ticLambda n + 1) + 1

/-- Leaf count `κ₂ = (κ₀ - 3n) + σ(n + κ₁) + λ(n) + B + 1` of each `B_j` (`main.tex:1090`). -/
def ticK2 (n B : ℕ) : ℕ :=
  (ticK0 n B - 3 * n) + sigma (n + ticK1 n B) + ticLambda n + B + 1

/-- Leg-bound `Δ = κ₂ + B` (`main.tex:1284`). -/
def ticDelta (n B : ℕ) : ℕ := ticK2 n B + B

/-- Even scaling factor `4 (λ(n) + 3n + 5)` ensuring assumptions (1)–(3) (`main.tex:1625-1630`)
and evenness for Remark 1 (`main.tex:1739`). -/
def ticScale (n : ℕ) : ℕ := 4 * (ticLambda n + 3 * n + 5)

/-- Total vertex count of `ticTree` when `∑ a_i = n B` and `B ≥ 3n + 1`. -/
def ticNumVerts (n B : ℕ) : ℕ :=
  ticK0 n B + n * (ticK2 n B + 1) + ticK1 n B * (ticK2 n B + B - 3 * n)

/-- Total edge count `|E(T)| = |V(T)| - 1` of `ticTree`. -/
def ticNumEdges (n B : ℕ) : ℕ := ticNumVerts n B - 1

/-- Target cost `W = |E(T)| + σ(n + κ₁) + λ(n) + (κ₀ - 3n)` (`main.tex:1285`). -/
def ticTargetW (n B : ℕ) : ℕ :=
  ticNumEdges n B + sigma (n + ticK1 n B) + ticLambda n + (ticK0 n B - 3 * n)

/-- Unfolding equation for `ticLambda`. -/
theorem ticLambda_eq (n : ℕ) : ticLambda n = 3 * (sigma n + n - 1) := by unfold ticLambda; rfl

/-- Unfolding equation for `ticK0`. -/
theorem ticK0_eq (n B : ℕ) : ticK0 n B = n * B := by unfold ticK0; rfl

/-- Unfolding equation for `ticK1`. -/
theorem ticK1_eq (n B : ℕ) : ticK1 n B = 2 * ((ticK0 n B - 3 * n) + ticLambda n + 1) + 1 := by
  unfold ticK1; rfl

/-- Unfolding equation for `ticK2`. -/
theorem ticK2_eq (n B : ℕ) :
    ticK2 n B = (ticK0 n B - 3 * n) + sigma (n + ticK1 n B) + ticLambda n + B + 1 := by
  unfold ticK2; rfl

/-- Unfolding equation for `ticDelta`. -/
theorem ticDelta_eq (n B : ℕ) : ticDelta n B = ticK2 n B + B := by unfold ticDelta; rfl

/-- Unfolding equation for `ticScale`. -/
theorem ticScale_eq (n : ℕ) : ticScale n = 4 * (ticLambda n + 3 * n + 5) := by unfold ticScale; rfl

/-- Unfolding equation for `ticNumVerts`. -/
theorem ticNumVerts_eq (n B : ℕ) :
    ticNumVerts n B = ticK0 n B + n * (ticK2 n B + 1) + ticK1 n B * (ticK2 n B + B - 3 * n) := by
  unfold ticNumVerts; rfl

/-- Unfolding equation for `ticNumEdges`. -/
theorem ticNumEdges_eq (n B : ℕ) : ticNumEdges n B = ticNumVerts n B - 1 := by
  unfold ticNumEdges; rfl

/-- Unfolding equation for `ticTargetW`. -/
theorem ticTargetW_eq (n B : ℕ) :
    ticTargetW n B =
      ticNumEdges n B + sigma (n + ticK1 n B) + ticLambda n + (ticK0 n B - 3 * n) := by
  unfold ticTargetW; rfl

/-- `ticK1 n B` is always odd and at least `3` (and at least `5` when `n ≥ 1, B ≥ 4`). -/
theorem ticK1_ge_three (n B : ℕ) : 3 ≤ ticK1 n B ∧ ticK1 n B % 2 = 1 := by
  rw [ticK1_eq]; omega

/-- `ticScale n` is positive and even. -/
theorem ticScale_pos_even (n : ℕ) : 20 ≤ ticScale n ∧ ticScale n % 2 = 0 := by
  rw [ticScale_eq]; omega

/-- Scaling a 3-Partition instance satisfying `B < 4 * a_i ∧ 2 * a_i < B` by `ticScale n`
guarantees all three scaling assumptions (1)–(3) of `main.tex:1626-1630` plus evenness. -/
theorem ticScaled_assumptions {n B : ℕ} {a : Fin (3 * n) → ℕ}
    (hbnd : ∀ i, B < 4 * a i ∧ 2 * a i < B) :
    let M := ticScale n
    let B' := M * B
    let a' := fun i ↦ M * a i
    (∀ i, 3 * n + 1 ≤ B' ∧ ticLambda n + 3 * n + 5 ≤ a' i ∧
      B' + 4 * ticLambda n + 4 ≤ 4 * a' i ∧ 1 ≤ a' i ∧ B' < 4 * a' i ∧ 2 * a' i < B') ∧
    B' % 2 = 0 ∧ ∀ i, a' i % 2 = 0 := by
  intro M B' a'
  have hM : M = 4 * (ticLambda n + 3 * n + 5) := ticScale_eq n
  refine ⟨fun i ↦ ?_, ?_, fun i ↦ ?_⟩
  · have hbi := hbnd i
    have ha1 : 1 ≤ a i := by omega
    have hB3 : 3 ≤ B := by omega
    have h4a : B + 1 ≤ 4 * a i := by omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have : M * 3 ≤ M * B := Nat.mul_le_mul_left M hB3
      have hB' : B' = M * B := rfl; omega
    · have : M * 1 ≤ M * a i := Nat.mul_le_mul_left M ha1
      have ha' : a' i = M * a i := rfl; omega
    · have : M * (B + 1) ≤ M * (4 * a i) := Nat.mul_le_mul_left M h4a
      have h1 : M * (B + 1) = B' + M := by dsimp only [B']; ring
      have h2 : M * (4 * a i) = 4 * a' i := by dsimp only [a']; ring
      omega
    · have : M * 1 ≤ M * a i := Nat.mul_le_mul_left M ha1
      have ha' : a' i = M * a i := rfl; omega
    · have : 4 * a' i = M * (4 * a i) := by dsimp only [a']; ring
      rw [this]; exact Nat.mul_lt_mul_of_pos_left hbi.1 (by omega)
    · have : 2 * a' i = M * (2 * a i) := by dsimp only [a']; ring
      rw [this]; exact Nat.mul_lt_mul_of_pos_left hbi.2 (by omega)
  · have : B' = 2 * (2 * (ticLambda n + 3 * n + 5) * B) := by dsimp only [B']; rw [hM]; ring
    omega
  · have : a' i = 2 * (2 * (ticLambda n + 3 * n + 5) * a i) := by dsimp only [a']; rw [hM]; ring
    omega

/-! ### The reduction tree `ticTree` (`main.tex:1094-1104`) -/

/-- Vertex type of the Section 3 reduction tree `T` (`main.tex:1094-1104`). -/
inductive TiCV {n : ℕ} (a : Fin (3 * n) → ℕ) (B : ℕ) : Type
  | alpha (i : Fin (3 * n))
  | alphaLeaf (i : Fin (3 * n)) (r : Fin (a i - 1))
  | beta (j : Fin n)
  | betaLeaf (j : Fin n) (r : Fin (ticK2 n B))
  | betaStar (k : Fin (ticK1 n B))
  | betaStarLeaf (k : Fin (ticK1 n B)) (r : Fin (ticK2 n B + B - 3 * n - 1))
  deriving DecidableEq

/-- Explicit equivalence from `TiCV a B` to a finite sum/sigma/product carrier. -/
def ticvEquiv {n : ℕ} (a : Fin (3 * n) → ℕ) (B : ℕ) :
    TiCV a B ≃
      (Fin (3 * n) ⊕ ((i : Fin (3 * n)) × Fin (a i - 1))) ⊕
      (Fin n ⊕ (Fin n × Fin (ticK2 n B))) ⊕
      (Fin (ticK1 n B) ⊕ (Fin (ticK1 n B) × Fin (ticK2 n B + B - 3 * n - 1))) where
  toFun
    | .alpha i => Sum.inl (Sum.inl i)
    | .alphaLeaf i r => Sum.inl (Sum.inr ⟨i, r⟩)
    | .beta j => Sum.inr (Sum.inl (Sum.inl j))
    | .betaLeaf j r => Sum.inr (Sum.inl (Sum.inr (j, r)))
    | .betaStar k => Sum.inr (Sum.inr (Sum.inl k))
    | .betaStarLeaf k r => Sum.inr (Sum.inr (Sum.inr (k, r)))
  invFun
    | Sum.inl (Sum.inl i) => .alpha i
    | Sum.inl (Sum.inr ⟨i, r⟩) => .alphaLeaf i r
    | Sum.inr (Sum.inl (Sum.inl j)) => .beta j
    | Sum.inr (Sum.inl (Sum.inr (j, r))) => .betaLeaf j r
    | Sum.inr (Sum.inr (Sum.inl k)) => .betaStar k
    | Sum.inr (Sum.inr (Sum.inr (k, r))) => .betaStarLeaf k r
  left_inv := fun v ↦ by cases v <;> rfl
  right_inv := fun v ↦ by
    rcases v with (i | ⟨i, r⟩) | (j | ⟨j, r⟩) | (k | ⟨k, r⟩) <;> rfl

instance instFintypeTiCV {n : ℕ} (a : Fin (3 * n) → ℕ) (B : ℕ) : Fintype (TiCV a B) :=
  Fintype.ofEquiv _ (ticvEquiv a B).symm

/-- Exact vertex count of `TiCV a B`. -/
theorem card_TiCV {n : ℕ} {a : Fin (3 * n) → ℕ} {B : ℕ}
    (ha_pos : ∀ i, 1 ≤ a i) (hsum : ∑ i : Fin (3 * n), a i = n * B)
    (hB3 : 3 * n + 1 ≤ ticK2 n B + B) :
    Fintype.card (TiCV a B) = ticNumVerts n B := by
  rw [Fintype.card_congr (ticvEquiv a B)]
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
  have halpha : 3 * n + ∑ i : Fin (3 * n), (a i - 1) = ticK0 n B := by
    have h1 : (∑ i : Fin (3 * n), 1) + ∑ i : Fin (3 * n), (a i - 1) =
        ∑ i : Fin (3 * n), (1 + (a i - 1)) := (Finset.sum_add_distrib).symm
    have h2 : ∑ i : Fin (3 * n), (1 + (a i - 1)) = ∑ i : Fin (3 * n), a i :=
      Finset.sum_congr rfl fun i _ ↦ by have := ha_pos i; omega
    have h3 : (∑ _i : Fin (3 * n), (1 : ℕ)) = 3 * n := by simp
    rw [ticK0_eq, ← hsum, ← h2, ← h1, h3]
  rw [ticNumVerts_eq]
  have hstar : ticK1 n B + ticK1 n B * (ticK2 n B + B - 3 * n - 1) =
      ticK1 n B * (ticK2 n B + B - 3 * n) := by
    cases h : ticK2 n B + B - 3 * n with
    | zero => omega
    | succ d => simp only [Nat.add_sub_cancel]; ring
  have hbeta : n + n * ticK2 n B = n * (ticK2 n B + 1) := by ring
  omega

/-- Rooted parent function of `ticTree` rooted at `beta ⟨0, hn⟩`. -/
@[expose] def ticParent {n : ℕ} (hn : 1 ≤ n) {a : Fin (3 * n) → ℕ} {B : ℕ} :
    TiCV a B → Option (TiCV a B)
  | .beta j => if j.val = 0 then none else some (.beta ⟨0, hn⟩)
  | .alpha _ => some (.beta ⟨0, hn⟩)
  | .alphaLeaf i _ => some (.alpha i)
  | .betaLeaf j _ => some (.beta j)
  | .betaStar _ => some (.beta ⟨0, hn⟩)
  | .betaStarLeaf k _ => some (.betaStar k)

/-- Parent of `TiCV.beta j` in `ticTree`. -/
theorem ticParent_beta {n : ℕ} (hn : 1 ≤ n) {a : Fin (3 * n) → ℕ} {B : ℕ} (j : Fin n) :
    ticParent hn (.beta j : TiCV a B) = if j.val = 0 then none else some (.beta ⟨0, hn⟩) := rfl

/-- Parent of `TiCV.alpha i` in `ticTree`. -/
theorem ticParent_alpha {n : ℕ} (hn : 1 ≤ n) {a : Fin (3 * n) → ℕ} {B : ℕ} (i : Fin (3 * n)) :
    ticParent hn (.alpha i : TiCV a B) = some (.beta ⟨0, hn⟩) := rfl

/-- Parent of `TiCV.alphaLeaf i r` in `ticTree`. -/
theorem ticParent_alphaLeaf {n : ℕ} (hn : 1 ≤ n) {a : Fin (3 * n) → ℕ} {B : ℕ}
    (i : Fin (3 * n)) (r : Fin (a i - 1)) :
    ticParent hn (.alphaLeaf i r : TiCV a B) = some (.alpha i) := rfl

/-- Parent of `TiCV.betaLeaf j r` in `ticTree`. -/
theorem ticParent_betaLeaf {n : ℕ} (hn : 1 ≤ n) {a : Fin (3 * n) → ℕ} {B : ℕ}
    (j : Fin n) (r : Fin (ticK2 n B)) :
    ticParent hn (.betaLeaf j r : TiCV a B) = some (.beta j) := rfl

/-- Parent of `TiCV.betaStar k` in `ticTree`. -/
theorem ticParent_betaStar {n : ℕ} (hn : 1 ≤ n) {a : Fin (3 * n) → ℕ} {B : ℕ}
    (k : Fin (ticK1 n B)) :
    ticParent hn (.betaStar k : TiCV a B) = some (.beta ⟨0, hn⟩) := rfl

/-- Parent of `TiCV.betaStarLeaf k r` in `ticTree`. -/
theorem ticParent_betaStarLeaf {n : ℕ} (hn : 1 ≤ n) {a : Fin (3 * n) → ℕ} {B : ℕ}
    (k : Fin (ticK1 n B)) (r : Fin (ticK2 n B + B - 3 * n - 1)) :
    ticParent hn (.betaStarLeaf k r : TiCV a B) = some (.betaStar k) := rfl

/-- Depth in `ticTree` relative to root `beta ⟨0, hn⟩`: `0` at root, `1` at `α_i, β_j (j≠0), β*_k`,
`2` at leaves. -/
def ticDepth {n : ℕ} {a : Fin (3 * n) → ℕ} {B : ℕ} : TiCV a B → ℕ
  | .beta j => if j.val = 0 then 0 else 1
  | .alpha _ => 1
  | .alphaLeaf _ _ => 2
  | .betaLeaf j _ => if j.val = 0 then 1 else 2
  | .betaStar _ => 1
  | .betaStarLeaf _ _ => 2

/-- Every parent strictly decreases `ticDepth`. -/
theorem ticDepth_parent_lt {n : ℕ} {hn : 1 ≤ n} {a : Fin (3 * n) → ℕ} {B : ℕ}
    {u v : TiCV a B} (h : ticParent hn u = some v) :
    ticDepth v < ticDepth u := by
  cases u with
  | alpha i =>
    simp only [ticParent, Option.some.injEq] at h; subst h; simp [ticDepth]
  | alphaLeaf i r =>
    simp only [ticParent, Option.some.injEq] at h; subst h; simp [ticDepth]
  | beta j =>
    by_cases hj : j.val = 0
    · simp [ticParent, hj] at h
    · simp only [ticParent, hj, ↓reduceIte, Option.some.injEq] at h
      subst h; simp [ticDepth, hj]
  | betaLeaf j r =>
    simp only [ticParent, Option.some.injEq] at h; subst h
    simp only [ticDepth]; split_ifs <;> omega
  | betaStar k =>
    simp only [ticParent, Option.some.injEq] at h; subst h; simp [ticDepth]
  | betaStarLeaf k r =>
    simp only [ticParent, Option.some.injEq] at h; subst h; simp [ticDepth]

/-- `ticParent hn u = none` iff `u` is the root `beta ⟨0, hn⟩`. -/
theorem ticParent_eq_none_iff {n : ℕ} {hn : 1 ≤ n} {a : Fin (3 * n) → ℕ} {B : ℕ}
    {u : TiCV a B} : ticParent hn u = none ↔ u = .beta ⟨0, hn⟩ := by
  cases u with
  | beta j =>
    simp only [ticParent]
    by_cases hj : j.val = 0
    · simp only [hj, ↓reduceIte, true_iff, TiCV.beta.injEq]; exact Fin.ext hj
    · simp only [hj, ↓reduceIte, reduceCtorEq, false_iff, TiCV.beta.injEq]
      intro h; exact hj (congrArg Fin.val h)
  | alpha _ | alphaLeaf _ _ | betaLeaf _ _ | betaStar _ | betaStarLeaf _ _ =>
    simp [ticParent]

/-- The Section 3 reduction tree `T` (`main.tex:1094-1104`). -/
def ticTree {n : ℕ} (hn : 1 ≤ n) (a : Fin (3 * n) → ℕ) (B : ℕ) : SimpleGraph (TiCV a B) :=
  SimpleGraph.fromRel fun u v ↦ ticParent hn u = some v

/-- Adjacency characterization of `ticTree`. -/
theorem ticTree_adj {n : ℕ} {hn : 1 ≤ n} {a : Fin (3 * n) → ℕ} {B : ℕ} {u v : TiCV a B} :
    (ticTree hn a B).Adj u v ↔ ticParent hn u = some v ∨ ticParent hn v = some u := by
  unfold ticTree
  rw [SimpleGraph.fromRel_adj]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  intro heq; subst heq
  rcases h with h | h <;> have := ticDepth_parent_lt h <;> omega

/-- `ticTree` is connected (every vertex reaches root `beta ⟨0, hn⟩` in at most 2 hops). -/
theorem ticTree_connected {n : ℕ} (hn : 1 ≤ n) (a : Fin (3 * n) → ℕ) (B : ℕ) :
    (ticTree hn a B).Connected := by
  have : Nonempty (TiCV a B) := ⟨.beta ⟨0, hn⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  have hreach : ∀ w : TiCV a B, (ticTree hn a B).Reachable w (.beta ⟨0, hn⟩) := by
    intro w
    cases w with
    | beta j =>
      by_cases hj : j.val = 0
      · rw [show j = ⟨0, hn⟩ from Fin.ext hj]
      · exact SimpleGraph.Adj.reachable (ticTree_adj.mpr (Or.inl (by simp [ticParent, hj])))
    | alpha i =>
      exact SimpleGraph.Adj.reachable (ticTree_adj.mpr (Or.inl rfl))
    | alphaLeaf i r =>
      exact (SimpleGraph.Adj.reachable (ticTree_adj.mpr (Or.inl rfl))).trans
        (SimpleGraph.Adj.reachable (ticTree_adj.mpr (Or.inl rfl)))
    | betaLeaf j r =>
      have h1 : (ticTree hn a B).Reachable (.betaLeaf j r) (.beta j) :=
        SimpleGraph.Adj.reachable (ticTree_adj.mpr (Or.inl rfl))
      by_cases hj : j.val = 0
      · have hjeq : j = ⟨0, hn⟩ := Fin.ext hj
        subst hjeq; exact h1
      · exact h1.trans (SimpleGraph.Adj.reachable
          (ticTree_adj.mpr (Or.inl (by simp [ticParent, hj]))))
    | betaStar k =>
      exact SimpleGraph.Adj.reachable (ticTree_adj.mpr (Or.inl rfl))
    | betaStarLeaf k r =>
      exact (SimpleGraph.Adj.reachable (ticTree_adj.mpr (Or.inl rfl))).trans
        (SimpleGraph.Adj.reachable (ticTree_adj.mpr (Or.inl rfl)))
  exact (hreach u).trans (hreach v).symm

/-- Bijection between non-root vertices of `TiCV a B` and edges of `ticTree hn a B`: every edge
has a unique deeper endpoint whose `ticParent` is the other endpoint. -/
private theorem ticTree_sum_edgeFinset {n : ℕ} (hn : 1 ≤ n) (a : Fin (3 * n) → ℕ) (B : ℕ)
    [DecidableRel (ticTree hn a B).Adj]
    (f : TiCV a B → TiCV a B → ℕ) (hf : ∀ u v, f u v = f v u) :
    ∑ e ∈ (ticTree hn a B).edgeFinset, Sym2.lift ⟨f, hf⟩ e =
      ∑ v ∈ Finset.univ.erase (.beta ⟨0, hn⟩),
        match ticParent hn v with
        | some p => f v p
        | none => 0 := by
  symm
  refine Finset.sum_bij
    (fun (v : TiCV a B) (hv : v ∈ Finset.univ.erase (.beta ⟨0, hn⟩)) ↦
      match h : ticParent hn v with
      | some p => s(v, p)
      | none => False.elim ((Finset.mem_erase.mp hv).1 (ticParent_eq_none_iff.mp h)))
    ?_ ?_ ?_ ?_
  · intro v hv
    split
    · rename_i p hp
      rw [SimpleGraph.mem_edgeFinset]
      exact ticTree_adj.mpr (Or.inl hp)
    · rename_i hnone
      exact False.elim ((Finset.mem_erase.mp hv).1 (ticParent_eq_none_iff.mp hnone))
  · intro v₁ hv₁ v₂ hv₂ heq
    split at heq <;> split at heq
    · rename_i p₁ hp₁ p₂ hp₂
      have hd1 := ticDepth_parent_lt hp₁
      have hd2 := ticDepth_parent_lt hp₂
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · omega
    · rename_i hnone
      exact False.elim ((Finset.mem_erase.mp hv₂).1 (ticParent_eq_none_iff.mp hnone))
    · rename_i hnone _ _
      exact False.elim ((Finset.mem_erase.mp hv₁).1 (ticParent_eq_none_iff.mp hnone))
    · rename_i hnone _
      exact False.elim ((Finset.mem_erase.mp hv₁).1 (ticParent_eq_none_iff.mp hnone))
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, ticTree_adj] at he
      rcases he with hp | hp
      · have hne : u ≠ .beta ⟨0, hn⟩ := fun h ↦ by
          have := ticParent_eq_none_iff.mpr h; rw [hp] at this; cases this
        refine ⟨u, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, ?_⟩
        split
        · rename_i p hp'; rw [hp] at hp'; cases hp'; rfl
        · rename_i hnone; rw [hp] at hnone; cases hnone
      · have hne : v ≠ .beta ⟨0, hn⟩ := fun h ↦ by
          have := ticParent_eq_none_iff.mpr h; rw [hp] at this; cases this
        refine ⟨v, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, ?_⟩
        split
        · rename_i p hp'; rw [hp] at hp'; cases hp'; exact Sym2.eq_swap
        · rename_i hnone; rw [hp] at hnone; cases hnone
  · intro v hv
    split
    · rename_i p hp
      split
      · rename_i p' hp'; rw [hp] at hp'; cases hp'; rfl
      · rename_i hnone; rw [hp] at hnone; cases hnone
    · rename_i hnone
      exact False.elim ((Finset.mem_erase.mp hv).1 (ticParent_eq_none_iff.mp hnone))

/-- `ticTree hn a B` has exactly `Fintype.card (TiCV a B) - 1` edges. -/
theorem ticTree_card_edgeFinset {n : ℕ} (hn : 1 ≤ n) (a : Fin (3 * n) → ℕ) (B : ℕ)
    [DecidableRel (ticTree hn a B).Adj] :
    (ticTree hn a B).edgeFinset.card = Fintype.card (TiCV a B) - 1 := by
  have h1 := ticTree_sum_edgeFinset hn a B (fun _ _ ↦ 1) (fun _ _ ↦ rfl)
  have hlhs : (∑ e ∈ (ticTree hn a B).edgeFinset,
      Sym2.lift ⟨fun _ _ ↦ (1 : ℕ), fun _ _ ↦ rfl⟩ e) = (ticTree hn a B).edgeFinset.card := by
    calc (∑ e ∈ (ticTree hn a B).edgeFinset, Sym2.lift ⟨fun _ _ ↦ (1 : ℕ), fun _ _ ↦ rfl⟩ e)
        = ∑ _e ∈ (ticTree hn a B).edgeFinset, (1 : ℕ) :=
          Finset.sum_congr rfl fun e _ ↦ by induction e using Sym2.ind with | _ u v => rfl
      _ = (ticTree hn a B).edgeFinset.card := by simp
  have hrhs : (∑ v ∈ Finset.univ.erase (.beta ⟨0, hn⟩ : TiCV a B),
      match ticParent hn v with | some _ => (1 : ℕ) | none => 0) =
      (Finset.univ.erase (.beta ⟨0, hn⟩ : TiCV a B)).card := by
    calc _ = ∑ _v ∈ Finset.univ.erase (.beta ⟨0, hn⟩ : TiCV a B), (1 : ℕ) :=
          Finset.sum_congr rfl fun v hv ↦ by
            cases h : ticParent hn v with
            | some p => rfl
            | none => exact False.elim ((Finset.mem_erase.mp hv).1 (ticParent_eq_none_iff.mp h))
      _ = (Finset.univ.erase (.beta ⟨0, hn⟩ : TiCV a B)).card := by simp
  rw [← hlhs, h1, hrhs, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

/-- **Tree property of `ticTree`**: `ticTree hn a B` is a tree. -/
theorem ticTree_isTree {n : ℕ} (hn : 1 ≤ n) (a : Fin (3 * n) → ℕ) (B : ℕ) :
    (ticTree hn a B).IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨ticTree_connected hn a B, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have he : Fintype.card (ticTree hn a B).edgeSet = (ticTree hn a B).edgeFinset.card := by
    rw [SimpleGraph.edgeFinset, Set.toFinset_card]
  rw [he, ticTree_card_edgeFinset]
  have hpos : 1 ≤ Fintype.card (TiCV a B) := Fintype.card_pos_iff.mpr ⟨.beta ⟨0, hn⟩⟩
  omega

/-- Exact 6-family decomposition of `graphCost (ticTree hn a B) C` for any host graph `C`. -/
theorem graphCost_ticTree {n : ℕ} (hn : 1 ≤ n) (a : Fin (3 * n) → ℕ) (B : ℕ)
    (C : SimpleGraph (TiCV a B)) :
    graphCost (ticTree hn a B) C =
      (∑ i : Fin (3 * n), C.dist (.beta ⟨0, hn⟩) (.alpha i)) +
      (∑ i : Fin (3 * n), ∑ r : Fin (a i - 1), C.dist (.alpha i) (.alphaLeaf i r)) +
      (∑ j : Fin n, if j.val ≠ 0 then C.dist (.beta ⟨0, hn⟩) (.beta j) else 0) +
      (∑ k : Fin (ticK1 n B), C.dist (.beta ⟨0, hn⟩) (.betaStar k)) +
      (∑ j : Fin n, ∑ r : Fin (ticK2 n B), C.dist (.beta j) (.betaLeaf j r)) +
      (∑ k : Fin (ticK1 n B), ∑ r : Fin (ticK2 n B + B - 3 * n - 1),
        C.dist (.betaStar k) (.betaStarLeaf k r)) := by
  classical
  rw [graphCost_eq_sum_edgeFinset, ticTree_sum_edgeFinset hn a B C.dist (fun _ _ ↦ C.dist_comm)]
  let g : TiCV a B → ℕ := fun v ↦
    match ticParent hn v with
    | some p => C.dist v p
    | none => 0
  have hadd0 : ∑ v ∈ Finset.univ.erase (.beta ⟨0, hn⟩), g v = ∑ v : TiCV a B, g v := by
    have hg0 : g (.beta ⟨0, hn⟩) = 0 := by simp [g, ticParent]
    rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ (.beta ⟨0, hn⟩)), hg0, zero_add]
  change ∑ v ∈ Finset.univ.erase (.beta ⟨0, hn⟩), g v = _
  rw [hadd0, ← Equiv.sum_comp (ticvEquiv a B).symm]
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_prod_type]
  have h1 : (∑ i : Fin (3 * n), g ((ticvEquiv a B).symm (Sum.inl (Sum.inl i)))) =
      ∑ i : Fin (3 * n), C.dist (.beta ⟨0, hn⟩) (.alpha i) :=
    Finset.sum_congr rfl fun i _ ↦ by simp [g, ticvEquiv, ticParent, C.dist_comm]
  have h2 : (∑ i : Fin (3 * n), ∑ r : Fin (a i - 1),
        g ((ticvEquiv a B).symm (Sum.inl (Sum.inr ⟨i, r⟩)))) =
      ∑ i : Fin (3 * n), ∑ r : Fin (a i - 1), C.dist (.alpha i) (.alphaLeaf i r) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ by
      simp [g, ticvEquiv, ticParent, C.dist_comm]
  have h3 : (∑ j : Fin n, g ((ticvEquiv a B).symm (Sum.inr (Sum.inl (Sum.inl j))))) =
      ∑ j : Fin n, if j.val ≠ 0 then C.dist (.beta ⟨0, hn⟩) (.beta j) else 0 :=
    Finset.sum_congr rfl fun j _ ↦ by
      by_cases hj : j.val = 0 <;> simp [g, ticvEquiv, ticParent, hj, C.dist_comm]
  have h4 : (∑ j : Fin n, ∑ r : Fin (ticK2 n B),
        g ((ticvEquiv a B).symm (Sum.inr (Sum.inl (Sum.inr (j, r)))))) =
      ∑ j : Fin n, ∑ r : Fin (ticK2 n B), C.dist (.beta j) (.betaLeaf j r) :=
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ by
      simp [g, ticvEquiv, ticParent, C.dist_comm]
  have h5 : (∑ k : Fin (ticK1 n B), g ((ticvEquiv a B).symm (Sum.inr (Sum.inr (Sum.inl k))))) =
      ∑ k : Fin (ticK1 n B), C.dist (.beta ⟨0, hn⟩) (.betaStar k) :=
    Finset.sum_congr rfl fun k _ ↦ by simp [g, ticvEquiv, ticParent, C.dist_comm]
  have h6 : (∑ k : Fin (ticK1 n B), ∑ r : Fin (ticK2 n B + B - 3 * n - 1),
        g ((ticvEquiv a B).symm (Sum.inr (Sum.inr (Sum.inr (k, r)))))) =
      ∑ k : Fin (ticK1 n B), ∑ r : Fin (ticK2 n B + B - 3 * n - 1),
        C.dist (.betaStar k) (.betaStarLeaf k r) :=
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦ by
      simp [g, ticvEquiv, ticParent, C.dist_comm]
  rw [h1, h2, h3, h4, h5, h6]
  omega

/-! ### Exact vertex degrees in `ticTree` -/

/-- Exact degree of `alphaLeaf i r` in `ticTree`: `1`. -/
theorem ticTree_degree_alphaLeaf {n : ℕ} (hn : 1 ≤ n) (a : Fin (3 * n) → ℕ) (B : ℕ)
    [DecidableRel (ticTree hn a B).Adj] (i : Fin (3 * n)) (r : Fin (a i - 1)) :
    (ticTree hn a B).degree (.alphaLeaf i r) = 1 := by
  have hnb : (ticTree hn a B).neighborFinset (.alphaLeaf i r) = {.alpha i} := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, ticTree_adj]
    cases v <;> simp [ticParent, eq_comm]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_singleton]

/-- Exact degree of `betaLeaf j r` in `ticTree`: `1`. -/
theorem ticTree_degree_betaLeaf {n : ℕ} (hn : 1 ≤ n) (a : Fin (3 * n) → ℕ) (B : ℕ)
    [DecidableRel (ticTree hn a B).Adj] (j : Fin n) (r : Fin (ticK2 n B)) :
    (ticTree hn a B).degree (.betaLeaf j r) = 1 := by
  have hnb : (ticTree hn a B).neighborFinset (.betaLeaf j r) = {.beta j} := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, ticTree_adj]
    cases v <;> simp [ticParent, eq_comm]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_singleton]

/-- Exact degree of `betaStarLeaf k r` in `ticTree`: `1`. -/
theorem ticTree_degree_betaStarLeaf {n : ℕ} (hn : 1 ≤ n) (a : Fin (3 * n) → ℕ) (B : ℕ)
    [DecidableRel (ticTree hn a B).Adj] (k : Fin (ticK1 n B))
    (r : Fin (ticK2 n B + B - 3 * n - 1)) :
    (ticTree hn a B).degree (.betaStarLeaf k r) = 1 := by
  have hnb : (ticTree hn a B).neighborFinset (.betaStarLeaf k r) = {.betaStar k} := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, ticTree_adj]
    cases v <;> simp [ticParent, eq_comm]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_singleton]

/-- Exact degree of `alpha i` in `ticTree`: `a i` (when `1 ≤ a i`). -/
theorem ticTree_degree_alpha {n : ℕ} (hn : 1 ≤ n) (a : Fin (3 * n) → ℕ) (B : ℕ)
    [DecidableRel (ticTree hn a B).Adj] (i : Fin (3 * n)) (ha : 1 ≤ a i) :
    (ticTree hn a B).degree (.alpha i) = a i := by
  have hnb : (ticTree hn a B).neighborFinset (.alpha i) =
      insert (.beta ⟨0, hn⟩) ((Finset.univ : Finset (Fin (a i - 1))).image (.alphaLeaf i)) := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_image,
      Finset.mem_univ, true_and, ticTree_adj]
    cases v with
    | beta j =>
      by_cases hj : j.val = 0
      · simp [ticParent, hj, eq_comm]
      · simp [ticParent, hj, eq_comm]
    | alphaLeaf i' r =>
      simp only [ticParent, Option.some.injEq, reduceCtorEq, false_or, TiCV.alpha.injEq,
        TiCV.alphaLeaf.injEq]
      constructor
      · intro h; subst h; exact ⟨r, rfl, HEq.rfl⟩
      · rintro ⟨_, hi, _⟩; exact hi.symm
    | alpha _ | betaLeaf _ _ | betaStar _ | betaStarLeaf _ _ =>
      simp [ticParent]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (fun r₁ r₂ h ↦ by cases h; rfl),
    Finset.card_univ, Fintype.card_fin]
  omega

/-- Lower bound on the degree of any `beta j` in `ticTree`: at least `ticK2 n B`. -/
theorem ticTree_degree_beta_ge {n : ℕ} (hn : 1 ≤ n) (a : Fin (3 * n) → ℕ) (B : ℕ)
    [DecidableRel (ticTree hn a B).Adj] (j : Fin n) :
    ticK2 n B ≤ (ticTree hn a B).degree (.beta j) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : (Finset.univ : Finset (Fin (ticK2 n B))).image (.betaLeaf j) ⊆
      (ticTree hn a B).neighborFinset (.beta j) := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨r, _, rfl⟩
    rw [SimpleGraph.mem_neighborFinset, ticTree_adj]
    exact Or.inr rfl
  calc ticK2 n B
      = ((Finset.univ : Finset (Fin (ticK2 n B))).image (.betaLeaf j)).card := by
        rw [Finset.card_image_of_injective _ (fun r₁ r₂ h ↦ by cases h; rfl),
          Finset.card_univ, Fintype.card_fin]
    _ ≤ ((ticTree hn a B).neighborFinset (.beta j)).card := Finset.card_le_card hsub

/-- Lower bound on the degree of any `betaStar k` in `ticTree`: at least `ticK2 n B + B - 3 * n`. -/
theorem ticTree_degree_betaStar_ge {n : ℕ} (hn : 1 ≤ n) (a : Fin (3 * n) → ℕ) (B : ℕ)
    [DecidableRel (ticTree hn a B).Adj] (k : Fin (ticK1 n B))
    (hB3 : 3 * n + 1 ≤ ticK2 n B + B) :
    ticK2 n B + B - 3 * n ≤ (ticTree hn a B).degree (.betaStar k) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let S : Finset (TiCV a B) := insert (.beta ⟨0, hn⟩)
    ((Finset.univ : Finset (Fin (ticK2 n B + B - 3 * n - 1))).image (.betaStarLeaf k))
  have hsub : S ⊆ (ticTree hn a B).neighborFinset (.betaStar k) := by
    intro v hv
    simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hv
    rw [SimpleGraph.mem_neighborFinset, ticTree_adj]
    rcases hv with rfl | ⟨r, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hcard : S.card = ticK2 n B + B - 3 * n := by
    simp only [S]
    rw [Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (fun r₁ r₂ h ↦ by cases h; rfl),
      Finset.card_univ, Fintype.card_fin]
    omega
  rw [← hcard]
  exact Finset.card_le_card hsub

/-! ### Intended host caterpillar and Lemma `lm:Tree-into-Caterpillar_=>` -/

/-- Spine position in `Fin (n + ticK1 n B)` of `beta j` in the intended caterpillar
(`main.tex:1291-1298`): the `n` vertices `beta j` occupy `[half, half + n)` with `beta 0` at
`half + n / 2` where `half = ticK1 n B / 2`. -/
@[expose] def ticBetaPos {n : ℕ} (B : ℕ) (j : Fin n) : Fin (n + ticK1 n B) :=
  if j.val = 0 then
    ⟨ticK1 n B / 2 + n / 2, by have := j.isLt; have := ticK1_ge_three n B; omega⟩
  else if j.val ≤ n / 2 then
    ⟨ticK1 n B / 2 + (j.val - 1), by have := j.isLt; have := ticK1_ge_three n B; omega⟩
  else ⟨ticK1 n B / 2 + j.val, by have := j.isLt; have := ticK1_ge_three n B; omega⟩

/-- Natural-number value of `ticBetaPos B j`. -/
theorem ticBetaPos_val {n : ℕ} (B : ℕ) (j : Fin n) :
    (ticBetaPos B j).val =
      if j.val = 0 then ticK1 n B / 2 + n / 2
      else if j.val ≤ n / 2 then ticK1 n B / 2 + (j.val - 1)
      else ticK1 n B / 2 + j.val := by
  unfold ticBetaPos; split_ifs <;> rfl

/-- Spine position in `Fin (n + ticK1 n B)` of `betaStar k` in the intended caterpillar:
the first `half` occupy `[0, half)` and the remaining `half + 1` occupy `[half + n, n + κ₁)`. -/
@[expose] def ticBetaStarPos {n : ℕ} (B : ℕ) (k : Fin (ticK1 n B)) : Fin (n + ticK1 n B) :=
  if k.val < ticK1 n B / 2 then ⟨k.val, by have := k.isLt; omega⟩
  else ⟨k.val + n, by have := k.isLt; omega⟩

/-- Natural-number value of `ticBetaStarPos B k`. -/
theorem ticBetaStarPos_val {n : ℕ} (B : ℕ) (k : Fin (ticK1 n B)) :
    (ticBetaStarPos B k).val =
      if k.val < ticK1 n B / 2 then k.val else k.val + n := by
  unfold ticBetaStarPos; split_ifs <;> rfl

/-- Vertex at spine position `p : Fin (n + ticK1 n B)` in the intended caterpillar. -/
def ticSpineVert {n : ℕ} (hn : 1 ≤ n) (a : Fin (3 * n) → ℕ) (B : ℕ)
    (p : Fin (n + ticK1 n B)) : TiCV a B :=
  if h1 : p.val < ticK1 n B / 2 then .betaStar ⟨p.val, by have := ticK1_ge_three n B; omega⟩
  else if h2 : p.val < ticK1 n B / 2 + n then
    if h3 : p.val = ticK1 n B / 2 + n / 2 then .beta ⟨0, hn⟩
    else if h4 : p.val < ticK1 n B / 2 + n / 2 then
      .beta ⟨p.val - ticK1 n B / 2 + 1, by omega⟩
    else .beta ⟨p.val - ticK1 n B / 2, by omega⟩
  else .betaStar ⟨p.val - n, by have := p.isLt; omega⟩

private theorem ticSpineVert_ticBetaPos {n : ℕ} (hn : 1 ≤ n) (a : Fin (3 * n) → ℕ) (B : ℕ)
    (j : Fin n) : ticSpineVert hn a B (ticBetaPos B j) = .beta j := by
  unfold ticSpineVert ticBetaPos
  have hj := j.isLt
  have hk := ticK1_ge_three n B
  by_cases h0 : j.val = 0
  · simp only [h0, ↓reduceIte]
    have hlt1 : ¬(ticK1 n B / 2 + n / 2 < ticK1 n B / 2) := by omega
    have hlt2 : ticK1 n B / 2 + n / 2 < ticK1 n B / 2 + n := by omega
    simp only [hlt1, ↓reduceDIte, hlt2, TiCV.beta.injEq]
    apply Fin.ext; dsimp only; omega
  · by_cases hle : j.val ≤ n / 2
    · simp only [h0, ↓reduceIte, hle]
      have hlt1 : ¬(ticK1 n B / 2 + (j.val - 1) < ticK1 n B / 2) := by omega
      have hlt2 : ticK1 n B / 2 + (j.val - 1) < ticK1 n B / 2 + n := by omega
      have hne : ticK1 n B / 2 + (j.val - 1) ≠ ticK1 n B / 2 + n / 2 := by omega
      have hlt3 : ticK1 n B / 2 + (j.val - 1) < ticK1 n B / 2 + n / 2 := by omega
      simp only [hlt1, ↓reduceDIte, hlt2, hne, hlt3, TiCV.beta.injEq]
      apply Fin.ext; dsimp only; omega
    · simp only [h0, ↓reduceIte, hle]
      have hlt1 : ¬(ticK1 n B / 2 + j.val < ticK1 n B / 2) := by omega
      have hlt2 : ticK1 n B / 2 + j.val < ticK1 n B / 2 + n := by omega
      have hne : ticK1 n B / 2 + j.val ≠ ticK1 n B / 2 + n / 2 := by omega
      have hlt3 : ¬(ticK1 n B / 2 + j.val < ticK1 n B / 2 + n / 2) := by omega
      simp only [hlt1, ↓reduceDIte, hlt2, hne, hlt3, TiCV.beta.injEq]
      apply Fin.ext; dsimp only; omega

private theorem ticSpineVert_ticBetaStarPos {n : ℕ} (hn : 1 ≤ n) (a : Fin (3 * n) → ℕ) (B : ℕ)
    (k : Fin (ticK1 n B)) : ticSpineVert hn a B (ticBetaStarPos B k) = .betaStar k := by
  unfold ticSpineVert ticBetaStarPos
  have hk := k.isLt
  by_cases h1 : k.val < ticK1 n B / 2
  · simp only [h1, ↓reduceIte, ↓reduceDIte]
  · simp only [h1, ↓reduceIte]
    have h1' : ¬(k.val + n < ticK1 n B / 2) := by omega
    have h2' : ¬(k.val + n < ticK1 n B / 2 + n) := by omega
    simp only [h1', ↓reduceDIte, h2', TiCV.betaStar.injEq]
    apply Fin.ext; dsimp only; omega

/-- `ticSpineVert` is injective on `Fin (n + ticK1 n B)`. -/
theorem ticSpineVert_inj {n : ℕ} (hn : 1 ≤ n) (a : Fin (3 * n) → ℕ) (B : ℕ) :
    Function.Injective (ticSpineVert hn a B) := by
  intro p q hpq
  have hp := p.isLt; have hq := q.isLt
  unfold ticSpineVert at hpq
  split_ifs at hpq <;>
    first
    | (apply Fin.ext; omega)
    | (apply Fin.ext; have hv := congrArg Fin.val (TiCV.beta.inj hpq); dsimp only at hv; omega)
    | (apply Fin.ext; have hv := congrArg Fin.val (TiCV.betaStar.inj hpq); dsimp only at hv; omega)

/-- Intended caterpillar layout `C` constructed from a 3-partition `f : Fin (3 * n) → Fin n`
(`main.tex:1287-1305`). -/
@[expose] def ticIntendedLayout {n : ℕ} (hn : 1 ≤ n) (a : Fin (3 * n) → ℕ) (B : ℕ)
    (f : Fin (3 * n) → Fin n) : CaterpillarLayout (TiCV a B) where
  spine := (List.finRange (n + ticK1 n B)).map (ticSpineVert hn a B)
  segIdx
    | .alpha i => ⟨(ticBetaPos B (f i)).val, by simp⟩
    | .alphaLeaf i _ => ⟨(ticBetaPos B (f i)).val, by simp⟩
    | .beta j => ⟨(ticBetaPos B j).val, by simp⟩
    | .betaLeaf j _ => ⟨(ticBetaPos B j).val, by simp⟩
    | .betaStar k => ⟨(ticBetaStarPos B k).val, by simp⟩
    | .betaStarLeaf k _ => ⟨(ticBetaStarPos B k).val, by simp⟩
  spine_ne_nil := by
    have := ticK1_ge_three n B
    intro h
    have hlen := congrArg List.length h
    simp only [List.length_map, List.length_finRange, List.length_nil] at hlen
    omega
  spine_nodup := (List.nodup_finRange _).map (ticSpineVert_inj hn a B)
  segIdx_spine := by
    intro i
    apply Fin.ext
    have hi : i.val < n + ticK1 n B := by simpa using i.isLt
    have hget : ((List.finRange (n + ticK1 n B)).map (ticSpineVert hn a B)).get i =
        ticSpineVert hn a B ⟨i.val, hi⟩ := by simp
    rw [hget]
    unfold ticSpineVert
    split_ifs with h1 h2 h3 h4
    · dsimp only at h1 ⊢; simp [ticBetaStarPos, h1]
    · dsimp only at h3 ⊢; simp only [ticBetaPos, ↓reduceIte]; exact h3.symm
    · dsimp only at h1 h2 h3 h4 ⊢
      simp only [ticBetaPos]
      have hne : i.val - ticK1 n B / 2 + 1 ≠ 0 := by omega
      have hle : i.val - ticK1 n B / 2 + 1 ≤ n / 2 := by omega
      simp only [hne, ↓reduceIte, hle]; omega
    · dsimp only at h1 h2 h3 h4 ⊢
      simp only [ticBetaPos]
      have hne : i.val - ticK1 n B / 2 ≠ 0 := by omega
      have hle : ¬(i.val - ticK1 n B / 2 ≤ n / 2) := by omega
      simp only [hne, ↓reduceIte, hle]; omega
    · dsimp only at h1 h2 ⊢
      simp only [ticBetaStarPos]
      have hnot : ¬(i.val - n < ticK1 n B / 2) := by omega
      simp only [hnot, ↓reduceIte]; omega

/-- Spine length of `ticIntendedLayout`. -/
theorem ticIntendedLayout_spine_length {n : ℕ} (hn : 1 ≤ n) (a : Fin (3 * n) → ℕ) (B : ℕ)
    (f : Fin (3 * n) → Fin n) :
    (ticIntendedLayout hn a B f).spine.length = n + ticK1 n B := by
  simp [ticIntendedLayout]

/-- `beta j` is a spine vertex of `ticIntendedLayout`. -/
private theorem ticIntendedLayout_isSpine_beta {n : ℕ} (hn : 1 ≤ n) (a : Fin (3 * n) → ℕ)
    (B : ℕ) (f : Fin (3 * n) → Fin n) (j : Fin n) :
    (ticIntendedLayout hn a B f).IsSpine (.beta j) := by
  rw [CaterpillarLayout.isSpine_iff, CaterpillarLayout.spineVert_eq_get]
  dsimp only [ticIntendedLayout]
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_finRange]
  exact ticSpineVert_ticBetaPos hn a B j

/-- `betaStar k` is a spine vertex of `ticIntendedLayout`. -/
private theorem ticIntendedLayout_isSpine_betaStar {n : ℕ} (hn : 1 ≤ n) (a : Fin (3 * n) → ℕ)
    (B : ℕ) (f : Fin (3 * n) → Fin n) (k : Fin (ticK1 n B)) :
    (ticIntendedLayout hn a B f).IsSpine (.betaStar k) := by
  rw [CaterpillarLayout.isSpine_iff, CaterpillarLayout.spineVert_eq_get]
  dsimp only [ticIntendedLayout]
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_finRange]
  exact ticSpineVert_ticBetaStarPos hn a B k

/-- Every `alpha i`, `alphaLeaf i r`, `betaLeaf j r`, and `betaStarLeaf k r` is a leg of
`ticIntendedLayout`. -/
private theorem ticIntendedLayout_isLeg_others {n : ℕ} (hn : 1 ≤ n) (a : Fin (3 * n) → ℕ)
    (B : ℕ) (f : Fin (3 * n) → Fin n) :
    (∀ i, (ticIntendedLayout hn a B f).IsLeg (.alpha i)) ∧
    (∀ i r, (ticIntendedLayout hn a B f).IsLeg (.alphaLeaf i r)) ∧
    (∀ j r, (ticIntendedLayout hn a B f).IsLeg (.betaLeaf j r)) ∧
    (∀ k r, (ticIntendedLayout hn a B f).IsLeg (.betaStarLeaf k r)) := by
  have hnot : ∀ v : TiCV a B, (∀ p : Fin (n + ticK1 n B), ticSpineVert hn a B p ≠ v) →
      (ticIntendedLayout hn a B f).IsLeg v := by
    intro v hv
    rw [CaterpillarLayout.isLeg_iff_not_isSpine, CaterpillarLayout.isSpine_iff]
    intro hsp
    have hmem : v ∈ (ticIntendedLayout hn a B f).spine := by
      rw [← hsp]; exact List.get_mem _ _
    rcases List.mem_map.mp hmem with ⟨p, _, hp⟩
    exact hv p hp
  have hsp_ne : ∀ p : Fin (n + ticK1 n B),
      (∀ i, ticSpineVert hn a B p ≠ .alpha i) ∧
      (∀ i r, ticSpineVert hn a B p ≠ .alphaLeaf i r) ∧
      (∀ j r, ticSpineVert hn a B p ≠ .betaLeaf j r) ∧
      (∀ k r, ticSpineVert hn a B p ≠ .betaStarLeaf k r) := by
    intro p; unfold ticSpineVert; split_ifs <;> simp
  exact ⟨fun i ↦ hnot _ fun p ↦ (hsp_ne p).1 i,
    fun i r ↦ hnot _ fun p ↦ (hsp_ne p).2.1 i r,
    fun j r ↦ hnot _ fun p ↦ (hsp_ne p).2.2.1 j r,
    fun k r ↦ hnot _ fun p ↦ (hsp_ne p).2.2.2 k r⟩

/-- Exact leg count of each `beta j` and `betaStar k` segment in `ticIntendedLayout`. -/
theorem ticIntendedLayout_legs_card {n : ℕ} (hn : 1 ≤ n) {a : Fin (3 * n) → ℕ} {B : ℕ}
    {f : Fin (3 * n) → Fin n} (ha_pos : ∀ i, 1 ≤ a i)
    (hf_sum : ∀ j : Fin n, (∑ i ∈ Finset.univ.filter fun i ↦ f i = j, a i) = B) :
    (∀ j : Fin n,
      ((ticIntendedLayout hn a B f).legs ⟨(ticBetaPos B j).val, by simp [ticIntendedLayout]⟩).card =
        ticDelta n B) ∧
    (∀ k : Fin (ticK1 n B),
      ((ticIntendedLayout hn a B f).legs ⟨(ticBetaStarPos B k).val,
        by simp [ticIntendedLayout]⟩).card = ticK2 n B + B - 3 * n - 1) := by
  classical
  let L := ticIntendedLayout hn a B f
  have hbeta_inj : Function.Injective (ticBetaPos (n := n) B) := fun j₁ j₂ h ↦ by
    have := congrArg (ticSpineVert hn a B) h
    rw [ticSpineVert_ticBetaPos, ticSpineVert_ticBetaPos] at this
    exact TiCV.beta.inj this
  have hstar_inj : Function.Injective (ticBetaStarPos (n := n) B) := fun k₁ k₂ h ↦ by
    have := congrArg (ticSpineVert hn a B) h
    rw [ticSpineVert_ticBetaStarPos, ticSpineVert_ticBetaStarPos] at this
    exact TiCV.betaStar.inj this
  have hdisj_pos : ∀ j k, ticBetaPos (n := n) B j ≠ ticBetaStarPos (n := n) B k := fun j k h ↦ by
    have := congrArg (ticSpineVert hn a B) h
    rw [ticSpineVert_ticBetaPos, ticSpineVert_ticBetaStarPos] at this
    cases this
  constructor
  · intro j
    let p : Fin L.spine.length := ⟨(ticBetaPos B j).val, by simp [L, ticIntendedLayout]⟩
    have hsp_p : L.spineVert p = .beta j := by
      rw [CaterpillarLayout.spineVert_eq_get]
      dsimp only [L, p, ticIntendedLayout]
      simp only [List.get_eq_getElem, List.getElem_map, List.getElem_finRange]
      exact ticSpineVert_ticBetaPos hn a B j
    let S_bl : Finset (TiCV a B) := (Finset.univ : Finset (Fin (ticK2 n B))).image (.betaLeaf j)
    let S_a : Finset (TiCV a B) :=
      (Finset.univ.filter fun i : Fin (3 * n) ↦ f i = j).image TiCV.alpha
    let S_al : Finset (TiCV a B) :=
      (Finset.univ.filter fun i : Fin (3 * n) ↦ f i = j).biUnion fun i ↦
        (Finset.univ : Finset (Fin (a i - 1))).image (.alphaLeaf i)
    have hset : L.legs p = S_bl ∪ (S_a ∪ S_al) := by
      ext v
      rw [CaterpillarLayout.mem_legs, hsp_p]
      simp only [Finset.mem_union, S_bl, S_a, S_al, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_filter, Finset.mem_biUnion]
      cases v with
      | alpha i =>
        constructor
        · rintro ⟨h1, _⟩
          have hfi : f i = j :=
            hbeta_inj (Fin.ext (by simpa [L, ticIntendedLayout, p] using congrArg Fin.val h1))
          exact Or.inr (Or.inl ⟨i, hfi, rfl⟩)
        · rintro (⟨_, h⟩ | ⟨i', hfi', h⟩ | ⟨_, _, _, h⟩)
          · cases h
          · cases h; exact ⟨Fin.ext (by simp [L, ticIntendedLayout, p, hfi']), by simp⟩
          · cases h
      | alphaLeaf i r =>
        constructor
        · rintro ⟨h1, _⟩
          have hfi : f i = j :=
            hbeta_inj (Fin.ext (by simpa [L, ticIntendedLayout, p] using congrArg Fin.val h1))
          exact Or.inr (Or.inr ⟨i, hfi, r, rfl⟩)
        · rintro (⟨_, h⟩ | ⟨_, _, h⟩ | ⟨i', hfi', r', h⟩)
          · cases h
          · cases h
          · cases h; exact ⟨Fin.ext (by simp [L, ticIntendedLayout, p, hfi']), by simp⟩
      | beta j' =>
        constructor
        · rintro ⟨h1, h2⟩
          have hj' : j' = j :=
            hbeta_inj (Fin.ext (by simpa [L, ticIntendedLayout, p] using congrArg Fin.val h1))
          exact absurd (congrArg TiCV.beta hj') h2
        · rintro (⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩) <;> cases h
      | betaLeaf j' r =>
        constructor
        · rintro ⟨h1, _⟩
          have hj' : j' = j :=
            hbeta_inj (Fin.ext (by simpa [L, ticIntendedLayout, p] using congrArg Fin.val h1))
          subst hj'; exact Or.inl ⟨r, rfl⟩
        · rintro (⟨r', h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩)
          · cases h; exact ⟨Fin.ext (by simp [L, ticIntendedLayout, p]), by simp⟩
          · cases h
          · cases h
      | betaStar k =>
        constructor
        · rintro ⟨h1, _⟩
          exact absurd
            (Fin.ext (by simpa [L, ticIntendedLayout, p] using congrArg Fin.val h1)).symm
            (hdisj_pos j k)
        · rintro (⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩) <;> cases h
      | betaStarLeaf k r =>
        constructor
        · rintro ⟨h1, _⟩
          exact absurd
            (Fin.ext (by simpa [L, ticIntendedLayout, p] using congrArg Fin.val h1)).symm
            (hdisj_pos j k)
        · rintro (⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩) <;> cases h
    have hd1 : Disjoint S_bl (S_a ∪ S_al) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      rcases Finset.mem_image.mp h1 with ⟨r, _, rfl⟩
      simp only [Finset.mem_union, S_a, S_al, Finset.mem_image, Finset.mem_biUnion] at h2
      rcases h2 with ⟨_, _, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h
    have hd2 : Disjoint S_a S_al := by
      rw [Finset.disjoint_left]; intro v h1 h2
      rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
      simp only [S_al, Finset.mem_biUnion, Finset.mem_image] at h2
      rcases h2 with ⟨_, _, _, _, h⟩; cases h
    have hc_bl : S_bl.card = ticK2 n B := by
      rw [Finset.card_image_of_injective _ (fun r₁ r₂ h ↦ by cases h; rfl),
        Finset.card_univ, Fintype.card_fin]
    have hc_a : S_a.card = (Finset.univ.filter fun i : Fin (3 * n) ↦ f i = j).card :=
      Finset.card_image_of_injective _ (fun i₁ i₂ h ↦ by cases h; rfl)
    have hc_al : S_al.card =
        ∑ i ∈ Finset.univ.filter fun i : Fin (3 * n) ↦ f i = j, (a i - 1) := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.card_image_of_injective _ (fun r₁ r₂ h ↦ by cases h; rfl),
          Finset.card_univ, Fintype.card_fin]
      · intro i₁ _ i₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro v h1 h2
        rcases Finset.mem_image.mp h1 with ⟨r₁, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨r₂, _, h⟩
        cases h; exact hne rfl
    have hc_sum : S_a.card + S_al.card = B := by
      rw [hc_a, hc_al, ← hf_sum j]
      have h1 : (Finset.univ.filter fun i : Fin (3 * n) ↦ f i = j).card =
          ∑ _i ∈ Finset.univ.filter fun i : Fin (3 * n) ↦ f i = j, (1 : ℕ) := by simp
      rw [h1, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by have := ha_pos i; omega
    rw [hset, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
      hc_bl, hc_sum, ticDelta_eq]
  · intro k
    let p : Fin L.spine.length := ⟨(ticBetaStarPos B k).val, by simp [L, ticIntendedLayout]⟩
    have hsp_p : L.spineVert p = .betaStar k := by
      rw [CaterpillarLayout.spineVert_eq_get]
      dsimp only [L, p, ticIntendedLayout]
      simp only [List.get_eq_getElem, List.getElem_map, List.getElem_finRange]
      exact ticSpineVert_ticBetaStarPos hn a B k
    have hset : L.legs p =
        (Finset.univ : Finset (Fin (ticK2 n B + B - 3 * n - 1))).image (.betaStarLeaf k) := by
      ext v
      rw [CaterpillarLayout.mem_legs, hsp_p]
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      cases v with
      | betaStarLeaf k' r =>
        constructor
        · rintro ⟨h1, _⟩
          have hk' : k' = k :=
            hstar_inj (Fin.ext (by simpa [L, ticIntendedLayout, p] using congrArg Fin.val h1))
          subst hk'; exact ⟨r, rfl⟩
        · rintro ⟨r', h⟩; cases h; exact ⟨Fin.ext (by simp [L, ticIntendedLayout, p]), by simp⟩
      | betaStar k' =>
        constructor
        · rintro ⟨h1, h2⟩
          have hk' : k' = k :=
            hstar_inj (Fin.ext (by simpa [L, ticIntendedLayout, p] using congrArg Fin.val h1))
          exact absurd (congrArg TiCV.betaStar hk') h2
        · rintro ⟨_, h⟩; cases h
      | alpha i =>
        constructor
        · rintro ⟨h1, _⟩
          exact absurd
            (Fin.ext (by simpa [L, ticIntendedLayout, p] using congrArg Fin.val h1))
            (hdisj_pos (f i) k)
        · rintro ⟨_, h⟩; cases h
      | alphaLeaf i r =>
        constructor
        · rintro ⟨h1, _⟩
          exact absurd
            (Fin.ext (by simpa [L, ticIntendedLayout, p] using congrArg Fin.val h1))
            (hdisj_pos (f i) k)
        · rintro ⟨_, h⟩; cases h
      | beta j =>
        constructor
        · rintro ⟨h1, _⟩
          exact absurd
            (Fin.ext (by simpa [L, ticIntendedLayout, p] using congrArg Fin.val h1))
            (hdisj_pos j k)
        · rintro ⟨_, h⟩; cases h
      | betaLeaf j r =>
        constructor
        · rintro ⟨h1, _⟩
          exact absurd
            (Fin.ext (by simpa [L, ticIntendedLayout, p] using congrArg Fin.val h1))
            (hdisj_pos j k)
        · rintro ⟨_, h⟩; cases h
    rw [hset, Finset.card_image_of_injective _ (fun r₁ r₂ h ↦ by cases h; rfl),
      Finset.card_univ, Fintype.card_fin]

/-- Exact sum of spine distances from a centered position `c` across `[0, m)`:
equals `(m - 1) + sigma m` when `c = m / 2` (any `m ≥ 1`) or `c = m / 2 - 1` (even `m ≥ 2`). -/
private theorem starPathCost_center {m c : ℕ} (hm : 1 ≤ m)
    (hc : c = m / 2 ∨ (Even m ∧ c = m / 2 - 1)) :
    (∑ p : Fin m, Int.natAbs ((c : ℤ) - (p.val : ℤ))) = (m - 1) + sigma m := by
  have hlt : c < m := by rcases hc with rfl | ⟨_, rfl⟩ <;> omega
  have h2 : 2 * (∑ p : Fin m, Int.natAbs ((c : ℤ) - (p.val : ℤ))) =
      c * (c + 1) + (m - 1 - c) * (m - c) := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ Int.natAbs ((c : ℤ) - (k : ℤ)))]
    have hsplit : Finset.range m = Finset.range (c + 1) ∪ Finset.Ico (c + 1) m := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (c + 1)) (Finset.Ico (c + 1) m) := by
      rw [Finset.disjoint_left]; intro k h1 h2
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj, mul_add]
    have hL : 2 * (∑ k ∈ Finset.range (c + 1), Int.natAbs ((c : ℤ) - (k : ℤ))) = c * (c + 1) := by
      have hrew : (∑ k ∈ Finset.range (c + 1), Int.natAbs ((c : ℤ) - (k : ℤ))) =
          ∑ d ∈ Finset.range (c + 1), d := by
        refine Finset.sum_bij (fun k _ ↦ c - k) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
        · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
        · intro d hd; rw [Finset.mem_range] at hd
          exact ⟨c - d, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k hk; rw [Finset.mem_range] at hk; omega
      rw [hrew, Finset.sum_range_id (c + 1)]
      simp only [Nat.add_sub_cancel]
      have hdiv : 2 ∣ (c + 1) * c := by
        rcases Nat.even_or_odd c with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact ⟨(t + t + 1) * t, by ring⟩
        · exact ⟨(t + 1) * (2 * t + 1), by ring⟩
      obtain ⟨q, hq⟩ := hdiv
      rw [hq, Nat.mul_div_cancel_left _ (by omega)]; linarith
    have hR : 2 * (∑ k ∈ Finset.Ico (c + 1) m, Int.natAbs ((c : ℤ) - (k : ℤ))) =
        (m - 1 - c) * (m - c) := by
      have hrew : (∑ k ∈ Finset.Ico (c + 1) m, Int.natAbs ((c : ℤ) - (k : ℤ))) =
          ∑ d ∈ Finset.Ico 1 (m - c), d := by
        refine Finset.sum_bij (fun k _ ↦ k - c) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
        · intro a ha b hb hab; rw [Finset.mem_Ico] at ha hb; omega
        · intro d hd; rw [Finset.mem_Ico] at hd
          exact ⟨c + d, Finset.mem_Ico.mpr (by omega), by omega⟩
        · intro k hk; rw [Finset.mem_Ico] at hk; omega
      have h0 : ∑ d ∈ Finset.Ico 1 (m - c), d = ∑ d ∈ Finset.range (m - c), d := by
        have hset : Finset.range (m - c) = insert 0 (Finset.Ico 1 (m - c)) := by
          ext d; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hset, Finset.sum_insert (by simp), zero_add]
      rw [hrew, h0, Finset.sum_range_id (m - c)]
      have hdiv : 2 ∣ (m - c) * (m - c - 1) := by
        rcases Nat.even_or_odd (m - c) with ⟨t, ht⟩ | ⟨t, ht⟩
        · exact ⟨t * (m - c - 1), by rw [ht]; ring⟩
        · exact ⟨(m - c) * t, by
            have hsub' : m - c - 1 = 2 * t := by omega
            rw [hsub']; ring⟩
      obtain ⟨q, hq⟩ := hdiv
      have hsub : m - 1 - c = m - c - 1 := by omega
      rw [hq, Nat.mul_div_cancel_left _ (by omega), hsub]; linarith
    rw [hL, hR]
  rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
  · have hsig : sigma m = (t - 1) * (t - 1) := by rw [ht, ← two_mul, sigma_even]
    have h2eq : c * (c + 1) + (m - 1 - c) * (m - c) = 2 * ((m - 1) + sigma m) := by
      rw [hsig]
      rcases hc with rfl | ⟨_, rfl⟩
      · have hc' : m / 2 = t := by omega
        rw [hc']
        cases t with
        | zero => omega
        | succ k =>
          have h1 : m - 1 - (k + 1) = k := by omega
          have h2' : m - (k + 1) = k + 1 := by omega
          have h3 : m - 1 = 2 * k + 1 := by omega
          simp only [Nat.add_sub_cancel]; rw [h1, h2', h3]; ring
      · have hc' : m / 2 - 1 = t - 1 := by omega
        rw [hc']
        cases t with
        | zero => omega
        | succ k =>
          have h1 : m - 1 - k = k + 1 := by omega
          have h2' : m - k = k + 2 := by omega
          have h3 : m - 1 = 2 * k + 1 := by omega
          simp only [Nat.add_sub_cancel]; rw [h1, h2', h3]; ring
    omega
  · have hsig : sigma m = t * (t - 1) := by rw [ht, sigma_odd]
    have hc' : c = t := by
      rcases hc with rfl | ⟨hev, _⟩
      · omega
      · exact absurd hev (Nat.not_even_iff_odd.mpr ⟨t, ht⟩)
    have h2eq : c * (c + 1) + (m - 1 - c) * (m - c) = 2 * ((m - 1) + sigma m) := by
      rw [hsig, hc']
      cases t with
      | zero =>
        have : m = 1 := by omega
        subst this; simp
      | succ k =>
        have h1 : m - 1 - (k + 1) = k + 1 := by omega
        have h2' : m - (k + 1) = k + 2 := by omega
        have h3 : m - 1 = 2 * k + 2 := by omega
        simp only [Nat.add_sub_cancel]; rw [h1, h2', h3]; ring
    omega

/-- **Lemma `lm:Tree-into-Caterpillar_=>`** (`main.tex:1280-1560`): given a 3-partition
`f : Fin (3 * n) → Fin n`, the intended layout `ticIntendedLayout hn a B f` yields a
`ticDelta n B`-legged (and `(ticDelta n B + 2)`-degree) caterpillar with exact embedding cost
`ticTargetW n B`. -/
theorem tic_forward_core {n : ℕ} (hn : 1 ≤ n) {a : Fin (3 * n) → ℕ} {B : ℕ}
    (ha_pos : ∀ i, 1 ≤ a i) (hB3 : 3 * n + 2 ≤ ticK2 n B + B)
    (f : Fin (3 * n) → Fin n)
    (hf_card : ∀ j : Fin n, (Finset.univ.filter fun i : Fin (3 * n) ↦ f i = j).card = 3)
    (hf_sum : ∀ j : Fin n, (∑ i ∈ Finset.univ.filter fun i ↦ f i = j, a i) = B) :
    let L := ticIntendedLayout hn a B f
    L.HasMaxLegs (ticDelta n B) ∧
    IsLeggedCaterpillar (ticDelta n B) L.toSimpleGraph ∧
    IsDegreeCaterpillar (ticDelta n B + 2) L.toSimpleGraph ∧
    graphCost (ticTree hn a B) L.toSimpleGraph = ticTargetW n B := by
  classical
  intro L
  have hlegs_card := ticIntendedLayout_legs_card hn ha_pos hf_sum
  have hsp_surj : ∀ p : Fin L.spine.length,
      (∃ j : Fin n, p = ⟨(ticBetaPos B j).val, by simp [L, ticIntendedLayout]⟩) ∨
      (∃ k : Fin (ticK1 n B), p = ⟨(ticBetaStarPos B k).val, by simp [L, ticIntendedLayout]⟩) := by
    intro p
    have hp : p.val < n + ticK1 n B := by simpa [L, ticIntendedLayout] using p.isLt
    let p' : Fin (n + ticK1 n B) := ⟨p.val, hp⟩
    cases hv : ticSpineVert hn a B p' with
    | beta j =>
      left; refine ⟨j, Fin.ext ?_⟩
      have h1 : ticSpineVert hn a B (ticBetaPos B j) = ticSpineVert hn a B p' := by
        rw [hv, ticSpineVert_ticBetaPos]
      exact (congrArg Fin.val (ticSpineVert_inj hn a B h1)).symm
    | betaStar k =>
      right; refine ⟨k, Fin.ext ?_⟩
      have h1 : ticSpineVert hn a B (ticBetaStarPos B k) = ticSpineVert hn a B p' := by
        rw [hv, ticSpineVert_ticBetaStarPos]
      exact (congrArg Fin.val (ticSpineVert_inj hn a B h1)).symm
    | alpha _ | alphaLeaf _ _ | betaLeaf _ _ | betaStarLeaf _ _ =>
      unfold ticSpineVert at hv; split_ifs at hv
  have hmaxLegs : L.HasMaxLegs (ticDelta n B) := by
    rw [CaterpillarLayout.hasMaxLegs_iff]
    intro p
    rcases hsp_surj p with ⟨j, rfl⟩ | ⟨k, rfl⟩
    · rw [hlegs_card.1 j]
    · rw [hlegs_card.2 k, ticDelta_eq]; omega
  have hmaxDeg : L.HasMaxDegree (ticDelta n B + 2) := by
    rw [CaterpillarLayout.hasMaxDegree_iff]
    intro p
    have hlp := (CaterpillarLayout.hasMaxLegs_iff L _).mp hmaxLegs p
    have h1 : (if 0 < p.val then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have h2 : (if p.val + 1 < L.spine.length then 1 else 0) ≤ 1 := by split_ifs <;> omega
    omega
  have hleg_pos : ∀ p : Fin L.spine.length, 0 < (L.legs p).card := by
    intro p
    rcases hsp_surj p with ⟨j, rfl⟩ | ⟨k, rfl⟩
    · rw [hlegs_card.1 j, ticDelta_eq]; omega
    · rw [hlegs_card.2 k]; omega
  have hlegCat : IsLeggedCaterpillar (ticDelta n B) L.toSimpleGraph :=
    L.toSimpleGraph_isLeggedCaterpillar_of_hasMaxLegs hmaxLegs
      (Or.inr ⟨hleg_pos _, hleg_pos _⟩)
  have hdegCat : IsDegreeCaterpillar (ticDelta n B + 2) L.toSimpleGraph :=
    L.toSimpleGraph_isDegreeCaterpillar hmaxDeg (Or.inl (by omega))
  refine ⟨hmaxLegs, hlegCat, hdegCat, ?_⟩
  -- Compute exact cost via `graphCost_ticTree`
  rw [graphCost_ticTree]
  have hsp_b : ∀ j, L.IsSpine (.beta j) := ticIntendedLayout_isSpine_beta hn a B f
  have hsp_bs : ∀ k, L.IsSpine (.betaStar k) := ticIntendedLayout_isSpine_betaStar hn a B f
  have hlg : (∀ i, L.IsLeg (.alpha i)) ∧ (∀ i r, L.IsLeg (.alphaLeaf i r)) ∧
      (∀ j r, L.IsLeg (.betaLeaf j r)) ∧ (∀ k r, L.IsLeg (.betaStarLeaf k r)) :=
    ticIntendedLayout_isLeg_others hn a B f
  have hnot_leg_b : ∀ j, ¬L.IsLeg (.beta j) := fun j h ↦
    (L.isLeg_iff_not_isSpine _).mp h (hsp_b j)
  have hnot_leg_bs : ∀ k, ¬L.IsLeg (.betaStar k) := fun k h ↦
    (L.isLeg_iff_not_isSpine _).mp h (hsp_bs k)
  -- Sum of `a i` equals `n * B = ticK0 n B`
  have hsum_a : ∑ i : Fin (3 * n), a i = n * B := by
    have hpart : (∑ i : Fin (3 * n), a i) =
        ∑ j : Fin n, ∑ i ∈ Finset.univ.filter fun i : Fin (3 * n) ↦ f i = j, a i := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext i; simp
      · intro j₁ _ j₂ _ hne; change Disjoint _ _
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.symm.trans h2)
    rw [hpart, Finset.sum_congr rfl fun j _ ↦ hf_sum j]
    simp
  -- 1. `betaLeaf` edges: each has dist 1
  have hT_bl : (∑ j : Fin n, ∑ r : Fin (ticK2 n B),
      L.toSimpleGraph.dist (.beta j) (.betaLeaf j r)) = n * ticK2 n B := by
    have h1 : ∀ j r, L.toSimpleGraph.dist (.beta j) (.betaLeaf j r) = 1 := fun j r ↦ by
      rw [L.dist_toSimpleGraph (by simp)]
      rw [ite_eq_right (hnot_leg_b j), ite_eq_left (hlg.2.2.1 j r)]
      simp [L, ticIntendedLayout]
    simp [h1]
  -- 2. `betaStarLeaf` edges: each has dist 1
  have hT_bsl : (∑ k : Fin (ticK1 n B), ∑ r : Fin (ticK2 n B + B - 3 * n - 1),
      L.toSimpleGraph.dist (.betaStar k) (.betaStarLeaf k r)) =
      ticK1 n B * (ticK2 n B + B - 3 * n - 1) := by
    have h1 : ∀ k r, L.toSimpleGraph.dist (.betaStar k) (.betaStarLeaf k r) = 1 := fun k r ↦ by
      rw [L.dist_toSimpleGraph (by simp)]
      rw [ite_eq_right (hnot_leg_bs k), ite_eq_left (hlg.2.2.2 k r)]
      simp [L, ticIntendedLayout]
    simp [h1]
  -- 3. `alphaLeaf` edges: each has dist 2
  have hT_al : (∑ i : Fin (3 * n), ∑ r : Fin (a i - 1),
      L.toSimpleGraph.dist (.alpha i) (.alphaLeaf i r)) = 2 * (ticK0 n B - 3 * n) := by
    have h1 : ∀ i r, L.toSimpleGraph.dist (.alpha i) (.alphaLeaf i r) = 2 := fun i r ↦ by
      rw [L.dist_toSimpleGraph (by simp)]
      rw [ite_eq_left (hlg.1 i), ite_eq_left (hlg.2.1 i r)]
      simp [L, ticIntendedLayout]
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [← Finset.sum_mul]
    have hsub : (∑ i : Fin (3 * n), (a i - 1)) = ticK0 n B - 3 * n := by
      have h1' : (∑ i : Fin (3 * n), (a i - 1)) + ∑ _i : Fin (3 * n), (1 : ℕ) =
          ∑ i : Fin (3 * n), a i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by have := ha_pos i; omega
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1'
      rw [ticK0_eq]; omega
    rw [hsub]; ring
  -- 4. Spine center `p0 = half + n / 2`
  let half := ticK1 n B / 2
  have hp0_eq : (ticBetaPos B ⟨0, hn⟩).val = half + n / 2 := by
    simp [ticBetaPos, half]
  -- 4a. `beta_0 - beta_j` + `beta_0 - betaStar_k` = (n + κ₁ - 1) + σ(n + κ₁)
  have hT_spine :
      (∑ j : Fin n, if j.val ≠ 0 then L.toSimpleGraph.dist (.beta ⟨0, hn⟩) (.beta j) else 0) +
      (∑ k : Fin (ticK1 n B), L.toSimpleGraph.dist (.beta ⟨0, hn⟩) (.betaStar k)) =
      (n + ticK1 n B - 1) + sigma (n + ticK1 n B) := by
    have hdist_b : ∀ j : Fin n,
        (if j.val ≠ 0 then L.toSimpleGraph.dist (.beta ⟨0, hn⟩) (.beta j) else 0) =
        Int.natAbs (((half + n / 2 : ℕ) : ℤ) - ((ticBetaPos B j).val : ℤ)) := by
      intro j
      by_cases hj : j.val = 0
      · have hjeq : j = ⟨0, hn⟩ := Fin.ext hj
        subst hjeq; simp [hp0_eq]
      · simp only [hj, ne_eq, not_false_eq_true, ↓reduceIte]
        rw [L.dist_toSimpleGraph (fun h ↦ hj (congrArg Fin.val (TiCV.beta.inj h)).symm)]
        rw [ite_eq_right (hnot_leg_b _), ite_eq_right (hnot_leg_b _)]
        simp [L, ticIntendedLayout, hp0_eq]
    have hdist_bs : ∀ k : Fin (ticK1 n B),
        L.toSimpleGraph.dist (.beta ⟨0, hn⟩) (.betaStar k) =
        Int.natAbs (((half + n / 2 : ℕ) : ℤ) - ((ticBetaStarPos B k).val : ℤ)) := by
      intro k
      rw [L.dist_toSimpleGraph (by simp)]
      rw [ite_eq_right (hnot_leg_b _), ite_eq_right (hnot_leg_bs _)]
      simp [L, ticIntendedLayout, hp0_eq]
    rw [Finset.sum_congr rfl fun j _ ↦ hdist_b j, Finset.sum_congr rfl fun k _ ↦ hdist_bs k]
    let g : Fin n ⊕ Fin (ticK1 n B) → Fin (n + ticK1 n B)
      | Sum.inl j => ticBetaPos B j
      | Sum.inr k => ticBetaStarPos B k
    have hg_bij : Function.Bijective g := by
      have hinj : Function.Injective g := by
        intro x y h
        have h' := congrArg (ticSpineVert hn a B) h
        cases x <;> cases y <;>
          simp only [g, ticSpineVert_ticBetaPos, ticSpineVert_ticBetaStarPos] at h'
        · cases h'; rfl
        · cases h'
        · cases h'
        · cases h'; rfl
      exact (Fintype.bijective_iff_injective_and_card g).mpr
        ⟨hinj, by simp [Fintype.card_sum]⟩
    have hsum_eq :
        (∑ j : Fin n, Int.natAbs (((half + n / 2 : ℕ) : ℤ) - ((ticBetaPos B j).val : ℤ))) +
        (∑ k : Fin (ticK1 n B),
          Int.natAbs (((half + n / 2 : ℕ) : ℤ) - ((ticBetaStarPos B k).val : ℤ))) =
        ∑ p : Fin (n + ticK1 n B), Int.natAbs (((half + n / 2 : ℕ) : ℤ) - (p.val : ℤ)) := by
      rw [← Fintype.sum_sum_type (fun x : Fin n ⊕ Fin (ticK1 n B) ↦
        Int.natAbs (((half + n / 2 : ℕ) : ℤ) - ((g x).val : ℤ)))]
      exact Fintype.sum_bijective g hg_bij _ _ fun _ ↦ rfl
    rw [hsum_eq]
    apply starPathCost_center (by omega)
    have hk_odd := (ticK1_ge_three n B).2
    rcases Nat.even_or_odd n with ⟨t, ht⟩ | ⟨t, ht⟩
    · left; dsimp only [half]; omega
    · right; refine ⟨⟨t + half + 1, by dsimp only [half]; omega⟩, ?_⟩
      dsimp only [half]; omega
  -- 4b. `beta_0 - alpha_i` = 3 * n + ticLambda n
  have hT_a : (∑ i : Fin (3 * n), L.toSimpleGraph.dist (.beta ⟨0, hn⟩) (.alpha i)) =
      3 * n + ticLambda n := by
    have hdist_a : ∀ i : Fin (3 * n),
        L.toSimpleGraph.dist (.beta ⟨0, hn⟩) (.alpha i) =
        1 + Int.natAbs (((half + n / 2 : ℕ) : ℤ) - ((ticBetaPos B (f i)).val : ℤ)) := by
      intro i
      rw [L.dist_toSimpleGraph (by simp)]
      rw [ite_eq_right (hnot_leg_b _), ite_eq_left (hlg.1 i)]
      simp only [L, ticIntendedLayout, hp0_eq]
      omega
    rw [Finset.sum_congr rfl fun i _ ↦ hdist_a i, Finset.sum_add_distrib]
    have h3n : (∑ _i : Fin (3 * n), (1 : ℕ)) = 3 * n := by simp
    rw [h3n]
    have hgroup :
        (∑ i : Fin (3 * n),
          Int.natAbs (((half + n / 2 : ℕ) : ℤ) - ((ticBetaPos B (f i)).val : ℤ))) =
        3 * ∑ j : Fin n, Int.natAbs (((half + n / 2 : ℕ) : ℤ) - ((ticBetaPos B j).val : ℤ)) := by
      have hpart :
          (∑ i : Fin (3 * n),
            Int.natAbs (((half + n / 2 : ℕ) : ℤ) - ((ticBetaPos B (f i)).val : ℤ))) =
          ∑ j : Fin n, ∑ i ∈ Finset.univ.filter fun i : Fin (3 * n) ↦ f i = j,
            Int.natAbs (((half + n / 2 : ℕ) : ℤ) - ((ticBetaPos B (f i)).val : ℤ)) := by
        rw [← Finset.sum_biUnion]
        · congr 1; ext i; simp
        · intro j₁ _ j₂ _ hne; change Disjoint _ _
          rw [Finset.disjoint_left]; intro i h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact hne (h1.symm.trans h2)
      rw [hpart, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hc : (∑ i ∈ Finset.univ.filter fun i : Fin (3 * n) ↦ f i = j,
          Int.natAbs (((half + n / 2 : ℕ) : ℤ) - ((ticBetaPos B (f i)).val : ℤ))) =
          ∑ _i ∈ Finset.univ.filter fun i : Fin (3 * n) ↦ f i = j,
            Int.natAbs (((half + n / 2 : ℕ) : ℤ) - ((ticBetaPos B j).val : ℤ)) :=
        Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
      rw [hc, Finset.sum_const, hf_card j, smul_eq_mul]
    rw [hgroup]
    have hbeta_range : ∀ j : Fin n,
        half ≤ (ticBetaPos B j).val ∧ (ticBetaPos B j).val < half + n := by
      intro j; have := j.isLt; unfold ticBetaPos; split_ifs <;> dsimp only [half] <;> omega
    let g' : Fin n → Fin n := fun j ↦ ⟨(ticBetaPos B j).val - half, by
      have := hbeta_range j; omega⟩
    have hg'_bij : Function.Bijective g' := by
      refine (Fintype.bijective_iff_injective_and_card g').mpr ⟨fun j₁ j₂ h ↦ ?_, rfl⟩
      have hv : (ticBetaPos B j₁).val = (ticBetaPos B j₂).val := by
        have h1 := hbeta_range j₁; have h2 := hbeta_range j₂
        have h3 := congrArg Fin.val h; dsimp only [g'] at h3; omega
      have hsp := congrArg (ticSpineVert hn a B) (Fin.ext hv : ticBetaPos B j₁ = ticBetaPos B j₂)
      rw [ticSpineVert_ticBetaPos, ticSpineVert_ticBetaPos] at hsp
      exact TiCV.beta.inj hsp
    have hshift :
        (∑ j : Fin n, Int.natAbs (((half + n / 2 : ℕ) : ℤ) - ((ticBetaPos B j).val : ℤ))) =
        ∑ q : Fin n, Int.natAbs (((n / 2 : ℕ) : ℤ) - (q.val : ℤ)) := by
      refine Fintype.sum_bijective g' hg'_bij _ _ fun j ↦ ?_
      have h1 := hbeta_range j
      dsimp only [g']; congr 1; omega
    rw [hshift, starPathCost_center hn (Or.inl rfl), ticLambda_eq]
    omega
  -- Combine all 6 terms and match `ticTargetW n B`
  have hE_eq : ticNumEdges n B =
      (ticK0 n B - 3 * n) + 3 * n + (n + ticK1 n B - 1) + n * ticK2 n B +
      ticK1 n B * (ticK2 n B + B - 3 * n - 1) := by
    rw [ticNumEdges_eq, ticNumVerts_eq]
    have h3n_le : 3 * n ≤ ticK0 n B := by
      rw [ticK0_eq, ← hsum_a]
      calc 3 * n = ∑ _i : Fin (3 * n), (1 : ℕ) := by simp
        _ ≤ ∑ i : Fin (3 * n), a i := Finset.sum_le_sum fun i _ ↦ ha_pos i
    have hstar : ticK1 n B + ticK1 n B * (ticK2 n B + B - 3 * n - 1) =
        ticK1 n B * (ticK2 n B + B - 3 * n) := by
      cases h : ticK2 n B + B - 3 * n with
      | zero => omega
      | succ d => simp only [Nat.add_sub_cancel]; ring
    have hbeta : n + n * ticK2 n B = n * (ticK2 n B + 1) := by ring
    omega
  rw [hT_a, hT_al, hT_bl, hT_bsl, ticTargetW_eq, hE_eq]
  omega

end Papers.arxiv_2608_24510
