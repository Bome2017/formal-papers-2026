module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shimon Kogan, Merav Parter, "Multi-Source
   Reachability in Near-Optimal Time", arXiv:2606.25612, https://arxiv.org/abs/2606.25612.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Logic.Relation
public import Cslib.Foundations.Relation.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases

/-!
# Core Definitions for Multi-Source Reachability

This module defines the fundamental graph-theoretic and matrix notions used throughout the
formalization of Shimon Kogan and Merav Parter, *Multi-Source Reachability in Near-Optimal Time*
(`arXiv:2606.25612`):

* Non-reflexive reachability (`Reachable`) and successor sets (`successors`), following Section 2
  (`main.tex:473`).
* Topological ordering of a finite digraph (`IsTopoOrdered`), edge-indicator matrices
  `edgeMatrix` (`eq:edge-matrix`, `main.tex:476-480`), and column concatenation `concatCols`
  (`main.tex:481`).
* Boolean matrix multiplication (`boolMatMul`), witness matrices (`IsWitnessMatrix`,
  `main.tex:381`), and predecessor matrices (`IsPredecessorMatrix` and acyclic path-recovering
  `IsAcyclicPredecessorMatrix`, together with a compiling counterexample showing why the literal
  non-reflexive wording of `main.tex:382` requires including the source itself on 1-edge paths).
* The three-layered digraph reduction (`threeLayeredDigraph`) proving tightness of multi-source
  reachability against rectangular Boolean matrix multiplication (`main.tex:376`).
-/

public section

namespace Papers.arxiv_2606_25612

/-! ### Non-reflexive reachability and topological order -/

/-- Non-reflexive reachability in a digraph `G`: there exists a nonempty directed path (at least
one edge) from `u` to `v` (`main.tex:473`). -/
@[expose] def Reachable {V : Type*} (G : Digraph V) (u v : V) : Prop :=
  Relation.TransGen G.Adj u v

/-- The successor set `𝒮(v, G)` of vertices non-reflexively reachable from `v` (`main.tex:473`). -/
@[expose] def successors {V : Type*} (G : Digraph V) (v : V) : Set V :=
  {u | Reachable G v u}

/-- A single directed edge gives non-reflexive reachability. -/
theorem Reachable.single {V : Type*} {G : Digraph V} {u v : V} (h : G.Adj u v) :
    Reachable G u v :=
  Relation.TransGen.single h

/-- Transitivity of non-reflexive reachability. -/
theorem Reachable.trans {V : Type*} {G : Digraph V} {u v w : V}
    (h₁ : Reachable G u v) (h₂ : Reachable G v w) : Reachable G u w :=
  Relation.TransGen.trans h₁ h₂

/-- Extending a non-reflexive path by one final edge. -/
theorem Reachable.tail {V : Type*} {G : Digraph V} {u v w : V}
    (h₁ : Reachable G u v) (h₂ : G.Adj v w) : Reachable G u w :=
  Relation.TransGen.tail h₁ h₂

/-- Prepending a single edge to a non-reflexive path. -/
theorem Reachable.head {V : Type*} {G : Digraph V} {u v w : V}
    (h₁ : G.Adj u v) (h₂ : Reachable G v w) : Reachable G u w :=
  Relation.TransGen.head h₁ h₂

/-- Monotonicity of reachability under subgraph inclusion. -/
theorem Reachable.mono {V : Type*} {G H : Digraph V} (hGH : ∀ u v, G.Adj u v → H.Adj u v)
    {u v : V} (h : Reachable G u v) : Reachable H u v := by
  induction h with
  | single hadj => exact Relation.TransGen.single (hGH _ _ hadj)
  | tail _ hadj ih => exact Relation.TransGen.tail ih (hGH _ _ hadj)

/-- A nonempty path splits at its last edge into either a direct edge or a shorter nonempty path
followed by a final edge. -/
theorem reachable_iff_adj_or_exists_reachable_adj {V : Type*} {G : Digraph V} {u v : V} :
    Reachable G u v ↔ G.Adj u v ∨ ∃ w, Reachable G u w ∧ G.Adj w v := by
  constructor
  · intro h
    cases h with
    | single h => exact Or.inl h
    | tail h₁ h₂ => exact Or.inr ⟨_, h₁, h₂⟩
  · rintro (h | ⟨w, h₁, h₂⟩)
    · exact Reachable.single h
    · exact Reachable.tail h₁ h₂

/-- A finite digraph on `Fin n` is topologically ordered when every directed edge goes strictly
forward (`u < v`). -/
@[expose] def IsTopoOrdered {n : ℕ} (G : Digraph (Fin n)) : Prop :=
  ∀ u v : Fin n, G.Adj u v → u < v

/-- Along any nonempty directed path in a topologically ordered digraph, the endpoint index is
strictly greater than the start index. -/
theorem IsTopoOrdered.lt_of_reachable {n : ℕ} {G : Digraph (Fin n)} (hG : IsTopoOrdered G)
    {u v : Fin n} (h : Reachable G u v) : u < v := by
  induction h with
  | single h => exact hG _ _ h
  | tail _ h₂ ih => exact lt_trans ih (hG _ _ h₂)

/-- A topologically ordered digraph has no non-reflexive self-reachability (is acyclic). -/
theorem IsTopoOrdered.not_reachable_self {n : ℕ} {G : Digraph (Fin n)} (hG : IsTopoOrdered G)
    (u : Fin n) : ¬ Reachable G u u :=
  fun h => lt_irrefl u (hG.lt_of_reachable h)

/-- A topologically ordered digraph is acyclic in the `Relation.Acyclic` sense. -/
theorem IsTopoOrdered.acyclic {n : ℕ} {G : Digraph (Fin n)} (hG : IsTopoOrdered G) :
    Relation.Acyclic G.Adj :=
  ⟨hG.not_reachable_self⟩

/-! ### Edge-indicator matrices, Boolean matrix multiplication, and column concatenation -/

/-- The `l₁ × l₂` Boolean edge-indicator matrix `E_G[V₁ → V₂]` (`eq:edge-matrix`,
`main.tex:476-480`). -/
@[expose] def edgeMatrix {V : Type*} (G : Digraph V) [DecidableRel G.Adj]
    {l₁ l₂ : ℕ} (V₁ : Fin l₁ → V) (V₂ : Fin l₂ → V) : Matrix (Fin l₁) (Fin l₂) Bool :=
  Matrix.of fun i j ↦ decide (G.Adj (V₁ i) (V₂ j))

/-- Entry characterization of `edgeMatrix`. -/
@[simp] theorem edgeMatrix_apply {V : Type*} (G : Digraph V) [DecidableRel G.Adj]
    {l₁ l₂ : ℕ} (V₁ : Fin l₁ → V) (V₂ : Fin l₂ → V) (i : Fin l₁) (j : Fin l₂) :
    edgeMatrix G V₁ V₂ i j = decide (G.Adj (V₁ i) (V₂ j)) := rfl

/-- Boolean entry characterization of `edgeMatrix`. -/
theorem edgeMatrix_eq_true_iff {V : Type*} (G : Digraph V) [DecidableRel G.Adj]
    {l₁ l₂ : ℕ} (V₁ : Fin l₁ → V) (V₂ : Fin l₂ → V) (i : Fin l₁) (j : Fin l₂) :
    edgeMatrix G V₁ V₂ i j = true ↔ G.Adj (V₁ i) (V₂ j) := by
  simp [edgeMatrix]

/-- Convert a Boolean matrix to a `{0, 1}`-valued natural-number matrix. -/
@[expose] def boolMatrixToNat {a b : ℕ} (A : Matrix (Fin a) (Fin b) Bool) :
    Matrix (Fin a) (Fin b) ℕ :=
  Matrix.of fun i j ↦ if A i j then 1 else 0

@[simp] theorem boolMatrixToNat_apply {a b : ℕ} (A : Matrix (Fin a) (Fin b) Bool)
    (i : Fin a) (j : Fin b) :
    boolMatrixToNat A i j = if A i j then 1 else 0 := rfl

/-- Boolean matrix multiplication `A × B` over `{false, true}` (`main.tex:381`). -/
@[expose] def boolMatMul {a b c : ℕ}
    (A : Matrix (Fin a) (Fin b) Bool) (B : Matrix (Fin b) (Fin c) Bool) :
    Matrix (Fin a) (Fin c) Bool :=
  Matrix.of fun i j ↦ decide (∃ k : Fin b, A i k = true ∧ B k j = true)

/-- Entry characterization of Boolean matrix multiplication. -/
theorem boolMatMul_eq_true_iff {a b c : ℕ}
    (A : Matrix (Fin a) (Fin b) Bool) (B : Matrix (Fin b) (Fin c) Bool)
    (i : Fin a) (j : Fin c) :
    boolMatMul A B i j = true ↔ ∃ k : Fin b, A i k = true ∧ B k j = true := by
  simp [boolMatMul]

/-- Boolean matrix product with inner dimension `0` is identically `false`. -/
theorem boolMatMul_zero_inner {a c : ℕ}
    (A : Matrix (Fin a) (Fin 0) Bool) (B : Matrix (Fin 0) (Fin c) Bool)
    (i : Fin a) (j : Fin c) :
    boolMatMul A B i j = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨k, _⟩ := (boolMatMul_eq_true_iff A B i j).mp h
  exact Fin.elim0 k

/-- Boolean matrix product agrees with positivity of the integer (`ℕ`) matrix product. -/
theorem boolMatMul_eq_true_iff_natMul_pos {a b c : ℕ}
    (A : Matrix (Fin a) (Fin b) Bool) (B : Matrix (Fin b) (Fin c) Bool)
    (i : Fin a) (j : Fin c) :
    boolMatMul A B i j = true ↔ 0 < (boolMatrixToNat A * boolMatrixToNat B) i j := by
  rw [boolMatMul_eq_true_iff, Matrix.mul_apply, Finset.sum_pos_iff_of_nonneg
    (fun _ _ ↦ Nat.zero_le _)]
  constructor
  · rintro ⟨k, hA, hB⟩
    exact ⟨k, Finset.mem_univ k, by simp [boolMatrixToNat, hA, hB]⟩
  · rintro ⟨k, _, hpos⟩
    refine ⟨k, ?_, ?_⟩ <;> by_contra h <;> simp [boolMatrixToNat, h] at hpos

/-- Column concatenation `A ∘ B` of an `a × b₁` matrix and an `a × b₂` matrix into an
`a × (b₁ + b₂)` matrix (`main.tex:481`). -/
@[expose] def concatCols {α : Type*} {a b₁ b₂ : ℕ}
    (A : Matrix (Fin a) (Fin b₁) α) (B : Matrix (Fin a) (Fin b₂) α) :
    Matrix (Fin a) (Fin (b₁ + b₂)) α :=
  Matrix.of fun i j ↦ if h : j.val < b₁ then A i ⟨j.val, h⟩ else B i ⟨j.val - b₁, by omega⟩

/-- Left-block lookup in `concatCols`. -/
theorem concatCols_left {α : Type*} {a b₁ b₂ : ℕ}
    (A : Matrix (Fin a) (Fin b₁) α) (B : Matrix (Fin a) (Fin b₂) α)
    (i : Fin a) (j : Fin b₁) :
    concatCols A B i ⟨j.val, by omega⟩ = A i j := by
  simp [concatCols, j.isLt]

/-- Right-block lookup in `concatCols`. -/
theorem concatCols_right {α : Type*} {a b₁ b₂ : ℕ}
    (A : Matrix (Fin a) (Fin b₁) α) (B : Matrix (Fin a) (Fin b₂) α)
    (i : Fin a) (j : Fin b₂) :
    concatCols A B i ⟨b₁ + j.val, by omega⟩ = B i j := by
  simp [concatCols]

/-! ### Witness matrices and predecessor matrices -/

/-- A witness matrix `W` for the Boolean matrix product `C = A × B` (`main.tex:381`):
`W i j = none` iff `C i j = false`, and whenever `W i j = some k`, both `A i k = true` and
`B k j = true`. -/
@[expose] def IsWitnessMatrix {a b c : ℕ}
    (A : Matrix (Fin a) (Fin b) Bool) (B : Matrix (Fin b) (Fin c) Bool)
    (W : Matrix (Fin a) (Fin c) (Option (Fin b))) : Prop :=
  ∀ i j,
    (W i j = none → boolMatMul A B i j = false) ∧
    (∀ k, W i j = some k → A i k = true ∧ B k j = true)

/-- Under a valid witness matrix, `W i j` is `some _` iff `(A × B) i j = true`. -/
theorem IsWitnessMatrix.isSome_iff {a b c : ℕ}
    {A : Matrix (Fin a) (Fin b) Bool} {B : Matrix (Fin b) (Fin c) Bool}
    {W : Matrix (Fin a) (Fin c) (Option (Fin b))} (hW : IsWitnessMatrix A B W)
    (i : Fin a) (j : Fin c) :
    (W i j).isSome = true ↔ boolMatMul A B i j = true := by
  cases h : W i j with
  | none =>
    simp [(hW i j).1 h]
  | some k =>
    obtain ⟨hA, hB⟩ := (hW i j).2 k h
    simp only [Option.isSome_some, true_iff]
    rw [boolMatMul_eq_true_iff]
    exact ⟨k, hA, hB⟩

/-- Under a valid witness matrix, `W i j = none` iff `(A × B) i j = false`. -/
theorem IsWitnessMatrix.eq_none_iff {a b c : ℕ}
    {A : Matrix (Fin a) (Fin b) Bool} {B : Matrix (Fin b) (Fin c) Bool}
    {W : Matrix (Fin a) (Fin c) (Option (Fin b))} (hW : IsWitnessMatrix A B W)
    (i : Fin a) (j : Fin c) :
    W i j = none ↔ boolMatMul A B i j = false := by
  have h := hW.isSome_iff i j
  cases hW' : W i j <;> simp_all

/-- Predecessor matrix specification for a reachability matrix `R` from sources `S : Fin a → Fin n`
to all vertices `Fin n` in `G` (repaired for 1-edge paths under the non-reflexive convention of
`main.tex:382` and `main.tex:473`):
* If `R i j = false`, then `P i j = none`.
* If `R i j = true`, then `P i j = some k` where `G.Adj k j` and either `k = S i` (direct edge) or
  `R i k = true` (predecessor reachable from `S i`). -/
@[expose] def IsPredecessorMatrix {n a : ℕ} (G : Digraph (Fin n)) (S : Fin a → Fin n)
    (R : Matrix (Fin a) (Fin n) Bool) (P : Matrix (Fin a) (Fin n) (Option (Fin n))) : Prop :=
  ∀ i j,
    (R i j = false → P i j = none) ∧
    (R i j = true → ∃ k, P i j = some k ∧ G.Adj k j ∧ (k = S i ∨ R i k = true))

/-- Literal formal condition of `main.tex:382`, requiring `R i k = true` even when `k = S i` on a
one-edge path under non-reflexive reachability. -/
@[expose] def IsLiteralPredecessorMatrix {n a : ℕ} (G : Digraph (Fin n))
    (R : Matrix (Fin a) (Fin n) Bool) (P : Matrix (Fin a) (Fin n) (Option (Fin n))) : Prop :=
  ∀ i j,
    (R i j = false → P i j = none) ∧
    (R i j = true → ∃ k, P i j = some k ∧ G.Adj k j ∧ R i k = true)

/-- The 2-vertex DAG with a single directed edge `0 → 1`. -/
@[expose] def twoVertexEdgeDAG : Digraph (Fin 2) where
  Adj u v := u = 0 ∧ v = 1

/-- `twoVertexEdgeDAG` is topologically ordered. -/
theorem isTopoOrdered_twoVertexEdgeDAG : IsTopoOrdered twoVertexEdgeDAG := by
  intro u v ⟨hu, hv⟩
  subst hu; subst hv; decide

/-- Non-reflexive reachability in `twoVertexEdgeDAG` from vertex `0` holds iff `j = 1`. -/
theorem reachable_twoVertexEdgeDAG_zero_iff (j : Fin 2) :
    Reachable twoVertexEdgeDAG 0 j ↔ j = 1 := by
  constructor
  · intro h
    cases h with
    | single hadj => exact hadj.2
    | tail _ hadj => exact hadj.2
  · rintro rfl
    exact Reachable.single ⟨rfl, rfl⟩

/-- Under the non-reflexive reachability convention (`main.tex:473`), the literal condition of
`main.tex:382` (`R i k = true` for `P i j = k`) has no solution on the 2-vertex DAG `0 → 1` with
source `S = [0]`, because the unique incoming neighbor `k = 0` of vertex `1` satisfies
`R 0 0 = false`. -/
theorem isLiteralPredecessorMatrix_false_of_twoVertexEdgeDAG :
    let S : Fin 1 → Fin 2 := fun _ ↦ 0
    let R : Matrix (Fin 1) (Fin 2) Bool := Matrix.of fun _ j ↦ decide (j = 1)
    (∀ i j, R i j = true ↔ Reachable twoVertexEdgeDAG (S i) j) ∧
    ∀ P : Matrix (Fin 1) (Fin 2) (Option (Fin 2)),
      ¬ IsLiteralPredecessorMatrix twoVertexEdgeDAG R P := by
  intro S R
  refine ⟨fun i j ↦ ?_, fun P hP ↦ ?_⟩
  · simp [S, R, reachable_twoVertexEdgeDAG_zero_iff]
  · have hR01 : R 0 1 = true := by decide
    obtain ⟨k, _, hkadj, hRk⟩ := (hP 0 1).2 hR01
    have hk0 : k = 0 := hkadj.1
    subst hk0
    have hR00 : R 0 0 = false := by decide
    rw [hR00] at hRk
    exact Bool.false_ne_true hRk

/-- By contrast, the repaired `IsPredecessorMatrix` holds on `twoVertexEdgeDAG` with
`P 0 1 = some 0` and `P 0 0 = none`. -/
theorem isPredecessorMatrix_twoVertexEdgeDAG :
    let S : Fin 1 → Fin 2 := fun _ ↦ 0
    let R : Matrix (Fin 1) (Fin 2) Bool := Matrix.of fun _ j ↦ decide (j = 1)
    let P : Matrix (Fin 1) (Fin 2) (Option (Fin 2)) := Matrix.of fun _ j ↦
      if j = 1 then some 0 else none
    IsPredecessorMatrix twoVertexEdgeDAG S R P := by
  intro S R P i j
  fin_cases i; fin_cases j
  · constructor
    · intro _; rfl
    · intro h
      have h0 : R 0 0 = false := by decide
      simp [h0] at h
  · constructor
    · intro h
      have h1 : R 0 1 = true := by decide
      simp [h1] at h
    · intro _
      exact ⟨0, rfl, ⟨rfl, rfl⟩, Or.inl rfl⟩

/-! ### Path recovery from an acyclic predecessor matrix -/

/-- Predicate asserting that `p` is a valid directed path in `G` from `s` to `t` with at least one
edge (length `≥ 2`). -/
@[expose] def IsDipath {V : Type*} (G : Digraph V) (s t : V) (p : List V) : Prop :=
  p.head? = some s ∧ p.getLast? = some t ∧ 2 ≤ p.length ∧ p.IsChain G.Adj

/-- Every valid dipath is nonempty. -/
theorem IsDipath.ne_nil {V : Type*} {G : Digraph V} {s t : V} {p : List V}
    (hp : IsDipath G s t p) : p ≠ [] := by
  intro h
  have := hp.2.2.1
  simp [h] at this

/-- Every valid dipath of the form `hd :: tl` has nonempty tail `tl`. -/
theorem IsDipath.tail_ne_nil {V : Type*} {G : Digraph V} {s t hd : V} {tl : List V}
    (hp : IsDipath G s t (hd :: tl)) : tl ≠ [] := by
  intro h
  have := hp.2.2.1
  simp [h] at this

/-- Backward path recovery from a predecessor row `pred : Fin n → Option (Fin n)` starting at `cur`
with step fuel `fuel`, stopping as soon as it reaches `s` after taking at least one step. -/
@[expose] def recoverPathAux {n : ℕ} (pred : Fin n → Option (Fin n)) (s : Fin n) :
    ℕ → Fin n → Option (List (Fin n))
  | 0, _ => none
  | fuel + 1, cur =>
    match pred cur with
    | none => none
    | some p =>
      if p = s then some [s, cur]
      else (recoverPathAux pred s fuel p).map (· ++ [cur])

/-- Zero-fuel base equation for `recoverPathAux`. -/
theorem recoverPathAux_zero {n : ℕ} (pred : Fin n → Option (Fin n)) (s cur : Fin n) :
    recoverPathAux pred s 0 cur = none := rfl

/-- Step equation for `recoverPathAux`. -/
theorem recoverPathAux_succ {n : ℕ} (pred : Fin n → Option (Fin n)) (s : Fin n) (fuel : ℕ)
    (cur : Fin n) :
    recoverPathAux pred s (fuel + 1) cur =
      match pred cur with
      | none => none
      | some p =>
        if p = s then some [s, cur]
        else (recoverPathAux pred s fuel p).map (· ++ [cur]) := rfl

/-- Recover a nonempty directed path from `S i` to `j` using the predecessor matrix `P`. -/
@[expose] def recoverPath {n a : ℕ} (S : Fin a → Fin n)
    (P : Matrix (Fin a) (Fin n) (Option (Fin n))) (i : Fin a) (j : Fin n) :
    Option (List (Fin n)) :=
  recoverPathAux (P i) (S i) n j

/-- A path-recovering (acyclic) predecessor matrix: `IsPredecessorMatrix` plus every reachable
pair `(S i, j)` recovers a valid nonempty directed path via `recoverPath`. -/
@[expose] def IsAcyclicPredecessorMatrix {n a : ℕ} (G : Digraph (Fin n)) (S : Fin a → Fin n)
    (R : Matrix (Fin a) (Fin n) Bool) (P : Matrix (Fin a) (Fin n) (Option (Fin n))) : Prop :=
  IsPredecessorMatrix G S R P ∧
  ∀ i j, R i j = true → ∃ path, recoverPath S P i j = some path ∧ IsDipath G (S i) j path

/-- Appending a single edge `u → v` extends a valid `s → u` dipath to an `s → v` dipath. -/
theorem IsDipath.append_singleton {V : Type*} {G : Digraph V} {s u v : V} {p : List V}
    (hp : IsDipath G s u p) (huv : G.Adj u v) : IsDipath G s v (p ++ [v]) := by
  rcases hp with ⟨hhead, hlast, hlen, hchain⟩
  have hne : p ≠ [] := by intro h; simp [h] at hlen
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.head?_append_of_ne_nil _ hne]; exact hhead
  · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil v [])]; rfl
  · simp; omega
  · rw [List.isChain_append]
    refine ⟨hchain, List.isChain_singleton v, ?_⟩
    intro x hx y hy
    rw [hlast, Option.mem_def, Option.some.injEq] at hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hx; subst hy
    exact huv

/-- In any topologically ordered digraph, every valid `IsPredecessorMatrix` automatically supports
acyclic backward path recovery (`recoverPathAux`) in at most `j.val + 1` steps. -/
theorem recoverPathAux_of_isTopoOrdered {n a : ℕ} {G : Digraph (Fin n)} (hG : IsTopoOrdered G)
    {S : Fin a → Fin n} {R : Matrix (Fin a) (Fin n) Bool}
    {P : Matrix (Fin a) (Fin n) (Option (Fin n))} (hP : IsPredecessorMatrix G S R P) (i : Fin a) :
    ∀ (fuel : ℕ) (j : Fin n), j.val < fuel → R i j = true →
      ∃ path, recoverPathAux (P i) (S i) fuel j = some path ∧ IsDipath G (S i) j path
  | 0, j, hlt, _ => by omega
  | fuel + 1, j, hlt, hRj => by
    obtain ⟨k, hPij, hkj, hkor⟩ := (hP i j).2 hRj
    have hkl : k < j := hG k j hkj
    simp only [recoverPathAux, hPij]
    by_cases hks : k = S i
    · subst hks
      refine ⟨[S i, j], by simp, rfl, rfl, le_rfl, ?_⟩
      simp [hkj]
    · have hRk : R i k = true := hkor.resolve_left hks
      obtain ⟨path, hrec, hdipath⟩ :=
        recoverPathAux_of_isTopoOrdered hG hP i fuel k (by omega) hRk
      refine ⟨path ++ [j], ?_, hdipath.append_singleton hkj⟩
      simp [hks, hrec]

/-- Every `IsPredecessorMatrix` on a topologically ordered digraph is automatically an
`IsAcyclicPredecessorMatrix`. -/
theorem IsPredecessorMatrix.toAcyclic_of_isTopoOrdered {n a : ℕ} {G : Digraph (Fin n)}
    (hG : IsTopoOrdered G) {S : Fin a → Fin n} {R : Matrix (Fin a) (Fin n) Bool}
    {P : Matrix (Fin a) (Fin n) (Option (Fin n))} (hP : IsPredecessorMatrix G S R P) :
    IsAcyclicPredecessorMatrix G S R P :=
  ⟨hP, fun i j hRj ↦ recoverPathAux_of_isTopoOrdered hG hP i n j j.isLt hRj⟩

/-! ### Tightness: three-layered digraph reduction from Boolean matrix multiplication -/

/-- The three-layered digraph `(S, V₁, V₂)` constructed from Boolean matrices `A : a × b` and
`B : b × c` (`main.tex:376`), with edges `S → V₁` given by `A` and `V₁ → V₂` given by `B`. -/
@[expose] def threeLayeredDigraph {a b c : ℕ}
    (A : Matrix (Fin a) (Fin b) Bool) (B : Matrix (Fin b) (Fin c) Bool) :
    Digraph (Fin a ⊕ Fin b ⊕ Fin c) where
  Adj u v :=
    match u, v with
    | Sum.inl i, Sum.inr (Sum.inl k) => A i k = true
    | Sum.inr (Sum.inl k), Sum.inr (Sum.inr j) => B k j = true
    | _, _ => False

/-- Decidability of adjacency in `threeLayeredDigraph`. -/
instance instDecidableRelThreeLayeredDigraph {a b c : ℕ}
    (A : Matrix (Fin a) (Fin b) Bool) (B : Matrix (Fin b) (Fin c) Bool) :
    DecidableRel (threeLayeredDigraph A B).Adj
  | Sum.inl i, Sum.inr (Sum.inl k) => inferInstanceAs (Decidable (A i k = true))
  | Sum.inr (Sum.inl k), Sum.inr (Sum.inr j) => inferInstanceAs (Decidable (B k j = true))
  | Sum.inl _, Sum.inl _ => inferInstanceAs (Decidable False)
  | Sum.inl _, Sum.inr (Sum.inr _) => inferInstanceAs (Decidable False)
  | Sum.inr (Sum.inl _), Sum.inl _ => inferInstanceAs (Decidable False)
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _) => inferInstanceAs (Decidable False)
  | Sum.inr (Sum.inr _), Sum.inl _ => inferInstanceAs (Decidable False)
  | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => inferInstanceAs (Decidable False)
  | Sum.inr (Sum.inr _), Sum.inr (Sum.inr _) => inferInstanceAs (Decidable False)

/-- **Tightness reduction (`main.tex:376`)**: in the three-layered digraph `(S, V₁, V₂)`,
vertex `v_j ∈ V₂` is non-reflexively reachable from `s_i ∈ S` iff `(A × B)(i, j) = 1`. -/
theorem reachable_threeLayeredDigraph_iff {a b c : ℕ}
    (A : Matrix (Fin a) (Fin b) Bool) (B : Matrix (Fin b) (Fin c) Bool)
    (i : Fin a) (j : Fin c) :
    Reachable (threeLayeredDigraph A B) (Sum.inl i) (Sum.inr (Sum.inr j)) ↔
      boolMatMul A B i j = true := by
  rw [boolMatMul_eq_true_iff]
  constructor
  · intro h
    cases h with
    | single hadj => exact False.elim hadj
    | tail h₁ h₂ =>
      rename_i w
      cases w with
      | inl _ => exact False.elim h₂
      | inr w' =>
        cases w' with
        | inr _ => exact False.elim h₂
        | inl k =>
          cases h₁ with
          | single hA => exact ⟨k, hA, h₂⟩
          | tail h₁' h₂' =>
            rename_i w₂
            cases w₂ with
            | inl _ =>
              cases h₁' with
              | single h => exact False.elim h
              | tail _ h =>
                rename_i w₃ _
                cases w₃ with
                | inl _ => exact False.elim h
                | inr w₃' => cases w₃' <;> exact False.elim h
            | inr w₂' =>
              cases w₂' <;> exact False.elim h₂'
  · rintro ⟨k, hA, hB⟩
    have h₁ : (threeLayeredDigraph A B).Adj (Sum.inl i) (Sum.inr (Sum.inl k)) := hA
    have h₂ : (threeLayeredDigraph A B).Adj (Sum.inr (Sum.inl k)) (Sum.inr (Sum.inr j)) := hB
    exact Reachable.tail (Reachable.single h₁) h₂

/-- `Fin (a + b + c)`-indexed version of the three-layered digraph (`main.tex:376`), topologically
ordered with layer `S = [0, a)`, layer `V₁ = [a, a + b)`, and layer `V₂ = [a + b, a + b + c)`. -/
@[expose] def threeLayeredDigraphFin {a b c : ℕ}
    (A : Matrix (Fin a) (Fin b) Bool) (B : Matrix (Fin b) (Fin c) Bool) :
    Digraph (Fin (a + b + c)) where
  Adj u v :=
    (∃ (hu : u.val < a) (hv : a ≤ v.val ∧ v.val < a + b),
      A ⟨u.val, hu⟩ ⟨v.val - a, by omega⟩ = true) ∨
    (∃ (hu : a ≤ u.val ∧ u.val < a + b) (hv : a + b ≤ v.val),
      B ⟨u.val - a, by omega⟩ ⟨v.val - (a + b), by omega⟩ = true)

/-- Adjacency characterization of `threeLayeredDigraphFin`. -/
theorem threeLayeredDigraphFin_adj_iff {a b c : ℕ}
    (A : Matrix (Fin a) (Fin b) Bool) (B : Matrix (Fin b) (Fin c) Bool)
    (u v : Fin (a + b + c)) :
    (threeLayeredDigraphFin A B).Adj u v ↔
      (∃ (hu : u.val < a) (hv : a ≤ v.val ∧ v.val < a + b),
        A ⟨u.val, hu⟩ ⟨v.val - a, by omega⟩ = true) ∨
      (∃ (hu : a ≤ u.val ∧ u.val < a + b) (hv : a + b ≤ v.val),
        B ⟨u.val - a, by omega⟩ ⟨v.val - (a + b), by omega⟩ = true) :=
  Iff.rfl

/-- `threeLayeredDigraphFin` is topologically ordered (hence a DAG). -/
theorem isTopoOrdered_threeLayeredDigraphFin {a b c : ℕ}
    (A : Matrix (Fin a) (Fin b) Bool) (B : Matrix (Fin b) (Fin c) Bool) :
    IsTopoOrdered (threeLayeredDigraphFin A B) := by
  intro u v h
  rcases h with ⟨hu, hv, _⟩ | ⟨hu, hv, _⟩
  · exact Fin.mk_lt_mk.mpr (by omega)
  · exact Fin.mk_lt_mk.mpr (by omega)

/-- Reachability from source `i < a` to target `a + b + j` in `threeLayeredDigraphFin A B`
equals `(A × B) i j = true` (`main.tex:376`). -/
theorem reachable_threeLayeredDigraphFin_iff {a b c : ℕ}
    (A : Matrix (Fin a) (Fin b) Bool) (B : Matrix (Fin b) (Fin c) Bool)
    (i : Fin a) (j : Fin c) :
    Reachable (threeLayeredDigraphFin A B)
      ⟨i.val, by omega⟩ ⟨a + b + j.val, by omega⟩ ↔
      boolMatMul A B i j = true := by
  rw [boolMatMul_eq_true_iff]
  constructor
  · intro h
    cases h with
    | single hadj =>
      dsimp only [threeLayeredDigraphFin] at hadj
      rcases hadj with ⟨_, hv, _⟩ | ⟨hu, _, _⟩ <;> omega
    | tail h₁ h₂ =>
      rename_i w
      dsimp only [threeLayeredDigraphFin] at h₂
      rcases h₂ with ⟨_, hv, _⟩ | ⟨hw, _, hB⟩
      · omega
      · cases h₁ with
        | single h₁adj =>
          dsimp only [threeLayeredDigraphFin] at h₁adj
          rcases h₁adj with ⟨_, _, hA⟩ | ⟨hu, _, _⟩
          · refine ⟨⟨w.val - a, by omega⟩, hA, ?_⟩
            simpa [Nat.add_sub_cancel_left] using hB
          · omega
        | tail h₁' h₂' =>
          dsimp only [threeLayeredDigraphFin] at h₂'
          rcases h₂' with ⟨hw₂, _, _⟩ | ⟨hw₂, _, _⟩
          · cases h₁' with
            | single h =>
              dsimp only [threeLayeredDigraphFin] at h
              rcases h with ⟨_, hv, _⟩ | ⟨hu, _, _⟩ <;> omega
            | tail _ h =>
              dsimp only [threeLayeredDigraphFin] at h
              rcases h with ⟨_, hv, _⟩ | ⟨hu, _, _⟩ <;> omega
          · omega
  · rintro ⟨k, hA, hB⟩
    have h₁ : (threeLayeredDigraphFin A B).Adj ⟨i.val, by omega⟩ ⟨a + k.val, by omega⟩ :=
      Or.inl ⟨i.isLt, ⟨by dsimp only; omega, by dsimp only; omega⟩,
        by simpa [Nat.add_sub_cancel_left] using hA⟩
    have h₂ : (threeLayeredDigraphFin A B).Adj
        ⟨a + k.val, by omega⟩ ⟨a + b + j.val, by omega⟩ :=
      Or.inr ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, by dsimp only; omega,
        by simpa [Nat.add_sub_cancel_left] using hB⟩
    exact Reachable.tail (Reachable.single h₁) h₂

end Papers.arxiv_2606_25612
