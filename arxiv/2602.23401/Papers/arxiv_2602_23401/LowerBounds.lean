module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Levent Sarioglu,
   "Grammar-Constrained (CFL) Reachability: Subcubic Preprocessing, Indexing Trade-offs, and
   Structured Decoding Semantics", arXiv:2602.23401, https://arxiv.org/abs/2602.23401. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_23401.Defs
public import Cslib.Algorithms.Lean.Query.FreeM
public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Computability.Circuit.Boolean.Complexity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditional Fine-Grained Lower Bounds (Section 6.2, Theorems 6.1 & 6.2)

This module formalizes the two conditional fine-grained complexity barriers of Section 6.2
(`main.tex:717-732`) of Alpay & Sarioglu (`arXiv:2602.23401`) on top of upstream
`Cslib.Computability.Circuit` (`Circuit`, `complexity`, `Boolean.interpretation`) and
`Cslib.Algorithms.Lean.Query.FreeM`:

## Main definitions

- `boolMatMul`, `bmmGraph`, `bmmGraphFin`, `bmmViaDyck1`: Boolean matrix multiplication (`BMM`)
  and its 3-layer `3 * n`-vertex `Dyck_1` reachability graph reduction.
- `MonotoneOp`, `monotoneSig`, `monotoneInterp`, `ValidDyck1Encoding`, `dyck1AllPairsFn`,
  `bmmFn`, `CombinatorialBMMConjecture`: grounded monotone circuit model for combinatorial BMM
  and all-pairs `Dyck_1` reachability.
- `boolMatVecMul`, `DirReach`, `setDirEdge`, `omvGraphAdj`, `DynamicTCStructure`,
  `OnlineOMvSolver`, `OMvConjecture`: online Boolean matrix-vector multiplication (`OMv`) and
  fully dynamic directed transitive closure in the `Cslib.Circuits.Boolean` state-circuit model.

## Main results

- `boolMatMul_iff_dyck1_cfr`, `eval_bmmViaDyck1`, `cost_bmmViaDyck1`: exact unconditional
  graph and zero-query-overhead `FreeM` reductions from `BMM` to all-pairs `Dyck_1` reachability.
- `bmm_monotone_circuit_le_dyck1`, `bmm_boolean_complexity_le_dyck1`,
  `exists_monotone_circuit_dyck1`, `conditional_cubic_barrier_dyck1`: Theorem 6.1
  (`main.tex:720-725`) — under `CombinatorialBMMConjecture`, all-pairs `Dyck_1` (hence general
  CFL) reachability admits no truly subcubic `O(N^(3 - ε))` monotone circuit family.
- `boolMatVecMul_iff_dirReach`, `omvSolverOfDynamicTC`, `DynamicTCStructure.exists_of_nat`,
  `OnlineOMvSolver.exists_of_nat`, `conditional_dynamic_tc_barrier`: Theorem 6.2
  (`main.tex:727-732`) — under `OMvConjecture`, fully dynamic transitive closure on general
  directed graphs admits no family with polynomial preprocessing `O(N^d)` and simultaneously
  sublinear worst-case update `O(N^(1 - ε))` and query `O(N^(1 - ε))` circuit sizes.
-/

namespace Papers.arxiv_2602_23401

open Cslib Cslib.Circuits

public section

/-! ### Matrix bit encodings and 1-gate optional-wiring circuit -/

/-- Encode an `n × n` Boolean matrix as a length-`n * n` bit vector via `finProdFinEquiv`. -/
@[expose] def encodeMat {n : ℕ} (A : Fin n → Fin n → Bool) : Fin (n * n) → Bool :=
  fun p ↦ let ij := finProdFinEquiv.symm p; A ij.1 ij.2

/-- Decode a length-`n * n` bit vector into an `n × n` Boolean matrix. -/
@[expose] def decodeMat {n : ℕ} (x : Fin (n * n) → Bool) : Fin n → Fin n → Bool :=
  fun i j ↦ x (finProdFinEquiv (i, j))

/-- Left inverse of `encodeMat`. -/
theorem decodeMat_encodeMat {n : ℕ} (A : Fin n → Fin n → Bool) :
    decodeMat (encodeMat A) = A := by
  funext i j
  simp [decodeMat, encodeMat]

/-- Right inverse of `encodeMat`. -/
theorem encodeMat_decodeMat {n : ℕ} (x : Fin (n * n) → Bool) :
    encodeMat (decodeMat x) = x := by
  funext p
  simp only [decodeMat, encodeMat, Prod.mk.eta, Equiv.apply_symm_apply]

/-- A 1-gate circuit over any signature containing a 0-ary `false` constant: each output wire
either copies a selected input (`some i`) or reads the shared `false` constant gate (`none`). -/
@[expose] def optWireCircuit {σ : Signature} (falseOp : σ.Op) (h0 : σ.Arity falseOp = 0)
    (n m : ℕ) (sel : Fin m → Option (Fin n)) : Circuit σ n m where
  size := 1
  program := .gate .empty ⟨falseOp, fun j ↦ (h0 ▸ j).elim0⟩
  outputs := fun o ↦ match sel o with
    | some i => .input i
    | none => .gate ⟨0, Nat.zero_lt_one⟩

private theorem eval_optWireCircuit {σ : Signature} {I : Interpretation σ Bool}
    (falseOp : σ.Op) (h0 : σ.Arity falseOp = 0)
    (hfalse : ∀ args, I falseOp args = false)
    (n m : ℕ) (sel : Fin m → Option (Fin n)) (x : Fin n → Bool) (o : Fin m) :
    (optWireCircuit falseOp h0 n m sel).eval I x o =
      match sel o with
      | some i => x i
      | none => false := by
  unfold optWireCircuit Circuit.eval
  dsimp only [Function.comp_apply]
  cases h : sel o with
  | some i => rfl
  | none =>
    change Program.eval (Program.gate Program.empty _) I x (Fin.last 0) = false
    rw [Program.eval_gate_last]
    exact hfalse _

/-! ### Theorem 6.1: BMM → All-Pairs `Dyck_1` / CFL Reachability -/

/-- Boolean matrix multiplication `C = A · B` on `n × n` Boolean matrices. -/
@[expose] def boolMatMul {n : ℕ} (A B : Fin n → Fin n → Bool) : Fin n → Fin n → Bool :=
  fun i k ↦ decide (∃ j : Fin n, A i j = true ∧ B j k = true)

/-- The single parenthesis index in `Dyck_1`. -/
@[expose] def dyck1Idx : Fin 1 := ⟨0, Nat.zero_lt_one⟩

/-- The 3-layer `Dyck_1` reachability graph `bmmGraph A B` on `Fin 3 × Fin n`:
- `(0, i) --openParen 0--> (1, j)` iff `A i j = true`;
- `(1, j) --closeParen 0--> (2, k)` iff `B j k = true`. -/
@[expose] def bmmGraph {n : ℕ} (A B : Fin n → Fin n → Bool) :
    LabeledDigraph (Fin 3 × Fin n) (DyckSymbol 1) where
  edgeLabel u v :=
    if u.1 = 0 ∧ v.1 = 1 ∧ A u.2 v.2 = true then some (openParen dyck1Idx)
    else if u.1 = 1 ∧ v.1 = 2 ∧ B u.2 v.2 = true then some (closeParen dyck1Idx)
    else none

/-- The same 3-layer `Dyck_1` graph transported onto `Fin (3 * n)` via `finProdFinEquiv`. -/
@[expose] def bmmGraphFin {n : ℕ} (A B : Fin n → Fin n → Bool) :
    LabeledDigraph (Fin (3 * n)) (DyckSymbol 1) where
  edgeLabel x y := (bmmGraph A B).edgeLabel (finProdFinEquiv.symm x) (finProdFinEquiv.symm y)

/-- Vertex count of `bmmGraph A B` is `3 * n`. -/
theorem bmmGraph_numVertices {n : ℕ} (A B : Fin n → Fin n → Bool) :
    (bmmGraph A B).numVertices = 3 * n := by
  rw [LabeledDigraph.numVertices_eq_card]
  simp

/-- Edge count of `bmmGraph A B` is at most `2 * n ^ 2`. -/
theorem bmmGraph_numEdges_le {n : ℕ} (A B : Fin n → Fin n → Bool) :
    (bmmGraph A B).numEdges ≤ 2 * n ^ 2 := by
  rw [LabeledDigraph.numEdges_eq_card]
  let e01 : Finset ((Fin 3 × Fin n) × (Fin 3 × Fin n)) :=
    (Finset.univ : Finset (Fin n × Fin n)).image fun p ↦ ((0, p.1), (1, p.2))
  let e12 : Finset ((Fin 3 × Fin n) × (Fin 3 × Fin n)) :=
    (Finset.univ : Finset (Fin n × Fin n)).image fun p ↦ ((1, p.1), (2, p.2))
  have hsub : (bmmGraph A B).edges ⊆ e01 ∪ e12 := by
    intro ⟨u, v⟩ hmem
    rw [LabeledDigraph.mem_edges_iff] at hmem
    dsimp only [bmmGraph] at hmem
    split_ifs at hmem with h1 h2
    · apply Finset.mem_union_left
      refine Finset.mem_image.mpr ⟨(u.2, v.2), Finset.mem_univ _, ?_⟩
      ext <;> simp [h1.1, h1.2.1]
    · apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨(u.2, v.2), Finset.mem_univ _, ?_⟩
      ext <;> simp [h2.1, h2.2.1]
    · simp at hmem
  have hc1 : e01.card ≤ n ^ 2 := by
    calc e01.card ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_image_le
      _ = n ^ 2 := by simp [sq]
  have hc2 : e12.card ≤ n ^ 2 := by
    calc e12.card ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_image_le
      _ = n ^ 2 := by simp [sq]
  calc (bmmGraph A B).edges.card
      ≤ (e01 ∪ e12).card := Finset.card_le_card hsub
    _ ≤ e01.card + e12.card := Finset.card_union_le e01 e12
    _ ≤ 2 * n ^ 2 := by omega

private theorem bmmGraph_edge_layer {n : ℕ} {A B : Fin n → Fin n → Bool}
    {u v : Fin 3 × Fin n} {a : DyckSymbol 1}
    (he : (bmmGraph A B).edgeLabel u v = some a) :
    (u.1 = 0 ∧ v.1 = 1 ∧ A u.2 v.2 = true ∧ a = openParen dyck1Idx) ∨
    (u.1 = 1 ∧ v.1 = 2 ∧ B u.2 v.2 = true ∧ a = closeParen dyck1Idx) := by
  dsimp only [bmmGraph] at he
  split_ifs at he with h1 h2
  · exact Or.inl ⟨h1.1, h1.2.1, h1.2.2, (Option.some.inj he).symm⟩
  · exact Or.inr ⟨h2.1, h2.2.1, h2.2.2, (Option.some.inj he).symm⟩

private theorem dyck1_open_close_mem_lang :
    [openParen dyck1Idx, closeParen dyck1Idx] ∈
      nonterminalLanguage (dyckGrammar 1) (dyckGrammar 1).initial := by
  rw [mem_nonterminalLanguage_iff]
  have hinit : (dyckGrammar 1).initial = () := rfl
  rw [hinit]
  have h1 : (dyckGrammar 1).Produces [.nonterminal ()]
      ([.terminal (openParen dyck1Idx)] ++
        ([.nonterminal ()] ++ [.terminal (closeParen dyck1Idx)])) :=
    ContextFreeGrammar.produces_nonterminal_iff.mpr
      ⟨_, (mem_dyckGrammar_rules_iff 1 _).mpr (Or.inr (Or.inr ⟨dyck1Idx, rfl⟩)), rfl, rfl⟩
  have h2 : (dyckGrammar 1).Produces [.nonterminal ()] [] :=
    ContextFreeGrammar.produces_nonterminal_iff.mpr
      ⟨_, (mem_dyckGrammar_rules_iff 1 _).mpr (Or.inl rfl), rfl, rfl⟩
  have hd : (dyckGrammar 1).Derives [.nonterminal ()]
      ([.terminal (openParen dyck1Idx)] ++ ([] ++ [.terminal (closeParen dyck1Idx)])) :=
    h1.trans_derives (ContextFreeGrammar.Derives.append (.refl _)
      (ContextFreeGrammar.Derives.append (ContextFreeGrammar.Produces.single h2) (.refl _)))
  simpa using hd

/-- **Exact unconditional BMM-to-`Dyck_1` graph reduction**: for every `n`, every `A, B`, and
every `i, k : Fin n`, `(A · B)_{i, k} = true` iff `(0, i)` reaches `(2, k)` in `bmmGraph A B`
under `dyckGrammar 1`. -/
theorem boolMatMul_iff_dyck1_cfr {n : ℕ} (A B : Fin n → Fin n → Bool) (i k : Fin n) :
    boolMatMul A B i k = true ↔ cfrQuery (bmmGraph A B) (dyckGrammar 1) (0, i) (2, k) := by
  rw [cfrQuery_iff_mem_nonterminalRel, mem_nonterminalRel_iff]
  unfold boolMatMul
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨j, hA, hB⟩
    have he1 : (bmmGraph A B).edgeLabel (0, i) (1, j) = some (openParen dyck1Idx) := by
      simp [bmmGraph, hA]
    have he2 : (bmmGraph A B).edgeLabel (1, j) (2, k) = some (closeParen dyck1Idx) := by
      simp [bmmGraph, hB]
    refine ⟨LabeledPath.cons he1 (LabeledPath.cons he2 (.nil (2, k))), ?_⟩
    simpa [LabeledPath.trace_cons, LabeledPath.trace_nil] using dyck1_open_close_mem_lang
  · rintro ⟨π, _⟩
    cases π with
    | @cons _ w _ a₁ he₁ rest₁ =>
      rcases bmmGraph_edge_layer he₁ with ⟨_, hw1, hA, _⟩ | ⟨h01, _, _, _⟩
      · cases rest₁ with
        | nil _ =>
          have : (1 : Fin 3) = 2 := hw1.symm
          exact absurd this (by decide)
        | @cons _ z _ a₂ he₂ rest₂ =>
          rcases bmmGraph_edge_layer he₂ with ⟨hw0, _, _, _⟩ | ⟨_, hz2, hB, _⟩
          · exact absurd (hw1.symm.trans hw0) (by decide)
          · cases rest₂ with
            | nil _ => exact ⟨w.2, hA, hB⟩
            | @cons _ _ _ _ he₃ _ =>
              rcases bmmGraph_edge_layer he₃ with ⟨hz0, _, _, _⟩ | ⟨hz1, _, _, _⟩
              · exact absurd (hz2.symm.trans hz0) (by decide)
              · exact absurd (hz2.symm.trans hz1) (by decide)
      · exact absurd h01 (by simp)

private def castPath {V T : Type*} {G : LabeledDigraph V T} {u₁ u₂ v₁ v₂ : V}
    (hu : u₁ = u₂) (hv : v₁ = v₂) (π : LabeledPath G u₁ v₁) : LabeledPath G u₂ v₂ :=
  hu ▸ hv ▸ π

private theorem trace_castPath {V T : Type*} {G : LabeledDigraph V T} {u₁ u₂ v₁ v₂ : V}
    (hu : u₁ = u₂) (hv : v₁ = v₂) (π : LabeledPath G u₁ v₁) :
    (castPath hu hv π).trace = π.trace := by
  subst hu; subst hv; rfl

private theorem cfrQuery_bmmGraphFin_iff {n : ℕ} (A B : Fin n → Fin n → Bool)
    (u v : Fin 3 × Fin n) :
    cfrQuery (bmmGraphFin A B) (dyckGrammar 1) (finProdFinEquiv u) (finProdFinEquiv v) ↔
      cfrQuery (bmmGraph A B) (dyckGrammar 1) u v := by
  rw [cfrQuery_iff_mem_nonterminalRel, cfrQuery_iff_mem_nonterminalRel,
    mem_nonterminalRel_iff, mem_nonterminalRel_iff]
  have hmap₁ : ∀ {x y : Fin (3 * n)} (π : LabeledPath (bmmGraphFin A B) x y),
      ∃ π' : LabeledPath (bmmGraph A B) (finProdFinEquiv.symm x) (finProdFinEquiv.symm y),
        π'.trace = π.trace := by
    intro x y π
    induction π with
    | nil x => exact ⟨.nil _, by simp⟩
    | @cons x y z a he rest ih =>
      obtain ⟨π', htr⟩ := ih
      have he' : (bmmGraph A B).edgeLabel (finProdFinEquiv.symm x) (finProdFinEquiv.symm y) =
          some a := he
      exact ⟨.cons he' π', by simp [htr]⟩
  have hmap₂ : ∀ {x y : Fin 3 × Fin n} (π : LabeledPath (bmmGraph A B) x y),
      ∃ π' : LabeledPath (bmmGraphFin A B) (finProdFinEquiv x) (finProdFinEquiv y),
        π'.trace = π.trace := by
    intro x y π
    induction π with
    | nil x => exact ⟨.nil _, by simp⟩
    | @cons x y z a he rest ih =>
      obtain ⟨π', htr⟩ := ih
      have he' : (bmmGraphFin A B).edgeLabel (finProdFinEquiv x) (finProdFinEquiv y) = some a := by
        simp only [bmmGraphFin, Equiv.symm_apply_apply]
        exact he
      exact ⟨.cons he' π', by simp [htr]⟩
  constructor
  · rintro ⟨π, hlang⟩
    obtain ⟨π', htr⟩ := hmap₁ π
    refine ⟨castPath (Equiv.symm_apply_apply _ u) (Equiv.symm_apply_apply _ v) π', ?_⟩
    rw [trace_castPath, htr]
    exact hlang
  · rintro ⟨π, hlang⟩
    obtain ⟨π', htr⟩ := hmap₂ π
    exact ⟨π', htr ▸ hlang⟩

/-- **Query-model (`Cslib.FreeM`) reduction from `BMM` to all-pairs `Dyck_1` reachability**:
calls any all-pairs `Dyck_1` reachability query program once on `bmmGraphFin A B` (`3 * n`
vertices) and reads the `(0, i) → (2, k)` block, issuing zero queries of its own. -/
@[expose] def bmmViaDyck1 {Q : Type → Type} {n : ℕ}
    (dyckSolver : LabeledDigraph (Fin (3 * n)) (DyckSymbol 1) →
      FreeM Q (Fin (3 * n) → Fin (3 * n) → Bool))
    (A B : Fin n → Fin n → Bool) : FreeM Q (Fin n → Fin n → Bool) := do
  let R ← dyckSolver (bmmGraphFin A B)
  return fun i k ↦ R (finProdFinEquiv (0, i)) (finProdFinEquiv (2, k))

/-- Exact correctness of `bmmViaDyck1` under any oracle. -/
theorem eval_bmmViaDyck1 {Q : Type → Type} {n : ℕ}
    (oracle : {ι : Type} → Q ι → ι)
    {dyckSolver : LabeledDigraph (Fin (3 * n)) (DyckSymbol 1) →
      FreeM Q (Fin (3 * n) → Fin (3 * n) → Bool)}
    (hsol : ∀ G u v, (dyckSolver G).eval oracle u v = true ↔ cfrQuery G (dyckGrammar 1) u v)
    (A B : Fin n → Fin n → Bool) :
    (bmmViaDyck1 dyckSolver A B).eval oracle = boolMatMul A B := by
  rw [bmmViaDyck1, FreeM.eval_bind, FreeM.eval_pure]
  funext i k
  rw [Bool.eq_iff_iff, hsol, cfrQuery_bmmGraphFin_iff, boolMatMul_iff_dyck1_cfr]

/-- Exact zero-overhead cost preservation of `bmmViaDyck1` under any oracle and cost weight. -/
theorem cost_bmmViaDyck1 {Q : Type → Type} {T : Type} [AddMonoid T] {n : ℕ}
    (oracle : {ι : Type} → Q ι → ι) (weight : {ι : Type} → Q ι → T)
    (dyckSolver : LabeledDigraph (Fin (3 * n)) (DyckSymbol 1) →
      FreeM Q (Fin (3 * n) → Fin (3 * n) → Bool))
    (A B : Fin n → Fin n → Bool) :
    (bmmViaDyck1 dyckSolver A B).cost oracle weight =
      (dyckSolver (bmmGraphFin A B)).cost oracle weight := by
  rw [bmmViaDyck1, FreeM.cost_bind, FreeM.cost_pure, add_zero]

/-! ### Monotone and De Morgan circuit reductions for Theorem 6.1 -/

/-- Operations of the monotone Boolean circuit basis (binary `AND`, binary `OR`, and constants
`false`/`true`, without negation). -/
inductive MonotoneOp where
  /-- Boolean constant `false` or `true`. -/
  | const (value : Bool)
  /-- Binary conjunction (`AND`). -/
  | and
  /-- Binary disjunction (`OR`). -/
  | or
  deriving DecidableEq

/-- The monotone Boolean circuit signature. -/
abbrev monotoneSig : Signature where
  Op := MonotoneOp
  Arity
    | .const _ => 0
    | .and | .or => 2

/-- The standard Boolean semantics of the monotone basis. -/
@[expose] def monotoneInterp : Interpretation monotoneSig Bool
  | .const b, _ => b
  | .and, x => x 0 && x 1
  | .or, x => x 0 || x 1

/-- Encode a pair of `n × n` Boolean matrices `(A, B)` as `2 * (n * n)` bits. -/
@[expose] def encodeBMM {n : ℕ} (A B : Fin n → Fin n → Bool) : Fin (2 * (n * n)) → Bool :=
  fun p ↦
    let q := finProdFinEquiv.symm p
    if q.1 = 0 then encodeMat A q.2 else encodeMat B q.2

/-- Decode `2 * (n * n)` bits into a pair of `n × n` Boolean matrices `(A, B)`. -/
@[expose] def decodeBMM {n : ℕ} (x : Fin (2 * (n * n)) → Bool) :
    (Fin n → Fin n → Bool) × (Fin n → Fin n → Bool) :=
  (decodeMat (fun p ↦ x (finProdFinEquiv (0, p))),
   decodeMat (fun p ↦ x (finProdFinEquiv (1, p))))

/-- Boolean matrix multiplication as a multi-output Boolean function
`Fin (2 * (n * n)) → Bool ↦ Fin (n * n) → Bool`. -/
@[expose] def bmmFn (n : ℕ) : (Fin (2 * (n * n)) → Bool) → Fin (n * n) → Bool :=
  fun x ↦
    let AB := decodeBMM x
    encodeMat (boolMatMul AB.1 AB.2)

/-- Open-parenthesis adjacency bit of an encoded `N`-vertex `Dyck_1` graph. -/
@[expose] def dyck1OpenBit {N : ℕ} (x : Fin (2 * (N * N)) → Bool) (u v : Fin N) : Bool :=
  x (finProdFinEquiv (0, finProdFinEquiv (u, v)))

/-- Close-parenthesis adjacency bit of an encoded `N`-vertex `Dyck_1` graph. -/
@[expose] def dyck1CloseBit {N : ℕ} (x : Fin (2 * (N * N)) → Bool) (u v : Fin N) : Bool :=
  x (finProdFinEquiv (1, finProdFinEquiv (u, v)))

/-- Support of valid single-labeled `N`-vertex `Dyck_1` graph encodings (no directed pair carries
both an open and a close label simultaneously). -/
def ValidDyck1Encoding (N : ℕ) : Set (Fin (2 * (N * N)) → Bool) :=
  { x | ∀ u v : Fin N, ¬ (dyck1OpenBit x u v = true ∧ dyck1CloseBit x u v = true) }

/-- The `LabeledDigraph (Fin N) (DyckSymbol 1)` decoded from a bit vector `x`. -/
@[expose] def dyck1GraphOfBits {N : ℕ} (x : Fin (2 * (N * N)) → Bool) :
    LabeledDigraph (Fin N) (DyckSymbol 1) where
  edgeLabel u v :=
    if dyck1OpenBit x u v = true then some (openParen dyck1Idx)
    else if dyck1CloseBit x u v = true then some (closeParen dyck1Idx)
    else none

/-- All-pairs `Dyck_1` reachability as a multi-output Boolean function on `N`-vertex graphs. -/
noncomputable def dyck1AllPairsFn (N : ℕ) : (Fin (2 * (N * N)) → Bool) → Fin (N * N) → Bool :=
  fun x ↦ by
    classical
    exact encodeMat fun u v ↦ decide (cfrQuery (dyck1GraphOfBits x) (dyckGrammar 1) u v)

/-- Wiring selector mapping `(A, B)` bit-vector indices into the `2 * ((3 * n) * (3 * n))` bit
vector encoding `bmmGraphFin A B`. -/
private def bmmToDyck1Sel (n : ℕ) :
    Fin (2 * ((3 * n) * (3 * n))) → Option (Fin (2 * (n * n))) :=
  fun p ↦
    let q := finProdFinEquiv.symm p
    let uv := finProdFinEquiv.symm q.2
    let u := finProdFinEquiv.symm uv.1
    let v := finProdFinEquiv.symm uv.2
    if q.1 = 0 ∧ u.1 = 0 ∧ v.1 = 1 then
      some (finProdFinEquiv (0, finProdFinEquiv (u.2, v.2)))
    else if q.1 = 1 ∧ u.1 = 1 ∧ v.1 = 2 then
      some (finProdFinEquiv (1, finProdFinEquiv (u.2, v.2)))
    else none

/-- Output projection reading the `(0, i) → (2, k)` block from an all-pairs `(3 * n) × (3 * n)`
reachability table. -/
private def bmmReadOutSel (n : ℕ) : Fin (n * n) → Fin ((3 * n) * (3 * n)) :=
  fun p ↦
    let ik := finProdFinEquiv.symm p
    finProdFinEquiv (finProdFinEquiv ((0 : Fin 3), ik.1), finProdFinEquiv ((2 : Fin 3), ik.2))

private def bmmEncodeBitFn (n : ℕ) (x : Fin (2 * (n * n)) → Bool) :
    Fin (2 * ((3 * n) * (3 * n))) → Bool :=
  fun o ↦ match bmmToDyck1Sel n o with
    | some i => x i
    | none => false

private theorem bmmEncodeBitFn_mem_valid (n : ℕ) (x : Fin (2 * (n * n)) → Bool) :
    bmmEncodeBitFn n x ∈ ValidDyck1Encoding (3 * n) := by
  intro u v ⟨ho, hc⟩
  unfold dyck1OpenBit bmmEncodeBitFn bmmToDyck1Sel at ho
  unfold dyck1CloseBit bmmEncodeBitFn bmmToDyck1Sel at hc
  simp only [Equiv.symm_apply_apply] at ho hc
  split_ifs at ho with h1 h2
  · split_ifs at hc with h3 h4
    · exact absurd h3.1 (by decide)
    · exact absurd (h1.2.1.symm.trans h4.2.1) (by decide)
  · exact absurd h2.1 (by decide)

private theorem dyck1GraphOfBits_bmmEncodeBitFn (n : ℕ) (x : Fin (2 * (n * n)) → Bool) :
    dyck1GraphOfBits (bmmEncodeBitFn n x) = bmmGraphFin (decodeBMM x).1 (decodeBMM x).2 := by
  ext u v
  unfold dyck1GraphOfBits dyck1OpenBit dyck1CloseBit bmmEncodeBitFn bmmToDyck1Sel
    bmmGraphFin bmmGraph decodeBMM decodeMat
  simp only [Equiv.symm_apply_apply]
  set u' := finProdFinEquiv.symm u
  set v' := finProdFinEquiv.symm v
  by_cases h01 : u'.1 = 0 ∧ v'.1 = 1
  · simp [h01]
  · by_cases h12 : u'.1 = 1 ∧ v'.1 = 2
    · simp [h12]
    · have hnot01 : ¬ (u'.1 = 0 ∧ v'.1 = 1 ∧
          x (finProdFinEquiv (0, finProdFinEquiv (u'.2, v'.2))) = true) :=
        fun h ↦ h01 ⟨h.1, h.2.1⟩
      have hnot12 : ¬ (u'.1 = 1 ∧ v'.1 = 2 ∧
          x (finProdFinEquiv (1, finProdFinEquiv (u'.2, v'.2))) = true) :=
        fun h ↦ h12 ⟨h.1, h.2.1⟩
      simp [h01, h12, hnot01, hnot12]

private theorem bmmFn_eq_comp_dyck1 (n : ℕ) (x : Fin (2 * (n * n)) → Bool) :
    bmmFn n x = dyck1AllPairsFn (3 * n) (bmmEncodeBitFn n x) ∘ bmmReadOutSel n := by
  classical
  funext p
  unfold bmmFn dyck1AllPairsFn bmmReadOutSel encodeMat
  dsimp only [Function.comp_apply]
  rw [Equiv.symm_apply_apply, dyck1GraphOfBits_bmmEncodeBitFn]
  set ik := finProdFinEquiv.symm p
  rw [Bool.eq_iff_iff, decide_eq_true_iff, cfrQuery_bmmGraphFin_iff, boolMatMul_iff_dyck1_cfr]

/-- **Monotone circuit reduction (`BMM ≤ Dyck_1 + 1`)**: any monotone circuit computing all-pairs
`Dyck_1` reachability on valid `(3 * n)`-vertex graph encodings yields a monotone circuit computing
`n × n` `BMM` with at most `1` additional gate. -/
theorem bmm_monotone_circuit_le_dyck1 {n : ℕ}
    (c : Circuit monotoneSig (2 * ((3 * n) * (3 * n))) ((3 * n) * (3 * n)))
    (hc : c.ComputesOn monotoneInterp (ValidDyck1Encoding (3 * n)) (dyck1AllPairsFn (3 * n))) :
    ∃ cB : Circuit monotoneSig (2 * (n * n)) (n * n),
      cB.Computes monotoneInterp (bmmFn n) ∧ cB.size = c.size + 1 := by
  let enc : Circuit monotoneSig (2 * (n * n)) (2 * ((3 * n) * (3 * n))) :=
    optWireCircuit (σ := monotoneSig) (MonotoneOp.const false) rfl
      (2 * (n * n)) (2 * ((3 * n) * (3 * n))) (bmmToDyck1Sel n)
  refine ⟨(c.comapOutputs (bmmReadOutSel n)).comp enc, fun x ↦ ?_,
    by simp [enc, optWireCircuit]; omega⟩
  rw [Circuit.eval_comp, Circuit.eval_comapOutputs]
  have henc : enc.eval monotoneInterp x = bmmEncodeBitFn n x := by
    funext o
    dsimp only [enc, bmmEncodeBitFn]
    rw [eval_optWireCircuit (I := monotoneInterp) (MonotoneOp.const false) rfl
      (fun _ ↦ rfl) _ _ (bmmToDyck1Sel n) x o]
    cases bmmToDyck1Sel n o <;> rfl
  rw [henc, hc (bmmEncodeBitFn_mem_valid n x), bmmFn_eq_comp_dyck1]

/-- **De Morgan circuit complexity inequality (`Cslib.Circuits.complexity`)**: for every `n`,
the exact Boolean circuit complexity of `n × n` `BMM` is at most `1` plus the circuit complexity
of all-pairs `Dyck_1` reachability on valid `(3 * n)`-vertex graph encodings. -/
theorem bmm_boolean_complexity_le_dyck1 (n : ℕ) :
    Cslib.Circuits.complexity Boolean.interpretation (bmmFn n) ≤
      Cslib.Circuits.complexityOn Boolean.interpretation
        (ValidDyck1Encoding (3 * n)) (dyck1AllPairsFn (3 * n)) + 1 := by
  obtain ⟨c, hc, hsz⟩ :=
    Cslib.Circuits.exists_computesOn_size_eq_complexityOn (I := Boolean.interpretation)
      (S := ValidDyck1Encoding (3 * n)) (f := dyck1AllPairsFn (3 * n))
  let enc : Circuit Boolean.signature (2 * (n * n)) (2 * ((3 * n) * (3 * n))) :=
    optWireCircuit (σ := Boolean.signature) (Boolean.Op.const false) rfl
      (2 * (n * n)) (2 * ((3 * n) * (3 * n))) (bmmToDyck1Sel n)
  have hcomp : ((c.comapOutputs (bmmReadOutSel n)).comp enc).Computes
      Boolean.interpretation (bmmFn n) := by
    intro x
    rw [Circuit.eval_comp, Circuit.eval_comapOutputs]
    have henc : enc.eval Boolean.interpretation x = bmmEncodeBitFn n x := by
      funext o
      dsimp only [enc, bmmEncodeBitFn]
      rw [eval_optWireCircuit (I := Boolean.interpretation) (Boolean.Op.const false) rfl
        (fun _ ↦ rfl) _ _ (bmmToDyck1Sel n) x o]
      cases bmmToDyck1Sel n o <;> rfl
    rw [henc, hc (bmmEncodeBitFn_mem_valid n x), bmmFn_eq_comp_dyck1]
  have hle := Cslib.Circuits.complexity_le_of_computes _ hcomp
  simp only [Circuit.size_comp, Circuit.comapOutputs_size, enc, optWireCircuit] at hle
  omega

/-! #### Monotone circuit existence (non-vacuity of `CombinatorialBMMConjecture` & Theorem 6.1) -/

private def monoConstCircuit (b : Bool) (m : ℕ) : Circuit monotoneSig m 1 where
  size := 1
  program := .gate .empty ⟨.const b, Fin.elim0⟩
  outputs := fun _ ↦ .gate ⟨0, Nat.zero_lt_one⟩

private theorem eval_monoConstCircuit (b : Bool) (m : ℕ) (x : Fin m → Bool) :
    (monoConstCircuit b m).eval monotoneInterp x = single (fun _ ↦ b) x := by
  funext i
  change Program.eval (Program.gate Program.empty _) monotoneInterp x (Fin.last 0) = b
  rw [Program.eval_gate_last]
  rfl

private def monoBinCircuit (op : MonotoneOp) (h2 : monotoneSig.Arity op = 2) :
    Circuit monotoneSig 2 1 where
  size := 1
  program := .gate .empty ⟨op, fun j ↦ .input ⟨j.1, by omega⟩⟩
  outputs := fun _ ↦ .gate ⟨0, Nat.zero_lt_one⟩

private theorem eval_monoAndCircuit (x : Fin 2 → Bool) :
    (monoBinCircuit .and rfl).eval monotoneInterp x 0 = (x 0 && x 1) := by
  change Program.eval (Program.gate Program.empty _) monotoneInterp x (Fin.last 0) = _
  rw [Program.eval_gate_last]
  rfl

private theorem eval_monoOrCircuit (x : Fin 2 → Bool) :
    (monoBinCircuit .or rfl).eval monotoneInterp x 0 = (x 0 || x 1) := by
  change Program.eval (Program.gate Program.empty _) monotoneInterp x (Fin.last 0) = _
  rw [Program.eval_gate_last]
  rfl

private theorem exists_monotone_conj {m : ℕ} (l : List (Fin m)) :
    ∃ c : Circuit monotoneSig m 1,
      c.Computes monotoneInterp (single fun x ↦ decide (∀ i ∈ l, x i = true)) := by
  induction l with
  | nil =>
    refine ⟨monoConstCircuit true m, fun x ↦ ?_⟩
    rw [eval_monoConstCircuit]; funext _; simp
  | cons i rest ih =>
    obtain ⟨c, hc⟩ := ih
    let wi : Circuit monotoneSig m 1 := Circuit.wiring monotoneSig (fun _ ↦ i)
    refine ⟨(monoBinCircuit .and rfl).comp (wi.append c), fun x ↦ ?_⟩
    funext o
    have ho : o = 0 := Subsingleton.elim o 0
    subst ho
    rw [Circuit.eval_comp, eval_monoAndCircuit, Circuit.eval_append]
    have h0 : Fin.append (wi.eval monotoneInterp x) (c.eval monotoneInterp x) 0 = x i := rfl
    have h1 : Fin.append (wi.eval monotoneInterp x) (c.eval monotoneInterp x) 1 =
        decide (∀ j ∈ rest, x j = true) := by
      have : (1 : Fin (1 + 1)) = Fin.natAdd 1 0 := rfl
      rw [this, Fin.append_right, hc x]; rfl
    rw [h0, h1, single_apply, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_iff, List.mem_cons, forall_eq_or_imp]

private theorem exists_monotone_disj {m : ℕ} (L : List (List (Fin m))) :
    ∃ c : Circuit monotoneSig m 1,
      c.Computes monotoneInterp (single fun x ↦ decide (∃ l ∈ L, ∀ i ∈ l, x i = true)) := by
  induction L with
  | nil =>
    refine ⟨monoConstCircuit false m, fun x ↦ ?_⟩
    rw [eval_monoConstCircuit]; funext _; simp
  | cons l rest ih =>
    obtain ⟨cl, hcl⟩ := exists_monotone_conj l
    obtain ⟨cr, hcr⟩ := ih
    refine ⟨(monoBinCircuit .or rfl).comp (cl.append cr), fun x ↦ ?_⟩
    funext o
    have ho : o = 0 := Subsingleton.elim o 0
    subst ho
    rw [Circuit.eval_comp, eval_monoOrCircuit, Circuit.eval_append]
    have h0 : Fin.append (cl.eval monotoneInterp x) (cr.eval monotoneInterp x) 0 =
        decide (∀ i ∈ l, x i = true) := by
      have : (0 : Fin (1 + 1)) = Fin.castAdd 1 0 := rfl
      rw [this, Fin.append_left, hcl x]; rfl
    have h1 : Fin.append (cl.eval monotoneInterp x) (cr.eval monotoneInterp x) 1 =
        decide (∃ l' ∈ rest, ∀ i ∈ l', x i = true) := by
      have : (1 : Fin (1 + 1)) = Fin.natAdd 1 0 := rfl
      rw [this, Fin.append_right, hcr x]; rfl
    rw [h0, h1, single_apply, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_iff, List.mem_cons, exists_eq_or_imp]

private theorem exists_monotone_circuit_single {m : ℕ} (f : (Fin m → Bool) → Bool)
    (hmono : ∀ x y : Fin m → Bool, (∀ i, x i = true → y i = true) → f x = true → f y = true) :
    ∃ c : Circuit monotoneSig m 1, c.Computes monotoneInterp (single f) := by
  let supp : Finset (Fin m → Bool) := Finset.univ.filter fun a ↦ f a = true
  let L : List (List (Fin m)) := supp.toList.map fun a ↦ (List.finRange m).filter (fun i ↦ a i)
  obtain ⟨c, hc⟩ := exists_monotone_disj L
  refine ⟨c, fun x ↦ ?_⟩
  rw [hc x]
  funext o
  rw [single_apply, single_apply, Bool.eq_iff_iff, decide_eq_true_iff]
  constructor
  · rintro ⟨l, hl, hall⟩
    obtain ⟨a, ha_mem, rfl⟩ := List.mem_map.mp hl
    have hfa : f a = true := (Finset.mem_filter.mp (Finset.mem_toList.mp ha_mem)).2
    exact hmono a x (fun i hai ↦ hall i (List.mem_filter.mpr ⟨List.mem_finRange i, hai⟩)) hfa
  · intro hfx
    refine ⟨(List.finRange m).filter (fun i ↦ x i), List.mem_map.mpr
      ⟨x, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hfx⟩), rfl⟩, ?_⟩
    intro i hi
    exact (List.mem_filter.mp hi).2

private theorem exists_monotone_circuit_multi {m : ℕ} :
    ∀ {p : ℕ} (f : (Fin m → Bool) → Fin p → Bool),
      (∀ o (x y : Fin m → Bool), (∀ i, x i = true → y i = true) → f x o = true → f y o = true) →
      ∃ c : Circuit monotoneSig m p, c.Computes monotoneInterp f
  | 0, _, _ => ⟨Circuit.wiring monotoneSig Fin.elim0, fun _ ↦ funext fun i ↦ i.elim0⟩
  | p + 1, f, hmono => by
    obtain ⟨c, hc⟩ := exists_monotone_circuit_multi (fun x ↦ f x ∘ Fin.castSucc)
      (fun o x y hxy hfx ↦ hmono (Fin.castSucc o) x y hxy hfx)
    obtain ⟨d, hd⟩ := exists_monotone_circuit_single (fun x ↦ f x (Fin.last p))
      (fun x y hxy hfx ↦ hmono (Fin.last p) x y hxy hfx)
    refine ⟨c.append d, fun x ↦ ?_⟩
    rw [Circuit.eval_append, hc x, hd x, Fin.append_right_eq_snoc]
    exact Fin.snoc_init_self (f x)

/-- Monotone multigraph `Dyck_1` reachability relation agreeing with `cfrQuery (dyck1GraphOfBits x)`
on `ValidDyck1Encoding N`. -/
private inductive Dyck1MultiReach {N : ℕ} (openAdj closeAdj : Fin N → Fin N → Bool) :
    Fin N → Fin N → Prop
  | refl (u : Fin N) : Dyck1MultiReach openAdj closeAdj u u
  | trans {u v w : Fin N} :
      Dyck1MultiReach openAdj closeAdj u v → Dyck1MultiReach openAdj closeAdj v w →
      Dyck1MultiReach openAdj closeAdj u w
  | wrap {u v w z : Fin N} :
      openAdj u v = true → Dyck1MultiReach openAdj closeAdj v w → closeAdj w z = true →
      Dyck1MultiReach openAdj closeAdj u z

private theorem dyck1MultiReach_mono {N : ℕ}
    {o₁ c₁ o₂ c₂ : Fin N → Fin N → Bool}
    (ho : ∀ u v, o₁ u v = true → o₂ u v = true)
    (hc : ∀ u v, c₁ u v = true → c₂ u v = true)
    {u v : Fin N} (h : Dyck1MultiReach o₁ c₁ u v) :
    Dyck1MultiReach o₂ c₂ u v := by
  induction h with
  | refl u => exact .refl u
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | wrap h1 _ h2 ih => exact .wrap (ho _ _ h1) ih (hc _ _ h2)

private theorem eq_of_derivesIn_zero_lb {T : Type*} {g : ContextFreeGrammar T}
    {u v : List (Symbol T g.NT)} (h : DerivesIn g 0 u v) : u = v := by
  cases h; rfl

private theorem dyck1_derives_to_multiReach {N : ℕ} {x : Fin (2 * (N * N)) → Bool}
    (hval : x ∈ ValidDyck1Encoding N) :
    ∀ (steps : ℕ) (u v : Fin N) (π : LabeledPath (dyck1GraphOfBits x) u v),
      DerivesIn (dyckGrammar 1) steps [.nonterminal ()] (π.trace.map .terminal) →
      Dyck1MultiReach (dyck1OpenBit x) (dyck1CloseBit x) u v
  | 0, _, _, π, hk => by
    exfalso
    have heq := eq_of_derivesIn_zero_lb hk
    cases htr : π.trace <;> simp [htr] at heq
  | steps + 1, u, v, π, hk => by
    cases hk with
    | head hp hrest =>
      obtain ⟨r, hr_mem, -, hr_out⟩ := ContextFreeGrammar.produces_nonterminal_iff.mp hp
      subst hr_out
      rcases (mem_dyckGrammar_rules_iff 1 r).mp hr_mem with rfl | rfl | ⟨i, rfl⟩
      · have hmap := (ContextFreeGrammar.derives_map_terminal_iff (w := [])).mp hrest.to_derives
        have htr : π.trace = [] :=
          List.map_injective_iff.mpr (fun _ _ h ↦ Symbol.terminal.inj h) hmap
        obtain rfl := LabeledPath.eq_of_trace_nil π htr
        exact .refl u
      · have hrest' : DerivesIn (dyckGrammar 1) steps
            ([.nonterminal ()] ++ [.nonterminal ()]) (π.trace.map .terminal) := hrest
        obtain ⟨k₁, k₂, s₁, s₂, hkk, hs₁, hs₂, h12⟩ := DerivesIn.append_split hrest'
        obtain ⟨w₁, w₂, htr, hw₁, hw₂⟩ := List.map_eq_append_iff.mp h12
        obtain ⟨m, π₁, π₂, htr₁, htr₂, -⟩ := LabeledPath.split_of_trace_append π htr
        have hk₁ : k₁ < steps + 1 := by omega
        have hk₂ : k₂ < steps + 1 := by omega
        exact .trans (dyck1_derives_to_multiReach hval k₁ u m π₁ (htr₁.symm ▸ hw₁ ▸ hs₁))
          (dyck1_derives_to_multiReach hval k₂ m v π₂ (htr₂.symm ▸ hw₂ ▸ hs₂))
      · have hi : i = dyck1Idx := Subsingleton.elim i dyck1Idx
        subst hi
        have hrest' : DerivesIn (dyckGrammar 1) steps
            ([.terminal (openParen dyck1Idx)] ++
              ([.nonterminal ()] ++ [.terminal (closeParen dyck1Idx)]))
            (π.trace.map .terminal) := hrest
        obtain ⟨k₁, k₂, s₁, s₂, hkk, hs₁, hs₂, h12⟩ := DerivesIn.append_split hrest'
        have hs₁_eq : s₁ = [.terminal (openParen dyck1Idx)] :=
          (ContextFreeGrammar.derives_map_terminal_iff (w := [openParen dyck1Idx])).mp
            hs₁.to_derives
        subst hs₁_eq
        obtain ⟨k₂₁, k₂₂, s₂₁, s₂₂, hkk₂, hs₂₁, hs₂₂, h212⟩ := DerivesIn.append_split hs₂
        have hs₂₂_eq : s₂₂ = [.terminal (closeParen dyck1Idx)] :=
          (ContextFreeGrammar.derives_map_terminal_iff (w := [closeParen dyck1Idx])).mp
            hs₂₂.to_derives
        subst hs₂₂_eq
        rw [h212] at h12
        obtain ⟨w₁, w₂, htr, hw₁, hw₂⟩ := List.map_eq_append_iff.mp h12
        have hw₁_eq : w₁ = [openParen dyck1Idx] :=
          List.map_injective_iff.mpr (fun _ _ h ↦ Symbol.terminal.inj h) hw₁
        subst hw₁_eq
        obtain ⟨w_mid, w₃, hw₂_eq, hw_mid, hw₃⟩ := List.map_eq_append_iff.mp hw₂
        have hw₃_eq : w₃ = [closeParen dyck1Idx] :=
          List.map_injective_iff.mpr (fun _ _ h ↦ Symbol.terminal.inj h) hw₃
        subst hw₃_eq hw₂_eq
        simp only [List.singleton_append] at htr
        obtain ⟨w₁, he₁, π₁, htr₁, -⟩ := LabeledPath.split_head_of_trace_cons π htr
        obtain ⟨w₂, ⟨π_mid, htr_mid, -⟩, he₂⟩ := LabeledPath.split_last_of_trace_concat π₁ htr₁
        have ho₁ : dyck1OpenBit x u w₁ = true := by
          dsimp only [dyck1GraphOfBits] at he₁
          split_ifs at he₁ with h1 h2
          · exact h1
          · exact absurd (Option.some.inj he₁) (by decide)
        have hc₂ : dyck1CloseBit x w₂ v = true := by
          dsimp only [dyck1GraphOfBits] at he₂
          split_ifs at he₂ with h1 h2
          · exact absurd (Option.some.inj he₂) (by decide)
          · exact h2
        have hkmid : k₂₁ < steps + 1 := by omega
        exact .wrap ho₁
          (dyck1_derives_to_multiReach hval k₂₁ w₁ w₂ π_mid (htr_mid.symm ▸ hw_mid ▸ hs₂₁)) hc₂
termination_by steps => steps

private theorem dyck1MultiReach_iff_cfrQuery {N : ℕ} {x : Fin (2 * (N * N)) → Bool}
    (hval : x ∈ ValidDyck1Encoding N) (u v : Fin N) :
    Dyck1MultiReach (dyck1OpenBit x) (dyck1CloseBit x) u v ↔
      cfrQuery (dyck1GraphOfBits x) (dyckGrammar 1) u v := by
  rw [cfrQuery_iff_mem_nonterminalRel, mem_nonterminalRel_iff]
  constructor
  · intro h
    induction h with
    | refl a =>
      refine ⟨.nil a, (mem_nonterminalLanguage_iff _ _ _).mpr ?_⟩
      rw [LabeledPath.trace_nil]
      exact ContextFreeGrammar.Produces.single (ContextFreeGrammar.produces_nonterminal_iff.mpr
        ⟨⟨(), []⟩, (mem_dyckGrammar_rules_iff 1 _).mpr (Or.inl rfl), rfl, rfl⟩)
    | trans _ _ ih₁ ih₂ =>
      obtain ⟨π₁, h₁⟩ := ih₁
      obtain ⟨π₂, h₂⟩ := ih₂
      refine ⟨π₁.append π₂, (mem_nonterminalLanguage_iff _ _ _).mpr ?_⟩
      rw [LabeledPath.trace_append, List.map_append]
      have hprod : (dyckGrammar 1).Produces [.nonterminal ()]
          ([.nonterminal ()] ++ [.nonterminal ()]) :=
        ContextFreeGrammar.produces_nonterminal_iff.mpr
          ⟨_, (mem_dyckGrammar_rules_iff 1 _).mpr (Or.inr (Or.inl rfl)), rfl, rfl⟩
      exact hprod.trans_derives (ContextFreeGrammar.Derives.append
        ((mem_nonterminalLanguage_iff _ _ _).mp h₁) ((mem_nonterminalLanguage_iff _ _ _).mp h₂))
    | @wrap a b c d ho _ hc ih =>
      obtain ⟨π, hlang⟩ := ih
      have he₁ : (dyck1GraphOfBits x).edgeLabel a b = some (openParen dyck1Idx) := by
        simp [dyck1GraphOfBits, ho]
      have he₂ : (dyck1GraphOfBits x).edgeLabel c d = some (closeParen dyck1Idx) := by
        have hno : dyck1OpenBit x c d ≠ true := fun h' ↦ hval c d ⟨h', hc⟩
        simp [dyck1GraphOfBits, hno, hc]
      refine ⟨(LabeledPath.cons he₁ π).snoc he₂, (mem_nonterminalLanguage_iff _ _ _).mpr ?_⟩
      rw [LabeledPath.trace_snoc, LabeledPath.trace_cons]
      have hprod : (dyckGrammar 1).Produces [.nonterminal ()]
          ([.terminal (openParen dyck1Idx)] ++
            ([.nonterminal ()] ++ [.terminal (closeParen dyck1Idx)])) :=
        ContextFreeGrammar.produces_nonterminal_iff.mpr
          ⟨_, (mem_dyckGrammar_rules_iff 1 _).mpr (Or.inr (Or.inr ⟨dyck1Idx, rfl⟩)), rfl, rfl⟩
      have hmap : ((openParen dyck1Idx :: π.trace) ++ [closeParen dyck1Idx]).map
          (Symbol.terminal (N := (dyckGrammar 1).NT)) =
          [.terminal (openParen dyck1Idx)] ++
            (π.trace.map .terminal ++ [.terminal (closeParen dyck1Idx)]) := by simp
      rw [hmap]
      exact hprod.trans_derives (ContextFreeGrammar.Derives.append (.refl _)
        (ContextFreeGrammar.Derives.append
          ((mem_nonterminalLanguage_iff _ _ _).mp hlang) (.refl _)))
  · rintro ⟨π, hlang⟩
    obtain ⟨steps, hsteps⟩ := DerivesIn.of_derives ((mem_nonterminalLanguage_iff _ _ _).mp hlang)
    exact dyck1_derives_to_multiReach hval steps u v π hsteps

/-- **Non-vacuity of monotone circuits for `dyck1AllPairsFn`**: for every `N : ℕ`, there exists a
monotone Boolean circuit computing `dyck1AllPairsFn N` on `ValidDyck1Encoding N`. -/
theorem exists_monotone_circuit_dyck1 (N : ℕ) :
    ∃ c : Circuit monotoneSig (2 * (N * N)) (N * N),
      c.ComputesOn monotoneInterp (ValidDyck1Encoding N) (dyck1AllPairsFn N) := by
  classical
  let f : (Fin (2 * (N * N)) → Bool) → Fin (N * N) → Bool := fun x ↦
    encodeMat fun u v ↦ decide (Dyck1MultiReach (dyck1OpenBit x) (dyck1CloseBit x) u v)
  obtain ⟨c, hc⟩ := exists_monotone_circuit_multi f fun o x y hxy hfx ↦ by
    unfold f encodeMat at hfx ⊢
    rw [decide_eq_true_iff] at hfx ⊢
    exact dyck1MultiReach_mono (fun u v h ↦ hxy _ h) (fun u v h ↦ hxy _ h) hfx
  refine ⟨c, fun x hx ↦ ?_⟩
  rw [hc x]
  funext p
  unfold f dyck1AllPairsFn encodeMat
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  exact dyck1MultiReach_iff_cfrQuery hx _ _

/-- **Non-vacuity of monotone circuits for `bmmFn`**: for every `n : ℕ`, there exists a monotone
Boolean circuit computing `bmmFn n`. -/
theorem exists_monotone_circuit_bmm (n : ℕ) :
    ∃ c : Circuit monotoneSig (2 * (n * n)) (n * n),
      c.Computes monotoneInterp (bmmFn n) := by
  obtain ⟨c, hc⟩ := exists_monotone_circuit_dyck1 (3 * n)
  obtain ⟨cB, hcB, _⟩ := bmm_monotone_circuit_le_dyck1 c hc
  exact ⟨cB, hcB⟩

/-- **Combinatorial BMM Conjecture** (monotone circuit formulation, explicitly stated as a `Prop`
hypothesis — not a kernel axiom): for every `ε > 0` and constant `C`, there is `n ≥ 1` such that
every monotone Boolean circuit computing `n × n` Boolean matrix multiplication has size strictly
exceeding `C · n^(3 - ε)`. -/
def CombinatorialBMMConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ C : ℝ, ∃ n : ℕ, 1 ≤ n ∧
    ∀ c : Circuit monotoneSig (2 * (n * n)) (n * n),
      c.Computes monotoneInterp (bmmFn n) → C * (n : ℝ) ^ (3 - ε) < (c.size : ℝ)

/-- **Theorem 6.1 (`main.tex:720-725`)**: Conditional cubic barrier for `Dyck_1` (hence general
CFL) reachability. Under `CombinatorialBMMConjecture`, for every `ε > 0` and every `C : ℝ`, there
exists `N ≥ 1` such that every monotone Boolean circuit computing all-pairs `Dyck_1` reachability
on valid `N`-vertex graph encodings has size strictly exceeding `C · N^(3 - ε)`. -/
theorem conditional_cubic_barrier_dyck1 (hBMM : CombinatorialBMMConjecture) :
    ∀ ε : ℝ, 0 < ε → ∀ C : ℝ, ∃ N : ℕ, 1 ≤ N ∧
      ∀ c : Circuit monotoneSig (2 * (N * N)) (N * N),
        c.ComputesOn monotoneInterp (ValidDyck1Encoding N) (dyck1AllPairsFn N) →
        C * (N : ℝ) ^ (3 - ε) < (c.size : ℝ) := by
  intro ε hε C
  set ε' : ℝ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
  have hε'_le : ε' ≤ ε := min_le_left ε 1
  have hε'_le1 : ε' ≤ 1 := min_le_right ε 1
  set C' : ℝ := max C 0 * (3 : ℝ) ^ (3 - ε') + 1
  obtain ⟨n, hn, hlb⟩ := hBMM ε' hε'_pos C'
  refine ⟨3 * n, by omega, fun c hc ↦ ?_⟩
  obtain ⟨cB, hcB, hszB⟩ := bmm_monotone_circuit_le_dyck1 c hc
  have hstrict : C' * (n : ℝ) ^ (3 - ε') < (cB.size : ℝ) := hlb cB hcB
  have hsz_cast : (cB.size : ℝ) = (c.size : ℝ) + 1 := by exact_mod_cast hszB
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn1
  have h3n1 : (1 : ℝ) ≤ (3 * n : ℝ) := by linarith
  have hpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (3 - ε') := Real.one_le_rpow hn1 (by linarith)
  have hpow_mono : ((3 * n : ℕ) : ℝ) ^ (3 - ε) ≤ ((3 * n : ℕ) : ℝ) ^ (3 - ε') := by
    apply Real.rpow_le_rpow_of_exponent_le (by push_cast; linarith) (by linarith)
  have hpow_mul : ((3 * n : ℕ) : ℝ) ^ (3 - ε') = (3 : ℝ) ^ (3 - ε') * (n : ℝ) ^ (3 - ε') := by
    push_cast
    exact Real.mul_rpow (by positivity) (le_of_lt hn_pos)
  have hC_le : C ≤ max C 0 := le_max_left C 0
  have hC0 : 0 ≤ max C 0 := le_max_right C 0
  have h3n_nonneg : 0 ≤ ((3 * n : ℕ) : ℝ) ^ (3 - ε) := by positivity
  have h1 : C * ((3 * n : ℕ) : ℝ) ^ (3 - ε) ≤ max C 0 * ((3 * n : ℕ) : ℝ) ^ (3 - ε') :=
    calc C * ((3 * n : ℕ) : ℝ) ^ (3 - ε)
        ≤ max C 0 * ((3 * n : ℕ) : ℝ) ^ (3 - ε) := mul_le_mul_of_nonneg_right hC_le h3n_nonneg
      _ ≤ max C 0 * ((3 * n : ℕ) : ℝ) ^ (3 - ε') := mul_le_mul_of_nonneg_left hpow_mono hC0
  have h2 : max C 0 * ((3 * n : ℕ) : ℝ) ^ (3 - ε') + 1 ≤ C' * (n : ℝ) ^ (3 - ε') := by
    rw [hpow_mul]
    dsimp only [C']
    nlinarith
  linarith

/-! ### Theorem 6.2: `OMv` → Fully Dynamic Directed Transitive Closure -/

/-- Boolean matrix-vector product `(M · v)_i = ∃ j, M i j ∧ v j`. -/
@[expose] def boolMatVecMul {n : ℕ} (M : Fin n → Fin n → Bool) (v : Fin n → Bool) :
    Fin n → Bool :=
  fun i ↦ decide (∃ j : Fin n, M i j = true ∧ v j = true)

/-- Directed reachability (reflexive-transitive closure) in an unweighted directed graph. -/
def DirReach {V : Type*} (adj : V → V → Bool) : V → V → Prop :=
  Relation.ReflTransGen fun u v ↦ adj u v = true

/-- Single-edge update setting directed edge `(u, v)` to `b`. -/
@[expose] def setDirEdge {N : ℕ} (adj : Fin N → Fin N → Bool) (u v : Fin N) (b : Bool) :
    Fin N → Fin N → Bool :=
  fun x y ↦ if x = u ∧ y = v then b else adj x y

/-- Source vertex `0` in the `(2 * n + 1)`-vertex `OMv` reachability graph. -/
@[expose] def omvSrc (n : ℕ) : Fin (2 * n + 1) := ⟨0, Nat.succ_pos _⟩

/-- Middle-layer vertex `j + 1` (`j : Fin n`) in the `(2 * n + 1)`-vertex `OMv` graph. -/
@[expose] def omvMid {n : ℕ} (j : Fin n) : Fin (2 * n + 1) := ⟨j.1 + 1, by omega⟩

/-- Output-layer vertex `n + 1 + i` (`i : Fin n`) in the `(2 * n + 1)`-vertex `OMv` graph. -/
@[expose] def omvOut {n : ℕ} (i : Fin n) : Fin (2 * n + 1) := ⟨n + 1 + i.1, by omega⟩

/-- Adjacency matrix of the `(2 * n + 1)`-vertex `OMv` reduction graph `omvGraphAdj M v`:
- `omvSrc n → omvMid j` iff `v j = true`;
- `omvMid j → omvOut i` iff `M i j = true`. -/
@[expose] def omvGraphAdj {n : ℕ} (M : Fin n → Fin n → Bool) (v : Fin n → Bool)
    (x y : Fin (2 * n + 1)) : Bool :=
  if _ : x.1 = 0 then
    if hy : 1 ≤ y.1 ∧ y.1 ≤ n then v ⟨y.1 - 1, by omega⟩ else false
  else if _ : 1 ≤ x.1 ∧ x.1 ≤ n then
    if hy : n + 1 ≤ y.1 then M ⟨y.1 - (n + 1), by omega⟩ ⟨x.1 - 1, by omega⟩ else false
  else false

private theorem omvGraphAdj_src_mid {n : ℕ} (M : Fin n → Fin n → Bool) (v : Fin n → Bool)
    (j : Fin n) : omvGraphAdj M v (omvSrc n) (omvMid j) = v j := by
  have hj := j.2
  simp [omvGraphAdj, omvSrc, omvMid, show 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ n by omega]

private theorem omvGraphAdj_mid_out {n : ℕ} (M : Fin n → Fin n → Bool) (v : Fin n → Bool)
    (j i : Fin n) : omvGraphAdj M v (omvMid j) (omvOut i) = M i j := by
  have hj := j.2
  have hi := i.2
  have h2 : 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ n := by omega
  have h3 : n + 1 ≤ n + 1 + i.1 := by omega
  simp [omvGraphAdj, omvMid, omvOut, h2, h3]

private theorem omvGraphAdj_edge_cases {n : ℕ} {M : Fin n → Fin n → Bool} {v : Fin n → Bool}
    {x y : Fin (2 * n + 1)} (h : omvGraphAdj M v x y = true) :
    (x = omvSrc n ∧ ∃ j : Fin n, y = omvMid j ∧ v j = true) ∨
    (∃ j i : Fin n, x = omvMid j ∧ y = omvOut i ∧ M i j = true) := by
  unfold omvGraphAdj at h
  split_ifs at h with hx0 hy1 hx1 hy2
  · exact Or.inl ⟨Fin.ext hx0, ⟨y.1 - 1, by omega⟩, Fin.ext (by dsimp [omvMid]; omega), h⟩
  · exact Or.inr ⟨⟨x.1 - 1, by omega⟩, ⟨y.1 - (n + 1), by omega⟩,
      Fin.ext (by dsimp [omvMid]; omega), Fin.ext (by dsimp [omvOut]; omega), h⟩

/-- **Exact unconditional `OMv`-to-directed-reachability reduction**: for every `n`, `M`, `v`,
and `i : Fin n`, `(M · v)_i = true` iff `omvOut i` is reachable from `omvSrc n` in
`omvGraphAdj M v`. -/
theorem boolMatVecMul_iff_dirReach {n : ℕ} (M : Fin n → Fin n → Bool) (v : Fin n → Bool)
    (i : Fin n) :
    boolMatVecMul M v i = true ↔ DirReach (omvGraphAdj M v) (omvSrc n) (omvOut i) := by
  unfold boolMatVecMul DirReach
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨j, hM, hv⟩
    exact Relation.ReflTransGen.head (by rw [omvGraphAdj_src_mid]; exact hv)
      (Relation.ReflTransGen.single (by rw [omvGraphAdj_mid_out]; exact hM))
  · intro hreach
    rcases Relation.ReflTransGen.cases_head hreach with heq | ⟨b, hab, hbc⟩
    · have h := congrArg Fin.val heq; dsimp [omvSrc, omvOut] at h; omega
    · rcases omvGraphAdj_edge_cases hab with ⟨-, j, rfl, hv⟩ | ⟨j, _, hx, _, _⟩
      · rcases Relation.ReflTransGen.cases_head hbc with heq2 | ⟨c, hbc', hci⟩
        · have h := congrArg Fin.val heq2; dsimp [omvMid, omvOut] at h; have hj := j.2; omega
        · rcases omvGraphAdj_edge_cases hbc' with ⟨hmid, _⟩ | ⟨j', i', hmid, rfl, hM⟩
          · have h := congrArg Fin.val hmid; dsimp [omvMid, omvSrc] at h; omega
          · have hjj : j' = j := Fin.ext (by
              have h := congrArg Fin.val hmid; dsimp [omvMid] at h; omega)
            rcases hjj with rfl
            rcases Relation.ReflTransGen.cases_head hci with heq3 | ⟨d, hcd, _⟩
            · have hii : i' = i := Fin.ext (by
                have h := congrArg Fin.val heq3; dsimp [omvOut] at h; omega)
              rcases hii with rfl
              exact ⟨j', hM, hv⟩
            · rcases omvGraphAdj_edge_cases hcd with ⟨ho, _⟩ | ⟨j'', _, ho, _, _⟩
              · have h := congrArg Fin.val ho; dsimp [omvOut, omvSrc] at h; omega
              · have h := congrArg Fin.val ho; dsimp [omvOut, omvMid] at h
                have hj'' := j''.2; omega
      · have h := congrArg Fin.val hx; dsimp [omvSrc, omvMid] at h; omega

/-- Fully dynamic transitive closure data structure on `N`-vertex directed graphs in the
`Cslib.Circuits.Boolean` state-transition circuit model. -/
structure DynamicTCStructure (N : ℕ) where
  /-- Number of state bits maintained by the data structure. -/
  stateBits : ℕ
  /-- Representation invariant linking an adjacency matrix `A` to a state bit vector `σ`. -/
  Rep : (Fin N → Fin N → Bool) → (Fin stateBits → Bool) → Prop
  /-- Preprocessing circuit mapping an initial `N × N` adjacency matrix to an initial state. -/
  prep : Circuit Boolean.signature (N * N) stateBits
  /-- Single-edge update circuit `(σ, b) ↦ σ'` setting directed edge `(u, v)` to `b`. -/
  upd : Fin N → Fin N → Circuit Boolean.signature (stateBits + 1) stateBits
  /-- Reachability query circuit testing `DirReach A u v` from state `σ`. -/
  qry : Fin N → Fin N → Circuit Boolean.signature stateBits 1
  /-- `prep` produces a valid representation of the initial graph. -/
  prep_spec : ∀ A : Fin N → Fin N → Bool,
    Rep A (prep.eval Boolean.interpretation (encodeMat A))
  /-- `upd u v` preserves `Rep` while updating directed edge `(u, v)` to `b`. -/
  upd_spec : ∀ A σ u v b, Rep A σ →
    Rep (setDirEdge A u v b)
      ((upd u v).eval Boolean.interpretation (Fin.append σ (fun _ ↦ b)))
  /-- `qry u v` decides `DirReach A u v` on every valid state. -/
  qry_spec : ∀ A σ u v, Rep A σ →
    ((qry u v).eval Boolean.interpretation σ 0 = true ↔ DirReach A u v)

/-- Online Boolean matrix-vector multiplication (`OMv`) solver on `n × n` Boolean matrices in the
`Cslib.Circuits.Boolean` state-transition circuit model. -/
structure OnlineOMvSolver (n : ℕ) where
  /-- Number of state bits maintained across online rounds. -/
  stateBits : ℕ
  /-- Representation invariant linking the preprocessed matrix `M` to state `σ`. -/
  Rep : (Fin n → Fin n → Bool) → (Fin stateBits → Bool) → Prop
  /-- Preprocessing circuit mapping `M` to an initial state `σ₀`. -/
  prep : Circuit Boolean.signature (n * n) stateBits
  /-- Online round circuit mapping `(σ, v)` to `(σ', M · v)`. -/
  round : Circuit Boolean.signature (stateBits + n) (stateBits + n)
  /-- `prep` produces a valid state for `M`. -/
  prep_spec : ∀ M : Fin n → Fin n → Bool,
    Rep M (prep.eval Boolean.interpretation (encodeMat M))
  /-- Each online round preserves `Rep M` and outputs `boolMatVecMul M v`. -/
  round_spec : ∀ M σ v, Rep M σ →
    let out := round.eval Boolean.interpretation (Fin.append σ v)
    Rep M (out ∘ Fin.castAdd n) ∧
    ∀ i : Fin n, out (Fin.natAdd stateBits i) = boolMatVecMul M v i

/-- Selector encoding `omvGraphAdj M (fun _ ↦ false)` from `encodeMat M` using 1 constant gate. -/
private def omvInitSelPair {n : ℕ} (x y : Fin (2 * n + 1)) : Option (Fin (n * n)) :=
  if _ : 1 ≤ x.1 ∧ x.1 ≤ n then
    if _ : n + 1 ≤ y.1 then
      some (finProdFinEquiv (⟨y.1 - (n + 1), by omega⟩, ⟨x.1 - 1, by omega⟩))
    else none
  else none

private def omvInitSel (n : ℕ) (p : Fin ((2 * n + 1) * (2 * n + 1))) : Option (Fin (n * n)) :=
  let xy := finProdFinEquiv.symm p
  omvInitSelPair xy.1 xy.2

private def omvUpdatePrefix {n : ℕ} (D : DynamicTCStructure (2 * n + 1)) :
    (m : ℕ) → m ≤ n → Circuit Boolean.signature (D.stateBits + n) D.stateBits
  | 0, _ => Circuit.wiring Boolean.signature (Fin.castAdd n)
  | m + 1, hm =>
    let prev := omvUpdatePrefix D m (by omega)
    let bitWire : Circuit Boolean.signature (D.stateBits + n) 1 :=
      Circuit.wiring Boolean.signature (fun _ ↦ Fin.natAdd D.stateBits ⟨m, hm⟩)
    (D.upd (omvSrc n) (omvMid ⟨m, hm⟩)).comp (prev.append bitWire)

private def omvQueryPrefix {n : ℕ} (D : DynamicTCStructure (2 * n + 1)) :
    (m : ℕ) → m ≤ n → Circuit Boolean.signature D.stateBits m
  | 0, _ => Circuit.wiring Boolean.signature Fin.elim0
  | m + 1, hm =>
    (omvQueryPrefix D m (by omega)).append (D.qry (omvSrc n) (omvOut ⟨m, hm⟩))

private def blendVec {n : ℕ} (v₀ v : Fin n → Bool) (m : ℕ) : Fin n → Bool :=
  fun j ↦ if j.1 < m then v j else v₀ j

private theorem setDirEdge_omvGraphAdj_blend {n : ℕ} (M : Fin n → Fin n → Bool)
    (v₀ v : Fin n → Bool) (m : ℕ) (hm : m < n) :
    setDirEdge (omvGraphAdj M (blendVec v₀ v m)) (omvSrc n) (omvMid ⟨m, hm⟩) (v ⟨m, hm⟩) =
      omvGraphAdj M (blendVec v₀ v (m + 1)) := by
  funext x y
  dsimp only [setDirEdge, omvGraphAdj, blendVec, omvSrc, omvMid]
  by_cases hxy : x = ⟨0, Nat.succ_pos _⟩ ∧ y = ⟨m + 1, by omega⟩
  · rcases hxy with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte, show 1 ≤ m + 1 ∧ m + 1 ≤ n by omega,
      Nat.add_sub_cancel, Nat.lt_succ_self, ↓reduceDIte]
  · simp only [hxy, ↓reduceIte]
    by_cases hx0 : x.1 = 0
    · simp only [hx0, ↓reduceDIte]
      by_cases hy1 : 1 ≤ y.1 ∧ y.1 ≤ n
      · simp only [hy1]
        by_cases hlt : y.1 - 1 < m
        · have hlt' : y.1 - 1 < m + 1 := by omega
          simp only [hlt, hlt', ↓reduceIte]
        · have hne : y.1 - 1 ≠ m := fun heq ↦
            hxy ⟨Fin.ext (by dsimp only; omega), Fin.ext (by dsimp only; omega)⟩
          have hlt' : ¬ (y.1 - 1 < m + 1) := by omega
          simp only [hlt, hlt', ↓reduceIte]
      · simp only [hy1, ↓reduceDIte]
    · simp only [hx0, ↓reduceDIte]

private theorem omvUpdatePrefix_spec {n : ℕ} (D : DynamicTCStructure (2 * n + 1))
    (M : Fin n → Fin n → Bool) (v₀ v : Fin n → Bool) (σ : Fin D.stateBits → Bool)
    (hrep : D.Rep (omvGraphAdj M v₀) σ) :
    ∀ (m : ℕ) (hm : m ≤ n),
      D.Rep (omvGraphAdj M (blendVec v₀ v m))
        ((omvUpdatePrefix D m hm).eval Boolean.interpretation (Fin.append σ v))
  | 0, _ => by
    have hbl : blendVec v₀ v 0 = v₀ := by funext j; simp [blendVec]
    rw [hbl]
    simpa [omvUpdatePrefix] using hrep
  | m + 1, hm => by
    have ih := omvUpdatePrefix_spec D M v₀ v σ hrep m (by omega)
    unfold omvUpdatePrefix
    rw [Circuit.eval_comp, Circuit.eval_append]
    have hbit : (Circuit.wiring Boolean.signature
        (fun _ : Fin 1 ↦ Fin.natAdd D.stateBits ⟨m, hm⟩)).eval
        Boolean.interpretation (Fin.append σ v) = fun _ ↦ v ⟨m, hm⟩ := by
      funext _
      simp only [Circuit.eval_wiring, Function.comp_apply, Fin.append_right]
    rw [hbit]
    have hupd := D.upd_spec _ _ (omvSrc n) (omvMid ⟨m, hm⟩) (v ⟨m, hm⟩) ih
    rwa [setDirEdge_omvGraphAdj_blend M v₀ v m hm] at hupd

private theorem omvUpdatePrefix_size {n : ℕ} (D : DynamicTCStructure (2 * n + 1))
    {U : ℕ} (hU : ∀ u v, (D.upd u v).size ≤ U) :
    ∀ (m : ℕ) (hm : m ≤ n), (omvUpdatePrefix D m hm).size ≤ m * U
  | 0, _ => by simp [omvUpdatePrefix]
  | m + 1, hm => by
    have ih := omvUpdatePrefix_size D hU m (by omega)
    have h1 := hU (omvSrc n) (omvMid ⟨m, hm⟩)
    simp only [omvUpdatePrefix, Circuit.size_comp, Circuit.size_append, Circuit.size_wiring,
      add_zero]
    have hmul : (m + 1) * U = m * U + U := Nat.succ_mul m U
    omega

private theorem omvQueryPrefix_eval {n : ℕ} (D : DynamicTCStructure (2 * n + 1))
    (σ : Fin D.stateBits → Bool) :
    ∀ (m : ℕ) (hm : m ≤ n) (i : Fin m),
      (omvQueryPrefix D m hm).eval Boolean.interpretation σ i =
        (D.qry (omvSrc n) (omvOut ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩)).eval
          Boolean.interpretation σ 0
  | 0, _, i => i.elim0
  | m + 1, hm, i => by
    unfold omvQueryPrefix
    rw [Circuit.eval_append]
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have hlast : Fin.last m = Fin.natAdd m (0 : Fin 1) := rfl
      rw [hlast, Fin.append_right]; rfl
    · have hcast : j.castSucc = Fin.castAdd 1 j := rfl
      rw [hcast, Fin.append_left]
      exact omvQueryPrefix_eval D σ m (by omega) j

private theorem omvQueryPrefix_size {n : ℕ} (D : DynamicTCStructure (2 * n + 1))
    {Q : ℕ} (hQ : ∀ u v, (D.qry u v).size ≤ Q) :
    ∀ (m : ℕ) (hm : m ≤ n), (omvQueryPrefix D m hm).size ≤ m * Q
  | 0, _ => by simp [omvQueryPrefix]
  | m + 1, hm => by
    have ih := omvQueryPrefix_size D hQ m (by omega)
    have h1 := hQ (omvSrc n) (omvOut ⟨m, hm⟩)
    simp only [omvQueryPrefix, Circuit.size_append]
    have hmul : (m + 1) * Q = m * Q + Q := Nat.succ_mul m Q
    omega

/-- **Constructive `OMv` solver from any fully dynamic transitive closure data structure on
`2 * n + 1` vertices**: preprocessing adds at most `1` gate, and each online round executes `n`
edge updates and `n` reachability queries. -/
def omvSolverOfDynamicTC {n : ℕ} (D : DynamicTCStructure (2 * n + 1)) : OnlineOMvSolver n where
  stateBits := D.stateBits
  Rep M σ := ∃ v : Fin n → Bool, D.Rep (omvGraphAdj M v) σ
  prep := D.prep.comp (optWireCircuit (σ := Boolean.signature) (Boolean.Op.const false) rfl
    (n * n) ((2 * n + 1) * (2 * n + 1)) (omvInitSel n))
  round := ((Circuit.id Boolean.signature D.stateBits).append (omvQueryPrefix D n le_rfl)).comp
    (omvUpdatePrefix D n le_rfl)
  prep_spec M := by
    refine ⟨fun _ ↦ false, ?_⟩
    rw [Circuit.eval_comp]
    have henc : (optWireCircuit (σ := Boolean.signature) (Boolean.Op.const false) rfl
        (n * n) ((2 * n + 1) * (2 * n + 1)) (omvInitSel n)).eval
        Boolean.interpretation (encodeMat M) =
        encodeMat (omvGraphAdj M (fun _ ↦ false)) := by
      funext p
      rw [eval_optWireCircuit (I := Boolean.interpretation) (Boolean.Op.const false) rfl
        (fun _ ↦ rfl)]
      have hpair : ∀ (x y : Fin (2 * n + 1)),
          Option.elim (omvInitSelPair x y) false (encodeMat M) =
            omvGraphAdj M (fun _ ↦ false) x y := by
        intro x y
        unfold omvInitSelPair omvGraphAdj
        split_ifs
        all_goals
          first
          | rfl
          | omega
          | (dsimp only [Option.elim, encodeMat]; rw [Equiv.symm_apply_apply])
      have hstep : Option.elim (omvInitSel n p) false (encodeMat M) =
          encodeMat (omvGraphAdj M (fun _ ↦ false)) p :=
        hpair (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
      rw [← hstep]
      cases omvInitSel n p <;> rfl
    rw [henc]
    exact D.prep_spec (omvGraphAdj M (fun _ ↦ false))
  round_spec M σ v hrep := by
    obtain ⟨v₀, hv₀⟩ := hrep
    have hupd := omvUpdatePrefix_spec D M v₀ v σ hv₀ n le_rfl
    have hbl : blendVec v₀ v n = v := by
      funext j; simp [blendVec, j.2]
    rw [hbl] at hupd
    dsimp only
    rw [Circuit.eval_comp, Circuit.eval_append]
    refine ⟨⟨v, ?_⟩, fun i ↦ ?_⟩
    · simpa [Circuit.id] using hupd
    · rw [Fin.append_right, omvQueryPrefix_eval D _ n le_rfl i, Bool.eq_iff_iff]
      exact (D.qry_spec _ _ _ _ hupd).trans (boolMatVecMul_iff_dirReach M v i).symm

/-- Preprocessing and online-round circuit-size bounds for `omvSolverOfDynamicTC`. -/
theorem omvSolverOfDynamicTC_sizes {n : ℕ} (D : DynamicTCStructure (2 * n + 1))
    {U Q : ℕ} (hU : ∀ u v, (D.upd u v).size ≤ U) (hQ : ∀ u v, (D.qry u v).size ≤ Q) :
    (omvSolverOfDynamicTC D).prep.size = D.prep.size + 1 ∧
    (omvSolverOfDynamicTC D).round.size ≤ n * U + n * Q := by
  refine ⟨?_, ?_⟩
  · simp [omvSolverOfDynamicTC, optWireCircuit]; omega
  · have hu := omvUpdatePrefix_size D hU n le_rfl
    have hq := omvQueryPrefix_size D hQ n le_rfl
    simp only [omvSolverOfDynamicTC, Circuit.size_comp, Circuit.size_append, Circuit.id,
      Circuit.size_wiring, zero_add]
    omega

/-- **Non-vacuity of `DynamicTCStructure`**: for every `N : ℕ`, there exists a valid fully dynamic
transitive closure circuit structure on `N`-vertex directed graphs (via completeness of
`Cslib.Circuits.Boolean.interpretation`). -/
theorem DynamicTCStructure.exists_of_nat (N : ℕ) : Nonempty (DynamicTCStructure N) := by
  classical
  have hupd : ∀ u v : Fin N, ∃ c : Circuit Boolean.signature (N * N + 1) (N * N),
      c.Computes Boolean.interpretation fun x ↦
        encodeMat (setDirEdge (decodeMat (x ∘ Fin.castAdd 1)) u v (x (Fin.natAdd (N * N) 0))) :=
    fun u v ↦ Interpretation.IsComplete.exists_computes _
  have hqry : ∀ u v : Fin N, ∃ c : Circuit Boolean.signature (N * N) 1,
      c.Computes Boolean.interpretation (single fun x ↦ decide (DirReach (decodeMat x) u v)) :=
    fun u v ↦ Interpretation.IsComplete.exists_computes _
  refine ⟨{
    stateBits := N * N
    Rep := fun A σ ↦ σ = encodeMat A
    prep := Circuit.id Boolean.signature (N * N)
    upd := fun u v ↦ (hupd u v).choose
    qry := fun u v ↦ (hqry u v).choose
    prep_spec := fun A ↦ by simp [Circuit.id]
    upd_spec := fun A σ u v b hσ ↦ by
      rw [(hupd u v).choose_spec]
      subst hσ
      simp [decodeMat_encodeMat]
    qry_spec := fun A σ u v hσ ↦ by
      rw [(hqry u v).choose_spec]
      subst hσ
      simp [decodeMat_encodeMat]
  }⟩

/-- **Non-vacuity of `OnlineOMvSolver`**: for every `n : ℕ`, there exists a valid online `OMv`
solver on `n × n` Boolean matrices. -/
theorem OnlineOMvSolver.exists_of_nat (n : ℕ) : Nonempty (OnlineOMvSolver n) :=
  let ⟨D⟩ := DynamicTCStructure.exists_of_nat (2 * n + 1)
  ⟨omvSolverOfDynamicTC D⟩

/-- **OMv Conjecture** (Henzinger–Krinninger–Nanongkai–Saranurak 2015, stated as an explicit
`Prop` hypothesis — not a kernel axiom): for every `ε > 0`, polynomial preprocessing degree `d`,
and constant `C`, there exists `n ≥ 1` such that every `OnlineOMvSolver n` with preprocessing size
at most `C · n^d` incurs total online cost `n · round.size` strictly exceeding `C · n^(3 - ε)`. -/
def OMvConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ (d : ℕ) (C : ℝ), ∃ n : ℕ, 1 ≤ n ∧
    ∀ A : OnlineOMvSolver n,
      (A.prep.size : ℝ) ≤ C * (n : ℝ) ^ d →
      C * (n : ℝ) ^ (3 - ε) < (n : ℝ) * (A.round.size : ℝ)

/-- **Theorem 6.2 (`main.tex:727-732`)**: Conditional dynamic reachability barrier under
`OMvConjecture`. For every `ε > 0`, polynomial preprocessing degree `d`, and constant `C`, there
exists `N ≥ 1` such that no `DynamicTCStructure N` achieves preprocessing size `≤ C · N^d`
together with simultaneously `≤ C · N^(1 - ε)` worst-case update size and `≤ C · N^(1 - ε)`
worst-case query size. -/
theorem conditional_dynamic_tc_barrier (hOMv : OMvConjecture) :
    ∀ ε : ℝ, 0 < ε → ∀ (d : ℕ) (C : ℝ), ∃ N : ℕ, 1 ≤ N ∧
      ∀ D : DynamicTCStructure N,
        (D.prep.size : ℝ) ≤ C * (N : ℝ) ^ d →
        (∀ u v, ((D.upd u v).size : ℝ) ≤ C * (N : ℝ) ^ (1 - ε)) →
        ∃ u v, C * (N : ℝ) ^ (1 - ε) < ((D.qry u v).size : ℝ) := by
  intro ε hε d C
  set ε' : ℝ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
  have hε'_le : ε' ≤ ε := min_le_left ε 1
  have hε'_le1 : ε' ≤ 1 := min_le_right ε 1
  set C0 : ℝ := max C 0
  have hC0 : 0 ≤ C0 := le_max_right C 0
  have hC_le : C ≤ C0 := le_max_left C 0
  set C' : ℝ := C0 * (3 : ℝ) ^ d + 2 * C0 * (3 : ℝ) ^ (1 - ε') + 1
  obtain ⟨n, hn, hlb⟩ := hOMv ε' hε'_pos d C'
  refine ⟨2 * n + 1, by omega, fun D hprep hupd ↦ ?_⟩
  by_contra hq_all
  push Not at hq_all
  let A := omvSolverOfDynamicTC D
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn1
  have hN1 : (1 : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hN_le : ((2 * n + 1 : ℕ) : ℝ) ≤ 3 * (n : ℝ) := by push_cast; linarith
  set U : ℕ := Nat.floor (C0 * ((2 * n + 1 : ℕ) : ℝ) ^ (1 - ε))
  have hU_le : (U : ℝ) ≤ C0 * ((2 * n + 1 : ℕ) : ℝ) ^ (1 - ε) :=
    Nat.floor_le (by positivity)
  have hupd_nat : ∀ u v, (D.upd u v).size ≤ U := fun u v ↦
    Nat.le_floor ((hupd u v).trans (mul_le_mul_of_nonneg_right hC_le (by positivity)))
  have hqry_nat : ∀ u v, (D.qry u v).size ≤ U := fun u v ↦
    Nat.le_floor ((hq_all u v).trans (mul_le_mul_of_nonneg_right hC_le (by positivity)))
  obtain ⟨hA_prep, hA_round⟩ := omvSolverOfDynamicTC_sizes D hupd_nat hqry_nat
  have hprep_cast : (A.prep.size : ℝ) = (D.prep.size : ℝ) + 1 := by exact_mod_cast hA_prep
  have hround_cast : (A.round.size : ℝ) ≤ (n : ℝ) * (U : ℝ) + (n : ℝ) * (U : ℝ) := by
    exact_mod_cast hA_round
  have hNd_le : ((2 * n + 1 : ℕ) : ℝ) ^ d ≤ (3 : ℝ) ^ d * (n : ℝ) ^ d := by
    calc ((2 * n + 1 : ℕ) : ℝ) ^ d ≤ (3 * (n : ℝ)) ^ d :=
          pow_le_pow_left₀ (by positivity) hN_le d
      _ = (3 : ℝ) ^ d * (n : ℝ) ^ d := mul_pow 3 (n : ℝ) d
  have hnd_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ d := one_le_pow₀ hn1
  have hA_prep_bound : (A.prep.size : ℝ) ≤ C' * (n : ℝ) ^ d := by
    have h1 : (D.prep.size : ℝ) ≤ C0 * ((3 : ℝ) ^ d * (n : ℝ) ^ d) :=
      calc (D.prep.size : ℝ) ≤ C * ((2 * n + 1 : ℕ) : ℝ) ^ d := hprep
        _ ≤ C0 * ((2 * n + 1 : ℕ) : ℝ) ^ d := mul_le_mul_of_nonneg_right hC_le (by positivity)
        _ ≤ C0 * ((3 : ℝ) ^ d * (n : ℝ) ^ d) := mul_le_mul_of_nonneg_left hNd_le hC0
    have h2 : 0 ≤ 2 * C0 * (3 : ℝ) ^ (1 - ε') := by positivity
    rw [hprep_cast]
    dsimp only [C']
    nlinarith
  have hstrict : C' * (n : ℝ) ^ (3 - ε') < (n : ℝ) * (A.round.size : ℝ) := hlb A hA_prep_bound
  have hpow_N : ((2 * n + 1 : ℕ) : ℝ) ^ (1 - ε) ≤ (3 : ℝ) ^ (1 - ε') * (n : ℝ) ^ (1 - ε') := by
    calc ((2 * n + 1 : ℕ) : ℝ) ^ (1 - ε)
        ≤ ((2 * n + 1 : ℕ) : ℝ) ^ (1 - ε') :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ ≤ (3 * (n : ℝ)) ^ (1 - ε') :=
          Real.rpow_le_rpow (by positivity) hN_le (by linarith)
      _ = (3 : ℝ) ^ (1 - ε') * (n : ℝ) ^ (1 - ε') :=
          Real.mul_rpow (by positivity) (le_of_lt hn_pos)
  have hpow_n3 : (n : ℝ) * ((n : ℝ) * (n : ℝ) ^ (1 - ε')) = (n : ℝ) ^ (3 - ε') := by
    have h1 : (n : ℝ) * (n : ℝ) ^ (1 - ε') = (n : ℝ) ^ (2 - ε') :=
      calc (n : ℝ) * (n : ℝ) ^ (1 - ε')
          = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 - ε') := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ ((1 : ℝ) + (1 - ε')) := (Real.rpow_add hn_pos 1 (1 - ε')).symm
        _ = (n : ℝ) ^ (2 - ε') := by ring_nf
    rw [h1]
    calc (n : ℝ) * (n : ℝ) ^ (2 - ε')
        = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (2 - ε') := by rw [Real.rpow_one]
      _ = (n : ℝ) ^ ((1 : ℝ) + (2 - ε')) := (Real.rpow_add hn_pos 1 (2 - ε')).symm
      _ = (n : ℝ) ^ (3 - ε') := by ring_nf
  have hround_ub : (n : ℝ) * (A.round.size : ℝ) ≤
      (2 * C0 * (3 : ℝ) ^ (1 - ε')) * (n : ℝ) ^ (3 - ε') := by
    have hU' : (U : ℝ) ≤ C0 * ((3 : ℝ) ^ (1 - ε') * (n : ℝ) ^ (1 - ε')) :=
      hU_le.trans (mul_le_mul_of_nonneg_left hpow_N hC0)
    have hmul : (n : ℝ) * (A.round.size : ℝ) ≤ 2 * (n : ℝ) * ((n : ℝ) * (U : ℝ)) := by nlinarith
    have hmul2 : 2 * (n : ℝ) * ((n : ℝ) * (U : ℝ)) ≤
        2 * (n : ℝ) * ((n : ℝ) * (C0 * ((3 : ℝ) ^ (1 - ε') * (n : ℝ) ^ (1 - ε')))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU' (le_of_lt hn_pos)) (by positivity)
    have hrearr :
        2 * (n : ℝ) * ((n : ℝ) * (C0 * ((3 : ℝ) ^ (1 - ε') * (n : ℝ) ^ (1 - ε')))) =
        (2 * C0 * (3 : ℝ) ^ (1 - ε')) * ((n : ℝ) * ((n : ℝ) * (n : ℝ) ^ (1 - ε'))) := by ring
    rw [hrearr, hpow_n3] at hmul2
    exact hmul.trans hmul2
  have hC'_ge : (2 * C0 * (3 : ℝ) ^ (1 - ε')) * (n : ℝ) ^ (3 - ε') ≤ C' * (n : ℝ) ^ (3 - ε') := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    dsimp only [C']
    have : 0 ≤ C0 * (3 : ℝ) ^ d := by positivity
    linarith
  linarith

end

end Papers.arxiv_2602_23401
