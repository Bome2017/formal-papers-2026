module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziad Ismaili Alaoui, Oded Lachish, Nikhil
   S. Mande, "Directed Cut-Query Complexity of Finding a King", arXiv:2610.40521 (v1),
   https://arxiv.org/abs/2610.40521. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Tournament
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Core Definitions for Directed Cut-Query Complexity of Finding a King

This module defines the fundamental combinatorial and query-complexity objects studied in
Ziad Ismaili Alaoui, Oded Lachish, and Nikhil S. Mande, *Directed Cut-Query Complexity of
Finding a King* (`arXiv:2610.40521v1`), stated directly on canonical `Digraph` and
`Digraph.IsTournament` / `Digraph.IsKing` carriers from `PaperLib.Combinatorics.Digraph`:

- `cutCount`: the directed cut-query functional $c_T(S)$ counting directed edges from $S$ to
  $V \setminus S$.
- `Covers`: the vertex-covering relation in a digraph ($w$ covers $v$ when $w \to v$ and
  $w \to x$ for every out-neighbor $x$ of $v$).
- `IsRealizableOutDegree`: realizability of an outdegree vector on `Fin n` by a tournament.
- `IsMaxOutDegree`: predicate asserting that a vertex has maximum outdegree in a finite digraph.
- `CutQueryTree`, `CutQueryTree.eval`, `CutQueryTree.trace`, `CutQueryTree.queriesMade`,
  `CutQueryTree.worstCaseQueries`: deterministic adaptive directed cut-query decision trees and
  their query counts.
- `SolvesKing`, `SolvesMod`, `ddcKing`, `ddcMod`: deterministic directed cut-query correctness
  and minimum worst-case query complexity $\mathrm{D}_{\mathrm{dc}}(\mathrm{KING}_n)$ and
  $\mathrm{D}_{\mathrm{dc}}(\mathrm{MOD}_n)$.

## Main declarations

- `Papers.«arxiv-2610.40521».cutCount`
- `Papers.«arxiv-2610.40521».Covers`
- `Papers.«arxiv-2610.40521».IsRealizableOutDegree`
- `Papers.«arxiv-2610.40521».IsMaxOutDegree`
- `Papers.«arxiv-2610.40521».CutQueryTree`
- `Papers.«arxiv-2610.40521».SolvesKing`, `Papers.«arxiv-2610.40521».SolvesMod`
- `Papers.«arxiv-2610.40521».ddcKing`, `Papers.«arxiv-2610.40521».ddcMod`

## Source correspondence

- `main.tex`:
  - Section 1 (`main.tex:60`): `cutCount`, `ddcKing`.
  - Section 2 (`main.tex:103-107`, `main.tex:159`): `IsRealizableOutDegree`, `Covers`,
    `IsMaxOutDegree`, `ddcMod`.
-/

public section

open Finset

namespace Papers.arxiv_2610_40521

section DigraphCutAndCover

variable {V : Type*}

/-- The directed cut-query value $c_D(S) = |\{(u, v) \in S \times (V \setminus S) : u \to v\}|$
counting arcs of `D` leaving `S`. -/
noncomputable def cutCount [Fintype V] (D : Digraph V) (S : Finset V) : ℕ := by
  classical exact #{p : V × V | p.1 ∈ S ∧ p.2 ∉ S ∧ D.Adj p.1 p.2}

/-- Evaluation formula for `cutCount` with explicit decidability instances. -/
lemma cutCount_eq_card_filter [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (S : Finset V) :
    cutCount D S = #{p : V × V | p.1 ∈ S ∧ p.2 ∉ S ∧ D.Adj p.1 p.2} := by
  unfold cutCount
  congr

/-- Directed cut count of the empty vertex set is `0`. -/
@[simp] lemma cutCount_empty [Fintype V] (D : Digraph V) : cutCount D ∅ = 0 := by
  classical
  rw [cutCount_eq_card_filter]
  simp

/-- Directed cut count of the full vertex set `Finset.univ` is `0`. -/
@[simp] lemma cutCount_univ [Fintype V] (D : Digraph V) : cutCount D Finset.univ = 0 := by
  classical
  rw [cutCount_eq_card_filter]
  simp

/-- Directed cut count of a singleton `{v}` equals `D.outDegree v` when `D` is loopless. -/
@[simp] lemma cutCount_singleton [Fintype V] {D : Digraph V} (hloop : D.IsLoopless) (v : V) :
    cutCount D {v} = D.outDegree v := by
  classical
  rw [cutCount_eq_card_filter, Digraph.outDegree_eq_card_filter]
  refine Finset.card_bij (fun p _ ↦ p.2) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun w hw ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and] at hp ⊢
    rcases hp with ⟨rfl, _, hadj⟩
    exact hadj
  · simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and] at hp₁ hp₂
    exact Prod.ext (hp₁.1.trans hp₂.1.symm) h
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine ⟨(v, w), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and]
    exact ⟨fun hwv ↦ hloop.not_adj_self v (hwv ▸ hw), hw⟩

/-- A vertex `w` covers a vertex `v` in `D` if `w → v` and `w → x` for every out-neighbor `x` of
`v`. -/
def Covers (D : Digraph V) (w v : V) : Prop :=
  D.Adj w v ∧ ∀ x : V, D.Adj v x → D.Adj w x

/-- Definitional unfolding of `Covers`. -/
lemma covers_def (D : Digraph V) (w v : V) :
    Covers D w v = (D.Adj w v ∧ ∀ x : V, D.Adj v x → D.Adj w x) := by rfl

/-- Characterization of `Covers D w v`. -/
@[simp] lemma covers_iff {D : Digraph V} {w v : V} :
    Covers D w v ↔ D.Adj w v ∧ ∀ x : V, D.Adj v x → D.Adj w x := by rfl

/-- An outdegree vector `d : Fin n → ℕ` is realizable if there exists a tournament `D` on `Fin n`
whose outdegrees match `d` coordinatewise. -/
def IsRealizableOutDegree {n : ℕ} (d : Fin n → ℕ) : Prop :=
  ∃ D : Digraph (Fin n), D.IsTournament ∧ ∀ v : Fin n, D.outDegree v = d v

/-- Definitional unfolding of `IsRealizableOutDegree`. -/
lemma isRealizableOutDegree_def {n : ℕ} (d : Fin n → ℕ) :
    IsRealizableOutDegree d =
      (∃ D : Digraph (Fin n), D.IsTournament ∧ ∀ v : Fin n, D.outDegree v = d v) := by rfl

/-- Characterization of `IsRealizableOutDegree`. -/
@[simp] lemma isRealizableOutDegree_iff {n : ℕ} {d : Fin n → ℕ} :
    IsRealizableOutDegree d ↔
      ∃ D : Digraph (Fin n), D.IsTournament ∧ ∀ v : Fin n, D.outDegree v = d v := by rfl

/-- A vertex `v` has maximum outdegree in a finite digraph `D` if `D.outDegree w ≤ D.outDegree v`
for every vertex `w`. -/
def IsMaxOutDegree [Fintype V] (D : Digraph V) (v : V) : Prop :=
  ∀ w : V, D.outDegree w ≤ D.outDegree v

/-- Definitional unfolding of `IsMaxOutDegree`. -/
lemma isMaxOutDegree_def [Fintype V] (D : Digraph V) (v : V) :
    IsMaxOutDegree D v = ∀ w : V, D.outDegree w ≤ D.outDegree v := by rfl

/-- Characterization of `IsMaxOutDegree`. -/
@[simp] lemma isMaxOutDegree_iff [Fintype V] {D : Digraph V} {v : V} :
    IsMaxOutDegree D v ↔ ∀ w : V, D.outDegree w ≤ D.outDegree v := by rfl

end DigraphCutAndCover

section CutQueryModel

universe u v

/-- A deterministic adaptive directed cut-query decision tree over vertex type `V` returning an
output in `α`. Each internal node specifies a query subset `S : Finset V` and branches on the
integer answer returned by the cut oracle. -/
inductive CutQueryTree (V : Type u) (α : Type v) : Type (max u v)
  | output (ans : α) : CutQueryTree V α
  | query (S : Finset V) (next : ℕ → CutQueryTree V α) : CutQueryTree V α

namespace CutQueryTree

variable {V : Type u} {α : Type v}

/-- Evaluate a deterministic cut-query tree against a cut-query oracle `oracle : Finset V → ℕ`. -/
def eval : CutQueryTree V α → (Finset V → ℕ) → α
  | .output ans, _ => ans
  | .query S next, oracle => (next (oracle S)).eval oracle

/-- Evaluation of a leaf node. -/
@[simp] lemma eval_output (ans : α) (oracle : Finset V → ℕ) :
    (CutQueryTree.output ans : CutQueryTree V α).eval oracle = ans := by rfl

/-- Evaluation of an internal query node. -/
@[simp] lemma eval_query (S : Finset V) (next : ℕ → CutQueryTree V α) (oracle : Finset V → ℕ) :
    (CutQueryTree.query S next).eval oracle = (next (oracle S)).eval oracle := by rfl

/-- Sequence of cut queries issued by `alg` when interacting with `oracle`. -/
def trace : CutQueryTree V α → (Finset V → ℕ) → List (Finset V)
  | .output _, _ => []
  | .query S next, oracle => S :: (next (oracle S)).trace oracle

/-- Query trace of a leaf node. -/
@[simp] lemma trace_output (ans : α) (oracle : Finset V → ℕ) :
    (CutQueryTree.output ans : CutQueryTree V α).trace oracle = [] := by rfl

/-- Query trace of an internal query node. -/
@[simp] lemma trace_query (S : Finset V) (next : ℕ → CutQueryTree V α) (oracle : Finset V → ℕ) :
    (CutQueryTree.query S next).trace oracle = S :: (next (oracle S)).trace oracle := by rfl

/-- Number of cut queries issued by `alg` on `oracle`. -/
def queriesMade (alg : CutQueryTree V α) (oracle : Finset V → ℕ) : ℕ :=
  (alg.trace oracle).length

/-- Definitional unfolding of `CutQueryTree.queriesMade`. -/
lemma queriesMade_def (alg : CutQueryTree V α) (oracle : Finset V → ℕ) :
    alg.queriesMade oracle = (alg.trace oracle).length := by rfl

/-- Query count at a leaf node is `0`. -/
@[simp] lemma queriesMade_output (ans : α) (oracle : Finset V → ℕ) :
    (CutQueryTree.output ans : CutQueryTree V α).queriesMade oracle = 0 := by rfl

/-- Query count at an internal query node increments the recursive count by `1`. -/
@[simp] lemma queriesMade_query (S : Finset V) (next : ℕ → CutQueryTree V α)
    (oracle : Finset V → ℕ) :
    (CutQueryTree.query S next).queriesMade oracle =
      (next (oracle S)).queriesMade oracle + 1 := by
  simp [queriesMade_def]

/-- Worst-case number of cut queries made by `alg` over all tournaments on a finite vertex type `V`.
-/
noncomputable def worstCaseQueries [Fintype V] (alg : CutQueryTree V α) : ℕ :=
  sSup {q : ℕ | ∃ D : Digraph V, D.IsTournament ∧ alg.queriesMade (cutCount D) = q}

/-- Definitional unfolding of `CutQueryTree.worstCaseQueries`. -/
lemma worstCaseQueries_def [Fintype V] (alg : CutQueryTree V α) :
    alg.worstCaseQueries =
      sSup {q : ℕ | ∃ D : Digraph V, D.IsTournament ∧ alg.queriesMade (cutCount D) = q} := by
  rfl

private lemma bddAbove_queriesSet [Fintype V] (alg : CutQueryTree V α) :
    BddAbove {q : ℕ | ∃ D : Digraph V, D.IsTournament ∧ alg.queriesMade (cutCount D) = q} := by
  have hfin_digraph : Finite (Digraph V) :=
    Finite.of_equiv (V → V → Prop)
      { toFun := fun r ↦ ⟨r⟩
        invFun := fun D ↦ D.Adj
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hsub : {q : ℕ | ∃ D : Digraph V, D.IsTournament ∧ alg.queriesMade (cutCount D) = q} ⊆
      Set.range (fun D : Digraph V ↦ alg.queriesMade (cutCount D)) := by
    rintro q ⟨D, _, rfl⟩
    exact ⟨D, rfl⟩
  exact (Set.finite_range _).bddAbove.mono hsub

/-- On every tournament `D` on `V`, `alg.queriesMade (cutCount D) ≤ alg.worstCaseQueries`. -/
lemma queriesMade_le_worstCaseQueries [Fintype V] (alg : CutQueryTree V α) {D : Digraph V}
    (hD : D.IsTournament) : alg.queriesMade (cutCount D) ≤ alg.worstCaseQueries := by
  rw [worstCaseQueries_def]
  exact le_csSup (bddAbove_queriesSet alg) ⟨D, hD, rfl⟩

/-- Upper bound criterion for `CutQueryTree.worstCaseQueries`. -/
lemma worstCaseQueries_le [Fintype V] {alg : CutQueryTree V α} {B : ℕ}
    (hB : ∀ D : Digraph V, D.IsTournament → alg.queriesMade (cutCount D) ≤ B) :
    alg.worstCaseQueries ≤ B := by
  rw [worstCaseQueries_def]
  by_cases hne :
      ({q : ℕ | ∃ D : Digraph V, D.IsTournament ∧ alg.queriesMade (cutCount D) = q}).Nonempty
  · refine csSup_le hne ?_
    rintro q ⟨D, hD, rfl⟩
    exact hB D hD
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, csSup_empty]
    exact Nat.zero_le B

end CutQueryTree

/-- Predicate asserting that a deterministic directed cut-query algorithm `alg` correctly finds a
king on every `n`-vertex tournament. -/
def SolvesKing (n : ℕ) (alg : CutQueryTree (Fin n) (Fin n)) : Prop :=
  ∀ D : Digraph (Fin n), D.IsTournament → D.IsKing (alg.eval (cutCount D))

/-- Definitional unfolding of `SolvesKing`. -/
lemma solvesKing_def (n : ℕ) (alg : CutQueryTree (Fin n) (Fin n)) :
    SolvesKing n alg =
      ∀ D : Digraph (Fin n), D.IsTournament → D.IsKing (alg.eval (cutCount D)) := by rfl

/-- Characterization of `SolvesKing`. -/
@[simp] lemma solvesKing_iff {n : ℕ} {alg : CutQueryTree (Fin n) (Fin n)} :
    SolvesKing n alg ↔
      ∀ D : Digraph (Fin n), D.IsTournament → D.IsKing (alg.eval (cutCount D)) := by rfl

/-- Predicate asserting that a deterministic directed cut-query algorithm `alg` correctly outputs a
maximum-outdegree vertex on every `n`-vertex tournament. -/
def SolvesMod (n : ℕ) (alg : CutQueryTree (Fin n) (Fin n)) : Prop :=
  ∀ D : Digraph (Fin n), D.IsTournament → IsMaxOutDegree D (alg.eval (cutCount D))

/-- Definitional unfolding of `SolvesMod`. -/
lemma solvesMod_def (n : ℕ) (alg : CutQueryTree (Fin n) (Fin n)) :
    SolvesMod n alg =
      ∀ D : Digraph (Fin n), D.IsTournament → IsMaxOutDegree D (alg.eval (cutCount D)) := by rfl

/-- Characterization of `SolvesMod`. -/
@[simp] lemma solvesMod_iff {n : ℕ} {alg : CutQueryTree (Fin n) (Fin n)} :
    SolvesMod n alg ↔
      ∀ D : Digraph (Fin n), D.IsTournament → IsMaxOutDegree D (alg.eval (cutCount D)) := by rfl

/-- Deterministic directed cut-query complexity $\mathrm{D}_{\mathrm{dc}}(\mathrm{KING}_n)$ of
finding a king in an `n`-vertex tournament. -/
noncomputable def ddcKing (n : ℕ) : ℕ :=
  sInf {q : ℕ | ∃ alg : CutQueryTree (Fin n) (Fin n), SolvesKing n alg ∧ alg.worstCaseQueries ≤ q}

/-- Definitional unfolding of `ddcKing`. -/
lemma ddcKing_def (n : ℕ) :
    ddcKing n =
      sInf {q : ℕ | ∃ alg : CutQueryTree (Fin n) (Fin n),
        SolvesKing n alg ∧ alg.worstCaseQueries ≤ q} := by rfl

/-- Upper bound characterization of `ddcKing n`: exhibiting a correct algorithm with worst-case
query count at most `q` shows `ddcKing n ≤ q`. -/
lemma ddcKing_le_of_solvesKing {n q : ℕ} {alg : CutQueryTree (Fin n) (Fin n)}
    (hsol : SolvesKing n alg) (hq : alg.worstCaseQueries ≤ q) : ddcKing n ≤ q :=
  Nat.sInf_le ⟨alg, hsol, hq⟩

/-- Lower bound criterion for `ddcKing n`: if every correct algorithm uses at least `B` queries in
the worst case, then `B ≤ ddcKing n` (assuming at least one correct algorithm exists). -/
lemma le_ddcKing_of_forall_solvesKing {n B : ℕ}
    (hex : ∃ alg : CutQueryTree (Fin n) (Fin n), SolvesKing n alg)
    (hB : ∀ alg : CutQueryTree (Fin n) (Fin n), SolvesKing n alg → B ≤ alg.worstCaseQueries) :
    B ≤ ddcKing n := by
  obtain ⟨alg₀, hsol₀⟩ := hex
  refine le_csInf ⟨alg₀.worstCaseQueries, alg₀, hsol₀, le_rfl⟩ ?_
  rintro q ⟨alg, hsol, hq⟩
  exact (hB alg hsol).trans hq

/-- Deterministic directed cut-query complexity $\mathrm{D}_{\mathrm{dc}}(\mathrm{MOD}_n)$ of
finding a maximum-outdegree vertex in an `n`-vertex tournament. -/
noncomputable def ddcMod (n : ℕ) : ℕ :=
  sInf {q : ℕ | ∃ alg : CutQueryTree (Fin n) (Fin n), SolvesMod n alg ∧ alg.worstCaseQueries ≤ q}

/-- Definitional unfolding of `ddcMod`. -/
lemma ddcMod_def (n : ℕ) :
    ddcMod n =
      sInf {q : ℕ | ∃ alg : CutQueryTree (Fin n) (Fin n),
        SolvesMod n alg ∧ alg.worstCaseQueries ≤ q} := by rfl

end CutQueryModel

end Papers.arxiv_2610_40521
