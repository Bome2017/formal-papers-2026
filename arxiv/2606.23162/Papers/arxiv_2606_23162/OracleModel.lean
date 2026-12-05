module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nader H. Bshouty, "Sublinear Time
   Algorithms for Abelian Group Property Testing", arXiv:2606.23162,
   https://arxiv.org/abs/2606.23162. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Languages.Probabilistic.Oracle
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
public import CslibFrontier.Languages.Probabilistic.Semantics
public import CslibFrontier.Probability.PMF
public import Papers.arxiv_2606_23162.Defs
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Transcript
import Mathlib.Tactic.Linarith

/-!
# FS-Model, PS-Model, and Cost-Enforced Oracle RAM

Formalizes the two property-testing access models of Bshouty (`arXiv:2606.23162`, `main.tex:48, 69`)
on top of `Cslib.ProbOracleComp`, together with a genuine cost-enforced structured Oracle RAM
(`RAMExpr`, `RAMStmt`) in which every primitive arithmetic operation, array load/store, branch,
loop iteration, random draw, and oracle query is mechanically charged at least one time step:

* **FS-model (`fsSpec`, `FSTester`, `fsAcceptProb`)**: the size `n = |G|` is known and the
  algorithm queries any pair `(u, v) : Fin n × Fin n` of the Cayley table.
* **PS-model (`PSQuery`, `psSpec`, `PSTester`, `PSAlgo`, `psHandler`, `psAcceptProb`)**: the size
  `|G|` is unknown; a single size-oblivious program draws uniform random elements via
  `PSQuery.sample` and queries products of already-observed elements via `PSQuery.mul i j`,
  receiving sequential handles from a stateful interning table. Both well-founded
  `ProbOracleComp psSpec` testers and arbitrary unbounded adaptive state-machine testers `PSAlgo`
  (with `k`-query unrolling `PSAlgo.run`) are supported.
* **Oracle RAM (`RAMExpr`, `RAMStmt`, `execPure`, `compileFS`, `compilePS`, `PSIterProgram`)**:
  genuine executable RAM programs that cannot invoke opaque Lean functions for free and compile
  directly to `ProbOracleComp (fsSpec n)` and `ProbOracleComp psSpec` with mechanically tracked
  step and query counts.

## Main definitions

* `fsSpec`, `FSTester`, `fsOracle`, `fsEval`, `fsAcceptProb`, `IsFSOneSidedTester`, `IsFSTester`.
* `PSQuery`, `psSpec`, `PSTester`, `internElem`, `psHandler`, `psEval`, `psAcceptProb`,
  `PSTranscriptBounded`, `IsPSOneSidedTester`, `IsPSTester`.
* `PSAlgo`, `PSAlgo.run`, `psAlgoAcceptProb`, `IsPSAlgoOneSidedTester`, `IsPSAlgoTester`.
* `psToFS`: embedding any PS-model program into the FS-model.
* `RAMState`, `RAMExpr`, `RAMStmt`, `RAMStmt.execPure`, `RAMStmt.compileFS`, `RAMStmt.compilePS`,
  `PSIterProgram`.

## Main results

* `psEval_congr_equiv`: PS-model executions are strictly invariant under magma isomorphism.
* `fsEval_psToFS`: simulating a PS-model program in the FS-model preserves its exact output law.
* `compileFS_pure`, `compilePS_pure`: pure RAM subroutines incur zero oracle queries and match
  `execPure` identically.
* `compileFS_isQueryBounded_of_support`: dynamic support query bounds on `compileFS` imply
  structural `ProbOracleComp.IsQueryBounded`.
-/

public section

namespace Papers.arxiv_2606_23162

open Cslib

/-! ### Fully Specified Model (FS-Model) -/

/-- Oracle specification for the FS-model on `Fin n`: a query `(u, v)` returns `op u v : Fin n`. -/
abbrev fsSpec (n : ℕ) : Fin n × Fin n → Type :=
  fun _ => Fin n

/-- A randomized FS-model tester on `Fin n`: a `ProbOracleComp` asking Cayley table queries and
returning `Bool`. -/
abbrev FSTester (n : ℕ) : Type :=
  ProbOracleComp (fsSpec n) Bool

/-- Deterministic Cayley table oracle for `op : Fin n → Fin n → Fin n`. -/
noncomputable def fsOracle {n : ℕ} (op : Fin n → Fin n → Fin n) :
    (q : Fin n × Fin n) → PMF (fsSpec n q) :=
  fun (u, v) => PMF.pure (op u v)

/-- Output distribution of an FS-model oracle program on `(Fin n, op)`. -/
noncomputable def fsEval {n : ℕ} {α : Type} (P : ProbOracleComp (fsSpec n) α)
    (op : Fin n → Fin n → Fin n) : PMF α :=
  OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (fsOracle op)) P

/-- Acceptance probability of an FS-model tester `T` on `(Fin n, op)`. -/
noncomputable def fsAcceptProb {n : ℕ} (T : FSTester n) (op : Fin n → Fin n → Fin n) : ℝ :=
  (fsEval T op true).toReal

/-- `fsEval` on `pure a` returns `PMF.pure a`. -/
theorem fsEval_pure {n : ℕ} {α : Type} (a : α) (op : Fin n → Fin n → Fin n) :
    fsEval (pure a : ProbOracleComp (fsSpec n) α) op = PMF.pure a := by
  simp [fsEval, OracleComp.evalWith_pure]

/-- `fsEval` commutes with monadic bind. -/
theorem fsEval_bind {n : ℕ} {α β : Type} (P : ProbOracleComp (fsSpec n) α)
    (f : α → ProbOracleComp (fsSpec n) β) (op : Fin n → Fin n → Fin n) :
    fsEval (P >>= f) op = (fsEval P op).bind fun a => fsEval (f a) op := by
  simp [fsEval, OracleComp.evalWith_bind]

/-- `fsEval` commutes with `Functor.map`. -/
theorem fsEval_map {n : ℕ} {α β : Type} (f : α → β) (P : ProbOracleComp (fsSpec n) α)
    (op : Fin n → Fin n → Fin n) :
    fsEval (f <$> P) op = (fsEval P op).map f := by
  simp [fsEval, OracleComp.evalWith_map]

/-- `fsEval` on an FS Cayley-table query `(u, v)` returns `PMF.pure (op u v)`. -/
theorem fsEval_query {n : ℕ} (u v : Fin n) (op : Fin n → Fin n → Fin n) :
    fsEval (ProbOracleComp.query (u, v) : ProbOracleComp (fsSpec n) (Fin n)) op =
      PMF.pure (op u v) := by
  simp [fsEval, ProbOracleComp.query, OracleComp.evalWith_query, OracleComp.sumHandler, fsOracle]

/-- `fsEval` on a private uniform sample returns `ProbComp.eval`. -/
theorem fsEval_sample {n : ℕ} {α : Type} (c : ProbComp α) (op : Fin n → Fin n → Fin n) :
    fsEval (ProbOracleComp.sample c : ProbOracleComp (fsSpec n) α) op = ProbComp.eval c := by
  simp [fsEval, ProbOracleComp.evalWith_sumHandler_unifOracle_sample]

/-- Any value in the support of `fsEval P op` belongs to the structural support `P.support`. -/
theorem mem_support_of_mem_support_fsEval {n : ℕ} {α : Type} {P : ProbOracleComp (fsSpec n) α}
    {op : Fin n → Fin n → Fin n} {a : α} (ha : a ∈ (fsEval P op).support) :
    a ∈ P.support := by
  induction P using OracleComp.induction with
  | pure b =>
    rw [fsEval_pure, PMF.mem_support_pure_iff] at ha
    subst ha; exact Set.mem_singleton _
  | query_bind q cont ih =>
    rw [fsEval, OracleComp.evalWith_freeMBind, OracleComp.evalWith_query,
      PMF.mem_support_bind_iff] at ha
    obtain ⟨b, _, hb⟩ := ha
    exact OracleComp.mem_supportWith_freeMBind_iff.mpr
      ⟨b, by rw [OracleComp.supportWith_query]; exact Set.mem_univ _, ih b hb⟩

/-- Unfolding lemma for `fsAcceptProb`. -/
theorem fsAcceptProb_eq {n : ℕ} (T : FSTester n) (op : Fin n → Fin n → Fin n) :
    fsAcceptProb T op = (fsEval T op true).toReal := by rfl

/-- `T` is a one-sided FS-model tester for `𝒞` on size `n` with proximity `ε` and worst-case query
bound `q` (`main.tex:132, 229-237`). -/
structure IsFSOneSidedTester {n : ℕ} (T : FSTester n) (𝒞 : AbelianClass) (ε : ℝ) (q : ℕ) :
    Prop where
  /-- Every execution path makes at most `q` Cayley table queries. -/
  queryBounded : ProbOracleComp.IsQueryBounded T q
  /-- Perfect completeness: every operation in `𝒞` is accepted with probability `1`. -/
  accept : ∀ op : Fin n → Fin n → Fin n, InClass 𝒞 op → fsAcceptProb T op = 1
  /-- Soundness: every `ε`-far operation is accepted with probability at most `1 / 3`. -/
  reject : ∀ op : Fin n → Fin n → Fin n, IsFarFromClass 𝒞 op ε → fsAcceptProb T op ≤ 1 / 3

/-- `T` is a two-sided FS-model tester for `𝒞` on size `n` with proximity `ε` and worst-case query
bound `q` (`main.tex:67-76`). -/
structure IsFSTester {n : ℕ} (T : FSTester n) (𝒞 : AbelianClass) (ε : ℝ) (q : ℕ) : Prop where
  /-- Every execution path makes at most `q` Cayley table queries. -/
  queryBounded : ProbOracleComp.IsQueryBounded T q
  /-- Completeness: every operation in `𝒞` is accepted with probability at least `2 / 3`. -/
  accept : ∀ op : Fin n → Fin n → Fin n, InClass 𝒞 op → 2 / 3 ≤ fsAcceptProb T op
  /-- Soundness: every `ε`-far operation is accepted with probability at most `1 / 3`. -/
  reject : ∀ op : Fin n → Fin n → Fin n, IsFarFromClass 𝒞 op ε → fsAcceptProb T op ≤ 1 / 3

/-! ### Partially Specified Model (PS-Model) -/

/-- Oracle queries in the PS-model (`main.tex:48, 69`): draw a uniform random group element, or
multiply two previously observed elements by their handle indices. -/
inductive PSQuery : Type where
  /-- Request a uniformly random element of `G`. -/
  | sample : PSQuery
  /-- Query the Cayley table product of the `i`-th and `j`-th observed elements. -/
  | mul (i j : ℕ) : PSQuery
  deriving DecidableEq

/-- Response types for PS-model queries: `.sample` returns a handle `ℕ`, and `.mul i j` returns
`some k` when `i, j` are valid observed handles or `none` if out of bounds. -/
abbrev psSpec : PSQuery → Type
  | .sample => ℕ
  | .mul _ _ => Option ℕ

/-- A size-oblivious randomized PS-model tester: one program independent of `|G|`. -/
abbrev PSTester : Type :=
  ProbOracleComp psSpec Bool

/-- Intern an element `g : G` into the observed-element table `seen`, returning its existing index
if already present or appending it at the end otherwise. -/
@[expose]
def internElem {G : Type*} [DecidableEq G] (g : G) (seen : List G) : ℕ × List G :=
  let idx := seen.idxOf g
  if idx < seen.length then (idx, seen) else (seen.length, seen ++ [g])

/-- `internElem` returns `(seen.idxOf g, seen)` when `g ∈ seen`. -/
theorem internElem_of_mem {G : Type*} [DecidableEq G] {g : G} {seen : List G} (h : g ∈ seen) :
    internElem g seen = (seen.idxOf g, seen) := by
  simp [internElem, List.idxOf_lt_length_of_mem h]

/-- `internElem` appends `g` at index `seen.length` when `g ∉ seen`. -/
theorem internElem_of_notMem {G : Type*} [DecidableEq G] {g : G} {seen : List G} (h : g ∉ seen) :
    internElem g seen = (seen.length, seen ++ [g]) := by
  have hge : ¬ seen.idxOf g < seen.length := by
    rw [List.idxOf_lt_length_iff]; exact h
  simp [internElem, hge]

/-- Branch characterization of `internElem`. -/
theorem internElem_eq_ite {G : Type*} [DecidableEq G] (g : G) (seen : List G) :
    internElem g seen =
      if seen.idxOf g < seen.length then (seen.idxOf g, seen) else (seen.length, seen ++ [g]) :=
  rfl

/-- Stateful PS-model oracle handler for a finite magma `(G, op)`. -/
noncomputable def psHandler {G : Type} [Fintype G] [Nonempty G] [DecidableEq G]
    (op : G → G → G) : (q : PSQuery) → StateT (List G) PMF (psSpec q)
  | .sample => fun seen =>
      (Probability.PMF.uniformOfFintype G).map fun g => internElem g seen
  | .mul i j => fun seen =>
      match seen[i]?, seen[j]? with
      | some a, some b =>
        let r := internElem (op a b) seen
        PMF.pure (some r.1, r.2)
      | _, _ => PMF.pure (none, seen)

/-- Output distribution of a PS-model program `P` on `(G, op)`. -/
noncomputable def psEval {G : Type} [Fintype G] [Nonempty G] [DecidableEq G] {α : Type}
    (P : ProbOracleComp psSpec α) (op : G → G → G) : PMF α :=
  (ProbOracleComp.runWith (psHandler op) P []).map Prod.fst

/-- Unfolding lemma for `psEval`. -/
theorem psEval_eq {G : Type} [Fintype G] [Nonempty G] [DecidableEq G] {α : Type}
    (P : ProbOracleComp psSpec α) (op : G → G → G) :
    psEval P op = (ProbOracleComp.runWith (psHandler op) P []).map Prod.fst := by rfl

/-- Acceptance probability of a PS-model tester `T` on `(G, op)`. -/
noncomputable def psAcceptProb {G : Type} [Fintype G] [Nonempty G] [DecidableEq G]
    (T : PSTester) (op : G → G → G) : ℝ :=
  (psEval T op true).toReal

/-- Unfolding lemma for `psAcceptProb`. -/
theorem psAcceptProb_eq {G : Type} [Fintype G] [Nonempty G] [DecidableEq G]
    (T : PSTester) (op : G → G → G) :
    psAcceptProb T op = (psEval T op true).toReal := by rfl

/-- `psHandler` on `.sample` draws uniformly from `G` and interns into `seen`. -/
theorem psHandler_sample {G : Type} [Fintype G] [Nonempty G] [DecidableEq G]
    (op : G → G → G) (seen : List G) :
    psHandler op .sample seen =
      (Probability.PMF.uniformOfFintype G).map fun g => internElem g seen := by rfl

/-- `psHandler` on `.mul i j` interns `op a b` when both handles are in bounds, else `none`. -/
theorem psHandler_mul {G : Type} [Fintype G] [Nonempty G] [DecidableEq G]
    (op : G → G → G) (i j : ℕ) (seen : List G) :
    psHandler op (.mul i j) seen =
      match seen[i]?, seen[j]? with
      | some a, some b => let r := internElem (op a b) seen; PMF.pure (some r.1, r.2)
      | _, _ => PMF.pure (none, seen) := by rfl

/-- A PS-model program `P` makes at most `B` oracle queries on every supported run against
`(G, op)`. -/
@[expose]
def PSTranscriptBounded {G : Type} [Fintype G] [Nonempty G] [DecidableEq G] {α : Type}
    (P : ProbOracleComp psSpec α) (op : G → G → G) (B : ℕ) : Prop :=
  ∀ (a : α) (seen : List G) (tr : OracleComp.Transcript psSpec),
    (a, seen, tr) ∈
      (ProbOracleComp.runWith (OracleComp.withTranscript (psHandler op)) P ([], [])).support →
    tr.length ≤ B

/-- Worst-case `IsQueryBounded` implies `PSTranscriptBounded` on every magma. -/
theorem psTranscriptBounded_of_isQueryBounded {G : Type} [Fintype G] [Nonempty G] [DecidableEq G]
    {α : Type} {P : ProbOracleComp psSpec α} {B : ℕ}
    (hB : ProbOracleComp.IsQueryBounded P B) (op : G → G → G) :
    PSTranscriptBounded P op B := by
  intro a seen tr hmem
  have hsum := ProbOracleComp.transcript_cost_le hB (psHandler op) hmem
  simpa only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] using hsum

/-- `T` is a one-sided PS-model tester for `𝒞` with proximity `ε` and query bound `q : ℕ → ℕ`
(one size-oblivious program working across all finite sizes `n ≥ 1`). -/
structure IsPSOneSidedTester (T : PSTester) (𝒞 : AbelianClass) (ε : ℝ) (q : ℕ → ℕ) : Prop where
  /-- On every magma of size `n ≥ 1`, every supported execution makes at most `q n` queries. -/
  queryBounded : ∀ (n : ℕ) [NeZero n] (op : Fin n → Fin n → Fin n),
    PSTranscriptBounded T op (q n)
  /-- Perfect completeness on every operation in `𝒞` of any size `n ≥ 1`. -/
  accept : ∀ (n : ℕ) [NeZero n] (op : Fin n → Fin n → Fin n),
    InClass 𝒞 op → psAcceptProb T op = 1
  /-- Soundness on every `ε`-far operation of any size `n ≥ 1`. -/
  reject : ∀ (n : ℕ) [NeZero n] (op : Fin n → Fin n → Fin n),
    IsFarFromClass 𝒞 op ε → psAcceptProb T op ≤ 1 / 3

/-- `T` is a two-sided PS-model tester for `𝒞` with proximity `ε` and query bound `q : ℕ → ℕ`
(one size-oblivious program working across all finite sizes `n ≥ 1`). -/
structure IsPSTester (T : PSTester) (𝒞 : AbelianClass) (ε : ℝ) (q : ℕ → ℕ) : Prop where
  /-- On every magma of size `n ≥ 1`, every supported execution makes at most `q n` queries. -/
  queryBounded : ∀ (n : ℕ) [NeZero n] (op : Fin n → Fin n → Fin n),
    PSTranscriptBounded T op (q n)
  /-- Completeness on every operation in `𝒞` of any size `n ≥ 1`. -/
  accept : ∀ (n : ℕ) [NeZero n] (op : Fin n → Fin n → Fin n),
    InClass 𝒞 op → 2 / 3 ≤ psAcceptProb T op
  /-- Soundness on every `ε`-far operation of any size `n ≥ 1`. -/
  reject : ∀ (n : ℕ) [NeZero n] (op : Fin n → Fin n → Fin n),
    IsFarFromClass 𝒞 op ε → psAcceptProb T op ≤ 1 / 3

/-! ### General Unbounded Adaptive PS-Model State Machines (`PSAlgo`) -/

/-- A general size-oblivious adaptive randomized PS-model algorithm: at each step it either halts
with output `α` or issues a `PSQuery` and transitions its private state based on the oracle
response. Unlike well-founded `ProbOracleComp psSpec`, a `PSAlgo` can execute unbounded loops
whose halting time grows with the unknown finite group order `|G|`. -/
structure PSAlgo (α : Type) where
  /-- Private memory / control state type. -/
  State : Type
  /-- Initial randomized state distribution. -/
  init : ProbComp State
  /-- One adaptive step: either halt (`inl out`) or issue a PS query (`inr ⟨q, cont⟩`). -/
  step : State → ProbComp (α ⊕ (q : PSQuery) × (psSpec q → State))

/-- Unroll a `PSAlgo` for at most `k` oracle queries from state `st`, returning `some out` if it
halts within `k` queries and `none` otherwise. -/
@[expose]
def PSAlgo.runQueries {α : Type} (A : PSAlgo α) : ℕ → A.State → ProbOracleComp psSpec (Option α)
  | 0, _ => pure none
  | k + 1, st =>
    ProbOracleComp.sample (A.step st) >>= fun
      | .inl out => pure (some out)
      | .inr ⟨q, cont⟩ =>
        ProbOracleComp.query q >>= fun ans =>
          A.runQueries k (cont ans)

/-- Zero-query unrolling of `PSAlgo.runQueries`. -/
theorem PSAlgo.runQueries_zero {α : Type} (A : PSAlgo α) (st : A.State) :
    A.runQueries 0 st = pure none := rfl

/-- Successor-query unrolling of `PSAlgo.runQueries`. -/
theorem PSAlgo.runQueries_succ {α : Type} (A : PSAlgo α) (k : ℕ) (st : A.State) :
    A.runQueries (k + 1) st =
      (ProbOracleComp.sample (A.step st) >>= fun
        | .inl out => pure (some out)
        | .inr ⟨q, cont⟩ => ProbOracleComp.query q >>= fun ans => A.runQueries k (cont ans)) :=
  rfl

/-- Unroll a `PSAlgo` from its initial state for at most `k` oracle queries. -/
@[expose]
def PSAlgo.run {α : Type} (A : PSAlgo α) (k : ℕ) : ProbOracleComp psSpec (Option α) :=
  ProbOracleComp.sample A.init >>= A.runQueries k

/-- Unrolling lemma for `PSAlgo.run`. -/
theorem PSAlgo.run_eq {α : Type} (A : PSAlgo α) (k : ℕ) :
    A.run k = (ProbOracleComp.sample A.init >>= A.runQueries k) := rfl

/-- Every `k`-query unrolling of `A : PSAlgo α` is structurally query-bounded by `k`. -/
theorem PSAlgo.runQueries_isQueryBounded {α : Type} (A : PSAlgo α) (k : ℕ) (st : A.State) :
    ProbOracleComp.IsQueryBounded (A.runQueries k st) k := by
  induction k generalizing st with
  | zero => exact OracleComp.IsCostBounded.pure _ _
  | succ k ih =>
    unfold runQueries
    refine ((ProbOracleComp.IsQueryBounded.sample (spec := psSpec) (A.step st)).bind
      (m := k + 1) fun res => ?_).mono (by omega)
    cases res with
    | inl out => exact (OracleComp.IsCostBounded.pure _ _).mono (Nat.zero_le _)
    | inr p =>
      rcases p with ⟨q, cont⟩
      exact ((ProbOracleComp.IsQueryBounded.query (spec := psSpec) q).bind
        fun ans => ih (cont ans)).mono (by omega)

/-- `A.run k` is structurally query-bounded by `k`. -/
theorem PSAlgo.run_isQueryBounded {α : Type} (A : PSAlgo α) (k : ℕ) :
    ProbOracleComp.IsQueryBounded (A.run k) k := by
  unfold run
  exact ((ProbOracleComp.IsQueryBounded.sample (spec := psSpec) A.init).bind
    fun st => A.runQueries_isQueryBounded k st).mono (by omega)

/-- Acceptance probability of a general PS-model algorithm `A : PSAlgo Bool` within `k` queries. -/
noncomputable def psAlgoAcceptProb {G : Type} [Fintype G] [Nonempty G] [DecidableEq G]
    (A : PSAlgo Bool) (op : G → G → G) (k : ℕ) : ℝ :=
  (psEval (A.run k) op (some true)).toReal

/-- Unfolding lemma for `psAlgoAcceptProb`. -/
theorem psAlgoAcceptProb_eq {G : Type} [Fintype G] [Nonempty G] [DecidableEq G]
    (A : PSAlgo Bool) (op : G → G → G) (k : ℕ) :
    psAlgoAcceptProb A op k = (psEval (A.run k) op (some true)).toReal := by rfl

/-- `A : PSAlgo Bool` is a general unbounded adaptive one-sided PS-model tester for `𝒞` with query
budget `q : ℕ → ℕ` (halting within `q n` queries on every magma of size `n ≥ 1`). -/
structure IsPSAlgoOneSidedTester (A : PSAlgo Bool) (𝒞 : AbelianClass) (ε : ℝ) (q : ℕ → ℕ) :
    Prop where
  /-- Perfect completeness within `q n` queries on every operation in `𝒞`. -/
  accept : ∀ (n : ℕ) [NeZero n] (op : Fin n → Fin n → Fin n),
    InClass 𝒞 op → psAlgoAcceptProb A op (q n) = 1
  /-- Soundness within `q n` queries on every `ε`-far operation. -/
  reject : ∀ (n : ℕ) [NeZero n] (op : Fin n → Fin n → Fin n),
    IsFarFromClass 𝒞 op ε → psAlgoAcceptProb A op (q n) ≤ 1 / 3

/-- `A : PSAlgo Bool` is a general unbounded adaptive two-sided PS-model tester for `𝒞` with query
budget `q : ℕ → ℕ` on size `n ≥ 1`. -/
structure IsPSAlgoTester (A : PSAlgo Bool) (𝒞 : AbelianClass) (ε : ℝ) (q : ℕ → ℕ) : Prop where
  /-- Completeness within `q n` queries on every operation in `𝒞`. -/
  accept : ∀ (n : ℕ) [NeZero n] (op : Fin n → Fin n → Fin n),
    InClass 𝒞 op → 2 / 3 ≤ psAlgoAcceptProb A op (q n)
  /-- Soundness within `q n` queries on every `ε`-far operation. -/
  reject : ∀ (n : ℕ) [NeZero n] (op : Fin n → Fin n → Fin n),
    IsFarFromClass 𝒞 op ε → psAlgoAcceptProb A op (q n) ≤ 1 / 3

/-! ### Isomorphism Invariance of PS-Model -/

private theorem internElem_map {G₁ G₂ : Type*} [DecidableEq G₁] [DecidableEq G₂]
    (e : G₁ ≃ G₂) (g : G₁) (seen : List G₁) :
    internElem (e g) (seen.map e) =
      ((internElem g seen).1, (internElem g seen).2.map e) := by
  have hidx : (seen.map e).idxOf (e g) = seen.idxOf g := by
    induction seen with
    | nil => rfl
    | cons a l ih =>
      simp only [List.map_cons, List.idxOf_cons]
      have hbeq : (e a == e g) = (a == g) := by
        cases h : (a == g)
        · simp only [beq_eq_false_iff_ne] at h ⊢
          exact fun heq => h (e.injective heq)
        · simp only [beq_iff_eq] at h ⊢
          exact congrArg e h
      rw [hbeq]
      cases (a == g) <;> simp [ih]
  unfold internElem; dsimp only
  rw [hidx, List.length_map]
  split_ifs
  · rfl
  · simp [List.map_append]

/-- PS-model execution is invariant under magma isomorphism. -/
theorem psEval_congr_equiv {G₁ G₂ : Type} [Fintype G₁] [Fintype G₂] [Nonempty G₁] [Nonempty G₂]
    [DecidableEq G₁] [DecidableEq G₂] {α : Type} (P : ProbOracleComp psSpec α)
    (op₁ : G₁ → G₁ → G₁) (op₂ : G₂ → G₂ → G₂) (e : G₁ ≃ G₂)
    (hmap : ∀ x y : G₁, e (op₁ x y) = op₂ (e x) (e y)) :
    psEval P op₁ = psEval P op₂ := by
  have hrun := ProbOracleComp.runWith_map_state (psHandler op₁) (psHandler op₂) (List.map e)
    (fun q seen => by
      cases q with
      | sample =>
        simp only [psHandler, PMF.map_comp]
        rw [← Probability.PMF.uniformOfFintype_map_equiv e, PMF.map_comp]
        congr 1; funext g
        exact (internElem_map e g seen).symm
      | mul i j =>
        simp only [psHandler, List.getElem?_map]
        cases seen[i]? with
        | none => simp [PMF.map]
        | some a =>
          cases seen[j]? with
          | none => simp [PMF.map]
          | some b =>
            simp only [Option.map_some, PMF.map, PMF.pure_bind, Function.comp_apply]
            rw [← hmap a b, internElem_map]) P []
  unfold psEval
  simp only [List.map_nil] at hrun
  rw [← hrun, PMF.map_comp]
  rfl

/-! ### Embedding PS-Model into FS-Model -/

/-- Simulate a PS-model program in the FS-model on `Fin n` (`n ≥ 1`), using private uniform
sampling for `.sample` and one FS Cayley table query for `.mul`. -/
def psToFSState {n : ℕ} [NeZero n] {α : Type} :
    ProbOracleComp psSpec α → List (Fin n) → ProbOracleComp (fsSpec n) (α × List (Fin n))
  | .pure a, seen => pure (a, seen)
  | .liftBind (.inl m) cont, seen =>
    ProbOracleComp.sample (ProbComp.unifFin m) >>= fun r =>
      psToFSState (cont r) seen
  | .liftBind (.inr .sample) cont, seen =>
    ProbOracleComp.sample (ProbComp.unifFin (n - 1)) >>= fun idx =>
      let g : Fin n := ⟨idx.val, by have := NeZero.pos n; omega⟩
      let r := internElem g seen
      psToFSState (cont r.1) r.2
  | .liftBind (.inr (.mul i j)) cont, seen =>
    match seen[i]?, seen[j]? with
    | some a, some b =>
      ProbOracleComp.query (a, b) >>= fun c =>
        let r := internElem c seen
        psToFSState (cont (some r.1)) r.2
    | _, _ => psToFSState (cont none) seen

/-- Embed a PS-model program into the FS-model on `Fin n` (`n ≥ 1`). -/
def psToFS (n : ℕ) [NeZero n] {α : Type} (P : ProbOracleComp psSpec α) :
    ProbOracleComp (fsSpec n) α :=
  Prod.fst <$> psToFSState P []

/-- Simulating a PS-model program in the FS-model preserves its exact output distribution. -/
theorem fsEval_psToFS {n : ℕ} [NeZero n] {α : Type} (P : ProbOracleComp psSpec α)
    (op : Fin n → Fin n → Fin n) :
    fsEval (psToFS n P) op = psEval P op := by
  suffices hst : ∀ (seen : List (Fin n)),
      fsEval (psToFSState P seen) op = ProbOracleComp.runWith (psHandler op) P seen by
    unfold psToFS fsEval psEval
    rw [OracleComp.evalWith_map]
    exact congrArg (PMF.map Prod.fst) (hst [])
  induction P with
  | pure a =>
    intro seen
    change OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (fsOracle op))
        (pure (a, seen)) = ProbOracleComp.runWith (psHandler op) (pure a) seen
    rw [OracleComp.evalWith_pure, ProbOracleComp.runWith_pure]
  | liftBind q cont ih =>
    intro seen
    cases q with
    | inl m =>
      change fsEval (ProbOracleComp.sample (ProbComp.unifFin m) >>= fun r =>
          psToFSState (cont r) seen) op =
        ProbOracleComp.runWith (psHandler op)
          (ProbOracleComp.sample (ProbComp.unifFin m) >>= cont) seen
      rw [fsEval, OracleComp.evalWith_bind, ProbOracleComp.runWith_bind,
        ProbOracleComp.evalWith_sumHandler_unifOracle_sample]
      simp only [ProbOracleComp.runWith_sample, PMF.bind_map]
      congr 1; funext r
      exact ih r seen
    | inr pq =>
      cases pq with
      | sample =>
        change fsEval (ProbOracleComp.sample (ProbComp.unifFin (n - 1)) >>= fun idx =>
            let g : Fin n := ⟨idx.val, by have := NeZero.pos n; omega⟩
            let r := internElem g seen
            psToFSState (cont r.1) r.2) op =
          ProbOracleComp.runWith (psHandler op)
            (ProbOracleComp.query PSQuery.sample >>= cont) seen
        rw [fsEval, OracleComp.evalWith_bind, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_query, ProbOracleComp.evalWith_sumHandler_unifOracle_sample]
        simp only [psHandler, PMF.bind_map]
        have hn : n - 1 + 1 = n := Nat.sub_add_cancel (NeZero.pos n)
        let eFin : Fin (n - 1 + 1) ≃ Fin n := finCongr hn
        have heq : (ProbComp.eval (ProbComp.unifFin (n - 1))).map eFin =
            Probability.PMF.uniformOfFintype (Fin n) := by
          rw [ProbComp.eval_unifFin]
          exact Probability.PMF.uniformOfFintype_map_equiv eFin
        rw [← heq, PMF.bind_map]
        congr 1; funext idx
        exact ih (internElem (eFin idx) seen).1 (internElem (eFin idx) seen).2
      | mul i j =>
        rw [psToFSState]
        have hlb : (PFunctor.FreeM.liftBind (Sum.inr (PSQuery.mul i j)) cont :
            ProbOracleComp psSpec α) = ProbOracleComp.query (PSQuery.mul i j) >>= cont := rfl
        rw [hlb]
        rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
        simp only [psHandler]
        cases hi : seen[i]? <;> cases hj : seen[j]? <;> simp only [PMF.pure_bind]
        · exact ih none seen
        · exact ih none seen
        · exact ih none seen
        · rename_i a b
          rw [fsEval, OracleComp.evalWith_bind]
          have hq : OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (fsOracle op))
              (ProbOracleComp.query (a, b)) = PMF.pure (op a b) := by
            simp [ProbOracleComp.query, OracleComp.evalWith_query, OracleComp.sumHandler, fsOracle]
          rw [hq, PMF.pure_bind]
          exact ih (some (internElem (op a b) seen).1) (internElem (op a b) seen).2

/-- `psToFS` preserves worst-case query bounds (at most as many FS queries as PS queries). -/
theorem isQueryBounded_psToFS {n : ℕ} [NeZero n] {α : Type} {P : ProbOracleComp psSpec α}
    {q : ℕ} (hq : ProbOracleComp.IsQueryBounded P q) :
    ProbOracleComp.IsQueryBounded (psToFS n P) q := by
  suffices hst : ∀ (seen : List (Fin n)),
      ProbOracleComp.IsQueryBounded (psToFSState P seen) q by
    unfold psToFS
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (hst [])
  induction P generalizing q with
  | pure a =>
    intro seen
    exact OracleComp.IsCostBounded.pure _ _
  | liftBind req cont ih =>
    intro seen
    dsimp only [ProbOracleComp.IsQueryBounded, OracleComp.IsQueryBounded] at hq
    rw [OracleComp.IsCostBounded.liftBind_iff] at hq
    obtain ⟨hle, hcont⟩ := hq
    cases req with
    | inl k =>
      have hcost : Sum.elim (fun _ : ℕ => 0) (fun _ : PSQuery => 1) (Sum.inl k) = 0 := rfl
      rw [hcost, Nat.sub_zero] at hcont
      have hstep := (ProbOracleComp.IsQueryBounded.sample (spec := fsSpec n)
        (ProbComp.unifFin k)).bind fun r => ih r (hcont r) seen
      simpa only [psToFSState, zero_add] using hstep
    | inr pq =>
      have hcost : Sum.elim (fun _ : ℕ => 0) (fun _ : PSQuery => 1) (Sum.inr pq) = 1 := rfl
      rw [hcost] at hle hcont
      cases pq with
      | sample =>
        have hstep := (ProbOracleComp.IsQueryBounded.sample (spec := fsSpec n)
          (ProbComp.unifFin (n - 1))).bind fun idx =>
            let g : Fin n := ⟨idx.val, by have := NeZero.pos n; omega⟩
            let r := internElem g seen
            ih r.1 (hcont r.1) r.2
        exact hstep.mono (by omega)
      | mul i j =>
        rw [psToFSState]
        cases seen[i]? <;> cases seen[j]?
        · exact (ih none (hcont none) seen).mono (by omega)
        · exact (ih none (hcont none) seen).mono (by omega)
        · exact (ih none (hcont none) seen).mono (by omega)
        · rename_i a b
          have hstep := (ProbOracleComp.IsQueryBounded.query (spec := fsSpec n) (a, b)).bind
            fun c => ih (some (internElem c seen).1) (hcont _) (internElem c seen).2
          exact hstep.mono (by omega)

/-! ### Cost-Enforced Structured Oracle RAM -/

/-- State of an Oracle RAM: scalar registers `regs : ℕ → ℕ` and random-access arrays
`arrs : ℕ → ℕ → ℕ`. -/
@[ext]
structure RAMState where
  /-- Scalar register file. -/
  regs : ℕ → ℕ
  /-- Indexed random-access array bank (`arrs arrId idx`). -/
  arrs : ℕ → ℕ → ℕ

/-- The all-zero initial RAM state. -/
def RAMState.empty : RAMState where
  regs _ := 0
  arrs _ _ := 0

/-- Update scalar register `r` to `v`. -/
def RAMState.setReg (s : RAMState) (r v : ℕ) : RAMState where
  regs i := if i = r then v else s.regs i
  arrs := s.arrs

/-- Update array `a` at index `idx` to `v`. -/
def RAMState.setArr (s : RAMState) (a idx v : ℕ) : RAMState where
  regs := s.regs
  arrs id i := if id = a ∧ i = idx then v else s.arrs id i

@[simp]
theorem RAMState.setReg_regs_same (s : RAMState) (r v : ℕ) :
    (s.setReg r v).regs r = v := by
  simp [setReg]

@[simp]
theorem RAMState.setReg_regs_ne (s : RAMState) {r r' : ℕ} (h : r' ≠ r) (v : ℕ) :
    (s.setReg r v).regs r' = s.regs r' := by
  simp [setReg, h]

@[simp]
theorem RAMState.setReg_arrs (s : RAMState) (r v : ℕ) :
    (s.setReg r v).arrs = s.arrs := by
  rfl

@[simp]
theorem RAMState.setArr_regs (s : RAMState) (a idx v : ℕ) :
    (s.setArr a idx v).regs = s.regs := by
  rfl

@[simp]
theorem RAMState.setArr_arrs_same (s : RAMState) (a idx v : ℕ) :
    (s.setArr a idx v).arrs a idx = v := by
  simp [setArr]

@[simp]
theorem RAMState.setArr_arrs_ne_arr (s : RAMState) {a a' : ℕ} (h : a' ≠ a) (idx idx' v : ℕ) :
    (s.setArr a idx v).arrs a' idx' = s.arrs a' idx' := by
  simp [setArr, h]

@[simp]
theorem RAMState.setArr_arrs_ne_idx (s : RAMState) (a : ℕ) {idx idx' : ℕ} (h : idx' ≠ idx) (v : ℕ) :
    (s.setArr a idx v).arrs a idx' = s.arrs a idx' := by
  simp [setArr, h]

/-- Primitive arithmetic, comparison, and array-load expressions in the Oracle RAM. No arbitrary
Lean functions can appear inside `RAMExpr`. -/
inductive RAMExpr : Type where
  /-- Natural-number constant. -/
  | const (n : ℕ)
  /-- Read scalar register `r`. -/
  | reg (r : ℕ)
  /-- Read array `a` at index `idx`. -/
  | load (a : ℕ) (idx : RAMExpr)
  /-- Addition `e₁ + e₂`. -/
  | add (e₁ e₂ : RAMExpr)
  /-- Truncated subtraction `e₁ - e₂`. -/
  | sub (e₁ e₂ : RAMExpr)
  /-- Multiplication `e₁ * e₂`. -/
  | mul (e₁ e₂ : RAMExpr)
  /-- Euclidean quotient `e₁ / e₂`. -/
  | div (e₁ e₂ : RAMExpr)
  /-- Euclidean remainder `e₁ % e₂`. -/
  | mod (e₁ e₂ : RAMExpr)
  /-- Equality test (`1` if `e₁ = e₂`, else `0`). -/
  | eq (e₁ e₂ : RAMExpr)
  /-- Strict order test (`1` if `e₁ < e₂`, else `0`). -/
  | lt (e₁ e₂ : RAMExpr)

/-- Evaluate a `RAMExpr` in state `s`. -/
@[expose]
def RAMExpr.eval (s : RAMState) : RAMExpr → ℕ
  | .const n => n
  | .reg r => s.regs r
  | .load a idx => s.arrs a (idx.eval s)
  | .add e₁ e₂ => e₁.eval s + e₂.eval s
  | .sub e₁ e₂ => e₁.eval s - e₂.eval s
  | .mul e₁ e₂ => e₁.eval s * e₂.eval s
  | .div e₁ e₂ => e₁.eval s / e₂.eval s
  | .mod e₁ e₂ => e₁.eval s % e₂.eval s
  | .eq e₁ e₂ => if e₁.eval s = e₂.eval s then 1 else 0
  | .lt e₁ e₂ => if e₁.eval s < e₂.eval s then 1 else 0

/-- Exact mechanical step cost of evaluating a `RAMExpr` (one step per primitive AST node). -/
@[expose]
def RAMExpr.cost : RAMExpr → ℕ
  | .const _ => 1
  | .reg _ => 1
  | .load _ idx => 1 + idx.cost
  | .add e₁ e₂ => 1 + e₁.cost + e₂.cost
  | .sub e₁ e₂ => 1 + e₁.cost + e₂.cost
  | .mul e₁ e₂ => 1 + e₁.cost + e₂.cost
  | .div e₁ e₂ => 1 + e₁.cost + e₂.cost
  | .mod e₁ e₂ => 1 + e₁.cost + e₂.cost
  | .eq e₁ e₂ => 1 + e₁.cost + e₂.cost
  | .lt e₁ e₂ => 1 + e₁.cost + e₂.cost

/-- Every `RAMExpr` costs at least `1` step. -/
theorem RAMExpr.cost_pos (e : RAMExpr) : 0 < e.cost := by
  cases e <;> simp [RAMExpr.cost]

@[simp] theorem RAMExpr.eval_const (s : RAMState) (n : ℕ) :
    (RAMExpr.const n).eval s = n := rfl
@[simp] theorem RAMExpr.eval_reg (s : RAMState) (r : ℕ) :
    (RAMExpr.reg r).eval s = s.regs r := rfl
@[simp] theorem RAMExpr.eval_load (s : RAMState) (a : ℕ) (idx : RAMExpr) :
    (RAMExpr.load a idx).eval s = s.arrs a (idx.eval s) := rfl
@[simp] theorem RAMExpr.eval_add (s : RAMState) (e₁ e₂ : RAMExpr) :
    (RAMExpr.add e₁ e₂).eval s = e₁.eval s + e₂.eval s := rfl
@[simp] theorem RAMExpr.eval_sub (s : RAMState) (e₁ e₂ : RAMExpr) :
    (RAMExpr.sub e₁ e₂).eval s = e₁.eval s - e₂.eval s := rfl
@[simp] theorem RAMExpr.eval_mul (s : RAMState) (e₁ e₂ : RAMExpr) :
    (RAMExpr.mul e₁ e₂).eval s = e₁.eval s * e₂.eval s := rfl
@[simp] theorem RAMExpr.eval_div (s : RAMState) (e₁ e₂ : RAMExpr) :
    (RAMExpr.div e₁ e₂).eval s = e₁.eval s / e₂.eval s := rfl
@[simp] theorem RAMExpr.eval_mod (s : RAMState) (e₁ e₂ : RAMExpr) :
    (RAMExpr.mod e₁ e₂).eval s = e₁.eval s % e₂.eval s := rfl
@[simp] theorem RAMExpr.eval_eq (s : RAMState) (e₁ e₂ : RAMExpr) :
    (RAMExpr.eq e₁ e₂).eval s = if e₁.eval s = e₂.eval s then 1 else 0 := rfl
@[simp] theorem RAMExpr.eval_lt (s : RAMState) (e₁ e₂ : RAMExpr) :
    (RAMExpr.lt e₁ e₂).eval s = if e₁.eval s < e₂.eval s then 1 else 0 := rfl

@[simp] theorem RAMExpr.cost_const (n : ℕ) : (RAMExpr.const n).cost = 1 := rfl
@[simp] theorem RAMExpr.cost_reg (r : ℕ) : (RAMExpr.reg r).cost = 1 := rfl
@[simp] theorem RAMExpr.cost_load (a : ℕ) (idx : RAMExpr) :
    (RAMExpr.load a idx).cost = 1 + idx.cost := rfl
@[simp] theorem RAMExpr.cost_add (e₁ e₂ : RAMExpr) :
    (RAMExpr.add e₁ e₂).cost = 1 + e₁.cost + e₂.cost := rfl
@[simp] theorem RAMExpr.cost_sub (e₁ e₂ : RAMExpr) :
    (RAMExpr.sub e₁ e₂).cost = 1 + e₁.cost + e₂.cost := rfl
@[simp] theorem RAMExpr.cost_mul (e₁ e₂ : RAMExpr) :
    (RAMExpr.mul e₁ e₂).cost = 1 + e₁.cost + e₂.cost := rfl
@[simp] theorem RAMExpr.cost_div (e₁ e₂ : RAMExpr) :
    (RAMExpr.div e₁ e₂).cost = 1 + e₁.cost + e₂.cost := rfl
@[simp] theorem RAMExpr.cost_mod (e₁ e₂ : RAMExpr) :
    (RAMExpr.mod e₁ e₂).cost = 1 + e₁.cost + e₂.cost := rfl
@[simp] theorem RAMExpr.cost_eq (e₁ e₂ : RAMExpr) :
    (RAMExpr.eq e₁ e₂).cost = 1 + e₁.cost + e₂.cost := rfl
@[simp] theorem RAMExpr.cost_lt (e₁ e₂ : RAMExpr) :
    (RAMExpr.lt e₁ e₂).cost = 1 + e₁.cost + e₂.cost := rfl

/-- Structured imperative Oracle RAM statements. Every primitive operation, control-flow branch,
loop iteration, random draw, and oracle query is mechanically charged. -/
inductive RAMStmt : Type where
  /-- No-op (`1` step). -/
  | skip
  /-- Register assignment `r := e`. -/
  | assign (r : ℕ) (e : RAMExpr)
  /-- Array write `a[idx] := val`. -/
  | store (a : ℕ) (idx val : RAMExpr)
  /-- Sequential composition `s₁; s₂`. -/
  | seq (s₁ s₂ : RAMStmt)
  /-- Conditional branch `if cond ≠ 0 then s₁ else s₂`. -/
  | ite (cond : RAMExpr) (s₁ s₂ : RAMStmt)
  /-- Bounded while loop: executes `body` while `cond ≠ 0`, at most `maxIter` times. -/
  | whileBound (maxIter : RAMExpr) (cond : RAMExpr) (body : RAMStmt)
  /-- Draw `r ← Uniform(Fin (bound + 1))`. -/
  | rand (r : ℕ) (bound : RAMExpr)
  /-- PS-model uniform element sample query into register `r`. -/
  | oracleSample (r : ℕ)
  /-- Cayley table multiplication query `r := e₁ * e₂`. -/
  | oracleMul (r : ℕ) (e₁ e₂ : RAMExpr)

/-- A `RAMStmt` is pure (deterministic, oracle-free) if it uses no `rand`, `oracleSample`, or
`oracleMul`. -/
@[expose]
def RAMStmt.IsPure : RAMStmt → Prop
  | .skip => True
  | .assign _ _ => True
  | .store _ _ _ => True
  | .seq s₁ s₂ => s₁.IsPure ∧ s₂.IsPure
  | .ite _ s₁ s₂ => s₁.IsPure ∧ s₂.IsPure
  | .whileBound _ _ body => body.IsPure
  | .rand _ _ => False
  | .oracleSample _ => False
  | .oracleMul _ _ _ => False

/-- Deterministic bounded-loop helper for `execPure`. -/
@[expose]
def RAMStmt.execPureLoop (step : RAMState → RAMState × ℕ) (cond : RAMExpr) :
    ℕ → RAMState → RAMState × ℕ
  | 0, s => (s, 1)
  | k + 1, s =>
    if cond.eval s ≠ 0 then
      let (s₁, c₁) := step s
      let (s₂, c₂) := execPureLoop step cond k s₁
      (s₂, cond.cost + c₁ + c₂)
    else
      (s, cond.cost + 1)

/-- Total deterministic operational semantics for pure `RAMStmt` programs, returning
`(finalState, exactSteps)`. -/
@[expose]
def RAMStmt.execPure (s : RAMState) : RAMStmt → RAMState × ℕ
  | .skip => (s, 1)
  | .assign r e => (s.setReg r (e.eval s), 1 + e.cost)
  | .store a idx val => (s.setArr a (idx.eval s) (val.eval s), 1 + idx.cost + val.cost)
  | .seq s₁ s₂ =>
    let (st₁, c₁) := s₁.execPure s
    let (st₂, c₂) := s₂.execPure st₁
    (st₂, c₁ + c₂)
  | .ite cond s₁ s₂ =>
    if cond.eval s ≠ 0 then
      let (st, c) := s₁.execPure s
      (st, cond.cost + c)
    else
      let (st, c) := s₂.execPure s
      (st, cond.cost + c)
  | .whileBound maxIter cond body =>
    let k := maxIter.eval s
    let (st, c) := execPureLoop (fun st => body.execPure st) cond k s
    (st, maxIter.cost + c)
  | .rand _ e => (s, 1 + e.cost)
  | .oracleSample _ => (s, 1)
  | .oracleMul _ e₁ e₂ => (s, 1 + e₁.cost + e₂.cost)

/-- Zero-iteration reduction for `execPureLoop`. -/
theorem RAMStmt.execPureLoop_zero (step : RAMState → RAMState × ℕ) (cond : RAMExpr)
    (s : RAMState) : RAMStmt.execPureLoop step cond 0 s = (s, 1) := rfl

/-- Successor-iteration reduction for `execPureLoop`. -/
theorem RAMStmt.execPureLoop_succ (step : RAMState → RAMState × ℕ) (cond : RAMExpr)
    (k : ℕ) (s : RAMState) :
    RAMStmt.execPureLoop step cond (k + 1) s =
      if cond.eval s ≠ 0 then
        let (s₁, c₁) := step s
        let (s₂, c₂) := execPureLoop step cond k s₁
        (s₂, cond.cost + c₁ + c₂)
      else (s, cond.cost + 1) := rfl

@[simp] theorem RAMStmt.execPure_skip (s : RAMState) :
    RAMStmt.skip.execPure s = (s, 1) := rfl

@[simp] theorem RAMStmt.execPure_assign (s : RAMState) (r : ℕ) (e : RAMExpr) :
    (RAMStmt.assign r e).execPure s = (s.setReg r (e.eval s), 1 + e.cost) := rfl

@[simp] theorem RAMStmt.execPure_store (s : RAMState) (a : ℕ) (idx val : RAMExpr) :
    (RAMStmt.store a idx val).execPure s =
      (s.setArr a (idx.eval s) (val.eval s), 1 + idx.cost + val.cost) := rfl

@[simp] theorem RAMStmt.execPure_seq (s : RAMState) (s₁ s₂ : RAMStmt) :
    (RAMStmt.seq s₁ s₂).execPure s =
      let (st₁, c₁) := s₁.execPure s
      let (st₂, c₂) := s₂.execPure st₁
      (st₂, c₁ + c₂) := rfl

@[simp] theorem RAMStmt.execPure_ite (s : RAMState) (cond : RAMExpr) (s₁ s₂ : RAMStmt) :
    (RAMStmt.ite cond s₁ s₂).execPure s =
      if cond.eval s ≠ 0 then
        let (st, c) := s₁.execPure s
        (st, cond.cost + c)
      else
        let (st, c) := s₂.execPure s
        (st, cond.cost + c) := rfl

@[simp] theorem RAMStmt.execPure_whileBound (s : RAMState) (maxIter cond : RAMExpr)
    (body : RAMStmt) :
    (RAMStmt.whileBound maxIter cond body).execPure s =
      let k := maxIter.eval s
      let (st, c) := execPureLoop (fun st => body.execPure st) cond k s
      (st, maxIter.cost + c) := rfl

@[simp] theorem RAMStmt.execPure_rand (s : RAMState) (r : ℕ) (e : RAMExpr) :
    (RAMStmt.rand r e).execPure s = (s, 1 + e.cost) := rfl

@[simp] theorem RAMStmt.execPure_oracleSample (s : RAMState) (r : ℕ) :
    (RAMStmt.oracleSample r).execPure s = (s, 1) := rfl

@[simp] theorem RAMStmt.execPure_oracleMul (s : RAMState) (r : ℕ) (e₁ e₂ : RAMExpr) :
    (RAMStmt.oracleMul r e₁ e₂).execPure s = (s, 1 + e₁.cost + e₂.cost) := rfl

/-- Loop helper compiling a bounded `while` loop into a `ProbOracleComp`. -/
def RAMStmt.compileLoop {Query : Type} {spec : Query → Type}
    (step : RAMState → ProbOracleComp spec (RAMState × ℕ × ℕ)) (cond : RAMExpr) :
    ℕ → RAMState → ProbOracleComp spec (RAMState × ℕ × ℕ)
  | 0, s => pure (s, 1, 0)
  | k + 1, s =>
    if cond.eval s ≠ 0 then
      step s >>= fun (s₁, c₁, q₁) =>
        compileLoop step cond k s₁ >>= fun (s₂, c₂, q₂) =>
          pure (s₂, cond.cost + c₁ + c₂, q₁ + q₂)
    else
      pure (s, cond.cost + 1, 0)

/-- Zero-iteration unfolding of `RAMStmt.compileLoop`. -/
theorem RAMStmt.compileLoop_zero {Query : Type} {spec : Query → Type}
    (step : RAMState → ProbOracleComp spec (RAMState × ℕ × ℕ)) (cond : RAMExpr) (s : RAMState) :
    RAMStmt.compileLoop step cond 0 s = pure (s, 1, 0) := by rfl

/-- Successor-iteration unfolding of `RAMStmt.compileLoop`. -/
theorem RAMStmt.compileLoop_succ {Query : Type} {spec : Query → Type}
    (step : RAMState → ProbOracleComp spec (RAMState × ℕ × ℕ)) (cond : RAMExpr)
    (k : ℕ) (s : RAMState) :
    RAMStmt.compileLoop step cond (k + 1) s =
      if cond.eval s ≠ 0 then
        step s >>= fun (s₁, c₁, q₁) =>
          compileLoop step cond k s₁ >>= fun (s₂, c₂, q₂) =>
            pure (s₂, cond.cost + c₁ + c₂, q₁ + q₂)
      else
        pure (s, cond.cost + 1, 0) := by rfl

/-- Compile a `RAMStmt` into the FS-model `ProbOracleComp (fsSpec n)`, returning
`(finalState, exactSteps, exactQueries)`. -/
def RAMStmt.compileFS (n : ℕ) [NeZero n] (s : RAMState) :
    RAMStmt → ProbOracleComp (fsSpec n) (RAMState × ℕ × ℕ)
  | .skip => pure (s, 1, 0)
  | .assign r e => pure (s.setReg r (e.eval s), 1 + e.cost, 0)
  | .store a idx val => pure (s.setArr a (idx.eval s) (val.eval s), 1 + idx.cost + val.cost, 0)
  | .seq s₁ s₂ =>
    s₁.compileFS n s >>= fun (st₁, c₁, q₁) =>
      s₂.compileFS n st₁ >>= fun (st₂, c₂, q₂) =>
        pure (st₂, c₁ + c₂, q₁ + q₂)
  | .ite cond s₁ s₂ =>
    if cond.eval s ≠ 0 then
      s₁.compileFS n s >>= fun (st, c, q) => pure (st, cond.cost + c, q)
    else
      s₂.compileFS n s >>= fun (st, c, q) => pure (st, cond.cost + c, q)
  | .whileBound maxIter cond body =>
    let k := maxIter.eval s
    compileLoop (fun st => body.compileFS n st) cond k s >>= fun (st, c, q) =>
      pure (st, maxIter.cost + c, q)
  | .rand r bound =>
    let b := bound.eval s
    ProbOracleComp.sample (ProbComp.unifFin b) >>= fun x =>
      pure (s.setReg r x.val, 1 + bound.cost, 0)
  | .oracleSample r =>
    ProbOracleComp.sample (ProbComp.unifFin (n - 1)) >>= fun x =>
      pure (s.setReg r (x.val % n), 1, 0)
  | .oracleMul r e₁ e₂ =>
    let v₁ : Fin n := ⟨e₁.eval s % n, Nat.mod_lt _ (NeZero.pos n)⟩
    let v₂ : Fin n := ⟨e₂.eval s % n, Nat.mod_lt _ (NeZero.pos n)⟩
    ProbOracleComp.query (v₁, v₂) >>= fun ans =>
      pure (s.setReg r ans.val, 1 + e₁.cost + e₂.cost, 1)

/-- Semantic equation for `RAMStmt.compileFS` on `.skip`. -/
theorem RAMStmt.compileFS_skip (n : ℕ) [NeZero n] (s : RAMState) :
    RAMStmt.skip.compileFS n s = pure (s, 1, 0) := by rfl

/-- Semantic equation for `RAMStmt.compileFS` on `.assign`. -/
theorem RAMStmt.compileFS_assign (n : ℕ) [NeZero n] (s : RAMState) (r : ℕ) (e : RAMExpr) :
    (RAMStmt.assign r e).compileFS n s = pure (s.setReg r (e.eval s), 1 + e.cost, 0) := by rfl

/-- Semantic equation for `RAMStmt.compileFS` on `.store`. -/
theorem RAMStmt.compileFS_store (n : ℕ) [NeZero n] (s : RAMState) (a : ℕ) (idx val : RAMExpr) :
    (RAMStmt.store a idx val).compileFS n s =
      pure (s.setArr a (idx.eval s) (val.eval s), 1 + idx.cost + val.cost, 0) := by rfl

/-- Semantic equation for `RAMStmt.compileFS` on `.seq`. -/
theorem RAMStmt.compileFS_seq (n : ℕ) [NeZero n] (s : RAMState) (s₁ s₂ : RAMStmt) :
    (RAMStmt.seq s₁ s₂).compileFS n s =
      (s₁.compileFS n s >>= fun (st₁, c₁, q₁) =>
        s₂.compileFS n st₁ >>= fun (st₂, c₂, q₂) => pure (st₂, c₁ + c₂, q₁ + q₂)) := by rfl

/-- Semantic equation for `RAMStmt.compileFS` on `.ite`. -/
theorem RAMStmt.compileFS_ite (n : ℕ) [NeZero n] (s : RAMState) (cond : RAMExpr)
    (s₁ s₂ : RAMStmt) :
    (RAMStmt.ite cond s₁ s₂).compileFS n s =
      (if cond.eval s ≠ 0 then
        s₁.compileFS n s >>= fun (st, c, q) => pure (st, cond.cost + c, q)
      else
        s₂.compileFS n s >>= fun (st, c, q) => pure (st, cond.cost + c, q)) := by rfl

/-- Semantic equation for `RAMStmt.compileFS` on `.whileBound`. -/
theorem RAMStmt.compileFS_whileBound (n : ℕ) [NeZero n] (s : RAMState)
    (maxIter cond : RAMExpr) (body : RAMStmt) :
    (RAMStmt.whileBound maxIter cond body).compileFS n s =
      (compileLoop (fun st => body.compileFS n st) cond (maxIter.eval s) s >>= fun (st, c, q) =>
        pure (st, maxIter.cost + c, q)) := by rfl

/-- Semantic equation for `RAMStmt.compileFS` on `.rand`. -/
theorem RAMStmt.compileFS_rand (n : ℕ) [NeZero n] (s : RAMState) (r : ℕ) (bound : RAMExpr) :
    (RAMStmt.rand r bound).compileFS n s =
      (ProbOracleComp.sample (ProbComp.unifFin (bound.eval s)) >>= fun x =>
        pure (s.setReg r x.val, 1 + bound.cost, 0)) := by rfl

/-- Semantic equation for `RAMStmt.compileFS` on `.oracleSample`. -/
theorem RAMStmt.compileFS_oracleSample (n : ℕ) [NeZero n] (s : RAMState) (r : ℕ) :
    (RAMStmt.oracleSample r).compileFS n s =
      (ProbOracleComp.sample (ProbComp.unifFin (n - 1)) >>= fun x =>
        pure (s.setReg r (x.val % n), 1, 0)) := by rfl

/-- Semantic equation for `RAMStmt.compileFS` on `.oracleMul`. -/
theorem RAMStmt.compileFS_oracleMul (n : ℕ) [NeZero n] (s : RAMState) (r : ℕ) (e₁ e₂ : RAMExpr) :
    (RAMStmt.oracleMul r e₁ e₂).compileFS n s =
      (ProbOracleComp.query
          (⟨e₁.eval s % n, Nat.mod_lt _ (NeZero.pos n)⟩,
           ⟨e₂.eval s % n, Nat.mod_lt _ (NeZero.pos n)⟩) >>= fun ans =>
        pure (s.setReg r ans.val, 1 + e₁.cost + e₂.cost, 1)) := by rfl

/-- Compile a `RAMStmt` into the size-oblivious PS-model `ProbOracleComp psSpec`, returning
`(finalState, exactSteps, exactQueries)`. -/
def RAMStmt.compilePS (s : RAMState) :
    RAMStmt → ProbOracleComp psSpec (RAMState × ℕ × ℕ)
  | .skip => pure (s, 1, 0)
  | .assign r e => pure (s.setReg r (e.eval s), 1 + e.cost, 0)
  | .store a idx val => pure (s.setArr a (idx.eval s) (val.eval s), 1 + idx.cost + val.cost, 0)
  | .seq s₁ s₂ =>
    s₁.compilePS s >>= fun (st₁, c₁, q₁) =>
      s₂.compilePS st₁ >>= fun (st₂, c₂, q₂) =>
        pure (st₂, c₁ + c₂, q₁ + q₂)
  | .ite cond s₁ s₂ =>
    if cond.eval s ≠ 0 then
      s₁.compilePS s >>= fun (st, c, q) => pure (st, cond.cost + c, q)
    else
      s₂.compilePS s >>= fun (st, c, q) => pure (st, cond.cost + c, q)
  | .whileBound maxIter cond body =>
    let k := maxIter.eval s
    compileLoop (fun st => body.compilePS st) cond k s >>= fun (st, c, q) =>
      pure (st, maxIter.cost + c, q)
  | .rand r bound =>
    let b := bound.eval s
    ProbOracleComp.sample (ProbComp.unifFin b) >>= fun x =>
      pure (s.setReg r x.val, 1 + bound.cost, 0)
  | .oracleSample r =>
    ProbOracleComp.query PSQuery.sample >>= fun h =>
      pure (s.setReg r h, 1, 1)
  | .oracleMul r e₁ e₂ =>
    ProbOracleComp.query (PSQuery.mul (e₁.eval s) (e₂.eval s)) >>= fun ans =>
      pure (s.setReg r (ans.getD 0), 1 + e₁.cost + e₂.cost, 1)

/-- Semantic equation for `RAMStmt.compilePS` on `.skip`. -/
theorem RAMStmt.compilePS_skip (s : RAMState) :
    RAMStmt.skip.compilePS s = pure (s, 1, 0) := by rfl

/-- Semantic equation for `RAMStmt.compilePS` on `.assign`. -/
theorem RAMStmt.compilePS_assign (s : RAMState) (r : ℕ) (e : RAMExpr) :
    (RAMStmt.assign r e).compilePS s = pure (s.setReg r (e.eval s), 1 + e.cost, 0) := by rfl

/-- Semantic equation for `RAMStmt.compilePS` on `.store`. -/
theorem RAMStmt.compilePS_store (s : RAMState) (a : ℕ) (idx val : RAMExpr) :
    (RAMStmt.store a idx val).compilePS s =
      pure (s.setArr a (idx.eval s) (val.eval s), 1 + idx.cost + val.cost, 0) := by rfl

/-- Semantic equation for `RAMStmt.compilePS` on `.seq`. -/
theorem RAMStmt.compilePS_seq (s : RAMState) (s₁ s₂ : RAMStmt) :
    (RAMStmt.seq s₁ s₂).compilePS s =
      (s₁.compilePS s >>= fun (st₁, c₁, q₁) =>
        s₂.compilePS st₁ >>= fun (st₂, c₂, q₂) => pure (st₂, c₁ + c₂, q₁ + q₂)) := by rfl

/-- Semantic equation for `RAMStmt.compilePS` on `.ite`. -/
theorem RAMStmt.compilePS_ite (s : RAMState) (cond : RAMExpr) (s₁ s₂ : RAMStmt) :
    (RAMStmt.ite cond s₁ s₂).compilePS s =
      (if cond.eval s ≠ 0 then
        s₁.compilePS s >>= fun (st, c, q) => pure (st, cond.cost + c, q)
      else
        s₂.compilePS s >>= fun (st, c, q) => pure (st, cond.cost + c, q)) := by rfl

/-- Semantic equation for `RAMStmt.compilePS` on `.whileBound`. -/
theorem RAMStmt.compilePS_whileBound (s : RAMState) (maxIter cond : RAMExpr) (body : RAMStmt) :
    (RAMStmt.whileBound maxIter cond body).compilePS s =
      (compileLoop (fun st => body.compilePS st) cond (maxIter.eval s) s >>= fun (st, c, q) =>
        pure (st, maxIter.cost + c, q)) := by rfl

/-- Semantic equation for `RAMStmt.compilePS` on `.rand`. -/
theorem RAMStmt.compilePS_rand (s : RAMState) (r : ℕ) (bound : RAMExpr) :
    (RAMStmt.rand r bound).compilePS s =
      (ProbOracleComp.sample (ProbComp.unifFin (bound.eval s)) >>= fun x =>
        pure (s.setReg r x.val, 1 + bound.cost, 0)) := by rfl

/-- Semantic equation for `RAMStmt.compilePS` on `.oracleSample`. -/
theorem RAMStmt.compilePS_oracleSample (s : RAMState) (r : ℕ) :
    (RAMStmt.oracleSample r).compilePS s =
      (ProbOracleComp.query PSQuery.sample >>= fun h => pure (s.setReg r h, 1, 1)) := by rfl

/-- Semantic equation for `RAMStmt.compilePS` on `.oracleMul`. -/
theorem RAMStmt.compilePS_oracleMul (s : RAMState) (r : ℕ) (e₁ e₂ : RAMExpr) :
    (RAMStmt.oracleMul r e₁ e₂).compilePS s =
      (ProbOracleComp.query (PSQuery.mul (e₁.eval s) (e₂.eval s)) >>= fun ans =>
        pure (s.setReg r (ans.getD 0), 1 + e₁.cost + e₂.cost, 1)) := by rfl

/-- A size-oblivious phase-iterated PS-model Oracle RAM program (`init` followed by repeated
executions of `phase` until `doneReg ≠ 0`), enabling Las Vegas / almost-surely-terminating
PS-model algorithms such as `Random-Generators` whose halting phase grows with unknown `|G|`. -/
structure PSIterProgram where
  /-- One-time initialization statement. -/
  init : RAMStmt
  /-- Single phase statement (bounded cost per phase). -/
  phase : RAMStmt
  /-- Register set to a nonzero value upon termination. -/
  doneReg : ℕ

/-- Run `P : PSIterProgram` for at most `k` phases from state `s`, returning
`some (finalState, totalSteps, totalQueries)` if `doneReg ≠ 0` is reached within `k` phases, and
`none` otherwise. -/
@[expose]
def PSIterProgram.runLoop (P : PSIterProgram) :
    ℕ → RAMState → ℕ → ℕ → ProbOracleComp psSpec (Option (RAMState × ℕ × ℕ))
  | 0, s, c, q =>
    if s.regs P.doneReg ≠ 0 then pure (some (s, c + 1, q)) else pure none
  | k + 1, s, c, q =>
    if s.regs P.doneReg ≠ 0 then
      pure (some (s, c + 1, q))
    else
      P.phase.compilePS s >>= fun (s₁, c₁, q₁) =>
        P.runLoop k s₁ (c + 1 + c₁) (q + q₁)

/-- Zero-phase unfolding of `PSIterProgram.runLoop`. -/
theorem PSIterProgram.runLoop_zero (P : PSIterProgram) (s : RAMState) (c q : ℕ) :
    P.runLoop 0 s c q =
      if s.regs P.doneReg ≠ 0 then pure (some (s, c + 1, q)) else pure none := rfl

/-- Successor-phase unfolding of `PSIterProgram.runLoop`. -/
theorem PSIterProgram.runLoop_succ (P : PSIterProgram) (k : ℕ) (s : RAMState) (c q : ℕ) :
    P.runLoop (k + 1) s c q =
      if s.regs P.doneReg ≠ 0 then
        pure (some (s, c + 1, q))
      else
        P.phase.compilePS s >>= fun (s₁, c₁, q₁) =>
          P.runLoop k s₁ (c + 1 + c₁) (q + q₁) := rfl

/-- Compile `P : PSIterProgram` for up to `maxPhases` phases starting from `s₀`. -/
@[expose]
def PSIterProgram.run (P : PSIterProgram) (maxPhases : ℕ) (s₀ : RAMState) :
    ProbOracleComp psSpec (Option (RAMState × ℕ × ℕ)) :=
  P.init.compilePS s₀ >>= fun (s₁, c₁, q₁) =>
    P.runLoop maxPhases s₁ c₁ q₁

/-- Unfolding lemma for `PSIterProgram.run`. -/
theorem PSIterProgram.run_eq (P : PSIterProgram) (maxPhases : ℕ) (s₀ : RAMState) :
    P.run maxPhases s₀ =
      (P.init.compilePS s₀ >>= fun (s₁, c₁, q₁) => P.runLoop maxPhases s₁ c₁ q₁) := rfl

private theorem compileLoop_pure {Query : Type} {spec : Query → Type}
    {body : RAMStmt}
    {step : RAMState → ProbOracleComp spec (RAMState × ℕ × ℕ)}
    (hstep : ∀ st, step st = pure ((body.execPure st).1, (body.execPure st).2, 0))
    (cond : RAMExpr) (k : ℕ) (s : RAMState) :
    RAMStmt.compileLoop step cond k s =
      pure ((RAMStmt.execPureLoop (fun st => body.execPure st) cond k s).1,
        (RAMStmt.execPureLoop (fun st => body.execPure st) cond k s).2, 0) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [RAMStmt.compileLoop, RAMStmt.execPureLoop]
    split_ifs
    · rw [hstep s, pure_bind, ih, pure_bind]
      simp
    · rfl

/-- Pure `RAMStmt` programs compile identically to `pure (execPure s, 0)` in the FS-model. -/
theorem RAMStmt.compileFS_pure {n : ℕ} [NeZero n] {p : RAMStmt} (hp : p.IsPure) (s : RAMState) :
    p.compileFS n s = pure ((p.execPure s).1, (p.execPure s).2, 0) := by
  induction p generalizing s with
  | skip => rfl
  | assign _ _ => rfl
  | store _ _ _ => rfl
  | seq s₁ s₂ ih₁ ih₂ =>
    simp only [compileFS, execPure, ih₁ hp.1 s, pure_bind, ih₂ hp.2, add_zero]
  | ite cond s₁ s₂ ih₁ ih₂ =>
    simp only [compileFS, execPure]
    split_ifs
    · simp only [ih₁ hp.1 s, pure_bind]
    · simp only [ih₂ hp.2 s, pure_bind]
  | whileBound maxIter cond body ih =>
    simp only [compileFS, execPure]
    rw [compileLoop_pure (fun st => ih hp st), pure_bind]
  | rand _ _ => exact False.elim hp
  | oracleSample _ => exact False.elim hp
  | oracleMul _ _ _ => exact False.elim hp

/-- Pure `RAMStmt` programs compile identically to `pure (execPure s, 0)` in the PS-model. -/
theorem RAMStmt.compilePS_pure {p : RAMStmt} (hp : p.IsPure) (s : RAMState) :
    p.compilePS s = pure ((p.execPure s).1, (p.execPure s).2, 0) := by
  induction p generalizing s with
  | skip => rfl
  | assign _ _ => rfl
  | store _ _ _ => rfl
  | seq s₁ s₂ ih₁ ih₂ =>
    simp only [compilePS, execPure, ih₁ hp.1 s, pure_bind, ih₂ hp.2, add_zero]
  | ite cond s₁ s₂ ih₁ ih₂ =>
    simp only [compilePS, execPure]
    split_ifs
    · simp only [ih₁ hp.1 s, pure_bind]
    · simp only [ih₂ hp.2 s, pure_bind]
  | whileBound maxIter cond body ih =>
    simp only [compilePS, execPure]
    rw [compileLoop_pure (fun st => ih hp st), pure_bind]
  | rand _ _ => exact False.elim hp
  | oracleSample _ => exact False.elim hp
  | oracleMul _ _ _ => exact False.elim hp

/-- Every execution path of `compileFS` tracks its exact query count inside the returned triple:
the number of oracle queries made is at most the reported step counter. -/
theorem RAMStmt.compileFS_queries_le_steps {n : ℕ} [NeZero n] (p : RAMStmt) (s : RAMState) :
    ∀ res ∈ (p.compileFS n s).support, res.2.2 ≤ res.2.1 := by
  induction p generalizing s with
  | skip =>
    intro res hres
    simp only [compileFS, OracleComp.support, OracleComp.supportWith_pure,
      Set.mem_singleton_iff] at hres
    subst hres; simp
  | assign r e =>
    intro res hres
    simp only [compileFS, OracleComp.support, OracleComp.supportWith_pure,
      Set.mem_singleton_iff] at hres
    subst hres; simp
  | store a idx val =>
    intro res hres
    simp only [compileFS, OracleComp.support, OracleComp.supportWith_pure,
      Set.mem_singleton_iff] at hres
    subst hres; simp
  | seq s₁ s₂ ih₁ ih₂ =>
    intro res hres
    simp only [compileFS, OracleComp.support, OracleComp.mem_supportWith_bind_iff] at hres
    rcases hres with ⟨⟨st₁, c₁, q₁⟩, h₁, ⟨st₂, c₂, q₂⟩, h₂, h₃⟩
    simp only [OracleComp.supportWith_pure, Set.mem_singleton_iff] at h₃
    subst h₃
    have hc₁ := ih₁ s _ h₁
    have hc₂ := ih₂ st₁ _ h₂
    dsimp only at *; omega
  | ite cond s₁ s₂ ih₁ ih₂ =>
    intro res hres
    simp only [compileFS] at hres
    split_ifs at hres
    · simp only [OracleComp.support, OracleComp.mem_supportWith_bind_iff,
        OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
      rcases hres with ⟨⟨st, c, q⟩, h₁, rfl⟩
      have hc := ih₁ s _ h₁; dsimp only at *; omega
    · simp only [OracleComp.support, OracleComp.mem_supportWith_bind_iff,
        OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
      rcases hres with ⟨⟨st, c, q⟩, h₁, rfl⟩
      have hc := ih₂ s _ h₁; dsimp only at *; omega
  | whileBound maxIter cond body ih =>
    intro res hres
    simp only [compileFS, OracleComp.support, OracleComp.mem_supportWith_bind_iff,
      OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
    rcases hres with ⟨⟨st, c, q⟩, hloop, rfl⟩
    suffices hl : ∀ (k : ℕ) (st₀ : RAMState) (r : RAMState × ℕ × ℕ),
        r ∈ (compileLoop (fun x => body.compileFS n x) cond k st₀).support → r.2.2 ≤ r.2.1 by
      have h := hl _ s _ hloop; dsimp only at *; omega
    intro k
    induction k with
    | zero =>
      intro st₀ r hr
      simp only [compileLoop, OracleComp.support, OracleComp.supportWith_pure,
        Set.mem_singleton_iff] at hr
      subst hr; simp
    | succ k ihk =>
      intro st₀ r hr
      simp only [compileLoop] at hr
      split_ifs at hr
      · simp only [OracleComp.support, OracleComp.mem_supportWith_bind_iff,
          OracleComp.supportWith_pure, Set.mem_singleton_iff] at hr
        rcases hr with ⟨⟨s₁, c₁, q₁⟩, h₁, ⟨s₂, c₂, q₂⟩, h₂, rfl⟩
        have hc₁ := ih st₀ _ h₁
        have hc₂ := ihk s₁ _ h₂
        dsimp only at *; omega
      · simp only [OracleComp.support, OracleComp.supportWith_pure,
          Set.mem_singleton_iff] at hr
        subst hr; simp
  | rand r bound =>
    intro res hres
    simp only [compileFS, OracleComp.support, OracleComp.mem_supportWith_bind_iff,
      OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
    rcases hres with ⟨_, _, rfl⟩
    simp
  | oracleSample r =>
    intro res hres
    simp only [compileFS, OracleComp.support, OracleComp.mem_supportWith_bind_iff,
      OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
    rcases hres with ⟨_, _, rfl⟩
    simp
  | oracleMul r e₁ e₂ =>
    intro res hres
    simp only [compileFS, OracleComp.support, OracleComp.mem_supportWith_bind_iff,
      OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
    rcases hres with ⟨_, _, rfl⟩
    dsimp only; omega

private theorem compileLoop_transcript_length {n : ℕ} [NeZero n]
    {State : Type} (oracle : (q : Fin n × Fin n) → StateT State PMF (fsSpec n q))
    {body : RAMStmt}
    (hbody : ∀ (s : RAMState)
      {st st' : State} {res : RAMState × ℕ × ℕ} {tr : OracleComp.Transcript (fsSpec n)},
      (res, st', tr) ∈
        (ProbOracleComp.runWith (OracleComp.withTranscript oracle) (body.compileFS n s)
          (st, [])).support → tr.length = res.2.2)
    (cond : RAMExpr) (k : ℕ) (s : RAMState)
    {st st' : State} {res : RAMState × ℕ × ℕ} {tr : OracleComp.Transcript (fsSpec n)}
    (hmem : (res, st', tr) ∈
      (ProbOracleComp.runWith (OracleComp.withTranscript oracle)
        (RAMStmt.compileLoop (fun x => body.compileFS n x) cond k s) (st, [])).support) :
    tr.length = res.2.2 := by
  induction k generalizing s st st' res tr with
  | zero =>
    simp only [RAMStmt.compileLoop, ProbOracleComp.runWith_pure, PMF.support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨rfl, _, rfl⟩ := hmem
    rfl
  | succ k ih =>
    simp only [RAMStmt.compileLoop] at hmem
    split_ifs at hmem
    · rw [ProbOracleComp.runWith_bind] at hmem
      obtain ⟨⟨⟨s₁, c₁, q₁⟩, st₁, tr₁⟩, h₁, hrest⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
      have hlen₁ : tr₁.length = q₁ := hbody s h₁
      rw [ProbOracleComp.runWith_bind] at hrest
      obtain ⟨⟨⟨s₂, c₂, q₂⟩, st₂, tr₂⟩, h₂, hfin⟩ := (PMF.mem_support_bind_iff _ _ _).mp hrest
      simp only [ProbOracleComp.runWith_pure, PMF.support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq] at hfin
      obtain ⟨rfl, _, rfl⟩ := hfin
      have hshift := ProbOracleComp.run_interpret_withTranscript_append oracle
        (RAMStmt.compileLoop (fun x => body.compileFS n x) cond k s₁) st₁ tr₁
      rw [hshift, PMF.mem_support_map_iff] at h₂
      obtain ⟨⟨r, stx, trx⟩, hx, hEq⟩ := h₂
      simp only [Prod.mk.injEq] at hEq
      obtain ⟨rfl, rfl, rfl⟩ := hEq
      have hlen₂ : trx.length = q₂ := ih s₁ hx
      simp [List.length_append, hlen₁, hlen₂, Nat.add_comm]
    · simp only [ProbOracleComp.runWith_pure, PMF.support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq] at hmem
      obtain ⟨rfl, _, rfl⟩ := hmem
      rfl

/-- Every logged execution of `p.compileFS n s` against any stateful FS-oracle makes exactly
`res.2.2` external queries. -/
theorem RAMStmt.compileFS_transcript_length {n : ℕ} [NeZero n] (p : RAMStmt) (s : RAMState)
    {State : Type} (oracle : (q : Fin n × Fin n) → StateT State PMF (fsSpec n q))
    {st st' : State} {res : RAMState × ℕ × ℕ} {tr : OracleComp.Transcript (fsSpec n)}
    (hmem : (res, st', tr) ∈
      (ProbOracleComp.runWith (OracleComp.withTranscript oracle) (p.compileFS n s)
        (st, [])).support) :
    tr.length = res.2.2 := by
  induction p generalizing s st st' res tr with
  | skip =>
    simp only [compileFS, ProbOracleComp.runWith_pure, PMF.support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨rfl, _, rfl⟩ := hmem; rfl
  | assign _ _ =>
    simp only [compileFS, ProbOracleComp.runWith_pure, PMF.support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨rfl, _, rfl⟩ := hmem; rfl
  | store _ _ _ =>
    simp only [compileFS, ProbOracleComp.runWith_pure, PMF.support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨rfl, _, rfl⟩ := hmem; rfl
  | seq s₁ s₂ ih₁ ih₂ =>
    dsimp only [compileFS] at hmem
    rw [ProbOracleComp.runWith_bind] at hmem
    obtain ⟨⟨⟨st₁, c₁, q₁⟩, o₁, tr₁⟩, h₁, hrest⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
    have hlen₁ := ih₁ s h₁
    dsimp only at hrest
    rw [ProbOracleComp.runWith_bind] at hrest
    obtain ⟨⟨⟨st₂, c₂, q₂⟩, o₂, tr₂⟩, h₂, hfin⟩ := (PMF.mem_support_bind_iff _ _ _).mp hrest
    simp only [ProbOracleComp.runWith_pure, PMF.support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hfin
    obtain ⟨rfl, _, rfl⟩ := hfin
    have hshift := ProbOracleComp.run_interpret_withTranscript_append oracle
      (s₂.compileFS n st₁) o₁ tr₁
    rw [hshift, PMF.mem_support_map_iff] at h₂
    obtain ⟨⟨r, ox, trx⟩, hx, hEq⟩ := h₂
    simp only [Prod.mk.injEq] at hEq
    obtain ⟨rfl, rfl, rfl⟩ := hEq
    have hlen₂ := ih₂ st₁ hx
    simp [List.length_append, hlen₁, hlen₂, Nat.add_comm]
  | ite cond s₁ s₂ ih₁ ih₂ =>
    simp only [compileFS] at hmem
    split_ifs at hmem
    · rw [ProbOracleComp.runWith_bind] at hmem
      obtain ⟨⟨⟨st₁, c₁, q₁⟩, o₁, tr₁⟩, h₁, hfin⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
      simp only [ProbOracleComp.runWith_pure, PMF.support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq] at hfin
      obtain ⟨rfl, _, rfl⟩ := hfin
      simpa using ih₁ s h₁
    · rw [ProbOracleComp.runWith_bind] at hmem
      obtain ⟨⟨⟨st₁, c₁, q₁⟩, o₁, tr₁⟩, h₁, hfin⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
      simp only [ProbOracleComp.runWith_pure, PMF.support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq] at hfin
      obtain ⟨rfl, _, rfl⟩ := hfin
      simpa using ih₂ s h₁
  | whileBound maxIter cond body ih =>
    simp only [compileFS, ProbOracleComp.runWith_bind] at hmem
    obtain ⟨⟨⟨st₁, c₁, q₁⟩, o₁, tr₁⟩, h₁, hfin⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
    simp only [ProbOracleComp.runWith_pure, PMF.support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hfin
    obtain ⟨rfl, _, rfl⟩ := hfin
    simpa using compileLoop_transcript_length oracle (fun x => ih x) cond (maxIter.eval s) s h₁
  | rand r bound =>
    dsimp only [compileFS] at hmem
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map] at hmem
    obtain ⟨x, _, hfin⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
    simp only [Function.comp_apply, ProbOracleComp.runWith_pure, PMF.support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hfin
    obtain ⟨rfl, _, rfl⟩ := hfin; rfl
  | oracleSample r =>
    dsimp only [compileFS] at hmem
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map] at hmem
    obtain ⟨x, _, hfin⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
    simp only [Function.comp_apply, ProbOracleComp.runWith_pure, PMF.support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hfin
    obtain ⟨rfl, _, rfl⟩ := hfin; rfl
  | oracleMul r e₁ e₂ =>
    simp only [compileFS, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      OracleComp.withTranscript] at hmem
    obtain ⟨⟨ans, o₁, tr₁⟩, h₁, hfin⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
    simp only [ProbOracleComp.runWith_pure, PMF.support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hfin
    obtain ⟨rfl, _, rfl⟩ := hfin
    simp only [PMF.mem_support_map_iff] at h₁
    obtain ⟨⟨a', o'⟩, _, hEq⟩ := h₁
    simp only [Prod.mk.injEq] at hEq
    obtain ⟨_, _, rfl⟩ := hEq
    rfl

/-- A `RAMStmt` whose FS-model execution always terminates with `queries ≤ Q` on every supported
path is structurally `ProbOracleComp.IsQueryBounded` by `Q`. -/
theorem RAMStmt.compileFS_isQueryBounded_of_support {n : ℕ} [NeZero n] (p : RAMStmt)
    (s : RAMState) {Q : ℕ} (hQ : ∀ res ∈ (p.compileFS n s).support, res.2.2 ≤ Q) :
    ProbOracleComp.IsQueryBounded (p.compileFS n s) Q := by
  refine ProbOracleComp.isQueryBounded_of_length_transcript_le ?_
  intro State oracle st st' res tr hmem
  rw [p.compileFS_transcript_length s oracle hmem]
  have hsup : res ∈ (p.compileFS n s).support :=
    OracleComp.mem_supportWith_of_mem_support_runWith (oracle := _)
      (fun _ _ _ _ _ => Set.mem_univ _) hmem
  exact hQ res hsup

end Papers.arxiv_2606_23162
