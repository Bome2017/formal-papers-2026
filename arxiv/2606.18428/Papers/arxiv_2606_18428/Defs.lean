module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Kelly, Victoria S. Ordonez, Michael
   R. Geller, Yohannes Abate, "Quantum algorithm for Valiant-Vazirani reduction",
   arXiv:2606.18428, https://arxiv.org/abs/2606.18428. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Classical
public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Probability.BitString.AffineHash
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-!
# Core Definitions for the Quantum Valiant-Vazirani Reduction

Core mathematical carriers for the formalization of Kelly, Ordonez, Geller, and Abate,
*Quantum algorithm for Valiant-Vazirani reduction* (`arXiv:2606.18428`), built on canonical
`CslibFrontier` carriers (`Cslib.Logic.PL.CNF`, `Cslib.BitString.LinearHash.affineHash`, and
`Cslib.Quantum.GateCode` / `Cslib.Quantum.Circuit`).

## Main definitions

* `Papers.arxiv_2606_18428.ThreeClause`, `Papers.arxiv_2606_18428.ThreeCNF`: exact 3-literal
  clauses and 3-CNF formulas on `n` Boolean variables (Eq. `cnf`, `main.tex:176-180`), with
  clause signature classification (`main.tex:430-433`) and bridge to `Cslib.Logic.PL.CNF`.
* `Papers.arxiv_2606_18428.HashSeed`, `Papers.arxiv_2606_18428.hashEval`,
  `Papers.arxiv_2606_18428.filteredEval`, `Papers.arxiv_2606_18428.filteredCount`:
  pairwise-independent affine hash functions `h(x) = Ax + b` over `𝔽₂` and filtered Boolean
  functions `φ(x) = f(x) ∧ [h(x) = 0^k]` (`main.tex:200-235`).
* `Papers.arxiv_2606_18428.packOracleState`, `Papers.arxiv_2606_18428.ImplementsOracle`:
  three-register quantum state packing `|x⟩|w⟩|y⟩` and exact reversible oracle specification
  `U |x⟩|0⟩^{⊗ r}|y⟩ = |x⟩|0⟩^{⊗ r}|y ⊕ f(x)⟩` (Eq. `oracle`, `main.tex:328`).
* `Papers.arxiv_2606_18428.ccnotCount`, `Papers.arxiv_2606_18428.cnotCount`,
  `Papers.arxiv_2606_18428.notCount`: gate-type resource counters on `Cslib.Quantum.GateCode`.
-/

public section

namespace Papers.arxiv_2606_18428

open Cslib
open Cslib.Logic.PL
open Cslib.Quantum

/-! ### 3-CNF Formulas and Clause Signatures (`main.tex:175-192, 326, 430-433`) -/

/-- A 3-SAT clause `l₁ ∨ l₂ ∨ l₃` consisting of three literals over `Fin n`
(`main.tex:177-184`). Each literal `(i, true)` represents `x_i` and `(i, false)` represents
`¬x_i`, matching `Cslib.Logic.PL.Literal`. -/
@[ext]
structure ThreeClause (n : ℕ) where
  /-- First literal of the 3-SAT clause. -/
  lit₁ : Literal (Fin n)
  /-- Second literal of the 3-SAT clause. -/
  lit₂ : Literal (Fin n)
  /-- Third literal of the 3-SAT clause. -/
  lit₃ : Literal (Fin n)
  deriving DecidableEq

/-- Equivalence between `ThreeClause n` and triples of literals over `Fin n`. -/
def ThreeClause.equivTriple (n : ℕ) :
    ThreeClause n ≃ Literal (Fin n) × Literal (Fin n) × Literal (Fin n) where
  toFun c := (c.lit₁, c.lit₂, c.lit₃)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv c := by cases c; rfl
  right_inv t := by rcases t with ⟨a, b, c⟩; rfl

instance (n : ℕ) : Fintype (ThreeClause n) :=
  Fintype.ofEquiv _ (ThreeClause.equivTriple n).symm

/-- The total number of distinct 3-literal clauses on `n` Boolean variables is `8 * n ^ 3`
(`main.tex:326`, establishing the `O(n^3)` clause bound after deduplication). -/
theorem card_threeClause (n : ℕ) : Fintype.card (ThreeClause n) = 8 * n ^ 3 := by
  rw [Fintype.card_congr (ThreeClause.equivTriple n)]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

/-- Embed a `ThreeClause n` as a length-3 `Cslib.Logic.PL.Clause (Fin n)`. -/
def ThreeClause.toClause {n : ℕ} (c : ThreeClause n) : Clause (Fin n) :=
  [c.lit₁, c.lit₂, c.lit₃]

/-- Every `ThreeClause` embeds as a clause of exact length 3. -/
@[simp]
theorem ThreeClause.length_toClause {n : ℕ} (c : ThreeClause n) : c.toClause.length = 3 := by
  rfl

/-- The clause signature `(p₁, p₂, p₃) ∈ Bool³` recording the polarity of each literal
(`main.tex:430-433`, Figure 3). There are `2^3 = 8` clause signatures. -/
def ThreeClause.signature {n : ℕ} (c : ThreeClause n) : Bool × Bool × Bool :=
  (c.lit₁.2, c.lit₂.2, c.lit₃.2)

/-- Evaluate a 3-literal clause on an `n`-bit assignment `x : BitString n`. -/
def ThreeClause.eval {n : ℕ} (c : ThreeClause n) (x : BitString n) : Bool :=
  c.toClause.eval x

/-- Semantic evaluation of a 3-literal clause as the disjunction of its three literals. -/
theorem ThreeClause.eval_eq {n : ℕ} (c : ThreeClause n) (x : BitString n) :
    c.eval x = ((x c.lit₁.1 == c.lit₁.2) || (x c.lit₂.1 == c.lit₂.2) ||
      (x c.lit₃.1 == c.lit₃.2)) := by
  rcases c with ⟨⟨v₁, b₁⟩, ⟨v₂, b₂⟩, ⟨v₃, b₃⟩⟩
  simp only [ThreeClause.eval, ThreeClause.toClause, Clause.eval_cons, Clause.eval_nil,
    Literal.eval_mk, Bool.or_false, Bool.or_assoc]

/-- Relabel the variables of a 3-literal clause along `f : Fin n → Fin N`. -/
def ThreeClause.relabel {n N : ℕ} (f : Fin n → Fin N) (c : ThreeClause n) : ThreeClause N where
  lit₁ := (f c.lit₁.1, c.lit₁.2)
  lit₂ := (f c.lit₂.1, c.lit₂.2)
  lit₃ := (f c.lit₃.1, c.lit₃.2)

/-- Relabeling a 3-literal clause commutes with evaluation. -/
@[simp]
theorem ThreeClause.eval_relabel {n N : ℕ} (f : Fin n → Fin N) (c : ThreeClause n)
    (x : BitString N) : (c.relabel f).eval x = c.eval (x ∘ f) := by
  simp only [ThreeClause.eval_eq, ThreeClause.relabel, Function.comp_apply]

/-- A 3-CNF Boolean formula on `n` bits (`main.tex:176-180`): a conjunction of `m` exact
3-literal clauses. -/
abbrev ThreeCNF (n : ℕ) := List (ThreeClause n)

/-- Convert a `ThreeCNF n` to a `Cslib.Logic.PL.CNF (Fin n)`. -/
def ThreeCNF.toCNF {n : ℕ} (φ : ThreeCNF n) : CNF (Fin n) :=
  φ.map ThreeClause.toClause

/-- Every clause in `φ.toCNF` has length 3. -/
theorem ThreeCNF.length_eq_three_of_mem_toCNF {n : ℕ} {φ : ThreeCNF n} {c : Clause (Fin n)}
    (hc : c ∈ φ.toCNF) : c.length = 3 := by
  rcases List.mem_map.mp hc with ⟨c', _, rfl⟩
  rfl

/-- Evaluate a 3-CNF formula `f(x) = ⋀_j C_j` on `x : BitString n` (`main.tex:177`). -/
def ThreeCNF.eval {n : ℕ} (φ : ThreeCNF n) (x : BitString n) : Bool :=
  φ.toCNF.eval x

/-- Evaluation of an empty 3-CNF formula is identically `true`. -/
@[simp]
theorem ThreeCNF.eval_nil {n : ℕ} (x : BitString n) : ThreeCNF.eval ([] : ThreeCNF n) x = true := by
  rfl

/-- Evaluation of a cons 3-CNF formula is the conjunction of the head clause and tail. -/
@[simp]
theorem ThreeCNF.eval_cons {n : ℕ} (c : ThreeClause n) (φ : ThreeCNF n) (x : BitString n) :
    ThreeCNF.eval (c :: φ) x = (c.eval x && ThreeCNF.eval φ x) := by
  simp only [ThreeCNF.eval, ThreeCNF.toCNF, List.map_cons, CNF.eval_cons, ThreeClause.eval]

/-- Evaluation of a concatenated 3-CNF formula is the conjunction of its parts. -/
@[simp]
theorem ThreeCNF.eval_append {n : ℕ} (φ ψ : ThreeCNF n) (x : BitString n) :
    ThreeCNF.eval (φ ++ ψ) x = (ThreeCNF.eval φ x && ThreeCNF.eval ψ x) := by
  simp only [ThreeCNF.eval, ThreeCNF.toCNF, List.map_append, CNF.eval_append]

/-- A 3-CNF formula evaluates to `true` iff every constituent 3-clause evaluates to `true`. -/
theorem ThreeCNF.eval_eq_true_iff {n : ℕ} (φ : ThreeCNF n) (x : BitString n) :
    ThreeCNF.eval φ x = true ↔ ∀ c ∈ φ, c.eval x = true := by
  induction φ with
  | nil => simp
  | cons c φ ih =>
    simp only [ThreeCNF.eval_cons, Bool.and_eq_true, ih, List.mem_cons, forall_eq_or_imp]

/-- Relabel all variables in a 3-CNF formula along `f : Fin n → Fin N`. -/
def ThreeCNF.relabel {n N : ℕ} (f : Fin n → Fin N) (φ : ThreeCNF n) : ThreeCNF N :=
  φ.map (ThreeClause.relabel f)

/-- Relabeling preserves the number of clauses. -/
@[simp]
theorem ThreeCNF.length_relabel {n N : ℕ} (f : Fin n → Fin N) (φ : ThreeCNF n) :
    (ThreeCNF.relabel f φ).length = φ.length := by
  exact List.length_map _

/-- Relabeling a 3-CNF formula commutes with evaluation. -/
@[simp]
theorem ThreeCNF.eval_relabel {n N : ℕ} (f : Fin n → Fin N) (φ : ThreeCNF n) (x : BitString N) :
    ThreeCNF.eval (ThreeCNF.relabel f φ) x = ThreeCNF.eval φ (x ∘ f) := by
  induction φ with
  | nil => rfl
  | cons c φ ih =>
    simp only [ThreeCNF.relabel, List.map_cons, ThreeCNF.eval_cons, ThreeClause.eval_relabel]
    rw [← ThreeCNF.relabel, ih]

/-- A deduplicated 3-CNF formula on `n` variables has at most `8 * n ^ 3` clauses
(`main.tex:326`). -/
theorem ThreeCNF.length_le_eight_mul_cube {n : ℕ} {φ : ThreeCNF n} (hnd : φ.Nodup) :
    φ.length ≤ 8 * n ^ 3 := by
  have hle : φ.length ≤ Fintype.card (ThreeClause n) := hnd.length_le_card
  rwa [card_threeClause] at hle

/-- The set `S = {x ∈ {0,1}^n : f(x) = 1}` of satisfying assignments (Eq. `s definition`,
`main.tex:186-190`). -/
def satisfyingSet {n : ℕ} (φ : ThreeCNF n) : Finset (BitString n) :=
  Finset.univ.filter fun x => ThreeCNF.eval φ x = true

/-- Membership characterization for `satisfyingSet`. -/
@[simp]
theorem mem_satisfyingSet {n : ℕ} (φ : ThreeCNF n) (x : BitString n) :
    x ∈ satisfyingSet φ ↔ ThreeCNF.eval φ x = true := by
  simp [satisfyingSet]

/-- The number `s = |S|` of satisfying assignments (`main.tex:188`). -/
def numSolutions {n : ℕ} (φ : ThreeCNF n) : ℕ :=
  (satisfyingSet φ).card

/-- `numSolutions φ` equals the cardinality of `satisfyingSet φ`. -/
theorem numSolutions_eq_card {n : ℕ} (φ : ThreeCNF n) :
    numSolutions φ = (satisfyingSet φ).card := by
  rfl

/-- `s = |S|` lies in `{0, 1, ..., 2^n}` (`main.tex:192`). -/
theorem numSolutions_le_two_pow {n : ℕ} (φ : ThreeCNF n) : numSolutions φ ≤ 2 ^ n := by
  calc numSolutions φ ≤ Fintype.card (BitString n) := Finset.card_le_univ _
    _ = 2 ^ n := by simp [BitString]

/-- Satisfiability of a 3-CNF formula (`s > 0`). -/
def IsSatisfiable {n : ℕ} (φ : ThreeCNF n) : Prop :=
  0 < numSolutions φ

/-- Semantic characterization of `IsSatisfiable`. -/
theorem isSatisfiable_iff_numSolutions_pos {n : ℕ} (φ : ThreeCNF n) :
    IsSatisfiable φ ↔ 0 < numSolutions φ := by
  rfl

/-- Satisfiability in terms of `Cslib.Logic.PL.CNF.Satisfiable`. -/
theorem isSatisfiable_iff_toCNF {n : ℕ} (φ : ThreeCNF n) :
    IsSatisfiable φ ↔ φ.toCNF.Satisfiable := by
  simp only [IsSatisfiable, numSolutions, Finset.card_pos, Finset.Nonempty, mem_satisfyingSet,
    ThreeCNF.eval, CNF.Satisfiable]

/-- Unique satisfiability (`UNIQUE-SAT` yes-instance: `s = 1`, `main.tex:158-159, 195`). -/
def IsUniqueSat {n : ℕ} (φ : ThreeCNF n) : Prop :=
  numSolutions φ = 1

/-- Semantic characterization of `IsUniqueSat`. -/
theorem isUniqueSat_iff {n : ℕ} (φ : ThreeCNF n) : IsUniqueSat φ ↔ numSolutions φ = 1 := by
  rfl

/-- `IsUniqueSat` is decidable since `numSolutions φ` is a natural number. -/
instance instDecidableIsUniqueSat {n : ℕ} (φ : ThreeCNF n) : Decidable (IsUniqueSat φ) :=
  decidable_of_iff (numSolutions φ = 1) (isUniqueSat_iff φ).symm

/-- The `UNIQUE-SAT` promise (`s ∈ {0, 1}`, `main.tex:158, 195`). -/
def HasAtMostOneSolution {n : ℕ} (φ : ThreeCNF n) : Prop :=
  numSolutions φ ≤ 1

/-! ### Pairwise-Independent Affine Hash and Filtered Function (`main.tex:200-235`) -/

/-- The seed `(A, b)` of an affine hash function `h(x) = A x + b` over `𝔽₂`, with
`A ∈ {0,1}^{k × n}` given by its `k` rows and `b ∈ {0,1}^k` (`main.tex:204-208`). -/
abbrev HashSeed (k n : ℕ) := (Fin k → BitString n) × BitString k

/-- Evaluate the affine hash `h(x) = A x + b (mod 2)` (`main.tex:205`), reusing
`Cslib.BitString.LinearHash.affineHash`. -/
abbrev hashEval {k n : ℕ} (seed : HashSeed k n) (x : BitString n) : BitString k :=
  Cslib.BitString.LinearHash.affineHash seed x

/-- The indicator `𝟏_{h(x) = 0} = [h(x) = 0^k]` (`main.tex:212`). -/
def hashZeroIndicator {k n : ℕ} (seed : HashSeed k n) (x : BitString n) : Bool :=
  decide (hashEval seed x = 0)

/-- Characterization of `hashZeroIndicator seed x = true`. -/
@[simp]
theorem hashZeroIndicator_eq_true_iff {k n : ℕ} (seed : HashSeed k n) (x : BitString n) :
    hashZeroIndicator seed x = true ↔ hashEval seed x = 0 := by
  simp only [hashZeroIndicator, decide_eq_true_eq]

/-- The Valiant-Vazirani filtered Boolean function `φ(x) = f(x) ∧ 𝟏_{h(x) = 0}`
(Eq. `filtered`, `main.tex:212`). -/
def filteredEval {k n : ℕ} (f : BitString n → Bool) (seed : HashSeed k n)
    (x : BitString n) : Bool :=
  f x && hashZeroIndicator seed x

/-- Evaluation characterization for `filteredEval`. -/
theorem filteredEval_eq_true_iff {k n : ℕ} (f : BitString n → Bool) (seed : HashSeed k n)
    (x : BitString n) :
    filteredEval f seed x = true ↔ f x = true ∧ hashEval seed x = 0 := by
  simp only [filteredEval, Bool.and_eq_true, hashZeroIndicator_eq_true_iff]

/-- The set `{x ∈ S : h(x) = 0^k}` of filtered satisfying assignments (`main.tex:224`). -/
def filteredSolutions {k n : ℕ} (S : Finset (BitString n)) (seed : HashSeed k n) :
    Finset (BitString n) :=
  S.filter fun x => hashEval seed x = 0

/-- Membership characterization for `filteredSolutions`. -/
@[simp]
theorem mem_filteredSolutions {k n : ℕ} (S : Finset (BitString n)) (seed : HashSeed k n)
    (x : BitString n) : x ∈ filteredSolutions S seed ↔ x ∈ S ∧ hashEval seed x = 0 := by
  simp [filteredSolutions]

/-- The empty solution set filters to the empty set. -/
@[simp]
theorem filteredSolutions_empty {k n : ℕ} (seed : HashSeed k n) :
    filteredSolutions (∅ : Finset (BitString n)) seed = ∅ := by
  simp [filteredSolutions]

/-- The random variable `X = |{x ∈ S : h(x) = 0^k}|` counting satisfying assignments surviving
the hash filter (Eq. `x definition`, `main.tex:224-227`). -/
def filteredCount {k n : ℕ} (S : Finset (BitString n)) (seed : HashSeed k n) : ℕ :=
  (filteredSolutions S seed).card

/-- `filteredCount S seed` equals `(filteredSolutions S seed).card`. -/
theorem filteredCount_eq_card {k n : ℕ} (S : Finset (BitString n)) (seed : HashSeed k n) :
    filteredCount S seed = (filteredSolutions S seed).card := by
  rfl

/-- `filteredCount S seed` equals the cardinality of the filtered `Finset`. -/
theorem filteredCount_eq_card_filter {k n : ℕ} (S : Finset (BitString n)) (seed : HashSeed k n) :
    filteredCount S seed = (S.filter fun x => hashEval seed x = 0).card := by
  rfl

/-- `X` expressed as the sum of indicator variables `∑_{x ∈ S} 𝟏_{h(x) = 0}` (`main.tex:234`). -/
theorem filteredCount_eq_sum {k n : ℕ} (S : Finset (BitString n)) (seed : HashSeed k n) :
    (filteredCount S seed : ℝ) = ∑ x ∈ S, if hashEval seed x = 0 then (1 : ℝ) else 0 := by
  simp only [filteredCount, filteredSolutions, Finset.sum_boole]

/-- If `f` is unsatisfiable (`S = ∅`), then the filtered function is also unsatisfiable
(`X = 0` for every hash `h`, `main.tex:221`). -/
theorem filteredCount_empty {k n : ℕ} (seed : HashSeed k n) :
    filteredCount (∅ : Finset (BitString n)) seed = 0 := by
  simp [filteredCount, filteredSolutions]

/-- The filtered solutions of `satisfyingSet φ` coincide with `{x : filteredEval φ.eval seed x}`. -/
theorem filteredSolutions_satisfyingSet {k n : ℕ} (φ : ThreeCNF n) (seed : HashSeed k n) :
    filteredSolutions (satisfyingSet φ) seed =
      Finset.univ.filter fun x => filteredEval (ThreeCNF.eval φ) seed x = true := by
  ext x
  simp [filteredEval_eq_true_iff]

/-! ### Three-Register Quantum State Packing & Oracle Specification (`main.tex:328-334`) -/

/-- Pack three computational-basis registers into a single `(n + r + 1)`-qubit basis string:
wires `0 .. n - 1` hold data `x`, wires `n .. n + r - 1` hold ancilla workspace `w`, and
wire `n + r` holds the single output qubit `y` (`main.tex:328-334`). -/
def packOracleState (n r : ℕ) (x : BitString n) (w : BitString r) (y : Bool) :
    Fin (n + r + 1) → Bool :=
  fun i =>
    if h1 : i.1 < n then x ⟨i.1, h1⟩
    else if h2 : i.1 < n + r then w ⟨i.1 - n, by omega⟩
    else y

/-- Evaluating `packOracleState` on a data index `i < n` returns `x i`. -/
theorem packOracleState_apply_data (n r : ℕ) (x : BitString n) (w : BitString r) (y : Bool)
    (i : Fin (n + r + 1)) (hi : i.1 < n) :
    packOracleState n r x w y i = x ⟨i.1, hi⟩ := by
  simp [packOracleState, hi]

/-- Evaluating `packOracleState` on an ancilla index `n ≤ i < n + r` returns `w (i - n)`. -/
theorem packOracleState_apply_anc (n r : ℕ) (x : BitString n) (w : BitString r) (y : Bool)
    (i : Fin (n + r + 1)) (hlo : n ≤ i.1) (hhi : i.1 < n + r) :
    packOracleState n r x w y i = w ⟨i.1 - n, by omega⟩ := by
  have h1 : ¬ i.1 < n := by omega
  simp [packOracleState, h1, hhi]

/-- Evaluating `packOracleState` on the output index `i = n + r` returns `y`. -/
theorem packOracleState_apply_out (n r : ℕ) (x : BitString n) (w : BitString r) (y : Bool)
    (i : Fin (n + r + 1)) (hi : i.1 = n + r) :
    packOracleState n r x w y i = y := by
  have h1 : ¬ i.1 < n := by omega
  have h2 : ¬ i.1 < n + r := by omega
  simp [packOracleState, h1, h2]

/-- Two packed oracle states with the same ancilla and output bits agree on all wires `j ≥ n`. -/
theorem packOracleState_apply_ge (n r : ℕ) (x x' : BitString n) (w : BitString r) (y : Bool)
    (j : Fin (n + r + 1)) (hj : n ≤ j.1) :
    packOracleState n r x w y j = packOracleState n r x' w y j := by
  have hnot : ¬ j.1 < n := by omega
  simp [packOracleState, hnot]

/-- Two packed oracle states with identical data and ancilla registers agree on all wires
`j < n + r`. -/
theorem packOracleState_apply_lt (n r : ℕ) (x : BitString n) (w : BitString r) (y y' : Bool)
    (j : Fin (n + r + 1)) (hj : j.1 < n + r) :
    packOracleState n r x w y j = packOracleState n r x w y' j := by
  simp only [packOracleState, hj, ↓reduceDIte]

/-- Reading a data wire `i < n` from `packOracleState n r x w y` yields `x i`. -/
@[simp]
theorem readBit_packOracleState_data (n r : ℕ) (x : BitString n) (w : BitString r) (y : Bool)
    {i : ℕ} (hi : i < n) :
    readBit (packOracleState n r x w y) i = x ⟨i, hi⟩ := by
  rw [readBit_of_lt _ (by omega)]
  simp [packOracleState, hi]

/-- Reading an ancilla wire `n ≤ i < n + r` from `packOracleState n r x w y` yields `w (i - n)`. -/
@[simp]
theorem readBit_packOracleState_anc (n r : ℕ) (x : BitString n) (w : BitString r) (y : Bool)
    {i : ℕ} (hlo : n ≤ i) (hhi : i < n + r) :
    readBit (packOracleState n r x w y) i = w ⟨i - n, by omega⟩ := by
  rw [readBit_of_lt _ (by omega)]
  have hnot : ¬ i < n := by omega
  simp [packOracleState, hnot, hhi]

/-- Reading the output wire `n + r` from `packOracleState n r x w y` yields `y`. -/
@[simp]
theorem readBit_packOracleState_out (n r : ℕ) (x : BitString n) (w : BitString r) (y : Bool) :
    readBit (packOracleState n r x w y) (n + r) = y := by
  rw [readBit_of_lt _ (by omega)]
  have h1 : ¬ n + r < n := by omega
  simp [packOracleState, h1]

/-- Packing all zeros equals the constant-false basis state `0`. -/
theorem packOracleState_zero (n r : ℕ) :
    packOracleState n r 0 0 false = (0 : Fin (n + r + 1) → Bool) := by
  funext i
  simp only [packOracleState, Pi.zero_apply, Bool.zero_eq_false]
  split_ifs <;> rfl

/-- `packOracleState` is injective in all three register components `(x, w, y)`. -/
theorem packOracleState_injective (n r : ℕ) :
    Function.Injective fun p : BitString n × BitString r × Bool =>
      packOracleState n r p.1 p.2.1 p.2.2 := by
  rintro ⟨x₁, w₁, y₁⟩ ⟨x₂, w₂, y₂⟩ h
  have hx : x₁ = x₂ := funext fun i => by
    have := congrArg (fun z => readBit z i.1) h
    simpa [i.2] using this
  have hw : w₁ = w₂ := funext fun j => by
    have := congrArg (fun z => readBit z (n + j.1)) h
    simpa [show n ≤ n + j.1 by omega, show n + j.1 < n + r by omega] using this
  have hy : y₁ = y₂ := by
    have := congrArg (fun z => readBit z (n + r)) h
    simpa using this
  simp [hx, hw, hy]

/-- Extensionality for `packOracleState`: a basis string `z : Fin (n + r + 1) → Bool` equals
`packOracleState n r x w y` iff its data, ancilla, and output bits match. -/
theorem eq_packOracleState_iff {n r : ℕ} (z : Fin (n + r + 1) → Bool)
    (x : BitString n) (w : BitString r) (y : Bool) :
    z = packOracleState n r x w y ↔
      (∀ i : Fin n, readBit z i.1 = x i) ∧
      (∀ j : Fin r, readBit z (n + j.1) = w j) ∧
      readBit z (n + r) = y := by
  constructor
  · rintro rfl
    refine ⟨fun i => readBit_packOracleState_data n r x w y i.2, fun j => ?_,
      readBit_packOracleState_out n r x w y⟩
    have h := readBit_packOracleState_anc n r x w y (i := n + j.1) (by omega) (by omega)
    simp [h]
  · rintro ⟨hx, hw, hy⟩
    apply funext_readBit
    intro c
    by_cases h1 : c < n
    · rw [readBit_packOracleState_data n r x w y h1]
      exact hx ⟨c, h1⟩
    · by_cases h2 : c < n + r
      · rw [readBit_packOracleState_anc n r x w y (by omega) h2]
        have := hw ⟨c - n, by omega⟩
        simpa [show n + (c - n) = c by omega] using this
      · by_cases h3 : c = n + r
        · subst h3
          rw [readBit_packOracleState_out, hy]
        · rw [readBit_of_le z (by omega), readBit_of_le _ (by omega)]

/-- A classical reversible gate list `gs` implements the Boolean oracle `f : BitString n → Bool`
with `r` clean ancilla qubits (Eq. `oracle`, `main.tex:328`):
`U |x⟩|0⟩^{⊗ r}|y⟩ = |x⟩|0⟩^{⊗ r}|y ⊕ f(x)⟩` on `Cslib.Quantum.Qubits (n + r + 1)`. -/
def ImplementsOracle (n r : ℕ) (f : BitString n → Bool) (gs : List GateCode) : Prop :=
  GateCode.IsClassical (n + r + 1) gs ∧
    ∀ (x : BitString n) (y : Bool),
      (Circuit.ofCodes (n + r + 1) gs).eval (ket (packOracleState n r x 0 y)) =
        ket (packOracleState n r x 0 (y ^^ f x))

/-- Characterization of `ImplementsOracle` in terms of `GateCode.classicalRun`. -/
theorem implementsOracle_of_classicalRun {n r : ℕ} {f : BitString n → Bool} {gs : List GateCode}
    (hcl : GateCode.IsClassical (n + r + 1) gs)
    (hrun : ∀ (x : BitString n) (y : Bool),
      GateCode.classicalRun gs (packOracleState n r x 0 y) =
        packOracleState n r x 0 (y ^^ f x)) :
    ImplementsOracle n r f gs := by
  refine ⟨hcl, fun x y => ?_⟩
  rw [Circuit.eval_ofCodes_ket hcl, hrun]

/-- An oracle circuit satisfying `ImplementsOracle` is classical (`GateCode.IsClassical`). -/
theorem ImplementsOracle.isClassical {n r : ℕ} {f : BitString n → Bool} {gs : List GateCode}
    (h : ImplementsOracle n r f gs) : GateCode.IsClassical (n + r + 1) gs :=
  h.1

/-- Action of an `ImplementsOracle` circuit on basis states `|x⟩|0⟩^{⊗ r}|y⟩`. -/
theorem ImplementsOracle.eval_ket {n r : ℕ} {f : BitString n → Bool} {gs : List GateCode}
    (h : ImplementsOracle n r f gs) (x : BitString n) (y : Bool) :
    (Circuit.ofCodes (n + r + 1) gs).eval (ket (packOracleState n r x 0 y)) =
      ket (packOracleState n r x 0 (y ^^ f x)) :=
  h.2 x y

/-- Classical bitstring action of an `ImplementsOracle` circuit on `packOracleState n r x 0 y`. -/
theorem ImplementsOracle.classicalRun_eq {n r : ℕ} {f : BitString n → Bool} {gs : List GateCode}
    (h : ImplementsOracle n r f gs) (x : BitString n) (y : Bool) :
    GateCode.classicalRun gs (packOracleState n r x 0 y) =
      packOracleState n r x 0 (y ^^ f x) := by
  have hket := h.2 x y
  rw [Circuit.eval_ofCodes_ket h.1] at hket
  have h0 := congrArg (fun ψ : Qubits (n + r + 1) =>
    ψ.ofLp (packOracleState n r x 0 (y ^^ f x))) hket
  simp [ket_apply] at h0
  exact h0.symm

/-! ### Reversible Gate-Type Resource Counters (`main.tex:447-461`) -/

/-- Count the number of CCNOT (Toffoli, 2-control classical) gates in a gate-code list. -/
def ccnotCount (gs : List GateCode) : ℕ :=
  gs.countP fun g => !g.1 && decide (g.2.2.length = 2)

/-- Count the number of CNOT (1-control classical) gates in a gate-code list. -/
def cnotCount (gs : List GateCode) : ℕ :=
  gs.countP fun g => !g.1 && decide (g.2.2.length = 1)

/-- Count the number of NOT (0-control classical `σ^x`) gates in a gate-code list. -/
def notCount (gs : List GateCode) : ℕ :=
  gs.countP fun g => !g.1 && decide (g.2.2.length = 0)

@[simp]
theorem ccnotCount_nil : ccnotCount [] = 0 := by rfl

@[simp]
theorem ccnotCount_cons (g : GateCode) (gs : List GateCode) :
    ccnotCount (g :: gs) =
      (if (!g.1 && decide (g.2.2.length = 2)) then 1 else 0) + ccnotCount gs := by
  simp only [ccnotCount, List.countP_cons]
  split_ifs <;> omega

@[simp]
theorem ccnotCount_append (gs hs : List GateCode) :
    ccnotCount (gs ++ hs) = ccnotCount gs + ccnotCount hs := by
  exact List.countP_append

@[simp]
theorem ccnotCount_reverse (gs : List GateCode) :
    ccnotCount gs.reverse = ccnotCount gs := by
  exact List.countP_reverse

@[simp]
theorem cnotCount_nil : cnotCount [] = 0 := by rfl

@[simp]
theorem cnotCount_append (gs hs : List GateCode) :
    cnotCount (gs ++ hs) = cnotCount gs + cnotCount hs := by
  exact List.countP_append

@[simp]
theorem cnotCount_reverse (gs : List GateCode) :
    cnotCount gs.reverse = cnotCount gs := by
  exact List.countP_reverse

@[simp]
theorem notCount_nil : notCount [] = 0 := by rfl

@[simp]
theorem notCount_append (gs hs : List GateCode) :
    notCount (gs ++ hs) = notCount gs + notCount hs := by
  exact List.countP_append

@[simp]
theorem notCount_reverse (gs : List GateCode) :
    notCount gs.reverse = notCount gs := by
  exact List.countP_reverse

end Papers.arxiv_2606_18428

end
