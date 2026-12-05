module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lijie Chen, Yang Hu, and Hanlin Ren, "New
   Algebrization Barriers to Circuit Lower Bounds via Communication Complexity of Missing-String",
   lipics-itcs-2026-37, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2026.37. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Basic
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Circuit.Boolean.Oracle
public import CslibFrontier.Computability.Communication.Protocol
public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Oracle
public import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.RingTheory.AdjoinRoot

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
import CslibFrontier.Foundations.Data.BitString.List
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Algebrization Barriers via XOR-Missing-String

This module defines the problems, communication models, finite-field multilinear extension
oracles, relativized complexity classes, and oracle circuit classes used throughout the
formalization of *New Algebrization Barriers to Circuit Lower Bounds via Communication Complexity
of Missing-String* (LIPIcs ITCS 2026, doi:10.4230/LIPIcs.ITCS.2026.37).

## Main definitions

- Problem 1 (`MissingString`) and Problem 2 (`XorMissingString`, with totality
  `xorMissingString_total`).
- Definition 10 (`SearchProblem`, `SearchProblem.IsTotal`).
- Definition 16 (`PostBPPProtocol`, `PostBPPProtocol.Solves`,
  `PostBPPProtocol.IsPseudodeterministic`), plus list-solver generalization
  (`PostBPPListProtocol`) and robust FMA communication protocols (`FMACommProtocol`,
  `FMACommProtocol.IsRobust`) for Lemma 8.
- Definition 19 (`ApproxMajorityCover`, `ApproxMajorityCover.Solves`, plus list-solver
  `ApproxMajorityListCover`).
- Definition 13 (`Oracle` = `Language Bool`, with first-bit splits `oracleHalf0`, `oracleHalf1`)
  and Definition 14 (`FiniteFieldSpec`, `MleQuery`, `mleEval`, `mleOracle`) using
  `Cslib.BitString.multilinearExtension`.
- Definitions 11 and 12 (`PromisePostBPP`, `PromisePostBPEWithOracle`, `PromiseMAInterCoMA`,
  `PromiseMAEWithOracle`, `BPEWithOracle`, `EWithOracle`, `RobustMAEWithOracle`).
- Oracle circuit wire-size classes (`oracleCircuitWireSize`, `PromiseOracleSIZE`,
  `IOOracleSIZE`, `IOLinearOracleSIZE`, `LinearOracleSIZE`, `OracleSIZE`).
-/

public section

namespace Papers.lipics_itcs_2026_37

open Cslib Cslib.Communication Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
  Cslib.Probability Turing Turing.MultiTapeTM Turing.MultiTapePTM

/-! ### Search Problems, Missing-String, and XOR-Missing-String (Def 10, Problems 1–2) -/

/-- A two-party search problem over domain `X × Y` and range `O` specified by its set of valid
triples `(x, y, s)` (Definition 10). -/
@[ext]
structure SearchProblem (X Y O : Type*) where
  /-- Set of valid triples `(x, y, s)` where `s` is a valid solution for `(x, y)`. -/
  valid : Set (X × Y × O)

/-- Valid-solution relation `f.rel x y s` indicating that `s` is a valid solution for `(x, y)`. -/
@[expose]
def SearchProblem.rel {X Y O : Type*} (f : SearchProblem X Y O) (x : X) (y : Y) (s : O) : Prop :=
  (x, y, s) ∈ f.valid

/-- A search problem is *total* when every input `(x, y)` admits at least one valid solution
(Definition 10). -/
@[expose]
def SearchProblem.IsTotal {X Y O : Type*} (f : SearchProblem X Y O) : Prop :=
  ∀ x y, ∃ s, f.rel x y s

/-- Bitwise XOR on length-`n` bitstrings. -/
@[expose]
def xorBitString {n : ℕ} (x y : BitString n) : BitString n :=
  fun i => xor (x i) (y i)

@[simp]
theorem xorBitString_apply {n : ℕ} (x y : BitString n) (i : Fin n) :
    xorBitString x y i = xor (x i) (y i) :=
  rfl

theorem xorBitString_comm {n : ℕ} (x y : BitString n) :
    xorBitString x y = xorBitString y x := by
  funext i
  exact Bool.xor_comm (x i) (y i)

theorem xorBitString_assoc {n : ℕ} (x y z : BitString n) :
    xorBitString (xorBitString x y) z = xorBitString x (xorBitString y z) := by
  funext i
  exact Bool.xor_assoc (x i) (y i) (z i)

@[simp]
theorem xorBitString_self {n : ℕ} (x : BitString n) :
    xorBitString x x = fun _ => false := by
  funext i
  exact Bool.xor_self (x i)

@[simp]
theorem xorBitString_false_left {n : ℕ} (x : BitString n) :
    xorBitString (fun _ => false) x = x := by
  funext i
  exact Bool.false_xor (x i)

@[simp]
theorem xorBitString_false_right {n : ℕ} (x : BitString n) :
    xorBitString x (fun _ => false) = x := by
  funext i
  exact Bool.xor_false (x i)

theorem xorBitString_eq_iff {n : ℕ} (x y s : BitString n) :
    xorBitString x y = s ↔ xorBitString (xorBitString x s) y = (fun _ => false) := by
  constructor
  · intro h
    funext i
    have hi : xor (x i) (y i) = s i := congrFun h i
    cases hx : x i <;> cases hy : y i <;> simp_all
  · intro h
    funext i
    have hi : xor (xor (x i) (s i)) (y i) = false := congrFun h i
    cases hx : x i <;> cases hy : y i <;> cases hs : s i <;> simp_all

/-- Problem 1 (`Missing-String(n, m)`): given a list `x : Fin m → BitString n` of `m` length-`n`
strings, find `s : BitString n` not appearing in the list. -/
@[expose]
def MissingString (n m : ℕ) : (Fin m → BitString n) → BitString n → Prop :=
  fun x s => ∀ i : Fin m, s ≠ x i

/-- `Missing-String(n, m)` is total whenever `m < 2 ^ n`. -/
theorem missingString_total {n m : ℕ} (hm : m < 2 ^ n) (x : Fin m → BitString n) :
    ∃ s : BitString n, MissingString n m x s := by
  classical
  have hcard : (Finset.univ.image x).card < (Finset.univ : Finset (BitString n)).card := by
    calc (Finset.univ.image x).card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
      _ = m := by simp
      _ < 2 ^ n := hm
      _ = (Finset.univ : Finset (BitString n)).card := by simp
  obtain ⟨s, _, hs⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨s, fun i heq => hs ?_⟩
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq.symm⟩

/-- The input type for one player in `XOR-Missing-String(n, m)`: a list of `m` strings of
length `n`. -/
abbrev XorList (n m : ℕ) : Type := Fin m → BitString n

theorem XorList.card (n m : ℕ) : Fintype.card (XorList n m) = 2 ^ (n * m) := by
  simp only [XorList, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← Nat.pow_mul]

/-- Problem 2 (`XOR-Missing-String(n, m)`): Alice receives `X : Fin m → BitString n`, Bob receives
`Y : Fin m → BitString n`, and a valid solution is `s : BitString n` such that
`s ≠ xorBitString (X i) (Y j)` for all `i, j : Fin m`. -/
@[expose]
def xorMissingString (n m : ℕ) : SearchProblem (XorList n m) (XorList n m) (BitString n) where
  valid := {p | ∀ i j : Fin m, p.2.2 ≠ xorBitString (p.1 i) (p.2.1 j)}

theorem xorMissingString_rel_iff {n m : ℕ} (X Y : XorList n m) (s : BitString n) :
    (xorMissingString n m).rel X Y s ↔ ∀ i j : Fin m, s ≠ xorBitString (X i) (Y j) :=
  Iff.rfl

/-- `XOR-Missing-String(n, m)` is a total search problem whenever `m ^ 2 < 2 ^ n`
(equivalently `m < 2 ^ (n / 2)`). -/
theorem xorMissingString_total {n m : ℕ} (hm : m ^ 2 < 2 ^ n) :
    (xorMissingString n m).IsTotal := by
  classical
  intro X Y
  let f : Fin m × Fin m → BitString n := fun p => xorBitString (X p.1) (Y p.2)
  have hcard : (Finset.univ.image f).card < (Finset.univ : Finset (BitString n)).card := by
    calc (Finset.univ.image f).card
        ≤ (Finset.univ : Finset (Fin m × Fin m)).card := Finset.card_image_le
      _ = m * m := by simp
      _ = m ^ 2 := (sq m).symm
      _ < 2 ^ n := hm
      _ = (Finset.univ : Finset (BitString n)).card := by simp
  obtain ⟨s, _, hs⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨s, fun i j heq => hs ?_⟩
  exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, heq.symm⟩

/-! ### PostBPP Communication Protocols & Approximate Majority Covers (Defs 16, 19) -/

/-- A PostBPP communication protocol for a search problem over `X × Y` with range `O`
(Definition 16): `randBits` bits of public randomness select a deterministic protocol
`proto r : Protocol X Y (Option O)` of depth at most `commBits`, where `none` represents `⊥`. -/
structure PostBPPProtocol (X Y O : Type*) where
  /-- Number of public random bits `k`. -/
  randBits : ℕ
  /-- Upper bound `c` on the deterministic communication depth of each `proto r`. -/
  commBits : ℕ
  /-- Deterministic protocol `Π_r` for each public random string `r ∈ {0, 1}^k`. -/
  proto : BitString randBits → Protocol X Y (Option O)
  /-- Each deterministic protocol `Π_r` has depth at most `commBits`. -/
  depth_le : ∀ r, (proto r).depth ≤ commBits

/-- The communication complexity `k + c` of a PostBPP communication protocol (Definition 16). -/
@[expose]
def PostBPPProtocol.complexity {X Y O : Type*} (P : PostBPPProtocol X Y O) : ℕ :=
  P.randBits + P.commBits

theorem PostBPPProtocol.complexity_eq_add {X Y O : Type*} (P : PostBPPProtocol X Y O) :
    P.complexity = P.randBits + P.commBits := rfl

/-- Number of public random strings on which `P` outputs a non-`⊥` value on `(x, y)`. -/
@[expose]
noncomputable def PostBPPProtocol.nonBotCount {X Y O : Type*}
    (P : PostBPPProtocol X Y O) (x : X) (y : Y) : ℕ := by
  classical
  exact (Finset.univ.filter fun r : BitString P.randBits => (P.proto r).run x y ≠ none).card

theorem PostBPPProtocol.nonBotCount_eq_card {X Y O : Type*} (P : PostBPPProtocol X Y O)
    (x : X) (y : Y)
    [DecidablePred fun r : BitString P.randBits => (P.proto r).run x y ≠ none] :
    P.nonBotCount x y =
      (Finset.univ.filter fun r : BitString P.randBits => (P.proto r).run x y ≠ none).card := by
  unfold PostBPPProtocol.nonBotCount
  exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

/-- Number of public random strings on which `P` outputs a valid solution to `f` on `(x, y)`. -/
@[expose]
noncomputable def PostBPPProtocol.validCount {X Y O : Type*}
    (P : PostBPPProtocol X Y O) (f : SearchProblem X Y O) (x : X) (y : Y) : ℕ := by
  classical
  exact (Finset.univ.filter fun r : BitString P.randBits =>
    ∃ s, (P.proto r).run x y = some s ∧ f.rel x y s).card

theorem PostBPPProtocol.validCount_eq_card {X Y O : Type*} (P : PostBPPProtocol X Y O)
    (f : SearchProblem X Y O) (x : X) (y : Y)
    [DecidablePred fun r : BitString P.randBits =>
      ∃ s, (P.proto r).run x y = some s ∧ f.rel x y s] :
    P.validCount f x y =
      (Finset.univ.filter fun r : BitString P.randBits =>
        ∃ s, (P.proto r).run x y = some s ∧ f.rel x y s).card := by
  unfold PostBPPProtocol.validCount
  exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

/-- Number of public random strings on which `P` outputs the specific string `s` on `(x, y)`. -/
@[expose]
noncomputable def PostBPPProtocol.outputCount {X Y O : Type*}
    (P : PostBPPProtocol X Y O) (x : X) (y : Y) (s : O) : ℕ := by
  classical
  exact (Finset.univ.filter fun r : BitString P.randBits =>
    (P.proto r).run x y = some s).card

theorem PostBPPProtocol.outputCount_eq_card {X Y O : Type*} (P : PostBPPProtocol X Y O)
    (x : X) (y : Y) (s : O)
    [DecidablePred fun r : BitString P.randBits => (P.proto r).run x y = some s] :
    P.outputCount x y s =
      (Finset.univ.filter fun r : BitString P.randBits => (P.proto r).run x y = some s).card := by
  unfold PostBPPProtocol.outputCount
  exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

/-- A PostBPP protocol `P` solves search problem `f` with error `ε` (Definition 16): on every
input `(x, y)`, postselection succeeds with positive probability (`0 < nonBotCount`) and
`Pr_r[P_r(x, y) solves f(x, y) | P_r(x, y) ≠ ⊥] ≥ 1 - ε`. -/
@[expose]
def PostBPPProtocol.Solves {X Y O : Type*}
    (P : PostBPPProtocol X Y O) (f : SearchProblem X Y O) (ε : ℝ) : Prop :=
  ∀ x y, 0 < P.nonBotCount x y ∧
    (1 - ε) * (P.nonBotCount x y : ℝ) ≤ (P.validCount f x y : ℝ)

theorem PostBPPProtocol.solves_iff {X Y O : Type*} (P : PostBPPProtocol X Y O)
    (f : SearchProblem X Y O) (ε : ℝ) :
    P.Solves f ε ↔ ∀ x y, 0 < P.nonBotCount x y ∧
      (1 - ε) * (P.nonBotCount x y : ℝ) ≤ (P.validCount f x y : ℝ) := Iff.rfl

/-- A PostBPP protocol `P` is *pseudodeterministic* (Definition 16) if for every input `(x, y)`,
there exists a canonical answer `s : O` output with conditional probability at least `2 / 3`. -/
@[expose]
def PostBPPProtocol.IsPseudodeterministic {X Y O : Type*}
    (P : PostBPPProtocol X Y O) : Prop :=
  ∀ x y, 0 < P.nonBotCount x y ∧
    ∃ s : O, (2 : ℝ) / 3 * (P.nonBotCount x y : ℝ) ≤ (P.outputCount x y s : ℝ)

/-- A labeled combinatorial rectangle `(A × B, label)` over `X × Y` with label in `O`
(Definition 19). -/
@[ext]
structure LabeledRectangle (X Y O : Type*) where
  /-- Alice's side of the rectangle. -/
  alice : Set X
  /-- Bob's side of the rectangle. -/
  bob : Set Y
  /-- Output label associated with the rectangle. -/
  label : O

/-- Membership of `(x, y)` in a labeled rectangle `R`. -/
@[expose]
def LabeledRectangle.Mem {X Y O : Type*} (R : LabeledRectangle X Y O) (x : X) (y : Y) : Prop :=
  x ∈ R.alice ∧ y ∈ R.bob

theorem LabeledRectangle.mem_iff {X Y O : Type*} (R : LabeledRectangle X Y O) (x : X) (y : Y) :
    R.Mem x y ↔ x ∈ R.alice ∧ y ∈ R.bob := Iff.rfl

/-- An approximate majority cover (Definition 19): an indexed family (multiset) of `size`
labeled rectangles over `X × Y` with labels in `O`. -/
structure ApproxMajorityCover (X Y O : Type*) where
  /-- Number of labeled rectangles in the multiset. -/
  size : ℕ
  /-- The indexed family of labeled rectangles. -/
  rect : Fin size → LabeledRectangle X Y O

/-- Number of rectangles in `C` containing `(x, y)`. -/
@[expose]
noncomputable def ApproxMajorityCover.coverCount {X Y O : Type*}
    (C : ApproxMajorityCover X Y O) (x : X) (y : Y) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin C.size => (C.rect i).Mem x y).card

theorem ApproxMajorityCover.coverCount_eq_card {X Y O : Type*}
    (C : ApproxMajorityCover X Y O) (x : X) (y : Y)
    [DecidablePred fun i : Fin C.size => (C.rect i).Mem x y] :
    C.coverCount x y = (Finset.univ.filter fun i : Fin C.size => (C.rect i).Mem x y).card := by
  unfold ApproxMajorityCover.coverCount
  exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

/-- Number of rectangles in `C` containing `(x, y)` whose label is a valid solution to `f`. -/
@[expose]
noncomputable def ApproxMajorityCover.validCount {X Y O : Type*}
    (C : ApproxMajorityCover X Y O) (f : SearchProblem X Y O) (x : X) (y : Y) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin C.size =>
    (C.rect i).Mem x y ∧ f.rel x y (C.rect i).label).card

theorem ApproxMajorityCover.validCount_eq_card {X Y O : Type*}
    (C : ApproxMajorityCover X Y O) (f : SearchProblem X Y O) (x : X) (y : Y)
    [DecidablePred fun i : Fin C.size => (C.rect i).Mem x y ∧ f.rel x y (C.rect i).label] :
    C.validCount f x y =
      (Finset.univ.filter fun i : Fin C.size =>
        (C.rect i).Mem x y ∧ f.rel x y (C.rect i).label).card := by
  unfold ApproxMajorityCover.validCount
  exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

/-- An approximate majority cover `C` solves `f` with error `ε` (Definition 19): every input
`(x, y)` is covered by at least one rectangle, and at least a `1 - ε` fraction of the rectangles
covering `(x, y)` carry a valid solution. -/
@[expose]
def ApproxMajorityCover.Solves {X Y O : Type*}
    (C : ApproxMajorityCover X Y O) (f : SearchProblem X Y O) (ε : ℝ) : Prop :=
  ∀ x y, 0 < C.coverCount x y ∧
    (1 - ε) * (C.coverCount x y : ℝ) ≤ (C.validCount f x y : ℝ)

/-- Lift a search problem `f` to a list-search problem of list size at most `L`: a list `S : List O`
is valid if `S.length ≤ L` and at least one entry `s ∈ S` is a valid solution to `f`. -/
@[expose]
def SearchProblem.listSearch {X Y O : Type*} (f : SearchProblem X Y O) (L : ℕ) :
    SearchProblem X Y (List O) where
  valid := {p | p.2.2.length ≤ L ∧ ∃ s ∈ p.2.2, f.rel p.1 p.2.1 s}

theorem SearchProblem.listSearch_rel_iff {X Y O : Type*} (f : SearchProblem X Y O) (L : ℕ)
    (x : X) (y : Y) (S : List O) :
    (f.listSearch L).rel x y S ↔ S.length ≤ L ∧ ∃ s ∈ S, f.rel x y s :=
  Iff.rfl

/-! ### Robust FMA Communication Protocols (Lemma 8, §1.3–§1.4) -/

/-- A functional Merlin–Arthur (FMA) communication protocol of complexity `C = proofBits + commBits`
attempting to solve a search problem over `X × Y` with range `O` (Section 1.3–1.4, Lemma 8).
Given proof `π ∈ {0, 1}^{proofBits}` and public randomness `r ∈ {0, 1}^{randBits}`, the players
run a deterministic protocol of depth at most `commBits` outputting `some w` (accept `w`) or
`none` (reject). -/
structure FMACommProtocol (X Y O : Type*) where
  /-- Length `p` of Merlin's proof string. -/
  proofBits : ℕ
  /-- Number of public random bits used by the verifier. -/
  randBits : ℕ
  /-- Communication cost `c` of each deterministic verifier protocol. -/
  commBits : ℕ
  /-- Deterministic verifier `V_{π, r}` outputting `some w` on acceptance or `none` on rejection. -/
  verifier : BitString proofBits → BitString randBits → Protocol X Y (Option O)
  /-- Each deterministic verifier has depth at most `commBits`. -/
  depth_le : ∀ π r, (verifier π r).depth ≤ commBits

/-- The communication complexity `proofBits + commBits` of an FMA protocol (Lemma 8). -/
@[expose]
def FMACommProtocol.complexity {X Y O : Type*} (P : FMACommProtocol X Y O) : ℕ :=
  P.proofBits + P.commBits

theorem FMACommProtocol.complexity_eq_add {X Y O : Type*} (P : FMACommProtocol X Y O) :
    P.complexity = P.proofBits + P.commBits := rfl

/-- Acceptance probability of `(w, π)` on input `(x, y)` in an FMA protocol `P`. -/
@[expose]
noncomputable def FMACommProtocol.acceptProb {X Y O : Type*}
    (P : FMACommProtocol X Y O) (x : X) (y : Y) (π : BitString P.proofBits) (w : O) : ℝ := by
  classical
  exact ((Finset.univ.filter fun r : BitString P.randBits =>
    (P.verifier π r).run x y = some w).card : ℝ) / (2 : ℝ) ^ P.randBits

theorem FMACommProtocol.acceptProb_eq_card_div {X Y O : Type*}
    (P : FMACommProtocol X Y O) (x : X) (y : Y) (π : BitString P.proofBits) (w : O)
    [DecidablePred fun r : BitString P.randBits => (P.verifier π r).run x y = some w] :
    P.acceptProb x y π w =
      ((Finset.univ.filter fun r : BitString P.randBits =>
        (P.verifier π r).run x y = some w).card : ℝ) / (2 : ℝ) ^ P.randBits := by
  unfold FMACommProtocol.acceptProb
  congr 1; apply congrArg Nat.cast
  exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

/-- An FMA protocol `P` is *robust* for `f` (Section 1.3, Lemma 8) if on every input `(x, y)`,
every proof `π`, and every non-solution `w`, the verifier accepts `w` with probability at most
`1 / 3`. -/
@[expose]
def FMACommProtocol.IsRobust {X Y O : Type*}
    (P : FMACommProtocol X Y O) (f : SearchProblem X Y O) : Prop :=
  ∀ x y π w, ¬f.rel x y w → P.acceptProb x y π w ≤ (1 : ℝ) / 3

/-- An FMA protocol `P` *solves* input `(x, y)` for `f` if there exist a proof `π` and a valid
solution `w` accepted with probability at least `2 / 3`. -/
@[expose]
def FMACommProtocol.SolvesAt {X Y O : Type*}
    (P : FMACommProtocol X Y O) (f : SearchProblem X Y O) (x : X) (y : Y) : Prop :=
  ∃ π w, f.rel x y w ∧ (2 : ℝ) / 3 ≤ P.acceptProb x y π w

/-! ### Oracles and Finite-Field Multilinear Extensions (Defs 13–14) -/

/-- The half-oracle obtained from an oracle `A : Language Bool` by restricting to strings whose
first bit is `b`. -/
@[expose]
def oracleHalf (A : Language Bool) (b : Bool) : Language Bool :=
  {w : List Bool | (b :: w) ∈ A}

/-- Recombine two half-oracles `A₀` (first bit `false`) and `A₁` (first bit `true`) together with
the empty-word bit `aEmpty` into an oracle language. -/
@[expose]
def combineOracleHalves (aEmpty : Bool) (A₀ A₁ : Language Bool) : Language Bool :=
  {w : List Bool | match w with
    | [] => aEmpty = true
    | false :: rest => rest ∈ A₀
    | true :: rest => rest ∈ A₁}

theorem oracleHalf_combineOracleHalves_false (aEmpty : Bool) (A₀ A₁ : Language Bool) :
    oracleHalf (combineOracleHalves aEmpty A₀ A₁) false = A₀ := by
  ext w
  rfl

theorem oracleHalf_combineOracleHalves_true (aEmpty : Bool) (A₀ A₁ : Language Bool) :
    oracleHalf (combineOracleHalves aEmpty A₀ A₁) true = A₁ := by
  ext w
  rfl

theorem mem_combineOracleHalves_cons_false (aEmpty : Bool) (A₀ A₁ : Language Bool)
    (rest : List Bool) :
    (false :: rest) ∈ combineOracleHalves aEmpty A₀ A₁ ↔ rest ∈ A₀ := Iff.rfl

theorem mem_combineOracleHalves_cons_true (aEmpty : Bool) (A₀ A₁ : Language Bool)
    (rest : List Bool) :
    (true :: rest) ∈ combineOracleHalves aEmpty A₀ A₁ ↔ rest ∈ A₁ := Iff.rfl

theorem combineOracleHalves_oracleHalf (A : Language Bool) :
    combineOracleHalves (by classical exact decide ([] ∈ A))
      (oracleHalf A false) (oracleHalf A true) = A := by
  classical
  ext w
  cases w with
  | nil =>
    change (decide ([] ∈ A) = true) ↔ [] ∈ A
    exact decide_eq_true_iff
  | cons b rest =>
    cases b <;> rfl

/-- A concrete presentation of a finite field `𝔽_q ≅ 𝔽_p[X]/(f(X))` by a prime `p` and a monic
irreducible polynomial `f : Polynomial (ZMod p)` (Definition 14). Every finite field is isomorphic
to `AdjoinRoot f` for some `FiniteFieldSpec`. -/
structure FiniteFieldSpec where
  /-- Characteristic prime `p`. -/
  p : ℕ
  /-- Primality of `p`. -/
  hp : Nat.Prime p
  /-- Defining monic irreducible polynomial `f` over `ZMod p`. -/
  f : Polynomial (ZMod p)
  /-- Monicity of `f`. -/
  hmonic : f.Monic
  /-- Irreducibility of `f`. -/
  hirr : Irreducible f

/-- The underlying ring/field carrier `AdjoinRoot F.f` of a finite field specification `F`. -/
@[expose]
def FiniteFieldSpec.Carrier (F : FiniteFieldSpec) : Type :=
  AdjoinRoot F.f

/-- `F.Carrier` is a commutative ring. -/
noncomputable instance FiniteFieldSpec.instCommRing (F : FiniteFieldSpec) :
    CommRing F.Carrier :=
  AdjoinRoot.instCommRing F.f

/-- `F.Carrier` is a field. -/
@[instance_reducible]
noncomputable def FiniteFieldSpec.field (F : FiniteFieldSpec) : Field F.Carrier := by
  have _ : Fact F.p.Prime := ⟨F.hp⟩
  have _ : Fact (Irreducible F.f) := ⟨F.hirr⟩
  exact Ideal.Quotient.field (Ideal.span {F.f})

/-- `F.f` has degree at least `1`. -/
theorem FiniteFieldSpec.one_le_natDegree (F : FiniteFieldSpec) : 1 ≤ F.f.natDegree := by
  have _ : Fact F.p.Prime := ⟨F.hp⟩
  by_contra h
  have h0 : F.f.natDegree = 0 := by omega
  have h1 : F.f = 1 := Polynomial.eq_one_of_monic_natDegree_zero F.hmonic h0
  exact F.hirr.not_isUnit (h1 ▸ isUnit_one)

/-- Bit-length `k * ⌈log₂ p⌉` used to encode elements of `F.Carrier`. -/
def FiniteFieldSpec.elemBits (F : FiniteFieldSpec) : ℕ :=
  F.f.natDegree * Nat.clog 2 F.p

/-- `⌈log₂ p⌉ ≥ 1` for every prime `p`. -/
theorem FiniteFieldSpec.one_le_clog (F : FiniteFieldSpec) : 1 ≤ Nat.clog 2 F.p := by
  have hp2 : 2 ≤ F.p := F.hp.two_le
  by_contra h
  have h0 : Nat.clog 2 F.p = 0 := by omega
  have hle : F.p ≤ 2 ^ Nat.clog 2 F.p := Nat.le_pow_clog (by decide) F.p
  rw [h0] at hle
  omega

/-- Every finite field element encoding uses at least one bit. -/
theorem FiniteFieldSpec.one_le_elemBits (F : FiniteFieldSpec) : 1 ≤ F.elemBits :=
  Nat.mul_pos F.one_le_natDegree F.one_le_clog

/-- Coordinates of an element of `F.Carrier` in the power basis `1, α, ..., α^{k-1}` over
`ZMod F.p`. -/
noncomputable def FiniteFieldSpec.toCoords (F : FiniteFieldSpec) :
    F.Carrier ≃ (Fin F.f.natDegree → ZMod F.p) := by
  have _ : Fact F.p.Prime := ⟨F.hp⟩
  let pb := AdjoinRoot.powerBasis' F.hmonic
  have hdim : pb.dim = F.f.natDegree := AdjoinRoot.powerBasis'_dim F.hmonic
  exact pb.basis.equivFun.toEquiv.trans (Equiv.piCongrLeft' (fun _ => ZMod F.p) (finCongr hdim))

/-- Injective encoding of an element of `F.Carrier` into `BitString F.elemBits`. -/
noncomputable def FiniteFieldSpec.encElem (F : FiniteFieldSpec) :
    F.Carrier ↪ BitString F.elemBits := by
  have hpow : F.p ≤ 2 ^ Nat.clog 2 F.p := Nat.le_pow_clog (by decide) F.p
  have _ : NeZero F.p := ⟨F.hp.ne_zero⟩
  have hclog : 0 < Nat.clog 2 F.p := F.one_le_clog
  let zmodEmb : ZMod F.p ↪ BitString (Nat.clog 2 F.p) :=
    ⟨fun a => (BitString.equivFin (Nat.clog 2 F.p)).symm ⟨a.val, lt_of_lt_of_le a.val_lt hpow⟩,
      fun a b h => by
        have h1 := (BitString.equivFin (Nat.clog 2 F.p)).symm.injective h
        have h2 : a.val = b.val := congrArg Fin.val h1
        exact ZMod.val_injective F.p h2⟩
  let piEmb : (Fin F.f.natDegree → ZMod F.p) ↪ BitString F.elemBits :=
    ⟨fun v => fun idx =>
        let q : Fin F.f.natDegree := ⟨idx.val / Nat.clog 2 F.p,
          Nat.div_lt_of_lt_mul (by simpa [FiniteFieldSpec.elemBits, Nat.mul_comm] using idx.isLt)⟩
        let r : Fin (Nat.clog 2 F.p) := ⟨idx.val % Nat.clog 2 F.p, Nat.mod_lt _ hclog⟩
        zmodEmb (v q) r,
      fun u v huv => by
        funext q
        apply zmodEmb.injective
        funext r
        have hlt : q.val * Nat.clog 2 F.p + r.val < F.elemBits := by
          unfold FiniteFieldSpec.elemBits
          calc q.val * Nat.clog 2 F.p + r.val
              < q.val * Nat.clog 2 F.p + Nat.clog 2 F.p := Nat.add_lt_add_left r.isLt _
            _ = (q.val + 1) * Nat.clog 2 F.p := by ring
            _ ≤ F.f.natDegree * Nat.clog 2 F.p := Nat.mul_le_mul_right _ q.isLt
        have hidx := congrFun huv ⟨q.val * Nat.clog 2 F.p + r.val, hlt⟩
        have hdiv : (q.val * Nat.clog 2 F.p + r.val) / Nat.clog 2 F.p = q.val := by
          rw [Nat.mul_comm, Nat.mul_add_div hclog, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
        have hmod : (q.val * Nat.clog 2 F.p + r.val) % Nat.clog 2 F.p = r.val := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
        simpa [Fin.ext_iff, hdiv, hmod] using hidx⟩
  exact F.toCoords.toEmbedding.trans piEmb

/-- A query `(F, m, z)` to the multilinear extension oracle `Ã` (Definition 14): a finite
field `F`,
positive arity `m ≥ 1`, and point `z : Fin m → F.Carrier`. -/
structure MleQuery where
  /-- The finite field over which the multilinear extension is evaluated. -/
  field : FiniteFieldSpec
  /-- The arity `m ≥ 1` of the queried oracle slice `A_m`. -/
  arity : ℕ
  /-- Positivity `1 ≤ m` of the queried arity. -/
  harity : 1 ≤ arity
  /-- Evaluation point `z ∈ 𝔽^m`. -/
  point : Fin arity → field.Carrier

/-- Encoding of a `FiniteFieldSpec` as a bitstring `(p, coeffs)` where `coeffs` lists the
`f.natDegree` non-leading coefficients of the monic polynomial `f`. -/
def encFiniteFieldSpec (F : FiniteFieldSpec) : List Bool :=
  have _ : NeZero F.p := ⟨F.hp.ne_zero⟩
  encPair encNat (encList encNat)
    (F.p, List.ofFn fun i : Fin F.f.natDegree => (F.f.coeff i.val).val)

theorem encFiniteFieldSpec_injective : Function.Injective encFiniteFieldSpec := by
  intro F₁ F₂ h
  have hpairs := (encPair encNat (encList encNat)).injective h
  cases F₁ with
  | mk p₁ hp₁ f₁ hmon₁ hirr₁ =>
    cases F₂ with
    | mk p₂ hp₂ f₂ hmon₂ hirr₂ =>
      simp only [Prod.mk.injEq] at hpairs
      obtain ⟨rfl, hlist⟩ := hpairs
      have hdeg : f₁.natDegree = f₂.natDegree := by
        have hlen := congrArg List.length hlist
        simpa using hlen
      have hf : f₁ = f₂ := by
        ext k
        by_cases hk : k < f₁.natDegree
        · have hk2 : k < f₂.natDegree := hdeg ▸ hk
          have helem := congrArg (fun l => l[k]?) hlist
          simp only [List.getElem?_ofFn, hk, hk2, dite_true, Option.some.injEq] at helem
          have _ : NeZero p₁ := ⟨hp₁.ne_zero⟩
          exact ZMod.val_injective p₁ helem
        · by_cases hkeq : k = f₁.natDegree
          · subst hkeq
            rw [hmon₁.coeff_natDegree, hdeg, hmon₂.coeff_natDegree]
          · have h1 : f₁.natDegree < k := by omega
            have h2 : f₂.natDegree < k := by omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt h1,
              Polynomial.coeff_eq_zero_of_natDegree_lt h2]
      subst hf
      rfl

/-- Encode the coordinate vector `point : Fin q.arity → q.field.Carrier` as a bitstring of exact
length `q.arity * q.field.elemBits`. -/
noncomputable def encMlePoint (q : MleQuery) : List Bool :=
  (List.ofFn fun i : Fin q.arity => List.ofFn (q.field.encElem (q.point i))).flatten

theorem length_encMlePoint (q : MleQuery) :
    (encMlePoint q).length = q.arity * q.field.elemBits := by
  unfold encMlePoint
  rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
  simp

/-- Injective encoding of an `MleQuery` into `List Bool` whose length is at least
`q.arity * q.field.elemBits`. -/
noncomputable def encodeMleQuery : MleQuery ↪ List Bool where
  toFun q := encPair (encPair encBits encNat) encBits
    ((encFiniteFieldSpec q.field, q.arity), encMlePoint q)
  inj' q₁ q₂ h := by
    have h1 := (encPair (encPair encBits encNat) encBits).injective h
    simp only [Prod.mk.injEq] at h1
    obtain ⟨⟨hF, hm⟩, hpts⟩ := h1
    have hFeq : q₁.field = q₂.field := encFiniteFieldSpec_injective hF
    cases q₁ with
    | mk F₁ m₁ hm₁ pt₁ =>
      cases q₂ with
      | mk F₂ m₂ hm₂ pt₂ =>
        dsimp only at hFeq hm hpts
        subst hFeq
        subst hm
        congr 1
        funext i
        apply F₁.encElem.injective
        have hrow := congrArg (BitString.listRow F₁.elemBits i.val) hpts
        unfold encMlePoint at hrow
        rw [BitString.listRow_flatten_ofFn (hrows := fun _ => List.length_ofFn),
          BitString.listRow_flatten_ofFn (hrows := fun _ => List.length_ofFn)] at hrow
        exact List.ofFn_injective hrow

/-- The bit-length of an encoded MLE query is at least `q.arity * q.field.elemBits`. -/
theorem arity_mul_elemBits_le_length_encodeMleQuery (q : MleQuery) :
    q.arity * q.field.elemBits ≤ (encodeMleQuery q).length := by
  rw [← length_encMlePoint q]
  exact length_le_encPair_right (encPair encBits encNat) encBits
    ((encFiniteFieldSpec q.field, q.arity), encMlePoint q)

/-- The reply bit-length `q.field.elemBits` never exceeds the query length. -/
theorem elemBits_le_length_encodeMleQuery (q : MleQuery) :
    q.field.elemBits ≤ (encodeMleQuery q).length := by
  calc q.field.elemBits = 1 * q.field.elemBits := (one_mul _).symm
    _ ≤ q.arity * q.field.elemBits := Nat.mul_le_mul_right _ q.harity
    _ ≤ (encodeMleQuery q).length := arity_mul_elemBits_le_length_encodeMleQuery q

/-- The queried arity `q.arity` never exceeds the query length. -/
theorem arity_le_length_encodeMleQuery (q : MleQuery) :
    q.arity ≤ (encodeMleQuery q).length := by
  calc q.arity = q.arity * 1 := (mul_one _).symm
    _ ≤ q.arity * q.field.elemBits := Nat.mul_le_mul_left _ q.field.one_le_elemBits
    _ ≤ (encodeMleQuery q).length := arity_mul_elemBits_le_length_encodeMleQuery q

/-- Evaluate the multilinear extension `Ã_{m, 𝔽}(z)` of oracle `A` at query `q` using
`Cslib.BitString.multilinearExtension` (Definition 14). -/
@[expose]
noncomputable def mleEval (A : Language Bool) (q : MleQuery) : q.field.Carrier :=
  MvPolynomial.eval q.point
    (BitString.multilinearExtension
      (fun x : BitString q.arity => if A.slice q.arity x then (1 : q.field.Carrier) else 0))

theorem mleEval_eq_eval (A : Language Bool) (q : MleQuery) :
    mleEval A q =
      MvPolynomial.eval q.point
        (BitString.multilinearExtension
          (fun x : BitString q.arity => if A.slice q.arity x then (1 : q.field.Carrier) else 0)) :=
  rfl

/-- Decode a query word `w : List Bool` to the unique `MleQuery` encoding to `w`, if any. -/
noncomputable def decodeMleQuery (w : List Bool) : Option MleQuery := by
  classical
  exact if h : ∃ q : MleQuery, encodeMleQuery q = w then some h.choose else none

@[simp]
theorem decodeMleQuery_encodeMleQuery (q : MleQuery) :
    decodeMleQuery (encodeMleQuery q) = some q := by
  classical
  unfold decodeMleQuery
  have hex : ∃ q' : MleQuery, encodeMleQuery q' = encodeMleQuery q := ⟨q, rfl⟩
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact congrArg some (encodeMleQuery.injective hex.choose_spec)

theorem encodeMleQuery_eq_of_decodeMleQuery_eq_some {w : List Bool} {q : MleQuery}
    (h : decodeMleQuery w = some q) : encodeMleQuery q = w := by
  classical
  unfold decodeMleQuery at h
  split_ifs at h with hex
  have hq : hex.choose = q := Option.some.inj h
  rw [← hq]
  exact hex.choose_spec

/-- The multilinear extension oracle `Ã : List Bool → List Bool` associated with a Boolean oracle
`A : Language Bool` (Definition 14): on any valid encoded query `(F, m, z)`, it returns the
`F.elemBits`-bit encoding of `Ã_{m, F}(z)`, and `[]` on malformed queries. -/
@[expose]
noncomputable def mleOracle (A : Language Bool) (w : List Bool) : List Bool :=
  match decodeMleQuery w with
  | some q => List.ofFn (q.field.encElem (mleEval A q))
  | none => []

theorem mleOracle_encodeMleQuery (A : Language Bool) (q : MleQuery) :
    mleOracle A (encodeMleQuery q) = List.ofFn (q.field.encElem (mleEval A q)) := by
  simp [mleOracle]

theorem mleOracle_eq_nil_of_decode_none (A : Language Bool) {w : List Bool}
    (h : decodeMleQuery w = none) : mleOracle A w = [] := by
  unfold mleOracle; rw [h]

theorem mleOracle_eq_of_decode_some (A : Language Bool) {w : List Bool} {q : MleQuery}
    (h : decodeMleQuery w = some q) :
    mleOracle A w = List.ofFn (q.field.encElem (mleEval A q)) := by
  unfold mleOracle; rw [h]

/-! ### Oracle Circuits and Linear-Size Circuit Classes -/

/-- Wire-weighted size of an oracle circuit (Section 3.2): each De Morgan gate contributes `1` and
each oracle gate of arity `q` contributes `max 1 q` (counting incoming oracle wires as well as
gates). -/
@[expose]
def oracleGateWeight : OracleOp → ℕ
  | .base _ => 1
  | .query q => max 1 q

@[simp]
theorem oracleGateWeight_query (q : ℕ) : oracleGateWeight (.query q) = max 1 q := rfl

/-- Wire-weighted size of an oracle circuit `C`. -/
@[expose]
def oracleCircuitWireSize {n m : ℕ} (C : Circuit oracleSignature n m) : ℕ :=
  C.program.cost oracleGateWeight

theorem oracleCircuitWireSize_eq_cost {n m : ℕ} (C : Circuit oracleSignature n m) :
    oracleCircuitWireSize C = C.program.cost oracleGateWeight := rfl

theorem size_le_oracleCircuitWireSize {n m : ℕ} (C : Circuit oracleSignature n m) :
    C.size ≤ oracleCircuitWireSize C := by
  unfold oracleCircuitWireSize
  have hle : ∀ op : OracleOp, 1 ≤ oracleGateWeight op := by
    intro op
    cases op with
    | base _ => exact le_rfl
    | query q => exact le_max_left 1 q
  rw [Program.cost_eq_sum]
  calc C.size = ∑ _k : Fin C.size, 1 := by simp
    _ ≤ ∑ k : Fin C.size, oracleGateWeight (C.program.lines k).op :=
      Finset.sum_le_sum fun k _ => hle _

/-- An oracle circuit `C` on `n` inputs computes a promise problem `Q` on length `n` relative to
oracle `A`. -/
@[expose]
def OracleCircuitSolvesSlice (A : Language Bool) (Q : PromiseProblem (List Bool)) (n : ℕ)
    (C : Circuit oracleSignature n 1) : Prop :=
  (∀ x : BitString n, List.ofFn x ∈ Q.yes → C.eval (oracleInterpretation A) x 0 = true) ∧
  (∀ x : BitString n, List.ofFn x ∈ Q.no → C.eval (oracleInterpretation A) x 0 = false)

/-- `SIZE^A[s(n)]` for promise problems: at every input length `n`, there is an `A`-oracle circuit
of wire size at most `s n` solving `Q` on length `n`. -/
@[expose]
def PromiseOracleSIZE (A : Language Bool) (s : ℕ → ℕ) : Set (PromiseProblem (List Bool)) :=
  {Q | ∀ n, ∃ C : Circuit oracleSignature n 1,
    oracleCircuitWireSize C ≤ s n ∧ OracleCircuitSolvesSlice A Q n C}

/-- `i.o.-SIZE^A[s(n)]` for promise problems: for infinitely many input lengths `n`, there is an
`A`-oracle circuit of wire size at most `s n` solving `Q` on length `n`. -/
@[expose]
def IOPromiseOracleSIZE (A : Language Bool) (s : ℕ → ℕ) : Set (PromiseProblem (List Bool)) :=
  {Q | ∀ N, ∃ n ≥ N, ∃ C : Circuit oracleSignature n 1,
    oracleCircuitWireSize C ≤ s n ∧ OracleCircuitSolvesSlice A Q n C}

/-- `i.o.-SIZE^A[O(n)]` for promise problems (Theorem 3). -/
@[expose]
def IOLinearOracleSIZE (A : Language Bool) : Set (PromiseProblem (List Bool)) :=
  {Q | ∃ K : ℕ, Q ∈ IOPromiseOracleSIZE A (fun n => K * (n + 1))}

/-- `SIZE^A[s(n)]` for languages (Theorems 5 and 7). -/
@[expose]
def OracleSIZE (A : Language Bool) (s : ℕ → ℕ) : Set (Language Bool) :=
  {L | PromiseProblem.ofSet (L : Set (List Bool)) ∈ PromiseOracleSIZE A s}

/-- `SIZE^A[O(n)]` for languages (Theorem 5). -/
@[expose]
def LinearOracleSIZE (A : Language Bool) : Set (Language Bool) :=
  {L | ∃ K : ℕ, L ∈ OracleSIZE A (fun n => K * (n + 1))}

/-! ### Relativized Complexity Classes (`pr-PostBPP`, `pr-PostBPE`, `pr-MA_E`, `BPE`, `E`) -/

/-- Run a `MultiTapePTM` deterministically for `fuel` steps using a fixed coin tape
`coins : BitString fuel` and a deterministic stateless oracle `O : List Bool → List Bool`. -/
@[expose]
def runConfigWithCoins {k : ℕ} {Control : Type}
    (M : MultiTapePTM k Bool Control Unit) (O : List Bool → List Bool)
    {input : List Bool} :
    (fuel : ℕ) → MultiTapeMachine.Config k Bool Control Unit input → BitString fuel → List Bool
  | 0, cfg, _ => cfg.tapes.output
  | fuel + 1, cfg, coins =>
    match cfg.tapes.state with
    | none => cfg.tapes.output
    | some st =>
      match M.tr st cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols (coins 0) with
      | .step action symbol move =>
        runConfigWithCoins M O fuel (cfg.step action symbol move) (Fin.tail coins)
      | .query op next =>
        let ans := O (cfg.channels op).queryBuffer
        runConfigWithCoins M O fuel (cfg.receive op next ans) (Fin.tail coins)

/-- Run a `MultiTapePTM` from its initial configuration on `input` for `fuel` steps with fixed
coin tape `coins` and deterministic oracle `O`. -/
@[expose]
def runWithCoins {k : ℕ} {Control : Type}
    (M : MultiTapePTM k Bool Control Unit) (O : List Bool → List Bool)
    (fuel : ℕ) (input : List Bool) (coins : BitString fuel) : List Bool :=
  runConfigWithCoins M O fuel (M.initialConfig input) coins

@[simp]
theorem runConfigWithCoins_zero {k : ℕ} {Control : Type}
    (M : MultiTapePTM k Bool Control Unit) (O : List Bool → List Bool)
    {input : List Bool} (cfg : MultiTapeMachine.Config k Bool Control Unit input)
    (coins : BitString 0) :
    runConfigWithCoins M O 0 cfg coins = cfg.tapes.output := rfl

theorem runConfigWithCoins_step {k : ℕ} {Control : Type}
    (M : MultiTapePTM k Bool Control Unit) (O : List Bool → List Bool)
    {input : List Bool} {fuel : ℕ} (cfg : MultiTapeMachine.Config k Bool Control Unit input)
    (coins : BitString (fuel + 1)) {st : Control} (hs : cfg.tapes.state = some st)
    {action symbol move}
    (htr : M.tr st cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols (coins 0) =
      .step action symbol move) :
    runConfigWithCoins M O (fuel + 1) cfg coins =
      runConfigWithCoins M O fuel (cfg.step action symbol move) (Fin.tail coins) := by
  conv_lhs => unfold runConfigWithCoins
  rw [hs]
  dsimp only
  rw [htr]

theorem runWithCoins_eq_runConfigWithCoins {k : ℕ} {Control : Type}
    (M : MultiTapePTM k Bool Control Unit) (O : List Bool → List Bool)
    (fuel : ℕ) (input : List Bool) (coins : BitString fuel) :
    runWithCoins M O fuel input coins =
      runConfigWithCoins M O fuel (M.initialConfig input) coins := rfl

/-- Decode the output word of a PostBPP / PostBPE machine into `Option Bool`: `[true, b, ...]`
postselects and outputs `some b`; all other outputs represent rejection of postselection (`none`,
i.e. `⊥`). -/
@[expose]
def decodePostOut : List Bool → Option Bool
  | true :: b :: _ => some b
  | _ => none

/-- Decode the Boolean answer of a standard BPE / E / MA machine from its output word. -/
@[expose]
def decodeBoolOut (w : List Bool) : Bool :=
  w.headD false

@[simp]
theorem decodeBoolOut_nil : decodeBoolOut [] = false := rfl

@[simp]
theorem decodeBoolOut_cons (b : Bool) (rest : List Bool) : decodeBoolOut (b :: rest) = b := rfl

/-- Probability that a clocked `MultiTapePTM` with oracle `O` produces an output satisfying
predicate `P` on `input`. -/
@[expose]
noncomputable def machineProb {k : ℕ} {Control : Type}
    (M : MultiTapePTM k Bool Control Unit) (O : List Bool → List Bool)
    (fuel : ℕ) (input : List Bool) (P : List Bool → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter fun coins : BitString fuel =>
    P (runWithCoins M O fuel input coins)).card : ℝ) / (2 : ℝ) ^ fuel

theorem machineProb_eq_card_div {k : ℕ} {Control : Type}
    (M : MultiTapePTM k Bool Control Unit) (O : List Bool → List Bool)
    (fuel : ℕ) (input : List Bool) (P : List Bool → Prop)
    [DecidablePred fun coins : BitString fuel => P (runWithCoins M O fuel input coins)] :
    machineProb M O fuel input P =
      ((Finset.univ.filter fun coins : BitString fuel =>
        P (runWithCoins M O fuel input coins)).card : ℝ) / (2 : ℝ) ^ fuel := by
  unfold machineProb
  congr 1; apply congrArg Nat.cast
  exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

/-- A clocked `MultiTapePTM` satisfies the PostBPP promise at `x` with answer `b` relative to
oracle `O` (Definition 11): postselection occurs with positive probability, and conditioned on
postselection the output equals `b` with probability at least `2 / 3`. -/
@[expose]
def PostBPPAcceptsAt {k : ℕ} {Control : Type}
    (M : MultiTapePTM k Bool Control Unit) (O : List Bool → List Bool)
    (fuel : ℕ) (x : List Bool) (b : Bool) : Prop :=
  0 < machineProb M O fuel x (fun w => decodePostOut w ≠ none) ∧
  (2 : ℝ) / 3 * machineProb M O fuel x (fun w => decodePostOut w ≠ none) ≤
    machineProb M O fuel x (fun w => decodePostOut w = some b)

theorem postBPPAcceptsAt_iff {k : ℕ} {Control : Type}
    (M : MultiTapePTM k Bool Control Unit) (O : List Bool → List Bool)
    (fuel : ℕ) (x : List Bool) (b : Bool) :
    PostBPPAcceptsAt M O fuel x b ↔
      0 < machineProb M O fuel x (fun w => decodePostOut w ≠ none) ∧
      (2 : ℝ) / 3 * machineProb M O fuel x (fun w => decodePostOut w ≠ none) ≤
        machineProb M O fuel x (fun w => decodePostOut w = some b) := Iff.rfl

/-- Definition 11 (`pr-PostBPP`): promise problems decided by a polynomial-time probabilistic
machine with postselection (no oracle). -/
@[expose]
def PromisePostBPP : Set (PromiseProblem (List Bool)) :=
  {Q | ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
      (M : MultiTapePTM k Bool Control Unit) (c d : ℕ),
    (∀ x ∈ Q.yes, PostBPPAcceptsAt M (fun _ => []) (c * (x.length + 1) ^ d) x true) ∧
    (∀ x ∈ Q.no, PostBPPAcceptsAt M (fun _ => []) (c * (x.length + 1) ^ d) x false)}

/-- `pr-PostBPE^O`: promise problems decided by a `2^{O(n)}`-time probabilistic oracle machine
with postselection and access to oracle `O` (Theorem 3, Definition 11). -/
@[expose]
def PromisePostBPEWithOracle (O : List Bool → List Bool) : Set (PromiseProblem (List Bool)) :=
  {Q | ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
      (M : MultiTapePTM k Bool Control Unit) (c d : ℕ),
    (∀ x ∈ Q.yes, PostBPPAcceptsAt M O (c * 2 ^ (d * x.length)) x true) ∧
    (∀ x ∈ Q.no, PostBPPAcceptsAt M O (c * 2 ^ (d * x.length)) x false)}

/-- Definition 12 (`pr-(MA ∩ coMA)`): promise problems with polynomial-time verifiers `V₀, V₁`
where on yes-instances `V₁` accepts and `V₀` rejects, and on no-instances `V₀` accepts and `V₁`
rejects. -/
@[expose]
def PromiseMAInterCoMA : Set (PromiseProblem (List Bool)) :=
  {Q | ∃ (k₀ k₁ : ℕ) (C₀ C₁ : Type) (_ : Finite C₀) (_ : Finite C₁)
      (V₀ : MultiTapePTM k₀ Bool C₀ Unit) (V₁ : MultiTapePTM k₁ Bool C₁ Unit)
      (c d cπ dπ : ℕ),
    let proofLen := fun n => cπ * (n + 1) ^ dπ
    let time := fun n => c * (n + 1) ^ d
    (∀ x ∈ Q.yes,
      (∃ π : BitString (proofLen x.length),
        (2 : ℝ) / 3 ≤ machineProb V₁ (fun _ => []) (time x.length)
          (encPair encBits encBits (x, List.ofFn π)) (fun w => decodeBoolOut w = true)) ∧
      (∀ π : BitString (proofLen x.length),
        machineProb V₀ (fun _ => []) (time x.length)
          (encPair encBits encBits (x, List.ofFn π)) (fun w => decodeBoolOut w = true) ≤
          (1 : ℝ) / 3)) ∧
    (∀ x ∈ Q.no,
      (∃ π : BitString (proofLen x.length),
        (2 : ℝ) / 3 ≤ machineProb V₀ (fun _ => []) (time x.length)
          (encPair encBits encBits (x, List.ofFn π)) (fun w => decodeBoolOut w = true)) ∧
      (∀ π : BitString (proofLen x.length),
        machineProb V₁ (fun _ => []) (time x.length)
          (encPair encBits encBits (x, List.ofFn π)) (fun w => decodeBoolOut w = true) ≤
          (1 : ℝ) / 3))}

/-- `pr-MA_E^O`: promise problems decided by an exponential-time Merlin–Arthur verifier with
proof length `cπ * 2 ^ (dπ * n)` and running time `c * 2 ^ (d * n)` querying oracle `O`
(Theorem 3 corollary). -/
@[expose]
def PromiseMAEWithOracle (O : List Bool → List Bool) : Set (PromiseProblem (List Bool)) :=
  {Q | ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
      (V : MultiTapePTM k Bool Control Unit) (c d cπ dπ : ℕ),
    (∀ x ∈ Q.yes, ∃ π : BitString (cπ * 2 ^ (dπ * x.length)),
      (2 : ℝ) / 3 ≤ machineProb V O (c * 2 ^ (d * x.length))
        (encPair encBits encBits (x, List.ofFn π)) (fun w => decodeBoolOut w = true)) ∧
    (∀ x ∈ Q.no, ∀ π : BitString (cπ * 2 ^ (dπ * x.length)),
      machineProb V O (c * 2 ^ (d * x.length))
        (encPair encBits encBits (x, List.ofFn π)) (fun w => decodeBoolOut w = true) ≤
        (1 : ℝ) / 3)}

/-- `BPE^O`: languages decided with two-sided error `≤ 1 / 3` in time `c * 2 ^ (d * n)` with
access to oracle `O` (Theorem 5). -/
@[expose]
def BPEWithOracle (O : List Bool → List Bool) : Set (Language Bool) :=
  {L | ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
      (M : MultiTapePTM k Bool Control Unit) (c d : ℕ),
    ∀ x : List Bool,
      (x ∈ L → (2 : ℝ) / 3 ≤
        machineProb M O (c * 2 ^ (d * x.length)) x (fun w => decodeBoolOut w = true)) ∧
      (x ∉ L → (2 : ℝ) / 3 ≤
        machineProb M O (c * 2 ^ (d * x.length)) x (fun w => decodeBoolOut w = false))}

/-- `E^O`: languages decided deterministically in time `c * 2 ^ (d * n)` with access to oracle
`O` (Theorem 7). -/
@[expose]
def EWithOracle (O : List Bool → List Bool) : Set (Language Bool) :=
  {L | ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
      (M : MultiTapePTM k Bool Control Unit) (c d : ℕ),
    ∀ x : List Bool,
      x ∈ L ↔ decodeBoolOut (runWithCoins M O (c * 2 ^ (d * x.length)) x (fun _ => false)) = true}

/-- A syntactic `MA_E` machine specification `(V₀, V₁, c, d, cπ, dπ)` for `MA_E ∩ coMA_E`
(Section 1.3, Theorem 7). -/
structure MAEMachine where
  /-- Number of work tapes of the rejecting verifier `V₀`. -/
  k₀ : ℕ
  /-- Number of work tapes of the accepting verifier `V₁`. -/
  k₁ : ℕ
  /-- Number of control states of `V₀`. -/
  m₀ : ℕ
  /-- Number of control states of `V₁`. -/
  m₁ : ℕ
  /-- Verifier certifying `x ∉ L`. -/
  V₀ : MultiTapePTM k₀ Bool (Fin m₀) Unit
  /-- Verifier certifying `x ∈ L`. -/
  V₁ : MultiTapePTM k₁ Bool (Fin m₁) Unit
  /-- Constant factor in the running time `c * 2 ^ (d * n)`. -/
  c : ℕ
  /-- Exponent in the running time `c * 2 ^ (d * n)`. -/
  d : ℕ
  /-- Constant factor in the proof length `cπ * 2 ^ (dπ * n)`. -/
  cπ : ℕ
  /-- Exponent in the proof length `cπ * 2 ^ (dπ * n)`. -/
  dπ : ℕ

/-- Whether `M : MAEMachine` satisfies the `MA_E ∩ coMA_E` promise on input `x` with bit `b` under
oracle `O`. -/
@[expose]
def MAEMachine.DecidesAt (M : MAEMachine) (O : List Bool → List Bool) (x : List Bool)
    (b : Bool) : Prop :=
  let proofLen := M.cπ * 2 ^ (M.dπ * x.length)
  let fuel := M.c * 2 ^ (M.d * x.length)
  if b then
    (∃ π : BitString proofLen,
      (2 : ℝ) / 3 ≤ machineProb M.V₁ O fuel
        (encPair encBits encBits (x, List.ofFn π)) (fun w => decodeBoolOut w = true)) ∧
    (∀ π : BitString proofLen,
      machineProb M.V₀ O fuel
        (encPair encBits encBits (x, List.ofFn π)) (fun w => decodeBoolOut w = true) ≤
        (1 : ℝ) / 3)
  else
    (∃ π : BitString proofLen,
      (2 : ℝ) / 3 ≤ machineProb M.V₀ O fuel
        (encPair encBits encBits (x, List.ofFn π)) (fun w => decodeBoolOut w = true)) ∧
    (∀ π : BitString proofLen,
      machineProb M.V₁ O fuel
        (encPair encBits encBits (x, List.ofFn π)) (fun w => decodeBoolOut w = true) ≤
        (1 : ℝ) / 3)

theorem MAEMachine.decidesAt_iff (M : MAEMachine) (O : List Bool → List Bool)
    (x : List Bool) (b : Bool) :
    M.DecidesAt O x b ↔
      let proofLen := M.cπ * 2 ^ (M.dπ * x.length)
      let fuel := M.c * 2 ^ (M.d * x.length)
      if b then
        (∃ π : BitString proofLen,
          (2 : ℝ) / 3 ≤ machineProb M.V₁ O fuel
            (encPair encBits encBits (x, List.ofFn π)) (fun w => decodeBoolOut w = true)) ∧
        (∀ π : BitString proofLen,
          machineProb M.V₀ O fuel
            (encPair encBits encBits (x, List.ofFn π)) (fun w => decodeBoolOut w = true) ≤
            (1 : ℝ) / 3)
      else
        (∃ π : BitString proofLen,
          (2 : ℝ) / 3 ≤ machineProb M.V₀ O fuel
            (encPair encBits encBits (x, List.ofFn π)) (fun w => decodeBoolOut w = true)) ∧
        (∀ π : BitString proofLen,
          machineProb M.V₁ O fuel
            (encPair encBits encBits (x, List.ofFn π)) (fun w => decodeBoolOut w = true) ≤
            (1 : ℝ) / 3) := Iff.rfl

/-- `M` decides language `L` relative to oracle `O` when `M.DecidesAt O x (decide (x ∈ L))` holds
for every input `x`. -/
@[expose]
def MAEMachine.DecidesLang (M : MAEMachine) (O : List Bool → List Bool)
    (L : Language Bool) : Prop :=
  ∀ x : List Bool, (x ∈ L → M.DecidesAt O x true) ∧ (x ∉ L → M.DecidesAt O x false)

/-- `M` is *robust* against `h`-size oracle circuits (Section 1.3, Theorem 7): for every oracle `B`,
every input length `n`, and every function `f : BitString n → Bool` computable by a `B`-oracle
circuit of wire size at most `h n`, there exists an input `x : BitString n` on which the
corresponding verifier (`V₁` if `f x = true`, `V₀` if `f x = false`) rejects every proof `π` with
acceptance probability at most `1 / 3` relative to `mleOracle B` (no false positives on
circuit-easy truth tables). -/
@[expose]
def MAEMachine.IsRobustAgainst (M : MAEMachine) (h : ℕ → ℕ) : Prop :=
  ∀ (B : Language Bool) (n : ℕ) (f : BitString n → Bool),
    (∃ C : Circuit oracleSignature n 1,
      oracleCircuitWireSize C ≤ h n ∧
      ∀ x : BitString n, C.eval (oracleInterpretation B) x 0 = f x) →
    ∃ x : BitString n,
      ∀ π : BitString (M.cπ * 2 ^ (M.dπ * n)),
        (if f x then
          machineProb M.V₁ (mleOracle B) (M.c * 2 ^ (M.d * n))
            (encPair encBits encBits (List.ofFn x, List.ofFn π))
            (fun w => decodeBoolOut w = true)
        else
          machineProb M.V₀ (mleOracle B) (M.c * 2 ^ (M.d * n))
            (encPair encBits encBits (List.ofFn x, List.ofFn π))
            (fun w => decodeBoolOut w = true)) ≤ (1 : ℝ) / 3

/-- A robust `MA_E` machine cannot satisfy the `MA_E ∩ coMA_E` promise on all inputs of length `n`
with a truth table computable by a `B`-oracle circuit of wire size at most `h n`. -/
theorem MAEMachine.IsRobustAgainst.no_small_circuit {M : MAEMachine} {h : ℕ → ℕ}
    (hrob : M.IsRobustAgainst h) {B : Language Bool} {n : ℕ} {f : BitString n → Bool}
    (hdec : ∀ x : BitString n, M.DecidesAt (mleOracle B) (List.ofFn x) (f x))
    (C : Circuit oracleSignature n 1) (hsize : oracleCircuitWireSize C ≤ h n) :
    ∃ x : BitString n, C.eval (oracleInterpretation B) x 0 ≠ f x := by
  by_contra hall
  push Not at hall
  obtain ⟨x, hx⟩ := hrob B n f ⟨C, hsize, hall⟩
  have hdx := hdec x
  unfold MAEMachine.DecidesAt at hdx
  simp only [List.length_ofFn] at hdx
  cases hfx : f x with
  | true =>
    simp only [hfx, ↓reduceIte] at hdx
    obtain ⟨π, hπ⟩ := hdx.1
    have hle := hx (fun i => π (Fin.cast (by simp) i))
    simp only [hfx, ↓reduceIte] at hle
    linarith
  | false =>
    simp only [hfx, Bool.false_eq_true, ↓reduceIte] at hdx
    obtain ⟨π, hπ⟩ := hdx.1
    have hle := hx (fun i => π (Fin.cast (by simp) i))
    simp only [hfx, Bool.false_eq_true, ↓reduceIte] at hle
    linarith

/-- `Rob_h-MA_E^{Ã}`: the class of languages decided relative to `mleOracle A` by an
`MA_E ∩ coMA_E`
machine that is robust against `h`-size oracle circuits (Section 1.3, Theorem 7). -/
@[expose]
def RobustMAEWithOracle (h : ℕ → ℕ) (A : Language Bool) : Set (Language Bool) :=
  {L | ∃ M : MAEMachine, M.IsRobustAgainst h ∧ M.DecidesLang (mleOracle A) L}

end Papers.lipics_itcs_2026_37
