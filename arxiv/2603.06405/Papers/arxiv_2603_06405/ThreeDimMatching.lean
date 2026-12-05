module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dildar Ali, Abishek Salaria, Ansh Jasrotia,
   Suman Banerjee, "Tag-specific Regret Minimization Problem in Outdoor Advertising",
   arXiv:2603.06405, https://arxiv.org/abs/2603.06405. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.OneInThreeSAT.Reduction
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Foundations.Data.List.Counting
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD

/-!
# 3-Dimensional Matching and NP-Hardness via Positive 1-in-3 SAT

This module defines the classical **3-Dimensional Matching (3DM)** decision problem and proves its
`NP`-hardness unconditionally under standard Lean axioms by a polynomial-time reduction from
`Cslib.Complexity.PositiveOneInExactThreeSATThree`. It serves as the intermediate combinatorial
problem for proving `NP`-completeness of Numerical 3-Dimensional Matching (`N3DM`), which is used
in the hardness proof of Theorem 1 of `arXiv:2603.06405`.

## Main definitions

* `Papers.arxiv_2603_06405.ThreeDimMatchingInstance`: instance `(size, triples)` of 3DM.
* `Papers.arxiv_2603_06405.encThreeDimMatching`: unary-coordinate polynomial-size bitstring
  encoding of `ThreeDimMatchingInstance`.
* `Papers.arxiv_2603_06405.IsThreeDimMatching`, `ThreeDimMatching`: the 3DM decision problem.
* `Papers.arxiv_2603_06405.cnfToThreeDimMatching`: polynomial-time variable-gear reduction from
  `PositiveOneInExactThreeSATThree` to `ThreeDimMatching`.

## Main results

* `Papers.arxiv_2603_06405.computableInPolyTime_cnfToThreeDimMatching`: the reduction runs in
  multi-tape polynomial time.
* `Papers.arxiv_2603_06405.cnfToThreeDimMatching_mem_iff`: correctness of the reduction.
* `Papers.arxiv_2603_06405.threeDimMatching_npHard`: `ThreeDimMatching` is `NP`-hard.
-/

public section

namespace Papers.arxiv_2603_06405

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Finset

/-- An instance of 3-Dimensional Matching (3DM): ground-set cardinality `size` (`A = B = C =
{0, …, size - 1}`) and a list of candidate triples `(a, b, c)`. -/
@[ext]
structure ThreeDimMatchingInstance where
  /-- Common cardinality `q` of each of the three ground sets. -/
  size : ℕ
  /-- Candidate triples `(a, b, c) ∈ {0, …, size - 1}^3`. -/
  triples : List (ℕ × ℕ × ℕ)
  deriving DecidableEq, Repr

/-- Tuple representation of a `ThreeDimMatchingInstance`. -/
def ThreeDimMatchingInstance.toTuple (x : ThreeDimMatchingInstance) :
    ℕ × List (ℕ × ℕ × ℕ) :=
  (x.size, x.triples)

/-- Inverse of `ThreeDimMatchingInstance.toTuple`. -/
def ThreeDimMatchingInstance.ofTuple (p : ℕ × List (ℕ × ℕ × ℕ)) :
    ThreeDimMatchingInstance :=
  ⟨p.1, p.2⟩

/-- Bitstring encoding of `ThreeDimMatchingInstance` with unary ground-set size and unary triple
coordinates. -/
def encThreeDimMatching : ThreeDimMatchingInstance ↪ List Bool :=
  ⟨fun x =>
      encPair encUnary (encList (encPair encUnary (encPair encUnary encUnary))) x.toTuple,
    fun x y h => by
      have h' := (encPair encUnary
        (encList (encPair encUnary (encPair encUnary encUnary)))).injective h
      cases x; cases y
      simp only [ThreeDimMatchingInstance.toTuple, Prod.mk.injEq] at h'
      rw [h'.1, h'.2]⟩

/-- A subset `S` of triple indices forms a 3-dimensional matching of `x` if every coordinate
`0, …, x.size - 1` in each of the three positions is covered by exactly one selected triple. -/
def IsThreeDimMatching (x : ThreeDimMatchingInstance)
    (S : Finset (Fin x.triples.length)) : Prop :=
  (∀ a < x.size, #{r ∈ S | (x.triples[r]).1 = a} = 1) ∧
    (∀ b < x.size, #{r ∈ S | (x.triples[r]).2.1 = b} = 1) ∧
    (∀ c < x.size, #{r ∈ S | (x.triples[r]).2.2 = c} = 1)

/-- The **3-Dimensional Matching (3DM)** decision problem: well-formed instances whose triples lie
in `{0, …, size - 1}^3` and admit a 3-dimensional matching. -/
def ThreeDimMatching : Set ThreeDimMatchingInstance :=
  {x | (∀ t ∈ x.triples, t.1 < x.size ∧ t.2.1 < x.size ∧ t.2.2 < x.size) ∧
    ∃ S : Finset (Fin x.triples.length), IsThreeDimMatching x S}

/-- Fixed negative instance of `ThreeDimMatching`: size `1` with no candidate triples. -/
def threeDimMatchingNoInstance : ThreeDimMatchingInstance :=
  ⟨1, []⟩

theorem threeDimMatchingNoInstance_notMem :
    threeDimMatchingNoInstance ∉ ThreeDimMatching := by
  rintro ⟨-, S, hA, -, -⟩
  obtain ⟨r, -⟩ := Finset.card_eq_one.mp (hA 0 (by decide))
  exact Nat.not_lt_zero _ r.2

/-- Membership characterization for `ThreeDimMatching`. -/
theorem mem_threeDimMatching_iff {x : ThreeDimMatchingInstance} :
    x ∈ ThreeDimMatching ↔
      (∀ t ∈ x.triples, t.1 < x.size ∧ t.2.1 < x.size ∧ t.2.2 < x.size) ∧
      ∃ S : Finset (Fin x.triples.length),
        (∀ a < x.size, #{r ∈ S | (x.triples[r]).1 = a} = 1) ∧
        (∀ b < x.size, #{r ∈ S | (x.triples[r]).2.1 = b} = 1) ∧
        (∀ c < x.size, #{r ∈ S | (x.triples[r]).2.2 = c} = 1) := by
  rfl

/-- Unpacking a `ThreeDimMatchingInstance` into its tuple is computable in polynomial time. -/
theorem computableInPolyTime_toTuple3DM :
    ComputableInPolyTime ThreeDimMatchingInstance.toTuple encThreeDimMatching
      (encPair encUnary (encList (encPair encUnary (encPair encUnary encUnary)))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Extracting `size` from a `ThreeDimMatchingInstance` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_size3DM :
    ComputableInPolyTime ThreeDimMatchingInstance.size encThreeDimMatching encUnary :=
  (ComputableInPolyTime.fst _ _).comp computableInPolyTime_toTuple3DM

/-- Extracting `triples` from a `ThreeDimMatchingInstance` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_triples3DM :
    ComputableInPolyTime ThreeDimMatchingInstance.triples encThreeDimMatching
      (encList (encPair encUnary (encPair encUnary encUnary))) :=
  (ComputableInPolyTime.snd _ _).comp computableInPolyTime_toTuple3DM

/-! ## Polynomial-Time Reduction from `PositiveOneInExactThreeSATThree` to `ThreeDimMatching` -/

section Reduction

/-- Flat occurrence table `((3*j + s, j), var)` for `j < φ.length` and `s ∈ {0, 1, 2}`. -/
def cnfOccurrences (φ : CNF ℕ) : List ((ℕ × ℕ) × ℕ) :=
  (List.range φ.length).flatMap fun j =>
    [0, 1, 2].map fun s => ((3 * j + s, j), ((φ.getD j []).getD s (0, true)).1)

/-- Ordered list of flat occurrence indices `k ∈ {0, …, 3*m - 1}` of variable `v` in `φ`. -/
def varOccIndices (φ : CNF ℕ) (v : ℕ) : List ℕ :=
  ((cnfOccurrences φ).filter fun e => e.2 == v).map fun e => e.1.1

/-- Cyclic successor of `k` in a list `os` (returning `os[0]` after the last element). -/
def nextInCycle (os : List ℕ) (k : ℕ) : ℕ :=
  let pos := os.idxOf k
  if pos + 1 < os.length then os.getD (pos + 1) k else os.getD 0 k

/-- The five 3DM triples emitted for occurrence entry `((k, j), v)` in a formula with `m`
clauses:
1. true-mode gear triple `(k, k, 2k)` (absorbs the `false` token),
2. false-mode gear triple `(k, nextOcc, 2k + 1)` (absorbs the `true` token),
3. clause TRUE-slot triple `(3m + 3j, 3m + 3j, 2k + 1)`,
4–5. clause FALSE-slot triples `(3m + 3j + 1, 3m + 3j + 1, 2k)` and
   `(3m + 3j + 2, 3m + 3j + 2, 2k)`. -/
def occTriples (φ : CNF ℕ) (e : (ℕ × ℕ) × ℕ) : List (ℕ × ℕ × ℕ) :=
  let m := φ.length
  let k := e.1.1
  let j := e.1.2
  let v := e.2
  let nxt := nextInCycle (varOccIndices φ v) k
  [ (k, k, 2 * k),
    (k, nxt, 2 * k + 1),
    (3 * m + 3 * j, 3 * m + 3 * j, 2 * k + 1),
    (3 * m + 3 * j + 1, 3 * m + 3 * j + 1, 2 * k),
    (3 * m + 3 * j + 2, 3 * m + 3 * j + 2, 2 * k) ]

/-- Reduction from `PositiveOneInExactThreeSATThree` to `ThreeDimMatching`. -/
def cnfToThreeDimMatching (φ : CNF ℕ) : ThreeDimMatchingInstance :=
  if PositiveOneInExactThreeSATThree.syntaxCheck φ then
    ⟨6 * φ.length, (cnfOccurrences φ).flatMap (occTriples φ)⟩
  else
    threeDimMatchingNoInstance

/-! ### Polynomial-time computability of the reduction -/

private theorem computableInPolyTime_ofTuple :
    ComputableInPolyTime ThreeDimMatchingInstance.ofTuple
      (encPair encUnary (encList (encPair encUnary (encPair encUnary encUnary))))
      encThreeDimMatching :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem computableInPolyTime_cnfOccurrences :
    ComputableInPolyTime cnfOccurrences encCNF
      (encList (encPair (encPair encUnary encUnary) encNat)) := by
  have hinner :
      ComputableInPolyTime
        (fun p : (CNF ℕ × ℕ) × ℕ =>
          ((3 * p.1.2 + p.2, p.1.2), ((p.1.1.getD p.1.2 []).getD p.2 (0, true)).1))
        (encPair (encPair encCNF encUnary) encUnary)
        (encPair (encPair encUnary encUnary) encNat) := by
    have hclause :
        ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ => p.1.1.getD p.1.2 [])
          (encPair (encPair encCNF encUnary) encUnary) (encList (encPair encNat encBool)) := by
      unfold encCNF
      fun_prop
    have hlit :
        ComputableInPolyTime
          (fun p : (CNF ℕ × ℕ) × ℕ => (p.1.1.getD p.1.2 []).getD p.2 (0, true))
          (encPair (encPair encCNF encUnary) encUnary) (encPair encNat encBool) :=
      ComputableInPolyTime.listGetDWithInput hclause (by fun_prop) (0, true)
    have hvar :
        ComputableInPolyTime
          (fun p : (CNF ℕ × ℕ) × ℕ => ((p.1.1.getD p.1.2 []).getD p.2 (0, true)).1)
          (encPair (encPair encCNF encUnary) encUnary) encNat :=
      (ComputableInPolyTime.fst encNat encBool).comp hlit
    have hk :
        ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ => 3 * p.1.2 + p.2)
          (encPair (encPair encCNF encUnary) encUnary) encUnary := by
      fun_prop
    exact (hk.prod (by fun_prop)).prod hvar
  have hrow :
      ComputableInPolyTime
        (fun p : CNF ℕ × ℕ =>
          [0, 1, 2].map fun s => ((3 * p.2 + s, p.2), ((p.1.getD p.2 []).getD s (0, true)).1))
        (encPair encCNF encUnary)
        (encList (encPair (encPair encUnary encUnary) encNat)) :=
    ComputableInPolyTime.mapWithInput (by fun_prop) hinner
  unfold cnfOccurrences
  exact ComputableInPolyTime.flatMapWithInput (by unfold encCNF; fun_prop) hrow

attribute [local fun_prop] computableInPolyTime_cnfOccurrences

private theorem computableInPolyTime_varOccIndices :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ => varOccIndices p.1 p.2)
      (encPair encCNF encNat) (encList encUnary) := by
  have hfilt :
      ComputableInPolyTime
        (fun p : CNF ℕ × ℕ => (cnfOccurrences p.1).filter fun e => e.2 == p.2)
        (encPair encCNF encNat)
        (encList (encPair (encPair encUnary encUnary) encNat)) :=
    ComputableInPolyTime.filterWithInput (by fun_prop) (by fun_prop)
  unfold varOccIndices
  exact ComputableInPolyTime.mapWithInput hfilt (by fun_prop)

attribute [local fun_prop] computableInPolyTime_varOccIndices

private theorem computableInPolyTime_nextInCycle :
    ComputableInPolyTime (fun p : List ℕ × ℕ => nextInCycle p.1 p.2)
      (encPair (encList encUnary) encUnary) encUnary := by
  have hidx : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.idxOf p.2)
      (encPair (encList encUnary) encUnary) encUnary :=
    ComputableInPolyTime.idxOf encUnary
  have hcond :
      ComputableInPolyTime (fun p : List ℕ × ℕ => decide (p.1.idxOf p.2 + 1 < p.1.length))
        (encPair (encList encUnary) encUnary) encBool :=
    ComputableInPolyTime.unary_lt' (by fun_prop) (by fun_prop)
  have hbr1 :
      ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.getD (p.1.idxOf p.2 + 1) p.2)
        (encPair (encList encUnary) encUnary) encUnary := by
    have hopt :
        ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.getD (p.1.idxOf p.2 + 1) 0)
          (encPair (encList encUnary) encUnary) encUnary :=
      ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) 0
    have hbr_eq :
        ComputableInPolyTime
          (fun p : List ℕ × ℕ =>
            if decide (p.1.idxOf p.2 + 1 < p.1.length) then p.1.getD (p.1.idxOf p.2 + 1) 0
            else p.2)
          (encPair (encList encUnary) encUnary) encUnary :=
      ComputableInPolyTime.ite' hcond hopt (by fun_prop)
    have hfun : (fun p : List ℕ × ℕ => p.1.getD (p.1.idxOf p.2 + 1) p.2) =
        (fun p : List ℕ × ℕ =>
          if decide (p.1.idxOf p.2 + 1 < p.1.length) then p.1.getD (p.1.idxOf p.2 + 1) 0
          else p.2) := by
      funext p
      by_cases h : p.1.idxOf p.2 + 1 < p.1.length
      · simp [h]
      · simp [h, List.getD_eq_getElem?_getD]
    rwa [hfun]
  have hbr2 :
      ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.getD 0 p.2)
        (encPair (encList encUnary) encUnary) encUnary := by
    have hne : ComputableInPolyTime (fun p : List ℕ × ℕ => decide (0 < p.1.length))
        (encPair (encList encUnary) encUnary) encBool :=
      ComputableInPolyTime.unary_lt' (.const 0) (by fun_prop)
    have h0 : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.getD 0 0)
        (encPair (encList encUnary) encUnary) encUnary :=
      ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.fst (encList encUnary) encUnary)
        (.const 0) 0
    have hite := ComputableInPolyTime.ite' hne h0
      (ComputableInPolyTime.snd (encList encUnary) encUnary)
    have hfun : (fun p : List ℕ × ℕ => p.1.getD 0 p.2) =
        (fun p : List ℕ × ℕ => if decide (0 < p.1.length) then p.1.getD 0 0 else p.2) := by
      funext p
      cases p.1 <;> simp
    rwa [hfun]
  unfold nextInCycle
  simpa using ComputableInPolyTime.ite' hcond hbr1 hbr2

attribute [local fun_prop] computableInPolyTime_nextInCycle

private theorem computableInPolyTime_occTriples :
    ComputableInPolyTime (fun p : CNF ℕ × ((ℕ × ℕ) × ℕ) => occTriples p.1 p.2)
      (encPair encCNF (encPair (encPair encUnary encUnary) encNat))
      (encList (encPair encUnary (encPair encUnary encUnary))) := by
  let encIn := encPair encCNF (encPair (encPair encUnary encUnary) encNat)
  have hm : ComputableInPolyTime (fun p : CNF ℕ × ((ℕ × ℕ) × ℕ) => p.1.length)
      encIn encUnary := by
    dsimp only [encIn]; unfold encCNF; fun_prop
  have hk : ComputableInPolyTime (fun p : CNF ℕ × ((ℕ × ℕ) × ℕ) => p.2.1.1)
      encIn encUnary := by
    dsimp only [encIn]; fun_prop
  have hj : ComputableInPolyTime (fun p : CNF ℕ × ((ℕ × ℕ) × ℕ) => p.2.1.2)
      encIn encUnary := by
    dsimp only [encIn]; fun_prop
  have hv : ComputableInPolyTime (fun p : CNF ℕ × ((ℕ × ℕ) × ℕ) => p.2.2)
      encIn encNat := by
    dsimp only [encIn]; fun_prop
  have hcnf : ComputableInPolyTime (fun p : CNF ℕ × ((ℕ × ℕ) × ℕ) => p.1)
      encIn encCNF := ComputableInPolyTime.fst _ _
  have hnxt : ComputableInPolyTime
      (fun p : CNF ℕ × ((ℕ × ℕ) × ℕ) => nextInCycle (varOccIndices p.1 p.2.2) p.2.1.1)
      encIn encUnary :=
    computableInPolyTime_nextInCycle.comp
      ((computableInPolyTime_varOccIndices.comp (hcnf.prod hv)).prod hk)
  have h2k : ComputableInPolyTime (fun p : CNF ℕ × ((ℕ × ℕ) × ℕ) => 2 * p.2.1.1)
      encIn encUnary := ComputableInPolyTime.unary_mul' (.const 2) hk
  have h2k1 : ComputableInPolyTime (fun p : CNF ℕ × ((ℕ × ℕ) × ℕ) => 2 * p.2.1.1 + 1)
      encIn encUnary := ComputableInPolyTime.unary_add' h2k (.const 1)
  have hbase : ComputableInPolyTime
      (fun p : CNF ℕ × ((ℕ × ℕ) × ℕ) => 3 * p.1.length + 3 * p.2.1.2) encIn encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (.const 3) hm)
      (ComputableInPolyTime.unary_mul' (.const 3) hj)
  have hbase1 : ComputableInPolyTime
      (fun p : CNF ℕ × ((ℕ × ℕ) × ℕ) => 3 * p.1.length + 3 * p.2.1.2 + 1) encIn encUnary :=
    ComputableInPolyTime.unary_add' hbase (.const 1)
  have hbase2 : ComputableInPolyTime
      (fun p : CNF ℕ × ((ℕ × ℕ) × ℕ) => 3 * p.1.length + 3 * p.2.1.2 + 2) encIn encUnary :=
    ComputableInPolyTime.unary_add' hbase (.const 2)
  have ht1 := hk.prod (hk.prod h2k)
  have ht2 := hk.prod (hnxt.prod h2k1)
  have ht3 := hbase.prod (hbase.prod h2k1)
  have ht4 := hbase1.prod (hbase1.prod h2k)
  have ht5 := hbase2.prod (hbase2.prod h2k)
  unfold occTriples
  exact ht1.cons' (ht2.cons' (ht3.cons' (ht4.cons' (ht5.cons' (.const [])))))

/-- The reduction `cnfToThreeDimMatching` is computable in multi-tape polynomial time. -/
theorem computableInPolyTime_cnfToThreeDimMatching :
    ComputableInPolyTime cnfToThreeDimMatching encCNF encThreeDimMatching := by
  have hmain :
      ComputableInPolyTime
        (fun φ : CNF ℕ =>
          ThreeDimMatchingInstance.ofTuple
            (6 * φ.length, (cnfOccurrences φ).flatMap (occTriples φ)))
        encCNF encThreeDimMatching := by
    have htriples :
        ComputableInPolyTime (fun φ : CNF ℕ => (cnfOccurrences φ).flatMap (occTriples φ))
          encCNF (encList (encPair encUnary (encPair encUnary encUnary))) :=
      ComputableInPolyTime.flatMapWithInput computableInPolyTime_cnfOccurrences
        computableInPolyTime_occTriples
    have hsize : ComputableInPolyTime (fun φ : CNF ℕ => 6 * φ.length) encCNF encUnary := by
      unfold encCNF
      fun_prop
    exact computableInPolyTime_ofTuple.comp (hsize.prod htriples)
  have hcheck :
      ComputableInPolyTime PositiveOneInExactThreeSATThree.syntaxCheck encCNF encBool := by
    fun_prop
  unfold cnfToThreeDimMatching
  simpa only [ThreeDimMatchingInstance.ofTuple] using
    ComputableInPolyTime.ite' hcheck hmain (.const threeDimMatchingNoInstance)

/-! ### Structural properties of occurrences and cycles -/

private def varAt (φ : CNF ℕ) (k : ℕ) : ℕ :=
  ((φ.getD (k / 3) []).getD (k % 3) (0, true)).1

private theorem length_cnfOccurrences (φ : CNF ℕ) :
    (cnfOccurrences φ).length = 3 * φ.length := by
  simp [cnfOccurrences, List.length_flatMap, Nat.mul_comm]

private theorem getElem_cnfOccurrences (φ : CNF ℕ) {k : ℕ} (hk : k < 3 * φ.length) :
    (cnfOccurrences φ)[k]'(by rw [length_cnfOccurrences]; exact hk) =
      ((k, k / 3), varAt φ k) := by
  have hdecomp : cnfOccurrences φ =
      (List.range (3 * φ.length)).map fun i => ((i, i / 3), varAt φ i) := by
    apply List.ext_getElem
    · simp [length_cnfOccurrences]
    · intro i hi1 hi2
      rw [length_cnfOccurrences] at hi1
      have hlen : i < 3 * φ.length := hi1
      -- Prove by direct list indexing on flatMap of length-3 lists.
      have hflat : ∀ (n : ℕ) (f : ℕ → ℕ → (ℕ × ℕ) × ℕ),
          ((List.range n).flatMap fun j => [0, 1, 2].map (f j)) =
            (List.range (3 * n)).map fun t => f (t / 3) (t % 3) := by
        intro n f
        induction n with
        | zero => simp
        | succ n ih =>
          rw [List.range_succ, List.flatMap_append, ih, List.flatMap_singleton,
            show 3 * (n + 1) = 3 * n + 3 by omega, List.range_add, List.map_append]
          congr 1
          simp only [List.range_succ, List.range_zero, List.nil_append,
            List.map_cons, List.map_nil, List.cons_append, List.cons.injEq, and_true]
          refine ⟨?_, ?_, ?_⟩ <;> congr 1 <;> omega
      have h1 := hflat φ.length (fun j s => ((3 * j + s, j), ((φ.getD j []).getD s (0, true)).1))
      have h2 : cnfOccurrences φ =
          (List.range (3 * φ.length)).map fun t =>
            ((3 * (t / 3) + t % 3, t / 3), ((φ.getD (t / 3) []).getD (t % 3) (0, true)).1) := h1
      simp only [h2, List.getElem_map, List.getElem_range, varAt]
      congr 2
      omega
  simp only [hdecomp, List.getElem_map, List.getElem_range]

private theorem mem_varOccIndices {φ : CNF ℕ} {v k : ℕ} :
    k ∈ varOccIndices φ v ↔ k < 3 * φ.length ∧ varAt φ k = v := by
  rw [varOccIndices, List.mem_map]
  constructor
  · rintro ⟨e, he, rfl⟩
    rw [List.mem_filter] at he
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he.1
    rw [length_cnfOccurrences] at hi
    rw [getElem_cnfOccurrences φ hi] at he ⊢
    simp only [beq_iff_eq] at he
    exact ⟨hi, he.2⟩
  · rintro ⟨hk, hv⟩
    refine ⟨((k, k / 3), varAt φ k), List.mem_filter.mpr ⟨?_, by simp [hv]⟩, rfl⟩
    rw [← getElem_cnfOccurrences φ hk]
    exact List.getElem_mem _

private theorem nodup_varOccIndices (φ : CNF ℕ) (v : ℕ) : (varOccIndices φ v).Nodup := by
  have hocc : cnfOccurrences φ =
      (List.range (3 * φ.length)).map fun k => ((k, k / 3), varAt φ k) := by
    apply List.ext_getElem
    · simp [length_cnfOccurrences]
    · intro k hk _
      rw [length_cnfOccurrences] at hk
      simp [getElem_cnfOccurrences φ hk]
  have haux : ∀ L : List ℕ,
      (((L.map fun k => ((k, k / 3), varAt φ k)).filter fun e => e.2 == v).map fun e => e.1.1) =
        L.filter fun k => varAt φ k == v := by
    intro L
    induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.filter_cons]
      split_ifs <;> simp [ih]
  rw [varOccIndices, hocc, haux]
  exact List.nodup_range.filter _

private theorem nextInCycle_mem {os : List ℕ} {k : ℕ} (hk : k ∈ os) :
    nextInCycle os k ∈ os := by
  unfold nextInCycle
  dsimp only
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ h]
    exact List.getElem_mem h
  · have hpos : 0 < os.length := List.length_pos_of_mem hk
    rw [List.getD_eq_getElem _ _ hpos]
    exact List.getElem_mem hpos

private theorem nextInCycle_idxOf {os : List ℕ} (hnd : os.Nodup) {k : ℕ} (hk : k ∈ os) :
    os.idxOf (nextInCycle os k) = (os.idxOf k + 1) % os.length := by
  have hlt : os.idxOf k < os.length := List.idxOf_lt_length_iff.mpr hk
  unfold nextInCycle
  dsimp only
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ h, List.Nodup.idxOf_getElem hnd, Nat.mod_eq_of_lt h]
  · have heq : os.idxOf k + 1 = os.length := by omega
    have hpos : 0 < os.length := by omega
    rw [List.getD_eq_getElem _ _ hpos, List.Nodup.idxOf_getElem hnd, heq, Nat.mod_self]

private theorem nextInCycle_inj {os : List ℕ} (hnd : os.Nodup) {k₁ k₂ : ℕ}
    (hk₁ : k₁ ∈ os) (hk₂ : k₂ ∈ os) (heq : nextInCycle os k₁ = nextInCycle os k₂) :
    k₁ = k₂ := by
  have hidx := congrArg os.idxOf heq
  rw [nextInCycle_idxOf hnd hk₁, nextInCycle_idxOf hnd hk₂] at hidx
  have h1 : os.idxOf k₁ < os.length := List.idxOf_lt_length_iff.mpr hk₁
  have h2 : os.idxOf k₂ < os.length := List.idxOf_lt_length_iff.mpr hk₂
  have hidx_eq : os.idxOf k₁ = os.idxOf k₂ := by
    by_cases ha : os.idxOf k₁ + 1 < os.length <;> by_cases hb : os.idxOf k₂ + 1 < os.length
    · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hidx; omega
    · have : os.idxOf k₂ + 1 = os.length := by omega
      rw [Nat.mod_eq_of_lt ha, this, Nat.mod_self] at hidx; omega
    · have : os.idxOf k₁ + 1 = os.length := by omega
      rw [this, Nat.mod_self, Nat.mod_eq_of_lt hb] at hidx; omega
    · omega
  exact (List.idxOf_inj hk₁).mp hidx_eq

private theorem nextInCycle_surj {os : List ℕ} (hnd : os.Nodup) {y : ℕ} (hy : y ∈ os) :
    ∃ x ∈ os, nextInCycle os x = y := by
  have hpos : 0 < os.length := List.length_pos_of_mem hy
  have hyi : os.idxOf y < os.length := List.idxOf_lt_length_iff.mpr hy
  let prevIdx := if os.idxOf y = 0 then os.length - 1 else os.idxOf y - 1
  have hp : prevIdx < os.length := by
    dsimp only [prevIdx]
    split_ifs <;> omega
  refine ⟨os[prevIdx], List.getElem_mem hp, ?_⟩
  have hidx : os.idxOf (nextInCycle os os[prevIdx]) = os.idxOf y := by
    rw [nextInCycle_idxOf hnd (List.getElem_mem hp), List.Nodup.idxOf_getElem hnd]
    dsimp only [prevIdx]
    split_ifs with h0
    · rw [show os.length - 1 + 1 = os.length by omega, Nat.mod_self, h0]
    · rw [show os.idxOf y - 1 + 1 = os.idxOf y by omega, Nat.mod_eq_of_lt hyi]
  exact (List.idxOf_inj (nextInCycle_mem (List.getElem_mem hp))).mp hidx

private theorem nextInCycle_iterate_reaches {os : List ℕ} (hnd : os.Nodup)
    {k₁ k₂ : ℕ} (hk₁ : k₁ ∈ os) (hk₂ : k₂ ∈ os) :
    ∃ t : ℕ, (nextInCycle os)^[t] k₁ = k₂ := by
  have h1 : os.idxOf k₁ < os.length := List.idxOf_lt_length_iff.mpr hk₁
  have h2 : os.idxOf k₂ < os.length := List.idxOf_lt_length_iff.mpr hk₂
  have hiter : ∀ t : ℕ, (nextInCycle os)^[t] k₁ ∈ os ∧
      os.idxOf ((nextInCycle os)^[t] k₁) = (os.idxOf k₁ + t) % os.length := by
    intro t
    induction t with
    | zero => exact ⟨hk₁, by simp [Nat.mod_eq_of_lt h1]⟩
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨nextInCycle_mem ih.1, ?_⟩
      rw [nextInCycle_idxOf hnd ih.1, ih.2, Nat.mod_add_mod, Nat.add_assoc]
  let t := (os.idxOf k₂ + os.length - os.idxOf k₁) % os.length
  refine ⟨t, ?_⟩
  have ⟨hmem, hidx⟩ := hiter t
  have hmod : (os.idxOf k₁ + t) % os.length = os.idxOf k₂ := by
    dsimp only [t]
    rw [Nat.add_mod_mod]
    have hsum : os.idxOf k₁ + (os.idxOf k₂ + os.length - os.idxOf k₁) =
        os.idxOf k₂ + os.length := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt h2]
  exact (List.idxOf_inj hmem).mp (hidx.trans hmod)

private def nextOcc (φ : CNF ℕ) (k : ℕ) : ℕ :=
  nextInCycle (varOccIndices φ (varAt φ k)) k

private theorem nextOcc_lt {φ : CNF ℕ} {k : ℕ} (hk : k < 3 * φ.length) :
    nextOcc φ k < 3 * φ.length :=
  (mem_varOccIndices.mp (nextInCycle_mem (mem_varOccIndices.mpr ⟨hk, rfl⟩))).1

private theorem varAt_nextOcc {φ : CNF ℕ} {k : ℕ} (hk : k < 3 * φ.length) :
    varAt φ (nextOcc φ k) = varAt φ k :=
  (mem_varOccIndices.mp (nextInCycle_mem (mem_varOccIndices.mpr ⟨hk, rfl⟩))).2

private theorem nextOcc_inj {φ : CNF ℕ} {k₁ k₂ : ℕ}
    (hk₁ : k₁ < 3 * φ.length) (hk₂ : k₂ < 3 * φ.length)
    (heq : nextOcc φ k₁ = nextOcc φ k₂) : k₁ = k₂ := by
  have hv : varAt φ k₁ = varAt φ k₂ := by
    rw [← varAt_nextOcc hk₁, heq, varAt_nextOcc hk₂]
  have h1 : k₁ ∈ varOccIndices φ (varAt φ k₁) := mem_varOccIndices.mpr ⟨hk₁, rfl⟩
  have h2 : k₂ ∈ varOccIndices φ (varAt φ k₁) := mem_varOccIndices.mpr ⟨hk₂, hv.symm⟩
  unfold nextOcc at heq
  rw [← hv] at heq
  exact nextInCycle_inj (nodup_varOccIndices φ (varAt φ k₁)) h1 h2 heq

private theorem nextOcc_surj {φ : CNF ℕ} {y : ℕ} (hy : y < 3 * φ.length) :
    ∃ x < 3 * φ.length, nextOcc φ x = y := by
  have hy' : y ∈ varOccIndices φ (varAt φ y) := mem_varOccIndices.mpr ⟨hy, rfl⟩
  obtain ⟨x, hx, hxy⟩ := nextInCycle_surj (nodup_varOccIndices φ (varAt φ y)) hy'
  obtain ⟨hxlt, hxv⟩ := mem_varOccIndices.mp hx
  refine ⟨x, hxlt, ?_⟩
  unfold nextOcc
  rw [hxv]
  exact hxy

/-! ### Indexing of triples in `cnfToThreeDimMatching` -/

private theorem length_flatMap_occTriples_aux (φ : CNF ℕ) (L : List ((ℕ × ℕ) × ℕ)) :
    (L.flatMap (occTriples φ)).length = 5 * L.length := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, ih]
    have : (occTriples φ a).length = 5 := rfl
    omega

private theorem length_flatMap_occTriples (φ : CNF ℕ) :
    ((cnfOccurrences φ).flatMap (occTriples φ)).length = 15 * φ.length := by
  rw [length_flatMap_occTriples_aux, length_cnfOccurrences]
  omega

private theorem getElem_flatMap_occTriples (φ : CNF ℕ) {idx : ℕ}
    (hidx : idx < 15 * φ.length) :
    ((cnfOccurrences φ).flatMap (occTriples φ))[idx]'(by
      rw [length_flatMap_occTriples]; exact hidx) =
      let k := idx / 5
      let p := idx % 5
      let m := φ.length
      if p = 0 then (k, k, 2 * k)
      else if p = 1 then (k, nextOcc φ k, 2 * k + 1)
      else if p = 2 then (3 * m + 3 * (k / 3), 3 * m + 3 * (k / 3), 2 * k + 1)
      else if p = 3 then (3 * m + 3 * (k / 3) + 1, 3 * m + 3 * (k / 3) + 1, 2 * k)
      else (3 * m + 3 * (k / 3) + 2, 3 * m + 3 * (k / 3) + 2, 2 * k) := by
  have hflat : ∀ (L : List ((ℕ × ℕ) × ℕ)) (i : ℕ) (hi : i < 5 * L.length),
      (L.flatMap (occTriples φ))[i]'(by rw [length_flatMap_occTriples_aux]; exact hi) =
        (occTriples φ (L[i / 5]'(by omega)))[i % 5]'(by
          have : (occTriples φ (L[i / 5]'(by omega))).length = 5 := rfl
          omega) := by
    intro L
    induction L with
    | nil => intro i hi; simp at hi
    | cons a t ih =>
      intro i hi
      simp only [List.flatMap_cons]
      by_cases h5 : i < 5
      · rw [List.getElem_append_left (by
          have : (occTriples φ a).length = 5 := rfl; omega)]
        have hdiv : i / 5 = 0 := Nat.div_eq_of_lt h5
        have hmod : i % 5 = i := Nat.mod_eq_of_lt h5
        simp [hdiv, hmod]
      · have hge : 5 ≤ i := Nat.le_of_not_lt h5
        rw [List.getElem_append_right (by
          have : (occTriples φ a).length = 5 := rfl; omega)]
        have hlen5 : (occTriples φ a).length = 5 := rfl
        have hi' : i - 5 < 5 * t.length := by simp at hi; omega
        have hstep := ih (i - 5) hi'
        have hdiv : i / 5 = (i - 5) / 5 + 1 := by omega
        have hmod : i % 5 = (i - 5) % 5 := by omega
        simp only [hlen5] at *
        rw [hstep]
        simp [hdiv, hmod]
  have hi5 : idx < 5 * (cnfOccurrences φ).length := by
    rw [length_cnfOccurrences]; omega
  have hk : idx / 5 < 3 * φ.length := by omega
  rw [hflat (cnfOccurrences φ) idx hi5, getElem_cnfOccurrences φ hk]
  have hmod : idx % 5 < 5 := Nat.mod_lt _ (by decide)
  have hcases : ∀ (p : ℕ) (hp : p < 5),
      (occTriples φ ((idx / 5, idx / 5 / 3), varAt φ (idx / 5)))[p]'(by
        have : (occTriples φ ((idx / 5, idx / 5 / 3), varAt φ (idx / 5))).length = 5 := rfl
        omega) =
        let k := idx / 5
        let m := φ.length
        if p = 0 then (k, k, 2 * k)
        else if p = 1 then (k, nextOcc φ k, 2 * k + 1)
        else if p = 2 then (3 * m + 3 * (k / 3), 3 * m + 3 * (k / 3), 2 * k + 1)
        else if p = 3 then (3 * m + 3 * (k / 3) + 1, 3 * m + 3 * (k / 3) + 1, 2 * k)
        else (3 * m + 3 * (k / 3) + 2, 3 * m + 3 * (k / 3) + 2, 2 * k) := by
    intro p hp
    rcases p with _ | _ | _ | _ | _ | n
    · rfl
    · simp [occTriples, nextOcc]
    · simp [occTriples]
    · simp [occTriples]
    · simp [occTriples]
    · omega
  exact hcases (idx % 5) hmod

private theorem bounds_flatMap_occTriples (φ : CNF ℕ) :
    ∀ t ∈ (cnfOccurrences φ).flatMap (occTriples φ),
      t.1 < 6 * φ.length ∧ t.2.1 < 6 * φ.length ∧ t.2.2 < 6 * φ.length := by
  intro t ht
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ht
  rw [length_flatMap_occTriples] at hidx
  rw [getElem_flatMap_occTriples φ hidx]
  have hk : idx / 5 < 3 * φ.length := by omega
  have hnxt : nextOcc φ (idx / 5) < 3 * φ.length := nextOcc_lt hk
  dsimp only
  split_ifs <;> exact ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩

/-! ### Correctness: Forward and Backward directions -/

private theorem mem_threeDimMatching_of_oneSatisfiable {φ : CNF ℕ}
    (hs : PositiveOneInExactThreeSATThree.syntaxCheck φ = true) (h : φ.OneSatisfiable) :
    cnfToThreeDimMatching φ ∈ ThreeDimMatching := by
  classical
  obtain ⟨hcl, hpos, -⟩ := (PositiveOneInExactThreeSATThree.syntaxCheck_iff φ).mp hs
  rw [OneSAT.positiveCheck_iff] at hpos
  obtain ⟨σ, hσ⟩ := h
  set m := φ.length with hm
  -- Every clause `j < m` has a unique position `s < 3` whose variable is true under `σ`.
  have hcl_len : ∀ j < m, (φ.getD j []).length = 3 := fun j hj => by
    rw [List.getD_eq_getElem _ _ hj]
    exact (hcl _ (List.getElem_mem hj)).1
  have hone : ∀ j < m,
      ((φ.getD j []).map Prod.fst).countP σ = 1 := fun j hj => by
    rw [List.getD_eq_getElem _ _ hj]
    have heval := List.all_eq_true.mp hσ _ (List.getElem_mem hj)
    simp only [Clause.evalOne, beq_iff_eq] at heval
    rw [List.countP_map]
    refine (List.countP_congr fun l hl => ?_).symm.trans heval
    simp [Literal.eval, hpos _ (List.getElem_mem hj) l hl]
  have hex_unique : ∀ j < m,
      ∃ s₀ < 3, σ (varAt φ (3 * j + s₀)) = true ∧
        ∀ s < 3, σ (varAt φ (3 * j + s)) = true → s = s₀ := by
    intro j hj
    have hcount := hone j hj
    have hl3 := hcl_len j hj
    have hmem : ∀ s (hs3 : s < 3),
        ((φ.getD j []).map Prod.fst)[s]'(by rw [List.length_map, hl3]; omega) =
        varAt φ (3 * j + s) := fun s hs3 => by
      simp only [List.getElem_map, varAt]
      have hdiv : (3 * j + s) / 3 = j := by omega
      have hmod : (3 * j + s) % 3 = s := by omega
      rw [hdiv, hmod, List.getD_eq_getElem (φ.getD j []) (0, true) (by omega)]
    have hsum : (if σ (varAt φ (3 * j + 0)) then 1 else 0) +
        (if σ (varAt φ (3 * j + 1)) then 1 else 0) +
        (if σ (varAt φ (3 * j + 2)) then 1 else 0) = 1 := by
      have hlist : (φ.getD j []).map Prod.fst =
          [varAt φ (3 * j + 0), varAt φ (3 * j + 1), varAt φ (3 * j + 2)] := by
        apply List.ext_getElem
        · rw [List.length_map, hl3]; rfl
        · intro i hi1 hi2
          have hi3 : i < 3 := by simpa using hi2
          rw [hmem i hi3]
          interval_cases i <;> rfl
      rw [hlist] at hcount
      simp only [List.countP_cons, List.countP_nil] at hcount
      split_ifs at hcount ⊢ <;> omega
    by_cases b0 : σ (varAt φ (3 * j + 0)) = true <;>
      by_cases b1 : σ (varAt φ (3 * j + 1)) = true <;>
      by_cases b2 : σ (varAt φ (3 * j + 2)) = true
    all_goals simp only [b0, b1, b2, ↓reduceIte, Bool.false_eq_true] at hsum
    · omega
    · omega
    · omega
    · refine ⟨0, by decide, b0, fun s hs3 hst => ?_⟩
      interval_cases s <;> simp_all
    · omega
    · refine ⟨1, by decide, b1, fun s hs3 hst => ?_⟩
      interval_cases s <;> simp_all
    · refine ⟨2, by decide, b2, fun s hs3 hst => ?_⟩
      interval_cases s <;> simp_all
    · omega
  -- Helper: the unique true position `truePos j` and the two false positions `falsePos1 j`,
  -- `falsePos2 j` in clause `j`.
  let truePos (j : ℕ) : ℕ :=
    if σ (varAt φ (3 * j)) then 0 else if σ (varAt φ (3 * j + 1)) then 1 else 2
  let falsePos1 (j : ℕ) : ℕ := if truePos j = 0 then 1 else 0
  let falsePos2 (j : ℕ) : ℕ := if truePos j = 2 then 1 else 2
  have hpos_spec : ∀ j < m,
      truePos j < 3 ∧ falsePos1 j < 3 ∧ falsePos2 j < 3 ∧
      truePos j ≠ falsePos1 j ∧ truePos j ≠ falsePos2 j ∧ falsePos1 j ≠ falsePos2 j ∧
      σ (varAt φ (3 * j + truePos j)) = true ∧
      σ (varAt φ (3 * j + falsePos1 j)) = false ∧
      σ (varAt φ (3 * j + falsePos2 j)) = false := by
    intro j hj
    obtain ⟨s₀, hs₀, ht₀, huniq⟩ := hex_unique j hj
    have htp : truePos j = s₀ := by
      dsimp only [truePos]
      by_cases h0 : σ (varAt φ (3 * j)) = true
      · rw [ite_eq_left h0]
        exact huniq 0 (by decide) h0
      · rw [ite_eq_right h0]
        by_cases h1 : σ (varAt φ (3 * j + 1)) = true
        · rw [ite_eq_left h1]
          exact huniq 1 (by decide) h1
        · rw [ite_eq_right h1]
          have : s₀ = 2 := by
            interval_cases s₀
            · exact absurd ht₀ h0
            · exact absurd ht₀ h1
            · rfl
          exact this.symm
    have hnot : ∀ s < 3, s ≠ s₀ → σ (varAt φ (3 * j + s)) = false := fun s hs3 hne => by
      cases hv : σ (varAt φ (3 * j + s))
      · rfl
      · exact absurd (huniq s hs3 hv) hne
    dsimp only [falsePos1, falsePos2]
    rw [htp]
    interval_cases s₀ <;>
      refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ht₀,
        hnot _ (by decide) (by decide), hnot _ (by decide) (by decide)⟩
  -- Define the matching index set `S` on `x := cnfToThreeDimMatching φ`.
  have hx : cnfToThreeDimMatching φ = ⟨6 * m, (cnfOccurrences φ).flatMap (occTriples φ)⟩ := by
    simp [cnfToThreeDimMatching, hs, hm]
  rw [hx]
  refine ⟨bounds_flatMap_occTriples φ, ?_⟩
  let len := ((cnfOccurrences φ).flatMap (occTriples φ)).length
  have hlen : len = 15 * m := length_flatMap_occTriples φ
  let sel (idx : ℕ) : Prop :=
    let k := idx / 5
    let p := idx % 5
    (p = 0 ∧ σ (varAt φ k) = true) ∨
    (p = 1 ∧ σ (varAt φ k) = false) ∨
    (p = 2 ∧ k % 3 = truePos (k / 3)) ∨
    (p = 3 ∧ k % 3 = falsePos1 (k / 3)) ∨
    (p = 4 ∧ k % 3 = falsePos2 (k / 3))
  let S : Finset (Fin len) := Finset.univ.filter fun r => sel r.1
  have hget : ∀ r : Fin len,
      ((cnfOccurrences φ).flatMap (occTriples φ))[r] =
        let k := r.1 / 5
        let p := r.1 % 5
        if p = 0 then (k, k, 2 * k)
        else if p = 1 then (k, nextOcc φ k, 2 * k + 1)
        else if p = 2 then (3 * m + 3 * (k / 3), 3 * m + 3 * (k / 3), 2 * k + 1)
        else if p = 3 then (3 * m + 3 * (k / 3) + 1, 3 * m + 3 * (k / 3) + 1, 2 * k)
        else (3 * m + 3 * (k / 3) + 2, 3 * m + 3 * (k / 3) + 2, 2 * k) := fun r =>
    getElem_flatMap_occTriples φ (by omega)
  refine ⟨S, ?_, ?_, ?_⟩
  · -- Coordinate 1 (`A`): every `a < 6 * m` is covered by exactly one `r ∈ S`.
    intro a ha
    dsimp only at ha ⊢
    by_cases ha3 : a < 3 * m
    · let r₀ : Fin len := ⟨5 * a + if σ (varAt φ a) then 0 else 1, by split_ifs <;> omega⟩
      refine Finset.card_eq_one.mpr ⟨r₀, Finset.ext fun r => ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, S, sel]
      rw [hget r]
      constructor
      · rintro ⟨hsel, hfst⟩
        apply Fin.ext
        have hr5 : r.1 % 5 < 5 := Nat.mod_lt _ (by decide)
        interval_cases hp : r.1 % 5
        · simp only [↓reduceIte] at hfst
          simp only [true_and, Nat.zero_ne_one, OfNat.zero_ne_ofNat, false_and, or_false] at hsel
          rw [hfst] at hsel
          have hr0 : r₀.1 = 5 * a := by simp [r₀, hsel]
          omega
        · simp only [Nat.one_ne_zero, ↓reduceIte] at hfst
          simp only [Nat.one_ne_zero, OfNat.one_ne_ofNat, false_and, true_and, false_or,
            or_false] at hsel
          rw [hfst] at hsel
          have hr0 : r₀.1 = 5 * a + 1 := by simp [r₀, hsel]
          omega
        · simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
            ↓reduceIte] at hfst; omega
        · simp only [show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
            show (3 : ℕ) ≠ 2 by decide, ↓reduceIte] at hfst; omega
        · simp only [show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
            show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte] at hfst; omega
      · rintro rfl
        dsimp only [r₀]
        cases hσa : σ (varAt φ a)
        · have hdiv : (5 * a + 1) / 5 = a := by omega
          have hmod : (5 * a + 1) % 5 = 1 := by omega
          simp [hdiv, hmod, hσa]
        · have hdiv : (5 * a) / 5 = a := by omega
          have hmod : (5 * a) % 5 = 0 := by omega
          simp [hdiv, hmod, hσa]
    · let j := (a - 3 * m) / 3
      let q := (a - 3 * m) % 3
      have hj : j < m := by omega
      have hq : q < 3 := Nat.mod_lt _ (by decide)
      have ha_eq : a = 3 * m + 3 * j + q := by omega
      have hps := hpos_spec j hj
      let s₀ := if q = 0 then truePos j else if q = 1 then falsePos1 j else falsePos2 j
      have hs₀_lt : s₀ < 3 := by dsimp only [s₀]; split_ifs <;> omega
      let r₀ : Fin len := ⟨5 * (3 * j + s₀) + (q + 2), by omega⟩
      refine Finset.card_eq_one.mpr ⟨r₀, Finset.ext fun r => ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, S, sel]
      rw [hget r]
      constructor
      · rintro ⟨hsel, hfst⟩
        apply Fin.ext
        have hr5 : r.1 % 5 < 5 := Nat.mod_lt _ (by decide)
        have hrlt : r.1 < 15 * m := by have := r.2; omega
        have hk3 : r.1 / 5 < 3 * m := by omega
        interval_cases hp : r.1 % 5
        · simp only [↓reduceIte] at hfst; omega
        · simp only [Nat.one_ne_zero, ↓reduceIte] at hfst; omega
        · simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
            ↓reduceIte] at hfst
          simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
            show (2 : ℕ) ≠ 3 by decide, show (2 : ℕ) ≠ 4 by decide,
            false_and, true_and, false_or, or_false] at hsel
          have hq0 : q = 0 := by omega
          have hj_eq : r.1 / 5 / 3 = j := by omega
          rw [hj_eq] at hsel
          have hs_eq : s₀ = truePos j := by simp [s₀, hq0]
          have hr0 : r₀.1 = 5 * (3 * j + s₀) + 2 := by dsimp only [r₀]; omega
          omega
        · simp only [show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
            show (3 : ℕ) ≠ 2 by decide, ↓reduceIte] at hfst
          simp only [show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
            show (3 : ℕ) ≠ 2 by decide, show (3 : ℕ) ≠ 4 by decide,
            false_and, true_and, false_or, or_false] at hsel
          have hq1 : q = 1 := by omega
          have hj_eq : r.1 / 5 / 3 = j := by omega
          rw [hj_eq] at hsel
          have hs_eq : s₀ = falsePos1 j := by simp [s₀, hq1]
          have hr0 : r₀.1 = 5 * (3 * j + s₀) + 3 := by dsimp only [r₀]; omega
          omega
        · simp only [show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
            show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte] at hfst
          simp only [show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
            show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide,
            false_and, true_and, false_or] at hsel
          have hq2 : q = 2 := by omega
          have hj_eq : r.1 / 5 / 3 = j := by omega
          rw [hj_eq] at hsel
          have hs_eq : s₀ = falsePos2 j := by simp [s₀, hq2]
          have hr0 : r₀.1 = 5 * (3 * j + s₀) + 4 := by dsimp only [r₀]; omega
          omega
      · rintro rfl
        have hdiv : r₀.1 / 5 = 3 * j + s₀ := by dsimp only [r₀]; omega
        have hmod : r₀.1 % 5 = q + 2 := by dsimp only [r₀]; omega
        have hj' : (3 * j + s₀) / 3 = j := by omega
        have hs' : (3 * j + s₀) % 3 = s₀ := by omega
        rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2) with hq0 | hq1 | hq2
        · have hs0 : s₀ = truePos j := by simp [s₀, hq0]
          simp only [hdiv, hmod, hj', hs']
          simp [hq0, hs0, ha_eq]
        · have hs1 : s₀ = falsePos1 j := by simp [s₀, hq1]
          simp only [hdiv, hmod, hj', hs']
          simp [hq1, hs1, ha_eq]
        · have hs2 : s₀ = falsePos2 j := by simp [s₀, hq2]
          simp only [hdiv, hmod, hj', hs']
          simp [hq2, hs2, ha_eq]
  · -- Coordinate 2 (`B`): every `b < 6 * m` is covered by exactly one `r ∈ S`.
    intro b hb
    dsimp only at hb ⊢
    by_cases hb3 : b < 3 * m
    · obtain ⟨prev, hprev_lt, hprev_eq⟩ := nextOcc_surj hb3
      have hvar_prev : varAt φ prev = varAt φ b := by
        rw [← varAt_nextOcc hprev_lt, hprev_eq]
      let r₀ : Fin len :=
        if σ (varAt φ b) then ⟨5 * b, by omega⟩ else ⟨5 * prev + 1, by omega⟩
      refine Finset.card_eq_one.mpr ⟨r₀, Finset.ext fun r => ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, S, sel]
      rw [hget r]
      constructor
      · rintro ⟨hsel, hsnd⟩
        apply Fin.ext
        have hr5 : r.1 % 5 < 5 := Nat.mod_lt _ (by decide)
        have hrlt : r.1 < 15 * m := by have := r.2; omega
        have hk3 : r.1 / 5 < 3 * m := by omega
        interval_cases hp : r.1 % 5
        · simp only [↓reduceIte] at hsnd
          simp only [true_and, Nat.zero_ne_one, OfNat.zero_ne_ofNat, false_and, or_false] at hsel
          rw [hsnd] at hsel
          have hr0 : r₀.1 = 5 * b := by simp [r₀, hsel]
          omega
        · simp only [Nat.one_ne_zero, ↓reduceIte] at hsnd
          simp only [Nat.one_ne_zero, OfNat.one_ne_ofNat, false_and, true_and, false_or,
            or_false] at hsel
          have hkeq : r.1 / 5 = prev := nextOcc_inj hk3 hprev_lt (hsnd.trans hprev_eq.symm)
          have hσb : σ (varAt φ b) = false := by
            rw [← hvar_prev, ← hkeq]; exact hsel
          have hr0 : r₀.1 = 5 * prev + 1 := by simp [r₀, hσb]
          omega
        · simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
            ↓reduceIte] at hsnd; omega
        · simp only [show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
            show (3 : ℕ) ≠ 2 by decide, ↓reduceIte] at hsnd; omega
        · simp only [show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
            show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte] at hsnd; omega
      · rintro rfl
        cases hσb : σ (varAt φ b)
        · have hr0 : r₀.1 = 5 * prev + 1 := by simp [r₀, hσb]
          have hdiv : r₀.1 / 5 = prev := by omega
          have hmod : r₀.1 % 5 = 1 := by omega
          simp [hdiv, hmod, hprev_eq, hvar_prev, hσb]
        · have hr0 : r₀.1 = 5 * b := by simp [r₀, hσb]
          have hdiv : r₀.1 / 5 = b := by omega
          have hmod : r₀.1 % 5 = 0 := by omega
          simp [hdiv, hmod, hσb]
    · let j := (b - 3 * m) / 3
      let q := (b - 3 * m) % 3
      have hj : j < m := by omega
      have hq : q < 3 := Nat.mod_lt _ (by decide)
      have hb_eq : b = 3 * m + 3 * j + q := by omega
      have hps := hpos_spec j hj
      let s₀ := if q = 0 then truePos j else if q = 1 then falsePos1 j else falsePos2 j
      have hs₀_lt : s₀ < 3 := by dsimp only [s₀]; split_ifs <;> omega
      let r₀ : Fin len := ⟨5 * (3 * j + s₀) + (q + 2), by omega⟩
      refine Finset.card_eq_one.mpr ⟨r₀, Finset.ext fun r => ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, S, sel]
      rw [hget r]
      constructor
      · rintro ⟨hsel, hsnd⟩
        apply Fin.ext
        have hr5 : r.1 % 5 < 5 := Nat.mod_lt _ (by decide)
        have hrlt : r.1 < 15 * m := by have := r.2; omega
        have hk3 : r.1 / 5 < 3 * m := by omega
        have hnxt3 : nextOcc φ (r.1 / 5) < 3 * m := nextOcc_lt hk3
        interval_cases hp : r.1 % 5
        · simp only [↓reduceIte] at hsnd; omega
        · simp only [Nat.one_ne_zero, ↓reduceIte] at hsnd; omega
        · simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
            ↓reduceIte] at hsnd
          simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
            show (2 : ℕ) ≠ 3 by decide, show (2 : ℕ) ≠ 4 by decide,
            false_and, true_and, false_or, or_false] at hsel
          have hq0 : q = 0 := by omega
          have hj_eq : r.1 / 5 / 3 = j := by omega
          rw [hj_eq] at hsel
          have hs_eq : s₀ = truePos j := by simp [s₀, hq0]
          have hr0 : r₀.1 = 5 * (3 * j + s₀) + 2 := by dsimp only [r₀]; omega
          omega
        · simp only [show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
            show (3 : ℕ) ≠ 2 by decide, ↓reduceIte] at hsnd
          simp only [show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
            show (3 : ℕ) ≠ 2 by decide, show (3 : ℕ) ≠ 4 by decide,
            false_and, true_and, false_or, or_false] at hsel
          have hq1 : q = 1 := by omega
          have hj_eq : r.1 / 5 / 3 = j := by omega
          rw [hj_eq] at hsel
          have hs_eq : s₀ = falsePos1 j := by simp [s₀, hq1]
          have hr0 : r₀.1 = 5 * (3 * j + s₀) + 3 := by dsimp only [r₀]; omega
          omega
        · simp only [show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
            show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte] at hsnd
          simp only [show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
            show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide,
            false_and, true_and, false_or] at hsel
          have hq2 : q = 2 := by omega
          have hj_eq : r.1 / 5 / 3 = j := by omega
          rw [hj_eq] at hsel
          have hs_eq : s₀ = falsePos2 j := by simp [s₀, hq2]
          have hr0 : r₀.1 = 5 * (3 * j + s₀) + 4 := by dsimp only [r₀]; omega
          omega
      · rintro rfl
        have hdiv : r₀.1 / 5 = 3 * j + s₀ := by dsimp only [r₀]; omega
        have hmod : r₀.1 % 5 = q + 2 := by dsimp only [r₀]; omega
        have hj' : (3 * j + s₀) / 3 = j := by omega
        have hs' : (3 * j + s₀) % 3 = s₀ := by omega
        rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2) with hq0 | hq1 | hq2
        · have hs0 : s₀ = truePos j := by simp [s₀, hq0]
          simp only [hdiv, hmod, hj', hs']
          simp [hq0, hs0, hb_eq]
        · have hs1 : s₀ = falsePos1 j := by simp [s₀, hq1]
          simp only [hdiv, hmod, hj', hs']
          simp [hq1, hs1, hb_eq]
        · have hs2 : s₀ = falsePos2 j := by simp [s₀, hq2]
          simp only [hdiv, hmod, hj', hs']
          simp [hq2, hs2, hb_eq]
  · -- Coordinate 3 (`C`): every token `c < 6 * m` is covered by exactly one `r ∈ S`.
    intro c hc
    dsimp only at hc ⊢
    let k := c / 2
    let j := k / 3
    let s := k % 3
    have hk : k < 3 * m := by omega
    have hj : j < m := by omega
    have hs3 : s < 3 := Nat.mod_lt _ (by decide)
    have hk_eq : k = 3 * j + s := by omega
    have hps := hpos_spec j hj
    by_cases hpar : c % 2 = 0
    · have hc_eq : c = 2 * k := by omega
      let p₀ : ℕ :=
        if σ (varAt φ k) then 0 else if s = falsePos1 j then 3 else 4
      let r₀ : Fin len := ⟨5 * k + p₀, by dsimp only [p₀]; split_ifs <;> omega⟩
      refine Finset.card_eq_one.mpr ⟨r₀, Finset.ext fun r => ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, S, sel]
      rw [hget r]
      constructor
      · rintro ⟨hsel, htrd⟩
        apply Fin.ext
        have hr5 : r.1 % 5 < 5 := Nat.mod_lt _ (by decide)
        interval_cases hp : r.1 % 5
        · simp only [↓reduceIte] at htrd
          simp only [true_and, Nat.zero_ne_one, OfNat.zero_ne_ofNat, false_and, or_false] at hsel
          have hkeq : r.1 / 5 = k := by omega
          rw [hkeq] at hsel
          have hr0 : r₀.1 = 5 * k := by simp [r₀, p₀, hsel]
          omega
        · simp only [Nat.one_ne_zero, ↓reduceIte] at htrd; omega
        · simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
            ↓reduceIte] at htrd; omega
        · simp only [show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
            show (3 : ℕ) ≠ 2 by decide, ↓reduceIte] at htrd
          simp only [show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
            show (3 : ℕ) ≠ 2 by decide, show (3 : ℕ) ≠ 4 by decide,
            false_and, true_and, false_or, or_false] at hsel
          have hkeq : r.1 / 5 = k := by omega
          have hsf : s = falsePos1 j := by
            dsimp only [s, j]; rw [← hkeq]; exact hsel
          have hσk : σ (varAt φ k) = false := by
            rw [hk_eq, hsf]; exact hps.2.2.2.2.2.2.2.1
          have hr0 : r₀.1 = 5 * k + 3 := by simp [r₀, p₀, hσk, hsf]
          omega
        · simp only [show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
            show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte] at htrd
          simp only [show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
            show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide,
            false_and, true_and, false_or] at hsel
          have hkeq : r.1 / 5 = k := by omega
          have hsf : s = falsePos2 j := by
            dsimp only [s, j]; rw [← hkeq]; exact hsel
          have hσk : σ (varAt φ k) = false := by
            rw [hk_eq, hsf]; exact hps.2.2.2.2.2.2.2.2
          have hne1 : s ≠ falsePos1 j := hsf ▸ hps.2.2.2.2.2.1.symm
          have hr0 : r₀.1 = 5 * k + 4 := by simp [r₀, p₀, hσk, hne1]
          omega
      · rintro rfl
        cases hσk : σ (varAt φ k)
        · by_cases hsf1 : s = falsePos1 j
          · have hr0 : r₀.1 = 5 * k + 3 := by simp [r₀, p₀, hσk, hsf1]
            have hdiv : r₀.1 / 5 = k := by omega
            have hmod : r₀.1 % 5 = 3 := by omega
            simp [hdiv, hmod, hsf1, s, j, hc_eq]
          · have hsf2 : s = falsePos2 j := by
              have hnet : s ≠ truePos j := fun h => by
                have := hps.2.2.2.2.2.2.1
                rw [← h, ← hk_eq, hσk] at this
                exact Bool.false_ne_true this
              omega
            have hr0 : r₀.1 = 5 * k + 4 := by simp [r₀, p₀, hσk, hsf1]
            have hdiv : r₀.1 / 5 = k := by omega
            have hmod : r₀.1 % 5 = 4 := by omega
            simp [hdiv, hmod, hsf2, s, j, hc_eq]
        · have hr0 : r₀.1 = 5 * k := by simp [r₀, p₀, hσk]
          have hdiv : r₀.1 / 5 = k := by omega
          have hmod : r₀.1 % 5 = 0 := by omega
          simp [hdiv, hmod, hσk, hc_eq]
    · have hc_eq : c = 2 * k + 1 := by omega
      let p₀ : ℕ := if σ (varAt φ k) then 2 else 1
      let r₀ : Fin len := ⟨5 * k + p₀, by dsimp only [p₀]; split_ifs <;> omega⟩
      refine Finset.card_eq_one.mpr ⟨r₀, Finset.ext fun r => ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, S, sel]
      rw [hget r]
      constructor
      · rintro ⟨hsel, htrd⟩
        apply Fin.ext
        have hr5 : r.1 % 5 < 5 := Nat.mod_lt _ (by decide)
        interval_cases hp : r.1 % 5
        · simp only [↓reduceIte] at htrd; omega
        · simp only [Nat.one_ne_zero, ↓reduceIte] at htrd
          simp only [Nat.one_ne_zero, OfNat.one_ne_ofNat, false_and, true_and, false_or,
            or_false] at hsel
          have hkeq : r.1 / 5 = k := by omega
          rw [hkeq] at hsel
          have hr0 : r₀.1 = 5 * k + 1 := by simp [r₀, p₀, hsel]
          omega
        · simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
            ↓reduceIte] at htrd
          simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
            show (2 : ℕ) ≠ 3 by decide, show (2 : ℕ) ≠ 4 by decide,
            false_and, true_and, false_or, or_false] at hsel
          have hkeq : r.1 / 5 = k := by omega
          have hst : s = truePos j := by
            dsimp only [s, j]; rw [← hkeq]; exact hsel
          have hσk : σ (varAt φ k) = true := by
            rw [hk_eq, hst]; exact hps.2.2.2.2.2.2.1
          have hr0 : r₀.1 = 5 * k + 2 := by simp [r₀, p₀, hσk]
          omega
        · simp only [show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
            show (3 : ℕ) ≠ 2 by decide, ↓reduceIte] at htrd; omega
        · simp only [show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
            show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte] at htrd; omega
      · rintro rfl
        cases hσk : σ (varAt φ k)
        · have hr0 : r₀.1 = 5 * k + 1 := by simp [r₀, p₀, hσk]
          have hdiv : r₀.1 / 5 = k := by omega
          have hmod : r₀.1 % 5 = 1 := by omega
          simp [hdiv, hmod, hσk, hc_eq]
        · have hst : s = truePos j := by
            have hne1 : s ≠ falsePos1 j := fun h => by
              have := hps.2.2.2.2.2.2.2.1
              rw [← h, ← hk_eq, hσk] at this
              exact Bool.false_ne_true.symm this
            have hne2 : s ≠ falsePos2 j := fun h => by
              have := hps.2.2.2.2.2.2.2.2
              rw [← h, ← hk_eq, hσk] at this
              exact Bool.false_ne_true.symm this
            omega
          have hr0 : r₀.1 = 5 * k + 2 := by simp [r₀, p₀, hσk]
          have hdiv : r₀.1 / 5 = k := by omega
          have hmod : r₀.1 % 5 = 2 := by omega
          simp [hdiv, hmod, hst, s, j, hc_eq]

private theorem oneSatisfiable_of_mem_threeDimMatching {φ : CNF ℕ}
    (hs : PositiveOneInExactThreeSATThree.syntaxCheck φ = true)
    (h : cnfToThreeDimMatching φ ∈ ThreeDimMatching) : φ.OneSatisfiable := by
  classical
  obtain ⟨hcl, hpos, -⟩ := (PositiveOneInExactThreeSATThree.syntaxCheck_iff φ).mp hs
  rw [OneSAT.positiveCheck_iff] at hpos
  set m := φ.length with hm
  set L := (cnfOccurrences φ).flatMap (occTriples φ) with hL_def
  have hx : cnfToThreeDimMatching φ = ⟨6 * m, L⟩ := by
    simp [cnfToThreeDimMatching, hs, hm, hL_def]
  rw [hx] at h
  obtain ⟨-, S, hA, hB, hC⟩ := h
  dsimp only at hA hB hC
  have hlen : L.length = 15 * m := length_flatMap_occTriples φ
  have hget : ∀ r : Fin L.length,
      L[r] =
        let k := r.1 / 5
        let p := r.1 % 5
        if p = 0 then (k, k, 2 * k)
        else if p = 1 then (k, nextOcc φ k, 2 * k + 1)
        else if p = 2 then (3 * m + 3 * (k / 3), 3 * m + 3 * (k / 3), 2 * k + 1)
        else if p = 3 then (3 * m + 3 * (k / 3) + 1, 3 * m + 3 * (k / 3) + 1, 2 * k)
        else (3 * m + 3 * (k / 3) + 2, 3 * m + 3 * (k / 3) + 2, 2 * k) := fun r =>
    getElem_flatMap_occTriples φ (by omega)
  let idx0 (k : ℕ) (hk : k < 3 * m) : Fin L.length := ⟨5 * k, by omega⟩
  let idx1 (k : ℕ) (hk : k < 3 * m) : Fin L.length := ⟨5 * k + 1, by omega⟩
  let idx2 (k : ℕ) (hk : k < 3 * m) : Fin L.length := ⟨5 * k + 2, by omega⟩
  have hget0 : ∀ k (hk : k < 3 * m), L[idx0 k hk] = (k, k, 2 * k) := fun k hk => by
    rw [hget]; dsimp only [idx0]
    have h1 : (5 * k) / 5 = k := by omega
    have h2 : (5 * k) % 5 = 0 := by omega
    simp [h1, h2]
  have hget1 : ∀ k (hk : k < 3 * m), L[idx1 k hk] = (k, nextOcc φ k, 2 * k + 1) := fun k hk => by
    rw [hget]; dsimp only [idx1]
    have h1 : (5 * k + 1) / 5 = k := by omega
    have h2 : (5 * k + 1) % 5 = 1 := by omega
    simp [h1, h2]
  have hget2 : ∀ k (hk : k < 3 * m),
      L[idx2 k hk] = (3 * m + 3 * (k / 3), 3 * m + 3 * (k / 3), 2 * k + 1) := fun k hk => by
    rw [hget]; dsimp only [idx2]
    have h1 : (5 * k + 2) / 5 = k := by omega
    have h2 : (5 * k + 2) % 5 = 2 := by omega
    simp [h1, h2]
  have hspoke : ∀ k (hk : k < 3 * m),
      (idx0 k hk ∈ S ∧ idx1 k hk ∉ S) ∨ (idx0 k hk ∉ S ∧ idx1 k hk ∈ S) := by
    intro k hk
    obtain ⟨r, hr⟩ := Finset.card_eq_one.mp (hA k (by omega))
    have hrmem : r ∈ S ∧ (L[r]).1 = k :=
      Finset.mem_filter.mp ((Finset.ext_iff.mp hr r).mpr (Finset.mem_singleton_self r))
    have hruniq : ∀ r' ∈ S, (L[r']).1 = k → r' = r := fun r' hr' h1 =>
      Finset.mem_singleton.mp ((Finset.ext_iff.mp hr r').mp (Finset.mem_filter.mpr ⟨hr', h1⟩))
    have hr5 : r.1 % 5 < 5 := Nat.mod_lt _ (by decide)
    have hfst := hrmem.2
    rw [hget r] at hfst
    interval_cases hp : r.1 % 5
    · simp only [↓reduceIte] at hfst
      have hreq : r = idx0 k hk := Fin.ext (by dsimp only [idx0]; omega)
      subst hreq
      refine Or.inl ⟨hrmem.1, fun h1 => ?_⟩
      have heq := hruniq (idx1 k hk) h1 (by rw [hget1 k hk])
      have := congrArg Fin.val heq
      dsimp only [idx0, idx1] at this
      omega
    · simp only [Nat.one_ne_zero, ↓reduceIte] at hfst
      have hreq : r = idx1 k hk := Fin.ext (by dsimp only [idx1]; omega)
      subst hreq
      refine Or.inr ⟨fun h0 => ?_, hrmem.1⟩
      have heq := hruniq (idx0 k hk) h0 (by rw [hget0 k hk])
      have := congrArg Fin.val heq
      dsimp only [idx0, idx1] at this
      omega
    · simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hfst
      omega
    · simp only [show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
        show (3 : ℕ) ≠ 2 by decide, ↓reduceIte] at hfst
      omega
    · simp only [show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
        show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte] at hfst
      omega
  have hprop : ∀ k (hk : k < 3 * m),
      idx1 k hk ∈ S → idx1 (nextOcc φ k) (nextOcc_lt hk) ∈ S := by
    intro k hk h1
    have hnxt_lt : nextOcc φ k < 3 * m := nextOcc_lt hk
    rcases hspoke (nextOcc φ k) hnxt_lt with ⟨h0', -⟩ | ⟨-, h1'⟩
    · obtain ⟨r, hr⟩ := Finset.card_eq_one.mp (hB (nextOcc φ k) (by omega))
      have heq1 : idx1 k hk = r := Finset.mem_singleton.mp <|
        (Finset.ext_iff.mp hr _).mp (Finset.mem_filter.mpr ⟨h1, by rw [hget1 k hk]⟩)
      have heq0 : idx0 (nextOcc φ k) hnxt_lt = r := Finset.mem_singleton.mp <|
        (Finset.ext_iff.mp hr _).mp (Finset.mem_filter.mpr ⟨h0', by rw [hget0 _ hnxt_lt]⟩)
      have hval := congrArg Fin.val (heq1.trans heq0.symm)
      dsimp only [idx1, idx0] at hval
      omega
    · exact h1'
  have hconsist : ∀ k₁ (hk₁ : k₁ < 3 * m) k₂ (hk₂ : k₂ < 3 * m),
      varAt φ k₁ = varAt φ k₂ → (idx0 k₁ hk₁ ∈ S ↔ idx0 k₂ hk₂ ∈ S) := by
    have hfalse_imp : ∀ k₁ (hk₁ : k₁ < 3 * m) k₂ (hk₂ : k₂ < 3 * m),
        varAt φ k₁ = varAt φ k₂ → idx1 k₁ hk₁ ∈ S → idx1 k₂ hk₂ ∈ S := by
      intro k₁ hk₁ k₂ hk₂ hvar h1
      set os := varOccIndices φ (varAt φ k₁)
      have hm1 : k₁ ∈ os := mem_varOccIndices.mpr ⟨hk₁, rfl⟩
      have hm2 : k₂ ∈ os := mem_varOccIndices.mpr ⟨hk₂, hvar.symm⟩
      obtain ⟨t, ht⟩ := nextInCycle_iterate_reaches (nodup_varOccIndices φ (varAt φ k₁)) hm1 hm2
      have hiter : ∀ n : ℕ, ∃ hn : (nextInCycle os)^[n] k₁ < 3 * m,
          varAt φ ((nextInCycle os)^[n] k₁) = varAt φ k₁ ∧
          idx1 ((nextInCycle os)^[n] k₁) hn ∈ S := by
        intro n
        induction n with
        | zero => exact ⟨hk₁, rfl, h1⟩
        | succ n ih =>
          obtain ⟨hn, hvn, h1n⟩ := ih
          rw [Function.iterate_succ_apply']
          have hstep : nextInCycle os ((nextInCycle os)^[n] k₁) =
              nextOcc φ ((nextInCycle os)^[n] k₁) := by
            unfold nextOcc; rw [hvn]
          rw [hstep]
          exact ⟨nextOcc_lt hn, (varAt_nextOcc hn).trans hvn, hprop _ hn h1n⟩
      obtain ⟨hn, -, h1n⟩ := hiter t
      have hfin : idx1 k₂ hk₂ = idx1 ((nextInCycle os)^[t] k₁) hn :=
        Fin.ext (by dsimp only [idx1]; rw [ht])
      rw [hfin]
      exact h1n
    intro k₁ hk₁ k₂ hk₂ hvar
    constructor
    · intro h01
      rcases hspoke k₂ hk₂ with ⟨h02, -⟩ | ⟨-, h12⟩
      · exact h02
      · have h11 := hfalse_imp k₂ hk₂ k₁ hk₁ hvar.symm h12
        rcases hspoke k₁ hk₁ with ⟨-, hn1⟩ | ⟨hn0, -⟩
        · exact absurd h11 hn1
        · exact absurd h01 hn0
    · intro h02
      rcases hspoke k₁ hk₁ with ⟨h01, -⟩ | ⟨-, h11⟩
      · exact h01
      · have h12 := hfalse_imp k₁ hk₁ k₂ hk₂ hvar h11
        rcases hspoke k₂ hk₂ with ⟨-, hn1⟩ | ⟨hn0, -⟩
        · exact absurd h12 hn1
        · exact absurd h02 hn0
  have hodd : ∀ k (hk : k < 3 * m), idx2 k hk ∈ S ↔ idx0 k hk ∈ S := by
    intro k hk
    obtain ⟨r, hr⟩ := Finset.card_eq_one.mp (hC (2 * k + 1) (by omega))
    have hrmem : r ∈ S ∧ (L[r]).2.2 = 2 * k + 1 :=
      Finset.mem_filter.mp ((Finset.ext_iff.mp hr r).mpr (Finset.mem_singleton_self r))
    have hruniq : ∀ r' ∈ S, (L[r']).2.2 = 2 * k + 1 → r' = r := fun r' hr' h3 =>
      Finset.mem_singleton.mp ((Finset.ext_iff.mp hr r').mp (Finset.mem_filter.mpr ⟨hr', h3⟩))
    have hr5 : r.1 % 5 < 5 := Nat.mod_lt _ (by decide)
    have htrd := hrmem.2
    rw [hget r] at htrd
    have hr_cases : r = idx1 k hk ∨ r = idx2 k hk := by
      interval_cases hp : r.1 % 5
      · simp only [↓reduceIte] at htrd; omega
      · simp only [Nat.one_ne_zero, ↓reduceIte] at htrd
        exact Or.inl (Fin.ext (by dsimp only [idx1]; omega))
      · simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at htrd
        exact Or.inr (Fin.ext (by dsimp only [idx2]; omega))
      · simp only [show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
          show (3 : ℕ) ≠ 2 by decide, ↓reduceIte] at htrd; omega
      · simp only [show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
          show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte] at htrd; omega
    constructor
    · intro h2
      have hreq := hruniq (idx2 k hk) h2 (by rw [hget2 k hk])
      rcases hspoke k hk with ⟨h0, -⟩ | ⟨-, h1⟩
      · exact h0
      · have hreq1 := hruniq (idx1 k hk) h1 (by rw [hget1 k hk])
        have hval := congrArg Fin.val (hreq.trans hreq1.symm)
        dsimp only [idx2, idx1] at hval
        omega
    · intro h0
      rcases hspoke k hk with ⟨-, hn1⟩ | ⟨hn0, -⟩
      · rcases hr_cases with rfl | rfl
        · exact absurd hrmem.1 hn1
        · exact hrmem.1
      · exact absurd h0 hn0
  let σ : ℕ → Bool := fun v => decide (∃ k, ∃ hk : k < 3 * m, varAt φ k = v ∧ idx0 k hk ∈ S)
  have hσ_varAt : ∀ k (hk : k < 3 * m), σ (varAt φ k) = true ↔ idx0 k hk ∈ S := fun k hk => by
    simp only [σ, decide_eq_true_eq]
    constructor
    · rintro ⟨k', hk', hv, h0'⟩
      exact (hconsist k hk k' hk' hv.symm).mpr h0'
    · intro h0
      exact ⟨k, hk, rfl, h0⟩
  refine ⟨σ, ?_⟩
  simp only [CNF.evalOne, List.all_eq_true, Clause.evalOne, beq_iff_eq]
  intro c hc
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
  have hl3 : φ[j].length = 3 := (hcl _ hc).1
  have hcount_eq : φ[j].countP (Literal.eval σ) =
      (if σ (varAt φ (3 * j)) then 1 else 0) +
      (if σ (varAt φ (3 * j + 1)) then 1 else 0) +
      (if σ (varAt φ (3 * j + 2)) then 1 else 0) := by
    have hlist : φ[j].map (Literal.eval σ) =
        [σ (varAt φ (3 * j)), σ (varAt φ (3 * j + 1)), σ (varAt φ (3 * j + 2))] := by
      apply List.ext_getElem
      · simp [hl3]
      · intro s hs1 hs2
        have hs3 : s < 3 := by simpa using hs2
        simp only [List.getElem_map]
        have hlit_pos : (φ[j][s]'(by omega)).2 = true :=
          hpos _ hc _ (List.getElem_mem (by omega))
        have hv : (φ[j][s]'(by omega)).1 = varAt φ (3 * j + s) := by
          simp only [varAt]
          have hdiv : (3 * j + s) / 3 = j := by omega
          have hmod : (3 * j + s) % 3 = s := by omega
          rw [hdiv, hmod, List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (by omega)]
        have hev : Literal.eval σ (φ[j][s]'(by omega)) = σ (varAt φ (3 * j + s)) := by
          simp [Literal.eval, hlit_pos, hv]
        rw [hev]
        interval_cases s <;> rfl
    have hcp : φ[j].countP (Literal.eval σ) = (φ[j].map (Literal.eval σ)).countP id := by
      rw [List.countP_map]; rfl
    rw [hcp, hlist]
    simp only [List.countP_cons, List.countP_nil, id]
    split_ifs <;> omega
  rw [hcount_eq]
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp (hA (3 * m + 3 * j) (by omega))
  have hrmem : r ∈ S ∧ (L[r]).1 = 3 * m + 3 * j :=
    Finset.mem_filter.mp ((Finset.ext_iff.mp hr r).mpr (Finset.mem_singleton_self r))
  have hruniq : ∀ r' ∈ S, (L[r']).1 = 3 * m + 3 * j → r' = r := fun r' hr' h1 =>
    Finset.mem_singleton.mp ((Finset.ext_iff.mp hr r').mp (Finset.mem_filter.mpr ⟨hr', h1⟩))
  have hr5 : r.1 % 5 < 5 := Nat.mod_lt _ (by decide)
  have hfst := hrmem.2
  rw [hget r] at hfst
  have hks : ∃ s₀, ∃ hs₀ : s₀ < 3, r = idx2 (3 * j + s₀) (by omega) := by
    have hrlt : r.1 < 15 * m := by have := r.2; omega
    have hk3 : r.1 / 5 < 3 * m := by omega
    interval_cases hp : r.1 % 5
    · simp only [↓reduceIte] at hfst; omega
    · simp only [Nat.one_ne_zero, ↓reduceIte] at hfst; omega
    · simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hfst
      have hj_eq : r.1 / 5 / 3 = j := by omega
      refine ⟨(r.1 / 5) % 3, Nat.mod_lt _ (by decide), Fin.ext (by dsimp only [idx2]; omega)⟩
    · simp only [show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
        show (3 : ℕ) ≠ 2 by decide, ↓reduceIte] at hfst; omega
    · simp only [show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
        show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte] at hfst; omega
  obtain ⟨s₀, hs₀, hr_eq⟩ := hks
  have hiff : ∀ s (hs3 : s < 3), σ (varAt φ (3 * j + s)) = true ↔ s = s₀ := fun s hs3 => by
    rw [hσ_varAt (3 * j + s) (by omega), ← hodd (3 * j + s) (by omega)]
    constructor
    · intro h2s
      have heq := hruniq (idx2 (3 * j + s) (by omega)) h2s (by
        rw [hget2 (3 * j + s) (by omega)]; simp [show (3 * j + s) / 3 = j by omega])
      rw [hr_eq] at heq
      have hval := congrArg Fin.val heq
      dsimp only [idx2] at hval
      omega
    · rintro rfl
      have hidx_eq : idx2 (3 * j + s) (by omega) = r := hr_eq.symm
      rw [hidx_eq]
      exact hrmem.1
  have hb0 : σ (varAt φ (3 * j)) = true ↔ 0 = s₀ := hiff 0 (by decide)
  have hb1 : σ (varAt φ (3 * j + 1)) = true ↔ 1 = s₀ := hiff 1 (by decide)
  have hb2 : σ (varAt φ (3 * j + 2)) = true ↔ 2 = s₀ := hiff 2 (by decide)
  interval_cases s₀ <;> simp [hb0, hb1, hb2]

/-- **Correctness of the reduction `PositiveOneInExactThreeSATThree → ThreeDimMatching`**. -/
theorem cnfToThreeDimMatching_mem_iff (φ : CNF ℕ) :
    cnfToThreeDimMatching φ ∈ ThreeDimMatching ↔ φ ∈ PositiveOneInExactThreeSATThree := by
  rw [PositiveOneInExactThreeSATThree.mem_iff_syntaxCheck]
  by_cases hs : PositiveOneInExactThreeSATThree.syntaxCheck φ = true
  · exact ⟨fun h => ⟨hs, oneSatisfiable_of_mem_threeDimMatching hs h⟩,
      fun h => mem_threeDimMatching_of_oneSatisfiable hs h.2⟩
  · simpa [cnfToThreeDimMatching, hs] using threeDimMatchingNoInstance_notMem

/-- `PositiveOneInExactThreeSATThree` reduces in polynomial time to `ThreeDimMatching`. -/
theorem polyTimeReducible_posOneInExactThreeSATThree_threeDimMatching :
    PolyTimeReducible encCNF encThreeDimMatching
      PositiveOneInExactThreeSATThree ThreeDimMatching :=
  ⟨cnfToThreeDimMatching, computableInPolyTime_cnfToThreeDimMatching,
    fun φ => (cnfToThreeDimMatching_mem_iff φ).symm⟩

/-- **3-Dimensional Matching is `NP`-hard** unconditionally under standard Lean axioms. -/
theorem threeDimMatching_npHard : NPHard encThreeDimMatching ThreeDimMatching :=
  PositiveOneInExactThreeSATThree_npHard.trans
    polyTimeReducible_posOneInExactThreeSATThree_threeDimMatching

end Reduction

end Papers.arxiv_2603_06405
