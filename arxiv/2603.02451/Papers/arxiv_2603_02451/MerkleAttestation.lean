module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheng Sun, Sarah Evans, "Composable
   Attestation: A Generalized Framework for Continuous and Incremental Trust in AI-Driven
   Distributed Systems", arXiv:2603.02451, https://arxiv.org/abs/2603.02451. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_02451.Foundations
public import CslibFrontier.Crypto.Computational.MerkleTree.Binding
public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.Sort
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Log

/-!
# Merkle Tree-Based Composable Attestation (Algorithm 1 & Section IV)

Formalizes Section III.A (Algorithm 1, `main.tex:164-203`) and the
Merkle-tree property, complexity, and collision-resistance analysis of Section IV
(`main.tex:291-297`) of Sheng Sun and Sarah Evans, *Composable Attestation: A Generalized
Framework for Continuous and Incremental Trust in AI-Driven Distributed Systems*
(`arXiv:2603.02451`).

## Main definitions

* `Papers.arxiv_2603_02451.merkleAlgStep`, `merkleAlgReduce`, `merkleAlgRoot`,
  `sortedMerkleAlgRoot`: direct formalization of Algorithm 1 (bottom-up pairing with odd-node
  duplication, optional lexicographic leaf-hash sorting).
* `Papers.arxiv_2603_02451.merkleAlgScheme`, `sortedMerkleAlgScheme`: sequence-level
  `AttestationScheme` instances for unsorted and sorted Algorithm 1.
* `Papers.arxiv_2603_02451.cslibSortedMerkleRoot`, `cslibSortedMerkleScheme`: sorted Merkle
  tree attestation built directly on upstream `Cslib.Crypto.merkleRoot`, `Cslib.Crypto.merklePath`,
  and `Cslib.Crypto.merkleVerify`.

## Main results

* `Papers.arxiv_2603_02451.sortedMerkleAlgScheme_isOrderIndependent`: lexicographic sorting of
  leaf hashes guarantees order independence for all permutations and all hash functions.
* `Papers.arxiv_2603_02451.merkleAlgRoot_append_pow_two`: unsorted Algorithm 1 composes equal
  power-of-two component lists via direct root hashing `hPair root₁ root₂`.
* `Papers.arxiv_2603_02451.merkleAlgRoot_comm_two`: commutativity of `hPair` ensures order
  independence for two components.
* `Papers.arxiv_2603_02451.merkleAlgRoot_comm_not_orderIndependent_three`,
  `merkleAlgRoot_comm_not_orderIndependent_four`: formalization-note counterexamples proving that
  commutativity `hPair a b = hPair b a` alone does *not* ensure order independence for `n ≥ 3`
  (even for power-of-two `n = 4`).
* `Papers.arxiv_2603_02451.merkleAlgRoot_odd_dup_collision`: odd-node duplication in Algorithm 1
  forces identical roots on `[c₁, c₂, c₃]` and `[c₁, c₂, c₃, c₃]` for every hash function.
* `Papers.arxiv_2603_02451.sortedMerkleAlgRoot_not_directMerge_composable`: sorted Merkle trees
  do not compose under direct root hashing `hPair root₁ root₂`.
* `Papers.arxiv_2603_02451.merkleAlgRoot_eq_cslib_merkleRoot_of_pow_two`: exact coincidence
  between Algorithm 1 and `Cslib.Crypto.merkleRoot` on all power-of-two bit-string lists.
* `Papers.arxiv_2603_02451.cslibSortedMerkle_path_length`,
  `cslibSortedMerkle_inclusion_verify`,
  `cslibMerkle_collision_of_double_opening`,
  `cslibMerkle_positionBinding_of_collisionResistant`,
  `cslibMerkle_positionBinding_of_hashFamily`: logarithmic `⌈log₂ n⌉` inclusion proof size,
  honest inclusion verification, deterministic collision extraction, and position-binding security
  from collision resistance via `CslibFrontier.Crypto.Computational.MerkleTree.Binding`.
-/

public section

namespace Papers.arxiv_2603_02451

open Cslib.Crypto Turing.MultiTapeTM

universe u v

/-! ### Section III.A: Algorithm 1 (`alg:merkle_tree`, `main.tex:167-199`) -/

section Algorithm1

variable {C : Type u} {D : Type v}

/-- One level reduction of Algorithm 1 (`main.tex:183-194`): pair adjacent nodes `(node_L, node_R)`
and hash them with `hPair`, duplicating the trailing node when the level length is odd. -/
@[expose]
def merkleAlgStep (hPair : D → D → D) : List D → List D
  | [] => []
  | [x] => [hPair x x]
  | x :: y :: rest => hPair x y :: merkleAlgStep hPair rest

/-- Each level reduction of Algorithm 1 shrinks a level of length `m` to `(m + 1) / 2` parents. -/
@[simp]
theorem length_merkleAlgStep (hPair : D → D → D) (level : List D) :
    (merkleAlgStep hPair level).length = (level.length + 1) / 2 := by
  match level with
  | [] => simp [merkleAlgStep]
  | [_] => simp [merkleAlgStep]
  | _ :: _ :: rest =>
    simp only [merkleAlgStep, List.length_cons, length_merkleAlgStep hPair rest]
    omega

/-- The `while |N| > 1` reduction loop of Algorithm 1 (`main.tex:182-197`), returning `none` on
the empty component list (where `N[0]` in line 196 is undefined) and `some root` on every
non-empty list. -/
@[expose]
def merkleAlgReduce (hPair : D → D → D) (level : List D) : Option D :=
  match level with
  | [] => none
  | [r] => some r
  | x :: y :: rest => merkleAlgReduce hPair (merkleAlgStep hPair (x :: y :: rest))
termination_by level.length
decreasing_by
  simp only [length_merkleAlgStep, List.length_cons]
  omega

/-- Algorithm 1 on an empty level returns `none`. -/
@[simp]
theorem merkleAlgReduce_nil (hPair : D → D → D) : merkleAlgReduce hPair [] = none := by
  rw [merkleAlgReduce]

/-- Algorithm 1 on a singleton level `[r]` returns `some r`. -/
@[simp]
theorem merkleAlgReduce_singleton (hPair : D → D → D) (r : D) :
    merkleAlgReduce hPair [r] = some r := by
  rw [merkleAlgReduce]

/-- Algorithm 1 on a level of length at least 2 reduces one level via `merkleAlgStep`. -/
theorem merkleAlgReduce_cons_cons (hPair : D → D → D) (x y : D) (rest : List D) :
    merkleAlgReduce hPair (x :: y :: rest) =
      merkleAlgReduce hPair (merkleAlgStep hPair (x :: y :: rest)) := by
  rw [merkleAlgReduce]

/-- Unsorted Merkle tree root generation of Algorithm 1 (`main.tex:167-199`, sorting disabled). -/
@[expose]
def merkleAlgRoot (hLeaf : C → D) (hPair : D → D → D) (cs : List C) : Option D :=
  merkleAlgReduce hPair (cs.map hLeaf)

/-- Sorted Merkle tree root generation of Algorithm 1 (`main.tex:178-180, 201`), sorting leaf
hashes in ascending order before bottom-up reduction. -/
@[expose]
def sortedMerkleAlgRoot [LinearOrder D] (hLeaf : C → D) (hPair : D → D → D)
    (cs : List C) : Option D :=
  merkleAlgReduce hPair ((cs.map hLeaf).insertionSort (· ≤ ·))

/-- Sequence-level `AttestationScheme` for unsorted Algorithm 1 (`main.tex:167-201`). -/
@[expose, simps]
def merkleAlgScheme [DecidableEq D] (hLeaf : C → D) (hPair : D → D → D) :
    AttestationScheme C (Option D) where
  attest cs := merkleAlgRoot hLeaf hPair cs
  verify pi cs := decide (pi = merkleAlgRoot hLeaf hPair cs)

/-- Sequence-level `AttestationScheme` for sorted Algorithm 1 (`main.tex:178-180, 201`). -/
@[expose, simps]
def sortedMerkleAlgScheme [LinearOrder D] (hLeaf : C → D) (hPair : D → D → D) :
    AttestationScheme C (Option D) where
  attest cs := sortedMerkleAlgRoot hLeaf hPair cs
  verify pi cs := decide (pi = sortedMerkleAlgRoot hLeaf hPair cs)

/-- Unsorted Algorithm 1 is complete (`V(A(S), S) = 1`). -/
theorem merkleAlgScheme_isComplete [DecidableEq D] (hLeaf : C → D) (hPair : D → D → D) :
    (merkleAlgScheme hLeaf hPair).IsComplete := by
  rw [AttestationScheme.isComplete_iff]
  intro cs
  simp

/-- Sorted Algorithm 1 is complete (`V(A(S), S) = 1`). -/
theorem sortedMerkleAlgScheme_isComplete [LinearOrder D] (hLeaf : C → D) (hPair : D → D → D) :
    (sortedMerkleAlgScheme hLeaf hPair).IsComplete := by
  rw [AttestationScheme.isComplete_iff]
  intro cs
  simp

/-- Unsorted Algorithm 1 is deterministic (`main.tex:85-89`, eq. (6)). -/
theorem merkleAlgScheme_isDeterministic [DecidableEq D] (hLeaf : C → D) (hPair : D → D → D) :
    (merkleAlgScheme hLeaf hPair).IsDeterministic :=
  (merkleAlgScheme hLeaf hPair).isDeterministic

/-- Sorted Algorithm 1 is deterministic (`main.tex:85-89`, eq. (6)). -/
theorem sortedMerkleAlgScheme_isDeterministic [LinearOrder D] (hLeaf : C → D) (hPair : D → D → D) :
    (sortedMerkleAlgScheme hLeaf hPair).IsDeterministic :=
  (sortedMerkleAlgScheme hLeaf hPair).isDeterministic

/-- Sorted Algorithm 1 satisfies order independence (`main.tex:73-77, 178-180, 201`, eq. (4)):
any permutation of the input components yields the exact same Merkle root. -/
theorem sortedMerkleAlgScheme_isOrderIndependent [LinearOrder D]
    (hLeaf : C → D) (hPair : D → D → D) :
    (sortedMerkleAlgScheme hLeaf hPair).IsOrderIndependent := by
  rw [AttestationScheme.isOrderIndependent_iff]
  intro l₁ l₂ hperm
  simp only [sortedMerkleAlgScheme_attest, sortedMerkleAlgRoot]
  have hmap : (l₁.map hLeaf).Perm (l₂.map hLeaf) := hperm.map hLeaf
  have hsortPerm :
      ((l₁.map hLeaf).insertionSort (· ≤ ·)).Perm ((l₂.map hLeaf).insertionSort (· ≤ ·)) :=
    (List.perm_insertionSort (· ≤ ·) (l₁.map hLeaf)).trans
      (hmap.trans (List.perm_insertionSort (· ≤ ·) (l₂.map hLeaf)).symm)
  have heq :
      (l₁.map hLeaf).insertionSort (· ≤ ·) = (l₂.map hLeaf).insertionSort (· ≤ ·) :=
    hsortPerm.eq_of_pairwise'
      (List.pairwise_insertionSort (· ≤ ·) (l₁.map hLeaf))
      (List.pairwise_insertionSort (· ≤ ·) (l₂.map hLeaf))
  rw [heq]

/-- For an even-length left half, `merkleAlgStep` distributes over list concatenation. -/
theorem merkleAlgStep_append_even (hPair : D → D → D) {l₁ l₂ : List D}
    (heven : Even l₁.length) :
    merkleAlgStep hPair (l₁ ++ l₂) = merkleAlgStep hPair l₁ ++ merkleAlgStep hPair l₂ := by
  match l₁ with
  | [] => rfl
  | [x] =>
    rcases heven with ⟨k, hk⟩
    simp only [List.length_singleton] at hk
    omega
  | x :: y :: rest =>
    have hrest : Even rest.length := by
      rcases heven with ⟨k, hk⟩
      refine ⟨k - 1, ?_⟩
      simp only [List.length_cons] at hk
      omega
    simp only [List.cons_append, merkleAlgStep]
    rw [merkleAlgStep_append_even hPair hrest]

/-- Merging two equal power-of-two levels in Algorithm 1 hashes their respective Merkle roots
together (`main.tex:69, 291`). -/
theorem merkleAlgReduce_append_pow_two (hPair : D → D → D) :
    ∀ (k : ℕ) {l₁ l₂ : List D}, l₁.length = 2 ^ k → l₂.length = 2 ^ k →
      merkleAlgReduce hPair (l₁ ++ l₂) =
        Option.map₂ hPair (merkleAlgReduce hPair l₁) (merkleAlgReduce hPair l₂)
  | 0, l₁, l₂, h₁, h₂ => by
    match l₁, l₂ with
    | [a], [b] =>
      simp only [List.singleton_append, merkleAlgReduce_singleton]
      rw [merkleAlgReduce_cons_cons]
      simp [merkleAlgStep]
    | [], _ => simp at h₁
    | _ :: _ :: _, _ => simp at h₁
    | [_], [] => simp at h₂
    | [_], _ :: _ :: _ => simp at h₂
  | k + 1, l₁, l₂, h₁, h₂ => by
    have heven₁ : Even l₁.length := ⟨2 ^ k, by rw [h₁, pow_succ]; omega⟩
    have hlen₁ : (merkleAlgStep hPair l₁).length = 2 ^ k := by
      rw [length_merkleAlgStep, h₁, pow_succ]
      omega
    have hlen₂ : (merkleAlgStep hPair l₂).length = 2 ^ k := by
      rw [length_merkleAlgStep, h₂, pow_succ]
      omega
    have hge₁ : 2 ≤ l₁.length := by
      rw [h₁, pow_succ]
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
    have hge₂ : 2 ≤ l₂.length := by
      rw [h₂, pow_succ]
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
    match l₁, l₂ with
    | x₁ :: y₁ :: r₁, x₂ :: y₂ :: r₂ =>
      have hstep :
          merkleAlgStep hPair ((x₁ :: y₁ :: r₁) ++ (x₂ :: y₂ :: r₂)) =
            merkleAlgStep hPair (x₁ :: y₁ :: r₁) ++ merkleAlgStep hPair (x₂ :: y₂ :: r₂) :=
        merkleAlgStep_append_even hPair heven₁
      rw [List.cons_append, List.cons_append, merkleAlgReduce_cons_cons,
        ← List.cons_append, ← List.cons_append, hstep,
        merkleAlgReduce_cons_cons hPair x₁ y₁ r₁,
        merkleAlgReduce_cons_cons hPair x₂ y₂ r₂]
      exact merkleAlgReduce_append_pow_two hPair k hlen₁ hlen₂
    | [], _ => simp at hge₁
    | [_], _ => simp at hge₁
    | _ :: _ :: _, [] => simp at hge₂
    | _ :: _ :: _, [_] => simp at hge₂

/-- Power-of-two subtree composability of unsorted Algorithm 1 (`main.tex:69, 291`): combining two
component lists of equal power-of-two size hashes their roots via `hPair`. -/
theorem merkleAlgRoot_append_pow_two (hLeaf : C → D) (hPair : D → D → D) {k : ℕ}
    {cs₁ cs₂ : List C} (h₁ : cs₁.length = 2 ^ k) (h₂ : cs₂.length = 2 ^ k) :
    merkleAlgRoot hLeaf hPair (cs₁ ++ cs₂) =
      Option.map₂ hPair (merkleAlgRoot hLeaf hPair cs₁) (merkleAlgRoot hLeaf hPair cs₂) := by
  simp only [merkleAlgRoot, List.map_append]
  exact merkleAlgReduce_append_pow_two hPair k (by simp [h₁]) (by simp [h₂])

/-- For `n = 2`, a commutative pair hash `hPair a b = hPair b a` makes unsorted Algorithm 1 order
independent (`main.tex:201`). -/
theorem merkleAlgRoot_comm_two (hLeaf : C → D) (hPair : D → D → D)
    (hcomm : ∀ a b, hPair a b = hPair b a) (c₁ c₂ : C) :
    merkleAlgRoot hLeaf hPair [c₁, c₂] = merkleAlgRoot hLeaf hPair [c₂, c₁] := by
  simp only [merkleAlgRoot, List.map_cons, List.map_nil]
  rw [merkleAlgReduce_cons_cons, merkleAlgReduce_cons_cons]
  simp only [merkleAlgStep, merkleAlgReduce_singleton, hcomm]

/-! ### Formalization Notes: Counterexamples for Algorithm 1 -/

/-- Structural odd-node duplication collision in Algorithm 1 (`main.tex:186-190`): for *every* hash
pair `(hLeaf, hPair)` and any components `c₁, c₂, c₃`, the lists `[c₁, c₂, c₃]` and
`[c₁, c₂, c₃, c₃]` produce the exact same Merkle root. -/
theorem merkleAlgRoot_odd_dup_collision (hLeaf : C → D) (hPair : D → D → D) (c₁ c₂ c₃ : C) :
    merkleAlgRoot hLeaf hPair [c₁, c₂, c₃] = merkleAlgRoot hLeaf hPair [c₁, c₂, c₃, c₃] := by
  simp only [merkleAlgRoot, List.map_cons, List.map_nil]
  rw [merkleAlgReduce_cons_cons, merkleAlgReduce_cons_cons]
  simp [merkleAlgStep]

/-- Explicit commutative pair hash `commHash a b = (a + b)^2 + a * b + 1` witnessing that
commutativity alone fails to yield order independence for `n ≥ 3`. -/
private def commHash (a b : ℕ) : ℕ :=
  (a + b) * (a + b) + a * b + 1

private theorem commHash_comm (a b : ℕ) : commHash a b = commHash b a := by
  simp only [commHash]
  ring

/-- Counterexample (`## Formalization Notes`, `main.tex:201`): there exists a commutative pair hash
`H(a, b) = H(b, a)` for which unsorted Algorithm 1 fails order independence already at `n = 3`. -/
theorem merkleAlgRoot_comm_not_orderIndependent_three :
    ∃ hPair : ℕ → ℕ → ℕ,
      (∀ a b, hPair a b = hPair b a) ∧
      merkleAlgRoot id hPair [0, 1, 2] ≠ merkleAlgRoot id hPair [0, 2, 1] ∧
      ¬ (merkleAlgScheme id hPair).IsOrderIndependent := by
  have hne : merkleAlgRoot id commHash [0, 1, 2] ≠ merkleAlgRoot id commHash [0, 2, 1] := by
    simp only [merkleAlgRoot, List.map_id, merkleAlgReduce_cons_cons, merkleAlgStep,
      merkleAlgReduce_singleton, commHash]
    decide
  refine ⟨commHash, commHash_comm, hne, ?_⟩
  rw [AttestationScheme.isOrderIndependent_iff]
  intro hord
  have hperm : ([0, 1, 2] : List ℕ).Perm [0, 2, 1] := List.Perm.cons 0 (List.Perm.swap 2 1 [])
  exact hne (hord [0, 1, 2] [0, 2, 1] hperm)

/-- Counterexample (`## Formalization Notes`, `main.tex:201`): even for power-of-two `n = 4` (no
odd-node duplication), commutativity `H(a, b) = H(b, a)` does not imply order independence of
unsorted Algorithm 1. -/
theorem merkleAlgRoot_comm_not_orderIndependent_four :
    ∃ hPair : ℕ → ℕ → ℕ,
      (∀ a b, hPair a b = hPair b a) ∧
      merkleAlgRoot id hPair [0, 1, 2, 3] ≠ merkleAlgRoot id hPair [0, 2, 1, 3] := by
  refine ⟨commHash, commHash_comm, ?_⟩
  simp only [merkleAlgRoot, List.map_id, merkleAlgReduce_cons_cons, merkleAlgStep,
    merkleAlgReduce_singleton, commHash]
  decide

/-- Counterexample (`## Formalization Notes`, `main.tex:69, 178-180, 291`): sorted Merkle trees
do not compose by direct root hashing `hPair root₁ root₂`, even for equal power-of-two subsets
`[0, 2]` and `[1, 3]`. -/
theorem sortedMerkleAlgRoot_not_directMerge_composable :
    ∃ hPair : ℕ → ℕ → ℕ,
      sortedMerkleAlgRoot id hPair ([0, 2] ++ [1, 3]) ≠
        Option.map₂ hPair (sortedMerkleAlgRoot id hPair [0, 2])
          (sortedMerkleAlgRoot id hPair [1, 3]) := by
  refine ⟨commHash, ?_⟩
  have hs1 : ([0, 2, 1, 3] : List ℕ).insertionSort (· ≤ ·) = [0, 1, 2, 3] := by
    simp [List.insertionSort_cons, List.insertionSort_nil, List.orderedInsert_cons,
      List.orderedInsert_nil]
  have hs2 : ([0, 2] : List ℕ).insertionSort (· ≤ ·) = [0, 2] := by
    simp [List.insertionSort_cons, List.insertionSort_nil, List.orderedInsert_cons,
      List.orderedInsert_nil]
  have hs3 : ([1, 3] : List ℕ).insertionSort (· ≤ ·) = [1, 3] := by
    simp [List.insertionSort_cons, List.insertionSort_nil, List.orderedInsert_cons,
      List.orderedInsert_nil]
  simp only [sortedMerkleAlgRoot, List.cons_append, List.nil_append, List.map_id, hs1, hs2, hs3,
    merkleAlgReduce_cons_cons, merkleAlgStep, merkleAlgReduce_singleton, Option.map₂, commHash]
  decide

end Algorithm1

/-! ### Bridge to `CslibFrontier.Crypto.Computational.MerkleTree` and Section IV Security -/

section CslibMerkleBridge

private theorem merkleAlgStep_getElem_even (H : List Bool → List Bool → List Bool) (k : List Bool) :
    ∀ (level : List (List Bool)), Even level.length →
      ∀ (i : ℕ), i < level.length / 2 →
        ∀ (hi₁ : i < (merkleAlgStep (fun a b ↦ H k (encPair encBits encBits (a, b))) level).length),
      (merkleAlgStep (fun a b ↦ H k (encPair encBits encBits (a, b))) level)[i]'hi₁ =
        H k (encPair encBits encBits (level.getD (2 * i) [], level.getD (2 * i + 1) []))
  | [], _, _, hi, _ => by simp at hi
  | [_], _, _, hi, _ => by simp at hi
  | x :: y :: tail, heven, 0, _, _ => by
    simp [merkleAlgStep]
  | x :: y :: tail, heven, i + 1, hi, hi₁ => by
    have htail : Even tail.length := by
      rcases heven with ⟨m, hm⟩
      refine ⟨m - 1, ?_⟩
      simp only [List.length_cons] at hm
      omega
    have hi' : i < tail.length / 2 := by
      simp only [List.length_cons] at hi
      omega
    have hi₁' :
        i < (merkleAlgStep (fun a b ↦ H k (encPair encBits encBits (a, b))) tail).length := by
      rw [length_merkleAlgStep]
      omega
    simp only [merkleAlgStep, List.getElem_cons_succ]
    have hrec := merkleAlgStep_getElem_even H k tail htail i hi' hi₁'
    simpa [Nat.mul_succ, Nat.add_assoc] using hrec

/-- On an even-length level of bit strings, `merkleAlgStep` with `encPair encBits encBits`
agrees identically with `Cslib.Crypto.merkleParents`. -/
theorem merkleAlgStep_eq_cslib_merkleParents (H : List Bool → List Bool → List Bool)
    (k : List Bool) (level : List (List Bool)) (heven : Even level.length) :
    merkleAlgStep (fun a b ↦ H k (encPair encBits encBits (a, b))) level =
      Cslib.Crypto.merkleParents H k level := by
  apply List.ext_getElem
  · rw [length_merkleAlgStep, Cslib.Crypto.length_merkleParents]
    rcases heven with ⟨m, hm⟩
    omega
  · intro i hi₁ hi₂
    have hi : i < level.length / 2 := by simpa [Cslib.Crypto.length_merkleParents] using hi₂
    have hget : (Cslib.Crypto.merkleParents H k level)[i]'hi₂ =
        (Cslib.Crypto.merkleParents H k level).getD i [] :=
      (List.getD_eq_getElem _ _ hi₂).symm
    rw [hget, Cslib.Crypto.getD_merkleParents hi]
    exact merkleAlgStep_getElem_even H k level heven i hi hi₁

/-- Iterating `merkleAlgStep` `j` times from `leaves.map (H k)` coincides with
`Cslib.Crypto.merkleLevel H k leaves j` whenever `leaves.length = 2 ^ d` and `j ≤ d`. -/
private theorem merkleAlgStep_iterate_eq_cslib_merkleLevel
    (H : List Bool → List Bool → List Bool) (k : List Bool)
    {d : ℕ} {leaves : List (List Bool)} (hlen : leaves.length = 2 ^ d) :
    ∀ j ≤ d,
      (merkleAlgStep (fun a b ↦ H k (encPair encBits encBits (a, b))))^[j] (leaves.map (H k)) =
        Cslib.Crypto.merkleLevel H k leaves j := by
  intro j hj
  induction j with
  | zero =>
    have hclog : Nat.clog 2 leaves.length = d := by
      rw [hlen, Nat.clog_pow 2 d (by decide)]
    simp only [Function.iterate_zero, id_eq, Cslib.Crypto.merkleLevel,
      Cslib.Crypto.merkleLeafLevel, hclog]
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi₁ hi₂
      simp only [List.getElem_map, List.getElem_range]
      have hi : i < leaves.length := by simpa using hi₁
      rw [List.getD_eq_getElem _ _ hi]
  | succ j ih =>
    have hj_le : j ≤ d := Nat.le_of_succ_le hj
    rw [Function.iterate_succ_apply', ih hj_le, Cslib.Crypto.merkleLevel_succ]
    apply merkleAlgStep_eq_cslib_merkleParents
    rw [Cslib.Crypto.length_merkleLevel, hlen, Nat.clog_pow 2 d (by decide)]
    have hdiv : 2 ^ d / 2 ^ j = 2 ^ (d - j) := by
      rw [← Nat.pow_div hj_le (by decide)]
    rw [hdiv]
    have hpos : 1 ≤ d - j := by omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hpos
    rw [hm, pow_succ]
    exact ⟨2 ^ m, by omega⟩

/-- Reduction of `merkleAlgReduce` after `j` steps on a `2 ^ j`-element level equals the sole
element of `merkleAlgStep^[j]`. -/
private theorem merkleAlgReduce_eq_iterate_head {D : Type v} (hPair : D → D → D) :
    ∀ (j : ℕ) {level : List D}, level.length = 2 ^ j →
      merkleAlgReduce hPair level = ((merkleAlgStep hPair)^[j] level).head?
  | 0, level, hlen => by
    match level with
    | [r] => simp
    | [] => simp at hlen
    | _ :: _ :: _ => simp at hlen
  | j + 1, level, hlen => by
    have hge : 2 ≤ level.length := by
      rw [hlen, pow_succ]
      have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      omega
    have hstep_len : (merkleAlgStep hPair level).length = 2 ^ j := by
      rw [length_merkleAlgStep, hlen, pow_succ]
      omega
    match level with
    | x :: y :: rest =>
      rw [merkleAlgReduce_cons_cons, merkleAlgReduce_eq_iterate_head hPair j hstep_len,
        Function.iterate_succ_apply]
    | [] => simp at hge
    | [_] => simp at hge

/-- Exact coincidence between Algorithm 1 (`merkleAlgRoot`) and upstream `Cslib.Crypto.merkleRoot`
on all power-of-two lists of bit-string components (`main.tex:167-199`). -/
theorem merkleAlgRoot_eq_cslib_merkleRoot_of_pow_two
    (H : List Bool → List Bool → List Bool) (k : List Bool)
    {d : ℕ} {leaves : List (List Bool)} (hlen : leaves.length = 2 ^ d) :
    merkleAlgRoot (H k) (fun a b ↦ H k (encPair encBits encBits (a, b))) leaves =
      some (Cslib.Crypto.merkleRoot H k leaves) := by
  have hclog : Nat.clog 2 leaves.length = d := by
    rw [hlen, Nat.clog_pow 2 d (by decide)]
  rw [merkleAlgRoot, merkleAlgReduce_eq_iterate_head _ d (by simp [hlen]),
    merkleAlgStep_iterate_eq_cslib_merkleLevel H k hlen d le_rfl]
  rw [Cslib.Crypto.merkleRoot, hclog]
  have hlen_top : (Cslib.Crypto.merkleLevel H k leaves d).length = 1 := by
    rw [Cslib.Crypto.length_merkleLevel, hclog, Nat.div_self (Nat.pos_of_ne_zero (by positivity))]
  match htop : Cslib.Crypto.merkleLevel H k leaves d with
  | [r] => rfl
  | [] => simp [htop] at hlen_top
  | _ :: _ :: _ => simp [htop] at hlen_top

/-- Lexicographically sort a list of bit-string components for order-independent `Cslib` Merkle
tree attestation (`main.tex:178-180, 201`). -/
@[expose]
def sortBitLists (cs : List (List Bool)) : List (List Bool) :=
  cs.insertionSort (· ≤ ·)

/-- Sorting bit-string component lists is permutation-invariant. -/
theorem sortBitLists_perm {l₁ l₂ : List (List Bool)} (hperm : l₁.Perm l₂) :
    sortBitLists l₁ = sortBitLists l₂ := by
  have hsortPerm : (sortBitLists l₁).Perm (sortBitLists l₂) :=
    (List.perm_insertionSort (· ≤ ·) l₁).trans
      (hperm.trans (List.perm_insertionSort (· ≤ ·) l₂).symm)
  exact hsortPerm.eq_of_pairwise'
    (List.pairwise_insertionSort (· ≤ ·) l₁)
    (List.pairwise_insertionSort (· ≤ ·) l₂)

/-- Sorted Merkle tree attestation root built directly on `Cslib.Crypto.merkleRoot`. -/
@[expose]
def cslibSortedMerkleRoot (H : List Bool → List Bool → List Bool) (k : List Bool)
    (cs : List (List Bool)) : List Bool :=
  Cslib.Crypto.merkleRoot H k (sortBitLists cs)

/-- Permutation invariance of `cslibSortedMerkleRoot` (`main.tex:75, 201`). -/
theorem cslibSortedMerkleRoot_perm (H : List Bool → List Bool → List Bool) (k : List Bool)
    {l₁ l₂ : List (List Bool)} (hperm : l₁.Perm l₂) :
    cslibSortedMerkleRoot H k l₁ = cslibSortedMerkleRoot H k l₂ := by
  simp only [cslibSortedMerkleRoot, sortBitLists_perm hperm]

/-- Sequence-level `AttestationScheme` built on `Cslib.Crypto.merkleRoot` with sorted leaves. -/
@[expose, simps]
def cslibSortedMerkleScheme (H : List Bool → List Bool → List Bool) (k : List Bool) :
    AttestationScheme (List Bool) (List Bool) where
  attest cs := cslibSortedMerkleRoot H k cs
  verify pi cs := decide (pi = cslibSortedMerkleRoot H k cs)

/-- The `Cslib`-backed sorted Merkle attestation scheme is complete. -/
theorem cslibSortedMerkleScheme_isComplete (H : List Bool → List Bool → List Bool) (k : List Bool) :
    (cslibSortedMerkleScheme H k).IsComplete := by
  rw [AttestationScheme.isComplete_iff]
  intro cs
  simp

/-- The `Cslib`-backed sorted Merkle attestation scheme is order-independent
(`main.tex:75, 201`). -/
theorem cslibSortedMerkleScheme_isOrderIndependent (H : List Bool → List Bool → List Bool)
    (k : List Bool) : (cslibSortedMerkleScheme H k).IsOrderIndependent := by
  rw [AttestationScheme.isOrderIndependent_iff]
  intro l₁ l₂ hperm
  simp only [cslibSortedMerkleScheme_attest, cslibSortedMerkleRoot, sortBitLists_perm hperm]

/-- Logarithmic inclusion proof length (`main.tex:295`, Section IV: "`O(log n)` complexity for
generating inclusion proofs"): every Merkle authentication path for `cs` has exact length
`⌈log₂ |cs|⌉`. -/
theorem cslibSortedMerkle_path_length (H : List Bool → List Bool → List Bool) (k : List Bool)
    (cs : List (List Bool)) (i : ℕ) :
    (Cslib.Crypto.merklePath H k (sortBitLists cs) i).length = Nat.clog 2 cs.length := by
  rw [Cslib.Crypto.length_merklePath, sortBitLists, List.length_insertionSort]

/-- Honest component inclusion verification (`main.tex:293-295`, Section IV): for any fixed-length
hash `H k` and any component `c ∈ cs`, there exists a position `i < cs.length` whose
`⌈log₂ |cs|⌉`-step Merkle path verifies `c` against `cslibSortedMerkleRoot H k cs`. -/
theorem cslibSortedMerkle_inclusion_verify {H : List Bool → List Bool → List Bool} {k : List Bool}
    {ℓ : ℕ} (hlen : ∀ x, (H k x).length = ℓ) {cs : List (List Bool)} {c : List Bool}
    (hc : c ∈ cs) :
    ∃ i < cs.length,
      Cslib.Crypto.merkleVerify H k (Nat.clog 2 cs.length) (cslibSortedMerkleRoot H k cs) i c
        (Cslib.Crypto.merklePath H k (sortBitLists cs) i) = true := by
  have hc_sort : c ∈ sortBitLists cs := (List.mem_insertionSort (r := (· ≤ ·))).mpr hc
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hc_sort
  have hlen_sort : (sortBitLists cs).length = cs.length := List.length_insertionSort (· ≤ ·) cs
  have hi_cs : i < cs.length := hlen_sort ▸ hi
  have hi_pow : i < 2 ^ Nat.clog 2 (sortBitLists cs).length :=
    lt_of_lt_of_le hi (Nat.le_pow_clog (by decide) _)
  refine ⟨i, hi_cs, ?_⟩
  have hver := Cslib.Crypto.merkleVerify_merklePath (H := H) (k := k) hlen (sortBitLists cs) hi_pow
  rw [List.getD_eq_getElem _ _ hi, hget, hlen_sort] at hver
  exact hver

/-- Deterministic collision extraction from conflicting Merkle inclusion proofs
(`main.tex:293, 297`): directly invokes `Cslib.Crypto.isCollision_of_merkleVerify_merklePath`. -/
theorem cslibMerkle_collision_of_double_opening {H : List Bool → List Bool → List Bool}
    {k : List Bool} {leaves : List (List Bool)} {d i : ℕ} {leaf : List Bool}
    {path : List (List Bool)} (hd : Nat.clog 2 leaves.length = d)
    (h : Cslib.Crypto.merkleVerify H k d (Cslib.Crypto.merkleRoot H k leaves) i leaf path = true)
    (hne : leaf ≠ leaves.getD i []) (n : ℕ) :
    Cslib.Crypto.isCollision H (fun _ _ ↦ true) n k
      (Cslib.Crypto.extractMerkleCollision H k leaf (leaves.getD i []) i path
        (Cslib.Crypto.merklePath H k leaves i)).1
      (Cslib.Crypto.extractMerkleCollision H k leaf (leaves.getD i []) i path
        (Cslib.Crypto.merklePath H k leaves i)).2 = true :=
  Cslib.Crypto.isCollision_of_merkleVerify_merklePath hd h hne n

/-- Merkle tree position-binding security from collision resistance on `merkleHashDomain`
(`main.tex:297`, Section IV): directly invokes
`Cslib.Crypto.CollisionResistantOn.merklePositionBinding`. -/
theorem cslibMerkle_positionBinding_of_collisionResistant
    {H : List Bool → List Bool → List Bool} {leafSpace : ℕ → List Bool → Bool}
    (hCR : Cslib.Crypto.CollisionResistantOn H (Cslib.Crypto.merkleHashDomain leafSpace))
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool ↦ H p.1 p.2)
      (encPair encBits encBits) encBits)
    (hlen : ∀ k x, (H k x).length = k.length) :
    Cslib.Crypto.MerklePositionBinding H leafSpace :=
  hCR.merklePositionBinding hH hlen

/-- Merkle tree position-binding security from any collision-resistant `HashFamily`
(`main.tex:297`, Section IV): directly invokes
`Cslib.Crypto.merklePositionBinding_of_hashFamily`. -/
theorem cslibMerkle_positionBinding_of_hashFamily
    {H : List Bool → List Bool → List Bool} (hH : Cslib.Crypto.HashFamily H)
    (leafSpace : ℕ → List Bool → Bool) :
    Cslib.Crypto.MerklePositionBinding H leafSpace :=
  Cslib.Crypto.merklePositionBinding_of_hashFamily hH leafSpace

end CslibMerkleBridge

/-! ### Unconditional Non-Vacuity Witness -/

/-- Simple fixed-length 2-bit hash function for non-vacuity checking of `Cslib` Merkle tree
verification and logarithmic path length. -/
private def sampleHash (_k x : List Bool) : List Bool :=
  [x.headD false, x.length % 2 == 1]

private theorem sampleHash_length (k x : List Bool) : (sampleHash k x).length = 2 := rfl

/-- Unconditional joint non-vacuity of the Merkle attestation module on a four-component bit-string
system: exhibits a fixed-length hash witnessing sorted root order independence, logarithmic path
length `2 = ⌈log₂ 4⌉`, honest inclusion verification, and exact coincidence between Algorithm 1 and
`Cslib.Crypto.merkleRoot`. -/
theorem merkle_nonvacuity :
    ∃ H : List Bool → List Bool → List Bool,
      let cs : List (List Bool) := [[false], [true], [false, false], [true, true]]
      let csPerm : List (List Bool) := [[true, true], [false], [true], [false, false]]
      (∀ k x, (H k x).length = 2) ∧
        cslibSortedMerkleRoot H [] cs = cslibSortedMerkleRoot H [] csPerm ∧
        (Cslib.Crypto.merklePath H [] (sortBitLists cs) 0).length = 2 ∧
        (∃ i < cs.length,
          Cslib.Crypto.merkleVerify H [] 2 (cslibSortedMerkleRoot H [] cs) i
            [true, true] (Cslib.Crypto.merklePath H [] (sortBitLists cs) i) = true) ∧
        merkleAlgRoot (H []) (fun a b ↦ H [] (encPair encBits encBits (a, b))) cs =
          some (Cslib.Crypto.merkleRoot H [] cs) := by
  refine ⟨sampleHash, sampleHash_length, ?_, ?_, ?_, ?_⟩
  · have hperm :
        ([[false], [true], [false, false], [true, true]] : List (List Bool)).Perm
          [[true, true], [false], [true], [false, false]] := by
      decide
    exact (AttestationScheme.isOrderIndependent_iff _).mp
      (cslibSortedMerkleScheme_isOrderIndependent sampleHash []) _ _ hperm
  · exact cslibSortedMerkle_path_length sampleHash [] _ 0
  · exact cslibSortedMerkle_inclusion_verify (sampleHash_length []) (by decide)
  · exact merkleAlgRoot_eq_cslib_merkleRoot_of_pow_two sampleHash [] (d := 2)
      (leaves := [[false], [true], [false, false], [true, true]]) rfl

end Papers.arxiv_2603_02451
