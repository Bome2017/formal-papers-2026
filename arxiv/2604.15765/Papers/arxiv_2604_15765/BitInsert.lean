module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timo Ziegler, "Orkan: Cache-friendly
   simulation of quantum operations on hermitian operators", arXiv:2604.15765,
   https://arxiv.org/abs/2604.15765. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.List.Pairwise
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Bits
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bit Insertion and Qubit Index Bijections

This module formalizes Subroutine 1 (`insertBits`, `sub:InsertBits`, `main.tex:197-224`) of
Timo Ziegler, *"Orkan: Cache-friendly simulation of quantum operations on hermitian operators"*
(`arXiv:2604.15765`), together with the resulting computational-basis index bijection between
subspace/local indices and global `n`-qubit indices, its bridge to `Cslib.Quantum.splitEquiv`,
and the single-qubit index ordering laws used in Algorithms 2 and 3.

## Main definitions

- `insertBitAt`: single bitwise step of Subroutine 1 (`main.tex:213-219`), inserting one bit at
  position `pos` via shifts and masks.
- `insertBits`: exact iterative bit-insertion algorithm of Subroutine 1 (`sub:InsertBits`,
  `main.tex:197-224`) inserting the bits of local index `a` into subspace label `s` at sorted
  active qubit positions `A`.
- `extractSubspace`, `extractLocal`: inverse decomposition recovering `(s, a)` from a global
  index `g` and sorted active positions `A`.
- `insertBitsEquiv`: equivalence `Fin (2 ^ (n - A.length)) × Fin (2 ^ A.length) ≃ Fin (2 ^ n)`.
- `finPowTwoEquiv`: canonical binary-representation equivalence `Fin (2 ^ n) ≃ (Fin n → Bool)`.

## Main results

- `insertBitAt_eq_arith`: equivalence of the bitwise mask/shift formula and arithmetic insertion.
- `testBit_insertBits_of_mem` / `testBit_insertBits_of_not_mem`: exact bit-level specification
  of `insertBits`.
- `insertBits_lt`: range bound `insertBits s a A < 2 ^ n`.
- `splitEquiv_fst_insertBitsEquiv` / `splitEquiv_snd_eq_iff_subspace_eq`: compatibility of
  `insertBitsEquiv` with `Cslib.Quantum.splitEquiv`.
- `insertBits_single_zero_gt_one_iff`: exact characterization
  `insertBits ti 0 [a'] > insertBits tj 1 [a'] ↔ ti / 2 ^ a' > tj / 2 ^ a'`.
- `crossTile_prose_lt_counterexample` / `crossTile_prose_eq_counterexample`: counterexamples
  to the prose inequality `t_i < t_j + 2^{a'}` in `main.tex:470-471`.
-/

public section

namespace Papers.arxiv_2604_15765

/-- Single bitwise insertion step from Subroutine 1 (`sub:InsertBits`, `main.tex:213-219`):
inserts `bit` at bit position `pos` of `x`, shifting bits at positions `≥ pos` up by one. -/
def insertBitAt (x pos : ℕ) (bit : Bool) : ℕ :=
  let right := ((1 <<< pos) - 1) &&& x
  let left := (((x >>> pos) <<< 1) ||| (if bit then 1 else 0)) <<< pos
  left ||| right

/-- Recursive loop body for Subroutine 1 (`sub:InsertBits`, `main.tex:210-222`) tracking the
current global index `g` and local bit index `ℓ`. -/
def insertBitsAux (g a ℓ : ℕ) : List ℕ → ℕ
  | [] => g
  | pos :: rest => insertBitsAux (insertBitAt g pos (a.testBit ℓ)) a (ℓ + 1) rest

/-- Subroutine 1 (`insertBits(s, a, A)`, `sub:InsertBits`, `main.tex:197-224`):
inserts the bits of local index `a` into subspace label `s` at the sorted active qubit
positions `A`. -/
def insertBits (s a : ℕ) (A : List ℕ) : ℕ :=
  insertBitsAux s a 0 A

/-- Removes bit position `pos` from `x`, shifting higher bits down by one. -/
def deleteBitAt (x pos : ℕ) : ℕ :=
  (x / 2 ^ (pos + 1)) * 2 ^ pos + x % 2 ^ pos

/-- Removes all bit positions in a sorted list `A` from `g`, returning the subspace label `s`. -/
def extractSubspace (g : ℕ) (A : List ℕ) : ℕ :=
  A.foldr (fun pos acc ↦ deleteBitAt acc pos) g

/-- Extracts the bits of `g` at positions listed in `A` into a local index `a < 2 ^ A.length`. -/
def extractLocal (g : ℕ) : List ℕ → ℕ
  | [] => 0
  | pos :: rest => (g.testBit pos).toNat + 2 * extractLocal g rest

/-- Predicate characterizing a valid strictly increasing list of active qubit positions
in `[0, n - 1]`. -/
def ValidActiveQubits (n : ℕ) (A : List ℕ) : Prop :=
  A.Pairwise (· < ·) ∧ ∀ p ∈ A, p < n

lemma ValidActiveQubits.pairwise {n : ℕ} {A : List ℕ} (hA : ValidActiveQubits n A) :
    A.Pairwise (· < ·) :=
  hA.1

lemma ValidActiveQubits.lt_bound {n : ℕ} {A : List ℕ} (hA : ValidActiveQubits n A)
    {p : ℕ} (hp : p ∈ A) : p < n :=
  hA.2 p hp

/-- Number of elements in `A` strictly smaller than `j`. -/
def countLt (A : List ℕ) (j : ℕ) : ℕ :=
  (A.filter (· < j)).length

private lemma length_le_sub_of_pairwise_lt {L : List ℕ} {a b : ℕ}
    (hsort : L.Pairwise (· < ·)) (hmem : ∀ x ∈ L, a ≤ x ∧ x < b) :
    L.length ≤ b - a := by
  have hnodup : L.Nodup := (hsort.imp ne_of_lt).nodup
  have hsub : L.toFinset ⊆ Finset.Ico a b := by
    intro x hx
    rw [Finset.mem_Ico]
    exact hmem x (List.mem_toFinset.mp hx)
  calc L.length = L.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
    _ ≤ (Finset.Ico a b).card := Finset.card_le_card hsub
    _ = b - a := Nat.card_Ico a b

/-- Equivalence between the bitwise mask/shift formula of Subroutine 1 and arithmetic bit
insertion. -/
theorem insertBitAt_eq_arith (x pos : ℕ) (bit : Bool) :
    insertBitAt x pos bit = (2 * (x / 2 ^ pos) + bit.toNat) * 2 ^ pos + x % 2 ^ pos := by
  unfold insertBitAt
  have hright : ((1 <<< pos) - 1) &&& x = x % 2 ^ pos := by
    rw [Nat.and_comm, Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
  have hshift : (x >>> pos) <<< 1 = 2 * (x / 2 ^ pos) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, pow_one, mul_comm]
  have hbit : (2 * (x / 2 ^ pos)) ||| (if bit then 1 else 0) =
      2 * (x / 2 ^ pos) + bit.toNat := by
    cases bit
    · simp
    · simp only [↓reduceIte, Bool.toNat_true]
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_or]
      cases i with
      | zero =>
        simp [Nat.testBit_zero]
      | succ k =>
        have h1 : Nat.testBit 1 (k + 1) = false := by
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have : 1 / 2 ^ (k + 1) = 0 := Nat.div_eq_of_lt
            (one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero k))
          simp [this]
        have h2 : (2 * (x / 2 ^ pos) + 1).testBit (k + 1) =
            (2 * (x / 2 ^ pos)).testBit (k + 1) := by
          rw [Nat.testBit_succ, Nat.testBit_succ]
          have hdiv : (2 * (x / 2 ^ pos) + 1) / 2 = (2 * (x / 2 ^ pos)) / 2 := by omega
          rw [hdiv]
        simp [h1, h2]
  have hleft : (((x >>> pos) <<< 1) ||| (if bit then 1 else 0)) <<< pos =
      (2 * (x / 2 ^ pos) + bit.toNat) * 2 ^ pos := by
    rw [hshift, hbit, Nat.shiftLeft_eq]
  rw [hright, hleft]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  by_cases hi : i < pos
  · have hL : ((2 * (x / 2 ^ pos) + bit.toNat) * 2 ^ pos).testBit i = false := by
      rw [mul_comm, Nat.testBit_two_pow_mul]
      simp [Nat.not_le.mpr hi]
    have hsum : ((2 * (x / 2 ^ pos) + bit.toNat) * 2 ^ pos + x % 2 ^ pos).testBit i =
        (x % 2 ^ pos).testBit i := by
      rw [mul_comm, Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (by positivity))]
      simp [hi]
    rw [hL, hsum, Bool.false_or]
  · have hle : pos ≤ i := Nat.le_of_not_lt hi
    have hR : (x % 2 ^ pos).testBit i = false := by
      rw [Nat.testBit_mod_two_pow]
      simp [hi]
    have hL : ((2 * (x / 2 ^ pos) + bit.toNat) * 2 ^ pos).testBit i =
        (2 * (x / 2 ^ pos) + bit.toNat).testBit (i - pos) := by
      rw [mul_comm, Nat.testBit_two_pow_mul]
      simp [hle]
    have hsum : ((2 * (x / 2 ^ pos) + bit.toNat) * 2 ^ pos + x % 2 ^ pos).testBit i =
        (2 * (x / 2 ^ pos) + bit.toNat).testBit (i - pos) := by
      rw [mul_comm, Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (by positivity))]
      simp [hi]
    rw [hR, hL, hsum, Bool.or_false]

/-- Bit-level specification of `insertBitAt`. -/
theorem testBit_insertBitAt (x pos : ℕ) (bit : Bool) (j : ℕ) :
    (insertBitAt x pos bit).testBit j =
      if j < pos then x.testBit j
      else if j = pos then bit
      else x.testBit (j - 1) := by
  rw [insertBitAt_eq_arith, mul_comm _ (2 ^ pos),
    Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (by positivity))]
  split_ifs with hlt heq
  · rw [Nat.testBit_mod_two_pow, decide_eq_true hlt, Bool.true_and]
  · subst heq
    simp only [Nat.sub_self, Nat.testBit_zero]
    cases bit <;> simp [Nat.add_mod]
  · have hpos : pos < j := lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq)
    obtain ⟨k, hk⟩ : ∃ k, j - pos = k + 1 := ⟨j - pos - 1, by omega⟩
    rw [hk, Nat.testBit_succ]
    have hdiv : (2 * (x / 2 ^ pos) + bit.toNat) / 2 = x / 2 ^ pos := by
      cases bit
      · simp
      · simp; omega
    rw [hdiv, Nat.testBit_div_two_pow]
    congr 1
    omega

lemma insertBitAt_lt {x pos M : ℕ} (bit : Bool) (hx : x < 2 ^ M) (hpos : pos ≤ M) :
    insertBitAt x pos bit < 2 ^ (M + 1) := by
  rw [insertBitAt_eq_arith]
  have h1 : x / 2 ^ pos < 2 ^ (M - pos) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    calc x < 2 ^ M := hx
      _ = 2 ^ (M - pos) * 2 ^ pos := by rw [← pow_add, Nat.sub_add_cancel hpos]
  have hbit : bit.toNat ≤ 1 := by cases bit <;> simp
  have hmod : x % 2 ^ pos < 2 ^ pos := Nat.mod_lt _ (by positivity)
  have hpow : 2 * 2 ^ (M - pos) * 2 ^ pos = 2 ^ (M + 1) := by
    calc 2 * 2 ^ (M - pos) * 2 ^ pos = 2 * (2 ^ (M - pos) * 2 ^ pos) := by ring
      _ = 2 * 2 ^ M := by rw [← pow_add, Nat.sub_add_cancel hpos]
      _ = 2 ^ (M + 1) := by rw [pow_succ']
  have hmul : (2 * (x / 2 ^ pos) + bit.toNat + 1) * 2 ^ pos ≤ 2 ^ (M + 1) := by
    calc (2 * (x / 2 ^ pos) + bit.toNat + 1) * 2 ^ pos
        ≤ (2 * 2 ^ (M - pos)) * 2 ^ pos := Nat.mul_le_mul_right _ (by omega)
      _ = 2 ^ (M + 1) := hpow
  nlinarith

lemma deleteBitAt_insertBitAt (x pos : ℕ) (bit : Bool) :
    deleteBitAt (insertBitAt x pos bit) pos = x := by
  rw [deleteBitAt, insertBitAt_eq_arith]
  have hmod : ((2 * (x / 2 ^ pos) + bit.toNat) * 2 ^ pos + x % 2 ^ pos) % 2 ^ pos =
      x % 2 ^ pos := by
    rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_mod]
  have hdiv : ((2 * (x / 2 ^ pos) + bit.toNat) * 2 ^ pos + x % 2 ^ pos) / 2 ^ (pos + 1) =
      x / 2 ^ pos := by
    rw [pow_succ, ← Nat.div_div_eq_div_mul, mul_comm _ (2 ^ pos),
      Nat.mul_add_div (by positivity), Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)), add_zero]
    cases bit
    · simp
    · simp; omega
  rw [hmod, hdiv, mul_comm (x / 2 ^ pos), Nat.div_add_mod]

lemma testBit_deleteBitAt (y pos j : ℕ) :
    (deleteBitAt y pos).testBit j = if j < pos then y.testBit j else y.testBit (j + 1) := by
  rw [deleteBitAt, mul_comm _ (2 ^ pos),
    Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (by positivity))]
  split_ifs with hlt
  · rw [Nat.testBit_mod_two_pow, decide_eq_true hlt, Bool.true_and]
  · rw [Nat.testBit_div_two_pow]
    congr 1
    omega

lemma deleteBitAt_lt {y pos M : ℕ} (hy : y < 2 ^ (M + 1)) (hpos : pos ≤ M) :
    deleteBitAt y pos < 2 ^ M := by
  rw [deleteBitAt]
  have hdiv : y / 2 ^ (pos + 1) < 2 ^ (M - pos) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    calc y < 2 ^ (M + 1) := hy
      _ = 2 ^ (M - pos) * 2 ^ (pos + 1) := by
        rw [← pow_add]; congr 1; omega
  have hmod : y % 2 ^ pos < 2 ^ pos := Nat.mod_lt _ (by positivity)
  have hmul : (y / 2 ^ (pos + 1) + 1) * 2 ^ pos ≤ 2 ^ M := by
    calc (y / 2 ^ (pos + 1) + 1) * 2 ^ pos
        ≤ 2 ^ (M - pos) * 2 ^ pos := Nat.mul_le_mul_right _ hdiv
      _ = 2 ^ M := by rw [← pow_add, Nat.sub_add_cancel hpos]
  nlinarith

private lemma insertBitsAux_testBit_lt {g a ℓ j : ℕ} {A : List ℕ} (hA : ∀ p ∈ A, j < p) :
    (insertBitsAux g a ℓ A).testBit j = g.testBit j := by
  induction A generalizing g ℓ with
  | nil => rfl
  | cons pos rest ih =>
    simp only [insertBitsAux]
    rw [ih (fun p hp ↦ hA p (List.mem_cons_of_mem pos hp)), testBit_insertBitAt]
    have hlt : j < pos := hA pos List.mem_cons_self
    simp [hlt]

private lemma insertBitsAux_testBit_mem {g a ℓ : ℕ} {A : List ℕ} (hsort : A.Pairwise (· < ·))
    (i : ℕ) (hi : i < A.length) :
    (insertBitsAux g a ℓ A).testBit A[i] = a.testBit (ℓ + i) := by
  induction A generalizing g ℓ i with
  | nil => exact absurd hi (Nat.not_lt_zero i)
  | cons pos rest ih =>
    cases i with
    | zero =>
      change (insertBitsAux (insertBitAt g pos (a.testBit ℓ)) a (ℓ + 1) rest).testBit pos =
        a.testBit (ℓ + 0)
      have hgt : ∀ p ∈ rest, pos < p := (List.pairwise_cons.mp hsort).1
      rw [insertBitsAux_testBit_lt hgt, testBit_insertBitAt]
      simp
    | succ k =>
      have hk : k < rest.length := Nat.lt_of_succ_lt_succ hi
      change (insertBitsAux (insertBitAt g pos (a.testBit ℓ)) a (ℓ + 1) rest).testBit rest[k] =
        a.testBit (ℓ + (k + 1))
      have hrest : rest.Pairwise (· < ·) := (List.pairwise_cons.mp hsort).2
      have h := ih hrest (g := insertBitAt g pos (a.testBit ℓ)) (ℓ := ℓ + 1) k hk
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using h

private lemma countLt_cons (pos : ℕ) (rest : List ℕ) (j : ℕ) :
    countLt (pos :: rest) j = (if pos < j then 1 else 0) + countLt rest j := by
  unfold countLt
  by_cases h : pos < j
  · simp [h, Nat.add_comm]
  · simp [h]

/-- Exact formula for `countLt` on a singleton active-qubit list `[a]`. -/
lemma countLt_singleton (a j : ℕ) :
    countLt [a] j = if a < j then 1 else 0 := by
  unfold countLt
  by_cases h : a < j <;> simp [h]

private lemma insertBitsAux_testBit_not_mem {g a ℓ j : ℕ} {A : List ℕ}
    (hsort : A.Pairwise (· < ·)) (hj : j ∉ A) :
    (insertBitsAux g a ℓ A).testBit j = g.testBit (j - countLt A j) := by
  induction A generalizing g ℓ j with
  | nil =>
    simp [insertBitsAux, countLt]
  | cons pos rest ih =>
    simp only [insertBitsAux]
    have hrest : rest.Pairwise (· < ·) := (List.pairwise_cons.mp hsort).2
    have hgt : ∀ p ∈ rest, pos < p := (List.pairwise_cons.mp hsort).1
    have hj_ne : j ≠ pos := fun h ↦ hj (h ▸ List.mem_cons_self)
    have hj_rest : j ∉ rest := fun h ↦ hj (List.mem_cons_of_mem pos h)
    rw [ih hrest hj_rest, countLt_cons]
    by_cases hlt : j < pos
    · have hrest_zero : countLt rest j = 0 := by
        unfold countLt
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro p hp
        have : pos < p := hgt p hp
        simp [show ¬ p < j by omega]
      have hnot : ¬ pos < j := by omega
      simp only [hnot, ↓reduceIte, zero_add, hrest_zero, Nat.sub_zero]
      rw [testBit_insertBitAt]
      simp [hlt]
    · have hpos_lt : pos < j := lt_of_le_of_ne (Nat.le_of_not_lt hlt) hj_ne.symm
      simp only [hpos_lt, ↓reduceIte]
      have hcount_le : countLt rest j ≤ j - (pos + 1) := by
        apply length_le_sub_of_pairwise_lt (hrest.filter _)
        intro p hp
        rw [List.mem_filter] at hp
        exact ⟨hgt p hp.1, of_decide_eq_true hp.2⟩
      rw [testBit_insertBitAt]
      have h1 : ¬ (j - countLt rest j < pos) := by omega
      have h2 : j - countLt rest j ≠ pos := by omega
      simp only [h1, h2, ↓reduceIte]
      congr 1
      omega

/-- Exact bit specification of `insertBits` at an active position `A[i]`. -/
theorem testBit_insertBits_of_mem {s a : ℕ} {A : List ℕ} (hsort : A.Pairwise (· < ·))
    (i : ℕ) (hi : i < A.length) :
    (insertBits s a A).testBit A[i] = a.testBit i := by
  simpa [insertBits] using insertBitsAux_testBit_mem (g := s) (a := a) (ℓ := 0) hsort i hi

/-- Exact bit specification of `insertBits` at an inactive position `j ∉ A`. -/
theorem testBit_insertBits_of_not_mem {s a j : ℕ} {A : List ℕ}
    (hsort : A.Pairwise (· < ·)) (hj : j ∉ A) :
    (insertBits s a A).testBit j = s.testBit (j - countLt A j) :=
  insertBitsAux_testBit_not_mem hsort hj

private lemma insertBitsAux_lt {g a ℓ M : ℕ} {A : List ℕ}
    (hsort : A.Pairwise (· < ·)) (hbound : ∀ p ∈ A, p < M + A.length) (hg : g < 2 ^ M) :
    insertBitsAux g a ℓ A < 2 ^ (M + A.length) := by
  induction A generalizing g ℓ M with
  | nil => simpa [insertBitsAux] using hg
  | cons pos rest ih =>
    simp only [insertBitsAux, List.length_cons]
    have hgt : ∀ p ∈ rest, pos < p := (List.pairwise_cons.mp hsort).1
    have hrest : rest.Pairwise (· < ·) := (List.pairwise_cons.mp hsort).2
    have hpos_le : pos ≤ M := by
      have hlen : rest.length ≤ (M + (rest.length + 1)) - (pos + 1) :=
        length_le_sub_of_pairwise_lt hrest fun p hp ↦
          ⟨hgt p hp, hbound p (List.mem_cons_of_mem pos hp)⟩
      have hpos_lt : pos < M + (rest.length + 1) := hbound pos List.mem_cons_self
      omega
    have hg' : insertBitAt g pos (a.testBit ℓ) < 2 ^ (M + 1) :=
      insertBitAt_lt _ hg hpos_le
    have hbound' : ∀ p ∈ rest, p < (M + 1) + rest.length := by
      intro p hp
      have := hbound p (List.mem_cons_of_mem pos hp)
      simp only [List.length_cons] at this
      omega
    have hres := ih hrest hbound' hg' (ℓ := ℓ + 1)
    have heq : (M + 1) + rest.length = M + (rest.length + 1) := by omega
    rwa [heq] at hres

/-- A valid active-qubit list on `n` qubits has length at most `n`. -/
theorem length_le_of_validActiveQubits {n : ℕ} {A : List ℕ} (hA : ValidActiveQubits n A) :
    A.length ≤ n := by
  simpa using length_le_sub_of_pairwise_lt hA.1 fun p hp ↦ ⟨Nat.zero_le p, hA.2 p hp⟩

/-- Range bound for Subroutine 1: `insertBits s a A < 2 ^ n` whenever `s < 2 ^ (n - A.length)`
and `A` is a strictly increasing list of qubit positions in `[0, n - 1]`. -/
theorem insertBits_lt {n s a : ℕ} {A : List ℕ} (hA : ValidActiveQubits n A)
    (hs : s < 2 ^ (n - A.length)) :
    insertBits s a A < 2 ^ n := by
  have hlen : A.length ≤ n := length_le_of_validActiveQubits hA
  have hsum : (n - A.length) + A.length = n := Nat.sub_add_cancel hlen
  have hbound : ∀ p ∈ A, p < (n - A.length) + A.length := by
    intro p hp; rw [hsum]; exact hA.2 p hp
  simpa [insertBits, hsum] using insertBitsAux_lt hA.1 hbound hs

lemma extractLocal_lt (g : ℕ) (A : List ℕ) : extractLocal g A < 2 ^ A.length := by
  induction A with
  | nil => simp [extractLocal]
  | cons pos rest ih =>
    simp only [extractLocal, List.length_cons, pow_succ']
    cases g.testBit pos <;> simp <;> omega

lemma testBit_extractLocal {g : ℕ} {A : List ℕ} (i : ℕ) (hi : i < A.length) :
    (extractLocal g A).testBit i = g.testBit A[i] := by
  induction A generalizing i with
  | nil => exact absurd hi (Nat.not_lt_zero i)
  | cons pos rest ih =>
    cases i with
    | zero =>
      change ((g.testBit pos).toNat + 2 * extractLocal g rest).testBit 0 = g.testBit pos
      rw [Nat.testBit_zero]
      cases g.testBit pos <;> simp [Nat.add_mod]
    | succ k =>
      have hk : k < rest.length := Nat.lt_of_succ_lt_succ hi
      change ((g.testBit pos).toNat + 2 * extractLocal g rest).testBit (k + 1) = g.testBit rest[k]
      rw [Nat.testBit_succ]
      have hdiv : ((g.testBit pos).toNat + 2 * extractLocal g rest) / 2 = extractLocal g rest := by
        cases g.testBit pos
        · simp
        · simp; omega
      rw [hdiv]
      exact ih k hk

private lemma extractSubspace_insertBitsAux {g a ℓ : ℕ} {A : List ℕ} :
    extractSubspace (insertBitsAux g a ℓ A) A = g := by
  induction A generalizing g ℓ with
  | nil => rfl
  | cons pos rest ih =>
    simp only [insertBitsAux, extractSubspace, List.foldr_cons]
    change deleteBitAt (extractSubspace (insertBitsAux (insertBitAt g pos (a.testBit ℓ)) a (ℓ + 1)
      rest) rest) pos = g
    rw [ih, deleteBitAt_insertBitAt]

/-- Left inverse for subspace extraction: `extractSubspace (insertBits s a A) A = s`. -/
theorem extractSubspace_insertBits (s a : ℕ) (A : List ℕ) :
    extractSubspace (insertBits s a A) A = s :=
  extractSubspace_insertBitsAux

/-- Left inverse for local-index extraction: `extractLocal (insertBits s a A) A = a`
for `a < 2 ^ A.length`. -/
theorem extractLocal_insertBits {s a : ℕ} {A : List ℕ} (hsort : A.Pairwise (· < ·))
    (ha : a < 2 ^ A.length) :
    extractLocal (insertBits s a A) A = a := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < A.length
  · rw [testBit_extractLocal j hj, testBit_insertBits_of_mem hsort j hj]
  · have h1 : (extractLocal (insertBits s a A) A).testBit j = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (extractLocal_lt _ _)
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hj)))
    have h2 : a.testBit j = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le ha
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hj)))
    rw [h1, h2]

lemma extractSubspace_lt {n g : ℕ} {A : List ℕ} (hA : ValidActiveQubits n A) (hg : g < 2 ^ n) :
    extractSubspace g A < 2 ^ (n - A.length) := by
  induction A generalizing n g with
  | nil => simpa [extractSubspace] using hg
  | cons pos rest ih =>
    simp only [extractSubspace, List.foldr_cons, List.length_cons]
    have hrest_sort : rest.Pairwise (· < ·) := (List.pairwise_cons.mp hA.1).2
    have hgt : ∀ p ∈ rest, pos < p := (List.pairwise_cons.mp hA.1).1
    have hrest_valid : ValidActiveQubits n rest :=
      ⟨hrest_sort, fun p hp ↦ hA.2 p (List.mem_cons_of_mem pos hp)⟩
    have hrec : extractSubspace g rest < 2 ^ (n - rest.length) := ih hrest_valid hg
    have hlen : rest.length + 1 ≤ n := length_le_of_validActiveQubits hA
    have hpos_le : pos ≤ n - (rest.length + 1) := by
      have hlen' : rest.length ≤ n - (pos + 1) :=
        length_le_sub_of_pairwise_lt hrest_sort fun p hp ↦
          ⟨hgt p hp, hA.2 p (List.mem_cons_of_mem pos hp)⟩
      have hpos_lt : pos < n := hA.2 pos List.mem_cons_self
      omega
    have heq : n - rest.length = (n - (rest.length + 1)) + 1 := by omega
    rw [heq] at hrec
    exact deleteBitAt_lt hrec hpos_le

private lemma testBit_extractSubspace_of_not_mem (L : List ℕ) (x k : ℕ)
    (hsort : L.Pairwise (· < ·)) (hk : k ∉ L) :
    (extractSubspace x L).testBit (k - countLt L k) = x.testBit k := by
  induction L with
  | nil =>
    simp [extractSubspace, countLt]
  | cons q qs ihL =>
    change (deleteBitAt (extractSubspace x qs) q).testBit (k - countLt (q :: qs) k) = x.testBit k
    rw [countLt_cons]
    have hq_lt : ∀ p ∈ qs, q < p := (List.pairwise_cons.mp hsort).1
    have hqs' : qs.Pairwise (· < ·) := (List.pairwise_cons.mp hsort).2
    have hk_ne : k ≠ q := fun h ↦ hk (h ▸ List.mem_cons_self)
    have hk_qs : k ∉ qs := fun h ↦ hk (List.mem_cons_of_mem q h)
    by_cases hkq : k < q
    · have hzero : countLt qs k = 0 := by
        unfold countLt
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro p hp
        have := hq_lt p hp
        simp [show ¬ p < k by omega]
      simp only [show ¬ q < k by omega, ↓reduceIte, zero_add, hzero, Nat.sub_zero]
      rw [testBit_deleteBitAt]
      simp only [hkq, ↓reduceIte]
      simpa [hzero] using ihL hqs' hk_qs
    · have hqk : q < k := lt_of_le_of_ne (Nat.le_of_not_lt hkq) hk_ne.symm
      simp only [hqk, ↓reduceIte]
      have hcount_le : countLt qs k ≤ k - (q + 1) := by
        apply length_le_sub_of_pairwise_lt (hqs'.filter _)
        intro p hp
        rw [List.mem_filter] at hp
        exact ⟨hq_lt p hp.1, of_decide_eq_true hp.2⟩
      rw [testBit_deleteBitAt]
      have hnot : ¬ (k - (1 + countLt qs k) < q) := by omega
      simp only [hnot, ↓reduceIte]
      have hidx : k - (1 + countLt qs k) + 1 = k - countLt qs k := by omega
      rw [hidx]
      exact ihL hqs' hk_qs

/-- Right inverse for `insertBits`: reconstructing a global index from its extracted subspace
and local indices yields the original index. -/
theorem insertBits_extractSubspace_extractLocal (g : ℕ) {A : List ℕ}
    (hsort : A.Pairwise (· < ·)) :
    insertBits (extractSubspace g A) (extractLocal g A) A = g := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j ∈ A
  · obtain ⟨i, hi, hij⟩ := List.getElem_of_mem hj
    rw [← hij, testBit_insertBits_of_mem hsort i hi, testBit_extractLocal i hi]
  · rw [testBit_insertBits_of_not_mem hsort hj, testBit_extractSubspace_of_not_mem A g j hsort hj]

/-- The computational-basis bijection induced by Subroutine 1 (`sub:InsertBits`,
`main.tex:197-224`) between `(subspace label, local index)` pairs and global `n`-qubit basis
indices. -/
def insertBitsEquiv (n : ℕ) (A : List ℕ) (hA : ValidActiveQubits n A) :
    Fin (2 ^ (n - A.length)) × Fin (2 ^ A.length) ≃ Fin (2 ^ n) where
  toFun sa := ⟨insertBits sa.1.val sa.2.val A, insertBits_lt hA sa.1.isLt⟩
  invFun g :=
    (⟨extractSubspace g.val A, extractSubspace_lt hA g.isLt⟩,
     ⟨extractLocal g.val A, extractLocal_lt g.val A⟩)
  left_inv sa := by
    ext
    · exact extractSubspace_insertBits sa.1.val sa.2.val A
    · exact extractLocal_insertBits hA.1 sa.2.isLt
  right_inv g := by
    ext
    exact insertBits_extractSubspace_extractLocal g.val hA.1

@[simp]
lemma insertBitsEquiv_apply_val {n : ℕ} {A : List ℕ} (hA : ValidActiveQubits n A)
    (s : Fin (2 ^ (n - A.length))) (a : Fin (2 ^ A.length)) :
    (insertBitsEquiv n A hA (s, a)).val = insertBits s.val a.val A := by
  rfl

@[simp]
lemma insertBitsEquiv_symm_fst_val {n : ℕ} {A : List ℕ} (hA : ValidActiveQubits n A)
    (g : Fin (2 ^ n)) :
    ((insertBitsEquiv n A hA).symm g).1.val = extractSubspace g.val A := by
  rfl

@[simp]
lemma insertBitsEquiv_symm_snd_val {n : ℕ} {A : List ℕ} (hA : ValidActiveQubits n A)
    (g : Fin (2 ^ n)) :
    ((insertBitsEquiv n A hA).symm g).2.val = extractLocal g.val A := by
  rfl

/-- Natural number reconstructed from an `n`-bit Boolean tuple (little-endian: bit `i` has
weight `2 ^ i`). -/
def bitsToNat : ∀ {n : ℕ}, (Fin n → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, f => (f 0).toNat + 2 * bitsToNat (fun i ↦ f i.succ)

lemma bitsToNat_lt {n : ℕ} (f : Fin n → Bool) : bitsToNat f < 2 ^ n := by
  induction n with
  | zero => simp [bitsToNat]
  | succ m ih =>
    simp only [bitsToNat, pow_succ']
    have := ih (fun i ↦ f i.succ)
    cases f 0 <;> simp <;> omega

lemma testBit_bitsToNat {n : ℕ} (f : Fin n → Bool) (i : Fin n) :
    (bitsToNat f).testBit i.val = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    refine Fin.cases ?_ ?_ i
    · simp only [bitsToNat, Fin.val_zero, Nat.testBit_zero]
      cases f 0 <;> simp [Nat.add_mod]
    · intro k
      simp only [bitsToNat, Fin.val_succ, Nat.testBit_succ]
      have hdiv : ((f 0).toNat + 2 * bitsToNat (fun j ↦ f j.succ)) / 2 =
          bitsToNat (fun j ↦ f j.succ) := by
        cases f 0 <;> simp; omega
      rw [hdiv]
      exact ih (fun j ↦ f j.succ) k

/-- Canonical binary-encoding equivalence between computational-basis indices `Fin (2 ^ n)`
and `n`-qubit bitstrings `Fin n → Bool`. -/
def finPowTwoEquiv (n : ℕ) : Fin (2 ^ n) ≃ (Fin n → Bool) where
  toFun g i := g.val.testBit i.val
  invFun f := ⟨bitsToNat f, bitsToNat_lt f⟩
  left_inv g := by
    ext
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < n
    · exact testBit_bitsToNat (fun i : Fin n ↦ g.val.testBit i.val) ⟨j, hj⟩
    · have h1 : (bitsToNat (fun i : Fin n ↦ g.val.testBit i.val)).testBit j = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (bitsToNat_lt _)
          (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hj)))
      have h2 : g.val.testBit j = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le g.isLt
          (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hj)))
      rw [h1, h2]
  right_inv f := by
    ext i
    exact testBit_bitsToNat f i

@[simp]
lemma finPowTwoEquiv_apply {n : ℕ} (g : Fin (2 ^ n)) (i : Fin n) :
    finPowTwoEquiv n g i = g.val.testBit i.val := by
  rfl

/-- Wire embedding `Fin A.length ↪ Fin n` determined by a valid sorted active qubit list `A`. -/
def activeWiresEmb {n : ℕ} (A : List ℕ) (hA : ValidActiveQubits n A) : Fin A.length ↪ Fin n where
  toFun i := ⟨A[i.val], hA.2 A[i.val] (List.getElem_mem i.isLt)⟩
  inj' i j hij := by
    have hval : A[i.val] = A[j.val] := congrArg Fin.val hij
    have hnodup : A.Nodup := (hA.1.imp ne_of_lt).nodup
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hval)

/-- Bridge to `Cslib.Quantum.splitEquiv`: under `finPowTwoEquiv`, the active-qubit projection
of `Cslib.Quantum.splitEquiv (activeWiresEmb A hA)` coincides with the local-index component
of `insertBitsEquiv n A hA`. -/
theorem splitEquiv_fst_insertBitsEquiv {n : ℕ} (A : List ℕ) (hA : ValidActiveQubits n A)
    (s : Fin (2 ^ (n - A.length))) (a : Fin (2 ^ A.length)) :
    (Cslib.Quantum.splitEquiv (activeWiresEmb A hA)
      (finPowTwoEquiv n (insertBitsEquiv n A hA (s, a)))).1 =
      finPowTwoEquiv A.length a := by
  ext i
  rw [Cslib.Quantum.splitEquiv_apply_fst]
  exact testBit_insertBits_of_mem hA.1 i.val i.isLt

/-- Inactive-qubit compatibility with `Cslib.Quantum.splitEquiv`: two global indices obtained
via `insertBitsEquiv` agree on all inactive qubits if and only if they have the same subspace
label `s`. -/
theorem splitEquiv_snd_eq_iff_subspace_eq {n : ℕ} (A : List ℕ) (hA : ValidActiveQubits n A)
    (s₁ s₂ : Fin (2 ^ (n - A.length))) (a₁ a₂ : Fin (2 ^ A.length)) :
    (Cslib.Quantum.splitEquiv (activeWiresEmb A hA)
        (finPowTwoEquiv n (insertBitsEquiv n A hA (s₁, a₁)))).2 =
      (Cslib.Quantum.splitEquiv (activeWiresEmb A hA)
        (finPowTwoEquiv n (insertBitsEquiv n A hA (s₂, a₂)))).2 ↔
      s₁ = s₂ := by
  constructor
  · intro heq
    have hbits : insertBits s₁.val a₁.val A = insertBits s₂.val a₁.val A := by
      apply Nat.eq_of_testBit_eq
      intro j
      by_cases hjn : j < n
      · by_cases hjA : j ∈ A
        · obtain ⟨i, hi, hij⟩ := List.getElem_of_mem hjA
          rw [← hij, testBit_insertBits_of_mem hA.1 i hi,
            testBit_insertBits_of_mem hA.1 i hi]
        · have hj_not_wire : ¬ ∃ i : Fin A.length, activeWiresEmb A hA i = ⟨j, hjn⟩ := by
            rintro ⟨i, hi⟩
            have hval : A[i.val] = j := congrArg Fin.val hi
            exact hjA (hval ▸ List.getElem_mem i.isLt)
          have hfun := congrFun heq ⟨⟨j, hjn⟩, hj_not_wire⟩
          simp only [Cslib.Quantum.splitEquiv_apply_snd, finPowTwoEquiv_apply,
            insertBitsEquiv_apply_val] at hfun
          rw [testBit_insertBits_of_not_mem hA.1 hjA,
            testBit_insertBits_of_not_mem hA.1 hjA] at hfun ⊢
          exact hfun
      · have h1 : (insertBits s₁.val a₁.val A).testBit j = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (insertBits_lt hA s₁.isLt)
            (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hjn)))
        have h2 : (insertBits s₂.val a₁.val A).testBit j = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (insertBits_lt hA s₂.isLt)
            (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hjn)))
        rw [h1, h2]
    ext
    calc s₁.val = extractSubspace (insertBits s₁.val a₁.val A) A :=
          (extractSubspace_insertBits _ _ _).symm
      _ = extractSubspace (insertBits s₂.val a₁.val A) A := by rw [hbits]
      _ = s₂.val := extractSubspace_insertBits _ _ _
  · rintro rfl
    ext ⟨⟨j, hj_lt⟩, hj_not_wire⟩
    have hj_not : j ∉ A := by
      intro hmem
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
      exact hj_not_wire ⟨⟨i, hi⟩, rfl⟩
    simp only [Cslib.Quantum.splitEquiv_apply_snd, finPowTwoEquiv_apply,
      insertBitsEquiv_apply_val]
    rw [testBit_insertBits_of_not_mem hA.1 hj_not, testBit_insertBits_of_not_mem hA.1 hj_not]

/-! ### Single-qubit specialization (`A = [p]`) -/

/-- Valid active qubit list for a single qubit `p < n`. -/
lemma validActiveQubits_singleton {n p : ℕ} (hp : p < n) : ValidActiveQubits n [p] :=
  ⟨List.pairwise_singleton _ _, fun q hq ↦ by simpa [List.mem_singleton.mp hq] using hp⟩

/-- Single-qubit specialization of `insertBitsEquiv` with explicit `Fin (2 ^ (n - 1)) × Fin 2`
domain. -/
def singleQubitEquiv (n a : ℕ) (ha : a < n) : Fin (2 ^ (n - 1)) × Fin 2 ≃ Fin (2 ^ n) :=
  insertBitsEquiv n [a] (validActiveQubits_singleton ha)

@[simp]
lemma singleQubitEquiv_apply_val {n a : ℕ} (ha : a < n)
    (s : Fin (2 ^ (n - 1))) (b : Fin 2) :
    (singleQubitEquiv n a ha (s, b)).val = insertBits s.val b.val [a] := by
  rfl

lemma singleQubitEquiv_eq {n a : ℕ} (ha : a < n)
    (s : Fin (2 ^ (n - 1))) (b : Fin 2) :
    singleQubitEquiv n a ha (s, b) =
      insertBitsEquiv n [a] (validActiveQubits_singleton ha) (s, b) := by
  rfl

lemma testBit_singleQubitEquiv {n a : ℕ} (ha : a < n)
    (s : Fin (2 ^ (n - 1))) (b : Fin 2) :
    (singleQubitEquiv n a ha (s, b)).val.testBit a = b.val.testBit 0 :=
  testBit_insertBits_of_mem (List.pairwise_singleton _ _) 0 (by simp)

/-- Closed arithmetic formula for `insertBits s 0 [p]`. -/
theorem insertBits_single_zero (s p : ℕ) :
    insertBits s 0 [p] = 2 * (s / 2 ^ p) * 2 ^ p + s % 2 ^ p := by
  simp [insertBits, insertBitsAux, insertBitAt_eq_arith]

/-- Closed arithmetic formula for `insertBits s 1 [p]`, matching Algorithms 2 and 3
(`i₁ = i₀ + 2^a`, `main.tex:418, 493, 499`). -/
theorem insertBits_single_one (s p : ℕ) :
    insertBits s 1 [p] = insertBits s 0 [p] + 2 ^ p := by
  simp only [insertBits, insertBitsAux, insertBitAt_eq_arith]
  have h0 : Nat.testBit 0 0 = false := by decide
  have h1 : Nat.testBit 1 0 = true := by decide
  rw [h0, h1]
  simp only [Bool.toNat_false, add_zero, Bool.toNat_true]
  ring

/-- `insertBits s b [p]` for `b < 2` equals `insertBits s 0 [p] + b * 2 ^ p`. -/
theorem insertBits_single_bit (s p : ℕ) {b : ℕ} (hb : b < 2) :
    insertBits s b [p] = insertBits s 0 [p] + b * 2 ^ p := by
  interval_cases b
  · simp
  · simpa using insertBits_single_one s p

/-- Bit `p` of `insertBits s 0 [p]` is `false`. -/
lemma testBit_insertBits_single_zero (s p : ℕ) : (insertBits s 0 [p]).testBit p = false := by
  simpa using testBit_insertBits_of_mem (s := s) (a := 0) (A := [p])
    (List.pairwise_singleton _ _) 0 (by simp)

/-- Bit `p` of `insertBits s 1 [p]` is `true`. -/
lemma testBit_insertBits_single_one (s p : ℕ) : (insertBits s 1 [p]).testBit p = true := by
  simpa using testBit_insertBits_of_mem (s := s) (a := 1) (A := [p])
    (List.pairwise_singleton _ _) 0 (by simp)

/-- `insertBits s₁ 0 [p]` and `insertBits s₂ 1 [p]` can never be equal because they differ at
bit position `p`. -/
theorem insertBits_single_zero_ne_one (s₁ s₂ p : ℕ) :
    insertBits s₁ 0 [p] ≠ insertBits s₂ 1 [p] := by
  intro h
  have h0 := testBit_insertBits_single_zero s₁ p
  have h1 := testBit_insertBits_single_one s₂ p
  rw [h, h1] at h0
  exact Bool.noConfusion h0

/-- Strict monotonicity of `s ↦ insertBits s 0 [p]`. -/
theorem insertBits_single_zero_lt_iff (s₁ s₂ p : ℕ) :
    insertBits s₁ 0 [p] < insertBits s₂ 0 [p] ↔ s₁ < s₂ := by
  rw [insertBits_single_zero, insertBits_single_zero]
  set B := 2 ^ p
  have hB : 0 < B := by positivity
  have h1 : B * (s₁ / B) + s₁ % B = s₁ := Nat.div_add_mod s₁ B
  have h2 : B * (s₂ / B) + s₂ % B = s₂ := Nat.div_add_mod s₂ B
  have hm1 : s₁ % B < B := Nat.mod_lt s₁ hB
  have hm2 : s₂ % B < B := Nat.mod_lt s₂ hB
  constructor <;> intro h
  · rcases lt_trichotomy (s₁ / B) (s₂ / B) with hlt | heq | hgt
    · have hstep : B * (s₁ / B) + B ≤ B * (s₂ / B) := by
        simpa [Nat.mul_add] using Nat.mul_le_mul_left B hlt
      omega
    · rw [heq] at h h1; omega
    · have hstep : B * (s₂ / B) + B ≤ B * (s₁ / B) := by
        simpa [Nat.mul_add] using Nat.mul_le_mul_left B hgt
      have hmul1 : 2 * (s₁ / B) * B = 2 * (B * (s₁ / B)) := by ring
      have hmul2 : 2 * (s₂ / B) * B = 2 * (B * (s₂ / B)) := by ring
      omega
  · rcases lt_trichotomy (s₁ / B) (s₂ / B) with hlt | heq | hgt
    · have hstep : B * (s₁ / B) + B ≤ B * (s₂ / B) := by
        simpa [Nat.mul_add] using Nat.mul_le_mul_left B hlt
      have hmul1 : 2 * (s₁ / B) * B = 2 * (B * (s₁ / B)) := by ring
      have hmul2 : 2 * (s₂ / B) * B = 2 * (B * (s₂ / B)) := by ring
      omega
    · rw [heq] at h1 ⊢; omega
    · have hstep : B * (s₂ / B) + B ≤ B * (s₁ / B) := by
        simpa [Nat.mul_add] using Nat.mul_le_mul_left B hgt
      omega

/-- Monotonicity of `s ↦ insertBits s 0 [p]`. -/
theorem insertBits_single_zero_le_iff (s₁ s₂ p : ℕ) :
    insertBits s₁ 0 [p] ≤ insertBits s₂ 0 [p] ↔ s₁ ≤ s₂ := by
  rw [← not_lt, ← not_lt, insertBits_single_zero_lt_iff]

/-- Monotonicity of `s ↦ insertBits s 1 [p]`. -/
theorem insertBits_single_one_le_iff (s₁ s₂ p : ℕ) :
    insertBits s₁ 1 [p] ≤ insertBits s₂ 1 [p] ↔ s₁ ≤ s₂ := by
  rw [insertBits_single_one, insertBits_single_one, Nat.add_le_add_iff_right,
    insertBits_single_zero_le_iff]

/-- XOR toggling bit `p` maps `insertBits s 0 [p]` to `insertBits s 1 [p]` and vice versa. -/
theorem insertBits_single_xor_zero (s p : ℕ) :
    (insertBits s 0 [p]) ^^^ (2 ^ p) = insertBits s 1 [p] := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  have h0 : insertBits s 0 [p] = insertBitAt s p false := by
    simp [insertBits, insertBitsAux]
  have h1 : insertBits s 1 [p] = insertBitAt s p true := by
    simp [insertBits, insertBitsAux]
  rw [h0, h1, testBit_insertBitAt, testBit_insertBitAt]
  by_cases hlt : j < p
  · have hne : p ≠ j := by omega
    simp [hlt, hne]
  · by_cases heq : j = p
    · subst heq; simp
    · have hne : p ≠ j := Ne.symm heq
      simp [hlt, heq, hne]

/-- XOR toggling bit `p` maps `insertBits s 1 [p]` back to `insertBits s 0 [p]`. -/
theorem insertBits_single_xor_one (s p : ℕ) :
    (insertBits s 1 [p]) ^^^ (2 ^ p) = insertBits s 0 [p] := by
  rw [← insertBits_single_xor_zero, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-- Exact characterization of the Subcase A branch condition `t_{i₀} > t_{j₁}` in Algorithm 3
(`alg:SingleQubitMultiTile`, `main.tex:509`):
`insertBits ti 0 [a'] > insertBits tj 1 [a'] ↔ ti / 2 ^ a' > tj / 2 ^ a'`. -/
theorem insertBits_single_zero_gt_one_iff (ti tj a' : ℕ) :
    insertBits ti 0 [a'] > insertBits tj 1 [a'] ↔ ti / 2 ^ a' > tj / 2 ^ a' := by
  rw [insertBits_single_one, insertBits_single_zero, insertBits_single_zero]
  set B := 2 ^ a'
  have hB : 0 < B := by positivity
  have hm1 : ti % B < B := Nat.mod_lt ti hB
  have hm2 : tj % B < B := Nat.mod_lt tj hB
  have hmul1 : 2 * (ti / B) * B = 2 * ((ti / B) * B) := by ring
  have hmul2 : 2 * (tj / B) * B = 2 * ((tj / B) * B) := by ring
  constructor <;> intro h
  · by_contra hle
    push Not at hle
    have hmul : (ti / B) * B ≤ (tj / B) * B := Nat.mul_le_mul_right B hle
    omega
  · have hmul : (tj / B) * B + B ≤ (ti / B) * B := by
      simpa [Nat.add_mul] using Nat.mul_le_mul_right B h
    omega

/-- Sufficient condition for Subcase A: `tj + 2 ^ a' ≤ ti` always implies
`insertBits ti 0 [a'] > insertBits tj 1 [a']`. -/
theorem insertBits_single_zero_gt_one_of_add_le {ti tj a' : ℕ} (h : tj + 2 ^ a' ≤ ti) :
    insertBits ti 0 [a'] > insertBits tj 1 [a'] := by
  rw [insertBits_single_zero_gt_one_iff]
  have hpos : 0 < 2 ^ a' := by positivity
  have hdiv : (tj + 2 ^ a') / 2 ^ a' = tj / 2 ^ a' + 1 := Nat.add_div_right tj hpos
  have hmono : (tj + 2 ^ a') / 2 ^ a' ≤ ti / 2 ^ a' := Nat.div_le_div_right h
  omega

/-- Formalization Note counterexample (`main.tex:470-471`):
the prose explanation of the cross-tile branch states that `t_i < t_j + 2^{a'}` implies
`t_{j₁} > t_{i₀}`. For `a' = 1`, `t_j = 1`, `t_i = 2`, we have `t_j ≤ t_i` and
`t_i < t_j + 2^{a'}` (`2 < 3`), yet `t_{i₀} = 4 > 3 = t_{j₁}` (Subcase A). -/
theorem crossTile_prose_lt_counterexample :
    ∃ a' tj ti : ℕ, tj ≤ ti ∧ ti < tj + 2 ^ a' ∧
      insertBits ti 0 [a'] > insertBits tj 1 [a'] := by
  refine ⟨1, 1, 2, by omega, by norm_num, ?_⟩
  rw [insertBits_single_zero_gt_one_iff]
  norm_num

/-- Formalization Note boundary witness (`main.tex:470-471`):
the prose dichotomy `t_i > t_j + 2^{a'}` vs `t_i < t_j + 2^{a'}` omits the equality case
`t_i = t_j + 2^{a'}`, which in fact always falls into Subcase A (`t_{i₀} > t_{j₁}`), e.g.
at `a' = 0`, `t_j = 0`, `t_i = 1`. -/
theorem crossTile_prose_eq_counterexample :
    ∃ a' tj ti : ℕ, tj ≤ ti ∧ ti = tj + 2 ^ a' ∧
      insertBits ti 0 [a'] > insertBits tj 1 [a'] := by
  refine ⟨0, 0, 1, by omega, by norm_num, ?_⟩
  rw [insertBits_single_zero_gt_one_iff]
  norm_num

end Papers.arxiv_2604_15765

end
