module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris J Mitchell, Peter R Wild, "Negative
   Avoiding Sequences", arXiv:2603.25286, https://arxiv.org/abs/2603.25286. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Data.ZMod.Basic
public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.Eulerian
public import PaperLib.Combinatorics.Digraph.Subgraph
public import PaperLib.Combinatorics.Words.DeBruijn

/-!
# Negative Avoiding Sequences and de Bruijn Digraph Subgraphs

This module formalizes the foundational sequence and graph definitions of Mitchell and Wild,
*Negative Avoiding Sequences* (`arXiv:2603.25286`, Sections 1 and 3.1–3.2):

1. **Periodic $n$-window sequences and Negative Avoiding Sequences ($\mathcal{NAS}_k(n)$)**:
   sliding-window factors `window S n i`, periodic cycles `cycleSeq` / `listCycleSeq`, tuple-length
   reindexing `tupleCast`, `IsWindowSeq`, `IsSelfNegative`, `IsNAS`, `nasBound`, `IsMaximalNAS`,
   and `ExistsMaximalNAS`.
2. **De Bruijn digraph $B_k(m)$ over $\mathbb{Z}_k$ and antinegative Eulerian subgraphs**:
   `deBruijnDigraphZMod k m` on `Fin m → ZMod k` (isomorphic to `deBruijnDigraph (ZMod k) m` via
   `deBruijnDigraphZMod_iso`), edge-tuple maps `edgeSrc`, `edgeTgt`, `edgeLabel`, `edgeSetOf`,
   `subgraphOfEdges`, `IsAntinegative`, `IsEulerianSubgraph`, and `edgeCount`.

## Main declarations

- `Papers.«arxiv-2603.25286».window`, `Papers.«arxiv-2603.25286».cycleSeq`,
  `Papers.«arxiv-2603.25286».listCycleSeq`, `Papers.«arxiv-2603.25286».tupleCast`
- `Papers.«arxiv-2603.25286».IsWindowSeq`, `Papers.«arxiv-2603.25286».IsSelfNegative`,
  `Papers.«arxiv-2603.25286».IsNAS`, `Papers.«arxiv-2603.25286».nasBound`,
  `Papers.«arxiv-2603.25286».IsMaximalNAS`, `Papers.«arxiv-2603.25286».ExistsMaximalNAS`
- `Papers.«arxiv-2603.25286».deBruijnDigraphZMod`,
  `Papers.«arxiv-2603.25286».deBruijnDigraphZMod_iso`,
  `Papers.«arxiv-2603.25286».edgeSrc`, `Papers.«arxiv-2603.25286».edgeTgt`,
  `Papers.«arxiv-2603.25286».edgeLabel`, `Papers.«arxiv-2603.25286».edgeSetOf`,
  `Papers.«arxiv-2603.25286».subgraphOfEdges`, `Papers.«arxiv-2603.25286».IsAntinegative`,
  `Papers.«arxiv-2603.25286».IsEulerianSubgraph`, `Papers.«arxiv-2603.25286».edgeCount`

## Source correspondence

- `NAS_combined_260423_w_bbl.tex`:
  - Section 1 (`\label{section:introduction}`): `window`, `cycleSeq`, `listCycleSeq`,
    `IsWindowSeq`, `IsSelfNegative`, `IsNAS`, `IsNAS.not_isSelfNegative`.
  - Section 3.1: `deBruijnDigraphZMod`, `deBruijnDigraphZMod_iso`, `edgeSrc`, `edgeTgt`,
    `edgeLabel`, `IsEulerianSubgraph`.
  - Section 3.2 (`\label{definition:antinegative}`): `IsAntinegative`, `edgeSetOf`,
    `subgraphOfEdges`, `edgeCount`.
  - Section 4: `nasBound`, `IsMaximalNAS`, `ExistsMaximalNAS`, `IsNAS.neg`.
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_2603_25286

section SequencesAndNAS

/-- The contiguous length-`n` factor `s_n(i) = (S(i), S(i + 1), ..., S(i + n - 1))` of a sequence
`S : ℕ → ZMod k` starting at position `i`. -/
def window {k : ℕ} (S : ℕ → ZMod k) (n i : ℕ) : Fin n → ZMod k :=
  fun j ↦ S (i + j.1)

/-- Definitional unfolding of `window`. -/
lemma window_def {k : ℕ} (S : ℕ → ZMod k) (n i : ℕ) :
    window S n i = fun j ↦ S (i + j.1) := rfl

/-- Coordinate evaluation of `window S n i`. -/
@[simp, grind =]
theorem window_apply {k : ℕ} (S : ℕ → ZMod k) (n i : ℕ) (j : Fin n) :
    window S n i j = S (i + j.1) := rfl

/-- Pointwise negation of `S` negates every sliding window. -/
@[simp]
theorem window_neg {k : ℕ} (S : ℕ → ZMod k) (n i : ℕ) :
    window (fun t ↦ -S t) n i = -window S n i := rfl

/-- Periodicity of `S` translates into periodicity of `window S n`. -/
theorem window_periodic {k m : ℕ} {S : ℕ → ZMod k} (hS : Function.Periodic S m) (n i : ℕ) :
    window S n (i + m) = window S n i := by
  ext j
  rw [window_apply, window_apply, Nat.add_right_comm i m j.1, hS (i + j.1)]

/-- Shifting a window by a multiple of the period leaves it unchanged. -/
theorem window_add_mul {k m : ℕ} {S : ℕ → ZMod k} (hS : Function.Periodic S m) (n i q : ℕ) :
    window S n (i + q * m) = window S n i := by
  ext j
  rw [window_apply, window_apply, Nat.add_right_comm i (q * m) j.1]
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.succ_mul, ← Nat.add_assoc, hS, ih]

/-- Reducing the starting index modulo `m` leaves `window S n` unchanged for `m`-periodic `S`. -/
theorem window_mod {k m : ℕ} {S : ℕ → ZMod k} (hS : Function.Periodic S m) (n i : ℕ) :
    window S n (i % m) = window S n i := by
  conv_rhs => rw [← Nat.mod_add_div i m, Nat.mul_comm]
  exact (window_add_mul hS n (i % m) (i / m)).symm

/-- Reindexing a tuple along an equality of lengths `m₁ = m₂`. -/
def tupleCast {k m₁ m₂ : ℕ} (h : m₁ = m₂) (a : Fin m₁ → ZMod k) : Fin m₂ → ZMod k :=
  fun i ↦ a (i.cast h.symm)

@[simp]
theorem tupleCast_rfl {k m : ℕ} (a : Fin m → ZMod k) : tupleCast rfl a = a := rfl

@[simp, grind =]
theorem tupleCast_apply {k m₁ m₂ : ℕ} (h : m₁ = m₂) (a : Fin m₁ → ZMod k) (i : Fin m₂) :
    tupleCast h a i = a (i.cast h.symm) := rfl

@[simp]
theorem tupleCast_neg {k m₁ m₂ : ℕ} (h : m₁ = m₂) (a : Fin m₁ → ZMod k) :
    tupleCast h (-a) = -tupleCast h a := rfl

@[simp]
theorem tupleCast_tupleCast {k m₁ m₂ m₃ : ℕ} (h₁ : m₁ = m₂) (h₂ : m₂ = m₃)
    (a : Fin m₁ → ZMod k) :
    tupleCast h₂ (tupleCast h₁ a) = tupleCast (h₁.trans h₂) a := rfl

/-- Bundled equivalence `(Fin m₁ → ZMod k) ≃ (Fin m₂ → ZMod k)` from `h : m₁ = m₂`. -/
def tupleCastEquiv (k : ℕ) {m₁ m₂ : ℕ} (h : m₁ = m₂) :
    (Fin m₁ → ZMod k) ≃ (Fin m₂ → ZMod k) where
  toFun := tupleCast h
  invFun := tupleCast h.symm
  left_inv a := by simp
  right_inv a := by simp

/-- The infinite periodic sequence `[c_0, c_1, ..., c_{m-1}]` generated by a tuple
`c : Fin m → ZMod k` (defaulting to `0` if `m = 0`). -/
def cycleSeq {k m : ℕ} (c : Fin m → ZMod k) : ℕ → ZMod k :=
  fun i ↦ if hm : 0 < m then c ⟨i % m, Nat.mod_lt i hm⟩ else 0

/-- Evaluation of `cycleSeq c` when `0 < m`. -/
@[simp]
theorem cycleSeq_of_pos {k m : ℕ} (hm : 0 < m) (c : Fin m → ZMod k) (i : ℕ) :
    cycleSeq c i = c ⟨i % m, Nat.mod_lt i hm⟩ := by
  simp [cycleSeq, hm]

/-- `cycleSeq c` is periodic with period `m`. -/
theorem periodic_cycleSeq {k m : ℕ} (c : Fin m → ZMod k) : Function.Periodic (cycleSeq c) m := by
  intro i
  by_cases hm : 0 < m
  · simp [cycleSeq_of_pos hm, Nat.add_mod_right]
  · simp [cycleSeq, hm]

/-- The infinite periodic sequence `[l_0, ..., l_{m-1}]` generated by a list `l : List (ZMod k)`. -/
def listCycleSeq {k : ℕ} (l : List (ZMod k)) : ℕ → ZMod k :=
  cycleSeq fun i : Fin l.length ↦ l[i.1]'i.2

/-- Evaluation of `listCycleSeq l` on a nonempty list `l`. -/
@[simp]
theorem listCycleSeq_of_ne_nil {k : ℕ} {l : List (ZMod k)} (hl : l ≠ []) (i : ℕ) :
    listCycleSeq l i = l[i % l.length]'(Nat.mod_lt i (List.length_pos_of_ne_nil hl)) := by
  simp [listCycleSeq, cycleSeq_of_pos (List.length_pos_of_ne_nil hl)]

/-- `listCycleSeq l` is periodic with period `l.length`. -/
theorem periodic_listCycleSeq {k : ℕ} (l : List (ZMod k)) :
    Function.Periodic (listCycleSeq l) l.length :=
  periodic_cycleSeq _

/-- A `k`-ary `n`-window sequence of period `m`: a periodic sequence `S : ℕ → ZMod k` of positive
period `m` in which no `n`-tuple occurs more than once in a period (`window S n i = window S n j`
implies `i ≡ j [MOD m]`). -/
def IsWindowSeq (k n m : ℕ) (S : ℕ → ZMod k) : Prop :=
  0 < m ∧ Function.Periodic S m ∧ ∀ i j : ℕ, window S n i = window S n j → i ≡ j [MOD m]

/-- Definitional unfolding of `IsWindowSeq`. -/
lemma isWindowSeq_def (k n m : ℕ) (S : ℕ → ZMod k) :
    IsWindowSeq k n m S =
      (0 < m ∧ Function.Periodic S m ∧
        ∀ i j : ℕ, window S n i = window S n j → i ≡ j [MOD m]) := rfl

/-- Characterization of `IsWindowSeq k n m S`. -/
@[grind =]
theorem isWindowSeq_iff {k n m : ℕ} {S : ℕ → ZMod k} :
    IsWindowSeq k n m S ↔
      0 < m ∧ Function.Periodic S m ∧
        ∀ i j : ℕ, window S n i = window S n j → i ≡ j [MOD m] := Iff.rfl

/-- An `n`-tuple `a : Fin n → ZMod k` is self-negative if `a = -a`. -/
def IsSelfNegative {k n : ℕ} (a : Fin n → ZMod k) : Prop :=
  a = -a

/-- Definitional unfolding of `IsSelfNegative`. -/
lemma isSelfNegative_def {k n : ℕ} (a : Fin n → ZMod k) : IsSelfNegative a = (a = -a) := rfl

/-- Characterization of `IsSelfNegative a`. -/
@[simp, grind =]
theorem isSelfNegative_iff {k n : ℕ} {a : Fin n → ZMod k} : IsSelfNegative a ↔ a = -a := Iff.rfl

/-- A `k`-ary Negative Avoiding Sequence ($\mathcal{NAS}_k(n)$) of span `n` and period `m`: an
`n`-window sequence `S` such that whenever an `n`-tuple `a` occurs in `S`, `-a` does not occur. -/
def IsNAS (k n m : ℕ) (S : ℕ → ZMod k) : Prop :=
  IsWindowSeq k n m S ∧ ∀ i j : ℕ, window S n i ≠ -window S n j

/-- Definitional unfolding of `IsNAS`. -/
lemma isNAS_def (k n m : ℕ) (S : ℕ → ZMod k) :
    IsNAS k n m S =
      (IsWindowSeq k n m S ∧ ∀ i j : ℕ, window S n i ≠ -window S n j) := rfl

/-- Characterization of `IsNAS` in terms of occurring `n`-tuples and their negatives. -/
theorem isNAS_iff_not_occurs_neg {k n m : ℕ} {S : ℕ → ZMod k} :
    IsNAS k n m S ↔
      IsWindowSeq k n m S ∧
        ∀ a : Fin n → ZMod k, (∃ i : ℕ, window S n i = a) → ¬ ∃ j : ℕ, window S n j = -a := by
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro h a ⟨i, rfl⟩ ⟨j, hj⟩
    exact h j i hj
  · intro h i j hij
    exact h (window S n j) ⟨j, rfl⟩ ⟨i, hij⟩

/-- No self-negative `n`-tuple can occur in a Negative Avoiding Sequence. -/
theorem IsNAS.not_isSelfNegative {k n m : ℕ} {S : ℕ → ZMod k} (hS : IsNAS k n m S) (i : ℕ) :
    ¬ IsSelfNegative (window S n i) :=
  fun hself ↦ hS.2 i i hself

/-- Pointwise negation preserves the Negative Avoiding Sequence property and period. -/
theorem IsNAS.neg {k n m : ℕ} {S : ℕ → ZMod k} (hS : IsNAS k n m S) :
    IsNAS k n m (fun i ↦ -S i) := by
  refine ⟨⟨hS.1.1, fun i ↦ by simp [hS.1.2.1 i], fun i j hij ↦ ?_⟩, fun i j hij ↦ ?_⟩
  · apply hS.1.2.2 i j
    exact neg_injective (by simpa [window_neg] using hij)
  · simp only [window_neg, neg_neg] at hij
    exact hS.2 j i hij.symm

/-- The upper bound `(k ^ n - 1) / 2` (for odd `k`) or `(k ^ n - 2 ^ n) / 2` (for even `k`) on
the period of a `k`-ary Negative Avoiding Sequence of span `n`. -/
def nasBound (k n : ℕ) : ℕ :=
  (k ^ n - (if Odd k then 1 else 2 ^ n)) / 2

/-- Definitional unfolding of `nasBound`. -/
lemma nasBound_def (k n : ℕ) :
    nasBound k n = (k ^ n - (if Odd k then 1 else 2 ^ n)) / 2 := rfl

/-- Evaluation of `nasBound` when `k` is odd. -/
@[simp]
theorem nasBound_of_odd {k : ℕ} (hk : Odd k) (n : ℕ) : nasBound k n = (k ^ n - 1) / 2 := by
  simp [nasBound, hk]

/-- Evaluation of `nasBound` when `k` is even. -/
@[simp]
theorem nasBound_of_even {k : ℕ} (hk : Even k) (n : ℕ) :
    nasBound k n = (k ^ n - 2 ^ n) / 2 := by
  simp [nasBound, Nat.not_odd_iff_even.mpr hk]

/-- A Negative Avoiding Sequence `S` of span `n` and period `m` is maximal if `m = nasBound k n`. -/
def IsMaximalNAS (k n m : ℕ) (S : ℕ → ZMod k) : Prop :=
  IsNAS k n m S ∧ m = nasBound k n

/-- Definitional unfolding of `IsMaximalNAS`. -/
lemma isMaximalNAS_def (k n m : ℕ) (S : ℕ → ZMod k) :
    IsMaximalNAS k n m S = (IsNAS k n m S ∧ m = nasBound k n) := rfl

/-- Existence of a maximal `k`-ary Negative Avoiding Sequence of span `n`. -/
def ExistsMaximalNAS (k n : ℕ) : Prop :=
  ∃ m : ℕ, ∃ S : ℕ → ZMod k, IsMaximalNAS k n m S

/-- Definitional unfolding of `ExistsMaximalNAS`. -/
lemma existsMaximalNAS_def (k n : ℕ) :
    ExistsMaximalNAS k n = ∃ m : ℕ, ∃ S : ℕ → ZMod k, IsMaximalNAS k n m S := rfl

end SequencesAndNAS

section DeBruijnDigraphZMod

/-- The order-`m` de Bruijn digraph `B_k(m)` with vertex set `Fin m → ZMod k`, transported from
`deBruijnDigraph (ZMod k) m` along `DeBruijnVertex.equivTuple (ZMod k) m`. -/
def deBruijnDigraphZMod (k m : ℕ) : Digraph (Fin m → ZMod k) :=
  Digraph.mapEquiv (deBruijnDigraph (ZMod k) m) (DeBruijnVertex.equivTuple (ZMod k) m)

/-- Definitional unfolding of `deBruijnDigraphZMod`. -/
lemma deBruijnDigraphZMod_def (k m : ℕ) :
    deBruijnDigraphZMod k m =
      Digraph.mapEquiv (deBruijnDigraph (ZMod k) m) (DeBruijnVertex.equivTuple (ZMod k) m) := rfl

/-- Canonical digraph isomorphism between `deBruijnDigraph (ZMod k) m` and
`deBruijnDigraphZMod k m`. -/
def deBruijnDigraphZMod_iso (k m : ℕ) :
    (deBruijnDigraph (ZMod k) m).Iso (deBruijnDigraphZMod k m) :=
  Digraph.isoMapEquiv (deBruijnDigraph (ZMod k) m) (DeBruijnVertex.equivTuple (ZMod k) m)

/-- Coordinate shift characterization of adjacency in `deBruijnDigraphZMod k m` for `m ≥ 1`:
`(x, y)` is an edge iff `y i = x (i + 1)` for all `0 ≤ i < m - 1`. -/
theorem deBruijnDigraphZMod_adj_iff {k m : ℕ} (hm : 1 ≤ m) {x y : Fin m → ZMod k} :
    (deBruijnDigraphZMod k m).Adj x y ↔
      ∀ (i : ℕ) (hi : i + 1 < m), y ⟨i, by omega⟩ = x ⟨i + 1, hi⟩ := by
  rw [deBruijnDigraphZMod, Digraph.mapEquiv_adj, deBruijnDigraph_adj,
    deBruijnAdj_iff_drop_eq_take hm]
  simp only [DeBruijnVertex.equivTuple_symm_apply, DeBruijnVertex.val_mk]
  constructor
  · intro heq i hi
    have hget := congrArg (fun l : List (ZMod k) ↦ l[i]?) heq
    have hi₁ : i < ((List.ofFn x).drop 1).length := by simp; omega
    have hi₂ : i < ((List.ofFn y).take (m - 1)).length := by simp; omega
    rw [List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂, Option.some.injEq,
      List.getElem_drop, List.getElem_take, List.getElem_ofFn, List.getElem_ofFn] at hget
    simpa only [Nat.add_comm 1 i] using hget.symm
  · intro hcoord
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    simp only [List.length_drop, List.length_ofFn] at hi₁
    rw [List.getElem_drop, List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]
    simpa only [Nat.add_comm 1 i] using (hcoord i (by omega)).symm

/-- For `m = 1`, `deBruijnDigraphZMod k 1` is the complete digraph `⊤` on `Fin 1 → ZMod k`. -/
@[simp]
theorem deBruijnDigraphZMod_one_adj (k : ℕ) (x y : Fin 1 → ZMod k) :
    (deBruijnDigraphZMod k 1).Adj x y := by
  rw [deBruijnDigraphZMod_adj_iff le_rfl]
  intro i hi
  omega

/-- Source vertex `(e_0, ..., e_{m-1})` of an edge label `e : Fin (m + 1) → ZMod k` in `B_k(m)`. -/
def edgeSrc {k m : ℕ} (e : Fin (m + 1) → ZMod k) : Fin m → ZMod k :=
  Fin.init e

/-- Target vertex `(e_1, ..., e_m)` of an edge label `e : Fin (m + 1) → ZMod k` in `B_k(m)`. -/
def edgeTgt {k m : ℕ} (e : Fin (m + 1) → ZMod k) : Fin m → ZMod k :=
  Fin.tail e

@[simp, grind =]
theorem edgeSrc_apply {k m : ℕ} (e : Fin (m + 1) → ZMod k) (i : Fin m) :
    edgeSrc e i = e i.castSucc := rfl

@[simp, grind =]
theorem edgeTgt_apply {k m : ℕ} (e : Fin (m + 1) → ZMod k) (i : Fin m) :
    edgeTgt e i = e i.succ := rfl

@[simp]
theorem edgeSrc_neg {k m : ℕ} (e : Fin (m + 1) → ZMod k) : edgeSrc (-e) = -edgeSrc e := rfl

@[simp]
theorem edgeTgt_neg {k m : ℕ} (e : Fin (m + 1) → ZMod k) : edgeTgt (-e) = -edgeTgt e := rfl

/-- Every `(m + 1)`-tuple `e` defines a valid directed edge `(edgeSrc e, edgeTgt e)` in
`deBruijnDigraphZMod k m` when `1 ≤ m`. -/
theorem deBruijnDigraphZMod_adj_edgeSrc_edgeTgt {k m : ℕ} (hm : 1 ≤ m)
    (e : Fin (m + 1) → ZMod k) :
    (deBruijnDigraphZMod k m).Adj (edgeSrc e) (edgeTgt e) := by
  rw [deBruijnDigraphZMod_adj_iff hm]
  intro i hi
  rfl

/-- The `(m + 1)`-tuple `(x_0, ..., x_{m-1}, y_{m-1})` labeling an edge `(x, y)` in `B_k(m)` for
`1 ≤ m`. -/
def edgeLabel {k m : ℕ} (hm : 1 ≤ m) (x y : Fin m → ZMod k) : Fin (m + 1) → ZMod k :=
  Fin.snoc x (y ⟨m - 1, by omega⟩)

/-- Definitional unfolding of `edgeLabel`. -/
lemma edgeLabel_def {k m : ℕ} (hm : 1 ≤ m) (x y : Fin m → ZMod k) :
    edgeLabel hm x y = Fin.snoc x (y ⟨m - 1, by omega⟩) := rfl

@[simp]
theorem edgeSrc_edgeLabel {k m : ℕ} (hm : 1 ≤ m) (x y : Fin m → ZMod k) :
    edgeSrc (edgeLabel hm x y) = x := by
  ext i
  simp [edgeSrc, edgeLabel]

@[simp]
theorem edgeTgt_edgeLabel {k m : ℕ} (hm : 1 ≤ m) {x y : Fin m → ZMod k}
    (hadj : (deBruijnDigraphZMod k m).Adj x y) :
    edgeTgt (edgeLabel hm x y) = y := by
  rw [deBruijnDigraphZMod_adj_iff hm] at hadj
  ext ⟨i, hi⟩
  simp only [edgeTgt_apply, edgeLabel]
  by_cases hlt : i + 1 < m
  · have hsucc : (⟨i, hi⟩ : Fin m).succ = (⟨i + 1, hlt⟩ : Fin m).castSucc := rfl
    rw [hsucc, Fin.snoc_castSucc, hadj i hlt]
  · have hlast : (⟨i, hi⟩ : Fin m).succ = Fin.last m := by
      ext
      simp only [Fin.val_succ, Fin.val_last]
      omega
    have him : i = m - 1 := by omega
    rw [hlast, Fin.snoc_last]
    congr 1
    exact Fin.ext him.symm

@[simp]
theorem edgeLabel_edgeSrc_edgeTgt {k m : ℕ} (hm : 1 ≤ m) (e : Fin (m + 1) → ZMod k) :
    edgeLabel hm (edgeSrc e) (edgeTgt e) = e := by
  ext ⟨i, hi⟩
  by_cases hlt : i < m
  · have hcast : (⟨i, hi⟩ : Fin (m + 1)) = (⟨i, hlt⟩ : Fin m).castSucc := rfl
    simp only [edgeLabel, edgeSrc]
    rw [hcast, Fin.snoc_castSucc]
    rfl
  · have hlast : (⟨i, hi⟩ : Fin (m + 1)) = Fin.last m := by
      ext
      simp only [Fin.val_last]
      omega
    simp only [edgeLabel, edgeTgt]
    rw [hlast, Fin.snoc_last]
    dsimp only [Fin.tail]
    congr 1
    ext
    simp only [Fin.val_succ, Fin.val_last]
    omega

/-- The set of `(m + 1)`-tuple edge labels of a subdigraph `T` of `deBruijnDigraphZMod k m`. -/
def edgeSetOf {k m : ℕ} (T : (deBruijnDigraphZMod k m).Subgraph) : Set (Fin (m + 1) → ZMod k) :=
  { e | T.Adj (edgeSrc e) (edgeTgt e) }

/-- Membership characterization of `edgeSetOf`. -/
@[simp, grind =]
theorem mem_edgeSetOf_iff {k m : ℕ} {T : (deBruijnDigraphZMod k m).Subgraph}
    {e : Fin (m + 1) → ZMod k} :
    e ∈ edgeSetOf T ↔ T.Adj (edgeSrc e) (edgeTgt e) := Iff.rfl

/-- For `1 ≤ m`, `T.Adj x y` holds iff `(x, y)` is a de Bruijn edge whose label lies in
`edgeSetOf T`. -/
theorem adj_iff_mem_edgeSetOf {k m : ℕ} (hm : 1 ≤ m)
    {T : (deBruijnDigraphZMod k m).Subgraph} {x y : Fin m → ZMod k} :
    T.Adj x y ↔ (deBruijnDigraphZMod k m).Adj x y ∧ edgeLabel hm x y ∈ edgeSetOf T := by
  refine ⟨fun h ↦ ⟨T.adj_sub h, ?_⟩, fun ⟨hadj, hmem⟩ ↦ ?_⟩
  · simpa only [mem_edgeSetOf_iff, edgeSrc_edgeLabel, edgeTgt_edgeLabel hm (T.adj_sub h)] using h
  · simpa only [mem_edgeSetOf_iff, edgeSrc_edgeLabel, edgeTgt_edgeLabel hm hadj] using hmem

/-- The subdigraph of `deBruijnDigraphZMod k m` whose edges are labeled by `E` and whose vertices
are the endpoints of edges in `E`. -/
def subgraphOfEdges (k m : ℕ) (E : Set (Fin (m + 1) → ZMod k)) :
    (deBruijnDigraphZMod k m).Subgraph where
  verts := { v | ∃ e ∈ E, edgeSrc e = v ∨ edgeTgt e = v }
  Adj x y := (deBruijnDigraphZMod k m).Adj x y ∧ ∃ e ∈ E, edgeSrc e = x ∧ edgeTgt e = y
  adj_sub h := h.1
  head_vert := fun ⟨_, e, he, hx, _⟩ ↦ ⟨e, he, .inl hx⟩
  tail_vert := fun ⟨_, e, he, _, hy⟩ ↦ ⟨e, he, .inr hy⟩

/-- Adjacency in `subgraphOfEdges k m E` for `1 ≤ m`. -/
@[simp]
theorem subgraphOfEdges_adj_iff {k m : ℕ} (hm : 1 ≤ m) (E : Set (Fin (m + 1) → ZMod k))
    (x y : Fin m → ZMod k) :
    (subgraphOfEdges k m E).Adj x y ↔ ∃ e ∈ E, edgeSrc e = x ∧ edgeTgt e = y :=
  ⟨fun h ↦ h.2, fun ⟨e, he, hx, hy⟩ ↦
    ⟨hx ▸ hy ▸ deBruijnDigraphZMod_adj_edgeSrc_edgeTgt hm e, e, he, hx, hy⟩⟩

/-- For `1 ≤ m`, `edgeSetOf (subgraphOfEdges k m E) = E`. -/
@[simp]
theorem edgeSetOf_subgraphOfEdges {k m : ℕ} (hm : 1 ≤ m) (E : Set (Fin (m + 1) → ZMod k)) :
    edgeSetOf (subgraphOfEdges k m E) = E := by
  ext e
  rw [mem_edgeSetOf_iff, subgraphOfEdges_adj_iff hm]
  refine ⟨fun ⟨e', he', hx, hy⟩ ↦ ?_, fun he ↦ ⟨e, he, rfl, rfl⟩⟩
  have heq : e' = e := by
    rw [← edgeLabel_edgeSrc_edgeTgt hm e', hx, hy, edgeLabel_edgeSrc_edgeTgt hm e]
  rwa [← heq]

/-- `subgraphOfEdges` distributes over union of edge sets at the `spanningCoe` level. -/
theorem spanningCoe_subgraphOfEdges_union (k m : ℕ) (E₁ E₂ : Set (Fin (m + 1) → ZMod k)) :
    (subgraphOfEdges k m (E₁ ∪ E₂)).spanningCoe =
      (subgraphOfEdges k m E₁).spanningCoe ⊔ (subgraphOfEdges k m E₂).spanningCoe := by
  ext x y
  simp only [Digraph.Subgraph.spanningCoe_adj, Digraph.sup_adj, subgraphOfEdges, Set.mem_union]
  constructor
  · rintro ⟨hadj, e, he₁ | he₂, hx, hy⟩
    · exact .inl ⟨hadj, e, he₁, hx, hy⟩
    · exact .inr ⟨hadj, e, he₂, hx, hy⟩
  · rintro (⟨hadj, e, he, hx, hy⟩ | ⟨hadj, e, he, hx, hy⟩)
    · exact ⟨hadj, e, .inl he, hx, hy⟩
    · exact ⟨hadj, e, .inr he, hx, hy⟩

/-- Disjoint edge sets produce arc-disjoint spanning subdigraphs when `1 ≤ m`. -/
theorem disjoint_spanningCoe_subgraphOfEdges {k m : ℕ} (hm : 1 ≤ m)
    {E₁ E₂ : Set (Fin (m + 1) → ZMod k)} (hdisj : Disjoint E₁ E₂) :
    Disjoint (subgraphOfEdges k m E₁).spanningCoe (subgraphOfEdges k m E₂).spanningCoe := by
  rw [disjoint_iff]
  ext x y
  simp only [Digraph.inf_adj, Digraph.Subgraph.spanningCoe_adj, Digraph.bot_adj, iff_false,
    not_and]
  rintro ⟨_, e₁, he₁, hx₁, hy₁⟩ ⟨_, e₂, he₂, hx₂, hy₂⟩
  have heq : e₁ = e₂ := by
    rw [← edgeLabel_edgeSrc_edgeTgt hm e₁, hx₁, hy₁, ← hx₂, ← hy₂,
      edgeLabel_edgeSrc_edgeTgt hm e₂]
  exact Set.disjoint_left.mp hdisj he₁ (heq ▸ he₂)

/-- A subgraph `T` of `deBruijnDigraphZMod k m` is antinegative if whenever `(x, y)` is an edge
of `T`, `(-x, -y)` is not an edge of `T`. -/
def IsAntinegative {k m : ℕ} (T : (deBruijnDigraphZMod k m).Subgraph) : Prop :=
  ∀ x y : Fin m → ZMod k, T.Adj x y → ¬ T.Adj (-x) (-y)

/-- Definitional unfolding of `IsAntinegative`. -/
lemma isAntinegative_def {k m : ℕ} (T : (deBruijnDigraphZMod k m).Subgraph) :
    IsAntinegative T = ∀ x y : Fin m → ZMod k, T.Adj x y → ¬ T.Adj (-x) (-y) := rfl

/-- Characterization of `IsAntinegative T` in terms of `edgeSetOf T` for `1 ≤ m`. -/
theorem isAntinegative_iff_edgeSetOf {k m : ℕ} (hm : 1 ≤ m)
    {T : (deBruijnDigraphZMod k m).Subgraph} :
    IsAntinegative T ↔ ∀ e ∈ edgeSetOf T, -e ∉ edgeSetOf T := by
  refine ⟨fun h e he hneg ↦ ?_, fun h x y hxy hnxy ↦ ?_⟩
  · exact h (edgeSrc e) (edgeTgt e) he (by simpa [mem_edgeSetOf_iff] using hneg)
  · have he := (adj_iff_mem_edgeSetOf hm).mp hxy
    have hne := (adj_iff_mem_edgeSetOf hm).mp hnxy
    have hneg_lbl : -edgeLabel hm x y = edgeLabel hm (-x) (-y) := by
      rw [← edgeLabel_edgeSrc_edgeTgt hm (-edgeLabel hm x y)]
      simp [edgeSrc_edgeLabel, edgeTgt_edgeLabel hm he.1]
    exact h _ he.2 (hneg_lbl ▸ hne.2)

/-- A subdigraph `T` of `deBruijnDigraphZMod k m` is Eulerian if it is balanced
(`T.spanningCoe.IsBalanced`) and its underlying vertex-induced digraph `T.coe` is connected
(`T.coe.toSimpleGraphInclusive.Connected`). -/
def IsEulerianSubgraph {k m : ℕ} [Fintype (ZMod k)]
    (T : (deBruijnDigraphZMod k m).Subgraph) : Prop :=
  T.spanningCoe.IsBalanced ∧ T.coe.toSimpleGraphInclusive.Connected

/-- Definitional unfolding of `IsEulerianSubgraph`. -/
lemma isEulerianSubgraph_def {k m : ℕ} [Fintype (ZMod k)]
    (T : (deBruijnDigraphZMod k m).Subgraph) :
    IsEulerianSubgraph T =
      (T.spanningCoe.IsBalanced ∧ T.coe.toSimpleGraphInclusive.Connected) := rfl

/-- `T.coe` is balanced if and only if `T.spanningCoe` is balanced. -/
theorem isBalanced_coe_iff_spanningCoe {V : Type*} [Fintype V] {D : Digraph V}
    (T : D.Subgraph) [Fintype ↑T.verts] :
    T.coe.IsBalanced ↔ T.spanningCoe.IsBalanced := by
  classical
  have hout : ∀ (v : V) (hv : v ∈ T.verts),
      T.coe.outDegree ⟨v, hv⟩ = T.spanningCoe.outDegree v := by
    intro v hv
    rw [Digraph.outDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
    refine Finset.card_bij (fun w _ ↦ w.1) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun w hw ↦ ?_)
    · simpa using hw
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.Subgraph.spanningCoe_adj]
        at hw
      exact ⟨⟨w, T.tail_vert hw⟩, by simpa using hw, rfl⟩
  have hin : ∀ (v : V) (hv : v ∈ T.verts),
      T.coe.inDegree ⟨v, hv⟩ = T.spanningCoe.inDegree v := by
    intro v hv
    rw [Digraph.inDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]
    refine Finset.card_bij (fun w _ ↦ w.1) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun w hw ↦ ?_)
    · simpa using hw
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.Subgraph.spanningCoe_adj]
        at hw
      exact ⟨⟨w, T.head_vert hw⟩, by simpa using hw, rfl⟩
  refine ⟨fun hbal v ↦ ?_, fun hbal ⟨v, hv⟩ ↦ ?_⟩
  · by_cases hv : v ∈ T.verts
    · rw [← hin v hv, ← hout v hv, hbal ⟨v, hv⟩]
    · have h0 : T.spanningCoe.inDegree v = 0 := by
        rw [Digraph.inDegree_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun u _ hadj ↦ hv (T.tail_vert hadj)
      have h1 : T.spanningCoe.outDegree v = 0 := by
        rw [Digraph.outDegree_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun w _ hadj ↦ hv (T.head_vert hadj)
      rw [h0, h1]
  · rw [hin v hv, hout v hv, hbal v]

/-- If every vertex in `T.verts` has a directed walk in `T.spanningCoe` to a root `r` (and
`T.verts` is nonempty), then `T.coe.toSimpleGraphInclusive` is connected. -/
theorem connected_coe_of_forall_reflTransGen {V : Type*} {D : Digraph V} (T : D.Subgraph)
    (hne : T.verts.Nonempty) (r : V)
    (hreach : ∀ v ∈ T.verts, Relation.ReflTransGen T.Adj v r) :
    T.coe.toSimpleGraphInclusive.Connected := by
  have hr : r ∈ T.verts := by
    obtain ⟨v₀, hv₀⟩ := hne
    rcases Relation.ReflTransGen.cases_tail (hreach v₀ hv₀) with rfl | ⟨w, _, hwr⟩
    · exact hv₀
    · exact T.tail_vert hwr
  have hlift : ∀ {x y : V} (hx : x ∈ T.verts) (hy : y ∈ T.verts),
      Relation.ReflTransGen T.Adj x y → T.coe.toSimpleGraphInclusive.Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y hx hy hxy
    have hcoe : Relation.ReflTransGen T.coe.Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
      induction hxy with
      | refl => exact .refl
      | @tail a b hab hbc ih =>
        exact (ih (T.head_vert hbc)).tail hbc
    exact Digraph.reflTransGen_imp_reachable hcoe
  have : Nonempty T.verts := ⟨⟨r, hr⟩⟩
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  exact (hlift u.2 hr (hreach u.1 u.2)).trans (hlift v.2 hr (hreach v.1 v.2)).symm

/-- Number of edges of `T` as a natural number (`Set.ncard (edgeSetOf T)`), which equals
`T.spanningCoe.arcCount` when `1 ≤ m` and `Fintype (ZMod k)`. -/
noncomputable def edgeCount {k m : ℕ} (T : (deBruijnDigraphZMod k m).Subgraph) : ℕ :=
  (edgeSetOf T).ncard

/-- Definitional unfolding of `edgeCount`. -/
lemma edgeCount_def {k m : ℕ} (T : (deBruijnDigraphZMod k m).Subgraph) :
    edgeCount T = (edgeSetOf T).ncard := rfl

/-- `edgeCount T` equals `T.spanningCoe.arcCount` when `1 ≤ m` and `Fintype (ZMod k)`. -/
theorem edgeCount_eq_arcCount {k m : ℕ} [Fintype (ZMod k)] (hm : 1 ≤ m)
    (T : (deBruijnDigraphZMod k m).Subgraph) :
    edgeCount T = T.spanningCoe.arcCount := by
  classical
  have hfin : (edgeSetOf T).Finite := Set.toFinite _
  rw [edgeCount, Digraph.arcCount_eq_card_sigmaAdjHom, Nat.card_eq_fintype_card,
    ← hfin.coe_toFinset, Set.ncard_coe_finset]
  symm
  refine Finset.card_bij
    (fun a _ ↦ edgeLabel hm a.1 a.2.1)
    (fun a _ ↦ ?_)
    (fun a₁ _ a₂ _ h ↦ ?_)
    (fun e he ↦ ?_)
  · rw [hfin.mem_toFinset]
    exact (adj_iff_mem_edgeSetOf hm).mp a.2.2.down |>.2
  · have h1 := congrArg edgeSrc h
    have h2 := congrArg edgeTgt h
    rw [edgeSrc_edgeLabel, edgeSrc_edgeLabel] at h1
    rw [edgeTgt_edgeLabel hm (T.adj_sub a₁.2.2.down),
      edgeTgt_edgeLabel hm (T.adj_sub a₂.2.2.down)] at h2
    rcases a₁ with ⟨x₁, y₁, ⟨e₁⟩⟩
    rcases a₂ with ⟨x₂, y₂, ⟨e₂⟩⟩
    simp only at h1 h2
    subst h1 h2
    rfl
  · rw [hfin.mem_toFinset, mem_edgeSetOf_iff] at he
    refine ⟨⟨edgeSrc e, edgeTgt e, ⟨he⟩⟩, Finset.mem_univ _, ?_⟩
    exact edgeLabel_edgeSrc_edgeTgt hm e

end DeBruijnDigraphZMod

end Papers.arxiv_2603_25286
