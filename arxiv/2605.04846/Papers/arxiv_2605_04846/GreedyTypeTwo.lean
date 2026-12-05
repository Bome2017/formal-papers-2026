

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Hatem, Sara Mohamed, Isabel Müller,
   Daoud Siniora, "Cofinality of Regular Tournaments", arXiv:2605.04846,
   https://arxiv.org/abs/2605.04846. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_04846.GriggsReid
public import Papers.arxiv_2605_04846.TypeOneCofinality

/-!
# Greedy Algorithm for Type-II Regular Tournaments and Proof of the Section 5 Conjecture

Formalization of Section 5 of Omar Hatem, Sara Mohamed, Isabel Müller, and Daoud Siniora,
*Cofinality of Regular Tournaments* (`arXiv:2605.04846`), together with an unconditional proof in
standard Lean axioms of the Section 5 conjecture that the greedy algorithm always produces a
Type-II regular tournament containing the input tournament `D` as a subtournament:

1. **Greedy vertex labeling and step transition**: `Digraph.greedyVertexEquiv` orders the vertices
   of `D` by nondecreasing outdegree via `Tuple.sort` (`Digraph.outDegree_greedyVertexEquiv`),
   `Digraph.greedyRow` places `1` on the `q` smallest-indegree columns under the current labeling
   `π`, `Digraph.greedyNextIndU` updates the accumulated `U`-indegrees, and `Digraph.greedyStep` /
   `Digraph.greedyState` iterate the canonical loop using `Tuple.sort`.
2. **Matrix and tournament constructions (`Digraph.greedyTypeIIMatrixFin`,
   `Digraph.greedyTypeIIMatrix`, `Digraph.greedyTypeIITournament`)**: canonical `{0, 1}` matrix on
   `Fin n × Fin n`, its transport to `V × V`, and the `(2|V| + 1)`-vertex Type-II block tournament
   `Digraph.typeIIBlockTournament D (Digraph.greedyTypeIIMatrix D)`. We also define
   `Digraph.IsGreedyTypeIIRun` to capture arbitrary tie-breaking permutations at step (iii).
3. **Unconditional proof via Gale--Ryser residual invariance**: maintaining the residual complement
   vector `d j = n - indU (π j)` and comparing leftmost subtraction on `[0, q)` followed by
   `TauCeti.decSort` against rightmost tie-breaking on the threshold plateau `[a, b)`, we prove
   that any valid greedy run starting from a monotone sequence `s ≤ n` satisfying
   `Digraph.SatisfiesGaleRyserCriterion (Digraph.complementScore s)` terminates with all
   `U`-indegrees equal to `n` (`Digraph.IsGreedyTypeIIRun.colSum_eq`). Combined with
   `Digraph.IsTournament.scoreSeq_satisfiesGaleRyserCriterion` and
   `Digraph.IsTournament.typeIIBlockTournament_isTypeIIRegularTournament_iff`, every valid greedy
   run—and in particular `Digraph.greedyTypeIITournament D`—produces a Type-II regular tournament of
   order `2|V| + 1` containing `D` (`Digraph.greedyTypeIITournament_isTypeIIRegularTournament`,
   `Digraph.IsGreedyTypeIIRun.typeIIBlockTournament_isTypeIIRegularTournament`,
   `Digraph.exists_typeII_of_greedyAlgorithm`).
4. **Concrete witnesses**: explicit evaluation on `cycTournamentFinThree`, `ofLinearOrder (Fin 3)`,
   and score sequences `![0, 1, 2]`, `![1, 1, 1]`, `![1, 1, 2, 2]`, plus a sharpness check on
   `![0, 0, 3]`.

## Main declarations

- `Digraph.greedyVertexEquiv`, `Digraph.outDegree_greedyVertexEquiv`,
  `Digraph.monotone_outDegree_greedyVertexEquiv`
- `Digraph.greedyRow`, `Digraph.greedyNextIndU`, `Digraph.greedyStep`, `Digraph.greedyState`,
  `Digraph.greedyTypeIIMatrixFin`, `Digraph.greedyTypeIIMatrix`, `Digraph.greedyTypeIITournament`,
  `Digraph.greedyTypeIITournamentEmbedding`, `Digraph.IsGreedyTypeIIRun`,
  `Digraph.isGreedyTypeIIRun_greedyTypeIIMatrixFin`
- `Digraph.IsGreedyTypeIIRun.zero_or_one`, `Digraph.IsGreedyTypeIIRun.rowSum_eq`,
  `Digraph.IsGreedyTypeIIRun.colSum_eq`,
  `Digraph.IsGreedyTypeIIRun.colSum_eq_of_isTournamentScoreSeq`,
  `Digraph.greedyTypeIIMatrixFin_zero_or_one`, `Digraph.greedyTypeIIMatrixFin_rowSum_eq`,
  `Digraph.greedyTypeIIMatrixFin_colSum_eq`,
  `Digraph.IsTournamentScoreSeq.greedyTypeIIMatrixFin_colSum_eq`
- `Digraph.greedyTypeIIMatrix_zero_or_one`, `Digraph.greedyTypeIIMatrix_rowSum_eq`,
  `Digraph.IsTournament.greedyTypeIIMatrix_colSum_eq`,
  `Digraph.IsGreedyTypeIIRun.typeIIBlockTournament_isTypeIIRegularTournament`,
  `Digraph.greedyTypeIITournament_isTournament`,
  `Digraph.greedyTypeIITournament_isRegularTournament`,
  `Digraph.greedyTypeIITournament_isTypeIIRegularTournament`,
  `Digraph.greedyTypeIITournament_embedding`, `Digraph.greedyTypeIITournament_card`,
  `Digraph.exists_typeII_of_greedyAlgorithm`
- `Digraph.isTypeIIRegularTournament_greedyTypeIITournament_cycTournamentFinThree`,
  `Digraph.isTypeIIRegularTournament_greedyTypeIITournament_ofLinearOrder_fin3`,
  `Digraph.greedyTypeIIMatrixFin_fin3_witnesses`,
  `Digraph.greedyTypeIIMatrixFin_fin4_nontransitive`,
  `Digraph.isTypeIIRegularTournament_nontrivial_tieBreak_cycTournamentFinThree`,
  `Digraph.not_colSum_greedyTypeIIMatrixFin_bad_fin3`

## Source correspondence

- `arxiv.tex` (`arXiv:2605.04846`), Section 5:
  - Greedy algorithm for constructing regular tournaments of Type-II:
    `Digraph.greedyVertexEquiv`, `Digraph.greedyRow`, `Digraph.greedyNextIndU`,
    `Digraph.greedyStep`, `Digraph.greedyState`, `Digraph.greedyTypeIIMatrixFin`,
    `Digraph.greedyTypeIIMatrix`, `Digraph.greedyTypeIITournament`,
    `Digraph.IsGreedyTypeIIRun`.
  - Conjecture of Section 5 (proved unconditionally):
    `Digraph.IsGreedyTypeIIRun.typeIIBlockTournament_isTypeIIRegularTournament`,
    `Digraph.greedyTypeIITournament_isTypeIIRegularTournament`,
    `Digraph.greedyTypeIITournament_embedding`, `Digraph.greedyTypeIITournament_card`,
    `Digraph.exists_typeII_of_greedyAlgorithm`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function
open scoped Matrix

namespace Digraph

/-! ### 1. Vertex Labeling and Greedy Algorithm State Transition -/

section GreedyDefinitions

variable {V : Type*}

/-- Canonical bijection labeling the finite vertex set `V` in nondecreasing order of outdegree in
`D` via `Tuple.sort`. -/
noncomputable def greedyVertexEquiv [Fintype V] (D : Digraph V) :
    Fin (Fintype.card V) ≃ V :=
  (Tuple.sort (D.outDegree ∘ (Fintype.equivFin V).symm)).trans (Fintype.equivFin V).symm

/-- Definitional unfolding of `Digraph.greedyVertexEquiv`. -/
lemma greedyVertexEquiv_def [Fintype V] (D : Digraph V) :
    greedyVertexEquiv D =
      (Tuple.sort (D.outDegree ∘ (Fintype.equivFin V).symm)).trans
        (Fintype.equivFin V).symm := rfl

/-- Under `greedyVertexEquiv D`, the outdegree of the `i`-th vertex equals `D.scoreSeq i`. -/
@[simp] theorem outDegree_greedyVertexEquiv [Fintype V] (D : Digraph V)
    (i : Fin (Fintype.card V)) :
    D.outDegree (greedyVertexEquiv D i) = D.scoreSeq i := by
  rw [greedyVertexEquiv_def, D.scoreSeq_def, TauCeti.incSort_def]
  rfl

/-- Under `greedyVertexEquiv D`, vertex outdegrees are nondecreasing (`Monotone`). -/
theorem monotone_outDegree_greedyVertexEquiv [Fintype V] (D : Digraph V) :
    Monotone (fun i ↦ D.outDegree (greedyVertexEquiv D i)) := by
  simp only [outDegree_greedyVertexEquiv]
  exact D.scoreSeq_monotone

/-- One row of the greedy matrix under current `U`-relabeling `π` and row target `q`: assigns `1`
to columns `u` at sorted positions `(π.symm u).1 < q` and `0` to the remaining columns. -/
def greedyRow {n : ℕ} (π : Equiv.Perm (Fin n)) (q : ℕ) (u : Fin n) : ℕ :=
  if (π.symm u).1 < q then 1 else 0

/-- Definitional unfolding of `Digraph.greedyRow`. -/
lemma greedyRow_def {n : ℕ} (π : Equiv.Perm (Fin n)) (q : ℕ) :
    greedyRow π q = fun u ↦ if (π.symm u).1 < q then 1 else 0 := rfl

@[simp, grind =] theorem greedyRow_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (q : ℕ) (u : Fin n) :
    greedyRow π q u = if (π.symm u).1 < q then 1 else 0 := rfl

theorem greedyRow_apply_perm {n : ℕ} (π : Equiv.Perm (Fin n)) (q : ℕ) (j : Fin n) :
    greedyRow π q (π j) = if j.1 < q then 1 else 0 := by
  simp only [greedyRow_apply, Equiv.symm_apply_apply]

/-- Updated `U`-indegree vector after adding `1` to the `q` smallest-indegree vertices selected by
`greedyRow π q`. -/
def greedyNextIndU {n : ℕ} (indU : Fin n → ℕ) (π : Equiv.Perm (Fin n)) (q : ℕ)
    (u : Fin n) : ℕ :=
  indU u + greedyRow π q u

/-- Definitional unfolding of `Digraph.greedyNextIndU`. -/
lemma greedyNextIndU_def {n : ℕ} (indU : Fin n → ℕ) (π : Equiv.Perm (Fin n)) (q : ℕ) :
    greedyNextIndU indU π q = fun u ↦ indU u + greedyRow π q u := rfl

@[grind =] theorem greedyNextIndU_apply {n : ℕ} (indU : Fin n → ℕ)
    (π : Equiv.Perm (Fin n)) (q : ℕ) (u : Fin n) :
    greedyNextIndU indU π q u = indU u + greedyRow π q u := rfl

/-- One iteration of the canonical greedy loop on state `(indU, π)` with row target `q`:
updates `indU` by `greedyRow π q` and relabels `U` in nondecreasing order via `Tuple.sort`. -/
def greedyStep {n : ℕ} (st : (Fin n → ℕ) × Equiv.Perm (Fin n)) (q : ℕ) :
    (Fin n → ℕ) × Equiv.Perm (Fin n) :=
  let indU' := greedyNextIndU st.1 st.2 q
  (indU', Tuple.sort indU')

/-- Definitional unfolding of `Digraph.greedyStep`. -/
lemma greedyStep_def {n : ℕ} (st : (Fin n → ℕ) × Equiv.Perm (Fin n)) (q : ℕ) :
    greedyStep st q =
      let indU' := greedyNextIndU st.1 st.2 q
      (indU', Tuple.sort indU') := rfl

@[simp] theorem greedyStep_fst {n : ℕ} (st : (Fin n → ℕ) × Equiv.Perm (Fin n)) (q : ℕ) :
    (greedyStep st q).1 = greedyNextIndU st.1 st.2 q := rfl

@[simp] theorem greedyStep_snd {n : ℕ} (st : (Fin n → ℕ) × Equiv.Perm (Fin n)) (q : ℕ) :
    (greedyStep st q).2 = Tuple.sort (greedyNextIndU st.1 st.2 q) := rfl

/-- Canonical greedy loop state `(indU, π)` after `k` iterations for complement targets
`complementScore s`, initialized at `(s, Equiv.refl (Fin n))`. -/
def greedyState {n : ℕ} (s : Fin n → ℕ) : ℕ → (Fin n → ℕ) × Equiv.Perm (Fin n)
  | 0 => (s, Equiv.refl (Fin n))
  | k + 1 =>
    let st := greedyState s k
    if hk : k < n then greedyStep st (complementScore s ⟨k, hk⟩) else st

/-- Initial greedy state at `k = 0`. -/
@[simp] theorem greedyState_zero {n : ℕ} (s : Fin n → ℕ) :
    greedyState s 0 = (s, Equiv.refl (Fin n)) := rfl

/-- Recursive step of `Digraph.greedyState` for `k < n`. -/
theorem greedyState_succ_of_lt {n : ℕ} (s : Fin n → ℕ) {k : ℕ} (hk : k < n) :
    greedyState s (k + 1) = greedyStep (greedyState s k) (complementScore s ⟨k, hk⟩) := by
  simp [greedyState, hk]

/-- The `n × n` `{0, 1}`-matrix generated by the canonical greedy algorithm on score sequence
`s : Fin n → ℕ`. -/
def greedyTypeIIMatrixFin {n : ℕ} (s : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun i j ↦ greedyRow (greedyState s i.1).2 (complementScore s i) j

/-- Definitional unfolding of `Digraph.greedyTypeIIMatrixFin`. -/
lemma greedyTypeIIMatrixFin_def {n : ℕ} (s : Fin n → ℕ) :
    greedyTypeIIMatrixFin s =
      Matrix.of fun i j ↦ greedyRow (greedyState s i.1).2 (complementScore s i) j := rfl

@[grind =] theorem greedyTypeIIMatrixFin_apply {n : ℕ} (s : Fin n → ℕ) (i j : Fin n) :
    greedyTypeIIMatrixFin s i j = greedyRow (greedyState s i.1).2 (complementScore s i) j := rfl

/-- Cross-arc matrix on `V × V` constructed by the greedy algorithm on a finite digraph `D`,
transporting `greedyTypeIIMatrixFin D.scoreSeq` along `greedyVertexEquiv D`. -/
noncomputable def greedyTypeIIMatrix [Fintype V] (D : Digraph V) : Matrix V V ℕ :=
  (greedyTypeIIMatrixFin D.scoreSeq).submatrix
    (greedyVertexEquiv D).symm (greedyVertexEquiv D).symm

/-- Definitional unfolding of `Digraph.greedyTypeIIMatrix`. -/
lemma greedyTypeIIMatrix_def [Fintype V] (D : Digraph V) :
    greedyTypeIIMatrix D =
      (greedyTypeIIMatrixFin D.scoreSeq).submatrix
        (greedyVertexEquiv D).symm (greedyVertexEquiv D).symm := rfl

@[grind =] theorem greedyTypeIIMatrix_apply [Fintype V] (D : Digraph V) (v u : V) :
    greedyTypeIIMatrix D v u =
      greedyTypeIIMatrixFin D.scoreSeq
        ((greedyVertexEquiv D).symm v) ((greedyVertexEquiv D).symm u) := rfl

/-- The `(2|V| + 1)`-vertex digraph produced by Section 5's greedy algorithm on `D`, obtained by
plugging `greedyTypeIIMatrix D` into `typeIIBlockTournament`. -/
noncomputable def greedyTypeIITournament [Fintype V] (D : Digraph V) :
    Digraph (V ⊕ V ⊕ Unit) :=
  typeIIBlockTournament D (greedyTypeIIMatrix D)

/-- Definitional unfolding of `Digraph.greedyTypeIITournament`. -/
lemma greedyTypeIITournament_def [Fintype V] (D : Digraph V) :
    greedyTypeIITournament D = typeIIBlockTournament D (greedyTypeIIMatrix D) := rfl

/-- Canonical embedding of `D` into `greedyTypeIITournament D` onto the `Sum.inl` copy. -/
noncomputable def greedyTypeIITournamentEmbedding [Fintype V] (D : Digraph V) :
    D.Embedding (greedyTypeIITournament D) :=
  D.typeIIBlockTournamentEmbedding (greedyTypeIIMatrix D)

@[simp] theorem greedyTypeIITournamentEmbedding_apply [Fintype V] (D : Digraph V) (v : V) :
    D.greedyTypeIITournamentEmbedding v = .inl v := rfl

/-- Predicate specifying that a matrix `C : Matrix (Fin n) (Fin n) ℕ` arises from a valid run of
Section 5's greedy algorithm on `s` with arbitrary tie-breaking permutations `π` at step (iii):
there exist indegree states `indU : Fin (n + 1) → Fin n → ℕ` and labelings
`π : Fin n → Equiv.Perm (Fin n)` with `indU 0 = s`, `Monotone (indU i.castSucc ∘ π i)`, row `i`
given by `greedyRow (π i) (complementScore s i)`, and `indU i.succ` updated via
`greedyNextIndU`. -/
def IsGreedyTypeIIRun {n : ℕ} (s : Fin n → ℕ) (C : Matrix (Fin n) (Fin n) ℕ) : Prop :=
  ∃ (indU : Fin (n + 1) → Fin n → ℕ) (π : Fin n → Equiv.Perm (Fin n)),
    indU 0 = s ∧
    (∀ i : Fin n, Monotone (indU i.castSucc ∘ π i)) ∧
    (∀ i j : Fin n, C i j = greedyRow (π i) (complementScore s i) j) ∧
    (∀ i : Fin n, indU i.succ = greedyNextIndU (indU i.castSucc) (π i) (complementScore s i))

/-- Definitional unfolding of `Digraph.IsGreedyTypeIIRun`. -/
lemma isGreedyTypeIIRun_def {n : ℕ} (s : Fin n → ℕ) (C : Matrix (Fin n) (Fin n) ℕ) :
    IsGreedyTypeIIRun s C =
      (∃ (indU : Fin (n + 1) → Fin n → ℕ) (π : Fin n → Equiv.Perm (Fin n)),
        indU 0 = s ∧
        (∀ i : Fin n, Monotone (indU i.castSucc ∘ π i)) ∧
        (∀ i j : Fin n, C i j = greedyRow (π i) (complementScore s i) j) ∧
        (∀ i : Fin n,
          indU i.succ = greedyNextIndU (indU i.castSucc) (π i) (complementScore s i))) := rfl

/-- Characterization of `Digraph.IsGreedyTypeIIRun`. -/
@[grind =] theorem isGreedyTypeIIRun_iff {n : ℕ} {s : Fin n → ℕ}
    {C : Matrix (Fin n) (Fin n) ℕ} :
    IsGreedyTypeIIRun s C ↔
      ∃ (indU : Fin (n + 1) → Fin n → ℕ) (π : Fin n → Equiv.Perm (Fin n)),
        indU 0 = s ∧
        (∀ i : Fin n, Monotone (indU i.castSucc ∘ π i)) ∧
        (∀ i j : Fin n, C i j = greedyRow (π i) (complementScore s i) j) ∧
        (∀ i : Fin n,
          indU i.succ = greedyNextIndU (indU i.castSucc) (π i) (complementScore s i)) := .rfl

/-- For any nondecreasing sequence `s : Fin n → ℕ`, the canonical matrix `greedyTypeIIMatrixFin s`
is a valid greedy run in the sense of `Digraph.IsGreedyTypeIIRun`. -/
theorem isGreedyTypeIIRun_greedyTypeIIMatrixFin {n : ℕ} {s : Fin n → ℕ} (hs : Monotone s) :
    IsGreedyTypeIIRun s (greedyTypeIIMatrixFin s) := by
  refine ⟨fun k ↦ (greedyState s k.1).1, fun i ↦ (greedyState s i.1).2, rfl, ?_, ?_, ?_⟩
  · intro i
    rcases i with ⟨k, hk⟩
    cases k with
    | zero => exact hs
    | succ k =>
      have hk' : k < n := Nat.lt_of_succ_lt hk
      change Monotone ((greedyState s (k + 1)).1 ∘ (greedyState s (k + 1)).2)
      rw [greedyState_succ_of_lt s hk', greedyStep_snd]
      exact Tuple.monotone_sort _
  · intro i j
    rfl
  · intro i
    change (greedyState s (i.1 + 1)).1 =
      greedyNextIndU (greedyState s i.1).1 (greedyState s i.1).2 (complementScore s i)
    rw [greedyState_succ_of_lt s i.isLt, greedyStep_fst]

end GreedyDefinitions

/-! ### 2. Gale--Ryser Residual Invariant and Step Preservation -/

section GreedyInvariant

private lemma card_filter_lt_val_fin {n k : ℕ} (hk : k ≤ n) :
    #(Finset.univ.filter fun i : Fin n ↦ i.1 < k) = k := by
  have hbij : (Finset.univ.filter fun i : Fin n ↦ i.1 < k) =
      Finset.univ.map (Fin.castLEEmb hk) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castLEEmb_apply]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
  rw [hbij, Finset.card_map, Finset.card_fin]

private lemma card_filter_Ico_fin {n l u : ℕ} (hlu : l ≤ u) (hun : u ≤ n) :
    #(Finset.univ.filter fun i : Fin n ↦ l ≤ i.1 ∧ i.1 < u) = u - l := by
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin n ↦ i.1 < l)
      (Finset.univ.filter fun i : Fin n ↦ l ≤ i.1 ∧ i.1 < u) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    omega
  have hunion : (Finset.univ.filter fun i : Fin n ↦ i.1 < l) ∪
      (Finset.univ.filter fun i : Fin n ↦ l ≤ i.1 ∧ i.1 < u) =
      Finset.univ.filter fun i : Fin n ↦ i.1 < u := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, card_filter_lt_val_fin hun, card_filter_lt_val_fin (hlu.trans hun)] at hcard
  omega

private lemma prefixSum_split_fin {n a m : ℕ} (ham : a ≤ m) (x : Fin n → ℕ) :
    TauCeti.prefixSum m x =
      TauCeti.prefixSum a x + ∑ i : Fin n with a ≤ i.1 ∧ i.1 < m, x i := by
  rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def, ← Finset.sum_union]
  · congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    omega
  · rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    omega

private lemma sum_tail_succ {n k : ℕ} (hk : k < n) (f : Fin n → ℕ) :
    (∑ t : Fin (n - k), f ⟨k + t.1, by omega⟩) =
      f ⟨k, hk⟩ + ∑ t : Fin (n - (k + 1)), f ⟨(k + 1) + t.1, by omega⟩ := by
  have hnk : n - k = (n - (k + 1)) + 1 := by omega
  let g : Fin ((n - (k + 1)) + 1) → ℕ := fun t ↦ f ⟨k + t.1, by omega⟩
  have hreindex :
      (∑ t : Fin (n - k), f ⟨k + t.1, by omega⟩) =
        ∑ t : Fin ((n - (k + 1)) + 1), g t := by
    refine Fintype.sum_equiv (finCongr hnk) _ g fun t ↦ ?_
    simp only [g, finCongr_apply, Fin.val_cast]
  rw [hreindex, Fin.sum_univ_succ]
  refine congrArg₂ (· + ·) (by simp [g]) (Finset.sum_congr rfl fun t _ ↦ ?_)
  simp only [g, Fin.val_succ]
  congr 1
  exact Fin.ext (by dsimp only; omega)

private def tailConjugate {n k : ℕ} (hk : k ≤ n) (r : Fin n → ℕ) (j : Fin n) : ℕ :=
  #(Finset.univ.filter fun t : Fin (n - k) ↦ j.1 < r ⟨k + t.1, by omega⟩)

private lemma antitone_tailConjugate {n k : ℕ} (hk : k ≤ n) (r : Fin n → ℕ) :
    Antitone (tailConjugate hk r) := by
  intro j₁ j₂ hj
  refine Finset.card_le_card fun t ht ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
  exact lt_of_le_of_lt hj ht

private lemma prefixSum_tailConjugate {n k : ℕ} (hk : k ≤ n) (r : Fin n → ℕ) {m : ℕ}
    (hm : m ≤ n) :
    TauCeti.prefixSum m (tailConjugate hk r) =
      ∑ t : Fin (n - k), min m (r ⟨k + t.1, by omega⟩) := by
  rw [TauCeti.prefixSum_def]
  have hrow : ∀ j : Fin n, tailConjugate hk r j =
      ∑ t : Fin (n - k), if j.1 < r ⟨k + t.1, by omega⟩ then 1 else 0 := fun j ↦ by
    simp [tailConjugate]
  simp_rw [hrow]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.sum_boole, Nat.cast_id, Finset.filter_filter]
  have hset : (Finset.univ.filter fun j : Fin n ↦
      j.1 < m ∧ j.1 < r ⟨k + t.1, by omega⟩) =
      Finset.univ.filter fun j : Fin n ↦ j.1 < min m (r ⟨k + t.1, by omega⟩) := by
    ext j
    simp
  rw [hset]
  exact card_filter_lt_val_fin ((min_le_left _ _).trans hm)

private lemma greedyThreshold_pos {n k : ℕ} {hk : k < n} {r d : Fin n → ℕ}
    (hd : Antitone d) (hqpos : 0 < r ⟨k, hk⟩) (hqle : r ⟨k, hk⟩ ≤ n)
    (hsum : ∑ j : Fin n, d j = ∑ t : Fin (n - k), r ⟨k + t.1, by omega⟩)
    (hpref : ∀ m ≤ n, TauCeti.prefixSum m d ≤ ∑ t : Fin (n - k), min m (r ⟨k + t.1, by omega⟩)) :
    1 ≤ d ⟨r ⟨k, hk⟩ - 1, by omega⟩ := by
  set q := r ⟨k, hk⟩ with hq
  by_contra h0
  have h0' : ¬ 1 ≤ d ⟨q - 1, by omega⟩ := fun h ↦ h0 (by simpa [← hq] using h)
  have hdv : d ⟨q - 1, by omega⟩ = 0 := by omega
  have htail : ∀ j : Fin n, ¬ j.1 < q - 1 → d j = 0 := fun j hj ↦ by
    have hle : d j ≤ d ⟨q - 1, by omega⟩ := hd (Fin.le_def.mpr (by dsimp only; omega))
    omega
  have hdsum : ∑ j : Fin n, d j = TauCeti.prefixSum (q - 1) d := by
    rw [TauCeti.prefixSum_def,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j.1 < q - 1) d]
    have hzero : ∑ j : Fin n with ¬ j.1 < q - 1, d j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ htail j (Finset.mem_filter.mp hj).2
    omega
  have hle := hpref (q - 1) (by omega)
  rw [sum_tail_succ hk r, ← hq] at hsum
  rw [sum_tail_succ hk (fun i ↦ min (q - 1) (r i)), ← hq] at hle
  have htail_le :
      (∑ t : Fin (n - (k + 1)), min (q - 1) (r ⟨(k + 1) + t.1, by omega⟩)) ≤
        ∑ t : Fin (n - (k + 1)), r ⟨(k + 1) + t.1, by omega⟩ :=
    Finset.sum_le_sum fun t _ ↦ min_le_right _ _
  have hmin0 : min (q - 1) q = q - 1 := min_eq_left (Nat.sub_le q 1)
  omega

private lemma antitone_sub_block {n v a p b : ℕ} {d col : Fin n → ℕ}
    (hd : Antitone d) (ha_iff : ∀ j : Fin n, j.1 < a ↔ v < d j)
    (hb_iff : ∀ j : Fin n, j.1 < b ↔ v ≤ d j)
    (hcol_eq : ∀ j : Fin n, col j = if j.1 < a ∨ (p ≤ j.1 ∧ j.1 < b) then 1 else 0) :
    Antitone fun j ↦ d j - col j := by
  intro i j hij
  have hdij : d j ≤ d i := hd hij
  have hc_le : ∀ x : Fin n, col x ≤ 1 := fun x ↦ by
    rw [hcol_eq x]
    split_ifs <;> omega
  have hci := hc_le i
  have hcj := hc_le j
  by_cases hcol : col i ≤ col j
  · change d j - col j ≤ d i - col i
    omega
  · have hi1 : col i = 1 := by omega
    have hj0 : col j = 0 := by omega
    have hi1' : i.1 < a ∨ (p ≤ i.1 ∧ i.1 < b) := by
      by_contra h
      have hi_val := hcol_eq i
      split_ifs at hi_val; omega
    have hj0' : ¬ (j.1 < a ∨ (p ≤ j.1 ∧ j.1 < b)) := by
      intro h
      have hj_val := hcol_eq j
      split_ifs at hj_val; omega
    have hlt : d j < d i := by
      rcases hi1' with hia | ⟨hpi, hib⟩
      · have hdi : v < d i := (ha_iff i).mp hia
        have hja : ¬ j.1 < a := fun h ↦ hj0' (.inl h)
        have hdj : d j ≤ v := by have := (ha_iff j).not.mp hja; omega
        omega
      · have hdi : v ≤ d i := (hb_iff i).mp hib
        have hjb : ¬ j.1 < b := fun h ↦ hj0' (.inr ⟨hpi.trans hij, h⟩)
        have hdj : d j < v := by have := (hb_iff j).not.mp hjb; omega
        omega
    change d j - col j ≤ d i - col i
    omega

private lemma greedy_decSort_sub_eq_right {n q v a p b : ℕ} {d col_right : Fin n → ℕ}
    (ha_iff : ∀ j : Fin n, j.1 < a ↔ v < d j) (hb_iff : ∀ j : Fin n, j.1 < b ↔ v ≤ d j)
    (ha_lt_q : a < q) (hq_le_b : q ≤ b) (hb_le_n : b ≤ n) (hp_eq : p = b - (q - a))
    (hcol_eq : ∀ j : Fin n, col_right j = if j.1 < a ∨ (p ≤ j.1 ∧ j.1 < b) then 1 else 0)
    (hd_right_anti : Antitone fun j ↦ d j - col_right j) :
    TauCeti.decSort (fun j ↦ d j - (if j.1 < q then 1 else 0)) =
      fun j ↦ d j - col_right j := by
  let f : Fin n → Fin n := fun j ↦
    if h : a ≤ j.1 ∧ j.1 < b then ⟨a + b - 1 - j.1, by omega⟩ else j
  have hf_inv : Function.Involutive f := fun j ↦ by
    dsimp only [f]
    split_ifs with h1 h2
    · ext; dsimp only; omega
    · exfalso; apply h2; dsimp only; omega
    · rfl
  let σ : Equiv.Perm (Fin n) := ⟨f, f, hf_inv, hf_inv⟩
  have hσ_apply (x : Fin n) :
      σ x = if h : a ≤ x.1 ∧ x.1 < b then ⟨a + b - 1 - x.1, by omega⟩ else x := rfl
  have hperm : (fun j ↦ d j - (if j.1 < q then 1 else 0)) ∘ σ = fun j ↦ d j - col_right j := by
    ext j
    rw [comp_apply, hcol_eq j]
    by_cases hab : a ≤ j.1 ∧ j.1 < b
    · have hσ_pos : σ j = ⟨a + b - 1 - j.1, by omega⟩ := by simp [hσ_apply, hab]
      rw [hσ_pos]
      have hj_le : d j ≤ v := by
        have := (ha_iff j).not.mp (by omega : ¬ j.1 < a)
        omega
      have hj_ge : v ≤ d j := (hb_iff j).mp hab.2
      have hj'_le : d ⟨a + b - 1 - j.1, by omega⟩ ≤ v := by
        have := (ha_iff ⟨a + b - 1 - j.1, by omega⟩).not.mp (by dsimp only; omega)
        omega
      have hj'_ge : v ≤ d ⟨a + b - 1 - j.1, by omega⟩ :=
        (hb_iff ⟨a + b - 1 - j.1, by omega⟩).mp (by dsimp only; omega)
      have hd_eq : d ⟨a + b - 1 - j.1, by omega⟩ = d j := by omega
      have hiff :
          (⟨a + b - 1 - j.1, by omega⟩ : Fin n).1 < q ↔ j.1 < a ∨ (p ≤ j.1 ∧ j.1 < b) := by
        dsimp only
        omega
      rw [hd_eq, if_congr hiff rfl rfl]
    · have hσ_neg : σ j = j := by simp [hσ_apply, hab]
      rw [hσ_neg]
      have hiff : j.1 < q ↔ j.1 < a ∨ (p ≤ j.1 ∧ j.1 < b) := by omega
      rw [if_congr hiff rfl rfl]
  rw [← TauCeti.decSort_comp_perm _ σ, hperm]
  exact TauCeti.decSort_eq_self_of_antitone hd_right_anti

private lemma greedyStep_prefix_invariant {n k q v a p b : ℕ} (hk : k < n)
    {r d col_right : Fin n → ℕ}
    (hcol_eq : ∀ j : Fin n, col_right j = if j.1 < a ∨ (p ≤ j.1 ∧ j.1 < b) then 1 else 0)
    (ha_iff : ∀ j : Fin n, j.1 < a ↔ v < d j) (hb_iff : ∀ j : Fin n, j.1 < b ↔ v ≤ d j)
    (ha_lt_q : a < q) (hq_le_b : q ≤ b) (hb_le_n : b ≤ n) (hap : a ≤ p) (hpb : p < b)
    (hcol_le : ∀ j : Fin n, col_right j ≤ d j) (hcol_sum : ∑ j : Fin n, col_right j = q)
    (hq_eq : q = r ⟨k, hk⟩)
    (hpref : ∀ m ≤ n, TauCeti.prefixSum m d ≤ ∑ t : Fin (n - k), min m (r ⟨k + t.1, by omega⟩)) :
    ∀ m ≤ n, TauCeti.prefixSum m (fun j ↦ d j - col_right j) ≤
      ∑ t : Fin (n - (k + 1)), min m (r ⟨(k + 1) + t.1, by omega⟩) := by
  let d_right : Fin n → ℕ := fun j ↦ d j - col_right j
  let Q : ℕ → ℕ := fun m ↦ ∑ t : Fin (n - (k + 1)), min m (r ⟨(k + 1) + t.1, by omega⟩)
  have hpref_split : ∀ m ≤ n, TauCeti.prefixSum m d ≤ min m q + Q m := fun m hm ↦ by
    have h := hpref m hm
    rw [sum_tail_succ hk (fun i ↦ min m (r i)), ← hq_eq] at h
    exact h
  have hle_a : ∀ m ≤ a, TauCeti.prefixSum m d_right ≤ Q m := fun m hma ↦ by
    have hmn : m ≤ n := by omega
    have h1 := hpref_split m hmn
    rw [min_eq_left (by omega : m ≤ q)] at h1
    have hcard_m : #(Finset.univ.filter fun j : Fin n ↦ j.1 < m) = m := card_filter_lt_val_fin hmn
    have hadd : TauCeti.prefixSum m d_right + m = TauCeti.prefixSum m d := by
      calc TauCeti.prefixSum m d_right + m
          = ∑ j : Fin n with j.1 < m, (d j - col_right j) + ∑ j : Fin n with j.1 < m, 1 := by
            rw [TauCeti.prefixSum_def, Finset.sum_const, smul_eq_mul, mul_one, hcard_m]
        _ = ∑ j : Fin n with j.1 < m, (d j - col_right j + 1) := by
            rw [← Finset.sum_add_distrib]
        _ = TauCeti.prefixSum m d := by
            rw [TauCeti.prefixSum_def]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjm : j.1 < m := (Finset.mem_filter.mp hj).2
            have hcj : col_right j = 1 := by simp [hcol_eq j, show j.1 < a by omega]
            have hle := hcol_le j
            rw [hcj] at hle ⊢
            omega
    omega
  have hge_b : ∀ m, b ≤ m → m ≤ n → TauCeti.prefixSum m d_right ≤ Q m := fun m hbm hmn ↦ by
    have h1 := hpref_split m hmn
    rw [min_eq_right (by omega : q ≤ m)] at h1
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin n ↦ j.1 < m) col_right
    have htail0 : ∑ j : Fin n with ¬ j.1 < m, col_right j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hjm : ¬ j.1 < m := (Finset.mem_filter.mp hj).2
        rw [hcol_eq j]
        simp [show ¬ (j.1 < a ∨ p ≤ j.1 ∧ j.1 < b) by omega]
    have hcol_pref : TauCeti.prefixSum m col_right = q := by
      rw [TauCeti.prefixSum_def]
      omega
    have hadd : TauCeti.prefixSum m d_right + TauCeti.prefixSum m col_right =
        TauCeti.prefixSum m d := by
      rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def, TauCeti.prefixSum_def,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (hcol_le j)
    omega
  intro m hmn
  by_cases hma : m ≤ a
  · exact hle_a m hma
  · by_cases hbm : b ≤ m
    · exact hge_b m hbm hmn
    · have ham : a < m := by omega
      have hmb : m < b := by omega
      let qt : Fin n → ℕ := tailConjugate (by omega : k + 1 ≤ n) r
      have hqt_anti : Antitone qt := antitone_tailConjugate (by omega : k + 1 ≤ n) r
      have hqt_pref : ∀ m' ≤ n, TauCeti.prefixSum m' qt = Q m' := fun m' hm' ↦
        prefixSum_tailConjugate (by omega : k + 1 ≤ n) r hm'
      have hdr_mid : ∀ t : Fin n, a ≤ t.1 → t.1 < b → v - 1 ≤ d_right t ∧ d_right t ≤ v := by
        intro t hat htb
        have hdt_ge : v ≤ d t := (hb_iff t).mp htb
        have hdt_le : d t ≤ v := by have := (ha_iff t).not.mp (by omega); omega
        have hct : col_right t ≤ 1 := by rw [hcol_eq t]; split_ifs <;> omega
        simp only [d_right]
        omega
      have hga : TauCeti.prefixSum a d_right ≤ TauCeti.prefixSum a qt := by
        rw [hqt_pref a (by omega)]
        exact hle_a a le_rfl
      have hgb : TauCeti.prefixSum b d_right ≤ TauCeti.prefixSum b qt := by
        rw [hqt_pref b hb_le_n]
        exact hge_b b le_rfl hb_le_n
      change TauCeti.prefixSum m d_right ≤ Q m
      rw [← hqt_pref m hmn]
      by_cases hqm : v ≤ qt ⟨m, by omega⟩
      · rw [prefixSum_split_fin ham.le d_right, prefixSum_split_fin ham.le qt]
        refine add_le_add hga (Finset.sum_le_sum fun t ht ↦ ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        have hqt_le : v ≤ qt t := hqm.trans (hqt_anti (Fin.le_def.mpr (by dsimp only; omega)))
        exact (hdr_mid t ht.1 (by omega)).2.trans hqt_le
      · have hqm_le : qt ⟨m, by omega⟩ ≤ v - 1 := by omega
        have htail : ∑ t : Fin n with m ≤ t.1 ∧ t.1 < b, qt t ≤
            ∑ t : Fin n with m ≤ t.1 ∧ t.1 < b, d_right t := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
          have hqt_t : qt t ≤ v - 1 :=
            (hqt_anti (Fin.le_def.mpr (by dsimp only; omega))).trans hqm_le
          exact hqt_t.trans (hdr_mid t (by omega) ht.2).1
        rw [prefixSum_split_fin hmb.le d_right, prefixSum_split_fin hmb.le qt] at hgb
        omega

private lemma greedyStep_invariant {n k : ℕ} (hk : k < n) {r indU : Fin n → ℕ}
    {π : Equiv.Perm (Fin n)} (hindU_le : ∀ u : Fin n, indU u ≤ n)
    (hmono : Monotone (indU ∘ π)) (hq_le : r ⟨k, hk⟩ ≤ n)
    (hsum : ∑ j : Fin n, (n - indU (π j)) = ∑ t : Fin (n - k), r ⟨k + t.1, by omega⟩)
    (hpref : ∀ m ≤ n, TauCeti.prefixSum m (fun j ↦ n - indU (π j)) ≤
      ∑ t : Fin (n - k), min m (r ⟨k + t.1, by omega⟩)) :
    let q := r ⟨k, hk⟩
    let indU' := greedyNextIndU indU π q
    let d' := TauCeti.decSort (fun u ↦ n - indU' u)
    (∀ u : Fin n, indU' u ≤ n) ∧
      (∑ j : Fin n, d' j = ∑ t : Fin (n - (k + 1)), r ⟨(k + 1) + t.1, by omega⟩) ∧
      (∀ m ≤ n, TauCeti.prefixSum m d' ≤
        ∑ t : Fin (n - (k + 1)), min m (r ⟨(k + 1) + t.1, by omega⟩)) := by
  set q := r ⟨k, hk⟩ with hq
  set indU' := greedyNextIndU indU π q
  let d : Fin n → ℕ := fun j ↦ n - indU (π j)
  have hd_anti : Antitone d := fun j₁ j₂ hj ↦ Nat.sub_le_sub_left (hmono hj) n
  rcases Nat.eq_zero_or_pos q with hq0 | hqpos
  · have hindU'_eq : indU' = indU := by
      ext u
      simp [indU', greedyNextIndU_apply, greedyRow_apply, hq0]
    have hd'_eq : TauCeti.decSort (fun u ↦ n - indU' u) = d := by
      rw [hindU'_eq, ← TauCeti.decSort_comp_perm _ π]
      exact TauCeti.decSort_eq_self_of_antitone hd_anti
    refine ⟨fun u ↦ by change indU' u ≤ n; rw [hindU'_eq]; exact hindU_le u, ?_, ?_⟩
    · rw [hd'_eq]
      have hs := hsum
      rw [sum_tail_succ hk r, ← hq] at hs
      change ∑ j : Fin n, d j = _ at hs
      omega
    · intro m hm
      rw [hd'_eq]
      have hp := hpref m hm
      rw [sum_tail_succ hk (fun i ↦ min m (r i)), ← hq] at hp
      change TauCeti.prefixSum m d ≤ _ at hp
      rw [hq0, Nat.min_zero, zero_add] at hp
      exact hp
  · have hv_pos : 1 ≤ d ⟨q - 1, by omega⟩ :=
      greedyThreshold_pos (hk := hk) hd_anti hqpos hq_le hsum hpref
    have hindU'_le : ∀ u : Fin n, indU' u ≤ n := fun u ↦ by
      let j := π.symm u
      have hj_eq : indU u = indU (π j) := by simp [j]
      have hle_j : indU (π j) ≤ n := hindU_le (π j)
      change indU u + greedyRow π q u ≤ n
      rw [hj_eq, greedyRow_apply]
      split_ifs with hlt
      · have hdj : 1 ≤ d j := hv_pos.trans (hd_anti (Fin.le_def.mpr (by dsimp only; omega)))
        change 1 ≤ n - indU (π j) at hdj
        omega
      · omega
    have hperm_left : (fun u ↦ n - indU' u) ∘ π = fun j ↦ d j - (if j.1 < q then 1 else 0) := by
      ext j
      simp only [comp_apply, indU', greedyNextIndU_apply, greedyRow_apply_perm, d]
      have hle_j : indU (π j) ≤ n := hindU_le (π j)
      split_ifs with hlt
      · have hdj : 1 ≤ d j := hv_pos.trans (hd_anti (Fin.le_def.mpr (by dsimp only; omega)))
        change 1 ≤ n - indU (π j) at hdj
        omega
      · omega
    set v := d ⟨q - 1, by omega⟩
    set a := #(Finset.univ.filter fun j : Fin n ↦ v < d j)
    set b := #(Finset.univ.filter fun j : Fin n ↦ v ≤ d j)
    set p := b - (q - a)
    let col_right : Fin n → ℕ := fun j ↦ if j.1 < a ∨ (p ≤ j.1 ∧ j.1 < b) then 1 else 0
    let d_right : Fin n → ℕ := fun j ↦ d j - col_right j
    have ha_iff : ∀ j : Fin n, j.1 < a ↔ v < d j := fun _ ↦
      Tuple.lt_card_gt_iff_apply_gt_of_antitone hd_anti
    have hb_iff : ∀ j : Fin n, j.1 < b ↔ v ≤ d j := fun _ ↦
      Tuple.lt_card_ge_iff_apply_ge_of_antitone hd_anti
    have ha_lt_q : a < q := by
      have hnot : ¬ (q - 1 < a) := fun hlt ↦ lt_irrefl v ((ha_iff ⟨q - 1, by omega⟩).mp hlt)
      omega
    have hq_le_b : q ≤ b := by
      have hlt : q - 1 < b := (hb_iff ⟨q - 1, by omega⟩).mpr le_rfl
      omega
    have hb_le_n : b ≤ n := by
      simpa only [Fintype.card_fin] using Finset.card_le_univ
        (Finset.univ.filter fun j : Fin n ↦ v ≤ d j)
    have hap : a ≤ p := by omega
    have hpb : p < b := by omega
    have hcol_le : ∀ j : Fin n, col_right j ≤ d j := fun j ↦ by
      dsimp only [col_right]
      split_ifs with h
      · rcases h with hja | ⟨_, hjb⟩
        · have := (ha_iff j).mp hja; omega
        · have := (hb_iff j).mp hjb; omega
      · exact Nat.zero_le _
    have hcol_sum : ∑ j : Fin n, col_right j = q := by
      dsimp only [col_right]
      rw [Finset.sum_boole, Nat.cast_id]
      have hdisj : Disjoint (Finset.univ.filter fun j : Fin n ↦ j.1 < a)
          (Finset.univ.filter fun j : Fin n ↦ p ≤ j.1 ∧ j.1 < b) := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        omega
      have hunion : (Finset.univ.filter fun j : Fin n ↦ j.1 < a ∨ p ≤ j.1 ∧ j.1 < b) =
          (Finset.univ.filter fun j : Fin n ↦ j.1 < a) ∪
            (Finset.univ.filter fun j : Fin n ↦ p ≤ j.1 ∧ j.1 < b) := by
        ext j
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hunion, Finset.card_union_of_disjoint hdisj, card_filter_lt_val_fin (by omega : a ≤ n),
        card_filter_Ico_fin (le_of_lt hpb) hb_le_n]
      omega
    have hd_right_anti : Antitone d_right :=
      antitone_sub_block hd_anti ha_iff hb_iff (fun _ ↦ rfl)
    have hd'_eq : TauCeti.decSort (fun u ↦ n - indU' u) = d_right := by
      rw [← TauCeti.decSort_comp_perm _ π, hperm_left]
      exact greedy_decSort_sub_eq_right ha_iff hb_iff ha_lt_q hq_le_b hb_le_n rfl
        (fun _ ↦ rfl) hd_right_anti
    have hsum' : ∑ j : Fin n, d_right j =
        ∑ t : Fin (n - (k + 1)), r ⟨(k + 1) + t.1, by omega⟩ := by
      have hadd : ∑ j : Fin n, d_right j + ∑ j : Fin n, col_right j = ∑ j : Fin n, d j := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (hcol_le j)
      have hs := hsum
      rw [sum_tail_succ hk r] at hs
      change ∑ j : Fin n, d j = _ at hs
      omega
    refine ⟨hindU'_le, ?_, ?_⟩
    · rw [hd'_eq]
      exact hsum'
    · intro m hm
      rw [hd'_eq]
      exact greedyStep_prefix_invariant hk (fun _ ↦ rfl) ha_iff hb_iff ha_lt_q hq_le_b hb_le_n
        hap hpb hcol_le hcol_sum rfl hpref m hm

end GreedyInvariant

/-! ### 3. Unconditional Correctness of Arbitrary Greedy Runs and Section 5 Conjecture -/

section GreedyTheorem

private lemma isGreedyTypeIIRun_indU_eq_sum {n : ℕ} {s : Fin n → ℕ}
    {C : Matrix (Fin n) (Fin n) ℕ} {indU : Fin (n + 1) → Fin n → ℕ}
    {π : Fin n → Equiv.Perm (Fin n)} (hind0 : indU 0 = s)
    (hC : ∀ i j : Fin n, C i j = greedyRow (π i) (complementScore s i) j)
    (hstep : ∀ i : Fin n,
      indU i.succ = greedyNextIndU (indU i.castSucc) (π i) (complementScore s i))
    (k : ℕ) (hk : k ≤ n) (u : Fin n) :
    indU ⟨k, Nat.lt_succ_of_le hk⟩ u = s u + ∑ i : Fin n with i.1 < k, C i u := by
  induction k with
  | zero =>
    change indU 0 u = s u + _
    rw [hind0]
    simp
  | succ k ih =>
    have hk_lt : k < n := hk
    have hk_le : k ≤ n := hk_lt.le
    let i : Fin n := ⟨k, hk_lt⟩
    have hi_step := congr_fun (hstep i) u
    have hi_succ : (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)) = i.succ := rfl
    have hi_cast : (⟨k, Nat.lt_succ_of_le hk_le⟩ : Fin (n + 1)) = i.castSucc := rfl
    rw [hi_succ, hi_step, greedyNextIndU_apply, ← hi_cast, ih hk_le, ← hC i u]
    have hfilt : (Finset.univ.filter fun j : Fin n ↦ j.1 < k + 1) =
        insert i (Finset.univ.filter fun j : Fin n ↦ j.1 < k) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, i]
      omega
    have hi_not : i ∉ Finset.univ.filter fun j : Fin n ↦ j.1 < k := by simp [i]
    rw [hfilt, Finset.sum_insert hi_not]
    omega

/-- Every entry of a matrix `C` produced by `IsGreedyTypeIIRun s C` is `0` or `1`. -/
theorem IsGreedyTypeIIRun.zero_or_one {n : ℕ} {s : Fin n → ℕ} {C : Matrix (Fin n) (Fin n) ℕ}
    (hrun : IsGreedyTypeIIRun s C) (i j : Fin n) : C i j = 0 ∨ C i j = 1 := by
  obtain ⟨_, π, _, _, hC, _⟩ := hrun
  rw [hC i j, greedyRow_apply]
  split_ifs <;> simp

/-- Every row sum of a matrix `C` produced by `IsGreedyTypeIIRun s C` equals `complementScore s i`.
-/
theorem IsGreedyTypeIIRun.rowSum_eq {n : ℕ} {s : Fin n → ℕ} {C : Matrix (Fin n) (Fin n) ℕ}
    (hrun : IsGreedyTypeIIRun s C) (i : Fin n) :
    ∑ j : Fin n, C i j = complementScore s i := by
  obtain ⟨_, π, _, _, hC, _⟩ := hrun
  calc ∑ j : Fin n, C i j
      = ∑ j : Fin n, greedyRow (π i) (complementScore s i) j :=
        Finset.sum_congr rfl fun j _ ↦ hC i j
    _ = ∑ k : Fin n, greedyRow (π i) (complementScore s i) (π i k) :=
        (Equiv.sum_comp (π i) _).symm
    _ = ∑ k : Fin n, if k.1 < complementScore s i then 1 else 0 := by
        simp only [greedyRow_apply_perm]
    _ = #(Finset.univ.filter fun k : Fin n ↦ k.1 < complementScore s i) := by
        rw [Finset.sum_boole, Nat.cast_id]
    _ = complementScore s i := card_filter_lt_val_fin (complementScore_le s i)

/-- **Unconditional column-sum invariant for any tie-breaking greedy run**: if `s : Fin n → ℕ` is
nondecreasing with `s i ≤ n` and `complementScore s` satisfies the Gale--Ryser criterion, then
every matrix `C` arising from `IsGreedyTypeIIRun s C` has `j`-th column sum equal to
`complementScore s j`. -/
theorem IsGreedyTypeIIRun.colSum_eq {n : ℕ} {s : Fin n → ℕ} {C : Matrix (Fin n) (Fin n) ℕ}
    (hs_mono : Monotone s) (hs_le : ∀ i, s i ≤ n)
    (hgr : SatisfiesGaleRyserCriterion (complementScore s))
    (hrun : IsGreedyTypeIIRun s C) (j : Fin n) :
    ∑ i : Fin n, C i j = complementScore s j := by
  obtain ⟨indU, π, hind0, hmono, hC, hstep⟩ := hrun
  let r := complementScore s
  have hr_anti : Antitone r := antitone_complementScore hs_mono
  have hinv : ∀ k : ℕ, (hk : k ≤ n) →
      (∀ u : Fin n, indU ⟨k, Nat.lt_succ_of_le hk⟩ u ≤ n) ∧
        (∑ l : Fin n, TauCeti.decSort (fun u ↦ n - indU ⟨k, Nat.lt_succ_of_le hk⟩ u) l =
          ∑ t : Fin (n - k), r ⟨k + t.1, by omega⟩) ∧
        (∀ m ≤ n, TauCeti.prefixSum m
            (TauCeti.decSort (fun u ↦ n - indU ⟨k, Nat.lt_succ_of_le hk⟩ u)) ≤
          ∑ t : Fin (n - k), min m (r ⟨k + t.1, by omega⟩)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 : (⟨0, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)) = 0 := rfl
      have hr_eq : (fun u ↦ n - indU 0 u) = r := by
        ext u
        change n - indU 0 u = n - s u
        rw [hind0]
      have hdec : TauCeti.decSort (fun u ↦ n - indU 0 u) = r := by
        rw [hr_eq]
        exact TauCeti.decSort_eq_self_of_antitone hr_anti
      rw [h0]
      refine ⟨fun u ↦ by rw [hind0]; exact hs_le u, ?_, ?_⟩
      · rw [hdec]
        refine Fintype.sum_equiv (finCongr (Nat.sub_zero n).symm) _ _ fun l ↦ ?_
        simp
      · intro m hm
        rw [hdec]
        have heq_rhs : (∑ t : Fin (n - 0), min m (r ⟨0 + t.1, by omega⟩)) =
            ∑ l : Fin n, min (r l) m := by
          refine Fintype.sum_equiv (finCongr (Nat.sub_zero n)) _ _ fun t ↦ ?_
          simp [min_comm]
        rw [heq_rhs]
        rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · simp
        · rw [TauCeti.prefixSum_def]
          exact (satisfiesGaleRyserCriterion_iff.mp hgr) m hmpos hm
    | succ k ih =>
      intro hk1
      have hk_lt : k < n := hk1
      obtain ⟨ih_le, ih_sum, ih_pref⟩ := ih hk_lt.le
      let i : Fin n := ⟨k, hk_lt⟩
      have hi_cast : (⟨k, Nat.lt_succ_of_le hk_lt.le⟩ : Fin (n + 1)) = i.castSucc := rfl
      have hi_succ : (⟨k + 1, Nat.lt_succ_of_le hk1⟩ : Fin (n + 1)) = i.succ := rfl
      let d : Fin n → ℕ := fun l ↦ n - indU i.castSucc (π i l)
      have hd_anti : Antitone d := fun l₁ l₂ hl ↦ Nat.sub_le_sub_left (hmono i hl) n
      have hdec_k : TauCeti.decSort (fun u ↦ n - indU i.castSucc u) = d := by
        rw [← TauCeti.decSort_comp_perm _ (π i)]
        exact TauCeti.decSort_eq_self_of_antitone hd_anti
      rw [hi_cast, hdec_k] at ih_sum ih_pref
      have hstep_res := greedyStep_invariant hk_lt (hi_cast ▸ ih_le) (hmono i)
        (complementScore_le s i) ih_sum ih_pref
      rw [hi_succ, hstep i]
      exact hstep_res
  obtain ⟨hn_le, hn_sum, _⟩ := hinv n le_rfl
  have hsum_zero : ∑ u : Fin n, (n - indU ⟨n, Nat.lt_succ_of_le le_rfl⟩ u) = 0 := by
    rw [← TauCeti.sum_decSort, hn_sum]
    simp
  have hzero : n - indU ⟨n, Nat.lt_succ_of_le le_rfl⟩ j = 0 :=
    (Finset.sum_eq_zero_iff.mp hsum_zero) j (Finset.mem_univ j)
  have hle_j : indU ⟨n, Nat.lt_succ_of_le le_rfl⟩ j ≤ n := hn_le j
  have heq_n : indU ⟨n, Nat.lt_succ_of_le le_rfl⟩ j = n := by omega
  have heq_sum := isGreedyTypeIIRun_indU_eq_sum hind0 hC hstep n le_rfl j
  have hfilt_univ : (Finset.univ.filter fun i : Fin n ↦ i.1 < n) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ ↦ i.isLt
  rw [hfilt_univ, heq_n] at heq_sum
  have hsj : s j ≤ n := hs_le j
  rw [complementScore_apply]
  omega

/-- Every valid greedy run on a tournament score sequence `s` has column sums equal to
`complementScore s`. -/
theorem IsGreedyTypeIIRun.colSum_eq_of_isTournamentScoreSeq {n : ℕ} {s : Fin n → ℕ}
    {C : Matrix (Fin n) (Fin n) ℕ} (hs : IsTournamentScoreSeq s)
    (hrun : IsGreedyTypeIIRun s C) (j : Fin n) :
    ∑ i : Fin n, C i j = complementScore s j :=
  hrun.colSum_eq hs.monotone (fun i ↦ (hs.lt_card i).le)
    (satisfiesGaleRyserCriterion_of_satisfiesGriggsReidCondition
      hs.satisfiesComplementLandau (isTournamentScoreSeq_satisfiesGriggsReidCondition hs)) j

/-- Every entry of `greedyTypeIIMatrixFin s` is `0` or `1`. -/
theorem greedyTypeIIMatrixFin_zero_or_one {n : ℕ} (s : Fin n → ℕ) (i j : Fin n) :
    greedyTypeIIMatrixFin s i j = 0 ∨ greedyTypeIIMatrixFin s i j = 1 := by
  rw [greedyTypeIIMatrixFin_apply, greedyRow_apply]
  split_ifs <;> simp

/-- Every `i`-th row sum of `greedyTypeIIMatrixFin s` equals `complementScore s i`. -/
theorem greedyTypeIIMatrixFin_rowSum_eq {n : ℕ} (s : Fin n → ℕ) (i : Fin n) :
    ∑ j : Fin n, greedyTypeIIMatrixFin s i j = complementScore s i := by
  let π := (greedyState s i.1).2
  calc ∑ j : Fin n, greedyTypeIIMatrixFin s i j
      = ∑ k : Fin n, greedyTypeIIMatrixFin s i (π k) := (Equiv.sum_comp π _).symm
    _ = ∑ k : Fin n, if k.1 < complementScore s i then 1 else 0 := by
        simp only [greedyTypeIIMatrixFin_apply, π, greedyRow_apply_perm]
    _ = #(Finset.univ.filter fun k : Fin n ↦ k.1 < complementScore s i) := by
        rw [Finset.sum_boole, Nat.cast_id]
    _ = complementScore s i := card_filter_lt_val_fin (complementScore_le s i)

/-- Every `j`-th column sum of `greedyTypeIIMatrixFin s` equals `complementScore s j` whenever `s`
is nondecreasing, bounded by `n`, and `complementScore s` satisfies the Gale--Ryser criterion. -/
theorem greedyTypeIIMatrixFin_colSum_eq {n : ℕ} {s : Fin n → ℕ} (hs_mono : Monotone s)
    (hs_le : ∀ i, s i ≤ n) (hgr : SatisfiesGaleRyserCriterion (complementScore s)) (j : Fin n) :
    ∑ i : Fin n, greedyTypeIIMatrixFin s i j = complementScore s j :=
  (isGreedyTypeIIRun_greedyTypeIIMatrixFin hs_mono).colSum_eq hs_mono hs_le hgr j

/-- Every `j`-th column sum of `greedyTypeIIMatrixFin s` equals `complementScore s j` for any
tournament score sequence `s`. -/
theorem IsTournamentScoreSeq.greedyTypeIIMatrixFin_colSum_eq {n : ℕ} {s : Fin n → ℕ}
    (hs : IsTournamentScoreSeq s) (j : Fin n) :
    ∑ i : Fin n, greedyTypeIIMatrixFin s i j = complementScore s j :=
  (isGreedyTypeIIRun_greedyTypeIIMatrixFin hs.monotone).colSum_eq_of_isTournamentScoreSeq hs j

section TournamentConjecture

universe u

variable {V : Type*}

/-- Every entry of `greedyTypeIIMatrix D` is `0` or `1`. -/
theorem greedyTypeIIMatrix_zero_or_one [Fintype V] (D : Digraph V) (v u : V) :
    greedyTypeIIMatrix D v u = 0 ∨ greedyTypeIIMatrix D v u = 1 :=
  greedyTypeIIMatrixFin_zero_or_one D.scoreSeq _ _

/-- Every `v`-th row sum of `greedyTypeIIMatrix D` equals `Fintype.card V - D.outDegree v`. -/
theorem greedyTypeIIMatrix_rowSum_eq [Fintype V] (D : Digraph V) (v : V) :
    ∑ u : V, greedyTypeIIMatrix D v u = Fintype.card V - D.outDegree v := by
  let e := greedyVertexEquiv D
  let i := e.symm v
  have hsum : ∑ u : V, greedyTypeIIMatrix D v u =
      ∑ j : Fin (Fintype.card V), greedyTypeIIMatrixFin D.scoreSeq i j := by
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [greedyTypeIIMatrix_apply, e, i]
  rw [hsum, greedyTypeIIMatrixFin_rowSum_eq, complementScore_apply,
    ← outDegree_greedyVertexEquiv D i]
  simp [i, e]

/-- Every `u`-th column sum of `greedyTypeIIMatrix D` equals `Fintype.card V - D.outDegree u` when
`D` is a finite tournament. -/
theorem IsTournament.greedyTypeIIMatrix_colSum_eq [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) (u : V) :
    ∑ v : V, greedyTypeIIMatrix D v u = Fintype.card V - D.outDegree u := by
  let e := greedyVertexEquiv D
  let j := e.symm u
  have hsum : ∑ v : V, greedyTypeIIMatrix D v u =
      ∑ i : Fin (Fintype.card V), greedyTypeIIMatrixFin D.scoreSeq i j := by
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [greedyTypeIIMatrix_apply, e, j]
  rw [hsum, (isTournamentScoreSeq_scoreSeq hD).greedyTypeIIMatrixFin_colSum_eq j,
    complementScore_apply, ← outDegree_greedyVertexEquiv D j]
  simp [j, e]

/-- **Arbitrary tie-breaking theorem for Section 5**: for any finite tournament `D`, any
outdegree-sorted vertex labeling `e : Fin (Fintype.card V) ≃ V`, and any matrix `C : Matrix V V ℕ`
produced by a valid greedy run `IsGreedyTypeIIRun D.scoreSeq (C.submatrix e e)` with arbitrary
tie-breaking at step (iii), `typeIIBlockTournament D C` is a Type-II regular tournament. -/
theorem IsGreedyTypeIIRun.typeIIBlockTournament_isTypeIIRegularTournament [Fintype V]
    {D : Digraph V} (hD : D.IsTournament) {e : Fin (Fintype.card V) ≃ V}
    (he : ∀ i, D.outDegree (e i) = D.scoreSeq i) {C : Matrix V V ℕ}
    (hrun : IsGreedyTypeIIRun D.scoreSeq (C.submatrix e e)) :
    (typeIIBlockTournament D C).IsTypeIIRegularTournament := by
  have hC : ∀ v u : V, C v u = 0 ∨ C v u = 1 := fun v u ↦ by
    have h01 := hrun.zero_or_one (e.symm v) (e.symm u)
    simpa [Matrix.submatrix_apply] using h01
  rw [hD.typeIIBlockTournament_isTypeIIRegularTournament_iff hC]
  refine ⟨fun v ↦ ?_, fun u ↦ ?_⟩
  · have hrow : ∑ u : V, C v u =
        ∑ j : Fin (Fintype.card V), (C.submatrix e e) (e.symm v) j := by
      rw [← e.sum_comp]
      simp [Matrix.submatrix_apply]
    rw [hrow, hrun.rowSum_eq (e.symm v), complementScore_apply, ← he (e.symm v)]
    simp
  · have hcol : ∑ v : V, C v u =
        ∑ i : Fin (Fintype.card V), (C.submatrix e e) i (e.symm u) := by
      rw [← e.sum_comp]
      simp [Matrix.submatrix_apply]
    rw [hcol, hrun.colSum_eq_of_isTournamentScoreSeq (isTournamentScoreSeq_scoreSeq hD) (e.symm u),
      complementScore_apply, ← he (e.symm u)]
    simp

/-- For any finite tournament `D`, `greedyTypeIITournament D` is a tournament. -/
theorem greedyTypeIITournament_isTournament [Fintype V] {D : Digraph V} (hD : D.IsTournament) :
    (greedyTypeIITournament D).IsTournament :=
  hD.typeIIBlockTournament_isTournament

/-- For any finite tournament `D`, `greedyTypeIITournament D` is a Type-II regular tournament. -/
theorem greedyTypeIITournament_isTypeIIRegularTournament [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) : (greedyTypeIITournament D).IsTypeIIRegularTournament := by
  have hsub : (greedyTypeIIMatrix D).submatrix (greedyVertexEquiv D) (greedyVertexEquiv D) =
      greedyTypeIIMatrixFin D.scoreSeq := by
    ext i j
    simp [greedyTypeIIMatrix_apply]
  have hrun : IsGreedyTypeIIRun D.scoreSeq
      ((greedyTypeIIMatrix D).submatrix (greedyVertexEquiv D) (greedyVertexEquiv D)) := by
    rw [hsub]
    exact isGreedyTypeIIRun_greedyTypeIIMatrixFin D.scoreSeq_monotone
  exact hrun.typeIIBlockTournament_isTypeIIRegularTournament hD
    (outDegree_greedyVertexEquiv D)

/-- For any finite tournament `D`, `greedyTypeIITournament D` is a regular tournament. -/
theorem greedyTypeIITournament_isRegularTournament [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) : (greedyTypeIITournament D).IsRegularTournament :=
  (greedyTypeIITournament_isTypeIIRegularTournament hD).isRegularTournament

/-- Nonemptiness of the canonical embedding `D.Embedding (greedyTypeIITournament D)`. -/
theorem greedyTypeIITournament_embedding [Fintype V] (D : Digraph V) :
    Nonempty (D.Embedding (greedyTypeIITournament D)) :=
  ⟨D.greedyTypeIITournamentEmbedding⟩

/-- The vertex type of `greedyTypeIITournament D` has cardinality `2 * Fintype.card V + 1`. -/
theorem greedyTypeIITournament_card [Fintype V] :
    Fintype.card (V ⊕ V ⊕ Unit) = 2 * Fintype.card V + 1 := by
  simp only [Fintype.card_sum, Fintype.card_unique]
  ring

/-- **Resolution of the Section 5 Conjecture**: for every finite tournament `D` on `V`, Section 5's
greedy algorithm constructs a Type-II regular tournament `R = greedyTypeIITournament D` on
`2 * Fintype.card V + 1` vertices containing `D` as a subtournament. -/
theorem exists_typeII_of_greedyAlgorithm {V : Type u} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) :
    ∃ (W : Type u) (_ : Fintype W) (R : Digraph W),
      R.IsTypeIIRegularTournament ∧ Fintype.card W = 2 * Fintype.card V + 1 ∧
        Nonempty (D.Embedding R) :=
  ⟨V ⊕ V ⊕ Unit, inferInstance, greedyTypeIITournament D,
    greedyTypeIITournament_isTypeIIRegularTournament hD,
    greedyTypeIITournament_card,
    greedyTypeIITournament_embedding D⟩

end TournamentConjecture

end GreedyTheorem

/-! ### 4. Concrete Witnesses -/

section Witnesses

/-- Applying `greedyTypeIITournament` to `cycTournamentFinThree` yields a `7`-vertex Type-II
regular tournament containing `cycTournamentFinThree` as a subtournament. -/
theorem isTypeIIRegularTournament_greedyTypeIITournament_cycTournamentFinThree :
    (greedyTypeIITournament cycTournamentFinThree).IsTypeIIRegularTournament ∧
      Fintype.card (Fin 3 ⊕ Fin 3 ⊕ Unit) = 7 ∧
      Nonempty (cycTournamentFinThree.Embedding (greedyTypeIITournament cycTournamentFinThree)) :=
  ⟨greedyTypeIITournament_isTypeIIRegularTournament isTournament_cycTournamentFinThree,
    greedyTypeIITournament_card,
    greedyTypeIITournament_embedding cycTournamentFinThree⟩

/-- Applying `greedyTypeIITournament` to the non-regular transitive tournament
`ofLinearOrder (Fin 3)` yields a `7`-vertex Type-II regular tournament containing it as a
subtournament. -/
theorem isTypeIIRegularTournament_greedyTypeIITournament_ofLinearOrder_fin3 :
    (greedyTypeIITournament
        (ofLinearOrder (inferInstance : LinearOrder (Fin 3)))).IsTypeIIRegularTournament ∧
      Fintype.card (Fin 3 ⊕ Fin 3 ⊕ Unit) = 7 ∧
      Nonempty ((ofLinearOrder (inferInstance : LinearOrder (Fin 3))).Embedding
        (greedyTypeIITournament (ofLinearOrder (inferInstance : LinearOrder (Fin 3))))) :=
  ⟨greedyTypeIITournament_isTypeIIRegularTournament (isTournament_ofLinearOrder _),
    greedyTypeIITournament_card,
    greedyTypeIITournament_embedding _⟩

private lemma greedyState_perm_eq_refl_three {s : Fin 3 → ℕ}
    (hm0 : Monotone (greedyNextIndU s (Equiv.refl (Fin 3)) (complementScore s ⟨0, by decide⟩)))
    (hm1 : Monotone (greedyNextIndU
      (greedyNextIndU s (Equiv.refl (Fin 3)) (complementScore s ⟨0, by decide⟩))
      (Equiv.refl (Fin 3)) (complementScore s ⟨1, by decide⟩))) :
    (greedyState s 0).2 = Equiv.refl (Fin 3) ∧
      (greedyState s 1).2 = Equiv.refl (Fin 3) ∧
      (greedyState s 2).2 = Equiv.refl (Fin 3) := by
  have hp0 : (greedyState s 0).2 = Equiv.refl (Fin 3) := rfl
  have hp1 : (greedyState s 1).2 = Equiv.refl (Fin 3) := by
    rw [greedyState_succ_of_lt s (by decide : 0 < 3), greedyStep_snd, hp0]
    exact Tuple.sort_eq_refl_iff_monotone.mpr hm0
  have hind1 : (greedyState s 1).1 =
      greedyNextIndU s (Equiv.refl (Fin 3)) (complementScore s ⟨0, by decide⟩) := by
    rw [greedyState_succ_of_lt s (by decide : 0 < 3), greedyStep_fst, hp0]
    rfl
  have hp2 : (greedyState s 2).2 = Equiv.refl (Fin 3) := by
    rw [greedyState_succ_of_lt s (by decide : 1 < 3), greedyStep_snd, hp1, hind1]
    exact Tuple.sort_eq_refl_iff_monotone.mpr hm1
  exact ⟨hp0, hp1, hp2⟩

/-- Explicit evaluation of `greedyTypeIIMatrixFin` on the transitive `3`-score sequence `![0, 1, 2]`
and the regular `3`-score sequence `![1, 1, 1]`. -/
theorem greedyTypeIIMatrixFin_fin3_witnesses :
    greedyTypeIIMatrixFin ![0, 1, 2] =
      (Matrix.of fun i j : Fin 3 ↦ if i.1 + j.1 < 3 then 1 else 0) ∧
    (∀ i : Fin 3, ∑ j : Fin 3, greedyTypeIIMatrixFin ![1, 1, 1] i j = 2) ∧
    (∀ j : Fin 3, ∑ i : Fin 3, greedyTypeIIMatrixFin ![1, 1, 1] i j = 2) := by
  have hm0 : Monotone (greedyNextIndU ![0, 1, 2] (Equiv.refl (Fin 3))
      (complementScore ![0, 1, 2] ⟨0, by decide⟩)) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [greedyNextIndU_apply]
  have hm1 : Monotone (greedyNextIndU
      (greedyNextIndU ![0, 1, 2] (Equiv.refl (Fin 3)) (complementScore ![0, 1, 2] ⟨0, by decide⟩))
      (Equiv.refl (Fin 3)) (complementScore ![0, 1, 2] ⟨1, by decide⟩)) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [greedyNextIndU_apply]
  obtain ⟨hp0, hp1, hp2⟩ := greedyState_perm_eq_refl_three hm0 hm1
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i
    · simp only [greedyTypeIIMatrixFin_apply, Matrix.of_apply, hp0, greedyRow_apply,
        Equiv.refl_symm, Equiv.refl_apply, complementScore_apply]
      fin_cases j <;> decide
    · simp only [greedyTypeIIMatrixFin_apply, Matrix.of_apply, hp1, greedyRow_apply,
        Equiv.refl_symm, Equiv.refl_apply, complementScore_apply]
      fin_cases j <;> decide
    · simp only [greedyTypeIIMatrixFin_apply, Matrix.of_apply, hp2, greedyRow_apply,
        Equiv.refl_symm, Equiv.refl_apply, complementScore_apply]
      fin_cases j <;> decide
  · intro i
    rw [greedyTypeIIMatrixFin_rowSum_eq]
    fin_cases i <;> decide
  · intro j
    rw [griggsReidNext_fin3_regular.1.greedyTypeIIMatrixFin_colSum_eq]
    fin_cases j <;> decide

/-- Explicit `Fin 4` witness on the nontransitive score sequence `![1, 1, 2, 2]`, where the greedy
algorithm encounters tie-breaking and produces `{0, 1}` row and column sums `![3, 3, 2, 2]`. -/
theorem greedyTypeIIMatrixFin_fin4_nontransitive :
    (∀ i j : Fin 4,
      greedyTypeIIMatrixFin ![1, 1, 2, 2] i j = 0 ∨
        greedyTypeIIMatrixFin ![1, 1, 2, 2] i j = 1) ∧
    (∀ i : Fin 4,
      ∑ j : Fin 4, greedyTypeIIMatrixFin ![1, 1, 2, 2] i j = complementScore ![1, 1, 2, 2] i) ∧
    (∀ j : Fin 4,
      ∑ i : Fin 4, greedyTypeIIMatrixFin ![1, 1, 2, 2] i j = complementScore ![1, 1, 2, 2] j) :=
  ⟨greedyTypeIIMatrixFin_zero_or_one _,
    greedyTypeIIMatrixFin_rowSum_eq _,
    griggsReidNext_fin4_nontransitive.1.greedyTypeIIMatrixFin_colSum_eq⟩

/-- Non-canonical tie-breaking witness on `cycTournamentFinThree`: choosing non-identity
tie-breaking permutations at step (iii) produces the off-diagonal matrix `C ≠ greedyTypeIIMatrixFin
![1, 1, 1]`, which still yields a `7`-vertex Type-II regular tournament via
`IsGreedyTypeIIRun`. -/
theorem isTypeIIRegularTournament_nontrivial_tieBreak_cycTournamentFinThree :
    let C : Matrix (Fin 3) (Fin 3) ℕ := Matrix.of fun i j ↦ if i = j then 0 else 1
    IsGreedyTypeIIRun ![1, 1, 1] C ∧
      C ≠ greedyTypeIIMatrixFin ![1, 1, 1] ∧
      (typeIIBlockTournament cycTournamentFinThree C).IsTypeIIRegularTournament := by
  let C : Matrix (Fin 3) (Fin 3) ℕ := Matrix.of fun i j ↦ if i = j then 0 else 1
  let π0 : Equiv.Perm (Fin 3) :=
    ⟨![1, 2, 0], ![2, 0, 1],
      fun i ↦ by fin_cases i <;> decide,
      fun i ↦ by fin_cases i <;> decide⟩
  let π1 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let π2 : Equiv.Perm (Fin 3) := Equiv.refl (Fin 3)
  let π : Fin 3 → Equiv.Perm (Fin 3) := ![π0, π1, π2]
  let indU : Fin 4 → Fin 3 → ℕ :=
    ![![1, 1, 1], ![1, 2, 2], ![2, 2, 3], ![3, 3, 3]]
  have hrun : IsGreedyTypeIIRun ![1, 1, 1] C := by
    refine ⟨indU, π, rfl, ?_, ?_, ?_⟩
    · intro i a b hab
      fin_cases i <;> fin_cases a <;> fin_cases b <;> revert hab <;> decide
    · intro i j
      fin_cases i <;> fin_cases j <;> decide
    · intro i
      ext j
      fin_cases i <;> fin_cases j <;> decide
  have hne : C ≠ greedyTypeIIMatrixFin ![1, 1, 1] := by
    intro heq
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℕ ↦ M 0 0) heq
    have hval : greedyTypeIIMatrixFin ![1, 1, 1] 0 0 = 1 := by
      rw [greedyTypeIIMatrixFin_apply]
      have hst : (greedyState ![1, 1, 1] (0 : Fin 3).1).2 = Equiv.refl (Fin 3) := rfl
      rw [hst]
      decide
    have hC00 : C 0 0 = 0 := by decide
    omega
  have hout : ∀ i : Fin 3, cycTournamentFinThree.outDegree i = 1 := by
    intro i
    have hm := isRegularTournament_cycTournamentFinThree.two_mul_outDegree i
    rw [Fintype.card_fin] at hm
    omega
  refine ⟨hrun, hne, ?_⟩
  rw [isTournament_cycTournamentFinThree.typeIIBlockTournament_isTypeIIRegularTournament_iff
    hrun.zero_or_one]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [hrun.rowSum_eq i, Fintype.card_fin, hout i]
    fin_cases i <;> decide
  · rw [hrun.colSum_eq_of_isTournamentScoreSeq griggsReidNext_fin3_regular.1 j,
      Fintype.card_fin, hout j]
    fin_cases j <;> decide

/-- Sharpness witness: for the non-tournament sequence `![0, 0, 3]` whose complement `![3, 3, 0]`
violates the Gale--Ryser criterion, `greedyTypeIIMatrixFin ![0, 0, 3]` does not achieve column sum
`complementScore ![0, 0, 3] 0 = 3`. -/
theorem not_colSum_greedyTypeIIMatrixFin_bad_fin3 :
    ∑ i : Fin 3, greedyTypeIIMatrixFin ![0, 0, 3] i 0 ≠ complementScore ![0, 0, 3] 0 := by
  have hm0 : Monotone (greedyNextIndU ![0, 0, 3] (Equiv.refl (Fin 3))
      (complementScore ![0, 0, 3] ⟨0, by decide⟩)) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [greedyNextIndU_apply]
  have hm1 : Monotone (greedyNextIndU
      (greedyNextIndU ![0, 0, 3] (Equiv.refl (Fin 3)) (complementScore ![0, 0, 3] ⟨0, by decide⟩))
      (Equiv.refl (Fin 3)) (complementScore ![0, 0, 3] ⟨1, by decide⟩)) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [greedyNextIndU_apply]
  obtain ⟨hp0, hp1, hp2⟩ := greedyState_perm_eq_refl_three hm0 hm1
  have hsum : ∑ i : Fin 3, greedyTypeIIMatrixFin ![0, 0, 3] i 0 = 2 := by
    rw [Fin.sum_univ_three]
    change greedyTypeIIMatrixFin ![0, 0, 3] 0 0 +
      greedyTypeIIMatrixFin ![0, 0, 3] 1 0 +
      greedyTypeIIMatrixFin ![0, 0, 3] 2 0 = 2
    have h0 : (greedyState ![0, 0, 3] (0 : Fin 3).1).2 = Equiv.refl (Fin 3) := hp0
    have h1 : (greedyState ![0, 0, 3] (1 : Fin 3).1).2 = Equiv.refl (Fin 3) := hp1
    have h2 : (greedyState ![0, 0, 3] (2 : Fin 3).1).2 = Equiv.refl (Fin 3) := hp2
    rw [greedyTypeIIMatrixFin_apply, greedyTypeIIMatrixFin_apply, greedyTypeIIMatrixFin_apply,
      h0, h1, h2]
    simp only [greedyRow_apply, Equiv.refl_symm, Equiv.refl_apply, complementScore_apply]
    decide
  rw [hsum]
  decide

end Witnesses

end Digraph
