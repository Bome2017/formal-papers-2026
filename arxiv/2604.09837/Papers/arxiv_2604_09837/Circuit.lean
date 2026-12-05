module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Itay Hen, "Planted-solution SAT and Ising
   benchmarks from integer factorization", arXiv:2604.09837, https://arxiv.org/abs/2604.09837.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2604_09837.Binary
public import Papers.arxiv_2604_09837.Scaling

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary Multiplication Circuit, Half-Adder Contraction, and Soundness

This module formalizes the binary shift-and-add multiplication circuit and half-adder column
contraction pipeline of Section 2.1 (`subsec:clause_generation`) of Itay Hen, *"Planted-solution
SAT and Ising benchmarks from integer factorization"* (`arXiv:2604.09837`).

## Main definitions

- `Papers.arxiv_2604_09837.MulVar`: Boolean variable set (input bits `p_i, q_j`, partial
  products `a_{ij}`, column contraction sums, and column contraction carries).
- `Papers.arxiv_2604_09837.colEntries`, `Papers.arxiv_2604_09837.colWire`,
  `Papers.arxiv_2604_09837.colStepInput`, `Papers.arxiv_2604_09837.finalWire`: explicit
  column-by-column wiring of the half-adder contraction schedule.
- `Papers.arxiv_2604_09837.mulSystem`: complete pre-reduction `ConstraintSystem (MulVar n_p n_q)`.
- `Papers.arxiv_2604_09837.plantedAssignment`: canonical circuit evaluation determined by any
  pair of input bit vectors `(pBits, qBits)`.

## Main results

- `card_mulVar`, `card_mulVar_symm`, `mulSystem_symm_counts`: exact variable and constraint
  counts matching Table I on the actual constructed circuit.
- `mulSystem_nonDegenerate`: every AND and XOR clause connects three pairwise distinct variables.
- `half_adder_arith`, `col_sum_eq_final_add_two_carries`, `bitsToNat_finalWire_eq_mul`:
  arithmetic preservation invariant across half-adder contractions and carry promotion.
- `satisfies_mulSystem_iff` and `plantedAssignment_satisfies_mulSystem`: exact soundness and
  completeness of the multiplication constraint system.
-/

public section

namespace Papers.arxiv_2604_09837

/-! ### Helper lemma for summing over `List.finRange` -/

private theorem sum_map_finRange {m : ℕ} (f : Fin m → ℕ) :
    ((List.finRange m).map f).sum = ∑ k : Fin m, f k := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
    exact congrArg (f 0 + ·) (ih (f ∘ Fin.succ))

private theorem sum_map_eq_sum_toFinset {α : Type*} [DecidableEq α] (l : List α)
    (hl : l.Nodup) (f : α → ℕ) :
    (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert (by simpa using hl.1), ih hl.2]

/-! ### Multiplication-circuit variables (`MulVar`) and exact cardinality -/

/-- Boolean variables of the pre-reduction binary multiplication circuit for an `n_p`-bit factor
`p` and an `n_q`-bit factor `q` (Sec. 2.1): input bits `p_i`, `q_j`, partial products `a_{ij}`,
and per-column half-adder sum and carry outputs. -/
inductive MulVar (n_p n_q : ℕ) : Type
  /-- Input bit `p_i` (`0 ≤ i < n_p`). -/
  | pBit (i : Fin n_p)
  /-- Input bit `q_j` (`0 ≤ j < n_q`). -/
  | qBit (j : Fin n_q)
  /-- Partial product `a_{ij} = p_i ∧ q_j` placed in column `i + j`. -/
  | pp (i : Fin n_p) (j : Fin n_q)
  /-- Sum output of the `t`-th half-adder contraction in active column `k`. -/
  | sumVar (k : Fin (n_p * n_q)) (t : Fin (columnContractions n_p n_q k.val))
  /-- Carry output of the `t`-th half-adder contraction in column `k`, promoted to `k + 1`. -/
  | carryVar (k : Fin (n_p * n_q)) (t : Fin (columnContractions n_p n_q k.val))
deriving DecidableEq, Repr

/-- Explicit equivalence between `MulVar n_p n_q` and a finite sum of `Fin` / `Sigma` types. -/
def mulVarEquiv (n_p n_q : ℕ) :
    MulVar n_p n_q ≃
      (Fin n_p ⊕ Fin n_q) ⊕ (Fin n_p × Fin n_q) ⊕
      ((Σ k : Fin (n_p * n_q), Fin (columnContractions n_p n_q k.val)) ⊕
       (Σ k : Fin (n_p * n_q), Fin (columnContractions n_p n_q k.val))) where
  toFun
    | .pBit i => Sum.inl (Sum.inl i)
    | .qBit j => Sum.inl (Sum.inr j)
    | .pp i j => Sum.inr (Sum.inl (i, j))
    | .sumVar k t => Sum.inr (Sum.inr (Sum.inl ⟨k, t⟩))
    | .carryVar k t => Sum.inr (Sum.inr (Sum.inr ⟨k, t⟩))
  invFun
    | Sum.inl (Sum.inl i) => .pBit i
    | Sum.inl (Sum.inr j) => .qBit j
    | Sum.inr (Sum.inl (i, j)) => .pp i j
    | Sum.inr (Sum.inr (Sum.inl ⟨k, t⟩)) => .sumVar k t
    | Sum.inr (Sum.inr (Sum.inr ⟨k, t⟩)) => .carryVar k t
  left_inv v := by cases v <;> rfl
  right_inv x := by rcases x with (i | j) | ⟨i, j⟩ | (⟨k, t⟩ | ⟨k, t⟩) <;> rfl

/-- `Fintype` instance on `MulVar n_p n_q`. -/
instance instFintypeMulVar (n_p n_q : ℕ) : Fintype (MulVar n_p n_q) :=
  Fintype.ofEquiv _ (mulVarEquiv n_p n_q).symm

/-- Exact variable count of the pre-reduction multiplication circuit for arbitrary `n_p, n_q`:
`n_p + n_q + n_p * n_q + 2 * totalContractions n_p n_q`. -/
theorem card_mulVar (n_p n_q : ℕ) :
    Fintype.card (MulVar n_p n_q) =
      n_p + n_q + n_p * n_q + 2 * totalContractions n_p n_q := by
  rw [Fintype.card_congr (mulVarEquiv n_p n_q)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin]
  have hsum :
      ∑ k : Fin (n_p * n_q), columnContractions n_p n_q k.val = totalContractions n_p n_q := by
    rw [Fin.sum_univ_eq_sum_range, totalContractions_eq_sum]
  rw [hsum]
  ring

/-- In the symmetric case `n_p = n_q = d`, `Fintype.card (MulVar d d) = preRedBoolVars d`
(`= 2d + d^2 + d^2 (d - 1)^2`, Table I, Row 3). -/
theorem card_mulVar_symm (d : ℕ) :
    Fintype.card (MulVar d d) = preRedBoolVars d := by
  rw [card_mulVar, preRedBoolVars_eq_add_contractions, sq]
  ring

/-! ### Column entries, half-adder contraction, and `mulSystem` construction -/

/-- Ordered list of partial-product variables `pp i j` belonging to column `k = i + j`. -/
def ppListInCol (n_p n_q k : ℕ) : List (MulVar n_p n_q) :=
  (List.finRange n_p).flatMap fun i ↦
    ((List.finRange n_q).filter fun j ↦ decide (i.val + j.val = k)).map fun j ↦ .pp i j

/-- Membership characterization of `ppListInCol`. -/
theorem mem_ppListInCol {n_p n_q k : ℕ} {v : MulVar n_p n_q} :
    v ∈ ppListInCol n_p n_q k ↔ ∃ i j, v = .pp i j ∧ i.val + j.val = k := by
  unfold ppListInCol
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨i, j, hij, rfl⟩
    exact ⟨i, j, rfl, hij⟩
  · rintro ⟨i, j, rfl, hij⟩
    exact ⟨i, j, hij, rfl⟩

/-- `ppListInCol` has no duplicate variables. -/
theorem nodup_ppListInCol (n_p n_q k : ℕ) : (ppListInCol n_p n_q k).Nodup := by
  unfold ppListInCol
  rw [List.nodup_flatMap]
  refine ⟨fun i _ ↦ ?_, ?_⟩
  · refine ((List.nodup_finRange n_q).filter _).map ?_
    intro j₁ j₂ h
    exact (MulVar.pp.inj h).2
  · refine (List.nodup_finRange n_p).pairwise_of_forall_ne fun i₁ _ i₂ _ hne ↦ ?_
    intro v hv₁ hv₂
    simp only [List.mem_map, List.mem_filter] at hv₁ hv₂
    rcases hv₁ with ⟨j₁, _, rfl⟩
    rcases hv₂ with ⟨j₂, _, h⟩
    exact hne (MulVar.pp.inj h).1.symm

/-- Exact length of `ppListInCol`: equals `partialProductCount n_p n_q k`. -/
theorem length_ppListInCol (n_p n_q k : ℕ) :
    (ppListInCol n_p n_q k).length = partialProductCount n_p n_q k := by
  rw [partialProductCount_eq_card]
  have hcard :
      ((ppListInCol n_p n_q k).toFinset).card =
        ((Finset.univ : Finset (Fin n_p × Fin n_q)).filter
          (fun ij ↦ ij.1.val + ij.2.val = k)).card := by
    refine Finset.card_bij (fun v hv ↦ ?_) ?_ ?_ ?_
    · have hmem : v ∈ ppListInCol n_p n_q k := List.mem_toFinset.mp hv
      exact match v, hmem with
        | .pp i j, _ => (i, j)
        | .pBit _, h => absurd (mem_ppListInCol.mp h) (by rintro ⟨_, _, h0, _⟩; cases h0)
        | .qBit _, h => absurd (mem_ppListInCol.mp h) (by rintro ⟨_, _, h0, _⟩; cases h0)
        | .sumVar _ _, h => absurd (mem_ppListInCol.mp h) (by rintro ⟨_, _, h0, _⟩; cases h0)
        | .carryVar _ _, h => absurd (mem_ppListInCol.mp h) (by rintro ⟨_, _, h0, _⟩; cases h0)
    · intro v hv
      rcases mem_ppListInCol.mp (List.mem_toFinset.mp hv) with ⟨i, j, rfl, hij⟩
      simp [hij]
    · intro v₁ hv₁ v₂ hv₂ heq
      rcases mem_ppListInCol.mp (List.mem_toFinset.mp hv₁) with ⟨i₁, j₁, rfl, _⟩
      rcases mem_ppListInCol.mp (List.mem_toFinset.mp hv₂) with ⟨i₂, j₂, rfl, _⟩
      simp only [Prod.mk.injEq] at heq
      rw [heq.1, heq.2]
    · intro ij hij
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
      exact ⟨.pp ij.1 ij.2, List.mem_toFinset.mpr (mem_ppListInCol.mpr ⟨ij.1, ij.2, rfl, hij⟩),
        rfl⟩
  rw [← List.toFinset_card_of_nodup (nodup_ppListInCol n_p n_q k), hcard]

/-- Ordered list of incoming carry variables promoted from column `k - 1` into column `k`. -/
def incomingCarries (n_p n_q : ℕ) (k : Fin (n_p * n_q)) : List (MulVar n_p n_q) :=
  if hk : k.val = 0 then
    []
  else
    (List.finRange (columnContractions n_p n_q (k.val - 1))).map fun t ↦
      .carryVar ⟨k.val - 1, by omega⟩ t

/-- Exact length of `incomingCarries`. -/
theorem length_incomingCarries (n_p n_q : ℕ) (k : Fin (n_p * n_q)) :
    (incomingCarries n_p n_q k).length =
      if k.val = 0 then 0 else columnContractions n_p n_q (k.val - 1) := by
  unfold incomingCarries
  split_ifs with hk
  · rfl
  · simp

/-- `incomingCarries` has no duplicate variables. -/
theorem nodup_incomingCarries (n_p n_q : ℕ) (k : Fin (n_p * n_q)) :
    (incomingCarries n_p n_q k).Nodup := by
  unfold incomingCarries
  split_ifs with hk
  · exact List.nodup_nil
  · refine (List.nodup_finRange _).map ?_
    intro t₁ t₂ h
    exact eq_of_heq (MulVar.carryVar.inj h).2

/-- All entries initially present in active column `k`: partial products followed by incoming
carries from column `k - 1`. -/
def colEntries (n_p n_q : ℕ) (k : Fin (n_p * n_q)) : List (MulVar n_p n_q) :=
  ppListInCol n_p n_q k.val ++ incomingCarries n_p n_q k

/-- Exact length of `colEntries`: equals `columnPop n_p n_q k.val` (Eq. (7), `eq:recurrence`). -/
theorem length_colEntries (n_p n_q : ℕ) (k : Fin (n_p * n_q)) :
    (colEntries n_p n_q k).length = columnPop n_p n_q k.val := by
  unfold colEntries
  rw [List.length_append, length_ppListInCol, length_incomingCarries]
  rcases k with ⟨k, _⟩
  cases k with
  | zero =>
    simp only [↓reduceIte, add_zero, columnPop_zero_eq]
  | succ k' =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      columnPop_succ]

/-- Every entry in `colEntries` is either a `pp` or a `carryVar` (never `pBit`, `qBit`, or
`sumVar`). -/
theorem mem_colEntries_is_pp_or_carry {n_p n_q : ℕ} {k : Fin (n_p * n_q)} {v : MulVar n_p n_q}
    (hv : v ∈ colEntries n_p n_q k) :
    (∃ i j, v = .pp i j ∧ i.val + j.val = k.val) ∨
    (k.val ≠ 0 ∧ ∃ t : Fin (columnContractions n_p n_q (k.val - 1)),
      v = .carryVar ⟨k.val - 1, by omega⟩ t) := by
  unfold colEntries at hv
  rcases List.mem_append.mp hv with hpp | hcar
  · exact Or.inl (mem_ppListInCol.mp hpp)
  · unfold incomingCarries at hcar
    split_ifs at hcar with hk
    · cases hcar
    · simp only [List.mem_map, List.mem_finRange, true_and] at hcar
      rcases hcar with ⟨t, rfl⟩
      exact Or.inr ⟨hk, t, rfl⟩

/-- `colEntries` has no duplicate variables. -/
theorem nodup_colEntries (n_p n_q : ℕ) (k : Fin (n_p * n_q)) :
    (colEntries n_p n_q k).Nodup := by
  unfold colEntries
  refine List.nodup_append.mpr
    ⟨nodup_ppListInCol n_p n_q k.val, nodup_incomingCarries n_p n_q k, ?_⟩
  intro v hv₁ w hv₂ hvw
  subst hvw
  rcases mem_ppListInCol.mp hv₁ with ⟨i, j, rfl, _⟩
  have hmem : MulVar.pp i j ∈ incomingCarries n_p n_q k := hv₂
  unfold incomingCarries at hmem
  split_ifs at hmem with _
  · cases hmem
  · simp only [List.mem_map] at hmem
    rcases hmem with ⟨_, _, h⟩
    cases h

/-- Helper: active column `k : Fin (n_p * n_q)` always has `columnPop n_p n_q k.val ≥ 1`. -/
theorem columnPop_pos_of_fin {n_p n_q : ℕ} (k : Fin (n_p * n_q)) :
    0 < columnPop n_p n_q k.val := by
  have hprod : 0 < n_p * n_q := Nat.pos_of_ne_zero (by intro h; have := k.isLt; omega)
  have hp : 1 ≤ n_p := Nat.pos_of_mul_pos_right hprod
  have hq : 1 ≤ n_q := Nat.pos_of_mul_pos_left hprod
  exact (columnPop_pos_iff_general hp hq).mpr k.isLt

/-- Running accumulator wire in column `k` after `t` pairwise half-adder contractions:
`t = 0` is the first entry of `colEntries`, and `t + 1` is `sumVar k ⟨t, _⟩`. -/
def colWire (n_p n_q : ℕ) (k : Fin (n_p * n_q)) (t : ℕ)
    (ht : t ≤ columnContractions n_p n_q k.val) : MulVar n_p n_q :=
  match t with
  | 0 => (colEntries n_p n_q k)[0]'(by rw [length_colEntries]; exact columnPop_pos_of_fin k)
  | t' + 1 => .sumVar k ⟨t', by omega⟩

/-- The single surviving wire remaining in active column `k` after all `columnContractions`
pairwise contractions. -/
def finalWire (n_p n_q : ℕ) (k : Fin (n_p * n_q)) : MulVar n_p n_q :=
  colWire n_p n_q k (columnContractions n_p n_q k.val) le_rfl

/-- Second input entry consumed by the `t`-th contraction in column `k`: entry `t + 1` of
`colEntries n_p n_q k`. -/
def colStepInput (n_p n_q : ℕ) (k : Fin (n_p * n_q))
    (t : Fin (columnContractions n_p n_q k.val)) : MulVar n_p n_q :=
  (colEntries n_p n_q k)[t.val + 1]'(by
    rw [length_colEntries]
    have hpos := columnPop_pos_of_fin k
    have ht := t.isLt
    have hcc := columnContractions_eq_sub_one n_p n_q k.val
    omega)

/-- All partial-product AND clauses `pp i j = pBit i ∧ qBit j`. -/
def ppAndClauses (n_p n_q : ℕ) : List (AndClause (MulVar n_p n_q)) :=
  (List.finRange n_p).flatMap fun i ↦
    (List.finRange n_q).map fun j ↦ ⟨.pBit i, .qBit j, .pp i j⟩

/-- All carry AND clauses `carryVar k t = colWire k t ∧ colStepInput k t`. -/
def carryAndClauses (n_p n_q : ℕ) : List (AndClause (MulVar n_p n_q)) :=
  (List.finRange (n_p * n_q)).flatMap fun k ↦
    (List.finRange (columnContractions n_p n_q k.val)).map fun t ↦
      ⟨colWire n_p n_q k t.val (le_of_lt t.isLt), colStepInput n_p n_q k t, .carryVar k t⟩

/-- All sum XOR clauses `sumVar k t = colWire k t ⊕ colStepInput k t`. -/
def sumXorClauses (n_p n_q : ℕ) : List (XorClause (MulVar n_p n_q)) :=
  (List.finRange (n_p * n_q)).flatMap fun k ↦
    (List.finRange (columnContractions n_p n_q k.val)).map fun t ↦
      ⟨colWire n_p n_q k t.val (le_of_lt t.isLt), colStepInput n_p n_q k t, .sumVar k t⟩

/-- All pinning constraints matching each active column's final wire to `N.testBit k`. -/
def outputPins (n_p n_q N : ℕ) : List (PinConstraint (MulVar n_p n_q)) :=
  (List.finRange (n_p * n_q)).map fun k ↦ ⟨finalWire n_p n_q k, N.testBit k.val⟩

/-- Complete pre-reduction multiplication constraint system for factoring `N` into an `n_p`-bit
factor and an `n_q`-bit factor (Section 2.1). -/
def mulSystem (n_p n_q N : ℕ) : ConstraintSystem (MulVar n_p n_q) where
  andClauses := ppAndClauses n_p n_q ++ carryAndClauses n_p n_q
  xorClauses := sumXorClauses n_p n_q
  pins := outputPins n_p n_q N

/-- AND clauses of `mulSystem` are `ppAndClauses ++ carryAndClauses`. -/
theorem mulSystem_andClauses (n_p n_q N : ℕ) :
    (mulSystem n_p n_q N).andClauses = ppAndClauses n_p n_q ++ carryAndClauses n_p n_q := by
  unfold mulSystem; rfl

/-- XOR clauses of `mulSystem` are `sumXorClauses`. -/
theorem mulSystem_xorClauses (n_p n_q N : ℕ) :
    (mulSystem n_p n_q N).xorClauses = sumXorClauses n_p n_q := by
  unfold mulSystem; rfl

/-- Pins of `mulSystem` are `outputPins`. -/
theorem mulSystem_pins (n_p n_q N : ℕ) :
    (mulSystem n_p n_q N).pins = outputPins n_p n_q N := by
  unfold mulSystem; rfl

/-- Every partial-product clause `pp i j = pBit i ∧ qBit j` belongs to `mulSystem.andClauses`. -/
theorem mem_andClauses_pp (n_p n_q N : ℕ) (i : Fin n_p) (j : Fin n_q) :
    ⟨.pBit i, .qBit j, .pp i j⟩ ∈ (mulSystem n_p n_q N).andClauses := by
  rw [mulSystem_andClauses]
  unfold ppAndClauses
  exact List.mem_append_left _
    (List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
      List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩)

/-- Every carry clause belongs to `mulSystem.andClauses`. -/
theorem mem_andClauses_carry (n_p n_q N : ℕ) (k : Fin (n_p * n_q))
    (t : Fin (columnContractions n_p n_q k.val)) :
    ⟨colWire n_p n_q k t.val (le_of_lt t.isLt), colStepInput n_p n_q k t, .carryVar k t⟩ ∈
      (mulSystem n_p n_q N).andClauses := by
  rw [mulSystem_andClauses]
  unfold carryAndClauses
  exact List.mem_append_right _
    (List.mem_flatMap.mpr ⟨k, List.mem_finRange k,
      List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩⟩)

/-- Every sum XOR clause belongs to `mulSystem.xorClauses`. -/
theorem mem_xorClauses_sum (n_p n_q N : ℕ) (k : Fin (n_p * n_q))
    (t : Fin (columnContractions n_p n_q k.val)) :
    ⟨colWire n_p n_q k t.val (le_of_lt t.isLt), colStepInput n_p n_q k t, .sumVar k t⟩ ∈
      (mulSystem n_p n_q N).xorClauses := by
  rw [mulSystem_xorClauses]
  unfold sumXorClauses
  exact List.mem_flatMap.mpr ⟨k, List.mem_finRange k,
    List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩⟩

/-- Every column output pin belongs to `mulSystem.pins`. -/
theorem mem_pins_output (n_p n_q N : ℕ) (k : Fin (n_p * n_q)) :
    ⟨finalWire n_p n_q k, N.testBit k.val⟩ ∈ (mulSystem n_p n_q N).pins := by
  rw [mulSystem_pins]
  unfold outputPins
  exact List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩

/-- `colWire` at `t = 0` is the first entry of `colEntries`. -/
theorem colWire_zero (n_p n_q : ℕ) (k : Fin (n_p * n_q))
    (ht : 0 ≤ columnContractions n_p n_q k.val) :
    colWire n_p n_q k 0 ht =
      (colEntries n_p n_q k)[0]'(by rw [length_colEntries]; exact columnPop_pos_of_fin k) := by
  unfold colWire; rfl

/-- `colWire` at `t + 1` is `sumVar k ⟨t, _⟩`. -/
theorem colWire_succ (n_p n_q : ℕ) (k : Fin (n_p * n_q)) (t : ℕ)
    (ht : t + 1 ≤ columnContractions n_p n_q k.val) :
    colWire n_p n_q k (t + 1) ht = .sumVar k ⟨t, by omega⟩ := by
  unfold colWire; rfl

/-- `colStepInput` is an element of `colEntries`. -/
theorem colStepInput_mem_colEntries (n_p n_q : ℕ) (k : Fin (n_p * n_q))
    (t : Fin (columnContractions n_p n_q k.val)) :
    colStepInput n_p n_q k t ∈ colEntries n_p n_q k := by
  unfold colStepInput
  exact List.getElem_mem _

/-! ### Exact clause counts and non-degeneracy of `mulSystem` (Table I) -/

/-- Exact number of partial-product AND clauses: `n_p * n_q`. -/
theorem length_ppAndClauses (n_p n_q : ℕ) :
    (ppAndClauses n_p n_q).length = n_p * n_q := by
  unfold ppAndClauses
  simp [List.length_flatMap, List.map_const']

/-- Exact number of carry AND clauses: `totalContractions n_p n_q`. -/
theorem length_carryAndClauses (n_p n_q : ℕ) :
    (carryAndClauses n_p n_q).length = totalContractions n_p n_q := by
  unfold carryAndClauses
  rw [List.length_flatMap]
  simp only [List.length_map, List.length_finRange]
  rw [sum_map_finRange, Fin.sum_univ_eq_sum_range, totalContractions_eq_sum]

/-- Exact number of AND clauses in `mulSystem`: `n_p * n_q + totalContractions n_p n_q`. -/
theorem length_andClauses_mulSystem (n_p n_q N : ℕ) :
    (mulSystem n_p n_q N).andClauses.length = n_p * n_q + totalContractions n_p n_q := by
  rw [mulSystem_andClauses, List.length_append, length_ppAndClauses, length_carryAndClauses]

/-- Exact number of XOR clauses in `mulSystem`: `totalContractions n_p n_q`. -/
theorem length_xorClauses_mulSystem (n_p n_q N : ℕ) :
    (mulSystem n_p n_q N).xorClauses.length = totalContractions n_p n_q := by
  rw [mulSystem_xorClauses]
  unfold sumXorClauses
  rw [List.length_flatMap]
  simp only [List.length_map, List.length_finRange]
  rw [sum_map_finRange, Fin.sum_univ_eq_sum_range, totalContractions_eq_sum]

/-- Exact number of pinning constraints in `mulSystem`: `n_p * n_q`. -/
theorem length_pins_mulSystem (n_p n_q N : ℕ) :
    (mulSystem n_p n_q N).pins.length = n_p * n_q := by
  rw [mulSystem_pins]
  unfold outputPins
  simp

/-- Symmetric Table I match on the actual constructed `mulSystem d d N`:
AND clauses = `preRedAndClauses d`, XOR clauses = `preRedXorClauses d`,
pins = `preRedPinConstraints d`, total constraints = `preRedTotalConstraints d`. -/
theorem mulSystem_symm_counts (d N : ℕ) :
    (mulSystem d d N).andClauses.length = preRedAndClauses d ∧
    (mulSystem d d N).xorClauses.length = preRedXorClauses d ∧
    (mulSystem d d N).pins.length = preRedPinConstraints d ∧
    (mulSystem d d N).totalConstraints = preRedTotalConstraints d := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [length_andClauses_mulSystem, preRedAndClauses_eq_add_contractions, sq]
  · rw [length_xorClauses_mulSystem, preRedXorClauses_eq_totalContractions]
  · rw [length_pins_mulSystem, preRedPinConstraints_eq, sq]
  · rw [ConstraintSystem.totalConstraints_eq, preRedTotalConstraints_eq_sum,
      length_andClauses_mulSystem, length_xorClauses_mulSystem, length_pins_mulSystem,
      preRedAndClauses_eq_add_contractions, preRedXorClauses_eq_totalContractions,
      preRedPinConstraints_eq, sq]

/-- Every AND and XOR clause in `mulSystem n_p n_q N` has three pairwise distinct variables. -/
theorem mulSystem_nonDegenerate (n_p n_q N : ℕ) : (mulSystem n_p n_q N).NonDegenerate := by
  have hstep_distinct : ∀ (k : Fin (n_p * n_q)) (t : Fin (columnContractions n_p n_q k.val)),
      colWire n_p n_q k t.val (le_of_lt t.isLt) ≠ colStepInput n_p n_q k t ∧
      colWire n_p n_q k t.val (le_of_lt t.isLt) ≠ .carryVar k t ∧
      colStepInput n_p n_q k t ≠ .carryVar k t ∧
      colWire n_p n_q k t.val (le_of_lt t.isLt) ≠ .sumVar k t ∧
      colStepInput n_p n_q k t ≠ .sumVar k t := by
    intro k t
    have hmem_in : colStepInput n_p n_q k t ∈ colEntries n_p n_q k :=
      colStepInput_mem_colEntries n_p n_q k t
    have hIn_ne_carry : colStepInput n_p n_q k t ≠ .carryVar k t := by
      intro h
      rcases mem_colEntries_is_pp_or_carry (h ▸ hmem_in) with ⟨_, _, h0, _⟩ | ⟨_, _, h0⟩
      · cases h0
      · have : k.val = k.val - 1 := congrArg Fin.val (MulVar.carryVar.inj h0).1
        omega
    have hIn_ne_sum : colStepInput n_p n_q k t ≠ .sumVar k t := by
      intro h
      rcases mem_colEntries_is_pp_or_carry (h ▸ hmem_in) with ⟨_, _, h0, _⟩ | ⟨_, _, h0⟩ <;>
        cases h0
    rcases t with ⟨tv, htv⟩
    cases tv with
    | zero =>
      have h0_mem : colWire n_p n_q k 0 (le_of_lt htv) ∈ colEntries n_p n_q k := by
        rw [colWire_zero]; exact List.getElem_mem _
      have h0_ne_in : colWire n_p n_q k 0 (le_of_lt htv) ≠ colStepInput n_p n_q k ⟨0, htv⟩ := by
        rw [colWire_zero]
        unfold colStepInput
        intro heq
        have hidx := (List.Nodup.getElem_inj_iff (nodup_colEntries n_p n_q k)).mp heq
        omega
      have h0_ne_carry : colWire n_p n_q k 0 (le_of_lt htv) ≠ .carryVar k ⟨0, htv⟩ := by
        intro h
        rcases mem_colEntries_is_pp_or_carry (h ▸ h0_mem) with ⟨_, _, h0, _⟩ | ⟨_, _, h0⟩
        · cases h0
        · have : k.val = k.val - 1 := congrArg Fin.val (MulVar.carryVar.inj h0).1
          omega
      have h0_ne_sum : colWire n_p n_q k 0 (le_of_lt htv) ≠ .sumVar k ⟨0, htv⟩ := by
        intro h
        rcases mem_colEntries_is_pp_or_carry (h ▸ h0_mem) with ⟨_, _, h0, _⟩ | ⟨_, _, h0⟩ <;>
          cases h0
      exact ⟨h0_ne_in, h0_ne_carry, hIn_ne_carry, h0_ne_sum, hIn_ne_sum⟩
    | succ tv' =>
      rw [colWire_succ]
      refine ⟨?_, ?_, hIn_ne_carry, ?_, hIn_ne_sum⟩
      · intro h
        rcases mem_colEntries_is_pp_or_carry (h ▸ hmem_in) with ⟨_, _, h0, _⟩ | ⟨_, _, h0⟩ <;>
          cases h0
      · intro h; cases h
      · intro h
        have hfin : (⟨tv', by omega⟩ : Fin (columnContractions n_p n_q k.val)) =
            ⟨tv' + 1, htv⟩ := eq_of_heq (MulVar.sumVar.inj h).2
        have : tv' = tv' + 1 := congrArg Fin.val hfin
        omega
  rw [ConstraintSystem.nonDegenerate_iff]
  constructor
  · intro cl hcl
    rw [mulSystem_andClauses] at hcl
    rcases List.mem_append.mp hcl with hpp | hcar
    · unfold ppAndClauses at hpp
      simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hpp
      rcases hpp with ⟨i, j, rfl⟩
      refine ⟨?_, ?_, ?_⟩ <;> (intro h; cases h)
    · unfold carryAndClauses at hcar
      simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hcar
      rcases hcar with ⟨k, t, rfl⟩
      have h := hstep_distinct k t
      exact ⟨h.1, h.2.1, h.2.2.1⟩
  · intro cl hcl
    rw [mulSystem_xorClauses] at hcl
    unfold sumXorClauses at hcl
    simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hcl
    rcases hcl with ⟨k, t, rfl⟩
    have h := hstep_distinct k t
    exact ⟨h.1, h.2.2.2.1, h.2.2.2.2⟩

/-- Membership characterization for partial-product AND clauses. -/
theorem mem_ppAndClauses_iff (n_p n_q : ℕ) (cl : AndClause (MulVar n_p n_q)) :
    cl ∈ ppAndClauses n_p n_q ↔ ∃ i j, cl = ⟨.pBit i, .qBit j, .pp i j⟩ := by
  unfold ppAndClauses
  simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, j, rfl⟩; exact ⟨i, j, rfl⟩
  · rintro ⟨i, j, rfl⟩; exact ⟨i, j, rfl⟩

/-- Membership characterization for half-adder carry AND clauses. -/
theorem mem_carryAndClauses_iff (n_p n_q : ℕ) (cl : AndClause (MulVar n_p n_q)) :
    cl ∈ carryAndClauses n_p n_q ↔
      ∃ (k : Fin (n_p * n_q)) (t : Fin (columnContractions n_p n_q k.val)),
        cl = ⟨colWire n_p n_q k t.val (le_of_lt t.isLt), colStepInput n_p n_q k t,
          .carryVar k t⟩ := by
  unfold carryAndClauses
  simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨k, t, rfl⟩; exact ⟨k, t, rfl⟩
  · rintro ⟨k, t, rfl⟩; exact ⟨k, t, rfl⟩

/-- Membership characterization for half-adder sum XOR clauses. -/
theorem mem_sumXorClauses_iff (n_p n_q : ℕ) (cl : XorClause (MulVar n_p n_q)) :
    cl ∈ sumXorClauses n_p n_q ↔
      ∃ (k : Fin (n_p * n_q)) (t : Fin (columnContractions n_p n_q k.val)),
        cl = ⟨colWire n_p n_q k t.val (le_of_lt t.isLt), colStepInput n_p n_q k t,
          .sumVar k t⟩ := by
  unfold sumXorClauses
  simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨k, t, rfl⟩; exact ⟨k, t, rfl⟩
  · rintro ⟨k, t, rfl⟩; exact ⟨k, t, rfl⟩

/-- Output variables of all XOR clauses in `sumXorClauses` are pairwise distinct. -/
theorem nodup_sumXorClauses_c (n_p n_q : ℕ) :
    ((sumXorClauses n_p n_q).map XorClause.c).Nodup := by
  unfold sumXorClauses
  rw [List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun k _ ↦ ?_, ?_⟩
  · rw [List.map_map]
    refine (List.nodup_finRange _).map ?_
    intro t₁ t₂ h
    exact eq_of_heq (MulVar.sumVar.inj h).2
  · refine (List.nodup_finRange _).pairwise_of_forall_ne fun k₁ _ k₂ _ hne ↦ ?_
    intro v hv₁ hv₂
    dsimp only at hv₁ hv₂
    rw [List.map_map] at hv₁ hv₂
    simp only [List.mem_map] at hv₁ hv₂
    rcases hv₁ with ⟨t₁, _, rfl⟩
    rcases hv₂ with ⟨t₂, _, h⟩
    exact hne (MulVar.sumVar.inj h).1.symm

/-! ### Planted assignment, unique auxiliary determination, and arithmetic soundness -/

/-- Contract a running Boolean accumulator against a list of entries, returning `(sums, carries)`
of the same length as the input list. -/
private def contractBits (acc : Bool) : List Bool → List Bool × List Bool
  | [] => ([], [])
  | b :: bs =>
    let s := xor acc b
    let c := acc && b
    let res := contractBits s bs
    (s :: res.1, c :: res.2)

private theorem contractBits_length (acc : Bool) (bs : List Bool) :
    (contractBits acc bs).1.length = bs.length ∧ (contractBits acc bs).2.length = bs.length := by
  induction bs generalizing acc with
  | nil => simp [contractBits]
  | cons b bs ih =>
    simp only [contractBits, List.length_cons]
    have h := ih (xor acc b)
    exact ⟨congrArg Nat.succ h.1, congrArg Nat.succ h.2⟩

private theorem contractBits_getElem (acc : Bool) (bs : List Bool) (t : ℕ) (ht : t < bs.length) :
    (contractBits acc bs).1[t]'(by rw [(contractBits_length acc bs).1]; exact ht) =
      xor (if _ : t = 0 then acc
           else (contractBits acc bs).1[t - 1]'(by
             rw [(contractBits_length acc bs).1]; omega)) (bs[t]'ht) ∧
    (contractBits acc bs).2[t]'(by rw [(contractBits_length acc bs).2]; exact ht) =
      ((if _ : t = 0 then acc
        else (contractBits acc bs).1[t - 1]'(by
          rw [(contractBits_length acc bs).1]; omega)) && (bs[t]'ht)) := by
  induction bs generalizing acc t with
  | nil => cases ht
  | cons b bs ih =>
    cases t with
    | zero =>
      simp [contractBits]
    | succ t' =>
      have ht' : t' < bs.length := by simpa using ht
      have h := ih (xor acc b) t' ht'
      cases t' with
      | zero => simpa [contractBits] using h
      | succ t'' => simpa [contractBits] using h

/-- Partial-product Boolean values in column `k` for input bit vectors `(pBits, qBits)`. -/
private def ppValsInCol {n_p n_q : ℕ} (pBits : Fin n_p → Bool) (qBits : Fin n_q → Bool)
    (k : ℕ) : List Bool :=
  (List.finRange n_p).flatMap fun i ↦
    ((List.finRange n_q).filter fun j ↦ decide (i.val + j.val = k)).map fun j ↦
      pBits i && qBits j

private theorem length_ppValsInCol {n_p n_q : ℕ} (pBits : Fin n_p → Bool) (qBits : Fin n_q → Bool)
    (k : ℕ) : (ppValsInCol pBits qBits k).length = partialProductCount n_p n_q k := by
  have heq : ppValsInCol pBits qBits k =
      (ppListInCol n_p n_q k).map (fun v ↦ match v with
        | .pp i j => pBits i && qBits j
        | _ => false) := by
    unfold ppValsInCol ppListInCol
    rw [List.map_flatMap]
    congr 1
    funext i
    rw [List.map_map]
    rfl
  rw [heq, List.length_map, length_ppListInCol]

/-- Compute `(sums_k, carries_k)` for column `k` by recursion on `k`. -/
private def plantedColPair {n_p n_q : ℕ} (pBits : Fin n_p → Bool) (qBits : Fin n_q → Bool) :
    ℕ → List Bool × List Bool
  | 0 =>
    match ppValsInCol pBits qBits 0 with
    | [] => ([], [])
    | x :: xs => contractBits x xs
  | k + 1 =>
    let entries := ppValsInCol pBits qBits (k + 1) ++ (plantedColPair pBits qBits k).2
    match entries with
    | [] => ([], [])
    | x :: xs => contractBits x xs

private theorem plantedColPair_length {n_p n_q : ℕ} (pBits : Fin n_p → Bool)
    (qBits : Fin n_q → Bool) (k : ℕ) :
    (plantedColPair pBits qBits k).1.length = columnContractions n_p n_q k ∧
    (plantedColPair pBits qBits k).2.length = columnContractions n_p n_q k := by
  induction k with
  | zero =>
    unfold plantedColPair
    rw [columnContractions_eq_sub_one, columnPop_zero_eq]
    have hlen := length_ppValsInCol pBits qBits 0
    cases h : ppValsInCol pBits qBits 0 with
    | nil =>
      rw [h] at hlen
      simp [← hlen]
    | cons x xs =>
      rw [h] at hlen
      have hc := contractBits_length x xs
      simp only [List.length_cons] at hlen
      exact ⟨by rw [hc.1]; omega, by rw [hc.2]; omega⟩
  | succ k ih =>
    unfold plantedColPair
    have hlen : (ppValsInCol pBits qBits (k + 1) ++ (plantedColPair pBits qBits k).2).length =
        columnPop n_p n_q (k + 1) := by
      rw [List.length_append, length_ppValsInCol, ih.2, columnPop_succ]
    rw [columnContractions_eq_sub_one]
    cases h : ppValsInCol pBits qBits (k + 1) ++ (plantedColPair pBits qBits k).2 with
    | nil =>
      rw [h] at hlen
      simp only [List.length_nil] at hlen
      simp [← hlen]
    | cons x xs =>
      rw [h] at hlen
      have hc := contractBits_length x xs
      simp only [List.length_cons] at hlen
      exact ⟨by rw [hc.1]; omega, by rw [hc.2]; omega⟩

/-- The canonical Boolean assignment on `MulVar n_p n_q` determined by input bit vectors
`(pBits, qBits)`. -/
def plantedAssignment {n_p n_q : ℕ} (pBits : Fin n_p → Bool) (qBits : Fin n_q → Bool) :
    MulVar n_p n_q → Bool
  | .pBit i => pBits i
  | .qBit j => qBits j
  | .pp i j => pBits i && qBits j
  | .sumVar k t =>
    (plantedColPair pBits qBits k.val).1[t.val]'(by
      rw [(plantedColPair_length pBits qBits k.val).1]; exact t.isLt)
  | .carryVar k t =>
    (plantedColPair pBits qBits k.val).2[t.val]'(by
      rw [(plantedColPair_length pBits qBits k.val).2]; exact t.isLt)

/-- Evaluation of `plantedAssignment` on `pBit` recovers `pBits`. -/
@[simp] theorem plantedAssignment_pBit {n_p n_q : ℕ} (pBits : Fin n_p → Bool)
    (qBits : Fin n_q → Bool) (i : Fin n_p) :
    plantedAssignment pBits qBits (.pBit i) = pBits i := by
  unfold plantedAssignment; rfl

/-- Evaluation of `plantedAssignment` on `qBit` recovers `qBits`. -/
@[simp] theorem plantedAssignment_qBit {n_p n_q : ℕ} (pBits : Fin n_p → Bool)
    (qBits : Fin n_q → Bool) (j : Fin n_q) :
    plantedAssignment pBits qBits (.qBit j) = qBits j := by
  unfold plantedAssignment; rfl

/-- Evaluation of `plantedAssignment` on `pp` equals `pBits i && qBits j`. -/
@[simp] theorem plantedAssignment_pp {n_p n_q : ℕ} (pBits : Fin n_p → Bool)
    (qBits : Fin n_q → Bool) (i : Fin n_p) (j : Fin n_q) :
    plantedAssignment pBits qBits (.pp i j) = (pBits i && qBits j) := by
  unfold plantedAssignment; rfl

/-- Mapping `plantedAssignment` across `colEntries n_p n_q k` matches the column entry list used
inside `plantedColPair`. -/
private theorem map_plantedAssignment_colEntries {n_p n_q : ℕ} (pBits : Fin n_p → Bool)
    (qBits : Fin n_q → Bool) (k : Fin (n_p * n_q)) :
    (colEntries n_p n_q k).map (plantedAssignment pBits qBits) =
      ppValsInCol pBits qBits k.val ++
        if k.val = 0 then [] else (plantedColPair pBits qBits (k.val - 1)).2 := by
  unfold colEntries
  rw [List.map_append]
  congr 1
  · unfold ppListInCol ppValsInCol
    rw [List.map_flatMap]
    congr 1
    funext i
    rw [List.map_map]
    rfl
  · unfold incomingCarries
    split_ifs with hk
    · rfl
    · rw [List.map_map]
      apply List.ext_getElem
      · simp [(plantedColPair_length pBits qBits (k.val - 1)).2]
      · intro idx h1 h2
        simp [plantedAssignment]

/-- Helper linking `plantedColPair` directly to `contractBits` on the mapped `colEntries`. -/
private theorem plantedColPair_eq_of_map_eq_cons {n_p n_q : ℕ} (pBits : Fin n_p → Bool)
    (qBits : Fin n_q → Bool) (k : Fin (n_p * n_q)) {x : Bool} {xs : List Bool}
    (he : (colEntries n_p n_q k).map (plantedAssignment pBits qBits) = x :: xs) :
    plantedColPair pBits qBits k.val = contractBits x xs := by
  have hmap := map_plantedAssignment_colEntries pBits qBits k
  rw [he] at hmap
  rcases k with ⟨kv, hkv⟩
  cases kv with
  | zero =>
    simp only [↓reduceIte, List.append_nil] at hmap
    unfold plantedColPair
    rw [← hmap]
  | succ k' =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel] at hmap
    unfold plantedColPair
    rw [← hmap]

/-- `plantedAssignment pBits qBits` satisfies all AND and XOR clauses of `mulSystem n_p n_q N`. -/
theorem plantedAssignment_satisfiesClauses {n_p n_q N : ℕ} (pBits : Fin n_p → Bool)
    (qBits : Fin n_q → Bool) :
    (mulSystem n_p n_q N).SatisfiesClauses (plantedAssignment pBits qBits) := by
  have hcol_step : ∀ (k : Fin (n_p * n_q)) (t : Fin (columnContractions n_p n_q k.val)),
      plantedAssignment pBits qBits (.sumVar k t) =
        xor (plantedAssignment pBits qBits (colWire n_p n_q k t.val (le_of_lt t.isLt)))
            (plantedAssignment pBits qBits (colStepInput n_p n_q k t)) ∧
      plantedAssignment pBits qBits (.carryVar k t) =
        (plantedAssignment pBits qBits (colWire n_p n_q k t.val (le_of_lt t.isLt)) &&
         plantedAssignment pBits qBits (colStepInput n_p n_q k t)) := by
    intro k t
    have hlen_e : ((colEntries n_p n_q k).map (plantedAssignment pBits qBits)).length =
        columnPop n_p n_q k.val := by
      rw [List.length_map, length_colEntries]
    have hpos := columnPop_pos_of_fin k
    cases he : (colEntries n_p n_q k).map (plantedAssignment pBits qBits) with
    | nil =>
      rw [he] at hlen_e
      simp only [List.length_nil] at hlen_e
      omega
    | cons x xs =>
      have hlen_xs : xs.length = columnContractions n_p n_q k.val := by
        rw [he] at hlen_e
        simp only [List.length_cons] at hlen_e
        rw [columnContractions_eq_sub_one]
        omega
      have ht_xs : t.val < xs.length := by rw [hlen_xs]; exact t.isLt
      have hcb := contractBits_getElem x xs t.val ht_xs
      have hpair_val : plantedColPair pBits qBits k.val = contractBits x xs :=
        plantedColPair_eq_of_map_eq_cons pBits qBits k he
      have hx_eq : x = plantedAssignment pBits qBits
          ((colEntries n_p n_q k)[0]'(by rw [length_colEntries]; exact hpos)) := by
        have h0 : ((colEntries n_p n_q k).map (plantedAssignment pBits qBits))[0]'(by
            rw [he]; exact Nat.zero_lt_succ _) = x := by
          simp [he]
        rw [← h0, List.getElem_map]
      have hxs_t : xs[t.val]'ht_xs =
          plantedAssignment pBits qBits (colStepInput n_p n_q k t) := by
        have h1 : ((colEntries n_p n_q k).map (plantedAssignment pBits qBits))[t.val + 1]'(by
            rw [he]; exact Nat.succ_lt_succ ht_xs) = xs[t.val]'ht_xs := by
          simp [he]
        rw [← h1, List.getElem_map]
        rfl
      have hsum_eq : plantedAssignment pBits qBits (.sumVar k t) =
          (contractBits x xs).1[t.val]'(by rw [(contractBits_length x xs).1]; exact ht_xs) := by
        unfold plantedAssignment
        simp only [hpair_val]
      have hcar_eq : plantedAssignment pBits qBits (.carryVar k t) =
          (contractBits x xs).2[t.val]'(by rw [(contractBits_length x xs).2]; exact ht_xs) := by
        unfold plantedAssignment
        simp only [hpair_val]
      have hwire_eq :
          plantedAssignment pBits qBits (colWire n_p n_q k t.val (le_of_lt t.isLt)) =
            if _ : t.val = 0 then x
            else (contractBits x xs).1[t.val - 1]'(by
              rw [(contractBits_length x xs).1]; omega) := by
        rcases t with ⟨tv, htv⟩
        cases tv with
        | zero =>
          simp only [↓reduceDIte, colWire_zero, hx_eq]
        | succ tv' =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
            Nat.add_sub_cancel, colWire_succ, plantedAssignment, hpair_val]
      rw [hsum_eq, hcar_eq, hwire_eq, ← hxs_t]
      exact hcb
  rw [ConstraintSystem.satisfiesClauses_iff]
  constructor
  · intro cl hcl
    rw [mulSystem_andClauses] at hcl
    rcases List.mem_append.mp hcl with hpp | hcar
    · unfold ppAndClauses at hpp
      simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hpp
      rcases hpp with ⟨i, j, rfl⟩
      rw [AndClause.satisfies_iff]
      simp
    · unfold carryAndClauses at hcar
      simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hcar
      rcases hcar with ⟨k, t, rfl⟩
      rw [AndClause.satisfies_iff]
      exact (hcol_step k t).2
  · intro cl hcl
    rw [mulSystem_xorClauses] at hcl
    unfold sumXorClauses at hcl
    simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hcl
    rcases hcl with ⟨k, t, rfl⟩
    rw [XorClause.satisfies_iff]
    exact (hcol_step k t).1

/-- Any assignment `σ` satisfying all AND and XOR clauses of `mulSystem n_p n_q N` is uniquely
determined by its input bits `(σ ∘ .pBit, σ ∘ .qBit)` and equals `plantedAssignment`. -/
theorem eq_plantedAssignment_of_satisfiesClauses {n_p n_q N : ℕ} {σ : MulVar n_p n_q → Bool}
    (hσ : (mulSystem n_p n_q N).SatisfiesClauses σ) :
    σ = plantedAssignment (fun i ↦ σ (.pBit i)) (fun j ↦ σ (.qBit j)) := by
  set τ := plantedAssignment (fun i ↦ σ (.pBit i)) (fun j ↦ σ (.qBit j))
  have hτ : (mulSystem n_p n_q N).SatisfiesClauses τ :=
    plantedAssignment_satisfiesClauses _ _
  rw [ConstraintSystem.satisfiesClauses_iff] at hσ hτ
  have hpp : ∀ i j, σ (.pp i j) = τ (.pp i j) := by
    intro i j
    have hcl := mem_andClauses_pp n_p n_q N i j
    have h1 := (AndClause.satisfies_iff _ _).mp (hσ.1 _ hcl)
    have h2 := (AndClause.satisfies_iff _ _).mp (hτ.1 _ hcl)
    exact h1.trans h2.symm
  -- If `σ` and `τ` agree on `colEntries k`, they agree on all `sumVar k t`, `carryVar k t`.
  have hcol_agree : ∀ (k : Fin (n_p * n_q)),
      (∀ v ∈ colEntries n_p n_q k, σ v = τ v) →
      ∀ t : Fin (columnContractions n_p n_q k.val),
        σ (.sumVar k t) = τ (.sumVar k t) ∧ σ (.carryVar k t) = τ (.carryVar k t) := by
    intro k hentry ⟨tv, htv⟩
    induction tv with
    | zero =>
      have h0 : σ (colWire n_p n_q k 0 (le_of_lt htv)) =
          τ (colWire n_p n_q k 0 (le_of_lt htv)) :=
        hentry _ (by rw [colWire_zero]; exact List.getElem_mem _)
      have h1 : σ (colStepInput n_p n_q k ⟨0, htv⟩) =
          τ (colStepInput n_p n_q k ⟨0, htv⟩) :=
        hentry _ (colStepInput_mem_colEntries n_p n_q k _)
      have hx1 := (XorClause.satisfies_iff _ _).mp
        (hσ.2 _ (mem_xorClauses_sum n_p n_q N k ⟨0, htv⟩))
      have hx2 := (XorClause.satisfies_iff _ _).mp
        (hτ.2 _ (mem_xorClauses_sum n_p n_q N k ⟨0, htv⟩))
      have ha1 := (AndClause.satisfies_iff _ _).mp
        (hσ.1 _ (mem_andClauses_carry n_p n_q N k ⟨0, htv⟩))
      have ha2 := (AndClause.satisfies_iff _ _).mp
        (hτ.1 _ (mem_andClauses_carry n_p n_q N k ⟨0, htv⟩))
      dsimp only at hx1 hx2 ha1 ha2
      exact ⟨by rw [hx1, hx2, h0, h1], by rw [ha1, ha2, h0, h1]⟩
    | succ tv' iht =>
      have hprev := (iht (by omega)).1
      have h1 : σ (colStepInput n_p n_q k ⟨tv' + 1, htv⟩) =
          τ (colStepInput n_p n_q k ⟨tv' + 1, htv⟩) :=
        hentry _ (colStepInput_mem_colEntries n_p n_q k _)
      have hx1 := (XorClause.satisfies_iff _ _).mp
        (hσ.2 _ (mem_xorClauses_sum n_p n_q N k ⟨tv' + 1, htv⟩))
      have hx2 := (XorClause.satisfies_iff _ _).mp
        (hτ.2 _ (mem_xorClauses_sum n_p n_q N k ⟨tv' + 1, htv⟩))
      have ha1 := (AndClause.satisfies_iff _ _).mp
        (hσ.1 _ (mem_andClauses_carry n_p n_q N k ⟨tv' + 1, htv⟩))
      have ha2 := (AndClause.satisfies_iff _ _).mp
        (hτ.1 _ (mem_andClauses_carry n_p n_q N k ⟨tv' + 1, htv⟩))
      dsimp only at hx1 hx2 ha1 ha2
      rw [colWire_succ] at hx1 hx2 ha1 ha2
      exact ⟨by rw [hx1, hx2, hprev, h1], by rw [ha1, ha2, hprev, h1]⟩
  have hcol : ∀ (k : ℕ) (hk : k < n_p * n_q),
      ∀ t : Fin (columnContractions n_p n_q k),
        σ (.sumVar ⟨k, hk⟩ t) = τ (.sumVar ⟨k, hk⟩ t) ∧
        σ (.carryVar ⟨k, hk⟩ t) = τ (.carryVar ⟨k, hk⟩ t) := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine hcol_agree ⟨0, hk⟩ fun v hv ↦ ?_
      rcases mem_colEntries_is_pp_or_carry hv with ⟨i, j, rfl, _⟩ | ⟨h0, _, _⟩
      · exact hpp i j
      · exact absurd rfl h0
    | succ k' ihk =>
      intro hk
      have ih_prev := ihk (by omega)
      refine hcol_agree ⟨k' + 1, hk⟩ fun v hv ↦ ?_
      rcases mem_colEntries_is_pp_or_carry hv with ⟨i, j, rfl, _⟩ | ⟨_, t, rfl⟩
      · exact hpp i j
      · exact (ih_prev t).2
  funext v
  cases v with
  | pBit i => simp [τ]
  | qBit j => simp [τ]
  | pp i j => exact hpp i j
  | sumVar k t => exact (hcol k.val k.isLt t).1
  | carryVar k t => exact (hcol k.val k.isLt t).2

/-- Half-adder arithmetic identity (Eq. (4), `eq:half_adder`):
`x + y = (x ⊕ y) + 2 * (x ∧ y)` for all Booleans `x, y`. -/
theorem half_adder_arith (x y : Bool) :
    x.toNat + y.toNat = (xor x y).toNat + 2 * (x && y).toNat := by
  cases x <;> cases y <;> rfl

/-- Column arithmetic invariant: for any assignment `σ` satisfying all clauses of `mulSystem`,
the sum of entry bits in column `k` equals the final surviving bit plus twice the sum of
outgoing carry bits from column `k`. -/
theorem col_sum_eq_final_add_two_carries {n_p n_q N : ℕ} {σ : MulVar n_p n_q → Bool}
    (hσ : (mulSystem n_p n_q N).SatisfiesClauses σ) (k : Fin (n_p * n_q)) :
    ((colEntries n_p n_q k).map fun v ↦ (σ v).toNat).sum =
      (σ (finalWire n_p n_q k)).toNat +
        2 * ∑ t : Fin (columnContractions n_p n_q k.val), (σ (.carryVar k t)).toNat := by
  rw [ConstraintSystem.satisfiesClauses_iff] at hσ
  have hprefix : ∀ (r : ℕ) (hr : r ≤ columnContractions n_p n_q k.val),
      (((colEntries n_p n_q k).take (r + 1)).map fun v ↦ (σ v).toNat).sum =
        (σ (colWire n_p n_q k r hr)).toNat +
          2 * ∑ t ∈ Finset.range r,
            if ht : t < columnContractions n_p n_q k.val then
              (σ (.carryVar k ⟨t, ht⟩)).toNat
            else 0 := by
    intro r
    induction r with
    | zero =>
      intro hr
      have hlen : 0 < (colEntries n_p n_q k).length := by
        rw [length_colEntries]; exact columnPop_pos_of_fin k
      rw [List.take_succ_eq_append_getElem hlen]
      simp [colWire_zero]
    | succ r' ih =>
      intro hr
      have hlt : r' + 1 < (colEntries n_p n_q k).length := by
        rw [length_colEntries]
        have hpos := columnPop_pos_of_fin k
        rw [columnContractions_eq_sub_one] at hr
        omega
      rw [List.take_succ_eq_append_getElem hlt, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton, ih (by omega), Finset.sum_range_succ]
      have hr' : r' < columnContractions n_p n_q k.val := by omega
      simp only [hr', ↓reduceDIte]
      have hx := (XorClause.satisfies_iff _ _).mp
        (hσ.2 _ (mem_xorClauses_sum n_p n_q N k ⟨r', hr'⟩))
      have ha := (AndClause.satisfies_iff _ _).mp
        (hσ.1 _ (mem_andClauses_carry n_p n_q N k ⟨r', hr'⟩))
      dsimp only at hx ha
      have ha_step := half_adder_arith (σ (colWire n_p n_q k r' (by omega)))
        (σ (colStepInput n_p n_q k ⟨r', hr'⟩))
      rw [← hx, ← ha] at ha_step
      have hcol_in : (colEntries n_p n_q k)[r' + 1]'hlt = colStepInput n_p n_q k ⟨r', hr'⟩ := rfl
      rw [hcol_in, colWire_succ]
      omega
  have hfull := hprefix (columnContractions n_p n_q k.val) le_rfl
  have htake : (colEntries n_p n_q k).take (columnContractions n_p n_q k.val + 1) =
      colEntries n_p n_q k := by
    apply List.take_of_length_le
    rw [length_colEntries, columnContractions_eq_sub_one]
    have hpos := columnPop_pos_of_fin k
    omega
  rw [htake] at hfull
  rw [hfull]
  unfold finalWire
  congr 2
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp [t.isLt]

/-- Circuit output identity: for any assignment `σ` satisfying all AND and XOR clauses of
`mulSystem n_p n_q N`, the binary integer formed by the final column wires equals the product of
the binary integers encoded by `pBit` and `qBit`. -/
theorem bitsToNat_finalWire_eq_mul {n_p n_q N : ℕ} {σ : MulVar n_p n_q → Bool}
    (hσ : (mulSystem n_p n_q N).SatisfiesClauses σ) :
    bitsToNat (fun k : Fin (n_p * n_q) ↦ σ (finalWire n_p n_q k)) =
      bitsToNat (fun i : Fin n_p ↦ σ (.pBit i)) * bitsToNat (fun j : Fin n_q ↦ σ (.qBit j)) := by
  by_cases hprod : n_p * n_q = 0
  · rcases Nat.mul_eq_zero.mp hprod with rfl | rfl <;> simp [bitsToNat_eq_sum]
  · have hpos : 0 < n_p * n_q := Nat.pos_of_ne_zero hprod
    have hp : 1 ≤ n_p := Nat.pos_of_mul_pos_right hpos
    have hq : 1 ≤ n_q := Nat.pos_of_mul_pos_left hpos
    let carrySum : Fin (n_p * n_q) → ℕ :=
      fun k ↦ ∑ t : Fin (columnContractions n_p n_q k.val), (σ (.carryVar k t)).toNat
    let ppSum : Fin (n_p * n_q) → ℕ :=
      fun k ↦ ((ppListInCol n_p n_q k.val).map fun v ↦ (σ v).toNat).sum
    have hcol_eq : ∀ k : Fin (n_p * n_q),
        ppSum k + (if hk : k.val = 0 then 0 else carrySum ⟨k.val - 1, by omega⟩) =
          (σ (finalWire n_p n_q k)).toNat + 2 * carrySum k := by
      intro k
      have h := col_sum_eq_final_add_two_carries hσ k
      unfold colEntries at h
      rw [List.map_append, List.sum_append] at h
      rw [← h]
      congr 1
      unfold incomingCarries
      split_ifs with hk
      · rfl
      · rw [List.map_map]
        exact sum_map_finRange (fun t ↦ (σ (.carryVar ⟨k.val - 1, by omega⟩ t)).toNat)
    have hweighted :
        ∑ k : Fin (n_p * n_q), (ppSum k +
          (if hk : k.val = 0 then 0 else carrySum ⟨k.val - 1, by omega⟩)) * 2 ^ k.val =
        ∑ k : Fin (n_p * n_q), ((σ (finalWire n_p n_q k)).toNat + 2 * carrySum k) * 2 ^ k.val :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hcol_eq k]
    simp_rw [add_mul] at hweighted
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hweighted
    have hcarry_cancel :
        ∑ k : Fin (n_p * n_q),
            (if hk : k.val = 0 then 0 else carrySum ⟨k.val - 1, by omega⟩) * 2 ^ k.val =
          ∑ k : Fin (n_p * n_q), (2 * carrySum k) * 2 ^ k.val := by
      have hlast_zero : carrySum ⟨n_p * n_q - 1, by omega⟩ = 0 := by
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        have hzero := columnContractions_last_active hp hq
        have hlt : t.val < columnContractions n_p n_q (n_p * n_q - 1) := t.isLt
        omega
      obtain ⟨M, hM⟩ := Nat.exists_eq_succ_of_ne_zero hprod
      have h1 :
          ∑ k : Fin (n_p * n_q),
              (if hk : k.val = 0 then 0 else carrySum ⟨k.val - 1, by omega⟩) * 2 ^ k.val =
            ∑ j ∈ Finset.range M,
              (if hj : j < n_p * n_q then carrySum ⟨j, hj⟩ * 2 ^ (j + 1) else 0) := by
        have hrew :
            ∑ k : Fin (n_p * n_q),
                (if hk : k.val = 0 then 0 else carrySum ⟨k.val - 1, by omega⟩) * 2 ^ k.val =
              ∑ k : Fin (n_p * n_q),
                (if hk : k.val < n_p * n_q then
                  (if k.val = 0 then 0 else carrySum ⟨k.val - 1, by omega⟩) * 2 ^ k.val
                else 0) :=
          Finset.sum_congr rfl fun k _ ↦ by simp [k.isLt]
        rw [hrew, Fin.sum_univ_eq_sum_range (f := fun k ↦
          if hk : k < n_p * n_q then
            (if k = 0 then 0 else carrySum ⟨k - 1, by omega⟩) * 2 ^ k
          else 0)]
        have hrange : Finset.range (n_p * n_q) = Finset.range (M + 1) := congrArg Finset.range hM
        rw [hrange, Finset.sum_range_succ']
        simp only [hpos, ↓reduceDIte, ↓reduceIte, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm : j < M := Finset.mem_range.mp hj
        simp [show j + 1 < n_p * n_q by omega, show j < n_p * n_q by omega]
      have h2 :
          ∑ k : Fin (n_p * n_q), (2 * carrySum k) * 2 ^ k.val =
            ∑ j ∈ Finset.range M,
              (if hj : j < n_p * n_q then carrySum ⟨j, hj⟩ * 2 ^ (j + 1) else 0) := by
        have hrew :
            ∑ k : Fin (n_p * n_q), (2 * carrySum k) * 2 ^ k.val =
              ∑ k : Fin (n_p * n_q),
                (if hk : k.val < n_p * n_q then (2 * carrySum ⟨k.val, hk⟩) * 2 ^ k.val else 0) :=
          Finset.sum_congr rfl fun k _ ↦ by simp [k.isLt]
        rw [hrew, Fin.sum_univ_eq_sum_range (f := fun k ↦
          if hk : k < n_p * n_q then (2 * carrySum ⟨k, hk⟩) * 2 ^ k else 0)]
        have hrange : Finset.range (n_p * n_q) = Finset.range (M + 1) := congrArg Finset.range hM
        rw [hrange, Finset.sum_range_succ]
        have htop : carrySum ⟨M, by omega⟩ = 0 := by
          have : (⟨M, by omega⟩ : Fin (n_p * n_q)) = ⟨n_p * n_q - 1, by omega⟩ := by
            ext; dsimp only; omega
          rw [this]; exact hlast_zero
        simp only [show M < n_p * n_q by omega, ↓reduceDIte, htop, mul_zero, zero_mul,
          add_zero]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm : j < M := Finset.mem_range.mp hj
        simp only [show j < n_p * n_q by omega, ↓reduceDIte]
        ring
      exact h1.trans h2.symm
    rw [hcarry_cancel] at hweighted
    have hpp_eq_fin :
        ∑ k : Fin (n_p * n_q), ppSum k * 2 ^ k.val =
          bitsToNat (fun k : Fin (n_p * n_q) ↦ σ (finalWire n_p n_q k)) := by
      rw [bitsToNat_eq_sum]
      linarith
    rw [← hpp_eq_fin, mul_bitsToNat]
    have hpp_eval : ∀ i : Fin n_p, ∀ j : Fin n_q, σ (.pp i j) = (σ (.pBit i) && σ (.qBit j)) := by
      intro i j
      exact (AndClause.satisfies_iff _ _).mp
        (((ConstraintSystem.satisfiesClauses_iff _ _).mp hσ).1 _ (mem_andClauses_pp n_p n_q N i j))
    have hsum_pp :
        ∑ k : Fin (n_p * n_q), ppSum k * 2 ^ k.val =
          ∑ k : Fin (n_p * n_q),
            ∑ ij ∈ (Finset.univ : Finset (Fin n_p × Fin n_q)).filter
              (fun ij ↦ ij.1.val + ij.2.val = k.val),
              (σ (.pBit ij.1) && σ (.qBit ij.2)).toNat * 2 ^ (ij.1.val + ij.2.val) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hconst :
          ∑ ij ∈ (Finset.univ : Finset (Fin n_p × Fin n_q)).filter
              (fun ij ↦ ij.1.val + ij.2.val = k.val),
              (σ (.pBit ij.1) && σ (.qBit ij.2)).toNat * 2 ^ (ij.1.val + ij.2.val) =
            (∑ ij ∈ (Finset.univ : Finset (Fin n_p × Fin n_q)).filter
              (fun ij ↦ ij.1.val + ij.2.val = k.val),
              (σ (.pBit ij.1) && σ (.qBit ij.2)).toNat) * 2 ^ k.val := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ij hij ↦ ?_
        rw [(Finset.mem_filter.mp hij).2]
      rw [hconst]
      congr 1
      change ((ppListInCol n_p n_q k.val).map fun v ↦ (σ v).toNat).sum = _
      have hnodup := nodup_ppListInCol n_p n_q k.val
      rw [sum_map_eq_sum_toFinset _ hnodup]
      refine Finset.sum_bij (fun v hv ↦ ?_) ?_ ?_ ?_ ?_
      · have hmem : v ∈ ppListInCol n_p n_q k.val := List.mem_toFinset.mp hv
        exact match v, hmem with
          | .pp i j, _ => (i, j)
          | .pBit _, h => absurd (mem_ppListInCol.mp h) (by rintro ⟨_, _, h0, _⟩; cases h0)
          | .qBit _, h => absurd (mem_ppListInCol.mp h) (by rintro ⟨_, _, h0, _⟩; cases h0)
          | .sumVar _ _, h => absurd (mem_ppListInCol.mp h) (by rintro ⟨_, _, h0, _⟩; cases h0)
          | .carryVar _ _, h => absurd (mem_ppListInCol.mp h) (by rintro ⟨_, _, h0, _⟩; cases h0)
      · intro v hv
        rcases mem_ppListInCol.mp (List.mem_toFinset.mp hv) with ⟨i, j, rfl, hij⟩
        simp [hij]
      · intro v₁ hv₁ v₂ hv₂ heq
        rcases mem_ppListInCol.mp (List.mem_toFinset.mp hv₁) with ⟨i₁, j₁, rfl, _⟩
        rcases mem_ppListInCol.mp (List.mem_toFinset.mp hv₂) with ⟨i₂, j₂, rfl, _⟩
        simp only [Prod.mk.injEq] at heq
        rw [heq.1, heq.2]
      · intro ij hij
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
        exact ⟨.pp ij.1 ij.2, List.mem_toFinset.mpr (mem_ppListInCol.mpr ⟨ij.1, ij.2, rfl, hij⟩),
          rfl⟩
      · intro v hv
        rcases mem_ppListInCol.mp (List.mem_toFinset.mp hv) with ⟨i, j, rfl, _⟩
        rw [hpp_eval i j]
    rw [hsum_pp, ← Finset.sum_biUnion]
    · congr 1
      ext ij
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      have hlt : ij.1.val + ij.2.val < n_p * n_q := by
        have hsum_le := sum_sub_one_le_mul hp hq
        have hi := ij.1.isLt
        have hj := ij.2.isLt
        omega
      exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨⟨ij.1.val + ij.2.val, hlt⟩, rfl⟩⟩
    · intro k₁ _ k₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro ij h₁ h₂
      simp only [Finset.mem_filter] at h₁ h₂
      exact hne (Fin.ext (h₁.2.symm.trans h₂.2))

/-- **Master Soundness & Completeness Theorem for `mulSystem`** (Sec. 2.1):
for `N < 2 ^ (n_p * n_q)`, a Boolean assignment `σ : MulVar n_p n_q → Bool` satisfies
`mulSystem n_p n_q N` if and only if its input bits encode a factorization `p * q = N` and all
auxiliary variables agree with `plantedAssignment`. -/
theorem satisfies_mulSystem_iff {n_p n_q N : ℕ} (hN : N < 2 ^ (n_p * n_q))
    (σ : MulVar n_p n_q → Bool) :
    (mulSystem n_p n_q N).Satisfies σ ↔
      bitsToNat (fun i ↦ σ (.pBit i)) * bitsToNat (fun j ↦ σ (.qBit j)) = N ∧
      σ = plantedAssignment (fun i ↦ σ (.pBit i)) (fun j ↦ σ (.qBit j)) := by
  constructor
  · intro hσ
    rw [ConstraintSystem.satisfies_iff_clauses_and_pins] at hσ
    have hcl := hσ.1
    have hpin := (ConstraintSystem.satisfiesPins_iff _ _).mp hσ.2
    have heq := eq_plantedAssignment_of_satisfiesClauses hcl
    have hmul := bitsToNat_finalWire_eq_mul hcl
    have hbits : (fun k : Fin (n_p * n_q) ↦ σ (finalWire n_p n_q k)) = natToBits (n_p * n_q) N := by
      funext k
      rw [natToBits_apply]
      exact (PinConstraint.satisfies_iff _ _).mp (hpin _ (mem_pins_output n_p n_q N k))
    rw [hbits, bitsToNat_natToBits hN] at hmul
    exact ⟨hmul.symm, heq⟩
  · rintro ⟨hmul, hσeq⟩
    rw [hσeq, ConstraintSystem.satisfies_iff_clauses_and_pins]
    have hcl : (mulSystem n_p n_q N).SatisfiesClauses
        (plantedAssignment (fun i ↦ σ (.pBit i)) (fun j ↦ σ (.qBit j))) :=
      plantedAssignment_satisfiesClauses _ _
    refine ⟨hcl, ?_⟩
    rw [ConstraintSystem.satisfiesPins_iff]
    intro pin hpin
    rw [mulSystem_pins] at hpin
    unfold outputPins at hpin
    simp only [List.mem_map, List.mem_finRange, true_and] at hpin
    rcases hpin with ⟨k, rfl⟩
    have hfin := bitsToNat_finalWire_eq_mul hcl
    simp only [plantedAssignment_pBit, plantedAssignment_qBit] at hfin
    rw [hmul] at hfin
    have htb := congrArg (fun x ↦ x.testBit k.val) hfin
    rw [testBit_bitsToNat] at htb
    rw [PinConstraint.satisfies_iff]
    simpa [k.isLt] using htb

/-- Planted satisfaction corollary: for any `a < 2 ^ n_p` and `b < 2 ^ n_q`, the planted
assignment for `(a, b)` satisfies `mulSystem n_p n_q (a * b)`. -/
theorem plantedAssignment_satisfies_mulSystem {n_p n_q a b : ℕ}
    (ha : a < 2 ^ n_p) (hb : b < 2 ^ n_q) :
    (mulSystem n_p n_q (a * b)).Satisfies
      (plantedAssignment (natToBits n_p a) (natToBits n_q b)) := by
  rw [satisfies_mulSystem_iff (mul_lt_two_pow_mul ha hb)]
  simp only [plantedAssignment_pBit, plantedAssignment_qBit, bitsToNat_natToBits ha,
    bitsToNat_natToBits hb, and_self]

end Papers.arxiv_2604_09837
