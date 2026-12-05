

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

public import Mathlib.Data.Matrix.Basic
public import TauCeti.Combinatorics.Network.AugmentingPath

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Network.ShortestAugmentation

/-!
# General `\lambda`-Bounded Gale--Ryser Theorem via Network Flows

Canonical four-layer bipartite capacity network for `m × n` natural-number matrices with entries
bounded by `lam : ℕ`, prescribed row sums `p : Fin m → ℕ`, and prescribed column sums
`q : Fin n → ℕ`, built directly on `TauCeti.Flow` over `ℤ`. We establish the bijection between
realizing `lam`-bounded matrices and integral flows of value `∑ i, p i`, cut-capacity formulas,
max-flow/min-cut realizability via `TauCeti.Flow.exists_val_eq_arrowSum`, the general
`lam`-bounded Gale--Ryser theorem for antitone `q`, its `{0, 1}`-matrix specialization (`lam = 1`),
and concrete `Fin 3` witnesses.

## Main declarations

* Carriers & excess: `Matrix.BipartiteLambdaVertex`, `Matrix.bipartiteLambdaVertexEquiv`,
  `Matrix.card_bipartiteLambdaVertex`, `Matrix.sum_bipartiteLambdaVertex`,
  `Matrix.BipartiteLambdaArrow`, `Matrix.excessAt_bipartiteLambda_source`,
  `Matrix.excessAt_bipartiteLambda_row`, `Matrix.excessAt_bipartiteLambda_col`,
  `Matrix.excessAt_bipartiteLambda_sink`.
* Capacities & cuts: `Matrix.bipartiteLambdaFlowCap`, `Matrix.bipartiteLambdaFlowCap_nonneg`,
  `Matrix.bipartiteLambdaCut`, `Matrix.eq_bipartiteLambdaCut`,
  `Matrix.arrowSum_bipartiteLambdaFlowCap_cut`, `Matrix.bipartiteLambdaFlow_val_le_sum_rows`,
  `Matrix.bipartiteLambdaFlow_val_le_sum_cols`.
* Correspondence: `Matrix.matrixToBipartiteLambdaFlow`, `Matrix.val_matrixToBipartiteLambdaFlow`,
  `Matrix.isMaximum_matrixToBipartiteLambdaFlow`, `Matrix.bipartiteLambdaFlowToMatrix`,
  `Matrix.le_lam_bipartiteLambdaFlowToMatrix`, `Matrix.bipartiteLambdaFlowEquivBoundedMatrix`.
* Characterizations & Gale--Ryser: `Matrix.exists_isMaximum_bipartiteLambdaFlow`,
  `Matrix.exists_le_lam_iff_exists_bipartiteLambdaFlow`,
  `Matrix.exists_le_lam_iff_forall_isMaximum_val_eq`, `Matrix.exists_le_lam_iff_forall_cut`,
  `Matrix.exists_le_lam_iff_forall_sum_le_sum_min`,
  `Matrix.exists_le_lam_matrix_of_antitone_iff`, `Matrix.exists_zeroOne_matrix_of_antitone_iff`.
* Witnesses: `Matrix.exists_nontrivial_bipartiteLambdaFlow_and_matrix`,
  `Matrix.exists_le_two_realizable_fin3`, `Matrix.exists_le_two_nonrealizable_fin3`,
  `Matrix.exists_zeroOne_realizable_fin3`, `Matrix.exists_zeroOne_nonrealizable_fin3`.

## Source correspondence

Corresponds to `arxiv.tex` (`arXiv:2605.04846`), Section 4:
* `\label{gale-ryser}` — general `\lambda`-bounded Gale--Ryser theorem
  (`Matrix.exists_le_lam_matrix_of_antitone_iff`), derived from the max-flow/min-cut theorem
  `TauCeti.Flow.exists_val_eq_arrowSum` on `Matrix.BipartiteLambdaArrow` (together with the
  `\lambda = 1` specialization `Matrix.exists_zeroOne_matrix_of_antitone_iff`). Note that the
  source states `\label{gale-ryser}` for positive integers `\lambda`; the formal equivalence holds
  unconditionally for all `lam : ℕ`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Matrix

open Finset

/-! ### 1. Vertices and arrows of the `λ`-bounded bipartite flow network -/

/-- The vertex type of the canonical four-layer bipartite capacity network for `m × n`
`lam`-bounded matrices: a source, `m` row vertices, `n` column vertices, and a sink. -/
inductive BipartiteLambdaVertex (m n : ℕ) : Type
  /-- The source vertex supplying each row's prescribed sum. -/
  | source
  /-- The vertex corresponding to row `i : Fin m`. -/
  | row (i : Fin m)
  /-- The vertex corresponding to column `j : Fin n`. -/
  | col (j : Fin n)
  /-- The sink vertex collecting each column's prescribed sum. -/
  | sink
  deriving DecidableEq

/-- Canonical equivalence `BipartiteLambdaVertex m n ≃ Unit ⊕ Fin m ⊕ Fin n ⊕ Unit`. -/
def bipartiteLambdaVertexEquiv (m n : ℕ) :
    BipartiteLambdaVertex m n ≃ Unit ⊕ Fin m ⊕ Fin n ⊕ Unit where
  toFun
    | .source => .inl () | .row i => .inr (.inl i)
    | .col j => .inr (.inr (.inl j)) | .sink => .inr (.inr (.inr ()))
  invFun
    | .inl () => .source | .inr (.inl i) => .row i
    | .inr (.inr (.inl j)) => .col j | .inr (.inr (.inr ())) => .sink
  left_inv v := by cases v <;> rfl
  right_inv x := by rcases x with ⟨⟩ | i | j | ⟨⟩ <;> rfl

@[simp, grind =]
lemma bipartiteLambdaVertexEquiv_source (m n : ℕ) :
    bipartiteLambdaVertexEquiv m n .source = .inl () := rfl

@[simp, grind =]
lemma bipartiteLambdaVertexEquiv_row {m n : ℕ} (i : Fin m) :
    bipartiteLambdaVertexEquiv m n (.row i) = .inr (.inl i) := rfl

@[simp, grind =]
lemma bipartiteLambdaVertexEquiv_col {m n : ℕ} (j : Fin n) :
    bipartiteLambdaVertexEquiv m n (.col j) = .inr (.inr (.inl j)) := rfl

@[simp, grind =]
lemma bipartiteLambdaVertexEquiv_sink (m n : ℕ) :
    bipartiteLambdaVertexEquiv m n .sink = .inr (.inr (.inr ())) := rfl

@[simp, grind =]
lemma bipartiteLambdaVertexEquiv_symm_inl (m n : ℕ) :
    (bipartiteLambdaVertexEquiv m n).symm (.inl ()) = .source := rfl

@[simp, grind =]
lemma bipartiteLambdaVertexEquiv_symm_inr_inl {m n : ℕ} (i : Fin m) :
    (bipartiteLambdaVertexEquiv m n).symm (.inr (.inl i)) = .row i := rfl

@[simp, grind =]
lemma bipartiteLambdaVertexEquiv_symm_inr_inr_inl {m n : ℕ} (j : Fin n) :
    (bipartiteLambdaVertexEquiv m n).symm (.inr (.inr (.inl j))) = .col j := rfl

@[simp, grind =]
lemma bipartiteLambdaVertexEquiv_symm_inr_inr_inr (m n : ℕ) :
    (bipartiteLambdaVertexEquiv m n).symm (.inr (.inr (.inr ()))) = .sink := rfl

/-- `BipartiteLambdaVertex m n` is finite via `Matrix.bipartiteLambdaVertexEquiv`. -/
instance instFintypeBipartiteLambdaVertex (m n : ℕ) : Fintype (BipartiteLambdaVertex m n) :=
  Fintype.ofEquiv _ (bipartiteLambdaVertexEquiv m n).symm

/-- The `λ`-bounded bipartite flow network has `m + n + 2` vertices. -/
theorem card_bipartiteLambdaVertex (m n : ℕ) :
    Fintype.card (BipartiteLambdaVertex m n) = m + n + 2 := by
  rw [Fintype.card_congr (bipartiteLambdaVertexEquiv m n)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  omega

/-- A sum over `BipartiteLambdaVertex m n` splits into source, row, column, and sink terms. -/
theorem sum_bipartiteLambdaVertex {m n : ℕ} {M : Type*} [AddCommMonoid M]
    (f : BipartiteLambdaVertex m n → M) : ∑ v : BipartiteLambdaVertex m n, f v =
      f .source + (∑ i : Fin m, f (.row i)) + (∑ j : Fin n, f (.col j)) + f .sink := by
  rw [← (bipartiteLambdaVertexEquiv m n).symm.sum_comp]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, add_assoc]
  rfl

/-- Directed arrow family of the `λ`-bounded bipartite flow network: a single arrow
`source → row i`, `row i → col j`, and `col j → sink`, and no other arrows. -/
def BipartiteLambdaArrow (m n : ℕ) :
    BipartiteLambdaVertex m n → BipartiteLambdaVertex m n → Type
  | .source, .row _ | .row _, .col _ | .col _, .sink => PUnit
  | _, _ => PEmpty

/-- Every arrow type of `Matrix.BipartiteLambdaArrow` is finite. -/
instance instFintypeBipartiteLambdaArrow (m n : ℕ) :
    ∀ u v : BipartiteLambdaVertex m n, Fintype (BipartiteLambdaArrow m n u v)
  | .source, .row _ | .row _, .col _ | .col _, .sink => inferInstanceAs (Fintype PUnit)
  | .source, .source | .source, .col _ | .source, .sink | .row _, .source | .row _, .row _
  | .row _, .sink | .col _, .source | .col _, .row _ | .col _, .col _ | .sink, _ =>
    inferInstanceAs (Fintype PEmpty)

/-- Every arrow type of `Matrix.BipartiteLambdaArrow` has decidable equality. -/
instance instDecidableEqBipartiteLambdaArrow (m n : ℕ) :
    ∀ u v : BipartiteLambdaVertex m n, DecidableEq (BipartiteLambdaArrow m n u v)
  | .source, .row _ | .row _, .col _ | .col _, .sink => inferInstanceAs (DecidableEq PUnit)
  | .source, .source | .source, .col _ | .source, .sink | .row _, .source | .row _, .row _
  | .row _, .sink | .col _, .source | .col _, .row _ | .col _, .col _ | .sink, _ =>
    inferInstanceAs (DecidableEq PEmpty)

section ArrowSums

variable {m n : ℕ} {M : Type*} [AddCommMonoid M]

local notation "Arr" => BipartiteLambdaArrow m n

@[simp]
private lemma sum_arrow_src_row (i : Fin m) (g : Arr .source (.row i) → M) :
    ∑ e, g e = g PUnit.unit :=
  Fintype.sum_eq_single PUnit.unit fun ⟨⟩ h ↦ (h rfl).elim

@[simp]
private lemma sum_arrow_row_col (i : Fin m) (j : Fin n) (g : Arr (.row i) (.col j) → M) :
    ∑ e, g e = g PUnit.unit :=
  Fintype.sum_eq_single PUnit.unit fun ⟨⟩ h ↦ (h rfl).elim

@[simp]
private lemma sum_arrow_col_sink (j : Fin n) (g : Arr (.col j) .sink → M) :
    ∑ e, g e = g PUnit.unit :=
  Fintype.sum_eq_single PUnit.unit fun ⟨⟩ h ↦ (h rfl).elim

@[simp]
private lemma sum_arrow_to_src (u : BipartiteLambdaVertex m n) (g : Arr u .source → M) :
    ∑ e, g e = 0 := by
  cases u <;> exact Fintype.sum_eq_zero g fun e ↦ nomatch e

@[simp]
private lemma sum_arrow_from_sink (v : BipartiteLambdaVertex m n) (g : Arr .sink v → M) :
    ∑ e, g e = 0 := by
  cases v <;> exact Fintype.sum_eq_zero g fun e ↦ nomatch e

@[simp]
private lemma sum_arrow_src_col (j : Fin n) (g : Arr .source (.col j) → M) :
    ∑ e, g e = 0 :=
  Fintype.sum_eq_zero g fun e ↦ nomatch e

@[simp]
private lemma sum_arrow_src_sink (g : Arr .source .sink → M) :
    ∑ e, g e = 0 :=
  Fintype.sum_eq_zero g fun e ↦ nomatch e

@[simp]
private lemma sum_arrow_row_row (i i' : Fin m) (g : Arr (.row i) (.row i') → M) :
    ∑ e, g e = 0 :=
  Fintype.sum_eq_zero g fun e ↦ nomatch e

@[simp]
private lemma sum_arrow_row_sink (i : Fin m) (g : Arr (.row i) .sink → M) :
    ∑ e, g e = 0 :=
  Fintype.sum_eq_zero g fun e ↦ nomatch e

@[simp]
private lemma sum_arrow_col_row (j : Fin n) (i : Fin m) (g : Arr (.col j) (.row i) → M) :
    ∑ e, g e = 0 :=
  Fintype.sum_eq_zero g fun e ↦ nomatch e

@[simp]
private lemma sum_arrow_col_col (j j' : Fin n) (g : Arr (.col j) (.col j') → M) :
    ∑ e, g e = 0 :=
  Fintype.sum_eq_zero g fun e ↦ nomatch e

end ArrowSums

/-! ### 2. Excess calculus on the `λ`-bounded bipartite arrow family -/

section Excess

variable {m n : ℕ} {K : Type*} [AddCommGroup K]

/-- The excess of an assignment at `source` is minus the total value leaving `source`. -/
theorem excessAt_bipartiteLambda_source
    (f : TauCeti.Assignment (BipartiteLambdaArrow m n) K) :
    TauCeti.excessAt f .source = -∑ i : Fin m, f (x := .source) (y := .row i) PUnit.unit := by
  simp [TauCeti.excessAt_def, sum_bipartiteLambdaVertex]

/-- The excess of an assignment at `row i` is incoming value from `source` minus row outflow. -/
theorem excessAt_bipartiteLambda_row
    (f : TauCeti.Assignment (BipartiteLambdaArrow m n) K) (i : Fin m) :
    TauCeti.excessAt f (.row i) = f (x := .source) (y := .row i) PUnit.unit -
      ∑ j : Fin n, f (x := .row i) (y := .col j) PUnit.unit := by
  simp [TauCeti.excessAt_def, sum_bipartiteLambdaVertex]

/-- The excess of an assignment at `col j` is column inflow minus outgoing value to `sink`. -/
theorem excessAt_bipartiteLambda_col
    (f : TauCeti.Assignment (BipartiteLambdaArrow m n) K) (j : Fin n) :
    TauCeti.excessAt f (.col j) =
      (∑ i : Fin m, f (x := .row i) (y := .col j) PUnit.unit) -
        f (x := .col j) (y := .sink) PUnit.unit := by
  simp [TauCeti.excessAt_def, sum_bipartiteLambdaVertex]

/-- The excess of an assignment at `sink` is the total value entering `sink`. -/
theorem excessAt_bipartiteLambda_sink
    (f : TauCeti.Assignment (BipartiteLambdaArrow m n) K) :
    TauCeti.excessAt f .sink = ∑ j : Fin n, f (x := .col j) (y := .sink) PUnit.unit := by
  simp [TauCeti.excessAt_def, sum_bipartiteLambdaVertex]

end Excess

/-! ### 3. Capacities and cut bounds -/

section CapacitiesAndCuts

variable {m n : ℕ}

/-- The integral capacity assignment for entry bound `lam : ℕ`, row sums `p : Fin m → ℕ`, and
column sums `q : Fin n → ℕ`: capacity `p i` on `source → row i`, `lam` on `row i → col j`, and
`q j` on `col j → sink`. -/
def bipartiteLambdaFlowCap (lam : ℕ) (p : Fin m → ℕ) (q : Fin n → ℕ) :
    TauCeti.Assignment (BipartiteLambdaArrow m n) ℤ := fun ⦃u v⦄ e ↦
  match u, v, e with
  | .source, .row i, _ => (p i : ℤ)
  | .row _, .col _, _ => (lam : ℤ)
  | .col j, .sink, _ => (q j : ℤ)

lemma bipartiteLambdaFlowCap_def (lam : ℕ) (p : Fin m → ℕ) (q : Fin n → ℕ) :
    bipartiteLambdaFlowCap lam p q = fun ⦃u v⦄ e ↦
      match u, v, e with
      | .source, .row i, _ => (p i : ℤ)
      | .row _, .col _, _ => (lam : ℤ)
      | .col j, .sink, _ => (q j : ℤ) := rfl

@[simp, grind =]
lemma bipartiteLambdaFlowCap_source_row (lam : ℕ) (p : Fin m → ℕ) (q : Fin n → ℕ) (i : Fin m) :
    bipartiteLambdaFlowCap lam p q (x := .source) (y := .row i) PUnit.unit = (p i : ℤ) := rfl

@[simp, grind =]
lemma bipartiteLambdaFlowCap_row_col (lam : ℕ) (p : Fin m → ℕ) (q : Fin n → ℕ)
    (i : Fin m) (j : Fin n) :
    bipartiteLambdaFlowCap lam p q (x := .row i) (y := .col j) PUnit.unit = (lam : ℤ) := rfl

@[simp, grind =]
lemma bipartiteLambdaFlowCap_col_sink (lam : ℕ) (p : Fin m → ℕ) (q : Fin n → ℕ) (j : Fin n) :
    bipartiteLambdaFlowCap lam p q (x := .col j) (y := .sink) PUnit.unit = (q j : ℤ) := rfl

/-- The `λ`-bounded bipartite capacity assignment is pointwise nonnegative. -/
theorem bipartiteLambdaFlowCap_nonneg (lam : ℕ) (p : Fin m → ℕ) (q : Fin n → ℕ) :
    0 ≤ bipartiteLambdaFlowCap lam p q := by
  intro u v e
  change 0 ≤ bipartiteLambdaFlowCap lam p q e
  cases u <;> cases v <;> cases e <;> simp

/-- The `source`–`sink` cut containing `source`, the rows in `I`, and the columns outside `J`. -/
def bipartiteLambdaCut (I : Finset (Fin m)) (J : Finset (Fin n)) :
    Finset (BipartiteLambdaVertex m n) :=
  insert .source ((I.image BipartiteLambdaVertex.row) ∪ (Jᶜ.image BipartiteLambdaVertex.col))

lemma bipartiteLambdaCut_def (I : Finset (Fin m)) (J : Finset (Fin n)) :
    bipartiteLambdaCut I J =
      insert .source ((I.image BipartiteLambdaVertex.row) ∪
        (Jᶜ.image BipartiteLambdaVertex.col)) := rfl

@[simp]
lemma source_mem_bipartiteLambdaCut (I : Finset (Fin m)) (J : Finset (Fin n)) :
    BipartiteLambdaVertex.source ∈ bipartiteLambdaCut I J := by
  simp [bipartiteLambdaCut]

@[simp]
lemma sink_notMem_bipartiteLambdaCut (I : Finset (Fin m)) (J : Finset (Fin n)) :
    BipartiteLambdaVertex.sink ∉ bipartiteLambdaCut I J := by
  simp [bipartiteLambdaCut]

@[simp, grind =]
lemma row_mem_bipartiteLambdaCut (I : Finset (Fin m)) (J : Finset (Fin n)) (i : Fin m) :
    BipartiteLambdaVertex.row i ∈ bipartiteLambdaCut I J ↔ i ∈ I := by
  simp [bipartiteLambdaCut]

@[simp, grind =]
lemma col_mem_bipartiteLambdaCut (I : Finset (Fin m)) (J : Finset (Fin n)) (j : Fin n) :
    BipartiteLambdaVertex.col j ∈ bipartiteLambdaCut I J ↔ j ∉ J := by
  simp [bipartiteLambdaCut]

/-- Every vertex set containing `source` and excluding `sink` is `bipartiteLambdaCut I J` for the
included rows `I` and excluded columns `J`. -/
theorem eq_bipartiteLambdaCut {S : Finset (BipartiteLambdaVertex m n)}
    (hs : BipartiteLambdaVertex.source ∈ S) (ht : BipartiteLambdaVertex.sink ∉ S) :
    S = bipartiteLambdaCut (univ.filter fun i : Fin m ↦ BipartiteLambdaVertex.row i ∈ S)
      (univ.filter fun j : Fin n ↦ BipartiteLambdaVertex.col j ∉ S) := by
  ext v
  cases v <;> simp [hs, ht]

private lemma sum_ite_notMem_eq_sum_compl {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (w : α → ℤ) : (∑ a : α, if a ∈ s then 0 else w a) = ∑ a ∈ sᶜ, w a := by
  have hite (a : α) : (if a ∈ s then 0 else w a) = if a ∈ sᶜ then w a else 0 := by
    by_cases ha : a ∈ s <;> simp [ha]
  simp_rw [hite, sum_ite_mem, univ_inter]

/-- The capacity leaving `bipartiteLambdaCut I J` equals
`(∑ i ∈ Iᶜ, p i) + lam * |I| * |J| + (∑ j ∈ Jᶜ, q j)`. -/
theorem arrowSum_bipartiteLambdaFlowCap_cut (lam : ℕ) (p : Fin m → ℕ) (q : Fin n → ℕ)
    (I : Finset (Fin m)) (J : Finset (Fin n)) :
    TauCeti.arrowSum (bipartiteLambdaFlowCap lam p q)
        (bipartiteLambdaCut I J) (bipartiteLambdaCut I J)ᶜ =
      (∑ i ∈ Iᶜ, (p i : ℤ)) + (lam * I.card * J.card : ℤ) + ∑ j ∈ Jᶜ, (q j : ℤ) := by
  have hmid :
      (∑ i : Fin m, ∑ j : Fin n, if i ∈ I ∧ j ∈ J then (lam : ℤ) else 0) =
        (lam * I.card * J.card : ℤ) := by
    have hinner (i : Fin m) :
        (∑ j : Fin n, if i ∈ I ∧ j ∈ J then (lam : ℤ) else 0) =
          if i ∈ I then (J.card : ℤ) * (lam : ℤ) else 0 := by
      by_cases hi : i ∈ I
      · simp [hi, sum_ite_mem]
      · simp [hi]
    simp_rw [hinner, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    ring
  rw [TauCeti.arrowSum_eq_sum_ite]
  simp [sum_bipartiteLambdaVertex, sum_ite_notMem_eq_sum_compl, hmid]

/-- Weak duality across the source cut `{source}`: every flow has value at most `∑ i, p i`. -/
theorem bipartiteLambdaFlow_val_le_sum_rows {lam : ℕ} {p : Fin m → ℕ} {q : Fin n → ℕ}
    (f : TauCeti.Flow (bipartiteLambdaFlowCap lam p q) .source .sink) :
    f.val ≤ ∑ i : Fin m, (p i : ℤ) := by
  have hcut := f.val_le_arrowSum (S := bipartiteLambdaCut (∅ : Finset (Fin m)) univ)
    (source_mem_bipartiteLambdaCut _ _) (sink_notMem_bipartiteLambdaCut _ _)
  rw [arrowSum_bipartiteLambdaFlowCap_cut] at hcut
  simpa using hcut

/-- Weak duality across the sink cut `{sink}ᶜ`: every flow has value at most `∑ j, q j`. -/
theorem bipartiteLambdaFlow_val_le_sum_cols {lam : ℕ} {p : Fin m → ℕ} {q : Fin n → ℕ}
    (f : TauCeti.Flow (bipartiteLambdaFlowCap lam p q) .source .sink) :
    f.val ≤ ∑ j : Fin n, (q j : ℤ) := by
  have hcut := f.val_le_arrowSum (S := bipartiteLambdaCut univ (∅ : Finset (Fin n)))
    (source_mem_bipartiteLambdaCut _ _) (sink_notMem_bipartiteLambdaCut _ _)
  rw [arrowSum_bipartiteLambdaFlowCap_cut] at hcut
  simpa using hcut

end CapacitiesAndCuts

/-! ### 4. Correspondence between `λ`-bounded matrices and saturating flows -/

section Correspondence

variable {lam m n : ℕ} {p : Fin m → ℕ} {q : Fin n → ℕ}

/-- Construct the canonical saturating `TauCeti.Flow` from a `lam`-bounded matrix `A` with row
sums `p` and column sums `q`. -/
def matrixToBipartiteLambdaFlow (A : Matrix (Fin m) (Fin n) ℕ) (hA : ∀ i j, A i j ≤ lam)
    (hp : ∀ i, ∑ j, A i j = p i) (hq : ∀ j, ∑ i, A i j = q j) :
    TauCeti.Flow (bipartiteLambdaFlowCap lam p q) .source .sink where
  toFun := fun ⦃u v⦄ e ↦ match u, v, e with
    | .source, .row i, _ => (p i : ℤ)
    | .row i, .col j, _ => (A i j : ℤ)
    | .col j, .sink, _ => (q j : ℤ)
  mem_Icc := ⟨fun u v e ↦ by cases u <;> cases v <;> cases e <;> exact Int.natCast_nonneg _,
    fun u v e ↦ by
      cases u <;> cases v <;> cases e
      · exact le_rfl
      · rename_i i j; exact Int.ofNat_le.mpr (hA i j)
      · exact le_rfl⟩
  conserve v hvs hvt := by
    cases v with
    | source => exact (hvs rfl).elim
    | sink => exact (hvt rfl).elim
    | row i =>
      rw [excessAt_bipartiteLambda_row]
      dsimp only
      exact sub_eq_zero.mpr (by exact_mod_cast (hp i).symm)
    | col j =>
      rw [excessAt_bipartiteLambda_col]
      dsimp only
      exact sub_eq_zero.mpr (by exact_mod_cast hq j)
  excessAt_sink_nonneg := by
    rw [excessAt_bipartiteLambda_sink]
    exact sum_nonneg fun j _ ↦ Int.natCast_nonneg (q j)

@[simp, grind =]
lemma matrixToBipartiteLambdaFlow_toFun_source_row (A : Matrix (Fin m) (Fin n) ℕ)
    (hA : ∀ i j, A i j ≤ lam) (hp : ∀ i, ∑ j, A i j = p i) (hq : ∀ j, ∑ i, A i j = q j)
    (i : Fin m) :
    (matrixToBipartiteLambdaFlow A hA hp hq).toFun (x := .source) (y := .row i) .unit =
      (p i : ℤ) := rfl

@[simp, grind =]
lemma matrixToBipartiteLambdaFlow_toFun_row_col (A : Matrix (Fin m) (Fin n) ℕ)
    (hA : ∀ i j, A i j ≤ lam) (hp : ∀ i, ∑ j, A i j = p i) (hq : ∀ j, ∑ i, A i j = q j)
    (i : Fin m) (j : Fin n) :
    (matrixToBipartiteLambdaFlow A hA hp hq).toFun (x := .row i) (y := .col j) .unit =
      (A i j : ℤ) := rfl

@[simp, grind =]
lemma matrixToBipartiteLambdaFlow_toFun_col_sink (A : Matrix (Fin m) (Fin n) ℕ)
    (hA : ∀ i j, A i j ≤ lam) (hp : ∀ i, ∑ j, A i j = p i) (hq : ∀ j, ∑ i, A i j = q j)
    (j : Fin n) :
    (matrixToBipartiteLambdaFlow A hA hp hq).toFun (x := .col j) (y := .sink) .unit =
      (q j : ℤ) := rfl

/-- The flow induced by a realizing `lam`-bounded matrix saturates the total row sum
`∑ i, p i`. -/
@[simp]
theorem val_matrixToBipartiteLambdaFlow (A : Matrix (Fin m) (Fin n) ℕ)
    (hA : ∀ i j, A i j ≤ lam) (hp : ∀ i, ∑ j, A i j = p i) (hq : ∀ j, ∑ i, A i j = q j) :
    (matrixToBipartiteLambdaFlow A hA hp hq).val = ∑ i : Fin m, (p i : ℤ) := by
  have hsrc := (matrixToBipartiteLambdaFlow A hA hp hq).excessAt_source
  rw [excessAt_bipartiteLambda_source] at hsrc
  simpa using neg_inj.mp hsrc.symm

/-- The flow induced by a realizing `lam`-bounded matrix is a maximum flow. -/
theorem isMaximum_matrixToBipartiteLambdaFlow (A : Matrix (Fin m) (Fin n) ℕ)
    (hA : ∀ i j, A i j ≤ lam) (hp : ∀ i, ∑ j, A i j = p i) (hq : ∀ j, ∑ i, A i j = q j) :
    (matrixToBipartiteLambdaFlow A hA hp hq).IsMaximum :=
  TauCeti.Flow.isMaximum_iff.mpr fun g ↦
    (bipartiteLambdaFlow_val_le_sum_rows g).trans_eq
      (val_matrixToBipartiteLambdaFlow A hA hp hq).symm

/-- Extract the `m × n` natural-number matrix from an integral flow via `row i → col j`
values. -/
def bipartiteLambdaFlowToMatrix
    (f : TauCeti.Flow (bipartiteLambdaFlowCap lam p q) .source .sink) :
    Matrix (Fin m) (Fin n) ℕ :=
  Matrix.of fun i j ↦ (f.toFun (x := .row i) (y := .col j) PUnit.unit).toNat

lemma bipartiteLambdaFlowToMatrix_def
    (f : TauCeti.Flow (bipartiteLambdaFlowCap lam p q) .source .sink) :
    bipartiteLambdaFlowToMatrix f =
      Matrix.of fun i j ↦ (f.toFun (x := .row i) (y := .col j) PUnit.unit).toNat := rfl

@[simp, grind =]
lemma bipartiteLambdaFlowToMatrix_apply
    (f : TauCeti.Flow (bipartiteLambdaFlowCap lam p q) .source .sink) (i : Fin m) (j : Fin n) :
    bipartiteLambdaFlowToMatrix f i j =
      (f.toFun (x := .row i) (y := .col j) PUnit.unit).toNat := rfl

/-- Casting `bipartiteLambdaFlowToMatrix f i j` to `ℤ` recovers
`f.toFun (.row i → .col j)`. -/
theorem intCast_bipartiteLambdaFlowToMatrix
    (f : TauCeti.Flow (bipartiteLambdaFlowCap lam p q) .source .sink) (i : Fin m) (j : Fin n) :
    (bipartiteLambdaFlowToMatrix f i j : ℤ) =
      f.toFun (x := .row i) (y := .col j) PUnit.unit :=
  Int.toNat_of_nonneg (f.nonneg (x := .row i) (y := .col j) PUnit.unit)

/-- Every integral flow in the `λ`-bounded bipartite capacity network induces a matrix with
entries at most `lam`. -/
theorem le_lam_bipartiteLambdaFlowToMatrix
    (f : TauCeti.Flow (bipartiteLambdaFlowCap lam p q) .source .sink) (i : Fin m) (j : Fin n) :
    bipartiteLambdaFlowToMatrix f i j ≤ lam := by
  have hhi : f.toFun (x := .row i) (y := .col j) PUnit.unit ≤ (lam : ℤ) :=
    f.le_upper (x := .row i) (y := .col j) PUnit.unit
  have hcast := intCast_bipartiteLambdaFlowToMatrix f i j
  omega

/-- The value of a `λ`-bounded bipartite flow equals the total flow leaving `source`. -/
theorem bipartiteLambdaFlow_val_eq_sum_source_row
    (f : TauCeti.Flow (bipartiteLambdaFlowCap lam p q) .source .sink) :
    f.val = ∑ i : Fin m, f.toFun (x := .source) (y := .row i) PUnit.unit := by
  have hsrc := f.excessAt_source
  rw [excessAt_bipartiteLambda_source] at hsrc
  exact neg_inj.mp hsrc.symm

/-- The value of a `λ`-bounded bipartite flow equals the total flow entering `sink`. -/
theorem bipartiteLambdaFlow_val_eq_sum_col_sink
    (f : TauCeti.Flow (bipartiteLambdaFlowCap lam p q) .source .sink) :
    f.val = ∑ j : Fin n, f.toFun (x := .col j) (y := .sink) PUnit.unit := by
  rw [TauCeti.BoundedFlow.val_def, excessAt_bipartiteLambda_sink]

/-- Flow conservation at `row i`: flow from `source` equals the row sum of bipartite edge
flows. -/
theorem bipartiteLambdaFlow_toFun_source_row_eq_sum
    (f : TauCeti.Flow (bipartiteLambdaFlowCap lam p q) .source .sink) (i : Fin m) :
    f.toFun (x := .source) (y := .row i) PUnit.unit =
      ∑ j : Fin n, f.toFun (x := .row i) (y := .col j) PUnit.unit := by
  have h := f.conserve (.row i) (by simp) (by simp)
  rw [excessAt_bipartiteLambda_row] at h
  exact sub_eq_zero.mp h

/-- Flow conservation at `col j`: flow to `sink` equals the column sum of bipartite edge
flows. -/
theorem bipartiteLambdaFlow_toFun_col_sink_eq_sum
    (f : TauCeti.Flow (bipartiteLambdaFlowCap lam p q) .source .sink) (j : Fin n) :
    f.toFun (x := .col j) (y := .sink) PUnit.unit =
      ∑ i : Fin m, f.toFun (x := .row i) (y := .col j) PUnit.unit := by
  have h := f.conserve (.col j) (by simp) (by simp)
  rw [excessAt_bipartiteLambda_col] at h
  exact (sub_eq_zero.mp h).symm

/-- A flow of value `∑ i, p i` saturates every `source → row i` edge. -/
theorem bipartiteLambdaFlow_toFun_source_row_eq_of_val_eq
    (f : TauCeti.Flow (bipartiteLambdaFlowCap lam p q) .source .sink)
    (hval : f.val = ∑ i : Fin m, (p i : ℤ)) (i : Fin m) :
    f.toFun (x := .source) (y := .row i) PUnit.unit = (p i : ℤ) :=
  (sum_eq_sum_iff_of_le (s := univ) fun i' _ ↦
    f.le_upper (x := .source) (y := .row i') PUnit.unit).mp
    ((bipartiteLambdaFlow_val_eq_sum_source_row f).symm.trans hval) i (mem_univ i)

/-- When `∑ i, p i = ∑ j, q j`, a flow of value `∑ i, p i` saturates every `col j → sink`
edge. -/
theorem bipartiteLambdaFlow_toFun_col_sink_eq_of_val_eq
    (f : TauCeti.Flow (bipartiteLambdaFlowCap lam p q) .source .sink)
    (hsum : ∑ i, p i = ∑ j, q j) (hval : f.val = ∑ i : Fin m, (p i : ℤ)) (j : Fin n) :
    f.toFun (x := .col j) (y := .sink) PUnit.unit = (q j : ℤ) := by
  have hpq : (∑ i : Fin m, (p i : ℤ)) = ∑ j' : Fin n, (q j' : ℤ) := by exact_mod_cast hsum
  exact (sum_eq_sum_iff_of_le (s := univ) fun j' _ ↦
    f.le_upper (x := .col j') (y := .sink) PUnit.unit).mp
    ((bipartiteLambdaFlow_val_eq_sum_col_sink f).symm.trans (hval.trans hpq)) j (mem_univ j)

/-- A flow of value `∑ i, p i` induces a matrix whose `i`-th row sum equals `p i`. -/
theorem sum_bipartiteLambdaFlowToMatrix_row_of_val_eq
    (f : TauCeti.Flow (bipartiteLambdaFlowCap lam p q) .source .sink)
    (hval : f.val = ∑ i : Fin m, (p i : ℤ)) (i : Fin m) :
    ∑ j : Fin n, bipartiteLambdaFlowToMatrix f i j = p i := by
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_sum, sum_congr rfl fun j _ ↦ intCast_bipartiteLambdaFlowToMatrix f i j,
    ← bipartiteLambdaFlow_toFun_source_row_eq_sum,
    bipartiteLambdaFlow_toFun_source_row_eq_of_val_eq f hval]

/-- When `∑ i, p i = ∑ j, q j`, a flow of value `∑ i, p i` induces a matrix whose `j`-th column
sum equals `q j`. -/
theorem sum_bipartiteLambdaFlowToMatrix_col_of_val_eq
    (f : TauCeti.Flow (bipartiteLambdaFlowCap lam p q) .source .sink)
    (hsum : ∑ i, p i = ∑ j, q j) (hval : f.val = ∑ i : Fin m, (p i : ℤ)) (j : Fin n) :
    ∑ i : Fin m, bipartiteLambdaFlowToMatrix f i j = q j := by
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_sum, sum_congr rfl fun i _ ↦ intCast_bipartiteLambdaFlowToMatrix f i j,
    ← bipartiteLambdaFlow_toFun_col_sink_eq_sum,
    bipartiteLambdaFlow_toFun_col_sink_eq_of_val_eq f hsum hval]

/-- Round-trip identity: extracting a matrix from `matrixToBipartiteLambdaFlow` recovers the
matrix. -/
@[simp]
theorem bipartiteLambdaFlowToMatrix_matrixToBipartiteLambdaFlow (A : Matrix (Fin m) (Fin n) ℕ)
    (hA : ∀ i j, A i j ≤ lam) (hp : ∀ i, ∑ j, A i j = p i) (hq : ∀ j, ∑ i, A i j = q j) :
    bipartiteLambdaFlowToMatrix (matrixToBipartiteLambdaFlow A hA hp hq) = A := by
  ext i j
  simp

/-- Round-trip identity: reconstructing a flow from `bipartiteLambdaFlowToMatrix` recovers any
saturating flow when `∑ i, p i = ∑ j, q j`. -/
theorem matrixToBipartiteLambdaFlow_bipartiteLambdaFlowToMatrix
    (f : TauCeti.Flow (bipartiteLambdaFlowCap lam p q) .source .sink)
    (hsum : ∑ i, p i = ∑ j, q j) (hval : f.val = ∑ i : Fin m, (p i : ℤ)) :
    matrixToBipartiteLambdaFlow (bipartiteLambdaFlowToMatrix f)
      (le_lam_bipartiteLambdaFlowToMatrix f)
      (sum_bipartiteLambdaFlowToMatrix_row_of_val_eq f hval)
      (sum_bipartiteLambdaFlowToMatrix_col_of_val_eq f hsum hval) = f := by
  ext u v e
  cases u <;> cases v <;> cases e
  · exact (bipartiteLambdaFlow_toFun_source_row_eq_of_val_eq f hval _).symm
  · exact intCast_bipartiteLambdaFlowToMatrix f _ _
  · exact (bipartiteLambdaFlow_toFun_col_sink_eq_of_val_eq f hsum hval _).symm

/-- Canonical bijection between saturating integral flows in the `λ`-bounded bipartite capacity
network and `lam`-bounded matrices with prescribed row sums `p` and column sums `q`, assuming
`∑ i, p i = ∑ j, q j`. -/
def bipartiteLambdaFlowEquivBoundedMatrix (hsum : ∑ i, p i = ∑ j, q j) :
    {f : TauCeti.Flow (bipartiteLambdaFlowCap lam p q) .source .sink //
      f.val = ∑ i, (p i : ℤ)} ≃
      {A : Matrix (Fin m) (Fin n) ℕ //
        (∀ i j, A i j ≤ lam) ∧ (∀ i, ∑ j, A i j = p i) ∧ (∀ j, ∑ i, A i j = q j)} where
  toFun f := ⟨bipartiteLambdaFlowToMatrix f.1, le_lam_bipartiteLambdaFlowToMatrix f.1,
    sum_bipartiteLambdaFlowToMatrix_row_of_val_eq f.1 f.2,
    sum_bipartiteLambdaFlowToMatrix_col_of_val_eq f.1 hsum f.2⟩
  invFun A := ⟨matrixToBipartiteLambdaFlow A.1 A.2.1 A.2.2.1 A.2.2.2,
    val_matrixToBipartiteLambdaFlow A.1 A.2.1 A.2.2.1 A.2.2.2⟩
  left_inv f := Subtype.ext (matrixToBipartiteLambdaFlow_bipartiteLambdaFlowToMatrix f.1 hsum f.2)
  right_inv A :=
    Subtype.ext (bipartiteLambdaFlowToMatrix_matrixToBipartiteLambdaFlow A.1 A.2.1 A.2.2.1 A.2.2.2)

@[simp, grind =]
lemma bipartiteLambdaFlowEquivBoundedMatrix_apply_coe (hsum : ∑ i, p i = ∑ j, q j)
    (f : {f : TauCeti.Flow (bipartiteLambdaFlowCap lam p q) .source .sink //
      f.val = ∑ i, (p i : ℤ)}) :
    (bipartiteLambdaFlowEquivBoundedMatrix hsum f).1 = bipartiteLambdaFlowToMatrix f.1 := rfl

@[simp, grind =]
lemma bipartiteLambdaFlowEquivBoundedMatrix_symm_apply_coe (hsum : ∑ i, p i = ∑ j, q j)
    (A : {A : Matrix (Fin m) (Fin n) ℕ //
      (∀ i j, A i j ≤ lam) ∧ (∀ i, ∑ j, A i j = p i) ∧ (∀ j, ∑ i, A i j = q j)}) :
    ((bipartiteLambdaFlowEquivBoundedMatrix hsum).symm A).1 =
      matrixToBipartiteLambdaFlow A.1 A.2.1 A.2.2.1 A.2.2.2 := rfl

end Correspondence

/-! ### 5. Maximum-flow, min-cut, and `λ`-bounded Gale--Ryser characterizations -/

section Characterizations

variable {lam m n : ℕ}

/-- An integral maximum flow always exists in the `λ`-bounded bipartite capacity network. -/
theorem exists_isMaximum_bipartiteLambdaFlow (lam : ℕ) (p : Fin m → ℕ) (q : Fin n → ℕ) :
    ∃ f : TauCeti.Flow (bipartiteLambdaFlowCap lam p q) .source .sink, f.IsMaximum :=
  TauCeti.Flow.exists_isMaximum (bipartiteLambdaFlowCap_nonneg lam p q)

variable {p : Fin m → ℕ} {q : Fin n → ℕ}

/-- When `∑ i, p i = ∑ j, q j`, a `lam`-bounded matrix with row sums `p` and column sums `q`
exists iff an integral flow of value `∑ i, p i` exists in the `λ`-bounded bipartite capacity
network. -/
theorem exists_le_lam_iff_exists_bipartiteLambdaFlow (hsum : ∑ i, p i = ∑ j, q j) :
    (∃ A : Matrix (Fin m) (Fin n) ℕ,
      (∀ i j, A i j ≤ lam) ∧ (∀ i, ∑ j, A i j = p i) ∧ (∀ j, ∑ i, A i j = q j)) ↔
    (∃ f : TauCeti.Flow (bipartiteLambdaFlowCap lam p q) .source .sink,
      f.val = ∑ i : Fin m, (p i : ℤ)) :=
  ⟨fun ⟨A, hA, hp, hq⟩ ↦
      ⟨matrixToBipartiteLambdaFlow A hA hp hq, val_matrixToBipartiteLambdaFlow A hA hp hq⟩,
    fun ⟨f, hval⟩ ↦
      ⟨bipartiteLambdaFlowToMatrix f, le_lam_bipartiteLambdaFlowToMatrix f,
        sum_bipartiteLambdaFlowToMatrix_row_of_val_eq f hval,
        sum_bipartiteLambdaFlowToMatrix_col_of_val_eq f hsum hval⟩⟩

/-- When `∑ i, p i = ∑ j, q j`, a `lam`-bounded matrix with row sums `p` and column sums `q`
exists iff every maximum integral flow in the `λ`-bounded bipartite capacity network has value
`∑ i, p i`. -/
theorem exists_le_lam_iff_forall_isMaximum_val_eq (hsum : ∑ i, p i = ∑ j, q j) :
    (∃ A : Matrix (Fin m) (Fin n) ℕ,
      (∀ i j, A i j ≤ lam) ∧ (∀ i, ∑ j, A i j = p i) ∧ (∀ j, ∑ i, A i j = q j)) ↔
    (∀ f : TauCeti.Flow (bipartiteLambdaFlowCap lam p q) .source .sink,
      f.IsMaximum → f.val = ∑ i : Fin m, (p i : ℤ)) := by
  rw [exists_le_lam_iff_exists_bipartiteLambdaFlow hsum]
  refine ⟨fun ⟨g, hg⟩ f hf ↦ le_antisymm (bipartiteLambdaFlow_val_le_sum_rows f)
    (hg ▸ TauCeti.Flow.isMaximum_iff.mp hf g), fun h ↦ ?_⟩
  obtain ⟨f, hf⟩ := exists_isMaximum_bipartiteLambdaFlow lam p q
  exact ⟨f, h f hf⟩

/-- **Max-flow / min-cut `λ`-bounded Gale--Ryser cut characterization.** When
`∑ i, p i = ∑ j, q j`, a `lam`-bounded matrix with row sums `p` and column sums `q` exists iff
for every row subset `I` and column subset `J`,
`∑ i ∈ I, p i ≤ lam * |I| * |J| + ∑ j ∈ Jᶜ, q j`. -/
theorem exists_le_lam_iff_forall_cut (hsum : ∑ i, p i = ∑ j, q j) :
    (∃ A : Matrix (Fin m) (Fin n) ℕ,
      (∀ i j, A i j ≤ lam) ∧ (∀ i, ∑ j, A i j = p i) ∧ (∀ j, ∑ i, A i j = q j)) ↔
    (∀ (I : Finset (Fin m)) (J : Finset (Fin n)),
      ∑ i ∈ I, p i ≤ lam * I.card * J.card + ∑ j ∈ Jᶜ, q j) := by
  rw [exists_le_lam_iff_exists_bipartiteLambdaFlow hsum]
  refine ⟨fun ⟨f, hval⟩ I J ↦ ?_, fun hcut ↦ ?_⟩
  · have hle := f.val_le_arrowSum (S := bipartiteLambdaCut I J)
      (source_mem_bipartiteLambdaCut I J) (sink_notMem_bipartiteLambdaCut I J)
    rw [hval, arrowSum_bipartiteLambdaFlowCap_cut,
      ← sum_add_sum_compl I (fun i ↦ (p i : ℤ))] at hle
    have hZ : (∑ i ∈ I, (p i : ℤ)) ≤ (lam * I.card * J.card : ℤ) + ∑ j ∈ Jᶜ, (q j : ℤ) := by
      omega
    exact_mod_cast hZ
  · obtain ⟨f, S, hs, ht, hfS⟩ := TauCeti.Flow.exists_val_eq_arrowSum
      (show (BipartiteLambdaVertex.source : BipartiteLambdaVertex m n) ≠ .sink by simp)
      (bipartiteLambdaFlowCap_nonneg lam p q)
    refine ⟨f, le_antisymm (bipartiteLambdaFlow_val_le_sum_rows f) ?_⟩
    set I : Finset (Fin m) := univ.filter fun i ↦ BipartiteLambdaVertex.row i ∈ S
    set J : Finset (Fin n) := univ.filter fun j ↦ BipartiteLambdaVertex.col j ∉ S
    have hS : S = bipartiteLambdaCut I J := eq_bipartiteLambdaCut hs ht
    rw [hfS, hS, arrowSum_bipartiteLambdaFlowCap_cut,
      ← sum_add_sum_compl I (fun i ↦ (p i : ℤ))]
    have hIJ :
        (∑ i ∈ I, (p i : ℤ)) ≤ (lam * I.card * J.card : ℤ) + ∑ j ∈ Jᶜ, (q j : ℤ) := by
      exact_mod_cast hcut I J
    omega

/-- **`λ`-bounded Gale--Ryser subset-min characterization.** When `∑ i, p i = ∑ j, q j`, a
`lam`-bounded matrix with row sums `p` and column sums `q` exists iff for every column subset
`J`, `∑ j ∈ J, q j ≤ ∑ i, min (p i) (lam * |J|)`. -/
theorem exists_le_lam_iff_forall_sum_le_sum_min (hsum : ∑ i, p i = ∑ j, q j) :
    (∃ A : Matrix (Fin m) (Fin n) ℕ,
      (∀ i j, A i j ≤ lam) ∧ (∀ i, ∑ j, A i j = p i) ∧ (∀ j, ∑ i, A i j = q j)) ↔
    (∀ J : Finset (Fin n), ∑ j ∈ J, q j ≤ ∑ i : Fin m, min (p i) (lam * J.card)) := by
  rw [exists_le_lam_iff_forall_cut hsum]
  have hdual (I : Finset (Fin m)) (J : Finset (Fin n)) :
      (∑ i ∈ I, p i ≤ lam * I.card * J.card + ∑ j ∈ Jᶜ, q j) ↔
        (∑ j ∈ J, q j ≤ lam * I.card * J.card + ∑ i ∈ Iᶜ, p i) := by
    have hp : ∑ i ∈ I, p i + ∑ i ∈ Iᶜ, p i = ∑ i, p i := sum_add_sum_compl I p
    have hq : ∑ j ∈ J, q j + ∑ j ∈ Jᶜ, q j = ∑ j, q j := sum_add_sum_compl J q
    omega
  simp_rw [hdual]
  refine ⟨fun h J ↦ ?_, fun h I J ↦ (h J).trans ?_⟩
  · set I : Finset (Fin m) := univ.filter fun i ↦ lam * J.card ≤ p i
    have hmin :
        ∑ i : Fin m, min (p i) (lam * J.card) = lam * I.card * J.card + ∑ i ∈ Iᶜ, p i := by
      rw [← sum_add_sum_compl I (fun i ↦ min (p i) (lam * J.card))]
      congr 1
      · calc ∑ i ∈ I, min (p i) (lam * J.card) = ∑ _i ∈ I, (lam * J.card) :=
              sum_congr rfl fun i hi ↦ min_eq_right (mem_filter.mp hi).2
          _ = I.card * (lam * J.card) := by simp
          _ = lam * I.card * J.card := by ring
      · refine sum_congr rfl fun i hi ↦ min_eq_left ?_
        have hnot : ¬ lam * J.card ≤ p i := by simpa [I] using hi
        omega
    exact hmin ▸ h I J
  · rw [← sum_add_sum_compl I (fun i ↦ min (p i) (lam * J.card))]
    exact add_le_add
      ((sum_le_sum fun _ _ ↦ min_le_right _ _).trans_eq (by rw [sum_const, smul_eq_mul]; ring))
      (sum_le_sum fun _ _ ↦ min_le_left _ _)

private lemma filter_lt_card_fin {n k : ℕ} (hk : k ≤ n) :
    (univ.filter fun j : Fin n ↦ j.1 < k).card = k := by
  have hmap : (univ.filter fun j : Fin n ↦ j.1 < k) = univ.map (Fin.castLEEmb hk) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨t, ht⟩ ↦ ht ▸ t.2⟩
  rw [hmap, card_map, card_fin]

private lemma sum_subset_le_sum_prefix_of_antitone {n : ℕ} {q : Fin n → ℕ} (hq : Antitone q)
    (J : Finset (Fin n)) :
    ∑ j ∈ J, q j ≤ ∑ j : Fin n with j.1 < J.card, q j := by
  set k := J.card
  have hkn : k ≤ n := by simpa using card_le_univ J
  set e : Fin k ↪o Fin n := J.orderEmbOfFin rfl
  have hval_le : ∀ t : Fin k, t.1 ≤ (e t).1 := by
    intro t
    obtain ⟨v, hv⟩ := t
    induction v with
    | zero => exact Nat.zero_le _
    | succ v ih =>
      have hlt : (⟨v, by omega⟩ : Fin k) < ⟨v + 1, hv⟩ := Fin.mk_lt_mk.mpr (Nat.lt_succ_self v)
      have he : e ⟨v, by omega⟩ < e ⟨v + 1, hv⟩ := e.strictMono hlt
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) (Fin.lt_def.mp he))
  have hJ_sum : ∑ j ∈ J, q j = ∑ t : Fin k, q (e t) := by
    rw [← Finset.map_orderEmbOfFin_univ J rfl, Finset.sum_map]
    rfl
  have hpref_sum : ∑ j : Fin n with j.1 < k, q j = ∑ t : Fin k, q (Fin.castLE hkn t) := by
    have hmap : (univ.filter fun j : Fin n ↦ j.1 < k) = univ.map (Fin.castLEEmb hkn) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
      exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨t, ht⟩ ↦ ht ▸ t.2⟩
    rw [hmap, Finset.sum_map]
    rfl
  rw [hJ_sum, hpref_sum]
  exact Finset.sum_le_sum fun t _ ↦ hq (Fin.le_def.mpr (hval_le t))

/-- **General `\lambda`-bounded Gale--Ryser Theorem.** Let `lam : ℕ`,
`p : Fin m → ℕ`, and `q : Fin n → ℕ` with `q` antitone and `∑ i, p i = ∑ j, q j`. There exists
an `m × n` matrix `A` with natural-number entries `A i j ≤ lam`, row sums `p`, and column sums `q`
if and only if `∑ j : Fin n with j.1 < k, q j ≤ ∑ i : Fin m, min (p i) (lam * k)` for all
`1 ≤ k ≤ n`. (In the source paper this is stated for positive integers `lam`; the equivalence holds
unconditionally for all `lam : ℕ`.) -/
theorem exists_le_lam_matrix_of_antitone_iff (lam : ℕ) {m n : ℕ} (p : Fin m → ℕ)
    {q : Fin n → ℕ} (hq : Antitone q) (hsum : ∑ i, p i = ∑ j, q j) :
    (∃ A : Matrix (Fin m) (Fin n) ℕ,
      (∀ i j, A i j ≤ lam) ∧ (∀ i, ∑ j, A i j = p i) ∧ (∀ j, ∑ i, A i j = q j)) ↔
    (∀ k : ℕ, 1 ≤ k → k ≤ n →
      ∑ j : Fin n with j.1 < k, q j ≤ ∑ i : Fin m, min (p i) (lam * k)) := by
  rw [exists_le_lam_iff_forall_sum_le_sum_min hsum]
  refine ⟨fun h k _ hkn ↦ ?_, fun h J ↦ ?_⟩
  · have hJ := h (univ.filter fun j : Fin n ↦ j.1 < k)
    rwa [filter_lt_card_fin hkn] at hJ
  · rcases Nat.eq_zero_or_pos J.card with hzero | hpos
    · have hJ : J = ∅ := card_eq_zero.mp hzero
      simp [hJ]
    · have hkn : J.card ≤ n := by simpa using card_le_univ J
      exact (sum_subset_le_sum_prefix_of_antitone hq J).trans (h J.card hpos hkn)

/-- **`{0, 1}`-matrix specialization of Gale--Ryser (`lam = 1`).** For antitone `q : Fin n → ℕ`
with `∑ i, p i = ∑ j, q j`, there exists an `m × n` `{0, 1}`-matrix with row sums `p` and
column sums `q` if and only if `∑ j : Fin n with j.1 < k, q j ≤ ∑ i : Fin m, min (p i) k` for
all `1 ≤ k ≤ n`. -/
theorem exists_zeroOne_matrix_of_antitone_iff {m n : ℕ} (p : Fin m → ℕ)
    {q : Fin n → ℕ} (hq : Antitone q) (hsum : ∑ i, p i = ∑ j, q j) :
    (∃ A : Matrix (Fin m) (Fin n) ℕ,
      (∀ i j, A i j = 0 ∨ A i j = 1) ∧
        (∀ i, ∑ j, A i j = p i) ∧ (∀ j, ∑ i, A i j = q j)) ↔
    (∀ k : ℕ, 1 ≤ k → k ≤ n →
      ∑ j : Fin n with j.1 < k, q j ≤ ∑ i : Fin m, min (p i) k) := by
  have hle :
      (∃ A : Matrix (Fin m) (Fin n) ℕ,
        (∀ i j, A i j = 0 ∨ A i j = 1) ∧
          (∀ i, ∑ j, A i j = p i) ∧ (∀ j, ∑ i, A i j = q j)) ↔
      (∃ A : Matrix (Fin m) (Fin n) ℕ,
        (∀ i j, A i j ≤ 1) ∧ (∀ i, ∑ j, A i j = p i) ∧ (∀ j, ∑ i, A i j = q j)) := by
    constructor
    · rintro ⟨A, hA, hp, hq'⟩
      exact ⟨A, fun i j ↦ by rcases hA i j with h0 | h1 <;> omega, hp, hq'⟩
    · rintro ⟨A, hA, hp, hq'⟩
      exact ⟨A, fun i j ↦ by have := hA i j; omega, hp, hq'⟩
  rw [hle, exists_le_lam_matrix_of_antitone_iff 1 p hq hsum]
  simp only [one_mul]

end Characterizations

/-! ### 6. Nontrivial positive and negative witnesses -/

section Witnesses

/-- Nontrivial positive flow witness on `Fin 2 × Fin 2` with `lam = 2`, `p = ![3, 1]`, and
`q = ![2, 2]`: the matrix `[[2, 1], [0, 1]]` induces a saturating maximum integral flow of value
`4`. -/
theorem exists_nontrivial_bipartiteLambdaFlow_and_matrix :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℕ)
      (f : TauCeti.Flow (bipartiteLambdaFlowCap 2 ![3, 1] ![2, 2]) .source .sink),
      (∀ i j, A i j ≤ 2) ∧ (∀ i, ∑ j, A i j = (![3, 1] : Fin 2 → ℕ) i) ∧
        (∀ j, ∑ i, A i j = (![2, 2] : Fin 2 → ℕ) j) ∧
        f.val = 4 ∧ f.IsMaximum ∧ bipartiteLambdaFlowToMatrix f = A := by
  let A : Matrix (Fin 2) (Fin 2) ℕ := Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 2
    | 0, 1 => 1
    | 1, 0 => 0
    | _, _ => 1
  have hA : ∀ i j, A i j ≤ 2 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [A]
  have hp (i : Fin 2) : ∑ j : Fin 2, A i j = (![3, 1] : Fin 2 → ℕ) i := by
    fin_cases i <;> simp [A, Fin.sum_univ_two]
  have hq (j : Fin 2) : ∑ i : Fin 2, A i j = (![2, 2] : Fin 2 → ℕ) j := by
    fin_cases j <;> simp [A, Fin.sum_univ_two]
  refine ⟨A, matrixToBipartiteLambdaFlow A hA hp hq, hA, hp, hq, ?_,
    isMaximum_matrixToBipartiteLambdaFlow A hA hp hq,
    bipartiteLambdaFlowToMatrix_matrixToBipartiteLambdaFlow A hA hp hq⟩
  rw [val_matrixToBipartiteLambdaFlow]
  simp [Fin.sum_univ_two]

/-- Concrete realizable `Fin 3 × Fin 3` witness for `lam = 2`: `p = ![5, 3, 2]` and antitone
`q = ![4, 3, 3]` have equal total sum `10`, admit a `{0, 1, 2}`-matrix realization, and admit no
`{0, 1}`-matrix realization (`lam = 1`). -/
theorem exists_le_two_realizable_fin3 :
    let p : Fin 3 → ℕ := ![5, 3, 2]
    let q : Fin 3 → ℕ := ![4, 3, 3]
    Antitone q ∧ (∑ i, p i = ∑ j, q j) ∧
      (∃ A : Matrix (Fin 3) (Fin 3) ℕ,
        (∀ i j, A i j ≤ 2) ∧ (∀ i, ∑ j, A i j = p i) ∧ (∀ j, ∑ i, A i j = q j)) ∧
      (¬ ∃ A : Matrix (Fin 3) (Fin 3) ℕ,
        (∀ i j, A i j ≤ 1) ∧ (∀ i, ∑ j, A i j = p i) ∧ (∀ j, ∑ i, A i j = q j)) := by
  have hq : Antitone (![4, 3, 3] : Fin 3 → ℕ) := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hsum : (∑ i : Fin 3, (![5, 3, 2] : Fin 3 → ℕ) i) =
      ∑ j : Fin 3, (![4, 3, 3] : Fin 3 → ℕ) j := by
    simp [Fin.sum_univ_three]
  refine ⟨hq, hsum, ?_, ?_⟩
  · rw [exists_le_lam_matrix_of_antitone_iff 2 ![5, 3, 2] hq hsum]
    intro k hk1 hk3
    interval_cases k <;> simp [sum_filter, Fin.sum_univ_three]
  · rw [exists_le_lam_matrix_of_antitone_iff 1 ![5, 3, 2] hq hsum]
    intro h
    have h1 := h 1 le_rfl (by omega)
    simp [sum_filter, Fin.sum_univ_three] at h1

/-- Concrete sharp non-realizable `Fin 3 × Fin 3` witness for `lam = 2`: `p = ![6, 1, 1]` and
antitone `q = ![4, 4, 0]` satisfy all entry bounds `≤ 2 * 3 = 6` and equal total sum `8`, yet
admit no matrix with entries `≤ 2` because the Gale--Ryser inequality fails at `k = 2`. -/
theorem exists_le_two_nonrealizable_fin3 :
    let p : Fin 3 → ℕ := ![6, 1, 1]
    let q : Fin 3 → ℕ := ![4, 4, 0]
    Antitone q ∧ (∀ i, p i ≤ 6) ∧ (∀ j, q j ≤ 6) ∧ (∑ i, p i = ∑ j, q j) ∧
      (¬ ∃ A : Matrix (Fin 3) (Fin 3) ℕ,
        (∀ i j, A i j ≤ 2) ∧ (∀ i, ∑ j, A i j = p i) ∧ (∀ j, ∑ i, A i j = q j)) := by
  have hq : Antitone (![4, 4, 0] : Fin 3 → ℕ) := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hsum : (∑ i : Fin 3, (![6, 1, 1] : Fin 3 → ℕ) i) =
      ∑ j : Fin 3, (![4, 4, 0] : Fin 3 → ℕ) j := by
    simp [Fin.sum_univ_three]
  refine ⟨hq, fun i ↦ by fin_cases i <;> simp, fun j ↦ by fin_cases j <;> simp, hsum, ?_⟩
  rw [exists_le_lam_matrix_of_antitone_iff 2 ![6, 1, 1] hq hsum]
  intro h
  have h2 := h 2 (by omega) (by omega)
  simp [sum_filter, Fin.sum_univ_three] at h2

/-- Concrete realizable `Fin 3 × Fin 3` witness for `lam = 1`: `p = ![2, 2, 1]` and antitone
`q = ![2, 2, 1]` admit a `{0, 1}`-valued matrix realization. -/
theorem exists_zeroOne_realizable_fin3 :
    let p : Fin 3 → ℕ := ![2, 2, 1]
    let q : Fin 3 → ℕ := ![2, 2, 1]
    Antitone q ∧ (∑ i, p i = ∑ j, q j) ∧
      (∃ A : Matrix (Fin 3) (Fin 3) ℕ,
        (∀ i j, A i j = 0 ∨ A i j = 1) ∧
          (∀ i, ∑ j, A i j = p i) ∧ (∀ j, ∑ i, A i j = q j)) := by
  have hq : Antitone (![2, 2, 1] : Fin 3 → ℕ) := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hsum : (∑ i : Fin 3, (![2, 2, 1] : Fin 3 → ℕ) i) =
      ∑ j : Fin 3, (![2, 2, 1] : Fin 3 → ℕ) j := by
    simp [Fin.sum_univ_three]
  refine ⟨hq, hsum, ?_⟩
  rw [exists_zeroOne_matrix_of_antitone_iff ![2, 2, 1] hq hsum]
  intro k hk1 hk3
  interval_cases k <;> simp [sum_filter, Fin.sum_univ_three]

/-- Concrete sharp non-realizable `Fin 3 × Fin 3` witness for `lam = 1`: `p = ![3, 1, 1]` and
antitone `q = ![3, 2, 0]` satisfy all bounds `≤ 3` and equal total sum `5`, yet admit no
`{0, 1}`-matrix realization because the Gale--Ryser inequality fails at `k = 2`. -/
theorem exists_zeroOne_nonrealizable_fin3 :
    let p : Fin 3 → ℕ := ![3, 1, 1]
    let q : Fin 3 → ℕ := ![3, 2, 0]
    Antitone q ∧ (∀ i, p i ≤ 3) ∧ (∀ j, q j ≤ 3) ∧ (∑ i, p i = ∑ j, q j) ∧
      (¬ ∃ A : Matrix (Fin 3) (Fin 3) ℕ,
        (∀ i j, A i j = 0 ∨ A i j = 1) ∧
          (∀ i, ∑ j, A i j = p i) ∧ (∀ j, ∑ i, A i j = q j)) := by
  have hq : Antitone (![3, 2, 0] : Fin 3 → ℕ) := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hsum : (∑ i : Fin 3, (![3, 1, 1] : Fin 3 → ℕ) i) =
      ∑ j : Fin 3, (![3, 2, 0] : Fin 3 → ℕ) j := by
    simp [Fin.sum_univ_three]
  refine ⟨hq, fun i ↦ by fin_cases i <;> simp, fun j ↦ by fin_cases j <;> simp, hsum, ?_⟩
  rw [exists_zeroOne_matrix_of_antitone_iff ![3, 1, 1] hq hsum]
  intro h
  have h2 := h 2 (by omega) (by omega)
  simp [sum_filter, Fin.sum_univ_three] at h2

end Witnesses

end Matrix
