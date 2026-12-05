module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Harry Hylock, Karl Michael Schmidt, and Matthew C. Lettington, "Counts of Hamiltonian Paths and
Cycles for Complete Multipartite Graphs" (listed as "Enumerating Hamiltonian Paths and Cycles"
in source metadata), arXiv:2610.06644 (2026-10-05), https://arxiv.org/abs/2610.06644. Original
paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Papers.arxiv_2610_06644.Defs

import Papers.arxiv_2610_06644.BoundaryDistinctWords
import Papers.arxiv_2610_06644.HamiltonianPaths

/-!
# Source Discrepancy Counterexamples and Sharp Repaired Statements

This module formalizes concrete counterexamples (on genuine carriers satisfying the standing
assumptions of Hylock, Schmidt, and Lettington, `arXiv:2610.06644v1`) and sharp repaired statements
for the two statement discrepancies in the compiled source `HPCwithCMG.tex`, all scoped inside
`namespace Papers.arxiv_2610_06644`:

1. **Sign-exponent typographical slip in the generating-function readout (`HPCwithCMG.tex`,
   line 399)**:
   the final readout display in the proof of Theorem 2 writes the sign factor `(-1)^{|k|}`
   in place of `(-1)^{|l|}` in the sum over `0_m ≤ l ≤ k`. Modeling that literal expression as
   `tildeSmirnovLine399Misprinted`, we exhibit concrete counterexamples for both
   `k = ![1, 0]` (`1_2 + k = ![2, 1]`, giving `-4 ≠ 0`) and `k = ![1, 1, 1]`
   (`1_3 + k = ![2, 2, 2]`, where every multiplicity is at least `2` and the true count is
   positive, giving `-180 ≠ 24`), and prove the sharp repaired identity
   `tildeSmirnovLine399_repaired` with exponent `(-1)^{|l|}`.
2. **Two-vertex boundary `K_{1,1}` (`|V| = 2`) in the cycle-counting formula and parity remark
   (`HPCwithCMG.tex`, lines 414–420 and line 441)**:
   on `K_{1,1}` (`V = fun _ : Fin 2 ↦ Fin 1`, with `m = 2` nonempty partite sets of size `1` and
   total vertex count `|V| = 2`), simple-graph cycles require length at least `3`, so
   `K_{1,1}` has `0` directed Hamiltonian cycles and is not Hamiltonian, whereas the right-hand
   side of Theorem 3 evaluates to `2 * (1 / 2) = 1`; meanwhile the cyclic-order model
   `DirectedHamiltonianCycleOrder` has cardinality `1`, which is odd because cycle
   reversal fixes a `2`-cycle. Under the sharp boundary `3 ≤ Fintype.card (Σ i, V i)`,
   `completeMultipartiteGraph.k11_repaired_of_three_le` and
   `completeMultipartiteGraph.k11_repaired_formula_of_three_le` establish that both
   cycle models agree in cardinality, their common count is even, and the rational counting formula
   holds identically.

## Main declarations

- `Papers.arxiv_2610_06644.tildeSmirnovLine399Misprinted`,
  `Papers.arxiv_2610_06644.tildeSmirnovLine399Misprinted_def`: literal rational sum with sign factor
  `(-1) ^ (∑ i, k i)` from `HPCwithCMG.tex`, line 399.
- `Papers.arxiv_2610_06644.tildeSmirnovLine399_counterexample`,
  `Papers.arxiv_2610_06644.tildeSmirnovLine399_counterexample_two_le`: concrete counterexamples at
  `k = ![1, 0]` (`-4` versus `0`) and `k = ![1, 1, 1]` (`-180` versus `24`).
- `Papers.arxiv_2610_06644.tildeSmirnovLine399_repaired`: sharp repaired shifted inversion formula
  with sign factor `(-1) ^ (∑ i, l i)` for `2 ≤ Fintype.card ι`.
- `Papers.arxiv_2610_06644.completeMultipartiteGraph.k11_counterexample`: `K_{1,1}` boundary
  counterexample showing `0` simple-graph Hamiltonian cycles against formula value `1` and odd
  cyclic-order count `1`.
- `Papers.arxiv_2610_06644.completeMultipartiteGraph.k11_repaired_of_three_le`,
  `Papers.arxiv_2610_06644.completeMultipartiteGraph.k11_repaired_formula_of_three_le`: sharp
  repaired model agreement, evenness, and rational enumeration formula for
  `3 ≤ Fintype.card (Σ i, V i)`.

## Source correspondence

Corresponds to `HPCwithCMG.tex` (`arXiv:2610.06644v1`, Section 3):
- Theorem 2 (proof display, line 399): `tildeSmirnovLine399Misprinted`,
  `tildeSmirnovLine399_counterexample`,
  `tildeSmirnovLine399_counterexample_two_le`,
  `tildeSmirnovLine399_repaired`.
- Theorem 3 (lines 414–420) and Remark 3 (parity remark, line 441):
  `completeMultipartiteGraph.k11_counterexample`,
  `completeMultipartiteGraph.k11_repaired_of_three_le`,
  `completeMultipartiteGraph.k11_repaired_formula_of_three_le`.
-/

@[expose] public section

open scoped Finset Nat
open SimpleGraph Combinatorics

namespace Papers.arxiv_2610_06644

section SignExponentDiscrepancy

/-- Literal rational sum with sign factor `(-1 : ℚ) ^ (∑ i, k i)` rather than
`(-1 : ℚ) ^ (∑ i, l i)` over the box `0 ≤ l ≤ k`. -/
def tildeSmirnovLine399Misprinted {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι → ℕ) : ℚ :=
  ∑ l ∈ piIcc (fun _ ↦ 0) k,
    (-1 : ℚ) ^ (∑ i, k i) * (∏ i, ((k i).choose (l i) : ℚ)) *
      tildeEFormula (fun i ↦ 1 + k i - l i)

/-- Definitional unfolding of `tildeSmirnovLine399Misprinted`. -/
theorem tildeSmirnovLine399Misprinted_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ι → ℕ) :
    tildeSmirnovLine399Misprinted k =
      ∑ l ∈ piIcc (fun _ ↦ 0) k,
        (-1 : ℚ) ^ (∑ i, k i) * (∏ i, ((k i).choose (l i) : ℚ)) *
          tildeEFormula (fun i ↦ 1 + k i - l i) :=
  rfl

private lemma piIcc_sum_fin_two {R : Type*} [AddCommMonoid R] (a b : Fin 2 → ℕ)
    (f : (Fin 2 → ℕ) → R) :
    ∑ l ∈ piIcc a b, f l =
      ∑ l₀ ∈ Finset.Icc (a 0) (b 0), ∑ l₁ ∈ Finset.Icc (a 1) (b 1), f ![l₀, l₁] := by
  rw [piIcc_def, ← Finset.sum_product']
  refine Finset.sum_bij'
    (fun l _ ↦ (l 0, l 1))
    (fun p _ ↦ ![p.1, p.2]) ?_ ?_ ?_ ?_ ?_
  · intro l hl
    rw [Fintype.mem_piFinset] at hl
    exact Finset.mem_product.mpr ⟨hl 0, hl 1⟩
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨h0, h1⟩
    rw [Fintype.mem_piFinset]
    intro i
    fin_cases i
    · exact h0
    · exact h1
  · intro l _
    ext i
    fin_cases i <;> rfl
  · intro _ _
    rfl
  · intro l _
    have hl : ![l 0, l 1] = l := by
      ext i
      fin_cases i <;> rfl
    rw [hl]

private lemma piIcc_sum_fin_three {R : Type*} [AddCommMonoid R] (a b : Fin 3 → ℕ)
    (f : (Fin 3 → ℕ) → R) :
    ∑ l ∈ piIcc a b, f l =
      ∑ l₀ ∈ Finset.Icc (a 0) (b 0),
        ∑ l₁ ∈ Finset.Icc (a 1) (b 1),
          ∑ l₂ ∈ Finset.Icc (a 2) (b 2), f ![l₀, l₁, l₂] := by
  rw [piIcc_def]
  simp_rw [← Finset.sum_product']
  refine Finset.sum_bij'
    (fun l _ ↦ (l 0, (l 1, l 2)))
    (fun p _ ↦ ![p.1, p.2.1, p.2.2]) ?_ ?_ ?_ ?_ ?_
  · intro l hl
    rw [Fintype.mem_piFinset] at hl
    exact Finset.mem_product.mpr ⟨hl 0, Finset.mem_product.mpr ⟨hl 1, hl 2⟩⟩
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨h0, hp2⟩
    rcases Finset.mem_product.mp hp2 with ⟨h1, h2⟩
    rw [Fintype.mem_piFinset]
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · intro l _
    ext i
    fin_cases i <;> rfl
  · intro _ _
    rfl
  · intro l _
    have hl : ![l 0, l 1, l 2] = l := by
      ext i
      fin_cases i <;> rfl
    rw [hl]

private lemma tildeEFormula_fin_two_eq (a b res : ℕ)
    (h : 1 ≤ a ∧ 1 ≤ b ∧ (a + b) * (a + b - 1) * res =
      ((a + b)! / (a ! * b !)) * ((a + b) * (a + b - 1) - (a * (a - 1) + b * (b - 1)))) :
    tildeEFormula (![a, b] : Fin 2 → ℕ) = (res : ℚ) := by
  rcases h with ⟨ha, hb, hval⟩
  have hcard : 2 ≤ Fintype.card (Fin 2) := by decide
  have hn : ∀ i : Fin 2, 1 ≤ (![a, b] : Fin 2 → ℕ) i := fun i ↦ by
    fin_cases i <;> [exact ha; exact hb]
  have hnat := mul_tildeE_eq_nat (n := ![a, b]) (by simp [Fin.sum_univ_two]; omega)
  rw [Nat.multinomial_univ_two] at hnat
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hnat
  have heq : tildeE (![a, b] : Fin 2 → ℕ) = res :=
    Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by omega) (by omega)) (hnat.trans hval.symm)
  rw [← tildeE_eq_tildeEFormula hcard hn, heq]

private lemma tildeEFormula_fin_three_eq (a b c res : ℕ)
    (h : 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ (a + b + c) * (a + b + c - 1) * res =
      ((a + b + c)! / (a ! * b ! * c !)) *
        ((a + b + c) * (a + b + c - 1) - (a * (a - 1) + b * (b - 1) + c * (c - 1)))) :
    tildeEFormula (![a, b, c] : Fin 3 → ℕ) = (res : ℚ) := by
  rcases h with ⟨ha, hb, hc, hval⟩
  have hcard : 2 ≤ Fintype.card (Fin 3) := by decide
  have hn : ∀ i : Fin 3, 1 ≤ (![a, b, c] : Fin 3 → ℕ) i := fun i ↦ by
    fin_cases i <;> [exact ha; exact hb; exact hc]
  have hnat := mul_tildeE_eq_nat (n := ![a, b, c]) (by simp [Fin.sum_univ_three]; omega)
  rw [Nat.multinomial_univ_three] at hnat
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hnat
  have hnat' : (a + b + c) * (a + b + c - 1) * tildeE (![a, b, c] : Fin 3 → ℕ) =
      ((a + b + c)! / (a ! * b ! * c !)) *
        ((a + b + c) * (a + b + c - 1) - (a * (a - 1) + b * (b - 1) + c * (c - 1))) := by
    simpa only [← add_assoc] using hnat
  have heq : tildeE (![a, b, c] : Fin 3 → ℕ) = res :=
    Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by omega) (by omega)) (hnat'.trans hval.symm)
  rw [← tildeE_eq_tildeEFormula hcard hn, heq]

/-- Counterexample to the `(-1) ^ (∑ i, k i)` sign exponent at `k = ![1, 0]` (`1 + k = ![2, 1]`):
`tildeSmirnovLine399Misprinted k = -4`, whereas `tildeSmirnov (fun i ↦ 1 + k i) = 0`. -/
theorem tildeSmirnovLine399_counterexample :
    let k : Fin 2 → ℕ := ![1, 0]
    tildeSmirnovLine399Misprinted k = -4 ∧
      (tildeSmirnov (fun i ↦ 1 + k i) : ℚ) = 0 ∧
      tildeSmirnovLine399Misprinted k ≠ (tildeSmirnov (fun i ↦ 1 + k i) : ℚ) := by
  intro k
  have hmisp : tildeSmirnovLine399Misprinted k = -4 := by
    rw [tildeSmirnovLine399Misprinted_def, piIcc_sum_fin_two]
    have hIcc0 : Finset.Icc 0 (k 0) = {0, 1} := by decide
    have hIcc1 : Finset.Icc 0 (k 1) = {0} := by decide
    rw [hIcc0, hIcc1]
    simp only [Finset.sum_singleton, Finset.sum_insert, Finset.mem_singleton, zero_ne_one,
      not_false_eq_true, Fin.sum_univ_two, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, k]
    have hsub : ∀ l₀ l₁ : ℕ,
        (fun i : Fin 2 ↦ 1 + (![1, 0] : Fin 2 → ℕ) i - ![l₀, l₁] i) = ![2 - l₀, 1 - l₁] :=
      fun l₀ l₁ ↦ by ext i; fin_cases i <;> rfl
    simp only [hsub]
    rw [tildeEFormula_fin_two_eq 2 1 2 (by decide),
      tildeEFormula_fin_two_eq 1 1 2 (by decide)]
    norm_num
  have htrue : (tildeSmirnov (fun i ↦ 1 + k i) : ℚ) = 0 := by
    have hk_eq : (fun i : Fin 2 ↦ 1 + k i) = ![2, 1] := by
      ext i; fin_cases i <;> rfl
    rw [hk_eq, tildeSmirnov_witness_21, Nat.cast_zero]
  refine ⟨hmisp, htrue, ?_⟩
  rw [hmisp, htrue]
  norm_num

/-- Sharp repaired shifted binomial-inversion formula for `tildeSmirnov`: for at
least `2` colors (`2 ≤ Fintype.card ι`) and any shift `k : ι → ℕ`, replacing `(-1) ^ (∑ i, k i)`
with the summation-variable sign `(-1) ^ (∑ i, l i)` yields `(tildeSmirnov (fun i ↦ 1 + k i) : ℚ)`.
-/
theorem tildeSmirnovLine399_repaired {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) (k : ι → ℕ) :
    (tildeSmirnov (fun i ↦ 1 + k i) : ℚ) =
      ∑ l ∈ piIcc (fun _ ↦ 0) k,
        (-1 : ℚ) ^ (∑ i, l i) * (∏ i, ((k i).choose (l i) : ℚ)) *
          tildeEFormula (fun i ↦ 1 + k i - l i) := by
  have hn : ∀ i, 1 ≤ 1 + k i := fun i ↦ Nat.le_add_right 1 (k i)
  rw [tildeSmirnov_eq_tildeSmirnovFormula hcard hn, tildeSmirnovFormula_def]
  simp only [Nat.add_sub_cancel_left]

/-- Counterexample with multiplicities `≥ 2` in every color (`k = ![1, 1, 1]`, so
`1 + k = ![2, 2, 2]`): `tildeSmirnovLine399Misprinted k = -180`, whereas the true circular Smirnov
count is `tildeSmirnov (fun i ↦ 1 + k i) = 24`. -/
theorem tildeSmirnovLine399_counterexample_two_le :
    let k : Fin 3 → ℕ := ![1, 1, 1]
    tildeSmirnovLine399Misprinted k = -180 ∧
      (tildeSmirnov (fun i ↦ 1 + k i) : ℚ) = 24 ∧
      tildeSmirnovLine399Misprinted k ≠ (tildeSmirnov (fun i ↦ 1 + k i) : ℚ) := by
  intro k
  have hIcc0 : Finset.Icc 0 (k 0) = {0, 1} := by decide
  have hIcc1 : Finset.Icc 0 (k 1) = {0, 1} := by decide
  have hIcc2 : Finset.Icc 0 (k 2) = {0, 1} := by decide
  have hsub : ∀ l₀ l₁ l₂ : ℕ,
      (fun i : Fin 3 ↦ 1 + (![1, 1, 1] : Fin 3 → ℕ) i - ![l₀, l₁, l₂] i) =
        ![2 - l₀, 2 - l₁, 2 - l₂] :=
    fun l₀ l₁ l₂ ↦ by ext i; fin_cases i <;> rfl
  have hmisp : tildeSmirnovLine399Misprinted k = -180 := by
    rw [tildeSmirnovLine399Misprinted_def, piIcc_sum_fin_three, hIcc0, hIcc1, hIcc2]
    simp only [Finset.sum_singleton, Finset.sum_insert, Finset.mem_singleton, zero_ne_one,
      not_false_eq_true, Fin.sum_univ_three, Fin.prod_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, k, hsub]
    rw [tildeEFormula_fin_three_eq 2 2 2 72 (by decide),
      tildeEFormula_fin_three_eq 2 2 1 24 (by decide),
      tildeEFormula_fin_three_eq 2 1 2 24 (by decide),
      tildeEFormula_fin_three_eq 1 2 2 24 (by decide),
      tildeEFormula_fin_three_eq 2 1 1 10 (by decide),
      tildeEFormula_fin_three_eq 1 2 1 10 (by decide),
      tildeEFormula_fin_three_eq 1 1 2 10 (by decide),
      tildeEFormula_fin_three_eq 1 1 1 6 (by decide)]
    norm_num
  have htrue : (tildeSmirnov (fun i ↦ 1 + k i) : ℚ) = 24 := by
    have hcard : 2 ≤ Fintype.card (Fin 3) := by decide
    rw [tildeSmirnovLine399_repaired hcard k, piIcc_sum_fin_three, hIcc0, hIcc1, hIcc2]
    simp only [Finset.sum_singleton, Finset.sum_insert, Finset.mem_singleton, zero_ne_one,
      not_false_eq_true, Fin.sum_univ_three, Fin.prod_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, k, hsub]
    rw [tildeEFormula_fin_three_eq 2 2 2 72 (by decide),
      tildeEFormula_fin_three_eq 2 2 1 24 (by decide),
      tildeEFormula_fin_three_eq 2 1 2 24 (by decide),
      tildeEFormula_fin_three_eq 1 2 2 24 (by decide),
      tildeEFormula_fin_three_eq 2 1 1 10 (by decide),
      tildeEFormula_fin_three_eq 1 2 1 10 (by decide),
      tildeEFormula_fin_three_eq 1 1 2 10 (by decide),
      tildeEFormula_fin_three_eq 1 1 1 6 (by decide)]
    norm_num
  refine ⟨hmisp, htrue, ?_⟩
  rw [hmisp, htrue]
  norm_num

end SignExponentDiscrepancy

namespace completeMultipartiteGraph

section SmallGraphBoundary

/-- Two-vertex boundary counterexample `K_{1,1}` (`V = fun _ : Fin 2 ↦ Fin 1`, with `2` nonempty
partite sets of size `1` and `2` vertices in total):
1. `completeMultipartiteGraph V` has `0` directed Hamiltonian cycles and is not Hamiltonian;
2. the rational expression `tildeSmirnov n * ((∏ i, (n i)!) / |V|)` evaluates to `1`;
3. hence the simple-graph directed Hamiltonian cycle count disagrees with that rational expression;
4. the cyclic-order model `DirectedHamiltonianCycleOrder (completeMultipartiteGraph V)` has
   cardinality `1`, which is not even. -/
theorem k11_counterexample :
    let V : Fin 2 → Type := fun _ ↦ Fin 1
    Fintype.card (DirectedHamiltonianCycle (completeMultipartiteGraph V)) = 0 ∧
      ¬ (completeMultipartiteGraph V).IsHamiltonian ∧
      (tildeSmirnov (fun i ↦ Fintype.card (V i)) : ℚ) *
          ((∏ i, ((Fintype.card (V i))! : ℚ)) / (Fintype.card (Σ i, V i) : ℚ)) = 1 ∧
      (Fintype.card (DirectedHamiltonianCycle (completeMultipartiteGraph V)) : ℚ) ≠
        (tildeSmirnov (fun i ↦ Fintype.card (V i)) : ℚ) *
          ((∏ i, ((Fintype.card (V i))! : ℚ)) / (Fintype.card (Σ i, V i) : ℚ)) ∧
      Fintype.card (DirectedHamiltonianCycleOrder (completeMultipartiteGraph V)) = 1 ∧
      ¬ Even (1 : ℕ) := by
  intro V
  have hcardV : Fintype.card (Σ i, V i) = 2 := by simp [V]
  have hparts : (fun i : Fin 2 ↦ Fintype.card (V i)) = ![1, 1] := by
    ext i
    fin_cases i <;> simp [V]
  have hcyc0 : Fintype.card (DirectedHamiltonianCycle (completeMultipartiteGraph V)) = 0 :=
    card_directedHamiltonianCycle_eq_zero_of_card_le_two (completeMultipartiteGraph V)
      (by omega)
  have hnotHam : ¬ (completeMultipartiteGraph V).IsHamiltonian :=
    not_isHamiltonian_of_card_eq_two hcardV
  have hrhs :
      (tildeSmirnov (fun i ↦ Fintype.card (V i)) : ℚ) *
          ((∏ i, ((Fintype.card (V i))! : ℚ)) / (Fintype.card (Σ i, V i) : ℚ)) = 1 := by
    rw [hparts, tildeSmirnov_witness_11, hcardV, Fin.prod_univ_two]
    simp [V]
  have hne :
      (Fintype.card (DirectedHamiltonianCycle (completeMultipartiteGraph V)) : ℚ) ≠
        (tildeSmirnov (fun i ↦ Fintype.card (V i)) : ℚ) *
          ((∏ i, ((Fintype.card (V i))! : ℚ)) / (Fintype.card (Σ i, V i) : ℚ)) := by
    rw [hcyc0, hrhs]
    norm_num
  have horder1 :
      Fintype.card (DirectedHamiltonianCycleOrder (completeMultipartiteGraph V)) = 1 := by
    have hmul := card_subtype_directedHamiltonianPathAdj_eq (completeMultipartiteGraph V)
    have hadj := card_directedHamiltonianPathAdj V
    rw [hadj, hparts, tildeSmirnov_witness_11, hcardV, Fin.prod_univ_two] at hmul
    have hprod1 : (Fintype.card (V 0))! * (Fintype.card (V 1))! = 1 := by simp [V]
    rw [hprod1] at hmul
    omega
  exact ⟨hcyc0, hnotHam, hrhs, hne, horder1, Nat.not_even_one⟩

/-- Sharp repaired boundary for `completeMultipartiteGraph V`: whenever the total vertex count
satisfies `3 ≤ Fintype.card (Σ i, V i)`, `DirectedHamiltonianCycle` and
`DirectedHamiltonianCycleOrder` have equal cardinality, and that cardinality is even. -/
theorem k11_repaired_of_three_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : ι → Type*) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (h3 : 3 ≤ Fintype.card (Σ i, V i)) :
    Fintype.card (DirectedHamiltonianCycle (completeMultipartiteGraph V)) =
        Fintype.card (DirectedHamiltonianCycleOrder (completeMultipartiteGraph V)) ∧
      Even (Fintype.card (DirectedHamiltonianCycle (completeMultipartiteGraph V))) := by
  have heq := card_directedHamiltonianCycle_eq_order_of_three_le (completeMultipartiteGraph V) h3
  refine ⟨heq, ?_⟩
  rw [heq]
  exact even_card_directedHamiltonianCycleOrder (completeMultipartiteGraph V) h3

/-- Sharp repaired rational enumeration formula for directed Hamiltonian cycles in
`completeMultipartiteGraph V`: for nonempty partite sets `[∀ i, Nonempty (V i)]` and total vertex
count `3 ≤ Fintype.card (Σ i, V i)`, `(Fintype.card (DirectedHamiltonianCycle ...) : ℚ)` equals
`tildeSmirnov n * ((∏ i, (n i)!) / Fintype.card (Σ i, V i))` where `n i = Fintype.card (V i)`. -/
theorem k11_repaired_formula_of_three_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : ι → Type*) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Nonempty (V i)]
    (h3 : 3 ≤ Fintype.card (Σ i, V i)) :
    (Fintype.card (DirectedHamiltonianCycle (completeMultipartiteGraph V)) : ℚ) =
      (tildeSmirnov (fun i ↦ Fintype.card (V i)) : ℚ) *
        ((∏ i, ((Fintype.card (V i))! : ℚ)) / (Fintype.card (Σ i, V i) : ℚ)) := by
  obtain ⟨⟨i₀, _⟩⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card (Σ i, V i))
  have : Nonempty ι := ⟨i₀⟩
  have hmul := card_subtype_directedHamiltonianPathAdj_eq (completeMultipartiteGraph V)
  rw [card_directedHamiltonianPathAdj V,
    ← (k11_repaired_of_three_le V h3).1] at hmul
  have hq := congrArg (Nat.cast (R := ℚ)) hmul
  push_cast at hq
  have hne : (Fintype.card (Σ i, V i) : ℚ) ≠ 0 := by
    exact_mod_cast (by omega : Fintype.card (Σ i, V i) ≠ 0)
  rw [← mul_div_assoc, eq_div_iff hne]
  linarith

end SmallGraphBoundary

end completeMultipartiteGraph

end Papers.arxiv_2610_06644
