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

public import Papers.arxiv_2610_06644.BoundaryDistinctWords
public import Papers.arxiv_2610_06644.HamiltonianPaths

/-!
# Hamiltonian Cycles in Complete Multipartite Graphs

This module proves the enumeration formulas for directed Hamiltonian cycles in complete
multipartite graphs `completeMultipartiteGraph V` and general finite graphs satisfying
`SimpleGraph.IsCompleteMultipartite`, all scoped inside `namespace Papers.arxiv_2610_06644`:

1. **Directed Hamiltonian cycle orders (`DirectedHamiltonianCycleOrder`)**:
   combining the `|V|`-to-1 cycle-closing path correspondence from `Defs.lean` with the circular
   Smirnov path bijection from `HamiltonianPaths.lean` and the closed-form word counts from
   `BoundaryDistinctWords.lean` yields exact product, natural-division, rational, closed-form, and
   expanded multinomial formulas on `completeMultipartiteGraph V` for arbitrary nonempty parts.
2. **Simple-graph directed Hamiltonian cycles (`DirectedHamiltonianCycle`)**:
   when `3 ≤ Fintype.card (Σ i, V i)` (in particular whenever `2 ≤ Fintype.card ι` and every part
   has at least `2` vertices), simple-graph directed Hamiltonian cycles coincide in cardinality
   with cyclic-order representatives, have even cardinality, satisfy the circular Smirnov and
   expanded closed-form counting formulas, and transfer along `IsCompleteMultipartite.iso`.
3. **Concrete benchmarks**:
   explicit evaluations on `K_{1, 2, 1}` (`2` directed Hamiltonian cycles) and `K_{3, 2, 2}`
   (`96` directed Hamiltonian cycles, illustrating the denominator cancellation `(28 * 24) / 7`).

## Main declarations

- `Papers.arxiv_2610_06644.completeMultipartiteGraph.card_mul_directedHamiltonianCycleOrder`,
  `Papers.arxiv_2610_06644.completeMultipartiteGraph.card_directedHamiltonianCycleOrder_eq_div`,
  `Papers.arxiv_2610_06644.completeMultipartiteGraph.card_directedHamiltonianCycleOrder`,
  `completeMultipartiteGraph.card_directedHamiltonianCycleOrder_eq_tildeSmirnovFormula`,
  `completeMultipartiteGraph.card_directedHamiltonianCycleOrder_eq_expanded`.
- `Papers.arxiv_2610_06644.completeMultipartiteGraph.card_directedHamiltonianCycle`,
  `completeMultipartiteGraph.card_directedHamiltonianCycle_eq_tildeSmirnovFormula`,
  `Papers.arxiv_2610_06644.completeMultipartiteGraph.card_directedHamiltonianCycle_eq_expanded`,
  `Papers.arxiv_2610_06644.completeMultipartiteGraph.card_directedHamiltonianCycle_of_two_le`,
  `Papers.arxiv_2610_06644.completeMultipartiteGraph.even_card_directedHamiltonianCycle`,
  `Papers.arxiv_2610_06644.completeMultipartiteGraph.card_directedHamiltonianCycle_fin`,
  `Papers.arxiv_2610_06644.IsCompleteMultipartite.card_directedHamiltonianCycle`.
- `Papers.arxiv_2610_06644.completeMultipartiteGraph.card_directedHamiltonianCycle_witness_121`,
  `Papers.arxiv_2610_06644.completeMultipartiteGraph.card_directedHamiltonianCycle_witness_322`.

## Source correspondence

Corresponds to `HPCwithCMG.tex` (`arXiv:2610.06644v1`, Section 3):
- Theorem 3:
  `completeMultipartiteGraph.card_mul_directedHamiltonianCycleOrder`,
  `completeMultipartiteGraph.card_directedHamiltonianCycleOrder_eq_div`,
  `completeMultipartiteGraph.card_directedHamiltonianCycleOrder`,
  `completeMultipartiteGraph.card_directedHamiltonianCycleOrder_eq_tildeSmirnovFormula`,
  `completeMultipartiteGraph.card_directedHamiltonianCycle`,
  `completeMultipartiteGraph.card_directedHamiltonianCycle_eq_tildeSmirnovFormula`,
  `completeMultipartiteGraph.card_directedHamiltonianCycle_of_two_le`,
  `completeMultipartiteGraph.card_directedHamiltonianCycle_fin`,
  `IsCompleteMultipartite.card_directedHamiltonianCycle`.
- Remark 3 (after Theorem 3; parity, `K_{3, 2, 2}` cancellation, and expanded formula):
  `completeMultipartiteGraph.even_card_directedHamiltonianCycle`,
  `completeMultipartiteGraph.card_directedHamiltonianCycle_witness_322`,
  `completeMultipartiteGraph.card_directedHamiltonianCycleOrder_eq_expanded`,
  `completeMultipartiteGraph.card_directedHamiltonianCycle_eq_expanded`.
-/

@[expose] public section

open scoped Finset Nat
open SimpleGraph Combinatorics

namespace Papers.arxiv_2610_06644

namespace completeMultipartiteGraph

section CycleOrderEnumeration

private lemma tildeSmirnovFormula_mul_eq_expanded {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ι → ℕ) :
    tildeSmirnovFormula n *
        ((∏ i, ((n i)! : ℚ)) / (∑ i, (n i : ℚ))) =
      hamiltonianCycleExpandedFormula n := by
  rw [tildeSmirnovFormula_def, hamiltonianCycleExpandedFormula_def,
    mul_comm]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [mem_piIcc] at hk
  rw [tildeEFormula_def, ← mul_assoc]
  congr 1
  have hcast : ∀ i : ι, ((n i - k i : ℕ) : ℚ) = (n i : ℚ) - (k i : ℚ) := fun i ↦ by
    have hki : k i ≤ n i := (hk i).2.trans (Nat.sub_le _ _)
    exact Nat.cast_sub hki
  simp_rw [hcast]
  have hsum : ∑ i : ι, ((n i : ℚ) - (k i : ℚ)) = (∑ i, (n i : ℚ)) - ∑ i, (k i : ℚ) :=
    Finset.sum_sub_distrib _ _
  rw [hsum]
  ring

/-- Product identity for directed Hamiltonian cycle orders in `completeMultipartiteGraph V`:
`|V|` times the number of cyclic-order Hamiltonian cycles equals the circular Smirnov word count
multiplied by the product of the part-size factorials. -/
theorem card_mul_directedHamiltonianCycleOrder {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : ι → Type*) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    [Nonempty ι] [∀ i, Nonempty (V i)] :
    Fintype.card (Σ i, V i) *
        Fintype.card (DirectedHamiltonianCycleOrder (completeMultipartiteGraph V)) =
      tildeSmirnov (fun i ↦ Fintype.card (V i)) * ∏ i, (Fintype.card (V i))! := by
  rw [← card_subtype_directedHamiltonianPathAdj_eq (completeMultipartiteGraph V),
    card_directedHamiltonianPathAdj V]

/-- Exact natural-number division formula for the number of directed Hamiltonian cycle orders in
`completeMultipartiteGraph V`. -/
theorem card_directedHamiltonianCycleOrder_eq_div {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : ι → Type*) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    [Nonempty ι] [∀ i, Nonempty (V i)] :
    Fintype.card (DirectedHamiltonianCycleOrder (completeMultipartiteGraph V)) =
      (tildeSmirnov (fun i ↦ Fintype.card (V i)) *
        ∏ i, (Fintype.card (V i))!) / Fintype.card (Σ i, V i) := by
  have : Nonempty (Σ i, V i) :=
    Nonempty.elim ‹Nonempty ι› fun i ↦ Nonempty.elim (‹∀ i, Nonempty (V i)› i) fun v ↦ ⟨⟨i, v⟩⟩
  have hpos : 0 < Fintype.card (Σ i, V i) := Fintype.card_pos
  rw [← card_mul_directedHamiltonianCycleOrder V, mul_comm, Nat.mul_div_cancel _ hpos]

/-- Rational counting formula for directed Hamiltonian cycle orders in `completeMultipartiteGraph V`
in terms of `tildeSmirnov`. -/
theorem card_directedHamiltonianCycleOrder {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : ι → Type*) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    [Nonempty ι] [∀ i, Nonempty (V i)] :
    (Fintype.card (DirectedHamiltonianCycleOrder (completeMultipartiteGraph V)) : ℚ) =
      (tildeSmirnov (fun i ↦ Fintype.card (V i)) : ℚ) *
        ((∏ i, ((Fintype.card (V i))! : ℚ)) / (Fintype.card (Σ i, V i) : ℚ)) := by
  have : Nonempty (Σ i, V i) :=
    Nonempty.elim ‹Nonempty ι› fun i ↦ Nonempty.elim (‹∀ i, Nonempty (V i)› i) fun v ↦ ⟨⟨i, v⟩⟩
  have hne : (Fintype.card (Σ i, V i) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmul := congrArg (Nat.cast (R := ℚ)) (card_mul_directedHamiltonianCycleOrder V)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_prod] at hmul
  rw [← mul_div_assoc, eq_div_iff hne, mul_comm]
  exact hmul

/-- Closed-form rational count of directed Hamiltonian cycle orders in
`completeMultipartiteGraph V` via `tildeSmirnovFormula` when `2 ≤ Fintype.card ι`. -/
theorem card_directedHamiltonianCycleOrder_eq_tildeSmirnovFormula
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : ι → Type*) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    [∀ i, Nonempty (V i)] (hcard : 2 ≤ Fintype.card ι) :
    (Fintype.card (DirectedHamiltonianCycleOrder (completeMultipartiteGraph V)) : ℚ) =
      tildeSmirnovFormula (fun i ↦ Fintype.card (V i)) *
        ((∏ i, ((Fintype.card (V i))! : ℚ)) / (Fintype.card (Σ i, V i) : ℚ)) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hn : ∀ i, 1 ≤ Fintype.card (V i) := fun _ ↦ Fintype.card_pos
  rw [card_directedHamiltonianCycleOrder V,
    tildeSmirnov_eq_tildeSmirnovFormula hcard hn]

/-- Expanded alternating-sign multinomial formula for the number of directed Hamiltonian cycle
orders in `completeMultipartiteGraph V` when `2 ≤ Fintype.card ι`. -/
theorem card_directedHamiltonianCycleOrder_eq_expanded
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : ι → Type*) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    [∀ i, Nonempty (V i)] (hcard : 2 ≤ Fintype.card ι) :
    (Fintype.card (DirectedHamiltonianCycleOrder (completeMultipartiteGraph V)) : ℚ) =
      hamiltonianCycleExpandedFormula (fun i ↦ Fintype.card (V i)) := by
  rw [card_directedHamiltonianCycleOrder_eq_tildeSmirnovFormula V hcard, Fintype.card_sigma,
    Nat.cast_sum]
  exact tildeSmirnovFormula_mul_eq_expanded _

end CycleOrderEnumeration

section CycleEnumeration

/-- Rational count of directed Hamiltonian cycles in `completeMultipartiteGraph V` on at least `3`
vertices in terms of `tildeSmirnov`. -/
theorem card_directedHamiltonianCycle {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : ι → Type*) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    [∀ i, Nonempty (V i)] (h3 : 3 ≤ Fintype.card (Σ i, V i)) :
    (Fintype.card (DirectedHamiltonianCycle (completeMultipartiteGraph V)) : ℚ) =
      (tildeSmirnov (fun i ↦ Fintype.card (V i)) : ℚ) *
        ((∏ i, ((Fintype.card (V i))! : ℚ)) / (Fintype.card (Σ i, V i) : ℚ)) := by
  have : Nonempty ι :=
    (Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card (Σ i, V i))).map Sigma.fst
  rw [card_directedHamiltonianCycle_eq_order_of_three_le _ h3,
    card_directedHamiltonianCycleOrder V]

/-- Closed-form rational count of directed Hamiltonian cycles in `completeMultipartiteGraph V` via
`tildeSmirnovFormula` when `2 ≤ Fintype.card ι` and
`3 ≤ Fintype.card (Σ i, V i)`. -/
theorem card_directedHamiltonianCycle_eq_tildeSmirnovFormula
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : ι → Type*) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    [∀ i, Nonempty (V i)] (hcard : 2 ≤ Fintype.card ι) (h3 : 3 ≤ Fintype.card (Σ i, V i)) :
    (Fintype.card (DirectedHamiltonianCycle (completeMultipartiteGraph V)) : ℚ) =
      tildeSmirnovFormula (fun i ↦ Fintype.card (V i)) *
        ((∏ i, ((Fintype.card (V i))! : ℚ)) / (Fintype.card (Σ i, V i) : ℚ)) := by
  rw [card_directedHamiltonianCycle_eq_order_of_three_le _ h3,
    card_directedHamiltonianCycleOrder_eq_tildeSmirnovFormula V hcard]

/-- Expanded alternating-sign multinomial formula for the number of directed Hamiltonian cycles in
`completeMultipartiteGraph V` when `2 ≤ Fintype.card ι` and `3 ≤ Fintype.card (Σ i, V i)`. -/
theorem card_directedHamiltonianCycle_eq_expanded
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : ι → Type*) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    [∀ i, Nonempty (V i)] (hcard : 2 ≤ Fintype.card ι) (h3 : 3 ≤ Fintype.card (Σ i, V i)) :
    (Fintype.card (DirectedHamiltonianCycle (completeMultipartiteGraph V)) : ℚ) =
      hamiltonianCycleExpandedFormula (fun i ↦ Fintype.card (V i)) := by
  rw [card_directedHamiltonianCycle_eq_order_of_three_le _ h3,
    card_directedHamiltonianCycleOrder_eq_expanded V hcard]

/-- Closed-form rational count of directed Hamiltonian cycles in `completeMultipartiteGraph V` when
there are at least `2` parts and each part has size at least `2` (which automatically implies at
least `4` vertices). -/
theorem card_directedHamiltonianCycle_of_two_le
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : ι → Type*) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (hcard : 2 ≤ Fintype.card ι) (hV : ∀ i, 2 ≤ Fintype.card (V i)) :
    (Fintype.card (DirectedHamiltonianCycle (completeMultipartiteGraph V)) : ℚ) =
      tildeSmirnovFormula (fun i ↦ Fintype.card (V i)) *
        ((∏ i, ((Fintype.card (V i))! : ℚ)) / (Fintype.card (Σ i, V i) : ℚ)) := by
  have : ∀ i, Nonempty (V i) := fun i ↦ Fintype.card_pos_iff.mp (by have := hV i; omega)
  have h4 : 4 ≤ Fintype.card (Σ i, V i) := by
    rw [Fintype.card_sigma]
    calc
      4 = 2 * 2 := rfl
      _ ≤ Fintype.card ι * 2 := Nat.mul_le_mul_right 2 hcard
      _ = ∑ _i : ι, 2 := by simp
      _ ≤ ∑ i : ι, Fintype.card (V i) := Finset.sum_le_sum fun i _ ↦ hV i
  exact card_directedHamiltonianCycle_eq_tildeSmirnovFormula V hcard (by omega)

/-- On any complete multipartite graph with at least `3` vertices, the number of directed
Hamiltonian cycles is even. -/
theorem even_card_directedHamiltonianCycle
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : ι → Type*) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (h3 : 3 ≤ Fintype.card (Σ i, V i)) :
    Even (Fintype.card (DirectedHamiltonianCycle (completeMultipartiteGraph V))) := by
  rw [card_directedHamiltonianCycle_eq_order_of_three_le _ h3]
  exact even_card_directedHamiltonianCycleOrder _ h3

/-- Specialization of `card_directedHamiltonianCycle_eq_tildeSmirnovFormula` to `m` nonempty
partite sets indexed by `Fin m` with `2 ≤ m` and at least `3` total vertices. -/
theorem card_directedHamiltonianCycle_fin {m : ℕ} (hm : 2 ≤ m)
    (V : Fin m → Type*) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    [∀ i, Nonempty (V i)] (h3 : 3 ≤ Fintype.card (Σ i, V i)) :
    (Fintype.card (DirectedHamiltonianCycle (completeMultipartiteGraph V)) : ℚ) =
      tildeSmirnovFormula (fun i ↦ Fintype.card (V i)) *
        ((∏ i, ((Fintype.card (V i))! : ℚ)) / (Fintype.card (Σ i, V i) : ℚ)) := by
  have hcard : 2 ≤ Fintype.card (Fin m) := by simpa using hm
  exact card_directedHamiltonianCycle_eq_tildeSmirnovFormula V hcard h3

end CycleEnumeration

section Witnesses

private theorem card_directedHamiltonianCycle_fin_three
    (V : Fin 3 → Type*) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Nonempty (V i)]
    (a b c : ℕ) (hcard_V : (fun i : Fin 3 ↦ Fintype.card (V i)) = ![a, b, c])
    (h3 : 3 ≤ a + b + c) :
    Fintype.card (DirectedHamiltonianCycle (completeMultipartiteGraph V)) =
      (tildeSmirnov ![a, b, c] * (a ! * b ! * c !)) / (a + b + c) := by
  have hsigma : Fintype.card (Σ i, V i) = a + b + c := by
    rw [Fintype.card_sigma, show (fun i ↦ Fintype.card (V i)) = ![a, b, c] from hcard_V,
      Fin.sum_univ_three]
    simp [Nat.add_assoc]
  have hprod : (∏ i : Fin 3, (Fintype.card (V i))!) = a ! * b ! * c ! := by
    rw [congrArg (fun (f : Fin 3 → ℕ) i ↦ (f i)!) hcard_V, Fin.prod_univ_three]
    simp [Nat.mul_assoc]
  rw [card_directedHamiltonianCycle_eq_order_of_three_le _ (hsigma ▸ h3),
    card_directedHamiltonianCycleOrder_eq_div V, hsigma, hcard_V, hprod]

/-- Concrete enumeration on the tripartite graph `K_{1, 2, 1}` with part sizes `(1, 2, 1)`:
there are `2` directed Hamiltonian cycles. -/
theorem card_directedHamiltonianCycle_witness_121 :
    let V : Fin 3 → Type := ![Fin 1, Fin 2, Fin 1]
    let _ := (Fin.cases (inferInstance : Fintype (Fin 1))
      (Fin.cases (inferInstance : Fintype (Fin 2))
        (Fin.cases (inferInstance : Fintype (Fin 1)) fun i ↦ i.elim0)) :
      ∀ i, Fintype (V i))
    let _ := (Fin.cases (inferInstance : DecidableEq (Fin 1))
      (Fin.cases (inferInstance : DecidableEq (Fin 2))
        (Fin.cases (inferInstance : DecidableEq (Fin 1)) fun i ↦ i.elim0)) :
      ∀ i, DecidableEq (V i))
    Fintype.card (DirectedHamiltonianCycle (completeMultipartiteGraph V)) = 2 := by
  intro V instF instD
  have hne : ∀ i : Fin 3, Nonempty (V i) :=
    Fin.cases ⟨(0 : Fin 1)⟩ (Fin.cases ⟨(0 : Fin 2)⟩ (Fin.cases ⟨(0 : Fin 1)⟩ fun i ↦ i.elim0))
  have hcard_V : (fun i : Fin 3 ↦ Fintype.card (V i)) = ![1, 2, 1] := by
    ext i
    refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun j ↦ j.elim0)) i
  exact (@card_directedHamiltonianCycle_fin_three V instF instD hne 1 2 1 hcard_V (by decide)).trans
    (by rw [tildeSmirnov_witness_121]; decide)

/-- Concrete enumeration on the tripartite graph `K_{3, 2, 2}` with part sizes `(3, 2, 2)`:
there are `96` directed Hamiltonian cycles, witnessing `(28 * 24) / 7 = 96`. -/
theorem card_directedHamiltonianCycle_witness_322 :
    let V : Fin 3 → Type := ![Fin 3, Fin 2, Fin 2]
    let _ := (Fin.cases (inferInstance : Fintype (Fin 3))
      (Fin.cases (inferInstance : Fintype (Fin 2))
        (Fin.cases (inferInstance : Fintype (Fin 2)) fun i ↦ i.elim0)) :
      ∀ i, Fintype (V i))
    let _ := (Fin.cases (inferInstance : DecidableEq (Fin 3))
      (Fin.cases (inferInstance : DecidableEq (Fin 2))
        (Fin.cases (inferInstance : DecidableEq (Fin 2)) fun i ↦ i.elim0)) :
      ∀ i, DecidableEq (V i))
    Fintype.card (DirectedHamiltonianCycle (completeMultipartiteGraph V)) = 96 := by
  intro V instF instD
  have hne : ∀ i : Fin 3, Nonempty (V i) :=
    Fin.cases ⟨(0 : Fin 3)⟩ (Fin.cases ⟨(0 : Fin 2)⟩ (Fin.cases ⟨(0 : Fin 2)⟩ fun i ↦ i.elim0))
  have hcard_V : (fun i : Fin 3 ↦ Fintype.card (V i)) = ![3, 2, 2] := by
    ext i
    refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun j ↦ j.elim0)) i
  exact (@card_directedHamiltonianCycle_fin_three V instF instD hne 3 2 2 hcard_V (by decide)).trans
    (by rw [tildeSmirnov_witness_322]; decide)

end Witnesses

end completeMultipartiteGraph

/-- Directed Hamiltonian cycle count for any finite graph on at least `3` vertices satisfying
`SimpleGraph.IsCompleteMultipartite`, expressed in terms of its canonical partite quotient. -/
theorem IsCompleteMultipartite.card_directedHamiltonianCycle
    {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (hG : G.IsCompleteMultipartite)
    [Fintype (Quotient hG.setoid)] [DecidableEq (Quotient hG.setoid)]
    [∀ c : Quotient hG.setoid, Fintype {x // hG.setoid.r c.out x}]
    (h3 : 3 ≤ Fintype.card α) :
    (Fintype.card (DirectedHamiltonianCycle G) : ℚ) =
      (tildeSmirnov (fun c : Quotient hG.setoid ↦
        Fintype.card {x // hG.setoid.r c.out x}) : ℚ) *
        ((∏ c : Quotient hG.setoid, ((Fintype.card {x // hG.setoid.r c.out x})! : ℚ)) /
          (Fintype.card α : ℚ)) := by
  let V : Quotient hG.setoid → Type _ := fun c ↦ {x // hG.setoid.r c.out x}
  have : ∀ c : Quotient hG.setoid, Nonempty (V c) := fun c ↦ ⟨⟨c.out, hG.setoid.refl _⟩⟩
  have hcard_eq : Fintype.card α = Fintype.card (Σ c, V c) :=
    Fintype.card_congr hG.iso.toEquiv
  rw [card_directedHamiltonianCycle_iso hG.iso, hcard_eq]
  exact completeMultipartiteGraph.card_directedHamiltonianCycle V (hcard_eq ▸ h3)

end Papers.arxiv_2610_06644
