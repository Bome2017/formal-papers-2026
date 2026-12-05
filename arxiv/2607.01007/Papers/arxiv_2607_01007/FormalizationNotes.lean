module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Bille, Inge Li Gørtz, Máximo
   Pérez-López, Simon R. Tarnow, "Tighter Bounds for Wheeler Determinization", arXiv:2607.01007,
   https://arxiv.org/abs/2607.01007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_01007.Wheeler
import Mathlib.Tactic.FinCases

/-!
# Compiling Witnesses for Formalization Notes

This module provides compiling witnesses under standard Lean axioms for the clarified conventions
and index-formula notes documented in `Papers/arxiv_2607_01007/README.md`
(`## Formalization Notes`):

* `Papers.arxiv_2607_01007.weak_W1_counterexample`: shows that the non-strict inequality
  `v ≤ v'` in Axiom W1 (`main.tex:142`) fails input-consistency, fails `n_D ≤ 2 n_A - 1 - σ`
  (`main.tex:149`), and fails rank-space `(v, u)` sorting (`main.tex:159`), motivating the
  standard strict W1 (`v < v'`) from Gagie et al. (2017) and Alanko et al. (2020/2021).
* `Papers.arxiv_2607_01007.edge_discovery_formula_counterexamples`: witnesses the two
  index-formula discrepancies in Section 3.2 (`main.tex:189–190`).
-/

public section

namespace Papers.arxiv_2607_01007

/-- Non-strict W1 condition as written verbatim in `main.tex:142` (`a < a' → v ≤ v'`). -/
def WeakW1 {V α : Type*} [LinearOrder V] [LinearOrder α] (A : Automaton V α) : Prop :=
  ∀ u v a u' v' a', (u, v, a) ∈ A.edges → (u', v', a') ∈ A.edges → a < a' → v ≤ v'

/-- Counterexample showing that replacing strict W1 (`v < v'`) by weak W1 (`v ≤ v'`,
`main.tex:142`) breaks input-consistency, the `2 * n_A - 1 - σ` determinization vertex bound
(`main.tex:149`), and rank-space sorting by `(v, u)` (`main.tex:159`): on `V = Fin 2`,
`α = Fin 2`, edges `(0, 1, 0)` and `(0, 1, 1)` satisfy weak W1, W2, and source ordering, yet
`n_D = 2 > 1 = 2 * n_A - 1 - σ` and both labels share head `1`. -/
theorem weak_W1_counterexample :
    ∃ (A : Automaton (Fin 2) (Fin 2)),
      WeakW1 A ∧
      (∀ u v u' v' a, (u, v, a) ∈ A.edges → (u', v', a) ∈ A.edges → u < u' → v ≤ v') ∧
      (∀ v v', ¬ A.HasInEdge v → A.HasInEdge v' → v < v') ∧
      ¬ A.HasInEdge A.start ∧
      (∀ a : Fin 2, ∃ u v, (u, v, a) ∈ A.edges) ∧
      ¬ A.IsWheeler ∧
      2 * A.numVertices - 1 - Fintype.card (Fin 2) < detNumVertices A := by
  classical
  let A : Automaton (Fin 2) (Fin 2) :=
    { edges := {(0, 1, 0), (0, 1, 1)}
      start := 0
      accept := {1} }
  refine ⟨A, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v a u' v' a' h1 h2 _
    simp only [A, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> rcases h2 with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;>
      exact le_rfl
  · intro u v u' v' a h1 h2 hlt
    simp only [A, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> rcases h2 with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;>
      exact absurd hlt (lt_irrefl _)
  · intro v v' hno hhas
    rw [Automaton.hasInEdge_iff] at hno hhas
    obtain ⟨u, a, he⟩ := hhas
    simp only [A, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he
    have hv' : v' = 1 := by rcases he with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> rfl
    have hv : v = 0 := by
      fin_cases v
      · rfl
      · exfalso; exact hno ⟨0, 0, by simp [A]⟩
    subst hv; subst hv'; decide
  · rw [Automaton.hasInEdge_iff]
    rintro ⟨u, a, he⟩
    simp only [A, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he
    rcases he with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> exact absurd h (by decide)
  · intro a
    fin_cases a
    · exact ⟨0, 1, by simp [A]⟩
    · exact ⟨0, 1, by simp [A]⟩
  · intro hW
    have hlt := hW.w1 0 1 0 0 1 1 (by simp [A]) (by simp [A]) (by decide)
    exact lt_irrefl _ hlt
  · have h0 : Interval.singleton (0 : Fin 2) ∈ A.reachableIntervals :=
      (A.mem_reachableIntervals_iff _).2
        ⟨[], by rw [Automaton.reachSet_nil]; exact Interval.toSet_singleton 0⟩
    have h1 : Interval.singleton (1 : Fin 2) ∈ A.reachableIntervals := by
      rw [Automaton.mem_reachableIntervals_iff]
      refine ⟨[0], ?_⟩
      ext v
      have hsnoc : A.reachSet [0] = A.stepSet {A.start} 0 := by
        have h1 : ([0] : List (Fin 2)) = [] ++ [0] := rfl
        rw [h1, A.reachSet_snoc, Automaton.reachSet_nil]
      rw [hsnoc, Interval.mem_toSet, Interval.mem_singleton, Automaton.mem_stepSet_iff]
      simp only [Set.mem_singleton_iff, exists_eq_left, A, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro rfl; simp
      · rintro (⟨_, rfl, _⟩ | ⟨_, rfl, h⟩)
        · rfl
        · exact absurd h (by decide)
    have hne : Interval.singleton (0 : Fin 2) ≠ Interval.singleton (1 : Fin 2) := by
      intro heq
      have := congrArg Interval.lo heq
      exact absurd this (by decide)
    have hsub : ({Interval.singleton 0, Interval.singleton 1} : Set (Interval 2)) ⊆
        A.reachableIntervals := by
      intro I hI
      rcases hI with rfl | rfl
      · exact h0
      · exact h1
    have hge : 2 ≤ detNumVertices A := by
      rw [detNumVertices_eq]
      have hcard := Set.ncard_le_ncard hsub (Set.toFinite A.reachableIntervals)
      rw [Set.ncard_pair hne] at hcard
      exact hcard
    have hnum : A.numVertices = 2 := by rw [Automaton.numVertices_eq, Fintype.card_fin]
    have hsig : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
    omega

/-- 1-indexed `rank_b(pos, B)` on a bitvector `B : List Bool`: count of `b` in the first `pos`
entries of `B`. -/
def bitRank (b : Bool) (pos : ℕ) (B : List Bool) : ℕ :=
  (B.take pos).count b

/-- 1-indexed `select_b(k, B)` on a bitvector `B : List Bool`: 1-based position of the `k`-th
occurrence of `b` (`0` when `k = 0`). -/
def bitSelect (b : Bool) (k : ℕ) (B : List Bool) : ℕ :=
  if k = 0 then 0
  else (List.range B.length).find? (fun p ↦ B[p]? = some b ∧ bitRank b (p + 1) B = k)
    |>.map (· + 1) |>.getD 0

/-- Concrete witnesses for the two index-formula discrepancies in Section 3.2 (`main.tex:189–190`):
1. On `O = 0 1 1 0 1` (`deg_out(v₁) = 1`, `deg_out(v₂) = 0`, `deg_out(v₃) = 1`), querying
   interval `[v₂, v₂]` via `i_e = rank₀(select₁(1, O) + 1, O)` yields `i_e = 1 = j_e` (falsely
   including `v₁`'s outgoing edge) instead of `rank₀(select₁(1, O), O) + 1 = 2 > 1 = j_e` (empty).
2. On the 1-edge graph `v₁ --a--> v₂` (`O = 0 1 1`), `rank₁(select₀(1, O), O) + 1 = 1` returns
   the *tail* `v₁`, not the *head* `v₂`. -/
theorem edge_discovery_formula_counterexamples :
    let O₁ : List Bool := [false, true, true, false, true]
    bitRank false (bitSelect true 1 O₁ + 1) O₁ = 1 ∧
    bitRank false (bitSelect true 2 O₁) O₁ = 1 ∧
    bitRank false (bitSelect true 1 O₁) O₁ + 1 = 2 ∧
    let O₂ : List Bool := [false, true, true]
    bitRank true (bitSelect false 1 O₂) O₂ + 1 = 1 := by
  decide

end Papers.arxiv_2607_01007
