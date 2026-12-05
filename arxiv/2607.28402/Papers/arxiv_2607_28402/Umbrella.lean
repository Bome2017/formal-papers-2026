module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhong Nie, Wei Zi, "Nearly optimal
   quantum circuits for Boolean oracles", arXiv:2607.28402, https://arxiv.org/abs/2607.28402.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28402.Defs
public import Papers.arxiv_2607_28402.Primitives
public import Papers.arxiv_2607_28402.LowerBoundCore
public import Papers.arxiv_2607_28402.LowerBounds
public import Papers.arxiv_2607_28402.LowerBoundsOracles
public import Papers.arxiv_2607_28402.Staircase
public import Papers.arxiv_2607_28402.MultiToffoli
public import Papers.arxiv_2607_28402.Monomials
public import Papers.arxiv_2607_28402.GeneralOracle
public import Papers.arxiv_2607_28402.AllBoolFuncs
public import Papers.arxiv_2607_28402.Lupanov
public import Papers.arxiv_2607_28402.LargeSpaceTradeoff
public import Papers.arxiv_2607_28402.GeneralTradeoff
public import Papers.arxiv_2607_28402.LinearHash
public import Papers.arxiv_2607_28402.PartialOracle
public import Papers.arxiv_2607_28402.Separators
public import Papers.arxiv_2607_28402.KonigColoring
public import Papers.arxiv_2607_28402.LowWeightHash
public import Papers.arxiv_2607_28402.SparseMembership
public import Papers.arxiv_2607_28402.SparseToffoli
public import Papers.arxiv_2607_28402.SparseOracle
public import Papers.arxiv_2607_28402.SparseOracleImproved
import Mathlib.Tactic.FinCases

/-!
# Nearly Optimal Quantum Circuits for Boolean Oracles (`arXiv:2607.28402`)

Lean 4 formalization of Junhong Nie and Wei Zi, *"Nearly optimal quantum circuits for Boolean
oracles"* (`arXiv:2607.28402`, 2026), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) using `Cslib.Quantum`, `Cslib.BitString.LinearHash`,
`Cslib.Probability`, `TauCeti.LinearCode`, and `Mathlib`.

## Module overview

* `Defs` — Definitions 1–4 (`ImplementsBooleanOracle`, `IsPartialBooleanFun`,
  `ImplementsPartialBooleanOracle`, `IsSparseBooleanFun`, `ImplementsSparseBooleanOracle`,
  `ImplementsWithAncilla`), `nctGateSet`, `circuitDepth`, `optSize`, `optDepth`, and reversible
  circuit combinators.
* `Primitives` — `fact_fan` (`fact:fan`) and `fact_toffoli_fanin` (`fact:Toffoli_fanin`).
* `LowerBoundCore`, `LowerBounds`, `LowerBoundsOracles` — `lem_lower_bound_size`,
  `lem_lower_bound_depth_1`, `lem_lower_bound_depth_2`, `thm_lower_bound_general`,
  `thm_lower_bound_partial`, and `thm_lower_bound_sparse`.
* `Staircase`, `MultiToffoli` — `thm_toffoli` (`thm:Toffoli`, linear-size logarithmic-depth
  `n`-controlled Toffoli with `1` clean ancilla).
* `Monomials`, `GeneralOracle`, `AllBoolFuncs`, `Lupanov`, `LargeSpaceTradeoff`,
  `GeneralTradeoff` — `lem_general_monomial`, `lem_general_from_monomial`,
  `thm_general_naive_rich`, `thm_general_naive_limited`, `thm_general_optimal_size`,
  `lem_general_tradeoff_large_space`, `thm_general_tradeoff`, and `cor_reversible_tradeoff`.
* `LinearHash`, `PartialOracle` — `lem_hash_distinct`, `lem_hash_tradeoff`,
  `lem_partial_rich_anc`, and `thm_partial_tradeoff`.
* `Separators`, `KonigColoring`, `LowWeightHash`, `SparseMembership`, `SparseToffoli`,
  `SparseOracle`, `SparseOracleImproved` — `lem_hash_separator`, `lem_hash_separator_improved`,
  `lem_hash_tradeoff_low_weight`, `lem_sparse_membership_rich_anc`,
  `lem_sparse_membership_rich_anc_improved`, `lem_sparse_Toffoli_oracle`, `thm_sparse_tradeoff`,
  and `thm_sparse_tradeoff_improved`.

This root module re-exports all 22 submodules and records concrete non-vacuity witnesses on
non-degenerate intended-domain instances.
-/

public section

namespace Papers.arxiv_2607_28402

open Cslib.Quantum

/-! ### Concrete intended-domain non-vacuity witnesses -/

/-- The NCT gate set is a concrete nonempty finite gate set of maximum width `k = 3 ≥ 2`,
jointly satisfying the standing gate-set hypotheses of all Section 3 lower bounds. -/
theorem witness_nctGateSet_valid :
    nctGateSet.Nonempty ∧ ∀ g ∈ nctGateSet, 1 ≤ g.1 ∧ g.1 ≤ 3 :=
  ⟨⟨_, not_mem_nctGateSet⟩, fun _ hg => arity_mem_nctGateSet hg⟩

/-- Concrete non-degenerate witness of `ImplementsBooleanOracle`: the 2-bit XOR function
`f(x₀, x₁) = x₀ ⊕ x₁` on `{0, 1}² → {0, 1}¹` is implemented over `nctGateSet` with `0` ancillas
by a 2-CNOT circuit of length `2` and depth `≤ 2`. -/
theorem witness_boolean_oracle_xor :
    ∃ C : Circuit (2 + 1 + 0),
      Circuit.IsOver nctGateSet C ∧
      ImplementsBooleanOracle (fun (x : Fin 2 → Bool) (_ : Fin 1) => xor (x 0) (x 1)) C ∧
      C.length = 2 ∧ circuitDepth C ≤ 2 := by
  let g1 : PlacedGate 3 := cnotGate ⟨0, by omega⟩ ⟨2, by omega⟩ (by decide)
  let g2 : PlacedGate 3 := cnotGate ⟨1, by omega⟩ ⟨2, by omega⟩ (by decide)
  let C : Circuit (2 + 1 + 0) := [g1, g2]
  have hOver : Circuit.IsOver nctGateSet C :=
    isOver_append (isOver_cnotGate _ _ _) (isOver_cnotGate _ _ _)
  have hComp : ComputesClassical C (fun z =>
      Function.update z ⟨2, by omega⟩ (xor (xor (z ⟨2, by omega⟩) (z ⟨0, by omega⟩))
        (z ⟨1, by omega⟩))) := by
    rw [computesClassical_iff]
    intro z
    have hApp := computesClassical_iff.mp (computesClassical_append
      (computesClassical_cnotGate (N := 3) ⟨0, by omega⟩ ⟨2, by omega⟩ (by decide))
      (computesClassical_cnotGate (N := 3) ⟨1, by omega⟩ ⟨2, by omega⟩ (by decide))) z
    change Circuit.eval ([g1] ++ [g2]) (ket z) = _
    rw [hApp]
    congr 1
    funext i
    fin_cases i <;> simp [Function.update]
  have hImpl : ImplementsBooleanOracle
      (fun (x : Fin 2 → Bool) (_ : Fin 1) => xor (x 0) (x 1)) C := by
    rw [implementsBooleanOracle_iff]
    intro x t
    rw [computesClassical_iff.mp hComp]
    congr 1
    funext i
    fin_cases i
    · simp [padZero_apply, Function.update, Fin.append, Fin.addCases]
    · simp [padZero_apply, Function.update, Fin.append, Fin.addCases]
    · simp [padZero_apply, Function.update, Fin.append, Fin.addCases]
  have hDep : circuitDepth C ≤ 2 := by
    have h1 : circuitDepth [g1] ≤ 1 := by
      rw [circuitDepth_singleton _ (by simp [g1, arity_cnotGate])]
    have h2 : circuitDepth [g2] ≤ 1 := by
      rw [circuitDepth_singleton _ (by simp [g2, arity_cnotGate])]
    have h3 : circuitDepth ([g1] ++ [g2]) ≤ circuitDepth [g1] + circuitDepth [g2] :=
      circuitDepth_append_le [g1] [g2]
    exact h3.trans (Nat.add_le_add h1 h2)
  exact ⟨C, hOver, hImpl, rfl, hDep⟩

/-- Concrete non-degenerate witness of `IsPartialBooleanFun` and `ImplementsPartialBooleanOracle`
on a 2-element effective support `X = {(0,1), (1,0)} ⊆ {0, 1}²` with non-constant output values
`g(0,1) = some true` and `g(1,0) = some false`. -/
theorem witness_partial_boolean_oracle :
    ∃ (X : Finset (Fin 2 → Bool)) (g : (Fin 2 → Bool) → Fin 1 → Option Bool)
      (C : Circuit (2 + 1 + 0)),
      X.card = 2 ∧
      IsPartialBooleanFun X g ∧
      Circuit.IsOver nctGateSet C ∧
      ImplementsPartialBooleanOracle X g C := by
  let x01 : Fin 2 → Bool := fun i => if i.val = 1 then true else false
  let x10 : Fin 2 → Bool := fun i => if i.val = 0 then true else false
  have hne : x01 ≠ x10 := by
    intro h
    have := congrFun h 0
    simp [x01, x10] at this
  let X : Finset (Fin 2 → Bool) := {x01, x10}
  let g : (Fin 2 → Bool) → Fin 1 → Option Bool :=
    fun x _ => if x = x01 then some true else if x = x10 then some false else none
  let C : Circuit (2 + 1 + 0) := [cnotGate ⟨1, by omega⟩ ⟨2, by omega⟩ (by decide)]
  refine ⟨X, g, C, ?_, ?_, isOver_cnotGate _ _ _, ?_⟩
  · exact Finset.card_pair hne
  · rw [isPartialBooleanFun_iff]
    constructor
    · intro x hx j
      simp only [X, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · simp [g]
      · simp [g, hne.symm]
    · intro x hx j
      simp only [X, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp [g, hx.1, hx.2]
  · rw [implementsPartialBooleanOracle_iff]
    intro x hx t
    rw [computesClassical_iff.mp
      (computesClassical_cnotGate (N := 3) ⟨1, by omega⟩ ⟨2, by omega⟩ (by decide))]
    congr 1
    funext i
    simp only [X, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · fin_cases i
      · simp [padZero_apply, Function.update, Fin.append, Fin.addCases]
      · simp [padZero_apply, Function.update, Fin.append, Fin.addCases]
      · simp [padZero_apply, Function.update, Fin.append, Fin.addCases, g, x01]
    · fin_cases i
      · simp [padZero_apply, Function.update, Fin.append, Fin.addCases]
      · simp [padZero_apply, Function.update, Fin.append, Fin.addCases]
      · simp only [g, hne.symm, ↓reduceIte]
        simp [padZero_apply, Function.update, Fin.append, Fin.addCases, x10]

/-- Concrete non-degenerate witness of `IsSparseBooleanFun` and `ImplementsSparseBooleanOracle`
on a 2-element true-input set `X = {(0,1), (1,0)} ⊆ {0, 1}²` for 2-bit XOR. -/
theorem witness_sparse_boolean_oracle :
    ∃ (X : Finset (Fin 2 → Bool)) (f : (Fin 2 → Bool) → Bool) (C : Circuit (2 + 1 + 0)),
      X.card = 2 ∧
      IsSparseBooleanFun X f ∧
      Circuit.IsOver nctGateSet C ∧
      ImplementsSparseBooleanOracle f C := by
  let f : (Fin 2 → Bool) → Bool := fun x => xor (x 0) (x 1)
  let X : Finset (Fin 2 → Bool) := Finset.univ.filter fun x => f x = true
  obtain ⟨C, hOver, hImpl, _, _⟩ := witness_boolean_oracle_xor
  refine ⟨X, f, C, ?_, (isSparseBooleanFun_iff X f).mpr rfl, hOver,
    (implementsSparseBooleanOracle_iff f C).mpr hImpl⟩
  let x01 : Fin 2 → Bool := fun i => decide (i = 1)
  let x10 : Fin 2 → Bool := fun i => decide (i = 0)
  have hpair : X = {x01, x10} := by
    ext x
    simp only [X, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, f]
    constructor
    · intro hx
      cases h0 : x 0 <;> cases h1 : x 1
      · simp [h0, h1] at hx
      · left; funext i; fin_cases i <;> simp [h0, h1, x01]
      · right; funext i; fin_cases i <;> simp [h0, h1, x10]
      · simp [h0, h1] at hx
    · rintro (rfl | rfl) <;> decide
  rw [hpair]
  refine Finset.card_pair ?_
  intro h
  have := congrFun h 0
  simp [x01, x10] at this

end Papers.arxiv_2607_28402
