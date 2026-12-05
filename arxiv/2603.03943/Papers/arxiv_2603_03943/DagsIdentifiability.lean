module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramachandran Anantharaman, Renato Vizuete,
   Julien M. Hendrickx and Alexandre Mauroy, "Identification of Nonlinear Acyclic Networks in
   Continuous Time from Nonzero Initial Conditions and Full Excitations", arXiv:2603.03943,
   https://arxiv.org/abs/2603.03943. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_03943.NetworkDynamics

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Identifiability of Directed Acyclic Nonlinear Networks

Formalization of Section `\label{sec:DAG}` and the Appendix vertex-removal proof from
`main.tex` (`arXiv:2603.03943`), plus the 4-node diamond DAG
counterexample and numerical example:

1. **4-node diamond DAG counterexample (`\eqref{eq:measurement_4}`)**: `diamondDigraph`,
   `diamondDigraph_linear_shift_eq`, and `not_isNetworkIdentifiable_diamondDigraph_isZeroAnalytic`.
2. **Vertex removal**: constant-input identifiability predicates,
   `measuredConstInput_eq_removeVertex`, `measuredZeroICConstInput_eq_removeVertex`,
   `measuredMultiICZeroInput_eq_removeVertex`, and `removal_node_constInput`,
   `removal_node_zeroICConstInput`, `removal_node_multiICZeroInput`.
3. **General DAG identifiability**: `isPureNonlinearAnalytic_sq`,
   `zeroICConstInput_propagate_inNeighbor`, `multiICZeroInput_propagate_inNeighbor`, sink
   sufficiency, and characterizations `isNetworkIdentifiable_isAcyclic_iff` (and variants).
4. **Concrete example (`\eqref{eq:DAG_numex}`)**: `ex2Edges`, `isValidEdgeFamily_ex2Edges`,
   positive identifiability from `{3}`, and non-identifiability from `{0, 1, 2}`.

## Main declarations

- `Papers.arxiv_2603_03943.diamondDigraph`, `Papers.arxiv_2603_03943.isAcyclic_diamondDigraph`,
  `Papers.arxiv_2603_03943.connected_diamondDigraph`,
  `Papers.arxiv_2603_03943.isSink_diamondDigraph_iff`,
  `Papers.arxiv_2603_03943.diamondEdges`,
  `Papers.arxiv_2603_03943.diamondDigraph_linear_shift_eq`,
  `Papers.arxiv_2603_03943.not_isNetworkIdentifiable_diamondDigraph_isZeroAnalytic`
- `Papers.arxiv_2603_03943.MeasuredConstInputEq`,
  `Papers.arxiv_2603_03943.IsEdgeIdentifiableConstInput`,
  `Papers.arxiv_2603_03943.IsNetworkIdentifiableConstInput`,
  `Papers.arxiv_2603_03943.IsEdgeIntegralIdentifiableConstInput`,
  `Papers.arxiv_2603_03943.IsEdgeIntegralIdentifiableZeroICConstInput`,
  `Papers.arxiv_2603_03943.IsEdgeIntegralIdentifiableMultiICZeroInput`,
  `Papers.arxiv_2603_03943.IsValidEdgeFamily.removeVertex`,
  `Papers.arxiv_2603_03943.measuredConstInput_eq_removeVertex`,
  `Papers.arxiv_2603_03943.measuredZeroICConstInput_eq_removeVertex`,
  `Papers.arxiv_2603_03943.measuredMultiICZeroInput_eq_removeVertex`,
  `Papers.arxiv_2603_03943.removal_node_constInput`,
  `Papers.arxiv_2603_03943.removal_node_zeroICConstInput`,
  `Papers.arxiv_2603_03943.removal_node_multiICZeroInput`
- `Papers.arxiv_2603_03943.isPureNonlinearAnalytic_sq`,
  `Papers.arxiv_2603_03943.zeroICConstInput_propagate_inNeighbor`,
  `Papers.arxiv_2603_03943.multiICZeroInput_propagate_inNeighbor`,
  `Papers.arxiv_2603_03943.isNetworkIdentifiableZeroICConstInput_of_isAcyclic`,
  `Papers.arxiv_2603_03943.isNetworkIdentifiableMultiICZeroInput_of_isAcyclic`,
  `Papers.arxiv_2603_03943.isNetworkIdentifiable_of_isAcyclic`,
  `Papers.arxiv_2603_03943.isNetworkIdentifiableZeroICConstInput_isAcyclic_iff`,
  `Papers.arxiv_2603_03943.isNetworkIdentifiableMultiICZeroInput_isAcyclic_iff`,
  `Papers.arxiv_2603_03943.isNetworkIdentifiable_isAcyclic_iff`
- `Papers.arxiv_2603_03943.ex2Edges`, `Papers.arxiv_2603_03943.isValidEdgeFamily_ex2Edges`,
  `Papers.arxiv_2603_03943.isNetworkIdentifiable_diamondDigraph_three`,
  `Papers.arxiv_2603_03943.not_isNetworkIdentifiable_diamondDigraph_zero_one_two`

## Source correspondence

- `main.tex`:
  - `\eqref{eq:measurement_4}` (ll. 418–430): `diamondDigraph`, `diamondDigraph_linear_shift_eq`,
    `not_isNetworkIdentifiable_diamondDigraph_isZeroAnalytic`.
  - `\label{lemma:removal_node}` (ll. 444–450, 918–945): `IsValidEdgeFamily.removeVertex`,
    `measured*_eq_removeVertex`, `removal_node_*`.
  - `\label{prop:DAGs}` (ll. 456–517): `*_propagate_inNeighbor`,
    `isNetworkIdentifiable_of_isAcyclic`, `isNetworkIdentifiable_isAcyclic_iff` (and variants).
  - `\eqref{eq:DAG_numex}` (ll. 840–849): `ex2Edges`, `isValidEdgeFamily_ex2Edges`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_03943

open MeasureTheory Set Filter Topology
open scoped Interval

section DiamondDagCounterexample

/-- The 4-node diamond DAG on `Fin 4` with arcs `0 → 1`, `0 → 2`, `1 → 3`, `2 → 3`. -/
def diamondDigraph : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3)

/-- Definitional unfolding of `diamondDigraph`. -/
lemma diamondDigraph_def : diamondDigraph =
    ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3)⟩ := rfl

/-- Adjacency characterization for `diamondDigraph`. -/
@[simp, grind =]
theorem diamondDigraph_adj (u v : Fin 4) : diamondDigraph.Adj u v ↔
    (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3) := .rfl

private theorem diamondDigraph_lt_of_transGen {u v : Fin 4}
    (h : Relation.TransGen diamondDigraph.Adj u v) : (u : ℕ) < (v : ℕ) := by
  have hadj : ∀ {a b : Fin 4}, diamondDigraph.Adj a b → (a : ℕ) < (b : ℕ) := by
    rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
  induction h with
  | single h1 => exact hadj h1
  | tail _ h2 ih => exact lt_trans ih (hadj h2)

/-- `diamondDigraph` is directed-acyclic. -/
theorem isAcyclic_diamondDigraph : diamondDigraph.IsAcyclic :=
  fun v hv ↦ Nat.lt_irrefl (v : ℕ) (diamondDigraph_lt_of_transGen hv)

/-- The inclusive underlying simple graph of `diamondDigraph` is connected. -/
theorem connected_diamondDigraph : diamondDigraph.toSimpleGraphInclusive.Connected := by
  have hmk : ∀ a b : Fin 4, a ≠ b → diamondDigraph.Adj a b →
      diamondDigraph.toSimpleGraphInclusive.Adj a b := fun a b hne hab ↦ by
    rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]; exact ⟨hne, .inl hab⟩
  have h01 := hmk 0 1 (by decide) (by simp)
  have h02 := hmk 0 2 (by decide) (by simp)
  have h13 := hmk 1 3 (by decide) (by simp)
  have hreach0 : ∀ v : Fin 4, diamondDigraph.toSimpleGraphInclusive.Reachable 0 v := by
    intro v; fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    · exact h01.reachable
    · exact h02.reachable
    · exact h01.reachable.trans h13.reachable
  exact ⟨fun u v ↦ (hreach0 u).symm.trans (hreach0 v)⟩

/-- Vertex `3` is the unique sink of `diamondDigraph`. -/
theorem isSink_diamondDigraph_iff {s : Fin 4} : diamondDigraph.IsSink s ↔ s = 3 := by
  rw [Digraph.isSink_iff]; simp_rw [diamondDigraph_adj]; fin_cases s <;> decide

/-- Vertex `0` has no in-neighbors in `diamondDigraph`. -/
theorem inNeighborFinset_diamondDigraph_zero : inNeighborFinset diamondDigraph 0 = ∅ := by
  ext u; simp only [mem_inNeighborFinset_iff, diamondDigraph_adj, Finset.notMem_empty, iff_false]
  fin_cases u <;> decide

/-- Vertex `1` has unique in-neighbor `0` in `diamondDigraph`. -/
theorem inNeighborFinset_diamondDigraph_one : inNeighborFinset diamondDigraph 1 = {0} := by
  ext u; simp only [mem_inNeighborFinset_iff, diamondDigraph_adj, Finset.mem_singleton]
  fin_cases u <;> decide

/-- Vertex `2` has unique in-neighbor `0` in `diamondDigraph`. -/
theorem inNeighborFinset_diamondDigraph_two : inNeighborFinset diamondDigraph 2 = {0} := by
  ext u; simp only [mem_inNeighborFinset_iff, diamondDigraph_adj, Finset.mem_singleton]
  fin_cases u <;> decide

/-- Vertex `3` has in-neighbors `{1, 2}` in `diamondDigraph`. -/
theorem inNeighborFinset_diamondDigraph_three : inNeighborFinset diamondDigraph 3 = {1, 2} := by
  ext u
  simp only [mem_inNeighborFinset_iff, diamondDigraph_adj, Finset.mem_insert, Finset.mem_singleton]
  fin_cases u <;> decide

/-- Edge-function family builder on `diamondDigraph` assigning `f₁₀`, `f₂₀`, `f₃₁`, `f₃₂` to
`(0, 1)`, `(0, 2)`, `(1, 3)`, and `(2, 3)` respectively. -/
def diamondEdges (f₁₀ f₂₀ f₃₁ f₃₂ : ℝ → ℝ) (i j : Fin 4) (x : ℝ) : ℝ :=
  if i = 1 ∧ j = 0 then f₁₀ x else if i = 2 ∧ j = 0 then f₂₀ x
  else if i = 3 ∧ j = 1 then f₃₁ x else if i = 3 ∧ j = 2 then f₃₂ x else 0

/-- Definitional unfolding of `diamondEdges`. -/
lemma diamondEdges_def (f₁₀ f₂₀ f₃₁ f₃₂ : ℝ → ℝ) (i j : Fin 4) (x : ℝ) :
    diamondEdges f₁₀ f₂₀ f₃₁ f₃₂ i j x =
      (if i = 1 ∧ j = 0 then f₁₀ x else if i = 2 ∧ j = 0 then f₂₀ x
       else if i = 3 ∧ j = 1 then f₃₁ x else if i = 3 ∧ j = 2 then f₃₂ x else 0) := rfl

@[simp] theorem diamondEdges_one_zero (f₁₀ f₂₀ f₃₁ f₃₂ : ℝ → ℝ) :
    diamondEdges f₁₀ f₂₀ f₃₁ f₃₂ 1 0 = f₁₀ := by ext x; simp [diamondEdges_def]

@[simp] theorem diamondEdges_two_zero (f₁₀ f₂₀ f₃₁ f₃₂ : ℝ → ℝ) :
    diamondEdges f₁₀ f₂₀ f₃₁ f₃₂ 2 0 = f₂₀ := by ext x; simp [diamondEdges_def]

@[simp] theorem diamondEdges_three_one (f₁₀ f₂₀ f₃₁ f₃₂ : ℝ → ℝ) :
    diamondEdges f₁₀ f₂₀ f₃₁ f₃₂ 3 1 = f₃₁ := by ext x; simp [diamondEdges_def]

@[simp] theorem diamondEdges_three_two (f₁₀ f₂₀ f₃₁ f₃₂ : ℝ → ℝ) :
    diamondEdges f₁₀ f₂₀ f₃₁ f₃₂ 3 2 = f₃₂ := by ext x; simp [diamondEdges_def]

/-- Validity of `diamondEdges` reduces to class membership and nonvanishing on the four arcs. -/
theorem isValidEdgeFamily_diamondEdges_iff {FClass : (ℝ → ℝ) → Prop} {f₁₀ f₂₀ f₃₁ f₃₂ : ℝ → ℝ} :
    IsValidEdgeFamily diamondDigraph FClass (diamondEdges f₁₀ f₂₀ f₃₁ f₃₂) ↔
      (FClass f₁₀ ∧ f₁₀ ≠ 0) ∧ (FClass f₂₀ ∧ f₂₀ ≠ 0) ∧
        (FClass f₃₁ ∧ f₃₁ ≠ 0) ∧ (FClass f₃₂ ∧ f₃₂ ≠ 0) := by
  rw [isValidEdgeFamily_iff]
  refine ⟨fun h ↦ ⟨h 1 0 (by simp), h 2 0 (by simp), h 3 1 (by simp), h 3 2 (by simp)⟩, ?_⟩
  rintro ⟨h10, h20, h31, h32⟩ i j hij
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simpa

private theorem integral_add_const_mul_shift {φ ψ u : ℝ → ℝ} (hφ : Continuous φ)
    (hψ : Continuous ψ) (hu : Continuous u) (c τ : ℝ) :
    ∫ θ in (0 : ℝ)..τ, (φ θ + c * ψ θ) + u θ =
      (∫ θ in (0 : ℝ)..τ, φ θ + u θ) + c * ∫ θ in (0 : ℝ)..τ, ψ θ := by
  have h1 : IntervalIntegrable (fun θ ↦ φ θ + u θ) volume 0 τ :=
    (hφ.add hu).intervalIntegrable 0 τ
  have h2 : IntervalIntegrable (fun θ ↦ c * ψ θ) volume 0 τ :=
    (hψ.const_mul c).intervalIntegrable 0 τ
  have hrw : (fun θ ↦ (φ θ + c * ψ θ) + u θ) = fun θ ↦ (φ θ + u θ) + c * ψ θ := by ext θ; ring
  rw [hrw, intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul]

/-- **Linear superposition cancellation on the diamond DAG (`\eqref{eq:measurement_4}`)**:
for linear downstream edges `k₄₂ * x` and `k₄₃ * x` (`k₄₂ ≠ 0, k₄₃ ≠ 0`), shifting `f₁₀` by
`+ (1 / k₄₂) * ψ` and `f₂₀` by `- (1 / k₄₃) * ψ` preserves `networkTrajectory ... 3 t` for all
`x₀`, continuous `u`, and `t` (in particular for `f₁₀, f₂₀, ψ ∈ IsZeroAnalytic`). -/
theorem diamondDigraph_linear_shift_eq {k₄₂ k₄₃ : ℝ} (hk₄₂ : k₄₂ ≠ 0) (hk₄₃ : k₄₃ ≠ 0)
    {f₁₀ f₂₀ ψ : ℝ → ℝ} (hf₁₀ : Continuous f₁₀) (hf₂₀ : Continuous f₂₀) (hψ : Continuous ψ)
    (x₀ : Fin 4 → ℝ) {u : ℝ → Fin 4 → ℝ} (hu : Continuous u) (t : ℝ) :
    networkTrajectory diamondDigraph isAcyclic_diamondDigraph
        (diamondEdges (fun x ↦ f₁₀ x + (1 / k₄₂) * ψ x) (fun x ↦ f₂₀ x - (1 / k₄₃) * ψ x)
          (fun x ↦ k₄₂ * x) (fun x ↦ k₄₃ * x)) x₀ u 3 t =
      networkTrajectory diamondDigraph isAcyclic_diamondDigraph
        (diamondEdges f₁₀ f₂₀ (fun x ↦ k₄₂ * x) (fun x ↦ k₄₃ * x)) x₀ u 3 t := by
  let f := diamondEdges f₁₀ f₂₀ (fun x ↦ k₄₂ * x) (fun x ↦ k₄₃ * x)
  let f' := diamondEdges (fun x ↦ f₁₀ x + (1 / k₄₂) * ψ x) (fun x ↦ f₂₀ x - (1 / k₄₃) * ψ x)
    (fun x ↦ k₄₂ * x) (fun x ↦ k₄₃ * x)
  have hfc : ∀ a b, diamondDigraph.Adj b a → Continuous (f a b) := by
    rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simpa [f] using hf₁₀
    · simpa [f] using hf₂₀
    · simpa [f] using continuous_id.const_mul k₄₂
    · simpa [f] using continuous_id.const_mul k₄₃
  have hx0_cont := continuous_networkTrajectory isAcyclic_diamondDigraph hfc x₀ hu 0
  have hx0_eq : ∀ g : Fin 4 → Fin 4 → ℝ → ℝ, ∀ τ,
      networkTrajectory diamondDigraph isAcyclic_diamondDigraph g x₀ u 0 τ =
        x₀ 0 + ∫ θ in (0 : ℝ)..τ, u θ 0 := fun g τ ↦ by
    rw [networkTrajectory_eq, inNeighborFinset_diamondDigraph_zero]
    simp_rw [Finset.sum_empty, zero_add]
  have hx0_ff' : ∀ τ,
      networkTrajectory diamondDigraph isAcyclic_diamondDigraph f' x₀ u 0 τ =
        networkTrajectory diamondDigraph isAcyclic_diamondDigraph f x₀ u 0 τ :=
    fun τ ↦ by rw [hx0_eq f' τ, hx0_eq f τ]
  let I : ℝ → ℝ := fun τ ↦
    ∫ θ in (0 : ℝ)..τ, ψ (networkTrajectory diamondDigraph isAcyclic_diamondDigraph f x₀ u 0 θ)
  have hψ0 : Continuous fun θ ↦
      ψ (networkTrajectory diamondDigraph isAcyclic_diamondDigraph f x₀ u 0 θ) := hψ.comp hx0_cont
  have hx1_eq : ∀ τ,
      networkTrajectory diamondDigraph isAcyclic_diamondDigraph f' x₀ u 1 τ =
        networkTrajectory diamondDigraph isAcyclic_diamondDigraph f x₀ u 1 τ +
          (1 / k₄₂) * I τ := fun τ ↦ by
    rw [networkTrajectory_eq, networkTrajectory_eq, inNeighborFinset_diamondDigraph_one]
    simp_rw [Finset.sum_singleton, hx0_ff']; dsimp only [f', f]; simp only [diamondEdges_one_zero]
    have hφ1 : Continuous fun θ ↦
        f₁₀ (networkTrajectory diamondDigraph isAcyclic_diamondDigraph f x₀ u 0 θ) :=
      hf₁₀.comp hx0_cont
    have hu1 : Continuous fun θ ↦ u θ 1 := (continuous_apply 1).comp hu
    rw [integral_add_const_mul_shift hφ1 hψ0 hu1 (1 / k₄₂) τ]; simp only [I]; ring
  have hx2_eq : ∀ τ,
      networkTrajectory diamondDigraph isAcyclic_diamondDigraph f' x₀ u 2 τ =
        networkTrajectory diamondDigraph isAcyclic_diamondDigraph f x₀ u 2 τ -
          (1 / k₄₃) * I τ := fun τ ↦ by
    rw [networkTrajectory_eq, networkTrajectory_eq, inNeighborFinset_diamondDigraph_two]
    simp_rw [Finset.sum_singleton, hx0_ff']; dsimp only [f', f]; simp only [diamondEdges_two_zero]
    simp_rw [sub_eq_add_neg, ← neg_mul]
    have hφ2 : Continuous fun θ ↦
        f₂₀ (networkTrajectory diamondDigraph isAcyclic_diamondDigraph f x₀ u 0 θ) :=
      hf₂₀.comp hx0_cont
    have hu2 : Continuous fun θ ↦ u θ 2 := (continuous_apply 2).comp hu
    rw [integral_add_const_mul_shift hφ2 hψ0 hu2 (-(1 / k₄₃)) τ]; simp only [I]; ring
  change networkTrajectory diamondDigraph isAcyclic_diamondDigraph f' x₀ u 3 t =
    networkTrajectory diamondDigraph isAcyclic_diamondDigraph f x₀ u 3 t
  rw [networkTrajectory_eq, networkTrajectory_eq, inNeighborFinset_diamondDigraph_three]
  congr 1; refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  simp only [Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2), f', f, diamondEdges_three_one,
    diamondEdges_three_two, hx1_eq, hx2_eq]
  have hc42 : k₄₂ * (1 / k₄₂ * I τ) = I τ := by rw [← mul_assoc, mul_one_div_cancel hk₄₂, one_mul]
  have hc43 : k₄₃ * (1 / k₄₃ * I τ) = I τ := by rw [← mul_assoc, mul_one_div_cancel hk₄₃, one_mul]
  linarith

private theorem diamond_linear_shift_counterexample :
    ∃ f f' : Fin 4 → Fin 4 → ℝ → ℝ,
      IsValidEdgeFamily diamondDigraph IsZeroAnalytic f ∧
      IsValidEdgeFamily diamondDigraph IsZeroAnalytic f' ∧
      MeasuredTrajectoriesEq diamondDigraph isAcyclic_diamondDigraph {3} f f' ∧
      f 1 0 ≠ f' 1 0 ∧ f 2 0 ≠ f' 2 0 := by
  let f := diamondEdges id id (fun x ↦ (1 : ℝ) * x) (fun x ↦ (1 : ℝ) * x)
  let f' := diamondEdges (fun x ↦ id x + (1 / (1 : ℝ)) * x ^ 2)
    (fun x ↦ id x - (1 / (1 : ℝ)) * x ^ 2) (fun x ↦ (1 : ℝ) * x) (fun x ↦ (1 : ℝ) * x)
  have h10_ne : (id : ℝ → ℝ) ≠ 0 := fun h ↦ by simpa using congrFun h 1
  have hsq : IsZeroAnalytic (fun x : ℝ ↦ x ^ 2) := isZeroAnalytic_pow_succ 1
  refine ⟨f, f', ?_, ?_, ?_, ?_, ?_⟩
  · exact isValidEdgeFamily_diamondEdges_iff.mpr
      ⟨⟨isZeroAnalytic_id, h10_ne⟩, ⟨isZeroAnalytic_id, h10_ne⟩,
        ⟨isZeroAnalytic_id.const_mul 1, fun h ↦ by simpa using congrFun h 1⟩,
        ⟨isZeroAnalytic_id.const_mul 1, fun h ↦ by simpa using congrFun h 1⟩⟩
  · exact isValidEdgeFamily_diamondEdges_iff.mpr
      ⟨⟨isZeroAnalytic_id.add (hsq.const_mul (1 / 1)), fun h ↦ by
          have hx := congrFun h 1; norm_num at hx⟩,
        ⟨isZeroAnalytic_id.sub (hsq.const_mul (1 / 1)), fun h ↦ by
          have hx := congrFun h (-1); norm_num at hx⟩,
        ⟨isZeroAnalytic_id.const_mul 1, fun h ↦ by simpa using congrFun h 1⟩,
        ⟨isZeroAnalytic_id.const_mul 1, fun h ↦ by simpa using congrFun h 1⟩⟩
  · intro x₀ u hu i hi t; rcases Set.mem_singleton_iff.mp hi with rfl
    exact (diamondDigraph_linear_shift_eq one_ne_zero one_ne_zero isZeroAnalytic_id.continuous
      isZeroAnalytic_id.continuous hsq.continuous x₀ hu t).symm
  · intro h; have hx := congrFun h 1; simp [f, f'] at hx
  · intro h; have hx := congrFun h 1; simp [f, f'] at hx

/-- Edge `(0, 1)` of `diamondDigraph` is not identifiable in `IsZeroAnalytic` from `{3}`. -/
theorem not_isEdgeIdentifiable_diamondDigraph_isZeroAnalytic_one_zero :
    ¬ IsEdgeIdentifiable diamondDigraph isAcyclic_diamondDigraph IsZeroAnalytic {3} 1 0 := by
  intro hid
  obtain ⟨f, f', hf, hf', hmeas, hne10, _⟩ := diamond_linear_shift_counterexample
  exact hne10 (hid f f' hf hf' hmeas)

/-- Edge `(0, 2)` of `diamondDigraph` is not identifiable in `IsZeroAnalytic` from `{3}`. -/
theorem not_isEdgeIdentifiable_diamondDigraph_isZeroAnalytic_two_zero :
    ¬ IsEdgeIdentifiable diamondDigraph isAcyclic_diamondDigraph IsZeroAnalytic {3} 2 0 := by
  intro hid
  obtain ⟨f, f', hf, hf', hmeas, _, hne20⟩ := diamond_linear_shift_counterexample
  exact hne20 (hid f f' hf hf' hmeas)

/-- **Diamond DAG counterexample in `IsZeroAnalytic`**: `diamondDigraph` is not network
identifiable in `IsZeroAnalytic` from measuring only its sink `{3}`. -/
theorem not_isNetworkIdentifiable_diamondDigraph_isZeroAnalytic :
    ¬ IsNetworkIdentifiable diamondDigraph isAcyclic_diamondDigraph IsZeroAnalytic {3} :=
  fun hid ↦ not_isEdgeIdentifiable_diamondDigraph_isZeroAnalytic_one_zero
    ((isNetworkIdentifiable_iff_forall_isEdgeIdentifiable.mp hid) 1 0 (by simp))

end DiamondDagCounterexample

section VertexRemovalReduction
variable {V : Type*}

/-- Agreement of measured trajectories across all initial states `x₀` and constant excitations. -/
def MeasuredConstInputEq (D : Digraph V) [Fintype V] (hD : D.IsAcyclic) (measured : Set V)
    (f f' : V → V → ℝ → ℝ) : Prop :=
  ∀ (x₀ u_c : V → ℝ), ∀ i ∈ measured, ∀ t : ℝ,
    networkTrajectory D hD f x₀ (fun _ ↦ u_c) i t =
      networkTrajectory D hD f' x₀ (fun _ ↦ u_c) i t

/-- Definitional unfolding of `MeasuredConstInputEq`. -/
lemma measuredConstInputEq_def (D : Digraph V) [Fintype V] (hD : D.IsAcyclic) (measured : Set V)
    (f f' : V → V → ℝ → ℝ) : MeasuredConstInputEq D hD measured f f' =
      (∀ (x₀ u_c : V → ℝ), ∀ i ∈ measured, ∀ t : ℝ,
        networkTrajectory D hD f x₀ (fun _ ↦ u_c) i t =
          networkTrajectory D hD f' x₀ (fun _ ↦ u_c) i t) := rfl

@[simp, grind =] theorem measuredConstInputEq_iff {D : Digraph V} [Fintype V] {hD : D.IsAcyclic}
    {measured : Set V} {f f' : V → V → ℝ → ℝ} : MeasuredConstInputEq D hD measured f f' ↔
      ∀ (x₀ u_c : V → ℝ), ∀ i ∈ measured, ∀ t : ℝ,
        networkTrajectory D hD f x₀ (fun _ ↦ u_c) i t =
          networkTrajectory D hD f' x₀ (fun _ ↦ u_c) i t := .rfl

/-- Full measured trajectory agreement implies constant-input trajectory agreement. -/
theorem MeasuredTrajectoriesEq.constInput {D : Digraph V} [Fintype V] {hD : D.IsAcyclic}
    {measured : Set V} {f f' : V → V → ℝ → ℝ} (h : MeasuredTrajectoriesEq D hD measured f f') :
    MeasuredConstInputEq D hD measured f f' :=
  fun x₀ u_c i hi t ↦ h x₀ (fun _ ↦ u_c) continuous_const i hi t

/-- Constant-input trajectory agreement implies zero-IC constant-input agreement. -/
theorem MeasuredConstInputEq.zeroICConstInput {D : Digraph V} [Fintype V] {hD : D.IsAcyclic}
    {measured : Set V} {f f' : V → V → ℝ → ℝ} (h : MeasuredConstInputEq D hD measured f f') :
    MeasuredZeroICConstInputEq D hD measured f f' := fun u_c i hi t ↦ h 0 u_c i hi t

/-- Constant-input trajectory agreement implies multi-IC zero-input agreement. -/
theorem MeasuredConstInputEq.multiICZeroInput {D : Digraph V} [Fintype V] {hD : D.IsAcyclic}
    {measured : Set V} {f f' : V → V → ℝ → ℝ} (h : MeasuredConstInputEq D hD measured f f') :
    MeasuredMultiICZeroInputEq D hD measured f f' := fun x₀ i hi t ↦ h x₀ 0 i hi t

/-- Single-edge identifiability from arbitrary initial conditions and constant excitations. -/
def IsEdgeIdentifiableConstInput (D : Digraph V) [Fintype V] (hD : D.IsAcyclic)
    (FClass : (ℝ → ℝ) → Prop) (measured : Set V) (i j : V) : Prop :=
  ∀ f f' : V → V → ℝ → ℝ, IsValidEdgeFamily D FClass f → IsValidEdgeFamily D FClass f' →
    MeasuredConstInputEq D hD measured f f' → f i j = f' i j

/-- Definitional unfolding of `IsEdgeIdentifiableConstInput`. -/
lemma isEdgeIdentifiableConstInput_def (D : Digraph V) [Fintype V] (hD : D.IsAcyclic)
    (FClass : (ℝ → ℝ) → Prop) (measured : Set V) (i j : V) :
    IsEdgeIdentifiableConstInput D hD FClass measured i j =
      (∀ f f' : V → V → ℝ → ℝ, IsValidEdgeFamily D FClass f → IsValidEdgeFamily D FClass f' →
        MeasuredConstInputEq D hD measured f f' → f i j = f' i j) := rfl

@[simp, grind =] theorem isEdgeIdentifiableConstInput_iff {D : Digraph V} [Fintype V]
    {hD : D.IsAcyclic} {FClass : (ℝ → ℝ) → Prop} {measured : Set V} {i j : V} :
    IsEdgeIdentifiableConstInput D hD FClass measured i j ↔
      ∀ f f' : V → V → ℝ → ℝ, IsValidEdgeFamily D FClass f → IsValidEdgeFamily D FClass f' →
        MeasuredConstInputEq D hD measured f f' → f i j = f' i j := .rfl

/-- Full network identifiability from arbitrary initial conditions and constant excitations. -/
def IsNetworkIdentifiableConstInput (D : Digraph V) [Fintype V] (hD : D.IsAcyclic)
    (FClass : (ℝ → ℝ) → Prop) (measured : Set V) : Prop :=
  ∀ f f' : V → V → ℝ → ℝ, IsValidEdgeFamily D FClass f → IsValidEdgeFamily D FClass f' →
    MeasuredConstInputEq D hD measured f f' → ∀ i j : V, D.Adj j i → f i j = f' i j

/-- Definitional unfolding of `IsNetworkIdentifiableConstInput`. -/
lemma isNetworkIdentifiableConstInput_def (D : Digraph V) [Fintype V] (hD : D.IsAcyclic)
    (FClass : (ℝ → ℝ) → Prop) (measured : Set V) :
    IsNetworkIdentifiableConstInput D hD FClass measured =
      (∀ f f' : V → V → ℝ → ℝ, IsValidEdgeFamily D FClass f → IsValidEdgeFamily D FClass f' →
        MeasuredConstInputEq D hD measured f f' → ∀ i j : V, D.Adj j i → f i j = f' i j) := rfl

@[simp, grind =] theorem isNetworkIdentifiableConstInput_iff {D : Digraph V} [Fintype V]
    {hD : D.IsAcyclic} {FClass : (ℝ → ℝ) → Prop} {measured : Set V} :
    IsNetworkIdentifiableConstInput D hD FClass measured ↔
      ∀ f f' : V → V → ℝ → ℝ, IsValidEdgeFamily D FClass f → IsValidEdgeFamily D FClass f' →
        MeasuredConstInputEq D hD measured f f' → ∀ i j : V, D.Adj j i → f i j = f' i j := .rfl

/-- Constant-input edge identifiability implies full edge identifiability. -/
theorem isEdgeIdentifiable_of_constInput {D : Digraph V} [Fintype V] {hD : D.IsAcyclic}
    {FClass : (ℝ → ℝ) → Prop} {measured : Set V} {i j : V}
    (h : IsEdgeIdentifiableConstInput D hD FClass measured i j) :
    IsEdgeIdentifiable D hD FClass measured i j :=
  fun f f' hf hf' hEq ↦ h f f' hf hf' hEq.constInput

/-- Constant-input network identifiability implies full network identifiability. -/
theorem isNetworkIdentifiable_of_constInput {D : Digraph V} [Fintype V] {hD : D.IsAcyclic}
    {FClass : (ℝ → ℝ) → Prop} {measured : Set V}
    (h : IsNetworkIdentifiableConstInput D hD FClass measured) :
    IsNetworkIdentifiable D hD FClass measured := fun f f' hf hf' hEq ↦ h f f' hf hf' hEq.constInput

/-- Identifiability of `g_ℓ = edgeIntegralPart ... ℓ` under constant excitations. -/
def IsEdgeIntegralIdentifiableConstInput (D : Digraph V) [Fintype V] (hD : D.IsAcyclic)
    (FClass : (ℝ → ℝ) → Prop) (measured : Set V) (ℓ : V) : Prop :=
  ∀ f f' : V → V → ℝ → ℝ, IsValidEdgeFamily D FClass f → IsValidEdgeFamily D FClass f' →
    MeasuredConstInputEq D hD measured f f' → ∀ x₀ u_c : V → ℝ, ∀ t : ℝ,
      edgeIntegralPart D hD f x₀ (fun _ ↦ u_c) ℓ t =
        edgeIntegralPart D hD f' x₀ (fun _ ↦ u_c) ℓ t

/-- Definitional unfolding of `IsEdgeIntegralIdentifiableConstInput`. -/
lemma isEdgeIntegralIdentifiableConstInput_def (D : Digraph V) [Fintype V] (hD : D.IsAcyclic)
    (FClass : (ℝ → ℝ) → Prop) (measured : Set V) (ℓ : V) :
    IsEdgeIntegralIdentifiableConstInput D hD FClass measured ℓ =
      (∀ f f' : V → V → ℝ → ℝ, IsValidEdgeFamily D FClass f → IsValidEdgeFamily D FClass f' →
        MeasuredConstInputEq D hD measured f f' → ∀ x₀ u_c : V → ℝ, ∀ t : ℝ,
          edgeIntegralPart D hD f x₀ (fun _ ↦ u_c) ℓ t =
            edgeIntegralPart D hD f' x₀ (fun _ ↦ u_c) ℓ t) := rfl

@[simp, grind =] theorem isEdgeIntegralIdentifiableConstInput_iff {D : Digraph V} [Fintype V]
    {hD : D.IsAcyclic} {FClass : (ℝ → ℝ) → Prop} {measured : Set V} {ℓ : V} :
    IsEdgeIntegralIdentifiableConstInput D hD FClass measured ℓ ↔
      ∀ f f' : V → V → ℝ → ℝ, IsValidEdgeFamily D FClass f → IsValidEdgeFamily D FClass f' →
        MeasuredConstInputEq D hD measured f f' → ∀ x₀ u_c : V → ℝ, ∀ t : ℝ,
          edgeIntegralPart D hD f x₀ (fun _ ↦ u_c) ℓ t =
            edgeIntegralPart D hD f' x₀ (fun _ ↦ u_c) ℓ t := .rfl

/-- Identifiability of `g_ℓ = edgeIntegralPart ... ℓ` under zero ICs and constant excitations. -/
def IsEdgeIntegralIdentifiableZeroICConstInput (D : Digraph V) [Fintype V] (hD : D.IsAcyclic)
    (FClass : (ℝ → ℝ) → Prop) (measured : Set V) (ℓ : V) : Prop :=
  ∀ f f' : V → V → ℝ → ℝ, IsValidEdgeFamily D FClass f → IsValidEdgeFamily D FClass f' →
    MeasuredZeroICConstInputEq D hD measured f f' → ∀ u_c : V → ℝ, ∀ t : ℝ,
      edgeIntegralPart D hD f 0 (fun _ ↦ u_c) ℓ t =
        edgeIntegralPart D hD f' 0 (fun _ ↦ u_c) ℓ t

/-- Definitional unfolding of `IsEdgeIntegralIdentifiableZeroICConstInput`. -/
lemma isEdgeIntegralIdentifiableZeroICConstInput_def (D : Digraph V) [Fintype V] (hD : D.IsAcyclic)
    (FClass : (ℝ → ℝ) → Prop) (measured : Set V) (ℓ : V) :
    IsEdgeIntegralIdentifiableZeroICConstInput D hD FClass measured ℓ =
      (∀ f f' : V → V → ℝ → ℝ, IsValidEdgeFamily D FClass f → IsValidEdgeFamily D FClass f' →
        MeasuredZeroICConstInputEq D hD measured f f' → ∀ u_c : V → ℝ, ∀ t : ℝ,
          edgeIntegralPart D hD f 0 (fun _ ↦ u_c) ℓ t =
            edgeIntegralPart D hD f' 0 (fun _ ↦ u_c) ℓ t) := rfl

@[simp, grind =] theorem isEdgeIntegralIdentifiableZeroICConstInput_iff {D : Digraph V} [Fintype V]
    {hD : D.IsAcyclic} {FClass : (ℝ → ℝ) → Prop} {measured : Set V} {ℓ : V} :
    IsEdgeIntegralIdentifiableZeroICConstInput D hD FClass measured ℓ ↔
      ∀ f f' : V → V → ℝ → ℝ, IsValidEdgeFamily D FClass f → IsValidEdgeFamily D FClass f' →
        MeasuredZeroICConstInputEq D hD measured f f' → ∀ u_c : V → ℝ, ∀ t : ℝ,
          edgeIntegralPart D hD f 0 (fun _ ↦ u_c) ℓ t =
            edgeIntegralPart D hD f' 0 (fun _ ↦ u_c) ℓ t := .rfl

/-- Identifiability of `g_ℓ = edgeIntegralPart ... ℓ` under multiple ICs and zero excitations. -/
def IsEdgeIntegralIdentifiableMultiICZeroInput (D : Digraph V) [Fintype V] (hD : D.IsAcyclic)
    (FClass : (ℝ → ℝ) → Prop) (measured : Set V) (ℓ : V) : Prop :=
  ∀ f f' : V → V → ℝ → ℝ, IsValidEdgeFamily D FClass f → IsValidEdgeFamily D FClass f' →
    MeasuredMultiICZeroInputEq D hD measured f f' → ∀ x₀ : V → ℝ, ∀ t : ℝ,
      edgeIntegralPart D hD f x₀ 0 ℓ t = edgeIntegralPart D hD f' x₀ 0 ℓ t

/-- Definitional unfolding of `IsEdgeIntegralIdentifiableMultiICZeroInput`. -/
lemma isEdgeIntegralIdentifiableMultiICZeroInput_def (D : Digraph V) [Fintype V] (hD : D.IsAcyclic)
    (FClass : (ℝ → ℝ) → Prop) (measured : Set V) (ℓ : V) :
    IsEdgeIntegralIdentifiableMultiICZeroInput D hD FClass measured ℓ =
      (∀ f f' : V → V → ℝ → ℝ, IsValidEdgeFamily D FClass f → IsValidEdgeFamily D FClass f' →
        MeasuredMultiICZeroInputEq D hD measured f f' → ∀ x₀ : V → ℝ, ∀ t : ℝ,
          edgeIntegralPart D hD f x₀ 0 ℓ t = edgeIntegralPart D hD f' x₀ 0 ℓ t) := rfl

@[simp, grind =] theorem isEdgeIntegralIdentifiableMultiICZeroInput_iff {D : Digraph V} [Fintype V]
    {hD : D.IsAcyclic} {FClass : (ℝ → ℝ) → Prop} {measured : Set V} {ℓ : V} :
    IsEdgeIntegralIdentifiableMultiICZeroInput D hD FClass measured ℓ ↔
      ∀ f f' : V → V → ℝ → ℝ, IsValidEdgeFamily D FClass f → IsValidEdgeFamily D FClass f' →
        MeasuredMultiICZeroInputEq D hD measured f f' → ∀ x₀ : V → ℝ, ∀ t : ℝ,
          edgeIntegralPart D hD f x₀ 0 ℓ t = edgeIntegralPart D hD f' x₀ 0 ℓ t := .rfl

/-- Restricting a valid edge family on `D` to `removeVertex D j` preserves validity. -/
theorem IsValidEdgeFamily.removeVertex {D : Digraph V} {FClass : (ℝ → ℝ) → Prop}
    {f : V → V → ℝ → ℝ} (hf : IsValidEdgeFamily D FClass f) (j : V) :
    IsValidEdgeFamily (removeVertex D j) FClass (fun a b ↦ f a.1 b.1) :=
  fun a b hab ↦ hf a.1 b.1 ((removeVertex_adj D j b a).mp hab)

private theorem edgeIntegralPart_zeroInput_eq [Fintype V] {D : Digraph V} (hD : D.IsAcyclic)
    {f : V → V → ℝ → ℝ} (hf : ∀ a b, D.Adj b a → Continuous (f a b))
    (x₀ : V → ℝ) (i : V) (t : ℝ) :
    edgeIntegralPart D hD f x₀ 0 i t = networkTrajectory D hD f x₀ 0 i t - x₀ i := by
  have h := edgeIntegralPart_eq_sub_constInput hD hf x₀ 0 i t
  rw [show (fun _ : ℝ ↦ (0 : V → ℝ)) = 0 from rfl] at h; simpa using h

private theorem networkTrajectory_zeroInput_eq [Fintype V] {D : Digraph V} (hD : D.IsAcyclic)
    {f : V → V → ℝ → ℝ} (hf : ∀ a b, D.Adj b a → Continuous (f a b))
    (x₀ : V → ℝ) (i : V) (t : ℝ) :
    networkTrajectory D hD f x₀ 0 i t = edgeIntegralPart D hD f x₀ 0 i t + x₀ i := by
  linarith [edgeIntegralPart_zeroInput_eq hD hf x₀ i t]

private theorem edgeIntegralPart_removeVertex_zeroInput_eq [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsAcyclic) {j i ℓ : V} (huniq : HasUniquePath D j i)
    (hℓi : ℓ ∈ inNeighborFinset D i) (hℓj : ℓ ≠ j) (f : V → V → ℝ → ℝ)
    (x₀ : V → ℝ) (t : ℝ) :
    edgeIntegralPart (removeVertex D j) (isAcyclic_removeVertex hD j)
        (fun a b ↦ f a.1 b.1) (fun a ↦ x₀ a.1) 0 ⟨ℓ, hℓj⟩ t =
      edgeIntegralPart D hD f x₀ 0 ℓ t := by
  have h := edgeIntegralPart_removeVertex_eq hD huniq hℓi hℓj f x₀ 0 t
  rwa [show (fun (τ : ℝ) (a : {v : V // v ≠ j}) ↦ (0 : ℝ → V → ℝ) τ a.1) = 0 from rfl] at h

private theorem continuous_finset_sum' {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ}
    (hF : ∀ j ∈ s, Continuous (F j)) : Continuous fun t ↦ ∑ j ∈ s, F j t := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

private theorem networkTrajectory_removeVertex_add_integral_eq [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsAcyclic) {j i : V} (huniq : HasUniquePath D j i)
    (f : V → V → ℝ → ℝ) (hf : ∀ a b, D.Adj b a → Continuous (f a b))
    (x₀ : {v : V // v ≠ j} → ℝ) {u : ℝ → {v : V // v ≠ j} → ℝ} (hu : Continuous u) (t : ℝ) :
    let hij : i ≠ j := (hD.isLoopless.ne_of_adj huniq.1).symm
    let x₀_ext : V → ℝ := fun v ↦ if hv : v = j then 0 else x₀ ⟨v, hv⟩
    let u_ext : ℝ → V → ℝ := fun τ v ↦ if hv : v = j then 0 else u τ ⟨v, hv⟩
    networkTrajectory (removeVertex D j) (isAcyclic_removeVertex hD j)
        (fun a b ↦ f a.1 b.1) x₀ u ⟨i, hij⟩ t +
      ∫ τ in (0 : ℝ)..t, f i j (networkTrajectory D hD f x₀_ext u_ext j τ) =
      networkTrajectory D hD f x₀_ext u_ext i t := by
  intro hij x₀_ext u_ext
  have hu_ext : Continuous u_ext := continuous_pi fun v ↦ by
    by_cases hv : v = j
    · simp only [u_ext, hv, ↓reduceDIte]; exact continuous_const
    · simp only [u_ext, hv, ↓reduceDIte]; exact (continuous_apply ⟨v, hv⟩).comp hu
  have hx₀_rest : (fun a : {v : V // v ≠ j} ↦ x₀_ext a.1) = x₀ := by ext a; simp [x₀_ext, a.2]
  have hu_rest : (fun τ (a : {v : V // v ≠ j}) ↦ u_ext τ a.1) = u := by
    ext τ a; simp [u_ext, a.2]
  have hsub_map :
      (inNeighborFinset (removeVertex D j) ⟨i, hij⟩).map ⟨Subtype.val, Subtype.val_injective⟩ =
        (inNeighborFinset D i).erase j := by
    ext v
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_inNeighborFinset_iff,
      removeVertex_adj, Finset.mem_erase]
    exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨h ▸ a.2, h ▸ ha⟩, fun ⟨hvj, hvi⟩ ↦ ⟨⟨v, hvj⟩, hvi, rfl⟩⟩
  have hsum_eq : ∀ τ : ℝ,
      ∑ ℓ ∈ inNeighborFinset (removeVertex D j) ⟨i, hij⟩,
        f i ℓ.1 (networkTrajectory (removeVertex D j) (isAcyclic_removeVertex hD j)
          (fun a b ↦ f a.1 b.1) x₀ u ℓ τ) =
        ∑ ℓ ∈ (inNeighborFinset D i).erase j,
          f i ℓ (networkTrajectory D hD f x₀_ext u_ext ℓ τ) := fun τ ↦ by
    have h1 :
        ∑ ℓ ∈ inNeighborFinset (removeVertex D j) ⟨i, hij⟩,
          f i ℓ.1 (networkTrajectory (removeVertex D j) (isAcyclic_removeVertex hD j)
            (fun a b ↦ f a.1 b.1) x₀ u ℓ τ) =
          ∑ ℓ ∈ inNeighborFinset (removeVertex D j) ⟨i, hij⟩,
            f i ℓ.1 (networkTrajectory D hD f x₀_ext u_ext ℓ.1 τ) := by
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      have hℓi : ℓ.1 ∈ inNeighborFinset D i := mem_inNeighborFinset_iff.mpr
        ((removeVertex_adj D j ℓ ⟨i, hij⟩).mp (mem_inNeighborFinset_iff.mp hℓ))
      have htraj := networkTrajectory_removeVertex_eq hD huniq hℓi ℓ.2 f x₀_ext u_ext τ
      rw [hx₀_rest, hu_rest] at htraj; rw [htraj]
    rw [h1, ← hsub_map, Finset.sum_map]; rfl
  have htraj_cont := continuous_networkTrajectory hD hf x₀_ext hu_ext
  have hi1 : IntervalIntegrable (fun τ ↦
      (∑ ℓ ∈ (inNeighborFinset D i).erase j,
        f i ℓ (networkTrajectory D hD f x₀_ext u_ext ℓ τ)) + u τ ⟨i, hij⟩) volume 0 t :=
    (Continuous.add (continuous_finset_sum' _ fun ℓ hℓ ↦ (hf i ℓ
      (mem_inNeighborFinset_iff.mp (Finset.erase_subset j _ hℓ))).comp (htraj_cont ℓ))
      ((continuous_apply (⟨i, hij⟩ : {v : V // v ≠ j})).comp hu)).intervalIntegrable 0 t
  have hi2 : IntervalIntegrable (fun τ ↦
      f i j (networkTrajectory D hD f x₀_ext u_ext j τ)) volume 0 t :=
    ((hf i j huniq.1).comp (htraj_cont j)).intervalIntegrable 0 t
  rw [networkTrajectory_eq]; simp_rw [hsum_eq]
  rw [add_assoc, ← intervalIntegral.integral_add hi1 hi2, networkTrajectory_eq]
  have hx₀_eq : x₀ ⟨i, hij⟩ = x₀_ext i := by simp [x₀_ext, hij]
  rw [hx₀_eq]; congr 1; refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  have hu_eq : u τ ⟨i, hij⟩ = u_ext τ i := by simp [u_ext, hij]
  have hsplit := Finset.add_sum_erase (inNeighborFinset D i)
    (fun ℓ ↦ f i ℓ (networkTrajectory D hD f x₀_ext u_ext ℓ τ))
    (mem_inNeighborFinset_iff.mpr huniq.1)
  rw [hu_eq, ← hsplit]; ring

private theorem networkTrajectory_removeVertex_eq_at_outNeighbor [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsAcyclic) {j i : V} (huniq : HasUniquePath D j i)
    {f f' : V → V → ℝ → ℝ} (hf : ∀ a b, D.Adj b a → Continuous (f a b))
    (hf' : ∀ a b, D.Adj b a → Continuous (f' a b)) (hfij : f i j = f' i j)
    (x₀ : {v : V // v ≠ j} → ℝ) {u : ℝ → {v : V // v ≠ j} → ℝ} (hu : Continuous u)
    (hi_eq : ∀ t : ℝ,
      networkTrajectory D hD f (fun v ↦ if hv : v = j then 0 else x₀ ⟨v, hv⟩)
        (fun τ v ↦ if hv : v = j then 0 else u τ ⟨v, hv⟩) i t =
      networkTrajectory D hD f' (fun v ↦ if hv : v = j then 0 else x₀ ⟨v, hv⟩)
        (fun τ v ↦ if hv : v = j then 0 else u τ ⟨v, hv⟩) i t)
    (hj_eq : ∀ t : ℝ,
      networkTrajectory D hD f (fun v ↦ if hv : v = j then 0 else x₀ ⟨v, hv⟩)
        (fun τ v ↦ if hv : v = j then 0 else u τ ⟨v, hv⟩) j t =
      networkTrajectory D hD f' (fun v ↦ if hv : v = j then 0 else x₀ ⟨v, hv⟩)
        (fun τ v ↦ if hv : v = j then 0 else u τ ⟨v, hv⟩) j t) (t : ℝ) :
    networkTrajectory (removeVertex D j) (isAcyclic_removeVertex hD j)
        (fun a b ↦ f a.1 b.1) x₀ u ⟨i, (hD.isLoopless.ne_of_adj huniq.1).symm⟩ t =
      networkTrajectory (removeVertex D j) (isAcyclic_removeVertex hD j)
        (fun a b ↦ f' a.1 b.1) x₀ u ⟨i, (hD.isLoopless.ne_of_adj huniq.1).symm⟩ t := by
  have h1 := networkTrajectory_removeVertex_add_integral_eq hD huniq f hf x₀ hu t
  have h2 := networkTrajectory_removeVertex_add_integral_eq hD huniq f' hf' x₀ hu t
  have hint :
      ∫ τ in (0 : ℝ)..t, f i j (networkTrajectory D hD f
        (fun v ↦ if hv : v = j then 0 else x₀ ⟨v, hv⟩)
        (fun τ v ↦ if hv : v = j then 0 else u τ ⟨v, hv⟩) j τ) =
      ∫ τ in (0 : ℝ)..t, f' i j (networkTrajectory D hD f'
        (fun v ↦ if hv : v = j then 0 else x₀ ⟨v, hv⟩)
        (fun τ v ↦ if hv : v = j then 0 else u τ ⟨v, hv⟩) j τ) :=
    intervalIntegral.integral_congr fun τ _ ↦ by rw [hfij, hj_eq τ]
  linarith [hi_eq t]

/-- **Constant-input trajectory reduction under vertex removal**:
under `HasUniquePath D j i`, if `f i j = f' i j` and trajectories agree at `i` and `j`, then
the induced trajectories agree at `⟨i, hij⟩` in `removeVertex D j`. -/
theorem measuredConstInput_eq_removeVertex [Fintype V] [DecidableEq V] {D : Digraph V}
    (hD : D.IsAcyclic) {j i : V} (huniq : HasUniquePath D j i) {f f' : V → V → ℝ → ℝ}
    (hf : ∀ a b, D.Adj b a → Continuous (f a b))
    (hf' : ∀ a b, D.Adj b a → Continuous (f' a b)) (hfij : f i j = f' i j)
    (hi_eq : ∀ x₀ u_c : V → ℝ, ∀ t : ℝ,
      networkTrajectory D hD f x₀ (fun _ ↦ u_c) i t =
        networkTrajectory D hD f' x₀ (fun _ ↦ u_c) i t)
    (hj_eq : ∀ x₀ u_c : V → ℝ, ∀ t : ℝ,
      networkTrajectory D hD f x₀ (fun _ ↦ u_c) j t =
        networkTrajectory D hD f' x₀ (fun _ ↦ u_c) j t) :
    MeasuredConstInputEq (removeVertex D j) (isAcyclic_removeVertex hD j)
      {⟨i, (hD.isLoopless.ne_of_adj huniq.1).symm⟩}
      (fun a b ↦ f a.1 b.1) (fun a b ↦ f' a.1 b.1) := by
  intro x₀ u_c v hv t; rcases Set.mem_singleton_iff.mp hv with rfl
  let x₀_ext : V → ℝ := fun w ↦ if hw : w = j then 0 else x₀ ⟨w, hw⟩
  let u_c_ext : V → ℝ := fun w ↦ if hw : w = j then 0 else u_c ⟨w, hw⟩
  exact networkTrajectory_removeVertex_eq_at_outNeighbor hD huniq hf hf' hfij x₀
    continuous_const (fun τ ↦ hi_eq x₀_ext u_c_ext τ) (fun τ ↦ hj_eq x₀_ext u_c_ext τ) t

/-- **Zero-IC constant-input trajectory reduction under vertex removal**. -/
theorem measuredZeroICConstInput_eq_removeVertex [Fintype V] [DecidableEq V] {D : Digraph V}
    (hD : D.IsAcyclic) {j i : V} (huniq : HasUniquePath D j i) {f f' : V → V → ℝ → ℝ}
    (hf : ∀ a b, D.Adj b a → Continuous (f a b))
    (hf' : ∀ a b, D.Adj b a → Continuous (f' a b)) (hfij : f i j = f' i j)
    (hi_eq : ∀ u_c : V → ℝ, ∀ t : ℝ,
      networkTrajectory D hD f 0 (fun _ ↦ u_c) i t =
        networkTrajectory D hD f' 0 (fun _ ↦ u_c) i t)
    (hj_eq : ∀ u_c : V → ℝ, ∀ t : ℝ,
      networkTrajectory D hD f 0 (fun _ ↦ u_c) j t =
        networkTrajectory D hD f' 0 (fun _ ↦ u_c) j t) :
    MeasuredZeroICConstInputEq (removeVertex D j) (isAcyclic_removeVertex hD j)
      {⟨i, (hD.isLoopless.ne_of_adj huniq.1).symm⟩}
      (fun a b ↦ f a.1 b.1) (fun a b ↦ f' a.1 b.1) := by
  intro u_c v hv t; rcases Set.mem_singleton_iff.mp hv with rfl
  let u_c_ext : V → ℝ := fun w ↦ if hw : w = j then 0 else u_c ⟨w, hw⟩
  have hzero : (fun w ↦ if hw : w = j then (0 : ℝ) else (0 : {w : V // w ≠ j} → ℝ) ⟨w, hw⟩) = 0 :=
    funext fun w ↦ by split_ifs <;> rfl
  refine networkTrajectory_removeVertex_eq_at_outNeighbor hD huniq hf hf' hfij 0
    continuous_const (fun τ ↦ ?_) (fun τ ↦ ?_) t
  · rw [hzero]; exact hi_eq u_c_ext τ
  · rw [hzero]; exact hj_eq u_c_ext τ

/-- **Multi-IC zero-input trajectory reduction under vertex removal**. -/
theorem measuredMultiICZeroInput_eq_removeVertex [Fintype V] [DecidableEq V] {D : Digraph V}
    (hD : D.IsAcyclic) {j i : V} (huniq : HasUniquePath D j i) {f f' : V → V → ℝ → ℝ}
    (hf : ∀ a b, D.Adj b a → Continuous (f a b))
    (hf' : ∀ a b, D.Adj b a → Continuous (f' a b)) (hfij : f i j = f' i j)
    (hi_eq : ∀ x₀ : V → ℝ, ∀ t : ℝ,
      networkTrajectory D hD f x₀ 0 i t = networkTrajectory D hD f' x₀ 0 i t)
    (hj_eq : ∀ x₀ : V → ℝ, ∀ t : ℝ,
      networkTrajectory D hD f x₀ 0 j t = networkTrajectory D hD f' x₀ 0 j t) :
    MeasuredMultiICZeroInputEq (removeVertex D j) (isAcyclic_removeVertex hD j)
      {⟨i, (hD.isLoopless.ne_of_adj huniq.1).symm⟩}
      (fun a b ↦ f a.1 b.1) (fun a b ↦ f' a.1 b.1) := by
  intro x₀ v hv t; rcases Set.mem_singleton_iff.mp hv with rfl
  let x₀_ext : V → ℝ := fun w ↦ if hw : w = j then 0 else x₀ ⟨w, hw⟩
  have hzero : (fun (τ : ℝ) (w : V) ↦ if hw : w = j then (0 : ℝ) else (0 : ℝ)) = 0 := by
    ext; split_ifs <;> rfl
  refine networkTrajectory_removeVertex_eq_at_outNeighbor hD huniq hf hf' hfij x₀
    continuous_const (fun τ ↦ ?_) (fun τ ↦ ?_) t
  · change networkTrajectory D hD f x₀_ext (fun τ w ↦ if hw : w = j then 0 else 0) i τ =
      networkTrajectory D hD f' x₀_ext (fun τ w ↦ if hw : w = j then 0 else 0) i τ
    rw [hzero]; exact hi_eq x₀_ext τ
  · change networkTrajectory D hD f x₀_ext (fun τ w ↦ if hw : w = j then 0 else 0) j τ =
      networkTrajectory D hD f' x₀_ext (fun τ w ↦ if hw : w = j then 0 else 0) j τ
    rw [hzero]; exact hj_eq x₀_ext τ

/-- **Node-removal lemma (`\label{lemma:removal_node}`, constant excitations)**: if `j` has a
unique path to its out-neighbor `i`, both `i` and `j` are measured, `f_{i,j}` is identifiable
from `measured`, and all `f_{i,ℓ}`, `g_ℓ` (`ℓ ∈ inNeighborFinset D i`, `ℓ ≠ j`) are identifiable
from `{i}` in `removeVertex D j`, then all `f_{i,ℓ}` and `g_ℓ` (`ℓ ∈ inNeighborFinset D i`)
are identifiable in `D` from `measured`. -/
theorem removal_node_constInput [Fintype V] [DecidableEq V] {D : Digraph V} (hD : D.IsAcyclic)
    {FClass : (ℝ → ℝ) → Prop} (hcont : ∀ g, FClass g → Continuous g)
    {measured : Set V} {j i : V} (huniq : HasUniquePath D j i)
    (hi : i ∈ measured) (hj : j ∈ measured)
    (hfij : IsEdgeIdentifiableConstInput D hD FClass measured i j)
    (hsub : ∀ ℓ ∈ inNeighborFinset D i, ∀ (hℓj : ℓ ≠ j),
      IsEdgeIdentifiableConstInput (removeVertex D j) (isAcyclic_removeVertex hD j)
        FClass {⟨i, (hD.isLoopless.ne_of_adj huniq.1).symm⟩}
        ⟨i, (hD.isLoopless.ne_of_adj huniq.1).symm⟩ ⟨ℓ, hℓj⟩ ∧
      IsEdgeIntegralIdentifiableConstInput (removeVertex D j) (isAcyclic_removeVertex hD j)
        FClass {⟨i, (hD.isLoopless.ne_of_adj huniq.1).symm⟩} ⟨ℓ, hℓj⟩) :
    ∀ ℓ ∈ inNeighborFinset D i,
      IsEdgeIdentifiableConstInput D hD FClass measured i ℓ ∧
      IsEdgeIntegralIdentifiableConstInput D hD FClass measured ℓ := by
  intro ℓ hℓi
  by_cases hℓj : ℓ = j
  · subst hℓj; refine ⟨hfij, fun f f' hf hf' hmeas x₀ u_c t ↦ ?_⟩
    rw [edgeIntegralPart_eq_sub_constInput hD (fun a b h ↦ hcont _ (hf.mem_class h)),
      edgeIntegralPart_eq_sub_constInput hD (fun a b h ↦ hcont _ (hf'.mem_class h)),
      hmeas x₀ u_c ℓ hj t]
  · obtain ⟨h_edge, h_int⟩ := hsub ℓ hℓi hℓj
    have hred : ∀ f f', IsValidEdgeFamily D FClass f → IsValidEdgeFamily D FClass f' →
        MeasuredConstInputEq D hD measured f f' →
        MeasuredConstInputEq (removeVertex D j) (isAcyclic_removeVertex hD j)
          {⟨i, (hD.isLoopless.ne_of_adj huniq.1).symm⟩}
          (fun a b ↦ f a.1 b.1) (fun a b ↦ f' a.1 b.1) := fun f f' hf hf' hm ↦
      measuredConstInput_eq_removeVertex hD huniq (fun a b h ↦ hcont _ (hf.mem_class h))
        (fun a b h ↦ hcont _ (hf'.mem_class h)) (hfij f f' hf hf' hm)
        (fun x₀ u_c t ↦ hm x₀ u_c i hi t) (fun x₀ u_c t ↦ hm x₀ u_c j hj t)
    refine ⟨fun f f' hf hf' hm ↦
        h_edge _ _ (hf.removeVertex j) (hf'.removeVertex j) (hred f f' hf hf' hm),
      fun f f' hf hf' hm x₀ u_c t ↦ ?_⟩
    have heq := h_int _ _ (hf.removeVertex j) (hf'.removeVertex j)
      (hred f f' hf hf' hm) (fun a ↦ x₀ a.1) (fun a ↦ u_c a.1) t
    rwa [edgeIntegralPart_removeVertex_eq hD huniq hℓi hℓj f x₀ (fun _ ↦ u_c) t,
      edgeIntegralPart_removeVertex_eq hD huniq hℓi hℓj f' x₀ (fun _ ↦ u_c) t] at heq

/-- **Node-removal lemma under zero initial conditions and constant excitations**. -/
theorem removal_node_zeroICConstInput [Fintype V] [DecidableEq V] {D : Digraph V} (hD : D.IsAcyclic)
    {FClass : (ℝ → ℝ) → Prop} (hcont : ∀ g, FClass g → Continuous g)
    {measured : Set V} {j i : V} (huniq : HasUniquePath D j i)
    (hi : i ∈ measured) (hj : j ∈ measured)
    (hfij : IsEdgeIdentifiableZeroICConstInput D hD FClass measured i j)
    (hsub : ∀ ℓ ∈ inNeighborFinset D i, ∀ (hℓj : ℓ ≠ j),
      IsEdgeIdentifiableZeroICConstInput (removeVertex D j) (isAcyclic_removeVertex hD j)
        FClass {⟨i, (hD.isLoopless.ne_of_adj huniq.1).symm⟩}
        ⟨i, (hD.isLoopless.ne_of_adj huniq.1).symm⟩ ⟨ℓ, hℓj⟩ ∧
      IsEdgeIntegralIdentifiableZeroICConstInput (removeVertex D j) (isAcyclic_removeVertex hD j)
        FClass {⟨i, (hD.isLoopless.ne_of_adj huniq.1).symm⟩} ⟨ℓ, hℓj⟩) :
    ∀ ℓ ∈ inNeighborFinset D i,
      IsEdgeIdentifiableZeroICConstInput D hD FClass measured i ℓ ∧
      IsEdgeIntegralIdentifiableZeroICConstInput D hD FClass measured ℓ := by
  intro ℓ hℓi
  by_cases hℓj : ℓ = j
  · subst hℓj; refine ⟨hfij, fun f f' hf hf' hmeas u_c t ↦ ?_⟩
    rw [edgeIntegralPart_eq_sub_constInput hD (fun a b h ↦ hcont _ (hf.mem_class h)),
      edgeIntegralPart_eq_sub_constInput hD (fun a b h ↦ hcont _ (hf'.mem_class h)),
      hmeas u_c ℓ hj t]
  · obtain ⟨h_edge, h_int⟩ := hsub ℓ hℓi hℓj
    have hred : ∀ f f', IsValidEdgeFamily D FClass f → IsValidEdgeFamily D FClass f' →
        MeasuredZeroICConstInputEq D hD measured f f' →
        MeasuredZeroICConstInputEq (removeVertex D j) (isAcyclic_removeVertex hD j)
          {⟨i, (hD.isLoopless.ne_of_adj huniq.1).symm⟩}
          (fun a b ↦ f a.1 b.1) (fun a b ↦ f' a.1 b.1) := fun f f' hf hf' hm ↦
      measuredZeroICConstInput_eq_removeVertex hD huniq (fun a b h ↦ hcont _ (hf.mem_class h))
        (fun a b h ↦ hcont _ (hf'.mem_class h)) (hfij f f' hf hf' hm)
        (fun u_c t ↦ hm u_c i hi t) (fun u_c t ↦ hm u_c j hj t)
    refine ⟨fun f f' hf hf' hm ↦
        h_edge _ _ (hf.removeVertex j) (hf'.removeVertex j) (hred f f' hf hf' hm),
      fun f f' hf hf' hm u_c t ↦ ?_⟩
    have heq := h_int _ _ (hf.removeVertex j) (hf'.removeVertex j)
      (hred f f' hf hf' hm) (fun a ↦ u_c a.1) t
    have h0 : (fun (a : {v : V // v ≠ j}) ↦ (0 : V → ℝ) a.1) = 0 := rfl
    rwa [← h0, edgeIntegralPart_removeVertex_eq hD huniq hℓi hℓj f 0 (fun _ ↦ u_c) t,
      edgeIntegralPart_removeVertex_eq hD huniq hℓi hℓj f' 0 (fun _ ↦ u_c) t] at heq

/-- **Node-removal lemma under multiple initial conditions and zero excitations**. -/
theorem removal_node_multiICZeroInput [Fintype V] [DecidableEq V] {D : Digraph V} (hD : D.IsAcyclic)
    {FClass : (ℝ → ℝ) → Prop} (hcont : ∀ g, FClass g → Continuous g)
    {measured : Set V} {j i : V} (huniq : HasUniquePath D j i)
    (hi : i ∈ measured) (hj : j ∈ measured)
    (hfij : IsEdgeIdentifiableMultiICZeroInput D hD FClass measured i j)
    (hsub : ∀ ℓ ∈ inNeighborFinset D i, ∀ (hℓj : ℓ ≠ j),
      IsEdgeIdentifiableMultiICZeroInput (removeVertex D j) (isAcyclic_removeVertex hD j)
        FClass {⟨i, (hD.isLoopless.ne_of_adj huniq.1).symm⟩}
        ⟨i, (hD.isLoopless.ne_of_adj huniq.1).symm⟩ ⟨ℓ, hℓj⟩ ∧
      IsEdgeIntegralIdentifiableMultiICZeroInput (removeVertex D j) (isAcyclic_removeVertex hD j)
        FClass {⟨i, (hD.isLoopless.ne_of_adj huniq.1).symm⟩} ⟨ℓ, hℓj⟩) :
    ∀ ℓ ∈ inNeighborFinset D i,
      IsEdgeIdentifiableMultiICZeroInput D hD FClass measured i ℓ ∧
      IsEdgeIntegralIdentifiableMultiICZeroInput D hD FClass measured ℓ := by
  intro ℓ hℓi
  by_cases hℓj : ℓ = j
  · subst hℓj; refine ⟨hfij, fun f f' hf hf' hmeas x₀ t ↦ ?_⟩
    rw [edgeIntegralPart_zeroInput_eq hD (fun a b h ↦ hcont _ (hf.mem_class h)),
      edgeIntegralPart_zeroInput_eq hD (fun a b h ↦ hcont _ (hf'.mem_class h)),
      hmeas x₀ ℓ hj t]
  · obtain ⟨h_edge, h_int⟩ := hsub ℓ hℓi hℓj
    have hred : ∀ f f', IsValidEdgeFamily D FClass f → IsValidEdgeFamily D FClass f' →
        MeasuredMultiICZeroInputEq D hD measured f f' →
        MeasuredMultiICZeroInputEq (removeVertex D j) (isAcyclic_removeVertex hD j)
          {⟨i, (hD.isLoopless.ne_of_adj huniq.1).symm⟩}
          (fun a b ↦ f a.1 b.1) (fun a b ↦ f' a.1 b.1) := fun f f' hf hf' hm ↦
      measuredMultiICZeroInput_eq_removeVertex hD huniq (fun a b h ↦ hcont _ (hf.mem_class h))
        (fun a b h ↦ hcont _ (hf'.mem_class h)) (hfij f f' hf hf' hm)
        (fun x₀ t ↦ hm x₀ i hi t) (fun x₀ t ↦ hm x₀ j hj t)
    refine ⟨fun f f' hf hf' hm ↦
        h_edge _ _ (hf.removeVertex j) (hf'.removeVertex j) (hred f f' hf hf' hm),
      fun f f' hf hf' hm x₀ t ↦ ?_⟩
    have heq := h_int _ _ (hf.removeVertex j) (hf'.removeVertex j)
      (hred f f' hf hf' hm) (fun a ↦ x₀ a.1) t
    rwa [edgeIntegralPart_removeVertex_zeroInput_eq hD huniq hℓi hℓj f x₀ t,
      edgeIntegralPart_removeVertex_zeroInput_eq hD huniq hℓi hℓj f' x₀ t] at heq

end VertexRemovalReduction

section DagIdentifiability

private theorem isPureNonlinearAnalytic_of_iteratedDeriv_two_ne_zero {f f₁ f₂ : ℝ → ℝ}
    (hf : IsZeroAnalytic f) (h₁ : ∀ x, HasDerivAt f (f₁ x) x)
    (h₂ : ∀ x, HasDerivAt f₁ (f₂ x) x) (hne : f₂ 0 ≠ 0) : IsPureNonlinearAnalytic f := by
  refine ⟨hf, 2, by decide, ?_⟩
  rw [iteratedDeriv_succ', iteratedDeriv_one, show deriv f = f₁ from funext fun x ↦ (h₁ x).deriv]
  rwa [(h₂ 0).deriv]

private theorem isPureNonlinearAnalytic_of_iteratedDeriv_three_ne_zero {f f₁ f₂ f₃ : ℝ → ℝ}
    (hf : IsZeroAnalytic f) (h₁ : ∀ x, HasDerivAt f (f₁ x) x)
    (h₂ : ∀ x, HasDerivAt f₁ (f₂ x) x) (h₃ : ∀ x, HasDerivAt f₂ (f₃ x) x) (hne : f₃ 0 ≠ 0) :
    IsPureNonlinearAnalytic f := by
  refine ⟨hf, 3, by decide, ?_⟩
  rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_one,
    show deriv f = f₁ from funext fun x ↦ (h₁ x).deriv,
    show deriv f₁ = f₂ from funext fun x ↦ (h₂ x).deriv]
  rwa [(h₃ 0).deriv]

/-- The quadratic function `x ↦ x ^ 2` belongs to `IsPureNonlinearAnalytic`. -/
theorem isPureNonlinearAnalytic_sq : IsPureNonlinearAnalytic (fun x : ℝ ↦ x ^ 2) :=
  isPureNonlinearAnalytic_of_iteratedDeriv_two_ne_zero (isZeroAnalytic_pow_succ 1)
    (fun x ↦ by simpa using hasDerivAt_pow 2 x)
    (fun x ↦ by simpa using (hasDerivAt_id x).const_mul (2 : ℝ)) (by norm_num)

/-- `fun _ _ x ↦ x ^ 2` is a valid `IsPureNonlinearAnalytic` edge family on any digraph `D`. -/
theorem isValidEdgeFamily_sq {V : Type*} (D : Digraph V) :
    IsValidEdgeFamily D IsPureNonlinearAnalytic (fun _ _ (x : ℝ) ↦ x ^ 2) :=
  fun _ _ _ ↦ ⟨isPureNonlinearAnalytic_sq, isPureNonlinearAnalytic_sq.ne_zero⟩

private theorem eq_of_integral_eq_continuous {F₁ F₂ : ℝ → ℝ}
    (h1 : Continuous F₁) (h2 : Continuous F₂)
    (hint : ∀ t : ℝ, ∫ τ in (0 : ℝ)..t, F₁ τ = ∫ τ in (0 : ℝ)..t, F₂ τ) (t : ℝ) :
    F₁ t = F₂ t := by
  have hd1 := intervalIntegral.integral_hasDerivAt_right (h1.intervalIntegrable 0 t)
    h1.aestronglyMeasurable.stronglyMeasurableAtFilter h1.continuousAt
  have hd2 := intervalIntegral.integral_hasDerivAt_right (h2.intervalIntegrable 0 t)
    h2.aestronglyMeasurable.stronglyMeasurableAtFilter h2.continuousAt
  rw [show (fun s ↦ ∫ τ in (0 : ℝ)..s, F₁ τ) = fun s ↦ ∫ τ in (0 : ℝ)..s, F₂ τ
    from funext hint] at hd1
  exact hd1.unique hd2

private theorem edgeIntegralPart_single_of_hasUniquePath {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsAcyclic) {g : V → V → ℝ → ℝ}
    (hg : IsValidEdgeFamily D IsPureNonlinearAnalytic g)
    {i ℓ : V} (huniq : HasUniquePath D ℓ i) {x₀ u_c : V → ℝ}
    (hx₀_ne : ∀ j ∈ inNeighborFinset D i, j ≠ ℓ → ∀ w, Relation.ReflTransGen D.Adj w j → x₀ w = 0)
    (hu_ne : ∀ j ∈ inNeighborFinset D i, j ≠ ℓ → ∀ w, Relation.ReflTransGen D.Adj w j → u_c w = 0)
    (hx₀_strict : ∀ w, Relation.TransGen D.Adj w ℓ → x₀ w = 0)
    (hu_strict : ∀ w, Relation.TransGen D.Adj w ℓ → u_c w = 0) (t : ℝ) :
    edgeIntegralPart D hD g x₀ (fun _ ↦ u_c) i t =
      ∫ τ in (0 : ℝ)..t, g i ℓ (u_c ℓ * τ + x₀ ℓ) := by
  rw [edgeIntegralPart_def]; refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  rw [Finset.sum_eq_single ℓ ?_ (fun hnot ↦ (hnot (mem_inNeighborFinset_iff.mpr huniq.1)).elim)]
  · rw [networkTrajectory_eq_constInput_of_strictAncestors_zero hD
      (fun a b hab ↦ (hg.mem_class hab).map_zero) hx₀_strict hu_strict τ]
  · intro j hj hjℓ
    rw [networkTrajectory_eq_zero_of_ancestors hD (fun a b hab ↦ (hg.mem_class hab).map_zero)
      (hx₀_ne j hj hjℓ) (fun w hw _ ↦ hu_ne j hj hjℓ w hw) τ,
      (hg.mem_class (mem_inNeighborFinset_iff.mp hj)).map_zero]

private theorem zeroICConstInput_edge_eq_of_hasUniquePath {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsAcyclic) {f f' : V → V → ℝ → ℝ}
    (hf : IsValidEdgeFamily D IsPureNonlinearAnalytic f)
    (hf' : IsValidEdgeFamily D IsPureNonlinearAnalytic f')
    {i ℓ : V} (huniq : HasUniquePath D ℓ i)
    (hi_eq : ∀ (u_c : V → ℝ) (t : ℝ),
      networkTrajectory D hD f 0 (fun _ ↦ u_c) i t =
        networkTrajectory D hD f' 0 (fun _ ↦ u_c) i t) :
    f i ℓ = f' i ℓ := by
  classical
  ext r
  let u_c : V → ℝ := Function.update (0 : V → ℝ) ℓ r
  have hint : ∀ (g : V → V → ℝ → ℝ), IsValidEdgeFamily D IsPureNonlinearAnalytic g → ∀ t : ℝ,
      edgeIntegralPart D hD g 0 (fun _ ↦ u_c) i t = ∫ τ in (0 : ℝ)..t, g i ℓ (r * τ) := by
    intro g hg t
    have h := edgeIntegralPart_single_of_hasUniquePath hD hg huniq (x₀ := 0) (u_c := u_c)
      (fun _ _ _ _ _ ↦ rfl)
      (fun j hj hjℓ w hw ↦ Function.update_of_ne (f := (0 : V → ℝ))
        (huniq.not_reflTransGen_of_adj_inNeighbor (mem_inNeighborFinset_iff.mp hj) hjℓ hw).1 r)
      (fun _ _ ↦ rfl)
      (fun w hw ↦ Function.update_of_ne (f := (0 : V → ℝ)) (hD.ne_of_transGen hw) r) t
    simpa [u_c] using h
  have hfc : ∀ a b, D.Adj b a → Continuous (f a b) :=
    fun a b hab ↦ (hf.mem_class hab).isZeroAnalytic.continuous
  have hf'c : ∀ a b, D.Adj b a → Continuous (f' a b) :=
    fun a b hab ↦ (hf'.mem_class hab).isZeroAnalytic.continuous
  have hc1 : Continuous fun τ : ℝ ↦ f i ℓ (r * τ) :=
    (hfc i ℓ huniq.1).comp (continuous_id.const_mul r)
  have hc2 : Continuous fun τ : ℝ ↦ f' i ℓ (r * τ) :=
    (hf'c i ℓ huniq.1).comp (continuous_id.const_mul r)
  simpa using eq_of_integral_eq_continuous hc1 hc2 (fun t ↦ by
    rw [← hint f hf t, ← hint f' hf' t,
      edgeIntegralPart_eq_sub_constInput hD hfc, edgeIntegralPart_eq_sub_constInput hD hf'c,
      hi_eq u_c t]) 1

private theorem zeroICConstInput_traj_eq_of_hasUniquePath {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsAcyclic) {f f' : V → V → ℝ → ℝ}
    (hf : IsValidEdgeFamily D IsPureNonlinearAnalytic f)
    (hf' : IsValidEdgeFamily D IsPureNonlinearAnalytic f')
    {i ℓ : V} (huniq : HasUniquePath D ℓ i) (hf_eq : f i ℓ = f' i ℓ)
    (hi_eq : ∀ (u_c : V → ℝ) (t : ℝ),
      networkTrajectory D hD f 0 (fun _ ↦ u_c) i t =
        networkTrajectory D hD f' 0 (fun _ ↦ u_c) i t) :
    ∀ (u_c : V → ℝ) (t : ℝ),
      networkTrajectory D hD f 0 (fun _ ↦ u_c) ℓ t =
        networkTrajectory D hD f' 0 (fun _ ↦ u_c) ℓ t := by
  classical
  have hh : IsPureNonlinearAnalytic (f i ℓ) := hf.mem_class huniq.1
  have hfc : ∀ a b, D.Adj b a → Continuous (f a b) :=
    fun a b hab ↦ (hf.mem_class hab).isZeroAnalytic.continuous
  have hf'c : ∀ a b, D.Adj b a → Continuous (f' a b) :=
    fun a b hab ↦ (hf'.mem_class hab).isZeroAnalytic.continuous
  have hderiv_cont : Continuous (deriv (f i ℓ)) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (hh.isZeroAnalytic.deriv x (Set.mem_univ x)).continuousAt
  let E₁ : (V → ℝ) → ℝ → ℝ := fun u_c t ↦ edgeIntegralPart D hD f 0 (fun _ ↦ u_c) ℓ t
  let E₂ : (V → ℝ) → ℝ → ℝ := fun u_c t ↦ edgeIntegralPart D hD f' 0 (fun _ ↦ u_c) ℓ t
  have hcomp : ∀ (u : ℝ) (u_c : V → ℝ) (t : ℝ), 0 ≤ t →
      deriv (f i ℓ) (E₁ u_c t + u * t) = deriv (f i ℓ) (E₂ u_c t + u * t) := by
    intro u u_c t _; let u_c' := Function.update u_c ℓ u
    have hderiv_eq : deriv (f i ℓ) (networkTrajectory D hD f 0 (fun _ ↦ u_c') ℓ t) =
        deriv (f i ℓ) (networkTrajectory D hD f' 0 (fun _ ↦ u_c') ℓ t) := by
      by_cases ht : t = 0
      · subst ht; simp [networkTrajectory_zero]
      · have hc1 : Continuous fun τ : ℝ ↦
            deriv (f i ℓ) (networkTrajectory D hD f 0 (fun _ ↦ u_c') ℓ τ) * τ :=
          (hderiv_cont.comp (continuous_networkTrajectory hD hfc 0 continuous_const ℓ)).mul
            continuous_id
        have hc2 : Continuous fun τ : ℝ ↦
            deriv (f i ℓ) (networkTrajectory D hD f' 0 (fun _ ↦ u_c') ℓ τ) * τ :=
          (hderiv_cont.comp (continuous_networkTrajectory hD hf'c 0 continuous_const ℓ)).mul
            continuous_id
        refine mul_right_cancel₀ ht (eq_of_integral_eq_continuous hc1 hc2 (fun t' ↦ ?_) t)
        have hd1 := hasDerivAt_edgeIntegralPart_constInput_update_input hD
          (fun a b hab ↦ (hf.mem_class hab).isZeroAnalytic.contDiff) huniq 0 u_c' t'
        have hd2 := hasDerivAt_edgeIntegralPart_constInput_update_input hD
          (fun a b hab ↦ (hf'.mem_class hab).isZeroAnalytic.contDiff) huniq 0 u_c' t'
        rw [← hf_eq] at hd2
        have hfun : (fun r ↦ edgeIntegralPart D hD f 0 (fun _ ↦ Function.update u_c' ℓ r) i t') =
            fun r ↦ edgeIntegralPart D hD f' 0 (fun _ ↦ Function.update u_c' ℓ r) i t' := by
          ext r
          rw [edgeIntegralPart_eq_sub_constInput hD hfc, edgeIntegralPart_eq_sub_constInput hD hf'c,
            hi_eq (Function.update u_c' ℓ r) t']
        rw [hfun] at hd1; exact hd1.unique hd2
    rw [networkTrajectory_constInput_eq hD hfc, networkTrajectory_constInput_eq hD hf'c,
      edgeIntegralPart_update_input_self, edgeIntegralPart_update_input_self] at hderiv_eq
    simpa [E₁, E₂, u_c'] using hderiv_eq
  have hnonneg : ∀ (u_c : V → ℝ) (t : ℝ), 0 ≤ t → E₁ u_c t = E₂ u_c t :=
    (eq_of_comp_add_mul_eq_nonneg
      (fun u_c ↦ continuous_edgeIntegralPart hD hfc 0 continuous_const ℓ)
      (fun u_c ↦ continuous_edgeIntegralPart hD hf'c 0 continuous_const ℓ)
      (fun u_c ↦ by simp) hcomp).resolve_right hh.not_deriv_const
  intro u_c t
  have hE_eq : E₁ u_c t = E₂ u_c t :=
    (analyticOnNhd_edgeIntegralPart hD (fun a b hab ↦ (hf.mem_class hab).analyticOnNhd) 0 u_c ℓ
      ).eqOn_of_preconnected_of_eventuallyEq
      (analyticOnNhd_edgeIntegralPart hD (fun a b hab ↦ (hf'.mem_class hab).analyticOnNhd) 0 u_c ℓ)
      isPreconnected_univ (Set.mem_univ (1 : ℝ))
      (Filter.eventually_of_mem (Ioi_mem_nhds zero_lt_one) fun τ hτ ↦ hnonneg u_c τ hτ.le)
      (Set.mem_univ t)
  rw [networkTrajectory_constInput_eq hD hfc, networkTrajectory_constInput_eq hD hf'c]
  change E₁ u_c t + u_c ℓ * t + (0 : V → ℝ) ℓ = E₂ u_c t + u_c ℓ * t + (0 : V → ℝ) ℓ
  rw [hE_eq]

private theorem multiICZeroInput_edge_eq_of_hasUniquePath {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsAcyclic) {f f' : V → V → ℝ → ℝ}
    (hf : IsValidEdgeFamily D IsPureNonlinearAnalytic f)
    (hf' : IsValidEdgeFamily D IsPureNonlinearAnalytic f')
    {i ℓ : V} (huniq : HasUniquePath D ℓ i)
    (hi_eq : ∀ (x₀ : V → ℝ) (t : ℝ),
      networkTrajectory D hD f x₀ 0 i t = networkTrajectory D hD f' x₀ 0 i t) :
    f i ℓ = f' i ℓ := by
  classical
  ext r
  let x₀ : V → ℝ := Function.update (0 : V → ℝ) ℓ r
  have hint : ∀ (g : V → V → ℝ → ℝ), IsValidEdgeFamily D IsPureNonlinearAnalytic g →
      edgeIntegralPart D hD g x₀ 0 i 1 = g i ℓ r := by
    intro g hg
    have h := edgeIntegralPart_single_of_hasUniquePath hD hg huniq (x₀ := x₀) (u_c := 0)
      (fun j hj hjℓ w hw ↦ Function.update_of_ne (f := (0 : V → ℝ))
        (huniq.not_reflTransGen_of_adj_inNeighbor (mem_inNeighborFinset_iff.mp hj) hjℓ hw).1 r)
      (fun _ _ _ _ _ ↦ rfl)
      (fun w hw ↦ Function.update_of_ne (f := (0 : V → ℝ)) (hD.ne_of_transGen hw) r)
      (fun _ _ ↦ rfl) 1
    rw [show (fun _ : ℝ ↦ (0 : V → ℝ)) = 0 from rfl] at h
    simpa [x₀] using h
  have hfc : ∀ a b, D.Adj b a → Continuous (f a b) :=
    fun a b hab ↦ (hf.mem_class hab).isZeroAnalytic.continuous
  have hf'c : ∀ a b, D.Adj b a → Continuous (f' a b) :=
    fun a b hab ↦ (hf'.mem_class hab).isZeroAnalytic.continuous
  rw [← hint f hf, ← hint f' hf',
    edgeIntegralPart_zeroInput_eq hD hfc x₀ i 1, edgeIntegralPart_zeroInput_eq hD hf'c x₀ i 1,
    hi_eq x₀ 1]

private theorem multiICZeroInput_traj_eq_of_hasUniquePath {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsAcyclic) {f f' : V → V → ℝ → ℝ}
    (hf : IsValidEdgeFamily D IsPureNonlinearAnalytic f)
    (hf' : IsValidEdgeFamily D IsPureNonlinearAnalytic f')
    {i ℓ : V} (huniq : HasUniquePath D ℓ i) (hf_eq : f i ℓ = f' i ℓ)
    (hi_eq : ∀ (x₀ : V → ℝ) (t : ℝ),
      networkTrajectory D hD f x₀ 0 i t = networkTrajectory D hD f' x₀ 0 i t) :
    ∀ (x₀ : V → ℝ) (t : ℝ),
      networkTrajectory D hD f x₀ 0 ℓ t = networkTrajectory D hD f' x₀ 0 ℓ t := by
  classical
  have hh : IsPureNonlinearAnalytic (f i ℓ) := hf.mem_class huniq.1
  have hfc : ∀ a b, D.Adj b a → Continuous (f a b) :=
    fun a b hab ↦ (hf.mem_class hab).isZeroAnalytic.continuous
  have hf'c : ∀ a b, D.Adj b a → Continuous (f' a b) :=
    fun a b hab ↦ (hf'.mem_class hab).isZeroAnalytic.continuous
  have hderiv_cont : Continuous (deriv (f i ℓ)) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (hh.isZeroAnalytic.deriv x (Set.mem_univ x)).continuousAt
  intro x₀
  let g₁ : ℝ → ℝ := fun t ↦ edgeIntegralPart D hD f x₀ 0 ℓ t
  let g₂ : ℝ → ℝ := fun t ↦ edgeIntegralPart D hD f' x₀ 0 ℓ t
  have hcomp : ∀ (x : ℝ), ∀ t ∈ (Set.univ : Set ℝ),
      deriv (f i ℓ) (x + g₁ t) = deriv (f i ℓ) (x + g₂ t) := by
    intro x t _; let x₀' := Function.update x₀ ℓ x
    have hc1 : Continuous fun τ : ℝ ↦ deriv (f i ℓ) (networkTrajectory D hD f x₀' 0 ℓ τ) :=
      hderiv_cont.comp (continuous_networkTrajectory hD hfc x₀' continuous_const ℓ)
    have hc2 : Continuous fun τ : ℝ ↦ deriv (f i ℓ) (networkTrajectory D hD f' x₀' 0 ℓ τ) :=
      hderiv_cont.comp (continuous_networkTrajectory hD hf'c x₀' continuous_const ℓ)
    have hderiv_eq := eq_of_integral_eq_continuous hc1 hc2 (fun t' ↦ by
      have hd1 := hasDerivAt_edgeIntegralPart_zeroInput_update_init hD
        (fun a b hab ↦ (hf.mem_class hab).isZeroAnalytic.contDiff) huniq x₀' t'
      have hd2 := hasDerivAt_edgeIntegralPart_zeroInput_update_init hD
        (fun a b hab ↦ (hf'.mem_class hab).isZeroAnalytic.contDiff) huniq x₀' t'
      rw [← hf_eq] at hd2
      have hfun : (fun r ↦ edgeIntegralPart D hD f (Function.update x₀' ℓ r) 0 i t') =
          fun r ↦ edgeIntegralPart D hD f' (Function.update x₀' ℓ r) 0 i t' := by
        ext r
        rw [edgeIntegralPart_zeroInput_eq hD hfc _ i t',
          edgeIntegralPart_zeroInput_eq hD hf'c _ i t', hi_eq (Function.update x₀' ℓ r) t']
      rw [hfun] at hd1; exact hd1.unique hd2) t
    rw [networkTrajectory_zeroInput_eq hD hfc, networkTrajectory_zeroInput_eq hD hf'c,
      edgeIntegralPart_update_init_self, edgeIntegralPart_update_init_self] at hderiv_eq
    simpa [g₁, g₂, x₀', add_comm] using hderiv_eq
  have hg_eq : ∀ t : ℝ, g₁ t = g₂ t := fun t ↦
    (eqOn_of_comp_add_eq (S := Set.univ) isPreconnected_univ (Set.mem_univ (0 : ℝ))
      (continuous_edgeIntegralPart hD hfc x₀ continuous_const ℓ).continuousOn
      (continuous_edgeIntegralPart hD hf'c x₀ continuous_const ℓ).continuousOn
      (by simp) hcomp).resolve_right hh.not_deriv_const t (Set.mem_univ t)
  intro t
  rw [networkTrajectory_zeroInput_eq hD hfc, networkTrajectory_zeroInput_eq hD hf'c]
  change g₁ t + x₀ ℓ = g₂ t + x₀ ℓ; rw [hg_eq t]

/-- **Inductive in-neighbor propagation (zero-IC constant inputs)**: if two
valid `IsPureNonlinearAnalytic` edge families agree on the zero-IC constant-input trajectory at
`i`, then for every in-neighbor `j` of `i`, `f i j = f' i j` and trajectories at `j` agree. -/
theorem zeroICConstInput_propagate_inNeighbor {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsAcyclic) {f f' : V → V → ℝ → ℝ}
    (hf : IsValidEdgeFamily D IsPureNonlinearAnalytic f)
    (hf' : IsValidEdgeFamily D IsPureNonlinearAnalytic f') {i : V}
    (hi_eq : ∀ (u_c : V → ℝ) (t : ℝ),
      networkTrajectory D hD f 0 (fun _ ↦ u_c) i t =
        networkTrajectory D hD f' 0 (fun _ ↦ u_c) i t) :
    ∀ j : V, D.Adj j i →
      f i j = f' i j ∧
      ∀ (u_c : V → ℝ) (t : ℝ),
        networkTrajectory D hD f 0 (fun _ ↦ u_c) j t =
          networkTrajectory D hD f' 0 (fun _ ↦ u_c) j t := by
  classical
  have hmain : ∀ n : ℕ, ∀ {W : Type _} [Fintype W] {G : Digraph W} (hG : G.IsAcyclic)
      {g g' : W → W → ℝ → ℝ}, IsValidEdgeFamily G IsPureNonlinearAnalytic g →
      IsValidEdgeFamily G IsPureNonlinearAnalytic g' → ∀ (w : W), Fintype.card W = n →
      (∀ (u_c : W → ℝ) (t : ℝ),
        networkTrajectory G hG g 0 (fun _ ↦ u_c) w t =
          networkTrajectory G hG g' 0 (fun _ ↦ u_c) w t) →
      ∀ v : W, G.Adj v w → g w v = g' w v ∧ ∀ (u_c : W → ℝ) (t : ℝ),
        networkTrajectory G hG g 0 (fun _ ↦ u_c) v t =
          networkTrajectory G hG g' 0 (fun _ ↦ u_c) v t := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro W _ G hG g g' hg hg' w hn hw_eq v hvw
      obtain ⟨ℓ, huniq⟩ := exists_inNeighbor_hasUniquePath hG (fun hsrc ↦ hsrc.not_adj v hvw)
      have hℓw_edge := zeroICConstInput_edge_eq_of_hasUniquePath hG hg hg' huniq hw_eq
      have hℓ_traj := zeroICConstInput_traj_eq_of_hasUniquePath hG hg hg' huniq hℓw_edge hw_eq
      by_cases hvℓ : v = ℓ
      · subst hvℓ; exact ⟨hℓw_edge, hℓ_traj⟩
      · have hwℓ : w ≠ ℓ := (hG.isLoopless.ne_of_adj huniq.1).symm
        have hsub_meas := measuredZeroICConstInput_eq_removeVertex hG huniq
          (fun a b hab ↦ (hg.mem_class hab).isZeroAnalytic.continuous)
          (fun a b hab ↦ (hg'.mem_class hab).isZeroAnalytic.continuous) hℓw_edge hw_eq hℓ_traj
        have hsub_ih := ih (Fintype.card {x : W // x ≠ ℓ})
          (hn ▸ Fintype.card_subtype_lt (x := ℓ) (not_not.mpr rfl))
          (isAcyclic_removeVertex hG ℓ) (hg.removeVertex ℓ) (hg'.removeVertex ℓ)
          ⟨w, hwℓ⟩ rfl (fun u_c t ↦ hsub_meas u_c ⟨w, hwℓ⟩ (Set.mem_singleton _) t)
          ⟨v, hvℓ⟩ ((removeVertex_adj G ℓ _ _).mpr hvw)
        refine ⟨hsub_ih.1, fun u_c t ↦ ?_⟩
        have hvi : v ∈ inNeighborFinset G w := mem_inNeighborFinset_iff.mpr hvw
        rw [← networkTrajectory_removeVertex_eq hG huniq hvi hvℓ g 0 (fun _ ↦ u_c) t,
          ← networkTrajectory_removeVertex_eq hG huniq hvi hvℓ g' 0 (fun _ ↦ u_c) t]
        exact hsub_ih.2 (fun a ↦ u_c a.1) t
  exact hmain (Fintype.card V) hD hf hf' i rfl hi_eq

/-- **Inductive in-neighbor propagation (multi-IC zero inputs)**: if two
valid `IsPureNonlinearAnalytic` edge families agree on the multi-IC zero-input trajectory at `i`,
then for every in-neighbor `j` of `i`, `f i j = f' i j` and trajectories at `j` agree. -/
theorem multiICZeroInput_propagate_inNeighbor {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsAcyclic) {f f' : V → V → ℝ → ℝ}
    (hf : IsValidEdgeFamily D IsPureNonlinearAnalytic f)
    (hf' : IsValidEdgeFamily D IsPureNonlinearAnalytic f') {i : V}
    (hi_eq : ∀ (x₀ : V → ℝ) (t : ℝ),
      networkTrajectory D hD f x₀ 0 i t = networkTrajectory D hD f' x₀ 0 i t) :
    ∀ j : V, D.Adj j i →
      f i j = f' i j ∧
      ∀ (x₀ : V → ℝ) (t : ℝ),
        networkTrajectory D hD f x₀ 0 j t = networkTrajectory D hD f' x₀ 0 j t := by
  classical
  have hmain : ∀ n : ℕ, ∀ {W : Type _} [Fintype W] {G : Digraph W} (hG : G.IsAcyclic)
      {g g' : W → W → ℝ → ℝ}, IsValidEdgeFamily G IsPureNonlinearAnalytic g →
      IsValidEdgeFamily G IsPureNonlinearAnalytic g' → ∀ (w : W), Fintype.card W = n →
      (∀ (x₀ : W → ℝ) (t : ℝ),
        networkTrajectory G hG g x₀ 0 w t = networkTrajectory G hG g' x₀ 0 w t) →
      ∀ v : W, G.Adj v w → g w v = g' w v ∧ ∀ (x₀ : W → ℝ) (t : ℝ),
        networkTrajectory G hG g x₀ 0 v t = networkTrajectory G hG g' x₀ 0 v t := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro W _ G hG g g' hg hg' w hn hw_eq v hvw
      obtain ⟨ℓ, huniq⟩ := exists_inNeighbor_hasUniquePath hG (fun hsrc ↦ hsrc.not_adj v hvw)
      have hℓw_edge := multiICZeroInput_edge_eq_of_hasUniquePath hG hg hg' huniq hw_eq
      have hℓ_traj := multiICZeroInput_traj_eq_of_hasUniquePath hG hg hg' huniq hℓw_edge hw_eq
      by_cases hvℓ : v = ℓ
      · subst hvℓ; exact ⟨hℓw_edge, hℓ_traj⟩
      · have hwℓ : w ≠ ℓ := (hG.isLoopless.ne_of_adj huniq.1).symm
        have hsub_meas := measuredMultiICZeroInput_eq_removeVertex hG huniq
          (fun a b hab ↦ (hg.mem_class hab).isZeroAnalytic.continuous)
          (fun a b hab ↦ (hg'.mem_class hab).isZeroAnalytic.continuous) hℓw_edge hw_eq hℓ_traj
        have hsub_ih := ih (Fintype.card {x : W // x ≠ ℓ})
          (hn ▸ Fintype.card_subtype_lt (x := ℓ) (not_not.mpr rfl))
          (isAcyclic_removeVertex hG ℓ) (hg.removeVertex ℓ) (hg'.removeVertex ℓ)
          ⟨w, hwℓ⟩ rfl (fun x₀ t ↦ hsub_meas x₀ ⟨w, hwℓ⟩ (Set.mem_singleton _) t)
          ⟨v, hvℓ⟩ ((removeVertex_adj G ℓ _ _).mpr hvw)
        refine ⟨hsub_ih.1, fun x₀ t ↦ ?_⟩
        have hvi : v ∈ inNeighborFinset G w := mem_inNeighborFinset_iff.mpr hvw
        rw [← networkTrajectory_removeVertex_eq hG huniq hvi hvℓ g x₀ 0 t,
          ← networkTrajectory_removeVertex_eq hG huniq hvi hvℓ g' x₀ 0 t]
        exact hsub_ih.2 (fun a ↦ x₀ a.1) t
  exact hmain (Fintype.card V) hD hf hf' i rfl hi_eq

/-- **DAG identifiability (`\label{prop:DAGs}`, zero-IC constant-input sufficiency)**: measuring
all sinks of a finite DAG suffices for network identifiability in `IsPureNonlinearAnalytic` under
zero initial conditions and constant excitations. -/
theorem isNetworkIdentifiableZeroICConstInput_of_isAcyclic {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsAcyclic) {measured : Set V}
    (hsinks : ∀ s : V, D.IsSink s → s ∈ measured) :
    IsNetworkIdentifiableZeroICConstInput D hD IsPureNonlinearAnalytic measured := by
  intro f f' hf hf' hmeas i j hji
  obtain ⟨s, hs, his⟩ := exists_isSink_reachable hD i
  have hi_eq : ∀ (u_c : V → ℝ) (t : ℝ),
      networkTrajectory D hD f 0 (fun _ ↦ u_c) i t =
        networkTrajectory D hD f' 0 (fun _ ↦ u_c) i t := by
    refine Relation.ReflTransGen.head_induction_on his
      (fun u_c t ↦ hmeas u_c s (hsinks s hs) t) ?_
    intro a c hac _ hc_eq; exact (zeroICConstInput_propagate_inNeighbor hD hf hf' hc_eq a hac).2
  exact (zeroICConstInput_propagate_inNeighbor hD hf hf' hi_eq j hji).1

/-- **DAG identifiability (`\label{prop:DAGs}`, multi-IC zero-input sufficiency)**: measuring all
sinks of a finite DAG suffices for network identifiability in `IsPureNonlinearAnalytic` under
multiple initial conditions and zero excitations. -/
theorem isNetworkIdentifiableMultiICZeroInput_of_isAcyclic {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsAcyclic) {measured : Set V}
    (hsinks : ∀ s : V, D.IsSink s → s ∈ measured) :
    IsNetworkIdentifiableMultiICZeroInput D hD IsPureNonlinearAnalytic measured := by
  intro f f' hf hf' hmeas i j hji
  obtain ⟨s, hs, his⟩ := exists_isSink_reachable hD i
  have hi_eq : ∀ (x₀ : V → ℝ) (t : ℝ),
      networkTrajectory D hD f x₀ 0 i t = networkTrajectory D hD f' x₀ 0 i t := by
    refine Relation.ReflTransGen.head_induction_on his
      (fun x₀ t ↦ hmeas x₀ s (hsinks s hs) t) ?_
    intro a c hac _ hc_eq; exact (multiICZeroInput_propagate_inNeighbor hD hf hf' hc_eq a hac).2
  exact (multiICZeroInput_propagate_inNeighbor hD hf hf' hi_eq j hji).1

/-- **DAG identifiability (`\label{prop:DAGs}`, general sufficiency)**: measuring all sinks of a
finite DAG suffices for network identifiability in `IsPureNonlinearAnalytic`. -/
theorem isNetworkIdentifiable_of_isAcyclic {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsAcyclic) {measured : Set V} (hsinks : ∀ s : V, D.IsSink s → s ∈ measured) :
    IsNetworkIdentifiable D hD IsPureNonlinearAnalytic measured :=
  isNetworkIdentifiable_of_zeroICConstInput
    (isNetworkIdentifiableZeroICConstInput_of_isAcyclic hD hsinks)

/-- **DAG identifiability (`\label{prop:DAGs}`, zero-IC constant-input characterization)**: a
nontrivial weakly connected finite DAG is identifiable in `IsPureNonlinearAnalytic` from zero
initial conditions and constant excitations if and only if all sinks are measured. -/
theorem isNetworkIdentifiableZeroICConstInput_isAcyclic_iff {V : Type*} [Fintype V] [Nontrivial V]
    {D : Digraph V} (hD : D.IsAcyclic) (hconn : D.toSimpleGraphInclusive.Connected)
    {measured : Set V} :
    IsNetworkIdentifiableZeroICConstInput D hD IsPureNonlinearAnalytic measured ↔
      ∀ s : V, D.IsSink s → s ∈ measured := by
  refine ⟨fun hid ↦ ?_, isNetworkIdentifiableZeroICConstInput_of_isAcyclic hD⟩
  by_contra hnot; push Not at hnot; obtain ⟨s, hs, hsm⟩ := hnot
  exact not_isNetworkIdentifiableZeroICConstInput_of_unmeasured_sink hD hconn
    (fun _ hg ↦ hg.const_smul (by norm_num : (2 : ℝ) ≠ 0)) hs hsm (isValidEdgeFamily_sq D) hid

/-- **DAG identifiability (`\label{prop:DAGs}`, multi-IC zero-input characterization)**: a
nontrivial weakly connected finite DAG is identifiable in `IsPureNonlinearAnalytic` from multiple
initial conditions and zero excitations if and only if all sinks are measured. -/
theorem isNetworkIdentifiableMultiICZeroInput_isAcyclic_iff {V : Type*} [Fintype V] [Nontrivial V]
    {D : Digraph V} (hD : D.IsAcyclic) (hconn : D.toSimpleGraphInclusive.Connected)
    {measured : Set V} :
    IsNetworkIdentifiableMultiICZeroInput D hD IsPureNonlinearAnalytic measured ↔
      ∀ s : V, D.IsSink s → s ∈ measured := by
  refine ⟨fun hid ↦ ?_, isNetworkIdentifiableMultiICZeroInput_of_isAcyclic hD⟩
  by_contra hnot; push Not at hnot; obtain ⟨s, hs, hsm⟩ := hnot
  exact not_isNetworkIdentifiableMultiICZeroInput_of_unmeasured_sink hD hconn
    (fun _ hg ↦ hg.const_smul (by norm_num : (2 : ℝ) ≠ 0)) hs hsm (isValidEdgeFamily_sq D) hid

/-- **DAG identifiability (`\label{prop:DAGs}`, full characterization)**: a nontrivial weakly
connected finite DAG is identifiable in `IsPureNonlinearAnalytic` if and only if all sinks are
measured. -/
theorem isNetworkIdentifiable_isAcyclic_iff {V : Type*} [Fintype V] [Nontrivial V]
    {D : Digraph V} (hD : D.IsAcyclic) (hconn : D.toSimpleGraphInclusive.Connected)
    {measured : Set V} :
    IsNetworkIdentifiable D hD IsPureNonlinearAnalytic measured ↔
      ∀ s : V, D.IsSink s → s ∈ measured := by
  refine ⟨fun hid ↦ ?_, isNetworkIdentifiable_of_isAcyclic hD⟩
  by_contra hnot; push Not at hnot; obtain ⟨s, hs, hsm⟩ := hnot
  exact not_isNetworkIdentifiable_of_unmeasured_sink hD hconn
    (fun _ hg ↦ hg.const_smul (by norm_num : (2 : ℝ) ≠ 0)) hs hsm (isValidEdgeFamily_sq D) hid

end DagIdentifiability

section DiamondNumericalExample

/-- Concrete edge-function family `\eqref{eq:DAG_numex}` on `diamondDigraph`:
`f 1 0 x = -1.25 * x - 0.6 * x ^ 3 + 0.2 * x ^ 4 + Real.sin (10 * x)`,
`f 2 0 x = 1.3 * x ^ 2 - 0.6 * x ^ 3 + Real.sin (5 * x)`,
`f 3 1 x = x - 1.25 * x ^ 2`, and `f 3 2 x = 1.3 * x ^ 2 - 0.6 * x ^ 3`. -/
noncomputable def ex2Edges : Fin 4 → Fin 4 → ℝ → ℝ :=
  diamondEdges
    (fun x ↦ -1.25 * x - 0.6 * x ^ 3 + 0.2 * x ^ 4 + Real.sin (10 * x))
    (fun x ↦ 1.3 * x ^ 2 - 0.6 * x ^ 3 + Real.sin (5 * x))
    (fun x ↦ x - 1.25 * x ^ 2)
    (fun x ↦ 1.3 * x ^ 2 - 0.6 * x ^ 3)

/-- Definitional unfolding of `ex2Edges`. -/
lemma ex2Edges_def : ex2Edges = diamondEdges
    (fun x ↦ -1.25 * x - 0.6 * x ^ 3 + 0.2 * x ^ 4 + Real.sin (10 * x))
    (fun x ↦ 1.3 * x ^ 2 - 0.6 * x ^ 3 + Real.sin (5 * x))
    (fun x ↦ x - 1.25 * x ^ 2) (fun x ↦ 1.3 * x ^ 2 - 0.6 * x ^ 3) := rfl

@[simp] theorem ex2Edges_one_zero :
    ex2Edges 1 0 = fun x ↦ -1.25 * x - 0.6 * x ^ 3 + 0.2 * x ^ 4 + Real.sin (10 * x) :=
  diamondEdges_one_zero _ _ _ _

@[simp] theorem ex2Edges_two_zero :
    ex2Edges 2 0 = fun x ↦ 1.3 * x ^ 2 - 0.6 * x ^ 3 + Real.sin (5 * x) :=
  diamondEdges_two_zero _ _ _ _

@[simp] theorem ex2Edges_three_one : ex2Edges 3 1 = fun x ↦ x - 1.25 * x ^ 2 :=
  diamondEdges_three_one _ _ _ _

@[simp] theorem ex2Edges_three_two : ex2Edges 3 2 = fun x ↦ 1.3 * x ^ 2 - 0.6 * x ^ 3 :=
  diamondEdges_three_two _ _ _ _

private theorem hasDerivAt_const_mul_sin_mul (a c x : ℝ) :
    HasDerivAt (fun z ↦ a * Real.sin (c * z)) (a * c * Real.cos (c * x)) x :=
  ((((Real.hasDerivAt_sin (c * x)).comp x
    ((hasDerivAt_id x).const_mul c)).const_mul a).congr_of_eventuallyEq
    (.of_forall fun z ↦ by simp)).congr_deriv (by ring)

private theorem hasDerivAt_const_mul_cos_mul (a c x : ℝ) :
    HasDerivAt (fun z ↦ a * Real.cos (c * z)) (-(a * c) * Real.sin (c * x)) x :=
  ((((Real.hasDerivAt_cos (c * x)).comp x
    ((hasDerivAt_id x).const_mul c)).const_mul a).congr_of_eventuallyEq
    (.of_forall fun z ↦ by simp)).congr_deriv (by ring)

/-- `ex2Edges` is a valid `IsPureNonlinearAnalytic` edge family on `diamondDigraph`. -/
theorem isValidEdgeFamily_ex2Edges :
    IsValidEdgeFamily diamondDigraph IsPureNonlinearAnalytic ex2Edges := by
  have hf10_za : IsZeroAnalytic
      (fun x : ℝ ↦ -1.25 * x - 0.6 * x ^ 3 + 0.2 * x ^ 4 + Real.sin (10 * x)) :=
    (((isZeroAnalytic_id.const_mul (-1.25)).sub ((isZeroAnalytic_pow_succ 2).const_mul 0.6)).add
      ((isZeroAnalytic_pow_succ 3).const_mul 0.2)).add
      (isZeroAnalytic_sin.comp (isZeroAnalytic_id.const_mul 10))
  have hf10 : IsPureNonlinearAnalytic (ex2Edges 1 0) := by
    rw [ex2Edges_one_zero]
    refine isPureNonlinearAnalytic_of_iteratedDeriv_three_ne_zero hf10_za
      (f₁ := fun x ↦ -1.25 - 1.8 * x ^ 2 + 0.8 * x ^ 3 + 10 * Real.cos (10 * x))
      (f₂ := fun x ↦ -3.6 * x + 2.4 * x ^ 2 - 100 * Real.sin (10 * x))
      (f₃ := fun x ↦ -3.6 + 4.8 * x - 1000 * Real.cos (10 * x))
      (fun x ↦ (((((hasDerivAt_id x).const_mul (-1.25)).fun_sub
        ((hasDerivAt_pow 3 x).const_mul 0.6)).fun_add
        ((hasDerivAt_pow 4 x).const_mul 0.2)).fun_add
        (hasDerivAt_const_mul_sin_mul 1 10 x)).congr_of_eventuallyEq
        (.of_forall fun z ↦ by simp) |>.congr_deriv (by ring))
      (fun x ↦ (((((hasDerivAt_const x (-1.25)).fun_sub
        ((hasDerivAt_pow 2 x).const_mul 1.8)).fun_add
        ((hasDerivAt_pow 3 x).const_mul 0.8)).fun_add
        (hasDerivAt_const_mul_cos_mul 10 10 x))).congr_deriv (by ring))
      (fun x ↦ ((((hasDerivAt_id x).const_mul (-3.6)).fun_add
        ((hasDerivAt_pow 2 x).const_mul 2.4)).fun_sub
        (hasDerivAt_const_mul_sin_mul 100 10 x)).congr_deriv (by ring))
      (by norm_num)
  have hf20_za : IsZeroAnalytic
      (fun x : ℝ ↦ 1.3 * x ^ 2 - 0.6 * x ^ 3 + Real.sin (5 * x)) :=
    (((isZeroAnalytic_pow_succ 1).const_mul 1.3).sub
      ((isZeroAnalytic_pow_succ 2).const_mul 0.6)).add
      (isZeroAnalytic_sin.comp (isZeroAnalytic_id.const_mul 5))
  have hf20 : IsPureNonlinearAnalytic (ex2Edges 2 0) := by
    rw [ex2Edges_two_zero]
    refine isPureNonlinearAnalytic_of_iteratedDeriv_two_ne_zero hf20_za
      (f₁ := fun x ↦ 2.6 * x - 1.8 * x ^ 2 + 5 * Real.cos (5 * x))
      (f₂ := fun x ↦ 2.6 - 3.6 * x - 25 * Real.sin (5 * x))
      (fun x ↦ ((((hasDerivAt_pow 2 x).const_mul 1.3).fun_sub
        ((hasDerivAt_pow 3 x).const_mul 0.6)).fun_add
        (hasDerivAt_const_mul_sin_mul 1 5 x)).congr_of_eventuallyEq
        (.of_forall fun z ↦ by simp) |>.congr_deriv (by ring))
      (fun x ↦ ((((hasDerivAt_id x).const_mul 2.6).fun_sub
        ((hasDerivAt_pow 2 x).const_mul 1.8)).fun_add
        (hasDerivAt_const_mul_cos_mul 5 5 x)).congr_deriv (by ring))
      (by norm_num)
  have hf31_za : IsZeroAnalytic (fun x : ℝ ↦ x - 1.25 * x ^ 2) :=
    isZeroAnalytic_id.sub ((isZeroAnalytic_pow_succ 1).const_mul 1.25)
  have hf31 : IsPureNonlinearAnalytic (ex2Edges 3 1) := by
    rw [ex2Edges_three_one]
    refine isPureNonlinearAnalytic_of_iteratedDeriv_two_ne_zero hf31_za
      (f₁ := fun x ↦ 1 - 2.5 * x) (f₂ := fun _ ↦ -2.5)
      (fun x ↦ ((hasDerivAt_id x).fun_sub ((hasDerivAt_pow 2 x).const_mul 1.25)).congr_deriv
        (by ring))
      (fun x ↦ ((hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id x).const_mul 2.5)).congr_deriv
        (by ring))
      (by norm_num)
  have hf32_za : IsZeroAnalytic (fun x : ℝ ↦ 1.3 * x ^ 2 - 0.6 * x ^ 3) :=
    ((isZeroAnalytic_pow_succ 1).const_mul 1.3).sub ((isZeroAnalytic_pow_succ 2).const_mul 0.6)
  have hf32 : IsPureNonlinearAnalytic (ex2Edges 3 2) := by
    rw [ex2Edges_three_two]
    refine isPureNonlinearAnalytic_of_iteratedDeriv_two_ne_zero hf32_za
      (f₁ := fun x ↦ 2.6 * x - 1.8 * x ^ 2) (f₂ := fun x ↦ 2.6 - 3.6 * x)
      (fun x ↦ (((hasDerivAt_pow 2 x).const_mul 1.3).fun_sub
        ((hasDerivAt_pow 3 x).const_mul 0.6)).congr_deriv (by ring))
      (fun x ↦ (((hasDerivAt_id x).const_mul 2.6).fun_sub
        ((hasDerivAt_pow 2 x).const_mul 1.8)).congr_deriv (by ring))
      (by norm_num)
  rw [ex2Edges_def]; rw [ex2Edges_one_zero] at hf10; rw [ex2Edges_two_zero] at hf20
  rw [ex2Edges_three_one] at hf31; rw [ex2Edges_three_two] at hf32
  exact isValidEdgeFamily_diamondEdges_iff.mpr
    ⟨⟨hf10, hf10.ne_zero⟩, ⟨hf20, hf20.ne_zero⟩, ⟨hf31, hf31.ne_zero⟩, ⟨hf32, hf32.ne_zero⟩⟩

/-- Measuring sink `{3}` identifies `diamondDigraph` in `IsPureNonlinearAnalytic` under zero ICs
and constant excitations. -/
theorem isNetworkIdentifiableZeroICConstInput_diamondDigraph_three :
    IsNetworkIdentifiableZeroICConstInput diamondDigraph isAcyclic_diamondDigraph
      IsPureNonlinearAnalytic {3} :=
  isNetworkIdentifiableZeroICConstInput_of_isAcyclic isAcyclic_diamondDigraph
    fun _ hs ↦ Set.mem_singleton_iff.mpr (isSink_diamondDigraph_iff.mp hs)

/-- Measuring sink `{3}` identifies `diamondDigraph` in `IsPureNonlinearAnalytic` under multiple
ICs and zero excitations. -/
theorem isNetworkIdentifiableMultiICZeroInput_diamondDigraph_three :
    IsNetworkIdentifiableMultiICZeroInput diamondDigraph isAcyclic_diamondDigraph
      IsPureNonlinearAnalytic {3} :=
  isNetworkIdentifiableMultiICZeroInput_of_isAcyclic isAcyclic_diamondDigraph
    fun _ hs ↦ Set.mem_singleton_iff.mpr (isSink_diamondDigraph_iff.mp hs)

/-- Measuring sink `{3}` identifies `diamondDigraph` in `IsPureNonlinearAnalytic`. -/
theorem isNetworkIdentifiable_diamondDigraph_three :
    IsNetworkIdentifiable diamondDigraph isAcyclic_diamondDigraph IsPureNonlinearAnalytic {3} :=
  isNetworkIdentifiable_of_isAcyclic isAcyclic_diamondDigraph
    fun _ hs ↦ Set.mem_singleton_iff.mpr (isSink_diamondDigraph_iff.mp hs)

/-- Any `IsPureNonlinearAnalytic` edge family on `diamondDigraph` matching `ex2Edges` at sink `3`
agrees with `ex2Edges` on every arc. -/
theorem ex2Edges_eq_of_measuredTrajectoriesEq_three {f' : Fin 4 → Fin 4 → ℝ → ℝ}
    (hf' : IsValidEdgeFamily diamondDigraph IsPureNonlinearAnalytic f')
    (hmeas : MeasuredTrajectoriesEq diamondDigraph isAcyclic_diamondDigraph {3} ex2Edges f') :
    ∀ i j : Fin 4, diamondDigraph.Adj j i → ex2Edges i j = f' i j :=
  isNetworkIdentifiable_diamondDigraph_three ex2Edges f' isValidEdgeFamily_ex2Edges hf' hmeas

/-- Measuring only `{0, 1, 2}` leaves sink `3` unmeasured, so `diamondDigraph` is not
identifiable in `IsPureNonlinearAnalytic` (witnessed by `ex2Edges`). -/
theorem not_isNetworkIdentifiable_diamondDigraph_zero_one_two :
    ¬ IsNetworkIdentifiable diamondDigraph isAcyclic_diamondDigraph
      IsPureNonlinearAnalytic {0, 1, 2} :=
  not_isNetworkIdentifiable_of_unmeasured_sink isAcyclic_diamondDigraph connected_diamondDigraph
    (fun _ hg ↦ hg.const_smul (by norm_num : (2 : ℝ) ≠ 0))
    (isSink_diamondDigraph_iff.mpr rfl) (by decide) isValidEdgeFamily_ex2Edges

/-- Measuring only `{0, 1, 2}` does not identify `diamondDigraph` in `IsPureNonlinearAnalytic`
under zero ICs and constant excitations. -/
theorem not_isNetworkIdentifiableZeroICConstInput_diamondDigraph_zero_one_two :
    ¬ IsNetworkIdentifiableZeroICConstInput diamondDigraph isAcyclic_diamondDigraph
      IsPureNonlinearAnalytic {0, 1, 2} :=
  not_isNetworkIdentifiableZeroICConstInput_of_unmeasured_sink isAcyclic_diamondDigraph
    connected_diamondDigraph (fun _ hg ↦ hg.const_smul (by norm_num : (2 : ℝ) ≠ 0))
    (isSink_diamondDigraph_iff.mpr rfl) (by decide) isValidEdgeFamily_ex2Edges

/-- Measuring only `{0, 1, 2}` does not identify `diamondDigraph` in `IsPureNonlinearAnalytic`
under multiple ICs and zero excitations. -/
theorem not_isNetworkIdentifiableMultiICZeroInput_diamondDigraph_zero_one_two :
    ¬ IsNetworkIdentifiableMultiICZeroInput diamondDigraph isAcyclic_diamondDigraph
      IsPureNonlinearAnalytic {0, 1, 2} :=
  not_isNetworkIdentifiableMultiICZeroInput_of_unmeasured_sink isAcyclic_diamondDigraph
    connected_diamondDigraph (fun _ hg ↦ hg.const_smul (by norm_num : (2 : ℝ) ≠ 0))
    (isSink_diamondDigraph_iff.mpr rfl) (by decide) isValidEdgeFamily_ex2Edges

end DiamondNumericalExample

end Papers.arxiv_2603_03943
