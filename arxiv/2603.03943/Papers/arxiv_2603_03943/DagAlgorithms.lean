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

public import Papers.arxiv_2603_03943.DagsIdentifiability
public import Papers.arxiv_2603_03943.DictionaryRegression

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Continuous-Time Identification Algorithms for Directed Acyclic Networks

This module formalizes the continuous-time identification algorithms for directed acyclic graphs
(DAGs) and the concrete 4-node DAG numerical benchmark from
`main.tex` (`arXiv:2603.03943`, Section `\label{sec:Algorithm_DAG}`,
Algorithm `\label{alg:bridge_graph}`, and Section 5.3.2):

1. **Second-order trajectory derivative calculus and 3-node triangle DAG**: general second-order
derivative formulas at `t = 0` under
   constant and zero excitations, `triangleDigraph`, first-order zero-initial-condition edge
   isolation (`triangleDigraph_deriv_two_zero`), and second-order edge isolation
   (`triangleDigraph_iteratedDeriv_two_constInput`, `triangleDigraph_iteratedDeriv_two_zero`).
2. **4-node diamond/bridge DAG** (`\eqref{eq:DAG_4nodes}`–`\eqref{eq:reg_DAG}`):
   `diamondDigraph_deriv_three_zero` (with single-branch isolation) and
   `diamondDigraph_iteratedDeriv_two_three_zero` (`\eqref{eq:x4_ddot_Bridge}`).
3. **General `(m + 2)`-node parallel-bridge DAG and Algorithm `\label{alg:bridge_graph}`**:
   `parallelBridgeDigraph`, Step 1 derivative formula `parallelBridge_deriv_last_zero` and branch
   isolation, Step 2 derivative formula `parallelBridge_iteratedDeriv_two_last_zero`, the weighted
   regression matrix `bridgeDesignMatrix`, exact sum-of-squares equivalence
   `norm_sq_bridgeDesignMatrix_sub` and `isLeastSquaresSol_bridgeDesignMatrix_iff`, unique joint
   recovery `eq_of_isLeastSquaresSol_bridgeDesignMatrix`, product-experiment full-column-rank
   criterion `bridgeDesignMatrix_mulVecLin_injective_of_product`, and end-to-end Step 2 recovery
   `parallelBridge_step2_joint_recovery`.
4. **Bridge-plus-chord DAG and equal-length parallel chains**: `bridgeChordDigraph` showing the
direct source-to-sink
   chord drops out of the second derivative at `t = 0` under `u = 0`
   (`bridgeChord_iteratedDeriv_two_three_zero`), and `parallelChainsDigraph` on
   `Fin (m * (d + 1) + 2)` with the `(d + 2)`-th derivative perturbation identity
   `parallelChains_iteratedDeriv_diff` and joint source-edge recovery
   `parallelChains_source_joint_recovery`.
5. **Numerical Example 2** (`\eqref{eq:DAG_numex}`, Section 5.3.2): polynomial and trigonometric
   dictionary representations of `ex2Edges` (`ex2AugmentedDict`, `ex2CoeffsThreeOne`,
   `ex2CoeffsThreeTwo`, `ex2CoeffsOneZero`, `ex2CoeffsTwoZero`), full column rank at exact sample
   nodes (`ex2AugmentedDict_mulVecLin_injective`), and exact least-squares recovery of all four
   edge coefficient vectors (`ex2_step1_recovery`, `ex2_step2_joint_recovery`).

## Main declarations

- `Papers.arxiv_2603_03943.triangleDigraph`,
  `Papers.arxiv_2603_03943.isAcyclic_triangleDigraph`,
  `Papers.arxiv_2603_03943.triangleDigraph_deriv_two_zero`,
  `Papers.arxiv_2603_03943.triangleDigraph_iteratedDeriv_two_constInput`,
  `Papers.arxiv_2603_03943.triangleDigraph_iteratedDeriv_two_zero`
- `Papers.arxiv_2603_03943.diamondDigraph_deriv_three_zero`,
  `Papers.arxiv_2603_03943.diamondDigraph_iteratedDeriv_two_three_zero`
- `Papers.arxiv_2603_03943.parallelBridgeDigraph`,
  `Papers.arxiv_2603_03943.isAcyclic_parallelBridgeDigraph`,
  `Papers.arxiv_2603_03943.parallelBridge_deriv_last_zero`,
  `Papers.arxiv_2603_03943.parallelBridge_iteratedDeriv_two_last_zero`,
  `Papers.arxiv_2603_03943.bridgeDesignMatrix`,
  `Papers.arxiv_2603_03943.norm_sq_bridgeDesignMatrix_sub`,
  `Papers.arxiv_2603_03943.isLeastSquaresSol_bridgeDesignMatrix_true`,
  `Papers.arxiv_2603_03943.eq_of_isLeastSquaresSol_bridgeDesignMatrix`,
  `Papers.arxiv_2603_03943.bridgeDesignMatrix_mulVecLin_injective_of_product`,
  `Papers.arxiv_2603_03943.parallelBridge_step2_joint_recovery`
- `Papers.arxiv_2603_03943.bridgeChordDigraph`,
  `Papers.arxiv_2603_03943.isAcyclic_bridgeChordDigraph`,
  `Papers.arxiv_2603_03943.bridgeChord_deriv_three_zero`,
  `Papers.arxiv_2603_03943.bridgeChord_iteratedDeriv_two_three_zero`
- `Papers.arxiv_2603_03943.chainNode`, `Papers.arxiv_2603_03943.chainStart`,
  `Papers.arxiv_2603_03943.parallelChainsDigraph`,
  `Papers.arxiv_2603_03943.isAcyclic_parallelChainsDigraph`,
  `Papers.arxiv_2603_03943.eraseSourceEdges`,
  `Papers.arxiv_2603_03943.chainDownstreamDerivProd`,
  `Papers.arxiv_2603_03943.parallelChains_iteratedDeriv_diff`,
  `Papers.arxiv_2603_03943.parallelChains_source_joint_recovery`
- `Papers.arxiv_2603_03943.ex2AugmentedDict`, `Papers.arxiv_2603_03943.ex2CoeffsThreeOne`,
  `Papers.arxiv_2603_03943.ex2CoeffsThreeTwo`, `Papers.arxiv_2603_03943.ex2CoeffsOneZero`,
  `Papers.arxiv_2603_03943.ex2CoeffsTwoZero`, `Papers.arxiv_2603_03943.ex2SamplePts`,
  `Papers.arxiv_2603_03943.ex2AugmentedDict_mulVecLin_injective`,
  `Papers.arxiv_2603_03943.ex2_step1_recovery`,
  `Papers.arxiv_2603_03943.ex2Step2_bridgeDesignMatrix_mulVecLin_injective`,
  `Papers.arxiv_2603_03943.ex2_step2_joint_recovery`

## Source correspondence

- `main.tex` (`arXiv:2603.03943`):
  - Section `\label{sec:Algorithm_DAG}`, Figure `\label{fig:triangle_graph}` (ll. 656–680):
    `triangleDigraph`, `triangleDigraph_deriv_two_zero`,
    `triangleDigraph_iteratedDeriv_two_constInput`, `triangleDigraph_iteratedDeriv_two_zero`.
  - Section `\label{sec:Algorithm_DAG}`, `\eqref{eq:DAG_4nodes}`–`\eqref{eq:reg_DAG}`
    (ll. 686–743): `diamondDigraph_deriv_three_zero`, `diamondDigraph_iteratedDeriv_two_three_zero`.
  - Section `\label{sec:Algorithm_DAG}`, Algorithm `\label{alg:bridge_graph}` (ll. 744–775):
    `parallelBridgeDigraph`, `parallelBridge_deriv_last_zero`,
    `parallelBridge_iteratedDeriv_two_last_zero`, `bridgeDesignMatrix`,
    `norm_sq_bridgeDesignMatrix_sub`, `isLeastSquaresSol_bridgeDesignMatrix_true`,
    `eq_of_isLeastSquaresSol_bridgeDesignMatrix`, `parallelBridge_step2_joint_recovery`.
  - Section `\label{sec:Algorithm_DAG}` equal-length parallel chains & Figure
    `\label{fig:bridge_graph_additional}` (ll. 778–802): `bridgeChordDigraph`,
    `bridgeChord_deriv_three_zero`, `bridgeChord_iteratedDeriv_two_three_zero`,
    `parallelChainsDigraph`, `parallelChains_iteratedDeriv_diff`,
    `parallelChains_source_joint_recovery`.
  - Section 5.3.2, `\eqref{eq:DAG_numex}` (ll. 840–855): `ex2AugmentedDict`, `ex2CoeffsThreeOne`,
    `ex2CoeffsThreeTwo`, `ex2CoeffsOneZero`, `ex2CoeffsTwoZero`, `ex2SamplePts`,
    `ex2AugmentedDict_mulVecLin_injective`, `ex2_step1_recovery`, `ex2_step2_joint_recovery`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_03943

open Matrix
open scoped ComplexOrder ContDiff

private theorem isAcyclic_of_val_lt_of_adj {N : ℕ} {D : Digraph (Fin N)}
    (hadj : ∀ {a b : Fin N}, D.Adj a b → (a : ℕ) < (b : ℕ)) : D.IsAcyclic := by
  intro v hv
  have hlt : ∀ {a b : Fin N}, Relation.TransGen D.Adj a b → (a : ℕ) < (b : ℕ) := by
    intro a b hab
    induction hab with
    | single h1 => exact hadj h1
    | tail _ h2 ih => exact lt_trans ih (hadj h2)
  exact Nat.lt_irrefl (v : ℕ) (hlt hv)

section SecondOrderTrajectoryCalculus

/-- Second time derivative of `networkTrajectory` at `t = 0` under smooth edge functions and
constant excitation `u_c`. -/
theorem iteratedDeriv_two_networkTrajectory_constInput_zero {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsAcyclic) {f : V → V → ℝ → ℝ}
    (hf : ∀ a b, D.Adj b a → ContDiff ℝ (⊤ : ℕ∞) (f a b)) (x₀ u_c : V → ℝ) (i : V) :
    iteratedDeriv 2 (networkTrajectory D hD f x₀ (fun _ ↦ u_c) i) 0 =
      ∑ j ∈ inNeighborFinset D i,
        deriv (f i j) (x₀ j) * (∑ k ∈ inNeighborFinset D j, f j k (x₀ k) + u_c j) := by
  have hfc : ∀ a b, D.Adj b a → Continuous (f a b) := fun a b hab ↦ (hf a b hab).continuous
  have hderiv_i : deriv (networkTrajectory D hD f x₀ (fun _ ↦ u_c) i) = fun t ↦
      (∑ j ∈ inNeighborFinset D i,
        f i j (networkTrajectory D hD f x₀ (fun _ ↦ u_c) j t)) + u_c i := by
    ext t; exact (hasDerivAt_networkTrajectory hD hfc x₀ continuous_const i t).deriv
  have hsum : HasDerivAt
      (fun t ↦ (∑ j ∈ inNeighborFinset D i,
        f i j (networkTrajectory D hD f x₀ (fun _ ↦ u_c) j t)) + u_c i)
      (∑ j ∈ inNeighborFinset D i,
        deriv (f i j) (x₀ j) * (∑ k ∈ inNeighborFinset D j, f j k (x₀ k) + u_c j)) 0 := by
    have hinner : HasDerivAt
        (fun t ↦ ∑ j ∈ inNeighborFinset D i,
          f i j (networkTrajectory D hD f x₀ (fun _ ↦ u_c) j t))
        (∑ j ∈ inNeighborFinset D i,
          deriv (f i j) (x₀ j) * (∑ k ∈ inNeighborFinset D j, f j k (x₀ k) + u_c j)) 0 := by
      refine HasDerivAt.fun_sum fun j hj ↦ ?_
      have hji : D.Adj j i := mem_inNeighborFinset_iff.mp hj
      have hdiff_f : DifferentiableAt ℝ (f i j) (x₀ j) :=
        (hf i j hji).differentiable (by simp) (x₀ j)
      have hhd_f : HasDerivAt (f i j) (deriv (f i j) (x₀ j))
          (networkTrajectory D hD f x₀ (fun _ ↦ u_c) j 0) := by
        rw [networkTrajectory_zero]; exact hdiff_f.hasDerivAt
      have hhd_j : HasDerivAt (networkTrajectory D hD f x₀ (fun _ ↦ u_c) j)
          (∑ k ∈ inNeighborFinset D j, f j k (x₀ k) + u_c j) 0 := by
        have h := hasDerivAt_networkTrajectory hD hfc x₀ (u := fun _ ↦ u_c) continuous_const j 0
        simpa only [networkTrajectory_zero] using h
      exact (hhd_f.comp 0 hhd_j).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
    exact (hinner.fun_add (hasDerivAt_const 0 (u_c i))).congr_deriv (add_zero _)
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hderiv_i]
  exact hsum.deriv

/-- Second time derivative of `networkTrajectory` at `t = 0` under smooth edge functions and zero
excitation `u = 0`. -/
theorem iteratedDeriv_two_networkTrajectory_zeroInput_zero {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsAcyclic) {f : V → V → ℝ → ℝ}
    (hf : ∀ a b, D.Adj b a → ContDiff ℝ (⊤ : ℕ∞) (f a b)) (x₀ : V → ℝ) (i : V) :
    iteratedDeriv 2 (networkTrajectory D hD f x₀ 0 i) 0 =
      ∑ j ∈ inNeighborFinset D i,
        deriv (f i j) (x₀ j) * ∑ k ∈ inNeighborFinset D j, f j k (x₀ k) := by
  have h := iteratedDeriv_two_networkTrajectory_constInput_zero hD hf x₀ 0 i
  rw [show (fun _ : ℝ ↦ (0 : V → ℝ)) = 0 from rfl] at h
  simpa only [Pi.zero_apply, add_zero] using h

end SecondOrderTrajectoryCalculus

section TriangleDag

/-- The 3-node triangle DAG on `Fin 3` with arcs `0 → 1`, `1 → 2`, and `0 → 2`. -/
def triangleDigraph : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 2)

lemma triangleDigraph_def :
    triangleDigraph = ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 2)⟩ := rfl

@[simp, grind =]
theorem triangleDigraph_adj (u v : Fin 3) : triangleDigraph.Adj u v ↔
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 2) := .rfl

/-- `triangleDigraph` is directed-acyclic. -/
theorem isAcyclic_triangleDigraph : triangleDigraph.IsAcyclic :=
  isAcyclic_of_val_lt_of_adj fun {a b} h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- Vertex `0` has no in-neighbors in `triangleDigraph`. -/
theorem inNeighborFinset_triangleDigraph_zero : inNeighborFinset triangleDigraph 0 = ∅ := by
  ext u; simp only [mem_inNeighborFinset_iff, triangleDigraph_adj, Finset.notMem_empty, iff_false]
  fin_cases u <;> decide

/-- Vertex `1` has unique in-neighbor `0` in `triangleDigraph`. -/
theorem inNeighborFinset_triangleDigraph_one : inNeighborFinset triangleDigraph 1 = {0} := by
  ext u; simp only [mem_inNeighborFinset_iff, triangleDigraph_adj, Finset.mem_singleton]
  fin_cases u <;> decide

/-- Vertex `2` has in-neighbors `{1, 0}` in `triangleDigraph`. -/
theorem inNeighborFinset_triangleDigraph_two : inNeighborFinset triangleDigraph 2 = {1, 0} := by
  ext u
  simp only [mem_inNeighborFinset_iff, triangleDigraph_adj, Finset.mem_insert, Finset.mem_singleton]
  fin_cases u <;> decide

/-- On `triangleDigraph` under zero excitation, the first derivative of sink `2` at `t = 0` equals
`f 2 1 (x₀ 1) + f 2 0 (x₀ 0)`. -/
theorem triangleDigraph_deriv_two_zero {f : Fin 3 → Fin 3 → ℝ → ℝ}
    (hf : ∀ a b, triangleDigraph.Adj b a → ContDiff ℝ (⊤ : ℕ∞) (f a b)) (x₀ : Fin 3 → ℝ) :
    deriv (networkTrajectory triangleDigraph isAcyclic_triangleDigraph f x₀ 0 2) 0 =
      f 2 1 (x₀ 1) + f 2 0 (x₀ 0) := by
  rw [deriv_networkTrajectory_zeroInput_zero isAcyclic_triangleDigraph hf,
    inNeighborFinset_triangleDigraph_two, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 0)]

/-- Setting `x₀ 0 = 0` when `f 2 0 0 = 0` isolates `f 2 1 (x₀ 1)` in `deriv (x 2) 0` on
`triangleDigraph`. -/
theorem triangleDigraph_deriv_two_zero_of_init_zero_eq_zero {f : Fin 3 → Fin 3 → ℝ → ℝ}
    (hf : ∀ a b, triangleDigraph.Adj b a → ContDiff ℝ (⊤ : ℕ∞) (f a b))
    (hf20 : f 2 0 0 = 0) {x₀ : Fin 3 → ℝ} (hx0 : x₀ 0 = 0) :
    deriv (networkTrajectory triangleDigraph isAcyclic_triangleDigraph f x₀ 0 2) 0 =
      f 2 1 (x₀ 1) := by
  rw [triangleDigraph_deriv_two_zero hf, hx0, hf20, add_zero]

/-- Setting `x₀ 1 = 0` when `f 2 1 0 = 0` isolates `f 2 0 (x₀ 0)` in `deriv (x 2) 0` on
`triangleDigraph`. -/
theorem triangleDigraph_deriv_two_zero_of_init_one_eq_zero {f : Fin 3 → Fin 3 → ℝ → ℝ}
    (hf : ∀ a b, triangleDigraph.Adj b a → ContDiff ℝ (⊤ : ℕ∞) (f a b))
    (hf21 : f 2 1 0 = 0) {x₀ : Fin 3 → ℝ} (hx1 : x₀ 1 = 0) :
    deriv (networkTrajectory triangleDigraph isAcyclic_triangleDigraph f x₀ 0 2) 0 =
      f 2 0 (x₀ 0) := by
  rw [triangleDigraph_deriv_two_zero hf, hx1, hf21, zero_add]

/-- On `triangleDigraph` under constant excitation `u_c`, the second derivative of sink `2` at
`t = 0` equals `deriv (f 2 1) (x₀ 1) * (f 1 0 (x₀ 0) + u_c 1) + deriv (f 2 0) (x₀ 0) * u_c 0`. -/
theorem triangleDigraph_iteratedDeriv_two_constInput {f : Fin 3 → Fin 3 → ℝ → ℝ}
    (hf : ∀ a b, triangleDigraph.Adj b a → ContDiff ℝ (⊤ : ℕ∞) (f a b))
    (x₀ u_c : Fin 3 → ℝ) :
    iteratedDeriv 2
        (networkTrajectory triangleDigraph isAcyclic_triangleDigraph f x₀ (fun _ ↦ u_c) 2) 0 =
      deriv (f 2 1) (x₀ 1) * (f 1 0 (x₀ 0) + u_c 1) + deriv (f 2 0) (x₀ 0) * u_c 0 := by
  rw [iteratedDeriv_two_networkTrajectory_constInput_zero isAcyclic_triangleDigraph hf,
    inNeighborFinset_triangleDigraph_two, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 0),
    inNeighborFinset_triangleDigraph_one, Finset.sum_singleton,
    inNeighborFinset_triangleDigraph_zero, Finset.sum_empty, zero_add]

/-- On `triangleDigraph` under zero excitation `u = 0`, the direct edge `0 → 2` drops out of the
second derivative at `t = 0`, isolating `deriv (f 2 1) (x₀ 1) * f 1 0 (x₀ 0)`. -/
theorem triangleDigraph_iteratedDeriv_two_zero {f : Fin 3 → Fin 3 → ℝ → ℝ}
    (hf : ∀ a b, triangleDigraph.Adj b a → ContDiff ℝ (⊤ : ℕ∞) (f a b)) (x₀ : Fin 3 → ℝ) :
    iteratedDeriv 2 (networkTrajectory triangleDigraph isAcyclic_triangleDigraph f x₀ 0 2) 0 =
      deriv (f 2 1) (x₀ 1) * f 1 0 (x₀ 0) := by
  have h := triangleDigraph_iteratedDeriv_two_constInput hf x₀ 0
  rw [show (fun _ : ℝ ↦ (0 : Fin 3 → ℝ)) = 0 from rfl] at h
  simpa only [Pi.zero_apply, add_zero, mul_zero] using h

end TriangleDag

section DiamondDagAlgorithm

/-- On `diamondDigraph` under zero excitation, the first derivative of sink `3` at `t = 0` equals
`f 3 1 (x₀ 1) + f 3 2 (x₀ 2)`. -/
theorem diamondDigraph_deriv_three_zero {f : Fin 4 → Fin 4 → ℝ → ℝ}
    (hf : ∀ a b, diamondDigraph.Adj b a → ContDiff ℝ (⊤ : ℕ∞) (f a b)) (x₀ : Fin 4 → ℝ) :
    deriv (networkTrajectory diamondDigraph isAcyclic_diamondDigraph f x₀ 0 3) 0 =
      f 3 1 (x₀ 1) + f 3 2 (x₀ 2) := by
  rw [deriv_networkTrajectory_zeroInput_zero isAcyclic_diamondDigraph hf,
    inNeighborFinset_diamondDigraph_three, Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2)]

/-- Setting `x₀ 1 = 0` when `f 3 1 0 = 0` isolates `f 3 2 (x₀ 2)` in `deriv (x 3) 0` on
`diamondDigraph`. -/
theorem diamondDigraph_deriv_three_zero_of_init_one_eq_zero {f : Fin 4 → Fin 4 → ℝ → ℝ}
    (hf : ∀ a b, diamondDigraph.Adj b a → ContDiff ℝ (⊤ : ℕ∞) (f a b))
    (hf31 : f 3 1 0 = 0) {x₀ : Fin 4 → ℝ} (hx1 : x₀ 1 = 0) :
    deriv (networkTrajectory diamondDigraph isAcyclic_diamondDigraph f x₀ 0 3) 0 =
      f 3 2 (x₀ 2) := by
  rw [diamondDigraph_deriv_three_zero hf, hx1, hf31, zero_add]

/-- Setting `x₀ 2 = 0` when `f 3 2 0 = 0` isolates `f 3 1 (x₀ 1)` in `deriv (x 3) 0` on
`diamondDigraph`. -/
theorem diamondDigraph_deriv_three_zero_of_init_two_eq_zero {f : Fin 4 → Fin 4 → ℝ → ℝ}
    (hf : ∀ a b, diamondDigraph.Adj b a → ContDiff ℝ (⊤ : ℕ∞) (f a b))
    (hf32 : f 3 2 0 = 0) {x₀ : Fin 4 → ℝ} (hx2 : x₀ 2 = 0) :
    deriv (networkTrajectory diamondDigraph isAcyclic_diamondDigraph f x₀ 0 3) 0 =
      f 3 1 (x₀ 1) := by
  rw [diamondDigraph_deriv_three_zero hf, hx2, hf32, add_zero]

/-- On `diamondDigraph` under zero excitation, the second derivative of sink `3` at `t = 0` equals
`deriv (f 3 1) (x₀ 1) * f 1 0 (x₀ 0) + deriv (f 3 2) (x₀ 2) * f 2 0 (x₀ 0)`. -/
theorem diamondDigraph_iteratedDeriv_two_three_zero {f : Fin 4 → Fin 4 → ℝ → ℝ}
    (hf : ∀ a b, diamondDigraph.Adj b a → ContDiff ℝ (⊤ : ℕ∞) (f a b)) (x₀ : Fin 4 → ℝ) :
    iteratedDeriv 2 (networkTrajectory diamondDigraph isAcyclic_diamondDigraph f x₀ 0 3) 0 =
      deriv (f 3 1) (x₀ 1) * f 1 0 (x₀ 0) + deriv (f 3 2) (x₀ 2) * f 2 0 (x₀ 0) := by
  rw [iteratedDeriv_two_networkTrajectory_zeroInput_zero isAcyclic_diamondDigraph hf,
    inNeighborFinset_diamondDigraph_three, Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2),
    inNeighborFinset_diamondDigraph_one, Finset.sum_singleton,
    inNeighborFinset_diamondDigraph_two, Finset.sum_singleton]

end DiamondDagAlgorithm

section ParallelBridgeAlgorithm

/-- The `(m + 2)`-node parallel-bridge DAG on `Fin (m + 2)` consisting of `m` parallel directed
paths `0 → r.succ.castSucc → Fin.last (m + 1)` of length `2` (`r : Fin m`). -/
def parallelBridgeDigraph (m : ℕ) : Digraph (Fin (m + 2)) where
  Adj u v := ∃ r : Fin m,
    (u = 0 ∧ v = r.succ.castSucc) ∨ (u = r.succ.castSucc ∧ v = Fin.last (m + 1))

lemma parallelBridgeDigraph_def (m : ℕ) : parallelBridgeDigraph m =
    ⟨fun u v ↦ ∃ r : Fin m,
      (u = 0 ∧ v = r.succ.castSucc) ∨ (u = r.succ.castSucc ∧ v = Fin.last (m + 1))⟩ := rfl

@[simp, grind =]
theorem parallelBridgeDigraph_adj (m : ℕ) (u v : Fin (m + 2)) :
    (parallelBridgeDigraph m).Adj u v ↔
      ∃ r : Fin m,
        (u = 0 ∧ v = r.succ.castSucc) ∨ (u = r.succ.castSucc ∧ v = Fin.last (m + 1)) := .rfl

private theorem parallelBridgeDigraph_lt_of_adj {m : ℕ} {u v : Fin (m + 2)}
    (h : (parallelBridgeDigraph m).Adj u v) : (u : ℕ) < (v : ℕ) := by
  rcases h with ⟨r, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · simp only [Fin.val_zero, Fin.val_castSucc, Fin.val_succ]; omega
  · simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_last]; omega

/-- Every `parallelBridgeDigraph m` is directed-acyclic. -/
theorem isAcyclic_parallelBridgeDigraph (m : ℕ) : (parallelBridgeDigraph m).IsAcyclic :=
  isAcyclic_of_val_lt_of_adj parallelBridgeDigraph_lt_of_adj

/-- Source `0` has no in-neighbors in `parallelBridgeDigraph m`. -/
theorem inNeighborFinset_parallelBridgeDigraph_zero (m : ℕ) :
    inNeighborFinset (parallelBridgeDigraph m) 0 = ∅ := by
  ext u; simp only [mem_inNeighborFinset_iff, Finset.notMem_empty, iff_false]
  intro hu; have hlt := parallelBridgeDigraph_lt_of_adj hu; simp only [Fin.val_zero] at hlt; omega

/-- Each intermediate vertex `r.succ.castSucc` has unique in-neighbor `0` in
`parallelBridgeDigraph m`. -/
theorem inNeighborFinset_parallelBridgeDigraph_mid (m : ℕ) (r : Fin m) :
    inNeighborFinset (parallelBridgeDigraph m) r.succ.castSucc = {0} := by
  ext u; simp only [mem_inNeighborFinset_iff, parallelBridgeDigraph_adj, Finset.mem_singleton]
  refine ⟨?_, fun h ↦ ⟨r, .inl ⟨h, rfl⟩⟩⟩
  rintro ⟨s, ⟨rfl, _⟩ | ⟨_, hlast⟩⟩
  · rfl
  · have hval := congrArg Fin.val hlast
    simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_last] at hval; omega

private theorem succ_castSucc_injective (m : ℕ) :
    Function.Injective (fun r : Fin m ↦ r.succ.castSucc) :=
  fun _ _ h ↦ Fin.succ_injective _ (Fin.castSucc_injective _ h)

/-- Sink `Fin.last (m + 1)` has in-neighbors `{r.succ.castSucc | r : Fin m}` in
`parallelBridgeDigraph m`. -/
theorem inNeighborFinset_parallelBridgeDigraph_last (m : ℕ) :
    inNeighborFinset (parallelBridgeDigraph m) (Fin.last (m + 1)) =
      Finset.univ.image (fun r : Fin m ↦ r.succ.castSucc) := by
  ext u
  rw [mem_inNeighborFinset_iff, parallelBridgeDigraph_adj, Finset.mem_image]
  refine ⟨?_, fun ⟨r, _, hr⟩ ↦ ⟨r, .inr ⟨hr.symm, rfl⟩⟩⟩
  rintro ⟨r, ⟨_, hmid⟩ | ⟨rfl, _⟩⟩
  · have hval := congrArg Fin.val hmid
    simp only [Fin.val_last, Fin.val_castSucc, Fin.val_succ] at hval; omega
  · exact ⟨r, Finset.mem_univ r, rfl⟩

/-- On `parallelBridgeDigraph m` under zero excitation, the first derivative of sink
`Fin.last (m + 1)` at `t = 0` sums `f (Fin.last (m + 1)) r.succ.castSucc (x₀ r.succ.castSucc)`
over `r : Fin m`. -/
theorem parallelBridge_deriv_last_zero {m : ℕ} {f : Fin (m + 2) → Fin (m + 2) → ℝ → ℝ}
    (hf : ∀ a b, (parallelBridgeDigraph m).Adj b a → ContDiff ℝ (⊤ : ℕ∞) (f a b))
    (x₀ : Fin (m + 2) → ℝ) :
    deriv (networkTrajectory (parallelBridgeDigraph m) (isAcyclic_parallelBridgeDigraph m)
      f x₀ 0 (Fin.last (m + 1))) 0 =
      ∑ r : Fin m, f (Fin.last (m + 1)) r.succ.castSucc (x₀ r.succ.castSucc) := by
  rw [deriv_networkTrajectory_zeroInput_zero (isAcyclic_parallelBridgeDigraph m) hf,
    inNeighborFinset_parallelBridgeDigraph_last,
    Finset.sum_image fun a _ b _ h ↦ succ_castSucc_injective m h]

/-- Setting `x₀ s.succ.castSucc = 0` for all intermediate branches `s ≠ r` isolates
`f (Fin.last (m + 1)) r.succ.castSucc (x₀ r.succ.castSucc)` in the sink's first derivative. -/
theorem parallelBridge_deriv_last_zero_single {m : ℕ} {f : Fin (m + 2) → Fin (m + 2) → ℝ → ℝ}
    (hf : ∀ a b, (parallelBridgeDigraph m).Adj b a → ContDiff ℝ (⊤ : ℕ∞) (f a b))
    {x₀ : Fin (m + 2) → ℝ} (r : Fin m)
    (hf0 : ∀ s : Fin m, s ≠ r → f (Fin.last (m + 1)) s.succ.castSucc 0 = 0)
    (hx₀ : ∀ s : Fin m, s ≠ r → x₀ s.succ.castSucc = 0) :
    deriv (networkTrajectory (parallelBridgeDigraph m) (isAcyclic_parallelBridgeDigraph m)
      f x₀ 0 (Fin.last (m + 1))) 0 =
      f (Fin.last (m + 1)) r.succ.castSucc (x₀ r.succ.castSucc) := by
  rw [parallelBridge_deriv_last_zero hf]
  refine Finset.sum_eq_single r (fun s _ hsr ↦ ?_) (fun hr ↦ (hr (Finset.mem_univ r)).elim)
  rw [hx₀ s hsr, hf0 s hsr]

/-- On `parallelBridgeDigraph m` under zero excitation, the second derivative of sink
`Fin.last (m + 1)` at `t = 0` equals
`∑ r : Fin m, deriv (f (Fin.last (m + 1)) r.succ.castSucc) (x₀ r.succ.castSucc) *
f r.succ.castSucc 0 (x₀ 0)`. -/
theorem parallelBridge_iteratedDeriv_two_last_zero {m : ℕ}
    {f : Fin (m + 2) → Fin (m + 2) → ℝ → ℝ}
    (hf : ∀ a b, (parallelBridgeDigraph m).Adj b a → ContDiff ℝ (⊤ : ℕ∞) (f a b))
    (x₀ : Fin (m + 2) → ℝ) :
    iteratedDeriv 2 (networkTrajectory (parallelBridgeDigraph m)
      (isAcyclic_parallelBridgeDigraph m) f x₀ 0 (Fin.last (m + 1))) 0 =
      ∑ r : Fin m, deriv (f (Fin.last (m + 1)) r.succ.castSucc) (x₀ r.succ.castSucc) *
        f r.succ.castSucc 0 (x₀ 0) := by
  rw [iteratedDeriv_two_networkTrajectory_zeroInput_zero (isAcyclic_parallelBridgeDigraph m) hf,
    inNeighborFinset_parallelBridgeDigraph_last,
    Finset.sum_image fun a _ b _ h ↦ succ_castSucc_injective m h]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [inNeighborFinset_parallelBridgeDigraph_mid, Finset.sum_singleton]

/-- Weighted joint regression design matrix of size `K × (m × L)` for `m` parallel upstream edges
sharing a dictionary `φ : Fin L → ℝ → ℝ`, weighted by downstream derivatives `γ k r` at sample
points `pts k`. -/
def bridgeDesignMatrix {K L : ℕ} (m : ℕ) (φ : Fin L → ℝ → ℝ) (γ : Fin K → Fin m → ℝ)
    (pts : Fin K → ℝ) : Matrix (Fin K) (Fin m × Fin L) ℝ :=
  Matrix.of fun k p ↦ γ k p.1 * φ p.2 (pts k)

lemma bridgeDesignMatrix_def {K L : ℕ} (m : ℕ) (φ : Fin L → ℝ → ℝ) (γ : Fin K → Fin m → ℝ)
    (pts : Fin K → ℝ) :
    bridgeDesignMatrix m φ γ pts = Matrix.of fun k p ↦ γ k p.1 * φ p.2 (pts k) := rfl

@[simp, grind =]
theorem bridgeDesignMatrix_apply {K L : ℕ} (m : ℕ) (φ : Fin L → ℝ → ℝ) (γ : Fin K → Fin m → ℝ)
    (pts : Fin K → ℝ) (k : Fin K) (p : Fin m × Fin L) :
    bridgeDesignMatrix m φ γ pts k p = γ k p.1 * φ p.2 (pts k) := rfl

@[simp]
theorem bridgeDesignMatrix_mulVec {K L : ℕ} (m : ℕ) (φ : Fin L → ℝ → ℝ) (γ : Fin K → Fin m → ℝ)
    (pts : Fin K → ℝ) (α : Fin m × Fin L → ℝ) (k : Fin K) :
    ((bridgeDesignMatrix m φ γ pts) *ᵥ α) k =
      ∑ r : Fin m, γ k r * dictComb φ (fun ℓ ↦ α (r, ℓ)) (pts k) := by
  simp only [Matrix.mulVec, dotProduct, bridgeDesignMatrix_apply, Fintype.sum_prod_type,
    dictComb_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Reordering `((bridgeDesignMatrix m φ γ pts) *ᵥ α) k` by dictionary index `ℓ : Fin L` yields
`∑ ℓ : Fin L, (∑ r : Fin m, γ k r * α (r, ℓ)) * φ ℓ (pts k)`. -/
theorem bridgeDesignMatrix_mulVec_eq_sum_dict {K L : ℕ} (m : ℕ) (φ : Fin L → ℝ → ℝ)
    (γ : Fin K → Fin m → ℝ) (pts : Fin K → ℝ) (α : Fin m × Fin L → ℝ) (k : Fin K) :
    ((bridgeDesignMatrix m φ γ pts) *ᵥ α) k =
      ∑ ℓ : Fin L, (∑ r : Fin m, γ k r * α (r, ℓ)) * φ ℓ (pts k) := by
  rw [bridgeDesignMatrix_mulVec]
  simp only [dictComb_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Squared Euclidean residual of `bridgeDesignMatrix m φ γ pts` against measurement vector `y`
equals the finite sum-of-squares objective
`∑ k : Fin K, (y k - ∑ ℓ : Fin L, (∑ r : Fin m, γ k r * α (r, ℓ)) * φ ℓ (pts k)) ^ 2`. -/
theorem norm_sq_bridgeDesignMatrix_sub {K L : ℕ} (m : ℕ) (φ : Fin L → ℝ → ℝ)
    (γ : Fin K → Fin m → ℝ) (pts : Fin K → ℝ) (y : Fin K → ℝ) (α : Fin m × Fin L → ℝ) :
    ‖(bridgeDesignMatrix m φ γ pts).toEuclideanLin (WithLp.toLp 2 α) - WithLp.toLp 2 y‖ ^ 2 =
      ∑ k : Fin K, (y k - ∑ ℓ : Fin L, (∑ r : Fin m, γ k r * α (r, ℓ)) * φ ℓ (pts k)) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PiLp.sub_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
    WithLp.ofLp_toLp, bridgeDesignMatrix_mulVec_eq_sum_dict, Real.norm_eq_abs, sq_abs]
  ring

/-- Variational characterization of `Matrix.IsLeastSquaresSol` for `bridgeDesignMatrix` via the
joint sum-of-squares regression objective. -/
theorem isLeastSquaresSol_bridgeDesignMatrix_iff {K L : ℕ} (m : ℕ) (φ : Fin L → ℝ → ℝ)
    (γ : Fin K → Fin m → ℝ) (pts : Fin K → ℝ) (y : Fin K → ℝ) (α : Fin m × Fin L → ℝ) :
    (bridgeDesignMatrix m φ γ pts).IsLeastSquaresSol (WithLp.toLp 2 y) (WithLp.toLp 2 α) ↔
      ∀ β : Fin m × Fin L → ℝ,
        ∑ k : Fin K, (y k - ∑ ℓ : Fin L, (∑ r : Fin m, γ k r * α (r, ℓ)) * φ ℓ (pts k)) ^ 2 ≤
          ∑ k : Fin K, (y k - ∑ ℓ : Fin L, (∑ r : Fin m, γ k r * β (r, ℓ)) * φ ℓ (pts k)) ^ 2 := by
  rw [Matrix.isLeastSquaresSol_iff]
  refine ⟨fun h β ↦ ?_, fun h β ↦ ?_⟩
  · have hsq := pow_le_pow_left₀ (norm_nonneg _) (h (WithLp.toLp 2 β)) 2
    rwa [norm_sq_bridgeDesignMatrix_sub, norm_sq_bridgeDesignMatrix_sub] at hsq
  · refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_bridgeDesignMatrix_sub, ← (WithLp.toLp_ofLp (p := 2) β),
      norm_sq_bridgeDesignMatrix_sub]
    exact h β.ofLp

/-- Under exact measurements `y k = ∑ r : Fin m, γ k r * dictComb φ (fun ℓ ↦ α (r, ℓ)) (pts k)`,
`WithLp.toLp 2 α` is a Euclidean least-squares solution for `bridgeDesignMatrix m φ γ pts`. -/
theorem isLeastSquaresSol_bridgeDesignMatrix_true {K L : ℕ} (m : ℕ) (φ : Fin L → ℝ → ℝ)
    (γ : Fin K → Fin m → ℝ) (pts : Fin K → ℝ) (y : Fin K → ℝ) (α : Fin m × Fin L → ℝ)
    (hy : ∀ k : Fin K, y k = ∑ r : Fin m, γ k r * dictComb φ (fun ℓ ↦ α (r, ℓ)) (pts k)) :
    (bridgeDesignMatrix m φ γ pts).IsLeastSquaresSol (WithLp.toLp 2 y) (WithLp.toLp 2 α) := by
  refine Matrix.isLeastSquaresSol_of_toEuclideanLin_eq ?_
  ext k; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, hy k]

/-- If `(bridgeDesignMatrix m φ γ pts).mulVecLin` is injective and `y` matches the weighted
dictionary combination of `α_true`, then every Euclidean least-squares minimizer recovers
`α_true` uniquely. -/
theorem eq_of_isLeastSquaresSol_bridgeDesignMatrix {K L m : ℕ} (φ : Fin L → ℝ → ℝ)
    (γ : Fin K → Fin m → ℝ) (pts : Fin K → ℝ) (y : Fin K → ℝ)
    (α_true : Fin m × Fin L → ℝ)
    (hy : ∀ k : Fin K, y k = ∑ r : Fin m, γ k r * dictComb φ (fun ℓ ↦ α_true (r, ℓ)) (pts k))
    (hinj : Function.Injective (bridgeDesignMatrix m φ γ pts).mulVecLin)
    {α_hat : EuclideanSpace ℝ (Fin m × Fin L)}
    (hsol : (bridgeDesignMatrix m φ γ pts).IsLeastSquaresSol (WithLp.toLp 2 y) α_hat) :
    α_hat.ofLp = α_true := by
  have hle := hsol (WithLp.toLp 2 α_true)
  have htrue : (bridgeDesignMatrix m φ γ pts).toEuclideanLin (WithLp.toLp 2 α_true) =
      WithLp.toLp 2 y := by ext k; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, hy k]
  rw [htrue, sub_self, norm_zero] at hle
  have hzero := norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  have hlin := (sub_eq_zero.mp hzero).trans htrue.symm
  refine hinj ?_
  ext k
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
    congrArg (fun v : EuclideanSpace ℝ (Fin K) ↦ v.ofLp k) hlin

/-- Under injective `bridgeDesignMatrix`, the Moore–Penrose estimator recovers `α_true` exactly. -/
theorem pinv_bridgeDesignMatrix_eq_of_injective {K L m : ℕ} (φ : Fin L → ℝ → ℝ)
    (γ : Fin K → Fin m → ℝ) (pts : Fin K → ℝ) (y : Fin K → ℝ)
    (α_true : Fin m × Fin L → ℝ)
    (hy : ∀ k : Fin K, y k = ∑ r : Fin m, γ k r * dictComb φ (fun ℓ ↦ α_true (r, ℓ)) (pts k))
    (hinj : Function.Injective (bridgeDesignMatrix m φ γ pts).mulVecLin) :
    ((bridgeDesignMatrix m φ γ pts).pinv.toEuclideanLin (WithLp.toLp 2 y)).ofLp = α_true :=
  eq_of_isLeastSquaresSol_bridgeDesignMatrix φ γ pts y α_true hy hinj
    (Matrix.isLeastSquaresSol_pinv (bridgeDesignMatrix m φ γ pts) (WithLp.toLp 2 y))

/-- **Product-design full-column-rank theorem for `bridgeDesignMatrix`**: if `idx : Fin M → Fin Q →
Fin K` embeds a product grid of `M` downstream derivative regimes `Γ : Matrix (Fin M) (Fin m) ℝ`
with injective `Γ.mulVecLin` and `Q` upstream sample points `samplePts : Fin Q → ℝ` with injective
`(dictDesignMatrix φ samplePts).mulVecLin`, then `(bridgeDesignMatrix m φ γ pts).mulVecLin` is
injective. -/
theorem bridgeDesignMatrix_mulVecLin_injective_of_product {K L M Q m : ℕ}
    {φ : Fin L → ℝ → ℝ} {γ : Fin K → Fin m → ℝ} {pts : Fin K → ℝ}
    (idx : Fin M → Fin Q → Fin K) (Γ : Matrix (Fin M) (Fin m) ℝ) (samplePts : Fin Q → ℝ)
    (hγ : ∀ s q r, γ (idx s q) r = Γ s r) (hpts : ∀ s q, pts (idx s q) = samplePts q)
    (hΓ : Function.Injective Γ.mulVecLin)
    (hφ : Function.Injective (dictDesignMatrix φ samplePts).mulVecLin) :
    Function.Injective (bridgeDesignMatrix m φ γ pts).mulVecLin := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro α hα
  have hw_zero : ∀ s : Fin M, (fun ℓ : Fin L ↦ ∑ r : Fin m, Γ s r * α (r, ℓ)) = 0 := by
    intro s
    apply hφ
    rw [map_zero]
    ext q
    have hrow := congrFun hα (idx s q)
    simp only [Matrix.mulVecLin_apply, Pi.zero_apply] at hrow ⊢
    rw [dictDesignMatrix_mulVec, dictComb_apply]
    rw [bridgeDesignMatrix_mulVec_eq_sum_dict, hpts s q] at hrow
    simp_rw [hγ s q] at hrow
    exact hrow
  ext ⟨r, ℓ⟩
  have hcol : Γ.mulVecLin (fun r' ↦ α (r', ℓ)) = 0 := by
    ext s
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using congrFun (hw_zero s) ℓ
  simpa using congrFun (hΓ (hcol.trans (map_zero _).symm)) r

/-- **End-to-end Step 2 joint recovery on `parallelBridgeDigraph m`**: if each source-incident edge
`f r.succ.castSucc 0` equals `dictComb φ (fun ℓ ↦ α_true (r, ℓ))`, `γ k r` records the downstream
derivatives at `x₀ k`, `y k` records the second time derivative of sink `Fin.last (m + 1)` at
`t = 0` under zero excitation, and `bridgeDesignMatrix` has full column rank, then every
least-squares minimizer recovers `α_true` uniquely. -/
theorem parallelBridge_step2_joint_recovery {K L m : ℕ} {f : Fin (m + 2) → Fin (m + 2) → ℝ → ℝ}
    (hf : ∀ a b, (parallelBridgeDigraph m).Adj b a → ContDiff ℝ (⊤ : ℕ∞) (f a b))
    (φ : Fin L → ℝ → ℝ) (α_true : Fin m × Fin L → ℝ)
    (hf_src : ∀ r : Fin m, f r.succ.castSucc 0 = dictComb φ (fun ℓ ↦ α_true (r, ℓ)))
    (x₀ : Fin K → Fin (m + 2) → ℝ)
    (hinj : Function.Injective (bridgeDesignMatrix m φ
      (fun k r ↦ deriv (f (Fin.last (m + 1)) r.succ.castSucc) (x₀ k r.succ.castSucc))
      (fun k ↦ x₀ k 0)).mulVecLin)
    {α_hat : EuclideanSpace ℝ (Fin m × Fin L)}
    (hsol : (bridgeDesignMatrix m φ
      (fun k r ↦ deriv (f (Fin.last (m + 1)) r.succ.castSucc) (x₀ k r.succ.castSucc))
      (fun k ↦ x₀ k 0)).IsLeastSquaresSol
        (WithLp.toLp 2 fun k ↦ iteratedDeriv 2 (networkTrajectory (parallelBridgeDigraph m)
          (isAcyclic_parallelBridgeDigraph m) f (x₀ k) 0 (Fin.last (m + 1))) 0) α_hat) :
    α_hat.ofLp = α_true := by
  refine eq_of_isLeastSquaresSol_bridgeDesignMatrix φ _ _ _ α_true (fun k ↦ ?_) hinj hsol
  rw [parallelBridge_iteratedDeriv_two_last_zero hf]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [hf_src r]

end ParallelBridgeAlgorithm

section BridgeChordAndParallelChains

/-- The 4-node bridge-plus-chord DAG on `Fin 4` with parallel paths `0 → 1 → 3` and `0 → 2 → 3`
together with the direct chord `0 → 3`. -/
def bridgeChordDigraph : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3) ∨
    (u = 0 ∧ v = 3)

lemma bridgeChordDigraph_def : bridgeChordDigraph =
    ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3) ∨
      (u = 0 ∧ v = 3)⟩ := rfl

@[simp, grind =]
theorem bridgeChordDigraph_adj (u v : Fin 4) : bridgeChordDigraph.Adj u v ↔
    (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3) ∨
      (u = 0 ∧ v = 3) := .rfl

/-- `bridgeChordDigraph` is directed-acyclic. -/
theorem isAcyclic_bridgeChordDigraph : bridgeChordDigraph.IsAcyclic :=
  isAcyclic_of_val_lt_of_adj fun {a b} h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- Vertex `0` has no in-neighbors in `bridgeChordDigraph`. -/
theorem inNeighborFinset_bridgeChordDigraph_zero : inNeighborFinset bridgeChordDigraph 0 = ∅ := by
  ext u; simp only [mem_inNeighborFinset_iff, bridgeChordDigraph_adj, Finset.notMem_empty,
    iff_false]
  fin_cases u <;> decide

/-- Vertex `1` has unique in-neighbor `0` in `bridgeChordDigraph`. -/
theorem inNeighborFinset_bridgeChordDigraph_one : inNeighborFinset bridgeChordDigraph 1 = {0} := by
  ext u; simp only [mem_inNeighborFinset_iff, bridgeChordDigraph_adj, Finset.mem_singleton]
  fin_cases u <;> decide

/-- Vertex `2` has unique in-neighbor `0` in `bridgeChordDigraph`. -/
theorem inNeighborFinset_bridgeChordDigraph_two : inNeighborFinset bridgeChordDigraph 2 = {0} := by
  ext u; simp only [mem_inNeighborFinset_iff, bridgeChordDigraph_adj, Finset.mem_singleton]
  fin_cases u <;> decide

/-- Vertex `3` has in-neighbors `{0, 1, 2}` in `bridgeChordDigraph`. -/
theorem inNeighborFinset_bridgeChordDigraph_three :
    inNeighborFinset bridgeChordDigraph 3 = {0, 1, 2} := by
  ext u
  simp only [mem_inNeighborFinset_iff, bridgeChordDigraph_adj, Finset.mem_insert,
    Finset.mem_singleton]
  fin_cases u <;> decide

/-- On `bridgeChordDigraph` under zero excitation, the first derivative of sink `3` at `t = 0`
equals `f 3 0 (x₀ 0) + f 3 1 (x₀ 1) + f 3 2 (x₀ 2)`. -/
theorem bridgeChord_deriv_three_zero {f : Fin 4 → Fin 4 → ℝ → ℝ}
    (hf : ∀ a b, bridgeChordDigraph.Adj b a → ContDiff ℝ (⊤ : ℕ∞) (f a b)) (x₀ : Fin 4 → ℝ) :
    deriv (networkTrajectory bridgeChordDigraph isAcyclic_bridgeChordDigraph f x₀ 0 3) 0 =
      f 3 0 (x₀ 0) + f 3 1 (x₀ 1) + f 3 2 (x₀ 2) := by
  rw [deriv_networkTrajectory_zeroInput_zero isAcyclic_bridgeChordDigraph hf,
    inNeighborFinset_bridgeChordDigraph_three,
    Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
    Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2), add_assoc]

/-- On `bridgeChordDigraph` under zero excitation, the chord `0 → 3` vanishes in the second
derivative of sink `3` at `t = 0`, leaving
`deriv (f 3 1) (x₀ 1) * f 1 0 (x₀ 0) + deriv (f 3 2) (x₀ 2) * f 2 0 (x₀ 0)`. -/
theorem bridgeChord_iteratedDeriv_two_three_zero {f : Fin 4 → Fin 4 → ℝ → ℝ}
    (hf : ∀ a b, bridgeChordDigraph.Adj b a → ContDiff ℝ (⊤ : ℕ∞) (f a b)) (x₀ : Fin 4 → ℝ) :
    iteratedDeriv 2
        (networkTrajectory bridgeChordDigraph isAcyclic_bridgeChordDigraph f x₀ 0 3) 0 =
      deriv (f 3 1) (x₀ 1) * f 1 0 (x₀ 0) + deriv (f 3 2) (x₀ 2) * f 2 0 (x₀ 0) := by
  rw [iteratedDeriv_two_networkTrajectory_zeroInput_zero isAcyclic_bridgeChordDigraph hf,
    inNeighborFinset_bridgeChordDigraph_three,
    Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
    Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2),
    inNeighborFinset_bridgeChordDigraph_zero, Finset.sum_empty, mul_zero, zero_add,
    inNeighborFinset_bridgeChordDigraph_one, Finset.sum_singleton,
    inNeighborFinset_bridgeChordDigraph_two, Finset.sum_singleton]

/-- The `s`-th intermediate vertex (`s : Fin (d + 1)`) along parallel chain `r : Fin m` in
`Fin (m * (d + 1) + 2)`, mapped to `r.1 * (d + 1) + s.1 + 1`. -/
def chainNode {m d : ℕ} (r : Fin m) (s : Fin (d + 1)) : Fin (m * (d + 1) + 2) :=
  ⟨r.1 * (d + 1) + s.1 + 1, by
    have hr := Nat.mul_le_mul_right (d + 1) r.2
    nlinarith [s.2]⟩

lemma chainNode_def {m d : ℕ} (r : Fin m) (s : Fin (d + 1)) :
    chainNode r s = ⟨r.1 * (d + 1) + s.1 + 1, by
      have hr := Nat.mul_le_mul_right (d + 1) r.2
      nlinarith [s.2]⟩ := rfl

@[simp]
theorem chainNode_val {m d : ℕ} (r : Fin m) (s : Fin (d + 1)) :
    (chainNode r s : ℕ) = r.1 * (d + 1) + s.1 + 1 := rfl

/-- Initial intermediate vertex `chainNode r 0` of parallel chain `r` (adjacent from source `0`). -/
abbrev chainStart {m d : ℕ} (r : Fin m) : Fin (m * (d + 1) + 2) := chainNode r 0

/-- `chainNode` is jointly injective in `(r, s)`. -/
theorem chainNode_injective {m d : ℕ} {r₁ r₂ : Fin m} {s₁ s₂ : Fin (d + 1)}
    (h : chainNode r₁ s₁ = chainNode r₂ s₂) : r₁ = r₂ ∧ s₁ = s₂ := by
  have hval : r₁.1 * (d + 1) + s₁.1 + 1 = r₂.1 * (d + 1) + s₂.1 + 1 := congrArg Fin.val h
  have hr : r₁.1 = r₂.1 := by
    rcases lt_trichotomy r₁.1 r₂.1 with hlt | heq | hgt
    · have hle := Nat.mul_le_mul_right (d + 1) hlt; nlinarith [s₁.2]
    · exact heq
    · have hle := Nat.mul_le_mul_right (d + 1) hgt; nlinarith [s₂.2]
  exact ⟨Fin.ext hr, Fin.ext (by rw [hr] at hval; omega)⟩

/-- No intermediate chain vertex equals the source `0`. -/
theorem chainNode_ne_zero {m d : ℕ} (r : Fin m) (s : Fin (d + 1)) : chainNode r s ≠ 0 := by
  intro h; have hval := congrArg Fin.val h; simp only [chainNode_val, Fin.val_zero] at hval; omega

/-- No intermediate chain vertex equals the sink `Fin.last (m * (d + 1) + 1)`. -/
theorem chainNode_ne_last {m d : ℕ} (r : Fin m) (s : Fin (d + 1)) :
    chainNode r s ≠ Fin.last (m * (d + 1) + 1) := by
  intro h; have hval := congrArg Fin.val h; simp only [chainNode_val, Fin.val_last] at hval
  have hr := Nat.mul_le_mul_right (d + 1) r.2; nlinarith [s.2]

/-- The equal-length parallel-chains DAG on `Fin (m * (d + 1) + 2)` with source `0`, sink
`Fin.last (m * (d + 1) + 1)`, and `m` vertex-disjoint directed paths of length `d + 2` through
`chainNode r 0 → chainNode r 1 → ⋯ → chainNode r (Fin.last d)`. -/
def parallelChainsDigraph (m d : ℕ) : Digraph (Fin (m * (d + 1) + 2)) where
  Adj u v := ∃ r : Fin m,
    (u = 0 ∧ v = chainNode r 0) ∨
    (∃ k : Fin d, u = chainNode r k.castSucc ∧ v = chainNode r k.succ) ∨
    (u = chainNode r (Fin.last d) ∧ v = Fin.last (m * (d + 1) + 1))

lemma parallelChainsDigraph_def (m d : ℕ) : parallelChainsDigraph m d =
    ⟨fun u v ↦ ∃ r : Fin m,
      (u = 0 ∧ v = chainNode r 0) ∨
      (∃ k : Fin d, u = chainNode r k.castSucc ∧ v = chainNode r k.succ) ∨
      (u = chainNode r (Fin.last d) ∧ v = Fin.last (m * (d + 1) + 1))⟩ := rfl

@[simp, grind =]
theorem parallelChainsDigraph_adj (m d : ℕ) (u v : Fin (m * (d + 1) + 2)) :
    (parallelChainsDigraph m d).Adj u v ↔ ∃ r : Fin m,
      (u = 0 ∧ v = chainNode r 0) ∨
      (∃ k : Fin d, u = chainNode r k.castSucc ∧ v = chainNode r k.succ) ∨
      (u = chainNode r (Fin.last d) ∧ v = Fin.last (m * (d + 1) + 1)) := .rfl

private theorem parallelChainsDigraph_lt_of_adj {m d : ℕ} {u v : Fin (m * (d + 1) + 2)}
    (h : (parallelChainsDigraph m d).Adj u v) : (u : ℕ) < (v : ℕ) := by
  rcases h with ⟨r, ⟨rfl, rfl⟩ | ⟨⟨k, rfl, rfl⟩⟩ | ⟨rfl, rfl⟩⟩
  · simp only [Fin.val_zero, chainNode_val]; omega
  · simp only [chainNode_val, Fin.val_castSucc, Fin.val_succ]; omega
  · simp only [chainNode_val, Fin.val_last]
    have hr := Nat.mul_le_mul_right (d + 1) r.2; nlinarith

/-- Every `parallelChainsDigraph m d` is directed-acyclic. -/
theorem isAcyclic_parallelChainsDigraph (m d : ℕ) : (parallelChainsDigraph m d).IsAcyclic :=
  isAcyclic_of_val_lt_of_adj parallelChainsDigraph_lt_of_adj

/-- Source `0` has no in-neighbors in `parallelChainsDigraph m d`. -/
theorem inNeighborFinset_parallelChainsDigraph_zero (m d : ℕ) :
    inNeighborFinset (parallelChainsDigraph m d) 0 = ∅ := by
  ext u; simp only [mem_inNeighborFinset_iff, Finset.notMem_empty, iff_false]
  intro hu; have hlt := parallelChainsDigraph_lt_of_adj hu; simp only [Fin.val_zero] at hlt; omega

/-- Each chain start `chainNode r 0` has unique in-neighbor `0` in `parallelChainsDigraph m d`. -/
theorem inNeighborFinset_parallelChainsDigraph_start (m d : ℕ) (r : Fin m) :
    inNeighborFinset (parallelChainsDigraph m d) (chainNode r 0) = {0} := by
  ext u; simp only [mem_inNeighborFinset_iff, parallelChainsDigraph_adj, Finset.mem_singleton]
  refine ⟨?_, fun h ↦ ⟨r, .inl ⟨h, rfl⟩⟩⟩
  rintro ⟨r', ⟨rfl, _⟩ | ⟨⟨k, _, hk⟩⟩ | ⟨_, hlast⟩⟩
  · rfl
  · exact (Fin.succ_ne_zero k (chainNode_injective hk).2.symm).elim
  · exact (chainNode_ne_last r 0 hlast).elim

/-- Each internal chain node `chainNode r k.succ` (`k : Fin d`) has unique in-neighbor
`chainNode r k.castSucc` in `parallelChainsDigraph m d`. -/
theorem inNeighborFinset_parallelChainsDigraph_succ (m d : ℕ) (r : Fin m) (k : Fin d) :
    inNeighborFinset (parallelChainsDigraph m d) (chainNode r k.succ) =
      {chainNode r k.castSucc} := by
  ext u; simp only [mem_inNeighborFinset_iff, parallelChainsDigraph_adj, Finset.mem_singleton]
  refine ⟨?_, fun h ↦ ⟨r, .inr (.inl ⟨k, h, rfl⟩)⟩⟩
  rintro ⟨r', ⟨_, h0⟩ | ⟨⟨k', rfl, hk⟩⟩ | ⟨_, hlast⟩⟩
  · exact (Fin.succ_ne_zero k (chainNode_injective h0).2).elim
  · obtain ⟨rfl, hkEq⟩ := chainNode_injective hk; rw [Fin.succ_inj.mp hkEq]
  · exact (chainNode_ne_last r k.succ hlast).elim

/-- Sink `Fin.last (m * (d + 1) + 1)` has in-neighbors `{chainNode r (Fin.last d) | r : Fin m}` in
`parallelChainsDigraph m d`. -/
theorem inNeighborFinset_parallelChainsDigraph_last (m d : ℕ) :
    inNeighborFinset (parallelChainsDigraph m d) (Fin.last (m * (d + 1) + 1)) =
      Finset.univ.image (fun r : Fin m ↦ chainNode r (Fin.last d)) := by
  ext u
  rw [mem_inNeighborFinset_iff, parallelChainsDigraph_adj, Finset.mem_image]
  refine ⟨?_, fun ⟨r, _, hr⟩ ↦ ⟨r, .inr (.inr ⟨hr.symm, rfl⟩)⟩⟩
  rintro ⟨r, ⟨_, h0⟩ | ⟨⟨k, _, hk⟩⟩ | ⟨rfl, _⟩⟩
  · exact (chainNode_ne_last r 0 h0.symm).elim
  · exact (chainNode_ne_last r k.succ hk.symm).elim
  · exact ⟨r, Finset.mem_univ r, rfl⟩

/-- Edge-function family obtained from `f` by zeroing out all edges leaving source `0` while
preserving all downstream edges (`b ≠ 0`). -/
def eraseSourceEdges {N : ℕ} (f : Fin (N + 1) → Fin (N + 1) → ℝ → ℝ)
    (a b : Fin (N + 1)) : ℝ → ℝ :=
  if b = 0 then 0 else f a b

lemma eraseSourceEdges_def {N : ℕ} (f : Fin (N + 1) → Fin (N + 1) → ℝ → ℝ)
    (a b : Fin (N + 1)) : eraseSourceEdges f a b = if b = 0 then 0 else f a b := rfl

@[simp]
theorem eraseSourceEdges_zero {N : ℕ} (f : Fin (N + 1) → Fin (N + 1) → ℝ → ℝ) (a : Fin (N + 1)) :
    eraseSourceEdges f a 0 = 0 := by simp [eraseSourceEdges_def]

@[simp]
theorem eraseSourceEdges_of_ne_zero {N : ℕ} (f : Fin (N + 1) → Fin (N + 1) → ℝ → ℝ)
    (a : Fin (N + 1)) {b : Fin (N + 1)} (hb : b ≠ 0) :
    eraseSourceEdges f a b = f a b := by simp [eraseSourceEdges_def, hb]

private theorem contDiff_eraseSourceEdges {m d : ℕ}
    {f : Fin (m * (d + 1) + 2) → Fin (m * (d + 1) + 2) → ℝ → ℝ}
    (hf : ∀ a b, (parallelChainsDigraph m d).Adj b a → ContDiff ℝ (⊤ : ℕ∞) (f a b)) :
    ∀ a b, (parallelChainsDigraph m d).Adj b a →
      ContDiff ℝ (⊤ : ℕ∞) (eraseSourceEdges f a b) := by
  intro a b hab
  by_cases hb : b = 0
  · subst hb; rw [eraseSourceEdges_zero]; exact contDiff_const
  · rw [eraseSourceEdges_of_ne_zero f a hb]; exact hf a b hab

/-- Product of the `d + 1` downstream edge derivatives along parallel chain `r` evaluated at initial
state `x₀`. -/
noncomputable def chainDownstreamDerivProd {m d : ℕ}
    (f : Fin (m * (d + 1) + 2) → Fin (m * (d + 1) + 2) → ℝ → ℝ)
    (x₀ : Fin (m * (d + 1) + 2) → ℝ) (r : Fin m) : ℝ :=
  deriv (f (Fin.last (m * (d + 1) + 1)) (chainNode r (Fin.last d)))
      (x₀ (chainNode r (Fin.last d))) *
    ∏ k : Fin d,
      deriv (f (chainNode r k.succ) (chainNode r k.castSucc)) (x₀ (chainNode r k.castSucc))

lemma chainDownstreamDerivProd_def {m d : ℕ}
    (f : Fin (m * (d + 1) + 2) → Fin (m * (d + 1) + 2) → ℝ → ℝ)
    (x₀ : Fin (m * (d + 1) + 2) → ℝ) (r : Fin m) :
    chainDownstreamDerivProd f x₀ r =
      deriv (f (Fin.last (m * (d + 1) + 1)) (chainNode r (Fin.last d)))
          (x₀ (chainNode r (Fin.last d))) *
        ∏ k : Fin d,
          deriv (f (chainNode r k.succ) (chainNode r k.castSucc))
            (x₀ (chainNode r k.castSucc)) := rfl

private theorem parallelChains_chain_propagation {m d : ℕ}
    {f : Fin (m * (d + 1) + 2) → Fin (m * (d + 1) + 2) → ℝ → ℝ}
    (hf : ∀ a b, (parallelChainsDigraph m d).Adj b a → ContDiff ℝ (⊤ : ℕ∞) (f a b))
    (x₀ : Fin (m * (d + 1) + 2) → ℝ) (r : Fin m) :
    ∀ (n : ℕ) (hn : n ≤ d),
      let sn : Fin (d + 1) := ⟨n, Nat.lt_succ_of_le hn⟩
      (∀ p < n + 1,
        iteratedDeriv p (networkTrajectory (parallelChainsDigraph m d)
            (isAcyclic_parallelChainsDigraph m d) f x₀ 0 (chainNode r sn)) 0 =
          iteratedDeriv p (networkTrajectory (parallelChainsDigraph m d)
            (isAcyclic_parallelChainsDigraph m d) (eraseSourceEdges f) x₀ 0
            (chainNode r sn)) 0) ∧
      iteratedDeriv (n + 1) (networkTrajectory (parallelChainsDigraph m d)
          (isAcyclic_parallelChainsDigraph m d) f x₀ 0 (chainNode r sn)) 0 -
        iteratedDeriv (n + 1) (networkTrajectory (parallelChainsDigraph m d)
          (isAcyclic_parallelChainsDigraph m d) (eraseSourceEdges f) x₀ 0
          (chainNode r sn)) 0 =
        (∏ i : Fin n,
          deriv (f (chainNode r ⟨i.1 + 1, by omega⟩) (chainNode r ⟨i.1, by omega⟩))
            (x₀ (chainNode r ⟨i.1, by omega⟩))) *
          f (chainStart r) 0 (x₀ 0) := by
  have hf' := contDiff_eraseSourceEdges hf
  let hD := isAcyclic_parallelChainsDigraph m d
  intro n
  induction n with
  | zero =>
    intro hn
    have hs0 : (⟨0, Nat.lt_succ_of_le hn⟩ : Fin (d + 1)) = 0 := rfl
    refine ⟨fun p hp ↦ ?_, ?_⟩
    · obtain rfl : p = 0 := by omega
      simp
    · rw [hs0, Nat.zero_add, iteratedDeriv_one, iteratedDeriv_one, Fin.prod_univ_zero, one_mul,
        deriv_networkTrajectory_zeroInput_zero hD hf,
        deriv_networkTrajectory_zeroInput_zero hD hf',
        inNeighborFinset_parallelChainsDigraph_start, Finset.sum_singleton, Finset.sum_singleton,
        eraseSourceEdges_zero, Pi.zero_apply, sub_zero]
  | succ k ih =>
    intro hn
    obtain ⟨ih_lt, ih_eq⟩ := ih (Nat.le_of_succ_le hn)
    let kf : Fin d := ⟨k, hn⟩
    have hcast : kf.castSucc = (⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hn)⟩ : Fin (d + 1)) := rfl
    have hsucc : kf.succ = (⟨k + 1, Nat.lt_succ_of_le hn⟩ : Fin (d + 1)) := rfl
    have hadj : (parallelChainsDigraph m d).Adj (chainNode r kf.castSucc) (chainNode r kf.succ) :=
      ⟨r, .inr (.inl ⟨kf, rfl, rfl⟩)⟩
    have hne0 : chainNode r kf.castSucc ≠ 0 := chainNode_ne_zero r kf.castSucc
    refine ⟨fun p hp ↦ ?_, ?_⟩
    · rcases p with _ | p'
      · simp
      · rw [← hsucc, iteratedDeriv_networkTrajectory_zeroInput_succ hD hf,
          iteratedDeriv_networkTrajectory_zeroInput_succ hD hf',
          inNeighborFinset_parallelChainsDigraph_succ, Finset.sum_singleton, Finset.sum_singleton,
          eraseSourceEdges_of_ne_zero f _ hne0]
        exact iteratedDeriv_comp_eq_of_eq_le (m := k) (hf _ _ hadj)
          (contDiff_networkTrajectory_zeroInput hD hf x₀ _)
          (contDiff_networkTrajectory_zeroInput hD hf' x₀ _)
          (fun q hq ↦ by rw [hcast]; exact ih_lt q (by omega)) p' (by omega)
    · rw [← hsucc, iteratedDeriv_networkTrajectory_zeroInput_sub_eq hD hf hf' x₀
        (chainNode r kf.succ) (Nat.succ_le_succ (Nat.zero_le k))
        (fun j hj ↦ by
          rw [inNeighborFinset_parallelChainsDigraph_succ, Finset.mem_singleton] at hj
          subst hj; exact (eraseSourceEdges_of_ne_zero f _ hne0).symm)
        (fun j hj q hq ↦ by
          rw [inNeighborFinset_parallelChainsDigraph_succ, Finset.mem_singleton] at hj
          subst hj; rw [hcast]; exact ih_lt q hq)]
      rw [inNeighborFinset_parallelChainsDigraph_succ, Finset.sum_singleton, hcast, ih_eq,
        Fin.prod_univ_castSucc]
      have hlast_eq :
          deriv (f (chainNode r kf.succ) (chainNode r ⟨k, _⟩)) (x₀ (chainNode r ⟨k, _⟩)) =
            deriv (f (chainNode r ⟨(Fin.last k : Fin (k + 1)).1 + 1, by omega⟩)
              (chainNode r ⟨(Fin.last k : Fin (k + 1)).1, by omega⟩))
              (x₀ (chainNode r ⟨(Fin.last k : Fin (k + 1)).1, by omega⟩)) := rfl
      have hprod_eq :
          (∏ i : Fin k,
            deriv (f (chainNode r ⟨(i.castSucc : Fin (k + 1)).1 + 1, by omega⟩)
                (chainNode r ⟨(i.castSucc : Fin (k + 1)).1, by omega⟩))
              (x₀ (chainNode r ⟨(i.castSucc : Fin (k + 1)).1, by omega⟩))) =
          ∏ i : Fin k,
            deriv (f (chainNode r ⟨i.1 + 1, by omega⟩) (chainNode r ⟨i.1, by omega⟩))
              (x₀ (chainNode r ⟨i.1, by omega⟩)) := rfl
      rw [hprod_eq, ← hlast_eq]; ring

/-- **Higher-order derivative perturbation identity for `parallelChainsDigraph m d`**:
subtracting the known downstream drift `iteratedDeriv (d + 2) (x^{eraseSourceEdges f}_{sink}) 0`
from `iteratedDeriv (d + 2) (x^f_{sink}) 0` yields the exact linear combination
`∑ r : Fin m, chainDownstreamDerivProd f x₀ r * f (chainStart r) 0 (x₀ 0)`. -/
theorem parallelChains_iteratedDeriv_diff {m d : ℕ}
    {f : Fin (m * (d + 1) + 2) → Fin (m * (d + 1) + 2) → ℝ → ℝ}
    (hf : ∀ a b, (parallelChainsDigraph m d).Adj b a → ContDiff ℝ (⊤ : ℕ∞) (f a b))
    (x₀ : Fin (m * (d + 1) + 2) → ℝ) :
    iteratedDeriv (d + 2) (networkTrajectory (parallelChainsDigraph m d)
        (isAcyclic_parallelChainsDigraph m d) f x₀ 0 (Fin.last (m * (d + 1) + 1))) 0 -
      iteratedDeriv (d + 2) (networkTrajectory (parallelChainsDigraph m d)
        (isAcyclic_parallelChainsDigraph m d) (eraseSourceEdges f) x₀ 0
        (Fin.last (m * (d + 1) + 1))) 0 =
      ∑ r : Fin m, chainDownstreamDerivProd f x₀ r * f (chainStart r) 0 (x₀ 0) := by
  have hf' := contDiff_eraseSourceEdges hf
  let hD := isAcyclic_parallelChainsDigraph m d
  have hprop := fun r : Fin m ↦ parallelChains_chain_propagation hf x₀ r d le_rfl
  have hd_last : (⟨d, Nat.lt_succ_of_le (le_rfl : d ≤ d)⟩ : Fin (d + 1)) = Fin.last d := rfl
  rw [show d + 2 = (d + 1) + 1 from rfl,
    iteratedDeriv_networkTrajectory_zeroInput_sub_eq hD hf hf' x₀ (Fin.last (m * (d + 1) + 1))
      (Nat.succ_le_succ (Nat.zero_le d))
      (fun j hj ↦ by
        rw [inNeighborFinset_parallelChainsDigraph_last, Finset.mem_image] at hj
        obtain ⟨r, _, rfl⟩ := hj
        exact (eraseSourceEdges_of_ne_zero f _ (chainNode_ne_zero r (Fin.last d))).symm)
      (fun j hj p hp ↦ by
        rw [inNeighborFinset_parallelChainsDigraph_last, Finset.mem_image] at hj
        obtain ⟨r, _, rfl⟩ := hj; rw [← hd_last]; exact (hprop r).1 p hp),
    inNeighborFinset_parallelChainsDigraph_last,
    Finset.sum_image fun a _ b _ h ↦ (chainNode_injective h).1]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hchain := (hprop r).2
  rw [hd_last] at hchain
  rw [hchain, chainDownstreamDerivProd_def]
  have hprod :
      (∏ i : Fin d,
        deriv (f (chainNode r ⟨i.1 + 1, by omega⟩) (chainNode r ⟨i.1, by omega⟩))
          (x₀ (chainNode r ⟨i.1, by omega⟩))) =
      ∏ k : Fin d,
        deriv (f (chainNode r k.succ) (chainNode r k.castSucc)) (x₀ (chainNode r k.castSucc)) := rfl
  rw [hprod, mul_assoc]

/-- **Joint least-squares recovery of source-incident edges on `parallelChainsDigraph m d`**:
once all downstream edges (`b ≠ 0`) are known, forming `bridgeDesignMatrix` with weights
`chainDownstreamDerivProd f (x₀ k) r` against the drift-corrected `(d + 2)`-th sink derivatives
uniquely recovers all `m` source-edge coefficient vectors whenever `bridgeDesignMatrix` has
injective `mulVecLin`. -/
theorem parallelChains_source_joint_recovery {K L m d : ℕ}
    {f : Fin (m * (d + 1) + 2) → Fin (m * (d + 1) + 2) → ℝ → ℝ}
    (hf : ∀ a b, (parallelChainsDigraph m d).Adj b a → ContDiff ℝ (⊤ : ℕ∞) (f a b))
    (φ : Fin L → ℝ → ℝ) (α_true : Fin m × Fin L → ℝ)
    (hf_src : ∀ r : Fin m, f (chainStart r) 0 = dictComb φ (fun ℓ ↦ α_true (r, ℓ)))
    (x₀ : Fin K → Fin (m * (d + 1) + 2) → ℝ)
    (hinj : Function.Injective
      (bridgeDesignMatrix m φ (fun k r ↦ chainDownstreamDerivProd f (x₀ k) r)
        (fun k ↦ x₀ k 0)).mulVecLin)
    {α_hat : EuclideanSpace ℝ (Fin m × Fin L)}
    (hsol : (bridgeDesignMatrix m φ (fun k r ↦ chainDownstreamDerivProd f (x₀ k) r)
      (fun k ↦ x₀ k 0)).IsLeastSquaresSol
        (WithLp.toLp 2 fun k ↦
          iteratedDeriv (d + 2) (networkTrajectory (parallelChainsDigraph m d)
            (isAcyclic_parallelChainsDigraph m d) f (x₀ k) 0
            (Fin.last (m * (d + 1) + 1))) 0 -
          iteratedDeriv (d + 2) (networkTrajectory (parallelChainsDigraph m d)
            (isAcyclic_parallelChainsDigraph m d) (eraseSourceEdges f) (x₀ k) 0
            (Fin.last (m * (d + 1) + 1))) 0) α_hat) :
    α_hat.ofLp = α_true := by
  refine eq_of_isLeastSquaresSol_bridgeDesignMatrix φ _ _ _ α_true (fun k ↦ ?_) hinj hsol
  rw [parallelChains_iteratedDeriv_diff hf]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [hf_src r]

end BridgeChordAndParallelChains

section NumericalExample2

/-- The 6-element polynomial-plus-trigonometric dictionary
`{x, x^2, x^3, x^4, Real.sin (5 * x), Real.sin (10 * x)}` used for upstream edges in the 4-node
DAG numerical benchmark. -/
noncomputable def ex2AugmentedDict (ℓ : Fin 6) (x : ℝ) : ℝ :=
  ![x, x ^ 2, x ^ 3, x ^ 4, Real.sin (5 * x), Real.sin (10 * x)] ℓ

lemma ex2AugmentedDict_def (ℓ : Fin 6) (x : ℝ) :
    ex2AugmentedDict ℓ x = ![x, x ^ 2, x ^ 3, x ^ 4, Real.sin (5 * x), Real.sin (10 * x)] ℓ := rfl

@[simp] theorem ex2AugmentedDict_zero (x : ℝ) : ex2AugmentedDict 0 x = x := rfl
@[simp] theorem ex2AugmentedDict_one (x : ℝ) : ex2AugmentedDict 1 x = x ^ 2 := rfl
@[simp] theorem ex2AugmentedDict_two (x : ℝ) : ex2AugmentedDict 2 x = x ^ 3 := rfl
@[simp] theorem ex2AugmentedDict_three (x : ℝ) : ex2AugmentedDict 3 x = x ^ 4 := rfl
@[simp] theorem ex2AugmentedDict_four (x : ℝ) : ex2AugmentedDict 4 x = Real.sin (5 * x) := rfl
@[simp] theorem ex2AugmentedDict_five (x : ℝ) : ex2AugmentedDict 5 x = Real.sin (10 * x) := rfl

/-- Every function in `ex2AugmentedDict` belongs to `IsZeroAnalytic`. -/
theorem isZeroAnalytic_ex2AugmentedDict (ℓ : Fin 6) : IsZeroAnalytic (ex2AugmentedDict ℓ) := by
  fin_cases ℓ
  · exact isZeroAnalytic_id
  · exact isZeroAnalytic_pow_succ 1
  · exact isZeroAnalytic_pow_succ 2
  · exact isZeroAnalytic_pow_succ 3
  · exact isZeroAnalytic_sin.comp (isZeroAnalytic_id.const_mul 5)
  · exact isZeroAnalytic_sin.comp (isZeroAnalytic_id.const_mul 10)

/-- Every function in `ex2AugmentedDict` is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_ex2AugmentedDict (ℓ : Fin 6) : ContDiff ℝ (⊤ : ℕ∞) (ex2AugmentedDict ℓ) :=
  (isZeroAnalytic_ex2AugmentedDict ℓ).contDiff.of_le (by simp)

/-- True `monomialDict 4` coefficient vector `![1, -1.25, 0, 0]` for `ex2Edges 3 1`. -/
noncomputable def ex2CoeffsThreeOne : Fin 4 → ℝ := ![1, -1.25, 0, 0]

lemma ex2CoeffsThreeOne_def : ex2CoeffsThreeOne = ![1, -1.25, 0, 0] := rfl

/-- True `monomialDict 4` coefficient vector `![0, 1.3, -0.6, 0]` for `ex2Edges 3 2`. -/
noncomputable def ex2CoeffsThreeTwo : Fin 4 → ℝ := ![0, 1.3, -0.6, 0]

lemma ex2CoeffsThreeTwo_def : ex2CoeffsThreeTwo = ![0, 1.3, -0.6, 0] := rfl

/-- True `ex2AugmentedDict` coefficient vector `![-1.25, 0, -0.6, 0.2, 0, 1]` for `ex2Edges 1 0`. -/
noncomputable def ex2CoeffsOneZero : Fin 6 → ℝ := ![-1.25, 0, -0.6, 0.2, 0, 1]

lemma ex2CoeffsOneZero_def : ex2CoeffsOneZero = ![-1.25, 0, -0.6, 0.2, 0, 1] := rfl

/-- True `ex2AugmentedDict` coefficient vector `![0, 1.3, -0.6, 0, 1, 0]` for `ex2Edges 2 0`. -/
noncomputable def ex2CoeffsTwoZero : Fin 6 → ℝ := ![0, 1.3, -0.6, 0, 1, 0]

lemma ex2CoeffsTwoZero_def : ex2CoeffsTwoZero = ![0, 1.3, -0.6, 0, 1, 0] := rfl

/-- `ex2Edges 3 1` equals `dictComb (monomialDict 4) ex2CoeffsThreeOne`. -/
theorem ex2Edges_three_one_eq_dictComb :
    ex2Edges 3 1 = dictComb (monomialDict 4) ex2CoeffsThreeOne := by
  ext x
  rw [ex2Edges_three_one, dictComb_apply, Fin.sum_univ_four]
  change x - 1.25 * x ^ 2 =
    (1 : ℝ) * x ^ 1 + (-1.25) * x ^ 2 + 0 * x ^ 3 + 0 * x ^ 4
  ring

/-- `ex2Edges 3 2` equals `dictComb (monomialDict 4) ex2CoeffsThreeTwo`. -/
theorem ex2Edges_three_two_eq_dictComb :
    ex2Edges 3 2 = dictComb (monomialDict 4) ex2CoeffsThreeTwo := by
  ext x
  rw [ex2Edges_three_two, dictComb_apply, Fin.sum_univ_four]
  change 1.3 * x ^ 2 - 0.6 * x ^ 3 =
    (0 : ℝ) * x ^ 1 + 1.3 * x ^ 2 + (-0.6) * x ^ 3 + 0 * x ^ 4
  ring

/-- `ex2Edges 1 0` equals `dictComb ex2AugmentedDict ex2CoeffsOneZero`. -/
theorem ex2Edges_one_zero_eq_dictComb :
    ex2Edges 1 0 = dictComb ex2AugmentedDict ex2CoeffsOneZero := by
  ext x
  rw [ex2Edges_one_zero, dictComb_apply, Fin.sum_univ_six]
  change -1.25 * x - 0.6 * x ^ 3 + 0.2 * x ^ 4 + Real.sin (10 * x) =
    (-1.25 : ℝ) * x + 0 * x ^ 2 + (-0.6) * x ^ 3 + 0.2 * x ^ 4 +
      0 * Real.sin (5 * x) + 1 * Real.sin (10 * x)
  ring

/-- `ex2Edges 2 0` equals `dictComb ex2AugmentedDict ex2CoeffsTwoZero`. -/
theorem ex2Edges_two_zero_eq_dictComb :
    ex2Edges 2 0 = dictComb ex2AugmentedDict ex2CoeffsTwoZero := by
  ext x
  rw [ex2Edges_two_zero, dictComb_apply, Fin.sum_univ_six]
  change 1.3 * x ^ 2 - 0.6 * x ^ 3 + Real.sin (5 * x) =
    (0 : ℝ) * x + 1.3 * x ^ 2 + (-0.6) * x ^ 3 + 0 * x ^ 4 +
      1 * Real.sin (5 * x) + 0 * Real.sin (10 * x)
  ring

/-- Six nonzero sample nodes `![π/5, -π/5, 2π/5, -2π/5, π/10, π/20]` at which `ex2AugmentedDict`
has full column rank. -/
noncomputable def ex2SamplePts : Fin 6 → ℝ :=
  ![Real.pi / 5, -(Real.pi / 5), 2 * Real.pi / 5, -(2 * Real.pi / 5), Real.pi / 10, Real.pi / 20]

lemma ex2SamplePts_def : ex2SamplePts =
    ![Real.pi / 5, -(Real.pi / 5), 2 * Real.pi / 5, -(2 * Real.pi / 5),
      Real.pi / 10, Real.pi / 20] := rfl

private theorem sin_five_ten_ex2SamplePts_top4 (i : Fin 4) :
    Real.sin (5 * ex2SamplePts (i.castAdd 2)) = 0 ∧
      Real.sin (10 * ex2SamplePts (i.castAdd 2)) = 0 := by
  have hmul : ∀ (z : ℝ) (n : ℤ), z = (n : ℝ) * Real.pi → Real.sin z = 0 := by
    intro z n hz; rw [hz, Real.sin_int_mul_pi]
  fin_cases i
  · exact ⟨hmul _ 1 (by simp [ex2SamplePts_def]; ring),
      hmul _ 2 (by simp [ex2SamplePts_def]; ring)⟩
  · exact ⟨hmul _ (-1) (by simp [ex2SamplePts_def]; ring),
      hmul _ (-2) (by simp [ex2SamplePts_def]; ring)⟩
  · exact ⟨hmul _ 2 (by simp [ex2SamplePts_def]; ring),
      hmul _ 4 (by simp [ex2SamplePts_def]; ring)⟩
  · exact ⟨hmul _ (-2) (by simp [ex2SamplePts_def]; ring),
      hmul _ (-4) (by simp [ex2SamplePts_def]; ring)⟩

private theorem forall_fin_four {P : Fin 4 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i : Fin 4, P i := by
  rintro ⟨_ | _ | _ | _ | n, hn⟩
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · omega

private theorem injective_fin_four {f : Fin 4 → ℝ}
    (h01 : f 0 ≠ f 1) (h02 : f 0 ≠ f 2) (h03 : f 0 ≠ f 3)
    (h12 : f 1 ≠ f 2) (h13 : f 1 ≠ f 3) (h23 : f 2 ≠ f 3) :
    Function.Injective f := by
  refine forall_fin_four ?_ ?_ ?_ ?_
  · exact forall_fin_four (fun _ ↦ rfl) (fun h ↦ (h01 h).elim)
      (fun h ↦ (h02 h).elim) (fun h ↦ (h03 h).elim)
  · exact forall_fin_four (fun h ↦ (h01 h.symm).elim) (fun _ ↦ rfl)
      (fun h ↦ (h12 h).elim) (fun h ↦ (h13 h).elim)
  · exact forall_fin_four (fun h ↦ (h02 h.symm).elim) (fun h ↦ (h12 h.symm).elim)
      (fun _ ↦ rfl) (fun h ↦ (h23 h).elim)
  · exact forall_fin_four (fun h ↦ (h03 h.symm).elim) (fun h ↦ (h13 h.symm).elim)
      (fun h ↦ (h23 h.symm).elim) (fun _ ↦ rfl)

/-- **Full column rank of `ex2AugmentedDict` at `ex2SamplePts`**: the `6 × 6` design matrix
`dictDesignMatrix ex2AugmentedDict ex2SamplePts` has injective `mulVecLin`. -/
theorem ex2AugmentedDict_mulVecLin_injective :
    Function.Injective (dictDesignMatrix ex2AugmentedDict ex2SamplePts).mulVecLin := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  let pts4 : Fin 4 → ℝ := fun i ↦ ex2SamplePts (i.castAdd 2)
  have hpi := Real.pi_pos
  have hpts4_inj : Function.Injective pts4 :=
    injective_fin_four
      (by change Real.pi / 5 ≠ -(Real.pi / 5); linarith)
      (by change Real.pi / 5 ≠ 2 * Real.pi / 5; linarith)
      (by change Real.pi / 5 ≠ -(2 * Real.pi / 5); linarith)
      (by change -(Real.pi / 5) ≠ 2 * Real.pi / 5; linarith)
      (by change -(Real.pi / 5) ≠ -(2 * Real.pi / 5); linarith)
      (by change 2 * Real.pi / 5 ≠ -(2 * Real.pi / 5); linarith)
  have hpts4_nz : ∀ i : Fin 4, pts4 i ≠ 0 :=
    forall_fin_four
      (by change Real.pi / 5 ≠ 0; linarith)
      (by change -(Real.pi / 5) ≠ 0; linarith)
      (by change 2 * Real.pi / 5 ≠ 0; linarith)
      (by change -(2 * Real.pi / 5) ≠ 0; linarith)
  have hv4_ker : (dictDesignMatrix (monomialDict 4) pts4).mulVecLin
      (fun ℓ : Fin 4 ↦ v (ℓ.castAdd 2)) = 0 := by
    ext i
    have hrow := congrFun hv (i.castAdd 2)
    obtain ⟨hs5, hs10⟩ := sin_five_ten_ex2SamplePts_top4 i
    simp only [Matrix.mulVecLin_apply, dictDesignMatrix_mulVec, Pi.zero_apply, dictComb_apply,
      Fin.sum_univ_six, Fin.sum_univ_four, Fin.isValue, ex2AugmentedDict_zero,
      ex2AugmentedDict_one, ex2AugmentedDict_two, ex2AugmentedDict_three, ex2AugmentedDict_four,
      ex2AugmentedDict_five, monomialDict_apply, pts4] at hrow ⊢
    rw [hs5, hs10] at hrow
    simpa [Fin.castAdd] using hrow
  have hv4 : (fun ℓ : Fin 4 ↦ v (ℓ.castAdd 2)) = 0 :=
    monomialDict_mulVecLin_injective id hpts4_inj hpts4_nz (hv4_ker.trans (map_zero _).symm)
  have hv0 : v 0 = 0 := congrFun hv4 0
  have hv1 : v 1 = 0 := congrFun hv4 1
  have hv2 : v 2 = 0 := congrFun hv4 2
  have hv3 : v 3 = 0 := congrFun hv4 3
  have hv4_eq : v 4 = 0 := by
    have hrow4 := congrFun hv 4
    simp only [Matrix.mulVecLin_apply, dictDesignMatrix_mulVec, Pi.zero_apply, dictComb_apply,
      Fin.sum_univ_six, Fin.isValue, hv0, hv1, hv2, hv3, zero_mul, zero_add,
      ex2AugmentedDict_four, ex2AugmentedDict_five, ex2SamplePts_def] at hrow4
    have hex4 : ![Real.pi / 5, -(Real.pi / 5), 2 * Real.pi / 5, -(2 * Real.pi / 5),
        Real.pi / 10, Real.pi / 20] 4 = Real.pi / 10 := rfl
    rw [hex4, show 5 * (Real.pi / 10) = Real.pi / 2 by ring,
      show 10 * (Real.pi / 10) = Real.pi by ring, Real.sin_pi_div_two, Real.sin_pi] at hrow4
    linarith
  have hv5_eq : v 5 = 0 := by
    have hrow5 := congrFun hv 5
    simp only [Matrix.mulVecLin_apply, dictDesignMatrix_mulVec, Pi.zero_apply, dictComb_apply,
      Fin.sum_univ_six, Fin.isValue, hv0, hv1, hv2, hv3, hv4_eq, zero_mul, zero_add,
      ex2AugmentedDict_five, ex2SamplePts_def] at hrow5
    have hex5 : ![Real.pi / 5, -(Real.pi / 5), 2 * Real.pi / 5, -(2 * Real.pi / 5),
        Real.pi / 10, Real.pi / 20] 5 = Real.pi / 20 := rfl
    rw [hex5, show 10 * (Real.pi / 20) = Real.pi / 2 by ring, Real.sin_pi_div_two] at hrow5
    linarith
  ext ℓ; fin_cases ℓ <;> assumption

/-- Four nonzero sample nodes `![-0.8, -0.4, 0.4, 0.8]` in `[-1, 1] \ {0}` for Step 1 downstream
identification in Numerical Example 2. -/
noncomputable def ex2DownstreamSamplePts : Fin 4 → ℝ := ![-0.8, -0.4, 0.4, 0.8]

lemma ex2DownstreamSamplePts_def : ex2DownstreamSamplePts = ![-0.8, -0.4, 0.4, 0.8] := rfl

private theorem contDiff_ex2Edges :
    ∀ a b, diamondDigraph.Adj b a → ContDiff ℝ (⊤ : ℕ∞) (ex2Edges a b) :=
  fun _ _ hab ↦ (isValidEdgeFamily_ex2Edges.mem_class hab).isZeroAnalytic.contDiff.of_le (by simp)

/-- **Concrete Step 1 recovery for Numerical Example 2**: initializing only node `1` or only node
`2` at `ex2DownstreamSamplePts` under zero excitation uniquely recovers both downstream polynomial
coefficient vectors `ex2CoeffsThreeOne` and `ex2CoeffsThreeTwo` from `deriv (x 3) 0` via
`Matrix.IsLeastSquaresSol`. -/
theorem ex2_step1_recovery {α_hat₃₁ α_hat₃₂ : EuclideanSpace ℝ (Fin 4)}
    (hsol₃₁ : (dictDesignMatrix (monomialDict 4) ex2DownstreamSamplePts).IsLeastSquaresSol
      (WithLp.toLp 2 fun k ↦ deriv (networkTrajectory diamondDigraph isAcyclic_diamondDigraph
        ex2Edges ![0, ex2DownstreamSamplePts k, 0, 0] 0 3) 0) α_hat₃₁)
    (hsol₃₂ : (dictDesignMatrix (monomialDict 4) ex2DownstreamSamplePts).IsLeastSquaresSol
      (WithLp.toLp 2 fun k ↦ deriv (networkTrajectory diamondDigraph isAcyclic_diamondDigraph
        ex2Edges ![0, 0, ex2DownstreamSamplePts k, 0] 0 3) 0) α_hat₃₂) :
    α_hat₃₁.ofLp = ex2CoeffsThreeOne ∧ α_hat₃₂.ofLp = ex2CoeffsThreeTwo := by
  have hinj : Function.Injective
      (dictDesignMatrix (monomialDict 4) ex2DownstreamSamplePts).mulVecLin :=
    monomialDict_mulVecLin_injective id
      (injective_fin_four
        (by change (-0.8 : ℝ) ≠ -0.4; norm_num)
        (by change (-0.8 : ℝ) ≠ 0.4; norm_num)
        (by change (-0.8 : ℝ) ≠ 0.8; norm_num)
        (by change (-0.4 : ℝ) ≠ 0.4; norm_num)
        (by change (-0.4 : ℝ) ≠ 0.8; norm_num)
        (by change (0.4 : ℝ) ≠ 0.8; norm_num))
      (forall_fin_four
        (by change (-0.8 : ℝ) ≠ 0; norm_num)
        (by change (-0.4 : ℝ) ≠ 0; norm_num)
        (by change (0.4 : ℝ) ≠ 0; norm_num)
        (by change (0.8 : ℝ) ≠ 0; norm_num))
  refine ⟨eq_of_isLeastSquaresSol_dictDesignMatrix (monomialDict 4) ex2DownstreamSamplePts _
      ex2CoeffsThreeOne (fun k ↦ ?_) hinj hsol₃₁,
    eq_of_isLeastSquaresSol_dictDesignMatrix (monomialDict 4) ex2DownstreamSamplePts _
      ex2CoeffsThreeTwo (fun k ↦ ?_) hinj hsol₃₂⟩
  · rw [diamondDigraph_deriv_three_zero_of_init_two_eq_zero contDiff_ex2Edges
      (by simp [ex2Edges_three_two]) rfl, ex2Edges_three_one_eq_dictComb]
    rfl
  · rw [diamondDigraph_deriv_three_zero_of_init_one_eq_zero contDiff_ex2Edges
      (by simp [ex2Edges_three_one]) rfl, ex2Edges_three_two_eq_dictComb]
    rfl

/-- Twelve nonzero-branch initial conditions `Fin 12 → Fin 4 → ℝ` pairing `ex2SamplePts` at source
node `0` with downstream states `(x₀ 1, x₀ 2) = (0.2, 1)` (`k < 6`) and `(1, 1)` (`6 ≤ k`). -/
noncomputable def ex2Step2Init (k : Fin 12) : Fin 4 → ℝ :=
  ![ex2SamplePts ⟨k.1 % 6, by omega⟩, if k.1 < 6 then 0.2 else 1, 1, 0]

lemma ex2Step2Init_def (k : Fin 12) : ex2Step2Init k =
    ![ex2SamplePts ⟨k.1 % 6, by omega⟩, if k.1 < 6 then 0.2 else 1, 1, 0] := rfl

/-- Source initial coordinates `x₀ k 0` across the 12 Step 2 experiments. -/
noncomputable def ex2Step2Pts (k : Fin 12) : ℝ := ex2Step2Init k 0

lemma ex2Step2Pts_def (k : Fin 12) : ex2Step2Pts k = ex2Step2Init k 0 := rfl

/-- Downstream derivative weights `γ k r = deriv (ex2Edges 3 r.succ.castSucc) (ex2Step2Init k ...)`
for the 12 Step 2 experiments. -/
noncomputable def ex2Step2Gamma (k : Fin 12) (r : Fin 2) : ℝ :=
  deriv (ex2Edges 3 r.succ.castSucc) (ex2Step2Init k r.succ.castSucc)

lemma ex2Step2Gamma_def (k : Fin 12) (r : Fin 2) :
    ex2Step2Gamma k r = deriv (ex2Edges 3 r.succ.castSucc) (ex2Step2Init k r.succ.castSucc) := rfl

/-- Second-order sink derivative measurements `iteratedDeriv 2 (x 3) 0` at `t = 0` under zero
excitation across the 12 Step 2 initial conditions. -/
noncomputable def ex2Step2Meas (k : Fin 12) : ℝ :=
  iteratedDeriv 2
    (networkTrajectory diamondDigraph isAcyclic_diamondDigraph ex2Edges (ex2Step2Init k) 0 3) 0

lemma ex2Step2Meas_def (k : Fin 12) : ex2Step2Meas k =
    iteratedDeriv 2 (networkTrajectory diamondDigraph isAcyclic_diamondDigraph ex2Edges
      (ex2Step2Init k) 0 3) 0 := rfl

/-- Stacked true upstream coefficient vector `Fin 2 × Fin 6 → ℝ` combining `ex2CoeffsOneZero`
(`r = 0`) and `ex2CoeffsTwoZero` (`r = 1`). -/
noncomputable def ex2TrueJointCoeffs (p : Fin 2 × Fin 6) : ℝ :=
  if p.1 = 0 then ex2CoeffsOneZero p.2 else ex2CoeffsTwoZero p.2

lemma ex2TrueJointCoeffs_def (p : Fin 2 × Fin 6) :
    ex2TrueJointCoeffs p = if p.1 = 0 then ex2CoeffsOneZero p.2 else ex2CoeffsTwoZero p.2 := rfl

private theorem deriv_ex2Edges_three_one_eq (x : ℝ) :
    deriv (ex2Edges 3 1) x = 1 - 2.5 * x := by
  rw [ex2Edges_three_one]
  exact (((hasDerivAt_id x).fun_sub ((hasDerivAt_pow 2 x).const_mul 1.25)).congr_deriv
    (by ring)).deriv

private theorem deriv_ex2Edges_three_two_eq (x : ℝ) :
    deriv (ex2Edges 3 2) x = 2.6 * x - 1.8 * x ^ 2 := by
  rw [ex2Edges_three_two]
  exact ((((hasDerivAt_pow 2 x).const_mul 1.3).fun_sub
    ((hasDerivAt_pow 3 x).const_mul 0.6)).congr_deriv (by ring)).deriv

/-- **Full column rank of the `12 × 12` `bridgeDesignMatrix` in Numerical Example 2**: pairing
`ex2SamplePts` with `(x₀ 1, x₀ 2) = (0.2, 1)` and `(1, 1)` produces downstream weight matrix
`[[0.5, 0.8], [-1.5, 0.8]]` of determinant `1.6 ≠ 0`, making `mulVecLin` injective. -/
theorem ex2Step2_bridgeDesignMatrix_mulVecLin_injective :
    Function.Injective
      (bridgeDesignMatrix 2 ex2AugmentedDict ex2Step2Gamma ex2Step2Pts).mulVecLin := by
  let idx : Fin 2 → Fin 6 → Fin 12 := fun s q ↦ ⟨s.1 * 6 + q.1, by omega⟩
  let Γ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0.5 : ℝ), 0.8], ![-1.5, 0.8]]
  have hΓ_inj : Function.Injective Γ.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra hv0
    have hdet : Γ.det ≠ 0 := by
      rw [Matrix.det_fin_two]
      change (0.5 : ℝ) * 0.8 - 0.8 * (-1.5) ≠ 0
      norm_num
    exact hdet ((Matrix.exists_mulVec_eq_zero_iff (M := Γ)).mp ⟨v, hv0, hv⟩)
  have hγ : ∀ (s : Fin 2) (q : Fin 6) (r : Fin 2), ex2Step2Gamma (idx s q) r = Γ s r := by
    rw [Fin.forall_fin_two]
    refine ⟨fun q ↦ Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
      fun q ↦ Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · have h1 : (0 : Fin 2).succ.castSucc = (1 : Fin 4) := rfl
      have hinit : ex2Step2Init (idx 0 q) 1 = 0.2 := by simp [ex2Step2Init_def, idx]
      rw [ex2Step2Gamma_def, h1, hinit, deriv_ex2Edges_three_one_eq]
      change (1 : ℝ) - 2.5 * 0.2 = 0.5
      norm_num
    · have h2 : (1 : Fin 2).succ.castSucc = (2 : Fin 4) := rfl
      have hinit : ex2Step2Init (idx 0 q) 2 = 1 := rfl
      rw [ex2Step2Gamma_def, h2, hinit, deriv_ex2Edges_three_two_eq]
      change (2.6 : ℝ) * 1 - 1.8 * 1 ^ 2 = 0.8
      norm_num
    · have h1 : (0 : Fin 2).succ.castSucc = (1 : Fin 4) := rfl
      have hinit : ex2Step2Init (idx 1 q) 1 = 1 := by simp [ex2Step2Init_def, idx]
      rw [ex2Step2Gamma_def, h1, hinit, deriv_ex2Edges_three_one_eq]
      change (1 : ℝ) - 2.5 * 1 = -1.5
      norm_num
    · have h2 : (1 : Fin 2).succ.castSucc = (2 : Fin 4) := rfl
      have hinit : ex2Step2Init (idx 1 q) 2 = 1 := rfl
      rw [ex2Step2Gamma_def, h2, hinit, deriv_ex2Edges_three_two_eq]
      change (2.6 : ℝ) * 1 - 1.8 * 1 ^ 2 = 0.8
      norm_num
  refine bridgeDesignMatrix_mulVecLin_injective_of_product idx Γ ex2SamplePts hγ
    (fun s q ↦ ?_) hΓ_inj ex2AugmentedDict_mulVecLin_injective
  simp only [ex2Step2Pts_def, ex2Step2Init_def, Matrix.cons_val_zero, idx]
  congr 1; ext; dsimp only; omega

/-- **Concrete Step 2 joint recovery for Numerical Example 2**: every Euclidean least-squares
minimizer `α_hat` of `(bridgeDesignMatrix 2 ex2AugmentedDict ex2Step2Gamma ex2Step2Pts,
WithLp.toLp 2 ex2Step2Meas)` recovers both `ex2CoeffsOneZero` and `ex2CoeffsTwoZero` uniquely. -/
theorem ex2_step2_joint_recovery {α_hat : EuclideanSpace ℝ (Fin 2 × Fin 6)}
    (hsol : (bridgeDesignMatrix 2 ex2AugmentedDict ex2Step2Gamma ex2Step2Pts).IsLeastSquaresSol
      (WithLp.toLp 2 ex2Step2Meas) α_hat) :
    (fun ℓ ↦ α_hat.ofLp (0, ℓ)) = ex2CoeffsOneZero ∧
      (fun ℓ ↦ α_hat.ofLp (1, ℓ)) = ex2CoeffsTwoZero := by
  have heq : α_hat.ofLp = ex2TrueJointCoeffs := by
    refine eq_of_isLeastSquaresSol_bridgeDesignMatrix ex2AugmentedDict ex2Step2Gamma ex2Step2Pts
      ex2Step2Meas ex2TrueJointCoeffs (fun k ↦ ?_)
      ex2Step2_bridgeDesignMatrix_mulVecLin_injective hsol
    rw [ex2Step2Meas_def, diamondDigraph_iteratedDeriv_two_three_zero contDiff_ex2Edges,
      Fin.sum_univ_two, ex2Edges_one_zero_eq_dictComb, ex2Edges_two_zero_eq_dictComb]
    rfl
  rw [heq]
  exact ⟨funext fun ℓ ↦ by simp [ex2TrueJointCoeffs_def],
    funext fun ℓ ↦ by simp [ex2TrueJointCoeffs_def]⟩

end NumericalExample2

end Papers.arxiv_2603_03943
