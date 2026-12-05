module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marvin Schwiering, Timo Ziegler, Lennart
   Binkowski, Benjamin Sambale, "Exhaustive and feasible parametrisation with applications to
   the travelling salesperson problem", arXiv:2604.24297, https://arxiv.org/abs/2604.24297.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24297.Tsp
import Mathlib.Tactic.NormNum

/-!
# Exhaustive TSP Quantum Circuits (Corollaries 5 and 7) and Non-Vacuity Witnesses

This module compiles the abstract pipeline theorem (`main_theorem`) and the bubble sort and binary
insertion generating sequences into concrete gate-level `Cslib.Quantum.Circuit` constructions for
the Travelling Salesperson Problem, establishing Corollaries 5 and 7 of Schwiering, Ziegler,
Binkowski, and Sambale (`arXiv:2604.24297`):

* **Corollary 5 (`corollary:ExhaustiveBubbleSortCircuit`, `main.tex:689-691`):**
  an exhaustively parametrised, feasibility-respecting quantum circuit for the `n`-city TSP with
  `(n - 1) (n - 2) / 2` parameters respecting the star-augmented nearest-neighbour architecture
  `starAugmentedChain ((n - 1) * r)` (Figure 4, `main.tex:651-687`), in both the twofold one-hot
  `(n - 1)²`-encoding and the compact `(n - 1) ⌈log₂(n - 1)⌉`-encoding.
* **Corollary 7 (`corollary:ExhaustiveTBDCircuit`, `main.tex:747-749`):**
  an exhaustively parametrised, feasibility-respecting quantum circuit for the `n`-city TSP with
  `∑_{i = 2}^n ⌈log₂ i⌉` parameters (and the reduced `∑_{i = 2}^{n - 1} ⌈log₂ i⌉` variant of
  Section 5.3), compiled to 1-ancilla Fredkin circuits.
* **End-to-end TSP optimality & non-vacuity witnesses:**
  optimality reachability for arbitrary `TspInstance n`, together with concrete non-degenerate
  witnesses for `n = 4` cities showing strict parameter savings (`5 < 6` at `n = 4`) and
  non-trivial feasible/infeasible separation.

## Main definitions

* `Papers.arxiv_2604_24297.ancillaFeasible`: feasible strings embedded with ancilla `|0⟩`.
* `Papers.arxiv_2604_24297.ancillaPipelineCircuit`: gate-level 1-ancilla compiler realizing
  `pipelineUnitary` from a family of controlled-involution circuits.
* `Papers.arxiv_2604_24297.tspBubbleSortCircuit`,
  `Papers.arxiv_2604_24297.tspBubbleSortCircuitReduced`: gate-level 1-ancilla bubble-sort TSP
  circuits.
* `Papers.arxiv_2604_24297.tspBinaryInsertionCircuit`: gate-level 1-ancilla binary-insertion
  TSP circuit.

## Main results

* `Papers.arxiv_2604_24297.ancillaPipelineCircuit_eval`,
  `Papers.arxiv_2604_24297.ancillaPipelineCircuit_exhaustive_and_feasible`,
  `Papers.arxiv_2604_24297.ancillaPipelineCircuit_respectsArch`: gate-level soundness and
  hardware-architecture preservation for the 1-ancilla pipeline compiler.
* `Papers.arxiv_2604_24297.corollary_exhaustive_bubble_sort_circuit_generic`,
  `Papers.arxiv_2604_24297.corollary_exhaustive_bubble_sort_circuit_oneHot`,
  `Papers.arxiv_2604_24297.corollary_exhaustive_bubble_sort_circuit_binary`:
  Corollary 5 (`corollary:ExhaustiveBubbleSortCircuit`, `main.tex:689-691`).
* `Papers.arxiv_2604_24297.corollary_exhaustive_binary_insertion_circuit_generic`,
  `Papers.arxiv_2604_24297.corollary_exhaustive_binary_insertion_circuit_oneHot`,
  `Papers.arxiv_2604_24297.corollary_exhaustive_binary_insertion_circuit_binary`:
  Corollary 7 (`corollary:ExhaustiveTBDCircuit`, `main.tex:747-749`).
* `Papers.arxiv_2604_24297.tsp_optimal_tour_reachable_reduced_bubbleSort`,
  `Papers.arxiv_2604_24297.tsp_optimal_tour_reachable_binaryInsertion`: exact optimal-tour
  reachability for any `TspInstance n`.
* `Papers.arxiv_2604_24297.nonvacuity_bubbleSort_tsp4`,
  `Papers.arxiv_2604_24297.nonvacuity_binaryInsertion_tsp4`: concrete non-degenerate witnesses.
-/

public section

namespace Papers.arxiv_2604_24297

open Cslib.Quantum Matrix

/-! ### 1-ancilla gate-level pipeline compiler -/

/-- Feasible bit strings on an `(m + 1)`-qubit register whose ancilla qubit `Fin.last m` is `0`
(`false`) and whose data register `Fin.init y` lies in `F ⊆ {0, 1}^m`. -/
def ancillaFeasible {m : ℕ} (F : Set (Fin m → Bool)) : Set (Fin (m + 1) → Bool) :=
  { y | y (Fin.last m) = false ∧ Fin.init y ∈ F }

/-- Membership characterization for `ancillaFeasible F`. -/
theorem mem_ancillaFeasible_iff {m : ℕ} {F : Set (Fin m → Bool)} {y : Fin (m + 1) → Bool} :
    y ∈ ancillaFeasible F ↔ y (Fin.last m) = false ∧ Fin.init y ∈ F :=
  Iff.rfl

/-- Embedding a feasible state `ψ ∈ feasibleSubspace F` with ancilla `|0⟩` lands in
`feasibleSubspace (ancillaFeasible F)`. -/
theorem ancillaEmbed_mem_feasibleSubspace {m : ℕ} {F : Set (Fin m → Bool)} {ψ : Qubits m}
    (hψ : ψ ∈ feasibleSubspace F) :
    ancillaEmbed false ψ ∈ feasibleSubspace (ancillaFeasible F) := by
  rw [mem_feasibleSubspace_iff] at hψ ⊢
  intro y hy
  rw [ancillaEmbed_apply]
  by_cases ha : y (Fin.last m) = false
  · have hinit : Fin.init y ∉ F := fun hF => hy ⟨ha, hF⟩
    simp [ha, hψ (Fin.init y) hinit]
  · simp [ha]

/-- Body of the 1-ancilla gate-level pipeline circuit: sequentially applies
`ancillaExpCircuit m (C 0) (θ 0), …, ancillaExpCircuit m (C (d - 1)) (θ (d - 1))`. -/
noncomputable def ancillaPipelineBody {m : ℕ} :
    {d : ℕ} → (Fin d → Circuit (m + 1)) → (Fin d → ℝ) → Circuit (m + 1)
  | 0, _, _ => []
  | d + 1, C, θ =>
      ancillaPipelineBody (fun i => C i.castSucc) (fun i => θ i.castSucc) ++
        ancillaExpCircuit m (C (Fin.last d)) (θ (Fin.last d))

/-- Full 1-ancilla gate-level pipeline circuit preparing `|x₀⟩ ⊗ |0⟩` with Pauli-X gates and then
applying the `d` exponentiated-involution ancilla gadgets (`main.tex:571, 579, 611-621`). -/
noncomputable def ancillaPipelineCircuit {m d : ℕ} (x₀ : Fin m → Bool)
    (C : Fin d → Circuit (m + 1)) (θ : Fin d → ℝ) : Circuit (m + 1) :=
  pauliXPrepCircuit x₀ ++ ancillaPipelineBody C θ

/-- Evaluating `ancillaPipelineBody` on `|ψ⟩ ⊗ |0⟩` realizes `pipelineProduct H hH θ` on the data
register while returning the ancilla unentangled in `|0⟩`. -/
theorem ancillaPipelineBody_eval {m : ℕ} :
    ∀ {d : ℕ} (H : Fin d → unitaryGroup (Fin m → Bool) ℂ) (hH : ∀ i, H i * H i = 1)
      (C : Fin d → Circuit (m + 1)) (_hC : ∀ i, (C i).matrix = controlledAncilla (H i))
      (θ : Fin d → ℝ) (ψ : Qubits m),
      (ancillaPipelineBody C θ).eval (ancillaEmbed false ψ) =
        ancillaEmbed false (unitaryEquiv (pipelineProduct H hH θ) ψ)
  | 0, H, hH, _, _, θ, ψ => by
      simp [ancillaPipelineBody, pipelineProduct_zero]
  | d + 1, H, hH, C, hC, θ, ψ => by
      rw [ancillaPipelineBody, Circuit.eval_append,
        ancillaPipelineBody_eval (fun i => H i.castSucc) (fun i => hH i.castSucc)
          (fun i => C i.castSucc) (fun i => hC i.castSucc) (fun i => θ i.castSucc) ψ,
        ancillaExpCircuit_eval (H (Fin.last d)) (hH (Fin.last d)) (C (Fin.last d))
          (hC (Fin.last d)) (θ (Fin.last d)),
        pipelineProduct_succ, unitaryEquiv_mul]

/-- Evaluating `ancillaPipelineCircuit x₀ C θ` on `|0^{m + 1}⟩` prepares
`(pipelineUnitary H hH (pauliXPrep x₀) θ |0^m⟩) ⊗ |0⟩`. -/
theorem ancillaPipelineCircuit_eval {m d : ℕ} (H : Fin d → unitaryGroup (Fin m → Bool) ℂ)
    (hH : ∀ i, H i * H i = 1) (x₀ : Fin m → Bool) (C : Fin d → Circuit (m + 1))
    (hC : ∀ i, (C i).matrix = controlledAncilla (H i)) (θ : Fin d → ℝ) :
    (ancillaPipelineCircuit x₀ C θ).eval (ket (zeroBits (m + 1))) =
      ancillaEmbed false
        (unitaryEquiv (pipelineUnitary H hH (pauliXPrep x₀) θ) (ket (zeroBits m))) := by
  rw [ancillaPipelineCircuit, Circuit.eval_append, pauliXPrepCircuit_eval,
    ancillaPipelineBody_eval H hH C hC θ (ket x₀), unitaryEquiv_pipelineUnitary,
    pauliXPrep_eval_ket_zero]

/-- Hardware connectivity preservation for `ancillaPipelineBody`. -/
theorem ancillaPipelineBody_respectsArch {m : ℕ} {G : SimpleGraph (Fin (m + 1))} :
    ∀ {d : ℕ} (C : Fin d → Circuit (m + 1)) (_hC : ∀ i, RespectsArch G (C i)) (θ : Fin d → ℝ),
      RespectsArch G (ancillaPipelineBody C θ)
  | 0, _, _, _ => by simp [ancillaPipelineBody]
  | d + 1, C, hC, θ => by
      rw [ancillaPipelineBody, respectsArch_append]
      exact ⟨ancillaPipelineBody_respectsArch (fun i => C i.castSucc)
          (fun i => hC i.castSucc) (fun i => θ i.castSucc),
        ancillaExpCircuit_respectsArch (hC (Fin.last d)) (θ (Fin.last d))⟩

/-- Hardware connectivity preservation for `ancillaPipelineCircuit`: if every controlled-involution
subcircuit `C i` respects `G`, then the entire parametrised circuit respects `G` for all `θ`. -/
theorem ancillaPipelineCircuit_respectsArch {m d : ℕ} {G : SimpleGraph (Fin (m + 1))}
    (x₀ : Fin m → Bool) (C : Fin d → Circuit (m + 1)) (hC : ∀ i, RespectsArch G (C i))
    (θ : Fin d → ℝ) :
    RespectsArch G (ancillaPipelineCircuit x₀ C θ) := by
  rw [ancillaPipelineCircuit, respectsArch_append]
  exact ⟨pauliXPrepCircuit_respectsArch G x₀, ancillaPipelineBody_respectsArch C hC θ⟩

/-- **Gate-level 1-ancilla compilation of Theorem 4 (`main.tex:540-579`):**
if the abstract `d`-parameter pipeline unitary `pipelineUnitary H hH (pauliXPrep x₀)` is
exhaustively parametrised and feasibility-respecting for `F`, and each `C i` implements
`C(H i)`, then the compiled `(m + 1)`-qubit gate-level circuit `ancillaPipelineCircuit x₀ C` is
exhaustively parametrised and feasibility-respecting for `ancillaFeasible F` (with the ancilla
qubit returned unentangled in `|0⟩`). -/
theorem ancillaPipelineCircuit_exhaustive_and_feasible {m d : ℕ}
    (F : Set (Fin m → Bool)) (H : Fin d → unitaryGroup (Fin m → Bool) ℂ)
    (hH : ∀ i, H i * H i = 1) (x₀ : Fin m → Bool)
    (hmain : IsExhaustivelyParametrised F (pipelineUnitary H hH (pauliXPrep x₀)) ∧
      IsFeasibilityRespecting F (pipelineUnitary H hH (pauliXPrep x₀)))
    (C : Fin d → Circuit (m + 1)) (hC : ∀ i, (C i).matrix = controlledAncilla (H i)) :
    IsExhaustivelyParametrised (ancillaFeasible F)
        (fun θ => (ancillaPipelineCircuit x₀ C θ).matrix) ∧
      IsFeasibilityRespecting (ancillaFeasible F)
        (fun θ => (ancillaPipelineCircuit x₀ C θ).matrix) := by
  constructor
  · rw [isExhaustivelyParametrised_iff]
    intro y hy
    obtain ⟨hy_last, hy_init⟩ := hy
    obtain ⟨θ, hθ⟩ := isExhaustivelyParametrised_iff.mp hmain.1 (Fin.init y) hy_init
    refine ⟨θ, ?_⟩
    change ‖inner ℂ (ket y) ((ancillaPipelineCircuit x₀ C θ).eval (ket (zeroBits (m + 1))))‖ = 1
    rw [ancillaPipelineCircuit_eval H hH x₀ C hC θ, inner_ket_eq_ofLp, ancillaEmbed_apply,
      hy_last]
    simpa [inner_ket_eq_ofLp] using hθ
  · rw [isFeasibilityRespecting_iff_mem_feasibleSubspace]
    intro θ
    change (ancillaPipelineCircuit x₀ C θ).eval (ket (zeroBits (m + 1))) ∈
      feasibleSubspace (ancillaFeasible F)
    rw [ancillaPipelineCircuit_eval H hH x₀ C hC θ]
    exact ancillaEmbed_mem_feasibleSubspace
      ((isFeasibilityRespecting_iff_mem_feasibleSubspace F _).mp hmain.2 θ)

private theorem isExhaustivelyParametrised_cast {m d₁ d₂ : ℕ} (hd : d₁ = d₂)
    {F : Set (Fin m → Bool)} {V : (Fin d₁ → ℝ) → unitaryGroup (Fin m → Bool) ℂ}
    (hV : IsExhaustivelyParametrised F V) :
    IsExhaustivelyParametrised F (fun θ : Fin d₂ → ℝ => V (θ ∘ Fin.cast hd)) := by
  subst hd
  exact hV

private theorem isFeasibilityRespecting_cast {m d₁ d₂ : ℕ} (hd : d₁ = d₂)
    {F : Set (Fin m → Bool)} {V : (Fin d₁ → ℝ) → unitaryGroup (Fin m → Bool) ℂ}
    (hV : IsFeasibilityRespecting F V) :
    IsFeasibilityRespecting F (fun θ : Fin d₂ → ℝ => V (θ ∘ Fin.cast hd)) := by
  subst hd
  exact hV

/-! ### Generic TSP pipeline instantiation on `subregisterFeasible enc layout` -/

/-- Applying Theorem 4 to any generating sequence of involutions `h : Fin d → S_m` via the
subregister representation yields an exhaustively parametrised and feasibility-respecting
`d`-parameter unitary circuit for `subregisterFeasible enc layout`. -/
theorem subregister_pipeline_main_theorem {m r d : ℕ} (enc : Fin m ↪ (Fin r → Bool))
    (layout : Fin m × Fin r ≃ Fin (m * r))
    (h : Fin d → Equiv.Perm (Fin m)) (hgen : IsGeneratingSequence h)
    (hinv : IsInvolutionSequence h) :
    IsExhaustivelyParametrised (subregisterFeasible enc layout)
        (pipelineUnitary (fun i => subregisterRep layout (h i))
          (fun i => subregisterRep_mul_self layout (hinv.mul_self i))
          (pauliXPrep (encodePerm enc layout 1))) ∧
      IsFeasibilityRespecting (subregisterFeasible enc layout)
        (pipelineUnitary (fun i => subregisterRep layout (h i))
          (fun i => subregisterRep_mul_self layout (hinv.mul_self i))
          (pauliXPrep (encodePerm enc layout 1))) := by
  let _ := subregisterMulAction enc layout
  let _ := subregisterMulAction_isPretransitive enc layout
  exact main_theorem (subregisterFeasible enc layout) h hgen
    (fun i => subregisterRep layout (h i))
    (fun i => subregisterRep_mul_self layout (hinv.mul_self i))
    (fun i x => subregisterRep_eval_ket enc layout (h i) x)
    (pauliXPrep (encodePerm enc layout 1))
    ⟨encodePerm enc layout 1, encodePerm_mem_subregisterFeasible enc layout 1, 1, by simp⟩

/-! ### Corollary 5: Bubble Sort TSP Circuit on Star-Augmented Nearest-Neighbour Architectures -/

/-- The `idx`-th controlled-`SWAP` (Fredkin) subcircuit for the bubble sort sequence `Δ_m`
(`main.tex:644-650`). -/
noncomputable def bubbleSortFredkinStep {m r : ℕ} (layout : Fin m × Fin r ≃ Fin (m * r))
    (idx : Fin (m * (m - 1) / 2)) : Circuit (m * r + 1) :=
  let k : Fin (m - 1) := Classical.choose (bubbleSortSeq_isAdjTransposition m idx)
  subregisterFredkinCircuit layout ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩
    (fun h => by have := congrArg Fin.val h; dsimp at this; omega)

/-- Each `bubbleSortFredkinStep` realizes `C(subregisterRep layout (bubbleSortSeq m idx))`. -/
theorem bubbleSortFredkinStep_matrix {m r : ℕ} (layout : Fin m × Fin r ≃ Fin (m * r))
    (idx : Fin (m * (m - 1) / 2)) :
    (bubbleSortFredkinStep layout idx).matrix =
      controlledAncilla (subregisterRep layout (bubbleSortSeq m idx)) := by
  unfold bubbleSortFredkinStep
  rw [subregisterFredkinCircuit_matrix]
  have hk := Classical.choose_spec (bubbleSortSeq_isAdjTransposition m idx)
  set k := Classical.choose (bubbleSortSeq_isAdjTransposition m idx)
  have hswap : Equiv.swap (⟨k.val, by omega⟩ : Fin m) (⟨k.val + 1, by omega⟩ : Fin m) =
      adjTransposition k := by
    ext j
    by_cases h1 : j.val = k.val
    · have hj : j = ⟨k.val, by omega⟩ := Fin.ext h1
      rw [hj, Equiv.swap_apply_left, adjTransposition_apply_left]
    · by_cases h2 : j.val = k.val + 1
      · have hj : j = ⟨k.val + 1, by omega⟩ := Fin.ext h2
        rw [hj, Equiv.swap_apply_right, adjTransposition_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne (fun h => h1 (congrArg Fin.val h))
            (fun h => h2 (congrArg Fin.val h)), adjTransposition_apply_of_ne k h1 h2]
  rw [hswap, ← hk]

/-- In column-major layout, every `bubbleSortFredkinStep` respects the star-augmented
nearest-neighbour architecture `starAugmentedChain (m * r)` (`figure:Connectivity`,
`main.tex:647-687`). -/
theorem bubbleSortFredkinStep_colMajor_respectsArch {m r : ℕ} (idx : Fin (m * (m - 1) / 2)) :
    RespectsArch (starAugmentedChain (m * r))
      (bubbleSortFredkinStep (colMajorEquiv m r) idx) :=
  subregisterFredkinCircuit_colMajor_adj_respectsArch _

/-- Gate-level 1-ancilla bubble sort TSP circuit for `m` subregisters of width `r` with
`m (m - 1) / 2` parameters (`main.tex:644-691`). -/
noncomputable def tspBubbleSortCircuit {m r : ℕ} (enc : Fin m ↪ (Fin r → Bool))
    (layout : Fin m × Fin r ≃ Fin (m * r)) (θ : Fin (m * (m - 1) / 2) → ℝ) :
    Circuit (m * r + 1) :=
  ancillaPipelineCircuit (encodePerm enc layout 1) (bubbleSortFredkinStep layout) θ

private theorem reduced_bubble_param_eq (n : ℕ) :
    (n - 1) * (n - 1 - 1) / 2 = (n - 1) * (n - 2) / 2 := by
  have h : n - 1 - 1 = n - 2 := by omega
  rw [h]

/-- Reduced `n`-city bubble sort TSP circuit on `(n - 1) * r + 1` qubits in column-major layout
with exact parameter count `(n - 1) (n - 2) / 2` (`corollary:ExhaustiveBubbleSortCircuit`,
`main.tex:689-691`). -/
noncomputable def tspBubbleSortCircuitReduced (n r : ℕ) (enc : Fin (n - 1) ↪ (Fin r → Bool))
    (θ : Fin ((n - 1) * (n - 2) / 2) → ℝ) : Circuit ((n - 1) * r + 1) :=
  tspBubbleSortCircuit enc (colMajorEquiv (n - 1) r)
    (θ ∘ Fin.cast (reduced_bubble_param_eq n))

/-- Data-register unitary version of the bubble sort TSP circuit for `m` subregisters
(`m (m - 1) / 2` parameters). -/
theorem tspBubbleSort_unitary_exhaustive_and_feasible {m r : ℕ} (enc : Fin m ↪ (Fin r → Bool))
    (layout : Fin m × Fin r ≃ Fin (m * r)) :
    IsExhaustivelyParametrised (subregisterFeasible enc layout)
        (pipelineUnitary (fun i => subregisterRep layout (bubbleSortSeq m i))
          (fun i => subregisterRep_mul_self layout ((bubbleSortSeq_isInvolution m).mul_self i))
          (pauliXPrep (encodePerm enc layout 1))) ∧
      IsFeasibilityRespecting (subregisterFeasible enc layout)
        (pipelineUnitary (fun i => subregisterRep layout (bubbleSortSeq m i))
          (fun i => subregisterRep_mul_self layout ((bubbleSortSeq_isInvolution m).mul_self i))
          (pauliXPrep (encodePerm enc layout 1))) :=
  subregister_pipeline_main_theorem enc layout (bubbleSortSeq m)
    (bubbleSortSeq_isGeneratingSequence m) (bubbleSortSeq_isInvolution m)

/-- **Corollary 5 (`corollary:ExhaustiveBubbleSortCircuit`, `main.tex:689-691`), generic
encoding:** for the `n`-city TSP in the reduced `(n - 1)`-subregister formulation with any
injective `r`-bit city encoding `enc`, the gate-level 1-ancilla circuit
`tspBubbleSortCircuitReduced n r enc` has `(n - 1) (n - 2) / 2` parameters, is exhaustively
parametrised and feasibility-respecting for
`ancillaFeasible (subregisterFeasible enc (colMajorEquiv (n - 1) r))`, and respects the
star-augmented nearest-neighbour architecture `starAugmentedChain ((n - 1) * r)` for all
parameter choices `θ`. -/
theorem corollary_exhaustive_bubble_sort_circuit_generic (n r : ℕ)
    (enc : Fin (n - 1) ↪ (Fin r → Bool)) :
    IsExhaustivelyParametrised
        (ancillaFeasible (subregisterFeasible enc (colMajorEquiv (n - 1) r)))
        (fun θ : Fin ((n - 1) * (n - 2) / 2) → ℝ =>
          (tspBubbleSortCircuitReduced n r enc θ).matrix) ∧
      IsFeasibilityRespecting
        (ancillaFeasible (subregisterFeasible enc (colMajorEquiv (n - 1) r)))
        (fun θ : Fin ((n - 1) * (n - 2) / 2) → ℝ =>
          (tspBubbleSortCircuitReduced n r enc θ).matrix) ∧
      ∀ θ : Fin ((n - 1) * (n - 2) / 2) → ℝ,
        RespectsArch (starAugmentedChain ((n - 1) * r))
          (tspBubbleSortCircuitReduced n r enc θ) := by
  have hmain := ancillaPipelineCircuit_exhaustive_and_feasible
    (subregisterFeasible enc (colMajorEquiv (n - 1) r))
    (fun i => subregisterRep (colMajorEquiv (n - 1) r) (bubbleSortSeq (n - 1) i))
    (fun i => subregisterRep_mul_self (colMajorEquiv (n - 1) r)
      ((bubbleSortSeq_isInvolution (n - 1)).mul_self i))
    (encodePerm enc (colMajorEquiv (n - 1) r) 1)
    (tspBubbleSort_unitary_exhaustive_and_feasible enc (colMajorEquiv (n - 1) r))
    (bubbleSortFredkinStep (colMajorEquiv (n - 1) r))
    (bubbleSortFredkinStep_matrix (colMajorEquiv (n - 1) r))
  exact ⟨isExhaustivelyParametrised_cast (reduced_bubble_param_eq n) hmain.1,
    isFeasibilityRespecting_cast (reduced_bubble_param_eq n) hmain.2,
    fun θ => ancillaPipelineCircuit_respectsArch
      (encodePerm enc (colMajorEquiv (n - 1) r) 1)
      (bubbleSortFredkinStep (colMajorEquiv (n - 1) r))
      (bubbleSortFredkinStep_colMajor_respectsArch (m := n - 1) (r := r))
      (θ ∘ Fin.cast (reduced_bubble_param_eq n))⟩

/-- **Corollary 5 (`corollary:ExhaustiveBubbleSortCircuit`, `main.tex:689-691`), twofold one-hot
`(n - 1)²`-encoding:** for the `n`-city TSP, there exists a gate-level 1-ancilla quantum circuit
with `(n - 1) (n - 2) / 2` parameters on `(n - 1)² + 1` qubits that is exhaustively parametrised
and feasibility-respecting for `oneHotFeasible (n - 1)` and respects the star-augmented
nearest-neighbour architecture `starAugmentedChain ((n - 1) * (n - 1))`. -/
theorem corollary_exhaustive_bubble_sort_circuit_oneHot (n : ℕ) :
    ∃ C : (Fin ((n - 1) * (n - 2) / 2) → ℝ) → Circuit ((n - 1) * (n - 1) + 1),
      IsExhaustivelyParametrised
          (ancillaFeasible (oneHotFeasible (n - 1) (colMajorEquiv (n - 1) (n - 1))))
          (fun θ => (C θ).matrix) ∧
        IsFeasibilityRespecting
          (ancillaFeasible (oneHotFeasible (n - 1) (colMajorEquiv (n - 1) (n - 1))))
          (fun θ => (C θ).matrix) ∧
        ∀ θ, RespectsArch (starAugmentedChain ((n - 1) * (n - 1))) (C θ) :=
  ⟨tspBubbleSortCircuitReduced n (n - 1) (oneHotCityEnc (n - 1)),
    corollary_exhaustive_bubble_sort_circuit_generic n (n - 1) (oneHotCityEnc (n - 1))⟩

/-- **Corollary 5 (`corollary:ExhaustiveBubbleSortCircuit`, `main.tex:689-691`), compact
`(n - 1) ⌈log₂(n - 1)⌉`-encoding:** for the `n`-city TSP, there exists a gate-level 1-ancilla
quantum circuit with `(n - 1) (n - 2) / 2` parameters on `(n - 1) ⌈log₂(n - 1)⌉ + 1` qubits that
is exhaustively parametrised and feasibility-respecting for `binaryFeasible (n - 1)` and respects
`starAugmentedChain ((n - 1) * Nat.clog 2 (n - 1))`. -/
theorem corollary_exhaustive_bubble_sort_circuit_binary (n : ℕ) :
    ∃ C : (Fin ((n - 1) * (n - 2) / 2) → ℝ) → Circuit ((n - 1) * Nat.clog 2 (n - 1) + 1),
      IsExhaustivelyParametrised
          (ancillaFeasible
            (binaryFeasible (n - 1) (colMajorEquiv (n - 1) (Nat.clog 2 (n - 1)))))
          (fun θ => (C θ).matrix) ∧
        IsFeasibilityRespecting
          (ancillaFeasible
            (binaryFeasible (n - 1) (colMajorEquiv (n - 1) (Nat.clog 2 (n - 1)))))
          (fun θ => (C θ).matrix) ∧
        ∀ θ, RespectsArch (starAugmentedChain ((n - 1) * Nat.clog 2 (n - 1))) (C θ) :=
  ⟨tspBubbleSortCircuitReduced n (Nat.clog 2 (n - 1)) (binaryCityEnc (n - 1)),
    corollary_exhaustive_bubble_sort_circuit_generic n (Nat.clog 2 (n - 1))
      (binaryCityEnc (n - 1))⟩

/-! ### Corollary 7: Binary Insertion TSP Circuit (`∑_{i = 2}^n ⌈log₂ i⌉` parameters) -/

/-- Explicit decomposition of every element of `binaryInsertionSeq m` into its constituent list of
disjoint transpositions `(a, b)` (`a ≠ b`) (`main.tex:737-743`). -/
def binaryInsertionSwapPairs :
    (m : ℕ) → Fin (binaryInsertionLen m) → List { p : Fin m × Fin m // p.1 ≠ p.2 }
  | 0 => fun i => (Fin.cast binaryInsertionLen_zero i).elim0
  | 1 => fun i => (Fin.cast binaryInsertionLen_one i).elim0
  | n + 2 =>
      (Fin.append
          (fun i =>
            (binaryInsertionSwapPairs (n + 1) i).map fun p =>
              ⟨(p.1.1.succ, p.1.2.succ), fun h => p.2 (Fin.succ_injective _ h)⟩)
          (fun k =>
            (List.finRange (binaryShiftCount (n + 2) k.val)).map
              fun (j : Fin (binaryShiftCount (n + 2) k.val)) =>
                have hs : 2 ^ k.val < n + 2 := (Nat.lt_clog_iff_pow_lt one_lt_two).mp k.isLt
                have hpos : 0 < 2 ^ k.val := Nat.two_pow_pos k.val
                have hm : binaryShiftCount (n + 2) k.val ≤ n + 2 - 2 ^ k.val := min_le_left _ _
                have hj : j.val < binaryShiftCount (n + 2) k.val := j.isLt
                have h2 : j.val + 2 ^ k.val < n + 2 := by omega
                ⟨(⟨j.val, by omega⟩, ⟨j.val + 2 ^ k.val, h2⟩),
                  fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩)) ∘
        Fin.cast (binaryInsertionLen_succ_succ n)

private theorem embedPermSucc_swap {n : ℕ} (a b : Fin n) :
    embedPermSucc (Equiv.swap a b) = Equiv.swap a.succ b.succ := by
  ext j
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [embedPermSucc_apply_zero]
    symm
    exact congrArg Fin.val
      (Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero a).symm (Fin.succ_ne_zero b).symm)
  · rw [embedPermSucc_apply_succ]
    by_cases hia : i = a
    · subst hia; simp
    · by_cases hib : i = b
      · subst hib; simp
      · have h1 : i.succ ≠ a.succ := fun h => hia (Fin.succ_injective _ h)
        have h2 : i.succ ≠ b.succ := fun h => hib (Fin.succ_injective _ h)
        rw [Equiv.swap_apply_of_ne_of_ne hia hib, Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- The reversed product of transpositions in `binaryInsertionSwapPairs m idx` equals
`binaryInsertionSeq m idx`. -/
theorem binaryInsertionSwapPairs_prod :
    ∀ (m : ℕ) (idx : Fin (binaryInsertionLen m)),
      ((binaryInsertionSwapPairs m idx).reverse.map fun p => Equiv.swap p.1.1 p.1.2).prod =
        binaryInsertionSeq m idx
  | 0, idx => (Fin.cast binaryInsertionLen_zero idx).elim0
  | 1, idx => (Fin.cast binaryInsertionLen_one idx).elim0
  | n + 2, idx => by
      let u : Fin (binaryInsertionLen (n + 1) + Nat.clog 2 (n + 2)) →
          List { p : Fin (n + 2) × Fin (n + 2) // p.1 ≠ p.2 } :=
        Fin.append
          (fun i =>
            (binaryInsertionSwapPairs (n + 1) i).map fun p =>
              ⟨(p.1.1.succ, p.1.2.succ), fun h => p.2 (Fin.succ_injective _ h)⟩)
          (fun k =>
            (List.finRange (binaryShiftCount (n + 2) k.val)).map
              fun (j : Fin (binaryShiftCount (n + 2) k.val)) =>
                have hs : 2 ^ k.val < n + 2 := (Nat.lt_clog_iff_pow_lt one_lt_two).mp k.isLt
                have hpos : 0 < 2 ^ k.val := Nat.two_pow_pos k.val
                have hm : binaryShiftCount (n + 2) k.val ≤ n + 2 - 2 ^ k.val := min_le_left _ _
                have hj : j.val < binaryShiftCount (n + 2) k.val := j.isLt
                have h2 : j.val + 2 ^ k.val < n + 2 := by omega
                ⟨(⟨j.val, by omega⟩, ⟨j.val + 2 ^ k.val, h2⟩),
                  fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩)
      rw [binaryInsertionSeq_succ_succ]
      change ((u (Fin.cast (binaryInsertionLen_succ_succ n) idx)).reverse.map
          fun p => Equiv.swap p.1.1 p.1.2).prod =
        (Fin.append (fun i => embedPermSucc (binaryInsertionSeq (n + 1) i))
          (binaryShiftPerm (n + 2))) (Fin.cast (binaryInsertionLen_succ_succ n) idx)
      refine Fin.addCases (fun a => ?_) (fun b => ?_)
        (Fin.cast (binaryInsertionLen_succ_succ n) idx)
      · dsimp only [u]
        rw [Fin.append_left, Fin.append_left, ← binaryInsertionSwapPairs_prod (n + 1) a,
          map_list_prod, ← List.map_reverse, List.map_map, List.map_map]
        congr 1
        refine List.map_congr_left fun p _ => ?_
        exact (embedPermSucc_swap p.1.1 p.1.2).symm
      · dsimp only [u]
        rw [Fin.append_right, Fin.append_right, binaryShiftPerm_eq_prod_swaps (n + 2) b,
          ← List.map_reverse, List.map_map]
        rfl

/-- The `idx`-th controlled-involution Fredkin subcircuit for the binary insertion sequence `Ξ_m`
(`equation:InvolutionRepresentation`, `main.tex:740-743`). -/
noncomputable def binaryInsertionFredkinStep {m r : ℕ} (layout : Fin m × Fin r ≃ Fin (m * r))
    (idx : Fin (binaryInsertionLen m)) : Circuit (m * r + 1) :=
  (binaryInsertionSwapPairs m idx).flatMap fun p =>
    subregisterFredkinCircuit layout p.1.1 p.1.2 p.2

/-- Each `binaryInsertionFredkinStep` realizes
`C(subregisterRep layout (binaryInsertionSeq m idx))`. -/
theorem binaryInsertionFredkinStep_matrix {m r : ℕ} (layout : Fin m × Fin r ≃ Fin (m * r))
    (idx : Fin (binaryInsertionLen m)) :
    (binaryInsertionFredkinStep layout idx).matrix =
      controlledAncilla (subregisterRep layout (binaryInsertionSeq m idx)) := by
  rw [← binaryInsertionSwapPairs_prod m idx]
  have hfold : ∀ l : List { p : Fin m × Fin m // p.1 ≠ p.2 },
      Circuit.matrix (l.flatMap fun p => subregisterFredkinCircuit layout p.1.1 p.1.2 p.2) =
        controlledAncilla
          (subregisterRep layout (l.reverse.map fun p => Equiv.swap p.1.1 p.1.2).prod) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.flatMap_cons, Circuit.matrix_append, ih, subregisterFredkinCircuit_matrix,
        List.reverse_cons, List.map_append, List.map_singleton, List.prod_append,
        List.prod_singleton, subregisterRep_mul, controlledAncilla_mul]
  exact hfold (binaryInsertionSwapPairs m idx)

/-- Gate-level 1-ancilla binary insertion TSP circuit for `m` subregisters of width `r` with
`binaryInsertionLen m = ∑_{i = 2}^m ⌈log₂ i⌉` parameters (`main.tex:729-749`). -/
noncomputable def tspBinaryInsertionCircuit {m r : ℕ} (enc : Fin m ↪ (Fin r → Bool))
    (layout : Fin m × Fin r ≃ Fin (m * r)) (θ : Fin (binaryInsertionLen m) → ℝ) :
    Circuit (m * r + 1) :=
  ancillaPipelineCircuit (encodePerm enc layout 1) (binaryInsertionFredkinStep layout) θ

/-- Data-register unitary version of the binary insertion TSP circuit (`binaryInsertionLen n`
parameters). -/
theorem tspBinaryInsertion_unitary_exhaustive_and_feasible {n r : ℕ} (enc : Fin n ↪ (Fin r → Bool))
    (layout : Fin n × Fin r ≃ Fin (n * r)) :
    IsExhaustivelyParametrised (subregisterFeasible enc layout)
        (pipelineUnitary (fun i => subregisterRep layout (binaryInsertionSeq n i))
          (fun i => subregisterRep_mul_self layout
            ((binaryInsertionSeq_isInvolution n).mul_self i))
          (pauliXPrep (encodePerm enc layout 1))) ∧
      IsFeasibilityRespecting (subregisterFeasible enc layout)
        (pipelineUnitary (fun i => subregisterRep layout (binaryInsertionSeq n i))
          (fun i => subregisterRep_mul_self layout
            ((binaryInsertionSeq_isInvolution n).mul_self i))
          (pauliXPrep (encodePerm enc layout 1))) :=
  subregister_pipeline_main_theorem enc layout (binaryInsertionSeq n)
    (binaryInsertionSeq_isGeneratingSequence n) (binaryInsertionSeq_isInvolution n)

/-- **Corollary 7 (`corollary:ExhaustiveTBDCircuit`, `main.tex:747-749`), generic encoding:**
for the `n`-city TSP with any injective `r`-bit city encoding `enc` and layout `layout`, the
gate-level 1-ancilla circuit `tspBinaryInsertionCircuit enc layout` has
`∑_{i = 2}^n ⌈log₂ i⌉` (`= binaryInsertionLen n`) parameters and is exhaustively parametrised and
feasibility-respecting for `ancillaFeasible (subregisterFeasible enc layout)`. -/
theorem corollary_exhaustive_binary_insertion_circuit_generic (n r : ℕ)
    (enc : Fin n ↪ (Fin r → Bool)) (layout : Fin n × Fin r ≃ Fin (n * r)) :
    IsExhaustivelyParametrised (ancillaFeasible (subregisterFeasible enc layout))
        (fun θ : Fin (∑ i ∈ Finset.Icc 2 n, Nat.clog 2 i) → ℝ =>
          (tspBinaryInsertionCircuit enc layout θ).matrix) ∧
      IsFeasibilityRespecting (ancillaFeasible (subregisterFeasible enc layout))
        (fun θ : Fin (∑ i ∈ Finset.Icc 2 n, Nat.clog 2 i) → ℝ =>
          (tspBinaryInsertionCircuit enc layout θ).matrix) :=
  ancillaPipelineCircuit_exhaustive_and_feasible
    (subregisterFeasible enc layout)
    (fun i => subregisterRep layout (binaryInsertionSeq n i))
    (fun i => subregisterRep_mul_self layout ((binaryInsertionSeq_isInvolution n).mul_self i))
    (encodePerm enc layout 1)
    (tspBinaryInsertion_unitary_exhaustive_and_feasible enc layout)
    (binaryInsertionFredkinStep layout)
    (binaryInsertionFredkinStep_matrix layout)

/-- **Corollary 7 (`corollary:ExhaustiveTBDCircuit`, `main.tex:747-749`), twofold one-hot
`n²`-encoding:** there exists a gate-level 1-ancilla quantum circuit with
`∑_{i = 2}^n ⌈log₂ i⌉` parameters on `n² + 1` qubits that is exhaustively parametrised and
feasibility-respecting for `oneHotFeasible n`. -/
theorem corollary_exhaustive_binary_insertion_circuit_oneHot (n : ℕ) :
    ∃ C : (Fin (∑ i ∈ Finset.Icc 2 n, Nat.clog 2 i) → ℝ) → Circuit (n * n + 1),
      IsExhaustivelyParametrised (ancillaFeasible (oneHotFeasible n (rowMajorEquiv n n)))
          (fun θ => (C θ).matrix) ∧
        IsFeasibilityRespecting (ancillaFeasible (oneHotFeasible n (rowMajorEquiv n n)))
          (fun θ => (C θ).matrix) :=
  ⟨tspBinaryInsertionCircuit (oneHotCityEnc n) (rowMajorEquiv n n),
    corollary_exhaustive_binary_insertion_circuit_generic n n (oneHotCityEnc n)
      (rowMajorEquiv n n)⟩

/-- **Corollary 7 (`corollary:ExhaustiveTBDCircuit`, `main.tex:747-749`), compact
`n ⌈log₂ n⌉`-encoding:** there exists a gate-level 1-ancilla quantum circuit with
`∑_{i = 2}^n ⌈log₂ i⌉` parameters on `n ⌈log₂ n⌉ + 1` qubits that is exhaustively parametrised
and feasibility-respecting for `binaryFeasible n`. -/
theorem corollary_exhaustive_binary_insertion_circuit_binary (n : ℕ) :
    ∃ C : (Fin (∑ i ∈ Finset.Icc 2 n, Nat.clog 2 i) → ℝ) → Circuit (n * Nat.clog 2 n + 1),
      IsExhaustivelyParametrised
          (ancillaFeasible (binaryFeasible n (rowMajorEquiv n (Nat.clog 2 n))))
          (fun θ => (C θ).matrix) ∧
        IsFeasibilityRespecting
          (ancillaFeasible (binaryFeasible n (rowMajorEquiv n (Nat.clog 2 n))))
          (fun θ => (C θ).matrix) :=
  ⟨tspBinaryInsertionCircuit (binaryCityEnc n) (rowMajorEquiv n (Nat.clog 2 n)),
    corollary_exhaustive_binary_insertion_circuit_generic n (Nat.clog 2 n) (binaryCityEnc n)
      (rowMajorEquiv n (Nat.clog 2 n))⟩

/-- Reduced-city variant of Corollary 7 (`main.tex:756`): fixing the last city gives a circuit
with `∑_{i = 2}^{n - 1} ⌈log₂ i⌉` parameters on `(n - 1) ⌈log₂(n - 1)⌉ + 1` qubits. -/
theorem corollary_exhaustive_binary_insertion_circuit_binary_reduced (n : ℕ) :
    ∃ C : (Fin (∑ i ∈ Finset.Icc 2 (n - 1), Nat.clog 2 i) → ℝ) →
        Circuit ((n - 1) * Nat.clog 2 (n - 1) + 1),
      IsExhaustivelyParametrised
          (ancillaFeasible
            (binaryFeasible (n - 1) (rowMajorEquiv (n - 1) (Nat.clog 2 (n - 1)))))
          (fun θ => (C θ).matrix) ∧
        IsFeasibilityRespecting
          (ancillaFeasible
            (binaryFeasible (n - 1) (rowMajorEquiv (n - 1) (Nat.clog 2 (n - 1)))))
          (fun θ => (C θ).matrix) :=
  corollary_exhaustive_binary_insertion_circuit_binary (n - 1)

/-! ### End-to-end optimal TSP tour reachability -/

/-- For every `(m + 1)`-city TSP instance `inst` and any optimal reduced tour `σ* ∈ S_m`, the
bubble sort circuit on `(m² + 1)` qubits with `m (m - 1) / 2` parameters reaches `|ε(σ*)⟩ ⊗ |0⟩`
with probability `1` and achieves the minimum expectation value
`tourCost inst (embedPermCastSucc σ*)` of the reduced quadratic objective Hamiltonian
(`main.tex:316, 350-351, 500, 689-691`). -/
theorem tsp_optimal_tour_reachable_reduced_bubbleSort {m : ℕ} (inst : TspInstance (m + 1))
    (σ_opt : Equiv.Perm (Fin m))
    (hopt : ∀ τ : Equiv.Perm (Fin m),
      tourCost inst (embedPermCastSucc σ_opt) ≤ tourCost inst (embedPermCastSucc τ)) :
    let layout := colMajorEquiv m m
    let obj : (Fin (m * m + 1) → Bool) → ℝ := fun y =>
      reducedOneHotObjective inst layout (Fin.init y)
    let x_opt : Fin (m * m + 1) → Bool :=
      Fin.snoc (encodePerm (oneHotCityEnc m) layout σ_opt) false
    ∃ θ : Fin (m * (m - 1) / 2) → ℝ,
      let ψ := (tspBubbleSortCircuit (oneHotCityEnc m) layout θ).eval (ket (zeroBits (m * m + 1)))
      measureProb ψ {x_opt} = 1 ∧
        ∀ τ : Equiv.Perm (Fin m),
          (inner ℂ ψ
            (toEuclideanCLM (n := Fin (m * m + 1) → Bool) (𝕜 := ℂ)
              (objectiveHamiltonian obj) ψ)).re ≤
            tourCost inst (embedPermCastSucc τ) := by
  intro layout obj x_opt
  have hmain := ancillaPipelineCircuit_exhaustive_and_feasible
    (oneHotFeasible m layout)
    (fun i => subregisterRep layout (bubbleSortSeq m i))
    (fun i => subregisterRep_mul_self layout ((bubbleSortSeq_isInvolution m).mul_self i))
    (encodePerm (oneHotCityEnc m) layout 1)
    (tspBubbleSort_unitary_exhaustive_and_feasible (oneHotCityEnc m) layout)
    (bubbleSortFredkinStep layout)
    (bubbleSortFredkinStep_matrix layout)
  have hinit_opt : Fin.init x_opt = encodePerm (oneHotCityEnc m) layout σ_opt := by
    funext q; simp [x_opt, Fin.init]
  have hx_mem : x_opt ∈ ancillaFeasible (oneHotFeasible m layout) := by
    refine ⟨by simp [x_opt], ?_⟩
    rw [hinit_opt]
    exact encodePerm_mem_subregisterFeasible (oneHotCityEnc m) layout σ_opt
  have hx_min : ∀ y ∈ ancillaFeasible (oneHotFeasible m layout), obj x_opt ≤ obj y := by
    rintro y ⟨_, hy⟩
    obtain ⟨τ, hτ⟩ := mem_subregisterFeasible_iff.mp hy
    dsimp only [obj]
    rw [hinit_opt, ← hτ, reducedOneHotObjective_encodePerm, reducedOneHotObjective_encodePerm]
    exact hopt τ
  obtain ⟨θ, hprob, hexp⟩ := hmain.1.exists_optimal_params hx_mem hx_min
  refine ⟨θ, hprob, fun τ => ?_⟩
  let yτ : Fin (m * m + 1) → Bool := Fin.snoc (encodePerm (oneHotCityEnc m) layout τ) false
  have hyτ_init : Fin.init yτ = encodePerm (oneHotCityEnc m) layout τ := by
    funext q; simp [yτ, Fin.init]
  have hyτ_mem : yτ ∈ ancillaFeasible (oneHotFeasible m layout) := by
    refine ⟨by simp [yτ], ?_⟩
    rw [hyτ_init]
    exact encodePerm_mem_subregisterFeasible (oneHotCityEnc m) layout τ
  have hbound := hexp yτ hyτ_mem
  dsimp only [obj] at hbound
  rw [hyτ_init, reducedOneHotObjective_encodePerm] at hbound
  exact hbound

/-- For every `n`-city TSP instance `inst` and any optimal tour `σ* ∈ S_n`, the binary insertion
circuit on `(n² + 1)` qubits with `∑_{i = 2}^n ⌈log₂ i⌉` parameters reaches `|ε(σ*)⟩ ⊗ |0⟩` with
probability `1` and achieves expectation value at most `tourCost inst τ` for every tour `τ ∈ S_n`
(`main.tex:290, 350-351, 747-749`). -/
theorem tsp_optimal_tour_reachable_binaryInsertion {n : ℕ} (inst : TspInstance n)
    (σ_opt : Equiv.Perm (Fin n))
    (hopt : ∀ τ : Equiv.Perm (Fin n), tourCost inst σ_opt ≤ tourCost inst τ) :
    let layout := rowMajorEquiv n n
    let obj : (Fin (n * n + 1) → Bool) → ℝ := fun y =>
      oneHotObjective inst layout (Fin.init y)
    let x_opt : Fin (n * n + 1) → Bool :=
      Fin.snoc (encodePerm (oneHotCityEnc n) layout σ_opt) false
    ∃ θ : Fin (∑ i ∈ Finset.Icc 2 n, Nat.clog 2 i) → ℝ,
      let ψ := (tspBinaryInsertionCircuit (oneHotCityEnc n) layout θ).eval
        (ket (zeroBits (n * n + 1)))
      measureProb ψ {x_opt} = 1 ∧
        ∀ τ : Equiv.Perm (Fin n),
          (inner ℂ ψ
            (toEuclideanCLM (n := Fin (n * n + 1) → Bool) (𝕜 := ℂ)
              (objectiveHamiltonian obj) ψ)).re ≤
            tourCost inst τ := by
  intro layout obj x_opt
  have hmain := corollary_exhaustive_binary_insertion_circuit_generic n n (oneHotCityEnc n) layout
  have hinit_opt : Fin.init x_opt = encodePerm (oneHotCityEnc n) layout σ_opt := by
    funext q; simp [x_opt, Fin.init]
  have hx_mem : x_opt ∈ ancillaFeasible (oneHotFeasible n layout) := by
    refine ⟨by simp [x_opt], ?_⟩
    rw [hinit_opt]
    exact encodePerm_mem_subregisterFeasible (oneHotCityEnc n) layout σ_opt
  have hx_min : ∀ y ∈ ancillaFeasible (oneHotFeasible n layout), obj x_opt ≤ obj y := by
    rintro y ⟨_, hy⟩
    obtain ⟨τ, hτ⟩ := mem_subregisterFeasible_iff.mp hy
    dsimp only [obj]
    rw [hinit_opt, ← hτ, oneHotObjective_encodePerm, oneHotObjective_encodePerm]
    exact hopt τ
  obtain ⟨θ, hprob, hexp⟩ := hmain.1.exists_optimal_params hx_mem hx_min
  refine ⟨θ, hprob, fun τ => ?_⟩
  let yτ : Fin (n * n + 1) → Bool := Fin.snoc (encodePerm (oneHotCityEnc n) layout τ) false
  have hyτ_init : Fin.init yτ = encodePerm (oneHotCityEnc n) layout τ := by
    funext q; simp [yτ, Fin.init]
  have hyτ_mem : yτ ∈ ancillaFeasible (oneHotFeasible n layout) := by
    refine ⟨by simp [yτ], ?_⟩
    rw [hyτ_init]
    exact encodePerm_mem_subregisterFeasible (oneHotCityEnc n) layout τ
  have hbound := hexp yτ hyτ_mem
  dsimp only [obj] at hbound
  rw [hyτ_init, oneHotObjective_encodePerm] at hbound
  exact hbound

/-! ### Non-degenerate joint non-vacuity witnesses (`n = 4` cities) -/

/-- A concrete asymmetric 4-city TSP instance with distinct positive edge weights. -/
def sampleTsp4 : TspInstance 4 where
  weight u v := (u.val + 2 * v.val + 1 : ℝ)
  weight_pos u v _ := by positivity

/-- Joint non-vacuity witness for Corollary 5 on a non-degenerate 4-city TSP instance (reduced
`3`-city compact binary encoding on `3 * 2 + 1 = 7` qubits, `3` parameters):
the feasible set contains two distinct encoded permutations, excludes `zeroBits 6`, the
star-augmented nearest-neighbour circuit respects `starAugmentedChain 6`, and it reaches a
non-trivial feasible tour with probability `1`. -/
theorem nonvacuity_bubbleSort_tsp4 :
    let layout := colMajorEquiv 3 (Nat.clog 2 3)
    let F := binaryFeasible 3 layout
    let x₁ := encodePerm (binaryCityEnc 3) layout 1
    let x₂ := encodePerm (binaryCityEnc 3) layout (Equiv.swap 0 1)
    x₁ ∈ F ∧ x₂ ∈ F ∧ x₁ ≠ x₂ ∧ zeroBits (3 * Nat.clog 2 3) ∉ F ∧
      (∀ θ : Fin ((4 - 1) * (4 - 2) / 2) → ℝ,
        RespectsArch (starAugmentedChain (3 * Nat.clog 2 3))
          (tspBubbleSortCircuitReduced 4 (Nat.clog 2 3) (binaryCityEnc 3) θ)) ∧
      (∃ θ : Fin ((4 - 1) * (4 - 2) / 2) → ℝ,
        measureProb
          ((tspBubbleSortCircuitReduced 4 (Nat.clog 2 3) (binaryCityEnc 3) θ).eval
            (ket (zeroBits (3 * Nat.clog 2 3 + 1))))
          {Fin.snoc (α := fun _ => Bool) x₂ false} = 1) := by
  intro layout F x₁ x₂
  have hcor := corollary_exhaustive_bubble_sort_circuit_generic 4 (Nat.clog 2 3) (binaryCityEnc 3)
  have hx₁ : x₁ ∈ F := encodePerm_mem_subregisterFeasible (binaryCityEnc 3) layout 1
  have hx₂ : x₂ ∈ F := encodePerm_mem_subregisterFeasible (binaryCityEnc 3) layout (Equiv.swap 0 1)
  have hne : x₁ ≠ x₂ := by
    intro h
    have heq := encodePerm_injective (binaryCityEnc 3) layout h
    have h0 := congrArg (fun σ : Equiv.Perm (Fin 3) => (σ 0).val) heq
    norm_num at h0
  have hzero : zeroBits (3 * Nat.clog 2 3) ∉ F := by
    intro hmem
    obtain ⟨σ, hσ⟩ := mem_subregisterFeasible_iff.mp hmem
    have hdec : ∀ t : Fin 3, (σ t).val = 0 := by
      intro t
      have hsub : binaryCityEnc 3 0 = binaryCityEnc 3 (σ t) := by
        funext k
        have hq := congrFun hσ (layout (t, k))
        rw [encodePerm_layout] at hq
        simpa [binaryCityEnc_apply] using hq.symm
      have h0 : (0 : Fin 3) = σ t := (binaryCityEnc 3).injective hsub
      exact (congrArg Fin.val h0).symm
    have h01 : σ 0 = σ 1 := Fin.ext (by rw [hdec 0, hdec 1])
    have := σ.injective h01
    exact absurd (congrArg Fin.val this) (by decide)
  have hx₂_anc : Fin.snoc (α := fun _ => Bool) x₂ false ∈ ancillaFeasible F := by
    refine ⟨by simp, ?_⟩
    convert hx₂ using 1
    funext q; simp [Fin.init]
  obtain ⟨θ, hθ⟩ := isExhaustivelyParametrised_iff.mp hcor.1 _ hx₂_anc
  refine ⟨hx₁, hx₂, hne, hzero, hcor.2.2, ⟨θ, ?_⟩⟩
  simp only [measureProb, Finset.sum_singleton]
  rw [← inner_ket_eq_ofLp, Circuit.eval, hθ]
  norm_num

/-- Joint non-vacuity witness for Corollary 7 on a non-degenerate 4-city TSP instance (`binary`
encoding on `4 * 2 + 1 = 9` qubits): the binary insertion sequence uses strictly fewer parameters
(`5 < 6`) than bubble sort while achieving exact exhaustive reachability of non-trivial tours on
`sampleTsp4`, with `sampleTsp4` having strictly positive tour cost. -/
theorem nonvacuity_binaryInsertion_tsp4 :
    let layout := rowMajorEquiv 4 (Nat.clog 2 4)
    binaryInsertionLen 4 = 5 ∧ binaryInsertionLen 4 < 4 * (4 - 1) / 2 ∧
      0 < tourCost sampleTsp4 1 ∧
      zeroBits (4 * Nat.clog 2 4) ∉ binaryFeasible 4 layout ∧
      (∃ θ : Fin (∑ i ∈ Finset.Icc 2 4, Nat.clog 2 i) → ℝ,
        measureProb
          ((tspBinaryInsertionCircuit (binaryCityEnc 4) layout θ).eval
            (ket (zeroBits (4 * Nat.clog 2 4 + 1))))
          {Fin.snoc (α := fun _ => Bool)
            (encodePerm (binaryCityEnc 4) layout (Equiv.swap 0 3)) false} = 1) := by
  intro layout
  have hlen : binaryInsertionLen 4 = 5 := by decide
  have hcost : 0 < tourCost sampleTsp4 1 := tourCost_pos (by omega) sampleTsp4 1
  have hzero : zeroBits (4 * Nat.clog 2 4) ∉ binaryFeasible 4 layout := by
    intro hmem
    obtain ⟨σ, hσ⟩ := mem_subregisterFeasible_iff.mp hmem
    have hdec : ∀ t : Fin 4, (σ t).val = 0 := by
      intro t
      have hsub : binaryCityEnc 4 0 = binaryCityEnc 4 (σ t) := by
        funext k
        have hq := congrFun hσ (layout (t, k))
        rw [encodePerm_layout] at hq
        simpa [binaryCityEnc_apply] using hq.symm
      have h0 : (0 : Fin 4) = σ t := (binaryCityEnc 4).injective hsub
      exact (congrArg Fin.val h0).symm
    have h01 : σ 0 = σ 1 := Fin.ext (by rw [hdec 0, hdec 1])
    exact absurd (congrArg Fin.val (σ.injective h01)) (by decide)
  have hcor := corollary_exhaustive_binary_insertion_circuit_generic 4 (Nat.clog 2 4)
    (binaryCityEnc 4) layout
  have hmem : Fin.snoc (α := fun _ => Bool)
      (encodePerm (binaryCityEnc 4) layout (Equiv.swap 0 3)) false ∈
      ancillaFeasible (binaryFeasible 4 layout) := by
    refine ⟨by simp, ?_⟩
    have hinit : Fin.init (Fin.snoc (α := fun _ => Bool)
        (encodePerm (binaryCityEnc 4) layout (Equiv.swap 0 3)) false) =
        encodePerm (binaryCityEnc 4) layout (Equiv.swap 0 3) := by
      funext q; simp [Fin.init]
    rw [hinit]
    exact encodePerm_mem_subregisterFeasible (binaryCityEnc 4) layout (Equiv.swap 0 3)
  obtain ⟨θ, hθ⟩ := isExhaustivelyParametrised_iff.mp hcor.1 _ hmem
  refine ⟨hlen, by omega, hcost, hzero, ⟨θ, ?_⟩⟩
  simp only [measureProb, Finset.sum_singleton]
  rw [← inner_ket_eq_ofLp, Circuit.eval, hθ]
  norm_num

end Papers.arxiv_2604_24297
