module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Grier, Jackson Morris, Kewen Wu,
   "$\mathsf{QAC}^0$ Contains $\mathsf{TC}^0$ (with Many Copies of the Input)",
   arXiv:2601.03243, https://arxiv.org/abs/2601.03243. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_03243.LayeredCircuit
public import Papers.arxiv_2601_03243.Defs
public import Papers.arxiv_2601_03243.Gadgets
public import Papers.arxiv_2601_03243.ModHash
public import Papers.arxiv_2601_03243.IndexingFanout
public import Papers.arxiv_2601_03243.NekomataParity
public import Papers.arxiv_2601_03243.QTCFourier
public import Papers.arxiv_2601_03243.Muroga
public import Papers.arxiv_2601_03243.AmplitudeAmp
public import Papers.arxiv_2601_03243.CleanCombinators
public import Papers.arxiv_2601_03243.QNCwfGates
public import Papers.arxiv_2601_03243.ExactWeight
public import Papers.arxiv_2601_03243.TC0FanIn
public import Papers.arxiv_2601_03243.QTCNekomataBase
public import Papers.arxiv_2601_03243.BaseQACNekomata
public import Papers.arxiv_2601_03243.QTCNekomata
public import Papers.arxiv_2601_03243.ExactQAC
public import Papers.arxiv_2601_03243.GateSimulation
public import Papers.arxiv_2601_03243.SymmetricAC0
public import Papers.arxiv_2601_03243.QTCCollapse
public import Papers.arxiv_2601_03243.WStateTest
public import Papers.arxiv_2601_03243.CopyCompose
public import Papers.arxiv_2601_03243.CopyLift
public import Papers.arxiv_2601_03243.Separation
public import Papers.arxiv_2601_03243.TruncParallelRepTest
public import Papers.arxiv_2601_03243.TruncParallelRepDist
public import Papers.arxiv_2601_03243.TruncParallelRep
public import Papers.arxiv_2601_03243.CopyComplexity
public import Papers.arxiv_2601_03243.ProbabilisticParity

/-!
# $\mathsf{QAC}^0$ Contains $\mathsf{TC}^0$ (with Many Copies of the Input)

Root umbrella module for the Lean 4 (`v4.36.0`) formalization of Daniel Grier, Jackson Morris,
and Kewen Wu, *"$\mathsf{QAC}^0$ Contains $\mathsf{TC}^0$ (with Many Copies of the Input)"*
(`arXiv:2601.03243`).

All 30 compiled theorems, lemmas, corollaries, facts, and claims are formalized inside
`namespace Papers.arxiv_2601_03243` and proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero custom axioms.

## Main results

* `Papers.arxiv_2601_03243.thm_intro_sep_thm`: explicit language separation
  $\mathsf{BQAC}^0 \not\subseteq \mathsf{AC}^0[p]$ with completeness `1` and soundness
  `≤ 4 * exp (-N^{1/5})`.
* `Papers.arxiv_2601_03243.thm_poly_copies`: $\mathsf{TC}^0 \subseteq \mathsf{BQAC}^0 \circ
  \mathsf{NC}^0$.
* `Papers.arxiv_2601_03243.cor_qac0_exact_intro` and `Papers.arxiv_2601_03243.cor_exact_qac0`:
  $\mathsf{QAC}^0$ exact synthesis of $n$-qubit nekomatas in depth $O(1)$ and size
  $\exp(\mathrm{poly}(n))$, with polylogarithmic fan-out (`cor_poly_log_fan`).
* `Papers.arxiv_2601_03243.cor_qtc0_exact_intro` and `Papers.arxiv_2601_03243.cor_exact_qtc0`:
  exact $\mathsf{EQTC}^0 = \mathsf{EQAC}^0_{\mathrm{wf}} = \mathsf{EQNC}^0_{\mathrm{wf}}$
  collapse.
* `Papers.arxiv_2601_03243.thm_symac0` and `Papers.arxiv_2601_03243.cor_sym_ac0_in_qac0`:
  $\mathsf{SymAC}^0 \subseteq \mathsf{EQAC}^0$.
* `Papers.arxiv_2601_03243.thm_exact_w`, `Papers.arxiv_2601_03243.thm_exact_w_1`,
  `Papers.arxiv_2601_03243.lem_w_test`, `Papers.arxiv_2601_03243.cor_general_w_test`:
  exact $|W\rangle$-state preparation and Hamming-weight testing in $\mathsf{QAC}^0$.
* `Papers.arxiv_2601_03243.thm_qac0_copy_sym`, `Papers.arxiv_2601_03243.thm_tc0_in_qac0_copy`,
  `Papers.arxiv_2601_03243.lem_copy_lift`, `Papers.arxiv_2601_03243.cor_tc_0_copy_in_qac0`,
  `Papers.arxiv_2601_03243.thm_qac0_sep`: symmetric-function and $\mathsf{TC}^0$ simulation
  with copies, copy lifting, and classical separations.
* `Papers.arxiv_2601_03243.thm_junta_needs_fanout` and
  `Papers.arxiv_2601_03243.cor_indexing_needs_fanout`: $\mathsf{NC}^0$ fan-out lower bound
  for indexing / juntas.
* `Papers.arxiv_2601_03243.thm_parallel_rep_trunc`,
  `Papers.arxiv_2601_03243.cor_parallel_rep_trunc`, and
  `Papers.arxiv_2601_03243.thm_probabilistic_parity`: truncated parallel repetition, reduced
  copy complexity for $\mathsf{Maj}$, and probabilistic parity in $\mathsf{QAC}^0$.
-/

public section

namespace Papers.arxiv_2601_03243

/-! ### Non-Degenerate Joint-Hypothesis Non-Vacuity Sanity Witnesses -/

/-- Non-vacuity witness: `QAC` circuits cleanly prepare `wState 3` on `n = 3` qubits. -/
example : ∃ (a : ℕ) (U : LayeredCircuit (3 + a)),
    U.IsOver QACGateSet ∧ PreparesState U (wState 3) := by
  obtain ⟨_, _, _, h⟩ := thm_exact_w_1
  obtain ⟨a, U, hB, _, _, hP⟩ := h 3 (by decide)
  exact ⟨a, U, hB, hP⟩

/-- Non-vacuity witness: `QAC` circuits cleanly compute `3`-fold fan-out `F_3`. -/
example : ∃ (a : ℕ) (C : LayeredCircuit (3 + 1 + a)),
    C.IsOver QACGateSet ∧ CleanFanout C := by
  obtain ⟨_, _, _, h⟩ := cor_poly_log_fan 1 (by decide)
  obtain ⟨a, C, hB, _, _, hF⟩ := h 8 3 (by decide)
  exact ⟨a, C, hB, hF⟩

/-- Non-vacuity witness: `QAC` circuits cleanly prepare an `n = 3` nekomata. -/
example : ∃ (a : ℕ) (C : LayeredCircuit (3 + a)),
    C.IsOver QACGateSet ∧ IsNekomata 3 a (C.run (zeroStr (3 + a))) := by
  obtain ⟨_, _, h⟩ := cor_exact_qac0
  obtain ⟨a, C, hB, _, _, hNek⟩ := h 3
  exact ⟨a, C, hB, hNek⟩

/-- Non-vacuity witness: `SymOp` and `symInterpretation` admit a non-constant ternary threshold. -/
example : ∃ op : SymOp, op.arity = 3 ∧
    symInterpretation op (fun _ => true) = true ∧
    symInterpretation op (fun _ => false) = false :=
  ⟨⟨3, fun w => decide (2 ≤ w.1)⟩, rfl,
    by simp [symInterpretation_apply, Cslib.BitString.weight],
    by simp [symInterpretation_apply, Cslib.BitString.weight]⟩

/-- Non-vacuity witness: `copyLift` of `parity 3` on `2` copies takes both `true` and `false`. -/
example : copyLift (Cslib.parity 3) 2 (repeatCopies 2 (fun _ => true)) = true ∧
    copyLift (Cslib.parity 3) 2 (repeatCopies 2 (fun _ => false)) = false := by
  constructor
  · rw [copyLift_eq_of_eq (by decide) _ _ (fun _ => true)
      (fun r i => repeatCopies_apply _ r i _), parity_eq_odd_weight]
    decide
  · rw [copyLift_eq_of_eq (by decide) _ _ (fun _ => false)
      (fun r i => repeatCopies_apply _ r i _), parity_eq_odd_weight]
    decide

/-- Non-vacuity witness: `BQAC0` contains an explicit language outside `AC0Mod 2` and `AC0Mod 3`. -/
example : ∃ L : Language Bool,
    L ∈ BQAC0 ∧ L ∉ Cslib.Circuits.Boolean.AC0Mod 2 ∧ L ∉ Cslib.Circuits.Boolean.AC0Mod 3 := by
  obtain ⟨L, hB, _, hL, _⟩ := thm_intro_sep_thm
  exact ⟨L, hB, (hL 2 Nat.prime_two).2, (hL 3 Nat.prime_three).2⟩

end Papers.arxiv_2601_03243
