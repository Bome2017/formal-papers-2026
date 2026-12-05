module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Kremer, Nicolas Dupuis, "Efficient
   Classical Simulation of Heuristic Peaked Quantum Circuits", arXiv:2604.21908,
   https://arxiv.org/abs/2604.21908. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Foundations.Quantum.Measurement.Overlap
public import Papers.arxiv_2604_21908.Unswapping

/-!
# Iterative MPO Contraction, Mirror Cancellation, Peak Stability, and MPS Sampling

This module completes the formalization of Kremer and Dupuis,
*"Efficient Classical Simulation of Heuristic Peaked Quantum Circuits"* (`arXiv:2604.21908`,
Sections 1–2, Algorithm 1, Section 3.2, Section 4, and Appendix A.3):

- **Full Iterative Contraction (Algorithm 1, Sections 2.1–2.2, Appendix A.3)**:
  `ContractionState`, `initContraction`, `absorbLeftGate`, `absorbRightGate`,
  `absorbAlternatingStep`, `absorbAdaptiveStep`, `unswapAndRewireStep`, `unswapAndRewireLinearStep`,
  well-founded `runContractionLoop`, and `runContraction`, with exact semantic preservation
  (`runContraction_evalState`, `runContraction_measure_eq`) across both greedy/parallel unswapping
  and alternating/adaptive side selection.
- **Exact & Permutation-Obfuscated Mirror Cancellation (Section 1, Section 2.2.1, Section 4)**:
  `mirror_absorb_exact_cancel`, `mirror_iterate_center_eq_one`, and
  `obfuscated_mirror_exact_cancellation`, showing that a single unswapping-and-rewiring pass
  collapses any hidden permutation `P_π` (of bond dimension up to `4 ^ (N / 2)`) to identity and
  restores exact inverse alignment `C_L' = daggerCircuit C_R'` without knowledge of `π`.
- **Peaked Circuits, Operator Error Propagation & Peak Stability (Section 1, Section 3.2)**:
  `IsPeakedCircuit`, `IsPeakedWithGap`, `norm_mulVec_allZero_le_frobenius`,
  `dist_measure_le_norm_sub`, and `peak_recovery_stability`.
- **Exact Left-to-Right MPS Conditional Sampling (Section 2.3)**:
  `prefixWeight`, `condBitProb`, `sequentialSampleProb`, `sequentialSamplePMF`,
  `sequentialSampleProb_eq_born`, `sequentialSamplePMF_eq_measure`, right-environment transfer
  matrices `mpsRightEnv`, and exact tensor-contraction identity `mpsPrefixWeight_eq`.
- **End-to-End Non-Degenerate Witness**: concrete 3-qubit non-linear entangling obfuscated mirror
  peaked circuit verifying every pipeline property jointly.
-/

public section

namespace Papers.arxiv_2604_21908

open Cslib.Quantum Matrix Finset
open scoped Matrix.Norms.Frobenius Cslib.Probability.PMF

/-! ### Algorithm 1: Iterative Contraction with Unswapping and Rewiring -/

/-- Choice of unswapping procedure: Algorithm 1 sequential greedy (`greedy`) or Appendix A.1
parallel 6-phase (`parallel`). -/
inductive UnswapStrategy where
  | greedy
  | parallel
  deriving DecidableEq

/-- Choice of absorption schedule: Algorithm 1 alternating (`alternating`) or Appendix A.3 greedy
adaptive side selection (`adaptive`). -/
inductive SideSelection where
  | alternating
  | adaptive
  deriving DecidableEq

/-- Dispatch to Algorithm 1 greedy unswapping or Appendix A.1 parallel 6-phase unswapping. -/
noncomputable def runUnswap {N : ℕ} (strat : UnswapStrategy) (ε : ℝ)
    (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) : UnswapResult N :=
  match strat with
  | .greedy => greedyUnswap ε M
  | .parallel => parallelUnswap ε M

/-- Both unswapping strategies preserve the exact Eq. (1) decomposition `M = P_L * M̃ * P_R`. -/
theorem runUnswap_decomp {N : ℕ} (strat : UnswapStrategy) (ε : ℝ)
    (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    M = (permOp (runUnswap strat ε M).permL : Matrix _ _ ℂ) * (runUnswap strat ε M).op *
      (permOp (runUnswap strat ε M).permR : Matrix _ _ ℂ) := by
  cases strat with
  | greedy => exact greedyUnswap_decomp ε M
  | parallel => exact (parallelUnswap_decomp_and_irreducible ε M).1

/-- Both unswapping strategies terminate at a locally irreducible operator. -/
theorem runUnswap_irreducible {N : ℕ} (strat : UnswapStrategy) (ε : ℝ)
    (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (j : Fin (N - 1)) :
    ¬IsBondReducible (runUnswap strat ε M).op ε j := by
  cases strat with
  | greedy => exact greedyUnswap_irreducible ε M j
  | parallel => exact (parallelUnswap_decomp_and_irreducible ε M).2 j

/-- Both unswapping strategies reduce every pure permutation operator `permOp π` to the identity
at cutoff `ε = 0` and factor `π = permL * permR`. -/
theorem runUnswap_permOp_eq_one {N : ℕ} (strat : UnswapStrategy) (π : Equiv.Perm (Fin N)) :
    (runUnswap strat 0 (permOp π).1).op = 1 ∧
      π = (runUnswap strat 0 (permOp π).1).permL * (runUnswap strat 0 (permOp π).1).permR := by
  cases strat with
  | greedy => exact greedyUnswap_permOp_eq_one π
  | parallel => exact parallelUnswap_permOp_eq_one π

/-- State of the iterative midpoint MPO contraction (Algorithm 1): remaining left circuit `C_L`
(head = innermost gate adjacent to `center`), central operator `M`, remaining right circuit `C_R`
(last = innermost gate adjacent to `center`), and accumulated outer output permutation `outPerm`. -/
@[ext] structure ContractionState (N : ℕ) where
  /-- Remaining left circuit `C_L`, applied after `center`. -/
  leftCircuit : Circuit N
  /-- Central operator `M` (representing the compressed MPO). -/
  center : Matrix (Fin N → Bool) (Fin N → Bool) ℂ
  /-- Remaining right circuit `C_R`, applied before `center`. -/
  rightCircuit : Circuit N
  /-- Accumulated left output permutation `P_out` extracted during rewiring. -/
  outPerm : Equiv.Perm (Fin N)

/-- Exact quantum statevector represented by a `ContractionState` acting on `|0⟩^{⊗ N}`:
`P_out * C_L * M * C_R |0⟩^{⊗ N}`. -/
noncomputable def ContractionState.evalState {N : ℕ} (st : ContractionState N) : Qubits N :=
  WithLp.toLp 2 ((((permOp st.outPerm : Matrix _ _ ℂ) *
    (st.leftCircuit.matrix : Matrix _ _ ℂ) * st.center *
    (st.rightCircuit.matrix : Matrix _ _ ℂ)) *ᵥ (allZeroKet N).ofLp))

/-- Initialize Algorithm 1 (lines 120–122): transpile `C` to linear connectivity, split at the
temporal midpoint into `C_R = C_lin.take mid` and `C_L = C_lin.drop mid`, and insert the identity
operator `1` between them. -/
noncomputable def initContraction {N : ℕ} (C : Circuit N) : ContractionState N :=
  let C_lin := transpileLinear C
  let mid := C_lin.length / 2
  ⟨C_lin.drop mid, 1, C_lin.take mid, 1⟩

/-- Both initial circuit halves have linear (nearest-neighbor) connectivity whenever `C` is
2-local (Algorithm 1 lines 120–121). -/
theorem initContraction_isLinear {N : ℕ} {C : Circuit N}
    (hC : Cslib.Circuits.Frontier.TwoLocal C) :
    IsLinearCircuit (initContraction C).leftCircuit ∧
      IsLinearCircuit (initContraction C).rightCircuit := by
  have hlin := isLinearCircuit_transpileLinear hC
  constructor
  · intro g hg
    exact hlin g (List.mem_of_mem_drop hg)
  · intro g hg
    exact hlin g (List.mem_of_mem_take hg)

/-- `initContraction C` represents the exact final state `C.run (allZero N)` (Section 2.1). -/
theorem initContraction_evalState {N : ℕ} (C : Circuit N) :
    (initContraction C).evalState = C.run (allZero N) := by
  let C_lin : Circuit N := transpileLinear C
  let mid : ℕ := C_lin.length / 2
  let C_L : Circuit N := C_lin.drop mid
  let C_R : Circuit N := C_lin.take mid
  have hmat : ((permOp (1 : Equiv.Perm (Fin N)) : Matrix _ _ ℂ) *
      C_L.matrix.1 * 1 * C_R.matrix.1) = C.matrix.1 := by
    rw [permOp_matrix_one, Matrix.one_mul, Matrix.mul_one]
    have hsplit : Circuit.matrix (C_R ++ C_L) = C_lin.matrix := by
      simp only [C_R, C_L, List.take_append_drop]
    rw [Circuit.matrix_append] at hsplit
    have htr : C_lin.matrix = C.matrix := matrix_transpileLinear C
    rw [htr] at hsplit
    exact congrArg Subtype.val hsplit
  ext y
  change ((((permOp (1 : Equiv.Perm (Fin N)) : Matrix _ _ ℂ) *
      C_L.matrix.1 * 1 * C_R.matrix.1) *ᵥ (allZeroKet N).ofLp) y) = (C.run (allZero N)).ofLp y
  rw [hmat]
  rfl

/-- Absorb the innermost (head) gate of `leftCircuit` into `center` from the left
(Algorithm 1 line 126). -/
noncomputable def absorbLeftGate {N : ℕ} (st : ContractionState N) : ContractionState N :=
  match st.leftCircuit with
  | [] => st
  | g :: rest => ⟨rest, (g.matrix : Matrix _ _ ℂ) * st.center, st.rightCircuit, st.outPerm⟩

/-- Absorb the innermost (last) gate of `rightCircuit` into `center` from the right
(Algorithm 1 line 127). -/
noncomputable def absorbRightGate {N : ℕ} (st : ContractionState N) : ContractionState N :=
  match st.rightCircuit.reverse with
  | [] => st
  | g :: revRest =>
    ⟨st.leftCircuit, st.center * (g.matrix : Matrix _ _ ℂ), revRest.reverse, st.outPerm⟩

/-- Absorbing the innermost left gate preserves `evalState` identically. -/
theorem absorbLeftGate_evalState {N : ℕ} (st : ContractionState N) :
    (absorbLeftGate st).evalState = st.evalState := by
  cases st with
  | mk C_L M C_R π =>
    cases C_L with
    | nil => rfl
    | cons g rest =>
      simp only [absorbLeftGate, ContractionState.evalState, Circuit.matrix_cons,
        Submonoid.coe_mul, Matrix.mul_assoc]

/-- Absorbing the innermost right gate preserves `evalState` identically. -/
theorem absorbRightGate_evalState {N : ℕ} (st : ContractionState N) :
    (absorbRightGate st).evalState = st.evalState := by
  cases st with
  | mk C_L M C_R π =>
    unfold absorbRightGate
    dsimp only
    cases hrev : C_R.reverse with
    | nil => rfl
    | cons g revRest =>
      have hCR : C_R = revRest.reverse ++ [g] := by
        have := congrArg List.reverse hrev
        simpa [List.reverse_reverse, List.reverse_cons] using this
      simp only [ContractionState.evalState]
      rw [hCR, Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil, one_mul]
      simp only [Submonoid.coe_mul, Matrix.mul_assoc]

private theorem absorbLeftGate_length_le {N : ℕ} (st : ContractionState N) :
    (absorbLeftGate st).leftCircuit.length + (absorbLeftGate st).rightCircuit.length ≤
      st.leftCircuit.length + st.rightCircuit.length := by
  cases st with
  | mk C_L M C_R π =>
    cases C_L with
    | nil => exact le_rfl
    | cons g rest => simp [absorbLeftGate]

private theorem absorbLeftGate_length_lt {N : ℕ} {st : ContractionState N}
    (h : st.leftCircuit ≠ []) :
    (absorbLeftGate st).leftCircuit.length + (absorbLeftGate st).rightCircuit.length <
      st.leftCircuit.length + st.rightCircuit.length := by
  cases st with
  | mk C_L M C_R π =>
    cases C_L with
    | nil => exact False.elim (h rfl)
    | cons g rest => simp [absorbLeftGate]

private theorem absorbRightGate_length_le {N : ℕ} (st : ContractionState N) :
    (absorbRightGate st).leftCircuit.length + (absorbRightGate st).rightCircuit.length ≤
      st.leftCircuit.length + st.rightCircuit.length := by
  cases st with
  | mk C_L M C_R π =>
    unfold absorbRightGate
    dsimp only
    cases hrev : C_R.reverse with
    | nil => exact le_rfl
    | cons g revRest =>
      have hlen : C_R.length = revRest.length + 1 := by
        have := congrArg List.length hrev
        simpa using this
      simp [hlen]

private theorem absorbRightGate_length_lt {N : ℕ} {st : ContractionState N}
    (h : st.rightCircuit ≠ []) :
    (absorbRightGate st).leftCircuit.length + (absorbRightGate st).rightCircuit.length <
      st.leftCircuit.length + st.rightCircuit.length := by
  cases st with
  | mk C_L M C_R π =>
    unfold absorbRightGate
    dsimp only
    cases hrev : C_R.reverse with
    | nil =>
      have : C_R = [] := List.reverse_eq_nil_iff.mp hrev
      exact False.elim (h this)
    | cons g revRest =>
      have hlen : C_R.length = revRest.length + 1 := by
        have := congrArg List.length hrev
        simpa using this
      simp [hlen]

/-- Alternating absorption step (Algorithm 1 lines 126–127): absorb one innermost gate from `C_L`
and one innermost gate from `C_R`. -/
noncomputable def absorbAlternatingStep {N : ℕ} (st : ContractionState N) : ContractionState N :=
  absorbRightGate (absorbLeftGate st)

/-- Appendix A.3 adaptive side-selection absorption step: when both halves are nonempty, tentatively
absorb one gate from each side and choose the side yielding the smaller total `ε`-bond dimension. -/
noncomputable def absorbAdaptiveStep {N : ℕ} (ε : ℝ) (st : ContractionState N) :
    ContractionState N :=
  if st.leftCircuit.isEmpty then
    absorbRightGate st
  else if st.rightCircuit.isEmpty then
    absorbLeftGate st
  else
    let stL := absorbLeftGate st
    let stR := absorbRightGate st
    if totalEpsBondDim stL.center ε ≤ totalEpsBondDim stR.center ε then stL else stR

/-- Alternating absorption preserves `evalState` identically. -/
theorem absorbAlternatingStep_evalState {N : ℕ} (st : ContractionState N) :
    (absorbAlternatingStep st).evalState = st.evalState := by
  rw [absorbAlternatingStep, absorbRightGate_evalState, absorbLeftGate_evalState]

/-- Appendix A.3 adaptive absorption preserves `evalState` identically. -/
theorem absorbAdaptiveStep_evalState {N : ℕ} (ε : ℝ) (st : ContractionState N) :
    (absorbAdaptiveStep ε st).evalState = st.evalState := by
  unfold absorbAdaptiveStep
  cases hL : st.leftCircuit.isEmpty
  · cases hR : st.rightCircuit.isEmpty
    · dsimp only
      by_cases hle :
          totalEpsBondDim (absorbLeftGate st).center ε ≤
            totalEpsBondDim (absorbRightGate st).center ε
      · simp only [hle, ↓reduceIte]
        exact absorbLeftGate_evalState st
      · simp only [hle, ↓reduceIte]
        exact absorbRightGate_evalState st
    · exact absorbLeftGate_evalState st
  · exact absorbRightGate_evalState st

private theorem absorbAlternatingStep_length_lt {N : ℕ} {st : ContractionState N}
    (h : ¬(st.leftCircuit.isEmpty ∧ st.rightCircuit.isEmpty)) :
    (absorbAlternatingStep st).leftCircuit.length +
        (absorbAlternatingStep st).rightCircuit.length <
      st.leftCircuit.length + st.rightCircuit.length := by
  by_cases hL : st.leftCircuit = []
  · have hR : st.rightCircuit ≠ [] := by
      intro hR
      exact h ⟨by simp [hL], by simp [hR]⟩
    have hLnoop : absorbLeftGate st = st := by
      cases st with
      | mk C_L M C_R π =>
        dsimp only at hL
        subst hL
        rfl
    rw [absorbAlternatingStep, hLnoop]
    exact absorbRightGate_length_lt hR
  · exact lt_of_le_of_lt (absorbRightGate_length_le _) (absorbLeftGate_length_lt hL)

private theorem absorbAdaptiveStep_length_lt {N : ℕ} (ε : ℝ) {st : ContractionState N}
    (h : ¬(st.leftCircuit.isEmpty ∧ st.rightCircuit.isEmpty)) :
    (absorbAdaptiveStep ε st).leftCircuit.length +
        (absorbAdaptiveStep ε st).rightCircuit.length <
      st.leftCircuit.length + st.rightCircuit.length := by
  unfold absorbAdaptiveStep
  cases hL : st.leftCircuit.isEmpty
  · have hLne : st.leftCircuit ≠ [] := by
      intro hnil
      simp [hnil] at hL
    cases hR : st.rightCircuit.isEmpty
    · have hRne : st.rightCircuit ≠ [] := by
        intro hnil
        simp [hnil] at hR
      dsimp only
      by_cases hle :
          totalEpsBondDim (absorbLeftGate st).center ε ≤
            totalEpsBondDim (absorbRightGate st).center ε
      · simp only [hle, ↓reduceIte]
        exact absorbLeftGate_length_lt hLne
      · simp only [hle, ↓reduceIte]
        exact absorbRightGate_length_lt hRne
    · exact absorbLeftGate_length_lt hLne
  · have hR : st.rightCircuit ≠ [] := by
      intro hnil
      exact h ⟨hL, by simp [hnil]⟩
    exact absorbRightGate_length_lt hR

/-- Algorithm 1 unswapping and rewiring step (lines 131–151): extract `(P_L, M̃, P_R)` from
`st.center`, reindex `C_L` by `P_L⁻¹` and `C_R` by `P_R`, and compose `P_L` into `outPerm`. -/
noncomputable def unswapAndRewireStep {N : ℕ} (strat : UnswapStrategy) (ε : ℝ)
    (st : ContractionState N) : ContractionState N :=
  let res := runUnswap strat ε st.center
  ⟨reindexCircuit res.permL⁻¹ st.leftCircuit,
   res.op,
   reindexCircuit res.permR st.rightCircuit,
   st.outPerm * res.permL⟩

/-- Full rewiring step including linear re-transpilation of both circuit halves
(Algorithm 1 lines 149–152, Section 2.2.3 step 3). -/
noncomputable def unswapAndRewireLinearStep {N : ℕ} (strat : UnswapStrategy) (ε : ℝ)
    (st : ContractionState N) : ContractionState N :=
  let st' := unswapAndRewireStep strat ε st
  ⟨transpileLinear st'.leftCircuit, st'.center, transpileLinear st'.rightCircuit, st'.outPerm⟩

/-- Unswapping and rewiring preserves `evalState` identically (Section 2.2.3). -/
theorem unswapAndRewireStep_evalState {N : ℕ} (strat : UnswapStrategy) (ε : ℝ)
    (st : ContractionState N) :
    (unswapAndRewireStep strat ε st).evalState = st.evalState := by
  set res := runUnswap strat ε st.center
  have hdec := runUnswap_decomp strat ε st.center
  have hrew := rewire_apply_allZeroKet st.leftCircuit st.rightCircuit st.center res.op
    res.permL res.permR hdec
  ext y
  change ((((permOp (st.outPerm * res.permL) : Matrix _ _ ℂ) *
      (reindexCircuit res.permL⁻¹ st.leftCircuit).matrix.1 * res.op *
      (reindexCircuit res.permR st.rightCircuit).matrix.1) *ᵥ (allZeroKet N).ofLp) y) =
    ((((permOp st.outPerm : Matrix _ _ ℂ) * st.leftCircuit.matrix.1 * st.center *
      st.rightCircuit.matrix.1) *ᵥ (allZeroKet N).ofLp) y)
  have hlhs : ((permOp (st.outPerm * res.permL)).1 *
        (reindexCircuit res.permL⁻¹ st.leftCircuit).matrix.1 * res.op *
        (reindexCircuit res.permR st.rightCircuit).matrix.1) *ᵥ (allZeroKet N).ofLp =
      (permOp st.outPerm).1 *ᵥ
        ((permOp res.permL).1 *ᵥ
          (((reindexCircuit res.permL⁻¹ st.leftCircuit).matrix.1 * res.op *
            (reindexCircuit res.permR st.rightCircuit).matrix.1) *ᵥ (allZeroKet N).ofLp)) := by
    rw [← permOp_matrix_mul]
    simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
  have hrhs : ((permOp st.outPerm).1 * st.leftCircuit.matrix.1 * st.center *
        st.rightCircuit.matrix.1) *ᵥ (allZeroKet N).ofLp =
      (permOp st.outPerm).1 *ᵥ
        ((st.leftCircuit.matrix.1 * st.center * st.rightCircuit.matrix.1) *ᵥ
          (allZeroKet N).ofLp) := by
    simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
  rw [hlhs, hrhs, ← hrew]

/-- Unswapping, rewiring, and linear re-transpilation preserve `evalState` identically. -/
theorem unswapAndRewireLinearStep_evalState {N : ℕ} (strat : UnswapStrategy) (ε : ℝ)
    (st : ContractionState N) :
    (unswapAndRewireLinearStep strat ε st).evalState = st.evalState := by
  have hmat : (unswapAndRewireLinearStep strat ε st).evalState =
      (unswapAndRewireStep strat ε st).evalState := by
    simp only [unswapAndRewireLinearStep, ContractionState.evalState, matrix_transpileLinear]
  exact hmat.trans (unswapAndRewireStep_evalState strat ε st)

/-- After `unswapAndRewireLinearStep`, both remaining circuit halves obey linear connectivity
whenever the input halves are 2-local (Algorithm 1 line 152). -/
theorem unswapAndRewireLinearStep_isLinear {N : ℕ} (strat : UnswapStrategy) (ε : ℝ)
    {st : ContractionState N}
    (hL : Cslib.Circuits.Frontier.TwoLocal st.leftCircuit)
    (hR : Cslib.Circuits.Frontier.TwoLocal st.rightCircuit) :
    IsLinearCircuit (unswapAndRewireLinearStep strat ε st).leftCircuit ∧
      IsLinearCircuit (unswapAndRewireLinearStep strat ε st).rightCircuit :=
  ⟨isLinearCircuit_transpileLinear (twoLocal_reindexCircuit _ hL),
    isLinearCircuit_transpileLinear (twoLocal_reindexCircuit _ hR)⟩

private theorem unswapAndRewireStep_length {N : ℕ} (strat : UnswapStrategy) (ε : ℝ)
    (st : ContractionState N) :
    (unswapAndRewireStep strat ε st).leftCircuit.length +
        (unswapAndRewireStep strat ε st).rightCircuit.length =
      st.leftCircuit.length + st.rightCircuit.length := by
  simp only [unswapAndRewireStep, reindexCircuit_length]

private noncomputable def contractionStep {N : ℕ} (strat : UnswapStrategy) (side : SideSelection)
    (ε : ℝ) (threshold : ℕ) (st : ContractionState N) : ContractionState N :=
  let st1 := match side with
    | .alternating => absorbAlternatingStep st
    | .adaptive => absorbAdaptiveStep ε st
  if threshold ≤ totalEpsBondDim st1.center ε then
    unswapAndRewireStep strat ε st1
  else
    st1

private theorem contractionStep_evalState {N : ℕ} (strat : UnswapStrategy) (side : SideSelection)
    (ε : ℝ) (threshold : ℕ) (st : ContractionState N) :
    (contractionStep strat side ε threshold st).evalState = st.evalState := by
  unfold contractionStep
  dsimp only
  set st1 : ContractionState N := match side with
    | .alternating => absorbAlternatingStep st
    | .adaptive => absorbAdaptiveStep ε st
  have h1 : st1.evalState = st.evalState := by
    cases side with
    | alternating => exact absorbAlternatingStep_evalState st
    | adaptive => exact absorbAdaptiveStep_evalState ε st
  by_cases hth : threshold ≤ totalEpsBondDim st1.center ε
  · rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hth)),
      unswapAndRewireStep_evalState strat ε st1, h1]
  · rw [ite_eq_right_iff.mpr (fun hp ↦ False.elim (hth hp)), h1]

private theorem contractionStep_length_lt {N : ℕ} (strat : UnswapStrategy) (side : SideSelection)
    (ε : ℝ) (threshold : ℕ) {st : ContractionState N}
    (h : ¬(st.leftCircuit.isEmpty ∧ st.rightCircuit.isEmpty)) :
    (contractionStep strat side ε threshold st).leftCircuit.length +
        (contractionStep strat side ε threshold st).rightCircuit.length <
      st.leftCircuit.length + st.rightCircuit.length := by
  unfold contractionStep
  dsimp only
  set st1 : ContractionState N := match side with
    | .alternating => absorbAlternatingStep st
    | .adaptive => absorbAdaptiveStep ε st
  have h1 : st1.leftCircuit.length + st1.rightCircuit.length <
      st.leftCircuit.length + st.rightCircuit.length := by
    cases side with
    | alternating => exact absorbAlternatingStep_length_lt h
    | adaptive => exact absorbAdaptiveStep_length_lt ε h
  by_cases hth : threshold ≤ totalEpsBondDim st1.center ε
  · rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hth)), unswapAndRewireStep_length]
    exact h1
  · rw [ite_eq_right_iff.mpr (fun hp ↦ False.elim (hth hp))]
    exact h1

/-- Well-founded iterative contraction loop (Algorithm 1 lines 123–153), absorbing gates via `side`
and triggering unswapping and rewiring via `strat` whenever the total `ε`-bond dimension reaches
`threshold`. Terminates cleanly on total remaining gate count with zero fuel. -/
noncomputable def runContractionLoop {N : ℕ} (strat : UnswapStrategy) (side : SideSelection)
    (ε : ℝ) (threshold : ℕ) (st : ContractionState N) : ContractionState N :=
  if st.leftCircuit.isEmpty ∧ st.rightCircuit.isEmpty then
    st
  else
    runContractionLoop strat side ε threshold (contractionStep strat side ε threshold st)
termination_by st.leftCircuit.length + st.rightCircuit.length
decreasing_by
  exact contractionStep_length_lt strat side ε threshold ‹_›

/-- Full end-to-end Algorithm 1 contraction pipeline on a quantum circuit `C`. -/
noncomputable def runContraction {N : ℕ} (strat : UnswapStrategy) (side : SideSelection)
    (ε : ℝ) (threshold : ℕ) (C : Circuit N) : ContractionState N :=
  runContractionLoop strat side ε threshold (initContraction C)

private theorem runContractionLoop_spec {N : ℕ} (strat : UnswapStrategy) (side : SideSelection)
    (ε : ℝ) (threshold : ℕ) (st : ContractionState N) :
    (runContractionLoop strat side ε threshold st).evalState = st.evalState ∧
      (runContractionLoop strat side ε threshold st).leftCircuit = [] ∧
      (runContractionLoop strat side ε threshold st).rightCircuit = [] := by
  induction hn : st.leftCircuit.length + st.rightCircuit.length
      using Nat.strong_induction_on generalizing st with
  | ind n ih =>
    rw [runContractionLoop.eq_def]
    by_cases hdone : st.leftCircuit.isEmpty ∧ st.rightCircuit.isEmpty
    · rw [ite_eq_left_iff.mpr (fun hn' ↦ False.elim (hn' hdone))]
      exact ⟨rfl, List.isEmpty_iff.mp hdone.1, List.isEmpty_iff.mp hdone.2⟩
    · rw [ite_eq_right_iff.mpr (fun hp ↦ False.elim (hdone hp))]
      have hlt : (contractionStep strat side ε threshold st).leftCircuit.length +
          (contractionStep strat side ε threshold st).rightCircuit.length < n :=
        hn ▸ contractionStep_length_lt strat side ε threshold hdone
      rcases ih _ hlt (contractionStep strat side ε threshold st) rfl with ⟨heval, hL, hR⟩
      exact ⟨heval.trans (contractionStep_evalState strat side ε threshold st), hL, hR⟩

/-- **Algorithm 1 Exactness Theorem**: running the full iterative contraction loop absorbs every
gate (`leftCircuit = []`, `rightCircuit = []`) and produces the exact output statevector
`C.run (allZero N)` for every unswapping strategy, side-selection mode, cutoff, and threshold. -/
theorem runContraction_evalState {N : ℕ} (strat : UnswapStrategy) (side : SideSelection)
    (ε : ℝ) (threshold : ℕ) (C : Circuit N) :
    (runContraction strat side ε threshold C).evalState = C.run (allZero N) ∧
      (runContraction strat side ε threshold C).leftCircuit = [] ∧
      (runContraction strat side ε threshold C).rightCircuit = [] := by
  rcases runContractionLoop_spec strat side ε threshold (initContraction C) with ⟨he, hL, hR⟩
  exact ⟨he.trans (initContraction_evalState C), hL, hR⟩

/-- At completion of `runContraction`, the contracted statevector has unit norm. -/
theorem runContraction_norm {N : ℕ} (strat : UnswapStrategy) (side : SideSelection)
    (ε : ℝ) (threshold : ℕ) (C : Circuit N) :
    ‖(runContraction strat side ε threshold C).evalState‖ = 1 := by
  rw [(runContraction_evalState strat side ε threshold C).1, Circuit.norm_run]

/-- Measuring the contracted output state reproduces the exact ideal circuit distribution
`C.measure (allZero N)` (Section 1, Algorithm 1 lines 154–155). -/
theorem runContraction_measure_eq {N : ℕ} (strat : UnswapStrategy) (side : SideSelection)
    (ε : ℝ) (threshold : ℕ) (C : Circuit N) :
    measure (runContraction strat side ε threshold C).evalState
      (runContraction_norm strat side ε threshold C) = C.measure (allZero N) := by
  ext y
  simp only [measure_apply, Circuit.measure_apply,
    (runContraction_evalState strat side ε threshold C).1]

/-! ### Exact Mirror Cancellation and Permutation-Obfuscated Mirror Cancellation -/

/-- Single-step exact mirror cancellation: absorbing the innermost pair `(g†, g)` from an aligned
mirror state `⟨daggerCircuit (V ++ [g]), 1, V ++ [g], π⟩` cancels identically back to `center = 1`
(Section 1 line 49, Section 2.2.1). -/
theorem mirror_absorb_exact_cancel {N : ℕ} (V : Circuit N) (g : PlacedGate N)
    (π : Equiv.Perm (Fin N)) :
    absorbAlternatingStep ⟨daggerCircuit (V ++ [g]), 1, V ++ [g], π⟩ =
      ⟨daggerCircuit V, 1, V, π⟩ := by
  have hrev : (V ++ [g]).reverse = g :: V.reverse := by
    simp [List.reverse_append]
  have hmul : (daggerGate g).matrix.1 * (1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) *
      g.matrix.1 = 1 := by
    rw [Matrix.mul_one, matrix_daggerGate]
    exact congrArg Subtype.val (inv_mul_cancel g.matrix)
  unfold absorbAlternatingStep absorbLeftGate absorbRightGate
  rw [daggerCircuit_append_singleton]
  dsimp only
  rw [hrev]
  simp only [List.reverse_reverse, hmul]

/-- Iterated exact mirror cancellation: for any `N`-qubit circuit `U`, alternating midpoint
absorption maintains `center = 1` (hence exact operator Schmidt rank `1` at every cut) at every
step `k`, and cancels completely after `U.length` steps (Section 1 line 49). -/
theorem mirror_iterate_center_eq_one {N : ℕ} (U : Circuit N) (π : Equiv.Perm (Fin N)) :
    (∀ k : ℕ, (absorbAlternatingStep^[k] ⟨daggerCircuit U, 1, U, π⟩).center = 1 ∧
      ∀ j : Fin (N - 1),
        opSchmidtRank (absorbAlternatingStep^[k] ⟨daggerCircuit U, 1, U, π⟩).center j = 1) ∧
    absorbAlternatingStep^[U.length] ⟨daggerCircuit U, 1, U, π⟩ = ⟨[], 1, [], π⟩ := by
  have h1_rank : ∀ j : Fin (N - 1),
      opSchmidtRank (1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) j = 1 := by
    intro j
    rw [← permOp_matrix_one]
    exact ((opSchmidtRank_permOp_eq_one_iff (1 : Equiv.Perm (Fin N))).mpr rfl) j
  suffices hmain : ∀ V : Circuit N,
      (∀ k : ℕ, (absorbAlternatingStep^[k] ⟨daggerCircuit V, 1, V, π⟩).center = 1) ∧
      absorbAlternatingStep^[V.length] ⟨daggerCircuit V, 1, V, π⟩ = ⟨[], 1, [], π⟩ by
    refine ⟨fun k ↦ ⟨(hmain U).1 k, fun j ↦ by rw [(hmain U).1 k]; exact h1_rank j⟩, (hmain U).2⟩
  intro V
  induction V using List.reverseRecOn with
  | nil =>
    have hfix : absorbAlternatingStep ⟨[], (1 : Matrix _ _ ℂ), [], π⟩ = ⟨[], 1, [], π⟩ := rfl
    have hiter : ∀ k : ℕ,
        absorbAlternatingStep^[k] ⟨[], (1 : Matrix _ _ ℂ), [], π⟩ = ⟨[], 1, [], π⟩ := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, hfix]
    exact ⟨fun k ↦ by change (absorbAlternatingStep^[k] ⟨[], 1, [], π⟩).center = 1; rw [hiter k],
      rfl⟩
  | append_singleton V g ih =>
    constructor
    · intro k
      cases k with
      | zero => rfl
      | succ k =>
        rw [Function.iterate_succ_apply, mirror_absorb_exact_cancel]
        exact ih.1 k
    · rw [List.length_append, List.length_singleton, Function.iterate_succ_apply,
        mirror_absorb_exact_cancel]
      exact ih.2

/-- **Permutation-Obfuscated Mirror Exact Cancellation (Section 1 lines 49–53, Section 4 line
257)**: starting from a mirror circuit obfuscated by any hidden qubit permutation `π` at the
midpoint (`C_R = U`, `center = P_π`, `C_L = (P_π U P_π⁻¹)†`), a single unswapping-and-rewiring pass
at cutoff `ε = 0` (using either greedy Algorithm 1 or parallel Appendix A.1 unswapping, with zero
prior knowledge of `π`):
1. collapses the central operator to `1` (`opSchmidtRank = 1` at every cut, eliminating exponential
   permutation bond-dimension inflation up to `4 ^ (N / 2)`),
2. realigns the remaining halves into exact unobfuscated mirror inverses
   `C_L' = daggerCircuit C_R'`,
3. preserves `evalState` identically, and
4. guarantees that every subsequent alternating absorption step maintains `center = 1` and
   cancels the entire obfuscated mirror block to `⟨[], 1, [], outPerm⟩` after `U.length` steps. -/
theorem obfuscated_mirror_exact_cancellation {N : ℕ} (strat : UnswapStrategy)
    (π : Equiv.Perm (Fin N)) (U : Circuit N) :
    let st_obf : ContractionState N := ⟨daggerCircuit (reindexCircuit π U), (permOp π).1, U, 1⟩
    let st1 := unswapAndRewireStep strat 0 st_obf
    st1.center = 1 ∧
      (∀ j : Fin (N - 1), opSchmidtRank st1.center j = 1) ∧
      st1.leftCircuit = daggerCircuit st1.rightCircuit ∧
      st1.evalState = st_obf.evalState ∧
      (∀ k : ℕ, (absorbAlternatingStep^[k] st1).center = 1 ∧
        ∀ j : Fin (N - 1), opSchmidtRank (absorbAlternatingStep^[k] st1).center j = 1) ∧
      absorbAlternatingStep^[U.length] st1 = ⟨[], 1, [], st1.outPerm⟩ := by
  intro st_obf st1
  rcases runUnswap_permOp_eq_one strat π with ⟨hop1, hfac⟩
  set res := runUnswap strat 0 (permOp π).1
  have hinv : res.permL⁻¹ * π = res.permR := by
    rw [hfac, inv_mul_cancel_left]
  have hL_eq : st1.leftCircuit = daggerCircuit st1.rightCircuit := by
    change reindexCircuit res.permL⁻¹ (daggerCircuit (reindexCircuit π U)) =
      daggerCircuit (reindexCircuit res.permR U)
    rw [← daggerCircuit_reindexCircuit, ← reindexCircuit_mul, hinv]
  have hst1_eq : st1 = ⟨daggerCircuit st1.rightCircuit, 1, st1.rightCircuit, st1.outPerm⟩ :=
    ContractionState.ext hL_eq hop1 rfl rfl
  have hlen : st1.rightCircuit.length = U.length := by
    change (reindexCircuit res.permR U).length = U.length
    exact reindexCircuit_length res.permR U
  rcases mirror_iterate_center_eq_one st1.rightCircuit st1.outPerm with ⟨hiter, hcancel⟩
  refine ⟨hop1, ?_, hL_eq, unswapAndRewireStep_evalState strat 0 st_obf, ?_, ?_⟩
  · intro j
    rw [show st1.center = 1 from hop1, ← permOp_matrix_one]
    exact ((opSchmidtRank_permOp_eq_one_iff (1 : Equiv.Perm (Fin N))).mpr rfl) j
  · intro k
    rw [hst1_eq]
    exact hiter k
  · rw [hst1_eq, ← hlen]
    exact hcancel

/-! ### Peaked Circuits, Operator Error Propagation, and Peak Recovery Stability -/

/-- A circuit `C` is `p`-peaked at bitstring `xPeak` if measuring `C |0⟩^{⊗ N}` yields `xPeak` with
probability at least `p` (Section 1 line 43). -/
def IsPeakedCircuit {N : ℕ} (C : Circuit N) (xPeak : Fin N → Bool) (p : ℝ) : Prop :=
  p ≤ measureProb (C.run (allZero N)) {xPeak}

/-- A circuit `C` is peaked at `xPeak` with peak probability at least `p` and every non-peak
bitstring having probability at most `bg` (Section 1, Section 3.2). -/
def IsPeakedWithGap {N : ℕ} (C : Circuit N) (xPeak : Fin N → Bool) (p bg : ℝ) : Prop :=
  p ≤ measureProb (C.run (allZero N)) {xPeak} ∧
    ∀ x : Fin N → Bool, x ≠ xPeak → measureProb (C.run (allZero N)) {x} ≤ bg

/-- Singleton measurement probability equals squared amplitude modulus. -/
@[simp] theorem measureProb_singleton {ι : Type*} (ψ : EuclideanSpace ℂ ι) (x : ι) :
    measureProb ψ {x} = ‖ψ.ofLp x‖ ^ 2 := by
  simp [measureProb]

/-- **Frobenius-to-Statevector Error Bound**: applying an operator perturbation `E` to `|0⟩^{⊗ N}`
yields a statevector perturbation whose Euclidean norm is at most the Frobenius norm `‖E‖`. -/
theorem norm_mulVec_allZero_le_frobenius {N : ℕ}
    (E : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    ‖WithLp.toLp 2 (E *ᵥ (allZeroKet N).ofLp)‖ ≤ ‖E‖ := by
  have hcol : ∀ y : Fin N → Bool, (E *ᵥ (allZeroKet N).ofLp) y = E y (allZero N) := by
    intro y
    simp only [Matrix.mulVec, dotProduct, allZeroKet_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsq : ‖WithLp.toLp 2 (E *ᵥ (allZeroKet N).ofLp)‖ ^ 2 ≤ ‖E‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    rw [WithLp.ofLp_toLp, hcol y]
    simpa [Real.rpow_two] using Finset.single_le_sum (f := fun x ↦ ‖E y x‖ ^ 2)
      (fun x _ ↦ sq_nonneg _) (Finset.mem_univ (allZero N))
  exact le_of_sq_le_sq hsq (norm_nonneg E)

/-- Operator Frobenius approximation error upper-bounds statevector Euclidean error on `|0⟩^{⊗ N}`
(connecting Section 2 SVD compression error to Section 3.2 output state accuracy). -/
theorem norm_sub_mulVec_allZero_le_frobenius {N : ℕ}
    (A B : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    ‖WithLp.toLp 2 (A *ᵥ (allZeroKet N).ofLp) - WithLp.toLp 2 (B *ᵥ (allZeroKet N).ofLp)‖ ≤
      ‖A - B‖ := by
  have hsub : WithLp.toLp 2 (A *ᵥ (allZeroKet N).ofLp) -
      WithLp.toLp 2 (B *ᵥ (allZeroKet N).ofLp) =
      WithLp.toLp 2 ((A - B) *ᵥ (allZeroKet N).ofLp) := by
    ext y
    simp [Matrix.sub_mulVec]
  rw [hsub]
  exact norm_mulVec_allZero_le_frobenius (A - B)

/-- **Statistical Distance Bound for Quantum Measurements**: the total variation (statistical)
distance `dist (measure ψ hψ) (measure φ hφ)` between computational-basis measurement distributions
of two unit states is at most `‖ψ - φ‖`. -/
theorem dist_measure_le_norm_sub {ι : Type*} [Fintype ι]
    {ψ φ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    dist (measure ψ hψ) (measure φ hφ) ≤ ‖ψ - φ‖ := by
  classical
  let p : ι → ℝ := fun x ↦ ‖ψ.ofLp x‖ ^ 2
  let q : ι → ℝ := fun x ↦ ‖φ.ofLp x‖ ^ 2
  have hp_sum : ∑ x : ι, p x = 1 := by
    simpa [p, measureProb] using (measureProb_univ ψ).trans (by rw [hψ, one_pow])
  have hq_sum : ∑ x : ι, q x = 1 := by
    simpa [q, measureProb] using (measureProb_univ φ).trans (by rw [hφ, one_pow])
  let S : Finset ι := Finset.univ.filter fun x ↦ q x ≤ p x
  have hS_ge : ∀ x ∈ S, |p x - q x| = p x - q x := by
    intro x hx
    exact abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hx).2)
  have hSc_lt : ∀ x ∈ Sᶜ, |p x - q x| = q x - p x := by
    intro x hx
    have hlt : p x < q x := not_le.mp (fun hle ↦ (Finset.mem_compl.mp hx)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hle⟩))
    exact abs_of_neg (sub_neg.mpr hlt) |>.trans (neg_sub _ _)
  have hcompl_eq : ∑ x ∈ Sᶜ, (q x - p x) = ∑ x ∈ S, (p x - q x) := by
    have hsp : ∑ x ∈ S, p x + ∑ x ∈ Sᶜ, p x = 1 := by
      rw [Finset.sum_add_sum_compl, hp_sum]
    have hsq : ∑ x ∈ S, q x + ∑ x ∈ Sᶜ, q x = 1 := by
      rw [Finset.sum_add_sum_compl, hq_sum]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    linarith
  have hdist : dist (measure ψ hψ) (measure φ hφ) = measureProb ψ S - measureProb φ S := by
    rw [Cslib.Probability.PMF.dist_eq]
    have htoReal : ∀ x : ι,
        |(measure ψ hψ x).toReal - (measure φ hφ x).toReal| = |p x - q x| := by
      intro x
      simp only [measure_apply, ENNReal.toReal_ofReal (sq_nonneg _), p, q]
    simp_rw [htoReal]
    rw [← Finset.sum_add_sum_compl S, Finset.sum_congr rfl hS_ge, Finset.sum_congr rfl hSc_lt,
      hcompl_eq, measureProb, measureProb, ← Finset.sum_sub_distrib]
    ring
  rw [hdist]
  exact (le_abs_self _).trans (abs_measureProb_sub_le_norm_sub hψ hφ S)

/-- **Peak Recovery Stability (Section 3.2)**: if a circuit `C` is peaked at `xPeak` with peak
weight `≥ p` and background `≤ bg`, then any unit approximate state `ψ_approx` within Euclidean
distance `δ` of `C.run (allZero N)` retains peak probability `≥ p - δ`, background `≤ bg + δ`, and
whenever `bg + 2 * δ < p`, `xPeak` remains the unique strict maximizer of the output distribution.
-/
theorem peak_recovery_stability {N : ℕ} {C : Circuit N} {xPeak : Fin N → Bool} {p bg δ : ℝ}
    (hpeak : IsPeakedWithGap C xPeak p bg)
    {ψ_approx : Qubits N} (hψ : ‖ψ_approx‖ = 1)
    (herr : ‖ψ_approx - C.run (allZero N)‖ ≤ δ) :
    p - δ ≤ measureProb ψ_approx {xPeak} ∧
      (∀ x : Fin N → Bool, x ≠ xPeak → measureProb ψ_approx {x} ≤ bg + δ) ∧
      (bg + 2 * δ < p →
        ∀ x : Fin N → Bool, x ≠ xPeak →
          measureProb ψ_approx {x} < measureProb ψ_approx {xPeak}) := by
  have hpeak_err :
      |measureProb ψ_approx {xPeak} - measureProb (C.run (allZero N)) {xPeak}| ≤ δ :=
    (abs_measureProb_sub_le_norm_sub hψ (Circuit.norm_run C (allZero N)) {xPeak}).trans herr
  have h1 : p - δ ≤ measureProb ψ_approx {xPeak} := by
    have := (abs_le.mp hpeak_err).1
    linarith [hpeak.1]
  have h2 : ∀ x : Fin N → Bool, x ≠ xPeak → measureProb ψ_approx {x} ≤ bg + δ := by
    intro x hx
    have hx_err : |measureProb ψ_approx {x} - measureProb (C.run (allZero N)) {x}| ≤ δ :=
      (abs_measureProb_sub_le_norm_sub hψ (Circuit.norm_run C (allZero N)) {x}).trans herr
    have := (abs_le.mp hx_err).2
    linarith [hpeak.2 x hx]
  refine ⟨h1, h2, fun hgap x hx ↦ ?_⟩
  linarith [h1, h2 x hx]

/-! ### Section 2.3: Exact Left-to-Right MPS Conditional Sampling -/

/-- The prefix of the first `k` bits of an `N`-bit string `x`. -/
@[expose] def takeBits {N : ℕ} (x : Fin N → Bool) (k : ℕ) (hk : k ≤ N) : Fin k → Bool :=
  fun i ↦ x ⟨i.val, lt_of_lt_of_le i.isLt hk⟩

/-- The finset of all `N`-bit strings whose first `k` bits match `pref`. -/
def prefixEvent {N : ℕ} (k : ℕ) (hk : k ≤ N) (pref : Fin k → Bool) :
    Finset (Fin N → Bool) :=
  Finset.univ.filter fun x ↦ ∀ i : Fin k, x ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ = pref i

/-- Marginal probability weight of all bitstrings sharing the `k`-bit prefix `pref`
(Section 2.3). -/
noncomputable def prefixWeight {N : ℕ} (ψ : Qubits N) (k : ℕ) (hk : k ≤ N)
    (pref : Fin k → Bool) : ℝ :=
  measureProb ψ (prefixEvent k hk pref)

/-- Conditional probability `P(X_k = b | X_{0..k-1} = pref)` at qubit `k` during left-to-right
sequential sampling (Section 2.3), with a normalized fallback on zero-probability prefixes. -/
noncomputable def condBitProb {N : ℕ} (ψ : Qubits N) (k : ℕ) (hk : k < N)
    (pref : Fin k → Bool) (b : Bool) : ℝ :=
  let w := prefixWeight ψ k (Nat.le_of_lt hk) pref
  if w = 0 then (if b = false then 1 else 0)
  else prefixWeight ψ (k + 1) hk (Fin.snoc pref b) / w

/-- Joint probability assigned to bitstring `x` by left-to-right sequential conditional sampling
(Section 2.3). -/
noncomputable def sequentialSampleProb {N : ℕ} (ψ : Qubits N) (x : Fin N → Bool) : ℝ :=
  ∏ k : Fin N, condBitProb ψ k.val k.isLt (takeBits x k.val (Nat.le_of_lt k.isLt)) (x k)

private theorem prefixEvent_zero {N : ℕ} (pref : Fin 0 → Bool) :
    prefixEvent (N := N) 0 (Nat.zero_le N) pref = Finset.univ := by
  ext x
  simp [prefixEvent]

private theorem prefixEvent_full {N : ℕ} (x : Fin N → Bool) :
    prefixEvent N le_rfl (takeBits x N le_rfl) = {x} := by
  ext y
  rw [prefixEvent, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Finset.mem_singleton, takeBits]
  constructor
  · intro h
    funext i
    exact h i
  · rintro rfl i
    rfl

private theorem prefixEvent_split {N : ℕ} {k : ℕ} (hk : k < N) (pref : Fin k → Bool) :
    prefixEvent (k + 1) hk (Fin.snoc pref false) ∪
        prefixEvent (k + 1) hk (Fin.snoc pref true) =
      prefixEvent k (Nat.le_of_lt hk) pref ∧
    Disjoint (prefixEvent (k + 1) hk (Fin.snoc pref false))
      (prefixEvent (k + 1) hk (Fin.snoc pref true)) := by
  constructor
  · ext x
    simp only [Finset.mem_union, prefixEvent, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h | h) i
      · simpa [Fin.snoc_castSucc] using h i.castSucc
      · simpa [Fin.snoc_castSucc] using h i.castSucc
    · intro h
      cases hxk : x ⟨k, hk⟩ with
      | false =>
        left
        intro i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa [Fin.snoc_last] using hxk
        · simpa [Fin.snoc_castSucc] using h j
      | true =>
        right
        intro i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa [Fin.snoc_last] using hxk
        · simpa [Fin.snoc_castSucc] using h j
  · rw [Finset.disjoint_left]
    intro x h0 h1
    have hf := (Finset.mem_filter.mp h0).2 (Fin.last k)
    have ht := (Finset.mem_filter.mp h1).2 (Fin.last k)
    simp only [Fin.snoc_last] at hf ht
    have : false = true := hf.symm.trans ht
    exact Bool.false_ne_true this

/-- Marginal prefix weights split additively over the next qubit's bit value `b ∈ {false, true}`. -/
theorem prefixWeight_split {N : ℕ} (ψ : Qubits N) {k : ℕ} (hk : k < N) (pref : Fin k → Bool) :
    prefixWeight ψ (k + 1) hk (Fin.snoc pref false) +
        prefixWeight ψ (k + 1) hk (Fin.snoc pref true) =
      prefixWeight ψ k (Nat.le_of_lt hk) pref := by
  rcases prefixEvent_split hk pref with ⟨hunion, hdisj⟩
  simp only [prefixWeight, measureProb, ← Finset.sum_union hdisj, hunion]

/-- Every conditional bit probability is nonnegative. -/
theorem condBitProb_nonneg {N : ℕ} (ψ : Qubits N) (k : ℕ) (hk : k < N)
    (pref : Fin k → Bool) (b : Bool) :
    0 ≤ condBitProb ψ k hk pref b := by
  unfold condBitProb
  dsimp only
  split_ifs
  · exact zero_le_one
  · exact le_rfl
  · exact div_nonneg (measureProb_nonneg _ _) (measureProb_nonneg _ _)

/-- The conditional bit probabilities at site `k` sum to `1` for every prefix `pref`. -/
theorem condBitProb_sum_one {N : ℕ} (ψ : Qubits N) (k : ℕ) (hk : k < N)
    (pref : Fin k → Bool) :
    condBitProb ψ k hk pref false + condBitProb ψ k hk pref true = 1 := by
  unfold condBitProb
  by_cases hw : prefixWeight ψ k (Nat.le_of_lt hk) pref = 0
  · simp [hw]
  · simp only [hw, ↓reduceIte, ← add_div, prefixWeight_split]
    exact div_self hw

private theorem takeBits_snoc {N : ℕ} (x : Fin N → Bool) {k : ℕ} (hk : k < N) :
    Fin.snoc (takeBits x k (Nat.le_of_lt hk)) (x ⟨k, hk⟩) = takeBits x (k + 1) hk := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [Fin.snoc_last, takeBits]
  · simp [Fin.snoc_castSucc, takeBits]

/-- **Section 2.3 Exact Sequential Sampling Theorem**: left-to-right conditional sampling reproduces
the exact Born probability `‖ψ.ofLp x‖ ^ 2` for every unit state `ψ` and every bitstring `x`. -/
theorem sequentialSampleProb_eq_born {N : ℕ} {ψ : Qubits N} (hψ : ‖ψ‖ = 1)
    (x : Fin N → Bool) :
    sequentialSampleProb ψ x = ‖ψ.ofLp x‖ ^ 2 := by
  have hprefix : ∀ (m : ℕ) (hm : m ≤ N),
      (∏ i : Fin m, condBitProb ψ i.val (lt_of_lt_of_le i.isLt hm)
        (takeBits x i.val (Nat.le_of_lt (lt_of_lt_of_le i.isLt hm)))
        (x ⟨i.val, lt_of_lt_of_le i.isLt hm⟩)) =
      prefixWeight ψ m hm (takeBits x m hm) := by
    intro m
    induction m with
    | zero =>
      intro hm
      simp [prefixWeight, prefixEvent_zero, measureProb_univ, hψ]
    | succ m ih =>
      intro hm
      rw [Fin.prod_univ_castSucc]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hm)]
      unfold condBitProb
      by_cases hw : prefixWeight ψ m (Nat.le_of_succ_le hm)
          (takeBits x m (Nat.le_of_succ_le hm)) = 0
      · simp only [hw, ↓reduceIte, zero_mul]
        have hsub : prefixEvent (m + 1) hm (takeBits x (m + 1) hm) ⊆
            prefixEvent m (Nat.le_of_succ_le hm) (takeBits x m (Nat.le_of_succ_le hm)) := by
          intro y hy
          rw [prefixEvent, Finset.mem_filter] at hy ⊢
          refine ⟨Finset.mem_univ y, fun i ↦ ?_⟩
          exact hy.2 i.castSucc
        have hle : prefixWeight ψ (m + 1) hm (takeBits x (m + 1) hm) ≤
            prefixWeight ψ m (Nat.le_of_succ_le hm) (takeBits x m (Nat.le_of_succ_le hm)) :=
          measureProb_mono ψ hsub
        have hge : 0 ≤ prefixWeight ψ (m + 1) hm (takeBits x (m + 1) hm) :=
          measureProb_nonneg ψ _
        linarith
      · simp only [hw, ↓reduceIte, takeBits_snoc]
        exact mul_div_cancel₀ _ hw
  have hfull := hprefix N le_rfl
  simpa [sequentialSampleProb, prefixWeight, prefixEvent_full] using hfull

/-- The exact PMF of left-to-right sequential conditional sampling from a unit state `ψ`
(Section 2.3). -/
noncomputable def sequentialSamplePMF {N : ℕ} (ψ : Qubits N) (hψ : ‖ψ‖ = 1) :
    PMF (Fin N → Bool) :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (sequentialSampleProb ψ x)) <| by
    simp_rw [sequentialSampleProb_eq_born hψ]
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity, ← EuclideanSpace.norm_sq_eq, hψ,
      one_pow, ENNReal.ofReal_one]

/-- Left-to-right sequential conditional sampling produces the exact computational-basis
measurement distribution `measure ψ hψ` (Section 2.3). -/
theorem sequentialSamplePMF_eq_measure {N : ℕ} (ψ : Qubits N) (hψ : ‖ψ‖ = 1) :
    sequentialSamplePMF ψ hψ = measure ψ hψ := by
  ext x
  simp [sequentialSamplePMF, measure_apply, sequentialSampleProb_eq_born hψ]

/-- Right-environment Gram matrix `E_k` of an MPS `M` at bond `k`, constructed by contracting
sites `N - 1` down to `k` (`E_N = I`, `E_k = ∑_{b ∈ {0,1}} A^{[k]b} E_{k+1} (A^{[k]b})ᴴ`).
Enables `O(χ^3)` exact computation of marginal prefix probabilities without enumerating
suffix bitstrings (Section 2.3). -/
def mpsRightEnv {N : ℕ} (M : MPS N) :
    (d k : ℕ) → (h : k + d = N) →
      Matrix (Fin (M.bondDim ⟨k, by omega⟩)) (Fin (M.bondDim ⟨k, by omega⟩)) ℂ
  | 0, _, _ => 1
  | d + 1, k, h =>
    have hklt : k < N := by omega
    let E_next := mpsRightEnv M d (k + 1) (by omega)
    let A0 := M.tensor ⟨k, hklt⟩ false
    let A1 := M.tensor ⟨k, hklt⟩ true
    A0 * E_next * A0ᴴ + A1 * E_next * A1ᴴ

private theorem mps_contractPrefix_congr {N : ℕ} (M : MPS N) {x y : Fin N → Bool}
    (k : ℕ) (hk : k ≤ N) (hxy : ∀ j : Fin N, j.val < k → x j = y j) :
    M.contractPrefix x k hk = M.contractPrefix y k hk := by
  induction k with
  | zero =>
    rw [MPS.contractPrefix_zero, MPS.contractPrefix_zero]
  | succ k ih =>
    rw [MPS.contractPrefix_succ, MPS.contractPrefix_succ,
      ih (Nat.le_of_succ_le hk) (fun j hj ↦ hxy j (Nat.lt_succ_of_lt hj)),
      hxy ⟨k, hk⟩ (Nat.lt_succ_self k)]

private theorem mpsRightEnv_prefixWeight_aux {N : ℕ} (M : MPS N) :
    ∀ (d k : ℕ) (h : k + d = N) (x : Fin N → Bool),
      let hk : k ≤ N := by omega
      let L := M.contractPrefix x k hk
      let idx0 : Fin (M.bondDim ⟨0, Nat.zero_lt_succ N⟩) :=
        ⟨0, by rw [M.left_boundary]; exact zero_lt_one⟩
      (L * mpsRightEnv M d k h * Lᴴ) idx0 idx0 =
        (prefixWeight M.toState k hk (takeBits x k hk) : ℂ) := by
  intro d
  induction d with
  | zero =>
    intro k h x
    have hkN : k = N := by omega
    subst hkN
    dsimp only [mpsRightEnv]
    rw [Matrix.mul_one]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    have huniq : ∀ a : Fin (M.bondDim ⟨k, Nat.lt_succ_self k⟩),
        a = ⟨0, by rw [M.right_boundary]; exact zero_lt_one⟩ := by
      intro a
      exact Fin.ext (Nat.lt_one_iff.mp (lt_of_lt_of_eq a.isLt M.right_boundary))
    rw [Finset.sum_eq_single ⟨0, by rw [M.right_boundary]; exact zero_lt_one⟩
      (fun a _ ha ↦ False.elim (ha (huniq a))) (fun hmem ↦ False.elim (hmem (Finset.mem_univ _)))]
    rw [← MPS.amp_eq]
    change M.amp x * (starRingEnd ℂ) (M.amp x) =
      (prefixWeight M.toState k le_rfl (takeBits x k le_rfl) : ℂ)
    rw [prefixWeight, prefixEvent_full, measureProb_singleton, MPS.toState_apply,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
  | succ d ih =>
    intro k h x
    have hklt : k < N := by omega
    have hkle : k ≤ N := Nat.le_of_lt hklt
    have hk1le : k + 1 ≤ N := hklt
    let idx0 : Fin (M.bondDim ⟨0, Nat.zero_lt_succ N⟩) :=
      ⟨0, by rw [M.left_boundary]; exact zero_lt_one⟩
    let L := M.contractPrefix x k hkle
    let E_next := mpsRightEnv M d (k + 1) (by omega)
    let A0 := M.tensor ⟨k, hklt⟩ false
    let A1 := M.tensor ⟨k, hklt⟩ true
    let x0 : Fin N → Bool := Function.update x ⟨k, hklt⟩ false
    let x1 : Fin N → Bool := Function.update x ⟨k, hklt⟩ true
    have hx0_pref : M.contractPrefix x0 (k + 1) hk1le = L * A0 := by
      rw [MPS.contractPrefix_succ]
      simp only [x0, Function.update_self]
      congr 1
      exact mps_contractPrefix_congr M k hkle fun j hj ↦
        Function.update_of_ne (fun heq ↦ Nat.ne_of_lt hj (congrArg Fin.val heq)) false x
    have hx1_pref : M.contractPrefix x1 (k + 1) hk1le = L * A1 := by
      rw [MPS.contractPrefix_succ]
      simp only [x1, Function.update_self]
      congr 1
      exact mps_contractPrefix_congr M k hkle fun j hj ↦
        Function.update_of_ne (fun heq ↦ Nat.ne_of_lt hj (congrArg Fin.val heq)) true x
    have ht0 : takeBits x0 (k + 1) hk1le = Fin.snoc (takeBits x k hkle) false := by
      funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [takeBits, x0, Fin.snoc_last]
      · simp only [takeBits, x0, Fin.snoc_castSucc, Fin.val_castSucc]
        have hne : (⟨j.val, lt_of_lt_of_le j.isLt hkle⟩ : Fin N) ≠ ⟨k, hklt⟩ :=
          fun heq ↦ Nat.ne_of_lt j.isLt (congrArg Fin.val heq)
        exact Function.update_of_ne hne false x
    have ht1 : takeBits x1 (k + 1) hk1le = Fin.snoc (takeBits x k hkle) true := by
      funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [takeBits, x1, Fin.snoc_last]
      · simp only [takeBits, x1, Fin.snoc_castSucc, Fin.val_castSucc]
        have hne : (⟨j.val, lt_of_lt_of_le j.isLt hkle⟩ : Fin N) ≠ ⟨k, hklt⟩ :=
          fun heq ↦ Nat.ne_of_lt j.isLt (congrArg Fin.val heq)
        exact Function.update_of_ne hne true x
    have hsplit_mat :
        L * (A0 * E_next * A0ᴴ + A1 * E_next * A1ᴴ) * Lᴴ =
          (L * A0) * E_next * (L * A0)ᴴ + (L * A1) * E_next * (L * A1)ᴴ := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    change (L * (A0 * E_next * A0ᴴ + A1 * E_next * A1ᴴ) * Lᴴ) idx0 idx0 =
      (prefixWeight M.toState k hkle (takeBits x k hkle) : ℂ)
    rw [hsplit_mat, Matrix.add_apply, ← hx0_pref, ← hx1_pref,
      ih (k + 1) (by omega) x0, ih (k + 1) (by omega) x1, ht0, ht1,
      ← Complex.ofReal_add, prefixWeight_split]

/-- **Section 2.3 MPS Tensor Contraction Identity**: the `(0, 0)` entry of the contracted prefix
and right-environment tensor network `L_k * E_k * L_kᴴ` equals the exact marginal prefix
probability `prefixWeight M.toState k hk (takeBits x k hk)`. -/
theorem mpsPrefixWeight_eq {N : ℕ} (M : MPS N) (k : ℕ) (hk : k ≤ N) (x : Fin N → Bool) :
    let L := M.contractPrefix x k hk
    let idx0 : Fin (M.bondDim ⟨0, Nat.zero_lt_succ N⟩) :=
      ⟨0, by rw [M.left_boundary]; exact zero_lt_one⟩
    (L * mpsRightEnv M (N - k) k (by omega) * Lᴴ) idx0 idx0 =
      (prefixWeight M.toState k hk (takeBits x k hk) : ℂ) :=
  mpsRightEnv_prefixWeight_aux M (N - k) k (by omega) x

/-! ### Non-Degenerate End-to-End Pipeline Witness -/

private def embedSingleWire {N : ℕ} (q : Fin N) : Fin 1 ↪ Fin N :=
  ⟨fun _ ↦ q, fun a b _ ↦ Subsingleton.elim a b⟩

/-- **Unconditional Non-Degenerate End-to-End Pipeline Witness**: constructs a concrete 3-qubit
non-linear 2-local entangling circuit (`H`, long-range `CNOT(0, 2)`, obfuscation `SWAP(0, 2)`,
and `X` peak preparation on non-zero target `010`) that simultaneously satisfies:
1. `TwoLocal C`, `¬IsLinearCircuit C`, and `IsLinearCircuit (transpileLinear C)`;
2. `IsPeakedWithGap C xPeak 1 0` with `xPeak ≠ allZero 3`;
3. nontrivial initial obfuscation bond dimension `opSchmidtRank (permOp π).1 j = 4` on both cuts,
   collapsed to `1` in a single unswapping-and-rewiring pass with exact mirror cancellation;
4. exact Algorithm 1 contraction (`runContraction`) under both greedy/alternating and
   parallel/adaptive modes and exact sequential MPS sampling recovery (`sequentialSamplePMF`). -/
theorem witness_peaked_obfuscated_mirror_pipeline :
    ∃ (C U : Circuit 3) (π : Equiv.Perm (Fin 3)) (xPeak : Fin 3 → Bool),
      xPeak ≠ allZero 3 ∧
      Cslib.Circuits.Frontier.TwoLocal C ∧
      ¬IsLinearCircuit C ∧
      IsLinearCircuit (transpileLinear C) ∧
      IsPeakedWithGap C xPeak 1 0 ∧
      (∀ j : Fin 2, opSchmidtRank (permOp π).1 j = 4) ∧
      (let st_obf : ContractionState 3 :=
         ⟨daggerCircuit (reindexCircuit π U), (permOp π).1, U, 1⟩
       let st1 := unswapAndRewireStep .greedy 0 st_obf
       st1.center = 1 ∧
         st1.leftCircuit = daggerCircuit st1.rightCircuit ∧
         absorbAlternatingStep^[U.length] st1 = ⟨[], 1, [], st1.outPerm⟩) ∧
      (runContraction .greedy .alternating 0 0 C).evalState = ket xPeak ∧
      (runContraction .parallel .adaptive 0 0 C).evalState = ket xPeak ∧
      sequentialSamplePMF (runContraction .greedy .alternating 0 0 C).evalState
        (runContraction_norm .greedy .alternating 0 0 C) = C.measure (allZero 3) ∧
      sequentialSampleProb (runContraction .greedy .alternating 0 0 C).evalState xPeak = 1 := by
  let h02 : (0 : Fin 3) ≠ 2 := by decide
  let xPeak : Fin 3 → Bool := fun i ↦ decide (i = 1)
  let prepGate : PlacedGate 3 := ⟨1, Gate.not, embedSingleWire 1⟩
  let hGate : PlacedGate 3 := ⟨1, Gate.hadamard, embedSingleWire 0⟩
  let cnotGate : PlacedGate 3 := ⟨2, Gate.cnot, pairEmb h02⟩
  let U : Circuit 3 := [hGate, cnotGate]
  let π : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let swGate : PlacedGate 3 := placedSwap h02
  let C : Circuit 3 := [prepGate] ++ U ++ [swGate] ++ daggerCircuit (reindexCircuit π U)
  have hxne : xPeak ≠ allZero 3 := by
    intro h
    have := congrFun h 1
    simp [xPeak, allZero_apply] at this
  have h2loc : Cslib.Circuits.Frontier.TwoLocal C := by
    intro g hg
    have hU2 : Cslib.Circuits.Frontier.TwoLocal U := by
      intro x hx
      simp only [U, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> decide
    simp only [C, List.mem_append, List.mem_singleton] at hg
    rcases hg with ((rfl | hxU) | rfl) | hdag
    · decide
    · exact hU2 g hxU
    · decide
    · exact twoLocal_daggerCircuit (twoLocal_reindexCircuit π hU2) g hdag
  have hnotlin : ¬IsLinearCircuit C := by
    intro hlin
    have hcnot_mem : cnotGate ∈ C := by simp [C, U]
    have habs := (hlin cnotGate hcnot_mem).2 rfl
    change Int.natAbs ((0 : ℕ) - (2 : ℕ) : ℤ) = 1 at habs
    omega
  have hmatC : C.matrix = permOp π * prepGate.matrix := by
    have hsw : swGate.matrix = permOp π := placedSwap_matrix_eq_permOp h02
    simp only [C, Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
      matrix_daggerCircuit, matrix_reindexCircuit, hsw]
    group
  have hprep_eval : prepGate.eval (ket (allZero 3)) = ket xPeak := by
    ext y
    rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, ket_apply]
    have hnot_apply : ∀ a b : Fin 1 → Bool,
        (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) a b =
          if a = (fun _ ↦ !b 0) then 1 else 0 := by
      intro a b
      exact Gate.ofPerm_apply _ a b
    by_cases hy : y = xPeak
    · subst hy
      have hoff : ∀ j : Fin 3, (¬∃ i : Fin 1, embedSingleWire 1 i = j) →
          xPeak j = allZero 3 j := by
        intro j hj
        fin_cases j
        · rfl
        · exact False.elim (hj ⟨0, rfl⟩)
        · rfl
      have hfun : (xPeak ∘ embedSingleWire 1) = fun _ ↦ !(allZero 3 ∘ embedSingleWire 1) 0 := by
        funext i
        fin_cases i
        rfl
      simp only [prepGate, ↓reduceIte, hnot_apply]
      rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hoff)),
        ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hfun))]
    · simp only [hy, ↓reduceIte, prepGate, hnot_apply]
      split_ifs with hoff hfun
      · exfalso
        apply hy
        funext j
        fin_cases j
        · exact hoff 0 (fun ⟨i, hi⟩ ↦ by cases hi)
        · have h1 := congrFun hfun 0
          change y 1 = true at h1
          simpa [xPeak] using h1
        · exact hoff 2 (fun ⟨i, hi⟩ ↦ by cases hi)
      · rfl
      · rfl
  have hrunC : C.run (allZero 3) = ket xPeak := by
    change unitaryEquiv C.matrix (ket (allZero 3)) = ket xPeak
    rw [hmatC, unitaryEquiv_mul]
    change unitaryEquiv (permOp π) (prepGate.eval (ket (allZero 3))) = ket xPeak
    rw [hprep_eval, permOp_eval_ket]
    congr 1
    funext i
    fin_cases i <;> rfl
  have hpeaked : IsPeakedWithGap C xPeak 1 0 := by
    refine ⟨?_, ?_⟩
    · rw [hrunC, measureProb_ket]
      simp
    · intro x hx
      rw [hrunC, measureProb_ket]
      simp [hx.symm]
  have hrank4 : ∀ j : Fin 2, opSchmidtRank (permOp π).1 j = 4 := by
    intro j
    rw [opSchmidtRank_permOp]
    have hc : crossingCount π j = 1 := by
      fin_cases j
      · change (Finset.univ.filter fun q : Fin 3 ↦ q.val ≤ 0 ∧ 0 < (π q).val).card = 1
        decide
      · change (Finset.univ.filter fun q : Fin 3 ↦ q.val ≤ 1 ∧ 1 < (π q).val).card = 1
        decide
    rw [hc]
    norm_num
  have hobf := obfuscated_mirror_exact_cancellation .greedy π U
  have hcon_g := (runContraction_evalState .greedy .alternating 0 0 C).1
  have hcon_p := (runContraction_evalState .parallel .adaptive 0 0 C).1
  refine ⟨C, U, π, xPeak, hxne, h2loc, hnotlin, isLinearCircuit_transpileLinear h2loc,
    hpeaked, hrank4, ⟨hobf.1, hobf.2.2.1, hobf.2.2.2.2.2⟩,
    hcon_g.trans hrunC, hcon_p.trans hrunC, ?_, ?_⟩
  · rw [sequentialSamplePMF_eq_measure, runContraction_measure_eq]
  · rw [sequentialSampleProb_eq_born (runContraction_norm .greedy .alternating 0 0 C),
      hcon_g, hrunC, ket_apply]
    simp

end Papers.arxiv_2604_21908
