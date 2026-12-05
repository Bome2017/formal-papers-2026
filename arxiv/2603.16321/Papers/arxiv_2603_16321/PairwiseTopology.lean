module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cyrille Yetuyetu Kesiku, Begonya
   Garcia-Zapirain, "How Quantum Circuits Actually Learn: A Causal Identification of Genuine
   Quantum Contributions", arXiv:2603.16321 (v1), https://arxiv.org/abs/2603.16321. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_16321.QuantumCircuits
public import Papers.arxiv_2603_16321.QuantumMediators

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
import PaperLib.LinearAlgebra.QuantumInformation.QAOA
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Four-Qubit Pairwise Product-State Preservation and Deep Entangling Circuit Contrast

This module formalizes bipartite product states and proves that the four-qubit `pairwise`
architecture (with disjoint CNOT pairs `(0, 1)` and `(2, 3)`) preserves bipartite product states
across the equal bipartition `{0, 1} | {2, 3}` at every circuit depth $d$, yielding identically
zero entanglement entropy, zero quantum mutual information, unit purity, and zero linear entropy.
Conversely, it proves that a single brick-layer `deep` ansatz layer on `QubitSpace 4` prepares a
genuinely entangled four-qubit state across `{0, 1} | {2, 3}` (`entanglementEntropy = 1`,
`bipartiteMutualInfo = 2`, `subsystemPurity = 1/2`, `subsystemLinearEntropy = 1/2`) and evaluates
`predictedProb`, `directionalOutcome`, and `binaryCrossEntropy` across both architectures
(`arXiv:2603.16321v1`).

## Main declarations

- **Bipartite product states**: `IsBipartiteProductState`, `isBipartiteProductState_def`,
  `isBipartiteProductState_zeroKet`, `isBipartiteProductState_rxGateEquiv_four`,
  `isBipartiteProductState_ryGateEquiv_four`, `isBipartiteProductState_cnotGateEquiv_zero_one`,
  `isBipartiteProductState_cnotGateEquiv_two_three`,
  `isBipartiteProductState_trainedCircuitState_pairwise`.
- **Product-state and pairwise mediator values**:
  `entanglementEntropy_of_isBipartiteProductState`,
  `bipartiteMutualInfo_of_isBipartiteProductState`,
  `subsystemPurity_of_isBipartiteProductState`,
  `subsystemLinearEntropy_of_isBipartiteProductState`,
  `entanglementEntropy_pairwise_eq_zero`, `bipartiteMutualInfo_pairwise_eq_zero`,
  `subsystemPurity_pairwise_eq_one`, `subsystemLinearEntropy_pairwise_eq_zero`,
  `mediatorVector_pairwise`.
- **Four-qubit `deep` entangling circuit & readout contrast**:
  `labelFeatureVec`, `deepEntanglingParams`, `pairwiseHalfParams`,
  `trainedCircuitState_deep_entangling_apply`, `entanglementEntropy_deep_entangling`,
  `bipartiteMutualInfo_deep_entangling`, `subsystemPurity_deep_entangling`,
  `subsystemLinearEntropy_deep_entangling`, `mediatorVector_deep_entangling`,
  `predictedProb_deep_entangling`, `directionalOutcome_deep_entangling`,
  `predictedProb_pairwise_half`, `directionalOutcome_pairwise_half`,
  `binaryCrossEntropy_pairwise_half_gt_deep`.
- **Five-topology entanglement characterization**:
  `entanglementEntropy_nonPairwise_eq_one`, `exists_pos_entanglementEntropy_iff_ne_pairwise`.

## Source correspondence

- `arXiv:2603.16321v1`, Section 4 (*Quantum Circuit Architectures*, *Readout, Loss, and Outcome
  Transformation*, *Quantum Mediator Computation*), Supplementary Fig. 1 / Fig. 11
  (`\label{fig11}`, panels B and E; using Section 4's prose specification for `deep` with
  two-axis $R_X, R_Y$ rotations and staggered periodic CNOT bonds closing the 4-qubit cycle),
  Fig. 5, and Supplementary Tables 1--3.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_16321

open scoped BigOperators ComplexOrder InnerProductSpace Matrix

/-! ### Section 1: Pairwise Topology Product-State Preservation -/

section PairwiseProductState

/-- A state $\psi \in \mathrm{QubitSpace}(n)$ is a normalized bipartite product state across
`bipartiteBitEquiv n` if its amplitudes factor as $v(x_A) w(x_B)$ for normalized subsystem state
vectors $v, w$. -/
def IsBipartiteProductState {n : ℕ} (ψ : QuantumInformation.QubitSpace n) : Prop :=
  ∃ (v : (Fin (leftQubitCount n) → Bool) → ℂ)
    (w : (Fin (rightQubitCount n) → Bool) → ℂ),
    (∑ xL, ‖v xL‖ ^ 2 = 1) ∧
    (∑ xR, ‖w xR‖ ^ 2 = 1) ∧
    ∀ x : Fin n → Bool,
      ψ.ofLp x = v (bipartiteBitEquiv n x).1 * w (bipartiteBitEquiv n x).2

/-- Definitional expansion of `IsBipartiteProductState`. -/
lemma isBipartiteProductState_def {n : ℕ} (ψ : QuantumInformation.QubitSpace n) :
    IsBipartiteProductState ψ ↔
      ∃ (v : (Fin (leftQubitCount n) → Bool) → ℂ)
        (w : (Fin (rightQubitCount n) → Bool) → ℂ),
        (∑ xL, ‖v xL‖ ^ 2 = 1) ∧
        (∑ xR, ‖w xR‖ ^ 2 = 1) ∧
        ∀ x : Fin n → Bool,
          ψ.ofLp x = v (bipartiteBitEquiv n x).1 * w (bipartiteBitEquiv n x).2 := by rfl

private lemma sum_norm_sq_indicator_false (k : ℕ) :
    ∑ x : Fin k → Bool,
      ‖(if x = (fun _ ↦ false) then (1 : ℂ) else 0)‖ ^ 2 = 1 := by
  rw [Finset.sum_eq_single (fun _ : Fin k ↦ false)]
  · simp
  · intro b _ hb
    simp [hb]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- The computational basis state `zeroKet n` is a normalized bipartite product state for all $n$.
-/
theorem isBipartiteProductState_zeroKet (n : ℕ) :
    IsBipartiteProductState (zeroKet n) := by
  refine ⟨fun xL ↦ if xL = (fun _ ↦ false) then 1 else 0,
    fun xR ↦ if xR = (fun _ ↦ false) then 1 else 0,
    sum_norm_sq_indicator_false (leftQubitCount n),
    sum_norm_sq_indicator_false (rightQubitCount n), fun x ↦ ?_⟩
  rw [zeroKet_apply]
  have hzero : bipartiteBitEquiv n (zeroBasisBits n) =
      ((fun _ : Fin (leftQubitCount n) ↦ false),
        (fun _ : Fin (rightQubitCount n) ↦ false)) := by
    ext i
    · rw [bipartiteBitEquiv_fst_apply, zeroBasisBits_apply]
    · rw [bipartiteBitEquiv_snd_apply, zeroBasisBits_apply]
  have hiff : x = zeroBasisBits n ↔
      (bipartiteBitEquiv n x).1 = (fun _ ↦ false) ∧
        (bipartiteBitEquiv n x).2 = (fun _ ↦ false) := by
    rw [← (bipartiteBitEquiv n).injective.eq_iff, hzero, Prod.ext_iff]
  by_cases h1 : (bipartiteBitEquiv n x).1 = (fun _ ↦ false) <;>
    by_cases h2 : (bipartiteBitEquiv n x).2 = (fun _ ↦ false)
  · have hx : x = zeroBasisBits n := hiff.mpr ⟨h1, h2⟩
    dsimp only
    rw [show (if x = zeroBasisBits n then (1 : ℂ) else 0) = 1 from by simp [hx],
      show (if (bipartiteBitEquiv n x).1 = (fun _ ↦ false) then (1 : ℂ) else 0) = 1
        from by simp [h1],
      show (if (bipartiteBitEquiv n x).2 = (fun _ ↦ false) then (1 : ℂ) else 0) = 1
        from by simp [h2], mul_one]
  · have hx : x ≠ zeroBasisBits n := fun h ↦ h2 (hiff.mp h).2
    simp [hx, h1, h2]
  · have hx : x ≠ zeroBasisBits n := fun h ↦ h1 (hiff.mp h).1
    simp [hx, h1, h2]
  · have hx : x ≠ zeroBasisBits n := fun h ↦ h1 (hiff.mp h).1
    simp [hx, h1, h2]

private lemma bipartiteBitEquiv_bitFlip_left {n : ℕ} {i : Fin n}
    (hi : i.val < leftQubitCount n) (x : Fin n → Bool) :
    bipartiteBitEquiv n (QuantumInformation.bitFlip i x) =
      (QuantumInformation.bitFlip ⟨i.val, hi⟩ (bipartiteBitEquiv n x).1,
        (bipartiteBitEquiv n x).2) := by
  ext j
  · dsimp only
    rw [bipartiteBitEquiv_fst_apply, QuantumInformation.bitFlip_eval,
      QuantumInformation.bitFlip_eval, bipartiteBitEquiv_fst_apply, bipartiteBitEquiv_fst_apply]
    by_cases hj : j = ⟨i.val, hi⟩
    · simp [hj]
    · have hj' : (⟨j.val, by
          have := j.isLt; have := leftQubitCount_add_rightQubitCount n; omega⟩ : Fin n) ≠ i := by
        intro h
        have hv : j.val = i.val := congrArg Fin.val h
        exact hj (Fin.ext hv)
      simp [hj, hj']
  · dsimp only
    rw [bipartiteBitEquiv_snd_apply, QuantumInformation.bitFlip_ne, bipartiteBitEquiv_snd_apply]
    intro h
    have hval := congrArg Fin.val h
    dsimp at hval
    omega

private lemma bipartiteBitEquiv_bitFlip_right {n : ℕ} {i : Fin n}
    (hi : leftQubitCount n ≤ i.val) (x : Fin n → Bool) :
    bipartiteBitEquiv n (QuantumInformation.bitFlip i x) =
      ((bipartiteBitEquiv n x).1,
        QuantumInformation.bitFlip
          ⟨i.val - leftQubitCount n, by
            have := i.isLt; have := leftQubitCount_add_rightQubitCount n; omega⟩
          (bipartiteBitEquiv n x).2) := by
  ext j
  · dsimp only
    rw [bipartiteBitEquiv_fst_apply, QuantumInformation.bitFlip_ne, bipartiteBitEquiv_fst_apply]
    intro h
    have hval := congrArg Fin.val h
    dsimp at hval
    omega
  · dsimp only
    rw [bipartiteBitEquiv_snd_apply, QuantumInformation.bitFlip_eval,
      QuantumInformation.bitFlip_eval, bipartiteBitEquiv_snd_apply, bipartiteBitEquiv_snd_apply]
    by_cases hj : j = ⟨i.val - leftQubitCount n, by
        have := i.isLt; have := leftQubitCount_add_rightQubitCount n; omega⟩
    · have hj' : (⟨leftQubitCount n + j.val, by
          have := j.isLt; have := leftQubitCount_add_rightQubitCount n; omega⟩ : Fin n) = i :=
        Fin.ext (by simp [hj]; omega)
      have hj'' : (⟨leftQubitCount n + (i.val - leftQubitCount n), by
          have := i.isLt; have := leftQubitCount_add_rightQubitCount n; omega⟩ : Fin n) = i :=
        Fin.ext (by dsimp; omega)
      simp [hj, hj'']
    · have hj' : (⟨leftQubitCount n + j.val, by
          have := j.isLt; have := leftQubitCount_add_rightQubitCount n; omega⟩ : Fin n) ≠ i := by
        intro h
        have hval := congrArg Fin.val h
        dsimp at hval
        exact hj (Fin.ext (by dsimp; omega))
      simp [hj, hj']

private lemma bipartiteBitEquiv_cnotBit_left {n : ℕ} {ctrl tgt : Fin n}
    (hctrl : ctrl.val < leftQubitCount n) (htgt : tgt.val < leftQubitCount n)
    (x : Fin n → Bool) :
    bipartiteBitEquiv n (cnotBit ctrl tgt x) =
      (cnotBit ⟨ctrl.val, hctrl⟩ ⟨tgt.val, htgt⟩ (bipartiteBitEquiv n x).1,
        (bipartiteBitEquiv n x).2) := by
  have hxc : (bipartiteBitEquiv n x).1 ⟨ctrl.val, hctrl⟩ = x ctrl := by
    rw [bipartiteBitEquiv_fst_apply]
  rw [cnotBit_apply, cnotBit_apply, hxc]
  cases x ctrl
  · rfl
  · exact bipartiteBitEquiv_bitFlip_left htgt x

private lemma bipartiteBitEquiv_cnotBit_right {n : ℕ} {ctrl tgt : Fin n}
    (hctrl : leftQubitCount n ≤ ctrl.val) (htgt : leftQubitCount n ≤ tgt.val)
    (x : Fin n → Bool) :
    bipartiteBitEquiv n (cnotBit ctrl tgt x) =
      ((bipartiteBitEquiv n x).1,
        cnotBit
          ⟨ctrl.val - leftQubitCount n, by
            have := ctrl.isLt; have := leftQubitCount_add_rightQubitCount n; omega⟩
          ⟨tgt.val - leftQubitCount n, by
            have := tgt.isLt; have := leftQubitCount_add_rightQubitCount n; omega⟩
          (bipartiteBitEquiv n x).2) := by
  have hxc : (bipartiteBitEquiv n x).2
      ⟨ctrl.val - leftQubitCount n, by
        have := ctrl.isLt; have := leftQubitCount_add_rightQubitCount n; omega⟩ = x ctrl := by
    rw [bipartiteBitEquiv_snd_apply]
    congr 1
    exact Fin.ext (by dsimp; omega)
  rw [cnotBit_apply, cnotBit_apply, hxc]
  cases x ctrl
  · rfl
  · exact bipartiteBitEquiv_bitFlip_right htgt x

private lemma sum_norm_sq_gate_left {m : ℕ}
    (G : QuantumInformation.QubitSpace m ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace m)
    {v : (Fin m → Bool) → ℂ} (hv : ∑ x, ‖v x‖ ^ 2 = 1) :
    ∑ x, ‖(G (WithLp.toLp 2 v)).ofLp x‖ ^ 2 = 1 := by
  calc
    ∑ x, ‖(G (WithLp.toLp 2 v)).ofLp x‖ ^ 2 = ‖G (WithLp.toLp 2 v)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
    _ = ‖WithLp.toLp 2 v‖ ^ 2 := by
      rw [G.norm_map]
    _ = ∑ x, ‖v x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
    _ = 1 := hv

private lemma isBipartiteProductState_rxGateEquiv_left {n : ℕ} {i : Fin n}
    (hi : i.val < leftQubitCount n) (θ : ℝ)
    {ψ : QuantumInformation.QubitSpace n} (hψ : IsBipartiteProductState ψ) :
    IsBipartiteProductState (rxGateEquiv i θ ψ) := by
  rcases hψ with ⟨v, w, hv, hw, hfac⟩
  let iL : Fin (leftQubitCount n) := ⟨i.val, hi⟩
  refine ⟨(rxGateEquiv iL θ (WithLp.toLp 2 v)).ofLp, w,
    sum_norm_sq_gate_left (rxGateEquiv iL θ) hv, hw, fun x ↦ ?_⟩
  rw [rxGateEquiv_apply, hfac x, hfac (QuantumInformation.bitFlip i x),
    bipartiteBitEquiv_bitFlip_left hi x, rxGateEquiv_apply]
  dsimp [iL]
  ring

private lemma isBipartiteProductState_rxGateEquiv_right {n : ℕ} {i : Fin n}
    (hi : leftQubitCount n ≤ i.val) (θ : ℝ)
    {ψ : QuantumInformation.QubitSpace n} (hψ : IsBipartiteProductState ψ) :
    IsBipartiteProductState (rxGateEquiv i θ ψ) := by
  rcases hψ with ⟨v, w, hv, hw, hfac⟩
  let iR : Fin (rightQubitCount n) :=
    ⟨i.val - leftQubitCount n, by
      have := i.isLt; have := leftQubitCount_add_rightQubitCount n; omega⟩
  refine ⟨v, (rxGateEquiv iR θ (WithLp.toLp 2 w)).ofLp,
    hv, sum_norm_sq_gate_left (rxGateEquiv iR θ) hw, fun x ↦ ?_⟩
  rw [rxGateEquiv_apply, hfac x, hfac (QuantumInformation.bitFlip i x),
    bipartiteBitEquiv_bitFlip_right hi x, rxGateEquiv_apply]
  dsimp [iR]
  ring

private lemma isBipartiteProductState_ryGateEquiv_left {n : ℕ} {i : Fin n}
    (hi : i.val < leftQubitCount n) (θ : ℝ)
    {ψ : QuantumInformation.QubitSpace n} (hψ : IsBipartiteProductState ψ) :
    IsBipartiteProductState (ryGateEquiv i θ ψ) := by
  rcases hψ with ⟨v, w, hv, hw, hfac⟩
  let iL : Fin (leftQubitCount n) := ⟨i.val, hi⟩
  refine ⟨(ryGateEquiv iL θ (WithLp.toLp 2 v)).ofLp, w,
    sum_norm_sq_gate_left (ryGateEquiv iL θ) hv, hw, fun x ↦ ?_⟩
  rw [ryGateEquiv_apply, hfac x, hfac (QuantumInformation.bitFlip i x),
    bipartiteBitEquiv_bitFlip_left hi x, ryGateEquiv_apply]
  have hbit : (bipartiteBitEquiv n x).1 iL = x i := by
    rw [bipartiteBitEquiv_fst_apply]
  dsimp [iL] at hbit ⊢
  rw [hbit]
  ring

private lemma isBipartiteProductState_ryGateEquiv_right {n : ℕ} {i : Fin n}
    (hi : leftQubitCount n ≤ i.val) (θ : ℝ)
    {ψ : QuantumInformation.QubitSpace n} (hψ : IsBipartiteProductState ψ) :
    IsBipartiteProductState (ryGateEquiv i θ ψ) := by
  rcases hψ with ⟨v, w, hv, hw, hfac⟩
  let iR : Fin (rightQubitCount n) :=
    ⟨i.val - leftQubitCount n, by
      have := i.isLt; have := leftQubitCount_add_rightQubitCount n; omega⟩
  refine ⟨v, (ryGateEquiv iR θ (WithLp.toLp 2 w)).ofLp,
    hv, sum_norm_sq_gate_left (ryGateEquiv iR θ) hw, fun x ↦ ?_⟩
  rw [ryGateEquiv_apply, hfac x, hfac (QuantumInformation.bitFlip i x),
    bipartiteBitEquiv_bitFlip_right hi x, ryGateEquiv_apply]
  have hbit : (bipartiteBitEquiv n x).2 iR = x i := by
    rw [bipartiteBitEquiv_snd_apply]
    congr 1
    exact Fin.ext (by dsimp [iR]; omega)
  dsimp [iR] at hbit ⊢
  rw [hbit]
  ring

private lemma isBipartiteProductState_cnotGateEquiv_left {n : ℕ} {ctrl tgt : Fin n}
    (hctrl : ctrl.val < leftQubitCount n) (htgt : tgt.val < leftQubitCount n)
    (h : ctrl ≠ tgt) {ψ : QuantumInformation.QubitSpace n}
    (hψ : IsBipartiteProductState ψ) :
    IsBipartiteProductState (cnotGateEquiv ctrl tgt h ψ) := by
  rcases hψ with ⟨v, w, hv, hw, hfac⟩
  let ctrlL : Fin (leftQubitCount n) := ⟨ctrl.val, hctrl⟩
  let tgtL : Fin (leftQubitCount n) := ⟨tgt.val, htgt⟩
  have hL : ctrlL ≠ tgtL := fun heq ↦ by
    have hval : ctrlL.val = tgtL.val := congrArg Fin.val heq
    exact h (Fin.ext hval)
  refine ⟨(cnotGateEquiv ctrlL tgtL hL (WithLp.toLp 2 v)).ofLp, w,
    sum_norm_sq_gate_left (cnotGateEquiv ctrlL tgtL hL) hv, hw, fun x ↦ ?_⟩
  rw [cnotGateEquiv_apply, hfac (cnotBit ctrl tgt x),
    bipartiteBitEquiv_cnotBit_left hctrl htgt x, cnotGateEquiv_apply]

private lemma isBipartiteProductState_cnotGateEquiv_right {n : ℕ} {ctrl tgt : Fin n}
    (hctrl : leftQubitCount n ≤ ctrl.val) (htgt : leftQubitCount n ≤ tgt.val)
    (h : ctrl ≠ tgt) {ψ : QuantumInformation.QubitSpace n}
    (hψ : IsBipartiteProductState ψ) :
    IsBipartiteProductState (cnotGateEquiv ctrl tgt h ψ) := by
  rcases hψ with ⟨v, w, hv, hw, hfac⟩
  let ctrlR : Fin (rightQubitCount n) :=
    ⟨ctrl.val - leftQubitCount n, by
      have := ctrl.isLt; have := leftQubitCount_add_rightQubitCount n; omega⟩
  let tgtR : Fin (rightQubitCount n) :=
    ⟨tgt.val - leftQubitCount n, by
      have := tgt.isLt; have := leftQubitCount_add_rightQubitCount n; omega⟩
  have hR : ctrlR ≠ tgtR := fun heq ↦ by
    have hval : ctrlR.val = tgtR.val := congrArg Fin.val heq
    dsimp [ctrlR, tgtR] at hval
    exact h (Fin.ext (by omega))
  refine ⟨v, (cnotGateEquiv ctrlR tgtR hR (WithLp.toLp 2 w)).ofLp,
    hv, sum_norm_sq_gate_left (cnotGateEquiv ctrlR tgtR hR) hw, fun x ↦ ?_⟩
  rw [cnotGateEquiv_apply, hfac (cnotBit ctrl tgt x),
    bipartiteBitEquiv_cnotBit_right hctrl htgt x, cnotGateEquiv_apply]

/-- On $4$ qubits, every single-qubit $R_X$ rotation preserves normalized bipartite product states.
-/
theorem isBipartiteProductState_rxGateEquiv_four (i : Fin 4) (θ : ℝ)
    {ψ : QuantumInformation.QubitSpace 4} (hψ : IsBipartiteProductState ψ) :
    IsBipartiteProductState (rxGateEquiv i θ ψ) := by
  rcases lt_or_ge i.val (leftQubitCount 4) with hi | hi
  · exact isBipartiteProductState_rxGateEquiv_left hi θ hψ
  · exact isBipartiteProductState_rxGateEquiv_right hi θ hψ

/-- On $4$ qubits, every single-qubit $R_Y$ rotation preserves normalized bipartite product states.
-/
theorem isBipartiteProductState_ryGateEquiv_four (i : Fin 4) (θ : ℝ)
    {ψ : QuantumInformation.QubitSpace 4} (hψ : IsBipartiteProductState ψ) :
    IsBipartiteProductState (ryGateEquiv i θ ψ) := by
  rcases lt_or_ge i.val (leftQubitCount 4) with hi | hi
  · exact isBipartiteProductState_ryGateEquiv_left hi θ hψ
  · exact isBipartiteProductState_ryGateEquiv_right hi θ hψ

/-- On $4$ qubits, a controlled-NOT gate on the left pair `(0, 1)` preserves normalized bipartite
product states. -/
theorem isBipartiteProductState_cnotGateEquiv_zero_one
    {ψ : QuantumInformation.QubitSpace 4} (hψ : IsBipartiteProductState ψ) :
    IsBipartiteProductState (cnotGateEquiv (0 : Fin 4) 1 (by decide) ψ) :=
  isBipartiteProductState_cnotGateEquiv_left (by simp) (by simp) (by decide) hψ

/-- On $4$ qubits, a controlled-NOT gate on the right pair `(2, 3)` preserves normalized bipartite
product states. -/
theorem isBipartiteProductState_cnotGateEquiv_two_three
    {ψ : QuantumInformation.QubitSpace 4} (hψ : IsBipartiteProductState ψ) :
    IsBipartiteProductState (cnotGateEquiv (2 : Fin 4) 3 (by decide) ψ) :=
  isBipartiteProductState_cnotGateEquiv_right (by simp) (by simp) (by decide) hψ

private lemma isBipartiteProductState_angleEncodingEquiv_four (x : Fin 4 → ℝ)
    {ψ : QuantumInformation.QubitSpace 4} (hψ : IsBipartiteProductState ψ) :
    IsBipartiteProductState (angleEncodingEquiv x ψ) :=
  angleEncodingEquiv_preserves IsBipartiteProductState x
    (fun i _ hφ ↦ isBipartiteProductState_ryGateEquiv_four i (x i) hφ) hψ

private lemma isBipartiteProductState_ansatzLayerEquiv_pairwise_four
    (params : Fin 4 → Fin 3 → ℝ)
    {ψ : QuantumInformation.QubitSpace 4} (hψ : IsBipartiteProductState ψ) :
    IsBipartiteProductState (ansatzLayerEquiv .pairwise params ψ) :=
  ansatzLayerEquiv_pairwise_preserves IsBipartiteProductState params
    (fun i _ hφ ↦ isBipartiteProductState_rxGateEquiv_four i (params i 0) hφ)
    (fun i _ hφ ↦ isBipartiteProductState_ryGateEquiv_four i (params i 1) hφ)
    (fun k _ hφ ↦ by
      fin_cases k
      · exact isBipartiteProductState_cnotGateEquiv_left (by simp) (by simp) _ hφ
      · exact isBipartiteProductState_cnotGateEquiv_right (by simp) (by simp) _ hφ)
    hψ

/-- **Pairwise Topology Product-State Theorem**: for any circuit depth $d$, input vector
$x \in \mathbb{R}^4$, and parameters `params`, the four-qubit state prepared by the `pairwise`
topology is a normalized bipartite product state across `Fin 2 → Bool` × `Fin 2 → Bool`. -/
theorem isBipartiteProductState_trainedCircuitState_pairwise (d : ℕ)
    (x : Fin 4 → ℝ) (params : Fin d → Fin 4 → Fin 3 → ℝ) :
    IsBipartiteProductState (trainedCircuitState .pairwise d x params) := by
  rw [trainedCircuitState_def]
  have henc : IsBipartiteProductState (angleEncodingEquiv x (zeroKet 4)) :=
    isBipartiteProductState_angleEncodingEquiv_four x (isBipartiteProductState_zeroKet 4)
  induction d with
  | zero =>
    rw [variationalCircuitEquiv_zero]
    exact henc
  | succ k ih =>
    rw [variationalCircuitEquiv_succ, LinearIsometryEquiv.trans_apply]
    exact isBipartiteProductState_ansatzLayerEquiv_pairwise_four
      (params (Fin.last k)) (ih (params ∘ Fin.castSucc))

end PairwiseProductState

/-! ### Section 2: Vanishing Entanglement for Product States and Pairwise Circuits -/

section ProductStateMediators

private lemma bipartiteDensityMatrix_of_isBipartiteProductState {n : ℕ}
    {ψ : QuantumInformation.QubitSpace n} (hψ : IsBipartiteProductState ψ) :
    ∃ (v : (Fin (leftQubitCount n) → Bool) → ℂ)
      (w : (Fin (rightQubitCount n) → Bool) → ℂ),
      (∑ xL, ‖v xL‖ ^ 2 = 1) ∧
      (∑ xR, ‖w xR‖ ^ 2 = 1) ∧
      bipartiteDensityMatrix ψ =
        Matrix.pureVecDensity (fun p ↦ v p.1 * w p.2) := by
  rcases hψ with ⟨v, w, hv, hw, hfac⟩
  refine ⟨v, w, hv, hw, ?_⟩
  ext p q
  rw [bipartiteDensityMatrix_apply, Matrix.pureVecDensity_apply,
    hfac ((bipartiteBitEquiv n).symm p), hfac ((bipartiteBitEquiv n).symm q)]
  simp

private lemma isNormalizedState_of_isBipartiteProductState {n : ℕ}
    {ψ : QuantumInformation.QubitSpace n} (hψ : IsBipartiteProductState ψ) :
    QuantumInformation.IsNormalizedState ψ := by
  rcases hψ with ⟨v, w, hv, hw, hfac⟩
  rw [← isNormalizedState_bipartiteSpaceEquiv, QuantumInformation.isNormalizedState_iff]
  have hsq : ‖bipartiteSpaceEquiv n ψ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hprod : ∑ p : (Fin (leftQubitCount n) → Bool) × (Fin (rightQubitCount n) → Bool),
        ‖(bipartiteSpaceEquiv n ψ).ofLp p‖ ^ 2 =
        (∑ xL, ‖v xL‖ ^ 2) * ∑ xR, ‖w xR‖ ^ 2 := by
      simp only [bipartiteSpaceEquiv_apply, hfac ((bipartiteBitEquiv n).symm _),
        Equiv.apply_symm_apply, norm_mul, mul_pow, Fintype.sum_prod_type, Finset.sum_mul,
        Finset.mul_sum]
      exact Finset.sum_comm
    rw [hprod, hv, hw, one_mul]
  nlinarith [norm_nonneg (bipartiteSpaceEquiv n ψ)]

/-- Any normalized bipartite product state has zero entanglement entropy ($S_A = 0$). -/
theorem entanglementEntropy_of_isBipartiteProductState {n : ℕ}
    {ψ : QuantumInformation.QubitSpace n} (hψ : IsBipartiteProductState ψ) :
    entanglementEntropy ψ = 0 := by
  rcases bipartiteDensityMatrix_of_isBipartiteProductState hψ with ⟨v, w, hv, hw, hdens⟩
  rw [entanglementEntropy_def, hdens, Matrix.vonNeumannEntropyTwo_def,
    Matrix.vonNeumannEntropy_partialTraceRight_pureVecDensity_prod hv hw, zero_div]

/-- Any normalized bipartite product state has zero quantum mutual information ($I(A:B) = 0$). -/
theorem bipartiteMutualInfo_of_isBipartiteProductState {n : ℕ}
    {ψ : QuantumInformation.QubitSpace n} (hψ : IsBipartiteProductState ψ) :
    bipartiteMutualInfo ψ = 0 := by
  rw [bipartiteMutualInfo_eq_two_mul_entanglementEntropy
      (isNormalizedState_of_isBipartiteProductState hψ),
    entanglementEntropy_of_isBipartiteProductState hψ, mul_zero]

/-- Any normalized bipartite product state has unit subsystem purity ($\gamma_A = 1$). -/
theorem subsystemPurity_of_isBipartiteProductState {n : ℕ}
    {ψ : QuantumInformation.QubitSpace n} (hψ : IsBipartiteProductState ψ) :
    subsystemPurity ψ = 1 := by
  rcases bipartiteDensityMatrix_of_isBipartiteProductState hψ with ⟨v, w, hv, hw, hdens⟩
  rw [subsystemPurity_def, hdens, Matrix.purity_partialTraceRight_pureVecDensity_prod hv hw]

/-- Any normalized bipartite product state has zero subsystem linear entropy ($L_A = 0$). -/
theorem subsystemLinearEntropy_of_isBipartiteProductState {n : ℕ}
    {ψ : QuantumInformation.QubitSpace n} (hψ : IsBipartiteProductState ψ) :
    subsystemLinearEntropy ψ = 0 := by
  rcases bipartiteDensityMatrix_of_isBipartiteProductState hψ with ⟨v, w, hv, hw, hdens⟩
  rw [subsystemLinearEntropy_def, hdens,
    Matrix.linearEntropy_partialTraceRight_pureVecDensity_prod hv hw]

/-- Every four-qubit `pairwise` circuit produces zero entanglement entropy ($S_A = 0$) for any
depth $d$, input $x$, and parameters `params`. -/
theorem entanglementEntropy_pairwise_eq_zero (d : ℕ)
    (x : Fin 4 → ℝ) (params : Fin d → Fin 4 → Fin 3 → ℝ) :
    entanglementEntropy (trainedCircuitState .pairwise d x params) = 0 :=
  entanglementEntropy_of_isBipartiteProductState
    (isBipartiteProductState_trainedCircuitState_pairwise d x params)

/-- Every four-qubit `pairwise` circuit produces zero bipartite quantum mutual information
($I(A:B) = 0$) for any depth $d$, input $x$, and parameters `params`. -/
theorem bipartiteMutualInfo_pairwise_eq_zero (d : ℕ)
    (x : Fin 4 → ℝ) (params : Fin d → Fin 4 → Fin 3 → ℝ) :
    bipartiteMutualInfo (trainedCircuitState .pairwise d x params) = 0 :=
  bipartiteMutualInfo_of_isBipartiteProductState
    (isBipartiteProductState_trainedCircuitState_pairwise d x params)

/-- Every four-qubit `pairwise` circuit produces unit subsystem purity ($\gamma_A = 1$) for any
depth $d$, input $x$, and parameters `params`. -/
theorem subsystemPurity_pairwise_eq_one (d : ℕ)
    (x : Fin 4 → ℝ) (params : Fin d → Fin 4 → Fin 3 → ℝ) :
    subsystemPurity (trainedCircuitState .pairwise d x params) = 1 :=
  subsystemPurity_of_isBipartiteProductState
    (isBipartiteProductState_trainedCircuitState_pairwise d x params)

/-- Every four-qubit `pairwise` circuit produces zero subsystem linear entropy ($L_A = 0$) for any
depth $d$, input $x$, and parameters `params`. -/
theorem subsystemLinearEntropy_pairwise_eq_zero (d : ℕ)
    (x : Fin 4 → ℝ) (params : Fin d → Fin 4 → Fin 3 → ℝ) :
    subsystemLinearEntropy (trainedCircuitState .pairwise d x params) = 0 :=
  subsystemLinearEntropy_of_isBipartiteProductState
    (isBipartiteProductState_trainedCircuitState_pairwise d x params)

/-- Every four-qubit `pairwise` circuit has constant mediator vector `![0, 1, 0, 0]`. -/
theorem mediatorVector_pairwise (d : ℕ) (x : Fin 4 → ℝ)
    (params : Fin d → Fin 4 → Fin 3 → ℝ) :
    mediatorVector (trainedCircuitState .pairwise d x params) = ![0, 1, 0, 0] := by
  rw [mediatorVector_def, entanglementEntropy_pairwise_eq_zero,
    subsystemPurity_pairwise_eq_one, subsystemLinearEntropy_pairwise_eq_zero,
    bipartiteMutualInfo_pairwise_eq_zero]

end ProductStateMediators

/-! ### Section 3: Four-Qubit `deep` Entangling Circuit and Readout Contrast -/

section FourQubitDeepVsPairwise

/-- Four-qubit feature vector encoding binary label `b` via angle `π` (`true`) or `0` (`false`) on
qubit `0` and `0` on qubits `1, 2, 3`. -/
noncomputable def labelFeatureVec (b : Bool) : Fin 4 → ℝ :=
  fun i ↦ if i = 0 ∧ b then Real.pi else 0

/-- Definitional expansion of `labelFeatureVec`. -/
lemma labelFeatureVec_def (b : Bool) :
    labelFeatureVec b = fun i ↦ if i = 0 ∧ b then Real.pi else 0 := by rfl

/-- Coordinate evaluation of `labelFeatureVec`. -/
@[simp, grind =] lemma labelFeatureVec_apply (b : Bool) (i : Fin 4) :
    labelFeatureVec b i = if i = 0 ∧ b then Real.pi else 0 := by rfl

/-- Single-layer four-qubit rotation parameters applying $R_{Y,1}(\pi / 2)$ on qubit `1` and zero
rotations elsewhere (generating one ebit across `{0, 1} | {2, 3}` under `deep`). -/
noncomputable def deepEntanglingParams : Fin 1 → Fin 4 → Fin 3 → ℝ :=
  fun _ i k ↦ if i = 1 ∧ k = 1 then Real.pi / 2 else 0

/-- Definitional expansion of `deepEntanglingParams`. -/
lemma deepEntanglingParams_def :
    deepEntanglingParams = fun _ i k ↦ if i = 1 ∧ k = 1 then Real.pi / 2 else 0 := by rfl

/-- Coordinate evaluation of `deepEntanglingParams`. -/
@[simp, grind =] lemma deepEntanglingParams_apply (l : Fin 1) (i : Fin 4) (k : Fin 3) :
    deepEntanglingParams l i k = if i = 1 ∧ k = 1 then Real.pi / 2 else 0 := by rfl

/-- Single-layer four-qubit rotation parameters applying $R_{Y,0}(\pi / 2)$ on qubit `0` and zero
rotations elsewhere (preparing localized intra-pair correlations under `pairwise`). -/
noncomputable def pairwiseHalfParams : Fin 1 → Fin 4 → Fin 3 → ℝ :=
  fun _ i k ↦ if i = 0 ∧ k = 1 then Real.pi / 2 else 0

/-- Definitional expansion of `pairwiseHalfParams`. -/
lemma pairwiseHalfParams_def :
    pairwiseHalfParams = fun _ i k ↦ if i = 0 ∧ k = 1 then Real.pi / 2 else 0 := by rfl

/-- Coordinate evaluation of `pairwiseHalfParams`. -/
@[simp, grind =] lemma pairwiseHalfParams_apply (l : Fin 1) (i : Fin 4) (k : Fin 3) :
    pairwiseHalfParams l i k = if i = 0 ∧ k = 1 then Real.pi / 2 else 0 := by rfl

private lemma rxGateEquiv_zero {n : ℕ} (i : Fin n) :
    rxGateEquiv i 0 = LinearIsometryEquiv.refl ℂ (QuantumInformation.QubitSpace n) := by
  ext ψ x; simp

private lemma ryGateEquiv_zero {n : ℕ} (i : Fin n) :
    ryGateEquiv i 0 = LinearIsometryEquiv.refl ℂ (QuantumInformation.QubitSpace n) := by
  ext ψ x; simp

private lemma zeroBasisBits_four_iff (x : Fin 4 → Bool) :
    x = zeroBasisBits 4 ↔ x 0 = false ∧ x 1 = false ∧ x 2 = false ∧ x 3 = false := by
  constructor
  · intro h; subst h; simp
  · rintro ⟨h0, h1, h2, h3⟩
    ext i
    fin_cases i <;> simp_all

private lemma angleEncodingEquiv_labelFeatureVec_eq (b : Bool) :
    angleEncodingEquiv (labelFeatureVec b) =
      ryGateEquiv (0 : Fin 4) (if b then Real.pi else 0) := by
  have hfr : List.finRange 4 = [0, 1, 2, 3] := rfl
  rw [angleEncodingEquiv_def, angleEncodingGateList_def, hfr]
  ext ψ x
  simp [ryGateEquiv_zero]

private lemma angleEncoding_labelFeatureVec_apply (b : Bool) (x : Fin 4 → Bool) :
    (angleEncodingEquiv (labelFeatureVec b) (zeroKet 4)).ofLp x =
      if x 0 = b ∧ x 1 = false ∧ x 2 = false ∧ x 3 = false then 1 else 0 := by
  rw [angleEncodingEquiv_labelFeatureVec_eq]
  cases b
  · simp [ryGateEquiv_zero, zeroKet_apply, zeroBasisBits_four_iff]
  · simp only [↓reduceIte]
    cases hx0 : x 0
    · rw [ryGateEquiv_apply_false Real.pi (zeroKet 4) hx0]
      have hne : QuantumInformation.bitFlip (0 : Fin 4) x ≠ zeroBasisBits 4 := by
        intro h
        rw [zeroBasisBits_four_iff] at h
        simp [hx0] at h
      simp [Real.cos_pi_div_two, zeroKet_apply, hne]
    · rw [ryGateEquiv_apply_true Real.pi (zeroKet 4) hx0]
      have hbf : QuantumInformation.bitFlip (0 : Fin 4) x = zeroBasisBits 4 ↔
          x 1 = false ∧ x 2 = false ∧ x 3 = false := by
        rw [zeroBasisBits_four_iff]
        simp [hx0, QuantumInformation.bitFlip_ne x (by decide : (1 : Fin 4) ≠ 0),
          QuantumInformation.bitFlip_ne x (by decide : (2 : Fin 4) ≠ 0),
          QuantumInformation.bitFlip_ne x (by decide : (3 : Fin 4) ≠ 0)]
      simp [Real.sin_pi_div_two, Real.cos_pi_div_two, zeroKet_apply, hbf]

private lemma twoAxisRotation_deepEntangling_eq :
    composeEquivList (twoAxisRotationGates (deepEntanglingParams 0)) =
      ryGateEquiv (1 : Fin 4) (Real.pi / 2) := by
  have hfr : List.finRange 4 = [0, 1, 2, 3] := rfl
  rw [twoAxisRotationGates_def, hfr]
  ext ψ x
  simp [rxGateEquiv_zero, ryGateEquiv_zero]

private lemma twoAxisRotation_pairwiseHalf_eq :
    composeEquivList (twoAxisRotationGates (pairwiseHalfParams 0)) =
      ryGateEquiv (0 : Fin 4) (Real.pi / 2) := by
  have hfr : List.finRange 4 = [0, 1, 2, 3] := rfl
  rw [twoAxisRotationGates_def, hfr]
  ext ψ x
  simp [rxGateEquiv_zero, ryGateEquiv_zero]

private lemma cos_pi_div_two_half : Real.cos (Real.pi / 2 / 2) = Real.sqrt 2 / 2 := by
  rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four]

private lemma sin_pi_div_two_half : Real.sin (Real.pi / 2 / 2) = Real.sqrt 2 / 2 := by
  rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four]

private lemma compose_pairwiseCnotGates_four_apply (ψ : QuantumInformation.QubitSpace 4)
    (x : Fin 4 → Bool) :
    (composeEquivList (pairwiseCnotGates 4) ψ).ofLp x =
      ψ.ofLp (cnotBit (0 : Fin 4) 1 (cnotBit 2 3 x)) := by
  have hpair : List.finRange (4 / 2) = [0, 1] := rfl
  rw [pairwiseCnotGates_def, hpair]
  dsimp only [List.map]
  simp only [composeEquivList_cons, composeEquivList_nil, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.coe_refl, id_eq, cnotGateEquiv_apply]
  rfl

private lemma compose_deepCnotGates_four_apply (ψ : QuantumInformation.QubitSpace 4)
    (x : Fin 4 → Bool) :
    (composeEquivList (deepCnotGates 4) ψ).ofLp x =
      ψ.ofLp (cnotBit (0 : Fin 4) 1 (cnotBit 2 3 (cnotBit 1 2 (cnotBit 3 0 x)))) := by
  have hpair : List.finRange (4 / 2) = [0, 1] := rfl
  rw [deepCnotGates_def, dite_eq_left_of_eq_true (eq_true (by decide : 1 < 4)),
    composeEquivList_append, LinearIsometryEquiv.trans_apply, hpair]
  dsimp only [List.map]
  simp only [composeEquivList_cons, composeEquivList_nil, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.coe_refl, id_eq, cnotGateEquiv_apply,
    compose_pairwiseCnotGates_four_apply]
  rfl

/-- Closed-form computational-basis amplitudes of the single-layer four-qubit `deep` circuit
`trainedCircuitState .deep 1 (labelFeatureVec b) deepEntanglingParams`: equal to
$\frac{\sqrt{2}}{2}(|b, 0, 0, 0\rangle + |b, 1, 1, 0\rangle)$, entangling qubits $1 \in A$ and
$2 \in B$ across the bipartition $\{0, 1\} \mid \{2, 3\}$. -/
theorem trainedCircuitState_deep_entangling_apply (b : Bool) (x : Fin 4 → Bool) :
    (trainedCircuitState .deep 1 (labelFeatureVec b) deepEntanglingParams).ofLp x =
      if x 0 = b ∧ x 2 = x 1 ∧ x 3 = false then ((Real.sqrt 2 / 2 : ℝ) : ℂ) else 0 := by
  set ψ_enc := angleEncodingEquiv (labelFeatureVec b) (zeroKet 4)
  set ψ_rot := ryGateEquiv (1 : Fin 4) (Real.pi / 2) ψ_enc
  have hrot : ∀ y : Fin 4 → Bool, ψ_rot.ofLp y =
      if y 0 = b ∧ y 2 = false ∧ y 3 = false then ((Real.sqrt 2 / 2 : ℝ) : ℂ) else 0 := by
    intro y
    cases hy1 : y 1
    · rw [ryGateEquiv_apply_false (Real.pi / 2) ψ_enc hy1, cos_pi_div_two_half, sin_pi_div_two_half,
        angleEncoding_labelFeatureVec_apply, angleEncoding_labelFeatureVec_apply]
      simp [hy1]
    · rw [ryGateEquiv_apply_true (Real.pi / 2) ψ_enc hy1, cos_pi_div_two_half, sin_pi_div_two_half,
        angleEncoding_labelFeatureVec_apply, angleEncoding_labelFeatureVec_apply]
      simp [hy1, QuantumInformation.bitFlip_ne y (by decide : (0 : Fin 4) ≠ 1),
        QuantumInformation.bitFlip_ne y (by decide : (2 : Fin 4) ≠ 1),
        QuantumInformation.bitFlip_ne y (by decide : (3 : Fin 4) ≠ 1)]
  rw [trainedCircuitState_def, variationalCircuitEquiv_succ, variationalCircuitEquiv_zero,
    LinearIsometryEquiv.refl_trans, ansatzLayerEquiv_def, ansatzLayerGateList_deep,
    composeEquivList_append, LinearIsometryEquiv.trans_apply,
    show deepEntanglingParams (Fin.last 0) = deepEntanglingParams 0 from rfl,
    twoAxisRotation_deepEntangling_eq, compose_deepCnotGates_four_apply, hrot]
  have hbit : ∀ u : Fin 4 → Bool,
      ((cnotBit (0 : Fin 4) 1 (cnotBit 2 3 (cnotBit 1 2 (cnotBit 3 0 u)))) 0 = b ∧
        (cnotBit (0 : Fin 4) 1 (cnotBit 2 3 (cnotBit 1 2 (cnotBit 3 0 u)))) 2 = false ∧
        (cnotBit (0 : Fin 4) 1 (cnotBit 2 3 (cnotBit 1 2 (cnotBit 3 0 u)))) 3 = false) ↔
      (u 0 = b ∧ u 2 = u 1 ∧ u 3 = false) := by
    intro u
    cases b <;> cases h0 : u 0 <;> cases h1 : u 1 <;> cases h2 : u 2 <;> cases h3 : u 3 <;>
      simp [cnotBit_apply, QuantumInformation.bitFlip_eval, h0, h1, h2, h3]
  exact if_congr (hbit x) rfl rfl

private def leftFourBoolEquiv : (Fin (leftQubitCount 4) → Bool) ≃ Bool × Bool where
  toFun f := (f ⟨0, by simp⟩, f ⟨1, by simp⟩)
  invFun p i := if i.val = 0 then p.1 else p.2
  left_inv f := funext fun i ↦ by
    have hlt : i.val < 2 := by simpa using i.isLt
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
    · have hi : i = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.mp h)
      subst hi; rfl
    · have hi : i = ⟨1, by simp⟩ := Fin.ext h
      subst hi; rfl
  right_inv p := by cases p; rfl

private def rightFourBoolEquiv : (Fin (rightQubitCount 4) → Bool) ≃ Bool × Bool where
  toFun f := (f ⟨0, by simp⟩, f ⟨1, by simp⟩)
  invFun p i := if i.val = 0 then p.1 else p.2
  left_inv f := funext fun i ↦ by
    have hlt : i.val < 2 := by simpa using i.isLt
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
    · have hi : i = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.mp h)
      subst hi; rfl
    · have hi : i = ⟨1, by simp⟩ := Fin.ext h
      subst hi; rfl
  right_inv p := by cases p; rfl

private lemma leftFourBoolEquiv_apply (f : Fin (leftQubitCount 4) → Bool) :
    leftFourBoolEquiv f = (f ⟨0, by simp⟩, f ⟨1, by simp⟩) := rfl

private lemma leftFourBoolEquiv_symm_zero (p : Bool × Bool) :
    leftFourBoolEquiv.symm p ⟨0, by simp⟩ = p.1 := rfl

private lemma rightFourBoolEquiv_symm_zero (p : Bool × Bool) :
    rightFourBoolEquiv.symm p ⟨0, by simp⟩ = p.1 := rfl

private lemma rightFourBoolEquiv_symm_one (p : Bool × Bool) :
    rightFourBoolEquiv.symm p ⟨1, by simp⟩ = p.2 := rfl

private lemma vonNeumannEntropy_diagonal_real_aux {α : Type*} [Fintype α] [DecidableEq α]
    (d : α → ℝ) :
    (Matrix.diagonal fun i : α ↦ (d i : ℂ)).vonNeumannEntropy =
      ∑ i : α, Real.negMulLog (d i) := by
  set D : Matrix α α ℂ := Matrix.diagonal fun i : α ↦ (d i : ℂ)
  have hD : D.IsHermitian := by
    ext i j; by_cases h : i = j
    · subst h; simp [D]
    · simp [D, h, Ne.symm h]
  have hdiag : ∀ i : α, (cfc Real.negMulLog D) i i = (Real.negMulLog (d i) : ℂ) := by
    intro i
    let e : EuclideanSpace ℂ α := EuclideanSpace.single i 1
    have he : Matrix.toEuclideanLin D e = (d i : ℂ) • e := by
      ext j; simp [D, e, Matrix.mulVec_single, Pi.single_apply, eq_comm]
    have hcfc := hD.toEuclideanLin_cfc_apply_of_apply_eq_smul Real.negMulLog he
    simpa [e, Matrix.mulVec_single] using congrArg (fun v : EuclideanSpace ℂ α ↦ v.ofLp i) hcfc
  rw [Matrix.vonNeumannEntropy_def, Matrix.trace]
  simp only [Matrix.diag_apply, hdiag, ← Complex.ofReal_sum, RCLike.re_to_complex,
    Complex.ofReal_re]

private lemma partialTraceRight_deep_entangling (b : Bool) :
    (bipartiteDensityMatrix
        (trainedCircuitState .deep 1 (labelFeatureVec b) deepEntanglingParams)).partialTraceRight =
      Matrix.diagonal (fun xL : Fin (leftQubitCount 4) → Bool ↦
        if xL ⟨0, by simp⟩ = b then ((1 / 2 : ℝ) : ℂ) else 0) := by
  have hsq2 : ((Real.sqrt 2 : ℂ) / 2) * ((Real.sqrt 2 : ℂ) / 2) = (2⁻¹ : ℂ) := by
    rw [div_mul_div_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  ext xL yL
  rw [Matrix.partialTraceRight_apply, Matrix.diagonal_apply, ← rightFourBoolEquiv.symm.sum_comp]
  have hsym0 : ∀ (u : Fin (leftQubitCount 4) → Bool) (p : Bool × Bool),
      (bipartiteBitEquiv 4).symm (u, rightFourBoolEquiv.symm p) 0 = u ⟨0, by simp⟩ := fun u p ↦
    bipartiteBitEquiv_symm_apply_left 4 u (rightFourBoolEquiv.symm p) (by simp)
  have hsym1 : ∀ (u : Fin (leftQubitCount 4) → Bool) (p : Bool × Bool),
      (bipartiteBitEquiv 4).symm (u, rightFourBoolEquiv.symm p) 1 = u ⟨1, by simp⟩ := fun u p ↦
    bipartiteBitEquiv_symm_apply_left 4 u (rightFourBoolEquiv.symm p) (by simp)
  have hsym2 : ∀ (u : Fin (leftQubitCount 4) → Bool) (p : Bool × Bool),
      (bipartiteBitEquiv 4).symm (u, rightFourBoolEquiv.symm p) 2 = p.1 := fun u p ↦ by
    rw [bipartiteBitEquiv_symm_apply_right 4 u (rightFourBoolEquiv.symm p) (i := 2) (by simp),
      ← rightFourBoolEquiv_symm_zero p]
    exact congrArg (rightFourBoolEquiv.symm p) (Fin.ext (by simp))
  have hsym3 : ∀ (u : Fin (leftQubitCount 4) → Bool) (p : Bool × Bool),
      (bipartiteBitEquiv 4).symm (u, rightFourBoolEquiv.symm p) 3 = p.2 := fun u p ↦ by
    rw [bipartiteBitEquiv_symm_apply_right 4 u (rightFourBoolEquiv.symm p) (i := 3) (by simp),
      ← rightFourBoolEquiv_symm_one p]
    exact congrArg (rightFourBoolEquiv.symm p) (Fin.ext (by simp))
  have hxy : xL = yL ↔ xL ⟨0, by simp⟩ = yL ⟨0, by simp⟩ ∧
      xL ⟨1, by simp⟩ = yL ⟨1, by simp⟩ := by
    rw [← leftFourBoolEquiv.injective.eq_iff, leftFourBoolEquiv_apply, leftFourBoolEquiv_apply,
      Prod.mk.injEq]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, bipartiteDensityMatrix_apply,
    trainedCircuitState_deep_entangling_apply, hsym0, hsym1, hsym2, hsym3, hxy]
  cases b <;> cases hx0 : xL ⟨0, by simp⟩ <;> cases hx1 : xL ⟨1, by simp⟩ <;>
    cases hy0 : yL ⟨0, by simp⟩ <;> cases hy1 : yL ⟨1, by simp⟩ <;>
    simp [Complex.conj_ofReal, hsq2]

/-- Unlike `pairwise`, a single brick-layer `deep` ansatz layer on four qubits produces $S_A = 1$
bit of cross-bipartition entanglement across `{0, 1} | {2, 3}`. -/
theorem entanglementEntropy_deep_entangling (b : Bool) :
    entanglementEntropy (trainedCircuitState .deep 1 (labelFeatureVec b) deepEntanglingParams) =
      1 := by
  have hdiag :
      (bipartiteDensityMatrix
        (trainedCircuitState .deep 1 (labelFeatureVec b) deepEntanglingParams)).partialTraceRight =
      Matrix.diagonal (fun xL : Fin (leftQubitCount 4) → Bool ↦
        (((if xL ⟨0, by simp⟩ = b then (1 / 2 : ℝ) else 0) : ℝ) : ℂ)) := by
    rw [partialTraceRight_deep_entangling]
    congr 1; ext xL; cases xL ⟨0, by simp⟩ <;> cases b <;> simp
  rw [entanglementEntropy_def, hdiag, Matrix.vonNeumannEntropyTwo_def,
    vonNeumannEntropy_diagonal_real_aux, ← leftFourBoolEquiv.symm.sum_comp]
  have hlog : Real.negMulLog (1 / 2 : ℝ) = Real.log 2 / 2 := by
    change -(1 / 2 : ℝ) * Real.log (1 / 2) = Real.log 2 / 2
    rw [one_div, Real.log_inv]
    ring
  cases b <;>
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, leftFourBoolEquiv_symm_zero, ↓reduceIte,
      Bool.false_eq_true, Bool.true_eq_false, Real.negMulLog_zero, hlog] <;>
    field_simp [(Real.log_pos one_lt_two).ne'] <;> ring

/-- Four-qubit single-layer `deep` circuit achieves $I(A{:}B) = 2$ bits of quantum mutual
information across `{0, 1} | {2, 3}`. -/
theorem bipartiteMutualInfo_deep_entangling (b : Bool) :
    bipartiteMutualInfo (trainedCircuitState .deep 1 (labelFeatureVec b) deepEntanglingParams) =
      2 := by
  rw [bipartiteMutualInfo_eq_two_mul_entanglementEntropy
      (isNormalizedState_trainedCircuitState .deep 1 (labelFeatureVec b) deepEntanglingParams),
    entanglementEntropy_deep_entangling, mul_one]

/-- Four-qubit single-layer `deep` circuit has subsystem purity $\gamma_A = 1 / 2$. -/
theorem subsystemPurity_deep_entangling (b : Bool) :
    subsystemPurity (trainedCircuitState .deep 1 (labelFeatureVec b) deepEntanglingParams) =
      1 / 2 := by
  rw [subsystemPurity_def, partialTraceRight_deep_entangling, Matrix.purity_def,
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, ← leftFourBoolEquiv.symm.sum_comp]
  cases b <;>
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, leftFourBoolEquiv_symm_zero] <;>
    norm_num

/-- Four-qubit single-layer `deep` circuit has subsystem linear entropy $L_A = 1 / 2$. -/
theorem subsystemLinearEntropy_deep_entangling (b : Bool) :
    subsystemLinearEntropy (trainedCircuitState .deep 1 (labelFeatureVec b) deepEntanglingParams) =
      1 / 2 := by
  rw [subsystemLinearEntropy_eq_one_sub_subsystemPurity, subsystemPurity_deep_entangling]
  norm_num

/-- Four-qubit single-layer `deep` circuit has mediator vector `![1, 1 / 2, 1 / 2, 2]` (strictly
contrasting `mediatorVector_pairwise = ![0, 1, 0, 0]`). -/
theorem mediatorVector_deep_entangling (b : Bool) :
    mediatorVector (trainedCircuitState .deep 1 (labelFeatureVec b) deepEntanglingParams) =
      ![1, 1 / 2, 1 / 2, 2] := by
  rw [mediatorVector_def, entanglementEntropy_deep_entangling, subsystemPurity_deep_entangling,
    subsystemLinearEntropy_deep_entangling, bipartiteMutualInfo_deep_entangling]

/-- Pauli-$Z_0$ readout probability `predictedProb` on the four-qubit `deep` circuit equals `1`
when `b = true` and `0` when `b = false`. -/
theorem predictedProb_deep_entangling (b : Bool) :
    predictedProb (by decide : 0 < 4)
      (trainedCircuitState .deep 1 (labelFeatureVec b) deepEntanglingParams) =
      if b then 1 else 0 := by
  set ψ := trainedCircuitState .deep 1 (labelFeatureVec b) deepEntanglingParams
  rw [predictedProb_def, show (⟨0, (by decide : 0 < 4)⟩ : Fin 4) = 0 from rfl,
    QuantumInformation.pauliZOp_eq_diagBasisOp,
    QuantumInformation.expectationValue_diagBasisOp_eq_sum]
  have hsum : ∑ x : Fin 4 → Bool, QuantumInformation.bitSpin (x 0) *
      QuantumInformation.bornProb ψ x = QuantumInformation.bitSpin b := by
    have hcongr : ∀ x : Fin 4 → Bool,
        QuantumInformation.bitSpin (x 0) * QuantumInformation.bornProb ψ x =
          QuantumInformation.bitSpin b * QuantumInformation.bornProb ψ x := by
      intro x
      by_cases hx : x 0 = b
      · rw [hx]
      · have h0 : ψ.ofLp x = 0 := by
          rw [trainedCircuitState_deep_entangling_apply]
          simp [hx]
        simp [QuantumInformation.bornProb_apply, h0]
    simp_rw [hcongr, ← Finset.mul_sum]
    rw [(isNormalizedState_trainedCircuitState .deep 1 (labelFeatureVec b)
        deepEntanglingParams).sum_bornProb_eq_one, mul_one]
  rw [hsum]
  cases b <;> simp

/-- Directional outcome `directionalOutcome b` of the four-qubit `deep` circuit equals `1` for both
binary labels `b : Bool`. -/
theorem directionalOutcome_deep_entangling (b : Bool) :
    directionalOutcome b
      (predictedProb (by decide : 0 < 4)
        (trainedCircuitState .deep 1 (labelFeatureVec b) deepEntanglingParams)) = 1 := by
  rw [predictedProb_deep_entangling]
  cases b <;> simp

private def finFourBoolEquiv : (Fin 4 → Bool) ≃ (Bool × Bool) × (Bool × Bool) where
  toFun f := ((f 0, f 1), (f 2, f 3))
  invFun p i :=
    if i = 0 then p.1.1 else if i = 1 then p.1.2 else if i = 2 then p.2.1 else p.2.2
  left_inv f := funext fun i ↦ by fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl

private lemma bornProb_pairwise_half (b : Bool) (x : Fin 4 → Bool) :
    QuantumInformation.bornProb
        (trainedCircuitState .pairwise 1 (labelFeatureVec b) pairwiseHalfParams) x =
      if x 1 = x 0 ∧ x 2 = false ∧ x 3 = false then 1 / 2 else 0 := by
  set ψ_enc := angleEncodingEquiv (labelFeatureVec b) (zeroKet 4)
  set ψ_rot := ryGateEquiv (0 : Fin 4) (Real.pi / 2) ψ_enc
  have hrot : ∀ y : Fin 4 → Bool, ψ_rot.ofLp y =
      if y 1 = false ∧ y 2 = false ∧ y 3 = false then
        (if b ∧ !y 0 then -((Real.sqrt 2 / 2 : ℝ) : ℂ) else ((Real.sqrt 2 / 2 : ℝ) : ℂ))
      else 0 := by
    intro y
    cases b <;> cases hy0 : y 0
    · rw [ryGateEquiv_apply_false (Real.pi / 2) ψ_enc hy0, cos_pi_div_two_half, sin_pi_div_two_half,
        angleEncoding_labelFeatureVec_apply, angleEncoding_labelFeatureVec_apply]
      simp [hy0]
    · rw [ryGateEquiv_apply_true (Real.pi / 2) ψ_enc hy0, cos_pi_div_two_half, sin_pi_div_two_half,
        angleEncoding_labelFeatureVec_apply, angleEncoding_labelFeatureVec_apply]
      simp [hy0, QuantumInformation.bitFlip_ne y (by decide : (1 : Fin 4) ≠ 0),
        QuantumInformation.bitFlip_ne y (by decide : (2 : Fin 4) ≠ 0),
        QuantumInformation.bitFlip_ne y (by decide : (3 : Fin 4) ≠ 0)]
    · rw [ryGateEquiv_apply_false (Real.pi / 2) ψ_enc hy0, cos_pi_div_two_half, sin_pi_div_two_half,
        angleEncoding_labelFeatureVec_apply, angleEncoding_labelFeatureVec_apply]
      simp only [hy0, QuantumInformation.bitFlip_ne y (by decide : (1 : Fin 4) ≠ 0),
        QuantumInformation.bitFlip_ne y (by decide : (2 : Fin 4) ≠ 0),
        QuantumInformation.bitFlip_ne y (by decide : (3 : Fin 4) ≠ 0),
        QuantumInformation.bitFlip_same, Bool.not_false, Bool.false_eq_true, false_and, ↓reduceIte,
        true_and, Complex.ofReal_div]
      split_ifs <;> ring
    · rw [ryGateEquiv_apply_true (Real.pi / 2) ψ_enc hy0, cos_pi_div_two_half, sin_pi_div_two_half,
        angleEncoding_labelFeatureVec_apply, angleEncoding_labelFeatureVec_apply]
      simp [hy0]
  have hamp : (trainedCircuitState .pairwise 1 (labelFeatureVec b) pairwiseHalfParams).ofLp x =
      ψ_rot.ofLp (cnotBit (0 : Fin 4) 1 (cnotBit 2 3 x)) := by
    rw [trainedCircuitState_def, variationalCircuitEquiv_succ, variationalCircuitEquiv_zero,
      LinearIsometryEquiv.refl_trans, ansatzLayerEquiv_def, ansatzLayerGateList_pairwise,
      composeEquivList_append, LinearIsometryEquiv.trans_apply,
      show pairwiseHalfParams (Fin.last 0) = pairwiseHalfParams 0 from rfl,
      twoAxisRotation_pairwiseHalf_eq, compose_pairwiseCnotGates_four_apply]
  have hnorm_pos : ‖((Real.sqrt 2 / 2 : ℝ) : ℂ)‖ ^ 2 = 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  have hnorm_neg : ‖-((Real.sqrt 2 / 2 : ℝ) : ℂ)‖ ^ 2 = 1 / 2 := by
    rw [norm_neg, hnorm_pos]
  have hbit : ((cnotBit (0 : Fin 4) 1 (cnotBit 2 3 x)) 1 = false ∧
      (cnotBit (0 : Fin 4) 1 (cnotBit 2 3 x)) 2 = false ∧
      (cnotBit (0 : Fin 4) 1 (cnotBit 2 3 x)) 3 = false) ↔
      (x 1 = x 0 ∧ x 2 = false ∧ x 3 = false) := by
    cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> cases h3 : x 3 <;>
      simp [cnotBit_apply, QuantumInformation.bitFlip_eval, h0, h1, h2, h3]
  rw [QuantumInformation.bornProb_apply, hamp, hrot]
  set z := cnotBit (0 : Fin 4) 1 (cnotBit 2 3 x)
  rw [if_congr hbit rfl rfl]
  split_ifs with hc hb0
  · exact hnorm_neg
  · exact hnorm_pos
  · simp

/-- Pauli-$Z_0$ readout probability `predictedProb` on the four-qubit `pairwise` circuit with
`pairwiseHalfParams` equals $1 / 2$ for both binary labels `b : Bool`. -/
theorem predictedProb_pairwise_half (b : Bool) :
    predictedProb (by decide : 0 < 4)
      (trainedCircuitState .pairwise 1 (labelFeatureVec b) pairwiseHalfParams) = 1 / 2 := by
  rw [predictedProb_def, show (⟨0, (by decide : 0 < 4)⟩ : Fin 4) = 0 from rfl,
    QuantumInformation.pauliZOp_eq_diagBasisOp,
    QuantumInformation.expectationValue_diagBasisOp_eq_sum]
  simp_rw [bornProb_pairwise_half b]
  have hsum : ∑ x : Fin 4 → Bool, QuantumInformation.bitSpin (x 0) *
      (if x 1 = x 0 ∧ x 2 = false ∧ x 3 = false then (1 / 2 : ℝ) else 0) = 0 := by
    rw [← finFourBoolEquiv.symm.sum_comp]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, finFourBoolEquiv]
    norm_num [QuantumInformation.bitSpin_false, QuantumInformation.bitSpin_true]
  rw [hsum]; norm_num

/-- Directional outcome `directionalOutcome b` of the four-qubit `pairwise` circuit with
`pairwiseHalfParams` equals $1 / 2$ for both binary labels `b : Bool`. -/
theorem directionalOutcome_pairwise_half (b : Bool) :
    directionalOutcome b
      (predictedProb (by decide : 0 < 4)
        (trainedCircuitState .pairwise 1 (labelFeatureVec b) pairwiseHalfParams)) = 1 / 2 := by
  rw [predictedProb_pairwise_half]
  cases b <;> simp; norm_num

/-- On the balanced two-sample labeled dataset `![false, true]`, the four-qubit `pairwise` circuit
with `pairwiseHalfParams` incurs strictly larger `binaryCrossEntropy` ($\log 2 > 0$) than the
four-qubit `deep` circuit with `deepEntanglingParams` ($0$). -/
theorem binaryCrossEntropy_pairwise_half_gt_deep :
    let y : Fin 2 → Bool := ![false, true]
    binaryCrossEntropy y (fun s ↦
      predictedProb (by decide : 0 < 4)
        (trainedCircuitState .deep 1 (labelFeatureVec (y s)) deepEntanglingParams)) <
    binaryCrossEntropy y (fun s ↦
      predictedProb (by decide : 0 < 4)
        (trainedCircuitState .pairwise 1 (labelFeatureVec (y s)) pairwiseHalfParams)) := by
  intro y
  have hdeep : binaryCrossEntropy y (fun s ↦
      predictedProb (by decide : 0 < 4)
        (trainedCircuitState .deep 1 (labelFeatureVec (y s)) deepEntanglingParams)) = 0 := by
    simp only [binaryCrossEntropy_def, Fin.sum_univ_two, y, Matrix.cons_val_zero,
      Matrix.cons_val_one, predictedProb_deep_entangling]
    norm_num
  have hpair : binaryCrossEntropy y (fun s ↦
      predictedProb (by decide : 0 < 4)
        (trainedCircuitState .pairwise 1 (labelFeatureVec (y s)) pairwiseHalfParams)) =
      Real.log 2 := by
    simp only [binaryCrossEntropy_def, Fin.sum_univ_two, y, Matrix.cons_val_zero,
      Matrix.cons_val_one, predictedProb_pairwise_half, ↓reduceIte, Bool.false_eq_true]
    rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]
    ring
  rw [hdeep, hpair]
  exact Real.log_pos one_lt_two

private lemma zero_eq_labelFeatureVec_false :
    (0 : Fin 4 → ℝ) = labelFeatureVec false := by
  ext i
  simp [labelFeatureVec]

private lemma rzGateEquiv_zero {n : ℕ} (i : Fin n) :
    rzGateEquiv i 0 = LinearIsometryEquiv.refl ℂ (QuantumInformation.QubitSpace n) := by
  ext ψ x; simp

private lemma threeAxisRotation_deepEntangling_eq :
    composeEquivList (threeAxisRotationGates (deepEntanglingParams 0)) =
      ryGateEquiv (1 : Fin 4) (Real.pi / 2) := by
  have hfr : List.finRange 4 = [0, 1, 2, 3] := rfl
  rw [threeAxisRotationGates_def, hfr]
  ext ψ x
  simp [rxGateEquiv_zero, ryGateEquiv_zero, rzGateEquiv_zero]

private lemma ryGateEquiv_one_angleEncoding_zero_apply (y : Fin 4 → Bool) :
    (ryGateEquiv (1 : Fin 4) (Real.pi / 2)
      (angleEncodingEquiv (labelFeatureVec false) (zeroKet 4))).ofLp y =
      if y 0 = false ∧ y 2 = false ∧ y 3 = false then
        ((Real.sqrt 2 / 2 : ℝ) : ℂ)
      else 0 := by
  set ψ_enc := angleEncodingEquiv (labelFeatureVec false) (zeroKet 4)
  cases hy1 : y 1
  · rw [ryGateEquiv_apply_false (Real.pi / 2) ψ_enc hy1, cos_pi_div_two_half, sin_pi_div_two_half,
      angleEncoding_labelFeatureVec_apply, angleEncoding_labelFeatureVec_apply]
    simp [hy1]
  · rw [ryGateEquiv_apply_true (Real.pi / 2) ψ_enc hy1, cos_pi_div_two_half, sin_pi_div_two_half,
      angleEncoding_labelFeatureVec_apply, angleEncoding_labelFeatureVec_apply]
    simp [hy1, QuantumInformation.bitFlip_ne y (by decide : (0 : Fin 4) ≠ 1),
      QuantumInformation.bitFlip_ne y (by decide : (2 : Fin 4) ≠ 1),
      QuantumInformation.bitFlip_ne y (by decide : (3 : Fin 4) ≠ 1)]

private lemma compose_linearCnotGates_four_apply (ψ : QuantumInformation.QubitSpace 4)
    (x : Fin 4 → Bool) :
    (composeEquivList (linearCnotGates 4) ψ).ofLp x =
      ψ.ofLp (cnotBit (0 : Fin 4) 1 (cnotBit 1 2 (cnotBit 2 3 x))) := by
  have hlin : List.finRange (4 - 1) = [0, 1, 2] := rfl
  rw [linearCnotGates_def, hlin]
  dsimp only [List.map]
  simp only [composeEquivList_cons, composeEquivList_nil, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.coe_refl, id_eq, cnotGateEquiv_apply]
  rfl

private lemma compose_ringCnotGates_four_apply (ψ : QuantumInformation.QubitSpace 4)
    (x : Fin 4 → Bool) :
    (composeEquivList (ringCnotGates 4) ψ).ofLp x =
      ψ.ofLp (cnotBit (0 : Fin 4) 1 (cnotBit 1 2 (cnotBit 2 3 (cnotBit 3 0 x)))) := by
  rw [ringCnotGates_def, dite_eq_left_of_eq_true (eq_true (by decide : 1 < 4)),
    composeEquivList_append, LinearIsometryEquiv.trans_apply]
  simp only [composeEquivList_cons, composeEquivList_nil, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.coe_refl, id_eq, cnotGateEquiv_apply,
    compose_linearCnotGates_four_apply]
  rfl

private lemma compose_fullCnotGates_four_apply (ψ : QuantumInformation.QubitSpace 4)
    (x : Fin 4 → Bool) :
    (composeEquivList (fullCnotGates 4) ψ).ofLp x =
      ψ.ofLp (cnotBit (0 : Fin 4) 1 (cnotBit 0 2 (cnotBit 0 3
        (cnotBit 1 2 (cnotBit 1 3 (cnotBit 2 3 x)))))) := by
  have hfr : List.finRange 4 = [0, 1, 2, 3] := rfl
  have hrow0 : (([0, 1, 2, 3] : List (Fin 4)).filterMap fun j ↦
      if h : (0 : Fin 4) < j then some (cnotGateEquiv 0 j (Fin.ne_of_lt h)) else none) =
      [cnotGateEquiv (0 : Fin 4) 1 (by decide), cnotGateEquiv 0 2 (by decide),
        cnotGateEquiv 0 3 (by decide)] := by
    simp only [List.filterMap_cons, List.filterMap_nil,
      dite_eq_right (by decide : ¬ ((0 : Fin 4) < 0)),
      dite_eq_left (by decide : (0 : Fin 4) < 1),
      dite_eq_left (by decide : (0 : Fin 4) < 2),
      dite_eq_left (by decide : (0 : Fin 4) < 3)]
  have hrow1 : (([0, 1, 2, 3] : List (Fin 4)).filterMap fun j ↦
      if h : (1 : Fin 4) < j then some (cnotGateEquiv 1 j (Fin.ne_of_lt h)) else none) =
      [cnotGateEquiv (1 : Fin 4) 2 (by decide), cnotGateEquiv 1 3 (by decide)] := by
    simp only [List.filterMap_cons, List.filterMap_nil,
      dite_eq_right (by decide : ¬ ((1 : Fin 4) < 0)),
      dite_eq_right (by decide : ¬ ((1 : Fin 4) < 1)),
      dite_eq_left (by decide : (1 : Fin 4) < 2),
      dite_eq_left (by decide : (1 : Fin 4) < 3)]
  have hrow2 : (([0, 1, 2, 3] : List (Fin 4)).filterMap fun j ↦
      if h : (2 : Fin 4) < j then some (cnotGateEquiv 2 j (Fin.ne_of_lt h)) else none) =
      [cnotGateEquiv (2 : Fin 4) 3 (by decide)] := by
    simp only [List.filterMap_cons, List.filterMap_nil,
      dite_eq_right (by decide : ¬ ((2 : Fin 4) < 0)),
      dite_eq_right (by decide : ¬ ((2 : Fin 4) < 1)),
      dite_eq_right (by decide : ¬ ((2 : Fin 4) < 2)),
      dite_eq_left (by decide : (2 : Fin 4) < 3)]
  have hrow3 : (([0, 1, 2, 3] : List (Fin 4)).filterMap fun j ↦
      if h : (3 : Fin 4) < j then some (cnotGateEquiv 3 j (Fin.ne_of_lt h)) else none) = [] := by
    simp only [List.filterMap_cons, List.filterMap_nil,
      dite_eq_right (by decide : ¬ ((3 : Fin 4) < 0)),
      dite_eq_right (by decide : ¬ ((3 : Fin 4) < 1)),
      dite_eq_right (by decide : ¬ ((3 : Fin 4) < 2)),
      dite_eq_right (by decide : ¬ ((3 : Fin 4) < 3))]
  have hlist : fullCnotGates 4 =
      [cnotGateEquiv (0 : Fin 4) 1 (by decide), cnotGateEquiv 0 2 (by decide),
        cnotGateEquiv 0 3 (by decide), cnotGateEquiv 1 2 (by decide),
        cnotGateEquiv 1 3 (by decide), cnotGateEquiv 2 3 (by decide)] := by
    rw [fullCnotGates_def, hfr]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [hrow0, hrow1, hrow2, hrow3]
    rfl
  rw [hlist]
  simp only [composeEquivList_cons, composeEquivList_nil, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.coe_refl, id_eq, cnotGateEquiv_apply]

private lemma trainedCircuitState_linear_entangling_apply (x : Fin 4 → Bool) :
    (trainedCircuitState .linear 1 0 deepEntanglingParams).ofLp x =
      if x 0 = false ∧ x 2 = x 1 ∧ x 3 = x 1 then ((Real.sqrt 2 / 2 : ℝ) : ℂ) else 0 := by
  rw [zero_eq_labelFeatureVec_false, trainedCircuitState_def, variationalCircuitEquiv_succ,
    variationalCircuitEquiv_zero, LinearIsometryEquiv.refl_trans, ansatzLayerEquiv_def,
    ansatzLayerGateList_linear, composeEquivList_append, LinearIsometryEquiv.trans_apply,
    show deepEntanglingParams (Fin.last 0) = deepEntanglingParams 0 from rfl,
    threeAxisRotation_deepEntangling_eq, compose_linearCnotGates_four_apply,
    ryGateEquiv_one_angleEncoding_zero_apply]
  have hbit :
      ((cnotBit (0 : Fin 4) 1 (cnotBit 1 2 (cnotBit 2 3 x))) 0 = false ∧
        (cnotBit (0 : Fin 4) 1 (cnotBit 1 2 (cnotBit 2 3 x))) 2 = false ∧
        (cnotBit (0 : Fin 4) 1 (cnotBit 1 2 (cnotBit 2 3 x))) 3 = false) ↔
      (x 0 = false ∧ x 2 = x 1 ∧ x 3 = x 1) := by
    cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> cases h3 : x 3 <;>
      simp [cnotBit_apply, QuantumInformation.bitFlip_eval, h0, h1, h2, h3]
  exact if_congr hbit rfl rfl

private lemma trainedCircuitState_ring_entangling_apply (x : Fin 4 → Bool) :
    (trainedCircuitState .ring 1 0 deepEntanglingParams).ofLp x =
      if x 0 = x 1 ∧ x 2 = x 1 ∧ x 3 = x 1 then ((Real.sqrt 2 / 2 : ℝ) : ℂ) else 0 := by
  rw [zero_eq_labelFeatureVec_false, trainedCircuitState_def, variationalCircuitEquiv_succ,
    variationalCircuitEquiv_zero, LinearIsometryEquiv.refl_trans, ansatzLayerEquiv_def,
    ansatzLayerGateList_ring, composeEquivList_append, LinearIsometryEquiv.trans_apply,
    show deepEntanglingParams (Fin.last 0) = deepEntanglingParams 0 from rfl,
    threeAxisRotation_deepEntangling_eq, compose_ringCnotGates_four_apply,
    ryGateEquiv_one_angleEncoding_zero_apply]
  have hbit :
      ((cnotBit (0 : Fin 4) 1 (cnotBit 1 2 (cnotBit 2 3 (cnotBit 3 0 x)))) 0 = false ∧
        (cnotBit (0 : Fin 4) 1 (cnotBit 1 2 (cnotBit 2 3 (cnotBit 3 0 x)))) 2 = false ∧
        (cnotBit (0 : Fin 4) 1 (cnotBit 1 2 (cnotBit 2 3 (cnotBit 3 0 x)))) 3 = false) ↔
      (x 0 = x 1 ∧ x 2 = x 1 ∧ x 3 = x 1) := by
    cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> cases h3 : x 3 <;>
      simp [cnotBit_apply, QuantumInformation.bitFlip_eval, h0, h1, h2, h3]
  exact if_congr hbit rfl rfl

private lemma trainedCircuitState_full_entangling_apply (x : Fin 4 → Bool) :
    (trainedCircuitState .full 1 0 deepEntanglingParams).ofLp x =
      if x 0 = false ∧ x 2 = x 1 ∧ x 3 = false then ((Real.sqrt 2 / 2 : ℝ) : ℂ) else 0 := by
  rw [zero_eq_labelFeatureVec_false, trainedCircuitState_def, variationalCircuitEquiv_succ,
    variationalCircuitEquiv_zero, LinearIsometryEquiv.refl_trans, ansatzLayerEquiv_def,
    ansatzLayerGateList_full, composeEquivList_append, LinearIsometryEquiv.trans_apply,
    show deepEntanglingParams (Fin.last 0) = deepEntanglingParams 0 from rfl,
    threeAxisRotation_deepEntangling_eq, compose_fullCnotGates_four_apply,
    ryGateEquiv_one_angleEncoding_zero_apply]
  have hbit :
      ((cnotBit (0 : Fin 4) 1 (cnotBit 0 2 (cnotBit 0 3
          (cnotBit 1 2 (cnotBit 1 3 (cnotBit 2 3 x)))))) 0 = false ∧
        (cnotBit (0 : Fin 4) 1 (cnotBit 0 2 (cnotBit 0 3
          (cnotBit 1 2 (cnotBit 1 3 (cnotBit 2 3 x)))))) 2 = false ∧
        (cnotBit (0 : Fin 4) 1 (cnotBit 0 2 (cnotBit 0 3
          (cnotBit 1 2 (cnotBit 1 3 (cnotBit 2 3 x)))))) 3 = false) ↔
      (x 0 = false ∧ x 2 = x 1 ∧ x 3 = false) := by
    cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> cases h3 : x 3 <;>
      simp [cnotBit_apply, QuantumInformation.bitFlip_eval, h0, h1, h2, h3]
  exact if_congr hbit rfl rfl

private lemma leftFourBoolEquiv_symm_one (p : Bool × Bool) :
    leftFourBoolEquiv.symm p ⟨1, by simp⟩ = p.2 := rfl

private lemma leftFourBoolEquiv_eq_iff (xL yL : Fin (leftQubitCount 4) → Bool) :
    xL = yL ↔ xL ⟨0, by simp⟩ = yL ⟨0, by simp⟩ ∧ xL ⟨1, by simp⟩ = yL ⟨1, by simp⟩ := by
  rw [← leftFourBoolEquiv.injective.eq_iff, leftFourBoolEquiv_apply, leftFourBoolEquiv_apply,
    Prod.mk.injEq]

private lemma bipartiteBitEquiv_symm_four_apply (u : Fin (leftQubitCount 4) → Bool)
    (p : Bool × Bool) (i : Fin 4) :
    (bipartiteBitEquiv 4).symm (u, rightFourBoolEquiv.symm p) i =
      if i = 0 then u ⟨0, by simp⟩
      else if i = 1 then u ⟨1, by simp⟩
      else if i = 2 then p.1
      else p.2 := by
  fin_cases i <;> dsimp only
  · exact bipartiteBitEquiv_symm_apply_left 4 u (rightFourBoolEquiv.symm p) (by simp)
  · exact bipartiteBitEquiv_symm_apply_left 4 u (rightFourBoolEquiv.symm p) (by simp)
  · rw [bipartiteBitEquiv_symm_apply_right 4 u (rightFourBoolEquiv.symm p)
        (i := ⟨2, by decide⟩) (by simp),
      ← rightFourBoolEquiv_symm_zero p]
    exact congrArg (rightFourBoolEquiv.symm p) (Fin.ext (by simp))
  · rw [bipartiteBitEquiv_symm_apply_right 4 u (rightFourBoolEquiv.symm p)
        (i := ⟨3, by decide⟩) (by simp),
      ← rightFourBoolEquiv_symm_one p]
    exact congrArg (rightFourBoolEquiv.symm p) (Fin.ext (by simp))

private lemma sqrt_two_div_two_mul_self :
    ((Real.sqrt 2 : ℂ) / 2) * ((Real.sqrt 2 : ℂ) / 2) = (2⁻¹ : ℂ) := by
  rw [div_mul_div_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

private lemma partialTraceRight_four_eq_diagonal (ψ : QuantumInformation.QubitSpace 4)
    (d : (Fin (leftQubitCount 4) → Bool) → ℂ)
    (h : ∀ xL yL : Fin (leftQubitCount 4) → Bool,
      (∑ p : Bool × Bool,
        ψ.ofLp ((bipartiteBitEquiv 4).symm (xL, rightFourBoolEquiv.symm p)) *
          star (ψ.ofLp ((bipartiteBitEquiv 4).symm (yL, rightFourBoolEquiv.symm p)))) =
        if xL = yL then d xL else 0) :
    (bipartiteDensityMatrix ψ).partialTraceRight = Matrix.diagonal d := by
  ext xL yL
  rw [Matrix.partialTraceRight_apply, Matrix.diagonal_apply, ← rightFourBoolEquiv.symm.sum_comp]
  simp only [bipartiteDensityMatrix_apply]
  exact h xL yL

private lemma partialTraceRight_linear_entangling :
    (bipartiteDensityMatrix
        (trainedCircuitState .linear 1 0 deepEntanglingParams)).partialTraceRight =
      Matrix.diagonal (fun xL : Fin (leftQubitCount 4) → Bool ↦
        if xL ⟨0, by simp⟩ = false then ((1 / 2 : ℝ) : ℂ) else 0) := by
  refine partialTraceRight_four_eq_diagonal _ _ fun xL yL ↦ ?_
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, trainedCircuitState_linear_entangling_apply,
    bipartiteBitEquiv_symm_four_apply, leftFourBoolEquiv_eq_iff]
  cases hx0 : xL ⟨0, by simp⟩ <;> cases hx1 : xL ⟨1, by simp⟩ <;>
    cases hy0 : yL ⟨0, by simp⟩ <;> cases hy1 : yL ⟨1, by simp⟩ <;>
    simp [Complex.conj_ofReal, star_ofNat, sqrt_two_div_two_mul_self]

private lemma partialTraceRight_ring_entangling :
    (bipartiteDensityMatrix
        (trainedCircuitState .ring 1 0 deepEntanglingParams)).partialTraceRight =
      Matrix.diagonal (fun xL : Fin (leftQubitCount 4) → Bool ↦
        if xL ⟨0, by simp⟩ = xL ⟨1, by simp⟩ then ((1 / 2 : ℝ) : ℂ) else 0) := by
  refine partialTraceRight_four_eq_diagonal _ _ fun xL yL ↦ ?_
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, trainedCircuitState_ring_entangling_apply,
    bipartiteBitEquiv_symm_four_apply, leftFourBoolEquiv_eq_iff]
  cases hx0 : xL ⟨0, by simp⟩ <;> cases hx1 : xL ⟨1, by simp⟩ <;>
    cases hy0 : yL ⟨0, by simp⟩ <;> cases hy1 : yL ⟨1, by simp⟩ <;>
    simp [Complex.conj_ofReal, star_ofNat, sqrt_two_div_two_mul_self]

private lemma entanglementEntropy_linear_entangling :
    entanglementEntropy (trainedCircuitState .linear 1 0 deepEntanglingParams) = 1 := by
  rw [entanglementEntropy_def, partialTraceRight_linear_entangling,
    ← partialTraceRight_deep_entangling false, ← entanglementEntropy_def,
    entanglementEntropy_deep_entangling]

private lemma entanglementEntropy_ring_entangling :
    entanglementEntropy (trainedCircuitState .ring 1 0 deepEntanglingParams) = 1 := by
  have hdiag :
      (bipartiteDensityMatrix
        (trainedCircuitState .ring 1 0 deepEntanglingParams)).partialTraceRight =
      Matrix.diagonal (fun xL : Fin (leftQubitCount 4) → Bool ↦
        (((if xL ⟨0, by simp⟩ = xL ⟨1, by simp⟩ then (1 / 2 : ℝ) else 0) : ℝ) : ℂ)) := by
    rw [partialTraceRight_ring_entangling]
    congr 1; ext xL; cases xL ⟨0, by simp⟩ <;> cases xL ⟨1, by simp⟩ <;> simp
  rw [entanglementEntropy_def, hdiag, Matrix.vonNeumannEntropyTwo_def,
    vonNeumannEntropy_diagonal_real_aux, ← leftFourBoolEquiv.symm.sum_comp]
  have hlog : Real.negMulLog (1 / 2 : ℝ) = Real.log 2 / 2 := by
    change -(1 / 2 : ℝ) * Real.log (1 / 2) = Real.log 2 / 2
    rw [one_div, Real.log_inv]
    ring
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, leftFourBoolEquiv_symm_zero,
    leftFourBoolEquiv_symm_one, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
    Real.negMulLog_zero, hlog]
  field_simp [(Real.log_pos one_lt_two).ne']
  ring

private lemma entanglementEntropy_full_entangling :
    entanglementEntropy (trainedCircuitState .full 1 0 deepEntanglingParams) = 1 := by
  have heq : trainedCircuitState .full 1 0 deepEntanglingParams =
      trainedCircuitState .deep 1 (labelFeatureVec false) deepEntanglingParams := by
    ext x
    rw [trainedCircuitState_full_entangling_apply, trainedCircuitState_deep_entangling_apply]
  rw [heq, entanglementEntropy_deep_entangling]

/-- Every non-`pairwise` four-qubit circuit topology (`deep`, `full`, `linear`, `ring`) achieves
unit entanglement entropy ($S_A = 1$) at depth $d = 1$ on input `0` with `deepEntanglingParams`. -/
theorem entanglementEntropy_nonPairwise_eq_one {topo : CircuitTopology} (htopo : topo ≠ .pairwise) :
    entanglementEntropy (trainedCircuitState topo 1 0 deepEntanglingParams) = 1 := by
  cases topo with
  | deep =>
    rw [zero_eq_labelFeatureVec_false]
    exact entanglementEntropy_deep_entangling false
  | full => exact entanglementEntropy_full_entangling
  | linear => exact entanglementEntropy_linear_entangling
  | ring => exact entanglementEntropy_ring_entangling
  | pairwise => exact absurd rfl htopo

/-- **Complete Five-Topology Entanglement Characterization**: a four-qubit circuit architecture
`topo` can generate positive bipartite entanglement entropy ($S_A > 0$) across `{0, 1} | {2, 3}` for
some depth $d$, input $x \in \mathbb{R}^4$, and parameters `params` if and only if
`topo ≠ .pairwise`. -/
theorem exists_pos_entanglementEntropy_iff_ne_pairwise (topo : CircuitTopology) :
    (∃ (d : ℕ) (x : Fin 4 → ℝ) (params : Fin d → Fin 4 → Fin 3 → ℝ),
      0 < entanglementEntropy (trainedCircuitState topo d x params)) ↔ topo ≠ .pairwise := by
  constructor
  · rintro ⟨d, x, params, hpos⟩ hpair
    subst hpair
    rw [entanglementEntropy_pairwise_eq_zero] at hpos
    exact lt_irrefl 0 hpos
  · intro hne
    refine ⟨1, 0, deepEntanglingParams, ?_⟩
    rw [entanglementEntropy_nonPairwise_eq_one hne]
    exact zero_lt_one

end FourQubitDeepVsPairwise

end Papers.arxiv_2603_16321
