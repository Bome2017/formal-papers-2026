module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinbiao Wang, Yuxuan Du, Dacheng Tao,
   "Learnable yet not simulable: a quantum resource theory of learning models",
   arXiv:2608.02325, https://arxiv.org/abs/2608.02325. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Uniform
public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Classes.BQP
public import Papers.arxiv_2608_02325.Defs
public import Papers.arxiv_2608_02325.HardCircuitFamily
public import Papers.arxiv_2608_02325.SurrogateBound

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical Simulation Hardness for Low-DSE Quantum Circuits (`arXiv:2608.02325`, Theorem 3)

This module formalizes **Theorem 3** (`coro:hardness_classical_simulat`, `main.tex` L342–346):
a description-only randomized polynomial-time classical simulator that outputs an efficiently
evaluable hypothesis achieving expected risk $\mathsf{R}(\hat{f}) \le \epsilon < 1/9$ on
polynomial-depth circuit ensembles with $\mathcal{M}^{(1)}[O(\bx; U)] \le \mathcal{O}(\log N)$
would imply $\mathsf{BQP} \subseteq \mathsf{BPP}$.

We formalize two complementary versions over the genuine `Cslib.Complexity.BQP` and
`Cslib.Complexity.BPP` classes:

1. `theorem_hardness_classical_simulation`: applies to **arbitrary** efficiently evaluable
   hypotheses (no smoothness or functional-form restriction) via the $d = 0$ circuit embedding
   `bqpToLowDSEDesc0`.
2. `theorem_hardness_classical_simulation_continuous`: applies to simulators guaranteed **only**
   on genuinely continuous parameterized domains $d \ge 1$ (`[-\pi, \pi]^d`) outputting
   trigonometric hypotheses (such as Eq. (7) surrogates) via the $d = 1$ commuting-rotation
   embedding `bqpToLowDSEDesc1` and exact Parseval cancellation of $\cos$ and $\sin$ on
   $\{0, \pi\}$.

## Main definitions

* `Papers.arxiv_2608_02325.firstZObs`: single-qubit measurement observable $Z_0$.
* `Papers.arxiv_2608_02325.inputPrepGates`: classical NOT-gate layer preparing
  $|x 0^{m - |x|}\rangle$ from $|0^m\rangle$.
* `Papers.arxiv_2608_02325.InterleavedCircuitDesc`: explicit classical circuit description of an
  interleaved parameterized circuit over `Cslib.Quantum.GateCode` and tunable $R_Z$ wires, with
  polynomial-time encoding `encInterleavedCircuitDesc` and semantics `toParamCircuit`.
* `Papers.arxiv_2608_02325.bqpToLowDSEDesc0`, `Papers.arxiv_2608_02325.bqpToLowDSEDesc1`:
  polynomial-time reductions from `Cslib.Quantum.UniformCircuitFamily` to $d = 0$ and $d = 1$
  zero-DSE circuit descriptions.
* `Papers.arxiv_2608_02325.ClassicalLowDSESimulator`,
  `Papers.arxiv_2608_02325.TrigLowDSESimulator`: description-only randomized polynomial-time
  classical simulators for polynomial-depth low-DSE circuits.

## Main results

* `theorem_hardness_classical_simulation`: existence of `ClassicalLowDSESimulator` implies
  `Cslib.Complexity.BQP enc ⊆ Cslib.Complexity.BPP enc`.
* `theorem_hardness_classical_simulation_continuous`: existence of `TrigLowDSESimulator` on
  continuous $d \ge 1$ ensembles implies `Cslib.Complexity.BQP enc ⊆ Cslib.Complexity.BPP enc`.
* `kernelSurrogate_lipschitz`: explicit global Lipschitz bound for the Eq. (7) surrogate
  `kernelSurrogate`.
* `witness_bqp_low_dse_embedding`: unconditional non-degenerate witness verifying both low-DSE
  BQP embeddings on a concrete uniform circuit family.
-/

public section

namespace Papers.arxiv_2608_02325

open Matrix Finset MeasureTheory ProbabilityTheory
open scoped BigOperators

/-! ### 1. First-qubit $Z_0$ observable and acceptance-probability bridge -/

/-- Single-qubit Pauli-$Z$ observable on qubit `0` of an $N$-qubit register ($N \ge 1$). -/
noncomputable def firstZObs (N : ℕ) (hN : 0 < N) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  pauliStringMatrix N (singleZ ⟨0, hN⟩)

theorem firstZObs_isHermitian (N : ℕ) (hN : 0 < N) : (firstZObs N hN).IsHermitian :=
  pauliStringMatrix_isHermitian N (singleZ ⟨0, hN⟩)

theorem firstZObs_apply {N : ℕ} (hN : 0 < N) (y z : Fin N → Bool) :
    firstZObs N hN y z = if y = z then (if y ⟨0, hN⟩ then (-1 : ℂ) else 1) else 0 :=
  singleZ_matrix_apply ⟨0, hN⟩ y z

/-- For any $N$-qubit unitary $U$ ($N \ge 1$), the expectation value of $Z_0$ on $U |0^N\rangle$
equals $1 - 2 \Pr[\text{qubit } 0 = 1]$. -/
theorem trace_zeroStateDensity_heisenberg_firstZObs {N : ℕ} (hN : 0 < N)
    (U : Matrix.unitaryGroup (Fin N → Bool) ℂ) :
    (zeroStateDensity N *
      ((U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ * firstZObs N hN *
        (U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ))).trace.re =
      1 - 2 * Cslib.Quantum.measureProb
        (Cslib.Quantum.unitaryEquiv U (Cslib.Quantum.ket (fun _ : Fin N => false)))
        (Cslib.Quantum.accepting N) := by
  let z0 : Fin N → Bool := fun _ => false
  let ψ : Cslib.Quantum.Qubits N := Cslib.Quantum.unitaryEquiv U (Cslib.Quantum.ket z0)
  have hψ_apply : ∀ y : Fin N → Bool, ψ.ofLp y = (U : Matrix _ _ ℂ) y z0 := fun y => by
    simp [ψ, Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  have htr : (zeroStateDensity N *
      ((U : Matrix _ _ ℂ)ᴴ * firstZObs N hN * (U : Matrix _ _ ℂ))).trace =
      ∑ y : Fin N → Bool,
        (if y ⟨0, hN⟩ then (-1 : ℂ) else 1) * ((‖ψ.ofLp y‖ ^ 2 : ℝ) : ℂ) := by
    rw [trace_zeroStateDensity_mul]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, firstZObs_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hinner :
        (∑ x : Fin N → Bool,
          star ((U : Matrix _ _ ℂ) x z0) *
            if x = y then (if x ⟨0, hN⟩ then (-1 : ℂ) else 1) else 0) =
        star ((U : Matrix _ _ ℂ) y z0) * (if y ⟨0, hN⟩ then (-1 : ℂ) else 1) := by
      rw [Finset.sum_eq_single y]
      · simp
      · intro x _ hxy; simp [hxy]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hinner, ← hψ_apply y]
    have hnorm : star (ψ.ofLp y) * ψ.ofLp y = ((‖ψ.ofLp y‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    calc
      star (ψ.ofLp y) * (if y ⟨0, hN⟩ then (-1 : ℂ) else 1) * ψ.ofLp y
        = (if y ⟨0, hN⟩ then (-1 : ℂ) else 1) * (star (ψ.ofLp y) * ψ.ofLp y) := by ring
      _ = (if y ⟨0, hN⟩ then (-1 : ℂ) else 1) * ((‖ψ.ofLp y‖ ^ 2 : ℝ) : ℂ) := by rw [hnorm]
  rw [htr, Complex.re_sum]
  have hre_term : ∀ y : Fin N → Bool,
      ((if y ⟨0, hN⟩ then (-1 : ℂ) else 1) * ((‖ψ.ofLp y‖ ^ 2 : ℝ) : ℂ)).re =
        if y ∈ Cslib.Quantum.accepting N then -(‖ψ.ofLp y‖ ^ 2) else ‖ψ.ofLp y‖ ^ 2 := fun y => by
    by_cases h0 : y ⟨0, hN⟩ = true
    · simp [Cslib.Quantum.mem_accepting hN, h0, -Complex.ofReal_pow]
    · simp [Cslib.Quantum.mem_accepting hN, h0, -Complex.ofReal_pow]
  simp_rw [hre_term]
  rw [← Finset.sum_add_sum_compl (Cslib.Quantum.accepting N)]
  have hacc : ∑ y ∈ Cslib.Quantum.accepting N,
      (if y ∈ Cslib.Quantum.accepting N then -(‖ψ.ofLp y‖ ^ 2) else ‖ψ.ofLp y‖ ^ 2) =
      -Cslib.Quantum.measureProb ψ (Cslib.Quantum.accepting N) := by
    rw [Cslib.Quantum.measureProb, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun y hy => by simp [hy]
  have hcompl : ∑ y ∈ (Cslib.Quantum.accepting N)ᶜ,
      (if y ∈ Cslib.Quantum.accepting N then -(‖ψ.ofLp y‖ ^ 2) else ‖ψ.ofLp y‖ ^ 2) =
      1 - Cslib.Quantum.measureProb ψ (Cslib.Quantum.accepting N) := by
    have h1 : ∑ y ∈ (Cslib.Quantum.accepting N)ᶜ,
        (if y ∈ Cslib.Quantum.accepting N then -(‖ψ.ofLp y‖ ^ 2) else ‖ψ.ofLp y‖ ^ 2) =
        Cslib.Quantum.measureProb ψ (Cslib.Quantum.accepting N)ᶜ := by
      rw [Cslib.Quantum.measureProb]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hnot : y ∉ Cslib.Quantum.accepting N := Finset.mem_compl.mp hy
      simp [hnot]
    rw [h1, Cslib.Quantum.measureProb_compl]
    have hnormψ : ‖ψ‖ = 1 := by
      dsimp only [ψ]
      rw [(Cslib.Quantum.unitaryEquiv U).norm_map, Cslib.Quantum.norm_ket]
    rw [hnormψ, one_pow]
  rw [hacc, hcompl]
  ring

/-! ### 2. Input-preparation NOT layer -/

/-- Classical NOT-gate layer preparing $|x 0^{m - |x|}\rangle$ from $|0^m\rangle$: applies a NOT
gate `(false, i, [])` on each wire `i` where bit `x[i] = true`. -/
def inputPrepGates (x : List Bool) : List Cslib.Quantum.GateCode :=
  ((x.zipIdx).filter fun p => p.1).map fun p => (false, p.2, [])

theorem inputPrepGates_length_le (x : List Bool) : (inputPrepGates x).length ≤ x.length := by
  unfold inputPrepGates
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

private theorem mem_zipIdx_snd_lt {α : Type*} (xs : List α) (k : ℕ) {p : α × ℕ}
    (hp : p ∈ xs.zipIdx k) : p.2 < k + xs.length := by
  induction xs generalizing k with
  | nil => simp at hp
  | cons a xs ih =>
    simp only [List.zipIdx_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp
    · have := ih (k + 1) hp
      simp only [List.length_cons]
      omega

theorem inputPrepGates_wellFormed {m : ℕ} {x : List Bool} (hx : x.length ≤ m) :
    ∀ g ∈ inputPrepGates x, g.WellFormed m := by
  intro g hg
  unfold inputPrepGates at hg
  rcases List.mem_map.mp hg with ⟨p, hmem, rfl⟩
  have hlt : p.2 < x.length := by
    have := mem_zipIdx_snd_lt x 0 (List.mem_filter.mp hmem).1
    simpa using this
  simp [Cslib.Quantum.GateCode.WellFormed, lt_of_lt_of_le hlt hx]

private theorem eval_ofCodes_prepFrom {m : ℕ} (x : List Bool) (k : ℕ)
    (hk : k + x.length ≤ m) (s : Fin m → Bool) :
    Cslib.Quantum.Circuit.eval
      (Cslib.Quantum.Circuit.ofCodes m
        (((x.zipIdx k).filter fun p => p.1).map fun p => (false, p.2, [])))
      (Cslib.Quantum.ket s) =
      Cslib.Quantum.ket (fun i : Fin m =>
        if h : k ≤ i.1 ∧ i.1 < k + x.length then
          s i ^^ x[i.1 - k]'(by omega)
        else s i) := by
  induction x generalizing k s with
  | nil =>
    simp only [List.zipIdx_nil, List.filter_nil, List.map_nil, Cslib.Quantum.Circuit.ofCodes_nil,
      Cslib.Quantum.Circuit.eval_nil, List.length_nil, Nat.add_zero]
    congr 1; funext i
    have hnot : ¬(k ≤ i.1 ∧ i.1 < k) := by omega
    simp [hnot]
  | cons b xs ih =>
    simp only [List.zipIdx_cons, List.filter_cons, List.length_cons] at hk ⊢
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih (k + 1) (by omega) s]
      congr 1; funext i
      by_cases hi1 : k + 1 ≤ i.1 ∧ i.1 < k + 1 + xs.length
      · have hi2 : k ≤ i.1 ∧ i.1 < k + (xs.length + 1) := by omega
        simp only [hi1, hi2]
        have hidx : i.1 - k = (i.1 - (k + 1)) + 1 := by omega
        simp [hidx]
      · by_cases hi0 : i.1 = k
        · have hi2 : k ≤ i.1 ∧ i.1 < k + (xs.length + 1) := by omega
          simp only [hi1, hi2, ↓reduceDIte]
          have hidx : i.1 - k = 0 := by omega
          simp [hidx]
        · have hi2 : ¬(k ≤ i.1 ∧ i.1 < k + (xs.length + 1)) := by omega
          simp only [hi1, hi2, ↓reduceDIte]
    · simp only [↓reduceIte, List.map_cons]
      have hkm : k < m := by omega
      have hg_wf : Cslib.Quantum.GateCode.WellFormed m (false, k, []) := by
        simp [Cslib.Quantum.GateCode.WellFormed, hkm]
      obtain ⟨g, hg⟩ : ∃ g, Cslib.Quantum.GateCode.toPlacedGate? m (false, k, []) = some g :=
        Option.isSome_iff_exists.mp (Cslib.Quantum.GateCode.isSome_toPlacedGate?_iff.mpr hg_wf)
      have hcodes :
          Cslib.Quantum.Circuit.ofCodes m
            ((false, k, []) :: ((xs.zipIdx (k + 1)).filter fun p => p.1).map
              fun p => (false, p.2, [])) =
          g :: Cslib.Quantum.Circuit.ofCodes m
            (((xs.zipIdx (k + 1)).filter fun p => p.1).map fun p => (false, p.2, [])) := by
        simp [Cslib.Quantum.Circuit.ofCodes, hg]
      rw [hcodes, Cslib.Quantum.Circuit.eval_cons,
        Cslib.Quantum.GateCode.eval_toPlacedGate_ket hg hkm s]
      simp only [List.all_nil, Bool.xor_true]
      rw [ih (k + 1) (by omega) (Function.update s ⟨k, hkm⟩ (!s ⟨k, hkm⟩))]
      congr 1; funext i
      by_cases hi1 : k + 1 ≤ i.1 ∧ i.1 < k + 1 + xs.length
      · have hi2 : k ≤ i.1 ∧ i.1 < k + (xs.length + 1) := by omega
        have hne : i ≠ ⟨k, hkm⟩ := fun h => by
          have hv := congrArg Fin.val h; simp only at hv; omega
        simp only [hi1, hi2, Function.update_of_ne hne]
        have hidx : i.1 - k = (i.1 - (k + 1)) + 1 := by omega
        simp [hidx]
      · by_cases hi0 : i.1 = k
        · have heq : i = ⟨k, hkm⟩ := Fin.ext hi0
          subst heq
          simp
        · have hi2 : ¬(k ≤ i.1 ∧ i.1 < k + (xs.length + 1)) := by omega
          have hne : i ≠ ⟨k, hkm⟩ := fun h => hi0 (congrArg Fin.val h)
          simp only [hi1, hi2, ↓reduceDIte, Function.update_of_ne hne]

theorem eval_ofCodes_inputPrepGates {m : ℕ} (x : List Bool) (hx : x.length ≤ m) :
    Cslib.Quantum.Circuit.eval (Cslib.Quantum.Circuit.ofCodes m (inputPrepGates x))
      (Cslib.Quantum.ket (fun _ : Fin m => false)) =
      Cslib.Quantum.ket (Cslib.Quantum.inputState m x) := by
  have h := eval_ofCodes_prepFrom (m := m) x 0 (by simpa using hx) (fun _ => false)
  rw [inputPrepGates]
  refine h.trans ?_
  congr 1; funext i
  simp only [Cslib.Quantum.inputState, Nat.zero_le, true_and, Nat.zero_add, Nat.sub_zero,
    Bool.false_xor]
  by_cases hi : i.1 < x.length
  · simp [hi, List.getD_eq_getElem?_getD]
  · simp [hi, List.getD_eq_getElem?_getD]

theorem computableInPolyTime_inputPrepGates :
    Turing.MultiTapeTM.ComputableInPolyTime inputPrepGates
      Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encList Cslib.Quantum.encGateCode) := by
  open Turing.MultiTapeTM in
  have h1 : ComputableInPolyTime (fun x : List Bool => x) encBits (encList encBool) :=
    (bits_encList_polyTime encBool).1
  have h2 : ComputableInPolyTime (fun x : List Bool => (x.zipIdx).filter fun p => p.1)
      (encList encBool) (encList (encPair encBool encUnary)) := by
    fun_prop
  have h3 : ComputableInPolyTime
      (fun ps : List (Bool × ℕ) => ps.map fun p => (false, p.2, ([] : List ℕ)))
      (encList (encPair encBool encUnary)) (encList Cslib.Quantum.encGateCode) := by
    fun_prop
  exact h3.comp (h2.comp h1)

/-! ### 3. Interleaved parameterized circuit descriptions and encodings -/

/-- Classical description of an interleaved parameterized quantum circuit
$U(\bx) = V_d \mathrm{RZ}_{q_{d-1}}(x_{d-1}) \cdots \mathrm{RZ}_{q_0}(x_0) V_0$
over the universal Hadamard/NOT/CNOT/Toffoli gate set `Cslib.Quantum.GateCode`. -/
@[ext]
structure InterleavedCircuitDesc where
  /-- Number of qubits $N$. -/
  width : ℕ
  /-- Target wire indices of the $d$ tunable $R_Z$ rotation gates. -/
  rotWires : List ℕ
  /-- Fixed gate blocks $V_0, \dots, V_d$ (length $d + 1$). -/
  blocks : List (List Cslib.Quantum.GateCode)

namespace InterleavedCircuitDesc

/-- Well-formedness of an interleaved circuit description: at least one qubit, $d + 1$ fixed
blocks for $d$ tunable rotations, and all wire indices in range with well-formed gates. -/
@[expose]
def WellFormed (D : InterleavedCircuitDesc) : Prop :=
  0 < D.width ∧
  D.blocks.length = D.rotWires.length + 1 ∧
  (∀ w ∈ D.rotWires, w < D.width) ∧
  (∀ blk ∈ D.blocks, ∀ g ∈ blk, g.WellFormed D.width)

/-- Total gate count (tunable rotations plus all fixed gates across blocks). -/
def totalGates (D : InterleavedCircuitDesc) : ℕ :=
  D.rotWires.length + (D.blocks.map List.length).sum

/-- Tuple view of an interleaved circuit description for `Turing.MultiTapeTM` encodings. -/
@[expose]
def toTuple (D : InterleavedCircuitDesc) :
    ℕ × List ℕ × List (List Cslib.Quantum.GateCode) :=
  (D.width, D.rotWires, D.blocks)

theorem toTuple_injective : Function.Injective toTuple := by
  intro D₁ D₂ h
  rcases D₁ with ⟨w₁, r₁, b₁⟩
  rcases D₂ with ⟨w₂, r₂, b₂⟩
  simp only [toTuple, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  rfl

/-- Semantics: compile a well-formed classical description `D` into a `ParamCircuit` on `D.width`
qubits with `D.rotWires.length` tunable $R_Z$ gates. -/
noncomputable def toParamCircuit (D : InterleavedCircuitDesc) (hD : D.WellFormed) :
    ParamCircuit D.width D.rotWires.length where
  wires i := ⟨D.rotWires[i.1], hD.2.2.1 _ (List.getElem_mem i.2)⟩
  blocks i :=
    (Cslib.Quantum.Circuit.ofCodes D.width (D.blocks[i.1]'(by rw [hD.2.1]; exact i.2))).matrix

end InterleavedCircuitDesc

/-- Standard binary encoding of `InterleavedCircuitDesc` for polynomial-time Turing machines. -/
@[expose]
def encInterleavedCircuitDesc : InterleavedCircuitDesc ↪ List Bool :=
  (⟨InterleavedCircuitDesc.toTuple, InterleavedCircuitDesc.toTuple_injective⟩ :
    InterleavedCircuitDesc ↪ _).trans
    (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary
      (Turing.MultiTapeTM.encPair
        (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary)
        (Turing.MultiTapeTM.encList
          (Turing.MultiTapeTM.encList Cslib.Quantum.encGateCode))))

/-! ### 4. Polynomial-time BQP embeddings into zero-DSE circuits ($d = 0$ and $d = 1$) -/

/-- $d = 0$ embedding of a uniform BQP circuit family `F` on input `x` into a classical circuit
description with a single fixed block `inputPrepGates x ++ F.gates x.length`. -/
abbrev bqpToLowDSEDesc0 (F : Cslib.Quantum.UniformCircuitFamily) (x : List Bool) :
    InterleavedCircuitDesc :=
  { width := F.width x.length
    rotWires := []
    blocks := [inputPrepGates x ++ F.gates x.length] }

/-- $d = 1$ continuous-parameter embedding of a uniform BQP circuit family `F` on input `x` into a
circuit with one commuting tunable rotation $\mathrm{RZ}_0(\theta_0)$ after the BQP circuit. -/
abbrev bqpToLowDSEDesc1 (F : Cslib.Quantum.UniformCircuitFamily) (x : List Bool) :
    InterleavedCircuitDesc :=
  { width := F.width x.length
    rotWires := [0]
    blocks := [inputPrepGates x ++ F.gates x.length, []] }

theorem bqpToLowDSEDesc0_wellFormed (F : Cslib.Quantum.UniformCircuitFamily) (x : List Bool) :
    (bqpToLowDSEDesc0 F x).WellFormed := by
  refine ⟨F.width_pos x.length, rfl, fun w hw => by simp at hw, ?_⟩
  intro blk hblk g hg
  simp only [List.mem_singleton] at hblk
  subst hblk
  rcases List.mem_append.mp hg with hg | hg
  · exact inputPrepGates_wellFormed (F.le_width x.length) g hg
  · exact F.wellFormed x.length g hg

theorem bqpToLowDSEDesc1_wellFormed (F : Cslib.Quantum.UniformCircuitFamily) (x : List Bool) :
    (bqpToLowDSEDesc1 F x).WellFormed := by
  refine ⟨F.width_pos x.length, rfl, ?_, ?_⟩
  · intro w hw
    simp only [List.mem_singleton] at hw
    subst hw
    exact F.width_pos x.length
  · intro blk hblk g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hblk
    rcases hblk with rfl | rfl
    · rcases List.mem_append.mp hg with hg | hg
      · exact inputPrepGates_wellFormed (F.le_width x.length) g hg
      · exact F.wellFormed x.length g hg
    · exact absurd hg List.not_mem_nil

theorem computableInPolyTime_bqpToLowDSEDesc0 (F : Cslib.Quantum.UniformCircuitFamily) :
    Turing.MultiTapeTM.ComputableInPolyTime (bqpToLowDSEDesc0 F)
      Turing.MultiTapeTM.encBits encInterleavedCircuitDesc := by
  open Turing.MultiTapeTM in
  have hw : ComputableInPolyTime (fun x : List Bool => F.width x.length) encBits encUnary :=
    F.computableInPolyTime_width.comp (ComputableInPolyTime.encoding_length encBits)
  have hg : ComputableInPolyTime (fun x : List Bool => F.gates x.length)
      encBits (encList Cslib.Quantum.encGateCode) :=
    F.computableInPolyTime_gates.comp (ComputableInPolyTime.encoding_length encBits)
  have hprep : ComputableInPolyTime inputPrepGates
      encBits (encList Cslib.Quantum.encGateCode) :=
    computableInPolyTime_inputPrepGates
  have happ : ComputableInPolyTime (fun x : List Bool => inputPrepGates x ++ F.gates x.length)
      encBits (encList Cslib.Quantum.encGateCode) :=
    (ComputableInPolyTime.listAppend Cslib.Quantum.encGateCode).comp (hprep.prod hg)
  have hblks : ComputableInPolyTime
      (fun x : List Bool => [inputPrepGates x ++ F.gates x.length])
      encBits (encList (encList Cslib.Quantum.encGateCode)) :=
    (ComputableInPolyTime.cons (encList Cslib.Quantum.encGateCode)).comp
      (happ.prod (ComputableInPolyTime.const []))
  have hrot : ComputableInPolyTime (fun _ : List Bool => ([] : List ℕ))
      encBits (encList encUnary) :=
    ComputableInPolyTime.const []
  exact (hw.prod (hrot.prod hblks)).of_enc_eq fun _ => rfl

theorem computableInPolyTime_bqpToLowDSEDesc1 (F : Cslib.Quantum.UniformCircuitFamily) :
    Turing.MultiTapeTM.ComputableInPolyTime (bqpToLowDSEDesc1 F)
      Turing.MultiTapeTM.encBits encInterleavedCircuitDesc := by
  open Turing.MultiTapeTM in
  have hw : ComputableInPolyTime (fun x : List Bool => F.width x.length) encBits encUnary :=
    F.computableInPolyTime_width.comp (ComputableInPolyTime.encoding_length encBits)
  have hg : ComputableInPolyTime (fun x : List Bool => F.gates x.length)
      encBits (encList Cslib.Quantum.encGateCode) :=
    F.computableInPolyTime_gates.comp (ComputableInPolyTime.encoding_length encBits)
  have hprep : ComputableInPolyTime inputPrepGates
      encBits (encList Cslib.Quantum.encGateCode) :=
    computableInPolyTime_inputPrepGates
  have happ : ComputableInPolyTime (fun x : List Bool => inputPrepGates x ++ F.gates x.length)
      encBits (encList Cslib.Quantum.encGateCode) :=
    (ComputableInPolyTime.listAppend Cslib.Quantum.encGateCode).comp (hprep.prod hg)
  have hblks : ComputableInPolyTime
      (fun x : List Bool => [inputPrepGates x ++ F.gates x.length, []])
      encBits (encList (encList Cslib.Quantum.encGateCode)) :=
    (ComputableInPolyTime.cons (encList Cslib.Quantum.encGateCode)).comp
      (happ.prod (ComputableInPolyTime.const [[]]))
  have hrot : ComputableInPolyTime (fun _ : List Bool => ([0] : List ℕ))
      encBits (encList encUnary) :=
    ComputableInPolyTime.const [0]
  exact (hw.prod (hrot.prod hblks)).of_enc_eq fun _ => rfl

private theorem polynomial_eval_mono_nat (p : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i)

theorem exists_depthPoly_bqpToLowDSEDesc0 (F : Cslib.Quantum.UniformCircuitFamily) :
    ∃ p : Polynomial ℕ, ∀ x : List Bool,
      (bqpToLowDSEDesc0 F x).totalGates ≤ p.eval (bqpToLowDSEDesc0 F x).width := by
  obtain ⟨q, hq⟩ := F.computableInPolyTime_gates.polyBounded_length.exists_polynomial
  refine ⟨Polynomial.X + q, fun x => ?_⟩
  have hlen_gates : (F.gates x.length).length ≤ q.eval x.length := by
    have h1 := Turing.MultiTapeTM.length_le_length_encList Cslib.Quantum.encGateCode
      (F.gates x.length)
    have h2 := hq x.length
    simp only [Turing.MultiTapeTM.encUnary_apply, List.length_replicate] at h2
    exact h1.trans h2
  have hmono : q.eval x.length ≤ q.eval (F.width x.length) :=
    polynomial_eval_mono_nat q (F.le_width x.length)
  have hprep : (inputPrepGates x).length ≤ F.width x.length :=
    (inputPrepGates_length_le x).trans (F.le_width x.length)
  simp only [InterleavedCircuitDesc.totalGates, List.length_nil, Nat.zero_add,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, List.length_append,
    Polynomial.eval_add, Polynomial.eval_X]
  omega

theorem exists_depthPoly_bqpToLowDSEDesc1 (F : Cslib.Quantum.UniformCircuitFamily) :
    ∃ p : Polynomial ℕ, ∀ x : List Bool,
      (bqpToLowDSEDesc1 F x).totalGates ≤ p.eval (bqpToLowDSEDesc1 F x).width := by
  obtain ⟨q, hq⟩ := F.computableInPolyTime_gates.polyBounded_length.exists_polynomial
  refine ⟨Polynomial.X + q + Polynomial.C 1, fun x => ?_⟩
  have hlen_gates : (F.gates x.length).length ≤ q.eval x.length := by
    have h1 := Turing.MultiTapeTM.length_le_length_encList Cslib.Quantum.encGateCode
      (F.gates x.length)
    have h2 := hq x.length
    simp only [Turing.MultiTapeTM.encUnary_apply, List.length_replicate] at h2
    exact h1.trans h2
  have hmono : q.eval x.length ≤ q.eval (F.width x.length) :=
    polynomial_eval_mono_nat q (F.le_width x.length)
  have hprep : (inputPrepGates x).length ≤ F.width x.length :=
    (inputPrepGates_length_le x).trans (F.le_width x.length)
  simp only [InterleavedCircuitDesc.totalGates, List.length_singleton,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_nil, Nat.add_zero,
    List.length_append, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega

private theorem unitaryEquiv_bqpBlock_ket_zero (F : Cslib.Quantum.UniformCircuitFamily)
    (x : List Bool) :
    Cslib.Quantum.unitaryEquiv
      (Cslib.Quantum.Circuit.ofCodes (F.width x.length)
        (inputPrepGates x ++ F.gates x.length)).matrix
      (Cslib.Quantum.ket (fun _ : Fin (F.width x.length) => false)) =
      Cslib.Quantum.Circuit.run
        (Cslib.Quantum.Circuit.ofCodes (F.width x.length) (F.gates x.length))
        (Cslib.Quantum.inputState (F.width x.length) x) := by
  change Cslib.Quantum.Circuit.eval
      (Cslib.Quantum.Circuit.ofCodes (F.width x.length) (inputPrepGates x ++ F.gates x.length))
      (Cslib.Quantum.ket (fun _ => false)) = _
  rw [Cslib.Quantum.Circuit.ofCodes_append, Cslib.Quantum.Circuit.eval_append,
    eval_ofCodes_inputPrepGates x (F.le_width x.length)]
  rfl

theorem targetFn_bqpToLowDSEDesc0 (F : Cslib.Quantum.UniformCircuitFamily) (x : List Bool)
    (θ : Fin 0 → ℝ) :
    targetFn ((bqpToLowDSEDesc0 F x).toParamCircuit (bqpToLowDSEDesc0_wellFormed F x))
      (zeroStateDensity (F.width x.length))
      (firstZObs (F.width x.length) (F.width_pos x.length)) θ =
      1 - 2 * F.acceptProb x := by
  rw [targetFn_eq, heisenbergObs_eq, ParamCircuit.eval_zero]
  have h := trace_zeroStateDensity_heisenberg_firstZObs (F.width_pos x.length)
    (((bqpToLowDSEDesc0 F x).toParamCircuit (bqpToLowDSEDesc0_wellFormed F x)).blocks 0)
  rw [h]
  change 1 - 2 * Cslib.Quantum.measureProb
      (Cslib.Quantum.unitaryEquiv
        (Cslib.Quantum.Circuit.ofCodes (F.width x.length)
          (inputPrepGates x ++ F.gates x.length)).matrix
        (Cslib.Quantum.ket (fun _ => false)))
      (Cslib.Quantum.accepting (F.width x.length)) =
    1 - 2 * F.acceptProb x
  rw [unitaryEquiv_bqpBlock_ket_zero F x]
  rfl

private theorem rzMatrix_conj_firstZObs {N : ℕ} (hN : 0 < N) (θ : ℝ) :
    (rzMatrix N ⟨0, hN⟩ θ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ * firstZObs N hN *
      (rzMatrix N ⟨0, hN⟩ θ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) = firstZObs N hN := by
  have h1 := rzMatrix_conj_eq ⟨0, hN⟩ θ (firstZObs N hN)
  have hZ : pauliStringMatrix N (singleZ ⟨0, hN⟩) * pauliStringMatrix N (singleZ ⟨0, hN⟩) = 1 :=
    pauliStringMatrix_mul_self N (singleZ ⟨0, hN⟩)
  rw [h1]
  simp only [firstZObs, hZ, Matrix.one_mul, sub_self, smul_zero, add_zero]
  ext y z
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

theorem targetFn_bqpToLowDSEDesc1 (F : Cslib.Quantum.UniformCircuitFamily) (x : List Bool)
    (θ : Fin 1 → ℝ) :
    targetFn ((bqpToLowDSEDesc1 F x).toParamCircuit (bqpToLowDSEDesc1_wellFormed F x))
      (zeroStateDensity (F.width x.length))
      (firstZObs (F.width x.length) (F.width_pos x.length)) θ =
      1 - 2 * F.acceptProb x := by
  let U := (bqpToLowDSEDesc1 F x).toParamCircuit (bqpToLowDSEDesc1_wellFormed F x)
  have htail_one : U.tail.eval (fun j => θ j.succ) = 1 := by
    rw [ParamCircuit.eval_zero, ParamCircuit.tail_blocks]
    simp [U, InterleavedCircuitDesc.toParamCircuit, bqpToLowDSEDesc1]
  have hev :
      U.eval θ = rzMatrix (F.width x.length) ⟨0, F.width_pos x.length⟩ (θ 0) * U.blocks 0 := by
    rw [ParamCircuit.eval_succ, htail_one, one_mul]
    rfl
  rw [targetFn_eq, heisenbergObs_eq, hev, Submonoid.coe_mul, Matrix.conjTranspose_mul]
  have hconj :
      (U.blocks 0 : Matrix _ _ ℂ)ᴴ *
        (rzMatrix (F.width x.length) ⟨0, F.width_pos x.length⟩ (θ 0) : Matrix _ _ ℂ)ᴴ *
        firstZObs (F.width x.length) (F.width_pos x.length) *
        ((rzMatrix (F.width x.length) ⟨0, F.width_pos x.length⟩ (θ 0) : Matrix _ _ ℂ) *
          (U.blocks 0 : Matrix _ _ ℂ)) =
      (U.blocks 0 : Matrix _ _ ℂ)ᴴ *
        firstZObs (F.width x.length) (F.width_pos x.length) *
        (U.blocks 0 : Matrix _ _ ℂ) := by
    calc
      (U.blocks 0 : Matrix _ _ ℂ)ᴴ *
          (rzMatrix (F.width x.length) ⟨0, F.width_pos x.length⟩ (θ 0) : Matrix _ _ ℂ)ᴴ *
          firstZObs (F.width x.length) (F.width_pos x.length) *
          ((rzMatrix (F.width x.length) ⟨0, F.width_pos x.length⟩ (θ 0) : Matrix _ _ ℂ) *
            (U.blocks 0 : Matrix _ _ ℂ))
        = (U.blocks 0 : Matrix _ _ ℂ)ᴴ *
            ((rzMatrix (F.width x.length) ⟨0, F.width_pos x.length⟩ (θ 0) : Matrix _ _ ℂ)ᴴ *
              firstZObs (F.width x.length) (F.width_pos x.length) *
              (rzMatrix (F.width x.length) ⟨0, F.width_pos x.length⟩ (θ 0) : Matrix _ _ ℂ)) *
            (U.blocks 0 : Matrix _ _ ℂ) := by simp [Matrix.mul_assoc]
      _ = _ := by rw [rzMatrix_conj_firstZObs (F.width_pos x.length) (θ 0)]
  rw [hconj]
  have h := trace_zeroStateDensity_heisenberg_firstZObs (F.width_pos x.length) (U.blocks 0)
  rw [h]
  change 1 - 2 * Cslib.Quantum.measureProb
      (Cslib.Quantum.unitaryEquiv
        (Cslib.Quantum.Circuit.ofCodes (F.width x.length)
          (inputPrepGates x ++ F.gates x.length)).matrix
        (Cslib.Quantum.ket (fun _ => false)))
      (Cslib.Quantum.accepting (F.width x.length)) =
    1 - 2 * F.acceptProb x
  rw [unitaryEquiv_bqpBlock_ket_zero F x]
  rfl

theorem dse_bqpToLowDSEDesc0 (F : Cslib.Quantum.UniformCircuitFamily) (x : List Bool) :
    dse 1 (unifBoxMeasure 0)
      ((bqpToLowDSEDesc0 F x).toParamCircuit (bqpToLowDSEDesc0_wellFormed F x))
      (zeroStateDensity (F.width x.length))
      (firstZObs (F.width x.length) (F.width_pos x.length)) = 0 :=
  dse_eq_zero_of_zero_rotations zero_lt_one _ _ _ _

theorem dse_bqpToLowDSEDesc1 (F : Cslib.Quantum.UniformCircuitFamily) (x : List Bool) :
    dse 1 (unifBoxMeasure 1)
      ((bqpToLowDSEDesc1 F x).toParamCircuit (bqpToLowDSEDesc1_wellFormed F x))
      (zeroStateDensity (F.width x.length))
      (firstZObs (F.width x.length) (F.width_pos x.length)) = 0 := by
  let U : ParamCircuit (F.width x.length) 1 :=
    (bqpToLowDSEDesc1 F x).toParamCircuit (bqpToLowDSEDesc1_wellFormed F x)
  let N := F.width x.length
  let hN := F.width_pos x.length
  let ρ₀ := zeroStateDensity N
  let O := firstZObs N hN
  have hheis_const : ∀ θ : Fin 1 → ℝ,
      heisenbergObs U O θ =
        (U.blocks 0 : Matrix _ _ ℂ)ᴴ * O * (U.blocks 0 : Matrix _ _ ℂ) := fun θ => by
    have htail_one : U.tail.eval (fun j => θ j.succ) = 1 := by
      rw [ParamCircuit.eval_zero, ParamCircuit.tail_blocks]
      simp [U, InterleavedCircuitDesc.toParamCircuit, bqpToLowDSEDesc1]
    have hev : U.eval θ = rzMatrix N ⟨0, hN⟩ (θ 0) * U.blocks 0 := by
      rw [ParamCircuit.eval_succ, htail_one, one_mul]; rfl
    rw [heisenbergObs_eq, hev, Submonoid.coe_mul, Matrix.conjTranspose_mul]
    calc
      (U.blocks 0 : Matrix _ _ ℂ)ᴴ * (rzMatrix N ⟨0, hN⟩ (θ 0) : Matrix _ _ ℂ)ᴴ * O *
          ((rzMatrix N ⟨0, hN⟩ (θ 0) : Matrix _ _ ℂ) * (U.blocks 0 : Matrix _ _ ℂ))
        = (U.blocks 0 : Matrix _ _ ℂ)ᴴ *
            ((rzMatrix N ⟨0, hN⟩ (θ 0) : Matrix _ _ ℂ)ᴴ * O *
              (rzMatrix N ⟨0, hN⟩ (θ 0) : Matrix _ _ ℂ)) *
            (U.blocks 0 : Matrix _ _ ℂ) := by simp [Matrix.mul_assoc]
      _ = _ := by rw [rzMatrix_conj_firstZObs hN (θ 0)]
  have hme_zero : ∀ V : Matrix.unitaryGroup (Fin N → Bool) ℂ,
      modeEntropy 1 (unifBoxMeasure 1) (U.precompose V) ρ₀ O = 0 := by
    intro V
    rw [modeEntropy_eq]
    let w : FreqVec 1 → ℝ := modeWeight (unifBoxMeasure 1) (U.precompose V) ρ₀ O
    let cVal : ℝ := targetFn (U.precompose V) ρ₀ O (fun _ => 0)
    have hf_const : ∀ θ : Fin 1 → ℝ, targetFn (U.precompose V) ρ₀ O θ = cVal := fun θ => by
      dsimp only [cVal]
      rw [targetFn_eq, targetFn_eq, heisenbergObs_precompose, heisenbergObs_precompose,
        hheis_const θ, hheis_const (fun _ => 0)]
    let c0 : FreqVec 1 → ℝ := fun ω => if ω = (fun _ => .zero) then cVal else 0
    have hdiff0 : ∀ θ : Fin 1 → ℝ,
        ∑ ω : FreqVec 1, (modeCoeff (U.precompose V) ρ₀ O ω - c0 ω) * trigBasis ω θ = 0 := by
      intro θ
      have h1 : ∑ ω : FreqVec 1, modeCoeff (U.precompose V) ρ₀ O ω * trigBasis ω θ = cVal := by
        rw [← targetFn_eq_sum_modeCoeff, hf_const θ]
      have h2 : ∑ ω : FreqVec 1, c0 ω * trigBasis ω θ = cVal := by
        rw [Finset.sum_eq_single (fun _ : Fin 1 => FreqMode.zero)]
        · simp [c0, trigBasis_eq]
        · intro ω _ hne; simp [c0, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      calc
        ∑ ω : FreqVec 1, (modeCoeff (U.precompose V) ρ₀ O ω - c0 ω) * trigBasis ω θ
          = (∑ ω : FreqVec 1, modeCoeff (U.precompose V) ρ₀ O ω * trigBasis ω θ) -
              ∑ ω : FreqVec 1, c0 ω * trigBasis ω θ := by
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun ω _ => by ring
        _ = cVal - cVal := by rw [h1, h2]
        _ = 0 := sub_self _
    have hparseval0 :
        ∑ ω : FreqVec 1, (2 : ℝ)⁻¹ ^ hammingWeight ω *
          (modeCoeff (U.precompose V) ρ₀ O ω - c0 ω) ^ 2 = 0 := by
      rw [← parseval_trigPoly]
      simp [hdiff0]
    have hw_off : ∀ ω : FreqVec 1, ω ≠ (fun _ => .zero) → w ω = 0 := fun ω hne => by
      have hterm0 : (2 : ℝ)⁻¹ ^ hammingWeight ω *
          (modeCoeff (U.precompose V) ρ₀ O ω - c0 ω) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).mp
          hparseval0 ω (Finset.mem_univ _)
      have hsq0 : (modeCoeff (U.precompose V) ρ₀ O ω - c0 ω) ^ 2 = 0 :=
        (mul_eq_zero.mp hterm0).resolve_left (by positivity)
      have hmc0 : modeCoeff (U.precompose V) ρ₀ O ω = 0 := by
        have := sq_eq_zero_iff.mp hsq0
        simp only [c0, hne, ↓reduceIte, sub_zero] at this
        exact this
      dsimp only [w]
      rw [modeWeight_unif, hmc0]
      simp
    by_cases h0 : w (fun _ => .zero) = 0
    · have hall0 : ∀ ω, w ω = 0 := fun ω => by
        by_cases hω : ω = fun _ => .zero
        · rw [hω, h0]
        · exact hw_off ω hω
      have hsum0 : ∑ ω : FreqVec 1, w ω = 0 := Finset.sum_eq_zero fun ω _ => hall0 ω
      exact renyiEntropy_eq_zero_of_sum_le_zero 1 hsum0.le
    · have hpos : 0 < w (fun _ => .zero) :=
        lt_of_le_of_ne (modeWeight_nonneg _ _ _ _ _) (Ne.symm h0)
      have hwt_eq : w = fun ω =>
          if ω ∈ ({(fun _ : Fin 1 => FreqMode.zero)} : Finset (FreqVec 1)) then
            w (fun _ => .zero)
          else 0 := by
        funext ω
        by_cases hω : ω = fun _ => .zero
        · subst hω; simp
        · simp [hω, hw_off ω hω]
      change renyiEntropy 1 w = 0
      rw [hwt_eq, renyiEntropy_uniform_on zero_lt_one {(fun _ : Fin 1 => FreqMode.zero)}
        (Finset.singleton_nonempty _) hpos]
      simp
  rw [dse_eq_sSup_unitary]
  have hset : {r : ℝ | ∃ V : Matrix.unitaryGroup (Fin N → Bool) ℂ,
      r = modeEntropy 1 (unifBoxMeasure 1) (U.precompose V) ρ₀ O} = {0} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨V, hV⟩ => hV.trans (hme_zero V), fun hr => ⟨1, hr.trans (hme_zero 1).symm⟩⟩
  rw [hset, csSup_singleton]

/-! ### 5. Description-only randomized classical simulators and Theorem 3 -/

/-- A description-only randomized polynomial-time classical simulator for polynomial-depth
(`totalGates ≤ depthPoly(N)`), low-DSE ($\mathcal{M}^{(1)} \le c \log_2(N + 1)$) quantum circuits
(Theorem 3, `coro:hardness_classical_simulat`, `main.tex` L342–346).

The simulator reads **only** the classical circuit description `D` and classical coin flips `r`
(zero quantum training data), and outputs an efficiently evaluable hypothesis `hyp D r` whose
sign at the zero parameter vector is computed in polynomial time by `evalNeg`. -/
structure ClassicalLowDSESimulator (depthPoly : Polynomial ℕ) where
  /-- Polynomial number of classical random bits as a function of `|enc D|`. -/
  coinPoly : Polynomial ℕ
  /-- Non-negative constant $c$ in the logarithmic DSE bound $c \log_2(N + 1)$. -/
  dseCoeff : ℝ
  dseCoeff_nonneg : 0 ≤ dseCoeff
  /-- Target risk tolerance $\epsilon < 1/9$ (sufficient to distinguish the $\pm 1/3$ BQP gap). -/
  riskTol : ℝ
  riskTol_nonneg : 0 ≤ riskTol
  riskTol_lt : riskTol < 1 / 9
  /-- Hypothesis produced from description `D` and random tape `r`. -/
  hyp : (D : InterleavedCircuitDesc) → List Bool → (Fin D.rotWires.length → ℝ) → ℝ
  /-- Polynomial-time sign evaluator for the output hypothesis at the origin. -/
  evalNeg : InterleavedCircuitDesc × List Bool → Bool
  computableInPolyTime_evalNeg :
    Turing.MultiTapeTM.ComputableInPolyTime evalNeg
      (Turing.MultiTapeTM.encPair encInterleavedCircuitDesc Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBool
  evalNeg_spec : ∀ D r, evalNeg (D, r) = true ↔ hyp D r (fun _ => 0) < 0
  /-- On every well-formed polynomial-depth low-DSE circuit, at least $2/3$ of random tapes
  yield a hypothesis with expected risk $\mathsf{R}(\hat{f}) \le \epsilon$. -/
  success_guarantee : ∀ (D : InterleavedCircuitDesc) (hD : D.WellFormed),
    D.totalGates ≤ depthPoly.eval D.width →
    dse 1 (unifBoxMeasure D.rotWires.length) (D.toParamCircuit hD)
      (zeroStateDensity D.width) (firstZObs D.width hD.1) ≤
      dseCoeff * Real.logb 2 (D.width + 1 : ℝ) →
    2 * 2 ^ coinPoly.eval (encInterleavedCircuitDesc D).length ≤
      3 * (Finset.univ.filter fun r :
            Fin (coinPoly.eval (encInterleavedCircuitDesc D).length) → Bool =>
          expectedRisk (unifBoxMeasure D.rotWires.length)
            (targetFn (D.toParamCircuit hD) (zeroStateDensity D.width) (firstZObs D.width hD.1))
            (hyp D (List.ofFn r)) ≤ riskTol).card

/-- A description-only randomized polynomial-time classical simulator guaranteed **only** on
genuinely continuous parameterized circuits ($d \ge 1$) that outputs trigonometric hypotheses
(matching the Eq. (7) surrogate family) whose average $\frac{1}{2}(\hat{f}(0) + \hat{f}(\pi))$
has efficiently evaluable sign. -/
structure TrigLowDSESimulator (depthPoly : Polynomial ℕ) where
  /-- Polynomial number of classical random bits as a function of `|enc D|`. -/
  coinPoly : Polynomial ℕ
  /-- Non-negative constant $c$ in the logarithmic DSE bound $c \log_2(N + 1)$. -/
  dseCoeff : ℝ
  dseCoeff_nonneg : 0 ≤ dseCoeff
  /-- Target risk tolerance $\epsilon < 1/9$. -/
  riskTol : ℝ
  riskTol_nonneg : 0 ≤ riskTol
  riskTol_lt : riskTol < 1 / 9
  /-- Trigonometric expansion coefficients of the output hypothesis. -/
  coeff : (D : InterleavedCircuitDesc) → List Bool → FreqVec D.rotWires.length → ℝ
  /-- Polynomial-time evaluator for the sign of the two-point average
  $\frac{1}{2}(\hat{f}(\mathbf{0}) + \hat{f}(\boldsymbol{\pi}))$. -/
  evalAvgNeg : InterleavedCircuitDesc × List Bool → Bool
  computableInPolyTime_evalAvgNeg :
    Turing.MultiTapeTM.ComputableInPolyTime evalAvgNeg
      (Turing.MultiTapeTM.encPair encInterleavedCircuitDesc Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBool
  evalAvgNeg_spec : ∀ D r,
    evalAvgNeg (D, r) = true ↔
      ((∑ ω : FreqVec D.rotWires.length, coeff D r ω * trigBasis ω (fun _ => 0)) +
       (∑ ω : FreqVec D.rotWires.length, coeff D r ω * trigBasis ω (fun _ => Real.pi))) / 2 < 0
  /-- On every well-formed continuous ($d \ge 1$) polynomial-depth low-DSE circuit, at least $2/3$
  of random tapes yield a trigonometric hypothesis with $\mathsf{R}(\hat{f}) \le \epsilon$. -/
  success_guarantee : ∀ (D : InterleavedCircuitDesc) (hD : D.WellFormed),
    1 ≤ D.rotWires.length →
    D.totalGates ≤ depthPoly.eval D.width →
    dse 1 (unifBoxMeasure D.rotWires.length) (D.toParamCircuit hD)
      (zeroStateDensity D.width) (firstZObs D.width hD.1) ≤
      dseCoeff * Real.logb 2 (D.width + 1 : ℝ) →
    2 * 2 ^ coinPoly.eval (encInterleavedCircuitDesc D).length ≤
      3 * (Finset.univ.filter fun r :
            Fin (coinPoly.eval (encInterleavedCircuitDesc D).length) → Bool =>
          expectedRisk (unifBoxMeasure D.rotWires.length)
            (targetFn (D.toParamCircuit hD) (zeroStateDensity D.width) (firstZObs D.width hD.1))
            (fun x => ∑ ω : FreqVec D.rotWires.length, coeff D (List.ofFn r) ω * trigBasis ω x) ≤
          riskTol).card

/-- Auxiliary padding lemma: extending a verifier's random string from length `m` to `M ≥ m` by
ignoring the trailing `M - m` bits multiplies `acceptCount` by `2^(M - m)`. -/
private theorem acceptCount_take_pad {α : Type} (V0 : α × List Bool → Bool) (a : α)
    {m M : ℕ} (hmM : m ≤ M) :
    Cslib.Complexity.acceptCount (fun p => V0 (p.1, p.2.take m)) a M =
      2 ^ (M - m) * Cslib.Complexity.acceptCount V0 a m := by
  have hsplit : M = m + (M - m) := (Nat.add_sub_cancel' hmM).symm
  conv_lhs => rw [hsplit]
  rw [Cslib.Complexity.acceptCount_add]
  have hterm : ∀ u : Fin m → Bool,
      Cslib.Complexity.acceptCount
        (fun x => V0 (x.1, (List.ofFn u ++ x.2).take m)) a (M - m) =
        if V0 (a, List.ofFn u) = true then 2 ^ (M - m) else 0 := fun u => by
    have hcongr : ∀ w : List Bool,
        V0 (a, (List.ofFn u ++ w).take m) = V0 (a, List.ofFn u) := fun w => by
      have hlen : (List.ofFn u).length = m := List.length_ofFn
      rw [List.take_append_of_le_length hlen.ge, List.take_of_length_le hlen.le]
    rw [Cslib.Complexity.acceptCount_congr (W := fun _ => V0 (a, List.ofFn u)) hcongr]
    cases hv : V0 (a, List.ofFn u)
    · simp
    · simp
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
  rfl

/-- **Theorem 3** (`coro:hardness_classical_simulat`, `main.tex` L342–346):
If for every polynomial depth bound there exists a description-only randomized polynomial-time
classical simulator achieving expected risk $\mathsf{R}(\hat{f}) \le \epsilon < 1/9$ on
polynomial-depth circuits with $\mathcal{M}^{(1)}[O(\bx; U)] \le \mathcal{O}(\log N)$, then
$\mathsf{BQP} \subseteq \mathsf{BPP}$. -/
theorem theorem_hardness_classical_simulation
    (hsim : ∀ depthPoly : Polynomial ℕ, Nonempty (ClassicalLowDSESimulator depthPoly))
    {α : Type} (enc : α ↪ List Bool) :
    Cslib.Complexity.BQP enc ⊆ Cslib.Complexity.BPP enc := by
  intro A hA
  obtain ⟨F, hF⟩ := Cslib.Complexity.mem_BQP.mp hA
  obtain ⟨depthPoly, hdepth⟩ := exists_depthPoly_bqpToLowDSEDesc0 F
  obtain ⟨sim⟩ := hsim depthPoly
  let descOf : α → InterleavedCircuitDesc := fun a => bqpToLowDSEDesc0 F (enc a)
  have hdesc_poly : Turing.MultiTapeTM.ComputableInPolyTime descOf enc encInterleavedCircuitDesc :=
    (computableInPolyTime_bqpToLowDSEDesc0 F).comp
      (Turing.MultiTapeTM.ComputableInPolyTime.of_eq fun _ => rfl)
  obtain ⟨lenPoly, hlenPoly⟩ := hdesc_poly.polyBounded_length.exists_polynomial
  let p : Polynomial ℕ := sim.coinPoly.comp lenPoly
  let mOf : α → ℕ := fun a => sim.coinPoly.eval (encInterleavedCircuitDesc (descOf a)).length
  let V : α × List Bool → Bool := fun ar => sim.evalNeg (descOf ar.1, ar.2.take (mOf ar.1))
  rw [Cslib.Complexity.mem_BPP]
  refine ⟨p, V, ?_, ?_⟩
  · -- Polynomial-time computability of the BPP verifier `V`
    open Turing.MultiTapeTM in
    have hdesc_fst : ComputableInPolyTime (fun ar : α × List Bool => descOf ar.1)
        (encPair enc encBits) encInterleavedCircuitDesc :=
      hdesc_poly.comp (ComputableInPolyTime.fst enc encBits)
    have hmOf_poly : ComputableInPolyTime (fun ar : α × List Bool => mOf ar.1)
        (encPair enc encBits) encUnary :=
      (ComputableInPolyTime.unary_eval sim.coinPoly).comp
        ((ComputableInPolyTime.encoding_length encInterleavedCircuitDesc).comp hdesc_fst)
    have htake : ComputableInPolyTime (fun ar : α × List Bool => ar.2.take (mOf ar.1))
        (encPair enc encBits) encBits :=
      ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.snd enc encBits) hmOf_poly
    exact sim.computableInPolyTime_evalNeg.comp (hdesc_fst.prod htake)
  · -- Bounded-error decision of `A`
    intro a
    let D := descOf a
    have hD : D.WellFormed := bqpToLowDSEDesc0_wellFormed F (enc a)
    have hm_le : mOf a ≤ p.eval (enc a).length := by
      dsimp only [mOf, p]
      rw [Polynomial.eval_comp]
      exact polynomial_eval_mono_nat sim.coinPoly (hlenPoly a)
    have hdse_le :
        dse 1 (unifBoxMeasure D.rotWires.length) (D.toParamCircuit hD)
          (zeroStateDensity D.width) (firstZObs D.width hD.1) ≤
          sim.dseCoeff * Real.logb 2 (D.width + 1 : ℝ) := by
      have hdse0 : dse 1 (unifBoxMeasure D.rotWires.length) (D.toParamCircuit hD)
          (zeroStateDensity D.width) (firstZObs D.width hD.1) = 0 :=
        dse_bqpToLowDSEDesc0 F (enc a)
      rw [hdse0]
      have hlog_nn : 0 ≤ Real.logb 2 (D.width + 1 : ℝ) :=
        Real.logb_nonneg one_lt_two
          (by linarith [show (0 : ℝ) ≤ (D.width : ℝ) from Nat.cast_nonneg _])
      exact mul_nonneg sim.dseCoeff_nonneg hlog_nn
    have hgood := sim.success_guarantee D hD (hdepth (enc a)) hdse_le
    let goodSet : Finset (Fin (mOf a) → Bool) :=
      Finset.univ.filter fun r : Fin (mOf a) → Bool =>
        expectedRisk (unifBoxMeasure D.rotWires.length)
          (targetFn (D.toParamCircuit hD) (zeroStateDensity D.width) (firstZObs D.width hD.1))
          (sim.hyp D (List.ofFn r)) ≤ sim.riskTol
    have hgood_diff : ∀ r ∈ goodSet,
        |sim.hyp D (List.ofFn r) (fun _ => 0) - (1 - 2 * F.acceptProb (enc a))| < 1 / 3 := by
      intro r hr
      have hrisk : expectedRisk (unifBoxMeasure 0)
          (targetFn (D.toParamCircuit hD) (zeroStateDensity D.width) (firstZObs D.width hD.1))
          (sim.hyp D (List.ofFn r)) ≤ sim.riskTol := (Finset.mem_filter.mp hr).2
      have huniq : ∀ x : Fin 0 → ℝ, x = (fun _ => 0) := fun x => funext fun i => Fin.elim0 i
      have hrisk_eq : expectedRisk (unifBoxMeasure 0)
          (targetFn (D.toParamCircuit hD) (zeroStateDensity D.width) (firstZObs D.width hD.1))
          (sim.hyp D (List.ofFn r)) =
          (sim.hyp D (List.ofFn r) (fun _ => 0) - (1 - 2 * F.acceptProb (enc a))) ^ 2 := by
        rw [expectedRisk_eq]
        have hconst : (fun x : Fin 0 → ℝ =>
            (sim.hyp D (List.ofFn r) x -
              targetFn (D.toParamCircuit hD) (zeroStateDensity D.width)
                (firstZObs D.width hD.1) x) ^ 2) =
            fun _ =>
              (sim.hyp D (List.ofFn r) (fun _ => 0) - (1 - 2 * F.acceptProb (enc a))) ^ 2 := by
          funext x
          rw [huniq x, targetFn_bqpToLowDSEDesc0 F (enc a) (fun _ => 0)]
          rfl
        rw [hconst, integral_const, probReal_univ, one_smul]
      rw [hrisk_eq] at hrisk
      have hlt : (sim.hyp D (List.ofFn r) (fun _ => 0) - (1 - 2 * F.acceptProb (enc a))) ^ 2 <
          (1 / 3 : ℝ) ^ 2 := by
        linarith [sim.riskTol_lt]
      rw [← sq_abs] at hlt
      nlinarith [abs_nonneg (sim.hyp D (List.ofFn r) (fun _ => 0) - (1 - 2 * F.acceptProb (enc a)))]
    have hpad := acceptCount_take_pad (fun p : α × List Bool => sim.evalNeg (descOf p.1, p.2)) a
      hm_le
    have hpow : 2 ^ p.eval (enc a).length = 2 ^ (p.eval (enc a).length - mOf a) * 2 ^ mOf a := by
      rw [← pow_add, Nat.sub_add_cancel hm_le]
    constructor
    · intro ha
      have hacc_ge : (2 : ℝ) / 3 ≤ F.acceptProb (enc a) := (hF a).1 ha
      have hsub : goodSet ⊆ Finset.univ.filter (fun r : Fin (mOf a) → Bool =>
          sim.evalNeg (D, List.ofFn r) = true) := by
        intro r hr
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (sim.evalNeg_spec D (List.ofFn r)).mpr ?_⟩
        have hd := (abs_lt.mp (hgood_diff r hr)).2
        linarith
      have hcard_le : goodSet.card ≤
          Cslib.Complexity.acceptCount (fun p : α × List Bool => sim.evalNeg (descOf p.1, p.2))
            a (mOf a) :=
        Finset.card_le_card hsub
      rw [Cslib.Complexity.boundedErrorAt_true_iff]
      rw [show Cslib.Complexity.acceptCount V a (p.eval (enc a).length) =
          2 ^ (p.eval (enc a).length - mOf a) *
            Cslib.Complexity.acceptCount (fun p : α × List Bool => sim.evalNeg (descOf p.1, p.2))
              a (mOf a) from hpad, hpow]
      have h1 : 2 * 2 ^ mOf a ≤ 3 * goodSet.card := hgood
      have h2 : 2 * 2 ^ mOf a ≤
          3 * Cslib.Complexity.acceptCount (fun p : α × List Bool => sim.evalNeg (descOf p.1, p.2))
            a (mOf a) := h1.trans (Nat.mul_le_mul_left 3 hcard_le)
      calc
        2 * (2 ^ (p.eval (enc a).length - mOf a) * 2 ^ mOf a)
          = 2 ^ (p.eval (enc a).length - mOf a) * (2 * 2 ^ mOf a) := by ring
        _ ≤ 2 ^ (p.eval (enc a).length - mOf a) *
              (3 * Cslib.Complexity.acceptCount
                (fun p : α × List Bool => sim.evalNeg (descOf p.1, p.2)) a (mOf a)) :=
            Nat.mul_le_mul_left _ h2
        _ = 3 * (2 ^ (p.eval (enc a).length - mOf a) *
              Cslib.Complexity.acceptCount
                (fun p : α × List Bool => sim.evalNeg (descOf p.1, p.2)) a (mOf a)) := by ring
    · intro ha
      have hacc_le : F.acceptProb (enc a) ≤ 1 / 3 := (hF a).2 ha
      have hsub : goodSet ⊆ Finset.univ.filter (fun r : Fin (mOf a) → Bool =>
          sim.evalNeg (D, List.ofFn r) = false) := by
        intro r hr
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra hne
        have htrue : sim.evalNeg (D, List.ofFn r) = true := by
          cases hb : sim.evalNeg (D, List.ofFn r) <;> simp_all
        have hlt := (sim.evalNeg_spec D (List.ofFn r)).mp htrue
        have hd := (abs_lt.mp (hgood_diff r hr)).1
        linarith
      have hcard_le : goodSet.card ≤
          (Finset.univ.filter fun r : Fin (mOf a) → Bool =>
            sim.evalNeg (D, List.ofFn r) = false).card :=
        Finset.card_le_card hsub
      have htot := Cslib.Complexity.acceptCount_add_card_filter_eq_false
        (V := fun p : α × List Bool => sim.evalNeg (descOf p.1, p.2)) (a := a) (n := mOf a)
      change Cslib.Complexity.acceptCount
          (fun p : α × List Bool => sim.evalNeg (descOf p.1, p.2)) a (mOf a) +
        (Finset.univ.filter fun r : Fin (mOf a) → Bool =>
          sim.evalNeg (D, List.ofFn r) = false).card = 2 ^ mOf a at htot
      have hbase : 3 * Cslib.Complexity.acceptCount
          (fun p : α × List Bool => sim.evalNeg (descOf p.1, p.2)) a (mOf a) ≤ 2 ^ mOf a := by
        have h1 : 2 * 2 ^ mOf a ≤ 3 * goodSet.card := hgood
        omega
      rw [Cslib.Complexity.boundedErrorAt_false_iff]
      rw [show Cslib.Complexity.acceptCount V a (p.eval (enc a).length) =
          2 ^ (p.eval (enc a).length - mOf a) *
            Cslib.Complexity.acceptCount (fun p : α × List Bool => sim.evalNeg (descOf p.1, p.2))
              a (mOf a) from hpad, hpow]
      calc
        3 * (2 ^ (p.eval (enc a).length - mOf a) *
            Cslib.Complexity.acceptCount
              (fun p : α × List Bool => sim.evalNeg (descOf p.1, p.2)) a (mOf a))
          = 2 ^ (p.eval (enc a).length - mOf a) *
              (3 * Cslib.Complexity.acceptCount
                (fun p : α × List Bool => sim.evalNeg (descOf p.1, p.2)) a (mOf a)) := by ring
        _ ≤ 2 ^ (p.eval (enc a).length - mOf a) * 2 ^ mOf a := Nat.mul_le_mul_left _ hbase

/-- **Theorem 3 (Continuous $d \ge 1$ Trigonometric Surrogate Variant)**
(`coro:hardness_classical_simulat`, `main.tex` L342–346):
Even if a description-only randomized polynomial-time classical simulator is only guaranteed on
genuinely continuous parameterized circuits ($d \ge 1$, domain $[-\pi, \pi]^d$) with
$\mathcal{M}^{(1)} \le \mathcal{O}(\log N)$ and outputs trigonometric hypotheses, its existence
still implies $\mathsf{BQP} \subseteq \mathsf{BPP}$. -/
theorem theorem_hardness_classical_simulation_continuous
    (hsim : ∀ depthPoly : Polynomial ℕ, Nonempty (TrigLowDSESimulator depthPoly))
    {α : Type} (enc : α ↪ List Bool) :
    Cslib.Complexity.BQP enc ⊆ Cslib.Complexity.BPP enc := by
  intro A hA
  obtain ⟨F, hF⟩ := Cslib.Complexity.mem_BQP.mp hA
  obtain ⟨depthPoly, hdepth⟩ := exists_depthPoly_bqpToLowDSEDesc1 F
  obtain ⟨sim⟩ := hsim depthPoly
  let descOf : α → InterleavedCircuitDesc := fun a => bqpToLowDSEDesc1 F (enc a)
  have hdesc_poly : Turing.MultiTapeTM.ComputableInPolyTime descOf enc encInterleavedCircuitDesc :=
    (computableInPolyTime_bqpToLowDSEDesc1 F).comp
      (Turing.MultiTapeTM.ComputableInPolyTime.of_eq fun _ => rfl)
  obtain ⟨lenPoly, hlenPoly⟩ := hdesc_poly.polyBounded_length.exists_polynomial
  let p : Polynomial ℕ := sim.coinPoly.comp lenPoly
  let mOf : α → ℕ := fun a => sim.coinPoly.eval (encInterleavedCircuitDesc (descOf a)).length
  let V : α × List Bool → Bool := fun ar => sim.evalAvgNeg (descOf ar.1, ar.2.take (mOf ar.1))
  rw [Cslib.Complexity.mem_BPP]
  refine ⟨p, V, ?_, ?_⟩
  · open Turing.MultiTapeTM in
    have hdesc_fst : ComputableInPolyTime (fun ar : α × List Bool => descOf ar.1)
        (encPair enc encBits) encInterleavedCircuitDesc :=
      hdesc_poly.comp (ComputableInPolyTime.fst enc encBits)
    have hmOf_poly : ComputableInPolyTime (fun ar : α × List Bool => mOf ar.1)
        (encPair enc encBits) encUnary :=
      (ComputableInPolyTime.unary_eval sim.coinPoly).comp
        ((ComputableInPolyTime.encoding_length encInterleavedCircuitDesc).comp hdesc_fst)
    have htake : ComputableInPolyTime (fun ar : α × List Bool => ar.2.take (mOf ar.1))
        (encPair enc encBits) encBits :=
      ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.snd enc encBits) hmOf_poly
    exact sim.computableInPolyTime_evalAvgNeg.comp (hdesc_fst.prod htake)
  · intro a
    let D := descOf a
    have hD : D.WellFormed := bqpToLowDSEDesc1_wellFormed F (enc a)
    have hm_le : mOf a ≤ p.eval (enc a).length := by
      dsimp only [mOf, p]
      rw [Polynomial.eval_comp]
      exact polynomial_eval_mono_nat sim.coinPoly (hlenPoly a)
    have hdse_le :
        dse 1 (unifBoxMeasure D.rotWires.length) (D.toParamCircuit hD)
          (zeroStateDensity D.width) (firstZObs D.width hD.1) ≤
          sim.dseCoeff * Real.logb 2 (D.width + 1 : ℝ) := by
      have hdse0 : dse 1 (unifBoxMeasure D.rotWires.length) (D.toParamCircuit hD)
          (zeroStateDensity D.width) (firstZObs D.width hD.1) = 0 :=
        dse_bqpToLowDSEDesc1 F (enc a)
      rw [hdse0]
      have hlog_nn : 0 ≤ Real.logb 2 (D.width + 1 : ℝ) :=
        Real.logb_nonneg one_lt_two
          (by linarith [show (0 : ℝ) ≤ (D.width : ℝ) from Nat.cast_nonneg _])
      exact mul_nonneg sim.dseCoeff_nonneg hlog_nn
    have hgood := sim.success_guarantee D hD le_rfl (hdepth (enc a)) hdse_le
    let goodSet : Finset (Fin (mOf a) → Bool) :=
      Finset.univ.filter fun r : Fin (mOf a) → Bool =>
        expectedRisk (unifBoxMeasure D.rotWires.length)
          (targetFn (D.toParamCircuit hD) (zeroStateDensity D.width) (firstZObs D.width hD.1))
          (fun x => ∑ ω : FreqVec D.rotWires.length,
            sim.coeff D (List.ofFn r) ω * trigBasis ω x) ≤ sim.riskTol
    -- For d = 1, the average of a trig polynomial at 0 and π extracts the constant mode ω = 0
    have havg_eq : ∀ (r : List Bool),
        ((∑ ω : FreqVec D.rotWires.length, sim.coeff D r ω * trigBasis ω (fun _ => 0)) +
         (∑ ω : FreqVec D.rotWires.length, sim.coeff D r ω * trigBasis ω (fun _ => Real.pi))) / 2 =
        sim.coeff D r (fun _ => .zero) := fun r => by
      change ((∑ ω : FreqVec 1, sim.coeff D r ω * trigBasis ω (fun _ => 0)) +
         (∑ ω : FreqVec 1, sim.coeff D r ω * trigBasis ω (fun _ => Real.pi))) / 2 =
        sim.coeff D r (fun _ => .zero)
      rw [← Finset.sum_add_distrib]
      have hsum :
          ∑ ω : FreqVec 1,
            (sim.coeff D r ω * trigBasis ω (fun _ => 0) +
              sim.coeff D r ω * trigBasis ω (fun _ => Real.pi)) =
          2 * sim.coeff D r (fun _ => .zero) := by
        rw [Finset.sum_eq_single (fun _ : Fin 1 => FreqMode.zero)]
        · have h0 : trigBasis (fun _ : Fin 1 => FreqMode.zero) (fun _ => 0) = 1 := by
            simp [trigBasis_eq]
          have hpi : trigBasis (fun _ : Fin 1 => FreqMode.zero) (fun _ => Real.pi) = 1 := by
            simp [trigBasis_eq]
          rw [h0, hpi, mul_one, two_mul]
          rfl
        · intro ω _ hne
          have hω0 : ω 0 ≠ .zero := fun h0 => hne (funext fun i => by rw [Fin.eq_zero i]; exact h0)
          cases hω : ω 0
          · exact absurd hω hω0
          · simp [trigBasis_eq, hω, Real.cos_zero, Real.cos_pi]
          · simp [trigBasis_eq, hω, Real.sin_zero, Real.sin_pi]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum]
      ring
    have hgood_diff : ∀ r ∈ goodSet,
        |sim.coeff D (List.ofFn r) (fun _ => .zero) - (1 - 2 * F.acceptProb (enc a))| < 1 / 3 := by
      intro r hr
      have hrisk : expectedRisk (unifBoxMeasure 1)
          (targetFn (D.toParamCircuit hD) (zeroStateDensity D.width) (firstZObs D.width hD.1))
          (fun x => ∑ ω : FreqVec 1, sim.coeff D (List.ofFn r) ω * trigBasis ω x) ≤ sim.riskTol :=
        (Finset.mem_filter.mp hr).2
      let c0 : FreqVec 1 → ℝ := fun ω =>
        if ω = (fun _ => .zero) then 1 - 2 * F.acceptProb (enc a) else 0
      have hf_eq : ∀ x : Fin 1 → ℝ,
          targetFn (D.toParamCircuit hD) (zeroStateDensity D.width) (firstZObs D.width hD.1) x =
            ∑ ω : FreqVec 1, c0 ω * trigBasis ω x := fun x => by
        rw [targetFn_bqpToLowDSEDesc1 F (enc a) x]
        rw [Finset.sum_eq_single (fun _ : Fin 1 => FreqMode.zero)]
        · simp [c0, trigBasis_eq]
        · intro ω _ hne; simp [c0, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hdiff_poly : ∀ x : Fin 1 → ℝ,
          (∑ ω : FreqVec 1, sim.coeff D (List.ofFn r) ω * trigBasis ω x) -
            targetFn (D.toParamCircuit hD) (zeroStateDensity D.width) (firstZObs D.width hD.1) x =
          ∑ ω : FreqVec 1, (sim.coeff D (List.ofFn r) ω - c0 ω) * trigBasis ω x := fun x => by
        rw [hf_eq x, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun ω _ => by ring
      rw [expectedRisk_eq] at hrisk
      simp_rw [hdiff_poly] at hrisk
      rw [parseval_trigPoly] at hrisk
      have hterm_le :
          (2 : ℝ)⁻¹ ^ hammingWeight (fun _ : Fin 1 => FreqMode.zero) *
            (sim.coeff D (List.ofFn r) (fun _ => .zero) - c0 (fun _ => .zero)) ^ 2 ≤
          ∑ ω : FreqVec 1,
            (2 : ℝ)⁻¹ ^ hammingWeight ω * (sim.coeff D (List.ofFn r) ω - c0 ω) ^ 2 :=
        Finset.single_le_sum (f := fun ω : FreqVec 1 =>
          (2 : ℝ)⁻¹ ^ hammingWeight ω * (sim.coeff D (List.ofFn r) ω - c0 ω) ^ 2)
          (fun _ _ => by positivity) (Finset.mem_univ (fun _ : Fin 1 => FreqMode.zero))
      have hhw0 : hammingWeight (fun _ : Fin 1 => FreqMode.zero) = 0 := by
        rw [hammingWeight_eq]; decide
      rw [hhw0, pow_zero, one_mul] at hterm_le
      simp only [c0, ↓reduceIte] at hterm_le
      have hlt : (sim.coeff D (List.ofFn r) (fun _ => .zero) -
          (1 - 2 * F.acceptProb (enc a))) ^ 2 < (1 / 3 : ℝ) ^ 2 := by
        linarith [hterm_le.trans hrisk, sim.riskTol_lt]
      rw [← sq_abs] at hlt
      nlinarith [abs_nonneg (sim.coeff D (List.ofFn r) (fun _ => .zero) -
        (1 - 2 * F.acceptProb (enc a)))]
    have hpad := acceptCount_take_pad
      (fun p : α × List Bool => sim.evalAvgNeg (descOf p.1, p.2)) a hm_le
    have hpow : 2 ^ p.eval (enc a).length = 2 ^ (p.eval (enc a).length - mOf a) * 2 ^ mOf a := by
      rw [← pow_add, Nat.sub_add_cancel hm_le]
    constructor
    · intro ha
      have hacc_ge : (2 : ℝ) / 3 ≤ F.acceptProb (enc a) := (hF a).1 ha
      have hsub : goodSet ⊆ Finset.univ.filter (fun r : Fin (mOf a) → Bool =>
          sim.evalAvgNeg (D, List.ofFn r) = true) := by
        intro r hr
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (sim.evalAvgNeg_spec D (List.ofFn r)).mpr ?_⟩
        rw [havg_eq (List.ofFn r)]
        have hd := (abs_lt.mp (hgood_diff r hr)).2
        linarith
      have hcard_le : goodSet.card ≤
          Cslib.Complexity.acceptCount
            (fun p : α × List Bool => sim.evalAvgNeg (descOf p.1, p.2)) a (mOf a) :=
        Finset.card_le_card hsub
      rw [Cslib.Complexity.boundedErrorAt_true_iff]
      rw [show Cslib.Complexity.acceptCount V a (p.eval (enc a).length) =
          2 ^ (p.eval (enc a).length - mOf a) *
            Cslib.Complexity.acceptCount
              (fun p : α × List Bool => sim.evalAvgNeg (descOf p.1, p.2)) a (mOf a) from hpad,
        hpow]
      have h2 : 2 * 2 ^ mOf a ≤
          3 * Cslib.Complexity.acceptCount
            (fun p : α × List Bool => sim.evalAvgNeg (descOf p.1, p.2)) a (mOf a) :=
        hgood.trans (Nat.mul_le_mul_left 3 hcard_le)
      calc
        2 * (2 ^ (p.eval (enc a).length - mOf a) * 2 ^ mOf a)
          = 2 ^ (p.eval (enc a).length - mOf a) * (2 * 2 ^ mOf a) := by ring
        _ ≤ 2 ^ (p.eval (enc a).length - mOf a) *
              (3 * Cslib.Complexity.acceptCount
                (fun p : α × List Bool => sim.evalAvgNeg (descOf p.1, p.2)) a (mOf a)) :=
            Nat.mul_le_mul_left _ h2
        _ = 3 * (2 ^ (p.eval (enc a).length - mOf a) *
              Cslib.Complexity.acceptCount
                (fun p : α × List Bool => sim.evalAvgNeg (descOf p.1, p.2)) a (mOf a)) := by ring
    · intro ha
      have hacc_le : F.acceptProb (enc a) ≤ 1 / 3 := (hF a).2 ha
      have hsub : goodSet ⊆ Finset.univ.filter (fun r : Fin (mOf a) → Bool =>
          sim.evalAvgNeg (D, List.ofFn r) = false) := by
        intro r hr
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra hne
        have htrue : sim.evalAvgNeg (D, List.ofFn r) = true := by
          cases hb : sim.evalAvgNeg (D, List.ofFn r) <;> simp_all
        have hlt := (sim.evalAvgNeg_spec D (List.ofFn r)).mp htrue
        rw [havg_eq (List.ofFn r)] at hlt
        have hd := (abs_lt.mp (hgood_diff r hr)).1
        linarith
      have hcard_le : goodSet.card ≤
          (Finset.univ.filter fun r : Fin (mOf a) → Bool =>
            sim.evalAvgNeg (D, List.ofFn r) = false).card :=
        Finset.card_le_card hsub
      have htot := Cslib.Complexity.acceptCount_add_card_filter_eq_false
        (V := fun p : α × List Bool => sim.evalAvgNeg (descOf p.1, p.2)) (a := a) (n := mOf a)
      change Cslib.Complexity.acceptCount
          (fun p : α × List Bool => sim.evalAvgNeg (descOf p.1, p.2)) a (mOf a) +
        (Finset.univ.filter fun r : Fin (mOf a) → Bool =>
          sim.evalAvgNeg (D, List.ofFn r) = false).card = 2 ^ mOf a at htot
      have hbase : 3 * Cslib.Complexity.acceptCount
          (fun p : α × List Bool => sim.evalAvgNeg (descOf p.1, p.2)) a (mOf a) ≤ 2 ^ mOf a := by
        have h1 : 2 * 2 ^ mOf a ≤ 3 * goodSet.card := hgood
        omega
      rw [Cslib.Complexity.boundedErrorAt_false_iff]
      rw [show Cslib.Complexity.acceptCount V a (p.eval (enc a).length) =
          2 ^ (p.eval (enc a).length - mOf a) *
            Cslib.Complexity.acceptCount
              (fun p : α × List Bool => sim.evalAvgNeg (descOf p.1, p.2)) a (mOf a) from hpad,
        hpow]
      calc
        3 * (2 ^ (p.eval (enc a).length - mOf a) *
            Cslib.Complexity.acceptCount
              (fun p : α × List Bool => sim.evalAvgNeg (descOf p.1, p.2)) a (mOf a))
          = 2 ^ (p.eval (enc a).length - mOf a) *
              (3 * Cslib.Complexity.acceptCount
                (fun p : α × List Bool => sim.evalAvgNeg (descOf p.1, p.2)) a (mOf a)) := by ring
        _ ≤ 2 ^ (p.eval (enc a).length - mOf a) * 2 ^ mOf a := Nat.mul_le_mul_left _ hbase

/-! ### 6. Lipschitz regularity of Eq. (7) surrogates and non-degenerate witness -/

private theorem abs_trigFactor_sub_le (m : FreqMode) (a b : ℝ) :
    |trigFactor m a - trigFactor m b| ≤ |a - b| := by
  cases m
  · simp
  · simpa using Real.abs_cos_sub_cos_le a b
  · simpa using Real.abs_sin_sub_sin_le a b

private theorem abs_prod_trigFactor_le_one {d : ℕ} (ω : FreqVec d) (x : Fin d → ℝ)
    (s : Finset (Fin d)) : |∏ j ∈ s, trigFactor (ω j) (x j)| ≤ 1 := by
  rw [Finset.abs_prod]
  induction s using Finset.cons_induction with
  | empty => simp
  | cons b t hb iht =>
    rw [Finset.prod_cons]
    calc
      |trigFactor (ω b) (x b)| * ∏ j ∈ t, |trigFactor (ω j) (x j)|
        ≤ 1 * 1 := mul_le_mul (abs_trigFactor_le_one _ _) iht
          (Finset.prod_nonneg fun _ _ => abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1

private theorem abs_trigBasis_sub_le {d : ℕ} (ω : FreqVec d) (x y : Fin d → ℝ) :
    |trigBasis ω x - trigBasis ω y| ≤ ∑ j : Fin d, |x j - y j| := by
  rw [trigBasis_eq, trigBasis_eq]
  have haux : ∀ s : Finset (Fin d),
      |∏ j ∈ s, trigFactor (ω j) (x j) - ∏ j ∈ s, trigFactor (ω j) (y j)| ≤
        ∑ j ∈ s, |x j - y j| := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons, Finset.sum_cons]
      have hdecomp :
          trigFactor (ω a) (x a) * (∏ j ∈ s, trigFactor (ω j) (x j)) -
            trigFactor (ω a) (y a) * (∏ j ∈ s, trigFactor (ω j) (y j)) =
          (trigFactor (ω a) (x a) - trigFactor (ω a) (y a)) *
              (∏ j ∈ s, trigFactor (ω j) (x j)) +
            trigFactor (ω a) (y a) *
              ((∏ j ∈ s, trigFactor (ω j) (x j)) - (∏ j ∈ s, trigFactor (ω j) (y j))) := by ring
      have hprod_le1 : |∏ j ∈ s, trigFactor (ω j) (x j)| ≤ 1 :=
        abs_prod_trigFactor_le_one ω x s
      rw [hdecomp]
      calc
        |(trigFactor (ω a) (x a) - trigFactor (ω a) (y a)) *
              (∏ j ∈ s, trigFactor (ω j) (x j)) +
            trigFactor (ω a) (y a) *
              ((∏ j ∈ s, trigFactor (ω j) (x j)) - (∏ j ∈ s, trigFactor (ω j) (y j)))|
          ≤ |(trigFactor (ω a) (x a) - trigFactor (ω a) (y a)) *
              (∏ j ∈ s, trigFactor (ω j) (x j))| +
            |trigFactor (ω a) (y a) *
              ((∏ j ∈ s, trigFactor (ω j) (x j)) - (∏ j ∈ s, trigFactor (ω j) (y j)))| :=
            abs_add_le _ _
        _ = |trigFactor (ω a) (x a) - trigFactor (ω a) (y a)| *
              |∏ j ∈ s, trigFactor (ω j) (x j)| +
            |trigFactor (ω a) (y a)| *
              |∏ j ∈ s, trigFactor (ω j) (x j) - ∏ j ∈ s, trigFactor (ω j) (y j)| := by
            rw [abs_mul, abs_mul]
        _ ≤ |x a - y a| * 1 + 1 * ∑ j ∈ s, |x j - y j| :=
            add_le_add
              (mul_le_mul (abs_trigFactor_sub_le _ _ _) hprod_le1 (abs_nonneg _) (abs_nonneg _))
              (mul_le_mul (abs_trigFactor_le_one _ _) ih (abs_nonneg _) zero_le_one)
        _ = |x a - y a| + ∑ j ∈ s, |x j - y j| := by ring
  exact haux Finset.univ

/-- Explicit global $\ell_1$-Lipschitz bound for the Eq. (7) DSE-guided kernel surrogate
`kernelSurrogate`. -/
theorem kernelSurrogate_lipschitz {d n : ℕ} (Λ : Finset (FreqVec d))
    (xs : Fin n → Fin d → ℝ) (ys : Fin n → ℝ) (x y : Fin d → ℝ) :
    |kernelSurrogate Λ xs ys x - kernelSurrogate Λ xs ys y| ≤
      (∑ ω ∈ Λ, |empModeCoeff xs ys ω|) * ∑ j : Fin d, |x j - y j| := by
  rw [kernelSurrogate_eq_sum_empModeCoeff, kernelSurrogate_eq_sum_empModeCoeff,
    ← Finset.sum_sub_distrib, Finset.sum_mul]
  calc
    |∑ ω ∈ Λ, (empModeCoeff xs ys ω * trigBasis ω x - empModeCoeff xs ys ω * trigBasis ω y)|
      ≤ ∑ ω ∈ Λ, |empModeCoeff xs ys ω * trigBasis ω x - empModeCoeff xs ys ω * trigBasis ω y| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ ω ∈ Λ, |empModeCoeff xs ys ω| * |trigBasis ω x - trigBasis ω y| :=
        Finset.sum_congr rfl fun ω _ => by rw [← mul_sub, abs_mul]
    _ ≤ ∑ ω ∈ Λ, |empModeCoeff xs ys ω| * ∑ j : Fin d, |x j - y j| :=
        Finset.sum_le_sum fun ω _ =>
          mul_le_mul_of_nonneg_left (abs_trigBasis_sub_le ω x y) (abs_nonneg _)

/-- Unconditional non-degenerate witness for the Theorem 3 BQP-to-low-DSE reductions:
a concrete uniform quantum circuit family (applying a Hadamard gate on qubit `0` with
register width `max 1 n`) embeds into well-formed $d = 0$ and $d = 1$ circuit descriptions with
$\mathcal{M}^{(1)} = 0$ and exact expectation value $1 - 2 \cdot \mathrm{acceptProb} = 0$. -/
theorem witness_bqp_low_dse_embedding :
    ∃ (F : Cslib.Quantum.UniformCircuitFamily) (x : List Bool),
      x = [true] ∧
      (bqpToLowDSEDesc0 F x).WellFormed ∧
      (bqpToLowDSEDesc1 F x).WellFormed ∧
      dse 1 (unifBoxMeasure 0)
        ((bqpToLowDSEDesc0 F x).toParamCircuit (bqpToLowDSEDesc0_wellFormed F x))
        (zeroStateDensity (F.width x.length))
        (firstZObs (F.width x.length) (F.width_pos x.length)) = 0 ∧
      dse 1 (unifBoxMeasure 1)
        ((bqpToLowDSEDesc1 F x).toParamCircuit (bqpToLowDSEDesc1_wellFormed F x))
        (zeroStateDensity (F.width x.length))
        (firstZObs (F.width x.length) (F.width_pos x.length)) = 0 ∧
      (∀ θ : Fin 1 → ℝ,
        targetFn ((bqpToLowDSEDesc1 F x).toParamCircuit (bqpToLowDSEDesc1_wellFormed F x))
          (zeroStateDensity (F.width x.length))
          (firstZObs (F.width x.length) (F.width_pos x.length)) θ =
          1 - 2 * F.acceptProb x) := by
  let F : Cslib.Quantum.UniformCircuitFamily :=
    { width := fun n => n + 1
      gates := fun _ => [(true, 0, [])]
      computableInPolyTime_width := by
        open Turing.MultiTapeTM in
        have : ComputableInPolyTime (fun n : ℕ => n + 1) encUnary encUnary := by
          exact (ComputableInPolyTime.unary_add.comp
            (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 1)))
        exact this
      computableInPolyTime_gates := Turing.MultiTapeTM.ComputableInPolyTime.const [(true, 0, [])]
      le_width := fun n => Nat.le_succ n
      width_pos := fun n => Nat.succ_pos n
      wellFormed := fun n g hg => by
        rw [List.mem_singleton.mp hg]
        simp [Cslib.Quantum.GateCode.WellFormed] }
  exact ⟨F, [true], rfl, bqpToLowDSEDesc0_wellFormed F [true],
    bqpToLowDSEDesc1_wellFormed F [true], dse_bqpToLowDSEDesc0 F [true],
    dse_bqpToLowDSEDesc1 F [true], targetFn_bqpToLowDSEDesc1 F [true]⟩

end Papers.arxiv_2608_02325
