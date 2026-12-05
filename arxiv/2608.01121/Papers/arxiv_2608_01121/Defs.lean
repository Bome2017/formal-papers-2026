module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinonso Onah, Kristel Michielsen,
   "Polynomial Time Quantum Approximation Schemes for Constrained Optimisation",
   arXiv:2608.01121 (v1), https://arxiv.org/abs/2608.01121v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSpace.LindbladGenerator
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.QAOA
public import PaperLib.LinearAlgebra.TraceNorm.DaySo
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.Statistics.Nonparametric.MultidimensionalFejerKernel.Basic
public import Mathlib.InformationTheory.Hamming
public import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Core Definitions for Polynomial-Time Quantum Approximation Schemes (`arXiv:2608.01121v1`)

This module defines the shared mathematical objects used across the formalization of Onah and
Michielsen, *Polynomial Time Quantum Approximation Schemes for Constrained Optimization*
(`arXiv:2608.01121v1`): the Onah--Firt--Michielsen (OFM) one-hot kernel, the Constraint-Enhanced
QAOA (CE--QAOA) mixer and sampling distribution, the wrapped-phase torus distance and Fejér
reference distribution, quantum channels and the diamond norm, nearest-permutation Hamming repair,
classical and empirical heavy-hitter sets, and the hybrid approximation-scheme predicates
(`PTQAS`, `FPRAS_q`, and promised bounded-error schemes).

## Main declarations

- `oneHotWordEmbed`, `oneHotKet`, `oneHotSubspace`, `blockXYMixerHam`, `totalMixerHam`,
  `blockXYReducedMat`, `blockXYMixerUnitary`, `ceMixerUnitaryMat`, `ofmInitialState`, `OFMKernel`,
  `ceQAOAWordState`, `ceQAOADist`, `ceQAOAOptMass`, `assignmentFeasible`, `tspTourCost`,
  `tspWordCost`: OFM kernel, one-hot encoding, block-$XY$ mixer, and CE--QAOA sampling model.
- `torusDist`, `wrappedPhaseGap`, `paperFejer`, `fejerOffPeakBound`, `mixerTransitionMat`,
  `mixerEnvelope`, `optEnvelopeWeight`, `factorizedRefDist`: wrapped phase separation, Fejér phase
  filter, and dephased factorized reference distribution.
- `kronIdSuperop`, `diamondNorm`, `depolarizingChannel`, `compBasisMeas`, `measProbDist`,
  `unitaryChannel`: quantum-channel norm, depolarizing noise, and computational-basis measurement.
- `permBoolMatrix`, `IsPermBoolMatrix`, `boolMatHammingDist`, `boolMatOverlap`, `IsNearestPerm`,
  `pushforwardDist`, `heavyHitterSet`, `empiricalFreq`, `empiricalHeavyHitters`, `IsPTQAS`,
  `IsStrongPTQAS`, `IsFPRASq`, `IsExactHitFPRASq`, `IsPromisedApproxScheme`: nearest-permutation
  repair, heavy hitters, and hybrid approximation-scheme definitions.

## Source correspondence

- `main.tex` (`arXiv:2608.01121v1`):
  - `\label{def:kernel-requirement}`, `\label{eq:mixerm}`: `oneHotWordEmbed`, `oneHotKet`,
    `oneHotSubspace`, `blockXYMixerHam`, `ofmInitialState`, `OFMKernel`
  - `\label{sec:ce-qaoa-setup}`, `\label{eq:app-ce-state}`: `totalMixerHam`,
    `blockXYMixerUnitary`, `ceMixerUnitaryMat`, `ceQAOAWordState`, `ceQAOADist`, `ceQAOAOptMass`
  - `\label{eq:app-wrapped-phase}`,
    `\label{eq:app-factorization}`: `torusDist`, `wrappedPhaseGap`, `paperFejer`,
    `fejerOffPeakBound`, `mixerTransitionMat`, `mixerEnvelope`, `optEnvelopeWeight`,
    `factorizedRefDist`
  - `\label{sec:complexity}`: `kronIdSuperop`, `diamondNorm`, `depolarizingChannel`,
    `compBasisMeas`, `measProbDist`, `unitaryChannel`
  - `\label{def:ptqas}`, `\label{def:bounded-approx}`: `IsPTQAS`,
    `IsStrongPTQAS`, `IsFPRASq`, `IsExactHitFPRASq`, `IsPromisedApproxScheme`
  - `\label{eq:repair-def}`: `permBoolMatrix`, `IsPermBoolMatrix`, `boolMatHammingDist`,
    `boolMatOverlap`, `IsNearestPerm`, `pushforwardDist`
  - `\label{def:heavy-hitter}`, `\label{def:HH}`: `heavyHitterSet`, `empiricalFreq`,
    `empiricalHeavyHitters`

## Formalization Notes

None.
-/

public section

open scoped BigOperators ComplexConjugate InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2608_01121

/-! ### Section 1: One-Hot Encoding, OFM Kernel, and CE--QAOA -/

section OFMKernelDefs

/-- One-hot bitstring encoding of a word `x : Fin m → Fin nLoc` into `m * nLoc` qubits:
qubit `(b, j)` (indexed via `finProdFinEquiv`) is `true` iff `x b = j`. -/
def oneHotWordEmbed {m nLoc : ℕ} (x : Fin m → Fin nLoc) : Fin (m * nLoc) → Bool :=
  fun k ↦ decide (x (finProdFinEquiv.symm k).1 = (finProdFinEquiv.symm k).2)

/-- Definitional unfolding of `oneHotWordEmbed`. -/
lemma oneHotWordEmbed_def {m nLoc : ℕ} (x : Fin m → Fin nLoc) :
    oneHotWordEmbed x =
      fun k ↦ decide (x (finProdFinEquiv.symm k).1 = (finProdFinEquiv.symm k).2) := by rfl

/-- Evaluation of `oneHotWordEmbed x` at qubit `finProdFinEquiv (b, j)`. -/
@[simp]
lemma oneHotWordEmbed_finProdFinEquiv {m nLoc : ℕ} (x : Fin m → Fin nLoc)
    (b : Fin m) (j : Fin nLoc) :
    oneHotWordEmbed x (finProdFinEquiv (b, j)) = decide (x b = j) := by
  simp [oneHotWordEmbed]

/-- Computational-basis ket `|x⟩ = |e_{x_1}⟩ ⊗ ⋯ ⊗ |e_{x_m}⟩` in `QubitSpace (m * nLoc)`. -/
noncomputable def oneHotKet {m nLoc : ℕ} (x : Fin m → Fin nLoc) :
    QuantumInformation.QubitSpace (m * nLoc) :=
  QuantumInformation.ket (oneHotWordEmbed x)

/-- Definitional unfolding of `oneHotKet`. -/
lemma oneHotKet_def {m nLoc : ℕ} (x : Fin m → Fin nLoc) :
    oneHotKet x = QuantumInformation.ket (oneHotWordEmbed x) := by rfl

/-- The encoded fixed-Hamming-weight one-hot Hilbert subspace
`H_OH = (H_1)^{⊗ m} ⊆ QubitSpace (m * nLoc)`. -/
noncomputable def oneHotSubspace (m nLoc : ℕ) :
    Submodule ℂ (QuantumInformation.QubitSpace (m * nLoc)) :=
  Submodule.span ℂ (Set.range (oneHotKet (m := m) (nLoc := nLoc)))

/-- Definitional unfolding of `oneHotSubspace`. -/
lemma oneHotSubspace_def (m nLoc : ℕ) :
    oneHotSubspace m nLoc =
      Submodule.span ℂ (Set.range (oneHotKet (m := m) (nLoc := nLoc))) := by rfl

/-- Canonical normalized block-local `XY` mixer Hamiltonian on block `b : Fin m`,
`(nLoc - 1)⁻¹ ∑_{u < v} (X_u^{(b)} X_v^{(b)} + Y_u^{(b)} Y_v^{(b)})` on
`QubitSpace (m * nLoc)`. -/
noncomputable def blockXYMixerHam {m nLoc : ℕ} (b : Fin m) :
    QuantumInformation.QubitSpace (m * nLoc) →ₗ[ℂ]
      QuantumInformation.QubitSpace (m * nLoc) :=
  ((((nLoc : ℝ) - 1)⁻¹ : ℝ) : ℂ) •
    ∑ u : Fin nLoc, ∑ v : Fin nLoc,
      if u < v then
        QuantumInformation.pauliXOp (finProdFinEquiv (b, u)) ∘ₗ
          QuantumInformation.pauliXOp (finProdFinEquiv (b, v)) +
        QuantumInformation.pauliYOp (finProdFinEquiv (b, u)) ∘ₗ
          QuantumInformation.pauliYOp (finProdFinEquiv (b, v))
      else 0

/-- Definitional unfolding of `blockXYMixerHam`. -/
lemma blockXYMixerHam_def {m nLoc : ℕ} (b : Fin m) :
    blockXYMixerHam (m := m) (nLoc := nLoc) b =
      ((((nLoc : ℝ) - 1)⁻¹ : ℝ) : ℂ) •
        ∑ u : Fin nLoc, ∑ v : Fin nLoc,
          if u < v then
            QuantumInformation.pauliXOp (finProdFinEquiv (b, u)) ∘ₗ
              QuantumInformation.pauliXOp (finProdFinEquiv (b, v)) +
            QuantumInformation.pauliYOp (finProdFinEquiv (b, u)) ∘ₗ
              QuantumInformation.pauliYOp (finProdFinEquiv (b, v))
          else 0 := by rfl

/-- Total CE--QAOA mixer Hamiltonian `H_M = ∑_{b=1}^m H̃_{XY}^{(b)}` on
`QubitSpace (m * nLoc)`. -/
noncomputable def totalMixerHam (m nLoc : ℕ) :
    QuantumInformation.QubitSpace (m * nLoc) →ₗ[ℂ]
      QuantumInformation.QubitSpace (m * nLoc) :=
  ∑ b : Fin m, blockXYMixerHam (m := m) (nLoc := nLoc) b

/-- Definitional unfolding of `totalMixerHam`. -/
lemma totalMixerHam_def (m nLoc : ℕ) :
    totalMixerHam m nLoc = ∑ b : Fin m, blockXYMixerHam (m := m) (nLoc := nLoc) b := by rfl

/-- Restriction matrix of the normalized single-block `XY` mixer `H̃_{XY}^{(b)}` on the
one-excitation basis `{|e_1⟩, …, |e_{nLoc}⟩}`: off-diagonal entries equal `2 / (nLoc - 1)` and
diagonal entries vanish. -/
noncomputable def blockXYReducedMat (nLoc : ℕ) : Matrix (Fin nLoc) (Fin nLoc) ℂ :=
  Matrix.of fun i j ↦ if i = j then 0 else (((2 : ℝ) / ((nLoc : ℝ) - 1) : ℝ) : ℂ)

/-- Entrywise evaluation of `blockXYReducedMat`. -/
@[simp]
lemma blockXYReducedMat_apply (nLoc : ℕ) (i j : Fin nLoc) :
    blockXYReducedMat nLoc i j = if i = j then 0 else (((2 : ℝ) / ((nLoc : ℝ) - 1) : ℝ) : ℂ) := by
  rfl

/-- Single-block mixer unitary `exp(-i β H̃_{XY}^{(b)})` on the one-excitation basis `Fin nLoc`,
defined as the canonical matrix exponential `NormedSpace.exp (-(i β) • blockXYReducedMat nLoc)`. -/
noncomputable def blockXYMixerUnitary (nLoc : ℕ) (β : ℝ) : Matrix (Fin nLoc) (Fin nLoc) ℂ :=
  NormedSpace.exp (-(Complex.I * (β : ℂ)) • blockXYReducedMat nLoc)

/-- Definitional unfolding of `blockXYMixerUnitary`. -/
lemma blockXYMixerUnitary_def (nLoc : ℕ) (β : ℝ) :
    blockXYMixerUnitary nLoc β =
      NormedSpace.exp (-(Complex.I * (β : ℂ)) • blockXYReducedMat nLoc) := by rfl

/-- Total product mixer unitary `U_M(β) = ⨂_{b=1}^m exp(-i β H̃_{XY}^{(b)})` on word space
`Fin m → Fin nLoc`. -/
noncomputable def ceMixerUnitaryMat (m nLoc : ℕ) (β : ℝ) :
    Matrix (Fin m → Fin nLoc) (Fin m → Fin nLoc) ℂ :=
  Matrix.of fun z y ↦ ∏ b : Fin m, blockXYMixerUnitary nLoc β (z b) (y b)

/-- Entrywise evaluation of `ceMixerUnitaryMat`. -/
@[simp]
lemma ceMixerUnitaryMat_apply (m nLoc : ℕ) (β : ℝ) (z y : Fin m → Fin nLoc) :
    ceMixerUnitaryMat m nLoc β z y = ∏ b : Fin m, blockXYMixerUnitary nLoc β (z b) (y b) := by rfl

/-- Uniform one-hot product initial state `|s_0⟩ = |s_blk⟩^{⊗ m}` in `QubitSpace (m * nLoc)`. -/
noncomputable def ofmInitialState (m nLoc : ℕ) : QuantumInformation.QubitSpace (m * nLoc) :=
  (((Real.sqrt ((nLoc : ℝ) ^ m))⁻¹ : ℝ) : ℂ) • ∑ x : Fin m → Fin nLoc, oneHotKet x

/-- Definitional unfolding of `ofmInitialState`. -/
lemma ofmInitialState_def (m nLoc : ℕ) :
    ofmInitialState m nLoc =
      (((Real.sqrt ((nLoc : ℝ) ^ m))⁻¹ : ℝ) : ℂ) • ∑ x : Fin m → Fin nLoc, oneHotKet x := by rfl

/-- Uniform initial amplitude vector `v_0` on word space `Fin m → Fin nLoc`. -/
noncomputable def ofmInitialVec (m nLoc : ℕ) : (Fin m → Fin nLoc) → ℂ :=
  fun _ ↦ (((Real.sqrt ((nLoc : ℝ) ^ m))⁻¹ : ℝ) : ℂ)

/-- Entrywise evaluation of `ofmInitialVec`. -/
@[simp]
lemma ofmInitialVec_apply (m nLoc : ℕ) (x : Fin m → Fin nLoc) :
    ofmInitialVec m nLoc x = (((Real.sqrt ((nLoc : ℝ) ^ m))⁻¹ : ℝ) : ℂ) := by rfl

/-- Isometric linear embedding of word-amplitude vectors `(Fin m → Fin nLoc) → ℂ` into
`QubitSpace (m * nLoc)` spanned by `{oneHotKet x}`. -/
noncomputable def oneHotLift (m nLoc : ℕ) :
    ((Fin m → Fin nLoc) → ℂ) →ₗ[ℂ] QuantumInformation.QubitSpace (m * nLoc) where
  toFun v := ∑ x : Fin m → Fin nLoc, v x • oneHotKet x
  map_add' u v := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

/-- Evaluation of `oneHotLift`. -/
@[simp]
lemma oneHotLift_apply (m nLoc : ℕ) (v : (Fin m → Fin nLoc) → ℂ) :
    oneHotLift m nLoc v = ∑ x : Fin m → Fin nLoc, v x • oneHotKet x := by rfl

/-- The Onah--Firt--Michielsen (OFM) kernel on `m` one-hot blocks of local dimension `nLoc`
(`def:kernel-requirement`): a diagonal problem Hamiltonian `H_C = H_pen + H_obj + H_pen'` with
bounded integer symmetry-preserving residual penalties `H_pen` invariant under block permutations
`S_m` and symbol relabelings `S_{nLoc}`, vanishing on the globally feasible set `F ⊆ [nLoc]^m`. -/
structure OFMKernel (m nLoc : ℕ) where
  /-- Symmetry-preserving integer-valued residual constraint penalty `H_pen`. -/
  hPen : (Fin m → Fin nLoc) → ℕ
  /-- Objective Hamiltonian diagonal `H_obj`. -/
  hObj : (Fin m → Fin nLoc) → ℝ
  /-- Additional diagonal penalty `H_pen'` (not required to preserve kernel symmetries). -/
  hPenPrime : (Fin m → Fin nLoc) → ℝ
  /-- Globally feasible subset `F ⊆ [nLoc]^m`. -/
  feasible : Finset (Fin m → Fin nLoc)
  /-- Nonemptiness of the globally feasible set `F`. -/
  feasible_nonempty : feasible.Nonempty
  /-- Upper bound `t_max` on `spec(H_pen) ⊆ {0, 1, …, t_max}`. -/
  tMax : ℕ
  /-- Every penalty value lies in `{0, …, tMax}`. -/
  hPen_le_tMax : ∀ x, hPen x ≤ tMax
  /-- Invariance of `H_pen` under block permutations `S_m`. -/
  hPen_block_symm : ∀ (π : Equiv.Perm (Fin m)) (x : Fin m → Fin nLoc), hPen (x ∘ π) = hPen x
  /-- Invariance of `H_pen` under global symbol relabelings `S_{nLoc}`. -/
  hPen_symbol_symm : ∀ (σ : Equiv.Perm (Fin nLoc)) (x : Fin m → Fin nLoc), hPen (σ ∘ x) = hPen x
  /-- Symmetry-preserving penalty vanishes on globally feasible words. -/
  hPen_eq_zero_of_feasible : ∀ x ∈ feasible, hPen x = 0
  /-- Additional diagonal penalty vanishes on globally feasible words. -/
  hPenPrime_eq_zero_of_feasible : ∀ x ∈ feasible, hPenPrime x = 0

/-- Total diagonal energy `E(x) = ⟨x | H_C | x⟩ = H_pen(x) + H_obj(x) + H_pen'(x)`. -/
def OFMKernel.energy {m nLoc : ℕ} (K : OFMKernel m nLoc) (x : Fin m → Fin nLoc) : ℝ :=
  (K.hPen x : ℝ) + K.hObj x + K.hPenPrime x

/-- Evaluation of `OFMKernel.energy`. -/
@[simp]
lemma OFMKernel.energy_apply {m nLoc : ℕ} (K : OFMKernel m nLoc) (x : Fin m → Fin nLoc) :
    K.energy x = (K.hPen x : ℝ) + K.hObj x + K.hPenPrime x := by rfl

/-- Penalty level `L_t = {x ∈ X : ⟨x | H_pen | x⟩ = t}` induced by an OFM kernel. -/
def OFMKernel.penaltyLevel {m nLoc : ℕ} (K : OFMKernel m nLoc) (t : ℕ) :
    Finset (Fin m → Fin nLoc) :=
  Finset.univ.filter fun x ↦ K.hPen x = t

/-- Membership characterization for `OFMKernel.penaltyLevel`. -/
@[simp]
lemma OFMKernel.mem_penaltyLevel {m nLoc : ℕ} {K : OFMKernel m nLoc} {t : ℕ}
    {x : Fin m → Fin nLoc} :
    x ∈ K.penaltyLevel t ↔ K.hPen x = t := by
  simp [OFMKernel.penaltyLevel]

/-- Minimum feasible objective value `C* = min_{x ∈ F} C(x)`. -/
noncomputable def OFMKernel.optCost {m nLoc : ℕ} (K : OFMKernel m nLoc) : ℝ :=
  K.feasible.inf' K.feasible_nonempty K.hObj

/-- Definitional unfolding of `OFMKernel.optCost`. -/
lemma OFMKernel.optCost_def {m nLoc : ℕ} (K : OFMKernel m nLoc) :
    K.optCost = K.feasible.inf' K.feasible_nonempty K.hObj := by rfl

/-- Set of globally optimal feasible strings `Ω* = {x ∈ F : C(x) = C*}`. -/
noncomputable def OFMKernel.optSet {m nLoc : ℕ} (K : OFMKernel m nLoc) :
    Finset (Fin m → Fin nLoc) :=
  K.feasible.filter fun x ↦ K.hObj x = K.optCost

/-- Definitional unfolding of `OFMKernel.optSet`. -/
lemma OFMKernel.optSet_def {m nLoc : ℕ} (K : OFMKernel m nLoc) :
    K.optSet = K.feasible.filter (fun x ↦ K.hObj x = K.optCost) := by rfl

/-- Membership characterization for `OFMKernel.optSet`. -/
@[simp]
lemma OFMKernel.mem_optSet {m nLoc : ℕ} {K : OFMKernel m nLoc} {x : Fin m → Fin nLoc} :
    x ∈ K.optSet ↔ x ∈ K.feasible ∧ K.hObj x = K.optCost := by
  simp [OFMKernel.optSet]

/-- Diagonal problem unitary `U_C(γ) = exp(-i γ H_C)` on word space `Fin m → Fin nLoc`. -/
noncomputable def ceProblemUnitaryMat {m nLoc : ℕ} (K : OFMKernel m nLoc) (γ : ℝ) :
    Matrix (Fin m → Fin nLoc) (Fin m → Fin nLoc) ℂ :=
  Matrix.diagonal fun x ↦ Complex.exp (-Complex.I * (γ : ℂ) * (K.energy x : ℂ))

/-- Definitional unfolding of `ceProblemUnitaryMat`. -/
lemma ceProblemUnitaryMat_def {m nLoc : ℕ} (K : OFMKernel m nLoc) (γ : ℝ) :
    ceProblemUnitaryMat K γ =
      Matrix.diagonal (fun x ↦ Complex.exp (-Complex.I * (γ : ℂ) * (K.energy x : ℂ))) := by rfl

/-- Entrywise evaluation of `ceProblemUnitaryMat`. -/
@[simp]
lemma ceProblemUnitaryMat_apply {m nLoc : ℕ} (K : OFMKernel m nLoc) (γ : ℝ)
    (x y : Fin m → Fin nLoc) :
    ceProblemUnitaryMat K γ x y =
      if x = y then Complex.exp (-Complex.I * (γ : ℂ) * (K.energy x : ℂ)) else 0 := by
  simp [ceProblemUnitaryMat, Matrix.diagonal]

/-- Depth-`p` CE--QAOA amplitude vector on word space `Fin m → Fin nLoc`, applying
`U_M(β_r) U_C(γ_r)` sequentially for `r = 0, …, p - 1` to `ofmInitialVec m nLoc`. -/
noncomputable def ceQAOAWordState {m nLoc : ℕ} (K : OFMKernel m nLoc) :
    {p : ℕ} → (Fin p → ℝ) → (Fin p → ℝ) → ((Fin m → Fin nLoc) → ℂ)
  | 0, _, _ => ofmInitialVec m nLoc
  | p + 1, β, γ =>
      ceMixerUnitaryMat m nLoc (β (Fin.last p)) *ᵥ
        (ceProblemUnitaryMat K (γ (Fin.last p)) *ᵥ
          ceQAOAWordState K (fun i ↦ β i.castSucc) (fun i ↦ γ i.castSucc))

@[simp]
lemma ceQAOAWordState_zero {m nLoc : ℕ} (K : OFMKernel m nLoc)
    (β γ : Fin 0 → ℝ) :
    ceQAOAWordState K β γ = ofmInitialVec m nLoc := by rfl

@[simp]
lemma ceQAOAWordState_succ {m nLoc p : ℕ} (K : OFMKernel m nLoc)
    (β γ : Fin (p + 1) → ℝ) :
    ceQAOAWordState K β γ =
      ceMixerUnitaryMat m nLoc (β (Fin.last p)) *ᵥ
        (ceProblemUnitaryMat K (γ (Fin.last p)) *ᵥ
          ceQAOAWordState K (fun i ↦ β i.castSucc) (fun i ↦ γ i.castSucc)) := by rfl

/-- Depth-`p` CE--QAOA state `|ψ_p(β, γ)⟩ ∈ H_OH ⊆ QubitSpace (m * nLoc)`. -/
noncomputable def ceQAOAState {m nLoc p : ℕ} (K : OFMKernel m nLoc)
    (β γ : Fin p → ℝ) : QuantumInformation.QubitSpace (m * nLoc) :=
  oneHotLift m nLoc (ceQAOAWordState K β γ)

/-- Definitional unfolding of `ceQAOAState`. -/
lemma ceQAOAState_def {m nLoc p : ℕ} (K : OFMKernel m nLoc) (β γ : Fin p → ℝ) :
    ceQAOAState K β γ = oneHotLift m nLoc (ceQAOAWordState K β γ) := by rfl

/-- Ideal depth-`p` CE--QAOA sampling distribution `q_0(x) = |⟨x | ψ_p(β, γ)⟩|²` on words. -/
noncomputable def ceQAOADist {m nLoc p : ℕ} (K : OFMKernel m nLoc)
    (β γ : Fin p → ℝ) (x : Fin m → Fin nLoc) : ℝ :=
  ‖ceQAOAWordState K β γ x‖ ^ 2

/-- Evaluation of `ceQAOADist`. -/
@[simp]
lemma ceQAOADist_apply {m nLoc p : ℕ} (K : OFMKernel m nLoc)
    (β γ : Fin p → ℝ) (x : Fin m → Fin nLoc) :
    ceQAOADist K β γ x = ‖ceQAOAWordState K β γ x‖ ^ 2 := by rfl

/-- Ideal optimal sampling mass `q_0 = ∑_{x ∈ Ω*} q_0(x)`. -/
noncomputable def ceQAOAOptMass {m nLoc p : ℕ} (K : OFMKernel m nLoc)
    (β γ : Fin p → ℝ) : ℝ :=
  ∑ x ∈ K.optSet, ceQAOADist K β γ x

/-- Definitional unfolding of `ceQAOAOptMass`. -/
lemma ceQAOAOptMass_def {m nLoc p : ℕ} (K : OFMKernel m nLoc) (β γ : Fin p → ℝ) :
    ceQAOAOptMass K β γ = ∑ x ∈ K.optSet, ceQAOADist K β γ x := by rfl

/-- Globally feasible permutation words `F = {x ∈ [n]^n : x injective}` for assignment and TSP
specializations (`m = nLoc = n`). -/
def assignmentFeasible (n : ℕ) : Finset (Fin n → Fin n) :=
  Finset.univ.filter Function.Injective

/-- Membership characterization for `assignmentFeasible`. -/
@[simp]
lemma mem_assignmentFeasible {n : ℕ} {x : Fin n → Fin n} :
    x ∈ assignmentFeasible n ↔ Function.Injective x := by
  simp [assignmentFeasible]

/-- Next cyclic index `(i + 1) mod n` on `Fin n`. -/
def cyclicNext {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)⟩

/-- Value of `cyclicNext`. -/
@[simp]
lemma val_cyclicNext {n : ℕ} (i : Fin n) : (cyclicNext i).1 = (i.1 + 1) % n := by rfl

/-- Cyclic TSP objective cost of a row-one-hot word `x : Fin n → Fin n` with edge-weight matrix
`W`: `∑_i W(x_i, x_{(i+1) mod n})`. -/
def tspWordCost {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Fin n) : ℝ :=
  ∑ i : Fin n, W (x i) (x (cyclicNext i))

/-- Definitional unfolding of `tspWordCost`. -/
lemma tspWordCost_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Fin n) :
    tspWordCost W x = ∑ i : Fin n, W (x i) (x (cyclicNext i)) := by rfl

/-- Cyclic TSP tour cost of a permutation `σ : Equiv.Perm (Fin n)` with edge-weight matrix `W`. -/
def tspTourCost {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  tspWordCost W σ

/-- Evaluation of `tspTourCost`. -/
@[simp]
lemma tspTourCost_apply {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n)) :
    tspTourCost W σ = tspWordCost W σ := by rfl

end OFMKernelDefs

/-! ### Section 2: Wrapped Phase, Torus Distance, Fejér Kernel, and Reference Model -/

section FejerDefs

/-- Geodesic distance on the circle `ℝ / 2πℤ`, lying in `[0, π]`:
`dist_T(φ, ψ) = 2π ‖((φ - ψ)/(2π) : UnitAddCircle)‖`. -/
noncomputable def torusDist (φ ψ : ℝ) : ℝ :=
  ‖(((φ - ψ) / (2 * Real.pi) : ℝ) : UnitAddCircle)‖ * (2 * Real.pi)

/-- Definitional unfolding of `torusDist`. -/
lemma torusDist_def (φ ψ : ℝ) :
    torusDist φ ψ = ‖(((φ - ψ) / (2 * Real.pi) : ℝ) : UnitAddCircle)‖ * (2 * Real.pi) := by rfl

/-- Wrapped phase separation `δ = min_{y ∉ Ω*} dist_T(γ E(y), γ E*)` (`eq:app-phase-gap`), taking
value `π` when `Ω* = Finset.univ`. -/
noncomputable def wrappedPhaseGap {X : Type*} [Fintype X] [DecidableEq X]
    (ΩStar : Finset X) (γ : ℝ) (E : X → ℝ) (EStar : ℝ) : ℝ :=
  if h : (Finset.univ \ ΩStar).Nonempty then
    (Finset.univ \ ΩStar).inf' h fun y ↦ torusDist (γ * E y) (γ * EStar)
  else Real.pi

/-- Definitional unfolding of `wrappedPhaseGap`. -/
lemma wrappedPhaseGap_def {X : Type*} [Fintype X] [DecidableEq X]
    (ΩStar : Finset X) (γ : ℝ) (E : X → ℝ) (EStar : ℝ) :
    wrappedPhaseGap ΩStar γ E EStar =
      if h : (Finset.univ \ ΩStar).Nonempty then
        (Finset.univ \ ΩStar).inf' h (fun y ↦ torusDist (γ * E y) (γ * EStar))
      else Real.pi := by rfl

/-- Paper Fejér kernel of order `p`:
`F_p(ϑ) = (p + 1)⁻¹ |∑_{r=0}^p e^{i r ϑ}|²`, defined via canonical `AddCircle.fejerKernel`. -/
noncomputable def paperFejer (p : ℕ) (ϑ : ℝ) : ℝ :=
  PaperLib.AddCircle.fejerKernel (p + 1) ((ϑ / (2 * Real.pi) : ℝ) : UnitAddCircle)

/-- Definitional unfolding of `paperFejer`. -/
lemma paperFejer_def (p : ℕ) (ϑ : ℝ) :
    paperFejer p ϑ =
      PaperLib.AddCircle.fejerKernel (p + 1) ((ϑ / (2 * Real.pi) : ℝ) : UnitAddCircle) := by rfl

/-- Off-peak Fejér upper bound `M_p(δ) = ((p + 1) sin²(δ / 2))⁻¹` (`eq:app-Mp-bound`). -/
noncomputable def fejerOffPeakBound (p : ℕ) (δ : ℝ) : ℝ :=
  ((p + 1 : ℝ) * Real.sin (δ / 2) ^ 2)⁻¹

/-- Definitional unfolding of `fejerOffPeakBound`. -/
lemma fejerOffPeakBound_def (p : ℕ) (δ : ℝ) :
    fejerOffPeakBound p δ = ((p + 1 : ℝ) * Real.sin (δ / 2) ^ 2)⁻¹ := by rfl

/-- Unistochastic mixer transition matrix `M_β(z | y) = |⟨z | U_M(β) | y⟩|²` (`eq:app-markov`). -/
noncomputable def mixerTransitionMat (m nLoc : ℕ) (β : ℝ) :
    Matrix (Fin m → Fin nLoc) (Fin m → Fin nLoc) ℝ :=
  Matrix.of fun z y ↦ ‖ceMixerUnitaryMat m nLoc β z y‖ ^ 2

/-- Entrywise evaluation of `mixerTransitionMat`. -/
@[simp]
lemma mixerTransitionMat_apply (m nLoc : ℕ) (β : ℝ) (z y : Fin m → Fin nLoc) :
    mixerTransitionMat m nLoc β z y = ‖ceMixerUnitaryMat m nLoc β z y‖ ^ 2 := by rfl

/-- Iterated mixer envelope `W_p(·; β) = M_{β_p} ⋯ M_{β_1} v^(0)` (`eq:app-Wp`). -/
noncomputable def mixerEnvelope {m nLoc : ℕ} (v₀ : (Fin m → Fin nLoc) → ℝ) :
    {p : ℕ} → (Fin p → ℝ) → ((Fin m → Fin nLoc) → ℝ)
  | 0, _ => v₀
  | p + 1, β =>
      mixerTransitionMat m nLoc (β (Fin.last p)) *ᵥ
        mixerEnvelope v₀ (fun i ↦ β i.castSucc)

@[simp]
lemma mixerEnvelope_zero {m nLoc : ℕ} (v₀ : (Fin m → Fin nLoc) → ℝ) (β : Fin 0 → ℝ) :
    mixerEnvelope v₀ β = v₀ := by rfl

@[simp]
lemma mixerEnvelope_succ {m nLoc p : ℕ} (v₀ : (Fin m → Fin nLoc) → ℝ) (β : Fin (p + 1) → ℝ) :
    mixerEnvelope v₀ β =
      mixerTransitionMat m nLoc (β (Fin.last p)) *ᵥ
        mixerEnvelope v₀ (fun i ↦ β i.castSucc) := by rfl

/-- Optimal-set mixer-envelope weight `C_β = ∑_{x ∈ Ω*} W_p(x; β)` (`eq:main-Cbeta`). -/
noncomputable def optEnvelopeWeight {m nLoc p : ℕ} (ΩStar : Finset (Fin m → Fin nLoc))
    (v₀ : (Fin m → Fin nLoc) → ℝ) (β : Fin p → ℝ) : ℝ :=
  ∑ x ∈ ΩStar, mixerEnvelope v₀ β x

/-- Definitional unfolding of `optEnvelopeWeight`. -/
lemma optEnvelopeWeight_def {m nLoc p : ℕ} (ΩStar : Finset (Fin m → Fin nLoc))
    (v₀ : (Fin m → Fin nLoc) → ℝ) (β : Fin p → ℝ) :
    optEnvelopeWeight ΩStar v₀ β = ∑ x ∈ ΩStar, mixerEnvelope v₀ β x := by rfl

/-- Normalized factorized reference distribution (`eq:app-factorization`):
`Pr_p^{ref}[z] = W(z) F_p(γ E(z) - γ E*) / ∑_y W(y) F_p(γ E(y) - γ E*)`. -/
noncomputable def factorizedRefDist {X : Type*} [Fintype X] (W : X → ℝ) (p : ℕ)
    (γ : ℝ) (E : X → ℝ) (EStar : ℝ) (z : X) : ℝ :=
  (W z * paperFejer p (γ * E z - γ * EStar)) /
    ∑ y : X, W y * paperFejer p (γ * E y - γ * EStar)

/-- Evaluation of `factorizedRefDist`. -/
@[simp]
lemma factorizedRefDist_apply {X : Type*} [Fintype X] (W : X → ℝ) (p : ℕ)
    (γ : ℝ) (E : X → ℝ) (EStar : ℝ) (z : X) :
    factorizedRefDist W p γ E EStar z =
      (W z * paperFejer p (γ * E z - γ * EStar)) /
        ∑ y : X, W y * paperFejer p (γ * E y - γ * EStar) := by rfl

end FejerDefs

/-! ### Section 3: Quantum Channels, Diamond Norm, Depolarizing Noise, and Measurement -/

section QuantumChannelDefs

/-- Tensor product of a matrix superoperator `Φ : End_ℂ(M_n(ℂ))` with the identity superoperator
on an auxiliary register `k`:
`((Φ ⊗ id_k)(X))_{(i₁, j₁), (i₂, j₂)} = Φ(X_{·, j₁; ·, j₂})_{i₁, i₂}`. -/
def kronIdSuperop {n k : Type*}
    (Φ : Module.End ℂ (Matrix n n ℂ)) : Module.End ℂ (Matrix (n × k) (n × k) ℂ) where
  toFun X := Matrix.of fun p q ↦ Φ (Matrix.of fun a b ↦ X (a, p.2) (b, q.2)) p.1 q.1
  map_add' X Y := by
    ext p q
    have hmat : (Matrix.of fun a b ↦ X (a, p.2) (b, q.2) + Y (a, p.2) (b, q.2)) =
        (Matrix.of fun a b ↦ X (a, p.2) (b, q.2)) +
          (Matrix.of fun a b ↦ Y (a, p.2) (b, q.2)) := by rfl
    simp only [Matrix.of_apply, Matrix.add_apply, hmat, map_add]
  map_smul' c X := by
    ext p q
    have hmat : (Matrix.of fun a b ↦ c * X (a, p.2) (b, q.2)) =
        c • (Matrix.of fun a b ↦ X (a, p.2) (b, q.2)) := by rfl
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, hmat, map_smul]

/-- Entrywise evaluation of `kronIdSuperop`. -/
@[simp]
lemma kronIdSuperop_apply {n k : Type*}
    (Φ : Module.End ℂ (Matrix n n ℂ)) (X : Matrix (n × k) (n × k) ℂ) (p q : n × k) :
    kronIdSuperop Φ X p q = Φ (Matrix.of fun a b ↦ X (a, p.2) (b, q.2)) p.1 q.1 := by rfl

/-- Completely bounded trace norm (diamond norm) of a matrix superoperator
`Φ : End_ℂ(M_n(ℂ))`: `‖Φ‖_◇ = sup_{k ∈ ℕ, ‖X‖_1 ≤ 1} ‖(Φ ⊗ id_k)(X)‖_1`. -/
noncomputable def diamondNorm {n : Type*} [Fintype n]
    (Φ : Module.End ℂ (Matrix n n ℂ)) : ℝ :=
  sSup { r : ℝ | ∃ (k : ℕ) (X : Matrix (n × Fin k) (n × Fin k) ℂ),
    X.traceNorm ≤ 1 ∧ r = (kronIdSuperop Φ X).traceNorm }

/-- Definitional unfolding of `diamondNorm`. -/
lemma diamondNorm_def {n : Type*} [Fintype n]
    (Φ : Module.End ℂ (Matrix n n ℂ)) :
    diamondNorm Φ =
      sSup { r : ℝ | ∃ (k : ℕ) (X : Matrix (n × Fin k) (n × Fin k) ℂ),
        X.traceNorm ≤ 1 ∧ r = (kronIdSuperop Φ X).traceNorm } := by rfl

/-- `d`-dimensional depolarizing channel `Λ_η(ρ) = (1 - η) ρ + η (Tr ρ / d) I_d` on `M_n(ℂ)`. -/
noncomputable def depolarizingChannel (n : Type*) [Fintype n] [DecidableEq n] (η : ℝ) :
    Module.End ℂ (Matrix n n ℂ) where
  toFun ρ := ((1 - η : ℝ) : ℂ) • ρ + (((η / (Fintype.card n : ℝ) : ℝ) : ℂ) * ρ.trace) • 1
  map_add' ρ σ := by
    simp only [smul_add, Matrix.trace_add, mul_add, add_smul]
    abel
  map_smul' c ρ := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.trace_smul, smul_eq_mul,
      RingHom.id_apply, mul_add]
    ring

/-- Evaluation of `depolarizingChannel`. -/
@[simp]
lemma depolarizingChannel_apply (n : Type*) [Fintype n] [DecidableEq n] (η : ℝ)
    (ρ : Matrix n n ℂ) :
    depolarizingChannel n η ρ =
      ((1 - η : ℝ) : ℂ) • ρ + (((η / (Fintype.card n : ℝ) : ℝ) : ℂ) * ρ.trace) • 1 := by rfl

/-- Computational-basis projective measurement (diagonal pinching) channel `M(ρ) = diag(ρ)`. -/
def compBasisMeas (n : Type*) [DecidableEq n] : Module.End ℂ (Matrix n n ℂ) where
  toFun ρ := Matrix.diagonal (Matrix.diag ρ)
  map_add' ρ σ := by
    ext i j
    by_cases h : i = j <;> simp [h]
  map_smul' c ρ := by
    ext i j
    by_cases h : i = j <;> simp [h]

/-- Evaluation of `compBasisMeas`. -/
@[simp]
lemma compBasisMeas_apply (n : Type*) [DecidableEq n] (ρ : Matrix n n ℂ) :
    compBasisMeas n ρ = Matrix.diagonal (Matrix.diag ρ) := by rfl

/-- Classical computational-basis outcome distribution `P_ρ(x) = Re(ρ_{x, x})` associated with a
matrix `ρ : Matrix n n ℂ`. -/
def measProbDist {n : Type*} (ρ : Matrix n n ℂ) : n → ℝ :=
  fun x ↦ (ρ x x).re

/-- Evaluation of `measProbDist`. -/
@[simp]
lemma measProbDist_apply {n : Type*} (ρ : Matrix n n ℂ) (x : n) :
    measProbDist ρ x = (ρ x x).re := by rfl

/-- Unitary conjugation channel `U(ρ) = U ρ Uᴴ` on `M_n(ℂ)`. -/
def unitaryChannel {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ) :
    Module.End ℂ (Matrix n n ℂ) where
  toFun ρ := U * ρ * Uᴴ
  map_add' ρ σ := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c ρ := by simp

/-- Evaluation of `unitaryChannel`. -/
@[simp]
lemma unitaryChannel_apply {n : Type*} [Fintype n] [DecidableEq n]
    (U ρ : Matrix n n ℂ) :
    unitaryChannel U ρ = U * ρ * Uᴴ := by rfl

end QuantumChannelDefs

/-! ### Section 4: Permutation Repair, Pushforward, Heavy Hitters, and Approximation Schemes -/

section RepairAndHeavyHitterDefs

/-- Boolean permutation matrix `P_σ ∈ {0, 1}^{n × n}` with `(P_σ)_{i, j} = 1` iff `σ i = j`. -/
def permBoolMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) Bool :=
  Matrix.of fun i j ↦ decide (σ i = j)

/-- Entrywise evaluation of `permBoolMatrix`. -/
@[simp]
lemma permBoolMatrix_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    permBoolMatrix σ i j = decide (σ i = j) := by rfl

/-- Predicate `Y ∈ Π_n` stating that a Boolean `n × n` matrix is a permutation matrix. -/
def IsPermBoolMatrix {n : ℕ} (Y : Matrix (Fin n) (Fin n) Bool) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), Y = permBoolMatrix σ

@[simp]
lemma isPermBoolMatrix_iff {n : ℕ} {Y : Matrix (Fin n) (Fin n) Bool} :
    IsPermBoolMatrix Y ↔ ∃ σ : Equiv.Perm (Fin n), Y = permBoolMatrix σ := by rfl

/-- Entrywise Hamming distance `d_H(Y, P) = ∑_{i, j} |Y_{ij} - P_{ij}|` between two Boolean
`n × n` matrices, defined via Mathlib's `hammingDist`. -/
def boolMatHammingDist {n : ℕ} (Y P : Matrix (Fin n) (Fin n) Bool) : ℕ :=
  hammingDist (fun p : Fin n × Fin n ↦ Y p.1 p.2) (fun p : Fin n × Fin n ↦ P p.1 p.2)

lemma boolMatHammingDist_def {n : ℕ} (Y P : Matrix (Fin n) (Fin n) Bool) :
    boolMatHammingDist Y P =
      hammingDist (fun p : Fin n × Fin n ↦ Y p.1 p.2)
        (fun p : Fin n × Fin n ↦ P p.1 p.2) := by rfl

/-- Hamming overlap `∑_{i=1}^n Y_{i, σ(i)}` between a Boolean matrix `Y` and permutation `σ`. -/
def boolMatOverlap {n : ℕ} (Y : Matrix (Fin n) (Fin n) Bool) (σ : Equiv.Perm (Fin n)) : ℕ :=
  ∑ i : Fin n, if Y i (σ i) then 1 else 0

lemma boolMatOverlap_def {n : ℕ} (Y : Matrix (Fin n) (Fin n) Bool) (σ : Equiv.Perm (Fin n)) :
    boolMatOverlap Y σ = ∑ i : Fin n, if Y i (σ i) then 1 else 0 := by rfl

/-- Predicate stating that `σ` achieves minimum Hamming distance to `Y` over all permutations
`Π_n` (`eq:repair-def`). -/
def IsNearestPerm {n : ℕ} (Y : Matrix (Fin n) (Fin n) Bool) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ τ : Equiv.Perm (Fin n),
    boolMatHammingDist Y (permBoolMatrix σ) ≤ boolMatHammingDist Y (permBoolMatrix τ)

@[simp]
lemma isNearestPerm_iff {n : ℕ} {Y : Matrix (Fin n) (Fin n) Bool} {σ : Equiv.Perm (Fin n)} :
    IsNearestPerm Y σ ↔
      ∀ τ : Equiv.Perm (Fin n),
        boolMatHammingDist Y (permBoolMatrix σ) ≤ boolMatHammingDist Y (permBoolMatrix τ) := by
  rfl

/-- Pushforward distribution `(R_# P)(y) = ∑_{x : R x = y} P(x)` under a deterministic map `R`. -/
def pushforwardDist {α β : Type*} [Fintype α] [DecidableEq β]
    (R : α → β) (P : α → ℝ) (y : β) : ℝ :=
  ∑ x ∈ Finset.univ.filter fun x ↦ R x = y, P x

@[simp]
lemma pushforwardDist_apply {α β : Type*} [Fintype α] [DecidableEq β]
    (R : α → β) (P : α → ℝ) (y : β) :
    pushforwardDist R P y = ∑ x ∈ Finset.univ.filter (fun x ↦ R x = y), P x := by rfl

/-- Heavy-hitter set `H_τ(p) = {x ∈ Ω : p(x) ≥ τ}` (`def:heavy-hitter`, `def:HH`). -/
noncomputable def heavyHitterSet {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (τ : ℝ) : Finset Ω := by
  classical
  exact Finset.univ.filter fun x ↦ τ ≤ p x

@[simp]
lemma mem_heavyHitterSet {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} {τ : ℝ} {x : Ω} :
    x ∈ heavyHitterSet p τ ↔ τ ≤ p x := by
  classical
  simp [heavyHitterSet]

/-- Empirical frequency `p̂_S(x) = S⁻¹ ∑_{s=1}^S 1{X_s = x}` of outcome `x` across `S` samples. -/
noncomputable def empiricalFreq {Ω : Type*} [DecidableEq Ω] {S : ℕ}
    (samples : Fin S → Ω) (x : Ω) : ℝ :=
  ((Finset.univ.filter fun s ↦ samples s = x).card : ℝ) / (S : ℝ)

@[simp]
lemma empiricalFreq_apply {Ω : Type*} [DecidableEq Ω] {S : ℕ}
    (samples : Fin S → Ω) (x : Ω) :
    empiricalFreq samples x = ((Finset.univ.filter fun s ↦ samples s = x).card : ℝ) / (S : ℝ) := by
  rfl

/-- Empirical heavy-hitter candidate set `Ĥ_τ = {x ∈ Ω : p̂_S(x) ≥ τ}` (`lem:HH-retention`). -/
noncomputable def empiricalHeavyHitters {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {S : ℕ}
    (samples : Fin S → Ω) (τ : ℝ) : Finset Ω :=
  heavyHitterSet (empiricalFreq samples) τ

@[simp]
lemma mem_empiricalHeavyHitters {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {S : ℕ}
    {samples : Fin S → Ω} {τ : ℝ} {x : Ω} :
    x ∈ empiricalHeavyHitters samples τ ↔ τ ≤ empiricalFreq samples x := by
  simp [empiricalHeavyHitters]

/-- A family of finite constrained minimization instances, carrying instance size `size I`,
nonempty feasible set `feasible I`, and nonnegative objective cost `cost I` on feasible points. -/
structure ConstrainedMinFamily (ι : Type*) where
  /-- Ambient candidate space for each instance `I`. -/
  Cand : ι → Type*
  /-- Finite enumeration of candidates for each instance `I`. -/
  fintypeCand : ∀ I, Fintype (Cand I)
  /-- Feasible candidate subset `Ω(I)`. -/
  feasible : ∀ I, Finset (Cand I)
  /-- Nonemptiness of the feasible set `Ω(I)`. -/
  feasible_nonempty : ∀ I, (feasible I).Nonempty
  /-- Objective cost function `C_I`. -/
  cost : ∀ I, Cand I → ℝ
  /-- Nonnegativity of objective costs on feasible solutions. -/
  cost_nonneg : ∀ I, ∀ x ∈ feasible I, 0 ≤ cost I x
  /-- Problem size parameter `n(I)`. -/
  size : ι → ℕ

/-- Canonical `Fintype` instance on `F.Cand I` for a `ConstrainedMinFamily`. -/
instance instFintypeCand {ι : Type*} (F : ConstrainedMinFamily ι) (I : ι) :
    Fintype (F.Cand I) :=
  F.fintypeCand I

/-- Optimal feasible value `C*(I) = min_{x ∈ Ω(I)} C_I(x)` of an instance `I`. -/
noncomputable def ConstrainedMinFamily.optCost {ι : Type*} (F : ConstrainedMinFamily ι) (I : ι) :
    ℝ :=
  (F.feasible I).inf' (F.feasible_nonempty I) (F.cost I)

lemma ConstrainedMinFamily.optCost_def {ι : Type*} (F : ConstrainedMinFamily ι) (I : ι) :
    F.optCost I = (F.feasible I).inf' (F.feasible_nonempty I) (F.cost I) := by rfl

/-- Set of optimal feasible solutions `X*(I) = {x ∈ Ω(I) : C_I(x) = C*(I)}`. -/
noncomputable def ConstrainedMinFamily.optSet {ι : Type*} (F : ConstrainedMinFamily ι) (I : ι) :
    Finset (F.Cand I) := by
  classical
  exact (F.feasible I).filter fun x ↦ F.cost I x = F.optCost I

@[simp]
lemma ConstrainedMinFamily.mem_optSet {ι : Type*} {F : ConstrainedMinFamily ι} {I : ι}
    {x : F.Cand I} :
    x ∈ F.optSet I ↔ x ∈ F.feasible I ∧ F.cost I x = F.optCost I := by
  classical
  simp [ConstrainedMinFamily.optSet]

/-- Polynomial-Time Quantum Approximation Scheme (PTQAS, `def:ptqas`): for every `ε ∈ (0, 1]` and
`δ ∈ (0, 1)`, the hybrid algorithm outputs a feasible solution with
`Pr[C(X) ≤ (1 + ε) C*] ≥ 1 - δ` in runtime polynomial in `n`, `1 / ε`, and `log(1 / δ)`. -/
def IsPTQAS {ι : Type*} (F : ConstrainedMinFamily ι)
    (outDist : ∀ I, ℝ → ℝ → F.Cand I → ℝ)
    (runtime : ι → ℝ → ℝ → ℝ) : Prop :=
  (∀ I ε δ, 0 < ε → ε ≤ 1 → 0 < δ → δ < 1 →
    ProbabilityTheory.IsProbDist (outDist I ε δ) ∧
    (∀ x, 0 < outDist I ε δ x → x ∈ F.feasible I) ∧
    1 - δ ≤ ∑ x ∈ (F.feasible I).filter (fun x ↦ F.cost I x ≤ (1 + ε) * F.optCost I),
      outDist I ε δ x) ∧
  ∃ (C : ℝ) (d₁ d₂ d₃ : ℕ), 0 < C ∧ ∀ I ε δ, 0 < ε → ε ≤ 1 → 0 < δ → δ < 1 →
    runtime I ε δ ≤
      C * ((F.size I : ℝ) + 1) ^ d₁ * (1 / ε + 1) ^ d₂ * (Real.log (1 / δ) + 1) ^ d₃

lemma isPTQAS_iff {ι : Type*} {F : ConstrainedMinFamily ι}
    {outDist : ∀ I, ℝ → ℝ → F.Cand I → ℝ} {runtime : ι → ℝ → ℝ → ℝ} :
    IsPTQAS F outDist runtime ↔
      (∀ I ε δ, 0 < ε → ε ≤ 1 → 0 < δ → δ < 1 →
        ProbabilityTheory.IsProbDist (outDist I ε δ) ∧
        (∀ x, 0 < outDist I ε δ x → x ∈ F.feasible I) ∧
        1 - δ ≤ ∑ x ∈ (F.feasible I).filter (fun x ↦ F.cost I x ≤ (1 + ε) * F.optCost I),
          outDist I ε δ x) ∧
      ∃ (C : ℝ) (d₁ d₂ d₃ : ℕ), 0 < C ∧ ∀ I ε δ, 0 < ε → ε ≤ 1 → 0 < δ → δ < 1 →
        runtime I ε δ ≤
          C * ((F.size I : ℝ) + 1) ^ d₁ * (1 / ε + 1) ^ d₂ * (Real.log (1 / δ) + 1) ^ d₃ := by
  rfl

/-- Strong PTQAS (`def:ptqas`): a PTQAS whose runtime bound has degree `0` in `1 / ε`, i.e.,
`poly(n, log(1 / δ))`. -/
def IsStrongPTQAS {ι : Type*} (F : ConstrainedMinFamily ι)
    (outDist : ∀ I, ℝ → ℝ → F.Cand I → ℝ)
    (runtime : ι → ℝ → ℝ → ℝ) : Prop :=
  (∀ I ε δ, 0 < ε → ε ≤ 1 → 0 < δ → δ < 1 →
    ProbabilityTheory.IsProbDist (outDist I ε δ) ∧
    (∀ x, 0 < outDist I ε δ x → x ∈ F.feasible I) ∧
    1 - δ ≤ ∑ x ∈ (F.feasible I).filter (fun x ↦ F.cost I x ≤ (1 + ε) * F.optCost I),
      outDist I ε δ x) ∧
  ∃ (C : ℝ) (d₁ d₃ : ℕ), 0 < C ∧ ∀ I ε δ, 0 < ε → ε ≤ 1 → 0 < δ → δ < 1 →
    runtime I ε δ ≤ C * ((F.size I : ℝ) + 1) ^ d₁ * (Real.log (1 / δ) + 1) ^ d₃

lemma isStrongPTQAS_iff {ι : Type*} {F : ConstrainedMinFamily ι}
    {outDist : ∀ I, ℝ → ℝ → F.Cand I → ℝ} {runtime : ι → ℝ → ℝ → ℝ} :
    IsStrongPTQAS F outDist runtime ↔
      (∀ I ε δ, 0 < ε → ε ≤ 1 → 0 < δ → δ < 1 →
        ProbabilityTheory.IsProbDist (outDist I ε δ) ∧
        (∀ x, 0 < outDist I ε δ x → x ∈ F.feasible I) ∧
        1 - δ ≤ ∑ x ∈ (F.feasible I).filter (fun x ↦ F.cost I x ≤ (1 + ε) * F.optCost I),
          outDist I ε δ x) ∧
      ∃ (C : ℝ) (d₁ d₃ : ℕ), 0 < C ∧ ∀ I ε δ, 0 < ε → ε ≤ 1 → 0 < δ → δ < 1 →
        runtime I ε δ ≤ C * ((F.size I : ℝ) + 1) ^ d₁ * (Real.log (1 / δ) + 1) ^ d₃ := by
  rfl

/-- Hybrid `FPRAS_q` (`def:fprasq`): identical specification to `IsPTQAS` with total quantum plus
classical runtime polynomial in `(n, 1 / ε, log(1 / δ))`. -/
abbrev IsFPRASq {ι : Type*} (F : ConstrainedMinFamily ι)
    (outDist : ∀ I, ℝ → ℝ → F.Cand I → ℝ)
    (runtime : ι → ℝ → ℝ → ℝ) : Prop :=
  IsPTQAS F outDist runtime

/-- Exact-hit `FPRAS_q` (`def:fprasq`): an `FPRAS_q` that additionally satisfies
`Pr[C(X) = C*] ≥ 1 - δ` for all `ε ∈ (0, 1]` and `δ ∈ (0, 1)`. -/
def IsExactHitFPRASq {ι : Type*} (F : ConstrainedMinFamily ι)
    (outDist : ∀ I, ℝ → ℝ → F.Cand I → ℝ)
    (runtime : ι → ℝ → ℝ → ℝ) : Prop :=
  IsFPRASq F outDist runtime ∧
  ∀ I ε δ, 0 < ε → ε ≤ 1 → 0 < δ → δ < 1 →
    1 - δ ≤ ∑ x ∈ F.optSet I, outDist I ε δ x

lemma isExactHitFPRASq_iff {ι : Type*} {F : ConstrainedMinFamily ι}
    {outDist : ∀ I, ℝ → ℝ → F.Cand I → ℝ} {runtime : ι → ℝ → ℝ → ℝ} :
    IsExactHitFPRASq F outDist runtime ↔
      IsFPRASq F outDist runtime ∧
      ∀ I ε δ, 0 < ε → ε ≤ 1 → 0 < δ → δ < 1 →
        1 - δ ≤ ∑ x ∈ F.optSet I, outDist I ε δ x := by
  rfl

/-- Promised `ρ`-approximation scheme (`def:bounded-approx`): for fixed `ρ ≥ 1`, always outputs a
feasible solution satisfying `C(X) ≤ ρ C*` on a promise subclass `P` in `poly(n)` runtime. -/
def IsPromisedApproxScheme {ι : Type*} (F : ConstrainedMinFamily ι)
    (P : Set ι) (ρ : ℝ)
    (outDist : ∀ I, F.Cand I → ℝ)
    (runtime : ι → ℝ) : Prop :=
  1 ≤ ρ ∧
  (∀ I ∈ P,
    ProbabilityTheory.IsProbDist (outDist I) ∧
    ∀ x, 0 < outDist I x → x ∈ F.feasible I ∧ F.cost I x ≤ ρ * F.optCost I) ∧
  ∃ (C : ℝ) (d : ℕ), 0 < C ∧ ∀ I ∈ P, runtime I ≤ C * ((F.size I : ℝ) + 1) ^ d

lemma isPromisedApproxScheme_iff {ι : Type*} {F : ConstrainedMinFamily ι}
    {P : Set ι} {ρ : ℝ} {outDist : ∀ I, F.Cand I → ℝ} {runtime : ι → ℝ} :
    IsPromisedApproxScheme F P ρ outDist runtime ↔
      1 ≤ ρ ∧
      (∀ I ∈ P,
        ProbabilityTheory.IsProbDist (outDist I) ∧
        ∀ x, 0 < outDist I x → x ∈ F.feasible I ∧ F.cost I x ≤ ρ * F.optCost I) ∧
      ∃ (C : ℝ) (d : ℕ), 0 < C ∧ ∀ I ∈ P, runtime I ≤ C * ((F.size I : ℝ) + 1) ^ d := by
  rfl

end RepairAndHeavyHitterDefs

end Papers.arxiv_2608_01121
