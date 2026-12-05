module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Van Sy Mai, Richard J. La, Abdella Battou,
   Abderrahim Amlou, Cory Nunn, "On the Swapping Capacity of a Quantum Repeater",
   arXiv:2608.11429 (v1), https://arxiv.org/abs/2608.11429v1. Original paper licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode); copyright (c) 2026 the author(s).
   Source notice: "Any mention of commercial products in this paper is for information only; it
   does not imply any recommendation or endorsement by NIST. U.S. Government work not protected
   by U.S. copyright." Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original authors or NIST is implied.
   See README.md.
-/

public import PaperLib.InformationTheory.QuantumChannel.PauliDepolarizing
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Quantum Noise Models, Memory Decoherence, Links, Swapping, and E2E Fidelity

Formalization of Section III ("Network Model") of Van Sy Mai, Richard J. La, Abdella Battou,
Abderrahim Amlou, and Cory Nunn, "On the Swapping Capacity of a Quantum Repeater"
(arXiv:2608.11429v1, `Final.tex`, lines 256–407), proved under
standard Lean axioms on canonical `Matrix` quantum channel and Bell-state carriers.

- Section III-A (Qubit Noise Models, eq. (1)): `depolarizing1q`, `dephasing1q`, `depolarizing2q`,
  `dephasing2q`, `twoQubit_depolarizing_comp_dephasing`, `dephasing2q_bellStatePsiPlus`,
  `depolarizing2q_bellStatePsiPlus`, `bellDiagonalPsi_closed_under_noise_submonoid`.
- Section III-B (Quantum Memory): `memoryChannelLM`, `memoryChannel`, `markovianDecay`,
  `gaussianDecay`.
- Section III-C (Quantum Link, eq. (3)): `linkState`, `linkState_eq_bellDiagonalPsiStateReal`,
  `isDensityMatrix_linkState`.
- Sections III-D & III-E (Swapping, E2E State and Fidelity, eq. (4)): `v02B`, `w02B`, `v02`,
  `w02`, `e2eStatePostSwap`, `e2eState`, `e2eFidelityFormula`, `re_ketBra_e2eState`,
  `re_trace_e2eState`, Markovian/Gaussian specializations, and `exists_physical_e2e_witness`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_11429

open Matrix
open scoped Kronecker MatrixOrder

private lemma mul_mem_Icc_zero_one {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) : a * b ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg ha.1 hb.1, by nlinarith [ha.1, ha.2, hb.1, hb.2]⟩

private lemma mul_mem_Icc_neg_one_one {a b : ℝ}
    (ha : a ∈ Set.Icc (-1 : ℝ) 1) (hb : b ∈ Set.Icc (-1 : ℝ) 1) : a * b ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [Set.mem_Icc, ← abs_le] at ha hb ⊢; rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg b]

private lemma ofReal_smul_mat {m n : Type*} (r : ℝ) (M : Matrix m n ℂ) : (r : ℂ) • M = r • M :=
  algebraMap_smul ℂ r M

private lemma exp_mul_four (a b c d : ℝ) :
    Real.exp a * Real.exp b * Real.exp c * Real.exp d = Real.exp (a + b + c + d) := by
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]

private lemma bellStatePsiPlus_eq_bellDiagonal :
    bellStatePsiPlus = bellDiagonalPsiStateReal 1 1 := by
  rw [bellDiagonalPsiStateReal_def, bellDiagonalPsiState_def]
  ext p q; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_one]; ring

/-! ### Qubit Noise Models -/

section QubitNoiseModels

/-- Single-qubit depolarizing channel with real survival parameter `v`. -/
def depolarizing1q (v : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  qubitDepolarizingChannelReal v ρ

/-- Explicit formula `v • ρ + ((1 - v) / 2) • 1` for `depolarizing1q` on unit-trace matrices. -/
theorem depolarizing1q_of_trace_one (v : ℝ) {ρ : Matrix (Fin 2) (Fin 2) ℂ} (hρ : ρ.trace = 1) :
    depolarizing1q v ρ = v • ρ + ((1 - v) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [depolarizing1q, qubitDepolarizingChannelReal_def, qubitDepolarizingChannel_def, hρ, mul_one,
    show (1 - (v : ℂ)) / 2 = (((1 - v) / 2 : ℝ) : ℂ) by push_cast; ring,
    ofReal_smul_mat, ofReal_smul_mat]

/-- `depolarizing1q v` preserves density matrices for `v ∈ [0, 1]`. -/
theorem isDensityMatrix_depolarizing1q {v : ℝ} {ρ : Matrix (Fin 2) (Fin 2) ℂ}
    (hρ : ρ.IsDensityMatrix) (hv : v ∈ Set.Icc (0 : ℝ) 1) : (depolarizing1q v ρ).IsDensityMatrix :=
  hρ.qubitDepolarizingChannelReal hv

/-- Single-qubit dephasing channel with real coherence parameter `w`. -/
def dephasing1q (w : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  dephasingChannelReal w ρ

/-- Explicit Pauli-Z mixture formula for `dephasing1q`. -/
theorem dephasing1q_eq (w : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    dephasing1q w ρ = ((1 + w) / 2) • ρ + ((1 - w) / 2) • (pauliMatZ * ρ * pauliMatZ) := by
  rw [dephasing1q, dephasingChannelReal_def, dephasingChannel_def,
    show (1 + (w : ℂ)) / 2 = (((1 + w) / 2 : ℝ) : ℂ) by push_cast; ring,
    show (1 - (w : ℂ)) / 2 = (((1 - w) / 2 : ℝ) : ℂ) by push_cast; ring,
    ofReal_smul_mat, ofReal_smul_mat]

/-- `dephasing1q w` preserves density matrices for `w ∈ [-1, 1]`. -/
theorem isDensityMatrix_dephasing1q {w : ℝ} {ρ : Matrix (Fin 2) (Fin 2) ℂ}
    (hρ : ρ.IsDensityMatrix) (hw : w ∈ Set.Icc (-1 : ℝ) 1) : (dephasing1q w ρ).IsDensityMatrix :=
  hρ.dephasingChannelReal hw

/-- Single-qubit depolarizing and dephasing channels commute as maps. -/
theorem depolarizing1q_comp_dephasing1q (v w : ℝ) :
    depolarizing1q v ∘ dephasing1q w = dephasing1q w ∘ depolarizing1q v := by
  funext ρ
  simp only [Function.comp_apply, depolarizing1q, dephasing1q, qubitDepolarizingChannelReal_def,
    dephasingChannelReal_def]
  exact qubitDepolarizingChannel_comm_dephasingChannel (v : ℂ) (w : ℂ) ρ

/-- Functional semigroup composition law for `depolarizing1q`. -/
theorem depolarizing1q_comp (v₁ v₂ : ℝ) :
    depolarizing1q v₁ ∘ depolarizing1q v₂ = depolarizing1q (v₁ * v₂) := by
  funext ρ
  simpa only [Function.comp_apply, depolarizing1q, qubitDepolarizingChannelReal_def,
    Complex.ofReal_mul] using qubitDepolarizingChannel_comp (v₁ : ℂ) (v₂ : ℂ) ρ

/-- Composed single-qubit depolarizing channels preserve density matrices. -/
theorem isDensityMatrix_depolarizing1q_comp {v₁ v₂ : ℝ} {ρ : Matrix (Fin 2) (Fin 2) ℂ}
    (hρ : ρ.IsDensityMatrix) (hv₁ : v₁ ∈ Set.Icc (0 : ℝ) 1) (hv₂ : v₂ ∈ Set.Icc (0 : ℝ) 1) :
    ((depolarizing1q v₁ ∘ depolarizing1q v₂) ρ).IsDensityMatrix :=
  isDensityMatrix_depolarizing1q (isDensityMatrix_depolarizing1q hρ hv₂) hv₁

/-- Functional semigroup composition law for `dephasing1q`. -/
theorem dephasing1q_comp (w₁ w₂ : ℝ) :
    dephasing1q w₁ ∘ dephasing1q w₂ = dephasing1q (w₁ * w₂) := by
  funext ρ
  simpa only [Function.comp_apply, dephasing1q, dephasingChannelReal_def,
    Complex.ofReal_mul] using dephasingChannel_comp (w₁ : ℂ) (w₂ : ℂ) ρ

/-- Composed single-qubit dephasing channels preserve density matrices. -/
theorem isDensityMatrix_dephasing1q_comp {w₁ w₂ : ℝ} {ρ : Matrix (Fin 2) (Fin 2) ℂ}
    (hρ : ρ.IsDensityMatrix) (hw₁ : w₁ ∈ Set.Icc (-1 : ℝ) 1) (hw₂ : w₂ ∈ Set.Icc (-1 : ℝ) 1) :
    ((dephasing1q w₁ ∘ dephasing1q w₂) ρ).IsDensityMatrix :=
  isDensityMatrix_dephasing1q (isDensityMatrix_dephasing1q hρ hw₂) hw₁

/-- Independent two-qubit depolarizing channel with real parameters `(v₁, v₂)`. -/
def depolarizing2q (v₁ v₂ : ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  twoQubitDepolarizingReal v₁ v₂

/-- `depolarizing2q v₁ v₂` preserves density matrices for `v₁, v₂ ∈ [0, 1]`. -/
theorem isDensityMatrix_depolarizing2q {v₁ v₂ : ℝ} {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hρ : ρ.IsDensityMatrix) (hv₁ : v₁ ∈ Set.Icc (0 : ℝ) 1) (hv₂ : v₂ ∈ Set.Icc (0 : ℝ) 1) :
    (depolarizing2q v₁ v₂ ρ).IsDensityMatrix :=
  hρ.twoQubitDepolarizingReal hv₁ hv₂

/-- Independent two-qubit dephasing channel with real parameters `(w₁, w₂)`. -/
def dephasing2q (w₁ w₂ : ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  twoQubitDephasingReal w₁ w₂

/-- `dephasing2q w₁ w₂` preserves density matrices for `w₁, w₂ ∈ [-1, 1]`. -/
theorem isDensityMatrix_dephasing2q {w₁ w₂ : ℝ} {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hρ : ρ.IsDensityMatrix) (hw₁ : w₁ ∈ Set.Icc (-1 : ℝ) 1) (hw₂ : w₂ ∈ Set.Icc (-1 : ℝ) 1) :
    (dephasing2q w₁ w₂ ρ).IsDensityMatrix :=
  hρ.twoQubitDephasingReal hw₁ hw₂

/-- Tensor product of composed depolarizing and dephasing channels factors as
`depolarizing2q v₁ v₂ ∘ₗ dephasing2q w₁ w₂`. -/
theorem twoQubit_depolarizing_comp_dephasing (v₁ v₂ w₁ w₂ : ℝ) :
    twoQubitProdChannel
        (qubitDepolarizingChannelLM (v₁ : ℂ) ∘ₗ dephasingChannelLM (w₁ : ℂ))
        (qubitDepolarizingChannelLM (v₂ : ℂ) ∘ₗ dephasingChannelLM (w₂ : ℂ)) =
      depolarizing2q v₁ v₂ ∘ₗ dephasing2q w₁ w₂ := by
  apply LinearMap.ext; intro ρ
  rw [LinearMap.comp_apply, depolarizing2q, dephasing2q, twoQubitDepolarizingReal_apply,
    twoQubitDephasingReal_apply]
  exact twoQubitProdChannel_depolarizing_comp_dephasing (v₁ : ℂ) (v₂ : ℂ) (w₁ : ℂ) (w₂ : ℂ) ρ

/-- Action of independent two-qubit dephasing on `bellStatePsiPlus`. -/
theorem dephasing2q_bellStatePsiPlus (w₁ w₂ : ℝ) :
    dephasing2q w₁ w₂ bellStatePsiPlus =
      ((1 + w₁ * w₂) / 2) • bellStatePsiPlus + ((1 - w₁ * w₂) / 2) • bellStatePsiMinus := by
  rw [dephasing2q, twoQubitDephasingReal_apply, twoQubitDephasing_bellStatePsiPlus,
    show (1 + (w₁ : ℂ) * (w₂ : ℂ)) / 2 = (((1 + w₁ * w₂) / 2 : ℝ) : ℂ) by push_cast; ring,
    show (1 - (w₁ : ℂ) * (w₂ : ℂ)) / 2 = (((1 - w₁ * w₂) / 2 : ℝ) : ℂ) by push_cast; ring,
    ofReal_smul_mat, ofReal_smul_mat]

/-- Action of independent two-qubit depolarizing on `bellStatePsiPlus`. -/
theorem depolarizing2q_bellStatePsiPlus (v₁ v₂ : ℝ) :
    depolarizing2q v₁ v₂ bellStatePsiPlus =
      (v₁ * v₂) • bellStatePsiPlus +
        ((1 - v₁ * v₂) / 4) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
  rw [depolarizing2q, twoQubitDepolarizingReal_apply, twoQubitDepolarizing_bellStatePsiPlus,
    show (1 - (v₁ : ℂ) * (v₂ : ℂ)) / 4 = (((1 - v₁ * v₂) / 4 : ℝ) : ℂ) by push_cast; ring,
    show (v₁ : ℂ) * (v₂ : ℂ) = ((v₁ * v₂ : ℝ) : ℂ) by push_cast; ring,
    ofReal_smul_mat, ofReal_smul_mat]

/-- Bilateral dephasing `(w₁, w₂)` equals unilateral `(w₁ * w₂, 1)` on `bellStatePsiPlus`. -/
theorem dephasing2q_bellStatePsiPlus_eq_single (w₁ w₂ : ℝ) :
    dephasing2q (w₁ * w₂) 1 bellStatePsiPlus = dephasing2q w₁ w₂ bellStatePsiPlus := by
  rw [dephasing2q_bellStatePsiPlus, dephasing2q_bellStatePsiPlus, mul_one]

/-- Bilateral depolarizing `(v₁, v₂)` equals unilateral `(v₁ * v₂, 1)` on `bellStatePsiPlus`. -/
theorem depolarizing2q_bellStatePsiPlus_eq_single (v₁ v₂ : ℝ) :
    depolarizing2q (v₁ * v₂) 1 bellStatePsiPlus = depolarizing2q v₁ v₂ bellStatePsiPlus := by
  rw [depolarizing2q_bellStatePsiPlus, depolarizing2q_bellStatePsiPlus, mul_one]

/-- Action of `dephasing2q` on `bellDiagonalPsiStateReal`. -/
theorem dephasing2q_bellDiagonalPsiStateReal (w₁ w₂ v w : ℝ) :
    dephasing2q w₁ w₂ (bellDiagonalPsiStateReal v w) =
      bellDiagonalPsiStateReal v (w * w₁ * w₂) := by
  rw [dephasing2q, twoQubitDephasingReal_apply, bellDiagonalPsiStateReal_def,
    bellDiagonalPsiStateReal_def, twoQubitDephasing_bellDiagonalPsiState]
  congr 1; push_cast; ring

/-- Action of `depolarizing2q` on `bellDiagonalPsiStateReal`. -/
theorem depolarizing2q_bellDiagonalPsiStateReal (v₁ v₂ v w : ℝ) :
    depolarizing2q v₁ v₂ (bellDiagonalPsiStateReal v w) =
      bellDiagonalPsiStateReal (v * v₁ * v₂) w := by
  rw [depolarizing2q, twoQubitDepolarizingReal_apply, bellDiagonalPsiStateReal_def,
    bellDiagonalPsiStateReal_def, twoQubitDepolarizing_bellDiagonalPsiState]
  congr 1; push_cast; ring

/-- Combined action of two-qubit depolarizing and dephasing on `bellStatePsiPlus`. -/
theorem depolarizing2q_comp_dephasing2q_bellStatePsiPlus (v₁ v₂ w₁ w₂ : ℝ) :
    depolarizing2q v₁ v₂ (dephasing2q w₁ w₂ bellStatePsiPlus) =
      bellDiagonalPsiStateReal (v₁ * v₂) (w₁ * w₂) := by
  rw [bellStatePsiPlus_eq_bellDiagonal, dephasing2q_bellDiagonalPsiStateReal,
    depolarizing2q_bellDiagonalPsiStateReal, one_mul, one_mul]

/-- Predicate that a two-qubit matrix lies in the `{|Ψ⁺⟩, |Ψ⁻⟩}` Bell-diagonal family. -/
def IsBellDiagonalPsi (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Prop :=
  ∃ v w : ℝ, ρ = bellDiagonalPsiStateReal v w

/-- `bellStatePsiPlus` lies in the Bell-diagonal family (`v = 1, w = 1`). -/
theorem isBellDiagonalPsi_bellStatePsiPlus : IsBellDiagonalPsi bellStatePsiPlus :=
  ⟨1, 1, bellStatePsiPlus_eq_bellDiagonal⟩

/-- The Bell-diagonal family is closed under any finite composition of independent two-qubit
depolarizing and dephasing channels. -/
theorem bellDiagonalPsi_closed_under_noise_submonoid
    {Φ : Module.End ℂ (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)}
    (hΦ : Φ ∈ Submonoid.closure
      (Set.range (fun p : ℝ × ℝ ↦ depolarizing2q p.1 p.2) ∪
       Set.range (fun p : ℝ × ℝ ↦ dephasing2q p.1 p.2)))
    {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hρ : IsBellDiagonalPsi ρ) :
    IsBellDiagonalPsi (Φ ρ) := by
  induction hΦ using Submonoid.closure_induction generalizing ρ with
  | mem Ψ hΨ =>
      rcases hρ with ⟨v, w, rfl⟩
      rcases hΨ with ⟨⟨v₁, v₂⟩, rfl⟩ | ⟨⟨w₁, w₂⟩, rfl⟩
      · exact ⟨v * v₁ * v₂, w, depolarizing2q_bellDiagonalPsiStateReal v₁ v₂ v w⟩
      · exact ⟨v, w * w₁ * w₂, dephasing2q_bellDiagonalPsiStateReal w₁ w₂ v w⟩
  | one => exact hρ
  | mul Ψ₁ Ψ₂ _ _ ih₁ ih₂ => exact ih₁ (ih₂ hρ)

end QubitNoiseModels

/-! ### Quantum Memory Decoherence -/

section QuantumMemory

/-- Time-dependent quantum memory decoherence channel as a `ℂ`-linear single-qubit map. -/
def memoryChannelLM (v w : ℝ → ℝ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  qubitDepolarizingChannelLM (v t : ℂ) ∘ₗ dephasingChannelLM (w t : ℂ)

/-- Time-dependent quantum memory decoherence channel applied to a single-qubit state `ρ`. -/
def memoryChannel (v w : ℝ → ℝ) (t : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  depolarizing1q (v t) (dephasing1q (w t) ρ)

/-- Evaluating `memoryChannelLM` agrees with `memoryChannel`. -/
@[simp]
theorem memoryChannelLM_apply (v w : ℝ → ℝ) (t : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    memoryChannelLM v w t ρ = memoryChannel v w t ρ := by
  rw [memoryChannelLM, LinearMap.comp_apply, qubitDepolarizingChannelLM_apply,
    dephasingChannelLM_apply, memoryChannel, depolarizing1q, dephasing1q,
    qubitDepolarizingChannelReal_def, dephasingChannelReal_def]

/-- `memoryChannel` preserves density matrices whenever `v t ∈ [0, 1]` and `w t ∈ [-1, 1]`. -/
theorem isDensityMatrix_memoryChannel {v w : ℝ → ℝ} {t : ℝ} {ρ : Matrix (Fin 2) (Fin 2) ℂ}
    (hρ : ρ.IsDensityMatrix) (hv : v t ∈ Set.Icc (0 : ℝ) 1) (hw : w t ∈ Set.Icc (-1 : ℝ) 1) :
    (memoryChannel v w t ρ).IsDensityMatrix :=
  isDensityMatrix_depolarizing1q (isDensityMatrix_dephasing1q hρ hw) hv

/-- Markovian exponential decay profile `t ↦ exp (-μ * t)`. -/
def markovianDecay (μ t : ℝ) : ℝ := Real.exp (-μ * t)

/-- Definitional expansion of `markovianDecay`. -/
theorem markovianDecay_def (μ t : ℝ) : markovianDecay μ t = Real.exp (-μ * t) := rfl

/-- `markovianDecay` is strictly positive. -/
theorem markovianDecay_pos (μ t : ℝ) : 0 < markovianDecay μ t := Real.exp_pos _

/-- `markovianDecay μ t` lies in `[0, 1]` for `μ ≥ 0` and `t ≥ 0`. -/
theorem markovianDecay_mem_Icc {μ t : ℝ} (hμ : 0 ≤ μ) (ht : 0 ≤ t) :
    markovianDecay μ t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(markovianDecay_pos μ t).le, Real.exp_le_one_iff.mpr (by nlinarith)⟩

/-- `markovianDecay` equals `1` at `t = 0`. -/
@[simp]
theorem markovianDecay_zero (μ : ℝ) : markovianDecay μ 0 = 1 := by simp [markovianDecay]

/-- `markovianDecay μ` is antitone on `[0, ∞)` for `μ ≥ 0`. -/
theorem markovianDecay_antitoneOn {μ : ℝ} (hμ : 0 ≤ μ) :
    AntitoneOn (markovianDecay μ) (Set.Ici 0) :=
  fun _ _ _ _ ht ↦ Real.exp_le_exp.mpr (by nlinarith)

/-- Semigroup additivity of `markovianDecay`. -/
theorem markovianDecay_add (μ t₁ t₂ : ℝ) :
    markovianDecay μ (t₁ + t₂) = markovianDecay μ t₁ * markovianDecay μ t₂ := by
  rw [markovianDecay, markovianDecay, markovianDecay, ← Real.exp_add]; congr 1; ring

/-- Markovian memory decoherence satisfies the time-semigroup composition law. -/
theorem memoryChannel_markovian_comp (μ γ t₁ t₂ : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    memoryChannel (markovianDecay μ) (markovianDecay γ) t₁
        (memoryChannel (markovianDecay μ) (markovianDecay γ) t₂ ρ) =
      memoryChannel (markovianDecay μ) (markovianDecay γ) (t₁ + t₂) ρ := by
  have hc := congr_fun (depolarizing1q_comp_dephasing1q
    (markovianDecay μ t₂) (markovianDecay γ t₁)) (dephasing1q (markovianDecay γ t₂) ρ)
  have hv := congr_fun (depolarizing1q_comp (markovianDecay μ t₁) (markovianDecay μ t₂))
    (dephasing1q (markovianDecay γ t₁) (dephasing1q (markovianDecay γ t₂) ρ))
  have hw := congr_fun (dephasing1q_comp (markovianDecay γ t₁) (markovianDecay γ t₂)) ρ
  simp only [Function.comp_apply] at hc hv hw
  rw [memoryChannel, memoryChannel, ← hc, hv, hw, ← markovianDecay_add, ← markovianDecay_add,
    memoryChannel]

/-- Gaussian decay profile `t ↦ exp (-(γ ^ 2 * t ^ 2))` for slow environmental fluctuations. -/
def gaussianDecay (γ t : ℝ) : ℝ := Real.exp (-(γ ^ 2 * t ^ 2))

/-- Definitional expansion of `gaussianDecay`. -/
theorem gaussianDecay_def (γ t : ℝ) : gaussianDecay γ t = Real.exp (-(γ ^ 2 * t ^ 2)) := rfl

/-- `gaussianDecay` is strictly positive. -/
theorem gaussianDecay_pos (γ t : ℝ) : 0 < gaussianDecay γ t := Real.exp_pos _

/-- `gaussianDecay γ t` lies in `[0, 1]` for all `γ, t`. -/
theorem gaussianDecay_mem_Icc (γ t : ℝ) : gaussianDecay γ t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(gaussianDecay_pos γ t).le, Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg γ, sq_nonneg t])⟩

/-- `gaussianDecay` equals `1` at `t = 0`. -/
@[simp]
theorem gaussianDecay_zero (γ : ℝ) : gaussianDecay γ 0 = 1 := by simp [gaussianDecay]

/-- `gaussianDecay γ` is antitone on `[0, ∞)` for every `γ`. -/
theorem gaussianDecay_antitoneOn (γ : ℝ) : AntitoneOn (gaussianDecay γ) (Set.Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ ht
  have hsq : t₁ ^ 2 ≤ t₂ ^ 2 := by nlinarith [Set.mem_Ici.mp ht₁, Set.mem_Ici.mp ht₂]
  exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg γ])

end QuantumMemory

/-! ### Heralded Elementary Quantum Link -/

section QuantumLink

/-- Heralded memory-memory state of an elementary quantum link after photonic BSM and memory
decoherence for duration `t`. -/
def linkState (v_i w_i v_j w_j : ℝ → ℝ) (vB wB t : ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  twoQubitProdChannel (memoryChannelLM v_i w_i t) (memoryChannelLM v_j w_j t)
    (depolarizing2q vB 1 (dephasing2q wB 1 bellStatePsiPlus))

/-- Closed-form Bell-diagonal representation of `linkState`. -/
theorem linkState_eq_bellDiagonalPsiStateReal (v_i w_i v_j w_j : ℝ → ℝ) (vB wB t : ℝ) :
    linkState v_i w_i v_j w_j vB wB t =
      bellDiagonalPsiStateReal (v_i t * v_j t * vB) (w_i t * w_j t * wB) := by
  rw [linkState, memoryChannelLM, memoryChannelLM, twoQubit_depolarizing_comp_dephasing,
    LinearMap.comp_apply, depolarizing2q_comp_dephasing2q_bellStatePsiPlus, mul_one, mul_one,
    dephasing2q_bellDiagonalPsiStateReal, depolarizing2q_bellDiagonalPsiStateReal]
  congr 1 <;> ring

/-- `linkState` is a valid two-qubit density matrix under valid noise parameter ranges. -/
theorem isDensityMatrix_linkState {v_i w_i v_j w_j : ℝ → ℝ} {vB wB t : ℝ}
    (hvi : v_i t ∈ Set.Icc (0 : ℝ) 1) (hvj : v_j t ∈ Set.Icc (0 : ℝ) 1)
    (hvB : vB ∈ Set.Icc (0 : ℝ) 1) (hwi : w_i t ∈ Set.Icc (-1 : ℝ) 1)
    (hwj : w_j t ∈ Set.Icc (-1 : ℝ) 1) (hwB : wB ∈ Set.Icc (-1 : ℝ) 1) :
    (linkState v_i w_i v_j w_j vB wB t).IsDensityMatrix := by
  rw [linkState_eq_bellDiagonalPsiStateReal]
  exact isDensityMatrix_bellDiagonalPsiStateReal
    (mul_mem_Icc_zero_one (mul_mem_Icc_zero_one hvi hvj) hvB)
    (mul_mem_Icc_neg_one_one (mul_mem_Icc_neg_one_one hwi hwj) hwB)

end QuantumLink

/-! ### Entanglement Swapping, End-to-End State, and Fidelity -/

section EntanglementSwappingAndFidelity

/-- Effective post-swap depolarizing parameter `v01B * v12B * v1 a1L * v1 a1R * β1`. -/
def v02B (v01B v12B : ℝ) (v1 : ℝ → ℝ) (a1L a1R β1 : ℝ) : ℝ := v01B * v12B * v1 a1L * v1 a1R * β1

/-- Definitional expansion of `v02B`. -/
theorem v02B_def (v01B v12B : ℝ) (v1 : ℝ → ℝ) (a1L a1R β1 : ℝ) :
    v02B v01B v12B v1 a1L a1R β1 = v01B * v12B * v1 a1L * v1 a1R * β1 := rfl

/-- Effective post-swap dephasing parameter `w01B * w12B * w1 a1L * w1 a1R`. -/
def w02B (w01B w12B : ℝ) (w1 : ℝ → ℝ) (a1L a1R : ℝ) : ℝ := w01B * w12B * w1 a1L * w1 a1R

/-- Definitional expansion of `w02B`. -/
theorem w02B_def (w01B w12B : ℝ) (w1 : ℝ → ℝ) (a1L a1R : ℝ) :
    w02B w01B w12B w1 a1L a1R = w01B * w12B * w1 a1L * w1 a1R := rfl

/-- End-to-end depolarizing parameter incorporating end-node qubit ages `(a0R, a2L)`. -/
def v02 (v0 v1 v2 : ℝ → ℝ) (v01B v12B β1 a0R a1L a1R a2L : ℝ) : ℝ :=
  v0 a0R * v2 a2L * v02B v01B v12B v1 a1L a1R β1

/-- Definitional expansion of `v02`. -/
theorem v02_def (v0 v1 v2 : ℝ → ℝ) (v01B v12B β1 a0R a1L a1R a2L : ℝ) :
    v02 v0 v1 v2 v01B v12B β1 a0R a1L a1R a2L =
      v0 a0R * v2 a2L * v02B v01B v12B v1 a1L a1R β1 := rfl

/-- End-to-end dephasing parameter incorporating end-node qubit ages `(a0R, a2L)`. -/
def w02 (w0 w1 w2 : ℝ → ℝ) (w01B w12B a0R a1L a1R a2L : ℝ) : ℝ :=
  w0 a0R * w2 a2L * w02B w01B w12B w1 a1L a1R

/-- Definitional expansion of `w02`. -/
theorem w02_def (w0 w1 w2 : ℝ → ℝ) (w01B w12B a0R a1L a1R a2L : ℝ) :
    w02 w0 w1 w2 w01B w12B a0R a1L a1R a2L =
      w0 a0R * w2 a2L * w02B w01B w12B w1 a1L a1R := rfl

/-- End-to-end entangled state at post-swap elapsed time `t`. -/
def e2eStatePostSwap (v0 v1 v2 w0 w1 w2 : ℝ → ℝ) (v01B v12B w01B w12B β1 a1L a1R t : ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  depolarizing2q (v0 t * v2 t * v02B v01B v12B v1 a1L a1R β1) 1
    (dephasing2q (w0 t * w2 t * w02B w01B w12B w1 a1L a1R) 1 bellStatePsiPlus)

/-- Heralded end-to-end two-qubit state `ρ₀₂` at end-node qubit ages `(a0R, a2L)`. -/
def e2eState (v0 v1 v2 w0 w1 w2 : ℝ → ℝ) (v01B v12B w01B w12B β1 a0R a1L a1R a2L : ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  twoQubitProdChannel (memoryChannelLM v0 w0 a0R) (memoryChannelLM v2 w2 a2L)
    (depolarizing2q (v02B v01B v12B v1 a1L a1R β1) 1
      (dephasing2q (w02B w01B w12B w1 a1L a1R) 1 bellStatePsiPlus))

/-- Closed-form end-to-end Bell fidelity `(1 + v * (1 + 2 * w)) / 4`. -/
def e2eFidelityFormula (v w : ℝ) : ℝ := (1 + v * (1 + 2 * w)) / 4

/-- Definitional expansion of `e2eFidelityFormula`. -/
theorem e2eFidelityFormula_def (v w : ℝ) :
    e2eFidelityFormula v w = (1 + v * (1 + 2 * w)) / 4 := rfl

section E2EProperties

variable (v0 v1 v2 w0 w1 w2 : ℝ → ℝ) (v01B v12B w01B w12B β1 a0R a1L a1R a2L t : ℝ)

/-- `e2eStatePostSwap` equals `bellDiagonalPsiStateReal` with post-swap parameters. -/
theorem e2eStatePostSwap_eq_bellDiagonalPsiStateReal :
    e2eStatePostSwap v0 v1 v2 w0 w1 w2 v01B v12B w01B w12B β1 a1L a1R t =
      bellDiagonalPsiStateReal (v0 t * v2 t * v02B v01B v12B v1 a1L a1R β1)
        (w0 t * w2 t * w02B w01B w12B w1 a1L a1R) := by
  rw [e2eStatePostSwap, depolarizing2q_comp_dephasing2q_bellStatePsiPlus, mul_one, mul_one]

/-- `e2eState` equals `bellDiagonalPsiStateReal (v02 ...) (w02 ...)`. -/
theorem e2eState_eq_bellDiagonalPsiStateReal :
    e2eState v0 v1 v2 w0 w1 w2 v01B v12B w01B w12B β1 a0R a1L a1R a2L =
      bellDiagonalPsiStateReal (v02 v0 v1 v2 v01B v12B β1 a0R a1L a1R a2L)
        (w02 w0 w1 w2 w01B w12B a0R a1L a1R a2L) := by
  rw [e2eState, memoryChannelLM, memoryChannelLM, twoQubit_depolarizing_comp_dephasing,
    LinearMap.comp_apply, depolarizing2q_comp_dephasing2q_bellStatePsiPlus, mul_one, mul_one,
    dephasing2q_bellDiagonalPsiStateReal, depolarizing2q_bellDiagonalPsiStateReal]
  dsimp only [v02, w02]; congr 1 <;> ring

/-- Explicit Bell-mixture expansion of the heralded end-to-end state `e2eState`. -/
theorem e2eState_eq_expanded :
    let v := v02 v0 v1 v2 v01B v12B β1 a0R a1L a1R a2L
    let w := w02 w0 w1 w2 w01B w12B a0R a1L a1R a2L
    e2eState v0 v1 v2 w0 w1 w2 v01B v12B w01B w12B β1 a0R a1L a1R a2L =
      v • (((1 + w) / 2) • bellStatePsiPlus + ((1 - w) / 2) • bellStatePsiMinus) +
        ((1 - v) / 4) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
  intro v w
  rw [e2eState_eq_bellDiagonalPsiStateReal, bellDiagonalPsiStateReal_def, bellDiagonalPsiState_def,
    show (1 + (w : ℂ)) / 2 = (((1 + w) / 2 : ℝ) : ℂ) by push_cast; ring,
    show (1 - (w : ℂ)) / 2 = (((1 - w) / 2 : ℝ) : ℂ) by push_cast; ring,
    show (1 - (v : ℂ)) / 4 = (((1 - v) / 4 : ℝ) : ℂ) by push_cast; ring,
    ofReal_smul_mat, ofReal_smul_mat, ofReal_smul_mat, ofReal_smul_mat]

/-- `e2eState` is a valid density matrix under valid depolarizing and dephasing parameters. -/
theorem isDensityMatrix_e2eState {v0 v1 v2 w0 w1 w2 : ℝ → ℝ}
    {v01B v12B w01B w12B β1 a0R a1L a1R a2L : ℝ}
    (hv0 : v0 a0R ∈ Set.Icc (0 : ℝ) 1) (hv2 : v2 a2L ∈ Set.Icc (0 : ℝ) 1)
    (hv01 : v01B ∈ Set.Icc (0 : ℝ) 1) (hv12 : v12B ∈ Set.Icc (0 : ℝ) 1)
    (hv1L : v1 a1L ∈ Set.Icc (0 : ℝ) 1) (hv1R : v1 a1R ∈ Set.Icc (0 : ℝ) 1)
    (hβ : β1 ∈ Set.Icc (0 : ℝ) 1)
    (hw0 : w0 a0R ∈ Set.Icc (-1 : ℝ) 1) (hw2 : w2 a2L ∈ Set.Icc (-1 : ℝ) 1)
    (hw01 : w01B ∈ Set.Icc (-1 : ℝ) 1) (hw12 : w12B ∈ Set.Icc (-1 : ℝ) 1)
    (hw1L : w1 a1L ∈ Set.Icc (-1 : ℝ) 1) (hw1R : w1 a1R ∈ Set.Icc (-1 : ℝ) 1) :
    (e2eState v0 v1 v2 w0 w1 w2 v01B v12B w01B w12B β1 a0R a1L a1R a2L).IsDensityMatrix := by
  rw [e2eState_eq_bellDiagonalPsiStateReal]
  exact isDensityMatrix_bellDiagonalPsiStateReal
    (mul_mem_Icc_zero_one (mul_mem_Icc_zero_one hv0 hv2) (mul_mem_Icc_zero_one
      (mul_mem_Icc_zero_one (mul_mem_Icc_zero_one (mul_mem_Icc_zero_one hv01 hv12) hv1L) hv1R) hβ))
    (mul_mem_Icc_neg_one_one (mul_mem_Icc_neg_one_one hw0 hw2) (mul_mem_Icc_neg_one_one
      (mul_mem_Icc_neg_one_one (mul_mem_Icc_neg_one_one hw01 hw12) hw1L) hw1R))

/-- Exact complex equality between `⟨Ψ⁺|ρ|Ψ⁺⟩` and `Tr(ρ_{Ψ⁺} ρ)` for any two-qubit matrix `ρ`. -/
theorem dotProduct_bellKetPsiPlus_eq_trace (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    star bellKetPsiPlus ⬝ᵥ (ρ *ᵥ bellKetPsiPlus) = (bellStatePsiPlus * ρ).trace := by
  simp only [dotProduct, mulVec, Pi.star_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    bellStatePsiPlus_def, Matrix.vecMulVec, Matrix.of_apply]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Exact complex trace overlap of `bellStatePsiPlus` with `bellDiagonalPsiStateReal v w`. -/
theorem trace_bellStatePsiPlus_mul_bellDiagonalPsiStateReal (v w : ℝ) :
    (bellStatePsiPlus * bellDiagonalPsiStateReal v w).trace = (e2eFidelityFormula v w : ℂ) := by
  rw [bellDiagonalPsiStateReal_def, bellDiagonalPsiState_def, e2eFidelityFormula]
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, trace_add, trace_smul,
    trace_bellStatePsiPlus_mul_self, trace_bellStatePsiPlus_mul_bellStatePsiMinus,
    trace_bellStatePsiPlus, smul_eq_mul]
  push_cast; ring

/-- Exact complex ket-bra end-to-end fidelity `⟨Ψ⁺|ρ₀₂|Ψ⁺⟩`. -/
theorem ketBra_e2eState :
    star bellKetPsiPlus ⬝ᵥ (e2eState v0 v1 v2 w0 w1 w2 v01B v12B w01B w12B β1 a0R a1L a1R a2L *ᵥ
        bellKetPsiPlus) =
      (e2eFidelityFormula (v02 v0 v1 v2 v01B v12B β1 a0R a1L a1R a2L)
        (w02 w0 w1 w2 w01B w12B a0R a1L a1R a2L) : ℂ) := by
  rw [dotProduct_bellKetPsiPlus_eq_trace, e2eState_eq_bellDiagonalPsiStateReal,
    trace_bellStatePsiPlus_mul_bellDiagonalPsiStateReal]

/-- Real part of the ket-bra end-to-end fidelity equals `e2eFidelityFormula v02 w02`. -/
theorem re_ketBra_e2eState :
    (star bellKetPsiPlus ⬝ᵥ (e2eState v0 v1 v2 w0 w1 w2 v01B v12B w01B w12B β1 a0R a1L a1R a2L *ᵥ
        bellKetPsiPlus)).re =
      e2eFidelityFormula (v02 v0 v1 v2 v01B v12B β1 a0R a1L a1R a2L)
        (w02 w0 w1 w2 w01B w12B a0R a1L a1R a2L) := by
  rw [ketBra_e2eState, Complex.ofReal_re]

/-- The ket-bra end-to-end fidelity has zero imaginary part. -/
theorem im_ketBra_e2eState :
    (star bellKetPsiPlus ⬝ᵥ (e2eState v0 v1 v2 w0 w1 w2 v01B v12B w01B w12B β1 a0R a1L a1R a2L *ᵥ
        bellKetPsiPlus)).im = 0 := by
  rw [ketBra_e2eState, Complex.ofReal_im]

/-- Trace form of the end-to-end fidelity equals `e2eFidelityFormula v02 w02`. -/
theorem re_trace_e2eState :
    ((bellStatePsiPlus *
        e2eState v0 v1 v2 w0 w1 w2 v01B v12B w01B w12B β1 a0R a1L a1R a2L).trace).re =
      e2eFidelityFormula (v02 v0 v1 v2 v01B v12B β1 a0R a1L a1R a2L)
        (w02 w0 w1 w2 w01B w12B a0R a1L a1R a2L) := by
  rw [e2eState_eq_bellDiagonalPsiStateReal]
  exact re_trace_bellStatePsiPlus_mul_bellDiagonalPsiStateReal _ _

end E2EProperties

/-- `e2eFidelityFormula v w ∈ [0, 1]` whenever `v ∈ [0, 1]` and `w ∈ [-1, 1]`. -/
theorem e2eFidelityFormula_mem_Icc_of_Icc {v w : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (hw : w ∈ Set.Icc (-1 : ℝ) 1) :
    e2eFidelityFormula v w ∈ Set.Icc (0 : ℝ) 1 := by
  rw [e2eFidelityFormula, Set.mem_Icc]; constructor <;> nlinarith [hv.1, hv.2, hw.1, hw.2]

/-- `e2eFidelityFormula v w ∈ [1 / 4, 1]` (hence in `[0, 1]`) whenever `v, w ∈ [0, 1]`. -/
theorem e2eFidelityFormula_mem_Icc {v w : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    e2eFidelityFormula v w ∈ Set.Icc (1 / 4 : ℝ) 1 := by
  rw [e2eFidelityFormula, Set.mem_Icc]; constructor <;> nlinarith [hv.1, hv.2, hw.1, hw.2]

/-- `e2eFidelityFormula` is monotonically increasing in `v` for `w ≥ -1 / 2`. -/
theorem e2eFidelityFormula_mono_left {v₁ v₂ w : ℝ} (hv : v₁ ≤ v₂) (hw : -1 / 2 ≤ w) :
    e2eFidelityFormula v₁ w ≤ e2eFidelityFormula v₂ w := by
  rw [e2eFidelityFormula, e2eFidelityFormula]; nlinarith

/-- `e2eFidelityFormula` is monotonically increasing in `w` for `v ≥ 0`. -/
theorem e2eFidelityFormula_mono_right {v w₁ w₂ : ℝ} (hv : 0 ≤ v) (hw : w₁ ≤ w₂) :
    e2eFidelityFormula v w₁ ≤ e2eFidelityFormula v w₂ := by
  rw [e2eFidelityFormula, e2eFidelityFormula]; nlinarith

/-- Joint monotonicity of `e2eFidelityFormula` in `(v, w)` on `[0, ∞) × [0, ∞)`. -/
theorem e2eFidelityFormula_mono {v₁ v₂ w₁ w₂ : ℝ}
    (hv₁ : 0 ≤ v₁) (hv : v₁ ≤ v₂) (hw₂ : 0 ≤ w₂) (hw : w₁ ≤ w₂) :
    e2eFidelityFormula v₁ w₁ ≤ e2eFidelityFormula v₂ w₂ :=
  (e2eFidelityFormula_mono_right hv₁ hw).trans (e2eFidelityFormula_mono_left hv (by linarith))

section DecaySpecializations

variable (μ0 μ1 μ2 γ0 γ1 γ2 v01B v12B w01B w12B β1 a0R a1L a1R a2L : ℝ)

/-- Markovian specialization of `v02`. -/
theorem v02_markovian :
    v02 (markovianDecay μ0) (markovianDecay μ1) (markovianDecay μ2) v01B v12B β1 a0R a1L a1R a2L =
      v01B * v12B * β1 * Real.exp (-(μ0 * a0R + μ2 * a2L + μ1 * (a1L + a1R))) := by
  have hexp := exp_mul_four (-μ0 * a0R) (-μ2 * a2L) (-μ1 * a1L) (-μ1 * a1R)
  rw [show -μ0 * a0R + -μ2 * a2L + -μ1 * a1L + -μ1 * a1R =
    -(μ0 * a0R + μ2 * a2L + μ1 * (a1L + a1R)) by ring] at hexp
  dsimp only [v02, v02B, markovianDecay]; rw [← hexp]; ring

/-- Markovian specialization of `w02`. -/
theorem w02_markovian :
    w02 (markovianDecay γ0) (markovianDecay γ1) (markovianDecay γ2) w01B w12B a0R a1L a1R a2L =
      w01B * w12B * Real.exp (-(γ0 * a0R + γ2 * a2L + γ1 * (a1L + a1R))) := by
  have hexp := exp_mul_four (-γ0 * a0R) (-γ2 * a2L) (-γ1 * a1L) (-γ1 * a1R)
  rw [show -γ0 * a0R + -γ2 * a2L + -γ1 * a1L + -γ1 * a1R =
    -(γ0 * a0R + γ2 * a2L + γ1 * (a1L + a1R)) by ring] at hexp
  dsimp only [w02, w02B, markovianDecay]; rw [← hexp]; ring

/-- End-to-end fidelity under Markovian memory depolarizing and dephasing decay. -/
theorem re_trace_e2eState_markovian :
    ((bellStatePsiPlus * e2eState (markovianDecay μ0) (markovianDecay μ1) (markovianDecay μ2)
        (markovianDecay γ0) (markovianDecay γ1) (markovianDecay γ2)
        v01B v12B w01B w12B β1 a0R a1L a1R a2L).trace).re =
      e2eFidelityFormula
        (v01B * v12B * β1 * Real.exp (-(μ0 * a0R + μ2 * a2L + μ1 * (a1L + a1R))))
        (w01B * w12B * Real.exp (-(γ0 * a0R + γ2 * a2L + γ1 * (a1L + a1R)))) := by
  rw [re_trace_e2eState, v02_markovian, w02_markovian]

/-- Gaussian specialization of `w02`. -/
theorem w02_gaussian :
    w02 (gaussianDecay γ0) (gaussianDecay γ1) (gaussianDecay γ2) w01B w12B a0R a1L a1R a2L =
      w01B * w12B *
        Real.exp (-(γ0 ^ 2 * a0R ^ 2 + γ2 ^ 2 * a2L ^ 2 + γ1 ^ 2 * (a1L ^ 2 + a1R ^ 2))) := by
  have hexp := exp_mul_four (-(γ0 ^ 2 * a0R ^ 2)) (-(γ2 ^ 2 * a2L ^ 2))
    (-(γ1 ^ 2 * a1L ^ 2)) (-(γ1 ^ 2 * a1R ^ 2))
  rw [show -(γ0 ^ 2 * a0R ^ 2) + -(γ2 ^ 2 * a2L ^ 2) + -(γ1 ^ 2 * a1L ^ 2) +
    -(γ1 ^ 2 * a1R ^ 2) =
    -(γ0 ^ 2 * a0R ^ 2 + γ2 ^ 2 * a2L ^ 2 + γ1 ^ 2 * (a1L ^ 2 + a1R ^ 2)) by ring] at hexp
  dsimp only [w02, w02B, gaussianDecay]; rw [← hexp]; ring

/-- End-to-end fidelity under Markovian depolarizing and Gaussian memory dephasing decay. -/
theorem re_trace_e2eState_gaussian :
    ((bellStatePsiPlus * e2eState (markovianDecay μ0) (markovianDecay μ1) (markovianDecay μ2)
        (gaussianDecay γ0) (gaussianDecay γ1) (gaussianDecay γ2)
        v01B v12B w01B w12B β1 a0R a1L a1R a2L).trace).re =
      e2eFidelityFormula
        (v01B * v12B * β1 * Real.exp (-(μ0 * a0R + μ2 * a2L + μ1 * (a1L + a1R))))
        (w01B * w12B *
          Real.exp (-(γ0 ^ 2 * a0R ^ 2 + γ2 ^ 2 * a2L ^ 2 + γ1 ^ 2 * (a1L ^ 2 + a1R ^ 2)))) := by
  rw [re_trace_e2eState, v02_markovian, w02_gaussian]

end DecaySpecializations

/-- Concrete physical non-vacuity witness for the three-node repeater noise model with fiber
dephasing `w01B = exp (-32 / 500)`, `w12B = exp (-18 / 500)`, depolarizing `v01B = 97 / 100`,
`v12B = 98 / 100`, `β1 = 1`, Markovian dephasing rates `(5, 10, 10)`, and millisecond-scale qubit
ages, showing `IsDensityMatrix`, distinctness from pure/maximally-mixed states, and fidelity
strictly in `(1 / 2, 1)` (hence in `(1 / 4, 1]`). -/
theorem exists_physical_e2e_witness :
    let ρ := e2eState (markovianDecay 0) (markovianDecay 0) (markovianDecay 0)
      (markovianDecay 5) (markovianDecay 10) (markovianDecay 10)
      (97 / 100) (98 / 100) (Real.exp (-32 / 500)) (Real.exp (-18 / 500))
      1 (2 / 1000) (1 / 1000) (1 / 1000) (2 / 1000)
    ρ.IsDensityMatrix ∧ ρ ≠ bellStatePsiPlus ∧
      ρ ≠ (4⁻¹ : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) ∧
      ((bellStatePsiPlus * ρ).trace).re ∈ Set.Ioc (1 / 4 : ℝ) 1 ∧
      1 / 2 < ((bellStatePsiPlus * ρ).trace).re := by
  dsimp only
  set ρ := e2eState (markovianDecay 0) (markovianDecay 0) (markovianDecay 0)
    (markovianDecay 5) (markovianDecay 10) (markovianDecay 10)
    (97 / 100) (98 / 100) (Real.exp (-32 / 500)) (Real.exp (-18 / 500))
    1 (2 / 1000) (1 / 1000) (1 / 1000) (2 / 1000)
  have hneg : ∀ {x : ℝ}, x ∈ Set.Icc (0 : ℝ) 1 → x ∈ Set.Icc (-1 : ℝ) 1 :=
    fun hx ↦ ⟨by linarith [hx.1], hx.2⟩
  have hdm : ρ.IsDensityMatrix :=
    isDensityMatrix_e2eState (markovianDecay_mem_Icc le_rfl (by norm_num))
      (markovianDecay_mem_Icc le_rfl (by norm_num)) (by norm_num) (by norm_num)
      (markovianDecay_mem_Icc le_rfl (by norm_num)) (markovianDecay_mem_Icc le_rfl (by norm_num))
      (by norm_num) (hneg (markovianDecay_mem_Icc (by norm_num) (by norm_num)))
      (hneg (markovianDecay_mem_Icc (by norm_num) (by norm_num)))
      ⟨by linarith [Real.exp_pos (-32 / 500 : ℝ)], Real.exp_le_one_iff.mpr (by norm_num)⟩
      ⟨by linarith [Real.exp_pos (-18 / 500 : ℝ)], Real.exp_le_one_iff.mpr (by norm_num)⟩
      (hneg (markovianDecay_mem_Icc (by norm_num) (by norm_num)))
      (hneg (markovianDecay_mem_Icc (by norm_num) (by norm_num)))
  have hfid_eq : ((bellStatePsiPlus * ρ).trace).re =
      e2eFidelityFormula (97 / 100 * (98 / 100)) (Real.exp (-3 / 20)) := by
    rw [re_trace_e2eState_markovian,
      show (97 / 100 : ℝ) * (98 / 100) * 1 *
        Real.exp (-(0 * (2 / 1000) + 0 * (2 / 1000) + 0 * (1 / 1000 + 1 / 1000))) =
        97 / 100 * (98 / 100) by norm_num,
      show Real.exp (-32 / 500) * Real.exp (-18 / 500) *
        Real.exp (-(5 * (2 / 1000) + 10 * (2 / 1000) + 10 * (1 / 1000 + 1 / 1000))) =
        Real.exp (-3 / 20) by rw [← Real.exp_add, ← Real.exp_add]; congr 1; norm_num]
  have hlo : (17 / 20 : ℝ) ≤ Real.exp (-3 / 20) := by linarith [Real.add_one_le_exp (-3 / 20)]
  have hhi : Real.exp (-3 / 20 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hgt : 1 / 2 < ((bellStatePsiPlus * ρ).trace).re := by
    rw [hfid_eq, e2eFidelityFormula]; nlinarith
  have hlt : ((bellStatePsiPlus * ρ).trace).re < 1 := by
    rw [hfid_eq, e2eFidelityFormula]; nlinarith
  have hne_psi : ρ ≠ bellStatePsiPlus := fun h ↦ by
    rw [h, trace_bellStatePsiPlus_mul_self, Complex.one_re] at hlt; linarith
  have hne_mix : ρ ≠ (4⁻¹ : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := fun h ↦ by
    have htr : ((bellStatePsiPlus *
        ((4⁻¹ : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))).trace).re = 1 / 4 := by
      rw [Matrix.mul_smul, Matrix.mul_one, trace_smul, trace_bellStatePsiPlus]; norm_num
    rw [h, htr] at hgt; linarith
  exact ⟨hdm, hne_psi, hne_mix, ⟨by linarith, hlt.le⟩, hgt⟩

end EntanglementSwappingAndFidelity

end Papers.arxiv_2608_11429
