module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ammar Daskin, "Pauli-Z Moment Matrices in
   the Variational Quantum Power Method: Goemans-Williamson Rounding, Qubit Locking, and a
   Correlation-Based Circuit-Cutting Heuristic", arXiv:2606.23727,
   https://arxiv.org/abs/2606.23727. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.MaxCut.GoemansWilliamson
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.PauliTwirl
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Quantum--Classical Moment Dictionary and Max-Cut Performance Certificate

This module formalizes Section 2 of *Certifying Quantum Optimization and Circuit Cutting by
Using Quantum--Classical Moment Duality* (`arXiv:2606.23727`, `main.tex`).

## Main definitions

* `Papers.arxiv_2606_23727.SoSCone`: the classical degree-2 Sum-of-Squares relaxation cone
  `{Y ∈ ℝ^{(n+1)×(n+1)} | Y ⪰ 0, Y_{a,a} = 1}` (Eq. `eq:Scone`).
* `Papers.arxiv_2606_23727.pauliZAt`, `Papers.arxiv_2606_23727.pauliZExt`: single-qubit
  Pauli-`Z` observables and the extended basis `[I, Z₁, …, Zₙ]`.
* `Papers.arxiv_2606_23727.quantumMomentMatrix`: the quantum-to-classical moment map `Φ(ρ)`
  extracting single- and two-qubit Pauli-`Z` expectations (Eq. `eq:Phi`).
* `Papers.arxiv_2606_23727.correlationSubmatrix` and `Papers.arxiv_2606_23727.gramVectors`:
  the `n × n` correlation submatrix `M_{ij} = ⟨Z_i Z_j⟩_ρ` and its canonical Gram unit vectors.
* `Papers.arxiv_2606_23727.maxCutHamiltonian`, `Papers.arxiv_2606_23727.quantumEnergy`,
  `Papers.arxiv_2606_23727.gwRoundedObjective`, `Papers.arxiv_2606_23727.sdpOpt`, and
  `Papers.arxiv_2606_23727.maxCutOpt`.

## Main results

* `Papers.arxiv_2606_23727.quantumMomentMatrix_mem_SoSCone`: Theorem 2.1 (`thm:feasibility`),
  showing `Φ(ρ) ∈ SoSCone` for every valid density matrix `ρ`.
* `Papers.arxiv_2606_23727.performance_certificate` and
  `Papers.arxiv_2606_23727.performance_certificate_ratio`: Theorem 2.2 (`thm:certificate`,
  Eqs. `eq:mainbound` and `eq:deficit`), proving the Goemans--Williamson expected cut lower bound
  and deficit decomposition.
* `Papers.arxiv_2606_23727.gwRoundedObjective_pureState_ket`: exactness of GW rounding on
  computational basis states (Section 3.3.6).
-/

public section

open Matrix ProbabilityTheory Real
open scoped MatrixOrder ComplexOrder RealInnerProductSpace

namespace Papers.arxiv_2606_23727

section PauliObservables

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Single-qubit Pauli-`Z` observable acting on qubit `i` of a `V`-qubit register. -/
noncomputable def pauliZAt (i : V) : Matrix (V → Bool) (V → Bool) ℂ :=
  Cslib.Quantum.pauliZPow (Pi.single i true)

/-- Extended Pauli-`Z` basis indexed by `Option V`, mapping `none ↦ I` and `some i ↦ Z_i`. -/
noncomputable def pauliZExt : Option V → Matrix (V → Bool) (V → Bool) ℂ
  | none => 1
  | some i => pauliZAt i

private theorem single_true_dotProduct (i : V) (z : V → Bool) :
    (Pi.single i true : V → Bool) ⬝ᵥ z = z i := by
  rw [dotProduct, Finset.sum_eq_single i]
  · simp only [Pi.single_eq_same]
    cases z i <;> rfl
  · intro x _ hx
    simp [Pi.single_eq_of_ne hx]
  · simp

/-- `pauliZAt i` is diagonal with entries `signVal (z i)`. -/
theorem pauliZAt_apply (i : V) (y z : V → Bool) :
    pauliZAt i y z = if y = z then (Cslib.BitString.signVal (z i) : ℂ) else 0 := by
  rw [pauliZAt, Cslib.Quantum.pauliZPow_apply, single_true_dotProduct]

/-- `pauliZAt i` is Hermitian. -/
theorem pauliZAt_isHermitian (i : V) : (pauliZAt i).IsHermitian :=
  Cslib.Quantum.pauliZPow_isHermitian _

/-- `pauliZAt i` squares to the identity. -/
theorem pauliZAt_mul_self (i : V) : pauliZAt i * pauliZAt i = 1 := by
  rw [pauliZAt, Cslib.Quantum.pauliZPow_mul]
  have h0 : (Pi.single i true : V → Bool) + Pi.single i true = 0 := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.zero_apply]
      rfl
    · simp [Pi.add_apply, Pi.single_eq_of_ne hj]
  rw [h0, Cslib.Quantum.pauliZPow_zero]

/-- Single-qubit Pauli-`Z` operators on different (or identical) qubits commute. -/
theorem pauliZAt_mul_comm (i j : V) : pauliZAt i * pauliZAt j = pauliZAt j * pauliZAt i := by
  rw [pauliZAt, pauliZAt, Cslib.Quantum.pauliZPow_mul, Cslib.Quantum.pauliZPow_mul, add_comm]

/-- Entrywise formula for the product `Z_i Z_j`. -/
theorem pauliZAt_mul_apply (i j : V) (y z : V → Bool) :
    (pauliZAt i * pauliZAt j) y z =
      if y = z then ((Cslib.BitString.signVal (z i) * Cslib.BitString.signVal (z j) : ℝ) : ℂ)
      else 0 := by
  rw [pauliZAt, pauliZAt, Cslib.Quantum.pauliZPow_mul, Cslib.Quantum.pauliZPow_apply]
  have hdot : ((Pi.single i true : V → Bool) + Pi.single j true) ⬝ᵥ z = (z i ^^ z j) := by
    rw [add_dotProduct, single_true_dotProduct, single_true_dotProduct]
    rfl
  rw [hdot, Cslib.BitString.signVal_xor]

/-- `pauliZExt a` is Hermitian for every `a : Option V`. -/
theorem pauliZExt_isHermitian (a : Option V) : (pauliZExt a).IsHermitian := by
  cases a with
  | none => exact isHermitian_one
  | some i => exact pauliZAt_isHermitian i

/-- `pauliZExt a` squares to the identity for every `a : Option V`. -/
theorem pauliZExt_mul_self (a : Option V) : pauliZExt a * pauliZExt a = 1 := by
  cases a with
  | none => simp [pauliZExt]
  | some i => exact pauliZAt_mul_self i

/-- Extended Pauli-`Z` basis elements pairwise commute. -/
theorem pauliZExt_mul_comm (a b : Option V) :
    pauliZExt a * pauliZExt b = pauliZExt b * pauliZExt a := by
  cases a <;> cases b <;> simp [pauliZExt, pauliZAt_mul_comm]

/-- Any product of two extended Pauli-`Z` observables is Hermitian. -/
theorem pauliZExt_mul_isHermitian (a b : Option V) :
    (pauliZExt a * pauliZExt b).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_mul, (pauliZExt_isHermitian b).eq,
    (pauliZExt_isHermitian a).eq, pauliZExt_mul_comm]

/-- For Hermitian matrices `ρ` and `H`, `Tr(ρ H)` is purely real. -/
theorem trace_mul_im_eq_zero_of_isHermitian {ι : Type*} [Fintype ι]
    {ρ H : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) (hH : H.IsHermitian) :
    (ρ * H).trace.im = 0 := by
  have hstar : star (ρ * H).trace = (ρ * H).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, hH.eq, hρ.eq, trace_mul_comm]
  have him : -(ρ * H).trace.im = (ρ * H).trace.im := by
    simpa [Complex.star_def] using congrArg Complex.im hstar
  linarith

/-- For Hermitian matrices `ρ` and `H`, `((Tr(ρ H)).re : ℂ) = Tr(ρ H)`. -/
private theorem ofReal_re_trace_mul_of_isHermitian {ι : Type*} [Fintype ι]
    {ρ H : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) (hH : H.IsHermitian) :
    (((ρ * H).trace.re : ℝ) : ℂ) = (ρ * H).trace :=
  Complex.ext rfl (by simp [trace_mul_im_eq_zero_of_isHermitian hρ hH])

/-- Expectation of `Z_i` in a state `ρ` expressed via diagonal entries of `ρ`. -/
theorem trace_mul_pauliZAt_eq (ρ : Matrix (V → Bool) (V → Bool) ℂ) (i : V) :
    (ρ * pauliZAt i).trace = ∑ z : V → Bool, ρ z z * (Cslib.BitString.signVal (z i) : ℂ) := by
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply,
    Finset.sum_eq_single z (fun w _ hw ↦ by simp [pauliZAt_apply, hw]) (by simp)]
  simp [pauliZAt_apply]

/-- Expectation of `Z_i Z_j` in a state `ρ` expressed via diagonal entries of `ρ`. -/
theorem trace_mul_pauliZAt_mul_eq (ρ : Matrix (V → Bool) (V → Bool) ℂ) (i j : V) :
    (ρ * (pauliZAt i * pauliZAt j)).trace =
      ∑ z : V → Bool,
        ρ z z * ((Cslib.BitString.signVal (z i) * Cslib.BitString.signVal (z j) : ℝ) : ℂ) := by
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply,
    Finset.sum_eq_single z (fun w _ hw ↦ by simp [pauliZAt_mul_apply, hw]) (by simp)]
  simp [pauliZAt_mul_apply]

end PauliObservables

section MomentDictionary

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The classical degree-2 Sum-of-Squares relaxation cone `S_SoS` of `(n+1) × (n+1)` real
positive semidefinite matrices with unit diagonal (Section 2.1, Eq. `eq:Scone`). -/
def SoSCone (V : Type*) : Set (Matrix (Option V) (Option V) ℝ) :=
  {Y | Y.PosSemidef ∧ ∀ a, Y a a = 1}

omit [Fintype V] [DecidableEq V] in
/-- Membership characterization of `SoSCone V`. -/
theorem mem_SoSCone_iff {Y : Matrix (Option V) (Option V) ℝ} :
    Y ∈ SoSCone V ↔ Y.PosSemidef ∧ ∀ a, Y a a = 1 :=
  Iff.rfl

/-- The quantum-to-classical Pauli-`Z` moment map `Φ(ρ)` (Section 2.2, Eq. `eq:Phi`), indexed by
`Option V` with `none` representing `I` and `some i` representing `Z_i`. -/
noncomputable def quantumMomentMatrix (ρ : Matrix (V → Bool) (V → Bool) ℂ) :
    Matrix (Option V) (Option V) ℝ :=
  Matrix.of fun a b ↦ (ρ * (pauliZExt a * pauliZExt b)).trace.re

/-- The `n × n` principal correlation submatrix `M_{ij} = ⟨Z_i Z_j⟩_ρ` (Section 2.2). -/
noncomputable def correlationSubmatrix (ρ : Matrix (V → Bool) (V → Bool) ℂ) : Matrix V V ℝ :=
  (quantumMomentMatrix ρ).submatrix some some

/-- Top-left entry of `Φ(ρ)` is `Re Tr(ρ)`. -/
theorem quantumMomentMatrix_none_none (ρ : Matrix (V → Bool) (V → Bool) ℂ) :
    quantumMomentMatrix ρ none none = ρ.trace.re := by
  simp [quantumMomentMatrix, pauliZExt]

/-- First-row entry `Φ(ρ)_{0,i} = ⟨Z_i⟩_ρ`. -/
theorem quantumMomentMatrix_none_some (ρ : Matrix (V → Bool) (V → Bool) ℂ) (i : V) :
    quantumMomentMatrix ρ none (some i) = (ρ * pauliZAt i).trace.re := by
  simp [quantumMomentMatrix, pauliZExt]

/-- First-column entry `Φ(ρ)_{i,0} = ⟨Z_i⟩_ρ`. -/
theorem quantumMomentMatrix_some_none (ρ : Matrix (V → Bool) (V → Bool) ℂ) (i : V) :
    quantumMomentMatrix ρ (some i) none = (ρ * pauliZAt i).trace.re := by
  simp [quantumMomentMatrix, pauliZExt]

/-- Interior entry `Φ(ρ)_{i,j} = ⟨Z_i Z_j⟩_ρ`. -/
theorem quantumMomentMatrix_some_some (ρ : Matrix (V → Bool) (V → Bool) ℂ) (i j : V) :
    quantumMomentMatrix ρ (some i) (some j) = (ρ * (pauliZAt i * pauliZAt j)).trace.re := by
  simp [quantumMomentMatrix, pauliZExt]

/-- Entry `(i, j)` of `correlationSubmatrix ρ` is `⟨Z_i Z_j⟩_ρ`. -/
theorem correlationSubmatrix_apply (ρ : Matrix (V → Bool) (V → Bool) ℂ) (i j : V) :
    correlationSubmatrix ρ i j = (ρ * (pauliZAt i * pauliZAt j)).trace.re := by
  simp [correlationSubmatrix, quantumMomentMatrix_some_some]

/-- `Φ(ρ)` is always symmetric. -/
theorem quantumMomentMatrix_isHermitian (ρ : Matrix (V → Bool) (V → Bool) ℂ) :
    (quantumMomentMatrix ρ).IsHermitian := by
  ext a b
  simp only [conjTranspose_apply, star_trivial, quantumMomentMatrix, of_apply, pauliZExt_mul_comm]

/-- `Φ` is additive in `ρ` (linearity of the moment mapping, Section 3.3.6). -/
theorem quantumMomentMatrix_add (ρ σ : Matrix (V → Bool) (V → Bool) ℂ) :
    quantumMomentMatrix (ρ + σ) = quantumMomentMatrix ρ + quantumMomentMatrix σ := by
  ext a b
  simp [quantumMomentMatrix, add_mul, trace_add]

/-- `Φ` commutes with real scalar multiplication. -/
theorem quantumMomentMatrix_real_smul (c : ℝ) (ρ : Matrix (V → Bool) (V → Bool) ℂ) :
    quantumMomentMatrix ((c : ℂ) • ρ) = c • quantumMomentMatrix ρ := by
  ext a b
  simp [quantumMomentMatrix, trace_smul]

/-- Every diagonal entry of `Φ(ρ)` equals `1` when `Tr(ρ) = 1`. -/
theorem quantumMomentMatrix_diag {ρ : Matrix (V → Bool) (V → Bool) ℂ} (hTr : ρ.trace = 1)
    (a : Option V) : quantumMomentMatrix ρ a a = 1 := by
  simp [quantumMomentMatrix, pauliZExt_mul_self, hTr]

/-- Quadratic-form identity `vᵀ Φ(ρ) v = Tr(ρ O_v²)` for `O_v = v₀ I + ∑_i v_i Z_i`
(Eq. in proof of Theorem 2.1, `main.tex:275`). -/
theorem dotProduct_quantumMomentMatrix_mulVec {ρ : Matrix (V → Bool) (V → Bool) ℂ}
    (v : Option V → ℝ) :
    v ⬝ᵥ (quantumMomentMatrix ρ *ᵥ v) =
      (ρ * ((∑ a : Option V, (v a : ℂ) • pauliZExt a) *
        (∑ b : Option V, (v b : ℂ) • pauliZExt b))).trace.re := by
  have hmul :
      (∑ a : Option V, (v a : ℂ) • pauliZExt a) *
        (∑ b : Option V, (v b : ℂ) • pauliZExt b) =
      ∑ a : Option V, ∑ b : Option V,
        ((v a * v b : ℝ) : ℂ) • (pauliZExt a * pauliZExt b) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [smul_mul_smul_comm, Complex.ofReal_mul]
  rw [hmul, Matrix.mul_sum, trace_sum, Complex.re_sum]
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  simp only [quantumMomentMatrix, of_apply]
  ring

/-- **Theorem 2.1 (Rigorous Feasibility Retention, `thm:feasibility`)**: For any quantum state `ρ`,
the Pauli-`Z` moment matrix `Φ(ρ)` is a feasible point of the classical degree-2 SoS cone. -/
theorem quantumMomentMatrix_mem_SoSCone {ρ : Matrix (V → Bool) (V → Bool) ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    quantumMomentMatrix ρ ∈ SoSCone V := by
  refine ⟨?_, quantumMomentMatrix_diag hρ.trace_eq_one⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨quantumMomentMatrix_isHermitian ρ, fun v ↦ ?_⟩
  simp only [star_trivial]
  rw [dotProduct_quantumMomentMatrix_mulVec v]
  let O : Matrix (V → Bool) (V → Bool) ℂ := ∑ a : Option V, (v a : ℂ) • pauliZExt a
  have hO : O.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (pauliZExt_isHermitian a).eq]
  have hO2 : (O * O).PosSemidef := by
    simpa [hO.eq] using Matrix.posSemidef_conjTranspose_mul_self O
  exact (Complex.nonneg_iff.mp (hρ.posSemidef.trace_mul_nonneg hO2)).1

/-- The `n × n` correlation submatrix `M` inherits positive semidefiniteness from `Φ(ρ)`. -/
theorem correlationSubmatrix_posSemidef {ρ : Matrix (V → Bool) (V → Bool) ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    (correlationSubmatrix ρ).PosSemidef :=
  (quantumMomentMatrix_mem_SoSCone hρ).1.submatrix some

/-- The `n × n` correlation submatrix `M` has unit diagonal. -/
theorem correlationSubmatrix_diag {ρ : Matrix (V → Bool) (V → Bool) ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (i : V) :
    correlationSubmatrix ρ i i = 1 :=
  (quantumMomentMatrix_mem_SoSCone hρ).2 (some i)

/-- Every entry of a real PSD matrix with unit diagonal lies in `[-1, 1]`. -/
theorem abs_entry_le_one_of_posSemidef_diag_one {ι : Type*}
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (hdiag : ∀ i, M i i = 1) (i j : ι) :
    |M i j| ≤ 1 := by
  rw [abs_le]
  have hSub : (M.submatrix ![i, j] ![i, j]).PosSemidef := hM.submatrix ![i, j]
  have hquad := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hSub).2
  have hsym : M j i = M i j := by
    have := congrFun (congrFun hM.isHermitian.eq i) j
    simpa [conjTranspose_apply] using this
  have hplus := hquad ![1, 1]
  have hminus := hquad ![1, -1]
  simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, submatrix_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, hdiag, hsym] at hplus hminus
  constructor <;> linarith

omit [Fintype V] [DecidableEq V] in
/-- Every entry of `Y ∈ SoSCone V` lies in `[-1, 1]`. -/
theorem abs_entry_le_one_of_mem_SoSCone {Y : Matrix (Option V) (Option V) ℝ}
    (hY : Y ∈ SoSCone V) (a b : Option V) : |Y a b| ≤ 1 :=
  abs_entry_le_one_of_posSemidef_diag_one hY.1 hY.2 a b

/-- Canonical Gram vectors `u₁, …, uₙ ∈ ℝⁿ` extracted from `√(correlationSubmatrix ρ)`
(Section 2.2, `main.tex:282`). -/
noncomputable def gramVectors (ρ : Matrix (V → Bool) (V → Bool) ℂ) (i : V) :
    EuclideanSpace ℝ V :=
  WithLp.toLp 2 (fun k ↦ CFC.sqrt (correlationSubmatrix ρ) k i)

/-- The Gram vectors reproduce the correlation submatrix: `⟪u_i, u_j⟫ = M_{ij}`. -/
theorem inner_gramVectors {ρ : Matrix (V → Bool) (V → Bool) ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (i j : V) :
    ⟪gramVectors ρ i, gramVectors ρ j⟫ = correlationSubmatrix ρ i j := by
  have hM : (correlationSubmatrix ρ).PosSemidef := correlationSubmatrix_posSemidef hρ
  have hS_herm : (CFC.sqrt (correlationSubmatrix ρ)).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (correlationSubmatrix ρ))).isHermitian
  have hS_mul :
      CFC.sqrt (correlationSubmatrix ρ) * (CFC.sqrt (correlationSubmatrix ρ))ᵀ =
        correlationSubmatrix ρ := hM.sqrt_mul_transpose_sqrt
  have hEntry := congrFun (congrFun hS_mul i) j
  rw [Matrix.mul_apply] at hEntry
  rw [PiLp.inner_apply, ← hEntry]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsym_i : CFC.sqrt (correlationSubmatrix ρ) k i = CFC.sqrt (correlationSubmatrix ρ) i k := by
    have := congrFun (congrFun hS_herm.eq i) k
    simpa [conjTranspose_apply] using this
  have hsym_j : CFC.sqrt (correlationSubmatrix ρ) k j = CFC.sqrt (correlationSubmatrix ρ) j k := by
    have := congrFun (congrFun hS_herm.eq j) k
    simpa [conjTranspose_apply] using this
  simp only [gramVectors, transpose_apply, RCLike.inner_apply, conj_trivial]
  rw [hsym_i, hsym_j, mul_comm]

/-- Every Gram vector `u_i` is a unit vector when `ρ` is a density matrix. -/
theorem norm_gramVectors {ρ : Matrix (V → Bool) (V → Bool) ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (i : V) :
    ‖gramVectors ρ i‖ = 1 := by
  have hsq : ‖gramVectors ρ i‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_gramVectors hρ i i, correlationSubmatrix_diag hρ i]
  nlinarith [norm_nonneg (gramVectors ρ i)]

end MomentDictionary

section MaxCutCertificate

variable {ι V : Type*} [Fintype ι] [Fintype V] [DecidableEq V]

/-- The Max-Cut Ising Hamiltonian `H = (1/2) ∑_e w_e (I - Z_{u_e} Z_{v_e})`
(Section 2.3, Eq. `eq:Hamiltonian`). -/
noncomputable def maxCutHamiltonian (ends : ι → V × V) (w : ι → ℝ) :
    Matrix (V → Bool) (V → Bool) ℂ :=
  ∑ e, ((w e / 2 : ℝ) : ℂ) • (1 - pauliZAt (ends e).1 * pauliZAt (ends e).2)

/-- The quantum Max-Cut energy expectation `E_ρ = ⟨H⟩_ρ = Re Tr(ρ H)` (Section 2.3). -/
noncomputable def quantumEnergy (ends : ι → V × V) (w : ι → ℝ)
    (ρ : Matrix (V → Bool) (V → Bool) ℂ) : ℝ :=
  (ρ * maxCutHamiltonian ends w).trace.re

/-- The classical degree-2 SoS SDP objective evaluated on a matrix `Y` (Section 2.3). -/
noncomputable def sosObjective (ends : ι → V × V) (w : ι → ℝ)
    (Y : Matrix (Option V) (Option V) ℝ) : ℝ :=
  ∑ e, w e * (1 - Y (some (ends e).1) (some (ends e).2)) / 2

/-- The optimal value `SDP*` of the classical degree-2 SoS Max-Cut relaxation (Section 2.3). -/
noncomputable def sdpOpt (ends : ι → V × V) (w : ι → ℝ) : ℝ :=
  sSup (sosObjective ends w '' SoSCone V)

/-- The classical optimal Max-Cut weight `MaxCut` (Section 2.3). -/
noncomputable def maxCutOpt (ends : ι → V × V) (w : ι → ℝ) : ℝ :=
  sSup (Set.range (Cslib.Algorithms.Lean.MaxCut.cutValue ends w))

/-- The Goemans--Williamson rounded objective `F(ρ) = ∑_e w_e arccos(M_{u_e v_e}) / π`
(Section 2.4, Eq. `eq:Fdef`). -/
noncomputable def gwRoundedObjective (ends : ι → V × V) (w : ι → ℝ)
    (ρ : Matrix (V → Bool) (V → Bool) ℂ) : ℝ :=
  ∑ e, w e * (Real.arccos (correlationSubmatrix ρ (ends e).1 (ends e).2) / Real.pi)

omit [Fintype V] [DecidableEq V] in
/-- Equation lemma expanding `sosObjective` as an edge sum. -/
theorem sosObjective_eq (ends : ι → V × V) (w : ι → ℝ)
    (Y : Matrix (Option V) (Option V) ℝ) :
    sosObjective ends w Y =
      ∑ e, w e * (1 - Y (some (ends e).1) (some (ends e).2)) / 2 := by
  rfl

/-- Equation lemma expanding `gwRoundedObjective` as an edge sum. -/
theorem gwRoundedObjective_eq (ends : ι → V × V) (w : ι → ℝ)
    (ρ : Matrix (V → Bool) (V → Bool) ℂ) :
    gwRoundedObjective ends w ρ =
      ∑ e, w e * (Real.arccos (correlationSubmatrix ρ (ends e).1 (ends e).2) / Real.pi) := by
  rfl

/-- `maxCutHamiltonian` is Hermitian. -/
theorem maxCutHamiltonian_isHermitian (ends : ι → V × V) (w : ι → ℝ) :
    (maxCutHamiltonian ends w).IsHermitian := by
  rw [maxCutHamiltonian, Matrix.IsHermitian, conjTranspose_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hZZ : (pauliZAt (ends e).1 * pauliZAt (ends e).2)ᴴ =
      pauliZAt (ends e).1 * pauliZAt (ends e).2 :=
    (pauliZExt_mul_isHermitian (some (ends e).1) (some (ends e).2)).eq
  rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, conjTranspose_sub,
    conjTranspose_one, hZZ]

/-- `maxCutHamiltonian` is diagonal with eigenvalue `cutValue ends w z` on `|z⟩`. -/
theorem maxCutHamiltonian_apply (ends : ι → V × V) (w : ι → ℝ) (y z : V → Bool) :
    maxCutHamiltonian ends w y z =
      if y = z then (Cslib.Algorithms.Lean.MaxCut.cutValue ends w z : ℂ) else 0 := by
  rw [maxCutHamiltonian, Matrix.sum_apply, Cslib.Algorithms.Lean.MaxCut.cutValue]
  split_ifs with hyz
  · subst hyz
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    change ((w e / 2 : ℝ) : ℂ) * ((1 : Matrix (V → Bool) (V → Bool) ℂ) y y -
      (pauliZAt (ends e).1 * pauliZAt (ends e).2) y y) = _
    rw [Matrix.one_apply_eq, pauliZAt_mul_apply]
    simp only [↓reduceIte]
    cases y (ends e).1 <;> cases y (ends e).2 <;>
      simp [Cslib.BitString.signVal_false, Cslib.BitString.signVal_true] <;> ring
  · refine Finset.sum_eq_zero fun e _ ↦ ?_
    change ((w e / 2 : ℝ) : ℂ) * ((1 : Matrix (V → Bool) (V → Bool) ℂ) y z -
      (pauliZAt (ends e).1 * pauliZAt (ends e).2) y z) = 0
    rw [Matrix.one_apply_ne hyz, pauliZAt_mul_apply]
    simp [hyz]

/-- Expressing `E_ρ` directly in terms of the moment matrix `Φ(ρ)`. -/
theorem quantumEnergy_eq_sosObjective (ends : ι → V × V) (w : ι → ℝ)
    {ρ : Matrix (V → Bool) (V → Bool) ℂ} (hTr : ρ.trace = 1) :
    quantumEnergy ends w ρ = sosObjective ends w (quantumMomentMatrix ρ) := by
  rw [quantumEnergy, maxCutHamiltonian, Matrix.mul_sum, trace_sum, Complex.re_sum, sosObjective]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, Matrix.mul_sub,
    Matrix.mul_one, trace_sub, Complex.sub_re, hTr, Complex.one_re,
    quantumMomentMatrix_some_some]
  ring

/-- `E_ρ` equals the Goemans--Williamson SDP value on the canonical Gram vectors. -/
theorem quantumEnergy_eq_sdpValue (ends : ι → V × V) (w : ι → ℝ)
    {ρ : Matrix (V → Bool) (V → Bool) ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    quantumEnergy ends w ρ =
      Cslib.Algorithms.Lean.MaxCut.sdpValue ends w (gramVectors ρ) := by
  rw [quantumEnergy_eq_sosObjective ends w hρ.trace_eq_one, sosObjective,
    Cslib.Algorithms.Lean.MaxCut.sdpValue]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [inner_gramVectors hρ]
  rfl

/-- `E_ρ` is non-negative when all edge weights are non-negative. -/
theorem quantumEnergy_nonneg (ends : ι → V × V) {w : ι → ℝ} (hw : ∀ e, 0 ≤ w e)
    {ρ : Matrix (V → Bool) (V → Bool) ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    0 ≤ quantumEnergy ends w ρ := by
  rw [quantumEnergy_eq_sosObjective ends w hρ.trace_eq_one, sosObjective]
  refine Finset.sum_nonneg fun e _ ↦ ?_
  have hle := (abs_le.mp (abs_entry_le_one_of_mem_SoSCone (quantumMomentMatrix_mem_SoSCone hρ)
    (some (ends e).1) (some (ends e).2))).2
  have h1 : 0 ≤ 1 - quantumMomentMatrix ρ (some (ends e).1) (some (ends e).2) := by linarith
  have hw0 := hw e
  positivity

omit [Fintype V] in
/-- The identity matrix belongs to `SoSCone V`. -/
theorem one_mem_SoSCone : (1 : Matrix (Option V) (Option V) ℝ) ∈ SoSCone V :=
  ⟨Matrix.PosSemidef.one, fun _ ↦ Matrix.one_apply_eq _⟩

omit [Fintype V] [DecidableEq V] in
/-- Every classical cut `side : V → Bool` defines a feasible rank-1 matrix in `SoSCone V`. -/
theorem cutMatrix_mem_SoSCone (side : V → Bool) :
    Matrix.of (fun a b : Option V ↦
      (match a with | none => (1 : ℝ) | some i => Cslib.BitString.signVal (side i)) *
      (match b with | none => (1 : ℝ) | some j => Cslib.BitString.signVal (side j))) ∈
    SoSCone V := by
  let s : Option V → ℝ := fun a ↦
    match a with
    | none => 1
    | some i => Cslib.BitString.signVal (side i)
  refine ⟨?_, fun a ↦ ?_⟩
  · convert Matrix.posSemidef_vecMulVec_self_star s using 1
    ext a b
    cases a <;> cases b <;> simp [s, Matrix.vecMulVec]
  · cases a with
    | none => simp
    | some i => simpa using Cslib.BitString.signVal_mul_self (side i)

omit [Fintype V] [DecidableEq V] in
/-- The image of `SoSCone V` under `sosObjective` is bounded above. -/
theorem bddAbove_sosObjective_image (ends : ι → V × V) {w : ι → ℝ} (hw : ∀ e, 0 ≤ w e) :
    BddAbove (sosObjective ends w '' SoSCone V) := by
  refine ⟨∑ e, w e, ?_⟩
  rintro _ ⟨Y, hY, rfl⟩
  refine Finset.sum_le_sum fun e _ ↦ ?_
  have hge := (abs_le.mp (abs_entry_le_one_of_mem_SoSCone hY
    (some (ends e).1) (some (ends e).2))).1
  have hfac : (1 - Y (some (ends e).1) (some (ends e).2)) / 2 ≤ 1 := by linarith
  have hw0 := hw e
  nlinarith

omit [Fintype V] [DecidableEq V] in
/-- Every feasible SoS matrix achieves objective at most `sdpOpt`. -/
theorem sosObjective_le_sdpOpt (ends : ι → V × V) {w : ι → ℝ} (hw : ∀ e, 0 ≤ w e)
    {Y : Matrix (Option V) (Option V) ℝ} (hY : Y ∈ SoSCone V) :
    sosObjective ends w Y ≤ sdpOpt ends w :=
  le_csSup (bddAbove_sosObjective_image ends hw) ⟨Y, hY, rfl⟩

/-- The quantum energy is always bounded above by `SDP*` (`Δ = SDP* - E_ρ ≥ 0`). -/
theorem quantumEnergy_le_sdpOpt (ends : ι → V × V) {w : ι → ℝ} (hw : ∀ e, 0 ≤ w e)
    {ρ : Matrix (V → Bool) (V → Bool) ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    quantumEnergy ends w ρ ≤ sdpOpt ends w := by
  rw [quantumEnergy_eq_sosObjective ends w hρ.trace_eq_one]
  exact sosObjective_le_sdpOpt ends hw (quantumMomentMatrix_mem_SoSCone hρ)

omit [Fintype V] [DecidableEq V] in
/-- Every classical cut weight is bounded above by `SDP*`. -/
theorem cutValue_le_sdpOpt (ends : ι → V × V) {w : ι → ℝ} (hw : ∀ e, 0 ≤ w e)
    (side : V → Bool) :
    Cslib.Algorithms.Lean.MaxCut.cutValue ends w side ≤ sdpOpt ends w := by
  let Y : Matrix (Option V) (Option V) ℝ := Matrix.of fun a b ↦
    (match a with | none => (1 : ℝ) | some i => Cslib.BitString.signVal (side i)) *
    (match b with | none => (1 : ℝ) | some j => Cslib.BitString.signVal (side j))
  have hEq : Cslib.Algorithms.Lean.MaxCut.cutValue ends w side = sosObjective ends w Y := by
    rw [Cslib.Algorithms.Lean.MaxCut.cutValue, sosObjective]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [Y, of_apply]
    cases side (ends e).1 <;> cases side (ends e).2 <;>
      simp [Cslib.BitString.signVal_false, Cslib.BitString.signVal_true] <;> ring
  rw [hEq]
  exact sosObjective_le_sdpOpt ends hw (cutMatrix_mem_SoSCone side)

omit [Fintype V] [DecidableEq V] in
/-- The classical optimal cut weight is bounded above by the degree-2 SoS optimum:
`MaxCut ≤ SDP*`. -/
theorem maxCutOpt_le_sdpOpt (ends : ι → V × V) {w : ι → ℝ} (hw : ∀ e, 0 ≤ w e) :
    maxCutOpt ends w ≤ sdpOpt ends w := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨side, rfl⟩
  exact cutValue_le_sdpOpt ends hw side

/-- Expected cut weight of Goemans--Williamson random hyperplane rounding on the Gram vectors
of `correlationSubmatrix ρ` equals `gwRoundedObjective ends w ρ` (Eq. in proof of
Theorem 2.2, `main.tex:314`). -/
theorem integral_cutValue_hyperplaneSide_gramVectors (ends : ι → V × V) (w : ι → ℝ)
    {ρ : Matrix (V → Bool) (V → Bool) ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    ∫ r, Cslib.Algorithms.Lean.MaxCut.cutValue ends w
        (Cslib.Algorithms.Lean.MaxCut.hyperplaneSide (gramVectors ρ) r)
        ∂stdGaussian (EuclideanSpace ℝ V) =
      gwRoundedObjective ends w ρ := by
  rw [Cslib.Algorithms.Lean.MaxCut.integral_cutValue_hyperplaneSide ends w (norm_gramVectors hρ),
    gwRoundedObjective]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [inner_gramVectors hρ]

/-- **Theorem 2.2 (Performance Certificate, Eq. `eq:mainbound`)**: For any quantum state `ρ`,
applying Goemans--Williamson random hyperplane rounding to the Gram vectors of
`correlationSubmatrix ρ` yields an expected cut weight at least `α_GW · E_ρ`. -/
theorem performance_certificate (ends : ι → V × V) {w : ι → ℝ} (hw : ∀ e, 0 ≤ w e)
    {ρ : Matrix (V → Bool) (V → Bool) ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    Real.goemansWilliamsonConstant * quantumEnergy ends w ρ ≤
      ∫ r, Cslib.Algorithms.Lean.MaxCut.cutValue ends w
        (Cslib.Algorithms.Lean.MaxCut.hyperplaneSide (gramVectors ρ) r)
        ∂stdGaussian (EuclideanSpace ℝ V) := by
  rw [quantumEnergy_eq_sdpValue ends w hρ]
  exact Cslib.Algorithms.Lean.MaxCut.goemansWilliamsonConstant_mul_sdpValue_le_integral
    ends hw (norm_gramVectors hρ)

/-- Equivalent closed-form version of Theorem 2.2 (`eq:Fdef`): `α_GW · E_ρ ≤ F(ρ)`. -/
theorem goemansWilliamsonConstant_mul_quantumEnergy_le_gwRoundedObjective
    (ends : ι → V × V) {w : ι → ℝ} (hw : ∀ e, 0 ≤ w e)
    {ρ : Matrix (V → Bool) (V → Bool) ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    Real.goemansWilliamsonConstant * quantumEnergy ends w ρ ≤
      gwRoundedObjective ends w ρ := by
  rw [← integral_cutValue_hyperplaneSide_gramVectors ends w hρ]
  exact performance_certificate ends hw hρ

/-- **Theorem 2.2 (Performance Certificate — Deficit Decomposition, Eq. `eq:deficit`)**:
When `0 < MaxCut`, the relative expected cut ratio is bounded below by
`α_GW · (E_ρ / SDP*) = α_GW · (1 - Δ / SDP*)` with non-negative quantum deficit
`Δ = SDP* - E_ρ ≥ 0`. -/
theorem performance_certificate_ratio (ends : ι → V × V) {w : ι → ℝ} (hw : ∀ e, 0 ≤ w e)
    {ρ : Matrix (V → Bool) (V → Bool) ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ)
    (hMax : 0 < maxCutOpt ends w) :
    let E_cut := ∫ r, Cslib.Algorithms.Lean.MaxCut.cutValue ends w
      (Cslib.Algorithms.Lean.MaxCut.hyperplaneSide (gramVectors ρ) r)
      ∂stdGaussian (EuclideanSpace ℝ V)
    let Δ := sdpOpt ends w - quantumEnergy ends w ρ
    0 ≤ Δ ∧
      Real.goemansWilliamsonConstant * (1 - Δ / sdpOpt ends w) =
        Real.goemansWilliamsonConstant * (quantumEnergy ends w ρ / sdpOpt ends w) ∧
      Real.goemansWilliamsonConstant * (quantumEnergy ends w ρ / sdpOpt ends w) ≤
        E_cut / maxCutOpt ends w := by
  dsimp only
  have hΔ : 0 ≤ sdpOpt ends w - quantumEnergy ends w ρ :=
    sub_nonneg.mpr (quantumEnergy_le_sdpOpt ends hw hρ)
  have hLe : maxCutOpt ends w ≤ sdpOpt ends w := maxCutOpt_le_sdpOpt ends hw
  have hSDP : 0 < sdpOpt ends w := lt_of_lt_of_le hMax hLe
  have hEq :
      Real.goemansWilliamsonConstant *
          (1 - (sdpOpt ends w - quantumEnergy ends w ρ) / sdpOpt ends w) =
        Real.goemansWilliamsonConstant * (quantumEnergy ends w ρ / sdpOpt ends w) := by
    have hne : sdpOpt ends w ≠ 0 := ne_of_gt hSDP
    field_simp [hne]
    ring
  refine ⟨hΔ, hEq, ?_⟩
  have hCert := performance_certificate ends hw hρ
  have hEnonneg : 0 ≤ quantumEnergy ends w ρ := quantumEnergy_nonneg ends hw hρ
  have hα : 0 ≤ Real.goemansWilliamsonConstant := Real.goemansWilliamsonConstant_nonneg
  calc
    Real.goemansWilliamsonConstant * (quantumEnergy ends w ρ / sdpOpt ends w)
        = (Real.goemansWilliamsonConstant * quantumEnergy ends w ρ) / sdpOpt ends w := by ring
    _ ≤ (Real.goemansWilliamsonConstant * quantumEnergy ends w ρ) / maxCutOpt ends w :=
          div_le_div_of_nonneg_left (mul_nonneg hα hEnonneg) hMax hLe
    _ ≤ (∫ r, Cslib.Algorithms.Lean.MaxCut.cutValue ends w
          (Cslib.Algorithms.Lean.MaxCut.hyperplaneSide (gramVectors ρ) r)
          ∂stdGaussian (EuclideanSpace ℝ V)) / maxCutOpt ends w :=
          div_le_div_of_nonneg_right hCert (le_of_lt hMax)

/-- For a computational basis state `|x⟩⟨x|`, `⟨Z_i Z_j⟩ = signVal (x i) * signVal (x j)`. -/
theorem correlationSubmatrix_pureState_ket (x : V → Bool) (i j : V) :
    correlationSubmatrix (Cslib.Quantum.pureState (Cslib.Quantum.ket x)) i j =
      Cslib.BitString.signVal (x i) * Cslib.BitString.signVal (x j) := by
  rw [correlationSubmatrix_apply, trace_mul_pauliZAt_mul_eq]
  rw [Finset.sum_eq_single x]
  · simp [Cslib.Quantum.pureState_apply, Cslib.Quantum.ket_apply]
  · intro z _ hz
    simp [Cslib.Quantum.pureState_apply, Cslib.Quantum.ket_apply, hz]
  · simp

/-- On a computational basis state `|x⟩⟨x|`, both the quantum energy and the GW-rounded cut
value equal the exact cut weight `cutValue ends w x` (Section 3.3.6). -/
theorem gwRoundedObjective_pureState_ket (ends : ι → V × V) (w : ι → ℝ) (x : V → Bool) :
    gwRoundedObjective ends w (Cslib.Quantum.pureState (Cslib.Quantum.ket x)) =
        Cslib.Algorithms.Lean.MaxCut.cutValue ends w x ∧
      quantumEnergy ends w (Cslib.Quantum.pureState (Cslib.Quantum.ket x)) =
        Cslib.Algorithms.Lean.MaxCut.cutValue ends w x := by
  have hTr : (Cslib.Quantum.pureState (Cslib.Quantum.ket x)).trace = 1 := by
    rw [Cslib.Quantum.trace_pureState, Cslib.Quantum.norm_ket]
    simp
  constructor
  · rw [gwRoundedObjective, Cslib.Algorithms.Lean.MaxCut.cutValue]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [correlationSubmatrix_pureState_ket]
    cases x (ends e).1 <;> cases x (ends e).2 <;>
      simp [Cslib.BitString.signVal_false, Cslib.BitString.signVal_true, Real.arccos_one,
        Real.arccos_neg_one]
  · rw [quantumEnergy_eq_sosObjective ends w hTr, sosObjective,
      Cslib.Algorithms.Lean.MaxCut.cutValue]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    change w e * (1 - correlationSubmatrix (Cslib.Quantum.pureState (Cslib.Quantum.ket x))
      (ends e).1 (ends e).2) / 2 = _
    rw [correlationSubmatrix_pureState_ket]
    cases x (ends e).1 <;> cases x (ends e).2 <;>
      simp [Cslib.BitString.signVal_false, Cslib.BitString.signVal_true] <;> ring

end MaxCutCertificate

end Papers.arxiv_2606_23727
