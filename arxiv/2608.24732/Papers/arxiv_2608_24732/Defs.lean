module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiran Adhikari, "Certified Fidelity
   Susceptibility from Classical Shadows", arXiv:2608.24732, https://arxiv.org/abs/2608.24732.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.Linarith

/-!
# Core Spectral Definitions, Pseudoinverse, and Moment Reduction

This module establishes the finite-dimensional Hilbert-space setup and moment reduction of
Section 2 and Appendix A.2 (`subsec:fs_moment_reduction`) of Kiran Adhikari, *Certified Fidelity
Susceptibility from Classical Shadows* (`arXiv:2608.24732`).

## Main definitions

* `groundEnergy`, `groundState`, `groundDensity`, `groundProj`, `excitedProj`:
  the ground-state energy `E₀`, normalized ground state `|Ψ₀⟩`, density matrix `ρ₀ = |Ψ₀⟩⟨Ψ₀|`,
  and orthogonal projectors `P = |Ψ₀⟩⟨Ψ₀|`, `P⊥ = I - P`.
* `shiftedHamiltonian`, `shiftedPinv`:
  `K = H - E₀ I` and `K⁺ = ∑_{j ≠ j₀} (Eⱼ - E₀)⁻¹ |Ψⱼ⟩⟨Ψⱼ|`.
* `connectedPerturbation`, `responseVec`, `invResponseVec`:
  `B = H_I - ⟨Ψ₀|H_I|Ψ₀⟩ I`, `|φ⟩ = B |Ψ₀⟩`, and `|y⟩ = K⁺ |φ⟩`.
* `fidelitySusceptibility`, `responseObservable`, `responseMoment`, `responseMomentInt`,
  `responseMeasure`: the fidelity susceptibility `χ_F`, observables `O_k = B K^k B`, moments `M_k`,
  and positive spectral measure `μ`.
* `activeExcited`, `spectralGap`, `spectralBandwidth`, `hamiltonianCondNum`,
  `responseMinGap`, `responseMaxGap`, `responseCondNum`:
  spectral edges and condition numbers `Δ_H, W_H, κ_H, Δ_φ, Λ_φ, κ_φ`.

## Main results

* `shiftedPinv_isMoorePenroseInverse`, `toEuclideanLin_shiftedPinv_eq_moorePenroseInverse`:
  `K⁺` is the unique Moore–Penrose pseudoinverse of `K = H - E₀ I`.
* `fidelitySusceptibility_eq_norm_sq_invResponseVec`,
  `fidelitySusceptibility_eq_inner_shiftedPinv_sq`,
  `fidelitySusceptibility_eq_inner_B_shiftedPinv_sq_B`:
  `χ_F = ‖|y⟩‖² = ⟨φ|(K⁺)²|φ⟩ = ⟨Ψ₀|B (K⁺)² B|Ψ₀⟩`.
* `responseMoment_eq_inner_observable`, `responseMoment_eq_trace`,
  `responseMoment_eq_spectral_sum`, `responseMomentInt_neg_two_eq_fidelitySusceptibility`:
  `M_k = Tr(ρ₀ B K^k B) = ∑_{j ≠ j₀} |⟨Ψⱼ|H_I|Ψ₀⟩|² (Eⱼ - E₀)^k` and `χ_F = M_{-2}`.
* `responseMeasure_compl_Icc_eq_zero`, `integral_zpow_responseMeasure`,
  `integral_inv_sq_responseMeasure`, `integral_poly_responseMeasure`:
  spectral measure support and moment integral identities (Appendix A.2).
-/

public section

namespace Papers.arxiv_2608_24732

open Matrix MeasureTheory
open scoped InnerProductSpace BigOperators

section Shifted

variable {ι : Type*} [DecidableEq ι]

/-- The shifted Hamiltonian `K = H - E₀ I`. -/
def shiftedHamiltonian (H : Matrix ι ι ℂ) (E₀ : ℝ) : Matrix ι ι ℂ :=
  H - (E₀ : ℂ) • (1 : Matrix ι ι ℂ)

/-- `K = H - E₀ I` is Hermitian when `H` is Hermitian. -/
theorem isHermitian_shiftedHamiltonian {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (E₀ : ℝ) :
    (shiftedHamiltonian H E₀).IsHermitian := by
  unfold shiftedHamiltonian
  rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
    hH.eq, Complex.star_def, Complex.conj_ofReal]

end Shifted

section FiniteDim

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The ground-state energy `E₀` corresponding to eigenindex `j₀` of a Hermitian Hamiltonian `H`. -/
noncomputable def groundEnergy {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι) : ℝ :=
  hH.eigenvalues j₀

/-- The normalized ground state `|Ψ₀⟩` corresponding to eigenindex `j₀` of `H`. -/
noncomputable def groundState {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι) :
    EuclideanSpace ℂ ι :=
  hH.eigenvectorBasis j₀

/-- The pure ground-state density matrix `ρ₀ = |Ψ₀⟩⟨Ψ₀|`. -/
noncomputable def groundDensity {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι) :
    Matrix ι ι ℂ :=
  Cslib.Quantum.pureState (groundState hH j₀)

/-- The ground-state orthogonal projector `P = |Ψ₀⟩⟨Ψ₀|`. -/
noncomputable def groundProj {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι) :
    Matrix ι ι ℂ :=
  groundDensity hH j₀

/-- The orthogonal complement projector `P⊥ = I - |Ψ₀⟩⟨Ψ₀|`. -/
noncomputable def excitedProj {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι) :
    Matrix ι ι ℂ :=
  1 - groundProj hH j₀

/-- The spectral Moore–Penrose pseudoinverse
`K⁺ = ∑_{j ≠ j₀} (Eⱼ - E₀)⁻¹ |Ψⱼ⟩⟨Ψⱼ|` of `K = H - E₀ I`. -/
noncomputable def shiftedPinv {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι) :
    Matrix ι ι ℂ :=
  ∑ j ∈ Finset.univ.erase j₀,
    (((hH.eigenvalues j - groundEnergy hH j₀)⁻¹ : ℝ) : ℂ) •
      Cslib.Quantum.pureState (hH.eigenvectorBasis j)

/-- The connected perturbation `B = H_I - ⟨Ψ₀|H_I|Ψ₀⟩ I`. -/
noncomputable def connectedPerturbation (H_I : Matrix ι ι ℂ) (ψ₀ : EuclideanSpace ℂ ι) :
    Matrix ι ι ℂ :=
  H_I - ⟪ψ₀, toEuclideanCLM (𝕜 := ℂ) H_I ψ₀⟫_ℂ • (1 : Matrix ι ι ℂ)

/-- The response vector `|φ⟩ = B |Ψ₀⟩`. -/
noncomputable def responseVec (H_I : Matrix ι ι ℂ) (ψ₀ : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ ι :=
  toEuclideanCLM (𝕜 := ℂ) (connectedPerturbation H_I ψ₀) ψ₀

/-- The exact inverse-response vector `|y⟩ = K⁺ |φ⟩`. -/
noncomputable def invResponseVec {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) : EuclideanSpace ℂ ι :=
  toEuclideanCLM (𝕜 := ℂ) (shiftedPinv hH j₀) (responseVec H_I (groundState hH j₀))

/-- The fidelity susceptibility in spectral form (Eq. (4) of `arXiv:2608.24732`),
`χ_F = ∑_{j ≠ j₀} |⟨Ψⱼ|H_I|Ψ₀⟩|² / (Eⱼ - E₀)²`. -/
noncomputable def fidelitySusceptibility {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) : ℝ :=
  ∑ j ∈ Finset.univ.erase j₀,
    ‖⟪hH.eigenvectorBasis j, toEuclideanCLM (𝕜 := ℂ) H_I (groundState hH j₀)⟫_ℂ‖ ^ 2 /
      (hH.eigenvalues j - groundEnergy hH j₀) ^ 2

/-- The `k`-th response observable `O_k = B K^k B`. -/
noncomputable def responseObservable (H : Matrix ι ι ℂ) (E₀ : ℝ) (H_I : Matrix ι ι ℂ)
    (ψ₀ : EuclideanSpace ℂ ι) (k : ℕ) : Matrix ι ι ℂ :=
  connectedPerturbation H_I ψ₀ * (shiftedHamiltonian H E₀) ^ k * connectedPerturbation H_I ψ₀

/-- The `k`-th response moment `M_k = Re ⟨φ|K^k|φ⟩`. -/
noncomputable def responseMoment {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) (k : ℕ) : ℝ :=
  (⟪responseVec H_I (groundState hH j₀),
    toEuclideanCLM (𝕜 := ℂ) ((shiftedHamiltonian H (groundEnergy hH j₀)) ^ k)
      (responseVec H_I (groundState hH j₀))⟫_ℂ).re

/-- The integer-order response moment `M_k = ∑_{j ≠ j₀} |⟨Ψⱼ|H_I|Ψ₀⟩|² (Eⱼ - E₀)^k` for `k ∈ ℤ`. -/
noncomputable def responseMomentInt {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) (k : ℤ) : ℝ :=
  ∑ j ∈ Finset.univ.erase j₀,
    ‖⟪hH.eigenvectorBasis j, toEuclideanCLM (𝕜 := ℂ) H_I (groundState hH j₀)⟫_ℂ‖ ^ 2 *
      (hH.eigenvalues j - groundEnergy hH j₀) ^ k

/-- The positive response spectral measure
`dμ(E) = ∑_{j ≠ j₀} |⟨Ψⱼ|H_I|Ψ₀⟩|² δ(E - (Eⱼ - E₀))` on `ℝ`. -/
noncomputable def responseMeasure {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) : MeasureTheory.Measure ℝ :=
  ∑ j ∈ Finset.univ.erase j₀,
    ENNReal.ofReal
        (‖⟪hH.eigenvectorBasis j, toEuclideanCLM (𝕜 := ℂ) H_I (groundState hH j₀)⟫_ℂ‖ ^ 2) •
      MeasureTheory.Measure.dirac (hH.eigenvalues j - groundEnergy hH j₀)

/-- The excited eigenstates coupled to the ground state by `H_I`:
`{j ≠ j₀ | ⟨Ψⱼ|H_I|Ψ₀⟩ ≠ 0}`. -/
noncomputable def activeExcited {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) : Finset ι :=
  by
    classical
    exact (Finset.univ.erase j₀).filter fun j =>
      ⟪hH.eigenvectorBasis j, toEuclideanCLM (𝕜 := ℂ) H_I (groundState hH j₀)⟫_ℂ ≠ 0

/-- The many-body spectral gap `Δ_H = min_{j ≠ j₀} (Eⱼ - E₀)`. -/
noncomputable def spectralGap {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (hexc : (Finset.univ.erase j₀).Nonempty) : ℝ :=
  (Finset.univ.erase j₀).inf' hexc fun j => hH.eigenvalues j - groundEnergy hH j₀

/-- The many-body excitation bandwidth `W_H = max_{j} (Eⱼ - E₀)`. -/
noncomputable def spectralBandwidth {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι) : ℝ :=
  Finset.univ.sup' ⟨j₀, Finset.mem_univ j₀⟩ fun j => hH.eigenvalues j - groundEnergy hH j₀

/-- The Hamiltonian condition number `κ_H = W_H / Δ_H`. -/
noncomputable def hamiltonianCondNum {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (hexc : (Finset.univ.erase j₀).Nonempty) : ℝ :=
  spectralBandwidth hH j₀ / spectralGap hH j₀ hexc

/-- The minimum active excitation energy `Δ_φ = min_{j ≠ j₀, ⟨Ψⱼ|φ⟩ ≠ 0} (Eⱼ - E₀)`. -/
noncomputable def responseMinGap {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) (hact : (activeExcited hH j₀ H_I).Nonempty) : ℝ :=
  (activeExcited hH j₀ H_I).inf' hact fun j => hH.eigenvalues j - groundEnergy hH j₀

/-- The maximum active excitation energy `Λ_φ = max_{j ≠ j₀, ⟨Ψⱼ|φ⟩ ≠ 0} (Eⱼ - E₀)`. -/
noncomputable def responseMaxGap {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) (hact : (activeExcited hH j₀ H_I).Nonempty) : ℝ :=
  (activeExcited hH j₀ H_I).sup' hact fun j => hH.eigenvalues j - groundEnergy hH j₀

/-- The response condition number `κ_φ = Λ_φ / Δ_φ`. -/
noncomputable def responseCondNum {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) (hact : (activeExcited hH j₀ H_I).Nonempty) : ℝ :=
  responseMaxGap hH j₀ H_I hact / responseMinGap hH j₀ H_I hact

/-! ### Basic semantic API lemmas -/

private lemma matrix_eq_of_eigenvectorBasis {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {A B : Matrix ι ι ℂ}
    (h : ∀ k, toEuclideanCLM (𝕜 := ℂ) A (hH.eigenvectorBasis k) =
      toEuclideanCLM (𝕜 := ℂ) B (hH.eigenvectorBasis k)) : A = B := by
  have heq : (toEuclideanCLM (n := ι) (𝕜 := ℂ) A).toLinearMap =
      (toEuclideanCLM (n := ι) (𝕜 := ℂ) B).toLinearMap :=
    hH.eigenvectorBasis.toBasis.ext fun k => by
      simpa only [ContinuousLinearMap.coe_coe, OrthonormalBasis.coe_toBasis] using h k
  exact (toEuclideanCLM (n := ι) (𝕜 := ℂ)).injective (ContinuousLinearMap.coe_injective heq)

/-- Hermitian matrices are symmetric with respect to the Euclidean inner product. -/
theorem inner_toEuclideanCLM_hermitian {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (x y : EuclideanSpace ℂ ι) :
    ⟪toEuclideanCLM (𝕜 := ℂ) A x, y⟫_ℂ = ⟪x, toEuclideanCLM (𝕜 := ℂ) A y⟫_ℂ := by
  have hsym : (toEuclideanCLM (𝕜 := ℂ) A).toLinearMap.IsSymmetric := by
    simpa only [coe_toEuclideanCLM_eq_toEuclideanLin] using
      isSymmetric_toEuclideanLin_iff.mpr hA
  exact hsym x y

/-- Multiplication rule for `toEuclideanCLM`: `(A * B) v = A (B v)`. -/
theorem toEuclideanCLM_mul (A B : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    toEuclideanCLM (𝕜 := ℂ) (A * B) v =
      toEuclideanCLM (𝕜 := ℂ) A (toEuclideanCLM (𝕜 := ℂ) B v) := by
  have hm := map_mul (toEuclideanCLM (n := ι) (𝕜 := ℂ)) A B
  simpa only [mul_apply_eq_comp] using congrArg (fun f => f v) hm

/-- The ground state is `hH.eigenvectorBasis j₀`. -/
theorem groundState_eq_eigenvectorBasis {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι) :
    groundState hH j₀ = hH.eigenvectorBasis j₀ := by rfl

/-- The ground-state energy is `hH.eigenvalues j₀`. -/
theorem groundEnergy_eq_eigenvalues {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι) :
    groundEnergy hH j₀ = hH.eigenvalues j₀ := by rfl

/-- The ground state is a unit vector. -/
@[simp] theorem norm_groundState {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι) :
    ‖groundState hH j₀‖ = 1 :=
  hH.eigenvectorBasis.orthonormal.1 j₀

/-- The ground-state density matrix `ρ₀ = |Ψ₀⟩⟨Ψ₀|` is a valid density matrix. -/
theorem isDensityMatrix_groundDensity {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι) :
    Cslib.Quantum.IsDensityMatrix (groundDensity hH j₀) :=
  Cslib.Quantum.isDensityMatrix_pureState (norm_groundState hH j₀)

/-- Action of a rank-one pure state `|ψ⟩⟨ψ|` as a Euclidean linear operator:
`(|ψ⟩⟨ψ|) v = ⟨ψ, v⟩ • ψ`. -/
theorem toEuclideanCLM_pureState (ψ v : EuclideanSpace ℂ ι) :
    toEuclideanCLM (𝕜 := ℂ) (Cslib.Quantum.pureState ψ) v = ⟪ψ, v⟫_ℂ • ψ := by
  ext i
  rw [Matrix.ofLp_toEuclideanCLM, PiLp.smul_apply, smul_eq_mul]
  simp only [Matrix.mulVec, dotProduct, Cslib.Quantum.pureState_apply,
    PiLp.inner_apply, RCLike.inner_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [starRingEnd_apply]
  ring

/-- Trace expectation identity `Tr(|ψ⟩⟨ψ| A) = ⟨ψ, A ψ⟩` for any matrix `A`. -/
theorem trace_pureState_mul (ψ : EuclideanSpace ℂ ι) (A : Matrix ι ι ℂ) :
    (Cslib.Quantum.pureState ψ * A).trace = ⟪ψ, toEuclideanCLM (𝕜 := ℂ) A ψ⟫_ℂ := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Cslib.Quantum.pureState_apply,
    PiLp.inner_apply, RCLike.inner_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [starRingEnd_apply]
  ring

/-- Action of `H` on an eigenbasis vector `hH.eigenvectorBasis j`. -/
theorem toEuclideanCLM_eigenvectorBasis {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j : ι) :
    toEuclideanCLM (𝕜 := ℂ) H (hH.eigenvectorBasis j) =
      (hH.eigenvalues j : ℂ) • hH.eigenvectorBasis j := by
  ext i
  rw [Matrix.ofLp_toEuclideanCLM, PiLp.smul_apply, smul_eq_mul]
  have h := congrFun (hH.mulVec_eigenvectorBasis j) i
  simpa only [Pi.smul_apply, Complex.real_smul] using h

/-- Action of `K = H - E₀ I` on an eigenbasis vector. -/
theorem toEuclideanCLM_shiftedHamiltonian_eigenvectorBasis {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (j₀ j : ι) :
    toEuclideanCLM (𝕜 := ℂ) (shiftedHamiltonian H (groundEnergy hH j₀))
        (hH.eigenvectorBasis j) =
      ((hH.eigenvalues j - groundEnergy hH j₀ : ℝ) : ℂ) • hH.eigenvectorBasis j := by
  simp only [shiftedHamiltonian, map_sub, map_smul, map_one, sub_apply, smul_apply,
    one_apply_eq_self, toEuclideanCLM_eigenvectorBasis, Complex.ofReal_sub, sub_smul]

/-- Action of `K^k` on an eigenbasis vector. -/
theorem toEuclideanCLM_shiftedHamiltonian_pow_eigenvectorBasis {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (j₀ j : ι) (k : ℕ) :
    toEuclideanCLM (𝕜 := ℂ) ((shiftedHamiltonian H (groundEnergy hH j₀)) ^ k)
        (hH.eigenvectorBasis j) =
      (((hH.eigenvalues j - groundEnergy hH j₀) ^ k : ℝ) : ℂ) • hH.eigenvectorBasis j := by
  induction k with
  | zero =>
    simp only [pow_zero, map_one, one_apply_eq_self, Complex.ofReal_one, one_smul]
  | succ k ih =>
    rw [pow_succ', map_mul, mul_apply_eq_comp, ih, map_smul,
      toEuclideanCLM_shiftedHamiltonian_eigenvectorBasis, smul_smul, ← Complex.ofReal_mul,
      ← pow_succ]

/-- The connected perturbation `B = H_I - ⟨Ψ₀|H_I|Ψ₀⟩ I` is Hermitian when `H_I` is Hermitian. -/
theorem isHermitian_connectedPerturbation {H_I : Matrix ι ι ℂ} (hHI : H_I.IsHermitian)
    (ψ₀ : EuclideanSpace ℂ ι) :
    (connectedPerturbation H_I ψ₀).IsHermitian := by
  unfold connectedPerturbation
  have hre : star ⟪ψ₀, toEuclideanCLM (𝕜 := ℂ) H_I ψ₀⟫_ℂ =
      ⟪ψ₀, toEuclideanCLM (𝕜 := ℂ) H_I ψ₀⟫_ℂ := by
    have hsym : (toEuclideanCLM (𝕜 := ℂ) H_I).toLinearMap.IsSymmetric := by
      simpa only [coe_toEuclideanCLM_eq_toEuclideanLin] using
        isSymmetric_toEuclideanLin_iff.mpr hHI
    rw [Complex.star_def, inner_conj_symm]
    exact hsym ψ₀ ψ₀
  rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hHI.eq, hre]

/-- `K⁺` is Hermitian. -/
theorem isHermitian_shiftedPinv {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι) :
    (shiftedPinv hH j₀).IsHermitian := by
  unfold shiftedPinv
  rw [Matrix.IsHermitian, conjTranspose_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
  have hps : (Cslib.Quantum.pureState (hH.eigenvectorBasis j)).IsHermitian := by
    ext a b
    simp only [conjTranspose_apply, Cslib.Quantum.pureState_apply, star_mul', star_star]
    ring
  rw [hps.eq]

/-- `P⊥` is Hermitian. -/
theorem isHermitian_excitedProj {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι) :
    (excitedProj hH j₀).IsHermitian := by
  unfold excitedProj groundProj groundDensity
  rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_one]
  have hps : (Cslib.Quantum.pureState (groundState hH j₀)).IsHermitian := by
    ext a b
    simp only [conjTranspose_apply, Cslib.Quantum.pureState_apply, star_mul', star_star]
    ring
  rw [hps.eq]

/-- The fidelity susceptibility is always nonnegative. -/
theorem fidelitySusceptibility_nonneg {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) : 0 ≤ fidelitySusceptibility hH j₀ H_I := by
  unfold fidelitySusceptibility
  exact Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (sq_nonneg _)

/-- The spectral formula for `fidelitySusceptibility`. -/
theorem fidelitySusceptibility_eq_sum {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) :
    fidelitySusceptibility hH j₀ H_I =
      ∑ j ∈ Finset.univ.erase j₀,
        ‖⟪hH.eigenvectorBasis j, toEuclideanCLM (𝕜 := ℂ) H_I (groundState hH j₀)⟫_ℂ‖ ^ 2 /
          (hH.eigenvalues j - groundEnergy hH j₀) ^ 2 := by rfl

/-- Membership characterization of `activeExcited`. -/
theorem mem_activeExcited_iff {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) {j : ι} :
    j ∈ activeExcited hH j₀ H_I ↔
      j ≠ j₀ ∧ ⟪hH.eigenvectorBasis j, toEuclideanCLM (𝕜 := ℂ) H_I (groundState hH j₀)⟫_ℂ ≠ 0 := by
  classical
  simp only [activeExcited, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]

/-- The fidelity susceptibility is strictly positive when the active response set is nonempty. -/
theorem fidelitySusceptibility_pos {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) (hgap : ∀ j ≠ j₀, groundEnergy hH j₀ < hH.eigenvalues j)
    (hact : (activeExcited hH j₀ H_I).Nonempty) :
    0 < fidelitySusceptibility hH j₀ H_I := by
  obtain ⟨j₁, hj₁⟩ := hact
  obtain ⟨hj₁_ne, hj₁_inner⟩ := (mem_activeExcited_iff hH j₀ H_I).mp hj₁
  have hmem : j₁ ∈ Finset.univ.erase j₀ := Finset.mem_erase.mpr ⟨hj₁_ne, Finset.mem_univ j₁⟩
  let f : ι → ℝ := fun j =>
    ‖⟪hH.eigenvectorBasis j, toEuclideanCLM (𝕜 := ℂ) H_I (groundState hH j₀)⟫_ℂ‖ ^ 2 /
      (hH.eigenvalues j - groundEnergy hH j₀) ^ 2
  have hterm : 0 < f j₁ := by
    have hnum : 0 < ‖⟪hH.eigenvectorBasis j₁,
        toEuclideanCLM (𝕜 := ℂ) H_I (groundState hH j₀)⟫_ℂ‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr hj₁_inner)
    have hden : 0 < (hH.eigenvalues j₁ - groundEnergy hH j₀) ^ 2 :=
      sq_pos_of_pos (sub_pos.mpr (hgap j₁ hj₁_ne))
    exact div_pos hnum hden
  unfold fidelitySusceptibility
  exact lt_of_lt_of_le hterm (Finset.single_le_sum (f := f)
    (fun j _ => div_nonneg (sq_nonneg _) (sq_nonneg _)) hmem)

/-- The response vector `|φ⟩ = B |Ψ₀⟩` is orthogonal to the ground state `|Ψ₀⟩`. -/
theorem inner_groundState_responseVec {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) :
    ⟪groundState hH j₀, responseVec H_I (groundState hH j₀)⟫_ℂ = 0 := by
  unfold responseVec connectedPerturbation
  simp only [map_sub, map_smul, map_one, sub_apply, smul_apply, one_apply_eq_self,
    inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, norm_groundState, one_pow,
    mul_one, sub_self]

/-- Overlap of an excited eigenstate `|Ψⱼ⟩` (`j ≠ j₀`) with `|φ⟩ = B |Ψ₀⟩` equals
`⟨Ψⱼ|H_I|Ψ₀⟩`. -/
theorem inner_eigenvectorBasis_responseVec {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) {j : ι} (hj : j ≠ j₀) :
    ⟪hH.eigenvectorBasis j, responseVec H_I (groundState hH j₀)⟫_ℂ =
      ⟪hH.eigenvectorBasis j, toEuclideanCLM (𝕜 := ℂ) H_I (groundState hH j₀)⟫_ℂ := by
  unfold responseVec connectedPerturbation groundState
  have horth : ⟪hH.eigenvectorBasis j, hH.eigenvectorBasis j₀⟫_ℂ = 0 :=
    hH.eigenvectorBasis.orthonormal.2 hj
  simp only [map_sub, map_smul, map_one, sub_apply, smul_apply, one_apply_eq_self,
    inner_sub_right, inner_smul_right, horth, mul_zero, sub_zero]

/-- Action of `K⁺` on an arbitrary vector `v`. -/
theorem toEuclideanCLM_shiftedPinv_apply {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (v : EuclideanSpace ℂ ι) :
    toEuclideanCLM (𝕜 := ℂ) (shiftedPinv hH j₀) v =
      ∑ j ∈ Finset.univ.erase j₀,
        (((hH.eigenvalues j - groundEnergy hH j₀)⁻¹ : ℝ) : ℂ) •
          ⟪hH.eigenvectorBasis j, v⟫_ℂ • hH.eigenvectorBasis j := by
  unfold shiftedPinv
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    toEuclideanCLM_pureState]

/-- `K⁺` annihilates the ground state `|Ψ₀⟩`. -/
@[simp] theorem toEuclideanCLM_shiftedPinv_groundState {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (j₀ : ι) :
    toEuclideanCLM (𝕜 := ℂ) (shiftedPinv hH j₀) (groundState hH j₀) = 0 := by
  rw [toEuclideanCLM_shiftedPinv_apply]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
  rw [groundState, hH.eigenvectorBasis.orthonormal.2 hne, zero_smul, smul_zero]

/-- Action of `K⁺` on an excited eigenstate `|Ψⱼ⟩` (`j ≠ j₀`). -/
theorem toEuclideanCLM_shiftedPinv_excited {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    {j : ι} (hj : j ≠ j₀) :
    toEuclideanCLM (𝕜 := ℂ) (shiftedPinv hH j₀) (hH.eigenvectorBasis j) =
      (((hH.eigenvalues j - groundEnergy hH j₀)⁻¹ : ℝ) : ℂ) • hH.eigenvectorBasis j := by
  rw [toEuclideanCLM_shiftedPinv_apply, Finset.sum_eq_single j]
  · rw [orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal j j]
    simp only [↓reduceIte, one_smul]
  · intro k _ hkj
    rw [hH.eigenvectorBasis.orthonormal.2 hkj, zero_smul, smul_zero]
  · intro hnot
    exact absurd (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) hnot

/-- Eigenbasis expansion of the exact inverse-response vector `|y⟩ = K⁺ |φ⟩`. -/
theorem invResponseVec_eq_sum {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) :
    invResponseVec hH j₀ H_I =
      ∑ j ∈ Finset.univ.erase j₀,
        ((((hH.eigenvalues j - groundEnergy hH j₀)⁻¹ : ℝ) : ℂ) *
          ⟪hH.eigenvectorBasis j, toEuclideanCLM (𝕜 := ℂ) H_I (groundState hH j₀)⟫_ℂ) •
          hH.eigenvectorBasis j := by
  unfold invResponseVec
  rw [toEuclideanCLM_shiftedPinv_apply]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [inner_eigenvectorBasis_responseVec hH j₀ H_I (Finset.mem_erase.mp hj).1, smul_smul]

/-- Inner product of an excited eigenstate with `|y⟩ = K⁺ |φ⟩`. -/
theorem inner_eigenvectorBasis_invResponseVec {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) {j : ι} (hj : j ≠ j₀) :
    ⟪hH.eigenvectorBasis j, invResponseVec hH j₀ H_I⟫_ℂ =
      (((hH.eigenvalues j - groundEnergy hH j₀)⁻¹ : ℝ) : ℂ) *
        ⟪hH.eigenvectorBasis j, toEuclideanCLM (𝕜 := ℂ) H_I (groundState hH j₀)⟫_ℂ := by
  rw [invResponseVec_eq_sum, inner_sum, Finset.sum_eq_single j]
  · rw [inner_smul_right, orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal j j]
    simp only [↓reduceIte, mul_one]
  · intro k _ hkj
    rw [inner_smul_right, hH.eigenvectorBasis.orthonormal.2 hkj.symm, mul_zero]
  · intro hnot
    exact absurd (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) hnot

/-- `|y⟩ = K⁺ |φ⟩`. -/
theorem invResponseVec_eq_toEuclideanCLM {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) :
    invResponseVec hH j₀ H_I =
      toEuclideanCLM (𝕜 := ℂ) (shiftedPinv hH j₀) (responseVec H_I (groundState hH j₀)) := by rfl

/-- The ground state is orthogonal to `|y⟩ = K⁺ |φ⟩`. -/
@[simp] theorem inner_groundState_invResponseVec {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) :
    ⟪groundState hH j₀, invResponseVec hH j₀ H_I⟫_ℂ = 0 := by
  rw [invResponseVec_eq_sum, inner_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [inner_smul_right, groundState,
    hH.eigenvectorBasis.orthonormal.2 (Finset.mem_erase.mp hj).1.symm, mul_zero]

/-- Eigenbasis expansion of the response vector `|φ⟩ = B |Ψ₀⟩`. -/
theorem responseVec_eq_sum {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) :
    responseVec H_I (groundState hH j₀) =
      ∑ j ∈ Finset.univ.erase j₀,
        ⟪hH.eigenvectorBasis j, toEuclideanCLM (𝕜 := ℂ) H_I (groundState hH j₀)⟫_ℂ •
          hH.eigenvectorBasis j := by
  have hrepr := (hH.eigenvectorBasis.sum_repr' (responseVec H_I (groundState hH j₀))).symm
  rw [hrepr, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
  have h0 : ⟪hH.eigenvectorBasis j₀, responseVec H_I (groundState hH j₀)⟫_ℂ = 0 :=
    inner_groundState_responseVec hH j₀ H_I
  rw [h0, zero_smul, zero_add]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [inner_eigenvectorBasis_responseVec hH j₀ H_I (Finset.mem_erase.mp hj).1]

/-! ### Excited projector and Moore–Penrose pseudoinverse -/

/-- The orthogonal complement projector decomposes as `P⊥ = ∑_{j ≠ j₀} |Ψⱼ⟩⟨Ψⱼ|` (Eq. (A4)). -/
theorem excitedProj_eq_sum_pureState {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι) :
    excitedProj hH j₀ =
      ∑ j ∈ Finset.univ.erase j₀, Cslib.Quantum.pureState (hH.eigenvectorBasis j) := by
  apply matrix_eq_of_eigenvectorBasis hH
  intro k
  unfold excitedProj groundProj groundDensity
  simp only [map_sub, map_one, map_sum, sub_apply, one_apply_eq_self, toEuclideanCLM_pureState,
    FunLike.coe_sum, Finset.sum_apply]
  by_cases hk : k = j₀
  · subst hk
    rw [groundState, orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal k k]
    simp only [↓reduceIte, one_smul, sub_self]
    symm
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [hH.eigenvectorBasis.orthonormal.2 (Finset.mem_erase.mp hj).1, zero_smul]
  · rw [groundState, hH.eigenvectorBasis.orthonormal.2 (Ne.symm hk), zero_smul, sub_zero]
    symm
    rw [Finset.sum_eq_single k]
    · rw [orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal k k]
      simp only [↓reduceIte, one_smul]
    · intro j _ hjk
      rw [hH.eigenvectorBasis.orthonormal.2 hjk, zero_smul]
    · intro hnot
      exact absurd (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩) hnot

/-- Action of `P⊥` on any vector `v`: `P⊥ v = ∑_{j ≠ j₀} ⟨Ψⱼ, v⟩ |Ψⱼ⟩`. -/
theorem toEuclideanCLM_excitedProj_apply {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (v : EuclideanSpace ℂ ι) :
    toEuclideanCLM (𝕜 := ℂ) (excitedProj hH j₀) v =
      ∑ j ∈ Finset.univ.erase j₀, ⟪hH.eigenvectorBasis j, v⟫_ℂ • hH.eigenvectorBasis j := by
  rw [excitedProj_eq_sum_pureState]
  simp only [map_sum, FunLike.coe_sum, Finset.sum_apply, toEuclideanCLM_pureState]

/-- `K * K⁺ = P⊥` when `E₀` is a non-degenerate ground-state energy. -/
theorem shiftedHamiltonian_mul_shiftedPinv {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (hgap : ∀ j ≠ j₀, groundEnergy hH j₀ < hH.eigenvalues j) :
    shiftedHamiltonian H (groundEnergy hH j₀) * shiftedPinv hH j₀ = excitedProj hH j₀ := by
  apply matrix_eq_of_eigenvectorBasis hH
  intro k
  rw [toEuclideanCLM_mul]
  by_cases hk : k = j₀
  · subst hk
    rw [show hH.eigenvectorBasis k = groundState hH k from rfl,
      toEuclideanCLM_shiftedPinv_groundState, map_zero, toEuclideanCLM_excitedProj_apply]
    symm
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [groundState, hH.eigenvectorBasis.orthonormal.2 (Finset.mem_erase.mp hj).1, zero_smul]
  · have hpos : hH.eigenvalues k - groundEnergy hH j₀ ≠ 0 := sub_ne_zero.mpr (hgap k hk).ne'
    rw [toEuclideanCLM_shiftedPinv_excited hH j₀ hk, map_smul,
      toEuclideanCLM_shiftedHamiltonian_eigenvectorBasis, smul_smul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hpos, Complex.ofReal_one, one_smul, toEuclideanCLM_excitedProj_apply]
    symm
    rw [Finset.sum_eq_single k]
    · rw [orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal k k]
      simp only [↓reduceIte, one_smul]
    · intro j _ hjk
      rw [hH.eigenvectorBasis.orthonormal.2 hjk, zero_smul]
    · intro hnot
      exact absurd (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩) hnot

/-- `K⁺ * K = P⊥` when `E₀` is a non-degenerate ground-state energy. -/
theorem shiftedPinv_mul_shiftedHamiltonian {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (hgap : ∀ j ≠ j₀, groundEnergy hH j₀ < hH.eigenvalues j) :
    shiftedPinv hH j₀ * shiftedHamiltonian H (groundEnergy hH j₀) = excitedProj hH j₀ := by
  have h1 := congrArg Matrix.conjTranspose (shiftedHamiltonian_mul_shiftedPinv hH j₀ hgap)
  rw [conjTranspose_mul, (isHermitian_shiftedPinv hH j₀).eq,
    (isHermitian_shiftedHamiltonian hH _).eq, (isHermitian_excitedProj hH j₀).eq] at h1
  exact h1

/-- `K⁺` satisfies the four Moore–Penrose pseudoinverse equations for `K = H - E₀ I`. -/
theorem shiftedPinv_isMoorePenroseInverse {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (hgap : ∀ j ≠ j₀, groundEnergy hH j₀ < hH.eigenvalues j) :
    let K := shiftedHamiltonian H (groundEnergy hH j₀)
    let Kp := shiftedPinv hH j₀
    K * Kp * K = K ∧ Kp * K * Kp = Kp ∧ (K * Kp).IsHermitian ∧ (Kp * K).IsHermitian := by
  intro K Kp
  have hKKp : K * Kp = excitedProj hH j₀ := shiftedHamiltonian_mul_shiftedPinv hH j₀ hgap
  have hKpK : Kp * K = excitedProj hH j₀ := shiftedPinv_mul_shiftedHamiltonian hH j₀ hgap
  have hP := isHermitian_excitedProj hH j₀
  refine ⟨?_, ?_, hKKp ▸ hP, hKpK ▸ hP⟩
  · rw [hKKp]
    apply matrix_eq_of_eigenvectorBasis hH
    intro k
    rw [toEuclideanCLM_mul, toEuclideanCLM_shiftedHamiltonian_eigenvectorBasis, map_smul]
    by_cases hk : k = j₀
    · subst hk
      simp only [groundEnergy, sub_self, Complex.ofReal_zero, zero_smul]
    · rw [toEuclideanCLM_excitedProj_apply, Finset.sum_eq_single k]
      · rw [orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal k k]
        simp only [↓reduceIte, one_smul]
      · intro j _ hjk
        rw [hH.eigenvectorBasis.orthonormal.2 hjk, zero_smul]
      · intro hnot
        exact absurd (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩) hnot
  · rw [hKpK]
    apply matrix_eq_of_eigenvectorBasis hH
    intro k
    rw [toEuclideanCLM_mul]
    by_cases hk : k = j₀
    · subst hk
      rw [show hH.eigenvectorBasis k = groundState hH k from rfl,
        toEuclideanCLM_shiftedPinv_groundState, map_zero]
    · rw [toEuclideanCLM_shiftedPinv_excited hH j₀ hk, map_smul,
        toEuclideanCLM_excitedProj_apply, Finset.sum_eq_single k]
      · rw [orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal k k]
        simp only [↓reduceIte, one_smul]
      · intro j _ hjk
        rw [hH.eigenvectorBasis.orthonormal.2 hjk, zero_smul]
      · intro hnot
        exact absurd (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩) hnot

/-- `K⁺` equals the canonical `TauCeti` linear-map Moore–Penrose pseudoinverse of `K`. -/
theorem toEuclideanLin_shiftedPinv_eq_moorePenroseInverse {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (j₀ : ι) (hgap : ∀ j ≠ j₀, groundEnergy hH j₀ < hH.eigenvalues j) :
    Matrix.toEuclideanLin (𝕜 := ℂ) (shiftedPinv hH j₀) =
      (Matrix.toEuclideanLin (𝕜 := ℂ)
        (shiftedHamiltonian H (groundEnergy hH j₀))).moorePenroseInverse := by
  obtain ⟨h1, h2, h3, h4⟩ := shiftedPinv_isMoorePenroseInverse hH j₀ hgap
  have hlin := Matrix.isMoorePenroseInverse_toEuclideanLin_of_penrose h1 h2 h3 h4
  exact (LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse _).mp hlin

/-- `P⊥ |φ⟩ = |φ⟩` since `|φ⟩` is orthogonal to the ground state. -/
theorem toEuclideanCLM_excitedProj_responseVec {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) :
    toEuclideanCLM (𝕜 := ℂ) (excitedProj hH j₀) (responseVec H_I (groundState hH j₀)) =
      responseVec H_I (groundState hH j₀) := by
  unfold excitedProj groundProj groundDensity
  simp only [map_sub, map_one, sub_apply, one_apply_eq_self, toEuclideanCLM_pureState,
    inner_groundState_responseVec, zero_smul, sub_zero]

/-- `K |y⟩ = |φ⟩`, i.e., `K K⁺ |φ⟩ = |φ⟩`. -/
theorem toEuclideanCLM_shiftedHamiltonian_invResponseVec {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (j₀ : ι) (H_I : Matrix ι ι ℂ)
    (hgap : ∀ j ≠ j₀, groundEnergy hH j₀ < hH.eigenvalues j) :
    toEuclideanCLM (𝕜 := ℂ) (shiftedHamiltonian H (groundEnergy hH j₀))
      (invResponseVec hH j₀ H_I) = responseVec H_I (groundState hH j₀) := by
  unfold invResponseVec
  rw [← toEuclideanCLM_mul, shiftedHamiltonian_mul_shiftedPinv hH j₀ hgap,
    toEuclideanCLM_excitedProj_responseVec]

/-! ### Resolvent form and moment identities -/

/-- `χ_F = ‖|y⟩‖²` (Eq. (11)). -/
theorem fidelitySusceptibility_eq_norm_sq_invResponseVec {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (j₀ : ι) (H_I : Matrix ι ι ℂ) :
    fidelitySusceptibility hH j₀ H_I = ‖invResponseVec hH j₀ H_I‖ ^ 2 := by
  rw [← hH.eigenvectorBasis.sum_sq_norm_inner_right (invResponseVec hH j₀ H_I),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
  have h0 : ⟪hH.eigenvectorBasis j₀, invResponseVec hH j₀ H_I⟫_ℂ = 0 :=
    inner_groundState_invResponseVec hH j₀ H_I
  rw [h0, norm_zero, sq, mul_zero, zero_add]
  unfold fidelitySusceptibility
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [inner_eigenvectorBasis_invResponseVec hH j₀ H_I (Finset.mem_erase.mp hj).1,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, inv_mul_eq_div]

/-- `χ_F = Re ⟨φ|(K⁺)²|φ⟩` (Eq. (6) and Eq. (A7)). -/
theorem fidelitySusceptibility_eq_inner_shiftedPinv_sq {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (j₀ : ι) (H_I : Matrix ι ι ℂ) :
    fidelitySusceptibility hH j₀ H_I =
      (⟪responseVec H_I (groundState hH j₀),
        toEuclideanCLM (𝕜 := ℂ) ((shiftedPinv hH j₀) ^ 2)
          (responseVec H_I (groundState hH j₀))⟫_ℂ).re := by
  rw [fidelitySusceptibility_eq_norm_sq_invResponseVec]
  have hinner : ⟪invResponseVec hH j₀ H_I, invResponseVec hH j₀ H_I⟫_ℂ =
      ⟪responseVec H_I (groundState hH j₀),
        toEuclideanCLM (𝕜 := ℂ) ((shiftedPinv hH j₀) ^ 2)
          (responseVec H_I (groundState hH j₀))⟫_ℂ := by
    unfold invResponseVec
    rw [sq, toEuclideanCLM_mul, inner_toEuclideanCLM_hermitian (isHermitian_shiftedPinv hH j₀)]
  rw [← hinner, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    Complex.ofReal_re]

/-- `χ_F = Re ⟨Ψ₀|B (K⁺)² B|Ψ₀⟩` (Eq. (A7)). -/
theorem fidelitySusceptibility_eq_inner_B_shiftedPinv_sq_B {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (j₀ : ι) {H_I : Matrix ι ι ℂ} (hHI : H_I.IsHermitian) :
    fidelitySusceptibility hH j₀ H_I =
      (⟪groundState hH j₀,
        toEuclideanCLM (𝕜 := ℂ)
          (connectedPerturbation H_I (groundState hH j₀) * (shiftedPinv hH j₀) ^ 2 *
            connectedPerturbation H_I (groundState hH j₀))
          (groundState hH j₀)⟫_ℂ).re := by
  rw [fidelitySusceptibility_eq_inner_shiftedPinv_sq]
  unfold responseVec
  simp only [toEuclideanCLM_mul]
  rw [inner_toEuclideanCLM_hermitian (isHermitian_connectedPerturbation hHI _)]

/-- `M_k = Re ⟨Ψ₀|B K^k B|Ψ₀⟩` (Eq. (7) and Eq. (A10)). -/
theorem responseMoment_eq_inner_observable {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    {H_I : Matrix ι ι ℂ} (hHI : H_I.IsHermitian) (k : ℕ) :
    responseMoment hH j₀ H_I k =
      (⟪groundState hH j₀,
        toEuclideanCLM (𝕜 := ℂ)
          (responseObservable H (groundEnergy hH j₀) H_I (groundState hH j₀) k)
          (groundState hH j₀)⟫_ℂ).re := by
  unfold responseMoment responseObservable responseVec
  simp only [toEuclideanCLM_mul]
  rw [inner_toEuclideanCLM_hermitian (isHermitian_connectedPerturbation hHI _)]

/-- Scaling identity for `responseObservable`: replacing `K` by `c • K` scales `O_k` by `c^k`. -/
theorem responseObservable_smul_shifted (H : Matrix ι ι ℂ) (E₀ : ℝ) (c : ℂ)
    (H_I : Matrix ι ι ℂ) (ψ₀ : EuclideanSpace ℂ ι) (k : ℕ) :
    connectedPerturbation H_I ψ₀ * (c • shiftedHamiltonian H E₀) ^ k *
        connectedPerturbation H_I ψ₀ =
      c ^ k • responseObservable H E₀ H_I ψ₀ k := by
  unfold responseObservable
  rw [smul_pow, Matrix.mul_smul, Matrix.smul_mul]

/-- `M_k = Re Tr(ρ₀ B K^k B)` (Eq. (7) and Eq. (20)). -/
theorem responseMoment_eq_trace {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    {H_I : Matrix ι ι ℂ} (hHI : H_I.IsHermitian) (k : ℕ) :
    responseMoment hH j₀ H_I k =
      (groundDensity hH j₀ *
        responseObservable H (groundEnergy hH j₀) H_I (groundState hH j₀) k).trace.re := by
  rw [responseMoment_eq_inner_observable hH j₀ hHI k, groundDensity, trace_pureState_mul]

/-- Spectral expansion of `⟨φ|K^k|φ⟩`:
`⟨φ|K^k|φ⟩ = ∑_{j ≠ j₀} |⟨Ψⱼ|H_I|Ψ₀⟩|² (Eⱼ - E₀)^k` (Eq. (A10)). -/
theorem inner_responseVec_shiftedHamiltonian_pow {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) (k : ℕ) :
    ⟪responseVec H_I (groundState hH j₀),
      toEuclideanCLM (𝕜 := ℂ) ((shiftedHamiltonian H (groundEnergy hH j₀)) ^ k)
        (responseVec H_I (groundState hH j₀))⟫_ℂ =
      ((∑ j ∈ Finset.univ.erase j₀,
        ‖⟪hH.eigenvectorBasis j, toEuclideanCLM (𝕜 := ℂ) H_I (groundState hH j₀)⟫_ℂ‖ ^ 2 *
          (hH.eigenvalues j - groundEnergy hH j₀) ^ k : ℝ) : ℂ) := by
  rw [responseVec_eq_sum hH j₀ H_I, map_sum, sum_inner]
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [map_smul, toEuclideanCLM_shiftedHamiltonian_pow_eigenvectorBasis, smul_smul,
      inner_smul_left, inner_smul_right,
      orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal i i]
    simp only [↓reduceIte, mul_one]
    rw [mul_comm (⟪hH.eigenvectorBasis i, toEuclideanCLM (𝕜 := ℂ) H_I (groundState hH j₀)⟫_ℂ),
      ← mul_assoc, mul_comm ((starRingEnd ℂ) _), mul_assoc, Complex.conj_mul',
      Complex.ofReal_pow, Complex.ofReal_sub]
    ring
  · intro j _ hji
    rw [map_smul, toEuclideanCLM_shiftedHamiltonian_pow_eigenvectorBasis, smul_smul,
      inner_smul_left, inner_smul_right, hH.eigenvectorBasis.orthonormal.2 hji.symm,
      mul_zero, mul_zero]
  · intro hnot
    exact absurd hi hnot

/-- `M_k = ∑_{j ≠ j₀} |⟨Ψⱼ|H_I|Ψ₀⟩|² (Eⱼ - E₀)^k` (Eq. (A10)). -/
theorem responseMoment_eq_spectral_sum {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) (k : ℕ) :
    responseMoment hH j₀ H_I k =
      ∑ j ∈ Finset.univ.erase j₀,
        ‖⟪hH.eigenvectorBasis j, toEuclideanCLM (𝕜 := ℂ) H_I (groundState hH j₀)⟫_ℂ‖ ^ 2 *
          (hH.eigenvalues j - groundEnergy hH j₀) ^ k := by
  unfold responseMoment
  rw [inner_responseVec_shiftedHamiltonian_pow, Complex.ofReal_re]

/-- Spectral-sum formula for `responseMomentInt`. -/
theorem responseMomentInt_eq_sum {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) (k : ℤ) :
    responseMomentInt hH j₀ H_I k =
      ∑ j ∈ Finset.univ.erase j₀,
        ‖⟪hH.eigenvectorBasis j, toEuclideanCLM (𝕜 := ℂ) H_I (groundState hH j₀)⟫_ℂ‖ ^ 2 *
          (hH.eigenvalues j - groundEnergy hH j₀) ^ k := by rfl

/-- Nonnegative integer moments match `responseMomentInt`. -/
theorem responseMoment_eq_responseMomentInt {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) (k : ℕ) :
    responseMoment hH j₀ H_I k = responseMomentInt hH j₀ H_I k := by
  rw [responseMoment_eq_spectral_sum]
  unfold responseMomentInt
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [zpow_natCast]

/-- `χ_F = M_{-2}` (Eq. (A12)). -/
theorem responseMomentInt_neg_two_eq_fidelitySusceptibility {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (j₀ : ι) (H_I : Matrix ι ι ℂ) :
    responseMomentInt hH j₀ H_I (-2) = fidelitySusceptibility hH j₀ H_I := by
  unfold responseMomentInt fidelitySusceptibility
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [_root_.zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, div_eq_mul_inv]

/-! ### Spectral gap bounds and spectral measure integration -/

/-- `0 < Δ_φ` whenever `E₀` is a non-degenerate ground state and `activeExcited` is nonempty. -/
theorem responseMinGap_pos {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) (hgap : ∀ j ≠ j₀, groundEnergy hH j₀ < hH.eigenvalues j)
    (hact : (activeExcited hH j₀ H_I).Nonempty) :
    0 < responseMinGap hH j₀ H_I hact := by
  unfold responseMinGap
  rw [Finset.lt_inf'_iff]
  intro j hj
  exact sub_pos.mpr (hgap j ((mem_activeExcited_iff hH j₀ H_I).mp hj).1)

/-- `Δ_φ ≤ Eⱼ - E₀ ≤ Λ_φ` for every active excited state `j ∈ activeExcited`. -/
theorem excitation_mem_Icc_responseGap {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) (hact : (activeExcited hH j₀ H_I).Nonempty)
    {j : ι} (hj : j ∈ activeExcited hH j₀ H_I) :
    hH.eigenvalues j - groundEnergy hH j₀ ∈
      Set.Icc (responseMinGap hH j₀ H_I hact) (responseMaxGap hH j₀ H_I hact) :=
  ⟨Finset.inf'_le (fun k => hH.eigenvalues k - groundEnergy hH j₀) hj,
    Finset.le_sup' (fun k => hH.eigenvalues k - groundEnergy hH j₀) hj⟩

/-- Universal property of the effective response gap `Δ_φ`:
`c ≤ Δ_φ` iff every active excited state has excitation energy at least `c`. -/
theorem le_responseMinGap_iff {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) (hact : (activeExcited hH j₀ H_I).Nonempty) {c : ℝ} :
    c ≤ responseMinGap hH j₀ H_I hact ↔
      ∀ j ∈ activeExcited hH j₀ H_I, c ≤ hH.eigenvalues j - groundEnergy hH j₀ := by
  unfold responseMinGap
  exact Finset.le_inf'_iff _ _

/-- Universal property of the effective response bandwidth `Λ_φ`:
`Λ_φ ≤ c` iff every active excited state has excitation energy at most `c`. -/
theorem responseMaxGap_le_iff {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) (hact : (activeExcited hH j₀ H_I).Nonempty) {c : ℝ} :
    responseMaxGap hH j₀ H_I hact ≤ c ↔
      ∀ j ∈ activeExcited hH j₀ H_I, hH.eigenvalues j - groundEnergy hH j₀ ≤ c := by
  unfold responseMaxGap
  exact Finset.sup'_le_iff _ _

/-- `responseCondNum = responseMaxGap / responseMinGap`. -/
theorem responseCondNum_eq_div {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) (hact : (activeExcited hH j₀ H_I).Nonempty) :
    responseCondNum hH j₀ H_I hact =
      responseMaxGap hH j₀ H_I hact / responseMinGap hH j₀ H_I hact := by rfl

/-- `0 < Δ_H ≤ Δ_φ ≤ Λ_φ ≤ W_H` (Eq. (16) and Eq. (B2)). -/
theorem responseGap_bounds {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) (hgap : ∀ j ≠ j₀, groundEnergy hH j₀ < hH.eigenvalues j)
    (hact : (activeExcited hH j₀ H_I).Nonempty)
    (hexc : (Finset.univ.erase j₀).Nonempty) :
    0 < spectralGap hH j₀ hexc ∧
      spectralGap hH j₀ hexc ≤ responseMinGap hH j₀ H_I hact ∧
      responseMinGap hH j₀ H_I hact ≤ responseMaxGap hH j₀ H_I hact ∧
      responseMaxGap hH j₀ H_I hact ≤ spectralBandwidth hH j₀ := by
  have hsub : activeExcited hH j₀ H_I ⊆ Finset.univ.erase j₀ := by
    intro j hj
    exact Finset.mem_erase.mpr ⟨((mem_activeExcited_iff hH j₀ H_I).mp hj).1, Finset.mem_univ j⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold spectralGap
    rw [Finset.lt_inf'_iff]
    intro j hj
    exact sub_pos.mpr (hgap j (Finset.mem_erase.mp hj).1)
  · unfold responseMinGap spectralGap
    rw [Finset.le_inf'_iff]
    intro j hj
    exact Finset.inf'_le (fun k => hH.eigenvalues k - groundEnergy hH j₀) (hsub hj)
  · obtain ⟨j, hj⟩ := hact
    have hmem := excitation_mem_Icc_responseGap hH j₀ H_I ⟨j, hj⟩ hj
    exact hmem.1.trans hmem.2
  · unfold responseMaxGap spectralBandwidth
    rw [Finset.sup'_le_iff]
    intro j _
    exact Finset.le_sup' (fun k => hH.eigenvalues k - groundEnergy hH j₀) (Finset.mem_univ j)

/-- `1 ≤ κ_φ ≤ κ_H` (Eq. (16) and Appendix B). -/
theorem responseCondNum_bounds {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) (hgap : ∀ j ≠ j₀, groundEnergy hH j₀ < hH.eigenvalues j)
    (hact : (activeExcited hH j₀ H_I).Nonempty)
    (hexc : (Finset.univ.erase j₀).Nonempty) :
    1 ≤ responseCondNum hH j₀ H_I hact ∧
      responseCondNum hH j₀ H_I hact ≤ hamiltonianCondNum hH j₀ hexc := by
  obtain ⟨hΔpos, hΔle, hminle, hmaxle⟩ := responseGap_bounds hH j₀ H_I hgap hact hexc
  have hminpos : 0 < responseMinGap hH j₀ H_I hact := lt_of_lt_of_le hΔpos hΔle
  refine ⟨?_, ?_⟩
  · unfold responseCondNum
    exact (one_le_div hminpos).mpr hminle
  · unfold responseCondNum hamiltonianCondNum
    exact div_le_div₀ (le_trans (le_trans hΔpos.le hΔle) (le_trans hminle hmaxle))
      hmaxle hΔpos hΔle

private lemma measure_finset_sum_apply {α : Type*} (s : Finset α)
    (μ : α → Measure ℝ) (A : Set ℝ) : (∑ a ∈ s, μ a) A = ∑ a ∈ s, μ a A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private lemma integrable_finset_sum_dirac {α : Type*} (s : Finset α)
    (w : α → ℝ) (x : α → ℝ) (f : ℝ → ℝ) :
    Integrable f (∑ a ∈ s, ENNReal.ofReal (w a) • Measure.dirac (x a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, integrable_zero_measure]
  | insert a t ha iht =>
    rw [Finset.sum_insert ha]
    exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure iht

private lemma integral_finset_sum_dirac {α : Type*} (s : Finset α)
    (w : α → ℝ) (hw : ∀ a ∈ s, 0 ≤ w a) (x : α → ℝ) (f : ℝ → ℝ) :
    ∫ E, f E ∂(∑ a ∈ s, ENNReal.ofReal (w a) • Measure.dirac (x a)) =
      ∑ a ∈ s, w a * f (x a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, integral_zero_measure]
  | insert a s ha ih =>
    have hwa : 0 ≤ w a := hw a (Finset.mem_insert_self a s)
    have hws : ∀ b ∈ s, 0 ≤ w b := fun b hb => hw b (Finset.mem_insert_of_mem hb)
    have hint_a : Integrable f (ENNReal.ofReal (w a) • Measure.dirac (x a)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have hint_s : Integrable f (∑ b ∈ s, ENNReal.ofReal (w b) • Measure.dirac (x b)) :=
      integrable_finset_sum_dirac s w x f
    rw [Finset.sum_insert ha, integral_add_measure hint_a hint_s, integral_smul_measure,
      integral_dirac, ENNReal.toReal_ofReal hwa, smul_eq_mul, ih hws, Finset.sum_insert ha]

/-- The response spectral measure `μ` is supported inside `[Δ_φ, Λ_φ]` (Eq. (B3)). -/
theorem responseMeasure_compl_Icc_eq_zero {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) (hact : (activeExcited hH j₀ H_I).Nonempty) :
    responseMeasure hH j₀ H_I
      (Set.Icc (responseMinGap hH j₀ H_I hact) (responseMaxGap hH j₀ H_I hact))ᶜ = 0 := by
  unfold responseMeasure
  rw [measure_finset_sum_apply]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [smul_apply, smul_eq_mul]
  by_cases hzero : ⟪hH.eigenvectorBasis j, toEuclideanCLM (𝕜 := ℂ) H_I (groundState hH j₀)⟫_ℂ = 0
  · simp only [hzero, norm_zero, sq, mul_zero, ENNReal.ofReal_zero, zero_mul]
  · have hjact : j ∈ activeExcited hH j₀ H_I :=
      (mem_activeExcited_iff hH j₀ H_I).mpr ⟨(Finset.mem_erase.mp hj).1, hzero⟩
    have hmem := excitation_mem_Icc_responseGap hH j₀ H_I hact hjact
    rw [Measure.dirac_apply' _ measurableSet_Icc.compl,
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem), mul_zero]

/-- Integral of any function against `responseMeasure` is the finite spectral sum. -/
theorem integral_responseMeasure {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) (f : ℝ → ℝ) :
    ∫ E, f E ∂(responseMeasure hH j₀ H_I) =
      ∑ j ∈ Finset.univ.erase j₀,
        ‖⟪hH.eigenvectorBasis j, toEuclideanCLM (𝕜 := ℂ) H_I (groundState hH j₀)⟫_ℂ‖ ^ 2 *
          f (hH.eigenvalues j - groundEnergy hH j₀) := by
  unfold responseMeasure
  exact integral_finset_sum_dirac (Finset.univ.erase j₀)
    (fun j => ‖⟪hH.eigenvectorBasis j, toEuclideanCLM (𝕜 := ℂ) H_I (groundState hH j₀)⟫_ℂ‖ ^ 2)
    (fun _ _ => sq_nonneg _) (fun j => hH.eigenvalues j - groundEnergy hH j₀) f

/-- Set integral over `[Δ_φ, Λ_φ]` equals the full spectral-measure integral. -/
theorem setIntegral_Icc_responseMeasure {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) (hact : (activeExcited hH j₀ H_I).Nonempty) (f : ℝ → ℝ) :
    ∫ E in Set.Icc (responseMinGap hH j₀ H_I hact) (responseMaxGap hH j₀ H_I hact),
        f E ∂(responseMeasure hH j₀ H_I) =
      ∑ j ∈ Finset.univ.erase j₀,
        ‖⟪hH.eigenvectorBasis j, toEuclideanCLM (𝕜 := ℂ) H_I (groundState hH j₀)⟫_ℂ‖ ^ 2 *
          f (hH.eigenvalues j - groundEnergy hH j₀) := by
  rw [setIntegral_eq_integral_of_ae_compl_eq_zero]
  · exact integral_responseMeasure hH j₀ H_I f
  · rw [ae_iff]
    exact measure_mono_null (fun x hx => by
      simp only [Set.mem_ofPred_eq, not_imp] at hx
      exact hx.1) (responseMeasure_compl_Icc_eq_zero hH j₀ H_I hact)

/-- `∫_{Δ_φ}^{Λ_φ} E^k dμ(E) = M_k` for every integer `k ∈ ℤ` (Eq. (A11)). -/
theorem integral_zpow_responseMeasure {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) (hact : (activeExcited hH j₀ H_I).Nonempty) (k : ℤ) :
    ∫ E in Set.Icc (responseMinGap hH j₀ H_I hact) (responseMaxGap hH j₀ H_I hact),
        E ^ k ∂(responseMeasure hH j₀ H_I) = responseMomentInt hH j₀ H_I k := by
  rw [setIntegral_Icc_responseMeasure hH j₀ H_I hact]
  rfl

/-- `∫_{Δ_φ}^{Λ_φ} E^{-2} dμ(E) = χ_F` (Eq. (A12)). -/
theorem integral_inv_sq_responseMeasure {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) (hact : (activeExcited hH j₀ H_I).Nonempty) :
    ∫ E in Set.Icc (responseMinGap hH j₀ H_I hact) (responseMaxGap hH j₀ H_I hact),
        E⁻¹ ^ 2 ∂(responseMeasure hH j₀ H_I) = fidelitySusceptibility hH j₀ H_I := by
  rw [setIntegral_Icc_responseMeasure hH j₀ H_I hact]
  unfold fidelitySusceptibility
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inv_pow, div_eq_mul_inv]

/-- Polynomial moment estimator identity:
`∫_{Δ_φ}^{Λ_φ} p(E) dμ(E) = ∑_{k=0}^{deg p} c_k M_k` (Eq. (A14)). -/
theorem integral_poly_responseMeasure {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (H_I : Matrix ι ι ℂ) (hact : (activeExcited hH j₀ H_I).Nonempty) (p : Polynomial ℝ) :
    ∫ E in Set.Icc (responseMinGap hH j₀ H_I hact) (responseMaxGap hH j₀ H_I hact),
        p.eval E ∂(responseMeasure hH j₀ H_I) =
      ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * responseMoment hH j₀ H_I k := by
  rw [setIntegral_Icc_responseMeasure hH j₀ H_I hact]
  simp_rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [responseMoment_eq_spectral_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end FiniteDim

end Papers.arxiv_2608_24732
