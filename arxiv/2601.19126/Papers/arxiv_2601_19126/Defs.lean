module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Wang, Parastoo Sadeghi, Guodong Shi,
   "How Entanglement Reshapes the Geometry of Quantum Differential Privacy", arXiv:2601.19126
   (v2), https://arxiv.org/abs/2601.19126. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumChannel.Instrument
public import PaperLib.InformationTheory.QuantumChannel.Tensor
public import TauCeti.Analysis.Matrix.Entropy

import PaperLib.InformationTheory.QuantumEntropy.Bipartite
import PaperLib.LinearAlgebra.Matrix.LinearPreserver.RankOne
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Core Definitions for Entanglement-Constrained Quantum Local Differential Privacy

Foundational definitions and basic APIs for bipartite pure quantum states, reduced density
operators, von Neumann and Shannon entropies, the entanglement-constrained state domain
$\mathbb{H}_s$, local measurement adversaries, entanglement-constrained quantum local
differential privacy ($\mathrm{ECLM}\text{-}\varepsilon\text{-QLDP}$), induced privacy
Hamiltonians $\mathcal{K}_\phi$, extremal privacy energies $J_{\max}, J_{\min}$, and Gibbs
spectral functions.

## Main declarations

- `IsUnitVec`, `reducedLeft`, `reducedRight`, `shannonEntropyVec`, `entanglementEntropy`,
  `entanglementEntropy_eq_reducedRight`, `entanglementEntropy_prod`, `entangledPureSet`,
  `exists_entangledPureSet_witness`: bipartite pure states, partial traces, entanglement entropy,
  and $\mathbb{H}_s$.
- `measEventProb`, `IsQLDPOn`, `LocalMeasurement`, `localMeasOp`, `localMeasProb`,
  `localMeasEventProb`, `IsLocalQLDPOn`, `entangledDensitySet`, `IsECLMQLDP`: general and
  entanglement-constrained $\varepsilon$-QLDP in both pure-state and rank-one density-matrix form.
- `inducedObsA`, `inducedObsB`, `inducedObsAB`, `privacyEnergy`, `jMax`, `jMin`,
  `privacyRatio`, `optimalPrivacyRatio`, `optimalPrivacyBudget`: induced observables, privacy
  energies, and optimal privacy leakage budget $\varepsilon^*(s)$.
- `sortedEigvals`, `muVec`, `muTildeVec`, `dMax`, `dMin`, `gibbsZ`, `gibbsWeight`,
  `gibbsEnergy`, `gibbsEntropy`, `jMinRelaxed`: ordered spectral quantities and Gibbs variational
  functions.

## Source correspondence

From `main.tex` (`arXiv:2601.19126v2`):
- Section 1 (`Definition 1`, `main.tex:94-102`): `measEventProb`, `IsQLDPOn`.
- Section 1 & Section 2 (`main.tex:110-120`): `IsUnitVec`, `reducedLeft`,
  `reducedRight`, `shannonEntropyVec`, `entanglementEntropy`, `entanglementEntropy_eq_reducedRight`,
  `entanglementEntropy_prod`.
- Sections 2.1–2.2 (`\label{sec:problem}`, `Assumption 1`, `Definition 2`, `Definition 3`,
  `main.tex:254-305`): `entangledPureSet`, `entangledDensitySet` ($\mathbb{H}_s$),
  `LocalMeasurement`, `localMeasOp`, `localMeasProb`, `localMeasEventProb`, `IsLocalQLDPOn`,
  `IsECLMQLDP`.
- Section 3.1 (`\label{sec:main}`, `main.tex:315-360`): `inducedObsA`, `inducedObsB`,
  `inducedObsAB` ($\mathcal{K}_\phi$), `privacyEnergy`, `jMax`, `jMin`,
  `optimalPrivacyBudget` ($\varepsilon^*(s)$).
- Section 3.3 (`main.tex:436-531`): `sortedEigvals`, `muVec`, `muTildeVec`, `dMax`, `dMin`,
  `gibbsZ`, `gibbsWeight`, `gibbsEnergy`, `gibbsEntropy`, `jMinRelaxed`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder Kronecker MatrixOrder

namespace Papers.arxiv_2601_19126

private lemma cp_map_nonneg {n m : Type*} [Fintype n] [Fintype m]
    (φ : CStarMatrix n n ℂ →CP CStarMatrix m m ℂ) {X : CStarMatrix n n ℂ} (hX : 0 ≤ X) :
    0 ≤ φ X := by
  obtain ⟨K, hK⟩ := φ.exists_schrodingerKraus
  rw [hK X, CStarMatrix.nonneg_iff_posSemidef]
  have hX' : (CStarMatrix.ofMatrix.symm X).PosSemidef :=
    CStarMatrix.nonneg_iff_posSemidef.mp hX
  have heq : CStarMatrix.ofMatrix.symm (∑ s, K s * X * (K s).conjTranspose) =
      ∑ s, CStarMatrix.ofMatrix.symm (K s) * CStarMatrix.ofMatrix.symm X *
        (CStarMatrix.ofMatrix.symm (K s)).conjTranspose := by
    ext i j; rfl
  rw [heq]
  exact Matrix.posSemidef_sum _ fun s _ ↦
    hX'.mul_mul_conjTranspose_same (CStarMatrix.ofMatrix.symm (K s))

/-! ### Pure States, Reduced States, and Entanglement Entropy -/

section QuantumStates

/-- A complex vector `ψ : ι → ℂ` is a unit pure-state amplitude vector if
`∑ i, Complex.normSq (ψ i) = 1`. -/
@[expose] def IsUnitVec {ι : Type*} [Fintype ι] (ψ : ι → ℂ) : Prop :=
  ∑ i, Complex.normSq (ψ i) = 1

theorem isUnitVec_def {ι : Type*} [Fintype ι] (ψ : ι → ℂ) :
    IsUnitVec ψ = (∑ i, Complex.normSq (ψ i) = 1) := rfl

@[simp, grind =]
theorem isUnitVec_iff {ι : Type*} [Fintype ι] (ψ : ι → ℂ) :
    IsUnitVec ψ ↔ ∑ i, Complex.normSq (ψ i) = 1 := Iff.rfl

/-- Equivalent `v i * star (v i) = 1` normalization for a unit vector. -/
theorem IsUnitVec.sum_mul_star_eq_one {ι : Type*} [Fintype ι] {ψ : ι → ℂ}
    (hψ : IsUnitVec ψ) : ∑ i, ψ i * star (ψ i) = 1 := by
  have hterm (i : ι) : ψ i * star (ψ i) = (Complex.normSq (ψ i) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj]
  simp_rw [hterm]
  rw [← Complex.ofReal_sum, hψ, Complex.ofReal_one]

/-- A unit vector `ψ` defines a rank-one density matrix `CStarMatrix.pureState ψ`. -/
theorem IsUnitVec.isDensityMatrix_pureState {ι : Type*} [Fintype ι] {ψ : ι → ℂ}
    (hψ : IsUnitVec ψ) : CStarMatrix.IsDensityMatrix (CStarMatrix.pureState ψ) :=
  CStarMatrix.isDensityMatrix_pureState hψ.sum_mul_star_eq_one

/-- Standard basis vector `Pi.single i₀ 1` is a unit vector. -/
theorem isUnitVec_single {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι) :
    IsUnitVec (Pi.single i₀ (1 : ℂ)) := by
  rw [isUnitVec_iff, Fintype.sum_eq_single i₀]
  · simp
  · intro i hi
    simp [Pi.single_eq_of_ne hi]

/-- Reduced density matrix `ρ_A = Tr_B(|ψ⟩⟨ψ|)` on subsystem `A` of a bipartite vector
`ψ : ιA × ιB → ℂ`. -/
def reducedLeft {ιA ιB : Type*} [Fintype ιB] (ψ : ιA × ιB → ℂ) :
    Matrix ιA ιA ℂ :=
  Matrix.partialTraceRight (CStarMatrix.ofMatrix.symm (CStarMatrix.pureState ψ))

theorem reducedLeft_def {ιA ιB : Type*} [Fintype ιB] (ψ : ιA × ιB → ℂ) :
    reducedLeft ψ =
      Matrix.partialTraceRight (CStarMatrix.ofMatrix.symm (CStarMatrix.pureState ψ)) := by
  rfl

@[simp, grind =]
theorem reducedLeft_apply {ιA ιB : Type*} [Fintype ιB]
    (ψ : ιA × ιB → ℂ) (i j : ιA) :
    reducedLeft ψ i j = ∑ k : ιB, ψ (i, k) * star (ψ (j, k)) := by
  simp [reducedLeft_def, CStarMatrix.pureState_def]

/-- Reduced density matrix `ρ_B = Tr_A(|ψ⟩⟨ψ|)` on subsystem `B` of a bipartite vector
`ψ : ιA × ιB → ℂ`. -/
def reducedRight {ιA ιB : Type*} [Fintype ιA] (ψ : ιA × ιB → ℂ) :
    Matrix ιB ιB ℂ :=
  Matrix.partialTraceLeft (CStarMatrix.ofMatrix.symm (CStarMatrix.pureState ψ))

theorem reducedRight_def {ιA ιB : Type*} [Fintype ιA] (ψ : ιA × ιB → ℂ) :
    reducedRight ψ =
      Matrix.partialTraceLeft (CStarMatrix.ofMatrix.symm (CStarMatrix.pureState ψ)) := by
  rfl

@[simp, grind =]
theorem reducedRight_apply {ιA ιB : Type*} [Fintype ιA]
    (ψ : ιA × ιB → ℂ) (i j : ιB) :
    reducedRight ψ i j = ∑ k : ιA, ψ (k, i) * star (ψ (k, j)) := by
  simp [reducedRight_def, CStarMatrix.pureState_def]

/-- The left reduced state `reducedLeft ψ` of any bipartite unit vector `ψ` is a density matrix. -/
theorem IsUnitVec.isDensityMatrix_reducedLeft {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    {ψ : ιA × ιB → ℂ} (hψ : IsUnitVec ψ) : (reducedLeft ψ).IsDensityMatrix := by
  have hρ : (CStarMatrix.ofMatrix.symm (CStarMatrix.pureState ψ)).IsDensityMatrix :=
    hψ.isDensityMatrix_pureState
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨hρ.posSemidef.partialTraceRight, ?_⟩
  rw [reducedLeft_def, Matrix.trace_partialTraceRight, hρ.trace]

/-- The right reduced state `reducedRight ψ` of any bipartite unit vector `ψ` is a density
matrix. -/
theorem IsUnitVec.isDensityMatrix_reducedRight {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    {ψ : ιA × ιB → ℂ} (hψ : IsUnitVec ψ) : (reducedRight ψ).IsDensityMatrix := by
  have hρ : (CStarMatrix.ofMatrix.symm (CStarMatrix.pureState ψ)).IsDensityMatrix :=
    hψ.isDensityMatrix_pureState
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨hρ.posSemidef.partialTraceLeft, ?_⟩
  rw [reducedRight_def, Matrix.trace_partialTraceLeft, hρ.trace]

/-- Shannon entropy `H(p) = - ∑ j, p_j log p_j` of a finite real vector `p : Fin N → ℝ`. -/
@[expose] def shannonEntropyVec {N : ℕ} (p : Fin N → ℝ) : ℝ :=
  ∑ j : Fin N, Real.negMulLog (p j)

theorem shannonEntropyVec_def {N : ℕ} (p : Fin N → ℝ) :
    shannonEntropyVec p = ∑ j : Fin N, Real.negMulLog (p j) := rfl

/-- Shannon entropy of a probability vector is nonnegative. -/
theorem shannonEntropyVec_nonneg {N : ℕ} {p : Fin N → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) : 0 ≤ shannonEntropyVec p := by
  refine Finset.sum_nonneg fun j _ ↦ Real.negMulLog_nonneg (hp0 j) ?_
  calc p j ≤ ∑ i, p i := Finset.single_le_sum (fun i _ ↦ hp0 i) (Finset.mem_univ j)
    _ = 1 := hp1

/-- Shannon entropy of a probability vector on `Fin N` is at most `log N`. -/
theorem shannonEntropyVec_le_log {N : ℕ} {p : Fin N → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) : shannonEntropyVec p ≤ Real.log N := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [shannonEntropyVec]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have hterm (j : Fin N) : Real.negMulLog (p j) ≤ (N : ℝ)⁻¹ - p j + p j * Real.log N := by
    have hmul : Real.negMulLog (p j * (N : ℝ)) =
        (N : ℝ) * Real.negMulLog (p j) + p j * Real.negMulLog (N : ℝ) :=
      Real.negMulLog_mul (p j) (N : ℝ)
    have hle : Real.negMulLog (p j * (N : ℝ)) ≤ 1 - p j * (N : ℝ) :=
      Real.negMulLog_le_one_sub_self (mul_nonneg (hp0 j) hNpos.le)
    rw [hmul, Real.negMulLog_def] at hle
    dsimp only at hle
    have hle' : (N : ℝ) * Real.negMulLog (p j) ≤
        1 - p j * (N : ℝ) + p j * (N : ℝ) * Real.log N := by
      rw [Real.negMulLog_def]
      dsimp only
      linarith
    have hdiv : Real.negMulLog (p j) ≤
        (1 - p j * (N : ℝ) + p j * (N : ℝ) * Real.log N) / (N : ℝ) :=
      (le_div_iff₀ hNpos).mpr (by simpa [mul_comm] using hle')
    calc Real.negMulLog (p j)
        ≤ (1 - p j * (N : ℝ) + p j * (N : ℝ) * Real.log N) / (N : ℝ) := hdiv
      _ = (N : ℝ)⁻¹ - p j + p j * Real.log N := by field_simp [hNpos.ne']
  calc shannonEntropyVec p
      ≤ ∑ j : Fin N, ((N : ℝ)⁻¹ - p j + p j * Real.log N) :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ = ∑ j : Fin N, (N : ℝ)⁻¹ - ∑ j : Fin N, p j + (∑ j : Fin N, p j) * Real.log N := by
        simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_mul]
    _ = 1 - 1 + 1 * Real.log N := by
        simp [hp1, mul_inv_cancel₀ hNpos.ne']
    _ = Real.log N := by ring

/-- Uniform distribution on `Fin N` (`0 < N`) has Shannon entropy `log N`. -/
theorem shannonEntropyVec_uniform {N : ℕ} (hN : 0 < N) :
    shannonEntropyVec (fun _ : Fin N ↦ (N : ℝ)⁻¹) = Real.log N := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [shannonEntropyVec, Real.negMulLog, Real.log_inv]
  field_simp [hNne]

/-- Entanglement entropy `E(ψ) = S(ρ_A)` of a bipartite pure state `ψ : ιA × ιB → ℂ`, defined as
the von Neumann entropy of its reduced density matrix `reducedLeft ψ`. -/
def entanglementEntropy {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    (ψ : ιA × ιB → ℂ) : ℝ :=
  (reducedLeft ψ).vonNeumannEntropy

private lemma ofMatrix_symm_pureState {ι : Type*} (ψ : ι → ℂ) :
    CStarMatrix.ofMatrix.symm (CStarMatrix.pureState ψ) = Matrix.pureVecDensity ψ := by
  simp [CStarMatrix.pureState_def, Matrix.pureVecDensity_def]

theorem entanglementEntropy_def {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    (ψ : ιA × ιB → ℂ) :
    entanglementEntropy ψ = (reducedLeft ψ).vonNeumannEntropy := by rfl

/-- Symmetry of bipartite pure-state entanglement entropy: `S(ρ_A) = S(ρ_B)`. -/
theorem entanglementEntropy_eq_reducedRight {ιA ιB : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (ψ : ιA × ιB → ℂ) :
    entanglementEntropy ψ = (reducedRight ψ).vonNeumannEntropy := by
  have hL : reducedLeft ψ = (Matrix.pureVecDensity ψ).partialTraceRight := by
    rw [reducedLeft_def, ofMatrix_symm_pureState]
  have hR : reducedRight ψ = (Matrix.pureVecDensity ψ).partialTraceLeft := by
    rw [reducedRight_def, ofMatrix_symm_pureState]
  rw [entanglementEntropy_def, hL, hR]
  exact Matrix.vonNeumannEntropy_partialTraceRight_pureVecDensity ψ

/-- Product pure states `u ⊗ v` of unit vectors have zero entanglement entropy. -/
theorem entanglementEntropy_prod {ιA ιB : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    {u : ιA → ℂ} {v : ιB → ℂ} (hu : IsUnitVec u) (hv : IsUnitVec v) :
    entanglementEntropy (fun p : ιA × ιB ↦ u p.1 * v p.2) = 0 := by
  have hu' : ∑ i, ‖u i‖ ^ 2 = 1 := by
    simpa [Complex.normSq_eq_norm_sq] using hu
  have hv' : ∑ j, ‖v j‖ ^ 2 = 1 := by
    simpa [Complex.normSq_eq_norm_sq] using hv
  have hL : reducedLeft (fun p : ιA × ιB ↦ u p.1 * v p.2) =
      (Matrix.pureVecDensity (fun p : ιA × ιB ↦ u p.1 * v p.2)).partialTraceRight := by
    rw [reducedLeft_def, ofMatrix_symm_pureState]
  rw [entanglementEntropy_def, hL]
  exact Matrix.vonNeumannEntropy_partialTraceRight_pureVecDensity_prod hu' hv'

/-- Entanglement entropy of any bipartite unit state is nonnegative. -/
theorem IsUnitVec.entanglementEntropy_nonneg {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] {ψ : ιA × ιB → ℂ} (hψ : IsUnitVec ψ) :
    0 ≤ entanglementEntropy ψ :=
  hψ.isDensityMatrix_reducedLeft.vonNeumannEntropy_nonneg

/-- Entanglement entropy of any bipartite unit state is bounded above by `log (Fintype.card ιA)`. -/
theorem IsUnitVec.entanglementEntropy_le_log_card {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] {ψ : ιA × ιB → ℂ} (hψ : IsUnitVec ψ) :
    entanglementEntropy ψ ≤ Real.log (Fintype.card ιA) :=
  hψ.isDensityMatrix_reducedLeft.vonNeumannEntropy_le_log_card

/-- A computational-basis product state `Pi.single (a₀, b₀) 1` has zero entanglement entropy. -/
theorem entanglementEntropy_single {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] (a₀ : ιA) (b₀ : ιB) :
    entanglementEntropy (Pi.single (a₀, b₀) (1 : ℂ)) = 0 := by
  set A : Matrix ιA ιA ℂ := reducedLeft (Pi.single (a₀, b₀) (1 : ℂ))
  have hA_entry (i j : ιA) : A i j = if i = a₀ ∧ j = a₀ then 1 else 0 := by
    simp only [A, reducedLeft_apply]
    rw [Fintype.sum_eq_single b₀]
    · by_cases hi : i = a₀ <;> by_cases hj : j = a₀ <;>
        simp [hi, hj, Prod.ext_iff]
    · intro b hb
      simp [Pi.single_eq_of_ne (fun h : (i, b) = (a₀, b₀) ↦ hb (congrArg Prod.snd h))]
  have hA_herm : A.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, hA_entry]
    by_cases hi : i = a₀ <;> by_cases hj : j = a₀ <;> simp [hi, hj]
  have hA_idem : A * A = A := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_eq_single a₀]
    · simp only [hA_entry]
      by_cases hi : i = a₀ <;> by_cases hj : j = a₀ <;> simp [hi, hj]
    · intro k hk
      simp [hA_entry, hk]
  rw [entanglementEntropy_def, hA_herm.vonNeumannEntropy_eq_sum_negMulLog]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  set v := hA_herm.eigenvectorBasis i
  set μ : ℝ := hA_herm.eigenvalues i
  have hv1 : A.mulVec v = (μ : ℂ) • (v : ιA → ℂ) := hA_herm.mulVec_eigenvectorBasis i
  have hv2 : (A * A).mulVec v = ((μ * μ : ℝ) : ℂ) • (v : ιA → ℂ) := by
    rw [← Matrix.mulVec_mulVec, hv1, Matrix.mulVec_smul, hv1, smul_smul, ← Complex.ofReal_mul]
  rw [hA_idem, hv1] at hv2
  have hvne : (v : ιA → ℂ) ≠ 0 := by
    intro h0
    have hnorm := hA_herm.eigenvectorBasis.orthonormal.ne_zero i
    exact hnorm (PiLp.ext fun k ↦ congr_fun h0 k)
  have hμ_eq : ((μ : ℝ) : ℂ) = ((μ * μ : ℝ) : ℂ) := smul_left_injective ℂ hvne hv2
  have hμ : μ = 0 ∨ μ = 1 := by
    have hsq : μ = μ * μ := Complex.ofReal_injective hμ_eq
    have hfac : μ * (μ - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  rcases hμ with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Canonical maximally entangled state `ψ_max(i, j) = N⁻¹/² δ_{i, j}` on `Fin N × Fin N`. -/
def maxEntangledVec (N : ℕ) : Fin N × Fin N → ℂ :=
  fun p ↦ if p.1 = p.2 then ((Real.sqrt N : ℝ)⁻¹ : ℂ) else 0

theorem isUnitVec_maxEntangledVec {N : ℕ} (hN : 0 < N) :
    IsUnitVec (maxEntangledVec N) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [isUnitVec_iff, Fintype.sum_prod_type]
  have hrow (i : Fin N) :
      ∑ j : Fin N, Complex.normSq (maxEntangledVec N (i, j)) = (N : ℝ)⁻¹ := by
    rw [Fintype.sum_eq_single i]
    · simp [maxEntangledVec, Complex.normSq_ofReal]
    · intro j hj
      simp [maxEntangledVec, hj.symm]
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ hNpos.ne'

theorem reducedLeft_maxEntangledVec {N : ℕ} (hN : 0 < N) :
    reducedLeft (maxEntangledVec N) = (N : ℝ)⁻¹ • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  ext i j
  rw [reducedLeft_apply, Fintype.sum_eq_single i, Matrix.smul_apply, Matrix.one_apply]
  · by_cases hij : i = j
    · subst hij
      have hsq : ((Real.sqrt N : ℝ)⁻¹ : ℂ) * ((Real.sqrt N : ℝ)⁻¹ : ℂ) =
          ((N : ℝ)⁻¹ : ℂ) := by
        exact_mod_cast (show (Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹ = (N : ℝ)⁻¹ by
          rw [← mul_inv, Real.mul_self_sqrt hNpos.le])
      simp [maxEntangledVec, hsq]
    · simp [maxEntangledVec, hij, Ne.symm hij]
  · intro k hk
    simp [maxEntangledVec, hk.symm]

theorem entanglementEntropy_maxEntangledVec {N : ℕ} (hN : 0 < N) :
    entanglementEntropy (maxEntangledVec N) = Real.log N := by
  rw [entanglementEntropy_def, reducedLeft_maxEntangledVec hN]
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  simpa using Matrix.vonNeumannEntropy_inv_card_smul_one (𝕜 := ℂ) (m := Fin N)

/-- The entanglement-constrained pure state domain
`ℍ_s = { ψ : ιA × ιB → ℂ | IsUnitVec ψ ∧ s ≤ entanglementEntropy ψ }`. -/
@[expose]
def entangledPureSet (ιA ιB : Type*) [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    (s : ℝ) : Set (ιA × ιB → ℂ) :=
  { ψ | IsUnitVec ψ ∧ s ≤ entanglementEntropy ψ }

theorem mem_entangledPureSet_iff {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    {s : ℝ} {ψ : ιA × ιB → ℂ} :
    ψ ∈ entangledPureSet ιA ιB s ↔ IsUnitVec ψ ∧ s ≤ entanglementEntropy ψ := Iff.rfl

/-- Increasing the entanglement threshold `s` shrinks `entangledPureSet`. -/
theorem entangledPureSet_anti (ιA ιB : Type*) [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) :
    entangledPureSet ιA ιB s₂ ⊆ entangledPureSet ιA ιB s₁ :=
  fun _ hψ ↦ ⟨hψ.1, hs.trans hψ.2⟩

/-- For `s ≤ 0` and nonempty subsystems, `entangledPureSet ιA ιB s` is nonempty. -/
theorem nonempty_entangledPureSet_of_le_zero (ιA ιB : Type*) [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [Nonempty ιA] [Nonempty ιB] {s : ℝ} (hs : s ≤ 0) :
    (entangledPureSet ιA ιB s).Nonempty := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty ιA›
  obtain ⟨b₀⟩ := ‹Nonempty ιB›
  refine ⟨Pi.single (a₀, b₀) 1, isUnitVec_single (a₀, b₀), ?_⟩
  rw [entanglementEntropy_single]
  exact hs

/-- On `Fin N × Fin N` (`0 < N`), `entangledPureSet (Fin N) (Fin N) s` is nonempty for all
`s ≤ Real.log N`. -/
theorem nonempty_entangledPureSet_fin {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : s ≤ Real.log N) :
    (entangledPureSet (Fin N) (Fin N) s).Nonempty := by
  refine ⟨maxEntangledVec N, isUnitVec_maxEntangledVec hN, ?_⟩
  rw [entanglementEntropy_maxEntangledVec hN]
  exact hs

/-- Non-degenerate witness showing `entangledPureSet (Fin 2) (Fin 2) (Real.log 2)` is nonempty
and contains a strictly entangled pure state (`0 < entanglementEntropy ψ`). -/
theorem exists_entangledPureSet_witness :
    ∃ ψ : Fin 2 × Fin 2 → ℂ,
      ψ ∈ entangledPureSet (Fin 2) (Fin 2) (Real.log 2) ∧ 0 < entanglementEntropy ψ := by
  have h2 : 0 < (2 : ℕ) := by decide
  refine ⟨maxEntangledVec 2, ⟨isUnitVec_maxEntangledVec h2, ?_⟩, ?_⟩
  · simpa using (entanglementEntropy_maxEntangledVec h2).ge
  · rw [entanglementEntropy_maxEntangledVec h2]
    exact Real.log_pos (by norm_num)

end QuantumStates

/-! ### Local Measurement Adversaries and ECLM-ε-QLDP -/

section QuantumLDP

/-- **Definition 2 (`Local measurement adversary`, `main.tex:278-292`)**: a local measurement
(LM) adversary on `ιA × ιB` with outcome alphabets `OA` and `OB` is a pair of local quantum
observables (POVMs) `(M_A, M_B)`. -/
@[expose]
def LocalMeasurement (ιA ιB OA OB : Type*) [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] [Fintype OA] [Fintype OB] : Type _ :=
  QuantumInformation.QuantumObservable ιA OA × QuantumInformation.QuantumObservable ιB OB

/-- **Definition 2 (`main.tex:281`)**: product POVM effect `M_a ⊗ M_b` on `ιA × ιB`. -/
def localMeasOp {ιA ιB OA OB : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] [Fintype OA] [Fintype OB]
    (M : LocalMeasurement ιA ιB OA OB) (ab : OA × OB) :
    CStarMatrix (ιA × ιB) (ιA × ιB) ℂ :=
  CStarMatrix.ofMatrix
    ((CStarMatrix.ofMatrix.symm (M.1 ab.1)) ⊗ₖ (CStarMatrix.ofMatrix.symm (M.2 ab.2)))

theorem localMeasOp_def {ιA ιB OA OB : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] [Fintype OA] [Fintype OB]
    (M : LocalMeasurement ιA ιB OA OB) (ab : OA × OB) :
    localMeasOp M ab =
      CStarMatrix.ofMatrix
        ((CStarMatrix.ofMatrix.symm (M.1 ab.1)) ⊗ₖ
          (CStarMatrix.ofMatrix.symm (M.2 ab.2))) := by rfl

/-- Each product POVM effect `localMeasOp M ab` is positive in `CStarMatrix`. -/
theorem localMeasOp_nonneg {ιA ιB OA OB : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] [Fintype OA] [Fintype OB]
    (M : LocalMeasurement ιA ιB OA OB) (ab : OA × OB) :
    0 ≤ localMeasOp M ab := by
  rw [localMeasOp, CStarMatrix.nonneg_iff_posSemidef]
  exact (CStarMatrix.nonneg_iff_posSemidef.mp (M.1.nonneg ab.1)).kronecker
    (CStarMatrix.nonneg_iff_posSemidef.mp (M.2.nonneg ab.2))

/-- **Definition 2 (`main.tex:287-289`)**: Born-rule probability
`Pr[k = (a, b) | ℰ(|ψ⟩⟨ψ|)] = Re Tr((M_a ⊗ M_b) ℰ(|ψ⟩⟨ψ|))` of observing outcome
`ab = (a, b)` when measuring the channel output `ℰ(|ψ⟩⟨ψ|)` with `M`. -/
@[expose]
def localMeasProb {ιA ιB OA OB : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] [Fintype OA] [Fintype OB]
    (ℰ : QuantumInformation.QuantumChannel (ιA × ιB) (ιA × ιB))
    (M : LocalMeasurement ιA ιB OA OB) (ψ : ιA × ιB → ℂ) (ab : OA × OB) : ℝ :=
  (CStarMatrix.trace (localMeasOp M ab * ℰ (CStarMatrix.pureState ψ))).re

theorem localMeasProb_def {ιA ιB OA OB : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] [Fintype OA] [Fintype OB]
    (ℰ : QuantumInformation.QuantumChannel (ιA × ιB) (ιA × ιB))
    (M : LocalMeasurement ιA ιB OA OB) (ψ : ιA × ιB → ℂ) (ab : OA × OB) :
    localMeasProb ℰ M ψ ab =
      (CStarMatrix.trace (localMeasOp M ab * ℰ (CStarMatrix.pureState ψ))).re := rfl

/-- **Definition 2 (`main.tex:278-292`)**: event probability `Pr[M(ℰ(|ψ⟩⟨ψ|)) ∈ T]` for a
subset of outcomes `T : Finset (OA × OB)`. -/
def localMeasEventProb {ιA ιB OA OB : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] [Fintype OA] [Fintype OB]
    (ℰ : QuantumInformation.QuantumChannel (ιA × ιB) (ιA × ιB))
    (M : LocalMeasurement ιA ιB OA OB) (ψ : ιA × ιB → ℂ) (T : Finset (OA × OB)) : ℝ :=
  ∑ ab ∈ T, localMeasProb ℰ M ψ ab

theorem localMeasEventProb_def {ιA ιB OA OB : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] [Fintype OA] [Fintype OB]
    (ℰ : QuantumInformation.QuantumChannel (ιA × ιB) (ιA × ιB))
    (M : LocalMeasurement ιA ιB OA OB) (ψ : ιA × ιB → ℂ) (T : Finset (OA × OB)) :
    localMeasEventProb ℰ M ψ T = ∑ ab ∈ T, localMeasProb ℰ M ψ ab := by rfl

/-- Single-outcome Born-rule probabilities on unit vectors are nonnegative. -/
theorem localMeasProb_nonneg {ιA ιB OA OB : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] [Fintype OA] [Fintype OB]
    (ℰ : QuantumInformation.QuantumChannel (ιA × ιB) (ιA × ιB))
    (M : LocalMeasurement ιA ιB OA OB) {ψ : ιA × ιB → ℂ} (hψ : IsUnitVec ψ) (ab : OA × OB) :
    0 ≤ localMeasProb ℰ M ψ ab := by
  have hout : 0 ≤ ℰ (CStarMatrix.pureState ψ) :=
    cp_map_nonneg ℰ.toCP hψ.isDensityMatrix_pureState.nonneg
  have htr := CStarMatrix.trace_mul_nonneg (localMeasOp_nonneg M ab) hout
  exact (Complex.nonneg_iff.mp htr).1

/-- Event probabilities on unit vectors are nonnegative. -/
theorem localMeasEventProb_nonneg {ιA ιB OA OB : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] [Fintype OA] [Fintype OB]
    (ℰ : QuantumInformation.QuantumChannel (ιA × ιB) (ιA × ιB))
    (M : LocalMeasurement ιA ιB OA OB) {ψ : ιA × ιB → ℂ} (hψ : IsUnitVec ψ)
    (T : Finset (OA × OB)) :
    0 ≤ localMeasEventProb ℰ M ψ T :=
  Finset.sum_nonneg fun ab _ ↦ localMeasProb_nonneg ℰ M hψ ab

/-- Definition 3: Entanglement-constrained `ε`-quantum local differential privacy against local
measurement adversaries (`ECLM-ε-QLDP`) on `entangledPureSet ιA ιB s`. -/
@[expose]
def IsECLMQLDP {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (ℰ : QuantumInformation.QuantumChannel (ιA × ιB) (ιA × ιB)) (s ε : ℝ) : Prop :=
  ∀ (OA OB : Type) [Fintype OA] [Fintype OB]
    (M : LocalMeasurement ιA ιB OA OB) (T : Finset (OA × OB))
    {ψ ψ' : ιA × ιB → ℂ},
    ψ ∈ entangledPureSet ιA ιB s → ψ' ∈ entangledPureSet ιA ιB s →
    localMeasEventProb ℰ M ψ T ≤ Real.exp ε * localMeasEventProb ℰ M ψ' T

theorem isECLMQLDP_def {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (ℰ : QuantumInformation.QuantumChannel (ιA × ιB) (ιA × ιB)) (s ε : ℝ) :
    IsECLMQLDP ℰ s ε =
      ∀ (OA OB : Type) [Fintype OA] [Fintype OB]
        (M : LocalMeasurement ιA ιB OA OB) (T : Finset (OA × OB))
        {ψ ψ' : ιA × ιB → ℂ},
        ψ ∈ entangledPureSet ιA ιB s → ψ' ∈ entangledPureSet ιA ιB s →
        localMeasEventProb ℰ M ψ T ≤ Real.exp ε * localMeasEventProb ℰ M ψ' T := rfl

/-- Monotonicity of `IsECLMQLDP` in the privacy parameter `ε`. -/
theorem IsECLMQLDP.mono_eps {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB]
    {ℰ : QuantumInformation.QuantumChannel (ιA × ιB) (ιA × ιB)} {s ε₁ ε₂ : ℝ}
    (h : IsECLMQLDP ℰ s ε₁) (hε : ε₁ ≤ ε₂) : IsECLMQLDP ℰ s ε₂ := by
  intro OA OB _ _ M T ψ ψ' hψ hψ'
  calc localMeasEventProb ℰ M ψ T
      ≤ Real.exp ε₁ * localMeasEventProb ℰ M ψ' T := h OA OB M T hψ hψ'
    _ ≤ Real.exp ε₂ * localMeasEventProb ℰ M ψ' T :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hε)
          (localMeasEventProb_nonneg ℰ M hψ'.1 T)

/-- Monotonicity of `IsECLMQLDP` in the entanglement entropy lower bound `s`. -/
theorem IsECLMQLDP.mono_entropy {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB]
    {ℰ : QuantumInformation.QuantumChannel (ιA × ιB) (ιA × ιB)} {s₁ s₂ ε : ℝ}
    (h : IsECLMQLDP ℰ s₁ ε) (hs : s₁ ≤ s₂) : IsECLMQLDP ℰ s₂ ε :=
  fun OA OB _ _ M T _ _ hψ hψ' ↦
    h OA OB M T (entangledPureSet_anti ιA ιB hs hψ) (entangledPureSet_anti ιA ιB hs hψ')

/-- Born-rule event probability `Pr[M(ρ) ∈ T] = ∑ x ∈ T, Re Tr(M_x ρ)` for a POVM `M` and
state `ρ`. -/
def measEventProb {ι O : Type*} [Fintype ι] [DecidableEq ι] [Fintype O]
    (M : QuantumInformation.QuantumObservable ι O) (ρ : CStarMatrix ι ι ℂ)
    (T : Finset O) : ℝ :=
  ∑ x ∈ T, (CStarMatrix.trace (M x * ρ)).re

theorem measEventProb_def {ι O : Type*} [Fintype ι] [DecidableEq ι] [Fintype O]
    (M : QuantumInformation.QuantumObservable ι O) (ρ : CStarMatrix ι ι ℂ) (T : Finset O) :
    measEventProb M ρ T = ∑ x ∈ T, (CStarMatrix.trace (M x * ρ)).re := by rfl

/-- Definition 1: Quantum local differential privacy (`ε-QLDP`) of channel `ℰ` on a state domain
`D` against arbitrary finite-outcome quantum measurements `M`. -/
def IsQLDPOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ℰ : QuantumInformation.QuantumChannel ι ι)
    (D : Set (CStarMatrix ι ι ℂ)) (ε : ℝ) : Prop :=
  ∀ (O : Type) [Fintype O] (M : QuantumInformation.QuantumObservable ι O) (T : Finset O)
    {ρ ρ' : CStarMatrix ι ι ℂ},
    ρ ∈ D → ρ' ∈ D →
    measEventProb M (ℰ ρ) T ≤ Real.exp ε * measEventProb M (ℰ ρ') T

theorem isQLDPOn_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ℰ : QuantumInformation.QuantumChannel ι ι)
    (D : Set (CStarMatrix ι ι ℂ)) (ε : ℝ) :
    IsQLDPOn ℰ D ε =
      ∀ (O : Type) [Fintype O] (M : QuantumInformation.QuantumObservable ι O) (T : Finset O)
        {ρ ρ' : CStarMatrix ι ι ℂ},
        ρ ∈ D → ρ' ∈ D →
        measEventProb M (ℰ ρ) T ≤ Real.exp ε * measEventProb M (ℰ ρ') T := by rfl

/-- Density-matrix form of `ε`-QLDP against local measurement adversaries (`Definition 3`) on
a bipartite state domain `D`. -/
def IsLocalQLDPOn {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (ℰ : QuantumInformation.QuantumChannel (ιA × ιB) (ιA × ιB))
    (D : Set (CStarMatrix (ιA × ιB) (ιA × ιB) ℂ)) (ε : ℝ) : Prop :=
  ∀ (OA OB : Type) [Fintype OA] [Fintype OB]
    (M : LocalMeasurement ιA ιB OA OB) (T : Finset (OA × OB))
    {ρ ρ' : CStarMatrix (ιA × ιB) (ιA × ιB) ℂ},
    ρ ∈ D → ρ' ∈ D →
    ∑ ab ∈ T, (CStarMatrix.trace (localMeasOp M ab * ℰ ρ)).re ≤
      Real.exp ε * ∑ ab ∈ T, (CStarMatrix.trace (localMeasOp M ab * ℰ ρ')).re

theorem isLocalQLDPOn_def {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB]
    (ℰ : QuantumInformation.QuantumChannel (ιA × ιB) (ιA × ιB))
    (D : Set (CStarMatrix (ιA × ιB) (ιA × ιB) ℂ)) (ε : ℝ) :
    IsLocalQLDPOn ℰ D ε =
      ∀ (OA OB : Type) [Fintype OA] [Fintype OB]
        (M : LocalMeasurement ιA ιB OA OB) (T : Finset (OA × OB))
        {ρ ρ' : CStarMatrix (ιA × ιB) (ιA × ιB) ℂ},
        ρ ∈ D → ρ' ∈ D →
        ∑ ab ∈ T, (CStarMatrix.trace (localMeasOp M ab * ℰ ρ)).re ≤
          Real.exp ε * ∑ ab ∈ T, (CStarMatrix.trace (localMeasOp M ab * ℰ ρ')).re := by
  rfl

/-- Assumption 1 (density-operator form): the entanglement-constrained domain
`ℍ_s = { ρ ∈ D(H_AB) | rank(ρ) = 1 ∧ S(Tr_B(ρ)) ≥ s }`. -/
def entangledDensitySet (ιA ιB : Type*) [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    (s : ℝ) : Set (CStarMatrix (ιA × ιB) (ιA × ιB) ℂ) :=
  { ρ | CStarMatrix.IsDensityMatrix ρ ∧
    (CStarMatrix.ofMatrix.symm ρ).rank = 1 ∧
    s ≤ (Matrix.partialTraceRight (CStarMatrix.ofMatrix.symm ρ)).vonNeumannEntropy }

theorem mem_entangledDensitySet_iff (ιA ιB : Type*) [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    {s : ℝ} {ρ : CStarMatrix (ιA × ιB) (ιA × ιB) ℂ} :
    ρ ∈ entangledDensitySet ιA ιB s ↔
      CStarMatrix.IsDensityMatrix ρ ∧
      (CStarMatrix.ofMatrix.symm ρ).rank = 1 ∧
      s ≤ (Matrix.partialTraceRight (CStarMatrix.ofMatrix.symm ρ)).vonNeumannEntropy := Iff.rfl

/-- A ket state `CStarMatrix.pureState ψ` belongs to `entangledDensitySet ιA ιB s` if and only
if `ψ ∈ entangledPureSet ιA ιB s`. -/
theorem pureState_mem_entangledDensitySet_iff {ιA ιB : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    {s : ℝ} {ψ : ιA × ιB → ℂ} :
    CStarMatrix.pureState ψ ∈ entangledDensitySet ιA ιB s ↔ ψ ∈ entangledPureSet ιA ιB s := by
  have hS :
      Matrix.vonNeumannEntropy
        (Matrix.partialTraceRight (CStarMatrix.ofMatrix.symm (CStarMatrix.pureState ψ))) =
        entanglementEntropy ψ := by
    rw [entanglementEntropy_def, reducedLeft_def]
  rw [mem_entangledDensitySet_iff, mem_entangledPureSet_iff, hS]
  refine ⟨fun ⟨hdm, _, hs⟩ ↦ ⟨?_, hs⟩, fun ⟨hψ, hs⟩ ↦ ⟨hψ.isDensityMatrix_pureState, ?_, hs⟩⟩
  · have htr : CStarMatrix.trace (CStarMatrix.pureState ψ) = 1 := hdm.trace_eq_one
    rw [CStarMatrix.trace_pureState] at htr
    have hterm (p : ιA × ιB) : ψ p * star (ψ p) = (Complex.normSq (ψ p) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj]
    simp_rw [hterm, ← Complex.ofReal_sum] at htr
    exact Complex.ofReal_injective (htr.trans Complex.ofReal_one.symm)
  · have hvec : Matrix.pureVecDensity ψ = Matrix.vecMulVec ψ (star ψ) := by
      ext i j; simp [Matrix.pureVecDensity_apply, Matrix.vecMulVec_apply]
    rw [ofMatrix_symm_pureState, hvec, PaperLib.Matrix.rank_vecMulVec_eq_one_iff]
    have hne : ψ ≠ 0 := by
      intro h0
      rw [isUnitVec_iff, h0] at hψ
      simp at hψ
    exact ⟨hne, star_ne_zero.mpr hne⟩

/-- Every rank-one density operator in `entangledDensitySet ιA ιB s` is realized as
`CStarMatrix.pureState ψ` for some `ψ ∈ entangledPureSet ιA ιB s`. -/
theorem exists_pureState_of_mem_entangledDensitySet {ιA ιB : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    {s : ℝ} {ρ : CStarMatrix (ιA × ιB) (ιA × ιB) ℂ}
    (hρ : ρ ∈ entangledDensitySet ιA ιB s) :
    ∃ ψ ∈ entangledPureSet ιA ιB s, ρ = CStarMatrix.pureState ψ := by
  set A : Matrix (ιA × ιB) (ιA × ιB) ℂ := CStarMatrix.ofMatrix.symm ρ
  have hA_dm : A.IsDensityMatrix := (CStarMatrix.isDensityMatrix_def ρ).mp hρ.1
  have hA_herm : A.IsHermitian := hA_dm.posSemidef.1
  obtain ⟨u, v, hu, hv, hA_eq⟩ :=
    (PaperLib.Matrix.rank_eq_one_iff_exists_vecMulVec_ne_zero A).mp hρ.2.1
  obtain ⟨p₀, hp₀⟩ := Function.ne_iff.mp hu
  have hherm_entry (p q : ιA × ιB) : star (u q) * star (v p) = u p * v q := by
    have h1 : Matrix.conjTranspose A p q = A p q := congr_fun (congr_fun hA_herm p) q
    simpa [Matrix.conjTranspose_apply, hA_eq, Matrix.vecMulVec_apply, star_mul, mul_comm] using h1
  set c : ℂ := star (v p₀) / u p₀
  have hv_eq (q : ιA × ιB) : v q = c * star (u q) := by
    have h1 := hherm_entry p₀ q
    dsimp only [c]
    rw [div_mul_eq_mul_div, eq_div_iff hp₀]
    linear_combination -h1
  set S : ℝ := ∑ p : ιA × ιB, Complex.normSq (u p)
  have hS_pos : 0 < S :=
    lt_of_lt_of_le (Complex.normSq_pos.mpr hp₀)
      (Finset.single_le_sum (fun p _ ↦ Complex.normSq_nonneg (u p)) (Finset.mem_univ p₀))
  have htr : c * (S : ℂ) = 1 := by
    have htrA : A.trace = 1 := hA_dm.trace
    have hsum : A.trace = c * (S : ℂ) := by
      simp only [Matrix.trace, Matrix.diag, hA_eq, Matrix.vecMulVec_apply, hv_eq, S,
        Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      calc u p * (c * star (u p))
          = c * (u p * star (u p)) := by ring
        _ = c * (Complex.normSq (u p) : ℂ) := by rw [Complex.star_def, Complex.mul_conj]
    exact hsum.symm.trans htrA
  have hc_eq : c = ((S⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv]
    exact (mul_eq_one_iff_eq_inv₀ (Complex.ofReal_ne_zero.mpr hS_pos.ne')).mp htr
  set r : ℝ := Real.sqrt S⁻¹
  have hr_sq : (r : ℂ) * (r : ℂ) = c := by
    rw [hc_eq, ← Complex.ofReal_mul, Real.mul_self_sqrt (inv_nonneg.mpr hS_pos.le)]
  let ψ : ιA × ιB → ℂ := fun p ↦ (r : ℂ) * u p
  have hρ_eq : ρ = CStarMatrix.pureState ψ := by
    apply CStarMatrix.ofMatrix.symm.injective
    rw [ofMatrix_symm_pureState]
    ext p q
    change A p q = ψ p * star (ψ q)
    simp only [ψ, star_mul, Complex.star_def, Complex.conj_ofReal, hA_eq, Matrix.vecMulVec_apply,
      hv_eq]
    calc u p * (c * star (u q))
        = c * (u p * star (u q)) := by ring
      _ = ((r : ℂ) * (r : ℂ)) * (u p * star (u q)) := by rw [hr_sq]
      _ = (r : ℂ) * u p * ((starRingEnd ℂ) (u q) * (r : ℂ)) := by simp only [Complex.star_def]; ring
  refine ⟨ψ, ?_, hρ_eq⟩
  rw [← pureState_mem_entangledDensitySet_iff, ← hρ_eq]
  exact hρ

/-- Exact equivalence between the density-operator formulation (`IsLocalQLDPOn` on
`entangledDensitySet`) and the pure-state formulation (`IsECLMQLDP`). -/
theorem isLocalQLDPOn_entangledDensitySet_iff_isECLMQLDP {ιA ιB : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (ℰ : QuantumInformation.QuantumChannel (ιA × ιB) (ιA × ιB)) (s ε : ℝ) :
    IsLocalQLDPOn ℰ (entangledDensitySet ιA ιB s) ε ↔ IsECLMQLDP ℰ s ε := by
  refine ⟨fun h OA OB _ _ M T ψ ψ' hψ hψ' ↦ ?_, fun h OA OB _ _ M T ρ ρ' hρ hρ' ↦ ?_⟩
  · exact h OA OB M T
      (pureState_mem_entangledDensitySet_iff.mpr hψ)
      (pureState_mem_entangledDensitySet_iff.mpr hψ')
  · obtain ⟨ψ, hψ, rfl⟩ := exists_pureState_of_mem_entangledDensitySet hρ
    obtain ⟨ψ', hψ', rfl⟩ := exists_pureState_of_mem_entangledDensitySet hρ'
    exact h OA OB M T hψ hψ'

end QuantumLDP

/-! ### Induced Privacy Observables and Extremal Privacy Energies -/

section PrivacyEnergy

/-- Induced local observable `K_{φ,a} = ℰ_A†(|φ_A⟩⟨φ_A|)` on subsystem `A`. -/
@[expose] def inducedObsA {ιA : Type*} [Fintype ιA]
    (ℰA : QuantumInformation.QuantumChannel ιA ιA) (φA : ιA → ℂ) :
    CStarMatrix ιA ιA ℂ :=
  ℰA.toCP.dual (CStarMatrix.pureState φA)

theorem inducedObsA_def {ιA : Type*} [Fintype ιA]
    (ℰA : QuantumInformation.QuantumChannel ιA ιA) (φA : ιA → ℂ) :
    inducedObsA ℰA φA = ℰA.toCP.dual (CStarMatrix.pureState φA) := rfl

/-- Induced local observable `K_{φ,b} = ℰ_B†(|φ_B⟩⟨φ_B|)` on subsystem `B`. -/
@[expose] def inducedObsB {ιB : Type*} [Fintype ιB]
    (ℰB : QuantumInformation.QuantumChannel ιB ιB) (φB : ιB → ℂ) :
    CStarMatrix ιB ιB ℂ :=
  ℰB.toCP.dual (CStarMatrix.pureState φB)

theorem inducedObsB_def {ιB : Type*} [Fintype ιB]
    (ℰB : QuantumInformation.QuantumChannel ιB ιB) (φB : ιB → ℂ) :
    inducedObsB ℰB φB = ℰB.toCP.dual (CStarMatrix.pureState φB) := rfl

/-- Induced joint privacy Hamiltonian `K_φ = K_{φ,a} ⊗ K_{φ,b}`. -/
@[expose] def inducedObsAB {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    (ℰA : QuantumInformation.QuantumChannel ιA ιA)
    (ℰB : QuantumInformation.QuantumChannel ιB ιB)
    (φA : ιA → ℂ) (φB : ιB → ℂ) :
    CStarMatrix (ιA × ιB) (ιA × ιB) ℂ :=
  CStarMatrix.ofMatrix
    ((CStarMatrix.ofMatrix.symm (inducedObsA ℰA φA)) ⊗ₖ
      (CStarMatrix.ofMatrix.symm (inducedObsB ℰB φB)))

theorem inducedObsAB_def {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    (ℰA : QuantumInformation.QuantumChannel ιA ιA)
    (ℰB : QuantumInformation.QuantumChannel ιB ιB)
    (φA : ιA → ℂ) (φB : ιB → ℂ) :
    inducedObsAB ℰA ℰB φA φB =
      CStarMatrix.ofMatrix
        ((CStarMatrix.ofMatrix.symm (inducedObsA ℰA φA)) ⊗ₖ
          (CStarMatrix.ofMatrix.symm (inducedObsB ℰB φB))) := rfl

theorem inducedObsA_nonneg {ιA : Type*} [Fintype ιA]
    (ℰA : QuantumInformation.QuantumChannel ιA ιA) (φA : ιA → ℂ) :
    0 ≤ inducedObsA ℰA φA :=
  cp_map_nonneg ℰA.toCP.dual (CStarMatrix.pureState_nonneg φA)

theorem inducedObsB_nonneg {ιB : Type*} [Fintype ιB]
    (ℰB : QuantumInformation.QuantumChannel ιB ιB) (φB : ιB → ℂ) :
    0 ≤ inducedObsB ℰB φB :=
  cp_map_nonneg ℰB.toCP.dual (CStarMatrix.pureState_nonneg φB)

theorem inducedObsAB_nonneg {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    (ℰA : QuantumInformation.QuantumChannel ιA ιA)
    (ℰB : QuantumInformation.QuantumChannel ιB ιB)
    (φA : ιA → ℂ) (φB : ιB → ℂ) :
    0 ≤ inducedObsAB ℰA ℰB φA φB := by
  rw [inducedObsAB, CStarMatrix.nonneg_iff_posSemidef]
  exact (CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰA φA)).kronecker
    (CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰB φB))

/-- Privacy energy `⟨ψ| K |ψ⟩ = Re Tr(|ψ⟩⟨ψ| K)` of state `ψ` under observable `K`. -/
@[expose]
def privacyEnergy {ι : Type*} [Fintype ι] (K : CStarMatrix ι ι ℂ) (ψ : ι → ℂ) : ℝ :=
  (CStarMatrix.trace (CStarMatrix.pureState ψ * K)).re

theorem privacyEnergy_def {ι : Type*} [Fintype ι] (K : CStarMatrix ι ι ℂ) (ψ : ι → ℂ) :
    privacyEnergy K ψ = (CStarMatrix.trace (CStarMatrix.pureState ψ * K)).re := rfl

theorem privacyEnergy_nonneg {ι : Type*} [Fintype ι] {K : CStarMatrix ι ι ℂ}
    (hK : 0 ≤ K) (ψ : ι → ℂ) : 0 ≤ privacyEnergy K ψ :=
  (Complex.nonneg_iff.mp (CStarMatrix.trace_mul_nonneg (CStarMatrix.pureState_nonneg ψ) hK)).1

/-- Maximal privacy energy `J_max(K, s) = sup_{ψ ∈ ℍ_s} ⟨ψ| K |ψ⟩`. -/
@[expose]
def jMax {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    (K : CStarMatrix (ιA × ιB) (ιA × ιB) ℂ) (s : ℝ) : ℝ :=
  sSup (privacyEnergy K '' entangledPureSet ιA ιB s)

theorem jMax_def {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    (K : CStarMatrix (ιA × ιB) (ιA × ιB) ℂ) (s : ℝ) :
    jMax K s = sSup (privacyEnergy K '' entangledPureSet ιA ιB s) := rfl

/-- Minimal privacy energy `J_min(K, s) = inf_{ψ ∈ ℍ_s} ⟨ψ| K |ψ⟩`. -/
@[expose]
def jMin {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    (K : CStarMatrix (ιA × ιB) (ιA × ιB) ℂ) (s : ℝ) : ℝ :=
  sInf (privacyEnergy K '' entangledPureSet ιA ιB s)

theorem jMin_def {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    (K : CStarMatrix (ιA × ιB) (ιA × ιB) ℂ) (s : ℝ) :
    jMin K s = sInf (privacyEnergy K '' entangledPureSet ιA ιB s) := rfl

/-- Extended-real ratio `J_max(K_φ, s) / J_min(K_φ, s)` in `ℝ≥0∞` for rank-one probe `(φA, φB)`. -/
def privacyRatio {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    (ℰA : QuantumInformation.QuantumChannel ιA ιA)
    (ℰB : QuantumInformation.QuantumChannel ιB ιB)
    (s : ℝ) (φA : ιA → ℂ) (φB : ιB → ℂ) : ENNReal :=
  ENNReal.ofReal (jMax (inducedObsAB ℰA ℰB φA φB) s) /
    ENNReal.ofReal (jMin (inducedObsAB ℰA ℰB φA φB) s)

theorem privacyRatio_def {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    (ℰA : QuantumInformation.QuantumChannel ιA ιA)
    (ℰB : QuantumInformation.QuantumChannel ιB ιB)
    (s : ℝ) (φA : ιA → ℂ) (φB : ιB → ℂ) :
    privacyRatio ℰA ℰB s φA φB =
      ENNReal.ofReal (jMax (inducedObsAB ℰA ℰB φA φB) s) /
        ENNReal.ofReal (jMin (inducedObsAB ℰA ℰB φA φB) s) := by rfl

/-- Optimal privacy ratio `sup_{‖φA‖=1, ‖φB‖=1} J_max(K_φ, s) / J_min(K_φ, s)` in `ℝ≥0∞`. -/
@[expose]
def optimalPrivacyRatio {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    (ℰA : QuantumInformation.QuantumChannel ιA ιA)
    (ℰB : QuantumInformation.QuantumChannel ιB ιB)
    (s : ℝ) : ENNReal :=
  ⨆ (φA : {v : ιA → ℂ // IsUnitVec v}) (φB : {v : ιB → ℂ // IsUnitVec v}),
    privacyRatio ℰA ℰB s φA.1 φB.1

theorem optimalPrivacyRatio_def {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    (ℰA : QuantumInformation.QuantumChannel ιA ιA)
    (ℰB : QuantumInformation.QuantumChannel ιB ιB)
    (s : ℝ) :
    optimalPrivacyRatio ℰA ℰB s =
      ⨆ (φA : {v : ιA → ℂ // IsUnitVec v}) (φB : {v : ιB → ℂ // IsUnitVec v}),
        privacyRatio ℰA ℰB s φA.1 φB.1 := rfl

/-- Optimal ECLM-QLDP privacy leakage budget `ε*(s) = log (optimalPrivacyRatio ℰA ℰB s)` in
`EReal`, taking value `⊤` (`+∞`) when the mechanism is non-private. -/
def optimalPrivacyBudget {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    (ℰA : QuantumInformation.QuantumChannel ιA ιA)
    (ℰB : QuantumInformation.QuantumChannel ιB ιB)
    (s : ℝ) : EReal :=
  if optimalPrivacyRatio ℰA ℰB s = ⊤ then ⊤
  else (Real.log (optimalPrivacyRatio ℰA ℰB s).toReal : EReal)

theorem optimalPrivacyBudget_def {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    (ℰA : QuantumInformation.QuantumChannel ιA ιA)
    (ℰB : QuantumInformation.QuantumChannel ιB ιB)
    (s : ℝ) :
    optimalPrivacyBudget ℰA ℰB s =
      if optimalPrivacyRatio ℰA ℰB s = ⊤ then ⊤
      else (Real.log (optimalPrivacyRatio ℰA ℰB s).toReal : EReal) := by rfl

end PrivacyEnergy

/-! ### Ordered Eigenvalues, Multiplicities, and Gibbs Variational Functions -/

section GibbsAndSpectrum

/-- Nonincreasingly ordered eigenvalues `(σ₁, ..., σ_N)` of a Hermitian matrix on `Fin N`. -/
@[expose]
def sortedEigvals {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian) :
    Fin N → ℝ :=
  fun i ↦ hA.eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm i)

theorem sortedEigvals_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian) :
    sortedEigvals A hA =
      fun i ↦ hA.eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm i) := rfl

theorem sortedEigvals_antitone {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) :
    Antitone (sortedEigvals A hA) :=
  fun _ _ hij ↦ hA.eigenvalues₀_antitone hij

/-- Product eigenvalues `μ_i = α_i * β_i`. -/
def muVec {N : ℕ} (α β : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ α i * β i

theorem muVec_def {N : ℕ} (α β : Fin N → ℝ) :
    muVec α β = fun i ↦ α i * β i := by rfl

/-- Relaxed product eigenvalues `μ̃_i = α_i * β_N` (for `N = M + 1`). -/
def muTildeVec {M : ℕ} (α β : Fin (M + 1) → ℝ) : Fin (M + 1) → ℝ :=
  fun i ↦ α i * β (Fin.last M)

theorem muTildeVec_def {M : ℕ} (α β : Fin (M + 1) → ℝ) :
    muTildeVec α β = fun i ↦ α i * β (Fin.last M) := by rfl

/-- Multiplicity `d_max = #{j : μ_j = μ_0}` of the leading entry of `μ : Fin (M + 1) → ℝ`. -/
@[expose] def dMax {M : ℕ} (μ : Fin (M + 1) → ℝ) : ℕ :=
  (Finset.univ.filter fun j : Fin (M + 1) ↦ μ j = μ 0).card

theorem dMax_def {M : ℕ} (μ : Fin (M + 1) → ℝ) :
    dMax μ = (Finset.univ.filter fun j : Fin (M + 1) ↦ μ j = μ 0).card := rfl

/-- Multiplicity `d_min = #{j : μ̃_j = μ̃_M}` of the trailing entry of `μ̃ : Fin (M + 1) → ℝ`. -/
@[expose] def dMin {M : ℕ} (μt : Fin (M + 1) → ℝ) : ℕ :=
  (Finset.univ.filter fun j : Fin (M + 1) ↦ μt j = μt (Fin.last M)).card

theorem dMin_def {M : ℕ} (μt : Fin (M + 1) → ℝ) :
    dMin μt = (Finset.univ.filter fun j : Fin (M + 1) ↦ μt j = μt (Fin.last M)).card := rfl

theorem one_le_dMax {M : ℕ} (μ : Fin (M + 1) → ℝ) : 1 ≤ dMax μ :=
  Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, rfl⟩⟩

theorem one_le_dMin {M : ℕ} (μt : Fin (M + 1) → ℝ) : 1 ≤ dMin μt :=
  Finset.card_pos.mpr ⟨Fin.last M, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

/-- Gibbs partition function `Z(γ) = ∑ j, exp(γ * μ_j)`. -/
@[expose] def gibbsZ {N : ℕ} (μ : Fin N → ℝ) (γ : ℝ) : ℝ :=
  ∑ j : Fin N, Real.exp (γ * μ j)

theorem gibbsZ_def {N : ℕ} (μ : Fin N → ℝ) (γ : ℝ) :
    gibbsZ μ γ = ∑ j : Fin N, Real.exp (γ * μ j) := rfl

theorem gibbsZ_pos {M : ℕ} (μ : Fin (M + 1) → ℝ) (γ : ℝ) : 0 < gibbsZ μ γ :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨0, Finset.mem_univ 0⟩

/-- Gibbs probability distribution `λ_j(γ) = exp(γ * μ_j) / Z(γ)`. -/
@[expose] def gibbsWeight {N : ℕ} (μ : Fin N → ℝ) (γ : ℝ) (j : Fin N) : ℝ :=
  Real.exp (γ * μ j) / gibbsZ μ γ

theorem gibbsWeight_def {N : ℕ} (μ : Fin N → ℝ) (γ : ℝ) (j : Fin N) :
    gibbsWeight μ γ j = Real.exp (γ * μ j) / gibbsZ μ γ := rfl

theorem gibbsWeight_nonneg {M : ℕ} (μ : Fin (M + 1) → ℝ) (γ : ℝ) (j : Fin (M + 1)) :
    0 ≤ gibbsWeight μ γ j :=
  div_nonneg (Real.exp_pos _).le (gibbsZ_pos μ γ).le

theorem gibbsWeight_pos {M : ℕ} (μ : Fin (M + 1) → ℝ) (γ : ℝ) (j : Fin (M + 1)) :
    0 < gibbsWeight μ γ j :=
  div_pos (Real.exp_pos _) (gibbsZ_pos μ γ)

theorem sum_gibbsWeight {M : ℕ} (μ : Fin (M + 1) → ℝ) (γ : ℝ) :
    ∑ j : Fin (M + 1), gibbsWeight μ γ j = 1 := by
  simp only [gibbsWeight, ← Finset.sum_div, gibbsZ]
  exact div_self (gibbsZ_pos μ γ).ne'

/-- Gibbs mean energy `∑ j, μ_j * gibbsWeight μ γ j`. -/
def gibbsEnergy {N : ℕ} (μ : Fin N → ℝ) (γ : ℝ) : ℝ :=
  ∑ j : Fin N, μ j * gibbsWeight μ γ j

theorem gibbsEnergy_def {N : ℕ} (μ : Fin N → ℝ) (γ : ℝ) :
    gibbsEnergy μ γ = ∑ j : Fin N, μ j * gibbsWeight μ γ j := by rfl

/-- Gibbs Shannon entropy `H(gibbsWeight μ γ)`. -/
@[expose] def gibbsEntropy {N : ℕ} (μ : Fin N → ℝ) (γ : ℝ) : ℝ :=
  shannonEntropyVec (gibbsWeight μ γ)

theorem gibbsEntropy_def {N : ℕ} (μ : Fin N → ℝ) (γ : ℝ) :
    gibbsEntropy μ γ = shannonEntropyVec (gibbsWeight μ γ) := rfl

/-- Entropy identity `gibbsEntropy μ γ = log Z(γ) - γ * gibbsEnergy μ γ`. -/
theorem gibbsEntropy_eq_log_sub_mul {M : ℕ} (μ : Fin (M + 1) → ℝ) (γ : ℝ) :
    gibbsEntropy μ γ = Real.log (gibbsZ μ γ) - γ * gibbsEnergy μ γ := by
  have hZpos : 0 < gibbsZ μ γ := gibbsZ_pos μ γ
  have hterm (j : Fin (M + 1)) :
      Real.negMulLog (gibbsWeight μ γ j) =
        gibbsWeight μ γ j * Real.log (gibbsZ μ γ) - γ * (μ j * gibbsWeight μ γ j) := by
    have hlog : Real.log (gibbsWeight μ γ j) = γ * μ j - Real.log (gibbsZ μ γ) := by
      rw [gibbsWeight, Real.log_div (Real.exp_pos _).ne' hZpos.ne', Real.log_exp]
    rw [Real.negMulLog_def]
    dsimp only
    rw [hlog]
    ring
  simp only [gibbsEntropy, shannonEntropyVec_def, hterm, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, sum_gibbsWeight, one_mul, gibbsEnergy]

/-- Relaxed minimal privacy energy `J̃_min(μ̃, s) = inf { ∑ j, μ̃_j λ_j | λ ∈ Δ_N, H(λ) ≥ s }`. -/
@[expose] def jMinRelaxed {N : ℕ} (μt : Fin N → ℝ) (s : ℝ) : ℝ :=
  sInf { x : ℝ | ∃ lam : Fin N → ℝ,
    (∀ j, 0 ≤ lam j) ∧ ∑ j, lam j = 1 ∧ s ≤ shannonEntropyVec lam ∧ x = ∑ j, μt j * lam j }

theorem jMinRelaxed_def {N : ℕ} (μt : Fin N → ℝ) (s : ℝ) :
    jMinRelaxed μt s =
      sInf { x : ℝ | ∃ lam : Fin N → ℝ,
        (∀ j, 0 ≤ lam j) ∧ ∑ j, lam j = 1 ∧ s ≤ shannonEntropyVec lam ∧
          x = ∑ j, μt j * lam j } := rfl

end GibbsAndSpectrum

end Papers.arxiv_2601_19126
