module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Joye, Marco Merkli, "The contact
   temperature of arbitrary quantum states", arXiv:2606.31969 (v1),
   https://arxiv.org/abs/2606.31969. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveTrace
public import PaperLib.Analysis.UnboundedOperator.Multiplication
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Quantum System, Thermometer Bath, Joint Thermal Process, and Energy Flow

Formalization of the finite-dimensional quantum system and unbounded thermometer bath model from
Joye and Merkli, *The contact temperature of arbitrary quantum states* (`arXiv:2606.31969v1`),
Sections 2.1–2.2; see `Papers.arxiv-2606.31969.JointThermalModel` for the
joint system-bath Hamiltonian, shell decomposition, and energy flow functional.

## Main declarations

- **System $\mathrm{A}$**: `CanonicalSystemSpace`, `canonicalSystemBasis`,
  `IsNonDegenerateSpectrum`, `systemHamiltonianMatrix`, `densityOp`, `systemHamiltonian`,
  `population`, `systemGibbs`, and `eigenstateDensity`.
- **Thermometer bath $\mathrm{B}$**: `ThermometerSpace`, `thermometerBasis`,
  `IsCommensurateSpectrum`, `hilbertBasisDiagCLM`, `bathHamiltonian`, `bathDomain`,
  `bathPartition`, `bathGibbsWeight`, and `bathGibbsOp`.

## Source correspondence

- `\label{AGibbs}`: `systemGibbs`, `systemGibbs_apply`, `isDensityMatrix_systemGibbs`,
  `population_systemGibbs`.
- `\label{7}`: `bathDomain`, `bathHamiltonian`, `mem_bathDomain_iff_summable`,
  `isSelfAdjoint_bathHamiltonian`, `isClosed_bathHamiltonian`, `isNonnegative_bathHamiltonian`.
- `\label{thermoB}`: `bathPartition`, `bathPartition_eq_of_commensurate`, `bathGibbsOp`,
  `isPositive_bathGibbsOp`, `bathGibbsOp_mem_traceClass`, `operatorTrace_bathGibbsOp`,
  `bathGibbsOp_apply_mem_bathDomain`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Topology UniformSpace
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace LinearPMap TensorProduct lp

namespace Papers.arxiv_2606_31969

/-! ### 1. Finite-Dimensional Quantum System A, Density Matrices, and System Gibbs State -/

section SystemA

/-- Canonical concrete Hilbert space `\mathbb{C}^d` for the finite-dimensional quantum system
`\mathrm{A}`. -/
abbrev CanonicalSystemSpace (d : ℕ) : Type := EuclideanSpace ℂ (Fin d)

/-- Canonical orthonormal eigenbasis of `CanonicalSystemSpace d`. -/
def canonicalSystemBasis (d : ℕ) : OrthonormalBasis (Fin d) ℂ (CanonicalSystemSpace d) :=
  EuclideanSpace.basisFun (Fin d) ℂ

theorem canonicalSystemBasis_def (d : ℕ) :
    canonicalSystemBasis d = EuclideanSpace.basisFun (Fin d) ℂ := by rfl

@[simp, grind =]
theorem canonicalSystemBasis_apply (d : ℕ) (j : Fin d) :
    canonicalSystemBasis d j = EuclideanSpace.single j (1 : ℂ) := by
  simp [canonicalSystemBasis_def]

/-- Non-degeneracy and strict ordering `(ND)` of the system energy levels `\varepsilon`. -/
def IsNonDegenerateSpectrum {d : ℕ} (ε : Fin d → ℝ) : Prop :=
  StrictMono ε

theorem isNonDegenerateSpectrum_def {d : ℕ} (ε : Fin d → ℝ) :
    IsNonDegenerateSpectrum ε = StrictMono ε := by rfl

@[simp, grind =]
theorem isNonDegenerateSpectrum_iff {d : ℕ} {ε : Fin d → ℝ} :
    IsNonDegenerateSpectrum ε ↔ StrictMono ε := by rfl

/-- Diagonal matrix representation of the system Hamiltonian `H_{\mathrm{A}}` in its energy
eigenbasis. -/
def systemHamiltonianMatrix {d : ℕ} (ε : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal (fun j ↦ (ε j : ℂ))

theorem systemHamiltonianMatrix_def {d : ℕ} (ε : Fin d → ℝ) :
    systemHamiltonianMatrix ε = Matrix.diagonal (fun j ↦ (ε j : ℂ)) := by rfl

@[simp, grind =]
theorem systemHamiltonianMatrix_apply {d : ℕ} (ε : Fin d → ℝ) (i j : Fin d) :
    systemHamiltonianMatrix ε i j = if i = j then (ε j : ℂ) else 0 := by
  by_cases hij : i = j
  · subst hij
    simp [systemHamiltonianMatrix_def]
  · simp [systemHamiltonianMatrix_def, hij]

section SystemOperators

variable {d : ℕ} {H_A : Type*} [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A]
  [FiniteDimensional ℂ H_A]

/-- Bounded linear operator on `H_A` induced by a `d × d` complex matrix `M` with respect to an
orthonormal basis `ψA`. -/
def densityOp (ψA : OrthonormalBasis (Fin d) ℂ H_A) (M : Matrix (Fin d) (Fin d) ℂ) :
    H_A →L[ℂ] H_A :=
  (ψA.repr.symm.toContinuousLinearEquiv : EuclideanSpace ℂ (Fin d) →L[ℂ] H_A).comp
    (((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) M).comp
      (ψA.repr.toContinuousLinearEquiv : H_A →L[ℂ] EuclideanSpace ℂ (Fin d)))

omit [FiniteDimensional ℂ H_A] in
theorem densityOp_def (ψA : OrthonormalBasis (Fin d) ℂ H_A) (M : Matrix (Fin d) (Fin d) ℂ) :
    densityOp ψA M =
      (ψA.repr.symm.toContinuousLinearEquiv : EuclideanSpace ℂ (Fin d) →L[ℂ] H_A).comp
        (((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) M).comp
          (ψA.repr.toContinuousLinearEquiv : H_A →L[ℂ] EuclideanSpace ℂ (Fin d))) := by rfl

omit [FiniteDimensional ℂ H_A] in
@[simp]
theorem densityOp_zero (ψA : OrthonormalBasis (Fin d) ℂ H_A) :
    densityOp ψA (0 : Matrix (Fin d) (Fin d) ℂ) = 0 := by
  simp [densityOp_def]

omit [FiniteDimensional ℂ H_A] in
@[simp]
theorem densityOp_one (ψA : OrthonormalBasis (Fin d) ℂ H_A) :
    densityOp ψA (1 : Matrix (Fin d) (Fin d) ℂ) = ContinuousLinearMap.id ℂ H_A := by
  ext x
  simp [densityOp_def]

omit [FiniteDimensional ℂ H_A] in
@[simp]
theorem densityOp_add (ψA : OrthonormalBasis (Fin d) ℂ H_A)
    (M N : Matrix (Fin d) (Fin d) ℂ) :
    densityOp ψA (M + N) = densityOp ψA M + densityOp ψA N := by
  ext x
  simp [densityOp_def]

omit [FiniteDimensional ℂ H_A] in
@[simp]
theorem densityOp_smul (ψA : OrthonormalBasis (Fin d) ℂ H_A)
    (c : ℂ) (M : Matrix (Fin d) (Fin d) ℂ) :
    densityOp ψA (c • M) = c • densityOp ψA M := by
  ext x
  simp [densityOp_def]

omit [FiniteDimensional ℂ H_A] in
@[simp]
theorem densityOp_mul (ψA : OrthonormalBasis (Fin d) ℂ H_A)
    (M N : Matrix (Fin d) (Fin d) ℂ) :
    densityOp ψA (M * N) = densityOp ψA M ∘L densityOp ψA N := by
  ext x
  simp [densityOp_def]

omit [FiniteDimensional ℂ H_A] in
@[simp, grind =]
theorem inner_densityOp_basis (ψA : OrthonormalBasis (Fin d) ℂ H_A)
    (M : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    ⟪ψA i, densityOp ψA M (ψA j)⟫_ℂ = M i j := by
  rw [densityOp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change ⟪ψA i, ψA.repr.symm ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) M (ψA.repr (ψA j)))⟫_ℂ =
    M i j
  rw [← ψA.repr.inner_map_map, ψA.repr.apply_symm_apply, ψA.repr_self, ψA.repr_self,
    EuclideanSpace.inner_single_left]
  simp [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply]

omit [FiniteDimensional ℂ H_A] in
theorem densityOp_apply_basis (ψA : OrthonormalBasis (Fin d) ℂ H_A)
    (M : Matrix (Fin d) (Fin d) ℂ) (j : Fin d) :
    densityOp ψA M (ψA j) = ∑ i : Fin d, M i j • ψA i := by
  rw [← ψA.sum_repr' (densityOp ψA M (ψA j))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_densityOp_basis]

/-- System Hamiltonian
`H_{\mathrm{A}} = \sum_{j} \varepsilon_j |\psi_j^{\mathrm{A}}\rangle\langle\psi_j^{\mathrm{A}}|`
on `H_A`. -/
def systemHamiltonian (ε : Fin d → ℝ) (ψA : OrthonormalBasis (Fin d) ℂ H_A) :
    H_A →L[ℂ] H_A :=
  densityOp ψA (systemHamiltonianMatrix ε)

omit [FiniteDimensional ℂ H_A] in
theorem systemHamiltonian_def (ε : Fin d → ℝ) (ψA : OrthonormalBasis (Fin d) ℂ H_A) :
    systemHamiltonian ε ψA = densityOp ψA (systemHamiltonianMatrix ε) := by rfl

omit [FiniteDimensional ℂ H_A] in
@[simp, grind =]
theorem systemHamiltonian_apply_basis (ε : Fin d → ℝ) (ψA : OrthonormalBasis (Fin d) ℂ H_A)
    (j : Fin d) :
    systemHamiltonian ε ψA (ψA j) = (ε j : ℂ) • ψA j := by
  rw [systemHamiltonian_def, densityOp_apply_basis]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

omit [FiniteDimensional ℂ H_A] in
theorem inner_systemHamiltonian_basis (ε : Fin d → ℝ) (ψA : OrthonormalBasis (Fin d) ℂ H_A)
    (i j : Fin d) :
    ⟪ψA i, systemHamiltonian ε ψA (ψA j)⟫_ℂ = systemHamiltonianMatrix ε i j := by
  rw [systemHamiltonian_def, inner_densityOp_basis]

theorem adjoint_densityOp (ψA : OrthonormalBasis (Fin d) ℂ H_A)
    (M : Matrix (Fin d) (Fin d) ℂ) :
    ContinuousLinearMap.adjoint (densityOp ψA M) = densityOp ψA M.conjTranspose := by
  refine Eq.symm ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y ↦ ?_)
  rw [densityOp_def, densityOp_def]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  rw [← ψA.repr.inner_map_map, ψA.repr.apply_symm_apply]
  conv_rhs => rw [← ψA.repr.inner_map_map, ψA.repr.apply_symm_apply]
  rw [← Matrix.adjoint_toEuclideanCLM, ContinuousLinearMap.adjoint_inner_left]

theorem isSelfAdjoint_densityOp (ψA : OrthonormalBasis (Fin d) ℂ H_A)
    {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.IsHermitian) :
    IsSelfAdjoint (densityOp ψA M) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', adjoint_densityOp, hM.eq]

theorem isSelfAdjoint_systemHamiltonian (ε : Fin d → ℝ)
    (ψA : OrthonormalBasis (Fin d) ℂ H_A) :
    IsSelfAdjoint (systemHamiltonian ε ψA) := by
  refine isSelfAdjoint_densityOp ψA ?_
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Matrix.conjTranspose_apply]
  · have hji : j ≠ i := fun h ↦ hij h.symm
    simp [Matrix.conjTranspose_apply, hij, hji]

theorem isPositive_densityOp (ψA : OrthonormalBasis (Fin d) ℂ H_A)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.PosSemidef) :
    (densityOp ψA ρ).IsPositive := by
  refine ⟨(isSelfAdjoint_densityOp ψA hρ.isHermitian).isSymmetric, fun x ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply]
  change 0 ≤ RCLike.re ⟪densityOp ψA ρ x, x⟫_ℂ
  rw [← inner_conj_symm (densityOp ψA ρ x) x, RCLike.conj_re, densityOp_def,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change 0 ≤ RCLike.re ⟪x, ψA.repr.symm
    ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) ρ (ψA.repr x))⟫_ℂ
  rw [← ψA.repr.inner_map_map, ψA.repr.apply_symm_apply, Matrix.toEuclideanCLM_apply,
    Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hnonneg : 0 ≤ star (ψA.repr x).ofLp ⬝ᵥ ρ.mulVec (ψA.repr x).ofLp :=
    Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ |>.2 (ψA.repr x).ofLp
  exact (Complex.nonneg_iff.mp hnonneg).1

theorem densityOp_mem_traceClass (ψA : OrthonormalBasis (Fin d) ℂ H_A)
    (M : Matrix (Fin d) (Fin d) ℂ) :
    densityOp ψA M ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H_A H_A).finiteSubmodule := by
  have heq : densityOp ψA M =
      ∑ i : Fin d, ∑ j : Fin d, M i j • rankOne ℂ (ψA i) (ψA j) := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    conv_lhs => rw [← ψA.sum_repr' x]
    simp only [map_sum, map_smul, densityOp_apply_basis, sum_apply, smul_apply, rankOne_apply]
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_comm]
  rw [heq]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (ContinuousLinearMap.rankOne_mem_traceClass (ψA i) (ψA j))

@[simp]
theorem operatorTrace_densityOp (ψA : OrthonormalBasis (Fin d) ℂ H_A)
    (M : Matrix (Fin d) (Fin d) ℂ) :
    (densityOp ψA M).operatorTrace = M.trace := by
  rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
    (densityOp_mem_traceClass ψA M) ψA.toHilbertBasis]
  simp only [OrthonormalBasis.coe_toHilbertBasis, inner_densityOp_basis, tsum_fintype,
    Matrix.trace, Matrix.diag_apply]

theorem operatorTrace_densityOp_eq_one (ψA : OrthonormalBasis (Fin d) ℂ H_A)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.IsDensityMatrix) :
    (densityOp ψA ρ).operatorTrace = 1 := by
  rw [operatorTrace_densityOp, hρ.trace]

end SystemOperators

/-- Energy-level population `p_j = \langle \psi_j^{\mathrm{A}} | \rho | \psi_j^{\mathrm{A}} \rangle`
of a system density matrix `\rho`. -/
def population {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (j : Fin d) : ℝ :=
  RCLike.re (ρ j j)

theorem population_def {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (j : Fin d) :
    population ρ j = RCLike.re (ρ j j) := by rfl

@[simp, grind =]
theorem population_apply {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (j : Fin d) :
    population ρ j = (ρ j j).re := by rfl

theorem population_nonneg {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.PosSemidef)
    (j : Fin d) : 0 ≤ population ρ j := by
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ).2 (Pi.single j (1 : ℂ))
  have hdiag : (star (Pi.single j (1 : ℂ)) ⬝ᵥ ρ.mulVec (Pi.single j (1 : ℂ))) = ρ j j := by
    rw [Matrix.mulVec_single, dotProduct]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [Pi.single_eq_of_ne hkj]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  rw [hdiag, Complex.nonneg_iff] at h
  exact h.1

theorem sum_population_eq_one {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.IsDensityMatrix) : ∑ j : Fin d, population ρ j = 1 := by
  have htr := congrArg Complex.re hρ.trace
  simpa [population, Matrix.trace, Complex.re_sum] using htr

theorem population_eq_re_inner {d : ℕ} {H_A : Type*} [NormedAddCommGroup H_A]
    [InnerProductSpace ℂ H_A]
    (ψA : OrthonormalBasis (Fin d) ℂ H_A) (ρ : Matrix (Fin d) (Fin d) ℂ) (j : Fin d) :
    population ρ j = RCLike.re ⟪ψA j, densityOp ψA ρ (ψA j)⟫_ℂ := by
  rw [inner_densityOp_basis, population_def]

theorem re_operatorTrace_densityOp_comp_systemHamiltonian {d : ℕ} {H_A : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [FiniteDimensional ℂ H_A]
    (ε : Fin d → ℝ) (ψA : OrthonormalBasis (Fin d) ℂ H_A)
    (ρ : Matrix (Fin d) (Fin d) ℂ) :
    RCLike.re (densityOp ψA ρ ∘L systemHamiltonian ε ψA).operatorTrace =
      ∑ j : Fin d, ε j * population ρ j := by
  rw [systemHamiltonian_def, ← densityOp_mul, operatorTrace_densityOp]
  change ((ρ * systemHamiltonianMatrix ε).trace).re = _
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, systemHamiltonianMatrix_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, population_apply]
  ring

/-- System thermal equilibrium Gibbs density matrix
`\gamma_\beta = e^{-\beta H_{\mathrm{A}}} / \mathrm{Tr}(e^{-\beta H_{\mathrm{A}}})`. -/
def systemGibbs {d : ℕ} (ε : Fin d → ℝ) (β : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.gibbsDensity (β • Matrix.diagonal (fun j ↦ (ε j : ℂ))) 1

theorem systemGibbs_def {d : ℕ} (ε : Fin d → ℝ) (β : ℝ) :
    systemGibbs ε β = Matrix.gibbsDensity (β • Matrix.diagonal (fun j ↦ (ε j : ℂ))) 1 := by rfl

private theorem exp_neg_beta_systemHamiltonian {d : ℕ} (ε : Fin d → ℝ) (β : ℝ) :
    NormedSpace.exp (-((1 : ℝ)⁻¹ • (β • Matrix.diagonal (fun j ↦ (ε j : ℂ))))) =
      Matrix.diagonal (fun j ↦ (Real.exp (-β * ε j) : ℂ)) := by
  have harg : -((1 : ℝ)⁻¹ • (β • Matrix.diagonal (fun j ↦ (ε j : ℂ)))) =
      Matrix.diagonal (fun j ↦ ((-β * ε j : ℝ) : ℂ)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij, Complex.real_smul]
  rw [harg, Matrix.exp_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, Pi.coe_exp, Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
  · simp [hij]

@[simp, grind =]
theorem systemGibbs_apply {d : ℕ} (ε : Fin d → ℝ) (β : ℝ) (i j : Fin d) :
    systemGibbs ε β i j =
      if i = j then
        ((Real.exp (-β * ε j) / ∑ k : Fin d, Real.exp (-β * ε k) : ℝ) : ℂ)
      else 0 := by
  rw [systemGibbs_def, Matrix.gibbsDensity_def, exp_neg_beta_systemHamiltonian]
  have htr : RCLike.re (Matrix.diagonal (fun k : Fin d ↦ (Real.exp (-β * ε k) : ℂ))).trace =
      ∑ k : Fin d, Real.exp (-β * ε k) := by
    change ((Matrix.diagonal (fun k : Fin d ↦ (Real.exp (-β * ε k) : ℂ))).trace).re = _
    rw [Matrix.trace, Complex.re_sum]
    simp only [Matrix.diag_apply, Matrix.diagonal_apply_eq, Complex.ofReal_re]
  rw [htr]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Matrix.smul_apply, Matrix.diagonal_apply_eq, Complex.real_smul,
      div_eq_inv_mul, Complex.ofReal_mul, Complex.ofReal_inv]
  · simp [hij]

private theorem isHermitian_beta_smul_diagonal {d : ℕ} (ε : Fin d → ℝ) (β : ℝ) :
    (β • Matrix.diagonal (fun j : Fin d ↦ (ε j : ℂ))).IsHermitian := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Matrix.conjTranspose_apply, Complex.real_smul]
  · have hji : j ≠ i := fun h ↦ hij h.symm
    simp [Matrix.conjTranspose_apply, hij, hji]

theorem posDef_systemGibbs {d : ℕ} [NeZero d] (ε : Fin d → ℝ) (β : ℝ) :
    (systemGibbs ε β).PosDef := by
  rw [systemGibbs_def]
  exact Matrix.IsHermitian.posDef_gibbsDensity (isHermitian_beta_smul_diagonal ε β) 1

theorem isDensityMatrix_systemGibbs {d : ℕ} [NeZero d] (ε : Fin d → ℝ) (β : ℝ) :
    (systemGibbs ε β).IsDensityMatrix := by
  rw [systemGibbs_def]
  exact Matrix.IsHermitian.isDensityMatrix_gibbsDensity (isHermitian_beta_smul_diagonal ε β) 1

@[grind =]
theorem population_systemGibbs {d : ℕ} (ε : Fin d → ℝ) (β : ℝ) (j : Fin d) :
    population (systemGibbs ε β) j =
      Real.exp (-β * ε j) / ∑ k : Fin d, Real.exp (-β * ε k) := by
  rw [population_apply, systemGibbs_apply]
  simp only [↓reduceIte, Complex.ofReal_re]

/-- Pure energy-eigenstate density matrix
`|\psi_{j_0}^{\mathrm{A}}\rangle\langle\psi_{j_0}^{\mathrm{A}}|`. -/
def eigenstateDensity {d : ℕ} (j₀ : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.single j₀ j₀ (1 : ℂ)

theorem eigenstateDensity_def {d : ℕ} (j₀ : Fin d) :
    eigenstateDensity j₀ = Matrix.single j₀ j₀ (1 : ℂ) := by rfl

@[simp, grind =]
theorem eigenstateDensity_apply {d : ℕ} (j₀ i j : Fin d) :
    eigenstateDensity j₀ i j = if i = j₀ ∧ j = j₀ then 1 else 0 := by
  simp [eigenstateDensity_def, Matrix.single_apply, eq_comm]

theorem isDensityMatrix_eigenstateDensity {d : ℕ} (j₀ : Fin d) :
    (eigenstateDensity j₀).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x ↦ ?_⟩
    · ext i j
      by_cases hi : i = j₀ <;> by_cases hj : j = j₀ <;> simp [Matrix.conjTranspose_apply, hi, hj]
    · have hmul : (eigenstateDensity j₀).mulVec x = fun i ↦ if i = j₀ then x j₀ else 0 := by
        ext i
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j₀]
        · by_cases hi : i = j₀ <;> simp [hi]
        · intro k _ hkj
          simp [hkj]
        · intro hj
          exact (hj (Finset.mem_univ j₀)).elim
      rw [hmul]
      simp only [dotProduct, Pi.star_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, RCLike.star_def]
      rw [mul_comm, Complex.mul_conj, Complex.nonneg_iff]
      exact ⟨by simpa using Complex.normSq_nonneg (x j₀), by simp⟩
  · simp [Matrix.trace]

@[grind =]
theorem population_eigenstateDensity {d : ℕ} (j₀ j : Fin d) :
    population (eigenstateDensity j₀) j = if j = j₀ then 1 else 0 := by
  by_cases hj : j = j₀ <;> simp [population_apply, hj]

end SystemA

/-! ### 2. Thermometer Bath B, Commensurate Spectrum, and Bath Gibbs State -/

section BathB

/-- Canonical concrete Hilbert space
`\ell^2(\mathbb{N} \times \mathrm{Fin}\, m_{\mathrm{B}}, \mathbb{C})`
for the thermometer bath `\mathrm{B}`. -/
abbrev ThermometerSpace (m_B : ℕ) : Type :=
  lp (fun _ : ℕ × Fin m_B ↦ ℂ) 2

/-- Canonical Hilbert basis of `ThermometerSpace m_B`. -/
def thermometerBasis (m_B : ℕ) :
    HilbertBasis (ℕ × Fin m_B) ℂ (ThermometerSpace m_B) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (ThermometerSpace m_B))

theorem thermometerBasis_def (m_B : ℕ) :
    thermometerBasis m_B =
      HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (ThermometerSpace m_B)) := by rfl

@[simp, grind =]
theorem thermometerBasis_apply (m_B : ℕ) (p : ℕ × Fin m_B) :
    thermometerBasis m_B p = lp.single (E := fun _ : ℕ × Fin m_B ↦ ℂ) 2 p (1 : ℂ) := by
  rw [← (thermometerBasis m_B).repr_symm_single]
  rfl

/-- Commensurability condition `(S)` between system energies `\varepsilon` and thermometer energies
`\eta_k = k / N` with integer step `N > 0`. -/
def IsCommensurateSpectrum {d : ℕ} [NeZero d] (ε : Fin d → ℝ) (η : ℕ → ℝ) (N : ℕ) : Prop :=
  0 < N ∧ (∀ k : ℕ, η k = (k : ℝ) / N) ∧
    ∃ l : Fin d → ℕ, StrictMono l ∧ l 0 = 0 ∧ ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / N

theorem isCommensurateSpectrum_def {d : ℕ} [NeZero d]
    (ε : Fin d → ℝ) (η : ℕ → ℝ) (N : ℕ) :
    IsCommensurateSpectrum ε η N =
      (0 < N ∧ (∀ k : ℕ, η k = (k : ℝ) / N) ∧
        ∃ l : Fin d → ℕ, StrictMono l ∧ l 0 = 0 ∧ ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / N) := by
  rfl

@[simp, grind =]
theorem isCommensurateSpectrum_iff {d : ℕ} [NeZero d]
    {ε : Fin d → ℝ} {η : ℕ → ℝ} {N : ℕ} :
    IsCommensurateSpectrum ε η N ↔
      0 < N ∧ (∀ k : ℕ, η k = (k : ℝ) / N) ∧
        ∃ l : Fin d → ℕ, StrictMono l ∧ l 0 = 0 ∧ ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / N := by
  rfl

theorem IsCommensurateSpectrum.strictMono {d : ℕ} [NeZero d]
    {ε : Fin d → ℝ} {η : ℕ → ℝ} {N : ℕ} (hS : IsCommensurateSpectrum ε η N) :
    StrictMono ε := by
  obtain ⟨hN, _, l, hl_mono, _, hε⟩ := hS
  intro i j hij
  rw [hε i, hε j]
  gcongr
  exact hl_mono hij

theorem IsCommensurateSpectrum.nonneg_bathEnergies {d : ℕ} [NeZero d]
    {ε : Fin d → ℝ} {η : ℕ → ℝ} {N : ℕ} (hS : IsCommensurateSpectrum ε η N) (k : ℕ) :
    0 ≤ η k := by
  rw [hS.2.1 k]
  positivity

theorem IsCommensurateSpectrum.tendsto_bathEnergies_atTop {d : ℕ} [NeZero d]
    {ε : Fin d → ℝ} {η : ℕ → ℝ} {N : ℕ} (hS : IsCommensurateSpectrum ε η N) :
    Tendsto η atTop atTop := by
  obtain ⟨hN, hη, _⟩ := hS
  have heq : η = fun k : ℕ ↦ (k : ℝ) * (N : ℝ)⁻¹ := funext fun k ↦ by rw [hη k, div_eq_mul_inv]
  rw [heq]
  exact tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)

theorem IsCommensurateSpectrum.summable_boltzmann {d : ℕ} [NeZero d]
    {ε : Fin d → ℝ} {η : ℕ → ℝ} {N : ℕ} (hS : IsCommensurateSpectrum ε η N)
    {β : ℝ} (hβ : 0 < β) :
    Summable (fun k : ℕ ↦ Real.exp (-β * η k)) := by
  obtain ⟨hN, hη, _⟩ := hS
  have heq : (fun k : ℕ ↦ Real.exp (-β * η k)) = fun k : ℕ ↦ (Real.exp (-β / N)) ^ k := by
    ext k
    rw [hη k, ← Real.exp_nat_mul]
    congr 1
    ring
  rw [heq]
  exact summable_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hβ) (Nat.cast_pos.mpr hN)))

theorem IsCommensurateSpectrum.summable_energy_boltzmann {d : ℕ} [NeZero d]
    {ε : Fin d → ℝ} {η : ℕ → ℝ} {N : ℕ} (hS : IsCommensurateSpectrum ε η N)
    {β : ℝ} (hβ : 0 < β) :
    Summable (fun k : ℕ ↦ |η k| * Real.exp (-β * η k)) := by
  obtain ⟨hN, hη, _⟩ := hS
  have hlt : ‖Real.exp (-β / N)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hβ) (Nat.cast_pos.mpr hN))
  have hpow := summable_pow_mul_geometric_of_norm_lt_one 1 hlt
  have heq : (fun k : ℕ ↦ |η k| * Real.exp (-β * η k)) =
      fun k : ℕ ↦ (N : ℝ)⁻¹ * ((k : ℝ) ^ 1 * (Real.exp (-β / N)) ^ k) := by
    ext k
    rw [hη k, abs_of_nonneg (by positivity), ← Real.exp_nat_mul]
    have hexp : -β * ((k : ℝ) / (N : ℝ)) = (k : ℝ) * (-β / (N : ℝ)) := by ring
    rw [hexp]
    ring
  rw [heq]
  exact hpow.mul_left (N : ℝ)⁻¹

theorem IsCommensurateSpectrum.summable_sq_energy_boltzmann {d : ℕ} [NeZero d]
    {ε : Fin d → ℝ} {η : ℕ → ℝ} {N : ℕ} (hS : IsCommensurateSpectrum ε η N)
    {β : ℝ} (hβ : 0 < β) :
    Summable (fun k : ℕ ↦ |η k| ^ 2 * Real.exp (-β * η k)) := by
  obtain ⟨hN, hη, _⟩ := hS
  have hlt : ‖Real.exp (-β / N)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hβ) (Nat.cast_pos.mpr hN))
  have hpow := summable_pow_mul_geometric_of_norm_lt_one 2 hlt
  have heq : (fun k : ℕ ↦ |η k| ^ 2 * Real.exp (-β * η k)) =
      fun k : ℕ ↦ ((N : ℝ)⁻¹ ^ 2) * ((k : ℝ) ^ 2 * (Real.exp (-β / N)) ^ k) := by
    ext k
    rw [hη k, abs_of_nonneg (by positivity), ← Real.exp_nat_mul]
    have hexp : -β * ((k : ℝ) / (N : ℝ)) = (k : ℝ) * (-β / (N : ℝ)) := by ring
    rw [hexp]
    ring
  rw [heq]
  exact hpow.mul_left ((N : ℝ)⁻¹ ^ 2)

/-! #### Bounded Diagonal Operators on Hilbert Spaces -/

section BoundedDiagonal

private lemma memLp_mul_of_norm_le {ι : Type*} (w : ι → ℂ) (C : ℝ) (hw : ∀ i, ‖w i‖ ≤ C)
    (f : lp (fun _ : ι ↦ ℂ) 2) :
    Memℓp (fun i ↦ w i * f i) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  have hf : Summable fun i ↦ C ^ (2 : ℝ) * ‖f i‖ ^ (2 : ℝ) :=
    ((lp.memℓp f).summable (by norm_num)).const_smul (C ^ (2 : ℝ))
  refine hf.of_nonneg_of_le (fun _ ↦ by positivity) fun i ↦ ?_
  rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (norm_nonneg _) (hw i) (by norm_num)) (by positivity)

private def lpDiagCLM {ι : Type*} (w : ι → ℂ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ i, ‖w i‖ ≤ C) :
    lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun i ↦ w i * f i, memLp_mul_of_norm_le w C hw f⟩
      map_add' := fun f g ↦ by
        ext i
        change w i * (f i + g i) = w i * f i + w i * g i
        exact mul_add _ _ _
      map_smul' := fun c f ↦ by
        ext i
        simp only [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        change w i * (c * f i) = c * (w i * f i)
        ring }
    C fun f ↦ by
      change ‖(⟨fun i ↦ w i * f i, memLp_mul_of_norm_le w C hw f⟩ :
        lp (fun _ : ι ↦ ℂ) 2)‖ ≤ C * ‖f‖
      rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal),
        lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
      simp only [ENNReal.toReal_ofNat]
      have hwf : Summable fun i ↦ ‖w i * f i‖ ^ (2 : ℝ) :=
        (memLp_mul_of_norm_le w C hw f).summable (by norm_num)
      have hf : Summable fun i ↦ C ^ (2 : ℝ) * ‖f i‖ ^ (2 : ℝ) :=
        ((lp.memℓp f).summable (by norm_num)).const_smul (C ^ (2 : ℝ))
      have hsum_le : (∑' i, ‖w i * f i‖ ^ (2 : ℝ)) ≤ C ^ (2 : ℝ) * ∑' i, ‖f i‖ ^ (2 : ℝ) := by
        rw [← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun i ↦ ?_) hwf hf
        rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (norm_nonneg _) (hw i) (by norm_num)) (by positivity)
      calc
        (∑' i, ‖w i * f i‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
            ≤ (C ^ (2 : ℝ) * ∑' i, ‖f i‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
              Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity) hsum_le (by norm_num)
        _ = (C ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) * (∑' i, ‖f i‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
              Real.mul_rpow (by positivity) (tsum_nonneg fun _ ↦ by positivity)
        _ = C * (∑' i, ‖f i‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
              rw [← Real.rpow_mul hC]
              norm_num

/-- Bounded diagonal continuous linear operator on a Hilbert space `H` with Hilbert basis `b`
associated to a uniformly bounded eigenvalue family `w : ι → ℂ`. -/
def hilbertBasisDiagCLM {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H)
    (w : ι → ℂ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ i, ‖w i‖ ≤ C) : H →L[ℂ] H :=
  (b.repr.symm.toContinuousLinearEquiv : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] H).comp
    ((lpDiagCLM w C hC hw).comp
      (b.repr.toContinuousLinearEquiv : H →L[ℂ] lp (fun _ : ι ↦ ℂ) 2))

private lemma hilbertBasisDiagCLM_apply_basis {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ι ℂ H)
    (w : ι → ℂ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ i, ‖w i‖ ≤ C) (i : ι) :
    hilbertBasisDiagCLM b w C hC hw (b i) = w i • b i := by
  classical
  rw [hilbertBasisDiagCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change b.repr.symm (lpDiagCLM w C hC hw (b.repr (b i))) = w i • b i
  rw [b.repr_self]
  have hdiag : lpDiagCLM w C hC hw (lp.single 2 i (1 : ℂ)) =
      w i • lp.single (E := fun _ : ι ↦ ℂ) 2 i (1 : ℂ) := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp [lpDiagCLM, lp.single_apply]
    · simp [lpDiagCLM, lp.single_apply, hj]
  rw [hdiag, map_smul, b.repr_symm_single]

private lemma isSelfAdjoint_hilbertBasisDiagCLM {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (b : HilbertBasis ι ℂ H)
    (w : ι → ℝ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ i, ‖(w i : ℂ)‖ ≤ C) :
    IsSelfAdjoint (hilbertBasisDiagCLM b (fun i ↦ (w i : ℂ)) C hC hw) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  refine Eq.symm ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y ↦ ?_)
  let T := hilbertBasisDiagCLM b (fun i ↦ (w i : ℂ)) C hC hw
  have h1 : HasSum (fun i ↦ ⟪x, b i⟫_ℂ * (w i : ℂ) * ⟪b i, y⟫_ℂ) ⟪x, T y⟫_ℂ := by
    have hs := (b.hasSum_repr y).mapL ((innerSL ℂ x).comp T)
    refine hs.congr_fun fun i ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, map_smul, T,
      hilbertBasisDiagCLM_apply_basis, b.repr_apply_apply, smul_eq_mul]
    ring
  have h2 : HasSum (fun i ↦ ⟪x, b i⟫_ℂ * (w i : ℂ) * ⟪b i, y⟫_ℂ) ⟪T x, y⟫_ℂ := by
    have hs := (b.hasSum_repr x).mapL ((innerSL ℂ y).comp T)
    have hs' := hs.mapL (Complex.conjCLE : ℂ →L[ℝ] ℂ)
    have hlim : (Complex.conjCLE : ℂ →L[ℝ] ℂ) (((innerSL ℂ y).comp T) x) = ⟪T x, y⟫_ℂ := by
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, inner_conj_symm]
    rw [hlim] at hs'
    refine hs'.congr_fun fun i ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, map_smul, T,
      hilbertBasisDiagCLM_apply_basis, b.repr_apply_apply, smul_eq_mul,
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_mul,
      inner_conj_symm, Complex.conj_ofReal]
    ring
  exact (h1.unique h2).symm

private lemma isPositive_hilbertBasisDiagCLM {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (b : HilbertBasis ι ℂ H)
    (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ i, ‖(w i : ℂ)‖ ≤ C) :
    (hilbertBasisDiagCLM b (fun i ↦ (w i : ℂ)) C hC hw).IsPositive := by
  refine ⟨(isSelfAdjoint_hilbertBasisDiagCLM b w C hC hw).isSymmetric, fun x ↦ ?_⟩
  let T := hilbertBasisDiagCLM b (fun i ↦ (w i : ℂ)) C hC hw
  have hsum : HasSum (fun i ↦ ((w i * ‖⟪b i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) ⟪x, T x⟫_ℂ := by
    have hs := (b.hasSum_repr x).mapL ((innerSL ℂ x).comp T)
    refine hs.congr_fun fun i ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, map_smul, T,
      hilbertBasisDiagCLM_apply_basis, b.repr_apply_apply, smul_eq_mul]
    rw [← inner_conj_symm x (b i), Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq,
      ← Complex.mul_conj]
    ring
  have hre : RCLike.re ⟪x, T x⟫_ℂ = ∑' i, w i * ‖⟪b i, x⟫_ℂ‖ ^ 2 := by
    have hs_re := hsum.mapL (RCLike.reCLM (K := ℂ))
    have hs_re' : HasSum (fun i ↦ w i * ‖⟪b i, x⟫_ℂ‖ ^ 2) (RCLike.re ⟪x, T x⟫_ℂ) := by
      refine hs_re.congr_fun fun i ↦ ?_
      change RCLike.re ((w i * ‖⟪b i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) = w i * ‖⟪b i, x⟫_ℂ‖ ^ 2
      exact Complex.ofReal_re _
    exact hs_re'.tsum_eq.symm
  rw [ContinuousLinearMap.reApplyInnerSelf_apply]
  change 0 ≤ RCLike.re ⟪T x, x⟫_ℂ
  rw [← inner_conj_symm (T x) x, RCLike.conj_re, hre]
  exact tsum_nonneg fun i ↦ mul_nonneg (hw0 i) (sq_nonneg _)

end BoundedDiagonal

section BathOperators

variable {m_B : ℕ} {H_B : Type*} [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B]

/-- Unbounded bath Hamiltonian
`H_{\mathrm{B}} = \sum_{k=0}^\infty \sum_{m=1}^{m_{\mathrm{B}}} \eta_k`
`|\psi_{k,m}^{\mathrm{B}}\rangle\langle\psi_{k,m}^{\mathrm{B}}|` on `H_B`. -/
def bathHamiltonian (η : ℕ → ℝ) (ψB : HilbertBasis (ℕ × Fin m_B) ℂ H_B) :
    H_B →ₗ.[ℂ] H_B :=
  LinearPMap.unitaryConj ψB.repr.symm
    (MeasureTheory.lpDiagonalOp (fun p : ℕ × Fin m_B ↦ (η p.1 : ℂ)))

theorem bathHamiltonian_def (η : ℕ → ℝ) (ψB : HilbertBasis (ℕ × Fin m_B) ℂ H_B) :
    bathHamiltonian η ψB =
      LinearPMap.unitaryConj ψB.repr.symm
        (MeasureTheory.lpDiagonalOp (fun p : ℕ × Fin m_B ↦ (η p.1 : ℂ))) := by rfl

/-- Domain `\mathrm{dom}(H_{\mathrm{B}})` of the unbounded bath Hamiltonian. -/
def bathDomain (η : ℕ → ℝ) (ψB : HilbertBasis (ℕ × Fin m_B) ℂ H_B) :
    Submodule ℂ H_B :=
  (bathHamiltonian η ψB).domain

theorem bathDomain_def (η : ℕ → ℝ) (ψB : HilbertBasis (ℕ × Fin m_B) ℂ H_B) :
    bathDomain η ψB = (bathHamiltonian η ψB).domain := by rfl

theorem mem_bathDomain_iff_summable (η : ℕ → ℝ) (ψB : HilbertBasis (ℕ × Fin m_B) ℂ H_B)
    (x : H_B) :
    x ∈ bathDomain η ψB ↔
      Summable (fun p : ℕ × Fin m_B ↦ |η p.1| ^ 2 * ‖⟪ψB p, x⟫_ℂ‖ ^ 2) := by
  rw [bathDomain_def, bathHamiltonian_def, LinearPMap.mem_unitaryConj_domain_iff]
  simp only [LinearIsometryEquiv.symm_symm, MeasureTheory.lpDiagonalOp_domain,
    MeasureTheory.mem_lpDiagonalOpDomain_iff_summable, HilbertBasis.repr_apply_apply,
    Complex.norm_real, Real.norm_eq_abs]

theorem dense_bathDomain (η : ℕ → ℝ) (ψB : HilbertBasis (ℕ × Fin m_B) ℂ H_B) :
    Dense (bathDomain η ψB : Set H_B) := by
  rw [bathDomain_def, bathHamiltonian_def, LinearPMap.dense_unitaryConj_domain_iff]
  exact MeasureTheory.lpDiagonalOp_denseDomain _

theorem isSelfAdjoint_bathHamiltonian [CompleteSpace H_B] (η : ℕ → ℝ)
    (ψB : HilbertBasis (ℕ × Fin m_B) ℂ H_B) :
    IsSelfAdjoint (bathHamiltonian η ψB) := by
  rw [bathHamiltonian_def]
  exact MeasureTheory.isSelfAdjoint_hilbertBasis_diagonalOp_iff ψB _ |>.mpr
    fun p ↦ Complex.ofReal_im (η p.1)

theorem isClosed_bathHamiltonian (η : ℕ → ℝ) (ψB : HilbertBasis (ℕ × Fin m_B) ℂ H_B) :
    (bathHamiltonian η ψB).IsClosed := by
  rw [bathHamiltonian_def, LinearPMap.isClosed_unitaryConj_iff]
  exact MeasureTheory.lpDiagonalOp_isClosed _

theorem bathBasis_mem_bathDomain (η : ℕ → ℝ) (ψB : HilbertBasis (ℕ × Fin m_B) ℂ H_B)
    (k : ℕ) (m : Fin m_B) :
    ψB (k, m) ∈ (bathHamiltonian η ψB).domain := by
  classical
  rw [bathHamiltonian_def, LinearPMap.mem_unitaryConj_domain_iff]
  simp only [LinearIsometryEquiv.symm_symm, ψB.repr_self, MeasureTheory.lpDiagonalOp_domain]
  exact MeasureTheory.lpDiagonalOp_single_mem _ (k, m) 1

@[simp]
theorem bathHamiltonian_apply_basis (η : ℕ → ℝ) (ψB : HilbertBasis (ℕ × Fin m_B) ℂ H_B)
    (k : ℕ) (m : Fin m_B) :
    bathHamiltonian η ψB ⟨ψB (k, m), bathBasis_mem_bathDomain η ψB k m⟩ =
      (η k : ℂ) • ψB (k, m) := by
  classical
  have hmem : ψB (k, m) ∈ (LinearPMap.unitaryConj ψB.repr.symm
      (MeasureTheory.lpDiagonalOp (fun p : ℕ × Fin m_B ↦ (η p.1 : ℂ)))).domain := by
    rw [← bathHamiltonian_def]
    exact bathBasis_mem_bathDomain η ψB k m
  have heval : bathHamiltonian η ψB ⟨ψB (k, m), bathBasis_mem_bathDomain η ψB k m⟩ =
      LinearPMap.unitaryConj ψB.repr.symm
        (MeasureTheory.lpDiagonalOp (fun p : ℕ × Fin m_B ↦ (η p.1 : ℂ)))
        ⟨ψB (k, m), hmem⟩ := rfl
  rw [heval, LinearPMap.unitaryConj_apply]
  have hmem' : ψB.repr.symm.symm (ψB (k, m)) ∈
      (MeasureTheory.lpDiagonalOp (fun p : ℕ × Fin m_B ↦ (η p.1 : ℂ))).domain :=
    LinearPMap.mem_unitaryConj_domain_iff.mp hmem
  have hsingle :
      MeasureTheory.lpDiagonalOp (fun p : ℕ × Fin m_B ↦ (η p.1 : ℂ))
          ⟨ψB.repr.symm.symm (ψB (k, m)), hmem'⟩ =
        (η k : ℂ) • lp.single (E := fun _ : ℕ × Fin m_B ↦ ℂ) 2 (k, m) 1 := by
    have h1 := MeasureTheory.lpDiagonalOp_single
      (fun p : ℕ × Fin m_B ↦ (η p.1 : ℂ)) (k, m) 1
    convert h1 using 2
    ext p
    simp [ψB.repr_self]
  rw [hsingle, map_smul, ψB.repr_symm_single]

theorem isNonnegative_bathHamiltonian {η : ℕ → ℝ} (hη : ∀ k, 0 ≤ η k)
    (ψB : HilbertBasis (ℕ × Fin m_B) ℂ H_B) :
    (bathHamiltonian η ψB).IsNonnegative := by
  rw [LinearPMap.isNonnegative_iff]
  intro x
  have hmem : (x : H_B) ∈ (LinearPMap.unitaryConj ψB.repr.symm
      (MeasureTheory.lpDiagonalOp (fun p : ℕ × Fin m_B ↦ (η p.1 : ℂ)))).domain := by
    rw [← bathHamiltonian_def]
    exact x.2
  have heval : bathHamiltonian η ψB x =
      LinearPMap.unitaryConj ψB.repr.symm
        (MeasureTheory.lpDiagonalOp (fun p : ℕ × Fin m_B ↦ (η p.1 : ℂ)))
        ⟨(x : H_B), hmem⟩ := rfl
  have hmem' : ψB.repr.symm.symm (x : H_B) ∈
      (MeasureTheory.lpDiagonalOp (fun p : ℕ × Fin m_B ↦ (η p.1 : ℂ))).domain :=
    LinearPMap.mem_unitaryConj_domain_iff.mp hmem
  rw [heval, LinearPMap.unitaryConj_apply]
  have hinner_eq :
      ⟪(x : H_B), ψB.repr.symm
        (MeasureTheory.lpDiagonalOp (fun p : ℕ × Fin m_B ↦ (η p.1 : ℂ))
          ⟨ψB.repr.symm.symm (x : H_B), hmem'⟩)⟫_ℂ =
      ⟪ψB.repr.symm.symm (x : H_B),
        MeasureTheory.lpDiagonalOp (fun p : ℕ × Fin m_B ↦ (η p.1 : ℂ))
          ⟨ψB.repr.symm.symm (x : H_B), hmem'⟩⟫_ℂ := by
    rw [← ψB.repr.symm.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
  rw [hinner_eq, lp.inner_eq_tsum]
  have hre : RCLike.re (∑' p : ℕ × Fin m_B,
      ⟪(ψB.repr.symm.symm (x : H_B)) p,
        (MeasureTheory.lpDiagonalOp (fun q : ℕ × Fin m_B ↦ (η q.1 : ℂ))
          ⟨ψB.repr.symm.symm (x : H_B), hmem'⟩) p⟫_ℂ) =
      ∑' p : ℕ × Fin m_B, η p.1 * ‖⟪ψB p, (x : H_B)⟫_ℂ‖ ^ 2 := by
    have hsum := lp.summable_inner (𝕜 := ℂ) (ψB.repr.symm.symm (x : H_B))
      (MeasureTheory.lpDiagonalOp (fun q : ℕ × Fin m_B ↦ (η q.1 : ℂ))
        ⟨ψB.repr.symm.symm (x : H_B), hmem'⟩)
    change (RCLike.reCLM (K := ℂ)) (∑' p : ℕ × Fin m_B, _) = _
    rw [(RCLike.reCLM (K := ℂ)).map_tsum hsum]
    refine tsum_congr fun p ↦ ?_
    simp only [RCLike.reCLM_apply, MeasureTheory.lpDiagonalOp_apply,
      LinearIsometryEquiv.symm_symm, ψB.repr_apply_apply, RCLike.inner_apply,
      starRingEnd_apply]
    have hprod : (η p.1 : ℂ) * ⟪ψB p, (x : H_B)⟫_ℂ * star ⟪ψB p, (x : H_B)⟫_ℂ =
        ((η p.1 * ‖⟪ψB p, (x : H_B)⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, starRingEnd_apply]
      ring
    rw [hprod]
    exact Complex.ofReal_re _
  rw [hre]
  exact tsum_nonneg fun p ↦ mul_nonneg (hη p.1) (sq_nonneg _)

/-- Bath partition function
`Z_{\mathrm{B}}(\beta) = \mathrm{Tr}(e^{-\beta H_{\mathrm{B}}}) =`
`m_{\mathrm{B}} \sum_{k=0}^\infty e^{-\beta \eta_k}`. -/
def bathPartition (m_B : ℕ) (η : ℕ → ℝ) (β : ℝ) : ℝ :=
  (m_B : ℝ) * ∑' k : ℕ, Real.exp (-β * η k)

theorem bathPartition_def (m_B : ℕ) (η : ℕ → ℝ) (β : ℝ) :
    bathPartition m_B η β = (m_B : ℝ) * ∑' k : ℕ, Real.exp (-β * η k) := by rfl

theorem bathPartition_eq_of_commensurate {d : ℕ} [NeZero d] (m_B : ℕ)
    {ε : Fin d → ℝ} {η : ℕ → ℝ} {N : ℕ} (hS : IsCommensurateSpectrum ε η N)
    {β : ℝ} (hβ : 0 < β) :
    bathPartition m_B η β = (m_B : ℝ) / (1 - Real.exp (-β / N)) := by
  obtain ⟨hN, hη, _⟩ := hS
  rw [bathPartition_def]
  have heq : (fun k : ℕ ↦ Real.exp (-β * η k)) = fun k : ℕ ↦ (Real.exp (-β / N)) ^ k := by
    ext k
    rw [hη k, ← Real.exp_nat_mul]
    congr 1
    ring
  rw [heq, tsum_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hβ) (Nat.cast_pos.mpr hN))),
    div_eq_mul_inv (m_B : ℝ)]

theorem bathPartition_pos {d : ℕ} [NeZero d] (m_B : ℕ) [NeZero m_B]
    {ε : Fin d → ℝ} {η : ℕ → ℝ} {N : ℕ} (hS : IsCommensurateSpectrum ε η N)
    {β : ℝ} (hβ : 0 < β) :
    0 < bathPartition m_B η β := by
  rw [bathPartition_eq_of_commensurate m_B hS hβ]
  have hm : (0 : ℝ) < m_B := Nat.cast_pos.mpr (NeZero.pos m_B)
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr hS.1
  have hexp : Real.exp (-β / N) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hβ) hN)
  exact div_pos hm (sub_pos.mpr hexp)

/-- Bath Gibbs occupation probability `e^{-\beta \eta_k} / Z_{\mathrm{B}}(\beta)` of level `k`. -/
def bathGibbsWeight (m_B : ℕ) (η : ℕ → ℝ) (β : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-β * η k) / bathPartition m_B η β

theorem bathGibbsWeight_def (m_B : ℕ) (η : ℕ → ℝ) (β : ℝ) (k : ℕ) :
    bathGibbsWeight m_B η β k = Real.exp (-β * η k) / bathPartition m_B η β := by rfl

theorem bathGibbsWeight_nonneg (m_B : ℕ) (η : ℕ → ℝ) (β : ℝ) (k : ℕ) :
    0 ≤ bathGibbsWeight m_B η β k := by
  rw [bathGibbsWeight_def, bathPartition_def]
  exact div_nonneg (Real.exp_pos _).le
    (mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg fun _ ↦ (Real.exp_pos _).le))

theorem bathGibbsWeight_le_one (m_B : ℕ) (η : ℕ → ℝ) (β : ℝ) (k : ℕ) :
    bathGibbsWeight m_B η β k ≤ 1 := by
  rw [bathGibbsWeight_def, bathPartition_def]
  rcases Nat.eq_zero_or_pos m_B with rfl | hm
  · simp
  · by_cases hs : Summable fun j : ℕ ↦ Real.exp (-β * η j)
    · have hle : Real.exp (-β * η k) ≤ ∑' j : ℕ, Real.exp (-β * η j) :=
        hs.le_tsum k fun j _ ↦ (Real.exp_pos _).le
      have hm1 : (1 : ℝ) ≤ m_B := by exact_mod_cast hm
      have hpart : Real.exp (-β * η k) ≤ (m_B : ℝ) * ∑' j : ℕ, Real.exp (-β * η j) :=
        hle.trans (le_mul_of_one_le_left (tsum_nonneg fun _ ↦ (Real.exp_pos _).le) hm1)
      exact div_le_one_of_le₀ hpart (mul_nonneg (Nat.cast_nonneg _)
        (tsum_nonneg fun _ ↦ (Real.exp_pos _).le))
    · rw [tsum_eq_zero_of_not_summable hs, mul_zero, div_zero]
      norm_num

theorem bathGibbsWeight_eq_of_commensurate {d : ℕ} [NeZero d] (m_B : ℕ)
    {ε : Fin d → ℝ} {η : ℕ → ℝ} {N : ℕ} (hS : IsCommensurateSpectrum ε η N)
    {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    bathGibbsWeight m_B η β k =
      (1 - Real.exp (-β / N)) * Real.exp (-β * (k : ℝ) / N) / m_B := by
  rw [bathGibbsWeight_def, bathPartition_eq_of_commensurate m_B hS hβ, hS.2.1 k]
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr hS.1
  have hne : 1 - Real.exp (-β / N) ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (Real.exp_lt_one_iff.mpr
      (div_neg_of_neg_of_pos (neg_neg_of_pos hβ) hN)))
  have hmul : -β * ((k : ℝ) / (N : ℝ)) = -β * (k : ℝ) / (N : ℝ) := by ring
  rw [hmul]
  field_simp [hne]

/-- Bath Gibbs density operator
`\tau_\beta = e^{-\beta H_{\mathrm{B}}} / Z_{\mathrm{B}}` on `H_B`. -/
def bathGibbsOp (η : ℕ → ℝ) (ψB : HilbertBasis (ℕ × Fin m_B) ℂ H_B) (β : ℝ) :
    H_B →L[ℂ] H_B :=
  hilbertBasisDiagCLM ψB (fun p ↦ (bathGibbsWeight m_B η β p.1 : ℂ)) 1 zero_le_one
    fun p ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (bathGibbsWeight_nonneg m_B η β p.1)]
      exact bathGibbsWeight_le_one m_B η β p.1

theorem bathGibbsOp_def (η : ℕ → ℝ) (ψB : HilbertBasis (ℕ × Fin m_B) ℂ H_B) (β : ℝ) :
    bathGibbsOp η ψB β =
      hilbertBasisDiagCLM ψB (fun p ↦ (bathGibbsWeight m_B η β p.1 : ℂ)) 1 zero_le_one
        fun p ↦ by
          rw [Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (bathGibbsWeight_nonneg m_B η β p.1)]
          exact bathGibbsWeight_le_one m_B η β p.1 := by rfl

@[simp, grind =]
theorem bathGibbsOp_apply_basis (η : ℕ → ℝ) (ψB : HilbertBasis (ℕ × Fin m_B) ℂ H_B)
    (β : ℝ) (k : ℕ) (m : Fin m_B) :
    bathGibbsOp η ψB β (ψB (k, m)) = (bathGibbsWeight m_B η β k : ℂ) • ψB (k, m) :=
  hilbertBasisDiagCLM_apply_basis ψB _ 1 zero_le_one _ (k, m)

section CompleteBath

variable [CompleteSpace H_B]

theorem isSelfAdjoint_bathGibbsOp (η : ℕ → ℝ) (ψB : HilbertBasis (ℕ × Fin m_B) ℂ H_B)
    (β : ℝ) : IsSelfAdjoint (bathGibbsOp η ψB β) :=
  isSelfAdjoint_hilbertBasisDiagCLM ψB (fun p ↦ bathGibbsWeight m_B η β p.1) 1 zero_le_one _

theorem isPositive_bathGibbsOp (η : ℕ → ℝ) (ψB : HilbertBasis (ℕ × Fin m_B) ℂ H_B)
    (β : ℝ) : (bathGibbsOp η ψB β).IsPositive :=
  isPositive_hilbertBasisDiagCLM ψB (fun p ↦ bathGibbsWeight m_B η β p.1)
    (fun p ↦ bathGibbsWeight_nonneg m_B η β p.1) 1 zero_le_one _

theorem bathGibbsOp_mem_traceClass {η : ℕ → ℝ} (ψB : HilbertBasis (ℕ × Fin m_B) ℂ H_B)
    {β : ℝ} (hsum : Summable fun k : ℕ ↦ Real.exp (-β * η k)) :
    bathGibbsOp η ψB β ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H_B H_B).finiteSubmodule := by
  rw [← (isPositive_bathGibbsOp η ψB β).summable_re_inner_iff_mem_traceClass ψB]
  have hdiag : (fun p : ℕ × Fin m_B ↦ RCLike.re ⟪ψB p, bathGibbsOp η ψB β (ψB p)⟫_ℂ) =
      fun p : ℕ × Fin m_B ↦ bathGibbsWeight m_B η β p.1 := by
    ext ⟨k, m⟩
    rw [bathGibbsOp_apply_basis, inner_smul_right, inner_self_eq_norm_sq_to_K,
      ψB.orthonormal.1 (k, m)]
    simp
  rw [hdiag, summable_prod_of_nonneg fun p ↦ bathGibbsWeight_nonneg m_B η β p.1]
  refine ⟨fun k ↦ (hasSum_fintype _).summable, ?_⟩
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    bathGibbsWeight_def, div_eq_mul_inv]
  exact (hsum.mul_right _).mul_left _

theorem operatorTrace_bathGibbsOp [NeZero m_B] {η : ℕ → ℝ}
    (ψB : HilbertBasis (ℕ × Fin m_B) ℂ H_B) {β : ℝ}
    (hsum : Summable fun k : ℕ ↦ Real.exp (-β * η k)) :
    (bathGibbsOp η ψB β).operatorTrace = 1 := by
  rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
    (bathGibbsOp_mem_traceClass ψB hsum) ψB]
  have hdiag : (fun p : ℕ × Fin m_B ↦ ⟪ψB p, bathGibbsOp η ψB β (ψB p)⟫_ℂ) =
      fun p : ℕ × Fin m_B ↦ (bathGibbsWeight m_B η β p.1 : ℂ) := by
    ext ⟨k, m⟩
    rw [bathGibbsOp_apply_basis, inner_smul_right, inner_self_eq_norm_sq_to_K,
      ψB.orthonormal.1 (k, m)]
    simp
  rw [hdiag]
  have hsumm_real : Summable fun p : ℕ × Fin m_B ↦ bathGibbsWeight m_B η β p.1 := by
    rw [summable_prod_of_nonneg fun p ↦ bathGibbsWeight_nonneg m_B η β p.1]
    refine ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
    simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      bathGibbsWeight_def, div_eq_mul_inv]
    exact (hsum.mul_right _).mul_left _
  have hsumm : Summable fun p : ℕ × Fin m_B ↦ (bathGibbsWeight m_B η β p.1 : ℂ) :=
    Complex.ofRealCLM.summable hsumm_real
  rw [hsumm.tsum_prod]
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    bathGibbsWeight_def]
  have hpart_pos : 0 < bathPartition m_B η β :=
    mul_pos (Nat.cast_pos.mpr (NeZero.pos m_B))
      (hsum.tsum_pos (fun k ↦ (Real.exp_pos _).le) 0 (Real.exp_pos _))
  have heq : (fun k : ℕ ↦ (m_B : ℂ) * ((Real.exp (-β * η k) / bathPartition m_B η β : ℝ) : ℂ)) =
      fun k : ℕ ↦ Complex.ofRealCLM (Real.exp (-β * η k) * (m_B / bathPartition m_B η β)) := by
    ext k
    simp only [Complex.ofRealCLM_apply]
    push_cast
    ring
  rw [heq, ← Complex.ofRealCLM.map_tsum (hsum.mul_right _), tsum_mul_right, bathPartition_def]
  have hne : (m_B : ℝ) * ∑' k : ℕ, Real.exp (-β * η k) ≠ 0 := by
    rw [← bathPartition_def]
    exact hpart_pos.ne'
  have hcalc : (∑' k : ℕ, Real.exp (-β * η k)) *
      ((m_B : ℝ) / ((m_B : ℝ) * ∑' k : ℕ, Real.exp (-β * η k))) = 1 := by
    rw [mul_div_assoc', mul_comm (∑' k : ℕ, Real.exp (-β * η k)), div_self hne]
  rw [hcalc, Complex.ofRealCLM_apply, Complex.ofReal_one]

theorem bathGibbsOp_apply_mem_bathDomain {η : ℕ → ℝ} (ψB : HilbertBasis (ℕ × Fin m_B) ℂ H_B)
    {β : ℝ} (hsum : Summable fun k : ℕ ↦ |η k| ^ 2 * Real.exp (-β * η k)) (x : H_B) :
    bathGibbsOp η ψB β x ∈ bathDomain η ψB := by
  rw [mem_bathDomain_iff_summable]
  have hinner : ∀ p : ℕ × Fin m_B,
      ⟪ψB p, bathGibbsOp η ψB β x⟫_ℂ = (bathGibbsWeight m_B η β p.1 : ℂ) * ⟪ψB p, x⟫_ℂ := by
    intro ⟨k, m⟩
    rw [← (isSelfAdjoint_bathGibbsOp η ψB β).adjoint_eq, ContinuousLinearMap.adjoint_inner_right,
      bathGibbsOp_apply_basis, inner_smul_left, Complex.conj_ofReal]
  simp_rw [hinner, norm_mul, mul_pow]
  by_cases hpart : 0 < bathPartition m_B η β
  · have h1 : Summable fun p : ℕ × Fin m_B ↦
        |η p.1| ^ 2 * ‖(bathGibbsWeight m_B η β p.1 : ℂ)‖ ^ 2 := by
      rw [summable_prod_of_nonneg fun _ ↦ by positivity]
      refine ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
      simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
      refine (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
        (hsum.mul_right (bathPartition m_B η β)⁻¹)).mul_left _
      have hw1 : bathGibbsWeight m_B η β k ≤ 1 := bathGibbsWeight_le_one m_B η β k
      have hw0 : 0 ≤ bathGibbsWeight m_B η β k := bathGibbsWeight_nonneg m_B η β k
      have hsq_le : (bathGibbsWeight m_B η β k) ^ 2 ≤
          Real.exp (-β * η k) * (bathPartition m_B η β)⁻¹ := by
        calc
          (bathGibbsWeight m_B η β k) ^ 2
              = bathGibbsWeight m_B η β k * bathGibbsWeight m_B η β k := sq _
          _ ≤ bathGibbsWeight m_B η β k * 1 := mul_le_mul_of_nonneg_left hw1 hw0
          _ = Real.exp (-β * η k) * (bathPartition m_B η β)⁻¹ := by
                rw [mul_one, bathGibbsWeight_def, div_eq_mul_inv]
      rw [mul_assoc, ← sq_abs (η k)]
      exact mul_le_mul_of_nonneg_left hsq_le (sq_nonneg _)
    have hbound : Summable fun p : ℕ × Fin m_B ↦
        |η p.1| ^ 2 * ‖(bathGibbsWeight m_B η β p.1 : ℂ)‖ ^ 2 * ‖x‖ ^ 2 :=
      h1.mul_right _
    refine hbound.of_nonneg_of_le (fun _ ↦ by positivity) fun p ↦ ?_
    have hpx : ‖⟪ψB p, x⟫_ℂ‖ ≤ ‖x‖ := by
      simpa [ψB.orthonormal.norm_eq_one p] using norm_inner_le_norm (ψB p) x
    have hsq : ‖⟪ψB p, x⟫_ℂ‖ ^ 2 ≤ ‖x‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hpx 2
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (sq_nonneg _)) (sq_nonneg _)
  · have hp0 : bathPartition m_B η β = 0 :=
      le_antisymm (not_lt.mp hpart) (mul_nonneg (Nat.cast_nonneg _)
        (tsum_nonneg fun _ ↦ (Real.exp_pos _).le))
    have hzero : (fun p : ℕ × Fin m_B ↦
        |η p.1| ^ 2 * (‖(bathGibbsWeight m_B η β p.1 : ℂ)‖ ^ 2 * ‖⟪ψB p, x⟫_ℂ‖ ^ 2)) = 0 := by
      ext p
      simp [bathGibbsWeight_def, hp0]
    rw [hzero]
    exact summable_zero

end CompleteBath

end BathOperators

end BathB

/-! ### 3. Concrete Non-Degenerate Commensurate Spectrum Witnesses -/

section CommensurateWitness

/-- Constructive producer for `IsCommensurateSpectrum` from any strictly increasing integer level
map `l : Fin d → ℕ` with `l 0 = 0`, inverse bath spacing `0 < N`, and ground energy `ε₀`. -/
theorem isCommensurateSpectrum_of_natLevels {d : ℕ} [NeZero d] {l : Fin d → ℕ}
    (hl : StrictMono l) (hl0 : l 0 = 0) {N : ℕ} (hN : 0 < N) (ε₀ : ℝ) :
    IsCommensurateSpectrum (fun s ↦ ε₀ + (l s : ℝ) / N) (fun k : ℕ ↦ (k : ℝ) / N) N :=
  ⟨hN, fun _ ↦ rfl, l, hl, hl0,
    fun s ↦ by dsimp only; rw [hl0, Nat.cast_zero, zero_div, add_zero]⟩

/-- Concrete non-degenerate two-level commensurate spectrum `(0, 1)` with bath spacing `N = 1`
satisfying `(S)`. -/
theorem isCommensurateSpectrum_finTwo :
    IsCommensurateSpectrum ![(0 : ℝ), 1] (fun k : ℕ ↦ (k : ℝ)) 1 := by
  refine ⟨Nat.one_pos, fun k ↦ by simp, ![0, 1], ?_, rfl, fun s ↦ ?_⟩
  · exact Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; simp
  · fin_cases s <;> simp

/-- Non-degenerate two-level commensurate spectrum witness on `Fin 2` (`ε = ![0, 1]`, `N = 1`,
`l = ![0, 1]`), exhibiting `(S)`, `(ND)`, `0 < N`, and the explicit level relation. -/
theorem finTwo_commensurate_spec :
    IsCommensurateSpectrum ![(0 : ℝ), 1] (fun k : ℕ ↦ (k : ℝ)) 1 ∧
      StrictMono (![(0 : ℝ), 1] : Fin 2 → ℝ) ∧
      (0 : ℕ) < 1 ∧
      StrictMono (![0, 1] : Fin 2 → ℕ) ∧
      (![0, 1] : Fin 2 → ℕ) 0 = 0 ∧
      ∀ s : Fin 2, ![(0 : ℝ), 1] s = ![(0 : ℝ), 1] 0 + ((![0, 1] s : ℕ) : ℝ) / (1 : ℕ) := by
  refine ⟨isCommensurateSpectrum_finTwo, isCommensurateSpectrum_finTwo.strictMono, Nat.one_pos,
    Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; simp, rfl, fun s ↦ ?_⟩
  fin_cases s <;> simp

/-- Concrete non-degenerate three-level commensurate spectrum `(0, 1/2, 2)` with bath spacing
`N = 2` satisfying `(S)`. -/
theorem isCommensurateSpectrum_finThree :
    IsCommensurateSpectrum ![(0 : ℝ), 1 / 2, 2] (fun k : ℕ ↦ (k : ℝ) / 2) 2 := by
  refine ⟨by decide, fun k ↦ by simp, ![0, 1, 4], ?_, rfl, fun s ↦ ?_⟩
  · exact Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> simp
  · fin_cases s <;> simp; norm_num

/-- Non-degenerate three-level commensurate spectrum witness on `Fin 3` (`ε = ![0, 1/2, 2]`,
`N = 2`, `l = ![0, 1, 4]`), exhibiting `(S)`, `(ND)`, `0 < N`, and the explicit level relation. -/
theorem finThree_commensurate_spec :
    IsCommensurateSpectrum ![(0 : ℝ), 1 / 2, 2] (fun k : ℕ ↦ (k : ℝ) / 2) 2 ∧
      StrictMono (![(0 : ℝ), 1 / 2, 2] : Fin 3 → ℝ) ∧
      (0 : ℕ) < 2 ∧
      StrictMono (![0, 1, 4] : Fin 3 → ℕ) ∧
      (![0, 1, 4] : Fin 3 → ℕ) 0 = 0 ∧
      ∀ s : Fin 3, ![(0 : ℝ), 1 / 2, 2] s =
        ![(0 : ℝ), 1 / 2, 2] 0 + ((![0, 1, 4] s : ℕ) : ℝ) / (2 : ℕ) := by
  refine ⟨isCommensurateSpectrum_finThree, isCommensurateSpectrum_finThree.strictMono, by decide,
    Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> simp, rfl, fun s ↦ ?_⟩
  fin_cases s <;> simp; norm_num

end CommensurateWitness

end Papers.arxiv_2606_31969

end
