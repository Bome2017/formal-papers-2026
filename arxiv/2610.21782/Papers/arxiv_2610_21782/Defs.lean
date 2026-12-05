module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andres Arcia-Lopez, Marek Gluza, Yudai
   Suzuki, Cyrus Mostajeran, "Quantum-compatible Riemannian conjugate gradient for ground-state
   preparation", arXiv:2610.21782 (v1), https://arxiv.org/abs/2610.21782. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lie.MatrixLieGroup.Basic
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.UnitaryGroup

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Core Definitions for Quantum Conjugate Gradient Descent (`arXiv:2610.21782v1`)

Defines the geometric formulation of ground-state preparation on the unitary group
$\mathcal{U}(N)$, the Hilbert--Schmidt inner product and Riemannian energy gradient,
group-commutator and golden-ratio product approximations, the DB-QITE and QCGD unitary updates,
the 1D antiferromagnetic Heisenberg chain with singlet and HVA initializations, and the
excess-energy and ground-state fidelity metrics.

## Main declarations

* `pureDensity`, `preparedState`, `preparedDensity`, `energyCost`, `groundStateEnergy`,
  `firstExcitedEnergy`, `normExcessEnergy`, `excessEnergyRemovedPct`,
  `excessEnergyAdvantagePct`, `stateFidelity`.
* `IsSkewHermitian`, `IsTangentAt`, `hilbertSchmidtInner`, `hilbertSchmidtNormSq`,
  `commutator`, `energyGradient`, `expUnitary`, `expHermitian`.
* `groupCommutator`, `groupCommutatorUnitary`, `goldenRatio`, `higherOrderCommutator`,
  `higherOrderCommutatorUnitary`.
* `dbqiteStep`, `dbqiteStepUnitary`, `dbqiteIter`, `higherOrderDbqiteStepUnitary`,
  `higherOrderDbqiteIter`.
* `cgdDir`, `qcgdCoeff`, `qcgdPhi`, `qcgdTheta`, `qcgdThetaRaw`, `reflectionProdDesc`,
  `reflectionProdAsc`, `qcgdStepUnitary`, `qcgdStepWithParams`, `qcgdIter`,
  `higherOrderQcgdStepUnitary`, `higherOrderQcgdFullStep`, `higherOrderQcgdStepWithParams`,
  `higherOrderQcgdIter`, `strangReflectionProd`, `strangHigherOrderQcgdStepUnitary`,
  `thirdOrderReflectionProd`, `thirdOrderQcgdStepUnitary`.
* `qubitOpMatrix`, `pauliXMatrix`, `pauliYMatrix`, `pauliZMatrix`, `heisenbergBond`,
  `heisenbergHamiltonian`, `heisenbergOddHamiltonian`, `heisenbergEvenHamiltonian`,
  `ketZero`, `singletPair`, `singletState`, `hvaLayer`.

## Source correspondence

`main.tex` (`arXiv:2610.21782v1`):
* Section 2.1: energy cost,
  Lie algebra $\mathfrak{u}(N)$, tangent space $T_U\mathcal{U}(N)$, group commutator.
* Section 2.2: DB-QITE update rule and Algorithm 1.
* Section 2.3 & Section 3.1: CGD direction recursion and
  QCGD update rule (Algorithm 2).
* Section 3.2--3.3: Heisenberg Hamiltonian,
  singlet and HVA initializations, normalized excess energy, and fidelity.
* Appendix B: higher-order commutator updates.

## Formalization Notes

See `README.md#formalization-notes` for Eq. (290)'s $j=k$ branch (`\sqrt{\mu_k}` vs `1`)
and Appendix B.2 Eq. (562)/(602--608)'s $O(\mu^2)$ vs $O(\mu)$ approximation order.
-/

public section

namespace Papers.arxiv_2610_21782

open Matrix Complex

section StatesAndEnergy

section PureState
variable {ι : Type*}

/-- Rank-one projector $|\psi\rangle\langle\psi|$ for a vector $\psi : \iota \to \mathbb{C}$.
-/
def pureDensity (ψ : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.vecMulVec ψ (star ψ)

/-- Unfolding definition of `pureDensity`. -/
theorem pureDensity_def (ψ : ι → ℂ) :
    pureDensity ψ = Matrix.vecMulVec ψ (star ψ) := by rfl

/-- Entrywise evaluation of `pureDensity`. -/
@[simp, grind =]
theorem pureDensity_apply (ψ : ι → ℂ) (i j : ι) :
    pureDensity ψ i j = ψ i * star (ψ j) := by rfl

/-- Any rank-one outer product `pureDensity ψ` is Hermitian. -/
theorem pureDensity_isHermitian (ψ : ι → ℂ) :
    (pureDensity ψ).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, mul_comm]

end PureState

section FintypeState
variable {ι : Type*} [Fintype ι]

/-- For a unit-norm state `star ψ ⬝ᵥ ψ = 1`, `pureDensity ψ` is idempotent. -/
theorem pureDensity_mul_pureDensity {ψ : ι → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    pureDensity ψ * pureDensity ψ = pureDensity ψ := by
  ext i j
  simp only [Matrix.mul_apply, pureDensity_apply]
  calc
    ∑ k, ψ i * star (ψ k) * (ψ k * star (ψ j))
      = ψ i * (∑ k, star (ψ k) * ψ k) * star (ψ j) := by
        simp [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = ψ i * (star ψ ⬝ᵥ ψ) * star (ψ j) := by rfl
    _ = ψ i * star (ψ j) := by rw [hψ, mul_one]

/-- Acting with `pureDensity ψ` on a unit vector `ψ` leaves `ψ` unchanged. -/
theorem pureDensity_mulVec_self {ψ : ι → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    pureDensity ψ *ᵥ ψ = ψ := by
  ext i
  simp only [Matrix.mulVec, dotProduct, pureDensity_apply]
  calc
    ∑ j, ψ i * star (ψ j) * ψ j
      = ψ i * (star ψ ⬝ᵥ ψ) := by simp [dotProduct, Finset.mul_sum, mul_assoc]
    _ = ψ i := by rw [hψ, mul_one]

/-- Ground-state fidelity $|\langle \phi | \psi \rangle|^2$ between state vectors (Eq. (420)).
-/
noncomputable def stateFidelity (φ ψ : ι → ℂ) : ℝ :=
  ‖star φ ⬝ᵥ ψ‖ ^ 2

/-- Unfolding definition of `stateFidelity`. -/
theorem stateFidelity_def (φ ψ : ι → ℂ) :
    stateFidelity φ ψ = ‖star φ ⬝ᵥ ψ‖ ^ 2 := by rfl

end FintypeState

section UnitaryEnergy
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- State vector $|\psi\rangle = U|\psi_0\rangle$ prepared by a unitary `U`. -/
def preparedState (U : Matrix.unitaryGroup ι ℂ) (ψ₀ : ι → ℂ) : ι → ℂ :=
  (U : Matrix ι ι ℂ) *ᵥ ψ₀

/-- Unfolding definition of `preparedState`. -/
theorem preparedState_def (U : Matrix.unitaryGroup ι ℂ) (ψ₀ : ι → ℂ) :
    preparedState U ψ₀ = (U : Matrix ι ι ℂ) *ᵥ ψ₀ := by rfl

/-- Applying `1` leaves `ψ₀` unchanged. -/
@[simp]
theorem preparedState_one (ψ₀ : ι → ℂ) :
    preparedState (1 : Matrix.unitaryGroup ι ℂ) ψ₀ = ψ₀ := by
  simp [preparedState_def]

/-- Composition rule for `preparedState`. -/
@[simp]
theorem preparedState_mul (U V : Matrix.unitaryGroup ι ℂ) (ψ₀ : ι → ℂ) :
    preparedState (U * V) ψ₀ = preparedState U (preparedState V ψ₀) := by
  simp [preparedState_def, Matrix.mulVec_mulVec]

/-- Density matrix $\psi = U \rho_0 U^\dagger$ prepared by a unitary `U`. -/
def preparedDensity (U : Matrix.unitaryGroup ι ℂ) (ρ₀ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (U : Matrix ι ι ℂ) * ρ₀ * star (U : Matrix ι ι ℂ)

/-- Unfolding definition of `preparedDensity`. -/
theorem preparedDensity_def (U : Matrix.unitaryGroup ι ℂ) (ρ₀ : Matrix ι ι ℂ) :
    preparedDensity U ρ₀ = (U : Matrix ι ι ℂ) * ρ₀ * star (U : Matrix ι ι ℂ) := by rfl

/-- `preparedDensity` at `1` is the identity. -/
@[simp]
theorem preparedDensity_one (ρ₀ : Matrix ι ι ℂ) :
    preparedDensity (1 : Matrix.unitaryGroup ι ℂ) ρ₀ = ρ₀ := by
  simp [preparedDensity_def]

/-- Composition rule for `preparedDensity`. -/
@[simp]
theorem preparedDensity_mul (U V : Matrix.unitaryGroup ι ℂ) (ρ₀ : Matrix ι ι ℂ) :
    preparedDensity (U * V) ρ₀ = preparedDensity U (preparedDensity V ρ₀) := by
  simp [preparedDensity_def, Matrix.mul_assoc]

/-- `preparedDensity` of a pure density matrix equals `pureDensity (preparedState U ψ₀)`. -/
theorem preparedDensity_pureDensity (U : Matrix.unitaryGroup ι ℂ) (ψ₀ : ι → ℂ) :
    preparedDensity U (pureDensity ψ₀) = pureDensity (preparedState U ψ₀) := by
  ext i j
  simp only [preparedDensity_def, preparedState_def, Matrix.mul_apply, Matrix.mulVec,
    dotProduct, pureDensity_apply, Matrix.star_apply]
  calc
    ∑ x, (∑ y, (U : Matrix ι ι ℂ) i y * (ψ₀ y * star (ψ₀ x))) * star ((U : Matrix ι ι ℂ) j x)
      = ∑ y, (U : Matrix ι ι ℂ) i y * ψ₀ y *
          (∑ x, star (ψ₀ x) * star ((U : Matrix ι ι ℂ) j x)) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
        rw [Finset.sum_comm]
    _ = (∑ y, (U : Matrix ι ι ℂ) i y * ψ₀ y) *
          star (∑ x, (U : Matrix ι ι ℂ) j x * ψ₀ x) := by
        rw [← Finset.sum_mul]
        congr 1
        simp [star_sum, star_mul]

/-- `preparedDensity U ρ₀` is Hermitian whenever `ρ₀` is Hermitian. -/
theorem preparedDensity_isHermitian {ρ₀ : Matrix ι ι ℂ} (hρ : ρ₀.IsHermitian)
    (U : Matrix.unitaryGroup ι ℂ) :
    (preparedDensity U ρ₀).IsHermitian := by
  rw [preparedDensity_def, Matrix.star_eq_conjTranspose]
  exact Matrix.isHermitian_mul_mul_conjTranspose (U : Matrix ι ι ℂ) hρ

/-- `preparedDensity U (pureDensity ψ₀)` is idempotent when `star ψ₀ ⬝ᵥ ψ₀ = 1`. -/
theorem preparedDensity_mul_self_of_pure {ψ₀ : ι → ℂ} (hψ : star ψ₀ ⬝ᵥ ψ₀ = 1)
    (U : Matrix.unitaryGroup ι ℂ) :
    preparedDensity U (pureDensity ψ₀) * preparedDensity U (pureDensity ψ₀) =
      preparedDensity U (pureDensity ψ₀) := by
  rw [preparedDensity_def]
  calc
    (U : Matrix ι ι ℂ) * pureDensity ψ₀ * star (U : Matrix ι ι ℂ) *
        ((U : Matrix ι ι ℂ) * pureDensity ψ₀ * star (U : Matrix ι ι ℂ))
      = (U : Matrix ι ι ℂ) * pureDensity ψ₀ * (star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)) *
          pureDensity ψ₀ * star (U : Matrix ι ι ℂ) := by
        simp only [Matrix.mul_assoc]
    _ = (U : Matrix ι ι ℂ) * (pureDensity ψ₀ * pureDensity ψ₀) * star (U : Matrix ι ι ℂ) := by
        rw [Matrix.UnitaryGroup.star_mul_self, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = (U : Matrix ι ι ℂ) * pureDensity ψ₀ * star (U : Matrix ι ι ℂ) := by
        rw [pureDensity_mul_pureDensity hψ]

/-- Energy expectation cost function $E(U) = \mathrm{Re}\,\mathrm{Tr}(H U \rho_0 U^\dagger)$
(Eq. (101)). -/
def energyCost (H ρ₀ : Matrix ι ι ℂ) (U : Matrix.unitaryGroup ι ℂ) : ℝ :=
  Complex.re (Matrix.trace (H * preparedDensity U ρ₀))

/-- Unfolding definition of `energyCost`. -/
theorem energyCost_def (H ρ₀ : Matrix ι ι ℂ) (U : Matrix.unitaryGroup ι ℂ) :
    energyCost H ρ₀ U = Complex.re (Matrix.trace (H * preparedDensity U ρ₀)) := by rfl

/-- When `H` and `ρ₀` are Hermitian, `Tr(H U ρ₀ U†)` has zero imaginary part. -/
theorem im_trace_H_preparedDensity_eq_zero {H ρ₀ : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (hρ : ρ₀.IsHermitian) (U : Matrix.unitaryGroup ι ℂ) :
    Complex.im (Matrix.trace (H * preparedDensity U ρ₀)) = 0 := by
  set ψ := preparedDensity U ρ₀
  have hψ : ψ.IsHermitian := preparedDensity_isHermitian hρ U
  have hconj : star (Matrix.trace (H * ψ)) = Matrix.trace (H * ψ) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hψ.eq, hH.eq,
      Matrix.trace_mul_comm]
  exact Complex.conj_eq_iff_im.mp hconj

/-- For a pure reference state `ρ₀ = pureDensity ψ₀`, `energyCost` matches
$\mathrm{Re}\langle \psi | H | \psi \rangle$. -/
theorem energyCost_pureDensity (H : Matrix ι ι ℂ) (ψ₀ : ι → ℂ) (U : Matrix.unitaryGroup ι ℂ) :
    energyCost H (pureDensity ψ₀) U =
      Complex.re (star (preparedState U ψ₀) ⬝ᵥ (H *ᵥ preparedState U ψ₀)) := by
  rw [energyCost_def, preparedDensity_pureDensity]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureDensity_apply, dotProduct,
    Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Ground-state energy $\lambda_0 = \min_i \lambda_i(H)$ of a Hermitian matrix `H` on a
nonempty finite Hilbert space. -/
noncomputable def groundStateEnergy [Nonempty ι] (H : Matrix ι ι ℂ) (hH : H.IsHermitian) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues

/-- Unfolding definition of `groundStateEnergy`. -/
theorem groundStateEnergy_def [Nonempty ι] (H : Matrix ι ι ℂ) (hH : H.IsHermitian) :
    groundStateEnergy H hH = Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues := by rfl

/-- `groundStateEnergy H hH` is a lower bound for all eigenvalues `hH.eigenvalues i`. -/
theorem groundStateEnergy_le_eigenvalue [Nonempty ι] (H : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (i : ι) : groundStateEnergy H hH ≤ hH.eigenvalues i :=
  Finset.inf'_le hH.eigenvalues (Finset.mem_univ i)

/-- First-excited energy $\lambda_1$ (second smallest eigenvalue) via the sorted descending
eigenvalue tuple `hH.eigenvalues₀` when `2 ≤ Fintype.card ι`. -/
noncomputable def firstExcitedEnergy (H : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (hcard : 2 ≤ Fintype.card ι) : ℝ :=
  hH.eigenvalues₀ ⟨Fintype.card ι - 2, by omega⟩

/-- Unfolding definition of `firstExcitedEnergy`. -/
theorem firstExcitedEnergy_def (H : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (hcard : 2 ≤ Fintype.card ι) :
    firstExcitedEnergy H hH hcard = hH.eigenvalues₀ ⟨Fintype.card ι - 2, by omega⟩ := by rfl

end UnitaryEnergy

/-- Normalized excess energy $r_k = (E_k - \lambda_0) / (E_0 - \lambda_0)$ (Eq. (382)). -/
noncomputable def normExcessEnergy (E E₀ lam₀ : ℝ) : ℝ :=
  (E - lam₀) / (E₀ - lam₀)

/-- Unfolding definition of `normExcessEnergy`. -/
theorem normExcessEnergy_def (E E₀ lam₀ : ℝ) :
    normExcessEnergy E E₀ lam₀ = (E - lam₀) / (E₀ - lam₀) := by rfl

/-- Percentage of initial excess energy removed, $R_k = 100(1 - r_k)$ (Eq. (387)). -/
noncomputable def excessEnergyRemovedPct (E E₀ lam₀ : ℝ) : ℝ :=
  100 * (1 - normExcessEnergy E E₀ lam₀)

/-- Unfolding definition of `excessEnergyRemovedPct`. -/
theorem excessEnergyRemovedPct_def (E E₀ lam₀ : ℝ) :
    excessEnergyRemovedPct E E₀ lam₀ = 100 * (1 - normExcessEnergy E E₀ lam₀) := by rfl

/-- QCGD excess-energy reduction advantage $\Delta R_k = R_k^{\mathrm{QCGD}} -
R_k^{\mathrm{DB-QITE}}$ (Eq. (391)). -/
noncomputable def excessEnergyAdvantagePct (eQCGD eDB E₀ lam₀ : ℝ) : ℝ :=
  excessEnergyRemovedPct eQCGD E₀ lam₀ - excessEnergyRemovedPct eDB E₀ lam₀

/-- Unfolding definition of `excessEnergyAdvantagePct`. -/
theorem excessEnergyAdvantagePct_def (eQCGD eDB E₀ lam₀ : ℝ) :
    excessEnergyAdvantagePct eQCGD eDB E₀ lam₀ =
      excessEnergyRemovedPct eQCGD E₀ lam₀ - excessEnergyRemovedPct eDB E₀ lam₀ := by rfl

end StatesAndEnergy

section LieAlgebraAndMetric

section SkewBasic
variable {ι : Type*}

/-- Skew-Hermitian condition $W^\dagger = -W$ defining $\mathfrak{u}(N)$ (Section 2.1). -/
def IsSkewHermitian (W : Matrix ι ι ℂ) : Prop :=
  Wᴴ = -W

/-- Unfolding characterization of `IsSkewHermitian`. -/
theorem isSkewHermitian_def (W : Matrix ι ι ℂ) :
    IsSkewHermitian W ↔ Wᴴ = -W := by rfl

/-- `IsSkewHermitian W` coincides with Mathlib's `W ∈ skewAdjoint (Matrix ι ι ℂ)`. -/
@[simp]
theorem isSkewHermitian_iff_mem_skewAdjoint (W : Matrix ι ι ℂ) :
    IsSkewHermitian W ↔ W ∈ skewAdjoint (Matrix ι ι ℂ) := by
  rw [isSkewHermitian_def, skewAdjoint.mem_iff, Matrix.star_eq_conjTranspose]

/-- For a Hermitian matrix `A` and real `t`, `(t * I) • A` is skew-Hermitian. -/
theorem isSkewHermitian_real_mul_I_smul {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (t : ℝ) :
    IsSkewHermitian (((t : ℂ) * Complex.I) • A) := by
  rw [isSkewHermitian_def, Matrix.conjTranspose_smul, hA.eq]
  ext i j
  simp [mul_comm]

end SkewBasic

section FintypeLie
variable {ι : Type*} [Fintype ι]

/-- Hilbert--Schmidt real inner product $\langle A, B \rangle_{\mathrm{HS}} =
\mathrm{Re}\,\mathrm{Tr}(A^\dagger B)$ (Appendix A). -/
def hilbertSchmidtInner (A B : Matrix ι ι ℂ) : ℝ :=
  Complex.re (Matrix.trace (Aᴴ * B))

/-- Unfolding definition of `hilbertSchmidtInner`. -/
theorem hilbertSchmidtInner_def (A B : Matrix ι ι ℂ) :
    hilbertSchmidtInner A B = Complex.re (Matrix.trace (Aᴴ * B)) := by rfl

/-- Squared Hilbert--Schmidt norm $\|A\|_{\mathrm{HS}}^2 = \langle A, A \rangle_{\mathrm{HS}}$. -/
def hilbertSchmidtNormSq (A : Matrix ι ι ℂ) : ℝ :=
  hilbertSchmidtInner A A

/-- Unfolding definition of `hilbertSchmidtNormSq`. -/
theorem hilbertSchmidtNormSq_def (A : Matrix ι ι ℂ) :
    hilbertSchmidtNormSq A = hilbertSchmidtInner A A := by rfl

/-- Matrix commutator $[A, B] = AB - BA$ (Eq. (539)). -/
def commutator (A B : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  A * B - B * A

/-- Unfolding definition of `commutator`. -/
theorem commutator_def (A B : Matrix ι ι ℂ) :
    commutator A B = A * B - B * A := by rfl

end FintypeLie

section UnitaryLie
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Tangent space $T_U\mathcal{U}(N) = \{X \in \mathbb{C}^{N \times N} :
UX^\dagger + XU^\dagger = 0\}$ (Eq. (112)). -/
def IsTangentAt (U : Matrix.unitaryGroup ι ℂ) (X : Matrix ι ι ℂ) : Prop :=
  (U : Matrix ι ι ℂ) * Xᴴ + X * star (U : Matrix ι ι ℂ) = 0

/-- Unfolding characterization of `IsTangentAt`. -/
theorem isTangentAt_def (U : Matrix.unitaryGroup ι ℂ) (X : Matrix ι ι ℂ) :
    IsTangentAt U X ↔ (U : Matrix ι ι ℂ) * Xᴴ + X * star (U : Matrix ι ι ℂ) = 0 := by rfl

/-- Riemannian gradient of `energyCost H ρ₀` at `U`, $\mathrm{grad}\,E(U) = [H, \psi] U$
(Eq. (557)). -/
def energyGradient (H ρ₀ : Matrix ι ι ℂ) (U : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ :=
  commutator H (preparedDensity U ρ₀) * (U : Matrix ι ι ℂ)

/-- Unfolding definition of `energyGradient`. -/
theorem energyGradient_def (H ρ₀ : Matrix ι ι ℂ) (U : Matrix.unitaryGroup ι ℂ) :
    energyGradient H ρ₀ U = commutator H (preparedDensity U ρ₀) * (U : Matrix ι ι ℂ) := by rfl

section ExpUnitary
open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

/-- Matrix exponential $e^W$ of a skew-Hermitian matrix packaged as an element of
`Matrix.unitaryGroup ι ℂ`. -/
noncomputable def expUnitary (W : Matrix ι ι ℂ) (hW : IsSkewHermitian W) :
    Matrix.unitaryGroup ι ℂ :=
  ⟨NormedSpace.exp W,
    NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
      ((isSkewHermitian_iff_mem_skewAdjoint W).mp hW)⟩

end ExpUnitary

/-- Coercion of `expUnitary W hW` to `Matrix ι ι ℂ` is `NormedSpace.exp W`. -/
@[simp]
theorem coe_expUnitary (W : Matrix ι ι ℂ) (hW : IsSkewHermitian W) :
    (expUnitary W hW : Matrix ι ι ℂ) = NormedSpace.exp W := by rfl

/-- Unitary exponential $e^{i t A} \in \mathcal{U}(N)$ generated by a Hermitian matrix `A`
at time `t : ℝ`. -/
noncomputable def expHermitian (t : ℝ) (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    Matrix.unitaryGroup ι ℂ :=
  expUnitary (((t : ℂ) * Complex.I) • A) (isSkewHermitian_real_mul_I_smul hA t)

/-- Coercion of `expHermitian t A hA` to `Matrix ι ι ℂ`. -/
@[simp]
theorem coe_expHermitian (t : ℝ) (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    (expHermitian t A hA : Matrix ι ι ℂ) = NormedSpace.exp (((t : ℂ) * Complex.I) • A) := by rfl

/-- At `t = 0`, `expHermitian 0 A hA = 1`. -/
@[simp]
theorem expHermitian_zero (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    expHermitian 0 A hA = 1 := by
  apply Matrix.UnitaryGroup.ext
  intro i j
  simp [coe_expHermitian, NormedSpace.exp_zero]

/-- Negating `t` gives the inverse unitary in `Matrix.unitaryGroup ι ℂ`. -/
@[simp]
theorem expHermitian_neg (t : ℝ) (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    expHermitian (-t) A hA = (expHermitian t A hA)⁻¹ := by
  apply Subtype.ext
  rw [coe_expHermitian, Matrix.UnitaryGroup.inv_val, star_eq_conjTranspose, coe_expHermitian,
    ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hA.eq]
  simp [neg_mul]

/-- Group law `expHermitian (s + t) A hA = expHermitian s A hA * expHermitian t A hA`. -/
theorem expHermitian_add (s t : ℝ) (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    expHermitian (s + t) A hA = expHermitian s A hA * expHermitian t A hA := by
  apply Subtype.ext
  rw [Matrix.UnitaryGroup.mul_val, coe_expHermitian, coe_expHermitian, coe_expHermitian]
  rw [Complex.ofReal_add, add_mul, add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left _).smul_right _)

/-- Unitary conjugation identity $U e^{it\rho_0} U^\dagger = e^{it (U\rho_0 U^\dagger)}$. -/
theorem conj_expHermitian (U : Matrix.unitaryGroup ι ℂ) (t : ℝ) {ρ₀ : Matrix ι ι ℂ}
    (hρ : ρ₀.IsHermitian) :
    U * expHermitian t ρ₀ hρ * U⁻¹ =
      expHermitian t (preparedDensity U ρ₀) (preparedDensity_isHermitian hρ U) := by
  apply Subtype.ext
  simp only [Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.inv_val, coe_expHermitian]
  have hunit : IsUnit (U : Matrix ι ι ℂ) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (Matrix.UnitaryGroup.det_isUnit U)
  have hinv : (U : Matrix ι ι ℂ)⁻¹ = star (U : Matrix ι ι ℂ) :=
    Matrix.inv_eq_left_inv (Matrix.UnitaryGroup.star_mul_self U)
  rw [← hinv, ← Matrix.exp_conj (U : Matrix ι ι ℂ) (((t : ℂ) * Complex.I) • ρ₀) hunit, hinv]
  congr 1
  rw [preparedDensity_def, Matrix.mul_smul, Matrix.smul_mul]

end UnitaryLie

end LieAlgebraAndMetric

section ProductFormulasAndAlgorithms

/-- The golden-ratio reciprocal $\phi = (\sqrt{5} - 1)/2$ satisfying $\phi^2 + \phi - 1 = 0$
(Appendix B, line 577). -/
noncomputable def goldenRatio : ℝ :=
  (Real.sqrt 5 - 1) / 2

/-- Unfolding definition of `goldenRatio`. -/
theorem goldenRatio_def : goldenRatio = (Real.sqrt 5 - 1) / 2 := by rfl

/-- Fundamental quadratic identity $\phi^2 + \phi = 1$ for `goldenRatio`. -/
theorem goldenRatio_sq_add_self : goldenRatio ^ 2 + goldenRatio = 1 := by
  rw [goldenRatio_def]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- Momentum coefficients $c_j = \prod_{i=j+1}^k \gamma_i$ for $0 \le j \le k-1$ and $c_k = 1$
(Eq. (270)). -/
def qcgdCoeff (γ : ℕ → ℝ) (k j : ℕ) : ℝ :=
  if j ≤ k then ∏ i ∈ Finset.Ioc j k, γ i else 0

/-- Unfolding definition of `qcgdCoeff`. -/
theorem qcgdCoeff_def (γ : ℕ → ℝ) (k j : ℕ) :
    qcgdCoeff γ k j = if j ≤ k then ∏ i ∈ Finset.Ioc j k, γ i else 0 := by rfl

/-- At `j = k`, `qcgdCoeff γ k k = 1`. -/
@[simp]
theorem qcgdCoeff_self (γ : ℕ → ℝ) (k : ℕ) :
    qcgdCoeff γ k k = 1 := by
  simp [qcgdCoeff_def]

/-- Relabeled phase coefficients $\theta_j$ for Algorithm 2 (Eq. (290) repaired at $j = k$,
using convention $\theta_j = 0$ at $\mu_k = 0$ and $\theta_k = \sqrt{\mu_k}$). -/
noncomputable def qcgdTheta (μ_k : ℝ) (γ : ℕ → ℝ) (k j : ℕ) : ℝ :=
  if μ_k = 0 then 0
  else if j < k then ∏ i ∈ Finset.Ioc j k, γ i
  else if j = k then Real.sqrt μ_k
  else 0

/-- Unfolding definition of `qcgdTheta`. -/
theorem qcgdTheta_def (μ_k : ℝ) (γ : ℕ → ℝ) (k j : ℕ) :
    qcgdTheta μ_k γ k j =
      if μ_k = 0 then 0
      else if j < k then ∏ i ∈ Finset.Ioc j k, γ i
      else if j = k then Real.sqrt μ_k
      else 0 := by rfl

/-- Unrelabelled phase angles $\sqrt{\mu_k} c_j$ used in the asymptotic derivation
(Eqs. (278)--(285)). -/
noncomputable def qcgdThetaRaw (μ_k : ℝ) (γ : ℕ → ℝ) (k j : ℕ) : ℝ :=
  Real.sqrt μ_k * qcgdCoeff γ k j

/-- Unfolding definition of `qcgdThetaRaw`. -/
theorem qcgdThetaRaw_def (μ_k : ℝ) (γ : ℕ → ℝ) (k j : ℕ) :
    qcgdThetaRaw μ_k γ k j = Real.sqrt μ_k * qcgdCoeff γ k j := by rfl

section MatrixAlgorithms
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Group commutator $G_s(A, B) = e^{i\sqrt{s}A} e^{i\sqrt{s}B} e^{-i\sqrt{s}A} e^{-i\sqrt{s}B}$
for `s : ℝ` (defined via `Real.sqrt s`; equals `1` when `s ≤ 0`) (Eq. (141)). -/
noncomputable def groupCommutator (s : ℝ) (A B : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  let r : ℂ := (Real.sqrt s : ℂ) * Complex.I
  NormedSpace.exp (r • A) * NormedSpace.exp (r • B) *
    NormedSpace.exp ((-r) • A) * NormedSpace.exp ((-r) • B)

/-- Unfolding definition of `groupCommutator`. -/
theorem groupCommutator_def (s : ℝ) (A B : Matrix ι ι ℂ) :
    groupCommutator s A B =
      NormedSpace.exp (((Real.sqrt s : ℂ) * Complex.I) • A) *
      NormedSpace.exp (((Real.sqrt s : ℂ) * Complex.I) • B) *
      NormedSpace.exp ((-((Real.sqrt s : ℂ) * Complex.I)) • A) *
      NormedSpace.exp ((-((Real.sqrt s : ℂ) * Complex.I)) • B) := by rfl

/-- Unitary group packaging of `groupCommutator` for Hermitian matrices `A, B`. -/
noncomputable def groupCommutatorUnitary (s : ℝ) {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : Matrix.unitaryGroup ι ℂ :=
  expHermitian (Real.sqrt s) A hA * expHermitian (Real.sqrt s) B hB *
    expHermitian (-Real.sqrt s) A hA * expHermitian (-Real.sqrt s) B hB

/-- Coercion of `groupCommutatorUnitary` matches `groupCommutator`. -/
@[simp]
theorem coe_groupCommutatorUnitary (s : ℝ) {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (groupCommutatorUnitary s hA hB : Matrix ι ι ℂ) = groupCommutator s A B := by
  rw [groupCommutator_def]
  simp only [groupCommutatorUnitary, Matrix.UnitaryGroup.mul_val, coe_expHermitian,
    Complex.ofReal_neg, neg_mul]

/-- Higher-order 6-factor product formula (Appendix B.1, Eq. (570--575)) approximating
$e^{-\mu [A, B]}$ to $O(\mu^2)$. -/
noncomputable def higherOrderCommutator (μ : ℝ) (A B : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  let φ := goldenRatio
  let r (c : ℝ) : ℂ := ((c * Real.sqrt μ : ℝ) : ℂ) * Complex.I
  NormedSpace.exp (r φ • A) *
    NormedSpace.exp (r φ • B) *
    NormedSpace.exp (r (-1) • A) *
    NormedSpace.exp (r (-(1 + φ)) • B) *
    NormedSpace.exp (r (1 - φ) • A) *
    NormedSpace.exp (r 1 • B)

/-- Unfolding definition of `higherOrderCommutator`. -/
theorem higherOrderCommutator_def (μ : ℝ) (A B : Matrix ι ι ℂ) :
    higherOrderCommutator μ A B =
      NormedSpace.exp ((((goldenRatio * Real.sqrt μ : ℝ) : ℂ) * Complex.I) • A) *
      NormedSpace.exp ((((goldenRatio * Real.sqrt μ : ℝ) : ℂ) * Complex.I) • B) *
      NormedSpace.exp (((((-1 : ℝ) * Real.sqrt μ : ℝ) : ℂ) * Complex.I) • A) *
      NormedSpace.exp (((((-(1 + goldenRatio)) * Real.sqrt μ : ℝ) : ℂ) * Complex.I) • B) *
      NormedSpace.exp (((((1 - goldenRatio) * Real.sqrt μ : ℝ) : ℂ) * Complex.I) • A) *
      NormedSpace.exp ((((1 * Real.sqrt μ : ℝ) : ℂ) * Complex.I) • B) := by rfl

/-- Unitary group packaging of `higherOrderCommutator` for Hermitian matrices `A, B`. -/
noncomputable def higherOrderCommutatorUnitary (μ : ℝ) {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : Matrix.unitaryGroup ι ℂ :=
  let φ := goldenRatio
  let s := Real.sqrt μ
  expHermitian (φ * s) A hA *
    expHermitian (φ * s) B hB *
    expHermitian (-s) A hA *
    expHermitian (-(1 + φ) * s) B hB *
    expHermitian ((1 - φ) * s) A hA *
    expHermitian s B hB

/-- Coercion of `higherOrderCommutatorUnitary` matches `higherOrderCommutator`. -/
@[simp]
theorem coe_higherOrderCommutatorUnitary (μ : ℝ) {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (higherOrderCommutatorUnitary μ hA hB : Matrix ι ι ℂ) = higherOrderCommutator μ A B := by
  rw [higherOrderCommutator_def]
  simp only [higherOrderCommutatorUnitary, Matrix.UnitaryGroup.mul_val, coe_expHermitian,
    neg_one_mul, one_mul]

/-- Leading-order DB-QITE unitary step operator
$\mathrm{DB\text{-}QITE}(\mu) = e^{i\sqrt{\mu} H} U e^{i\sqrt{\mu}\rho_0} U^\dagger
e^{-i\sqrt{\mu} H}$ acting on `U` as `dbqiteStepUnitary * U` (Eq. (168)). -/
noncomputable def dbqiteStepUnitary (H ρ₀ : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (hρ : ρ₀.IsHermitian) (μ : ℝ) (U : Matrix.unitaryGroup ι ℂ) :
    Matrix.unitaryGroup ι ℂ :=
  expHermitian (Real.sqrt μ) H hH *
    (U * expHermitian (Real.sqrt μ) ρ₀ hρ * U⁻¹) *
    expHermitian (-Real.sqrt μ) H hH

/-- Unfolding definition of `dbqiteStepUnitary`. -/
theorem dbqiteStepUnitary_def (H ρ₀ : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (hρ : ρ₀.IsHermitian) (μ : ℝ) (U : Matrix.unitaryGroup ι ℂ) :
    dbqiteStepUnitary H ρ₀ hH hρ μ U =
      expHermitian (Real.sqrt μ) H hH *
        (U * expHermitian (Real.sqrt μ) ρ₀ hρ * U⁻¹) *
        expHermitian (-Real.sqrt μ) H hH := by rfl

/-- Matrix-valued version of one DB-QITE update applied to `U` (Eq. (168)). -/
noncomputable def dbqiteStep (H ρ₀ : Matrix ι ι ℂ) (hH : H.IsHermitian) (hρ : ρ₀.IsHermitian)
    (μ : ℝ) (U : Matrix.unitaryGroup ι ℂ) : Matrix.unitaryGroup ι ℂ :=
  dbqiteStepUnitary H ρ₀ hH hρ μ U * U

/-- Unfolding definition of `dbqiteStep`. -/
theorem dbqiteStep_def (H ρ₀ : Matrix ι ι ℂ) (hH : H.IsHermitian) (hρ : ρ₀.IsHermitian)
    (μ : ℝ) (U : Matrix.unitaryGroup ι ℂ) :
    dbqiteStep H ρ₀ hH hρ μ U = dbqiteStepUnitary H ρ₀ hH hρ μ U * U := by rfl

/-- Recursive sequence of DB-QITE unitaries $U_k$ given step sizes `μ : ℕ → ℝ` (Algorithm 1). -/
noncomputable def dbqiteIter (H ρ₀ : Matrix ι ι ℂ) (hH : H.IsHermitian) (hρ : ρ₀.IsHermitian)
    (U₀ : Matrix.unitaryGroup ι ℂ) (μ : ℕ → ℝ) : ℕ → Matrix.unitaryGroup ι ℂ
  | 0 => U₀
  | k + 1 => dbqiteStep H ρ₀ hH hρ (μ k) (dbqiteIter H ρ₀ hH hρ U₀ μ k)

/-- Base case `dbqiteIter ... 0 = U₀`. -/
@[simp]
theorem dbqiteIter_zero (H ρ₀ : Matrix ι ι ℂ) (hH : H.IsHermitian) (hρ : ρ₀.IsHermitian)
    (U₀ : Matrix.unitaryGroup ι ℂ) (μ : ℕ → ℝ) :
    dbqiteIter H ρ₀ hH hρ U₀ μ 0 = U₀ := by rfl

/-- Inductive step for `dbqiteIter`. -/
@[simp]
theorem dbqiteIter_succ (H ρ₀ : Matrix ι ι ℂ) (hH : H.IsHermitian) (hρ : ρ₀.IsHermitian)
    (U₀ : Matrix.unitaryGroup ι ℂ) (μ : ℕ → ℝ) (k : ℕ) :
    dbqiteIter H ρ₀ hH hρ U₀ μ (k + 1) =
      dbqiteStep H ρ₀ hH hρ (μ k) (dbqiteIter H ρ₀ hH hρ U₀ μ k) := by rfl

/-- Higher-order DB-QITE update step (Eq. (580--585)) omitting the rightmost global phase. -/
noncomputable def higherOrderDbqiteStepUnitary (H ρ₀ : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (hρ : ρ₀.IsHermitian) (μ : ℝ) (U : Matrix.unitaryGroup ι ℂ) :
    Matrix.unitaryGroup ι ℂ :=
  let φ := goldenRatio
  let s := Real.sqrt μ
  expHermitian (φ * s) H hH *
    (U * expHermitian (φ * s) ρ₀ hρ * U⁻¹) *
    expHermitian (-s) H hH *
    (U * expHermitian (-(1 + φ) * s) ρ₀ hρ * U⁻¹) *
    expHermitian ((1 - φ) * s) H hH

/-- Unfolding definition of `higherOrderDbqiteStepUnitary`. -/
theorem higherOrderDbqiteStepUnitary_def (H ρ₀ : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (hρ : ρ₀.IsHermitian) (μ : ℝ) (U : Matrix.unitaryGroup ι ℂ) :
    higherOrderDbqiteStepUnitary H ρ₀ hH hρ μ U =
      expHermitian (goldenRatio * Real.sqrt μ) H hH *
        (U * expHermitian (goldenRatio * Real.sqrt μ) ρ₀ hρ * U⁻¹) *
        expHermitian (-Real.sqrt μ) H hH *
        (U * expHermitian (-(1 + goldenRatio) * Real.sqrt μ) ρ₀ hρ * U⁻¹) *
        expHermitian ((1 - goldenRatio) * Real.sqrt μ) H hH := by rfl

/-- Higher-order DB-QITE iteration sequence `U_k`. -/
noncomputable def higherOrderDbqiteIter (H ρ₀ : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (hρ : ρ₀.IsHermitian) (U₀ : Matrix.unitaryGroup ι ℂ) (μ : ℕ → ℝ) :
    ℕ → Matrix.unitaryGroup ι ℂ
  | 0 => U₀
  | k + 1 => higherOrderDbqiteStepUnitary H ρ₀ hH hρ (μ k)
      (higherOrderDbqiteIter H ρ₀ hH hρ U₀ μ k) *
      higherOrderDbqiteIter H ρ₀ hH hρ U₀ μ k

/-- Base case `higherOrderDbqiteIter ... 0 = U₀`. -/
@[simp]
theorem higherOrderDbqiteIter_zero (H ρ₀ : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (hρ : ρ₀.IsHermitian) (U₀ : Matrix.unitaryGroup ι ℂ) (μ : ℕ → ℝ) :
    higherOrderDbqiteIter H ρ₀ hH hρ U₀ μ 0 = U₀ := by rfl

/-- Step case for `higherOrderDbqiteIter`. -/
theorem higherOrderDbqiteIter_succ (H ρ₀ : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (hρ : ρ₀.IsHermitian) (U₀ : Matrix.unitaryGroup ι ℂ) (μ : ℕ → ℝ) (k : ℕ) :
    higherOrderDbqiteIter H ρ₀ hH hρ U₀ μ (k + 1) =
      higherOrderDbqiteStepUnitary H ρ₀ hH hρ (μ k)
          (higherOrderDbqiteIter H ρ₀ hH hρ U₀ μ k) *
        higherOrderDbqiteIter H ρ₀ hH hρ U₀ μ k := by rfl

/-- CGD search direction $W_k \in \mathfrak{u}(N)$ from Eq. (238):
$W_0 = -[H, \psi_0]$ and $W_{k+1} = -[H, \psi_{k+1}] + \gamma_{k+1} W_k$. -/
def cgdDir (H ρ₀ : Matrix ι ι ℂ) (U : ℕ → Matrix.unitaryGroup ι ℂ) (γ : ℕ → ℝ) :
    ℕ → Matrix ι ι ℂ
  | 0 => -commutator H (preparedDensity (U 0) ρ₀)
  | k + 1 => -commutator H (preparedDensity (U (k + 1)) ρ₀) +
      (γ (k + 1) : ℂ) • cgdDir H ρ₀ U γ k

/-- Base case `cgdDir ... 0`. -/
@[simp]
theorem cgdDir_zero (H ρ₀ : Matrix ι ι ℂ) (U : ℕ → Matrix.unitaryGroup ι ℂ) (γ : ℕ → ℝ) :
    cgdDir H ρ₀ U γ 0 = -commutator H (preparedDensity (U 0) ρ₀) := by rfl

/-- Step case `cgdDir ... (k + 1)`. -/
@[simp]
theorem cgdDir_succ (H ρ₀ : Matrix ι ι ℂ) (U : ℕ → Matrix.unitaryGroup ι ℂ) (γ : ℕ → ℝ)
    (k : ℕ) :
    cgdDir H ρ₀ U γ (k + 1) =
      -commutator H (preparedDensity (U (k + 1)) ρ₀) +
        (γ (k + 1) : ℂ) • cgdDir H ρ₀ U γ k := by rfl

/-- Effective Hermitian generator $\phi_k = \sum_{j=0}^k c_j \psi_j$ (Section 3.1). -/
def qcgdPhi (ρ₀ : Matrix ι ι ℂ) (U : ℕ → Matrix.unitaryGroup ι ℂ) (γ : ℕ → ℝ) (k : ℕ) :
    Matrix ι ι ℂ :=
  ∑ j ∈ Finset.range (k + 1), (qcgdCoeff γ k j : ℂ) • preparedDensity (U j) ρ₀

/-- Unfolding definition of `qcgdPhi`. -/
theorem qcgdPhi_def (ρ₀ : Matrix ι ι ℂ) (U : ℕ → Matrix.unitaryGroup ι ℂ) (γ : ℕ → ℝ) (k : ℕ) :
    qcgdPhi ρ₀ U γ k =
      ∑ j ∈ Finset.range (k + 1), (qcgdCoeff γ k j : ℂ) • preparedDensity (U j) ρ₀ := by rfl

/-- Descending-order product of memory reflections $\prod_{j=k-1}^0 e^{i \theta_j \psi_j}$
appearing on the left of $e^{-i\sqrt{\mu} H}$ in Eq. (295). -/
noncomputable def reflectionProdDesc (ρ₀ : Matrix ι ι ℂ) (hρ : ρ₀.IsHermitian) :
    (k : ℕ) → (Fin k → Matrix.unitaryGroup ι ℂ) → (Fin k → ℝ) → Matrix.unitaryGroup ι ℂ
  | 0, _, _ => 1
  | k + 1, U, θ =>
      let top := U ⟨k, Nat.lt_succ_self k⟩ *
        expHermitian (θ ⟨k, Nat.lt_succ_self k⟩) ρ₀ hρ *
        (U ⟨k, Nat.lt_succ_self k⟩)⁻¹
      top * reflectionProdDesc ρ₀ hρ k (fun j ↦ U j.castSucc) (fun j ↦ θ j.castSucc)

/-- Ascending-order product of inverse memory reflections
$\prod_{j=0}^{k-1} e^{-i \theta_j \psi_j}$ appearing on the right of $e^{-i\sqrt{\mu} H}$
in Eq. (295). -/
noncomputable def reflectionProdAsc (ρ₀ : Matrix ι ι ℂ) (hρ : ρ₀.IsHermitian) :
    (k : ℕ) → (Fin k → Matrix.unitaryGroup ι ℂ) → (Fin k → ℝ) → Matrix.unitaryGroup ι ℂ
  | 0, _, _ => 1
  | k + 1, U, θ =>
      let bot := U 0 * expHermitian (-(θ 0)) ρ₀ hρ * (U 0)⁻¹
      bot * reflectionProdAsc ρ₀ hρ k (fun j ↦ U j.succ) (fun j ↦ θ j.succ)

/-- Base case `reflectionProdDesc` at `k = 0`. -/
@[simp]
theorem reflectionProdDesc_zero (ρ₀ : Matrix ι ι ℂ) (hρ : ρ₀.IsHermitian)
    (U : Fin 0 → Matrix.unitaryGroup ι ℂ) (θ : Fin 0 → ℝ) :
    reflectionProdDesc ρ₀ hρ 0 U θ = 1 := by rfl

/-- Inductive step for `reflectionProdDesc`. -/
theorem reflectionProdDesc_succ (ρ₀ : Matrix ι ι ℂ) (hρ : ρ₀.IsHermitian) (k : ℕ)
    (U : Fin (k + 1) → Matrix.unitaryGroup ι ℂ) (θ : Fin (k + 1) → ℝ) :
    reflectionProdDesc ρ₀ hρ (k + 1) U θ =
      (U (Fin.last k) * expHermitian (θ (Fin.last k)) ρ₀ hρ * (U (Fin.last k))⁻¹) *
        reflectionProdDesc ρ₀ hρ k (fun j ↦ U j.castSucc) (fun j ↦ θ j.castSucc) := by rfl

/-- Base case `reflectionProdAsc` at `k = 0`. -/
@[simp]
theorem reflectionProdAsc_zero (ρ₀ : Matrix ι ι ℂ) (hρ : ρ₀.IsHermitian)
    (U : Fin 0 → Matrix.unitaryGroup ι ℂ) (θ : Fin 0 → ℝ) :
    reflectionProdAsc ρ₀ hρ 0 U θ = 1 := by rfl

/-- Inductive step for `reflectionProdAsc`. -/
theorem reflectionProdAsc_succ (ρ₀ : Matrix ι ι ℂ) (hρ : ρ₀.IsHermitian) (k : ℕ)
    (U : Fin (k + 1) → Matrix.unitaryGroup ι ℂ) (θ : Fin (k + 1) → ℝ) :
    reflectionProdAsc ρ₀ hρ (k + 1) U θ =
      (U 0 * expHermitian (-(θ 0)) ρ₀ hρ * (U 0)⁻¹) *
        reflectionProdAsc ρ₀ hρ k (fun j ↦ U j.succ) (fun j ↦ θ j.succ) := by rfl

/-- Leading-order QCGD update unitary $\mathrm{QCGD}(\mu_k, \theta)$ applied to $U_k$
(Eq. (295), reducing to DB-QITE at $k = 0$). -/
noncomputable def qcgdStepUnitary (H ρ₀ : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (hρ : ρ₀.IsHermitian) (k : ℕ) (U : Fin (k + 1) → Matrix.unitaryGroup ι ℂ)
    (μ : ℝ) (θ : Fin k → ℝ) : Matrix.unitaryGroup ι ℂ :=
  let uk := U (Fin.last k)
  let prevU : Fin k → Matrix.unitaryGroup ι ℂ := fun j ↦ U j.castSucc
  expHermitian (Real.sqrt μ) H hH *
    (uk * expHermitian (Real.sqrt μ) ρ₀ hρ * uk⁻¹) *
    reflectionProdDesc ρ₀ hρ k prevU θ *
    expHermitian (-Real.sqrt μ) H hH *
    reflectionProdAsc ρ₀ hρ k prevU θ

/-- Unfolding definition of `qcgdStepUnitary`. -/
theorem qcgdStepUnitary_def (H ρ₀ : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (hρ : ρ₀.IsHermitian) (k : ℕ) (U : Fin (k + 1) → Matrix.unitaryGroup ι ℂ)
    (μ : ℝ) (θ : Fin k → ℝ) :
    qcgdStepUnitary H ρ₀ hH hρ k U μ θ =
      expHermitian (Real.sqrt μ) H hH *
        (U (Fin.last k) * expHermitian (Real.sqrt μ) ρ₀ hρ * (U (Fin.last k))⁻¹) *
        reflectionProdDesc ρ₀ hρ k (fun j ↦ U j.castSucc) θ *
        expHermitian (-Real.sqrt μ) H hH *
        reflectionProdAsc ρ₀ hρ k (fun j ↦ U j.castSucc) θ := by rfl

/-- QCGD step operator parameterized directly by `(μ, γ)` using `qcgdTheta` (Algorithm 2). -/
noncomputable def qcgdStepWithParams (H ρ₀ : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (hρ : ρ₀.IsHermitian) (k : ℕ) (U : Fin (k + 1) → Matrix.unitaryGroup ι ℂ)
    (μ : ℝ) (γ : ℕ → ℝ) : Matrix.unitaryGroup ι ℂ :=
  qcgdStepUnitary H ρ₀ hH hρ k U μ (fun j ↦ qcgdTheta μ γ k j.1)

/-- Unfolding definition of `qcgdStepWithParams`. -/
theorem qcgdStepWithParams_def (H ρ₀ : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (hρ : ρ₀.IsHermitian) (k : ℕ) (U : Fin (k + 1) → Matrix.unitaryGroup ι ℂ)
    (μ : ℝ) (γ : ℕ → ℝ) :
    qcgdStepWithParams H ρ₀ hH hρ k U μ γ =
      qcgdStepUnitary H ρ₀ hH hρ k U μ (fun j ↦ qcgdTheta μ γ k j.1) := by rfl

/-- Full QCGD iteration sequence $U_k^{\mathrm{QCGD}}$ generated by parameter sequences
`μ, γ : ℕ → ℝ` (Algorithm 2). -/
noncomputable def qcgdIter (H ρ₀ : Matrix ι ι ℂ) (hH : H.IsHermitian) (hρ : ρ₀.IsHermitian)
    (U₀ : Matrix.unitaryGroup ι ℂ) (μ γ : ℕ → ℝ) : ℕ → Matrix.unitaryGroup ι ℂ
  | 0 => U₀
  | k + 1 =>
      let prev : Fin (k + 1) → Matrix.unitaryGroup ι ℂ :=
        fun j ↦ qcgdIter H ρ₀ hH hρ U₀ μ γ j.1
      qcgdStepWithParams H ρ₀ hH hρ k prev (μ k) γ *
        qcgdIter H ρ₀ hH hρ U₀ μ γ k
termination_by k => k
decreasing_by all_goals omega

/-- Base case `qcgdIter ... 0 = U₀`. -/
@[simp]
theorem qcgdIter_zero (H ρ₀ : Matrix ι ι ℂ) (hH : H.IsHermitian) (hρ : ρ₀.IsHermitian)
    (U₀ : Matrix.unitaryGroup ι ℂ) (μ γ : ℕ → ℝ) :
    qcgdIter H ρ₀ hH hρ U₀ μ γ 0 = U₀ := by rw [qcgdIter]

/-- Step case for `qcgdIter`. -/
theorem qcgdIter_succ (H ρ₀ : Matrix ι ι ℂ) (hH : H.IsHermitian) (hρ : ρ₀.IsHermitian)
    (U₀ : Matrix.unitaryGroup ι ℂ) (μ γ : ℕ → ℝ) (k : ℕ) :
    qcgdIter H ρ₀ hH hρ U₀ μ γ (k + 1) =
      qcgdStepWithParams H ρ₀ hH hρ k (fun j ↦ qcgdIter H ρ₀ hH hρ U₀ μ γ j.1) (μ k) γ *
        qcgdIter H ρ₀ hH hρ U₀ μ γ k := by
  rw [qcgdIter]

/-- Higher-order QCGD update unitary from Appendix B.2 (Eqs. (602)--(608)), omitting the
rightmost factor $e^{i\sqrt{\mu}\psi_k}$. -/
noncomputable def higherOrderQcgdStepUnitary (H ρ₀ : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (hρ : ρ₀.IsHermitian) (k : ℕ) (U : Fin (k + 1) → Matrix.unitaryGroup ι ℂ)
    (μ : ℝ) (θ : Fin k → ℝ) : Matrix.unitaryGroup ι ℂ :=
  let φ := goldenRatio
  let s := Real.sqrt μ
  let uk := U (Fin.last k)
  let prevU : Fin k → Matrix.unitaryGroup ι ℂ := fun j ↦ U j.castSucc
  expHermitian (φ * s) H hH *
    (uk * expHermitian (φ * s) ρ₀ hρ * uk⁻¹) *
    reflectionProdDesc ρ₀ hρ k prevU (fun j ↦ φ * θ j) *
    expHermitian (-s) H hH *
    reflectionProdAsc ρ₀ hρ k prevU (fun j ↦ (1 + φ) * θ j) *
    (uk * expHermitian (-(1 + φ) * s) ρ₀ hρ * uk⁻¹) *
    expHermitian ((1 - φ) * s) H hH *
    reflectionProdAsc ρ₀ hρ k prevU (fun j ↦ -(θ j))

/-- Unfolding definition of `higherOrderQcgdStepUnitary`. -/
theorem higherOrderQcgdStepUnitary_def (H ρ₀ : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (hρ : ρ₀.IsHermitian) (k : ℕ) (U : Fin (k + 1) → Matrix.unitaryGroup ι ℂ)
    (μ : ℝ) (θ : Fin k → ℝ) :
    higherOrderQcgdStepUnitary H ρ₀ hH hρ k U μ θ =
      expHermitian (goldenRatio * Real.sqrt μ) H hH *
        (U (Fin.last k) * expHermitian (goldenRatio * Real.sqrt μ) ρ₀ hρ *
          (U (Fin.last k))⁻¹) *
        reflectionProdDesc ρ₀ hρ k (fun j ↦ U j.castSucc) (fun j ↦ goldenRatio * θ j) *
        expHermitian (-Real.sqrt μ) H hH *
        reflectionProdAsc ρ₀ hρ k (fun j ↦ U j.castSucc) (fun j ↦ (1 + goldenRatio) * θ j) *
        (U (Fin.last k) * expHermitian (-(1 + goldenRatio) * Real.sqrt μ) ρ₀ hρ *
          (U (Fin.last k))⁻¹) *
        expHermitian ((1 - goldenRatio) * Real.sqrt μ) H hH *
        reflectionProdAsc ρ₀ hρ k (fun j ↦ U j.castSucc) (fun j ↦ -(θ j)) := by rfl

/-- Full 6-factor Trotterized higher-order QCGD operator including the rightmost factor
$e^{i\sqrt{\mu}\psi_k}$ omitted in Eq. (608), for asymptotic comparison with
$e^{-\mu [H, \phi_k]}$. -/
noncomputable def higherOrderQcgdFullStep (H ρ₀ : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (hρ : ρ₀.IsHermitian) (k : ℕ) (U : Fin (k + 1) → Matrix.unitaryGroup ι ℂ)
    (μ : ℝ) (θ : Fin k → ℝ) : Matrix.unitaryGroup ι ℂ :=
  let s := Real.sqrt μ
  let uk := U (Fin.last k)
  higherOrderQcgdStepUnitary H ρ₀ hH hρ k U μ θ * (uk * expHermitian s ρ₀ hρ * uk⁻¹)

/-- Unfolding definition of `higherOrderQcgdFullStep`. -/
theorem higherOrderQcgdFullStep_def (H ρ₀ : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (hρ : ρ₀.IsHermitian) (k : ℕ) (U : Fin (k + 1) → Matrix.unitaryGroup ι ℂ)
    (μ : ℝ) (θ : Fin k → ℝ) :
    higherOrderQcgdFullStep H ρ₀ hH hρ k U μ θ =
      higherOrderQcgdStepUnitary H ρ₀ hH hρ k U μ θ *
        (U (Fin.last k) * expHermitian (Real.sqrt μ) ρ₀ hρ * (U (Fin.last k))⁻¹) := by rfl

/-- Higher-order QCGD step parameterized by `(μ, γ)` via `qcgdTheta` (Eqs. (602)--(608)). -/
noncomputable def higherOrderQcgdStepWithParams (H ρ₀ : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (hρ : ρ₀.IsHermitian) (k : ℕ) (U : Fin (k + 1) → Matrix.unitaryGroup ι ℂ)
    (μ : ℝ) (γ : ℕ → ℝ) : Matrix.unitaryGroup ι ℂ :=
  higherOrderQcgdStepUnitary H ρ₀ hH hρ k U μ (fun j ↦ qcgdTheta μ γ k j.1)

/-- Unfolding definition of `higherOrderQcgdStepWithParams`. -/
theorem higherOrderQcgdStepWithParams_def (H ρ₀ : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (hρ : ρ₀.IsHermitian) (k : ℕ) (U : Fin (k + 1) → Matrix.unitaryGroup ι ℂ)
    (μ : ℝ) (γ : ℕ → ℝ) :
    higherOrderQcgdStepWithParams H ρ₀ hH hρ k U μ γ =
      higherOrderQcgdStepUnitary H ρ₀ hH hρ k U μ (fun j ↦ qcgdTheta μ γ k j.1) := by rfl

/-- Higher-order QCGD iteration sequence $U_k$ from Appendix B.2 (Eqs. (602)--(610)). -/
noncomputable def higherOrderQcgdIter (H ρ₀ : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (hρ : ρ₀.IsHermitian) (U₀ : Matrix.unitaryGroup ι ℂ) (μ γ : ℕ → ℝ) :
    ℕ → Matrix.unitaryGroup ι ℂ
  | 0 => U₀
  | k + 1 =>
      let prev : Fin (k + 1) → Matrix.unitaryGroup ι ℂ :=
        fun j ↦ higherOrderQcgdIter H ρ₀ hH hρ U₀ μ γ j.1
      higherOrderQcgdStepWithParams H ρ₀ hH hρ k prev (μ k) γ *
        higherOrderQcgdIter H ρ₀ hH hρ U₀ μ γ k
termination_by k => k
decreasing_by all_goals omega

/-- Base case `higherOrderQcgdIter ... 0 = U₀`. -/
@[simp]
theorem higherOrderQcgdIter_zero (H ρ₀ : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (hρ : ρ₀.IsHermitian) (U₀ : Matrix.unitaryGroup ι ℂ) (μ γ : ℕ → ℝ) :
    higherOrderQcgdIter H ρ₀ hH hρ U₀ μ γ 0 = U₀ := by rw [higherOrderQcgdIter]

/-- Step case for `higherOrderQcgdIter`. -/
theorem higherOrderQcgdIter_succ (H ρ₀ : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (hρ : ρ₀.IsHermitian) (U₀ : Matrix.unitaryGroup ι ℂ) (μ γ : ℕ → ℝ) (k : ℕ) :
    higherOrderQcgdIter H ρ₀ hH hρ U₀ μ γ (k + 1) =
      higherOrderQcgdStepWithParams H ρ₀ hH hρ k
          (fun j ↦ higherOrderQcgdIter H ρ₀ hH hρ U₀ μ γ j.1) (μ k) γ *
        higherOrderQcgdIter H ρ₀ hH hρ U₀ μ γ k := by
  rw [higherOrderQcgdIter]

/-- Symmetric second-order Strang splitting of $\prod_{j=0}^{k}$ for $e^{i \alpha \phi_k}$,
cancelling linear-in-$\mu$ Trotter errors to $O(\alpha^3) = O(\mu^{3/2})$. -/
noncomputable def strangReflectionProd (ρ₀ : Matrix ι ι ℂ) (hρ : ρ₀.IsHermitian)
    (k : ℕ) (U : Fin (k + 1) → Matrix.unitaryGroup ι ℂ) (α : ℝ) (c : Fin (k + 1) → ℝ) :
    Matrix.unitaryGroup ι ℂ :=
  let halfθ : Fin (k + 1) → ℝ := fun j ↦ (α / 2) * c j
  reflectionProdAsc ρ₀ hρ (k + 1) U (fun j ↦ -halfθ j) *
    reflectionProdDesc ρ₀ hρ (k + 1) U halfθ

/-- Unfolding definition of `strangReflectionProd`. -/
theorem strangReflectionProd_def (ρ₀ : Matrix ι ι ℂ) (hρ : ρ₀.IsHermitian)
    (k : ℕ) (U : Fin (k + 1) → Matrix.unitaryGroup ι ℂ) (α : ℝ) (c : Fin (k + 1) → ℝ) :
    strangReflectionProd ρ₀ hρ k U α c =
      reflectionProdAsc ρ₀ hρ (k + 1) U (fun j ↦ -((α / 2) * c j)) *
        reflectionProdDesc ρ₀ hρ (k + 1) U (fun j ↦ (α / 2) * c j) := by rfl

/-- Symmetric-Strang higher-order QCGD operator, improving Appendix B.2 Eq. (602--608) from
$O(\mu)$ to $O(\mu^{3/2})$ for arbitrary noncommuting projectors. -/
noncomputable def strangHigherOrderQcgdStepUnitary (H ρ₀ : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (hρ : ρ₀.IsHermitian) (k : ℕ) (U : Fin (k + 1) → Matrix.unitaryGroup ι ℂ)
    (μ : ℝ) (c : Fin (k + 1) → ℝ) : Matrix.unitaryGroup ι ℂ :=
  let φ := goldenRatio
  let s := Real.sqrt μ
  expHermitian (φ * s) H hH *
    strangReflectionProd ρ₀ hρ k U (φ * s) c *
    expHermitian (-s) H hH *
    strangReflectionProd ρ₀ hρ k U (-(1 + φ) * s) c *
    expHermitian ((1 - φ) * s) H hH *
    strangReflectionProd ρ₀ hρ k U s c

/-- Unfolding definition of `strangHigherOrderQcgdStepUnitary`. -/
theorem strangHigherOrderQcgdStepUnitary_def (H ρ₀ : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (hρ : ρ₀.IsHermitian) (k : ℕ) (U : Fin (k + 1) → Matrix.unitaryGroup ι ℂ)
    (μ : ℝ) (c : Fin (k + 1) → ℝ) :
    strangHigherOrderQcgdStepUnitary H ρ₀ hH hρ k U μ c =
      expHermitian (goldenRatio * Real.sqrt μ) H hH *
        strangReflectionProd ρ₀ hρ k U (goldenRatio * Real.sqrt μ) c *
        expHermitian (-Real.sqrt μ) H hH *
        strangReflectionProd ρ₀ hρ k U (-(1 + goldenRatio) * Real.sqrt μ) c *
        expHermitian ((1 - goldenRatio) * Real.sqrt μ) H hH *
        strangReflectionProd ρ₀ hρ k U (Real.sqrt μ) c := by rfl

/-- Four-stage rational third-order Strang composition with weights $(-1, 1/2, 2/3, 5/6)$
(satisfying $\sum w_m = 1$ and $\sum w_m^3 = 0$), approximating $e^{i\alpha\phi_k}$ to
$O(\alpha^4) = O(\mu^2)$. -/
noncomputable def thirdOrderReflectionProd (ρ₀ : Matrix ι ι ℂ) (hρ : ρ₀.IsHermitian)
    (k : ℕ) (U : Fin (k + 1) → Matrix.unitaryGroup ι ℂ) (α : ℝ) (c : Fin (k + 1) → ℝ) :
    Matrix.unitaryGroup ι ℂ :=
  strangReflectionProd ρ₀ hρ k U ((-1 : ℝ) * α) c *
    strangReflectionProd ρ₀ hρ k U ((1 / 2 : ℝ) * α) c *
    strangReflectionProd ρ₀ hρ k U ((2 / 3 : ℝ) * α) c *
    strangReflectionProd ρ₀ hρ k U ((5 / 6 : ℝ) * α) c

/-- Unfolding definition of `thirdOrderReflectionProd`. -/
theorem thirdOrderReflectionProd_def (ρ₀ : Matrix ι ι ℂ) (hρ : ρ₀.IsHermitian)
    (k : ℕ) (U : Fin (k + 1) → Matrix.unitaryGroup ι ℂ) (α : ℝ) (c : Fin (k + 1) → ℝ) :
    thirdOrderReflectionProd ρ₀ hρ k U α c =
      strangReflectionProd ρ₀ hρ k U ((-1 : ℝ) * α) c *
        strangReflectionProd ρ₀ hρ k U ((1 / 2 : ℝ) * α) c *
        strangReflectionProd ρ₀ hρ k U ((2 / 3 : ℝ) * α) c *
        strangReflectionProd ρ₀ hρ k U ((5 / 6 : ℝ) * α) c := by rfl

/-- Full $O(\mu^2)$ Trotterized higher-order QCGD operator using `thirdOrderReflectionProd`,
repairing Appendix B.2 Eq. (562)/(602--608) for arbitrary noncommuting projectors. -/
noncomputable def thirdOrderQcgdStepUnitary (H ρ₀ : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (hρ : ρ₀.IsHermitian) (k : ℕ) (U : Fin (k + 1) → Matrix.unitaryGroup ι ℂ)
    (μ : ℝ) (c : Fin (k + 1) → ℝ) : Matrix.unitaryGroup ι ℂ :=
  let φ := goldenRatio
  let s := Real.sqrt μ
  expHermitian (φ * s) H hH *
    thirdOrderReflectionProd ρ₀ hρ k U (φ * s) c *
    expHermitian (-s) H hH *
    thirdOrderReflectionProd ρ₀ hρ k U (-(1 + φ) * s) c *
    expHermitian ((1 - φ) * s) H hH *
    thirdOrderReflectionProd ρ₀ hρ k U s c

/-- Unfolding definition of `thirdOrderQcgdStepUnitary`. -/
theorem thirdOrderQcgdStepUnitary_def (H ρ₀ : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (hρ : ρ₀.IsHermitian) (k : ℕ) (U : Fin (k + 1) → Matrix.unitaryGroup ι ℂ)
    (μ : ℝ) (c : Fin (k + 1) → ℝ) :
    thirdOrderQcgdStepUnitary H ρ₀ hH hρ k U μ c =
      expHermitian (goldenRatio * Real.sqrt μ) H hH *
        thirdOrderReflectionProd ρ₀ hρ k U (goldenRatio * Real.sqrt μ) c *
        expHermitian (-Real.sqrt μ) H hH *
        thirdOrderReflectionProd ρ₀ hρ k U (-(1 + goldenRatio) * Real.sqrt μ) c *
        expHermitian ((1 - goldenRatio) * Real.sqrt μ) H hH *
        thirdOrderReflectionProd ρ₀ hρ k U (Real.sqrt μ) c := by rfl

end MatrixAlgorithms

end ProductFormulasAndAlgorithms

section HeisenbergModel

open QuantumInformation

/-- Convert a linear operator on `QubitSpace L` into a matrix in the computational basis
`Fin L → Bool`. -/
noncomputable def qubitOpMatrix {L : ℕ} (T : QubitSpace L →ₗ[ℂ] QubitSpace L) :
    Matrix (Fin L → Bool) (Fin L → Bool) ℂ :=
  (Matrix.toEuclideanLin (𝕜 := ℂ) (n := Fin L → Bool)).symm T

/-- Unfolding definition of `qubitOpMatrix`. -/
theorem qubitOpMatrix_def {L : ℕ} (T : QubitSpace L →ₗ[ℂ] QubitSpace L) :
    qubitOpMatrix T = (Matrix.toEuclideanLin (𝕜 := ℂ) (n := Fin L → Bool)).symm T := by rfl

/-- Matrix representation of the $i$-th qubit Pauli-$X$ operator on `QubitSpace L`. -/
noncomputable def pauliXMatrix {L : ℕ} (i : Fin L) :
    Matrix (Fin L → Bool) (Fin L → Bool) ℂ :=
  qubitOpMatrix (pauliXOp i)

/-- Unfolding definition of `pauliXMatrix`. -/
theorem pauliXMatrix_def {L : ℕ} (i : Fin L) :
    pauliXMatrix i = qubitOpMatrix (pauliXOp i) := by rfl

/-- Matrix representation of the $i$-th qubit Pauli-$Y$ operator on `QubitSpace L`. -/
noncomputable def pauliYMatrix {L : ℕ} (i : Fin L) :
    Matrix (Fin L → Bool) (Fin L → Bool) ℂ :=
  qubitOpMatrix (pauliYOp i)

/-- Unfolding definition of `pauliYMatrix`. -/
theorem pauliYMatrix_def {L : ℕ} (i : Fin L) :
    pauliYMatrix i = qubitOpMatrix (pauliYOp i) := by rfl

/-- Matrix representation of the $i$-th qubit Pauli-$Z$ operator on `QubitSpace L`. -/
noncomputable def pauliZMatrix {L : ℕ} (i : Fin L) :
    Matrix (Fin L → Bool) (Fin L → Bool) ℂ :=
  qubitOpMatrix (pauliZOp i)

/-- Unfolding definition of `pauliZMatrix`. -/
theorem pauliZMatrix_def {L : ℕ} (i : Fin L) :
    pauliZMatrix i = qubitOpMatrix (pauliZOp i) := by rfl

/-- Nearest-neighbor bond interaction $X_i X_{i+1} + Y_i Y_{i+1} + Z_i Z_{i+1}$ on `L` qubits
(Eq. (327)). -/
noncomputable def heisenbergBond {L : ℕ} (i : Fin (L - 1)) :
    Matrix (Fin L → Bool) (Fin L → Bool) ℂ :=
  let j₀ : Fin L := ⟨i.1, by omega⟩
  let j₁ : Fin L := ⟨i.1 + 1, by omega⟩
  pauliXMatrix j₀ * pauliXMatrix j₁ +
    pauliYMatrix j₀ * pauliYMatrix j₁ +
    pauliZMatrix j₀ * pauliZMatrix j₁

/-- Unfolding definition of `heisenbergBond`. -/
theorem heisenbergBond_def {L : ℕ} (i : Fin (L - 1)) :
    heisenbergBond i =
      pauliXMatrix ⟨i.1, by omega⟩ * pauliXMatrix ⟨i.1 + 1, by omega⟩ +
        pauliYMatrix ⟨i.1, by omega⟩ * pauliYMatrix ⟨i.1 + 1, by omega⟩ +
        pauliZMatrix ⟨i.1, by omega⟩ * pauliZMatrix ⟨i.1 + 1, by omega⟩ := by rfl

/-- Open-boundary 1D antiferromagnetic Heisenberg Hamiltonian
$H = \sum_{i=1}^{L-1}(X_i X_{i+1} + Y_i Y_{i+1} + Z_i Z_{i+1})$ (Eq. (327)). -/
noncomputable def heisenbergHamiltonian (L : ℕ) :
    Matrix (Fin L → Bool) (Fin L → Bool) ℂ :=
  ∑ i : Fin (L - 1), heisenbergBond i

/-- Unfolding definition of `heisenbergHamiltonian`. -/
theorem heisenbergHamiltonian_def (L : ℕ) :
    heisenbergHamiltonian L = ∑ i : Fin (L - 1), heisenbergBond i := by rfl

/-- Odd-bond sum $H_0$ in the HVA split $H = H_0 + H_1$ (Section 3.2, Eq. (346)). -/
noncomputable def heisenbergOddHamiltonian (L : ℕ) :
    Matrix (Fin L → Bool) (Fin L → Bool) ℂ :=
  ∑ i : Fin (L - 1), if Even i.1 then heisenbergBond i else 0

/-- Unfolding definition of `heisenbergOddHamiltonian`. -/
theorem heisenbergOddHamiltonian_def (L : ℕ) :
    heisenbergOddHamiltonian L =
      ∑ i : Fin (L - 1), if Even i.1 then heisenbergBond i else 0 := by rfl

/-- Even-bond sum $H_1$ in the HVA split $H = H_0 + H_1$ (Section 3.2, Eq. (346)). -/
noncomputable def heisenbergEvenHamiltonian (L : ℕ) :
    Matrix (Fin L → Bool) (Fin L → Bool) ℂ :=
  ∑ i : Fin (L - 1), if Odd i.1 then heisenbergBond i else 0

/-- Unfolding definition of `heisenbergEvenHamiltonian`. -/
theorem heisenbergEvenHamiltonian_def (L : ℕ) :
    heisenbergEvenHamiltonian L =
      ∑ i : Fin (L - 1), if Odd i.1 then heisenbergBond i else 0 := by rfl

/-- Computational all-zeros initial state $|0\rangle^{\otimes L}$ on `L` qubits. -/
noncomputable def ketZero (L : ℕ) : (Fin L → Bool) → ℂ :=
  (ket (fun _ : Fin L ↦ false)).ofLp

/-- Unfolding definition of `ketZero`. -/
theorem ketZero_def (L : ℕ) :
    ketZero L = (ket (fun _ : Fin L ↦ false)).ofLp := by rfl

/-- Coordinate evaluation of `ketZero L`. -/
@[simp]
theorem ketZero_apply (L : ℕ) (x : Fin L → Bool) :
    ketZero L x = if x = fun _ ↦ false then 1 else 0 := by
  simp [ketZero]

/-- Two-qubit singlet state $\frac{1}{\sqrt{2}}(|10\rangle - |01\rangle)$ on `Fin 2 → Bool`. -/
noncomputable def singletPair (x : Fin 2 → Bool) : ℂ :=
  if x 0 = true ∧ x 1 = false then (1 / Real.sqrt 2 : ℂ)
  else if x 0 = false ∧ x 1 = true then -(1 / Real.sqrt 2 : ℂ)
  else 0

/-- Unfolding definition of `singletPair`. -/
theorem singletPair_def (x : Fin 2 → Bool) :
    singletPair x =
      if x 0 = true ∧ x 1 = false then (1 / Real.sqrt 2 : ℂ)
      else if x 0 = false ∧ x 1 = true then -(1 / Real.sqrt 2 : ℂ)
      else 0 := by rfl

/-- Product of $m$ nearest-neighbor singlets $|\mathrm{Singlet}\rangle = 2^{-m/2}
(|10\rangle - |01\rangle)^{\otimes m}$ on $L = 2m$ qubits (Eq. (342)). -/
noncomputable def singletState (m : ℕ) (x : Fin (2 * m) → Bool) : ℂ :=
  ∏ p : Fin m, singletPair (fun b : Fin 2 ↦ x ⟨2 * p.1 + b.1, by omega⟩)

/-- Unfolding definition of `singletState`. -/
theorem singletState_def (m : ℕ) (x : Fin (2 * m) → Bool) :
    singletState m x =
      ∏ p : Fin m, singletPair (fun b : Fin 2 ↦ x ⟨2 * p.1 + b.1, by omega⟩) := by rfl

/-- One layer of the Hamiltonian Variational Ansatz $U_{\mathrm{HVA}}(t_0, t_1) =
e^{-i t_0 H_0} e^{-i t_1 H_1}$ (Eq. (350)) when `H₀, H₁` are Hermitian. -/
noncomputable def hvaLayer (L : ℕ) (t₀ t₁ : ℝ)
    (h₀ : (heisenbergOddHamiltonian L).IsHermitian)
    (h₁ : (heisenbergEvenHamiltonian L).IsHermitian) :
    Matrix.unitaryGroup (Fin L → Bool) ℂ :=
  expHermitian (-t₀) (heisenbergOddHamiltonian L) h₀ *
    expHermitian (-t₁) (heisenbergEvenHamiltonian L) h₁

/-- Unfolding definition of `hvaLayer`. -/
theorem hvaLayer_def (L : ℕ) (t₀ t₁ : ℝ)
    (h₀ : (heisenbergOddHamiltonian L).IsHermitian)
    (h₁ : (heisenbergEvenHamiltonian L).IsHermitian) :
    hvaLayer L t₀ t₁ h₀ h₁ =
      expHermitian (-t₀) (heisenbergOddHamiltonian L) h₀ *
        expHermitian (-t₁) (heisenbergEvenHamiltonian L) h₁ := by rfl

end HeisenbergModel

end Papers.arxiv_2610_21782
