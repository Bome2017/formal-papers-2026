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

public import Papers.arxiv_2610_21782.Defs

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
import TauCeti.Geometry.Lie.Exponential.Unitary

/-!
# Riemannian Gradient, Parallel Transport, ITE, and Heisenberg Chain (`arXiv:2610.21782v1`)

Formalizes the differential-geometric and physical model foundations of
`main.tex` (`arXiv:2610.21782v1`):
1. Hilbert--Schmidt metric properties, unitary invariance, and trace-commutator adjoint identity
   (Appendix A).
2. Lie-algebra and tangent-space characterizations of $\mathfrak{u}(N)$ and $T_U\mathcal{U}(N)$
   (Section 2.1, Eq. (112)), bridging to `Matrix.matrixLieSubmodule` and
   `Matrix.matrixTangentSpace`.
3. Geodesic directional derivative of `energyCost`, compatibility and uniqueness of
   `energyGradient`, and steepest descent along $-[H, \psi_0]$ (Eqs. (124)--(130), (529)--(558)).
4. Parallel transport along unitary geodesics and the CGD tangent recursion (Eqs. (228)--(239)).
5. Variational ground-state lower bound, normalized excess-energy metrics, and exponential
   convergence of imaginary-time evolution (ITE) (Eqs. (152)--(154), (382)--(391)).
6. Hermiticity, disjoint-bond commutation, and odd/even HVA splitting of the 1D Heisenberg
   Hamiltonian, plus unit-norm proofs for `ketZero`, `singletPair`, `singletState`, and `hvaLayer`
   (Eqs. (327)--(352)).

## Main declarations

* `hilbertSchmidtInner_symm`, `hilbertSchmidtNormSq_nonneg`, `hilbertSchmidtNormSq_eq_zero_iff`,
  `hilbertSchmidtInner_mul_right`, `hilbertSchmidtInner_mul_left`, `trace_mul_commutator`.
* `isSkewHermitian_commutator_of_isHermitian`, `isSkewHermitian_iff_mem_matrixLieSubmodule`,
  `isTangentAt_iff_exists_skewHermitian`, `isTangentAt_one_iff_isSkewHermitian`,
  `preparedDensity_smul_unitary`, `energyCost_smul_unitary`, `stateFidelity_smul_unitary`,
  `isTangentAt_iff_mem_matrixTangentSpace`, `isTangentAt_energyGradient`.
* `hasDerivAt_energyCost_expUnitary`, `tendsto_energyCost_slope_expUnitary`,
  `hilbertSchmidtInner_energyGradient`, `eq_energyGradient_of_forall_hilbertSchmidtInner`,
  `hasDerivAt_energyCost_neg_commutator`, `steepest_descent_nonpos`.
* `parallelTransport_eq`, `parallelTransport_mul_eq`, `cgdDir_isSkewHermitian`,
  `cgdDir_mul_eq_tangent_recursion`, `retraction_eq_exp_mul`,
  `hasDerivAt_energyCost_expUnitary_at`,
  `hilbertSchmidtInner_neg_energyGradient_parallelTransport_eq_zero_of_isLocalMin`.
* `groundStateEnergy_le_energyCost_pureDensity`, `normExcessEnergy_init`,
  `normExcessEnergy_ground`, `excessEnergyRemovedPct_ground`, `excessEnergyAdvantagePct_eq`,
  `iteNormalizedState`, `tendsto_stateFidelity_iteNormalizedState`.
* `pauliXMatrix_isHermitian`, `pauliYMatrix_isHermitian`, `pauliZMatrix_isHermitian`,
  `heisenbergBond_isHermitian`, `heisenbergHamiltonian_isHermitian`,
  `heisenbergOddHamiltonian_isHermitian`, `heisenbergEvenHamiltonian_isHermitian`,
  `heisenbergHamiltonian_eq_odd_add_even`, `commute_heisenbergBond_of_disjoint`,
  `ketZero_norm_sq`, `singletPair_norm_sq`, `singletState_norm_sq`, `preparedState_norm_sq`.

## Source correspondence

`main.tex` (`arXiv:2610.21782v1`): Section 2.1 (Eqs. (112),
(124)--(130)), Section 2.2 (Eqs. (152)--(154)), Section 2.3 (Eqs. (228)--(239)), Section 3.2
(Eqs. (327)--(352)), Section 3.3 (Eqs. (382)--(391)), and Appendix A (Eqs. (529)--(558)).
-/

public section

namespace Matrix
export PaperLib.Matrix (matrixLieSubmodule unitaryMatrixSubgroup matrixTangentSpace)
end Matrix

namespace Papers.arxiv_2610_21782

open Matrix Complex Filter Topology

private lemma coe_mul_star_coe {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) : (U : Matrix ι ι ℂ) * star (U : Matrix ι ι ℂ) = 1 := by simp

private lemma star_coe_mul_coe {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) : star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ) = 1 :=
  Matrix.UnitaryGroup.star_mul_self U

section HilbertSchmidtAndCommutator

section SkewOperations
variable {ι : Type*}

/-- Negating a skew-Hermitian matrix preserves skew-Hermiticity. -/
theorem isSkewHermitian_neg {W : Matrix ι ι ℂ} (hW : IsSkewHermitian W) :
    IsSkewHermitian (-W) := by
  rw [isSkewHermitian_def, Matrix.conjTranspose_neg, (isSkewHermitian_def W).mp hW]

/-- The sum of two skew-Hermitian matrices is skew-Hermitian. -/
theorem isSkewHermitian_add {W₁ W₂ : Matrix ι ι ℂ}
    (h₁ : IsSkewHermitian W₁) (h₂ : IsSkewHermitian W₂) : IsSkewHermitian (W₁ + W₂) := by
  rw [isSkewHermitian_def, Matrix.conjTranspose_add, (isSkewHermitian_def W₁).mp h₁,
    (isSkewHermitian_def W₂).mp h₂, neg_add]

/-- The difference of two skew-Hermitian matrices is skew-Hermitian. -/
theorem isSkewHermitian_sub {W₁ W₂ : Matrix ι ι ℂ}
    (h₁ : IsSkewHermitian W₁) (h₂ : IsSkewHermitian W₂) : IsSkewHermitian (W₁ - W₂) := by
  rw [isSkewHermitian_def, Matrix.conjTranspose_sub, (isSkewHermitian_def W₁).mp h₁,
    (isSkewHermitian_def W₂).mp h₂, neg_sub_neg, neg_sub]

/-- Real scalar multiplication preserves skew-Hermiticity. -/
theorem isSkewHermitian_real_smul {W : Matrix ι ι ℂ} (hW : IsSkewHermitian W) (r : ℝ) :
    IsSkewHermitian (r • W) := by
  rw [isSkewHermitian_def, Matrix.conjTranspose_smul, star_trivial,
    (isSkewHermitian_def W).mp hW, smul_neg]

/-- Multiplication by a coerced real scalar `(r : ℂ)` preserves skew-Hermiticity. -/
theorem isSkewHermitian_ofReal_smul {W : Matrix ι ι ℂ} (hW : IsSkewHermitian W) (r : ℝ) :
    IsSkewHermitian ((r : ℂ) • W) := by
  rw [isSkewHermitian_def, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    (isSkewHermitian_def W).mp hW, smul_neg]

end SkewOperations

section MetricProperties
variable {ι : Type*} [Fintype ι]

/-- Skew-Hermitian matrices are closed under `commutator`. -/
theorem isSkewHermitian_commutator_of_isSkewHermitian {W₁ W₂ : Matrix ι ι ℂ}
    (h₁ : IsSkewHermitian W₁) (h₂ : IsSkewHermitian W₂) :
    IsSkewHermitian (commutator W₁ W₂) := by
  rw [isSkewHermitian_def, commutator_def, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, (isSkewHermitian_def W₁).mp h₁, (isSkewHermitian_def W₂).mp h₂]
  simp only [neg_mul, mul_neg, neg_neg]; rw [neg_sub]

/-- The commutator `[H, ψ]` of two Hermitian matrices is skew-Hermitian. -/
theorem isSkewHermitian_commutator_of_isHermitian {H ψ : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (hψ : ψ.IsHermitian) : IsSkewHermitian (commutator H ψ) := by
  rw [isSkewHermitian_def, commutator_def, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, hH.eq, hψ.eq, neg_sub]

/-- Skew-symmetry of the matrix commutator: `[A, B] = -[B, A]`. -/
theorem commutator_skew (A B : Matrix ι ι ℂ) : commutator A B = -commutator B A := by
  rw [commutator_def, commutator_def, neg_sub]

/-- Negation on the left of `commutator`. -/
@[simp] theorem commutator_neg_left (A B : Matrix ι ι ℂ) :
    commutator (-A) B = -commutator A B := by
  simp only [commutator_def, neg_mul, mul_neg, neg_sub_neg]; rw [neg_sub]

/-- Negation on the right of `commutator`. -/
@[simp] theorem commutator_neg_right (A B : Matrix ι ι ℂ) :
    commutator A (-B) = -commutator A B := by
  simp only [commutator_def, neg_mul, mul_neg, neg_sub_neg]; rw [neg_sub]

/-- Symmetry of the Hilbert--Schmidt real inner product. -/
theorem hilbertSchmidtInner_symm (A B : Matrix ι ι ℂ) :
    hilbertSchmidtInner A B = hilbertSchmidtInner B A := by
  rw [hilbertSchmidtInner_def, hilbertSchmidtInner_def]
  have h : (Aᴴ * B).trace = star (Bᴴ * A).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [h, Complex.star_def, Complex.conj_re]

/-- Left zero of `hilbertSchmidtInner`. -/
@[simp] theorem hilbertSchmidtInner_zero_left (B : Matrix ι ι ℂ) :
    hilbertSchmidtInner 0 B = 0 := by simp [hilbertSchmidtInner_def]

/-- Right zero of `hilbertSchmidtInner`. -/
@[simp] theorem hilbertSchmidtInner_zero_right (A : Matrix ι ι ℂ) :
    hilbertSchmidtInner A 0 = 0 := by simp [hilbertSchmidtInner_def]

/-- Left additivity of `hilbertSchmidtInner`. -/
theorem hilbertSchmidtInner_add_left (A₁ A₂ B : Matrix ι ι ℂ) :
    hilbertSchmidtInner (A₁ + A₂) B =
      hilbertSchmidtInner A₁ B + hilbertSchmidtInner A₂ B := by
  simp [hilbertSchmidtInner_def, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add]

/-- Right additivity of `hilbertSchmidtInner`. -/
theorem hilbertSchmidtInner_add_right (A B₁ B₂ : Matrix ι ι ℂ) :
    hilbertSchmidtInner A (B₁ + B₂) =
      hilbertSchmidtInner A B₁ + hilbertSchmidtInner A B₂ := by
  simp [hilbertSchmidtInner_def, Matrix.mul_add, Matrix.trace_add]

/-- Left subtraction linearity of `hilbertSchmidtInner`. -/
theorem hilbertSchmidtInner_sub_left (A₁ A₂ B : Matrix ι ι ℂ) :
    hilbertSchmidtInner (A₁ - A₂) B =
      hilbertSchmidtInner A₁ B - hilbertSchmidtInner A₂ B := by
  simp [hilbertSchmidtInner_def, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub]

/-- Right subtraction linearity of `hilbertSchmidtInner`. -/
theorem hilbertSchmidtInner_sub_right (A B₁ B₂ : Matrix ι ι ℂ) :
    hilbertSchmidtInner A (B₁ - B₂) =
      hilbertSchmidtInner A B₁ - hilbertSchmidtInner A B₂ := by
  simp [hilbertSchmidtInner_def, Matrix.mul_sub, Matrix.trace_sub]

/-- Left negation of `hilbertSchmidtInner`. -/
@[simp] theorem hilbertSchmidtInner_neg_left (A B : Matrix ι ι ℂ) :
    hilbertSchmidtInner (-A) B = -hilbertSchmidtInner A B := by simp [hilbertSchmidtInner_def]

/-- Right negation of `hilbertSchmidtInner`. -/
@[simp] theorem hilbertSchmidtInner_neg_right (A B : Matrix ι ι ℂ) :
    hilbertSchmidtInner A (-B) = -hilbertSchmidtInner A B := by simp [hilbertSchmidtInner_def]

/-- Left $\mathbb{R}$-homogeneity of `hilbertSchmidtInner`. -/
theorem hilbertSchmidtInner_smul_left (r : ℝ) (A B : Matrix ι ι ℂ) :
    hilbertSchmidtInner (r • A) B = r * hilbertSchmidtInner A B := by
  simp [hilbertSchmidtInner_def, Matrix.conjTranspose_smul, star_trivial,
    Matrix.smul_mul, Matrix.trace_smul]

/-- Right $\mathbb{R}$-homogeneity of `hilbertSchmidtInner`. -/
theorem hilbertSchmidtInner_smul_right (r : ℝ) (A B : Matrix ι ι ℂ) :
    hilbertSchmidtInner A (r • B) = r * hilbertSchmidtInner A B := by
  simp [hilbertSchmidtInner_def, Matrix.mul_smul, Matrix.trace_smul]

/-- Left homogeneity of `hilbertSchmidtInner` for coerced real scalars. -/
theorem hilbertSchmidtInner_ofReal_smul_left (r : ℝ) (A B : Matrix ι ι ℂ) :
    hilbertSchmidtInner ((r : ℂ) • A) B = r * hilbertSchmidtInner A B := by
  rw [Complex.coe_smul, hilbertSchmidtInner_smul_left]

/-- Right homogeneity of `hilbertSchmidtInner` for coerced real scalars. -/
theorem hilbertSchmidtInner_ofReal_smul_right (r : ℝ) (A B : Matrix ι ι ℂ) :
    hilbertSchmidtInner A ((r : ℂ) • B) = r * hilbertSchmidtInner A B := by
  rw [Complex.coe_smul, hilbertSchmidtInner_smul_right]

/-- Entrywise Frobenius sum expansion of `hilbertSchmidtNormSq A`. -/
theorem hilbertSchmidtNormSq_eq_sum (A : Matrix ι ι ℂ) :
    hilbertSchmidtNormSq A = ∑ i : ι, ∑ j : ι, Complex.normSq (A i j) := by
  rw [hilbertSchmidtNormSq_def, hilbertSchmidtInner_def]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  ring

/-- Nonnegativity of the squared Hilbert--Schmidt norm. -/
theorem hilbertSchmidtNormSq_nonneg (A : Matrix ι ι ℂ) : 0 ≤ hilbertSchmidtNormSq A := by
  rw [hilbertSchmidtNormSq_eq_sum]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

/-- Positive definiteness of the Hilbert--Schmidt metric: $\|A\|_{\mathrm{HS}}^2 = 0 \iff A = 0$.
-/
theorem hilbertSchmidtNormSq_eq_zero_iff (A : Matrix ι ι ℂ) :
    hilbertSchmidtNormSq A = 0 ↔ A = 0 := by
  rw [hilbertSchmidtNormSq_eq_sum]
  constructor
  · intro h
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg (A i j)).mp h
    ext i j
    exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      Complex.normSq_nonneg (A i j)).mp (hi i (Finset.mem_univ i)) j (Finset.mem_univ j))
  · rintro rfl; simp

/-- Adjoint cyclicity identity $\mathrm{Tr}(H [W, \psi]) = \mathrm{Tr}(W [\psi, H])$
(Appendix A, Eq. (542)). -/
theorem trace_mul_commutator (H W ψ : Matrix ι ι ℂ) :
    Matrix.trace (H * commutator W ψ) = Matrix.trace (W * commutator ψ H) := by
  simp only [commutator_def, Matrix.mul_sub, Matrix.trace_sub]
  rw [Matrix.trace_mul_comm H (W * ψ), Matrix.mul_assoc,
    ← Matrix.mul_assoc H ψ W, Matrix.trace_mul_comm (H * ψ) W]

end MetricProperties

section UnitaryInvariance
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Right unitary invariance of the Hilbert--Schmidt inner product. -/
theorem hilbertSchmidtInner_mul_right (A B : Matrix ι ι ℂ) (U : Matrix.unitaryGroup ι ℂ) :
    hilbertSchmidtInner (A * (U : Matrix ι ι ℂ)) (B * (U : Matrix ι ι ℂ)) =
      hilbertSchmidtInner A B := by
  rw [hilbertSchmidtInner_def, hilbertSchmidtInner_def]
  congr 1
  rw [Matrix.conjTranspose_mul, Matrix.trace_mul_comm ((U : Matrix ι ι ℂ)ᴴ * Aᴴ),
    Matrix.mul_assoc B, ← Matrix.mul_assoc (U : Matrix ι ι ℂ),
    ← Matrix.star_eq_conjTranspose (U : Matrix ι ι ℂ), coe_mul_star_coe, Matrix.one_mul,
    Matrix.trace_mul_comm]

/-- Left unitary invariance of the Hilbert--Schmidt inner product. -/
theorem hilbertSchmidtInner_mul_left (U : Matrix.unitaryGroup ι ℂ) (A B : Matrix ι ι ℂ) :
    hilbertSchmidtInner ((U : Matrix ι ι ℂ) * A) ((U : Matrix ι ι ℂ) * B) =
      hilbertSchmidtInner A B := by
  rw [hilbertSchmidtInner_def, hilbertSchmidtInner_def]
  congr 1
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (U : Matrix ι ι ℂ)ᴴ,
    ← Matrix.star_eq_conjTranspose (U : Matrix ι ι ℂ), star_coe_mul_coe, Matrix.one_mul]

/-- Right unitary invariance of `hilbertSchmidtNormSq`. -/
theorem hilbertSchmidtNormSq_mul_right (A : Matrix ι ι ℂ) (U : Matrix.unitaryGroup ι ℂ) :
    hilbertSchmidtNormSq (A * (U : Matrix ι ι ℂ)) = hilbertSchmidtNormSq A := by
  rw [hilbertSchmidtNormSq_def, hilbertSchmidtNormSq_def, hilbertSchmidtInner_mul_right]

/-- Left unitary invariance of `hilbertSchmidtNormSq`. -/
theorem hilbertSchmidtNormSq_mul_left (U : Matrix.unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    hilbertSchmidtNormSq ((U : Matrix ι ι ℂ) * A) = hilbertSchmidtNormSq A := by
  rw [hilbertSchmidtNormSq_def, hilbertSchmidtNormSq_def, hilbertSchmidtInner_mul_left]

end UnitaryInvariance

end HilbertSchmidtAndCommutator

section LieAlgebraAndTangentSpace
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section LieSubmoduleBridge
open scoped Matrix.Norms.Operator
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

/-- `IsSkewHermitian W` coincides with membership in the real Lie algebra
`Matrix.matrixLieSubmodule (Matrix.unitaryMatrixSubgroup ι)`. -/
theorem isSkewHermitian_iff_mem_matrixLieSubmodule (W : Matrix ι ι ℂ) :
    IsSkewHermitian W ↔ W ∈ Matrix.matrixLieSubmodule (Matrix.unitaryMatrixSubgroup ι) := by
  rw [PaperLib.Matrix.mem_matrixLieSubmodule_iff, isSkewHermitian_iff_mem_skewAdjoint,
    ← TauCeti.forall_exp_smul_mem_unitary_iff_mem_skewAdjoint]
  refine forall_congr' fun t ↦ ?_
  rw [Unitary.mem_iff, ← SetLike.mem_coe, PaperLib.Matrix.unitaryMatrixSubgroup_def,
    Set.mem_ofPred_eq, PaperLib.Matrix.expGL_def, Units.val_mkOfMulEqOne]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, mul_eq_one_comm.mp h⟩⟩

/-- For Hermitian `H` and `ψ`, the commutator `[H, ψ]` lies in the unitary Lie algebra
`Matrix.matrixLieSubmodule (Matrix.unitaryMatrixSubgroup ι)`. -/
theorem commutator_mem_matrixLieSubmodule_of_isHermitian {H ψ : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (hψ : ψ.IsHermitian) :
    commutator H ψ ∈ Matrix.matrixLieSubmodule (Matrix.unitaryMatrixSubgroup ι) :=
  (isSkewHermitian_iff_mem_matrixLieSubmodule _).mp
    (isSkewHermitian_commutator_of_isHermitian hH hψ)

end LieSubmoduleBridge

/-- Skew-Hermitian matrices are invariant under unitary conjugation `star U * W * U`. -/
theorem isSkewHermitian_conj_left {W : Matrix ι ι ℂ} (hW : IsSkewHermitian W)
    (U : Matrix.unitaryGroup ι ℂ) :
    IsSkewHermitian (star (U : Matrix ι ι ℂ) * W * (U : Matrix ι ι ℂ)) := by
  rw [isSkewHermitian_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    (isSkewHermitian_def W).mp hW, ← Matrix.star_eq_conjTranspose,
    ← Matrix.star_eq_conjTranspose, star_star]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

/-- Skew-Hermitian matrices are invariant under unitary conjugation `U * Y * star U`. -/
theorem isSkewHermitian_conj_right {Y : Matrix ι ι ℂ} (hY : IsSkewHermitian Y)
    (U : Matrix.unitaryGroup ι ℂ) :
    IsSkewHermitian ((U : Matrix ι ι ℂ) * Y * star (U : Matrix ι ι ℂ)) := by
  rw [isSkewHermitian_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    (isSkewHermitian_def Y).mp hY, ← Matrix.star_eq_conjTranspose,
    ← Matrix.star_eq_conjTranspose, star_star]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

/-- Right-trivialization characterization of the tangent space (Section 2.1, Eq. (112)):
`X ∈ T_U U(N) ↔ ∃ W ∈ u(N), X = W * U`. -/
theorem isTangentAt_iff_exists_skewHermitian (U : Matrix.unitaryGroup ι ℂ) (X : Matrix ι ι ℂ) :
    IsTangentAt U X ↔ ∃ W, IsSkewHermitian W ∧ X = W * (U : Matrix ι ι ℂ) := by
  constructor
  · intro hX
    refine ⟨X * star (U : Matrix ι ι ℂ), ?_, ?_⟩
    · rw [isSkewHermitian_def, Matrix.conjTranspose_mul, ← Matrix.star_eq_conjTranspose, star_star]
      exact eq_neg_of_add_eq_zero_left ((isTangentAt_def U X).mp hX)
    · rw [Matrix.mul_assoc, star_coe_mul_coe, Matrix.mul_one]
  · rintro ⟨W, hW, rfl⟩
    rw [isTangentAt_def, Matrix.conjTranspose_mul, (isSkewHermitian_def W).mp hW,
      Matrix.mul_neg, Matrix.mul_neg, ← Matrix.star_eq_conjTranspose,
      ← Matrix.mul_assoc (U : Matrix ι ι ℂ), coe_mul_star_coe, Matrix.one_mul,
      Matrix.mul_assoc W (U : Matrix ι ι ℂ), coe_mul_star_coe, Matrix.mul_one, neg_add_cancel]

/-- Tangent space at the identity coincides with the Lie algebra $\mathfrak{u}(N)$:
$T_I \mathcal{U}(N) = \mathfrak{u}(N)$ (Section 2.1, line 114). -/
theorem isTangentAt_one_iff_isSkewHermitian (X : Matrix ι ι ℂ) :
    IsTangentAt (1 : Matrix.unitaryGroup ι ℂ) X ↔ IsSkewHermitian X := by
  rw [isTangentAt_def, isSkewHermitian_def, Matrix.UnitaryGroup.one_val, Matrix.one_mul,
    star_one, Matrix.mul_one, add_eq_zero_iff_eq_neg]

/-- Unitaries differing by a unit-modulus global phase prepare the same density matrix
(Section 2.1, line 114). -/
theorem preparedDensity_smul_unitary {U₁ U₂ : Matrix.unitaryGroup ι ℂ} {ω : ℂ}
    (hω : ‖ω‖ = 1) (hU : (U₂ : Matrix ι ι ℂ) = ω • (U₁ : Matrix ι ι ℂ))
    (ρ₀ : Matrix ι ι ℂ) : preparedDensity U₂ ρ₀ = preparedDensity U₁ ρ₀ := by
  have hmul : ω * star ω = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω, one_pow,
      Complex.ofReal_one]
  rw [preparedDensity_def, preparedDensity_def, hU, star_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm (star ω) ω, hmul, one_smul]

/-- Unitaries differing by a unit-modulus global phase have identical `energyCost`. -/
theorem energyCost_smul_unitary (H ρ₀ : Matrix ι ι ℂ) {U₁ U₂ : Matrix.unitaryGroup ι ℂ} {ω : ℂ}
    (hω : ‖ω‖ = 1) (hU : (U₂ : Matrix ι ι ℂ) = ω • (U₁ : Matrix ι ι ℂ)) :
    energyCost H ρ₀ U₂ = energyCost H ρ₀ U₁ := by
  rw [energyCost_def, energyCost_def, preparedDensity_smul_unitary hω hU ρ₀]

/-- Unitaries differing by a unit-modulus global phase yield identical state fidelities. -/
theorem stateFidelity_smul_unitary (φ ψ₀ : ι → ℂ) {U₁ U₂ : Matrix.unitaryGroup ι ℂ} {ω : ℂ}
    (hω : ‖ω‖ = 1) (hU : (U₂ : Matrix ι ι ℂ) = ω • (U₁ : Matrix ι ι ℂ)) :
    stateFidelity φ (preparedState U₂ ψ₀) = stateFidelity φ (preparedState U₁ ψ₀) := by
  rw [stateFidelity_def, stateFidelity_def, preparedState_def, preparedState_def, hU,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, norm_mul, hω, one_mul]

/-- Bridge between `IsTangentAt U X` and `Matrix.matrixTangentSpace` at `Unitary.toUnits U`. -/
theorem isTangentAt_iff_mem_matrixTangentSpace (U : Matrix.unitaryGroup ι ℂ) (X : Matrix ι ι ℂ) :
    IsTangentAt U X ↔
      X ∈ Matrix.matrixTangentSpace (Matrix.unitaryMatrixSubgroup ι)
        (Unitary.toUnits U : GL ι ℂ) := by
  rw [isTangentAt_iff_exists_skewHermitian, PaperLib.Matrix.mem_matrixTangentSpace_iff_exists]
  constructor
  · rintro ⟨W, hW, rfl⟩
    refine ⟨star (U : Matrix ι ι ℂ) * W * (U : Matrix ι ι ℂ),
      (isSkewHermitian_iff_mem_matrixLieSubmodule _).mp (isSkewHermitian_conj_left hW U), ?_⟩
    rw [Unitary.val_toUnits_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      coe_mul_star_coe, Matrix.one_mul]
  · rintro ⟨Y, hY, hXY⟩
    refine ⟨(U : Matrix ι ι ℂ) * Y * star (U : Matrix ι ι ℂ),
      isSkewHermitian_conj_right ((isSkewHermitian_iff_mem_matrixLieSubmodule Y).mpr hY) U, ?_⟩
    rw [hXY, Unitary.val_toUnits_apply, Matrix.mul_assoc, Matrix.mul_assoc,
      star_coe_mul_coe, Matrix.mul_one]

/-- The Riemannian gradient `energyGradient H ρ₀ U = [H, ψ] U` lies in $T_U\mathcal{U}(N)$
whenever `H` and `ρ₀` are Hermitian. -/
theorem isTangentAt_energyGradient {H ρ₀ : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (hρ : ρ₀.IsHermitian) (U : Matrix.unitaryGroup ι ℂ) :
    IsTangentAt U (energyGradient H ρ₀ U) :=
  (isTangentAt_iff_exists_skewHermitian U _).mpr ⟨commutator H (preparedDensity U ρ₀),
    isSkewHermitian_commutator_of_isHermitian hH (preparedDensity_isHermitian hρ U),
    energyGradient_def H ρ₀ U⟩

/-- Every tangent space $T_U \mathcal{U}(N)$ is closed under subtraction. -/
theorem isTangentAt_sub {U : Matrix.unitaryGroup ι ℂ} {X Y : Matrix ι ι ℂ}
    (hX : IsTangentAt U X) (hY : IsTangentAt U Y) : IsTangentAt U (X - Y) := by
  obtain ⟨W₁, hW₁, rfl⟩ := (isTangentAt_iff_exists_skewHermitian U X).mp hX
  obtain ⟨W₂, hW₂, rfl⟩ := (isTangentAt_iff_exists_skewHermitian U Y).mp hY
  exact (isTangentAt_iff_exists_skewHermitian U _).mpr
    ⟨W₁ - W₂, isSkewHermitian_sub hW₁ hW₂, (Matrix.sub_mul W₁ W₂ (U : Matrix ι ι ℂ)).symm⟩

end LieAlgebraAndTangentSpace

section RiemannianGradientAndSteepestDescent
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- At `W = 0`, `expUnitary 0 h0 = 1`. -/
@[simp] theorem expUnitary_zero (h0 : IsSkewHermitian (0 : Matrix ι ι ℂ)) :
    expUnitary (0 : Matrix ι ι ℂ) h0 = 1 :=
  Subtype.ext (by rw [coe_expUnitary, NormedSpace.exp_zero, OneMemClass.coe_one])

section GeodesicDerivative
open scoped Matrix.Norms.Operator
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

/-- Geodesic derivative of `energyCost` along $U(t) = e^{tW} U_0$ at $t = 0$
(Appendix A, Eqs. (529)--(540)). -/
theorem hasDerivAt_energyCost_expUnitary (H ρ₀ : Matrix ι ι ℂ) {W : Matrix ι ι ℂ}
    (hW : IsSkewHermitian W) (U₀ : Matrix.unitaryGroup ι ℂ) :
    HasDerivAt
      (fun t : ℝ ↦ energyCost H ρ₀ (expUnitary (t • W) (isSkewHermitian_real_smul hW t) * U₀))
      (Complex.re (Matrix.trace (H * commutator W (preparedDensity U₀ ρ₀)))) 0 := by
  set ψ₀ := preparedDensity U₀ ρ₀
  have hf : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • W)) W 0 := by
    simpa [zero_smul, NormedSpace.exp_zero, Matrix.one_mul] using
      hasDerivAt_exp_smul_const W (0 : ℝ)
  have hg : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • (-W))) (-W) 0 := by
    simpa [zero_smul, NormedSpace.exp_zero, Matrix.one_mul] using
      hasDerivAt_exp_smul_const (-W) (0 : ℝ)
  have hprod : HasDerivAt
      (fun t : ℝ ↦ NormedSpace.exp (t • W) * ψ₀ * NormedSpace.exp (t • (-W)))
      (commutator W ψ₀) 0 := by
    have h2 := (hf.mul_const ψ₀).mul hg
    simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul, Matrix.mul_one] at h2
    exact h2.congr_deriv (by rw [commutator_def, Matrix.mul_neg, sub_eq_add_neg])
  let trLM : Matrix ι ι ℂ →ₗ[ℝ] ℂ :=
    { toFun := Matrix.trace, map_add' := Matrix.trace_add
      map_smul' := fun r A ↦ by simp [Matrix.trace_smul] }
  let trCLM : Matrix ι ι ℂ →L[ℝ] ℂ := trLM.mkContinuous (Fintype.card ι : ℝ) fun A ↦ by
    calc ‖trLM A‖ = ‖∑ i : ι, A i i‖ := rfl
      _ ≤ ∑ i : ι, ‖A i i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : ι, ‖A‖ := Finset.sum_le_sum fun i _ ↦ Matrix.norm_apply_le_linfty_opNorm A i i
      _ = (Fintype.card ι : ℝ) * ‖A‖ := by simp [Finset.sum_const, nsmul_eq_mul]
  have hre : HasDerivAt
      (fun t : ℝ ↦
        Complex.re (Matrix.trace (H * (NormedSpace.exp (t • W) * ψ₀ *
          NormedSpace.exp (t • (-W))))))
      (Complex.re (Matrix.trace (H * commutator W ψ₀))) 0 :=
    (Complex.reCLM.comp trCLM).hasFDerivAt.comp_hasDerivAt 0 (hprod.const_mul H)
  refine hre.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
  have hmem : NormedSpace.exp (t • W) ∈ unitary (Matrix ι ι ℂ) :=
    NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
      ((isSkewHermitian_iff_mem_skewAdjoint _).mp (isSkewHermitian_real_smul hW t))
  have hstar : star (NormedSpace.exp (t • W)) = NormedSpace.exp (t • (-W)) :=
    (TauCeti.star_exp_eq_exp_neg_of_exp_mem_unitary hmem).trans (by rw [smul_neg])
  dsimp only
  rw [energyCost_def, preparedDensity_mul, preparedDensity_def, coe_expUnitary, ← hstar]
  rfl

/-- Difference-quotient limit $\lim_{t \to 0} \frac{E(e^{tW} U_0) - E(U_0)}{t} =
\mathrm{Re}\,\mathrm{Tr}(H [W, \psi_0])$ (Section 2.1, Eq. (125); Appendix A, Eq. (532)). -/
theorem tendsto_energyCost_slope_expUnitary (H ρ₀ : Matrix ι ι ℂ) {W : Matrix ι ι ℂ}
    (hW : IsSkewHermitian W) (U₀ : Matrix.unitaryGroup ι ℂ) :
    Tendsto
      (fun t : ℝ ↦
        (energyCost H ρ₀ (expUnitary (t • W) (isSkewHermitian_real_smul hW t) * U₀) -
          energyCost H ρ₀ U₀) / t)
      (𝓝[≠] 0)
      (𝓝 (Complex.re (Matrix.trace (H * commutator W (preparedDensity U₀ ρ₀))))) := by
  refine (hasDerivAt_energyCost_expUnitary H ρ₀ hW U₀).tendsto_slope_zero.congr fun t ↦ ?_
  simp only [zero_add, zero_smul, expUnitary_zero, one_mul, smul_eq_mul, inv_mul_eq_div]

end GeodesicDerivative

/-- Hilbert--Schmidt compatibility of `energyGradient` (Appendix A, Eqs. (542)--(554)):
$\langle \mathrm{grad}\,E(U_0), W U_0 \rangle_{\mathrm{HS}} =
\mathrm{Re}\,\mathrm{Tr}(H [W, \psi_0])$. -/
theorem hilbertSchmidtInner_energyGradient {H ρ₀ : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (hρ : ρ₀.IsHermitian) (W : Matrix ι ι ℂ) (U₀ : Matrix.unitaryGroup ι ℂ) :
    hilbertSchmidtInner (energyGradient H ρ₀ U₀) (W * (U₀ : Matrix ι ι ℂ)) =
      Complex.re (Matrix.trace (H * commutator W (preparedDensity U₀ ρ₀))) := by
  set ψ₀ := preparedDensity U₀ ρ₀
  have hψ : ψ₀.IsHermitian := preparedDensity_isHermitian hρ U₀
  rw [hilbertSchmidtInner_def, energyGradient_def]
  congr 1
  have hskew : (commutator H ψ₀)ᴴ = commutator ψ₀ H := by
    rw [commutator_def, commutator_def, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, hH.eq, hψ.eq]
  rw [Matrix.conjTranspose_mul, hskew,
    Matrix.trace_mul_comm ((U₀ : Matrix ι ι ℂ)ᴴ * commutator ψ₀ H),
    Matrix.mul_assoc W (U₀ : Matrix ι ι ℂ), ← Matrix.mul_assoc (U₀ : Matrix ι ι ℂ),
    ← Matrix.star_eq_conjTranspose (U₀ : Matrix ι ι ℂ), coe_mul_star_coe, Matrix.one_mul,
    ← trace_mul_commutator]

/-- Uniqueness of the Riemannian gradient `energyGradient` in $T_{U_0}\mathcal{U}(N)$
(Section 2.1, Eq. (118)). -/
theorem eq_energyGradient_of_forall_hilbertSchmidtInner {H ρ₀ G : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (hρ : ρ₀.IsHermitian) (U₀ : Matrix.unitaryGroup ι ℂ)
    (hG : IsTangentAt U₀ G)
    (hcompat : ∀ W, IsSkewHermitian W →
      hilbertSchmidtInner G (W * (U₀ : Matrix ι ι ℂ)) =
        Complex.re (Matrix.trace (H * commutator W (preparedDensity U₀ ρ₀)))) :
    G = energyGradient H ρ₀ U₀ := by
  obtain ⟨W, hW, hWU⟩ := (isTangentAt_iff_exists_skewHermitian U₀ _).mp
    (isTangentAt_sub hG (isTangentAt_energyGradient hH hρ U₀))
  have hnorm : hilbertSchmidtNormSq (G - energyGradient H ρ₀ U₀) = 0 := by
    rw [hilbertSchmidtNormSq_def]
    conv_rhs =>
      rw [← sub_self
        (Complex.re (Matrix.trace (H * commutator W (preparedDensity U₀ ρ₀))))]
    conv_lhs => arg 2; rw [hWU]
    rw [hilbertSchmidtInner_sub_left, hcompat W hW, hilbertSchmidtInner_energyGradient hH hρ W U₀]
  exact sub_eq_zero.mp ((hilbertSchmidtNormSq_eq_zero_iff _).mp hnorm)

/-- Steepest-descent directional derivative along $W = -[H, \psi_0]$ equals
$-\|[H, \psi_0]\|_{\mathrm{HS}}^2$ (Section 2.1, Eq. (129)). -/
theorem hasDerivAt_energyCost_neg_commutator {H ρ₀ : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (hρ : ρ₀.IsHermitian) (U₀ : Matrix.unitaryGroup ι ℂ) :
    let W := -commutator H (preparedDensity U₀ ρ₀)
    have hW : IsSkewHermitian W :=
      isSkewHermitian_neg (isSkewHermitian_commutator_of_isHermitian hH
        (preparedDensity_isHermitian hρ U₀))
    HasDerivAt
      (fun t : ℝ ↦ energyCost H ρ₀ (expUnitary (t • W) (isSkewHermitian_real_smul hW t) * U₀))
      (-hilbertSchmidtNormSq (commutator H (preparedDensity U₀ ρ₀))) 0 := by
  intro W hW
  refine (hasDerivAt_energyCost_expUnitary H ρ₀ hW U₀).congr_deriv ?_
  rw [← hilbertSchmidtInner_energyGradient hH hρ W U₀, energyGradient_def]
  dsimp only [W]
  rw [Matrix.neg_mul, hilbertSchmidtInner_neg_right, ← hilbertSchmidtNormSq_def,
    hilbertSchmidtNormSq_mul_right]

/-- Non-positivity of the steepest-descent directional derivative (Section 2.1, Eq. (129)). -/
theorem steepest_descent_nonpos {H ρ₀ : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (hρ : ρ₀.IsHermitian) (U₀ : Matrix.unitaryGroup ι ℂ) :
    let W := -commutator H (preparedDensity U₀ ρ₀)
    have hW : IsSkewHermitian W :=
      isSkewHermitian_neg (isSkewHermitian_commutator_of_isHermitian hH
        (preparedDensity_isHermitian hρ U₀))
    deriv (fun t : ℝ ↦ energyCost H ρ₀ (expUnitary (t • W) (isSkewHermitian_real_smul hW t) * U₀))
        0 ≤ 0 := by
  intro W hW
  rw [(hasDerivAt_energyCost_neg_commutator hH hρ U₀).deriv]
  exact neg_nonpos.mpr (hilbertSchmidtNormSq_nonneg _)

end RiemannianGradientAndSteepestDescent

section ParallelTransportAndCGD
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Parallel transport of $W U_0 \in T_{U_0}\mathcal{U}(N)$ along the geodesic
$t \mapsto e^{tW} U_0$ equals $W (e^{tW} U_0)$ (Section 2.3, Eqs. (228)--(229)). -/
theorem parallelTransport_eq {W : Matrix ι ι ℂ} (hW : IsSkewHermitian W)
    (U₀ : Matrix.unitaryGroup ι ℂ) (t : ℝ) :
    (W * (U₀ : Matrix ι ι ℂ)) * star (U₀ : Matrix ι ι ℂ) *
        (expUnitary (t • W) (isSkewHermitian_real_smul hW t) : Matrix ι ι ℂ) *
        (U₀ : Matrix ι ι ℂ) =
      W * ((expUnitary (t • W) (isSkewHermitian_real_smul hW t) * U₀ :
        Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) := by
  rw [Matrix.UnitaryGroup.mul_val]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (U₀ : Matrix ι ι ℂ), coe_mul_star_coe, Matrix.one_mul]

/-- Right multiplication by $U_0^\dagger U_1$ maps $W U_0 \in T_{U_0}\mathcal{U}(N)$ to
$W U_1 \in T_{U_1}\mathcal{U}(N)$ (Section 2.3, Eq. (231)). -/
theorem parallelTransport_mul_eq (W : Matrix ι ι ℂ) (U₀ U₁ : Matrix.unitaryGroup ι ℂ) :
    (W * (U₀ : Matrix ι ι ℂ)) * (star (U₀ : Matrix ι ι ℂ) * (U₁ : Matrix ι ι ℂ)) =
      W * (U₁ : Matrix ι ι ℂ) := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (U₀ : Matrix ι ι ℂ), coe_mul_star_coe, Matrix.one_mul]

/-- Every CGD Lie-algebra search direction `cgdDir H ρ₀ U γ k` is skew-Hermitian. -/
theorem cgdDir_isSkewHermitian {H ρ₀ : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (hρ : ρ₀.IsHermitian) (U : ℕ → Matrix.unitaryGroup ι ℂ) (γ : ℕ → ℝ) (k : ℕ) :
    IsSkewHermitian (cgdDir H ρ₀ U γ k) := by
  induction k with
  | zero =>
    rw [cgdDir_zero]
    exact isSkewHermitian_neg
      (isSkewHermitian_commutator_of_isHermitian hH (preparedDensity_isHermitian hρ (U 0)))
  | succ k ih =>
    rw [cgdDir_succ]
    exact isSkewHermitian_add (isSkewHermitian_neg
      (isSkewHermitian_commutator_of_isHermitian hH (preparedDensity_isHermitian hρ (U (k + 1)))))
      (isSkewHermitian_ofReal_smul ih (γ (k + 1)))

/-- Tangent-space recursion for the CGD direction (Section 2.3, Eqs. (233)--(238)):
$W_{k+1} U_{k+1} = -\mathrm{grad}\,E(U_{k+1}) + \gamma_{k+1} W_k U_{k+1}$. -/
theorem cgdDir_mul_eq_tangent_recursion (H ρ₀ : Matrix ι ι ℂ)
    (U : ℕ → Matrix.unitaryGroup ι ℂ) (γ : ℕ → ℝ) (k : ℕ) :
    cgdDir H ρ₀ U γ (k + 1) * (U (k + 1) : Matrix ι ι ℂ) =
      -energyGradient H ρ₀ (U (k + 1)) +
        (γ (k + 1) : ℂ) • (cgdDir H ρ₀ U γ k * (U (k + 1) : Matrix ι ι ℂ)) := by
  rw [cgdDir_succ, Matrix.add_mul, Matrix.neg_mul, Matrix.smul_mul, energyGradient_def]

/-- Every lifted CGD search vector $W_k U_k$ belongs to $T_{U_k}\mathcal{U}(N)$. -/
theorem isTangentAt_cgdDir_mul {H ρ₀ : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (hρ : ρ₀.IsHermitian) (U : ℕ → Matrix.unitaryGroup ι ℂ) (γ : ℕ → ℝ) (k : ℕ) :
    IsTangentAt (U k) (cgdDir H ρ₀ U γ k * (U k : Matrix ι ι ℂ)) :=
  (isTangentAt_iff_exists_skewHermitian (U k) _).mpr
    ⟨cgdDir H ρ₀ U γ k, cgdDir_isSkewHermitian hH hρ U γ k, rfl⟩

/-- Exponential retraction $R_{U_0}(\mu \widetilde{W}) = \exp(\mu \widetilde{W} U_0^\dagger) U_0$
coincides with $e^{\mu W} U_0$ when $\widetilde{W} = W U_0$ (Section 2.3, Eq. (219)). -/
theorem retraction_eq_exp_mul {W : Matrix ι ι ℂ} (hW : IsSkewHermitian W)
    (U₀ : Matrix.unitaryGroup ι ℂ) (μ : ℝ) :
    have hWU : IsSkewHermitian ((W * (U₀ : Matrix ι ι ℂ)) * star (U₀ : Matrix ι ι ℂ)) := by
      rwa [Matrix.mul_assoc, coe_mul_star_coe, Matrix.mul_one]
    expUnitary (μ • ((W * (U₀ : Matrix ι ι ℂ)) * star (U₀ : Matrix ι ι ℂ)))
        (isSkewHermitian_real_smul hWU μ) * U₀ =
      expUnitary (μ • W) (isSkewHermitian_real_smul hW μ) * U₀ := by
  apply Subtype.ext
  simp [coe_expUnitary, Matrix.mul_assoc]

section GeodesicExactLineSearch
open scoped Matrix.Norms.Operator
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

/-- Derivative of `energyCost` along the geodesic $t \mapsto e^{tW} U_0$ at any `μ : ℝ` equals
$\langle \mathrm{grad}\,E(U(\mu)), W U(\mu) \rangle_{\mathrm{HS}}$. -/
theorem hasDerivAt_energyCost_expUnitary_at {H ρ₀ : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (hρ : ρ₀.IsHermitian) {W : Matrix ι ι ℂ} (hW : IsSkewHermitian W)
    (U₀ : Matrix.unitaryGroup ι ℂ) (μ : ℝ) :
    let U₁ := expUnitary (μ • W) (isSkewHermitian_real_smul hW μ) * U₀
    HasDerivAt
      (fun t : ℝ ↦ energyCost H ρ₀ (expUnitary (t • W) (isSkewHermitian_real_smul hW t) * U₀))
      (hilbertSchmidtInner (energyGradient H ρ₀ U₁) (W * (U₁ : Matrix ι ι ℂ))) μ := by
  intro U₁
  let f : ℝ → ℝ := fun s ↦
    energyCost H ρ₀ (expUnitary (s • W) (isSkewHermitian_real_smul hW s) * U₁)
  have hf0 : HasDerivAt f
      (hilbertSchmidtInner (energyGradient H ρ₀ U₁) (W * (U₁ : Matrix ι ι ℂ))) (μ - μ) := by
    rw [sub_self, hilbertSchmidtInner_energyGradient hH hρ W U₁]
    exact hasDerivAt_energyCost_expUnitary H ρ₀ hW U₁
  have hshift : HasDerivAt (fun t : ℝ ↦ t - μ) 1 μ := by
    simpa using (hasDerivAt_id μ).sub_const μ
  have hcomp := HasDerivAt.comp (h := fun t : ℝ ↦ t - μ) μ hf0 hshift
  rw [mul_one] at hcomp
  refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only [Function.comp_def, U₁]
  congr 1
  rw [← mul_assoc]
  congr 1
  apply Subtype.ext
  rw [Matrix.UnitaryGroup.mul_val, coe_expUnitary, coe_expUnitary, coe_expUnitary]
  have hcomm : Commute ((t - μ) • W) (μ • W) := ((Commute.refl W).smul_left _).smul_right _
  rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul, sub_add_cancel]

/-- **Exact geodesic line-search orthogonality** (Section 1, Fig. 1): if `μ` locally minimizes
$t \mapsto E(e^{tW} U_0)$, then $-\mathrm{grad}\,E(U(\mu))$ is Hilbert--Schmidt orthogonal to
the parallel-transported direction $\Gamma_0^\mu(W U_0) = W U(\mu)$. -/
theorem hilbertSchmidtInner_neg_energyGradient_parallelTransport_eq_zero_of_isLocalMin
    {H ρ₀ : Matrix ι ι ℂ} (hH : H.IsHermitian) (hρ : ρ₀.IsHermitian) {W : Matrix ι ι ℂ}
    (hW : IsSkewHermitian W) (U₀ : Matrix.unitaryGroup ι ℂ) {μ : ℝ}
    (hmin : IsLocalMin
      (fun t : ℝ ↦ energyCost H ρ₀ (expUnitary (t • W) (isSkewHermitian_real_smul hW t) * U₀))
      μ) :
    let U₁ := expUnitary (μ • W) (isSkewHermitian_real_smul hW μ) * U₀
    hilbertSchmidtInner (-energyGradient H ρ₀ U₁) (W * (U₁ : Matrix ι ι ℂ)) = 0 := by
  intro U₁
  have hderiv := (hasDerivAt_energyCost_expUnitary_at hH hρ hW U₀ μ).deriv
  have hzero : deriv
      (fun t : ℝ ↦ energyCost H ρ₀ (expUnitary (t • W) (isSkewHermitian_real_smul hW t) * U₀))
      μ = 0 := hmin.deriv_eq_zero
  rw [hderiv] at hzero
  rw [hilbertSchmidtInner_neg_left, hzero, neg_zero]

end GeodesicExactLineSearch

end ParallelTransportAndCGD

section VariationalBoundAndITE

section DotHelpers
variable {ι : Type*} [Fintype ι]

private lemma dotProduct_self_re_eq_sum_normSq (c : ι → ℂ) :
    Complex.re (star c ⬝ᵥ c) = ∑ i : ι, Complex.normSq (c i) := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  ring

private lemma dotProduct_self_im_eq_zero (v : ι → ℂ) : Complex.im (star v ⬝ᵥ v) = 0 := by
  simp only [dotProduct, Pi.star_apply, Complex.im_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

private lemma dotProduct_self_re_pos_of_ne_zero {v : ι → ℂ} (hv : v ≠ 0) :
    0 < Complex.re (star v ⬝ᵥ v) := by
  rw [dotProduct_self_re_eq_sum_normSq]
  have hne : ∃ i : ι, v i ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
  obtain ⟨i₀, hi₀⟩ := hne
  exact Finset.sum_pos' (fun i _ ↦ Complex.normSq_nonneg (v i))
    ⟨i₀, Finset.mem_univ i₀, Complex.normSq_pos.mpr hi₀⟩

private lemma dotProduct_smul_left (c : ℂ) (φ ψ : ι → ℂ) :
    star (c • φ) ⬝ᵥ ψ = star c * (star φ ⬝ᵥ ψ) := by
  simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

private lemma dotProduct_smul_right (c : ℂ) (φ ψ : ι → ℂ) :
    star φ ⬝ᵥ (c • ψ) = c * (star φ ⬝ᵥ ψ) := by
  simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

private lemma dotProduct_real_smul_left (r : ℝ) (φ ψ : ι → ℂ) :
    star (r • φ) ⬝ᵥ ψ = (r : ℂ) * (star φ ⬝ᵥ ψ) := by
  rw [← Complex.coe_smul, dotProduct_smul_left, Complex.star_def, Complex.conj_ofReal]

private lemma dotProduct_real_smul_right (r : ℝ) (φ ψ : ι → ℂ) :
    star φ ⬝ᵥ (r • ψ) = (r : ℂ) * (star φ ⬝ᵥ ψ) := by
  rw [← Complex.coe_smul, dotProduct_smul_right]

private lemma dotProduct_mulVec_unitary [DecidableEq ι] (U : Matrix.unitaryGroup ι ℂ)
    (φ ψ : ι → ℂ) :
    star ((U : Matrix ι ι ℂ) *ᵥ φ) ⬝ᵥ ((U : Matrix ι ι ℂ) *ᵥ ψ) = star φ ⬝ᵥ ψ := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    ← Matrix.star_eq_conjTranspose, star_coe_mul_coe, Matrix.vecMul_one]

private lemma dotProduct_mulVec_star_unitary [DecidableEq ι] (U : Matrix.unitaryGroup ι ℂ)
    (φ ψ : ι → ℂ) :
    star (star (U : Matrix ι ι ℂ) *ᵥ φ) ⬝ᵥ (star (U : Matrix ι ι ℂ) *ᵥ ψ) = star φ ⬝ᵥ ψ := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    ← Matrix.star_eq_conjTranspose, star_star, coe_mul_star_coe, Matrix.vecMul_one]

end DotHelpers

section StateAndVariational
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Unitary operators preserve complex inner products of state vectors. -/
theorem preparedState_dotProduct_preparedState (U : Matrix.unitaryGroup ι ℂ) (φ ψ : ι → ℂ) :
    star (preparedState U φ) ⬝ᵥ preparedState U ψ = star φ ⬝ᵥ ψ := by
  rw [preparedState_def, preparedState_def, dotProduct_mulVec_unitary]

/-- Any unitary `U` preserves the squared norm of `ψ₀`. -/
theorem preparedState_norm_sq (U : Matrix.unitaryGroup ι ℂ) {ψ₀ : ι → ℂ}
    (hψ : star ψ₀ ⬝ᵥ ψ₀ = 1) :
    star (preparedState U ψ₀) ⬝ᵥ preparedState U ψ₀ = 1 := by
  rw [preparedState_dotProduct_preparedState, hψ]

/-- **Variational ground-state lower bound**: for Hermitian `H` on a nonempty finite space, unit
state `ψ₀`, and unitary `U`, `groundStateEnergy H hH ≤ energyCost H (pureDensity ψ₀) U`. -/
theorem groundStateEnergy_le_energyCost_pureDensity [Nonempty ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) {ψ₀ : ι → ℂ} (hψ : star ψ₀ ⬝ᵥ ψ₀ = 1)
    (U : Matrix.unitaryGroup ι ℂ) :
    groundStateEnergy H hH ≤ energyCost H (pureDensity ψ₀) U := by
  rw [energyCost_pureDensity]
  set ψ := preparedState U ψ₀
  set V : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  set c : ι → ℂ := star V *ᵥ ψ
  have hc_norm : ∑ i : ι, Complex.normSq (c i) = 1 := by
    rw [← dotProduct_self_re_eq_sum_normSq,
      dotProduct_mulVec_star_unitary hH.eigenvectorUnitary ψ ψ,
      preparedState_norm_sq U hψ, Complex.one_re]
  have hspec : H = V * Matrix.diagonal ((RCLike.ofReal : ℝ → ℂ) ∘ hH.eigenvalues) * star V := by
    simpa [V, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
  have hexp : star ψ ⬝ᵥ (H *ᵥ ψ) = ∑ i : ι, (hH.eigenvalues i : ℂ) * (star (c i) * c i) := by
    conv_lhs => rw [hspec]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have h1 : star ψ ⬝ᵥ (V *ᵥ (Matrix.diagonal ((RCLike.ofReal : ℝ → ℂ) ∘ hH.eigenvalues) *ᵥ c)) =
        star c ⬝ᵥ (Matrix.diagonal ((RCLike.ofReal : ℝ → ℂ) ∘ hH.eigenvalues) *ᵥ c) := by
      rw [Matrix.dotProduct_mulVec]
      congr 1; dsimp only [c]
      rw [Matrix.star_mulVec, ← Matrix.star_eq_conjTranspose, star_star]
    rw [h1]
    simp only [dotProduct, Pi.star_apply, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change star (c i) * ((hH.eigenvalues i : ℂ) * c i) =
      (hH.eigenvalues i : ℂ) * (star (c i) * c i)
    ring
  rw [hexp, Complex.re_sum]
  have hre : ∀ i : ι,
      Complex.re ((hH.eigenvalues i : ℂ) * (star (c i) * c i)) =
        hH.eigenvalues i * Complex.normSq (c i) := fun i ↦ by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    congr 1
    rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
    ring
  simp_rw [hre]
  calc groundStateEnergy H hH
      = groundStateEnergy H hH * ∑ i : ι, Complex.normSq (c i) := by rw [hc_norm, mul_one]
    _ = ∑ i : ι, groundStateEnergy H hH * Complex.normSq (c i) := Finset.mul_sum ..
    _ ≤ ∑ i : ι, hH.eigenvalues i * Complex.normSq (c i) := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (groundStateEnergy_le_eigenvalue H hH i)
          (Complex.normSq_nonneg _)

end StateAndVariational

section ExcessEnergyMetrics

/-- Initial normalized excess energy $r_0 = 1$ whenever $E_0 \neq \lambda_0$ (Eq. (389)). -/
theorem normExcessEnergy_init {E₀ lam₀ : ℝ} (h : E₀ ≠ lam₀) :
    normExcessEnergy E₀ E₀ lam₀ = 1 := by
  rw [normExcessEnergy_def, div_self (sub_ne_zero.mpr h)]

/-- Normalized excess energy vanishes at the ground-state energy $E = \lambda_0$ (Eq. (389)). -/
theorem normExcessEnergy_ground (E₀ lam₀ : ℝ) : normExcessEnergy lam₀ E₀ lam₀ = 0 := by
  rw [normExcessEnergy_def, sub_self, zero_div]

/-- Percentage of excess energy removed equals $100$ at $E = \lambda_0$. -/
theorem excessEnergyRemovedPct_ground (E₀ lam₀ : ℝ) :
    excessEnergyRemovedPct lam₀ E₀ lam₀ = 100 := by
  rw [excessEnergyRemovedPct_def, normExcessEnergy_ground, sub_zero, mul_one]

/-- Percentage of excess energy removed vanishes initially when $E_0 \neq \lambda_0$. -/
theorem excessEnergyRemovedPct_init {E₀ lam₀ : ℝ} (h : E₀ ≠ lam₀) :
    excessEnergyRemovedPct E₀ E₀ lam₀ = 0 := by
  rw [excessEnergyRemovedPct_def, normExcessEnergy_init h, sub_self, mul_zero]

/-- Excess-energy reduction advantage in terms of normalized excess energies (Eq. (391)). -/
theorem excessEnergyAdvantagePct_eq (eQCGD eDB E₀ lam₀ : ℝ) :
    excessEnergyAdvantagePct eQCGD eDB E₀ lam₀ =
      100 * (normExcessEnergy eDB E₀ lam₀ - normExcessEnergy eQCGD E₀ lam₀) := by
  rw [excessEnergyAdvantagePct_def, excessEnergyRemovedPct_def, excessEnergyRemovedPct_def]; ring

/-- Excess-energy reduction advantage expressed directly as $100 (E^{\mathrm{DB}} -
E^{\mathrm{QCGD}}) / (E_0 - \lambda_0)$. -/
theorem excessEnergyAdvantagePct_eq_div (eQCGD eDB E₀ lam₀ : ℝ) :
    excessEnergyAdvantagePct eQCGD eDB E₀ lam₀ = 100 * ((eDB - eQCGD) / (E₀ - lam₀)) := by
  rw [excessEnergyAdvantagePct_eq, normExcessEnergy_def, normExcessEnergy_def]; ring

end ExcessEnergyMetrics

section ImaginaryTimeEvolution
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Normalized imaginary-time evolved state
$|\Psi(\tau)\rangle = \frac{e^{-\tau H} |\Psi_0\rangle}{\|e^{-\tau H} |\Psi_0\rangle\|}$
(Section 2.2, Eq. (152)). -/
noncomputable def iteNormalizedState (H : Matrix ι ι ℂ) (τ : ℝ) (ψ₀ : ι → ℂ) : ι → ℂ :=
  let v := NormedSpace.exp ((-τ : ℂ) • H) *ᵥ ψ₀
  (1 / Real.sqrt (Complex.re (star v ⬝ᵥ v))) • v

/-- Unfolding definition of `iteNormalizedState`. -/
theorem iteNormalizedState_def (H : Matrix ι ι ℂ) (τ : ℝ) (ψ₀ : ι → ℂ) :
    iteNormalizedState H τ ψ₀ =
      (1 / Real.sqrt (Complex.re
        (star (NormedSpace.exp ((-τ : ℂ) • H) *ᵥ ψ₀) ⬝ᵥ
          (NormedSpace.exp ((-τ : ℂ) • H) *ᵥ ψ₀)))) •
        (NormedSpace.exp ((-τ : ℂ) • H) *ᵥ ψ₀) := by rfl

/-- For any nonzero initial state `ψ₀ ≠ 0`, `iteNormalizedState H τ ψ₀` is a unit vector. -/
theorem iteNormalizedState_norm_sq (H : Matrix ι ι ℂ) (τ : ℝ) {ψ₀ : ι → ℂ} (hψ : ψ₀ ≠ 0) :
    star (iteNormalizedState H τ ψ₀) ⬝ᵥ iteNormalizedState H τ ψ₀ = 1 := by
  rw [iteNormalizedState_def]
  set v := NormedSpace.exp ((-τ : ℂ) • H) *ᵥ ψ₀
  have hv : v ≠ 0 := by
    intro hv0
    have hmul : NormedSpace.exp (-((-τ : ℂ) • H)) *ᵥ v = ψ₀ := by
      dsimp only [v]; rw [Matrix.mulVec_mulVec, Matrix.exp_neg_mul_exp, Matrix.one_mulVec]
    rw [hv0, Matrix.mulVec_zero] at hmul; exact hψ hmul.symm
  have hre : 0 < Complex.re (star v ⬝ᵥ v) := dotProduct_self_re_pos_of_ne_zero hv
  have hdot : star v ⬝ᵥ v = (Complex.re (star v ⬝ᵥ v) : ℂ) :=
    Complex.ext rfl (dotProduct_self_im_eq_zero v)
  set r : ℝ := 1 / Real.sqrt (Complex.re (star v ⬝ᵥ v))
  rw [dotProduct_real_smul_right, dotProduct_real_smul_left, ← mul_assoc,
    ← Complex.ofReal_mul, hdot, ← Complex.ofReal_mul]
  have hr : r * r * Complex.re (star v ⬝ᵥ v) = 1 := by
    dsimp only [r]
    rw [one_div_mul_one_div, Real.mul_self_sqrt hre.le, one_div, inv_mul_cancel₀ hre.ne']
  rw [hr, Complex.ofReal_one]

private lemma exp_neg_smul_isHermitian (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (τ : ℝ) :
    NormedSpace.exp ((-τ : ℂ) • H) =
      (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
        Matrix.diagonal (fun j ↦ (Real.exp (-τ * hH.eigenvalues j) : ℂ)) *
        star (hH.eigenvectorUnitary : Matrix ι ι ℂ) := by
  set V : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hspec : H = V * Matrix.diagonal ((RCLike.ofReal : ℝ → ℂ) ∘ hH.eigenvalues) * star V := by
    simpa [V, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
  have hunit : IsUnit V :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.UnitaryGroup.det_isUnit hH.eigenvectorUnitary)
  have hinv : V⁻¹ = star V := Matrix.inv_eq_left_inv (star_coe_mul_coe hH.eigenvectorUnitary)
  have hsmul : (-τ : ℂ) • H =
      V * Matrix.diagonal (fun j ↦ ((-τ * hH.eigenvalues j : ℝ) : ℂ)) * V⁻¹ := by
    conv_lhs => rw [hspec]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, hinv]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp [smul_eq_mul]
    · simp [hij]
  rw [hsmul, Matrix.exp_conj V _ hunit, Matrix.exp_diagonal, hinv]
  refine congrArg (fun D ↦ V * Matrix.diagonal D * star V) (funext fun j ↦ ?_)
  rw [Pi.exp_def, ← Complex.exp_eq_exp_ℂ]; exact (Complex.ofReal_exp _).symm

/-- **ITE convergence under a strict spectral gap** (Section 2.2, Eqs. (152)--(154)):
if `i₀` is the unique minimizer of `hH.eigenvalues` and `gs` is a unit scalar multiple of the
`i₀`-th eigenbasis vector having nonzero overlap with `ψ₀`, then
`stateFidelity gs (iteNormalizedState H τ ψ₀) → 1` as `τ → ∞`. -/
theorem tendsto_stateFidelity_iteNormalizedState_of_spectralGap [Nonempty ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {i₀ : ι}
    (hgap : ∀ j : ι, j ≠ i₀ → groundStateEnergy H hH < hH.eigenvalues j)
    {gs ψ₀ : ι → ℂ} {ω : ℂ} (hω : ‖ω‖ = 1)
    (hgs : gs = ω • ((hH.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ Pi.single i₀ 1))
    (hoverlap : star gs ⬝ᵥ ψ₀ ≠ 0) :
    Tendsto (fun τ : ℝ ↦ stateFidelity gs (iteNormalizedState H τ ψ₀)) atTop (𝓝 1) := by
  set V : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  set lam₀ : ℝ := groundStateEnergy H hH
  have hlam₀ : hH.eigenvalues i₀ = lam₀ := by
    refine le_antisymm ?_ (groundStateEnergy_le_eigenvalue H hH i₀)
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hH.eigenvalues
    by_cases hij : j₀ = i₀
    · rw [← hij, ← hj₀]; exact le_of_eq (groundStateEnergy_def H hH).symm
    · exact absurd (by simpa [lam₀, groundStateEnergy_def, hj₀] using hgap j₀ hij)
        (lt_irrefl (hH.eigenvalues j₀))
  set c : ι → ℂ := star V *ᵥ ψ₀
  have hc0 : c i₀ ≠ 0 := by
    have hdot : star gs ⬝ᵥ ψ₀ = star ω * c i₀ := by
      rw [hgs, dotProduct_smul_left, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
        ← Matrix.star_eq_conjTranspose]
      simp [c, dotProduct, Pi.single_apply]
    rw [hdot] at hoverlap; exact right_ne_zero_of_mul hoverlap
  have hc0_sq_pos : 0 < Complex.normSq (c i₀) := Complex.normSq_pos.mpr hc0
  have heq : ∀ τ : ℝ, stateFidelity gs (iteNormalizedState H τ ψ₀) = Complex.normSq (c i₀) /
      ∑ j : ι, Real.exp (-2 * τ * (hH.eigenvalues j - lam₀)) * Complex.normSq (c j) := by
    intro τ
    set v : ι → ℂ := NormedSpace.exp ((-τ : ℂ) • H) *ᵥ ψ₀
    let d : ι → ℝ := fun j ↦ Real.exp (-τ * hH.eigenvalues j)
    have hv_eq : v = V *ᵥ (Matrix.diagonal (fun j ↦ (d j : ℂ)) *ᵥ c) := by
      dsimp only [v, c, d]
      rw [exp_neg_smul_isHermitian H hH τ, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec]
    have hnorm_v : Complex.re (star v ⬝ᵥ v) =
        ∑ j : ι, Real.exp (-2 * τ * hH.eigenvalues j) * Complex.normSq (c j) := by
      rw [hv_eq, dotProduct_mulVec_unitary, dotProduct_self_re_eq_sum_normSq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mulVec_diagonal, Complex.normSq_mul, Complex.normSq_ofReal, ← sq,
        ← Real.exp_nat_mul]
      congr 2; ring
    have hnorm_v_pos : 0 < Complex.re (star v ⬝ᵥ v) := by
      rw [hnorm_v]
      exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (Real.exp_pos _).le (Complex.normSq_nonneg _))
        ⟨i₀, Finset.mem_univ i₀, mul_pos (Real.exp_pos _) hc0_sq_pos⟩
    have hgs_v : ‖star gs ⬝ᵥ v‖ ^ 2 = Real.exp (-2 * τ * lam₀) * Complex.normSq (c i₀) := by
      have hdot_gv : star gs ⬝ᵥ v = star ω * ((d i₀ : ℂ) * c i₀) := by
        rw [hgs, hv_eq, dotProduct_smul_left, dotProduct_mulVec_unitary]
        refine congrArg (star ω * ·) ?_
        simp [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply]
      rw [hdot_gv, norm_mul, norm_mul, norm_star, hω, one_mul, mul_pow, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Complex.sq_norm]
      congr 1; rw [← Real.exp_nat_mul, hlam₀]; congr 1; ring
    rw [stateFidelity_def, iteNormalizedState_def]
    change ‖star gs ⬝ᵥ ((1 / Real.sqrt (Complex.re (star v ⬝ᵥ v))) • v)‖ ^ 2 = _
    rw [dotProduct_real_smul_right, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, one_div, inv_pow, Real.sq_sqrt hnorm_v_pos.le, hgs_v, inv_mul_eq_div, hnorm_v]
    have hsum_eq :
        (∑ j : ι, Real.exp (-2 * τ * hH.eigenvalues j) * Complex.normSq (c j)) /
            Real.exp (-2 * τ * lam₀) =
          ∑ j : ι, Real.exp (-2 * τ * (hH.eigenvalues j - lam₀)) * Complex.normSq (c j) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_div_right_comm, ← Real.exp_sub]; congr 2; ring
    rw [← hsum_eq, div_div_eq_mul_div, mul_comm]
  simp_rw [heq]
  have hterm : ∀ j : ι,
      Tendsto (fun τ : ℝ ↦ Real.exp (-2 * τ * (hH.eigenvalues j - lam₀)) * Complex.normSq (c j))
        atTop (𝓝 (if j = i₀ then Complex.normSq (c i₀) else 0)) := by
    intro j
    by_cases hj : j = i₀
    · subst hj; simp [hlam₀]
    · have hgap_j : 0 < hH.eigenvalues j - lam₀ := sub_pos.mpr (hgap j hj)
      have hmul := Tendsto.const_mul_atTop_of_neg (r := -2 * (hH.eigenvalues j - lam₀))
        (by linarith) tendsto_id
      have hexp0 : Tendsto (fun τ : ℝ ↦ Real.exp (-2 * τ * (hH.eigenvalues j - lam₀)))
          atTop (𝓝 0) :=
        (Real.tendsto_exp_atBot.comp hmul).congr fun τ ↦ by dsimp; congr 1; ring
      simpa [hj] using hexp0.mul_const (Complex.normSq (c j))
  have hsum_tendsto :
      Tendsto (fun τ : ℝ ↦
          ∑ j : ι, Real.exp (-2 * τ * (hH.eigenvalues j - lam₀)) * Complex.normSq (c j))
        atTop (𝓝 (Complex.normSq (c i₀))) := by
    simpa using tendsto_finsetSum Finset.univ fun j _ ↦ hterm j
  have hdiv := (tendsto_const_nhds (x := Complex.normSq (c i₀))).div hsum_tendsto hc0_sq_pos.ne'
  rw [div_self hc0_sq_pos.ne'] at hdiv; exact hdiv

/-- **Convergence of imaginary-time evolution (ITE)** (Section 2.2, Eqs. (152)--(154)):
when `gs` is a non-degenerate ground state of `H` with nonzero overlap `star gs ⬝ᵥ ψ₀ ≠ 0`,
`stateFidelity gs (iteNormalizedState H τ ψ₀) → 1` as `τ → ∞`. -/
theorem tendsto_stateFidelity_iteNormalizedState [Nonempty ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) {gs ψ₀ : ι → ℂ} (hgs_norm : star gs ⬝ᵥ gs = 1)
    (hgs_eig : H *ᵥ gs = (groundStateEnergy H hH : ℂ) • gs)
    (hgs_nondeg : ∀ ψ : ι → ℂ,
      H *ᵥ ψ = (groundStateEnergy H hH : ℂ) • ψ → star gs ⬝ᵥ ψ = 0 → ψ = 0)
    (hoverlap : star gs ⬝ᵥ ψ₀ ≠ 0) :
    Tendsto (fun τ : ℝ ↦ stateFidelity gs (iteNormalizedState H τ ψ₀)) atTop (𝓝 1) := by
  set V : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  let u : ι → (ι → ℂ) := fun j ↦ V *ᵥ Pi.single j 1
  have hu_eig : ∀ j : ι, H *ᵥ u j = (hH.eigenvalues j : ℂ) • u j := by
    intro j
    have hspec :
        H = V * Matrix.diagonal ((RCLike.ofReal : ℝ → ℂ) ∘ hH.eigenvalues) * star V := by
      simpa [V, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
    dsimp only [u]; conv_lhs => rw [hspec]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hstarV : star V *ᵥ (V *ᵥ Pi.single j 1) = Pi.single j 1 := by
      rw [Matrix.mulVec_mulVec, star_coe_mul_coe, Matrix.one_mulVec]
    have hdiag :
        Matrix.diagonal ((RCLike.ofReal : ℝ → ℂ) ∘ hH.eigenvalues) *ᵥ Pi.single j (1 : ℂ) =
          (hH.eigenvalues j : ℂ) • Pi.single j (1 : ℂ) := by
      ext k; by_cases hk : k = j <;> simp [Matrix.mulVec_diagonal, hk]
    rw [hstarV, hdiag, Matrix.mulVec_smul]
  have hu_orth : ∀ j k : ι, star (u j) ⬝ᵥ u k = if j = k then 1 else 0 := by
    intro j k; dsimp only [u]; rw [dotProduct_mulVec_unitary]
    by_cases hjk : j = k
    · subst hjk; simp [dotProduct, Pi.single_apply]
    · simp [dotProduct, Pi.single_apply, hjk, Ne.symm]
  have hspan : ∀ ψ : ι → ℂ,
      H *ᵥ ψ = (groundStateEnergy H hH : ℂ) • ψ → ∃ c : ℂ, ψ = c • gs := by
    intro ψ hψ
    refine ⟨star gs ⬝ᵥ ψ, sub_eq_zero.mp (hgs_nondeg (ψ - (star gs ⬝ᵥ ψ) • gs) ?_ ?_)⟩
    · rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hψ, hgs_eig, smul_sub, smul_comm]
    · rw [dotProduct_sub, dotProduct_smul_right, hgs_norm, mul_one, sub_self]
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hH.eigenvalues
  have hi₀_val : hH.eigenvalues i₀ = groundStateEnergy H hH := by rw [groundStateEnergy_def, hi₀]
  obtain ⟨c₀, hc₀⟩ := hspan (u i₀) (by rw [hu_eig i₀, hi₀_val])
  have hc₀_norm : ‖c₀‖ = 1 := by
    have h1 := hu_orth i₀ i₀
    simp only [↓reduceIte, hc₀] at h1
    rw [dotProduct_smul_left, dotProduct_smul_right, hgs_norm, mul_one, mul_comm, Complex.star_def,
      Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1
    have hsq : ‖c₀‖ ^ 2 = 1 := Complex.ofReal_inj.mp (by simpa using h1)
    nlinarith [norm_nonneg c₀]
  have hc₀_ne : c₀ ≠ 0 := norm_pos_iff.mp (by rw [hc₀_norm]; norm_num)
  have hgap : ∀ j : ι, j ≠ i₀ → groundStateEnergy H hH < hH.eigenvalues j := by
    intro j hj
    refine lt_of_le_of_ne (groundStateEnergy_le_eigenvalue H hH j) fun heq ↦ ?_
    obtain ⟨cj, hcj⟩ := hspan (u j) (by rw [hu_eig j, ← heq])
    have hcj_ne : cj ≠ 0 := fun h0 ↦ by have h1 := hu_orth j j; simp [hcj, h0] at h1
    have h0 := hu_orth i₀ j
    simp only [hj.symm, ↓reduceIte, hc₀, hcj] at h0
    rw [dotProduct_smul_left, dotProduct_smul_right, hgs_norm, mul_one] at h0
    rcases mul_eq_zero.mp h0 with hstar0 | hcj0
    · exact hc₀_ne (star_eq_zero.mp hstar0)
    · exact hcj_ne hcj0
  exact tendsto_stateFidelity_iteNormalizedState_of_spectralGap hH hgap
    (ω := c₀⁻¹) (by rw [norm_inv, hc₀_norm, inv_one])
    (by dsimp only [u, V] at hc₀; rw [hc₀, inv_smul_smul₀ hc₀_ne])
    hoverlap

end ImaginaryTimeEvolution

end VariationalBoundAndITE

section HeisenbergModelAndStates

open QuantumInformation

section PauliMatrices
variable {L : ℕ}

/-- `qubitOpMatrix` converts linear-map composition to matrix multiplication. -/
theorem qubitOpMatrix_comp (S T : QubitSpace L →ₗ[ℂ] QubitSpace L) :
    qubitOpMatrix (S ∘ₗ T) = qubitOpMatrix S * qubitOpMatrix T := by
  apply (Matrix.toEuclideanLin (𝕜 := ℂ) (n := Fin L → Bool)).injective
  rw [qubitOpMatrix_def, LinearEquiv.apply_symm_apply]
  change S ∘ₗ T = Matrix.toLpLin 2 2 (qubitOpMatrix S * qubitOpMatrix T)
  rw [Matrix.toLpLin_mul_same]
  change S ∘ₗ T =
    (Matrix.toEuclideanLin (𝕜 := ℂ) (n := Fin L → Bool)) (qubitOpMatrix S) ∘ₗ
      (Matrix.toEuclideanLin (𝕜 := ℂ) (n := Fin L → Bool)) (qubitOpMatrix T)
  rw [qubitOpMatrix_def S, qubitOpMatrix_def T,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- `qubitOpMatrix` maps symmetric operators on `QubitSpace L` to Hermitian matrices. -/
theorem qubitOpMatrix_isHermitian_of_isSymmetric {T : QubitSpace L →ₗ[ℂ] QubitSpace L}
    (hT : T.IsSymmetric) : (qubitOpMatrix T).IsHermitian := by
  change (qubitOpMatrix T)ᴴ = qubitOpMatrix T
  apply (Matrix.toEuclideanLin (𝕜 := ℂ) (n := Fin L → Bool)).injective
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, qubitOpMatrix_def,
    LinearEquiv.apply_symm_apply, hT.adjoint_eq]

/-- `pauliXMatrix i` is Hermitian (Section 3.2, Eq. (327)). -/
theorem pauliXMatrix_isHermitian (i : Fin L) : (pauliXMatrix i).IsHermitian :=
  pauliXMatrix_def i ▸ qubitOpMatrix_isHermitian_of_isSymmetric (isSymmetric_pauliXOp i)

/-- `pauliYMatrix i` is Hermitian (Section 3.2, Eq. (327)). -/
theorem pauliYMatrix_isHermitian (i : Fin L) : (pauliYMatrix i).IsHermitian :=
  pauliYMatrix_def i ▸ qubitOpMatrix_isHermitian_of_isSymmetric (isSymmetric_pauliYOp i)

/-- `pauliZMatrix i` is Hermitian (Section 3.2, Eq. (327)). -/
theorem pauliZMatrix_isHermitian (i : Fin L) : (pauliZMatrix i).IsHermitian :=
  pauliZMatrix_def i ▸ qubitOpMatrix_isHermitian_of_isSymmetric (isSymmetric_pauliZOp i)

private lemma commute_qubitOpMatrix_of_commutatorOp_eq_zero
    {S T : QubitSpace L →ₗ[ℂ] QubitSpace L} (h : commutatorOp S T = 0) :
    Commute (qubitOpMatrix S) (qubitOpMatrix T) := by
  rw [Commute, SemiconjBy, ← qubitOpMatrix_comp, ← qubitOpMatrix_comp,
    (commutatorOp_eq_zero_iff S T).mp h]

/-- Pauli-$X$ matrices at any sites commute. -/
theorem commute_pauliXMatrix (i j : Fin L) : Commute (pauliXMatrix i) (pauliXMatrix j) := by
  rw [pauliXMatrix_def, pauliXMatrix_def]
  exact commute_qubitOpMatrix_of_commutatorOp_eq_zero (commutatorOp_pauliXOp i j)

/-- Pauli-$Y$ matrices at any sites commute. -/
theorem commute_pauliYMatrix (i j : Fin L) : Commute (pauliYMatrix i) (pauliYMatrix j) := by
  rw [pauliYMatrix_def, pauliYMatrix_def]
  exact commute_qubitOpMatrix_of_commutatorOp_eq_zero (commutatorOp_pauliYOp i j)

/-- Pauli-$Z$ matrices at any sites commute. -/
theorem commute_pauliZMatrix (i j : Fin L) : Commute (pauliZMatrix i) (pauliZMatrix j) := by
  rw [pauliZMatrix_def, pauliZMatrix_def]
  exact commute_qubitOpMatrix_of_commutatorOp_eq_zero (commutatorOp_pauliZOp i j)

/-- Distinct-site `pauliXMatrix` and `pauliYMatrix` commute. -/
theorem commute_pauliXMatrix_pauliYMatrix_of_ne {i j : Fin L} (hij : i ≠ j) :
    Commute (pauliXMatrix i) (pauliYMatrix j) := by
  rw [pauliXMatrix_def, pauliYMatrix_def]
  exact commute_qubitOpMatrix_of_commutatorOp_eq_zero (commutatorOp_pauliXOp_pauliYOp_of_ne hij)

/-- Distinct-site `pauliXMatrix` and `pauliZMatrix` commute. -/
theorem commute_pauliXMatrix_pauliZMatrix_of_ne {i j : Fin L} (hij : i ≠ j) :
    Commute (pauliXMatrix i) (pauliZMatrix j) := by
  rw [pauliXMatrix_def, pauliZMatrix_def]
  exact commute_qubitOpMatrix_of_commutatorOp_eq_zero (commutatorOp_pauliXOp_pauliZOp_of_ne hij)

/-- Distinct-site `pauliYMatrix` and `pauliZMatrix` commute. -/
theorem commute_pauliYMatrix_pauliZMatrix_of_ne {i j : Fin L} (hij : i ≠ j) :
    Commute (pauliYMatrix i) (pauliZMatrix j) := by
  rw [pauliYMatrix_def, pauliZMatrix_def]
  exact commute_qubitOpMatrix_of_commutatorOp_eq_zero (commutatorOp_pauliYOp_pauliZOp_of_ne hij)

private lemma isHermitian_mul_of_commute {A B : Matrix (Fin L → Bool) (Fin L → Bool) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : Commute A B) : (A * B).IsHermitian := by
  change (A * B)ᴴ = A * B; rw [Matrix.conjTranspose_mul, hA.eq, hB.eq, hAB.eq]

/-- Each Heisenberg bond interaction $X_i X_{i+1} + Y_i Y_{i+1} + Z_i Z_{i+1}$ is Hermitian. -/
theorem heisenbergBond_isHermitian (i : Fin (L - 1)) : (heisenbergBond i).IsHermitian := by
  rw [heisenbergBond_def]
  exact Matrix.IsHermitian.add (Matrix.IsHermitian.add
    (isHermitian_mul_of_commute (pauliXMatrix_isHermitian _) (pauliXMatrix_isHermitian _)
      (commute_pauliXMatrix _ _))
    (isHermitian_mul_of_commute (pauliYMatrix_isHermitian _) (pauliYMatrix_isHermitian _)
      (commute_pauliYMatrix _ _)))
    (isHermitian_mul_of_commute (pauliZMatrix_isHermitian _) (pauliZMatrix_isHermitian _)
      (commute_pauliZMatrix _ _))

/-- The 1D open-boundary Heisenberg Hamiltonian $H$ is Hermitian (Eq. (327)). -/
theorem heisenbergHamiltonian_isHermitian (L : ℕ) : (heisenbergHamiltonian L).IsHermitian := by
  rw [heisenbergHamiltonian_def]
  exact Finset.sum_induction _ (fun A : Matrix (Fin L → Bool) (Fin L → Bool) ℂ ↦ A.IsHermitian)
    (fun _ _ hA hB ↦ hA.add hB) isHermitian_zero fun i _ ↦ heisenbergBond_isHermitian i

/-- The odd-bond Heisenberg sub-Hamiltonian $H_0$ is Hermitian (Eq. (346)). -/
theorem heisenbergOddHamiltonian_isHermitian (L : ℕ) :
    (heisenbergOddHamiltonian L).IsHermitian := by
  rw [heisenbergOddHamiltonian_def]
  refine Finset.sum_induction _ (fun A : Matrix (Fin L → Bool) (Fin L → Bool) ℂ ↦ A.IsHermitian)
    (fun _ _ hA hB ↦ hA.add hB) isHermitian_zero fun i _ ↦ ?_
  split_ifs; exacts [heisenbergBond_isHermitian i, isHermitian_zero]

/-- The even-bond Heisenberg sub-Hamiltonian $H_1$ is Hermitian (Eq. (346)). -/
theorem heisenbergEvenHamiltonian_isHermitian (L : ℕ) :
    (heisenbergEvenHamiltonian L).IsHermitian := by
  rw [heisenbergEvenHamiltonian_def]
  refine Finset.sum_induction _ (fun A : Matrix (Fin L → Bool) (Fin L → Bool) ℂ ↦ A.IsHermitian)
    (fun _ _ hA hB ↦ hA.add hB) isHermitian_zero fun i _ ↦ ?_
  split_ifs; exacts [heisenbergBond_isHermitian i, isHermitian_zero]

/-- Decomposition $H = H_0 + H_1$ into odd and even bonds (Section 3.2, Eq. (346)). -/
theorem heisenbergHamiltonian_eq_odd_add_even (L : ℕ) :
    heisenbergHamiltonian L = heisenbergOddHamiltonian L + heisenbergEvenHamiltonian L := by
  rw [heisenbergHamiltonian_def, heisenbergOddHamiltonian_def, heisenbergEvenHamiltonian_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases Nat.even_or_odd i.1 with he | ho
  · simp [he, Nat.not_odd_iff_even.mpr he]
  · simp [Nat.not_even_iff_odd.mpr ho, ho]

/-- Bond terms supported on disjoint qubit pairs $\{i, i+1\}$ and $\{j, j+1\}$ commute
(Section 3.2, Eq. (348)). -/
theorem commute_heisenbergBond_of_disjoint {i j : Fin (L - 1)}
    (hdisj : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1) :
    Commute (heisenbergBond i) (heisenbergBond j) := by
  have hi := i.isLt; have hj := j.isLt
  let i₀ : Fin L := ⟨i.1, by omega⟩; let i₁ : Fin L := ⟨i.1 + 1, by omega⟩
  let j₀ : Fin L := ⟨j.1, by omega⟩; let j₁ : Fin L := ⟨j.1 + 1, by omega⟩
  have h00 : i₀ ≠ j₀ := Fin.ne_of_val_ne (by dsimp [i₀, j₀]; omega)
  have h01 : i₀ ≠ j₁ := Fin.ne_of_val_ne (by dsimp [i₀, j₁]; omega)
  have h10 : i₁ ≠ j₀ := Fin.ne_of_val_ne (by dsimp [i₁, j₀]; omega)
  have h11 : i₁ ≠ j₁ := Fin.ne_of_val_ne (by dsimp [i₁, j₁]; omega)
  have commOf {op : Matrix (Fin L → Bool) (Fin L → Bool) ℂ}
      (hx0 : Commute (pauliXMatrix i₀) op) (hx1 : Commute (pauliXMatrix i₁) op)
      (hy0 : Commute (pauliYMatrix i₀) op) (hy1 : Commute (pauliYMatrix i₁) op)
      (hz0 : Commute (pauliZMatrix i₀) op) (hz1 : Commute (pauliZMatrix i₁) op) :
      Commute (heisenbergBond i) op := by
    rw [heisenbergBond_def]
    exact ((hx0.mul_left hx1).add_left (hy0.mul_left hy1)).add_left (hz0.mul_left hz1)
  have commX {a : Fin L} (ha0 : i₀ ≠ a) (ha1 : i₁ ≠ a) :=
    commOf (commute_pauliXMatrix i₀ a) (commute_pauliXMatrix i₁ a)
      (commute_pauliXMatrix_pauliYMatrix_of_ne ha0.symm).symm
      (commute_pauliXMatrix_pauliYMatrix_of_ne ha1.symm).symm
      (commute_pauliXMatrix_pauliZMatrix_of_ne ha0.symm).symm
      (commute_pauliXMatrix_pauliZMatrix_of_ne ha1.symm).symm
  have commY {a : Fin L} (ha0 : i₀ ≠ a) (ha1 : i₁ ≠ a) :=
    commOf (commute_pauliXMatrix_pauliYMatrix_of_ne ha0)
      (commute_pauliXMatrix_pauliYMatrix_of_ne ha1) (commute_pauliYMatrix i₀ a)
      (commute_pauliYMatrix i₁ a) (commute_pauliYMatrix_pauliZMatrix_of_ne ha0.symm).symm
      (commute_pauliYMatrix_pauliZMatrix_of_ne ha1.symm).symm
  have commZ {a : Fin L} (ha0 : i₀ ≠ a) (ha1 : i₁ ≠ a) :=
    commOf (commute_pauliXMatrix_pauliZMatrix_of_ne ha0)
      (commute_pauliXMatrix_pauliZMatrix_of_ne ha1)
      (commute_pauliYMatrix_pauliZMatrix_of_ne ha0)
      (commute_pauliYMatrix_pauliZMatrix_of_ne ha1)
      (commute_pauliZMatrix i₀ a) (commute_pauliZMatrix i₁ a)
  rw [heisenbergBond_def j]
  exact ((commX h00 h10).mul_right (commX h01 h11) |>.add_right
    ((commY h00 h10).mul_right (commY h01 h11))).add_right
    ((commZ h00 h10).mul_right (commZ h01 h11))

/-- Terms within the odd-bond sub-Hamiltonian $H_0$ pairwise commute (Section 3.2, Eq. (348)). -/
theorem commute_heisenbergBond_of_even {i j : Fin (L - 1)} (hi : Even i.1) (hj : Even j.1) :
    Commute (heisenbergBond i) (heisenbergBond j) := by
  by_cases hij : i = j
  · subst hij; exact Commute.refl _
  · obtain ⟨a, ha⟩ := hi; obtain ⟨b, hb⟩ := hj
    exact commute_heisenbergBond_of_disjoint (by have : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h); omega)

/-- Terms within the even-bond sub-Hamiltonian $H_1$ pairwise commute (Section 3.2, Eq. (348)). -/
theorem commute_heisenbergBond_of_odd {i j : Fin (L - 1)} (hi : Odd i.1) (hj : Odd j.1) :
    Commute (heisenbergBond i) (heisenbergBond j) := by
  by_cases hij : i = j
  · subst hij; exact Commute.refl _
  · obtain ⟨a, ha⟩ := hi; obtain ⟨b, hb⟩ := hj
    exact commute_heisenbergBond_of_disjoint (by have : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h); omega)

end PauliMatrices

section InitialStates

/-- The computational all-zeros state `ketZero L` has unit norm. -/
theorem ketZero_norm_sq (L : ℕ) : star (ketZero L) ⬝ᵥ ketZero L = 1 := by
  simp only [dotProduct, Pi.star_apply, ketZero_apply]
  rw [Finset.sum_eq_single (fun _ : Fin L ↦ false)]
  · simp
  · intro x _ hx; simp [hx]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- The two-qubit singlet `singletPair` has unit norm. -/
theorem singletPair_norm_sq : star singletPair ⬝ᵥ singletPair = 1 := by
  have hsum : star singletPair ⬝ᵥ singletPair =
      ∑ p : Bool × Bool, star (singletPair ![p.1, p.2]) * singletPair ![p.1, p.2] := by
    rw [dotProduct]
    refine Fintype.sum_equiv (finTwoArrowEquiv Bool) _ _ fun x ↦ ?_
    have hx : ![x 0, x 1] = x := by ext i; fin_cases i <;> rfl
    simp [hx]
  have h00 : singletPair ![false, false] = 0 := by simp [singletPair_def]
  have h01 : singletPair ![false, true] = -(1 / Real.sqrt 2 : ℂ) := by simp [singletPair_def]
  have h10 : singletPair ![true, false] = (1 / Real.sqrt 2 : ℂ) := by simp [singletPair_def]
  have h11 : singletPair ![true, true] = 0 := by simp [singletPair_def]
  rw [hsum, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool,
    h00, h01, h10, h11]
  simp only [star_zero, zero_mul, add_zero, zero_add, star_neg, neg_mul_neg]
  rw [star_div₀, star_one, Complex.star_def, Complex.conj_ofReal]
  have hmul : (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) = (1 / 2 : ℂ) := by
    rw [div_mul_div_comm, one_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [hmul]; norm_num

/-- The $m$-pair product singlet `singletState m` has unit norm (Section 3.2, Eq. (342)). -/
theorem singletState_norm_sq (m : ℕ) : star (singletState m) ⬝ᵥ singletState m = 1 := by
  let e : (Fin (2 * m) → Bool) ≃ (Fin m → (Fin 2 → Bool)) :=
    { toFun := fun x p b ↦ x ⟨2 * p.1 + b.1, by omega⟩
      invFun := fun y k ↦ y ⟨k.1 / 2, by omega⟩ ⟨k.1 % 2, by omega⟩
      left_inv := fun x ↦ by ext k; simp only; congr 1; exact Fin.ext (Nat.div_add_mod k.1 2)
      right_inv := fun y ↦ by
        ext p b; simp only
        congr 1 <;>
          [exact Fin.ext (by dsimp only; omega); exact Fin.ext (by dsimp only; omega)] }
  simp only [dotProduct, Pi.star_apply, singletState_def, star_prod, ← Finset.prod_mul_distrib]
  refine (Fintype.sum_equiv e _
    (fun y ↦ ∏ p : Fin m, star (singletPair (y p)) * singletPair (y p)) fun _ ↦ rfl).trans ?_
  rw [← Fintype.prod_sum (fun _ (v : Fin 2 → Bool) ↦ star (singletPair v) * singletPair v)]
  have heach : ∑ v : Fin 2 → Bool, star (singletPair v) * singletPair v = 1 := by
    simpa [dotProduct] using singletPair_norm_sq
  rw [heach, Finset.prod_const, one_pow]

/-- Applying `hvaLayer` to `singletState m` produces a genuine unit-norm state (Eq. (350)). -/
theorem hvaLayer_singletState_norm_sq (m : ℕ) (t₀ t₁ : ℝ) :
    let U := hvaLayer (2 * m) t₀ t₁
      (heisenbergOddHamiltonian_isHermitian (2 * m))
      (heisenbergEvenHamiltonian_isHermitian (2 * m))
    star (preparedState U (singletState m)) ⬝ᵥ preparedState U (singletState m) = 1 :=
  preparedState_norm_sq _ (singletState_norm_sq m)

/-- The variational lower bound applies to `hvaLayer` applied to `singletState m`. -/
theorem groundStateEnergy_le_energyCost_hva_singlet (m : ℕ) (t₀ t₁ : ℝ) :
    let L := 2 * m
    let H := heisenbergHamiltonian L
    let hH := heisenbergHamiltonian_isHermitian L
    let U := hvaLayer L t₀ t₁
      (heisenbergOddHamiltonian_isHermitian L)
      (heisenbergEvenHamiltonian_isHermitian L)
    groundStateEnergy H hH ≤ energyCost H (pureDensity (singletState m)) U := by
  have : Nonempty (Fin (2 * m) → Bool) := ⟨fun _ ↦ false⟩
  exact groundStateEnergy_le_energyCost_pureDensity
    (heisenbergHamiltonian_isHermitian (2 * m)) (singletState_norm_sq m) _

end InitialStates

end HeisenbergModelAndStates

end Papers.arxiv_2610_21782
