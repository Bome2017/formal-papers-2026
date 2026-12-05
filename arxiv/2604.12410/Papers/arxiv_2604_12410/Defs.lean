module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Urbanowski, "Notes on some
   inequalities, resulting uncertainty relations and correlations", arXiv:2604.12410 (v3),
   https://arxiv.org/abs/2604.12410. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.RobertsonSchrodinger
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import PaperLib.LinearAlgebra.QuantumInformation.Basic

/-!
# Complex Quantum Covariance, Pearson Coefficient, Correlation Matrices, and Entanglement

This module defines the complex quantum correlation (covariance) function, quantum Pearson
correlation coefficient, correlation matrices and their determinants, uncorrelated observables,
intelligent states, and $(AB)$- / $(ABC)$-entanglement from Sections 3 and 6 of Krzysztof
Urbanowski, *Notes on some inequalities, resulting uncertainty relations and correlations*
(`arXiv:2604.12410v3`), building directly on the canonical
`QuantumInformation` carriers (`IsNormalizedState`, `expectationValue`, `complexExpectation`,
`deviationOp`, `variance`, `stdDev`, `commutatorOp`, `covariance`).

## Main declarations

- `Papers.«arxiv-2604.12410».complexCovariance`: complex quantum covariance
  $\mathcal{C}_\phi(A, B) = \langle \delta_\phi A\,\phi, \delta_\phi B\,\phi \rangle_{\mathbb{C}}$,
  together with its real-part identification with `QuantumInformation.covariance`, imaginary-part
  commutator identity, and uncentered product-expectation formula.
- `Papers.«arxiv-2604.12410».IsUncorrelatedIn`: predicate stating that $\phi$ is not an
  eigenvector of either $A$ or $B$ and $\mathcal{C}_\phi(A, B) = 0$.
- `Papers.«arxiv-2604.12410».IsABEntangled`: $(AB)$-entanglement predicate
  $\mathcal{C}_\phi(A, B) \ne 0$ (Definition 1).
- `Papers.«arxiv-2604.12410».IsABCEntangled`: $(ABC)$-entanglement predicate asserting pairwise
  $(AB)$-, $(AC)$-, and $(BC)$-entanglement (Definition 2).
- `Papers.«arxiv-2604.12410».IsIntelligentState`: intelligent-state equation
  $\delta_\phi A\,\phi = z\,\delta_\phi B\,\phi$ for some $z \in \mathbb{C}$.
- `Papers.«arxiv-2604.12410».quantumPearson`: quantum Pearson correlation coefficient
  $r_\phi(A, B) = |\mathcal{C}_\phi(A, B)| / (\Delta_\phi A \cdot \Delta_\phi B)$.
- `Papers.«arxiv-2604.12410».corrMatrix2`, `Papers.«arxiv-2604.12410».corrMatrix3`,
  `Papers.«arxiv-2604.12410».corrMatrix`, together with determinant formulas
  `det_corrMatrix2` and `det_corrMatrix3`.

## Source correspondence

- `urba-16-06-2025-1c4.tex` (`arXiv:2604.12410v3`):
  - `\label{C}` (Sec. 3), `\label{cov3}` (Sec. 6): `complexCovariance` and its calculus.
  - `\label{i1}` (Sec. 3): `IsIntelligentState`.
  - Sec. 6 (`\label{AB,AB1}` / Definition 1, Definition 2): `IsUncorrelatedIn`,
    `IsABEntangled`, `IsABCEntangled`.
  - `\label{r1}`, `\label{r-2}` (Sec. 6): `quantumPearson`.
  - `\label{C2}`, `\label{C3}`, `\label{R2}`, `\label{R3}` (Sec. 6): `corrMatrix2`,
    `corrMatrix3`, `corrMatrix`, `det_corrMatrix2`, `det_corrMatrix3`.
-/

public section

namespace Papers.arxiv_2604_12410

open scoped InnerProductSpace Matrix
open QuantumInformation

section ComplexCovariance

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The complex quantum correlation (covariance) function
$\mathcal{C}_\psi(A, B) = \langle \delta_\psi A\,\psi, \delta_\psi B\,\psi \rangle_{\mathbb{C}}$
of two linear operators $A, B : H \to_{\mathbb{C}} H$ in a vector $\psi \in H$. -/
noncomputable def complexCovariance (A B : H →ₗ[ℂ] H) (ψ : H) : ℂ :=
  ⟪deviationOp A ψ ψ, deviationOp B ψ ψ⟫_ℂ

/-- Definitional expansion of `complexCovariance`. -/
lemma complexCovariance_def (A B : H →ₗ[ℂ] H) (ψ : H) :
    complexCovariance A B ψ = ⟪deviationOp A ψ ψ, deviationOp B ψ ψ⟫_ℂ := by
  rfl

/-- Evaluation lemma for `complexCovariance`. -/
@[simp, grind =]
lemma complexCovariance_apply (A B : H →ₗ[ℂ] H) (ψ : H) :
    complexCovariance A B ψ = ⟪deviationOp A ψ ψ, deviationOp B ψ ψ⟫_ℂ := by
  rfl

/-- Complex quantum covariance vanishes when the first operator is zero. -/
lemma complexCovariance_zero_left (B : H →ₗ[ℂ] H) (ψ : H) :
    complexCovariance (0 : H →ₗ[ℂ] H) B ψ = 0 := by
  simp

/-- Complex quantum covariance vanishes when the second operator is zero. -/
lemma complexCovariance_zero_right (A : H →ₗ[ℂ] H) (ψ : H) :
    complexCovariance A (0 : H →ₗ[ℂ] H) ψ = 0 := by
  simp

/-- Complex quantum covariance vanishes in the zero state vector. -/
lemma complexCovariance_zero_state (A B : H →ₗ[ℂ] H) :
    complexCovariance A B (0 : H) = 0 := by
  simp

/-- Hermitian conjugate symmetry of complex quantum covariance:
$\overline{\mathcal{C}_\psi(B, A)} = \mathcal{C}_\psi(A, B)$. -/
lemma complexCovariance_conj_swap (A B : H →ₗ[ℂ] H) (ψ : H) :
    starRingEnd ℂ (complexCovariance B A ψ) = complexCovariance A B ψ := by
  simp only [complexCovariance_apply]
  exact inner_conj_symm _ _

/-- Symmetry of the modulus of complex quantum covariance:
$\|\mathcal{C}_\psi(A, B)\| = \|\mathcal{C}_\psi(B, A)\|$. -/
lemma norm_complexCovariance_comm (A B : H →ₗ[ℂ] H) (ψ : H) :
    ‖complexCovariance A B ψ‖ = ‖complexCovariance B A ψ‖ := by
  rw [← complexCovariance_conj_swap A B ψ, Complex.norm_conj]

/-- Self-correlation equals variance: $\mathcal{C}_\psi(A, A) = \mathrm{Var}_\psi(A)$. -/
lemma complexCovariance_self (A : H →ₗ[ℂ] H) (ψ : H) :
    complexCovariance A A ψ = (variance A ψ : ℂ) := by
  rw [complexCovariance_apply, variance_apply, inner_self_eq_norm_sq_to_K]
  simp [Complex.ofReal_pow]

/-- Right additivity of complex quantum covariance:
$\mathcal{C}_\psi(A, B + C) = \mathcal{C}_\psi(A, B) + \mathcal{C}_\psi(A, C)$. -/
lemma complexCovariance_add_right (A B C : H →ₗ[ℂ] H) (ψ : H) :
    complexCovariance A (B + C) ψ = complexCovariance A B ψ + complexCovariance A C ψ := by
  simp only [complexCovariance_apply, deviationOp_add, LinearMap.add_apply, inner_add_right]

/-- Left additivity of complex quantum covariance:
$\mathcal{C}_\psi(A + B, C) = \mathcal{C}_\psi(A, C) + \mathcal{C}_\psi(B, C)$. -/
lemma complexCovariance_add_left (A B C : H →ₗ[ℂ] H) (ψ : H) :
    complexCovariance (A + B) C ψ = complexCovariance A C ψ + complexCovariance B C ψ := by
  simp only [complexCovariance_apply, deviationOp_add, LinearMap.add_apply, inner_add_left]

/-- For symmetric operators in a normalized state, the real part of `complexCovariance` equals
the symmetrized real covariance `QuantumInformation.covariance`. -/
lemma re_complexCovariance_eq_covariance {A B : H →ₗ[ℂ] H} {ψ : H}
    (hψ : IsNormalizedState ψ) (hA : A.IsSymmetric) (hB : B.IsSymmetric) :
    (complexCovariance A B ψ).re = covariance A B ψ := by
  rw [complexCovariance_apply]
  exact re_inner_deviationOp_eq_covariance hψ hA hB

/-- For symmetric operators, the imaginary part of `complexCovariance` equals half the imaginary
part of the commutator expectation inner product. -/
lemma im_complexCovariance_eq_half_im_commutatorOp {A B : H →ₗ[ℂ] H}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (ψ : H) :
    (complexCovariance A B ψ).im = (1 / 2 : ℝ) * (⟪ψ, commutatorOp A B ψ⟫_ℂ).im := by
  rw [complexCovariance_apply]
  exact im_inner_deviationOp_eq_half_im_commutatorOp hA hB ψ

/-- For symmetric operators, half the modulus of the commutator expectation inner product is
bounded above by the modulus of `complexCovariance`:
$\frac{1}{2}\|\langle \psi, [A, B]\psi \rangle_{\mathbb{C}}\| \le \|\mathcal{C}_\psi(A, B)\|$. -/
lemma half_norm_commutatorOp_le_norm_complexCovariance {A B : H →ₗ[ℂ] H}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (ψ : H) :
    (1 / 2 : ℝ) * ‖⟪ψ, commutatorOp A B ψ⟫_ℂ‖ ≤ ‖complexCovariance A B ψ‖ := by
  have him : |((complexCovariance A B ψ).im)| ≤ ‖complexCovariance A B ψ‖ :=
    Complex.abs_im_le_norm _
  have hnorm : ‖⟪ψ, commutatorOp A B ψ⟫_ℂ‖ = |(⟪ψ, commutatorOp A B ψ⟫_ℂ).im| := by
    have hsq := norm_sq_inner_commutatorOp_eq_im_sq hA hB ψ
    rw [← sq_abs ((⟪ψ, commutatorOp A B ψ⟫_ℂ).im)] at hsq
    have h1 : 0 ≤ ‖⟪ψ, commutatorOp A B ψ⟫_ℂ‖ := norm_nonneg _
    have h2 : 0 ≤ |(⟪ψ, commutatorOp A B ψ⟫_ℂ).im| := abs_nonneg _
    nlinarith [sq_nonneg (‖⟪ψ, commutatorOp A B ψ⟫_ℂ‖ - |(⟪ψ, commutatorOp A B ψ⟫_ℂ).im|)]
  rw [im_complexCovariance_eq_half_im_commutatorOp hA hB ψ, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at him
  rw [hnorm]
  exact him

/-- For symmetric operators in a normalized state, complex quantum covariance equals the uncentered
product expectation minus the product of expectations:
$\mathcal{C}_\psi(A, B) = \langle \psi, (A \circ B)\psi \rangle_{\mathbb{C}} -
\langle A \rangle_\psi \langle B \rangle_\psi$. -/
lemma complexCovariance_eq_complexExpectation_comp_sub {A B : H →ₗ[ℂ] H} {ψ : H}
    (hψ : IsNormalizedState ψ) (hA : A.IsSymmetric) (hB : B.IsSymmetric) :
    complexCovariance A B ψ =
      complexExpectation (A ∘ₗ B) ψ -
        (expectationValue A ψ : ℂ) * (expectationValue B ψ : ℂ) := by
  rw [complexCovariance_apply, deviationOp_apply, deviationOp_apply, inner_sub_left,
    inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right, inner_smul_left,
    inner_smul_right, hψ.inner_self_eq_one, mul_one, Complex.conj_ofReal]
  have hAψ : ⟪A ψ, B ψ⟫_ℂ = ⟪ψ, (A ∘ₗ B) ψ⟫_ℂ := by
    simpa [LinearMap.comp_apply] using hA ψ (B ψ)
  have hBψ : ⟪ψ, B ψ⟫_ℂ = (expectationValue B ψ : ℂ) :=
    (coe_expectationValue_of_isSymmetric hB ψ).symm
  have hAψ' : ⟪A ψ, ψ⟫_ℂ = (expectationValue A ψ : ℂ) := by
    rw [hA ψ ψ, ← coe_expectationValue_of_isSymmetric hA ψ]
  rw [hAψ, hBψ, hAψ', complexExpectation_apply]
  ring

/-- In a normalized state, the state vector is orthogonal to the deviation vector of any symmetric
operator: $\langle \psi, \delta_\psi A\,\psi \rangle_{\mathbb{C}} = 0$. -/
lemma inner_self_deviationOp_eq_zero {A : H →ₗ[ℂ] H} {ψ : H}
    (hψ : IsNormalizedState ψ) (hA : A.IsSymmetric) :
    ⟪ψ, deviationOp A ψ ψ⟫_ℂ = 0 := by
  rw [deviationOp_apply, inner_sub_right, inner_smul_right, hψ.inner_self_eq_one, mul_one,
    coe_expectationValue_of_isSymmetric hA ψ, sub_self]

/-- In a normalized state, if $\psi$ is an eigenvector of a symmetric operator $A$, then its
deviation vector $\delta_\psi A\,\psi$ vanishes. -/
lemma deviationOp_eq_zero_of_eigenvector {A : H →ₗ[ℂ] H} {ψ : H}
    (hψ : IsNormalizedState ψ) (hA : A.IsSymmetric) {μ : ℂ} (hμ : A ψ = μ • ψ) :
    deviationOp A ψ ψ = 0 := by
  have hexp : (expectationValue A ψ : ℂ) = μ := by
    rw [coe_expectationValue_of_isSymmetric hA ψ, hμ, inner_smul_right, hψ.inner_self_eq_one,
      mul_one]
  rw [deviationOp_apply, hμ, hexp, sub_self]

/-- In a normalized state, if $\psi$ is an eigenvector of a symmetric operator $A$, then
$\mathcal{C}_\psi(A, B) = 0$ for every linear operator $B$. -/
lemma complexCovariance_eq_zero_of_eigenvector_left {A B : H →ₗ[ℂ] H} {ψ : H}
    (hψ : IsNormalizedState ψ) (hA : A.IsSymmetric) {μ : ℂ} (hμ : A ψ = μ • ψ) :
    complexCovariance A B ψ = 0 := by
  rw [complexCovariance_apply, deviationOp_eq_zero_of_eigenvector hψ hA hμ, inner_zero_left]

/-- In a normalized state, if $\psi$ is an eigenvector of a symmetric operator $B$, then
$\mathcal{C}_\psi(A, B) = 0$ for every linear operator $A$. -/
lemma complexCovariance_eq_zero_of_eigenvector_right {A B : H →ₗ[ℂ] H} {ψ : H}
    (hψ : IsNormalizedState ψ) (hB : B.IsSymmetric) {μ : ℂ} (hμ : B ψ = μ • ψ) :
    complexCovariance A B ψ = 0 := by
  rw [complexCovariance_apply, deviationOp_eq_zero_of_eigenvector hψ hB hμ, inner_zero_right]

end ComplexCovariance

section Predicates

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Two linear operators $A$ and $B$ are *fully uncorrelated* in a state $\psi$ if $\psi$ is not
an eigenvector of either $A$ or $B$ and $\mathcal{C}_\psi(A, B) = 0$. -/
def IsUncorrelatedIn (A B : H →ₗ[ℂ] H) (ψ : H) : Prop :=
  (¬ ∃ μ : ℂ, A ψ = μ • ψ) ∧ (¬ ∃ μ : ℂ, B ψ = μ • ψ) ∧ complexCovariance A B ψ = 0

/-- Definitional expansion of `IsUncorrelatedIn`. -/
lemma isUncorrelatedIn_def (A B : H →ₗ[ℂ] H) (ψ : H) :
    IsUncorrelatedIn A B ψ ↔
      (¬ ∃ μ : ℂ, A ψ = μ • ψ) ∧ (¬ ∃ μ : ℂ, B ψ = μ • ψ) ∧ complexCovariance A B ψ = 0 := by
  rfl

/-- Unfolding characterization of `IsUncorrelatedIn`. -/
@[simp, grind =]
lemma isUncorrelatedIn_iff (A B : H →ₗ[ℂ] H) (ψ : H) :
    IsUncorrelatedIn A B ψ ↔
      (¬ ∃ μ : ℂ, A ψ = μ • ψ) ∧ (¬ ∃ μ : ℂ, B ψ = μ • ψ) ∧ complexCovariance A B ψ = 0 := by
  rfl

/-- Symmetry of `IsUncorrelatedIn` in its operator arguments. -/
lemma isUncorrelatedIn_symm {A B : H →ₗ[ℂ] H} {ψ : H} :
    IsUncorrelatedIn A B ψ ↔ IsUncorrelatedIn B A ψ := by
  simp only [isUncorrelatedIn_iff]
  constructor
  · rintro ⟨hA, hB, hC⟩
    refine ⟨hB, hA, ?_⟩
    rw [← complexCovariance_conj_swap B A ψ, hC, map_zero]
  · rintro ⟨hB, hA, hC⟩
    refine ⟨hA, hB, ?_⟩
    rw [← complexCovariance_conj_swap A B ψ, hC, map_zero]

/-- A state $\psi$ is $(AB)$-entangled (Definition 1) if and only if the complex correlation
$\mathcal{C}_\psi(A, B)$ is nonzero. -/
def IsABEntangled (A B : H →ₗ[ℂ] H) (ψ : H) : Prop :=
  complexCovariance A B ψ ≠ 0

/-- Unfolding characterization of `IsABEntangled`. -/
@[simp, grind =]
lemma isABEntangled_iff (A B : H →ₗ[ℂ] H) (ψ : H) :
    IsABEntangled A B ψ ↔ complexCovariance A B ψ ≠ 0 := by
  rfl

/-- Symmetry of $(AB)$-entanglement in the two operators. -/
lemma isABEntangled_symm {A B : H →ₗ[ℂ] H} {ψ : H} :
    IsABEntangled A B ψ ↔ IsABEntangled B A ψ := by
  simp only [isABEntangled_iff, ne_eq]
  constructor <;> intro h h0
  · apply h
    rw [← complexCovariance_conj_swap A B ψ, h0, map_zero]
  · apply h
    rw [← complexCovariance_conj_swap B A ψ, h0, map_zero]

/-- Equivalence between the non-factorizability condition
$\langle \psi, (A \circ B)\psi \rangle_{\mathbb{C}} \ne
\langle A \rangle_\psi \langle B \rangle_\psi$
and $\mathcal{C}_\psi(A, B) \ne 0$ for symmetric observables in a normalized state. -/
lemma isABEntangled_iff_complexExpectation_ne {A B : H →ₗ[ℂ] H} {ψ : H}
    (hψ : IsNormalizedState ψ) (hA : A.IsSymmetric) (hB : B.IsSymmetric) :
    IsABEntangled A B ψ ↔
      complexExpectation (A ∘ₗ B) ψ ≠
        (expectationValue A ψ : ℂ) * (expectationValue B ψ : ℂ) := by
  rw [isABEntangled_iff, complexCovariance_eq_complexExpectation_comp_sub hψ hA hB, sub_ne_zero]

/-- A state $\psi$ is $(ABC)$-entangled (Definition 2) if and only if it is simultaneously
$(AB)$-, $(AC)$-, and $(BC)$-entangled. -/
def IsABCEntangled (A B C : H →ₗ[ℂ] H) (ψ : H) : Prop :=
  IsABEntangled A B ψ ∧ IsABEntangled A C ψ ∧ IsABEntangled B C ψ

/-- Unfolding characterization of `IsABCEntangled`. -/
@[simp, grind =]
lemma isABCEntangled_iff (A B C : H →ₗ[ℂ] H) (ψ : H) :
    IsABCEntangled A B C ψ ↔
      IsABEntangled A B ψ ∧ IsABEntangled A C ψ ∧ IsABEntangled B C ψ := by
  rfl

/-- A vector $\psi \in H$ is an *intelligent state* for observables $A$ and $B$ if there exists a
complex scalar $z \in \mathbb{C}$ such that $\delta_\psi A\,\psi = z\,\delta_\psi B\,\psi$. -/
def IsIntelligentState (A B : H →ₗ[ℂ] H) (ψ : H) : Prop :=
  ∃ z : ℂ, deviationOp A ψ ψ = z • deviationOp B ψ ψ

/-- Unfolding characterization of `IsIntelligentState`. -/
@[simp, grind =]
lemma isIntelligentState_iff (A B : H →ₗ[ℂ] H) (ψ : H) :
    IsIntelligentState A B ψ ↔ ∃ z : ℂ, deviationOp A ψ ψ = z • deviationOp B ψ ψ := by
  rfl

end Predicates

section PearsonAndCorrMatrix

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The quantum Pearson correlation coefficient
$r_\psi(A, B) = |\mathcal{C}_\psi(A, B)| / (\Delta_\psi A \cdot \Delta_\psi B)$ of two
operators $A, B : H \to_{\mathbb{C}} H$ in a state $\psi \in H$. -/
noncomputable def quantumPearson (A B : H →ₗ[ℂ] H) (ψ : H) : ℝ :=
  ‖complexCovariance A B ψ‖ / (stdDev A ψ * stdDev B ψ)

/-- Definitional expansion of `quantumPearson`. -/
lemma quantumPearson_def (A B : H →ₗ[ℂ] H) (ψ : H) :
    quantumPearson A B ψ = ‖complexCovariance A B ψ‖ / (stdDev A ψ * stdDev B ψ) := by
  rfl

/-- Evaluation lemma for `quantumPearson`. -/
@[simp, grind =]
lemma quantumPearson_apply (A B : H →ₗ[ℂ] H) (ψ : H) :
    quantumPearson A B ψ = ‖complexCovariance A B ψ‖ / (stdDev A ψ * stdDev B ψ) := by
  rfl

/-- The quantum Pearson correlation coefficient is nonnegative. -/
lemma quantumPearson_nonneg (A B : H →ₗ[ℂ] H) (ψ : H) :
    0 ≤ quantumPearson A B ψ := by
  rw [quantumPearson_apply]
  exact div_nonneg (norm_nonneg _) (mul_nonneg (stdDev_nonneg A ψ) (stdDev_nonneg B ψ))

/-- Symmetry of the quantum Pearson correlation coefficient:
$r_\psi(A, B) = r_\psi(B, A)$. -/
lemma quantumPearson_comm (A B : H →ₗ[ℂ] H) (ψ : H) :
    quantumPearson A B ψ = quantumPearson B A ψ := by
  rw [quantumPearson_apply, quantumPearson_apply, norm_complexCovariance_comm A B ψ,
    mul_comm (stdDev A ψ)]

/-- Self-correlation coefficient equals $1$ whenever $\Delta_\psi A > 0$:
$r_\psi(A, A) = 1$. -/
lemma quantumPearson_self {A : H →ₗ[ℂ] H} {ψ : H} (hA : 0 < stdDev A ψ) :
    quantumPearson A A ψ = 1 := by
  rw [quantumPearson_apply, complexCovariance_self, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (variance_nonneg A ψ), ← sq, stdDev_sq]
  have hvar : 0 < variance A ψ := by
    rw [← stdDev_sq]
    exact sq_pos_of_pos hA
  exact div_self (ne_of_gt hvar)

/-- Equivalence between `quantumPearson` and the Robertson–Schrödinger upper bound
$r_\psi(A, B) \le 1$ when $\Delta_\psi A > 0$ and $\Delta_\psi B > 0$. -/
lemma quantumPearson_le_one {A B : H →ₗ[ℂ] H} {ψ : H}
    (hA : 0 < stdDev A ψ) (hB : 0 < stdDev B ψ) :
    quantumPearson A B ψ ≤ 1 := by
  rw [quantumPearson_apply, div_le_one (mul_pos hA hB), complexCovariance_apply, stdDev_apply,
    stdDev_apply]
  exact norm_inner_le_norm (deviationOp A ψ ψ) (deviationOp B ψ ψ)

/-- When $\Delta_\psi A > 0$ and $\Delta_\psi B > 0$, $r_\psi(A, B) = 0$ if and only if
$\mathcal{C}_\psi(A, B) = 0$. -/
lemma quantumPearson_eq_zero_iff {A B : H →ₗ[ℂ] H} {ψ : H}
    (hA : 0 < stdDev A ψ) (hB : 0 < stdDev B ψ) :
    quantumPearson A B ψ = 0 ↔ complexCovariance A B ψ = 0 := by
  rw [quantumPearson_apply, div_eq_zero_iff, norm_eq_zero]
  exact or_iff_left (ne_of_gt (mul_pos hA hB))

/-- In a normed inner product space with $\Delta_\psi A > 0$ and $\Delta_\psi B > 0$,
$r_\psi(A, B) = 1$ if and only if $\psi$ is an intelligent state for $A$ and $B$. -/
lemma quantumPearson_eq_one_iff_isIntelligentState {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] {A B : H' →ₗ[ℂ] H'} {ψ : H'}
    (hA : 0 < stdDev A ψ) (hB : 0 < stdDev B ψ) :
    quantumPearson A B ψ = 1 ↔ IsIntelligentState A B ψ := by
  have hx₀ : deviationOp B ψ ψ ≠ 0 := by
    rw [← norm_pos_iff]
    exact hB
  have hy₀ : deviationOp A ψ ψ ≠ 0 := by
    rw [← norm_pos_iff]
    exact hA
  have hmul : 0 < stdDev A ψ * stdDev B ψ := mul_pos hA hB
  rw [quantumPearson_apply, div_eq_one_iff_eq (ne_of_gt hmul), complexCovariance_apply,
    norm_inner_symm, stdDev_apply, stdDev_apply, mul_comm,
    norm_inner_eq_norm_iff hx₀ hy₀, isIntelligentState_iff]
  constructor
  · rintro ⟨z, _, hz⟩
    exact ⟨z, hz⟩
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_, hz⟩
    intro h0
    rw [h0, zero_smul] at hz
    exact hy₀ hz

/-- The $2 \times 2$ quantum correlation matrix
$\mathbf{C}_{M(2)} = \begin{pmatrix} 1 & r_\psi(A_1, A_2) \\ r_\psi(A_1, A_2) & 1 \end{pmatrix}$. -/
noncomputable def corrMatrix2 (A₁ A₂ : H →ₗ[ℂ] H) (ψ : H) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun
    | 0, 0 => 1
    | 0, 1 => quantumPearson A₁ A₂ ψ
    | 1, 0 => quantumPearson A₁ A₂ ψ
    | 1, 1 => 1

/-- Definitional entry formula for `corrMatrix2`. -/
@[simp, grind =]
lemma corrMatrix2_apply (A₁ A₂ : H →ₗ[ℂ] H) (ψ : H) (i j : Fin 2) :
    corrMatrix2 A₁ A₂ ψ i j = if i = j then 1 else quantumPearson A₁ A₂ ψ := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Determinant of the $2 \times 2$ correlation matrix:
$\det \mathbf{C}_{M(2)} = 1 - r_\psi(A_1, A_2)^2$. -/
lemma det_corrMatrix2 (A₁ A₂ : H →ₗ[ℂ] H) (ψ : H) :
    (corrMatrix2 A₁ A₂ ψ).det = 1 - quantumPearson A₁ A₂ ψ ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [corrMatrix2_apply]
  norm_num
  ring

/-- The $3 \times 3$ quantum correlation matrix
$\mathbf{C}_{M(3)}$ of three observables $A_1, A_2, A_3$ in state $\psi$. -/
noncomputable def corrMatrix3 (A₁ A₂ A₃ : H →ₗ[ℂ] H) (ψ : H) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun
    | 0, 0 => 1
    | 0, 1 => quantumPearson A₁ A₂ ψ
    | 0, 2 => quantumPearson A₁ A₃ ψ
    | 1, 0 => quantumPearson A₁ A₂ ψ
    | 1, 1 => 1
    | 1, 2 => quantumPearson A₂ A₃ ψ
    | 2, 0 => quantumPearson A₁ A₃ ψ
    | 2, 1 => quantumPearson A₂ A₃ ψ
    | 2, 2 => 1

/-- Entrywise evaluation of `corrMatrix3`. -/
@[simp, grind =]
lemma corrMatrix3_apply (A₁ A₂ A₃ : H →ₗ[ℂ] H) (ψ : H) (i j : Fin 3) :
    corrMatrix3 A₁ A₂ A₃ ψ i j =
      match i, j with
      | 0, 0 => 1
      | 0, 1 => quantumPearson A₁ A₂ ψ
      | 0, 2 => quantumPearson A₁ A₃ ψ
      | 1, 0 => quantumPearson A₁ A₂ ψ
      | 1, 1 => 1
      | 1, 2 => quantumPearson A₂ A₃ ψ
      | 2, 0 => quantumPearson A₁ A₃ ψ
      | 2, 1 => quantumPearson A₂ A₃ ψ
      | 2, 2 => 1 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Determinant of the $3 \times 3$ correlation matrix:
$\mathbf{R}_3 = \det \mathbf{C}_{M(3)} = 1 + 2 r_{12} r_{23} r_{13} - r_{12}^2 - r_{13}^2 -
r_{23}^2$. -/
lemma det_corrMatrix3 (A₁ A₂ A₃ : H →ₗ[ℂ] H) (ψ : H) :
    (corrMatrix3 A₁ A₂ A₃ ψ).det =
      1 + 2 * quantumPearson A₁ A₂ ψ * quantumPearson A₂ A₃ ψ * quantumPearson A₁ A₃ ψ -
        quantumPearson A₁ A₂ ψ ^ 2 - quantumPearson A₁ A₃ ψ ^ 2 -
        quantumPearson A₂ A₃ ψ ^ 2 := by
  rw [Matrix.det_fin_three]
  simp only [corrMatrix3_apply]
  ring

/-- The $n \times n$ quantum correlation matrix $\mathbf{C}_{M(n)}$ of an indexed family of
observables $A : \mathrm{Fin}\,n \to (H \to_{\mathbb{C}} H)$ in state $\psi \in H$. -/
noncomputable def corrMatrix (n : ℕ) (A : Fin n → H →ₗ[ℂ] H) (ψ : H) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else quantumPearson (A i) (A j) ψ

/-- Entrywise evaluation of `corrMatrix`. -/
@[simp, grind =]
lemma corrMatrix_apply (n : ℕ) (A : Fin n → H →ₗ[ℂ] H) (ψ : H) (i j : Fin n) :
    corrMatrix n A ψ i j = if i = j then 1 else quantumPearson (A i) (A j) ψ := by
  rfl

/-- Compatibility of `corrMatrix 2 ![A₁, A₂]` with `corrMatrix2 A₁ A₂`. -/
lemma corrMatrix_two_eq_corrMatrix2 (A₁ A₂ : H →ₗ[ℂ] H) (ψ : H) :
    corrMatrix 2 ![A₁, A₂] ψ = corrMatrix2 A₁ A₂ ψ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [corrMatrix_apply, corrMatrix2_apply, Fin.reduceFinMk, Fin.isValue, ↓reduceIte,
      Fin.reduceEq, Matrix.cons_val_zero, Matrix.cons_val_one, quantumPearson_comm]

/-- Compatibility of `corrMatrix 3 ![A₁, A₂, A₃]` with `corrMatrix3 A₁ A₂ A₃`. -/
lemma corrMatrix_three_eq_corrMatrix3 (A₁ A₂ A₃ : H →ₗ[ℂ] H) (ψ : H) :
    corrMatrix 3 ![A₁, A₂, A₃] ψ = corrMatrix3 A₁ A₂ A₃ ψ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [corrMatrix_apply, corrMatrix3_apply, Fin.reduceFinMk, Fin.isValue, ↓reduceIte,
      Fin.reduceEq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      quantumPearson_comm]

end PearsonAndCorrMatrix

end Papers.arxiv_2604_12410
