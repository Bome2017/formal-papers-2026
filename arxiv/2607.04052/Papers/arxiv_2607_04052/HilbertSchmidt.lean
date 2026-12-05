module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonel Bixano, Victor Alberto
   Cruz-Barriguete, Guillermo López-Alvarez, V. G. Ibarra-Sierra, José Luis Cardoso, Juan Carlos
   Sandoval-Santana, Alejandro Kunold, "A Lie-Jordan Geometric Formulation of Lindblad Dynamics",
   arXiv:2607.04052 (v1), https://arxiv.org/abs/2607.04052. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Hilbert–Schmidt Geometry and Orthonormal Operator Bases

This module formalizes Section 2 of *A Lie-Jordan Geometric Formulation of Lindblad Dynamics*
(`arXiv:2607.04052v1`), establishing the finite-dimensional operator space
$\mathcal{B}(\mathcal{H}) \simeq M_d(\mathbb{C})$, the Hermitian subspace and density-matrix
state space $\mathcal{S}(\mathcal{H})$, the Hilbert–Schmidt inner product
$\langle A, B \rangle_{\mathrm{HS}} = \mathrm{Tr}(A^\dagger B)$ and its identification with the
canonical Frobenius inner product, orthonormal Hermitian bases, their dual coframes
$\{\theta^\mu\}$, basis expansion and Parseval formulas, and adapted bases containing the
normalized identity $h_0 = \mathbb{I}/\sqrt{d}$.

## Main declarations

- `Papers.«arxiv-2607.04052».stateSpace`: the convex set $\mathcal{S}(\mathcal{H})$ of density
  matrices (`Matrix.IsDensityMatrix`) on a finite-dimensional Hilbert space.
- `Papers.«arxiv-2607.04052».hilbertSchmidtInner`,
  `Papers.«arxiv-2607.04052».hilbertSchmidtInner_eq_frobenius_inner`: the Hilbert–Schmidt
  sesquilinear inner product $\langle A, B \rangle_{\mathrm{HS}} = \mathrm{Tr}(A^\dagger B)$ on
  $M_d(\mathbb{C})$ and its agreement with the Frobenius inner product.
- `Papers.«arxiv-2607.04052».IsHSOrthonormalBasis`,
  `Papers.«arxiv-2607.04052».IsHSOrthonormalBasis.toOrthonormalBasis`,
  `Papers.«arxiv-2607.04052».IsHermitianHSBasis`,
  `Papers.«arxiv-2607.04052».IsAdaptedHermitianHSBasis`: predicates characterizing Hilbert–Schmidt
  orthonormal bases, their canonical `OrthonormalBasis` promotion, Hermitian orthonormal bases,
  and adapted bases with $h_0 = \mathbb{I}/\sqrt{d}$ and traceless $h_i$ ($i \neq 0$).
- `Papers.«arxiv-2607.04052».coframe`: the dual coframe linear functional
  $\theta^\mu(X) = \langle h_\mu, X \rangle_{\mathrm{HS}}$.
- `Papers.«arxiv-2607.04052».eq_sum_coframe_smul`,
  `Papers.«arxiv-2607.04052».conjTranspose_eq_sum_coframe`,
  `Papers.«arxiv-2607.04052».hilbertSchmidtInner_eq_sum_coframe`,
  `Papers.«arxiv-2607.04052».hilbertSchmidtInner_re_of_isHermitian`: unique basis expansion
  $X = \sum_\mu X^\mu h_\mu$, Hermitian adjoint expansion, and complex/real component inner
  product formulas.

## Source correspondence

- `paper-arxiv.tex`
  (`\label{Sec:Hilber-Schmidt metric and orthonormal basis}`,
  `\label{SubSec:Conventions}`, `\label{SubSec:Inner product of Hilbert-Schmidt}`,
  `\label{SubSec:Orthonormal basis}`):
  - Definitions of $\mathcal{B}(\mathcal{H}) \simeq M_d(\mathbb{C})$,
    $\mathrm{Herm}(\mathcal{H})$, and $\mathcal{S}(\mathcal{H})$: `finrank_matrix_eq_sq`,
    `stateSpace`, `convex_stateSpace`, `exists_isDensityMatrix_fin_two`,
    `exists_not_isDensityMatrix_fin_two`.
  - Equation `\eqref{eq:HS-product}` and positive definiteness: `hilbertSchmidtInner`,
    `hilbertSchmidtInner_eq_frobenius_inner`, `hilbertSchmidtInner_conj_symm`,
    `hilbertSchmidtInner_self_re_nonneg`, `hilbertSchmidtInner_self_eq_zero_iff`,
    `hilbertSchmidtInner_im_eq_zero_of_isHermitian`.
  - Equations `\eqref{eq:operator-expansion}`, `\eqref{eq:theta-definition}`,
    `\eqref{eq:HS-components}`: `coframe`, `coframe_apply_basis`,
    `IsHSOrthonormalBasis.orthonormal`, `IsHSOrthonormalBasis.toOrthonormalBasis`,
    `eq_sum_coframe_smul`, `conjTranspose_eq_sum_coframe`, `eq_sum_iff_eq_coframe`,
    `hilbertSchmidtInner_eq_sum_coframe`, `coframe_im_eq_zero_of_isHermitian`,
    `hilbertSchmidtInner_re_of_isHermitian`.
  - Adapted basis $h_0 = \mathbb{I}/\sqrt{d}$ and $\mathrm{Tr}(h_i) = 0$:
    `IsAdaptedHermitianHSBasis`, `IsAdaptedHermitianHSBasis.trace_eq_zero_of_ne_zero`,
    `IsAdaptedHermitianHSBasis.trace_eq_sqrt_mul_coframe_zero`,
    `finrank_end_matrix_eq_pow_four`.
-/

public section

namespace Papers.arxiv_2607_04052

open scoped Matrix ComplexConjugate ComplexOrder

section StatesAndHermitian

/-- The complex vector space dimension of $\mathcal{B}(\mathcal{H}) \simeq M_d(\mathbb{C})$ is
$d^2$, where $d = \mathrm{Fintype.card}\;\iota$. -/
theorem finrank_matrix_eq_sq (ι : Type*) [Fintype ι] :
    Module.finrank ℂ (Matrix ι ι ℂ) = Fintype.card ι ^ 2 := by
  rw [Module.finrank_matrix, Module.finrank_self, mul_one, sq]

/-- The state space $\mathcal{S}(\mathcal{H})$ of all density matrices on $M_d(\mathbb{C})$. -/
def stateSpace (ι : Type*) [Fintype ι] : Set (Matrix ι ι ℂ) :=
  {ρ | ρ.IsDensityMatrix}

/-- Definitional unfolding of `stateSpace`. -/
lemma stateSpace_def (ι : Type*) [Fintype ι] :
    stateSpace ι = {ρ | ρ.IsDensityMatrix} := by
  rfl

/-- Membership characterization for `stateSpace`. -/
@[simp, grind =]
lemma mem_stateSpace_iff {ι : Type*} [Fintype ι] {ρ : Matrix ι ι ℂ} :
    ρ ∈ stateSpace ι ↔ ρ.IsDensityMatrix := by
  rfl

/-- The state space $\mathcal{S}(\mathcal{H})$ is convex over $\mathbb{R}$. -/
theorem convex_stateSpace {ι : Type*} [Fintype ι] : Convex ℝ (stateSpace ι) := by
  exact Matrix.convex_setOf_isDensityMatrix

/-- Concrete positive witness: the maximally mixed state $\frac{1}{2}\mathbb{I}_2$ belongs to
`stateSpace (Fin 2)`. -/
theorem exists_isDensityMatrix_fin_two :
    ∃ ρ : Matrix (Fin 2) (Fin 2) ℂ, ρ.IsDensityMatrix :=
  ⟨(Fintype.card (Fin 2) : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ),
    Matrix.isDensityMatrix_inv_card_smul_one⟩

/-- Concrete negative witness: the zero matrix in $M_2(\mathbb{C})$ is not a density matrix. -/
theorem exists_not_isDensityMatrix_fin_two :
    ∃ ρ : Matrix (Fin 2) (Fin 2) ℂ, ¬ ρ.IsDensityMatrix := by
  refine ⟨0, ?_⟩
  simp [Matrix.isDensityMatrix_iff]

end StatesAndHermitian

section HilbertSchmidtInner

variable {ι : Type*} [Fintype ι]

/-- The Hilbert–Schmidt inner product
$\langle A, B \rangle_{\mathrm{HS}} := \mathrm{Tr}(A^\dagger B)$ on finite-dimensional
complex matrices $M_d(\mathbb{C})$, antilinear in the first argument and linear in the second. -/
def hilbertSchmidtInner (A B : Matrix ι ι ℂ) : ℂ :=
  (Aᴴ * B).trace

/-- Definitional unfolding of `hilbertSchmidtInner`. -/
lemma hilbertSchmidtInner_def (A B : Matrix ι ι ℂ) :
    hilbertSchmidtInner A B = (Aᴴ * B).trace := by
  rfl

section FrobeniusInner

open scoped InnerProductSpace Matrix.Norms.Frobenius

/-- The Hilbert–Schmidt inner product coincides with the canonical Frobenius inner product on
$M_d(\mathbb{C})$. -/
theorem hilbertSchmidtInner_eq_frobenius_inner (A B : Matrix ι ι ℂ) :
    hilbertSchmidtInner A B = ⟪A, B⟫_ℂ := by
  rw [hilbertSchmidtInner_def, Matrix.frobenius_inner_eq_trace_conjTranspose_mul]

end FrobeniusInner

/-- Zero on the left of `hilbertSchmidtInner`. -/
@[simp]
lemma hilbertSchmidtInner_zero_left (B : Matrix ι ι ℂ) :
    hilbertSchmidtInner 0 B = 0 := by
  simp [hilbertSchmidtInner]

/-- Zero on the right of `hilbertSchmidtInner`. -/
@[simp]
lemma hilbertSchmidtInner_zero_right (A : Matrix ι ι ℂ) :
    hilbertSchmidtInner A 0 = 0 := by
  simp [hilbertSchmidtInner]

/-- Left additivity of `hilbertSchmidtInner`. -/
lemma hilbertSchmidtInner_add_left (A₁ A₂ B : Matrix ι ι ℂ) :
    hilbertSchmidtInner (A₁ + A₂) B = hilbertSchmidtInner A₁ B + hilbertSchmidtInner A₂ B := by
  simp [hilbertSchmidtInner, Matrix.conjTranspose_add, add_mul, Matrix.trace_add]

/-- Right additivity of `hilbertSchmidtInner`. -/
lemma hilbertSchmidtInner_add_right (A B₁ B₂ : Matrix ι ι ℂ) :
    hilbertSchmidtInner A (B₁ + B₂) = hilbertSchmidtInner A B₁ + hilbertSchmidtInner A B₂ := by
  simp [hilbertSchmidtInner, mul_add, Matrix.trace_add]

/-- Left conjugate-scalar linearity of `hilbertSchmidtInner`. -/
lemma hilbertSchmidtInner_smul_left (c : ℂ) (A B : Matrix ι ι ℂ) :
    hilbertSchmidtInner (c • A) B = starRingEnd ℂ c * hilbertSchmidtInner A B := by
  simp [hilbertSchmidtInner, Matrix.conjTranspose_smul, Matrix.trace_smul]

/-- Right scalar linearity of `hilbertSchmidtInner`. -/
lemma hilbertSchmidtInner_smul_right (c : ℂ) (A B : Matrix ι ι ℂ) :
    hilbertSchmidtInner A (c • B) = c * hilbertSchmidtInner A B := by
  simp [hilbertSchmidtInner, Matrix.trace_smul]

/-- Left finite-sum expansion of `hilbertSchmidtInner`. -/
lemma hilbertSchmidtInner_sum_left {κ : Type*} (s : Finset κ) (f : κ → Matrix ι ι ℂ)
    (B : Matrix ι ι ℂ) :
    hilbertSchmidtInner (∑ i ∈ s, f i) B = ∑ i ∈ s, hilbertSchmidtInner (f i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, hilbertSchmidtInner_add_left, Finset.sum_insert ha, ih]

/-- Right finite-sum expansion of `hilbertSchmidtInner`. -/
lemma hilbertSchmidtInner_sum_right {κ : Type*} (A : Matrix ι ι ℂ) (s : Finset κ)
    (f : κ → Matrix ι ι ℂ) :
    hilbertSchmidtInner A (∑ i ∈ s, f i) = ∑ i ∈ s, hilbertSchmidtInner A (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, hilbertSchmidtInner_add_right, Finset.sum_insert ha, ih]

/-- Conjugate symmetry of `hilbertSchmidtInner`:
$\langle B, A \rangle_{\mathrm{HS}} = \overline{\langle A, B \rangle_{\mathrm{HS}}}$. -/
theorem hilbertSchmidtInner_conj_symm (A B : Matrix ι ι ℂ) :
    hilbertSchmidtInner B A = starRingEnd ℂ (hilbertSchmidtInner A B) := by
  have h1 : (Aᴴ * B)ᴴ = Bᴴ * A := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [hilbertSchmidtInner_def, hilbertSchmidtInner_def, ← RCLike.star_def,
    ← Matrix.trace_conjTranspose, h1]

/-- For a Hermitian first argument $A^\dagger = A$, the Hilbert–Schmidt inner product simplifies to
$\langle A, B \rangle_{\mathrm{HS}} = \mathrm{Tr}(AB)$. -/
lemma hilbertSchmidtInner_eq_trace_mul_of_isHermitian {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (B : Matrix ι ι ℂ) :
    hilbertSchmidtInner A B = (A * B).trace := by
  rw [hilbertSchmidtInner_def, hA.eq]

/-- For two Hermitian operators $A, B \in \mathrm{Herm}(\mathcal{H})$, their
Hilbert–Schmidt inner product is real. -/
theorem hilbertSchmidtInner_im_eq_zero_of_isHermitian {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (hilbertSchmidtInner A B).im = 0 := by
  have hsym := hilbertSchmidtInner_conj_symm A B
  rw [hilbertSchmidtInner_eq_trace_mul_of_isHermitian hB,
    hilbertSchmidtInner_eq_trace_mul_of_isHermitian hA, Matrix.trace_mul_comm B A] at hsym
  have him := congrArg Complex.im hsym
  simp only [Complex.conj_im] at him
  rw [hilbertSchmidtInner_eq_trace_mul_of_isHermitian hA]
  linarith

/-- Entrywise norm-squared formula
$\langle A, A \rangle_{\mathrm{HS}} = \sum_{r,s} \|A_{rs}\|^2$. -/
theorem hilbertSchmidtInner_self_eq_sum_normSq (A : Matrix ι ι ℂ) :
    hilbertSchmidtInner A A = ∑ r : ι, ∑ s : ι, (Complex.normSq (A r s) : ℂ) := by
  simp only [hilbertSchmidtInner_def, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply, RCLike.star_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  rw [mul_comm, Complex.mul_conj]

/-- Nonnegativity of $\mathrm{Re}\langle A, A \rangle_{\mathrm{HS}} \ge 0$ and vanishing imaginary
part $\mathrm{Im}\langle A, A \rangle_{\mathrm{HS}} = 0$. -/
theorem hilbertSchmidtInner_self_re_nonneg (A : Matrix ι ι ℂ) :
    0 ≤ (hilbertSchmidtInner A A).re ∧ (hilbertSchmidtInner A A).im = 0 := by
  rw [hilbertSchmidtInner_self_eq_sum_normSq]
  have hre : (∑ r : ι, ∑ s : ι, (Complex.normSq (A r s) : ℂ)).re =
      ∑ r : ι, ∑ s : ι, Complex.normSq (A r s) := by
    simp
  have him : (∑ r : ι, ∑ s : ι, (Complex.normSq (A r s) : ℂ)).im = 0 := by
    simp
  rw [hre, him]
  exact ⟨Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => Complex.normSq_nonneg _, rfl⟩

/-- Positive definiteness: $\langle A, A \rangle_{\mathrm{HS}} = 0$ if and only if $A = 0$. -/
theorem hilbertSchmidtInner_self_eq_zero_iff (A : Matrix ι ι ℂ) :
    hilbertSchmidtInner A A = 0 ↔ A = 0 := by
  constructor
  · intro h0
    have hre : (hilbertSchmidtInner A A).re = 0 := by rw [h0]; simp
    rw [hilbertSchmidtInner_self_eq_sum_normSq] at hre
    have hre' : ∑ r : ι, ∑ s : ι, Complex.normSq (A r s) = 0 := by
      simpa using hre
    rw [Fintype.sum_eq_zero_iff_of_nonneg (fun r =>
      Fintype.sum_nonneg fun s => Complex.normSq_nonneg _)] at hre'
    ext r s
    have hrs : ∑ s' : ι, Complex.normSq (A r s') = 0 := congr_fun hre' r
    rw [Fintype.sum_eq_zero_iff_of_nonneg (fun s' => Complex.normSq_nonneg _)] at hrs
    exact Complex.normSq_eq_zero.mp (congr_fun hrs s)
  · rintro rfl
    simp

/-- The complex vector space dimension of $\mathrm{End}_{\mathbb{C}}(M_d(\mathbb{C}))$ is
$d^4$, where $d = \mathrm{Fintype.card}\;\iota$. -/
theorem finrank_end_matrix_eq_pow_four :
    Module.finrank ℂ (Module.End ℂ (Matrix ι ι ℂ)) = Fintype.card ι ^ 4 := by
  rw [Module.finrank_linearMap ℂ ℂ (Matrix ι ι ℂ) (Matrix ι ι ℂ),
    Module.finrank_matrix, Module.finrank_self, mul_one]
  ring

end HilbertSchmidtInner

section OrthonormalBasis

variable {ι κ : Type*} [Fintype ι]

/-- The dual coframe linear functional $\theta^\mu(X) := \langle h_\mu, X \rangle_{\mathrm{HS}}$
associated to an operator family $\{h_\mu\}$. -/
def coframe (h : κ → Matrix ι ι ℂ) (μ : κ) : Matrix ι ι ℂ →ₗ[ℂ] ℂ where
  toFun X := hilbertSchmidtInner (h μ) X
  map_add' X Y := hilbertSchmidtInner_add_right (h μ) X Y
  map_smul' c X := hilbertSchmidtInner_smul_right c (h μ) X

/-- Evaluation lemma for `coframe`. -/
@[simp, grind =]
lemma coframe_apply (h : κ → Matrix ι ι ℂ) (μ : κ) (X : Matrix ι ι ℂ) :
    coframe h μ X = hilbertSchmidtInner (h μ) X := by
  rfl

variable [Fintype κ] [DecidableEq κ]

/-- A family $\{h_\mu\}_{\mu \in \kappa}$ in $M_d(\mathbb{C})$ is a Hilbert–Schmidt
orthonormal basis if $|\kappa| = d^2$ and
$\langle h_\mu, h_\nu \rangle_{\mathrm{HS}} = \delta_{\mu\nu}$. -/
def IsHSOrthonormalBasis (h : κ → Matrix ι ι ℂ) : Prop :=
  Fintype.card κ = Fintype.card ι ^ 2 ∧
    ∀ μ ν : κ, hilbertSchmidtInner (h μ) (h ν) = if μ = ν then 1 else 0

/-- A family $\{h_\mu\}_{\mu \in \kappa}$ is a Hermitian Hilbert–Schmidt orthonormal basis if it
is Hilbert–Schmidt orthonormal and every $h_\mu$ is Hermitian ($h_\mu^\dagger = h_\mu$). -/
def IsHermitianHSBasis (h : κ → Matrix ι ι ℂ) : Prop :=
  IsHSOrthonormalBasis h ∧ ∀ μ : κ, (h μ).IsHermitian

/-- Unfolding lemma for `IsHSOrthonormalBasis`. -/
@[simp, grind =]
lemma isHSOrthonormalBasis_iff (h : κ → Matrix ι ι ℂ) :
    IsHSOrthonormalBasis h ↔
      Fintype.card κ = Fintype.card ι ^ 2 ∧
        ∀ μ ν : κ, hilbertSchmidtInner (h μ) (h ν) = if μ = ν then 1 else 0 := by
  rfl

/-- Unfolding lemma for `IsHermitianHSBasis`. -/
@[simp, grind =]
lemma isHermitianHSBasis_iff (h : κ → Matrix ι ι ℂ) :
    IsHermitianHSBasis h ↔ IsHSOrthonormalBasis h ∧ ∀ μ : κ, (h μ).IsHermitian := by
  rfl

/-- Cardinality of the index type of a Hilbert–Schmidt orthonormal basis: $|\kappa| = d^2$. -/
lemma IsHSOrthonormalBasis.card_eq {h : κ → Matrix ι ι ℂ} (hh : IsHSOrthonormalBasis h) :
    Fintype.card κ = Fintype.card ι ^ 2 := by
  exact hh.1

/-- Orthonormality relation $\langle h_\mu, h_\nu \rangle_{\mathrm{HS}} = \delta_{\mu\nu}$. -/
lemma IsHSOrthonormalBasis.hilbertSchmidtInner_eq {h : κ → Matrix ι ι ℂ}
    (hh : IsHSOrthonormalBasis h) (μ ν : κ) :
    hilbertSchmidtInner (h μ) (h ν) = if μ = ν then 1 else 0 := by
  exact hh.2 μ ν

/-- Underlying `IsHSOrthonormalBasis` of a Hermitian Hilbert–Schmidt basis. -/
lemma IsHermitianHSBasis.isHSOrthonormalBasis {h : κ → Matrix ι ι ℂ}
    (hh : IsHermitianHSBasis h) :
    IsHSOrthonormalBasis h := by
  exact hh.1

/-- Every element of a `IsHermitianHSBasis` is Hermitian. -/
lemma IsHermitianHSBasis.isHermitian {h : κ → Matrix ι ι ℂ} (hh : IsHermitianHSBasis h)
    (μ : κ) :
    (h μ).IsHermitian := by
  exact hh.2 μ

/-- Biorthogonality of the coframe with respect to an orthonormal basis:
$\theta^\mu(h_\nu) = \delta^\mu{}_\nu$. -/
theorem coframe_apply_basis {h : κ → Matrix ι ι ℂ} (hh : IsHSOrthonormalBasis h) (μ ν : κ) :
    coframe h μ (h ν) = if μ = ν then 1 else 0 := by
  exact hh.2 μ ν

/-- Any Hilbert–Schmidt orthonormal family is $\mathbb{C}$-linearly independent. -/
theorem IsHSOrthonormalBasis.linearIndependent {h : κ → Matrix ι ι ℂ}
    (hh : IsHSOrthonormalBasis h) :
    LinearIndependent ℂ h := by
  rw [Fintype.linearIndependent_iff]
  intro c hc μ
  have hinner := congrArg (coframe h μ) hc
  rw [map_sum, map_zero] at hinner
  simp only [map_smul, coframe_apply_basis hh, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hinner
  exact hinner

/-- Every operator $X \in M_d(\mathbb{C})$ expands uniquely in an orthonormal basis as
$X = \sum_{\mu} \theta^\mu(X)\, h_\mu$. -/
theorem eq_sum_coframe_smul {h : κ → Matrix ι ι ℂ} (hh : IsHSOrthonormalBasis h)
    (X : Matrix ι ι ℂ) :
    X = ∑ μ : κ, coframe h μ X • h μ := by
  rcases isEmpty_or_nonempty ι with hemp | hne
  · have hsub : Subsingleton (Matrix ι ι ℂ) := ⟨fun A B => by ext i; exact hemp.elim i⟩
    exact Subsingleton.elim _ _
  · have hne_κ : Nonempty κ := Fintype.card_pos_iff.mp (by
      rw [hh.1]
      exact pow_pos Fintype.card_pos 2)
    have hli := hh.linearIndependent
    have hcard : Module.finrank ℂ (Matrix ι ι ℂ) = Fintype.card κ := by
      rw [Module.finrank_matrix, Module.finrank_self, mul_one, hh.1, sq]
    have htop : Submodule.span ℂ (Set.range h) = ⊤ :=
      hli.span_eq_top_of_card_eq_finrank hcard.symm
    have hmem : X ∈ Submodule.span ℂ (Set.range h) := by
      rw [htop]
      exact Submodule.mem_top
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
    obtain ⟨c, rfl⟩ := hmem
    rw [Finsupp.sum_fintype c (fun i a => a • h i) (fun _ => zero_smul _ _)]
    refine Finset.sum_congr rfl fun μ _ => ?_
    congr 1
    rw [map_sum]
    simp only [map_smul, coframe_apply_basis hh, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Uniqueness of expansion coefficients: $X = \sum_\mu c^\mu h_\mu$ if and only if
$c^\mu = \theta^\mu(X)$ for all $\mu$. -/
theorem eq_sum_iff_eq_coframe {h : κ → Matrix ι ι ℂ} (hh : IsHSOrthonormalBasis h)
    (X : Matrix ι ι ℂ) (c : κ → ℂ) :
    X = ∑ μ : κ, c μ • h μ ↔ ∀ μ : κ, c μ = coframe h μ X := by
  constructor
  · intro hX μ
    rw [hX, map_sum]
    simp only [map_smul, coframe_apply_basis hh, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  · intro hc
    conv_lhs => rw [eq_sum_coframe_smul hh X]
    refine Finset.sum_congr rfl fun μ _ => by rw [hc μ]

/-- Component representation of the Hilbert–Schmidt inner product:
$\langle X, Y \rangle_{\mathrm{HS}} = \sum_{\mu} \overline{X^\mu} Y^\mu$. -/
theorem hilbertSchmidtInner_eq_sum_coframe {h : κ → Matrix ι ι ℂ} (hh : IsHSOrthonormalBasis h)
    (X Y : Matrix ι ι ℂ) :
    hilbertSchmidtInner X Y = ∑ μ : κ, starRingEnd ℂ (coframe h μ X) * coframe h μ Y := by
  conv_lhs => rw [eq_sum_coframe_smul hh X]
  rw [hilbertSchmidtInner_sum_left]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [hilbertSchmidtInner_smul_left, ← coframe_apply]

section FrobeniusBasis

open scoped InnerProductSpace Matrix.Norms.Frobenius

private lemma frobenius_smul_eq (c : ℂ) (A : Matrix ι ι ℂ) :
    @HSMul.hSMul ℂ (Matrix ι ι ℂ) (Matrix ι ι ℂ)
      (@instHSMul ℂ (Matrix ι ι ℂ) Matrix.frobeniusInnerProductSpace.toSMul) c A = c • A := by
  refine ext_inner_right ℂ fun B => ?_
  have h1 : ⟪@HSMul.hSMul ℂ (Matrix ι ι ℂ) (Matrix ι ι ℂ)
      (@instHSMul ℂ (Matrix ι ι ℂ) Matrix.frobeniusInnerProductSpace.toSMul) c A, B⟫_ℂ =
      starRingEnd ℂ c * ⟪A, B⟫_ℂ :=
    @inner_smul_left ℂ (Matrix ι ι ℂ) _ _ Matrix.frobeniusInnerProductSpace A B c
  rw [h1, ← hilbertSchmidtInner_eq_frobenius_inner, ← hilbertSchmidtInner_eq_frobenius_inner,
    hilbertSchmidtInner_smul_left]

/-- A Hilbert–Schmidt orthonormal basis is `Orthonormal` over $\mathbb{C}$ with respect to the
canonical Frobenius inner product. -/
theorem IsHSOrthonormalBasis.orthonormal {h : κ → Matrix ι ι ℂ}
    (hh : IsHSOrthonormalBasis h) :
    Orthonormal ℂ h := by
  rw [orthonormal_iff_ite]
  intro μ ν
  rw [← hilbertSchmidtInner_eq_frobenius_inner]
  exact hh.2 μ ν

/-- Promotion of a `IsHSOrthonormalBasis` to a canonical `OrthonormalBasis κ ℂ (Matrix ι ι ℂ)`
with respect to the Frobenius inner product. -/
noncomputable def IsHSOrthonormalBasis.toOrthonormalBasis {h : κ → Matrix ι ι ℂ}
    (hh : IsHSOrthonormalBasis h) :
    OrthonormalBasis κ ℂ (Matrix ι ι ℂ) :=
  let e : @LinearEquiv ℂ ℂ _ _ (RingHom.id ℂ) (RingHom.id ℂ) _ _
      (Matrix ι ι ℂ) (EuclideanSpace ℂ κ)
      Matrix.frobeniusNormedAddCommGroup.toAddCommMonoid _
      Matrix.frobeniusInnerProductSpace.toModule _ :=
    @LinearEquiv.mk ℂ ℂ _ _ (RingHom.id ℂ) (RingHom.id ℂ) _ _
      (Matrix ι ι ℂ) (EuclideanSpace ℂ κ)
      Matrix.frobeniusNormedAddCommGroup.toAddCommMonoid _
      Matrix.frobeniusInnerProductSpace.toModule _
      (@LinearMap.mk ℂ ℂ _ _ (RingHom.id ℂ)
        (Matrix ι ι ℂ) (EuclideanSpace ℂ κ)
        Matrix.frobeniusNormedAddCommGroup.toAddCommMonoid _
        Matrix.frobeniusInnerProductSpace.toModule _
        ⟨fun X => WithLp.toLp 2 (fun μ => coframe h μ X),
          fun X Y => PiLp.ext fun μ => map_add (coframe h μ) X Y⟩
        fun c X => by
          change WithLp.toLp 2 (fun μ => coframe h μ _) =
            c • WithLp.toLp 2 (fun μ => coframe h μ X)
          rw [frobenius_smul_eq]
          exact PiLp.ext fun μ => map_smul (coframe h μ) c X)
      (fun v => ∑ μ : κ, v.ofLp μ • h μ)
      (fun X => (eq_sum_coframe_smul hh X).symm)
      (fun v => PiLp.ext fun μ => by
        change coframe h μ (∑ ν : κ, v.ofLp ν • h ν) = v.ofLp μ
        rw [map_sum]
        simp [hh.hilbertSchmidtInner_eq])
  OrthonormalBasis.ofRepr <| e.isometryOfInner fun X Y => by
    rw [← hilbertSchmidtInner_eq_frobenius_inner, hilbertSchmidtInner_eq_sum_coframe hh X Y,
      PiLp.inner_apply]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp [e, mul_comm]

/-- Coercion of `IsHSOrthonormalBasis.toOrthonormalBasis` recovers the underlying family `h`. -/
@[simp]
theorem IsHSOrthonormalBasis.coe_toOrthonormalBasis {h : κ → Matrix ι ι ℂ}
    (hh : IsHSOrthonormalBasis h) :
    ⇑hh.toOrthonormalBasis = h := by
  ext μ r s
  rw [IsHSOrthonormalBasis.toOrthonormalBasis, OrthonormalBasis.coe_ofRepr]
  change (∑ x : κ, (EuclideanSpace.single μ (1 : ℂ)).ofLp x • h x) r s = h μ r s
  simp only [PiLp.single_apply, ite_smul, one_smul, zero_smul, Matrix.sum_apply]
  rw [Finset.sum_eq_single μ]
  · simp
  · intro c _ hc
    simp [hc]
  · simp

end FrobeniusBasis

/-- Basis expansion of the Hermitian adjoint $X^\dagger$ in a Hermitian Hilbert–Schmidt
orthonormal basis: $X^\dagger = \sum_{\nu} \overline{\theta^\nu(X)}\, h_\nu$. -/
theorem conjTranspose_eq_sum_coframe {h : κ → Matrix ι ι ℂ} (hh : IsHermitianHSBasis h)
    (X : Matrix ι ι ℂ) :
    Xᴴ = ∑ ν : κ, starRingEnd ℂ (coframe h ν X) • h ν := by
  conv_lhs => rw [eq_sum_coframe_smul hh.1 X]
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Matrix.conjTranspose_smul, (hh.2 ν).eq, RCLike.star_def]

/-- In a Hermitian Hilbert–Schmidt orthonormal basis, every Hermitian operator has real
expansion coefficients ($\mathrm{Im}\,\theta^\mu(X) = 0$ and
$\overline{\theta^\mu(X)} = \theta^\mu(X)$). -/
theorem coframe_im_eq_zero_of_isHermitian {h : κ → Matrix ι ι ℂ} (hh : IsHermitianHSBasis h)
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian) (μ : κ) :
    (coframe h μ X).im = 0 := by
  exact hilbertSchmidtInner_im_eq_zero_of_isHermitian (hh.2 μ) hX

/-- Conjugate invariance of coframe coefficients of a Hermitian operator in a Hermitian
orthonormal basis: $\overline{\theta^\mu(X)} = \theta^\mu(X)$. -/
theorem starRingEnd_coframe_of_isHermitian {h : κ → Matrix ι ι ℂ} (hh : IsHermitianHSBasis h)
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian) (μ : κ) :
    starRingEnd ℂ (coframe h μ X) = coframe h μ X := by
  rw [Complex.conj_eq_iff_im]
  exact coframe_im_eq_zero_of_isHermitian hh hX μ

/-- In a Hermitian Hilbert–Schmidt orthonormal basis, the Hilbert–Schmidt inner product of two
Hermitian operators reduces to the real Euclidean inner product of their real coordinates:
$\mathrm{Re}\langle X, Y \rangle_{\mathrm{HS}} = \sum_\mu \mathrm{Re}(\theta^\mu(X))\,
\mathrm{Re}(\theta^\mu(Y))$. -/
theorem hilbertSchmidtInner_re_of_isHermitian {h : κ → Matrix ι ι ℂ} (hh : IsHermitianHSBasis h)
    {X Y : Matrix ι ι ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    (hilbertSchmidtInner X Y).re = ∑ μ : κ, (coframe h μ X).re * (coframe h μ Y).re := by
  rw [hilbertSchmidtInner_eq_sum_coframe hh.1 X Y, Complex.re_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [starRingEnd_coframe_of_isHermitian hh hX μ, Complex.mul_re,
    coframe_im_eq_zero_of_isHermitian hh hX μ, coframe_im_eq_zero_of_isHermitian hh hY μ,
    mul_zero, sub_zero]

end OrthonormalBasis

section AdaptedBasis

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Zero κ]

/-- An adapted Hermitian Hilbert–Schmidt orthonormal basis is a Hermitian orthonormal basis
$\{h_\mu\}_{\mu \in \kappa}$ on a nonempty Hilbert space ($d \ge 1$) whose $0$-th element is the
normalized identity $h_0 = \frac{1}{\sqrt{d}}\mathbb{I}$. -/
def IsAdaptedHermitianHSBasis (h : κ → Matrix ι ι ℂ) : Prop :=
  Nonempty ι ∧ IsHermitianHSBasis h ∧
    h 0 = ((1 / Real.sqrt (Fintype.card ι) : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)

/-- Unfolding lemma for `IsAdaptedHermitianHSBasis`. -/
@[simp, grind =]
lemma isAdaptedHermitianHSBasis_iff (h : κ → Matrix ι ι ℂ) :
    IsAdaptedHermitianHSBasis h ↔
      Nonempty ι ∧ IsHermitianHSBasis h ∧
        h 0 = ((1 / Real.sqrt (Fintype.card ι) : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
  rfl

/-- An adapted Hermitian Hilbert–Schmidt basis lives on a nonempty index type ($d \ge 1$). -/
lemma IsAdaptedHermitianHSBasis.nonempty {h : κ → Matrix ι ι ℂ}
    (hh : IsAdaptedHermitianHSBasis h) :
    Nonempty ι := by
  exact hh.1

/-- Underlying `IsHermitianHSBasis` of an adapted Hermitian Hilbert–Schmidt basis. -/
lemma IsAdaptedHermitianHSBasis.isHermitianHSBasis {h : κ → Matrix ι ι ℂ}
    (hh : IsAdaptedHermitianHSBasis h) :
    IsHermitianHSBasis h := by
  exact hh.2.1

/-- Underlying `IsHSOrthonormalBasis` of an adapted Hermitian Hilbert–Schmidt basis. -/
lemma IsAdaptedHermitianHSBasis.isHSOrthonormalBasis {h : κ → Matrix ι ι ℂ}
    (hh : IsAdaptedHermitianHSBasis h) :
    IsHSOrthonormalBasis h := by
  exact hh.2.1.1

/-- Identity normalization $h_0 = \frac{1}{\sqrt{d}}\mathbb{I}$ in an adapted Hermitian basis. -/
lemma IsAdaptedHermitianHSBasis.zero_eq {h : κ → Matrix ι ι ℂ}
    (hh : IsAdaptedHermitianHSBasis h) :
    h 0 = ((1 / Real.sqrt (Fintype.card ι) : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
  exact hh.2.2

/-- In an adapted Hermitian basis, $\mathrm{Tr}(h_0) = \sqrt{d}$. -/
theorem IsAdaptedHermitianHSBasis.trace_zero_eq_sqrt {h : κ → Matrix ι ι ℂ}
    (hh : IsAdaptedHermitianHSBasis h) :
    (h 0).trace = (Real.sqrt (Fintype.card ι) : ℂ) := by
  obtain ⟨hne, _, hh0⟩ := hh
  have hd_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_ne : Real.sqrt (Fintype.card ι) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
  rw [hh0, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
  norm_cast
  calc
    1 / Real.sqrt (Fintype.card ι) * (Fintype.card ι : ℝ)
      = (Real.sqrt (Fintype.card ι) * Real.sqrt (Fintype.card ι)) /
          Real.sqrt (Fintype.card ι) := by
          rw [Real.mul_self_sqrt hd_pos.le]
          ring
    _ = Real.sqrt (Fintype.card ι) := mul_div_cancel_right₀ _ hsqrt_ne

/-- In an adapted Hermitian basis, every non-identity basis element $h_i$ ($i \neq 0$) is
automatically traceless: $\mathrm{Tr}(h_i) = 0$. -/
theorem IsAdaptedHermitianHSBasis.trace_eq_zero_of_ne_zero {h : κ → Matrix ι ι ℂ}
    (hh : IsAdaptedHermitianHSBasis h) {i : κ} (hi : i ≠ 0) :
    (h i).trace = 0 := by
  obtain ⟨hne, hbasis, hh0⟩ := hh
  have hd_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have horth : hilbertSchmidtInner (h 0) (h i) = 0 := by
    rw [hbasis.1.2 0 i, ite_eq_right_iff]
    intro h0i
    exact absurd h0i.symm hi
  rw [hilbertSchmidtInner_eq_trace_mul_of_isHermitian (hbasis.2 0), hh0,
    Matrix.smul_mul, one_mul, Matrix.trace_smul, smul_eq_mul] at horth
  have hc_ne : ((1 / Real.sqrt (Fintype.card ι) : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    exact one_div_ne_zero (Real.sqrt_pos.mpr hd_pos).ne'
  exact (mul_eq_zero.mp horth).resolve_left hc_ne

/-- In an adapted Hermitian basis, the trace of any operator $X$ is determined by its identity
component via $\mathrm{Tr}(X) = \sqrt{d}\, X^0$. -/
theorem IsAdaptedHermitianHSBasis.trace_eq_sqrt_mul_coframe_zero {h : κ → Matrix ι ι ℂ}
    (hh : IsAdaptedHermitianHSBasis h) (X : Matrix ι ι ℂ) :
    X.trace = (Real.sqrt (Fintype.card ι) : ℂ) * coframe h 0 X := by
  conv_lhs => rw [eq_sum_coframe_smul hh.2.1.1 X]
  rw [Matrix.trace_sum, Finset.sum_eq_single 0]
  · rw [Matrix.trace_smul, smul_eq_mul, hh.trace_zero_eq_sqrt, mul_comm]
  · intro i _ hi
    rw [Matrix.trace_smul, smul_eq_mul, hh.trace_eq_zero_of_ne_zero hi, mul_zero]
  · intro h0
    exact absurd (Finset.mem_univ 0) h0

end AdaptedBasis

end Papers.arxiv_2607_04052
