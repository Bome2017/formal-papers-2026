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

public import Papers.arxiv_2607_04052.LindbladDynamics
public import TauCeti.LinearAlgebra.Matrix.Pauli
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Determinant

/-!
# Qubit Realization of the Universal Dissipative Tensor

This module formalizes Section 8 of *A Lie-Jordan Geometric Formulation of Lindblad Dynamics*
(`arXiv:2607.04052v1`), realizing the Lie–Jordan structure constants, the universal elementary
dissipative superoperators, and physical GKLS dissipative channels explicitly on the qubit
operator space $M_2(\mathbb{C})$ under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2607.04052».pauliMatrix`, `Papers.«arxiv-2607.04052».leviCivita3`,
  `Papers.«arxiv-2607.04052».pauliMatrix_mul_pauliMatrix`: the three Pauli matrices
  $\sigma_1, \sigma_2, \sigma_3$ built from `TauCeti.pauli`, the three-dimensional Levi-Civita
  symbol $\epsilon_{ab}{}^c$, and the product identity
  $\sigma_a \sigma_b = \delta_{ab}\mathbb{I} + \mathrm{i}\epsilon_{ab}{}^c \sigma_c$.
- `Papers.«arxiv-2607.04052».qubitBasis`,
  `Papers.«arxiv-2607.04052».isHSOrthonormalBasis_qubitBasis`,
  `Papers.«arxiv-2607.04052».isHermitianHSBasis_qubitBasis`,
  `Papers.«arxiv-2607.04052».isAdaptedHermitianHSBasis_qubitBasis`: the normalized Hermitian
  Hilbert–Schmidt basis $(h_0, h_1, h_2, h_3) =
  (\mathbb{I}/\sqrt{2}, \sigma_1/\sqrt{2}, \sigma_2/\sqrt{2}, \sigma_3/\sqrt{2})$ and proofs that
  it is an adapted Hermitian orthonormal basis on $M_2(\mathbb{C})$.
- `Papers.«arxiv-2607.04052».jordanStructConst_qubitBasis_zero_zero_zero`,
  `Papers.«arxiv-2607.04052».jordanStructConst_qubitBasis_zero_succ_succ`,
  `Papers.«arxiv-2607.04052».jordanStructConst_qubitBasis_succ_succ_zero`,
  `Papers.«arxiv-2607.04052».lieStructConst_qubitBasis_succ_succ_succ`: complete evaluation of all
  Jordan and Lie structure constants $B_{\mu\nu}{}^\lambda$ and $C_{\mu\nu}{}^\lambda$ for a
  qubit.
- `Papers.«arxiv-2607.04052».elementaryDissipator_qubitBasis_zero_zero`,
  `Papers.«arxiv-2607.04052».elementaryDissipator_qubitBasis_succ_zero`,
  `Papers.«arxiv-2607.04052».elementaryDissipator_qubitBasis_zero_succ`,
  `Papers.«arxiv-2607.04052».elementaryDissipator_qubitBasis_succ_succ_zero`,
  `Papers.«arxiv-2607.04052».elementaryDissipator_qubitBasis_succ_succ_succ`: explicit formulas
  for all universal elementary dissipative blocks $\mathcal{D}_{\mu\nu}$ on $M_2(\mathbb{C})$.
- `Papers.«arxiv-2607.04052».superOpMatrix`, `Papers.«arxiv-2607.04052».blochState`: matrix
  representation of a superoperator in an operator basis and Bloch-vector parametrization
  $\rho = \frac{1}{2}(\mathbb{I} + r_a \sigma_a) = \frac{1}{\sqrt{2}}(h_0 + r_a h_a)$.
- `Papers.«arxiv-2607.04052».dephasingJumpOp`, `Papers.«arxiv-2607.04052».dephasingDissipator`,
  `Papers.«arxiv-2607.04052».superOpMatrix_dephasingDissipator`,
  `Papers.«arxiv-2607.04052».hasDerivAt_bloch_dephasing`: pure-dephasing GKLS dissipator, its
  $4 \times 4$ matrix representation, unitality, and differential Bloch equations.
- `Papers.«arxiv-2607.04052».amplitudeDampingJumpOp`,
  `Papers.«arxiv-2607.04052».amplitudeDampingDissipator`,
  `Papers.«arxiv-2607.04052».superOpMatrix_amplitudeDampingDissipator`,
  `Papers.«arxiv-2607.04052».amplitudeDampingDissipator_one_ne_zero`,
  `Papers.«arxiv-2607.04052».hasDerivAt_bloch_amplitudeDamping`: amplitude-damping GKLS
  dissipator, its decomposition into universal blocks, its $4 \times 4$ matrix representation,
  non-unitality, and affine differential Bloch equations.

## Source correspondence

- `paper-arxiv.tex` (`\label{Sec:QubitRealization}`):
  - Subsection 8.1, Equations `\eqref{eq:qubit-HS-basis}`, `\eqref{eq:qubit-ordered-products}`,
    `\eqref{eq:qubit-B-constants}`, `\eqref{eq:qubit-C-constants}`: `pauliMatrix`, `leviCivita3`,
    `leviCivita3_eq_basis_det`, `pauliMatrix_mul_pauliMatrix`, `qubitBasis`,
    `isHSOrthonormalBasis_qubitBasis`, `isHermitianHSBasis_qubitBasis`,
    `isAdaptedHermitianHSBasis_qubitBasis`, `qubitBasis_zero_mul_zero`,
    `qubitBasis_zero_mul_succ`, `qubitBasis_succ_mul_zero`, `qubitBasis_succ_mul_succ`,
    `jordanStructConst_qubitBasis_zero_zero_zero`,
    `jordanStructConst_qubitBasis_zero_zero_succ`,
    `jordanStructConst_qubitBasis_zero_succ_zero`,
    `jordanStructConst_qubitBasis_succ_zero_zero`,
    `jordanStructConst_qubitBasis_zero_succ_succ`,
    `jordanStructConst_qubitBasis_succ_zero_succ`,
    `jordanStructConst_qubitBasis_succ_succ_zero`,
    `jordanStructConst_qubitBasis_succ_succ_succ`,
    `lieStructConst_qubitBasis_succ_succ_succ`, `lieStructConst_qubitBasis_zero_left`,
    `lieStructConst_qubitBasis_zero_mid`, `lieStructConst_qubitBasis_zero_right`.
  - Subsection 8.2, Proposition Universal qubit blocks (`\eqref{eq:qubit-universal-D-blocks}`,
    `\eqref{eq:qubit-Dab-action}`, `\eqref{eq:qubit-Dab-h0}`, `\eqref{eq:qubit-Dab-hc}`) and
    trace/Hermitian checks: `elementaryDissipator_qubitBasis_zero_zero`,
    `elementaryDissipator_qubitBasis_succ_zero`, `elementaryDissipator_qubitBasis_zero_succ`,
    `elementaryDissipator_qubitBasis_succ_succ_zero`,
    `elementaryDissipator_qubitBasis_succ_succ_succ`,
    `universalDissipatorTensor_qubitBasis_zero`,
    `conjTranspose_elementaryDissipator_qubitBasis_succ`.
  - Subsection 8.3, Equations `\eqref{eq:qubit-dephasing-L}`, `\eqref{eq:dephasing-basis-action}`,
    `\eqref{eq:dephasing-matrix}`, `\eqref{eq:qubit-Bloch-expansion}`,
    `\eqref{eq:dephasing-Bloch-equations}`: `superOpMatrix`, `dephasingJumpOp`,
    `dephasingJumpOp_eq_pauli`, `dephasingDissipator`,
    `dephasingDissipator_eq_smul_elementaryDissipator`,
    `dephasingDissipator_qubitBasis_zero`, `dephasingDissipator_qubitBasis_one`,
    `dephasingDissipator_qubitBasis_two`, `dephasingDissipator_qubitBasis_three`,
    `superOpMatrix_dephasingDissipator`, `dephasingDissipator_one`, `blochState`,
    `blochState_eq_pauli`, `blochState_eq_qubitBasis`, `dephasingDissipator_blochState`,
    `hasDerivAt_bloch_dephasing`.
  - Subsection 8.4, Equations `\eqref{eq:amplitude-damping-L}`,
    `\eqref{eq:amplitude-damping-D-decomposition}`, `\eqref{eq:amplitude-damping-basis-action}`,
    `\eqref{eq:amplitude-damping-matrix}`, `\eqref{eq:amplitude-damping-Bloch-equations}`:
    `amplitudeDampingJumpOp`, `amplitudeDampingJumpOp_eq_qubitBasis`,
    `coframe_qubitBasis_zero_amplitudeDampingJumpOp`,
    `coframe_qubitBasis_one_amplitudeDampingJumpOp`,
    `coframe_qubitBasis_two_amplitudeDampingJumpOp`,
    `coframe_qubitBasis_three_amplitudeDampingJumpOp`, `amplitudeDampingDissipator`,
    `amplitudeDampingDissipator_eq_elementaryDissipator`,
    `amplitudeDampingDissipator_qubitBasis_zero`, `amplitudeDampingDissipator_qubitBasis_one`,
    `amplitudeDampingDissipator_qubitBasis_two`, `amplitudeDampingDissipator_qubitBasis_three`,
    `superOpMatrix_amplitudeDampingDissipator`, `amplitudeDampingDissipator_one_ne_zero`,
    `amplitudeDampingDissipator_blochState`, `hasDerivAt_bloch_amplitudeDamping`,
    `im_superOpMatrix_dephasingDissipator`, `im_superOpMatrix_amplitudeDampingDissipator`.
-/

public section

namespace Papers.arxiv_2607_04052

open scoped Matrix ComplexConjugate

/-! ### Subsection 8.1: Pauli matrices, Levi-Civita tensor, and qubit Lie–Jordan structure -/

section QubitLieJordan

/-- The three Pauli matrices $\sigma_1, \sigma_2, \sigma_3 \in M_2(\mathbb{C})$ indexed by
`a : Fin 3`, defined via the canonical $\mathbb{R}$-linear Pauli map `TauCeti.pauli`. -/
noncomputable def pauliMatrix (a : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli (Pi.single a 1)

/-- Definitional unfolding of `pauliMatrix`. -/
lemma pauliMatrix_def (a : Fin 3) : pauliMatrix a = TauCeti.pauli (Pi.single a 1) := by
  rfl

/-- Every Pauli matrix $\sigma_a$ is Hermitian ($\sigma_a^\dagger = \sigma_a$). -/
theorem isHermitian_pauliMatrix (a : Fin 3) : (pauliMatrix a).IsHermitian :=
  TauCeti.isHermitian_pauli (Pi.single a 1)

/-- Every Pauli matrix $\sigma_a$ is traceless ($\mathrm{Tr}(\sigma_a) = 0$). -/
@[simp]
theorem trace_pauliMatrix (a : Fin 3) : (pauliMatrix a).trace = 0 :=
  TauCeti.trace_pauli (Pi.single a 1)

/-- Explicit diagonal decomposition $\sigma_3 = |0\rangle\langle 0| - |1\rangle\langle 1|$ for
`pauliMatrix 2`. -/
theorem pauliMatrix_two_eq :
    pauliMatrix 2 = Matrix.single 0 0 1 - Matrix.single 1 1 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliMatrix_def, TauCeti.pauli_apply, Matrix.single]

private lemma fin3_eq_sum_single (v : Fin 3 → ℝ) :
    v = ∑ c : Fin 3, v c • Pi.single c (1 : ℝ) := by
  ext i
  simp [Pi.single_apply]

private lemma pauli_eq_sum_pauliMatrix (v : Fin 3 → ℝ) :
    TauCeti.pauli v = ∑ c : Fin 3, (v c : ℂ) • pauliMatrix c := by
  conv_lhs => rw [fin3_eq_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul, pauliMatrix_def]
  ext i j
  simp [Complex.real_smul]

/-- The three-dimensional Levi-Civita symbol $\epsilon_{ab}{}^c \in \mathbb{R}$, defined as the
$c$-th coordinate of the cross product $e_a \times_3 e_b$ of standard basis vectors in
$\mathbb{R}^3$. -/
def leviCivita3 (a b c : Fin 3) : ℝ :=
  (crossProduct (Pi.single a (1 : ℝ)) (Pi.single b (1 : ℝ))) c

/-- Definitional unfolding of `leviCivita3`. -/
lemma leviCivita3_def (a b c : Fin 3) :
    leviCivita3 a b c = (crossProduct (Pi.single a (1 : ℝ)) (Pi.single b (1 : ℝ))) c := by
  rfl

/-- Identification of `leviCivita3` with the standard orientation determinant on $\mathbb{R}^3$. -/
theorem leviCivita3_eq_basis_det (a b c : Fin 3) :
    leviCivita3 a b c =
      (Pi.basisFun ℝ (Fin 3)).det ![Pi.single a 1, Pi.single b 1, Pi.single c 1] := by
  rw [Pi.basisFun_det_apply]
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [leviCivita3_def, cross_apply, Matrix.det_fin_three]

/-- Skew-symmetry of `leviCivita3` in its first two indices:
$\epsilon_{ba}{}^c = -\epsilon_{ab}{}^c$. -/
theorem leviCivita3_swap_left (a b c : Fin 3) :
    leviCivita3 b a c = -leviCivita3 a b c := by
  rw [leviCivita3_def, leviCivita3_def, ← cross_anticomm]
  rfl

/-- Skew-symmetry of `leviCivita3` in its last two indices:
$\epsilon_{ac}{}^b = -\epsilon_{ab}{}^c$. -/
theorem leviCivita3_swap_right (a b c : Fin 3) :
    leviCivita3 a c b = -leviCivita3 a b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [leviCivita3_def, cross_apply]

/-- Cyclic invariance of `leviCivita3`: $\epsilon_{bc}{}^a = \epsilon_{ab}{}^c$. -/
theorem leviCivita3_cycle (a b c : Fin 3) :
    leviCivita3 b c a = leviCivita3 a b c := by
  rw [leviCivita3_swap_right b a c, leviCivita3_swap_left a b c, neg_neg]

/-- Vanishing of `leviCivita3` when the first two indices coincide. -/
@[simp]
theorem leviCivita3_self_left (a c : Fin 3) : leviCivita3 a a c = 0 := by
  simp [leviCivita3_def, cross_self]

/-- Vanishing of `leviCivita3` when the last two indices coincide. -/
@[simp]
theorem leviCivita3_self_right (a b : Fin 3) : leviCivita3 a b b = 0 := by
  have h := leviCivita3_swap_right a b b
  linarith

/-- Vanishing of `leviCivita3` when the first and third indices coincide. -/
@[simp]
theorem leviCivita3_self_outer (a b : Fin 3) : leviCivita3 a b a = 0 := by
  rw [← leviCivita3_cycle a b a, leviCivita3_self_right]

/-- Normalization value $\epsilon_{12}{}^3 = 1$. -/
@[simp]
theorem leviCivita3_zero_one_two : leviCivita3 0 1 2 = 1 := by
  simp [leviCivita3_def, cross_apply]

/-- Even permutation value $\epsilon_{23}{}^1 = 1$. -/
@[simp]
theorem leviCivita3_one_two_zero : leviCivita3 1 2 0 = 1 := by
  simp [leviCivita3_def, cross_apply]

/-- Even permutation value $\epsilon_{31}{}^2 = 1$. -/
@[simp]
theorem leviCivita3_two_zero_one : leviCivita3 2 0 1 = 1 := by
  simp [leviCivita3_def, cross_apply]

/-- Odd permutation value $\epsilon_{21}{}^3 = -1$. -/
@[simp]
theorem leviCivita3_one_zero_two : leviCivita3 1 0 2 = -1 := by
  simp [leviCivita3_def, cross_apply]

/-- Odd permutation value $\epsilon_{13}{}^2 = -1$. -/
@[simp]
theorem leviCivita3_zero_two_one : leviCivita3 0 2 1 = -1 := by
  simp [leviCivita3_def, cross_apply]

/-- Odd permutation value $\epsilon_{32}{}^1 = -1$. -/
@[simp]
theorem leviCivita3_two_one_zero : leviCivita3 2 1 0 = -1 := by
  simp [leviCivita3_def, cross_apply]

private lemma single_dotProduct_single (a b : Fin 3) :
    Pi.single a (1 : ℝ) ⬝ᵥ Pi.single b (1 : ℝ) = if a = b then 1 else 0 := by
  simp [dotProduct, Pi.single_apply, eq_comm]

/-- Product identity for the Pauli matrices:
$\sigma_a \sigma_b = \delta_{ab} \mathbb{I} + \mathrm{i} \sum_c \epsilon_{ab}{}^c \sigma_c$. -/
theorem pauliMatrix_mul_pauliMatrix (a b : Fin 3) :
    pauliMatrix a * pauliMatrix b =
      (if a = b then (1 : ℂ) else 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        Complex.I • ∑ c : Fin 3, (leviCivita3 a b c : ℂ) • pauliMatrix c := by
  rw [pauliMatrix_def, pauliMatrix_def, TauCeti.pauli_mul_pauli, single_dotProduct_single,
    pauli_eq_sum_pauliMatrix]
  congr 1
  split_ifs <;> simp

/-- The normalized Hermitian Hilbert–Schmidt basis $(h_0, h_1, h_2, h_3)$ of the qubit operator
space $M_2(\mathbb{C})$, with $h_0 = \mathbb{I}/\sqrt{2}$ and $h_{a+1} = \sigma_a/\sqrt{2}$. -/
noncomputable def qubitBasis : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  Fin.cases (((1 / Real.sqrt 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (fun a => ((1 / Real.sqrt 2 : ℝ) : ℂ) • pauliMatrix a)

/-- Definitional unfolding of `qubitBasis`. -/
lemma qubitBasis_def :
    qubitBasis =
      Fin.cases (((1 / Real.sqrt 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
        (fun a => ((1 / Real.sqrt 2 : ℝ) : ℂ) • pauliMatrix a) := by
  rfl

/-- The $0$-th qubit basis element is the normalized identity $h_0 = \mathbb{I}/\sqrt{2}$. -/
@[simp]
theorem qubitBasis_zero :
    qubitBasis 0 = ((1 / Real.sqrt 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rfl

/-- The $(a+1)$-th qubit basis element is $h_{a+1} = \sigma_a/\sqrt{2}$. -/
@[simp]
theorem qubitBasis_succ (a : Fin 3) :
    qubitBasis a.succ = ((1 / Real.sqrt 2 : ℝ) : ℂ) • pauliMatrix a := by
  rfl

/-- First Pauli-sector basis element $h_1 = \sigma_1/\sqrt{2}$. -/
theorem qubitBasis_one :
    qubitBasis 1 = ((1 / Real.sqrt 2 : ℝ) : ℂ) • pauliMatrix 0 := by
  rfl

/-- Second Pauli-sector basis element $h_2 = \sigma_2/\sqrt{2}$. -/
theorem qubitBasis_two :
    qubitBasis 2 = ((1 / Real.sqrt 2 : ℝ) : ℂ) • pauliMatrix 1 := by
  rfl

/-- Third Pauli-sector basis element $h_3 = \sigma_3/\sqrt{2}$. -/
theorem qubitBasis_three :
    qubitBasis 3 = ((1 / Real.sqrt 2 : ℝ) : ℂ) • pauliMatrix 2 := by
  rfl

private lemma inv_sqrt_two_mul_self_complex :
    ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hreal : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) = 1 / 2 := by
    calc
      (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) = 1 / (Real.sqrt 2 * Real.sqrt 2) := by ring
      _ = 1 / 2 := by rw [h2]
  rw [← Complex.ofReal_mul, hreal]
  push_cast
  rfl

private lemma two_mul_inv_sqrt_two_complex :
    (2 : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (Real.sqrt 2 : ℂ) := by
  have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hreal : (2 : ℝ) * (1 / Real.sqrt 2) = Real.sqrt 2 := by
    calc
      (2 : ℝ) * (1 / Real.sqrt 2) = (Real.sqrt 2 * Real.sqrt 2) / Real.sqrt 2 := by
        rw [hsq]
        ring
      _ = Real.sqrt 2 := mul_div_cancel_right₀ _ hne
  exact_mod_cast hreal

/-- Each element of `qubitBasis` is Hermitian. -/
theorem isHermitian_qubitBasis (μ : Fin 4) : (qubitBasis μ).IsHermitian := by
  refine Fin.cases ?_ (fun a => ?_) μ
  · rw [qubitBasis_zero, Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      RCLike.star_def, Complex.conj_ofReal]
  · rw [qubitBasis_succ, Matrix.IsHermitian, Matrix.conjTranspose_smul,
      (isHermitian_pauliMatrix a).eq, RCLike.star_def, Complex.conj_ofReal]

/-- The family `qubitBasis` is a Hilbert–Schmidt orthonormal basis of $M_2(\mathbb{C})$:
$\langle h_\mu, h_\nu \rangle_{\mathrm{HS}} = \delta_{\mu\nu}$. -/
theorem isHSOrthonormalBasis_qubitBasis : IsHSOrthonormalBasis qubitBasis := by
  rw [isHSOrthonormalBasis_iff]
  refine ⟨by decide, fun μ ν => ?_⟩
  refine Fin.cases ?_ (fun a => ?_) μ <;> refine Fin.cases ?_ (fun b => ?_) ν
  · rw [hilbertSchmidtInner_eq_trace_mul_of_isHermitian (isHermitian_qubitBasis 0),
      qubitBasis_zero, Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul,
      inv_sqrt_two_mul_self_complex, Matrix.trace_smul, Matrix.trace_one]
    simp
  · rw [hilbertSchmidtInner_eq_trace_mul_of_isHermitian (isHermitian_qubitBasis 0),
      qubitBasis_zero, qubitBasis_succ, Matrix.smul_mul, Matrix.mul_smul, one_mul,
      Matrix.trace_smul, Matrix.trace_smul, trace_pauliMatrix, smul_zero, smul_zero]
    simp [(Fin.succ_ne_zero b).symm]
  · rw [hilbertSchmidtInner_eq_trace_mul_of_isHermitian (isHermitian_qubitBasis a.succ),
      qubitBasis_succ, qubitBasis_zero, Matrix.smul_mul, Matrix.mul_smul, mul_one,
      Matrix.trace_smul, Matrix.trace_smul, trace_pauliMatrix, smul_zero, smul_zero]
    simp
  · rw [hilbertSchmidtInner_eq_trace_mul_of_isHermitian (isHermitian_qubitBasis a.succ),
      qubitBasis_succ, qubitBasis_succ, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      inv_sqrt_two_mul_self_complex, Matrix.trace_smul, pauliMatrix_def, pauliMatrix_def,
      TauCeti.trace_pauli_mul_pauli, single_dotProduct_single]
    simp only [Fin.succ_inj, smul_eq_mul]
    split_ifs <;> norm_num

/-- The family `qubitBasis` is a Hermitian Hilbert–Schmidt orthonormal basis of
$M_2(\mathbb{C})$. -/
theorem isHermitianHSBasis_qubitBasis : IsHermitianHSBasis qubitBasis := by
  rw [isHermitianHSBasis_iff]
  exact ⟨isHSOrthonormalBasis_qubitBasis, isHermitian_qubitBasis⟩

/-- The family `qubitBasis` is an adapted Hermitian Hilbert–Schmidt orthonormal basis of
$M_2(\mathbb{C})$ with $h_0 = \mathbb{I}/\sqrt{2}$. -/
theorem isAdaptedHermitianHSBasis_qubitBasis : IsAdaptedHermitianHSBasis qubitBasis := by
  rw [isAdaptedHermitianHSBasis_iff]
  refine ⟨inferInstance, isHermitianHSBasis_qubitBasis, ?_⟩
  simp [qubitBasis_zero]

/-- Ordered product $h_0 h_0 = \frac{1}{\sqrt{2}} h_0$. -/
theorem qubitBasis_zero_mul_zero :
    qubitBasis 0 * qubitBasis 0 = ((1 / Real.sqrt 2 : ℝ) : ℂ) • qubitBasis 0 := by
  rw [qubitBasis_zero, Matrix.smul_mul, one_mul]

/-- Ordered product $h_0 h_a = \frac{1}{\sqrt{2}} h_a$ for $a \in \{1, 2, 3\}$. -/
theorem qubitBasis_zero_mul_succ (a : Fin 3) :
    qubitBasis 0 * qubitBasis a.succ = ((1 / Real.sqrt 2 : ℝ) : ℂ) • qubitBasis a.succ := by
  rw [qubitBasis_zero, Matrix.smul_mul, one_mul]

/-- Ordered product $h_a h_0 = \frac{1}{\sqrt{2}} h_a$ for $a \in \{1, 2, 3\}$. -/
theorem qubitBasis_succ_mul_zero (a : Fin 3) :
    qubitBasis a.succ * qubitBasis 0 = ((1 / Real.sqrt 2 : ℝ) : ℂ) • qubitBasis a.succ := by
  rw [qubitBasis_zero, Matrix.mul_smul, mul_one]

/-- Ordered Pauli-sector product
$h_a h_b = \frac{\delta_{ab}}{\sqrt{2}} h_0 +
\sum_c \frac{\mathrm{i}}{\sqrt{2}} \epsilon_{ab}{}^c h_c$. -/
theorem qubitBasis_succ_mul_succ (a b : Fin 3) :
    qubitBasis a.succ * qubitBasis b.succ =
      (if a = b then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0) • qubitBasis 0 +
        ∑ c : Fin 3,
          ((Complex.I / (Real.sqrt 2 : ℂ)) * (leviCivita3 a b c : ℂ)) • qubitBasis c.succ := by
  rw [qubitBasis_succ, qubitBasis_succ, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    inv_sqrt_two_mul_self_complex, pauliMatrix_mul_pauliMatrix, smul_add, smul_smul,
    smul_smul, Finset.smul_sum]
  congr 1
  · rw [qubitBasis_zero, smul_smul]
    congr 1
    split_ifs
    · rw [inv_sqrt_two_mul_self_complex, mul_one]
    · ring
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [qubitBasis_succ, smul_smul, smul_smul]
    congr 1
    have h1 : (Complex.I / (Real.sqrt 2 : ℂ)) * (leviCivita3 a b c : ℂ) *
        ((1 / Real.sqrt 2 : ℝ) : ℂ) =
        Complex.I * (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
          (leviCivita3 a b c : ℂ) := by
      push_cast
      ring
    rw [h1, inv_sqrt_two_mul_self_complex]
    ring

private lemma opAnticomm_qubitBasis_zero_zero :
    opAnticomm (qubitBasis 0) (qubitBasis 0) = (Real.sqrt 2 : ℂ) • qubitBasis 0 := by
  rw [opAnticomm_def, qubitBasis_zero_mul_zero, ← two_smul ℂ, smul_smul,
    two_mul_inv_sqrt_two_complex]

private lemma opAnticomm_qubitBasis_zero_succ (a : Fin 3) :
    opAnticomm (qubitBasis 0) (qubitBasis a.succ) = (Real.sqrt 2 : ℂ) • qubitBasis a.succ := by
  rw [opAnticomm_def, qubitBasis_zero_mul_succ, qubitBasis_succ_mul_zero, ← two_smul ℂ,
    smul_smul, two_mul_inv_sqrt_two_complex]

private lemma opAnticomm_qubitBasis_succ_succ (a b : Fin 3) :
    opAnticomm (qubitBasis a.succ) (qubitBasis b.succ) =
      (if a = b then (Real.sqrt 2 : ℂ) else 0) • qubitBasis 0 := by
  rw [opAnticomm_def, qubitBasis_succ_mul_succ a b, qubitBasis_succ_mul_succ b a]
  have hcancel :
      (∑ c : Fin 3,
          ((Complex.I / (Real.sqrt 2 : ℂ)) * (leviCivita3 a b c : ℂ)) • qubitBasis c.succ) +
        (∑ c : Fin 3,
          ((Complex.I / (Real.sqrt 2 : ℂ)) * (leviCivita3 b a c : ℂ)) • qubitBasis c.succ) =
        0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [leviCivita3_swap_left a b c, Complex.ofReal_neg, ← add_smul]
    have hz : (Complex.I / (Real.sqrt 2 : ℂ)) * (leviCivita3 a b c : ℂ) +
        (Complex.I / (Real.sqrt 2 : ℂ)) * -(leviCivita3 a b c : ℂ) = 0 := by ring
    rw [hz, zero_smul]
  have heq : (if b = a then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0) =
      (if a = b then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0) := by
    simp [eq_comm]
  rw [heq]
  have hrearr :
      ((if a = b then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0) • qubitBasis 0 +
          ∑ c : Fin 3,
            ((Complex.I / (Real.sqrt 2 : ℂ)) * (leviCivita3 a b c : ℂ)) • qubitBasis c.succ) +
        ((if a = b then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0) • qubitBasis 0 +
          ∑ c : Fin 3,
            ((Complex.I / (Real.sqrt 2 : ℂ)) * (leviCivita3 b a c : ℂ)) • qubitBasis c.succ) =
      (2 : ℂ) • ((if a = b then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0) • qubitBasis 0) +
        ((∑ c : Fin 3,
            ((Complex.I / (Real.sqrt 2 : ℂ)) * (leviCivita3 a b c : ℂ)) • qubitBasis c.succ) +
          (∑ c : Fin 3,
            ((Complex.I / (Real.sqrt 2 : ℂ)) * (leviCivita3 b a c : ℂ)) • qubitBasis c.succ)) := by
    rw [two_smul]
    abel
  rw [hrearr, hcancel, add_zero, smul_smul]
  congr 1
  split_ifs
  · exact two_mul_inv_sqrt_two_complex
  · ring

private lemma opComm_qubitBasis_succ_succ (a b : Fin 3) :
    opComm (qubitBasis a.succ) (qubitBasis b.succ) =
      ∑ c : Fin 3,
        (Complex.I * (Real.sqrt 2 : ℂ) * (leviCivita3 a b c : ℂ)) • qubitBasis c.succ := by
  rw [opComm_def, qubitBasis_succ_mul_succ a b, qubitBasis_succ_mul_succ b a]
  have heq : (if b = a then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0) =
      (if a = b then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0) := by
    simp [eq_comm]
  rw [heq, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [leviCivita3_swap_left a b c, Complex.ofReal_neg, ← sub_smul]
  congr 1
  have hcoef :
      (Complex.I / (Real.sqrt 2 : ℂ)) * (leviCivita3 a b c : ℂ) -
        (Complex.I / (Real.sqrt 2 : ℂ)) * -(leviCivita3 a b c : ℂ) =
      Complex.I * ((2 : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) * (leviCivita3 a b c : ℂ) := by
    push_cast
    ring
  rw [hcoef, two_mul_inv_sqrt_two_complex]

/-- Identity Jordan structure constant $B_{00}{}^0 = \sqrt{2}$ for `qubitBasis`. -/
theorem jordanStructConst_qubitBasis_zero_zero_zero :
    jordanStructConst qubitBasis 0 0 0 = (Real.sqrt 2 : ℂ) := by
  rw [jordanStructConst_def, opAnticomm_qubitBasis_zero_zero, map_smul,
    coframe_apply_basis isHSOrthonormalBasis_qubitBasis, smul_eq_mul]
  simp

/-- Vanishing Jordan structure constant $B_{00}{}^a = 0$ for $a \in \{1, 2, 3\}$. -/
theorem jordanStructConst_qubitBasis_zero_zero_succ (a : Fin 3) :
    jordanStructConst qubitBasis 0 0 a.succ = 0 := by
  rw [jordanStructConst_def, opAnticomm_qubitBasis_zero_zero, map_smul,
    coframe_apply_basis isHSOrthonormalBasis_qubitBasis, smul_eq_mul]
  simp

/-- Vanishing Jordan structure constant $B_{0a}{}^0 = 0$ for $a \in \{1, 2, 3\}$. -/
theorem jordanStructConst_qubitBasis_zero_succ_zero (a : Fin 3) :
    jordanStructConst qubitBasis 0 a.succ 0 = 0 := by
  rw [jordanStructConst_def, opAnticomm_qubitBasis_zero_succ, map_smul,
    coframe_apply_basis isHSOrthonormalBasis_qubitBasis, smul_eq_mul]
  simp [(Fin.succ_ne_zero a).symm]

/-- Vanishing Jordan structure constant $B_{a0}{}^0 = 0$ for $a \in \{1, 2, 3\}$. -/
theorem jordanStructConst_qubitBasis_succ_zero_zero (a : Fin 3) :
    jordanStructConst qubitBasis a.succ 0 0 = 0 := by
  rw [jordanStructConst_symm, jordanStructConst_qubitBasis_zero_succ_zero]

/-- Mixed Jordan structure constant $B_{0a}{}^b = \sqrt{2}\,\delta_a{}^b$ for
$a, b \in \{1, 2, 3\}$. -/
theorem jordanStructConst_qubitBasis_zero_succ_succ (a b : Fin 3) :
    jordanStructConst qubitBasis 0 a.succ b.succ =
      if a = b then (Real.sqrt 2 : ℂ) else 0 := by
  rw [jordanStructConst_def, opAnticomm_qubitBasis_zero_succ, map_smul,
    coframe_apply_basis isHSOrthonormalBasis_qubitBasis]
  simp only [Fin.succ_inj, eq_comm (a := b) (b := a), smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- Mixed Jordan structure constant $B_{a0}{}^b = \sqrt{2}\,\delta_a{}^b$ for
$a, b \in \{1, 2, 3\}$. -/
theorem jordanStructConst_qubitBasis_succ_zero_succ (a b : Fin 3) :
    jordanStructConst qubitBasis a.succ 0 b.succ =
      if a = b then (Real.sqrt 2 : ℂ) else 0 := by
  rw [jordanStructConst_symm, jordanStructConst_qubitBasis_zero_succ_succ]

/-- Pauli-to-identity Jordan structure constant $B_{ab}{}^0 = \sqrt{2}\,\delta_{ab}$ for
$a, b \in \{1, 2, 3\}$. -/
theorem jordanStructConst_qubitBasis_succ_succ_zero (a b : Fin 3) :
    jordanStructConst qubitBasis a.succ b.succ 0 =
      if a = b then (Real.sqrt 2 : ℂ) else 0 := by
  rw [jordanStructConst_def, opAnticomm_qubitBasis_succ_succ, map_smul,
    coframe_apply_basis isHSOrthonormalBasis_qubitBasis, smul_eq_mul]
  simp

/-- Vanishing purely Pauli Jordan structure constant $B_{ab}{}^c = 0$ for
$a, b, c \in \{1, 2, 3\}$. -/
theorem jordanStructConst_qubitBasis_succ_succ_succ (a b c : Fin 3) :
    jordanStructConst qubitBasis a.succ b.succ c.succ = 0 := by
  rw [jordanStructConst_def, opAnticomm_qubitBasis_succ_succ, map_smul,
    coframe_apply_basis isHSOrthonormalBasis_qubitBasis, smul_eq_mul]
  simp

/-- Nonvanishing Pauli-sector Lie structure constant
$C_{ab}{}^c = \mathrm{i}\sqrt{2}\,\epsilon_{ab}{}^c$ for $a, b, c \in \{1, 2, 3\}$. -/
theorem lieStructConst_qubitBasis_succ_succ_succ (a b c : Fin 3) :
    lieStructConst qubitBasis a.succ b.succ c.succ =
      Complex.I * (Real.sqrt 2 : ℂ) * (leviCivita3 a b c : ℂ) := by
  rw [lieStructConst_def, opComm_qubitBasis_succ_succ, map_sum]
  simp only [map_smul, coframe_apply_basis isHSOrthonormalBasis_qubitBasis, Fin.succ_inj,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Vanishing of the Lie structure constant $C_{0\nu}{}^\lambda = 0$ when the first index is $0$. -/
theorem lieStructConst_qubitBasis_zero_left (ν l : Fin 4) :
    lieStructConst qubitBasis 0 ν l = 0 := by
  rw [lieStructConst_def, qubitBasis_zero, opComm_smul_left, opComm_one_left, smul_zero, map_zero]

/-- Vanishing of the Lie structure constant $C_{\mu 0}{}^\lambda = 0$ when the second index is
$0$. -/
theorem lieStructConst_qubitBasis_zero_mid (μ l : Fin 4) :
    lieStructConst qubitBasis μ 0 l = 0 := by
  rw [lieStructConst_skew, lieStructConst_qubitBasis_zero_left, neg_zero]

/-- Vanishing of the Lie structure constant $C_{\mu\nu}{}^0 = 0$ when the output index is $0$. -/
theorem lieStructConst_qubitBasis_zero_right (μ ν : Fin 4) :
    lieStructConst qubitBasis μ ν 0 = 0 :=
  lieStructConst_zero_top isAdaptedHermitianHSBasis_qubitBasis μ ν

end QubitLieJordan

/-! ### Subsection 8.2: Universal elementary dissipative blocks for a qubit -/

section QubitUniversalBlocks

/-- The identity elementary dissipative block vanishes identically:
$\mathcal{D}_{00}(Z) = 0$. -/
theorem elementaryDissipator_qubitBasis_zero_zero (Z : Matrix (Fin 2) (Fin 2) ℂ) :
    elementaryDissipator qubitBasis 0 0 Z = 0 := by
  rw [elementaryDissipator_apply, qubitBasis_zero_mul_zero, opAnticomm_smul_left,
    qubitBasis_zero, Matrix.smul_mul, one_mul, Matrix.mul_smul, mul_one,
    opAnticomm_smul_left, opAnticomm_one_left, smul_smul, smul_smul, smul_smul, mul_assoc,
    inv_sqrt_two_mul_self_complex, smul_smul, ← sub_smul]
  norm_num

/-- Mixed elementary dissipative block $\mathcal{D}_{a0}(Z) = \frac{1}{2\sqrt{2}}[h_a, Z]$ for
$a \in \{1, 2, 3\}$. -/
theorem elementaryDissipator_qubitBasis_succ_zero (a : Fin 3) (Z : Matrix (Fin 2) (Fin 2) ℂ) :
    elementaryDissipator qubitBasis a.succ 0 Z =
      (1 / (2 * (Real.sqrt 2 : ℂ))) • opComm (qubitBasis a.succ) Z := by
  rw [elementaryDissipator_apply, qubitBasis_zero_mul_succ, opAnticomm_smul_left, smul_smul]
  have hz : qubitBasis a.succ * Z * qubitBasis 0 =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • (qubitBasis a.succ * Z) := by
    rw [qubitBasis_zero, Matrix.mul_smul, mul_one]
  rw [hz, opAnticomm_def, opComm_def, smul_add, smul_sub]
  have hcoef : (1 / 2 : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 / (2 * (Real.sqrt 2 : ℂ)) := by
    push_cast
    ring
  have hdouble : ((1 / Real.sqrt 2 : ℝ) : ℂ) =
      (1 / (2 * (Real.sqrt 2 : ℂ))) + (1 / (2 * (Real.sqrt 2 : ℂ))) := by
    push_cast
    ring
  rw [hcoef, hdouble, add_smul]
  abel

/-- Mixed elementary dissipative block $\mathcal{D}_{0a}(Z) = -\frac{1}{2\sqrt{2}}[h_a, Z]$ for
$a \in \{1, 2, 3\}$. -/
theorem elementaryDissipator_qubitBasis_zero_succ (a : Fin 3) (Z : Matrix (Fin 2) (Fin 2) ℂ) :
    elementaryDissipator qubitBasis 0 a.succ Z =
      -(1 / (2 * (Real.sqrt 2 : ℂ))) • opComm (qubitBasis a.succ) Z := by
  rw [elementaryDissipator_apply, qubitBasis_succ_mul_zero, opAnticomm_smul_left, smul_smul]
  have hz : qubitBasis 0 * Z * qubitBasis a.succ =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • (Z * qubitBasis a.succ) := by
    rw [qubitBasis_zero, Matrix.smul_mul, one_mul, Matrix.smul_mul]
  rw [hz, opAnticomm_def, opComm_def, neg_smul, smul_add, smul_sub]
  have hcoef : (1 / 2 : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 / (2 * (Real.sqrt 2 : ℂ)) := by
    push_cast
    ring
  have hdouble : ((1 / Real.sqrt 2 : ℝ) : ℂ) =
      (1 / (2 * (Real.sqrt 2 : ℂ))) + (1 / (2 * (Real.sqrt 2 : ℂ))) := by
    push_cast
    ring
  rw [hcoef, hdouble, add_smul]
  abel

/-- Action of the Pauli-sector elementary dissipative block on $h_0$:
$\mathcal{D}_{ab}(h_0) = \sum_k \mathrm{i}\epsilon_{ab}{}^k h_k$. -/
theorem elementaryDissipator_qubitBasis_succ_succ_zero (a b : Fin 3) :
    elementaryDissipator qubitBasis a.succ b.succ (qubitBasis 0) =
      ∑ k : Fin 3, (Complex.I * (leviCivita3 a b k : ℂ)) • qubitBasis k.succ := by
  rw [elementaryDissipator_apply, qubitBasis_succ_mul_zero]
  have hanti : (1 / 2 : ℂ) • opAnticomm (qubitBasis b.succ * qubitBasis a.succ) (qubitBasis 0) =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • (qubitBasis b.succ * qubitBasis a.succ) := by
    rw [opAnticomm_def, qubitBasis_zero, Matrix.mul_smul, mul_one, Matrix.smul_mul, one_mul,
      ← two_smul ℂ, smul_comm (1 / 2 : ℂ) (2 : ℂ), smul_smul]
    norm_num
  rw [Matrix.smul_mul, hanti, ← smul_sub, ← opComm_def, opComm_qubitBasis_succ_succ,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_smul]
  congr 1
  have hsqrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hmul : ((1 / Real.sqrt 2 : ℝ) : ℂ) * (Real.sqrt 2 : ℂ) = 1 := by
    norm_cast
    exact one_div_mul_cancel hsqrt
  calc
    ((1 / Real.sqrt 2 : ℝ) : ℂ) * (Complex.I * (Real.sqrt 2 : ℂ) * (leviCivita3 a b k : ℂ)) =
        Complex.I * (((1 / Real.sqrt 2 : ℝ) : ℂ) * (Real.sqrt 2 : ℂ)) *
          (leviCivita3 a b k : ℂ) := by ring
    _ = Complex.I * (leviCivita3 a b k : ℂ) := by rw [hmul, mul_one]

private lemma pauli_dissipator_vec (u v w : Fin 3 → ℝ) :
    TauCeti.pauli u * TauCeti.pauli w * TauCeti.pauli v -
        (1 / 2 : ℂ) • opAnticomm (TauCeti.pauli v * TauCeti.pauli u) (TauCeti.pauli w) =
      ((u ⬝ᵥ w : ℝ) : ℂ) • TauCeti.pauli v + ((v ⬝ᵥ w : ℝ) : ℂ) • TauCeti.pauli u -
        (2 * ((u ⬝ᵥ v : ℝ) : ℂ)) • TauCeti.pauli w := by
  have h1 : TauCeti.pauli u * TauCeti.pauli w * TauCeti.pauli v =
      ((u ⬝ᵥ w : ℝ) : ℂ) • TauCeti.pauli v +
        Complex.I • (((u ⨯₃ w ⬝ᵥ v : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) -
        TauCeti.pauli ((u ⨯₃ w) ⨯₃ v) := by
    rw [TauCeti.pauli_mul_pauli u w, add_mul, Matrix.smul_mul, one_mul, Matrix.smul_mul,
      TauCeti.pauli_mul_pauli (u ⨯₃ w) v, smul_add, smul_smul, smul_smul, Complex.I_mul_I,
      neg_one_smul, ← smul_smul]
    abel
  have hcross : TauCeti.pauli ((u ⨯₃ w) ⨯₃ v) =
      ((u ⬝ᵥ v : ℝ) : ℂ) • TauCeti.pauli w - ((w ⬝ᵥ v : ℝ) : ℂ) • TauCeti.pauli u := by
    rw [cross_cross_eq_smul_sub_smul, map_sub, map_smul, map_smul]
    ext i j
    simp [Complex.real_smul]
  have hanticomm_pauli (x y : Fin 3 → ℝ) :
      opAnticomm (TauCeti.pauli x) (TauCeti.pauli y) =
        (2 * ((x ⬝ᵥ y : ℝ) : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [opAnticomm_def, TauCeti.pauli_mul_pauli x y, TauCeti.pauli_mul_pauli y x,
      dotProduct_comm y x, ← cross_anticomm x y, map_neg, smul_neg, two_mul, add_smul]
    abel
  have h2 : (1 / 2 : ℂ) • opAnticomm (TauCeti.pauli v * TauCeti.pauli u) (TauCeti.pauli w) =
      ((v ⬝ᵥ u : ℝ) : ℂ) • TauCeti.pauli w +
        Complex.I • (((v ⨯₃ u ⬝ᵥ w : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    rw [TauCeti.pauli_mul_pauli v u, opAnticomm_add_left, opAnticomm_smul_left,
      opAnticomm_one_left, opAnticomm_smul_left, hanticomm_pauli (v ⨯₃ u) w, smul_add, smul_smul,
      smul_smul, smul_smul, smul_smul, smul_smul]
    congr 1 <;> (congr 1; ring)
  have htriple : (v ⨯₃ u ⬝ᵥ w : ℝ) = u ⨯₃ w ⬝ᵥ v := by
    rw [dotProduct_comm (v ⨯₃ u) w, triple_product_permutation w v u, dotProduct_comm v (u ⨯₃ w)]
  rw [h1, hcross, h2, htriple, dotProduct_comm w v, dotProduct_comm v u, two_mul, add_smul]
  abel

/-- Action of the Pauli-sector elementary dissipative block on $h_c$:
$\mathcal{D}_{ab}(h_c) = \frac{1}{2}(\delta_{ac} h_b + \delta_{bc} h_a) - \delta_{ab} h_c$. -/
theorem elementaryDissipator_qubitBasis_succ_succ_succ (a b c : Fin 3) :
    elementaryDissipator qubitBasis a.succ b.succ (qubitBasis c.succ) =
      (1 / 2 : ℂ) •
          ((if a = c then (1 : ℂ) else 0) • qubitBasis b.succ +
            (if b = c then (1 : ℂ) else 0) • qubitBasis a.succ) -
        (if a = b then (1 : ℂ) else 0) • qubitBasis c.succ := by
  have hFactor :
      elementaryDissipator qubitBasis a.succ b.succ (qubitBasis c.succ) =
        ((1 / 2 : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) •
          (pauliMatrix a * pauliMatrix c * pauliMatrix b -
            (1 / 2 : ℂ) • opAnticomm (pauliMatrix b * pauliMatrix a) (pauliMatrix c)) := by
    rw [elementaryDissipator_apply, qubitBasis_succ, qubitBasis_succ, qubitBasis_succ]
    simp only [Matrix.smul_mul, Matrix.mul_smul, opAnticomm_smul_left, opAnticomm_smul_right,
      smul_smul, inv_sqrt_two_mul_self_complex, smul_sub]
    congr 2 <;> ring
  rw [hFactor, pauliMatrix_def, pauliMatrix_def, pauliMatrix_def, pauli_dissipator_vec,
    single_dotProduct_single, single_dotProduct_single, single_dotProduct_single,
    ← pauliMatrix_def, ← pauliMatrix_def, ← pauliMatrix_def]
  simp only [qubitBasis_succ, smul_add, smul_sub, smul_smul]
  congr 1
  · congr 1
    · congr 1
      split_ifs <;> (push_cast; ring)
    · congr 1
      split_ifs <;> (push_cast; ring)
  · congr 1
    split_ifs <;> (push_cast; ring)

/-- Explicit qubit confirmation that no identity component $h_0$ appears in any universal
dissipative output: $\mathcal{D}_{\mu\nu\sigma}{}^0 = 0$. -/
theorem universalDissipatorTensor_qubitBasis_zero (μ ν σ : Fin 4) :
    universalDissipatorTensor qubitBasis μ ν σ 0 = 0 :=
  universalDissipatorTensor_zero_top isAdaptedHermitianHSBasis_qubitBasis μ ν σ

/-- Hermitian conjugation symmetry of the Pauli-sector universal blocks on basis elements:
$[\mathcal{D}_{ab}(h_\sigma)]^\dagger = \mathcal{D}_{ba}(h_\sigma)$. -/
theorem conjTranspose_elementaryDissipator_qubitBasis_succ (a b : Fin 3) (σ : Fin 4) :
    (elementaryDissipator qubitBasis a.succ b.succ (qubitBasis σ))ᴴ =
      elementaryDissipator qubitBasis b.succ a.succ (qubitBasis σ) := by
  refine Fin.cases ?_ (fun c => ?_) σ
  · rw [elementaryDissipator_qubitBasis_succ_succ_zero,
      elementaryDissipator_qubitBasis_succ_succ_zero, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.conjTranspose_smul, (isHermitian_qubitBasis k.succ).eq,
      leviCivita3_swap_left a b k, RCLike.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal,
      Complex.ofReal_neg]
    congr 1
    ring
  · rw [elementaryDissipator_qubitBasis_succ_succ_succ,
      elementaryDissipator_qubitBasis_succ_succ_succ, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, (isHermitian_qubitBasis a.succ).eq,
      (isHermitian_qubitBasis b.succ).eq, (isHermitian_qubitBasis c.succ).eq]
    have h1 : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
    have h2 : star (if a = c then (1 : ℂ) else 0) = if a = c then (1 : ℂ) else 0 := by
      split_ifs <;> simp
    have h3 : star (if b = c then (1 : ℂ) else 0) = if b = c then (1 : ℂ) else 0 := by
      split_ifs <;> simp
    have h4 : star (if a = b then (1 : ℂ) else 0) = if b = a then (1 : ℂ) else 0 := by
      simp [eq_comm]
    rw [h1, h2, h3, h4, add_comm]

end QubitUniversalBlocks

/-! ### Subsection 8.3: Superoperator matrices, Bloch parametrization, and pure dephasing -/

section PureDephasing

/-- The matrix $[\mathcal{S}]^\delta{}_\sigma = \theta^\delta(\mathcal{S}(h_\sigma))$ of a
linear superoperator $\mathcal{S}$ with respect to an operator family $\{h_\sigma\}$, with row
index $\delta$ and column index $\sigma$. -/
def superOpMatrix {ι κ : Type*} [Fintype ι] (h : κ → Matrix ι ι ℂ)
    (S : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) : Matrix κ κ ℂ :=
  Matrix.of fun δ σ => coframe h δ (S (h σ))

/-- Definitional unfolding of `superOpMatrix`. -/
lemma superOpMatrix_def {ι κ : Type*} [Fintype ι] (h : κ → Matrix ι ι ℂ)
    (S : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    superOpMatrix h S = Matrix.of fun δ σ => coframe h δ (S (h σ)) := by
  rfl

/-- Entrywise evaluation of `superOpMatrix`. -/
@[simp, grind =]
lemma superOpMatrix_apply {ι κ : Type*} [Fintype ι] (h : κ → Matrix ι ι ℂ)
    (S : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (δ σ : κ) :
    superOpMatrix h S δ σ = coframe h δ (S (h σ)) := by
  rfl

/-- Single-channel Hermitian Lindblad jump operator $L = \sqrt{\kappa}\,h_3$ for pure dephasing
at rate $\kappa \in \mathbb{R}$. -/
noncomputable def dephasingJumpOp (κ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.sqrt κ : ℂ) • qubitBasis 3

/-- Definitional unfolding of `dephasingJumpOp`. -/
lemma dephasingJumpOp_def (κ : ℝ) :
    dephasingJumpOp κ = (Real.sqrt κ : ℂ) • qubitBasis 3 := by
  rfl

/-- Pauli representation $L = \sqrt{\kappa/2}\,\sigma_3$ of the pure-dephasing jump operator for
$\kappa \ge 0$. -/
theorem dephasingJumpOp_eq_pauli {κ : ℝ} (hκ : 0 ≤ κ) :
    dephasingJumpOp κ = (Real.sqrt (κ / 2) : ℂ) • pauliMatrix 2 := by
  rw [dephasingJumpOp_def, qubitBasis_three, smul_smul, Real.sqrt_div hκ 2]
  congr 1
  push_cast
  ring

/-- The pure-dephasing GKLS dissipator $\mathcal{L}_{\mathrm{deph}}$ generated by the single
Lindblad operator `dephasingJumpOp κ`. -/
noncomputable def dephasingDissipator (κ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  gklsDissipator (1 : Matrix Unit Unit ℂ) (fun _ => dephasingJumpOp κ)

/-- Definitional unfolding of `dephasingDissipator`. -/
lemma dephasingDissipator_def (κ : ℝ) :
    dephasingDissipator κ =
      gklsDissipator (1 : Matrix Unit Unit ℂ) (fun _ => dephasingJumpOp κ) := by
  rfl

/-- For $\kappa \ge 0$, the pure-dephasing GKLS dissipator equals
$\mathcal{L}_{\mathrm{deph}} = \kappa \mathcal{D}_{33}$. -/
theorem dephasingDissipator_eq_smul_elementaryDissipator {κ : ℝ} (hκ : 0 ≤ κ) :
    dephasingDissipator κ = (κ : ℂ) • elementaryDissipator qubitBasis 3 3 := by
  refine LinearMap.ext fun Z => ?_
  have hj : (dephasingJumpOp κ)ᴴ = (Real.sqrt κ : ℂ) • qubitBasis 3 := by
    rw [dephasingJumpOp_def, Matrix.conjTranspose_smul, (isHermitian_qubitBasis 3).eq,
      RCLike.star_def, Complex.conj_ofReal]
  rw [dephasingDissipator_def, gklsDissipator_apply, Fintype.sum_unique, Fintype.sum_unique,
    Matrix.one_apply_eq, one_smul, physicalDissipatorBlock_def, hj, dephasingJumpOp_def,
    map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, LinearMap.smul_apply,
    ← elementaryDissipator_def, LinearMap.smul_apply, smul_smul]
  congr 1
  exact_mod_cast Real.mul_self_sqrt hκ

/-- Action of $\mathcal{L}_{\mathrm{deph}}$ on $h_0$: $\mathcal{L}_{\mathrm{deph}}(h_0) = 0$. -/
theorem dephasingDissipator_qubitBasis_zero {κ : ℝ} (hκ : 0 ≤ κ) :
    dephasingDissipator κ (qubitBasis 0) = 0 := by
  have h3 : (3 : Fin 4) = (2 : Fin 3).succ := rfl
  rw [dephasingDissipator_eq_smul_elementaryDissipator hκ, LinearMap.smul_apply, h3,
    elementaryDissipator_qubitBasis_succ_succ_zero]
  simp

/-- Action of $\mathcal{L}_{\mathrm{deph}}$ on $h_1$:
$\mathcal{L}_{\mathrm{deph}}(h_1) = -\kappa h_1$. -/
theorem dephasingDissipator_qubitBasis_one {κ : ℝ} (hκ : 0 ≤ κ) :
    dephasingDissipator κ (qubitBasis 1) = -(κ : ℂ) • qubitBasis 1 := by
  have h3 : (3 : Fin 4) = (2 : Fin 3).succ := rfl
  have h1 : (1 : Fin 4) = (0 : Fin 3).succ := rfl
  rw [dephasingDissipator_eq_smul_elementaryDissipator hκ, LinearMap.smul_apply, h3, h1,
    elementaryDissipator_qubitBasis_succ_succ_succ]
  simp [neg_smul]

/-- Action of $\mathcal{L}_{\mathrm{deph}}$ on $h_2$:
$\mathcal{L}_{\mathrm{deph}}(h_2) = -\kappa h_2$. -/
theorem dephasingDissipator_qubitBasis_two {κ : ℝ} (hκ : 0 ≤ κ) :
    dephasingDissipator κ (qubitBasis 2) = -(κ : ℂ) • qubitBasis 2 := by
  have h3 : (3 : Fin 4) = (2 : Fin 3).succ := rfl
  have h2 : (2 : Fin 4) = (1 : Fin 3).succ := rfl
  rw [dephasingDissipator_eq_smul_elementaryDissipator hκ, LinearMap.smul_apply, h3, h2,
    elementaryDissipator_qubitBasis_succ_succ_succ]
  simp [neg_smul]

/-- Action of $\mathcal{L}_{\mathrm{deph}}$ on $h_3$: $\mathcal{L}_{\mathrm{deph}}(h_3) = 0$. -/
theorem dephasingDissipator_qubitBasis_three {κ : ℝ} (hκ : 0 ≤ κ) :
    dephasingDissipator κ (qubitBasis 3) = 0 := by
  have h3 : (3 : Fin 4) = (2 : Fin 3).succ := rfl
  rw [dephasingDissipator_eq_smul_elementaryDissipator hκ, LinearMap.smul_apply, h3,
    elementaryDissipator_qubitBasis_succ_succ_succ, ← two_smul ℂ, smul_smul]
  norm_num

private lemma forall_fin_four {P : Fin 4 → Prop} :
    (∀ i : Fin 4, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2, h 3⟩
  · rintro ⟨h0, h1, h2, h3⟩ ⟨i, hi⟩
    interval_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3

/-- Explicit $4 \times 4$ matrix representation of $\mathcal{L}_{\mathrm{deph}}$ in the ordered
basis $(h_0, h_1, h_2, h_3)$ for $\kappa \ge 0$. -/
theorem superOpMatrix_dephasingDissipator {κ : ℝ} (hκ : 0 ≤ κ) :
    superOpMatrix qubitBasis (dephasingDissipator κ) =
      Matrix.of ![![0, 0, 0, 0], ![0, -(κ : ℂ), 0, 0], ![0, 0, -(κ : ℂ), 0], ![0, 0, 0, 0]] := by
  rw [← Matrix.ext_iff, forall_fin_four]
  simp only [forall_fin_four, superOpMatrix_apply, Matrix.of_apply,
    dephasingDissipator_qubitBasis_zero hκ, dephasingDissipator_qubitBasis_one hκ,
    dephasingDissipator_qubitBasis_two hκ, dephasingDissipator_qubitBasis_three hκ, map_zero,
    map_smul, coframe_apply_basis isHSOrthonormalBasis_qubitBasis, smul_eq_mul]
  simp

/-- Vanishing of the $0$-th row of $[\mathcal{L}_{\mathrm{deph}}]$, reflecting trace
preservation. -/
theorem superOpMatrix_dephasingDissipator_zero_row (κ : ℝ) (j : Fin 4) :
    superOpMatrix qubitBasis (dephasingDissipator κ) 0 j = 0 := by
  rw [superOpMatrix_apply, dephasingDissipator_def, gklsDissipator_apply, Fintype.sum_unique,
    Fintype.sum_unique, Matrix.one_apply_eq, one_smul, ← physicalDissipatorKernel_def]
  exact physicalDissipatorKernel_zero_top isAdaptedHermitianHSBasis_qubitBasis _ () () j

/-- Unitality of the pure-dephasing dissipator: $\mathcal{L}_{\mathrm{deph}}(\mathbb{I}) = 0$. -/
theorem dephasingDissipator_one (κ : ℝ) : dephasingDissipator κ 1 = 0 := by
  rw [dephasingDissipator_def, gklsDissipator_apply, Fintype.sum_unique, Fintype.sum_unique,
    Matrix.one_apply_eq, one_smul, physicalDissipatorBlock_apply, mul_one, opAnticomm_one_right,
    smul_smul]
  have hj : (dephasingJumpOp κ)ᴴ = dephasingJumpOp κ := by
    rw [dephasingJumpOp_def, Matrix.conjTranspose_smul, (isHermitian_qubitBasis 3).eq,
      RCLike.star_def, Complex.conj_ofReal]
  rw [hj]
  norm_num

/-- Vanishing of the $0$-th column of $[\mathcal{L}_{\mathrm{deph}}]$, reflecting unitality. -/
theorem superOpMatrix_dephasingDissipator_zero_col (κ : ℝ) (i : Fin 4) :
    superOpMatrix qubitBasis (dephasingDissipator κ) i 0 = 0 := by
  rw [superOpMatrix_apply, qubitBasis_zero, map_smul, dephasingDissipator_one, smul_zero, map_zero]

/-- Bloch-vector parametrization $\rho(r) = \frac{1}{2}(\mathbb{I} + \sum_a r_a \sigma_a)$ of a
qubit Hermitian unit-trace operator for $r \in \mathbb{R}^3$. -/
noncomputable def blochState (r : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 + ∑ a : Fin 3, (r a : ℂ) • pauliMatrix a)

/-- Definitional unfolding of `blochState`. -/
lemma blochState_def (r : Fin 3 → ℝ) :
    blochState r = (1 / 2 : ℂ) • (1 + ∑ a : Fin 3, (r a : ℂ) • pauliMatrix a) := by
  rfl

/-- Identification of `blochState r` with $\frac{1}{2}(\mathbb{I} + \mathrm{pauli}(r))$. -/
theorem blochState_eq_pauli (r : Fin 3 → ℝ) :
    blochState r = (1 / 2 : ℂ) • (1 + TauCeti.pauli r) := by
  rw [blochState_def, pauli_eq_sum_pauliMatrix]

/-- Expansion of `blochState r` in the normalized basis `qubitBasis`:
$\rho(r) = \frac{1}{\sqrt{2}}(h_0 + \sum_a r_a h_a)$. -/
theorem blochState_eq_qubitBasis (r : Fin 3 → ℝ) :
    blochState r =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) •
        (qubitBasis 0 + ∑ a : Fin 3, (r a : ℂ) • qubitBasis a.succ) := by
  rw [blochState_def, smul_add, smul_add, qubitBasis_zero, smul_smul,
    inv_sqrt_two_mul_self_complex, Finset.smul_sum, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [qubitBasis_succ, smul_smul, smul_smul, smul_smul]
  congr 1
  rw [mul_comm ((1 / Real.sqrt 2 : ℝ) : ℂ) (r a : ℂ), mul_assoc,
    inv_sqrt_two_mul_self_complex, mul_comm]

/-- Every Bloch operator `blochState r` is Hermitian. -/
theorem isHermitian_blochState (r : Fin 3 → ℝ) : (blochState r).IsHermitian := by
  rw [blochState_eq_pauli, Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_one, (TauCeti.isHermitian_pauli r).eq]
  simp

/-- Every Bloch operator `blochState r` has unit trace: $\mathrm{Tr}(\rho(r)) = 1$. -/
@[simp]
theorem trace_blochState (r : Fin 3 → ℝ) : (blochState r).trace = 1 := by
  rw [blochState_eq_pauli, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one,
    TauCeti.trace_pauli, add_zero]
  norm_num

/-- Fixed identity coordinate $\theta^0(\rho(r)) = 1/\sqrt{2}$ of any Bloch operator. -/
theorem coframe_qubitBasis_zero_blochState (r : Fin 3 → ℝ) :
    coframe qubitBasis 0 (blochState r) = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
  have h0a (a : Fin 3) : (0 : Fin 4) ≠ a.succ := (Fin.succ_ne_zero a).symm
  rw [blochState_eq_qubitBasis, map_smul, map_add, map_sum,
    coframe_apply_basis isHSOrthonormalBasis_qubitBasis]
  simp only [map_smul, coframe_apply_basis isHSOrthonormalBasis_qubitBasis, h0a, ↓reduceIte,
    smul_eq_mul, mul_zero, Finset.sum_const_zero, add_zero, mul_one]

/-- Pauli-sector coordinate $\theta^{a+1}(\rho(r)) = r_a / \sqrt{2}$ of a Bloch operator. -/
theorem coframe_qubitBasis_succ_blochState (r : Fin 3 → ℝ) (a : Fin 3) :
    coframe qubitBasis a.succ (blochState r) = ((r a / Real.sqrt 2 : ℝ) : ℂ) := by
  rw [blochState_eq_qubitBasis, map_smul, map_add, map_sum,
    coframe_apply_basis isHSOrthonormalBasis_qubitBasis]
  simp only [map_smul, coframe_apply_basis isHSOrthonormalBasis_qubitBasis, Fin.succ_inj,
    Fin.succ_ne_zero, ↓reduceIte, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, zero_add]
  push_cast
  ring

/-- Algebraic action of the pure-dephasing dissipator on a Bloch state for $\kappa \ge 0$:
$\mathcal{L}_{\mathrm{deph}}(\rho(r)) = \frac{1}{\sqrt{2}}(-\kappa r_1 h_1 - \kappa r_2 h_2)$. -/
theorem dephasingDissipator_blochState {κ : ℝ} (hκ : 0 ≤ κ) (r : Fin 3 → ℝ) :
    dephasingDissipator κ (blochState r) =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) •
        (((-κ * r 0 : ℝ) : ℂ) • qubitBasis 1 + ((-κ * r 1 : ℝ) : ℂ) • qubitBasis 2) := by
  rw [blochState_eq_qubitBasis, map_smul, map_add, Fin.sum_univ_three, map_add, map_add,
    map_smul, map_smul, map_smul]
  have hs0 : (0 : Fin 3).succ = 1 := rfl
  have hs1 : (1 : Fin 3).succ = 2 := rfl
  have hs2 : (2 : Fin 3).succ = 3 := rfl
  rw [hs0, hs1, hs2, dephasingDissipator_qubitBasis_zero hκ, dephasingDissipator_qubitBasis_one hκ,
    dephasingDissipator_qubitBasis_two hκ, dephasingDissipator_qubitBasis_three hκ, smul_zero,
    zero_add, add_zero, smul_smul, smul_smul]
  congr 1
  congr 1 <;> (congr 1; push_cast; ring)

private lemma hasDerivAt_bloch_coord (a : Fin 3) {r : ℝ → Fin 3 → ℝ}
    {V : Matrix (Fin 2) (Fin 2) ℂ} {t : ℝ}
    (hr : HasDerivAt (fun s => blochState (r s)) V t) :
    HasDerivAt (fun s => r s a) (Real.sqrt 2 * (coframe qubitBasis a.succ V).re) t := by
  open scoped Matrix.Norms.Frobenius in
  have hproj : HasDerivAt (fun s => (coframe qubitBasis a.succ (blochState (r s))).re)
      (coframe qubitBasis a.succ V).re t := by
    let L := Complex.reCLM.comp
      ((coframe qubitBasis a.succ).toContinuousLinearMap.restrictScalars ℝ)
    simpa only [L, Function.comp_def, ContinuousLinearMap.coe_comp,
      ContinuousLinearMap.coe_restrictScalars', LinearMap.coe_toContinuousLinearMap',
      Complex.reCLM_apply] using L.hasFDerivAt.comp_hasDerivAt t hr
  have hscaled := hproj.const_mul (Real.sqrt 2)
  have hsqrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hfun : (fun s => Real.sqrt 2 * (coframe qubitBasis a.succ (blochState (r s))).re) =
      fun s => r s a := by
    ext s
    rw [coframe_qubitBasis_succ_blochState, Complex.ofReal_re, mul_div_cancel₀ _ hsqrt]
  rwa [hfun] at hscaled

/-- Pure-dephasing differential Bloch equations for $\kappa \ge 0$: if
$\dot{\rho}(t) = \mathcal{L}_{\mathrm{deph}}(\rho(t))$ along $\rho(s) = \mathrm{blochState}(r(s))$,
then $\dot{r}_1 = -\kappa r_1$, $\dot{r}_2 = -\kappa r_2$, and $\dot{r}_3 = 0$. -/
theorem hasDerivAt_bloch_dephasing {κ : ℝ} (hκ : 0 ≤ κ) {r : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hr : HasDerivAt (fun s => blochState (r s)) (dephasingDissipator κ (blochState (r t))) t) :
    HasDerivAt (fun s => r s 0) (-κ * r t 0) t ∧
      HasDerivAt (fun s => r s 1) (-κ * r t 1) t ∧
      HasDerivAt (fun s => r s 2) 0 t := by
  have hsqrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · have h0 := hasDerivAt_bloch_coord 0 hr
    have hc : Real.sqrt 2 *
        (coframe qubitBasis (0 : Fin 3).succ (dephasingDissipator κ (blochState (r t)))).re =
        -κ * r t 0 := by
      have hs0 : (0 : Fin 3).succ = 1 := rfl
      rw [hs0, dephasingDissipator_blochState hκ, map_smul, map_add, map_smul, map_smul,
        coframe_apply_basis isHSOrthonormalBasis_qubitBasis,
        coframe_apply_basis isHSOrthonormalBasis_qubitBasis]
      simp only [↓reduceIte, (by decide : (1 : Fin 4) ≠ 2), smul_eq_mul, mul_one, mul_zero,
        add_zero, ← Complex.ofReal_mul, Complex.ofReal_re]
      field_simp [hsqrt]
    rwa [hc] at h0
  · have h1 := hasDerivAt_bloch_coord 1 hr
    have hc : Real.sqrt 2 *
        (coframe qubitBasis (1 : Fin 3).succ (dephasingDissipator κ (blochState (r t)))).re =
        -κ * r t 1 := by
      have hs1 : (1 : Fin 3).succ = 2 := rfl
      rw [hs1, dephasingDissipator_blochState hκ, map_smul, map_add, map_smul, map_smul,
        coframe_apply_basis isHSOrthonormalBasis_qubitBasis,
        coframe_apply_basis isHSOrthonormalBasis_qubitBasis]
      simp only [(by decide : (2 : Fin 4) ≠ 1), ↓reduceIte, smul_eq_mul, mul_zero, mul_one,
        zero_add, ← Complex.ofReal_mul, Complex.ofReal_re]
      field_simp [hsqrt]
    rwa [hc] at h1
  · have h2 := hasDerivAt_bloch_coord 2 hr
    have hc : Real.sqrt 2 *
        (coframe qubitBasis (2 : Fin 3).succ (dephasingDissipator κ (blochState (r t)))).re =
        0 := by
      have hs2 : (2 : Fin 3).succ = 3 := rfl
      rw [hs2, dephasingDissipator_blochState hκ, map_smul, map_add, map_smul, map_smul,
        coframe_apply_basis isHSOrthonormalBasis_qubitBasis,
        coframe_apply_basis isHSOrthonormalBasis_qubitBasis]
      simp [(by decide : (3 : Fin 4) ≠ 1), (by decide : (3 : Fin 4) ≠ 2)]
    rwa [hc] at h2

end PureDephasing

/-! ### Subsection 8.4: Amplitude damping and reality of physical channel matrices -/

section AmplitudeDamping

/-- Single-channel Lindblad jump operator $L = \sqrt{\gamma}\,|0\rangle\langle 1|$ for amplitude
damping at rate $\gamma \in \mathbb{R}$. -/
noncomputable def amplitudeDampingJumpOp (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.sqrt γ : ℂ) • Matrix.single 0 1 1

/-- Definitional unfolding of `amplitudeDampingJumpOp`. -/
lemma amplitudeDampingJumpOp_def (γ : ℝ) :
    amplitudeDampingJumpOp γ = (Real.sqrt γ : ℂ) • Matrix.single 0 1 1 := by
  rfl

private lemma single_zero_one_eq_qubitBasis :
    (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℂ) =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • (qubitBasis 1 + Complex.I • qubitBasis 2) := by
  have hpauli : (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℂ) =
      (1 / 2 : ℂ) • (pauliMatrix 0 + Complex.I • pauliMatrix 1) := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [pauliMatrix_def, TauCeti.pauli_apply, Matrix.single]
    · simp [pauliMatrix_def, TauCeti.pauli_apply, Matrix.single]; norm_num
    · simp [pauliMatrix_def, TauCeti.pauli_apply, Matrix.single]
    · simp [pauliMatrix_def, TauCeti.pauli_apply, Matrix.single]
  rw [hpauli, smul_add, smul_add, qubitBasis_one, qubitBasis_two, smul_smul, smul_smul,
    smul_smul, smul_smul, inv_sqrt_two_mul_self_complex,
    mul_comm ((1 / Real.sqrt 2 : ℝ) : ℂ) Complex.I, mul_assoc, inv_sqrt_two_mul_self_complex,
    mul_comm (1 / 2 : ℂ) Complex.I]

/-- Basis expansion $L = \sqrt{\gamma/2}\,(h_1 + \mathrm{i} h_2)$ of the amplitude-damping jump
operator for $\gamma \ge 0$. -/
theorem amplitudeDampingJumpOp_eq_qubitBasis {γ : ℝ} (hγ : 0 ≤ γ) :
    amplitudeDampingJumpOp γ =
      (Real.sqrt (γ / 2) : ℂ) • (qubitBasis 1 + Complex.I • qubitBasis 2) := by
  rw [amplitudeDampingJumpOp_def, single_zero_one_eq_qubitBasis, smul_smul, Real.sqrt_div hγ 2]
  congr 1
  push_cast
  ring

/-- Vanishing $0$-th expansion coefficient $\ell^0 = 0$ of `amplitudeDampingJumpOp`. -/
theorem coframe_qubitBasis_zero_amplitudeDampingJumpOp (γ : ℝ) :
    coframe qubitBasis 0 (amplitudeDampingJumpOp γ) = 0 := by
  rw [amplitudeDampingJumpOp_def, single_zero_one_eq_qubitBasis, map_smul, map_smul, map_add,
    map_smul, coframe_apply_basis isHSOrthonormalBasis_qubitBasis,
    coframe_apply_basis isHSOrthonormalBasis_qubitBasis]
  simp

/-- First expansion coefficient $\ell^1 = \sqrt{\gamma/2}$ of `amplitudeDampingJumpOp` for
$\gamma \ge 0$. -/
theorem coframe_qubitBasis_one_amplitudeDampingJumpOp {γ : ℝ} (hγ : 0 ≤ γ) :
    coframe qubitBasis 1 (amplitudeDampingJumpOp γ) = (Real.sqrt (γ / 2) : ℂ) := by
  rw [amplitudeDampingJumpOp_eq_qubitBasis hγ, map_smul, map_add, map_smul,
    coframe_apply_basis isHSOrthonormalBasis_qubitBasis,
    coframe_apply_basis isHSOrthonormalBasis_qubitBasis]
  simp [(by decide : (1 : Fin 4) ≠ 2)]

/-- Second expansion coefficient $\ell^2 = \mathrm{i}\sqrt{\gamma/2}$ of `amplitudeDampingJumpOp`
for $\gamma \ge 0$. -/
theorem coframe_qubitBasis_two_amplitudeDampingJumpOp {γ : ℝ} (hγ : 0 ≤ γ) :
    coframe qubitBasis 2 (amplitudeDampingJumpOp γ) =
      Complex.I * (Real.sqrt (γ / 2) : ℂ) := by
  rw [amplitudeDampingJumpOp_eq_qubitBasis hγ, map_smul, map_add, map_smul,
    coframe_apply_basis isHSOrthonormalBasis_qubitBasis,
    coframe_apply_basis isHSOrthonormalBasis_qubitBasis]
  simp only [(by decide : (2 : Fin 4) ≠ 1), ↓reduceIte, smul_eq_mul, mul_one, zero_add]
  ring

/-- Vanishing $3$-rd expansion coefficient $\ell^3 = 0$ of `amplitudeDampingJumpOp`. -/
theorem coframe_qubitBasis_three_amplitudeDampingJumpOp (γ : ℝ) :
    coframe qubitBasis 3 (amplitudeDampingJumpOp γ) = 0 := by
  rw [amplitudeDampingJumpOp_def, single_zero_one_eq_qubitBasis, map_smul, map_smul, map_add,
    map_smul, coframe_apply_basis isHSOrthonormalBasis_qubitBasis,
    coframe_apply_basis isHSOrthonormalBasis_qubitBasis]
  simp [(by decide : (3 : Fin 4) ≠ 1), (by decide : (3 : Fin 4) ≠ 2)]

/-- The amplitude-damping GKLS dissipator $\mathcal{L}_{\mathrm{AD}}$ generated by the single
Lindblad operator `amplitudeDampingJumpOp γ`. -/
noncomputable def amplitudeDampingDissipator (γ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  gklsDissipator (1 : Matrix Unit Unit ℂ) (fun _ => amplitudeDampingJumpOp γ)

/-- Definitional unfolding of `amplitudeDampingDissipator`. -/
lemma amplitudeDampingDissipator_def (γ : ℝ) :
    amplitudeDampingDissipator γ =
      gklsDissipator (1 : Matrix Unit Unit ℂ) (fun _ => amplitudeDampingJumpOp γ) := by
  rfl

/-- Decomposition of $\mathcal{L}_{\mathrm{AD}}$ into universal elementary dissipative blocks for
$\gamma \ge 0$:
$\mathcal{L}_{\mathrm{AD}} = \frac{\gamma}{2}(\mathcal{D}_{11} + \mathcal{D}_{22} -
\mathrm{i}\mathcal{D}_{12} + \mathrm{i}\mathcal{D}_{21})$. -/
theorem amplitudeDampingDissipator_eq_elementaryDissipator {γ : ℝ} (hγ : 0 ≤ γ) :
    amplitudeDampingDissipator γ =
      ((γ / 2 : ℝ) : ℂ) •
        (elementaryDissipator qubitBasis 1 1 + elementaryDissipator qubitBasis 2 2 -
          Complex.I • elementaryDissipator qubitBasis 1 2 +
          Complex.I • elementaryDissipator qubitBasis 2 1) := by
  refine LinearMap.ext fun Z => ?_
  rw [amplitudeDampingDissipator_def, gklsDissipator_apply, Fintype.sum_unique, Fintype.sum_unique,
    Matrix.one_apply_eq, one_smul, physicalDissipatorBlock_eq_sum isHermitianHSBasis_qubitBasis]
  simp only [Fin.sum_univ_four, coframe_qubitBasis_zero_amplitudeDampingJumpOp,
    coframe_qubitBasis_one_amplitudeDampingJumpOp hγ,
    coframe_qubitBasis_two_amplitudeDampingJumpOp hγ,
    coframe_qubitBasis_three_amplitudeDampingJumpOp, map_zero, map_mul, Complex.conj_I,
    Complex.conj_ofReal, zero_mul, mul_zero, zero_smul, zero_add, add_zero,
    LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply]
  have hsq : (Real.sqrt (γ / 2) : ℂ) * (Real.sqrt (γ / 2) : ℂ) = ((γ / 2 : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (div_nonneg hγ (by norm_num))
  have hc12 : (Real.sqrt (γ / 2) : ℂ) * (-Complex.I * (Real.sqrt (γ / 2) : ℂ)) =
      -((γ / 2 : ℝ) : ℂ) * Complex.I := by
    calc
      (Real.sqrt (γ / 2) : ℂ) * (-Complex.I * (Real.sqrt (γ / 2) : ℂ)) =
          -((Real.sqrt (γ / 2) : ℂ) * (Real.sqrt (γ / 2) : ℂ)) * Complex.I := by ring
      _ = -((γ / 2 : ℝ) : ℂ) * Complex.I := by rw [hsq]
  have hc21 : Complex.I * (Real.sqrt (γ / 2) : ℂ) * (Real.sqrt (γ / 2) : ℂ) =
      ((γ / 2 : ℝ) : ℂ) * Complex.I := by
    calc
      Complex.I * (Real.sqrt (γ / 2) : ℂ) * (Real.sqrt (γ / 2) : ℂ) =
          ((Real.sqrt (γ / 2) : ℂ) * (Real.sqrt (γ / 2) : ℂ)) * Complex.I := by ring
      _ = ((γ / 2 : ℝ) : ℂ) * Complex.I := by rw [hsq]
  have hc22 : Complex.I * (Real.sqrt (γ / 2) : ℂ) * (-Complex.I * (Real.sqrt (γ / 2) : ℂ)) =
      ((γ / 2 : ℝ) : ℂ) := by
    calc
      Complex.I * (Real.sqrt (γ / 2) : ℂ) * (-Complex.I * (Real.sqrt (γ / 2) : ℂ)) =
          -(Complex.I * Complex.I) * ((Real.sqrt (γ / 2) : ℂ) * (Real.sqrt (γ / 2) : ℂ)) := by ring
      _ = ((γ / 2 : ℝ) : ℂ) := by rw [Complex.I_mul_I, neg_neg, one_mul, hsq]
  rw [hsq, hc12, hc21, hc22, smul_add, smul_sub, smul_add, smul_smul, smul_smul, neg_mul, neg_smul]
  abel

/-- Action of $\mathcal{L}_{\mathrm{AD}}$ on $h_0$:
$\mathcal{L}_{\mathrm{AD}}(h_0) = \gamma h_3$. -/
theorem amplitudeDampingDissipator_qubitBasis_zero {γ : ℝ} (hγ : 0 ≤ γ) :
    amplitudeDampingDissipator γ (qubitBasis 0) = (γ : ℂ) • qubitBasis 3 := by
  have hs0 : (1 : Fin 4) = (0 : Fin 3).succ := rfl
  have hs1 : (2 : Fin 4) = (1 : Fin 3).succ := rfl
  have hs2 : (3 : Fin 4) = (2 : Fin 3).succ := rfl
  rw [amplitudeDampingDissipator_eq_elementaryDissipator hγ, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, hs0, hs1, elementaryDissipator_qubitBasis_succ_succ_zero,
    elementaryDissipator_qubitBasis_succ_succ_zero,
    elementaryDissipator_qubitBasis_succ_succ_zero,
    elementaryDissipator_qubitBasis_succ_succ_zero]
  simp only [Fin.sum_univ_three, leviCivita3_self_left, leviCivita3_self_right,
    leviCivita3_self_outer, leviCivita3_zero_one_two, leviCivita3_one_zero_two,
    Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_neg, mul_zero, mul_one, mul_neg,
    zero_smul, one_smul, add_zero, zero_add, zero_sub, smul_smul, Complex.I_mul_I, neg_one_smul,
    neg_neg, ← hs2]
  rw [← two_smul ℂ, smul_smul]
  congr 1
  push_cast
  ring

/-- Action of $\mathcal{L}_{\mathrm{AD}}$ on $h_1$:
$\mathcal{L}_{\mathrm{AD}}(h_1) = -\frac{\gamma}{2} h_1$. -/
theorem amplitudeDampingDissipator_qubitBasis_one {γ : ℝ} (hγ : 0 ≤ γ) :
    amplitudeDampingDissipator γ (qubitBasis 1) = -((γ / 2 : ℝ) : ℂ) • qubitBasis 1 := by
  have hs0 : (1 : Fin 4) = (0 : Fin 3).succ := rfl
  have hs1 : (2 : Fin 4) = (1 : Fin 3).succ := rfl
  rw [amplitudeDampingDissipator_eq_elementaryDissipator hγ, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, hs0, hs1, elementaryDissipator_qubitBasis_succ_succ_succ,
    elementaryDissipator_qubitBasis_succ_succ_succ,
    elementaryDissipator_qubitBasis_succ_succ_succ,
    elementaryDissipator_qubitBasis_succ_succ_succ]
  simp only [↓reduceIte, (by decide : (0 : Fin 3) ≠ 1), (by decide : (1 : Fin 3) ≠ 0), one_smul,
    zero_smul, add_zero, zero_add, sub_zero, ← two_smul ℂ, smul_smul]
  norm_num [neg_smul]

/-- Action of $\mathcal{L}_{\mathrm{AD}}$ on $h_2$:
$\mathcal{L}_{\mathrm{AD}}(h_2) = -\frac{\gamma}{2} h_2$. -/
theorem amplitudeDampingDissipator_qubitBasis_two {γ : ℝ} (hγ : 0 ≤ γ) :
    amplitudeDampingDissipator γ (qubitBasis 2) = -((γ / 2 : ℝ) : ℂ) • qubitBasis 2 := by
  have hs0 : (1 : Fin 4) = (0 : Fin 3).succ := rfl
  have hs1 : (2 : Fin 4) = (1 : Fin 3).succ := rfl
  rw [amplitudeDampingDissipator_eq_elementaryDissipator hγ, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, hs0, hs1, elementaryDissipator_qubitBasis_succ_succ_succ,
    elementaryDissipator_qubitBasis_succ_succ_succ,
    elementaryDissipator_qubitBasis_succ_succ_succ,
    elementaryDissipator_qubitBasis_succ_succ_succ]
  simp only [↓reduceIte, (by decide : (0 : Fin 3) ≠ 1), (by decide : (1 : Fin 3) ≠ 0), one_smul,
    zero_smul, add_zero, zero_add, sub_zero, ← two_smul ℂ, smul_smul]
  norm_num [neg_smul]

/-- Action of $\mathcal{L}_{\mathrm{AD}}$ on $h_3$:
$\mathcal{L}_{\mathrm{AD}}(h_3) = -\gamma h_3$. -/
theorem amplitudeDampingDissipator_qubitBasis_three {γ : ℝ} (hγ : 0 ≤ γ) :
    amplitudeDampingDissipator γ (qubitBasis 3) = -(γ : ℂ) • qubitBasis 3 := by
  have hs0 : (1 : Fin 4) = (0 : Fin 3).succ := rfl
  have hs1 : (2 : Fin 4) = (1 : Fin 3).succ := rfl
  have hs2 : (3 : Fin 4) = (2 : Fin 3).succ := rfl
  rw [amplitudeDampingDissipator_eq_elementaryDissipator hγ, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, hs0, hs1, hs2, elementaryDissipator_qubitBasis_succ_succ_succ,
    elementaryDissipator_qubitBasis_succ_succ_succ,
    elementaryDissipator_qubitBasis_succ_succ_succ,
    elementaryDissipator_qubitBasis_succ_succ_succ]
  simp only [↓reduceIte, (by decide : (0 : Fin 3) ≠ 2), (by decide : (1 : Fin 3) ≠ 2),
    (by decide : (0 : Fin 3) ≠ 1), (by decide : (1 : Fin 3) ≠ 0), one_smul, zero_smul, add_zero,
    smul_zero, zero_sub, sub_zero, ← hs2]
  rw [← neg_add, ← two_smul ℂ, smul_neg, smul_smul, neg_smul]
  congr 2
  push_cast
  ring

/-- Explicit $4 \times 4$ matrix representation of $\mathcal{L}_{\mathrm{AD}}$ in the ordered
basis $(h_0, h_1, h_2, h_3)$ for $\gamma \ge 0$. -/
theorem superOpMatrix_amplitudeDampingDissipator {γ : ℝ} (hγ : 0 ≤ γ) :
    superOpMatrix qubitBasis (amplitudeDampingDissipator γ) =
      Matrix.of ![![0, 0, 0, 0], ![0, -((γ / 2 : ℝ) : ℂ), 0, 0],
        ![0, 0, -((γ / 2 : ℝ) : ℂ), 0], ![(γ : ℂ), 0, 0, -(γ : ℂ)]] := by
  rw [← Matrix.ext_iff, forall_fin_four]
  simp only [forall_fin_four, superOpMatrix_apply, Matrix.of_apply,
    amplitudeDampingDissipator_qubitBasis_zero hγ,
    amplitudeDampingDissipator_qubitBasis_one hγ,
    amplitudeDampingDissipator_qubitBasis_two hγ,
    amplitudeDampingDissipator_qubitBasis_three hγ, map_smul,
    coframe_apply_basis isHSOrthonormalBasis_qubitBasis, smul_eq_mul]
  simp

/-- Vanishing of the $0$-th row of $[\mathcal{L}_{\mathrm{AD}}]$, reflecting trace preservation. -/
theorem superOpMatrix_amplitudeDampingDissipator_zero_row (γ : ℝ) (j : Fin 4) :
    superOpMatrix qubitBasis (amplitudeDampingDissipator γ) 0 j = 0 := by
  rw [superOpMatrix_apply, amplitudeDampingDissipator_def, gklsDissipator_apply,
    Fintype.sum_unique, Fintype.sum_unique, Matrix.one_apply_eq, one_smul,
    ← physicalDissipatorKernel_def]
  exact physicalDissipatorKernel_zero_top isAdaptedHermitianHSBasis_qubitBasis _ () () j

/-- Nonvanishing $(3, 0)$ entry $[\mathcal{L}_{\mathrm{AD}}]^3{}_0 = \gamma$ in the $0$-th column
for $\gamma \ge 0$. -/
theorem superOpMatrix_amplitudeDampingDissipator_three_zero {γ : ℝ} (hγ : 0 ≤ γ) :
    superOpMatrix qubitBasis (amplitudeDampingDissipator γ) 3 0 = (γ : ℂ) := by
  rw [superOpMatrix_amplitudeDampingDissipator hγ]
  rfl

/-- Action of $\mathcal{L}_{\mathrm{AD}}$ on the identity operator for $\gamma \ge 0$:
$\mathcal{L}_{\mathrm{AD}}(\mathbb{I}) = \gamma \sigma_3$. -/
theorem amplitudeDampingDissipator_one_eq {γ : ℝ} (hγ : 0 ≤ γ) :
    amplitudeDampingDissipator γ 1 = (γ : ℂ) • pauliMatrix 2 := by
  have hone : (1 : Matrix (Fin 2) (Fin 2) ℂ) = (Real.sqrt 2 : ℂ) • qubitBasis 0 := by
    rw [qubitBasis_zero, smul_smul]
    have hsqrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have h1 : (Real.sqrt 2 : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 := by
      norm_cast
      exact mul_one_div_cancel hsqrt
    rw [h1, one_smul]
  rw [hone, map_smul, amplitudeDampingDissipator_qubitBasis_zero hγ, qubitBasis_three,
    smul_smul, smul_smul]
  congr 1
  have hsqrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have h1 : (Real.sqrt 2 : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 := by
    norm_cast
    exact mul_one_div_cancel hsqrt
  calc
    (Real.sqrt 2 : ℂ) * (γ : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) =
        (γ : ℂ) * ((Real.sqrt 2 : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) := by ring
    _ = (γ : ℂ) := by rw [h1, mul_one]

/-- Non-unitality of amplitude damping for $\gamma > 0$:
$\mathcal{L}_{\mathrm{AD}}(\mathbb{I}) \neq 0$. -/
theorem amplitudeDampingDissipator_one_ne_zero {γ : ℝ} (hγ : 0 < γ) :
    amplitudeDampingDissipator γ 1 ≠ 0 := by
  rw [amplitudeDampingDissipator_one_eq hγ.le]
  intro h0
  have h00 := congrFun₂ h0 0 0
  rw [Matrix.smul_apply, pauliMatrix_two_eq] at h00
  simp only [Matrix.sub_apply, Matrix.single, Matrix.of_apply, Matrix.zero_apply, ↓reduceIte,
    (by decide : (1 : Fin 2) ≠ 0), and_self, sub_zero, smul_eq_mul, mul_one,
    Complex.ofReal_eq_zero] at h00
  exact hγ.ne' h00

/-- Algebraic action of the amplitude-damping dissipator on a Bloch state for $\gamma \ge 0$:
$\mathcal{L}_{\mathrm{AD}}(\rho(r)) = \frac{1}{\sqrt{2}}(-\frac{\gamma}{2} r_1 h_1 -
\frac{\gamma}{2} r_2 h_2 + \gamma(1 - r_3) h_3)$. -/
theorem amplitudeDampingDissipator_blochState {γ : ℝ} (hγ : 0 ≤ γ) (r : Fin 3 → ℝ) :
    amplitudeDampingDissipator γ (blochState r) =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) •
        (((-(γ / 2) * r 0 : ℝ) : ℂ) • qubitBasis 1 +
          ((-(γ / 2) * r 1 : ℝ) : ℂ) • qubitBasis 2 +
          ((γ * (1 - r 2) : ℝ) : ℂ) • qubitBasis 3) := by
  rw [blochState_eq_qubitBasis, map_smul, map_add, Fin.sum_univ_three, map_add, map_add,
    map_smul, map_smul, map_smul]
  have hs0 : (0 : Fin 3).succ = 1 := rfl
  have hs1 : (1 : Fin 3).succ = 2 := rfl
  have hs2 : (2 : Fin 3).succ = 3 := rfl
  rw [hs0, hs1, hs2, amplitudeDampingDissipator_qubitBasis_zero hγ,
    amplitudeDampingDissipator_qubitBasis_one hγ, amplitudeDampingDissipator_qubitBasis_two hγ,
    amplitudeDampingDissipator_qubitBasis_three hγ]
  congr 1
  have h1 : (r 0 : ℂ) • (-((γ / 2 : ℝ) : ℂ) • qubitBasis 1) =
      ((-(γ / 2) * r 0 : ℝ) : ℂ) • qubitBasis 1 := by
    rw [smul_smul]
    congr 1
    push_cast
    ring
  have h2 : (r 1 : ℂ) • (-((γ / 2 : ℝ) : ℂ) • qubitBasis 2) =
      ((-(γ / 2) * r 1 : ℝ) : ℂ) • qubitBasis 2 := by
    rw [smul_smul]
    congr 1
    push_cast
    ring
  have h3 : (γ : ℂ) • qubitBasis 3 + (r 2 : ℂ) • (-(γ : ℂ) • qubitBasis 3) =
      ((γ * (1 - r 2) : ℝ) : ℂ) • qubitBasis 3 := by
    rw [smul_smul, ← add_smul]
    congr 1
    push_cast
    ring
  rw [h1, h2]
  have hrearr :
      (γ : ℂ) • qubitBasis 3 +
          ((((-(γ / 2) * r 0 : ℝ) : ℂ) • qubitBasis 1 +
            ((-(γ / 2) * r 1 : ℝ) : ℂ) • qubitBasis 2) +
            (r 2 : ℂ) • (-(γ : ℂ) • qubitBasis 3)) =
        (((-(γ / 2) * r 0 : ℝ) : ℂ) • qubitBasis 1 +
          ((-(γ / 2) * r 1 : ℝ) : ℂ) • qubitBasis 2) +
          ((γ : ℂ) • qubitBasis 3 + (r 2 : ℂ) • (-(γ : ℂ) • qubitBasis 3)) := by
    abel
  rw [hrearr, h3]

/-- Amplitude-damping differential Bloch equations for $\gamma \ge 0$: if
$\dot{\rho}(t) = \mathcal{L}_{\mathrm{AD}}(\rho(t))$ along $\rho(s) = \mathrm{blochState}(r(s))$,
then $\dot{r}_1 = -\frac{\gamma}{2} r_1$, $\dot{r}_2 = -\frac{\gamma}{2} r_2$, and
$\dot{r}_3 = \gamma(1 - r_3)$. -/
theorem hasDerivAt_bloch_amplitudeDamping {γ : ℝ} (hγ : 0 ≤ γ) {r : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hr : HasDerivAt (fun s => blochState (r s))
      (amplitudeDampingDissipator γ (blochState (r t))) t) :
    HasDerivAt (fun s => r s 0) (-(γ / 2) * r t 0) t ∧
      HasDerivAt (fun s => r s 1) (-(γ / 2) * r t 1) t ∧
      HasDerivAt (fun s => r s 2) (γ * (1 - r t 2)) t := by
  have hsqrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · have h0 := hasDerivAt_bloch_coord 0 hr
    have hc : Real.sqrt 2 *
        (coframe qubitBasis (0 : Fin 3).succ
          (amplitudeDampingDissipator γ (blochState (r t)))).re = -(γ / 2) * r t 0 := by
      have hs0 : (0 : Fin 3).succ = 1 := rfl
      rw [hs0, amplitudeDampingDissipator_blochState hγ, map_smul, map_add, map_add, map_smul,
        map_smul, map_smul, coframe_apply_basis isHSOrthonormalBasis_qubitBasis,
        coframe_apply_basis isHSOrthonormalBasis_qubitBasis,
        coframe_apply_basis isHSOrthonormalBasis_qubitBasis]
      simp only [↓reduceIte, (by decide : (1 : Fin 4) ≠ 2), (by decide : (1 : Fin 4) ≠ 3),
        smul_eq_mul, mul_one, mul_zero, add_zero, ← Complex.ofReal_mul, Complex.ofReal_re]
      field_simp [hsqrt]
    rwa [hc] at h0
  · have h1 := hasDerivAt_bloch_coord 1 hr
    have hc : Real.sqrt 2 *
        (coframe qubitBasis (1 : Fin 3).succ
          (amplitudeDampingDissipator γ (blochState (r t)))).re = -(γ / 2) * r t 1 := by
      have hs1 : (1 : Fin 3).succ = 2 := rfl
      rw [hs1, amplitudeDampingDissipator_blochState hγ, map_smul, map_add, map_add, map_smul,
        map_smul, map_smul, coframe_apply_basis isHSOrthonormalBasis_qubitBasis,
        coframe_apply_basis isHSOrthonormalBasis_qubitBasis,
        coframe_apply_basis isHSOrthonormalBasis_qubitBasis]
      simp only [(by decide : (2 : Fin 4) ≠ 1), ↓reduceIte, (by decide : (2 : Fin 4) ≠ 3),
        smul_eq_mul, mul_zero, mul_one, zero_add, add_zero, ← Complex.ofReal_mul,
        Complex.ofReal_re]
      field_simp [hsqrt]
    rwa [hc] at h1
  · have h2 := hasDerivAt_bloch_coord 2 hr
    have hc : Real.sqrt 2 *
        (coframe qubitBasis (2 : Fin 3).succ
          (amplitudeDampingDissipator γ (blochState (r t)))).re = γ * (1 - r t 2) := by
      have hs2 : (2 : Fin 3).succ = 3 := rfl
      rw [hs2, amplitudeDampingDissipator_blochState hγ, map_smul, map_add, map_add, map_smul,
        map_smul, map_smul, coframe_apply_basis isHSOrthonormalBasis_qubitBasis,
        coframe_apply_basis isHSOrthonormalBasis_qubitBasis,
        coframe_apply_basis isHSOrthonormalBasis_qubitBasis]
      simp only [(by decide : (3 : Fin 4) ≠ 1), (by decide : (3 : Fin 4) ≠ 2), ↓reduceIte,
        smul_eq_mul, mul_zero, mul_one, add_zero, zero_add, ← Complex.ofReal_mul,
        Complex.ofReal_re]
      field_simp [hsqrt]
    rwa [hc] at h2

private lemma isHermitian_singleChannel_dissipator (L : Matrix (Fin 2) (Fin 2) ℂ)
    {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X.IsHermitian) :
    (gklsDissipator (1 : Matrix Unit Unit ℂ) (fun _ => L) X).IsHermitian := by
  rw [gklsDissipator_apply, Fintype.sum_unique, Fintype.sum_unique, Matrix.one_apply_eq, one_smul,
    physicalDissipatorBlock_apply, Matrix.IsHermitian, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hX.eq, Matrix.mul_assoc, Matrix.conjTranspose_smul, conjTranspose_opAnticomm,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hX.eq]
  have h1 : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
  rw [h1]

/-- Every matrix element of the pure-dephasing channel $[\mathcal{L}_{\mathrm{deph}}]$ in the
Hermitian basis `qubitBasis` is real. -/
theorem im_superOpMatrix_dephasingDissipator (κ : ℝ) (i j : Fin 4) :
    (superOpMatrix qubitBasis (dephasingDissipator κ) i j).im = 0 := by
  rw [superOpMatrix_apply, dephasingDissipator_def]
  exact coframe_im_eq_zero_of_isHermitian isHermitianHSBasis_qubitBasis
    (isHermitian_singleChannel_dissipator (dephasingJumpOp κ) (isHermitian_qubitBasis j)) i

/-- Every matrix element of the amplitude-damping channel $[\mathcal{L}_{\mathrm{AD}}]$ in the
Hermitian basis `qubitBasis` is real. -/
theorem im_superOpMatrix_amplitudeDampingDissipator (γ : ℝ) (i j : Fin 4) :
    (superOpMatrix qubitBasis (amplitudeDampingDissipator γ) i j).im = 0 := by
  rw [superOpMatrix_apply, amplitudeDampingDissipator_def]
  exact coframe_im_eq_zero_of_isHermitian isHermitianHSBasis_qubitBasis
    (isHermitian_singleChannel_dissipator (amplitudeDampingJumpOp γ) (isHermitian_qubitBasis j)) i

end AmplitudeDamping

end Papers.arxiv_2607_04052
