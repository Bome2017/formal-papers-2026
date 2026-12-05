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
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Internal Left–Right Lie–Jordan Transports

This module formalizes Section 6 of *A Lie-Jordan Geometric Formulation of Lindblad Dynamics*
(`arXiv:2607.04052v1`), developing the internal left and right Lie–Jordan transport operators
$\nabla^{(+)}_\mu$ and $\nabla^{(-)}_\mu$, their identification with twice the left and right
regular actions on $\mathcal{B}(\mathcal{H})$, the ordered Jordan correction
$\nabla^{(-J)}_{\mu\nu}$, the transport and symmetrized transport representations of the
universal elementary dissipative maps $\mathcal{D}_{\mu\nu}$, associative compatibility
$[\nabla^{(-)}_\nu, \nabla^{(+)}_\mu] = 0$ and its structure-constant identity, the $(3, 1)$
tensorial transformation law under basis changes (with real orthogonal transformations between
Hermitian Hilbert–Schmidt bases), the affine connection extension on $\mathcal{B}(\mathcal{H})$
together with GKLS tangency and positive state-space invariance, and the complete dictionary with
the structure-constant supermatrix formalism of Bixano et al.

## Main declarations

- `Papers.«arxiv-2607.04052».leftTransportCoeff`,
  `Papers.«arxiv-2607.04052».rightTransportCoeff`,
  `Papers.«arxiv-2607.04052».leftTransport`, `Papers.«arxiv-2607.04052».rightTransport`:
  transport coefficients $\Gamma^{(\pm)}_{\mu\nu}{}^\sigma = B_{\mu\nu}{}^\sigma \pm
  C_{\mu\nu}{}^\sigma$ and linear transport superoperators $\nabla^{(\pm)}_\mu$.
- `Papers.«arxiv-2607.04052».leftTransport_apply_eq_two_smul_mul`,
  `Papers.«arxiv-2607.04052».rightTransport_apply_eq_two_smul_mul`: identification with twice
  the left and right regular actions ($2 h_\mu Z$ and $2 Z h_\mu$).
- `Papers.«arxiv-2607.04052».jordanTransport`, `Papers.«arxiv-2607.04052».lieTransport`,
  `Papers.«arxiv-2607.04052».orderedJordanCorrection`,
  `Papers.«arxiv-2607.04052».elementaryDissipator_eq_transport`: recovery of Jordan and Lie
  actions, ordered Jordan correction $\nabla^{(-J)}_{\mu\nu}$, and transport representation of
  $\mathcal{D}_{\mu\nu}$.
- `Papers.«arxiv-2607.04052».superOpComm_rightTransport_leftTransport`,
  `Papers.«arxiv-2607.04052».sum_BC_associativity`,
  `Papers.«arxiv-2607.04052».elementaryDissipator_eq_symmetrized_transport`: mixed left–right
  commutativity, $B \pm C$ associativity identity, and symmetrized transport formula.
- `Papers.«arxiv-2607.04052».universalDissipatorTensor_basis_change`,
  `Papers.«arxiv-2607.04052».basisChange_mem_orthogonalGroup`: $(3, 1)$-tensor transformation law
  and real orthogonality of Hermitian Hilbert–Schmidt basis changes.
- `Papers.«arxiv-2607.04052».affineLeftConnection`,
  `Papers.«arxiv-2607.04052».affineRightConnection`,
  `Papers.«arxiv-2607.04052».isQDSGenerator_gklsFullGen`,
  `Papers.«arxiv-2607.04052».superopExp_gklsFullGen_mem_stateSpace`: affine linear connections on
  $M_d(\mathbb{C})$, Leibniz rule, tangency to the trace-one Hermitian hyperplane, and dynamical
  preservation of the state space $\mathcal{S}(\mathcal{H})$.
- `Papers.«arxiv-2607.04052».kunoldB`, `Papers.«arxiv-2607.04052».kunoldC`,
  `Papers.«arxiv-2607.04052».kunoldZ`, `Papers.«arxiv-2607.04052».kunoldZConj`,
  `Papers.«arxiv-2607.04052».kunoldX`, `Papers.«arxiv-2607.04052».elementaryDissipator_eq_kunold`:
  superoperators of Bixano et al. and exact operator-level dictionary identities.

## Source correspondence

- `paper-arxiv.tex` (`\label{Sec:InternalTransports}`):
  - Equations `\eqref{eq:nabla-plus-minus}`, `\eqref{eq:nabla-plus}`, `\eqref{eq:nabla-minus}`,
    and Proposition Left and right regular actions (`\eqref{eq:left-right-actions}`,
    `\eqref{eq:left-action}`, `\eqref{eq:right-action}`): `leftTransportCoeff`,
    `rightTransportCoeff`, `leftTransport`, `rightTransport`, `leftTransport_basis`,
    `rightTransport_basis`, `leftTransport_eq_jordanSuperOp_add_lieSuperOp`,
    `rightTransport_eq_jordanSuperOp_sub_lieSuperOp`, `leftTransport_apply_eq_two_smul_mul`,
    `rightTransport_apply_eq_two_smul_mul`.
  - Equations `\eqref{eq:nabla-J}`, `\eqref{eq:nabla-C}`, `\eqref{eq:anchor-D-def}`,
    `\eqref{eq:ordered-Jordan-action}`, and `\eqref{eq:internal-D-operator-def}`:
    `rightTransportCoeff_eq_leftTransportCoeff_swap`, `jordanTransport`, `lieTransport`,
    `jordanTransport_eq_jordanSuperOp`, `lieTransport_eq_lieSuperOp`, `orderedJordanCorrection`,
    `sum_rightTransportCoeff_smul_basis`, `orderedJordanCorrection_apply_eq`,
    `quarter_rightTransport_leftTransport_apply`, `quarter_orderedJordanCorrection_apply`,
    `elementaryDissipator_eq_transport`.
  - Proposition Mixed left–right compatibility (`\eqref{eq:mixed-transport-commutator-zero}`),
    `\eqref{eq:BC-associativity-identity}`, and `\eqref{eq:D-symmetrized}`:
    `rightTransport_comp_leftTransport`, `superOpComm_rightTransport_leftTransport`,
    `sum_BC_associativity`, `elementaryDissipator_eq_symmetrized_transport`.
  - Tensorial character (`\eqref{eq:D-tensor-transformation}`):
    `elementaryDissipator_basis_change_eq_sum`, `universalDissipatorTensor_basis_change`,
    `basisChange_im_eq_zero`, `basisChange_mul_transpose_eq_one`,
    `basisChange_transpose_mul_eq_one`, `basisChange_mem_orthogonalGroup`.
  - Affine geometric interpretation (`\eqref{eq:affine-connection-extension}`):
    `affineLeftConnection`, `affineRightConnection`, `affineLeftConnection_basis`,
    `affineRightConnection_basis`, `affineLeftConnection_smul_left`,
    `affineRightConnection_smul_left`, `affineLeftConnection_smul_right`,
    `affineRightConnection_smul_right`, `affineLeftConnection_const`,
    `affineRightConnection_const`, `traceOneHermitianSet`, `stateSpace_subset_traceOneHermitianSet`,
    `convex_traceOneHermitianSet`, `pos_rank_and_rank_le_of_mem_stateSpace`,
    `posDef_iff_rank_eq_card_of_mem_stateSpace`, `gklsFullGen_isHermitian_and_trace_eq_zero`,
    `isQDSGenerator_gklsFullGen`, `superopExp_gklsFullGen_mem_stateSpace`.
  - Dictionary Table (`\label{tab:Kunold-Bixano-dictionary}`): `realJordanStructConst`,
    `realLieStructConst`, `kunoldB`, `kunoldC`, `kunoldZ`, `kunoldZConj`, `kunoldX`,
    `kunoldZCoeff`, `coframe_kunoldZConj_basis`, `kunoldB_eq_jordanSuperOp`,
    `kunoldC_eq_I_smul_lieSuperOp`, `leftTransport_eq_kunoldZConj`, `rightTransport_eq_kunoldZ`,
    `kunoldX_swap_eq_bimodule`, `kunoldX_swap_apply`,
    `orderedJordanCorrection_eq_sum_kunoldZCoeff`, `elementaryDissipator_eq_kunold`,
    `gklsDissipator_eq_sum_kunold`, `superOpComm_kunoldZ_kunoldZConj`.
-/

public section

namespace Papers.arxiv_2607_04052

open scoped Matrix ComplexConjugate ComplexOrder

section TransportOperators

variable {ι κ : Type*} [Fintype ι]

/-- Internal left transport structure coefficient
$\Gamma^{(+)}_{\mu\nu}{}^\sigma := B_{\mu\nu}{}^\sigma + C_{\mu\nu}{}^\sigma$. -/
def leftTransportCoeff (h : κ → Matrix ι ι ℂ) (μ ν σ : κ) : ℂ :=
  jordanStructConst h μ ν σ + lieStructConst h μ ν σ

/-- Internal right transport structure coefficient
$\Gamma^{(-)}_{\mu\nu}{}^\sigma := B_{\mu\nu}{}^\sigma - C_{\mu\nu}{}^\sigma$. -/
def rightTransportCoeff (h : κ → Matrix ι ι ℂ) (μ ν σ : κ) : ℂ :=
  jordanStructConst h μ ν σ - lieStructConst h μ ν σ

/-- Definitional unfolding of `leftTransportCoeff`. -/
lemma leftTransportCoeff_def (h : κ → Matrix ι ι ℂ) (μ ν σ : κ) :
    leftTransportCoeff h μ ν σ = jordanStructConst h μ ν σ + lieStructConst h μ ν σ := by
  rfl

/-- Definitional unfolding of `rightTransportCoeff`. -/
lemma rightTransportCoeff_def (h : κ → Matrix ι ι ℂ) (μ ν σ : κ) :
    rightTransportCoeff h μ ν σ = jordanStructConst h μ ν σ - lieStructConst h μ ν σ := by
  rfl

/-- Lower-index transposition symmetry relating right and left transport coefficients:
$\Gamma^{(-)}_{\mu\nu}{}^\sigma = \Gamma^{(+)}_{\nu\mu}{}^\sigma$. -/
theorem rightTransportCoeff_eq_leftTransportCoeff_swap (h : κ → Matrix ι ι ℂ) (μ ν σ : κ) :
    rightTransportCoeff h μ ν σ = leftTransportCoeff h ν μ σ := by
  rw [rightTransportCoeff_def, leftTransportCoeff_def, jordanStructConst_symm h μ ν σ,
    lieStructConst_skew h μ ν σ, sub_eq_add_neg, neg_neg]

/-- Internal left transport superoperator $\nabla^{(+)}_\mu$ defined by linear extension of
$h_\nu \mapsto \sum_\sigma \Gamma^{(+)}_{\mu\nu}{}^\sigma h_\sigma$ via the dual coframe. -/
def leftTransport [Fintype κ] (h : κ → Matrix ι ι ℂ) (μ : κ) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun Z := ∑ ν : κ, coframe h ν Z • ∑ σ : κ, leftTransportCoeff h μ ν σ • h σ
  map_add' Z₁ Z₂ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [map_add, add_smul]
  map_smul' c Z := by
    rw [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [map_smul, smul_eq_mul, mul_smul]

/-- Internal right transport superoperator $\nabla^{(-)}_\mu$ defined by linear extension of
$h_\nu \mapsto \sum_\sigma \Gamma^{(-)}_{\mu\nu}{}^\sigma h_\sigma$ via the dual coframe. -/
def rightTransport [Fintype κ] (h : κ → Matrix ι ι ℂ) (μ : κ) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun Z := ∑ ν : κ, coframe h ν Z • ∑ σ : κ, rightTransportCoeff h μ ν σ • h σ
  map_add' Z₁ Z₂ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [map_add, add_smul]
  map_smul' c Z := by
    rw [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [map_smul, smul_eq_mul, mul_smul]

/-- Evaluation lemma for `leftTransport`. -/
@[simp, grind =]
lemma leftTransport_apply [Fintype κ] (h : κ → Matrix ι ι ℂ) (μ : κ) (Z : Matrix ι ι ℂ) :
    leftTransport h μ Z =
      ∑ ν : κ, coframe h ν Z • ∑ σ : κ, leftTransportCoeff h μ ν σ • h σ := by
  rfl

/-- Evaluation lemma for `rightTransport`. -/
@[simp, grind =]
lemma rightTransport_apply [Fintype κ] (h : κ → Matrix ι ι ℂ) (μ : κ) (Z : Matrix ι ι ℂ) :
    rightTransport h μ Z =
      ∑ ν : κ, coframe h ν Z • ∑ σ : κ, rightTransportCoeff h μ ν σ • h σ := by
  rfl

/-- Symmetrized Jordan transport superoperator
$\nabla^{(J)}_\mu := \frac{1}{2}(\nabla^{(+)}_\mu + \nabla^{(-)}_\mu)$. -/
noncomputable def jordanTransport [Fintype κ] (h : κ → Matrix ι ι ℂ) (μ : κ) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  (1 / 2 : ℂ) • (leftTransport h μ + rightTransport h μ)

/-- Antisymmetrized Lie transport superoperator
$\nabla^{(C)}_\mu := \frac{1}{2}(\nabla^{(+)}_\mu - \nabla^{(-)}_\mu)$. -/
noncomputable def lieTransport [Fintype κ] (h : κ → Matrix ι ι ℂ) (μ : κ) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  (1 / 2 : ℂ) • (leftTransport h μ - rightTransport h μ)

/-- Definitional unfolding of `jordanTransport`. -/
lemma jordanTransport_def [Fintype κ] (h : κ → Matrix ι ι ℂ) (μ : κ) :
    jordanTransport h μ = (1 / 2 : ℂ) • (leftTransport h μ + rightTransport h μ) := by
  rfl

/-- Definitional unfolding of `lieTransport`. -/
lemma lieTransport_def [Fintype κ] (h : κ → Matrix ι ι ℂ) (μ : κ) :
    lieTransport h μ = (1 / 2 : ℂ) • (leftTransport h μ - rightTransport h μ) := by
  rfl

/-- Evaluation lemma for `jordanTransport`. -/
@[simp, grind =]
lemma jordanTransport_apply [Fintype κ] (h : κ → Matrix ι ι ℂ) (μ : κ) (Z : Matrix ι ι ℂ) :
    jordanTransport h μ Z = (1 / 2 : ℂ) • (leftTransport h μ Z + rightTransport h μ Z) := by
  rfl

/-- Evaluation lemma for `lieTransport`. -/
@[simp, grind =]
lemma lieTransport_apply [Fintype κ] (h : κ → Matrix ι ι ℂ) (μ : κ) (Z : Matrix ι ι ℂ) :
    lieTransport h μ Z = (1 / 2 : ℂ) • (leftTransport h μ Z - rightTransport h μ Z) := by
  rfl

/-- Ordered Jordan correction superoperator
$\nabla^{(-J)}_{\mu\nu} := \sum_m \Gamma^{(-)}_{\mu\nu}{}^m \nabla^{(J)}_m$. -/
noncomputable def orderedJordanCorrection [Fintype κ] (h : κ → Matrix ι ι ℂ) (μ ν : κ) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  ∑ m : κ, rightTransportCoeff h μ ν m • jordanTransport h m

/-- Definitional unfolding of `orderedJordanCorrection`. -/
lemma orderedJordanCorrection_def [Fintype κ] (h : κ → Matrix ι ι ℂ) (μ ν : κ) :
    orderedJordanCorrection h μ ν =
      ∑ m : κ, rightTransportCoeff h μ ν m • jordanTransport h m := by
  rfl

/-- Evaluation lemma for `orderedJordanCorrection`. -/
@[simp, grind =]
lemma orderedJordanCorrection_apply [Fintype κ] (h : κ → Matrix ι ι ℂ) (μ ν : κ)
    (Z : Matrix ι ι ℂ) :
    orderedJordanCorrection h μ ν Z =
      ∑ m : κ, rightTransportCoeff h μ ν m • jordanTransport h m Z := by
  simp [orderedJordanCorrection]

variable [Fintype κ] [DecidableEq κ]

/-- Action of `leftTransport` on an orthonormal basis element:
$\nabla^{(+)}_\mu h_\nu = \sum_\sigma \Gamma^{(+)}_{\mu\nu}{}^\sigma h_\sigma$. -/
theorem leftTransport_basis {h : κ → Matrix ι ι ℂ} (hh : IsHSOrthonormalBasis h) (μ ν : κ) :
    leftTransport h μ (h ν) = ∑ σ : κ, leftTransportCoeff h μ ν σ • h σ := by
  rw [leftTransport_apply]
  simp [coframe_apply_basis hh]

/-- Action of `rightTransport` on an orthonormal basis element:
$\nabla^{(-)}_\mu h_\nu = \sum_\sigma \Gamma^{(-)}_{\mu\nu}{}^\sigma h_\sigma$. -/
theorem rightTransport_basis {h : κ → Matrix ι ι ℂ} (hh : IsHSOrthonormalBasis h) (μ ν : κ) :
    rightTransport h μ (h ν) = ∑ σ : κ, rightTransportCoeff h μ ν σ • h σ := by
  rw [rightTransport_apply]
  simp [coframe_apply_basis hh]

/-- Matrix elements of `leftTransport` in an orthonormal basis:
$\theta^\sigma(\nabla^{(+)}_\mu h_\nu) = \Gamma^{(+)}_{\mu\nu}{}^\sigma$. -/
theorem coframe_leftTransport_basis {h : κ → Matrix ι ι ℂ} (hh : IsHSOrthonormalBasis h)
    (μ ν σ : κ) :
    coframe h σ (leftTransport h μ (h ν)) = leftTransportCoeff h μ ν σ := by
  rw [leftTransport_basis hh, map_sum]
  simp [coframe_apply_basis hh]

/-- Matrix elements of `rightTransport` in an orthonormal basis:
$\theta^\sigma(\nabla^{(-)}_\mu h_\nu) = \Gamma^{(-)}_{\mu\nu}{}^\sigma$. -/
theorem coframe_rightTransport_basis {h : κ → Matrix ι ι ℂ} (hh : IsHSOrthonormalBasis h)
    (μ ν σ : κ) :
    coframe h σ (rightTransport h μ (h ν)) = rightTransportCoeff h μ ν σ := by
  rw [rightTransport_basis hh, map_sum]
  simp [coframe_apply_basis hh]

/-- Decomposition of the left transport superoperator into Jordan and Lie superoperators:
$\nabla^{(+)}_\mu = \widetilde{e}_\mu + e_\mu$. -/
theorem leftTransport_eq_jordanSuperOp_add_lieSuperOp {h : κ → Matrix ι ι ℂ}
    (hh : IsHSOrthonormalBasis h) (μ : κ) :
    leftTransport h μ = jordanSuperOp h μ + lieSuperOp h μ := by
  refine LinearMap.ext fun Z => ?_
  rw [leftTransport_apply, LinearMap.add_apply]
  conv_rhs =>
    rw [eq_sum_coframe_smul hh Z, map_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [map_smul, map_smul, ← smul_add, jordanSuperOp_apply, lieSuperOp_apply,
    opAnticomm_basis_eq_sum hh, opComm_basis_eq_sum hh, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [leftTransportCoeff_def, add_smul]

/-- Decomposition of the right transport superoperator into Jordan and Lie superoperators:
$\nabla^{(-)}_\mu = \widetilde{e}_\mu - e_\mu$. -/
theorem rightTransport_eq_jordanSuperOp_sub_lieSuperOp {h : κ → Matrix ι ι ℂ}
    (hh : IsHSOrthonormalBasis h) (μ : κ) :
    rightTransport h μ = jordanSuperOp h μ - lieSuperOp h μ := by
  refine LinearMap.ext fun Z => ?_
  rw [rightTransport_apply, LinearMap.sub_apply]
  conv_rhs =>
    rw [eq_sum_coframe_smul hh Z, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [map_smul, map_smul, ← smul_sub, jordanSuperOp_apply, lieSuperOp_apply,
    opAnticomm_basis_eq_sum hh, opComm_basis_eq_sum hh, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [rightTransportCoeff_def, sub_smul]

/-- The internal left transport operator coincides with twice the left regular action:
$\nabla^{(+)}_\mu Z = 2 h_\mu Z$. -/
theorem leftTransport_apply_eq_two_smul_mul {h : κ → Matrix ι ι ℂ} (hh : IsHSOrthonormalBasis h)
    (μ : κ) (Z : Matrix ι ι ℂ) :
    leftTransport h μ Z = (2 : ℂ) • (h μ * Z) := by
  rw [LinearMap.congr_fun (leftTransport_eq_jordanSuperOp_add_lieSuperOp hh μ) Z,
    LinearMap.add_apply, jordanSuperOp_apply, lieSuperOp_apply, opAnticomm_def, opComm_def,
    two_smul]
  abel

/-- The internal right transport operator coincides with twice the right regular action:
$\nabla^{(-)}_\mu Z = 2 Z h_\mu$. -/
theorem rightTransport_apply_eq_two_smul_mul {h : κ → Matrix ι ι ℂ} (hh : IsHSOrthonormalBasis h)
    (μ : κ) (Z : Matrix ι ι ℂ) :
    rightTransport h μ Z = (2 : ℂ) • (Z * h μ) := by
  rw [LinearMap.congr_fun (rightTransport_eq_jordanSuperOp_sub_lieSuperOp hh μ) Z,
    LinearMap.sub_apply, jordanSuperOp_apply, lieSuperOp_apply, opAnticomm_def, opComm_def,
    two_smul]
  abel

/-- Recovery of the Jordan superoperator from the left and right transports:
$\nabla^{(J)}_\mu = \widetilde{e}_\mu$. -/
theorem jordanTransport_eq_jordanSuperOp {h : κ → Matrix ι ι ℂ} (hh : IsHSOrthonormalBasis h)
    (μ : κ) :
    jordanTransport h μ = jordanSuperOp h μ := by
  refine LinearMap.ext fun Z => ?_
  rw [jordanTransport_apply, leftTransport_apply_eq_two_smul_mul hh,
    rightTransport_apply_eq_two_smul_mul hh, ← smul_add, smul_smul, jordanSuperOp_apply,
    opAnticomm_def]
  norm_num

/-- Action of `jordanTransport` as the operator anticommutator:
$\nabla^{(J)}_\mu Z = \{h_\mu, Z\}$. -/
theorem jordanTransport_apply_eq_opAnticomm {h : κ → Matrix ι ι ℂ} (hh : IsHSOrthonormalBasis h)
    (μ : κ) (Z : Matrix ι ι ℂ) :
    jordanTransport h μ Z = opAnticomm (h μ) Z := by
  rw [LinearMap.congr_fun (jordanTransport_eq_jordanSuperOp hh μ) Z, jordanSuperOp_apply]

/-- Recovery of the Lie superoperator from the left and right transports:
$\nabla^{(C)}_\mu = e_\mu$. -/
theorem lieTransport_eq_lieSuperOp {h : κ → Matrix ι ι ℂ} (hh : IsHSOrthonormalBasis h)
    (μ : κ) :
    lieTransport h μ = lieSuperOp h μ := by
  refine LinearMap.ext fun Z => ?_
  rw [lieTransport_apply, leftTransport_apply_eq_two_smul_mul hh,
    rightTransport_apply_eq_two_smul_mul hh, ← smul_sub, smul_smul, lieSuperOp_apply, opComm_def]
  norm_num

/-- Action of `lieTransport` as the operator commutator:
$\nabla^{(C)}_\mu Z = [h_\mu, Z]$. -/
theorem lieTransport_apply_eq_opComm {h : κ → Matrix ι ι ℂ} (hh : IsHSOrthonormalBasis h)
    (μ : κ) (Z : Matrix ι ι ℂ) :
    lieTransport h μ Z = opComm (h μ) Z := by
  rw [LinearMap.congr_fun (lieTransport_eq_lieSuperOp hh μ) Z, lieSuperOp_apply]

/-- Ordered basis product identity for the right transport coefficients:
$\sum_m \Gamma^{(-)}_{\mu\nu}{}^m h_m = 2 h_\nu h_\mu$. -/
theorem sum_rightTransportCoeff_smul_basis {h : κ → Matrix ι ι ℂ} (hh : IsHSOrthonormalBasis h)
    (μ ν : κ) :
    ∑ m : κ, rightTransportCoeff h μ ν m • h m = (2 : ℂ) • (h ν * h μ) := by
  rw [basis_mul_swap_eq_half_sub_BC hh μ ν, smul_smul]
  norm_num
  rfl

private lemma opAnticomm_sum_left_local {β : Type*} (s : Finset β) (f : β → Matrix ι ι ℂ)
    (Z : Matrix ι ι ℂ) :
    opAnticomm (∑ i ∈ s, f i) Z = ∑ i ∈ s, opAnticomm (f i) Z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [opAnticomm_def]
  | @insert x s hx ih =>
      rw [Finset.sum_insert hx, opAnticomm_add_left, Finset.sum_insert hx, ih]

/-- Operator action of the ordered Jordan correction:
$\nabla^{(-J)}_{\mu\nu} Z = 2\{h_\nu h_\mu, Z\}$. -/
theorem orderedJordanCorrection_apply_eq {h : κ → Matrix ι ι ℂ} (hh : IsHSOrthonormalBasis h)
    (μ ν : κ) (Z : Matrix ι ι ℂ) :
    orderedJordanCorrection h μ ν Z = (2 : ℂ) • opAnticomm (h ν * h μ) Z := by
  rw [orderedJordanCorrection_apply]
  have h1 : (∑ m : κ, rightTransportCoeff h μ ν m • jordanTransport h m Z) =
      opAnticomm (∑ m : κ, rightTransportCoeff h μ ν m • h m) Z := by
    rw [opAnticomm_sum_left_local]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [jordanTransport_apply_eq_opAnticomm hh, opAnticomm_smul_left]
  rw [h1, sum_rightTransportCoeff_smul_basis hh, opAnticomm_smul_left]

end TransportOperators

section TransportDissipatorAndAssociativity

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Bimodule sandwich action represented as a quarter of the composed left and right transports:
$\frac{1}{4}\nabla^{(-)}_\nu \nabla^{(+)}_\mu Z = h_\mu Z h_\nu$. -/
theorem quarter_rightTransport_leftTransport_apply {h : κ → Matrix ι ι ℂ}
    (hh : IsHSOrthonormalBasis h) (μ ν : κ) (Z : Matrix ι ι ℂ) :
    (1 / 4 : ℂ) • rightTransport h ν (leftTransport h μ Z) = h μ * Z * h ν := by
  rw [leftTransport_apply_eq_two_smul_mul hh, rightTransport_apply_eq_two_smul_mul hh,
    Matrix.smul_mul, smul_smul, smul_smul]
  norm_num

/-- Anticommutator dissipative contribution represented via the ordered Jordan correction:
$\frac{1}{4}\nabla^{(-J)}_{\mu\nu} Z = \frac{1}{2}\{h_\nu h_\mu, Z\}$. -/
theorem quarter_orderedJordanCorrection_apply {h : κ → Matrix ι ι ℂ}
    (hh : IsHSOrthonormalBasis h) (μ ν : κ) (Z : Matrix ι ι ℂ) :
    (1 / 4 : ℂ) • orderedJordanCorrection h μ ν Z = (1 / 2 : ℂ) • opAnticomm (h ν * h μ) Z := by
  rw [orderedJordanCorrection_apply_eq hh, smul_smul]
  norm_num

/-- Transport representation of the universal elementary dissipative superoperator:
$\mathcal{D}_{\mu\nu} = \frac{1}{4}(\nabla^{(-)}_\nu \circ \nabla^{(+)}_\mu -
\nabla^{(-J)}_{\mu\nu})$. -/
theorem elementaryDissipator_eq_transport {h : κ → Matrix ι ι ℂ} (hh : IsHSOrthonormalBasis h)
    (μ ν : κ) :
    elementaryDissipator h μ ν =
      (1 / 4 : ℂ) • ((rightTransport h ν).comp (leftTransport h μ) -
        orderedJordanCorrection h μ ν) := by
  refine LinearMap.ext fun Z => ?_
  rw [elementaryDissipator_apply, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    smul_sub, quarter_rightTransport_leftTransport_apply hh,
    quarter_orderedJordanCorrection_apply hh]

/-- Pointwise transport representation of $\mathcal{D}_{\mu\nu}(Z)$. -/
theorem elementaryDissipator_apply_eq_transport {h : κ → Matrix ι ι ℂ}
    (hh : IsHSOrthonormalBasis h) (μ ν : κ) (Z : Matrix ι ι ℂ) :
    elementaryDissipator h μ ν Z =
      (1 / 4 : ℂ) • (rightTransport h ν (leftTransport h μ Z) -
        orderedJordanCorrection h μ ν Z) := by
  exact LinearMap.congr_fun (elementaryDissipator_eq_transport hh μ ν) Z

/-- Commutation of left and right transport compositions from associativity of matrix
multiplication: $\nabla^{(-)}_\nu \circ \nabla^{(+)}_\mu = \nabla^{(+)}_\mu \circ
\nabla^{(-)}_\nu$. -/
theorem rightTransport_comp_leftTransport {h : κ → Matrix ι ι ℂ} (hh : IsHSOrthonormalBasis h)
    (μ ν : κ) :
    (rightTransport h ν).comp (leftTransport h μ) =
      (leftTransport h μ).comp (rightTransport h ν) := by
  refine LinearMap.ext fun Z => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, leftTransport_apply_eq_two_smul_mul hh,
    rightTransport_apply_eq_two_smul_mul hh, rightTransport_apply_eq_two_smul_mul hh,
    leftTransport_apply_eq_two_smul_mul hh, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
    Matrix.mul_assoc]

/-- Mixed left–right transport compatibility: $[\nabla^{(-)}_\nu, \nabla^{(+)}_\mu] = 0$. -/
theorem superOpComm_rightTransport_leftTransport {h : κ → Matrix ι ι ℂ}
    (hh : IsHSOrthonormalBasis h) (μ ν : κ) :
    superOpComm (rightTransport h ν) (leftTransport h μ) = 0 := by
  rw [superOpComm_def, rightTransport_comp_leftTransport hh, sub_self]

/-- Component associativity identity for the Lie–Jordan structure constants:
$\sum_p (B_{\mu\sigma}{}^p + C_{\mu\sigma}{}^p)(B_{\nu p}{}^\delta - C_{\nu p}{}^\delta) =
\sum_p (B_{\nu\sigma}{}^p - C_{\nu\sigma}{}^p)(B_{\mu p}{}^\delta + C_{\mu p}{}^\delta)$. -/
theorem sum_BC_associativity {h : κ → Matrix ι ι ℂ} (hh : IsHSOrthonormalBasis h)
    (μ ν σ δ : κ) :
    ∑ p : κ, (jordanStructConst h μ σ p + lieStructConst h μ σ p) *
        (jordanStructConst h ν p δ - lieStructConst h ν p δ) =
      ∑ p : κ, (jordanStructConst h ν σ p - lieStructConst h ν σ p) *
        (jordanStructConst h μ p δ + lieStructConst h μ p δ) := by
  have hcomm := congrArg (coframe h δ)
    (LinearMap.congr_fun (rightTransport_comp_leftTransport hh μ ν) (h σ))
  have hlhs : coframe h δ (rightTransport h ν (leftTransport h μ (h σ))) =
      ∑ p : κ, (jordanStructConst h μ σ p + lieStructConst h μ σ p) *
        (jordanStructConst h ν p δ - lieStructConst h ν p δ) := by
    rw [leftTransport_basis hh, map_sum, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, coframe_rightTransport_basis hh, leftTransportCoeff_def,
      rightTransportCoeff_def]
  have hrhs : coframe h δ (leftTransport h μ (rightTransport h ν (h σ))) =
      ∑ p : κ, (jordanStructConst h ν σ p - lieStructConst h ν σ p) *
        (jordanStructConst h μ p δ + lieStructConst h μ p δ) := by
    rw [rightTransport_basis hh, map_sum, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, coframe_leftTransport_basis hh, rightTransportCoeff_def,
      leftTransportCoeff_def]
  simpa only [LinearMap.comp_apply, hlhs, hrhs] using hcomm

/-- Symmetrized transport representation of the universal elementary dissipative superoperator:
$\mathcal{D}_{\mu\nu} = \frac{1}{8}(\nabla^{(-)}_\nu \circ \nabla^{(+)}_\mu +
\nabla^{(+)}_\mu \circ \nabla^{(-)}_\nu - 2 \nabla^{(-J)}_{\mu\nu})$. -/
theorem elementaryDissipator_eq_symmetrized_transport {h : κ → Matrix ι ι ℂ}
    (hh : IsHSOrthonormalBasis h) (μ ν : κ) :
    elementaryDissipator h μ ν =
      (1 / 8 : ℂ) • ((rightTransport h ν).comp (leftTransport h μ) +
        (leftTransport h μ).comp (rightTransport h ν) -
        (2 : ℂ) • orderedJordanCorrection h μ ν) := by
  rw [elementaryDissipator_eq_transport hh μ ν, ← rightTransport_comp_leftTransport hh μ ν]
  refine LinearMap.ext fun Z => ?_
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, smul_sub, smul_add, smul_smul, ← add_smul]
  norm_num

/-- Pointwise symmetrized transport representation of $\mathcal{D}_{\mu\nu}(Z)$. -/
theorem elementaryDissipator_apply_eq_symmetrized_transport {h : κ → Matrix ι ι ℂ}
    (hh : IsHSOrthonormalBasis h) (μ ν : κ) (Z : Matrix ι ι ℂ) :
    elementaryDissipator h μ ν Z =
      (1 / 8 : ℂ) • (rightTransport h ν (leftTransport h μ Z) +
        leftTransport h μ (rightTransport h ν Z) -
        (2 : ℂ) • orderedJordanCorrection h μ ν Z) := by
  exact LinearMap.congr_fun (elementaryDissipator_eq_symmetrized_transport hh μ ν) Z

end TransportDissipatorAndAssociativity

section TensorialCharacter

variable {ι κ κ' : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype κ']

/-- Expansion of $\mathcal{D}(h'_{\mu'}, h'_{\nu'}) h'_{\sigma'}$ in a transformed operator
family $h'_{\mu'} = \sum_\mu R_{\mu'}{}^\mu h_\mu$ with inverse relation
$h_\delta = \sum_{\delta'} (R^{-1})_\delta{}^{\delta'} h'_{\delta'}$. -/
theorem elementaryDissipator_basis_change_eq_sum {h : κ → Matrix ι ι ℂ}
    (hh : IsHSOrthonormalBasis h) {h' : κ' → Matrix ι ι ℂ}
    (R : Matrix κ' κ ℂ) (Rinv : Matrix κ κ' ℂ)
    (hR : ∀ μ', h' μ' = ∑ μ : κ, R μ' μ • h μ)
    (hRinv : ∀ δ, h δ = ∑ δ' : κ', Rinv δ δ' • h' δ') (μ' ν' σ' : κ') :
    elementaryDissipator h' μ' ν' (h' σ') =
      ∑ δ' : κ',
        (∑ μ : κ, ∑ ν : κ, ∑ σ : κ, ∑ δ : κ,
          R μ' μ * R ν' ν * R σ' σ * Rinv δ δ' * universalDissipatorTensor h μ ν σ δ) •
        h' δ' := by
  have htri : elementaryDissipator h' μ' ν' (h' σ') =
      ∑ μ : κ, ∑ ν : κ, ∑ σ : κ,
        (R μ' μ * R ν' ν * R σ' σ) • elementaryDissipator h μ ν (h σ) := by
    rw [elementaryDissipator_def, hR μ', hR ν', hR σ']
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      ← elementaryDissipator_def, Finset.smul_sum]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext ν
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
      Finset.sum_congr rfl fun σ _ => ?_
    rw [smul_smul, smul_smul]
    ring_nf
  rw [htri]
  have hexp (μ ν σ : κ) :
      (R μ' μ * R ν' ν * R σ' σ) • elementaryDissipator h μ ν (h σ) =
      ∑ δ' : κ', (∑ δ : κ,
        R μ' μ * R ν' ν * R σ' σ * Rinv δ δ' * universalDissipatorTensor h μ ν σ δ) • h' δ' := by
    rw [elementaryDissipator_basis_eq_sum hh μ ν σ, Finset.smul_sum]
    have h1 : (∑ δ : κ, (R μ' μ * R ν' ν * R σ' σ) •
          (universalDissipatorTensor h μ ν σ δ • h δ)) =
        ∑ δ : κ, ∑ δ' : κ',
          (R μ' μ * R ν' ν * R σ' σ * Rinv δ δ' * universalDissipatorTensor h μ ν σ δ) •
            h' δ' := by
      refine Finset.sum_congr rfl fun δ _ => ?_
      rw [hRinv δ, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun δ' _ => ?_
      rw [smul_smul, smul_smul]
      ring_nf
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun δ' _ => by rw [Finset.sum_smul]
  simp_rw [hexp]
  conv_lhs =>
    arg 2; ext μ
    arg 2; ext ν
    rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext μ
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun δ' _ => ?_
  simp only [Finset.sum_smul]

/-- $(3, 1)$-tensor transformation law of the universal dissipative components
$\mathcal{D}_{\mu\nu\sigma}{}^\delta$ under a change between Hilbert–Schmidt orthonormal bases. -/
theorem universalDissipatorTensor_basis_change [DecidableEq κ'] {h : κ → Matrix ι ι ℂ}
    (hh : IsHSOrthonormalBasis h) {h' : κ' → Matrix ι ι ℂ} (hh' : IsHSOrthonormalBasis h')
    (R : Matrix κ' κ ℂ) (Rinv : Matrix κ κ' ℂ)
    (hR : ∀ μ', h' μ' = ∑ μ : κ, R μ' μ • h μ)
    (hRinv : ∀ δ, h δ = ∑ δ' : κ', Rinv δ δ' • h' δ') (μ' ν' σ' δ' : κ') :
    universalDissipatorTensor h' μ' ν' σ' δ' =
      ∑ μ : κ, ∑ ν : κ, ∑ σ : κ, ∑ δ : κ,
        R μ' μ * R ν' ν * R σ' σ * Rinv δ δ' * universalDissipatorTensor h μ ν σ δ := by
  rw [universalDissipatorTensor_def,
    elementaryDissipator_basis_change_eq_sum hh R Rinv hR hRinv μ' ν' σ', map_sum]
  simp [coframe_apply_basis hh']

/-- Between two Hermitian Hilbert–Schmidt orthonormal bases, every entry of the basis-change
matrix $R_{\mu'}{}^\mu$ has vanishing imaginary part. -/
theorem basisChange_im_eq_zero {h h' : κ → Matrix ι ι ℂ}
    (hh : IsHermitianHSBasis h) (hh' : IsHermitianHSBasis h')
    {R : Matrix κ κ ℂ} (hR : ∀ μ', h' μ' = ∑ μ : κ, R μ' μ • h μ) (μ' μ : κ) :
    (R μ' μ).im = 0 := by
  have hcoef : R μ' μ = coframe h μ (h' μ') :=
    (eq_sum_iff_eq_coframe hh.isHSOrthonormalBasis (h' μ') (R μ')).mp (hR μ') μ
  rw [hcoef]
  exact coframe_im_eq_zero_of_isHermitian hh (hh'.isHermitian μ') μ

/-- Right orthogonality $R R^{\mathsf{T}} = \mathbb{I}$ of the transition matrix between two
Hermitian Hilbert–Schmidt orthonormal bases. -/
theorem basisChange_mul_transpose_eq_one {h h' : κ → Matrix ι ι ℂ}
    (hh : IsHermitianHSBasis h) (hh' : IsHermitianHSBasis h')
    {R : Matrix κ κ ℂ} (hR : ∀ μ', h' μ' = ∑ μ : κ, R μ' μ • h μ) :
    R * Rᵀ = 1 := by
  ext μ' ν'
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hcoef : ∀ a μ, R a μ = coframe h μ (h' a) := fun a μ =>
    (eq_sum_iff_eq_coframe hh.isHSOrthonormalBasis (h' a) (R a)).mp (hR a) μ
  have hconj : ∀ μ, R μ' μ = starRingEnd ℂ (coframe h μ (h' μ')) := fun μ => by
    rw [hcoef μ' μ, starRingEnd_coframe_of_isHermitian hh (hh'.isHermitian μ') μ]
  calc
    ∑ μ : κ, R μ' μ * Rᵀ μ ν'
      = ∑ μ : κ, starRingEnd ℂ (coframe h μ (h' μ')) * coframe h μ (h' ν') := by
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [Matrix.transpose_apply, ← hconj μ, hcoef ν' μ]
    _ = hilbertSchmidtInner (h' μ') (h' ν') :=
          (hilbertSchmidtInner_eq_sum_coframe hh.isHSOrthonormalBasis (h' μ') (h' ν')).symm
    _ = if μ' = ν' then 1 else 0 :=
          hh'.isHSOrthonormalBasis.hilbertSchmidtInner_eq μ' ν'

/-- Real orthogonality of the transition matrix between two Hermitian Hilbert–Schmidt orthonormal
bases: its real-part matrix belongs to `Matrix.orthogonalGroup κ ℝ`. -/
theorem basisChange_mem_orthogonalGroup {h h' : κ → Matrix ι ι ℂ}
    (hh : IsHermitianHSBasis h) (hh' : IsHermitianHSBasis h')
    {R : Matrix κ κ ℂ} (hR : ∀ μ', h' μ' = ∑ μ : κ, R μ' μ • h μ) :
    R.map Complex.re ∈ Matrix.orthogonalGroup κ ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  have hmul := basisChange_mul_transpose_eq_one hh hh' hR
  have hcast : ∀ a b, ((R.map Complex.re a b : ℝ) : ℂ) = R a b := fun a b => by
    rw [Matrix.map_apply]
    exact Complex.ext rfl (basisChange_im_eq_zero hh hh' hR a b).symm
  ext μ' ν'
  apply Complex.ofReal_injective
  have hmul_entry := congrFun₂ hmul μ' ν'
  rw [Matrix.mul_apply, Matrix.one_apply] at hmul_entry ⊢
  push_cast
  calc
    ∑ μ : κ, ((R.map Complex.re μ' μ : ℝ) : ℂ) * (((R.map Complex.re)ᵀ μ ν' : ℝ) : ℂ)
      = ∑ μ : κ, R μ' μ * Rᵀ μ ν' := by
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [Matrix.transpose_apply, Matrix.transpose_apply, hcast μ' μ, hcast ν' μ]
    _ = if μ' = ν' then 1 else 0 := hmul_entry
    _ = ↑(if μ' = ν' then (1 : ℝ) else 0) := by split_ifs <;> simp

/-- Left orthogonality $R^{\mathsf{T}} R = \mathbb{I}$ of the transition matrix between two
Hermitian Hilbert–Schmidt orthonormal bases. -/
theorem basisChange_transpose_mul_eq_one {h h' : κ → Matrix ι ι ℂ}
    (hh : IsHermitianHSBasis h) (hh' : IsHermitianHSBasis h')
    {R : Matrix κ κ ℂ} (hR : ∀ μ', h' μ' = ∑ μ : κ, R μ' μ • h μ) :
    Rᵀ * R = 1 := by
  have horth : (R.map Complex.re)ᵀ * R.map Complex.re = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (basisChange_mem_orthogonalGroup hh hh' hR)
  have hcast : ∀ a b, ((R.map Complex.re a b : ℝ) : ℂ) = R a b := fun a b => by
    rw [Matrix.map_apply]
    exact Complex.ext rfl (basisChange_im_eq_zero hh hh' hR a b).symm
  ext μ ν
  have hentry := congrArg (Complex.ofReal : ℝ → ℂ) (congrFun₂ horth μ ν)
  rw [Matrix.mul_apply, Matrix.one_apply] at hentry ⊢
  push_cast at hentry
  calc
    ∑ μ' : κ, Rᵀ μ μ' * R μ' ν
      = ∑ μ' : κ, (((R.map Complex.re)ᵀ μ μ' : ℝ) : ℂ) * ((R.map Complex.re μ' ν : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun μ' _ => ?_
          rw [Matrix.transpose_apply, Matrix.transpose_apply, hcast μ' μ, hcast μ' ν]
    _ = ↑(if μ = ν then (1 : ℝ) else 0) := hentry
    _ = if μ = ν then 1 else 0 := by split_ifs <;> simp

end TensorialCharacter

section AffineGeometry

open scoped Matrix.Norms.Frobenius

variable {ι κ α : Type*} [Fintype ι]

/-- Left affine linear connection $\nabla^{(+)}_X Y$ on the affine manifold $M_d(\mathbb{C})$
with connection coefficients $\Gamma^{(+)}_{\mu\nu}{}^\sigma$ in the global frame $\{h_\mu\}$. -/
noncomputable def affineLeftConnection [Fintype κ] (h : κ → Matrix ι ι ℂ)
    (X Y : Matrix ι ι ℂ → Matrix ι ι ℂ) (Z : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ σ : κ, ((fderiv ℝ (fun W => coframe h σ (Y W)) Z) (X Z)) • h σ +
    ∑ μ : κ, coframe h μ (X Z) •
      ∑ ν : κ, coframe h ν (Y Z) • ∑ σ : κ, leftTransportCoeff h μ ν σ • h σ

/-- Right affine linear connection $\nabla^{(-)}_X Y$ on the affine manifold $M_d(\mathbb{C})$
with connection coefficients $\Gamma^{(-)}_{\mu\nu}{}^\sigma$ in the global frame $\{h_\mu\}$. -/
noncomputable def affineRightConnection [Fintype κ] (h : κ → Matrix ι ι ℂ)
    (X Y : Matrix ι ι ℂ → Matrix ι ι ℂ) (Z : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ σ : κ, ((fderiv ℝ (fun W => coframe h σ (Y W)) Z) (X Z)) • h σ +
    ∑ μ : κ, coframe h μ (X Z) •
      ∑ ν : κ, coframe h ν (Y Z) • ∑ σ : κ, rightTransportCoeff h μ ν σ • h σ

/-- Definitional unfolding of `affineLeftConnection`. -/
lemma affineLeftConnection_def [Fintype κ] (h : κ → Matrix ι ι ℂ)
    (X Y : Matrix ι ι ℂ → Matrix ι ι ℂ) (Z : Matrix ι ι ℂ) :
    affineLeftConnection h X Y Z =
      ∑ σ : κ, ((fderiv ℝ (fun W => coframe h σ (Y W)) Z) (X Z)) • h σ +
        ∑ μ : κ, coframe h μ (X Z) •
          ∑ ν : κ, coframe h ν (Y Z) • ∑ σ : κ, leftTransportCoeff h μ ν σ • h σ := by
  rfl

/-- Definitional unfolding of `affineRightConnection`. -/
lemma affineRightConnection_def [Fintype κ] (h : κ → Matrix ι ι ℂ)
    (X Y : Matrix ι ι ℂ → Matrix ι ι ℂ) (Z : Matrix ι ι ℂ) :
    affineRightConnection h X Y Z =
      ∑ σ : κ, ((fderiv ℝ (fun W => coframe h σ (Y W)) Z) (X Z)) • h σ +
        ∑ μ : κ, coframe h μ (X Z) •
          ∑ ν : κ, coframe h ν (Y Z) • ∑ σ : κ, rightTransportCoeff h μ ν σ • h σ := by
  rfl

/-- Frame expression for `affineLeftConnection` along a constant basis vector field $h_\mu$:
$\nabla^{(+)}_{h_\mu} Y = \sum_\sigma h_\mu(Y^\sigma) h_\sigma +
\sum_{\nu,\sigma} Y^\nu \Gamma^{(+)}_{\mu\nu}{}^\sigma h_\sigma$. -/
theorem affineLeftConnection_basis [Fintype κ] [DecidableEq κ] {h : κ → Matrix ι ι ℂ}
    (hh : IsHSOrthonormalBasis h) (μ : κ) (Y : Matrix ι ι ℂ → Matrix ι ι ℂ)
    (Z : Matrix ι ι ℂ) :
    affineLeftConnection h (fun _ => h μ) Y Z =
      ∑ σ : κ, ((fderiv ℝ (fun W => coframe h σ (Y W)) Z) (h μ)) • h σ +
        ∑ ν : κ, coframe h ν (Y Z) • ∑ σ : κ, leftTransportCoeff h μ ν σ • h σ := by
  rw [affineLeftConnection_def]
  congr 1
  simp [coframe_apply_basis hh]

/-- Frame expression for `affineRightConnection` along a constant basis vector field $h_\mu$:
$\nabla^{(-)}_{h_\mu} Y = \sum_\sigma h_\mu(Y^\sigma) h_\sigma +
\sum_{\nu,\sigma} Y^\nu \Gamma^{(-)}_{\mu\nu}{}^\sigma h_\sigma$. -/
theorem affineRightConnection_basis [Fintype κ] [DecidableEq κ] {h : κ → Matrix ι ι ℂ}
    (hh : IsHSOrthonormalBasis h) (μ : κ) (Y : Matrix ι ι ℂ → Matrix ι ι ℂ)
    (Z : Matrix ι ι ℂ) :
    affineRightConnection h (fun _ => h μ) Y Z =
      ∑ σ : κ, ((fderiv ℝ (fun W => coframe h σ (Y W)) Z) (h μ)) • h σ +
        ∑ ν : κ, coframe h ν (Y Z) • ∑ σ : κ, rightTransportCoeff h μ ν σ • h σ := by
  rw [affineRightConnection_def]
  congr 1
  simp [coframe_apply_basis hh]

/-- Smooth-function linearity of `affineLeftConnection` in the lower vector-field argument:
$\nabla^{(+)}_{f X} Y = f \nabla^{(+)}_X Y$ for $f : M_d(\mathbb{C}) \to \mathbb{R}$. -/
theorem affineLeftConnection_smul_left [Fintype κ] (h : κ → Matrix ι ι ℂ)
    (f : Matrix ι ι ℂ → ℝ) (X Y : Matrix ι ι ℂ → Matrix ι ι ℂ) (Z : Matrix ι ι ℂ) :
    affineLeftConnection h (fun W => f W • X W) Y Z =
      f Z • affineLeftConnection h X Y Z := by
  rw [affineLeftConnection_def, affineLeftConnection_def, smul_add, Finset.smul_sum,
    Finset.smul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun σ _ => ?_
    rw [ContinuousLinearMap.map_smul]
    exact smul_assoc _ _ _
  · refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← algebraMap_smul ℂ (f Z) (X Z), map_smul, smul_eq_mul, mul_smul, algebraMap_smul]

/-- Smooth-function linearity of `affineRightConnection` in the lower vector-field argument:
$\nabla^{(-)}_{f X} Y = f \nabla^{(-)}_X Y$ for $f : M_d(\mathbb{C}) \to \mathbb{R}$. -/
theorem affineRightConnection_smul_left [Fintype κ] (h : κ → Matrix ι ι ℂ)
    (f : Matrix ι ι ℂ → ℝ) (X Y : Matrix ι ι ℂ → Matrix ι ι ℂ) (Z : Matrix ι ι ℂ) :
    affineRightConnection h (fun W => f W • X W) Y Z =
      f Z • affineRightConnection h X Y Z := by
  rw [affineRightConnection_def, affineRightConnection_def, smul_add, Finset.smul_sum,
    Finset.smul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun σ _ => ?_
    rw [ContinuousLinearMap.map_smul]
    exact smul_assoc _ _ _
  · refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← algebraMap_smul ℂ (f Z) (X Z), map_smul, smul_eq_mul, mul_smul, algebraMap_smul]

private lemma differentiableAt_coframe_comp (h : κ → Matrix ι ι ℂ) (σ : κ)
    {Y : Matrix ι ι ℂ → Matrix ι ι ℂ} {Z : Matrix ι ι ℂ} (hY : DifferentiableAt ℝ Y Z) :
    DifferentiableAt ℝ (fun W => coframe h σ (Y W)) Z := by
  exact (((coframe h σ).toContinuousLinearMap.restrictScalars ℝ).differentiableAt.comp Z hY)

/-- Leibniz rule for `affineLeftConnection` in the upper vector-field argument: for
$\mathbb{R}$-differentiable $f : M_d(\mathbb{C}) \to \mathbb{C}$ and
$Y : M_d(\mathbb{C}) \to M_d(\mathbb{C})$ at $Z$,
$\nabla^{(+)}_X (f Y)(Z) = (df_Z(X(Z)))\,Y(Z) + f(Z)\,\nabla^{(+)}_X Y(Z)$. -/
theorem affineLeftConnection_smul_right [Fintype κ] [DecidableEq κ] {h : κ → Matrix ι ι ℂ}
    (hh : IsHSOrthonormalBasis h) (X : Matrix ι ι ℂ → Matrix ι ι ℂ)
    {f : Matrix ι ι ℂ → ℂ} {Y : Matrix ι ι ℂ → Matrix ι ι ℂ} {Z : Matrix ι ι ℂ}
    (hf : DifferentiableAt ℝ f Z) (hY : DifferentiableAt ℝ Y Z) :
    affineLeftConnection h X (fun W => f W • Y W) Z =
      (fderiv ℝ f Z (X Z)) • Y Z + f Z • affineLeftConnection h X Y Z := by
  rw [affineLeftConnection_def, affineLeftConnection_def]
  have hderiv : ∀ σ : κ,
      (fderiv ℝ (fun W => coframe h σ (f W • Y W)) Z) (X Z) =
        (fderiv ℝ f Z (X Z)) * coframe h σ (Y Z) +
          f Z * ((fderiv ℝ (fun W => coframe h σ (Y W)) Z) (X Z)) := fun σ => by
    have hfun : (fun W => coframe h σ (f W • Y W)) = (f * fun W => coframe h σ (Y W)) := by
      ext W
      simp
    rw [hfun, (hf.hasFDerivAt.mul (differentiableAt_coframe_comp h σ hY).hasFDerivAt).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  simp_rw [hderiv, add_smul]
  rw [Finset.sum_add_distrib]
  have hy : (∑ σ : κ, (fderiv ℝ f Z (X Z) * coframe h σ (Y Z)) • h σ) =
      (fderiv ℝ f Z (X Z)) • Y Z := by
    conv_rhs => rw [eq_sum_coframe_smul hh (Y Z), Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ => by rw [smul_smul]
  have hfderiv : (∑ σ : κ, (f Z * (fderiv ℝ (fun W => coframe h σ (Y W)) Z) (X Z)) • h σ) =
      f Z • ∑ σ : κ, ((fderiv ℝ (fun W => coframe h σ (Y W)) Z) (X Z)) • h σ := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ => by rw [smul_smul]
  have htrans : (∑ μ : κ, coframe h μ (X Z) • ∑ ν : κ, coframe h ν (f Z • Y Z) •
        ∑ σ : κ, leftTransportCoeff h μ ν σ • h σ) =
      f Z • ∑ μ : κ, coframe h μ (X Z) • ∑ ν : κ, coframe h ν (Y Z) •
        ∑ σ : κ, leftTransportCoeff h μ ν σ • h σ := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have hν : (∑ ν : κ, coframe h ν (f Z • Y Z) • ∑ σ : κ, leftTransportCoeff h μ ν σ • h σ) =
        f Z • ∑ ν : κ, coframe h ν (Y Z) • ∑ σ : κ, leftTransportCoeff h μ ν σ • h σ := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun ν _ => by rw [map_smul, smul_eq_mul, mul_smul]
    rw [hν, smul_comm]
  rw [hy, hfderiv, htrans, smul_add, add_assoc]

/-- Leibniz rule for `affineRightConnection` in the upper vector-field argument: for
$\mathbb{R}$-differentiable $f : M_d(\mathbb{C}) \to \mathbb{C}$ and
$Y : M_d(\mathbb{C}) \to M_d(\mathbb{C})$ at $Z$,
$\nabla^{(-)}_X (f Y)(Z) = (df_Z(X(Z)))\,Y(Z) + f(Z)\,\nabla^{(-)}_X Y(Z)$. -/
theorem affineRightConnection_smul_right [Fintype κ] [DecidableEq κ] {h : κ → Matrix ι ι ℂ}
    (hh : IsHSOrthonormalBasis h) (X : Matrix ι ι ℂ → Matrix ι ι ℂ)
    {f : Matrix ι ι ℂ → ℂ} {Y : Matrix ι ι ℂ → Matrix ι ι ℂ} {Z : Matrix ι ι ℂ}
    (hf : DifferentiableAt ℝ f Z) (hY : DifferentiableAt ℝ Y Z) :
    affineRightConnection h X (fun W => f W • Y W) Z =
      (fderiv ℝ f Z (X Z)) • Y Z + f Z • affineRightConnection h X Y Z := by
  rw [affineRightConnection_def, affineRightConnection_def]
  have hderiv : ∀ σ : κ,
      (fderiv ℝ (fun W => coframe h σ (f W • Y W)) Z) (X Z) =
        (fderiv ℝ f Z (X Z)) * coframe h σ (Y Z) +
          f Z * ((fderiv ℝ (fun W => coframe h σ (Y W)) Z) (X Z)) := fun σ => by
    have hfun : (fun W => coframe h σ (f W • Y W)) = (f * fun W => coframe h σ (Y W)) := by
      ext W
      simp
    rw [hfun, (hf.hasFDerivAt.mul (differentiableAt_coframe_comp h σ hY).hasFDerivAt).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  simp_rw [hderiv, add_smul]
  rw [Finset.sum_add_distrib]
  have hy : (∑ σ : κ, (fderiv ℝ f Z (X Z) * coframe h σ (Y Z)) • h σ) =
      (fderiv ℝ f Z (X Z)) • Y Z := by
    conv_rhs => rw [eq_sum_coframe_smul hh (Y Z), Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ => by rw [smul_smul]
  have hfderiv : (∑ σ : κ, (f Z * (fderiv ℝ (fun W => coframe h σ (Y W)) Z) (X Z)) • h σ) =
      f Z • ∑ σ : κ, ((fderiv ℝ (fun W => coframe h σ (Y W)) Z) (X Z)) • h σ := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ => by rw [smul_smul]
  have htrans : (∑ μ : κ, coframe h μ (X Z) • ∑ ν : κ, coframe h ν (f Z • Y Z) •
        ∑ σ : κ, rightTransportCoeff h μ ν σ • h σ) =
      f Z • ∑ μ : κ, coframe h μ (X Z) • ∑ ν : κ, coframe h ν (Y Z) •
        ∑ σ : κ, rightTransportCoeff h μ ν σ • h σ := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have hν : (∑ ν : κ, coframe h ν (f Z • Y Z) • ∑ σ : κ, rightTransportCoeff h μ ν σ • h σ) =
        f Z • ∑ ν : κ, coframe h ν (Y Z) • ∑ σ : κ, rightTransportCoeff h μ ν σ • h σ := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun ν _ => by rw [map_smul, smul_eq_mul, mul_smul]
    rw [hν, smul_comm]
  rw [hy, hfderiv, htrans, smul_add, add_assoc]

/-- On constant vector fields, `affineLeftConnection` along $h_\mu$ reduces to `leftTransport`
(twice the left regular action $2 h_\mu A$). -/
theorem affineLeftConnection_const [Fintype κ] [DecidableEq κ] {h : κ → Matrix ι ι ℂ}
    (hh : IsHSOrthonormalBasis h) (μ : κ) (A Z : Matrix ι ι ℂ) :
    affineLeftConnection h (fun _ => h μ) (fun _ => A) Z = leftTransport h μ A ∧
      affineLeftConnection h (fun _ => h μ) (fun _ => A) Z = (2 : ℂ) • (h μ * A) := by
  have heq : affineLeftConnection h (fun _ => h μ) (fun _ => A) Z = leftTransport h μ A := by
    rw [affineLeftConnection_basis hh, leftTransport_apply]
    simp [fderiv_const_apply]
  exact ⟨heq, heq.trans (leftTransport_apply_eq_two_smul_mul hh μ A)⟩

/-- On constant vector fields, `affineRightConnection` along $h_\mu$ reduces to `rightTransport`
(twice the right regular action $2 A h_\mu$). -/
theorem affineRightConnection_const [Fintype κ] [DecidableEq κ] {h : κ → Matrix ι ι ℂ}
    (hh : IsHSOrthonormalBasis h) (μ : κ) (A Z : Matrix ι ι ℂ) :
    affineRightConnection h (fun _ => h μ) (fun _ => A) Z = rightTransport h μ A ∧
      affineRightConnection h (fun _ => h μ) (fun _ => A) Z = (2 : ℂ) • (A * h μ) := by
  have heq : affineRightConnection h (fun _ => h μ) (fun _ => A) Z = rightTransport h μ A := by
    rw [affineRightConnection_basis hh, rightTransport_apply]
    simp [fderiv_const_apply]
  exact ⟨heq, heq.trans (rightTransport_apply_eq_two_smul_mul hh μ A)⟩

end AffineGeometry

section StateSpaceGeometry

open scoped Matrix.Norms.Frobenius

/-- The trace-one Hermitian affine hyperplane
$\{\rho \in \mathrm{Herm}(\mathcal{H}) \mid \mathrm{Tr}(\rho) = 1\}$. -/
def traceOneHermitianSet (ι : Type*) [Fintype ι] : Set (Matrix ι ι ℂ) :=
  {ρ | ρ.IsHermitian ∧ ρ.trace = 1}

/-- Definitional unfolding of `traceOneHermitianSet`. -/
lemma traceOneHermitianSet_def (ι : Type*) [Fintype ι] :
    traceOneHermitianSet ι = {ρ | ρ.IsHermitian ∧ ρ.trace = 1} := by
  rfl

variable {ι α : Type*} [Fintype ι]

/-- Membership characterization for `traceOneHermitianSet`. -/
@[simp, grind =]
lemma mem_traceOneHermitianSet_iff {ρ : Matrix ι ι ℂ} :
    ρ ∈ traceOneHermitianSet ι ↔ ρ.IsHermitian ∧ ρ.trace = 1 := by
  rfl

/-- The density-matrix state space $\mathcal{S}(\mathcal{H})$ is contained in the trace-one
Hermitian affine hyperplane. -/
theorem stateSpace_subset_traceOneHermitianSet :
    stateSpace ι ⊆ traceOneHermitianSet ι := by
  intro ρ hρ
  rw [mem_stateSpace_iff, Matrix.isDensityMatrix_iff] at hρ
  exact ⟨hρ.1.isHermitian, hρ.2⟩

/-- The trace-one Hermitian affine hyperplane is convex over $\mathbb{R}$. -/
theorem convex_traceOneHermitianSet : Convex ℝ (traceOneHermitianSet ι) := by
  rintro ρ₁ ⟨h₁, htr₁⟩ ρ₂ ⟨h₂, htr₂⟩ a b _ _ hab
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsHermitian, ← algebraMap_smul ℂ a ρ₁, ← algebraMap_smul ℂ b ρ₂,
      Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, h₁.eq, h₂.eq]
    simp
  · rw [← algebraMap_smul ℂ a ρ₁, ← algebraMap_smul ℂ b ρ₂, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, htr₁, htr₂, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← map_add, hab, map_one]

/-- Every state $\rho \in \mathcal{S}(\mathcal{H})$ has positive rank bounded by $d = |\iota|$:
$1 \le \mathrm{rank}(\rho) \le d$. -/
theorem pos_rank_and_rank_le_of_mem_stateSpace {ρ : Matrix ι ι ℂ} (hρ : ρ ∈ stateSpace ι) :
    1 ≤ ρ.rank ∧ ρ.rank ≤ Fintype.card ι := by
  rw [mem_stateSpace_iff, Matrix.isDensityMatrix_iff] at hρ
  refine ⟨?_, ρ.rank_le_card_width⟩
  have hex : ∃ i : ι, ρ i i ≠ 0 := by
    by_contra hall
    push Not at hall
    have htr : ρ.trace = 0 := Finset.sum_eq_zero fun i _ => hall i
    rw [hρ.2] at htr
    exact one_ne_zero htr
  obtain ⟨i, hi⟩ := hex
  rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
  refine ⟨⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩,
    ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩, ?_⟩
  rw [Matrix.det_fin_one]
  exact hi

/-- Full-rank interior characterization on $\mathcal{S}(\mathcal{H})$: a density matrix is
strictly positive definite if and only if its rank equals $d = |\iota|$ (whereas boundary states
have rank $< d$). -/
theorem posDef_iff_rank_eq_card_of_mem_stateSpace {ρ : Matrix ι ι ℂ} (hρ : ρ ∈ stateSpace ι) :
    ρ.PosDef ↔ ρ.rank = Fintype.card ι := by
  rw [mem_stateSpace_iff, Matrix.isDensityMatrix_iff] at hρ
  rw [hρ.1.posDef_iff_mulVec_injective, Matrix.rank_eq_card_iff_mulVec_injective]

/-- Tangency of the full GKLS vector field to the trace-one Hermitian affine hyperplane: for
Hermitian $H$, Hermitian Kossakowski matrix $\gamma$, and Hermitian $\rho$,
$\mathcal{L}_{\mathrm{GKLS}}(\rho)$ is Hermitian and traceless. -/
theorem gklsFullGen_isHermitian_and_trace_eq_zero [Fintype α] (hbar : ℝ)
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {γ : Matrix α α ℂ} (hγ : γ.IsHermitian)
    (L : α → Matrix ι ι ℂ) {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) :
    (gklsFullGen hbar H γ L ρ).IsHermitian ∧ (gklsFullGen hbar H γ L ρ).trace = 0 := by
  refine ⟨?_, trace_gklsFullGen_eq_zero hbar H γ L ρ⟩
  rw [Matrix.IsHermitian, gklsFullGen_apply, Matrix.conjTranspose_add]
  congr 1
  · rw [vonNeumannGen_apply, Matrix.conjTranspose_smul, conjTranspose_opComm, hH.eq, hρ.eq,
      smul_neg, RCLike.star_def, map_div₀, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg,
      neg_div, neg_smul]
  · rw [gklsDissipator_apply, Matrix.conjTranspose_sum]
    have hterm : ∀ a : α, (∑ b : α, γ a b • physicalDissipatorBlock L a b ρ)ᴴ =
        ∑ b : α, γ b a • physicalDissipatorBlock L b a ρ := fun a => by
      rw [Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hγab : star (γ a b) = γ b a := by
        simpa only [Matrix.conjTranspose_apply] using congrFun₂ hγ.eq b a
      rw [Matrix.conjTranspose_smul, hγab, physicalDissipatorBlock_apply,
        physicalDissipatorBlock_apply, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        conjTranspose_opAnticomm, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hρ.eq, Matrix.mul_assoc]
      congr 2
      simp
    simp_rw [hterm]
    exact Finset.sum_comm

/-- For any Hermitian Hamiltonian $H$ and positive-semidefinite Kossakowski matrix $\gamma \ge 0$,
`gklsFullGen hbar H γ L` generates a quantum dynamical semigroup (`Matrix.IsQDSGenerator`). -/
theorem isQDSGenerator_gklsFullGen [Fintype α] (hbar : ℝ) {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) {γ : Matrix α α ℂ} (hγ : γ.PosSemidef) (L : α → Matrix ι ι ℂ) :
    Matrix.IsQDSGenerator (gklsFullGen hbar H γ L) := by
  obtain ⟨C, rfl⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hγ
  let H' : Matrix ι ι ℂ := (hbar : ℂ)⁻¹ • H
  let L' : α → Matrix ι ι ℂ := fun k => ∑ a : α, starRingEnd ℂ (C k a) • L a
  have hH'def : H' = (hbar : ℂ)⁻¹ • H := rfl
  have hL'def : ∀ k : α, L' k = ∑ a : α, starRingEnd ℂ (C k a) • L a := fun _ => rfl
  have hH' : H'.IsHermitian := by
    rw [Matrix.IsHermitian, hH'def, Matrix.conjTranspose_smul, hH.eq]
    simp
  have heq : gklsFullGen hbar H (Cᴴ * C) L = Matrix.gklsGenerator H' L' := by
    refine LinearMap.ext fun ρ => ?_
    rw [gklsFullGen_apply, Matrix.gklsGenerator_apply]
    congr 1
    · rw [vonNeumannGen_apply, opComm_def, hH'def, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub,
        smul_smul, ← div_eq_mul_inv]
    · rw [gklsDissipator_apply]
      have hL'adj : ∀ k : α, (L' k)ᴴ = ∑ b : α, C k b • (L b)ᴴ := fun k => by
        rw [hL'def k, Matrix.conjTranspose_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Matrix.conjTranspose_smul, RCLike.star_def, RingHomCompTriple.comp_apply,
          RingHom.id_apply]
      have hsand : ∀ k : α, L' k * ρ * (L' k)ᴴ -
          (1 / 2 : ℂ) • ((L' k)ᴴ * L' k * ρ + ρ * (L' k)ᴴ * L' k) =
          ∑ a : α, ∑ b : α, (starRingEnd ℂ (C k a) * C k b) •
            physicalDissipatorBlock L a b ρ := fun k => by
        have hs1 : L' k * ρ * (L' k)ᴴ =
            ∑ a : α, ∑ b : α, (starRingEnd ℂ (C k a) * C k b) • (L a * ρ * (L b)ᴴ) := by
          rw [hL'def k, hL'adj k]
          simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [mul_comm (C k b)]
        have hs2 : (L' k)ᴴ * L' k =
            ∑ a : α, ∑ b : α, (starRingEnd ℂ (C k a) * C k b) • ((L b)ᴴ * L a) := by
          rw [hL'def k, hL'adj k]
          simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        rw [Matrix.mul_assoc ρ (L' k)ᴴ (L' k), hs1, hs2]
        simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
          ← Finset.sum_add_distrib, Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [physicalDissipatorBlock_apply, opAnticomm_def, smul_sub, ← smul_add, smul_comm,
          Matrix.mul_assoc]
      simp_rw [hsand]
      conv_rhs =>
        rw [Finset.sum_comm]
        arg 2; ext a
        rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_smul, Matrix.mul_apply]
      rfl
  rw [heq]
  exact Matrix.isQDSGenerator_gklsGenerator hH' L'

/-- Positive state-space invariance under the full GKLS flow: for $H^\dagger = H$, $\gamma \ge 0$,
$t \ge 0$, and $\rho \in \mathcal{S}(\mathcal{H})$,
$\mathrm{e}^{t \mathcal{L}_{\mathrm{GKLS}}}(\rho) \in \mathcal{S}(\mathcal{H})$. -/
theorem superopExp_gklsFullGen_mem_stateSpace [Fintype α] (hbar : ℝ) {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) {γ : Matrix α α ℂ} (hγ : γ.PosSemidef) (L : α → Matrix ι ι ℂ)
    {t : ℝ} (ht : 0 ≤ t) {ρ : Matrix ι ι ℂ} (hρ : ρ ∈ stateSpace ι) :
    Matrix.superopExp t (gklsFullGen hbar H γ L) ρ ∈ stateSpace ι := by
  have hqds := isQDSGenerator_gklsFullGen hbar hH hγ L
  have hcptp := (Matrix.isQDSGenerator_def _).mp hqds t ht
  obtain ⟨hcp, htp⟩ := (Matrix.isCPTP_def _).mp hcptp
  rw [mem_stateSpace_iff, Matrix.isDensityMatrix_iff] at hρ ⊢
  exact ⟨hcp.posSemidef hρ.1, ((Matrix.isTracePreserving_def _).mp htp ρ).trans hρ.2⟩

end StateSpaceGeometry

section KunoldBixanoDictionary

variable {ι κ α : Type*} [Fintype ι]

/-- Real Jordan structure constants $b_{\mu\nu\lambda} := B_{\mu\nu}{}^\lambda$ in the convention
of Bixano et al. -/
def realJordanStructConst (h : κ → Matrix ι ι ℂ) (μ ν l : κ) : ℂ :=
  jordanStructConst h μ ν l

/-- Real Lie structure constants $c_{\mu\nu\lambda} := -\mathrm{i} C_{\mu\nu}{}^\lambda$ satisfying
$[h_\mu, h_\nu] = \mathrm{i} c_{\mu\nu}{}^\lambda h_\lambda$ in a Hermitian basis. -/
noncomputable def realLieStructConst (h : κ → Matrix ι ι ℂ) (μ ν l : κ) : ℂ :=
  -Complex.I * lieStructConst h μ ν l

/-- Definitional unfolding of `realJordanStructConst`. -/
lemma realJordanStructConst_def (h : κ → Matrix ι ι ℂ) (μ ν l : κ) :
    realJordanStructConst h μ ν l = jordanStructConst h μ ν l := by
  rfl

/-- Definitional unfolding of `realLieStructConst`. -/
lemma realLieStructConst_def (h : κ → Matrix ι ι ℂ) (μ ν l : κ) :
    realLieStructConst h μ ν l = -Complex.I * lieStructConst h μ ν l := by
  rfl

/-- Relation $C_{\mu\nu}{}^\lambda = \mathrm{i} c_{\mu\nu\lambda}$ between the Lie structure
constants of the two conventions. -/
theorem lieStructConst_eq_I_mul_realLieStructConst (h : κ → Matrix ι ι ℂ) (μ ν l : κ) :
    lieStructConst h μ ν l = Complex.I * realLieStructConst h μ ν l := by
  rw [realLieStructConst_def, ← mul_assoc]
  simp

/-- Jordan structure-constant supermatrix $B_\mu$ of Bixano et al., with matrix elements
$(B_\mu)^\lambda{}_\nu = b_{\mu\lambda\nu}$. -/
def kunoldB [Fintype κ] (h : κ → Matrix ι ι ℂ) (μ : κ) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun Z := ∑ ν : κ, coframe h ν Z • ∑ l : κ, realJordanStructConst h μ l ν • h l
  map_add' Z₁ Z₂ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ν _ => by rw [map_add, add_smul]
  map_smul' c Z := by
    rw [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ν _ => by rw [map_smul, smul_eq_mul, mul_smul]

/-- Lie structure-constant supermatrix $C_\mu$ of Bixano et al., with matrix elements
$(C_\mu)^\lambda{}_\nu = c_{\mu\lambda\nu}$. -/
noncomputable def kunoldC [Fintype κ] (h : κ → Matrix ι ι ℂ) (μ : κ) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun Z := ∑ ν : κ, coframe h ν Z • ∑ l : κ, realLieStructConst h μ l ν • h l
  map_add' Z₁ Z₂ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ν _ => by rw [map_add, add_smul]
  map_smul' c Z := by
    rw [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ν _ => by rw [map_smul, smul_eq_mul, mul_smul]

/-- Evaluation lemma for `kunoldB`. -/
@[simp, grind =]
lemma kunoldB_apply [Fintype κ] (h : κ → Matrix ι ι ℂ) (μ : κ) (Z : Matrix ι ι ℂ) :
    kunoldB h μ Z = ∑ ν : κ, coframe h ν Z • ∑ l : κ, realJordanStructConst h μ l ν • h l := by
  rfl

/-- Evaluation lemma for `kunoldC`. -/
@[simp, grind =]
lemma kunoldC_apply [Fintype κ] (h : κ → Matrix ι ι ℂ) (μ : κ) (Z : Matrix ι ι ℂ) :
    kunoldC h μ Z = ∑ ν : κ, coframe h ν Z • ∑ l : κ, realLieStructConst h μ l ν • h l := by
  rfl

/-- Combined structure-constant superoperator $Z_\mu := B_\mu + \mathrm{i} C_\mu$ of Bixano et
al. -/
noncomputable def kunoldZ [Fintype κ] (h : κ → Matrix ι ι ℂ) (μ : κ) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  kunoldB h μ + Complex.I • kunoldC h μ

/-- Entrywise conjugate superoperator $Z_\mu^* := B_\mu - \mathrm{i} C_\mu$ of Bixano et al. -/
noncomputable def kunoldZConj [Fintype κ] (h : κ → Matrix ι ι ℂ) (μ : κ) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  kunoldB h μ - Complex.I • kunoldC h μ

/-- Bimodule superoperator $X_{\mu\nu} := \frac{1}{4} Z_\mu Z_\nu^*$ of Bixano et al. -/
noncomputable def kunoldX [Fintype κ] (h : κ → Matrix ι ι ℂ) (μ ν : κ) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  (1 / 4 : ℂ) • (kunoldZ h μ).comp (kunoldZConj h ν)

/-- Combined complex structure constants $z_{\mu\nu p} := b_{\mu\nu p} + \mathrm{i} c_{\mu\nu p}$
of Bixano et al. -/
noncomputable def kunoldZCoeff (h : κ → Matrix ι ι ℂ) (μ ν p : κ) : ℂ :=
  realJordanStructConst h μ ν p + Complex.I * realLieStructConst h μ ν p

/-- Definitional unfolding of `kunoldZ`. -/
lemma kunoldZ_def [Fintype κ] (h : κ → Matrix ι ι ℂ) (μ : κ) :
    kunoldZ h μ = kunoldB h μ + Complex.I • kunoldC h μ := by
  rfl

/-- Definitional unfolding of `kunoldZConj`. -/
lemma kunoldZConj_def [Fintype κ] (h : κ → Matrix ι ι ℂ) (μ : κ) :
    kunoldZConj h μ = kunoldB h μ - Complex.I • kunoldC h μ := by
  rfl

/-- Definitional unfolding of `kunoldX`. -/
lemma kunoldX_def [Fintype κ] (h : κ → Matrix ι ι ℂ) (μ ν : κ) :
    kunoldX h μ ν = (1 / 4 : ℂ) • (kunoldZ h μ).comp (kunoldZConj h ν) := by
  rfl

/-- Definitional unfolding of `kunoldZCoeff`. -/
lemma kunoldZCoeff_def (h : κ → Matrix ι ι ℂ) (μ ν p : κ) :
    kunoldZCoeff h μ ν p =
      realJordanStructConst h μ ν p + Complex.I * realLieStructConst h μ ν p := by
  rfl

/-- Identification of $z_{\nu\mu p}$ with the right transport coefficient
$\Gamma^{(-)}_{\mu\nu}{}^p$. -/
theorem kunoldZCoeff_swap_eq_rightTransportCoeff (h : κ → Matrix ι ι ℂ) (μ ν p : κ) :
    kunoldZCoeff h ν μ p = rightTransportCoeff h μ ν p := by
  rw [kunoldZCoeff_def, realJordanStructConst_def, ← lieStructConst_eq_I_mul_realLieStructConst,
    ← leftTransportCoeff_def, rightTransportCoeff_eq_leftTransportCoeff_swap]

variable [Fintype κ] [DecidableEq κ]

/-- Cyclic right-index symmetry of `jordanStructConst` in a Hermitian Hilbert–Schmidt basis:
$B_{\mu\nu}{}^\lambda = B_{\mu\lambda}{}^\nu$. -/
theorem jordanStructConst_swap_right {h : κ → Matrix ι ι ℂ} (hh : IsHermitianHSBasis h)
    (μ ν l : κ) :
    jordanStructConst h μ ν l = jordanStructConst h μ l ν := by
  rw [jordanStructConst_def, jordanStructConst_def, coframe_apply, coframe_apply,
    hilbertSchmidtInner_eq_trace_mul_of_isHermitian (hh.isHermitian l),
    hilbertSchmidtInner_eq_trace_mul_of_isHermitian (hh.isHermitian ν),
    opAnticomm_def, opAnticomm_def, mul_add, mul_add, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_mul_cycle' (h l) (h μ) (h ν),
    ← Matrix.trace_mul_cycle' (h ν) (h μ) (h l)]
  ring

/-- In a Hermitian Hilbert–Schmidt basis, `realJordanStructConst` is real
($\mathrm{Im}\,b_{\mu\nu\lambda} = 0$). -/
theorem realJordanStructConst_im_eq_zero {h : κ → Matrix ι ι ℂ} (hh : IsHermitianHSBasis h)
    (μ ν l : κ) :
    (realJordanStructConst h μ ν l).im = 0 := by
  rw [realJordanStructConst_def]
  exact Complex.conj_eq_iff_im.mp (starRingEnd_jordanStructConst_of_isHermitian hh μ ν l)

/-- In a Hermitian Hilbert–Schmidt basis, `realLieStructConst` is real
($\mathrm{Im}\,c_{\mu\nu\lambda} = 0$). -/
theorem realLieStructConst_im_eq_zero {h : κ → Matrix ι ι ℂ} (hh : IsHermitianHSBasis h)
    (μ ν l : κ) :
    (realLieStructConst h μ ν l).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  rw [realLieStructConst_def, map_mul, map_neg, Complex.conj_I, neg_neg,
    starRingEnd_lieStructConst_of_isHermitian hh μ ν l, mul_neg, ← neg_mul]

/-- Right-index antisymmetry of `realLieStructConst` in a Hermitian Hilbert–Schmidt basis:
$c_{\mu\lambda\nu} = -c_{\mu\nu\lambda}$. -/
theorem realLieStructConst_swap_right {h : κ → Matrix ι ι ℂ} (hh : IsHermitianHSBasis h)
    (μ ν l : κ) :
    realLieStructConst h μ l ν = -realLieStructConst h μ ν l := by
  rw [realLieStructConst_def, realLieStructConst_def, lieStructConst_swap_right hh μ l ν, mul_neg]

/-- Basis-entrywise complex conjugation relating $Z_\mu^*$ and $Z_\mu$ in a Hermitian
Hilbert–Schmidt basis: $(Z_\mu^*)^\lambda{}_\nu = \overline{(Z_\mu)^\lambda{}_\nu}$. -/
theorem coframe_kunoldZConj_basis {h : κ → Matrix ι ι ℂ} (hh : IsHermitianHSBasis h)
    (μ ν l : κ) :
    coframe h l (kunoldZConj h μ (h ν)) =
      starRingEnd ℂ (coframe h l (kunoldZ h μ (h ν))) := by
  have hb : coframe h l (kunoldB h μ (h ν)) = realJordanStructConst h μ l ν := by
    have hb0 : kunoldB h μ (h ν) = ∑ m : κ, realJordanStructConst h μ m ν • h m := by
      rw [kunoldB_apply]
      simp [coframe_apply_basis hh.isHSOrthonormalBasis]
    rw [hb0, map_sum]
    simp [coframe_apply_basis hh.isHSOrthonormalBasis]
  have hc : coframe h l (kunoldC h μ (h ν)) = realLieStructConst h μ l ν := by
    have hc0 : kunoldC h μ (h ν) = ∑ m : κ, realLieStructConst h μ m ν • h m := by
      rw [kunoldC_apply]
      simp [coframe_apply_basis hh.isHSOrthonormalBasis]
    rw [hc0, map_sum]
    simp [coframe_apply_basis hh.isHSOrthonormalBasis]
  rw [kunoldZConj_def, kunoldZ_def, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, map_sub, map_add, map_smul, smul_eq_mul,
    hb, hc, map_add, map_mul, Complex.conj_I,
    Complex.conj_eq_iff_im.mpr (realJordanStructConst_im_eq_zero hh μ l ν),
    Complex.conj_eq_iff_im.mpr (realLieStructConst_im_eq_zero hh μ l ν)]
  ring

/-- In a Hermitian Hilbert–Schmidt basis, `kunoldB` coincides with the Jordan superoperator:
$B_\mu = \widetilde{e}_\mu$. -/
theorem kunoldB_eq_jordanSuperOp {h : κ → Matrix ι ι ℂ} (hh : IsHermitianHSBasis h) (μ : κ) :
    kunoldB h μ = jordanSuperOp h μ := by
  refine LinearMap.ext fun Z => ?_
  rw [kunoldB_apply]
  conv_rhs => rw [eq_sum_coframe_smul hh.isHSOrthonormalBasis Z, map_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [map_smul, jordanSuperOp_apply, opAnticomm_basis_eq_sum hh.isHSOrthonormalBasis]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [realJordanStructConst_def, jordanStructConst_swap_right hh μ l ν]

/-- In a Hermitian Hilbert–Schmidt basis, `kunoldC` equals $\mathrm{i}$ times the Lie
superoperator: $C_\mu = \mathrm{i} e_\mu$. -/
theorem kunoldC_eq_I_smul_lieSuperOp {h : κ → Matrix ι ι ℂ} (hh : IsHermitianHSBasis h) (μ : κ) :
    kunoldC h μ = Complex.I • lieSuperOp h μ := by
  refine LinearMap.ext fun Z => ?_
  rw [kunoldC_apply, LinearMap.smul_apply]
  conv_rhs => rw [eq_sum_coframe_smul hh.isHSOrthonormalBasis Z, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [map_smul, lieSuperOp_apply, opComm_basis_eq_sum hh.isHSOrthonormalBasis,
    Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [realLieStructConst_swap_right hh μ ν l, realLieStructConst_def, neg_mul, neg_neg,
    smul_smul, smul_smul, smul_smul]
  ring_nf

/-- Dictionary identity $\nabla^{(+)}_\mu = Z_\mu^*$ in a Hermitian Hilbert–Schmidt basis. -/
theorem leftTransport_eq_kunoldZConj {h : κ → Matrix ι ι ℂ} (hh : IsHermitianHSBasis h) (μ : κ) :
    leftTransport h μ = kunoldZConj h μ := by
  rw [leftTransport_eq_jordanSuperOp_add_lieSuperOp hh.isHSOrthonormalBasis, kunoldZConj_def,
    kunoldB_eq_jordanSuperOp hh, kunoldC_eq_I_smul_lieSuperOp hh, smul_smul]
  simp [sub_eq_add_neg]

/-- Dictionary identity $\nabla^{(-)}_\nu = Z_\nu$ in a Hermitian Hilbert–Schmidt basis. -/
theorem rightTransport_eq_kunoldZ {h : κ → Matrix ι ι ℂ} (hh : IsHermitianHSBasis h) (ν : κ) :
    rightTransport h ν = kunoldZ h ν := by
  rw [rightTransport_eq_jordanSuperOp_sub_lieSuperOp hh.isHSOrthonormalBasis, kunoldZ_def,
    kunoldB_eq_jordanSuperOp hh, kunoldC_eq_I_smul_lieSuperOp hh, smul_smul]
  simp [sub_eq_add_neg]

/-- Dictionary identity $\frac{1}{4}\nabla^{(-)}_\nu \nabla^{(+)}_\mu = X_{\nu\mu}$ in a
Hermitian Hilbert–Schmidt basis. -/
theorem kunoldX_swap_eq_bimodule {h : κ → Matrix ι ι ℂ} (hh : IsHermitianHSBasis h) (μ ν : κ) :
    kunoldX h ν μ = (1 / 4 : ℂ) • (rightTransport h ν).comp (leftTransport h μ) := by
  rw [kunoldX_def, rightTransport_eq_kunoldZ hh ν, leftTransport_eq_kunoldZConj hh μ]

/-- Ordered bimodule action $X_{\nu\mu} Z = h_\mu Z h_\nu$ in a Hermitian Hilbert–Schmidt
basis. -/
theorem kunoldX_swap_apply {h : κ → Matrix ι ι ℂ} (hh : IsHermitianHSBasis h) (μ ν : κ)
    (Z : Matrix ι ι ℂ) :
    kunoldX h ν μ Z = h μ * Z * h ν := by
  rw [LinearMap.congr_fun (kunoldX_swap_eq_bimodule hh μ ν) Z, LinearMap.smul_apply,
    LinearMap.comp_apply, quarter_rightTransport_leftTransport_apply hh.isHSOrthonormalBasis]

/-- Dictionary identity $\nabla^{(-J)}_{\mu\nu} = \sum_p z_{\nu\mu p} B_p$ in a Hermitian
Hilbert–Schmidt basis. -/
theorem orderedJordanCorrection_eq_sum_kunoldZCoeff {h : κ → Matrix ι ι ℂ}
    (hh : IsHermitianHSBasis h) (μ ν : κ) :
    orderedJordanCorrection h μ ν = ∑ p : κ, kunoldZCoeff h ν μ p • kunoldB h p := by
  rw [orderedJordanCorrection_def]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [kunoldZCoeff_swap_eq_rightTransportCoeff, kunoldB_eq_jordanSuperOp hh,
    jordanTransport_eq_jordanSuperOp hh.isHSOrthonormalBasis]

/-- Dictionary representation of the universal elementary dissipative map in Bixano et al.'s
notation: $\mathcal{D}_{\mu\nu} = \frac{1}{4}(Z_\nu Z_\mu^* - \sum_p z_{\nu\mu p} B_p)$. -/
theorem elementaryDissipator_eq_kunold {h : κ → Matrix ι ι ℂ} (hh : IsHermitianHSBasis h)
    (μ ν : κ) :
    elementaryDissipator h μ ν =
      (1 / 4 : ℂ) • ((kunoldZ h ν).comp (kunoldZConj h μ) -
        ∑ p : κ, kunoldZCoeff h ν μ p • kunoldB h p) := by
  rw [elementaryDissipator_eq_transport hh.isHSOrthonormalBasis μ ν,
    rightTransport_eq_kunoldZ hh ν, leftTransport_eq_kunoldZConj hh μ,
    orderedJordanCorrection_eq_sum_kunoldZCoeff hh μ ν]

/-- Dictionary representation of the full dissipative Liouvillian $\mathcal{L}_L =
\sum_{\alpha,\beta} \gamma^{\alpha\beta}\mathfrak{D}_{\alpha\beta}$ in Bixano et al.'s
superoperator notation. -/
theorem gklsDissipator_eq_sum_kunold [Fintype α] {h : κ → Matrix ι ι ℂ}
    (hh : IsHermitianHSBasis h) (γ : Matrix α α ℂ) (L : α → Matrix ι ι ℂ) (Z : Matrix ι ι ℂ) :
    gklsDissipator γ L Z =
      ∑ a : α, ∑ b : α, γ a b • ∑ μ : κ, ∑ ν : κ,
        (coframe h μ (L a) * starRingEnd ℂ (coframe h ν (L b))) •
          ((1 / 4 : ℂ) • ((kunoldZ h ν).comp (kunoldZConj h μ) -
            ∑ p : κ, kunoldZCoeff h ν μ p • kunoldB h p)) Z := by
  rw [gklsDissipator_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [physicalDissipatorBlock_eq_sum hh L a b Z]
  congr 1
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  rw [← elementaryDissipator_eq_kunold hh μ ν]

/-- Equivalence of the commutation relation $[Z_\nu, Z_\mu^*] = 0$ of Bixano et al. with the
mixed left–right transport compatibility $[\nabla^{(-)}_\nu, \nabla^{(+)}_\mu] = 0$. -/
theorem superOpComm_kunoldZ_kunoldZConj {h : κ → Matrix ι ι ℂ} (hh : IsHermitianHSBasis h)
    (μ ν : κ) :
    superOpComm (kunoldZ h ν) (kunoldZConj h μ) = 0 := by
  rw [← rightTransport_eq_kunoldZ hh ν, ← leftTransport_eq_kunoldZConj hh μ]
  exact superOpComm_rightTransport_leftTransport hh.isHSOrthonormalBasis μ ν

end KunoldBixanoDictionary

end Papers.arxiv_2607_04052
