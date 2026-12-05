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

public import Papers.arxiv_2607_04052.HilbertSchmidt

/-!
# Lie–Jordan Structure of the Operator Space

This module formalizes Section 3 of *A Lie-Jordan Geometric Formulation of Lindblad Dynamics*
(`arXiv:2607.04052v1`), defining the operator commutator $[X, Y] = XY - YX$, anticommutator
$\{X, Y\} = XY + YX$, Jordan product $X \circ Y = \frac{1}{2}\{X, Y\}$, the Lie and Jordan
structure tensors $C_{\mu\nu}{}^\lambda$ and $B_{\mu\nu}{}^\lambda$ in a Hilbert–Schmidt
orthonormal basis, the ordered-product reconstruction formulas, the adjoint and Jordan
superoperators $e_\mu$ and $\widetilde{e}_\mu$, their commutator closure relations, the
Lie–Jordan derivation identity, and the mixed Lie–Jordan tensor $D_{\mu\nu\sigma}{}^\delta$.

## Main declarations

- `Papers.«arxiv-2607.04052».opComm`, `Papers.«arxiv-2607.04052».opComm_eq_lie`,
  `Papers.«arxiv-2607.04052».opAnticomm`, `Papers.«arxiv-2607.04052».jordanProd`: operator
  commutator $[X, Y]$ (agreeing with `⁅X, Y⁆`), anticommutator $\{X, Y\}$, and Jordan product
  $\frac{1}{2}\{X, Y\}$.
- `Papers.«arxiv-2607.04052».lieStructConst`, `Papers.«arxiv-2607.04052».lieStructConst_swap_right`,
  `Papers.«arxiv-2607.04052».jordanStructConst`: Lie structure tensor $C_{\mu\nu}{}^\lambda$
  (and its cyclic antisymmetry in a Hermitian basis) and Jordan structure tensor
  $B_{\mu\nu}{}^\lambda$.
- `Papers.«arxiv-2607.04052».basis_mul_eq_half_sum_BC`,
  `Papers.«arxiv-2607.04052».basis_mul_swap_eq_half_sub_BC`: ordered basis product reconstruction
  in terms of $B_{\mu\nu}{}^\lambda \pm C_{\mu\nu}{}^\lambda$.
- `Papers.«arxiv-2607.04052».lieSuperOp`, `Papers.«arxiv-2607.04052».jordanSuperOp`,
  `Papers.«arxiv-2607.04052».lieSuperOpOf`, `Papers.«arxiv-2607.04052».jordanSuperOpOf`,
  `Papers.«arxiv-2607.04052».superOpComm_eq_lie`: Lie derivation superoperators
  $e_\mu(X) = [h_\mu, X]$ and Jordan multiplication superoperators
  $\widetilde{e}_\mu(X) = \{h_\mu, X\}$.
- `Papers.«arxiv-2607.04052».opComm_opAnticomm_derivation`: Lie–Jordan Leibniz derivation
  identity $[A, \{B, C\}] = \{[A, B], C\} + \{B, [A, C]\}$.
- `Papers.«arxiv-2607.04052».lieSuperOp_comm_closure`,
  `Papers.«arxiv-2607.04052».jordanSuperOp_lieSuperOp_comm_closure`,
  `Papers.«arxiv-2607.04052».jordanSuperOp_comm_closure`: commutator closure identities for
  $e_\mu$ and $\widetilde{e}_\mu$.
- `Papers.«arxiv-2607.04052».mixtureTensor`,
  `Papers.«arxiv-2607.04052».superOpAnticomm_jordanSuperOp_lieSuperOp_basis`: mixed Lie–Jordan
  tensor $D_{\mu\nu\sigma}{}^\delta$ representing $\{\widetilde{e}_\mu, e_\nu\}(h_\sigma)$.

## Source correspondence

- `paper-arxiv.tex`
  (`\label{Sec:Lie-Jordan structure of the operators space}`,
  `\label{SubSec:Super-operators}`):
  - Equations `\eqref{eq:C-definition}` and `\eqref{eq:B-definition}`: `opComm`, `opComm_eq_lie`,
    `opAnticomm`, `jordanProd`, `lieStructConst`, `jordanStructConst`, `lieStructConst_skew`,
    `lieStructConst_swap_right`, `jordanStructConst_symm`, `opComm_basis_eq_sum`,
    `opAnticomm_basis_eq_sum`.
  - Equations `\eqref{eq:ordered-products-BC}`, `\eqref{eq:hmu-hnu-BC}`, `\eqref{eq:hnu-hmu-BC}`:
    `basis_mul_eq_half_sum_BC`, `basis_mul_swap_eq_half_sub_BC`.
  - Equations `\eqref{eq:e-definition}`–`\eqref{eq:eA-etildeA-action}`: `superOpComm_eq_lie`,
    `lieSuperOp`, `jordanSuperOp`, `coframe_lieSuperOp_basis`, `coframe_jordanSuperOp_basis`,
    `lieSuperOpOf`, `jordanSuperOpOf`, `lieSuperOpOf_apply`, `jordanSuperOpOf_apply`.
  - Equation `\eqref{eq:e-e-closure}`: `lieSuperOp_comm_closure`.
  - Lemma Lie–Jordan compatibility (`\eqref{eq:comm-derivation-anticomm}`):
    `opComm_opAnticomm_derivation`.
  - Proposition Mixture closure (`\eqref{eq:etilde-e-closure}`):
    `jordanSuperOp_lieSuperOp_comm_closure`, `lieSuperOp_jordanSuperOp_comm_closure`.
  - Proposition Jordan closure (`\eqref{eq:etilde-etilde-closure}`):
    `jordanSuperOp_comm_closure`.
  - Proposition Mixture tensor (`\eqref{eq:D-tensor}`,
    `\eqref{eq:etilde-etilde-closure-conmutador}`): `mixtureTensor`,
    `superOpAnticomm_jordanSuperOp_lieSuperOp_basis`.
-/

public section

namespace Papers.arxiv_2607_04052

open scoped Matrix ComplexConjugate

section OperatorProducts

variable {ι : Type*} [Fintype ι]

/-- The operator commutator $[X, Y] := XY - YX$ on $M_d(\mathbb{C})$. -/
def opComm (X Y : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  X * Y - Y * X

/-- The operator anticommutator $\{X, Y\} := XY + YX$ on $M_d(\mathbb{C})$. -/
def opAnticomm (X Y : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  X * Y + Y * X

/-- The Jordan product $X \circ Y := \frac{1}{2}\{X, Y\}$ on $M_d(\mathbb{C})$. -/
noncomputable def jordanProd (X Y : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (1 / 2 : ℂ) • opAnticomm X Y

/-- Definitional expansion of `opComm`. -/
lemma opComm_def (X Y : Matrix ι ι ℂ) : opComm X Y = X * Y - Y * X := by
  rfl

/-- `opComm` coincides with the canonical associative Lie bracket `⁅X, Y⁆` on $M_d(\mathbb{C})$. -/
theorem opComm_eq_lie (X Y : Matrix ι ι ℂ) : opComm X Y = ⁅X, Y⁆ := by
  rfl

/-- Definitional expansion of `opAnticomm`. -/
lemma opAnticomm_def (X Y : Matrix ι ι ℂ) : opAnticomm X Y = X * Y + Y * X := by
  rfl

/-- Definitional expansion of `jordanProd`. -/
lemma jordanProd_def (X Y : Matrix ι ι ℂ) :
    jordanProd X Y = (1 / 2 : ℂ) • opAnticomm X Y := by
  rfl

/-- Self-commutator vanishes: $[X, X] = 0$. -/
@[simp]
lemma opComm_self (X : Matrix ι ι ℂ) : opComm X X = 0 := by
  exact sub_self (X * X)

/-- Skew-symmetry of `opComm`: $[X, Y] = -[Y, X]$. -/
lemma opComm_skew (X Y : Matrix ι ι ℂ) : opComm X Y = -opComm Y X := by
  exact (neg_sub (Y * X) (X * Y)).symm

/-- Symmetry of `opAnticomm`: $\{X, Y\} = \{Y, X\}$. -/
lemma opAnticomm_comm (X Y : Matrix ι ι ℂ) : opAnticomm X Y = opAnticomm Y X := by
  exact add_comm (X * Y) (Y * X)

/-- Symmetry of `jordanProd`: $X \circ Y = Y \circ X$. -/
lemma jordanProd_comm (X Y : Matrix ι ι ℂ) : jordanProd X Y = jordanProd Y X := by
  rw [jordanProd_def, opAnticomm_comm, ← jordanProd_def]

/-- Left additivity of `opComm`. -/
lemma opComm_add_left (X₁ X₂ Y : Matrix ι ι ℂ) :
    opComm (X₁ + X₂) Y = opComm X₁ Y + opComm X₂ Y := by
  simp only [opComm_def, add_mul, mul_add]
  abel

/-- Right additivity of `opComm`. -/
lemma opComm_add_right (X Y₁ Y₂ : Matrix ι ι ℂ) :
    opComm X (Y₁ + Y₂) = opComm X Y₁ + opComm X Y₂ := by
  simp only [opComm_def, mul_add, add_mul]
  abel

/-- Left scalar linearity of `opComm`. -/
lemma opComm_smul_left (c : ℂ) (X Y : Matrix ι ι ℂ) :
    opComm (c • X) Y = c • opComm X Y := by
  simp [opComm_def, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

/-- Right scalar linearity of `opComm`. -/
lemma opComm_smul_right (c : ℂ) (X Y : Matrix ι ι ℂ) :
    opComm X (c • Y) = c • opComm X Y := by
  simp [opComm_def, Matrix.mul_smul, Matrix.smul_mul, smul_sub]

/-- Left additivity of `opAnticomm`. -/
lemma opAnticomm_add_left (X₁ X₂ Y : Matrix ι ι ℂ) :
    opAnticomm (X₁ + X₂) Y = opAnticomm X₁ Y + opAnticomm X₂ Y := by
  simp only [opAnticomm_def, add_mul, mul_add]
  abel

/-- Right additivity of `opAnticomm`. -/
lemma opAnticomm_add_right (X Y₁ Y₂ : Matrix ι ι ℂ) :
    opAnticomm X (Y₁ + Y₂) = opAnticomm X Y₁ + opAnticomm X Y₂ := by
  simp only [opAnticomm_def, mul_add, add_mul]
  abel

/-- Left scalar linearity of `opAnticomm`. -/
lemma opAnticomm_smul_left (c : ℂ) (X Y : Matrix ι ι ℂ) :
    opAnticomm (c • X) Y = c • opAnticomm X Y := by
  simp [opAnticomm_def, Matrix.smul_mul, Matrix.mul_smul, smul_add]

/-- Right scalar linearity of `opAnticomm`. -/
lemma opAnticomm_smul_right (c : ℂ) (X Y : Matrix ι ι ℂ) :
    opAnticomm X (c • Y) = c • opAnticomm X Y := by
  simp [opAnticomm_def, Matrix.mul_smul, Matrix.smul_mul, smul_add]

/-- Anticommutator with the identity on the left: $\{\mathbb{I}, X\} = 2X$. -/
@[simp]
lemma opAnticomm_one_left [DecidableEq ι] (X : Matrix ι ι ℂ) :
    opAnticomm 1 X = (2 : ℂ) • X := by
  simp [opAnticomm_def, two_smul]

/-- Anticommutator with the identity on the right: $\{X, \mathbb{I}\} = 2X$. -/
@[simp]
lemma opAnticomm_one_right [DecidableEq ι] (X : Matrix ι ι ℂ) :
    opAnticomm X 1 = (2 : ℂ) • X := by
  simp [opAnticomm_def, two_smul]

/-- Commutator with the identity on the left vanishes: $[\mathbb{I}, X] = 0$. -/
@[simp]
lemma opComm_one_left [DecidableEq ι] (X : Matrix ι ι ℂ) :
    opComm 1 X = 0 := by
  simp [opComm_def]

/-- Commutator with the identity on the right vanishes: $[X, \mathbb{I}] = 0$. -/
@[simp]
lemma opComm_one_right [DecidableEq ι] (X : Matrix ι ι ℂ) :
    opComm X 1 = 0 := by
  simp [opComm_def]

/-- Hermitian adjoint of a commutator: $[X, Y]^\dagger = -[X^\dagger, Y^\dagger]$. -/
lemma conjTranspose_opComm (X Y : Matrix ι ι ℂ) :
    (opComm X Y)ᴴ = -opComm Xᴴ Yᴴ := by
  simp only [opComm_def, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]
  abel

/-- Hermitian adjoint of an anticommutator: $\{X, Y\}^\dagger = \{X^\dagger, Y^\dagger\}$. -/
lemma conjTranspose_opAnticomm (X Y : Matrix ι ι ℂ) :
    (opAnticomm X Y)ᴴ = opAnticomm Xᴴ Yᴴ := by
  simp only [opAnticomm_def, Matrix.conjTranspose_add, Matrix.conjTranspose_mul]
  abel

/-- Reconstruction of the associative product from commutator and anticommutator:
$XY = \frac{1}{2}(\{X, Y\} + [X, Y])$. -/
theorem mul_eq_half_opAnticomm_add_opComm (X Y : Matrix ι ι ℂ) :
    X * Y = (1 / 2 : ℂ) • (opAnticomm X Y + opComm X Y) := by
  have hsum : opAnticomm X Y + opComm X Y = (2 : ℂ) • (X * Y) := by
    simp only [opAnticomm_def, opComm_def, two_smul]
    abel
  rw [hsum, ← mul_smul]
  norm_num

/-- Reconstruction of the reversed associative product from commutator and anticommutator:
$YX = \frac{1}{2}(\{X, Y\} - [X, Y])$. -/
theorem mul_swap_eq_half_opAnticomm_sub_opComm (X Y : Matrix ι ι ℂ) :
    Y * X = (1 / 2 : ℂ) • (opAnticomm X Y - opComm X Y) := by
  have hdiff : opAnticomm X Y - opComm X Y = (2 : ℂ) • (Y * X) := by
    simp only [opAnticomm_def, opComm_def, two_smul]
    abel
  rw [hdiff, ← mul_smul]
  norm_num

/-- Jacobi identity for `opComm`: $[A, [B, C]] - [B, [A, C]] = [[A, B], C]$. -/
theorem opComm_jacobi_sub (A B C : Matrix ι ι ℂ) :
    opComm A (opComm B C) - opComm B (opComm A C) = opComm (opComm A B) C := by
  simp only [opComm_def, mul_sub, sub_mul, mul_assoc]
  abel

/-- Lie–Jordan compatibility (derivation property of $[A, \cdot]$ over $\{\cdot, \cdot\}$):
$[A, \{B, C\}] = \{[A, B], C\} + \{B, [A, C]\}$. -/
theorem opComm_opAnticomm_derivation (A B C : Matrix ι ι ℂ) :
    opComm A (opAnticomm B C) = opAnticomm (opComm A B) C + opAnticomm B (opComm A C) := by
  simp only [opComm_def, opAnticomm_def, mul_add, add_mul, mul_sub, sub_mul, mul_assoc]
  abel

/-- Double anticommutator commutator identity:
$\{A, \{B, C\}\} - \{B, \{A, C\}\} = [[A, B], C]$. -/
theorem opAnticomm_comm_eq_opComm_opComm (A B C : Matrix ι ι ℂ) :
    opAnticomm A (opAnticomm B C) - opAnticomm B (opAnticomm A C) = opComm (opComm A B) C := by
  simp only [opAnticomm_def, opComm_def, mul_add, add_mul, mul_sub, sub_mul, mul_assoc]
  abel

end OperatorProducts

section StructureTensors

variable {ι κ : Type*} [Fintype ι]

/-- The Lie structure tensor $C_{\mu\nu}{}^\lambda := \theta^\lambda([h_\mu, h_\nu])$
encoding the commutator $[h_\mu, h_\nu] = C_{\mu\nu}{}^\lambda h_\lambda$. -/
def lieStructConst (h : κ → Matrix ι ι ℂ) (μ ν l : κ) : ℂ :=
  coframe h l (opComm (h μ) (h ν))

/-- The Jordan structure tensor $B_{\mu\nu}{}^\lambda := \theta^\lambda(\{h_\mu, h_\nu\})$
encoding the anticommutator $\{h_\mu, h_\nu\} = B_{\mu\nu}{}^\lambda h_\lambda$. -/
def jordanStructConst (h : κ → Matrix ι ι ℂ) (μ ν l : κ) : ℂ :=
  coframe h l (opAnticomm (h μ) (h ν))

/-- Definitional unfolding of `lieStructConst`. -/
lemma lieStructConst_def (h : κ → Matrix ι ι ℂ) (μ ν l : κ) :
    lieStructConst h μ ν l = coframe h l (opComm (h μ) (h ν)) := by
  rfl

/-- Definitional unfolding of `jordanStructConst`. -/
lemma jordanStructConst_def (h : κ → Matrix ι ι ℂ) (μ ν l : κ) :
    jordanStructConst h μ ν l = coframe h l (opAnticomm (h μ) (h ν)) := by
  rfl

/-- Antisymmetry of the Lie structure tensor: $C_{\mu\nu}{}^\lambda = -C_{\nu\mu}{}^\lambda$. -/
theorem lieStructConst_skew (h : κ → Matrix ι ι ℂ) (μ ν l : κ) :
    lieStructConst h μ ν l = -lieStructConst h ν μ l := by
  rw [lieStructConst_def, opComm_skew, map_neg, ← lieStructConst_def]

/-- Self-index vanishing of the Lie structure tensor: $C_{\mu\mu}{}^\lambda = 0$. -/
@[simp]
theorem lieStructConst_self (h : κ → Matrix ι ι ℂ) (μ l : κ) :
    lieStructConst h μ μ l = 0 := by
  simp [lieStructConst_def]

/-- Symmetry of the Jordan structure tensor: $B_{\mu\nu}{}^\lambda = B_{\nu\mu}{}^\lambda$. -/
theorem jordanStructConst_symm (h : κ → Matrix ι ι ℂ) (μ ν l : κ) :
    jordanStructConst h μ ν l = jordanStructConst h ν μ l := by
  rw [jordanStructConst_def, opAnticomm_comm, ← jordanStructConst_def]

variable [Fintype κ] [DecidableEq κ]

/-- Commutator expansion in an orthonormal basis:
$[h_\mu, h_\nu] = \sum_{\lambda} C_{\mu\nu}{}^\lambda h_\lambda$. -/
theorem opComm_basis_eq_sum {h : κ → Matrix ι ι ℂ} (hh : IsHSOrthonormalBasis h) (μ ν : κ) :
    opComm (h μ) (h ν) = ∑ l : κ, lieStructConst h μ ν l • h l := by
  exact eq_sum_coframe_smul hh (opComm (h μ) (h ν))

/-- Anticommutator expansion in an orthonormal basis:
$\{h_\mu, h_\nu\} = \sum_{\lambda} B_{\mu\nu}{}^\lambda h_\lambda$. -/
theorem opAnticomm_basis_eq_sum {h : κ → Matrix ι ι ℂ} (hh : IsHSOrthonormalBasis h) (μ ν : κ) :
    opAnticomm (h μ) (h ν) = ∑ l : κ, jordanStructConst h μ ν l • h l := by
  exact eq_sum_coframe_smul hh (opAnticomm (h μ) (h ν))

/-- Ordered basis product reconstruction:
$h_\mu h_\nu = \frac{1}{2} \sum_{\lambda}
(B_{\mu\nu}{}^\lambda + C_{\mu\nu}{}^\lambda) h_\lambda$. -/
theorem basis_mul_eq_half_sum_BC {h : κ → Matrix ι ι ℂ}
    (hh : IsHSOrthonormalBasis h) (μ ν : κ) :
    h μ * h ν =
      (1 / 2 : ℂ) • ∑ l : κ, (jordanStructConst h μ ν l + lieStructConst h μ ν l) • h l := by
  rw [mul_eq_half_opAnticomm_add_opComm, opAnticomm_basis_eq_sum hh, opComm_basis_eq_sum hh,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [add_smul]

/-- Reversed ordered basis product reconstruction:
$h_\nu h_\mu = \frac{1}{2} \sum_{\lambda}
(B_{\mu\nu}{}^\lambda - C_{\mu\nu}{}^\lambda) h_\lambda$. -/
theorem basis_mul_swap_eq_half_sub_BC {h : κ → Matrix ι ι ℂ}
    (hh : IsHSOrthonormalBasis h) (μ ν : κ) :
    h ν * h μ =
      (1 / 2 : ℂ) • ∑ l : κ, (jordanStructConst h μ ν l - lieStructConst h μ ν l) • h l := by
  rw [mul_swap_eq_half_opAnticomm_sub_opComm, opAnticomm_basis_eq_sum hh, opComm_basis_eq_sum hh,
    ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [sub_smul]

/-- In a Hermitian orthonormal basis, the Jordan structure constants are real:
$\overline{B_{\mu\nu}{}^\lambda} = B_{\mu\nu}{}^\lambda$. -/
theorem starRingEnd_jordanStructConst_of_isHermitian {h : κ → Matrix ι ι ℂ}
    (hh : IsHermitianHSBasis h) (μ ν l : κ) :
    starRingEnd ℂ (jordanStructConst h μ ν l) = jordanStructConst h μ ν l := by
  have hac : (opAnticomm (h μ) (h ν)).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_opAnticomm, (hh.isHermitian μ).eq, (hh.isHermitian ν).eq]
  exact starRingEnd_coframe_of_isHermitian hh hac l

/-- In a Hermitian orthonormal basis, the Lie structure constants are purely imaginary:
$\overline{C_{\mu\nu}{}^\lambda} = -C_{\mu\nu}{}^\lambda$. -/
theorem starRingEnd_lieStructConst_of_isHermitian {h : κ → Matrix ι ι ℂ}
    (hh : IsHermitianHSBasis h) (μ ν l : κ) :
    starRingEnd ℂ (lieStructConst h μ ν l) = -lieStructConst h μ ν l := by
  have hsym := hilbertSchmidtInner_conj_symm (h l) (opComm (h μ) (h ν))
  have hcomm : (opComm (h μ) (h ν))ᴴ = -opComm (h μ) (h ν) := by
    rw [conjTranspose_opComm, (hh.isHermitian μ).eq, (hh.isHermitian ν).eq]
  rw [lieStructConst_def, coframe_apply, ← hsym, hilbertSchmidtInner_def, hcomm,
    Matrix.neg_mul, Matrix.trace_neg,
    hilbertSchmidtInner_eq_trace_mul_of_isHermitian (hh.isHermitian l),
    Matrix.trace_mul_comm (h l) (opComm (h μ) (h ν))]

/-- Cyclic right-index antisymmetry of the Lie structure constants in a Hermitian orthonormal
basis: $C_{\mu\nu}{}^\lambda = -C_{\mu\lambda}{}^\nu$. -/
theorem lieStructConst_swap_right {h : κ → Matrix ι ι ℂ}
    (hh : IsHermitianHSBasis h) (μ ν l : κ) :
    lieStructConst h μ ν l = -lieStructConst h μ l ν := by
  rw [lieStructConst_def, lieStructConst_def, coframe_apply, coframe_apply,
    hilbertSchmidtInner_eq_trace_mul_of_isHermitian (hh.isHermitian l),
    hilbertSchmidtInner_eq_trace_mul_of_isHermitian (hh.isHermitian ν),
    opComm_def, opComm_def, mul_sub, mul_sub, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_mul_cycle' (h l) (h μ) (h ν),
    ← Matrix.trace_mul_cycle' (h ν) (h μ) (h l)]
  ring

end StructureTensors

section SuperOperators

variable {ι κ : Type*}

/-- Superoperator commutator $[\mathcal{S}, \mathcal{T}] := \mathcal{S}\circ\mathcal{T} -
\mathcal{T}\circ\mathcal{S}$ on $\mathrm{End}_{\mathbb{C}}(M_d(\mathbb{C}))$. -/
def superOpComm (S T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  S.comp T - T.comp S

/-- Superoperator anticommutator $\{\mathcal{S}, \mathcal{T}\} := \mathcal{S}\circ\mathcal{T} +
\mathcal{T}\circ\mathcal{S}$ on $\mathrm{End}_{\mathbb{C}}(M_d(\mathbb{C}))$. -/
def superOpAnticomm (S T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  S.comp T + T.comp S

/-- Definitional unfolding of `superOpComm`. -/
lemma superOpComm_def (S T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    superOpComm S T = S.comp T - T.comp S := by
  rfl

/-- `superOpComm` coincides with the canonical associative Lie bracket `⁅S, T⁆` on
$\mathrm{End}_{\mathbb{C}}(M_d(\mathbb{C}))$. -/
theorem superOpComm_eq_lie (S T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    superOpComm S T = ⁅S, T⁆ := by
  rfl

/-- Definitional unfolding of `superOpAnticomm`. -/
lemma superOpAnticomm_def (S T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    superOpAnticomm S T = S.comp T + T.comp S := by
  rfl

/-- Evaluation lemma for `superOpComm`. -/
@[simp, grind =]
lemma superOpComm_apply (S T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (X : Matrix ι ι ℂ) :
    superOpComm S T X = S (T X) - T (S X) := by
  rfl

/-- Evaluation lemma for `superOpAnticomm`. -/
@[simp, grind =]
lemma superOpAnticomm_apply (S T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (X : Matrix ι ι ℂ) :
    superOpAnticomm S T X = S (T X) + T (S X) := by
  rfl

variable [Fintype ι]

/-- The Lie derivation superoperator $e_\mu(X) := [h_\mu, X]$ associated to the basis element
$h_\mu$. -/
def lieSuperOp (h : κ → Matrix ι ι ℂ) (μ : κ) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun X := opComm (h μ) X
  map_add' X Y := opComm_add_right (h μ) X Y
  map_smul' c X := opComm_smul_right c (h μ) X

/-- The Jordan multiplication superoperator $\widetilde{e}_\mu(X) := \{h_\mu, X\}$ associated to
the basis element $h_\mu$. -/
def jordanSuperOp (h : κ → Matrix ι ι ℂ) (μ : κ) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun X := opAnticomm (h μ) X
  map_add' X Y := opAnticomm_add_right (h μ) X Y
  map_smul' c X := opAnticomm_smul_right c (h μ) X

/-- Evaluation lemma for `lieSuperOp`. -/
@[simp, grind =]
lemma lieSuperOp_apply (h : κ → Matrix ι ι ℂ) (μ : κ) (X : Matrix ι ι ℂ) :
    lieSuperOp h μ X = opComm (h μ) X := by
  rfl

/-- Evaluation lemma for `jordanSuperOp`. -/
@[simp, grind =]
lemma jordanSuperOp_apply (h : κ → Matrix ι ι ℂ) (μ : κ) (X : Matrix ι ι ℂ) :
    jordanSuperOp h μ X = opAnticomm (h μ) X := by
  rfl

/-- Matrix elements of `lieSuperOp` in the basis $\{h_\nu\}$:
$(e_\mu)^\lambda{}_\nu = \theta^\lambda(e_\mu(h_\nu)) = C_{\mu\nu}{}^\lambda$. -/
theorem coframe_lieSuperOp_basis (h : κ → Matrix ι ι ℂ) (μ ν l : κ) :
    coframe h l (lieSuperOp h μ (h ν)) = lieStructConst h μ ν l := by
  rfl

/-- Matrix elements of `jordanSuperOp` in the basis $\{h_\nu\}$:
$(\widetilde{e}_\mu)^\lambda{}_\nu = \theta^\lambda(\widetilde{e}_\mu(h_\nu)) =
B_{\mu\nu}{}^\lambda$. -/
theorem coframe_jordanSuperOp_basis (h : κ → Matrix ι ι ℂ) (μ ν l : κ) :
    coframe h l (jordanSuperOp h μ (h ν)) = jordanStructConst h μ ν l := by
  rfl

/-- The Lie derivation superoperator $e_A := \sum_\mu A^\mu e_\mu$ for an arbitrary operator
$A \in M_d(\mathbb{C})$. -/
def lieSuperOpOf [Fintype κ] (h : κ → Matrix ι ι ℂ) (A : Matrix ι ι ℂ) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  ∑ μ : κ, coframe h μ A • lieSuperOp h μ

/-- The Jordan multiplication superoperator $\widetilde{e}_A := \sum_\mu A^\mu \widetilde{e}_\mu$
for an arbitrary operator $A \in M_d(\mathbb{C})$. -/
def jordanSuperOpOf [Fintype κ] (h : κ → Matrix ι ι ℂ) (A : Matrix ι ι ℂ) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  ∑ μ : κ, coframe h μ A • jordanSuperOp h μ

/-- Definitional unfolding of `lieSuperOpOf`. -/
lemma lieSuperOpOf_def [Fintype κ] (h : κ → Matrix ι ι ℂ) (A : Matrix ι ι ℂ) :
    lieSuperOpOf h A = ∑ μ : κ, coframe h μ A • lieSuperOp h μ := by
  rfl

/-- Definitional unfolding of `jordanSuperOpOf`. -/
lemma jordanSuperOpOf_def [Fintype κ] (h : κ → Matrix ι ι ℂ) (A : Matrix ι ι ℂ) :
    jordanSuperOpOf h A = ∑ μ : κ, coframe h μ A • jordanSuperOp h μ := by
  rfl

/-- Action of $e_A$ on any operator $X$: $e_A(X) = [A, X]$. -/
theorem lieSuperOpOf_apply [Fintype κ] [DecidableEq κ] {h : κ → Matrix ι ι ℂ}
    (hh : IsHSOrthonormalBasis h) (A X : Matrix ι ι ℂ) :
    lieSuperOpOf h A X = opComm A X := by
  simp only [lieSuperOpOf, LinearMap.sum_apply, LinearMap.smul_apply, lieSuperOp_apply]
  conv_rhs => rw [eq_sum_coframe_smul hh A]
  simp only [opComm_def, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun μ _ => smul_sub (coframe h μ A) (h μ * X) (X * h μ)

/-- Action of $\widetilde{e}_A$ on any operator $X$: $\widetilde{e}_A(X) = \{A, X\}$. -/
theorem jordanSuperOpOf_apply [Fintype κ] [DecidableEq κ] {h : κ → Matrix ι ι ℂ}
    (hh : IsHSOrthonormalBasis h) (A X : Matrix ι ι ℂ) :
    jordanSuperOpOf h A X = opAnticomm A X := by
  simp only [jordanSuperOpOf, LinearMap.sum_apply, LinearMap.smul_apply, jordanSuperOp_apply]
  conv_rhs => rw [eq_sum_coframe_smul hh A]
  simp only [opAnticomm_def, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun μ _ => smul_add (coframe h μ A) (h μ * X) (X * h μ)

/-- Lie closure of the adjoint superoperators:
$[e_\mu, e_\nu] = \sum_{\lambda} C_{\mu\nu}{}^\lambda e_\lambda$. -/
theorem lieSuperOp_comm_closure [Fintype κ] [DecidableEq κ] {h : κ → Matrix ι ι ℂ}
    (hh : IsHSOrthonormalBasis h) (μ ν : κ) :
    superOpComm (lieSuperOp h μ) (lieSuperOp h ν) =
      ∑ l : κ, lieStructConst h μ ν l • lieSuperOp h l := by
  refine LinearMap.ext fun X => ?_
  simp only [superOpComm_apply, lieSuperOp_apply, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [opComm_jacobi_sub, opComm_basis_eq_sum hh]
  simp only [opComm_def, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun l _ =>
    (smul_sub (lieStructConst h μ ν l) (h l * X) (X * h l)).symm

/-- Mixture closure of the Jordan and Lie superoperators:
$[\widetilde{e}_\mu, e_\nu] = \sum_{\lambda} C_{\mu\nu}{}^\lambda \widetilde{e}_\lambda$. -/
theorem jordanSuperOp_lieSuperOp_comm_closure [Fintype κ] [DecidableEq κ] {h : κ → Matrix ι ι ℂ}
    (hh : IsHSOrthonormalBasis h) (μ ν : κ) :
    superOpComm (jordanSuperOp h μ) (lieSuperOp h ν) =
      ∑ l : κ, lieStructConst h μ ν l • jordanSuperOp h l := by
  refine LinearMap.ext fun X => ?_
  simp only [superOpComm_apply, jordanSuperOp_apply, lieSuperOp_apply, LinearMap.sum_apply,
    LinearMap.smul_apply]
  have hderiv := opComm_opAnticomm_derivation (h ν) (h μ) X
  have h1 : opAnticomm (h μ) (opComm (h ν) X) - opComm (h ν) (opAnticomm (h μ) X) =
      opAnticomm (opComm (h μ) (h ν)) X := by
    rw [hderiv, opComm_skew (h ν) (h μ), opComm_skew (h μ) (h ν), neg_neg]
    simp only [opAnticomm_def, opComm_def, neg_mul, mul_neg]
    abel
  rw [h1, opComm_basis_eq_sum hh]
  simp only [opAnticomm_def, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ =>
    (smul_add (lieStructConst h μ ν l) (h l * X) (X * h l)).symm

/-- Reversed mixture closure:
$[e_\nu, \widetilde{e}_\mu] = \sum_{\lambda} C_{\nu\mu}{}^\lambda \widetilde{e}_\lambda$. -/
theorem lieSuperOp_jordanSuperOp_comm_closure [Fintype κ] [DecidableEq κ] {h : κ → Matrix ι ι ℂ}
    (hh : IsHSOrthonormalBasis h) (μ ν : κ) :
    superOpComm (lieSuperOp h ν) (jordanSuperOp h μ) =
      ∑ l : κ, lieStructConst h ν μ l • jordanSuperOp h l := by
  have hskew : superOpComm (lieSuperOp h ν) (jordanSuperOp h μ) =
      -superOpComm (jordanSuperOp h μ) (lieSuperOp h ν) := by
    refine LinearMap.ext fun X => ?_
    simp only [superOpComm_apply, LinearMap.neg_apply, neg_sub]
  rw [hskew, jordanSuperOp_lieSuperOp_comm_closure hh, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [lieStructConst_skew h μ ν l, neg_smul, neg_neg]

/-- Jordan closure of the Jordan multiplication superoperators:
$[\widetilde{e}_\mu, \widetilde{e}_\nu] = \sum_{\lambda} C_{\mu\nu}{}^\lambda e_\lambda$. -/
theorem jordanSuperOp_comm_closure [Fintype κ] [DecidableEq κ] {h : κ → Matrix ι ι ℂ}
    (hh : IsHSOrthonormalBasis h) (μ ν : κ) :
    superOpComm (jordanSuperOp h μ) (jordanSuperOp h ν) =
      ∑ l : κ, lieStructConst h μ ν l • lieSuperOp h l := by
  refine LinearMap.ext fun X => ?_
  simp only [superOpComm_apply, jordanSuperOp_apply, lieSuperOp_apply, LinearMap.sum_apply,
    LinearMap.smul_apply]
  rw [opAnticomm_comm_eq_opComm_opComm, opComm_basis_eq_sum hh]
  simp only [opComm_def, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun l _ =>
    (smul_sub (lieStructConst h μ ν l) (h l * X) (X * h l)).symm

/-- The mixed Lie–Jordan structure tensor
$D_{\mu\nu\sigma}{}^\delta := \sum_\kappa (C_{\nu\sigma}{}^\kappa B_{\mu\kappa}{}^\delta +
B_{\mu\sigma}{}^\kappa C_{\nu\kappa}{}^\delta)$. -/
def mixtureTensor [Fintype κ] (h : κ → Matrix ι ι ℂ) (μ ν σ δ : κ) : ℂ :=
  ∑ k : κ, (lieStructConst h ν σ k * jordanStructConst h μ k δ +
    jordanStructConst h μ σ k * lieStructConst h ν k δ)

/-- Definitional unfolding of `mixtureTensor`. -/
lemma mixtureTensor_def [Fintype κ] (h : κ → Matrix ι ι ℂ) (μ ν σ δ : κ) :
    mixtureTensor h μ ν σ δ =
      ∑ k : κ, (lieStructConst h ν σ k * jordanStructConst h μ k δ +
        jordanStructConst h μ σ k * lieStructConst h ν k δ) := by
  rfl

/-- Representation of the symmetrized Jordan–Lie composition on basis elements:
$\{\widetilde{e}_\mu, e_\nu\}(h_\sigma) = \sum_\delta D_{\mu\nu\sigma}{}^\delta h_\delta$. -/
theorem superOpAnticomm_jordanSuperOp_lieSuperOp_basis [Fintype κ] [DecidableEq κ]
    {h : κ → Matrix ι ι ℂ} (hh : IsHSOrthonormalBasis h) (μ ν σ : κ) :
    superOpAnticomm (jordanSuperOp h μ) (lieSuperOp h ν) (h σ) =
      ∑ δ : κ, mixtureTensor h μ ν σ δ • h δ := by
  simp only [superOpAnticomm_apply, jordanSuperOp_apply, lieSuperOp_apply,
    opComm_basis_eq_sum hh, opAnticomm_basis_eq_sum hh, mixtureTensor_def]
  have h1 : opAnticomm (h μ) (∑ k : κ, lieStructConst h ν σ k • h k) =
      ∑ k : κ, ∑ δ : κ, (lieStructConst h ν σ k * jordanStructConst h μ k δ) • h δ := by
    simp only [opAnticomm_def, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hmul : h μ * h k + h k * h μ = ∑ δ : κ, jordanStructConst h μ k δ • h δ :=
      opAnticomm_basis_eq_sum hh μ k
    rw [← smul_add, hmul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun δ _ => by rw [smul_smul]
  have h2 : opComm (h ν) (∑ k : κ, jordanStructConst h μ σ k • h k) =
      ∑ k : κ, ∑ δ : κ, (jordanStructConst h μ σ k * lieStructConst h ν k δ) • h δ := by
    simp only [opComm_def, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hmul : h ν * h k - h k * h ν = ∑ δ : κ, lieStructConst h ν k δ • h δ :=
      opComm_basis_eq_sum hh ν k
    rw [← smul_sub, hmul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun δ _ => by rw [smul_smul]
  rw [h1, h2, ← Finset.sum_add_distrib]
  have hswap : (∑ k : κ,
      ((∑ δ : κ, (lieStructConst h ν σ k * jordanStructConst h μ k δ) • h δ) +
        ∑ δ : κ, (jordanStructConst h μ σ k * lieStructConst h ν k δ) • h δ)) =
      ∑ δ : κ, ∑ k : κ,
        ((lieStructConst h ν σ k * jordanStructConst h μ k δ) • h δ +
          (jordanStructConst h μ σ k * lieStructConst h ν k δ) • h δ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [← Finset.sum_add_distrib]
  rw [hswap]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ => by rw [add_smul]

end SuperOperators

end Papers.arxiv_2607_04052
